module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg N. German, "An analogue of Mahler's transference theorem for multiplicative Diophantine
approximation", arXiv:2301.01646 (2023-01-04), https://arxiv.org/abs/2301.01646. Original paper
copyright (c) 2023 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import TauCeti.Analysis.Normed.Group.Int
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Geometric-Mean Functionals, Diophantine Exponents, and the Dyson Transference Map

This module develops the foundational definitions and trivial inequalities for ordinary and
multiplicative Diophantine approximation of real `n × m` matrices `Θ`, together with the
Dyson–German transference map `dysonTransferenceMap`.

## Main declarations

* `vecPi`, `vecPiPrime`: the geometric-mean
  functionals $\Pi(\vec z) = \prod_{i=1}^k |z_i|^{1/k}$ and
  $\Pi'(\vec z) = \prod_{i=1}^k \max(1, |z_i|)^{1/k}$ on `Fin k → ℝ`, with their unfolding,
  nonnegativity, monotonicity, permutation-invariance, scaling, multiplicativity, and sup-norm
  comparison APIs (`vecPi_le_norm`, `norm_rpow_le_vecPiPrime_of_int`,
  `vecPiPrime_le_norm_of_int`).
* `diophantineApproximationBound`, `diophantineExponent`: the ordinary Diophantine
  approximation predicate and exponent $\omega(\Theta)$.
* `multDiophantineApproximationBound`, `multDiophantineExponent`: the multiplicative
  Diophantine approximation predicate and exponent $\omega_\times(\Theta)$.
* `div_le_diophantineExponent`, `diophantineExponent_le_multDiophantineExponent`,
  `multDiophantineExponent_le_mul_diophantineExponent`,
  `multDiophantineExponent_le_top`: the chain of trivial inequalities
  Eq. (3) (`main.tex` lines 227–237): $m/n \le \omega(\Theta) \le \omega_\times(\Theta) \le
  m\,\omega(\Theta)$ (for $n = 1$) and $\omega_\times(\Theta) \le \top$.
* `sqrtTwoZero`, `diophantineExponent_sqrtTwoZero`,
  `multDiophantineExponent_sqrtTwoZero`,
  `diophantineExponent_lt_multDiophantineExponent_sqrtTwoZero`: a $2 \times 1$ separation
  witness $(\sqrt{2}, 0)^\intercal$ satisfying $\omega(\Theta_0) = 1 < \top =
  \omega_\times(\Theta_0)$.
* `dysonTransferenceMap`: the Dyson–German transference map
  $w \mapsto \frac{n w + n - 1}{(m - 1) w + m}$ on `ℝ≥0∞`, together with its evaluation at
  `⊤`, `m = 1`, finite reals, and $m/n$, strict monotonicity, and supremum-transfer helper
  `dysonTransferenceMap_le_of_forall_lt`.

## Source correspondence

Corresponds to Section 1 of `arXiv:2301.01646v1` (`main.tex` lines 172–255):
* Geometric-mean functionals (`main.tex` lines 191–198, 218–225):
  `vecPi`, `vecPiPrime`,
  `vecPi_le_norm`,
  `norm_rpow_le_vecPiPrime_of_int`,
  `vecPiPrime_le_norm_of_int`.
* Definition 1 (`main.tex` lines 200–206, Eq. (1)): `diophantineApproximationBound`,
  `diophantineExponent`.
* Definition 2 (`main.tex` lines 208–216, Eq. (2)): `multDiophantineApproximationBound`,
  `multDiophantineExponent`.
* Eq. (3) (`main.tex` lines 227–237): `div_le_diophantineExponent`,
  `diophantineExponent_le_multDiophantineExponent`,
  `multDiophantineExponent_le_mul_diophantineExponent`,
  `multDiophantineExponent_le_top`.
* Eq. (4) (`main.tex` lines 241–243), Eq. (5) (`main.tex` lines 245–247), and
  Eq. (11) (`main.tex` lines 343–347): `dysonTransferenceMap`.

## Formalization Notes

* Statement discrepancy (`main.tex` line 224): the source states $|\vec z|^{1/k} \le \Pi'(\vec z)$
  and $\Pi'(\vec z) \le |\vec z|$ for every $\vec z \in \mathbb{Z}^k$, whereas the upper bound
  $\Pi'(\vec z) \le |\vec z|$ requires $\vec z \neq \vec 0$ (at $\vec z = \vec 0$ and $k > 0$ one
  has $\Pi'(\vec 0) = 1 > 0 = |\vec 0|$; counterexample `not_vecPiPrime_le_norm_int_zero` in
  `MultiplicativeTransference.lean`). See `README.md#formalization-notes`.
-/

open Filter
open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2301_01646

/-! ### Geometric-Mean Functionals `vecPi` and `vecPiPrime` -/


/-- The geometric mean $\Pi(\vec z) = \prod_{i=1}^k |z_i|^{1/k}$ of the absolute values of the
coordinates of $\vec z \in \mathbb{R}^k$. -/
noncomputable def vecPi {k : ℕ} (z : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, |z i| ^ ((1 : ℝ) / k)

/-- The truncated geometric mean $\Pi'(\vec z) = \prod_{i=1}^k \max(1, |z_i|)^{1/k}$ of a vector
$\vec z \in \mathbb{R}^k$. -/
noncomputable def vecPiPrime {k : ℕ} (z : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, (max 1 |z i|) ^ ((1 : ℝ) / k)

/-- Definitional unfolding of `vecPi`. -/
theorem vecPi_def {k : ℕ} (z : Fin k → ℝ) :
    vecPi z = ∏ i : Fin k, |z i| ^ ((1 : ℝ) / k) :=
  (rfl)

/-- Definitional unfolding of `vecPiPrime`. -/
theorem vecPiPrime_def {k : ℕ} (z : Fin k → ℝ) :
    vecPiPrime z = ∏ i : Fin k, (max 1 |z i|) ^ ((1 : ℝ) / k) :=
  (rfl)

/-- Every coordinate factor of `vecPi` is nonnegative, so `0 ≤ vecPi z`. -/
@[simp]
theorem vecPi_nonneg {k : ℕ} (z : Fin k → ℝ) : 0 ≤ vecPi z :=
  Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) _

/-- Every coordinate factor of `vecPiPrime` is at least `1`, so `1 ≤ vecPiPrime z`. -/
@[simp]
theorem one_le_vecPiPrime {k : ℕ} (z : Fin k → ℝ) : 1 ≤ vecPiPrime z :=
  Finset.one_le_prod₀ fun i _ ↦ Real.one_le_rpow (le_max_left 1 |z i|) (by positivity)

/-- Since `|z i| ≤ max 1 |z i|` for all `i`, we have `vecPi z ≤ vecPiPrime z`. -/
theorem vecPi_le_vecPiPrime {k : ℕ} (z : Fin k → ℝ) : vecPi z ≤ vecPiPrime z := by
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
  exact Real.rpow_le_rpow (abs_nonneg _) (le_max_right 1 _) (by positivity)

/-- `vecPi z` equals `(∏ i, |z i|) ^ ((1 : ℝ) / k)`. -/
theorem vecPi_eq_prod_rpow {k : ℕ} (z : Fin k → ℝ) :
    vecPi z = (∏ i : Fin k, |z i|) ^ ((1 : ℝ) / k) :=
  Real.finsetProd_rpow Finset.univ (fun i ↦ |z i|) (fun i _ ↦ abs_nonneg (z i)) _

/-- `vecPiPrime z` equals `(∏ i, max 1 |z i|) ^ ((1 : ℝ) / k)`. -/
theorem vecPiPrime_eq_prod_rpow {k : ℕ} (z : Fin k → ℝ) :
    vecPiPrime z = (∏ i : Fin k, max 1 |z i|) ^ ((1 : ℝ) / k) :=
  Real.finsetProd_rpow Finset.univ (fun i ↦ max 1 |z i|)
    (fun _ _ ↦ zero_le_one.trans (le_max_left 1 _)) _

/-- Raising `vecPi z` to the `k`-th power recovers `∏ i, |z i|` for `0 < k`. -/
theorem vecPi_pow_natCast {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ) :
    vecPi z ^ k = ∏ i : Fin k, |z i| := by
  rw [vecPi_eq_prod_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ abs_nonneg (z i)),
    one_div_mul_cancel (Nat.cast_ne_zero.2 hk.ne'), Real.rpow_one]

/-- Raising `vecPiPrime z` to the `k`-th power recovers `∏ i, max 1 |z i|` for `0 < k`. -/
theorem vecPiPrime_pow_natCast {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ) :
    vecPiPrime z ^ k = ∏ i : Fin k, max 1 |z i| := by
  rw [vecPiPrime_eq_prod_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left 1 _)),
    one_div_mul_cancel (Nat.cast_ne_zero.2 hk.ne'), Real.rpow_one]

/-- `vecPi` is multiplicative under coordinatewise multiplication. -/
theorem vecPi_mul {k : ℕ} (w z : Fin k → ℝ) :
    vecPi (fun i ↦ w i * z i) = vecPi w * vecPi z := by
  simp only [vecPi_def, abs_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.mul_rpow (abs_nonneg (w i)) (abs_nonneg (z i))

/-- `vecPi` on a constant vector equals `|c|` when `0 < k`. -/
theorem vecPi_const {k : ℕ} (hk : 0 < k) (c : ℝ) : vecPi (fun _ : Fin k ↦ c) = |c| := by
  rw [vecPi_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
    one_div_mul_cancel (Nat.cast_ne_zero.2 hk.ne'), Real.rpow_one]

/-- `vecPi` of the zero vector vanishes when `0 < k`. -/
theorem vecPi_zero {k : ℕ} (hk : 0 < k) : vecPi (0 : Fin k → ℝ) = 0 := by
  rw [vecPi_def]
  simp [hk.ne']

/-- Scalar multiplication scales `vecPi` by `|c|` when `0 < k`. -/
theorem vecPi_smul {k : ℕ} (hk : 0 < k) (c : ℝ) (z : Fin k → ℝ) :
    vecPi (c • z) = |c| * vecPi z := by
  rw [show c • z = fun i ↦ c * z i from rfl, vecPi_mul, vecPi_const hk c]

/-- Nonnegative scalar multiplication scales `vecPi` by `c` when `0 < k`. -/
theorem vecPi_smul_of_nonneg {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) (z : Fin k → ℝ) :
    vecPi (c • z) = c * vecPi z := by
  rw [vecPi_smul hk c z, abs_of_nonneg hc]

/-- `vecPi` commutes with coordinatewise inversion. -/
theorem vecPi_inv {k : ℕ} (z : Fin k → ℝ) : vecPi (fun i ↦ (z i)⁻¹) = (vecPi z)⁻¹ := by
  simp only [vecPi_def, abs_inv]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.inv_rpow (abs_nonneg (z i)) _

/-- `vecPi` commutes with coordinatewise division. -/
theorem vecPi_div {k : ℕ} (w z : Fin k → ℝ) :
    vecPi (fun i ↦ w i / z i) = vecPi w / vecPi z := by
  simp only [div_eq_mul_inv, vecPi_mul, vecPi_inv]

/-- Taking coordinatewise absolute values preserves `vecPi`. -/
@[simp]
theorem vecPi_abs {k : ℕ} (z : Fin k → ℝ) : vecPi (fun i ↦ |z i|) = vecPi z := by
  simp only [vecPi_def, abs_abs]

/-- Negation preserves `vecPi`. -/
@[simp, grind =]
theorem vecPi_neg {k : ℕ} (z : Fin k → ℝ) : vecPi (-z) = vecPi z := by
  simp only [vecPi_def, Pi.neg_apply, abs_neg]

/-- Taking coordinatewise absolute values preserves `vecPiPrime`. -/
@[simp]
theorem vecPiPrime_abs {k : ℕ} (z : Fin k → ℝ) : vecPiPrime (fun i ↦ |z i|) = vecPiPrime z := by
  simp only [vecPiPrime_def, abs_abs]

/-- Negation preserves `vecPiPrime`. -/
@[simp, grind =]
theorem vecPiPrime_neg {k : ℕ} (z : Fin k → ℝ) : vecPiPrime (-z) = vecPiPrime z := by
  simp only [vecPiPrime_def, Pi.neg_apply, abs_neg]

/-- `vecPi` is invariant under reindexing along any equivalence `Fin k₁ ≃ Fin k₂`. -/
@[simp, grind =]
theorem vecPi_comp_equiv {k₁ k₂ : ℕ} (z : Fin k₂ → ℝ) (e : Fin k₁ ≃ Fin k₂) :
    vecPi (z ∘ e) = vecPi z := by
  obtain rfl : k₁ = k₂ := by simpa using Fintype.card_congr e
  simpa only [vecPi_def, Function.comp_apply] using
    Fintype.prod_equiv e (fun i ↦ |z (e i)| ^ ((1 : ℝ) / k₁))
      (fun j ↦ |z j| ^ ((1 : ℝ) / k₁)) fun _ ↦ rfl

/-- `vecPiPrime` is invariant under reindexing along any equivalence `Fin k₁ ≃ Fin k₂`. -/
@[simp, grind =]
theorem vecPiPrime_comp_equiv {k₁ k₂ : ℕ} (z : Fin k₂ → ℝ) (e : Fin k₁ ≃ Fin k₂) :
    vecPiPrime (z ∘ e) = vecPiPrime z := by
  obtain rfl : k₁ = k₂ := by simpa using Fintype.card_congr e
  simpa only [vecPiPrime_def, Function.comp_apply] using
    Fintype.prod_equiv e (fun i ↦ (max 1 |z (e i)|) ^ ((1 : ℝ) / k₁))
      (fun j ↦ (max 1 |z j|) ^ ((1 : ℝ) / k₁)) fun _ ↦ rfl

/-- For `k = 1`, `vecPi z` equals `|z 0|`. -/
@[simp]
theorem vecPi_fin_one (z : Fin 1 → ℝ) : vecPi z = |z 0| := by
  simp [vecPi_def]

/-- For `k = 1`, `vecPiPrime z` equals `max 1 |z 0|`. -/
@[simp]
theorem vecPiPrime_fin_one (z : Fin 1 → ℝ) : vecPiPrime z = max 1 |z 0| := by
  simp [vecPiPrime_def]

/-- `vecPi` of the constant vector `1` is `1`. -/
@[simp]
theorem vecPi_one {k : ℕ} : vecPi (1 : Fin k → ℝ) = 1 := by
  simp [vecPi_def]

/-- `vecPiPrime` of the zero vector is `1`. -/
@[simp]
theorem vecPiPrime_zero {k : ℕ} : vecPiPrime (0 : Fin k → ℝ) = 1 := by
  simp [vecPiPrime_def]

/-- `vecPiPrime` of the constant vector `1` is `1`. -/
@[simp]
theorem vecPiPrime_one {k : ℕ} : vecPiPrime (1 : Fin k → ℝ) = 1 := by
  simp [vecPiPrime_def]

/-- Monotonicity of `vecPi` under coordinatewise absolute-value bounds. -/
theorem vecPi_mono {k : ℕ} {w z : Fin k → ℝ} (h : ∀ i, |w i| ≤ |z i|) :
    vecPi w ≤ vecPi z := by
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
  exact Real.rpow_le_rpow (abs_nonneg _) (h i) (by positivity)

/-- Monotonicity of `vecPiPrime` under coordinatewise absolute-value bounds. -/
theorem vecPiPrime_mono {k : ℕ} {w z : Fin k → ℝ} (h : ∀ i, |w i| ≤ |z i|) :
    vecPiPrime w ≤ vecPiPrime z := by
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
  exact Real.rpow_le_rpow (by positivity) (max_le_max_left 1 (h i)) (by positivity)

/-- When every coordinate satisfies `1 ≤ |z i|`, `vecPiPrime z = vecPi z`. -/
theorem vecPiPrime_eq_vecPi_of_one_le {k : ℕ} {z : Fin k → ℝ} (hz : ∀ i, 1 ≤ |z i|) :
    vecPiPrime z = vecPi z := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [max_eq_right (hz i)]

/-- `vecPi z` is strictly positive if and only if every coordinate of `z` is nonzero. -/
theorem vecPi_pos_iff {k : ℕ} {z : Fin k → ℝ} : 0 < vecPi z ↔ ∀ i, z i ≠ 0 := by
  constructor
  · intro h i hi
    have hk : 0 < k := Fin.pos i
    have hfac : |z i| ^ ((1 : ℝ) / k) = 0 := by
      simp [hi, hk.ne']
    have hprod : vecPi z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hfac
    linarith
  · intro h
    exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.2 (h i)) _

/-- `vecPi z = 0` if and only if some coordinate of `z` vanishes. -/
theorem vecPi_eq_zero_iff {k : ℕ} {z : Fin k → ℝ} : vecPi z = 0 ↔ ∃ i, z i = 0 := by
  rw [← not_iff_not, not_exists]
  constructor
  · intro hne
    exact vecPi_pos_iff.1 ((vecPi_nonneg z).lt_of_ne' hne)
  · intro hne
    exact (vecPi_pos_iff.2 hne).ne'

/-- For `0 < k`, the geometric mean `vecPi z` is at most the sup norm `‖z‖`. -/
theorem vecPi_le_norm {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ) : vecPi z ≤ ‖z‖ := by
  have hcoord : ∀ i : Fin k, |z i| ^ ((1 : ℝ) / k) ≤ ‖z‖ ^ ((1 : ℝ) / k) := fun i ↦
    Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i)
      (by positivity)
  calc
    vecPi z ≤ ∏ _i : Fin k, ‖z‖ ^ ((1 : ℝ) / k) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦ hcoord i
    _ = (‖z‖ ^ ((1 : ℝ) / k)) ^ k := by simp
    _ = ‖z‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
          one_div_mul_cancel (Nat.cast_ne_zero.2 hk.ne'), Real.rpow_one]

/-- For `0 < k` and any `z : Fin k → ℝ`, `‖z‖ ^ ((1 : ℝ) / k) ≤ vecPiPrime z`. -/
theorem norm_rpow_le_vecPiPrime {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ) :
    ‖z‖ ^ ((1 : ℝ) / k) ≤ vecPiPrime z := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.univ.exists_max_image (fun i : Fin k ↦ |z i|) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hnorm : ‖z‖ ≤ |z i₀| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg (z i₀))).2 fun i ↦ by
      simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
  have hstep : ‖z‖ ^ ((1 : ℝ) / k) ≤ (max 1 |z i₀|) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (norm_nonneg z) (hnorm.trans (le_max_right 1 _)) (by positivity)
  have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (max 1 |z i|) ^ ((1 : ℝ) / k) :=
    Finset.one_le_prod₀ fun i _ ↦ Real.one_le_rpow (le_max_left 1 |z i|) (by positivity)
  calc
    ‖z‖ ^ ((1 : ℝ) / k) ≤ (max 1 |z i₀|) ^ ((1 : ℝ) / k) := hstep
    _ ≤ (max 1 |z i₀|) ^ ((1 : ℝ) / k) *
          ∏ i ∈ Finset.univ.erase i₀, (max 1 |z i|) ^ ((1 : ℝ) / k) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hrest
    _ = vecPiPrime z := by
        rw [vecPiPrime_def]
        exact Finset.mul_prod_erase Finset.univ (fun i ↦ (max 1 |z i|) ^ ((1 : ℝ) / k))
          (Finset.mem_univ i₀)

/-- For `0 < k` and `z : Fin k → ℝ` with `1 ≤ ‖z‖`, `vecPiPrime z ≤ ‖z‖`. -/
theorem vecPiPrime_le_norm {k : ℕ} (hk : 0 < k) {z : Fin k → ℝ} (hz : 1 ≤ ‖z‖) :
    vecPiPrime z ≤ ‖z‖ := by
  have hcoord : ∀ i : Fin k, (max 1 |z i|) ^ ((1 : ℝ) / k) ≤ ‖z‖ ^ ((1 : ℝ) / k) := fun i ↦
    Real.rpow_le_rpow (by positivity)
      (max_le hz (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i)) (by positivity)
  calc
    vecPiPrime z ≤ ∏ _i : Fin k, ‖z‖ ^ ((1 : ℝ) / k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ hcoord i
    _ = (‖z‖ ^ ((1 : ℝ) / k)) ^ k := by simp
    _ = ‖z‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
          one_div_mul_cancel (Nat.cast_ne_zero.2 hk.ne'), Real.rpow_one]

/-- Every nonzero integer vector `z : Fin k → ℤ` has sup norm at least `1`. -/
theorem one_le_norm_of_int_ne_zero {k : ℕ} {z : Fin k → ℤ} (hz : z ≠ 0) :
    (1 : ℝ) ≤ ‖z‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  have hj1 : (1 : ℝ) ≤ |(z j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  exact hj1.trans (by simpa [Int.norm_eq_abs] using norm_le_pi_norm z j)

/-- For `0 < k` and any integer vector `z : Fin k → ℤ`, `‖z‖ ^ ((1 : ℝ) / k) ≤ vecPiPrime z`. -/
theorem norm_rpow_le_vecPiPrime_of_int {k : ℕ} (hk : 0 < k) (z : Fin k → ℤ) :
    ‖z‖ ^ ((1 : ℝ) / k) ≤ vecPiPrime (fun i ↦ (z i : ℝ)) := by
  simpa only [TauCeti.pi_norm_intCast_real] using norm_rpow_le_vecPiPrime hk (fun i ↦ (z i : ℝ))

/-- For `0 < k` and a nonzero integer vector `z : Fin k → ℤ`, `vecPiPrime z ≤ ‖z‖`. -/
theorem vecPiPrime_le_norm_of_int {k : ℕ} (hk : 0 < k) {z : Fin k → ℤ} (hz : z ≠ 0) :
    vecPiPrime (fun i ↦ (z i : ℝ)) ≤ ‖z‖ := by
  have h1 : (1 : ℝ) ≤ ‖fun i ↦ (z i : ℝ)‖ := by
    rw [TauCeti.pi_norm_intCast_real]
    exact one_le_norm_of_int_ne_zero hz
  simpa only [TauCeti.pi_norm_intCast_real] using vecPiPrime_le_norm hk h1


/-! ### Ordinary and Multiplicative Diophantine Exponents -/


section Exponents

/-- Approximation-bound predicate for the ordinary Diophantine exponent: there exist arbitrarily
large `t` and integer vectors `x ≠ 0`, `y` satisfying `|xⱼ| ≤ t` and `|(Θ x - y)ᵢ| ≤ t ^ (-γ)`
coordinatewise. -/
def diophantineApproximationBound {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) : Prop :=
  ∀ t₀ : ℝ, ∃ t > t₀, ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
    x ≠ 0 ∧ (∀ j, |(x j : ℝ)| ≤ t) ∧ ∀ i, |∑ j, Θ i j * x j - y i| ≤ t ^ (-γ)

/-- Definitional unfolding of `diophantineApproximationBound`. -/
theorem diophantineApproximationBound_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    diophantineApproximationBound Θ γ ↔
      ∀ t₀ : ℝ, ∃ t > t₀, ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
        x ≠ 0 ∧ (∀ j, |(x j : ℝ)| ≤ t) ∧ ∀ i, |∑ j, Θ i j * x j - y i| ≤ t ^ (-γ) :=
  Iff.rfl

/-- The ordinary Diophantine exponent $\omega(\Theta)$ of an `n × m` real matrix $\Theta$,
defined as the supremum in `ℝ≥0∞` of real $\gamma$ satisfying
`diophantineApproximationBound Θ γ`. -/
noncomputable def diophantineExponent {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : diophantineApproximationBound Θ γ), ENNReal.ofReal γ

/-- Definitional unfolding of `diophantineExponent`. -/
theorem diophantineExponent_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    diophantineExponent Θ =
      ⨆ (γ : ℝ) (_ : diophantineApproximationBound Θ γ), ENNReal.ofReal γ :=
  (rfl)

/-- Approximation-bound predicate for the multiplicative Diophantine exponent: there exist
arbitrarily large `t` and integer vectors `x ≠ 0`, `y` satisfying `Π'(x) ≤ t` and
`Π(Θ x - y) ≤ t ^ (-γ)`. -/
def multDiophantineApproximationBound {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    Prop :=
  ∀ t₀ : ℝ, ∃ t > t₀, ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
    x ≠ 0 ∧ vecPiPrime (fun j ↦ (x j : ℝ)) ≤ t ∧
      vecPi (fun i ↦ ∑ j, Θ i j * x j - y i) ≤ t ^ (-γ)

/-- Definitional unfolding of `multDiophantineApproximationBound`. -/
theorem multDiophantineApproximationBound_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) :
    multDiophantineApproximationBound Θ γ ↔
      ∀ t₀ : ℝ, ∃ t > t₀, ∃ (x : Fin m → ℤ) (y : Fin n → ℤ),
        x ≠ 0 ∧ vecPiPrime (fun j ↦ (x j : ℝ)) ≤ t ∧
          vecPi (fun i ↦ ∑ j, Θ i j * x j - y i) ≤ t ^ (-γ) :=
  Iff.rfl

/-- The multiplicative Diophantine exponent $\omega_\times(\Theta)$ of an `n × m` real matrix
$\Theta$, defined as the supremum in `ℝ≥0∞` of real $\gamma$ satisfying
`multDiophantineApproximationBound Θ γ`. -/
noncomputable def multDiophantineExponent {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : multDiophantineApproximationBound Θ γ), ENNReal.ofReal γ

/-- Definitional unfolding of `multDiophantineExponent`. -/
theorem multDiophantineExponent_def {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    multDiophantineExponent Θ =
      ⨆ (γ : ℝ) (_ : multDiophantineApproximationBound Θ γ), ENNReal.ofReal γ :=
  (rfl)

/-- Any nonzero integer vector `x` bounded coordinatewise by `t` forces `1 ≤ t`. -/
private theorem one_le_of_diophantine {m : ℕ} {x : Fin m → ℤ} {t : ℝ} (hx : x ≠ 0)
    (ht : ∀ j, |(x j : ℝ)| ≤ t) : 1 ≤ t := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact (by exact_mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ |(x j : ℝ)|).trans (ht j)

/-- Any bound `vecPiPrime z ≤ t` forces `1 ≤ t`. -/
private theorem one_le_of_multDiophantine {m : ℕ} {z : Fin m → ℝ} {t : ℝ}
    (ht : vecPiPrime z ≤ t) : 1 ≤ t :=
  (one_le_vecPiPrime z).trans ht

/-- Decreasing the exponent relaxes `diophantineApproximationBound`. -/
theorem antitone_diophantineApproximationBound {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Antitone (diophantineApproximationBound Θ) := by
  intro γ₁ γ₂ hγ hbound t₀
  obtain ⟨t, ht, x, y, hx, hxt, hyt⟩ := hbound t₀
  have ht1 : 1 ≤ t := one_le_of_diophantine hx hxt
  refine ⟨t, ht, x, y, hx, hxt, fun i ↦ (hyt i).trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg hγ)

/-- Decreasing the exponent relaxes `multDiophantineApproximationBound`. -/
theorem antitone_multDiophantineApproximationBound {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    Antitone (multDiophantineApproximationBound Θ) := by
  intro γ₁ γ₂ hγ hbound t₀
  obtain ⟨t, ht, x, y, hx, hxt, hyt⟩ := hbound t₀
  have ht1 : 1 ≤ t := one_le_of_multDiophantine hxt
  refine ⟨t, ht, x, y, hx, hxt, hyt.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg hγ)

/-- Any `γ` satisfying `diophantineApproximationBound Θ γ` gives `ENNReal.ofReal γ ≤ ω(Θ)`. -/
theorem le_diophantineExponent {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (h : diophantineApproximationBound Θ γ) : ENNReal.ofReal γ ≤ diophantineExponent Θ :=
  le_iSup_of_le γ (le_iSup_of_le h le_rfl)

/-- Upper bound criterion for `diophantineExponent Θ`. -/
theorem diophantineExponent_le_iff {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ} {a : ℝ≥0∞} :
    diophantineExponent Θ ≤ a ↔
      ∀ γ : ℝ, diophantineApproximationBound Θ γ → ENNReal.ofReal γ ≤ a := by
  simp [diophantineExponent]

/-- Any real `γ` with `ENNReal.ofReal γ < diophantineExponent Θ` satisfies
`diophantineApproximationBound Θ γ`. -/
theorem exists_diophantineApprox_of_lt {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (h : ENNReal.ofReal γ < diophantineExponent Θ) : diophantineApproximationBound Θ γ := by
  rw [diophantineExponent_def, lt_iSup_iff] at h
  obtain ⟨γ', hγ'⟩ := h
  rw [lt_iSup_iff] at hγ'
  obtain ⟨hbound, hlt⟩ := hγ'
  exact antitone_diophantineApproximationBound Θ (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le hbound

/-- If every `γ' < γ` satisfies `diophantineApproximationBound Θ γ'`, then
`ENNReal.ofReal γ ≤ diophantineExponent Θ`. -/
theorem ofReal_le_diophantineExponent_of_forall_lt {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ}
    {γ : ℝ} (h : ∀ γ' < γ, diophantineApproximationBound Θ γ') :
    ENNReal.ofReal γ ≤ diophantineExponent Θ := by
  refine le_of_forall_lt fun c hc ↦ ?_
  have hctop : c ≠ ⊤ := hc.ne_top
  rw [ENNReal.lt_ofReal_iff_toReal_lt hctop] at hc
  obtain ⟨γ', hcw, hγ'⟩ := exists_between hc
  calc
    c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
    _ < ENNReal.ofReal γ' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hcw
    _ ≤ diophantineExponent Θ := le_diophantineExponent (h γ' hγ')

/-- Any `γ` satisfying `multDiophantineApproximationBound Θ γ` gives
`ENNReal.ofReal γ ≤ ω_×(Θ)`. -/
theorem le_multDiophantineExponent {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (h : multDiophantineApproximationBound Θ γ) :
    ENNReal.ofReal γ ≤ multDiophantineExponent Θ :=
  le_iSup_of_le γ (le_iSup_of_le h le_rfl)

/-- Upper bound criterion for `multDiophantineExponent Θ`. -/
theorem multDiophantineExponent_le_iff {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ} {a : ℝ≥0∞} :
    multDiophantineExponent Θ ≤ a ↔
      ∀ γ : ℝ, multDiophantineApproximationBound Θ γ → ENNReal.ofReal γ ≤ a := by
  simp [multDiophantineExponent]

/-- Any real `γ` with `ENNReal.ofReal γ < multDiophantineExponent Θ` satisfies
`multDiophantineApproximationBound Θ γ`. -/
theorem exists_multDiophantineApprox_of_lt {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (h : ENNReal.ofReal γ < multDiophantineExponent Θ) :
    multDiophantineApproximationBound Θ γ := by
  rw [multDiophantineExponent_def, lt_iSup_iff] at h
  obtain ⟨γ', hγ'⟩ := h
  rw [lt_iSup_iff] at hγ'
  obtain ⟨hbound, hlt⟩ := hγ'
  exact antitone_multDiophantineApproximationBound Θ
    (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le hbound

/-- If every `γ' < γ` satisfies `multDiophantineApproximationBound Θ γ'`, then
`ENNReal.ofReal γ ≤ multDiophantineExponent Θ`. -/
theorem ofReal_le_multDiophantineExponent_of_forall_lt {n m : ℕ} {Θ : Matrix (Fin n) (Fin m) ℝ}
    {γ : ℝ} (h : ∀ γ' < γ, multDiophantineApproximationBound Θ γ') :
    ENNReal.ofReal γ ≤ multDiophantineExponent Θ := by
  refine le_of_forall_lt fun c hc ↦ ?_
  have hctop : c ≠ ⊤ := hc.ne_top
  rw [ENNReal.lt_ofReal_iff_toReal_lt hctop] at hc
  obtain ⟨γ', hcw, hγ'⟩ := exists_between hc
  calc
    c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
    _ < ENNReal.ofReal γ' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hcw
    _ ≤ multDiophantineExponent Θ := le_multDiophantineExponent (h γ' hγ')

/-! ### Trivial Inequalities for Diophantine Exponents -/

/-- **Dirichlet's lower bound**: for every `n × m` real matrix `Θ` with `0 < m` and `0 < n`,
`(m : ℝ≥0∞) / n ≤ diophantineExponent Θ`. -/
theorem div_le_diophantineExponent {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) : (m : ℝ≥0∞) / n ≤ diophantineExponent Θ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbound : diophantineApproximationBound Θ ((m : ℝ) / n) := by
    intro t₀
    set t : ℝ := max t₀ 1 + 1
    have ht₀ : t₀ < t := by simp only [t]; linarith [le_max_left t₀ 1]
    have ht₁ : 1 < t := by simp only [t]; linarith [le_max_right t₀ 1]
    obtain ⟨x, y, hx, hxt, hyt⟩ := Θ.dirichlet_linearForms ht₁
    refine ⟨t, ht₀, x, y, hx, hxt, fun i ↦ ?_⟩
    simpa [Fintype.card_fin, neg_div] using hyt i
  have hof : ENNReal.ofReal ((m : ℝ) / n) ≤ diophantineExponent Θ := le_diophantineExponent hbound
  rwa [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at hof

/-- For every `n × m` real matrix `Θ` with `0 < m` and `0 < n`,
`diophantineExponent Θ ≤ multDiophantineExponent Θ`. -/
theorem diophantineExponent_le_multDiophantineExponent {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) : diophantineExponent Θ ≤ multDiophantineExponent Θ := by
  refine diophantineExponent_le_iff.2 fun γ hγ ↦ le_multDiophantineExponent ?_
  intro t₀
  obtain ⟨t, ht₀, x, y, hx, hxt, hyt⟩ := hγ t₀
  have ht1 : 1 ≤ t := one_le_of_diophantine hx hxt
  have hxnorm : ‖x‖ ≤ t := by
    rw [← TauCeti.pi_norm_intCast_real]
    exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans ht1)).2 hxt
  have hpi' : vecPiPrime (fun j ↦ (x j : ℝ)) ≤ t :=
    (vecPiPrime_le_norm_of_int hm hx).trans hxnorm
  have hpi : vecPi (fun i ↦ ∑ j, Θ i j * x j - y i) ≤ t ^ (-γ) := by
    have htpos : 0 ≤ t ^ (-γ) := Real.rpow_nonneg (zero_le_one.trans ht1) _
    exact (vecPi_le_norm hn _).trans ((pi_norm_le_iff_of_nonneg htpos).2 hyt)
  exact ⟨t, ht₀, x, y, hx, hpi', hpi⟩

/-- When `n = 1` and `0 < m`, `multDiophantineExponent Θ ≤ (m : ℝ≥0∞) * diophantineExponent Θ`. -/
theorem multDiophantineExponent_le_mul_diophantineExponent {n m : ℕ} (hm : 0 < m) (hn : n = 1)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    multDiophantineExponent Θ ≤ (m : ℝ≥0∞) * diophantineExponent Θ := by
  subst hn
  refine multDiophantineExponent_le_iff.2 fun γ hγ ↦ ?_
  have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hbound : diophantineApproximationBound Θ (γ / m) := by
    intro t₀
    set M : ℝ := max t₀ 1
    have hM1 : 1 ≤ M := le_max_right t₀ 1
    set s₀ : ℝ := M ^ ((1 : ℝ) / m)
    have hs₀1 : 1 ≤ s₀ := Real.one_le_rpow hM1 (by positivity)
    obtain ⟨s, hs₀, x, y, hx, hsx, hsy⟩ := hγ s₀
    have hs1 : 1 < s := hs₀1.trans_lt hs₀
    have hspos : 0 < s := zero_lt_one.trans hs1
    refine ⟨s ^ m, ?_, x, y, hx, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hs₀pow : s₀ ^ m = M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hM1),
          one_div_mul_cancel hm_real, Real.rpow_one]
      calc
        t₀ ≤ M := le_max_left t₀ 1
        _ = s₀ ^ m := hs₀pow.symm
        _ < s ^ m := pow_lt_pow_left₀ hs₀ (zero_le_one.trans hs₀1) hm.ne'
    · have hnorm_rpow : ‖x‖ ^ ((1 : ℝ) / m) ≤ s :=
        (norm_rpow_le_vecPiPrime_of_int hm x).trans hsx
      have hnorm_le : ‖x‖ ≤ s ^ m := by
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg x) _) hnorm_rpow m
        rwa [← Real.rpow_natCast (‖x‖ ^ ((1 : ℝ) / m)),
          ← Real.rpow_mul (norm_nonneg x), one_div_mul_cancel hm_real, Real.rpow_one] at hpow
      have hj : |(x j : ℝ)| ≤ ‖x‖ := by
        simpa [Int.norm_eq_abs] using norm_le_pi_norm x j
      exact hj.trans hnorm_le
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hvec : |∑ j, Θ 0 j * x j - y 0| = vecPi (fun i ↦ ∑ j, Θ i j * x j - y i) := by
        rw [vecPi_fin_one]
      rw [hvec]
      refine hsy.trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hspos.le, mul_neg, mul_div_cancel₀ γ hm_real]
  have hle : ENNReal.ofReal (γ / m) ≤ diophantineExponent Θ := le_diophantineExponent hbound
  calc
    ENNReal.ofReal γ = ENNReal.ofReal ((m : ℝ) * (γ / m)) := by
      rw [mul_div_cancel₀ γ hm_real]
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (γ / m) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    _ ≤ (m : ℝ≥0∞) * diophantineExponent Θ := mul_le_mul_of_nonneg_left hle zero_le

/-- Every matrix has `multDiophantineExponent Θ ≤ ⊤`. -/
theorem multDiophantineExponent_le_top {n m : ℕ} (Θ : Matrix (Fin n) (Fin m) ℝ) :
    multDiophantineExponent Θ ≤ ⊤ :=
  le_top

/-! ### Separation Witness for `n = 2, m = 1` -/

/-- A `2 × 1` witness matrix with column `(√2, 0)ᵀ`, illustrating strict separation
`ω(Θ₀) = 1 < ⊤ = ω_×(Θ₀)` when `n ≥ 2`. -/
noncomputable def sqrtTwoZero : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![Real.sqrt 2, 0] i

/-- Entrywise evaluation of `sqrtTwoZero`. -/
@[simp, grind =]
theorem sqrtTwoZero_apply (i : Fin 2) (j : Fin 1) :
    sqrtTwoZero i j = ![Real.sqrt 2, 0] i :=
  (rfl)

/-- Algebraic lower bound for rational approximation to `√2`: for integers `x ≠ 0` and `y`,
`1 / (4 * |x|) ≤ |√2 * x - y|`. -/
private theorem one_div_four_abs_le_sqrt_two_mul_sub {x y : ℤ} (hx : x ≠ 0) :
    1 / (4 * |(x : ℝ)|) ≤ |Real.sqrt 2 * x - y| := by
  have hx0 : (x : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx
  have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  by_cases hbig : 1 ≤ |Real.sqrt 2 * x - y|
  · have hle1 : 1 / (4 * |(x : ℝ)|) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hle1.trans hbig
  · push Not at hbig
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hplus : |Real.sqrt 2 * x + y| ≤ 4 * |(x : ℝ)| := by
      have hid : Real.sqrt 2 * x + y = 2 * (Real.sqrt 2 * x) - (Real.sqrt 2 * x - y) := by ring
      rw [hid]
      calc
        |2 * (Real.sqrt 2 * x) - (Real.sqrt 2 * x - y)|
            ≤ |2 * (Real.sqrt 2 * x)| + |Real.sqrt 2 * x - y| := abs_sub _ _
        _ ≤ 2 * (Real.sqrt 2 * |(x : ℝ)|) + 1 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (Real.sqrt_nonneg 2)]
            linarith
        _ ≤ 2 * ((3 / 2 : ℝ) * |(x : ℝ)|) + |(x : ℝ)| := by
            have hmul : Real.sqrt 2 * |(x : ℝ)| ≤ (3 / 2 : ℝ) * |(x : ℝ)| :=
              mul_le_mul_of_nonneg_right hsqrt_lt.le (abs_nonneg _)
            linarith
        _ = 4 * |(x : ℝ)| := by ring
    have hne : (2 * x ^ 2 - y ^ 2 : ℤ) ≠ 0 := by
      intro hzero
      have hsq : ((y : ℝ) / x) ^ 2 = 2 := by
        have hzeroR : (2 : ℝ) * (x : ℝ) ^ 2 - (y : ℝ) ^ 2 = 0 := by exact_mod_cast hzero
        field_simp
        linarith
      have habs : Real.sqrt 2 = ((|(y : ℚ) / x| : ℚ) : ℝ) := by
        rw [← hsq, Real.sqrt_sq_eq_abs]
        push_cast
        rfl
      exact irrational_sqrt_two ⟨|(y : ℚ) / x|, habs.symm⟩
    have hprod_ge : (1 : ℝ) ≤ |(Real.sqrt 2 * x - y) * (Real.sqrt 2 * x + y)| := by
      have hid : (Real.sqrt 2 * x - y) * (Real.sqrt 2 * x + y) =
          ((2 * x ^ 2 - y ^ 2 : ℤ) : ℝ) := by
        push_cast
        ring_nf
        norm_num
        ring
      rw [hid]
      exact_mod_cast Int.one_le_abs hne
    rw [abs_mul] at hprod_ge
    have hmul_le : |Real.sqrt 2 * x - y| * |Real.sqrt 2 * x + y| ≤
        |Real.sqrt 2 * x - y| * (4 * |(x : ℝ)|) :=
      mul_le_mul_of_nonneg_left hplus (abs_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    exact hprod_ge.trans hmul_le

/-- The ordinary Diophantine exponent of `sqrtTwoZero` is `1`. -/
theorem diophantineExponent_sqrtTwoZero : diophantineExponent sqrtTwoZero = 1 := by
  refine le_antisymm ?_ ?_
  · refine diophantineExponent_le_iff.2 fun γ hγ ↦ ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hγ1 ↦ ?_)
    have hgap : 0 < γ - 1 := sub_pos.2 hγ1
    set t₀ : ℝ := max 1 (4 ^ (γ - 1)⁻¹)
    obtain ⟨t, ht₀, x, y, hx, hxt, hyt⟩ := hγ t₀
    have ht_large : 4 ^ (γ - 1)⁻¹ < t := (le_max_right 1 _).trans_lt ht₀
    have ht1 : 1 < t := (le_max_left 1 _).trans_lt ht₀
    have htpos : 0 < t := zero_lt_one.trans ht1
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun j ↦ by simp [Subsingleton.elim j 0, h0])
    have hxt0 : |(x 0 : ℝ)| ≤ t := hxt 0
    have hlower : 1 / (4 * t) ≤ |Real.sqrt 2 * x 0 - y 0| := by
      refine le_trans ?_ (one_div_four_abs_le_sqrt_two_mul_sub hx0)
      have hx_pos : (0 : ℝ) < |(x 0 : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hx0)
      gcongr
    have hupper : |Real.sqrt 2 * x 0 - y 0| ≤ t ^ (-γ) := by
      simpa using hyt 0
    have hle_pow : t ^ (γ - 1) ≤ 4 := by
      have h1 : 1 / (4 * t) ≤ t ^ (-γ) := hlower.trans hupper
      rw [one_div, Real.rpow_neg htpos.le, inv_le_inv₀ (by positivity) (by positivity)] at h1
      have hsub : t ^ (γ - 1) = t ^ γ * t⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add htpos, Real.rpow_neg_one]
      rw [hsub]
      calc
        t ^ γ * t⁻¹ ≤ (4 * t) * t⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 htpos.le)
        _ = 4 := by field_simp [htpos.ne']
    have hlt_pow : 4 < t ^ (γ - 1) := by
      calc
        4 = (4 ^ (γ - 1)⁻¹) ^ (γ - 1) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hgap.ne', Real.rpow_one]
        _ < t ^ (γ - 1) := Real.rpow_lt_rpow (by positivity) ht_large hgap
    linarith
  · rw [← ENNReal.ofReal_one]
    refine le_diophantineExponent fun t₀ ↦ ?_
    set t : ℝ := max t₀ 1 + 1
    have ht₀ : t₀ < t := by simp only [t]; linarith [le_max_left t₀ 1]
    have ht₁ : 1 < t := by simp only [t]; linarith [le_max_right t₀ 1]
    obtain ⟨x, y₀, hx, hxt, hyt⟩ :=
      (Matrix.of fun (_ _ : Fin 1) ↦ Real.sqrt 2).dirichlet_linearForms ht₁
    refine ⟨t, ht₀, x, ![y₀ 0, 0], hx, hxt, fun i ↦ ?_⟩
    fin_cases i
    · simpa [Real.rpow_neg_one] using hyt 0
    · simp only [Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, sqrtTwoZero_apply,
        Real.rpow_neg_one]
      norm_num
      exact zero_le_one.trans ht₁.le

/-- The multiplicative Diophantine exponent of `sqrtTwoZero` is `⊤`. -/
theorem multDiophantineExponent_sqrtTwoZero : multDiophantineExponent sqrtTwoZero = ⊤ := by
  refine top_unique ?_
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun k ↦ ?_
  rw [← ENNReal.ofReal_natCast]
  refine le_multDiophantineExponent fun t₀ ↦ ?_
  set t : ℝ := max t₀ 1 + 1
  have ht₀ : t₀ < t := by simp only [t]; linarith [le_max_left t₀ 1]
  have ht₁ : 1 ≤ t := by simp only [t]; linarith [le_max_right t₀ 1]
  refine ⟨t, ht₀, ![1], ![0, 0], ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simpa [vecPiPrime_fin_one] using ht₁
  · have hzero : vecPi (fun i ↦ ∑ j, sqrtTwoZero i j * ((![1] : Fin 1 → ℤ) j : ℝ) -
        ((![0, 0] : Fin 2 → ℤ) i : ℝ)) = 0 :=
      vecPi_eq_zero_iff.2 ⟨1, by simp⟩
    rw [hzero]
    exact Real.rpow_nonneg (zero_le_one.trans ht₁) _

/-- `sqrtTwoZero` witnesses strict inequality `ω(Θ₀) < ω_×(Θ₀)` for `n = 2, m = 1`. -/
theorem diophantineExponent_lt_multDiophantineExponent_sqrtTwoZero :
    diophantineExponent sqrtTwoZero < multDiophantineExponent sqrtTwoZero := by
  rw [diophantineExponent_sqrtTwoZero, multDiophantineExponent_sqrtTwoZero]
  exact ENNReal.one_lt_top

end Exponents


/-! ### The Dyson–German Transference Map -/


/-- The Dyson–German transference map on `ℝ≥0∞`:
$$w \mapsto \frac{n w + n - 1}{(m - 1) w + m},$$
extended to $w = \top$ as $\top$ when $m = 1$ and $n / (m - 1)$ when $m \neq 1$. -/
noncomputable def dysonTransferenceMap (m n : ℕ) (w : ℝ≥0∞) : ℝ≥0∞ :=
  if w = ⊤ then
    if m = 1 then ⊤ else (n : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞)
  else
    ((n : ℝ≥0∞) * w + ((n - 1 : ℕ) : ℝ≥0∞)) / (((m - 1 : ℕ) : ℝ≥0∞) * w + m)

/-- Definitional unfolding of `dysonTransferenceMap`. -/
theorem dysonTransferenceMap_def (m n : ℕ) (w : ℝ≥0∞) :
    dysonTransferenceMap m n w =
      if w = ⊤ then
        if m = 1 then ⊤ else (n : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞)
      else
        ((n : ℝ≥0∞) * w + ((n - 1 : ℕ) : ℝ≥0∞)) / (((m - 1 : ℕ) : ℝ≥0∞) * w + m) :=
  (rfl)

/-- Evaluation of `dysonTransferenceMap` at `⊤`. -/
@[simp, grind =]
theorem dysonTransferenceMap_top (m n : ℕ) :
    dysonTransferenceMap m n ⊤ =
      if m = 1 then ⊤ else (n : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
  simp [dysonTransferenceMap]

/-- For `m = 1` and `0 < n`, `dysonTransferenceMap 1 n w = n * w + (n - 1)`. -/
theorem dysonTransferenceMap_one_left {n : ℕ} (hn : 0 < n) (w : ℝ≥0∞) :
    dysonTransferenceMap 1 n w = (n : ℝ≥0∞) * w + ((n - 1 : ℕ) : ℝ≥0∞) := by
  by_cases hw : w = ⊤
  · subst hw
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [ENNReal.mul_top hn0]
  · simp [dysonTransferenceMap, hw]

/-- For `m = 1` and `n = 1`, `dysonTransferenceMap 1 1` is the identity map. -/
@[simp]
theorem dysonTransferenceMap_one_one (w : ℝ≥0∞) : dysonTransferenceMap 1 1 w = w := by
  simp [dysonTransferenceMap_one_left Nat.one_pos]

/-- Evaluation of `dysonTransferenceMap m n` at `ENNReal.ofReal r` for `r ≥ 0` and `0 < m, n`. -/
theorem dysonTransferenceMap_ofReal {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    dysonTransferenceMap m n (ENNReal.ofReal r) =
      ENNReal.ofReal (((n : ℝ) * r + n - 1) / (((m : ℝ) - 1) * r + m)) := by
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hm)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hden_pos : 0 < ((m : ℝ) - 1) * r + m := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    nlinarith [mul_nonneg hm1 hr]
  have hnum_eq :
      (n : ℝ≥0∞) * ENNReal.ofReal r + ((n - 1 : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((n : ℝ) * r + n - 1) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast (n - 1), hsub,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hr) hn1]
    ring_nf
  have hden_eq :
      ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal r + (m : ℝ≥0∞) =
        ENNReal.ofReal (((m : ℝ) - 1) * r + m) := by
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
    rw [← ENNReal.ofReal_natCast (m - 1), ← ENNReal.ofReal_natCast m, hsub,
      ← ENNReal.ofReal_mul hm1, ← ENNReal.ofReal_add (mul_nonneg hm1 hr) (Nat.cast_nonneg m)]
  rw [dysonTransferenceMap_def]
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte, hnum_eq, hden_eq,
    ENNReal.ofReal_div_of_pos hden_pos]

/-- Evaluation of `dysonTransferenceMap m n` at the Dirichlet threshold `m / n`. -/
theorem dysonTransferenceMap_div {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    dysonTransferenceMap m n ((m : ℝ≥0∞) / n) = (n : ℝ≥0∞) / m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn_ne : (m : ℝ) + n - 1 ≠ 0 := by linarith
  have hdiv : (m : ℝ≥0∞) / n = ENNReal.ofReal ((m : ℝ) / n) := by
    rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hdiv' : (n : ℝ≥0∞) / m = ENNReal.ofReal ((n : ℝ) / m) := by
    rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hdiv, dysonTransferenceMap_ofReal hm hn (by positivity), hdiv']
  congr 1
  have hden : ((m : ℝ) - 1) * ((m : ℝ) / n) + m = m * ((m : ℝ) + n - 1) / n := by
    field_simp [hn0]
    ring
  have hnum : (n : ℝ) * ((m : ℝ) / n) + n - 1 = (m : ℝ) + n - 1 := by
    field_simp [hn0]
  rw [hnum, hden]
  field_simp [hm0, hmn_ne]

/-- Real-valued numerator-over-denominator helper for `dysonTransferenceMap`. -/
private noncomputable def dysonReal (m n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) * r + n - 1) / (((m : ℝ) - 1) * r + m)

private theorem dysonReal_den_pos {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    0 < ((m : ℝ) - 1) * r + m := by
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  nlinarith [mul_nonneg hm1 hr]

private theorem dysonReal_nonneg {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ dysonReal m n r := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hnum : 0 ≤ (n : ℝ) * r + n - 1 := by nlinarith
  exact div_nonneg hnum (dysonReal_den_pos hm hr).le

private theorem dysonReal_sub_dysonReal {m n : ℕ} (hm : 0 < m) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) :
    dysonReal m n r₂ - dysonReal m n r₁ =
      ((m : ℝ) + n - 1) * (r₂ - r₁) /
        ((((m : ℝ) - 1) * r₂ + m) * (((m : ℝ) - 1) * r₁ + m)) := by
  have hd₁ : (((m : ℝ) - 1) * r₁ + m) ≠ 0 := (dysonReal_den_pos hm hr₁).ne'
  have hd₂ : (((m : ℝ) - 1) * r₂ + m) ≠ 0 := (dysonReal_den_pos hm hr₂).ne'
  simp only [dysonReal]
  rw [div_sub_div _ _ hd₂ hd₁]
  congr 1
  ring

private theorem dysonReal_strictMono {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) : dysonReal m n r₁ < dysonReal m n r₂ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans h.le
  rw [← sub_pos, dysonReal_sub_dysonReal hm hr₁ hr₂]
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdet : 0 < (m : ℝ) + n - 1 := by linarith
  exact div_pos (mul_pos hdet (sub_pos.2 h))
    (mul_pos (dysonReal_den_pos hm hr₂) (dysonReal_den_pos hm hr₁))

private theorem dysonReal_lt_div {m n : ℕ} (hm1 : 1 < m) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    dysonReal m n r < (n : ℝ) / ((m : ℝ) - 1) := by
  have hm : 0 < m := zero_lt_one.trans hm1
  have hm_sub : 0 < (m : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hm1)
  have hd : 0 < ((m : ℝ) - 1) * r + m := dysonReal_den_pos hm hr
  rw [← sub_pos]
  have hid :
      (n : ℝ) / ((m : ℝ) - 1) - dysonReal m n r =
        ((m : ℝ) + n - 1) / (((m : ℝ) - 1) * (((m : ℝ) - 1) * r + m)) := by
    simp only [dysonReal]
    rw [div_sub_div _ _ hm_sub.ne' hd.ne']
    congr 1
    ring
  rw [hid]
  have hm_le : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (mul_pos hm_sub hd)

/-- For `0 < m` and `0 < n`, `dysonTransferenceMap m n` is strictly monotone on `ℝ≥0∞`. -/
theorem dysonTransferenceMap_strictMono {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    StrictMono (dysonTransferenceMap m n) := by
  intro w₁ w₂ hw
  have hw₁ : w₁ ≠ ⊤ := hw.ne_top
  set r₁ : ℝ := w₁.toReal
  have hr₁ : 0 ≤ r₁ := ENNReal.toReal_nonneg
  have hw₁_eq : w₁ = ENNReal.ofReal r₁ := (ENNReal.ofReal_toReal hw₁).symm
  rw [hw₁_eq, dysonTransferenceMap_ofReal hm hn hr₁]
  by_cases hw₂ : w₂ = ⊤
  · subst hw₂
    rw [dysonTransferenceMap_top]
    split_ifs with hm1
    · exact ENNReal.ofReal_lt_top
    · have hm1' : 1 < m := lt_of_le_of_ne hm (Ne.symm hm1)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
      have hm_sub : 0 < (m : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hm1')
      have htop_eq : (n : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((n : ℝ) / ((m : ℝ) - 1)) := by
        rw [ENNReal.ofReal_div_of_pos hm_sub, ENNReal.ofReal_natCast, ← hcast,
          ENNReal.ofReal_natCast]
      rw [htop_eq, ENNReal.ofReal_lt_ofReal_iff (div_pos (Nat.cast_pos.2 hn) hm_sub)]
      exact dysonReal_lt_div hm1' hn hr₁
  · set r₂ : ℝ := w₂.toReal
    have hw₂_eq : w₂ = ENNReal.ofReal r₂ := (ENNReal.ofReal_toReal hw₂).symm
    have hr12 : r₁ < r₂ := (ENNReal.toReal_lt_toReal hw₁ hw₂).2 hw
    have hr₂ : 0 ≤ r₂ := hr₁.trans hr12.le
    rw [hw₂_eq, dysonTransferenceMap_ofReal hm hn hr₂]
    have hlt : dysonReal m n r₁ < dysonReal m n r₂ := dysonReal_strictMono hm hn hr₁ hr12
    have hpos : 0 < dysonReal m n r₂ := (dysonReal_nonneg hm hn hr₁).trans_lt hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt

/-- For `0 < m` and `0 < n`, `dysonTransferenceMap m n` is monotone on `ℝ≥0∞`. -/
theorem dysonTransferenceMap_mono {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Monotone (dysonTransferenceMap m n) :=
  (dysonTransferenceMap_strictMono hm hn).monotone

/-- Supremum continuity helper for `dysonTransferenceMap`: if `(n : ℝ≥0∞) / m ≤ E` and every
real `δ ≥ m / n` with `ENNReal.ofReal δ < w` maps into `≤ E`, then
`dysonTransferenceMap m n w ≤ E`. -/
theorem dysonTransferenceMap_le_of_forall_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {w E : ℝ≥0∞} (hmin : (n : ℝ≥0∞) / m ≤ E)
    (h : ∀ δ : ℝ, (m : ℝ) / n ≤ δ → ENNReal.ofReal δ < w →
      ENNReal.ofReal (((n : ℝ) * δ + n - 1) / (((m : ℝ) - 1) * δ + m)) ≤ E) :
    dysonTransferenceMap m n w ≤ E := by
  rcases le_or_gt w ((m : ℝ≥0∞) / n) with hw_le | hw_gt
  · calc
      dysonTransferenceMap m n w ≤ dysonTransferenceMap m n ((m : ℝ≥0∞) / n) :=
          dysonTransferenceMap_mono hm hn hw_le
      _ = (n : ℝ≥0∞) / m := dysonTransferenceMap_div hm hn
      _ ≤ E := hmin
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hmn_nonneg : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
    by_cases hw_top : w = ⊤
    · subst hw_top
      rw [dysonTransferenceMap_top]
      split_ifs with hm1
      · subst hm1
        refine top_le_iff.2 (eq_top_iff.2 (le_of_forall_lt fun c hc ↦ ?_))
        have hctop : c ≠ ⊤ := hc.ne_top
        set δ : ℝ := max (((1 : ℕ) : ℝ) / n) (c.toReal + 1)
        have hδ_min : ((1 : ℕ) : ℝ) / n ≤ δ := le_max_left _ _
        have hδ_gt : c.toReal < δ := by
          have hright : c.toReal + 1 ≤ δ := le_max_right _ _
          linarith
        have hδ_bound := h δ hδ_min ENNReal.ofReal_lt_top
        have hnum_ge : δ ≤ ((n : ℝ) * δ + n - 1) / ((((1 : ℕ) : ℝ) - 1) * δ + (1 : ℕ)) := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hδ0 : 0 ≤ δ := (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / n).trans hδ_min
          have hle : δ ≤ (n : ℝ) * δ + n - 1 := by nlinarith
          simpa using hle
        calc
          c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
          _ < ENNReal.ofReal δ :=
              (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hδ_gt)).2 hδ_gt
          _ ≤ ENNReal.ofReal (((n : ℝ) * δ + n - 1) / ((((1 : ℕ) : ℝ) - 1) * δ + (1 : ℕ))) :=
              ENNReal.ofReal_le_ofReal hnum_ge
          _ ≤ E := hδ_bound
      · have hm1' : 1 < m := lt_of_le_of_ne hm (Ne.symm hm1)
        have hm_sub : 0 < (m : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hm1')
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
        have htop_eq : (n : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal ((n : ℝ) / ((m : ℝ) - 1)) := by
          rw [ENNReal.ofReal_div_of_pos hm_sub, ENNReal.ofReal_natCast, ← hcast,
            ENNReal.ofReal_natCast]
        rw [htop_eq]
        refine le_of_forall_lt fun c hc ↦ ?_
        have hctop : c ≠ ⊤ := hc.ne_top
        rw [ENNReal.lt_ofReal_iff_toReal_lt hctop] at hc
        set ε : ℝ := (n : ℝ) / ((m : ℝ) - 1) - c.toReal
        have hε : 0 < ε := sub_pos.2 hc
        set δ : ℝ := max ((m : ℝ) / n) (((m : ℝ) + n) / (((m : ℝ) - 1) ^ 2 * ε) + 1)
        have hδ_min : (m : ℝ) / n ≤ δ := le_max_left _ _
        have hδ_pos : 0 < δ := by positivity
        have hδ_big : ((m : ℝ) + n) / (((m : ℝ) - 1) ^ 2 * ε) < δ :=
          lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have hdiff : (n : ℝ) / ((m : ℝ) - 1) - dysonReal m n δ < ε := by
          have hd : 0 < ((m : ℝ) - 1) * δ + m := dysonReal_den_pos hm hδ_pos.le
          have hid :
              (n : ℝ) / ((m : ℝ) - 1) - dysonReal m n δ =
                ((m : ℝ) + n - 1) / (((m : ℝ) - 1) * (((m : ℝ) - 1) * δ + m)) := by
            simp only [dysonReal]
            rw [div_sub_div _ _ hm_sub.ne' hd.ne']
            congr 1
            ring
          rw [hid]
          have hden_ge : ((m : ℝ) - 1) ^ 2 * δ < ((m : ℝ) - 1) * (((m : ℝ) - 1) * δ + m) := by
            nlinarith
          have hnum_lt : (m : ℝ) + n - 1 < (m : ℝ) + n := by linarith
          have h1 : ((m : ℝ) + n - 1) / (((m : ℝ) - 1) * (((m : ℝ) - 1) * δ + m)) <
              ((m : ℝ) + n) / (((m : ℝ) - 1) ^ 2 * δ) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hden_ge |>.trans'
              (div_lt_div_of_pos_right hnum_lt (by positivity))
          have h2 : ((m : ℝ) + n) / (((m : ℝ) - 1) ^ 2 * δ) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h3 := (div_lt_iff₀ (by positivity)).1 hδ_big
            nlinarith
          exact h1.trans h2
        have hc_lt : c.toReal < dysonReal m n δ := by linarith
        have hof_lt : c < ENNReal.ofReal (dysonReal m n δ) := by
          rw [← ENNReal.ofReal_toReal hctop]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hc_lt)).2 hc_lt
        exact hof_lt.trans_le (h δ hδ_min ENNReal.ofReal_lt_top)
    · set r : ℝ := w.toReal
      have hr : 0 ≤ r := ENNReal.toReal_nonneg
      have hw_eq : w = ENNReal.ofReal r := (ENNReal.ofReal_toReal hw_top).symm
      have hdiv_eq : (m : ℝ≥0∞) / n = ENNReal.ofReal ((m : ℝ) / n) := by
        rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have hmn_lt_r : (m : ℝ) / n < r := by
        rw [hw_eq, hdiv_eq] at hw_gt
        exact (ENNReal.ofReal_lt_ofReal_iff').1 hw_gt |>.1
      rw [hw_eq, dysonTransferenceMap_ofReal hm hn hr]
      refine le_of_forall_lt fun c hc ↦ ?_
      have hctop : c ≠ ⊤ := hc.ne_top
      rw [ENNReal.lt_ofReal_iff_toReal_lt hctop] at hc
      set ε : ℝ := dysonReal m n r - c.toReal
      have hε : 0 < ε := sub_pos.2 hc
      set K : ℝ := ((m : ℝ) + n) / m ^ 2
      have hK : 0 < K := by positivity
      set η : ℝ := min ((r - (m : ℝ) / n) / 2) (ε / (2 * K))
      have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
      set δ : ℝ := r - η
      have hδ_lt : δ < r := by linarith
      have hmn_le_δ : (m : ℝ) / n ≤ δ := by
        have : η ≤ (r - (m : ℝ) / n) / 2 := min_le_left _ _
        linarith
      have hδ0 : 0 ≤ δ := hmn_nonneg.trans hmn_le_δ
      have hwδ : ENNReal.ofReal δ < w := by
        rw [hw_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (hδ0.trans_lt hδ_lt)).2 hδ_lt
      have hdiff : dysonReal m n r - dysonReal m n δ < ε := by
        rw [dysonReal_sub_dysonReal hm hδ0 hr]
        have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hm)
        have hd_r : (m : ℝ) ≤ ((m : ℝ) - 1) * r + m := by nlinarith [mul_nonneg hm1 hr]
        have hd_δ : (m : ℝ) ≤ ((m : ℝ) - 1) * δ + m := by nlinarith [mul_nonneg hm1 hδ0]
        have hden_ge : (m : ℝ) ^ 2 ≤ (((m : ℝ) - 1) * r + m) * (((m : ℝ) - 1) * δ + m) := by
          nlinarith
        have hnum_le : ((m : ℝ) + n - 1) * (r - δ) ≤ ((m : ℝ) + n) * η := by
          have : r - δ = η := by simp [δ]
          rw [this]
          nlinarith
        calc
          ((m : ℝ) + n - 1) * (r - δ) /
              ((((m : ℝ) - 1) * r + m) * (((m : ℝ) - 1) * δ + m))
              ≤ ((m : ℝ) + n) * η / (m : ℝ) ^ 2 := by
                exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = K * η := by simp [K]; ring
          _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
          _ = ε / 2 := by field_simp [hK.ne']
          _ < ε := half_lt_self hε
      have hc_lt : c.toReal < dysonReal m n δ := by linarith
      have hof_lt : c < ENNReal.ofReal (dysonReal m n δ) := by
        rw [← ENNReal.ofReal_toReal hctop]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hc_lt)).2 hc_lt
      exact hof_lt.trans_le (h δ hmn_le_δ hwδ)

/-- For `(m : ℝ≥0∞) / n ≤ w`, `dysonTransferenceMap m n w ≥ n / m`. -/
theorem div_le_dysonTransferenceMap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {w : ℝ≥0∞}
    (hw : (m : ℝ≥0∞) / n ≤ w) : (n : ℝ≥0∞) / m ≤ dysonTransferenceMap m n w :=
  (dysonTransferenceMap_div hm hn).symm.trans_le (dysonTransferenceMap_mono hm hn hw)


end Papers.arxiv_2301_01646
