module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Polynomial Bounds for `arXiv:2306.14315`

Auxiliary polynomials $p_{n,k}(z) = (1+z)^{n-k}(1-z)^k$, modulus-squared profiles
$f_{n,k}(w,x) = ((1+x)^2+w^2)^{n-k}((1-x)^2+w^2)^k$, and monotonicity and endpoint comparison
estimates on $[-1,1]$ and $[-1+iw, 1+iw]$.

## Main declarations
- `Papers.«arxiv-2306.14315».pNK`, `pNKReal`, `fNK`, `mNK`: extremal polynomial, real restriction,
  horizontal-line modulus-squared profile, and unique interior critical point $M_{n,k} = 1 - 2k/n$.
- `Papers.«arxiv-2306.14315».pNK_def`, `pNKReal_def`, `fNK_def`, `mNK_def`: definitional
  unfolding theorems for `pNK`, `pNKReal`, `fNK`, and `mNK`.
- `Papers.«arxiv-2306.14315».pNK_ne_zero`, `pNK_natDegree`, `pNK_rootSet_subset`, `pNK_derivative`,
  `norm_pNK_eval`, `pNKReal_le_norm_pNK_eval`, `norm_pNK_eval_le_fNK`: structural and modulus API.
- `Papers.«arxiv-2306.14315».pNKReal_strictMonoOn`, `pNKReal_strictAntiOn`, `pNKReal_le_max`,
  `pNKReal_symm_le`: unimodality and asymmetry of $p_{n,k}$ on $[-1,1]$.
- `Papers.«arxiv-2306.14315».exists_fNK_monotone_partition`: four-interval piecewise monotonicity
  of $f_{n,k}(w, \cdot)$ on $[-1,1]$ for $0 < w < (1 - M_{n,k})/4$.
- `Papers.«arxiv-2306.14315».fNK_sub_one_le_left`, `fNK_sub_one_sub_one_le_right`: outer-strip
  bounds for $f_{n-1,k}$ on $[-1, A-2w]$ and $f_{n-1,k-1}$ on $[B+2w, 1]$.

## Source correspondence
Formalizes Section 2 (from equation `(pnk)` through `Lemma 4`, `Lemma 5`, and `Lemma 6`, lines
410--614) of `main.tex` (`arXiv:2306.14315`).
-/

public section

namespace Papers.arxiv_2306_14315

open Polynomial

/-- The extremal polynomial $p_{n,k}(z) = (1 + z)^{n-k}(1 - z)^k$ over $\mathbb{C}$. -/
noncomputable def pNK (n k : ℕ) : ℂ[X] :=
  (1 + X) ^ (n - k) * (1 - X) ^ k

/-- The real restriction $p_{n,k}(x) = (1 + x)^{n-k}(1 - x)^k$ on $\mathbb{R}$. -/
noncomputable def pNKReal (n k : ℕ) (x : ℝ) : ℝ :=
  (1 + x) ^ (n - k) * (1 - x) ^ k

/-- The squared modulus profile along $\mathrm{Im}\,z = w$:
$f_{n,k}(w, x) = ((1 + x)^2 + w^2)^{n-k}((1 - x)^2 + w^2)^k$. -/
noncomputable def fNK (n k : ℕ) (w x : ℝ) : ℝ :=
  ((1 + x) ^ 2 + w ^ 2) ^ (n - k) * ((1 - x) ^ 2 + w ^ 2) ^ k

/-- The interior critical point $M_{n,k} = 1 - 2k/n$. -/
noncomputable def mNK (n k : ℕ) : ℝ :=
  1 - 2 * (k : ℝ) / (n : ℝ)

/-- Definitional unfolding of $p_{n,k}(z)$. -/
theorem pNK_def (n k : ℕ) : pNK n k = (1 + X) ^ (n - k) * (1 - X) ^ k := by rfl

/-- Definitional unfolding of $p_{n,k}(x)$ on $\mathbb{R}$. -/
theorem pNKReal_def (n k : ℕ) (x : ℝ) :
    pNKReal n k x = (1 + x) ^ (n - k) * (1 - x) ^ k := by rfl

/-- Definitional unfolding of $f_{n,k}(w, x)$. -/
theorem fNK_def (n k : ℕ) (w x : ℝ) :
    fNK n k w x = ((1 + x) ^ 2 + w ^ 2) ^ (n - k) * ((1 - x) ^ 2 + w ^ 2) ^ k := by rfl

/-- Definitional unfolding of $M_{n,k}$. -/
theorem mNK_def (n k : ℕ) : mNK n k = 1 - 2 * (k : ℝ) / (n : ℝ) := by rfl

/-! ### Basic polynomial and modulus API -/

private lemma one_add_X_ne_zero : (1 + X : ℂ[X]) ≠ 0 := by
  have h : (1 + X : ℂ[X]) = X + C 1 := by rw [C_1, add_comm]
  rw [h]
  exact X_add_C_ne_zero 1

private lemma one_sub_X_ne_zero : (1 - X : ℂ[X]) ≠ 0 := by
  have h : (1 - X : ℂ[X]) = -(X - C 1) := by rw [C_1]; ring
  rw [h, neg_ne_zero]
  exact X_sub_C_ne_zero 1

private lemma one_add_X_natDegree : (1 + X : ℂ[X]).natDegree = 1 := by
  rw [add_comm]
  exact natDegree_X_add_C 1

private lemma one_sub_X_natDegree : (1 - X : ℂ[X]).natDegree = 1 := by
  have h : (1 - X : ℂ[X]) = -(X - C 1) := by rw [C_1]; ring
  rw [h, natDegree_neg]
  exact natDegree_X_sub_C 1

/-- Pointwise evaluation formula for $p_{n,k}(z)$. -/
@[simp]
theorem pNK_eval (n k : ℕ) (z : ℂ) :
    (pNK n k).eval z = (1 + z) ^ (n - k) * (1 - z) ^ k := by
  simp [pNK]

/-- Restricting $p_{n,k}$ to $\mathbb{R}$ recovers $p_{n,k}^{\mathbb{R}}$. -/
theorem pNK_eval_ofReal (n k : ℕ) (x : ℝ) :
    (pNK n k).eval (x : ℂ) = (pNKReal n k x : ℂ) := by
  simp [pNKReal]

/-- The polynomial $p_{n,k}$ is nonzero for all $n, k$. -/
theorem pNK_ne_zero (n k : ℕ) : pNK n k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ one_add_X_ne_zero) (pow_ne_zero _ one_sub_X_ne_zero)

/-- For $k \le n$, $p_{n,k}$ has degree $n$. -/
theorem pNK_natDegree {n k : ℕ} (hk : k ≤ n) : (pNK n k).natDegree = n := by
  unfold pNK
  rw [natDegree_mul (pow_ne_zero _ one_add_X_ne_zero) (pow_ne_zero _ one_sub_X_ne_zero),
    natDegree_pow, natDegree_pow, one_add_X_natDegree, one_sub_X_natDegree]
  omega

/-- Every root of $p_{n,k}$ in $\mathbb{C}$ lies in $\{-1, 1\}$. -/
theorem pNK_rootSet_subset (n k : ℕ) : (pNK n k).rootSet ℂ ⊆ {(-1 : ℂ), 1} := by
  intro z hz
  have hid : algebraMap ℂ ℂ = RingHom.id ℂ := rfl
  rw [mem_rootSet_of_ne (pNK_ne_zero n k), aeval_def, hid, eval₂_id,
    pNK_eval, mul_eq_zero, pow_eq_zero_iff', pow_eq_zero_iff'] at hz
  rcases hz with ⟨h1, _⟩ | ⟨h2, _⟩
  · left; exact eq_neg_of_add_eq_zero_right h1
  · right; exact (sub_eq_zero.mp h2).symm

/-- For $0 < k < n$, the root set of $p_{n,k}$ in $\mathbb{C}$ is exactly $\{-1, 1\}$. -/
theorem pNK_rootSet_eq {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (pNK n k).rootSet ℂ = {(-1 : ℂ), 1} := by
  refine Set.Subset.antisymm (pNK_rootSet_subset n k) ?_
  intro z hz
  have hid : algebraMap ℂ ℂ = RingHom.id ℂ := rfl
  rw [mem_rootSet_of_ne (pNK_ne_zero n k), aeval_def, hid, eval₂_id, pNK_eval]
  rcases hz with rfl | rfl
  · simp [Nat.sub_ne_zero_of_lt hkn]
  · simp [hk0.ne']

/-- Cleared-denominator derivative identity for $p_{n,k}$, valid for all $k \le n$. -/
theorem mul_pNK_derivative {n k : ℕ} (hk : k ≤ n) :
    (1 + X) * (1 - X) * (pNK n k).derivative =
      C (n : ℂ) * pNK n k * (C (mNK n k : ℂ) - X) := by
  unfold pNK mNK
  rw [derivative_mul, derivative_pow, derivative_pow]
  have h1 : (1 + X : ℂ[X]).derivative = 1 := by simp
  have h2 : (1 - X : ℂ[X]).derivative = -1 := by simp
  rw [h1, h2]
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hsub : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub hk
    have hm : C (((1 - 2 * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) = C (1 - 2 * (k : ℂ) / (n : ℂ)) := by
      push_cast; rfl
    rw [hm]
    have hpow1 : (1 + X) * C ((n - k : ℕ) : ℂ) * (1 + X) ^ (n - k - 1) =
        C ((n - k : ℕ) : ℂ) * (1 + X) ^ (n - k) := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos
      · simp [h0]
      · conv_rhs => rhs; rw [← Nat.sub_add_cancel hpos, pow_succ]
        ring
    have hpow2 : (1 - X) * C ((k : ℕ) : ℂ) * (1 - X) ^ (k - 1) =
        C ((k : ℕ) : ℂ) * (1 - X) ^ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · simp [h0]
      · conv_rhs => rhs; rw [← Nat.sub_add_cancel hpos, pow_succ]
        ring
    calc
      (1 + X) * (1 - X) *
          (C ((n - k : ℕ) : ℂ) * (1 + X) ^ (n - k - 1) * 1 * (1 - X) ^ k +
            (1 + X) ^ (n - k) * (C ((k : ℕ) : ℂ) * (1 - X) ^ (k - 1) * -1))
          = (1 - X) * ((1 + X) * C ((n - k : ℕ) : ℂ) * (1 + X) ^ (n - k - 1)) * (1 - X) ^ k -
              (1 + X) * (1 + X) ^ (n - k) * ((1 - X) * C ((k : ℕ) : ℂ) * (1 - X) ^ (k - 1)) := by
            ring
      _ = (1 + X) ^ (n - k) * (1 - X) ^ k *
            (C ((n - k : ℕ) : ℂ) * (1 - X) - C (k : ℂ) * (1 + X)) := by
            rw [hpow1, hpow2]; ring
      _ = C (n : ℂ) * ((1 + X) ^ (n - k) * (1 - X) ^ k) *
            (C (1 - 2 * (k : ℂ) / (n : ℂ)) - X) := by
            rw [hsub]
            have hlin : C ((n : ℂ) - (k : ℂ)) * (1 - X) - C (k : ℂ) * (1 + X) =
                C (n : ℂ) * (C (1 - 2 * (k : ℂ) / (n : ℂ)) - X) := by
              have hconst : C (n : ℂ) * C (1 - 2 * (k : ℂ) / (n : ℂ)) =
                  C ((n : ℂ) - 2 * (k : ℂ)) := by
                rw [← map_mul]; congr 1; field_simp [hnC]
              rw [mul_sub, mul_sub, hconst]
              simp only [map_sub, map_mul, map_ofNat]
              ring
            rw [hlin]; ring

/-- Derivative factorization for $p_{n,k}$ when $1 \le k < n$. -/
theorem pNK_derivative {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (pNK n k).derivative =
      C (n : ℂ) * (1 + X) ^ (n - k - 1) * (1 - X) ^ (k - 1) * (C (mNK n k : ℂ) - X) := by
  have hmul := mul_pNK_derivative (Nat.le_of_lt hkn)
  have hnk : 1 ≤ n - k := by omega
  have hp1 : (1 + X : ℂ[X]) ^ (n - k) = (1 + X) ^ (n - k - 1) * (1 + X) := by
    rw [← pow_succ, Nat.sub_add_cancel hnk]
  have hp2 : (1 - X : ℂ[X]) ^ k = (1 - X) ^ (k - 1) * (1 - X) := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  have hfact : pNK n k = (1 + X) * (1 - X) * ((1 + X) ^ (n - k - 1) * (1 - X) ^ (k - 1)) := by
    unfold pNK; rw [hp1, hp2]; ring
  have hmul' : (1 + X) * (1 - X) * (pNK n k).derivative =
      C (n : ℂ) * ((1 + X) * (1 - X) * ((1 + X) ^ (n - k - 1) * (1 - X) ^ (k - 1))) *
        (C (mNK n k : ℂ) - X) := by
    conv_rhs at hmul => rw [hfact]
    exact hmul
  apply mul_left_cancel₀ (mul_ne_zero one_add_X_ne_zero one_sub_X_ne_zero)
  rw [hmul']; ring

/-- Squared complex modulus of $p_{n,k}(z)$ in Cartesian coordinates. -/
theorem norm_pNK_eval (n k : ℕ) (z : ℂ) :
    ‖(pNK n k).eval z‖ ^ 2 =
      ((1 + z.re) ^ 2 + z.im ^ 2) ^ (n - k) * ((1 - z.re) ^ 2 + z.im ^ 2) ^ k := by
  rw [pNK_eval, norm_mul, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul,
    mul_comm (n - k) 2, mul_comm k 2, pow_mul, pow_mul]
  have h1 : ‖1 + z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [h1, h2]

/-- Identification of $|p_{n,k}(z)|^2$ with $f_{n,k}(\mathrm{Im}\,z, \mathrm{Re}\,z)$. -/
theorem norm_pNK_eval_sq_eq_fNK (n k : ℕ) (z : ℂ) :
    ‖(pNK n k).eval z‖ ^ 2 = fNK n k z.im z.re :=
  norm_pNK_eval n k z

/-- Evaluation of $f_{n,k}(w, x)$ as $|p_{n,k}(x + iw)|^2$. -/
theorem fNK_eq_norm_pNK_eval_sq (n k : ℕ) (w x : ℝ) :
    fNK n k w x = ‖(pNK n k).eval ((x : ℂ) + (w : ℂ) * Complex.I)‖ ^ 2 := by
  rw [norm_pNK_eval]; simp [fNK]

/-- Nonnegativity of $p_{n,k}(x)$ on $[-1, 1]$. -/
theorem pNKReal_nonneg (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    0 ≤ pNKReal n k x := by
  unfold pNKReal
  exact mul_nonneg (pow_nonneg (by linarith [hx.1]) _) (pow_nonneg (by linarith [hx.2]) _)

/-- Strict positivity of $p_{n,k}(x)$ on $(-1, 1)$. -/
theorem pNKReal_pos (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    0 < pNKReal n k x := by
  unfold pNKReal
  exact mul_pos (pow_pos (by linarith [hx.1]) _) (pow_pos (by linarith [hx.2]) _)

/-- Nonnegativity of $f_{n,k}(w, x)$. -/
theorem fNK_nonneg (n k : ℕ) (w x : ℝ) : 0 ≤ fNK n k w x := by
  unfold fNK
  exact mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)

/-- Strict positivity of $f_{n,k}(w, x)$ when $w \ne 0$. -/
theorem fNK_pos (n k : ℕ) {w : ℝ} (hw : w ≠ 0) (x : ℝ) : 0 < fNK n k w x := by
  unfold fNK
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  exact mul_pos (pow_pos (by linarith [sq_nonneg (1 + x)]) _)
    (pow_pos (by linarith [sq_nonneg (1 - x)]) _)

/-- Vertical monotonicity of $|p_{n,k}|^2$: $p_{n,k}(\mathrm{Re}\,z)^2 \le |p_{n,k}(z)|^2$. -/
theorem pNKReal_sq_le_norm_pNK_eval_sq (n k : ℕ) (z : ℂ) :
    pNKReal n k z.re ^ 2 ≤ ‖(pNK n k).eval z‖ ^ 2 := by
  rw [norm_pNK_eval]
  unfold pNKReal
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - k) 2, mul_comm k 2, pow_mul, pow_mul]
  refine mul_le_mul ?_ ?_ (pow_nonneg (sq_nonneg _) _) (pow_nonneg (by positivity) _)
  · exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) _
  · exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) _

/-- Vertical monotonicity: $p_{n,k}(\mathrm{Re}\,z) \le |p_{n,k}(z)|$. -/
theorem pNKReal_le_norm_pNK_eval (n k : ℕ) (z : ℂ) :
    pNKReal n k z.re ≤ ‖(pNK n k).eval z‖ := by
  have hsq := pNKReal_sq_le_norm_pNK_eval_sq n k z
  nlinarith [norm_nonneg ((pNK n k).eval z)]

/-- Strip majorant $|p_{n,k}(z)|^2 \le f_{n,k}(w, \mathrm{Re}\,z)$ for $|\mathrm{Im}\,z| \le w$. -/
theorem norm_pNK_eval_le_fNK {n k : ℕ} {z : ℂ} {w : ℝ} (hw : |z.im| ≤ w) :
    ‖(pNK n k).eval z‖ ^ 2 ≤ fNK n k w z.re := by
  rw [norm_pNK_eval]
  unfold fNK
  have hsq : z.im ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  refine mul_le_mul ?_ ?_ (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)
  · exact pow_le_pow_left₀ (by positivity) (add_le_add_right hsq _) _
  · exact pow_le_pow_left₀ (by positivity) (add_le_add_right hsq _) _

/-- Square-root strip majorant $|p_{n,k}(z)| \le \sqrt{f_{n,k}(w, \mathrm{Re}\,z)}$ for
$|\mathrm{Im}\,z| \le w$. -/
theorem norm_pNK_eval_le_sqrt_fNK {n k : ℕ} {z : ℂ} {w : ℝ} (hw : |z.im| ≤ w) :
    ‖(pNK n k).eval z‖ ≤ Real.sqrt (fNK n k w z.re) :=
  Real.le_sqrt_of_sq_le (norm_pNK_eval_le_fNK hw)

/-! ### Unimodality and asymmetry of `pNKReal` on `[-1, 1]` -/

/-- For $0 < 2k < n$, the critical point $M_{n,k} = 1 - 2k/n$ lies in $(0, 1)$. -/
theorem mNK_mem_Ioo {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n) :
    mNK n k ∈ Set.Ioo 0 1 := by
  unfold mNK
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have h2k : 2 * (k : ℝ) < n := by exact_mod_cast h2kn
  exact ⟨by linarith [div_lt_one hn |>.mpr h2k], by linarith [div_pos (mul_pos zero_lt_two hk) hn]⟩

private lemma hasDerivAt_pNKReal {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (x : ℝ) :
    HasDerivAt (pNKReal n k)
      ((n : ℝ) * (1 + x) ^ (n - k - 1) * (1 - x) ^ (k - 1) * (mNK n k - x)) x := by
  unfold pNKReal mNK
  have hnk : 1 ≤ n - k := by omega
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (n - k))
      (((n - k : ℕ) : ℝ) * (1 + x) ^ (n - k - 1)) x := by
    convert ((hasDerivAt_id x).const_add 1).pow (n - k) using 1
    · ext t; simp
    · simp
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ k)
      (-((k : ℝ) * (1 - x) ^ (k - 1))) x := by
    convert ((hasDerivAt_id x).const_sub 1).pow k using 1
    · ext t; simp
    · simp
  have hp1 : (1 + x) ^ (n - k) = (1 + x) ^ (n - k - 1) * (1 + x) := by
    rw [← pow_succ, Nat.sub_add_cancel hnk]
  have hp2 : (1 - x) ^ k = (1 - x) ^ (k - 1) * (1 - x) := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  convert h1.mul h2 using 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hp1, hp2, Nat.cast_sub hkn.le]; field_simp [hn0]; ring

/-- For $0 < 2k < n$, $p_{n,k}$ is strictly increasing on $[-1, M_{n,k}]$. -/
theorem pNKReal_strictMonoOn {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n) :
    StrictMonoOn (pNKReal n k) (Set.Icc (-1) (mNK n k)) := by
  have hkn : k < n := by omega
  have hcont : ContinuousOn (pNKReal n k) (Set.Icc (-1) (mNK n k)) := by
    unfold pNKReal; fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_pNKReal hk0 hkn x).deriv]
  have hM : mNK n k < 1 := (mNK_mem_Ioo hk0 h2kn).2
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2, hM]
  have h3 : 0 < mNK n k - x := by linarith [hx.2]
  positivity

/-- For $0 < 2k < n$, $p_{n,k}$ is strictly decreasing on $[M_{n,k}, 1]$. -/
theorem pNKReal_strictAntiOn {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n) :
    StrictAntiOn (pNKReal n k) (Set.Icc (mNK n k) 1) := by
  have hkn : k < n := by omega
  have hcont : ContinuousOn (pNKReal n k) (Set.Icc (mNK n k) 1) := by
    unfold pNKReal; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_pNKReal hk0 hkn x).deriv]
  have hM : 0 < mNK n k := (mNK_mem_Ioo hk0 h2kn).1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < 1 + x := by linarith [hx.1, hM]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have h3 : mNK n k - x < 0 := by linarith [hx.1]
  have hpos : 0 < (n : ℝ) * (1 + x) ^ (n - k - 1) * (1 - x) ^ (k - 1) := by positivity
  nlinarith

/-- On $[-1, 1]$, $p_{n,k}$ attains its global maximum at $M_{n,k}$. -/
theorem pNKReal_le_max {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    pNKReal n k x ≤ pNKReal n k (mNK n k) := by
  have hM := mNK_mem_Ioo hk0 h2kn
  rcases le_total x (mNK n k) with hxM | hMx
  · exact (pNKReal_strictMonoOn hk0 h2kn).monotoneOn ⟨hx.1, hxM⟩ ⟨by linarith [hM.1], le_rfl⟩ hxM
  · exact (pNKReal_strictAntiOn hk0 h2kn).antitoneOn ⟨le_rfl, hM.2.le⟩ ⟨hMx, hx.2⟩ hMx

private lemma pNKReal_factor_sq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (y : ℝ) :
    pNKReal n k y = (1 + y) ^ (n - k - 1) * (1 - y) ^ (k - 1) * ((1 + y) * (1 - y)) := by
  unfold pNKReal
  have ha : (1 + y) ^ (n - k) = (1 + y) ^ (n - k - 1) * (1 + y) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
  have hb : (1 - y) ^ k = (1 - y) ^ (k - 1) * (1 - y) := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  rw [ha, hb]; ring

/-- Asymmetry around $M_{n,k}$: $p_{n,k}(M_{n,k} + x) \le p_{n,k}(M_{n,k} - x)$ for all
$x \in [0, 1 - M_{n,k}]$. -/
theorem pNKReal_symm_le {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (1 - mNK n k)) :
    pNKReal n k (mNK n k + x) ≤ pNKReal n k (mNK n k - x) := by
  have hM := mNK_mem_Ioo hk0 h2kn
  set M := mNK n k
  rcases eq_or_lt_of_le hx.2 with rfl | hxlt
  · have h1 : M + (1 - M) = 1 := by ring
    have h0 : pNKReal n k 1 = 0 := by simp [pNKReal, hk0.ne']
    rw [h1, h0]
    exact pNKReal_nonneg n k ⟨by linarith [hM.1], by linarith [hM.2]⟩
  · have hkn : k < n := by omega
    let g : ℝ → ℝ := fun t ↦ Real.log (pNKReal n k (M - t)) - Real.log (pNKReal n k (M + t))
    have hmem_minus : ∀ t ∈ Set.Ico 0 (1 - M), M - t ∈ Set.Ioo (-1) 1 := fun t ht ↦
      ⟨by linarith [hM.1, ht.2], by linarith [hM.2, ht.1]⟩
    have hmem_plus : ∀ t ∈ Set.Ico 0 (1 - M), M + t ∈ Set.Ioo (-1) 1 := fun t ht ↦
      ⟨by linarith [hM.1, ht.1], by linarith [ht.2]⟩
    have hg_deriv : ∀ t ∈ Set.Ico 0 (1 - M),
        HasDerivAt g (4 * (n : ℝ) * M * t ^ 2 / (((1 + M) ^ 2 - t ^ 2) * ((1 - M) ^ 2 - t ^ 2)))
          t := by
      intro t ht
      have hmt := hmem_minus t ht
      have hpt := hmem_plus t ht
      have hpm_pos : 0 < pNKReal n k (M - t) := pNKReal_pos n k hmt
      have hpp_pos : 0 < pNKReal n k (M + t) := pNKReal_pos n k hpt
      have hdm : HasDerivAt (fun s ↦ pNKReal n k (M - s))
          (-((n : ℝ) * (1 + (M - t)) ^ (n - k - 1) * (1 - (M - t)) ^ (k - 1) * t)) t := by
        have hcomp := (hasDerivAt_pNKReal hk0 hkn (M - t)).comp t ((hasDerivAt_id t).const_sub M)
        convert hcomp using 1
        · rfl
        · dsimp [M]; ring
      have hdp : HasDerivAt (fun s ↦ pNKReal n k (M + s))
          ((n : ℝ) * (1 + (M + t)) ^ (n - k - 1) * (1 - (M + t)) ^ (k - 1) * (-t)) t := by
        have hcomp := (hasDerivAt_pNKReal hk0 hkn (M + t)).comp t ((hasDerivAt_id t).const_add M)
        convert hcomp using 1
        · rfl
        · dsimp [M]; ring
      have hlog := (hdm.log hpm_pos.ne').sub (hdp.log hpp_pos.ne')
      convert hlog using 1
      have h1mt : 1 + (M - t) ≠ 0 := by linarith [hmt.1]
      have h2mt : 1 - (M - t) ≠ 0 := by linarith [hmt.2]
      have h1pt : 1 + (M + t) ≠ 0 := by linarith [hpt.1]
      have h2pt : 1 - (M + t) ≠ 0 := by linarith [hpt.2]
      have hm1_pos : (1 + (M - t)) ^ (n - k - 1) * (1 - (M - t)) ^ (k - 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ h1mt) (pow_ne_zero _ h2mt)
      have hp1_pos : (1 + (M + t)) ^ (n - k - 1) * (1 - (M + t)) ^ (k - 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ h1pt) (pow_ne_zero _ h2pt)
      have hden1 : (1 + M) ^ 2 - t ^ 2 ≠ 0 := by
        have : 0 < (1 + M) ^ 2 - t ^ 2 := by nlinarith [hM.1, ht.1, ht.2]
        exact this.ne'
      have hden2 : (1 - M) ^ 2 - t ^ 2 ≠ 0 := by
        have : 0 < (1 - M) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact this.ne'
      rw [pNKReal_factor_sq hk0 hkn (M - t), pNKReal_factor_sq hk0 hkn (M + t)]
      field_simp [h1mt, h2mt, h1pt, h2pt, hm1_pos, hp1_pos, hden1, hden2]
      ring
    have hg_cont : ContinuousOn g (Set.Ico 0 (1 - M)) := fun t ht ↦
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ico 0 (1 - M))) := by
      rw [interior_Ico]
      exact fun t ht ↦ (hg_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    have hg_mono : MonotoneOn g (Set.Ico 0 (1 - M)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) hg_cont hg_diff ?_
      intro t ht
      rw [interior_Ico] at ht
      rw [(hg_deriv t ⟨ht.1.le, ht.2⟩).deriv]
      have hM0 : 0 < M := hM.1
      have hden1 : 0 < (1 + M) ^ 2 - t ^ 2 := by nlinarith [hM.1, ht.1, ht.2]
      have hden2 : 0 < (1 - M) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (by positivity) (mul_pos hden1 hden2).le
    have hg0 : g 0 = 0 := by simp [g]
    have hgx : 0 ≤ g x := by
      simpa [hg0] using hg_mono ⟨le_rfl, sub_pos.mpr hM.2⟩ ⟨hx.1, hxlt⟩ hx.1
    have hlog_le : Real.log (pNKReal n k (M + x)) ≤ Real.log (pNKReal n k (M - x)) := by
      dsimp [g] at hgx; linarith
    exact (Real.log_le_log_iff (pNKReal_pos n k (hmem_plus x ⟨hx.1, hxlt⟩))
      (pNKReal_pos n k (hmem_minus x ⟨hx.1, hxlt⟩))).mp hlog_le

/-! ### Piecewise monotonicity of `fNK` along `Im z = w` -/

private noncomputable def uPoly (M w x : ℝ) : ℝ :=
  (M + x) * w ^ 2 + (M - x) * (1 - x ^ 2)

private lemma hasDerivAt_fNK {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {w : ℝ} (hw : w ≠ 0)
    (x : ℝ) :
    HasDerivAt (fNK n k w)
      (2 * (n : ℝ) * ((1 + x) ^ 2 + w ^ 2) ^ (n - k - 1) * ((1 - x) ^ 2 + w ^ 2) ^ (k - 1) *
        uPoly (mNK n k) w x) x := by
  unfold fNK
  have hnk : 1 ≤ n - k := by omega
  have hA : HasDerivAt (fun t : ℝ ↦ ((1 + t) ^ 2 + w ^ 2) ^ (n - k))
      (((n - k : ℕ) : ℝ) * ((1 + x) ^ 2 + w ^ 2) ^ (n - k - 1) * (2 * (1 + x))) x := by
    have hbase : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 + w ^ 2) (2 * (1 + x)) x := by
      convert (((hasDerivAt_id x).const_add 1).pow 2).add_const (w ^ 2) using 1
      · ext t; simp
      · simp
    convert hbase.pow (n - k) using 1
  have hB : HasDerivAt (fun t : ℝ ↦ ((1 - t) ^ 2 + w ^ 2) ^ k)
      ((k : ℝ) * ((1 - x) ^ 2 + w ^ 2) ^ (k - 1) * (-2 * (1 - x))) x := by
    have hbase : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 + w ^ 2) (-2 * (1 - x)) x := by
      convert (((hasDerivAt_id x).const_sub 1).pow 2).add_const (w ^ 2) using 1
      · ext t; simp
      · simp
    convert hbase.pow k using 1
  have hp1 : ((1 + x) ^ 2 + w ^ 2) ^ (n - k) =
      ((1 + x) ^ 2 + w ^ 2) ^ (n - k - 1) * ((1 + x) ^ 2 + w ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hnk]
  have hp2 : ((1 - x) ^ 2 + w ^ 2) ^ k =
      ((1 - x) ^ 2 + w ^ 2) ^ (k - 1) * ((1 - x) ^ 2 + w ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  convert hA.mul hB using 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  unfold uPoly mNK
  rw [hp1, hp2, hsub]
  field_simp [hn0]
  ring

private lemma uPoly_factor {M w ℓ Mtilde r : ℝ} (hℓ : uPoly M w ℓ = 0)
    (hM : uPoly M w Mtilde = 0) (hr : uPoly M w r = 0) (h1 : Mtilde ≠ ℓ)
    (h2 : r ≠ ℓ) (h3 : r ≠ Mtilde) (x : ℝ) :
    uPoly M w x = (x - ℓ) * (x - Mtilde) * (x - r) := by
  let q : ℝ → ℝ := fun t ↦ t ^ 2 + (ℓ - M) * t + (ℓ ^ 2 - M * ℓ - (1 - w ^ 2))
  have hfac1 : ∀ t : ℝ, uPoly M w t - uPoly M w ℓ = (t - ℓ) * q t := by
    intro t; dsimp [uPoly, q]; ring
  have hqM : q Mtilde = 0 := by
    have h0 := hfac1 Mtilde
    rw [hM, hℓ, sub_self] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr h1)
  have hfac2 : ∀ t : ℝ, q t - q Mtilde = (t - Mtilde) * (t + Mtilde + ℓ - M) := by
    intro t; dsimp [q]; ring
  have hqr : q r = 0 := by
    have h0 := hfac1 r
    rw [hr, hℓ, sub_self] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr h2)
  have hsum : r + Mtilde + ℓ - M = 0 := by
    have h0 := hfac2 r
    rw [hqr, hqM, sub_self] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr h3)
  have hq_eq : q x = (x - Mtilde) * (x - r) := by
    have h0 := hfac2 x
    rw [hqM, sub_zero] at h0
    rw [h0]
    have hlin : x + Mtilde + ℓ - M = x - r := by linarith
    rw [hlin]
  have hu := hfac1 x
  rw [hℓ, sub_zero, hq_eq] at hu
  linarith [hu]

private lemma fNK_monotone_aux {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {w : ℝ} (hw : w ≠ 0)
    {D : Set ℝ} (hD_conv : Convex ℝ D)
    (hu : ∀ x ∈ interior D, 0 ≤ uPoly (mNK n k) w x) :
    MonotoneOn (fNK n k w) D := by
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fNK n k w) x := fun x ↦
    (hasDerivAt_fNK hk0 hkn hw x).differentiableAt
  refine monotoneOn_of_deriv_nonneg hD_conv (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
  intro x hx
  rw [(hasDerivAt_fNK hk0 hkn hw x).deriv]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hA : 0 < (1 + x) ^ 2 + w ^ 2 := by linarith [sq_nonneg (1 + x)]
  have hB : 0 < (1 - x) ^ 2 + w ^ 2 := by linarith [sq_nonneg (1 - x)]
  have hpref : 0 ≤ 2 * (n : ℝ) * ((1 + x) ^ 2 + w ^ 2) ^ (n - k - 1) *
      ((1 - x) ^ 2 + w ^ 2) ^ (k - 1) := by positivity
  exact mul_nonneg hpref (hu x hx)

private lemma fNK_antitone_aux {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {w : ℝ} (hw : w ≠ 0)
    {D : Set ℝ} (hD_conv : Convex ℝ D)
    (hu : ∀ x ∈ interior D, uPoly (mNK n k) w x ≤ 0) :
    AntitoneOn (fNK n k w) D := by
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (fNK n k w) x := fun x ↦
    (hasDerivAt_fNK hk0 hkn hw x).differentiableAt
  refine antitoneOn_of_deriv_nonpos hD_conv (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
  intro x hx
  rw [(hasDerivAt_fNK hk0 hkn hw x).deriv]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hA : 0 < (1 + x) ^ 2 + w ^ 2 := by linarith [sq_nonneg (1 + x)]
  have hB : 0 < (1 - x) ^ 2 + w ^ 2 := by linarith [sq_nonneg (1 - x)]
  have hpref : 0 ≤ 2 * (n : ℝ) * ((1 + x) ^ 2 + w ^ 2) ^ (n - k - 1) *
      ((1 - x) ^ 2 + w ^ 2) ^ (k - 1) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hpref (hu x hx)

/-- For $0 < 2k < n$ and $0 < w < (1 - M_{n,k})/4$, the profile $f_{n,k}(w, \cdot)$
has four alternating monotone intervals bounded by roots $\ell \in (-1, -M_{n,k})$,
$\widetilde{M} \in (M_{n,k}, M_{n,k} + w/2)$, and $r \in (1 - w/2, 1)$. -/
theorem exists_fNK_monotone_partition {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n) {w : ℝ}
    (hw0 : 0 < w) (hw : w < (1 - mNK n k) / 4) :
    ∃ ℓ ∈ Set.Ioo (-1) (-mNK n k),
      ∃ Mtilde ∈ Set.Ioo (mNK n k) (mNK n k + w / 2),
        ∃ r ∈ Set.Ioo (1 - w / 2) 1,
          AntitoneOn (fNK n k w) (Set.Icc (-1) ℓ) ∧
          MonotoneOn (fNK n k w) (Set.Icc ℓ Mtilde) ∧
          AntitoneOn (fNK n k w) (Set.Icc Mtilde r) ∧
          MonotoneOn (fNK n k w) (Set.Icc r 1) := by
  set M := mNK n k
  have hM := mNK_mem_Ioo hk0 h2kn
  have hkn : k < n := by omega
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw0.ne'
  have hu_neg1 : uPoly M w (-1) < 0 := by
    have heq : uPoly M w (-1) = -(1 - M) * w ^ 2 := by unfold uPoly; ring
    rw [heq]
    nlinarith [hM.2]
  have hu_negM : 0 < uPoly M w (-M) := by
    have heq : uPoly M w (-M) = 2 * M * (1 - M ^ 2) := by unfold uPoly; ring
    rw [heq]
    have h1M2 : 0 < 1 - M ^ 2 := by nlinarith [hM.1, hM.2]
    nlinarith [hM.1]
  have hu_M : 0 < uPoly M w M := by
    have heq : uPoly M w M = 2 * M * w ^ 2 := by unfold uPoly; ring
    rw [heq]
    positivity [hM.1]
  have hu_Mhalf : uPoly M w (M + w / 2) < 0 := by
    have heq : uPoly M w (M + w / 2) =
        -(w / 2) * (2 * M * (1 - M - 5 * w / 2) + ((1 - M) ^ 2 - 5 * w ^ 2 / 4)) := by
      unfold uPoly; ring
    rw [heq]
    have h1 : 0 < 1 - M - 5 * w / 2 := by linarith
    have h2 : 0 < (1 - M) ^ 2 - 5 * w ^ 2 / 4 := by nlinarith
    have hsum : 0 < 2 * M * (1 - M - 5 * w / 2) + ((1 - M) ^ 2 - 5 * w ^ 2 / 4) := by
      nlinarith [hM.1, h1, h2]
    nlinarith [hw0, hsum]
  have hu_rhalf : uPoly M w (1 - w / 2) < 0 := by
    have heq : uPoly M w (1 - w / 2) =
        -w * ((1 - M - 5 * w / 2) + 3 / 4 * (1 - M) * w + 5 / 8 * w ^ 2) := by
      unfold uPoly; ring
    rw [heq]
    have h1 : 0 < 1 - M - 5 * w / 2 := by linarith
    have h2 : 0 < 3 / 4 * (1 - M) * w := by nlinarith [hM.2]
    nlinarith [sq_pos_of_ne_zero hw0.ne']
  have hu_1 : 0 < uPoly M w 1 := by
    have heq : uPoly M w 1 = (M + 1) * w ^ 2 := by unfold uPoly; ring
    rw [heq]
    nlinarith [hM.1]
  have hu_cont : Continuous (uPoly M w) := by unfold uPoly; fun_prop
  obtain ⟨ℓ, hℓ_mem, hℓ_zero⟩ := intermediate_value_Ioo (by linarith [hM.2] : (-1 : ℝ) ≤ -M)
    hu_cont.continuousOn ⟨hu_neg1, hu_negM⟩
  obtain ⟨Mtilde, hMt_mem, hMt_zero⟩ :=
    intermediate_value_Ioo' (by linarith : M ≤ M + w / 2)
      hu_cont.continuousOn ⟨hu_Mhalf, hu_M⟩
  obtain ⟨r, hr_mem, hr_zero⟩ :=
    intermediate_value_Ioo (by linarith : 1 - w / 2 ≤ 1)
      hu_cont.continuousOn ⟨hu_rhalf, hu_1⟩
  have hℓ_lt_Mt : ℓ < Mtilde := by linarith [hℓ_mem.2, hM.1, hMt_mem.1]
  have hMt_lt_r : Mtilde < r := by linarith [hMt_mem.2, hr_mem.1]
  have hℓ_lt_r : ℓ < r := lt_trans hℓ_lt_Mt hMt_lt_r
  have hfac : ∀ x : ℝ, uPoly M w x = (x - ℓ) * (x - Mtilde) * (x - r) :=
    uPoly_factor hℓ_zero hMt_zero hr_zero hℓ_lt_Mt.ne' hℓ_lt_r.ne' hMt_lt_r.ne'
  refine ⟨ℓ, hℓ_mem, Mtilde, hMt_mem, r, hr_mem, ?_, ?_, ?_, ?_⟩
  · refine fNK_antitone_aux hk0 hkn hw0.ne' (convex_Icc _ _) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hfac x]
    have h1 : x - ℓ ≤ 0 := by linarith [hx.2]
    have h2 : x - Mtilde < 0 := by linarith [hx.2]
    have h3 : x - r < 0 := by linarith [hx.2]
    nlinarith [mul_pos_of_neg_of_neg h2 h3]
  · refine fNK_monotone_aux hk0 hkn hw0.ne' (convex_Icc _ _) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hfac x]
    have h1 : 0 ≤ x - ℓ := by linarith [hx.1]
    have h2 : 0 ≤ Mtilde - x := by linarith [hx.2]
    have h3 : 0 ≤ r - x := by linarith [hx.2]
    have hrew : (x - ℓ) * (x - Mtilde) * (x - r) = (x - ℓ) * ((Mtilde - x) * (r - x)) := by ring
    rw [hrew]
    exact mul_nonneg h1 (mul_nonneg h2 h3)
  · refine fNK_antitone_aux hk0 hkn hw0.ne' (convex_Icc _ _) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hfac x]
    have h1 : 0 < x - ℓ := by linarith [hx.1]
    have h2 : 0 ≤ x - Mtilde := by linarith [hx.1]
    have h3 : x - r ≤ 0 := by linarith [hx.2]
    nlinarith [mul_nonneg h1.le h2]
  · refine fNK_monotone_aux hk0 hkn hw0.ne' (convex_Icc _ _) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hfac x]
    have h1 : 0 < x - ℓ := by linarith [hx.1]
    have h2 : 0 < x - Mtilde := by linarith [hx.1]
    have h3 : 0 ≤ x - r := by linarith [hx.1]
    positivity

/-! ### Outer-strip comparisons (`Lemma 6`) -/

private lemma five_lt_exp_two : (5 : ℝ) < Real.exp 2 := by
  have he_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
    linarith
  have he2 : Real.exp 2 = (Real.exp (1 / 2)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he2]
  have hpow : ((3 / 2 : ℝ) ^ 4) < (Real.exp (1 / 2)) ^ 4 :=
    pow_lt_pow_left₀ he_half (by norm_num) (by norm_num)
  linarith [show (5 : ℝ) < (3 / 2 : ℝ) ^ 4 by norm_num]

private lemma four_lt_sqrt_exp_two_sub_one_add_two :
    4 < Real.sqrt (Real.exp 2 - 1) + 2 := by
  have he2 : (5 : ℝ) < Real.exp 2 := five_lt_exp_two
  have hsqrt : (2 : ℝ) < Real.sqrt (Real.exp 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

private lemma mNK_sub_left_bound {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    {w : ℝ} (hw0 : 0 < w) (hn : 4 / w ≤ n) :
    0 < mNK n k - mNK (n - 1) k ∧ mNK n k - mNK (n - 1) k ≤ w / 4 := by
  unfold mNK
  have hn1 : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have h2k : 2 * (k : ℝ) < (n - 1 : ℕ) := by exact_mod_cast h2kn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have heq : 1 - 2 * (k : ℝ) / n - (1 - 2 * (k : ℝ) / ((n - 1 : ℕ) : ℝ)) =
      2 * (k : ℝ) / (n * ((n - 1 : ℕ) : ℝ)) := by
    rw [hcast]
    field_simp [hn0.ne', (by linarith [hn1, hcast] : (n : ℝ) - 1 ≠ 0)]
    ring
  rw [heq]
  constructor
  · positivity
  · have hstep1 : 2 * (k : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hn0 hn1) hn0]
      nlinarith
    have hstep2 : 1 / (n : ℝ) ≤ w / 4 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      have h4w : 4 ≤ (n : ℝ) * w := (div_le_iff₀ hw0).mp hn
      linarith
    exact le_trans hstep1 hstep2

private lemma mNK_sub_right_bound {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k < n - 1)
    {w : ℝ} (hw0 : 0 < w) (hn : 4 / w ≤ n) :
    mNK (n - 1) (k - 1) - mNK n k ≤ w / 2 := by
  unfold mNK
  have hn1 : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; norm_num
  have heq : 1 - 2 * ((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 - 2 * (k : ℝ) / n) =
      2 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    rw [hcast_n, hcast_k]
    field_simp [hn0.ne', (by linarith [hn1, hcast_n] : (n : ℝ) - 1 ≠ 0)]
    ring
  rw [heq]
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hstep1 : 2 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hn0 hn1) hn0, hcast_n]
    nlinarith
  have hstep2 : 2 / (n : ℝ) ≤ w / 2 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    have h4w : 4 ≤ (n : ℝ) * w := (div_le_iff₀ hw0).mp hn
    linarith
  exact le_trans hstep1 hstep2

private lemma log_fNK_endpoint_sum_nonpos {M c w : ℝ} (hw0 : 0 < w) (hM : M ∈ Set.Ioo (-1) 1)
    (hc_lo : -1 < c) (hc_lt : c < M) (hsqrt : Real.sqrt (Real.exp 2 - 1) * w ≤ 1 + c) :
    (1 + M) / 2 * Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) +
      (1 - M) / 2 * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2)) ≤ 0 := by
  have hw2_pos : 0 < w ^ 2 := sq_pos_of_ne_zero hw0.ne'
  have hden1_pos : 0 < (1 + c) ^ 2 + w ^ 2 := by positivity [hw2_pos]
  have hden2_pos : 0 < (1 - c) ^ 2 + w ^ 2 := by positivity [hw2_pos]
  have h4w2_pos : 0 < 4 + w ^ 2 := by linarith
  have h1c_pos : 0 < 1 - c := by linarith [hM.2]
  have h_quad : (4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2) ≤ (2 / (1 - c)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hden2_pos (sq_pos_of_ne_zero h1c_pos.ne')]
    have hsq4 : (1 - c) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg w]
  have h_half_log :
      (1 / 2 : ℝ) * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2)) ≤ (1 + M) / (1 - M) := by
    have h1 : Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2)) ≤ Real.log ((2 / (1 - c)) ^ 2) :=
      Real.log_le_log (div_pos h4w2_pos hden2_pos) h_quad
    have h2 : (1 / 2 : ℝ) * Real.log ((2 / (1 - c)) ^ 2) = Real.log (2 / (1 - c)) := by
      rw [Real.log_pow]; push_cast; ring
    have h3 : Real.log (2 / (1 - c)) ≤ 2 / (1 - c) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos zero_lt_two h1c_pos)
    have h4 : 2 / (1 - c) - 1 = (1 + c) / (1 - c) := by
      field_simp [h1c_pos.ne']; ring
    have h5 : (1 + c) / (1 - c) ≤ (1 + M) / (1 - M) := by
      rw [div_le_div_iff₀ h1c_pos (by linarith [hM.2])]
      nlinarith
    linarith
  have h_term2 : (1 - M) / 2 * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2)) ≤ 1 + M := by
    have hpos : 0 < 1 - M := sub_pos.mpr hM.2
    calc
      (1 - M) / 2 * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2))
          = (1 - M) * ((1 / 2 : ℝ) * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2))) := by ring
      _ ≤ (1 - M) * ((1 + M) / (1 - M)) := mul_le_mul_of_nonneg_left h_half_log hpos.le
      _ = 1 + M := by field_simp [hpos.ne']
  have he_sq : Real.exp 2 * w ^ 2 / ((1 + c) ^ 2 + w ^ 2) ≤ 1 := by
    rw [div_le_one hden1_pos]
    have hsq : (Real.sqrt (Real.exp 2 - 1) * w) ^ 2 ≤ (1 + c) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hw0.le) hsqrt 2
    have he2 : (Real.sqrt (Real.exp 2 - 1)) ^ 2 = Real.exp 2 - 1 :=
      Real.sq_sqrt (by linarith [five_lt_exp_two])
    rw [mul_pow, he2] at hsq
    linarith
  have h_log_e2 : Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) + 2 ≤ 0 := by
    have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
    have hlog_eq : Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) + 2 =
        Real.log (Real.exp 2 * w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) := by
      have : Real.exp 2 * w ^ 2 / ((1 + c) ^ 2 + w ^ 2) =
          Real.exp 2 * (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) := by ring
      rw [this, Real.log_mul he2_pos.ne' (div_pos hw2_pos hden1_pos).ne', Real.log_exp]
      ring
    rw [hlog_eq]
    exact Real.log_nonpos (div_pos (mul_pos he2_pos hw2_pos) hden1_pos).le he_sq
  have h1pM : 0 < (1 + M) / 2 := by linarith [hM.1]
  calc
    (1 + M) / 2 * Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) +
        (1 - M) / 2 * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2))
        ≤ (1 + M) / 2 * Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) + (1 + M) := by linarith
    _ = (1 + M) / 2 * (Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) + 2) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1pM.le h_log_e2

/-- Reflection identity $f_{m,j}(w, -x) = f_{m, m-j}(w, x)$ for $j \le m$. -/
theorem fNK_neg_arg {m j : ℕ} (hj : j ≤ m) (w x : ℝ) :
    fNK m j w (-x) = fNK m (m - j) w x := by
  unfold fNK
  rw [Nat.sub_sub_self hj]
  have h1 : (1 + -x) ^ 2 = (1 - x) ^ 2 := by ring
  have h2 : (1 - -x) ^ 2 = (1 + x) ^ 2 := by ring
  rw [h1, h2, mul_comm]

/-- Symmetry $M_{m, m-j} = -M_{m, j}$ for $0 < m$ and $j \le m$. -/
theorem mNK_sub_eq_neg {m j : ℕ} (hm0 : 0 < m) (hj : j ≤ m) :
    mNK m (m - j) = -mNK m j := by
  unfold mNK
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [Nat.cast_sub hj]
  field_simp [hm]
  ring

private lemma fNK_neg_one_le_of_bound {m j : ℕ} (hj0 : 0 < j) (hjm : j < m)
    {w c : ℝ} (hw0 : 0 < w) (hc_lo : -1 < c) (hc_lt : c < mNK m j)
    (hsqrt : Real.sqrt (Real.exp 2 - 1) * w ≤ 1 + c) :
    fNK m j w (-1) ≤ fNK m j w c := by
  have hf_neg1_pos : 0 < fNK m j w (-1) := fNK_pos m j hw0.ne' (-1)
  have hf_c_pos : 0 < fNK m j w c := fNK_pos m j hw0.ne' c
  rw [← Real.log_le_log_iff hf_neg1_pos hf_c_pos]
  have hw2_pos : 0 < w ^ 2 := sq_pos_of_ne_zero hw0.ne'
  have hden1_pos : 0 < (1 + c) ^ 2 + w ^ 2 := by positivity [hw2_pos]
  have hden2_pos : 0 < (1 - c) ^ 2 + w ^ 2 := by positivity [hw2_pos]
  have h4w2_pos : 0 < 4 + w ^ 2 := by linarith
  have hlog_neg1 : Real.log (fNK m j w (-1)) =
      ((m - j : ℕ) : ℝ) * Real.log (w ^ 2) + (j : ℝ) * Real.log (4 + w ^ 2) := by
    unfold fNK
    have h1 : (1 + (-1 : ℝ)) ^ 2 + w ^ 2 = w ^ 2 := by ring
    have h2 : (1 - (-1 : ℝ)) ^ 2 + w ^ 2 = 4 + w ^ 2 := by ring
    rw [h1, h2, Real.log_mul (pow_ne_zero _ hw2_pos.ne') (pow_ne_zero _ h4w2_pos.ne'),
      Real.log_pow _ (m - j), Real.log_pow _ j]
  have hlog_c : Real.log (fNK m j w c) =
      ((m - j : ℕ) : ℝ) * Real.log ((1 + c) ^ 2 + w ^ 2) +
        (j : ℝ) * Real.log ((1 - c) ^ 2 + w ^ 2) := by
    unfold fNK
    rw [Real.log_mul (pow_ne_zero _ hden1_pos.ne') (pow_ne_zero _ hden2_pos.ne'),
      Real.log_pow _ (m - j), Real.log_pow _ j]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmj_cast : ((m - j : ℕ) : ℝ) = (m : ℝ) * ((1 + mNK m j) / 2) := by
    rw [Nat.cast_sub hjm.le]; unfold mNK; field_simp [hm_pos.ne']; ring
  have hj_cast : (j : ℝ) = (m : ℝ) * ((1 - mNK m j) / 2) := by
    unfold mNK; field_simp [hm_pos.ne']; ring
  have hM_mem : mNK m j ∈ Set.Ioo (-1) 1 := by
    unfold mNK
    have hjr : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
    have hjmr : (j : ℝ) < m := Nat.cast_lt.mpr hjm
    constructor
    · have h2jm : 2 * (j : ℝ) / (m : ℝ) < 2 := (div_lt_iff₀ hm_pos).mpr (by linarith)
      linarith
    · linarith [div_pos (mul_pos zero_lt_two hjr) hm_pos]
  have hdiff : Real.log (fNK m j w (-1)) - Real.log (fNK m j w c) =
      (m : ℝ) * ((1 + mNK m j) / 2 * Real.log (w ^ 2 / ((1 + c) ^ 2 + w ^ 2)) +
        (1 - mNK m j) / 2 * Real.log ((4 + w ^ 2) / ((1 - c) ^ 2 + w ^ 2))) := by
    rw [hlog_neg1, hlog_c, hmj_cast, hj_cast,
      Real.log_div hw2_pos.ne' hden1_pos.ne', Real.log_div h4w2_pos.ne' hden2_pos.ne']
    ring
  have h_sum_nonpos :=
    @log_fNK_endpoint_sum_nonpos (mNK m j) c w hw0 hM_mem hc_lo hc_lt hsqrt
  have hdiff_nonpos : Real.log (fNK m j w (-1)) - Real.log (fNK m j w c) ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hm_pos.le h_sum_nonpos
  linarith

/-- Under the outer-strip conditions, $f_{n-1,k}(w, x) \le f_{n-1,k}(w, A-2w)$ for all
$x \in [-1, A - 2w]$. -/
theorem fNK_sub_one_le_left {w A : ℝ} (hw : w ∈ Set.Ioo 0 1) (hA : A ∈ Set.Ioo 0 1)
    (hB : A + 3 * w < 1) {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hn : 4 / w ≤ n) (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hw_le : w ≤ (1 - (A + 3 * w)) / (Real.sqrt (Real.exp 2 - 1) + 2))
    {x : ℝ} (hx : x ∈ Set.Icc (-1) (A - 2 * w)) :
    fNK (n - 1) k w x ≤ fNK (n - 1) k w (A - 2 * w) := by
  set M := mNK n k
  set M₁ := mNK (n - 1) k
  have hden_gt : 4 < Real.sqrt (Real.exp 2 - 1) + 2 := four_lt_sqrt_exp_two_sub_one_add_two
  have hden_pos : 0 < Real.sqrt (Real.exp 2 - 1) + 2 := by linarith
  have hw4_B : 4 * w < 1 - (A + 3 * w) := by
    have h1 := (le_div_iff₀ hden_pos).mp hw_le
    nlinarith [hw.1]
  have hw_lt1 : w < (1 - M₁) / 4 := by
    have hMM₁ := (mNK_sub_left_bound hk0 h2kn hw.1 hn).1
    linarith
  have hMM₁_le := (mNK_sub_left_bound hk0 h2kn hw.1 hn).2
  have hA2w_lt_M₁ : A - 2 * w < M₁ := by linarith [hw.1]
  obtain ⟨ℓ, hℓ_mem, Mtilde, hMt_mem, _, _, h_anti1, h_mono2, _, _⟩ :=
    exists_fNK_monotone_partition hk0 h2kn hw.1 hw_lt1
  have hw_sqrt : Real.sqrt (Real.exp 2 - 1) * w ≤ 1 + (A - 2 * w) := by
    have hle : w * (Real.sqrt (Real.exp 2 - 1) + 2) ≤ 1 - (A + 3 * w) :=
      (le_div_iff₀ hden_pos).mp hw_le
    rw [mul_add] at hle
    linarith [hA.1, hw.1]
  have h_neg1_le : fNK (n - 1) k w (-1) ≤ fNK (n - 1) k w (A - 2 * w) :=
    fNK_neg_one_le_of_bound hk0 (by omega) hw.1 (by linarith [hA.1, hw4_B]) hA2w_lt_M₁ hw_sqrt
  rcases le_or_gt x ℓ with hxℓ | hℓx
  · exact le_trans (h_anti1 ⟨le_rfl, hℓ_mem.1.le⟩ ⟨hx.1, hxℓ⟩ hx.1) h_neg1_le
  · have hA_in : A - 2 * w ∈ Set.Icc ℓ Mtilde := ⟨le_trans hℓx.le hx.2, by linarith [hMt_mem.1]⟩
    exact h_mono2 ⟨hℓx.le, le_trans hx.2 (by linarith [hMt_mem.1])⟩ hA_in hx.2

/-- Under the outer-strip conditions, $f_{n-1,k-1}(w, x) \le f_{n-1,k-1}(w, B+2w)$ for all
$x \in [B + 2w, 1]$ with $B = A + 3w$. -/
theorem fNK_sub_one_sub_one_le_right {w A : ℝ} (hw : w ∈ Set.Ioo 0 1)
    (hB : A + 3 * w < 1) {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hn : 4 / w ≤ n) (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hw_le : w ≤ (1 - (A + 3 * w)) / (Real.sqrt (Real.exp 2 - 1) + 2))
    {x : ℝ} (hx : x ∈ Set.Icc (A + 3 * w + 2 * w) 1) :
    fNK (n - 1) (k - 1) w x ≤ fNK (n - 1) (k - 1) w (A + 3 * w + 2 * w) := by
  have hk_gt_1 : 1 < k := by
    by_contra hk_le1
    have hk_eq1 : k = 1 := by omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h2_n : 2 / (n : ℝ) ≤ w / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      have h4w : 4 ≤ (n : ℝ) * w := (div_le_iff₀ hw.1).mp hn
      linarith
    have hM1 : mNK n k = 1 - 2 / (n : ℝ) := by simp [mNK, hk_eq1]
    linarith [hw.1]
  have hk1_pos : 0 < k - 1 := Nat.sub_pos_of_lt hk_gt_1
  have h2k1n : 2 * (k - 1) < n - 1 := by omega
  set M := mNK n k
  set M₂ := mNK (n - 1) (k - 1)
  have hden_gt : 4 < Real.sqrt (Real.exp 2 - 1) + 2 := four_lt_sqrt_exp_two_sub_one_add_two
  have hden_pos : 0 < Real.sqrt (Real.exp 2 - 1) + 2 := by linarith
  have hw4_B : 4 * w < 1 - (A + 3 * w) := by
    have h1 := (le_div_iff₀ hden_pos).mp hw_le
    nlinarith [hw.1]
  have hM₂_diff : M₂ - M ≤ w / 2 := mNK_sub_right_bound hk0 h2kn hw.1 hn
  have hw_lt2 : w < (1 - M₂) / 4 := by
    have : M₂ ≤ A + 2 * w := by linarith
    linarith
  have hM₂_half_lt : M₂ + w / 2 < A + 3 * w := by linarith [hw.1]
  obtain ⟨_, _, Mtilde, hMt_mem, r, hr_mem, _, _, h_anti3, h_mono4⟩ :=
    exists_fNK_monotone_partition hk1_pos h2k1n hw.1 hw_lt2
  have h_one_le : fNK (n - 1) (k - 1) w 1 ≤ fNK (n - 1) (k - 1) w (A + 3 * w + 2 * w) := by
    rw [← neg_neg (1 : ℝ), fNK_neg_arg (by omega : k - 1 ≤ n - 1),
      ← neg_neg (A + 3 * w + 2 * w), fNK_neg_arg (by omega : k - 1 ≤ n - 1)]
    refine fNK_neg_one_le_of_bound (by omega) (by omega) hw.1 (by linarith) ?_ ?_
    · rw [mNK_sub_eq_neg (by omega) (by omega)]
      dsimp [M₂] at hM₂_half_lt
      linarith [hw.1]
    · have hle : w * (Real.sqrt (Real.exp 2 - 1) + 2) ≤ 1 - (A + 3 * w) :=
        (le_div_iff₀ hden_pos).mp hw_le
      rw [mul_add] at hle
      linarith
  rcases le_or_gt r x with hrx | hxr
  · exact le_trans (h_mono4 ⟨hrx, hx.2⟩ ⟨hr_mem.2.le, le_rfl⟩ hx.2) h_one_le
  · have hB_in : A + 3 * w + 2 * w ∈ Set.Icc Mtilde r :=
      ⟨by linarith [hMt_mem.2, hw.1], le_trans hx.1 hxr.le⟩
    exact h_anti3 hB_in ⟨le_trans (by linarith [hMt_mem.2, hw.1]) hx.1, hxr.le⟩ hx.1

/-- Outer-strip bounds on $[-1, A - 2w]$ and $[B + 2w, 1]$ with $B = A + 3w$. -/
theorem fNK_sub_one_bounds {w A : ℝ} (hw : w ∈ Set.Ioo 0 1) (hA : A ∈ Set.Ioo 0 1)
    (hB : A + 3 * w < 1) {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hn : 4 / w ≤ n) (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hw_le : w ≤ (1 - (A + 3 * w)) / (Real.sqrt (Real.exp 2 - 1) + 2)) :
    (∀ x ∈ Set.Icc (-1) (A - 2 * w),
      fNK (n - 1) k w x ≤ fNK (n - 1) k w (A - 2 * w)) ∧
    (∀ x ∈ Set.Icc (A + 3 * w + 2 * w) 1,
      fNK (n - 1) (k - 1) w x ≤ fNK (n - 1) (k - 1) w (A + 3 * w + 2 * w)) :=
  ⟨fun _ hx ↦ fNK_sub_one_le_left hw hA hB hk0 h2kn hn hM_lo hM_hi hw_le hx,
    fun _ hx ↦ fNK_sub_one_sub_one_le_right hw hB hk0 h2kn hn hM_lo hM_hi hw_le hx⟩

end Papers.arxiv_2306_14315
