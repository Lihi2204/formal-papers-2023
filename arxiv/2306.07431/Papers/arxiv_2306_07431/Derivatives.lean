module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v3), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.StDerivCalculus
public import Papers.arxiv_2306_07431.DeformedBinomial
import Papers.arxiv_2306_07431.Convergence
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $(s,t)$-Derivatives of Deformed Binomial Powers and Series (Theorems 4 and 5)

This module formalizes Section 3.2, Theorems 4 and 5 (`theo_der_bino_a`, `theo_diff_k_binom`,
and the $(\varphi, \varphi')$ specialization, `main.tex` lines 506–541), of Ronald Orozco López,
*Deformed Newton's $(s,t)$-Binomial Series and Generating Functions of Generalized Central
Binomial Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v3`), under standard Lean
axioms.

## Source correspondence

- Section 3.2, Theorem 4 (`theo_der_bino_a`, lines 509–511): `stDeriv_deformedBinomPow_left`,
  `stDeriv_deformedBinomPow_right`, `stDeriv_deformedSubBinomPow_right`,
  `stDeriv_deformedBinom_left`, `stDeriv_deformedBinom_right`, `stDeriv_deformedSubBinom_right`.
- Section 3.2, $(\varphi, \varphi')$ specialization (line 528): `stDeriv_deformedBinom_phi_left`.
- Section 3.2, Theorem 5 (`theo_diff_k_binom`, lines 534–536):
  `stDerivIter_deformedBinomPow_left`, `stDerivIter_deformedBinomPow_right`,
  `stDerivIter_deformedSubBinomPow_right`, `stDerivIter_deformedBinom_left`,
  `stDerivIter_deformedBinom_right`, `stDerivIter_deformedSubBinom_right`.
- Joint non-vacuity witness: `stDeriv_deformedBinom_right_witness`.
-/

namespace Papers.arxiv_2306_07431

public section

/-! ### Private Combinatorial, Complex-Power, and Operator Helpers -/

private lemma fibonomial_mul_genFib_sub (s t α : ℂ) (k : ℕ) :
    fibonomial s t α k * genFib s t (α - k) = genFib s t α * fibonomial s t (α - 1) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm : genFib s t ((m : ℂ) + 1) = 0
    · rw [fibonomial_succ, fibonomial_succ]; push_cast; simp [hm]
    · have hcast : α - ((m + 1 : ℕ) : ℂ) = α - 1 - m := by push_cast; ring
      rw [fibonomial_succ, fibonomial_succ, hcast, ← mul_div_assoc, ih]; ring

private lemma fibonomial_succ_mul_genFib {s t : ℂ} {k : ℕ}
    (hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0) (α : ℂ) :
    fibonomial s t α (k + 1) * genFib s t ((k : ℂ) + 1) =
      genFib s t α * fibonomial s t (α - 1) k := by
  rw [fibonomial_succ, mul_assoc, div_mul_cancel₀ _ hfk1, fibonomial_mul_genFib_sub]

private lemma pow_chooseTwo_mul_pow (w : ℂ) (k : ℕ) :
    w ^ chooseTwo k * w ^ k = w ^ chooseTwo ((k + 1 : ℕ) : ℂ) := by
  rw [chooseTwo_natCast, chooseTwo_natCast, Complex.cpow_natCast, Complex.cpow_natCast,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm, pow_add]

private lemma pow_chooseTwo_succ_mul (v x : ℂ) (k : ℕ) :
    v ^ chooseTwo ((k + 1 : ℕ) : ℂ) * x ^ k = v ^ chooseTwo k * (v * x) ^ k := by
  rw [← pow_chooseTwo_mul_pow, mul_pow]; ring

private lemma cpow_mul_arg_mem {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (harg : a.arg + b.arg ∈ Set.Ioc (-Real.pi) Real.pi) (z : ℂ) :
    (a * b) ^ z = a ^ z * b ^ z := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
    Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb, ← Complex.exp_add]
  congr 1; rw [Complex.log_mul ha hb harg]; ring

private lemma cpow_chooseTwo_sub_one_mul {u x : ℂ} (hu : u ≠ 0) (hx : x ≠ 0)
    (harg : u.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi) (α : ℂ) (k : ℕ) :
    u ^ chooseTwo (α - k) * x ^ (α - 1 - k) =
      u ^ chooseTwo (α - 1 - k) * (u * x) ^ (α - 1 - k) := by
  have hexp : chooseTwo (α - k) = chooseTwo (α - 1 - k) + (α - 1 - k) := by
    simp only [chooseTwo_def]; ring
  rw [hexp, Complex.cpow_add _ _ hu, cpow_mul_arg_mem hu hx harg]; ring

private lemma stDeriv_const {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (c x : ℂ) :
    stDeriv s t (fun _ : ℂ => c) x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [stDeriv_at_zero hd]
  · simp [stDeriv_of_disc_ne_zero hd _ hx]

private lemma stDeriv_const_mul_fn_of_diff {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (c : ℂ)
    {f : ℂ → ℂ} (hf0 : DifferentiableAt ℂ f 0) (x : ℂ) :
    stDeriv s t (fun z => c * f z) x = c * stDeriv s t f x := by
  by_cases hx : x = 0
  · subst hx; rw [stDeriv_at_zero hd, stDeriv_at_zero hd, (hf0.hasDerivAt.const_mul c).deriv]
  · rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ hx]; ring

private lemma stDeriv_comp_const_mul {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (c : ℂ)
    {f : ℂ → ℂ} (x : ℂ) (hf0 : x = 0 → DifferentiableAt ℂ f 0) :
    stDeriv s t (fun z => f (c * z)) x = c * stDeriv s t f (c * x) := by
  by_cases hx : x = 0
  · subst hx; rw [mul_zero, stDeriv_at_zero hd, stDeriv_at_zero hd]
    have h1 : HasDerivAt (fun z : ℂ => c * z) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have h0 : HasDerivAt f (deriv f 0) (c * 0) := by simpa using (hf0 rfl).hasDerivAt
    have hcomp : HasDerivAt (fun z : ℂ => f (c * z)) (deriv f 0 * c) 0 := h0.comp (0 : ℂ) h1
    rw [hcomp.deriv, mul_comm]
  · by_cases hc : c = 0
    · subst hc; rw [stDeriv_of_disc_ne_zero hd _ hx]; simp
    · rw [stDeriv_of_disc_ne_zero hd _ hx, stDeriv_of_disc_ne_zero hd _ (mul_ne_zero hc hx),
        show c * (phi s t * x) = phi s t * (c * x) by ring,
        show c * (phi' s t * x) = phi' s t * (c * x) by ring]
      field_simp [hc, phi_sub_phi'_ne_zero hd, hx]

private lemma differentiableAt_sum_mul_pow (N : ℕ) (c : ℕ → ℂ) (p : ℕ → ℕ) (x : ℂ) :
    DifferentiableAt ℂ (fun z => ∑ k ∈ Finset.range N, c k * z ^ p k) x := by
  have h : (fun z => ∑ k ∈ Finset.range N, c k * z ^ p k) =
      ∑ k ∈ Finset.range N, fun z => c k * z ^ p k := by ext z; simp
  rw [h]; exact DifferentiableAt.sum fun k _ => (differentiableAt_id.pow (p k)).const_mul _

private lemma stDeriv_sum_mul_pow {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (N : ℕ)
    (c : ℕ → ℂ) (p : ℕ → ℕ) (x : ℂ) :
    stDeriv s t (fun z => ∑ k ∈ Finset.range N, c k * z ^ p k) x =
      ∑ k ∈ Finset.range N, c k * (genFib s t (p k) * x ^ (p k - 1)) := by
  classical
  induction N with
  | zero => simp [stDeriv_const hd]
  | succ N ih =>
    have hfun : (fun z => ∑ k ∈ Finset.range (N + 1), c k * z ^ p k) =
        fun z => 1 * (∑ k ∈ Finset.range N, c k * z ^ p k) + 1 * (c N * z ^ p N) := by
      ext z; simp [Finset.sum_range_succ]
    rw [hfun, stDeriv_linear s t 1 1 (by simp [hd, differentiableAt_sum_mul_pow]) (by simp [hd]),
      one_mul, one_mul, ih,
      stDeriv_const_mul_fn_of_diff hd (c N) (f := fun z => z ^ p N)
        (differentiableAt_id.pow (p N)) x,
      stDeriv_pow hd, Finset.sum_range_succ]

private lemma summable_mul_neg_one {c : ℕ → ℂ} {w x : ℂ}
    (h : Summable (fun n : ℕ => c n * (w * x) ^ n)) :
    Summable (fun n : ℕ => c n * (w * ((-1 : ℂ) * x)) ^ n) := by
  have hneg : Summable (fun n : ℕ => c n * (-(w * x)) ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow] using summable_norm_iff.mpr h)
  simpa only [show -(w * x) = w * ((-1 : ℂ) * x) by ring] using hneg

private lemma differentiableAt_deformedBinomPow_left (s t u v a : ℂ) (m : ℕ) (x : ℂ) :
    DifferentiableAt ℂ (fun z => deformedBinomPow s t u v z a m) x := by
  have h : (fun z => deformedBinomPow s t u v z a m) = fun z => ∑ k ∈ Finset.range (m + 1),
      (fibonomial s t m k * u ^ chooseTwo (m - k) * v ^ chooseTwo k * a ^ k) * z ^ (m - k) := by
    ext z; simp only [deformedBinomPow_def]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [h]; exact differentiableAt_sum_mul_pow (m + 1) _ _ x

private lemma differentiableAt_deformedBinomPow_right (s t u v a : ℂ) (m : ℕ) (x : ℂ) :
    DifferentiableAt ℂ (fun z => deformedBinomPow s t u v a z m) x := by
  have h : (fun z => deformedBinomPow s t u v a z m) = fun z => ∑ k ∈ Finset.range (m + 1),
      (fibonomial s t m k * u ^ chooseTwo (m - k) * v ^ chooseTwo k * a ^ (m - k)) * z ^ k := by
    ext z; simp [deformedBinomPow_def]
  rw [h]; exact differentiableAt_sum_mul_pow (m + 1) _ _ x

private lemma iter_pow_step_coeff {s t : ℂ} (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0)
    (w : ℂ) (k n : ℕ) (B : ℂ) :
    w ^ chooseTwo k * genFibFactorial s t k * fibonomial s t n k *
        (w ^ k * (genFib s t ((n - k : ℕ) : ℂ) * B)) =
      w ^ chooseTwo ((k + 1 : ℕ) : ℂ) * genFibFactorial s t (k + 1) *
        fibonomial s t n (k + 1) * B := by
  by_cases hkn : k < n
  · have hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0 := by
      simpa [Nat.cast_succ] using hfk (k + 1) (by omega)
    have hfib : fibonomial s t (n : ℂ) k * genFib s t ((n - k : ℕ) : ℂ) =
        fibonomial s t (n : ℂ) (k + 1) * genFib s t ((k : ℂ) + 1) := by
      rw [Nat.cast_sub (by omega), fibonomial_succ, mul_assoc, div_mul_cancel₀ _ hfk1]
    rw [show w ^ chooseTwo ↑k * genFibFactorial s t k * fibonomial s t ↑n k *
        (w ^ k * (genFib s t ↑(n - k) * B)) =
      (w ^ chooseTwo ↑k * w ^ k) * genFibFactorial s t k *
        (fibonomial s t ↑n k * genFib s t ↑(n - k)) * B by ring,
      pow_chooseTwo_mul_pow w k, hfib, genFibFactorial_succ]
    push_cast; ring
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hkn) with rfl | hlt
    · simp only [Nat.sub_self, Nat.cast_zero, genFib_zero, mul_zero, zero_mul]
      rw [fibonomial_nat_of_lt s t (Nat.lt_succ_self _)]; simp
    · rw [fibonomial_nat_of_lt s t hlt, fibonomial_nat_of_lt s t (Nat.lt_succ_of_lt hlt)]; simp

private lemma stDerivIter_pow_aux {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0) (F : ℕ → ℂ → ℂ) (ε w : ℂ)
    (hdiff : ∀ m, DifferentiableAt ℂ (F m) 0)
    (hstep : ∀ m y, stDeriv s t (F m) y = ε * genFib s t m * F (m - 1) (w * y))
    (k n : ℕ) (x : ℂ) :
    stDerivIter s t k (F n) x =
      ε ^ k * w ^ chooseTwo k * genFibFactorial s t k * fibonomial s t n k *
        F (n - k) (w ^ k * x) := by
  induction k generalizing n x with
  | zero => simp
  | succ k ih =>
    rw [stDerivIter_succ]
    have h0 : DifferentiableAt ℂ (fun z => F (n - k) (w ^ k * z)) 0 :=
      (by simpa using hdiff (n - k) : DifferentiableAt ℂ (F (n - k)) (w ^ k * 0)).comp 0
        (differentiableAt_id.const_mul _)
    rw [show stDerivIter s t k (F n) = fun z => (ε ^ k * w ^ chooseTwo k *
          genFibFactorial s t k * fibonomial s t n k) * F (n - k) (w ^ k * z) from
        funext (ih n),
      stDeriv_const_mul_fn_of_diff hd _ h0 x,
      stDeriv_comp_const_mul hd (w ^ k) x (fun _ => hdiff (n - k)), hstep (n - k) (w ^ k * x),
      show w * (w ^ k * x) = w ^ (k + 1) * x by rw [pow_succ]; ring,
      show n - k - 1 = n - (k + 1) by omega,
      show ε ^ k * w ^ chooseTwo ↑k * genFibFactorial s t k * fibonomial s t ↑n k *
          (w ^ k * (ε * genFib s t ↑(n - k) * F (n - (k + 1)) (w ^ (k + 1) * x))) =
        ε ^ (k + 1) * (w ^ chooseTwo ↑k * genFibFactorial s t k * fibonomial s t ↑n k *
          (w ^ k * (genFib s t ↑(n - k) * F (n - (k + 1)) (w ^ (k + 1) * x)))) by
        rw [pow_succ]; ring,
      iter_pow_step_coeff hfk w k n]
    ring

private lemma stDerivIter_series_aux {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0)
    (F : ℂ → ℂ → ℂ) (w α : ℂ) (hw : w ≠ 0) (P : ℕ → ℂ → Prop)
    (hP_φ : ∀ m y, P (m + 1) y → P m (phi s t * y))
    (hP_φ' : ∀ m y, P (m + 1) y → P m (phi' s t * y))
    (hstep : ∀ m y, y ≠ 0 → P (m + 1) y →
      stDeriv s t (F (α - m)) (w ^ m * y) =
        genFib s t (α - m) * F (α - m - 1) (w * (w ^ m * y)))
    (k : ℕ) {x : ℂ} (hx : x ≠ 0) (hP : P k x) :
    stDerivIter s t k (F α) x =
      w ^ chooseTwo k * genFibFactorial s t k * fibonomial s t α k *
        F (α - k) (w ^ k * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [stDerivIter_succ, stDeriv_of_disc_ne_zero hd _ hx,
      ih (mul_ne_zero (phi_ne_zero s ht) hx) (hP_φ k x hP),
      ih (mul_ne_zero (phi'_ne_zero s ht) hx) (hP_φ' k x hP)]
    have hs := hstep k x hx hP
    rw [stDeriv_of_disc_ne_zero hd _ (mul_ne_zero (pow_ne_zero k hw) hx),
      show phi s t * (w ^ k * x) = w ^ k * (phi s t * x) by ring,
      show phi' s t * (w ^ k * x) = w ^ k * (phi' s t * x) by ring] at hs
    have hquot : (F (α - k) (w ^ k * (phi s t * x)) - F (α - k) (w ^ k * (phi' s t * x))) /
        ((phi s t - phi' s t) * x) =
        w ^ k * (genFib s t (α - k) * F (α - k - 1) (w * (w ^ k * x))) := by
      rw [← hs]; field_simp [phi_sub_phi'_ne_zero hd, hx]
    have hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0 := by
      simpa [Nat.cast_succ] using hfk (k + 1) (by omega)
    rw [show ∀ A B C : ℂ, (C * A - C * B) / ((phi s t - phi' s t) * x) =
        C * ((A - B) / ((phi s t - phi' s t) * x)) from fun _ _ _ => by ring,
      hquot, show w * (w ^ k * x) = w ^ (k + 1) * x by rw [pow_succ]; ring,
      show α - (k : ℂ) - 1 = α - ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      show w ^ chooseTwo ↑k * genFibFactorial s t k * fibonomial s t α k *
          (w ^ k * (genFib s t (α - ↑k) * F (α - ↑(k + 1)) (w ^ (k + 1) * x))) =
        (w ^ chooseTwo ↑k * w ^ k) * genFibFactorial s t k *
          (fibonomial s t α k * genFib s t (α - ↑k)) *
          F (α - ↑(k + 1)) (w ^ (k + 1) * x) by ring,
      pow_chooseTwo_mul_pow w k,
      show fibonomial s t α k * genFib s t (α - k) =
        fibonomial s t α (k + 1) * genFib s t ((k : ℂ) + 1) by
          rw [fibonomial_succ, mul_assoc, div_mul_cancel₀ _ hfk1],
      genFibFactorial_succ]
    push_cast; ring

private lemma stDerivIter_comp_neg {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (m : ℕ) (f : ℂ → ℂ) {y : ℂ} (hy : y ≠ 0) :
    stDerivIter s t m (fun z => f ((-1 : ℂ) * z)) y =
      (-1 : ℂ) ^ m * stDerivIter s t m f ((-1 : ℂ) * y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ihm =>
    rw [stDerivIter_succ, stDeriv_of_disc_ne_zero hd _ hy,
      ihm (mul_ne_zero (phi_ne_zero s ht) hy), ihm (mul_ne_zero (phi'_ne_zero s ht) hy),
      show (-1 : ℂ) * (phi s t * y) = phi s t * ((-1 : ℂ) * y) by ring,
      show (-1 : ℂ) * (phi' s t * y) = phi' s t * ((-1 : ℂ) * y) by ring,
      stDerivIter_succ, stDeriv_of_disc_ne_zero hd _ (mul_ne_zero (by norm_num) hy), pow_succ]
    field_simp [phi_sub_phi'_ne_zero hd, hy]

private lemma mul_pow_shift₁ (a b c : ℂ) (i j k : ℕ) (y : ℂ) :
    a ^ i * b ^ j * c ^ k * (a * y) = a ^ (i + 1) * b ^ j * c ^ k * y := by rw [pow_succ]; ring

private lemma mul_pow_shift₂ (a b c : ℂ) (i j k : ℕ) (y : ℂ) :
    a ^ i * b ^ j * c ^ k * (b * y) = a ^ i * b ^ (j + 1) * c ^ k * y := by rw [pow_succ]; ring

/-! ### Section 3.2: $(s,t)$-Derivatives of Deformed Binomial Powers and Series (Theorem 4) -/

/-- Polynomial version of Theorem 4(1) (`theo_der_bino_a`, line 509):
$\mathbf{D}_{s,t}(x \oplus_{u,v} a)_{s,t}^{(n)} =
\{n\}_{s,t} (ux \oplus_{u,v} a)_{s,t}^{(n-1)}$ for all $x \in \mathbb{C}$
and $n \in \mathbb{N}$. -/
theorem stDeriv_deformedBinomPow_left {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (u v a x : ℂ) (n : ℕ) :
    stDeriv s t (fun z => deformedBinomPow s t u v z a n) x =
      genFib s t n * deformedBinomPow s t u v (u * x) a (n - 1) := by
  cases n with
  | zero =>
    rw [show (fun z => deformedBinomPow s t u v z a 0) = fun _ => 1 from
      funext fun z => deformedBinomPow_zero s t u v z a, stDeriv_const hd]; simp
  | succ m =>
    have hfun : (fun z => deformedBinomPow s t u v z a (m + 1)) =
        fun z => ∑ k ∈ Finset.range (m + 2),
          (fibonomial s t (m + 1) k * u ^ chooseTwo (m + 1 - k) *
            v ^ chooseTwo k * a ^ k) * z ^ (m + 1 - k) := by
      ext z; simp only [deformedBinomPow_def]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hfun, stDeriv_sum_mul_pow hd (m + 2) _ (fun k => m + 1 - k) x, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, genFib_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, deformedBinomPow_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub2 : m + 1 - k = (m - k) + 1 := by omega
    have hmk1 : (m : ℂ) + 1 - k = ↑(m - k) + 1 := by rw [Nat.cast_sub hkm]; ring
    have hfib : fibonomial s t ((m : ℂ) + 1) k * genFib s t ((m : ℂ) + 1 - k) =
        genFib s t ((m : ℂ) + 1) * fibonomial s t (m : ℂ) k := by
      simpa [add_sub_cancel_right] using fibonomial_mul_genFib_sub s t ((m : ℂ) + 1) k
    have hu_pow := pow_chooseTwo_succ_mul u x (m - k)
    rw [show m + 1 - k - 1 = m - k by omega, hsub2, Nat.cast_add, Nat.cast_one, ← hmk1]
    push_cast at hu_pow ⊢
    rw [show fibonomial s t (↑m + 1) k * u ^ chooseTwo (↑m + 1 - ↑k) * v ^ chooseTwo ↑k * a ^ k *
          (genFib s t (↑m + 1 - ↑k) * x ^ (m - k)) =
        (fibonomial s t (↑m + 1) k * genFib s t (↑m + 1 - ↑k)) *
          (u ^ chooseTwo (↑m + 1 - ↑k) * x ^ (m - k)) * v ^ chooseTwo ↑k * a ^ k by ring,
      hfib, hmk1, hu_pow, Nat.cast_sub hkm]; ring

/-- Polynomial version of Theorem 4(2) (`theo_der_bino_a`, line 510):
$\mathbf{D}_{s,t}(a \oplus_{u,v} x)_{s,t}^{(n)} =
\{n\}_{s,t} (a \oplus_{u,v} vx)_{s,t}^{(n-1)}$ for all $x \in \mathbb{C}$
and $n \in \mathbb{N}$. -/
theorem stDeriv_deformedBinomPow_right {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (u v a x : ℂ) (n : ℕ) :
    stDeriv s t (fun z => deformedBinomPow s t u v a z n) x =
      genFib s t n * deformedBinomPow s t u v a (v * x) (n - 1) := by
  cases n with
  | zero =>
    rw [show (fun z => deformedBinomPow s t u v a z 0) = fun _ => 1 from
      funext fun z => deformedBinomPow_zero s t u v a z, stDeriv_const hd]; simp
  | succ m =>
    have hfun : (fun z => deformedBinomPow s t u v a z (m + 1)) =
        fun z => ∑ k ∈ Finset.range (m + 2),
          (fibonomial s t (m + 1) k * u ^ chooseTwo (m + 1 - k) *
            v ^ chooseTwo k * a ^ (m + 1 - k)) * z ^ k := by
      ext z; simp only [deformedBinomPow_def]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hfun, stDeriv_sum_mul_pow hd (m + 2) _ (fun k => k) x, Finset.sum_range_succ']
    simp only [Nat.cast_zero, genFib_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, deformedBinomPow_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0 := by
      simpa [Nat.cast_succ] using hfk (k + 1) (by omega)
    have hfib : fibonomial s t ((m : ℂ) + 1) (k + 1) * genFib s t ((k : ℂ) + 1) =
        genFib s t ((m : ℂ) + 1) * fibonomial s t (m : ℂ) k := by
      simpa [add_sub_cancel_right] using fibonomial_succ_mul_genFib hfk1 ((m : ℂ) + 1)
    have hv_pow := pow_chooseTwo_succ_mul v x k
    rw [show m + 1 - (k + 1) = m - k by omega]
    push_cast at hv_pow ⊢
    rw [show (m : ℂ) + 1 - ((k : ℂ) + 1) = (m : ℂ) - k by ring,
      show fibonomial s t (↑m + 1) (k + 1) * u ^ chooseTwo (↑m - ↑k) * v ^ chooseTwo (↑k + 1) *
          a ^ (m - k) * (genFib s t (↑k + 1) * x ^ k) =
        (fibonomial s t (↑m + 1) (k + 1) * genFib s t (↑k + 1)) *
          u ^ chooseTwo (↑m - ↑k) * (v ^ chooseTwo (↑k + 1) * x ^ k) * a ^ (m - k) by ring,
      hfib, hv_pow, ← Nat.cast_sub hkm]; ring

/-- Polynomial version of Theorem 4(3) (`theo_der_bino_a`, line 511,
repairing $\oplus \to \ominus$):
$\mathbf{D}_{s,t}(a \ominus_{u,v} x)_{s,t}^{(n)} =
-\{n\}_{s,t} (a \ominus_{u,v} vx)_{s,t}^{(n-1)}$ for all $x \in \mathbb{C}$
and $n \in \mathbb{N}$. -/
theorem stDeriv_deformedSubBinomPow_right {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (u v a x : ℂ) (n : ℕ) :
    stDeriv s t (fun z => deformedBinomPow s t u v a (-z) n) x =
      -genFib s t n * deformedBinomPow s t u v a (-(v * x)) (n - 1) := by
  have hfun : (fun z => deformedBinomPow s t u v a (-z) n) =
      fun z => deformedBinomPow s t u v a ((-1 : ℂ) * z) n := by ext z; simp
  rw [hfun, stDeriv_comp_const_mul hd (-1) x
    (fun _ => differentiableAt_deformedBinomPow_right s t u v a n 0),
    stDeriv_deformedBinomPow_right hd hfk u v a ((-1 : ℂ) * x) n,
    show v * ((-1 : ℂ) * x) = -(v * x) by ring]
  ring

/-- Theorem 4(1) (`theo_der_bino_a`, line 509):
$\mathbf{D}_{s,t}(x \oplus_{u,v} a)_{s,t}^{(\alpha)} =
\{\alpha\}_{s,t} (ux \oplus_{u,v} a)_{s,t}^{(\alpha - 1)}$. -/
theorem stDeriv_deformedBinom_left {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    {u v a x : ℂ} (hu : u ≠ 0) (hx : x ≠ 0)
    (harg_ux : u.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg1 : (phi s t).arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : (phi' s t).arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (α : ℂ)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (phi s t * x) ^ (α - k) * a ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (phi' s t * x) ^ (α - k) * a ^ k)) :
    stDeriv s t (fun z => deformedBinomSeries s t u v z a α) x =
      genFib s t α * deformedBinomSeries s t u v (u * x) a (α - 1) := by
  rw [stDeriv_of_disc_ne_zero hd _ hx, deformedBinomSeries_def, deformedBinomSeries_def,
    ← hsum1.tsum_sub hsum2, ← tsum_div_const, deformedBinomSeries_def, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [cpow_mul_arg_mem (phi_ne_zero s ht) hx harg1,
    cpow_mul_arg_mem (phi'_ne_zero s ht) hx harg2]
  have hpow_x : x ^ (α - k) / x = x ^ (α - 1 - k) := by
    conv_rhs =>
      rw [show α - 1 - k = (α - k) - 1 by ring, Complex.cpow_sub _ _ hx, Complex.cpow_one]
  rw [show (fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
          (phi s t ^ (α - k) * x ^ (α - k)) * a ^ k -
        fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
          (phi' s t ^ (α - k) * x ^ (α - k)) * a ^ k) /
        ((phi s t - phi' s t) * x) =
      (fibonomial s t α k * ((phi s t ^ (α - k) - phi' s t ^ (α - k)) / (phi s t - phi' s t))) *
        (u ^ chooseTwo (α - k) * (x ^ (α - k) / x)) * v ^ chooseTwo k * a ^ k by
      field_simp [phi_sub_phi'_ne_zero hd, hx],
    ← genFib_def, hpow_x, fibonomial_mul_genFib_sub, cpow_chooseTwo_sub_one_mul hu hx harg_ux]
  ring

/-- Specialization of Theorem 4(1) (`main.tex` line 528) at $u = \varphi_{s,t}$ and
$v = \varphi'_{s,t}$:
$\mathbf{D}_{s,t}(x \oplus_{\varphi,\varphi'} a)_{s,t}^{(\alpha)} =
\{\alpha\}_{s,t}(\varphi_{s,t} x \oplus_{\varphi,\varphi'} a)_{s,t}^{(\alpha - 1)}$. -/
theorem stDeriv_deformedBinom_phi_left {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    {a x : ℂ} (hx : x ≠ 0)
    (harg1 : (phi s t).arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : (phi' s t).arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (α : ℂ)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t α k * phi s t ^ chooseTwo (α - k) * phi' s t ^ chooseTwo k *
        (phi s t * x) ^ (α - k) * a ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t α k * phi s t ^ chooseTwo (α - k) * phi' s t ^ chooseTwo k *
        (phi' s t * x) ^ (α - k) * a ^ k)) :
    stDeriv s t (fun z => deformedBinomSeries s t (phi s t) (phi' s t) z a α) x =
      genFib s t α *
        deformedBinomSeries s t (phi s t) (phi' s t) (phi s t * x) a (α - 1) :=
  stDeriv_deformedBinom_left ht hd (phi_ne_zero s ht) hx harg1 harg1 harg2 α hsum1 hsum2

/-- Theorem 4(2) (`theo_der_bino_a`, line 510):
$\mathbf{D}_{s,t}(a \oplus_{u,v} x)_{s,t}^{(\alpha)} =
\{\alpha\}_{s,t} (a \oplus_{u,v} vx)_{s,t}^{(\alpha - 1)}$. -/
theorem stDeriv_deformedBinom_right {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (u v a x α : ℂ) {R : ℝ}
    (hR1 : ‖phi s t * x‖ < R) (hR2 : ‖phi' s t * x‖ < R)
    (hsum : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        a ^ (α - k) * (R : ℂ) ^ k)) :
    stDeriv s t (fun z => deformedBinomSeries s t u v a z α) x =
      genFib s t α * deformedBinomSeries s t u v a (v * x) (α - 1) := by
  by_cases hx : x = 0
  · subst hx
    have hR0 : 0 < R := (norm_nonneg (phi s t * 0)).trans_lt hR1
    have hd0 := hasDerivAt_tsum_pow_zero hR0 hsum
    have hderiv :
        deriv (fun z => deformedBinomSeries s t u v a z α) 0 =
          fibonomial s t α 1 * u ^ chooseTwo (α - 1) * v ^ chooseTwo 1 * a ^ (α - 1) := by
      simpa [deformedBinomSeries_def] using hd0.deriv
    have hrhs :
        deformedBinomSeries s t u v a (v * 0) (α - 1) =
          u ^ chooseTwo (α - 1) * a ^ (α - 1) := by
      rw [mul_zero, deformedBinomSeries_def, tsum_eq_single 0]
      · simp
      · intro k hk; simp [hk]
    rw [stDeriv_at_zero hd, hderiv, hrhs, fibonomial_one hd, chooseTwo_one, Complex.cpow_zero]
    ring
  · have hsum1 : Summable (fun k : ℕ =>
        fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
          a ^ (α - k) * (phi s t * x) ^ k) :=
      summable_pow_of_summable_real hsum hR1
    have hsum2 : Summable (fun k : ℕ =>
        fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
          a ^ (α - k) * (phi' s t * x) ^ k) :=
      summable_pow_of_summable_real hsum hR2
    have hsub_sum := (hsum1.sub hsum2).div_const ((phi s t - phi' s t) * x)
    rw [stDeriv_of_disc_ne_zero hd _ hx, deformedBinomSeries_def, deformedBinomSeries_def,
      ← hsum1.tsum_sub hsum2, ← tsum_div_const, hsub_sum.tsum_eq_zero_add]
    simp only [pow_zero, sub_self, zero_div, zero_add, deformedBinomSeries_def, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0 := by
      simpa [Nat.cast_succ] using hfk (k + 1) (by omega)
    have hcp : ∀ w : ℂ, w ^ (k + 1) = w ^ ((k : ℂ) + 1) := fun w => by
      rw [← Complex.cpow_natCast]; push_cast; rfl
    rw [mul_pow (phi s t) x, mul_pow (phi' s t) x,
      show (fibonomial s t α (k + 1) * u ^ chooseTwo (α - ↑(k + 1)) * v ^ chooseTwo ↑(k + 1) *
            a ^ (α - ↑(k + 1)) * (phi s t ^ (k + 1) * x ^ (k + 1)) -
          fibonomial s t α (k + 1) * u ^ chooseTwo (α - ↑(k + 1)) * v ^ chooseTwo ↑(k + 1) *
            a ^ (α - ↑(k + 1)) * (phi' s t ^ (k + 1) * x ^ (k + 1))) /
          ((phi s t - phi' s t) * x) =
        (fibonomial s t α (k + 1) *
            ((phi s t ^ ((k : ℂ) + 1) - phi' s t ^ ((k : ℂ) + 1)) / (phi s t - phi' s t))) *
          u ^ chooseTwo (α - ↑(k + 1)) * (v ^ chooseTwo ↑(k + 1) * (x ^ (k + 1) / x)) *
          a ^ (α - ↑(k + 1)) by
        rw [hcp (phi s t), hcp (phi' s t)]; field_simp [phi_sub_phi'_ne_zero hd, hx],
      ← genFib_def, fibonomial_succ_mul_genFib hfk1,
      show x ^ (k + 1) / x = x ^ k by rw [pow_succ, mul_div_cancel_right₀ _ hx],
      show α - ((k + 1 : ℕ) : ℂ) = α - 1 - k by push_cast; ring, pow_chooseTwo_succ_mul]
    ring

/-- Theorem 4(3) (`theo_der_bino_a`, line 511, repairing source $\oplus \to \ominus$):
$\mathbf{D}_{s,t}(a \ominus_{u,v} x)_{s,t}^{(\alpha)} =
-\{\alpha\}_{s,t} (a \ominus_{u,v} vx)_{s,t}^{(\alpha - 1)}$. -/
theorem stDeriv_deformedSubBinom_right {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (u v a x α : ℂ) {R : ℝ}
    (hR1 : ‖phi s t * x‖ < R) (hR2 : ‖phi' s t * x‖ < R)
    (hsum : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        a ^ (α - k) * (R : ℂ) ^ k)) :
    stDeriv s t (fun z => deformedSubBinomSeries s t u v a z α) x =
      -genFib s t α * deformedSubBinomSeries s t u v a (v * x) (α - 1) := by
  have hR0 : 0 < R := (norm_nonneg (phi s t * x)).trans_lt hR1
  have hdiff0 : DifferentiableAt ℂ (fun z => deformedBinomSeries s t u v a z α) 0 := by
    simpa only [deformedBinomSeries_def] using (hasDerivAt_tsum_pow_zero hR0 hsum).differentiableAt
  have hfun : (fun z => deformedSubBinomSeries s t u v a z α) =
      fun z => deformedBinomSeries s t u v a ((-1 : ℂ) * z) α := by
    ext z; simp [deformedSubBinomSeries_def]
  rw [hfun, stDeriv_comp_const_mul hd (-1) x (fun _ => hdiff0),
    stDeriv_deformedBinom_right hd hfk u v a ((-1 : ℂ) * x) α
      (by simpa [mul_neg, mul_one, norm_neg] using hR1)
      (by simpa [mul_neg, mul_one, norm_neg] using hR2) hsum,
    deformedSubBinomSeries_def, show v * ((-1 : ℂ) * x) = -(v * x) by ring]
  ring

/-! ### Section 3.2: $k$-th Iterated $(s,t)$-Derivatives (Theorem 5) -/

/-- Polynomial version of Theorem 5(1) (`theo_diff_k_binom`, line 534):
$\mathbf{D}_{s,t}^k(x \oplus_{u,v} a)_{s,t}^{(n)} =
u^{\binom{k}{2}} \{k\}_{s,t}! \fibonomial{n}{k}_{s,t} (u^k x \oplus_{u,v} a)_{s,t}^{(n-k)}$
for all $x \in \mathbb{C}$ and $n, k \in \mathbb{N}$. -/
theorem stDerivIter_deformedBinomPow_left {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0) (u v a : ℂ) (k n : ℕ) (x : ℂ) :
    stDerivIter s t k (fun z => deformedBinomPow s t u v z a n) x =
      u ^ chooseTwo k * genFibFactorial s t k * fibonomial s t n k *
        deformedBinomPow s t u v (u ^ k * x) a (n - k) := by
  simpa using stDerivIter_pow_aux hd hfk (fun m z => deformedBinomPow s t u v z a m) 1 u
    (fun m => differentiableAt_deformedBinomPow_left s t u v a m 0)
    (fun m y => by simpa using stDeriv_deformedBinomPow_left hd u v a y m) k n x

/-- Polynomial version of Theorem 5(2) (`theo_diff_k_binom`, line 535, repairing
$u^{\binom{k}{2}} \to v^{\binom{k}{2}}$ and $v^4 \to v^k x$):
$\mathbf{D}_{s,t}^k(a \oplus_{u,v} x)_{s,t}^{(n)} =
v^{\binom{k}{2}} \{k\}_{s,t}! \fibonomial{n}{k}_{s,t} (a \oplus_{u,v} v^k x)_{s,t}^{(n-k)}$
for all $x \in \mathbb{C}$ and $n, k \in \mathbb{N}$. -/
theorem stDerivIter_deformedBinomPow_right {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0) (u v a : ℂ) (k n : ℕ) (x : ℂ) :
    stDerivIter s t k (fun z => deformedBinomPow s t u v a z n) x =
      v ^ chooseTwo k * genFibFactorial s t k * fibonomial s t n k *
        deformedBinomPow s t u v a (v ^ k * x) (n - k) := by
  simpa using stDerivIter_pow_aux hd hfk (fun m z => deformedBinomPow s t u v a z m) 1 v
    (fun m => differentiableAt_deformedBinomPow_right s t u v a m 0)
    (fun m y => by simpa using stDeriv_deformedBinomPow_right hd hfk u v a y m) k n x

/-- Polynomial version of Theorem 5(3) (`theo_diff_k_binom`, line 536):
$\mathbf{D}_{s,t}^k(a \ominus_{u,v} x)_{s,t}^{(n)} =
(-1)^k v^{\binom{k}{2}} \{k\}_{s,t}! \fibonomial{n}{k}_{s,t}
(a \ominus_{u,v} v^k x)_{s,t}^{(n-k)}$
for all $x \in \mathbb{C}$ and $n, k \in \mathbb{N}$. -/
theorem stDerivIter_deformedSubBinomPow_right {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0) (u v a : ℂ) (k n : ℕ) (x : ℂ) :
    stDerivIter s t k (fun z => deformedBinomPow s t u v a (-z) n) x =
      (-1 : ℂ) ^ k * v ^ chooseTwo k * genFibFactorial s t k * fibonomial s t n k *
        deformedBinomPow s t u v a (-(v ^ k * x)) (n - k) :=
  stDerivIter_pow_aux hd hfk (fun m z => deformedBinomPow s t u v a (-z) m) (-1) v
    (fun m => (differentiableAt_deformedBinomPow_right s t u v a m (-0)).comp (0 : ℂ)
      (hasDerivAt_neg (0 : ℂ)).differentiableAt)
    (fun m y => by rw [stDeriv_deformedSubBinomPow_right hd hfk u v a y m]; ring) k n x

/-- Theorem 5(1) (`theo_diff_k_binom`, line 534):
$\mathbf{D}_{s,t}^k(x \oplus_{u,v} a)_{s,t}^{(\alpha)} =
u^{\binom{k}{2}} \{k\}_{s,t}! \fibonomial{\alpha}{k}_{s,t}
(u^k x \oplus_{u,v} a)_{s,t}^{(\alpha - k)}$. -/
theorem stDerivIter_deformedBinom_left {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0)
    {u v a : ℂ} (hu : u ≠ 0) (k : ℕ) (α : ℂ) {x : ℂ} (hx : x ≠ 0)
    (harg_u : ∀ j < k, ∀ a' b' : ℕ, a' + b' + j ≤ k →
      u.arg + (phi s t ^ a' * phi' s t ^ b' * u ^ j * x).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg_φ : ∀ j < k, ∀ a' b' : ℕ, a' + b' + j ≤ k →
      (phi s t).arg + (phi s t ^ a' * phi' s t ^ b' * u ^ j * x).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg_φ' : ∀ j < k, ∀ a' b' : ℕ, a' + b' + j ≤ k →
      (phi' s t).arg + (phi s t ^ a' * phi' s t ^ b' * u ^ j * x).arg ∈
        Set.Ioc (-Real.pi) Real.pi)
    (hsum : ∀ j < k, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ k + 1 →
      Summable (fun n : ℕ =>
        fibonomial s t (α - j) n * u ^ chooseTwo (α - j - n) * v ^ chooseTwo n *
          (phi s t ^ a' * phi' s t ^ b' * u ^ j * x) ^ (α - j - n) * a ^ n)) :
    stDerivIter s t k (fun z => deformedBinomSeries s t u v z a α) x =
      u ^ chooseTwo k * genFibFactorial s t k * fibonomial s t α k *
        deformedBinomSeries s t u v (u ^ k * x) a (α - k) := by
  let P (m : ℕ) (y : ℂ) : Prop :=
    (∀ j < m, ∀ a' b' : ℕ, a' + b' + j ≤ m →
      let w := phi s t ^ a' * phi' s t ^ b' * u ^ j * y
      u.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi ∧
        (phi s t).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi ∧
        (phi' s t).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi) ∧
    (∀ j < m, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ m + 1 →
      Summable (fun n : ℕ =>
        fibonomial s t (α - j) n * u ^ chooseTwo (α - j - n) * v ^ chooseTwo n *
          (phi s t ^ a' * phi' s t ^ b' * u ^ j * y) ^ (α - j - n) * a ^ n))
  refine stDerivIter_series_aux ht hd hfk (fun β z => deformedBinomSeries s t u v z a β) u α hu
    P ?_ ?_ ?_ k hx ⟨fun j hj a' b' hab =>
      ⟨harg_u j hj a' b' hab, harg_φ j hj a' b' hab, harg_φ' j hj a' b' hab⟩, hsum⟩
  · intro m y ⟨harg, hs⟩
    exact ⟨fun j hj a' b' hab => mul_pow_shift₁ (phi s t) (phi' s t) u a' b' j y ▸
        harg j (by omega) (a' + 1) b' (by omega),
      fun j hj a' b' h1 h2 => by
        simpa only [← mul_pow_shift₁] using hs j (by omega) (a' + 1) b' (by omega) (by omega)⟩
  · intro m y ⟨harg, hs⟩
    exact ⟨fun j hj a' b' hab => mul_pow_shift₂ (phi s t) (phi' s t) u a' b' j y ▸
        harg j (by omega) a' (b' + 1) (by omega),
      fun j hj a' b' h1 h2 => by
        simpa only [← mul_pow_shift₂] using hs j (by omega) a' (b' + 1) (by omega) (by omega)⟩
  · intro m y hy ⟨harg, hs⟩
    have hm0 := harg m (by omega) 0 0 (by omega)
    exact stDeriv_deformedBinom_left ht hd hu (mul_ne_zero (pow_ne_zero m hu) hy)
      (by simpa using hm0.1) (by simpa using hm0.2.1) (by simpa using hm0.2.2) (α - m)
      (by simpa [mul_assoc] using hs m (by omega) 1 0 (by omega) (by omega))
      (by simpa [mul_assoc] using hs m (by omega) 0 1 (by omega) (by omega))

private lemma stDerivIter_deformedBinom_right_vzero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0) (u a : ℂ) (k : ℕ) (α x : ℂ) {R : ℝ}
    (hR1 : k = 1 → ‖phi s t * x‖ < R) (hR2 : k = 1 → ‖phi' s t * x‖ < R)
    (hsum : k = 1 → Summable (fun n : ℕ =>
      fibonomial s t α n * u ^ chooseTwo (α - n) * (0 : ℂ) ^ chooseTwo n *
        a ^ (α - n) * (R : ℂ) ^ n)) :
    stDerivIter s t k (fun z => deformedBinomSeries s t u 0 a z α) x =
      (0 : ℂ) ^ chooseTwo k * genFibFactorial s t k * fibonomial s t α k *
        deformedBinomSeries s t u 0 a ((0 : ℂ) ^ k * x) (α - k) := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      simpa [fibonomial_one hd, genFib_one hd] using
        stDeriv_deformedBinom_right hd hfk u 0 a x α (hR1 rfl) (hR2 rfl) (hsum rfl)
    | succ m =>
      have hseries : (fun z => deformedBinomSeries s t u 0 a z α) =
          fun z => ∑ n ∈ Finset.range 2,
            (fibonomial s t α n * u ^ chooseTwo (α - n) * a ^ (α - n)) * z ^ n := by
        ext z; rw [deformedBinomSeries_def, tsum_eq_sum (s := Finset.range 2)]
        · refine Finset.sum_congr rfl fun n hn => ?_
          rcases (by simp at hn; omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
        · intro n hn
          rw [chooseTwo_natCast n, Complex.zero_cpow (Nat.cast_ne_zero.mpr
            (Nat.choose_pos (by simp at hn; omega)).ne')]; ring
      have hd1 : stDeriv s t (fun z => deformedBinomSeries s t u 0 a z α) =
          fun _ => fibonomial s t α 1 * u ^ chooseTwo (α - 1) * a ^ (α - 1) := by
        ext z; rw [hseries, stDeriv_sum_mul_pow hd 2 _ (fun n => n) z]
        simp [Finset.sum_range_succ, genFib_one hd]
      have hiter2 : ∀ m z,
          stDerivIter s t (m + 2) (fun w => deformedBinomSeries s t u 0 a w α) z = 0 := by
        intro m; induction m with
        | zero => intro z; rw [stDerivIter_succ, stDerivIter_succ, stDerivIter_zero,
            hd1, stDeriv_const hd]
        | succ m ihm => intro z; rw [stDerivIter_succ, funext ihm, stDeriv_const hd]
      rw [hiter2 m x, chooseTwo_natCast (m + 2), Complex.zero_cpow (Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega : 2 ≤ m + 2)).ne')]; ring

private lemma stDerivIter_deformedBinom_right_ne_zero {s t : ℂ} (ht : t ≠ 0)
    (hd : s ^ 2 + 4 * t ≠ 0) (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0)
    {u v a : ℂ} (hv : v ≠ 0) (k : ℕ) (α : ℂ) {x : ℂ} (hx : x ≠ 0) {R : ℝ}
    (hRx : ∀ j < k, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ k + 1 →
      ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * x‖ < R)
    (hsum : ∀ j < k, Summable (fun n : ℕ =>
      fibonomial s t (α - j) n * u ^ chooseTwo (α - j - n) * v ^ chooseTwo n *
        a ^ (α - j - n) * (R : ℂ) ^ n)) :
    stDerivIter s t k (fun z => deformedBinomSeries s t u v a z α) x =
      v ^ chooseTwo k * genFibFactorial s t k * fibonomial s t α k *
        deformedBinomSeries s t u v a (v ^ k * x) (α - k) := by
  let P (m : ℕ) (y : ℂ) : Prop :=
    m ≤ k ∧ ∀ j < m, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ m + 1 →
      ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * y‖ < R
  refine stDerivIter_series_aux ht hd hfk (fun β z => deformedBinomSeries s t u v a z β)
    v α hv P ?_ ?_ ?_ k hx ⟨le_rfl, hRx⟩
  · intro m y ⟨hm_le, hm⟩
    refine ⟨by omega, fun j hj a' b' h1 h2 => ?_⟩
    simpa only [← mul_pow_shift₁] using hm j (by omega) (a' + 1) b' (by omega) (by omega)
  · intro m y ⟨hm_le, hm⟩
    refine ⟨by omega, fun j hj a' b' h1 h2 => ?_⟩
    simpa only [← mul_pow_shift₂] using hm j (by omega) a' (b' + 1) (by omega) (by omega)
  · intro m y hy ⟨hm_le, hm⟩
    exact stDeriv_deformedBinom_right hd hfk u v a (v ^ m * y) (α - m)
      (by simpa [mul_assoc] using hm m (by omega) 1 0 (by omega) (by omega))
      (by simpa [mul_assoc] using hm m (by omega) 0 1 (by omega) (by omega))
      (hsum m (by omega))

private lemma hasDerivAt_deformedBinomSeries_scaled_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (u v a β c : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hsum : Summable (fun n : ℕ =>
      fibonomial s t β n * u ^ chooseTwo (β - n) * v ^ chooseTwo n *
        a ^ (β - n) * (R : ℂ) ^ n)) :
    HasDerivAt (fun z => deformedBinomSeries s t u v a (c * z) β)
      (c * genFib s t β * u ^ chooseTwo (β - 1) * a ^ (β - 1)) 0 := by
  have hbase : HasDerivAt (fun w => deformedBinomSeries s t u v a w β)
      (fibonomial s t β 1 * u ^ chooseTwo (β - 1) * v ^ chooseTwo 1 * a ^ (β - 1)) (c * 0) := by
    simpa [deformedBinomSeries_def, mul_zero] using hasDerivAt_tsum_pow_zero hR0 hsum
  have hmul : HasDerivAt (fun z : ℂ => c * z) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have hcomp := hbase.comp (0 : ℂ) hmul
  have hval : fibonomial s t β 1 * u ^ chooseTwo (β - 1) * v ^ chooseTwo 1 * a ^ (β - 1) * c =
      c * genFib s t β * u ^ chooseTwo (β - 1) * a ^ (β - 1) := by
    rw [fibonomial_one hd, chooseTwo_one, Complex.cpow_zero]; ring
  simpa only [Function.comp_def, hval] using hcomp

private lemma norm_pow_mul_lt_of_ball {s t v z : ℂ} {k r : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hrk : r ≤ k)
    (hz : z ∈ Metric.ball (0 : ℂ)
      (R / ((max 1 (max ‖phi s t‖ ‖phi' s t‖)) ^ (k + 1) * (max 1 ‖v‖) ^ k * 2))) :
    ∀ j < r, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ r + 1 →
      ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * z‖ < R := by
  intro j hj a' b' _ hab
  set M : ℝ := max 1 (max ‖phi s t‖ ‖phi' s t‖)
  set V : ℝ := max 1 ‖v‖
  have hM1 : 1 ≤ M := le_max_left _ _
  have hV1 : 1 ≤ V := le_max_left _ _
  have hφM : ‖phi s t‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hφ'M : ‖phi' s t‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hvV : ‖v‖ ≤ V := le_max_right _ _
  have hMV_pos : 0 < M ^ (k + 1) * V ^ k := by positivity
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hpow : ‖phi s t ^ a' * phi' s t ^ b' * v ^ j‖ ≤ M ^ (k + 1) * V ^ k := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    calc
      ‖phi s t‖ ^ a' * ‖phi' s t‖ ^ b' * ‖v‖ ^ j ≤ M ^ a' * M ^ b' * V ^ j := by gcongr
      _ = M ^ (a' + b') * V ^ j := by rw [pow_add]
      _ ≤ M ^ (k + 1) * V ^ k :=
        mul_le_mul (pow_le_pow_right₀ hM1 (by omega)) (pow_le_pow_right₀ hV1 (by omega))
          (by positivity) (by positivity)
  calc
    ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * z‖ =
        ‖phi s t ^ a' * phi' s t ^ b' * v ^ j‖ * ‖z‖ := norm_mul _ _
    _ ≤ (M ^ (k + 1) * V ^ k) * ‖z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg z)
    _ < (M ^ (k + 1) * V ^ k) * (R / (M ^ (k + 1) * V ^ k * 2)) :=
      mul_lt_mul_of_pos_left hz hMV_pos
    _ = R / 2 := by field_simp [hMV_pos.ne']
    _ < R := half_lt_self hR0

/-- Theorem 5(2) (`theo_diff_k_binom`, line 535, repairing $u^{\binom{k}{2}} \to v^{\binom{k}{2}}$
and $v^4 \to v^k x$):
$\mathbf{D}_{s,t}^k(a \oplus_{u,v} x)_{s,t}^{(\alpha)} =
v^{\binom{k}{2}} \{k\}_{s,t}! \fibonomial{\alpha}{k}_{s,t}
(a \oplus_{u,v} v^k x)_{s,t}^{(\alpha - k)}$. -/
theorem stDerivIter_deformedBinom_right {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0)
    (u v a : ℂ) (k : ℕ) (α x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hRx : ∀ j < k, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ k + 1 →
      ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * x‖ < R)
    (hsum : ∀ j < k, Summable (fun n : ℕ =>
      fibonomial s t (α - j) n * u ^ chooseTwo (α - j - n) * v ^ chooseTwo n *
        a ^ (α - j - n) * (R : ℂ) ^ n)) :
    stDerivIter s t k (fun z => deformedBinomSeries s t u v a z α) x =
      v ^ chooseTwo k * genFibFactorial s t k * fibonomial s t α k *
        deformedBinomSeries s t u v a (v ^ k * x) (α - k) := by
  by_cases hv : v = 0
  · subst hv
    exact stDerivIter_deformedBinom_right_vzero hd hfk u a k α x
      (fun hk1 => by subst hk1; simpa using hRx 0 (by omega) 1 0 (by omega) (by omega))
      (fun hk1 => by subst hk1; simpa using hRx 0 (by omega) 0 1 (by omega) (by omega))
      (fun hk1 => by subst hk1; simpa using hsum 0 (by omega))
  · by_cases hx : x = 0
    · subst hx
      suffices hzero : ∀ r ≤ k,
          stDerivIter s t r (fun z => deformedBinomSeries s t u v a z α) 0 =
            v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r *
              deformedBinomSeries s t u v a (v ^ r * 0) (α - r) from hzero k le_rfl
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        let ε : ℝ := R / ((max 1 (max ‖phi s t‖ ‖phi' s t‖)) ^ (k + 1) * (max 1 ‖v‖) ^ k * 2)
        have hε0 : 0 < ε := by positivity
        let g : ℂ → ℂ := fun z =>
          v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r *
            deformedBinomSeries s t u v a (v ^ r * z) (α - r)
        have hev : stDerivIter s t r (fun z => deformedBinomSeries s t u v a z α) =ᶠ[nhds 0] g := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε0) fun z hz => ?_
          by_cases hz0 : z = 0
          · subst hz0; exact ih (by omega)
          · exact stDerivIter_deformedBinom_right_ne_zero ht hd hfk hv r α hz0
              (norm_pow_mul_lt_of_ball hR0 (by omega) hz)
              (fun j hj => hsum j (by omega))
        have hder_eq :
            stDeriv s t (stDerivIter s t r (fun z => deformedBinomSeries s t u v a z α)) 0 =
              deriv g 0 := by
          rw [stDeriv_at_zero hd, hev.deriv_eq]
        have hg_der := (hasDerivAt_deformedBinomSeries_scaled_zero hd u v a (α - r) (v ^ r)
          hR0 (hsum r (by omega))).const_mul
            (v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r)
        have hfk1 : genFib s t ((r : ℂ) + 1) ≠ 0 := by
          simpa [Nat.cast_succ] using hfk (r + 1) (by omega)
        have hrhs0 :
            deformedBinomSeries s t u v a (v ^ (r + 1) * 0) (α - ((r + 1 : ℕ) : ℂ)) =
              u ^ chooseTwo (α - r - 1) * a ^ (α - r - 1) := by
          rw [mul_zero, deformedBinomSeries_def, tsum_eq_single 0]
          · simp only [Nat.cast_add, Nat.cast_one, fibonomial_zero, CharP.cast_eq_zero,
              sub_zero, one_mul, chooseTwo_zero, Complex.cpow_zero, mul_one, pow_zero]
            rw [show α - ((r : ℂ) + 1) = α - r - 1 by ring]
          · intro n hn; simp [hn]
        rw [stDerivIter_succ, hder_eq, hg_der.deriv, hrhs0,
          show α - (r : ℂ) - 1 = α - r - 1 by rfl,
          show v ^ chooseTwo ↑r * genFibFactorial s t r * fibonomial s t α r *
              (v ^ r * genFib s t (α - ↑r) * u ^ chooseTwo (α - ↑r - 1) * a ^ (α - ↑r - 1)) =
            (v ^ chooseTwo ↑r * v ^ r) * genFibFactorial s t r *
              (fibonomial s t α r * genFib s t (α - ↑r)) *
              (u ^ chooseTwo (α - ↑r - 1) * a ^ (α - ↑r - 1)) by ring,
          pow_chooseTwo_mul_pow v r,
          show fibonomial s t α r * genFib s t (α - r) =
            fibonomial s t α (r + 1) * genFib s t ((r : ℂ) + 1) by
              rw [fibonomial_succ, mul_assoc, div_mul_cancel₀ _ hfk1],
          genFibFactorial_succ]
        push_cast; ring
    · exact stDerivIter_deformedBinom_right_ne_zero ht hd hfk hv k α hx hRx hsum

/-- Theorem 5(3) (`theo_diff_k_binom`, line 536):
$\mathbf{D}_{s,t}^k(a \ominus_{u,v} x)_{s,t}^{(\alpha)} =
(-1)^k v^{\binom{k}{2}} \{k\}_{s,t}! \fibonomial{\alpha}{k}_{s,t}
(a \ominus_{u,v} v^k x)_{s,t}^{(\alpha - k)}$. -/
theorem stDerivIter_deformedSubBinom_right {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ m : ℕ, 1 ≤ m → genFib s t m ≠ 0)
    (u v a : ℂ) (k : ℕ) (α x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hRx : ∀ j < k, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ k + 1 →
      ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * x‖ < R)
    (hsum : ∀ j < k, Summable (fun n : ℕ =>
      fibonomial s t (α - j) n * u ^ chooseTwo (α - j - n) * v ^ chooseTwo n *
        a ^ (α - j - n) * (R : ℂ) ^ n)) :
    stDerivIter s t k (fun z => deformedSubBinomSeries s t u v a z α) x =
      (-1 : ℂ) ^ k * v ^ chooseTwo k * genFibFactorial s t k * fibonomial s t α k *
        deformedSubBinomSeries s t u v a (v ^ k * x) (α - k) := by
  have hfun : (fun z => deformedSubBinomSeries s t u v a z α) =
      fun z => deformedBinomSeries s t u v a ((-1 : ℂ) * z) α := by
    ext z; simp [deformedSubBinomSeries_def]
  have hne : ∀ y : ℂ, y ≠ 0 → ∀ (r : ℕ), r ≤ k →
      (∀ j < r, ∀ a' b' : ℕ, 1 ≤ a' + b' → a' + b' + j ≤ r + 1 →
        ‖phi s t ^ a' * phi' s t ^ b' * v ^ j * y‖ < R) →
      stDerivIter s t r (fun z => deformedSubBinomSeries s t u v a z α) y =
        (-1 : ℂ) ^ r * v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r *
          deformedSubBinomSeries s t u v a (v ^ r * y) (α - r) := by
    intro y hy r hr hyR
    rw [hfun, stDerivIter_comp_neg ht hd r (fun z => deformedBinomSeries s t u v a z α) hy,
      stDerivIter_deformedBinom_right ht hd hfk u v a r α ((-1 : ℂ) * y) hR0
        (fun j hj a' b' h1 h2 => by
          simpa [mul_assoc, norm_mul, norm_neg, norm_one, mul_one] using hyR j hj a' b' h1 h2)
        (fun j hj => hsum j (by omega)),
      deformedSubBinomSeries_def, show v ^ r * ((-1 : ℂ) * y) = -(v ^ r * y) by ring]
    ring
  by_cases hx : x = 0
  · subst hx
    suffices hzero : ∀ r ≤ k,
        stDerivIter s t r (fun z => deformedSubBinomSeries s t u v a z α) 0 =
          (-1 : ℂ) ^ r * v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r *
            deformedSubBinomSeries s t u v a (v ^ r * 0) (α - r) from hzero k le_rfl
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      let ε : ℝ := R / ((max 1 (max ‖phi s t‖ ‖phi' s t‖)) ^ (k + 1) * (max 1 ‖v‖) ^ k * 2)
      have hε0 : 0 < ε := by positivity
      let g : ℂ → ℂ := fun z =>
        (-1 : ℂ) ^ r * v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r *
          deformedBinomSeries s t u v a (-(v ^ r) * z) (α - r)
      have hev :
          stDerivIter s t r (fun z => deformedSubBinomSeries s t u v a z α) =ᶠ[nhds 0] g := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε0) fun z hz => ?_
        by_cases hz0 : z = 0
        · subst hz0
          simpa [g, deformedSubBinomSeries_def] using ih (by omega)
        · simpa [g, deformedSubBinomSeries_def, neg_mul] using
            hne z hz0 r (by omega) (norm_pow_mul_lt_of_ball hR0 (by omega) hz)
      have hder_eq :
          stDeriv s t (stDerivIter s t r (fun z => deformedSubBinomSeries s t u v a z α)) 0 =
            deriv g 0 := by
        rw [stDeriv_at_zero hd, hev.deriv_eq]
      have hg_der := (hasDerivAt_deformedBinomSeries_scaled_zero hd u v a (α - r) (-(v ^ r))
        hR0 (hsum r (by omega))).const_mul
          ((-1 : ℂ) ^ r * v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t α r)
      have hfk1 : genFib s t ((r : ℂ) + 1) ≠ 0 := by
        simpa [Nat.cast_succ] using hfk (r + 1) (by omega)
      have hrhs0 :
          deformedSubBinomSeries s t u v a (v ^ (r + 1) * 0) (α - ((r + 1 : ℕ) : ℂ)) =
            u ^ chooseTwo (α - r - 1) * a ^ (α - r - 1) := by
        rw [mul_zero, deformedSubBinomSeries_def, neg_zero, deformedBinomSeries_def,
          tsum_eq_single 0]
        · simp only [Nat.cast_add, Nat.cast_one, fibonomial_zero, CharP.cast_eq_zero,
            sub_zero, one_mul, chooseTwo_zero, Complex.cpow_zero, mul_one, pow_zero]
          rw [show α - ((r : ℂ) + 1) = α - r - 1 by ring]
        · intro n hn; simp [hn]
      rw [stDerivIter_succ, hder_eq, hg_der.deriv, hrhs0,
        show α - (r : ℂ) - 1 = α - r - 1 by rfl,
        show (-1 : ℂ) ^ r * v ^ chooseTwo ↑r * genFibFactorial s t r * fibonomial s t α r *
            (-(v ^ r) * genFib s t (α - ↑r) * u ^ chooseTwo (α - ↑r - 1) *
              a ^ (α - ↑r - 1)) =
          (-1 : ℂ) ^ (r + 1) * (v ^ chooseTwo ↑r * v ^ r) * genFibFactorial s t r *
            (fibonomial s t α r * genFib s t (α - ↑r)) *
            (u ^ chooseTwo (α - ↑r - 1) * a ^ (α - ↑r - 1)) by rw [pow_succ]; ring,
        pow_chooseTwo_mul_pow v r,
        show fibonomial s t α r * genFib s t (α - r) =
          fibonomial s t α (r + 1) * genFib s t ((r : ℂ) + 1) by
            rw [fibonomial_succ, mul_assoc, div_mul_cancel₀ _ hfk1],
        genFibFactorial_succ]
      push_cast; ring
  · exact hne x hx k le_rfl hRx

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for `stDeriv_deformedBinom_right` at
$(s, t, u, v, a, x, \alpha) = (3, -2, 1, 1, 1, 1, 1/2)$, where $|uv| = 1 < 2 = |t|$ and
$|q| = |\varphi'_{3,-2}/\varphi_{3,-2}| = 1/2 \ne 1$, discharging the convergence-disk
`Summable` hypothesis via `deformedBinom_summable_of_mul_lt`. -/
theorem stDeriv_deformedBinom_right_witness :
    stDeriv 3 (-2) (fun z => deformedBinomSeries 3 (-2) 1 1 1 z ((1 : ℂ) / 2)) 1 =
      genFib 3 (-2) ((1 : ℂ) / 2) *
        deformedBinomSeries 3 (-2) 1 1 1 1 ((1 : ℂ) / 2 - 1) := by
  have hd : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 := by norm_num
  have hdisc : ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  have hφ : phi 3 (-2) = 2 := by simp only [phi_def, hdisc]; norm_num
  have hφ' : phi' 3 (-2) = 1 := by simp only [phi'_def, hdisc]; norm_num
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib 3 (-2) k ≠ 0 := fun k hk => by
    rw [genFib_def, hφ, hφ', Complex.cpow_natCast, Complex.cpow_natCast, one_pow,
      show (2 : ℂ) - 1 = 1 by norm_num, div_one]
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_pow, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : k ≠ 0)]
  have hs : Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2 - k) *
        (1 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((1 : ℂ) / 2 - k) * ((3 : ℝ) : ℂ) ^ k) := by
    have hsum := deformedBinom_summable_of_mul_lt (u := 1) (v := 1) (by norm_num) hd
      one_ne_zero hfk (by rw [hφ', hφ]; norm_num) (by norm_num) ((1 : ℂ) / 2) ((3 : ℝ) : ℂ)
    exact (congrArg Summable (funext fun k => by
      rw [deformedBinomCoeff_def]; simp [Complex.one_cpow])).mp hsum
  simpa only [one_mul] using
    stDeriv_deformedBinom_right hd hfk 1 1 1 1 ((1 : ℂ) / 2) (R := 3)
      (by rw [hφ]; norm_num) (by rw [hφ']; norm_num) hs

end

end Papers.arxiv_2306_07431
