module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v1), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.CentralBinomial
public import Papers.arxiv_2306_07431.StDerivCalculus
public import Papers.arxiv_2306_07431.Convergence
public import Papers.arxiv_2306_07431.SpecializationsAndInfProd
public import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Rational-Power Binomial Series and Generalized Catalan Generating Functions

Formalization of Section 5 (`def_roots`, Proposition 7, Theorems 7–12) and Eq. 2 (`genCatalan`)
of Ronald Orozco López (`arXiv:2306.07431v1`), under standard Lean axioms:

- Rational-power deformed binomial series (`deformedRootSeries`, `deformedRecipRootSeries`,
  `deformedSubRootSeries`, `deformedSubRecipRootSeries`), Proposition 7, and Theorem 7.
- Generalized Catalan numbers (`genCatalan`), Theorem 8 ($x = 1/4$), repaired $(1,q)$-analog,
  and $(1+q,-q)$ infinite-product identity ($|\varphi| = 1$).
- Theorem 9 ($x = \pm 1/8$ with factor $2$), Theorem 10, repaired Theorem 11, Theorem 12, and
  joint non-vacuity witness `catalan_gf_joint_witness` at $(s, t, v, x) = (3, -2, 1/16, 1/8)$.
-/

namespace Papers.arxiv_2306_07431

/-! ### Private Algebraic and Analytic Helpers -/

private lemma cpow_chooseTwo_nat_succ (v : ℂ) (k : ℕ) :
    v ^ chooseTwo ((k + 1 : ℕ) : ℂ) = v ^ chooseTwo k * v ^ k := by
  rw [chooseTwo_natCast, chooseTwo_natCast, Complex.cpow_natCast, Complex.cpow_natCast,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm, pow_add]

private lemma genFibFactorial_ne_zero {s t : ℂ}
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) : ∀ m : ℕ, genFibFactorial s t m ≠ 0
  | 0 => by simp
  | j + 1 => by
    rw [genFibFactorial_succ]
    exact mul_ne_zero (genFibFactorial_ne_zero hfk j)
      (by simpa [Nat.cast_succ] using hfk (j + 1) (by omega))

private lemma genFibFactorial_two_mul (s t : ℂ) : ∀ k : ℕ,
    genFibFactorial s t (2 * k) =
      (∏ i ∈ Finset.range k, genFib s t (2 * i + 1)) *
        genFibFactorial s t k * genLucasFactorial s t k
  | 0 => by simp
  | m + 1 => by
    have hdbl : genFib s t (((2 * m + 1 : ℕ) : ℂ) + 1) =
        genFib s t (m + 1) * genLucas s t (m + 1) := by
      rw [show (((2 * m + 1 : ℕ) : ℂ) + 1) = 2 * ((m : ℂ) + 1) by push_cast; ring,
        ← genFib_mul_genLucas]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, genFibFactorial_succ, genFibFactorial_succ,
      genFibFactorial_two_mul s t m, Finset.prod_range_succ, genFibFactorial_succ,
      genLucasFactorial_succ, hdbl]
    push_cast; ring

private lemma fibonomial_two_mul_succ {s t : ℂ} (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (n : ℕ) :
    fibonomial s t (2 * (n + 1)) (n + 1) =
      (fibonomial s t (2 * n) n / genFib s t (n + 1)) *
        genFib s t (2 * n + 1) * genLucas s t (n + 1) := by
  have h1 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  have h2 : 2 * n - n = n := by omega
  rw [show (2 : ℂ) * ((n : ℂ) + 1) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring,
    show (2 : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl,
    fibonomial_nat_eq_div (by omega) (by rw [h1]; exact genFibFactorial_ne_zero hfk (n + 1)),
    h1, fibonomial_nat_eq_div (by omega) (by rw [h2]; exact genFibFactorial_ne_zero hfk n),
    h2, genFibFactorial_two_mul, genFibFactorial_two_mul, Finset.prod_range_succ,
    genFibFactorial_succ, genLucasFactorial_succ]
  push_cast
  field_simp [genFibFactorial_ne_zero hfk n,
    show genFib s t ((n : ℂ) + 1) ≠ 0 from by
      simpa [Nat.cast_succ] using hfk (n + 1) (by omega)]

private lemma stDeriv_deformedBinomSeries_one_left {s t v : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) {x : ℂ} (hx : x ≠ 0) (α : ℂ)
    (hsum1 : Summable (fun k : ℕ => deformedBinomCoeff s t 1 v α k * (phi s t * x) ^ k))
    (hsum2 : Summable (fun k : ℕ => deformedBinomCoeff s t 1 v α k * (phi' s t * x) ^ k)) :
    stDeriv s t (fun z => deformedBinomSeries s t 1 v 1 z α) x =
      genFib s t α * deformedBinomSeries s t 1 v 1 (v * x) (α - 1) := by
  have hdiff := phi_sub_phi'_ne_zero hd
  rw [stDeriv_of_disc_ne_zero hd _ hx, deformedBinomSeries_one_left_eq_tsum,
    deformedBinomSeries_one_left_eq_tsum, deformedBinomSeries_one_left_eq_tsum,
    ← hsum1.tsum_sub hsum2, ← tsum_div_const, ← tsum_mul_left,
    ((hsum1.sub hsum2).div_const _).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, sub_self, zero_div, zero_add]
  refine tsum_congr fun k => ?_
  have hfk1 : genFib s t ((k : ℂ) + 1) ≠ 0 := by
    simpa [Nat.cast_succ] using hfk (k + 1) (by omega)
  have hfib : fibonomial s t α (k + 1) * genFib s t ((k : ℂ) + 1) =
      genFib s t α * fibonomial s t (α - 1) k := by
    simp only [fibonomial_def, Finset.prod_range_succ', genFibFactorial_succ]
    rw [Finset.prod_congr rfl fun j _ =>
      show genFib s t (α - ((j + 1 : ℕ) : ℂ)) = genFib s t (α - 1 - j) by
        congr 1; push_cast; ring]
    simp only [Nat.cast_zero, sub_zero]; field_simp [hfk1]
  have hgen : (phi s t ^ (k + 1) - phi' s t ^ (k + 1)) / (phi s t - phi' s t) =
      genFib s t ((k : ℂ) + 1) := by rw [genFib_def]; congr 1; norm_cast
  rw [mul_pow, mul_pow, pow_succ x k, mul_pow v x]
  calc
    (deformedBinomCoeff s t 1 v α (k + 1) * (phi s t ^ (k + 1) * (x ^ k * x)) -
        deformedBinomCoeff s t 1 v α (k + 1) * (phi' s t ^ (k + 1) * (x ^ k * x))) /
          ((phi s t - phi' s t) * x) =
      deformedBinomCoeff s t 1 v α (k + 1) *
        ((phi s t ^ (k + 1) - phi' s t ^ (k + 1)) / (phi s t - phi' s t)) * x ^ k := by
      field_simp [hdiff, hx]
    _ = genFib s t α * (deformedBinomCoeff s t 1 v (α - 1) k * (v ^ k * x ^ k)) := by
      rw [hgen, deformedBinomCoeff_def, deformedBinomCoeff_def, cpow_chooseTwo_nat_succ,
        Complex.one_cpow, Complex.one_cpow]
      linear_combination v ^ chooseTwo ↑k * v ^ k * x ^ k * hfib

private lemma tsum_even_of_odd_zero {a : ℕ → ℂ} (hsum : Summable a)
    (hodd : ∀ n : ℕ, a (2 * n + 1) = 0) : (∑' k : ℕ, a k) = ∑' n : ℕ, a (2 * n) := by
  have he := hsum.comp_injective (fun j₁ j₂ (h : 2 * j₁ = 2 * j₂) => by omega)
  have ho := hsum.comp_injective (fun j₁ j₂ (h : 2 * j₁ + 1 = 2 * j₂ + 1) => by omega)
  rw [← tsum_even_add_odd he ho, tsum_congr hodd, tsum_zero, add_zero]

private lemma two_mul_chooseTwo_succ (n : ℕ) :
    2 * ((n + 1).choose 2 : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linear_combination ih

public section

/-! ### Section 5.1: Rational-Power Deformed $(s,t)$-Binomial Series -/

/-- Rational-power $(1,v)$-deformed $(s,t)$-binomial series (`def_roots`, line 676). -/
noncomputable def deformedRootSeries (s t v x : ℂ) (n m : ℕ) : ℂ :=
  deformedBinomSeries s t 1 v 1 x ((n : ℂ) / m)

/-- Reciprocal rational-power $(1,v)$-deformed $(s,t)$-binomial series (`def_roots`, line 680). -/
noncomputable def deformedRecipRootSeries (s t v x : ℂ) (n m : ℕ) : ℂ :=
  deformedBinomSeries s t 1 v 1 x (-((n : ℂ) / m))

/-- Difference rational-power series $\sqrt[(m)]{(1 \ominus_{1,v} x)_{s,t}^{(n)}}$. -/
noncomputable def deformedSubRootSeries (s t v x : ℂ) (n m : ℕ) : ℂ :=
  deformedSubBinomSeries s t 1 v 1 x ((n : ℂ) / m)

/-- Reciprocal difference rational-power series $\sqrt[(m)]{(1 \ominus_{1,v} x)_{s,t}^{(-n)}}$. -/
noncomputable def deformedSubRecipRootSeries (s t v x : ℂ) (n m : ℕ) : ℂ :=
  deformedSubBinomSeries s t 1 v 1 x (-((n : ℂ) / m))

lemma deformedRootSeries_def (s t v x : ℂ) (n m : ℕ) :
    deformedRootSeries s t v x n m = deformedBinomSeries s t 1 v 1 x ((n : ℂ) / m) := by rfl
lemma deformedRecipRootSeries_def (s t v x : ℂ) (n m : ℕ) :
    deformedRecipRootSeries s t v x n m =
      deformedBinomSeries s t 1 v 1 x (-((n : ℂ) / m)) := by rfl
lemma deformedSubRootSeries_def (s t v x : ℂ) (n m : ℕ) :
    deformedSubRootSeries s t v x n m =
      deformedSubBinomSeries s t 1 v 1 x ((n : ℂ) / m) := by rfl
lemma deformedSubRecipRootSeries_def (s t v x : ℂ) (n m : ℕ) :
    deformedSubRecipRootSeries s t v x n m =
      deformedSubBinomSeries s t 1 v 1 x (-((n : ℂ) / m)) := by rfl
lemma deformedSubRootSeries_eq (s t v x : ℂ) (n m : ℕ) :
    deformedSubRootSeries s t v x n m = deformedRootSeries s t v (-x) n m := by
  rw [deformedSubRootSeries_def, deformedSubBinomSeries_def, deformedRootSeries_def]
lemma deformedSubRecipRootSeries_eq (s t v x : ℂ) (n m : ℕ) :
    deformedSubRecipRootSeries s t v x n m = deformedRecipRootSeries s t v (-x) n m := by
  rw [deformedSubRecipRootSeries_def, deformedSubBinomSeries_def, deformedRecipRootSeries_def]

/-- Proposition 7(1) (line 688): $\sqrt[(n)]{(1 \oplus_{1,v} x)_{s,t}^{(n)}} = 1 + x$. -/
theorem deformedRootSeries_self {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (v x : ℂ)
    {n : ℕ} (hn : n ≠ 0) : deformedRootSeries s t v x n n = 1 + x := by
  rw [deformedRootSeries_def, div_self (Nat.cast_ne_zero.mpr hn), ← Nat.cast_one,
    deformedBinomSeries_natCast, deformedBinomPow_one hd]

/-- Proposition 7(2) (line 689):
$\sqrt[(m)]{(1 \oplus_{1,v} x)_{s,t}^{(nm)}} = (1 \oplus_{1,v} x)_{s,t}^{(n)}$. -/
theorem deformedRootSeries_mul (s t v x : ℂ) (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    deformedRootSeries s t v x (n * m) m = deformedBinomSeries s t 1 v 1 x n := by
  rw [deformedRootSeries_def, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm)]

/-- Proposition 7(3) (line 690):
$\sqrt[(m)]{(1 \oplus_{1,v} x)_{s,t}^{(n+m)}} =
\sqrt[(m)]{(1 \oplus_{1,v} \varphi_{s,t} x)_{s,t}^{(n)}} +
x \sqrt[(m)]{(\varphi'_{s,t} \oplus_{1,v} v x)_{s,t}^{(n)}}$. -/
theorem deformedRootSeries_add {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (v x : ℂ) (n : ℕ) {m : ℕ} (hm : m ≠ 0)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t ((n : ℂ) / m) k * (1 : ℂ) ^ chooseTwo ((n : ℂ) / m - k) *
        v ^ chooseTwo k * (1 * (1 : ℂ)) ^ ((n : ℂ) / m - k) * (phi s t * x) ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t ((n : ℂ) / m) k * (1 : ℂ) ^ chooseTwo ((n : ℂ) / m - k) *
        v ^ chooseTwo k * (phi' s t * 1) ^ ((n : ℂ) / m - k) * (v * x) ^ k)) :
    deformedRootSeries s t v x (n + m) m =
      deformedRootSeries s t v (phi s t * x) n m +
        x * deformedBinomSeries s t 1 v (phi' s t) (v * x) ((n : ℂ) / m) := by
  rw [deformedRootSeries_def, show (((n + m : ℕ) : ℂ) / m) = (n : ℂ) / m + 1 by
      rw [Nat.cast_add, add_div, div_self (Nat.cast_ne_zero.mpr hm)],
    deformedBinomSeries_succ₁ ht hd hfk one_ne_zero one_ne_zero
      (by simp [Real.pi_pos, Real.pi_pos.le])
      (by rw [Complex.arg_one, add_zero]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩)
      _ hsum1 hsum2,
    one_mul, one_mul, mul_one, deformedRootSeries_def]

/-- Theorem 7 (line 697): iterated $(s,t)$-derivative of
$\sqrt[(m)]{(1 \oplus_{1,v} x)_{s,t}^{(n)}}$. -/
theorem stDerivIter_deformedRootSeries {s t v : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ j : ℕ, 1 ≤ j → genFib s t j ≠ 0) (hv : v ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (n m k : ℕ)
    (hsum : ∀ (j a b : ℕ), j + a + b ≤ k →
      Summable (fun r : ℕ =>
        deformedBinomCoeff s t 1 v ((n : ℂ) / m - j) r *
          (phi s t ^ a * phi' s t ^ b * v ^ j * x) ^ r)) :
    stDerivIter s t k (fun z => deformedRootSeries s t v z n m) x =
      v ^ chooseTwo k * genFibFactorial s t k * fibonomial s t ((n : ℂ) / m) k *
        deformedBinomSeries s t 1 v 1 (v ^ k * x) ((n : ℂ) / m - k) := by
  have hgen : ∀ (r a b : ℕ), r + a + b ≤ k →
      stDerivIter s t r (fun z => deformedRootSeries s t v z n m)
          (phi s t ^ a * phi' s t ^ b * x) =
        v ^ chooseTwo r * genFibFactorial s t r * fibonomial s t ((n : ℂ) / m) r *
          deformedBinomSeries s t 1 v 1 (v ^ r * (phi s t ^ a * phi' s t ^ b * x))
            ((n : ℂ) / m - r) := by
    intro r
    induction r with
    | zero => intro a b _; simp [deformedRootSeries_def]
    | succ j ih =>
      intro a b hab
      let u := phi s t ^ a * phi' s t ^ b * x
      have hy : u ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero a (phi_ne_zero s ht))
        (pow_ne_zero b (phi'_ne_zero s ht))) hx
      have hvj : v ^ j * u ≠ 0 := mul_ne_zero (pow_ne_zero j hv) hy
      have ih1 := ih (a + 1) b (by omega)
      have ih2 := ih a (b + 1) (by omega)
      rw [show phi s t ^ (a + 1) * phi' s t ^ b * x = phi s t * u by
        dsimp only [u]; rw [pow_succ']; ring] at ih1
      rw [show phi s t ^ a * phi' s t ^ (b + 1) * x = phi' s t * u by
        dsimp only [u]; rw [pow_succ']; ring] at ih2
      rw [stDerivIter_succ, stDeriv_of_disc_ne_zero hd _ hy, ih1, ih2, ← mul_sub, mul_div_assoc,
        ← stDeriv_of_disc_ne_zero hd
          (fun z => deformedBinomSeries s t 1 v 1 (v ^ j * z) ((n : ℂ) / m - j)) hy]
      have hscale :
          stDeriv s t (fun z => deformedBinomSeries s t 1 v 1 (v ^ j * z) ((n : ℂ) / m - j)) u =
          v ^ j * stDeriv s t (fun w => deformedBinomSeries s t 1 v 1 w ((n : ℂ) / m - j))
            (v ^ j * u) := by
        rw [stDeriv_of_disc_ne_zero hd _ hy, stDeriv_of_disc_ne_zero hd _ hvj,
          show v ^ j * (phi s t * u) = phi s t * (v ^ j * u) by ring,
          show v ^ j * (phi' s t * u) = phi' s t * (v ^ j * u) by ring]
        field_simp [phi_sub_phi'_ne_zero hd, hy, pow_ne_zero j hv]
      have hs1 : Summable (fun l : ℕ => deformedBinomCoeff s t 1 v ((n : ℂ) / m - j) l *
          (phi s t * (v ^ j * u)) ^ l) := by
        convert hsum j (a + 1) b (by omega) using 3; dsimp only [u]; rw [pow_succ']; ring
      have hs2 : Summable (fun l : ℕ => deformedBinomCoeff s t 1 v ((n : ℂ) / m - j) l *
          (phi' s t * (v ^ j * u)) ^ l) := by
        convert hsum j a (b + 1) (by omega) using 3; dsimp only [u]; rw [pow_succ']; ring
      rw [hscale, stDeriv_deformedBinomSeries_one_left hd hfk hvj _ hs1 hs2]
      have hfib : genFibFactorial s t (j + 1) * fibonomial s t ((n : ℂ) / m) (j + 1) =
          genFibFactorial s t j * (fibonomial s t ((n : ℂ) / m) j *
            genFib s t ((n : ℂ) / m - j)) := by
        rw [genFibFactorial_succ, fibonomial_succ]
        field_simp [(by simpa [Nat.cast_succ] using hfk (j + 1) (by omega) :
          genFib s t ((j : ℂ) + 1) ≠ 0)]
      rw [cpow_chooseTwo_nat_succ,
        show v * (v ^ j * u) = v ^ (j + 1) * u by rw [pow_succ']; ring,
        show (n : ℂ) / m - j - 1 = (n : ℂ) / m - ((j + 1 : ℕ) : ℂ) by push_cast; ring]
      linear_combination (v ^ chooseTwo ↑j * v ^ j *
        deformedBinomSeries s t 1 v 1 (v ^ (j + 1) * u) (↑n / ↑m - ↑(j + 1))) * (-hfib)
  simpa using hgen k 0 0 (by omega)

/-- The generalized Catalan polynomials $C_{\{n\}} = \frac{1}{\{n+1\}_{s,t}}
\fibonomial{2n}{n}_{s,t}$ (Eq. 2, line 77). -/
noncomputable def genCatalan (s t : ℂ) (n : ℕ) : ℂ :=
  fibonomial s t (2 * n) n / genFib s t (n + 1)

lemma genCatalan_def (s t : ℂ) (n : ℕ) :
    genCatalan s t n = fibonomial s t (2 * n) n / genFib s t (n + 1) := by rfl

section GeneratingFunctions

variable {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
  (harg : -Real.pi < (phi s t).arg + (phi' s t).arg ∧
    (phi s t).arg + (phi' s t).arg ≤ Real.pi)
  (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (hlk : ∀ k : ℕ, 1 ≤ k → genLucas s t k ≠ 0)
  (hden : ∀ n : ℕ, deformedBinomPow s t (phi s t) (phi' s t)
    (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) n ≠ 0)

include ht hd harg hfk hlk hden

private lemma fibonomial_half_mul_four_pow (v x : ℂ) (n : ℕ) :
    fibonomial s t ((1 : ℂ) / 2) (n + 1) * v ^ chooseTwo ((n + 1 : ℕ) : ℂ) *
        (4 * x) ^ (n + 1) =
      4 * genFib s t ((1 : ℂ) / 2) *
        (fibonomial s t (2 * ((n + 1 : ℕ) : ℂ)) (n + 1) *
          ((-1 : ℂ) ^ n * centralAuxL s t n /
            (genLucas s t ((n + 1 : ℕ) : ℂ) * genFib s t (2 * ((n + 1 : ℕ) : ℂ) - 1))) *
          v ^ chooseTwo ((n + 1 : ℕ) : ℂ) * x ^ (n + 1)) := by
  rw [fibonomial_half ht hd harg hfk hlk (by omega : 1 ≤ n + 1) (hden n)]
  simp only [Nat.add_sub_cancel]
  rw [show (-1 : ℂ) ^ (n + 1 + 1) = (-1 : ℂ) ^ n by rw [pow_succ, pow_succ]; ring,
    mul_pow, pow_succ' (4 : ℂ) n]
  field_simp [pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0)]

private lemma fibonomial_half_mul_neg_four_pow (v x : ℂ) (n : ℕ) :
    fibonomial s t ((1 : ℂ) / 2) (n + 1) * v ^ chooseTwo ((n + 1 : ℕ) : ℂ) *
        (-(4 * x)) ^ (n + 1) =
      -(4 * genFib s t ((1 : ℂ) / 2) * x) *
        (genCatalan s t n * centralAuxL s t n * v ^ chooseTwo ((n + 1 : ℕ) : ℂ) * x ^ n) := by
  rw [show -(4 * x) = 4 * (-x) by ring,
    fibonomial_half_mul_four_pow ht hd harg hfk hlk hden v (-x) n]
  have h2n1 : (2 : ℂ) * ((n + 1 : ℕ) : ℂ) - 1 = 2 * (n : ℂ) + 1 := by push_cast; ring
  have hneg : (-x) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) * (x ^ n * x) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ x n]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  push_cast at h2n1 ⊢; rw [h2n1, fibonomial_two_mul_succ hfk n, genCatalan_def, hneg]
  field_simp [(by simpa [Nat.cast_succ] using hlk (n + 1) (by omega) :
      genLucas s t ((n : ℂ) + 1) ≠ 0),
    (by have h1 := hfk (2 * n + 1) (by omega); push_cast at h1; exact h1 :
      genFib s t (2 * (n : ℂ) + 1) ≠ 0),
    (by simpa [Nat.cast_succ] using hfk (n + 1) (by omega) : genFib s t ((n : ℂ) + 1) ≠ 0)]
  linear_combination (genFib s t ((1 : ℂ) / 2) * fibonomial s t (2 * ↑n) n * centralAuxL s t n *
    v ^ chooseTwo (↑n + 1) * x ^ n * x) * hsign

/-- Theorem 8 (`eqn_sqrt`, line 705): $v$-deformed series for
$\sqrt[(2)]{(1 \oplus_{1,v} 4x)_{s,t}}$. -/
theorem deformedSqrtSeries_four_eq (v x : ℂ)
    (hsum : Summable (fun k : ℕ =>
      fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (4 * x) ^ k)) :
    deformedRootSeries s t v (4 * x) 1 2 =
      1 + 4 * genFib s t ((1 : ℂ) / 2) *
        ∑' n : ℕ, fibonomial s t (2 * (n + 1)) (n + 1) *
          ((-1 : ℂ) ^ n * centralAuxL s t n /
            (genLucas s t (n + 1) * genFib s t (2 * (n + 1) - 1))) *
          v ^ chooseTwo (n + 1) * x ^ (n + 1) := by
  simp only [deformedRootSeries_def, deformedBinomSeries_def, Nat.cast_one, Nat.cast_ofNat,
    Complex.one_cpow, mul_one]
  rw [hsum.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, fibonomial_zero, chooseTwo_zero, Complex.cpow_zero, pow_zero, mul_one]
  congr 1
  exact tsum_congr (by simpa using fibonomial_half_mul_four_pow ht hd harg hfk hlk hden v x)

/-- Specialization $x = 1/4$ of Theorem 8 (line 718, with the exact $(1/4)^{n+1}$ factor). -/
theorem deformedSqrtSeries_one_eq (v : ℂ)
    (hsum : Summable (fun k : ℕ =>
      fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (1 : ℂ) ^ k)) :
    deformedRootSeries s t v 1 1 2 =
      1 + 4 * genFib s t ((1 : ℂ) / 2) *
        ∑' n : ℕ, fibonomial s t (2 * (n + 1)) (n + 1) *
          ((-1 : ℂ) ^ n * centralAuxL s t n /
            (genLucas s t (n + 1) * genFib s t (2 * (n + 1) - 1))) *
          v ^ chooseTwo (n + 1) * ((1 : ℂ) / 4) ^ (n + 1) := by
  have h4 : (4 : ℂ) * ((1 : ℂ) / 4) = 1 := by norm_num
  have h := deformedSqrtSeries_four_eq ht hd harg hfk hlk hden v ((1 : ℂ) / 4) (by rwa [h4])
  rwa [h4] at h

/-- Theorem 9 (`eqn_ogf_cbc`, line 732): generating function of central binomial coefficients. -/
theorem deformedInvSqrtSubSeries_four_eq (v x : ℂ) :
    deformedSubRecipRootSeries s t v (4 * x) 1 2 =
      ∑' n : ℕ, fibonomial s t (2 * n) n * centralAuxL s t n * v ^ chooseTwo n * x ^ n := by
  simp only [deformedSubRecipRootSeries_def, deformedSubBinomSeries_def, deformedBinomSeries_def,
    Nat.cast_one, Nat.cast_ofNat, Complex.one_cpow, mul_one]
  refine tsum_congr fun n => ?_
  have hnh := fibonomial_neg_half ht hd harg hfk hlk n (hden n); rw [neg_div] at hnh
  have hneg : (-(4 * x)) ^ n = (-1 : ℂ) ^ n * (4 : ℂ) ^ n * x ^ n := by
    rw [show -(4 * x) = (-1 : ℂ) * 4 * x by ring, mul_pow, mul_pow]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hnh, hneg]; field_simp [pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0)]
  linear_combination fibonomial s t (2 * ↑n) n * centralAuxL s t n * v ^ chooseTwo ↑n * x ^ n *
    hsign

/-- Specialization $x = 1/8$ of Theorem 9 (line 745, $\sqrt{2}$ analog). -/
theorem deformedInvSqrtSubSeries_half_eq (v : ℂ) :
    deformedSubRecipRootSeries s t v ((1 : ℂ) / 2) 1 2 =
      ∑' n : ℕ, (1 / (8 : ℂ) ^ n) * fibonomial s t (2 * n) n *
        centralAuxL s t n * v ^ chooseTwo n := by
  have h := deformedInvSqrtSubSeries_four_eq ht hd harg hfk hlk hden v ((1 : ℂ) / 8)
  rw [show (4 : ℂ) * ((1 : ℂ) / 8) = 1 / 2 by norm_num] at h; rw [h]
  exact tsum_congr fun n => by rw [one_div_pow]; ring

/-- Specialization $x = -1/8$ of Theorem 9 (line 749): $v$-deformed analog of $\sqrt{2/3}$. -/
theorem deformedInvSqrtAddSeries_half_eq (v : ℂ) :
    deformedRecipRootSeries s t v ((1 : ℂ) / 2) 1 2 =
      ∑' n : ℕ, ((-1 : ℂ) ^ n / (8 : ℂ) ^ n) * fibonomial s t (2 * n) n *
        centralAuxL s t n * v ^ chooseTwo n := by
  have h := deformedInvSqrtSubSeries_four_eq ht hd harg hfk hlk hden v (-(1 : ℂ) / 8)
  rw [show (4 : ℂ) * (-(1 : ℂ) / 8) = -((1 : ℂ) / 2) by norm_num,
    deformedSubRecipRootSeries_eq, neg_neg] at h; rw [h]
  exact tsum_congr fun n => by rw [show -(1 : ℂ) / 8 = (-1 : ℂ) / 8 by ring, div_pow]; ring

/-- Sum of $x = \pm 1/8$ specializations of Theorem 9 (line 753, exact factor $2$). -/
theorem deformedInvSqrtSeries_half_sum (v : ℂ)
    (hsum : Summable (fun n : ℕ =>
      (1 / (8 : ℂ) ^ n) * fibonomial s t (2 * n) n * centralAuxL s t n * v ^ chooseTwo n))
    (hsum_alt : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n / (8 : ℂ) ^ n) * fibonomial s t (2 * n) n *
        centralAuxL s t n * v ^ chooseTwo n)) :
    deformedRecipRootSeries s t v ((1 : ℂ) / 2) 1 2 +
        deformedSubRecipRootSeries s t v ((1 : ℂ) / 2) 1 2 =
      2 * ∑' n : ℕ, (1 / (64 : ℂ) ^ n) * fibonomial s t (4 * n) (2 * n) *
        centralAuxL s t (2 * n) * v ^ chooseTwo (2 * n) := by
  rw [deformedInvSqrtAddSeries_half_eq ht hd harg hfk hlk hden v,
    deformedInvSqrtSubSeries_half_eq ht hd harg hfk hlk hden v,
    ← hsum_alt.tsum_add hsum, ← tsum_mul_left, tsum_even_of_odd_zero (hsum_alt.add hsum)]
  · refine tsum_congr fun n => ?_
    rw [show (-1 : ℂ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num,
      show (8 : ℂ) ^ (2 * n) = (64 : ℂ) ^ n by rw [pow_mul]; norm_num,
      show (2 : ℂ) * ((2 * n : ℕ) : ℂ) = 4 * (n : ℂ) by push_cast; ring]
    push_cast; ring
  · intro n; rw [show (-1 : ℂ) ^ (2 * n + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring

/-! ### Section 5.2: Generating Functions of Generalized Catalan Numbers -/

/-- Theorem 10 (`eqn_dgf_cat`, line 763): generating function of generalized Catalan numbers. -/
theorem genCatalan_gf (v : ℂ) {x : ℂ} (hx : x ≠ 0)
    (hsum : Summable (fun k : ℕ =>
      fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (-(4 * x)) ^ k)) :
    (1 - deformedSubRootSeries s t v (4 * x) 1 2) / (2 * x) =
      2 * genFib s t ((1 : ℂ) / 2) *
        ∑' n : ℕ, genCatalan s t n * centralAuxL s t n * v ^ chooseTwo (n + 1) * x ^ n := by
  simp only [deformedSubRootSeries_def, deformedSubBinomSeries_def, deformedBinomSeries_def,
    Nat.cast_one, Nat.cast_ofNat, Complex.one_cpow, mul_one]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, fibonomial_zero, chooseTwo_zero, Complex.cpow_zero, pow_zero, mul_one,
    sub_add_cancel_left]
  simp_rw [fibonomial_half_mul_neg_four_pow ht hd harg hfk hlk hden v x]
  rw [tsum_mul_left]; push_cast; field_simp [hx]; norm_num

/-- Specialization $x = 1/4$ of Theorem 10 (line 777). -/
theorem genCatalan_gf_quarter (hhalf : genFib s t ((1 : ℂ) / 2) ≠ 0) (v : ℂ)
    (hsum : Summable (fun k : ℕ =>
      fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (-1 : ℂ) ^ k)) :
    (∑' n : ℕ, genCatalan s t n * centralAuxL s t n *
        v ^ chooseTwo (n + 1) * ((1 : ℂ) / 4) ^ n) =
      (1 - deformedSubRootSeries s t v 1 1 2) / genFib s t ((1 : ℂ) / 2) := by
  have h4 : (4 : ℂ) * ((1 : ℂ) / 4) = 1 := by norm_num
  have h := genCatalan_gf ht hd harg hfk hlk hden v (x := (1 : ℂ) / 4) (by norm_num)
    (by convert hsum using 2; ring)
  rw [h4, show (1 - deformedSubRootSeries s t v 1 1 2) / (2 * ((1 : ℂ) / 4)) =
    2 * (1 - deformedSubRootSeries s t v 1 1 2) by ring] at h
  field_simp [hhalf] at h ⊢; linear_combination -h

/-- Theorem 11 (line 784, repaired): generating function of $\{n\}_{s,t} C_{\{n\}}$. -/
theorem genFib_mul_genCatalan_gf (v : ℂ) {x : ℂ} (hx : x ≠ 0)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (-(4 * (phi s t * x))) ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (-(4 * (phi' s t * x))) ^ k)) :
    x * stDeriv s t (fun z => (1 - deformedSubRootSeries s t v (4 * z) 1 2) / (2 * z)) x =
      (4 * genFib s t ((1 : ℂ) / 2) * phi s t * x *
          deformedSubRecipRootSeries s t v (4 * v * x) 1 2 -
        (1 - deformedSubRootSeries s t v (4 * phi s t * x) 1 2)) /
        (2 * phi s t * phi' s t * x) ∧
    x * stDeriv s t (fun z => (1 - deformedSubRootSeries s t v (4 * z) 1 2) / (2 * z)) x =
      2 * genFib s t ((1 : ℂ) / 2) *
        ∑' n : ℕ, genCatalan s t n * genFib s t n * centralAuxL s t n *
          v ^ chooseTwo (n + 1) * x ^ n := by
  have hφ := phi_ne_zero s ht; have hφ' := phi'_ne_zero s ht
  have hdiff := phi_sub_phi'_ne_zero hd
  have hφx : phi s t * x ≠ 0 := mul_ne_zero hφ hx
  have hφ'x : phi' s t * x ≠ 0 := mul_ne_zero hφ' hx
  constructor
  · have hm4x : -(4 * x) ≠ 0 := by simp [hx]
    have hc : ∀ {z : ℂ}, Summable (fun k : ℕ =>
        fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (-(4 * (z * x))) ^ k) → Summable
        (fun k : ℕ => deformedBinomCoeff s t 1 v ((1 : ℂ) / 2) k * (z * -(4 * x)) ^ k) :=
      fun hz => hz.congr fun k => by
        simp only [deformedBinomCoeff_def, Complex.one_cpow, mul_one]; ring
    have hder := stDeriv_deformedBinomSeries_one_left hd hfk hm4x ((1 : ℂ) / 2)
      (hc hsum1) (hc hsum2)
    rw [stDeriv_of_disc_ne_zero hd _ hm4x, show phi s t * -(4 * x) = -(4 * phi s t * x) by ring,
      show phi' s t * -(4 * x) = -(4 * phi' s t * x) by ring,
      show (1 : ℂ) / 2 - 1 = -((1 : ℂ) / 2) by ring, show v * -(4 * x) = -(4 * v * x) by ring]
      at hder
    have h1 : deformedBinomSeries s t 1 v 1 (-(4 * phi' s t * x)) ((1 : ℂ) / 2) =
        deformedBinomSeries s t 1 v 1 (-(4 * phi s t * x)) ((1 : ℂ) / 2) +
          4 * x * (phi s t - phi' s t) * genFib s t ((1 : ℂ) / 2) *
            deformedBinomSeries s t 1 v 1 (-(4 * v * x)) (-((1 : ℂ) / 2)) := by
      rw [div_eq_iff (mul_ne_zero hdiff hm4x)] at hder; linear_combination -hder
    rw [stDeriv_of_disc_ne_zero hd _ hx]
    simp only [deformedSubRootSeries_def, deformedSubBinomSeries_def,
      deformedSubRecipRootSeries_def, show -(4 * (phi s t * x)) = -(4 * phi s t * x) by ring,
      show -(4 * (phi' s t * x)) = -(4 * phi' s t * x) by ring]
    field_simp [hdiff, hφ, hφ', hx]
    rw [show -(x * 4 * phi' s t) = -(4 * phi' s t * x) by ring,
      show -(x * 4 * phi s t) = -(4 * phi s t * x) by ring,
      show -(x * 4 * v) = -(4 * v * x) by ring]
    norm_num at h1 ⊢; rw [h1]; ring
  · rw [stDeriv_of_disc_ne_zero hd _ hx, genCatalan_gf ht hd harg hfk hlk hden v hφx hsum1,
      genCatalan_gf ht hd harg hfk hlk hden v hφ'x hsum2]
    by_cases hhalf : genFib s t ((1 : ℂ) / 2) = 0
    · rw [hhalf]; simp
    · have hcat : ∀ {z : ℂ}, z ≠ 0 → Summable (fun k : ℕ =>
          fibonomial s t ((1 : ℂ) / 2) k * v ^ chooseTwo k * (-(4 * z)) ^ k) → Summable
          (fun n : ℕ => genCatalan s t n * centralAuxL s t n * v ^ chooseTwo (n + 1) * z ^ n) :=
        fun {z} hz0 hz => by
          have h1 := ((summable_nat_add_iff 1).mpr hz).div_const
            (-4 * genFib s t ((1 : ℂ) / 2) * z)
          push_cast at h1; refine h1.congr fun n => ?_
          have hm := fibonomial_half_mul_neg_four_pow ht hd harg hfk hlk hden v z n
          push_cast at hm; rw [hm]; field_simp [hhalf, hz0]
      have hs1 := (hcat hφx hsum1).mul_left (2 * genFib s t ((1 : ℂ) / 2))
      have hs2 := (hcat hφ'x hsum2).mul_left (2 * genFib s t ((1 : ℂ) / 2))
      rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2, ← tsum_div_const,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [mul_pow, mul_pow, genFib_def s t (n : ℂ), Complex.cpow_natCast, Complex.cpow_natCast]
      field_simp [hdiff, hx]

/-- Theorem 12 (line 796): generating function of
$C_{\{n\}} \{2n+1\}_{s,t} \langle n+1 \rangle_{s,t}$. -/
theorem genCatalan_odd_lucas_gf (v : ℂ) {x : ℂ} (hx : x ≠ 0)
    (hsum : Summable (fun n : ℕ =>
      fibonomial s t (2 * n) n * centralAuxL s t n * v ^ chooseTwo n * x ^ n)) :
    (deformedSubRecipRootSeries s t v (4 * x) 1 2 - 1) / (2 * x) =
      (1 / 2) * ∑' n : ℕ, genCatalan s t n * genFib s t (2 * n + 1) *
        genLucas s t (n + 1) * centralAuxL s t (n + 1) * v ^ chooseTwo (n + 1) * x ^ n := by
  rw [deformedInvSqrtSubSeries_four_eq ht hd harg hfk hlk hden v x, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, fibonomial_zero, centralAuxL_zero, chooseTwo_zero,
    Complex.cpow_zero, pow_zero, mul_one, add_sub_cancel_left]
  rw [← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [show (2 : ℂ) * ((n + 1 : ℕ) : ℂ) = 2 * ((n : ℂ) + 1) by push_cast; ring,
    show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl, fibonomial_two_mul_succ hfk n,
    genCatalan_def, pow_succ x n]
  field_simp [hx]

end GeneratingFunctions

/-! ### $(1, q)$-Analog and Infinite-Product Identities -/

/-- Repaired $(1,q)$-analog of Theorem 8 (line 722) for $0 < q < 1$: removes the spurious factor
$4$ and corrects $(-\sqrt{q}; q)_n$ to $(-\sqrt{q}; q)_{n-1}$. -/
theorem deformedSqrtSeries_one_q_analog {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    deformedRootSeries (1 + q) (-q) q 1 1 2 =
      1 + QCalculus.qNumber q ((1 : ℂ) / 2) *
        ∑' n : ℕ, (-1 : ℂ) ^ n *
          (TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (n + 1) *
            TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) (n + 1) /
            (TauCeti.qPochhammer (q : ℂ) q (n + 1) ^ 2 *
              TauCeti.qPochhammer (-q : ℂ) q (n + 1) *
              TauCeti.qPochhammer (-(Real.sqrt q : ℂ)) q n)) *
          ((q : ℂ) ^ ((n : ℂ) / 2) * (1 - q) / (1 - (q : ℂ) ^ (2 * n + 1))) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq1
  have hq0_c : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq1_c : (q : ℂ) ≠ 1 := fun h => hq1.ne (Complex.ofReal_injective (by simpa using h))
  have h1q_c : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr hq1_c.symm
  have ht : (-(q : ℂ)) ≠ 0 := neg_ne_zero.mpr hq0_c
  have hd : (1 + (q : ℂ)) ^ 2 + 4 * -(q : ℂ) ≠ 0 := by
    rw [show (1 + (q : ℂ)) ^ 2 + 4 * -(q : ℂ) = (1 - (q : ℂ)) ^ 2 by ring]
    exact pow_ne_zero 2 h1q_c
  have hφ : phi (1 + q) (-q) = 1 := phi_one_add_q hq_norm
  have hφ' : phi' (1 + q) (-q) = q := phi'_one_add_q hq_norm
  have harg : -Real.pi < (phi (1 + q) (-q)).arg + (phi' (1 + q) (-q)).arg ∧
      (phi (1 + q) (-q)).arg + (phi' (1 + q) (-q)).arg ≤ Real.pi := by
    rw [hφ, hφ', Complex.arg_one, Complex.arg_ofReal_of_nonneg hq0.le, add_zero]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib (1 + q) (-q) k ≠ 0 := fun k hk => by
    rw [genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast]
    refine div_ne_zero (fun h0 => ?_) h1q_c
    have h1 : q ^ k = 1 := Complex.ofReal_injective (by push_cast; exact (sub_eq_zero.mp h0).symm)
    linarith [pow_lt_one₀ hq0.le hq1 (show k ≠ 0 by omega)]
  have hlk : ∀ k : ℕ, 1 ≤ k → genLucas (1 + q) (-q) k ≠ 0 := fun k _ => by
    rw [genLucas_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ k).ne'
  have hsqrt_q : (Real.sqrt q : ℂ) = (q : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq0.le]; norm_num
  have hpoch_neg : ∀ (a : ℝ), -1 < a → ∀ n : ℕ, TauCeti.qPochhammer (-(a : ℂ)) q n ≠ 0 :=
    fun a ha n => by
      have h : Complex.ofRealHom (TauCeti.qPochhammer (-a) q n) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (TauCeti.qPochhammer_pos (by linarith) hq0.le hq1.le n).ne'
      rw [TauCeti.map_qPochhammer] at h; simpa using h
  have hden : ∀ n : ℕ, deformedBinomPow (1 + q) (-q) (phi (1 + q) (-q)) (phi' (1 + q) (-q))
      (phi (1 + q) (-q) ^ ((1 : ℂ) / 2)) (phi' (1 + q) (-q) ^ ((1 : ℂ) / 2)) n ≠ 0 := fun n => by
    rw [deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk, pqAddPow_def, hφ, hφ', Complex.one_cpow,
      show (∏ k ∈ Finset.range n, ((1 : ℂ) ^ k * 1 + (q : ℂ) ^ k * (q : ℂ) ^ ((1 : ℂ) / 2))) =
        TauCeti.qPochhammer (-(Real.sqrt q : ℂ)) q n by
        rw [TauCeti.qPochhammer_def]
        exact Finset.prod_congr rfl fun k _ => by rw [one_pow, mul_one, ← hsqrt_q]; ring]
    exact hpoch_neg (Real.sqrt q) (by linarith [Real.sqrt_nonneg q]) n
  have hx_lt : ‖(1 : ℂ)‖ < ‖phi (1 + q) (-q)‖ * ‖(1 : ℂ) ^ ((1 : ℂ) / 2 - 1)‖ /
      ‖phi' (1 + q) (-q) ^ ((1 : ℂ) / 2)‖ := by
    rw [hφ, hφ', Complex.one_cpow, norm_one, mul_one, ← hsqrt_q, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg q)]
    exact (one_lt_div (Real.sqrt_pos.mpr hq0)).mpr ((Real.sqrt_lt' (by norm_num)).mpr (by simpa))
  have hsum : Summable (fun k : ℕ =>
      fibonomial (1 + q) (-q) ((1 : ℂ) / 2) k * (q : ℂ) ^ chooseTwo k * (1 : ℂ) ^ k) :=
    (deformedBinom_summable_of_mul_eq_lt_one (v := (q : ℂ)) ht hd one_ne_zero hfk
      (by simpa [hφ, hφ'] using hq_norm) (by simp) ((1 : ℂ) / 2) (1 : ℂ) hx_lt).congr
      fun k => by simp [deformedBinomCoeff_def, Complex.one_cpow]
  rw [deformedSqrtSeries_one_eq ht hd harg hfk hlk hden q hsum,
    show genFib (1 + q) (-q) ((1 : ℂ) / 2) = QCalculus.qNumber q ((1 : ℂ) / 2) by
      rw [genFib_def, QCalculus.qNumber_def, hφ, hφ', Complex.one_cpow],
    mul_assoc (4 : ℂ), mul_left_comm (4 : ℂ)]
  congr 2; rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
  have hfib_q : fibonomial (1 + q) (-q) (2 * ((n : ℂ) + 1)) (n + 1) =
      TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) (n + 1) *
        TauCeti.qPochhammer (q : ℂ) ((q : ℂ) ^ 2) (n + 1) /
        TauCeti.qPochhammer (q : ℂ) q (n + 1) ^ 2 := by
    rw [show (2 : ℂ) * ((n : ℂ) + 1) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring,
      fibonomial_one_add_q_eq_qBinom hq1_c
        (QCalculus.qFactorial_ne_zero_of_norm_lt_one hq_norm (n + 1)),
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq_norm (by omega),
      show 2 * (n + 1) - (n + 1) = n + 1 by omega, QCalculus.qPochhammer_two_mul,
      ← sq (q : ℂ), ← sq (TauCeti.qPochhammer (q : ℂ) q (n + 1)), mul_comm]
  have hq_exp : (q : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) * (q : ℂ) ^ chooseTwo ((n : ℂ) + 1) =
      (q : ℂ) ^ ((n : ℂ) / 2) := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, chooseTwo_natCast,
      ← Complex.cpow_add _ _ hq0_c]
    congr 1; linear_combination (two_mul_chooseTwo_succ n) / 2
  have hne5 : (1 : ℂ) - (q : ℂ) ^ (2 * n + 1) ≠ 0 := fun h0 => hfk (2 * n + 1) (by omega) (by
    rw [genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast, h0, zero_div])
  rw [hfib_q, centralAuxL_q_analog hq0 hq1 n,
    show genLucas (1 + q) (-q) ((n : ℂ) + 1) = 1 + (q : ℂ) ^ (n + 1) by
      rw [genLucas_def, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        hφ, hφ', Complex.one_cpow, Complex.cpow_natCast],
    show genFib (1 + q) (-q) (2 * ((n : ℂ) + 1) - 1) = (1 - (q : ℂ) ^ (2 * n + 1)) / (1 - q) by
      rw [show 2 * ((n : ℂ) + 1) - 1 = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
        genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast],
    TauCeti.qPochhammer_succ (-q : ℂ) q n,
    show 1 - (-q : ℂ) * (q : ℂ) ^ n = 1 + (q : ℂ) ^ (n + 1) by rw [pow_succ']; ring,
    ← hsqrt_q, one_div_pow]
  field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm (n + 1),
    hpoch_neg q (by linarith) n,
    (by exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ (n + 1)).ne' :
      (1 : ℂ) + (q : ℂ) ^ (n + 1) ≠ 0),
    hpoch_neg (Real.sqrt q) (by linarith [Real.sqrt_nonneg q]) n, hne5, h1q_c,
    pow_ne_zero (n + 1) (by norm_num : (4 : ℂ) ≠ 0)]
  rw [← hq_exp, pow_succ' (4 : ℂ) n]; ring

/-- Infinite-product representation of $\sqrt[(2)]{(1 \oplus_{1,q} 1)_{1+q,-q}}$ for
$\lVert q \rVert < 1$ (line 726 at $(s, t) = (1 + q, -q)$, where $|\varphi_{s,t}| = 1$). -/
theorem deformedSqrtSeries_one_q_eq_div_infProd {q : ℂ} (hq : ‖q‖ < 1) :
    deformedRootSeries (1 + q) (-q) q 1 1 2 =
      deformedInfProd (1 + q) (-q) 1 1 /
        deformedInfProd (1 + q) (-q) 1 (q ^ ((1 : ℂ) / 2)) := by
  have hz : ‖q ^ ((1 : ℂ) / 2) * 1‖ < 1 := by
    rw [mul_one]
    by_cases hq0 : q = 0
    · subst hq0; norm_num
    · rw [Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp]
      have hre : (Complex.log q * ((1 : ℂ) / 2)).re = Real.log ‖q‖ / 2 := by
        rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]; ring
      rw [hre, Real.exp_lt_one_iff]; linarith [Real.log_neg (norm_pos_iff.mpr hq0) hq]
  have h := deformedBinomSeries_q_analog_eq_div_infProd hq ((1 : ℂ) / 2) hz
  rw [mul_one] at h; simpa [deformedRootSeries_def] using h

/-! ### Joint Non-Vacuity Witness at $(s, t, v, x) = (3, -2, 1/16, 1/8)$ -/

/-- Joint non-vacuity witness at $(s, t, v, x) = (3, -2, 1/16, 1/8)$ discharging all standing
hypotheses and every `Summable` hypothesis across Theorems 7–12 simultaneously. -/
theorem catalan_gf_joint_witness :
    ((-2 : ℂ) ≠ 0) ∧ ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0) ∧
    (-Real.pi < (phi 3 (-2)).arg + (phi' 3 (-2)).arg ∧
      (phi 3 (-2)).arg + (phi' 3 (-2)).arg ≤ Real.pi) ∧
    (∀ k : ℕ, 1 ≤ k → genFib 3 (-2) k ≠ 0) ∧ (∀ k : ℕ, 1 ≤ k → genLucas 3 (-2) k ≠ 0) ∧
    (∀ n : ℕ, deformedBinomPow 3 (-2) (phi 3 (-2)) (phi' 3 (-2))
      (phi 3 (-2) ^ ((1 : ℂ) / 2)) (phi' 3 (-2) ^ ((1 : ℂ) / 2)) n ≠ 0) ∧
    (genFib 3 (-2) ((1 : ℂ) / 2) ≠ 0) ∧
    Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k * (4 * (1 / 8 : ℂ)) ^ k) ∧
    Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ k) ∧
    Summable (fun n : ℕ => (1 / (8 : ℂ) ^ n) * fibonomial 3 (-2) (2 * n) n *
      centralAuxL 3 (-2) n * (1 / 16 : ℂ) ^ chooseTwo n) ∧
    Summable (fun n : ℕ => ((-1 : ℂ) ^ n / (8 : ℂ) ^ n) * fibonomial 3 (-2) (2 * n) n *
      centralAuxL 3 (-2) n * (1 / 16 : ℂ) ^ chooseTwo n) ∧
    Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k * (-(4 * (1 / 8 : ℂ))) ^ k) ∧
    Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k * (-1 : ℂ) ^ k) ∧
    Summable (fun k : ℕ => fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k *
      (-(4 * (phi 3 (-2) * (1 / 8 : ℂ)))) ^ k) ∧
    Summable (fun k : ℕ => fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k *
      (-(4 * (phi' 3 (-2) * (1 / 8 : ℂ)))) ^ k) ∧
    Summable (fun n : ℕ => fibonomial 3 (-2) (2 * n) n * centralAuxL 3 (-2) n *
      (1 / 16 : ℂ) ^ chooseTwo n * (1 / 8 : ℂ) ^ n) ∧
    (∀ (n m k j a b : ℕ), j + a + b ≤ k →
      Summable (fun r : ℕ => deformedBinomCoeff 3 (-2) 1 (1 / 16) ((n : ℂ) / m - j) r *
        (phi 3 (-2) ^ a * phi' 3 (-2) ^ b * (1 / 16 : ℂ) ^ j * (1 / 8 : ℂ)) ^ r)) := by
  obtain ⟨ht, hd, harg, hfk, hlk, hden, _⟩ := fibonomial_half_and_neg_half_witness
  have hdisc : ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  have hφ : phi 3 (-2) = 2 := by simp only [phi_def, hdisc]; norm_num
  have hφ' : phi' 3 (-2) = 1 := by simp only [phi'_def, hdisc]; norm_num
  have hhalf : genFib 3 (-2) ((1 : ℂ) / 2) ≠ 0 := by
    rw [genFib_def, hφ, hφ', Complex.one_cpow]
    have h2 : (2 : ℂ) ^ ((1 : ℂ) / 2) ≠ 1 := fun h => by
      have hsq := congrArg (· ^ 2) h
      rw [← Complex.cpow_mul_nat, show ((1 : ℂ) / 2) * (2 : ℕ) = 1 by norm_num,
        Complex.cpow_one, one_pow] at hsq; norm_num at hsq
    simpa [show (2 : ℂ) - 1 = 1 by norm_num, sub_eq_zero] using h2
  have hq_ne : ‖phi' 3 (-2) / phi 3 (-2)‖ ≠ 1 := by rw [hφ, hφ']; norm_num
  have hsum_all := deformedBinom_summable_of_mul_lt ht hd one_ne_zero hfk hq_ne
    (show ‖(1 : ℂ) * (1 / 16 : ℂ)‖ < ‖(-2 : ℂ)‖ by norm_num)
  have hsum_half : ∀ z : ℂ, Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 16 : ℂ) ^ chooseTwo k * z ^ k) := fun z =>
    (hsum_all ((1 : ℂ) / 2) z).congr fun k => by simp [deformedBinomCoeff_def, Complex.one_cpow]
  have hsum_neg_half : ∀ z : ℂ, Summable (fun n : ℕ => fibonomial 3 (-2) (2 * n) n *
      centralAuxL 3 (-2) n * (1 / 16 : ℂ) ^ chooseTwo n * (-(z / 4)) ^ n) := fun z =>
    (hsum_all (-(1 : ℂ) / 2) z).congr fun n => by
      have hnh := fibonomial_neg_half ht hd harg hfk hlk n (hden n)
      rw [deformedBinomCoeff_def, Complex.one_cpow, mul_one, hnh,
        show -(z / 4) = (-1 : ℂ) * z / 4 by ring, div_pow, mul_pow]
      field_simp [pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0)]
  have hs_pos : Summable (fun n : ℕ => fibonomial 3 (-2) (2 * n) n * centralAuxL 3 (-2) n *
      (1 / 16 : ℂ) ^ chooseTwo n * (1 / 8 : ℂ) ^ n) :=
    (hsum_neg_half (-(1 / 2 : ℂ))).congr fun n => by
      rw [show -(-(1 / 2 : ℂ) / 4) = 1 / 8 by norm_num]
  refine ⟨ht, hd, harg, hfk, hlk, hden, hhalf, hsum_half _, hsum_half _,
    hs_pos.congr (fun n => by rw [one_div_pow]; ring),
    (hsum_neg_half (1 / 2 : ℂ)).congr (fun n => by
      rw [show -((1 / 2 : ℂ) / 4) = (-1 : ℂ) / 8 by norm_num, div_pow]; ring),
    hsum_half _, hsum_half _, hsum_half _, hsum_half _, hs_pos, fun _ _ _ _ _ _ _ => hsum_all _ _⟩

end

end Papers.arxiv_2306_07431
