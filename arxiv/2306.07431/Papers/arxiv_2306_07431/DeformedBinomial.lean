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

public import Papers.arxiv_2306_07431.Fibonomials
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Deformed Newton $(s,t)$-Binomial Series and $(p,q)$-Powers

This module formalizes Sections 3.1 and 3.2 (Theorem 1) of Ronald Orozco López, *Deformed
Newton's $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial
Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v1`), under standard Lean axioms.

## Main declarations

- `chooseTwo`: complex binomial exponent $\binom{\alpha}{2} = \alpha(\alpha - 1)/2$ and its API.
- `deformedBinomSeries`, `deformedSubBinomSeries`, `deformedBinomPow`: the $(u,v)$-deformed
  $(s,t)$-binomial series (`eqn_nbs`), difference series, finite $(u,v)$-deformed powers
  (Definition 5), their coincidence at integer exponents (`deformedBinomSeries_natCast`), and
  explicit small-degree expansions (`deformedBinomPow_zero` through `deformedBinomPow_four`,
  Example 4).
- `pqSubPow`, `pqAddPow`, `pqSubPow_eq_qPochhammer`, `deformedAddBinomPow_phi_eq_pqAddPow`,
  `deformedSubBinomPow_phi_eq_pqSubPow`: post-quantum $(p,q)$-powers (`eqn_pq_binomial1`,
  `eqn_pq_binomial2`), their relation to `TauCeti.qPochhammer`, and the $(p,q)$-Gauss binomial
  specialization (`eqn_gauss_bin`).
- `deformedBinomPow_succ₁`, `deformedBinomPow_succ₂`, `deformedBinomPow_homog`,
  `deformedBinomSeries_succ₁`, `deformedBinomSeries_succ₂`, `deformedBinomSeries_homog`,
  `deformedBinomSeries_scale`, `deformedBinomSeries_scale_of_compat`, `deformedBinomPow_scale`,
  `deformedBinomPow_symm`, `deformedBinomSeries_zero_right`, `deformedBinomPow_zero_left`:
  the algebraic properties of Theorem 1 (`theo_propi_uvFbinom`).
-/

namespace Papers.arxiv_2306_07431

public section

/-! ### Section 3.1: Binomial Exponent and Deformed Series Definitions -/

/-- Complex binomial exponent $\binom{\alpha}{2} = \frac{\alpha(\alpha - 1)}{2}$. -/
noncomputable def chooseTwo (α : ℂ) : ℂ :=
  α * (α - 1) / 2

lemma chooseTwo_def (α : ℂ) : chooseTwo α = α * (α - 1) / 2 := by rfl

@[simp]
lemma chooseTwo_zero : chooseTwo 0 = 0 := by simp [chooseTwo_def]

@[simp]
lemma chooseTwo_one : chooseTwo 1 = 0 := by simp [chooseTwo_def]

lemma chooseTwo_add_self (α : ℂ) : chooseTwo α + α = chooseTwo (α + 1) := by
  simp only [chooseTwo_def]
  ring

lemma chooseTwo_natCast (n : ℕ) : chooseTwo n = (n.choose 2 : ℕ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← chooseTwo_add_self, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

lemma chooseTwo_nat_sub {a b : ℕ} (h : b ≤ a) :
    chooseTwo ((a : ℂ) - b) = (((a - b).choose 2 : ℕ) : ℂ) := by
  rw [← Nat.cast_sub h, chooseTwo_natCast]

/-- The $(u,v)$-deformed Newton $(s,t)$-binomial series
$(x \oplus_{u,v} y)_{s,t}^{(\alpha)} = \sum_{n=0}^\infty \fibonomial{\alpha}{n}_{s,t}
u^{\binom{\alpha - n}{2}} v^{\binom{n}{2}} x^{\alpha - n} y^n$ (`eqn_nbs`). -/
noncomputable def deformedBinomSeries (s t u v x y α : ℂ) : ℂ :=
  ∑' n : ℕ,
    fibonomial s t α n * u ^ chooseTwo (α - n) * v ^ chooseTwo n * x ^ (α - n) * y ^ n

/-- The $(u,v)$-deformed $(s,t)$-analogue of $(x - y)^\alpha$:
$(x \ominus_{u,v} y)_{s,t}^{(\alpha)} = (x \oplus_{u,v} (-y))_{s,t}^{(\alpha)}$. -/
noncomputable def deformedSubBinomSeries (s t u v x y α : ℂ) : ℂ :=
  deformedBinomSeries s t u v x (-y) α

/-- The finite $(u,v)$-deformed $(s,t)$-power
$(x \oplus_{u,v} y)_{s,t}^{(n)} = \sum_{k=0}^n \fibonomial{n}{k}_{s,t}
u^{\binom{n-k}{2}} v^{\binom{k}{2}} x^{n-k} y^k$ for $n \in \mathbb{N}$ (Definition 5). -/
noncomputable def deformedBinomPow (s t u v x y : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    fibonomial s t n k * u ^ chooseTwo (n - k) * v ^ chooseTwo k * x ^ (n - k) * y ^ k

lemma deformedBinomSeries_def (s t u v x y α : ℂ) :
    deformedBinomSeries s t u v x y α =
      ∑' n : ℕ,
        fibonomial s t α n * u ^ chooseTwo (α - n) * v ^ chooseTwo n * x ^ (α - n) * y ^ n := by
  rfl

lemma deformedSubBinomSeries_def (s t u v x y α : ℂ) :
    deformedSubBinomSeries s t u v x y α = deformedBinomSeries s t u v x (-y) α := by rfl

lemma deformedBinomPow_def (s t u v x y : ℂ) (n : ℕ) :
    deformedBinomPow s t u v x y n =
      ∑ k ∈ Finset.range (n + 1),
        fibonomial s t n k * u ^ chooseTwo (n - k) * v ^ chooseTwo k * x ^ (n - k) * y ^ k := by
  rfl

/-- Coincidence of the infinite series $(x \oplus_{u,v} y)_{s,t}^{(n)}$ with the finite sum
`deformedBinomPow` for all $n \in \mathbb{N}$. -/
theorem deformedBinomSeries_natCast (s t u v x y : ℂ) (n : ℕ) :
    deformedBinomSeries s t u v x y n = deformedBinomPow s t u v x y n := by
  rw [deformedBinomSeries_def, deformedBinomPow_def, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : ((n - k : ℕ) : ℂ) = (n : ℂ) - k := Nat.cast_sub hkn
    rw [← hsub, Complex.cpow_natCast]
  · intro k hk
    have hnk : n < k :=
      Nat.lt_of_not_ge (fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    simp [fibonomial_nat_of_lt s t hnk]

/-! ### Example 4: Explicit Deformed $(s,t)$-Powers for $0 \le n \le 4$ -/

private lemma fibonomial_self_of_ne {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (n : ℕ)
    (hne : ∀ k : ℕ, 2 ≤ k → k ≤ n → genFib s t k ≠ 0) :
    fibonomial s t n n = 1 := by
  apply fibonomial_self
  induction n with
  | zero => simp
  | succ m ih =>
    rw [genFibFactorial_succ]
    refine mul_ne_zero (ih fun k hk2 hkm => hne k hk2 (Nat.le_succ_of_le hkm)) ?_
    rcases m with _ | m
    · simp [genFib_one hd]
    · exact_mod_cast hne (m + 2) (by omega) le_rfl

/-- Example 4 ($n = 0$): $(x \oplus_{u,v} y)_{s,t}^{(0)} = 1$. -/
theorem deformedBinomPow_zero (s t u v x y : ℂ) :
    deformedBinomPow s t u v x y 0 = 1 := by
  simp [deformedBinomPow_def]

/-- Example 4 ($n = 1$): $(x \oplus_{u,v} y)_{s,t}^{(1)} = x + y$. -/
theorem deformedBinomPow_one {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (u v x y : ℂ) :
    deformedBinomPow s t u v x y 1 = x + y := by
  simp [deformedBinomPow_def, Finset.sum_range_succ, fibonomial_one hd, genFib_one hd]

/-- Example 4 ($n = 2$):
$(x \oplus_{u,v} y)_{s,t}^{(2)} = u x^2 + \{2\}_{s,t} x y + v y^2$. -/
theorem deformedBinomPow_two {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hf2 : genFib s t 2 ≠ 0) (u v x y : ℂ) :
    deformedBinomPow s t u v x y 2 = u * x ^ 2 + genFib s t 2 * x * y + v * y ^ 2 := by
  have h21 : fibonomial s t 2 1 = genFib s t 2 := fibonomial_one hd 2
  have h22 : fibonomial s t 2 2 = 1 :=
    fibonomial_self_of_ne hd 2 fun k hk2 hkn => by
      have hk : k = 2 := by omega
      subst hk
      exact hf2
  simp only [deformedBinomPow_def, Finset.sum_range_succ, Finset.sum_range_zero, fibonomial_zero]
  norm_num
  rw [h21, h22]
  norm_num [chooseTwo_def]

/-- Example 4 ($n = 3$):
$(x \oplus_{u,v} y)_{s,t}^{(3)} = u^3 x^3 + \{3\}_{s,t} u x^2 y + \{3\}_{s,t} v x y^2 +
v^3 y^3$. -/
theorem deformedBinomPow_three {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hf2 : genFib s t 2 ≠ 0) (hf3 : genFib s t 3 ≠ 0) (u v x y : ℂ) :
    deformedBinomPow s t u v x y 3 =
      u ^ 3 * x ^ 3 + genFib s t 3 * u * x ^ 2 * y +
        genFib s t 3 * v * x * y ^ 2 + v ^ 3 * y ^ 3 := by
  have h31 : fibonomial s t 3 1 = genFib s t 3 := fibonomial_one hd 3
  have h32 : fibonomial s t 3 2 = genFib s t 3 := by
    rw [fibonomial_succ, h31]
    norm_num
    field_simp [hf2]
  have h33 : fibonomial s t 3 3 = 1 :=
    fibonomial_self_of_ne hd 3 fun k hk2 hkn => by
      have hk : k = 2 ∨ k = 3 := by omega
      rcases hk with rfl | rfl <;> assumption
  simp only [deformedBinomPow_def, Finset.sum_range_succ, Finset.sum_range_zero, fibonomial_zero]
  norm_num
  rw [h31, h32, h33]
  norm_num [chooseTwo_def]

/-- Example 4 ($n = 4$):
$(x \oplus_{u,v} y)_{s,t}^{(4)} = u^6 x^4 + \{4\}_{s,t} u^3 x^3 y +
\{3\}_{s,t} \langle 2 \rangle_{s,t} u v x^2 y^2 + \{4\}_{s,t} v^3 x y^3 + v^6 y^4$. -/
theorem deformedBinomPow_four {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0)
    (hf2 : genFib s t 2 ≠ 0) (hf3 : genFib s t 3 ≠ 0) (hf4 : genFib s t 4 ≠ 0)
    (u v x y : ℂ) :
    deformedBinomPow s t u v x y 4 =
      u ^ 6 * x ^ 4 + genFib s t 4 * u ^ 3 * x ^ 3 * y +
        genFib s t 3 * genLucas s t 2 * u * v * x ^ 2 * y ^ 2 +
        genFib s t 4 * v ^ 3 * x * y ^ 3 + v ^ 6 * y ^ 4 := by
  have h4eq : genFib s t 4 = genLucas s t 2 * genFib s t 2 := by
    have hnat4 : genFib s t 4 = genFibSeq s t 4 := by simpa using genFib_natCast hd 4
    have hnat2 : genFib s t 2 = genFibSeq s t 2 := by simpa using genFib_natCast hd 2
    have hluc2 : genLucas s t 2 = genLucasSeq s t 2 := by simpa using genLucas_natCast s t 2
    rw [hnat4, hnat2, hluc2]
    exact_mod_cast genFibSeq_two_mul (R := ℂ) s t 2
  have h41 : fibonomial s t 4 1 = genFib s t 4 := fibonomial_one hd 4
  have h42 : fibonomial s t 4 2 = genFib s t 3 * genLucas s t 2 := by
    rw [fibonomial_succ, h41, h4eq]
    norm_num
    field_simp [hf2]
  have h43 : fibonomial s t 4 3 = genFib s t 4 := by
    rw [fibonomial_succ, h42, h4eq]
    norm_num
    field_simp [hf3]
  have h44 : fibonomial s t 4 4 = 1 :=
    fibonomial_self_of_ne hd 4 fun k hk2 hkn => by
      have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk with rfl | rfl | rfl <;> assumption
  simp only [deformedBinomPow_def, Finset.sum_range_succ, Finset.sum_range_zero, fibonomial_zero]
  norm_num
  rw [h41, h42, h43, h44]
  norm_num [chooseTwo_def]

/-! ### Post-Quantum $(p,q)$-Powers and `TauCeti.qPochhammer` Connection -/

/-- Post-quantum $(p,q)$-difference power
$(x \ominus a)_{p,q}^n = \prod_{k=0}^{n-1}(p^k x - q^k a)$ (`eqn_pq_binomial1`). -/
def pqSubPow (p q x a : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (p ^ k * x - q ^ k * a)

/-- Post-quantum $(p,q)$-sum power $(x \oplus a)_{p,q}^n = \prod_{k=0}^{n-1}(p^k x + q^k a)$
(`eqn_pq_binomial2`). -/
def pqAddPow (p q x a : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (p ^ k * x + q ^ k * a)

lemma pqSubPow_def (p q x a : ℂ) (n : ℕ) :
    pqSubPow p q x a n = ∏ k ∈ Finset.range n, (p ^ k * x - q ^ k * a) := by rfl

lemma pqAddPow_def (p q x a : ℂ) (n : ℕ) :
    pqAddPow p q x a n = ∏ k ∈ Finset.range n, (p ^ k * x + q ^ k * a) := by rfl

/-- Relation $(x \ominus a)_{\varphi, \varphi'}^n = \varphi_{s,t}^{\binom{n}{2}} x^n (a/x; q)_n$
with $q = \varphi'_{s,t}/\varphi_{s,t}$ and $(a/x; q)_n = \mathrm{TauCeti.qPochhammer}$ for
$t \ne 0$ and $x \ne 0$. -/
theorem pqSubPow_eq_qPochhammer {s t : ℂ} (ht : t ≠ 0) {x : ℂ} (hx : x ≠ 0) (a : ℂ) (n : ℕ) :
    pqSubPow (phi s t) (phi' s t) x a n =
      phi s t ^ (n.choose 2) * x ^ n *
        TauCeti.qPochhammer (a / x) (phi' s t / phi s t) n := by
  have hφ : phi s t ≠ 0 := phi_ne_zero s ht
  have hsum : (∏ k ∈ Finset.range n, phi s t ^ k) = phi s t ^ (n.choose 2) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, ← pow_add]
      congr 1
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  simp only [pqSubPow_def, TauCeti.qPochhammer_def]
  have hterm : ∀ k ∈ Finset.range n,
      phi s t ^ k * x - phi' s t ^ k * a =
        (phi s t ^ k * x) * (1 - a / x * (phi' s t / phi s t) ^ k) := by
    intro k _
    have hφk : phi s t ^ k ≠ 0 := pow_ne_zero k hφ
    rw [div_pow]
    field_simp [hφk, hx]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, hsum]

/-! ### Private Algebraic Helpers for Section 3.2 -/

private lemma mul_cpow_chooseTwo_nat (a b : ℂ) (m : ℕ) :
    (a * b) ^ chooseTwo m = a ^ chooseTwo m * b ^ chooseTwo m := by
  rw [chooseTwo_natCast, Complex.cpow_natCast, mul_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_natCast]

private lemma cpow_mul_of_arg_mem {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (harg : a.arg + b.arg ∈ Set.Ioc (-Real.pi) Real.pi) (z : ℂ) :
    (a * b) ^ z = a ^ z * b ^ z := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
    Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb, ← Complex.exp_add]
  congr 1
  rw [Complex.log_mul ha hb harg]
  ring

private lemma cpow_chooseTwo_succ_sub {u x : ℂ} (hu : u ≠ 0) (hx : x ≠ 0)
    (harg : u.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi) (α : ℂ) (k : ℕ) :
    u ^ chooseTwo (α + 1 - k) * x ^ (α + 1 - k) =
      x * (u ^ chooseTwo (α - k) * (u * x) ^ (α - k)) := by
  have hexp1 : chooseTwo (α + 1 - k) = chooseTwo (α - k) + (α - k) := by
    have : α + 1 - k = (α - k) + 1 := by ring
    rw [this, ← chooseTwo_add_self]
  have hexp2 : α + 1 - k = (α - k) + 1 := by ring
  have hux : (u * x) ^ (α - k) = u ^ (α - k) * x ^ (α - k) :=
    cpow_mul_of_arg_mem hu hx harg (α - k)
  rw [hexp1, hexp2, Complex.cpow_add _ _ hu, Complex.cpow_add _ _ hx, Complex.cpow_one, hux]
  ring

private lemma pow_chooseTwo_succ (v y : ℂ) (k : ℕ) :
    v ^ chooseTwo ((k : ℂ) + 1) * y ^ (k + 1) = y * (v ^ chooseTwo k * (v * y) ^ k) := by
  have h1 : chooseTwo ((k : ℂ) + 1) = (((k + 1).choose 2 : ℕ) : ℂ) := by
    simpa [Nat.cast_succ] using chooseTwo_natCast (k + 1)
  have h2 : chooseTwo k = ((k.choose 2 : ℕ) : ℂ) := chooseTwo_natCast k
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [h1, h2, Complex.cpow_natCast, Complex.cpow_natCast, hch, pow_add, pow_succ, mul_pow]
  ring

private lemma genFibFactorial_ne_zero {s t : ℂ}
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) : ∀ m : ℕ, genFibFactorial s t m ≠ 0
  | 0 => by simp
  | k + 1 => by
    rw [genFibFactorial_succ]
    have hfk' : genFib s t ((k : ℂ) + 1) ≠ 0 := by
      simpa [Nat.cast_succ] using hfk (k + 1) (by omega)
    exact mul_ne_zero (genFibFactorial_ne_zero hfk k) hfk'

/-! ### Section 3.2: Algebraic Properties of $(x \oplus_{u,v} y)_{s,t}^{(\alpha)}$ (Theorem 1) -/

private lemma deformedBinomPow_succ_aux (s t u v x y r₁ r₂ : ℂ) (n : ℕ)
    (hpas : ∀ k : ℕ, k ≤ n →
      fibonomial s t ((n : ℂ) + 1) (k + 1) =
        r₁ ^ (k + 1) * fibonomial s t n (k + 1) +
          r₂ ^ ((n : ℂ) + 1 - ((k + 1 : ℕ) : ℂ)) * fibonomial s t n k) :
    deformedBinomPow s t u v x y (n + 1) =
      x * deformedBinomPow s t u v (u * x) (r₁ * y) n +
        y * deformedBinomPow s t u v (r₂ * x) (v * y) n := by
  simp only [deformedBinomPow_def]
  rw [Finset.sum_range_succ']
  push_cast
  have hterm : ∀ k ∈ Finset.range (n + 1),
      fibonomial s t ((n : ℂ) + 1) (k + 1) *
          u ^ chooseTwo ((n : ℂ) + 1 - ((k : ℂ) + 1)) *
          v ^ chooseTwo ((k : ℂ) + 1) * x ^ (n - k) * y ^ (k + 1) =
        x * (fibonomial s t n (k + 1) * u ^ chooseTwo ((n : ℂ) - ((k : ℂ) + 1)) *
          v ^ chooseTwo ((k : ℂ) + 1) * (u * x) ^ (n - (k + 1)) *
          (r₁ * y) ^ (k + 1)) +
        y * (fibonomial s t n k * u ^ chooseTwo ((n : ℂ) - k) * v ^ chooseTwo k *
          (r₂ * x) ^ (n - k) * (v * y) ^ k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : (n : ℂ) + 1 - ((k : ℂ) + 1) = (n : ℂ) - k := by ring
    have hsub2 : (n : ℂ) - k = ((n - k : ℕ) : ℂ) := (Nat.cast_sub hkn).symm
    have hpk := hpas k hkn
    push_cast at hpk
    rw [hpk, hsub1, hsub2]
    have hleft :
        (r₁ ^ (k + 1) * fibonomial s t n (k + 1)) *
            u ^ chooseTwo ((n - k : ℕ) : ℂ) * v ^ chooseTwo ((k : ℂ) + 1) *
            x ^ (n - k) * y ^ (k + 1) =
          x * (fibonomial s t n (k + 1) * u ^ chooseTwo ((n : ℂ) - ((k : ℂ) + 1)) *
            v ^ chooseTwo ((k : ℂ) + 1) * (u * x) ^ (n - (k + 1)) *
            (r₁ * y) ^ (k + 1)) := by
      by_cases hkn' : k + 1 ≤ n
      · have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have hch1 : chooseTwo ((n - k : ℕ) : ℂ) = (((n - k).choose 2 : ℕ) : ℂ) :=
          chooseTwo_natCast (n - k)
        have hch2 : chooseTwo ((n : ℂ) - ((k : ℂ) + 1)) =
            (((n - (k + 1)).choose 2 : ℕ) : ℂ) := by
          have hc := chooseTwo_nat_sub hkn'
          push_cast at hc
          exact hc
        have hch3 : (n - k).choose 2 = (n - (k + 1)).choose 2 + (n - (k + 1)) := by
          rw [hnk, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        rw [hch1, hch2, Complex.cpow_natCast, Complex.cpow_natCast, hch3, pow_add, hnk, pow_succ,
          mul_pow, mul_pow]
        ring
      · have hlt : n < k + 1 := by omega
        simp [fibonomial_nat_of_lt s t hlt]
    have hright :
        (r₂ ^ (n - k) * fibonomial s t n k) *
            u ^ chooseTwo ((n - k : ℕ) : ℂ) * v ^ chooseTwo ((k : ℂ) + 1) *
            x ^ (n - k) * y ^ (k + 1) =
          y * (fibonomial s t n k * u ^ chooseTwo ((n : ℂ) - k) * v ^ chooseTwo k *
            (r₂ * x) ^ (n - k) * (v * y) ^ k) := by
      have hv := pow_chooseTwo_succ v y k
      rw [← hsub2, mul_pow r₂ x]
      linear_combination fibonomial s t n k * u ^ chooseTwo ((n : ℂ) - k) *
        r₂ ^ (n - k) * x ^ (n - k) * hv
    rw [Complex.cpow_natCast]
    simp only [add_mul]
    rw [hleft, hright, hsub2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hzero :
      fibonomial s t ((n : ℂ) + 1) 0 * u ^ chooseTwo ((n : ℂ) + 1 - 0) *
          v ^ chooseTwo 0 * x ^ (n + 1) * y ^ 0 =
        x * (fibonomial s t n 0 * u ^ chooseTwo ((n : ℂ) - 0) * v ^ chooseTwo 0 *
          (u * x) ^ (n - 0) * (r₁ * y) ^ 0) := by
    simp only [fibonomial_zero, chooseTwo_zero, Complex.cpow_zero, pow_zero, Nat.sub_zero,
      one_mul, mul_one, sub_zero]
    have hch1 : chooseTwo ((n : ℂ) + 1) = (((n + 1).choose 2 : ℕ) : ℂ) := by
      simpa [Nat.cast_succ] using chooseTwo_natCast (n + 1)
    have hch2 : chooseTwo (n : ℂ) = ((n.choose 2 : ℕ) : ℂ) := chooseTwo_natCast n
    have hch3 : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch1, hch2, Complex.cpow_natCast, Complex.cpow_natCast, hch3, pow_add, pow_succ, mul_pow]
    ring
  have htop :
      ∑ i ∈ Finset.range (n + 1),
          fibonomial s t n (i + 1) * u ^ chooseTwo ((n : ℂ) - ((i : ℂ) + 1)) *
            v ^ chooseTwo ((i : ℂ) + 1) * (u * x) ^ (n - (i + 1)) *
            (r₁ * y) ^ (i + 1) =
        ∑ i ∈ Finset.range n,
          fibonomial s t n (i + 1) * u ^ chooseTwo ((n : ℂ) - ((i : ℂ) + 1)) *
            v ^ chooseTwo ((i : ℂ) + 1) * (u * x) ^ (n - (i + 1)) *
            (r₁ * y) ^ (i + 1) := by
    rw [Finset.sum_range_succ]
    simp [fibonomial_nat_of_lt s t (Nat.lt_succ_self n)]
  rw [hzero, add_right_comm, ← mul_add, htop]
  have hsplit := Finset.sum_range_succ'
    (fun k => fibonomial s t n k * u ^ chooseTwo ((n : ℂ) - k) * v ^ chooseTwo k *
      (u * x) ^ (n - k) * (r₁ * y) ^ k) n
  push_cast at hsplit
  rw [← hsplit]

/-- Polynomial version of Theorem 1(1) for non-negative integer exponents $n \in \mathbb{N}$:
$(x \oplus_{u,v} y)_{s,t}^{(n+1)} = x(ux \oplus_{u,v} \varphi_{s,t} y)_{s,t}^{(n)} +
y(\varphi'_{s,t} x \oplus_{u,v} vy)_{s,t}^{(n)}$. -/
theorem deformedBinomPow_succ₁ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (u v x y : ℂ) (n : ℕ) :
    deformedBinomPow s t u v x y (n + 1) =
      x * deformedBinomPow s t u v (u * x) (phi s t * y) n +
        y * deformedBinomPow s t u v (phi' s t * x) (v * y) n :=
  deformedBinomPow_succ_aux s t u v x y (phi s t) (phi' s t) n fun k _ => by
    simpa [Nat.add_sub_cancel] using
      fibonomial_pascal₁ ht hd (n : ℂ) (by omega : 1 ≤ k + 1) (hfk (k + 1) (by omega))

/-- Polynomial version of Theorem 1(2) for non-negative integer exponents $n \in \mathbb{N}$:
$(x \oplus_{u,v} y)_{s,t}^{(n+1)} = x(ux \oplus_{u,v} \varphi'_{s,t} y)_{s,t}^{(n)} +
y(\varphi_{s,t} x \oplus_{u,v} vy)_{s,t}^{(n)}$. -/
theorem deformedBinomPow_succ₂ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (u v x y : ℂ) (n : ℕ) :
    deformedBinomPow s t u v x y (n + 1) =
      x * deformedBinomPow s t u v (u * x) (phi' s t * y) n +
        y * deformedBinomPow s t u v (phi s t * x) (v * y) n :=
  deformedBinomPow_succ_aux s t u v x y (phi' s t) (phi s t) n fun k _ => by
    simpa [Nat.add_sub_cancel] using
      fibonomial_pascal₂ ht hd (n : ℂ) (by omega : 1 ≤ k + 1) (hfk (k + 1) (by omega))

/-- Polynomial homogeneity $z^n (x \oplus_{u,v} y)_{s,t}^{(n)} =
(zx \oplus_{u,v} zy)_{s,t}^{(n)}$. -/
theorem deformedBinomPow_homog (s t u v x y z : ℂ) (n : ℕ) :
    z ^ n * deformedBinomPow s t u v x y n = deformedBinomPow s t u v (z * x) (z * y) n := by
  simp only [deformedBinomPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow]
  have hpow : z ^ (n - k) * z ^ k = z ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  calc
    z ^ n * (fibonomial s t n k * u ^ chooseTwo (n - k) * v ^ chooseTwo k * x ^ (n - k) * y ^ k) =
      fibonomial s t n k * u ^ chooseTwo (n - k) * v ^ chooseTwo k *
        (z ^ (n - k) * x ^ (n - k)) * (z ^ k * y ^ k) := by
      rw [← hpow]
      ring

/-- Post-quantum $(p,q)$-binomial product theorem:
$(x \oplus_{\varphi, \varphi'} a)_{s,t}^{(n)} = (x \oplus a)_{\varphi, \varphi'}^n$. -/
theorem deformedAddBinomPow_phi_eq_pqAddPow {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (x a : ℂ) (n : ℕ) :
    deformedBinomPow s t (phi s t) (phi' s t) x a n = pqAddPow (phi s t) (phi' s t) x a n := by
  induction n with
  | zero => simp [deformedBinomPow_def, pqAddPow_def]
  | succ m ih =>
    rw [deformedBinomPow_succ₁ ht hd hfk, ← deformedBinomPow_homog, ← deformedBinomPow_homog, ih]
    simp only [pqAddPow_def, Finset.prod_range_succ]
    ring

/-- Post-quantum $(p,q)$-difference binomial product theorem (`eqn_gauss_bin`):
$(x \ominus_{\varphi, \varphi'} a)_{s,t}^{(n)} = (x \ominus a)_{\varphi, \varphi'}^n$. -/
theorem deformedSubBinomPow_phi_eq_pqSubPow {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (x a : ℂ) (n : ℕ) :
    deformedBinomPow s t (phi s t) (phi' s t) x (-a) n = pqSubPow (phi s t) (phi' s t) x a n := by
  rw [deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk]
  simp only [pqAddPow_def, pqSubPow_def]
  refine Finset.prod_congr rfl fun k _ => ?_
  ring

private lemma deformedBinomSeries_succ_aux {s t u v x y r₁ r₂ : ℂ}
    (hu : u ≠ 0) (hx : x ≠ 0) (hr₂ : r₂ ≠ 0)
    (harg1 : u.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : r₂.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi) (α : ℂ)
    (hpas : ∀ k : ℕ,
      fibonomial s t (α + 1) (k + 1) =
        r₁ ^ (k + 1) * fibonomial s t α (k + 1) +
          r₂ ^ (α + 1 - ((k + 1 : ℕ) : ℂ)) * fibonomial s t α k)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (u * x) ^ (α - k) * (r₁ * y) ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (r₂ * x) ^ (α - k) * (v * y) ^ k)) :
    deformedBinomSeries s t u v x y (α + 1) =
      x * deformedBinomSeries s t u v (u * x) (r₁ * y) α +
        y * deformedBinomSeries s t u v (r₂ * x) (v * y) α := by
  have hterm : ∀ k : ℕ,
      fibonomial s t (α + 1) (k + 1) * u ^ chooseTwo (α + 1 - (k + 1)) *
          v ^ chooseTwo (k + 1) * x ^ (α + 1 - (k + 1)) * y ^ (k + 1) =
        x * (fibonomial s t α (k + 1) * u ^ chooseTwo (α - (k + 1)) * v ^ chooseTwo (k + 1) *
          (u * x) ^ (α - (k + 1)) * (r₁ * y) ^ (k + 1)) +
        y * (fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
          (r₂ * x) ^ (α - k) * (v * y) ^ k) := by
    intro k
    have hpk := hpas k
    push_cast at hpk
    rw [hpk]
    have hl :
        (r₁ ^ (k + 1) * fibonomial s t α (k + 1)) *
            u ^ chooseTwo (α + 1 - (k + 1)) * v ^ chooseTwo (k + 1) *
            x ^ (α + 1 - (k + 1)) * y ^ (k + 1) =
          x * (fibonomial s t α (k + 1) * u ^ chooseTwo (α - (k + 1)) * v ^ chooseTwo (k + 1) *
            (u * x) ^ (α - (k + 1)) * (r₁ * y) ^ (k + 1)) := by
      have hux := cpow_chooseTwo_succ_sub hu hx harg1 α (k + 1)
      push_cast at hux
      rw [mul_pow r₁ y]
      linear_combination r₁ ^ (k + 1) * fibonomial s t α (k + 1) *
        v ^ chooseTwo ((k : ℂ) + 1) * y ^ (k + 1) * hux
    have hr :
        (r₂ ^ (α + 1 - ((k : ℂ) + 1)) * fibonomial s t α k) *
            u ^ chooseTwo (α + 1 - (k + 1)) * v ^ chooseTwo (k + 1) *
            x ^ (α + 1 - (k + 1)) * y ^ (k + 1) =
          y * (fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
            (r₂ * x) ^ (α - k) * (v * y) ^ k) := by
      have hsub' : α + 1 - ((k : ℂ) + 1) = α - k := by ring
      have hv := pow_chooseTwo_succ v y k
      rw [hsub', cpow_mul_of_arg_mem hr₂ hx harg2]
      linear_combination fibonomial s t α k * u ^ chooseTwo (α - k) *
        r₂ ^ (α - k) * x ^ (α - k) * hv
    simp only [add_mul]
    rw [hl, hr]
  have hsum1_shift : Summable (fun k : ℕ =>
      x * (fibonomial s t α (k + 1) * u ^ chooseTwo (α - (k + 1)) * v ^ chooseTwo (k + 1) *
        (u * x) ^ (α - (k + 1)) * (r₁ * y) ^ (k + 1))) := by
    have h1 := ((summable_nat_add_iff 1).mpr hsum1).mul_left x
    push_cast at h1
    exact h1
  have hsum2_mul : Summable (fun k : ℕ =>
      y * (fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (r₂ * x) ^ (α - k) * (v * y) ^ k)) :=
    hsum2.mul_left y
  have hsum_all : Summable (fun n : ℕ =>
      fibonomial s t (α + 1) n * u ^ chooseTwo (α + 1 - n) *
        v ^ chooseTwo n * x ^ (α + 1 - n) * y ^ n) := by
    rw [← summable_nat_add_iff 1]
    push_cast
    simp_rw [hterm]
    exact hsum1_shift.add hsum2_mul
  rw [deformedBinomSeries_def, hsum_all.tsum_eq_zero_add]
  push_cast
  simp_rw [hterm]
  rw [hsum1_shift.tsum_add hsum2_mul, tsum_mul_left, tsum_mul_left]
  have hzero :
      fibonomial s t (α + 1) 0 * u ^ chooseTwo (α + 1 - 0) * v ^ chooseTwo 0 *
          x ^ (α + 1 - 0) * y ^ 0 =
        x * (fibonomial s t α 0 * u ^ chooseTwo (α - 0) * v ^ chooseTwo 0 *
          (u * x) ^ (α - 0) * (r₁ * y) ^ 0) := by
    have hz0 := cpow_chooseTwo_succ_sub hu hx harg1 α 0
    simp only [Nat.cast_zero, sub_zero] at hz0
    simp only [fibonomial_zero, chooseTwo_zero, Complex.cpow_zero, pow_zero, sub_zero,
      one_mul, mul_one, hz0]
  have hsplit1 := hsum1.tsum_eq_zero_add
  push_cast at hsplit1
  rw [hzero, ← add_assoc, ← mul_add, ← hsplit1, deformedBinomSeries_def, deformedBinomSeries_def]

/-- Theorem 1(1) (`theo_propi_uvFbinom`):
$(x \oplus_{u,v} y)_{s,t}^{(\alpha+1)} = x(ux \oplus_{u,v} \varphi_{s,t} y)_{s,t}^{(\alpha)} +
y(\varphi'_{s,t} x \oplus_{u,v} vy)_{s,t}^{(\alpha)}$. -/
theorem deformedBinomSeries_succ₁ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    {u v x y : ℂ} (hu : u ≠ 0) (hx : x ≠ 0)
    (harg1 : u.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : (phi' s t).arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (α : ℂ)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (u * x) ^ (α - k) * (phi s t * y) ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (phi' s t * x) ^ (α - k) * (v * y) ^ k)) :
    deformedBinomSeries s t u v x y (α + 1) =
      x * deformedBinomSeries s t u v (u * x) (phi s t * y) α +
        y * deformedBinomSeries s t u v (phi' s t * x) (v * y) α :=
  deformedBinomSeries_succ_aux hu hx (phi'_ne_zero s ht) harg1 harg2 α
    (fun k => by
      simpa [Nat.add_sub_cancel] using
        fibonomial_pascal₁ ht hd α (by omega : 1 ≤ k + 1) (hfk (k + 1) (by omega)))
    hsum1 hsum2

/-- Theorem 1(2) (`theo_propi_uvFbinom`):
$(x \oplus_{u,v} y)_{s,t}^{(\alpha+1)} = x(ux \oplus_{u,v} \varphi'_{s,t} y)_{s,t}^{(\alpha)} +
y(\varphi_{s,t} x \oplus_{u,v} vy)_{s,t}^{(\alpha)}$. -/
theorem deformedBinomSeries_succ₂ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    {u v x y : ℂ} (hu : u ≠ 0) (hx : x ≠ 0)
    (harg1 : u.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : (phi s t).arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (α : ℂ)
    (hsum1 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (u * x) ^ (α - k) * (phi' s t * y) ^ k))
    (hsum2 : Summable (fun k : ℕ =>
      fibonomial s t α k * u ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (phi s t * x) ^ (α - k) * (v * y) ^ k)) :
    deformedBinomSeries s t u v x y (α + 1) =
      x * deformedBinomSeries s t u v (u * x) (phi' s t * y) α +
        y * deformedBinomSeries s t u v (phi s t * x) (v * y) α :=
  deformedBinomSeries_succ_aux hu hx (phi_ne_zero s ht) harg1 harg2 α
    (fun k => by
      simpa [Nat.add_sub_cancel] using
        fibonomial_pascal₂ ht hd α (by omega : 1 ≤ k + 1) (hfk (k + 1) (by omega)))
    hsum1 hsum2

/-- Theorem 1(3) (`theo_propi_uvFbinom`): homogeneity
$z^\alpha (x \oplus_{u,v} y)_{s,t}^{(\alpha)} = (zx \oplus_{u,v} zy)_{s,t}^{(\alpha)}$. -/
theorem deformedBinomSeries_homog (s t u v x y : ℂ) {z : ℂ} (hz : z ≠ 0) (hx : x ≠ 0)
    (harg : z.arg + x.arg ∈ Set.Ioc (-Real.pi) Real.pi) (α : ℂ) :
    z ^ α * deformedBinomSeries s t u v x y α =
      deformedBinomSeries s t u v (z * x) (z * y) α := by
  simp only [deformedBinomSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [cpow_mul_of_arg_mem hz hx harg, mul_pow, Complex.cpow_sub _ _ hz, Complex.cpow_natCast]
  have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
  field_simp [hzn]

/-- Theorem 1(4) (`theo_propi_uvFbinom`): branch-compatible complex parameter rescaling
$(x \oplus_{au, av} y)_{as, a^2 t}^{(\alpha)} = a^{\binom{\alpha}{2}}
(x \oplus_{u,v} y)_{s,t}^{(\alpha)}$ for arbitrary nonzero $a \in \mathbb{C}$. -/
theorem deformedBinomSeries_scale_of_compat (s t u v x y : ℂ) {a : ℂ} (ha : a ≠ 0)
    (hsqrt : ((a * s) ^ 2 + 4 * (a ^ 2 * t)) ^ ((1 : ℂ) / 2) =
      a * (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2))
    (harg1 : a.arg + (phi s t).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : a.arg + (phi' s t).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg_u : a.arg + u.arg ∈ Set.Ioc (-Real.pi) Real.pi) (α : ℂ) :
    deformedBinomSeries (a * s) (a ^ 2 * t) (a * u) (a * v) x y α =
      a ^ chooseTwo α * deformedBinomSeries s t u v x y α := by
  have hmul_u : ∀ β : ℂ, (a * u) ^ β = a ^ β * u ^ β := by
    intro β
    by_cases hβ : β = 0
    · simp [hβ]
    by_cases hu : u = 0
    · simp [hu, Complex.zero_cpow hβ]
    exact cpow_mul_of_arg_mem ha hu harg_u β
  simp only [deformedBinomSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [fibonomial_scale_of_compat s t ha hsqrt harg1 harg2 α n, hmul_u,
    mul_cpow_chooseTwo_nat a v n]
  have hexp : (n : ℂ) * (α - n) + chooseTwo (α - n) + chooseTwo n = chooseTwo α := by
    simp only [chooseTwo_def]
    ring
  have hpow : a ^ ((n : ℂ) * (α - n)) * a ^ chooseTwo (α - n) * a ^ chooseTwo n =
      a ^ chooseTwo α := by
    rw [← Complex.cpow_add _ _ ha, ← Complex.cpow_add _ _ ha, hexp]
  linear_combination (fibonomial s t α n * u ^ chooseTwo (α - n) * v ^ chooseTwo n *
    x ^ (α - n) * y ^ n) * hpow

/-- Theorem 1(4) (`theo_propi_uvFbinom`): parameter rescaling
$(x \oplus_{au, av} y)_{as, a^2 t}^{(\alpha)} = a^{\binom{\alpha}{2}}
(x \oplus_{u,v} y)_{s,t}^{(\alpha)}$ for positive real $a > 0$. -/
theorem deformedBinomSeries_scale (s t u v x y : ℂ) {a : ℝ} (ha : 0 < a) (α : ℂ) :
    deformedBinomSeries (a * s) ((a : ℂ) ^ 2 * t) (a * u) (a * v) x y α =
      (a : ℂ) ^ chooseTwo α * deformedBinomSeries s t u v x y α := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have harg : ∀ w : ℂ, (a : ℂ).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := fun w => by
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
  have hsqrt : (((a : ℂ) * s) ^ 2 + 4 * ((a : ℂ) ^ 2 * t)) ^ ((1 : ℂ) / 2) =
      (a : ℂ) * (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2) := by
    have hdisc : ((a : ℂ) * s) ^ 2 + 4 * ((a : ℂ) ^ 2 * t) =
        ((a ^ 2 : ℝ) : ℂ) * (s ^ 2 + 4 * t) := by
      push_cast
      ring
    have hsq0 : ((a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos ha).ne'
    have harg_sq : ∀ w : ℂ, ((a ^ 2 : ℝ) : ℂ).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      intro w
      rw [Complex.arg_ofReal_of_nonneg (sq_nonneg a), zero_add]
      exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
    have hmul : (((a ^ 2 : ℝ) : ℂ) * (s ^ 2 + 4 * t)) ^ ((1 : ℂ) / 2) =
        ((a ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2) := by
      by_cases h0 : s ^ 2 + 4 * t = 0
      · simp [h0]
      exact cpow_mul_of_arg_mem hsq0 h0 (harg_sq _) _
    rw [hdisc, hmul, Complex.ofReal_pow, one_div]
    congr 1
    exact Complex.pow_cpow_nat_inv
      (by rw [Complex.arg_ofReal_of_nonneg ha.le]; linarith [Real.pi_pos])
      (by rw [Complex.arg_ofReal_of_nonneg ha.le]; positivity)
  exact deformedBinomSeries_scale_of_compat s t u v x y ha0 hsqrt (harg _) (harg _) (harg _) α

/-- Theorem 1(4) (`theo_propi_uvFbinom`) at integer exponents $n \in \mathbb{N}$:
$(x \oplus_{au, av} y)_{as, a^2 t}^{(n)} = a^{\binom{n}{2}} (x \oplus_{u,v} y)_{s,t}^{(n)}$
for all nonzero $a \in \mathbb{C}$ when $s^2 + 4t \ne 0$. -/
theorem deformedBinomPow_scale {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (u v x y : ℂ) (n : ℕ) :
    deformedBinomPow (a * s) (a ^ 2 * t) (a * u) (a * v) x y n =
      a ^ chooseTwo n * deformedBinomPow s t u v x y n := by
  simp only [deformedBinomPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hu_mul : (a * u) ^ chooseTwo ((n : ℂ) - k) =
      a ^ chooseTwo ((n : ℂ) - k) * u ^ chooseTwo ((n : ℂ) - k) := by
    rw [← Nat.cast_sub hkn, mul_cpow_chooseTwo_nat]
  have hexp : (k : ℂ) * ((n : ℂ) - k) + chooseTwo ((n : ℂ) - k) + chooseTwo k = chooseTwo n := by
    simp only [chooseTwo_def]
    ring
  have hpow : a ^ ((k : ℂ) * ((n : ℂ) - k)) * a ^ chooseTwo ((n : ℂ) - k) * a ^ chooseTwo k =
      a ^ chooseTwo n := by
    rw [← Complex.cpow_add _ _ ha, ← Complex.cpow_add _ _ ha, hexp]
  rw [fibonomial_scale_natCast hd ha n k, hu_mul, mul_cpow_chooseTwo_nat a v k]
  linear_combination (fibonomial s t n k * u ^ chooseTwo ((n : ℂ) - k) * v ^ chooseTwo k *
    x ^ (n - k) * y ^ k) * hpow

/-- Theorem 1(5) (`theo_propi_uvFbinom`) for $n \in \mathbb{N}$: symmetry
$(x \oplus_{u,v} y)_{s,t}^{(n)} = (y \oplus_{v,u} x)_{s,t}^{(n)}$. -/
theorem deformedBinomPow_symm {s t : ℂ}
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (u v x y : ℂ) (n : ℕ) :
    deformedBinomPow s t u v x y n = deformedBinomPow s t v u y x n := by
  have hfac := genFibFactorial_ne_zero hfk
  simp only [deformedBinomPow_def]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [hsub, fibonomial_nat_symm hkn (hfac k) (hfac (n - k)), hsub2,
    ← Nat.cast_sub (Nat.sub_le n k), hsub2, ← Nat.cast_sub hkn]
  ring

/-- Theorem 1(6) (`theo_propi_uvFbinom`): right-zero evaluation
$(x \oplus_{u,v} 0)_{s,t}^{(\alpha)} = u^{\binom{\alpha}{2}} x^\alpha$. -/
theorem deformedBinomSeries_zero_right (s t u v x α : ℂ) :
    deformedBinomSeries s t u v x 0 α = u ^ chooseTwo α * x ^ α := by
  rw [deformedBinomSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Theorem 1(7) (`theo_propi_uvFbinom`) for $n \in \mathbb{N}$: left-zero evaluation
$(0 \oplus_{u,v} y)_{s,t}^{(n)} = v^{\binom{n}{2}} y^n$. -/
theorem deformedBinomPow_zero_left {s t : ℂ} (hfac : ∀ k : ℕ, genFibFactorial s t k ≠ 0)
    (u v y : ℂ) (n : ℕ) :
    deformedBinomPow s t u v 0 y n = v ^ chooseTwo n * y ^ n := by
  rw [deformedBinomPow_def, Finset.sum_eq_single n]
  · simp [fibonomial_self (hfac n)]
  · intro k hk _
    have hkn : k < n := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    have hpos : n - k ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

end

end Papers.arxiv_2306_07431
