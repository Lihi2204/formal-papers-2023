module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Boultinghouse, Emily Hammett, Stephen
   Hu, Olena Kozhushkina, Rachel Snyder, Justin Trulen, "The $p$-Adic Valuation Trees for
   Quadratic Polynomials for Odd Primes", arXiv:2309.16637 (v1),
   https://arxiv.org/abs/2309.16637. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16637.PadicPreliminaries
public import Papers.arxiv_2309_16637.ValuationTrees

import Mathlib.FieldTheory.Finite.Basic

/-!
# Valuation Trees of Quadratic Polynomials with Divisible Leading Coefficient

Formalizes Section 3 of `arXiv:2309.16637v1` (`main.tex`,
lines 283--399), characterizing the $p$-adic valuation trees of integer quadratic polynomials
$f(n) = a n^2 + b n + c$ when $p \mid a$, proved under standard Lean axioms.

## Main declarations

- `lemma_3_1_dot_tree_iff`: characterization of dot trees of valuation $0$ via non-divisibility of
  $f(r)$ by $p$ on $\{0, \dots, p - 1\}$.
- `proposition_3_2_dot_tree_zero`, `isFiniteTree_of_dot_tree_zero`,
  `treeNumLevels_of_dot_tree_zero`: when $p \mid a$, $p \mid b$, and $p \nmid c$, the valuation
  tree of $f$ is a single-node dot tree of valuation $0$ (hence finite with $0$ levels).
- `corollary_3_3_sufficient`, `corollary_3_3_counterexample`, `corollary_3_3_repaired`:
  sufficient condition for a dot tree of valuation $k$, a counterexample at $p = 3$ for
  $f(n) = n^2 + 1$ to the converse stated in the source, and the sharp repaired characterization
  for odd primes $p$.
- `lemma_3_4_not_dvd_discrim_iff`, `lemma_3_4_discrim_val_zero`,
  `discrim_isSquare_padicInt_of_dvd_leading`: invariance of $p \nmid D$ and $v_p(D) = 0$ under
  coefficient congruences modulo $p$, and squareness of $D$ in $\mathbb{Z}_p$ when $p \mid a$ and
  $p \nmid b$.
- `proposition_3_5_one_infinite_branch`: when $p$ is an odd prime with $p \mid a$ and $p \nmid b$,
  the valuation tree of $f$ is infinite with a unique infinite branch, constructed via Hensel
  lifting from $x_0 = -c b^{p-2}$.
- `corollary_3_6_level_structure`: for an odd prime $p$ with $p \mid a$ and $p \nmid b$, at every
  level $m \ge 1$ there is a unique nonterminal vertex $r_m$ (with $v_p(f(x)) \ge m$ or $f(x) = 0$
  for $x \equiv r_m \pmod{p^m}$), and the remaining $p - 1$ vertices at level $m$ are terminal
  with constant valuation $m - 1$.

## Source correspondence

- `main.tex` (`arXiv:2309.16637v1`, Section 3):
  - `\label{proposition:dotTrees}` (Lemma 3.1): `lemma_3_1_dot_tree_iff`.
  - `\label{Proprosition:InfiniteTree}` (Proposition 3.2): `proposition_3_2_dot_tree_zero`,
    `isFiniteTree_of_dot_tree_zero`, `treeNumLevels_of_dot_tree_zero`.
  - Corollary 3.3: `corollary_3_3_sufficient`, `corollary_3_3_counterexample`,
    `corollary_3_3_repaired`.
  - `\label{lemma:D0}` (Lemma 3.4): `lemma_3_4_not_dvd_discrim_iff`,
    `lemma_3_4_discrim_val_zero`.
  - `\label{Proposition:InfiniteTreeOne}` (Proposition 3.5):
    `discrim_isSquare_padicInt_of_dvd_leading`, `proposition_3_5_one_infinite_branch`.
  - Corollary 3.6: `corollary_3_6_level_structure`.

## Formalization Notes

- Corollary 3.3 in `arXiv:2309.16637v1` states that $f(n) = a n^2 + b n + c$ has a dot tree of
  valuation $k \ge 0$ if and only if $p^k \mid a, b, c$ and $p^{k+1} \mid a, b$ with
  $p^{k+1} \nmid c$. While the sufficient direction holds, the necessity direction fails (e.g.
  $f(n) = n^2 + 1$ at $p = 3$ has a dot tree of valuation $0$, yet $3^1 \nmid 1$).
  `corollary_3_3_repaired` gives the sharp equivalence for odd primes $p$.
-/

public section

namespace Papers.arxiv_2309_16637

open scoped Polynomial

/-! ### Private arithmetic and polynomial helpers -/

private lemma padicValInt_eq_zero_iff_not_dvd {p : ℕ} [hp : Fact p.Prime] {x : ℤ} (hx : x ≠ 0) :
    padicValInt p x = 0 ↔ ¬ ((p : ℤ) ∣ x) := by
  refine ⟨fun h0 hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · have hdvd1 : (p : ℤ) ^ 1 ∣ x := by simpa using hdvd
    rcases (padicValInt_dvd_iff_of_ne_one hp.out.ne_one 1 x).mp hdvd1 with h0' | hle
    · exact hx h0'
    · omega
  · by_contra hne
    have hge : 1 ≤ padicValInt p x := Nat.one_le_iff_ne_zero.mpr hne
    have hdvd1 : (p : ℤ) ^ 1 ∣ x :=
      dvd_trans (pow_dvd_pow (p : ℤ) hge) (padicValInt_dvd x)
    exact hndvd (by simpa using hdvd1)

private lemma padicValInt_eq_iff_pow_dvd {p : ℕ} [hp : Fact p.Prime] {x : ℤ} (hx : x ≠ 0)
    (k : ℕ) :
    padicValInt p x = k ↔ (p : ℤ) ^ k ∣ x ∧ ¬ ((p : ℤ) ^ (k + 1) ∣ x) := by
  refine ⟨fun hval ↦ ⟨hval ▸ padicValInt_dvd x, fun hdvd ↦ ?_⟩, fun ⟨hdvd, hndvd⟩ ↦ ?_⟩
  · rcases (padicValInt_dvd_iff_of_ne_one hp.out.ne_one (k + 1) x).mp hdvd with h0 | hle
    · exact hx h0
    · omega
  · have hge : k ≤ padicValInt p x :=
      ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one k x).mp hdvd).resolve_left hx
    have hlt : padicValInt p x < k + 1 := lt_of_not_ge fun hge' ↦
      hndvd ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one (k + 1) x).mpr (Or.inr hge'))
    omega

private lemma padicValInt_prime_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    padicValInt p ((p : ℤ) ^ k) = k := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k hp_ne
  refine (padicValInt_eq_iff_pow_dvd hpk_ne k).mpr ⟨dvd_rfl, fun hdvd ↦ ?_⟩
  have hle : (p : ℤ) ^ (k + 1) ≤ (p : ℤ) ^ k :=
    Int.le_of_dvd (pow_pos (by exact_mod_cast hp.out.pos) k) hdvd
  have hlt : (p : ℤ) ^ k < (p : ℤ) ^ (k + 1) :=
    pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) (Nat.lt_succ_self k)
  omega

private lemma not_dvd_sub_of_bounds_of_ne {p : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < (p : ℤ)) (hy0 : 0 ≤ y) (hy1 : y < (p : ℤ)) (hne : x ≠ y) :
    ¬ ((p : ℤ) ∣ x - y) := by
  rintro ⟨c, hc⟩
  have hc0 : c = 0 := by nlinarith
  rw [hc0, mul_zero] at hc
  omega

private lemma quadPoly_eval_add_pow_sub (a b c u d : ℤ) (p n : ℕ) :
    (quadPoly a b c).eval (u + d * (p : ℤ) ^ n) - (quadPoly a b c).eval u =
      (p : ℤ) ^ n * (2 * a * u * d + a * d ^ 2 * (p : ℤ) ^ n + b * d) := by
  simp only [quadPoly_eval]
  ring

private lemma poly_eval_modEq (f : ℤ[X]) {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    f.eval a ≡ f.eval b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (dvd_trans (Int.modEq_iff_dvd.mp h) (f.sub_dvd_eval_sub b a))

/-! ### Dot trees and valuation-zero criteria (Lemma 3.1, Proposition 3.2, Corollary 3.3) -/

/-- **Lemma 3.1**: for a prime $p$ and $f(n) = a n^2 + b n + c$,
the $p$-adic valuation tree of $f$ is a dot tree of valuation $0$ if and only if
$p \nmid f(r)$ for every $r \in \{0, 1, \dots, p - 1\}$. -/
theorem lemma_3_1_dot_tree_iff {p : ℕ} [hp : Fact p.Prime] (a b c : ℤ) :
    IsDotTree (fun n ↦ (quadPoly a b c).eval n) p 0 ↔
      ∀ r : ℤ, 0 ≤ r → r < (p : ℤ) → ¬ ((p : ℤ) ∣ (quadPoly a b c).eval r) := by
  rw [isDotTree_iff]
  refine ⟨fun h r hr0 hrp ↦ ?_, fun hall n ↦ ?_⟩
  · rcases h r with ⟨hne, hval⟩
    exact (padicValInt_eq_zero_iff_not_dvd hne).mp hval
  · have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
    let r : ℤ := n % (p : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg n hp_pos.ne'
    have hrp : r < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
    have hn_eq : n = (p : ℤ) ^ 1 * (n / (p : ℤ)) + r := by
      have hdiv := Int.mul_ediv_add_emod n (p : ℤ)
      dsimp only [r]
      rw [pow_one]
      linarith
    have hmod : (quadPoly a b c).eval n ≡ (quadPoly a b c).eval r [ZMOD (p : ℤ)] := by
      have h1 := eval_pow_mul_add_modEq (quadPoly a b c) p (n / (p : ℤ)) r le_rfl
      rw [← hn_eq, pow_one] at h1
      exact h1
    have hndvd : ¬ ((p : ℤ) ∣ (quadPoly a b c).eval n) := fun hdvd ↦
      hall r hr0 hrp ((Int.ModEq.dvd_iff hmod).mp hdvd)
    have hne : (quadPoly a b c).eval n ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
    exact ⟨hne, (padicValInt_eq_zero_iff_not_dvd hne).mpr hndvd⟩

/-- **Proposition 3.2**: for a prime $p$ and
$f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$, if $p \mid a$, $p \mid b$, and $p \nmid c$, then the
$p$-adic valuation tree of $f$ is a single-node dot tree of valuation $0$. -/
theorem proposition_3_2_dot_tree_zero {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : ¬ ((p : ℤ) ∣ c)) :
    IsDotTree (fun n ↦ (quadPoly a b c).eval n) p 0 := by
  refine (lemma_3_1_dot_tree_iff a b c).mpr fun r _ _ hdvd ↦ ?_
  rw [quadPoly_eval] at hdvd
  have hab : (p : ℤ) ∣ a * r ^ 2 + b * r :=
    dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  exact hc ((Int.dvd_add_right hab).mp hdvd)

/-- Under the hypotheses of Proposition 3.2, the $p$-adic valuation tree of $a n^2 + b n + c$ is
finite. -/
theorem isFiniteTree_of_dot_tree_zero {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : ¬ ((p : ℤ) ∣ c)) :
    IsFiniteTree (fun n ↦ (quadPoly a b c).eval n) p :=
  isFiniteTree_of_isDotTree (proposition_3_2_dot_tree_zero ha hb hc)

/-- Under the hypotheses of Proposition 3.2, the $p$-adic valuation tree of $a n^2 + b n + c$ has
$0$ levels. -/
theorem treeNumLevels_of_dot_tree_zero {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : ¬ ((p : ℤ) ∣ c)) :
    treeNumLevels (fun n ↦ (quadPoly a b c).eval n) p = 0 :=
  treeNumLevels_eq_zero_of_isDotTree (proposition_3_2_dot_tree_zero ha hb hc)

private lemma isDotTree_of_pow_dvd_of_not_pow_succ_dvd {p : ℕ} [hp : Fact p.Prime]
    {a b c : ℤ} {k : ℕ} (ha : (p : ℤ) ^ k ∣ a) (hb : (p : ℤ) ^ k ∣ b) (hc : (p : ℤ) ^ k ∣ c)
    (hr : ∀ r : ℤ, 0 ≤ r → r < (p : ℤ) → ¬ ((p : ℤ) ^ (k + 1) ∣ (quadPoly a b c).eval r)) :
    IsDotTree (fun n ↦ (quadPoly a b c).eval n) p k := by
  rcases ha with ⟨a₁, rfl⟩
  rcases hb with ⟨b₁, rfl⟩
  rcases hc with ⟨c₁, rfl⟩
  have hfactor : ∀ n : ℤ,
      (quadPoly ((p : ℤ) ^ k * a₁) ((p : ℤ) ^ k * b₁) ((p : ℤ) ^ k * c₁)).eval n =
        (p : ℤ) ^ k * (quadPoly a₁ b₁ c₁).eval n := fun n ↦ by
    simp only [quadPoly_eval]
    ring
  have hdot0 : IsDotTree (fun n ↦ (quadPoly a₁ b₁ c₁).eval n) p 0 := by
    refine (lemma_3_1_dot_tree_iff a₁ b₁ c₁).mpr fun r hr0 hrp hdvd ↦ ?_
    apply hr r hr0 hrp
    rw [hfactor r, pow_succ]
    exact mul_dvd_mul_left ((p : ℤ) ^ k) hdvd
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [isDotTree_iff] at hdot0 ⊢
  intro n
  rcases hdot0 n with ⟨hne1, hval1⟩
  rw [hfactor n]
  refine ⟨mul_ne_zero hpk_ne hne1, ?_⟩
  rw [padicValInt.mul hpk_ne hne1, padicValInt_prime_pow k, hval1, add_zero]

/-- **Corollary 3.3 (sufficient direction)**: if $p^k \mid a, b, c$ and $p^{k+1} \mid a, b$ with
$p^{k+1} \nmid c$, then $f(n) = a n^2 + b n + c$ has a dot tree of valuation $k$. -/
theorem corollary_3_3_sufficient {p : ℕ} [Fact p.Prime] {a b c : ℤ} {k : ℕ}
    (ha : (p : ℤ) ^ k ∣ a) (hb : (p : ℤ) ^ k ∣ b) (hc : (p : ℤ) ^ k ∣ c)
    (ha1 : (p : ℤ) ^ (k + 1) ∣ a) (hb1 : (p : ℤ) ^ (k + 1) ∣ b)
    (hc1 : ¬ ((p : ℤ) ^ (k + 1) ∣ c)) :
    IsDotTree (fun n ↦ (quadPoly a b c).eval n) p k := by
  refine isDotTree_of_pow_dvd_of_not_pow_succ_dvd ha hb hc fun r _ _ hdvd ↦ ?_
  rw [quadPoly_eval] at hdvd
  have hab : (p : ℤ) ^ (k + 1) ∣ a * r ^ 2 + b * r :=
    dvd_add (dvd_mul_of_dvd_left ha1 _) (dvd_mul_of_dvd_left hb1 _)
  exact hc1 ((Int.dvd_add_right hab).mp hdvd)

/-- **Corollary 3.3 (counterexample to the converse)**: at $p = 3$, the polynomial $f(n) = n^2 + 1$
has a dot tree of valuation $0$, yet there is no $k \in \mathbb{N}$ such that $3^{k+1} \mid 1$. -/
theorem corollary_3_3_counterexample :
    IsDotTree (fun n ↦ (quadPoly 1 0 1).eval n) 3 0 ∧
      ¬ ∃ k : ℕ, ((3 : ℤ) ^ k ∣ (1 : ℤ)) ∧ ((3 : ℤ) ^ k ∣ (0 : ℤ)) ∧
        ((3 : ℤ) ^ k ∣ (1 : ℤ)) ∧ ((3 : ℤ) ^ (k + 1) ∣ (1 : ℤ)) ∧
        ((3 : ℤ) ^ (k + 1) ∣ (0 : ℤ)) ∧ ¬ ((3 : ℤ) ^ (k + 1) ∣ (1 : ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · refine (lemma_3_1_dot_tree_iff 1 0 1).mpr fun r hr0 hr3 ↦ ?_
    interval_cases r <;> simp [quadPoly_eval]
  · rintro ⟨k, -, -, -, hdvd, -, hndvd⟩
    exact hndvd hdvd

/-- **Corollary 3.3 (sharp repaired characterization for odd primes)**: for an odd prime $p$ and
$f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$, $f$ has a dot tree of valuation $k$ if and only if
$p^k \mid a, b, c$ and $p^{k+1} \nmid f(r)$ for all $r \in \{0, 1, \dots, p - 1\}$. -/
theorem corollary_3_3_repaired {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b c : ℤ) (k : ℕ) :
    IsDotTree (fun n ↦ (quadPoly a b c).eval n) p k ↔
      (p : ℤ) ^ k ∣ a ∧ (p : ℤ) ^ k ∣ b ∧ (p : ℤ) ^ k ∣ c ∧
        ∀ r : ℤ, 0 ≤ r → r < (p : ℤ) → ¬ ((p : ℤ) ^ (k + 1) ∣ (quadPoly a b c).eval r) := by
  refine ⟨fun hdot ↦ ?_, fun ⟨ha, hb, hc, hr⟩ ↦
    isDotTree_of_pow_dvd_of_not_pow_succ_dvd ha hb hc hr⟩
  rw [isDotTree_iff] at hdot
  have hdvd_all : ∀ n : ℤ, (p : ℤ) ^ k ∣ (quadPoly a b c).eval n := fun n ↦ by
    rcases hdot n with ⟨_, hval⟩
    exact hval ▸ padicValInt_dvd _
  have hndvd_all : ∀ n : ℤ, ¬ ((p : ℤ) ^ (k + 1) ∣ (quadPoly a b c).eval n) := fun n ↦ by
    rcases hdot n with ⟨hne, hval⟩
    exact ((padicValInt_eq_iff_pow_dvd hne k).mp hval).2
  have hc : (p : ℤ) ^ k ∣ c := by
    simpa [quadPoly_eval] using hdvd_all 0
  have hab_plus : (p : ℤ) ^ k ∣ a + b := by
    have h1 : (p : ℤ) ^ k ∣ a + b + c := by
      simpa [quadPoly_eval] using hdvd_all 1
    exact (Int.dvd_add_left hc).mp h1
  have hab_minus : (p : ℤ) ^ k ∣ a - b := by
    have hm1 : (p : ℤ) ^ k ∣ a + -b + c := by
      simpa [quadPoly_eval] using hdvd_all (-1)
    rw [sub_eq_add_neg]
    exact (Int.dvd_add_left hc).mp hm1
  have h2a : (p : ℤ) ^ k ∣ 2 * a := by
    have hsum := dvd_add hab_plus hab_minus
    have heq : (a + b) + (a - b) = 2 * a := by ring
    rwa [heq] at hsum
  have h2b : (p : ℤ) ^ k ∣ 2 * b := by
    have hdiff := dvd_sub hab_plus hab_minus
    have heq : (a + b) - (a - b) = 2 * b := by ring
    rwa [heq] at hdiff
  have hcop : IsCoprime ((p : ℤ) ^ k) 2 := by
    have hcop_nat : Nat.Coprime (p ^ k) 2 :=
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2).pow_left k
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hcop_nat
  exact ⟨hcop.dvd_of_dvd_mul_left h2a, hcop.dvd_of_dvd_mul_left h2b, hc,
    fun r _ _ ↦ hndvd_all r⟩

/-! ### Discriminant invariance and single infinite branch (Lemma 3.4, Proposition 3.5) -/

/-- **Lemma 3.4 (non-divisibility form)**: if $a \equiv a_0 \pmod{p}$,
$b \equiv b_0 \pmod{p}$, and $c \equiv c_0 \pmod{p}$, then $p \nmid b^2 - 4ac$ if and only if
$p \nmid b_0^2 - 4a_0 c_0$. -/
theorem lemma_3_4_not_dvd_discrim_iff (p : ℕ) {a b c a₀ b₀ c₀ : ℤ}
    (ha : a ≡ a₀ [ZMOD (p : ℤ)]) (hb : b ≡ b₀ [ZMOD (p : ℤ)]) (hc : c ≡ c₀ [ZMOD (p : ℤ)]) :
    ¬ ((p : ℤ) ∣ (b ^ 2 - 4 * a * c)) ↔ ¬ ((p : ℤ) ∣ (b₀ ^ 2 - 4 * a₀ * c₀)) := by
  have hmod : b ^ 2 - 4 * a * c ≡ b₀ ^ 2 - 4 * a₀ * c₀ [ZMOD (p : ℤ)] :=
    (hb.pow 2).sub (((Int.ModEq.refl 4).mul ha).mul hc)
  exact not_congr (Int.ModEq.dvd_iff hmod)

/-- **Lemma 3.4**: for a prime $p$ and nonzero discriminants $D = b^2 - 4ac$
and $D_0 = b_0^2 - 4a_0 c_0$ with $a \equiv a_0 \pmod{p}$, $b \equiv b_0 \pmod{p}$, and
$c \equiv c_0 \pmod{p}$, we have $v_p(D) = 0$ if and only if $v_p(D_0) = 0$. -/
theorem lemma_3_4_discrim_val_zero {p : ℕ} [Fact p.Prime] {a b c a₀ b₀ c₀ : ℤ}
    (ha : a ≡ a₀ [ZMOD (p : ℤ)]) (hb : b ≡ b₀ [ZMOD (p : ℤ)]) (hc : c ≡ c₀ [ZMOD (p : ℤ)])
    (hD : b ^ 2 - 4 * a * c ≠ 0) (hD₀ : b₀ ^ 2 - 4 * a₀ * c₀ ≠ 0) :
    padicValInt p (b ^ 2 - 4 * a * c) = 0 ↔ padicValInt p (b₀ ^ 2 - 4 * a₀ * c₀) = 0 := by
  rw [padicValInt_eq_zero_iff_not_dvd hD, padicValInt_eq_zero_iff_not_dvd hD₀]
  exact lemma_3_4_not_dvd_discrim_iff p ha hb hc

private lemma exists_padicInt_root_of_dvd_leading {p : ℕ} [hp : Fact p.Prime]
    {a b : ℤ} (c : ℤ) (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b)) :
    ∃ ξ : ℤ_[p], Polynomial.aeval ξ (quadPoly a b c) = 0 := by
  let Q := quadPoly a b c
  let x₀ : ℤ := -c * b ^ (p - 2)
  have hflt : (p : ℤ) ∣ b ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hb0 : (b : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [ZMod.pow_card_sub_one_eq_one hb0, sub_self]
  have hdvd_eval : (p : ℤ) ^ 1 ∣ Q.eval x₀ := by
    rw [pow_one]
    have hdecomp : Q.eval x₀ = a * x₀ ^ 2 - c * (b ^ (p - 1) - 1) := by
      have hp1 : p - 2 + 1 = p - 1 := by
        have := hp.out.two_le
        omega
      dsimp only [Q, x₀]
      rw [quadPoly_eval]
      calc
        a * (-c * b ^ (p - 2)) ^ 2 + b * (-c * b ^ (p - 2)) + c
            = a * (-c * b ^ (p - 2)) ^ 2 - c * (b ^ (p - 2 + 1) - 1) := by
              rw [pow_succ']
              ring
        _ = a * (-c * b ^ (p - 2)) ^ 2 - c * (b ^ (p - 1) - 1) := by rw [hp1]
    rw [hdecomp]
    exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hflt _)
  have hndvd_deriv : ¬ ((p : ℤ) ∣ Q.derivative.eval x₀) := by
    dsimp only [Q]
    rw [quadPoly_derivative]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    intro hdvd
    have h2ax : (p : ℤ) ∣ 2 * a * x₀ :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) x₀
    exact hb ((Int.dvd_add_right h2ax).mp hdvd)
  have hderiv_ne : Q.derivative.eval x₀ ≠ 0 := fun h0 ↦ hndvd_deriv (h0 ▸ dvd_zero _)
  have hderiv_val : padicValInt p (Q.derivative.eval x₀) = 0 :=
    (padicValInt_eq_zero_iff_not_dvd hderiv_ne).mpr hndvd_deriv
  rcases hensels_lemma_int_poly Q x₀ 1 0 hdvd_eval hderiv_ne hderiv_val (by decide) with
    ⟨ξ, ⟨hξ, -, -⟩, -⟩
  exact ⟨ξ, hξ⟩

/-- When $p$ is an odd prime with $p \mid a$ and $p \nmid b$, the discriminant $D = b^2 - 4ac$ is
a unit square in $\mathbb{Z}_p$ (`IsSquare (D : ℤ_[p])`). -/
theorem discrim_isSquare_padicInt_of_dvd_leading {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a b : ℤ} (c : ℤ) (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b)) :
    IsSquare (((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p])) := by
  let D : ℤ := b ^ 2 - 4 * a * c
  have ha0 : a ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr ha
  have hndvd_b2 : ¬ ((p : ℤ) ∣ b ^ 2 - 4 * 0 * c) := by
    rw [mul_zero, zero_mul, sub_zero, sq]
    intro hdvd
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp hdvd with h | h <;> exact hb h
  have hndvd_D : ¬ ((p : ℤ) ∣ D) :=
    (lemma_3_4_not_dvd_discrim_iff p ha0 (Int.ModEq.refl b) (Int.ModEq.refl c)).mpr hndvd_b2
  have hD_ne : D ≠ 0 := fun h0 ↦ hndvd_D (h0 ▸ dvd_zero _)
  have hval0 : padicValInt p D = 0 := (padicValInt_eq_zero_iff_not_dvd hD_ne).mpr hndvd_D
  have hres : IsQuadResMod p (D / (p : ℤ) ^ padicValInt p D) := by
    rw [hval0, pow_zero, Int.ediv_one]
    refine isQuadResMod_iff.mpr ⟨b, Int.modEq_iff_dvd.mpr ?_⟩
    refine ⟨-(4 * (a / (p : ℤ)) * c), ?_⟩
    have hpa : (p : ℤ) * (a / (p : ℤ)) = a := Int.mul_ediv_cancel' ha
    dsimp only [D]
    linear_combination 4 * c * hpa
  obtain ⟨δ, hδ⟩ := (isSquare_intCast_padicInt_iff_div hp2 hD_ne).mpr ⟨hval0 ▸ Even.zero, hres⟩
  exact ⟨δ, by rw [← sq, hδ]⟩

private lemma unique_padicInt_root_of_dvd_leading {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a b : ℤ} (c : ℤ) (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b))
    {α₁ α₂ : ℤ_[p]} (hα₁ : Polynomial.aeval α₁ (quadPoly a b c) = 0)
    (hα₂ : Polynomial.aeval α₂ (quadPoly a b c) = 0) :
    α₁ = α₂ := by
  by_contra hne
  rw [quadPoly_aeval] at hα₁ hα₂
  have hprod : ((2 : ℤ_[p]) * (a : ℤ_[p]) * (α₁ + α₂) + (2 : ℤ_[p]) * (b : ℤ_[p])) *
      (α₁ - α₂) = 0 := by
    linear_combination 2 * (hα₁ - hα₂)
  have hlin : (2 : ℤ_[p]) * (a : ℤ_[p]) * (α₁ + α₂) + (2 : ℤ_[p]) * (b : ℤ_[p]) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
  rcases ha with ⟨a', ha'⟩
  have hdvd_2b : (p : ℤ_[p]) ^ 1 ∣ ((2 * b : ℤ) : ℤ_[p]) := by
    refine ⟨-(2 : ℤ_[p]) * (a' : ℤ_[p]) * (α₁ + α₂), ?_⟩
    have ha_cast : (a : ℤ_[p]) = (p : ℤ_[p]) * (a' : ℤ_[p]) := by exact_mod_cast ha'
    rw [pow_one, Int.cast_mul, Int.cast_ofNat]
    linear_combination hlin - 2 * ha_cast * (α₁ + α₂)
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at hdvd_2b
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp hdvd_2b with h2 | hb_dvd
  · have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h2
    have hge := hp.out.two_le
    omega
  · exact hb hb_dvd

/-- **Proposition 3.5**: for an odd prime $p$ and
$f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$, if $p \mid a$ and $p \nmid b$, then the $p$-adic
valuation tree of $f$ is infinite with a unique infinite branch. -/
theorem proposition_3_5_one_infinite_branch {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b : ℤ} (c : ℤ) (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b)) :
    IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
      ∃! br : ℕ → ℤ, InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br := by
  let Q := quadPoly a b c
  obtain ⟨ξ, hξ⟩ := exists_padicInt_root_of_dvd_leading c ha hb
  have huniq_root : ∃! α : ℤ_[p], Polynomial.aeval α Q = 0 :=
    ⟨ξ, hξ, fun α hα ↦ unique_padicInt_root_of_dvd_leading hp c ha hb hα hξ⟩
  have huniq_br : ∃! br : ℕ → ℤ, InfiniteBranch (fun n ↦ Q.eval n) p br :=
    (exists_unique_infiniteBranch_iff_exists_unique_root Q).mpr huniq_root
  rcases huniq_br with ⟨br, hbr, hbr_uniq⟩
  exact ⟨isInfiniteTree_iff_nonempty_infiniteBranch.mpr ⟨⟨br, hbr⟩⟩, br, hbr, hbr_uniq⟩

/-! ### Level-by-level vertex structure when $p \mid a$ and $p \nmid b$ (Corollary 3.6) -/

private lemma pow_dvd_eval_of_mem_nonterminalIntVertices {p : ℕ} [hp : Fact p.Prime] (Q : ℤ[X])
    {m : ℕ} {r : ℤ} (hr : r ∈ Padic.nonterminalIntVertices (fun n ↦ Q.eval n) p m) :
    (p : ℤ) ^ m ∣ Q.eval r := by
  by_contra hndvd
  have hne : Q.eval r ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have hlt : padicValInt p (Q.eval r) < m := lt_of_not_ge fun hge ↦
    hndvd ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one m (Q.eval r)).mpr (Or.inr hge))
  exact (Padic.mem_nonterminalIntVertices_iff.mp hr).2
    (Padic.isIntTerminalClass_of_padicValInt_lt hp.out hne hlt
      fun _ hx ↦ poly_eval_modEq Q hx)

private lemma level_structure_aux {p : ℕ} [hp : Fact p.Prime] {a b c : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b))
    {br : ℕ → ℤ} (hbr : InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br) :
    ∀ k : ℕ,
      (∀ r ∈ Padic.intTreeVertices (fun n ↦ (quadPoly a b c).eval n) p (k + 1), r ≠ br (k + 1) →
        ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ (k + 1)] →
          (quadPoly a b c).eval x ≠ 0 ∧ padicValInt p ((quadPoly a b c).eval x) = k) ∧
      (∀ r ∈ Padic.nonterminalIntVertices (fun n ↦ (quadPoly a b c).eval n) p (k + 1),
        r = br (k + 1)) := by
  let f : ℤ → ℤ := fun n ↦ (quadPoly a b c).eval n
  have hbr_dvd : ∀ m : ℕ, (p : ℤ) ^ m ∣ f (br m) := fun m ↦
    pow_dvd_eval_of_mem_nonterminalIntVertices (quadPoly a b c) ((infiniteBranch_iff.mp hbr).1 m)
  have hstep_other : ∀ {k : ℕ} {r : ℤ},
      r ∈ Padic.intTreeVertices f p (k + 1) → r ≠ br (k + 1) →
      ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ (k + 1)] →
      f x ≠ 0 ∧ padicValInt p (f x) = k := by
    intro k
    induction k with
    | zero =>
      intro r hr_mem hr_ne x hx
      have hp1 : 1 ≤ p := hp.out.one_lt.le
      have hr0 : 0 ≤ r := Padic.nonneg_of_mem_intTreeVertices hr_mem
      have hrp : r < (p : ℤ) := by simpa using Padic.lt_of_mem_intTreeVertices hp1 hr_mem
      have hbr1_mem := (Padic.mem_nonterminalIntVertices_iff.mp
        ((infiniteBranch_iff.mp hbr).1 1)).1
      have hbr1_0 : 0 ≤ br 1 := Padic.nonneg_of_mem_intTreeVertices hbr1_mem
      have hbr1_p : br 1 < (p : ℤ) := by
        simpa using Padic.lt_of_mem_intTreeVertices hp1 hbr1_mem
      have hndvd_sub : ¬ ((p : ℤ) ∣ r - br 1) :=
        not_dvd_sub_of_bounds_of_ne hr0 hrp hbr1_0 hbr1_p hr_ne
      have hmod_fx : f x ≡ f r [ZMOD (p : ℤ)] := by
        have h1 := poly_eval_modEq (quadPoly a b c) hx
        simpa only [zero_add, pow_one] using h1
      have hndvd_fx : ¬ ((p : ℤ) ∣ f x) := by
        intro hdvd_fx
        have hdvd_fr : (p : ℤ) ∣ f r := (Int.ModEq.dvd_iff hmod_fx).mp hdvd_fx
        have hdvd_fbr : (p : ℤ) ∣ f (br 1) := by simpa using hbr_dvd 1
        have hdiff : f r - f (br 1) = a * (r ^ 2 - (br 1) ^ 2) + b * (r - br 1) := by
          dsimp only [f]
          simp only [quadPoly_eval]
          ring
        have hdvd_diff : (p : ℤ) ∣ f r - f (br 1) := dvd_sub hdvd_fr hdvd_fbr
        rw [hdiff] at hdvd_diff
        have hdvd_a : (p : ℤ) ∣ a * (r ^ 2 - (br 1) ^ 2) := dvd_mul_of_dvd_left ha _
        have hdvd_bd : (p : ℤ) ∣ b * (r - br 1) := (Int.dvd_add_right hdvd_a).mp hdvd_diff
        rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp hdvd_bd with hb_dvd | hd_dvd
        · exact hb hb_dvd
        · exact hndvd_sub hd_dvd
      have hfx_ne : f x ≠ 0 := fun h0 ↦ hndvd_fx (h0 ▸ dvd_zero _)
      exact ⟨hfx_ne, (padicValInt_eq_zero_iff_not_dvd hfx_ne).mpr hndvd_fx⟩
    | succ k ih =>
      have huniq_prev : ∀ u ∈ Padic.nonterminalIntVertices f p (k + 1), u = br (k + 1) := by
        intro u hu
        by_contra hne
        rcases Padic.mem_nonterminalIntVertices_iff.mp hu with ⟨hu_mem, hu_nt⟩
        exact hu_nt (Padic.isIntTerminalClass_iff.mpr ⟨k, ih hu_mem hne⟩)
      intro r hr_mem hr_ne x hx
      rw [Padic.intTreeVertices_succ] at hr_mem
      rcases hr_mem with ⟨u, hu_mem, hu_nt, j, hj, rfl⟩
      have hu_eq : u = br (k + 1) :=
        huniq_prev u (Padic.mem_nonterminalIntVertices_iff.mpr ⟨hu_mem, hu_nt⟩)
      subst hu_eq
      rcases infiniteBranch_step hbr (k + 1) with ⟨j₀, hj₀, hbr_step⟩
      let d : ℤ := (j : ℤ) - (j₀ : ℤ)
      have hj_ne : (j : ℤ) ≠ (j₀ : ℤ) := fun heq ↦
        hr_ne (by rw [hbr_step, heq])
      have hndvd_d : ¬ ((p : ℤ) ∣ d) :=
        not_dvd_sub_of_bounds_of_ne (by positivity) (by exact_mod_cast hj)
          (by positivity) (by exact_mod_cast hj₀) hj_ne
      have hr_shift : br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1) =
          br (k + 2) + d * (p : ℤ) ^ (k + 1) := by
        dsimp only [d]
        rw [hbr_step]
        ring
      have hdiff : f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1)) - f (br (k + 2)) =
          (p : ℤ) ^ (k + 1) *
            (2 * a * br (k + 2) * d + a * d ^ 2 * (p : ℤ) ^ (k + 1) + b * d) := by
        rw [hr_shift]
        exact quadPoly_eval_add_pow_sub a b c (br (k + 2)) d p (k + 1)
      have hdvd_fbr2 : (p : ℤ) ^ (k + 2) ∣ f (br (k + 2)) := hbr_dvd (k + 2)
      have hdvd_fbr1 : (p : ℤ) ^ (k + 1) ∣ f (br (k + 2)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ (k + 1))) hdvd_fbr2
      have hdvd_fr1 : (p : ℤ) ^ (k + 1) ∣
          f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1)) := by
        have hdvd_diff1 : (p : ℤ) ^ (k + 1) ∣
            f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1)) - f (br (k + 2)) := by
          rw [hdiff]
          exact dvd_mul_right _ _
        have hsum := dvd_add hdvd_diff1 hdvd_fbr1
        simpa using hsum
      have hmod_fx2 : f x ≡ f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1))
          [ZMOD (p : ℤ) ^ (k + 2)] := poly_eval_modEq (quadPoly a b c) hx
      have hmod_fx1 : f x ≡ f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1))
          [ZMOD (p : ℤ) ^ (k + 1)] :=
        hmod_fx2.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_succ (k + 1)))
      have hdvd_fx1 : (p : ℤ) ^ (k + 1) ∣ f x :=
        (Int.ModEq.dvd_iff hmod_fx1.symm).mp hdvd_fr1
      have hndvd_fx2 : ¬ ((p : ℤ) ^ (k + 2) ∣ f x) := by
        intro hdvd_fx2
        have hdvd_fr2 : (p : ℤ) ^ (k + 2) ∣
            f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1)) :=
          (Int.ModEq.dvd_iff hmod_fx2).mp hdvd_fx2
        have hdvd_diff2 : (p : ℤ) ^ (k + 2) ∣
            f (br (k + 1) + (j : ℤ) * (p : ℤ) ^ (k + 1)) - f (br (k + 2)) :=
          dvd_sub hdvd_fr2 hdvd_fbr2
        rw [hdiff, pow_succ] at hdvd_diff2
        have hpk1_ne : (p : ℤ) ^ (k + 1) ≠ 0 :=
          pow_ne_zero (k + 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hdvd_inner : (p : ℤ) ∣
            2 * a * br (k + 2) * d + a * d ^ 2 * (p : ℤ) ^ (k + 1) + b * d :=
          (mul_dvd_mul_iff_left hpk1_ne).mp hdvd_diff2
        have hdvd_first : (p : ℤ) ∣
            2 * a * br (k + 2) * d + a * d ^ 2 * (p : ℤ) ^ (k + 1) :=
          dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) _) _)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)
        have hdvd_bd : (p : ℤ) ∣ b * d := (Int.dvd_add_right hdvd_first).mp hdvd_inner
        rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp hdvd_bd with hb_dvd | hd_dvd
        · exact hb hb_dvd
        · exact hndvd_d hd_dvd
      have hfx_ne : f x ≠ 0 := fun h0 ↦ hndvd_fx2 (h0 ▸ dvd_zero _)
      exact ⟨hfx_ne, (padicValInt_eq_iff_pow_dvd hfx_ne (k + 1)).mpr ⟨hdvd_fx1, hndvd_fx2⟩⟩
  intro k
  refine ⟨@hstep_other k, fun r hr ↦ ?_⟩
  by_contra hne
  rcases Padic.mem_nonterminalIntVertices_iff.mp hr with ⟨hr_mem, hr_nt⟩
  exact hr_nt (Padic.isIntTerminalClass_iff.mpr ⟨k, @hstep_other k r hr_mem hne⟩)

/-- **Corollary 3.6**: for an odd prime $p$ and $f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$ with
$p \mid a$ and $p \nmid b$, at every level $m \ge 1$ there is a unique nonterminal vertex $r_m$
(satisfying $f(x) = 0$ or $v_p(f(x)) \ge m$ for all $x \equiv r_m \pmod{p^m}$), and every other
level-$m$ vertex $r \neq r_m$ is terminal with constant valuation $m - 1$. -/
theorem corollary_3_6_level_structure {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a b : ℤ} (c : ℤ)
    (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r_m ∈ Padic.nonterminalIntVertices (fun n ↦ (quadPoly a b c).eval n) p m,
      (∀ r ∈ Padic.nonterminalIntVertices (fun n ↦ (quadPoly a b c).eval n) p m, r = r_m) ∧
      (∀ x : ℤ, x ≡ r_m [ZMOD (p : ℤ) ^ m] →
        (quadPoly a b c).eval x = 0 ∨ m ≤ padicValInt p ((quadPoly a b c).eval x)) ∧
      (∀ r ∈ Padic.intTreeVertices (fun n ↦ (quadPoly a b c).eval n) p m, r ≠ r_m →
        Padic.IsIntTerminalClass (fun n ↦ (quadPoly a b c).eval n) p m r ∧
          ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ m] →
            (quadPoly a b c).eval x ≠ 0 ∧ padicValInt p ((quadPoly a b c).eval x) = m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  obtain ⟨-, br, hbr, -⟩ := proposition_3_5_one_infinite_branch hp2 c ha hb
  rcases level_structure_aux ha hb hbr k with ⟨hother, huniq⟩
  refine ⟨br (k + 1), (infiniteBranch_iff.mp hbr).1 (k + 1), huniq, fun x hx ↦ ?_,
    fun r hr hne ↦ ⟨Padic.isIntTerminalClass_iff.mpr ⟨k, hother r hr hne⟩, hother r hr hne⟩⟩
  have hdvd_br : (p : ℤ) ^ (k + 1) ∣ (quadPoly a b c).eval (br (k + 1)) :=
    pow_dvd_eval_of_mem_nonterminalIntVertices (quadPoly a b c)
      ((infiniteBranch_iff.mp hbr).1 (k + 1))
  have hmod : (quadPoly a b c).eval x ≡ (quadPoly a b c).eval (br (k + 1))
      [ZMOD (p : ℤ) ^ (k + 1)] := poly_eval_modEq (quadPoly a b c) hx
  have hdvd_x : (p : ℤ) ^ (k + 1) ∣ (quadPoly a b c).eval x :=
    (Int.ModEq.dvd_iff hmod.symm).mp hdvd_br
  exact (padicValInt_dvd_iff_of_ne_one hp.out.ne_one (k + 1) ((quadPoly a b c).eval x)).mp hdvd_x

end Papers.arxiv_2309_16637
