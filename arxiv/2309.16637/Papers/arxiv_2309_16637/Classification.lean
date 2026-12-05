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

public import Papers.arxiv_2309_16637.CoprimeLeading
public import Papers.arxiv_2309_16637.DivisibleLeading

import PaperLib.NumberTheory.Padics.ValuationTree
import Mathlib.Data.Int.GCD

/-!
# Complete Classification of $p$-Adic Valuation Trees for Quadratic Polynomials

Formalizes the main classification theorems (Theorems 1.1 and 1.2) and the Appendix examples
(Figures 1--5) of `arXiv:2309.16637v1` (`main.tex`), proved under
standard Lean axioms.

## Main declarations

- `quadPoly_eval_common_pow`, `padicValInt_quadPoly_common_pow`: reduction of quadratic
  polynomials whose coefficients share a common prime power $p^k$ to the primitive case
  $p \nmid \gcd(a, b, c)$.
- `theorem_1_1_summary`: complete classification (Theorem 1.1) of
  the $p$-adic valuation tree of $f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$ for an odd prime $p$
  with $p \nmid \gcd(a, b, c)$ into dot trees of valuation $0$ ($p \mid a, p \mid b$), trees with
  a unique infinite branch ($p \mid a, p \nmid b$, or $p \nmid a$ with $D = 0$), trees with two
  infinite branches ($p \nmid a$, $D \neq 0$, $v_p(D)$ even, $\Delta$ a quadratic residue mod $p$),
  and finite trees with $\ell = (v_p(D) + 1) / 2$ levels ($p \nmid a$, $D \neq 0$, $v_p(D)$ odd
  or $\Delta$ a quadratic nonresidue mod $p$).
- `theorem_1_2_finite_trees`, `theorem_1_2_level_node_structure`: explicit valuation formula
  (Theorem 1.2) and level-by-level terminal node structure across
  all residue classes modulo $p^m$ ($1 \le m \le \ell$) for every finite-tree quadratic polynomial.
- `example_figure_1_finite_tree`, `example_figure_2_one_infinite_branch`,
  `example_figure_3_two_infinite_branches`, `example_figures_4_5_finite_tree_translation`:
  concrete verified instances for all Appendix examples (Figures 1--5).

## Source correspondence

- `main.tex` (`arXiv:2309.16637v1`):
  - Section 1 common-divisor reduction (line 107): `quadPoly_eval_common_pow`,
    `padicValInt_quadPoly_common_pow`.
  - `\label{theorem:summary}` (Theorem 1.1): `theorem_1_1_summary`.
  - `\label{theorem:FiniteTrees}` (Theorem 1.2) & level-structure corollary (line 178):
    `theorem_1_2_finite_trees`, `theorem_1_2_level_node_structure`.
  - `\label{Example:FirstFiniteTree}` (Figure 1): `example_figure_1_finite_tree`.
  - `\label{Example:OneInfinteBranch}` (Figure 2): `example_figure_2_one_infinite_branch`.
  - `\label{Example:TwoInfinteBranch}` (Figure 3): `example_figure_3_two_infinite_branches`.
  - `\label{Example:FiniteTree}` & `\label{Example:FiniteTreeTranslation}` (Figures 4--5):
    `example_figures_4_5_finite_tree_translation`.
-/

public section

namespace Papers.arxiv_2309_16637

/-! ### Common prime-power reduction -/

/-- Factoring out a common prime power $p^k$ from the coefficients of $a n^2 + b n + c$. -/
theorem quadPoly_eval_common_pow (p k : ℕ) (a' b' c' n : ℤ) :
    (quadPoly ((p : ℤ) ^ k * a') ((p : ℤ) ^ k * b') ((p : ℤ) ^ k * c')).eval n =
      (p : ℤ) ^ k * (quadPoly a' b' c').eval n := by
  simp only [quadPoly_eval]
  ring

private lemma padicValInt_prime_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    padicValInt p ((p : ℤ) ^ k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [pow_succ, padicValInt.mul (pow_ne_zero k hp_ne) hp_ne,
      padicValInt.self hp.out.one_lt, ih]

/-- When $p$ is prime and $f_0(n) = a' n^2 + b' n + c' \neq 0$, multiplying all coefficients by
$p^k$ shifts $v_p(f(n))$ by $k$. -/
theorem padicValInt_quadPoly_common_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ)
    {a' b' c' n : ℤ} (hn : (quadPoly a' b' c').eval n ≠ 0) :
    padicValInt p
        ((quadPoly ((p : ℤ) ^ k * a') ((p : ℤ) ^ k * b') ((p : ℤ) ^ k * c')).eval n) =
      k + padicValInt p ((quadPoly a' b' c').eval n) := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k hp_ne
  rw [quadPoly_eval_common_pow, padicValInt.mul hpk_ne hn, padicValInt_prime_pow k]

/-! ### Main classification theorems (Theorems 1.1 and 1.2) -/

/-- **Theorem 1.1**: complete classification of the $p$-adic valuation
tree of $f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$ for an odd prime $p$ with
$p \nmid \gcd(a, b, c)$. -/
theorem theorem_1_1_summary {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c : ℤ}
    (hgcd : ¬ ((p : ℤ) ∣ Int.gcd a (Int.gcd b c))) :
    (((p : ℤ) ∣ a) → ((p : ℤ) ∣ b) →
      IsDotTree (fun n ↦ (quadPoly a b c).eval n) p 0 ∧
        IsFiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
        treeNumLevels (fun n ↦ (quadPoly a b c).eval n) p = 0) ∧
    (((p : ℤ) ∣ a) → ¬ ((p : ℤ) ∣ b) →
      IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
        ∃! br : ℕ → ℤ, InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br) ∧
    (¬ ((p : ℤ) ∣ a) →
      let D : ℤ := b ^ 2 - 4 * a * c
      (D = 0 →
        IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
          ∃! br : ℕ → ℤ, InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br) ∧
      (∀ Δ : ℤ, D ≠ 0 → D = (p : ℤ) ^ padicValInt p D * Δ →
        Even (padicValInt p D) → IsQuadResMod p Δ →
        IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
          ∃ br₁ br₂ : ℕ → ℤ, br₁ ≠ br₂ ∧
            InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br₁ ∧
            InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br₂ ∧
            ∀ br : ℕ → ℤ, InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br →
              br = br₁ ∨ br = br₂) ∧
      (∀ Δ : ℤ, D ≠ 0 → D = (p : ℤ) ^ padicValInt p D * Δ → ¬ ((p : ℤ) ∣ Δ) →
        Odd (padicValInt p D) ∨ ¬ IsQuadResMod p Δ →
        IsFiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
          treeNumLevels (fun n ↦ (quadPoly a b c).eval n) p = (padicValInt p D + 1) / 2)) := by
  refine ⟨fun ha hb ↦ ?_, fun ha hb ↦ proposition_3_5_one_infinite_branch hp c ha hb, fun ha ↦ ?_⟩
  · have hc : ¬ ((p : ℤ) ∣ c) := fun hc ↦ hgcd <|
      Int.ofNat_dvd_left.mpr (Nat.dvd_gcd (Int.ofNat_dvd_left.mp ha)
        (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hb) (Int.ofNat_dvd_left.mp hc)))
    exact ⟨proposition_3_2_dot_tree_zero ha hb hc,
      isFiniteTree_of_dot_tree_zero ha hb hc,
      treeNumLevels_of_dot_tree_zero ha hb hc⟩
  · refine ⟨fun hD ↦ ?_, fun Δ hD hΔ heven hres ↦ proposition_4_1_part2 hp ha hD hΔ heven hres,
      fun Δ hD hΔ hΔ_ndvd hcase ↦ ?_⟩
    · obtain ⟨hinf, huniq, -⟩ := proposition_4_1_part1 hp ha hD
      exact ⟨hinf, huniq⟩
    · obtain ⟨hfin, hlev, -⟩ := proposition_4_1_part3 hp ha hD hΔ hΔ_ndvd hcase
      exact ⟨hfin, hlev⟩

/-- **Theorem 1.2**: in the finite-tree regime of Theorem 1.1(3)(c)
($p$ odd, $\nu_p(a) = 0$, $D = p^{\nu_p(D)} \Delta \neq 0$ with $p \nmid \Delta$, and $\nu_p(D)$
odd or $\Delta$ a quadratic nonresidue modulo $p$), there exists $S_\ell \in \mathbb{N}$ with
$\nu_p(b / (2a) - S_\ell) \ge \ell = \lceil \nu_p(D) / 2 \rceil$ giving the exact $p$-adic
valuation of $f(n)$ across every residue class modulo $p^m$ ($1 \le m \le \ell$). -/
theorem theorem_1_2_finite_trees {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c Δ : ℤ}
    (ha0 : a ≠ 0) (hva : padicValInt p a = 0) (hD : b ^ 2 - 4 * a * c ≠ 0)
    (hΔ_eq : b ^ 2 - 4 * a * c = (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c) * Δ)
    (hΔ_ndvd : ¬ ((p : ℤ) ∣ Δ))
    (hcase : Odd (padicValInt p (b ^ 2 - 4 * a * c)) ∨ ¬ IsQuadResMod p Δ) :
    let ℓ : ℕ := (padicValInt p (b ^ 2 - 4 * a * c) + 1) / 2
    ∃ S_ℓ : ℕ, S_ℓ < p ^ ℓ ∧
      (p : ℤ) ^ ℓ ∣ b - 2 * a * (S_ℓ : ℤ) ∧
      (p : ℤ_[p]) ^ ℓ ∣ (b : ℤ_[p]) * Ring.inverse (2 * (a : ℤ_[p])) - (S_ℓ : ℤ_[p]) ∧
      ∀ n : ℤ,
        (∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ r : ℤ, 1 ≤ r → r ≤ (p : ℤ) - 1 →
          n ≡ (p : ℤ) ^ (m - 1) * r - (S_ℓ : ℤ) [ZMOD (p : ℤ) ^ m] →
          (quadPoly a b c).eval n ≠ 0 ∧
            padicValInt p ((quadPoly a b c).eval n) = 2 * (m - 1)) ∧
        (n ≡ -(S_ℓ : ℤ) [ZMOD (p : ℤ) ^ ℓ] →
          (quadPoly a b c).eval n ≠ 0 ∧
            padicValInt p ((quadPoly a b c).eval n) = padicValInt p (b ^ 2 - 4 * a * c)) := by
  have ha : ¬ ((p : ℤ) ∣ a) := fun hdvd ↦ by
    have hge : 1 ≤ padicValInt p a :=
      ((padicValInt_dvd_iff 1 a).mp (by simpa using hdvd)).resolve_left ha0
    omega
  intro ℓ
  obtain ⟨_, _, S_ℓ, hS_lt, hdvd_b, hdvd_S, _, _, _, _, _, _⟩ :=
    proposition_4_1_part3 hp ha hD hΔ_eq hΔ_ndvd hcase
  obtain ⟨S_ℓ', hS'_lt, hdvd_b', hvals⟩ :=
    corollary_4_4_finite_tree_valuations hp ha hD hΔ_eq hΔ_ndvd hcase
  have hS_eq : S_ℓ' = S_ℓ := by
    have hmod_S : (S_ℓ' : ℤ) ≡ (S_ℓ : ℤ) [ZMOD (p : ℤ) ^ ℓ] := by
      have hdvd_diff : (p : ℤ) ^ ℓ ∣ 2 * a * ((S_ℓ' : ℤ) - (S_ℓ : ℤ)) := by
        have hid : 2 * a * ((S_ℓ' : ℤ) - (S_ℓ : ℤ)) =
            (b - 2 * a * (S_ℓ : ℤ)) - (b - 2 * a * (S_ℓ' : ℤ)) := by ring
        rw [hid]
        exact dvd_sub hdvd_b hdvd_b'
      have hcop_2a : IsCoprime ((p : ℤ) ^ ℓ) (2 * a) := by
        have hcop_2 : IsCoprime ((p : ℤ) ^ ℓ) 2 := by
          exact_mod_cast Nat.isCoprime_iff_coprime.mpr
            (((Nat.coprime_primes Fact.out Nat.prime_two).mpr hp).pow_left ℓ)
        have hcop_a : IsCoprime ((p : ℤ) ^ ℓ) a :=
          ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Fact.out)).mpr ha).pow_left
        exact hcop_2.mul_right hcop_a
      exact (Int.modEq_iff_dvd.mpr (hcop_2a.dvd_of_dvd_mul_left hdvd_diff)).symm
    rcases Int.modEq_iff_dvd.mp hmod_S with ⟨q, hq⟩
    have hpow_pos : (0 : ℤ) < (p : ℤ) ^ ℓ := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) ℓ
    have hS'_lt' : (S_ℓ' : ℤ) < (p : ℤ) ^ ℓ := by exact_mod_cast hS'_lt
    have hS_lt' : (S_ℓ : ℤ) < (p : ℤ) ^ ℓ := by exact_mod_cast hS_lt
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  subst S_ℓ'
  exact ⟨S_ℓ, hS_lt, hdvd_b, hdvd_S, hvals⟩

/-- Tree-level formulation of Theorem 1.2 (lines 178 of `main.tex`): at each level
$1 \le m \le \ell$, the $p - 1$ residue classes $n \equiv p^{m-1} r - S_\ell \pmod{p^m}$
($1 \le r \le p - 1$) are terminal with valuation $2(m - 1)$, and at the final level $\ell$ the
residue class $n \equiv -S_\ell \pmod{p^\ell}$ is terminal with valuation $\nu_p(D)$. -/
theorem theorem_1_2_level_node_structure {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c Δ : ℤ}
    (ha0 : a ≠ 0) (hva : padicValInt p a = 0) (hD : b ^ 2 - 4 * a * c ≠ 0)
    (hΔ_eq : b ^ 2 - 4 * a * c = (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c) * Δ)
    (hΔ_ndvd : ¬ ((p : ℤ) ∣ Δ))
    (hcase : Odd (padicValInt p (b ^ 2 - 4 * a * c)) ∨ ¬ IsQuadResMod p Δ) :
    let ℓ : ℕ := (padicValInt p (b ^ 2 - 4 * a * c) + 1) / 2
    ∃ S_ℓ : ℕ, S_ℓ < p ^ ℓ ∧ (p : ℤ) ^ ℓ ∣ b - 2 * a * (S_ℓ : ℤ) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ r : ℤ, 1 ≤ r → r ≤ (p : ℤ) - 1 →
        Padic.IsIntTerminalClass (fun n ↦ (quadPoly a b c).eval n) p m
          ((p : ℤ) ^ (m - 1) * r - (S_ℓ : ℤ))) ∧
      Padic.IsIntTerminalClass (fun n ↦ (quadPoly a b c).eval n) p ℓ (-(S_ℓ : ℤ)) := by
  intro ℓ
  obtain ⟨S_ℓ, hS_lt, hdvd_b, _, hvals⟩ :=
    theorem_1_2_finite_trees hp ha0 hva hD hΔ_eq hΔ_ndvd hcase
  refine ⟨S_ℓ, hS_lt, hdvd_b, fun m hm1 hmℓ r hr1 hrp ↦ ?_, ?_⟩
  · exact Padic.isIntTerminalClass_iff.mpr
      ⟨2 * (m - 1), fun n hn ↦ (hvals n).1 m hm1 hmℓ r hr1 hrp hn⟩
  · exact Padic.isIntTerminalClass_iff.mpr
      ⟨padicValInt p (b ^ 2 - 4 * a * c), fun n hn ↦ (hvals n).2 hn⟩

/-! ### Appendix examples (Figures 1--5) -/

/-- **Figure 1**: for $p = 3$ and $f(n) = n^2 + 27$, the
$3$-adic valuation tree is finite with $2$ levels and terminal valuations $0$ on $3q + 1, 3q + 2$,
$2$ on $9q + 3, 9q + 6$, and $3$ on $9q$. -/
theorem example_figure_1_finite_tree :
    let f : ℤ → ℤ := fun n ↦ (quadPoly 1 0 27).eval n
    IsFiniteTree f 3 ∧ treeNumLevels f 3 = 2 ∧
      (∀ q : ℤ, padicValInt 3 (f (3 * q + 1)) = 0 ∧ padicValInt 3 (f (3 * q + 2)) = 0) ∧
      (∀ q : ℤ, padicValInt 3 (f (9 * q + 3)) = 2 ∧ padicValInt 3 (f (9 * q + 6)) = 2 ∧
        padicValInt 3 (f (9 * q)) = 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro f
  have hD : (0 : ℤ) ^ 2 - 4 * 1 * 27 ≠ 0 := by decide
  have hvalD : padicValInt 3 ((0 : ℤ) ^ 2 - 4 * 1 * 27) = 3 := by
    have h1 : (0 : ℤ) ^ 2 - 4 * 1 * 27 = -((3 : ℤ) ^ 3 * 4) := by decide
    have hpk : padicValInt 3 ((3 : ℤ) ^ 3) = 3 := padicValInt_prime_pow (p := 3) 3
    have h2 : padicValInt 3 ((3 : ℤ) ^ 3 * 4) = 3 := by
      have hne1 : (3 : ℤ) ^ 3 ≠ 0 := by decide
      have hne2 : (4 : ℤ) ≠ 0 := by decide
      rw [padicValInt.mul hne1 hne2, hpk,
        padicValInt.eq_zero_of_not_dvd (by decide), add_zero]
    have hneg : padicValInt 3 (-((3 : ℤ) ^ 3 * 4)) = padicValInt 3 ((3 : ℤ) ^ 3 * 4) := by
      simp [padicValInt]
    rw [h1, hneg, h2]
  have hΔ : (0 : ℤ) ^ 2 - 4 * 1 * 27 =
      (3 : ℤ) ^ padicValInt 3 ((0 : ℤ) ^ 2 - 4 * 1 * 27) * (-4) := by
    rw [hvalD]; decide
  have hodd : Odd (padicValInt 3 ((0 : ℤ) ^ 2 - 4 * 1 * 27)) := by rw [hvalD]; decide
  obtain ⟨hfin, hlev⟩ :=
    ((theorem_1_1_summary (p := 3) (a := 1) (b := 0) (c := 27) (by decide)
      (by decide)).2.2 (by decide)).2.2 (-4) hD hΔ (by decide) (Or.inl hodd)
  rw [hvalD] at hlev
  obtain ⟨S_2, hS_lt, hdvd_b, _, hvals⟩ :=
    theorem_1_2_finite_trees (p := 3) (a := 1) (b := 0) (c := 27) (by decide) (by decide)
      (padicValInt.eq_zero_of_not_dvd (by decide)) hD hΔ (by decide) (Or.inl hodd)
  rw [hvalD] at hS_lt hdvd_b hvals
  norm_num at hS_lt hdvd_b
  have hS0 : S_2 = 0 := by
    rcases hdvd_b with ⟨k, hk⟩
    omega
  subst S_2
  refine ⟨hfin, hlev, fun q ↦ ⟨?_, ?_⟩, fun q ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ((hvals (3 * q + 1)).1 1 le_rfl (by decide) 1 le_rfl (by decide)
      (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2
  · exact ((hvals (3 * q + 2)).1 1 le_rfl (by decide) 2 (by decide) le_rfl
      (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2
  · exact ((hvals (9 * q + 3)).1 2 (by decide) le_rfl 1 le_rfl (by decide)
      (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2
  · exact ((hvals (9 * q + 6)).1 2 (by decide) le_rfl 2 (by decide) le_rfl
      (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2
  · exact ((hvals (9 * q)).2 (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2

/-- **Figure 2**: for $p = 3$ and $f(n) = 12 n^2 + 16 n + 7$,
the $3$-adic valuation tree is infinite with a unique infinite branch. -/
theorem example_figure_2_one_infinite_branch :
    let f : ℤ → ℤ := fun n ↦ (quadPoly 12 16 7).eval n
    IsInfiniteTree f 3 ∧ ∃! br : ℕ → ℤ, InfiniteBranch f 3 br := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (theorem_1_1_summary (p := 3) (a := 12) (b := 16) (c := 7) (by decide)
    (by decide)).2.1 (by decide) (by decide)

/-- **Figure 3**: for $p = 5$ and $f(n) = n^2 + 1$, the
$5$-adic valuation tree is infinite with two distinct infinite branches. -/
theorem example_figure_3_two_infinite_branches :
    let f : ℤ → ℤ := fun n ↦ (quadPoly 1 0 1).eval n
    IsInfiniteTree f 5 ∧ ∃ br₁ br₂ : ℕ → ℤ, br₁ ≠ br₂ ∧
      InfiniteBranch f 5 br₁ ∧ InfiniteBranch f 5 br₂ ∧
      ∀ br : ℕ → ℤ, InfiniteBranch f 5 br → br = br₁ ∨ br = br₂ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hD : (0 : ℤ) ^ 2 - 4 * 1 * 1 ≠ 0 := by decide
  have hvalD : padicValInt 5 ((0 : ℤ) ^ 2 - 4 * 1 * 1) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by decide)
  have hΔ : (0 : ℤ) ^ 2 - 4 * 1 * 1 =
      (5 : ℤ) ^ padicValInt 5 ((0 : ℤ) ^ 2 - 4 * 1 * 1) * (-4) := by
    rw [hvalD]; decide
  have hres : IsQuadResMod 5 (-4) := isQuadResMod_iff.mpr ⟨1, by decide⟩
  exact ((theorem_1_1_summary (p := 5) (a := 1) (b := 0) (c := 1) (by decide)
    (by decide)).2.2 (by decide)).2.1 (-4) hD hΔ (hvalD ▸ Even.zero) hres

/-- **Figures 4 and 5** (`\label{Example:FiniteTree}` and
`\label{Example:FiniteTreeTranslation}`): for $p = 3$ and $f(n) = 4 n^2 + 160 n - 587$,
$D = 3^7 \cdot 16$, the tree is finite with $4$ levels, the translated polynomial at $S_4 = 20$
is $f(n - 20) = 4 n^2 - 2187$, and the terminal valuations on $81q + 7, 81q + 34, 81q + 61$ are
$6, 6, 7$. -/
theorem example_figures_4_5_finite_tree_translation :
    let f : ℤ → ℤ := fun n ↦ (quadPoly 4 160 (-587)).eval n
    IsFiniteTree f 3 ∧ treeNumLevels f 3 = 4 ∧
      (∀ n : ℤ, f (n - 20) = (quadPoly 4 0 (-2187)).eval n) ∧
      (∀ q : ℤ, padicValInt 3 (f (81 * q + 7)) = 6 ∧ padicValInt 3 (f (81 * q + 34)) = 6 ∧
        padicValInt 3 (f (81 * q + 61)) = 7) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro f
  have hD : (160 : ℤ) ^ 2 - 4 * 4 * (-587) ≠ 0 := by decide
  have hvalD : padicValInt 3 ((160 : ℤ) ^ 2 - 4 * 4 * (-587)) = 7 := by
    have h1 : (160 : ℤ) ^ 2 - 4 * 4 * (-587) = (3 : ℤ) ^ 7 * 16 := by decide
    have hne1 : (3 : ℤ) ^ 7 ≠ 0 := by decide
    have hne2 : (16 : ℤ) ≠ 0 := by decide
    have hpk : padicValInt 3 ((3 : ℤ) ^ 7) = 7 := padicValInt_prime_pow (p := 3) 7
    rw [h1, padicValInt.mul hne1 hne2, hpk,
      padicValInt.eq_zero_of_not_dvd (by decide), add_zero]
  have hΔ : (160 : ℤ) ^ 2 - 4 * 4 * (-587) =
      (3 : ℤ) ^ padicValInt 3 ((160 : ℤ) ^ 2 - 4 * 4 * (-587)) * 16 := by
    rw [hvalD]; decide
  have hodd : Odd (padicValInt 3 ((160 : ℤ) ^ 2 - 4 * 4 * (-587))) := by rw [hvalD]; decide
  obtain ⟨hfin, hlev⟩ :=
    ((theorem_1_1_summary (p := 3) (a := 4) (b := 160) (c := -587) (by decide)
      (by decide)).2.2 (by decide)).2.2 16 hD hΔ (by decide) (Or.inl hodd)
  rw [hvalD] at hlev
  obtain ⟨S_4, hS_lt, hdvd_b, _, hvals⟩ :=
    theorem_1_2_finite_trees (p := 3) (a := 4) (b := 160) (c := -587) (by decide) (by decide)
      (padicValInt.eq_zero_of_not_dvd (by decide)) hD hΔ (by decide) (Or.inl hodd)
  rw [hvalD] at hS_lt hdvd_b hvals
  norm_num at hS_lt hdvd_b
  have hS20 : S_4 = 20 := by
    rcases hdvd_b with ⟨k, hk⟩
    omega
  subst S_4
  refine ⟨hfin, hlev, fun n ↦ ?_, fun q ↦ ⟨?_, ?_, ?_⟩⟩
  · dsimp only [f]
    simp only [quadPoly_eval]
    ring
  · exact ((hvals (81 * q + 7)).1 4 (by decide) le_rfl 1 le_rfl (by decide)
      (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2
  · exact ((hvals (81 * q + 34)).1 4 (by decide) le_rfl 2 (by decide) le_rfl
      (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)).2
  · exact ((hvals (81 * q + 61)).2 (Int.modEq_iff_dvd.mpr ⟨-q - 1, by ring⟩)).2

end Papers.arxiv_2309_16637
