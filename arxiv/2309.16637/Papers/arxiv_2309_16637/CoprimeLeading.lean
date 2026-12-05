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

import PaperLib.NumberTheory.Padics.ValuationTree
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-Adic Valuation Trees of Quadratic Polynomials with $p \nmid a$

Formalizes Section 4 of `arXiv:2309.16637v1` (`main.tex`,
lines 400–620), proved under standard Lean axioms.

## Main declarations

- `proposition_4_1_part1`: when $p$ is odd, $p \nmid a$, and $D = b^2 - 4ac = 0$, the $p$-adic
  valuation tree of $a n^2 + b n + c$ is infinite with a unique infinite branch corresponding to
  the root $\alpha \in \mathbb{Z}_p$ satisfying $2 a \alpha + b = 0$.
- `proposition_4_1_part2`: when $p$ is odd, $p \nmid a$, $D = p^{\nu_p(D)} \Delta \neq 0$,
  $\nu_p(D)$ is even, and $\Delta$ is a quadratic residue modulo $p$, the tree is infinite with
  exactly two infinite branches.
- `proposition_4_1_part3`: when $p$ is odd, $p \nmid a$, $D = p^{\nu_p(D)} \Delta \neq 0$ with
  $p \nmid \Delta$, and either $\nu_p(D)$ is odd or $\Delta$ is a quadratic non-residue modulo $p$,
  the tree is finite with $\ell = (\nu_p(D) + 1) / 2$ levels, and shifting by the $\ell$-digit
  truncation $S_\ell$ of $b / (2a)$ aligns all nonterminal vertices at $0 \bmod p^j$ ($j < \ell$)
  with explicit valuations $2(m - 1)$ off $0 \bmod p^m$ and $\nu_p(D)$ at $0 \bmod p^\ell$.
- `remark_4_2_infinite_tree_discrim`: converse criterion that an infinite tree for $p \nmid a$
  forces $D = 0$ or ($\nu_p(D)$ even and $D / p^{\nu_p(D)}$ a quadratic residue modulo $p$).
- `lemma_4_3_counterexample`, `lemma_4_3_shifted_quotient`, `lemma_4_3_terminal_iff`: concrete
  counterexample to the unshifted quotient formula in `\label{lemma:translation}` and exact
  shifted-quotient and terminal-class equivalence laws under $g(n) = f(n - s)$.
- `corollary_4_4_finite_tree_valuations`: explicit valuation formula on residue classes modulo
  $p^m$ and $p^\ell$ for the untranslated quadratic polynomial in the finite-tree regime.
- `corollary_4_5_discrim_zero_levels`: levelwise description when $p \nmid a$ and $D = 0$, showing
  a unique nonterminal vertex $r_m$ at each level $m \ge 1$ with valuation $\ge 2m$ (or $\infty$)
  while all other level-$m$ vertices are terminal with valuation $2(m - 1)$.

## Source correspondence

- `main.tex` (Section 4, `arXiv:2309.16637v1`):
  - `\label{Theorem:FiniteTrees}` (Proposition 4.1(1)–(3)): `proposition_4_1_part1`,
    `proposition_4_1_part2`, `proposition_4_1_part3`.
  - Remark 4.2: `remark_4_2_infinite_tree_discrim`.
  - `\label{lemma:translation}` (Lemma 4.3): `lemma_4_3_counterexample`,
    `lemma_4_3_shifted_quotient`, `lemma_4_3_terminal_iff`.
  - `\label{corollary:translation}` (Corollary 4.4): `corollary_4_4_finite_tree_valuations`.
  - Corollary 4.5: `corollary_4_5_discrim_zero_levels`.

## Formalization Notes

- `\label{lemma:translation}` (Lemma 4.3, `arXiv:2309.16637v1`): the displayed identity keeps the
  same quotient $q$ on both sides, which fails when $r + s \ge p^m$ (`lemma_4_3_counterexample`);
  `lemma_4_3_shifted_quotient` shifts $q$ by $\lfloor (r + s) / p^m \rfloor$, and
  `lemma_4_3_terminal_iff` records the exact congruence-class invariance used in Corollary 4.4.
-/

public section

namespace Papers.arxiv_2309_16637

open scoped Polynomial

/-! ### Arithmetic and $p$-adic valuation helpers -/

private lemma intPrime_of_fact {p : ℕ} [hp : Fact p.Prime] : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp hp.out

private lemma not_dvd_two_mul_of_odd_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {x : ℤ}
    (hx : ¬ ((p : ℤ) ∣ x)) : ¬ ((p : ℤ) ∣ 2 * x) := by
  intro hdvd
  rcases intPrime_of_fact.dvd_mul.mp hdvd with h2 | hx'
  · have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h2; have := hp.out.two_le; omega
  · exact hx hx'

private lemma not_dvd_four_mul_of_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ℤ}
    (hx : ¬ ((p : ℤ) ∣ x)) : ¬ ((p : ℤ) ∣ 4 * x) := by
  rw [show (4 : ℤ) * x = 2 * (2 * x) by ring]
  exact not_dvd_two_mul_of_odd_prime hp2 (not_dvd_two_mul_of_odd_prime hp2 hx)

private lemma padicValInt_pow (p : ℕ) [Fact p.Prime] (k : ℕ) {z : ℤ} (hz : z ≠ 0) :
    padicValInt p (z ^ k) = k * padicValInt p z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicValInt.mul (pow_ne_zero k hz) hz, ih]; ring

private lemma padicValInt_pow_mul_of_not_dvd {p : ℕ} [hp : Fact p.Prime] (k : ℕ) {z : ℤ}
    (hz : ¬ ((p : ℤ) ∣ z)) :
    (p : ℤ) ^ k * z ≠ 0 ∧ padicValInt p ((p : ℤ) ^ k * z) = k := by
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ dvd_zero _)
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k hp_ne
  refine ⟨mul_ne_zero hpow_ne hz_ne, ?_⟩
  rw [padicValInt.mul hpow_ne hz_ne, padicValInt_pow p k hp_ne,
    padicValInt.self hp.out.one_lt, padicValInt.eq_zero_of_not_dvd hz]; ring

private lemma padicValInt_eq_of_four_mul_eq_sq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a y L : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) (heq : 4 * a * y = L ^ 2) :
    (y = 0 ↔ L = 0) ∧ (y ≠ 0 → padicValInt p y = 2 * padicValInt p L) := by
  have h4a_ndvd : ¬ ((p : ℤ) ∣ 4 * a) := not_dvd_four_mul_of_odd_prime hp2 ha
  have h4a_ne : 4 * a ≠ 0 := fun h0 ↦ h4a_ndvd (h0 ▸ dvd_zero _)
  have hy0 : y = 0 ↔ L = 0 := by rw [← mul_eq_zero_iff_left h4a_ne, heq, sq_eq_zero_iff]
  refine ⟨hy0, fun hy ↦ ?_⟩
  have hL : L ≠ 0 := fun h0 ↦ hy (hy0.mpr h0)
  have hmul := padicValInt.mul (p := p) h4a_ne hy
  rw [heq, padicValInt_pow p 2 hL, padicValInt.eq_zero_of_not_dvd h4a_ndvd, zero_add] at hmul
  exact hmul.symm

private lemma modEq_iff_exists_mul_add (m r x : ℤ) :
    x ≡ r [ZMOD m] ↔ ∃ q : ℤ, x = m * q + r := by
  rw [Int.modEq_iff_dvd]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨-q, by linarith⟩, fun ⟨q, hq⟩ ↦ ⟨-q, by linarith⟩⟩

private lemma exists_pow_decomp_of_lt {p ℓ : ℕ} (hp : 1 < p) {r₀ : ℕ} (hr₀_pos : 0 < r₀)
    (hr₀_lt : r₀ < p ^ ℓ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ ℓ ∧ ∃ (q r : ℤ), 1 ≤ r ∧ r < (p : ℤ) ∧
      (r₀ : ℤ) = (p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let k : ℕ := padicValNat p r₀
  have hdvd : p ^ k ∣ r₀ := by simp [k, Nat.padicValNat_def]
  have hk_lt : k < ℓ :=
    (Nat.pow_lt_pow_iff_right hp).mp (lt_of_le_of_lt (Nat.le_of_dvd hr₀_pos hdvd) hr₀_lt)
  let u : ℕ := r₀ / p ^ k
  have hr₀_eq : r₀ = p ^ k * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_ndvd : ¬ (p ∣ u) := by
    intro hpu
    rcases hpu with ⟨c, hc⟩
    have hsucc : p ^ (k + 1) ∣ r₀ := ⟨c, by rw [hr₀_eq, hc, pow_succ']; ring⟩
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne' hr₀_pos.ne').mp hsucc
    rw [← Nat.padicValNat_def] at hle; omega
  have humod_pos : 1 ≤ u % p := by
    by_contra! h0; exact hu_ndvd (Nat.dvd_of_mod_eq_zero (by omega))
  refine ⟨k + 1, by omega, by omega, ((u / p : ℕ) : ℤ), ((u % p : ℕ) : ℤ),
    by exact_mod_cast humod_pos, by exact_mod_cast Nat.mod_lt u hp_pos, ?_⟩
  rw [Nat.add_sub_cancel]
  have hr₀_cast : (r₀ : ℤ) = (p : ℤ) ^ k * ((p : ℤ) * ((u / p : ℕ) : ℤ) + ((u % p : ℕ) : ℤ)) := by
    exact_mod_cast hr₀_eq.trans (congrArg (p ^ k * ·) (Nat.div_add_mod u p).symm)
  rw [hr₀_cast, pow_succ']; ring

/-! ### Translation invariance and counterexample -/

/-- Concrete counterexample showing that translating an integer polynomial by $s$ does not preserve
`padicValInt` at fixed quotient $q$ when $r + s \ge p^m$. -/
theorem lemma_4_3_counterexample :
    let f : ℤ[X] := quadPoly 0 1 8
    padicValInt 3 (f.eval (3 * 0 + 1)) ≠
      padicValInt 3 (f.eval ((3 * 0 + (1 + 3) % 3) - 3)) := by
  intro f
  have h1 : f.eval (3 * 0 + 1) = (3 : ℤ) ^ 2 * 1 := by simp [f]
  have h2 : f.eval ((3 * 0 + (1 + 3) % 3) - 3) = (3 : ℤ) ^ 1 * 2 := by simp [f]
  have hv1 : padicValInt 3 (f.eval (3 * 0 + 1)) = 2 := by
    rw [h1]; exact (padicValInt_pow_mul_of_not_dvd (p := 3) 2 (by decide)).2
  have hv2 : padicValInt 3 (f.eval ((3 * 0 + (1 + 3) % 3) - 3)) = 1 := by
    rw [h2]; exact (padicValInt_pow_mul_of_not_dvd (p := 3) 1 (by decide)).2
  omega

/-- Exact valuation identity under translation $g(n) = f(n - s)$: the quotient $q$ shifts by
$\lfloor (r + s) / p^m \rfloor$. -/
theorem lemma_4_3_shifted_quotient (f : ℤ[X]) {p : ℕ} (hp : 1 ≤ p) (s q r : ℤ) (m : ℕ) :
    let g : ℤ → ℤ := fun n ↦ f.eval (n - s)
    padicValInt p (f.eval ((p : ℤ) ^ m * q + r)) =
      padicValInt p (g ((p : ℤ) ^ m * (q + (r + s) / (p : ℤ) ^ m) + (r + s) % (p : ℤ) ^ m)) := by
  have _ := hp
  intro g; dsimp only [g]; congr 2
  have hdiv := Int.mul_ediv_add_emod (r + s) ((p : ℤ) ^ m)
  linear_combination -hdiv

/-- Terminal congruence classes at level $m$ for $f$ correspond bijectively via $r \mapsto (r + s)
\bmod p^m$ to terminal congruence classes at level $m$ for $g(n) = f(n - s)$. -/
theorem lemma_4_3_terminal_iff (f : ℤ[X]) {p : ℕ} (hp : 1 ≤ p) (s r : ℤ) (m : ℕ) :
    let g : ℤ → ℤ := fun n ↦ f.eval (n - s)
    Padic.IsIntTerminalClass (fun n ↦ f.eval n) p m r ↔
      Padic.IsIntTerminalClass g p m ((r + s) % (p : ℤ) ^ m) := by
  have _ := hp
  intro g
  rw [Padic.isIntTerminalClass_congr (Int.mod_modEq (r + s) ((p : ℤ) ^ m)),
    Padic.isIntTerminalClass_iff, Padic.isIntTerminalClass_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun y hy ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, fun x hx ↦ ?_⟩⟩
  · have hys : y - s ≡ r [ZMOD (p : ℤ) ^ m] := by
      rw [Int.modEq_iff_dvd] at hy ⊢; rwa [show r - (y - s) = r + s - y by ring]
    exact hv (y - s) hys
  · simpa [g] using hv (x + s) (hx.add_right s)

/-! ### Infinite-branch cases: $D = 0$ and $D$ a nonzero square in $\mathbb{Z}_p$ -/

/-- When $p$ is odd, $p \nmid a$, and $b^2 - 4ac = 0$, the $p$-adic valuation tree of
$a n^2 + b n + c$ is infinite and has a unique infinite branch, corresponding to the unique root
$\alpha \in \mathbb{Z}_p$ satisfying $2 a \alpha + b = 0$. -/
theorem proposition_4_1_part1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c = 0) :
    IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
      (∃! br : ℕ → ℤ, InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br) ∧
      ∀ (br : ℕ → ℤ) (hbr : InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br),
        2 * (a : ℤ_[p]) * (infiniteBranchEquivRoot (quadPoly a b c) ⟨br, hbr⟩ : ℤ_[p]) +
          (b : ℤ_[p]) = 0 := by
  have hroot_uniq : ∃! α : ℤ_[p], Polynomial.aeval α (quadPoly a b c) = 0 := by
    simpa only [quadPoly_aeval] using quadPoly_roots_padicInt_of_discrim_eq_zero hp ha hD
  obtain ⟨br₀, hbr₀, huniq⟩ :=
    (exists_unique_infiniteBranch_iff_exists_unique_root (quadPoly a b c)).mpr hroot_uniq
  refine ⟨isInfiniteTree_iff_nonempty_infiniteBranch.mpr ⟨⟨br₀, hbr₀⟩⟩,
    ⟨br₀, hbr₀, huniq⟩, fun br hbr ↦ ?_⟩
  set α : ℤ_[p] := (infiniteBranchEquivRoot (quadPoly a b c) ⟨br, hbr⟩ : ℤ_[p])
  have hα_eval : (a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p]) = 0 := by
    simpa only [quadPoly_aeval] using (infiniteBranchEquivRoot (quadPoly a b c) ⟨br, hbr⟩).2
  have hid :
      (4 : ℤ_[p]) * (a : ℤ_[p]) * ((a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p])) =
        (2 * (a : ℤ_[p]) * α + (b : ℤ_[p])) ^ 2 - ((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p]) := by
    push_cast; ring
  rw [hα_eval, mul_zero, hD, Int.cast_zero, sub_zero] at hid
  exact sq_eq_zero_iff.mp hid.symm

/-- When $p$ is odd, $p \nmid a$, $D = p^{\nu_p(D)} \Delta \neq 0$, $\nu_p(D)$ is even, and
$\Delta$ is a quadratic residue modulo $p$, the $p$-adic valuation tree of $a n^2 + b n + c$ is
infinite and has exactly two distinct infinite branches. -/
theorem proposition_4_1_part2 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c Δ : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c ≠ 0)
    (hΔ_eq : b ^ 2 - 4 * a * c = (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c) * Δ)
    (heven : Even (padicValInt p (b ^ 2 - 4 * a * c))) (hres : IsQuadResMod p Δ) :
    IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
      ∃ br₁ br₂ : ℕ → ℤ, br₁ ≠ br₂ ∧
        InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br₁ ∧
        InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br₂ ∧
        ∀ br : ℕ → ℤ, InfiniteBranch (fun n ↦ (quadPoly a b c).eval n) p br →
          br = br₁ ∨ br = br₂ := by
  obtain ⟨δ, hδ⟩ := (isSquare_intCast_padicInt_iff hp hD hΔ_eq).mpr ⟨heven, hres⟩
  have htwo_roots :
      ∃ α₁ α₂ : ℤ_[p], α₁ ≠ α₂ ∧
        Polynomial.aeval α₁ (quadPoly a b c) = 0 ∧
        Polynomial.aeval α₂ (quadPoly a b c) = 0 ∧
        ∀ α : ℤ_[p], Polynomial.aeval α (quadPoly a b c) = 0 → α = α₁ ∨ α = α₂ := by
    simpa only [quadPoly_aeval] using quadPoly_roots_padicInt_of_isSquare_discrim hp ha hD hδ
  rcases (exists_two_infiniteBranches_iff_exists_two_roots (quadPoly a b c)).mpr htwo_roots with
    ⟨br₁, br₂, hne, hbr₁, hbr₂, hall⟩
  exact ⟨isInfiniteTree_iff_nonempty_infiniteBranch.mpr ⟨⟨br₁, hbr₁⟩⟩,
    br₁, br₂, hne, hbr₁, hbr₂, hall⟩

/-! ### Finite-tree case: shifting by $S_\ell$ and levelwise structure -/

private lemma exists_shifted_quadratic_coeffs {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a b c Δ : ℤ} (ha : ¬ ((p : ℤ) ∣ a))
    (hΔ_eq : b ^ 2 - 4 * a * c = (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c) * Δ)
    (hΔ_ndvd : ¬ ((p : ℤ) ∣ Δ))
    (hcase : Odd (padicValInt p (b ^ 2 - 4 * a * c)) ∨ ¬ IsQuadResMod p Δ) :
    let v : ℕ := padicValInt p (b ^ 2 - 4 * a * c)
    let ℓ : ℕ := (v + 1) / 2
    ∃ (S_ℓ : ℕ) (k₁ k₂ : ℤ),
      S_ℓ < p ^ ℓ ∧
      (p : ℤ) ^ ℓ ∣ b - 2 * a * (S_ℓ : ℤ) ∧
      (p : ℤ_[p]) ^ ℓ ∣ (b : ℤ_[p]) * Ring.inverse (2 * (a : ℤ_[p])) - (S_ℓ : ℤ_[p]) ∧
      ¬ ((p : ℤ) ∣ k₂) ∧
      (∀ n : ℤ, (quadPoly a b c).eval (n - (S_ℓ : ℤ)) =
        a * n ^ 2 + (p : ℤ) ^ ℓ * k₁ * n + (p : ℤ) ^ v * k₂) ∧
      (2 * ℓ = v → k₁ ^ 2 - 4 * a * k₂ = Δ) := by
  intro v ℓ
  let S : ℤ_[p] := (b : ℤ_[p]) * Ring.inverse (2 * (a : ℤ_[p]))
  let S_ℓ : ℕ := S.appr ℓ
  have hdvd_S : (p : ℤ_[p]) ^ ℓ ∣ S - (S_ℓ : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec ℓ S)
  have hu2a : IsUnit ((2 : ℤ_[p]) * (a : ℤ_[p])) := unit_two_mul_intCast hp2 ha
  have h2a_S : (2 : ℤ_[p]) * (a : ℤ_[p]) * S = (b : ℤ_[p]) := by
    dsimp only [S]
    rw [← mul_assoc, mul_comm ((2 : ℤ_[p]) * (a : ℤ_[p])) (b : ℤ_[p]),
      mul_assoc, Ring.mul_inverse_cancel _ hu2a, mul_one]
  have hdvd_b : (p : ℤ) ^ ℓ ∣ b - 2 * a * (S_ℓ : ℤ) := by
    have hmul := mul_dvd_mul_left ((2 : ℤ_[p]) * (a : ℤ_[p])) hdvd_S
    have heq : (2 : ℤ_[p]) * (a : ℤ_[p]) * (S - (S_ℓ : ℤ_[p])) =
        ((b - 2 * a * (S_ℓ : ℤ) : ℤ) : ℤ_[p]) := by rw [mul_sub, h2a_S]; push_cast; ring
    rw [heq] at hmul
    exact (PadicInt.pow_p_dvd_int_iff (p := p) ℓ _).mp (dvd_of_mul_left_dvd hmul)
  rcases hdvd_b with ⟨k₁, hk₁⟩
  have hv_le : v ≤ 2 * ℓ := by dsimp only [ℓ]; omega
  have hdisc_shift :
      (p : ℤ) ^ (2 * ℓ) * k₁ ^ 2 - 4 * a * (a * (S_ℓ : ℤ) ^ 2 - b * (S_ℓ : ℤ) + c) =
        (p : ℤ) ^ v * Δ := by
    have hid : (b - 2 * a * (S_ℓ : ℤ)) ^ 2 - 4 * a * (a * (S_ℓ : ℤ) ^ 2 - b * (S_ℓ : ℤ) + c) =
        b ^ 2 - 4 * a * c := by ring
    rw [hk₁, mul_pow, ← pow_mul, mul_comm ℓ 2, hΔ_eq] at hid
    exact hid
  have hp_cop : IsCoprime ((p : ℤ) ^ v) (4 * a) := IsCoprime.pow_left
    (intPrime_of_fact.coprime_iff_not_dvd.mpr (not_dvd_four_mul_of_odd_prime hp2 ha))
  have hdvd_4ag0 : (p : ℤ) ^ v ∣ 4 * a * (a * (S_ℓ : ℤ) ^ 2 - b * (S_ℓ : ℤ) + c) := by
    have hsub := dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hv_le) (k₁ ^ 2))
      (dvd_mul_right ((p : ℤ) ^ v) Δ)
    have heq : (p : ℤ) ^ (2 * ℓ) * k₁ ^ 2 - (p : ℤ) ^ v * Δ =
        4 * a * (a * (S_ℓ : ℤ) ^ 2 - b * (S_ℓ : ℤ) + c) := by linear_combination hdisc_shift
    rwa [heq] at hsub
  rcases hp_cop.dvd_of_dvd_mul_left hdvd_4ag0 with ⟨k₂, hk₂⟩
  have hcancel_v : (p : ℤ) ^ (2 * ℓ - v) * k₁ ^ 2 - 4 * a * k₂ = Δ := by
    refine mul_left_cancel₀ (pow_ne_zero v (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ?_
    calc
      (p : ℤ) ^ v * ((p : ℤ) ^ (2 * ℓ - v) * k₁ ^ 2 - 4 * a * k₂)
        = ((p : ℤ) ^ v * (p : ℤ) ^ (2 * ℓ - v)) * k₁ ^ 2 - 4 * a * ((p : ℤ) ^ v * k₂) := by ring
      _ = (p : ℤ) ^ v * Δ := by
        rw [← pow_add, Nat.add_sub_of_le hv_le, ← hk₂]; exact hdisc_shift
  have hk₂_ndvd : ¬ ((p : ℤ) ∣ k₂) := by
    intro hk₂_dvd
    by_cases hodd : Odd v
    · have hsub_eq : 2 * ℓ - v = 1 := by dsimp only [ℓ]; rcases hodd with ⟨t, ht⟩; omega
      rw [hsub_eq, pow_one] at hcancel_v
      exact hΔ_ndvd (hcancel_v ▸ dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hk₂_dvd _))
    · have heven : Even v := Nat.not_odd_iff_even.mp hodd
      have hsub_eq : 2 * ℓ - v = 0 := by dsimp only [ℓ]; rcases heven with ⟨t, ht⟩; omega
      rw [hsub_eq, pow_zero, one_mul] at hcancel_v
      refine (hcase.resolve_left hodd) (isQuadResMod_iff.mpr ⟨k₁, ?_⟩)
      rw [Int.modEq_iff_dvd]
      rcases hk₂_dvd with ⟨w, rfl⟩
      exact ⟨-(4 * a * w), by linear_combination -hcancel_v⟩
  refine ⟨S_ℓ, k₁, k₂, S.appr_lt ℓ, ⟨k₁, hk₁⟩, hdvd_S, hk₂_ndvd, fun n ↦ ?_, fun h2l ↦ ?_⟩
  · rw [quadPoly_translate, quadPoly_eval, hk₁, hk₂]
  · rw [show 2 * ℓ - v = 0 by omega, pow_zero, one_mul] at hcancel_v; exact hcancel_v

private lemma shifted_quad_off_zero_valuation {p : ℕ} [hp : Fact p.Prime]
    {a k₁ k₂ : ℤ} {v ℓ m : ℕ} (ha : ¬ ((p : ℤ) ∣ a)) (h2l_ge : v ≤ 2 * ℓ)
    (h2l_le : 2 * ℓ ≤ v + 1) (hm1 : 1 ≤ m) (hmℓ : m ≤ ℓ) {r q : ℤ} (hr1 : 1 ≤ r)
    (hrp : r < (p : ℤ)) :
    let g : ℤ → ℤ := fun n ↦ a * n ^ 2 + (p : ℤ) ^ ℓ * k₁ * n + (p : ℤ) ^ v * k₂
    g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) ≠ 0 ∧
      padicValInt p (g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r)) = 2 * (m - 1) := by
  intro g
  let M : ℤ :=
    a * (p : ℤ) ^ 2 * q ^ 2 + 2 * a * (p : ℤ) * q * r + a * r ^ 2 +
      (p : ℤ) ^ (ℓ - m + 2) * k₁ * q + (p : ℤ) ^ (ℓ - m + 1) * k₁ * r +
      (p : ℤ) ^ (v - 2 * (m - 1)) * k₂
  have hfactor : g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) = (p : ℤ) ^ (2 * (m - 1)) * M := by
    dsimp only [g, M]
    have h1 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ (2 * (m - 1)) * (p : ℤ) ^ 2 := by
      rw [show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
    have h2 : (p : ℤ) ^ m * (p : ℤ) ^ (m - 1) = (p : ℤ) ^ (2 * (m - 1)) * (p : ℤ) := by
      rw [← pow_add, show m + (m - 1) = 2 * (m - 1) + 1 by omega, pow_succ]
    have h3 : (p : ℤ) ^ ℓ * (p : ℤ) ^ m = (p : ℤ) ^ (2 * (m - 1)) * (p : ℤ) ^ (ℓ - m + 2) := by
      rw [← pow_add, show ℓ + m = 2 * (m - 1) + (ℓ - m + 2) by omega, pow_add]
    have h4 :
        (p : ℤ) ^ ℓ * (p : ℤ) ^ (m - 1) = (p : ℤ) ^ (2 * (m - 1)) * (p : ℤ) ^ (ℓ - m + 1) := by
      rw [← pow_add, show ℓ + (m - 1) = 2 * (m - 1) + (ℓ - m + 1) by omega, pow_add]
    have h5 : (p : ℤ) ^ v = (p : ℤ) ^ (2 * (m - 1)) * (p : ℤ) ^ (v - 2 * (m - 1)) := by
      conv_lhs => rw [show v = 2 * (m - 1) + (v - 2 * (m - 1)) by omega, pow_add]
    have hsq : ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) ^ 2 =
        (p : ℤ) ^ (2 * m) * q ^ 2 + 2 * ((p : ℤ) ^ m * (p : ℤ) ^ (m - 1)) * q * r +
          (p : ℤ) ^ (2 * (m - 1)) * r ^ 2 := by
      rw [mul_comm 2 m, pow_mul, mul_comm 2 (m - 1), pow_mul]; ring
    rw [hsq]; linear_combination
      a * q ^ 2 * h1 + 2 * a * q * r * h2 + k₁ * q * h3 + k₁ * r * h4 + k₂ * h5
  have hM_ndvd : ¬ ((p : ℤ) ∣ M) := by
    intro hdvdM
    have hrest : (p : ℤ) ∣ M - a * r ^ 2 := by
      dsimp only [M]
      have : a * (p : ℤ) ^ 2 * q ^ 2 + 2 * a * (p : ℤ) * q * r + a * r ^ 2 +
          (p : ℤ) ^ (ℓ - m + 2) * k₁ * q + (p : ℤ) ^ (ℓ - m + 1) * k₁ * r +
          (p : ℤ) ^ (v - 2 * (m - 1)) * k₂ - a * r ^ 2 =
        (p : ℤ) * (a * (p : ℤ) * q ^ 2 + 2 * a * q * r) +
          (p : ℤ) ^ (ℓ - m + 2) * (k₁ * q) + (p : ℤ) ^ (ℓ - m + 1) * (k₁ * r) +
          (p : ℤ) ^ (v - 2 * (m - 1)) * k₂ := by ring
      rw [this]
      exact dvd_add (dvd_add (dvd_add (dvd_mul_right _ _)
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _))
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _))
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    have har2 : (p : ℤ) ∣ a * r ^ 2 := by simpa using dvd_sub hdvdM hrest
    rcases intPrime_of_fact.dvd_mul.mp har2 with hpa | hpr2
    · exact ha hpa
    · have := Int.le_of_dvd (by linarith) (intPrime_of_fact.dvd_of_dvd_pow hpr2); linarith
  exact hfactor ▸ padicValInt_pow_mul_of_not_dvd (2 * (m - 1)) hM_ndvd

private lemma shifted_quad_zero_valuation {p : ℕ} [hp : Fact p.Prime]
    {a k₁ k₂ Δ : ℤ} {v ℓ : ℕ} (ha : ¬ ((p : ℤ) ∣ a)) (hk₂ : ¬ ((p : ℤ) ∣ k₂))
    (h2l_ge : v ≤ 2 * ℓ) (h2l_le : 2 * ℓ ≤ v + 1)
    (hcase : Odd v ∨ ¬ IsQuadResMod p Δ) (hΔ_eq : 2 * ℓ = v → k₁ ^ 2 - 4 * a * k₂ = Δ) :
    let g : ℤ → ℤ := fun n ↦ a * n ^ 2 + (p : ℤ) ^ ℓ * k₁ * n + (p : ℤ) ^ v * k₂
    (∀ q : ℤ, g ((p : ℤ) ^ ℓ * q) ≠ 0 ∧ padicValInt p (g ((p : ℤ) ^ ℓ * q)) = v) ∧
      ∀ n : ℤ, g n ≠ 0 ∧ padicValInt p (g n) ≤ v := by
  intro g
  have hzero : ∀ q : ℤ, g ((p : ℤ) ^ ℓ * q) ≠ 0 ∧ padicValInt p (g ((p : ℤ) ^ ℓ * q)) = v := by
    intro q
    let N : ℤ := a * (p : ℤ) ^ (2 * ℓ - v) * q ^ 2 + (p : ℤ) ^ (2 * ℓ - v) * k₁ * q + k₂
    have hfactor : g ((p : ℤ) ^ ℓ * q) = (p : ℤ) ^ v * N := by
      have hp_l2 : ((p : ℤ) ^ ℓ) ^ 2 = (p : ℤ) ^ v * (p : ℤ) ^ (2 * ℓ - v) := by
        rw [← pow_mul, mul_comm ℓ 2, ← pow_add, Nat.add_sub_of_le h2l_ge]
      dsimp only [g, N]; linear_combination (a * q ^ 2 + k₁ * q) * hp_l2
    have hN_ndvd : ¬ ((p : ℤ) ∣ N) := by
      intro hdvdN
      by_cases hodd : Odd v
      · have hsub : 2 * ℓ - v = 1 := by rcases hodd with ⟨t, ht⟩; omega
        dsimp only [N] at hdvdN; rw [hsub, pow_one] at hdvdN
        have heq : k₂ = (a * (p : ℤ) * q ^ 2 + (p : ℤ) * k₁ * q + k₂) -
            (p : ℤ) * (a * q ^ 2 + k₁ * q) := by ring
        exact hk₂ (heq ▸ dvd_sub hdvdN (dvd_mul_right _ _))
      · have h2l_eq : 2 * ℓ = v := by
          rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩; omega
        dsimp only [N] at hdvdN
        rw [show 2 * ℓ - v = 0 by omega, pow_zero, mul_one, one_mul] at hdvdN
        refine (hcase.resolve_left hodd) (isQuadResMod_iff.mpr ⟨2 * a * q + k₁, ?_⟩)
        rw [Int.modEq_iff_dvd]
        rcases hdvdN with ⟨w, hw⟩
        have hid : (2 * a * q + k₁) ^ 2 - (k₁ ^ 2 - 4 * a * k₂) =
            4 * a * (a * q ^ 2 + k₁ * q + k₂) := by ring
        rw [hw, hΔ_eq h2l_eq] at hid
        exact ⟨-(4 * a * w), by linear_combination -hid⟩
    exact hfactor ▸ padicValInt_pow_mul_of_not_dvd v hN_ndvd
  refine ⟨hzero, fun n ↦ ?_⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ ℓ := pow_pos (by exact_mod_cast hp.out.pos) ℓ
  let r_int : ℤ := n % (p : ℤ) ^ ℓ
  have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg n hp_pos.ne'
  have hr_lt : r_int < (p : ℤ) ^ ℓ := Int.emod_lt_of_pos n hp_pos
  lift r_int to ℕ using hr_nonneg with r₀ hr₀
  have hn_decomp : n = (p : ℤ) ^ ℓ * (n / (p : ℤ) ^ ℓ) + (r₀ : ℤ) := by
    rw [hr₀]; exact (Int.mul_ediv_add_emod n ((p : ℤ) ^ ℓ)).symm
  by_cases hr₀_zero : r₀ = 0
  · subst hr₀_zero; rw [Nat.cast_zero, add_zero] at hn_decomp
    exact hn_decomp ▸ ⟨(hzero _).1, (hzero _).2.le⟩
  · obtain ⟨m, hm1, hmℓ, q', r, hr1, hrp, hr₀_eq⟩ :=
      exists_pow_decomp_of_lt hp.out.one_lt (Nat.pos_of_ne_zero hr₀_zero) (by exact_mod_cast hr_lt)
    have hn_eq :
        n = (p : ℤ) ^ m * ((p : ℤ) ^ (ℓ - m) * (n / (p : ℤ) ^ ℓ) + q') +
          (p : ℤ) ^ (m - 1) * r := by
      have hp_split : (p : ℤ) ^ ℓ = (p : ℤ) ^ m * (p : ℤ) ^ (ℓ - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmℓ]
      calc
        n = (p : ℤ) ^ ℓ * (n / (p : ℤ) ^ ℓ) + (r₀ : ℤ) := hn_decomp
        _ = (p : ℤ) ^ m * ((p : ℤ) ^ (ℓ - m) * (n / (p : ℤ) ^ ℓ) + q') +
              (p : ℤ) ^ (m - 1) * r := by rw [hr₀_eq, hp_split]; ring
    rw [hn_eq]
    have hoff := shifted_quad_off_zero_valuation (k₁ := k₁) (k₂ := k₂)
      (q := (p : ℤ) ^ (ℓ - m) * (n / (p : ℤ) ^ ℓ) + q') ha h2l_ge h2l_le hm1 hmℓ hr1 hrp
    exact ⟨hoff.1, hoff.2.trans_le (by omega)⟩

private lemma shifted_quad_tree_levels {p : ℕ} [hp : Fact p.Prime] {g : ℤ → ℤ} {v ℓ : ℕ}
    (h2l : 2 * ℓ ≤ v + 1)
    (hoff : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ r q : ℤ, 1 ≤ r → r < (p : ℤ) →
      g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) ≠ 0 ∧
        padicValInt p (g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r)) = 2 * (m - 1))
    (hzero : ∀ q : ℤ, g ((p : ℤ) ^ ℓ * q) ≠ 0 ∧ padicValInt p (g ((p : ℤ) ^ ℓ * q)) = v) :
    (IsFiniteTree g p ∧ treeNumLevels g p = ℓ) ∧
      (∀ j : ℕ, 1 ≤ j → j < ℓ → Padic.nonterminalIntVertices g p j = {0}) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ x ∈ Padic.intTreeVertices g p m, x ≠ 0 →
        Padic.IsIntTerminalClass g p m x ∧
          ∀ y : ℤ, y ≡ x [ZMOD (p : ℤ) ^ m] → g y ≠ 0 ∧ padicValInt p (g y) = 2 * (m - 1)) ∧
      Padic.IsIntTerminalClass g p ℓ 0 := by
  have hnt_zero : ∀ j : ℕ, j < ℓ → ¬ Padic.IsIntTerminalClass g p j 0 := by
    intro j hj hterm
    rcases Padic.isIntTerminalClass_iff.mp hterm with ⟨w, hw⟩
    have hv0 := (hw 0 (Int.ModEq.refl 0)).2
    have hvs := (hw ((p : ℤ) ^ j) (Int.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩)).2
    rw [show (0 : ℤ) = (p : ℤ) ^ ℓ * 0 by ring, (hzero 0).2] at hv0
    rw [show (p : ℤ) ^ j = (p : ℤ) ^ (j + 1) * 0 + (p : ℤ) ^ ((j + 1) - 1) * 1 by simp,
      (hoff (j + 1) (by omega) (by omega) 1 0 le_rfl (by exact_mod_cast hp.out.one_lt)).2,
      Nat.add_sub_cancel] at hvs
    omega
  have hchild_term : ∀ j : ℕ, j < ℓ → ∀ r : ℕ, r < p → (r : ℤ) * (p : ℤ) ^ j ≠ 0 →
      Padic.IsIntTerminalClass g p (j + 1) ((r : ℤ) * (p : ℤ) ^ j) ∧
        ∀ y : ℤ, y ≡ (r : ℤ) * (p : ℤ) ^ j [ZMOD (p : ℤ) ^ (j + 1)] →
          g y ≠ 0 ∧ padicValInt p (g y) = 2 * ((j + 1) - 1) := by
    intro j hj r hrp hne
    have hr1 : 1 ≤ (r : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ hne (by simp [h0]))
    have hval : ∀ y : ℤ, y ≡ (r : ℤ) * (p : ℤ) ^ j [ZMOD (p : ℤ) ^ (j + 1)] →
        g y ≠ 0 ∧ padicValInt p (g y) = 2 * ((j + 1) - 1) := fun y hy ↦ by
      rcases (modEq_iff_exists_mul_add ((p : ℤ) ^ (j + 1)) ((r : ℤ) * (p : ℤ) ^ j) y).mp hy with
        ⟨q, rfl⟩
      rw [show (p : ℤ) ^ (j + 1) * q + (r : ℤ) * (p : ℤ) ^ j =
          (p : ℤ) ^ (j + 1) * q + (p : ℤ) ^ ((j + 1) - 1) * (r : ℤ) by
        rw [Nat.add_sub_cancel]; ring]
      exact hoff (j + 1) (by omega) (by omega) (r : ℤ) q hr1 (by exact_mod_cast hrp)
    exact ⟨Padic.isIntTerminalClass_iff.mpr ⟨2 * ((j + 1) - 1), hval⟩, hval⟩
  have hnt_lt : ∀ j : ℕ, j < ℓ → Padic.nonterminalIntVertices g p j = {0} := by
    intro j hj
    induction j with
    | zero =>
      ext x; rw [Padic.mem_nonterminalIntVertices_iff, Padic.intTreeVertices_zero,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ by subst hx; exact ⟨rfl, hnt_zero 0 hj⟩⟩
    | succ j ih =>
      ext b; rw [Padic.mem_nonterminalIntVertices_iff, Padic.intTreeVertices_succ,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨a, ha_mem, ha_nt, r, hrp, hb⟩, hb_nt⟩ ↦ ?_, fun hb ↦ ?_⟩
      · have ha0 : a = 0 := Set.mem_singleton_iff.mp
          (ih (by omega) ▸ Padic.mem_nonterminalIntVertices_iff.mpr ⟨ha_mem, ha_nt⟩)
        subst ha0; rw [zero_add] at hb; subst hb; by_contra hne
        exact hb_nt (hchild_term j (by omega) r hrp hne).1
      · subst hb
        have h0m : (0 : ℤ) ∈ Padic.nonterminalIntVertices g p j := by simp [ih (by omega)]
        rcases Padic.mem_nonterminalIntVertices_iff.mp h0m with ⟨h0t, h0n⟩
        exact ⟨⟨0, h0t, h0n, 0, hp.out.pos, by simp⟩, hnt_zero (j + 1) hj⟩
  have hterm_ell : Padic.IsIntTerminalClass g p ℓ 0 := by
    refine Padic.isIntTerminalClass_iff.mpr ⟨v, fun y hy ↦ ?_⟩
    rcases (modEq_iff_exists_mul_add ((p : ℤ) ^ ℓ) 0 y).mp hy with ⟨q, rfl⟩
    simpa only [add_zero] using hzero q
  have hvert_off : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ x ∈ Padic.intTreeVertices g p m, x ≠ 0 →
      Padic.IsIntTerminalClass g p m x ∧
        ∀ y : ℤ, y ≡ x [ZMOD (p : ℤ) ^ m] → g y ≠ 0 ∧ padicValInt p (g y) = 2 * (m - 1) := by
    intro m hm1 hmℓ x hx hx0
    rcases Nat.exists_eq_add_of_le hm1 with ⟨j, rfl⟩
    rw [add_comm 1 j] at hmℓ hx ⊢; rw [Padic.intTreeVertices_succ] at hx
    rcases hx with ⟨a, ha_mem, ha_nt, r, hrp, rfl⟩
    have ha0 : a = 0 := Set.mem_singleton_iff.mp
      (hnt_lt j (by omega) ▸ Padic.mem_nonterminalIntVertices_iff.mpr ⟨ha_mem, ha_nt⟩)
    subst ha0; rw [zero_add] at hx0 ⊢
    exact hchild_term j (by omega) r hrp hx0
  have hnt_ell : Padic.nonterminalIntVertices g p ℓ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rcases Padic.mem_nonterminalIntVertices_iff.mp hx with ⟨hx_tree, hx_nt⟩
    by_cases hx0 : x = 0
    · subst hx0; exact hx_nt hterm_ell
    · have hℓ_pos : 1 ≤ ℓ := by
        by_contra! h0; have : ℓ = 0 := by omega
        subst this; rw [Padic.intTreeVertices_zero] at hx_tree; exact hx0 hx_tree
      exact hx_nt (hvert_off ℓ hℓ_pos le_rfl x hx_tree hx0).1
  exact ⟨⟨isFiniteTree_iff.mpr
    ((Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty hp.out.pos).mpr
      ⟨ℓ, hnt_ell⟩),
    treeNumLevels_eq_of_nonterminal hnt_ell fun j hj ↦ by
      rw [hnt_lt j hj]; exact Set.singleton_nonempty 0⟩,
    fun j _ hj ↦ hnt_lt j hj, hvert_off, hterm_ell⟩

/-- When $p$ is odd, $p \nmid a$, $D = p^{\nu_p(D)} \Delta \neq 0$ with $p \nmid \Delta$, and
either $\nu_p(D)$ is odd or $\Delta$ is a quadratic non-residue modulo $p$, the $p$-adic
valuation tree of $a n^2 + b n + c$ is finite with $\ell = (\nu_p(D) + 1) / 2$ levels, and
shifting by the $\ell$-digit truncation $S_\ell$ of $b / (2a)$ aligns all nonterminal vertices
along $0 \bmod p^j$ with exact levelwise valuations. -/
theorem proposition_4_1_part3 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a b c Δ : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c ≠ 0)
    (hΔ_eq : b ^ 2 - 4 * a * c = (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c) * Δ)
    (hΔ_ndvd : ¬ ((p : ℤ) ∣ Δ))
    (hcase : Odd (padicValInt p (b ^ 2 - 4 * a * c)) ∨ ¬ IsQuadResMod p Δ) :
    let ℓ : ℕ := (padicValInt p (b ^ 2 - 4 * a * c) + 1) / 2
    IsFiniteTree (fun n ↦ (quadPoly a b c).eval n) p ∧
      treeNumLevels (fun n ↦ (quadPoly a b c).eval n) p = ℓ ∧
      ∃ S_ℓ : ℕ, S_ℓ < p ^ ℓ ∧
        (p : ℤ) ^ ℓ ∣ b - 2 * a * (S_ℓ : ℤ) ∧
        (p : ℤ_[p]) ^ ℓ ∣ (b : ℤ_[p]) * Ring.inverse (2 * (a : ℤ_[p])) - (S_ℓ : ℤ_[p]) ∧
        let g : ℤ → ℤ := fun n ↦ (quadPoly a b c).eval (n - (S_ℓ : ℤ))
        (IsFiniteTree g p ∧ treeNumLevels g p = ℓ) ∧
        (∀ j : ℕ, 1 ≤ j → j < ℓ → Padic.nonterminalIntVertices g p j = {0}) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ ℓ →
          (∀ r q : ℤ, 1 ≤ r → r < (p : ℤ) →
            g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) ≠ 0 ∧
              padicValInt p (g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r)) = 2 * (m - 1)) ∧
          ∀ x ∈ Padic.intTreeVertices g p m, x ≠ 0 →
            Padic.IsIntTerminalClass g p m x ∧
              ∀ y : ℤ, y ≡ x [ZMOD (p : ℤ) ^ m] →
                g y ≠ 0 ∧ padicValInt p (g y) = 2 * (m - 1)) ∧
        ((∀ q : ℤ, g ((p : ℤ) ^ ℓ * q) ≠ 0 ∧
            padicValInt p (g ((p : ℤ) ^ ℓ * q)) = padicValInt p (b ^ 2 - 4 * a * c)) ∧
          Padic.IsIntTerminalClass g p ℓ 0 ∧
          ∀ n : ℤ, g n ≠ 0 ∧
            padicValInt p (g n) ≤ padicValInt p (b ^ 2 - 4 * a * c)) := by
  have _ := hD
  intro ℓ
  set v : ℕ := padicValInt p (b ^ 2 - 4 * a * c)
  have h2l_ge : v ≤ 2 * ℓ := by dsimp only [ℓ]; omega
  have h2l_le : 2 * ℓ ≤ v + 1 := by dsimp only [ℓ]; omega
  obtain ⟨S_ℓ, k₁, k₂, hS_lt, hdvd_b, hdvd_S, hk₂_ndvd, hg_eq, hΔ_k⟩ :=
    exists_shifted_quadratic_coeffs hp2 ha hΔ_eq hΔ_ndvd hcase
  let g : ℤ → ℤ := fun n ↦ (quadPoly a b c).eval (n - (S_ℓ : ℤ))
  have hg_fun : g = fun n ↦ a * n ^ 2 + (p : ℤ) ^ ℓ * k₁ * n + (p : ℤ) ^ v * k₂ :=
    funext hg_eq
  have hoff : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ r q : ℤ, 1 ≤ r → r < (p : ℤ) →
      g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) ≠ 0 ∧
        padicValInt p (g ((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r)) = 2 * (m - 1) := by
    rw [hg_fun]
    exact fun m hm1 hmℓ r q hr1 hrp ↦
      shifted_quad_off_zero_valuation ha h2l_ge h2l_le hm1 hmℓ hr1 hrp
  have hzero_all := shifted_quad_zero_valuation ha hk₂_ndvd h2l_ge h2l_le hcase hΔ_k
  rw [← hg_fun] at hzero_all
  obtain ⟨⟨hg_fin, hg_lev⟩, hg_nt, hg_vert, hg_term0⟩ :=
    shifted_quad_tree_levels h2l_le hoff hzero_all.1
  have hterm_transfer : ∀ m : ℕ,
      (∀ r : ℤ, Padic.IsIntTerminalClass (fun n ↦ (quadPoly a b c).eval n) p m r) ↔
        (∀ r' : ℤ, Padic.IsIntTerminalClass g p m r') := fun m ↦ by
    refine ⟨fun hall r' ↦ ?_, fun hall r ↦ ?_⟩
    · have ht := (lemma_4_3_terminal_iff (quadPoly a b c) hp.out.pos (S_ℓ : ℤ)
        (r' - (S_ℓ : ℤ)) m).mp (hall (r' - (S_ℓ : ℤ)))
      rw [sub_add_cancel] at ht
      exact (Padic.isIntTerminalClass_congr (Int.mod_modEq r' ((p : ℤ) ^ m))).mp ht
    · exact (lemma_4_3_terminal_iff (quadPoly a b c) hp.out.pos (S_ℓ : ℤ) r m).mpr
        (hall ((r + (S_ℓ : ℤ)) % (p : ℤ) ^ m))
  have hf_fin : IsFiniteTree (fun n ↦ (quadPoly a b c).eval n) p := by
    rw [isFiniteTree_iff,
      Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty hp.out.pos]
    rw [isFiniteTree_iff,
      Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty hp.out.pos] at hg_fin
    rcases hg_fin with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [nonterminalIntVertices_eq_empty_iff_forall_isIntTerminalClass] at hL ⊢
    exact (hterm_transfer L).mpr hL
  have hf_lev : treeNumLevels (fun n ↦ (quadPoly a b c).eval n) p = ℓ := by
    rw [treeNumLevels_def] at hg_lev; rw [treeNumLevels_def]
    have hset :
        {m : ℕ | ∀ r : ℤ, Padic.IsIntTerminalClass (fun n ↦ (quadPoly a b c).eval n) p m r} =
          {m : ℕ | ∀ r' : ℤ, Padic.IsIntTerminalClass g p m r'} := Set.ext hterm_transfer
    rwa [hset]
  exact ⟨hf_fin, hf_lev, S_ℓ, hS_lt, hdvd_b, hdvd_S, ⟨hg_fin, hg_lev⟩, hg_nt,
    fun m hm1 hmℓ ↦ ⟨hoff m hm1 hmℓ, hg_vert m hm1 hmℓ⟩,
    ⟨hzero_all.1, hg_term0, hzero_all.2⟩⟩

/-! ### Converse infinite-tree criterion and corollaries -/

/-- For an odd prime $p$ and $p \nmid a$, if the $p$-adic valuation tree of $a n^2 + b n + c$ is
infinite, then either $b^2 - 4ac = 0$ or $\nu_p(b^2 - 4ac)$ is even and
$(b^2 - 4ac) / p^{\nu_p(b^2 - 4ac)}$ is a quadratic residue modulo $p$. -/
theorem remark_4_2_infinite_tree_discrim {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b c : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hinf : IsInfiniteTree (fun n ↦ (quadPoly a b c).eval n) p) :
    b ^ 2 - 4 * a * c = 0 ∨
      (Even (padicValInt p (b ^ 2 - 4 * a * c)) ∧
        IsQuadResMod p ((b ^ 2 - 4 * a * c) / (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c))) := by
  have _ := ha
  by_cases hD : b ^ 2 - 4 * a * c = 0
  · exact Or.inl hD
  · refine Or.inr ?_
    obtain ⟨br, hbr⟩ := isInfiniteTree_iff_nonempty_infiniteBranch.mp hinf
    let α : ℤ_[p] := (infiniteBranchEquivRoot (quadPoly a b c) ⟨br, hbr⟩ : ℤ_[p])
    have hα : (a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p]) = 0 := by
      simpa only [quadPoly_aeval] using (infiniteBranchEquivRoot (quadPoly a b c) ⟨br, hbr⟩).2
    have hid :
        (4 : ℤ_[p]) * (a : ℤ_[p]) * ((a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p])) =
          (2 * (a : ℤ_[p]) * α + (b : ℤ_[p])) ^ 2 - ((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p]) := by
      push_cast; ring
    rw [hα, mul_zero] at hid
    exact (isSquare_intCast_padicInt_iff_div hp2 hD).mp
      ⟨2 * (a : ℤ_[p]) * α + (b : ℤ_[p]), by linear_combination -hid⟩

/-- Explicit $p$-adic valuation formula across residue classes modulo $p^m$ and $p^\ell$ for
$a n^2 + b n + c$ in the finite-tree regime of odd prime $p \nmid a$. -/
theorem corollary_4_4_finite_tree_valuations {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c Δ : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c ≠ 0)
    (hΔ_eq : b ^ 2 - 4 * a * c = (p : ℤ) ^ padicValInt p (b ^ 2 - 4 * a * c) * Δ)
    (hΔ_ndvd : ¬ ((p : ℤ) ∣ Δ))
    (hcase : Odd (padicValInt p (b ^ 2 - 4 * a * c)) ∨ ¬ IsQuadResMod p Δ) :
    let ℓ : ℕ := (padicValInt p (b ^ 2 - 4 * a * c) + 1) / 2
    ∃ S_ℓ : ℕ, S_ℓ < p ^ ℓ ∧ (p : ℤ) ^ ℓ ∣ b - 2 * a * (S_ℓ : ℤ) ∧
      ∀ n : ℤ,
        (∀ m : ℕ, 1 ≤ m → m ≤ ℓ → ∀ r : ℤ, 1 ≤ r → r ≤ (p : ℤ) - 1 →
          n ≡ (p : ℤ) ^ (m - 1) * r - (S_ℓ : ℤ) [ZMOD (p : ℤ) ^ m] →
          (quadPoly a b c).eval n ≠ 0 ∧
            padicValInt p ((quadPoly a b c).eval n) = 2 * (m - 1)) ∧
        (n ≡ -(S_ℓ : ℤ) [ZMOD (p : ℤ) ^ ℓ] →
          (quadPoly a b c).eval n ≠ 0 ∧
            padicValInt p ((quadPoly a b c).eval n) = padicValInt p (b ^ 2 - 4 * a * c)) := by
  intro ℓ
  obtain ⟨_, _, S_ℓ, hS_lt, hdvd_b, _, _, _, hg_off, hg_zero, _, _⟩ :=
    proposition_4_1_part3 hp ha hD hΔ_eq hΔ_ndvd hcase
  refine ⟨S_ℓ, hS_lt, hdvd_b, fun n ↦ ⟨fun m hm1 hmℓ r hr1 hrp hmod ↦ ?_, fun hmod ↦ ?_⟩⟩
  · rcases (modEq_iff_exists_mul_add ((p : ℤ) ^ m) ((p : ℤ) ^ (m - 1) * r - (S_ℓ : ℤ)) n).mp
      hmod with ⟨q, hq⟩
    rw [show (quadPoly a b c).eval n =
      (quadPoly a b c).eval (((p : ℤ) ^ m * q + (p : ℤ) ^ (m - 1) * r) - (S_ℓ : ℤ)) by
        congr 1; linarith]
    exact (hg_off m hm1 hmℓ).1 r q hr1 (by omega)
  · rcases (modEq_iff_exists_mul_add ((p : ℤ) ^ ℓ) (-(S_ℓ : ℤ)) n).mp hmod with ⟨q, hq⟩
    rw [hq, ← sub_eq_add_neg]
    exact hg_zero q

/-- Levelwise description when $p$ is odd, $p \nmid a$, and $b^2 - 4ac = 0$: at every level
$m \ge 1$, there is a unique nonterminal vertex $r_m$ whose congruence class has valuation
$\ge 2m$ (or vanishes), while every other vertex at level $m$ is terminal with valuation
$2(m - 1)$. -/
theorem corollary_4_5_discrim_zero_levels {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a b c : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c = 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ r_m : ℤ,
      Padic.nonterminalIntVertices (fun n ↦ (quadPoly a b c).eval n) p m = {r_m} ∧
      (∀ x : ℤ, x ≡ r_m [ZMOD (p : ℤ) ^ m] →
        (quadPoly a b c).eval x = 0 ∨
          2 * m ≤ padicValInt p ((quadPoly a b c).eval x)) ∧
      ∀ r ∈ Padic.intTreeVertices (fun n ↦ (quadPoly a b c).eval n) p m, r ≠ r_m →
        ∀ x : ℤ, x ≡ r [ZMOD (p : ℤ) ^ m] →
          (quadPoly a b c).eval x ≠ 0 ∧ padicValInt p ((quadPoly a b c).eval x) = 2 * (m - 1) := by
  let f : ℤ → ℤ := fun n ↦ (quadPoly a b c).eval n
  obtain ⟨_, ⟨br, hbr, _⟩, hroot_rel⟩ := proposition_4_1_part1 hp2 ha hD
  let α : ℤ_[p] := (infiniteBranchEquivRoot (quadPoly a b c) ⟨br, hbr⟩ : ℤ_[p])
  have h2ab : 2 * (a : ℤ_[p]) * α + (b : ℤ_[p]) = 0 := hroot_rel br hbr
  have hdvd_br : ∀ k : ℕ, (p : ℤ) ^ k ∣ 2 * a * br k + b := by
    intro k
    have happr : (p : ℤ_[p]) ^ k ∣ α - (br k : ℤ_[p]) := by
      have hspec := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k α)
      have hcoe' : ((α.appr k : ℕ) : ℤ_[p]) = (br k : ℤ_[p]) := by
        exact_mod_cast infiniteBranchEquivRoot_apply_coe (quadPoly a b c) ⟨br, hbr⟩ k
      rwa [hcoe'] at hspec
    have hmul := mul_dvd_mul_left (2 * (a : ℤ_[p])) happr
    have heq : 2 * (a : ℤ_[p]) * (α - (br k : ℤ_[p])) = -((2 * a * br k + b : ℤ) : ℤ_[p]) := by
      push_cast; linear_combination h2ab
    rw [heq, dvd_neg] at hmul
    exact (PadicInt.pow_p_dvd_int_iff (p := p) k (2 * a * br k + b)).mp (dvd_of_mul_left_dvd hmul)
  have h4a_sq : ∀ x : ℤ, 4 * a * f x = (2 * a * x + b) ^ 2 := fun x ↦ by
    dsimp only [f]; rw [quadPoly_eval]; linear_combination -hD
  have hbranch_val : ∀ k : ℕ, ∀ x : ℤ, x ≡ br k [ZMOD (p : ℤ) ^ k] →
      f x = 0 ∨ 2 * k ≤ padicValInt p (f x) := by
    intro k x hx
    by_cases hfx : f x = 0
    · exact Or.inl hfx
    · right
      have hval_rel := (padicValInt_eq_of_four_mul_eq_sq hp2 ha (h4a_sq x)).2 hfx
      have hLx_ne : 2 * a * x + b ≠ 0 := fun h0 ↦
        hfx ((padicValInt_eq_of_four_mul_eq_sq hp2 ha (h4a_sq x)).1.mpr h0)
      rcases (modEq_iff_exists_mul_add ((p : ℤ) ^ k) (br k) x).mp hx with ⟨q, rfl⟩
      have hdvd_Lx : (p : ℤ) ^ k ∣ 2 * a * ((p : ℤ) ^ k * q + br k) + b := by
        rw [show 2 * a * ((p : ℤ) ^ k * q + br k) + b =
          (2 * a * br k + b) + (p : ℤ) ^ k * (2 * a * q) by ring]
        exact dvd_add (hdvd_br k) (dvd_mul_right _ _)
      have hle := ((padicValInt_dvd_iff_of_ne_one hp.out.ne_one k _).mp hdvd_Lx).resolve_left hLx_ne
      omega
  have hsibling_val : ∀ k : ℕ, ∀ j : ℕ, j < p → br k + (j : ℤ) * (p : ℤ) ^ k ≠ br (k + 1) →
      ∀ x : ℤ, x ≡ br k + (j : ℤ) * (p : ℤ) ^ k [ZMOD (p : ℤ) ^ (k + 1)] →
        f x ≠ 0 ∧ padicValInt p (f x) = 2 * k := by
    intro k j hjp hne x hx
    rcases infiniteBranch_step hbr k with ⟨j₀, hj₀p, hbr_succ⟩
    have hj_ne : (j : ℤ) ≠ (j₀ : ℤ) := fun heq ↦ hne (by rw [hbr_succ, heq])
    rcases hdvd_br (k + 1) with ⟨c, hc⟩
    rcases (modEq_iff_exists_mul_add ((p : ℤ) ^ (k + 1)) (br k + (j : ℤ) * (p : ℤ) ^ k) x).mp
      hx with ⟨q, rfl⟩
    let W : ℤ := (p : ℤ) * c + 2 * a * ((j : ℤ) - (j₀ : ℤ)) + 2 * a * (p : ℤ) * q
    have hLx_eq :
        2 * a * ((p : ℤ) ^ (k + 1) * q + (br k + (j : ℤ) * (p : ℤ) ^ k)) + b =
          (p : ℤ) ^ k * W := by
      dsimp only [W]; rw [pow_succ]; linear_combination hc - 2 * a * hbr_succ
    have hW_ndvd : ¬ ((p : ℤ) ∣ W) := by
      intro hdvdW
      have hdiff_dvd : (p : ℤ) ∣ 2 * a * ((j : ℤ) - (j₀ : ℤ)) := by
        have heq : 2 * a * ((j : ℤ) - (j₀ : ℤ)) = W - (p : ℤ) * (c + 2 * a * q) := by
          dsimp only [W]; ring
        exact heq ▸ dvd_sub hdvdW (dvd_mul_right _ _)
      rcases intPrime_of_fact.dvd_mul.mp hdiff_dvd with h2a | ⟨q', hq'⟩
      · exact not_dvd_two_mul_of_odd_prime hp2 ha h2a
      · have : (j : ℤ) < (p : ℤ) := by exact_mod_cast hjp
        have : (j₀ : ℤ) < (p : ℤ) := by exact_mod_cast hj₀p
        have hq0 : q' = 0 := by nlinarith
        subst hq0; simp only [mul_zero] at hq'; exact hj_ne (sub_eq_zero.mp hq')
    have hLx_pow := padicValInt_pow_mul_of_not_dvd k hW_ndvd
    rw [← hLx_eq] at hLx_pow
    have hfx_ne : f ((p : ℤ) ^ (k + 1) * q + (br k + (j : ℤ) * (p : ℤ) ^ k)) ≠ 0 := fun h0 ↦
      hLx_pow.1 ((padicValInt_eq_of_four_mul_eq_sq hp2 ha (h4a_sq _)).1.mp h0)
    have hval := (padicValInt_eq_of_four_mul_eq_sq hp2 ha (h4a_sq _)).2 hfx_ne
    rw [hLx_pow.2] at hval; exact ⟨hfx_ne, hval⟩
  have hnt_eq : ∀ k : ℕ, Padic.nonterminalIntVertices f p k = {br k} := by
    intro k
    induction k with
    | zero =>
      ext x; rw [Padic.mem_nonterminalIntVertices_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
      · rw [Padic.intTreeVertices_zero, Set.mem_singleton_iff] at h
        exact h.1.trans (infiniteBranch_zero hbr).symm
      · subst hx; exact Padic.mem_nonterminalIntVertices_iff.mp ((infiniteBranch_iff.mp hbr).1 0)
    | succ k ih =>
      ext b; rw [Padic.mem_nonterminalIntVertices_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hb_mem, hb_nt⟩ ↦ ?_, fun hb ↦ ?_⟩
      · rw [Padic.intTreeVertices_succ] at hb_mem
        rcases hb_mem with ⟨a, ha_mem, ha_nt, j, hjp, hb⟩
        have ha_br : a = br k := Set.mem_singleton_iff.mp
          (ih ▸ Padic.mem_nonterminalIntVertices_iff.mpr ⟨ha_mem, ha_nt⟩)
        subst ha_br; by_contra hne
        exact hb_nt (Padic.isIntTerminalClass_iff.mpr
          ⟨2 * k, hb ▸ hsibling_val k j hjp (hb ▸ hne)⟩)
      · subst hb
        exact Padic.mem_nonterminalIntVertices_iff.mp ((infiniteBranch_iff.mp hbr).1 (k + 1))
  refine ⟨br m, hnt_eq m, hbranch_val m, fun r hr hne x hx ↦ ?_⟩
  rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
  rw [add_comm 1 k] at hr hne hx ⊢; rw [Padic.intTreeVertices_succ] at hr
  rcases hr with ⟨a, ha_mem, ha_nt, j, hjp, rfl⟩
  have ha_br : a = br k := Set.mem_singleton_iff.mp
    (hnt_eq k ▸ Padic.mem_nonterminalIntVertices_iff.mpr ⟨ha_mem, ha_nt⟩)
  subst ha_br; rw [Nat.add_sub_cancel]; exact hsibling_val k j hjp hne x hx

end Papers.arxiv_2309_16637
