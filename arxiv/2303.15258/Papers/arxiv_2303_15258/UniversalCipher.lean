module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Unconditionally secure
   ciphers with a short key for a source with unknown statistics", arXiv:2303.15258 (v1),
   https://arxiv.org/abs/2303.15258v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15258.ReducedKeyCipher
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Universal Cipher for Sources with Unknown Statistics (Sections 2.4, 3, and 4)

Formalization of Section 2.4 (code redundancy, Shtarkov maximum-likelihood distribution $q$,
Shtarkov sum $S_P$, Equations (5)–(6), Shtarkov prefix-free code,
and finite-family bound $S_P \le |P|$), Section 3 (trimmed Shannon code $\lambda$, Equation (7),
randomized prefix-padding bloat map $\phi$, Equation (8), Step iv key-length specification
Equation (9), transformed min-entropy deficit
bound $n^* - h_{\min}(\pi_p) \le \log_2 S_P + 2$, **Theorem 3** (lines 302–310), and the
intermediate sign counterexample to `main.tex:335`), and Section 4 (finite-family corollary with
secret key length independent of $n$) from Boris Ryabko, *"Unconditionally secure ciphers with a
short key for a source with unknown statistics"* (`arXiv:2303.15258v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_15258.codeRedundancy`,
  `Papers.arxiv_2303_15258.codeRedundancy_nonneg_of_isPrefixFreeCode`: expected redundancy
  $r(c, p) = \sum_u p(u)|c(u)| - h_{\mathrm{Sh}}(p)$ and its nonnegativity for prefix-free codes.
- `Papers.arxiv_2303_15258.shtarkovPMax`, `Papers.arxiv_2303_15258.shtarkovSum`,
  `Papers.arxiv_2303_15258.shtarkovPMF`: Shtarkov maximum point probability $p_{\max}(u)$,
  Shtarkov sum $S_P = \sum_u p_{\max}(u)$, and Shtarkov distribution $q(u) = p_{\max}(u)/S_P$
  (Equation (5)).
- `Papers.arxiv_2303_15258.le_shtarkovSum_mul_shtarkovPMF`,
  `Papers.arxiv_2303_15258.div_shtarkovPMF_le_shtarkovSum`: Shtarkov likelihood ratio bound
  $p(u)/q(u) \le S_P$ (Equation (6)).
- `Papers.arxiv_2303_15258.exists_shtarkovPrefixFreeCode`,
  `Papers.arxiv_2303_15258.exists_shtarkovPrefixFreeCode_support`: existence of Shtarkov
  prefix-free code $c_{\mathrm{Sht}}$ with $|c_{\mathrm{Sht}}(u)| = \lceil -\log_2 q(u) \rceil_+$
  (on full support and on $\mathrm{supp}(q)$ respectively).
- `Papers.arxiv_2303_15258.shtarkovSum_coe_finset_le_card`: $S_P \le |P|$ for finite families.
- `Papers.arxiv_2303_15258.trimmedShannonLength`,
  `Papers.arxiv_2303_15258.exists_trimmedShannonCode`: Equation (7) prefix-free
  code $\lambda$ with $|\lambda(u)| < -\log_2 q(u) + 2$ for $q(u) > 0$.
- `Papers.arxiv_2303_15258.prefixPadBloatMap`,
  `Papers.arxiv_2303_15258.toReal_transformedPMF_prefixPadBloatMap_of_mem_support`:
  Equation (8) randomized prefix-padding expansion
  $\phi(u) = \lambda(\nu(u)) r_{|\lambda(\nu(u))|+1} \dots r_{n^*}$ and exact transformed point
  mass $\pi_p(v) = p(u) 2^{-(n^* - |\lambda(u)|)}$.
- `Papers.arxiv_2303_15258.transformedPMF_deficit_le_logb_shtarkovSum_add_two`: uniform
  min-entropy deficit bound $n^* - h_{\min}(\pi_p) \le \log_2 S_P + 2$ for all $p \in P$.
- `Papers.arxiv_2303_15258.universalBloatMap`, `Papers.arxiv_2303_15258.universalCipher`,
  `Papers.arxiv_2303_15258.theorem_3_universal_cipher`,
  `Papers.arxiv_2303_15258.theorem_3_universal_cipher_ceil`,
  `Papers.arxiv_2303_15258.theorem_3_universal_cipher_proof_bounds`: **Theorem 3**
  (lines 302–310) at both the literal statement/Equation (9) thresholds
  ($+2$ and $+6$) and the proof thresholds ($+4$ and $+8$).
- `Papers.arxiv_2303_15258.universalCipher_finite_family`,
  `Papers.arxiv_2303_15258.universalCipher_finite_family_witness`: Section 4 corollary for finite
  families $P$ with key length $\log_2 |P| + 2 \log_2(1/\epsilon) + 2$ (resp. $+ 6$) independent
  of message length $n$, and concrete non-vacuity witness.
- `Papers.arxiv_2303_15258.erratum_line335_minEntropy_counterexample`: counterexample to the
  intermediate sign-inverted inequality $h_{\min}(\pi_p) \ge \log_2 S_P + 2 - n^*$ at
  `main.tex:335`.

## Source correspondence

In `main.tex` (`arXiv:2303.15258v1`):
- Section 2.4 (lines 223–251), Equations (5)–(6): `codeRedundancy`,
  `shtarkovPMax`, `shtarkovSum`, `shtarkovPMF`, `le_shtarkovSum_mul_shtarkovPMF`,
  `div_shtarkovPMF_le_shtarkovSum`, `exists_shtarkovPrefixFreeCode`,
  `exists_shtarkovPrefixFreeCode_support`, `shtarkovSum_coe_finset_le_card`.
- Section 3 (lines 259–344), Equations (7)–(9),
  Theorem 3: `trimmedShannonLength`, `exists_trimmedShannonCode`, `prefixPadBloatMap`,
  `toReal_transformedPMF_prefixPadBloatMap_of_mem_support`,
  `transformedPMF_deficit_le_logb_shtarkovSum_add_two`, `universalBloatMap`, `universalCipher`,
  `theorem_3_universal_cipher`, `theorem_3_universal_cipher_ceil`,
  `theorem_3_universal_cipher_proof_bounds`, `erratum_line335_minEntropy_counterexample`.
- Section 4 (lines 347–351): `universalCipher_finite_family`,
  `universalCipher_finite_family_witness`.

## Formalization Notes

In `main.tex` (`arXiv:2303.15258v1`), line 335 states
$h_{\min}(\pi_p) \ge \log_2 S_P + 2 - n^*$, which has the sign of $n^* - \log_2 S_P - 2$ inverted
(disproved in `erratum_line335_minEntropy_counterexample` for any prefix-free code satisfying
Equation (7)). The repaired lower bound $h_{\min}(\pi_p) \ge n^* - \log_2 S_P - 2$ yields line 336
($n^* - h_{\min}(\pi_p) \le \log_2 S_P + 2$, proved in
`transformedPMF_deficit_le_logb_shtarkovSum_add_two`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15258

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Computability

/-! ### Section 2.4: Code Redundancy, Shtarkov Distribution, and Shtarkov Code -/

section ShtarkovDistribution

variable {α : Type*}

/-- Expected redundancy $r(c, p) = \sum_{u} p(u)|c(u)| - h_{\mathrm{Sh}}(p)$ of a binary code
`c : α → List Bool` on a source distribution `p : PMF α` (`main.tex`, Section 2.4, line 231). -/
def codeRedundancy [Fintype α] (p : PMF α) (c : α → List Bool) : ℝ :=
  expectedCodeLength p (fun u ↦ (c u).length) - pmfEntropyBase 2 p

/-- Definitional expansion of `codeRedundancy`. -/
lemma codeRedundancy_def [Fintype α] (p : PMF α) (c : α → List Bool) :
    codeRedundancy p c = expectedCodeLength p (fun u ↦ (c u).length) - pmfEntropyBase 2 p := by
  rfl

/-- By Shannon's source coding lower bound (`main.tex`, Section 2.4, line 231), the expected
redundancy $r(c, p)$ of any injective prefix-free binary code `c` is nonnegative. -/
theorem codeRedundancy_nonneg_of_isPrefixFreeCode [Fintype α] (p : PMF α) {c : α → List Bool}
    (hc : IsPrefixFreeCode c) : 0 ≤ codeRedundancy p c := by
  rw [codeRedundancy_def, sub_nonneg]
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  simpa [hcard] using hc.pmfEntropyBase_le_expectedCodeLength (by decide) p

/-- Shtarkov maximum point probability $p_{\max}(u) = \sup_{p \in P} p(u)$ (`main.tex`,
Section 2.4, line 237). -/
def shtarkovPMax (P : Set (PMF α)) (u : α) : ℝ :=
  sSup ((fun p : PMF α ↦ (p u).toReal) '' P)

private lemma bddAbove_shtarkovImage (P : Set (PMF α)) (u : α) :
    BddAbove ((fun p : PMF α ↦ (p u).toReal) '' P) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one u)

/-- For every distribution $p \in P$ and symbol $u$, $(p\ u).\mathrm{toReal} \le p_{\max}(u)$. -/
theorem le_shtarkovPMax {P : Set (PMF α)} {p : PMF α} (hp : p ∈ P) (u : α) :
    (p u).toReal ≤ shtarkovPMax P u :=
  le_csSup (bddAbove_shtarkovImage P u) ⟨p, hp, rfl⟩

/-- `shtarkovPMax P u` is always nonnegative. -/
theorem shtarkovPMax_nonneg (P : Set (PMF α)) (u : α) : 0 ≤ shtarkovPMax P u := by
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp⟩ := hP
    exact ENNReal.toReal_nonneg.trans (le_shtarkovPMax hp u)
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    simp [shtarkovPMax, hP]

/-- `shtarkovPMax P u` is at most $1$. -/
theorem shtarkovPMax_le_one (P : Set (PMF α)) (u : α) : shtarkovPMax P u ≤ 1 := by
  by_cases hP : P.Nonempty
  · refine csSup_le (hP.image _) ?_
    rintro _ ⟨p, _, rfl⟩
    exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one u)
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    simp [shtarkovPMax, hP]

/-- The Shtarkov sum $S_P = \sum_{u} p_{\max}(u)$ (`main.tex`, Section 2.4, line 238). -/
def shtarkovSum [Fintype α] (P : Set (PMF α)) : ℝ :=
  ∑ u : α, shtarkovPMax P u

/-- Definitional expansion of `shtarkovSum`. -/
lemma shtarkovSum_def [Fintype α] (P : Set (PMF α)) :
    shtarkovSum P = ∑ u : α, shtarkovPMax P u := by rfl

/-- For any nonempty family $P$, $1 \le S_P$. -/
theorem one_le_shtarkovSum [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty) :
    1 ≤ shtarkovSum P := by
  obtain ⟨p, hp⟩ := hP
  rw [shtarkovSum_def, ← p.sum_toReal_eq_one]
  exact Finset.sum_le_sum fun u _ ↦ le_shtarkovPMax hp u

/-- For any nonempty family $P$, $0 < S_P$. -/
theorem shtarkovSum_pos [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty) :
    0 < shtarkovSum P :=
  zero_lt_one.trans_le (one_le_shtarkovSum hP)

/-- For any family $P$ on a finite alphabet $\alpha$, $S_P \le |\alpha|$. -/
theorem shtarkovSum_le_card [Fintype α] (P : Set (PMF α)) :
    shtarkovSum P ≤ Fintype.card α := by
  rw [shtarkovSum_def]
  calc
    ∑ u : α, shtarkovPMax P u ≤ ∑ _u : α, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ shtarkovPMax_le_one P u
    _ = Fintype.card α := by simp

/-- The Shtarkov maximum-likelihood probability mass function $q(u) = p_{\max}(u) / S_P$
(`main.tex`, Section 2.4, Equation (5), lines 236–239). -/
def shtarkovPMF [Fintype α] (P : Set (PMF α)) (hP : P.Nonempty) : PMF α :=
  ⟨fun u ↦ ENNReal.ofReal (shtarkovPMax P u / shtarkovSum P), by
    have hS : 0 < shtarkovSum P := shtarkovSum_pos hP
    have hsum : (∑ u : α, ENNReal.ofReal (shtarkovPMax P u / shtarkovSum P)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ div_nonneg (shtarkovPMax_nonneg P u) hS.le),
        ← Finset.sum_div, ← shtarkovSum_def, div_self hS.ne', ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Pointwise evaluation of `shtarkovPMF` in `ℝ≥0∞`. -/
lemma shtarkovPMF_apply [Fintype α] (P : Set (PMF α)) (hP : P.Nonempty) (u : α) :
    shtarkovPMF P hP u = ENNReal.ofReal (shtarkovPMax P u / shtarkovSum P) := by rfl

/-- Pointwise evaluation of `(shtarkovPMF P hP u).toReal` (`main.tex`, Equation (5)). -/
@[simp, grind =]
theorem toReal_shtarkovPMF_apply [Fintype α] (P : Set (PMF α)) (hP : P.Nonempty) (u : α) :
    (shtarkovPMF P hP u).toReal = shtarkovPMax P u / shtarkovSum P := by
  rw [shtarkovPMF_apply, ENNReal.toReal_ofReal (div_nonneg (shtarkovPMax_nonneg P u)
    (shtarkovSum_pos hP).le)]

/-- Equation (6) (`\label{q}`, `main.tex` lines 241–244) in multiplicative form: for every
$p \in P$ and $u \in \alpha$, $(p\ u).\mathrm{toReal} \le S_P \cdot (q\ u).\mathrm{toReal}$. -/
theorem le_shtarkovSum_mul_shtarkovPMF [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty)
    {p : PMF α} (hp : p ∈ P) (u : α) :
    (p u).toReal ≤ shtarkovSum P * (shtarkovPMF P hP u).toReal := by
  rw [toReal_shtarkovPMF_apply, mul_div_cancel₀ _ (shtarkovSum_pos hP).ne']
  exact le_shtarkovPMax hp u

/-- Equation (6) (`\label{q}`, `main.tex` lines 241–244) in ratio form: for every $p \in P$ and
$u \in \alpha$, $(p\ u).\mathrm{toReal} / (q\ u).\mathrm{toReal} \le S_P$. -/
theorem div_shtarkovPMF_le_shtarkovSum [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty)
    {p : PMF α} (hp : p ∈ P) (u : α) :
    (p u).toReal / (shtarkovPMF P hP u).toReal ≤ shtarkovSum P := by
  by_cases hq : (shtarkovPMF P hP u).toReal = 0
  · rw [hq, div_zero]
    exact (shtarkovSum_pos hP).le
  · have hq_pos : 0 < (shtarkovPMF P hP u).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
    rw [div_le_iff₀ hq_pos]
    exact le_shtarkovSum_mul_shtarkovPMF hP hp u

/-- If $p \in P$ and $p\ u \neq 0$, then `shtarkovPMF P hP u ≠ 0`. -/
theorem shtarkovPMF_ne_zero_of_mem [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty)
    {p : PMF α} (hp : p ∈ P) {u : α} (hpu : p u ≠ 0) :
    shtarkovPMF P hP u ≠ 0 := by
  intro hzero
  have hpu_pos : 0 < (p u).toReal := ENNReal.toReal_pos hpu (p.apply_ne_top u)
  have hle := le_shtarkovSum_mul_shtarkovPMF hP hp u
  rw [hzero, ENNReal.toReal_zero, mul_zero] at hle
  linarith

/-- For any finite family $P : \mathrm{Finset}(\mathrm{PMF}\ \alpha)$, the Shtarkov sum satisfies
$S_P \le |P|$ (`main.tex`, Section 2.4, line 250). -/
theorem shtarkovSum_coe_finset_le_card [Fintype α] (P : Finset (PMF α)) :
    shtarkovSum (P : Set (PMF α)) ≤ P.card := by
  by_cases hP : P.Nonempty
  · have hle_sum : ∀ u : α, shtarkovPMax (P : Set (PMF α)) u ≤ ∑ p ∈ P, (p u).toReal := by
      intro u
      refine csSup_le (hP.to_set.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact Finset.single_le_sum (f := fun q : PMF α ↦ (q u).toReal)
        (fun q _ ↦ ENNReal.toReal_nonneg) (Finset.mem_coe.mp hp)
    calc
      shtarkovSum (P : Set (PMF α)) = ∑ u : α, shtarkovPMax (P : Set (PMF α)) u := rfl
      _ ≤ ∑ u : α, ∑ p ∈ P, (p u).toReal := Finset.sum_le_sum fun u _ ↦ hle_sum u
      _ = ∑ p ∈ P, ∑ u : α, (p u).toReal := Finset.sum_comm
      _ = P.card := by simp [PMF.sum_toReal_eq_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp [shtarkovSum, shtarkovPMax]

/-- When every symbol $u \in \alpha$ has $q(u) \neq 0$, there exists a Shtarkov prefix-free code
$c_{\mathrm{Sht}} : \alpha \to \mathrm{List}\ \mathrm{Bool}$ (`main.tex`, Section 2.4, lines
246–248) with codeword length $|c_{\mathrm{Sht}}(u)| = \lceil -\log_2 q(u) \rceil_+$. -/
theorem exists_shtarkovPrefixFreeCode [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty)
    (hq : ∀ u : α, shtarkovPMF P hP u ≠ 0) :
    ∃ c : α → List Bool, IsPrefixFreeCode c ∧
      ∀ u : α, (c u).length = ⌈-Real.logb 2 (shtarkovPMF P hP u).toReal⌉₊ := by
  let q := shtarkovPMF P hP
  have hKraft : ∑ u : α, (1 / (Fintype.card Bool : ℝ)) ^ shannonCodeLength 2 q u ≤ 1 := by
    rw [Fintype.card_bool]
    exact sum_one_div_pow_shannonCodeLength_le_one (by decide) hq
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one (shannonCodeLength 2 q) hKraft
  refine ⟨c, hc, fun u ↦ ?_⟩
  rw [hlen u, shannonCodeLength_of_ne_zero 2 (hq u), Real.logb, neg_div]
  rfl

/-- Support-restricted Shtarkov prefix-free code (`main.tex`, Section 2.4, lines 246–248):
for any nonempty family $P$ (even if some $u \in \alpha$ has $q(u) = 0$), there exists an injective
prefix-free code on $\mathrm{supp}(q)$ with codeword length
$|c_{\mathrm{Sht}}(u)| = \lceil -\log_2 q(u) \rceil_+$. -/
theorem exists_shtarkovPrefixFreeCode_support [Fintype α] {P : Set (PMF α)} (hP : P.Nonempty) :
    let q := shtarkovPMF P hP
    ∃ c : q.support → List Bool, IsPrefixFreeCode c ∧
      ∀ u : q.support, (c u).length = ⌈-Real.logb 2 (q u.1).toReal⌉₊ := by
  classical
  let q := shtarkovPMF P hP
  obtain ⟨c, hc, hlen, _⟩ :=
    exists_isPrefixFreeCode_restrictSupport_shannon_bounds (A := Bool) (by decide) q
  refine ⟨c, hc, fun u ↦ ?_⟩
  rw [hlen u, Fintype.card_bool,
    shannonCodeLength_of_ne_zero 2 (q.restrictSupport_apply_ne_zero u), q.restrictSupport_apply,
    Real.logb, neg_div]
  rfl

end ShtarkovDistribution

/-! ### Section 3: Trimmed Shannon Code $\lambda$ (Equation (7)) -/

section TrimmedShannonCode

/-- Codeword length profile for the trimmed Shannon prefix-free code $\lambda$ on $\{0,1\}^n$
associated with a distribution $q : \mathrm{PMF}(\mathrm{Fin}\ n \to \mathrm{Bool})$ (`main.tex`,
Section 3, Equation (7), lines 270–275):
- $\lceil -\log_2 q(u) \rceil_+ + 1$ when $q(u) \neq 0$ (which satisfies
  $|\lambda(u)| < -\log_2 q(u) + 2$), and
- $n + 1$ when $q(u) = 0$. -/
def trimmedShannonLength {n : ℕ} (q : PMF (Fin n → Bool)) (u : Fin n → Bool) : ℕ :=
  if q u = 0 then n + 1 else ⌈-Real.logb 2 (q u).toReal⌉₊ + 1

/-- When $q(u) \neq 0$, `trimmedShannonLength q u` is strictly less than
$-\log_2 (q\ u).\mathrm{toReal} + 2$ (`main.tex`, Equation (7), line 273). -/
theorem trimmedShannonLength_lt_of_ne_zero {n : ℕ} (q : PMF (Fin n → Bool))
    {u : Fin n → Bool} (hu : q u ≠ 0) :
    (trimmedShannonLength q u : ℝ) < -Real.logb 2 (q u).toReal + 2 := by
  have hqu_pos : 0 < (q u).toReal := ENNReal.toReal_pos hu (q.apply_ne_top u)
  have hqu_le1 : (q u).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one u)
  have hneg_nn : 0 ≤ -Real.logb 2 (q u).toReal :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hqu_pos.le hqu_le1)
  simp only [trimmedShannonLength, hu, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hneg_nn]

/-- Pointwise Kraft bound for `trimmedShannonLength q u`:
$(1/2)^{\mathrm{trimmedShannonLength}\ q\ u} \le
  \frac{1}{2} (q\ u).\mathrm{toReal} + (1/2)^{n+1}$. -/
theorem one_div_two_pow_trimmedShannonLength_le {n : ℕ} (q : PMF (Fin n → Bool))
    (u : Fin n → Bool) :
    (1 / 2 : ℝ) ^ trimmedShannonLength q u ≤
      (1 / 2 : ℝ) * (q u).toReal + (1 / 2 : ℝ) ^ (n + 1) := by
  by_cases hu : q u = 0
  · simp [trimmedShannonLength, hu]
  · have hqu_pos : 0 < (q u).toReal := ENNReal.toReal_pos hu (q.apply_ne_top u)
    simp only [trimmedShannonLength, hu, ↓reduceIte]
    set m : ℕ := ⌈-Real.logb 2 (q u).toReal⌉₊
    have hm : -Real.logb 2 (q u).toReal ≤ (m : ℝ) := Nat.le_ceil _
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
      rw [pow_succ', one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    have hrpow : (2 : ℝ) ^ (-(m : ℝ)) ≤ (q u).toReal := by
      rw [← Real.rpow_logb (b := 2) zero_lt_two (by norm_num) hqu_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) * (q u).toReal := by
      rw [hpow]
      linarith
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith

/-- Kraft's inequality holds for `trimmedShannonLength q` on any distribution
$q : \mathrm{PMF}(\mathrm{Fin}\ n \to \mathrm{Bool})$. -/
theorem sum_one_div_two_pow_trimmedShannonLength_le_one {n : ℕ}
    (q : PMF (Fin n → Bool)) :
    ∑ u : Fin n → Bool, (1 / (Fintype.card Bool : ℝ)) ^ trimmedShannonLength q u ≤ 1 := by
  rw [Fintype.card_bool]
  calc
    ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ trimmedShannonLength q u
        ≤ ∑ u : Fin n → Bool, ((1 / 2 : ℝ) * (q u).toReal + (1 / 2 : ℝ) ^ (n + 1)) :=
          Finset.sum_le_sum fun u _ ↦ one_div_two_pow_trimmedShannonLength_le q u
    _ = (1 / 2 : ℝ) * (∑ u : Fin n → Bool, (q u).toReal) +
          (Fintype.card (Fin n → Bool) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
    _ = 1 := by
          rw [q.sum_toReal_eq_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat, pow_succ, one_div_pow, ← mul_assoc ((2 : ℝ) ^ n),
            mul_one_div_cancel (by positivity)]
          norm_num

/-- Existence of the trimmed Shannon prefix-free code $\lambda$ satisfying Equation (7)
(`\label{la}`, `main.tex`, Section 3, lines 270–275): for any
$q : \mathrm{PMF}(\mathrm{Fin}\ n \to \mathrm{Bool})$, there exists a prefix-free code
$\lambda : (\mathrm{Fin}\ n \to \mathrm{Bool}) \to \mathrm{List}\ \mathrm{Bool}$ whose codeword
lengths equal `trimmedShannonLength q u` and satisfy $|\lambda(u)| < -\log_2 q(u) + 2$ whenever
$q(u) \neq 0$. -/
theorem exists_trimmedShannonCode {n : ℕ} (q : PMF (Fin n → Bool)) :
    ∃ c : (Fin n → Bool) → List Bool, IsPrefixFreeCode c ∧
      (∀ u : Fin n → Bool, (c u).length = trimmedShannonLength q u) ∧
      (∀ u : Fin n → Bool, q u ≠ 0 → (c u).length < -Real.logb 2 (q u).toReal + 2) := by
  obtain ⟨c, hc, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one (trimmedShannonLength q)
    (sum_one_div_two_pow_trimmedShannonLength_le_one q)
  refine ⟨c, hc, hlen, fun u hu ↦ ?_⟩
  rw [hlen u]
  exact trimmedShannonLength_lt_of_ne_zero q hu

/-- Chosen trimmed Shannon prefix-free code $\lambda$ for a reference distribution
$q : \mathrm{PMF}(\mathrm{Fin}\ n \to \mathrm{Bool})$. -/
def trimmedShannonCode {n : ℕ} (q : PMF (Fin n → Bool)) : (Fin n → Bool) → List Bool :=
  (exists_trimmedShannonCode q).choose

/-- `trimmedShannonCode q` is an injective prefix-free code. -/
theorem isPrefixFreeCode_trimmedShannonCode {n : ℕ} (q : PMF (Fin n → Bool)) :
    IsPrefixFreeCode (trimmedShannonCode q) :=
  (exists_trimmedShannonCode q).choose_spec.1

/-- Every codeword of `trimmedShannonCode q` has length `trimmedShannonLength q u`. -/
@[simp, grind =]
theorem length_trimmedShannonCode {n : ℕ} (q : PMF (Fin n → Bool)) (u : Fin n → Bool) :
    (trimmedShannonCode q u).length = trimmedShannonLength q u :=
  (exists_trimmedShannonCode q).choose_spec.2.1 u

/-- Equation (7) (`\label{la}`, `main.tex` line 273) for `trimmedShannonCode q`: whenever
$q(u) \neq 0$, $|\lambda(u)| < -\log_2 q(u) + 2$. -/
theorem length_trimmedShannonCode_lt_of_ne_zero {n : ℕ} (q : PMF (Fin n → Bool))
    {u : Fin n → Bool} (hu : q u ≠ 0) :
    ((trimmedShannonCode q u).length : ℝ) < -Real.logb 2 (q u).toReal + 2 :=
  (exists_trimmedShannonCode q).choose_spec.2.2 u hu

end TrimmedShannonCode

/-! ### Section 3: Randomized Prefix-Padding Bloat Map $\phi$ (Equation (8)) -/

section PrefixPadBloatMap

/-- By Kraft's inequality, any injective prefix-free binary code `c` on `Fin n → Bool` has maximum
codeword length $n^* = \max_{u \in \{0,1\}^n} |c(u)| \ge n$ (`main.tex`, Section 3, line 281). -/
theorem le_sup_length_of_isPrefixFreeCode {n : ℕ} {c : (Fin n → Bool) → List Bool}
    (hc : IsPrefixFreeCode c) :
    n ≤ Finset.univ.sup fun u ↦ (c u).length := by
  let nStar := Finset.univ.sup fun u ↦ (c u).length
  by_contra! hlt
  have hpow : (2 : ℝ) ^ nStar < (2 : ℝ) ^ n :=
    pow_lt_pow_right₀ (by norm_num) hlt
  have h1 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ nStar ≤
      ∑ u : Fin n → Bool, (1 / (Fintype.card Bool : ℝ)) ^ (c u).length := by
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp
    rw [← hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Fintype.card_bool]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Finset.le_sup (f := fun u : Fin n → Bool ↦ (c u).length) (Finset.mem_univ u))
  have h2 := h1.trans hc.sum_one_div_card_pow_length_le_one
  have h3 : (1 : ℝ) < (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ nStar := by
    rw [one_div_pow, mul_one_div]
    exact (one_lt_div (by positivity)).mpr hpow
  linarith

/-- Appending an $(n^* - |l|)$-bit word `r` to a binary prefix `l : List Bool` of length at most
$n^*$ to form an $n^*$-bit word `Fin nStar → Bool` (`main.tex`, Equation (8),
line 282). -/
def appendPadBits {nStar : ℕ} (l : List Bool) (hl : l.length ≤ nStar)
    (r : Fin (nStar - l.length) → Bool) (i : Fin nStar) : Bool :=
  if h : i.1 < l.length then l[i.1]
  else r ⟨i.1 - l.length, by omega⟩

/-- For fixed prefix `l`, `appendPadBits l hl` is injective in the padding bits `r`. -/
theorem appendPadBits_injective {nStar : ℕ} (l : List Bool) (hl : l.length ≤ nStar) :
    Function.Injective (appendPadBits l hl) := by
  intro r₁ r₂ h
  ext j
  have hij := congrFun h ⟨l.length + j.1, by omega⟩
  have hnot : ¬ (l.length + j.1 < l.length) := by omega
  simpa [appendPadBits, hnot] using hij

/-- The prefix `l` is a list prefix of `List.ofFn (appendPadBits l hl r)`. -/
theorem prefix_ofFn_appendPadBits {nStar : ℕ} (l : List Bool) (hl : l.length ≤ nStar)
    (r : Fin (nStar - l.length) → Bool) :
    l <+: List.ofFn (appendPadBits l hl r) := by
  rw [← List.take_append_drop l.length (List.ofFn (appendPadBits l hl r))]
  refine ⟨List.drop l.length (List.ofFn (appendPadBits l hl r)), ?_⟩
  congr 1
  refine List.ext_getElem (by simp [hl]) fun i hi₁ hi₂ ↦ ?_
  simp [appendPadBits, hi₁]

private lemma eq_of_prefix_of_isPrefixFreeCode {X A : Type*} {c : X → List A}
    (hc : IsPrefixFreeCode c) {x₁ x₂ : X} {w : List A}
    (h₁ : c x₁ <+: w) (h₂ : c x₂ <+: w) : x₁ = x₂ := by
  rcases h₁ with ⟨t₁, rfl⟩
  rcases h₂ with ⟨t₂, heq⟩
  rcases List.append_eq_append_iff.mp heq with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · exact (isPrefixFreeCode_iff_forall_prefix.mp hc x₂ x₁ ⟨s, hs.symm⟩).symm
  · exact isPrefixFreeCode_iff_forall_prefix.mp hc x₁ x₂ ⟨s, hs.symm⟩

/-- Randomized prefix-padding transition $\phi(u) = c(u) r_{|u|}$ (`main.tex`, Section 3,
Equation (8), line 282), extending each codeword $c(u)$ by $n^* - |c(u)|$
uniformly random bits. -/
def prefixPadPhi {n nStar : ℕ} (c : (Fin n → Bool) → List Bool)
    (hle : ∀ u, (c u).length ≤ nStar) (u : Fin n → Bool) : PMF (Fin nStar → Bool) :=
  (PMF.uniformFintype (Fin (nStar - (c u).length) → Bool)).map (appendPadBits (c u) (hle u))

/-- Left-inverse decoder $\phi^{-1} : \{0,1\}^{n^*} \to \{0,1\}^n$ recovering the unique source
word $u \in \{0,1\}^n$ whose codeword $c(u)$ is a prefix of $v$. -/
def prefixPadPhiInv {n nStar : ℕ} (c : (Fin n → Bool) → List Bool)
    (v : Fin nStar → Bool) : Fin n → Bool :=
  if h : ∃ u : Fin n → Bool, c u <+: List.ofFn v then h.choose else fun _ ↦ false

/-- Bundled `RandomizedBloatMap n nStar` induced by an injective prefix-free code
$c : \{0,1\}^n \to \{0,1\}^*$ (`main.tex`, Section 3, Equation (8),
lines 279–284). -/
def prefixPadBloatMap {n nStar : ℕ} (hn : n ≤ nStar)
    (c : (Fin n → Bool) → List Bool) (hc : IsPrefixFreeCode c)
    (hle : ∀ u, (c u).length ≤ nStar) : RandomizedBloatMap n nStar where
  le_nStar := hn
  φ := prefixPadPhi c hle
  φInv := prefixPadPhiInv c
  φInv_mem_support u v hv := by
    classical
    rw [prefixPadPhi, PMF.mem_support_map_iff] at hv
    obtain ⟨r, _, rfl⟩ := hv
    have hpref : c u <+: List.ofFn (appendPadBits (c u) (hle u) r) :=
      prefix_ofFn_appendPadBits (c u) (hle u) r
    have hex : ∃ u' : Fin n → Bool, c u' <+: List.ofFn (appendPadBits (c u) (hle u) r) :=
      ⟨u, hpref⟩
    simp only [prefixPadPhiInv, hex, ↓reduceDIte]
    exact eq_of_prefix_of_isPrefixFreeCode hc hex.choose_spec hpref

/-- For every $v$ in the support of `prefixPadPhi c hle u`, the transition probability is
$(2 : \mathbb{R})^{-((n^* : \mathbb{R}) - |c(u)|)}$. -/
theorem toReal_prefixPadPhi_of_mem_support {n nStar : ℕ}
    (c : (Fin n → Bool) → List Bool) (hle : ∀ u, (c u).length ≤ nStar)
    (u : Fin n → Bool) {v : Fin nStar → Bool} (hv : v ∈ (prefixPadPhi c hle u).support) :
    (prefixPadPhi c hle u v).toReal =
      (2 : ℝ) ^ (-((nStar : ℝ) - ((c u).length : ℝ))) := by
  rw [prefixPadPhi, PMF.mem_support_map_iff] at hv
  obtain ⟨r, _, rfl⟩ := hv
  have happ : prefixPadPhi c hle u (appendPadBits (c u) (hle u) r) =
      PMF.uniformFintype (Fin (nStar - (c u).length) → Bool) r := by
    rw [prefixPadPhi, PMF.map_apply, tsum_eq_single r]
    · simp
    · intro r' hr'
      have hne : appendPadBits (c u) (hle u) r ≠ appendPadBits (c u) (hle u) r' :=
        (appendPadBits_injective (c u) (hle u)).ne hr'.symm
      simp [hne]
  rw [happ, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, Nat.cast_sub (hle u)]

/-- Exact point-mass formula for the transformed distribution $\pi_p$ under `prefixPadBloatMap`
(`main.tex`, Section 3, line 326): for every $v \in \mathrm{support}(\phi(u))$,
$\pi_p(v) = p(u) \cdot 2^{-(n^* - |c(u)|)}$. -/
theorem toReal_transformedPMF_prefixPadBloatMap_of_mem_support {n nStar : ℕ}
    (hn : n ≤ nStar) (c : (Fin n → Bool) → List Bool) (hc : IsPrefixFreeCode c)
    (hle : ∀ u, (c u).length ≤ nStar) (p : PMF (Fin n → Bool))
    (u : Fin n → Bool) {v : Fin nStar → Bool}
    (hv : v ∈ ((prefixPadBloatMap hn c hc hle).φ u).support) :
    ((prefixPadBloatMap hn c hc hle).transformedPMF p v).toReal =
      (p u).toReal * (2 : ℝ) ^ (-((nStar : ℝ) - ((c u).length : ℝ))) := by
  rw [(prefixPadBloatMap hn c hc hle).toReal_transformedPMF_apply_of_mem_support p hv]
  congr 1
  exact toReal_prefixPadPhi_of_mem_support c hle u hv

end PrefixPadBloatMap

/-! ### Section 3: Proof of Theorem 3 ($cipher_{c\&r}$ for Unknown Statistics) and Section 4 -/

section Theorem3

/-- Maximum codeword length $n^* = \max_{u \in \{0,1\}^n} |\lambda(u)|$ of the trimmed Shannon
code associated with the Shtarkov distribution of a nonempty family $P$ (`main.tex`, Section 3,
line 281). -/
def universalNStar {n : ℕ} (P : Set (PMF (Fin n → Bool))) (hP : P.Nonempty) : ℕ :=
  Finset.univ.sup fun u ↦ (trimmedShannonCode (shtarkovPMF P hP) u).length

/-- By Kraft's inequality, $n \le \mathrm{universalNStar}\ P\ hP$. -/
theorem le_universalNStar {n : ℕ} (P : Set (PMF (Fin n → Bool))) (hP : P.Nonempty) :
    n ≤ universalNStar P hP :=
  le_sup_length_of_isPrefixFreeCode (isPrefixFreeCode_trimmedShannonCode (shtarkovPMF P hP))

/-- The universal Shtarkov–Shannon randomized bloat map
$\phi : \{0,1\}^n \to \mathrm{PMF}(\{0,1\}^{n^*})$ constructed in Section 3 (`main.tex`,
Equations (7)–(8), lines 270–284) for a nonempty family $P$ of distributions on $\{0,1\}^n$. -/
def universalBloatMap {n : ℕ} (P : Set (PMF (Fin n → Bool))) (hP : P.Nonempty) :
    RandomizedBloatMap n (universalNStar P hP) :=
  prefixPadBloatMap (le_universalNStar P hP)
    (trimmedShannonCode (shtarkovPMF P hP))
    (isPrefixFreeCode_trimmedShannonCode (shtarkovPMF P hP))
    (fun u ↦ Finset.le_sup
      (f := fun u : Fin n → Bool ↦ (trimmedShannonCode (shtarkovPMF P hP) u).length)
      (Finset.mem_univ u))

/-- Key min-entropy deficit bound of Section 3 (`main.tex`, line 336): for every distribution
$p \in P$, the transformed distribution
$\pi_p = (\mathrm{universalBloatMap}\ P\ hP).\mathrm{transformedPMF}\ p$ on $\{0,1\}^{n^*}$
satisfies $n^* - h_{\min}(\pi_p) \le \log_2 S_P + 2$. -/
theorem transformedPMF_deficit_le_logb_shtarkovSum_add_two {n : ℕ}
    {P : Set (PMF (Fin n → Bool))} (hP : P.Nonempty) {p : PMF (Fin n → Bool)} (hp : p ∈ P) :
    (universalNStar P hP : ℝ) -
      pmfMinEntropyBits ((universalBloatMap P hP).transformedPMF p) ≤
      Real.logb 2 (shtarkovSum P) + 2 := by
  let B := universalBloatMap P hP
  let nStar := universalNStar P hP
  let q := shtarkovPMF P hP
  let c := trimmedShannonCode q
  have hk : IsMinEntropySource ((nStar : ℝ) - Real.logb 2 (shtarkovSum P) - 2)
      (B.transformedPMF p) := by
    rw [isMinEntropySource_iff_forall_le]
    intro v
    by_cases hv : v ∈ (B.φ (B.φInv v)).support
    · set u := B.φInv v
      have hval : (B.transformedPMF p v).toReal =
          (p u).toReal * (2 : ℝ) ^ (-((nStar : ℝ) - ((c u).length : ℝ))) :=
        toReal_transformedPMF_prefixPadBloatMap_of_mem_support (le_universalNStar P hP)
          c (isPrefixFreeCode_trimmedShannonCode q)
          (fun u' ↦ Finset.le_sup (f := fun u' : Fin n → Bool ↦ (c u').length)
            (Finset.mem_univ u')) p u hv
      rw [hval]
      by_cases hpu : p u = 0
      · simp only [hpu, ENNReal.toReal_zero, zero_mul]
        positivity
      · have hqu : q u ≠ 0 := shtarkovPMF_ne_zero_of_mem hP hp hpu
        have hqu_pos : 0 < (q u).toReal := ENNReal.toReal_pos hqu (q.apply_ne_top u)
        have hS_pos : 0 < shtarkovSum P := shtarkovSum_pos hP
        have hlen_lt : ((c u).length : ℝ) < -Real.logb 2 (q u).toReal + 2 :=
          length_trimmedShannonCode_lt_of_ne_zero q hqu
        have hexp_le : (2 : ℝ) ^ (-((nStar : ℝ) - ((c u).length : ℝ))) ≤
            (2 : ℝ) ^ (-(nStar : ℝ) - Real.logb 2 (q u).toReal + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hp_le : (p u).toReal ≤ shtarkovSum P * (q u).toReal :=
          le_shtarkovSum_mul_shtarkovPMF hP hp u
        have hq_rpow : (q u).toReal = (2 : ℝ) ^ (Real.logb 2 (q u).toReal) :=
          (Real.rpow_logb (b := 2) zero_lt_two (by norm_num) hqu_pos).symm
        have hS_rpow : shtarkovSum P = (2 : ℝ) ^ (Real.logb 2 (shtarkovSum P)) :=
          (Real.rpow_logb (b := 2) zero_lt_two (by norm_num) hS_pos).symm
        calc
          (p u).toReal * (2 : ℝ) ^ (-((nStar : ℝ) - ((c u).length : ℝ)))
              ≤ (shtarkovSum P * (q u).toReal) *
                  (2 : ℝ) ^ (-(nStar : ℝ) - Real.logb 2 (q u).toReal + 2) :=
                mul_le_mul hp_le hexp_le (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ (Real.logb 2 (shtarkovSum P)) *
                (2 : ℝ) ^ (Real.logb 2 (q u).toReal)) *
                  (2 : ℝ) ^ (-(nStar : ℝ) - Real.logb 2 (q u).toReal + 2) := by
                rw [← hS_rpow, ← hq_rpow]
          _ = (2 : ℝ) ^ (-((nStar : ℝ) - Real.logb 2 (shtarkovSum P) - 2)) := by
                rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
                congr 1
                ring
    · rw [PMF.mem_support_iff, not_not] at hv
      have hzero : B.transformedPMF p v = 0 := by
        rw [RandomizedBloatMap.transformedPMF_apply, hv, mul_zero]
      rw [hzero, ENNReal.toReal_zero]
      positivity
  have hk' : (nStar : ℝ) - Real.logb 2 (shtarkovSum P) - 2 ≤
      pmfMinEntropyBits (B.transformedPMF p) :=
    (isMinEntropySource_iff _ _).mp hk
  linarith

/-- The universal compression-and-randomization symmetric cipher $cipher_{c\&r}$ of Section 3
(`main.tex`, Theorem 3, lines 287–310) for $n$-bit messages ($n > 0$), a nonempty family $P$ of
source distributions on $\{0,1\}^n$, and a $k$-bit secret key. -/
def universalCipher {n : ℕ} (hn : 0 < n) (P : Set (PMF (Fin n → Bool))) (hP : P.Nonempty)
    (k : ℕ) : SymmetricCipher n k (2 * universalNStar P hP) :=
  compressAndRandomizeCipher (universalBloatMap P hP)
    (rwdsCipher (universalNStar P hP) k (hn.trans_le (le_universalNStar P hP)))

/-- **Theorem 3** (`main.tex`, Section 3, lines 302–310, matching Equation (9)):
suppose $P$ is a nonempty family of probability distributions on $\{0,1\}^n$ ($n > 0$) with
Shtarkov sum $S_P = \mathrm{shtarkovSum}\ P$, and let $\epsilon > 0$. Then:
i) for any key length $k$ with $\log_2 S_P + 2 \log_2(1/\epsilon) + 2 \le k$ (covering both the
   literal statement threshold $\lceil \log_2 S_P \rceil + 2 \log_2(1/\epsilon) + 2$ on lines
   289–291 and 307 and the proof threshold $+ 4$ on line 339), `universalCipher hn P hP k` is
   $\epsilon$-entropically secure for $P$; and
ii) for any key length $k$ with $\log_2 S_P + 2 \log_2(1/\epsilon) + 6 \le k$ (covering both the
    literal statement threshold $+ 6$ on lines 289–291 and 309 and the proof threshold $+ 8$ on
    line 342), `universalCipher hn P hP k` is $\epsilon$-indistinguishable for $P$. -/
theorem theorem_3_universal_cipher {n : ℕ} (hn : 0 < n)
    {P : Set (PMF (Fin n → Bool))} (hP : P.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (∀ k : ℕ, Real.logb 2 (shtarkovSum P) + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ) →
      IsEntropicallySecure ε P (universalCipher hn P hP k).toRandomMap) ∧
    (∀ k : ℕ, Real.logb 2 (shtarkovSum P) + 2 * Real.logb 2 (1 / ε) + 6 ≤ (k : ℝ) →
      IsIndistinguishable ε P (universalCipher hn P hP k).toRandomMap) := by
  have hΔ : ∀ p ∈ P,
      (universalNStar P hP : ℝ) -
        pmfMinEntropyBits ((universalBloatMap P hP).transformedPMF p) ≤
        Real.logb 2 (shtarkovSum P) + 2 :=
    fun _ hp ↦ transformedPMF_deficit_le_logb_shtarkovSum_add_two hP hp
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact compressAndRandomizeCipher_rwds_isEntropicallySecure_of_le hn (universalBloatMap P hP)
      hε hΔ (by linarith)
  · exact compressAndRandomizeCipher_rwds_isIndistinguishable_of_le hn (universalBloatMap P hP)
      hε hΔ (by linarith)

/-- Literal ceiling form of **Theorem 3** and Equation (9) (`\label{klength}`, `main.tex`
lines 289–291, 307–309) with $\lceil \log_2 S_P \rceil_+ + 2 \log_2(1/\epsilon) + 2$ (resp.
$+ 6$). -/
theorem theorem_3_universal_cipher_ceil {n : ℕ} (hn : 0 < n)
    {P : Set (PMF (Fin n → Bool))} (hP : P.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (∀ k : ℕ, (⌈Real.logb 2 (shtarkovSum P)⌉₊ : ℝ) + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ) →
      IsEntropicallySecure ε P (universalCipher hn P hP k).toRandomMap) ∧
    (∀ k : ℕ, (⌈Real.logb 2 (shtarkovSum P)⌉₊ : ℝ) + 2 * Real.logb 2 (1 / ε) + 6 ≤ (k : ℝ) →
      IsIndistinguishable ε P (universalCipher hn P hP k).toRandomMap) := by
  have hceil : Real.logb 2 (shtarkovSum P) ≤ (⌈Real.logb 2 (shtarkovSum P)⌉₊ : ℝ) :=
    Nat.le_ceil _
  obtain ⟨h1, h2⟩ := theorem_3_universal_cipher hn hP hε
  refine ⟨fun k hk ↦ h1 k (by linarith), fun k hk ↦ h2 k (by linarith)⟩

/-- Proof-threshold specialization of **Theorem 3** (`main.tex` lines 339 and 342) with
$\lceil \log_2 S_P \rceil_+ + 2 \log_2(1/\epsilon) + 4$ (resp. $+ 8$), derived directly from
Theorem 2 (`theorem_2_compress_and_randomize`). -/
theorem theorem_3_universal_cipher_proof_bounds {n : ℕ} (hn : 0 < n)
    {P : Set (PMF (Fin n → Bool))} (hP : P.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (∀ k : ℕ, (⌈Real.logb 2 (shtarkovSum P)⌉₊ : ℝ) + 2 * Real.logb 2 (1 / ε) + 4 ≤ (k : ℝ) →
      IsEntropicallySecure ε P (universalCipher hn P hP k).toRandomMap) ∧
    (∀ k : ℕ, (⌈Real.logb 2 (shtarkovSum P)⌉₊ : ℝ) + 2 * Real.logb 2 (1 / ε) + 8 ≤ (k : ℝ) →
      IsIndistinguishable ε P (universalCipher hn P hP k).toRandomMap) := by
  obtain ⟨h1, h2⟩ := theorem_3_universal_cipher_ceil hn hP hε
  refine ⟨fun k hk ↦ h1 k (by linarith), fun k hk ↦ h2 k (by linarith)⟩

/-- **Section 4 Finite-Family Universal Cipher Corollary** (`main.tex`, Section 2.4 line 250
and Section 4 lines 348–351): for any nonempty finite family
$P : \mathrm{Finset}(\mathrm{PMF}(\mathrm{Fin}\ n \to \mathrm{Bool}))$ ($n > 0$) and $\epsilon > 0$,
`universalCipher` is $\epsilon$-entropically secure whenever
$\log_2 |P| + 2 \log_2(1/\epsilon) + 2 \le k$ and $\epsilon$-indistinguishable whenever
$\log_2 |P| + 2 \log_2(1/\epsilon) + 6 \le k$, with secret key length bound depending only on
$|P|$ and $\epsilon$ and completely independent of the message length $n$. -/
theorem universalCipher_finite_family {n : ℕ} (hn : 0 < n)
    {P : Finset (PMF (Fin n → Bool))} (hP : P.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (∀ k : ℕ, Real.logb 2 (P.card : ℝ) + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ) →
      IsEntropicallySecure ε (P : Set (PMF (Fin n → Bool)))
        (universalCipher hn (P : Set (PMF (Fin n → Bool))) hP.to_set k).toRandomMap) ∧
    (∀ k : ℕ, Real.logb 2 (P.card : ℝ) + 2 * Real.logb 2 (1 / ε) + 6 ≤ (k : ℝ) →
      IsIndistinguishable ε (P : Set (PMF (Fin n → Bool)))
        (universalCipher hn (P : Set (PMF (Fin n → Bool))) hP.to_set k).toRandomMap) := by
  have hlog : Real.logb 2 (shtarkovSum (P : Set (PMF (Fin n → Bool)))) ≤
      Real.logb 2 (P.card : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (shtarkovSum_pos hP.to_set)
      (shtarkovSum_coe_finset_le_card P)
  obtain ⟨h1, h2⟩ := theorem_3_universal_cipher hn hP.to_set hε
  refine ⟨fun k hk ↦ h1 k (by linarith), fun k hk ↦ h2 k (by linarith)⟩

/-- Non-vacuity witness for **Theorem 3** and **Section 4**: on the 2-element family
`P = {example2Dist, PMF.uniformFintype (Fin 2 → Bool)}` over $\{0,1\}^2$ with $\epsilon = 1/4$,
`universalCipher` is $(1/4)$-entropically secure with key length $k = 7$ and
$(1/4)$-indistinguishable with key length $k = 11$. -/
theorem universalCipher_finite_family_witness :
    let P : Set (PMF (Fin 2 → Bool)) := {example2Dist, PMF.uniformFintype (Fin 2 → Bool)}
    have hP : P.Nonempty := ⟨example2Dist, by simp [P]⟩;
    IsEntropicallySecure (1 / 4 : ℝ) P
      (universalCipher (by decide) P hP 7).toRandomMap ∧
    IsIndistinguishable (1 / 4 : ℝ) P
      (universalCipher (by decide) P hP 11).toRandomMap := by
  classical
  dsimp only
  let P : Set (PMF (Fin 2 → Bool)) := {example2Dist, PMF.uniformFintype (Fin 2 → Bool)}
  let Pf : Finset (PMF (Fin 2 → Bool)) := {example2Dist, PMF.uniformFintype (Fin 2 → Bool)}
  have hP : P.Nonempty := ⟨example2Dist, by simp [P]⟩
  have hPf_coe : (Pf : Set (PMF (Fin 2 → Bool))) = P := by simp [Pf, P]
  have hcard : (Pf.card : ℝ) ≤ 2 := by
    have hc : Pf.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast hc
  have hS_le : shtarkovSum P ≤ 2 := by
    rw [← hPf_coe]
    exact (shtarkovSum_coe_finset_le_card Pf).trans hcard
  have hlogS : Real.logb 2 (shtarkovSum P) ≤ 1 := by
    calc
      Real.logb 2 (shtarkovSum P) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le (by norm_num) (shtarkovSum_pos hP) hS_le
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog_eps : Real.logb 2 (1 / (1 / 4 : ℝ)) = 2 := by
    have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow zero_lt_two (by norm_num)]
  obtain ⟨h1, h2⟩ := theorem_3_universal_cipher (by decide) hP (ε := (1 / 4 : ℝ)) (by norm_num)
  exact ⟨h1 7 (by linarith), h2 11 (by linarith)⟩

/-- Counterexample to the intermediate sign-inverted inequality
$h_{\min}(\pi_p) \ge \log_2 S_P + 2 - n^*$ at `main.tex:335` (`arXiv:2303.15258v1`):
for $n = 2$ and the nonempty family $P = \{\delta_u \mid u \in \{0,1\}^2\}$ of all point-mass
distributions on $\{0,1\}^2$ (so $S_P = 4$ and $\log_2 S_P = 2$),
1) for **every** injective prefix-free code $c$ satisfying Equation (7) (`\label{la}`,
   $|c(u)| < -\log_2 q(u) + 2$), there exists $p \in P$ whose prefix-padded distribution
   $\pi_p$ has $h_{\min}(\pi_p) = 0 < 1 \le \log_2 S_P + 2 - n^*$; and
2) in particular, for `universalBloatMap P hP` and $p = \delta_{00} \in P$,
   $h_{\min}(\pi_p) = 0$ while $\log_2 S_P + 2 - n^* = 1$. -/
theorem erratum_line335_minEntropy_counterexample :
    let P : Set (PMF (Fin 2 → Bool)) := Set.range (PMF.pure : (Fin 2 → Bool) → PMF (Fin 2 → Bool))
    have hP : P.Nonempty := ⟨PMF.pure (fun _ ↦ false), fun _ ↦ false, rfl⟩;
    (∀ (c : (Fin 2 → Bool) → List Bool) (hc : IsPrefixFreeCode c),
      (∀ u : Fin 2 → Bool, shtarkovPMF P hP u ≠ 0 →
        ((c u).length : ℝ) < -Real.logb 2 (shtarkovPMF P hP u).toReal + 2) →
      let nStar := Finset.univ.sup fun u ↦ (c u).length
      let B := prefixPadBloatMap (le_sup_length_of_isPrefixFreeCode hc) c hc
        (fun u ↦ Finset.le_sup (f := fun u : Fin 2 → Bool ↦ (c u).length) (Finset.mem_univ u))
      ∃ p ∈ P,
        pmfMinEntropyBits (B.transformedPMF p) = 0 ∧
        1 ≤ Real.logb 2 (shtarkovSum P) + 2 - (nStar : ℝ) ∧
        ¬ (Real.logb 2 (shtarkovSum P) + 2 - (nStar : ℝ) ≤
          pmfMinEntropyBits (B.transformedPMF p))) ∧
    (let p0 : PMF (Fin 2 → Bool) := PMF.pure (fun _ ↦ false);
      p0 ∈ P ∧
      pmfMinEntropyBits ((universalBloatMap P hP).transformedPMF p0) = 0 ∧
      Real.logb 2 (shtarkovSum P) + 2 - (universalNStar P hP : ℝ) = 1 ∧
      ¬ (Real.logb 2 (shtarkovSum P) + 2 - (universalNStar P hP : ℝ) ≤
        pmfMinEntropyBits ((universalBloatMap P hP).transformedPMF p0))) := by
  dsimp only
  let P : Set (PMF (Fin 2 → Bool)) := Set.range (PMF.pure : (Fin 2 → Bool) → PMF (Fin 2 → Bool))
  have hP : P.Nonempty := ⟨PMF.pure (fun _ ↦ false), fun _ ↦ false, rfl⟩
  have hpmax : ∀ u : Fin 2 → Bool, shtarkovPMax P u = 1 := by
    intro u
    refine le_antisymm (shtarkovPMax_le_one P u) ?_
    have hpu : (PMF.pure u u).toReal = 1 := by simp
    exact hpu ▸ le_shtarkovPMax (Set.mem_range_self u) u
  have hsum : shtarkovSum P = 4 := by
    rw [shtarkovSum_def]
    simp_rw [hpmax]
    simp
  have hlogS : Real.logb 2 (shtarkovSum P) = 2 := by
    rw [hsum]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow zero_lt_two (by norm_num)]
  have hq_toReal : ∀ u : Fin 2 → Bool, (shtarkovPMF P hP u).toReal = 1 / 4 := by
    intro u
    rw [toReal_shtarkovPMF_apply, hpmax, hsum]
  have hq_ne : ∀ u : Fin 2 → Bool, shtarkovPMF P hP u ≠ 0 := by
    intro u hz
    have h0 := congrArg ENNReal.toReal hz
    rw [hq_toReal u, ENNReal.toReal_zero] at h0
    norm_num at h0
  have hlogq : ∀ u : Fin 2 → Bool, -Real.logb 2 (shtarkovPMF P hP u).toReal = 2 := by
    intro u
    rw [hq_toReal u, one_div, Real.logb_inv, neg_neg]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow zero_lt_two (by norm_num)]
  have hmin_pure : ∀ (nStar : ℕ) (c : (Fin 2 → Bool) → List Bool) (hc : IsPrefixFreeCode c)
      (hn : 2 ≤ nStar) (hle : ∀ u, (c u).length ≤ nStar) (u₀ : Fin 2 → Bool)
      (hu₀ : (c u₀).length = nStar),
      pmfMinEntropyBits ((prefixPadBloatMap hn c hc hle).transformedPMF (PMF.pure u₀)) = 0 := by
    intro nStar c hc hn hle u₀ hu₀
    rw [RandomizedBloatMap.transformedPMF_def, PMF.pure_bind]
    dsimp only [prefixPadBloatMap, prefixPadPhi]
    have hsub : nStar - (c u₀).length = 0 := by omega
    let r₀ : Fin (nStar - (c u₀).length) → Bool := fun i ↦ False.elim (by have := i.isLt; omega)
    have hunif : PMF.uniformFintype (Fin (nStar - (c u₀).length) → Bool) = PMF.pure r₀ := by
      ext r
      have hr : r = r₀ := funext fun i ↦ False.elim (by have := i.isLt; omega)
      subst hr
      have hcard1 : Fintype.card (Fin (nStar - (c u₀).length) → Bool) = 1 := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hsub, pow_zero]
      simp [PMF.uniformFintype_apply, hcard1]
    have hmap_pure :
        ((PMF.pure r₀).map (appendPadBits (c u₀) (hle u₀))) =
          PMF.pure (appendPadBits (c u₀) (hle u₀) r₀) := by
      ext v
      rw [PMF.map_apply, tsum_eq_single r₀]
      · simp [PMF.pure_apply]
      · intro r' hr'
        simp [PMF.pure_apply, hr']
    rw [hunif, hmap_pure, pmfMinEntropyBits_pure]
  constructor
  · intro c hc hlen
    let nStar := Finset.univ.sup fun u : Fin 2 → Bool ↦ (c u).length
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2 → Bool)).Nonempty)
      (fun u ↦ (c u).length)
    have hnStar_le : nStar ≤ 3 := by
      refine Finset.sup_le fun u _ ↦ ?_
      have hlt := hlen u (hq_ne u)
      rw [hlogq u] at hlt
      have hnat : ((c u).length : ℝ) < 4 := by linarith
      have : (c u).length < 4 := by exact_mod_cast hnat
      omega
    refine ⟨PMF.pure u₀, Set.mem_range_self u₀, ?_, ?_, ?_⟩
    · exact hmin_pure nStar c hc (le_sup_length_of_isPrefixFreeCode hc)
        (fun u ↦ Finset.le_sup (f := fun u : Fin 2 → Bool ↦ (c u).length) (Finset.mem_univ u))
        u₀ hu₀.symm
    · have h3 : (nStar : ℝ) ≤ 3 := by exact_mod_cast hnStar_le
      linarith
    · rw [hmin_pure nStar c hc (le_sup_length_of_isPrefixFreeCode hc)
        (fun u ↦ Finset.le_sup (f := fun u : Fin 2 → Bool ↦ (c u).length) (Finset.mem_univ u))
        u₀ hu₀.symm]
      have h3 : (nStar : ℝ) ≤ 3 := by exact_mod_cast hnStar_le
      linarith
  · let p0 : PMF (Fin 2 → Bool) := PMF.pure (fun _ ↦ false)
    have hlen3 : ∀ u : Fin 2 → Bool,
        (trimmedShannonCode (shtarkovPMF P hP) u).length = 3 := by
      intro u
      rw [length_trimmedShannonCode, trimmedShannonLength]
      simp only [hq_ne u, ↓reduceIte]
      rw [hlogq u]
      norm_num
    have hNStar3 : universalNStar P hP = 3 := by
      rw [universalNStar]
      simp_rw [hlen3]
      exact Finset.sup_const Finset.univ_nonempty 3
    have hmin0 : pmfMinEntropyBits ((universalBloatMap P hP).transformedPMF p0) = 0 :=
      hmin_pure (universalNStar P hP) (trimmedShannonCode (shtarkovPMF P hP))
        (isPrefixFreeCode_trimmedShannonCode (shtarkovPMF P hP))
        (le_universalNStar P hP)
        (fun u ↦ Finset.le_sup
          (f := fun u : Fin 2 → Bool ↦ (trimmedShannonCode (shtarkovPMF P hP) u).length)
          (Finset.mem_univ u))
        (fun _ ↦ false)
        (by rw [hlen3, hNStar3])
    refine ⟨Set.mem_range_self (fun _ : Fin 2 ↦ false), hmin0, ?_, ?_⟩
    · rw [hlogS, hNStar3]
      norm_num
    · rw [hmin0, hlogS, hNStar3]
      norm_num

end Theorem3

end Papers.arxiv_2303_15258
