# Univalent Functions involving Generalized Hypergeometric Series (`arXiv:2308.04165v1`)

## Source & Attribution

- **Title**: *Univalent Functions involving Generalized Hypergeometric Series*
- **Author(s)**: K. Chandrasekran, D. J. Prabhakaran
- **Copyright**: Copyright © 2023 K. Chandrasekran, D. J. Prabhakaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04165 (`arXiv:2308.04165v1`, `2023-08-08`); arXiv math.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all 45 compiled items (definitions, preliminaries, summation formulas, moment identities, inclusion theorems, and `λ = 0` corollaries) in `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), formalized inside `namespace Papers.«arxiv-2308.04165»` on canonical shared carriers (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.hadamardProd`, `Complex.taylorCoeffZero`, `Complex.IsNonnegativeTaylor`, `Complex.IsLambdaUpperStarlike`, `Complex.IsLambdaUpperConvex`, `Complex.IsLambdaUpperStarlikePos`, `Complex.IsLambdaUpperConvexPos`, `Complex.IsUpperStarlikeOfOrder`, `Complex.IsUpperConvexOfOrder`, `Complex.IsDixitPalClass`, `Hypergeometric.generalized`, and `Hypergeometric.generalizedCoeff`).

All declarations are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms. Several compiled statements in the preprint contain omitted domain bounds, sign/parameter shifts, or divergent series expressions; every discrepancy is documented with a compiling genuine-carrier counterexample and sharp repair in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2308.04165.lean`](Papers/arxiv_2308_04165/) | Root export umbrella for `Papers.«arxiv-2308.04165»` |
| [`Defs.lean`](Papers/arxiv_2308_04165/Defs.lean) | `seriesFourThree`, `seriesFiveFour`, `zSeriesFourThree`, `zSeriesFiveFour`, `generalizedConvOp`, `convOpFourThree`, `convOpFiveFour`, Euler/Driver/Coffey definitions, analyticity & Taylor coefficients, and Murugusundaramoorthy / Dixit–Pal bridges |
| [`EulerCoffeyIntegrals.lean`](Papers/arxiv_2308_04165/EulerCoffeyIntegrals.lean) | Radial Abel limit, Euler integral for `₂F₁(a, b; c; -1)`, Euler Beta integrals for `₄F₃(1)` and `₅F₄(1)`, positivity & Gamma bounds, terminating Driver–Johnston theorem (`inteq6`), and repaired Coffey–Johnston summation formula (`chp5inteq6`) |
| [`MomentHelpers.lean`](Papers/arxiv_2308_04165/MomentHelpers.lean) | Shared Pochhammer, falling-factorial index-shift, and real/complex `tsum` helpers |
| [`Section2Moments.lean`](Papers/arxiv_2308_04165/Section2Moments.lean) | Repaired Section 2 moment lemma (`lem3eqn1`, parts `(1)–(4)`) in shifted `seriesFourThree` and `eulerIntegral4F3` forms |
| [`CoffeyJohnstonShifts.lean`](Papers/arxiv_2308_04165/CoffeyJohnstonShifts.lean) | Parameter shifts (`+1,+4,+4`, `+2,+8,+8`, `+3,+12,+12`, `-1,-4,-4`) and real-part extraction lemmas for `coffeyJohnstonPrefactor` and `coffeyJohnstonTerm` |
| [`Section3Moments.lean`](Papers/arxiv_2308_04165/Section3Moments.lean) | Repaired Section 3 moment lemma (`chp5lem3eqn1`, parts `(1)–(4)`) using Coffey–Johnston infinite series |
| [`Section2Inclusion.lean`](Papers/arxiv_2308_04165/Section2Inclusion.lean) | Section 2 inclusion theorems (`thm1eqn1`–`thm4eqn0`) and `λ = 0` corollaries (`M(λ, α)` / `N(λ, α)` for complex parameters, iff/inclusion into `M*(λ, α)` / `N*(λ, α)` for real `0 ≤ a, 0 < b`), plus joint non-vacuity witnesses |
| [`Section3Inclusion.lean`](Papers/arxiv_2308_04165/Section3Inclusion.lean) | Section 3 inclusion theorems (`chp5thm1eqn1`–`chp5thm4eqn0`) and `λ = 0` corollaries, plus joint non-vacuity witnesses |
| [`Counterexamples.lean`](Papers/arxiv_2308_04165/Counterexamples.lean) | Genuine-carrier counterexamples backing all entries in [Formalization Notes](#formalization-notes) |

## Formalization Notes

This section records genuine mathematical statement discrepancies identified while formalizing K. Chandrasekran and D. J. Prabhakaran, *"Univalent Functions involving Generalized Hypergeometric Series"* (`arXiv:2308.04165v1`, `2023-08-08`), against compiled `main.tex` (`L1-L1196`). Every non-typographical mathematical discrepancy below occurs under the paper's standing assumptions and is accompanied by a compiling genuine-carrier counterexample in [`Counterexamples.lean`](Papers/arxiv_2308_04165/Counterexamples.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Univalent Subclass Inclusions and Normalization Typos (`L83-L115`, `L248-L282`, `L735-L765`)

- **Compiled claim**: Sections 1–3 state that `M(λ, α)` and `N(λ, α)` (`L102-L113`, `L269-L280`, `L752-L763`), `M(α)` (`L92`, `L257`, `L740`), and Section 3's `V` (`L736`) are subclasses of the univalent class `S` on `𝔻` (assuming only `1 < α ≤ 4/3`, `0 ≤ λ < 1`). Section 3 (`L735`) also prints `f(0) = 1` alongside `f(z) = z + ∑_{n ≥ 2} a_n z^n` (`L734`), and `L269`/`L758` print `α (0 ≤ λ < 1)` for `λ`.
- **Statement discrepancy**: None of `V`, `M*(λ, α)` (even under `(2α - 1)(1 + λ) ≤ 2`), `M(α)` (`λ = 0`), or `N(λ, α)` is contained in `S` on `𝔻` (for `N*(λ, α)`, Sections 1–3 omit explicit sufficient univalence conditions such as `(2α - 1)(1 + λ) ≤ 2`, proved in `Complex.IsLambdaUpperConvexPos.isSchlicht`). Additionally, `L735` contradicts `f(0) = 0` from `L734` (`Complex.IsNormalizedAnalytic` enforces `f(0) = 0`).
- **Counterexamples**: [`exists_isLambdaUpperStarlikePos_not_isSchlicht`](Papers/arxiv_2308_04165/Counterexamples.lean), [`exists_isNonnegativeTaylor_not_isSchlicht`](Papers/arxiv_2308_04165/Counterexamples.lean), [`exists_isUpperStarlikeOfOrder_not_isSchlicht`](Papers/arxiv_2308_04165/Counterexamples.lean), and [`exists_isLambdaUpperConvex_not_isSchlicht`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 2. Murugusundaramoorthy Coefficient Characterizations (`chp1lem1eqn1:L136-L142`, `chp1lem2eqn1:L144-L150`, `lem1eqn1:L334-L340`, `lem2eqn1:L343-L349`, `chp5lem1eqn1:L826-L832`, `chp5lem2eqn1:L835-L841`)

- **Compiled claim**: For `1 < α ≤ 4/3`, `0 ≤ λ < 1`, and `f ∈ V`, `f ∈ M*(λ, α)` (resp. `N*(λ, α)`) iff `∑_{n=2}^∞ [n - (1 + nλ - λ)α] a_n ≤ α - 1` (resp. with extra factor `n`).
- **Statement discrepancy**: When `(2α - 1)(1 + λ) > 2`, the half-plane coefficient `2 - (2α - 1)(1 + λ)` becomes negative (at `α = 4/3, λ = 1/4`, `2 - (2α - 1)(1 + λ) = -1/12 < 0`, even though the `n = 2` series weight `2 - (1 + λ)α = +1/3 > 0`), permitting `f ∈ V` whose weighted sum is `3/10 ≤ 1/3` (`a_2 = 9/10` for `M*`, `a_2 = 9/20` for `N*`) yet `f ∉ M*(λ, α)` and `f ∉ N*(λ, α)` (the ratio real part equals `248/5 > 4/3` at `z = -9/10`).
- **Repair & counterexamples**: `murugu_starlikePos_iff` and `murugu_convexPos_iff` in [`Defs.lean`](Papers/arxiv_2308_04165/Defs.lean) include `(2 * α - 1) * (1 + lam) ≤ 2`; [`murugu_starlike_missing_cond_counterexample`](Papers/arxiv_2308_04165/Counterexamples.lean) and [`murugu_convex_missing_cond_counterexample`](Papers/arxiv_2308_04165/Counterexamples.lean) witness the failure at `λ = 1/4, α = 4/3`.

### 3. Dixit–Pal Boundary `B = A` (`dp01:L118-L120`, `chp5dp01:L767-L769`) and Padmanabhan Remark (`L296`)

- **Compiled claim**: `dp01` (`L119`) and `chp5dp01` (`L768`) state `-1 ≤ B ≤ A ≤ 1` (unlike Section 2 `L286`, which states `-1 ≤ B < A ≤ 1`); the Padmanabhan remark in Section 2 (`L296`) writes `|(f'(z) - 1)/(f'(z) + 1)| < 1` for `τ = 1, A = β, B = -β` (`0 < β ≤ 1`), omitting `< β`.
- **Statement discrepancy**: When `B = A = 1, τ = 1`, `id` makes the Dixit–Pal denominator `0`, and `z ↦ z + (1/2) z^2` has quotient norm `1` at `z = 1/2`. Under `< 1` at `β = 1/10`, `z ↦ z + (2/5) z^2` satisfies `|(f'(z) - 1)/(f'(z) + 1)| < 1` on `𝔻` yet fails `R^1(1/10, -1/10)` at `z = 3/4`.
- **Repair & counterexamples**: `Complex.IsDixitPalClass` enforces `B < A` and `Complex.isDixitPalClass_padmanabhan_iff` enforces `< β`; disproofs are [`dixitPal_eq_param_denominator_zero_and_norm_eq_one`](Papers/arxiv_2308_04165/Counterexamples.lean) and [`padmanabhan_remark_lt_one_counterexample`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 4. Driver–Johnston `₄F₃(1)` Summation Formula (`inteq6:L353-L363`)

- **Compiled claim**: States `₄F₃(a, b/3, (b+1)/3, (b+2)/3; c/3, (c+1)/3, (c+2)/3; 1) = (Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))) ∑_{n=0}^∞ ... ₂F₁(-n, b+n; c-a+n; -1)` for all complex `a, b, c` with `Re(c) > Re(b) > 0` and `Re(c - a - b) > 0`.
- **Statement discrepancy**: In the terminating case `a = -N` (`N ∈ ℕ`), the series is finite and exact (`seriesFourThree_one_neg_natCast_eq_driverJohnston`). In the general non-terminating case, the Driver–Johnston infinite series can diverge under `Re(c) > Re(b) > 0, Re(c - a - b) > 0` (at `(a, b, c) = (1, 1, 3)`, `‖driverJohnstonTerm 1 1 3 n‖ ≥ 2^n / (2(n+1))`, which does not tend to `0`).
- **Repair & counterexample**: Convergent Euler Beta representation [`seriesFourThree_one_eq_eulerIntegral4F3`](Papers/arxiv_2308_04165/EulerCoffeyIntegrals.lean) and terminating Driver–Johnston identity [`seriesFourThree_one_neg_natCast_eq_driverJohnston`](Papers/arxiv_2308_04165/EulerCoffeyIntegrals.lean); disproof [`driverJohnston_nonterminating_diverges`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 5. Section 2 Moment Lemma (`lem3eqn1:L369-L417`, parts `(1)–(4)`)

- **Compiled claim**: Parts `(1)–(3)` (`L371-L406`) expand `(n+1)^k`-weighted `₄F₃(1)` sums (`k = 1, 2, 3`) via non-terminating Driver–Johnston series; part `(4)` (`L407-L415`) assumes `a, b, c > 0`, `a ≠ 1`, `b ≠ 1, 2, 3`, `c > max{a + 2, a + b - 1}`, omits `(c - a - 2)` in the shifted Driver–Johnston numerator (`L414`), and pulls `Γ(c)Γ(c - a - b)/(Γ(c - a)Γ(c - b))` outside both the Driver–Johnston sum and `- (c - 3)_3 / ((a - 1)(b - 3)_3)`.
- **Statement discrepancy**: (i) All Driver–Johnston sums in parts `(1)–(4)` diverge for generic positive parameters such as `(1, 1, 6)` (`c > a + b + 3`). (ii) Part `(4)` allows `c = 3` (e.g. `(1/2, 1/2, 3)`), making `(c - 3)_3 = 0` while the true `1/(n+1)` sum is `≥ 1`; omits `c > b` and `c - a - b + 1 > 0`; omits the `(c - a - 2)` numerator factor (`L414` prints `(c - a - 1)(c - a - b)` instead of `(c - a - 2)(c - a - 1)(c - a - b)` when factored by `Γ(c)Γ(c - a - b)/(Γ(c - a)Γ(c - b))`); and erroneously pulls `Γ(c)Γ(c - a - b)/(Γ(c - a)Γ(c - b))` outside `- (c - 3)_3 / ((a - 1)(b - 3)_3)` (`L413-L414`). At `(2, 4, 8)`, both `(5/4)(eulerIntegral4F3 1 1 5).re - 35` (from `(5/3) / driverJohnstonPrefactor 1 1 5 = (5/3)/(4/3) = 5/4`) and the `(c - a - 2)`-restored `5(eulerIntegral4F3 1 1 5).re - 35` remain negative after multiplying by `7`, whereas the true LHS is `≥ 1`.
- **Repair & counterexamples**: [`Section2Moments.lean`](Papers/arxiv_2308_04165/Section2Moments.lean) proves the repaired identities via shifted `seriesFourThree` and `eulerIntegral4F3` with `c > b` (`b > 3, c > b` in part `(4)`) and unscaled boundary term; disproofs [`lem3eqn1_parts1_to_3_divergent`](Papers/arxiv_2308_04165/Counterexamples.lean) and [`lem3eqn1_part4_pole_and_prefactor`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 6. Section 2 Inclusion Theorems (`thm1eqn1:L421-L468`, `thm2eqn1:L470-L556`, `thm3eqn0:L566-L619`, `thm4eqn0:L620-L672`)

- **Compiled claim**: States membership in `M*(λ, α)` / `N*(λ, α)` (and `M*(α)` / `N*(α)` for `λ = 0`) for complex `a, b ∈ ℂ \ {0}`, assuming only `c > |a| + |b| + 1 > 0`, `1 < α ≤ 4/3`, `0 ≤ λ < 1`, using the non-terminating Driver–Johnston sums, writing a minus sign `-` in `thm2eqn1` (`L475`, `L553`), and omitting `|a| ≠ 1`, `|b| > 3`, and `(c - |a| - 2)` in `thm4eqn0` (`L620-L672`).
- **Statement discrepancies**:
  1. Missing `(2α - 1)(1 + λ) ≤ 2` from `lem1eqn1`/`lem2eqn1`.
  2. For non-real `a` or `b` (e.g., `a = i, b = 4, c = 8`), `z F(z)` and `I_3(f)` have non-real Taylor coefficients and fail `V`, hence fail `M*(λ, α)` and `N*(λ, α)`; complex parameters belong to `M(λ, α)` / `N(λ, α)`, while real `a ≥ 0, b > 0` yield `M*(λ, α)` / `N*(λ, α)` iff criteria.
  3. Non-terminating Driver–Johnston sums diverge (repaired via `eulerIntegral4F3`).
  4. `thm2eqn1` (`L470-L556`) requires `c > |a| + |b| + 2` (at `(1/2, 1/2, 5/2)`, the second moment diverges and `z F(z) ∉ N*(0, 4/3)`), and the sign before `(3 - 2αλ - α)` (and `(3 - α)`) must be `+`, not `-`; `L474`/`L552` also misprint `b + |6|` for `|b| + 6`.
  5. `thm4eqn0` & Corollary (`L620-L672`) require `|a| ≠ 1`, `|b| > 3` (both denominators vanish at `a = 1, b = 2, c = 6`), and inherit `lem3eqn1(4)`'s divergent Driver–Johnston series, omitted `(c - |a| - 2)` numerator factor (`L626, L653, L656, L668`), and erroneously factored outer Gamma prefactor around unscaled `-(c - 3)_3 / ((|a| - 1)(|b| - 3)_3)`.
- **Repair & counterexamples**: [`Section2Inclusion.lean`](Papers/arxiv_2308_04165/Section2Inclusion.lean); disproofs [`nonreal_zSeriesFourThree_not_isNonnegativeTaylor`](Papers/arxiv_2308_04165/Counterexamples.lean), [`thm2_missing_conv_bound_counterexample`](Papers/arxiv_2308_04165/Counterexamples.lean), and [`thm4_pole_at_one_and_two`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 7. Coffey–Johnston `₅F₄(1)` Summation Formula (`chp5inteq6:L844-L852`)

- **Compiled claim**: States the Coffey–Johnston identity under `Re(c) > Re(b) > 0` and `Re(c - a - b) > 0`.
- **Statement discrepancy**: Omits `Re(c - 2a - b) > 0`. At `(a, b, c) = (3, 1, 5)` (`0 < b < c`, `c - a - b = 1 > 0`, `c - 2a - b = -2 ≤ 0`), every inner `₂F₁(3, 1 + 2n; 2 + 2n; -1)` series has term norm `≥ 1/2` and diverges, so every summand is `0` while `(seriesFiveFour 3 1 5 1).re ≥ 1`.
- **Repair & counterexample**: [`seriesFiveFour_one_eq_coffeyJohnston`](Papers/arxiv_2308_04165/EulerCoffeyIntegrals.lean) requires `0 < (c - 2 * a - b).re`; disproof [`coffeyJohnston_missing_hyp_counterexample`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 8. Section 3 Moment Lemma (`chp5lem3eqn1:L856-L906`, parts `(1)–(4)`)

- **Compiled claim**: Parts `(1)–(3)` (`L859-L894`) assume only `c > a + b + k` (`k = 1, 2, 3`); part `(4)` (`L895-L904`) assumes `a, b, c > 0`, `a ≠ 1`, `b ≠ 1, 2, 3, 4`, `c > max{a + 3, a + b - 1}`, and writes `binom(-a, n)` and `₂F₁(a, b - 4 + 2n; c - a - 3 + 2n; -1)` without shifting `a` to `a - 1`.
- **Statement discrepancies**:
  1. Parts `(1)–(3)` omit `c > 2a + b + 2k` (`k = 1, 2, 3`); at `(3, 1, 6)` and `(3, 1, 8)`, the inner `₂F₁(..., -1)` series diverge.
  2. Part `(4)` permits `c = 4` (zeroing `(c - 4)_4` at `(1/2, 1/2, 4)`), omits `c > b`, `c > a + b`, and `c - 2a - b + 2 > 0`, omits the `-1` shift on `a` (yielding the wrong series and prefactor), and evaluates negatively at `(2, 5, 10)` while the true LHS is `≥ 1`.
- **Repair & counterexamples**: [`Section3Moments.lean`](Papers/arxiv_2308_04165/Section3Moments.lean) and [`CoffeyJohnstonShifts.lean`](Papers/arxiv_2308_04165/CoffeyJohnstonShifts.lean); disproofs [`chp5lem3eqn1_divergent_at_unconvergent_shift`](Papers/arxiv_2308_04165/Counterexamples.lean) and [`chp5lem3eqn1_part4_pole_and_prefactor`](Papers/arxiv_2308_04165/Counterexamples.lean).

### 9. Section 3 Inclusion Theorems (`chp5thm1eqn1:L908-L953`, `chp5thm2eqn1:L955-L1015`, `chp5thm3eqn0:L1026-L1083`, `chp5thm4eqn0:L1084-L1139`)

- **Compiled claim**: States inclusion in `M*(λ, α)` / `N*(λ, α)` (and `λ = 0` corollaries) for complex `a, b ∈ ℂ \ {0}` with `c > |a| + |b| + 1 > 0`, writing un-normalized `a, b` in the Coffey–Johnston series, printing the Driver–Johnston Gamma prefactor in `chp5thm3eqn0` (`L1030`, `L1078`), and omitting `|a| ≠ 1`, `|b| > 4`, and the `a - 1` shift / unfactored boundary term in `chp5thm4eqn0` (`L1084-L1139`).
- **Statement discrepancies**:
  1. All four theorems and corollaries omit `(2α - 1)(1 + λ) ≤ 2`, fail `∈ V` for non-real `a, b` (`nonreal_zSeriesFiveFour_not_isNonnegativeTaylor` at `a = i, b = 5, c = 12`), use un-normalized `a, b` rather than `|a|, |b|`, and omit `c > 2|a| + |b| + 2k` (`k = 1` in `chp5thm1`/`chp5thm3`, `k = 2` in `chp5thm2`, `k = 0` in `chp5thm4`).
  2. `chp5thm2eqn1` (`L955-L1015`) requires `c > 2|a| + |b| + 4` (even `c > |a| + |b| + 1` fails at `(1/2, 1/2, 5/2)` in [`chp5thm2_missing_conv_bound_counterexample`](Papers/arxiv_2308_04165/Counterexamples.lean); `L963`/`L1013` also have a stray unmatched `)`).
  3. `chp5thm3eqn0` (`L1030`, `L1078`) prints `Γ(c - |a|)` instead of `Γ(|b|)` in the prefactor denominator, differing by `9! / 4! = 15120` at `(2, 5, 12)` ([`chp5thm3_wrong_prefactor_mismatch`](Papers/arxiv_2308_04165/Counterexamples.lean)).
  4. `chp5thm4eqn0` (`L1084-L1139`) requires `|a| ≠ 1` and `|b| > 4` ([`chp5thm4_pole_at_one_and_three`](Papers/arxiv_2308_04165/Counterexamples.lean) at `(1, 3, 8)`), shifts `|a|` to `|a| - 1` in the second Coffey–Johnston sum, and leaves `-(c - 4)_4 / ((|a| - 1)(|b| - 4)_4)` outside the `coffeyJohnstonPrefactor` multiplication.
- **Repair**: [`Section3Inclusion.lean`](Papers/arxiv_2308_04165/Section3Inclusion.lean).
