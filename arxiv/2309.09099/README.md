# Simultaneous Approximation by Operators of Exponential Type

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ulrich Abel, *"Simultaneous approximation by operators of exponential type"* (`arXiv:2309.09099v1`, `arXiv:2309.09099v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Ulrich Abel, *"Simultaneous approximation by operators of exponential type"* (`arXiv:2309.09099v1`).

### 1. Omitted First-Moment Decay Hypothesis in Section 3 (`\ref{condition-central-moments-holhos}`) and Theorem `\ref{th-asymptotic-simultan}`

- **Source location**: `main.tex`, Section 3, Eq. (`\ref{ODE-Holhos}`)–(`\ref{condition-central-moments-holhos}`) (lines 367–396) and Theorem `\ref{th-asymptotic-simultan}` (lines 432–445).
- **Note**: For operators $(S_n)$ satisfying $(S_n f)'(x) = \frac{\lambda_n}{\varphi(x)}\bigl((S_n(\psi_x f))(x) - (S_n \psi_x)(x)(S_n f)(x)\bigr)$ with $S_n e_0 = 1$ and $0 < \alpha < \lambda_n / n < \beta$, the paper states $\mu_{n, s}(x) = O(n^{-\lfloor(s + 1) / 2\rfloor})$ and Theorem `\ref{th-asymptotic-simultan}` without imposing any decay assumption on $\mu_{n, 1}(x) = (S_n \psi_x)(x)$ or its derivatives $\mu_{n, 1}^{(k)}(x)$ (in Holhoș 2019, 2022, $\mu_{n, 1}(x) = O(\lambda_n^{-1})$ is an explicit hypothesis). Indeed, in the paper's own proof (lines 627–628), the estimate $\mu_{n, 1}(x) = O(n^{-1})$ is invoked explicitly.
- **Counterexample (`Papers/arxiv_2309_09099/Counterexamples.lean`)**: `constEvalOp`, `isHolhosExpTypeSeq_constEvalOp`, and `counterexample_holhos_without_mu1_decay` define the positive linear operators $(S_n f)(x) = f(1 / 2)$ on $I = (0, 1)$ with $\varphi(x) = x(1 - x)$ and $\lambda_n = n$. Both sides of Eq. (`\ref{ODE-Holhos}`) vanish identically, so `IsHolhosExpTypeSeq` holds with $1/2 < \lambda_n / n < 2$, yet $\mu_{n, 1}(1 / 4) = 1 / 4 \neq O(n^{-1})$ and for $f(t) = t^3$ at $x = 1 / 4$, $q = 1$, $r = 0$, the asymptotic expansion discrepancy equals $1 / 64 \neq o(n^{-1})$.
- **Amended formalization**: `IsHolhosExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO` (`HolhosOperators.lean`) and `holhos_simultaneous_asymptotic_within` / `holhos_simultaneous_asymptotic` (`SimultaneousAsymptotics.lean`) include $\mu_{n, 1}^{(k)}(x) = O(n^{-1})$ for all $k \in \mathbb{N}_0$ (which vanishes identically for operators of exponential type and holds for Bernstein–Stancu operators).

### 2. Missing Factor `1 / 2` and Unsubstituted Exponent `q` in Corollary `\ref{cor-Holhos-Voro-differentiated}`

- **Source location**: `main.tex`, Section 3, Corollary `\ref{cor-Holhos-Voro-differentiated}` (lines 449–461).
- **Note**: In the $q = 1$ specialization of Theorem `\ref{th-asymptotic-simultan}`, the display prints
  \[
    (S_n f)^{(r)}(x) = \bigl(f(x) + \mu_{n, 1}(x) f'(x) + \mu_{n, 2}(x) f''(x)\bigr)^{(r)} + o(n^{-q}),
  \]
  omitting the factorial denominator $1 / 2! = 1 / 2$ before $\mu_{n, 2}(x) f''(x)$ and leaving the uninstantiated symbol $q$ in $o(n^{-q})$ rather than $o(n^{-1})$.
- **Counterexample (`Papers/arxiv_2309_09099/Counterexamples.lean`)**: `counterexample_cor_holhos_voro_missing_half` shows that for the classical Bernstein operators $B_n$ on $(0, 1)$ at $x = 1 / 2$, $r = 0$, and $f(t) = t^2$, $(B_n f)(1 / 2) = 1 / 4 + 1 / (4n)$, whereas omitting $1 / 2$ yields $1 / 4 + 1 / (2n)$, differing by $-1 / (4n) \neq o(n^{-1})$.
- **Amended formalization**: `holhos_voronovskaja_differentiated` (`SimultaneousAsymptotics.lean`) includes `(2 : ℝ)⁻¹` before $\mu_{n, 2}(y) f''(y)$ and remainder $o(n^{-1})$.

### 3. Missing Second Derivative on `f` in Corollary `\ref{cor-exp-type-Voro-differentiated}`

- **Source location**: `main.tex`, Section 3, Corollary `\ref{cor-exp-type-Voro-differentiated}` (lines 470–479).
- **Note**: The right-hand side is printed as $\frac{1}{2}(\varphi(x) f(x))^{(r)}$ rather than $\frac{1}{2}(\varphi(x) f''(x))^{(r)}$ (line 482 immediately specializes $\varphi(x) = x(1 - x)$ to obtain Floater's formula $\bigl(\frac{x(1 - x) f''(x)}{2}\bigr)^{(r)}$).
- **Counterexample (`Papers/arxiv_2309_09099/Counterexamples.lean`)**: `counterexample_cor_exp_type_voro_missing_second_deriv` verifies that for $B_n$ on $(0, 1)$, $r = 0$, $x = 1 / 2$, and $f(t) = 1$, $\lim_{n \to \infty} n((B_n 1)(1 / 2) - 1) = 0 \neq 1 / 8 = \frac{1}{2} \varphi(1 / 2) f(1 / 2)$.
- **Amended formalization**: `expTypeSeq_voronovskaja_differentiated` (`SimultaneousAsymptotics.lean`) proves the limit $\frac{1}{2}(\varphi(x) f''(x))^{(r)}$.

### 4. Remainder Exponent Scaling for Even `q` in Lemma `\ref{lemma-sikkema}`

- **Source location**: `main.tex`, Section 4, Lemma `\ref{lemma-sikkema}` (lines 492–514).
- **Note**: For an even integer $q \in \mathbb{N}$ under $(L_n \psi_x^s)(x) = O(n^{-\lfloor(s + 1) / 2\rfloor})$ ($0 \le s \le q + 2$), the display (`\ref{sikkema2}`) and line 513 state the remainder rates as $o(n^{-q})$ and $O(n^{-(q + 1)})$ rather than $o(n^{-q / 2})$ and $O(n^{-(q / 2 + 1)})$ (compare Section 3, line 409, where the sum runs up to $2q$ and the remainder is $o(n^{-q})$).
- **Counterexample (`Papers/arxiv_2309_09099/Counterexamples.lean`)**: `counterexample_sikkema_exponent_halving` (building on `bernsteinExpTypeOp_quartic_sikkema_sharpness` in `Sikkema.lean`) shows that for $B_n$ on $(0, 1)$, $x = 1 / 2$, even $q = 2$, and $f(t) = (t - 1 / 2)^4$, the order-$2$ remainder is $\frac{3}{16 n^2} - \frac{1}{8 n^3}$, which is neither $o(n^{-2})$ nor $O(n^{-3})$.
- **Amended formalization**: `PositiveLinearMap.sikkema_asymptotic_even`, `PositiveLinearMap.sikkema_bigO_even` (`PaperLib/Analysis/Approximation/ExponentialType/Sikkema.lean`), `sikkema_asymptotic_paper`, and `sikkema_bigO_paper` (`SimultaneousAsymptotics.lean`).

### 5. Missing Factor `ψ_x^m` in the Second Term of Lemma `\ref{lemma-derivative L psi^m f}`

- **Source location**: `main.tex`, Section 4, Lemma `\ref{lemma-derivative L psi^m f}` (lines 528–537).
- **Note**: The display prints $(S_n \psi_x)(x)(S_n f)(x)$ in place of $(S_n \psi_x)(x)(S_n(\psi_x^m f))(x)$ (setting $f = e_0$ immediately yields Lemma `\ref{lemma-recursive-formula-central-moments}` with $\mu_{n, 1} \mu_{n, s}$).
- **Counterexample (`Papers/arxiv_2309_09099/Counterexamples.lean`)**: `counterexample_lemma_deriv_psi_pow_f` evaluates both sides for the Bernstein–Stancu operator $P_1^{(1, 1)}$ at $m = 1$, $f = 1$, and $x = 1 / 4$, where the true derivative is $-1 / 2$ while the printed formula gives $-3$.
- **Amended formalization**: `IsHolhosExpTypeSeq.hasDerivWithinAt_centerShift_pow_mul` and `IsHolhosExpTypeSeq.derivWithin_centerShift_pow_mul` (`HolhosOperators.lean`).

### 6. Leading-Coefficient Subscripts in Section 2

- **Source location**: `main.tex`, Section 2 (lines 342–345).
- **Note**: Following Eq. (`\ref{representation-mu-by-g}`), the display prints $g_{2s, 2s}(x) = \frac{(2s)!}{2^s s!}\varphi^s(x)$ and $g_{2s + 1, 2s + 1}(x) = \frac{s \cdot (2s + 1)!}{3 \cdot 2^s s!}\varphi^s(x)\varphi'(x)$ with second subscripts $2s$ and $2s + 1$ instead of $s$ and $s + 1$ (for $s \ge 1$, $g_{2s, 2s} = 0$, and the leading $n^{-s}$ and $n^{-(s + 1)}$ coefficients in $\mu_{n, 2s}$ and $\mu_{n, 2s + 1}$ are $g_{2s, s}$ and $g_{2s + 1, s + 1}$).
- **Counterexample (`Papers/arxiv_2309_09099/Counterexamples.lean`)**: `counterexample_leading_coeff_subscript` verifies for $\varphi(x) = x(1 - x)$ and $s = 1$ at $x = 1 / 2$ that $g_{2, 2}(1 / 2) = 0$ while $g_{2, 1}(1 / 2) = 1 / 4$.
- **Amended formalization**: `PositiveLinearMap.expTypeMomentCoeff_two_mul_self` and `PositiveLinearMap.expTypeMomentCoeff_two_mul_add_one` (`PaperLib/Analysis/Approximation/ExponentialType/Moments.lean`).

## Source & Attribution

- **Title**: *Simultaneous approximation by operators of exponential type*
- **Author(s)**: Ulrich Abel
- **Copyright**: Copyright © 2023 Ulrich Abel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.09099 (`arXiv:2309.09099v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, auxiliary lemmas, main theorems, corollaries, concrete Bernstein and Bernstein–Stancu specializations, and counterexamples in `arXiv:2309.09099v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- General reusable prerequisites—pointwise single-point iterated differentiability on intervals, the single-point Leibniz rule, Peano's Taylor theorem (`PaperLib/Analysis/Approximation/ExponentialType/PeanoTaylor.lean`), polynomial-growth continuous algebras $C_s(I)$ and Bernstein–Stancu operators (`PaperLib/Analysis/Approximation/ExponentialType/PolyGrowth.lean`), Sikkema's asymptotic expansion theorem (`PaperLib/Analysis/Approximation/ExponentialType/Sikkema.lean`), and Ismail–May / Volkov operators of exponential type (`PaperLib/Analysis/Approximation/ExponentialType/Moments.lean`)—are proved unconditionally on canonical `Mathlib` types (`PositiveLinearMap`, `Subalgebra`, `ContinuousMap`, `iteratedDerivWithin`, `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`).
- Six minor typographical or omitted-hypothesis discrepancies in `arXiv:2309.09099v1` are amended in the formalized statements and accompanied by compiling counterexamples on genuine approximation operators; see `## Formalization Notes`.

## Source-to-Lean Correspondence (`arXiv:2309.09099v1`)

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Eq. (`\ref{voronovskaja}`): Voronovskaja's formula | `SimultaneousAsymptotics.lean` | `bernstein_voronovskaja` |
| Eq. (`\ref{Bernstein-asymptotic}`): Bernstein asymptotic expansion | `SimultaneousAsymptotics.lean` | `bernstein_asymptotic_expansion` |
| Eq. (`\ref{Floater-Bernstein}`): Floater's differentiated Voronovskaja formula | `SimultaneousAsymptotics.lean` | `bernstein_floater_voronovskaja_differentiated` |
| Section 2, Eq. (`\ref{ODE-exponential-type}`), Eq. (`\ref{recursive-exponential-type}`), Eq. (`\ref{representation-mu-by-g}`): Operators of exponential type and moment expansions | `PaperLib/.../Moments.lean` & `SimultaneousAsymptotics.lean` | `PositiveLinearMap.IsExpTypeSeq`, `PositiveLinearMap.expTypeMomentCoeff`, `expTypeSeq_complete_asymptotic_expansion` |
| Section 3, Eq. (`\ref{ODE-Holhos}`): Holhoș-type differential operator sequences | `HolhosOperators.lean` | `IsHolhosExpTypeSeq`, `IsHolhosExpTypeSeq.of_isExpTypeSeq`, `isHolhosExpTypeSeq_stancuExpTypeOp` |
| Section 3, Eq. (`\ref{condition-central-moments-holhos}`) & quadratic degree bound | `HolhosOperators.lean` | `IsHolhosExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO`, `IsHolhosExpTypeSeq.polyCentralMomentFun_isBigO`, `IsHolhosExpTypeSeq.exists_polynomial_natDegree_le_polyCentralMomentFun` |
| Section 3, Theorem `\ref{th-asymptotic-simultan}`: Term-by-term differentiation of asymptotic expansions | `HolhosInduction.lean` & `SimultaneousAsymptotics.lean` | `holhos_simultaneous_induction`, `holhos_simultaneous_asymptotic_within`, `holhos_simultaneous_asymptotic`, `expTypeSeq_simultaneous_asymptotic_within`, `expTypeSeq_simultaneous_asymptotic`, `bernstein_simultaneous_asymptotic`, `stancu_simultaneous_asymptotic` |
| Section 3, Corollary `\ref{cor-Holhos-Voro-differentiated}` (`q = 1` specialization) | `SimultaneousAsymptotics.lean` | `holhos_voronovskaja_differentiated` |
| Section 3, Corollary `\ref{cor-exp-type-Voro-differentiated}` (exponential-type `q = 1` limit) | `SimultaneousAsymptotics.lean` | `expTypeSeq_voronovskaja_differentiated` |
| Section 4, Lemma `\ref{lemma-sikkema}`: Sikkema's asymptotic expansion theorem | `PaperLib/.../Sikkema.lean` & `SimultaneousAsymptotics.lean` | `sikkema_asymptotic_paper`, `sikkema_bigO_paper` |
| Section 4, Lemma `\ref{lemma-recursive-formula-central-moments}`: Holhoș moment recurrence | `HolhosOperators.lean` | `IsHolhosExpTypeSeq.centralMoment_recurrence`, `IsHolhosExpTypeSeq.polyCentralMomentFun_succ_eq` |
| Section 4, Lemma `\ref{lemma-derivative L psi^m f}`: Shifted-product derivative identity | `HolhosOperators.lean` | `IsHolhosExpTypeSeq.hasDerivWithinAt_centerShift_pow_mul`, `IsHolhosExpTypeSeq.derivWithin_centerShift_pow_mul` |
| Section 4, Lemma `\ref{lemma-derivative-psi-f}`: Derivatives of `(t - x)^m f(t)` at `x` | `PaperLib/.../PeanoTaylor.lean` & `SimultaneousAsymptotics.lean` | `iteratedDerivWithin_centerShift_pow_mul_paper`, `iteratedDerivWithin_centerShift_mul_paper` |
| Non-vacuity witness and `## Formalization Notes` counterexamples | `Counterexamples.lean` | `joint_nonvacuity_holhos_and_exp_type`, `counterexample_holhos_without_mu1_decay`, `counterexample_cor_holhos_voro_missing_half`, `counterexample_cor_exp_type_voro_missing_second_deriv`, `counterexample_sikkema_exponent_halving`, `counterexample_lemma_deriv_psi_pow_f`, `counterexample_leading_coeff_subscript` |
