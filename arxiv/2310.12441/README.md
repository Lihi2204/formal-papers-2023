# Large-Plaintext Functional Bootstrapping in FHE with Small Bootstrapping Keys

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dengfa Liu and Hongbo Li, *Large-Plaintext Functional Bootstrapping in FHE
with Small Bootstrapping Keys* (`arXiv:2310.12441v1`), built on Mathlib, TauCeti, and PaperLib.
Every proof holds strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s or extra axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Dengfa Liu and Hongbo Li, *Large-Plaintext Functional Bootstrapping in FHE with Small Bootstrapping Keys* (`arXiv:2310.12441v1`, `Large-Plaintext.tex`, lines 1–2026 through `\end{document}`), together with compiling Lean 4 counterexamples under the standing hypotheses and the amended formulations formalized in `Papers.arxiv_2310_12441`.

### 1. Gaussian Tail Bound Exponent (`Large-Plaintext.tex:433-438`, Section 2(5))

- **Compiled statement**: Defines a zero-centered subgaussian random variable `x` with variance proxy `σ` by the bound `Prob(|x| > u) ≤ C e^{-σ u^2}` for all `u > 0`, and asserts that a centered Gaussian of variance `σ` satisfies this property with variance proxy `σ`.
- **Note**: For a centered Gaussian `N(0, σ)` (including `σ = 1`), the two-sided tail decays like `e^{-u^2 / (2 σ)}`, not `e^{-σ u^2}`; moreover, in standard subgaussian notation the exponent has `σ` in the denominator `exp(-u^2 / (2 σ))` so that larger `σ` allows heavier tails rather than lighter ones. At `σ = 1`, no constant `C > 0` makes `(gaussianReal 0 1).real {x | u < |x|} ≤ C exp(-u^2)` hold for all `u > 0`.
- **Counterexample**: [`Papers.arxiv_2310_12441.counterexample_gaussian_tail_exp_neg_sigma_sq`](Papers/arxiv_2310_12441/SubgaussianError.lean#L56) disproves the existence of `C > 0` satisfying the literal `-1 * u^2` bound on `gaussianReal 0 1`.
- **Formalization**: Formalize subgaussianity via `ProbabilityTheory.HasSubgaussianMGF X c μ` (`E[exp(t X)] ≤ exp(c t^2 / 2)`), proving [`Papers.arxiv_2310_12441.measureReal_abs_ge_le_of_hasSubgaussianMGF`](Papers/arxiv_2310_12441/SubgaussianError.lean#L98) (`μ.real {ω | u ≤ |X ω|} ≤ 2 exp(-u^2 / (2 c))`) and [`Papers.arxiv_2310_12441.hasSubgaussianMGF_gaussianReal_zero`](Papers/arxiv_2310_12441/SubgaussianError.lean#L112) in `Papers.arxiv_2310_12441.SubgaussianError`.

### 2. `RGSW` Phase Vector and Column Ordering (`Large-Plaintext.tex:568-579`, Section 2(14), Eq. (2.8))

- **Compiled statement**: Defines `RLWE` phase as `b - a * s` (Eq. (2.6), `Large-Plaintext.tex:535-536`), `RGSW` phase of `C ∈ Mat_{2 l_B × 2}(ℛ_{n,q})` as `C · (1, -s)^T = m · (g_B, -s g_B)^T + e mod q` (Eq. (2.8), `Large-Plaintext.tex:569-578`), and external multiplication of `(a, b)` by `C` as `g_B⁻¹(a, b) C` (Eq. (2.9), `Large-Plaintext.tex:599-600`).
- **Note**: Because the `RLWE` phase `b - a * s = (a, b) · (-s, 1)^T` puts `-s` in column `0` and `1` in column `1`, left-multiplying a row vector `g_B⁻¹(a, b)` by `C` computes `g_B⁻¹(a, b) · (C · (-s, 1)^T)`, not `g_B⁻¹(a, b) · (C · (1, -s)^T)`. With the literal `(1, -s)^T` phase vector, `C · (1, -s)^T = m · (g_B, -s g_B)^T` allows `C` to have zero column `1` while encrypting `m = 1`, giving `(g_B⁻¹(a, b) C) = (0, 0)` instead of an encryption of `m * phase(a, b)`.
- **Counterexample**: [`Papers.arxiv_2310_12441.counterexample_rgswPhaseLiteral_external_product`](Papers/arxiv_2310_12441/Primitives.lean#L702) exhibits `n = 1`, `q = 4`, `t = 2`, `B = 2`, `l_B = 2`, `s = 0`, `ct = trivialRLWE 4 1 = (0, 2)`, and `C` satisfying the literal `(1, -s)^T` equation with zero error whose external product `rlweMulRGSW` is `(0, 0)` with phase `0 ≠ 2`.
- **Formalization**: Use the compatible column order `(-s, 1)^T` in [`Papers.arxiv_2310_12441.rgswPhase`](Papers/arxiv_2310_12441/Primitives.lean#L480), under which [`Papers.arxiv_2310_12441.rlwePhase_rlweMulRGSW`](Papers/arxiv_2310_12441/Primitives.lean#L646) and [`Papers.arxiv_2310_12441.isRGSWEncryption_rgswMulRGSW`](Papers/arxiv_2310_12441/Primitives.lean#L679) hold unconditionally.

### 3. FHEW Phase-Accumulation Index Bound (`Large-Plaintext.tex:663`, Section 2, Eq. (2.12))

- **Compiled statement**: Lines `Large-Plaintext.tex:651-653` decompose each `a_i` in base `B` with `l_B = ⌈log_B q⌉` digits `(a_{i,j})_{j ∈ [l_B]}`, and Eq. (2.12) (`Large-Plaintext.tex:663`) writes `∑_{i ∈ {1,…,n}, j ∈ [l_KS]} ct(i, j, a_{i,j}) mod Q`.
- **Note**: In Eq. (2.12), the inner summation limit is printed as `l_{KS}` (the key-switching decomposition length defined in Section 2(11)) rather than `l_B` (the bootstrapping decomposition length `⌈log_B q⌉` from lines 652–653). Because Eq. (2.12) is only motivational prose summarizing FHEW phase accumulation before introducing `BootMMPM`, no Lean claim uses the `l_{KS}` subscript; `BootMMPM` correctly uses `l_B` for bootstrapping keys and `l_{KS}` for key switching (`Papers/arxiv_2310_12441/BootMMPM.lean`).

### 4. Matrix-Vector Action Index Swap in Example 1 (`Large-Plaintext.tex:1058-1072`, Section 3, Eq. (3.13))

- **Compiled statement**: For `c = a r + b` (`a ∈ [2N]`, `b ∈ [r]`) and `v = (v_i)_{i ∈ [r]} ∈ 𝔽^r`, Eq. (3.13) in Example 1 writes
  `Φ(c) v = (x^{a+1} v_b, …, x^{a+1} v_{r-1}, x^a v_0, …, x^a v_{b-1})`
  as the Hadamard product of `(x^{a+1} repeated r - b times, x^a repeated b times)` with `(v_b, …, v_{r-1}, v_0, …, v_{b-1})`.
- **Note**: From the explicit block matrix in Eq. (3.12) (`Large-Plaintext.tex:1048-1054`), the top-right block is `x^{a+1} I_{b × b}` (so rows `0 ≤ i < b` pick up `x^{a+1} v_{i + r - b}`) and the bottom-left block is `x^a I_{(r-b) × (r-b)}` (so rows `b ≤ i < r` pick up `x^a v_{i - b}`). Thus `b` and `r - b` are swapped in Eq. (3.13) and the accompanying prose.
- **Counterexample**: [`Papers.arxiv_2310_12441.counterexample_example1_equ_hadam`](Papers/arxiv_2310_12441/TestVector.lean#L270) exhibits `N = 2`, `r = 3`, `a = 0`, `b = 1`, and `v = Pi.single 2 1`, where `(stdBootMatrix 2 3 ^ 1).mulVec v 0 = x` while the literal swapped formula gives `x * v 1 = 0`.
- **Formalization**: [`Papers.arxiv_2310_12441.stdBootRingMatrix_pow_mulVec`](Papers/arxiv_2310_12441/TestVector.lean#L297) and [`Papers.arxiv_2310_12441.stdBootMatrix_pow_mulVec`](Papers/arxiv_2310_12441/TestVector.lean#L323) prove the corrected Hadamard decomposition with `x^{a+1} v_{i + r - b}` for `i < b` and `x^a v_{i - b}` for `b ≤ i < r`.

### 5. Missing Nega-Cyclicity Hypothesis and Index Borrow in Example 2 (`Large-Plaintext.tex:1341-1348, 1378`, Section 3, Eqs. (3.29) and (3.31))

- **Compiled statement**:
  1. Eq. (3.29) (`Large-Plaintext.tex:1341-1348`) in Example 2 rewrites `v_0 = ∑_{i ∈ [Nr]} v_i Φ(-i) e_0` as `∑_{a ∈ [N], b ∈ [r]} v_{-(ar+b)} x^{…} e_b`, without repeating the nega-cyclicity assumption `v_{Nr + l} = -v_l` from Lemma 7.
  2. Line 1378 of Eq. (3.31) (`Large-Plaintext.tex:1375-1389`) in Example 2 writes `Φ(m) v_{test} = ∑_{b ∈ [r], a ∈ [N]} f(-(ar+b)) x^{a - c} e_{b - d}` for `m = -d - c r ∈ [2Nr]` (`c ∈ [2N]`, `d ∈ [r]`).
- **Note**:
  1. Without `v_{Nr + l} = -v_l`, the index `-(a r + b) mod 2Nr` lies in `{Nr+1, …, 2Nr-1}` for positive `a r + b`, which is unrelated to `v_1, …, v_{Nr-1}`.
  2. In Eq. (3.31), `b - d` is reduced modulo `r`; whenever `b < d`, shifting `b - d` into `[r]` borrows `r`, which in `Φ` multiplies by `x^{-1}` (since `Φ(r) = x I_{r × r}`), changing the exponent of `x` from `a - c` to `a - c - 1`. (The RHS matrix in lines 1382–1388 is unaffected and holds as stated.)
- **Counterexamples**: [`Papers.arxiv_2310_12441.counterexample_example2_test_gene_without_negacyclic`](Papers/arxiv_2310_12441/LookupVector.lean#L97) (`N = 2`, `r = 1`, `v = Pi.single 3 1`) refutes Eq. (3.29) without nega-cyclicity, and [`Papers.arxiv_2310_12441.counterexample_example2_equ_ex_line1378`](Papers/arxiv_2310_12441/LookupVector.lean#L288) (`N = 2`, `r = 2`, `c = 0`, `d = 1`, `m = 7`) refutes the unborrowed `x^{a - c}` sum on line 1378.
- **Repairs**: [`Papers.arxiv_2310_12441.testPolyVec_zero_eq_sum_negacyclic`](Papers/arxiv_2310_12441/LookupVector.lean#L126) adds the nega-cyclicity hypothesis, [`Papers.arxiv_2310_12441.mmpmRepMatrix_stdBootRep_mulVec_stdTestPolyVec_eq_sum`](Papers/arxiv_2310_12441/LookupVector.lean#L339) uses exponent `a - c - 1` when `b < d` and `a - c` when `d ≤ b`, and [`Papers.arxiv_2310_12441.negacyclicCoeff_stdBootRingMatrix_pow_mulVec_of_isNegacyclic`](Papers/arxiv_2310_12441/LookupVector.lean#L554) establishes the final constant-term look-up property for Eq. (3.31).

### 6. Divisibility `t' ∣ Q` and Deterministic Rounding Bias in Theorem 2 (`Large-Plaintext.tex:1477, 1494, 1605-1656`, Section 4, Algorithm 1 & Theorem 2)

- **Compiled statement**: Algorithm 1 (line 1477) initializes `ACC ← Φ(b) (0, v_{test} × ⌊Q / t'⌋)` and ends (line 1494) with deterministic `ModulusSwitch_{Q → q}` (`⌊·⌉`); Theorem 2 (`Large-Plaintext.tex:1605-1618`) claims without assuming `t' ∣ Q` or randomized rounding that `BootMMPM` outputs an `LWE_{n,q}` encryption of `f(m)` with a zero-centered subgaussian error of variance proxy `4 n N l_B B^2 (q / Q)^2 σ^2 + N l_{KS} (q / Q)^2 σ_{KS}^2 + (‖s‖_2^2 + 1) / 12` (Eq. (4.7)).
- **Note**:
  1. When `t' ∤ Q`, the scaling factor `Δ' = ⌊Q / t'⌋` does not satisfy `t' Δ' = Q`, so `-f'(l) · Δ' ≢ (t' - f'(l)) · Δ' (mod Q)`. Hence scaling `v_{test}` by `⌊Q / t'⌋` destroys nega-cyclicity modulo `Q` and leaves an `O(t')` wrap-around phase discrepancy even with zero bootstrapping and key-switching errors.
  2. Even when `t' ∣ q`, `t' ∣ Q`, and all key errors vanish, deterministic nearest-integer rounding `⌊·⌉` on a fixed ciphertext `(a, b) ∈ ZMod Q^n × ZMod Q` induces a deterministic integer error `e_{out}` (hence a constant random variable on any probability space). Whenever that deterministic discrepancy is nonzero, no variance proxy `c ≥ 0` satisfies `HasSubgaussianMGF (fun _ ↦ (e_{out} : ℝ)) c μ`, because a subgaussian MGF bound implies mean zero (`E[e_{out}] = 0`). The `1/12` term holds specifically under the standard independent uniform `[-1/2, 1/2)` rounding-noise model (or randomized rounding).
- **Counterexamples**:
  1. [`Papers.arxiv_2310_12441.counterexample_bootMMPM_tPrime_not_dvd_Q`](Papers/arxiv_2310_12441/BootMMPM.lean#L895) (`n = 1`, `N = 2`, `r = 2`, `q = 8`, `Q = 11`, `t = 2`, `t' = 4`, zero key errors) produces a decryptable input `(0, 4)` for `m = 1` where `bootMMPMPreModSwitch = (0, 9)` fails `IsLWEEncryption 4 s _ (f 1) 0` and `bootMMPM = (0, 7)` is not decryptable to `f 1 = 3`.
  2. [`Papers.arxiv_2310_12441.counterexample_bootMMPM_deterministic_rounding_not_subgaussian`](Papers/arxiv_2310_12441/BootMMPM.lean#L1046) (`n = 2`, `N = 4`, `r = 1`, `q = 8`, `Q = 24`, `t = t' = 2`, `s = ![1, 1]`, zero key errors) constructs a decryptable input `(0, 0)` whose pre-modulus-switch error is `0`, whose pre-modulus-switch ciphertext `(![1, 1], 2)` rounds deterministically to `(0, 1)` with nonzero output error `e_{out} ≡ 1 (mod 8)`, and proves `¬ HasSubgaussianMGF (fun _ ↦ (e_{out} : ℝ)) c μ` for every `c` and every probability measure `μ`.
- **Repairs**:
  1. [`Papers.arxiv_2310_12441.isLWEEncryption_bootMMPMPreModSwitch`](Papers/arxiv_2310_12441/BootMMPM.lean#L409) and [`Papers.arxiv_2310_12441.bootMMPM_decryptable_of_error_bound`](Papers/arxiv_2310_12441/BootMMPM.lean#L554) establish exact correctness and deterministic worst-case error bounds assuming `t' ∣ Q` (and `t' ∣ q` for final modulus switch), instantiated in [`Papers.arxiv_2310_12441.isFunctionalBootstrapping_bootMMPM`](Papers/arxiv_2310_12441/BootMMPM.lean#L759).
  2. [`Papers.arxiv_2310_12441.hasSubgaussianMGF_bootMMPMPreModSwitchError`](Papers/arxiv_2310_12441/BootMMPMNoise.lean#L301) and [`Papers.arxiv_2310_12441.hasSubgaussianMGF_bootMMPM_error`](Papers/arxiv_2310_12441/BootMMPMNoise.lean#L399) establish the exact variance proxies prior to final modulus switching and under independent uniform `[-1/2, 1/2)` rounding noise (`Ub`, `Ua`), together with the deterministic worst-case bound and the joint non-vacuity witness [`Papers.arxiv_2310_12441.bootMMPM_theorem2_intended_domain_witness`](Papers/arxiv_2310_12441/BootMMPMNoise.lean#L652).

### 7. Cyclic Condition Typo and MSB Function Interval (`Large-Plaintext.tex:1664, 1674-1684`, Section 4, Eqs. (4.9)–(4.10))

- **Compiled statement**: Line 1664 defines a cyclic function `f` on `ℤ_{2t}` by `f(x + t) = f(t)` for all `x ∈ [-t, t)`. Lines 1674–1684 (Eqs. (4.9)–(4.10)) define `mp(x) = -t/2` on `[-t/2, t/2)` and `t/2` on `[-t, t) \ [-t/2, t/2)`, asserting `sign(x) · t = mp(x) + t/2`.
- **Discrepancies**:
  1. The periodicity condition on line 1664 should read `f(x + t) = f(x)`, not `f(x + t) = f(t)`. Requiring `f(x + t) = f(t)` for all `x ∈ ℤ_{2t}` forces `f` to be constant and cannot extend a non-constant function like `id : ℤ_2 → ℤ_2`.
  2. The piecewise threshold for `mp(x)` is `[0, t)` vs. `[-t, 0)` (not `[-t/2, t/2)` vs. its complement). On `[t/2, t)`, `mp(x)` literally returns `t/2`, so `mp(x) + t/2 = t ≠ 0` flips the MSB of nonnegative inputs, and on `[-t/2, 0)` it returns `-t/2`, giving `mp(x) + t/2 = 0 ≠ t` and failing to subtract the MSB of negative inputs.
- **Counterexamples**: [`Papers.arxiv_2310_12441.counterexample_cyclic_condition_line1664`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L96) (`t = 2`, `f = id`) and [`Papers.arxiv_2310_12441.counterexample_mpLiteral_fails_on_upper_half`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L206) (`t = 4`, `x = 2 ∈ [0, 4)`, `y = 7 ≡ -1 ∈ [-4, 0)`).
- **Repairs**: [`Papers.arxiv_2310_12441.IsCyclicTwoMul`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L108) (`F(x + t) = F(x)`), [`Papers.arxiv_2310_12441.mpMSB`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L216) (`-t/2` on `[0, t)` and `t/2` on `[-t, 0)`), and [`Papers.arxiv_2310_12441.twoRoundGeneralBootstrapping_correct`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L466) proving end-to-end correctness of two-round general functional bootstrapping for arbitrary `f : ZMod t → ZMod t'`.

### 8. Asymptotic Exponent Bound for `d_r` (`Large-Plaintext.tex:1718-1736`, Section 5, Eqs. (5.2)–(5.4))

- **Compiled statement**: Under `N = Θ̃(n)`, `‖s‖_2^2 = Θ̃(n)`, `β = Θ̃(n^{d_e})`, `r = Θ̃(n^{d_r})`, `q = Θ̃(n^{d_q})`, and `t = Θ̃(n^{d_t})` (Eq. (5.3)) with `d_q ≥ d_t + d_e` and `d_e ≥ 1/2`, Section 5 claims that Eq. (5.2) (`N^2 r^2 > (‖s‖_2^2 + 1) / (12 (1/(H^2 t^2) - 4 β^2 / q^2))`) requires `d_r ≥ d_t`, and hence `d_r ≥ max(d_t, d_q - 1)` (Eq. (5.4)).
- **Note**: Substituting `‖s‖_2^2 = Θ(n)` and `N = Θ(n)` into Eq. (5.2) gives `n^2 n^{2 d_r} ≳ n · n^{2 d_t}`, i.e., `n^{2 + 2 d_r} ≳ n^{1 + 2 d_t}`, which simplifies to `2 d_r ≥ 2 d_t - 1`, or `d_r ≥ d_t - 1/2` rather than `d_r ≥ d_t`. Notice also that `d_q ≥ d_t + d_e` with `d_e ≥ 1/2` gives `d_q - 1 ≥ d_t - 1/2`, so both constraints give the sharp exponent bound `d_r ≥ max(d_t - 1/2, d_q - 1) = d_q - 1` (since `d_t - 1/2 ≤ d_t + d_e - 1 ≤ d_q - 1`).
- **Counterexample**: [`Papers.arxiv_2310_12441.counterexample_set_par_dr_lt_dt`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L623) sets `d_t = 1`, `d_e = 1/2`, `d_q = 3/2`, `d_r = 3/4 < d_t`, and along `n = m^4` (`m ≥ 1`) with `N = t = m^4`, `r = 2 m^3`, `q = 4 m^6`, `β = m^2`, `‖s‖_2^2 = m^4`, `H = 1` verifies that both `q ≤ 2 N r` and the decryptability inequality Eq. (5.2) hold for all `m ≥ 1`.
- **Repairs**: [`Papers.arxiv_2310_12441.sharp_exponent_le_dr_of_bound_r`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L601) proves the sharp bound `max (d_t - 1/2) (d_q - 1) ≤ d_r` from Eq. (5.2) and `q ≤ 2 N r`, and [`Papers.arxiv_2310_12441.max_exponent_le_dr`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean#L587) proves `max d_t (d_q - 1) ≤ d_r` under the explicit stronger hypothesis `t ≲ r`.

## Source & Attribution

- **Title**: *Large-Plaintext Functional Bootstrapping in FHE with Small Bootstrapping Keys*
- **Author(s)**: Dengfa Liu, Hongbo Li
- **Copyright**: Copyright © 2023 Dengfa Liu, Hongbo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12441 (`arXiv:2310.12441v1`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, examples, and complexity formulas in the compiled
source `Large-Plaintext.tex` (lines 1–2026, through
`\end{document}`) are formalized inside `namespace Papers.arxiv_2310_12441` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Compiled-source discrepancies**: Exact Lean counterexamples and amended formulations for
  discrepancies in `arXiv:2310.12441v1` (the RGSW column convention in Eq. (2.8), the
  Gaussian tail exponent in Section 2(5), the `b` vs. `r - b` swap in Eq. (3.13) of Example 1,
  missing nega-cyclicity/borrow terms in Eqs. (3.29) and (3.31) of Example 2, the `t' ∣ Q`
  divisibility and randomized rounding conditions in Theorem 2, the `f(x + t) = f(t)` typo and
  `[-t/2, t/2)` interval in Section 4, and the asymptotic exponent bound in Eqs. (5.2)–(5.4) of
  Section 5) are documented in `## Formalization Notes`.
- **Excluded non-mathematical content**: Empirical runtime timings and PALISADE benchmark
  measurements reported in Section 5 (`Tables 1–2`) are experimental benchmarks rather than
  mathematical claims and are not formalized.

## Module Map

| Module | Contents & Source Sections |
|:--- |:--- |
| [`Papers.arxiv_2310_12441.Defs`](Papers/arxiv_2310_12441/Defs.lean) | Power-of-two negacyclic quotient rings `ℛ_M`, `ℛ_{M,p}` and cyclotomic field `𝔽 = ℚ[x]/(x^N + 1)` on `AdjoinRoot`, coefficient extraction, modular reduction, `‖e‖_∞`, `IsNegacyclic`, `IsNegacyclicExtension` (Section 2(1)–(7)) |
| [`Papers.arxiv_2310_12441.Primitives`](Papers/arxiv_2310_12441/Primitives.lean) | LWE/RLWE/RGSW ciphertexts, modulus switch, `B`-digit gadget decomposition, LWE key switch, constant-term sample extraction, external product, RGSW product, ternary `CMux`, and Definition 1 (`IsFunctionalBootstrapping`) (Section 2(8)–(15), Definition 1) |
| [`Papers.arxiv_2310_12441.Basic`](Papers/arxiv_2310_12441/Basic.lean) | Monic monomials, explicit `mmpmMatrix`, `MMPM_r ≤ GL_r(𝔽)`, cyclic shift blocks `cyclicMonomialMatrix`, Lemma 3 (Eq. (3.6)), full-cycle identity Eq. (3.9), standard generator Eq. (3.11), and `MMIV_r` (Section 3) |
| [`Papers.arxiv_2310_12441.MonomialMatrix`](Papers/arxiv_2310_12441/MonomialMatrix.lean) | Representation equivalence, embedding of `MMPM_r` into `TauCeti.monomialGroup` and cardinality `(2N)^r r!`, permutation-similarity cyclic-block decomposition (Lemmas 1–2), and `lcm` multiplicative order formulas (Lemma 4) (Section 3) |
| [`Papers.arxiv_2310_12441.Orbits`](Papers/arxiv_2310_12441/Orbits.lean) | Regular/faithful action of `MMPM_r` on `MMIV_r`, `|MMIV_r| = 2Nr`, exact orbit-count formula (Lemma 5), and characteristic-polynomial / similarity / equivalence criteria for transitivity (Theorem 1) (Section 3) |
| [`Papers.arxiv_2310_12441.TestVector`](Papers/arxiv_2310_12441/TestVector.lean) | Standard `BootMMPM` representation `stdBootRep`, AP14/TFHE specializations, repaired Hadamard block-power action (Example 1), `ℚ`-linear independence of consecutive orbit vectors (Lemma 6), and test-coefficient look-up property (Lemma 7) (Section 3) |
| [`Papers.arxiv_2310_12441.LookupVector`](Papers/arxiv_2310_12441/LookupVector.lean) | Double-sum test-vector expansion and modular-ring `stdTestRingVec` coefficient look-up over any `CommRing R` (Example 2 and Section 4 prerequisites) |
| [`Papers.arxiv_2310_12441.SubgaussianError`](Papers/arxiv_2310_12441/SubgaussianError.lean) | Gaussian tail disproof, `HasSubgaussianMGF` tail bounds, optimal `1/12` uniform proxy on `[-1/2, 1/2)`, `RLWEVec` external-product error growth (Chillotti Cor. 3.15), homomorphic ternary `CMux` variance proxy (Lemma 8), and LWE `KeySwitch`/`ModulusSwitch` variance proxies (Sections 2(5), 4) |
| [`Papers.arxiv_2310_12441.BootMMPM`](Papers/arxiv_2310_12441/BootMMPM.lean) | Step-by-step `BootMMPM` construction (Algorithm 1), exact algebraic phase propagation, deterministic decryptability, `IsFunctionalBootstrapping` instantiation, and Theorem 2 counterexamples for `t' ∤ Q` and deterministic rounding (Section 4) |
| [`Papers.arxiv_2310_12441.BootMMPMNoise`](Papers/arxiv_2310_12441/BootMMPMNoise.lean) | Amended Theorem 2 subgaussian variance proxies across `BootMMPM` accumulation, key switching, and uniform `[-1/2, 1/2)` modulus-switch rounding noise, plus concrete intended-domain joint non-vacuity witness (Section 4) |
| [`Papers.arxiv_2310_12441.GeneralBootstrapping`](Papers/arxiv_2310_12441/GeneralBootstrapping.lean) | Cyclic extension and repaired MSB extraction (`mpMSB`) for two-round general functional bootstrapping, dimension threshold `r ≥ ⌈q / (2N)⌉`, scaling-exponent analysis (Eqs. (5.2)–(5.4)), key-coordinate bijections, key bit-sizes, and FFT multiplication counts (Sections 4–5) |
| [`Papers.arxiv_2310_12441`](Papers/arxiv_2310_12441/) | Top-level entry module re-exporting all 11 sub-modules |
