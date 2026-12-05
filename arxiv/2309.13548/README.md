# Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on Multi-Equations Quantum Claw Finding

Lean 4 formalization of *Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2\* Structure Based on Multi-Equations Quantum Claw Finding* (`arXiv:2309.13548`) by Wenjie Liu, Mengting Wang, and Zixian Li.

All compiled definitions, algorithms, equations, theorems, complexity comparisons, and 6-round Simeck32/64 verifications in `main.tex` are formalized inside `namespace Papers.«arxiv-2309.13548»` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Six compiled-source discrepancies — covering the symmetric product-walk iteration in Algorithms 2–3, swapped cipher halves and an omitted subkey in printed eqs. (8) and (18), single-coset key non-identifiability from 3 pairs, a Grover iteration-count typo, an `O(n)` qubit remark, and Table 4 / Table 6 test-vector mismatches for Simeck32/64 — are each documented with a compiling counterexample and a sharp repair in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on Multi-Equations Quantum Claw Finding*
- **Author(s)**: Wenjie Liu, Mengting Wang, Zixian Li
- **Copyright**: Copyright © 2023 Wenjie Liu, Mengting Wang, Zixian Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.13548 (`arXiv:2309.13548`); DOI: https://doi.org/10.1007/s11128-023-03877-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`CslibFrontier` / `Cslib`**:
  - `Cslib.Crypto.LubyRackoff.{feistelRoundEquiv, feistelNetwork}` — Feistel-2* round permutation and multi-round network composition.
  - `Cslib.Quantum.{grover, uniform, run, regProb, groverAngle, marked, grover_success, measureProb}` — Grover search (Section 2.4, extreme claw-finding regimes of Theorem 1, and Section 4.2 subkey recovery) and projective measurement probabilities.
  - `Cslib.BitString.{BitString, equivFin, equivBitVec, card, val_equivFin_succ, add_self}` — binary word domains, XOR group structure, and computable `BitVec` bridge for Simeck32/64.
- **`Mathlib`**:
  - `EuclideanSpace ℂ`, `LinearIsometryEquiv` (`≃ₗᵢ[ℂ]`), `LinearIsometry` (`→ₗᵢ[ℂ]`), `Asymptotics` (`=O[atTop]`, `=o[atTop]`, `=Θ[atTop]`), intermediate value theorem (`intermediate_value_Icc`), and real/complex trigonometric identities.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2309.13548.lean` | Top-level export module re-exporting all seven submodules. |
| `Papers/arxiv-2309.13548/Defs.lean` | Feistel-2* network, multi-equation claw problem, Ambainis and Zhang quantum walk spaces and operators, qubit counts, and Simeck32/64 round function. |
| `Papers/arxiv-2309.13548/WalkOrbits.lean` | Eigenangle `walkAngle` bounds, 3-orbit decomposition `{A₀, A₁, A₂}` of `WalkVertex J r`, and explicit `3 × 3` reflection matrices. |
| `Papers/arxiv-2309.13548/Walk3D.lean` | Exact 3D eigenbasis `{walkUniform, walkEigPlus, walkEigMinus}` of `walkStep` and spectral expansion of `|A₂⟩`. |
| `Papers/arxiv-2309.13548/SpectralWalk.lean` | General phase-gapped spectral amplitude amplification via the secular resolvent equation and IVT. |
| `Papers/arxiv-2309.13548/QuantumClaw.lean` | Exact 9D product-walk embedding, disproof of the symmetric product walk, sharp asymmetric repair of Theorem 1 across all 3 regimes, repaired Algorithm 3 (`O(N^{2/3})`), 10-bit non-degenerate witness, and Section 2.4 Grover recall. |
| `Papers/arxiv-2309.13548/FeistelAttack.lean` | 6-round Feistel-2* encryption/decryption identities, counterexamples and repairs for printed eqs. (8) and (18), coset key-equivalence theorem, repaired 4-pair recovery with Grover search, and Section 5 / Table 3 asymptotic comparisons. |
| `Papers/arxiv-2309.13548/Simeck32.lean` | Section 4.3 application to 6-round Simeck32/64: `BitVec 16` equivalence, verification of Table 4 / Table 6 discrepancies, repaired test-vector verification, and exact qubit count `132 + 98 · 2^{32/3}`. |

## Correspondence with Source Paper

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.«arxiv-2309.13548»` | Status |
| :--- | :--- | :--- |
| Sect. 2.2, eq. (1) (`L110–L124`) | `feistel2StarRoundEquiv`, `feistel2StarNetwork`, `feistel2Star6`, `feistel2StarState` | Faithful |
| Problem 1 (Sect. 2.3, `L137–L139`) | `IsClaw`, `IsMultiClaw` | Faithful |
| Algorithm 1 (Sect. 2.3, `L145–L154`) | `WalkVertex`, `WalkMidVertex`, `walkDiff1`, `walkInsert`, `walkDiff2`, `walkRemove`, `walkStep` | Faithful |
| Algorithm 2 (Sect. 2.3, `L156–L181`) | `ClawState`, `clawStartState`, `clawMarkedSet`, `clawPhaseFlip`, `clawWalkOp`, `clawIter`, `clawSuccessProb`, `clawQueryCount`, `HasUniqueClaw`, `clawSuccessProb_eq_pairedModel` | See Note 1 |
| Theorem 1 (Sect. 2.3, `L183–L204`) | `clawWalk_symmetric_prob_le`, `repaired_claw_finding_balanced`, `repaired_claw_finding_small_left`, `repaired_claw_finding_small_right` | Repaired (Note 1) |
| Sect. 2.4, eqs. (2)–(3) (`L207–L225`) | `grover_search_recall` | Faithful (1:1 recall) |
| Sect. 3, eq. (3), Algorithm 3 (`L228–L334`) | `concatBitStringFn`, `combinedBitStringFn`, `leftDomain`, `rightDomain`, `combinedFinFn`, `isMultiClaw_iff_concat_isClaw`, `isMultiClaw_iff_combined_isClaw`, `algo3_symmetric_prob_u9_lt`, `repaired_algo3_correctness`, `repaired_algo3_nondegenerate_witness`, `algo3Qubits` | Repaired (Note 1) |
| Sect. 4.2, eqs. (4)–(9) (`L370–L393`) | `equivSubkey1`, `equivSubkey2`, `feistel2Star6_round1_of_rule`, `feistel2Star6_round2_of_rule`, `feistel2Star6_round3_of_rule`, `feistel2Star6_deltaL4_enc`, `feistel2Star6_dec_L4`, `feistel2Star6_eq8_literal_counterexample` | Repaired (Note 2) |
| Sect. 4.2, eqs. (10)–(17) (`L412–L457`) | `attackF`, `attackG`, `feistel2Star6_deltaL4_dec`, `feistel2Star6_subkeys_form_multi_claw` | Faithful |
| Sect. 4.2, Table 2 & eqs. (18)–(20) (`L395–L502`) | `k5MatchFn`, `feistel2Star6_k5_match`, `feistel2Star6_eq18_literal_counterexample`, `feistel2Star6_k4_direct`, `feistel2Star6_deltaL2_zero`, `feistel2Star6_k1_xor_k3_direct`, `cosetEquivKeys`, `feistel2Star6_coset_key_equiv`, `feistel2Star6_single_coset_nonidentifiable`, `feistel2Star6_deltaL1_tautology`, `feistel2Star6_fourth_pair_k1_eq`, `feistel2Star6_recover_k2_k3`, `feistel2Star6_grover_subkey_recovery` | Repaired (Notes 2–4) |
| Sect. 4.3, Tables 4–6, eqs. (21)–(24) (`L505–L614`) | `simeckRoundFn`, `feistel2Star6_simeck_eq_bitVec`, `table4_rows13_satisfy_rule`, `table4_row2_discrepancy`, `table6_row1_matches_encryption`, `table6_rows23_discrepancy`, `printed_tables_true_keys_not_claw`, `repairedPlaintexts_satisfy_rule`, `simeck_repaired_is_multi_claw`, `simeck_repaired_k5_match`, `simeck_repaired_k4_and_k1_xor_k3`, `simeck_coset_equiv_witness`, `simeck_fourth_pair_recovery`, `simeck_qubit_count_formula` | Repaired (Note 6) |
| Sect. 5 & Table 3 (`L616–L643`) | `feistelAttackQubits`, `feistelAttackQubits_even`, `feistelAttackQubits_isTheta`, `feistelAttackQubits_not_isBigO_linear`, `total_query_isBigO`, `beats_yang_classical`, `beats_ito_data_and_qubits` | Repaired (Note 5) |

## Formalization Notes

During formal verification of `main.tex` (`arXiv:2309.13548`), six points in the compiled text required clarification or repair to obtain unconditional Lean proofs. Each point is documented below together with its compiling counterexample and sharp repair.

1. **Symmetric product-walk resonance in Algorithms 2 and 3 (Sect. 2.3 & Sect. 3; `main.tex:156–204`, `main.tex:252–331`):**
   When both subsets have equal size `|J₁| = |J₂| = m` and `r₁ = r₂ = r`, taking the same walk step count `t₁ = t₂ = t` (including `t = ⌈(π/4) √r⌉` as written in Algorithm 2 steps 4–5 and Algorithm 3 line 304) makes the difference eigenphase `φ₃ = t θ - t θ = 0`. In the exact 9-dimensional invariant subspace (`clawSuccessProb_eq_pairedModel`), this produces a spurious `+1`-eigenvector orthogonal to the marked state, bounding the measurement success probability for *every* `t, k : ℕ` by `(r/m)² / ((1/2)(1 - r/m)² + (r/m)²) → 0` (`Papers.«arxiv-2309.13548».clawWalk_symmetric_prob_le`; at `u = 9`, `N = 512`, `r = 64`, this is strictly `< 1/25` by `Papers.«arxiv-2309.13548».algo3_symmetric_prob_u9_lt`). Choosing asymmetric walk lengths `t₁ = ⌊π / (2 θ₁) + 1/2⌋₊` and `t₂ = ⌊π / θ₂ + 1/2⌋₊` opens a uniform spectral gap `γ = 1/4` across all four non-trivial eigenphases and unconditionally yields probability `≥ 1/9` in `≤ 35 (m n)^{1/3}` queries (`Papers.«arxiv-2309.13548».repaired_claw_finding_balanced` and `Papers.«arxiv-2309.13548».repaired_algo3_correctness`, witnessed on 10-bit inputs by `repaired_algo3_nondegenerate_witness`). The extreme regimes `m ≤ √n` and `m > n²` of Theorem 1 are proved via classical lookup on the smaller domain plus `Cslib.Quantum.grover_success` on the larger (`repaired_claw_finding_small_left`, `repaired_claw_finding_small_right`).

2. **Swapped `(L₇, R₇)` halves and omitted `⊕ K₅` in printed eqs. (8) and (18) (`main.tex:388`, `main.tex:464–469`):**
   With the round convention `(L_{i+1}, R_{i+1}) = (R_i ⊕ F_i(L_i) ⊕ K_i, L_i)` of eq. (1) (`main.tex:122–123`) and eqs. (12)–(13) (`main.tex:420–429`), backward decryption gives `L₄ = R₇ ⊕ F₅(L₇ ⊕ F₆(R₇) ⊕ K₆) ⊕ K₅`, whereas printed eq. (8) swaps `(L₇, R₇)` and omits `⊕ K₅` (both variants are refuted on `BitString 1` by `Papers.«arxiv-2309.13548».feistel2Star6_eq8_literal_counterexample`, and repaired by `feistel2Star6_dec_L4`; note `K₅` cancels in `ΔL₄`, so eqs. (12)–(17) hold as written). Similarly, printed eq. (18) swaps `L₇` and `R₇`, which is refuted by `Papers.«arxiv-2309.13548».feistel2Star6_eq18_literal_counterexample` and repaired by `Papers.«arxiv-2309.13548».feistel2Star6_k5_match`.

3. **Single-coset non-identifiability of `(K₁, K₂, K₃)` from 3 pairs and Table 2 `ΔL₁` degeneracy (`main.tex:60`, `main.tex:83`, `main.tex:395–409`, `main.tex:502`):**
   For any shift `δ ≠ 0`, the modified key schedule `cosetEquivKeys F K C δ` shifts `(K₁, K₃)` by `δ` and adjusts `K₂` to preserve `K₂' = F₂(K₁ ⊕ C) ⊕ K₂`, producing the exact same 6-round ciphertext on *every* plaintext satisfying `F₁(L₁) ⊕ R₁ = C` (`Papers.«arxiv-2309.13548».feistel2Star6_coset_key_equiv`, `Papers.«arxiv-2309.13548».feistel2Star6_single_coset_nonidentifiable`). Correspondingly, Table 2's `ΔL₁` test holds identically for every candidate `K₃` (`Papers.«arxiv-2309.13548».feistel2Star6_deltaL1_tautology`). Once `(K₂', K₆, K₅)` are known, `K₄` and `K₁ ⊕ K₃` are recovered algebraically in `O(1)` operations (`feistel2Star6_k4_direct`, `feistel2Star6_k1_xor_k3_direct`), and one additional 4th plaintext-ciphertext pair off the coset `C` (preserving `O(1)` data complexity) determines `K₁` via Grover search and yields `K₂` and `K₃` in `O(1)` operations (`feistel2Star6_fourth_pair_k1_eq`, `feistel2Star6_recover_k2_k3`).

4. **Grover iteration-count exponent typo (`main.tex:500`):**
   Line 500 writes `R ≈ (π/4) √(2^n)` for searching the `(n/2)`-bit subkey `K₅ ∈ {0, 1}^{n/2}`, whereas lines 461 and 502 state the intended `O(2^{n/4})` complexity. `Papers.«arxiv-2309.13548».feistel2Star6_grover_subkey_recovery` proves via `Cslib.Quantum.grover_success` that searching an `m`-bit subkey (`m = n/2`) succeeds with probability `≥ 1 - 2^{-m}` in `T ≤ (π/4) · 2^{m/2} = (π/4) · 2^{n/4}` queries.

5. **Qubit complexity remark (`main.tex:83`, `main.tex:502` vs. `main.tex:334`, `main.tex:457`, `main.tex:620`, Table 3):**
   Lines 83 and 502 mention `O(n)` qubits, whereas Section 3 (line 334), Section 4.2 (line 457), Section 5 (line 620), and Table 3 report `O(n 2^{n/3})` qubits. `Papers.«arxiv-2309.13548».feistelAttackQubits_even` and `feistelAttackQubits_isTheta` establish the exact count `(3n + 2) · 2^{n/3} + (4n + 4) = Θ(n 2^{n/3})`, and `Papers.«arxiv-2309.13548».feistelAttackQubits_not_isBigO_linear` proves that it is not `O(n)`.

6. **Simeck32/64 Section 4.3 test vectors (`main.tex:516–565`, `main.tex:613`, Tables 4–6):**
   In Table 4 row 2 (`main.tex:524`), the printed `R₁^(2) = 0xFCDD` satisfies `f(L₁^(2)) ⊕ R₁^(2) = 0x7FEE ≠ 0xFFEE = C` (`Papers.«arxiv-2309.13548».table4_row2_discrepancy`), and Table 6 rows 2–3 (`main.tex:560–561`) differ from the 6-round Simeck32/64 encryptions under the Table 5 subkeys (`table6_rows23_discrepancy`), so `(K₂', K₆) = (0x1169, 0xFE40)` is not a claw on the printed Table 4 / Table 6 entries (`printed_tables_true_keys_not_claw`; note also bit-length transcription slips in the inline binary strings of line 613). Flipping the MSB of `R₁^(2)` to `0x7CDD` and recomputing the exact 6-round ciphertexts (`repairedPlaintexts`, `repairedCiphertexts`) restores the selection rule, multi-equation claw, `K₅` match, direct `K₄` and `K₁ ⊕ K₃` recovery, explicit coset equivalence witness, 4th-pair recovery of `(K₁, K₂, K₃)`, and the exact qubit count `132 + 98 · 2^{32/3}` (`repairedPlaintexts_satisfy_rule`, `simeck_repaired_is_multi_claw`, `simeck_repaired_k5_match`, `simeck_repaired_k4_and_k1_xor_k3`, `simeck_coset_equiv_witness`, `simeck_fourth_pair_recovery`, `simeck_qubit_count_formula`).
