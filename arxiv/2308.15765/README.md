# Cryptanalysis of a Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field

Lean 4 formalization of the algebraic and combinatorial framework, reductions, and cryptanalytic
constructions of Bianca Sosnovski, *Cryptanalysis of a Cayley Hash Function Based on Affine Maps in
one Variable over a Finite Field* (`arXiv:2308.15765v3`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Cryptanalysis of a Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field*
- **Author(s)**: Bianca Sosnovski
- **Copyright**: Copyright © 2023 Bianca Sosnovski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15765 (`arXiv:2308.15765v3`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This formalization covers the algebraic definitions, group-theoretic identities, collision
reductions, short-collision existence (`t * (Nat.log 2 p + 1)` bits), and concrete `𝔽₅` witnesses
of `arXiv:2308.15765v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
using `TauCeti.AffineGroup (ZMod p)` (`Multiplicative (ZMod p) ⋊ (ZMod p)ˣ`),
`Matrix.SpecialLinearGroup (Fin 2) R`, and `FreeMonoid α` as canonical carriers.

**Scope of computational notions:** In `main.tex` (Definition 1, lines 122–131; Section 2,
lines 155–161; Section 4, line 241), collision resistance is defined computationally
("computationally infeasible"), and Section 4 cites Monico's *heuristic* probabilistic RMSSP
algorithm (`O(n² log n)` expected time for `n ≥ 2^{√(2 log₂ p)}`). Computational complexity
models and Monico's heuristic RMSSP solver are outside the algebraic scope of this formalization:
- `IsPreimage`, `IsSecondPreimage`, `IsCollision`, `HasCollision`, and `CollisionFree`
  (`¬ HasCollision h`, i.e. mathematical injectivity) formalize the underlying mathematical
  predicates of Definition 1.
- The substantive cryptanalytic content of Section 4 and Section 5 is formalized via exact
  algebraic reductions (`monico_subsetSum_soundness`, `monico_subsetSum_soundness_baseWord`,
  `isCollision_gmHash_spliceEvery`, `isCollision_gmHash2_spliceEvery`,
  `gmHash_gmSwapWord_eq_iff`, `isCollision_gmHash_gmSwapWord`, `isCollision_gmHash2_gmSwapWord`),
  together with short `t * (Nat.log 2 p + 1)`-bit collision existence via pigeonhole on
  `gmSwapWord` (`exists_short_gmHash_gmHash2_collision`) and mathematical non-collision-freeness
  (`ghaffariMostaghim_hasCollision`, `ghaffariMostaghim_gmHash2_not_collisionFree`).

| Paper Section | Informal Item | Lean 4 Module & Declarations |
| :--- | :--- | :--- |
| Section 1 (`main.tex`, lines 80–104) | Zémor (1991) and Tillich–Zémor (1994) `SL₂` Cayley hash generators | `Papers/arxiv-2308.15765/CayleyHash.lean`: `zemorGenA`, `zemorGenB`, `tillichZemorMatrixA`, `tillichZemorMatrixB`, `det_tillichZemorMatrixA`, `det_tillichZemorMatrixB`, `tillichZemorGenA`, `tillichZemorGenB` |
| Section 2 (Definition 1, lines 122–133) | Mathematical preimage, second-preimage, and collision predicates (non-computational); second preimages yield collisions | `Papers/arxiv-2308.15765/CayleyHash.lean`: `IsPreimage`, `IsSecondPreimage`, `IsCollision`, `HasCollision`, `CollisionFree`, `IsSecondPreimage.isCollision`, `hasCollision_of_isSecondPreimage`, `not_isSecondPreimage_of_collisionFree` |
| Section 2 (Definition 2, lines 137–162) | Cayley hash evaluation, generating-subset condition, concatenation homomorphism, binary example `101011 ↦ B A B A B²`, and the balance, representation, and factorization problems | `Papers/arxiv-2308.15765/CayleyHash.lean`: `cayleyHash`, `cayleyHash_append`, `cayleyHashFreeMonoidHom`, `IsCayleyGeneratorMap`, `binaryCayleyHash`, `binaryCayleyHash_example_101011`, `BalanceSolution`, `RepresentationSolution`, `FactorizationSolution`, `nonempty_balanceSolution_iff`, `nonempty_factorizationSolution_iff` |
| Section 3.1 (lines 179–201) | 1D affine maps `x ↦ ax + b`, isomorphism with `2 × 2` upper-triangular matrices, non-commutativity criterion, free semigroup over `ℤ`, and Shpilrain–Sosnovski generators `f₀(x) = 2x + 1`, `f₁(x) = 3x + 1` and hash `H` over `𝔽_p` (`p > 3`) | `Papers/arxiv-2308.15765/CayleyHash.lean`: `affineElem`, `affineLinear`, `affineTranslation`, `affineToMatrix`, `affineToMatrix_injective`, `upperTriangularAffineMatrix_comm_iff`, `int_ssGenerators_not_comm`, `int_affine_semigroup_free`, `int_ssGenerators_free`, `ssGen0`, `ssGen1`, `ssSubgroup`, `isCayleyGeneratorMap_ssGenSubgroup`, `ssGen0_mul_ssGen1_ne_ssGen1_mul_ssGen0`, `ssGroupHash`, `ssPairHash`, `ssPairHash_eq_iff` |
| Section 3.2 (lines 203–221) | Two-pass hash `H₂`, Ghaffari–Mostaghim standing parameters and periodic perturbation hashes `Ĥ` and `Ĥ₂`, 1-indexed product formula `∏_{i=1}^l C_i`, `t`-divisible prefix homomorphism law, `t`-bit block evaluation `Ĥ(B) = H(B) g`, and `⌊l / t⌋` extra multiplications by `g` | `Papers/arxiv-2308.15765/GhaffariMostaghim.lean`: `bitvecXor`, `xorPad`, `ssHash2`, `IsGMParam`, `isGMParam_ssGen0_mul_ssGen1`, `gmStepFactor`, `gmHashShift`, `gmHash`, `gmHash_eq_fin_prod`, `gmHash2`, `gmHash_append_of_dvd`, `gmHash_eq_ssGroupHash_mul_of_length_eq`, `gmExtraMulCount_eq_div` |
| Section 4 (lines 223–241) | Monico's algebraic attack reduction: linear coefficient `r = 2^a 3^b`, `L = a + b`, base word `(AB)^n A^{a-n} B^{b-n}`, and the `AB ↔ BA` prefix-swap reduction to the Modular Subset-Sum Problem `∑_{j=0}^{n-1} x_j 6^j ≡ s - u (mod p)` (excluding the heuristic RMSSP runtime analysis) | `Papers/arxiv-2308.15765/GhaffariMostaghim.lean`: `length_eq_countZeros_add_countOnes`, `affineLinear_ssGroupHash`, `three_inv_pow_mul_affineLinear_ssGroupHash`, `monicoPrefixWord`, `monicoBasePrefix`, `monicoBaseWord`, `modularSubsetSum`, `modularSubsetSumSix`, `affineTranslation_monicoPrefixWord_sub_base`, `monico_subsetSum_soundness`, `monico_subsetSum_soundness_baseWord` |
| Section 5 (Lemma 1 & Lemma 2, lines 267–304) | Collision lifting from `H` to `H₂` (Lemma 2) and from `Ĥ` to `Ĥ₂` under length congruence modulo `t` (Lemma 1) | `Papers/arxiv-2308.15765/Cryptanalysis.lean`: `ssHash2_eq_of_ssGroupHash_eq`, `isCollision_ssHash2_of_isCollision_ssGroupHash`, `isCollision_ssGroupHash_padded_of_isCollision`, `gmHash2_eq_of_gmHash_eq_of_length_mod_eq`, `gmHash2_eq_of_gmHash_eq_of_dvd_length`, `isCollision_gmHash2_of_isCollision_gmHash_of_length_mod_eq`, `isCollision_gmHash2_of_isCollision_gmHash_of_dvd_length` |
| Section 1 & Section 5 (Theorem, lines 115–116 & 307–354) | Periodic block splicing `m ↦ m_*` and its exact `↔` cancellation characterization, two-stage block model, unconditional algebraic Modular Subset-Sum reduction for `Ĥ` and `Ĥ₂`, short `t * (Nat.log 2 p + 1)`-bit collision existence, and mathematical non-collision-freeness (`¬ CollisionFree`) of `Ĥ₂` | `Papers/arxiv-2308.15765/Cryptanalysis.lean`: `spliceEvery`, `spliceEvery_injective`, `length_spliceEvery_mod`, `gmHash_spliceEvery_eq_ssGroupHash`, `gmHash_spliceEvery_eq_ssGroupHash_iff`, `gmBlockHash_eq_ssGroupHash`, `isCollision_gmHash_spliceEvery`, `isCollision_gmHash2_spliceEvery`, `gmSwapWord`, `gmHash_gmSwapWord_eq_iff`, `isCollision_gmHash_gmSwapWord`, `isCollision_gmHash2_gmSwapWord`, `exists_short_gmHash_gmHash2_collision`, `ghaffariMostaghim_hasCollision_via_spliceEvery`, `ghaffariMostaghim_hasCollision`, `ghaffariMostaghim_gmHash2_not_collisionFree` |
| Section 5 (Counterexamples & `𝔽₅` witnesses) | Concrete `𝔽₅` counterexamples for unconditioned Lemma 1, raw `H(b') = g⁻¹` bit-level splicing, and non-existence of splicing preimages `b'` for valid `(p = 5, t = 3, g = f₀ f₁²)`, plus positive end-to-end `𝔽₅` collision witnesses | `Papers/arxiv-2308.15765/ErrataWitnesses.lean`: `f5CanonicalEncode`, `f5CanonicalEncode_injective`, `lemma1_unconditioned_counterexample_of_nonempty`, `lemma1_unconditioned_counterexample`, `theorem_proof_raw_H_preimage_counterexample`, `spliceEvery_preimage_nonexistence_counterexample`, `f5_end_to_end_splice_collision`, `f5_t3_direct_swap_collision` |

## Formalization Notes

Three intermediate bit-level steps in Section 5 of `arXiv:2308.15765v3`
(`main.tex`) require sharper conditions as stated; all three are
repaired at the algebraic level below, yielding both an exact splicing reduction and an
unconditional direct Modular Subset-Sum reduction (`gmSwapWord`) with short
`t * (Nat.log 2 p + 1)`-bit collisions for both `Ĥ` and `Ĥ₂` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Length-congruence condition modulo `t` in Lemma 1 (`main.tex:267–284`, specifically line 277, `arXiv:2308.15765v3`):**
   Lemma 1 states unconditionally that any collision `(m, m')` for `Ĥ` is also a collision for
   `Ĥ₂(m) = Ĥ(m ‖ (Ĥ(m) ⊕ c_rnd))`, using the factorization
   `Ĥ(m ‖ (Ĥ(m) ⊕ c_rnd)) = Ĥ(m) Ĥ(Ĥ(m) ⊕ c_rnd)` (`main.tex:277`). By the definition of `Ĥ`
   (`main.tex:213–216`), `g` is inserted at every 1-indexed bit position divisible by `t`, so in a
   concatenation `m ‖ s` the suffix bits shift by `|m|`. Thus the suffix factors for `m ‖ s` and
   `m' ‖ s` agree whenever `|m| ≡ |m'| (mod t)` (and the literal factorization at `main.tex:277`
   holds when `t ∣ |m|` and `t ∣ |m'|`), whereas unconditioned Lemma 1 fails when
   `|m| ≢ |m'| (mod t)`.
   - **Formal counterexamples:** `Papers.«arxiv-2308.15765».lemma1_unconditioned_counterexample_of_nonempty`
     and `Papers.«arxiv-2308.15765».lemma1_unconditioned_counterexample` over `𝔽₅` with valid
     standing parameters `t = 2`, `g = f₀³ ∈ G \ {e, f₀, f₁}` (`IsGMParam`), `m = [false]`,
     `m' = [false, false]`, and matching-length mask `c_rnd` (instantiated with the injective 6-bit
     encoding `f5CanonicalEncode`).
   - **Repaired statements:** `Papers.«arxiv-2308.15765».isCollision_gmHash2_of_isCollision_gmHash_of_length_mod_eq`
     and `Papers.«arxiv-2308.15765».isCollision_gmHash2_of_isCollision_gmHash_of_dvd_length`.

2. **Bit-level splicing condition vs. raw `H(b') = g⁻¹` in the proof of the Main Theorem (`main.tex:313–329`, `arXiv:2308.15765v3`):**
   Lines 313–328 choose a bit string `b'` with `H(b') = g⁻¹`, splice `b'` after every `t`-bit block
   of `m` to form `m_*`, and write `Ĥ(m_*) = f_{m₁} ⋯ f_{m_t} g H(b') ⋯ f_{m_{l₁}} = H(m)`. Under
   the bit-level definition of `Ĥ`, `g` is also inserted at bit positions inside `b'` divisible by
   `t` and subsequent bit indices shift by `|b'|`, so `∀ m, Ĥ(spliceEvery t b' m) = H(m)` holds if
   and only if `t ∣ |b'|` and `Ĥ(b') = g⁻¹` (proved in
   `Papers.«arxiv-2308.15765».gmHash_spliceEvery_eq_ssGroupHash_iff`).
   - **Formal counterexample:** `Papers.«arxiv-2308.15765».theorem_proof_raw_H_preimage_counterexample`
     over `𝔽₅` with `t = 2`, `g = f₀² ∈ G \ {e, f₀, f₁}`, `b' = [false, false]` (`H(b') = g⁻¹`),
     and `m = [false, false]`, where `Ĥ(spliceEvery 2 b' m) = (f₀² g)² = 1 ≠ f₀² = H(m)`.
   - **Repaired statements:** `Papers.«arxiv-2308.15765».gmHash_spliceEvery_eq_ssGroupHash`,
     `Papers.«arxiv-2308.15765».gmHash_spliceEvery_eq_ssGroupHash_iff`,
     `Papers.«arxiv-2308.15765».isCollision_gmHash_spliceEvery`,
     `Papers.«arxiv-2308.15765».isCollision_gmHash2_spliceEvery` (witnessed on `𝔽₅` by
     `Papers.«arxiv-2308.15765».f5_end_to_end_splice_collision`), and the two-stage block identity
     `Papers.«arxiv-2308.15765».gmBlockHash_eq_ssGroupHash` under `H(b') = g⁻¹`.

3. **Parameter choices where no bit-level splicing preimage `b'` exists (`main.tex:313–339`, `arXiv:2308.15765v3`):**
   Even under the sharp bit-level condition `t ∣ |b'| ∧ Ĥ(b') = g⁻¹`, the subgroup generated by
   `t`-bit block hashes `{Ĥ(B) : |B| = t}` need not contain `g⁻¹`.
   - **Formal counterexample:** `Papers.«arxiv-2308.15765».spliceEvery_preimage_nonexistence_counterexample`
     over `𝔽₅` with valid standing parameters `t = 3`, `g = f₀ f₁² ∈ G \ {e, f₀, f₁}`: every 3-bit
     block hash has linear slope in `{1, 4}`, whereas `g⁻¹` has linear slope `2 ∉ {1, 4}`, so no
     `b'` satisfies `3 ∣ |b'| ∧ Ĥ(b') = g⁻¹` or `∀ m, Ĥ(spliceEvery 3 b' m) = H(m)`.
   - **Unconditional algebraic reduction and short-collision existence:**
     `Papers.«arxiv-2308.15765».gmHash_gmSwapWord_eq_iff`,
     `Papers.«arxiv-2308.15765».isCollision_gmHash_gmSwapWord`,
     `Papers.«arxiv-2308.15765».isCollision_gmHash2_gmSwapWord`,
     `Papers.«arxiv-2308.15765».exists_short_gmHash_gmHash2_collision`,
     `Papers.«arxiv-2308.15765».ghaffariMostaghim_hasCollision`, and
     `Papers.«arxiv-2308.15765».ghaffariMostaghim_gmHash2_not_collisionFree` establish an
     unconditional algebraic reduction from Modular Subset-Sum (`∑ x_j R^j ≡ ∑ x'_j R^j (mod p)`)
     directly to collisions for both `Ĥ` and `Ĥ₂` using `t`-bit swap blocks
     `01 ‖ 0^{t-2}` vs `10 ‖ 0^{t-2}` for every prime `p > 3`, period `t > 1`, and perturbation
     `g`, together with short length `t * (Nat.log 2 p + 1)` collisions and mathematical
     non-collision-freeness (`¬ CollisionFree`), witnessed explicitly at `(p = 5, t = 3, g = f₀ f₁²)`
     in `Papers.«arxiv-2308.15765».f5_t3_direct_swap_collision`.
