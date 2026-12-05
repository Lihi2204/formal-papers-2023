# Tolerance to Asynchrony in Algorithms for Multiplication and Modulo

Lean 4 formalization of Arya Tanmay Gupta and Sandeep S Kulkarni, *Tolerance to Asynchrony in
Algorithms for Multiplication and Modulo* (`arXiv:2302.07207`; compiled LaTeX title:
*Multiplication and Modulo are Lattice Linear*).

Every compiled definition, algorithm, theorem, corollary, worked example, and complexity bound in
`main.tex` is formalized in `namespace Papers.arxiv_2302_07207`
and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with four minor discrepancies in the printed pseudocode/statement text documented in
[Formalization Notes](#formalization-notes) alongside compiling counterexamples and sharp repairs.

## Source & Attribution

- **Title**: *Tolerance to Asynchrony in Algorithms for Multiplication and Modulo*
- **Author(s)**: Arya Tanmay Gupta, Sandeep S Kulkarni
- **Copyright**: Copyright © 2023 Arya Tanmay Gupta, Sandeep S Kulkarni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.07207 (`arXiv:2302.07207`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Upstream Reuse

The formalization is organized into four modules re-exported by `Papers/arxiv_2302_07207.lean`:

- **`Papers.arxiv_2302_07207.LatticeLinear`** (`Papers/arxiv_2302_07207/LatticeLinear.lean`):
  MSB-first bitstrings and string slicing/shift operations (`bitVal`, `natToBitString`,
  `bitSlice`, `bitAppend`, `bitShiftRight`, `bitShiftLeft`), product `<`-lattices built directly on
  Mathlib's `Pi.instLattice`, forbidden local states (`Forbidden`), lattice-linear predicates and
  problems (`IsLatticeLinearPred`, `IsLatticeLinearProblem`), persistence under stale reads
  (`forbidden_of_le_of_eq`), Garg's meet-closure criterion (`meet_closed_of_isLatticeLinearPred`),
  unique-optimal-state supremum lattice construction (`linearOrderMoveToTop`,
  `isLatticeLinearProblem_of_unique_optimal`), snap-stabilization (`IsSnapStabilizing` on
  `Cslib.LTS`), and a generic `DagFixpointSystem` proving both worst-case Dijkstra
  `Cslib.Distributed.SelfStabilization.SelfStabilizing` (from arbitrary initial states with zero
  fairness assumption) and asynchronous stale-read convergence (`async_converges`).
- **`Papers.arxiv_2302_07207.SequentialModulo`**
  (`Papers/arxiv_2302_07207/SequentialModulo.lean`):
  Section 5 sequential modulo algorithms (`divisionModulo` with literal counterexample and
  `O(|n|)`-iteration repair; modulo automaton modeled directly with `Cslib.Automata.DA` and
  `TauCeti.DFAO`; Example 2 `M₃`; Figure 3 division-free transition-table sweep with literal
  counterexample and sharp repair) and Section 6.2.3 precomputed `δ_sum` and `δ_mul` transition
  tables (`deltaSum`, `deltaMul`).
- **`Papers.arxiv_2302_07207.ParallelKaratsuba`**
  (`Papers/arxiv_2302_07207/ParallelKaratsuba.lean`):
  Section 4 parallel Karatsuba multiplication on the complete ternary tree (`3^d = |n|^{\lg 3}`
  leaves, `(3^{d+1} - 1) / 2` nodes), algebraic identity with MSB carry bookkeeping
  (`karatsuba_nat_identity`, `karatsubaCarryProduct_eq`, `karatsubaCombine_eq`), literal `BottomUp`
  counterexample (`karatsuba_bottomUpLiteral_counterexample`), equivalence of parent-writes and
  self-updating top-down predicates (`karatsubaTopDown_parent_iff_self`), Theorem 1
  (`theorem_karatsuba_latticeLinear`), Corollary 1 (`corollary_karatsuba_selfStabilizing`,
  `corollary_karatsuba_async_converges`), Example 1 / Figure 1 (`example_100_times_100`), carry
  non-vacuity witness (`karatsuba_nonvacuity_witness`), and time/work complexity recurrences
  (`karatsubaTimeRec_eq`, `karatsubaWorkRec_le`).
- **`Papers.arxiv_2302_07207.ParallelModulo`** (`Papers/arxiv_2302_07207/ParallelModulo.lean`):
  Section 6 parallel log-modulo algorithm on the complete binary tree (`2^{h+1} = 2|n|/|m|` leaves,
  `2^{h+2} - 1 = 4|n|/|m| - 1` nodes), literal disproofs of the printed `≥ |m|` threshold
  (`logModLiteral_wrong_ans_counterexample`, `logModLiteral_not_latticeLinear`) and Algorithm 2
  `Pow` self-squaring action (`logModPowActionLiteral_counterexample`), repaired Theorem 2
  (`theorem_logMod_latticeLinear`), repaired Corollary 2 (`corollary_logMod_selfStabilizing`,
  `corollary_logMod_async_converges`), Example 3 / Figure 4 (`example_11011_mod_11`), non-vacuity
  witness (`logMod_nonvacuity_witness`), and Section 6.2 time bounds (`logMod_level_time_bounds`).

### Upstream Libraries Reused

- **Mathlib**: `Pi.instLattice`, `Pi.lt_def`, `LinearOrder.lift'` on `WithTop`, `Function.update`,
  `List.Lex`, `Prod.Lex`.
- **CSLib**: `Cslib.LTS`, `Cslib.LTS.OmegaExecution`, `Cslib.Automata.DA`.
- **cslib-frontier**: `Cslib.Distributed.SelfStabilization.SelfStabilizing`.
- **TauCeti**: `TauCeti.DFAO`.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2302_07207`.

| Paper reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1, bitstrings & string ops (`L120-126`) | `bitVal`, `natToBitString`, `bitSlice`, `bitAppend`, `bitShiftRight`, `bitShiftLeft`, `bitVal_split_halves`, `bitSlice_merge_adjacent` |
| Definition 1, `<`-lattice (`L171-177`) | `lt_lattice_iff`, `inf_lattice_apply`, `sup_lattice_apply` (on `Pi.instLattice`) |
| Definition 2, forbidden state (`L193-196`) | `Forbidden`, `forbidden_iff_forall_le` |
| Definition 3, lattice-linear predicate / problem (`L199-208`) | `IsLatticeLinearPred`, `IsLatticeLinearProblem`, `meet_closed_of_isLatticeLinearPred`, `isLatticeLinearProblem_of_unique_optimal` |
| Section 2.5, stale-read persistence (`L212-232`) | `forbidden_of_le_of_eq`, `DagFixpointSystem.async_converges` |
| Definition 4, self- & snap-stabilization (`L243-245`) | `IsSnapStabilizing`, `DagFixpointSystem.selfStabilizing_toLTS`, `DagFixpointSystem.isSnapStabilizing_toLTS` |
| Section 4.1, Karatsuba identity & carry (`L323-358`) | `karatsuba_nat_identity`, `karatsubaCarryProduct_eq`, `karatsubaCombine_eq`, `karatsuba_carry_overflow_witness` |
| Algorithm 1 & Theorem 1, Karatsuba lattice linearity (`L360-455, 581-600, 622-624`) | `KaratsubaPredicate`, `karatsubaTopDown_parent_iff_self`, `karatsubaPredicate_iff_eq_target`, `theorem_karatsuba_latticeLinear` |
| Section 4.2, Karatsuba complexity (`L509`) | `karatsubaTimeRec_eq`, `karatsubaWorkRec_le` |
| Example 1 / Figure 1 (`L512-580`) | `example_100_times_100`, `karatsuba_nonvacuity_witness` |
| Corollary 1, Karatsuba stabilization & asynchrony (`L602-606`) | `karatsubaDagSystem`, `corollary_karatsuba_selfStabilizing`, `corollary_karatsuba_async_converges` |
| Section 5.1, `Division-Modulo` (`L637-662`) | `divisionModulo`, `divisionModulo_eq_mod`, `divisionModulo_iterations_le`, `divisionModulo_witness` |
| Section 5.2, modulo automaton & Example 2 (`L664-710`) | `modDA`, `modDFAO`, `modDA_mtr_eq`, `modDFAO_eval_eq`, `mod3DA`, `example_mod3_dfa` |
| Figure 3, division-free transition-table sweep (`L719-745`) | `modDeltaSweep`, `modDeltaSweep_eq_modStep`, `buildModDeltaList`, `buildModDeltaList_getElem` |
| Section 6.2.3, precomputed `δ_sum`, `δ_mul` (`L1042-1043`) | `deltaSum`, `deltaSum_val`, `deltaMul`, `deltaMul_val` |
| Algorithm 2 & Theorem 2, log-modulo lattice linearity (`L791-925, 982-1003`) | `LogModPredicate`, `logModPredicate_iff_eq_target`, `theorem_logMod_latticeLinear`, `logModTarget_canonical_bounds` |
| Section 6.1–6.2, tree size & time bounds (`L791-805, 1026-1044`) | `binaryTree_powerOfTwo_params`, `logMod_level_time_bounds` |
| Example 3 / Figure 4 (`L933-971`) | `example_11011_mod_11`, `logMod_nonvacuity_witness` |
| Corollary 2, log-modulo stabilization & asynchrony (`L1005-1007`) | `logModDagSystem`, `corollary_logMod_selfStabilizing`, `corollary_logMod_async_converges` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2302.07207`), four minor
discrepancies were found between the printed pseudocode/corollary text and the intended algorithms
described in the surrounding prose and worked examples. Each literal discrepancy is witnessed by a
compiling counterexample under standard Lean axioms and resolved by a sharp repair preserving the
paper's theorems and examples:

1. **Algorithm 1 `BottomUp` combine formula (`main.tex:400-402, 451-452`)**:
   In `Forbidden-Karatsuba-Bottom-Up` and the `BottomUp` action, the trailing term is printed as
   `+ ans.(3i+1)` rather than `+ ans.(3i)` (the surrounding prose at `main.tex:353` correctly adds
   the middle-child product `bd = ans.(3i)`), and the left-shift amounts are printed as
   `<< shift.i` and `<< shift.(3i)` rather than `<< (2 * shift.i)` and `<< shift.i` (since
   `shift.i = 2^{h-1}` equals the half-width `|b|`, while `shift.(3i) = 0` at height `h = 1`).
   - *Counterexample*: `Papers.arxiv_2302_07207.karatsuba_bottomUpLiteral_counterexample` shows
     that even on Example 1 (`m = n = 0100₂ = 4`, where no carries occur), the literal formula
     gives root value `5 ≠ 16` (and `4 ≠ 16` even if only `+ ans.(3i)` is corrected while keeping
     the literal shifts).
   - *Repair*: `Papers.arxiv_2302_07207.karatsubaCombine`,
     `Papers.arxiv_2302_07207.ForbiddenKaratsubaBottomUp`, and
     `Papers.arxiv_2302_07207.theorem_karatsuba_latticeLinear` use the corrected shift amounts
     `2 * shift.i` and `shift.i` together with `+ ans.(3i)` and the MSB carry bookkeeping noted at
     `main.tex:355` (`karatsubaCarryProduct_eq`, `karatsuba_carry_overflow_witness`), recovering
     Theorem 1, Corollary 1, and all 13 node values of Example 1 (`example_100_times_100`).
     Note also that `main.tex:381` prints `n.i > 1` where `|n.i| > 1` is meant, and the
     self-updating top-down variant noted at `main.tex:622-624` induces the same global predicate
     as parent-written top-down guards (`karatsubaTopDown_parent_iff_self`).

2. **`Division-Modulo` loop bound and comparison (`main.tex:647-653`)**:
   In Section 5.1, the loop condition is printed as `while (i < |n|)` with 1-based index `i`
   starting at `1` (which skips the final bit `n[|n|]`), and the reduction guard is printed as
   `if ans > m` (which leaves `ans = m` unreduced).
   - *Counterexample*: `Papers.arxiv_2302_07207.divisionModuloLiteral_counterexample` evaluates
     the literal loop on `n = 1000₂ = 8`, `m = 10₂ = 2` (power-of-2 bit-lengths `|n| = 4`,
     `|m| = 2`) and obtains `2 ≠ 8 % 2 = 0`.
   - *Repair*: `Papers.arxiv_2302_07207.divisionModulo` processes all `|n|` bits (`i ≤ |n|`) and
     subtracts whenever `ans ≥ m`, proved exact in `divisionModulo_eq_mod` with at most `|n|`
     iterations (`divisionModulo_iterations_le`).

3. **Figure 3 DFA transition-table loop bounds (`main.tex:719-742`)**:
   In the division-free construction of `δ`, the first loop iterates `0 ≤ i ≤ m_{1/2}` (with
   `m_{1/2} = ⌊m/2⌋`) and writes `q_{2i+1}`, while the second loop iterates `m_{1/2} + 1 ≤ i ≤ m`
   and writes `q_{2i - m}`, which accesses states `q_m` and beyond (outside `{q₀, …, q_{m-1}}`).
   - *Counterexample*: `Papers.arxiv_2302_07207.dfaTableLiteral_counterexample` shows that for
     `m = 3` (`⌊3/2⌋ = 1`) the first loop produces state index `2 * 1 + 1 = 3 ≥ 3`, and for
     `m = 4` (`⌊4/2⌋ = 2`) it produces `4` and `5 ≥ 4`.
   - *Repair*: `Papers.arxiv_2302_07207.modDeltaSweep` and `buildModDeltaList` bound the first
     pass by `i < m / 2`, handle the odd midpoint `i = m / 2` (`2i = m - 1` on bit `0`, wrapping
     to `0` on bit `1`), and bound the second pass by `i < m`, proved equal to the exact modulo
     transition function `modStep` in `modDeltaSweep_eq_modStep` and `buildModDeltaList_getElem`.

4. **Algorithm 2 `Shift` threshold, `Pow` action, and Corollary 2 text (`main.tex:813, 900, 911, 1005-1007`)**:
   - In `Forbidden-Log-Modulo-Shift` (`main.tex:813`) and the `Shift` action (`main.tex:900`), the
     internal-node doubling clause is printed with `shift.(2i) ≥ |m|` instead of `≥ |m|/2`, even
     though the preceding level-2 clause sets `shift = |m|/2`.
     - *Counterexamples*: `Papers.arxiv_2302_07207.logModLiteral_wrong_ans_counterexample` exhibits
       a fixed point of the literal predicate on Example 3 (`n = 00011011₂ = 27`, `m = 11₂ = 3`)
       whose root holds `ans.1 = 2 ≠ 0 = 27 mod 3`. Stronger still,
       `Papers.arxiv_2302_07207.logModLiteral_not_latticeLinear` proves via Garg's meet-closure
       obstruction on `n = 01000100₂ = 68`, `m = 11₂ = 3` that the literal predicate is not lattice
       linear under *any* `<`-lattice (even allowing distinct total orders at every node).
   - In Algorithm 2's `Pow` action (`main.tex:911`), the recursive case is printed as
     `pow.i ← Mod(Mul(pow.i, pow.i), m)` (squaring `pow.i` itself rather than its child
     `pow.(2i)`), which leaves `pow.i = 0` permanently stuck (`logModPowActionLiteral_counterexample`).
   - In Corollary 2 (`main.tex:1005-1007`), the statement repeats the wording of Corollary 1
     ("Algorithm 2 computes multiplication of two numbers with `n^{\lg 3}` threads") rather than
     stating that Algorithm 2 computes `n mod m` with `4|n|/|m| - 1` threads.
   - *Repair*: `Papers.arxiv_2302_07207.ForbiddenLogModShift`, `ForbiddenLogModPow`,
     `LogModPredicate`, `theorem_logMod_latticeLinear`, `corollary_logMod_selfStabilizing`, and
     `corollary_logMod_async_converges` use the threshold `≥ |m|/2` (`w`) and child squaring
     `(pow.(2i))² mod m` (reducing level-2 `2^w % m` so `pow < m` uniformly, including `m = 2`,
     while agreeing with unreduced `2^w` for canonical `m ≥ 3` by `logModTarget_canonical_bounds`),
     recovering Theorem 2, Corollary 2 for `n mod m` on `4|n|/|m| - 1` threads, and all 15 node
     values of Example 3 (`example_11011_mod_11`).
