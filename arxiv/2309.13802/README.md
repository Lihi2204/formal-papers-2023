# While Loops in Coq (`arXiv:2309.13802`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *While Loops in Coq* by David Nowak and Vlad Rusu (`arXiv:2309.13802`,
FROM 2023 / EPTCS 389), proved in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with two repaired statement clarifications in Section 3.2 documented with compiling
counterexamples under `## Formalization Notes`.

## Source & Attribution

- **Title**: *While Loops in Coq*
- **Author(s)**: David Nowak, Vlad Rusu
- **Copyright**: Copyright © 2023 David Nowak, Vlad Rusu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.13802 (`arXiv:2309.13802v1`); DOI: https://doi.org/10.4204/EPTCS.389.8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2309_13802` and build directly on Mathlib's
canonical order-theoretic structures (`PartialOrder`, `OrderBot`, `CompletePartialOrder`,
`IsCompactElement`, `ScottContinuous`, and `ℕ∞` / `ENat`):

| Module | Paper sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2309_13802.Monads` | Section 2 (`sec:monad`) | `Reader`, `Program`, monadic operations (`ret`, `rbind`, `get`, `readerToProgram`, `pbind`, `pseq`, `put`), monad laws, `MachineState`, and register/memory primitives. |
| `Papers.arxiv_2309_13802.OrderTheory` | Section 3.2 | `IsDirectedSet`, `Flat`, `IsAlgebraicCPO`, `ℕ∞` and `Flat` examples (Examples 1–11), `CPOEmbedding`, `CPOEmbedding.rev`, repaired continuous lifting (`continuous_lifting`, `continuous_lifting_inclusion`), and counterexamples to literal `def:embedding` and `th:lifting`. |
| `Papers.arxiv_2309_13802.PartialRecursion` | Sections 3.3–3.4 | `MonotoneFunctional`, `PreservesContinuity`, `fuelApprox`, `infApprox`, `partialFix`, least-fixpoint theorems, `whileFunctionalUncurried`, `whileFunctional`, `whileLoop`, `whileFuel`, `while_unfold`, and `while_iff_while_fuel`. |
| `Papers.arxiv_2309_13802.HoareAndLength` | Sections 4–5 | `HoareTriple`, monadic Hoare rules, `while_fuel_triple`, `while_triple`, `Length`, `lengthProg`, `length_wp`, `length_correct1`, `length_correct2`, `while_terminates`, `length_terminates`, `length_eq_none_of_not_length`, and concrete acyclic/cyclic linked-list witnesses. |
| `Papers.arxiv_2309_13802` | Entrypoint | Re-exports all four modules. |

## Formalization Notes

Two statements in Section 3.2 of `main.tex` (`arXiv:2309.13802`) require small, sharp statement
clarifications; both are accompanied by compiling counterexamples under standard Lean axioms and
by full proofs of the repaired statements and all downstream sections:

1. **Restriction of the lifting equation in Theorem 1 (`th:lifting`, `main.tex:517–523`, `arXiv:2309.13802`) to compact elements**:
   In `main.tex:522`, Theorem 1 asserts the existence of a unique continuous function
   `f : T₁ → T₂` satisfying the global equality $f = \iota_2 \circ f^\circ \circ \iota_1^{-1}$.
   Because Definition 7 (`def:revinj`, `main.tex:500–502`) assigns $\iota_1^{-1}(t) = \bot_1^\circ$
   for every non-compact element $t \in T_1 \setminus \iota_1 S_1^\circ$, the composite
   $\iota_2 \circ f^\circ \circ \iota_1^{-1}$ sends non-compact elements back to
   $\iota_2(f^\circ(\bot_1^\circ))$ and is generally neither continuous nor monotone.
   - **Compiling counterexample:** `Papers.arxiv_2309_13802.lifting_literal_eq_counterexample`
     proves that for the canonical embedding `enatEmbedding : ℕ → ℕ∞` and `f₀ = id : ℕ → ℕ`, no
     Scott-continuous function `f : ℕ∞ → ℕ∞` satisfies
     `f = fun t ↦ enatEmbedding (id (enatEmbedding.rev t))` on all of `ℕ∞`.
   - **Sharp repair:** Restricting the agreement equation to compact elements
     (`∀ t : T₁, IsCompactElement t → f t = ι₂ (f₀ (ι₁.rev t))`, equivalently
     `∀ s : S₁, f (ι₁ s) = ι₂ (f₀ s)`, matching Corollary `cor:lifting` at `main.tex:533` and
     the paper's actual invocation in Section 3.3 step 3 at `main.tex:565–568`) yields the
     repaired Theorem 1 (`Papers.arxiv_2309_13802.continuous_lifting` and
     `continuous_lifting_embed`).

2. **Order-reflection condition in Definition 6 (`def:embedding`, `main.tex:470–482`, `arXiv:2309.13802`)**:
   In `main.tex:473–479`, Definition 6 requires $\iota : S^\circ \to T$ only to be an injective
   monotone map satisfying $\iota(\bot^\circ) = \bot$ and $\iota(S^\circ) = T^\circ$, omitting
   order-reflection ($\iota(x) \preceq \iota(y) \implies x \preceq^\circ y$). Without
   order-reflection, $\iota_1^{-1}$ need not be monotone on $T_1^\circ$, so a monotone map
   $f^\circ : S_1^\circ \to S_2^\circ$ need not admit a continuous (or even monotone) extension
   to $T_1$.
   - **Compiling counterexample:** `Papers.arxiv_2309_13802.lifting_raw_embedding_counterexample`
     models the literal Definition 6 via `RawEmbedding` and exhibits a monotone bijection from
     `Flat Bool` to the 3-element chain `ThreeChain` (an algebraic CPO whose elements are all
     compact), together with `id : Flat Bool → Flat Bool`, for which no Scott-continuous lift
     `f : ThreeChain → Flat Bool` agrees with `f₀` on `Flat Bool`.
   - **Sharp repair:** `Papers.arxiv_2309_13802.CPOEmbedding` strengthens Definition 6 to an
     order-reflecting embedding (`ι x ≤ ι y ↔ x ≤ y`, which implies injectivity and monotonicity).
     Both embeddings in Example `ex:embeddings` (`enatEmbedding` and `flatEmbedding`) and
     canonical compact-subset inclusions (`CompactElem.embedding`, equipped with the induced
     order) satisfy `CPOEmbedding`, yielding `continuous_lifting` and
     `continuous_lifting_inclusion`.

3. **Additional formalization conventions**:
   - Extended natural numbers $\mathbb{N} \cup \{\infty\}$ (`conat`, `main.tex:310`, `400`) are
     represented by Mathlib's canonical `ℕ∞` (`ENat`), where `(n : ℕ∞)` represents `finite n` and
     `⊤` represents `infinity`.
   - The flat PPO/CPO on `Option A` (`ex:flatppo`, `main.tex:338–346`) is wrapped in the 1-field
     structure `Flat A` (with equivalence `Flat.ofOption : Option A ≃ Flat A`) to equip `Option A`
     with the flat `CompletePartialOrder` without introducing orphan instances on `Option`.
   - The machine state `State` (`main.tex:208`) is named `MachineState` inside
     `namespace Papers.arxiv_2309_13802`.
   - In Section 5 (`main.tex:856`), the prose remarks that `while_terminates` is proved by
     induction on `n`; in Lean, `while_terminates` is proved by structural induction on the
     `Length s addr len` derivation (with `n` universally quantified in the induction hypothesis).

## Source-to-Lean Declaration Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2309_13802.*`) |
| :--- | :--- |
| `reader`, `ret`, `rbind`, `get` (`L114–139`) | `Reader`, `ret`, `rbind`, `get` |
| `program`, `reader_to_program`, `bind`, `put`, `;;` (`L157–222`) | `Program`, `readerToProgram`, `pbind`, `put`, `pseq` |
| `State`, register/memory ops, `length` (`L208–241`) | `MachineState`, `readReg1`, `writeReg1`, `readReg2`, `writeReg2`, `incrReg2`, `readAddr`, `lengthProg` |
| Def. `def:ppo` (`L324–328`) | `[PartialOrder S] [OrderBot S]` (Mathlib) |
| Ex. `ex:natppo` (`L330–335`) | `PartialOrder ℕ`, `OrderBot ℕ` (Mathlib) |
| Ex. `ex:flatppo` (`L338–343`) | `Flat`, `Flat.instPartialOrder`, `Flat.instOrderBot` |
| Def. `def:directed` (`L349–353`) | `IsDirectedSet` |
| Ex. `ex:directednat` & chain remark (`L356–366`) | `isDirectedSet_nat_of_nonempty`, `isDirectedSet_of_isChain` |
| Ex. `ex:directedflat` (`L369–375`) | `Flat.isDirectedSet_iff` |
| Def. `def:cpo` (`L377–381`) | `CompletePartialOrder` (Mathlib) |
| Ex. `def:conat` (`L386–397`) | `CompletePartialOrder ℕ∞`, `isDirectedSet_enat_of_nonempty`, `enat_sSup_eq_of_isGreatest`, `enat_sSup_eq_top_of_no_greatest` |
| Unlabeled Flat CPO example (`L403–409`) | `Flat.instCompletePartialOrder`, `Flat.sSup_singleton`, `Flat.sSup_bot_of` |
| Def. `def:compact` (`L413–417`) | `IsCompactElement` (Mathlib), `isCompactElement_iff_cpo` |
| Ex. `ex:conatcompacts` (`L420–425`) | `enat_isCompactElement_iff` |
| Ex. `ex:optioncompacts` (`L428–433`) | `Flat.isCompactElement_all` |
| Def. `def:algebraic` (`L437–441`) | `IsAlgebraicCPO` |
| Ex. `ex:conatalgebraic` (`L443–453`) | `instIsAlgebraicCPOENat` |
| Ex. `ex:flatalgebraic` (`L455–466`) | `instIsAlgebraicCPOFlat` |
| Def. `def:embedding` (`L470–482`) | `CPOEmbedding` (repaired), `RawEmbedding` (literal, for counterexample) |
| Ex. `ex:embeddings` (`L484–489`) | `enatEmbedding`, `flatEmbedding` |
| Def. `def:revinj` (`L497–503`) | `CPOEmbedding.rev`, `CPOEmbedding.rev_apply`, `CPOEmbedding.rev_of_not_mem_range`, `CPOEmbedding.rev_unique` |
| Def. `def:cont` (`L510–515`) | `ScottContinuous` (Mathlib), `scottContinuous_iff_cpo` |
| Thm. `th:lifting` (`L517–523`) | `continuous_lifting` (repaired), `lifting_literal_eq_counterexample`, `lifting_raw_embedding_counterexample` |
| Cor. `cor:lifting` (`L527–534`) | `continuous_lifting_embed`, `continuous_lifting_inclusion` |
| Section 3.3 steps 1–8 (`L536–597`) | `MonotoneFunctional`, `PreservesContinuity`, `fuelApprox`, `fuelApprox_monotone`, `infApprox`, `enat_succ_scottContinuous`, `infApprox_shift_unique`, `infApprox_succ`, `partialFix`, `partialFix_fixpoint`, `isLeast_fixpoint_of_isLUB_iter`, `partialFix_isLUB_iter`, `partialFix_least_fixpoint`, `partialFix_eq_some_iff_fuelApprox` |
| Section 3.4 `While'`, `while'`, `While`, `while` (`L599–675`) | `whileFunctionalUncurried`, `whileFunctionalUncurried_monotone`, `whileFunctionalUncurried_preservesContinuity`, `whileUncurried`, `whileUncurried_least_fixpoint`, `whileFunctional`, `whileLoop`, `whileLoop_least_fixpoint` |
| `while_unfold` (`L681–684`) | `while_unfold` |
| `while_iff_while_fuel` (`L691–694`) | `whileFuel`, `while_iff_while_fuel` |
| `hoare_triple` (`L713–716`) | `HoareTriple` |
| `while_triple` (`L728–731`) | `while_triple` |
| `while_fuel_triple` (`L743–746`) | `while_fuel_triple` |
| `Length` (`L778–783`) | `Length` (`Length.length_nil`, `Length.length_cons`) |
| `length_wp` (`L761–766`) | `length_wp` |
| `length_correct1` (`L814–815`) | `length_correct1` |
| `length_correct2` (`L826–827`) | `length_correct2` |
| `while_terminates` (`L840–846`) | `while_terminates` |
| `length_terminates` (`L862–866`) | `length_terminates` |
| Divergence on cyclic lists (`L872`) | `length_eq_none_of_not_length`, `length_diverges_cyclic_witness` |

## Related formalizations

- **Original Rocq/Coq formalization (David Nowak, Vlad Rusu)** — Original Rocq/Coq formalization described in arXiv:2309.13802; this Lean 4 package is an independent AI-generated formalization from the paper.
