# Formalization of *"NFT formalised"* (`arXiv:2310.14600v1`)

This directory contains a `sorry`-free Lean 4 formalization of Martha N. Kamkuemah and
J. W. Sanders, *"NFT formalised"* (`arXiv:2310.14600v1`, `NFT3.tex`,
compiled lines `1–1111`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external megatheorems or unproven conjecture hypotheses. One Case-1 statement
discrepancy in Equation `(14)` (`\label{eq.(d)}`, line 902) is documented with a formal disproof
and repaired faithfully in `## Formalization Notes`.

## Formalization Notes

1. **Equation `(14)` (`\label{eq.(d)}`, `NFT3.tex:902`, `arXiv:2310.14600v1`) — Missing `x ≠ cc` exclusion on the privacy property**

   - **Compiled source statement**: In Section 5 (*Case study: serving legal notice*), lines 895–903 state:
     *"Furthermore the court knows that nn has been served privately. The only way for others to know about nn is by rr telling them. So ruling out rr's private communications after receiving nn,"* followed by Display `(14)` (`\label{eq.(d)}`, line 902):
     $$K_{cc} \bigl((K_x\,\phi_3) \implies x = rr\bigr).$$
     Read literally with `x` ranging over the entire population `Pop` (introduced at line 861), Display `(14)` includes `x = cc`. However, Equation `(12)` (`\label{eq.(b)}`, line 889) requires $K_{cc}\,\phi_3$. Whenever the court belongs to the population (`cc ∈ Pop`), is distinct from the recipient (`cc ≠ rr`), and court knowledge satisfies the truth axiom (`[(R cc).IsRefl]`, Section 3 line 429), instantiating `x = cc` at the actual world yields `cc = rr`, contradicting `cc ≠ rr`.
   - **Formal disproof and counterexample**:
     - `Papers.arxiv_2310_14600.ServicePropDLiteral` (`Papers/arxiv_2310_14600/LegalNotice.lean`) formalizes the literal unguarded quantifier `∀ x ∈ Pop, w' ∈ knows R x φ₃ → x = rr`.
     - `Papers.arxiv_2310_14600.not_servicePropB_and_servicePropDLiteral` proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that `w ∈ ServicePropB R cc φ₃ ∧ w ∈ ServicePropDLiteral R Pop cc rr φ₃` is uninhabited whenever `cc ∈ Pop`, `cc ≠ rr`, and `(R cc).IsRefl`.
     - `Papers.arxiv_2310_14600.exists_s5_servicePropB_not_servicePropDLiteral` exhibits an explicit 4-world multi-agent S5 Kripke model over `PopAgent` (`{cc, rr, bystander}`) witnessing `(true, true) ∈ ServicePropB R .cc φ₃` and `(true, true) ∉ ServicePropDLiteral R Set.univ .cc .rr φ₃`.
   - **Adjusted formulation and downstream preservation**: In accordance with the accompanying prose at line 896 (*"for others"*), `Papers.arxiv_2310_14600.ServicePropD` adds the exact exclusion `x ≠ cc` (`∀ x ∈ Pop, x ≠ cc → w' ∈ knows R x φ₃ → x = rr`), restoring joint satisfiability with Equations `(11)–(13)` across Lemma 2 (`\label{lem.serve}`, `exists_kripke_models_service_table`) and Theorem 3 (`\label{thm.sln}`, `nft_service_achieves_properties`, `nft_service_of_blockchain_trace`, `exists_nft_service_blockchain_witness`).

## Source & Attribution

- **Title**: *"NFT formalised"*
- **Authors**: Martha N. Kamkuemah and J. W. Sanders
- **Source**: [https://arxiv.org/abs/2310.14600](https://arxiv.org/abs/2310.14600)
  (`arXiv:2310.14600v1`, `cs.LO` / `math.LO`, submitted 2023-10-23; latest available version)
- **Copyright**: Copyright © 2023 Martha N. Kamkuemah and J. W. Sanders. Retained under the
  Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the original work and this
  adaptation are provided "as-is" and "as-available", without warranties of any kind, express,
  implied, statutory, or otherwise.
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2310_14600.lean` and
  `Papers/arxiv_2310_14600/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint `arXiv:2310.14600v1`.
- **Non-Endorsement**: Nothing in this adaptation constitutes or implies permission to assert or
  imply that the original authors or rightsholders are connected with, sponsor, or endorse this
  formalization.

## Mathematical Overview & Scope

The paper specifies non-fungible tokens (NFTs) by combining functional temporal ownership invariants
with multi-agent epistemic logic, verifies a distributed blockchain implementation (both without and
with originator royalties) against that specification, and applies the resulting epistemic
framework to a case study comparing methods of serving a legal notice:

1. **Ownership and Temporal Laws (Section 2, `\label{sec.owns}` & `\label{sec.laws}`)**:
   Over discrete time $\mathbb{T} \cong \mathbb{N}$ equipped with linear temporal logic operators
   $\Box$ (`always`, `Globally`) and $\bigcirc$ (`next`) bridged to `LTL.Formula`
   (`PaperLib.Logic.Temporal.Syntax`), Definition 1 models ownership
   $Owns : Agent \times Asset \times \mathbb{T} \to \mathbb{B}$ relative to the temporal set
   $Asset_{\exists}$ of existing assets. Subsection 2.1 formulates six temporal laws
   (`\label{eq.atleastone}` to `\label{eq.inccc}`):
   - Laws (1)–(3) (`HasAtLeastOneOwner`, `HasAtMostOneOwner`, `NonExistingHasNoOwner`, combined as
     `IsValidOwnership`), implying unique ownership $\exists! a,\, Owns(a, \alpha, t)$ for every
     existing asset $\alpha \in Asset_{\exists}(t)$ and inducing an explicit bijection
     `IsValidOwnership.equivOwnedPairs` between $Asset_{\exists}(t)$ and active ownership pairs
     `ownedPairs Owns t`.
   - Law (4) (`ExistingAssetsIncreasing`): $Asset_{\exists}(t) \subseteq Asset_{\exists}(t + 1)$.
   - Law (5) (`OwnedPairsCardIncreasing`): $\# Owns(t) \le \# Owns(t + 1)$, derived from Laws
     (1)–(4) (`IsValidOwnership.ownedPairsCardIncreasing_of_existingAssetsIncreasing`), plus a
     witness (`exists_validOwnership_agentAssets_card_strict_decrease`) showing an individual agent's
     asset count can strictly decrease while `#Owns` increases.
   - Law (6) (`OwnerHistoryPrefixIncreasing`): chronological past-owner lists grow by prefix
     extension (`<+:`), constructed canonically via `canonicalOwnerHistory` and implying monotone
     originator commission accumulation (`sum_royalties_le_of_isPrefix`).
   - Group ownership by nonempty sets of agents (`GroupAgent`, `groupOwns`,
     `isValidOwnership_groupOwns`), assigning $\emptyset$ to non-existing assets.
2. **Epistemic Logic, Public Certifiability, and Trust Extension (Section 3 `\label{sec.nft}` &
   Section 4 Lemma 1 `\label{lem.trust}`)**:
   On multi-agent Kripke frames `R : Agent → SetRel W W` (`PaperLib.Logic.Modal.Defs`, bridged
   to `MultiModal.Formula` in `PaperLib.Logic.NeighborhoodModal.Semantics`), knowledge
   $K_x \phi$ (`knows`) and variable-value knowledge $K_x v := \exists w,\, K_x(v = w)$
   (`knowsVal`) define public certifiability $PC(A, \phi) := \forall x, y \in A,\, K_x K_y \phi$
   (Definition 2, `publiclyCertified` and `publiclyCertifiedVal`):
   - Truth-axiom consequences $PC(A, \phi) \implies (\forall y \in A,\, K_y \phi)$ and
     $PC(A, \phi) \implies \phi$ (`mem_knows_of_mem_publiclyCertified`,
     `mem_of_mem_publiclyCertified`), with nonemptiness sharpness
     (`exists_publiclyCertified_empty_not_mem`).
   - The website-email-to-friends counterexample (`exists_certified_not_publiclyCertified`) on a
     3-agent S5 Kripke frame separating certification from public certifiability.
   - Invariance of variable-value knowledge under an injective token function $\tau$ into bitstrings
     `Bitstring := List Bool`: $K_x \tau(Owns(a, \alpha, t)) \iff K_x Owns(a, \alpha, t)$
     (`knowsVal_comp_of_injective`, `mem_knowsVal_token_iff`, `mem_knowsVal_token_owns_iff`).
   - Closure of $PC$ under agent subsets (`publiclyCertified_anti`), non-closure under union
     (`exists_publiclyCertified_not_union`), and Lemma 1 (`\label{lem.trust}`,
     `publiclyCertified_union_singleton_of_honestComm`, `publiclyCertified_union_singleton_of_comm`)
     extending $PC(A, \phi)$ to $PC(A \cup \{x\}, \phi)$ via honest communications
     $v_x \to x : PC(A, \phi)$ and $v_x \to A : K_x \phi$ for $v_x \in A$.
   - Epistemic parallel composition for group ownership (`groupRel`,
     `publiclyCertifiedVal_groupRel_univ_iff`).
3. **NFT Specification $\mathcal{N}$ and Blockchain Implementation (Definition 3 `\label{def.nft}` &
   Section 4 `\label{sec.impl}`)**:
   Definition 3 (`SatisfiesNFTSpec`) combines Laws (1)–(3) with
   $PC(Agent, \tau(Owns(a, \alpha, t)))$. Section 4 models blockchain blocks (`Block.mint`,
   `Block.tx`, `Block.deposit`, `Block.reward`, `Block.withdrawal`, `Block.txO`, `Block.txOr`),
   chronological owner search $as(\alpha)$ (Equation `(10)` `\label{eq.search}`, `bcOwnerHistory`),
   header-only token filtering (`bcOwnerHistory_filter_isSome_token`), financial balance (Equation
   `(8)` `\label{eq.balance}`, `bcBalance`), originator lookup (`bcOriginator?`), and guarded
   operations `mintOp`, `depositOp`, `rewardOp`, `withdrawalOp`, `txOp`, `txOOp`, and `txOrOp`.
   The formalization establishes Equation `(9)` (`\label{eq.Ae}`,
   `bcExistingAssets_traceBlockchain_eq_minted`), Theorem 1 (`\label{thm.corr}`,
   `blockchain_correctness_thm`) from Equation `(7)` and Lemma 1, the Royalties
   Corollary Theorem 2 (`\label{sec.royal}`, `blockchain_royalties_correctness_thm`), group
   extensions, financial safety (`bcBalance_nonneg_of_trace`), and multi-world non-vacuity
   witnesses (`exists_base_blockchain_trace_satisfiesNFTSpec`,
   `exists_royalty_blockchain_trace_satisfiesNFTSpec`).
4. **Case Study: Serving Legal Notice (Section 5 `\label{sec.law}`)**:
   Formalizes the five service methods (`ServiceMethod`), Equations `(11)–(14)` (`\label{eq.(a)}` to
   `\label{eq.(d)}`), a Case-1 disproof (`not_servicePropB_and_servicePropDLiteral`) and sharp
   repair (`ServicePropD`) of Equation `(14)`, epistemic deduction and refutation rules, Theorem 3
   (`\label{thm.sln}`, `nft_service_achieves_properties`, `nft_service_of_blockchain_trace`), a
   blockchain-backed multi-world witness for method $(\varepsilon)$
   (`exists_nft_service_blockchain_witness`), and Lemma 2 (`\label{lem.serve}`,
   `exists_kripke_models_service_table`) witnessing all five rows of the Section 5 table.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2, Subsection 2.1 | [`Papers/arxiv_2310_14600/Ownership.lean`](Papers/arxiv_2310_14600/Ownership.lean) | LTL operators over $\mathbb{T} = \mathbb{N}$ bridged to `LTL.Formula`, Definition 1, Laws (1)–(6) (`\label{eq.atleastone}` to `\label{eq.inccc}`), Law (5) derivation, canonical owner history (`canonicalOwnerHistory`), individual-agent asset decrease witness, and group ownership (`GroupAgent`). |
| Section 3, Section 4 Lemma 1 | [`Papers/arxiv_2310_14600/Epistemic.lean`](Papers/arxiv_2310_14600/Epistemic.lean) | Multi-agent Kripke operators $K_x \phi$ (`knows`) and $K_x v$ (`knowsVal`) bridged to `MultiModal.Formula`, Definition 2 (`\label{def.pc}`, `publiclyCertified`, `publiclyCertifiedVal`), website-email separation counterexample, token injection equivalence $K_x \tau(v) \iff K_x v$, subset closure, union counterexample, Lemma 1, and `groupRel`. |
| Section 3 Def. 3, Section 4 | [`Papers/arxiv_2310_14600/BlockchainDefs.lean`](Papers/arxiv_2310_14600/BlockchainDefs.lean) | Definition 3 (`\label{def.nft}`, `SatisfiesNFTSpec`), blockchain ledger carriers (`StdTx`, `OwnershipToken`, `Block`, `Blockchain`), search $as(\alpha)$ (`\label{eq.search}`, `bcOwnerHistory`), balance (`\label{eq.balance}`, `bcBalance`), guarded operations (`mintOp`, `depositOp`, `rewardOp`, `withdrawalOp`, `txOp`, `txOOp`, `txOrOp`), and execution traces (`traceBaseBlockchain`, `traceRoyaltyBlockchain`). |
| Section 4 (`\label{sec.impl}`: Subsections 4.1–4.5) | [`Papers/arxiv_2310_14600/Blockchain.lean`](Papers/arxiv_2310_14600/Blockchain.lean) | Header token filtering, $\tau$-injective history recovery, operation invariants, financial safety (`bcBalance_nonneg_of_trace`), Laws (1)–(6) on traces, Equation `(9)`, Theorem 1, Theorem 2, and group correctness theorems. |
| Section 4 Theorems 1–2 | [`Papers/arxiv_2310_14600/BlockchainWitnesses.lean`](Papers/arxiv_2310_14600/BlockchainWitnesses.lean) | Multi-world S5, multi-node, positive-cost non-vacuity witnesses (`exists_base_blockchain_trace_satisfiesNFTSpec`, `exists_royalty_blockchain_trace_satisfiesNFTSpec`). |
| Section 5 | [`Papers/arxiv_2310_14600/LegalNotice.lean`](Papers/arxiv_2310_14600/LegalNotice.lean) | Service methods $(\alpha)$–$(\varepsilon)$ (`ServiceMethod`), Equations `(11)–(14)` (`\label{eq.(a)}` to `\label{eq.(d)}`), Case-1 disproof (`not_servicePropB_and_servicePropDLiteral`) and adjusted formulation (`ServicePropD`), Lemma 2, Theorem 3, blockchain-backed witness for ($\varepsilon$), and 3-agent S5 table models (`exists_kripke_models_service_table`). |
| Umbrella | [`Papers/arxiv_2310_14600.lean`](Papers/arxiv_2310_14600/) | Top-level public re-export of all paper modules. |

## Statement-by-Statement Fidelity Table

| Paper Label / Display | Paper Statement | Lean Declaration(s) | Module | Carriers & Hypotheses | Axiom Footprint | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2 (lines 229–261) | Discrete time $\mathbb{T} \cong \mathbb{N}$ and LTL operators $\Box$, $\bigcirc$ | `Papers.arxiv_2310_14600.always`, `Papers.arxiv_2310_14600.next`, `Papers.arxiv_2310_14600.Globally`, `Papers.arxiv_2310_14600.always_imp_self`, `Papers.arxiv_2310_14600.always_imp_next`, `Papers.arxiv_2310_14600.always_iff_ltl_satisfies`, `Papers.arxiv_2310_14600.next_iff_ltl_satisfies`, `Papers.arxiv_2310_14600.globally_iff_ltl_satisfies` | `Papers.arxiv_2310_14600.Ownership` | `P : ℕ → Prop`, `t : ℕ` | Standard Lean axioms | Standard LTL semantics over $\mathbb{N}$, bridged to `LTL.Formula`. |
| Definition 1 (`\label{def.owns}`, lines 236–250) | Ownership relation $Owns : Agent \times Asset \times \mathbb{T} \to \mathbb{B}$ (not necessarily surjective or total on non-existing assets) | `Papers.arxiv_2310_14600.ownedPairs`, `Papers.arxiv_2310_14600.agentAssets`, `Papers.arxiv_2310_14600.exists_validOwnership_nontrivial_partial` | `Papers.arxiv_2310_14600.Ownership` | `Owns : Agent → Asset → ℕ → Prop`, `t : ℕ` | Standard Lean axioms | Active agent-asset pairs, per-agent asset sets, and partiality witness. |
| Section 2 (lines 283–297) | Group ownership by nonempty sets of agents $\mathcal{P}^+(Agent)$, with $\emptyset$ for non-existing assets | `Papers.arxiv_2310_14600.GroupAgent`, `Papers.arxiv_2310_14600.groupExistingAssets`, `Papers.arxiv_2310_14600.groupOwns`, `Papers.arxiv_2310_14600.isValidOwnership_groupOwns`, `Papers.arxiv_2310_14600.not_mem_groupExistingAssets_iff_eq_empty`, `Papers.arxiv_2310_14600.existingAssetsIncreasing_groupOwns`, `Papers.arxiv_2310_14600.ownedPairsCardIncreasing_groupOwns`, `Papers.arxiv_2310_14600.ownerHistoryPrefixIncreasing_groupOwns` | `Papers.arxiv_2310_14600.Ownership` | `ownersAt : Asset → ℕ → Set Agent` | Standard Lean axioms | Proves Laws (1)–(3) automatically and extends Laws (4)–(6) under `GroupOwnersIncreasing`. |
| Law (1) (`\label{eq.atleastone}`, lines 311–317) | $\Box (\forall \alpha \in Asset_{\exists} \cdot \exists a \in Agent \cdot Owns(a, \alpha))$ | `Papers.arxiv_2310_14600.HasAtLeastOneOwner`, `Papers.arxiv_2310_14600.hasAtLeastOneOwner_iff_always` | `Papers.arxiv_2310_14600.Ownership` | `existingAssets : ℕ → Set Asset`, `Owns : Agent → Asset → ℕ → Prop` | Standard Lean axioms | Exact 1-to-1 binder match and LTL $\Box$-equivalence. |
| Law (2) (`\label{eq.atmostone}`, lines 320–330) | $\Box (\forall \alpha \in Asset_{\exists} \cdot \forall a, a' \in Agent \cdot (Owns(a, \alpha) \land Owns(a', \alpha)) \implies a = a')$ | `Papers.arxiv_2310_14600.HasAtMostOneOwner`, `Papers.arxiv_2310_14600.IsValidOwnership.existsUnique_owner`, `Papers.arxiv_2310_14600.IsValidOwnership.owner_unique` | `Papers.arxiv_2310_14600.Ownership` | `existingAssets : ℕ → Set Asset`, `Owns : Agent → Asset → ℕ → Prop` | Standard Lean axioms | Proves unique ownership $\exists! a$ on $Asset_{\exists}(t)$. |
| Law (3) (`\label{eq.none}`, lines 333–340) | $\Box (\forall \alpha \in Asset \setminus Asset_{\exists} \cdot \neg \exists a \in Agent \cdot Owns(a, \alpha))$ | `Papers.arxiv_2310_14600.NonExistingHasNoOwner`, `Papers.arxiv_2310_14600.IsValidOwnership`, `Papers.arxiv_2310_14600.IsValidOwnership.equivOwnedPairs`, `Papers.arxiv_2310_14600.IsValidOwnership.encard_ownedPairs_eq`, `Papers.arxiv_2310_14600.IsValidOwnership.ncard_ownedPairs_eq` | `Papers.arxiv_2310_14600.Ownership` | `existingAssets : ℕ → Set Asset`, `Owns : Agent → Asset → ℕ → Prop` | Standard Lean axioms | Establishes bijection $Asset_{\exists}(t) \simeq Owns(t)$ and cardinality equality. |
| Law (4) (`\label{eq.inc}`, lines 343–348) | $\Box (Asset_{\exists} \subseteq \bigcirc Asset_{\exists})$ | `Papers.arxiv_2310_14600.ExistingAssetsIncreasing`, `Papers.arxiv_2310_14600.existingAssetsIncreasing_iff_monotone` | `Papers.arxiv_2310_14600.Ownership` | `existingAssets : ℕ → Set Asset` | Standard Lean axioms | Equivalent to `Monotone existingAssets`. |
| Law (5) (`\label{eq.incc}`, lines 351–357) | $\Box (\# Owns \le \bigcirc \# Owns)$, derived from Laws (1)–(4), while an individual's asset count need not increase | `Papers.arxiv_2310_14600.OwnedPairsCardIncreasing`, `Papers.arxiv_2310_14600.IsValidOwnership.ownedPairsCardIncreasing_of_existingAssetsIncreasing`, `Papers.arxiv_2310_14600.IsValidOwnership.ncard_ownedPairs_le_next`, `Papers.arxiv_2310_14600.exists_validOwnership_agentAssets_card_strict_decrease` | `Papers.arxiv_2310_14600.Ownership` | `IsValidOwnership existingAssets Owns`, `ExistingAssetsIncreasing existingAssets` | Standard Lean axioms | Proves both `Set.encard` and `Set.ncard` monotonicity plus individual-agent strict decrease witness. |
| Law (6) (`\label{eq.inccc}`, lines 360–367) | $\Box ([a : Agent \mid Owns(a, \alpha)] \text{ prefixes } \bigcirc [a : Agent \mid Owns(a, \alpha)])$ | `Papers.arxiv_2310_14600.OwnerHistoryPrefixIncreasing`, `Papers.arxiv_2310_14600.IsOwnerHistoryFor`, `Papers.arxiv_2310_14600.canonicalOwnerHistory`, `Papers.arxiv_2310_14600.isOwnerHistoryFor_canonicalOwnerHistory`, `Papers.arxiv_2310_14600.ownerHistoryPrefixIncreasing_canonicalOwnerHistory`, `Papers.arxiv_2310_14600.sum_royalties_le_of_isPrefix` | `Papers.arxiv_2310_14600.Ownership` | `ownerHistory : Asset → ℕ → List Agent` | Standard Lean axioms | Uses `List.IsPrefix` (`<+:`), derives canonical history from `IsValidOwnership`, and proves commission monotonicity. |
| Section 3 (lines 416–430) | Epistemic operators $K_x \phi$, $K_x v := \exists w \cdot K_x(v = w)$, truth axiom $\vdash K_x \phi \implies \vdash \phi$, and website-email separation of certification from public certifiability | `Papers.arxiv_2310_14600.knows`, `Papers.arxiv_2310_14600.knowsVal`, `Papers.arxiv_2310_14600.knows_eq_kripkeTruthSet_box`, `Papers.arxiv_2310_14600.mem_knows_iff_kripkeSatisfies`, `Papers.arxiv_2310_14600.mem_of_mem_knows`, `Papers.arxiv_2310_14600.knows_subset_self`, `Papers.arxiv_2310_14600.certified`, `Papers.arxiv_2310_14600.exists_certified_not_publiclyCertified` | `Papers.arxiv_2310_14600.Epistemic` | `R : Agent → SetRel W W`, `[(R x).IsRefl]` | Standard Lean axioms | Multi-agent relational Kripke semantics on `SetRel W W`, bridged to `MultiModal.Formula`. |
| Definition 2 (`\label{def.pc}`, lines 433–445) | Public certifiability $PC(A, \phi) := \forall x, y \in A \cdot K_x K_y \phi$, implying $\forall y \in A \cdot K_y \phi$ and $\phi$ | `Papers.arxiv_2310_14600.publiclyCertified`, `Papers.arxiv_2310_14600.publiclyCertifiedVal`, `Papers.arxiv_2310_14600.mem_publiclyCertified_iff_kripkeSatisfies`, `Papers.arxiv_2310_14600.mem_knows_of_mem_publiclyCertified`, `Papers.arxiv_2310_14600.mem_of_mem_publiclyCertified`, `Papers.arxiv_2310_14600.exists_publiclyCertified_empty_not_mem`, `Papers.arxiv_2310_14600.mem_knowsVal_of_mem_publiclyCertifiedVal` | `Papers.arxiv_2310_14600.Epistemic` | `R : Agent → SetRel W W`, `A : Set Agent`, `[∀ x, (R x).IsRefl]` | Standard Lean axioms | Includes proposition/variable-value forms and nonemptiness sharpness witness. |
| Section 3 (lines 446–459, 480–482) | Injective token function $\tau$ to $\mathbb{B}^*$ and equivalence $K_x \tau(Owns(a, \alpha, t)) \iff K_x Owns(a, \alpha, t)$ | `Papers.arxiv_2310_14600.Bitstring`, `Papers.arxiv_2310_14600.knowsVal_comp_of_injective`, `Papers.arxiv_2310_14600.mem_knowsVal_token_iff`, `Papers.arxiv_2310_14600.publiclyCertifiedVal_comp_of_injective`, `Papers.arxiv_2310_14600.mem_knowsVal_token_owns_iff` | `Papers.arxiv_2310_14600.Epistemic`, `Papers.arxiv_2310_14600.BlockchainDefs` | `Function.Injective τ` | Standard Lean axioms | Proved for any injective token map $\tau$. |
| Definition 3 (`\label{def.nft}`, lines 461–474, 483–485) | Specification $\mathcal{N}$: $PC(Agent, \tau(Owns(a, \alpha, t)))$ where $Owns$ satisfies (\ref{eq.atleastone})–(\ref{eq.none}), implying each agent knows $Owns(a, \alpha, t)$ | `Papers.arxiv_2310_14600.SatisfiesNFTSpec`, `Papers.arxiv_2310_14600.mem_knowsVal_owns_of_satisfiesNFTSpec`, `Papers.arxiv_2310_14600.mem_publiclyCertified_owns_of_satisfiesNFTSpec` | `Papers.arxiv_2310_14600.BlockchainDefs` | `R : Agent → SetRel W W`, `existingAssets`, `owns`, `τ` | Standard Lean axioms | Combines `IsValidOwnership` and `publiclyCertifiedVal`. |
| Section 4 Equation `(7)` (`\label{eq.pcbc}`, lines 529–538) | Network consistency $PC(Net, bc)$, closure of $PC$ under agent subsets, and union non-closure | `Papers.arxiv_2310_14600.publiclyCertified_anti`, `Papers.arxiv_2310_14600.mem_publiclyCertified_of_subset`, `Papers.arxiv_2310_14600.publiclyCertifiedVal_anti`, `Papers.arxiv_2310_14600.exists_publiclyCertified_not_union` | `Papers.arxiv_2310_14600.Epistemic` | `B ⊆ A` | Standard Lean axioms | Subset monotonicity plus S5 union counterexample. |
| Lemma 1 (`\label{lem.trust}`, lines 542–570) | Extending $PC(A, \phi)$ to $PC(A \cup \{x\}, \phi)$ via honest communications $v_x \to x : PC(A, \phi)$ and $v_x \to A : K_x \phi$ for some $v_x \in A$ | `Papers.arxiv_2310_14600.HonestComm`, `Papers.arxiv_2310_14600.HonestBroadcast`, `Papers.arxiv_2310_14600.publiclyCertified_union_singleton_of_honestComm`, `Papers.arxiv_2310_14600.publiclyCertified_union_singleton_of_comm`, `Papers.arxiv_2310_14600.publiclyCertified_insert_of_comm`, `Papers.arxiv_2310_14600.publiclyCertifiedVal_union_singleton_of_comm`, `Papers.arxiv_2310_14600.publiclyCertified_union_finset_of_comm`, `Papers.arxiv_2310_14600.publiclyCertified_univ_of_net_comm`, `Papers.arxiv_2310_14600.publiclyCertifiedVal_univ_of_net_comm` | `Papers.arxiv_2310_14600.Epistemic` | `[∀ a, (R a).IsRefl]`, `[(R x).IsTrans]`, `vx ∈ A` | Standard Lean axioms | Includes `HonestComm`/`HonestBroadcast` formulation, finite-set induction, and population extension forms. |
| Subsection 4.1 (`\label{sec.mint}`, lines 600–629) | Guarded operation $Mint(orig, \alpha, t + 1)$ appending $\tau(Owns(orig, \alpha, t + 1))$ if $\alpha$ is not owned | `Papers.arxiv_2310_14600.mintPrecond`, `Papers.arxiv_2310_14600.mintOp`, `Papers.arxiv_2310_14600.mintAttempt`, `Papers.arxiv_2310_14600.mintPrecond_iff_not_exists_bcOwns`, `Papers.arxiv_2310_14600.mintPrecond_traceBlockchain_iff`, `Papers.arxiv_2310_14600.mintAttempt_snd_eq_true_iff`, `Papers.arxiv_2310_14600.mintOp_of_not_precond`, `Papers.arxiv_2310_14600.bcOwns_mintOp_iff`, `Papers.arxiv_2310_14600.bcExistingAssets_mintOp_of_precond` | `Papers.arxiv_2310_14600.BlockchainDefs`, `Papers.arxiv_2310_14600.Blockchain` | `bc : Blockchain Agent Asset`, `orig : Agent`, `α : Asset`, `t : ℕ` | Standard Lean axioms | Preserves `bc` and returns error flag `false` when precondition fails. |
| Subsection 4.2 (`\label{sec.tx}`, Equation `(8)` `\label{eq.balance}`, lines 631–651) | Standard transaction $Tx(b, s, c, t)$ guarded by balance inequality (8), plus deposits, block rewards, and withdrawals | `Papers.arxiv_2310_14600.StdTx`, `Papers.arxiv_2310_14600.bcSales`, `Papers.arxiv_2310_14600.bcPurchases`, `Papers.arxiv_2310_14600.bcBalance`, `Papers.arxiv_2310_14600.depositOp`, `Papers.arxiv_2310_14600.rewardOp`, `Papers.arxiv_2310_14600.withdrawalOp`, `Papers.arxiv_2310_14600.txPrecond`, `Papers.arxiv_2310_14600.txOp`, `Papers.arxiv_2310_14600.bcOwnerHistory_txOp`, `Papers.arxiv_2310_14600.bcBalance_txOp_of_precond`, `Papers.arxiv_2310_14600.bcBalance_nonneg_of_trace` | `Papers.arxiv_2310_14600.BlockchainDefs`, `Papers.arxiv_2310_14600.Blockchain` | `buyer seller : Agent`, `cost : ℝ`, `t : ℕ` | Standard Lean axioms | Preserves ownership histories and maintains nonnegative balances along valid traces. |
| Subsection 4.3 (`\label{sec.otx}`, lines 653–688) | Change-of-ownership transaction $TxO(old, new, \alpha, c, t)$ and block-header token filtering | `Papers.arxiv_2310_14600.txOPrecond`, `Papers.arxiv_2310_14600.txOOp`, `Papers.arxiv_2310_14600.bcOwns_txOOp_iff`, `Papers.arxiv_2310_14600.bcExistingAssets_txOOp`, `Papers.arxiv_2310_14600.bcBalance_txOOp_of_precond`, `Papers.arxiv_2310_14600.bcOwnerHistory_filter_isSome_token` | `Papers.arxiv_2310_14600.BlockchainDefs`, `Papers.arxiv_2310_14600.Blockchain` | `oldOwner newOwner : Agent`, `α : Asset`, `cost : ℝ`, `t : ℕ` | Standard Lean axioms | Appends token concatenated with $Tx(new, old, c, t + 1)$. |
| Subsection 4.4 (`\label{sec.corr}`, Equations `(9)` `\label{eq.Ae}` & `(10)` `\label{eq.search}`, Theorem 1 `\label{thm.corr}`, lines 690–768) | Representation of $Asset_{\exists}$ (9), chronological search $as(\alpha)$ (10), and Correctness Theorem 1 ($bc \models \mathcal{N}$) | `Papers.arxiv_2310_14600.bcOwnerHistory`, `Papers.arxiv_2310_14600.MintedAtTime`, `Papers.arxiv_2310_14600.bcExistingAssets_traceBlockchain_eq_minted`, `Papers.arxiv_2310_14600.isValidOwnership_traceBlockchain`, `Papers.arxiv_2310_14600.validBlockchainTokens_traceBlockchain`, `Papers.arxiv_2310_14600.publiclyCertifiedVal_net_token_of_bc`, `Papers.arxiv_2310_14600.blockchain_correctness_thm`, `Papers.arxiv_2310_14600.group_blockchain_correctness_thm`, `Papers.arxiv_2310_14600.exists_base_blockchain_trace_satisfiesNFTSpec` | `Papers.arxiv_2310_14600.BlockchainDefs`, `Papers.arxiv_2310_14600.Blockchain`, `Papers.arxiv_2310_14600.BlockchainWitnesses` | `[∀ x, (R x).IsRefl]`, `[∀ x, (R x).IsTrans]`, `hτ`, `hPCbc`, `hWallet` | Standard Lean axioms | Proves all 6 ownership laws, Equation `(9)`, $PC(Net, \tau(Owns))$, $PC(Agent, \tau(Owns))$, group version, and multi-world non-vacuity witness. |
| Subsection 4.5 (`\label{sec.royal}`, Theorem 2, lines 770–807) | Royalties transaction $TxOr$, originator lookup from $as(\alpha)$, transaction-order invariance, and Royalties Corollary Theorem 2 | `Papers.arxiv_2310_14600.bcOriginator?`, `Papers.arxiv_2310_14600.exists_originator_of_txOPrecond`, `Papers.arxiv_2310_14600.txOrOp`, `Papers.arxiv_2310_14600.bcOwns_txOrOp_iff`, `Papers.arxiv_2310_14600.bcOwnerHistory_appendBlock_txOr_comm`, `Papers.arxiv_2310_14600.bcBalance_appendBlock_txOr_comm`, `Papers.arxiv_2310_14600.bcBalance_appendBlock_txOr_buyer`, `Papers.arxiv_2310_14600.bcBalance_appendBlock_txOr_orig_of_ne`, `Papers.arxiv_2310_14600.blockchain_royalties_correctness_thm`, `Papers.arxiv_2310_14600.group_blockchain_royalties_correctness_thm`, `Papers.arxiv_2310_14600.exists_royalty_blockchain_trace_satisfiesNFTSpec` | `Papers.arxiv_2310_14600.BlockchainDefs`, `Papers.arxiv_2310_14600.Blockchain`, `Papers.arxiv_2310_14600.BlockchainWitnesses` | `[∀ x, (R x).IsRefl]`, `[∀ x, (R x).IsTrans]`, `hτ`, `hPCbc`, `hWallet` | Standard Lean axioms | Proves invariance under swapping seller and royalty transactions, group version, and multi-world non-vacuity witness. |
| Section 5 (`\label{sec.law}`, Equations `(11)–(13)` `\label{eq.(a)}`–`\label{eq.(c)}`, Lemma 2 `\label{lem.serve}`, Theorem 3 `\label{thm.sln}`, lines 809–1069) | Epistemic properties (11)–(13) of serving legal notice across standard methods $(\alpha)$–$(\delta)$ and NFT service $(\varepsilon)$ | `Papers.arxiv_2310_14600.ServiceMethod`, `Papers.arxiv_2310_14600.ServicePropA`, `Papers.arxiv_2310_14600.ServicePropB`, `Papers.arxiv_2310_14600.ServicePropC`, `Papers.arxiv_2310_14600.AchievesAllServiceProps`, `Papers.arxiv_2310_14600.servicePropA_of_publiclyCertified_authority`, `Papers.arxiv_2310_14600.servicePropA_of_publiclyCertified_court_and_nft`, `Papers.arxiv_2310_14600.servicePropB_of_publiclyCertified_service`, `Papers.arxiv_2310_14600.servicePropC_of_publiclyCertified_service`, `Papers.arxiv_2310_14600.not_servicePropC_of_not_servicePropB`, `Papers.arxiv_2310_14600.nft_service_achieves_properties`, `Papers.arxiv_2310_14600.nft_service_of_blockchain_trace`, `Papers.arxiv_2310_14600.ServiceMethod.MatchesTable`, `Papers.arxiv_2310_14600.exists_nft_service_blockchain_witness`, `Papers.arxiv_2310_14600.exists_kripke_models_service_table` | `Papers.arxiv_2310_14600.LegalNotice` | `[∀ x, (R x).IsRefl]`, `Pop : Set Agent`, `cc rr : Agent` | Standard Lean axioms | Proves general epistemic rules, Theorem 3 integrated directly over `blockchain_correctness_thm`, blockchain-backed witness for ($\varepsilon$), and concrete 3-agent S5 models for all 5 table rows. |
| Section 5 Equation `(14)` (`\label{eq.(d)}`, line 902) | Privacy property $K_{cc}((K_x\,\phi_3) \implies x = rr)$ ("for others" per line 896) | `Papers.arxiv_2310_14600.ServicePropDLiteral`, `Papers.arxiv_2310_14600.not_servicePropB_and_servicePropDLiteral`, `Papers.arxiv_2310_14600.exists_s5_servicePropB_not_servicePropDLiteral`, `Papers.arxiv_2310_14600.ServicePropD`, `Papers.arxiv_2310_14600.servicePropD_of_third_party_uncertainty`, `Papers.arxiv_2310_14600.not_servicePropD_of_third_party_knows` | `Papers.arxiv_2310_14600.LegalNotice` | `Pop : Set Agent`, `cc rr : Agent`, `[(R cc).IsRefl]` | Standard Lean axioms | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`): literal unguarded `ServicePropDLiteral` conflicts with `ServicePropB` when `cc ∈ Pop`, `cc ≠ rr`; `ServicePropD` adds `x ≠ cc` per line 896. |
