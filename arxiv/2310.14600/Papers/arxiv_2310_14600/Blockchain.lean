module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha N. Kamkuemah, J. W. Sanders, "NFT
   formalised", arXiv:2310.14600 (v1), https://arxiv.org/abs/2310.14600v1. Original paper
   copyright (c) 2023 Martha N. Kamkuemah, J. W. Sanders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14600.BlockchainDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blockchain Correctness Theorems for Specification $\mathcal{N}$ and Royalties

This module proves the correctness properties of the blockchain implementation in Section 4
(`\label{sec.impl}`, Subsections 4.1–4.5, Equation (9) `\label{eq.Ae}`, Equation (10)
`\label{eq.search}`, Theorem 1 `\label{thm.corr}`, and Theorem 2 `\label{sec.royal}`) of
Martha N. Kamkuemah and J. W. Sanders, *"NFT formalised"* (`arXiv:2310.14600v1`), building on
`Papers.arxiv_2310_14600.BlockchainDefs`:

- Header-only token filtering equivalence (`bcOwnerHistory_filter_isSome_token`) and exact recovery
  of owner histories from encoded token bitstrings via injectivity of $\tau$
  (`bcOwnerHistory_eq_of_tokens_map_eq`).
- Guarded operation characterizations for `mintOp`, `mintAttempt`, `depositOp`, `rewardOp`,
  `withdrawalOp`, `txOp`, `txOOp`, and `txOrOp`, including exact trace-precondition equivalence for
  `Mint` (`mintPrecond_traceBlockchain_iff`, lines 618–621), transaction-order commutation for
  `TxOr` (`bcOwnerHistory_appendBlock_txOr_comm`, `bcBalance_appendBlock_txOr_comm`, line 796),
  explicit buyer/seller/originator balance laws, and trace balance nonnegativity
  (`bcBalance_nonneg_of_trace`).
- Verification of all six temporal ownership laws (`\label{eq.atleastone}` to `\label{eq.inccc}`)
  and token validity (`validBlockchainTokens_traceBlockchain`), together with Equation (9)
  (`\label{eq.Ae}`, `bcExistingAssets_traceBlockchain_eq_minted`).
- Theorem 1 (`\label{thm.corr}`, `blockchain_correctness_thm`) on `BaseAction`, Theorem 2
  (`\label{sec.royal}`, `blockchain_royalties_correctness_thm`) on `RoyaltyAction`, and their
  `GroupAgent` instantiations (`group_blockchain_correctness_thm`,
  `group_blockchain_royalties_correctness_thm`).

## Main declarations

- `Papers.arxiv_2310_14600.bcOwnerHistory_filter_isSome_token`,
  `Papers.arxiv_2310_14600.bcOwnerHistory_eq_of_tokens_map_eq`: header token filtering and
  bitstring recovery via $\tau$-injectivity.
- `Papers.arxiv_2310_14600.mintPrecond_traceBlockchain_iff`,
  `Papers.arxiv_2310_14600.bcOwns_mintOp_iff`, `Papers.arxiv_2310_14600.bcOwns_txOOp_iff`,
  `Papers.arxiv_2310_14600.bcOwns_txOrOp_iff`,
  `Papers.arxiv_2310_14600.bcBalance_appendBlock_txOr_comm`,
  `Papers.arxiv_2310_14600.bcBalance_nonneg_of_trace`: operation invariants and financial safety.
- `Papers.arxiv_2310_14600.MintedAtTime`,
  `Papers.arxiv_2310_14600.bcExistingAssets_traceBlockchain_eq_minted`: Equation (9).
- `Papers.arxiv_2310_14600.blockchain_correctness_thm`,
  `Papers.arxiv_2310_14600.blockchain_royalties_correctness_thm`,
  `Papers.arxiv_2310_14600.group_blockchain_correctness_thm`,
  `Papers.arxiv_2310_14600.group_blockchain_royalties_correctness_thm`: Theorems 1–2 and group
  extensions.

## Source correspondence

- `NFT3.tex` (`\label{sec.owns}`, lines 283–297):
  `group_blockchain_correctness_thm`, `group_blockchain_royalties_correctness_thm`.
- `NFT3.tex` (Subsection 4.1 `\label{sec.mint}`, lines 600–629):
  `mintPrecond_iff_not_exists_bcOwns`, `mintPrecond_traceBlockchain_iff`,
  `mintAttempt_snd_eq_true_iff`, `mintOp_of_not_precond`, `bcOwns_mintOp_iff`,
  `bcExistingAssets_mintOp_of_precond`.
- `NFT3.tex` (Subsection 4.2 `\label{sec.tx}`, Equation (8)
  `\label{eq.balance}`, lines 631–651):
  `bcBalance_depositOp`, `bcBalance_rewardOp`, `bcBalance_withdrawalOp_of_precond`,
  `bcBalance_txOp_of_precond`, `bcBalance_nonneg_of_trace`.
- `NFT3.tex` (Subsection 4.3 `\label{sec.otx}`, lines 653–688):
  `bcOwnerHistory_filter_isSome_token`, `bcOwns_txOOp_iff`, `bcBalance_txOOp_of_precond`.
- `NFT3.tex` (Subsection 4.4 `\label{sec.corr}`, Equations (9)–(10)
  `\label{eq.Ae}` and `\label{eq.search}`, Theorem 1 `\label{thm.corr}`, lines 690–768):
  `MintedAtTime`, `bcExistingAssets_traceBlockchain_eq_minted`,
  `isValidOwnership_traceBlockchain`, `publiclyCertifiedVal_net_token_of_bc`,
  `blockchain_correctness_thm`.
- `NFT3.tex` (Subsection 4.5 `\label{sec.royal}`, Theorem 2,
  lines 770–807):
  `exists_originator_of_txOPrecond`, `bcOwns_txOrOp_iff`, `bcOwnerHistory_appendBlock_txOr_comm`,
  `bcBalance_appendBlock_txOr_comm`, `bcBalance_appendBlock_txOr_buyer`,
  `bcBalance_appendBlock_txOr_orig_of_ne`, `blockchain_royalties_correctness_thm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14600

universe u v w

variable {Agent : Type u} {Asset : Type v} {W : Type w}

/-! ### Singleton Block Helper Lemmas -/

private theorem bcBalance_singleton [DecidableEq Agent] (b : Block Agent Asset) (u : Agent) :
    bcBalance ([b] : Blockchain Agent Asset) u = (b.creditList u).sum - (b.debitList u).sum := by
  simp [bcBalance_def, bcSales_def, bcPurchases_def]

private theorem bcOwnerHistory_singleton_eq_nil [DecidableEq Asset] {b : Block Agent Asset}
    (hb : b.token? = none) (α : Asset) :
    bcOwnerHistory ([b] : Blockchain Agent Asset) α = [] := by
  simp [bcOwnerHistory_def, hb]

private theorem bcOwnerHistory_singleton_tok [DecidableEq Asset] {b : Block Agent Asset}
    {tok : OwnershipToken Agent Asset} (hb : b.token? = some tok) (α : Asset) :
    bcOwnerHistory ([b] : Blockchain Agent Asset) α =
      if tok.asset = α then [tok.owner] else [] := by
  simp only [bcOwnerHistory_def, List.filterMap_cons, hb, List.filterMap_nil]
  split_ifs <;> rfl

/-! ### Header Token Search and Bitstring Recovery -/

/-- Subsection 4.3 (lines 681–683): for ownership search $as(\alpha)$, only blocks involving tokens
(`b.token?.isSome`) need be checked; filtering out non-token blocks leaves `bcOwnerHistory`
identical. -/
theorem bcOwnerHistory_filter_isSome_token [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (α : Asset) :
    bcOwnerHistory (bc.filter (fun b ↦ b.token?.isSome)) α = bcOwnerHistory bc α := by
  have hFilter : (bc.filter (fun b ↦ b.token?.isSome)).filterMap Block.token? =
      bc.filterMap Block.token? := by
    induction bc with
    | nil => rfl
    | cons b tl ih =>
      cases b <;> simp [ih]
  rw [bcOwnerHistory_def, bcOwnerHistory_def, hFilter]

private theorem tokenList_eq_of_encoded_eq {τ : Agent × Asset × ℕ × Bool → Bitstring}
    (hτ : Function.Injective τ) :
    ∀ {l₁ l₂ : List (OwnershipToken Agent Asset)},
      (∀ tok ∈ l₁, tok.encoded = τ (tok.owner, tok.asset, tok.time, true)) →
      (∀ tok ∈ l₂, tok.encoded = τ (tok.owner, tok.asset, tok.time, true)) →
      l₁.map OwnershipToken.encoded = l₂.map OwnershipToken.encoded →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | tok₁ :: tl₁, tok₂ :: tl₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hEnc₁ : tok₁.encoded = τ (tok₁.owner, tok₁.asset, tok₁.time, true) := h₁ tok₁ (by simp)
    have hEnc₂ : tok₂.encoded = τ (tok₂.owner, tok₂.asset, tok₂.time, true) := h₂ tok₂ (by simp)
    have hTuple : (tok₁.owner, tok₁.asset, tok₁.time, true) =
        (tok₂.owner, tok₂.asset, tok₂.time, true) := hτ (hEnc₁.symm.trans (h.1.trans hEnc₂))
    have hTokEq : tok₁ = tok₂ :=
      OwnershipToken.ext (congrArg Prod.fst hTuple) (congrArg (fun p ↦ p.2.1) hTuple)
        (congrArg (fun p ↦ p.2.2.1) hTuple) h.1
    have hTlEq : tl₁ = tl₂ :=
      tokenList_eq_of_encoded_eq hτ
        (fun tok ht ↦ h₁ tok (List.mem_cons_of_mem _ ht))
        (fun tok ht ↦ h₂ tok (List.mem_cons_of_mem _ ht)) h.2
    rw [hTokEq, hTlEq]

private theorem filterMap_token_map_encoded (bc : Blockchain Agent Asset) :
    (bc.filterMap Block.token?).map OwnershipToken.encoded =
      bc.filterMap (fun b ↦ b.token?.map OwnershipToken.encoded) := by
  induction bc with
  | nil => rfl
  | cons b tl ih =>
    cases b <;> simp [ih]

/-- When an injective token map $\tau$ encodes every ownership token on `bc₁` and `bc₂`
(`ValidBlockchainTokens`), matching sequences of encoded header bitstrings recover identical
chronological owner histories $as(\alpha)$ for every asset $\alpha$. -/
theorem bcOwnerHistory_eq_of_tokens_map_eq [DecidableEq Asset]
    {τ : Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    {bc₁ bc₂ : Blockchain Agent Asset}
    (hV₁ : ValidBlockchainTokens τ bc₁) (hV₂ : ValidBlockchainTokens τ bc₂)
    (hEnc : bc₁.filterMap (fun b ↦ b.token?.map OwnershipToken.encoded) =
      bc₂.filterMap (fun b ↦ b.token?.map OwnershipToken.encoded))
    (α : Asset) :
    bcOwnerHistory bc₁ α = bcOwnerHistory bc₂ α := by
  rw [validBlockchainTokens_iff] at hV₁ hV₂
  have hMapEq : (bc₁.filterMap Block.token?).map OwnershipToken.encoded =
      (bc₂.filterMap Block.token?).map OwnershipToken.encoded := by
    rw [filterMap_token_map_encoded, filterMap_token_map_encoded, hEnc]
  have hL₁ : ∀ tok ∈ bc₁.filterMap Block.token?,
      tok.encoded = τ (tok.owner, tok.asset, tok.time, true) := by
    intro tok htok
    rcases List.mem_filterMap.mp htok with ⟨b, hb, hbtok⟩
    exact hV₁ b hb tok hbtok
  have hL₂ : ∀ tok ∈ bc₂.filterMap Block.token?,
      tok.encoded = τ (tok.owner, tok.asset, tok.time, true) := by
    intro tok htok
    rcases List.mem_filterMap.mp htok with ⟨b, hb, hbtok⟩
    exact hV₂ b hb tok hbtok
  have hToks : bc₁.filterMap Block.token? = bc₂.filterMap Block.token? :=
    tokenList_eq_of_encoded_eq hτ hL₁ hL₂ hMapEq
  rw [bcOwnerHistory_def, bcOwnerHistory_def, hToks]

/-- Appending any block $b$ preserves all existing assets:
`bcExistingAssets bc ⊆ bcExistingAssets (appendBlock b bc)` (Law (4) `\label{eq.inc}`). -/
theorem bcExistingAssets_subset_appendBlock [DecidableEq Asset] (b : Block Agent Asset)
    (bc : Blockchain Agent Asset) :
    bcExistingAssets bc ⊆ bcExistingAssets (appendBlock b bc) := by
  intro α hα
  rw [mem_bcExistingAssets_iff] at hα ⊢
  rw [appendBlock_def, bcOwnerHistory_append]
  exact List.append_ne_nil_of_left_ne_nil hα _

/-- Every existing asset $\alpha \in bcExistingAssets\, bc$ has a well-defined originator
`bcOriginator? bc α = some orig` (Subsection 4.5, lines 782–785). -/
theorem exists_bcOriginator_of_mem_bcExistingAssets [DecidableEq Asset]
    {bc : Blockchain Agent Asset} {α : Asset} (hα : α ∈ bcExistingAssets bc) :
    ∃ orig : Agent, bcOriginator? bc α = some orig := by
  rw [mem_bcExistingAssets_iff] at hα
  cases h : bcOwnerHistory bc α with
  | nil => exact False.elim (hα h)
  | cons orig tl => exact ⟨orig, by simp [bcOriginator?_def, h]⟩

/-- Once an asset $\alpha$ exists on $bc$, appending any block $b$ leaves its originator
`bcOriginator?` invariant. -/
theorem bcOriginator?_appendBlock_of_mem_bcExistingAssets [DecidableEq Asset]
    (b : Block Agent Asset) {bc : Blockchain Agent Asset} {α : Asset}
    (hα : α ∈ bcExistingAssets bc) :
    bcOriginator? (appendBlock b bc) α = bcOriginator? bc α := by
  rw [mem_bcExistingAssets_iff] at hα
  rw [bcOriginator?_def, bcOriginator?_def, appendBlock_def, bcOwnerHistory_append]
  cases h : bcOwnerHistory bc α with
  | nil => exact False.elim (hα h)
  | cons orig tl => rfl

/-! ### Minting, Standard Financial Operations, and Ownership Transfers -/

/-- `mintPrecond bc α` holds iff $\alpha$ has no current owner on $bc$:
$\neg \exists a : Agent,\, bcOwns\, bc\, a\, \alpha$. -/
theorem mintPrecond_iff_not_exists_bcOwns [DecidableEq Asset]
    {bc : Blockchain Agent Asset} {α : Asset} :
    mintPrecond bc α ↔ ¬ ∃ a : Agent, bcOwns bc a α := by
  rw [mintPrecond_def]
  cases h : bcOwnerHistory bc α with
  | nil => simp [h]
  | cons hd tl =>
    simp only [reduceCtorEq, false_iff, not_not]
    exact ⟨(hd :: tl).getLast (List.cons_ne_nil hd tl),
      by rw [bcOwns_iff, h, List.getLast?_eq_some_getLast (List.cons_ne_nil hd tl)]⟩

/-- Status flag of `mintAttempt` is `true` iff `mintPrecond bc α` holds (line 615: an error flag
`false` is returned otherwise). -/
@[simp]
theorem mintAttempt_snd_eq_true_iff [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) :
    (mintAttempt τ bc orig α t).2 = true ↔ mintPrecond bc α := by
  rw [mintAttempt_def, mintPrecond_def]
  split_ifs with h <;> simp [h]

/-- When `mintPrecond bc α` holds, `mintOp` appends a `.mint` block with token
`mkOwnershipToken τ orig α (t + 1)`. -/
theorem mintOp_of_precond [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    {bc : Blockchain Agent Asset} (orig : Agent) {α : Asset} (t : ℕ) (h : mintPrecond bc α) :
    mintOp τ bc orig α t = appendBlock (Block.mint (mkOwnershipToken τ orig α (t + 1))) bc := by
  rw [mintPrecond_def] at h
  simp [mintOp_def, h]

/-- When `mintPrecond bc α` fails, `mintOp` leaves `bc` unchanged (line 628). -/
theorem mintOp_of_not_precond [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    {bc : Blockchain Agent Asset} (orig : Agent) {α : Asset} (t : ℕ) (h : ¬ mintPrecond bc α) :
    mintOp τ bc orig α t = bc := by
  rw [mintPrecond_def] at h
  simp [mintOp_def, h]

/-- When `mintPrecond bc α` holds, `mintOp` sets $as(\alpha) = [orig]$ and leaves $as(\alpha')$
unchanged for $\alpha' \ne \alpha$. -/
theorem bcOwnerHistory_mintOp_of_precond [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    (orig : Agent) {α : Asset} (t : ℕ) (h : mintPrecond bc α) (α' : Asset) :
    bcOwnerHistory (mintOp τ bc orig α t) α' =
      if α' = α then [orig] else bcOwnerHistory bc α' := by
  rw [mintOp_of_precond τ orig t h, appendBlock_def, bcOwnerHistory_append,
    bcOwnerHistory_singleton_tok (Block.token?_mint _) α']
  rw [mintPrecond_def] at h
  by_cases hα' : α' = α
  · subst hα'
    simp [h]
  · have hne : α ≠ α' := Ne.symm hα'
    simp [hα', hne]

/-- When `mintPrecond bc α` holds, `bcOwns` after `mintOp` assigns ownership of $\alpha$ uniquely
to `orig` and preserves ownership of all other assets $\alpha' \ne \alpha$. -/
theorem bcOwns_mintOp_iff [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    {bc : Blockchain Agent Asset} (orig : Agent) {α : Asset} (t : ℕ)
    (h : mintPrecond bc α) (a : Agent) (α' : Asset) :
    bcOwns (mintOp τ bc orig α t) a α' ↔
      if α' = α then a = orig else bcOwns bc a α' := by
  rw [bcOwns_iff, bcOwnerHistory_mintOp_of_precond τ orig t h α']
  by_cases hα' : α' = α
  · simp [hα', eq_comm]
  · simp [hα']

/-- When `mintPrecond bc α` holds, `mintOp` inserts $\alpha$ into `bcExistingAssets bc`. -/
theorem bcExistingAssets_mintOp_of_precond [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    (orig : Agent) {α : Asset} (t : ℕ) (h : mintPrecond bc α) :
    bcExistingAssets (mintOp τ bc orig α t) = insert α (bcExistingAssets bc) := by
  ext α'
  rw [mem_bcExistingAssets_iff, bcOwnerHistory_mintOp_of_precond τ orig t h α']
  by_cases hα' : α' = α <;> simp [hα']

/-- `mintOp` does not alter any agent's financial balance. -/
@[simp]
theorem bcBalance_mintOp [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) (u : Agent) :
    bcBalance (mintOp τ bc orig α t) u = bcBalance bc u := by
  rw [mintOp_def]
  split_ifs
  · rw [appendBlock_def, bcBalance_append, bcBalance_singleton]
    simp
  · rfl

/-- `depositOp` preserves asset owner histories `bcOwnerHistory`. -/
@[simp]
theorem bcOwnerHistory_depositOp [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (user : Agent) (amount : ℝ) (t : ℕ) (α : Asset) :
    bcOwnerHistory (depositOp bc user amount t) α = bcOwnerHistory bc α := by
  classical
  by_cases h : 0 ≤ amount
  · rw [depositOp_of_nonneg bc user t h, appendBlock_def, bcOwnerHistory_append,
      bcOwnerHistory_singleton_eq_nil (Block.token?_deposit user amount (t + 1)) α, List.append_nil]
  · rw [depositOp_of_not_nonneg bc user t h]

/-- `depositOp` preserves `bcExistingAssets`. -/
@[simp]
theorem bcExistingAssets_depositOp [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (user : Agent) (amount : ℝ) (t : ℕ) :
    bcExistingAssets (depositOp bc user amount t) = bcExistingAssets bc := by
  ext α
  simp [mem_bcExistingAssets_iff]

/-- Balance effect of `depositOp`: when `0 ≤ amount`, increases `user`'s balance by `amount` and
leaves all other agents' balances unchanged (lines 649–650). -/
theorem bcBalance_depositOp [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (user : Agent) (amount : ℝ) (t : ℕ) (u : Agent) :
    bcBalance (depositOp bc user amount t) u =
      if 0 ≤ amount ∧ user = u then bcBalance bc u + amount else bcBalance bc u := by
  classical
  by_cases hNonneg : 0 ≤ amount
  · rw [depositOp_of_nonneg bc user t hNonneg, appendBlock_def, bcBalance_append,
      bcBalance_singleton]
    by_cases hu : user = u <;> simp [hNonneg, hu]
  · rw [depositOp_of_not_nonneg bc user t hNonneg]
    simp [hNonneg]

/-- `rewardOp` preserves asset owner histories `bcOwnerHistory`. -/
@[simp]
theorem bcOwnerHistory_rewardOp [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (miner : Agent) (amount : ℝ) (t : ℕ) (α : Asset) :
    bcOwnerHistory (rewardOp bc miner amount t) α = bcOwnerHistory bc α := by
  classical
  by_cases h : 0 ≤ amount
  · rw [rewardOp_of_nonneg bc miner t h, appendBlock_def, bcOwnerHistory_append,
      bcOwnerHistory_singleton_eq_nil (Block.token?_reward miner amount (t + 1)) α, List.append_nil]
  · rw [rewardOp_of_not_nonneg bc miner t h]

/-- `rewardOp` preserves `bcExistingAssets`. -/
@[simp]
theorem bcExistingAssets_rewardOp [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (miner : Agent) (amount : ℝ) (t : ℕ) :
    bcExistingAssets (rewardOp bc miner amount t) = bcExistingAssets bc := by
  ext α
  simp [mem_bcExistingAssets_iff]

/-- Balance effect of `rewardOp`: when `0 ≤ amount`, credits `amount` to `miner`'s balance and
leaves all other agents' balances unchanged (lines 649–650). -/
theorem bcBalance_rewardOp [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (miner : Agent) (amount : ℝ) (t : ℕ) (u : Agent) :
    bcBalance (rewardOp bc miner amount t) u =
      if 0 ≤ amount ∧ miner = u then bcBalance bc u + amount else bcBalance bc u := by
  classical
  by_cases hNonneg : 0 ≤ amount
  · rw [rewardOp_of_nonneg bc miner t hNonneg, appendBlock_def, bcBalance_append,
      bcBalance_singleton]
    by_cases hu : miner = u <;> simp [hNonneg, hu]
  · rw [rewardOp_of_not_nonneg bc miner t hNonneg]
    simp [hNonneg]

/-- `withdrawalOp` preserves asset owner histories `bcOwnerHistory`. -/
@[simp]
theorem bcOwnerHistory_withdrawalOp [DecidableEq Agent] [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (user : Agent) (amount : ℝ) (t : ℕ) (α : Asset) :
    bcOwnerHistory (withdrawalOp bc user amount t) α = bcOwnerHistory bc α := by
  classical
  by_cases h : withdrawalPrecond bc user amount
  · rw [withdrawalOp_of_precond bc user t h, appendBlock_def, bcOwnerHistory_append,
      bcOwnerHistory_singleton_eq_nil (Block.token?_withdrawal user amount (t + 1)) α,
      List.append_nil]
  · rw [withdrawalOp_of_not_precond bc user t h]

/-- `withdrawalOp` preserves `bcExistingAssets`. -/
@[simp]
theorem bcExistingAssets_withdrawalOp [DecidableEq Agent] [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (user : Agent) (amount : ℝ) (t : ℕ) :
    bcExistingAssets (withdrawalOp bc user amount t) = bcExistingAssets bc := by
  ext α
  simp [mem_bcExistingAssets_iff]

/-- Balance effect of `withdrawalOp` when `withdrawalPrecond bc user amount` holds: debits `amount`
from `user`'s balance and leaves all other agents' balances unchanged (lines 649–650). -/
theorem bcBalance_withdrawalOp_of_precond [DecidableEq Agent]
    {bc : Blockchain Agent Asset} {user : Agent} {amount : ℝ} (t : ℕ)
    (hPre : withdrawalPrecond bc user amount) (u : Agent) :
    bcBalance (withdrawalOp bc user amount t) u =
      if user = u then bcBalance bc u - amount else bcBalance bc u := by
  rw [withdrawalOp_of_precond bc user t hPre, appendBlock_def, bcBalance_append,
    bcBalance_singleton]
  by_cases hu : user = u
  · simp [hu, sub_eq_add_neg]
  · simp [hu]

/-- Balance effect of `withdrawalOp` when `withdrawalPrecond bc user amount` fails: leaves every
agent's balance unchanged. -/
theorem bcBalance_withdrawalOp_of_not_precond [DecidableEq Agent]
    {bc : Blockchain Agent Asset} {user : Agent} {amount : ℝ} (t : ℕ)
    (hPre : ¬ withdrawalPrecond bc user amount) (u : Agent) :
    bcBalance (withdrawalOp bc user amount t) u = bcBalance bc u := by
  rw [withdrawalOp_of_not_precond bc user t hPre]

/-- Standard financial transactions `txOp` do not alter asset owner histories $as(\alpha)$
(Subsection 4.2, lines 636–638: "The asset changing hands in a standard transaction is of no
concern to the $bc$ ledger"). -/
@[simp]
theorem bcOwnerHistory_txOp [DecidableEq Agent] [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (buyer seller : Agent) (cost : ℝ) (t : ℕ) (α : Asset) :
    bcOwnerHistory (txOp bc buyer seller cost t) α = bcOwnerHistory bc α := by
  classical
  by_cases h : txPrecond bc buyer cost
  · rw [txOp_of_precond bc buyer seller cost t h, appendBlock_def, bcOwnerHistory_append,
      bcOwnerHistory_singleton_eq_nil (Block.token?_tx ⟨buyer, seller, cost, t⟩) α,
      List.append_nil]
  · rw [txOp_of_not_precond bc buyer seller cost t h]

/-- Standard financial transactions `txOp` preserve `bcOwns`. -/
theorem bcOwns_txOp_iff [DecidableEq Agent] [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (buyer seller : Agent) (cost : ℝ) (t : ℕ)
    (a : Agent) (α : Asset) :
    bcOwns (txOp bc buyer seller cost t) a α ↔ bcOwns bc a α := by
  simp [bcOwns_iff]

/-- Standard financial transactions `txOp` preserve `bcExistingAssets`. -/
@[simp]
theorem bcExistingAssets_txOp [DecidableEq Agent] [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (buyer seller : Agent) (cost : ℝ) (t : ℕ) :
    bcExistingAssets (txOp bc buyer seller cost t) = bcExistingAssets bc := by
  ext α
  simp

/-- Balance effect of `txOp` when `txPrecond bc buyer cost` holds: credits `cost` to `seller`
and debits `cost` from `buyer` (Subsection 4.2, Equation (8) `\label{eq.balance}`). -/
theorem bcBalance_txOp_of_precond [DecidableEq Agent]
    {bc : Blockchain Agent Asset} {buyer : Agent} (seller : Agent) {cost : ℝ} (t : ℕ)
    (hPre : txPrecond bc buyer cost) (u : Agent) :
    bcBalance (txOp bc buyer seller cost t) u =
      bcBalance bc u + (if seller = u then cost else 0) - (if buyer = u then cost else 0) := by
  rw [txOp_of_precond bc buyer seller cost t hPre, appendBlock_def, bcBalance_append,
    bcBalance_singleton]
  by_cases hs : seller = u <;> by_cases hb : buyer = u <;> simp [hs, hb]
  ring

/-- Balance effect of `txOp` when `txPrecond bc buyer cost` fails: leaves every agent's balance
unchanged. -/
theorem bcBalance_txOp_of_not_precond [DecidableEq Agent]
    {bc : Blockchain Agent Asset} {buyer : Agent} (seller : Agent) {cost : ℝ} (t : ℕ)
    (hPre : ¬ txPrecond bc buyer cost) (u : Agent) :
    bcBalance (txOp bc buyer seller cost t) u = bcBalance bc u := by
  rw [txOp_of_not_precond bc buyer seller cost t hPre]

/-- Effect of a successful `txOOp` on owner histories $as(\alpha')$: appends `newOwner` to
$as(\alpha)$ and leaves $as(\alpha')$ unchanged for $\alpha' \ne \alpha$. -/
theorem bcOwnerHistory_txOOp_of_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) (α' : Asset) :
    bcOwnerHistory (txOOp τ bc oldOwner newOwner α cost t) α' =
      if α' = α then bcOwnerHistory bc α ++ [newOwner] else bcOwnerHistory bc α' := by
  rw [txOOp_of_precond τ t h, appendBlock_def, bcOwnerHistory_append,
    bcOwnerHistory_singleton_tok (Block.token?_txO _ _) α']
  by_cases hα' : α' = α
  · subst hα'
    simp
  · have hne : α ≠ α' := Ne.symm hα'
    simp [hα', hne]

/-- When `txOPrecond` holds, `txOOp` transfers ownership of $\alpha$ uniquely to `newOwner` and
preserves ownership of all other assets $\alpha' \ne \alpha$. -/
theorem bcOwns_txOOp_iff [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) (a : Agent) (α' : Asset) :
    bcOwns (txOOp τ bc oldOwner newOwner α cost t) a α' ↔
      if α' = α then a = newOwner else bcOwns bc a α' := by
  rw [bcOwns_iff, bcOwnerHistory_txOOp_of_precond τ t h α']
  by_cases hα' : α' = α
  · simp [hα', eq_comm]
  · simp [hα']

/-- `txOOp` leaves the set of existing assets `bcExistingAssets` invariant (since $\alpha$ must
already exist for `bcOwns bc oldOwner α` to hold). -/
@[simp]
theorem bcExistingAssets_txOOp [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset)
    (oldOwner newOwner : Agent) (α : Asset) (cost : ℝ) (t : ℕ) :
    bcExistingAssets (txOOp τ bc oldOwner newOwner α cost t) = bcExistingAssets bc := by
  classical
  by_cases h : txOPrecond bc oldOwner newOwner α cost
  · ext α'
    rw [mem_bcExistingAssets_iff, bcOwnerHistory_txOOp_of_precond τ t h α']
    by_cases hα' : α' = α
    · subst hα'
      have hOld : (bcOwnerHistory bc α').getLast? = some oldOwner :=
        bcOwns_iff.mp (txOPrecond_iff.mp h).1
      have hNeNil : bcOwnerHistory bc α' ≠ [] := by
        intro hNil
        simp [hNil] at hOld
      simp [hNeNil]
    · simp [hα']
  · rw [txOOp_of_not_precond τ t h]

/-- Balance effect of a successful `txOOp`: credits `cost` to `oldOwner` and debits `cost` from
`newOwner`. -/
theorem bcBalance_txOOp_of_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) (u : Agent) :
    bcBalance (txOOp τ bc oldOwner newOwner α cost t) u =
      bcBalance bc u + (if oldOwner = u then cost else 0) -
        (if newOwner = u then cost else 0) := by
  rw [txOOp_of_precond τ t h, appendBlock_def, bcBalance_append, bcBalance_singleton]
  by_cases ho : oldOwner = u <;> by_cases hn : newOwner = u <;> simp [ho, hn]
  ring

/-- When `txOPrecond bc oldOwner newOwner α cost` holds, `bcOriginator? bc α` is guaranteed to be
`some orig` for the first element `orig` of $as(\alpha)$ (Subsection 4.5, lines 782–785). -/
theorem exists_originator_of_txOPrecond [DecidableEq Agent] [DecidableEq Asset]
    {bc : Blockchain Agent Asset} {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ}
    (h : txOPrecond bc oldOwner newOwner α cost) :
    ∃ orig : Agent, bcOriginator? bc α = some orig := by
  apply exists_bcOriginator_of_mem_bcExistingAssets
  rw [mem_bcExistingAssets_iff]
  have hOld : (bcOwnerHistory bc α).getLast? = some oldOwner :=
    bcOwns_iff.mp (txOPrecond_iff.mp h).1
  intro hNil
  simp [hNil] at hOld

/-- Effect of a successful `txOrOp` on owner histories $as(\alpha')$: appends `newOwner` to
$as(\alpha)$ and leaves $as(\alpha')$ unchanged for $\alpha' \ne \alpha$. -/
theorem bcOwnerHistory_txOrOp_of_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost royalty : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) (α' : Asset) :
    bcOwnerHistory (txOrOp τ bc oldOwner newOwner α cost royalty t) α' =
      if α' = α then bcOwnerHistory bc α ++ [newOwner] else bcOwnerHistory bc α' := by
  obtain ⟨orig, horig⟩ := exists_originator_of_txOPrecond h
  rw [txOrOp_of_precond τ t h horig, appendBlock_def, bcOwnerHistory_append,
    bcOwnerHistory_singleton_tok (Block.token?_txOr _ _ _) α']
  by_cases hα' : α' = α
  · subst hα'
    simp
  · have hne : α ≠ α' := Ne.symm hα'
    simp [hα', hne]

/-- When `txOPrecond` holds, `txOrOp` transfers ownership of $\alpha$ uniquely to `newOwner` and
preserves ownership of all other assets $\alpha' \ne \alpha$. -/
theorem bcOwns_txOrOp_iff [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost royalty : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) (a : Agent) (α' : Asset) :
    bcOwns (txOrOp τ bc oldOwner newOwner α cost royalty t) a α' ↔
      if α' = α then a = newOwner else bcOwns bc a α' := by
  rw [bcOwns_iff, bcOwnerHistory_txOrOp_of_precond τ t h α']
  by_cases hα' : α' = α
  · simp [hα', eq_comm]
  · simp [hα']

/-- `txOrOp` leaves the set of existing assets `bcExistingAssets` invariant. -/
@[simp]
theorem bcExistingAssets_txOrOp [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset)
    (oldOwner newOwner : Agent) (α : Asset) (cost royalty : ℝ) (t : ℕ) :
    bcExistingAssets (txOrOp τ bc oldOwner newOwner α cost royalty t) =
      bcExistingAssets bc := by
  classical
  by_cases h : txOPrecond bc oldOwner newOwner α cost
  · ext α'
    rw [mem_bcExistingAssets_iff, bcOwnerHistory_txOrOp_of_precond τ t h α']
    by_cases hα' : α' = α
    · subst hα'
      have hOld : (bcOwnerHistory bc α').getLast? = some oldOwner :=
        bcOwns_iff.mp (txOPrecond_iff.mp h).1
      have hNeNil : bcOwnerHistory bc α' ≠ [] := by
        intro hNil
        simp [hNil] at hOld
      simp [hNeNil]
    · simp [hα']
  · rw [txOrOp_of_not_precond τ t h]

/-- Subsection 4.5 (line 796: "In fact those standard transactions may occur in either order"):
swapping the order of the seller transaction $Tx(new, old, c - \%c, t + 1)$ and the royalty
transaction $Tx(new, orig, \%c, t + 1)$ in a `txOr` block leaves `bcOwnerHistory` identical for
every asset $\alpha$. -/
theorem bcOwnerHistory_appendBlock_txOr_comm [DecidableEq Asset]
    (bc : Blockchain Agent Asset) (tok : OwnershipToken Agent Asset)
    (tx₁ tx₂ : StdTx Agent) (α : Asset) :
    bcOwnerHistory (appendBlock (Block.txOr tok tx₁ tx₂) bc) α =
      bcOwnerHistory (appendBlock (Block.txOr tok tx₂ tx₁) bc) α := by
  rw [appendBlock_def, bcOwnerHistory_append, appendBlock_def, bcOwnerHistory_append,
    bcOwnerHistory_singleton_tok (Block.token?_txOr tok tx₁ tx₂) α,
    bcOwnerHistory_singleton_tok (Block.token?_txOr tok tx₂ tx₁) α]

/-- Subsection 4.5 (line 796: "In fact those standard transactions may occur in either order"):
swapping the order of the seller transaction $Tx(new, old, c - \%c, t + 1)$ and the royalty
transaction $Tx(new, orig, \%c, t + 1)$ in a `txOr` block leaves every agent's financial balance
`bcBalance` identical. -/
theorem bcBalance_appendBlock_txOr_comm [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (tok : OwnershipToken Agent Asset)
    (tx₁ tx₂ : StdTx Agent) (u : Agent) :
    bcBalance (appendBlock (Block.txOr tok tx₁ tx₂) bc) u =
      bcBalance (appendBlock (Block.txOr tok tx₂ tx₁) bc) u := by
  rw [appendBlock_def, bcBalance_append, appendBlock_def, bcBalance_append,
    bcBalance_singleton, bcBalance_singleton]
  by_cases hs1 : tx₁.seller = u <;> by_cases hs2 : tx₂.seller = u <;>
    by_cases hb1 : tx₁.buyer = u <;> by_cases hb2 : tx₂.buyer = u <;>
    simp [hs1, hs2, hb1, hb2] <;> ring

/-- General balance update produced by appending a royalties `txOr` block. -/
theorem bcBalance_appendBlock_txOr [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (tok : OwnershipToken Agent Asset)
    (newOwner oldOwner orig u : Agent) (cost royalty : ℝ) (t : ℕ) :
    bcBalance
      (appendBlock
        (Block.txOr tok ⟨newOwner, oldOwner, cost - royalty, t⟩
          ⟨newOwner, orig, royalty, t⟩) bc) u =
      bcBalance bc u + (if oldOwner = u then cost - royalty else 0) +
        (if orig = u then royalty else 0) -
        (if newOwner = u then cost else 0) := by
  rw [appendBlock_def, bcBalance_append, bcBalance_singleton]
  by_cases ho : oldOwner = u <;> by_cases hor : orig = u <;> by_cases hn : newOwner = u <;>
    simp [ho, hor, hn] <;> ring

/-- In a `txOr` block where `newOwner` is distinct from `oldOwner` and `orig`, the net payment
`(cost - royalty) + royalty` deducted from `newOwner`'s balance equals `cost`. -/
theorem bcBalance_appendBlock_txOr_buyer [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (tok : OwnershipToken Agent Asset)
    {newOwner oldOwner orig : Agent} (hNewOld : newOwner ≠ oldOwner)
    (hNewOrig : newOwner ≠ orig) (cost royalty : ℝ) (t : ℕ) :
    bcBalance
      (appendBlock
        (Block.txOr tok ⟨newOwner, oldOwner, cost - royalty, t⟩
          ⟨newOwner, orig, royalty, t⟩) bc) newOwner =
      bcBalance bc newOwner - cost := by
  have hOldNew : oldOwner ≠ newOwner := hNewOld.symm
  have hOrigNew : orig ≠ newOwner := hNewOrig.symm
  rw [bcBalance_appendBlock_txOr]
  simp [hOldNew, hOrigNew]

/-- In a `txOr` block where `orig` is distinct from both `oldOwner` and `newOwner`, the originator
receives exact royalty credit `+ royalty` (Subsection 4.5, lines 776–779). -/
theorem bcBalance_appendBlock_txOr_orig_of_ne [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (tok : OwnershipToken Agent Asset)
    {newOwner oldOwner orig : Agent} (hOrigOld : orig ≠ oldOwner)
    (hOrigNew : orig ≠ newOwner) (cost royalty : ℝ) (t : ℕ) :
    bcBalance
      (appendBlock
        (Block.txOr tok ⟨newOwner, oldOwner, cost - royalty, t⟩
          ⟨newOwner, orig, royalty, t⟩) bc) orig =
      bcBalance bc orig + royalty := by
  have hOldOrig : oldOwner ≠ orig := hOrigOld.symm
  have hNewOrig : newOwner ≠ orig := hOrigNew.symm
  rw [bcBalance_appendBlock_txOr]
  simp [hOldOrig, hNewOrig]

/-- When the originator `orig` is also the seller (`orig = oldOwner ≠ newOwner`) in a `txOr` block,
their net credit is `(cost - royalty) + royalty = cost`. -/
theorem bcBalance_appendBlock_txOr_orig_of_eq_old [DecidableEq Agent]
    (bc : Blockchain Agent Asset) (tok : OwnershipToken Agent Asset)
    {newOwner orig : Agent} (hOrigNew : orig ≠ newOwner) (cost royalty : ℝ) (t : ℕ) :
    bcBalance
      (appendBlock
        (Block.txOr tok ⟨newOwner, orig, cost - royalty, t⟩
          ⟨newOwner, orig, royalty, t⟩) bc) orig =
      bcBalance bc orig + cost := by
  have hNewOrig : newOwner ≠ orig := hOrigNew.symm
  rw [bcBalance_appendBlock_txOr]
  simp [hNewOrig]
  ring

/-- Guarded nonnegativity predicate on protocol actions, ensuring that transaction costs are
nonnegative (`0 ≤ cost`) and royalties satisfy `0 ≤ royalty ≤ cost`. -/
def ValidNonnegAction : BlockchainAction Agent Asset → Prop
  | .mint _ _ => True
  | .tx _ _ cost => 0 ≤ cost
  | .deposit _ _ => True
  | .reward _ _ => True
  | .withdrawal _ _ => True
  | .txO _ _ _ cost => 0 ≤ cost
  | .txOr _ _ _ cost royalty => 0 ≤ royalty ∧ royalty ≤ cost

/-- Financial safety invariant: along any trace whose actions have nonnegative costs and
`0 ≤ royalty ≤ cost`, the preconditions of `tx`, `txO`, `txOr`, and `withdrawal` maintain
`0 ≤ bcBalance bc u` for every agent `u` at every time `t`. -/
theorem bcBalance_nonneg_of_trace [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset)
    (hValid : ∀ t : ℕ, ValidNonnegAction (actions t)) (t : ℕ) (u : Agent) :
    0 ≤ bcBalance (traceBlockchain τ actions t) u := by
  classical
  induction t with
  | zero =>
    rw [traceBlockchain_zero, bcBalance_nil]
  | succ t ih =>
    rw [traceBlockchain_succ]
    have hStep := hValid t
    cases hAct : actions t with
    | mint orig α =>
      rw [stepBlockchain_mint, bcBalance_mintOp]
      exact ih
    | tx buyer seller cost =>
      rw [hAct] at hStep
      dsimp [ValidNonnegAction] at hStep
      rw [stepBlockchain_tx]
      by_cases hPre : txPrecond (traceBlockchain τ actions t) buyer cost
      · rw [bcBalance_txOp_of_precond seller (t + 1) hPre u]
        rw [txPrecond_iff] at hPre
        by_cases hb : buyer = u
        · have hPreU : bcBalance (traceBlockchain τ actions t) u ≥ cost := hb ▸ hPre
          by_cases hs : seller = u <;> simp [hb, hs, ih]
          linarith
        · by_cases hs : seller = u <;> simp [hb, hs, ih]
          linarith
      · rw [bcBalance_txOp_of_not_precond seller (t + 1) hPre u]
        exact ih
    | deposit a amt =>
      rw [stepBlockchain_deposit, bcBalance_depositOp]
      split_ifs with hPos
      · linarith
      · exact ih
    | reward m amt =>
      rw [stepBlockchain_reward, bcBalance_rewardOp]
      split_ifs with hPos
      · linarith
      · exact ih
    | withdrawal a amt =>
      rw [stepBlockchain_withdrawal]
      by_cases hPre : withdrawalPrecond (traceBlockchain τ actions t) a amt
      · rw [bcBalance_withdrawalOp_of_precond t hPre u]
        rw [withdrawalPrecond_iff] at hPre
        by_cases ha : a = u
        · have hPreU : bcBalance (traceBlockchain τ actions t) u ≥ amt := ha ▸ hPre.2
          simp [ha]
          linarith
        · simp [ha, ih]
      · rw [bcBalance_withdrawalOp_of_not_precond t hPre u]
        exact ih
    | txO oldOwner newOwner α cost =>
      rw [hAct] at hStep
      dsimp [ValidNonnegAction] at hStep
      rw [stepBlockchain_txO]
      by_cases hPre : txOPrecond (traceBlockchain τ actions t) oldOwner newOwner α cost
      · rw [bcBalance_txOOp_of_precond τ t hPre u]
        have hBal : bcBalance (traceBlockchain τ actions t) newOwner ≥ cost :=
          (txOPrecond_iff.mp hPre).2
        by_cases hn : newOwner = u
        · have hBalU : bcBalance (traceBlockchain τ actions t) u ≥ cost := hn ▸ hBal
          by_cases ho : oldOwner = u <;> simp [hn, ho, ih]
          linarith
        · by_cases ho : oldOwner = u <;> simp [hn, ho, ih]
          linarith
      · rw [txOOp_of_not_precond τ t hPre]
        exact ih
    | txOr oldOwner newOwner α cost royalty =>
      rw [hAct] at hStep
      dsimp [ValidNonnegAction] at hStep
      rw [stepBlockchain_txOr]
      by_cases hPre : txOPrecond (traceBlockchain τ actions t) oldOwner newOwner α cost
      · obtain ⟨orig, horig⟩ := exists_originator_of_txOPrecond hPre
        rw [txOrOp_of_precond τ t hPre horig, bcBalance_appendBlock_txOr]
        have hBal : bcBalance (traceBlockchain τ actions t) newOwner ≥ cost :=
          (txOPrecond_iff.mp hPre).2
        by_cases hn : newOwner = u
        · have hBalU : bcBalance (traceBlockchain τ actions t) u ≥ cost := hn ▸ hBal
          by_cases ho : oldOwner = u <;> by_cases hor : orig = u <;> simp [hn, ho, hor]
          all_goals linarith
        · by_cases ho : oldOwner = u <;> by_cases hor : orig = u <;> simp [hn, ho, hor, ih]
          all_goals linarith
      · rw [txOrOp_of_not_precond τ t hPre]
        exact ih

/-! ### Ownership Laws (1)–(6), `ValidBlockchainTokens`, and Equation (9) -/

/-- Any blockchain $bc$ satisfies Law (1): every asset in
`bcExistingAssets bc` has at least one owner under `bcOwns bc`. -/
theorem hasAtLeastOneOwner_bcOwns [DecidableEq Asset] (bc : ℕ → Blockchain Agent Asset) :
    HasAtLeastOneOwner (fun t ↦ bcExistingAssets (bc t)) (fun a α t ↦ bcOwns (bc t) a α) := by
  rw [hasAtLeastOneOwner_iff]
  intro t α hα
  rw [mem_bcExistingAssets_iff] at hα
  exact ⟨(bcOwnerHistory (bc t) α).getLast hα,
    bcOwns_iff.mpr (List.getLast?_eq_some_getLast hα)⟩

/-- Any blockchain $bc$ satisfies Law (2): every asset in
`bcExistingAssets bc` has at most one owner under `bcOwns bc`. -/
theorem hasAtMostOneOwner_bcOwns [DecidableEq Asset] (bc : ℕ → Blockchain Agent Asset) :
    HasAtMostOneOwner (fun t ↦ bcExistingAssets (bc t)) (fun a α t ↦ bcOwns (bc t) a α) := by
  rw [hasAtMostOneOwner_iff]
  intro t α _ a a' ha ha'
  rw [bcOwns_iff] at ha ha'
  exact Option.some.inj (ha.symm.trans ha')

/-- Any blockchain $bc$ satisfies Law (3): any asset not in
`bcExistingAssets bc` has no owner under `bcOwns bc`. -/
theorem nonExistingHasNoOwner_bcOwns [DecidableEq Asset] (bc : ℕ → Blockchain Agent Asset) :
    NonExistingHasNoOwner (fun t ↦ bcExistingAssets (bc t))
      (fun a α t ↦ bcOwns (bc t) a α) := by
  rw [nonExistingHasNoOwner_iff]
  intro t α hα ⟨a, ha⟩
  apply hα
  rw [mem_bcExistingAssets_iff]
  rw [bcOwns_iff] at ha
  intro hNil
  simp [hNil] at ha

/-- Any temporal sequence of blockchains `bc : ℕ → Blockchain Agent Asset` satisfies the
fundamental ownership laws (1)–(3) (`IsValidOwnership`). -/
theorem isValidOwnership_bcOwns [DecidableEq Asset] (bc : ℕ → Blockchain Agent Asset) :
    IsValidOwnership (fun t ↦ bcExistingAssets (bc t)) (fun a α t ↦ bcOwns (bc t) a α) :=
  isValidOwnership_iff.mpr
    ⟨hasAtLeastOneOwner_bcOwns bc, hasAtMostOneOwner_bcOwns bc, nonExistingHasNoOwner_bcOwns bc⟩

/-- In any single step `stepBlockchain`, the owner history $as(\alpha)$ at time $t$ is a prefix of
the owner history at time $t + 1$. -/
theorem bcOwnerHistory_isPrefix_stepBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (act : BlockchainAction Agent Asset) (α : Asset) :
    bcOwnerHistory bc α <+: bcOwnerHistory (stepBlockchain τ bc t act) α := by
  classical
  cases act with
  | mint orig α₀ =>
    rw [stepBlockchain_mint, mintOp_def]
    split_ifs
    · exact bcOwnerHistory_isPrefix_appendBlock _ _ _
    · exact List.prefix_rfl
  | tx buyer seller cost =>
    rw [stepBlockchain_tx, bcOwnerHistory_txOp]
  | deposit user amt =>
    rw [stepBlockchain_deposit, bcOwnerHistory_depositOp]
  | reward miner amt =>
    rw [stepBlockchain_reward, bcOwnerHistory_rewardOp]
  | withdrawal user amt =>
    rw [stepBlockchain_withdrawal, bcOwnerHistory_withdrawalOp]
  | txO oldOwner newOwner α₀ cost =>
    rw [stepBlockchain_txO]
    by_cases h : txOPrecond bc oldOwner newOwner α₀ cost
    · rw [txOOp_of_precond τ t h]
      exact bcOwnerHistory_isPrefix_appendBlock _ _ _
    · rw [txOOp_of_not_precond τ t h]
  | txOr oldOwner newOwner α₀ cost royalty =>
    rw [stepBlockchain_txOr]
    by_cases h : txOPrecond bc oldOwner newOwner α₀ cost
    · cases hOrig : bcOriginator? bc α₀ with
      | none => rw [txOrOp_of_none τ oldOwner newOwner cost royalty t hOrig]
      | some orig =>
        rw [txOrOp_of_precond τ t h hOrig]
        exact bcOwnerHistory_isPrefix_appendBlock _ _ _
    · rw [txOrOp_of_not_precond τ t h]

/-- Every blockchain execution trace `traceBlockchain τ actions` satisfies Law (6) of Ownership
(`OwnerHistoryPrefixIncreasing`). -/
theorem ownerHistoryPrefixIncreasing_traceBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) :
    OwnerHistoryPrefixIncreasing
      (fun α t ↦ bcOwnerHistory (traceBlockchain τ actions t) α) :=
  ownerHistoryPrefixIncreasing_iff.mpr fun t α ↦ by
    rw [traceBlockchain_succ]
    exact bcOwnerHistory_isPrefix_stepBlockchain τ (traceBlockchain τ actions t) t (actions t) α

/-- Subsection 4.1 (`\label{sec.mint}`, lines 618–621): along any blockchain execution trace, the
historical precondition $\neg \exists a : Agent,\, \exists u \le t,\, Owns(a, \alpha, u)$ holds at
time $t$ if and only if `mintPrecond` (`as(\alpha) = []`) holds at time $t$. -/
theorem mintPrecond_traceBlockchain_iff [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (t : ℕ) (α : Asset) :
    mintPrecond (traceBlockchain τ actions t) α ↔
      ¬ ∃ a : Agent, ∃ u ≤ t, bcOwns (traceBlockchain τ actions u) a α := by
  constructor
  · intro hPre ⟨a, u, hu, hOwns⟩
    rw [mintPrecond_def] at hPre
    have hPref : bcOwnerHistory (traceBlockchain τ actions u) α <+:
        bcOwnerHistory (traceBlockchain τ actions t) α :=
      (ownerHistoryPrefixIncreasing_traceBlockchain τ actions).isPrefix_of_le hu α
    rw [hPre] at hPref
    have hNil := List.prefix_nil.mp hPref
    rw [bcOwns_iff, hNil] at hOwns
    simp at hOwns
  · intro hNot
    apply mintPrecond_iff_not_exists_bcOwns.mpr
    intro ⟨a, ha⟩
    exact hNot ⟨a, t, le_rfl, ha⟩

/-- Every blockchain execution trace `traceBlockchain τ actions` satisfies Law (4) of Ownership
(`\label{eq.inc}`, `ExistingAssetsIncreasing`). -/
theorem existingAssetsIncreasing_traceBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) :
    ExistingAssetsIncreasing (fun t ↦ bcExistingAssets (traceBlockchain τ actions t)) := by
  rw [existingAssetsIncreasing_iff]
  intro t α hα
  rw [mem_bcExistingAssets_iff] at hα ⊢
  obtain ⟨sfx, hsfx⟩ :=
    (ownerHistoryPrefixIncreasing_iff.mp (ownerHistoryPrefixIncreasing_traceBlockchain τ actions))
      t α
  rw [← hsfx]
  exact List.append_ne_nil_of_left_ne_nil hα sfx

/-- Every blockchain execution trace `traceBlockchain τ actions` satisfies the fundamental
ownership laws (1)–(3) (`IsValidOwnership`). -/
theorem isValidOwnership_traceBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) :
    IsValidOwnership
      (fun t ↦ bcExistingAssets (traceBlockchain τ actions t))
      (fun a α t ↦ bcOwns (traceBlockchain τ actions t) a α) :=
  isValidOwnership_bcOwns (traceBlockchain τ actions)

/-- Every blockchain execution trace `traceBlockchain τ actions` satisfies Law (5) of Ownership
(`\label{eq.incc}`, `OwnedPairsCardIncreasing`). -/
theorem ownedPairsCardIncreasing_traceBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) :
    OwnedPairsCardIncreasing (fun a α t ↦ bcOwns (traceBlockchain τ actions t) a α) :=
  (isValidOwnership_traceBlockchain τ actions).ownedPairsCardIncreasing_of_existingAssetsIncreasing
    (existingAssetsIncreasing_traceBlockchain τ actions)

private theorem validBlockchainTokens_appendBlock {τ : Agent × Asset × ℕ × Bool → Bitstring}
    {bc : Blockchain Agent Asset} (hbc : ValidBlockchainTokens τ bc) {b : Block Agent Asset}
    (hb : ∀ tok, b.token? = some tok → tok.encoded = τ (tok.owner, tok.asset, tok.time, true)) :
    ValidBlockchainTokens τ (appendBlock b bc) := by
  rw [validBlockchainTokens_iff] at hbc ⊢
  intro b' hb' tok htok
  rw [appendBlock_def, List.mem_append, List.mem_singleton] at hb'
  rcases hb' with hb' | rfl
  · exact hbc b' hb' tok htok
  · exact hb tok htok

/-- Every block generated along `traceBlockchain τ actions` preserves `ValidBlockchainTokens τ`. -/
theorem validBlockchainTokens_traceBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (t : ℕ) :
    ValidBlockchainTokens τ (traceBlockchain τ actions t) := by
  induction t with
  | zero =>
    rw [traceBlockchain_zero, validBlockchainTokens_iff]
    intro b hb
    simp at hb
  | succ t ih =>
    rw [traceBlockchain_succ]
    classical
    cases actions t with
    | mint orig α =>
      rw [stepBlockchain_mint, mintOp_def]
      split_ifs
      · refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_mint, Option.some.injEq] at htok
        subst htok
        simp
      · exact ih
    | tx b s c =>
      rw [stepBlockchain_tx]
      by_cases hPre : txPrecond (traceBlockchain τ actions t) b c
      · rw [txOp_of_precond _ b s c (t + 1) hPre]
        refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_tx, reduceCtorEq] at htok
      · rw [txOp_of_not_precond _ b s c (t + 1) hPre]
        exact ih
    | deposit user amt =>
      rw [stepBlockchain_deposit]
      by_cases h : 0 ≤ amt
      · rw [depositOp_of_nonneg _ user t h]
        refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_deposit, reduceCtorEq] at htok
      · rw [depositOp_of_not_nonneg _ user t h]
        exact ih
    | reward m amt =>
      rw [stepBlockchain_reward]
      by_cases h : 0 ≤ amt
      · rw [rewardOp_of_nonneg _ m t h]
        refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_reward, reduceCtorEq] at htok
      · rw [rewardOp_of_not_nonneg _ m t h]
        exact ih
    | withdrawal user amt =>
      rw [stepBlockchain_withdrawal]
      by_cases hPre : withdrawalPrecond (traceBlockchain τ actions t) user amt
      · rw [withdrawalOp_of_precond _ user t hPre]
        refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_withdrawal, reduceCtorEq] at htok
      · rw [withdrawalOp_of_not_precond _ user t hPre]
        exact ih
    | txO old new α c =>
      rw [stepBlockchain_txO]
      by_cases hPre : txOPrecond (traceBlockchain τ actions t) old new α c
      · rw [txOOp_of_precond τ t hPre]
        refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_txO, Option.some.injEq] at htok
        subst htok
        simp
      · rw [txOOp_of_not_precond τ t hPre]
        exact ih
    | txOr old new α c r =>
      rw [stepBlockchain_txOr]
      by_cases hPre : txOPrecond (traceBlockchain τ actions t) old new α c
      · obtain ⟨orig, hOrig⟩ := exists_originator_of_txOPrecond hPre
        rw [txOrOp_of_precond τ t hPre hOrig]
        refine validBlockchainTokens_appendBlock ih fun tok htok ↦ ?_
        simp only [Block.token?_txOr, Option.some.injEq] at htok
        subst htok
        simp
      · rw [txOrOp_of_not_precond τ t hPre]
        exact ih

/-- Predicate recording that a valid `Mint(a, α, u)` block was appended at inclusion time
`u` (`u = k + 1` where `k` is the trace step, matching `\label{eq.Ae}` lines 697–700). -/
def MintedAtTime [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (a : Agent) (α : Asset) (u : ℕ) : Prop :=
  ∃ k : ℕ, u = k + 1 ∧ actions k = BlockchainAction.mint a α ∧
    mintPrecond (traceBlockchain τ actions k) α

/-- Definitional expansion of `MintedAtTime`. -/
theorem mintedAtTime_def [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (a : Agent) (α : Asset) (u : ℕ) :
    MintedAtTime τ actions a α u =
      (∃ k : ℕ, u = k + 1 ∧ actions k = BlockchainAction.mint a α ∧
        mintPrecond (traceBlockchain τ actions k) α) := by
  unfold MintedAtTime
  rfl

/-- Predicate recording that a valid `Mint(a, α, u + 1)` event occurred at step `u` of `actions`. -/
def MintedAtStep [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (a : Agent) (α : Asset) (u : ℕ) : Prop :=
  actions u = BlockchainAction.mint a α ∧
    mintPrecond (traceBlockchain τ actions u) α

/-- Definitional expansion of `MintedAtStep`. -/
theorem mintedAtStep_def [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (a : Agent) (α : Asset) (u : ℕ) :
    MintedAtStep τ actions a α u =
      (actions u = BlockchainAction.mint a α ∧
        mintPrecond (traceBlockchain τ actions u) α) := by
  unfold MintedAtStep
  rfl

private theorem mintedAtTime_succ_iff [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (a : Agent) (α : Asset) (k : ℕ) :
    MintedAtTime τ actions a α (k + 1) ↔ MintedAtStep τ actions a α k := by
  rw [mintedAtTime_def, mintedAtStep_def]
  exact ⟨fun ⟨k', hk', hAct, hPre⟩ ↦ by cases hk'; exact ⟨hAct, hPre⟩,
    fun ⟨hAct, hPre⟩ ↦ ⟨k, rfl, hAct, hPre⟩⟩

/-- Subsection 4.4, Equation (9) (`\label{eq.Ae}`, lines 693–700): at any time $t \in \mathbb{N}$,
the set of existing assets $Asset_{\exists}(t)$ equals the set of assets $\alpha$ minted at some
inclusion time $u \le t$:
$Asset_{\exists}(t) = \{\alpha \in Asset \mid \exists u \le t,\, \exists a \in Agent,\,
Mint(a, \alpha, u)\}$. -/
theorem bcExistingAssets_traceBlockchain_eq_minted [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (t : ℕ) :
    bcExistingAssets (traceBlockchain τ actions t) =
      {α : Asset | ∃ u ≤ t, ∃ a : Agent, MintedAtTime τ actions a α u} := by
  induction t with
  | zero =>
    ext α
    simp only [traceBlockchain_zero, bcExistingAssets_nil, Set.mem_empty_iff_false,
      Set.mem_ofPred_eq, Nat.le_zero, false_iff, not_exists, not_and]
    rintro u rfl a ⟨k, hk, _⟩
    exact Nat.succ_ne_zero k hk.symm
  | succ t ih =>
    ext α
    simp only [traceBlockchain_succ, Set.mem_ofPred_eq]
    have hNonMint : (∀ a : Agent, actions t ≠ .mint a α) →
        bcExistingAssets (traceBlockchain τ actions t) =
          {α' : Asset | ∃ u ≤ t, ∃ a : Agent, MintedAtTime τ actions a α' u} →
        (α ∈ bcExistingAssets (traceBlockchain τ actions t) ↔
          ∃ u ≤ t + 1, ∃ a : Agent, MintedAtTime τ actions a α u) := by
      intro hNe hIh
      rw [hIh]
      refine ⟨fun ⟨u, hu, a, hMint⟩ ↦ ⟨u, Nat.le_succ_of_le hu, a, hMint⟩,
        fun ⟨u, hu, a, hMint⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · exact ⟨u, Nat.lt_succ_iff.mp hlt, a, hMint⟩
      · obtain ⟨hAct, _⟩ := (mintedAtTime_succ_iff τ actions a α t).mp hMint
        exact False.elim (hNe a hAct)
    cases hAct : actions t with
    | mint orig α₀ =>
      rw [stepBlockchain_mint]
      by_cases hPre : mintPrecond (traceBlockchain τ actions t) α₀
      · rw [bcExistingAssets_mintOp_of_precond τ orig t hPre, Set.mem_insert_iff, ih]
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun ⟨u, hu, a, hMint⟩ ↦ ?_⟩
        · rcases h with rfl | ⟨u, hu, a, hMint⟩
          · exact ⟨t + 1, le_rfl, orig, t, rfl, hAct, hPre⟩
          · exact ⟨u, Nat.le_succ_of_le hu, a, hMint⟩
        · rcases Nat.lt_or_eq_of_le hu with hlt | rfl
          · exact Or.inr ⟨u, Nat.lt_succ_iff.mp hlt, a, hMint⟩
          · obtain ⟨hAct', _⟩ := (mintedAtTime_succ_iff τ actions a α t).mp hMint
            have hEq : BlockchainAction.mint orig α₀ = BlockchainAction.mint a α :=
              hAct.symm.trans hAct'
            injection hEq with _ hα
            exact Or.inl hα.symm
      · rw [mintOp_of_not_precond τ orig t hPre, ih]
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨u, hu, a, hMint⟩ ↦ ⟨u, Nat.le_succ_of_le hu, a, hMint⟩,
          fun ⟨u, hu, a, hMint⟩ ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hu with hlt | rfl
        · exact ⟨u, Nat.lt_succ_iff.mp hlt, a, hMint⟩
        · obtain ⟨hAct', hPre'⟩ := (mintedAtTime_succ_iff τ actions a α t).mp hMint
          have hEq : BlockchainAction.mint orig α₀ = BlockchainAction.mint a α :=
            hAct.symm.trans hAct'
          injection hEq with _ hα
          subst hα
          exact False.elim (hPre hPre')
    | tx buyer seller cost =>
      rw [stepBlockchain_tx, bcExistingAssets_txOp]
      exact hNonMint (fun a h ↦ by simp [hAct] at h) ih
    | deposit user amt =>
      rw [stepBlockchain_deposit, bcExistingAssets_depositOp]
      exact hNonMint (fun a h ↦ by simp [hAct] at h) ih
    | reward miner amt =>
      rw [stepBlockchain_reward, bcExistingAssets_rewardOp]
      exact hNonMint (fun a h ↦ by simp [hAct] at h) ih
    | withdrawal user amt =>
      rw [stepBlockchain_withdrawal, bcExistingAssets_withdrawalOp]
      exact hNonMint (fun a h ↦ by simp [hAct] at h) ih
    | txO oldOwner newOwner α₀ cost =>
      rw [stepBlockchain_txO, bcExistingAssets_txOOp]
      exact hNonMint (fun a h ↦ by simp [hAct] at h) ih
    | txOr oldOwner newOwner α₀ cost royalty =>
      rw [stepBlockchain_txOr, bcExistingAssets_txOrOp]
      exact hNonMint (fun a h ↦ by simp [hAct] at h) ih

/-! ### Theorem 1, Theorem 2, and Group Extensions -/

/-- Theorem 1 proof step (Subsection 4.4, lines 755–758):
From Equation (7) (`\label{eq.pcbc}`, "Net nodes know they have the same version of $bc$ at any
time"), Equations (9) and (10) imply that for every agent
$a \in Agent$, asset $\alpha \in Asset$, and time $t \in \mathbb{N}$, the tokenized ownership value
$\tau(Owns(a, \alpha, t))$ is publicly certified throughout $Net$: $PC(Net, \tau(Owns))$. -/
theorem publiclyCertifiedVal_net_token_of_bc [DecidableEq Agent] [DecidableEq Asset]
    {R : Agent → SetRel W W} {Net : Set Agent}
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : W → ℕ → Blockchain Agent Asset) {t : ℕ} {w : W}
    (hPCbc : w ∈ publiclyCertifiedVal R Net (fun w' ↦ bc w' t))
    (a : Agent) (α : Asset) :
    w ∈ publiclyCertifiedVal R Net
      (fun w' ↦ τ (a, α, t, bcOwnsBool (bc w' t) a α)) := by
  rw [mem_publiclyCertifiedVal_iff] at hPCbc ⊢
  intro x hx y hy
  rw [mem_knows_iff]
  intro w' hx'
  rw [mem_knowsVal_iff]
  have hKy := mem_knows_iff.mp (hPCbc x hx y hy) w' hx'
  rw [mem_knowsVal_iff] at hKy
  obtain ⟨chainVal, hChainVal⟩ := hKy
  refine ⟨τ (a, α, t, bcOwnsBool chainVal a α), fun w'' hy'' ↦ ?_⟩
  have hEq : bc w'' t = chainVal := hChainVal w'' hy''
  exact congrArg (fun c ↦ τ (a, α, t, bcOwnsBool c a α)) hEq

/-- Theorem 1 (`\label{thm.corr}`, Correctness, Subsection 4.4, lines 706–767):
The blockchain implementation of NFT over `BaseAction` ($Mint$, $Tx$, $Deposit$, $Reward$,
$Withdrawal$, $TxO$), assuming an injective token function $\tau$, honest $Net$ nodes certifying
the shared blockchain $bc$, and the e-wallet-to-$Net$ communications of Lemma 1, satisfies
property $\mathcal{N}$ (`SatisfiesNFTSpec`) of Definition 3. -/
theorem blockchain_correctness_thm [DecidableEq Agent] [DecidableEq Asset]
    {R : Agent → SetRel W W} [∀ x, (R x).IsRefl] [∀ x, (R x).IsTrans]
    {Net : Set Agent}
    {τ : Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    (actions : W → ℕ → BaseAction Agent Asset)
    (hPCbc : ∀ (t : ℕ) (w : W),
      w ∈ publiclyCertifiedVal R Net (fun w' ↦ traceBaseBlockchain τ (actions w') t))
    (hWallet : ∀ (a : Agent) (α : Asset) (t : ℕ) (x : Agent) (w : W),
      ∃ vx ∈ Net,
        w ∈ knows R x
          (publiclyCertifiedVal R Net
            (fun w' ↦ τ (a, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w') t) a α))) ∧
        ∀ u ∈ Net,
          w ∈ knows R u
            (knowsVal R x
              (fun w' ↦ τ (a, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w') t) a α))))
    (w₀ : W) :
    SatisfiesNFTSpec R
      (fun w t ↦ bcExistingAssets (traceBaseBlockchain τ (actions w) t))
      (fun w a α t ↦ bcOwnsBool (traceBaseBlockchain τ (actions w) t) a α)
      τ w₀ := by
  rw [satisfiesNFTSpec_iff]
  refine ⟨hτ, ?_, fun a α t ↦ ?_⟩
  · simpa only [bcOwnsBool_eq_true_iff, traceBaseBlockchain_def] using
      isValidOwnership_traceBlockchain τ (fun n ↦ (actions w₀ n).toAction)
  · have hPCNet : ∀ w : W,
        w ∈ publiclyCertifiedVal R Net
          (fun w' ↦ τ (a, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w') t) a α)) :=
      fun w ↦ publiclyCertifiedVal_net_token_of_bc τ
        (fun w' t' ↦ traceBaseBlockchain τ (actions w') t') (hPCbc t w) a α
    exact publiclyCertifiedVal_univ_of_net_comm hPCNet (hWallet a α t) w₀

/-- Theorem 2 (Royalties Corollary, Subsection 4.5 `\label{sec.royal}`, lines 803–806):
Replacing $TxO$ by the royalties operation $TxOr$ (`RoyaltyAction`) conforms to specification
$\mathcal{N}$ (`SatisfiesNFTSpec`) of Definition 3. -/
theorem blockchain_royalties_correctness_thm [DecidableEq Agent] [DecidableEq Asset]
    {R : Agent → SetRel W W} [∀ x, (R x).IsRefl] [∀ x, (R x).IsTrans]
    {Net : Set Agent}
    {τ : Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    (actions : W → ℕ → RoyaltyAction Agent Asset)
    (hPCbc : ∀ (t : ℕ) (w : W),
      w ∈ publiclyCertifiedVal R Net (fun w' ↦ traceRoyaltyBlockchain τ (actions w') t))
    (hWallet : ∀ (a : Agent) (α : Asset) (t : ℕ) (x : Agent) (w : W),
      ∃ vx ∈ Net,
        w ∈ knows R x
          (publiclyCertifiedVal R Net
            (fun w' ↦ τ (a, α, t, bcOwnsBool (traceRoyaltyBlockchain τ (actions w') t) a α))) ∧
        ∀ u ∈ Net,
          w ∈ knows R u
            (knowsVal R x
              (fun w' ↦ τ (a, α, t, bcOwnsBool (traceRoyaltyBlockchain τ (actions w') t) a α))))
    (w₀ : W) :
    SatisfiesNFTSpec R
      (fun w t ↦ bcExistingAssets (traceRoyaltyBlockchain τ (actions w) t))
      (fun w a α t ↦ bcOwnsBool (traceRoyaltyBlockchain τ (actions w) t) a α)
      τ w₀ := by
  rw [satisfiesNFTSpec_iff]
  refine ⟨hτ, ?_, fun a α t ↦ ?_⟩
  · simpa only [bcOwnsBool_eq_true_iff, traceRoyaltyBlockchain_def] using
      isValidOwnership_traceBlockchain τ (fun n ↦ (actions w₀ n).toAction)
  · have hPCNet : ∀ w : W,
        w ∈ publiclyCertifiedVal R Net
          (fun w' ↦ τ (a, α, t, bcOwnsBool (traceRoyaltyBlockchain τ (actions w') t) a α)) :=
      fun w ↦ publiclyCertifiedVal_net_token_of_bc τ
        (fun w' t' ↦ traceRoyaltyBlockchain τ (actions w') t') (hPCbc t w) a α
    exact publiclyCertifiedVal_univ_of_net_comm hPCNet (hWallet a α t) w₀

/-- Section 2 (lines 283–294) instantiation of Theorem 1 for group ownership
over `GroupAgent Agent` with parallel-composition accessibility `groupRel R`. -/
theorem group_blockchain_correctness_thm [DecidableEq (GroupAgent Agent)] [DecidableEq Asset]
    {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    [∀ S : GroupAgent Agent, (groupRel R S).IsTrans]
    {Net : Set (GroupAgent Agent)}
    {τ : GroupAgent Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    (actions : W → ℕ → BaseAction (GroupAgent Agent) Asset)
    (hPCbc : ∀ (t : ℕ) (w : W),
      w ∈ publiclyCertifiedVal (groupRel R) Net
        (fun w' ↦ traceBaseBlockchain τ (actions w') t))
    (hWallet : ∀ (S : GroupAgent Agent) (α : Asset) (t : ℕ) (X : GroupAgent Agent) (w : W),
      ∃ vx ∈ Net,
        w ∈ knows (groupRel R) X
          (publiclyCertifiedVal (groupRel R) Net
            (fun w' ↦ τ (S, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w') t) S α))) ∧
        ∀ U ∈ Net,
          w ∈ knows (groupRel R) U
            (knowsVal (groupRel R) X
              (fun w' ↦ τ (S, α, t, bcOwnsBool (traceBaseBlockchain τ (actions w') t) S α))))
    (w₀ : W) :
    SatisfiesNFTSpec (groupRel R)
      (fun w t ↦ bcExistingAssets (traceBaseBlockchain τ (actions w) t))
      (fun w S α t ↦ bcOwnsBool (traceBaseBlockchain τ (actions w) t) S α)
      τ w₀ := by
  have : ∀ S : GroupAgent Agent, (groupRel R S).IsRefl := isRefl_groupRel R
  exact blockchain_correctness_thm (R := groupRel R) (Net := Net) hτ actions hPCbc hWallet w₀

/-- Section 2 (lines 283–294) instantiation of Theorem 2 for group
ownership over `GroupAgent Agent` with parallel-composition accessibility `groupRel R`. -/
theorem group_blockchain_royalties_correctness_thm [DecidableEq (GroupAgent Agent)]
    [DecidableEq Asset] {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    [∀ S : GroupAgent Agent, (groupRel R S).IsTrans]
    {Net : Set (GroupAgent Agent)}
    {τ : GroupAgent Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    (actions : W → ℕ → RoyaltyAction (GroupAgent Agent) Asset)
    (hPCbc : ∀ (t : ℕ) (w : W),
      w ∈ publiclyCertifiedVal (groupRel R) Net
        (fun w' ↦ traceRoyaltyBlockchain τ (actions w') t))
    (hWallet : ∀ (S : GroupAgent Agent) (α : Asset) (t : ℕ) (X : GroupAgent Agent) (w : W),
      ∃ vx ∈ Net,
        w ∈ knows (groupRel R) X
          (publiclyCertifiedVal (groupRel R) Net
            (fun w' ↦ τ (S, α, t, bcOwnsBool (traceRoyaltyBlockchain τ (actions w') t) S α))) ∧
        ∀ U ∈ Net,
          w ∈ knows (groupRel R) U
            (knowsVal (groupRel R) X
              (fun w' ↦ τ (S, α, t, bcOwnsBool (traceRoyaltyBlockchain τ (actions w') t) S α))))
    (w₀ : W) :
    SatisfiesNFTSpec (groupRel R)
      (fun w t ↦ bcExistingAssets (traceRoyaltyBlockchain τ (actions w) t))
      (fun w S α t ↦ bcOwnsBool (traceRoyaltyBlockchain τ (actions w) t) S α)
      τ w₀ := by
  have : ∀ S : GroupAgent Agent, (groupRel R S).IsRefl := isRefl_groupRel R
  exact blockchain_royalties_correctness_thm (R := groupRel R) (Net := Net) hτ actions hPCbc
    hWallet w₀

end Papers.arxiv_2310_14600
