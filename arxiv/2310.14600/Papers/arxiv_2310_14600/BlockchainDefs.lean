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

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_14600.Epistemic
public import Papers.arxiv_2310_14600.Ownership

import Mathlib.Tactic.Ring

/-!
# NFT Specification $\mathcal{N}$ and Blockchain Ledger Definitions

This module defines Specification $\mathcal{N}$ (Section 3, Definition 3 `\label{def.nft}`) and
the blockchain ledger carriers, query functions, and guarded protocol operations of Section 4
(`\label{sec.impl}`, Subsections 4.1–4.5) of Martha N. Kamkuemah and J. W. Sanders,
*"NFT formalised"* (`arXiv:2310.14600v1`):

- Definition 3 (`\label{def.nft}`, Specification $\mathcal{N}$): `SatisfiesNFTSpec`, requiring an
  injective token function $\tau$ (`Function.Injective τ`), the fundamental ownership laws (1)–(3)
  (`IsValidOwnership`), and public certifiability $PC(Agent, \tau(Owns(a, \alpha, t)))$.
- Blockchain data structures: standard financial transactions `StdTx` ($Tx(b, s, c, t)$),
  tokenized ownership records `OwnershipToken` ($\tau(Owns(a, \alpha, t))$), blocks `Block`
  (`.mint`, `.tx`, `.deposit`, `.reward`, `.withdrawal`, `.txO`, `.txOr`), header token extraction
  `Block.token?`, and chains `Blockchain` with `appendBlock`.
- Ledger queries: chronological owner search $as(\alpha)$ (`\label{eq.search}`, `bcOwnerHistory`),
  current ownership `bcOwns` / `bcOwnsBool`, existing assets `bcExistingAssets`, asset originator
  `bcOriginator?`, token encoding consistency `ValidBlockchainTokens`, and financial balance
  `bcBalance` incorporating deposits, block rewards, and withdrawals.
- Guarded operations and execution traces: `mintOp`, `mintAttempt`, `depositOp`, `rewardOp`,
  `withdrawalOp`, `txOp`, `txOOp`, `txOrOp`, `BlockchainAction`, `BaseAction`, `RoyaltyAction`,
  `traceBlockchain`, `traceBaseBlockchain`, and `traceRoyaltyBlockchain`.

## Main declarations

- `Papers.arxiv_2310_14600.SatisfiesNFTSpec`,
  `Papers.arxiv_2310_14600.mem_knowsVal_owns_of_satisfiesNFTSpec`:
  Definition 3 and epistemic deduction that every agent knows ownership values.
- `Papers.arxiv_2310_14600.StdTx`, `Papers.arxiv_2310_14600.OwnershipToken`,
  `Papers.arxiv_2310_14600.Block`, `Papers.arxiv_2310_14600.Blockchain`,
  `Papers.arxiv_2310_14600.appendBlock`: blockchain ledger carriers.
- `Papers.arxiv_2310_14600.bcOwnerHistory`, `Papers.arxiv_2310_14600.bcOwns`,
  `Papers.arxiv_2310_14600.bcOwnsBool`, `Papers.arxiv_2310_14600.bcExistingAssets`,
  `Papers.arxiv_2310_14600.bcOriginator?`, `Papers.arxiv_2310_14600.bcBalance`,
  `Papers.arxiv_2310_14600.ValidBlockchainTokens`: ledger search and balance functions.
- `Papers.arxiv_2310_14600.mintOp`, `Papers.arxiv_2310_14600.mintAttempt`,
  `Papers.arxiv_2310_14600.depositOp`, `Papers.arxiv_2310_14600.rewardOp`,
  `Papers.arxiv_2310_14600.withdrawalOp`, `Papers.arxiv_2310_14600.txOp`,
  `Papers.arxiv_2310_14600.txOOp`, `Papers.arxiv_2310_14600.txOrOp`: guarded operations.
- `Papers.arxiv_2310_14600.BlockchainAction`, `Papers.arxiv_2310_14600.BaseAction`,
  `Papers.arxiv_2310_14600.RoyaltyAction`, `Papers.arxiv_2310_14600.traceBlockchain`,
  `Papers.arxiv_2310_14600.traceBaseBlockchain`,
  `Papers.arxiv_2310_14600.traceRoyaltyBlockchain`: blockchain traces.

## Source correspondence

- `NFT3.tex` (Definition 3 `\label{def.nft}`, lines 446–485):
  `SatisfiesNFTSpec`, `mem_knowsVal_token_owns_iff`, `mem_knowsVal_owns_of_satisfiesNFTSpec`,
  `mem_publiclyCertified_owns_of_satisfiesNFTSpec`.
- `NFT3.tex` (`\label{sec.impl}`–`\label{sec.royal}`,
  lines 573–688, 716–724, 781–798):
  `StdTx`, `OwnershipToken`, `Block`, `Blockchain`, `appendBlock`, `bcOwnerHistory`, `bcOwns`,
  `bcOwnsBool`, `bcExistingAssets`, `bcOriginator?`, `bcBalance`, `mintPrecond`, `mintOp`,
  `mintAttempt`, `depositOp`, `rewardOp`, `withdrawalPrecond`, `withdrawalOp`, `txPrecond`, `txOp`,
  `txOPrecond`, `txOOp`, `txOrOp`, `BaseAction`, `RoyaltyAction`, `traceBaseBlockchain`,
  `traceRoyaltyBlockchain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14600

universe u v w

variable {Agent : Type u} {Asset : Type v} {W : Type w}

/-! ### Definition 3: Specification $\mathcal{N}$ -/

/-- Definition 3 (`\label{def.nft}`, Specification $\mathcal{N}$, Section 3, lines 448–474):
Given a multi-agent epistemic Kripke frame `R : Agent → SetRel W W`, a world-indexed temporal set
of existing assets `existingAssets : W → ℕ → Set Asset`, a Boolean-valued ownership function
`owns : W → Agent → Asset → ℕ → Bool` (Definition 1), and a token function
`τ : Agent × Asset × ℕ × Bool → Bitstring`, world $w \in W$ satisfies property $\mathcal{N}$
(`SatisfiesNFTSpec`) if:
1. $\tau$ is injective (`Function.Injective τ`),
2. the ownership relation at $w$ satisfies the fundamental ownership laws (1)–(3)
   (`IsValidOwnership`), and
3. for every agent $a \in Agent$, asset $\alpha \in Asset$, and time $t \in \mathbb{N}$, the
   tokenized ownership statement $\tau(Owns(a, \alpha, t))$ is publicly certified amongst all
   agents: $PC(Agent, \tau(Owns(a, \alpha, t)))$. -/
def SatisfiesNFTSpec (R : Agent → SetRel W W) (existingAssets : W → ℕ → Set Asset)
    (owns : W → Agent → Asset → ℕ → Bool)
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (w : W) : Prop :=
  Function.Injective τ ∧
    IsValidOwnership (existingAssets w) (fun a α t ↦ owns w a α t = true) ∧
    ∀ (a : Agent) (α : Asset) (t : ℕ),
      w ∈ publiclyCertifiedVal R Set.univ (fun w' ↦ τ (a, α, t, owns w' a α t))

/-- Definitional expansion of `SatisfiesNFTSpec`. -/
theorem satisfiesNFTSpec_def (R : Agent → SetRel W W) (existingAssets : W → ℕ → Set Asset)
    (owns : W → Agent → Asset → ℕ → Bool)
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (w : W) :
    SatisfiesNFTSpec R existingAssets owns τ w =
      (Function.Injective τ ∧
        IsValidOwnership (existingAssets w) (fun a α t ↦ owns w a α t = true) ∧
        ∀ (a : Agent) (α : Asset) (t : ℕ),
          w ∈ publiclyCertifiedVal R Set.univ (fun w' ↦ τ (a, α, t, owns w' a α t))) := by
  unfold SatisfiesNFTSpec
  rfl

/-- Unfolding characterization of `SatisfiesNFTSpec`. -/
@[simp]
theorem satisfiesNFTSpec_iff {R : Agent → SetRel W W} {existingAssets : W → ℕ → Set Asset}
    {owns : W → Agent → Asset → ℕ → Bool}
    {τ : Agent × Asset × ℕ × Bool → Bitstring} {w : W} :
    SatisfiesNFTSpec R existingAssets owns τ w ↔
      Function.Injective τ ∧
        IsValidOwnership (existingAssets w) (fun a α t ↦ owns w a α t = true) ∧
        ∀ (a : Agent) (α : Asset) (t : ℕ),
          w ∈ publiclyCertifiedVal R Set.univ (fun w' ↦ τ (a, α, t, owns w' a α t)) := Iff.rfl

/-- Injectivity of $\tau$ extracted from `SatisfiesNFTSpec`. -/
theorem SatisfiesNFTSpec.injective {R : Agent → SetRel W W}
    {existingAssets : W → ℕ → Set Asset} {owns : W → Agent → Asset → ℕ → Bool}
    {τ : Agent × Asset × ℕ × Bool → Bitstring} {w : W}
    (hSpec : SatisfiesNFTSpec R existingAssets owns τ w) : Function.Injective τ :=
  hSpec.1

/-- Laws (1)–(3) (`IsValidOwnership`) extracted from `SatisfiesNFTSpec`. -/
theorem SatisfiesNFTSpec.isValidOwnership {R : Agent → SetRel W W}
    {existingAssets : W → ℕ → Set Asset} {owns : W → Agent → Asset → ℕ → Bool}
    {τ : Agent × Asset × ℕ × Bool → Bitstring} {w : W}
    (hSpec : SatisfiesNFTSpec R existingAssets owns τ w) :
    IsValidOwnership (existingAssets w) (fun a α t ↦ owns w a α t = true) :=
  hSpec.2.1

/-- Section 3 (lines 480–482): for an injective token function $\tau$, agent $x$ knows the
tokenized ownership statement $\tau(Owns(a, \alpha, t))$ if and only if $x$ knows the Boolean
ownership value $Owns(a, \alpha, t)$. -/
theorem mem_knowsVal_token_owns_iff (R : Agent → SetRel W W)
    (owns : W → Agent → Asset → ℕ → Bool)
    {τ : Agent × Asset × ℕ × Bool → Bitstring} (hτ : Function.Injective τ)
    (x a : Agent) (α : Asset) (t : ℕ) (w : W) :
    w ∈ knowsVal R x (fun w' ↦ τ (a, α, t, owns w' a α t)) ↔
      w ∈ knowsVal R x (fun w' ↦ owns w' a α t) := by
  have hInj : Function.Injective (fun b : Bool ↦ τ (a, α, t, b)) :=
    fun _ _ h ↦ congrArg (fun p ↦ p.2.2.2) (hτ h)
  exact mem_knowsVal_token_iff hInj R x (fun w' ↦ owns w' a α t) w

/-- Section 3 (lines 483–485): by the laws of epistemic logic, Property $\mathcal{N}$
(`SatisfiesNFTSpec`) implies that every agent $x \in Agent$ knows the value of $Owns(a, \alpha, t)$
at any time $t$. -/
theorem mem_knowsVal_owns_of_satisfiesNFTSpec {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {existingAssets : W → ℕ → Set Asset} {owns : W → Agent → Asset → ℕ → Bool}
    {τ : Agent × Asset × ℕ × Bool → Bitstring} {w : W}
    (hSpec : SatisfiesNFTSpec R existingAssets owns τ w)
    (x a : Agent) (α : Asset) (t : ℕ) :
    w ∈ knowsVal R x (fun w' ↦ owns w' a α t) := by
  rw [← mem_knowsVal_token_owns_iff R owns hSpec.injective x a α t w]
  exact mem_knowsVal_of_mem_publiclyCertifiedVal (hSpec.2.2 a α t) (Set.mem_univ x)

/-- Under Property $\mathcal{N}$ (`SatisfiesNFTSpec`) and reflexive accessibility, for any
$(a, \alpha, t)$, the actual ownership truth value `{w' | owns w' a α t = owns w a α t}` is
publicly certified across the population `Set.univ`. -/
theorem mem_publiclyCertified_owns_of_satisfiesNFTSpec {R : Agent → SetRel W W}
    [∀ x, (R x).IsRefl] {existingAssets : W → ℕ → Set Asset}
    {owns : W → Agent → Asset → ℕ → Bool} {τ : Agent × Asset × ℕ × Bool → Bitstring} {w : W}
    (hSpec : SatisfiesNFTSpec R existingAssets owns τ w) (a : Agent) (α : Asset) (t : ℕ) :
    w ∈ publiclyCertified R Set.univ {w' : W | owns w' a α t = owns w a α t} := by
  have hInj : Function.Injective (fun b : Bool ↦ τ (a, α, t, b)) :=
    fun _ _ h ↦ congrArg (fun p ↦ p.2.2.2) (hSpec.injective h)
  have hPCBool : w ∈ publiclyCertifiedVal R Set.univ (fun w' ↦ owns w' a α t) := by
    rw [← publiclyCertifiedVal_comp_of_injective hInj R Set.univ]
    exact hSpec.2.2 a α t
  exact mem_publiclyCertified_eq_of_mem_publiclyCertifiedVal hPCBool

/-! ### Section 4: Blockchain Data Structures -/

/-- A standard financial transaction $Tx(b, s, c, t)$ on the blockchain involving buyer
`buyer : Agent`, seller `seller : Agent`, cost `cost : ℝ`, and timestamp `time : ℕ`
(Subsection 4.2 `\label{sec.tx}`, lines 634–636). -/
@[ext]
structure StdTx (Agent : Type u) where
  /-- Buyer $b \in Agent$. -/
  buyer : Agent
  /-- Seller $s \in Agent$. -/
  seller : Agent
  /-- Transaction cost $c \in \mathbb{R}$. -/
  cost : ℝ
  /-- Transaction timestamp $t \in \mathbb{T}$. -/
  time : ℕ

/-- An ownership token $\tau(Owns(a, \alpha, t))$ included in a blockchain block, recording the new
owner `owner : Agent`, the asset `asset : Asset`, the inclusion time `time : ℕ`, and the encoded
token bitstring `encoded : Bitstring` (Section 4, lines 593–595, 612–614). -/
@[ext]
structure OwnershipToken (Agent : Type u) (Asset : Type v) where
  /-- Agent $a \in Agent$ recorded as owning the asset. -/
  owner : Agent
  /-- Asset $\alpha \in Asset$ whose ownership is recorded. -/
  asset : Asset
  /-- Timestamp $t \in \mathbb{T}$ of token inclusion in the blockchain. -/
  time : ℕ
  /-- Bitstring $\tau(Owns(a, \alpha, t)) \in \mathbb{B}^*$ produced by the token function. -/
  encoded : Bitstring

/-- Smart constructor building an `OwnershipToken` from a token function
`τ : Agent × Asset × ℕ × Bool → Bitstring`. -/
def mkOwnershipToken (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (a : Agent) (α : Asset) (t : ℕ) : OwnershipToken Agent Asset :=
  ⟨a, α, t, τ (a, α, t, true)⟩

/-- Definitional expansion of `mkOwnershipToken`. -/
theorem mkOwnershipToken_def (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (a : Agent) (α : Asset) (t : ℕ) :
    mkOwnershipToken τ a α t = ⟨a, α, t, τ (a, α, t, true)⟩ := by
  unfold mkOwnershipToken
  rfl

/-- Owner projection of `mkOwnershipToken`. -/
@[simp]
theorem mkOwnershipToken_owner (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (a : Agent) (α : Asset) (t : ℕ) :
    (mkOwnershipToken τ a α t).owner = a := by
  rw [mkOwnershipToken_def]

/-- Asset projection of `mkOwnershipToken`. -/
@[simp]
theorem mkOwnershipToken_asset (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (a : Agent) (α : Asset) (t : ℕ) :
    (mkOwnershipToken τ a α t).asset = α := by
  rw [mkOwnershipToken_def]

/-- Time projection of `mkOwnershipToken`. -/
@[simp]
theorem mkOwnershipToken_time (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (a : Agent) (α : Asset) (t : ℕ) :
    (mkOwnershipToken τ a α t).time = t := by
  rw [mkOwnershipToken_def]

/-- Encoded bitstring projection of `mkOwnershipToken`. -/
@[simp]
theorem mkOwnershipToken_encoded (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (a : Agent) (α : Asset) (t : ℕ) :
    (mkOwnershipToken τ a α t).encoded = τ (a, α, t, true) := by
  rw [mkOwnershipToken_def]

/-- A block in the blockchain $bc$ (Section 4, lines 573–578, 649–650, 677–683, 790–797):
contains either a `mint` ownership token, a standard financial transaction `tx`, a `deposit` or
block-creation `reward` (treated as sales), a `withdrawal` (treated as a purchase), a
change-of-ownership token concatenated with a standard transaction `txO`, or a royalties-enabled
change-of-ownership token concatenated with seller and originator-royalty transactions `txOr`. -/
inductive Block (Agent : Type u) (Asset : Type v)
  /-- Block produced by `Mint(orig, α, t + 1)` containing an ownership token. -/
  | mint (tok : OwnershipToken Agent Asset) : Block Agent Asset
  /-- Block produced by `Tx(b, s, c, t)` containing a single standard transaction. -/
  | tx (stx : StdTx Agent) : Block Agent Asset
  /-- Deposit into `user`'s ledger balance, treated as a sale (Subsection 4.2, lines 649–650). -/
  | deposit (user : Agent) (amount : ℝ) (time : ℕ) : Block Agent Asset
  /-- Block-addition reward credited to `miner`, treated as a sale (lines 649–650). -/
  | reward (miner : Agent) (amount : ℝ) (time : ℕ) : Block Agent Asset
  /-- Withdrawal from `user`'s ledger balance, treated as a purchase (lines 649–650). -/
  | withdrawal (user : Agent) (amount : ℝ) (time : ℕ) : Block Agent Asset
  /-- Block produced by `TxO(old, new, α, c, t)` containing an ownership token concatenated with
  the sale transaction `Tx(new, old, c, t + 1)`. -/
  | txO (tok : OwnershipToken Agent Asset) (stx : StdTx Agent) : Block Agent Asset
  /-- Block produced by `TxOr(old, new, α, c, %c, t)` containing an ownership token concatenated
  with the seller transaction `Tx(new, old, c - %c, t + 1)` and royalty transaction
  `Tx(new, orig, %c, t + 1)`. -/
  | txOr (tok : OwnershipToken Agent Asset) (txSeller txRoyalty : StdTx Agent) :
      Block Agent Asset

/-- Header-level ownership token extraction from a block (Subsection 4.3, lines 681–683:
"for ownership only those blocks involving tokens need be checked, information which may be
included in the block header"). -/
def Block.token? : Block Agent Asset → Option (OwnershipToken Agent Asset)
  | .mint tok => some tok
  | .tx _ => none
  | .deposit _ _ _ => none
  | .reward _ _ _ => none
  | .withdrawal _ _ _ => none
  | .txO tok _ => some tok
  | .txOr tok _ _ => some tok

/-- `Block.token?` on a `mint` block. -/
@[simp]
theorem Block.token?_mint (tok : OwnershipToken Agent Asset) :
    (Block.mint tok).token? = some tok := by
  unfold Block.token?
  rfl

/-- `Block.token?` on a standalone `tx` block. -/
@[simp]
theorem Block.token?_tx (stx : StdTx Agent) :
    (Block.tx stx : Block Agent Asset).token? = none := by
  unfold Block.token?
  rfl

/-- `Block.token?` on a `deposit` block. -/
@[simp]
theorem Block.token?_deposit (user : Agent) (amount : ℝ) (time : ℕ) :
    (Block.deposit user amount time : Block Agent Asset).token? = none := by
  unfold Block.token?
  rfl

/-- `Block.token?` on a `reward` block. -/
@[simp]
theorem Block.token?_reward (miner : Agent) (amount : ℝ) (time : ℕ) :
    (Block.reward miner amount time : Block Agent Asset).token? = none := by
  unfold Block.token?
  rfl

/-- `Block.token?` on a `withdrawal` block. -/
@[simp]
theorem Block.token?_withdrawal (user : Agent) (amount : ℝ) (time : ℕ) :
    (Block.withdrawal user amount time : Block Agent Asset).token? = none := by
  unfold Block.token?
  rfl

/-- `Block.token?` on a `txO` block. -/
@[simp]
theorem Block.token?_txO (tok : OwnershipToken Agent Asset) (stx : StdTx Agent) :
    (Block.txO tok stx).token? = some tok := by
  unfold Block.token?
  rfl

/-- `Block.token?` on a `txOr` block. -/
@[simp]
theorem Block.token?_txOr (tok : OwnershipToken Agent Asset)
    (txSeller txRoyalty : StdTx Agent) :
    (Block.txOr tok txSeller txRoyalty).token? = some tok := by
  unfold Block.token?
  rfl

/-- List of `StdTx` entries contained in a block (Subsection 4.3, lines 677–680). -/
def Block.stdTxs : Block Agent Asset → List (StdTx Agent)
  | .mint _ => []
  | .tx stx => [stx]
  | .deposit _ _ _ => []
  | .reward _ _ _ => []
  | .withdrawal _ _ _ => []
  | .txO _ stx => [stx]
  | .txOr _ txSeller txRoyalty => [txSeller, txRoyalty]

/-- Definitional expansion of `Block.stdTxs` across constructors. -/
@[simp]
theorem Block.stdTxs_mint (tok : OwnershipToken Agent Asset) :
    (Block.mint tok).stdTxs = [] := by
  unfold Block.stdTxs; rfl

/-- `Block.stdTxs` on a `tx` block. -/
@[simp]
theorem Block.stdTxs_tx (stx : StdTx Agent) :
    (Block.tx stx : Block Agent Asset).stdTxs = [stx] := by
  unfold Block.stdTxs; rfl

/-- `Block.stdTxs` on a `deposit` block. -/
@[simp]
theorem Block.stdTxs_deposit (user : Agent) (amount : ℝ) (time : ℕ) :
    (Block.deposit user amount time : Block Agent Asset).stdTxs = [] := by
  unfold Block.stdTxs; rfl

/-- `Block.stdTxs` on a `reward` block. -/
@[simp]
theorem Block.stdTxs_reward (miner : Agent) (amount : ℝ) (time : ℕ) :
    (Block.reward miner amount time : Block Agent Asset).stdTxs = [] := by
  unfold Block.stdTxs; rfl

/-- `Block.stdTxs` on a `withdrawal` block. -/
@[simp]
theorem Block.stdTxs_withdrawal (user : Agent) (amount : ℝ) (time : ℕ) :
    (Block.withdrawal user amount time : Block Agent Asset).stdTxs = [] := by
  unfold Block.stdTxs; rfl

/-- `Block.stdTxs` on a `txO` block. -/
@[simp]
theorem Block.stdTxs_txO (tok : OwnershipToken Agent Asset) (stx : StdTx Agent) :
    (Block.txO tok stx).stdTxs = [stx] := by
  unfold Block.stdTxs; rfl

/-- `Block.stdTxs` on a `txOr` block. -/
@[simp]
theorem Block.stdTxs_txOr (tok : OwnershipToken Agent Asset)
    (txSeller txRoyalty : StdTx Agent) :
    (Block.txOr tok txSeller txRoyalty).stdTxs = [txSeller, txRoyalty] := by
  unfold Block.stdTxs; rfl

/-- Sale amounts (seller proceeds, deposits, and block rewards) credited to user `u` by a single
block (Subsection 4.2, lines 643–650). -/
def Block.creditList [DecidableEq Agent] (u : Agent) : Block Agent Asset → List ℝ
  | .mint _ => []
  | .tx stx => if stx.seller = u then [stx.cost] else []
  | .deposit a amt _ => if a = u then [amt] else []
  | .reward a amt _ => if a = u then [amt] else []
  | .withdrawal _ _ _ => []
  | .txO _ stx => if stx.seller = u then [stx.cost] else []
  | .txOr _ tx₁ tx₂ =>
    (if tx₁.seller = u then [tx₁.cost] else []) ++ (if tx₂.seller = u then [tx₂.cost] else [])

/-- `Block.creditList` on `mint`. -/
@[simp]
theorem Block.creditList_mint [DecidableEq Agent] (u : Agent)
    (tok : OwnershipToken Agent Asset) :
    (Block.mint tok).creditList u = [] := by
  unfold Block.creditList; rfl

/-- `Block.creditList` on `tx`. -/
@[simp]
theorem Block.creditList_tx [DecidableEq Agent] (u : Agent) (stx : StdTx Agent) :
    (Block.tx stx : Block Agent Asset).creditList u =
      if stx.seller = u then [stx.cost] else [] := by
  unfold Block.creditList; rfl

/-- `Block.creditList` on `deposit`. -/
@[simp]
theorem Block.creditList_deposit [DecidableEq Agent] (u a : Agent) (amt : ℝ) (t : ℕ) :
    (Block.deposit a amt t : Block Agent Asset).creditList u =
      if a = u then [amt] else [] := by
  unfold Block.creditList; rfl

/-- `Block.creditList` on `reward`. -/
@[simp]
theorem Block.creditList_reward [DecidableEq Agent] (u a : Agent) (amt : ℝ) (t : ℕ) :
    (Block.reward a amt t : Block Agent Asset).creditList u =
      if a = u then [amt] else [] := by
  unfold Block.creditList; rfl

/-- `Block.creditList` on `withdrawal`. -/
@[simp]
theorem Block.creditList_withdrawal [DecidableEq Agent] (u a : Agent) (amt : ℝ) (t : ℕ) :
    (Block.withdrawal a amt t : Block Agent Asset).creditList u = [] := by
  unfold Block.creditList; rfl

/-- `Block.creditList` on `txO`. -/
@[simp]
theorem Block.creditList_txO [DecidableEq Agent] (u : Agent) (tok : OwnershipToken Agent Asset)
    (stx : StdTx Agent) :
    (Block.txO tok stx).creditList u = if stx.seller = u then [stx.cost] else [] := by
  unfold Block.creditList; rfl

/-- `Block.creditList` on `txOr`. -/
@[simp]
theorem Block.creditList_txOr [DecidableEq Agent] (u : Agent) (tok : OwnershipToken Agent Asset)
    (tx₁ tx₂ : StdTx Agent) :
    (Block.txOr tok tx₁ tx₂).creditList u =
      (if tx₁.seller = u then [tx₁.cost] else []) ++
        (if tx₂.seller = u then [tx₂.cost] else []) := by
  unfold Block.creditList; rfl

/-- Purchase amounts (buyer outlays and withdrawals) debited from user `u` by a single block
(Subsection 4.2, lines 643–650). -/
def Block.debitList [DecidableEq Agent] (u : Agent) : Block Agent Asset → List ℝ
  | .mint _ => []
  | .tx stx => if stx.buyer = u then [stx.cost] else []
  | .deposit _ _ _ => []
  | .reward _ _ _ => []
  | .withdrawal a amt _ => if a = u then [amt] else []
  | .txO _ stx => if stx.buyer = u then [stx.cost] else []
  | .txOr _ tx₁ tx₂ =>
    (if tx₁.buyer = u then [tx₁.cost] else []) ++ (if tx₂.buyer = u then [tx₂.cost] else [])

/-- `Block.debitList` on `mint`. -/
@[simp]
theorem Block.debitList_mint [DecidableEq Agent] (u : Agent)
    (tok : OwnershipToken Agent Asset) :
    (Block.mint tok).debitList u = [] := by
  unfold Block.debitList; rfl

/-- `Block.debitList` on `tx`. -/
@[simp]
theorem Block.debitList_tx [DecidableEq Agent] (u : Agent) (stx : StdTx Agent) :
    (Block.tx stx : Block Agent Asset).debitList u =
      if stx.buyer = u then [stx.cost] else [] := by
  unfold Block.debitList; rfl

/-- `Block.debitList` on `deposit`. -/
@[simp]
theorem Block.debitList_deposit [DecidableEq Agent] (u a : Agent) (amt : ℝ) (t : ℕ) :
    (Block.deposit a amt t : Block Agent Asset).debitList u = [] := by
  unfold Block.debitList; rfl

/-- `Block.debitList` on `reward`. -/
@[simp]
theorem Block.debitList_reward [DecidableEq Agent] (u a : Agent) (amt : ℝ) (t : ℕ) :
    (Block.reward a amt t : Block Agent Asset).debitList u = [] := by
  unfold Block.debitList; rfl

/-- `Block.debitList` on `withdrawal`. -/
@[simp]
theorem Block.debitList_withdrawal [DecidableEq Agent] (u a : Agent) (amt : ℝ) (t : ℕ) :
    (Block.withdrawal a amt t : Block Agent Asset).debitList u =
      if a = u then [amt] else [] := by
  unfold Block.debitList; rfl

/-- `Block.debitList` on `txO`. -/
@[simp]
theorem Block.debitList_txO [DecidableEq Agent] (u : Agent) (tok : OwnershipToken Agent Asset)
    (stx : StdTx Agent) :
    (Block.txO tok stx).debitList u = if stx.buyer = u then [stx.cost] else [] := by
  unfold Block.debitList; rfl

/-- `Block.debitList` on `txOr`. -/
@[simp]
theorem Block.debitList_txOr [DecidableEq Agent] (u : Agent) (tok : OwnershipToken Agent Asset)
    (tx₁ tx₂ : StdTx Agent) :
    (Block.txOr tok tx₁ tx₂).debitList u =
      (if tx₁.buyer = u then [tx₁.cost] else []) ++
        (if tx₂.buyer = u then [tx₂.cost] else []) := by
  unfold Block.debitList; rfl

/-- A blockchain $bc$ is a chronological list of blocks from genesis to the latest appended block.
-/
abbrev Blockchain (Agent : Type u) (Asset : Type v) : Type (max u v) :=
  List (Block Agent Asset)

/-- The operation $Append(b, bc)$ appending block $b$ to the end of blockchain $bc$
(Subsection 4.1, lines 626–627). -/
def appendBlock (b : Block Agent Asset) (bc : Blockchain Agent Asset) :
    Blockchain Agent Asset :=
  bc ++ [b]

/-- Definitional expansion of `appendBlock`. -/
theorem appendBlock_def (b : Block Agent Asset) (bc : Blockchain Agent Asset) :
    appendBlock b bc = bc ++ [b] := by
  unfold appendBlock
  rfl

/-- The height (number of blocks `#bc`) of `appendBlock b bc` increases by $1$. -/
@[simp]
theorem length_appendBlock (b : Block Agent Asset) (bc : Blockchain Agent Asset) :
    (appendBlock b bc).length = bc.length + 1 := by
  simp [appendBlock_def]

/-! ### Search Function $as(\alpha)$, Ownership, and Financial Balance -/

/-- Chronological owner search function $as(\alpha) := [a : Agent \mid \tau[Owns(a, \alpha)]
\text{ in } bc]$ (Subsection 4.4, Display `\label{eq.search}`, lines 716–722), returning the
list of owners of asset $\alpha$ ordered chronologically in the same way as $bc$. -/
def bcOwnerHistory [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    List Agent :=
  (bc.filterMap Block.token?).filterMap
    (fun tok ↦ if tok.asset = α then some tok.owner else none)

/-- Definitional expansion of `bcOwnerHistory`. -/
theorem bcOwnerHistory_def [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    bcOwnerHistory bc α =
      (bc.filterMap Block.token?).filterMap
        (fun tok ↦ if tok.asset = α then some tok.owner else none) := by
  unfold bcOwnerHistory
  rfl

/-- At genesis $bc = []$, the owner history $as(\alpha)$ of every asset $\alpha$ is empty. -/
@[simp]
theorem bcOwnerHistory_nil [DecidableEq Asset] (α : Asset) :
    bcOwnerHistory ([] : Blockchain Agent Asset) α = [] := by
  rw [bcOwnerHistory_def]
  rfl

/-- `bcOwnerHistory` distributes over blockchain concatenation `bc₁ ++ bc₂`. -/
@[simp]
theorem bcOwnerHistory_append [DecidableEq Asset] (bc₁ bc₂ : Blockchain Agent Asset)
    (α : Asset) :
    bcOwnerHistory (bc₁ ++ bc₂) α = bcOwnerHistory bc₁ α ++ bcOwnerHistory bc₂ α := by
  simp [bcOwnerHistory_def, List.filterMap_append]

/-- Appending any block $b$ extends $as(\alpha)$ by a suffix, so `bcOwnerHistory bc α` is always a
prefix of `bcOwnerHistory (appendBlock b bc) α` (Law (6) `\label{eq.inccc}`). -/
theorem bcOwnerHistory_isPrefix_appendBlock [DecidableEq Asset] (b : Block Agent Asset)
    (bc : Blockchain Agent Asset) (α : Asset) :
    bcOwnerHistory bc α <+: bcOwnerHistory (appendBlock b bc) α := by
  rw [appendBlock_def, bcOwnerHistory_append]
  exact List.prefix_append _ _

/-- Current owner of asset $\alpha$ on blockchain $bc$, given by the most recent entry of the
chronological owner list $as(\alpha)$ (`(bcOwnerHistory bc α).getLast?`). -/
def bcCurrentOwner? [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    Option Agent :=
  (bcOwnerHistory bc α).getLast?

/-- Definitional expansion of `bcCurrentOwner?`. -/
theorem bcCurrentOwner?_def [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    bcCurrentOwner? bc α = (bcOwnerHistory bc α).getLast? := by
  unfold bcCurrentOwner?
  rfl

/-- Ownership predicate $Owns(a, \alpha)$ induced by blockchain $bc$ via `\label{eq.search}`:
agent $a$ owns asset $\alpha$ on $bc$ iff $a$ is the last (most recent) owner in $as(\alpha)$. -/
def bcOwns [DecidableEq Asset] (bc : Blockchain Agent Asset) (a : Agent) (α : Asset) : Prop :=
  (bcOwnerHistory bc α).getLast? = some a

/-- Definitional expansion of `bcOwns`. -/
theorem bcOwns_def [DecidableEq Asset] (bc : Blockchain Agent Asset) (a : Agent) (α : Asset) :
    bcOwns bc a α = ((bcOwnerHistory bc α).getLast? = some a) := by
  unfold bcOwns
  rfl

/-- Unfolding characterization of `bcOwns`. -/
@[simp]
theorem bcOwns_iff [DecidableEq Asset] {bc : Blockchain Agent Asset} {a : Agent} {α : Asset} :
    bcOwns bc a α ↔ (bcOwnerHistory bc α).getLast? = some a := Iff.rfl

/-- At genesis $bc = []$, no agent owns any asset (`Owns = ∅`, Theorem 1 proof, line 730). -/
theorem not_bcOwns_nil [DecidableEq Asset] (a : Agent) (α : Asset) :
    ¬ bcOwns ([] : Blockchain Agent Asset) a α := by
  simp [bcOwns]

/-- Decidable Boolean ownership function $Owns : Agent \times Asset \to \mathbb{B}$ on blockchain
$bc$ (Definition 1 `\label{def.owns}` and Theorem 1 proof lines 723–724). -/
def bcOwnsBool [DecidableEq Agent] [DecidableEq Asset] (bc : Blockchain Agent Asset)
    (a : Agent) (α : Asset) : Bool :=
  (bcOwnerHistory bc α).getLast? == some a

/-- Definitional expansion of `bcOwnsBool`. -/
theorem bcOwnsBool_def [DecidableEq Agent] [DecidableEq Asset] (bc : Blockchain Agent Asset)
    (a : Agent) (α : Asset) :
    bcOwnsBool bc a α = ((bcOwnerHistory bc α).getLast? == some a) := by
  unfold bcOwnsBool
  rfl

/-- `bcOwnsBool bc a α = true` if and only if `bcOwns bc a α`. -/
@[simp]
theorem bcOwnsBool_eq_true_iff [DecidableEq Agent] [DecidableEq Asset]
    {bc : Blockchain Agent Asset} {a : Agent} {α : Asset} :
    bcOwnsBool bc a α = true ↔ bcOwns bc a α := by
  simp [bcOwnsBool_def, bcOwns]

/-- The set $Asset_{\exists}$ of existing assets on blockchain $bc$, consisting of all assets with a
nonempty owner history $as(\alpha) \ne []$. -/
def bcExistingAssets [DecidableEq Asset] (bc : Blockchain Agent Asset) : Set Asset :=
  {α : Asset | bcOwnerHistory bc α ≠ []}

/-- Definitional expansion of `bcExistingAssets`. -/
theorem bcExistingAssets_def [DecidableEq Asset] (bc : Blockchain Agent Asset) :
    bcExistingAssets bc = {α : Asset | bcOwnerHistory bc α ≠ []} := by
  unfold bcExistingAssets
  rfl

/-- Membership characterization for `bcExistingAssets`. -/
@[simp]
theorem mem_bcExistingAssets_iff [DecidableEq Asset] {bc : Blockchain Agent Asset} {α : Asset} :
    α ∈ bcExistingAssets bc ↔ bcOwnerHistory bc α ≠ [] := Iff.rfl

/-- At genesis $bc = []$, the set of existing assets is empty. -/
@[simp]
theorem bcExistingAssets_nil [DecidableEq Asset] :
    bcExistingAssets ([] : Blockchain Agent Asset) = ∅ := by
  ext α
  simp

/-- The originator of asset $\alpha$ on blockchain $bc$, identified as the first element of the
chronological owner list $as(\alpha)$ in `\label{eq.search}` (Subsection 4.5, lines 782–785). -/
def bcOriginator? [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    Option Agent :=
  (bcOwnerHistory bc α).head?

/-- Definitional expansion of `bcOriginator?`. -/
theorem bcOriginator?_def [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    bcOriginator? bc α = (bcOwnerHistory bc α).head? := by
  unfold bcOriginator?
  rfl

/-- Invariant asserting that every ownership token embedded in `bc` carries the exact encoded
bitstring `τ (tok.owner, tok.asset, tok.time, true)`. -/
def ValidBlockchainTokens (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) : Prop :=
  ∀ b ∈ bc, ∀ tok, b.token? = some tok → tok.encoded = τ (tok.owner, tok.asset, tok.time, true)

/-- Definitional expansion of `ValidBlockchainTokens`. -/
theorem validBlockchainTokens_def (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) :
    ValidBlockchainTokens τ bc =
      (∀ b ∈ bc, ∀ tok, b.token? = some tok →
        tok.encoded = τ (tok.owner, tok.asset, tok.time, true)) := by
  unfold ValidBlockchainTokens
  rfl

/-- Unfolding characterization of `ValidBlockchainTokens`. -/
@[simp]
theorem validBlockchainTokens_iff {τ : Agent × Asset × ℕ × Bool → Bitstring}
    {bc : Blockchain Agent Asset} :
    ValidBlockchainTokens τ bc ↔
      ∀ b ∈ bc, ∀ tok, b.token? = some tok →
        tok.encoded = τ (tok.owner, tok.asset, tok.time, true) := Iff.rfl

/-- All standard financial transactions `StdTx` recorded across all blocks of $bc$. -/
def bcAllStdTxs (bc : Blockchain Agent Asset) : List (StdTx Agent) :=
  bc.flatMap Block.stdTxs

/-- Definitional expansion of `bcAllStdTxs`. -/
theorem bcAllStdTxs_def (bc : Blockchain Agent Asset) :
    bcAllStdTxs bc = bc.flatMap Block.stdTxs := by
  unfold bcAllStdTxs
  rfl

/-- `bcAllStdTxs` distributes over blockchain concatenation. -/
@[simp]
theorem bcAllStdTxs_append (bc₁ bc₂ : Blockchain Agent Asset) :
    bcAllStdTxs (bc₁ ++ bc₂) = bcAllStdTxs bc₁ ++ bcAllStdTxs bc₂ := by
  simp [bcAllStdTxs_def, List.flatMap_append]

/-- Total sales $\sum \{d \mid \exists b \cdot Tx(b, u, d) \text{ in } bc\}$ (including deposits and
block rewards per Subsection 4.2, lines 649–650) of user $u$ on blockchain $bc$. -/
def bcSales [DecidableEq Agent] (bc : Blockchain Agent Asset) (u : Agent) : ℝ :=
  (bc.flatMap (Block.creditList u)).sum

/-- Definitional expansion of `bcSales`. -/
theorem bcSales_def [DecidableEq Agent] (bc : Blockchain Agent Asset) (u : Agent) :
    bcSales bc u = (bc.flatMap (Block.creditList u)).sum := by
  unfold bcSales
  rfl

/-- Total purchases $\sum \{d \mid \exists s \cdot Tx(u, s, d) \text{ in } bc\}$ (including
withdrawals per Subsection 4.2, lines 649–650) of user $u$ on blockchain $bc$. -/
def bcPurchases [DecidableEq Agent] (bc : Blockchain Agent Asset) (u : Agent) : ℝ :=
  (bc.flatMap (Block.debitList u)).sum

/-- Definitional expansion of `bcPurchases`. -/
theorem bcPurchases_def [DecidableEq Agent] (bc : Blockchain Agent Asset) (u : Agent) :
    bcPurchases bc u = (bc.flatMap (Block.debitList u)).sum := by
  unfold bcPurchases
  rfl

/-- Net financial balance $balance(u)$ of user $u$ on blockchain $bc$, defined as the left-hand
side of `\label{eq.balance}` (lines 643–646, 665–666):
$\mathrm{bcSales}(bc, u) - \mathrm{bcPurchases}(bc, u)$. -/
def bcBalance [DecidableEq Agent] (bc : Blockchain Agent Asset) (u : Agent) : ℝ :=
  bcSales bc u - bcPurchases bc u

/-- Definitional expansion of `bcBalance`. -/
theorem bcBalance_def [DecidableEq Agent] (bc : Blockchain Agent Asset) (u : Agent) :
    bcBalance bc u = bcSales bc u - bcPurchases bc u := by
  unfold bcBalance
  rfl

/-- At genesis $bc = []$, every agent has balance $0$. -/
@[simp]
theorem bcBalance_nil [DecidableEq Agent] (u : Agent) :
    bcBalance ([] : Blockchain Agent Asset) u = 0 := by
  simp [bcBalance_def, bcSales_def, bcPurchases_def]

/-- `bcSales` is additive across blockchain concatenation. -/
theorem bcSales_append [DecidableEq Agent] (bc₁ bc₂ : Blockchain Agent Asset) (u : Agent) :
    bcSales (bc₁ ++ bc₂) u = bcSales bc₁ u + bcSales bc₂ u := by
  simp [bcSales_def, List.flatMap_append, List.sum_append]

/-- `bcPurchases` is additive across blockchain concatenation. -/
theorem bcPurchases_append [DecidableEq Agent] (bc₁ bc₂ : Blockchain Agent Asset) (u : Agent) :
    bcPurchases (bc₁ ++ bc₂) u = bcPurchases bc₁ u + bcPurchases bc₂ u := by
  simp [bcPurchases_def, List.flatMap_append, List.sum_append]

/-- `bcBalance` is additive across blockchain concatenation. -/
theorem bcBalance_append [DecidableEq Agent] (bc₁ bc₂ : Blockchain Agent Asset) (u : Agent) :
    bcBalance (bc₁ ++ bc₂) u = bcBalance bc₁ u + bcBalance bc₂ u := by
  simp only [bcBalance_def, bcSales_append, bcPurchases_append]
  ring

/-! ### Subsections 4.1–4.3 & 4.5: Guarded Operations $Mint$, $Tx$, $TxO$, and $TxOr$ -/

/-- Subsection 4.1 (`\label{sec.mint}`, lines 618–621): precondition for $Mint(orig, \alpha, t + 1)$
to update $bc$, requiring that $\alpha$ has never been owned on $bc$ ($as(\alpha) = []$). -/
def mintPrecond [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) : Prop :=
  bcOwnerHistory bc α = []

/-- Definitional expansion of `mintPrecond`. -/
theorem mintPrecond_def [DecidableEq Asset] (bc : Blockchain Agent Asset) (α : Asset) :
    mintPrecond bc α = (bcOwnerHistory bc α = []) := by
  unfold mintPrecond
  rfl

/-- Unfolding characterization of `mintPrecond`. -/
@[simp]
theorem mintPrecond_iff [DecidableEq Asset] {bc : Blockchain Agent Asset} {α : Asset} :
    mintPrecond bc α ↔ bcOwnerHistory bc α = [] := Iff.rfl

/-- Subsection 4.1 (`\label{sec.mint}`, lines 607–628): operation $Mint(orig, \alpha, t + 1)$.
If $\alpha$ is not already owned on $bc$, appends a block with token
$\tau(Owns(orig, \alpha, t + 1))$; otherwise leaves $bc$ unchanged. -/
def mintOp [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) :
    Blockchain Agent Asset :=
  if bcOwnerHistory bc α = [] then
    appendBlock (Block.mint (mkOwnershipToken τ orig α (t + 1))) bc
  else
    bc

/-- Definitional expansion of `mintOp`. -/
theorem mintOp_def [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) :
    mintOp τ bc orig α t =
      if bcOwnerHistory bc α = [] then
        appendBlock (Block.mint (mkOwnershipToken τ orig α (t + 1))) bc
      else
        bc := by
  unfold mintOp
  rfl

/-- Status-returning version of $Mint(orig, \alpha, t + 1)$ returning `(bc', true)` on success or
`(bc, false)` (error flag, leaving `bc` unchanged) when `mintPrecond bc α` fails (line 615). -/
def mintAttempt [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) :
    Blockchain Agent Asset × Bool :=
  if bcOwnerHistory bc α = [] then
    (appendBlock (Block.mint (mkOwnershipToken τ orig α (t + 1))) bc, true)
  else
    (bc, false)

/-- Definitional expansion of `mintAttempt`. -/
theorem mintAttempt_def [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) :
    mintAttempt τ bc orig α t =
      if bcOwnerHistory bc α = [] then
        (appendBlock (Block.mint (mkOwnershipToken τ orig α (t + 1))) bc, true)
      else
        (bc, false) := by
  unfold mintAttempt
  rfl

/-- The blockchain component of `mintAttempt` coincides with `mintOp`, while its boolean flag
tracks `mintPrecond bc α`. -/
@[simp]
theorem mintAttempt_fst [DecidableEq Asset] (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (bc : Blockchain Agent Asset) (orig : Agent) (α : Asset) (t : ℕ) :
    (mintAttempt τ bc orig α t).1 = mintOp τ bc orig α t := by
  rw [mintAttempt_def, mintOp_def]
  split_ifs <;> rfl

/-- Deposit operation (Subsection 4.2, lines 649–650): appends `Block.deposit user amount (t + 1)`
when `0 ≤ amount`, leaving `bc` unchanged otherwise. -/
noncomputable def depositOp (bc : Blockchain Agent Asset) (user : Agent)
    (amount : ℝ) (t : ℕ) : Blockchain Agent Asset := by
  classical
  exact if 0 ≤ amount then appendBlock (Block.deposit user amount (t + 1)) bc else bc

/-- When `0 ≤ amount`, `depositOp` appends `Block.deposit user amount (t + 1)`. -/
theorem depositOp_of_nonneg (bc : Blockchain Agent Asset) (user : Agent) {amount : ℝ}
    (t : ℕ) (h : 0 ≤ amount) :
    depositOp bc user amount t = appendBlock (Block.deposit user amount (t + 1)) bc := by
  classical
  unfold depositOp
  simp [h]

/-- When `¬ 0 ≤ amount`, `depositOp` leaves `bc` unchanged. -/
theorem depositOp_of_not_nonneg (bc : Blockchain Agent Asset) (user : Agent) {amount : ℝ}
    (t : ℕ) (h : ¬ 0 ≤ amount) :
    depositOp bc user amount t = bc := by
  classical
  unfold depositOp
  simp [h]

/-- Block-reward operation (Subsection 4.2, lines 649–650): appends
`Block.reward miner amount (t + 1)` when `0 ≤ amount`, leaving `bc` unchanged otherwise. -/
noncomputable def rewardOp (bc : Blockchain Agent Asset) (miner : Agent)
    (amount : ℝ) (t : ℕ) : Blockchain Agent Asset := by
  classical
  exact if 0 ≤ amount then appendBlock (Block.reward miner amount (t + 1)) bc else bc

/-- When `0 ≤ amount`, `rewardOp` appends `Block.reward miner amount (t + 1)`. -/
theorem rewardOp_of_nonneg (bc : Blockchain Agent Asset) (miner : Agent) {amount : ℝ}
    (t : ℕ) (h : 0 ≤ amount) :
    rewardOp bc miner amount t = appendBlock (Block.reward miner amount (t + 1)) bc := by
  classical
  unfold rewardOp
  simp [h]

/-- When `¬ 0 ≤ amount`, `rewardOp` leaves `bc` unchanged. -/
theorem rewardOp_of_not_nonneg (bc : Blockchain Agent Asset) (miner : Agent) {amount : ℝ}
    (t : ℕ) (h : ¬ 0 ≤ amount) :
    rewardOp bc miner amount t = bc := by
  classical
  unfold rewardOp
  simp [h]

/-- Withdrawal precondition (Subsection 4.2, lines 643–650): `0 ≤ amount` and user's balance
covers `amount`. -/
def withdrawalPrecond [DecidableEq Agent] (bc : Blockchain Agent Asset) (user : Agent)
    (amount : ℝ) : Prop :=
  0 ≤ amount ∧ bcBalance bc user ≥ amount

/-- Definitional expansion of `withdrawalPrecond`. -/
theorem withdrawalPrecond_def [DecidableEq Agent] (bc : Blockchain Agent Asset) (user : Agent)
    (amount : ℝ) :
    withdrawalPrecond bc user amount = (0 ≤ amount ∧ bcBalance bc user ≥ amount) := by
  unfold withdrawalPrecond
  rfl

/-- Unfolding characterization of `withdrawalPrecond`. -/
@[simp]
theorem withdrawalPrecond_iff [DecidableEq Agent] {bc : Blockchain Agent Asset} {user : Agent}
    {amount : ℝ} :
    withdrawalPrecond bc user amount ↔ 0 ≤ amount ∧ bcBalance bc user ≥ amount := Iff.rfl

/-- Withdrawal operation (Subsection 4.2, lines 649–650): appends
`Block.withdrawal user amount (t + 1)` when `withdrawalPrecond bc user amount` holds. -/
noncomputable def withdrawalOp [DecidableEq Agent] (bc : Blockchain Agent Asset) (user : Agent)
    (amount : ℝ) (t : ℕ) : Blockchain Agent Asset := by
  classical
  exact if withdrawalPrecond bc user amount then
    appendBlock (Block.withdrawal user amount (t + 1)) bc
  else
    bc

/-- When `withdrawalPrecond bc user amount` holds, `withdrawalOp` appends
`Block.withdrawal user amount (t + 1)`. -/
theorem withdrawalOp_of_precond [DecidableEq Agent] (bc : Blockchain Agent Asset) (user : Agent)
    {amount : ℝ} (t : ℕ) (h : withdrawalPrecond bc user amount) :
    withdrawalOp bc user amount t = appendBlock (Block.withdrawal user amount (t + 1)) bc := by
  classical
  unfold withdrawalOp
  split_ifs
  rfl

/-- When `¬ withdrawalPrecond bc user amount`, `withdrawalOp` leaves `bc` unchanged. -/
theorem withdrawalOp_of_not_precond [DecidableEq Agent] (bc : Blockchain Agent Asset)
    (user : Agent) {amount : ℝ} (t : ℕ) (h : ¬ withdrawalPrecond bc user amount) :
    withdrawalOp bc user amount t = bc := by
  classical
  unfold withdrawalOp
  split_ifs
  rfl

/-- Subsection 4.2 (`\label{sec.tx}`, lines 639–646): precondition for a
standard financial transaction $Tx(b, s, c, t)$ on $bc$, requiring the buyer's sales to exceed
purchases by at least $c$. -/
def txPrecond [DecidableEq Agent] (bc : Blockchain Agent Asset) (buyer : Agent)
    (cost : ℝ) : Prop :=
  bcBalance bc buyer ≥ cost

/-- Definitional expansion of `txPrecond`. -/
theorem txPrecond_def [DecidableEq Agent] (bc : Blockchain Agent Asset) (buyer : Agent)
    (cost : ℝ) :
    txPrecond bc buyer cost = (bcBalance bc buyer ≥ cost) := by
  unfold txPrecond
  rfl

/-- Unfolding characterization of `txPrecond`. -/
@[simp]
theorem txPrecond_iff [DecidableEq Agent] {bc : Blockchain Agent Asset} {buyer : Agent}
    {cost : ℝ} :
    txPrecond bc buyer cost ↔ bcBalance bc buyer ≥ cost := Iff.rfl

/-- Subsection 4.2 (`\label{sec.tx}`, lines 634–648): standard transaction operation
$Tx(b, s, c, t)$. Appends `Block.tx ⟨b, s, c, t⟩` if and only if `txPrecond bc b c` holds. -/
noncomputable def txOp [DecidableEq Agent] (bc : Blockchain Agent Asset)
    (buyer seller : Agent) (cost : ℝ) (t : ℕ) : Blockchain Agent Asset := by
  classical
  exact if txPrecond bc buyer cost then
    appendBlock (Block.tx ⟨buyer, seller, cost, t⟩) bc
  else
    bc

/-- When `txPrecond bc buyer cost` holds, `txOp` appends `Block.tx ⟨buyer, seller, cost, t⟩`. -/
theorem txOp_of_precond [DecidableEq Agent] (bc : Blockchain Agent Asset)
    (buyer seller : Agent) (cost : ℝ) (t : ℕ) (h : txPrecond bc buyer cost) :
    txOp bc buyer seller cost t = appendBlock (Block.tx ⟨buyer, seller, cost, t⟩) bc := by
  classical
  unfold txOp
  split_ifs
  rfl

/-- When `¬ txPrecond bc buyer cost`, `txOp` leaves `bc` unchanged. -/
theorem txOp_of_not_precond [DecidableEq Agent] (bc : Blockchain Agent Asset)
    (buyer seller : Agent) (cost : ℝ) (t : ℕ) (h : ¬ txPrecond bc buyer cost) :
    txOp bc buyer seller cost t = bc := by
  classical
  unfold txOp
  split_ifs
  rfl

/-- Subsection 4.3 (`\label{sec.otx}`, lines 656–666): precondition for change-of-ownership
transaction $TxO(old, new, \alpha, c, t)$, requiring $Owns(old, \alpha, t) \land
balance(new) \ge c$. -/
def txOPrecond [DecidableEq Agent] [DecidableEq Asset] (bc : Blockchain Agent Asset)
    (oldOwner newOwner : Agent) (α : Asset) (cost : ℝ) : Prop :=
  bcOwns bc oldOwner α ∧ bcBalance bc newOwner ≥ cost

/-- Definitional expansion of `txOPrecond`. -/
theorem txOPrecond_def [DecidableEq Agent] [DecidableEq Asset] (bc : Blockchain Agent Asset)
    (oldOwner newOwner : Agent) (α : Asset) (cost : ℝ) :
    txOPrecond bc oldOwner newOwner α cost =
      (bcOwns bc oldOwner α ∧ bcBalance bc newOwner ≥ cost) := by
  unfold txOPrecond
  rfl

/-- Unfolding characterization of `txOPrecond`. -/
@[simp]
theorem txOPrecond_iff [DecidableEq Agent] [DecidableEq Asset] {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ} :
    txOPrecond bc oldOwner newOwner α cost ↔
      bcOwns bc oldOwner α ∧ bcBalance bc newOwner ≥ cost := Iff.rfl

/-- Subsection 4.3 (`\label{sec.otx}`, lines 656–675): change-of-ownership transaction
$TxO(old, new, \alpha, c, t)$, appending the concatenation of token
$\tau(Owns(new, \alpha, t + 1))$ and standard transaction $Tx(new, old, c, t + 1)$ to $bc$ when
`txOPrecond` holds. -/
noncomputable def txOOp [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset)
    (oldOwner newOwner : Agent) (α : Asset) (cost : ℝ) (t : ℕ) :
    Blockchain Agent Asset := by
  classical
  exact if txOPrecond bc oldOwner newOwner α cost then
    appendBlock
      (Block.txO (mkOwnershipToken τ newOwner α (t + 1)) ⟨newOwner, oldOwner, cost, t + 1⟩) bc
  else
    bc

/-- When `txOPrecond bc oldOwner newOwner α cost` holds, `txOOp` appends a `.txO` block. -/
theorem txOOp_of_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) :
    txOOp τ bc oldOwner newOwner α cost t =
      appendBlock
        (Block.txO (mkOwnershipToken τ newOwner α (t + 1)) ⟨newOwner, oldOwner, cost, t + 1⟩)
        bc := by
  classical
  unfold txOOp
  split_ifs
  rfl

/-- When `¬ txOPrecond bc oldOwner newOwner α cost`, `txOOp` leaves `bc` unchanged. -/
theorem txOOp_of_not_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost : ℝ} (t : ℕ)
    (h : ¬ txOPrecond bc oldOwner newOwner α cost) :
    txOOp τ bc oldOwner newOwner α cost t = bc := by
  classical
  unfold txOOp
  split_ifs
  rfl

/-- Subsection 4.5 (`\label{sec.royal}`, lines 773–797): royalties change-of-ownership transaction
$TxOr(old, new, \alpha, c, \%c, t)$. Has the same precondition as $TxO$, identifies the originator
$orig$ of $\alpha$ as the first element of $as(\alpha)$ (`bcOriginator? bc α`), and appends
$\tau(Owns(new, \alpha, t + 1))$ concatenated with $Tx(new, old, c - \%c, t + 1)$ and
$Tx(new, orig, \%c, t + 1)$. -/
noncomputable def txOrOp [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset)
    (oldOwner newOwner : Agent) (α : Asset) (cost royalty : ℝ) (t : ℕ) :
    Blockchain Agent Asset := by
  classical
  exact if txOPrecond bc oldOwner newOwner α cost then
    match bcOriginator? bc α with
    | some orig =>
      appendBlock
        (Block.txOr (mkOwnershipToken τ newOwner α (t + 1))
          ⟨newOwner, oldOwner, cost - royalty, t + 1⟩
          ⟨newOwner, orig, royalty, t + 1⟩) bc
    | none => bc
  else
    bc

/-- Unfolding `txOrOp` when `txOPrecond` holds and `bcOriginator? bc α = some orig`. -/
theorem txOrOp_of_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner orig : Agent} {α : Asset} {cost royalty : ℝ} (t : ℕ)
    (h : txOPrecond bc oldOwner newOwner α cost) (hOrig : bcOriginator? bc α = some orig) :
    txOrOp τ bc oldOwner newOwner α cost royalty t =
      appendBlock
        (Block.txOr (mkOwnershipToken τ newOwner α (t + 1))
          ⟨newOwner, oldOwner, cost - royalty, t + 1⟩
          ⟨newOwner, orig, royalty, t + 1⟩) bc := by
  classical
  unfold txOrOp
  split_ifs
  simp [hOrig]

/-- When `¬ txOPrecond bc oldOwner newOwner α cost`, `txOrOp` leaves `bc` unchanged. -/
theorem txOrOp_of_not_precond [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    {oldOwner newOwner : Agent} {α : Asset} {cost royalty : ℝ} (t : ℕ)
    (h : ¬ txOPrecond bc oldOwner newOwner α cost) :
    txOrOp τ bc oldOwner newOwner α cost royalty t = bc := by
  classical
  unfold txOrOp
  split_ifs
  rfl

/-- When `bcOriginator? bc α = none`, `txOrOp` leaves `bc` unchanged. -/
theorem txOrOp_of_none [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) {bc : Blockchain Agent Asset}
    (oldOwner newOwner : Agent) {α : Asset} (cost royalty : ℝ) (t : ℕ)
    (hOrig : bcOriginator? bc α = none) :
    txOrOp τ bc oldOwner newOwner α cost royalty t = bc := by
  classical
  unfold txOrOp
  split_ifs
  · simp [hOrig]
  · rfl

/-! ### Action Types and Execution Traces -/

/-- A blockchain protocol action at discrete time step $t$: $Mint$, $Tx$, $Deposit$, $Reward$,
$Withdrawal$, $TxO$, or $TxOr$. -/
inductive BlockchainAction (Agent : Type u) (Asset : Type v)
  /-- Mint action $Mint(orig, \alpha, t + 1)$. -/
  | mint (orig : Agent) (α : Asset) : BlockchainAction Agent Asset
  /-- Standard financial transaction $Tx(b, s, c, t + 1)$. -/
  | tx (buyer seller : Agent) (cost : ℝ) : BlockchainAction Agent Asset
  /-- Deposit into `user`'s balance (lines 649–650). -/
  | deposit (user : Agent) (amount : ℝ) : BlockchainAction Agent Asset
  /-- Block reward credited to `miner` (lines 649–650). -/
  | reward (miner : Agent) (amount : ℝ) : BlockchainAction Agent Asset
  /-- Withdrawal from `user`'s balance (lines 649–650). -/
  | withdrawal (user : Agent) (amount : ℝ) : BlockchainAction Agent Asset
  /-- Change-of-ownership transaction $TxO(old, new, \alpha, c, t + 1)$. -/
  | txO (oldOwner newOwner : Agent) (α : Asset) (cost : ℝ) : BlockchainAction Agent Asset
  /-- Change-of-ownership transaction with royalties $TxOr(old, new, \alpha, c, \%c, t + 1)$. -/
  | txOr (oldOwner newOwner : Agent) (α : Asset) (cost royalty : ℝ) :
      BlockchainAction Agent Asset

/-- Protocol actions for the base NFT system of Theorem 1 (`\label{thm.corr}`: $Mint$, $Tx$,
$Deposit$, $Reward$, $Withdrawal$, and $TxO$, without royalties). -/
inductive BaseAction (Agent : Type u) (Asset : Type v)
  /-- Mint action $Mint(orig, \alpha, t + 1)$. -/
  | mint (orig : Agent) (α : Asset) : BaseAction Agent Asset
  /-- Standard financial transaction $Tx(b, s, c, t + 1)$. -/
  | tx (buyer seller : Agent) (cost : ℝ) : BaseAction Agent Asset
  /-- Deposit into `user`'s balance. -/
  | deposit (user : Agent) (amount : ℝ) : BaseAction Agent Asset
  /-- Block reward credited to `miner`. -/
  | reward (miner : Agent) (amount : ℝ) : BaseAction Agent Asset
  /-- Withdrawal from `user`'s balance. -/
  | withdrawal (user : Agent) (amount : ℝ) : BaseAction Agent Asset
  /-- Change-of-ownership transaction $TxO(old, new, \alpha, c, t + 1)$. -/
  | txO (oldOwner newOwner : Agent) (α : Asset) (cost : ℝ) : BaseAction Agent Asset

/-- Embedding of `BaseAction` into `BlockchainAction`. -/
def BaseAction.toAction : BaseAction Agent Asset → BlockchainAction Agent Asset
  | .mint orig α => .mint orig α
  | .tx b s c => .tx b s c
  | .deposit u amt => .deposit u amt
  | .reward m amt => .reward m amt
  | .withdrawal u amt => .withdrawal u amt
  | .txO old new α c => .txO old new α c

/-- Definitional expansions of `BaseAction.toAction`. -/
@[simp]
theorem BaseAction.toAction_mint (orig : Agent) (α : Asset) :
    (BaseAction.mint orig α).toAction = BlockchainAction.mint orig α := by
  unfold BaseAction.toAction; rfl

/-- `BaseAction.toAction` on `tx`. -/
@[simp]
theorem BaseAction.toAction_tx (b s : Agent) (c : ℝ) :
    (BaseAction.tx b s c : BaseAction Agent Asset).toAction = BlockchainAction.tx b s c := by
  unfold BaseAction.toAction; rfl

/-- `BaseAction.toAction` on `deposit`. -/
@[simp]
theorem BaseAction.toAction_deposit (u : Agent) (amt : ℝ) :
    (BaseAction.deposit u amt : BaseAction Agent Asset).toAction =
      BlockchainAction.deposit u amt := by
  unfold BaseAction.toAction; rfl

/-- `BaseAction.toAction` on `reward`. -/
@[simp]
theorem BaseAction.toAction_reward (m : Agent) (amt : ℝ) :
    (BaseAction.reward m amt : BaseAction Agent Asset).toAction =
      BlockchainAction.reward m amt := by
  unfold BaseAction.toAction; rfl

/-- `BaseAction.toAction` on `withdrawal`. -/
@[simp]
theorem BaseAction.toAction_withdrawal (u : Agent) (amt : ℝ) :
    (BaseAction.withdrawal u amt : BaseAction Agent Asset).toAction =
      BlockchainAction.withdrawal u amt := by
  unfold BaseAction.toAction; rfl

/-- `BaseAction.toAction` on `txO`. -/
@[simp]
theorem BaseAction.toAction_txO (old new : Agent) (α : Asset) (c : ℝ) :
    (BaseAction.txO old new α c).toAction = BlockchainAction.txO old new α c := by
  unfold BaseAction.toAction; rfl

/-- Protocol actions for the royalties NFT system of Theorem 2 (`\label{sec.royal}`: replacing
$TxO$ by $TxOr$, together with $Mint$, $Tx$, $Deposit$, $Reward$, and $Withdrawal$). -/
inductive RoyaltyAction (Agent : Type u) (Asset : Type v)
  /-- Mint action $Mint(orig, \alpha, t + 1)$. -/
  | mint (orig : Agent) (α : Asset) : RoyaltyAction Agent Asset
  /-- Standard financial transaction $Tx(b, s, c, t + 1)$. -/
  | tx (buyer seller : Agent) (cost : ℝ) : RoyaltyAction Agent Asset
  /-- Deposit into `user`'s balance. -/
  | deposit (user : Agent) (amount : ℝ) : RoyaltyAction Agent Asset
  /-- Block reward credited to `miner`. -/
  | reward (miner : Agent) (amount : ℝ) : RoyaltyAction Agent Asset
  /-- Withdrawal from `user`'s balance. -/
  | withdrawal (user : Agent) (amount : ℝ) : RoyaltyAction Agent Asset
  /-- Royalties change-of-ownership transaction $TxOr(old, new, \alpha, c, \%c, t + 1)$. -/
  | txOr (oldOwner newOwner : Agent) (α : Asset) (cost royalty : ℝ) :
      RoyaltyAction Agent Asset

/-- Embedding of `RoyaltyAction` into `BlockchainAction`. -/
def RoyaltyAction.toAction : RoyaltyAction Agent Asset → BlockchainAction Agent Asset
  | .mint orig α => .mint orig α
  | .tx b s c => .tx b s c
  | .deposit u amt => .deposit u amt
  | .reward m amt => .reward m amt
  | .withdrawal u amt => .withdrawal u amt
  | .txOr old new α c r => .txOr old new α c r

/-- `RoyaltyAction.toAction` on `mint`. -/
@[simp]
theorem RoyaltyAction.toAction_mint (orig : Agent) (α : Asset) :
    (RoyaltyAction.mint orig α).toAction = BlockchainAction.mint orig α := by
  unfold RoyaltyAction.toAction; rfl

/-- `RoyaltyAction.toAction` on `tx`. -/
@[simp]
theorem RoyaltyAction.toAction_tx (b s : Agent) (c : ℝ) :
    (RoyaltyAction.tx b s c : RoyaltyAction Agent Asset).toAction =
      BlockchainAction.tx b s c := by
  unfold RoyaltyAction.toAction; rfl

/-- `RoyaltyAction.toAction` on `deposit`. -/
@[simp]
theorem RoyaltyAction.toAction_deposit (u : Agent) (amt : ℝ) :
    (RoyaltyAction.deposit u amt : RoyaltyAction Agent Asset).toAction =
      BlockchainAction.deposit u amt := by
  unfold RoyaltyAction.toAction; rfl

/-- `RoyaltyAction.toAction` on `reward`. -/
@[simp]
theorem RoyaltyAction.toAction_reward (m : Agent) (amt : ℝ) :
    (RoyaltyAction.reward m amt : RoyaltyAction Agent Asset).toAction =
      BlockchainAction.reward m amt := by
  unfold RoyaltyAction.toAction; rfl

/-- `RoyaltyAction.toAction` on `withdrawal`. -/
@[simp]
theorem RoyaltyAction.toAction_withdrawal (u : Agent) (amt : ℝ) :
    (RoyaltyAction.withdrawal u amt : RoyaltyAction Agent Asset).toAction =
      BlockchainAction.withdrawal u amt := by
  unfold RoyaltyAction.toAction; rfl

/-- `RoyaltyAction.toAction` on `txOr`. -/
@[simp]
theorem RoyaltyAction.toAction_txOr (old new : Agent) (α : Asset) (c r : ℝ) :
    (RoyaltyAction.txOr old new α c r).toAction = BlockchainAction.txOr old new α c r := by
  unfold RoyaltyAction.toAction; rfl

/-- Single time-step transition executing a `BlockchainAction` on blockchain $bc$ at time $t$
(Section 4, line 578: "appending a block takes one time unit"). -/
noncomputable def stepBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ) :
    BlockchainAction Agent Asset → Blockchain Agent Asset
  | .mint orig α => mintOp τ bc orig α t
  | .tx buyer seller cost => txOp bc buyer seller cost (t + 1)
  | .deposit user amt => depositOp bc user amt t
  | .reward miner amt => rewardOp bc miner amt t
  | .withdrawal user amt => withdrawalOp bc user amt t
  | .txO oldOwner newOwner α cost => txOOp τ bc oldOwner newOwner α cost t
  | .txOr oldOwner newOwner α cost royalty => txOrOp τ bc oldOwner newOwner α cost royalty t

/-- `stepBlockchain` on `mint`. -/
@[simp]
theorem stepBlockchain_mint [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (orig : Agent) (α : Asset) :
    stepBlockchain τ bc t (.mint orig α) = mintOp τ bc orig α t := by
  unfold stepBlockchain; rfl

/-- `stepBlockchain` on `tx`. -/
@[simp]
theorem stepBlockchain_tx [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (b s : Agent) (c : ℝ) :
    stepBlockchain τ bc t (.tx b s c) = txOp bc b s c (t + 1) := by
  unfold stepBlockchain; rfl

/-- `stepBlockchain` on `deposit`. -/
@[simp]
theorem stepBlockchain_deposit [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (u : Agent) (amt : ℝ) :
    stepBlockchain τ bc t (.deposit u amt) = depositOp bc u amt t := by
  unfold stepBlockchain; rfl

/-- `stepBlockchain` on `reward`. -/
@[simp]
theorem stepBlockchain_reward [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (m : Agent) (amt : ℝ) :
    stepBlockchain τ bc t (.reward m amt) = rewardOp bc m amt t := by
  unfold stepBlockchain; rfl

/-- `stepBlockchain` on `withdrawal`. -/
@[simp]
theorem stepBlockchain_withdrawal [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (u : Agent) (amt : ℝ) :
    stepBlockchain τ bc t (.withdrawal u amt) = withdrawalOp bc u amt t := by
  unfold stepBlockchain; rfl

/-- `stepBlockchain` on `txO`. -/
@[simp]
theorem stepBlockchain_txO [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (old new : Agent) (α : Asset) (c : ℝ) :
    stepBlockchain τ bc t (.txO old new α c) = txOOp τ bc old new α c t := by
  unfold stepBlockchain; rfl

/-- `stepBlockchain` on `txOr`. -/
@[simp]
theorem stepBlockchain_txOr [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring) (bc : Blockchain Agent Asset) (t : ℕ)
    (old new : Agent) (α : Asset) (c r : ℝ) :
    stepBlockchain τ bc t (.txOr old new α c r) = txOrOp τ bc old new α c r t := by
  unfold stepBlockchain; rfl

/-- Blockchain state `traceBlockchain τ actions t` at time $t \in \mathbb{N}$ resulting from
executing the sequence of actions `actions : ℕ → BlockchainAction Agent Asset` starting from the
empty genesis chain `[]` at $t = 0$. -/
noncomputable def traceBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) : ℕ → Blockchain Agent Asset
  | 0 => []
  | t + 1 => stepBlockchain τ (traceBlockchain τ actions t) t (actions t)

/-- At $t = 0$, `traceBlockchain` is the empty blockchain `[]`. -/
@[simp]
theorem traceBlockchain_zero [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) :
    traceBlockchain τ actions 0 = [] := by
  unfold traceBlockchain; rfl

/-- Step equation for `traceBlockchain` at time $t + 1$. -/
@[simp]
theorem traceBlockchain_succ [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BlockchainAction Agent Asset) (t : ℕ) :
    traceBlockchain τ actions (t + 1) =
      stepBlockchain τ (traceBlockchain τ actions t) t (actions t) := by
  conv_lhs => unfold traceBlockchain

/-- Execution trace for the base NFT system (`BaseAction`, Theorem 1 `\label{thm.corr}`). -/
noncomputable def traceBaseBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BaseAction Agent Asset) (t : ℕ) : Blockchain Agent Asset :=
  traceBlockchain τ (fun n ↦ (actions n).toAction) t

/-- Definitional expansion of `traceBaseBlockchain`. -/
theorem traceBaseBlockchain_def [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BaseAction Agent Asset) (t : ℕ) :
    traceBaseBlockchain τ actions t = traceBlockchain τ (fun n ↦ (actions n).toAction) t := by
  unfold traceBaseBlockchain; rfl

/-- Base trace at $t = 0$. -/
@[simp]
theorem traceBaseBlockchain_zero [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BaseAction Agent Asset) :
    traceBaseBlockchain τ actions 0 = [] := by
  rw [traceBaseBlockchain_def, traceBlockchain_zero]

/-- Base trace step equation. -/
@[simp]
theorem traceBaseBlockchain_succ [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → BaseAction Agent Asset) (t : ℕ) :
    traceBaseBlockchain τ actions (t + 1) =
      stepBlockchain τ (traceBaseBlockchain τ actions t) t (actions t).toAction := by
  simp [traceBaseBlockchain_def]

/-- Execution trace for the royalties NFT system (`RoyaltyAction`, Theorem 2 `\label{sec.royal}`).
-/
noncomputable def traceRoyaltyBlockchain [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → RoyaltyAction Agent Asset) (t : ℕ) : Blockchain Agent Asset :=
  traceBlockchain τ (fun n ↦ (actions n).toAction) t

/-- Definitional expansion of `traceRoyaltyBlockchain`. -/
theorem traceRoyaltyBlockchain_def [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → RoyaltyAction Agent Asset) (t : ℕ) :
    traceRoyaltyBlockchain τ actions t = traceBlockchain τ (fun n ↦ (actions n).toAction) t := by
  unfold traceRoyaltyBlockchain; rfl

/-- Royalty trace at $t = 0$. -/
@[simp]
theorem traceRoyaltyBlockchain_zero [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → RoyaltyAction Agent Asset) :
    traceRoyaltyBlockchain τ actions 0 = [] := by
  rw [traceRoyaltyBlockchain_def, traceBlockchain_zero]

/-- Royalty trace step equation. -/
@[simp]
theorem traceRoyaltyBlockchain_succ [DecidableEq Agent] [DecidableEq Asset]
    (τ : Agent × Asset × ℕ × Bool → Bitstring)
    (actions : ℕ → RoyaltyAction Agent Asset) (t : ℕ) :
    traceRoyaltyBlockchain τ actions (t + 1) =
      stepBlockchain τ (traceRoyaltyBlockchain τ actions t) t (actions t).toAction := by
  simp [traceRoyaltyBlockchain_def]

end Papers.arxiv_2310_14600
