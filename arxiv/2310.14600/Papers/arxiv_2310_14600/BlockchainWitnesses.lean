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

public import Papers.arxiv_2310_14600.Blockchain

import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for Blockchain Correctness and Royalties

This module proves concrete multi-world, multi-node, positive-cost non-vacuity witnesses for
Theorem 1 and Theorem 2 of Martha N. Kamkuemah and
J. W. Sanders, *"NFT formalised"* (`arXiv:2310.14600v1`):

- `exists_base_blockchain_trace_satisfiesNFTSpec`: instantiates `blockchain_correctness_thm` on a
  4-world S5 model (`Bool × Bool`), 4 agents `Fin 4` with multi-node network `Net = {0, 1}`, and 2
  assets `Fin 2`, executing `deposit 3 10 → mint 2 0 → txO 2 3 0 4` at `(true, true)`.
- `exists_royalty_blockchain_trace_satisfiesNFTSpec`: instantiates
  `blockchain_royalties_correctness_thm` on the same multi-world S5 model, executing
  `reward 1 10 → deposit 3 10 → mint 2 0 → txOr 2 1 0 4 1 → txOr 1 3 0 5 2` at `(true, true)`.

## Main declarations

- `Papers.arxiv_2310_14600.exists_base_blockchain_trace_satisfiesNFTSpec`: multi-world
  non-vacuity witness for Theorem 1.
- `Papers.arxiv_2310_14600.exists_royalty_blockchain_trace_satisfiesNFTSpec`: multi-world
  non-vacuity witness for Theorem 2.

## Source correspondence

- `NFT3.tex` (Subsection 4.4 `\label{sec.corr}`, Theorem 1
  `\label{thm.corr}`, lines 706–768): `exists_base_blockchain_trace_satisfiesNFTSpec`.
- `NFT3.tex` (Subsection 4.5 `\label{sec.royal}`, Theorem 2,
  lines 770–807): `exists_royalty_blockchain_trace_satisfiesNFTSpec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14600

private def bitEncode4 (p : Fin 4 × Fin 2 × ℕ × Bool) : Bitstring :=
  [decide (p.1.1 % 2 = 1), decide (p.1.1 / 2 = 1), decide (p.2.1 = 1), p.2.2.2] ++
    List.replicate p.2.2.1 true

private theorem fin4_eq_of_bits {a a' : Fin 4}
    (h0 : decide (a.1 % 2 = 1) = decide (a'.1 % 2 = 1))
    (h1 : decide (a.1 / 2 = 1) = decide (a'.1 / 2 = 1)) : a = a' := by
  revert a a' h0 h1
  decide

private theorem fin2_eq_of_bit {α α' : Fin 2}
    (h : decide (α = 1) = decide (α' = 1)) : α = α' := by
  revert α α' h
  decide

private theorem bitEncode4_injective : Function.Injective bitEncode4 := by
  intro p q h
  rcases p with ⟨a, α, t, b⟩
  rcases q with ⟨a', α', t', b'⟩
  dsimp [bitEncode4] at h
  injection h with h0 hTail1
  injection hTail1 with h1 hTail2
  injection hTail2 with h2 hTail3
  injection hTail3 with hb hRep
  have ha : a = a' := fin4_eq_of_bits h0 h1
  have hα : α = α' := fin2_eq_of_bit h2
  have ht : t = t' := by
    have hLen := congrArg List.length hRep
    simpa using hLen
  subst ha
  subst hα
  subst hb
  subst ht
  rfl

private theorem pcv_of_fst_eq {Agent : Type*} {V : Type*} {Net : Set Agent} (_hNet : Net.Nonempty)
    (R : Agent → SetRel (Bool × Bool) (Bool × Bool))
    (hR : ∀ a w w', (w, w') ∈ R a → w.1 = w'.1)
    {v : Bool × Bool → V} (hv : ∀ w w', w.1 = w'.1 → v w = v w') (w : Bool × Bool) :
    w ∈ publiclyCertifiedVal R Net v := by
  rw [mem_publiclyCertifiedVal_iff]
  intro x _ y _
  rw [mem_knows_iff]
  intro w' _
  rw [mem_knowsVal_iff]
  refine ⟨v w', fun w'' hw'w'' ↦ ?_⟩
  exact hv w'' w' ((hR y w' w'' hw'w'').symm)

private theorem wallet_of_fst_eq {Agent : Type*} {V : Type*} {Net : Set Agent}
    (vx : Agent) (hvx : vx ∈ Net)
    (R : Agent → SetRel (Bool × Bool) (Bool × Bool))
    (hR : ∀ a w w', (w, w') ∈ R a → w.1 = w'.1)
    {v : Bool × Bool → V} (hv : ∀ w w', w.1 = w'.1 → v w = v w') (x : Agent)
    (w : Bool × Bool) :
    ∃ vNet ∈ Net,
      w ∈ knows R x (publiclyCertifiedVal R Net v) ∧
      ∀ u ∈ Net, w ∈ knows R u (knowsVal R x v) := by
  refine ⟨vx, hvx, mem_knows_iff.mpr fun _ _ ↦ pcv_of_fst_eq ⟨vx, hvx⟩ R hR hv _,
    fun u _ ↦ mem_knows_iff.mpr fun w' _ ↦ mem_knowsVal_iff.mpr ?_⟩
  exact ⟨v w', fun w'' hw'w'' ↦ hv w'' w' (hR x w' w'' hw'w'').symm⟩

/-- Joint intended-domain non-vacuity witness for Theorem 1:
over the 4-world epistemic model `Bool × Bool` (where the executed trace genuinely varies with
`w.1`), 4 agents `Fin 4` with multi-node network `Net = {0, 1}`, and 2 assets `Fin 2`, the trace
executes a positive-cost `deposit 3 10 → mint 2 0 → txO 2 3 0 4` sequence at `(true, true)`,
satisfying `SatisfiesNFTSpec` ($\mathcal{N}$) with injective `τ`, transferring ownership of
asset `0` from agent `2` to agent `3`, updating financial balances (`2 ↦ 4`, `3 ↦ 6`), and
exhibiting a distinct blockchain state at world `(false, true)`. -/
theorem exists_base_blockchain_trace_satisfiesNFTSpec :
    ∃ (R : Fin 4 → SetRel (Bool × Bool) (Bool × Bool))
      (_ : ∀ a, (R a).IsRefl) (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (Net : Set (Fin 4)) (τ : Fin 4 × Fin 2 × ℕ × Bool → Bitstring)
      (actions : Bool × Bool → ℕ → BaseAction (Fin 4) (Fin 2)),
      (∃ n₁ ∈ Net, ∃ n₂ ∈ Net, n₁ ≠ n₂) ∧
      SatisfiesNFTSpec R
        (fun w t ↦ bcExistingAssets (traceBaseBlockchain τ (actions w) t))
        (fun w a α t ↦ bcOwnsBool (traceBaseBlockchain τ (actions w) t) a α)
        τ (true, true) ∧
      bcOwns (traceBaseBlockchain τ (actions (true, true)) 2) 2 0 ∧
      bcOwns (traceBaseBlockchain τ (actions (true, true)) 3) 3 0 ∧
      bcBalance (traceBaseBlockchain τ (actions (true, true)) 3) 2 = 4 ∧
      bcBalance (traceBaseBlockchain τ (actions (true, true)) 3) 3 = 6 ∧
      bcOwns (traceBaseBlockchain τ (actions (false, true)) 2) 1 1 := by
  let R : Fin 4 → SetRel (Bool × Bool) (Bool × Bool) := fun _ ↦ {p | p.1.1 = p.2.1}
  have hRefl : ∀ a, (R a).IsRefl := fun _ ↦ ⟨fun _ ↦ rfl⟩
  have hSymm : ∀ a, (R a).IsSymm := fun _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  have hTrans : ∀ a, (R a).IsTrans := fun _ ↦ ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  let Net : Set (Fin 4) := {0, 1}
  let actions : Bool × Bool → ℕ → BaseAction (Fin 4) (Fin 2) := fun w t ↦
    if w.1 then
      match t with
      | 0 => .deposit 3 10
      | 1 => .mint 2 0
      | 2 => .txO 2 3 0 4
      | _ => .deposit 0 0
    else
      match t with
      | 0 => .deposit 3 5
      | 1 => .mint 1 1
      | _ => .deposit 0 0
  have hActFst : ∀ w w' : Bool × Bool, w.1 = w'.1 → actions w = actions w' := by
    intro w w' h
    funext t
    simp [actions, h]
  have hTraceFst : ∀ (t : ℕ) (w w' : Bool × Bool), w.1 = w'.1 →
      traceBaseBlockchain bitEncode4 (actions w) t =
        traceBaseBlockchain bitEncode4 (actions w') t := by
    intro t w w' h
    rw [hActFst w w' h]
  have hRProp : ∀ (a : Fin 4) (w w' : Bool × Bool), (w, w') ∈ R a → w.1 = w'.1 :=
    fun _ _ _ h ↦ h
  have hPCbc : ∀ (t : ℕ) (w : Bool × Bool),
      w ∈ publiclyCertifiedVal R Net (fun w' ↦ traceBaseBlockchain bitEncode4 (actions w') t) :=
    fun t w ↦ pcv_of_fst_eq ⟨0, Or.inl rfl⟩ R hRProp (hTraceFst t) w
  have hWallet : ∀ (a : Fin 4) (α : Fin 2) (t : ℕ) (x : Fin 4) (w : Bool × Bool),
      ∃ vx ∈ Net,
        w ∈ knows R x
          (publiclyCertifiedVal R Net
            (fun w' ↦ bitEncode4
              (a, α, t, bcOwnsBool (traceBaseBlockchain bitEncode4 (actions w') t) a α))) ∧
        ∀ u ∈ Net,
          w ∈ knows R u
            (knowsVal R x
              (fun w' ↦ bitEncode4
                (a, α, t, bcOwnsBool (traceBaseBlockchain bitEncode4 (actions w') t) a α))) := by
    intro a α t x w
    exact wallet_of_fst_eq 0 (Or.inl rfl) R hRProp
      (fun w₁ w₂ h ↦ congrArg (fun c ↦ bitEncode4 (a, α, t, bcOwnsBool c a α))
        (hTraceFst t w₁ w₂ h)) x w
  have hSpec := blockchain_correctness_thm (R := R) (Net := Net) bitEncode4_injective
    actions hPCbc hWallet (true, true)
  -- Step-by-step evaluation at (true, true)
  have ht0 : traceBaseBlockchain bitEncode4 (actions (true, true)) 0 = [] :=
    traceBaseBlockchain_zero _ _
  have hAct0 : actions (true, true) 0 = .deposit 3 10 := rfl
  have hAct1 : actions (true, true) 1 = .mint 2 0 := rfl
  have hAct2 : actions (true, true) 2 = .txO 2 3 0 4 := rfl
  have hDep1 : traceBaseBlockchain bitEncode4 (actions (true, true)) 1 =
      appendBlock (Block.deposit 3 10 1) [] := by
    rw [traceBaseBlockchain_succ, ht0, hAct0, BaseAction.toAction_deposit, stepBlockchain_deposit]
    exact depositOp_of_nonneg [] 3 0 (by norm_num)
  have hMintPre1 : mintPrecond (traceBaseBlockchain bitEncode4 (actions (true, true)) 1) 0 := by
    rw [mintPrecond_def, hDep1, appendBlock_def, bcOwnerHistory_def]
    simp
  have hMint2 : traceBaseBlockchain bitEncode4 (actions (true, true)) 2 =
      appendBlock (Block.mint (mkOwnershipToken bitEncode4 2 0 2))
        (traceBaseBlockchain bitEncode4 (actions (true, true)) 1) := by
    rw [traceBaseBlockchain_succ, hAct1, BaseAction.toAction_mint, stepBlockchain_mint]
    exact mintOp_of_precond bitEncode4 2 1 hMintPre1
  have hOwns2 : bcOwns (traceBaseBlockchain bitEncode4 (actions (true, true)) 2) 2 0 := by
    rw [hMint2, appendBlock_def, bcOwns_iff, bcOwnerHistory_append, hDep1, appendBlock_def,
      bcOwnerHistory_def]
    simp [bcOwnerHistory_def]
  have hBal2 : bcBalance (traceBaseBlockchain bitEncode4 (actions (true, true)) 2) 3 = 10 := by
    rw [hMint2, appendBlock_def, bcBalance_append, hDep1, appendBlock_def, bcBalance_def,
      bcSales_def, bcPurchases_def]
    simp [bcBalance_def, bcSales_def, bcPurchases_def]
  have hTxOPre2 : txOPrecond (traceBaseBlockchain bitEncode4 (actions (true, true)) 2) 2 3 0 4 :=
    txOPrecond_iff.mpr ⟨hOwns2, by rw [hBal2]; norm_num⟩
  have hTxO3 : traceBaseBlockchain bitEncode4 (actions (true, true)) 3 =
      appendBlock (Block.txO (mkOwnershipToken bitEncode4 3 0 3) ⟨3, 2, 4, 3⟩)
        (traceBaseBlockchain bitEncode4 (actions (true, true)) 2) := by
    rw [traceBaseBlockchain_succ, hAct2, BaseAction.toAction_txO, stepBlockchain_txO]
    exact txOOp_of_precond bitEncode4 2 hTxOPre2
  have hOwns3 : bcOwns (traceBaseBlockchain bitEncode4 (actions (true, true)) 3) 3 0 := by
    rw [traceBaseBlockchain_succ, hAct2, BaseAction.toAction_txO, stepBlockchain_txO,
      bcOwns_txOOp_iff bitEncode4 2 hTxOPre2 3 0]
    simp
  have hBal3_2 : bcBalance (traceBaseBlockchain bitEncode4 (actions (true, true)) 3) 2 = 4 := by
    have hBal2_2 : bcBalance (traceBaseBlockchain bitEncode4 (actions (true, true)) 2) 2 = 0 := by
      rw [hMint2, appendBlock_def, bcBalance_append, hDep1, appendBlock_def, bcBalance_def,
        bcSales_def, bcPurchases_def]
      simp [bcBalance_def, bcSales_def, bcPurchases_def]
    rw [traceBaseBlockchain_succ, hAct2, BaseAction.toAction_txO, stepBlockchain_txO,
      bcBalance_txOOp_of_precond bitEncode4 2 hTxOPre2 2, hBal2_2]
    norm_num
  have hBal3_3 : bcBalance (traceBaseBlockchain bitEncode4 (actions (true, true)) 3) 3 = 6 := by
    rw [traceBaseBlockchain_succ, hAct2, BaseAction.toAction_txO, stepBlockchain_txO,
      bcBalance_txOOp_of_precond bitEncode4 2 hTxOPre2 3, hBal2]
    norm_num
  -- Evaluation at (false, true)
  have hf0 : traceBaseBlockchain bitEncode4 (actions (false, true)) 0 = [] :=
    traceBaseBlockchain_zero _ _
  have hfAct0 : actions (false, true) 0 = .deposit 3 5 := rfl
  have hfAct1 : actions (false, true) 1 = .mint 1 1 := rfl
  have hf1 : traceBaseBlockchain bitEncode4 (actions (false, true)) 1 =
      appendBlock (Block.deposit 3 5 1) [] := by
    rw [traceBaseBlockchain_succ, hf0, hfAct0, BaseAction.toAction_deposit, stepBlockchain_deposit]
    exact depositOp_of_nonneg [] 3 0 (by norm_num)
  have hfMintPre1 : mintPrecond (traceBaseBlockchain bitEncode4 (actions (false, true)) 1) 1 := by
    rw [mintPrecond_def, hf1, appendBlock_def, bcOwnerHistory_def]
    simp
  have hfOwns2 : bcOwns (traceBaseBlockchain bitEncode4 (actions (false, true)) 2) 1 1 := by
    rw [traceBaseBlockchain_succ, hfAct1, BaseAction.toAction_mint, stepBlockchain_mint,
      bcOwns_mintOp_iff bitEncode4 1 1 hfMintPre1 1 1]
    simp
  refine ⟨R, hRefl, hSymm, hTrans, Net, bitEncode4, actions,
    ⟨0, Or.inl rfl, 1, Or.inr rfl, by decide⟩, hSpec, hOwns2, hOwns3, hBal3_2, hBal3_3, hfOwns2⟩

/-- Joint intended-domain non-vacuity witness for Theorem 2 (`\label{sec.royal}`, Royalties):
over the 4-world epistemic model `Bool × Bool`, 4 agents `Fin 4`, `Net = {0, 1}`, and `Fin 2`,
executes `reward 1 10 → deposit 3 10 → mint 2 0 → txOr 2 1 0 4 1 → txOr 1 3 0 5 2` at
`(true, true)`, satisfying `SatisfiesNFTSpec` ($\mathcal{N}$) via
`blockchain_royalties_correctness_thm`, yielding chronological owner list `[2, 1, 3]` with
originator `2`, final owner `3`, and royalty-updated balances (`2 ↦ 6`, `1 ↦ 9`, `3 ↦ 5`). -/
theorem exists_royalty_blockchain_trace_satisfiesNFTSpec :
    ∃ (R : Fin 4 → SetRel (Bool × Bool) (Bool × Bool))
      (_ : ∀ a, (R a).IsRefl) (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (Net : Set (Fin 4)) (τ : Fin 4 × Fin 2 × ℕ × Bool → Bitstring)
      (actions : Bool × Bool → ℕ → RoyaltyAction (Fin 4) (Fin 2)),
      (∃ n₁ ∈ Net, ∃ n₂ ∈ Net, n₁ ≠ n₂) ∧
      SatisfiesNFTSpec R
        (fun w t ↦ bcExistingAssets (traceRoyaltyBlockchain τ (actions w) t))
        (fun w a α t ↦ bcOwnsBool (traceRoyaltyBlockchain τ (actions w) t) a α)
        τ (true, true) ∧
      bcOriginator? (traceRoyaltyBlockchain τ (actions (true, true)) 5) 0 = some 2 ∧
      bcOwnerHistory (traceRoyaltyBlockchain τ (actions (true, true)) 5) 0 = [2, 1, 3] ∧
      bcOwns (traceRoyaltyBlockchain τ (actions (true, true)) 5) 3 0 ∧
      bcBalance (traceRoyaltyBlockchain τ (actions (true, true)) 5) 2 = 6 ∧
      bcBalance (traceRoyaltyBlockchain τ (actions (true, true)) 5) 1 = 9 ∧
      bcBalance (traceRoyaltyBlockchain τ (actions (true, true)) 5) 3 = 5 := by
  let R : Fin 4 → SetRel (Bool × Bool) (Bool × Bool) := fun _ ↦ {p | p.1.1 = p.2.1}
  have hRefl : ∀ a, (R a).IsRefl := fun _ ↦ ⟨fun _ ↦ rfl⟩
  have hSymm : ∀ a, (R a).IsSymm := fun _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  have hTrans : ∀ a, (R a).IsTrans := fun _ ↦ ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  let Net : Set (Fin 4) := {0, 1}
  let actions : Bool × Bool → ℕ → RoyaltyAction (Fin 4) (Fin 2) := fun w t ↦
    if w.1 then
      match t with
      | 0 => .reward 1 10
      | 1 => .deposit 3 10
      | 2 => .mint 2 0
      | 3 => .txOr 2 1 0 4 1
      | 4 => .txOr 1 3 0 5 2
      | _ => .deposit 0 0
    else
      match t with
      | 0 => .mint 1 1
      | _ => .deposit 0 0
  have hActFst : ∀ w w' : Bool × Bool, w.1 = w'.1 → actions w = actions w' := by
    intro w w' h
    funext t
    simp [actions, h]
  have hTraceFst : ∀ (t : ℕ) (w w' : Bool × Bool), w.1 = w'.1 →
      traceRoyaltyBlockchain bitEncode4 (actions w) t =
        traceRoyaltyBlockchain bitEncode4 (actions w') t := by
    intro t w w' h
    rw [hActFst w w' h]
  have hRProp : ∀ (a : Fin 4) (w w' : Bool × Bool), (w, w') ∈ R a → w.1 = w'.1 :=
    fun _ _ _ h ↦ h
  have hPCbc : ∀ (t : ℕ) (w : Bool × Bool),
      w ∈ publiclyCertifiedVal R Net
        (fun w' ↦ traceRoyaltyBlockchain bitEncode4 (actions w') t) :=
    fun t w ↦ pcv_of_fst_eq ⟨0, Or.inl rfl⟩ R hRProp (hTraceFst t) w
  have hWallet : ∀ (a : Fin 4) (α : Fin 2) (t : ℕ) (x : Fin 4) (w : Bool × Bool),
      ∃ vx ∈ Net,
        w ∈ knows R x
          (publiclyCertifiedVal R Net
            (fun w' ↦ bitEncode4
              (a, α, t, bcOwnsBool (traceRoyaltyBlockchain bitEncode4 (actions w') t) a α))) ∧
        ∀ u ∈ Net,
          w ∈ knows R u
            (knowsVal R x
              (fun w' ↦ bitEncode4
                (a, α, t, bcOwnsBool (traceRoyaltyBlockchain bitEncode4 (actions w') t) a α))) := by
    intro a α t x w
    exact wallet_of_fst_eq 0 (Or.inl rfl) R hRProp
      (fun w₁ w₂ h ↦ congrArg (fun c ↦ bitEncode4 (a, α, t, bcOwnsBool c a α))
        (hTraceFst t w₁ w₂ h)) x w
  have hSpec := blockchain_royalties_correctness_thm (R := R) (Net := Net) bitEncode4_injective
    actions hPCbc hWallet (true, true)
  -- Step-by-step trace evaluation at (true, true)
  have ht0 : traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 0 = [] :=
    traceRoyaltyBlockchain_zero _ _
  have hAct0 : actions (true, true) 0 = .reward 1 10 := rfl
  have hAct1 : actions (true, true) 1 = .deposit 3 10 := rfl
  have hAct2 : actions (true, true) 2 = .mint 2 0 := rfl
  have hAct3 : actions (true, true) 3 = .txOr 2 1 0 4 1 := rfl
  have hAct4 : actions (true, true) 4 = .txOr 1 3 0 5 2 := rfl
  have ht1 : traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 1 =
      appendBlock (Block.reward 1 10 1) [] := by
    rw [traceRoyaltyBlockchain_succ, ht0, hAct0, RoyaltyAction.toAction_reward,
      stepBlockchain_reward]
    exact rewardOp_of_nonneg [] 1 0 (by norm_num)
  have ht2 : traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 2 =
      appendBlock (Block.deposit 3 10 2)
        (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 1) := by
    rw [traceRoyaltyBlockchain_succ, hAct1, RoyaltyAction.toAction_deposit, stepBlockchain_deposit]
    exact depositOp_of_nonneg _ 3 1 (by norm_num)
  have hMintPre2 : mintPrecond (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 2) 0 := by
    rw [mintPrecond_def, ht2, appendBlock_def, bcOwnerHistory_append, ht1, appendBlock_def,
      bcOwnerHistory_def]
    simp [bcOwnerHistory_def]
  have ht3 : traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3 =
      appendBlock (Block.mint (mkOwnershipToken bitEncode4 2 0 3))
        (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 2) := by
    rw [traceRoyaltyBlockchain_succ, hAct2, RoyaltyAction.toAction_mint, stepBlockchain_mint]
    exact mintOp_of_precond bitEncode4 2 2 hMintPre2
  have hHist3 : bcOwnerHistory (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 0 =
      [2] := by
    rw [ht3, appendBlock_def, bcOwnerHistory_append, ht2, appendBlock_def, bcOwnerHistory_append,
      ht1, appendBlock_def, bcOwnerHistory_def]
    simp [bcOwnerHistory_def]
  have hOwns3 : bcOwns (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 2 0 := by
    rw [bcOwns_iff, hHist3]
    rfl
  have hOrig3 : bcOriginator? (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 0 =
      some 2 := by
    rw [bcOriginator?_def, hHist3]
    rfl
  have hBal3_1 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 1 = 10 := by
    rw [ht3, appendBlock_def, bcBalance_append, ht2, appendBlock_def, bcBalance_append, ht1,
      appendBlock_def, bcBalance_def, bcSales_def, bcPurchases_def]
    simp [bcBalance_def, bcSales_def, bcPurchases_def]
  have hBal3_2 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 2 = 0 := by
    rw [ht3, appendBlock_def, bcBalance_append, ht2, appendBlock_def, bcBalance_append, ht1,
      appendBlock_def, bcBalance_def, bcSales_def, bcPurchases_def]
    simp [bcBalance_def, bcSales_def, bcPurchases_def]
  have hBal3_3 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 3 = 10 := by
    rw [ht3, appendBlock_def, bcBalance_append, ht2, appendBlock_def, bcBalance_append, ht1,
      appendBlock_def, bcBalance_def, bcSales_def, bcPurchases_def]
    simp [bcBalance_def, bcSales_def, bcPurchases_def]
  have hPre3 : txOPrecond (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) 2 1 0 4 :=
    txOPrecond_iff.mpr ⟨hOwns3, by rw [hBal3_1]; norm_num⟩
  have ht4 : traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4 =
      appendBlock
        (Block.txOr (mkOwnershipToken bitEncode4 1 0 4) ⟨1, 2, 4 - 1, 4⟩ ⟨1, 2, 1, 4⟩)
        (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 3) := by
    rw [traceRoyaltyBlockchain_succ, hAct3, RoyaltyAction.toAction_txOr, stepBlockchain_txOr]
    exact txOrOp_of_precond bitEncode4 3 hPre3 hOrig3
  have hHist4 : bcOwnerHistory (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 0 =
      [2, 1] := by
    rw [ht4, appendBlock_def, bcOwnerHistory_append, hHist3, bcOwnerHistory_def]
    simp
  have hOwns4 : bcOwns (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 1 0 := by
    rw [bcOwns_iff, hHist4]
    rfl
  have hOrig4 : bcOriginator? (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 0 =
      some 2 := by
    rw [bcOriginator?_def, hHist4]
    rfl
  have hBal4_1 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 1 = 6 := by
    rw [ht4, bcBalance_appendBlock_txOr_buyer _ _ (by decide) (by decide), hBal3_1]
    norm_num
  have hBal4_2 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 2 = 4 := by
    rw [ht4, bcBalance_appendBlock_txOr_orig_of_eq_old _ _ (by decide), hBal3_2]
    norm_num
  have hBal4_3 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 3 = 10 := by
    rw [ht4, bcBalance_appendBlock_txOr, hBal3_3]
    simp
  have hPre4 : txOPrecond (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) 1 3 0 5 :=
    txOPrecond_iff.mpr ⟨hOwns4, by rw [hBal4_3]; norm_num⟩
  have ht5 : traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5 =
      appendBlock
        (Block.txOr (mkOwnershipToken bitEncode4 3 0 5) ⟨3, 1, 5 - 2, 5⟩ ⟨3, 2, 2, 5⟩)
        (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 4) := by
    rw [traceRoyaltyBlockchain_succ, hAct4, RoyaltyAction.toAction_txOr, stepBlockchain_txOr]
    exact txOrOp_of_precond bitEncode4 4 hPre4 hOrig4
  have hHist5 : bcOwnerHistory (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5) 0 =
      [2, 1, 3] := by
    rw [ht5, appendBlock_def, bcOwnerHistory_append, hHist4, bcOwnerHistory_def]
    simp
  have hOrig5 : bcOriginator? (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5) 0 =
      some 2 := by
    rw [bcOriginator?_def, hHist5]
    rfl
  have hOwns5 : bcOwns (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5) 3 0 := by
    rw [bcOwns_iff, hHist5]
    rfl
  have hBal5_2 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5) 2 = 6 := by
    rw [ht5, bcBalance_appendBlock_txOr_orig_of_ne _ _ (by decide) (by decide), hBal4_2]
    norm_num
  have hBal5_1 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5) 1 = 9 := by
    rw [ht5, bcBalance_appendBlock_txOr, hBal4_1]
    norm_num
  have hBal5_3 : bcBalance (traceRoyaltyBlockchain bitEncode4 (actions (true, true)) 5) 3 = 5 := by
    rw [ht5, bcBalance_appendBlock_txOr_buyer _ _ (by decide) (by decide), hBal4_3]
    norm_num
  exact ⟨R, hRefl, hSymm, hTrans, Net, bitEncode4, actions,
    ⟨0, Or.inl rfl, 1, Or.inr rfl, by decide⟩, hSpec, hOrig5, hHist5, hOwns5,
    hBal5_2, hBal5_1, hBal5_3⟩

end Papers.arxiv_2310_14600
