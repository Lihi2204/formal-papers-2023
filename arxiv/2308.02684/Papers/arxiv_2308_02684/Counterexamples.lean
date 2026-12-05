module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Fernandez de soto Guerrero,
   "The odd Hummer principle", arXiv:2308.02684 (v2), https://arxiv.org/abs/2308.02684v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_02684.Defs

/-!
# Counterexamples and Precision Witnesses for Formalization Notes

This module collects concrete fully-proved, standard-Lean-axioms counterexamples and non-vacuity
witnesses documenting the minor local discrepancies in `arXiv:2308.02684v2` analyzed in
`Papers/arxiv_2308_02684/README.md` (`## Formalization Notes`):

1. `counterexample_cato_faceUp_parity_literal` (`main.tex:L238`): on an even-sized deck (`6` cards),
   performing $\delta_2$ followed by a 1-card cut $\alpha \in \mathrm{catoSubgroup}\ 3$ leaves card
   `1` face-up at odd position `1` even though its original position was odd (`1`), showing why
   CATO shuffles preserve `cardParityBit` up to a uniform deck-wide cut-parity bit `b : Bool`
   (`catoSubgroup_le_uniformParitySubgroup`) rather than fixing `b = false`.
2. `counterexample_coro_tree_caulities_even_cato_literal` (`Corollary 6.1`,
`main.tex:L307-L313`): on `altRedBlackDeck 6`, both `1` and
   `cutOne 6` lie in `catoEvenGenSubgroup 6` and both leave position `1` (`Fin` index `0`, odd
   position) face-down, yet produce `.red` and `.black` respectively. Thus no single function of
   `(orientation, position parity)` alone determines color across all even-`n` CATO shuffles
   without the uniform deck-wide cut-parity bit `b` proved in `coro_tree_caulities_uniform` (by
   contrast, `coro_tree_caulities_odd` holds unconditionally with `b = false` for all odd-`n` DATO
   shuffles).
3. `counterexample_prop31_proof_beta0_one` (`main.tex:L177`): setting the `i = 0` factor to `1`
   instead of $\beta$ in $\prod_{i=0}^{k-2} \beta_i (\alpha \beta)^i \alpha^{-i}$ at `k = 2` on `4`
   cards gives `1 ≠ flipTop 4 2`, confirming $\beta_0 = \beta$ as written in the paper's explicit
   $k = 2, 4, 6$ formulas (`catoPrefixWord_eq`).
4. `counterexample_lambdaCut_single_oddHummer` (`Remark 5.3`, `main.tex:L288-L290`): on `5` cards
   with `l = 1`, a single `lambdaCut 5 1` places face-up card `\overline{1}` (originally odd
   position `1`) at odd position `5`, shifting `cardParityBit` uniformly to `true`
   (`lambdaCut_cardParityBit_odd`), whereas `omegaCut` and even products
   `lambdaCut n l₁ * lambdaCut n l₂` preserve `cardParityBit = false`.
5. `counterexample_gamma_j_proof_boundary_v2` (`Theorem 5.2`, `main.tex:L270-L274`,
   `arXiv:2308.02684v2`): the printed formula $\gamma_j(i) = i - j$ for $i \ge j$ and $n + 1 - i$
   for $i < j$ gives `i - j = 0` at the 1-based boundary `i = j = 2` on `5` cards under
   `dealComplete 5 2`, whereas card `2` (`Fin` index `1`) actually moves to 1-based position
   `4 = 5 + 1 - 2` (so the sharp boundary is `i > j` / `i ≤ j`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02684

/-- Counterexample to the literal prose remark in `main.tex:L238`: on a 6-card face-down deck,
`flipTop 6 2 * cutOne 6 ∈ catoSubgroup 3` leaves the card at 1-based position `1` (`Fin` index `0`,
odd) face-up while its original 1-based position was also `1` (odd). -/
theorem counterexample_cato_faceUp_parity_literal :
    ∃ g ∈ catoSubgroup 3,
      let A := shuffleDeck (initDeck 6) g
      (A 0).2 = true ∧ Odd ((0 : Fin 6).val + 1) ∧ Odd ((A 0).1.val + 1) := by
  refine ⟨flipTop 6 2 * cutOne 6, ?_, ?_, ⟨0, by decide⟩, ?_⟩
  · exact Subgroup.mul_mem _ (flipTop_mem_catoSubgroup (n := 3) ⟨1, rfl⟩ (by decide))
      (cutOne_mem_catoSubgroup 3)
  · decide
  · refine ⟨0, ?_⟩
    decide

/-- Counterexample to omitting the deck-wide cut-parity bit in the even-`n` CATO branch of
`Corollary 6.1` (`main.tex:L307-L313`, `arXiv:2308.02684v2`):
starting from the alternating face-down deck `altRedBlackDeck 6`, no function
`f : Bool → Bool → CardColor` of post-shuffle `(orientation, position parity)` alone recovers the
card color for all `g ∈ catoEvenGenSubgroup 6` (repaired sharply by
`coro_tree_caulities_uniform`). -/
theorem counterexample_coro_tree_caulities_even_cato_literal :
    ¬ ∃ f : Bool → Bool → CardColor,
      ∀ g ∈ catoEvenGenSubgroup 6, ∀ i : Fin 6,
        let A := shuffleDeck (altRedBlackDeck 6) g
        (A i).1 = f (A i).2 (decide (Even (i.val + 1))) := by
  rintro ⟨f, hf⟩
  have h1_mem : (1 : SignedPerm 6) ∈ catoEvenGenSubgroup 6 :=
    Subgroup.one_mem _
  have hc_mem : cutOne 6 ∈ catoEvenGenSubgroup 6 :=
    cutOne_mem_catoEvenGenSubgroup 6
  have h1 := hf 1 h1_mem 0
  have hc := hf (cutOne 6) hc_mem 0
  dsimp only at h1 hc
  have h1_col : (shuffleDeck (altRedBlackDeck 6) 1 0).1 = .red := by decide
  have hc_col : (shuffleDeck (altRedBlackDeck 6) (cutOne 6) 0).1 = .black := by decide
  have h1_ori : (shuffleDeck (altRedBlackDeck 6) 1 0).2 = false := by decide
  have hc_ori : (shuffleDeck (altRedBlackDeck 6) (cutOne 6) 0).2 = false := by decide
  rw [h1_col, h1_ori] at h1
  rw [hc_col, hc_ori] at hc
  have heq : CardColor.red = CardColor.black := h1.trans hc.symm
  exact absurd heq (by decide)

/-- Non-vacuity witness confirming the standing hypotheses of `Corollary 6.1`
(`main.tex:L307-L313`, `arXiv:2308.02684v2`) on
`altRedBlackDeck 6` and `catoEvenGenSubgroup 6` are jointly inhabited by non-trivial shuffles. -/
theorem nonvacuous_coro_tree_caulities_even_cato :
    ∃ g ∈ catoEvenGenSubgroup 6,
      g ≠ 1 ∧
      (∀ i : Fin 6, (altRedBlackDeck 6 i).2 = false) ∧
      (∀ i : Fin 6,
        (altRedBlackDeck 6 i).1 = if Even (i.val + 1) then .black else .red) := by
  refine ⟨cutOne 6, cutOne_mem_catoEvenGenSubgroup 6, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro h
  have happ : (cutOne 6).perm 0 = (1 : SignedPerm 6).perm 0 :=
    congrArg (fun x : SignedPerm 6 ↦ x.perm 0) h
  exact absurd happ (by decide)

/-- Witness for the `i = 0` factor convention in the proof of `Proposition 3.1`
(`main.tex:L177`): at `k = 2` on `4` cards, setting
$\beta_0 = 1$ yields `1`, which is distinct from `flipTop 4 2` ($\delta_2 = \beta$). -/
theorem counterexample_prop31_proof_beta0_one :
    (1 : SignedPerm 4) ≠ flipTop 4 2 := by
  intro h
  have happ : (1 : SignedPerm 4).perm 0 = (flipTop 4 2).perm 0 :=
    congrArg (fun x : SignedPerm 4 ↦ x.perm 0) h
  exact absurd happ (by decide)

/-- Witness for `Remark 5.3` (`main.tex:L288-L290`, `arXiv:2308.02684v2`): on an odd deck of `5`
face-down cards with odd `l = 1`, a single `lambdaCut 5 1` produces `[2, 3, 4, 5, -1]`, placing
face-up card `\overline{1}` (originally odd position `1`) at odd position `5` (`Fin` index `4`),
so `cardParityBit` flips to `true` across the deck rather than remaining `false`. -/
theorem counterexample_lambdaCut_single_oddHummer :
    List.ofFn (fun i : Fin 5 ↦ (lambdaCut 5 1).signedVal i) = [2, 3, 4, 5, -1] ∧
      (lambdaCut 5 1).sign 4 = true ∧
      Odd ((4 : Fin 5).val + 1) ∧
      Odd (((lambdaCut 5 1).perm 4).val + 1) := by
  refine ⟨by decide, by decide, ⟨2, by decide⟩, ?_⟩
  refine ⟨0, ?_⟩
  decide

/-- Witness for the boundary discrepancy in the proof of `Theorem 5.2` (`main.tex:L270-L274`,
`arXiv:2308.02684v2`): the printed
case split `i - j` for `i ≥ j` and `n + 1 - i` for `i < j` gives `i - j = 0` at the 1-based
boundary `i = j = 2` on `n = 5` cards, whereas under `dealComplete 5 2` card `2` (`Fin` index `1`)
actually moves to 1-based position `4 = 5 + 1 - 2` (so the sharp boundary is `i > j` / `i ≤ j`). -/
theorem counterexample_gamma_j_proof_boundary_v2 :
    List.ofFn (fun k : Fin 5 ↦ (dealComplete 5 2).signedVal k) = [3, 4, 5, 2, 1] ∧
      ((dealComplete 5 2)⁻¹.perm 1).val + 1 = 4 ∧
      ((dealComplete 5 2).perm 3).val + 1 = 2 ∧
      (2 : ℕ) - 2 = 0 := by
  decide

end Papers.arxiv_2308_02684
