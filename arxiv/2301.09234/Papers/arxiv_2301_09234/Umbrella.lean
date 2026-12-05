module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.TwoWayDFT
public import Papers.arxiv_2301_09234.PrefixLookahead
public import Papers.arxiv_2301_09234.Lookahead
public import Papers.arxiv_2301_09234.CrossingDFA
public import Papers.arxiv_2301_09234.LocalVisits
public import Papers.arxiv_2301_09234.FlatMapIdx
public import Papers.arxiv_2301_09234.CopylessSST
public import Papers.arxiv_2301_09234.Composition
public import Papers.arxiv_2301_09234.PrefixSST
public import Papers.arxiv_2301_09234.RozoyPumping
public import Papers.arxiv_2301_09234.RegularClosure
public import Papers.arxiv_2301_09234.Pebble
public import Papers.arxiv_2301_09234.Innsq
public import Papers.arxiv_2301_09234.InnsqHelpers
public import Papers.arxiv_2301_09234.InnsqRefutation
public import Papers.arxiv_2301_09234.BlindPoly
public import Papers.arxiv_2301_09234.BlindMin
public import Papers.arxiv_2301_09234.PartialLookahead
public import Papers.arxiv_2301_09234.PebbleMachine
public import Papers.arxiv_2301_09234.PebbleMachineBack
public import Papers.arxiv_2301_09234.PebbleMachineEquiv
public import Papers.arxiv_2301_09234.FOInterpretation
public import Papers.arxiv_2301_09234.PsiInterp
public import Papers.arxiv_2301_09234.FOExamples
public import Papers.arxiv_2301_09234.PsiLiteral
public import Papers.arxiv_2301_09234.MacroTree
public import Papers.arxiv_2301_09234.BridgeTheorem
public import Papers.arxiv_2301_09234.HD0LBound
public import Papers.arxiv_2301_09234.EngelfrietBase
public import Papers.arxiv_2301_09234.PebbleTree
public import Papers.arxiv_2301_09234.PebbleTreeZipper
public import Papers.arxiv_2301_09234.PebbleTreeInner
public import Papers.arxiv_2301_09234.PebbleTreeDecomp
public import Papers.arxiv_2301_09234.PebbleTreeString
public import Papers.arxiv_2301_09234.FactorForest
public import Papers.arxiv_2301_09234.OrderBands
public import Papers.arxiv_2301_09234.PebbleComb
public import Papers.arxiv_2301_09234.FOIndiscern
public import Papers.arxiv_2301_09234.FOActiveTypes
public import Papers.arxiv_2301_09234.FOMono
public import Papers.arxiv_2301_09234.FOBands
public import Papers.arxiv_2301_09234.FOFormulas
public import Papers.arxiv_2301_09234.FOPlanFormulas
public import Papers.arxiv_2301_09234.FORectEval
public import Papers.arxiv_2301_09234.FOBlockAlgebra
public import Papers.arxiv_2301_09234.FOChainExtract
public import Papers.arxiv_2301_09234.FOPlanComplete
public import Papers.arxiv_2301_09234.FORectStep
public import Papers.arxiv_2301_09234.FOBandStep
public import Papers.arxiv_2301_09234.FOToPebble

/-!
# Refutations of Pebble Minimization via Output Languages

Complete Lean 4 formalization of Sandra Kiefer, Lê Thành Dũng Nguyên, and Cécilia Pradic,
*"Refutations of pebble minimization via output languages"* (`arXiv:2301.09234`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorems or custom axioms.

## Main results

- **Inner squaring (`Innsq`, `InnsqRefutation`, `RozoyPumping`)**:
  - `innsq_mem_pebble_three`: `innsq ∈ Pebble 3` (`exa:innsq-pebble`).
  - `regular_image_pumping`: Rozoy's pumping lemma for regular images (`lem:2dftoutpump`).
  - `exists_regularImage_of_innsq_pebble_two`: Claim `clm:reg-image-right-shape`.
  - `innsq_not_mem_pebble_two`: `innsq ∉ Pebble 2` (`thm:counterexample`).
- **Pebble machines & polyblind minimization (`PebbleMachineEquiv`, `BlindMin`)**:
  - `mem_pebble_iff_pebbleTransducer`: equivalence of `Pebble k` with `k`-pebble transducers.
  - `mem_blind_iff_poly_growth`: blind pebble minimization (`thm:blind-min`).
  - `innsq_not_polyblind`: `innsq` is not polyblind (`cor:innsq-not-polyblind`).
- **2D FO interpretations (`FOInterpretation`, `FOExamples`, `FOToPebble`)**:
  - `innsqInterp_eval` & `innsqInterp_isTwoSorted`: repaired two-sorted 2D FO interpretation for
    `innsq` (`exa:innsq-interp`), paired with counterexample `innsqInterpLiteral_eval_ne_innsq`.
  - `polyblind_conjecture_refutation`: refutation of the polyblind conjecture
    (`thm:polyblind-refutation`).
  - `twoDimFOInterp_polyregular`: every 2D FO interpretation computes a quadratic-growth
    polyregular function (`thm:interp-polyreg`).
- **Unbounded pebble non-minimization via macro tree transducers
  (`MacroTree`, `BridgeTheorem`, `PsiInterp`, `EngelfrietBase`, `PebbleTreeDecomp`,
  `PebbleTreeString`, `FOToPebble`)**:
  - `isSOMTTPow_one_iff`: `SO(MTT^1)` via top-down tree transducers with regular lookahead
    (`clm:clarification-mtt`).
  - `bridge_theorem`: bridge theorem for `d`-complete output languages (`thm:bridge`).
  - `psiInterp_isDComplete` & `psiInterp_isTwoSorted`: repaired `Ψ`-construction
    (`lem:engelfrieteries`), paired with counterexample `psiInterpLiteral_not_isDComplete`.
  - `engelfrieteries_theorem`: 2D FO interpretations separating `Image(SO(MTT^k))` for all `k ≥ 1`
    (`thm:engelfrieteries`).
  - `pebble_tree_to_mtt`: `k`-pebble tree transducers inside `MTT^k` (`thm:pebble-to-macro`).
  - `iterInterp_polyregular_not_pebble` & `pebble_minimization_refutation`: for every `k ≥ 1`, a
    quadratic-growth polyregular function whose output language is outside `Image(Pebble k)`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Non-degenerate intended-domain witnesses -/

/-- Concrete intended-domain witness for `innsq`, `innsq_mem_pebble_three`,
`innsq_not_mem_pebble_two`, `innsq_not_polyblind`, and `innsqInterp` on the 3-letter alphabet
`InnsqAlpha` (`|InnsqAlpha| = 3`) and a 6-letter word with two `#` delimiters. -/
theorem witness_innsq_summary :
    Fintype.card InnsqAlpha = 3 ∧
    innsq [.a, .b, .hash, .b, .hash, .a] = [.a, .b, .a, .b, .hash, .b, .b, .hash, .a, .a] ∧
    innsq ∈ Pebble 3 ∧
    innsq ∉ Pebble 2 ∧
    (∀ ℓ : ℕ, innsq ∉ Blind ℓ) ∧
    innsqInterp.IsTwoSorted ∧
    innsqInterp.eval = innsq :=
  ⟨by decide, rfl, innsq_mem_pebble_three, innsq_not_mem_pebble_two, innsq_not_polyblind,
   innsqInterp_isTwoSorted, innsqInterp_eval⟩

/-- Concrete intended-domain witness for `mem_pebble_iff_pebbleTransducer` and
`mem_blind_iff_poly_growth` on `List.reverse : List Bool → List Bool` over the 2-letter alphabet
`Bool`. -/
theorem witness_reverse_blind_and_pebble :
    Fintype.card Bool = 2 ∧
    IsPebbleTransducerFun 1 le_rfl (List.reverse : List Bool → List Bool) ∧
    (List.reverse : List Bool → List Bool) ∈ Blind 1 ∧
    ((∃ ℓ : ℕ, (List.reverse : List Bool → List Bool) ∈ Blind ℓ) ∧
      (∃ C : ℕ, ∀ w : List Bool, w.reverse.length ≤ C * w.length ^ 1)) := by
  have hreg : IsRegularFun (List.reverse : List Bool → List Bool) := IsRegularFun.reverse
  have hpeb : (List.reverse : List Bool → List Bool) ∈ Pebble 1 := by
    rw [pebble_one_eq_isRegularFun]; exact hreg
  have hbl : (List.reverse : List Bool → List Bool) ∈ Blind 1 := hreg.mem_blind_one
  exact ⟨by decide, (mem_pebble_iff_pebbleTransducer le_rfl _).1 hpeb, hbl,
    (mem_blind_iff_poly_growth (k := 1)).1 hbl⟩

/-- Concrete intended-domain witness for `twoDimFOInterp_polyregular`, `psiInterp_isDComplete`,
and `psiInterp_isTwoSorted` on `innsqInterp` (`|InnsqAlpha| = 3`, `|Option InnsqAlpha| = 4`,
`|InnsqAlpha ⊕ PsiSep| = 5`). -/
theorem witness_innsqInterp_polyregular_and_psi :
    Fintype.card (Option InnsqAlpha) = 4 ∧
    Fintype.card (InnsqAlpha ⊕ PsiSep) = 5 ∧
    IsPolyregular innsqInterp.eval ∧
    (∀ u : List InnsqAlpha, (innsqInterp.eval u).length ≤ u.length ^ 2) ∧
    (psiInterp innsqInterp).IsTwoSorted ∧
    IsDComplete innsqInterp.image (psiInterp innsqInterp).image :=
  ⟨by decide, by decide,
   (twoDimFOInterp_polyregular innsqInterp).1,
   (twoDimFOInterp_polyregular innsqInterp).2,
   psiInterp_isTwoSorted innsqInterp innsqInterp_isTwoSorted,
   psiInterp_isDComplete innsqInterp⟩

/-- Concrete intended-domain witness for `iterInterp_polyregular_not_pebble` and
`pebble_minimization_refutation` at `k = 2` (`|iterInputAlpha 1| = 2`, `|iterOutputAlpha 1| = 4`)
and `k = 3` (`|iterInputAlpha 2| = 3`, `|iterOutputAlpha 2| = 6`). -/
theorem witness_pebble_minimization_refutation_two_three :
    Fintype.card (iterInputAlpha 1) = 2 ∧
    Fintype.card (iterOutputAlpha 1) = 4 ∧
    IsPolyregular (iterInterp 1).eval ∧
    (iterInterp 1).eval ∉ Pebble 2 ∧
    Fintype.card (iterInputAlpha 2) = 3 ∧
    Fintype.card (iterOutputAlpha 2) = 6 ∧
    IsPolyregular (iterInterp 2).eval ∧
    (iterInterp 2).eval ∉ Pebble 3 :=
  ⟨by decide, by decide,
   (iterInterp_polyregular_not_pebble (k := 2) (by omega)).1,
   (iterInterp_polyregular_not_pebble (k := 2) (by omega)).2.2.1,
   by decide, by decide,
   (iterInterp_polyregular_not_pebble (k := 3) (by omega)).1,
   (iterInterp_polyregular_not_pebble (k := 3) (by omega)).2.2.1⟩

end Papers.arxiv_2301_09234

end
