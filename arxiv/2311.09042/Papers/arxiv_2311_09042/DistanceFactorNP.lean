module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.DistanceFactorGadget
public import Papers.arxiv_2311_09042.DistanceFactorPoly

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear-Palette $d = 2$ Reduction, Theorem 5, Witnesses, and Section 3 Erratum

Completes Problem 4 (`d$d$c-$r$-fac`) and Theorem 5 (`main.tex:944-1055`) of Section 3 of Čada,
Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`):

- Proves `(2 * r - 1).choose (r - 1) ≥ 3` for all `r ≥ 2`.
- Constructs the computable `Fin`-indexed flattening `finHypergraphToBarGHGraph r hr H` of the
  Kneser gadget $\bar{G}_H^c$ onto `Fin (barGHNumVerts r H)` using at most `2 * r - 1` colours,
  reducing `kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1))` in polynomial time
  to both `distanceColoredTwoRFactorLinearPaletteLanguage r` and
  `distanceColoredRFactorLanguage 2 r`.
- Establishes unconditional $\mathrm{NP}$-completeness (`IsNPComplete`) for all `d ≥ 2, r ≥ 2` and
  linear-palette `d = 2` (Theorem 5), $\mathrm{P} = \mathrm{NP}$ collapse corollaries, Petersen
  `KG(5, 2)` and tripartite non-vacuity witnesses, and the Section 3 `X ∩ Y` erratum.

## Main declarations

- `Papers.arxiv_2311_09042.choose_two_mul_sub_one_ge_three`,
  `Papers.arxiv_2311_09042.finHypergraphToBarGHGraph`,
  `Papers.arxiv_2311_09042.finHypergraphToBarGHGraph_palette_le`,
  `Papers.arxiv_2311_09042.finHypergraphToBarGHGraph_mem_iff`,
  `Papers.arxiv_2311_09042.finHypergraphToBarGHGraph_mem_two_iff`,
  `Papers.arxiv_2311_09042.computableInPolyTime_finHypergraphToBarGHGraph`: `Fin`-indexed
  Kneser gadget construction, correctness, and polynomial-time computability.
- `Papers.arxiv_2311_09042.polyTimeManyOneReducible_kRegular_distanceColoredTwoLinearPalette`,
  `Papers.arxiv_2311_09042.polyTimeManyOneReducible_kRegular_distanceColoredTwo`,
  `Papers.arxiv_2311_09042.isNPComplete_distanceColoredTwoRFactorLinearPaletteLanguage`,
  `Papers.arxiv_2311_09042.isNPComplete_distanceColoredRFactorLanguage`,
  `Papers.arxiv_2311_09042.inP_distanceColoredRFactorLanguage_iff_eq`,
  `Papers.arxiv_2311_09042.inP_distanceColoredTwoRFactorLinearPaletteLanguage_iff_eq`: Theorem 5
  and $\mathrm{P} = \mathrm{NP}$ collapse corollaries.
- `Papers.arxiv_2311_09042.petersen_mem_distanceColoredTwoRFactorLinearPaletteLanguage`,
  `Papers.arxiv_2311_09042.distanceColoredTwoLinearPalette_witness_separation`,
  `Papers.arxiv_2311_09042.distanceColoredRFactor_witness_separation`,
  `Papers.arxiv_2311_09042.kneser_inter_complement_card_eq`: Petersen witness, non-vacuity
  witness separations, and Section 3 index-complement erratum (`main.tex:1004-1006`).

## Source correspondence

- Section 3 (`main.tex:927-1055`, Theorem 5).

## Formalization Notes

- In `main.tex:1004-1006`, the canonical colouring formula for $\bar{G}_H^c$ writes
  $[2r - 1] \setminus (X \cap Y)$ instead of $[2r - 1] \setminus (X \cup Y)$;
  `kneser_inter_complement_card_eq` proves $|[2r - 1] \setminus (X \cap Y)| = 2r - 1 \ge 3$ for
  disjoint `(r - 1)`-subsets (`r ≥ 2`), while `card_univ_sdiff_union_eq_one` establishes the
  intended unique colour outside $X \cup Y$.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Computability

/-! ### Section 1: Flattening $\bar{G}_H^c$ onto `Fin` and Correctness -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-- For every `r ≥ 2`, the Kneser regularity `(2 * r - 1).choose (r - 1)` is at least `3`. -/
lemma choose_two_mul_sub_one_ge_three {r : ℕ} (hr : 2 ≤ r) :
    3 ≤ (2 * r - 1).choose (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => decide
  | succ m ih =>
    have hprev : 3 ≤ (2 * (m + 2) - 1).choose (m + 2 - 1) := ih (by omega)
    have h1 : 2 * (m + 1 + 2) - 1 = (2 * (m + 2) - 1 + 1) + 1 := by omega
    have h2 : m + 1 + 2 - 1 = (m + 2 - 1) + 1 := by omega
    have hle1 : (2 * (m + 2) - 1).choose (m + 2 - 1) ≤
        (2 * (m + 2) - 1 + 1).choose ((m + 2 - 1) + 1) := by
      rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    have hle2 : (2 * (m + 2) - 1 + 1).choose ((m + 2 - 1) + 1) ≤
        ((2 * (m + 2) - 1 + 1) + 1).choose ((m + 2 - 1) + 1) :=
      Nat.choose_le_succ _ _
    rw [h1, h2]
    exact hprev.trans (hle1.trans hle2)

private lemma choose_two_mul_sub_one_pos (r : ℕ) :
    0 < (2 * r - 1).choose (r - 1) :=
  Nat.choose_pos (by omega)

private lemma not_disjoint_self_kVert {r : ℕ} (hr : 2 ≤ r) (X : KVert r) :
    ¬ Disjoint X.1 X.1 := by
  intro h; have hc := X.2; rw [Disjoint.eq_bot_of_self h] at hc; simp at hc; omega

private def barGHNumVerts (r : ℕ) (H : FinHypergraph3) : ℕ :=
  2 * (H.1 * ((2 * r - 1).choose (r - 1)) * ((2 * r - 1).choose (r - 1))) + finNumEdges H

private lemma lin3_q_lt {ρ n m : ℕ} (x : Fin n) (i a : Fin ρ) :
    (x.1 * ρ + i.1) * ρ + a.1 < n * ρ * ρ ∧
    (x.1 * ρ + i.1) * ρ + a.1 < 2 * (n * ρ * ρ) + m := by
  have h1 : x.1 * ρ + i.1 < n * ρ := by
    calc x.1 * ρ + i.1 < x.1 * ρ + ρ := Nat.add_lt_add_left i.2 _
      _ = (x.1 + 1) * ρ := by rw [Nat.add_one_mul]
      _ ≤ n * ρ := Nat.mul_le_mul_right _ x.2
  have h2 : (x.1 * ρ + i.1) * ρ + a.1 < n * ρ * ρ := by
    calc (x.1 * ρ + i.1) * ρ + a.1 < (x.1 * ρ + i.1) * ρ + ρ := Nat.add_lt_add_left a.2 _
      _ = (x.1 * ρ + i.1 + 1) * ρ := by rw [Nat.add_one_mul]
      _ ≤ n * ρ * ρ := Nat.mul_le_mul_right _ h1
  exact ⟨h2, by omega⟩

private lemma barFlat_e_lt {r : ℕ} (H : FinHypergraph3) (e : H.2.edges) :
    2 * (H.1 * ((2 * r - 1).choose (r - 1)) * ((2 * r - 1).choose (r - 1))) +
        ((finEdgeEquiv H).symm e).1 <
      barGHNumVerts r H := by
  have he := ((finEdgeEquiv H).symm e).2
  have hcard := finNumEdges_eq_card H
  dsimp only [barGHNumVerts]; omega

private def barFlattenEquiv (r : ℕ) (H : FinHypergraph3) :
    BarGHVert (Fin H.1) r H.2 ≃ Fin (barGHNumVerts r H) where
  toFun
    | .qVert x i X =>
      ⟨(x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) +
          ((centralIsoCanonical r).symm X).1,
        (lin3_q_lt x i ((centralIsoCanonical r).symm X)).2⟩
    | .qBarVert x i X =>
      ⟨H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) +
          ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) +
            ((centralIsoCanonical r).symm X).1),
        by
          have hq := (lin3_q_lt (m := finNumEdges H) x i ((centralIsoCanonical r).symm X)).1
          dsimp only [barGHNumVerts]; omega⟩
    | .edgeVert e =>
      ⟨2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
          ((finEdgeEquiv H).symm e).1,
        barFlat_e_lt H e⟩
  invFun idx :=
    let ρ := (2 * r - 1).choose (r - 1)
    let qOff := H.1 * ρ * ρ
    if h1 : idx.1 < qOff then
      have hρ : 0 < ρ := choose_two_mul_sub_one_pos r
      have hq : idx.1 / ρ < H.1 * ρ := (Nat.div_lt_iff_lt_mul hρ).mpr h1
      .qVert ⟨(idx.1 / ρ) / ρ, (Nat.div_lt_iff_lt_mul hρ).mpr hq⟩
        ⟨(idx.1 / ρ) % ρ, Nat.mod_lt _ hρ⟩
        (centralIsoCanonical r ⟨idx.1 % ρ, Nat.mod_lt _ hρ⟩)
    else if h2 : idx.1 < 2 * qOff then
      have hρ : 0 < ρ := choose_two_mul_sub_one_pos r
      let q := idx.1 - qOff
      have hq0 : q < qOff := by omega
      have hq : q / ρ < H.1 * ρ := (Nat.div_lt_iff_lt_mul hρ).mpr hq0
      .qBarVert ⟨(q / ρ) / ρ, (Nat.div_lt_iff_lt_mul hρ).mpr hq⟩
        ⟨(q / ρ) % ρ, Nat.mod_lt _ hρ⟩
        (centralIsoCanonical r ⟨q % ρ, Nat.mod_lt _ hρ⟩)
    else
      have he : idx.1 - 2 * qOff < #H.2.edges := by
        have hlt := idx.2
        dsimp only [barGHNumVerts] at hlt
        dsimp only [qOff, ρ] at h2 ⊢
        rw [← finNumEdges_eq_card H]; omega
      .edgeVert (finEdgeEquiv H ⟨idx.1 - 2 * qOff, he⟩)
  left_inv u := by
    have hρ : 0 < (2 * r - 1).choose (r - 1) := choose_two_mul_sub_one_pos r
    cases u with
    | qVert x i X =>
      let a := (centralIsoCanonical r).symm X
      have h1 : (x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1 <
          H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) :=
        (lin3_q_lt (m := 0) x i a).1
      dsimp only
      rw [dite_eq_left h1]
      have hdiv1 : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) *
          (2 * r - 1).choose (r - 1) + a.1) / (2 * r - 1).choose (r - 1) =
          x.1 * (2 * r - 1).choose (r - 1) + i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt a.2, Nat.zero_add]
      have hmod1 : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) *
          (2 * r - 1).choose (r - 1) + a.1) % (2 * r - 1).choose (r - 1) = a.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      congr 1
      · apply Fin.ext; dsimp only; rw [hdiv1]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt i.2, Nat.zero_add]
      · apply Fin.ext; dsimp only; rw [hdiv1]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      · rw [show (⟨_, Nat.mod_lt _ hρ⟩ : Fin ((2 * r - 1).choose (r - 1))) = a from
          Fin.ext hmod1]
        exact (centralIsoCanonical r).apply_symm_apply X
    | qBarVert x i X =>
      let a := (centralIsoCanonical r).symm X
      have hq := (lin3_q_lt (m := 0) x i a).1
      have h1 : ¬ (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) +
          ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) <
          H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) := by omega
      have h2 : H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) +
          ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) <
          2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) := by omega
      dsimp only
      rw [dite_eq_right h1, dite_eq_left h2]
      have hsub : H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) +
          ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) -
          H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) =
          (x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1 := by omega
      have hdiv1 : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) *
          (2 * r - 1).choose (r - 1) + a.1) / (2 * r - 1).choose (r - 1) =
          x.1 * (2 * r - 1).choose (r - 1) + i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt a.2, Nat.zero_add]
      have hmod1 : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) *
          (2 * r - 1).choose (r - 1) + a.1) % (2 * r - 1).choose (r - 1) = a.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      congr 1
      · apply Fin.ext; dsimp only; rw [hsub, hdiv1]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt i.2, Nat.zero_add]
      · apply Fin.ext; dsimp only; rw [hsub, hdiv1]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      · rw [show (⟨_, Nat.mod_lt _ hρ⟩ : Fin ((2 * r - 1).choose (r - 1))) = a from
          Fin.ext (by dsimp only; rw [hsub, hmod1])]
        exact (centralIsoCanonical r).apply_symm_apply X
    | edgeVert e =>
      have h1 : ¬ (2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
          ((finEdgeEquiv H).symm e).1 <
          H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) := by omega
      have h2 : ¬ (2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
          ((finEdgeEquiv H).symm e).1 <
          2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1))) := by omega
      dsimp only
      rw [dite_eq_right h1, dite_eq_right h2]
      congr 1
      have hsub : 2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
          ((finEdgeEquiv H).symm e).1 -
          2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) =
          ((finEdgeEquiv H).symm e).1 := by omega
      rw [show (⟨_, _⟩ : Fin (#H.2.edges)) = (finEdgeEquiv H).symm e from Fin.ext hsub]
      exact (finEdgeEquiv H).apply_symm_apply e
  right_inv idx := by
    dsimp only
    by_cases h1 : idx.1 < H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)
    · rw [dite_eq_left h1]
      apply Fin.ext; dsimp only
      rw [(centralIsoCanonical r).symm_apply_apply]; dsimp only
      have hdm1 : (idx.1 / (2 * r - 1).choose (r - 1)) / (2 * r - 1).choose (r - 1) *
            (2 * r - 1).choose (r - 1) +
            (idx.1 / (2 * r - 1).choose (r - 1)) % (2 * r - 1).choose (r - 1) =
          idx.1 / (2 * r - 1).choose (r - 1) := by
        rw [Nat.mul_comm _ ((2 * r - 1).choose (r - 1)), Nat.div_add_mod]
      rw [hdm1, Nat.mul_comm _ ((2 * r - 1).choose (r - 1)), Nat.div_add_mod]
    · by_cases h2 : idx.1 < 2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1))
      · rw [dite_eq_right h1, dite_eq_left h2]
        apply Fin.ext; dsimp only
        rw [(centralIsoCanonical r).symm_apply_apply]; dsimp only
        have hdm1 : ((idx.1 - H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) /
              (2 * r - 1).choose (r - 1)) / (2 * r - 1).choose (r - 1) *
              (2 * r - 1).choose (r - 1) +
            ((idx.1 - H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) /
              (2 * r - 1).choose (r - 1)) % (2 * r - 1).choose (r - 1) =
            (idx.1 - H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) /
              (2 * r - 1).choose (r - 1) := by
          rw [Nat.mul_comm _ ((2 * r - 1).choose (r - 1)), Nat.div_add_mod]
        have hdm2 : ((idx.1 - H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) /
              (2 * r - 1).choose (r - 1)) * (2 * r - 1).choose (r - 1) +
            (idx.1 - H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) %
              (2 * r - 1).choose (r - 1) =
            idx.1 - H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) := by
          rw [Nat.mul_comm _ ((2 * r - 1).choose (r - 1)), Nat.div_add_mod]
        rw [hdm1, hdm2]; omega
      · rw [dite_eq_right h1, dite_eq_right h2]
        apply Fin.ext; dsimp only
        rw [(finEdgeEquiv H).symm_apply_apply]; dsimp only; omega

private def barFlattenGraph (r : ℕ) (hr : 2 ≤ r) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1)) :
    SimpleGraph (Fin (barGHNumVerts r H)) :=
  (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).map
    (barFlattenEquiv r H).toEmbedding

private def barFlattenColoring (r : ℕ) (hr : 2 ≤ r) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1)) :
    (barFlattenGraph r hr hreg).EdgeLabeling (Fin (2 * r - 1)) :=
  fun ed ↦ barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
    ⟨Sym2.map (barFlattenEquiv r H).symm ed.1, by
      rcases ed with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        obtain ⟨a, b, hab, rfl, rfl⟩ :=
          (SimpleGraph.map_adj ..).mp ((barFlattenGraph r hr hreg).mem_edgeSet.mp hs)
        simpa [Equiv.symm_apply_apply] using
          (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr hab⟩

private def barFlattenIso (r : ℕ) (hr : 2 ≤ r) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1)) :
    barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r) ≃g
      barFlattenGraph r hr hreg where
  toEquiv := barFlattenEquiv r H
  map_rel_iff' {u v} := by
    change ((barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).map
      (barFlattenEquiv r H).toEmbedding).Adj (barFlattenEquiv r H u) (barFlattenEquiv r H v) ↔ _
    constructor
    · intro h
      obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj ..).mp h
      rw [(barFlattenEquiv r H).injective ha, (barFlattenEquiv r H).injective hb] at hab
      exact hab
    · intro h; exact (SimpleGraph.map_adj ..).mpr ⟨u, v, h, rfl, rfl⟩

private def barBotEdgeColoring : (⊥ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 0) :=
  fun e ↦ False.elim (by simpa using e.2)

/-- Computable `Fin`-indexed Kneser gadget graph $\bar{G}_H^c$ (`main.tex:965-1009`) using at most
`2 * r - 1` colours; non-`(2 * r - 1).choose (r - 1)`-regular inputs map to the `1`-vertex
empty graph `⊥` (with `0 ≤ 2 * r - 1` colours). -/
noncomputable def finHypergraphToBarGHGraph (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3) :
    FinEdgeColoredGraph :=
  if hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1) then
    ⟨barGHNumVerts r H, 2 * r - 1, barFlattenGraph r hr hreg, barFlattenColoring r hr hreg⟩
  else
    ⟨1, 0, ⊥, barBotEdgeColoring⟩

/-- `finHypergraphToBarGHGraph r hr H` always has colour palette size `≤ 2 * r - 1`. -/
lemma finHypergraphToBarGHGraph_palette_le {r : ℕ} (hr : 2 ≤ r) (H : FinHypergraph3) :
    (finHypergraphToBarGHGraph r hr H).2.1 ≤ 2 * r - 1 := by
  by_cases hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1)
  · rw [finHypergraphToBarGHGraph, dite_eq_left hreg]
  · rw [finHypergraphToBarGHGraph, dite_eq_right hreg]; dsimp only; omega

/-- Bidirectional correctness of `finHypergraphToBarGHGraph` (`main.tex:1021-1055`): for `2 ≤ r`,
`finHypergraphToBarGHGraph r hr H` lies in `distanceColoredTwoRFactorLinearPaletteLanguage r`
iff `H` is `((2 * r - 1).choose (r - 1))`-regular and admits a `1`-in-`3`-colouring. -/
theorem finHypergraphToBarGHGraph_mem_iff {r : ℕ} (hr : 2 ≤ r) (H : FinHypergraph3) :
    finHypergraphToBarGHGraph r hr H ∈ distanceColoredTwoRFactorLinearPaletteLanguage r ↔
      H ∈ kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1)) := by
  rw [mem_distanceColoredTwoRFactorLinearPaletteLanguage_iff,
    mem_kRegularHypergraphOneInThreeLanguage_iff]
  by_cases hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1)
  · have hEq : finHypergraphToBarGHGraph r hr H =
        ⟨barGHNumVerts r H, 2 * r - 1, barFlattenGraph r hr hreg,
          barFlattenColoring r hr hreg⟩ :=
      dite_eq_left hreg
    rw [hEq]; dsimp only
    rw [iff_true_intro (le_rfl : 2 * r - 1 ≤ 2 * r - 1), true_and, and_iff_right hreg]
    have hcol : ∀ {u₁ v₁ u₂ v₂ : BarGHVert (Fin H.1) r H.2}
        (h₁ : (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).Adj u₁ v₁)
        (h₂ : (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).Adj u₂ v₂),
        barFlattenColoring r hr hreg
            ⟨s(barFlattenIso r hr hreg u₁, barFlattenIso r hr hreg v₁),
              (barFlattenGraph r hr hreg).mem_edgeSet.mpr
                (((barFlattenIso r hr hreg).map_adj_iff).mpr h₁)⟩ =
          barFlattenColoring r hr hreg
            ⟨s(barFlattenIso r hr hreg u₂, barFlattenIso r hr hreg v₂),
              (barFlattenGraph r hr hreg).mem_edgeSet.mpr
                (((barFlattenIso r hr hreg).map_adj_iff).mpr h₂)⟩ ↔
          barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
              ⟨s(u₁, v₁),
                (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                  h₁⟩ =
            barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
              ⟨s(u₂, v₂),
                (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                  h₂⟩ := fun {u₁ v₁ u₂ v₂} h₁ h₂ ↦ by
      have hstep : ∀ {u v : BarGHVert (Fin H.1) r H.2}
          (h : (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).Adj u v),
          barFlattenColoring r hr hreg
              ⟨s(barFlattenIso r hr hreg u, barFlattenIso r hr hreg v),
                (barFlattenGraph r hr hreg).mem_edgeSet.mpr
                  (((barFlattenIso r hr hreg).map_adj_iff).mpr h)⟩ =
            barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
              ⟨s(u, v),
                (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                  h⟩ := fun {u v} h ↦ by
        change barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
          ⟨Sym2.map (barFlattenEquiv r H).symm s(barFlattenEquiv r H u, barFlattenEquiv r H v),
            _⟩ = _
        congr 1; apply Subtype.ext; simp [(barFlattenEquiv r H).symm_apply_apply]
      rw [hstep h₁, hstep h₂]
    exact (hasDistanceColoredFFactor_congr (barFlattenIso r hr hreg) hcol (fun _ ↦ rfl)).trans
      (hasDistanceColoredFFactor_barGHGraph_iff hr H.2 (finIncOrd H hreg) (centralIsoCanonical r))
  · have hEq : finHypergraphToBarGHGraph r hr H = ⟨1, 0, ⊥, barBotEdgeColoring⟩ :=
      dite_eq_right hreg
    rw [hEq]
    exact iff_of_false (fun h ↦ not_hasDistanceColoredFFactor_bot hr _ h.2) (fun h ↦ hreg h.1)

lemma finHypergraphToBarGHGraph_mem_two_iff {r : ℕ} (hr : 2 ≤ r) (H : FinHypergraph3) :
    finHypergraphToBarGHGraph r hr H ∈ distanceColoredRFactorLanguage 2 r ↔
      H ∈ kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1)) := by
  rw [← finHypergraphToBarGHGraph_mem_iff hr H,
    mem_distanceColoredTwoRFactorLinearPaletteLanguage_iff,
    mem_distanceColoredRFactorLanguage_iff]
  exact ⟨fun h ↦ ⟨finHypergraphToBarGHGraph_palette_le hr H, h⟩, fun h ↦ h.2⟩

/-! ### Section 2: Polynomial-Time Computability of `finHypergraphToBarGHGraph` -/

private def kA0 (r : ℕ) (hr : 2 ≤ r) : ℕ :=
  ((centralIsoCanonical r).symm (kneserA0 r hr)).1

private def kB0 (r : ℕ) (hr : 2 ≤ r) : ℕ :=
  ((centralIsoCanonical r).symm (kneserB0 r hr)).1

private def kgEdgeCode (r : ℕ) (hr : 2 ≤ r) (a b : ℕ) : ℕ :=
  if h : a < (2 * r - 1).choose (r - 1) ∧ b < (2 * r - 1).choose (r - 1) then
    let A := centralIsoCanonical r ⟨a, h.1⟩
    let B := centralIsoCanonical r ⟨b, h.2⟩
    if hd : Disjoint A.1 B.1 then (kneserMissing r hr A B hd).1 + 1 else 0
  else 0

private lemma poly_kgEdgeCode {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (r : ℕ) (hr : 2 ≤ r) {fi fj : α → ℕ}
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ kgEdgeCode r hr (fi x) (fj x)) := by
  refine (computableInPolyTime_bounded2 ((2 * r - 1).choose (r - 1))
    ((2 * r - 1).choose (r - 1)) (kgEdgeCode r hr) hi hj).of_eq fun x ↦ ?_
  by_cases h : fi x < (2 * r - 1).choose (r - 1) ∧ fj x < (2 * r - 1).choose (r - 1)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, kgEdgeCode, dite_eq_right h]

private lemma kneserMissing_congr {r : ℕ} (hr : 2 ≤ r) {A₁ A₂ B₁ B₂ : KVert r}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (h₁ : Disjoint A₁.1 B₁.1) (h₂ : Disjoint A₂.1 B₂.1) :
    kneserMissing r hr A₁ B₁ h₁ = kneserMissing r hr A₂ B₂ h₂ := by
  subst hA hB; rfl

private lemma kgEdgeCode_eq_add_one {r : ℕ} (hr : 2 ≤ r) (A B : KVert r) (hd : Disjoint A.1 B.1) :
    kgEdgeCode r hr ((centralIsoCanonical r).symm A).1 ((centralIsoCanonical r).symm B).1 =
      (kneserMissing r hr A B hd).1 + 1 := by
  have h1 := ((centralIsoCanonical r).symm A).2
  have h2 := ((centralIsoCanonical r).symm B).2
  rw [kgEdgeCode, dite_eq_left ⟨h1, h2⟩]
  have hA : centralIsoCanonical r ⟨((centralIsoCanonical r).symm A).1, h1⟩ = A := by
    rw [Fin.eta]; exact (centralIsoCanonical r).apply_symm_apply A
  have hB : centralIsoCanonical r ⟨((centralIsoCanonical r).symm B).1, h2⟩ = B := by
    rw [Fin.eta]; exact (centralIsoCanonical r).apply_symm_apply B
  have hd' : Disjoint (centralIsoCanonical r ⟨((centralIsoCanonical r).symm A).1, h1⟩).1
      (centralIsoCanonical r ⟨((centralIsoCanonical r).symm B).1, h2⟩).1 := by
    rwa [hA, hB]
  rw [dite_eq_left hd']
  exact congrArg (fun c : Fin (2 * r - 1) ↦ c.1 + 1) (kneserMissing_congr hr hA hB hd' hd)

private lemma kgEdgeCode_eq_zero {r : ℕ} (hr : 2 ≤ r) (A B : KVert r) (hnd : ¬ Disjoint A.1 B.1) :
    kgEdgeCode r hr ((centralIsoCanonical r).symm A).1 ((centralIsoCanonical r).symm B).1 = 0 := by
  have h1 := ((centralIsoCanonical r).symm A).2
  have h2 := ((centralIsoCanonical r).symm B).2
  rw [kgEdgeCode, dite_eq_left ⟨h1, h2⟩]
  have hA : centralIsoCanonical r ⟨((centralIsoCanonical r).symm A).1, h1⟩ = A := by
    rw [Fin.eta]; exact (centralIsoCanonical r).apply_symm_apply A
  have hB : centralIsoCanonical r ⟨((centralIsoCanonical r).symm B).1, h2⟩ = B := by
    rw [Fin.eta]; exact (centralIsoCanonical r).apply_symm_apply B
  have hnd' : ¬ Disjoint (centralIsoCanonical r ⟨((centralIsoCanonical r).symm A).1, h1⟩).1
      (centralIsoCanonical r ⟨((centralIsoCanonical r).symm B).1, h2⟩).1 := by
    rwa [hA, hB]
  rw [dite_eq_right hnd']

private lemma kgEdgeCode_fin_eq_add_one {r : ℕ} (hr : 2 ≤ r)
    {i j : Fin ((2 * r - 1).choose (r - 1))}
    (hd : Disjoint (centralIsoCanonical r i).1 (centralIsoCanonical r j).1) :
    kgEdgeCode r hr i.1 j.1 =
      (kneserMissing r hr (centralIsoCanonical r i) (centralIsoCanonical r j) hd).1 + 1 := by
  rw [kgEdgeCode, dite_eq_left ⟨i.2, j.2⟩, dite_eq_left hd]

private lemma kgEdgeCode_fin_eq_zero {r : ℕ} (hr : 2 ≤ r)
    {i j : Fin ((2 * r - 1).choose (r - 1))}
    (hnd : ¬ Disjoint (centralIsoCanonical r i).1 (centralIsoCanonical r j).1) :
    kgEdgeCode r hr i.1 j.1 = 0 := by
  rw [kgEdgeCode, dite_eq_left ⟨i.2, j.2⟩, dite_eq_right hnd]

private noncomputable def barGHEdgeCode (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3)
    (u v : ℕ) : ℕ :=
  let ρ := (2 * r - 1).choose (r - 1)
  let qOff := H.1 * ρ * ρ
  let eOff := 2 * qOff
  let tot := eOff + finNumEdges H
  if !isKRegular3 ρ H || !(decide (u < tot) && decide (v < tot)) then 0
  else if u < qOff ∧ v < qOff then
    let xu := (u / ρ) / ρ; let iu := (u / ρ) % ρ; let au := u % ρ
    let xv := (v / ρ) / ρ; let iv := (v / ρ) % ρ; let av := v % ρ
    if xu = xv ∧ iu = iv then kgEdgeCode r hr au av
    else if xu = xv ∧ au = kA0 r hr ∧ av = kA0 r hr then kgEdgeCode r hr iu iv
    else 0
  else if qOff ≤ u ∧ u < eOff ∧ qOff ≤ v ∧ v < eOff then
    let qu := u - qOff; let qv := v - qOff
    let xu := (qu / ρ) / ρ; let iu := (qu / ρ) % ρ; let au := qu % ρ
    let xv := (qv / ρ) / ρ; let iv := (qv / ρ) % ρ; let av := qv % ρ
    if xu = xv ∧ iu = iv then kgEdgeCode r hr au av else 0
  else if u < qOff ∧ qOff ≤ v ∧ v < eOff then
    let xu := (u / ρ) / ρ; let iu := (u / ρ) % ρ; let au := u % ρ
    let qv := v - qOff
    let xv := (qv / ρ) / ρ; let iv := (qv / ρ) % ρ; let av := qv % ρ
    if xu = xv ∧ iu = iv ∧ av = kB0 r hr then kgEdgeCode r hr (kA0 r hr) au else 0
  else if qOff ≤ u ∧ u < eOff ∧ v < qOff then
    let qu := u - qOff
    let xu := (qu / ρ) / ρ; let iu := (qu / ρ) % ρ; let au := qu % ρ
    let xv := (v / ρ) / ρ; let iv := (v / ρ) % ρ; let av := v % ρ
    if xu = xv ∧ iu = iv ∧ au = kB0 r hr then kgEdgeCode r hr (kA0 r hr) av else 0
  else if qOff ≤ u ∧ u < eOff ∧ eOff ≤ v then
    let qu := u - qOff
    let xu := (qu / ρ) / ρ; let iu := (qu / ρ) % ρ; let au := qu % ρ
    let eId := v - eOff
    if finIncMatch H xu iu eId then kgEdgeCode r hr (kB0 r hr) au else 0
  else if eOff ≤ u ∧ qOff ≤ v ∧ v < eOff then
    let qv := v - qOff
    let xv := (qv / ρ) / ρ; let iv := (qv / ρ) % ρ; let av := qv % ρ
    let eId := u - eOff
    if finIncMatch H xv iv eId then kgEdgeCode r hr (kB0 r hr) av else 0
  else 0

private lemma poly_barGHEdgeCode (r : ℕ) (hr : 2 ≤ r) :
    ComputableInPolyTime
      (encodeProdList encodeFinHypergraph3 (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun q ↦ barGHEdgeCode r hr q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeFinHypergraph3 (encodeProdList unaryUnit unaryUnit)
  let ρ := (2 * r - 1).choose (r - 1)
  have pH : ComputableInPolyTime enc encodeFinHypergraph3
      (fun q : FinHypergraph3 × ℕ × ℕ ↦ q.1) := pfst
  have pu : ComputableInPolyTime enc unaryUnit (fun q : FinHypergraph3 × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have pv : ComputableInPolyTime enc unaryUnit (fun q : FinHypergraph3 × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have pn := pH.comp computableInPolyTime_hypergraphNumVerts
  have pm := pH.comp computableInPolyTime_finNumEdges
  have pqOff := pmul (pmul pn (pconst ρ)) (pconst ρ)
  have peOff := pmul (pconst 2) pqOff
  have ptot := padd peOff pm
  have hreg := pH.comp (computableInPolyTime_isKRegular3 ρ)
  have htop := hreg.not.or ((plt pu ptot).and (plt pv ptot)).not
  have ux := pdiv (pdiv pu (pconst ρ)) (pconst ρ)
  have ui := pmod (pdiv pu (pconst ρ)) (pconst ρ)
  have ua := pmod pu (pconst ρ)
  have vx := pdiv (pdiv pv (pconst ρ)) (pconst ρ)
  have vi := pmod (pdiv pv (pconst ρ)) (pconst ρ)
  have va := pmod pv (pconst ρ)
  have qu := psub pu pqOff; have qv := psub pv pqOff
  have qxu := pdiv (pdiv qu (pconst ρ)) (pconst ρ)
  have qiu := pmod (pdiv qu (pconst ρ)) (pconst ρ)
  have qau := pmod qu (pconst ρ)
  have qxv := pdiv (pdiv qv (pconst ρ)) (pconst ρ)
  have qiv := pmod (pdiv qv (pconst ρ)) (pconst ρ)
  have qav := pmod qv (pconst ρ)
  have hqu := (ple pqOff pu).and (plt pu peOff)
  have hqv := (ple pqOff pv).and (plt pv peOff)
  have hc1 := (plt pu pqOff).and (plt pv pqOff)
  have hb1 := ComputableInPolyTime.ite ((peq ux vx).and (peq ui vi))
    (poly_kgEdgeCode r hr ua va)
    (ComputableInPolyTime.ite ((peq ux vx).and ((peq ua (pconst (kA0 r hr))).and
      (peq va (pconst (kA0 r hr))))) (poly_kgEdgeCode r hr ui vi) (pconst 0))
  have hc2 := hqu.and hqv
  have hb2 := ComputableInPolyTime.ite ((peq qxu qxv).and (peq qiu qiv))
    (poly_kgEdgeCode r hr qau qav) (pconst 0)
  have hc3 := (plt pu pqOff).and hqv
  have hb3 := ComputableInPolyTime.ite
    ((peq ux qxv).and ((peq ui qiv).and (peq qav (pconst (kB0 r hr)))))
    (poly_kgEdgeCode r hr (pconst (kA0 r hr)) ua) (pconst 0)
  have hc4 := hqu.and (plt pv pqOff)
  have hb4 := ComputableInPolyTime.ite
    ((peq qxu vx).and ((peq qiu vi).and (peq qau (pconst (kB0 r hr)))))
    (poly_kgEdgeCode r hr (pconst (kA0 r hr)) va) (pconst 0)
  have hc5 := hqu.and (ple peOff pv)
  have hm5 := (pH.prodMk (qxu.prodMk (qiu.prodMk (psub pv peOff)))).comp
    computableInPolyTime_finIncMatch
  have hb5 := ComputableInPolyTime.ite hm5
    (poly_kgEdgeCode r hr (pconst (kB0 r hr)) qau) (pconst 0)
  have hc6 := (ple peOff pu).and hqv
  have hm6 := (pH.prodMk (qxv.prodMk (qiv.prodMk (psub pu peOff)))).comp
    computableInPolyTime_finIncMatch
  have hb6 := ComputableInPolyTime.ite hm6
    (poly_kgEdgeCode r hr (pconst (kB0 r hr)) qav) (pconst 0)
  refine (ComputableInPolyTime.ite htop (pconst 0)
    (ComputableInPolyTime.ite hc1 hb1
      (ComputableInPolyTime.ite hc2 hb2
        (ComputableInPolyTime.ite hc3 hb3
          (ComputableInPolyTime.ite hc4 hb4
            (ComputableInPolyTime.ite hc5 hb5
              (ComputableInPolyTime.ite hc6 hb6 (pconst 0)))))))).of_eq fun ⟨H, u, v⟩ ↦ ?_
  dsimp only [barGHEdgeCode, ρ]
  simp only [hypergraphNumVerts_def, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

private lemma barFlat_q_coords {r : ℕ} {H : FinHypergraph3} (x : Fin H.1)
    (i : Fin ((2 * r - 1).choose (r - 1))) (X : KVert r) :
    let ρ := (2 * r - 1).choose (r - 1)
    let u := (barFlattenEquiv r H (.qVert x i X)).1
    u < H.1 * ρ * ρ ∧ (u / ρ) / ρ = x.1 ∧ (u / ρ) % ρ = i.1 ∧
      u % ρ = ((centralIsoCanonical r).symm X).1 := by
  have hρ : 0 < (2 * r - 1).choose (r - 1) := choose_two_mul_sub_one_pos r
  let a := (centralIsoCanonical r).symm X
  have hu : (barFlattenEquiv r H (.qVert x i X)).1 =
      (x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1 := rfl
  dsimp only
  rw [hu]
  have hdiv : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) /
      (2 * r - 1).choose (r - 1) = x.1 * (2 * r - 1).choose (r - 1) + i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt a.2, Nat.zero_add]
  have hmod : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) %
      (2 * r - 1).choose (r - 1) = a.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
  refine ⟨(lin3_q_lt (m := 0) x i a).1, ?_, ?_, hmod⟩
  · rw [hdiv, Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt i.2, Nat.zero_add]
  · rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma barFlat_qBar_coords {r : ℕ} {H : FinHypergraph3} (x : Fin H.1)
    (i : Fin ((2 * r - 1).choose (r - 1))) (X : KVert r) :
    let ρ := (2 * r - 1).choose (r - 1)
    let qOff := H.1 * ρ * ρ
    let u := (barFlattenEquiv r H (.qBarVert x i X)).1
    let q := u - qOff
    qOff ≤ u ∧ u < 2 * qOff ∧ (q / ρ) / ρ = x.1 ∧ (q / ρ) % ρ = i.1 ∧
      q % ρ = ((centralIsoCanonical r).symm X).1 := by
  have hρ : 0 < (2 * r - 1).choose (r - 1) := choose_two_mul_sub_one_pos r
  let a := (centralIsoCanonical r).symm X
  have hq_lt := (lin3_q_lt (m := 0) x i a).1
  have hu : (barFlattenEquiv r H (.qBarVert x i X)).1 =
      H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) +
        ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) := rfl
  dsimp only
  rw [hu]
  have hsub : H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) +
      ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) -
      H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1) =
      (x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1 := by omega
  have hdiv : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) /
      (2 * r - 1).choose (r - 1) = x.1 * (2 * r - 1).choose (r - 1) + i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt a.2, Nat.zero_add]
  have hmod : ((x.1 * (2 * r - 1).choose (r - 1) + i.1) * (2 * r - 1).choose (r - 1) + a.1) %
      (2 * r - 1).choose (r - 1) = a.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
  refine ⟨by omega, by omega, ?_, ?_, by rw [hsub, hmod]⟩
  · rw [hsub, hdiv, Nat.add_comm, Nat.add_mul_div_right _ _ hρ, Nat.div_eq_of_lt i.2, Nat.zero_add]
  · rw [hsub, hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma barFlat_e_coords {r : ℕ} {H : FinHypergraph3} (e : H.2.edges) :
    let ρ := (2 * r - 1).choose (r - 1)
    let u := (barFlattenEquiv r H (.edgeVert e)).1
    2 * (H.1 * ρ * ρ) ≤ u ∧ H.1 * ρ * ρ ≤ u ∧
      u - 2 * (H.1 * ρ * ρ) = ((finEdgeEquiv H).symm e).1 := by
  have hu : (barFlattenEquiv r H (.edgeVert e)).1 =
      2 * (H.1 * ((2 * r - 1).choose (r - 1)) * ((2 * r - 1).choose (r - 1))) +
        ((finEdgeEquiv H).symm e).1 := rfl
  dsimp only
  rw [hu]
  exact ⟨by omega, by omega, by omega⟩

private lemma barGHEdgeCode_flatten (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3)
    (hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1))
    (u₀ v₀ : BarGHVert (Fin H.1) r H.2) :
    edgeCode (barGHNumVerts r H) (2 * r - 1) (barFlattenGraph r hr hreg)
      (barFlattenColoring r hr hreg) (barFlattenEquiv r H u₀) (barFlattenEquiv r H v₀) =
      barGHEdgeCode r hr H (barFlattenEquiv r H u₀).1 (barFlattenEquiv r H v₀).1 := by
  have hregB : isKRegular3 ((2 * r - 1).choose (r - 1)) H = true :=
    (isKRegular3_eq_true_iff ((2 * r - 1).choose (r - 1)) H).mpr hreg
  have hu_tot : (barFlattenEquiv r H u₀).1 <
      2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) + finNumEdges H :=
    (barFlattenEquiv r H u₀).2
  have hv_tot : (barFlattenEquiv r H v₀).1 <
      2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) + finNumEdges H :=
    (barFlattenEquiv r H v₀).2
  have htopF : (!isKRegular3 ((2 * r - 1).choose (r - 1)) H ||
      !(decide ((barFlattenEquiv r H u₀).1 <
          2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) + finNumEdges H) &&
        decide ((barFlattenEquiv r H v₀).1 <
          2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
            finNumEdges H))) = false := by
    simp [hregB, hu_tot, hv_tot]
  have hedge_pos : ∀ (h : (barGHGraph r hr H.2 (finIncOrd H hreg)
        (centralIsoCanonical r)).Adj u₀ v₀),
      edgeCode (barGHNumVerts r H) (2 * r - 1) (barFlattenGraph r hr hreg)
        (barFlattenColoring r hr hreg) (barFlattenEquiv r H u₀) (barFlattenEquiv r H v₀) =
        (barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
          ⟨s(u₀, v₀), (barGHGraph r hr H.2 (finIncOrd H hreg)
            (centralIsoCanonical r)).mem_edgeSet.mpr h⟩).1 + 1 := fun h ↦ by
    have hadj' : (barFlattenGraph r hr hreg).Adj (barFlattenEquiv r H u₀)
        (barFlattenEquiv r H v₀) := ((barFlattenIso r hr hreg).map_adj_iff).mpr h
    rw [edgeCode_eq_add_one _ hadj']
    change (barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
      ⟨Sym2.map (barFlattenEquiv r H).symm s(barFlattenEquiv r H u₀, barFlattenEquiv r H v₀),
        _⟩).1 + 1 = _
    refine congrArg (fun e ↦
      (barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r) e).1 + 1) (Subtype.ext ?_)
    simp [(barFlattenEquiv r H).symm_apply_apply]
  have hedge_zero : ∀ (h : ¬ (barGHGraph r hr H.2 (finIncOrd H hreg)
        (centralIsoCanonical r)).Adj u₀ v₀),
      edgeCode (barGHNumVerts r H) (2 * r - 1) (barFlattenGraph r hr hreg)
        (barFlattenColoring r hr hreg) (barFlattenEquiv r H u₀) (barFlattenEquiv r H v₀) = 0 :=
    fun h ↦ edgeCode_eq_zero _ fun h' ↦ h (((barFlattenIso r hr hreg).map_adj_iff).mp h')
  cases u₀ <;> cases v₀
  · rename_i x₁ i₁ X₁ x₂ i₂ X₂
    obtain ⟨hq1, hx1, hi1, ha1⟩ := barFlat_q_coords (r := r) x₁ i₁ X₁
    obtain ⟨hq2, hx2, hi2, ha2⟩ := barFlat_q_coords (r := r) x₂ i₂ X₂
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true, ite_eq_left ⟨hq1, hq2⟩]
    rw [hx1, hx2, hi1, hi2, ha1, ha2]
    by_cases hxi : x₁ = x₂ ∧ i₁ = i₂
    · rcases hxi with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      by_cases hd : Disjoint X₁.1 X₂.1
      · rw [hedge_pos ((barGHGraph_adj_qVert_qVert x₁ x₁ i₁ i₁ X₁ X₂).mpr ⟨rfl, Or.inl ⟨rfl, hd⟩⟩),
          barGHColoring_qVert_same x₁ i₁ hd, kgEdgeCode_eq_add_one hr X₁ X₂ hd]
      · rw [hedge_zero (fun h ↦ by
            rcases ((barGHGraph_adj_qVert_qVert x₁ x₁ i₁ i₁ X₁ X₂).mp h).2 with
              ⟨_, h1⟩ | ⟨_, _, h2⟩
            · exact hd h1
            · exact (not_disjoint_self_kVert hr (centralIsoCanonical r i₁)) h2),
          kgEdgeCode_eq_zero hr X₁ X₂ hd]
    · have hxi' : ¬ (x₁.1 = x₂.1 ∧ i₁.1 = i₂.1) := fun ⟨h1, h2⟩ ↦
        hxi ⟨Fin.ext h1, Fin.ext h2⟩
      rw [ite_eq_right hxi']
      by_cases hC : x₁ = x₂ ∧ X₁ = kneserA0 r hr ∧ X₂ = kneserA0 r hr
      · rcases hC with ⟨rfl, rfl, rfl⟩
        have hxi_i : i₁ ≠ i₂ := fun hi ↦ hxi ⟨rfl, hi⟩
        rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
        by_cases hd : Disjoint (centralIsoCanonical r i₁).1 (centralIsoCanonical r i₂).1
        · rw [hedge_pos ((barGHGraph_adj_qVert_qVert x₁ x₁ i₁ i₂ _ _).mpr
              ⟨rfl, Or.inr ⟨rfl, rfl, hd⟩⟩),
            barGHColoring_central x₁ hd, kgEdgeCode_fin_eq_add_one hr hd]
        · rw [hedge_zero (fun h ↦ by
              rcases ((barGHGraph_adj_qVert_qVert x₁ x₁ i₁ i₂ _ _).mp h).2 with
                ⟨hi, _⟩ | ⟨_, _, hd'⟩
              · exact hxi_i hi
              · exact hd hd'),
            kgEdgeCode_fin_eq_zero hr hd]
      · have hC' : ¬ (x₁.1 = x₂.1 ∧ ((centralIsoCanonical r).symm X₁).1 = kA0 r hr ∧
            ((centralIsoCanonical r).symm X₂).1 = kA0 r hr) := fun ⟨h1, h2, h3⟩ ↦
          hC ⟨Fin.ext h1,
            (centralIsoCanonical r).symm.injective (Fin.ext h2),
            (centralIsoCanonical r).symm.injective (Fin.ext h3)⟩
        rw [ite_eq_right hC', hedge_zero]
        intro h
        rcases (barGHGraph_adj_qVert_qVert x₁ x₂ i₁ i₂ X₁ X₂).mp h with
          ⟨hx, ⟨hi, _⟩ | ⟨hX1, hX2, _⟩⟩
        · exact hxi ⟨hx, hi⟩
        · exact hC ⟨hx, hX1, hX2⟩
  · rename_i x₁ i₁ X₁ x₂ i₂ X₂
    obtain ⟨hq1, hx1, hi1, ha1⟩ := barFlat_q_coords (r := r) x₁ i₁ X₁
    obtain ⟨hq2l, hq2u, hx2, hi2, ha2⟩ := barFlat_qBar_coords (r := r) x₂ i₂ X₂
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_left ⟨hq1, hq2l, hq2u⟩]
    rw [hx1, hx2, hi1, hi2, ha1, ha2]
    by_cases hadj : x₁ = x₂ ∧ i₁ = i₂ ∧ X₂ = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 X₁.1
    · rcases hadj with ⟨rfl, rfl, rfl, hd⟩
      rw [hedge_pos ((barGHGraph_adj_qVert_qBarVert x₁ x₁ i₁ i₁ X₁ _).mpr ⟨rfl, rfl, rfl, hd⟩),
        ite_eq_left ⟨rfl, rfl, rfl⟩]
      have hsym : s((.qVert x₁ i₁ X₁ : BarGHVert (Fin H.1) r H.2),
            .qBarVert x₁ i₁ (kneserB0 r hr)) =
          s(.qBarVert x₁ i₁ (kneserB0 r hr), .qVert x₁ i₁ X₁) := Sym2.eq_swap
      have hc : barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
            ⟨s(.qVert x₁ i₁ X₁, .qBarVert x₁ i₁ (kneserB0 r hr)),
              (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                ((barGHGraph_adj_qVert_qBarVert x₁ x₁ i₁ i₁ X₁ _).mpr ⟨rfl, rfl, rfl, hd⟩)⟩ =
          barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
            ⟨s(.qBarVert x₁ i₁ (kneserB0 r hr), .qVert x₁ i₁ X₁),
              (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                ((barGHGraph_adj_qBarVert_qVert x₁ x₁ i₁ i₁ _ X₁).mpr ⟨rfl, rfl, rfl, hd⟩)⟩ :=
        congrArg _ (Subtype.ext hsym)
      rw [hc, barGHColoring_qBarVert_qVert x₁ i₁ hd]
      exact (kgEdgeCode_eq_add_one hr (kneserA0 r hr) X₁ hd).symm
    · rw [hedge_zero (fun h ↦ hadj ((barGHGraph_adj_qVert_qBarVert x₁ x₂ i₁ i₂ X₁ X₂).mp h))]
      by_cases hc : x₁.1 = x₂.1 ∧ i₁.1 = i₂.1 ∧ ((centralIsoCanonical r).symm X₂).1 = kB0 r hr
      · rw [ite_eq_left hc]
        have h1 : x₁ = x₂ := Fin.ext hc.1
        have h2 : i₁ = i₂ := Fin.ext hc.2.1
        have h3 : X₂ = kneserB0 r hr := (centralIsoCanonical r).symm.injective (Fin.ext hc.2.2)
        have hnd : ¬ Disjoint (kneserA0 r hr).1 X₁.1 := fun hd ↦ hadj ⟨h1, h2, h3, hd⟩
        exact (kgEdgeCode_eq_zero hr (kneserA0 r hr) X₁ hnd).symm
      · rw [ite_eq_right hc]
  · rename_i x₁ i₁ X₁ e₂
    obtain ⟨hq1, _, _, _⟩ := barFlat_q_coords (r := r) x₁ i₁ X₁
    obtain ⟨he2l, _, _⟩ := barFlat_e_coords (r := r) e₂
    rw [hedge_zero (barGHGraph_not_adj_qVert_edgeVert x₁ i₁ X₁ e₂)]
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
  · rename_i x₁ i₁ X₁ x₂ i₂ X₂
    obtain ⟨hq1l, hq1u, hx1, hi1, ha1⟩ := barFlat_qBar_coords (r := r) x₁ i₁ X₁
    obtain ⟨hq2, hx2, hi2, ha2⟩ := barFlat_q_coords (r := r) x₂ i₂ X₂
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨hq1l, hq1u, hq2⟩]
    rw [hx1, hx2, hi1, hi2, ha1, ha2]
    by_cases hadj : x₁ = x₂ ∧ i₁ = i₂ ∧ X₁ = kneserB0 r hr ∧ Disjoint (kneserA0 r hr).1 X₂.1
    · rcases hadj with ⟨rfl, rfl, rfl, hd⟩
      rw [hedge_pos ((barGHGraph_adj_qBarVert_qVert x₁ x₁ i₁ i₁ _ X₂).mpr ⟨rfl, rfl, rfl, hd⟩),
        ite_eq_left ⟨rfl, rfl, rfl⟩, barGHColoring_qBarVert_qVert x₁ i₁ hd]
      exact (kgEdgeCode_eq_add_one hr (kneserA0 r hr) X₂ hd).symm
    · rw [hedge_zero (fun h ↦ hadj ((barGHGraph_adj_qBarVert_qVert x₁ x₂ i₁ i₂ X₁ X₂).mp h))]
      by_cases hc : x₁.1 = x₂.1 ∧ i₁.1 = i₂.1 ∧ ((centralIsoCanonical r).symm X₁).1 = kB0 r hr
      · rw [ite_eq_left hc]
        have h1 : x₁ = x₂ := Fin.ext hc.1
        have h2 : i₁ = i₂ := Fin.ext hc.2.1
        have h3 : X₁ = kneserB0 r hr := (centralIsoCanonical r).symm.injective (Fin.ext hc.2.2)
        have hnd : ¬ Disjoint (kneserA0 r hr).1 X₂.1 := fun hd ↦ hadj ⟨h1, h2, h3, hd⟩
        exact (kgEdgeCode_eq_zero hr (kneserA0 r hr) X₂ hnd).symm
      · rw [ite_eq_right hc]
  · rename_i x₁ i₁ X₁ x₂ i₂ X₂
    obtain ⟨hq1l, hq1u, hx1, hi1, ha1⟩ := barFlat_qBar_coords (r := r) x₁ i₁ X₁
    obtain ⟨hq2l, hq2u, hx2, hi2, ha2⟩ := barFlat_qBar_coords (r := r) x₂ i₂ X₂
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨hq1l, hq1u, hq2l, hq2u⟩]
    rw [hx1, hx2, hi1, hi2, ha1, ha2]
    by_cases hxi : x₁ = x₂ ∧ i₁ = i₂
    · rcases hxi with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      by_cases hd : Disjoint X₁.1 X₂.1
      · rw [hedge_pos ((barGHGraph_adj_qBarVert_qBarVert x₁ x₁ i₁ i₁ X₁ X₂).mpr ⟨rfl, rfl, hd⟩),
          barGHColoring_qBarVert x₁ i₁ hd, kgEdgeCode_eq_add_one hr X₁ X₂ hd]
      · rw [hedge_zero (fun h ↦ hd ((barGHGraph_adj_qBarVert_qBarVert x₁ x₁ i₁ i₁ X₁ X₂).mp h).2.2),
          kgEdgeCode_eq_zero hr X₁ X₂ hd]
    · have hxi' : ¬ (x₁.1 = x₂.1 ∧ i₁.1 = i₂.1) := fun ⟨h1, h2⟩ ↦
        hxi ⟨Fin.ext h1, Fin.ext h2⟩
      rw [ite_eq_right hxi', hedge_zero]
      intro h; exact hxi (by
        have ha := (barGHGraph_adj_qBarVert_qBarVert x₁ x₂ i₁ i₂ X₁ X₂).mp h; exact ⟨ha.1, ha.2.1⟩)
  · rename_i x₁ i₁ X₁ e₂
    obtain ⟨hq1l, hq1u, hx1, hi1, ha1⟩ := barFlat_qBar_coords (r := r) x₁ i₁ X₁
    obtain ⟨he2l, _, he2⟩ := barFlat_e_coords (r := r) e₂
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_left ⟨hq1l, hq1u, he2l⟩]
    rw [hx1, hi1, ha1, he2]
    let eId := (finEdgeEquiv H).symm e₂
    have hm_iff : finIncMatch H x₁.1 i₁.1 eId.1 = true ↔
        (finIncOrd H hreg x₁ i₁).1 = e₂.1 := by
      simpa [eId] using finIncMatch_iff H hreg x₁ i₁ eId
    by_cases hadj : (finIncOrd H hreg x₁ i₁).1 = e₂.1 ∧ Disjoint (kneserB0 r hr).1 X₁.1
    · rcases hadj with ⟨he, hd⟩
      rw [hedge_pos ((barGHGraph_adj_qBarVert_edgeVert x₁ i₁ X₁ e₂).mpr ⟨he, hd⟩),
        ite_eq_left (hm_iff.mpr he)]
      have hsym : s(BarGHVert.qBarVert x₁ i₁ X₁, BarGHVert.edgeVert e₂) =
          s(BarGHVert.edgeVert e₂, BarGHVert.qBarVert x₁ i₁ X₁) := Sym2.eq_swap
      have hc : barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
            ⟨s(.qBarVert x₁ i₁ X₁, .edgeVert e₂),
              (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                ((barGHGraph_adj_qBarVert_edgeVert x₁ i₁ X₁ e₂).mpr ⟨he, hd⟩)⟩ =
          barGHColoring r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)
            ⟨s(.edgeVert e₂, .qBarVert x₁ i₁ X₁),
              (barGHGraph r hr H.2 (finIncOrd H hreg) (centralIsoCanonical r)).mem_edgeSet.mpr
                ((barGHGraph_adj_edgeVert_qBarVert e₂ x₁ i₁ X₁).mpr ⟨he, hd⟩)⟩ :=
        congrArg _ (Subtype.ext hsym)
      rw [hc, barGHColoring_edgeVert_qBarVert hd]
      exact (kgEdgeCode_eq_add_one hr (kneserB0 r hr) X₁ hd).symm
    · rw [hedge_zero (fun h ↦ hadj ((barGHGraph_adj_qBarVert_edgeVert x₁ i₁ X₁ e₂).mp h))]
      by_cases hm : finIncMatch H x₁.1 i₁.1 eId.1 = true
      · rw [ite_eq_left hm]
        have hnd : ¬ Disjoint (kneserB0 r hr).1 X₁.1 := fun hd ↦ hadj ⟨hm_iff.mp hm, hd⟩
        exact (kgEdgeCode_eq_zero hr (kneserB0 r hr) X₁ hnd).symm
      · rw [ite_eq_right hm]
  · rename_i e₁ x₂ i₂ X₂
    obtain ⟨he1l, _, _⟩ := barFlat_e_coords (r := r) e₁
    obtain ⟨hq2, _, _, _⟩ := barFlat_q_coords (r := r) x₂ i₂ X₂
    rw [hedge_zero (barGHGraph_not_adj_edgeVert_qVert e₁ x₂ i₂ X₂)]
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]
  · rename_i e₁ x₂ i₂ X₂
    obtain ⟨he1l, _, he1⟩ := barFlat_e_coords (r := r) e₁
    obtain ⟨hq2l, hq2u, hx2, hi2, ha2⟩ := barFlat_qBar_coords (r := r) x₂ i₂ X₂
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨he1l, hq2l, hq2u⟩]
    rw [hx2, hi2, ha2, he1]
    let eId := (finEdgeEquiv H).symm e₁
    have hm_iff : finIncMatch H x₂.1 i₂.1 eId.1 = true ↔
        (finIncOrd H hreg x₂ i₂).1 = e₁.1 := by
      simpa [eId] using finIncMatch_iff H hreg x₂ i₂ eId
    by_cases hadj : (finIncOrd H hreg x₂ i₂).1 = e₁.1 ∧ Disjoint (kneserB0 r hr).1 X₂.1
    · rcases hadj with ⟨he, hd⟩
      rw [hedge_pos ((barGHGraph_adj_edgeVert_qBarVert e₁ x₂ i₂ X₂).mpr ⟨he, hd⟩),
        ite_eq_left (hm_iff.mpr he), barGHColoring_edgeVert_qBarVert hd]
      exact (kgEdgeCode_eq_add_one hr (kneserB0 r hr) X₂ hd).symm
    · rw [hedge_zero (fun h ↦ hadj ((barGHGraph_adj_edgeVert_qBarVert e₁ x₂ i₂ X₂).mp h))]
      by_cases hm : finIncMatch H x₂.1 i₂.1 eId.1 = true
      · rw [ite_eq_left hm]
        have hnd : ¬ Disjoint (kneserB0 r hr).1 X₂.1 := fun hd ↦ hadj ⟨hm_iff.mp hm, hd⟩
        exact (kgEdgeCode_eq_zero hr (kneserB0 r hr) X₂ hnd).symm
      · rw [ite_eq_right hm]
  · rename_i e₁ e₂
    obtain ⟨he1l, _, _⟩ := barFlat_e_coords (r := r) e₁
    obtain ⟨he2l, _, _⟩ := barFlat_e_coords (r := r) e₂
    rw [hedge_zero (barGHGraph_not_adj_edgeVert_edgeVert e₁ e₂)]
    dsimp only [barGHEdgeCode]
    rw [htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]

private lemma barGHEdgeCode_spec (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3)
    (u v : Fin (finHypergraphToBarGHGraph r hr H).1) :
    edgeCode (finHypergraphToBarGHGraph r hr H).1 (finHypergraphToBarGHGraph r hr H).2.1
      (finHypergraphToBarGHGraph r hr H).2.2.1 (finHypergraphToBarGHGraph r hr H).2.2.2 u v =
      barGHEdgeCode r hr H u.1 v.1 := by
  by_cases hreg : ∀ x : Fin H.1, H.2.degree x = (2 * r - 1).choose (r - 1)
  · have hEq : finHypergraphToBarGHGraph r hr H =
        ⟨barGHNumVerts r H, 2 * r - 1, barFlattenGraph r hr hreg,
          barFlattenColoring r hr hreg⟩ :=
      dite_eq_left hreg
    revert u v
    rw [hEq]
    intro u v
    obtain ⟨u₀, rfl⟩ := (barFlattenEquiv r H).surjective u
    obtain ⟨v₀, rfl⟩ := (barFlattenEquiv r H).surjective v
    exact barGHEdgeCode_flatten r hr H hreg u₀ v₀
  · have hregB : isKRegular3 ((2 * r - 1).choose (r - 1)) H = false :=
      Bool.eq_false_iff.mpr fun h ↦ hreg ((isKRegular3_eq_true_iff _ H).mp h)
    have hEq : finHypergraphToBarGHGraph r hr H = ⟨1, 0, ⊥, barBotEdgeColoring⟩ :=
      dite_eq_right hreg
    revert u v
    rw [hEq]
    intro u v
    rw [edgeCode_eq_zero _ (fun h ↦ h)]
    dsimp only [barGHEdgeCode]
    have htopT : (!isKRegular3 ((2 * r - 1).choose (r - 1)) H ||
        !(decide (u.1 < 2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
            finNumEdges H) &&
          decide (v.1 < 2 * (H.1 * (2 * r - 1).choose (r - 1) * (2 * r - 1).choose (r - 1)) +
            finNumEdges H))) = true := by
      simp [hregB]
    rw [ite_eq_left htopT]

/-- `finHypergraphToBarGHGraph r hr` is computable in polynomial time from `encodeFinHypergraph3`
to `encodeFinEdgeColoredGraph`. -/
theorem computableInPolyTime_finHypergraphToBarGHGraph (r : ℕ) (hr : 2 ≤ r) :
    ComputableInPolyTime encodeFinHypergraph3 encodeFinEdgeColoredGraph
      (finHypergraphToBarGHGraph r hr) := by
  let ρ := (2 * r - 1).choose (r - 1)
  have hn : ComputableInPolyTime encodeFinHypergraph3 unaryUnit
      (fun H ↦ (finHypergraphToBarGHGraph r hr H).1) := by
    have hp := ComputableInPolyTime.ite (computableInPolyTime_isKRegular3 ρ)
      (padd (pmul (pconst 2) (pmul (pmul computableInPolyTime_hypergraphNumVerts (pconst ρ))
        (pconst ρ))) computableInPolyTime_finNumEdges)
      (pconst 1)
    refine hp.of_eq fun H ↦ ?_
    by_cases hreg : ∀ x : Fin H.1, H.2.degree x = ρ
    · have hregB : isKRegular3 ρ H = true := (isKRegular3_eq_true_iff ρ H).mpr hreg
      have hEq : finHypergraphToBarGHGraph r hr H =
          ⟨barGHNumVerts r H, 2 * r - 1, barFlattenGraph r hr hreg,
            barFlattenColoring r hr hreg⟩ :=
        dite_eq_left hreg
      rw [hEq, ite_eq_left hregB, hypergraphNumVerts_def]; rfl
    · have hregB : isKRegular3 ρ H = false :=
        Bool.eq_false_iff.mpr fun h ↦ hreg ((isKRegular3_eq_true_iff ρ H).mp h)
      have hEq : finHypergraphToBarGHGraph r hr H = ⟨1, 0, ⊥, barBotEdgeColoring⟩ :=
        dite_eq_right hreg
      rw [hEq, ite_eq_right (by simp [hregB])]
  have hκ : ComputableInPolyTime encodeFinHypergraph3 unaryUnit
      (fun H ↦ (finHypergraphToBarGHGraph r hr H).2.1) := by
    have hp := ComputableInPolyTime.ite (computableInPolyTime_isKRegular3 ρ)
      (pconst (eb := unaryUnit) (2 * r - 1)) (pconst (eb := unaryUnit) 0)
    refine hp.of_eq fun H ↦ ?_
    by_cases hreg : ∀ x : Fin H.1, H.2.degree x = ρ
    · have hregB : isKRegular3 ρ H = true := (isKRegular3_eq_true_iff ρ H).mpr hreg
      have hEq : finHypergraphToBarGHGraph r hr H =
          ⟨barGHNumVerts r H, 2 * r - 1, barFlattenGraph r hr hreg,
            barFlattenColoring r hr hreg⟩ :=
        dite_eq_left hreg
      rw [hEq, ite_eq_left hregB]
    · have hregB : isKRegular3 ρ H = false :=
        Bool.eq_false_iff.mpr fun h ↦ hreg ((isKRegular3_eq_true_iff ρ H).mp h)
      have hEq : finHypergraphToBarGHGraph r hr H = ⟨1, 0, ⊥, barBotEdgeColoring⟩ :=
        dite_eq_right hreg
      rw [hEq, ite_eq_right (by simp [hregB])]
  exact computableInPolyTime_mkFinEdgeColoredGraph hn hκ (poly_barGHEdgeCode r hr)
    (barGHEdgeCode_spec r hr)

/-! ### Section 3: Theorem 5, $\mathrm{P} = \mathrm{NP}$ Collapse, Witnesses, and Erratum -/

/-- For every `r ≥ 2`, `kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1))`
polynomial-time many-one reduces to `distanceColoredTwoRFactorLinearPaletteLanguage r`. -/
theorem polyTimeManyOneReducible_kRegular_distanceColoredTwoLinearPalette {r : ℕ} (hr : 2 ≤ r) :
    PolyTimeManyOneReducible encodeFinHypergraph3 encodeFinEdgeColoredGraph
      (kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1)))
      (distanceColoredTwoRFactorLinearPaletteLanguage r) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨finHypergraphToBarGHGraph r hr, computableInPolyTime_finHypergraphToBarGHGraph r hr,
      fun H ↦ (finHypergraphToBarGHGraph_mem_iff hr H).symm⟩

/-- For every `r ≥ 2`, `kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1))`
polynomial-time many-one reduces to `distanceColoredRFactorLanguage 2 r`. -/
theorem polyTimeManyOneReducible_kRegular_distanceColoredTwo {r : ℕ} (hr : 2 ≤ r) :
    PolyTimeManyOneReducible encodeFinHypergraph3 encodeFinEdgeColoredGraph
      (kRegularHypergraphOneInThreeLanguage ((2 * r - 1).choose (r - 1)))
      (distanceColoredRFactorLanguage 2 r) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨finHypergraphToBarGHGraph r hr, computableInPolyTime_finHypergraphToBarGHGraph r hr,
      fun H ↦ (finHypergraphToBarGHGraph_mem_two_iff hr H).symm⟩

/-- **Theorem 5 (`main.tex:946-949`, linear-palette `d = 2` part)**: for every integer `r ≥ 2`,
the distance-`2`-coloured `r`-factor problem remains unconditionally $\mathrm{NP}$-complete even
when restricted to edge-colourings with at most `2 * r - 1` colours. -/
theorem isNPComplete_distanceColoredTwoRFactorLinearPaletteLanguage {r : ℕ} (hr : 2 ≤ r) :
    IsNPComplete encodeFinEdgeColoredGraph (distanceColoredTwoRFactorLinearPaletteLanguage r) :=
  isNPComplete_iff.mpr
    ⟨distanceColoredTwoRFactorLinearPaletteLanguage_inNP r,
      IsNPHard.of_threeSAT_reducible
        ((polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree
            (choose_two_mul_sub_one_ge_three hr)).trans
          (polyTimeManyOneReducible_kRegular_distanceColoredTwoLinearPalette hr))⟩

/-- **Theorem 5 (`main.tex:944-949`, general `d ≥ 2, r ≥ 2`)**: for every pair of integers `d ≥ 2`
and `r ≥ 2`, `distanceColoredRFactorLanguage d r` (`d$d$c-$r$-fac`) is unconditionally
$\mathrm{NP}$-complete. -/
theorem isNPComplete_distanceColoredRFactorLanguage {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    IsNPComplete encodeFinEdgeColoredGraph (distanceColoredRFactorLanguage d r) := by
  refine isNPComplete_iff.mpr ⟨distanceColoredRFactorLanguage_inNP d r, ?_⟩
  rcases Nat.eq_or_lt_of_le hd with rfl | hgt
  · exact IsNPHard.of_threeSAT_reducible
      ((polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree
          (choose_two_mul_sub_one_ge_three hr)).trans
        (polyTimeManyOneReducible_kRegular_distanceColoredTwo hr))
  · exact IsNPHard.of_threeSAT_reducible
      ((polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree (by omega)).trans
        (polyTimeManyOneReducible_kRegular_distanceColoredRFactor_ge_three hgt hr))

/-- $\mathrm{P} = \mathrm{NP}$ collapse corollary for `d$d$c-$r$-fac` (`d ≥ 2, r ≥ 2`). -/
theorem inP_distanceColoredRFactorLanguage_iff_eq {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    InP encodeFinEdgeColoredGraph (distanceColoredRFactorLanguage d r) ↔
      {S : Set FinEdgeColoredGraph | InP encodeFinEdgeColoredGraph S} =
        {S : Set FinEdgeColoredGraph | InNP encodeFinEdgeColoredGraph S} :=
  (isNPComplete_distanceColoredRFactorLanguage hd hr).inP_iff_eq

/-- $\mathrm{P} = \mathrm{NP}$ collapse corollary for linear-palette `d2c-$r$-fac` (`r ≥ 2`). -/
theorem inP_distanceColoredTwoRFactorLinearPaletteLanguage_iff_eq {r : ℕ} (hr : 2 ≤ r) :
    InP encodeFinEdgeColoredGraph (distanceColoredTwoRFactorLinearPaletteLanguage r) ↔
      {S : Set FinEdgeColoredGraph | InP encodeFinEdgeColoredGraph S} =
        {S : Set FinEdgeColoredGraph | InNP encodeFinEdgeColoredGraph S} :=
  (isNPComplete_distanceColoredTwoRFactorLinearPaletteLanguage hr).inP_iff_eq

/-- **Petersen graph linear-palette witness (`r = 3`)**: the Petersen graph
`KG(5, 2)` on `10` vertices with its `5`-colour canonical colouring lies in
`distanceColoredTwoRFactorLinearPaletteLanguage 3`. -/
theorem petersen_mem_distanceColoredTwoRFactorLinearPaletteLanguage :
    (⟨10, 5, (SimpleGraph.kneserGraph (Fin 5) 2).map
        ((centralIsoCanonical 3).symm.trans (Fin.castOrderIso (by decide)).toEquiv).toEmbedding,
      fun ed ↦ kneserCanonicalColoring 3 (by decide)
        ⟨Sym2.map ((centralIsoCanonical 3).symm.trans
            (Fin.castOrderIso (by decide : (2 * 3 - 1).choose (3 - 1) = 10)).toEquiv).symm ed.1,
          by
            rcases ed with ⟨s, hs⟩
            induction s using Sym2.ind with
            | _ u v =>
              obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp
                (((SimpleGraph.kneserGraph (Fin 5) 2).map
                  ((centralIsoCanonical 3).symm.trans
                    (Fin.castOrderIso (by decide)).toEquiv).toEmbedding).mem_edgeSet.mp hs)
              simpa using (SimpleGraph.kneserGraph (Fin 5) 2).mem_edgeSet.mpr hab⟩⟩ :
      FinEdgeColoredGraph) ∈ distanceColoredTwoRFactorLinearPaletteLanguage 3 := by
  have hρ : (2 * 3 - 1).choose (3 - 1) = 10 := by decide
  let equiv10 : KVert 3 ≃ Fin 10 :=
    (centralIsoCanonical 3).symm.trans (Fin.castOrderIso hρ).toEquiv
  let e : SimpleGraph.kneserGraph (Fin 5) 2 ≃g
      (SimpleGraph.kneserGraph (Fin 5) 2).map equiv10.toEmbedding :=
    { toEquiv := equiv10
      map_rel_iff' {A B} := by
        change ((SimpleGraph.kneserGraph (Fin 5) 2).map equiv10.toEmbedding).Adj
          (equiv10 A) (equiv10 B) ↔ _
        constructor
        · intro h
          obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj ..).mp h
          rw [equiv10.injective ha, equiv10.injective hb] at hab
          exact hab
        · intro h; exact (SimpleGraph.map_adj ..).mpr ⟨A, B, h, rfl, rfl⟩ }
  have hp : HasDistanceColoredFFactor (SimpleGraph.kneserGraph (Fin 5) 2) 2
      (kneserCanonicalColoring 3 (by decide)) (fun _ ↦ 3) :=
    (hasDistanceColoredFFactor_def _ _ _ _).mpr ⟨_, petersen_isDistanceColoredFFactor⟩
  rw [mem_distanceColoredTwoRFactorLinearPaletteLanguage_iff]
  refine ⟨by decide, hasDistanceColoredFFactor_map e ?_ (fun _ ↦ rfl) hp⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂
  have hstep : ∀ {A B : KVert 3} (h : (SimpleGraph.kneserGraph (Fin 5) 2).Adj A B)
      (hp' : Sym2.map ((centralIsoCanonical 3).symm.trans
          (Fin.castOrderIso (by decide : (2 * 3 - 1).choose (3 - 1) = 10)).toEquiv).symm
          s(e A, e B) ∈ (SimpleGraph.kneserGraph (Fin (2 * 3 - 1)) (3 - 1)).edgeSet),
      kneserCanonicalColoring 3 (by decide)
          ⟨Sym2.map ((centralIsoCanonical 3).symm.trans
            (Fin.castOrderIso (by decide : (2 * 3 - 1).choose (3 - 1) = 10)).toEquiv).symm
            s(e A, e B), hp'⟩ =
        kneserCanonicalColoring 3 (by decide) ⟨s(A, B), h⟩ := fun {A B} _ hp' ↦ by
    congr 1; apply Subtype.ext
    change Sym2.map equiv10.symm s(equiv10 A, equiv10 B) = s(A, B)
    simp
  dsimp only
  rw [hstep h₁ _, hstep h₂ _]

/-- Non-vacuity witness separation for `distanceColoredTwoRFactorLinearPaletteLanguage r`
(`r ≥ 2`): positive tripartite Kneser gadget vs negative `⊥` instance, both using `≤ 2 * r - 1`
colours. -/
theorem distanceColoredTwoLinearPalette_witness_separation {r : ℕ} (hr : 2 ≤ r) :
    ∃ X₁ X₂ : FinEdgeColoredGraph,
      X₁.2.1 ≤ 2 * r - 1 ∧ X₂.2.1 ≤ 2 * r - 1 ∧
      X₁ ∈ distanceColoredTwoRFactorLinearPaletteLanguage r ∧
      X₂ ∉ distanceColoredTwoRFactorLinearPaletteLanguage r := by
  let ρ := (2 * r - 1).choose (r - 1)
  have hρ : 1 ≤ ρ := Nat.le_trans (by decide) (choose_two_mul_sub_one_ge_three hr)
  let H₁ : FinHypergraph3 := ⟨3 * ρ, tripartiteHypergraph ρ hρ⟩
  refine ⟨finHypergraphToBarGHGraph r hr H₁, ⟨1, 0, ⊥, barBotEdgeColoring⟩,
    finHypergraphToBarGHGraph_palette_le hr H₁, by dsimp only; omega, ?_, ?_⟩
  · rw [finHypergraphToBarGHGraph_mem_iff hr H₁, mem_kRegularHypergraphOneInThreeLanguage_iff]
    exact ⟨tripartiteHypergraph_degree hρ, tripartiteHypergraph_hasOneInThreeColoring hρ⟩
  · rw [mem_distanceColoredTwoRFactorLinearPaletteLanguage_iff]
    exact fun h ↦ not_hasDistanceColoredFFactor_bot hr barBotEdgeColoring h.2

/-- Non-vacuity witness separation for `distanceColoredRFactorLanguage d r` for all `d ≥ 2`,
`r ≥ 2`. -/
theorem distanceColoredRFactor_witness_separation {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ X₁ X₂ : FinEdgeColoredGraph,
      X₁ ∈ distanceColoredRFactorLanguage d r ∧ X₂ ∉ distanceColoredRFactorLanguage d r := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hgt
  · obtain ⟨X₁, X₂, _, h2le, h1, h2⟩ := distanceColoredTwoLinearPalette_witness_separation hr
    rw [mem_distanceColoredTwoRFactorLinearPaletteLanguage_iff] at h1 h2
    exact ⟨X₁, X₂, (mem_distanceColoredRFactorLanguage_iff).mpr h1.2,
      fun h ↦ h2 ⟨h2le, (mem_distanceColoredRFactorLanguage_iff).mp h⟩⟩
  · let H₁ : FinHypergraph3 := ⟨3 * (r + 1), tripartiteHypergraph (r + 1) (by omega)⟩
    refine ⟨finHypergraphToGHGraph r hr H₁, ⟨1, 0, ⊥, barBotEdgeColoring⟩, ?_, ?_⟩
    · rw [mem_distanceColoredRFactorLanguage_iff]
      obtain ⟨e, he⟩ := finHypergraphToGHGraph_exists_iso hr (H := H₁)
        (tripartiteHypergraph_degree (by omega : 1 ≤ r + 1))
      have hcongr := hasDistanceColoredFFactor_congr e he (d := d) (fA := fun _ ↦ r)
        (fB := fun _ ↦ r) (fun _ ↦ rfl)
      rw [hcongr, hasDistanceColoredFFactor_ghGraph_iff_hasOneInThreeColoring hr hgt H₁.2
        (finIncOrd H₁ (tripartiteHypergraph_degree (by omega : 1 ≤ r + 1)))]
      exact tripartiteHypergraph_hasOneInThreeColoring (by omega : 1 ≤ r + 1)
    · rw [mem_distanceColoredRFactorLanguage_iff]
      exact not_hasDistanceColoredFFactor_bot hr _

/-- **Erratum 3 (`main.tex:1004-1006`)**: for disjoint `(r - 1)`-subsets `A, B` of
`Fin (2 * r - 1)` (`r ≥ 2`), the literal expression `[2r - 1] \ (A ∩ B)` printed in
`main.tex:1005-1006` has cardinality `2 * r - 1 ≥ 3` (whereas `card_univ_sdiff_union_eq_one` shows
`[2r - 1] \ (A ∪ B)` has cardinality `1`). -/
theorem kneser_inter_complement_card_eq {r : ℕ} (hr : 2 ≤ r) {A B : KVert r}
    (h : Disjoint A.1 B.1) :
    (Finset.univ \ (A.1 ∩ B.1)).card = 2 * r - 1 ∧
      3 ≤ (Finset.univ \ (A.1 ∩ B.1)).card := by
  have hinter : A.1 ∩ B.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
  rw [hinter, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
  exact ⟨rfl, by omega⟩

end Papers.arxiv_2311_09042
