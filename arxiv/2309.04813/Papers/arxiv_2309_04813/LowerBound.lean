module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2309_04813.BlowUp
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns
public import Papers.arxiv_2309_04813.UpperBound

import PaperLib.Order.Monotone.SignMonotone
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_04813.ChainContraction
import Papers.arxiv_2309_04813.DoubleMatching
import Papers.arxiv_2309_04813.DoublePattern
import Papers.arxiv_2309_04813.MainUpper

/-!
# Ramsey Lower Bounds and Extremal Constructions

Formalization of the lower-bound construction (Lemma 4.3, Theorem 4.1, and Theorem 1.3), the
comparison between upper and lower multiparameter bounds, and the uniform `L_r(n)` ceiling bound
and two-sided sandwich inequality for Lisa Sauermann and Dmitrii Zakharov,
*A Sharp Ramsey Theorem for Ordered Hypergraph Matchings* (`arXiv:2309.04813`,
`journal_version.tex`):

1. **$r$-partite base construction (`exists_rPartite_matching_maxCliqueSize_le`)**:
   Lemma `\label{obs-construction-partite}` via the positive-coordinate sharpness construction for
   the multi-dimensional Erdős–Szekeres theorem (`Order.exists_finset_real_pos_card_eq_prod`).
2. **Stronger chain-indexed lower bound (`exists_matching_chain_lower_bound`,
   `exists_matching_chain_lower_bound_maxCliqueSize`)**:
   Theorem `\label{thm-paramteters-lower-bound-stronger}` by induction on `r`, combining vertex
   doubling (`doubleMatching`), the $r$-partite construction, and lexicographic blow-up (`blowUp`).
3. **Maximizing multiparameter lower bound (`maxChainProd`, `exists_matching_max_chain_prod`)**:
   Theorem `\label{thm-paramteters-lower-bound}`, chain-sum comparison
   (`maxChainProd_le_two_pow_mul_sum`, `two_pow_mul_sum_le_const_mul_maxChainProd`), uniform
   construction (`exists_matching_uniform_lower_bound`), and the two-sided Ramsey bound
   (`ramseyMatchingNumber_le_ceil_rpow`, `ramseyMatchingNumber_sandwich`).

## Main declarations

- `edgePairPattern_mem_patternClass_of_isRPartite`,
  `exists_rPartite_matching_maxCliqueSize_le`.
- `exists_matching_chain_lower_bound`, `exists_matching_chain_lower_bound_maxCliqueSize`.
- `maxChainProd`, `maxChainProd_def`, `le_maxChainProd`,
  `exists_compMaximalChain_prod_eq_maxChainProd`, `exists_matching_max_chain_prod`,
  `maxChainProd_le_sum_chains_prod`, `sum_chains_prod_le_factorial_mul_maxChainProd`,
  `maxChainProd_le_two_pow_mul_sum`, `two_pow_mul_sum_le_const_mul_maxChainProd`,
  `exists_matching_uniform_lower_bound`, `ramseyMatchingNumber_le_ceil_rpow`,
  `ramseyMatchingNumber_sandwich`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 1 (lines 177–180): `ramseyMatchingNumber_le_ceil_rpow`, `ramseyMatchingNumber_sandwich`.
- Section 1 (Theorem `\label{thm-paramteters-lower-bound}`,
  lines 210–218): `maxChainProd`, `exists_matching_max_chain_prod`,
  `maxChainProd_le_two_pow_mul_sum`, `two_pow_mul_sum_le_const_mul_maxChainProd`.
- Section 4 (Theorem `\label{thm-paramteters-lower-bound-stronger}`, lines 454–462, 574–592):
  `exists_matching_chain_lower_bound`, `exists_matching_chain_lower_bound_maxCliqueSize`.
- Section 4 (Lemma `\label{obs-construction-partite}`, lines 555–570):
  `exists_rPartite_matching_maxCliqueSize_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset PaperLib

/-! ### Base $r$-partite construction -/

section PartiteConstruction

/-- In any $r$-partite ordered matching (`0 < r`), every pair of distinct edges forms a collectable
$r$-pattern belonging to `patternClass hr (Composition.ones r)`. -/
theorem edgePairPattern_mem_patternClass_of_isRPartite {r : ℕ} (hr : 0 < r) {V : Type*}
    [LinearOrder V] {H : OrderedMatching r V} (hH : IsRPartite H) {e f : Finset V}
    (he : e ∈ H.edges) (hf : f ∈ H.edges) (hne : e ≠ f) :
    edgePairPattern e f (H.card_eq e he) (H.card_eq f hf)
      (H.disjoint_of_ne he hf hne) ∈ patternClass hr (Composition.ones r) := by
  by_contra hnot
  have h1 := maxCliqueSize_le_one_of_isRPartite hr hH hnot
  rw [maxCliqueSize_le_one_iff] at h1
  exact h1 e he f hf hne rfl

private noncomputable def shiftRealEdge {r : ℕ} (M : ℝ) (z : Fin r → ℝ) : Finset ℝ :=
  Finset.univ.image fun i : Fin r ↦ ((i.1 + 1 : ℕ) : ℝ) * M + z i

private lemma mem_shiftRealEdge {r : ℕ} (M : ℝ) (z : Fin r → ℝ) {x : ℝ} :
    x ∈ shiftRealEdge M z ↔ ∃ i : Fin r, ((i.1 + 1 : ℕ) : ℝ) * M + z i = x := by
  simp [shiftRealEdge]

private lemma shiftRealEdge_strictMono {r : ℕ} {M : ℝ} (z : Fin r → ℝ)
    (hz : ∀ i : Fin r, 0 < z i ∧ z i < M) :
    StrictMono (fun i : Fin r ↦ ((i.1 + 1 : ℕ) : ℝ) * M + z i) := by
  intro a b hab
  have hle : ((a.1 + 2 : ℕ) : ℝ) ≤ ((b.1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by change a.1 < b.1 at hab; omega : a.1 + 2 ≤ b.1 + 1)
  have hM_nonneg : 0 ≤ M := le_trans (hz a).1.le (hz a).2.le
  have hmul : ((a.1 + 2 : ℕ) : ℝ) * M ≤ ((b.1 + 1 : ℕ) : ℝ) * M :=
    mul_le_mul_of_nonneg_right hle hM_nonneg
  have hadd : ((a.1 + 1 : ℕ) : ℝ) * M + M = ((a.1 + 2 : ℕ) : ℝ) * M := by push_cast; ring
  linarith [(hz a).2, (hz b).1]

private lemma shiftRealEdge_card {r : ℕ} {M : ℝ} (z : Fin r → ℝ)
    (hz : ∀ i : Fin r, 0 < z i ∧ z i < M) :
    (shiftRealEdge M z).card = r := by
  rw [shiftRealEdge, Finset.card_image_of_injective _ (shiftRealEdge_strictMono z hz).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma orderEmbOfFin_shiftRealEdge {r : ℕ} {M : ℝ} (z : Fin r → ℝ)
    (hz : ∀ i : Fin r, 0 < z i ∧ z i < M) (hc : (shiftRealEdge M z).card = r) (i : Fin r) :
    (shiftRealEdge M z).orderEmbOfFin hc i = ((i.1 + 1 : ℕ) : ℝ) * M + z i := by
  have hfun : (fun k : Fin r ↦ ((k.1 + 1 : ℕ) : ℝ) * M + z k) =
      ((shiftRealEdge M z).orderEmbOfFin hc : Fin r → ℝ) :=
    Finset.orderEmbOfFin_unique hc (fun k ↦ (mem_shiftRealEdge M z).mpr ⟨k, rfl⟩)
      (shiftRealEdge_strictMono z hz)
  exact (congr_fun hfun i).symm

private lemma shiftRealEdge_disjoint_of_ne {r : ℕ} {M : ℝ} {Z : Finset (Fin r → ℝ)}
    (hdist : PaperLib.Order.HasDistinctCoords Z)
    (hbound : ∀ z ∈ Z, ∀ i : Fin r, 0 < z i ∧ z i < M)
    {z₁ z₂ : Fin r → ℝ} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hne : z₁ ≠ z₂) :
    Disjoint (shiftRealEdge M z₁) (shiftRealEdge M z₂) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases (mem_shiftRealEdge M z₁).mp hx₁ with ⟨i, rfl⟩
  rcases (mem_shiftRealEdge M z₂).mp hx₂ with ⟨j, hj⟩
  have hM_nonneg : 0 ≤ M := le_trans (hbound z₁ hz₁ i).1.le (hbound z₁ hz₁ i).2.le
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hle : ((i.1 + 2 : ℕ) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by change i.1 < j.1 at hlt; omega : i.1 + 2 ≤ j.1 + 1)
      have hmul : ((i.1 + 2 : ℕ) : ℝ) * M ≤ ((j.1 + 1 : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right hle hM_nonneg
      have hadd : ((i.1 + 1 : ℕ) : ℝ) * M + M = ((i.1 + 2 : ℕ) : ℝ) * M := by push_cast; ring
      linarith [(hbound z₁ hz₁ i).2, (hbound z₂ hz₂ j).1]
    · rfl
    · exfalso
      have hle : ((j.1 + 2 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by change j.1 < i.1 at hgt; omega : j.1 + 2 ≤ i.1 + 1)
      have hmul : ((j.1 + 2 : ℕ) : ℝ) * M ≤ ((i.1 + 1 : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right hle hM_nonneg
      have hadd : ((j.1 + 1 : ℕ) : ℝ) * M + M = ((j.1 + 2 : ℕ) : ℝ) * M := by push_cast; ring
      linarith [(hbound z₂ hz₂ j).2, (hbound z₁ hz₁ i).1]
  subst hij
  have hzeq : z₁ i = z₂ i := by linarith
  exact hne (hdist z₁ hz₁ z₂ hz₂ i i hzeq).1

private lemma signLT_of_edgePairPattern_shiftRealEdge {r : ℕ} (hr : 0 < r) {M : ℝ}
    {Z : Finset (Fin r → ℝ)} (hdist : PaperLib.Order.HasDistinctCoords Z)
    (hbound : ∀ z ∈ Z, ∀ i : Fin r, 0 < z i ∧ z i < M)
    {z₁ z₂ : Fin r → ℝ} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hz0 : z₁ ⟨0, hr⟩ < z₂ ⟨0, hr⟩)
    {τ : {τ : Fin r → Bool // τ ⟨0, hr⟩ = true}}
    (he₁ : (shiftRealEdge M z₁).card = r) (he₂ : (shiftRealEdge M z₂).card = r)
    (hdisj : Disjoint (shiftRealEdge M z₁) (shiftRealEdge M z₂)) :
    let τc : {σ : Fin (Composition.ones r).length → Bool //
        σ ⟨0, (Composition.ones r).length_pos_iff.mpr hr⟩ = true} :=
      ⟨fun i ↦ τ.1 ⟨i.1, lt_of_lt_of_eq i.isLt (Composition.ones_length r)⟩, τ.2⟩
    edgePairPattern (shiftRealEdge M z₁) (shiftRealEdge M z₂) he₁ he₂ hdisj =
      patternOfCompSign hr (Composition.ones r) τc →
    PaperLib.Order.SignLT τ.1 z₁ z₂ := by
  intro τc hpat
  have hne : z₁ ≠ z₂ := fun h ↦ (hz0.ne (congr_fun h ⟨0, hr⟩)).elim
  let a (i : Fin r) : ℝ := ((i.1 + 1 : ℕ) : ℝ) * M + z₁ i
  let b (i : Fin r) : ℝ := ((i.1 + 1 : ℕ) : ℝ) * M + z₂ i
  have hab_ne : ∀ i : Fin r, a i ≠ b i := fun i heq ↦ by
    have hzeq : z₁ i = z₂ i := by dsimp only [a, b] at heq; linarith
    exact hne (hdist z₁ hz₁ z₂ hz₂ i i hzeq).1
  have hM_nonneg : 0 ≤ M := le_trans (hbound z₁ hz₁ ⟨0, hr⟩).1.le (hbound z₁ hz₁ ⟨0, hr⟩).2.le
  let f : Fin (2 * r) → ℝ := fun k ↦
    if k.1 % 2 = 0 then min (a ⟨k.1 / 2, by omega⟩) (b ⟨k.1 / 2, by omega⟩)
    else max (a ⟨k.1 / 2, by omega⟩) (b ⟨k.1 / 2, by omega⟩)
  have hf_mono : StrictMono f := by
    intro k₁ k₂ hk
    change k₁.1 < k₂.1 at hk
    dsimp only [f]
    by_cases hdiv : k₁.1 / 2 = k₂.1 / 2
    · have hk1_even : k₁.1 % 2 = 0 := by omega
      have hk2_odd : k₂.1 % 2 ≠ 0 := by omega
      rw [ite_eq_left hk1_even, ite_eq_right hk2_odd]
      have hsub : (⟨k₂.1 / 2, by omega⟩ : Fin r) = ⟨k₁.1 / 2, by omega⟩ := Fin.ext hdiv.symm
      rw [hsub]
      exact min_lt_max.mpr (hab_ne ⟨k₁.1 / 2, by omega⟩)
    · have hdiv_lt : k₁.1 / 2 < k₂.1 / 2 := by omega
      let i₁ : Fin r := ⟨k₁.1 / 2, by omega⟩
      let i₂ : Fin r := ⟨k₂.1 / 2, by omega⟩
      have hi_le : ((i₁.1 + 2 : ℕ) : ℝ) ≤ ((i₂.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i₁.1 + 2 ≤ i₂.1 + 1 by dsimp only [i₁, i₂]; omega)
      have hmul : ((i₁.1 + 2 : ℕ) : ℝ) * M ≤ ((i₂.1 + 1 : ℕ) : ℝ) * M :=
        mul_le_mul_of_nonneg_right hi_le hM_nonneg
      have hadd : ((i₁.1 + 1 : ℕ) : ℝ) * M + M = ((i₁.1 + 2 : ℕ) : ℝ) * M := by push_cast; ring
      have hlt_max : max (a i₁) (b i₁) < ((i₁.1 + 2 : ℕ) : ℝ) * M := by
        rw [max_lt_iff]
        exact ⟨by dsimp only [a]; linarith [(hbound z₁ hz₁ i₁).2],
          by dsimp only [b]; linarith [(hbound z₂ hz₂ i₁).2]⟩
      have hlt_min : ((i₂.1 + 1 : ℕ) : ℝ) * M < min (a i₂) (b i₂) := by
        rw [lt_min_iff]
        exact ⟨by dsimp only [a]; linarith [(hbound z₁ hz₁ i₂).1],
          by dsimp only [b]; linarith [(hbound z₂ hz₂ i₂).1]⟩
      have hL :
          (if k₁.1 % 2 = 0 then min (a ⟨k₁.1 / 2, by omega⟩) (b ⟨k₁.1 / 2, by omega⟩)
            else max (a ⟨k₁.1 / 2, by omega⟩) (b ⟨k₁.1 / 2, by omega⟩)) ≤
          max (a i₁) (b i₁) := by
        split_ifs
        · exact min_le_max
        · exact le_rfl
      have hR :
          min (a i₂) (b i₂) ≤
          (if k₂.1 % 2 = 0 then min (a ⟨k₂.1 / 2, by omega⟩) (b ⟨k₂.1 / 2, by omega⟩)
            else max (a ⟨k₂.1 / 2, by omega⟩) (b ⟨k₂.1 / 2, by omega⟩)) := by
        split_ifs
        · exact le_rfl
        · exact min_le_max
      exact lt_of_le_of_lt hL (lt_trans hlt_max (lt_of_le_of_lt hmul (lt_of_lt_of_le hlt_min hR)))
  have hf_mem : ∀ k : Fin (2 * r), f k ∈ shiftRealEdge M z₁ ∪ shiftRealEdge M z₂ := by
    intro k
    dsimp only [f]
    let i : Fin r := ⟨k.1 / 2, by omega⟩
    have ha_mem : a i ∈ shiftRealEdge M z₁ ∪ shiftRealEdge M z₂ :=
      Finset.mem_union_left _ ((mem_shiftRealEdge M z₁).mpr ⟨i, rfl⟩)
    have hb_mem : b i ∈ shiftRealEdge M z₁ ∪ shiftRealEdge M z₂ :=
      Finset.mem_union_right _ ((mem_shiftRealEdge M z₂).mpr ⟨i, rfl⟩)
    split_ifs <;> [rcases min_choice (a i) (b i) with h | h;
      rcases max_choice (a i) (b i) with h | h] <;>
      rw [h] <;> assumption
  have hcard_u : (shiftRealEdge M z₁ ∪ shiftRealEdge M z₂).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, he₁, he₂]; omega
  have hemb_eq : ((shiftRealEdge M z₁ ∪ shiftRealEdge M z₂).orderEmbOfFin hcard_u :
      Fin (2 * r) → ℝ) = f :=
    (Finset.orderEmbOfFin_unique hcard_u hf_mem hf_mono).symm
  have hmin1 : (shiftRealEdge M z₁).min' (Finset.card_pos.mp (by rw [he₁]; exact hr)) =
      a ⟨0, hr⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ ((mem_shiftRealEdge M z₁).mpr ⟨⟨0, hr⟩, rfl⟩)
    · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
      rcases (mem_shiftRealEdge M z₁).mp hx with ⟨i, rfl⟩
      exact (shiftRealEdge_strictMono z₁ (hbound z₁ hz₁)).monotone
        (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hmin2 : (shiftRealEdge M z₂).min' (Finset.card_pos.mp (by rw [he₂]; exact hr)) =
      b ⟨0, hr⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ ((mem_shiftRealEdge M z₂).mpr ⟨⟨0, hr⟩, rfl⟩)
    · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
      rcases (mem_shiftRealEdge M z₂).mp hx with ⟨i, rfl⟩
      exact (shiftRealEdge_strictMono z₂ (hbound z₂ hz₂)).monotone
        (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hfirst : firstEdge (shiftRealEdge M z₁) (shiftRealEdge M z₂) he₁ he₂ =
      shiftRealEdge M z₁ := by
    refine firstEdge_eq_left he₁ he₂ hr ?_
    rw [hmin1, hmin2]
    dsimp only [a, b]
    linarith
  rw [PaperLib.Order.signLT_iff]
  intro i
  let ic : Fin (Composition.ones r).length :=
    ⟨i.1, lt_of_lt_of_eq i.isLt (Composition.ones_length r).symm⟩
  have hk_bound : 2 * (Composition.ones r).sizeUpTo ic + 0 < 2 * r := by
    have hsu : (Composition.ones r).sizeUpTo ic = i.1 := by simp [ic]
    rw [hsu, add_zero]
    omega
  have hk_val : (⟨2 * (Composition.ones r).sizeUpTo ic + 0, hk_bound⟩ : Fin (2 * r)) =
      ⟨2 * i.1, by omega⟩ := Fin.ext (by simp [ic])
  have hpat_R := patternOfCompSign_firstHalf hr (Composition.ones r) τc ic 0
    (by rw [Composition.ones_blocksFun]; exact Nat.one_pos) hk_bound
  rw [hk_val] at hpat_R
  have hlet := congr_arg (fun P : Pattern r ↦ P.letter ⟨2 * i.1, by omega⟩) hpat
  rw [edgePairPattern_letter _ _ he₁ he₂ hdisj hcard_u, hfirst, congr_fun hemb_eq, hpat_R] at hlet
  have hf_2i : f ⟨2 * i.1, by omega⟩ = min (a i) (b i) := by
    dsimp only [f]
    have heven : (2 * i.1) % 2 = 0 := by omega
    rw [ite_eq_left heven]
    have hid : (⟨(2 * i.1) / 2, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
    rw [hid]
  rw [hf_2i] at hlet
  have hnot_b : b i ∉ shiftRealEdge M z₁ := fun hb ↦
    Finset.disjoint_left.mp hdisj hb ((mem_shiftRealEdge M z₂).mpr ⟨i, rfl⟩)
  have ha_in : a i ∈ shiftRealEdge M z₁ := (mem_shiftRealEdge M z₁).mpr ⟨i, rfl⟩
  have htau_iff : τ.1 i = true ↔ z₁ i < z₂ i := by
    have hτc_eq : τc.1 ic = τ.1 i := rfl
    rw [← hτc_eq, ← hlet, decide_eq_true_eq]
    constructor
    · intro hmem
      rcases min_choice (a i) (b i) with h | h
      · have hle : a i ≤ b i := min_eq_left_iff.mp h
        have hlt : a i < b i := lt_of_le_of_ne hle (hab_ne i)
        dsimp only [a, b] at hlt; linarith
      · exact (hnot_b (h ▸ hmem)).elim
    · intro hlt
      have hlt_ab : a i < b i := by dsimp only [a, b]; linarith
      rw [min_eq_left hlt_ab.le]
      exact ha_in
  split_ifs with hτi
  · exact htau_iff.mp hτi
  · have hnot_lt : ¬ z₁ i < z₂ i := fun h ↦ hτi (htau_iff.mpr h)
    have hne_z : z₁ i ≠ z₂ i := fun h ↦ hne (hdist z₁ hz₁ z₂ hz₂ i i h).1
    exact lt_of_le_of_ne (le_of_not_gt hnot_lt) hne_z.symm

/-- Construction of a nonempty $r$-partite integer ordered matching (`0 < r`) of size
`∏ P ∈ patternClass hr (Composition.ones r), m P` whose $P$-cliques have size at most `m P` for
`P ∈ patternClass hr (Composition.ones r)` and `1` elsewhere. -/
theorem exists_rPartite_matching_maxCliqueSize_le {r : ℕ} (hr : 0 < r)
    (m : Pattern r → ℕ) (hm_pos : ∀ P ∈ patternClass hr (Composition.ones r), 0 < m P) :
    ∃ H : OrderedMatching r ℤ,
      IsRPartite H ∧
      H.size = ∏ P ∈ patternClass hr (Composition.ones r), m P ∧
      (∀ P ∈ patternClass hr (Composition.ones r), maxCliqueSize H P ≤ m P) ∧
      (∀ P, P ∉ patternClass hr (Composition.ones r) → maxCliqueSize H P = 1) := by
  classical
  have hlen : (Composition.ones r).length = r := Composition.ones_length r
  let castIdx : Fin (Composition.ones r).length ≃ Fin r := finCongr hlen
  let signEquiv :
      {σ : Fin (Composition.ones r).length → Bool //
        σ ⟨0, (Composition.ones r).length_pos_iff.mpr hr⟩ = true} ≃
      {τ : Fin r → Bool // τ ⟨0, hr⟩ = true} :=
    { toFun := fun σ ↦ ⟨fun i ↦ σ.1 (castIdx.symm i), σ.2⟩
      invFun := fun τ ↦ ⟨fun i ↦ τ.1 (castIdx i), τ.2⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun τ ↦ Subtype.ext (funext fun i ↦ by simp) }
  let mτ : {τ : Fin r → Bool // τ ⟨0, hr⟩ = true} → ℕ :=
    fun τ ↦ m (patternOfCompSign hr (Composition.ones r) (signEquiv.symm τ))
  obtain ⟨Z, hZ_card, hZ_dist, hZ_pos, hZ_mono⟩ :=
    PaperLib.Order.exists_finset_real_pos_card_eq_prod hr mτ
  have hprod_eq :
      (∏ τ : {τ : Fin r → Bool // τ ⟨0, hr⟩ = true}, mτ τ) =
      ∏ P ∈ patternClass hr (Composition.ones r), m P := by
    rw [prod_patternClass hr (Composition.ones r) m]
    symm
    exact Fintype.prod_equiv signEquiv
      (fun σ ↦ m (patternOfCompSign hr (Composition.ones r) σ)) mτ fun σ ↦ by
      dsimp only [mτ]
      rw [signEquiv.symm_apply_apply]
  rw [hprod_eq] at hZ_card
  let M : ℝ := 1 + ∑ z ∈ Z, ∑ i : Fin r, z i
  have hbound : ∀ z ∈ Z, ∀ i : Fin r, 0 < z i ∧ z i < M := by
    intro z hz i
    refine ⟨hZ_pos z hz i, ?_⟩
    have hle1 : z i ≤ ∑ j : Fin r, z j :=
      Finset.single_le_sum (fun j _ ↦ (hZ_pos z hz j).le) (Finset.mem_univ i)
    have hle2 : ∑ j : Fin r, z j ≤ ∑ w ∈ Z, ∑ j : Fin r, w j :=
      Finset.single_le_sum
        (fun w hw ↦ Finset.sum_nonneg fun j _ ↦ (hZ_pos w hw j).le) hz
    dsimp only [M]
    linarith
  have hEdge_inj : Set.InjOn (shiftRealEdge M) (Z : Set (Fin r → ℝ)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hdisj := shiftRealEdge_disjoint_of_ne hZ_dist hbound (Finset.mem_coe.mp hz₁)
      (Finset.mem_coe.mp hz₂) hne
    rw [heq, Finset.disjoint_self_iff_empty] at hdisj
    have hc := shiftRealEdge_card z₂ (hbound z₂ (Finset.mem_coe.mp hz₂))
    rw [hdisj, Finset.card_empty] at hc
    omega
  let Hreal : OrderedMatching r ℝ :=
    { edges := Z.image (shiftRealEdge M)
      edge_card := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
        exact shiftRealEdge_card z (hbound z hz)
      pairwise_disjoint := fun e₁ he₁ e₂ he₂ hne ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨z₁, hz₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨z₂, hz₂, rfl⟩
        exact shiftRealEdge_disjoint_of_ne hZ_dist hbound hz₁ hz₂ fun h ↦ hne (h ▸ rfl) }
  have hHreal_part : IsRPartite Hreal := by
    intro e he f hf i j hij
    rcases Finset.mem_image.mp he with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨z₂, hz₂, rfl⟩
    rw [orderEmbOfFin_shiftRealEdge z₁ (hbound z₁ hz₁),
      orderEmbOfFin_shiftRealEdge z₂ (hbound z₂ hz₂)]
    have hM_nonneg : 0 ≤ M :=
      le_trans (hbound z₁ hz₁ i).1.le (hbound z₁ hz₁ i).2.le
    have hle : ((i.1 + 2 : ℕ) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i.1 + 2 ≤ j.1 + 1 by change i.1 < j.1 at hij; omega)
    have hmul : ((i.1 + 2 : ℕ) : ℝ) * M ≤ ((j.1 + 1 : ℕ) : ℝ) * M :=
      mul_le_mul_of_nonneg_right hle hM_nonneg
    have hadd : ((i.1 + 1 : ℕ) : ℝ) * M + M = ((i.1 + 2 : ℕ) : ℝ) * M := by push_cast; ring
    linarith [(hbound z₁ hz₁ i).2, (hbound z₂ hz₂ j).1]
  have hHreal_size : Hreal.size = ∏ P ∈ patternClass hr (Composition.ones r), m P := by
    rw [OrderedMatching.size_eq_card]
    exact (Finset.card_image_of_injOn hEdge_inj).trans hZ_card
  have hHreal_cl : ∀ P ∈ patternClass hr (Composition.ones r), maxCliqueSize Hreal P ≤ m P := by
    intro P hP
    rw [maxCliqueSize_le_iff]
    intro S hS
    rcases (mem_patternClass hr (Composition.ones r) P).mp hP with ⟨σ, rfl⟩
    let τ : {τ : Fin r → Bool // τ ⟨0, hr⟩ = true} := signEquiv σ
    have hσ_eq : signEquiv.symm τ = σ := signEquiv.symm_apply_apply σ
    let ZS : Finset (Fin r → ℝ) := Z.filter fun z ↦ shiftRealEdge M z ∈ S
    have hZS_card : ZS.card = S.card := by
      have himg : ZS.image (shiftRealEdge M) = S := by
        ext e
        simp only [Finset.mem_image, ZS, Finset.mem_filter]
        constructor
        · rintro ⟨z, ⟨_, hze⟩, rfl⟩; exact hze
        · intro heS
          rcases Finset.mem_image.mp (hS.1 heS) with ⟨z, hzZ, rfl⟩
          exact ⟨z, ⟨hzZ, heS⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injOn (hEdge_inj.mono (Finset.filter_subset _ _))]
    let X0 : Finset ℝ := ZS.image fun z ↦ z ⟨0, hr⟩
    have hx0_inj : Set.InjOn (fun z : Fin r → ℝ ↦ z ⟨0, hr⟩) (ZS : Set (Fin r → ℝ)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      exact hZ_dist.ne_of_ne (Finset.filter_subset _ _ hz₁)
        (Finset.filter_subset _ _ hz₂) hne ⟨0, hr⟩ heq
    have hX0_card : X0.card = S.card :=
      (Finset.card_image_of_injOn hx0_inj).trans hZS_card
    let xEmb : Fin S.card ↪o ℝ := X0.orderEmbOfFin hX0_card
    have hx_pre : ∀ ℓ : Fin S.card, ∃ z ∈ ZS, z ⟨0, hr⟩ = xEmb ℓ := fun ℓ ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem X0 hX0_card ℓ)
    let zSeq : Fin S.card → (Fin r → ℝ) := fun ℓ ↦ (hx_pre ℓ).choose
    have hzSeq_ZS : ∀ ℓ : Fin S.card, zSeq ℓ ∈ ZS := fun ℓ ↦ (hx_pre ℓ).choose_spec.1
    have hzSeq_Z : ∀ ℓ : Fin S.card, zSeq ℓ ∈ Z := fun ℓ ↦
      (Finset.mem_filter.mp (hzSeq_ZS ℓ)).1
    have hzSeq_x0 : ∀ ℓ : Fin S.card, zSeq ℓ ⟨0, hr⟩ = xEmb ℓ := fun ℓ ↦
      (hx_pre ℓ).choose_spec.2
    have hzSeq_mono : PaperLib.Order.IsSignMonotone τ.1 zSeq := by
      rw [PaperLib.Order.isSignMonotone_iff]
      intro a b hab
      have hz0_lt : zSeq a ⟨0, hr⟩ < zSeq b ⟨0, hr⟩ := by
        rw [hzSeq_x0 a, hzSeq_x0 b]; exact xEmb.strictMono hab
      have hne_z : zSeq a ≠ zSeq b := fun h ↦ (hz0_lt.ne (congr_fun h ⟨0, hr⟩)).elim
      have he1_S : shiftRealEdge M (zSeq a) ∈ S := (Finset.mem_filter.mp (hzSeq_ZS a)).2
      have he2_S : shiftRealEdge M (zSeq b) ∈ S := (Finset.mem_filter.mp (hzSeq_ZS b)).2
      have hdisj := shiftRealEdge_disjoint_of_ne hZ_dist hbound (hzSeq_Z a) (hzSeq_Z b) hne_z
      have hne_e : shiftRealEdge M (zSeq a) ≠ shiftRealEdge M (zSeq b) := by
        intro heq
        rw [heq, Finset.disjoint_self_iff_empty] at hdisj
        have hc := shiftRealEdge_card (zSeq b) (hbound _ (hzSeq_Z b))
        rw [hdisj, Finset.card_empty] at hc
        omega
      have hpat_ab := hS.pattern_eq he1_S he2_S hne_e
      have hsig_eq :
          (⟨fun i ↦ τ.1 ⟨i.1, lt_of_lt_of_eq i.isLt hlen⟩, τ.2⟩ :
            {σ : Fin (Composition.ones r).length → Bool //
              σ ⟨0, (Composition.ones r).length_pos_iff.mpr hr⟩ = true}) = σ := by
        rw [← hσ_eq]
        exact Subtype.ext (funext fun _ ↦ rfl)
      exact signLT_of_edgePairPattern_shiftRealEdge hr hZ_dist hbound (hzSeq_Z a) (hzSeq_Z b)
        hz0_lt (Hreal.card_eq _ (hS.1 he1_S)) (Hreal.card_eq _ (hS.1 he2_S))
        (Hreal.disjoint_of_ne (hS.1 he1_S) (hS.1 he2_S) hne_e)
        (hpat_ab.trans (congrArg (patternOfCompSign hr (Composition.ones r)) hsig_eq.symm))
    have hle := hZ_mono τ S.card zSeq hzSeq_Z hzSeq_mono
    dsimp only [mτ] at hle
    rwa [hσ_eq] at hle
  obtain ⟨H, hH_size, hH_part, hH_cl⟩ := hHreal_part.exists_int_realization
  have hH_pos : 0 < H.size := by
    rw [hH_size, hHreal_size]
    exact Finset.prod_pos hm_pos
  have hH_ne : H.edges.Nonempty := by
    rwa [OrderedMatching.size_eq_card, Finset.card_pos] at hH_pos
  refine ⟨H, hH_part, hH_size.trans hHreal_size, fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · rw [hH_cl P]; exact hHreal_cl P hP
  · exact maxCliqueSize_eq_one_of_isRPartite hr hH_ne hH_part hP

end PartiteConstruction

/-! ### Stronger chain-indexed lower bound -/

section StrongerLowerBound

private lemma maxCliqueSize_eq_of_realization {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} {H' : OrderedMatching r ℤ}
    (h : ∀ (P : Pattern r) (k : ℕ),
      (∀ S, IsPatternClique H P S → S.card ≤ k) ↔
      (∀ S', IsPatternClique H' P S' → S'.card ≤ k)) (P : Pattern r) :
    maxCliqueSize H' P = maxCliqueSize H P := by
  apply le_antisymm
  · rw [maxCliqueSize_le_iff, ← h P (maxCliqueSize H P)]
    intro S hS; exact card_le_maxCliqueSize hS
  · rw [maxCliqueSize_le_iff, h P (maxCliqueSize H' P)]
    intro S' hS'; exact card_le_maxCliqueSize hS'

/-- For every positive integer `r`, every maximal chain `ch` of ordered partitions of `r`, and any
positive integer weights `m P > 0` for `P ∈ chainPatternUnion hr ch`, there exists an ordered
`r`-uniform hypergraph matching `H` on `ℤ` of size `∏ P ∈ chainPatternUnion hr ch, m P` such that
every pair of distinct edges in `H` forms a pattern in `chainPatternUnion hr ch`, and for every
`P ∈ chainPatternUnion hr ch`, every `P`-clique in `H` has size at most `m P`. -/
theorem exists_matching_chain_lower_bound {r : ℕ} (hr : 0 < r)
    (ch : CompMaximalChain r hr) (m : Pattern r → ℕ)
    (hm_pos : ∀ P ∈ chainPatternUnion hr ch, 0 < m P) :
    ∃ H : OrderedMatching r ℤ,
      H.size = ∏ P ∈ chainPatternUnion hr ch, m P ∧
      (∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges) (hne : e ≠ f),
        edgePairPattern e f (H.card_eq e he) (H.card_eq f hf)
          (H.disjoint_of_ne he hf hne) ∈ chainPatternUnion hr ch) ∧
      (∀ P ∈ chainPatternUnion hr ch, ∀ S : Finset (Finset ℤ),
        IsPatternClique H P S → S.card ≤ m P) := by
  classical
  induction r, hr using Nat.le_induction with
  | base =>
    have hr1 : 0 < Nat.succ 0 := Nat.one_pos
    have hch1 : chainPatternUnion hr1 ch = patternClass hr1 (Composition.ones 1) := by
      ext P
      rw [mem_chainPatternUnion]
      constructor
      · rintro ⟨k, hk⟩
        have hlen_k : (ch.seq k).length = 1 := by
          have hpos := (ch.seq k).length_pos_iff.mpr hr1
          have hle := (ch.seq k).length_le
          omega
        have hseq_ones : ch.seq k = Composition.ones 1 :=
          Composition.eq_ones_iff_length.mpr hlen_k
        rwa [hseq_ones] at hk
      · intro hP
        refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
        have hlen0 : (ch.seq ⟨0, Nat.succ_pos _⟩).length = 1 := by
          have hpos := (ch.seq ⟨0, Nat.succ_pos _⟩).length_pos_iff.mpr hr1
          have hle := (ch.seq ⟨0, Nat.succ_pos _⟩).length_le
          omega
        have hseq0_ones : ch.seq ⟨0, Nat.succ_pos _⟩ = Composition.ones 1 :=
          Composition.eq_ones_iff_length.mpr hlen0
        rwa [hseq0_ones]
    have hm1 : ∀ P ∈ patternClass hr1 (Composition.ones 1), 0 < m P := fun P hP ↦
      hm_pos P (hch1 ▸ hP)
    obtain ⟨H, hH_part, hH_sz, hH_cl, _⟩ :=
      exists_rPartite_matching_maxCliqueSize_le hr1 m hm1
    refine ⟨H, hH_sz.trans (by rw [hch1]), fun e he f hf hne ↦ ?_, fun P hP S hS ↦ ?_⟩
    · rw [hch1]
      exact edgePairPattern_mem_patternClass_of_isRPartite hr1 hH_part he hf hne
    · rw [hch1] at hP
      exact (card_le_maxCliqueSize hS).trans (hH_cl P hP)
  | succ r' hr' ih =>
    have hr : 0 < r' + 1 := Nat.succ_pos r'
    have hsingle_len : (Composition.single (r' + 1) hr).length = 1 := Composition.single_length hr
    let j : Fin r' := contractIndex hr' ch
    let ch' : CompMaximalChain r' hr' := contractChain hr' ch
    let m' : Pattern r' → ℕ := fun P' ↦ m (doublePattern j P')
    have hm'_pos : ∀ P' ∈ chainPatternUnion hr' ch', 0 < m' P' := by
      intro P' hP'
      obtain ⟨i, hi⟩ := doublePattern_mem_chainPatternUnion hr' ch hP'
      exact hm_pos (doublePattern j P') ((mem_chainPatternUnion hr ch _).mpr ⟨_, hi⟩)
    obtain ⟨H', hH'_sz, hH'_pair, hH'_cl⟩ := ih ch' m' hm'_pos
    let Hstar : OrderedMatching (r' + 1) ℤ := doubleMatching j H'
    have hHstar_sz : Hstar.size =
        ∏ i : Fin r', ∏ P ∈ patternClass hr (ch.seq ⟨i.1, by omega⟩), m P := by
      rw [doubleMatching_size, hH'_sz]
      exact (prod_chainPatternUnion_contractChain hr' ch m).symm
    have hHstar_pair : ∀ e (he : e ∈ Hstar.edges) f (hf : f ∈ Hstar.edges) (hne : e ≠ f),
        ∃ i : Fin r',
          edgePairPattern e f (Hstar.card_eq e he) (Hstar.card_eq f hf)
            (Hstar.disjoint_of_ne he hf hne) ∈
            patternClass hr (ch.seq ⟨i.1, by omega⟩) := by
      intro e he f hf hne
      obtain ⟨e', he', f', hf', hne', heq⟩ := edgePairPattern_mem_doubleMatching j H' he hf hne
      rw [heq]
      exact doublePattern_mem_chainPatternUnion hr' ch (hH'_pair e' he' f' hf' hne')
    have hHstar_prefix_le : ∀ (i : Fin r') (P : Pattern (r' + 1)),
        P ∈ patternClass hr (ch.seq ⟨i.1, by omega⟩) →
        maxCliqueSize Hstar P ≤ m P := by
      intro i P hP
      have hk_lt : i.1 < r' + 1 - (Composition.single (r' + 1) hr).length + 1 := by omega
      have hb := contractIndex_notMem_boundaries hr' ch i.1 (by omega) hk_lt
      rcases (mem_patternClass_iff_exists_doublePattern j hr' (ch.seq ⟨i.1, hk_lt⟩) hb P).mp hP
        with ⟨P', hP', rfl⟩
      have hP'_ch : P' ∈ chainPatternUnion hr' ch' := by
        rw [mem_chainPatternUnion]
        refine ⟨⟨i.1, by rw [Composition.single_length hr']; omega⟩, ?_⟩
        rw [contractChain_seq_eq hr' ch _ hk_lt hb]
        exact hP'
      have hle1 := maxCliqueSize_doubleMatching_doublePattern_le j H' P'
      have hle2 : maxCliqueSize H' P' ≤ m (doublePattern j P') := by
        rw [maxCliqueSize_le_iff]
        exact hH'_cl P' hP'_ch
      exact hle1.trans hle2
    have hHstar_off_prefix_le : ∀ P : Pattern (r' + 1),
        (∀ i : Fin r', P ∉ patternClass hr (ch.seq ⟨i.1, by omega⟩)) →
        maxCliqueSize Hstar P ≤ 1 := by
      intro P hP
      rw [maxCliqueSize_le_one_iff]
      intro e he f hf hne hpat
      obtain ⟨i, hi⟩ := hHstar_pair e he f hf hne
      exact hP i (hpat ▸ hi)
    have hones_last : Composition.ones (r' + 1) =
        ch.seq (Fin.last (r' + 1 - (Composition.single (r' + 1) hr).length)) :=
      ch.last_eq_ones.symm
    have hm_ones : ∀ P ∈ patternClass hr (Composition.ones (r' + 1)), 0 < m P := by
      intro P hP
      rw [hones_last] at hP
      exact hm_pos P ((mem_chainPatternUnion hr ch P).mpr ⟨_, hP⟩)
    obtain ⟨Hr, hHr_part, hHr_sz, hHr_cl, hHr_off⟩ :=
      exists_rPartite_matching_maxCliqueSize_le hr m hm_ones
    let Hlex : OrderedMatching (r' + 1) (ℤ ×ₗ ℤ) := blowUp Hstar Hr
    have hch_len : r' + 1 - (Composition.single (r' + 1) hr).length + 1 = r' + 1 := by omega
    have hsplit_union : ∏ P ∈ chainPatternUnion hr ch, m P =
        (∏ i : Fin r', ∏ P ∈ patternClass hr (ch.seq ⟨i.1, by omega⟩), m P) *
        ∏ P ∈ patternClass hr (Composition.ones (r' + 1)), m P := by
      rw [chainPatternUnion_def, Finset.prod_biUnion (pairwiseDisjoint_patternClass_chain hr ch)]
      let eIdx : Fin (r' + 1) ≃ Fin (r' + 1 - (Composition.single (r' + 1) hr).length + 1) :=
        finCongr hch_len.symm
      have hprod_reindex :
          (∏ k : Fin (r' + 1 - (Composition.single (r' + 1) hr).length + 1),
            ∏ P ∈ patternClass hr (ch.seq k), m P) =
          ∏ k : Fin (r' + 1), ∏ P ∈ patternClass hr (ch.seq (eIdx k)), m P :=
        (Fintype.prod_equiv eIdx
          (fun k ↦ ∏ P ∈ patternClass hr (ch.seq (eIdx k)), m P)
          (fun k ↦ ∏ P ∈ patternClass hr (ch.seq k), m P) fun _ ↦ rfl).symm
      rw [hprod_reindex, Fin.prod_univ_castSucc]
      congr 1
      have hlast_eq : eIdx (Fin.last r') =
          Fin.last (r' + 1 - (Composition.single (r' + 1) hr).length) := by
        ext; dsimp only [eIdx]; simp only [finCongr_apply, Fin.val_cast, Fin.val_last]; omega
      rw [hlast_eq, ← hones_last]
    have hHlex_sz : Hlex.size = ∏ P ∈ chainPatternUnion hr ch, m P := by
      rw [blowUp_size, hHstar_sz, hHr_sz, hsplit_union]
    have hnot_ones_of_prefix : ∀ i : Fin r', ∀ P : Pattern (r' + 1),
        P ∈ patternClass hr (ch.seq ⟨i.1, by omega⟩) →
        P ∉ patternClass hr (Composition.ones (r' + 1)) := by
      intro i P hP hP_ones
      let k : Fin (r' + 1 - (Composition.single (r' + 1) hr).length + 1) := ⟨i.1, by omega⟩
      have hne_comp : ch.seq k ≠ Composition.ones (r' + 1) := by
        intro heq
        have h1 : (ch.seq k).length = (Composition.single (r' + 1) hr).length + k.1 :=
          ch.length_eq k
        have hlen_ones : (ch.seq k).length = r' + 1 := by
          rw [heq, Composition.ones_length]
        have hval_i : k.1 < r' := i.isLt
        have h1' : (ch.seq k).length = 1 + k.1 := h1.trans (congrArg (· + k.1) hsingle_len)
        omega
      exact Finset.disjoint_left.mp (disjoint_patternClass hr hne_comp) hP hP_ones
    have hHlex_cl : ∀ P ∈ chainPatternUnion hr ch, maxCliqueSize Hlex P ≤ m P := by
      intro P hP
      have hblow := maxCliqueSize_blowUp_le Hstar hHr_part P
      rcases (mem_chainPatternUnion hr ch P).mp hP with ⟨k, hk⟩
      by_cases hk_lt : k.1 < r'
      · have hk_eq : k = ⟨k.1, by omega⟩ := Fin.ext rfl
        rw [hk_eq] at hk
        have h1 := hHstar_prefix_le ⟨k.1, hk_lt⟩ P hk
        have h2 := hHr_off P (hnot_ones_of_prefix ⟨k.1, hk_lt⟩ P hk)
        rw [h2, mul_one] at hblow
        exact hblow.trans h1
      · have hk_isLt : k.1 < r' + 1 - (Composition.single (r' + 1) hr).length + 1 := k.isLt
        have hk_last : k = Fin.last (r' + 1 - (Composition.single (r' + 1) hr).length) :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hk_last, ← hones_last] at hk
        have h1 : maxCliqueSize Hstar P ≤ 1 := hHstar_off_prefix_le P fun i hi ↦
          hnot_ones_of_prefix i P hi hk
        have h2 := hHr_cl P hk
        have hmul : maxCliqueSize Hstar P * maxCliqueSize Hr P ≤ 1 * m P :=
          Nat.mul_le_mul h1 h2
        rw [one_mul] at hmul
        exact hblow.trans hmul
    have hHlex_off : ∀ P, P ∉ chainPatternUnion hr ch → maxCliqueSize Hlex P ≤ 1 := by
      intro P hP
      have hblow := maxCliqueSize_blowUp_le Hstar hHr_part P
      have h1 : maxCliqueSize Hstar P ≤ 1 := hHstar_off_prefix_le P fun i hi ↦
        hP ((mem_chainPatternUnion hr ch P).mpr ⟨_, hi⟩)
      have hP_ones : P ∉ patternClass hr (Composition.ones (r' + 1)) := fun h ↦
        hP ((mem_chainPatternUnion hr ch P).mpr ⟨_, hones_last ▸ h⟩)
      have h2 := hHr_off P hP_ones
      rw [h2, mul_one] at hblow
      exact hblow.trans h1
    obtain ⟨H, hH_sz, hH_cl_iff⟩ := Hlex.exists_int_realization
    refine ⟨H, hH_sz.trans hHlex_sz, fun e he f hf hne ↦ ?_, fun P hP S hS ↦ ?_⟩
    · by_contra hnot
      let P := edgePairPattern e f (H.card_eq e he) (H.card_eq f hf) (H.disjoint_of_ne he hf hne)
      have hle : maxCliqueSize H P ≤ 1 := by
        rw [maxCliqueSize_eq_of_realization hH_cl_iff P]
        exact hHlex_off P hnot
      rw [maxCliqueSize_le_one_iff] at hle
      exact hle e he f hf hne rfl
    · exact (hH_cl_iff P (m P)).mp
        (fun S0 hS0 ↦ (card_le_maxCliqueSize hS0).trans (hHlex_cl P hP)) S hS

/-- Maximum-$P$-clique rephrasing of the chain-indexed lower bound: `maxCliqueSize H P ≤ m P`
for `P ∈ chainPatternUnion hr ch`, and `maxCliqueSize H P = 1` for all other `P`. -/
theorem exists_matching_chain_lower_bound_maxCliqueSize {r : ℕ} (hr : 0 < r)
    (ch : CompMaximalChain r hr) (m : Pattern r → ℕ)
    (hm_pos : ∀ P ∈ chainPatternUnion hr ch, 0 < m P) :
    ∃ H : OrderedMatching r ℤ,
      H.size = ∏ P ∈ chainPatternUnion hr ch, m P ∧
      (∀ P ∈ chainPatternUnion hr ch, maxCliqueSize H P ≤ m P) ∧
      (∀ P, P ∉ chainPatternUnion hr ch → maxCliqueSize H P = 1) := by
  obtain ⟨H, hsz, hpair, hcl⟩ := exists_matching_chain_lower_bound hr ch m hm_pos
  have hH_pos : 0 < H.size := hsz ▸ Finset.prod_pos hm_pos
  have hH_ne : H.edges.Nonempty := by rwa [OrderedMatching.size_eq_card, Finset.card_pos] at hH_pos
  refine ⟨H, hsz, fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · rw [maxCliqueSize_le_iff]; exact hcl P hP
  · refine le_antisymm ?_ (one_le_maxCliqueSize hH_ne P)
    rw [maxCliqueSize_le_one_iff]
    intro e he f hf hne hpat
    exact hP (hpat ▸ hpair e he f hf hne)

end StrongerLowerBound

/-! ### Multiparameter lower bound, upper–lower comparison, and `L_r(n)` bounds -/

section MainLowerBound

/-- The maximum over all maximal chains $\lambda^{(1)} \succ \dots \succ \lambda^{(r)}$ of
$\prod_{P \in \mathcal{P}(\lambda^{(1)}) \cup \dots \cup \mathcal{P}(\lambda^{(r)})} m_P$. -/
noncomputable def maxChainProd {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) : ℕ :=
  (Finset.univ : Finset (CompMaximalChain r hr)).sup fun ch ↦
    ∏ P ∈ chainPatternUnion hr ch, m P

/-- Definitional characterization of `maxChainProd`. -/
theorem maxChainProd_def {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) :
    maxChainProd hr m =
      (Finset.univ : Finset (CompMaximalChain r hr)).sup fun ch ↦
        ∏ P ∈ chainPatternUnion hr ch, m P := rfl

/-- Every maximal chain product is bounded above by `maxChainProd hr m`. -/
theorem le_maxChainProd {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ)
    (ch : CompMaximalChain r hr) :
    ∏ P ∈ chainPatternUnion hr ch, m P ≤ maxChainProd hr m :=
  Finset.le_sup (f := fun ch ↦ ∏ P ∈ chainPatternUnion hr ch, m P) (Finset.mem_univ ch)

/-- There exists a maximal chain `ch` attaining `maxChainProd hr m`. -/
theorem exists_compMaximalChain_prod_eq_maxChainProd {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) :
    ∃ ch : CompMaximalChain r hr,
      ∏ P ∈ chainPatternUnion hr ch, m P = maxChainProd hr m := by
  obtain ⟨ch, _, hch⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun ch : CompMaximalChain r hr ↦ ∏ P ∈ chainPatternUnion hr ch, m P
  exact ⟨ch, hch.symm⟩

/-- For any `0 < r` and any positive integer weights `m P > 0` for collectable $r$-patterns `P`,
there exists an ordered $r$-uniform hypergraph matching `H` on `ℤ` such that every $P$-clique (for
collectable `P`) has size at most `m P` and `H.size = maxChainProd hr m`. -/
theorem exists_matching_max_chain_prod {r : ℕ} (hr : 0 < r)
    (m : Pattern r → ℕ) (hm_pos : ∀ P, IsCollectable hr P → 0 < m P) :
    ∃ H : OrderedMatching r ℤ,
      (∀ P, IsCollectable hr P → ∀ S : Finset (Finset ℤ), IsPatternClique H P S →
        S.card ≤ m P) ∧
      H.size = maxChainProd hr m := by
  obtain ⟨ch, hch⟩ := exists_compMaximalChain_prod_eq_maxChainProd hr m
  have hm_ch : ∀ P ∈ chainPatternUnion hr ch, 0 < m P := fun P hP ↦
    hm_pos P (isCollectable_of_mem_chainPatternUnion hr hP)
  obtain ⟨H, hsz, hpair, hcl⟩ := exists_matching_chain_lower_bound hr ch m hm_ch
  refine ⟨H, fun P hP S hS ↦ ?_, hsz.trans hch⟩
  by_cases hmem : P ∈ chainPatternUnion hr ch
  · exact hcl P hmem S hS
  · have hle1 : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e he f hf ↦ ?_
      by_contra hne
      exact hmem (hS.pattern_eq he hf hne ▸ hpair e (hS.1 he) f (hS.1 hf) hne)
    exact hle1.trans (hm_pos P hP)

/-- The maximum chain product is at most the sum of chain products over all maximal chains. -/
theorem maxChainProd_le_sum_chains_prod {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) :
    maxChainProd hr m ≤
      ∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P := by
  obtain ⟨ch, hch⟩ := exists_compMaximalChain_prod_eq_maxChainProd hr m
  rw [← hch]
  exact Finset.single_le_sum
    (f := fun ch : CompMaximalChain r hr ↦ ∏ P ∈ chainPatternUnion hr ch, m P)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ch)

/-- The sum over all maximal chains is bounded by `(r - 1)!` times `maxChainProd hr m`. -/
theorem sum_chains_prod_le_factorial_mul_maxChainProd {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) :
    (∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P) ≤
      (r - 1).factorial * maxChainProd hr m := by
  calc ∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P
      ≤ ∑ _ch : CompMaximalChain r hr, maxChainProd hr m :=
        Finset.sum_le_sum fun ch _ ↦ le_maxChainProd hr m ch
    _ = (r - 1).factorial * maxChainProd hr m := by
        rw [Finset.sum_const, Finset.card_univ, card_compMaximalChain hr, smul_eq_mul]

/-- Lower comparison bound between the multiparameter lower and upper bounds:
`maxChainProd hr m ≤ 2 ^ (r - 1) * ∑ ch, ∏ P, m P`. -/
theorem maxChainProd_le_two_pow_mul_sum {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) :
    maxChainProd hr m ≤
      2 ^ (r - 1) * ∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P := by
  have h1 := maxChainProd_le_sum_chains_prod hr m
  have hpow : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  calc maxChainProd hr m
      = 1 * maxChainProd hr m := (one_mul _).symm
    _ ≤ 2 ^ (r - 1) * ∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P :=
        Nat.mul_le_mul hpow h1

/-- Upper comparison bound between the multiparameter lower and upper bounds:
`2 ^ (r - 1) * ∑ ch, ∏ P, m P ≤ 2 ^ (r - 1) * (r - 1)! * maxChainProd hr m`. -/
theorem two_pow_mul_sum_le_const_mul_maxChainProd {r : ℕ} (hr : 0 < r) (m : Pattern r → ℕ) :
    2 ^ (r - 1) * (∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P) ≤
      2 ^ (r - 1) * (r - 1).factorial * maxChainProd hr m := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (sum_chains_prod_le_factorial_mul_maxChainProd hr m)

/-- Uniform multiparameter specialization: for any `0 < r` and `0 < m`, there exists an ordered
$r$-uniform matching `H` on `ℤ` of size `m ^ (2 ^ r - 1)` with no $P$-clique of size exceeding `m`
for any $r$-pattern `P`. -/
theorem exists_matching_uniform_lower_bound {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    ∃ H : OrderedMatching r ℤ,
      H.size = m ^ (2 ^ r - 1) ∧
      ∀ P : Pattern r, ∀ S : Finset (Finset ℤ), IsPatternClique H P S → S.card ≤ m := by
  obtain ⟨ch⟩ := (inferInstance : Nonempty (CompMaximalChain r hr))
  obtain ⟨H, hsz, hpair, hcl⟩ :=
    exists_matching_chain_lower_bound hr ch (fun _ ↦ m) fun _ _ ↦ hm
  have hsz_eq : H.size = m ^ (2 ^ r - 1) := by
    rw [hsz, Finset.prod_const, card_chainPatternUnion_maximal hr ch]
  refine ⟨H, hsz_eq, fun P S hS ↦ ?_⟩
  by_cases hmem : P ∈ chainPatternUnion hr ch
  · exact hcl P hmem S hS
  · have hle1 : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e he f hf ↦ ?_
      by_contra hne
      exact hmem (hS.pattern_eq he hf hne ▸ hpair e (hS.1 he) f (hS.1 hf) hne)
    exact hle1.trans hm

/-- Ceiling-root upper bound on the Ramsey matching function `ramseyMatchingNumber r n`:
for all `0 < r` and `n : ℕ`, `ramseyMatchingNumber r n ≤ Nat.ceil ((n : ℝ) ^ (1 / (2 ^ r - 1)))`. -/
theorem ramseyMatchingNumber_le_ceil_rpow {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ramseyMatchingNumber r n ≤
      Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ))) := by
  set d : ℕ := 2 ^ r - 1
  have hd_pos : 0 < d := by
    have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) hr
    omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let H0 : OrderedMatching r ℤ :=
      { edges := ∅
        edge_card := fun _ h ↦ (Finset.notMem_empty _ h).elim
        pairwise_disjoint := by simp }
    have hL0 : ramseyMatchingNumber r 0 ≤ maxAnyCliqueSize H0 :=
      ramseyMatchingNumber_le_maxAnyCliqueSize H0 rfl
    have hmax0 : maxAnyCliqueSize H0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [maxAnyCliqueSize_le_iff]
      intro P S hS
      have hsub : S = ∅ := Finset.subset_empty.mp hS.1
      rw [hsub, Finset.card_empty]
    omega
  · set m : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    have hm_pos : 0 < m := Nat.ceil_pos.mpr hrpow_pos
    have hle_mR : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
    have hpow_le : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤ (m : ℝ) ^ d :=
      pow_le_pow_left₀ hrpow_pos.le hle_mR d
    have hpow_n : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel hdR_pos.ne', Real.rpow_one]
    rw [hpow_n] at hpow_le
    have hn_le_md : n ≤ m ^ d := by exact_mod_cast hpow_le
    obtain ⟨H, hH_sz, hH_cl⟩ := exists_matching_uniform_lower_bound hr hm_pos
    have hn_le_card : n ≤ H.edges.card := by
      rw [← OrderedMatching.size_eq_card, hH_sz]; exact hn_le_md
    obtain ⟨S, hSH, hScard⟩ := Finset.exists_subset_card_eq hn_le_card
    let H' : OrderedMatching r ℤ := H.submatching S hSH
    have hH'_sz : H'.size = n := by
      rw [OrderedMatching.size_eq_card, OrderedMatching.submatching_edges, hScard]
    have hL_le : maxAnyCliqueSize H' ≤ m := by
      rw [maxAnyCliqueSize_le_iff]
      intro P T hT
      exact hH_cl P T (hT.of_submatching hSH)
    exact (ramseyMatchingNumber_le_maxAnyCliqueSize H' hH'_sz).trans hL_le

/-- Two-sided Ramsey matching inequality: for all `0 < r` and `0 < n`,
`(1 / 2) * n ^ (1 / (2 ^ r - 1)) < ramseyMatchingNumber r n ≤ Nat.ceil (n ^ (1 / (2 ^ r - 1)))`. -/
theorem ramseyMatchingNumber_sandwich {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) <
        (ramseyMatchingNumber r n : ℝ) ∧
      (ramseyMatchingNumber r n : ℝ) ≤
        (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ))) : ℝ) :=
  ⟨ramseyMatchingNumber_gt_half_rpow hr hn,
    Nat.cast_le.mpr (ramseyMatchingNumber_le_ceil_rpow hr n)⟩

end MainLowerBound

end Papers.arxiv_2309_04813
