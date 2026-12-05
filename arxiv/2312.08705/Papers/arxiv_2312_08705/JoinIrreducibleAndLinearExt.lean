module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bouquet, Andrés R. Vindas-Meléndez,
   "Combinatorial Results on Barcode Lattices", arXiv:2312.08705,
   https://arxiv.org/abs/2312.08705, DOI: https://doi.org/10.1007/s11083-024-09670-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Order.Extension.ForestPoset
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2312_08705.NewmanLattice

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Combinatorial Barcode Lattices: Join-Irreducibles, Base Posets, and Linear Extensions

Building on `Papers.arxiv_2312_08705.Basic` and `Papers.arxiv_2312_08705.NewmanLattice`, this
module formalizes the remaining Section 3 results of `main.tex`
(lines 349–520):

1. **Join-irreducible elements (`SupIrred`)**: transfer of sup-irreducibility from `BL(m)` to
   `L(m)`, unique-descent characterization `Barcode.supIrred_iff_card_desc_eq_one`, the repaired
   join-irreducible count formula for `BL(m)` (`card_supIrred_barcode_add`,
   `card_supIrred_barcode`), the Erratum witness at `m = ![2, 2, 2]`
   (`joinIrred_two_two_two_erratum`), the Figure 2 join-irreducible barcodes `1223113` and
   `1221133`, and the uniform `c^n` specialization table (`joinIrred_table_check`).
2. **Base posets and labeled linear extensions**: `BarcodeBasePoset` (`P(m)`), `NewmanBasePoset`
   (`Q(m)`), `AntichainPoset`, `LabeledLinearExtPoset` (`L(P, ω)`), Jordan–Hölder ground-set
   equivalence, and the three order isomorphisms realizing `BL(m)`, `S_M`, and `L(m)`.
3. **Dual-forest criterion, `inv` vs `maj`, and rank chains**: characterizations of
   `Order.IsDualForestPoset (BarcodeBasePoset m hm)`, `Subsingleton (Barcode m hm)`, and
   `Nontrivial (Barcode m hm)`, the polynomial inequality
   `∑ X ^ s.invCount ≠ ∑ X ^ s.toPerm.majorIndex` whenever `Nontrivial (Barcode m hm)`, and
   saturated `CovBy`-`RelSeries` length equality with `invCount`.

## Main declarations

* `Papers.arxiv_2312_08705.supIrred_barcode_iff_supIrred_toNewmanWord`,
  `Papers.arxiv_2312_08705.Barcode.supIrred_iff_card_desc_eq_one`: transfer and
  unique-descent characterization of join-irreducibles in `BL(m)`.
* `Papers.arxiv_2312_08705.card_supIrred_barcode_add`,
  `Papers.arxiv_2312_08705.card_supIrred_barcode`: Theorem `\label{thm:join_irred}` for
  `BL(m)`.
* `Papers.arxiv_2312_08705.joinIrred_two_two_two_erratum`,
  `Papers.arxiv_2312_08705.exampleJiOne`, `Papers.arxiv_2312_08705.exampleJiTwo`,
  `Papers.arxiv_2312_08705.joinIrred_table_check`: Erratum witness, Figure 2 examples, and
  Table 1 checks.
* `Papers.arxiv_2312_08705.BarcodeBasePoset`,
  `Papers.arxiv_2312_08705.NewmanBasePoset`, `Papers.arxiv_2312_08705.AntichainPoset`,
  `Papers.arxiv_2312_08705.LabeledLinearExtPoset`,
  `Papers.arxiv_2312_08705.barcodeOrderIsoLabeledLinearExt`,
  `Papers.arxiv_2312_08705.antichainLabeledLinearExtOrderIsoRightWeak`,
  `Papers.arxiv_2312_08705.newmanOrderIsoLabeledLinearExt`: base posets and labeled linear
  extension realizations.
* `Papers.arxiv_2312_08705.isDualForestPoset_barcodeBasePoset_iff`,
  `Papers.arxiv_2312_08705.subsingleton_barcode_iff`,
  `Papers.arxiv_2312_08705.nontrivial_barcode_iff`,
  `Papers.arxiv_2312_08705.rank_gen_func_ne_majorIndex_poly`,
  `Papers.arxiv_2312_08705.Barcode.length_eq_invCount_of_head_eq_bot`,
  `Papers.arxiv_2312_08705.Barcode.exists_covBy_relSeries_bot`: dual-forest criterion,
  `inv`-vs-`maj` non-equality, and saturated chain lengths.

## Source correspondence

`main.tex` (Section 3, lines 349–520):

* Theorem `\label{thm:join_irred}` (`lines 351–354, 404–439`): `card_supIrred_barcode_add`,
  `card_supIrred_barcode`.
* Figure 2 `\label{ji example}` (`lines 356–401`): `exampleJiOne`, `exampleJiTwo`,
  `exampleJiOne_supIrred`, `exampleJiTwo_supIrred`.
* Table 1 `\label{JI Table}` (`lines 441–477`): `card_supIrred_barcode_const`,
  `joinIrred_table_check`, `card_supIrred_barcode_two_two`, `card_supIrred_barcode_two_two_two`.
* Base poset Proposition and `L(P, ω)` realizations (`lines 479–505`): `BarcodeBasePoset`,
  `NewmanBasePoset`, `AntichainPoset`, `LabeledLinearExtPoset`,
  `barcodeOrderIsoLabeledLinearExt`, `antichainLabeledLinearExtOrderIsoRightWeak`,
  `newmanOrderIsoLabeledLinearExt`.
* Dual-forest criterion, `inv`-vs-`maj`, and rank chains (`lines 506–519`):
  `isDualForestPoset_barcodeBasePoset_iff`, `subsingleton_barcode_iff`, `nontrivial_barcode_iff`,
  `rank_gen_func_ne_majorIndex_poly`, `Barcode.length_eq_invCount_of_head_eq_bot`,
  `Barcode.exists_covBy_relSeries_bot`.

## Formalization Notes

* `main.tex` (Section 3, Theorem `\label{thm:join_irred}`,
  lines 353 and 434): the excluded sum is printed with `(\prod_{j=i+1}^n m_j + 1) - 1`, omitting
  parentheses around `(m_j + 1)`. Under the literal unparenthesized reading, at `m = (2, 2, 2)`
  the formula evaluates to `12`, whereas `BL(2, 2, 2)` has `8` join-irreducible elements
  (`joinIrred_two_two_two_erratum`). With `(m_j + 1)` parenthesized inside the product, both the
  counting proof and all 30 entries of Table 1 hold (`card_supIrred_barcode`,
  `joinIrred_table_check`).
-/

@[expose] public section

namespace Papers.arxiv_2312_08705

/-! ### Join-irreducible elements in `BL(m)` and Theorem `\label{thm:join_irred}` -/

section JoinIrreducible

open TauCeti.BraidGroup

/-- A barcode `s : Barcode m hm` is sup-irreducible in `BL(m)` iff `Barcode.toNewmanWord s` is
sup-irreducible in `L(m)`. -/
theorem supIrred_barcode_iff_supIrred_toNewmanWord {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (s : Barcode m hm) : SupIrred s ↔ SupIrred (Barcode.toNewmanWord s) := by
  rw [supIrred_iff_existsUnique_covBy, supIrred_iff_existsUnique_covBy]
  have lift : ∀ {u : NewmanWord m}, u ≤ Barcode.toNewmanWord s →
      ∃ u₀ : Barcode m hm, Barcode.toNewmanWord u₀ = u := fun {u} hu ↦ by
    obtain ⟨u₀, hu₀⟩ := (barcodeOrderIsoNewmanIic m hm).surjective
      ⟨u, hu.trans (Barcode.toNewmanWord.monotone le_top)⟩
    exact ⟨u₀, congrArg Subtype.val hu₀⟩
  constructor
  · rintro ⟨r, hrs, huniq⟩
    have hrs' : Barcode.toNewmanWord r ⋖ Barcode.toNewmanWord s := by
      refine ⟨Barcode.toNewmanWord.lt_iff_lt.mpr hrs.lt, fun u hru hus ↦ ?_⟩
      obtain ⟨u₀, rfl⟩ := lift hus.le
      exact hrs.2 (Barcode.toNewmanWord.lt_iff_lt.mp hru) (Barcode.toNewmanWord.lt_iff_lt.mp hus)
    refine ⟨Barcode.toNewmanWord r, hrs', fun r' hr' ↦ ?_⟩
    obtain ⟨r₀, rfl⟩ := lift hr'.lt.le
    congr 1; apply huniq
    exact ⟨Barcode.toNewmanWord.lt_iff_lt.mp hr'.lt, fun u h1 h2 ↦
      hr'.2 (Barcode.toNewmanWord.lt_iff_lt.mpr h1) (Barcode.toNewmanWord.lt_iff_lt.mpr h2)⟩
  · rintro ⟨r', hr', huniq⟩
    obtain ⟨r, rfl⟩ := lift hr'.lt.le
    refine ⟨r, ⟨Barcode.toNewmanWord.lt_iff_lt.mp hr'.lt, fun u h1 h2 ↦
      hr'.2 (Barcode.toNewmanWord.lt_iff_lt.mpr h1) (Barcode.toNewmanWord.lt_iff_lt.mpr h2)⟩,
      fun r₁ hr₁ ↦ ?_⟩
    apply Barcode.toNewmanWord.injective; apply huniq
    refine ⟨Barcode.toNewmanWord.lt_iff_lt.mpr hr₁.lt, fun u h1 h2 ↦ ?_⟩
    obtain ⟨u₀, rfl⟩ := lift h2.le
    exact hr₁.2 (Barcode.toNewmanWord.lt_iff_lt.mp h1) (Barcode.toNewmanWord.lt_iff_lt.mp h2)

/-- A barcode `s : Barcode m hm` is sup-irreducible iff it has exactly one descent. -/
theorem Barcode.supIrred_iff_card_desc_eq_one {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (s : Barcode m hm) :
    SupIrred s ↔ (Finset.univ.filter fun k : Fin ((∑ i, m i) - 1) ↦
      s.word (strandSucc k) < s.word (strand k)).card = 1 :=
  (supIrred_barcode_iff_supIrred_toNewmanWord s).trans
    (Barcode.toNewmanWord s).supIrred_iff_card_desc_eq_one

/-- Decidable `SupIrred` predicate on `Barcode m hm`. -/
instance Barcode.instDecidablePredSupIrred {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    DecidablePred (SupIrred : Barcode m hm → Prop) :=
  fun s ↦ decidable_of_iff _ (s.supIrred_iff_card_desc_eq_one).symm

private lemma joinIrredWord_mem_barcode_iff {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i) :
    (∃ s : Barcode m hm, Barcode.toNewmanWord s = NewmanWord.joinIrredWord m x hx) ↔
      ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → 0 < x i₂ → 0 < x i₁ := by
  constructor
  · rintro ⟨s, hs⟩ i₁ i₂ hi hpos
    rw [← card_filter_blockLabel x i₂] at hpos
    obtain ⟨q₂, hq₂⟩ := Finset.card_pos.mp hpos
    have hq₂' := (Finset.mem_filter.mp hq₂).2
    let p : Fin (∑ r, m r) := ⟨q₂.1, lt_of_lt_of_le q₂.2 (Finset.sum_le_sum fun r _ ↦ hx r)⟩
    have hp_word : s.word p = i₂ := by
      have hw := congrArg (fun u : NewmanWord m ↦ u.word p) hs
      rw [Barcode.toNewmanWord_word, NewmanWord.joinIrredWord_lt m x hx q₂.2] at hw
      exact hw.trans hq₂'
    obtain ⟨q₁, hqp, hqw⟩ := s.exists_lt_of_word_eq hi hp_word
    have hq₁_lt : q₁.1 < ∑ r, x r := lt_trans hqp q₂.2
    have hq₁_word : blockLabel x ⟨q₁.1, hq₁_lt⟩ = i₁ := by
      have hw := congrArg (fun u : NewmanWord m ↦ u.word q₁) hs
      rw [Barcode.toNewmanWord_word, NewmanWord.joinIrredWord_lt m x hx hq₁_lt] at hw
      exact hw.symm.trans hqw
    rw [← card_filter_blockLabel x i₁]
    exact Finset.card_pos.mpr ⟨⟨q₁.1, hq₁_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁_word⟩⟩
  · intro hfo
    let w := (NewmanWord.joinIrredWord m x hx).word
    have hfirst : ∀ i₁ i₂ : Fin n, i₁ < i₂ →
        ∀ p : Fin (∑ r, m r), w p = i₂ → ∃ q < p, w q = i₁ := by
      intro i₁ i₂ hi p hp
      by_cases hpL : p.1 < ∑ r, x r
      · dsimp only [w] at hp
        rw [NewmanWord.joinIrredWord_lt m x hx hpL] at hp
        have hpos2 : 0 < x i₂ := by
          rw [← card_filter_blockLabel x i₂]
          exact Finset.card_pos.mpr ⟨⟨p.1, hpL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
        have hpos1 : 0 < x i₁ := hfo hi hpos2
        let q₀ : Fin (∑ r, x r) := finSigmaFinEquiv ⟨i₁, ⟨0, hpos1⟩⟩
        have hqp : q₀ < ⟨p.1, hpL⟩ := by
          rw [← finSigmaFinEquiv.apply_symm_apply ⟨p.1, hpL⟩]
          rcases hsp : finSigmaFinEquiv.symm ⟨p.1, hpL⟩ with ⟨a, b⟩
          have ha : a = i₂ := by rw [blockLabel_def, hsp] at hp; exact hp
          subst ha; exact finSigmaFinEquiv_mk_lt_mk_of_lt hi ⟨0, hpos1⟩ b
        refine ⟨⟨q₀.1, lt_of_lt_of_le q₀.2 (Finset.sum_le_sum fun r _ ↦ hx r)⟩, hqp, ?_⟩
        dsimp only [w]; rw [NewmanWord.joinIrredWord_lt m x hx q₀.2]
        exact blockLabel_finSigmaFinEquiv x i₁ ⟨0, hpos1⟩
      · dsimp only [w] at hp
        rw [NewmanWord.joinIrredWord_ge m x hx (not_lt.mp hpL)] at hp
        by_cases hpos1 : 0 < x i₁
        · let q₀ : Fin (∑ r, x r) := finSigmaFinEquiv ⟨i₁, ⟨0, hpos1⟩⟩
          refine ⟨⟨q₀.1, lt_of_lt_of_le q₀.2 (Finset.sum_le_sum fun r _ ↦ hx r)⟩,
            Fin.lt_def.mpr (lt_of_lt_of_le q₀.2 (not_lt.mp hpL)), ?_⟩
          dsimp only [w]; rw [NewmanWord.joinIrredWord_lt m x hx q₀.2]
          exact blockLabel_finSigmaFinEquiv x i₁ ⟨0, hpos1⟩
        · have hx1 : x i₁ = 0 := Nat.eq_zero_of_not_pos hpos1
          have hpos1' : 0 < m i₁ - x i₁ := by have := hm i₁; omega
          let L := ∑ r, x r
          have hsum : L + ∑ r, (m r - x r) = ∑ r, m r := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ Nat.add_sub_of_le (hx r)
          let q₀ : Fin (∑ r, (m r - x r)) := finSigmaFinEquiv ⟨i₁, ⟨0, hpos1'⟩⟩
          have hp_lt : p.1 - L < ∑ r, (m r - x r) := by have := p.2; omega
          have hqp : q₀ < ⟨p.1 - L, hp_lt⟩ := by
            rw [← finSigmaFinEquiv.apply_symm_apply ⟨p.1 - L, hp_lt⟩]
            rcases hsp : finSigmaFinEquiv.symm ⟨p.1 - L, hp_lt⟩ with ⟨a, b⟩
            have ha : a = i₂ := by rw [blockLabel_def, hsp] at hp; exact hp
            subst ha
            exact finSigmaFinEquiv_mk_lt_mk_of_lt (m := fun r ↦ m r - x r) hi ⟨0, hpos1'⟩ b
          refine ⟨⟨L + q₀.1, by have := q₀.2; omega⟩, Fin.lt_def.mpr (by
            have := not_lt.mp hpL; have := Fin.lt_def.mp hqp; dsimp at this ⊢; omega), ?_⟩
          dsimp only [w]
          rw [NewmanWord.joinIrredWord_ge m x hx (by dsimp only; exact Nat.le_add_right L q₀.1)]
          have hcast : (⟨L + q₀.1 - L, by have := q₀.2; omega⟩ : Fin (∑ r, (m r - x r))) = q₀ :=
            Fin.ext (by simp)
          rw [hcast]; exact blockLabel_finSigmaFinEquiv (fun r ↦ m r - x r) i₁ ⟨0, hpos1'⟩
    refine ⟨{
      word := w
      count_eq' := (NewmanWord.joinIrredWord m x hx).count_eq'
      firstOcc_strictMono' := fun i₁ i₂ hi ↦
        (wordFirstOcc_lt_iff w _ i₁ i₂).mpr (hfirst i₁ i₂ hi) }, rfl⟩

private def boxFinset {n : ℕ} (m : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (m i + 1)

private lemma mem_boxFinset_iff {n : ℕ} {m x : Fin n → ℕ} :
    x ∈ boxFinset m ↔ ∀ i, x i ≤ m i := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_range]

private def excludedVecs {n : ℕ} (m : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (boxFinset m).filter fun x ↦ ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ x i₁ = 0 ∧ 0 < x i₂

private lemma card_excludedVecs {n : ℕ} (m : Fin n → ℕ) :
    (excludedVecs m).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
        (∏ j ∈ Finset.Iio i, m j) * ((∏ j ∈ Finset.Ioi i, (m j + 1)) - 1) := by
  rcases n with _ | n
  · simp [excludedVecs]
  · let firstZero : (Fin (n + 1) → ℕ) → Fin (n + 1) := fun x ↦
      if h : ∃ i, x i = 0 then (Finset.univ.filter fun i ↦ x i = 0).min'
        (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) else 0
    have hfirst : ∀ x, (∃ i, x i = 0) → x (firstZero x) = 0 ∧ ∀ j < firstZero x, 0 < x j := by
      intro x hx
      have hm : firstZero x ∈ Finset.univ.filter fun i ↦ x i = 0 := by
        simp only [firstZero, hx, ↓reduceDIte]; exact Finset.min'_mem _ _
      refine ⟨(Finset.mem_filter.mp hm).2, fun j hj ↦ ?_⟩
      by_contra hnot; exact hj.not_ge (by
        simp only [firstZero, hx, ↓reduceDIte]
        exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          Nat.eq_zero_of_not_pos hnot⟩))
    let t := Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) + 1 < n + 1
    rw [Finset.card_eq_sum_card_fiberwise (f := firstZero) (t := t) fun x hx ↦ by
      obtain ⟨i₁, i₂, hi, h1, _⟩ := (Finset.mem_filter.mp hx).2
      have hle : firstZero x ≤ i₁ := by
        simp only [firstZero, show ∃ i, x i = 0 from ⟨i₁, h1⟩, ↓reduceDIte]
        exact Finset.min'_le _ i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, h1⟩)
      have hlt := lt_of_le_of_lt hle hi; have := i₂.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    let A := ∀ j : Finset.Iio i, Fin (m j.1)
    let B := {f : ∀ j : Finset.Ioi i, Fin (m j.1 + 1) // ∃ k, 0 < (f k).1}
    have hcard_AB : (Finset.univ : Finset (A × B)).card =
        (∏ j ∈ Finset.Iio i, m j) * ((∏ j ∈ Finset.Ioi i, (m j + 1)) - 1) := by
      rw [Finset.card_univ, Fintype.card_prod]; congr 1
      · rw [Fintype.card_pi]; simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort (Finset.Iio i) m]
      · have hpart : (Finset.univ : Finset (∀ j : Finset.Ioi i, Fin (m j.1 + 1))) =
            (Finset.univ.filter fun f ↦ ∃ k, 0 < (f k).1) ∪ {0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          by_cases h : ∃ k, 0 < (f k).1
          · exact Or.inl h
          · right; ext k; push Not at h; exact Nat.eq_zero_of_le_zero (h k)
        have hdisj : Disjoint (Finset.univ.filter fun f : ∀ j : Finset.Ioi i, Fin (m j.1 + 1) ↦
            ∃ k, 0 < (f k).1) {0} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; rintro ⟨_, k, hk⟩; simp at hk
        have hc' := congrArg Finset.card hpart
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_univ,
          Fintype.card_pi] at hc'
        simp only [Fintype.card_fin] at hc'
        rw [Finset.prod_coe_sort (Finset.Ioi i) (fun j ↦ m j + 1)] at hc'
        have hcard_B : Fintype.card B =
            (Finset.univ.filter fun f : ∀ j : Finset.Ioi i, Fin (m j.1 + 1) ↦
              ∃ k, 0 < (f k).1).card := by
          dsimp only [B]; rw [Fintype.card_subtype]
        omega
    rw [← hcard_AB]
    refine Finset.card_bij (fun x hx ↦
        have hx' := Finset.mem_filter.mp hx
        have hbox := mem_boxFinset_iff.mp (Finset.mem_filter.mp hx'.1).1
        have hex := (Finset.mem_filter.mp hx'.1).2
        have hz : ∃ r, x r = 0 := let ⟨i₁, _, _, h1, _⟩ := hex; ⟨i₁, h1⟩
        have hf := hx'.2 ▸ hfirst x hz
        have hk : ∃ k : Finset.Ioi i, 0 < x k.1 := by
          obtain ⟨i₁, i₂, hi', h1, h2⟩ := hex
          have hle : i ≤ i₁ := by
            rw [← hx'.2]; simp only [firstZero, hz, ↓reduceDIte]
            exact Finset.min'_le _ i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, h1⟩)
          exact ⟨⟨i₂, Finset.mem_Ioi.mpr (lt_of_le_of_lt hle hi')⟩, h2⟩
        ((fun j ↦ ⟨x j.1 - 1, by
            have := hf.2 j.1 (Finset.mem_Iio.mp j.2); have := hbox j.1; omega⟩),
          ⟨fun j ↦ ⟨x j.1, Nat.lt_succ_of_le (hbox j.1)⟩, let ⟨k, hk'⟩ := hk; ⟨k, hk'⟩⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have hx₁' := Finset.mem_filter.mp hx₁; have hx₂' := Finset.mem_filter.mp hx₂
        have hz₁ : ∃ r, x₁ r = 0 :=
          let ⟨i₁, _, _, h1, _⟩ := (Finset.mem_filter.mp hx₁'.1).2; ⟨i₁, h1⟩
        have hz₂ : ∃ r, x₂ r = 0 :=
          let ⟨i₁, _, _, h1, _⟩ := (Finset.mem_filter.mp hx₂'.1).2; ⟨i₁, h1⟩
        have hf₁ := hx₁'.2 ▸ hfirst x₁ hz₁; have hf₂ := hx₂'.2 ▸ hfirst x₂ hz₂
        ext r; rcases lt_trichotomy r i with hlt | rfl | hgt
        · have ha := congrArg (fun p : A × B ↦ (p.1 ⟨r, Finset.mem_Iio.mpr hlt⟩).1) heq
          have hp1 := hf₁.2 r hlt; have hp2 := hf₂.2 r hlt; dsimp only at ha; omega
        · exact hf₁.1.trans hf₂.1.symm
        · have hb := congrArg (fun p : A × B ↦ (p.2.1 ⟨r, Finset.mem_Ioi.mpr hgt⟩).1) heq
          exact hb)
      (fun ⟨a, b, hb⟩ _ ↦ by
        let x : Fin (n + 1) → ℕ := fun r ↦
          if hr₁ : r < i then (a ⟨r, Finset.mem_Iio.mpr hr₁⟩).1 + 1
          else if hr₂ : i < r then (b ⟨r, Finset.mem_Ioi.mpr hr₂⟩).1
          else 0
        have hbox : ∀ r, x r ≤ m r := fun r ↦ by
          dsimp [x]; split_ifs with h1 h2
          · exact (a ⟨r, Finset.mem_Iio.mpr h1⟩).2
          · exact Nat.le_of_lt_succ (b ⟨r, Finset.mem_Ioi.mpr h2⟩).2
          · exact Nat.zero_le _
        have hex : ∃ i₁ i₂ : Fin (n + 1), i₁ < i₂ ∧ x i₁ = 0 ∧ 0 < x i₂ := by
          obtain ⟨k, hk⟩ := hb; have hlt := Finset.mem_Ioi.mp k.2
          refine ⟨i, k.1, hlt, by simp [x], by
            simp only [x, lt_asymm hlt, ↓reduceDIte, hlt]; exact hk⟩
        have hz : ∃ r, x r = 0 := ⟨i, by simp [x]⟩
        have hfz : firstZero x = i := by
          apply le_antisymm
          · simp only [firstZero, hz, ↓reduceDIte]
            exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [x]⟩)
          · by_contra hnot
            have h0 := (hfirst x hz).1
            simp only [x, not_le.mp hnot, ↓reduceDIte] at h0; omega
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_boxFinset_iff.mpr hbox, hex⟩, hfz⟩, ?_⟩
        ext j
        · have hj := Finset.mem_Iio.mp j.2; dsimp [x]; simp [hj]
        · have hj := Finset.mem_Ioi.mp j.2; dsimp [x]; simp [lt_asymm hj, hj])

private noncomputable def barcodeOfFilteredVec {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (x : Fin n → ℕ)
    (hx : x ∈ ((boxFinset m).filter fun y ↦ ¬ NewmanWord.IsPrefixVec m y) \ excludedVecs m) :
    Barcode m hm :=
  have hx' := Finset.mem_sdiff.mp hx
  have hbox := mem_boxFinset_iff.mp (Finset.mem_filter.mp hx'.1).1
  have hfo : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → 0 < x i₂ → 0 < x i₁ := fun i₁ i₂ hi hpos ↦ by
    by_contra h0
    exact hx'.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx'.1).1,
      i₁, i₂, hi, Nat.eq_zero_of_not_pos h0, hpos⟩)
  ((joinIrredWord_mem_barcode_iff hm x hbox).mpr hfo).choose

private lemma toNewmanWord_barcodeOfFilteredVec {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (x : Fin n → ℕ)
    (hx : x ∈ ((boxFinset m).filter fun y ↦ ¬ NewmanWord.IsPrefixVec m y) \ excludedVecs m) :
    Barcode.toNewmanWord (barcodeOfFilteredVec hm x hx) = NewmanWord.joinIrredWord m x
      (mem_boxFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1) := by
  have hx' := Finset.mem_sdiff.mp hx
  have hbox := mem_boxFinset_iff.mp (Finset.mem_filter.mp hx'.1).1
  have hfo : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → 0 < x i₂ → 0 < x i₁ := fun i₁ i₂ hi hpos ↦ by
    by_contra h0
    exact hx'.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx'.1).1,
      i₁, i₂, hi, Nat.eq_zero_of_not_pos h0, hpos⟩)
  exact ((joinIrredWord_mem_barcode_iff hm x hbox).mpr hfo).choose_spec

/-- Repaired `ℕ`-addition identity for join-irreducibles in `BL(m)`: for `hm : ∀ i, 0 < m i`,
adding the prefix-sorted counts and the non-first-occurrence-monotone excluded counts to the
join-irreducible count of `BL(m)` recovers `∏ i, (m i + 1)`. -/
theorem card_supIrred_barcode_add {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (Finset.univ.filter fun s : Barcode m hm ↦ SupIrred s).card + (∑ i : Fin n, m i + 1) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
        (∏ j ∈ Finset.Iio i, m j) * ((∏ j ∈ Finset.Ioi i, (m j + 1)) - 1) =
      ∏ i : Fin n, (m i + 1) := by
  have hnewman := card_supIrred_newmanWord_add m
  have hexcl := card_excludedVecs m
  suffices hsplit : (Finset.univ.filter fun s : Barcode m hm ↦ SupIrred s).card +
      (excludedVecs m).card = (Finset.univ.filter fun s : NewmanWord m ↦ SupIrred s).card by
    omega
  have hsub_excl : excludedVecs m ⊆ (boxFinset m).filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x := by
    intro x hx; obtain ⟨i₁, i₂, hi, h1, h2⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, fun hpref ↦ ?_⟩
    have hm1 := hpref.2 hi h2; have hpos := hm i₁; omega
  have hcard_split :
      (((boxFinset m).filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x) \ excludedVecs m).card +
        (excludedVecs m).card =
      ((boxFinset m).filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x).card :=
    Finset.card_sdiff_add_card_eq_card hsub_excl
  have hcard_newman : ((boxFinset m).filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x).card =
      (Finset.univ.filter fun s : NewmanWord m ↦ SupIrred s).card :=
    Finset.card_bij
      (fun x hx ↦ NewmanWord.joinIrredWord m x (mem_boxFinset_iff.mp (Finset.mem_filter.mp hx).1))
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        NewmanWord.supIrred_joinIrredWord m x (mem_boxFinset_iff.mp (Finset.mem_filter.mp hx).1)
          (Finset.mem_filter.mp hx).2⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ NewmanWord.joinIrredWord_injOn m
        (mem_boxFinset_iff.mp (Finset.mem_filter.mp hx₁).1)
        (mem_boxFinset_iff.mp (Finset.mem_filter.mp hx₂).1)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 heq)
      (fun s hs ↦ by
        obtain ⟨x, hx, hnp, rfl⟩ :=
          NewmanWord.exists_joinIrredWord_eq_of_supIrred (Finset.mem_filter.mp hs).2
        exact ⟨x, Finset.mem_filter.mpr ⟨mem_boxFinset_iff.mpr hx, hnp⟩, rfl⟩)
  have hcard_bar : (Finset.univ.filter fun s : Barcode m hm ↦ SupIrred s).card =
      (((boxFinset m).filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x) \ excludedVecs m).card := by
    symm
    refine Finset.card_bij (fun x hx ↦ barcodeOfFilteredVec hm x hx)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [supIrred_barcode_iff_supIrred_toNewmanWord, toNewmanWord_barcodeOfFilteredVec]
        exact NewmanWord.supIrred_joinIrredWord m x _
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have hbox₁ := mem_boxFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁).1).1
        have hbox₂ := mem_boxFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂).1).1
        have h1 := toNewmanWord_barcodeOfFilteredVec hm x₁ hx₁
        have h2 := toNewmanWord_barcodeOfFilteredVec hm x₂ hx₂
        have heq' : NewmanWord.joinIrredWord m x₁ hbox₁ = NewmanWord.joinIrredWord m x₂ hbox₂ := by
          rw [← h1, ← h2, heq]
        exact NewmanWord.joinIrredWord_injOn m hbox₁ hbox₂
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁).1).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂).1).2 heq')
      (fun s hs ↦ by
        have hsup := (supIrred_barcode_iff_supIrred_toNewmanWord s).mp (Finset.mem_filter.mp hs).2
        obtain ⟨x, hbox, hnp, heq⟩ := NewmanWord.exists_joinIrredWord_eq_of_supIrred hsup
        have hfo := (joinIrredWord_mem_barcode_iff hm x hbox).mp ⟨s, heq.symm⟩
        have hnot_excl : x ∉ excludedVecs m := fun hex ↦ by
          obtain ⟨i₁, i₂, hi, h1, h2⟩ := (Finset.mem_filter.mp hex).2
          exact (hfo hi h2).ne' h1
        have hxmem : x ∈ ((boxFinset m).filter fun y ↦ ¬ NewmanWord.IsPrefixVec m y) \
            excludedVecs m :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_boxFinset_iff.mpr hbox, hnp⟩, hnot_excl⟩
        refine ⟨x, hxmem, Barcode.toNewmanWord.injective ?_⟩
        rw [toNewmanWord_barcodeOfFilteredVec, heq])
  rw [hcard_bar, hcard_split, hcard_newman]

/-- Repaired subtraction formula for join-irreducibles in `BL(m)`: for `hm : ∀ i, 0 < m i`,
the number of join-irreducible elements in `BL(m)` is `∏ i, (m i + 1) - (∑ i, m i + 1)` minus
`∑_{i : i + 1 < n} (∏_{j < i} m j) * ((∏_{j > i} (m j + 1)) - 1)`. -/
theorem card_supIrred_barcode {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (Finset.univ.filter fun s : Barcode m hm ↦ SupIrred s).card =
      ∏ i : Fin n, (m i + 1) - (∑ i : Fin n, m i + 1) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
          (∏ j ∈ Finset.Iio i, m j) * ((∏ j ∈ Finset.Ioi i, (m j + 1)) - 1) := by
  have h := card_supIrred_barcode_add m hm; omega

/-! ### Discrepancy witness, concrete join-irreducibles, and uniform power evaluations -/

section JoinIrredWitnesses

/-- For `m = ![2, 2, 2]`, `BL(m)` has `8` join-irreducible elements, whereas the unparenthesized
expression with `((∏_{j > i} m j) + 1) - 1` evaluates to `12 ≠ 8`. -/
theorem joinIrred_two_two_two_erratum :
    (Finset.univ.filter fun s : Barcode ![2, 2, 2] (by decide) ↦ SupIrred s).card = 8 ∧
    ∏ i : Fin 3, (![2, 2, 2] i + 1) - (∑ i : Fin 3, ![2, 2, 2] i + 1) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) + 1 < 3),
        (∏ j ∈ Finset.Iio i, ![2, 2, 2] j) * (((∏ j ∈ Finset.Ioi i, ![2, 2, 2] j) + 1) - 1) =
      12 ∧
    (8 : ℕ) ≠ 12 := by
  have hcard :
      (Finset.univ.filter fun s : Barcode ![2, 2, 2] (by decide) ↦ SupIrred s).card = 8 := by
    rw [card_supIrred_barcode]; decide
  have hwrong : ∏ i : Fin 3, (![2, 2, 2] i + 1) - (∑ i : Fin 3, ![2, 2, 2] i + 1) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) + 1 < 3),
        (∏ j ∈ Finset.Iio i, ![2, 2, 2] j) * (((∏ j ∈ Finset.Ioi i, ![2, 2, 2] j) + 1) - 1) =
      12 := by decide
  exact ⟨hcard, hwrong, by decide⟩

private lemma count_eq_comp_finCongr7 {n : ℕ} {m : Fin n → ℕ} (hsum : ∑ i, m i = 7)
    (w : Fin 7 → Fin n) (hc : ∀ i : Fin n, (Finset.univ.filter fun p : Fin 7 ↦ w p = i).card = m i)
    (i : Fin n) :
    (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ (w ∘ finCongr hsum) p = i).card = m i := by
  rw [← hc i]; exact Finset.card_equiv (finCongr hsum) fun p ↦ by simp

private lemma firstOcc_comp_finCongr7 {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {hsum : ∑ i, m i = 7} {w : Fin 7 → Fin n}
    {hc : ∀ i : Fin n,
      (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ (w ∘ finCongr hsum) p = i).card = m i}
    (hf : ∀ i₁ i₂ : Fin n, i₁ < i₂ → ∀ q : Fin 7, w q = i₂ → ∃ r < q, w r = i₁)
    ⦃i₁ i₂ : Fin n⦄ (hi : i₁ < i₂) :
    wordFirstOcc (w ∘ finCongr hsum) (exists_mem_of_card_eq hm hc) i₁ <
      wordFirstOcc (w ∘ finCongr hsum) (exists_mem_of_card_eq hm hc) i₂ := by
  rw [wordFirstOcc_lt_iff]; intro p hp
  obtain ⟨r, hr, hrw⟩ := hf i₁ i₂ hi (finCongr hsum p) hp
  exact ⟨(finCongr hsum).symm r, by
    simpa [Fin.lt_def, finCongr_symm, finCongr_apply, Fin.val_cast] using hr,
    by simpa using hrw⟩

private lemma card_desc_comp_finCongr7 {m : Fin 3 → ℕ} (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = 7) (w : Fin 7 → Fin 3) (s : Barcode m hm)
    (hs : s.word = w ∘ finCongr hsum)
    (hd : (Finset.univ.filter fun k : Fin 6 ↦
      w ⟨k.1 + 1, by omega⟩ < w ⟨k.1, by omega⟩).card = 1) : SupIrred s := by
  rw [Barcode.supIrred_iff_card_desc_eq_one]
  refine Eq.trans ?_ hd
  refine Finset.card_bij (fun k _ ↦ ⟨k.1, by have := k.2; omega⟩) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun q hq ↦ ?_)
  · have hk' := (Finset.mem_filter.mp hk).2
    rw [hs, Function.comp_apply, Function.comp_apply] at hk'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    convert hk' using 2 <;> apply Fin.ext <;> simp [finCongr_apply]
  · refine ⟨⟨q.1, by have := q.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hq' := (Finset.mem_filter.mp hq).2
    rw [hs, Function.comp_apply, Function.comp_apply]
    convert hq' using 2 <;> apply Fin.ext <;> simp [finCongr_apply]

/-- Concrete join-irreducible barcode `1223113 ∈ BL(3, 2, 2)` (`![0, 1, 1, 2, 0, 0, 2]`). -/
def exampleJiOne : Barcode ![3, 2, 2] (by decide) where
  word := ![0, 1, 1, 2, 0, 0, 2] ∘ finCongr (by decide : ∑ i : Fin 3, ![3, 2, 2] i = 7)
  count_eq' := by
    exact count_eq_comp_finCongr7 (m := ![3, 2, 2]) (by decide) ![0, 1, 1, 2, 0, 0, 2] (by decide)
  firstOcc_strictMono' := by
    apply firstOcc_comp_finCongr7 (hm := by decide)
    · decide
    · exact count_eq_comp_finCongr7 (m := ![3, 2, 2]) (by decide) ![0, 1, 1, 2, 0, 0, 2] (by decide)

/-- Concrete join-irreducible barcode `1221133 ∈ BL(3, 2, 2)` (`![0, 1, 1, 0, 0, 2, 2]`). -/
def exampleJiTwo : Barcode ![3, 2, 2] (by decide) where
  word := ![0, 1, 1, 0, 0, 2, 2] ∘ finCongr (by decide : ∑ i : Fin 3, ![3, 2, 2] i = 7)
  count_eq' := by
    exact count_eq_comp_finCongr7 (m := ![3, 2, 2]) (by decide) ![0, 1, 1, 0, 0, 2, 2] (by decide)
  firstOcc_strictMono' := by
    apply firstOcc_comp_finCongr7 (hm := by decide)
    · decide
    · exact count_eq_comp_finCongr7 (m := ![3, 2, 2]) (by decide) ![0, 1, 1, 0, 0, 2, 2] (by decide)

/-- `exampleJiOne` (`1223113`) is sup-irreducible in `BL(3, 2, 2)`. -/
theorem exampleJiOne_supIrred : SupIrred exampleJiOne :=
  card_desc_comp_finCongr7 (by decide) (by decide) ![0, 1, 1, 2, 0, 0, 2] exampleJiOne rfl
    (by decide)

/-- `exampleJiTwo` (`1221133`) is sup-irreducible in `BL(3, 2, 2)`. -/
theorem exampleJiTwo_supIrred : SupIrred exampleJiTwo :=
  card_desc_comp_finCongr7 (by decide) (by decide) ![0, 1, 1, 0, 0, 2, 2] exampleJiTwo rfl
    (by decide)

/-- Closed-form specialization of `card_supIrred_barcode` for uniform multiplicities `c^n`. -/
theorem card_supIrred_barcode_const (n c : ℕ) (hc : 0 < c) :
    (Finset.univ.filter fun s : Barcode (fun _ : Fin n ↦ c) (fun _ ↦ hc) ↦ SupIrred s).card =
      (c + 1) ^ n - (n * c + 1) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n),
          c ^ i.1 * ((c + 1) ^ (n - 1 - i.1) - 1) := by
  rw [card_supIrred_barcode]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
    Fin.card_Iio, Fin.card_Ioi]

/-- Evaluation of the number of join-irreducibles in `BL(2, 2)` (`= 2`). -/
theorem card_supIrred_barcode_two_two :
    (Finset.univ.filter fun s : Barcode ![2, 2] (by decide) ↦ SupIrred s).card = 2 := by
  rw [card_supIrred_barcode]; decide

/-- Evaluation of the number of join-irreducibles in `BL(2, 2, 2)` (`= 8`). -/
theorem card_supIrred_barcode_two_two_two :
    (Finset.univ.filter fun s : Barcode ![2, 2, 2] (by decide) ↦ SupIrred s).card = 8 :=
  joinIrred_two_two_two_erratum.1

/-- Evaluation of join-irreducible counts in `BL(c^n)` for `c ∈ {2, 3, 5, 9, 17, 33}` and
`n ∈ {2, 3, 4, 5, 6}`. -/
theorem joinIrred_table_check :
    let J (n c : ℕ) (hc : 0 < c) : ℕ :=
      (Finset.univ.filter fun s : Barcode (fun _ : Fin n ↦ c) (fun _ ↦ hc) ↦ SupIrred s).card
    (J 2 2 (by decide) = 2 ∧ J 3 2 (by decide) = 8 ∧ J 4 2 (by decide) = 22 ∧
      J 5 2 (by decide) = 52 ∧ J 6 2 (by decide) = 114) ∧
    (J 2 3 (by decide) = 6 ∧ J 3 3 (by decide) = 30 ∧ J 4 3 (by decide) = 108 ∧
      J 5 3 (by decide) = 348 ∧ J 6 3 (by decide) = 1074) ∧
    (J 2 5 (by decide) = 20 ∧ J 3 5 (by decide) = 140 ∧ J 4 5 (by decide) = 760 ∧
      J 5 5 (by decide) = 3880 ∧ J 6 5 (by decide) = 19500) ∧
    (J 2 9 (by decide) = 72 ∧ J 3 9 (by decide) = 792 ∧ J 4 9 (by decide) = 7344 ∧
      J 5 9 (by decide) = 66384 ∧ J 6 9 (by decide) = 597816) ∧
    (J 2 17 (by decide) = 272 ∧ J 3 17 (by decide) = 5168 ∧ J 4 17 (by decide) = 88672 ∧
      J 5 17 (by decide) = 1508512 ∧ J 6 17 (by decide) = 25646064) ∧
    (J 2 33 (by decide) = 1056 ∧ J 3 33 (by decide) = 36960 ∧ J 4 33 (by decide) = 1222848 ∧
      J 5 33 (by decide) = 40358208 ∧ J 6 33 (by decide) = 1331826144) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    dsimp only
    rw [card_supIrred_barcode_const]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, add_zero]
    norm_num

end JoinIrredWitnesses

end JoinIrreducible

/-! ### Base posets `P(m)`, `Q(m)`, `A`, labeled linear extensions, `inv` vs `maj` -/

section BasePosetsAndLinearExt

/-- Base poset `P(m)` underlying `BL(m)`: chains `Fin (m i)` whose minimal elements `0` form the
chain `Fin n`, with order `x ≤ y ↔ (x.1 ≤ y.1 ∧ x.2 = 0) ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)`. -/
@[ext]
structure BarcodeBasePoset {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) where
  /-- Underlying tagged chain element `⟨i, j⟩` with `i : Fin n` and `j : Fin (m i)`. -/
  val : Σ i : Fin n, Fin (m i)

namespace BarcodeBasePoset

variable {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}

/-- Decidable equality on `BarcodeBasePoset m hm`. -/
instance instDecidableEq : DecidableEq (BarcodeBasePoset m hm) := fun x y ↦
  decidable_of_iff (x.val = y.val) BarcodeBasePoset.ext_iff.symm

/-- Fintype instance on `BarcodeBasePoset m hm`. -/
instance instFintype : Fintype (BarcodeBasePoset m hm) :=
  Fintype.ofEquiv (Σ i : Fin n, Fin (m i))
    { toFun := mk, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Partial order instance on `BarcodeBasePoset m hm`. -/
instance instPartialOrder : PartialOrder (BarcodeBasePoset m hm) where
  le x y := (x.val.1 ≤ y.val.1 ∧ x.val.2.1 = 0) ∨ (x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := by
    rcases hxy with ⟨hxy1, hx0⟩ | ⟨hxy1, hxy2⟩ <;> rcases hyz with ⟨hyz1, hy0⟩ | ⟨hyz1, hyz2⟩
    · exact Or.inl ⟨hxy1.trans hyz1, hx0⟩
    · exact Or.inl ⟨hxy1.trans hyz1.le, hx0⟩
    · exact Or.inl ⟨hxy1.le.trans hyz1, by omega⟩
    · exact Or.inr ⟨hxy1.trans hyz1, hxy2.trans hyz2⟩
  le_antisymm x y hxy hyx := by
    have h1 : x.val.1 = y.val.1 := by
      rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hyx with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        first | exact le_antisymm h1 h2 | exact h1 | exact h2.symm
    have h2 : x.val.2.1 = y.val.2.1 := by
      rcases hxy with ⟨_, hx0⟩ | ⟨_, hxy2⟩ <;> rcases hyx with ⟨_, hy0⟩ | ⟨_, hyx2⟩ <;> omega
    exact BarcodeBasePoset.ext (Sigma.ext h1 ((Fin.heq_ext_iff (congrArg m h1)).mpr h2))

/-- Explicit characterization of `x ≤ y` in `BarcodeBasePoset m hm`. -/
@[simp, grind =] theorem le_iff {x y : BarcodeBasePoset m hm} :
    x ≤ y ↔ (x.val.1 ≤ y.val.1 ∧ x.val.2.1 = 0) ∨ (x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1) :=
  Iff.rfl

/-- Decidable `≤` relation on `BarcodeBasePoset m hm`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : BarcodeBasePoset m hm → BarcodeBasePoset m hm → Prop) :=
  fun x y ↦ decidable_of_iff
    ((x.val.1 ≤ y.val.1 ∧ x.val.2.1 = 0) ∨ (x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1))
    le_iff.symm

/-- Order embedding of the spine chain `Fin n` into `BarcodeBasePoset m hm` via `i ↦ ⟨i, 0⟩`. -/
def spineEmb (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) : Fin n ↪o BarcodeBasePoset m hm where
  toFun i := ⟨⟨i, ⟨0, hm i⟩⟩⟩
  inj' _ _ h := congrArg (fun x ↦ x.val.1) h
  map_rel_iff' := @fun i₁ i₂ ↦ by
    change (⟨⟨i₁, ⟨0, hm i₁⟩⟩⟩ : BarcodeBasePoset m hm) ≤ ⟨⟨i₂, ⟨0, hm i₂⟩⟩⟩ ↔ i₁ ≤ i₂
    rw [BarcodeBasePoset.le_iff]
    exact ⟨fun h ↦ h.elim And.left fun ⟨heq, _⟩ ↦ heq.le, fun h ↦ Or.inl ⟨h, rfl⟩⟩

/-- Order embedding of the `i`-th vertical chain `Fin (m i)` into `BarcodeBasePoset m hm`. -/
def chainEmb (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (i : Fin n) :
    Fin (m i) ↪o BarcodeBasePoset m hm where
  toFun j := ⟨⟨i, j⟩⟩
  inj' _ _ h := Fin.ext (congrArg (fun x ↦ x.val.2.1) h)
  map_rel_iff' := @fun j₁ j₂ ↦ by
    change (⟨⟨i, j₁⟩⟩ : BarcodeBasePoset m hm) ≤ ⟨⟨i, j₂⟩⟩ ↔ j₁ ≤ j₂
    rw [BarcodeBasePoset.le_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hj0⟩ ↦ Fin.le_def.mpr (by rw [hj0]; exact Nat.zero_le _))
      (fun ⟨_, hj⟩ ↦ Fin.le_def.mpr hj), fun h ↦ Or.inr ⟨rfl, Fin.le_def.mp h⟩⟩

/-- The minimum element of chain `i` is identified with `i` on the spine chain `Fin n`. -/
theorem spineEmb_eq_chainEmb_zero (i : Fin n) :
    spineEmb m hm i = chainEmb m hm i ⟨0, hm i⟩ := rfl

/-- Decomposition of `x ≤ y` in `BarcodeBasePoset m hm` into the chain and spine orderings. -/
theorem le_iff_chain_or_spine {x y : BarcodeBasePoset m hm} :
    x ≤ y ↔ (x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1) ∨
      (x = spineEmb m hm x.val.1 ∧ spineEmb m hm x.val.1 ≤ spineEmb m hm y.val.1 ∧
        spineEmb m hm y.val.1 ≤ y) := by
  constructor
  · intro h; rcases h with ⟨h1, h0⟩ | ⟨h1, h2⟩
    · right; refine ⟨BarcodeBasePoset.ext (Sigma.ext rfl
        ((Fin.heq_ext_iff rfl).mpr h0)),
        (spineEmb m hm).monotone h1, Or.inl ⟨le_rfl, rfl⟩⟩
    · exact Or.inl ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨hx, hsp, hsy⟩)
    · exact Or.inr ⟨h1, h2⟩
    · rw [hx]; exact hsp.trans hsy

end BarcodeBasePoset

/-- Base poset `Q(m)` underlying `L(m)`: disjoint union of chains `Fin (m i)`. -/
@[ext]
structure NewmanBasePoset {n : ℕ} (m : Fin n → ℕ) where
  /-- Underlying tagged chain element `⟨i, j⟩` with `i : Fin n` and `j : Fin (m i)`. -/
  val : Σ i : Fin n, Fin (m i)

namespace NewmanBasePoset

variable {n : ℕ} {m : Fin n → ℕ}

/-- Decidable equality on `NewmanBasePoset m`. -/
instance instDecidableEq : DecidableEq (NewmanBasePoset m) := fun x y ↦
  decidable_of_iff (x.val = y.val) NewmanBasePoset.ext_iff.symm

/-- Fintype instance on `NewmanBasePoset m`. -/
instance instFintype : Fintype (NewmanBasePoset m) :=
  Fintype.ofEquiv (Σ i : Fin n, Fin (m i))
    { toFun := mk, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Partial order instance on `NewmanBasePoset m`. -/
instance instPartialOrder : PartialOrder (NewmanBasePoset m) where
  le x y := x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := NewmanBasePoset.ext
    (Sigma.ext h1.1 ((Fin.heq_ext_iff (congrArg m h1.1)).mpr (le_antisymm h1.2 h2.2)))

/-- Explicit characterization of `x ≤ y` in `NewmanBasePoset m`. -/
@[simp, grind =] theorem le_iff {x y : NewmanBasePoset m} :
    x ≤ y ↔ x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1 := Iff.rfl

/-- Decidable `≤` relation on `NewmanBasePoset m`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : NewmanBasePoset m → NewmanBasePoset m → Prop) :=
  fun x y ↦ decidable_of_iff (x.val.1 = y.val.1 ∧ x.val.2.1 ≤ y.val.2.1) le_iff.symm

/-- Order isomorphism identifying `NewmanBasePoset m` with `Σ i : Fin n, Fin (m i)`. -/
def orderIsoSigma (m : Fin n → ℕ) : NewmanBasePoset m ≃o Σ i : Fin n, Fin (m i) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := @fun ⟨⟨i₁, j₁⟩⟩ ⟨⟨i₂, j₂⟩⟩ ↦ by
    change (⟨i₁, j₁⟩ : Σ i, Fin (m i)) ≤ ⟨i₂, j₂⟩ ↔ i₁ = i₂ ∧ j₁.1 ≤ j₂.1
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · cases h; exact ⟨rfl, Fin.le_def.mp ‹_›⟩
    · subst h1; exact Sigma.mk_le_mk_iff.mpr (Fin.le_def.mpr h2)

end NewmanBasePoset

/-- Discrete antichain poset on a type `α` (`x ≤ y ↔ x = y`). -/
@[ext]
structure AntichainPoset (α : Type*) where
  /-- Underlying element of `α`. -/
  val : α

namespace AntichainPoset

/-- Decidable equality on `AntichainPoset α`. -/
instance instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (AntichainPoset α) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) AntichainPoset.ext_iff.symm

/-- Fintype instance on `AntichainPoset α`. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (AntichainPoset α) :=
  Fintype.ofEquiv α
    { toFun := mk, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Discrete partial order instance on `AntichainPoset α`. -/
instance instPartialOrder {α : Type*} : PartialOrder (AntichainPoset α) where
  le x y := x.val = y.val
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := AntichainPoset.ext h1

/-- Explicit characterization of `≤` in `AntichainPoset α`. -/
@[simp, grind =] theorem le_iff {α : Type*} {x y : AntichainPoset α} : x ≤ y ↔ x.val = y.val :=
  Iff.rfl

/-- Decidable `≤` relation on `AntichainPoset α`. -/
instance instDecidableLE {α : Type*} [DecidableEq α] :
    DecidableRel ((· ≤ ·) : AntichainPoset α → AntichainPoset α → Prop) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) le_iff.symm

end AntichainPoset

/-- The poset `L(P, ω)` of linear extensions of a finite labeled poset `(P, ω)` (`ω : P ≃ Fin M`)
ordered by the right weak order on `S_M` via `e ↦ e.extEquiv.trans ω`. -/
@[ext]
structure LabeledLinearExtPoset {P : Type*} [PartialOrder P] {M : ℕ} (ω : P ≃ Fin M) where
  /-- The underlying linear extension `Fin M ≃ P`. -/
  extEquiv : Fin M ≃ P
  /-- Proof that `extEquiv` is a linear extension of `P`. -/
  isLinearExtension' : extEquiv.IsLinearExtension

namespace LabeledLinearExtPoset

variable {P : Type*} [PartialOrder P] {M : ℕ} {ω : P ≃ Fin M}

/-- `e.extEquiv` is a linear extension of `P`. -/
theorem isLinearExtension (e : LabeledLinearExtPoset ω) : e.extEquiv.IsLinearExtension :=
  e.isLinearExtension'

/-- The permutation `e.extEquiv.trans ω ∈ S_M` associated to `e : LabeledLinearExtPoset ω`. -/
def toPerm (e : LabeledLinearExtPoset ω) : Equiv.Perm (Fin M) := e.extEquiv.trans ω

/-- Definitional unfolding of `LabeledLinearExtPoset.toPerm`. -/
theorem toPerm_def (e : LabeledLinearExtPoset ω) : e.toPerm = e.extEquiv.trans ω := (rfl)

/-- Evaluation of `e.toPerm`. -/
@[simp, grind =] theorem toPerm_apply (e : LabeledLinearExtPoset ω) (i : Fin M) :
    e.toPerm i = ω (e.extEquiv i) := (rfl)

/-- `LabeledLinearExtPoset.toPerm` is injective. -/
theorem toPerm_injective : Function.Injective (toPerm (ω := ω)) := fun _ _ h ↦
  LabeledLinearExtPoset.ext (Equiv.ext fun i ↦ ω.injective (Equiv.Perm.ext_iff.mp h i))

/-- Partial order on `LabeledLinearExtPoset ω` induced from the right weak order on `S_M`. -/
instance instPartialOrder : PartialOrder (LabeledLinearExtPoset ω) where
  le e₁ e₂ := (TauCeti.permCoxeterSystem M).RightWeakLE e₁.toPerm e₂.toPerm
  le_refl e := (TauCeti.permCoxeterSystem M).rightWeakLE_refl e.toPerm
  le_trans _ _ _ := CoxeterSystem.RightWeakLE.trans
  le_antisymm _ _ h1 h2 := toPerm_injective (h1.antisymm h2)

/-- Definitional unfolding of `≤` on `LabeledLinearExtPoset ω`. -/
theorem le_def (e₁ e₂ : LabeledLinearExtPoset ω) :
    (e₁ ≤ e₂) = (TauCeti.permCoxeterSystem M).RightWeakLE e₁.toPerm e₂.toPerm := (rfl)

/-- Comparison `e₁ ≤ e₂` in `LabeledLinearExtPoset ω` is equivalent to `RightWeakLE`. -/
@[simp, grind =] theorem le_iff_rightWeakLE {e₁ e₂ : LabeledLinearExtPoset ω} :
    e₁ ≤ e₂ ↔ (TauCeti.permCoxeterSystem M).RightWeakLE e₁.toPerm e₂.toPerm := Iff.rfl

/-- Decidable equality on `LabeledLinearExtPoset ω`. -/
instance instDecidableEq [DecidableEq P] : DecidableEq (LabeledLinearExtPoset ω) := fun e₁ e₂ ↦
  decidable_of_iff (e₁.extEquiv = e₂.extEquiv) LabeledLinearExtPoset.ext_iff.symm

/-- Fintype instance on `LabeledLinearExtPoset ω`. -/
instance instFintype [Fintype P] [DecidableEq P] [DecidableLE P] :
    Fintype (LabeledLinearExtPoset ω) :=
  Fintype.ofEquiv {e : Fin M ≃ P // e.IsLinearExtension}
    { toFun := fun e ↦ ⟨e.1, e.2⟩
      invFun := fun e ↦ ⟨e.extEquiv, e.isLinearExtension'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Decidable `≤` relation on `LabeledLinearExtPoset ω`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : LabeledLinearExtPoset ω → LabeledLinearExtPoset ω → Prop) :=
  fun e₁ e₂ ↦ decidable_of_iff
    (∀ ⦃x y : Fin M⦄, x < y → e₁.toPerm.symm y < e₁.toPerm.symm x →
      e₂.toPerm.symm y < e₂.toPerm.symm x)
    (le_iff_rightWeakLE.trans rightWeakLE_permCoxeterSystem_iff).symm

/-- Canonical order embedding `LabeledLinearExtPoset ω ↪o (permCoxeterSystem M).RightWeak`. -/
def toRightWeak (ω : P ≃ Fin M) :
    LabeledLinearExtPoset ω ↪o (TauCeti.permCoxeterSystem M).RightWeak where
  toFun e := CoxeterSystem.RightWeak.ofElem e.toPerm
  inj' _ _ h := toPerm_injective (congrArg CoxeterSystem.RightWeak.elem h)
  map_rel_iff' := @fun _ _ ↦ (CoxeterSystem.RightWeak.le_iff).trans le_iff_rightWeakLE.symm

/-- Equivalence between `LabeledLinearExtPoset ω` and `{e : Fin M ≃ P // e.IsLinearExtension}`. -/
def equivSubtype (ω : P ≃ Fin M) :
    LabeledLinearExtPoset ω ≃ {e : Fin M ≃ P // e.IsLinearExtension} where
  toFun e := ⟨e.extEquiv, e.isLinearExtension'⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Jordan–Hölder ground-set equivalence identifying `LabeledLinearExtPoset ω` with
`{e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}`. -/
def jordanHolderEquiv [Fintype P] (ω : P ≃ Fin M) :
    LabeledLinearExtPoset ω ≃ {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} where
  toFun e := ⟨(finCongr ((Fintype.card_congr ω).trans (Fintype.card_fin M))).trans e.extEquiv,
    fun _ _ h ↦ Fin.le_def.mpr (Fin.le_def.mp (e.isLinearExtension' h))⟩
  invFun e := ⟨(finCongr ((Fintype.card_congr ω).trans (Fintype.card_fin M))).symm.trans e.1,
    fun _ _ h ↦ Fin.le_def.mpr (Fin.le_def.mp (e.2 h))⟩
  left_inv e := LabeledLinearExtPoset.ext (Equiv.ext fun i ↦ by simp)
  right_inv e := Subtype.ext (Equiv.ext fun i ↦ by simp)

/-- The cardinality of `LabeledLinearExtPoset ω` equals `Order.linearExtensionCount P`. -/
theorem card_eq_linearExtensionCount [Finite P] (ω : P ≃ Fin M)
    [Fintype (LabeledLinearExtPoset ω)] :
    Fintype.card (LabeledLinearExtPoset ω) = Order.linearExtensionCount P := by
  classical
  cases nonempty_fintype P
  rw [Order.linearExtensionCount_eq_card]
  exact Fintype.card_congr (jordanHolderEquiv ω)

end LabeledLinearExtPoset

/-- Canonical labeling `ω : BarcodeBasePoset m hm ≃ Fin (∑ i, m i)`. -/
def barcodeBasePosetLabeling {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    BarcodeBasePoset m hm ≃ Fin (∑ i, m i) where
  toFun x := finSigmaFinEquiv x.val
  invFun k := ⟨finSigmaFinEquiv.symm k⟩
  left_inv x := BarcodeBasePoset.ext (finSigmaFinEquiv.symm_apply_apply x.val)
  right_inv k := finSigmaFinEquiv.apply_symm_apply k

/-- Canonical labeling `ω : NewmanBasePoset m ≃ Fin (∑ i, m i)`. -/
def newmanBasePosetLabeling {n : ℕ} (m : Fin n → ℕ) :
    NewmanBasePoset m ≃ Fin (∑ i, m i) where
  toFun x := finSigmaFinEquiv x.val
  invFun k := ⟨finSigmaFinEquiv.symm k⟩
  left_inv x := NewmanBasePoset.ext (finSigmaFinEquiv.symm_apply_apply x.val)
  right_inv k := finSigmaFinEquiv.apply_symm_apply k

private lemma isLinearExtension_barcodeBasePoset_iff {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (e : Fin (∑ i, m i) ≃ BarcodeBasePoset m hm) :
    e.IsLinearExtension ↔
      BlockMono m (e.trans (barcodeBasePosetLabeling m hm)) ∧
      FirstOccMono m hm (e.trans (barcodeBasePosetLabeling m hm)) := by
  rw [Equiv.isLinearExtension_iff_monotone_symm]
  have hsymm : ∀ (i : Fin n) (j : Fin (m i)),
      (e.trans (barcodeBasePosetLabeling m hm)).symm (finSigmaFinEquiv ⟨i, j⟩) = e.symm ⟨⟨i, j⟩⟩ :=
    fun i j ↦ by simp [barcodeBasePosetLabeling]
  constructor
  · intro hmono
    refine ⟨fun i j₁ j₂ hj ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩
    · rw [hsymm, hsymm]
      refine lt_of_le_of_ne (hmono (Or.inr ⟨rfl, hj.le⟩)) fun heq ↦ hj.ne ?_
      exact Fin.ext (congrArg (fun x : BarcodeBasePoset m hm ↦ x.val.2.1) (e.symm.injective heq))
    · rw [hsymm, hsymm]
      refine lt_of_le_of_ne (hmono (Or.inl ⟨hi.le, rfl⟩)) fun heq ↦ hi.ne ?_
      exact congrArg (fun x : BarcodeBasePoset m hm ↦ x.val.1) (e.symm.injective heq)
  · rintro ⟨hb, hf⟩ ⟨⟨i₁, j₁⟩⟩ ⟨⟨i₂, j₂⟩⟩ hxy
    rw [BarcodeBasePoset.le_iff] at hxy
    rcases hxy with ⟨hi, hj0⟩ | ⟨hi, hj⟩
    · have hj0' : j₁ = ⟨0, hm i₁⟩ := Fin.ext hj0; subst hj0'
      have h1 : e.symm ⟨⟨i₁, ⟨0, hm i₁⟩⟩⟩ ≤ e.symm ⟨⟨i₂, ⟨0, hm i₂⟩⟩⟩ := by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact le_rfl
        · have hlt' := hf hlt; rw [hsymm, hsymm] at hlt'; exact hlt'.le
      have h2 : e.symm ⟨⟨i₂, ⟨0, hm i₂⟩⟩⟩ ≤ e.symm ⟨⟨i₂, j₂⟩⟩ := by
        rcases Nat.eq_zero_or_pos j₂.1 with hz | hpos
        · rw [show j₂ = ⟨0, hm i₂⟩ from Fin.ext hz]
        · have hlt' := hb (i := i₂) (j₁ := ⟨0, hm i₂⟩) (j₂ := j₂) (Fin.mk_lt_mk.mpr hpos)
          rw [hsymm, hsymm] at hlt'; exact hlt'.le
      exact h1.trans h2
    · dsimp at hi hj; subst hi
      rcases eq_or_lt_of_le (Fin.le_def.mpr hj) with rfl | hlt
      · exact le_rfl
      · have hlt' := hb hlt; rw [hsymm, hsymm] at hlt'; exact hlt'.le

/-- `BL(m)` is order-isomorphic to `L(P(m), ω)` for the standard labeling
`barcodeBasePosetLabeling m hm`. -/
def barcodeOrderIsoLabeledLinearExt {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Barcode m hm ≃o LabeledLinearExtPoset (barcodeBasePosetLabeling m hm) where
  toFun s := ⟨s.toPerm.trans (barcodeBasePosetLabeling m hm).symm, by
    exact (isLinearExtension_barcodeBasePoset_iff m hm _).mpr (by
      have heq : (s.toPerm.trans (barcodeBasePosetLabeling m hm).symm).trans
          (barcodeBasePosetLabeling m hm) = s.toPerm := by ext k; simp
      rw [heq]; exact ⟨s.toPerm_blockMono, s.toPerm_firstOccMono⟩)⟩
  invFun e := Barcode.ofPerm m hm e.toPerm
    (by exact ((isLinearExtension_barcodeBasePoset_iff m hm e.extEquiv).mp e.isLinearExtension').1)
    (by exact ((isLinearExtension_barcodeBasePoset_iff m hm e.extEquiv).mp e.isLinearExtension').2)
  left_inv s := Barcode.ext (by
    change (Barcode.ofPerm m hm _ _ _).word = s.word
    rw [Barcode.ofPerm_word, show LabeledLinearExtPoset.toPerm _ = s.toPerm by ext k; simp,
      ← s.word_eq_blockLabel_comp_toPerm])
  right_inv e := LabeledLinearExtPoset.ext (Equiv.ext fun k ↦ by
    change ((Barcode.ofPerm m hm e.toPerm _ _).toPerm.trans
      (barcodeBasePosetLabeling m hm).symm) k = e.extEquiv k
    rw [Equiv.trans_apply, Barcode.toPerm_ofPerm]; simp [LabeledLinearExtPoset.toPerm_def])
  map_rel_iff' := @fun s t ↦ by
    rw [LabeledLinearExtPoset.le_iff_rightWeakLE, Barcode.le_iff_rightWeakLE]
    have hperm : ∀ (u : Barcode m hm)
        (e : LabeledLinearExtPoset (barcodeBasePosetLabeling m hm)),
        e.extEquiv = u.toPerm.trans (barcodeBasePosetLabeling m hm).symm →
        e.toPerm = u.toPerm := fun u e he ↦ by ext k; simp [LabeledLinearExtPoset.toPerm, he]
    rw [hperm s _ rfl, hperm t _ rfl]

/-- For the discrete antichain poset `AntichainPoset α` and any labeling
`ω : AntichainPoset α ≃ Fin M`, `L(A, ω)` is order-isomorphic to
`(permCoxeterSystem M).RightWeak`. -/
def antichainLabeledLinearExtOrderIsoRightWeak {α : Type*} {M : ℕ}
    (ω : AntichainPoset α ≃ Fin M) :
    LabeledLinearExtPoset ω ≃o (TauCeti.permCoxeterSystem M).RightWeak where
  toFun e := CoxeterSystem.RightWeak.ofElem e.toPerm
  invFun r := ⟨r.elem.trans ω.symm, fun i j h ↦ by
    have heq := AntichainPoset.ext (AntichainPoset.le_iff.mp h)
    exact (r.elem.injective (ω.symm.injective heq)).le⟩
  left_inv e := LabeledLinearExtPoset.ext (Equiv.ext fun k ↦ by simp [LabeledLinearExtPoset.toPerm])
  right_inv r := CoxeterSystem.RightWeak.ext (Equiv.Perm.ext fun k ↦ by
    simp [LabeledLinearExtPoset.toPerm])
  map_rel_iff' := @fun _ _ ↦
    (CoxeterSystem.RightWeak.le_iff).trans LabeledLinearExtPoset.le_iff_rightWeakLE.symm

private lemma isLinearExtension_newmanBasePoset_iff {n : ℕ} (m : Fin n → ℕ)
    (e : Fin (∑ i, m i) ≃ NewmanBasePoset m) :
    e.IsLinearExtension ↔ BlockMono m (e.trans (newmanBasePosetLabeling m)) := by
  rw [Equiv.isLinearExtension_iff_monotone_symm]
  have hsymm : ∀ (i : Fin n) (j : Fin (m i)),
      (e.trans (newmanBasePosetLabeling m)).symm (finSigmaFinEquiv ⟨i, j⟩) = e.symm ⟨⟨i, j⟩⟩ :=
    fun i j ↦ by simp [newmanBasePosetLabeling]
  constructor
  · intro hmono i j₁ j₂ hj
    rw [hsymm, hsymm]
    refine lt_of_le_of_ne (hmono ⟨rfl, hj.le⟩) fun heq ↦ hj.ne ?_
    exact Fin.ext (congrArg (fun x : NewmanBasePoset m ↦ x.val.2.1) (e.symm.injective heq))
  · intro hb ⟨⟨i₁, j₁⟩⟩ ⟨⟨i₂, j₂⟩⟩ hxy
    rw [NewmanBasePoset.le_iff] at hxy; dsimp at hxy
    rcases hxy with ⟨hi, hj⟩; subst hi
    rcases eq_or_lt_of_le (Fin.le_def.mpr hj) with rfl | hlt
    · exact le_rfl
    · have hlt' := hb hlt; rw [hsymm, hsymm] at hlt'; exact hlt'.le

/-- The multinomial Newman lattice `L(m)` is order-isomorphic to `L(Q(m), ω)` for
`newmanBasePosetLabeling m`. -/
def newmanOrderIsoLabeledLinearExt {n : ℕ} (m : Fin n → ℕ) :
    NewmanWord m ≃o LabeledLinearExtPoset (newmanBasePosetLabeling m) where
  toFun s := ⟨s.toPerm.trans (newmanBasePosetLabeling m).symm, by
    exact (isLinearExtension_newmanBasePoset_iff m _).mpr (by
      have heq : (s.toPerm.trans (newmanBasePosetLabeling m).symm).trans
          (newmanBasePosetLabeling m) = s.toPerm := by ext k; simp
      rw [heq]; exact s.toPerm_blockMono)⟩
  invFun e := NewmanWord.ofPerm m e.toPerm
  left_inv s := NewmanWord.ext (by
    change (NewmanWord.ofPerm m _).word = s.word
    rw [NewmanWord.ofPerm_word, show LabeledLinearExtPoset.toPerm _ = s.toPerm by ext k; simp,
      ← s.word_eq_blockLabel_comp_toPerm])
  right_inv e := LabeledLinearExtPoset.ext (Equiv.ext fun k ↦ by
    change ((NewmanWord.ofPerm m e.toPerm).toPerm.trans
      (newmanBasePosetLabeling m).symm) k = e.extEquiv k
    rw [Equiv.trans_apply, NewmanWord.toPerm_ofPerm m e.toPerm
      ((isLinearExtension_newmanBasePoset_iff m e.extEquiv).mp e.isLinearExtension')]
    simp [LabeledLinearExtPoset.toPerm_def])
  map_rel_iff' := @fun s t ↦ by
    rw [LabeledLinearExtPoset.le_iff_rightWeakLE, NewmanWord.le_iff_rightWeakLE]
    have hperm : ∀ (u : NewmanWord m) (e : LabeledLinearExtPoset (newmanBasePosetLabeling m)),
        e.extEquiv = u.toPerm.trans (newmanBasePosetLabeling m).symm →
        e.toPerm = u.toPerm := fun u e he ↦ by ext k; simp [LabeledLinearExtPoset.toPerm, he]
    rw [hperm s _ rfl, hperm t _ rfl]

/-- `BarcodeBasePoset m hm` is a dual forest poset (every element is covered by at most one
element) if and only if `m i = 1` for all `i` with `i + 1 < n`. -/
theorem isDualForestPoset_barcodeBasePoset_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Order.IsDualForestPoset (BarcodeBasePoset m hm) ↔
      ∀ i : Fin n, (i : ℕ) + 1 < n → m i = 1 := by
  rw [Order.isDualForestPoset_iff]
  refine ⟨fun h i hi ↦ ?_, fun h x y y' _ _ ↦ ?_⟩
  · by_contra hne; have hm2 : 2 ≤ m i := by have := hm i; omega
    let i' : Fin n := ⟨i.1 + 1, hi⟩
    let x : BarcodeBasePoset m hm := ⟨⟨i, ⟨0, hm i⟩⟩⟩
    let y₁ : BarcodeBasePoset m hm := ⟨⟨i', ⟨0, hm i'⟩⟩⟩
    let y₂ : BarcodeBasePoset m hm := ⟨⟨i, ⟨1, hm2⟩⟩⟩
    have h1 : x ≤ y₁ := Or.inl ⟨Fin.le_def.mpr (Nat.le_succ i.1), rfl⟩
    have h2 : x ≤ y₂ := Or.inr ⟨rfl, by simp [x, y₂]⟩
    rcases h h1 h2 with h12 | h21
    · rcases h12 with ⟨hle, _⟩ | ⟨heq, _⟩
      · have := Fin.le_def.mp hle; dsimp [i', y₁, y₂] at this; omega
      · exact (Nat.succ_ne_self i.1) (congrArg Fin.val heq)
    · rcases h21 with ⟨_, h0⟩ | ⟨heq, _⟩
      · simp [y₂] at h0
      · exact (Nat.succ_ne_self i.1).symm (congrArg Fin.val heq)
  · rcases x with ⟨⟨ix, jx⟩⟩; rcases y with ⟨⟨iy, jy⟩⟩; rcases y' with ⟨⟨iy', jy'⟩⟩
    have hcomp_of_lt : ∀ (a b : Fin n) (ja : Fin (m a)) (jb : Fin (m b)),
        a < b → (⟨⟨a, ja⟩⟩ : BarcodeBasePoset m hm) ≤ ⟨⟨b, jb⟩⟩ := fun a b ja jb hab ↦ by
      have ha : (a : ℕ) + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hab)) b.2
      have hm1 : m a = 1 := h a ha
      exact Or.inl ⟨hab.le, by dsimp only; have := ja.2; omega⟩
    rcases lt_trichotomy iy iy' with hlt | heq | hgt
    · exact Or.inl (hcomp_of_lt iy iy' jy jy' hlt)
    · subst heq; rcases le_total jy.1 jy'.1 with hle | hle
      · exact Or.inl (Or.inr ⟨rfl, hle⟩)
      · exact Or.inr (Or.inr ⟨rfl, hle⟩)
    · exact Or.inr (hcomp_of_lt iy' iy jy' jy hgt)

/-- `Barcode m hm` is a subsingleton (contains one element) iff `m i = 1` for all `i + 1 < n`. -/
theorem subsingleton_barcode_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Subsingleton (Barcode m hm) ↔ ∀ i : Fin n, (i : ℕ) + 1 < n → m i = 1 := by
  refine ⟨fun _ i hi ↦ ?_, fun h ↦ ⟨fun s t ↦ ?_⟩⟩
  · by_contra hne; have hm2 : 2 ≤ m i := by have := hm i; omega
    let i' : Fin n := ⟨i.1 + 1, hi⟩
    let x : Fin (∑ r, m r) := finSigmaFinEquiv ⟨i, ⟨1, hm2⟩⟩
    let y : Fin (∑ r, m r) := finSigmaFinEquiv ⟨i', ⟨0, hm i'⟩⟩
    have hxy : x < y := finSigmaFinEquiv_mk_lt_mk_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.1)) _ _
    have hbp : (betaPerm m hm).symm y < (betaPerm m hm).symm x := by
      rw [betaPerm_symm_lt_iff m hm hxy]; simp [x, y, i', Fin.lt_def]
    have hperm := congrArg Barcode.toPerm (Subsingleton.elim (⊥ : Barcode m hm) ⊤)
    rw [bot_toPerm, top_toPerm] at hperm
    have h1 : y < x := by
      rw [← hperm] at hbp
      simpa only [show (1 : Equiv.Perm (Fin (∑ r, m r))).symm = 1 from rfl,
        Equiv.Perm.one_apply] using hbp
    exact hxy.not_gt h1
  · suffices hbot : ∀ u : Barcode m hm, u = ⊥ from (hbot s).trans (hbot t).symm
    intro u; rw [← Barcode.invCount_eq_zero_iff, ← u.sum_phi_eq_invCount]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi : (i : ℕ) + 1 < n
    · have hm1 : m i = 1 := h i hi
      have hj : j = ⟨0, hm i⟩ := Fin.ext (by have := j.2; omega)
      rw [hj, u.phi_zero]
    · refine u.phi_eq_zero_of_Ioi_eq_empty (Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_) j
      have := k.2; have := Fin.lt_def.mp (Finset.mem_Ioi.mp hk); omega

/-- `Barcode m hm` is nontrivial (`⊥ < ⊤`) iff there exists `i` with `i + 1 < n` and `2 ≤ m i`. -/
theorem nontrivial_barcode_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Nontrivial (Barcode m hm) ↔ ∃ i : Fin n, (i : ℕ) + 1 < n ∧ 2 ≤ m i := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_barcode_iff m hm]; push Not
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by have := hm i; omega, by omega⟩

/-- Position `0` is never a descent of `s.toPerm` for any barcode `s : Barcode m hm`. -/
theorem zero_notMem_descentSet_toPerm {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (s : Barcode m hm) : ∀ h0 : 0 < ∑ i, m i, (⟨0, h0⟩ : Fin (∑ i, m i)) ∉ s.toPerm.descentSet := by
  intro h0 hmem
  rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hmem
  obtain ⟨_, hlt⟩ := hmem
  have hn : 0 < n := by
    by_contra hn0; have hn' : n = 0 := Nat.eq_zero_of_not_pos hn0; subst hn'; simp at h0
  have hword0 : s.word ⟨0, h0⟩ = ⟨0, hn⟩ := by
    by_contra hne
    have hpos : ⟨0, hn⟩ < s.word ⟨0, h0⟩ :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz))
    obtain ⟨q, hq, _⟩ := s.exists_lt_of_word_eq hpos rfl
    exact Nat.not_lt_zero q.1 (Fin.lt_def.mp hq)
  have hrank0 : s.rankAt ⟨0, h0⟩ = 0 := by
    rw [s.rankAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨hp, _⟩; exact Nat.not_lt_zero p.1 (Fin.lt_def.mp hp)
  have hperm0 : s.toPerm ⟨0, h0⟩ = ⟨0, h0⟩ := by
    rw [s.toPerm_apply]; apply Fin.ext; rw [val_finSigmaFinEquiv_eq_sum_Iio]
    dsimp only; rw [hword0, hrank0]
    have hzero : ∑ k ∈ Finset.Iio (⟨0, hn⟩ : Fin n), m k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        absurd (Fin.lt_def.mp (Finset.mem_Iio.mp hk)) (Nat.not_lt_zero _)
    omega
  rw [hperm0] at hlt; exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt)

/-- No standardized barcode permutation has `majorIndex = 1`. -/
theorem toPerm_majorIndex_ne_one {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (s : Barcode m hm) : s.toPerm.majorIndex ≠ 1 := by
  rw [Equiv.Perm.majorIndex_def]
  by_cases hem : s.toPerm.descentSet = ∅
  · simp [hem]
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have hj0 : j.1 ≠ 0 := fun hz ↦ by
      have hpos : 0 < ∑ i, m i := lt_of_le_of_lt (Nat.zero_le _) j.2
      have hjeq : j = ⟨0, hpos⟩ := Fin.ext hz
      exact zero_notMem_descentSet_toPerm s hpos (hjeq ▸ hj)
    have hle : j.1 + 1 ≤ ∑ i ∈ s.toPerm.descentSet, (i.1 + 1) :=
      Finset.single_le_sum (f := fun i : Fin (∑ k, m k) ↦ i.1 + 1) (fun _ _ ↦ Nat.zero_le _) hj
    omega

/-- Whenever `BL(m)` is nontrivial (`⊥ < ⊤`), the inversion polynomial and major-index polynomial
over `BL(m)` differ. -/
theorem rank_gen_func_ne_majorIndex_poly {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    [Nontrivial (Barcode m hm)] :
    (∑ s : Barcode m hm, (Polynomial.X : Polynomial ℤ) ^ s.invCount) ≠
      ∑ s : Barcode m hm, (Polynomial.X : Polynomial ℤ) ^ s.toPerm.majorIndex := by
  intro heq
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoeff
  have hrhs : (∑ s : Barcode m hm, if 1 = s.toPerm.majorIndex then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h.symm (toPerm_majorIndex_ne_one s)
  rw [hrhs] at hcoeff
  obtain ⟨u, hu, _⟩ := exists_covBy_le_of_lt (bot_lt_top : (⊥ : Barcode m hm) < ⊤)
  have hinv : u.invCount = 1 := by
    rw [(covBy_iff_barcodeStep.mp hu).invCount_eq, Barcode.invCount_bot]
  have hle : (1 : ℤ) ≤ ∑ s : Barcode m hm, if 1 = s.invCount then (1 : ℤ) else 0 := by
    have hmem := Finset.single_le_sum
      (f := fun s : Barcode m hm ↦ if 1 = s.invCount then (1 : ℤ) else 0)
      (fun s _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ u)
    simpa [hinv] using hmem
  omega

/-- The inversion and major-index polynomials of `BL(m)` agree iff `BL(m)` is a subsingleton. -/
theorem rank_gen_func_eq_majorIndex_poly_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (∑ s : Barcode m hm, (Polynomial.X : Polynomial ℤ) ^ s.invCount) =
      ∑ s : Barcode m hm, (Polynomial.X : Polynomial ℤ) ^ s.toPerm.majorIndex ↔
      Subsingleton (Barcode m hm) := by
  refine ⟨fun heq ↦ ?_, fun _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_⟩
  · by_contra hnot
    have hnt : Nontrivial (Barcode m hm) := not_subsingleton_iff_nontrivial.mp hnot
    exact rank_gen_func_ne_majorIndex_poly m hm heq
  · rw [Subsingleton.elim s ⊥, Barcode.invCount_bot, bot_toPerm, Equiv.Perm.majorIndex_perm_one]

/-- Along any saturated covering series `p` in `BL(m)`,
`p.last.invCount = p.head.invCount + p.length`. -/
theorem Barcode.invCount_last_eq_add_length {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (p : RelSeries {(a, b) : Barcode m hm × Barcode m hm | a ⋖ b}) :
    p.last.invCount = p.head.invCount + p.length := by
  induction p using RelSeries.inductionOn' with
  | singleton x => simp
  | snoc q x hx ih =>
    have hstep : BarcodeStep q.last x := covBy_iff_barcodeStep.mp hx
    rw [RelSeries.last_snoc, RelSeries.head_snoc, RelSeries.snoc_length, hstep.invCount_eq, ih]
    omega

/-- Any saturated covering series from `⊥` to `t` in `BL(m)` has length `t.invCount`. -/
theorem Barcode.length_eq_invCount_of_head_eq_bot {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (p : RelSeries {(a, b) : Barcode m hm × Barcode m hm | a ⋖ b})
    (hhead : p.head = ⊥) {t : Barcode m hm} (hlast : p.last = t) :
    p.length = t.invCount := by
  have h := Barcode.invCount_last_eq_add_length p
  rw [hhead, hlast, Barcode.invCount_bot, zero_add] at h
  exact h.symm

/-- Every `t : Barcode m hm` is joined to `⊥` by a saturated covering series of length
`t.invCount`. -/
theorem Barcode.exists_covBy_relSeries_bot {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (t : Barcode m hm) :
    ∃ p : RelSeries {(a, b) : Barcode m hm × Barcode m hm | a ⋖ b},
      p.head = ⊥ ∧ p.last = t ∧ p.length = t.invCount := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases hbot : t = ⊥
    · subst hbot; exact ⟨RelSeries.singleton _ ⊥, rfl, rfl, by simp⟩
    · obtain ⟨u, _, hut⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr hbot)
      obtain ⟨q, hqhead, hqlast, _⟩ := ih u hut.lt
      have hrel : (q.last, t) ∈ {(a, b) : Barcode m hm × Barcode m hm | a ⋖ b} :=
        hqlast.symm ▸ hut
      refine ⟨q.snoc t hrel, ?_, ?_, ?_⟩
      · simpa using hqhead
      · simp
      · exact Barcode.length_eq_invCount_of_head_eq_bot (q.snoc t hrel)
          (by simpa using hqhead) (by simp)

end BasePosetsAndLinearExt

end Papers.arxiv_2312_08705
