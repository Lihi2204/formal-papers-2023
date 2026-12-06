module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08491.BernsteinRecursion

import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.Analysis.Real.Cardinality

/-!
# Pairwise Disjointness, Bernstein Property, and Map Intersections for $\{V\} \cup \{A_\alpha\}$

This module establishes Proposition 3.1 of Klaas Pieter Hart, *Many
subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`, Section 3, lines
253--327) for `bernsteinFamilyV` and `bernsteinFamilyA`:

1. **Inclusion in `(0, 1)` and irrationality**: `bernsteinFamilyV` and every `bernsteinFamilyA α`
   lie inside `Set.Ioo (0 : unitInterval) 1` and are disjoint from `ratUnitInterval`.
2. **Pairwise disjointness and Bernstein property**: `{V} ∪ {A_α}` is pairwise disjoint, and each
   member is a dense Bernstein set of cardinality `𝔠` both in `unitInterval` and in the open
   subspace `Set.Ioo (0 : unitInterval) 1`.
3. **Continuum-sized map intersections**: for every `f : CocountableIntervalMap` with
   `#f.imageS = 𝔠` and every `α`, both `#(f.chosenSection ∩ bernsteinFamilyA α) = 𝔠` and
   `#(f.image (f.chosenSection ∩ bernsteinFamilyA α) ∩ bernsteinFamilyV) = 𝔠` hold, packaged in
   `exists_pairwiseDisjoint_bernstein_family`.

## Main declarations

- `Papers.arxiv_2303_08491.bernsteinFamilyV_subset_Ioo`,
  `Papers.arxiv_2303_08491.bernsteinFamilyA_subset_Ioo`,
  `Papers.arxiv_2303_08491.disjoint_bernsteinFamilyV_rat`,
  `Papers.arxiv_2303_08491.disjoint_bernsteinFamilyA_rat`,
  `Papers.arxiv_2303_08491.disjoint_bernsteinFamilyV_bernsteinFamilyA`,
  `Papers.arxiv_2303_08491.pairwise_disjoint_bernsteinFamilyA`.
- `Papers.arxiv_2303_08491.isBernsteinSet_preimage_Ioo`,
  `Papers.arxiv_2303_08491.isBernsteinSet_bernsteinFamilyV`,
  `Papers.arxiv_2303_08491.isBernsteinSet_bernsteinFamilyA`,
  `Papers.arxiv_2303_08491.isBernsteinSet_Ioo_bernsteinFamilyV`,
  `Papers.arxiv_2303_08491.isBernsteinSet_Ioo_bernsteinFamilyA`,
  `Papers.arxiv_2303_08491.card_bernsteinFamilyV`,
  `Papers.arxiv_2303_08491.card_bernsteinFamilyA`,
  `Papers.arxiv_2303_08491.dense_bernsteinFamilyV`,
  `Papers.arxiv_2303_08491.dense_bernsteinFamilyA`.
- `Papers.arxiv_2303_08491.card_chosenSection_inter_bernsteinFamilyA`,
  `Papers.arxiv_2303_08491.card_image_chosenSection_inter_bernsteinFamilyA_inter_V`,
  `Papers.arxiv_2303_08491.countable_imageS_of_countable_inter_bernsteinFamilyV`,
  `Papers.arxiv_2303_08491.exists_pairwiseDisjoint_bernstein_family`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Section 3, lines 253--262 and 312--327 (Proposition 3.1):
    `bernsteinFamilyV_subset_Ioo`, `bernsteinFamilyA_subset_Ioo`, `disjoint_bernsteinFamilyV_rat`,
    `disjoint_bernsteinFamilyA_rat`, `disjoint_bernsteinFamilyV_bernsteinFamilyA`,
    `pairwise_disjoint_bernsteinFamilyA`, `isBernsteinSet_bernsteinFamilyV`,
    `isBernsteinSet_bernsteinFamilyA`, `isBernsteinSet_Ioo_bernsteinFamilyV`,
    `isBernsteinSet_Ioo_bernsteinFamilyA`, `card_chosenSection_inter_bernsteinFamilyA`,
    `card_image_chosenSection_inter_bernsteinFamilyA_inter_V`,
    `exists_pairwiseDisjoint_bernstein_family`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08491

open Descriptive Function Set TopologicalSpace
open scoped Cardinal Topology

private lemma mem_Ioo_unitInterval_of_notMem_rat {x : unitInterval} (hx : x ∉ ratUnitInterval) :
    x ∈ Ioo (0 : unitInterval) 1 := by
  refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
  · rintro rfl
    exact hx zero_mem_ratUnitInterval
  · rintro rfl
    exact hx one_mem_ratUnitInterval

private lemma nonempty_continuum_ord_toType : Nonempty Cardinal.continuum.{0}.ord.ToType := by
  rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
  exact Cardinal.continuum_ne_zero

/-- `bernsteinFamilyV` is disjoint from `ratUnitInterval`. -/
theorem disjoint_bernsteinFamilyV_rat : Disjoint bernsteinFamilyV ratUnitInterval := by
  rw [Set.disjoint_left]
  rintro x ⟨t, rfl | rfl⟩
  · exact bernsteinFamilySeq_notMem_rat t 2
  · exact bernsteinFamilySeq_notMem_rat t 3

/-- Each `bernsteinFamilyA α` is disjoint from `ratUnitInterval`. -/
theorem disjoint_bernsteinFamilyA_rat (α : Cardinal.continuum.{0}.ord.ToType) :
    Disjoint (bernsteinFamilyA α) ratUnitInterval := by
  rw [Set.disjoint_left]
  rintro x ⟨β, rfl | rfl⟩
  · exact bernsteinFamilySeq_notMem_rat (pairEquiv.symm (α, β)) 0
  · exact bernsteinFamilySeq_notMem_rat (pairEquiv.symm (α, β)) 1

/-- Every point of `bernsteinFamilyV` is irrational. -/
theorem coe_ne_rat_of_mem_bernsteinFamilyV {x : unitInterval} (hx : x ∈ bernsteinFamilyV)
    (q : ℚ) : (x : ℝ) ≠ (q : ℝ) :=
  fun h ↦ Set.disjoint_left.mp disjoint_bernsteinFamilyV_rat hx ⟨q, h.symm⟩

/-- Every point of `bernsteinFamilyA α` is irrational. -/
theorem coe_ne_rat_of_mem_bernsteinFamilyA {α : Cardinal.continuum.{0}.ord.ToType}
    {x : unitInterval} (hx : x ∈ bernsteinFamilyA α) (q : ℚ) : (x : ℝ) ≠ (q : ℝ) :=
  fun h ↦ Set.disjoint_left.mp (disjoint_bernsteinFamilyA_rat α) hx ⟨q, h.symm⟩

/-- `bernsteinFamilyV` is contained in the open unit interval `Set.Ioo (0 : unitInterval) 1`. -/
theorem bernsteinFamilyV_subset_Ioo : bernsteinFamilyV ⊆ Ioo (0 : unitInterval) 1 :=
  fun _ hx ↦ mem_Ioo_unitInterval_of_notMem_rat
    (Set.disjoint_left.mp disjoint_bernsteinFamilyV_rat hx)

/-- Each `bernsteinFamilyA α` is contained in the open unit interval
`Set.Ioo (0 : unitInterval) 1`. -/
theorem bernsteinFamilyA_subset_Ioo (α : Cardinal.continuum.{0}.ord.ToType) :
    bernsteinFamilyA α ⊆ Ioo (0 : unitInterval) 1 :=
  fun _ hx ↦ mem_Ioo_unitInterval_of_notMem_rat
    (Set.disjoint_left.mp (disjoint_bernsteinFamilyA_rat α) hx)

/-- `bernsteinFamilyV` is disjoint from `bernsteinFamilyA α` for every `α`. -/
theorem disjoint_bernsteinFamilyV_bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    Disjoint bernsteinFamilyV (bernsteinFamilyA α) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, hV⟩ ⟨β, hA⟩
  rcases hV with rfl | rfl <;> rcases hA with h | h
  · exact absurd (eq_of_bernsteinFamilySeq_eq h).2 (by decide)
  · exact absurd (eq_of_bernsteinFamilySeq_eq h).2 (by decide)
  · exact absurd (eq_of_bernsteinFamilySeq_eq h).2 (by decide)
  · exact absurd (eq_of_bernsteinFamilySeq_eq h).2 (by decide)

/-- The sets `bernsteinFamilyA α` are pairwise disjoint. -/
theorem pairwise_disjoint_bernsteinFamilyA : Pairwise (Disjoint on bernsteinFamilyA) := by
  intro α₁ α₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
  rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
  · have ht := (eq_of_bernsteinFamilySeq_eq h).1
    exact hne (congrArg Prod.fst (pairEquiv.symm.injective ht))
  · exact absurd (eq_of_bernsteinFamilySeq_eq h).2 (by decide)
  · exact absurd (eq_of_bernsteinFamilySeq_eq h).2 (by decide)
  · have ht := (eq_of_bernsteinFamilySeq_eq h).1
    exact hne (congrArg Prod.fst (pairEquiv.symm.injective ht))

/-- `bernsteinFamilyV` is a Bernstein set in `unitInterval`. -/
theorem isBernsteinSet_bernsteinFamilyV : IsBernsteinSet bernsteinFamilyV := by
  rw [isBernsteinSet_iff]
  intro F hF hnc
  obtain ⟨β, hβ⟩ := surjective_enumClosed ⟨F, hF, hnc⟩
  obtain ⟨α⟩ := nonempty_continuum_ord_toType
  let t := pairEquiv.symm (α, β)
  have ht2 : (pairEquiv t).2 = β := by simp [t]
  have hF_eq : (enumClosed (pairEquiv t).2).carrier = F := by
    rw [ht2, hβ]
    rfl
  refine ⟨⟨bernsteinFamilySeq t 3, hF_eq ▸ bernsteinFamilySeq_three_mem_closed t, ⟨t, Or.inr rfl⟩⟩,
    ⟨bernsteinFamilySeq t 1, hF_eq ▸ bernsteinFamilySeq_one_mem_closed t, ?_⟩⟩
  exact Set.disjoint_right.mp (disjoint_bernsteinFamilyV_bernsteinFamilyA α)
    ⟨β, Or.inr rfl⟩

/-- Each `bernsteinFamilyA α` is a Bernstein set in `unitInterval`. -/
theorem isBernsteinSet_bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    IsBernsteinSet (bernsteinFamilyA α) := by
  rw [isBernsteinSet_iff]
  intro F hF hnc
  obtain ⟨β, hβ⟩ := surjective_enumClosed ⟨F, hF, hnc⟩
  let t := pairEquiv.symm (α, β)
  have ht2 : (pairEquiv t).2 = β := by simp [t]
  have hF_eq : (enumClosed (pairEquiv t).2).carrier = F := by
    rw [ht2, hβ]
    rfl
  refine ⟨⟨bernsteinFamilySeq t 1, hF_eq ▸ bernsteinFamilySeq_one_mem_closed t,
      ⟨β, Or.inr rfl⟩⟩,
    ⟨bernsteinFamilySeq t 3, hF_eq ▸ bernsteinFamilySeq_three_mem_closed t, ?_⟩⟩
  exact Set.disjoint_left.mp (disjoint_bernsteinFamilyV_bernsteinFamilyA α)
    ⟨t, Or.inr rfl⟩

/-- Any Bernstein subset of `unitInterval` restricts to a Bernstein subset in the open subspace
`Set.Ioo (0 : unitInterval) 1`. -/
theorem isBernsteinSet_preimage_Ioo {B : Set unitInterval} (hB : IsBernsteinSet B) :
    IsBernsteinSet (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' B) := by
  rw [isBernsteinSet_iff]
  intro F hF hnc
  obtain ⟨K, hK_closed, hKF⟩ := isClosed_induced_iff.mp hF
  let a : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 3), by positivity, by
      rw [div_le_one (by positivity)]
      linarith⟩
  let b : ℕ → unitInterval := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 3), by
      have hle : 1 / ((n : ℝ) + 3) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith, by
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 3) := by positivity
      linarith⟩
  let C : ℕ → Set unitInterval := fun n ↦ Icc (a n) (b n)
  have hC_closed : ∀ n, IsClosed (C n) := fun _ ↦ isClosed_Icc
  have hC_sub : ∀ n, C n ⊆ Ioo (0 : unitInterval) 1 := by
    intro n x hx
    have ha_pos : (0 : unitInterval) < a n := by
      change (0 : ℝ) < 1 / ((n : ℝ) + 3)
      positivity
    have hb_lt : b n < (1 : unitInterval) := by
      change 1 - 1 / ((n : ℝ) + 3) < (1 : ℝ)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      linarith
    exact ⟨ha_pos.trans_le hx.1, hx.2.trans_lt hb_lt⟩
  have hIoo_sub : Ioo (0 : unitInterval) 1 ⊆ ⋃ n, C n := by
    intro x hx
    have hpos : 0 < min (x : ℝ) (1 - (x : ℝ)) := lt_min hx.1 (sub_pos.mpr hx.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hstep : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      linarith
    have hlt1 : 1 / ((n : ℝ) + 3) < (x : ℝ) := hstep.trans_lt (hn.trans_le (min_le_left _ _))
    have hlt2 : 1 / ((n : ℝ) + 3) < 1 - (x : ℝ) := hstep.trans_lt (hn.trans_le (min_le_right _ _))
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · exact hlt1.le
    · change (x : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3)
      linarith
  have himg_eq : ((↑) : Ioo (0 : unitInterval) 1 → unitInterval) '' F = ⋃ n, K ∩ C n := by
    ext x
    constructor
    · rintro ⟨⟨x, hxIoo⟩, hxF, rfl⟩
      rw [← hKF] at hxF
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hIoo_sub hxIoo)
      exact mem_iUnion.mpr ⟨n, hxF, hxn⟩
    · intro hx
      obtain ⟨n, hxK, hxn⟩ := mem_iUnion.mp hx
      have hxIoo : x ∈ Ioo (0 : unitInterval) 1 := hC_sub n hxn
      refine ⟨⟨x, hxIoo⟩, ?_, rfl⟩
      rw [← hKF]
      exact hxK
  have himg_nc : ¬ (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) '' F).Countable := fun hc ↦
    hnc ((mapsTo_image Subtype.val F).countable_of_injOn Subtype.val_injective.injOn hc)
  have hex_nc : ∃ n, ¬ (K ∩ C n).Countable := by
    by_contra hcnt
    push Not at hcnt
    exact himg_nc (himg_eq ▸ countable_iUnion hcnt)
  obtain ⟨n, hn⟩ := hex_nc
  obtain ⟨x, ⟨hxK, hxCn⟩, hxB⟩ := hB.inter_nonempty (hK_closed.inter (hC_closed n)) hn
  obtain ⟨y, ⟨hyK, hyCn⟩, hyBc⟩ := hB.inter_compl_nonempty (hK_closed.inter (hC_closed n)) hn
  have hxIoo : x ∈ Ioo (0 : unitInterval) 1 := hC_sub n hxCn
  have hyIoo : y ∈ Ioo (0 : unitInterval) 1 := hC_sub n hyCn
  refine ⟨⟨⟨x, hxIoo⟩, ?_, hxB⟩, ⟨⟨y, hyIoo⟩, ?_, hyBc⟩⟩
  · rw [← hKF]; exact hxK
  · rw [← hKF]; exact hyK

/-- `bernsteinFamilyV` is a Bernstein set in the open subspace `Set.Ioo (0 : unitInterval) 1`. -/
theorem isBernsteinSet_Ioo_bernsteinFamilyV :
    IsBernsteinSet (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' bernsteinFamilyV) :=
  isBernsteinSet_preimage_Ioo isBernsteinSet_bernsteinFamilyV

/-- Each `bernsteinFamilyA α` is a Bernstein set in the open subspace
`Set.Ioo (0 : unitInterval) 1`. -/
theorem isBernsteinSet_Ioo_bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    IsBernsteinSet (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' bernsteinFamilyA α) :=
  isBernsteinSet_preimage_Ioo (isBernsteinSet_bernsteinFamilyA α)

/-- `bernsteinFamilyV` has cardinality `𝔠`. -/
theorem card_bernsteinFamilyV : #bernsteinFamilyV = 𝔠 :=
  le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_unitInterval)
    isBernsteinSet_bernsteinFamilyV.continuum_le_mk

/-- Each `bernsteinFamilyA α` has cardinality `𝔠`. -/
theorem card_bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    #(bernsteinFamilyA α) = 𝔠 :=
  le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_unitInterval)
    (isBernsteinSet_bernsteinFamilyA α).continuum_le_mk

/-- `bernsteinFamilyV` is dense in `unitInterval`. -/
theorem dense_bernsteinFamilyV : Dense bernsteinFamilyV :=
  isBernsteinSet_bernsteinFamilyV.dense

/-- Each `bernsteinFamilyA α` is dense in `unitInterval`. -/
theorem dense_bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    Dense (bernsteinFamilyA α) :=
  (isBernsteinSet_bernsteinFamilyA α).dense

private lemma dense_preimage_Ioo_of_dense {B : Set unitInterval} (hB : Dense B) :
    Dense (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' B) := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨y, ⟨hyV, hyIoo⟩, hyB⟩ :=
    hB.inter_open_nonempty (V ∩ Ioo (0 : unitInterval) 1) (hVo.inter isOpen_Ioo) ⟨x.1, hxU, x.2⟩
  exact ⟨⟨y, hyIoo⟩, hyV, hyB⟩

/-- `bernsteinFamilyV` is dense in the open subspace `Set.Ioo (0 : unitInterval) 1`. -/
theorem dense_Ioo_bernsteinFamilyV :
    Dense (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' bernsteinFamilyV) :=
  dense_preimage_Ioo_of_dense dense_bernsteinFamilyV

/-- Each `bernsteinFamilyA α` is dense in the open subspace `Set.Ioo (0 : unitInterval) 1`. -/
theorem dense_Ioo_bernsteinFamilyA (α : Cardinal.continuum.{0}.ord.ToType) :
    Dense (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' bernsteinFamilyA α) :=
  dense_preimage_Ioo_of_dense (dense_bernsteinFamilyA α)

private lemma apply_congr_map {f g : CocountableIntervalMap} (h : f = g)
    {x : unitInterval} (hxf : x ∈ f.dom) (hxg : x ∈ g.dom) :
    f.apply x hxf = g.apply x hxg := by
  subst h
  rfl

/-- Every `f : CocountableIntervalMap` with `#f.imageS = 𝔠` meets every `bernsteinFamilyA α`
in `𝔠` points of its chosen section `f.chosenSection`. -/
theorem card_chosenSection_inter_bernsteinFamilyA {f : CocountableIntervalMap}
    (hf : #f.imageS = 𝔠) (α : Cardinal.continuum.{0}.ord.ToType) :
    #(f.chosenSection ∩ bernsteinFamilyA α : Set unitInterval) = 𝔠 := by
  apply le_antisymm
  · rw [← Cardinal.mk_unitInterval]
    exact Cardinal.mk_set_le _
  · let B := {β : Cardinal.continuum.{0}.ord.ToType | enumF β = ⟨f, hf⟩}
    have hB : #B = 𝔠 := card_preimage_enumF ⟨f, hf⟩
    let φ : B → (f.chosenSection ∩ bernsteinFamilyA α : Set unitInterval) := fun β ↦
      ⟨bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 0,
        ⟨by
          have hmem := bernsteinFamilySeq_zero_mem_chosenSection (pairEquiv.symm (α, β.1))
          have hβ_eq : (enumF (pairEquiv (pairEquiv.symm (α, β.1))).2).toMap = f := by
            have heq := β.2
            simp only [pairEquiv.apply_symm_apply]
            exact congrArg UncountableImageF.toMap heq
          rwa [hβ_eq] at hmem,
          ⟨β.1, Or.inl rfl⟩⟩⟩
    have hφ : Injective φ := fun β₁ β₂ h ↦ by
      have hseq :
          bernsteinFamilySeq (pairEquiv.symm (α, β₁.1)) 0 =
            bernsteinFamilySeq (pairEquiv.symm (α, β₂.1)) 0 :=
        congrArg Subtype.val h
      have ht := (eq_of_bernsteinFamilySeq_eq hseq).1
      exact Subtype.ext (congrArg Prod.snd (pairEquiv.symm.injective ht))
    rw [← hB]
    exact Cardinal.mk_le_of_injective hφ

/-- For every `f : CocountableIntervalMap` with `#f.imageS = 𝔠` and every `α`,
`f[C(f) ∩ A_α] ∩ V` has cardinality `𝔠`. -/
theorem card_image_chosenSection_inter_bernsteinFamilyA_inter_V {f : CocountableIntervalMap}
    (hf : #f.imageS = 𝔠) (α : Cardinal.continuum.{0}.ord.ToType) :
    #(f.image (f.chosenSection ∩ bernsteinFamilyA α) ∩ bernsteinFamilyV :
      Set unitInterval) = 𝔠 := by
  apply le_antisymm
  · rw [← Cardinal.mk_unitInterval]
    exact Cardinal.mk_set_le _
  · let B := {β : Cardinal.continuum.{0}.ord.ToType | enumF β = ⟨f, hf⟩}
    have hB : #B = 𝔠 := card_preimage_enumF ⟨f, hf⟩
    let φ : B →
        (f.image (f.chosenSection ∩ bernsteinFamilyA α) ∩ bernsteinFamilyV : Set unitInterval) :=
      fun β ↦
        ⟨bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 2,
          ⟨by
            have hβ_eq : (enumF (pairEquiv (pairEquiv.symm (α, β.1))).2).toMap = f := by
              have heq := β.2
              simp only [pairEquiv.apply_symm_apply]
              exact congrArg UncountableImageF.toMap heq
            have haC : bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 0 ∈ f.chosenSection := by
              have hmem := bernsteinFamilySeq_zero_mem_chosenSection (pairEquiv.symm (α, β.1))
              rwa [hβ_eq] at hmem
            have haDom : bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 0 ∈ f.dom :=
              f.chosenSection_subset_dom haC
            have haDom' :
                bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 0 ∈
                  (enumF (pairEquiv (pairEquiv.symm (α, β.1))).2).toMap.dom := by
              rwa [hβ_eq]
            have happly :
                f.apply (bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 0) haDom =
                  bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 2 :=
              (apply_congr_map hβ_eq.symm haDom haDom').trans
                (bernsteinFamilySeq_apply_zero_eq_two (pairEquiv.symm (α, β.1)) haDom')
            refine (f.mem_image_iff).mpr ⟨bernsteinFamilySeq (pairEquiv.symm (α, β.1)) 0,
              ⟨haC, ⟨β.1, Or.inl rfl⟩⟩, haDom, happly⟩,
            ⟨pairEquiv.symm (α, β.1), Or.inl rfl⟩⟩⟩
    have hφ : Injective φ := fun β₁ β₂ h ↦ by
      have hseq :
          bernsteinFamilySeq (pairEquiv.symm (α, β₁.1)) 2 =
            bernsteinFamilySeq (pairEquiv.symm (α, β₂.1)) 2 :=
        congrArg Subtype.val h
      have ht := (eq_of_bernsteinFamilySeq_eq hseq).1
      exact Subtype.ext (congrArg Prod.snd (pairEquiv.symm.injective ht))
    rw [← hB]
    exact Cardinal.mk_le_of_injective hφ

/-- If `f[C(f) ∩ bernsteinFamilyA α] ∩ bernsteinFamilyV` is countable for some `α`, then
`f.imageS` is countable. -/
theorem countable_imageS_of_countable_inter_bernsteinFamilyV {f : CocountableIntervalMap}
    (α : Cardinal.continuum.{0}.ord.ToType)
    (hcnt : (f.image (f.chosenSection ∩ bernsteinFamilyA α) ∩ bernsteinFamilyV).Countable) :
    f.imageS.Countable := by
  refine f.countable_imageS_of_mk_ne_continuum fun hcard ↦ ?_
  have hle : #(f.image (f.chosenSection ∩ bernsteinFamilyA α) ∩ bernsteinFamilyV :
      Set unitInterval) ≤ ℵ₀ := hcnt.le_aleph0
  rw [card_image_chosenSection_inter_bernsteinFamilyA_inter_V hcard α] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- **Existence of a pairwise disjoint family of Bernstein sets in `(0, 1)`**:
there exist `V` and `{A_α : α ∈ 𝔠}` contained in `(0, 1)` and disjoint from `ratUnitInterval`,
pairwise disjoint, each a Bernstein set in `unitInterval` and in `Set.Ioo (0 : unitInterval) 1`,
such that every `f : CocountableIntervalMap` with `#f.imageS = 𝔠` satisfies
`#(f.chosenSection ∩ A_α) = 𝔠` and `#(f.image (f.chosenSection ∩ A_α) ∩ V) = 𝔠` for all `α`. -/
theorem exists_pairwiseDisjoint_bernstein_family :
    ∃ (V : Set unitInterval) (A : Cardinal.continuum.{0}.ord.ToType → Set unitInterval),
      V ⊆ Ioo (0 : unitInterval) 1 ∧
      (∀ α, A α ⊆ Ioo (0 : unitInterval) 1) ∧
      Disjoint V ratUnitInterval ∧
      (∀ α, Disjoint (A α) ratUnitInterval) ∧
      (∀ α, Disjoint V (A α)) ∧
      Pairwise (Disjoint on A) ∧
      IsBernsteinSet V ∧
      (∀ α, IsBernsteinSet (A α)) ∧
      IsBernsteinSet (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' V) ∧
      (∀ α, IsBernsteinSet (((↑) : Ioo (0 : unitInterval) 1 → unitInterval) ⁻¹' A α)) ∧
      Dense V ∧
      (∀ α, Dense (A α)) ∧
      (∀ f : CocountableIntervalMap, #f.imageS = 𝔠 → ∀ α,
        #(f.chosenSection ∩ A α : Set unitInterval) = 𝔠 ∧
        #(f.image (f.chosenSection ∩ A α) ∩ V : Set unitInterval) = 𝔠) :=
  ⟨bernsteinFamilyV, bernsteinFamilyA,
    bernsteinFamilyV_subset_Ioo, bernsteinFamilyA_subset_Ioo,
    disjoint_bernsteinFamilyV_rat, disjoint_bernsteinFamilyA_rat,
    disjoint_bernsteinFamilyV_bernsteinFamilyA, pairwise_disjoint_bernsteinFamilyA,
    isBernsteinSet_bernsteinFamilyV, isBernsteinSet_bernsteinFamilyA,
    isBernsteinSet_Ioo_bernsteinFamilyV, isBernsteinSet_Ioo_bernsteinFamilyA,
    dense_bernsteinFamilyV, dense_bernsteinFamilyA,
    fun _ hf α ↦ ⟨card_chosenSection_inter_bernsteinFamilyA hf α,
      card_image_chosenSection_inter_bernsteinFamilyA_inter_V hf α⟩⟩

end Papers.arxiv_2303_08491
