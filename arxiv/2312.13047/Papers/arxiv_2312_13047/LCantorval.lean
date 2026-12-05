module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_13047.CantorvalOrder
public import Papers.arxiv_2312_13047.KlineMoore

import Mathlib.SetTheory.Cardinal.Continuum
import TauCeti.Topology.ConnectedComponents

/-!
# Model Cantorval and Gap Corrections (`arXiv:2312.13047`, Section 3)

This module formalizes the model Cantorval, elementary `L`/`R`-Cantorval properties,
inappropriate gap criterion, and gap correction properties/existence from Section 3 of
Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`):
1. `isCantorval_modelCantorval`: the model Cantorval is a symmetric Cantorval (lines 305--307).
2. Elementary `L`/`R`-Cantorval properties: minimum lies in an interval, negation symmetry
   $x \mapsto -x$, and interval right endpoints are never free or gap endpoints (lines 312--314).
3. `isInappropriateGap_of_isLeftOriented`: inappropriate gap criterion in left-oriented spaces
   (line 321).
4. `IsRightGapCorrection` and `IsGapCorrection` properties (homeomorphism, uniform bound,
   left-orientation preservation, and creation of a non-inappropriate gap) and existence
   (`exists_isRightGapCorrection`, `exists_isGapCorrection_of_accPt`, lines 324--337).

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, lines 305--307 (`isCantorval_modelCantorval`), 312--314 (`IsLCantorval` /
  `IsRCantorval` symmetry and endpoint facts), 321 (`isInappropriateGap_of_isLeftOriented`),
  324--337 (`IsGapCorrection` properties & existence).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Model Cantorval is a Cantorval (lines 305--307) -/

section ModelCantorvalProperty

private lemma Ioo_interval_disjoint_cantorSet {I : Set ℝ} (hI : I ∈ intervalsOf modelCantorval) :
    Ioo (sInf I) (sSup I) ∩ cantorSet = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun y ⟨hy_oo, hyC⟩ ↦ ?_
  have hI_sub : I ⊆ modelCantorval := (mem_intervalsOf_iff.mp hI).subset
  obtain ⟨_, hIcc⟩ := IsIntervalOf.eq_Icc modelCantorval_isCompact hI
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (lt_min (sub_pos.mpr hy_oo.1) (sub_pos.mpr hy_oo.2)) (show (1 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨a, b, hyab, hlen, _, hgap⟩ :=
    preCantorSet_exists_block_width (2 * k + 1) (mem_iInter.mp hyC (2 * k + 1))
  have hpow_le : (1 / 3 : ℝ) ^ (2 * k + 1) ≤ (1 / 3 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpos : 0 < b - a := hlen.symm ▸ by positivity
  have hlt : b - a < min (y - sInf I) (sSup I - y) := hlen.symm ▸ hpow_le.trans_lt hk
  have hm_Icc : a + (b - a) / 2 ∈ Icc (sInf I) (sSup I) :=
    ⟨by linarith [hyab.1, hyab.2, hlt.trans_le (min_le_left _ _)],
     by linarith [hyab.1, hyab.2, hlt.trans_le (min_le_right _ _)]⟩
  exact (mem_modelCantorval_iff.mp (hI_sub (hIcc.symm.subset hm_Icc))).2 (k + 1)
    (by simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by ring] using
      hgap ⟨by linarith, by linarith⟩)

private lemma endpoints_interval_modelCantorval_mem_cantorSet {I : Set ℝ}
    (hI : I ∈ intervalsOf modelCantorval) : sInf I ∈ cantorSet ∧ sSup I ∈ cantorSet := by
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hab, hIcc⟩ := IsIntervalOf.eq_Icc modelCantorval_isCompact hI
  have hIc := hI'.isCompact modelCantorval_isCompact
  have hsub : ∀ {e : ℝ}, e ∈ I → (∀ δ > 0, (Ioo (e - δ) (e + δ) ∩ Iᶜ).Nonempty) →
      e ∈ cantorSet := fun {e} heI hne ↦ by_contra fun heC ↦ by
    obtain ⟨k, hk⟩ := modelCantorval_mem_sdiff_cantorSet (hI'.subset heI) heC
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_cantorGapStage (2 * k + 1)) e hk
    have hIoo_sub : Ioo (e - r) (e + r) ⊆ modelCantorval := fun _ hz ↦
      odd_cantorGapStage_subset_modelCantorval k (hball (by rw [Real.ball_eq_Ioo]; exact hz))
    have hcomp := isPreconnected_Ioo.subset_connectedComponentIn
      (show e ∈ Ioo (e - r) (e + r) from ⟨by linarith, by linarith⟩) hIoo_sub
    obtain ⟨⟨x, hx, hIeq⟩, _⟩ := isIntervalOf_iff.mp hI'
    have he_comp : connectedComponentIn modelCantorval e = I :=
      (connectedComponentIn_eq (hIeq ▸ heI)).symm.trans hIeq.symm
    obtain ⟨w, hw_oo, hwI⟩ := hne r hr
    exact hwI (he_comp ▸ hcomp hw_oo)
  refine ⟨hsub (hIc.sInf_mem hI'.nonempty) fun δ hδ ↦
      ⟨sInf I - min δ 1 / 2, ⟨by linarith [min_le_left δ 1, lt_min hδ zero_lt_one],
        by linarith [lt_min hδ zero_lt_one]⟩, fun hmem ↦ by
        have h1 := (hIcc.subset hmem).1; linarith [lt_min hδ zero_lt_one]⟩,
    hsub (hIc.sSup_mem hI'.nonempty) fun δ hδ ↦
      ⟨sSup I + min δ 1 / 2, ⟨by linarith [lt_min hδ zero_lt_one],
        by linarith [min_le_left δ 1, lt_min hδ zero_lt_one]⟩, fun hmem ↦ by
        have h2 := (hIcc.subset hmem).2; linarith [lt_min hδ zero_lt_one]⟩⟩

/-- The model Cantorval `modelCantorval` is a symmetric Cantorval. -/
theorem isCantorval_modelCantorval : IsCantorval modelCantorval := by
  classical
  refine isCantorval_iff.mpr ⟨⟨0, cantorSet_subset_modelCantorval zero_mem_cantorSet⟩,
    modelCantorval_isCompact, modelCantorval_isRegularClosed, fun I hI e he ↦ ?_⟩
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hab, hIcc⟩ := IsIntervalOf.eq_Icc modelCantorval_isCompact hI
  have hfront : frontier I = {sInf I, sSup I} := by
    conv_lhs => rw [hIcc]
    rw [frontier_Icc hab.le]
  have heC : e ∈ cantorSet := by
    have hend := endpoints_interval_modelCantorval_mem_cantorSet hI
    rw [hfront] at he
    rcases he with rfl | rfl
    exacts [hend.1, hend.2]
  have hbad_cnt : (cantorSet \ trivialComponentPoints modelCantorval).Countable := by
    let bad := ⋃ I : ↥(intervalsOf modelCantorval), ({sInf I.1, sSup I.1} : Set ℝ)
    have _ := (countable_intervalsOf modelCantorval).to_subtype
    have hbad : bad.Countable :=
      countable_iUnion fun _ ↦ ((Set.finite_singleton _).insert _).countable
    refine hbad.mono fun x ⟨hxC, hxtriv⟩ ↦ ?_
    have hxM : x ∈ modelCantorval := cantorSet_subset_modelCantorval hxC
    have hnt : (connectedComponentIn modelCantorval x).Nontrivial := by
      by_contra hnot
      apply hxtriv
      rw [mem_trivialComponentPoints_iff]
      exact ⟨hxM, (Set.nontrivial_iff_ne_singleton (mem_connectedComponentIn hxM)).not_left.mp hnot⟩
    let J : ↥(intervalsOf modelCantorval) :=
      ⟨connectedComponentIn modelCantorval x,
        mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr ⟨⟨x, hxM, rfl⟩, hnt⟩)⟩
    have hxJ : x ∈ Icc (sInf J.1) (sSup J.1) :=
      (IsIntervalOf.eq_Icc modelCantorval_isCompact J.2).2 ▸ mem_connectedComponentIn hxM
    refine mem_iUnion.mpr ⟨J, ?_⟩
    rcases eq_or_lt_of_le hxJ.1 with heq | hgt
    · exact Or.inl heq.symm
    · rcases eq_or_lt_of_le hxJ.2 with heq | hlt
      · exact Or.inr heq
      · exact False.elim ((eq_empty_iff_forall_notMem.mp (Ioo_interval_disjoint_cantorSet J.2))
          x ⟨⟨hgt, hlt⟩, hxC⟩)
  have hpi_unc : Uncountable (ℕ → Bool) := by
    rw [← not_countable_iff]
    intro hcnt
    have hinj : Injective (fun S : Set ℕ ↦ fun n : ℕ ↦ decide (n ∈ S)) := fun S T h ↦ by
      ext n; simpa using congrFun h n
    have _ : Countable (Set ℕ) := hinj.countable
    exact (Cardinal.aleph0_lt_continuum.not_ge
      (Cardinal.mk_set_nat ▸ Cardinal.mk_le_aleph0))
  rw [accPt_iff_nhds]
  intro U hUe
  obtain ⟨V, hVU, hVo, heV⟩ := _root_.mem_nhds_iff.mp hUe
  let y := cantorSetHomeomorphNatToBool ⟨e, heC⟩
  have hpre_open : IsOpen (cantorSetHomeomorphNatToBool.symm ⁻¹'
      (Subtype.val ⁻¹' V : Set cantorSet)) :=
    (hVo.preimage continuous_subtype_val).preimage cantorSetHomeomorphNatToBool.symm.continuous
  have hy_mem : y ∈ cantorSetHomeomorphNatToBool.symm ⁻¹'
      (Subtype.val ⁻¹' V : Set cantorSet) := by
    simp only [mem_preimage, Homeomorph.symm_apply_apply, y]
    exact heV
  obtain ⟨J, u, hu, hJu⟩ := isOpen_pi_iff.mp hpre_open y hy_mem
  let N : ℕ := J.sup id + 1
  let g₀ : (ℕ → Bool) → cantorSet := fun w ↦
    cantorSetHomeomorphNatToBool.symm (fun k ↦ if k < N then y k else w (k - N))
  let g : (ℕ → Bool) → ℝ := fun w ↦ (g₀ w : ℝ)
  have hg_inj : Injective g := fun w₁ w₂ hw ↦ by
    have h1 := cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext hw)
    ext k
    have h2 := congrFun h1 (k + N)
    simp only [show ¬ k + N < N by omega, ↓reduceIte, Nat.add_sub_cancel] at h2
    exact h2
  have hg_mem : ∀ w : ℕ → Bool, g w ∈ cantorSet ∩ V := fun w ↦ by
    refine ⟨(g₀ w).2, ?_⟩
    have hw_pi : (fun k ↦ if k < N then y k else w (k - N)) ∈ Set.pi J u := fun i hi ↦ by
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      simp only [hiN, ↓reduceIte]
      exact (hu i hi).2
    exact hJu hw_pi
  have hnot_cnt : ¬ (range g ⊆ (cantorSet \ trivialComponentPoints modelCantorval) ∪ {e}) :=
    fun hsub ↦ by
      have hcnt_sub : (range g).Countable :=
        (hbad_cnt.union (countable_singleton e)).mono hsub
      have hcnt_dom : Countable (ℕ → Bool) := by
        have _ := hcnt_sub.to_subtype
        exact Injective.countable (f := fun w ↦ (⟨g w, mem_range_self w⟩ : ↥(range g)))
          fun _ _ h ↦ hg_inj (congrArg (Subtype.val : ↥(range g) → ℝ) h)
      exact (not_countable_iff.mpr hpi_unc) hcnt_dom
  obtain ⟨_, ⟨w, rfl⟩, hnot_bad⟩ := not_subset.mp hnot_cnt
  simp only [mem_union, Set.mem_sdiff, mem_singleton_iff, not_or] at hnot_bad
  obtain ⟨hC, hV⟩ := hg_mem w
  exact ⟨g w, ⟨hVU hV, by_contra fun hnot ↦ hnot_bad.1 ⟨hC, hnot⟩⟩, hnot_bad.2⟩

end ModelCantorvalProperty

/-! ### Elementary `L`/`R`-Cantorval properties (lines 312--314) -/

section BasicLCantorvalProperties

/-- In any $L$-Cantorval $X$, $\min X$ is the left endpoint of an $X$-interval. -/
theorem IsLCantorval.exists_interval_sInf_eq {X : Set ℝ} (hX : IsLCantorval X) :
    ∃ I ∈ intervalsOf X, sInf I = sInf X := by
  obtain ⟨hXne, hXc, hadj, _⟩ := isLCantorval_iff.mp hX
  obtain ⟨I, hI, hsInf_mem⟩ := hadj (Iio (sInf X)) (Iio_sInf_mem_gapsOf hXc hXne) bddAbove_Iio
  rw [csSup_Iio] at hsInf_mem
  have hI' := mem_intervalsOf_iff.mp hI
  exact ⟨I, hI, le_antisymm (csInf_le (hI'.isCompact hXc).bddBelow hsInf_mem)
    (csInf_le hXc.bddBelow (hI'.subset ((hI'.isCompact hXc).sInf_mem hI'.nonempty)))⟩

private lemma neg_image_compl (X : Set ℝ) :
    (fun x : ℝ ↦ -x) '' Xᶜ = ((fun x : ℝ ↦ -x) '' X)ᶜ := by
  ext z
  simp only [mem_image, mem_compl_iff]
  exact ⟨by rintro ⟨w, hw, rfl⟩ ⟨u, hu, huw⟩; exact hw ((show u = w by linarith) ▸ hu),
    fun hz ↦ ⟨-z, fun h ↦ hz ⟨-z, h, neg_neg z⟩, neg_neg z⟩⟩

private lemma neg_image_connectedComponentIn (S : Set ℝ) (x : ℝ) :
    (fun t : ℝ ↦ -t) '' connectedComponentIn S x =
      connectedComponentIn ((fun t : ℝ ↦ -t) '' S) (-x) := by
  let f : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨w, hw, rfl⟩ := hz
    have hxS := connectedComponentIn_nonempty_iff.mp ⟨w, hw⟩
    exact ((isPreconnected_connectedComponentIn (F := S) (x := x)).image f
      f.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hxS))
      (image_mono (connectedComponentIn_subset _ _)) (mem_image_of_mem f hw)
  · have hfx := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
    have hmem := ((isPreconnected_connectedComponentIn (F := f '' S) (x := f x)).image f.symm
      f.symm.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f.symm (mem_connectedComponentIn hfx))
      (by rintro _ ⟨w, hw, rfl⟩
          obtain ⟨t, ht, htw⟩ := connectedComponentIn_subset _ _ hw
          exact htw ▸ (f.symm_apply_apply t).symm ▸ ht)
      (mem_image_of_mem f.symm hz)
    exact ⟨f.symm z, by simpa [f] using hmem, f.apply_symm_apply z⟩

private lemma gapsOf_neg_image (X : Set ℝ) :
    gapsOf ((fun x : ℝ ↦ -x) '' X) = (fun G : Set ℝ ↦ (fun x : ℝ ↦ -x) '' G) '' gapsOf X := by
  ext G
  simp only [mem_gapsOf_iff, isGapOf_iff, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hxy : -y ∈ Xᶜ := fun hyX ↦ hy ⟨-y, hyX, neg_neg y⟩
    refine ⟨connectedComponentIn Xᶜ (-y), ⟨-y, hxy, rfl⟩, ?_⟩
    rw [neg_image_connectedComponentIn, neg_image_compl, neg_neg]
  · rintro ⟨G₀, ⟨x, hx, rfl⟩, rfl⟩
    have hfx : -x ∈ ((fun t : ℝ ↦ -t) '' X)ᶜ :=
      fun ⟨y, hy, hyx⟩ ↦ hx ((show y = x by linarith) ▸ hy)
    exact ⟨-x, hfx, by rw [neg_image_connectedComponentIn, neg_image_compl]⟩

private lemma intervalsOf_neg_image (X : Set ℝ) :
    intervalsOf ((fun x : ℝ ↦ -x) '' X) =
      (fun I : Set ℝ ↦ (fun x : ℝ ↦ -x) '' I) '' intervalsOf X := by
  ext I
  simp only [mem_intervalsOf_iff, isIntervalOf_iff, mem_image]
  constructor
  · rintro ⟨⟨y, ⟨x, hx, rfl⟩, rfl⟩, u, hu, v, hv, huv⟩
    rw [← neg_image_connectedComponentIn] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨connectedComponentIn X x, ⟨⟨x, hx, rfl⟩, u', hu', v', hv',
      fun h ↦ huv (by linarith)⟩, neg_image_connectedComponentIn X x⟩
  · rintro ⟨I₀, ⟨⟨x, hx, rfl⟩, u, hu, v, hv, huv⟩, rfl⟩
    refine ⟨⟨-x, ⟨x, hx, rfl⟩, neg_image_connectedComponentIn X x⟩,
      -u, mem_image_of_mem _ hu, -v, mem_image_of_mem _ hv, fun h ↦ huv (by linarith)⟩

/-- Reflection $x \mapsto -x$ maps $R$-Cantorvals onto $L$-Cantorvals and conversely. -/
theorem isLCantorval_neg_image_iff {X : Set ℝ} :
    IsLCantorval ((fun x : ℝ ↦ -x) '' X) ↔ IsRCantorval X := by
  have hneg_comp : (fun x : ℝ ↦ -x) '' ((fun x : ℝ ↦ -x) '' X) = X := by
    ext x; simp
  have hL_to_R : ∀ {S : Set ℝ}, IsLCantorval ((fun x : ℝ ↦ -x) '' S) → IsRCantorval S := by
    intro S ⟨hSne, hSc, hadj, hacc⟩
    have hSne' : S.Nonempty := by obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hSne; exact ⟨x, hx⟩
    have hSc' : IsCompact S := by
      have h_img : Neg.neg '' ((fun x : ℝ ↦ -x) '' S) = S := by ext x; simp
      exact h_img ▸ hSc.image continuous_neg
    refine ⟨hSne', hSc', fun G hG hGb ↦ ?_, fun G hG hGb δ hδ ↦ ?_⟩
    · have hG' : (fun x : ℝ ↦ -x) '' G ∈ gapsOf ((fun x : ℝ ↦ -x) '' S) :=
        (gapsOf_neg_image S).symm ▸ mem_image_of_mem _ hG
      have hG'_bdd : BddAbove ((fun x : ℝ ↦ -x) '' G) :=
        let ⟨m, hm⟩ := hGb; ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm hx)⟩
      obtain ⟨J, hJ, hsup⟩ := hadj _ hG' hG'_bdd
      rw [intervalsOf_neg_image] at hJ
      obtain ⟨I, hI, rfl⟩ := hJ
      have hsup_eq : sSup ((fun x : ℝ ↦ -x) '' G) = -sInf G := by
        rw [image_neg_eq_neg, Real.sSup_neg]
      rw [hsup_eq] at hsup
      obtain ⟨y, hyI, hy_eq⟩ := hsup
      exact ⟨I, hI, (show y = sInf G by linarith) ▸ hyI⟩
    · have hG' : (fun x : ℝ ↦ -x) '' G ∈ gapsOf ((fun x : ℝ ↦ -x) '' S) :=
        (gapsOf_neg_image S).symm ▸ mem_image_of_mem _ hG
      have hG'_bdd : BddBelow ((fun x : ℝ ↦ -x) '' G) :=
        let ⟨M, hM⟩ := hGb; ⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hM hx)⟩
      obtain ⟨⟨J, hJ, hJsub⟩, ⟨H, hH, hHsub⟩⟩ := hacc _ hG' hG'_bdd δ hδ
      have hinf_eq : sInf ((fun x : ℝ ↦ -x) '' G) = -sSup G := by
        rw [image_neg_eq_neg, Real.sInf_neg]
      rw [hinf_eq] at hJsub hHsub
      rw [intervalsOf_neg_image] at hJ
      rw [gapsOf_neg_image] at hH
      obtain ⟨I, hI, rfl⟩ := hJ
      obtain ⟨K, hK, rfl⟩ := hH
      refine ⟨⟨I, hI, fun x hx ↦ ?_⟩, ⟨K, hK, fun x hx ↦ ?_⟩⟩
      · have hmx := hJsub (mem_image_of_mem _ hx)
        exact ⟨by linarith [hmx.2], by linarith [hmx.1]⟩
      · have hmx := hHsub (mem_image_of_mem _ hx)
        exact ⟨by linarith [hmx.2], by linarith [hmx.1]⟩
  constructor
  · exact hL_to_R
  · intro ⟨hXne, hXc, hadj, hacc⟩
    refine ⟨hXne.image _, hXc.image continuous_neg, fun G hG hGb ↦ ?_, fun G hG hGb δ hδ ↦ ?_⟩
    · rw [gapsOf_neg_image] at hG
      obtain ⟨G₀, hG₀, rfl⟩ := hG
      have hG₀_bdd : BddBelow G₀ :=
        let ⟨M, hM⟩ := hGb; ⟨-M, fun x hx ↦ by linarith [hM (mem_image_of_mem _ hx)]⟩
      obtain ⟨I, hI, hinf⟩ := hadj G₀ hG₀ hG₀_bdd
      have hsup_eq : sSup ((fun x : ℝ ↦ -x) '' G₀) = -sInf G₀ := by
        rw [image_neg_eq_neg, Real.sSup_neg]
      exact ⟨(fun x : ℝ ↦ -x) '' I, (intervalsOf_neg_image X).symm ▸ mem_image_of_mem _ hI,
        hsup_eq ▸ mem_image_of_mem _ hinf⟩
    · rw [gapsOf_neg_image] at hG
      obtain ⟨G₀, hG₀, rfl⟩ := hG
      have hG₀_bdd : BddAbove G₀ :=
        let ⟨m, hm⟩ := hGb; ⟨-m, fun x hx ↦ by linarith [hm (mem_image_of_mem _ hx)]⟩
      obtain ⟨⟨I, hI, hIsub⟩, ⟨H, hH, hHsub⟩⟩ := hacc G₀ hG₀ hG₀_bdd δ hδ
      have hinf_eq : sInf ((fun x : ℝ ↦ -x) '' G₀) = -sSup G₀ := by
        rw [image_neg_eq_neg, Real.sInf_neg]
      refine ⟨⟨(fun x : ℝ ↦ -x) '' I, (intervalsOf_neg_image X).symm ▸ mem_image_of_mem _ hI, ?_⟩,
        ⟨(fun x : ℝ ↦ -x) '' H, (gapsOf_neg_image X).symm ▸ mem_image_of_mem _ hH, ?_⟩⟩
      · rintro _ ⟨x, hx, rfl⟩; have hmx := hIsub hx; rw [hinf_eq]
        exact ⟨by linarith [hmx.2], by linarith [hmx.1]⟩
      · rintro _ ⟨x, hx, rfl⟩; have hmx := hHsub hx; rw [hinf_eq]
        exact ⟨by linarith [hmx.2], by linarith [hmx.1]⟩

/-- Reflection $x \mapsto -x$ maps $L$-Cantorvals onto $R$-Cantorvals and conversely. -/
theorem isRCantorval_neg_image_iff {X : Set ℝ} :
    IsRCantorval ((fun x : ℝ ↦ -x) '' X) ↔ IsLCantorval X := by
  have himg : (fun x : ℝ ↦ -x) '' ((fun x : ℝ ↦ -x) '' X) = X := by ext x; simp
  calc
    IsRCantorval ((fun x : ℝ ↦ -x) '' X) ↔
        IsLCantorval ((fun x : ℝ ↦ -x) '' ((fun x : ℝ ↦ -x) '' X)) :=
      isLCantorval_neg_image_iff.symm
    _ ↔ IsLCantorval X := by rw [himg]

/-- In an $L$-Cantorval $X$, the right endpoint $\sup I$ of any $X$-interval $I$ is not a free
endpoint in $X$. -/
theorem IsLCantorval.not_isRealFreeEndpoint_sSup {X I : Set ℝ} (hX : IsLCantorval X)
    (hI : I ∈ intervalsOf X) : ¬ IsRealFreeEndpoint X I (sSup I) := by
  obtain ⟨_, hXc, _, hacc⟩ := isLCantorval_iff.mp hX
  rw [IsIntervalOf.isRealFreeEndpoint_sSup_iff hXc hI]
  rintro ⟨G, hG, hGb, hGinf⟩
  obtain ⟨hlt, hIcc⟩ := IsIntervalOf.eq_Icc hXc hI
  obtain ⟨J, hJ, hJsub⟩ := (hacc G hG hGb (sSup I - sInf I) (sub_pos.mpr hlt)).1
  have hJsubI : J ⊆ I := fun y hy ↦ hIcc.symm.subset
    ⟨by linarith [(hJsub hy).1, hGinf], (hJsub hy).2.le.trans hGinf.le⟩
  obtain ⟨z, hzJ⟩ := (mem_intervalsOf_iff.mp hJ).nonempty
  have hJI : J = I := by_contra fun hne ↦
    (intervalsOf_pairwiseDisjoint X hJ hI hne).notMem_of_mem_left hzJ (hJsubI hzJ)
  have hbJ : sSup I ∈ J := hJI ▸ hIcc.symm.subset (right_mem_Icc.mpr hlt.le)
  exact (hJsub hbJ).2.ne hGinf.symm

/-- In an $L$-Cantorval $X$, the right endpoint $\sup I$ of any $X$-interval $I$ cannot coincide
with an endpoint of any $X$-gap $G$. -/
theorem IsLCantorval.not_mem_endpoints_gap_sSup {X I G : Set ℝ} (hX : IsLCantorval X)
    (hI : I ∈ intervalsOf X) (hG : G ∈ gapsOf X) :
    (BddAbove G → sSup I ≠ sSup G) ∧ (BddBelow G → sSup I ≠ sInf G) := by
  obtain ⟨_, hXc, hadj, _⟩ := isLCantorval_iff.mp hX
  refine ⟨fun hGb heq ↦ ?_, fun hGb heq ↦ ?_⟩
  · obtain ⟨J, hJ, hmemJ⟩ := hadj G hG hGb
    have hI' := mem_intervalsOf_iff.mp hI
    obtain ⟨hltI, hIcc⟩ := IsIntervalOf.eq_Icc hXc hI
    have hIJ : I = J := by_contra fun hne ↦
      (intervalsOf_pairwiseDisjoint X hI hJ hne).notMem_of_mem_left
        (hIcc.symm.subset (right_mem_Icc.mpr hltI.le)) (heq ▸ hmemJ)
    obtain ⟨d, hd, hGoo⟩ :=
      (IsGapOf.bddAbove_endpoints hXc hX.1 hG hGb).2.2
    have hG_sub : Ioo (sInf I) (sSup I) ∩ G = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hy1, hy2⟩ ↦
      (mem_gapsOf_iff.mp hG).subset_compl hy2 (hI'.subset (hIcc.symm.subset ⟨hy1.1.le, hy1.2.le⟩))
    have hm : (max (sInf I) d + sSup I) / 2 ∈ Ioo (sInf I) (sSup I) ∩ G := by
      have hmax : max (sInf I) d < sSup I := max_lt hltI (heq.symm ▸ hd)
      exact ⟨⟨by linarith [le_max_left (sInf I) d], by linarith⟩,
        hGoo ⟨by linarith [le_max_right (sInf I) d, hmax], by linarith [heq]⟩⟩
    exact (eq_empty_iff_forall_notMem.mp hG_sub) _ hm
  · exact hX.not_isRealFreeEndpoint_sSup hI
      ((IsIntervalOf.isRealFreeEndpoint_sSup_iff hXc hI).mpr ⟨G, hG, hGb, heq.symm⟩)

end BasicLCantorvalProperties

/-! ### Inappropriate gap criterion (line 321) -/

section InappropriateGapCriterion

/-- If `X ⊆ ℝ` is nonempty, compact, and left-oriented, every nonempty clopen subset of `↥X`
contains a nontrivial component with a unique free endpoint, and $G$ is a bounded-above $X$-gap
whose right endpoint $b = \sup G$ forms a trivial component $\{b\}$ of $X$, then $b$ is an
accumulation point of free left endpoints of $X$-intervals. -/
lemma accPt_freeLeftEndpoints_of_isGap_right {X G : Set ℝ} (hXc : IsCompact X) (hXne : X.Nonempty)
    (hleft : IsLeftOriented X)
    (hclopen : ∀ W : Set ↥X, W.Nonempty → IsClopen W →
      ∃ x : ↥X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥X, IsFreeEndpoint (connectedComponent x) e)
    (hG : G ∈ gapsOf X) (hGb : BddAbove G)
    (htriv : connectedComponentIn X (sSup G) = {sSup G}) :
    AccPt (sSup G) (𝓟 (freeLeftEndpoints X)) := by
  set b : ℝ := sSup G
  have htriv' : connectedComponentIn X b = {b} := htriv
  obtain ⟨hbX, _, c, hc, hGoo⟩ := IsGapOf.bddAbove_endpoints hXc hXne hG hGb
  rw [accPt_iff_nhds]
  intro U hUb
  obtain ⟨V, hVU, hVo, hbV⟩ := _root_.mem_nhds_iff.mp hUb
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hVo b hbV
  have hcompl_ne : (Ioo b (b + r₀) ∩ Xᶜ).Nonempty := by_contra fun hno ↦ by
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
    have hIcc : Icc b (b + r₀ / 2) ⊆ X := fun z hz ↦ hz.1.eq_or_lt.elim
      (fun heq ↦ heq ▸ hbX) fun hlt ↦ by_contra fun hzX ↦ hno z ⟨⟨hlt, by linarith [hz.2]⟩, hzX⟩
    have hcomp :=
      isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr (by linarith)) hIcc
    rw [htriv'] at hcomp
    have hmem := hcomp (right_mem_Icc.mpr (by linarith))
    simp only [mem_singleton_iff] at hmem
    linarith
  obtain ⟨r, hr_oo, hrX⟩ := hcompl_ne
  let W : Set ↥X := Subtype.val ⁻¹' Ioo c r
  have hW_eq : W = Subtype.val ⁻¹' Icc b r := by
    ext x
    simp only [W, mem_preimage, mem_Ioo, mem_Icc]
    refine ⟨fun ⟨hcx, hxr⟩ ↦ ⟨by_contra fun hlt ↦ (mem_gapsOf_iff.mp hG).subset_compl
        (hGoo ⟨hcx, not_le.mp hlt⟩) x.2, hxr.le⟩,
      fun ⟨hbx, hxr⟩ ↦ ⟨hc.trans_le hbx, lt_of_le_of_ne hxr fun heq ↦ hrX (heq ▸ x.2)⟩⟩
  have hW_clopen : IsClopen W :=
    ⟨hW_eq ▸ isClosed_Icc.preimage continuous_subtype_val,
      isOpen_Ioo.preimage continuous_subtype_val⟩
  obtain ⟨x, hxW, hx_nt, hx_uniq⟩ := hclopen W ⟨⟨b, hbX⟩, hc, hr_oo.1⟩ hW_clopen
  let I : Set ℝ := connectedComponentIn X x.1
  have hI_mem : I ∈ intervalsOf X := by
    obtain ⟨u, hu, v, hv, huv⟩ := hx_nt
    refine mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr ⟨⟨x.1, x.2, rfl⟩,
      u.1, ?_, v.1, ?_, fun h ↦ huv (Subtype.ext h)⟩)
    · simpa [I, connectedComponentIn_eq_image x.2] using mem_image_of_mem Subtype.val hu
    · simpa [I, connectedComponentIn_eq_image x.2] using mem_image_of_mem Subtype.val hv
  have hI_eq_img : I = Subtype.val '' connectedComponent x := by
    simpa [I] using connectedComponentIn_eq_image x.2
  have hb_not_I : b ∉ I := fun hbI ↦ by
    have hbI' : b ∈ connectedComponentIn X x.1 := hbI
    have heq : I = {b} := (connectedComponentIn_eq hbI').trans htriv'
    exact (mem_intervalsOf_iff.mp hI_mem).nontrivial.ne_singleton heq
  have hI_sub_oo : I ⊆ Ioo b r := fun y hy ↦ by
    have hy' : y ∈ Subtype.val '' connectedComponent x := hI_eq_img ▸ hy
    obtain ⟨z, hz, rfl⟩ := hy'
    have hzr := hxW hz
    have hbz : b ≤ z.1 := by
      have hz' : z ∈ W := hxW hz
      rw [hW_eq] at hz'
      exact hz'.1
    exact ⟨lt_of_le_of_ne hbz fun heq ↦ hb_not_I (heq ▸ hy), hzr.2⟩
  have hI_uniq : ∃! e : ℝ, IsRealFreeEndpoint X I e := by
    obtain ⟨e₀, he₀, he₀_u⟩ := hx_uniq
    have hpre_eq : (Subtype.val ⁻¹' I : Set ↥X) = connectedComponent x := by
      ext z
      rw [mem_preimage, hI_eq_img]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
    refine ⟨e₀.1, ⟨e₀.2, by rwa [hpre_eq]⟩, fun e ⟨heX, he_free⟩ ↦ ?_⟩
    rw [hpre_eq] at he_free
    exact congrArg Subtype.val (he₀_u ⟨e, heX⟩ he_free)
  have hI_inf_free : IsRealFreeEndpoint X I (sInf I) := hleft I hI_mem hI_uniq
  have hI_c := (mem_intervalsOf_iff.mp hI_mem).isCompact hXc
  have hsInf_mem : sInf I ∈ I := hI_c.sInf_mem (mem_intervalsOf_iff.mp hI_mem).nonempty
  have hsInf_oo : sInf I ∈ Ioo b r := hI_sub_oo hsInf_mem
  refine ⟨sInf I, ⟨hVU (hball ?_), ⟨I, hI_mem, rfl, hI_inf_free⟩⟩, hsInf_oo.1.ne'⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hsInf_oo.1], by linarith [hsInf_oo.2, hr_oo.2]⟩

/-- In a compact left-oriented subset $X \subseteq \mathbb{R}$ where every nonempty clopen subset
contains a nontrivial component with a unique free endpoint, any bounded $X$-gap $(a, b)$ whose
right endpoint forms a trivial component $\{b\}$ is inappropriate. -/
theorem isInappropriateGap_of_isLeftOriented {X : Set ℝ} (hXc : IsCompact X)
    (hleft : IsLeftOriented X)
    (hclopen : ∀ W : Set ↥X, W.Nonempty → IsClopen W →
      ∃ x : ↥X, connectedComponent x ⊆ W ∧ (connectedComponent x).Nontrivial ∧
        ∃! e : ↥X, IsFreeEndpoint (connectedComponent x) e)
    {a b : ℝ} (hab : a < b) (hgap : Ioo a b ∈ gapsOf X) (htriv : connectedComponentIn X b = {b}) :
    IsInappropriateGap X a b := by
  have hbX : b ∈ X := by
    have hsub := connectedComponentIn_subset X b
    rw [htriv] at hsub
    exact hsub rfl
  refine ⟨hab, hgap, ?_⟩
  have hacc := accPt_freeLeftEndpoints_of_isGap_right hXc ⟨b, hbX⟩ hleft hclopen hgap bddAbove_Ioo
  rw [csSup_Ioo hab] at hacc
  exact hacc htriv

end InappropriateGapCriterion

/-! ### Homeomorphism invariance of free endpoints and `IsGapCorrection` properties -/

section FreeEndpointTransport

/-- Homeomorphisms preserve intrinsic subset endpoints `subEndPoints`. -/
lemma homeomorph_subEndPoints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (I : Set X) : subEndPoints (e '' I) = e '' subEndPoints I := by
  have h_inv_mem : ∀ y : ↥(e '' I), e.symm y.1 ∈ I := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, e.symm_apply_apply]
    exact hx
  let eI : ↥I ≃ₜ ↥(e '' I) :=
    { toFun := fun x ↦ ⟨e x.1, mem_image_of_mem e x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, h_inv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  rw [subEndPoints_def, subEndPoints_def, ← eI.image_endPoints, ← image_comp, ← image_comp]
  rfl

/-- Homeomorphisms preserve and reflect `IsFreeEndpoint`. -/
theorem homeomorph_isFreeEndpoint_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {I : Set X} {a : X} :
    IsFreeEndpoint (e '' I) (e a) ↔ IsFreeEndpoint I a := by
  simp only [isFreeEndpoint_iff, homeomorph_hasArcOpenComponents_iff e]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← e.image_connectedComponent] at hy
      exact ⟨x, e.injective.image_injective hy⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, e.image_connectedComponent x⟩
  · constructor
    · rintro ⟨u, ⟨p, hp, rfl⟩, v, ⟨q, hq, rfl⟩, huv⟩
      exact ⟨p, hp, q, hq, fun hpq ↦ huv (congrArg e hpq)⟩
    · rintro ⟨p, hp, q, hq, hpq⟩
      exact ⟨e p, mem_image_of_mem e hp, e q, mem_image_of_mem e hq, fun h ↦ hpq (e.injective h)⟩
  · rw [homeomorph_subEndPoints, e.injective.mem_set_image]
  · rw [← e.image_interior, e.injective.mem_set_image]

/-- A homeomorphism `e : ↥X ≃ₜ ↥Y` induced by `f : ℝ → ℝ` preserves and reflects
`IsRealFreeEndpoint`. -/
theorem isRealFreeEndpoint_of_homeomorph_iff {X Y : Set ℝ} {f : ℝ → ℝ}
    (e : ↥X ≃ₜ ↥Y) (he : ∀ x : ↥X, (e x : ℝ) = f x.1) {I : Set ℝ} (hIX : I ⊆ X)
    {a : ℝ} (haX : a ∈ X) :
    IsRealFreeEndpoint Y (f '' I) (f a) ↔ IsRealFreeEndpoint X I a := by
  have hpre_eq : e '' (Subtype.val ⁻¹' I : Set ↥X) = Subtype.val ⁻¹' (f '' I) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_image, mem_preimage, he]
    constructor
    · rintro ⟨w, hw, hwx⟩
      have hwx' := congrArg (Subtype.val : ↥Y → ℝ) hwx
      rw [he, he] at hwx'
      exact ⟨w.1, hw, hwx'⟩
    · rintro ⟨u, huI, hua⟩
      exact ⟨⟨u, hIX huI⟩, huI, Subtype.ext (by rw [he, he, hua])⟩
  have hfaY : f a ∈ Y := he ⟨a, haX⟩ ▸ (e ⟨a, haX⟩).2
  have hpt : e ⟨a, haX⟩ = ⟨f a, hfaY⟩ := Subtype.ext (he ⟨a, haX⟩)
  constructor
  · rintro ⟨_, hfree⟩
    have hfree' : IsFreeEndpoint (e '' (Subtype.val ⁻¹' I : Set ↥X)) (e ⟨a, haX⟩) := by
      rwa [hpre_eq, hpt]
    exact ⟨haX, (homeomorph_isFreeEndpoint_iff e).mp hfree'⟩
  · rintro ⟨_, hfree⟩
    refine ⟨hfaY, ?_⟩
    have hfree' := (homeomorph_isFreeEndpoint_iff e).mpr hfree
    rwa [hpre_eq, hpt] at hfree'

end FreeEndpointTransport

section GapCorrectionProperties

/-- Right-half gap correction predicate generalizing `IsGapCorrection` from bounded gaps `(a, b)`
to arbitrary left-empty open intervals `(a, b) ⊆ Xᶜ` with `b ∈ X` and
`AccPt b (𝓟 (freeLeftEndpoints X))` (covering both bounded inappropriate gaps and the leftmost
gap `(-∞, min X)`). -/
def IsRightGapCorrection (X : Set ℝ) (a b ε : ℝ) (f : ℝ → ℝ) (V : ℕ → Set ℝ) : Prop :=
  IsCompact X ∧ a < b ∧ Ioo a b ⊆ Xᶜ ∧ b ∈ X ∧ AccPt b (𝓟 (freeLeftEndpoints X)) ∧ 0 < ε ∧
    (∀ k : ℕ, IsSegmentLike X (V k)) ∧
    (∃ η : ℝ, 0 < η ∧ η < min (b - a) ε ∧ (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η)) ∧
    (∀ k : ℕ, sSup (V (k + 1)) < sInf (V k)) ∧
    (∀ k : ℕ, 0 < k → ∀ x ∈ V k, f x = x - (sSup (V k) + sInf (V k) - 2 * b)) ∧
    (∀ x ∈ X \ ⋃ k > 0, V k, f x = x)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsRightGapCorrection`. -/
lemma isRightGapCorrection_def (X : Set ℝ) (a b ε : ℝ) (f : ℝ → ℝ) (V : ℕ → Set ℝ) :
    IsRightGapCorrection X a b ε f V =
      (IsCompact X ∧ a < b ∧ Ioo a b ⊆ Xᶜ ∧ b ∈ X ∧ AccPt b (𝓟 (freeLeftEndpoints X)) ∧ 0 < ε ∧
        (∀ k : ℕ, IsSegmentLike X (V k)) ∧
        (∃ η : ℝ, 0 < η ∧ η < min (b - a) ε ∧ (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η)) ∧
        (∀ k : ℕ, sSup (V (k + 1)) < sInf (V k)) ∧
        (∀ k : ℕ, 0 < k → ∀ x ∈ V k, f x = x - (sSup (V k) + sInf (V k) - 2 * b)) ∧
        (∀ x ∈ X \ ⋃ k > 0, V k, f x = x)) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsRightGapCorrection`. -/
@[simp, grind =]
lemma isRightGapCorrection_iff {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ} :
    IsRightGapCorrection X a b ε f V ↔
      IsCompact X ∧ a < b ∧ Ioo a b ⊆ Xᶜ ∧ b ∈ X ∧ AccPt b (𝓟 (freeLeftEndpoints X)) ∧ 0 < ε ∧
        (∀ k : ℕ, IsSegmentLike X (V k)) ∧
        (∃ η : ℝ, 0 < η ∧ η < min (b - a) ε ∧ (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η)) ∧
        (∀ k : ℕ, sSup (V (k + 1)) < sInf (V k)) ∧
        (∀ k : ℕ, 0 < k → ∀ x ∈ V k, f x = x - (sSup (V k) + sInf (V k) - 2 * b)) ∧
        (∀ x ∈ X \ ⋃ k > 0, V k, f x = x) := Iff.rfl

/-- Every `IsGapCorrection` is an `IsRightGapCorrection`. -/
lemma IsGapCorrection.to_isRightGapCorrection {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) : IsRightGapCorrection X a b ε f V := by
  obtain ⟨hXc, ⟨hab, hgap, hacc⟩, hε, hseg, hη, hdec, hfV, hfOff⟩ :=
    isGapCorrection_iff.mp hcorr
  have hXne : X.Nonempty :=
    (isSegmentLike_iff.mp (hseg 0)).1.mono (isSegmentLike_iff.mp (hseg 0)).2.1
  have hbX : b ∈ X := by
    simpa [csSup_Ioo hab] using (IsGapOf.bddAbove_endpoints hXc hXne hgap bddAbove_Ioo).1
  exact ⟨hXc, hab, (mem_gapsOf_iff.mp hgap).subset_compl, hbX, hacc, hε, hseg, hη, hdec, hfV, hfOff⟩

/-- Compactness, endpoint membership, strict monotonicity, and pairwise disjointness of the blocks
`V k` of an `IsRightGapCorrection`. -/
lemma IsRightGapCorrection.bdd_blocks {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) :
    (∀ k : ℕ, IsCompact (V k) ∧ sInf (V k) ∈ V k ∧ sSup (V k) ∈ V k ∧ sInf (V k) ≤ sSup (V k)) ∧
    (∀ {i j : ℕ}, i < j → sSup (V j) < sInf (V i)) ∧
    (∀ {i j : ℕ}, i ≠ j → Disjoint (V i) (V j)) := by
  obtain ⟨hXc, _, _, _, _, _, hseg, _, hdec, _, _⟩ := isRightGapCorrection_iff.mp hcorr
  have _ : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
  have hcomp : ∀ k : ℕ, IsCompact (V k) ∧ sInf (V k) ∈ V k ∧ sSup (V k) ∈ V k ∧
      sInf (V k) ≤ sSup (V k) := fun k ↦ by
    obtain ⟨hne, hsub, hclopen, _, _⟩ := isSegmentLike_iff.mp (hseg k)
    have himg : Subtype.val '' (Subtype.val ⁻¹' V k : Set ↥X) = V k := by
      ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
    have hVc : IsCompact (V k) := himg ▸ (hclopen.isClosed.isCompact.image continuous_subtype_val)
    exact ⟨hVc, hVc.sInf_mem hne, hVc.sSup_mem hne, csInf_le hVc.bddBelow (hVc.sSup_mem hne)⟩
  have hlt_step : ∀ m n : ℕ, sSup (V (m + n + 1)) < sInf (V m) := by
    intro m n
    induction n with
    | zero => exact hdec m
    | succ n ih =>
      have h1 : sSup (V ((m + n + 1) + 1)) < sInf (V (m + n + 1)) := hdec (m + n + 1)
      have h2 : sInf (V (m + n + 1)) ≤ sSup (V (m + n + 1)) := (hcomp (m + n + 1)).2.2.2
      simpa [add_assoc, add_left_comm, add_comm] using lt_of_lt_of_le h1 (le_trans h2 ih.le)
  have hlt : ∀ {i j : ℕ}, i < j → sSup (V j) < sInf (V i) := fun {i j} hij ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
    simpa [add_assoc] using hlt_step i n
  have hdisj : ∀ {i j : ℕ}, i ≠ j → Disjoint (V i) (V j) := fun {i j} hne ↦
    disjoint_left.mpr fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact (hlt hij).not_ge
          ((csInf_le (hcomp i).1.bddBelow hxi).trans (le_csSup (hcomp j).1.bddAbove hxj))
      · exact (hlt hji).not_ge
          ((csInf_le (hcomp j).1.bddBelow hxj).trans (le_csSup (hcomp i).1.bddAbove hxi))
  exact ⟨hcomp, hlt, hdisj⟩

/-- Uniform shift bounds `0 ≤ x - f x < 2 * ε` on `X` for any `IsRightGapCorrection`. -/
theorem IsRightGapCorrection.bounds {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) :
    ∀ x ∈ X, 0 ≤ x - f x ∧ x - f x < 2 * ε := by
  obtain ⟨_, _, _, _, _, hε, _, ⟨η, hη0, hη_lt, hUnion⟩, _, hfV, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  have hcomp := hcorr.bdd_blocks.1
  intro x hxX
  by_cases hxU : x ∈ ⋃ k > 0, V k
  · simp only [mem_iUnion, exists_prop] at hxU
    obtain ⟨k, hk0, hxVk⟩ := hxU
    have hVk_sub : V k ⊆ X ∩ Ioo b (b + η) := hUnion ▸ subset_iUnion V k
    have ha_mem := hVk_sub (hcomp k).2.1
    have hb_mem := hVk_sub (hcomp k).2.2.1
    have hηε : η < ε := hη_lt.trans_le (min_le_right _ _)
    rw [hfV k hk0 x hxVk]
    refine ⟨by linarith [ha_mem.2.1, hb_mem.2.1], ?_⟩
    linarith [ha_mem.2.2, hb_mem.2.2, hηε]
  · rw [hfOff x ⟨hxX, hxU⟩, sub_self]
    exact ⟨le_rfl, mul_pos two_pos hε⟩

/-- For any $\varepsilon$-correction `f` of `(a, b)` on `X` and any `x ∈ X`,
`0 ≤ x - f x < 2 * ε`. -/
theorem IsGapCorrection.bounds {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) :
    ∀ x ∈ X, 0 ≤ x - f x ∧ x - f x < 2 * ε :=
  hcorr.to_isRightGapCorrection.bounds

/-- For every $\delta > 0$, some correction block $V_{k_0}$ has $\inf V_{k_0} < b + \delta$. -/
lemma IsRightGapCorrection.exists_mem_V_near_right {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, sInf (V k₀) < b + δ := by
  obtain ⟨_, hab, hcompl, _, hacc, _, _, ⟨η, hη0, _, hUnion⟩, _, _, _⟩ :=
    isRightGapCorrection_iff.mp hcorr
  have hcomp := hcorr.bdd_blocks.1
  obtain ⟨e, ⟨he_oo, he_free⟩, heb⟩ := (accPt_iff_nhds.mp hacc)
    (Ioo (max a (b - min η δ)) (b + min η δ))
    (isOpen_Ioo.mem_nhds ⟨max_lt hab (by linarith [lt_min hη0 hδ]),
      by linarith [lt_min hη0 hδ]⟩)
  obtain ⟨I, hI, rfl, hIfree⟩ := mem_freeLeftEndpoints_iff.mp he_free
  have heX : sInf I ∈ X := hIfree.1
  have hbe : b < sInf I := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · exact heb rfl
    · exact hcompl ⟨(lt_of_le_of_lt (le_max_left _ _) he_oo.1), hlt⟩ heX
  have he_U : sInf I ∈ ⋃ k : ℕ, V k := hUnion ▸
    ⟨heX, hbe, he_oo.2.trans_le (by linarith [min_le_left η δ])⟩
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp he_U
  exact ⟨k₀, (csInf_le (hcomp k₀).1.bddBelow hk₀).trans_lt
    (he_oo.2.trans_le (by linarith [min_le_right η δ]))⟩

/-- Continuity on `X` of any `IsRightGapCorrection`. -/
theorem IsRightGapCorrection.continuousOn {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) : ContinuousOn f X := by
  obtain ⟨hXc, _, _, _, _, _, hseg, ⟨η, hη0, _, hUnion⟩, _, hfV, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, hdec_lt, hdisj⟩ := hcorr.bdd_blocks
  have hf_piece : ∀ x ∈ X, ContinuousWithinAt f X x := fun x hxX ↦ by
    by_cases hxU : x ∈ ⋃ k > 0, V k
    · simp only [mem_iUnion, exists_prop] at hxU
      obtain ⟨k, hk0, hxVk⟩ := hxU
      have hopen : IsOpen (Subtype.val ⁻¹' V k : Set ↥X) :=
        (isSegmentLike_iff.mp (hseg k)).2.2.1.isOpen
      obtain ⟨U, hUo, hUV⟩ := isOpen_induced_iff.mp hopen
      have hxU' : x ∈ U := by
        change (⟨x, hxX⟩ : ↥X) ∈ Subtype.val ⁻¹' U
        rw [hUV]
        exact hxVk
      have hsub : U ∩ X ⊆ V k := fun y ⟨hyU, hyX⟩ ↦ by
        change (⟨y, hyX⟩ : ↥X) ∈ Subtype.val ⁻¹' V k
        rw [← hUV]
        exact hyU
      have hcont : ContinuousOn (fun y : ℝ ↦ y - (sSup (V k) + sInf (V k) - 2 * b)) X :=
        (continuous_id.sub continuous_const).continuousOn
      refine (hcont x hxX).congr_of_eventuallyEq ?_ (hfV k hk0 x hxVk)
      exact Filter.eventually_of_mem (inter_mem_nhdsWithin X (hUo.mem_nhds hxU'))
        fun y hy ↦ hfV k hk0 y (hsub ⟨hy.2, hy.1⟩)
    · by_cases hxb : x = b
      · rw [Metric.continuousWithinAt_iff]
        intro r hr
        obtain ⟨k₀, hk₀⟩ := hcorr.exists_mem_V_near_right hr
        have hsInf_gt : b < sInf (V k₀) :=
          ((hUnion ▸ subset_iUnion V k₀) (hcomp k₀).2.1).2.1
        let δ := min r (sInf (V k₀) - b)
        refine ⟨δ, lt_min hr (sub_pos.mpr hsInf_gt), fun y hyX hy_dist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hy_dist ⊢
        rw [hxb] at hxX hxU hy_dist ⊢
        rw [hfOff b ⟨hxX, hxU⟩]
        by_cases hyU : y ∈ ⋃ k > 0, V k
        · simp only [mem_iUnion, exists_prop] at hyU
          obtain ⟨k, hk0_pos, hyVk⟩ := hyU
          have hk_gt : k₀ < k := by_contra fun hle ↦ by
            have hle' : sInf (V k₀) ≤ sInf (V k) := by
              rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
              · exact le_rfl
              · exact le_trans (hcomp k₀).2.2.2 (hdec_lt hlt).le
            have hy_lt : y < sInf (V k₀) := by
              linarith [hy_dist.2, min_le_right r (sInf (V k₀) - b)]
            exact hy_lt.not_ge (hle'.trans (csInf_le (hcomp k).1.bddBelow hyVk))
          have hVk_sub : V k ⊆ X ∩ Ioo b (b + η) := hUnion ▸ subset_iUnion V k
          have ha_gt : b < sInf (V k) := (hVk_sub (hcomp k).2.1).2.1
          have hb_lt : sSup (V k) < b + r := (hdec_lt hk_gt).trans hk₀
          rw [hfV k hk0_pos y hyVk]
          have hy_ge : sInf (V k) ≤ y := csInf_le (hcomp k).1.bddBelow hyVk
          have hy_le : y ≤ sSup (V k) := le_csSup (hcomp k).1.bddAbove hyVk
          exact ⟨by linarith, by linarith⟩
        · rw [hfOff y ⟨hyX, hyU⟩]
          exact ⟨by linarith [hy_dist.1, min_le_left r (sInf (V k₀) - b)],
            by linarith [hy_dist.2, min_le_left r (sInf (V k₀) - b)]⟩
      · rcases lt_or_gt_of_ne hxb with hlt | hgt
        · refine (continuousWithinAt_id (s := X) (x := x)).congr_of_eventuallyEq ?_
            (hfOff x ⟨hxX, hxU⟩)
          refine Filter.eventually_of_mem (inter_mem_nhdsWithin X (isOpen_Iio.mem_nhds hlt))
            fun y ⟨hyX, hy_lt⟩ ↦ hfOff y ⟨hyX, fun hyU ↦ ?_⟩
          simp only [mem_iUnion, exists_prop] at hyU
          obtain ⟨k, _, hyVk⟩ := hyU
          have hy_oo := (hUnion ▸ subset_iUnion V k) hyVk
          exact (show y < b from hy_lt).not_gt hy_oo.2.1
        · by_cases hxV0 : x ∈ V 0
          · have hopen : IsOpen (Subtype.val ⁻¹' V 0 : Set ↥X) :=
              (isSegmentLike_iff.mp (hseg 0)).2.2.1.isOpen
            obtain ⟨U, hUo, hUV⟩ := isOpen_induced_iff.mp hopen
            have hxU' : x ∈ U := by
              change (⟨x, hxX⟩ : ↥X) ∈ Subtype.val ⁻¹' U
              rw [hUV]
              exact hxV0
            have hsub : U ∩ X ⊆ V 0 := fun y ⟨hyU, hyX⟩ ↦ by
              change (⟨y, hyX⟩ : ↥X) ∈ Subtype.val ⁻¹' V 0
              rw [← hUV]
              exact hyU
            refine (continuousWithinAt_id (s := X) (x := x)).congr_of_eventuallyEq ?_
              (hfOff x ⟨hxX, hxU⟩)
            refine Filter.eventually_of_mem (inter_mem_nhdsWithin X (hUo.mem_nhds hxU'))
              fun y ⟨hyX, hyU⟩ ↦ hfOff y ⟨hyX, fun hyU' ↦ ?_⟩
            simp only [mem_iUnion, exists_prop] at hyU'
            obtain ⟨k, hk0, hyVk⟩ := hyU'
            exact (hdisj (i := 0) (j := k) hk0.ne).notMem_of_mem_left (hsub ⟨hyU, hyX⟩) hyVk
          · have hx_ge : b + η ≤ x := by_contra fun hlt ↦ by
              have hx_mem : x ∈ ⋃ k : ℕ, V k := hUnion ▸ ⟨hxX, hgt, not_le.mp hlt⟩
              obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_mem
              rcases Nat.eq_zero_or_pos k with rfl | hk0
              · exact hxV0 hxk
              · exact hxU (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk0, hxk⟩⟩)
            have hsSup1_lt : sSup (V 1) < x := by
              have hs0 := ((hUnion ▸ subset_iUnion V 0) (hcomp 0).2.1).2.2
              exact (hdec_lt zero_lt_one).trans (hs0.trans_le hx_ge)
            refine (continuousWithinAt_id (s := X) (x := x)).congr_of_eventuallyEq ?_
              (hfOff x ⟨hxX, hxU⟩)
            refine Filter.eventually_of_mem (inter_mem_nhdsWithin X (isOpen_Ioi.mem_nhds hsSup1_lt))
              fun y ⟨hyX, hy_gt⟩ ↦ hfOff y ⟨hyX, fun hyU ↦ ?_⟩
            simp only [mem_iUnion, exists_prop] at hyU
            obtain ⟨k, hk0, hyVk⟩ := hyU
            have hy_le : y ≤ sSup (V 1) := (le_csSup (hcomp k).1.bddAbove hyVk).trans <| by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with rfl | h1k
              · exact le_rfl
              · exact (hcomp 1).2.2.2.trans' (hdec_lt h1k).le
            exact (show sSup (V 1) < y from hy_gt).not_ge hy_le
  exact hf_piece

/-- Any gap correction `f` is continuous on `X`. -/
theorem IsGapCorrection.continuousOn {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) : ContinuousOn f X :=
  hcorr.to_isRightGapCorrection.continuousOn

/-- Injectivity on `X` of any `IsRightGapCorrection`. -/
theorem IsRightGapCorrection.injOn {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) : InjOn f X := by
  obtain ⟨_, hab, hcompl, _, _, _, _, ⟨η, hη0, hη_lt, hUnion⟩, _, hfV, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, hdec_lt, _⟩ := hcorr.bdd_blocks
  have hηba : η < b - a := hη_lt.trans_le (min_le_left _ _)
  have hf_Ioo : ∀ {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ V k),
      f x ∈ Icc (2 * b - sSup (V k)) (2 * b - sInf (V k)) ∧ f x ∈ Ioo a b := fun {k} hk {x} hx ↦ by
    have ha_mem := (hUnion ▸ subset_iUnion V k) (hcomp k).2.1
    have hb_mem := (hUnion ▸ subset_iUnion V k) (hcomp k).2.2.1
    rw [hfV k hk x hx]
    have hx_le : x ≤ sSup (V k) := le_csSup (hcomp k).1.bddAbove hx
    have hx_ge : sInf (V k) ≤ x := csInf_le (hcomp k).1.bddBelow hx
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hb_mem.2.2, hηba], by linarith [ha_mem.2.1]⟩⟩
  intro x hxX y hyX hxy
  by_cases hxU : x ∈ ⋃ k > 0, V k <;> by_cases hyU : y ∈ ⋃ k > 0, V k
  · simp only [mem_iUnion, exists_prop] at hxU hyU
    obtain ⟨j, hj0, hxVj⟩ := hxU
    obtain ⟨k, hk0, hyVk⟩ := hyU
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hfx := (hf_Ioo hj0 hxVj).1
      have hfy := (hf_Ioo hk0 hyVk).1
      linarith [hfx.1, hfx.2, hfy.1, hfy.2, hdec_lt hjk]
    · rw [hfV j hj0 x hxVj, hfV j hj0 y hyVk] at hxy
      linarith
    · have hfx := (hf_Ioo hj0 hxVj).1
      have hfy := (hf_Ioo hk0 hyVk).1
      linarith [hfx.1, hfx.2, hfy.1, hfy.2, hdec_lt hkj]
  · simp only [mem_iUnion, exists_prop] at hxU
    obtain ⟨j, hj0, hxVj⟩ := hxU
    have hfx := (hf_Ioo hj0 hxVj).2
    rw [hfOff y ⟨hyX, hyU⟩] at hxy
    exact absurd (hxy ▸ hfx) fun hy_oo ↦ hcompl hy_oo hyX
  · simp only [mem_iUnion, exists_prop] at hyU
    obtain ⟨k, hk0, hyVk⟩ := hyU
    have hfy := (hf_Ioo hk0 hyVk).2
    rw [hfOff x ⟨hxX, hxU⟩] at hxy
    exact absurd (hxy.symm ▸ hfy) fun hx_oo ↦ hcompl hx_oo hxX
  · rwa [hfOff x ⟨hxX, hxU⟩, hfOff y ⟨hyX, hyU⟩] at hxy

/-- Any gap correction `f` is injective on `X`. -/
theorem IsGapCorrection.injOn {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) : InjOn f X :=
  hcorr.to_isRightGapCorrection.injOn

/-- Homeomorphism `↥X ≃ₜ ↥(f '' X)` induced by any `IsRightGapCorrection`. -/
noncomputable def IsRightGapCorrection.homeomorph {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) : ↥X ≃ₜ ↥(f '' X) :=
  let hXc := (isRightGapCorrection_iff.mp hcorr).1
  let _ : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
  let g : ↥X → ↥(f '' X) := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
  have hg_cont : Continuous g :=
    (hcorr.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  have hg_bij : Bijective g := ⟨fun x y h ↦ Subtype.ext
      (hcorr.injOn x.2 y.2 (congrArg (Subtype.val : ↥(f '' X) → ℝ) h)),
    fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)

lemma IsRightGapCorrection.homeomorph_apply {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) (x : ↥X) :
    (hcorr.homeomorph x : ℝ) = f x.1 := rfl

/-- Any gap correction `f` induces a homeomorphism `↥X ≃ₜ ↥(f '' X)`. -/
noncomputable def IsGapCorrection.homeomorph {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) : ↥X ≃ₜ ↥(f '' X) :=
  hcorr.to_isRightGapCorrection.homeomorph

@[simp]
lemma IsGapCorrection.homeomorph_apply {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) (x : ↥X) : (hcorr.homeomorph x : ℝ) = f x.1 := rfl

private lemma isPreconnected_preimage_subtype {X I : Set ℝ} (hI_conn : IsPreconnected I)
    (hI_sub : I ⊆ X) : IsPreconnected (Subtype.val ⁻¹' I : Set ↥X) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
  have himg : Subtype.val '' (Subtype.val ⁻¹' I : Set ↥X) = I := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hI_sub hx, hx⟩⟩
  rwa [himg]

/-- On every preconnected subset of `X`, an `IsRightGapCorrection` acts as a translation
`x ↦ x - c`. -/
lemma IsRightGapCorrection.eq_sub_const_on_connectedComponentIn {X : Set ℝ} {a b ε : ℝ}
    {f : ℝ → ℝ} {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) {I : Set ℝ}
    (hI_conn : IsPreconnected I) (hI_sub : I ⊆ X) :
    ∃ c : ℝ, ∀ x ∈ I, f x = x - c := by
  obtain ⟨_, _, _, _, _, _, hseg, _, _, hfV, hfOff⟩ := isRightGapCorrection_iff.mp hcorr
  by_cases hex : ∃ k : ℕ, 0 < k ∧ (I ∩ V k).Nonempty
  · obtain ⟨k, hk0, x₀, hx₀I, hx₀Vk⟩ := hex
    have hclopen : IsClopen (Subtype.val ⁻¹' V k : Set ↥X) :=
      (isSegmentLike_iff.mp (hseg k)).2.2.1
    have hI_pre_conn := isPreconnected_preimage_subtype hI_conn hI_sub
    have hI_sub_Vk : (Subtype.val ⁻¹' I : Set ↥X) ⊆ Subtype.val ⁻¹' V k :=
      (disjoint_or_subset_of_isClopen hI_pre_conn hclopen).resolve_left fun hdisj ↦
        disjoint_left.mp hdisj (show (⟨x₀, hI_sub hx₀I⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hx₀I) hx₀Vk
    refine ⟨sSup (V k) + sInf (V k) - 2 * b, fun x hxI ↦ ?_⟩
    exact hfV k hk0 x (hI_sub_Vk (show (⟨x, hI_sub hxI⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hxI))
  · refine ⟨0, fun x hxI ↦ ?_⟩
    rw [sub_zero]
    refine hfOff x ⟨hI_sub hxI, fun hxU ↦ ?_⟩
    simp only [mem_iUnion, exists_prop] at hxU
    obtain ⟨k, hk0, hxVk⟩ := hxU
    exact hex ⟨k, hk0, x, hxI, hxVk⟩

/-- On every connected component of `X`, a gap correction `f` acts as a translation `x ↦ x - c`. -/
lemma IsGapCorrection.eq_sub_const_on_connectedComponentIn {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsGapCorrection X a b ε f V) {I : Set ℝ}
    (hI_conn : IsPreconnected I) (hI_sub : I ⊆ X) :
    ∃ c : ℝ, ∀ x ∈ I, f x = x - c :=
  hcorr.to_isRightGapCorrection.eq_sub_const_on_connectedComponentIn hI_conn hI_sub

/-- Left-orientation preservation for any `IsRightGapCorrection`. -/
theorem IsRightGapCorrection.isLeftOriented {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsRightGapCorrection X a b ε f V) (hleft : IsLeftOriented X) :
    IsLeftOriented (f '' X) := by
  intro J hJ hJ_uniq
  let e := hcorr.homeomorph
  have hXc := (isRightGapCorrection_iff.mp hcorr).1
  have hfXc : IsCompact (f '' X) := hXc.image_of_continuousOn hcorr.continuousOn
  have hJ' := mem_intervalsOf_iff.mp hJ
  obtain ⟨⟨y₀, hy₀, hJ_eq⟩, _⟩ := isIntervalOf_iff.mp hJ'
  obtain ⟨x₀, hx₀, rfl⟩ := hy₀
  let I : Set ℝ := connectedComponentIn X x₀
  have hI_conn : IsPreconnected I := isPreconnected_connectedComponentIn
  have hI_sub : I ⊆ X := connectedComponentIn_subset X x₀
  have hJ_img : f '' I = J := by
    have hpre_I : (Subtype.val ⁻¹' I : Set ↥X) = connectedComponent ⟨x₀, hx₀⟩ := by
      ext z; simp [I, connectedComponentIn_eq_image hx₀]
    have he0 : e ⟨x₀, hx₀⟩ = ⟨f x₀, mem_image_of_mem f hx₀⟩ := Subtype.ext rfl
    have hpre_J : (Subtype.val ⁻¹' J : Set ↥(f '' X)) =
        connectedComponent (e ⟨x₀, hx₀⟩) := by
      ext w
      have hfx : f x₀ ∈ f '' X := mem_image_of_mem f hx₀
      rw [mem_preimage, hJ_eq, connectedComponentIn_eq_image hfx, he0]
      exact ⟨fun ⟨z, hz, hzw⟩ ↦ Subtype.ext hzw ▸ hz, fun hw ↦ ⟨w, hw, rfl⟩⟩
    ext y
    constructor
    · rintro ⟨x, hxI, rfl⟩
      have hx' : (⟨x, hI_sub hxI⟩ : ↥X) ∈ connectedComponent ⟨x₀, hx₀⟩ := by
        rw [← hpre_I]; exact hxI
      have hy' : e ⟨x, hI_sub hxI⟩ ∈ connectedComponent (e ⟨x₀, hx₀⟩) := by
        rw [← e.image_connectedComponent]; exact mem_image_of_mem e hx'
      rw [← hpre_J] at hy'
      exact hy'
    · intro hyJ
      have hy' : (⟨y, hJ'.subset hyJ⟩ : ↥(f '' X)) ∈ connectedComponent (e ⟨x₀, hx₀⟩) := by
        rw [← hpre_J]; exact hyJ
      rw [← e.image_connectedComponent] at hy'
      obtain ⟨z, hz, hzy⟩ := hy'
      rw [← hpre_I] at hz
      exact ⟨z.1, hz, congrArg (Subtype.val : ↥(f '' X) → ℝ) hzy⟩
  have hI_mem : I ∈ intervalsOf X := by
    obtain ⟨u, hu, v, hv, huv⟩ := hJ'.nontrivial
    obtain ⟨u', hu', rfl⟩ := hJ_img ▸ hu
    obtain ⟨v', hv', rfl⟩ := hJ_img ▸ hv
    exact mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr
      ⟨⟨x₀, hx₀, rfl⟩, u', hu', v', hv', fun h ↦ huv (congrArg f h)⟩)
  obtain ⟨c, hc⟩ := hcorr.eq_sub_const_on_connectedComponentIn hI_conn hI_sub
  obtain ⟨hltI, hIcc⟩ := IsIntervalOf.eq_Icc hXc hI_mem
  have haI : sInf I ∈ I := hIcc.symm.subset (left_mem_Icc.mpr hltI.le)
  have hbI : sSup I ∈ I := hIcc.symm.subset (right_mem_Icc.mpr hltI.le)
  have hJ_sInf : sInf J = f (sInf I) := by
    refine le_antisymm (csInf_le (hJ'.isCompact hfXc).bddBelow (hJ_img ▸ mem_image_of_mem f haI))
      (hJ_img ▸ le_csInf ((mem_intervalsOf_iff.mp hI_mem).nonempty.image f) ?_)
    rintro _ ⟨x, hxI, rfl⟩
    rw [hc x hxI, hc (sInf I) haI]
    exact sub_le_sub_right (csInf_le ((mem_intervalsOf_iff.mp hI_mem).isCompact hXc).bddBelow hxI) c
  have hI_uniq : ∃! a : ℝ, IsRealFreeEndpoint X I a := by
    obtain ⟨z₀, hz₀, hz₀_u⟩ := hJ_uniq
    have hz₀_J : z₀ ∈ J := by
      obtain ⟨hltJ, hJcc⟩ := IsIntervalOf.eq_Icc hfXc hJ
      rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hfXc hJ z₀).mp hz₀ with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hJcc.symm.subset (left_mem_Icc.mpr hltJ.le)
      · exact hJcc.symm.subset (right_mem_Icc.mpr hltJ.le)
    obtain ⟨a₀, ha₀I, rfl⟩ := hJ_img ▸ hz₀_J
    refine ⟨a₀, (isRealFreeEndpoint_of_homeomorph_iff e (hcorr.homeomorph_apply) hI_sub
      (hI_sub ha₀I)).mp (hJ_img ▸ hz₀), fun a₁ ha₁ ↦ ?_⟩
    have ha₁_I : a₁ ∈ I := by
      rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hXc hI_mem a₁).mp ha₁ with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [haI, hbI]
    have hfa₁ := (isRealFreeEndpoint_of_homeomorph_iff e (hcorr.homeomorph_apply) hI_sub
      (hI_sub ha₁_I)).mpr ha₁
    exact hcorr.injOn (hI_sub ha₁_I) (hI_sub ha₀I) (hz₀_u (f a₁) (hJ_img ▸ hfa₁))
  rw [hJ_sInf, ← hJ_img]
  exact (isRealFreeEndpoint_of_homeomorph_iff e (hcorr.homeomorph_apply) hI_sub
    (hI_sub haI)).mpr (hleft I hI_mem hI_uniq)

/-- Any gap correction of a left-oriented compact set `X` yields a left-oriented image `f '' X`. -/
theorem IsGapCorrection.isLeftOriented {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) (hleft : IsLeftOriented X) :
    IsLeftOriented (f '' X) :=
  hcorr.to_isRightGapCorrection.isLeftOriented hleft

/-- Under an `IsRightGapCorrection`, `(b, min V₀)` is an `f[X]`-gap and is not inappropriate. -/
theorem IsRightGapCorrection.not_isInappropriateGap {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ}
    {V : ℕ → Set ℝ} (hcorr : IsRightGapCorrection X a b ε f V) :
    b < sInf (V 0) ∧ Ioo b (sInf (V 0)) ∈ gapsOf (f '' X) ∧
      ¬ IsInappropriateGap (f '' X) b (sInf (V 0)) := by
  obtain ⟨hXc, _, _, hbX, _, _, hseg, ⟨η, hη0, _, hUnion⟩, _, hfV, hfOff⟩ :=
    isRightGapCorrection_iff.mp hcorr
  obtain ⟨hcomp, _, hdisj⟩ := hcorr.bdd_blocks
  have hd0_V0 : sInf (V 0) ∈ V 0 := (hcomp 0).2.1
  have hd0_oo : sInf (V 0) ∈ Ioo b (b + η) := ((hUnion ▸ subset_iUnion V 0) hd0_V0).2
  have hd0_X : sInf (V 0) ∈ X := (isSegmentLike_iff.mp (hseg 0)).2.1 hd0_V0
  have hb_notin : b ∉ ⋃ k > 0, V k := by
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k _ hbk
    exact ((hUnion ▸ subset_iUnion V k) hbk).2.1.ne rfl
  have hd0_notin : sInf (V 0) ∉ ⋃ k > 0, V k := by
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro k hk0 hdk
    exact (hdisj (i := 0) (j := k) hk0.ne).notMem_of_mem_left hd0_V0 hdk
  have hfb : f b = b := hfOff b ⟨hbX, hb_notin⟩
  have hfd0 : f (sInf (V 0)) = sInf (V 0) := hfOff (sInf (V 0)) ⟨hd0_X, hd0_notin⟩
  have hIoo_sub : Ioo b (sInf (V 0)) ⊆ (f '' X)ᶜ := by
    rintro y hy ⟨x, hxX, rfl⟩
    by_cases hxU : x ∈ ⋃ k > 0, V k
    · simp only [mem_iUnion, exists_prop] at hxU
      obtain ⟨k, hk0, hxVk⟩ := hxU
      have ha_mem := (hUnion ▸ subset_iUnion V k) (hcomp k).2.1
      rw [hfV k hk0 x hxVk] at hy
      have hx_le : x ≤ sSup (V k) := le_csSup (hcomp k).1.bddAbove hxVk
      linarith [hy.1, hx_le, ha_mem.2.1]
    · rw [hfOff x ⟨hxX, hxU⟩] at hy
      rcases lt_or_gt_of_ne (hy.1.ne' : x ≠ b) with hlt | hgt
      · linarith [hy.1]
      · have hx_ge : sInf (V 0) ≤ x := by
          by_cases hx_lt : x < b + η
          · have hx_in : x ∈ ⋃ k : ℕ, V k := hUnion.symm ▸ ⟨hxX, hgt, hx_lt⟩
            obtain ⟨k, hxk⟩ := mem_iUnion.mp hx_in
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · exact csInf_le (hcomp 0).1.bddBelow hxk
            · exact absurd (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk0, hxk⟩⟩) hxU
          · exact hd0_oo.2.le.trans (not_lt.mp hx_lt)
        exact hy.2.not_ge hx_ge
  have hgap_f : Ioo b (sInf (V 0)) ∈ gapsOf (f '' X) :=
    Ioo_mem_gapsOf hd0_oo.1 (hfb ▸ mem_image_of_mem f hbX) (hfd0 ▸ mem_image_of_mem f hd0_X)
      hIoo_sub
  refine ⟨hd0_oo.1, hgap_f, fun ⟨_, _, hacc⟩ ↦ ?_⟩
  obtain ⟨I, hI, hd0_I⟩ := (isSegmentLike_iff.mp (hseg 0)).2.2.2.2
  have hI' := mem_intervalsOf_iff.mp hI
  have hI_sub_V0 : I ⊆ V 0 := by
    have hpre_conn := isPreconnected_preimage_subtype hI'.isPreconnected hI'.subset
    have hsub := (disjoint_or_subset_of_isClopen hpre_conn
      (isSegmentLike_iff.mp (hseg 0)).2.2.1).resolve_left fun hdisj ↦
        disjoint_left.mp hdisj (show (⟨sInf (V 0), hd0_X⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hd0_I)
          hd0_V0
    exact fun x hxI ↦ hsub (show (⟨x, hI'.subset hxI⟩ : ↥X) ∈ Subtype.val ⁻¹' I from hxI)
  have hf_on_I : ∀ x ∈ I, f x = x := fun x hxI ↦
    hfOff x ⟨hI'.subset hxI, fun hxU ↦ by
      simp only [mem_iUnion, exists_prop] at hxU
      obtain ⟨k, hk0, hxVk⟩ := hxU
      exact (hdisj (i := 0) (j := k) hk0.ne).notMem_of_mem_left (hI_sub_V0 hxI) hxVk⟩
  let e := hcorr.homeomorph
  have hfI_int : I ∈ intervalsOf (f '' X) := by
    obtain ⟨u, hu, v, hv, huv⟩ := hI'.nontrivial
    obtain ⟨w, _, hIw⟩ := (isIntervalOf_iff.mp hI').1
    have h1 : connectedComponentIn X (sInf (V 0)) = I := by
      rw [hIw] at hd0_I
      exact (connectedComponentIn_eq hd0_I).symm.trans hIw.symm
    have hcomp_eq : e '' connectedComponent ⟨sInf (V 0), hd0_X⟩ =
        connectedComponent (e ⟨sInf (V 0), hd0_X⟩) := e.image_connectedComponent _
    have he0 : e ⟨sInf (V 0), hd0_X⟩ = ⟨sInf (V 0), hfd0 ▸ mem_image_of_mem f hd0_X⟩ :=
      Subtype.ext hfd0
    have hmem_X : ∀ {y : ℝ},
        y ∈ I ↔ ∃ hy : y ∈ X, (⟨y, hy⟩ : ↥X) ∈ connectedComponent ⟨sInf (V 0), hd0_X⟩ := by
      intro y
      rw [← h1, connectedComponentIn_eq_image hd0_X]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨hzy ▸ z.2, by subst hzy; exact hz⟩,
        fun ⟨hy, hyc⟩ ↦ ⟨⟨y, hy⟩, hyc, rfl⟩⟩
    have hfx : sInf (V 0) ∈ f '' X := hfd0 ▸ mem_image_of_mem f hd0_X
    have himg : connectedComponentIn (f '' X) (sInf (V 0)) = I := by
      ext y; constructor
      · intro hy
        rw [connectedComponentIn_eq_image hfx] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        rw [← he0, ← hcomp_eq] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        have hzI : z.1 ∈ I := hmem_X.mpr ⟨z.2, hz⟩
        have hval : f z.1 = (w : ℝ) := congrArg (Subtype.val : ↥(f '' X) → ℝ) hzw
        rwa [← hval, hf_on_I z.1 hzI]
      · intro hyI
        obtain ⟨hyX, hzI⟩ := hmem_X.mp hyI
        have hy' : e ⟨y, hyX⟩ ∈ connectedComponent ⟨sInf (V 0), hfx⟩ := by
          rw [← he0, ← hcomp_eq]
          exact mem_image_of_mem e hzI
        rw [connectedComponentIn_eq_image hfx]
        exact ⟨e ⟨y, hyX⟩, hy', hf_on_I y hyI⟩
    exact mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr
      ⟨⟨sInf (V 0), hfd0 ▸ mem_image_of_mem f hd0_X, himg.symm⟩, u, hu, v, hv, huv⟩)
  have hfXc : IsCompact (f '' X) := hXc.image_of_continuousOn hcorr.continuousOn
  obtain ⟨hltI, hIcc⟩ := IsIntervalOf.eq_Icc hfXc hfI_int
  have hsInf_eq : sInf I = sInf (V 0) := le_antisymm
    (csInf_le ((mem_intervalsOf_iff.mp hfI_int).isCompact hfXc).bddBelow hd0_I)
    (le_csInf hI'.nonempty fun x hxI ↦ csInf_le (hcomp 0).1.bddBelow (hI_sub_V0 hxI))
  obtain ⟨z, ⟨hz_oo, hz_free⟩, hzne⟩ := (accPt_iff_nhds.mp hacc)
    (Ioo b (sSup I)) (isOpen_Ioo.mem_nhds ⟨hd0_oo.1, hsInf_eq ▸ hltI⟩)
  obtain ⟨J, hJ, rfl, hJfree⟩ := mem_freeLeftEndpoints_iff.mp hz_free
  have hsInfJ_mem : sInf J ∈ J :=
    ((mem_intervalsOf_iff.mp hJ).isCompact hfXc).sInf_mem (mem_intervalsOf_iff.mp hJ).nonempty
  rcases lt_or_gt_of_ne hzne with hlt | hgt
  · exact hIoo_sub ⟨hz_oo.1, hlt⟩ ((mem_intervalsOf_iff.mp hJ).subset hsInfJ_mem)
  · have hzI : sInf J ∈ I := hIcc.symm.subset ⟨(hsInf_eq.symm ▸ hgt).le, hz_oo.2.le⟩
    have hIJ : I = J := by_contra fun hne ↦
      (intervalsOf_pairwiseDisjoint (f '' X) hfI_int hJ hne).notMem_of_mem_left hzI hsInfJ_mem
    exact hzne (congrArg sInf hIJ.symm |>.trans hsInf_eq)

/-- Under a gap correction `f` of `(a, b)`, `(b, min V₀)` is an `f[X]`-gap and is not
inappropriate. -/
theorem IsGapCorrection.not_isInappropriateGap {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ}
    (hcorr : IsGapCorrection X a b ε f V) :
    b < sInf (V 0) ∧ Ioo b (sInf (V 0)) ∈ gapsOf (f '' X) ∧
      ¬ IsInappropriateGap (f '' X) b (sInf (V 0)) :=
  hcorr.to_isRightGapCorrection.not_isInappropriateGap

end GapCorrectionProperties

/-! ### Existence of gap corrections and `L`-Cantorval criterion -/

section CorrectionExistence

private lemma exists_freeLeft_gap_above {X : Set ℝ} (hXc : IsCompact X) {a b δ : ℝ}
    (hab : a < b) (hcompl : Ioo a b ⊆ Xᶜ) (hacc : AccPt b (𝓟 (freeLeftEndpoints X)))
    (hδ : 0 < δ) :
    ∃ c d : ℝ, b < c ∧ c < d ∧ d < b + δ ∧ Ioo c d ⊆ Xᶜ ∧ d ∈ freeLeftEndpoints X := by
  obtain ⟨d, ⟨hd_oo, hd_free⟩, hdb⟩ := (accPt_iff_nhds.mp hacc)
    (Ioo a (b + δ)) (isOpen_Ioo.mem_nhds ⟨hab, by linarith⟩)
  obtain ⟨I, hI, rfl, hIfree⟩ := mem_freeLeftEndpoints_iff.mp hd_free
  have hbd : b < sInf I := by_contra fun hle ↦
    (lt_or_eq_of_le (not_lt.mp hle)).elim (fun hlt ↦ hcompl ⟨hd_oo.1, hlt⟩ hIfree.1) hdb
  obtain ⟨e', ⟨he'_oo, he'_free⟩, he'b⟩ := (accPt_iff_nhds.mp hacc)
    (Ioo a (sInf I)) (isOpen_Ioo.mem_nhds ⟨hab, hbd⟩)
  obtain ⟨J, _, rfl, hJfree⟩ := mem_freeLeftEndpoints_iff.mp he'_free
  have hbe' : b < sInf J := by_contra fun hle ↦
    (lt_or_eq_of_le (not_lt.mp hle)).elim (fun hlt ↦ hcompl ⟨he'_oo.1, hlt⟩ hJfree.1) he'b
  rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hXc hI (sInf I)).mp hIfree with
    ⟨_, c₀, hc₀, hIoo⟩ | ⟨heq, _⟩
  · refine ⟨max c₀ (sInf J), sInf I, lt_of_lt_of_le hbe' (le_max_right _ _),
      max_lt hc₀ he'_oo.2, hd_oo.2,
      fun _ hz ↦ hIoo ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2⟩, hd_free⟩
  · exact absurd heq (IsIntervalOf.eq_Icc hXc hI).1.ne

/-- Existence of a right-half gap correction with an extra upper radius bound `bound > 0`
(covering both bounded inappropriate gaps and the leftmost gap `(-∞, min X)`). -/
theorem exists_isRightGapCorrection {X : Set ℝ} (hXc : IsCompact X)
    {a b ε bound : ℝ} (hab : a < b) (hcompl : Ioo a b ⊆ Xᶜ) (hbX : b ∈ X)
    (hacc : AccPt b (𝓟 (freeLeftEndpoints X))) (hε : 0 < ε) (hbound : 0 < bound) :
    ∃ (f : ℝ → ℝ) (V : ℕ → Set ℝ) (η : ℝ),
      0 < η ∧ η < min (b - a) ε ∧ η < bound ∧
        (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η) ∧
        IsRightGapCorrection X a b ε f V := by
  classical
  let M : ℝ := min (min (b - a) ε) bound
  have hM : 0 < M := lt_min (lt_min (sub_pos.mpr hab) hε) hbound
  have hex0 := exists_freeLeft_gap_above hXc hab hcompl hacc hM
  let c₀ : ℝ := hex0.choose
  let d₀ : ℝ := hex0.choose_spec.choose
  have hc₀ : b < c₀ ∧ c₀ < d₀ ∧ d₀ < b + M ∧ Ioo c₀ d₀ ⊆ Xᶜ ∧ d₀ ∈ freeLeftEndpoints X :=
    hex0.choose_spec.choose_spec
  let η : ℝ := (c₀ + d₀) / 2 - b
  have hη0 : 0 < η := by dsimp [η]; linarith [hc₀.1, hc₀.2.1]
  have hbη : b + η = (c₀ + d₀) / 2 := by dsimp [η]; ring
  have hηM : η < M := by dsimp [η]; linarith [hc₀.2.1, hc₀.2.2.1]
  have hr₀_compl : b + η ∈ Xᶜ := hc₀.2.2.2.1 (hbη ▸ ⟨by linarith [hc₀.2.1], by linarith [hc₀.2.1]⟩)
  let nextStep : ∀ (c : ℝ), b < c → (k : ℕ) →
      {p : ℝ × ℝ // b < p.1 ∧ p.1 < p.2 ∧ p.2 < c ∧ p.2 < b + 1 / ((k : ℝ) + 1) ∧
        Ioo p.1 p.2 ⊆ Xᶜ ∧ p.2 ∈ freeLeftEndpoints X} := fun c hc k ↦
    let hδ : 0 < min (c - b) (1 / ((k : ℝ) + 1)) :=
      lt_min (sub_pos.mpr hc) (one_div_pos.mpr (by positivity))
    let ex := exists_freeLeft_gap_above hXc hab hcompl hacc hδ
    let h := ex.choose_spec.choose_spec
    ⟨(ex.choose, ex.choose_spec.choose),
      h.1, h.2.1, by linarith [h.2.2.1, min_le_left (c - b) (1 / ((k : ℝ) + 1))],
      h.2.2.1.trans_le (add_le_add_right (min_le_right _ _) b), h.2.2.2.1, h.2.2.2.2⟩
  let step : ∀ k : ℕ, {p : ℝ × ℝ // b < p.1 ∧ p.1 < p.2 ∧
      p.2 < b + 1 / ((k : ℝ) + 1) ∧ Ioo p.1 p.2 ⊆ Xᶜ ∧ p.2 ∈ freeLeftEndpoints X} :=
    Nat.rec
      (let s := nextStep c₀ hc₀.1 0
       ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩)
      fun k ih ↦
        let s := nextStep ih.1.1 ih.2.1 (k + 1)
        ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩
  let c : ℕ → ℝ := fun k ↦ (step k).1.1
  let d : ℕ → ℝ := fun k ↦ (step k).1.2
  have hc_lt : ∀ k : ℕ, b < c k := fun k ↦ (step k).2.1
  have hcd : ∀ k : ℕ, c k < d k := fun k ↦ (step k).2.2.1
  have hd_bound : ∀ k : ℕ, d k < b + 1 / ((k : ℝ) + 1) := fun k ↦ (step k).2.2.2.1
  have hcompl_k : ∀ k : ℕ, Ioo (c k) (d k) ⊆ Xᶜ := fun k ↦ (step k).2.2.2.2.1
  have hd_free : ∀ k : ℕ, d k ∈ freeLeftEndpoints X := fun k ↦ (step k).2.2.2.2.2
  have hd0_lt : d 0 < c₀ := (nextStep c₀ hc₀.1 0).2.2.2.1
  have hd_succ_lt : ∀ k : ℕ, d (k + 1) < c k := fun k ↦
    (nextStep (step k).1.1 (step k).2.1 (k + 1)).2.2.2.1
  let r : ℕ → ℝ := fun k ↦ match k with
    | 0 => b + η
    | k + 1 => (c k + d k) / 2
  have hdr : ∀ k : ℕ, d k < r k := fun k ↦ by
    cases k with
    | zero => exact hd0_lt.trans (by linarith [hc₀.2.1, hbη])
    | succ k =>
      change d (k + 1) < (c k + d k) / 2
      exact (hd_succ_lt k).trans (by linarith [hcd k])
  have hr_compl : ∀ k : ℕ, r k ∈ Xᶜ := fun k ↦ by
    cases k with
    | zero => exact hr₀_compl
    | succ k =>
      change (c k + d k) / 2 ∈ Xᶜ
      exact hcompl_k k ⟨by linarith [hcd k], by linarith [hcd k]⟩
  have hr_le : ∀ k : ℕ, r k ≤ b + η := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 : r (k + 1) < d k := by change (c k + d k) / 2 < d k; linarith [hcd k]
      exact h1.le.trans ((hdr k).le.trans ih)
  let V : ℕ → Set ℝ := fun k ↦ X ∩ Icc (d k) (r k)
  have hd_mem_V : ∀ k : ℕ, d k ∈ V k := fun k ↦ by
    obtain ⟨I, _, hdI, hIfree⟩ := mem_freeLeftEndpoints_iff.mp (hd_free k)
    exact ⟨hdI ▸ hIfree.1, le_rfl, (hdr k).le⟩
  have hV_eq_Ioo : ∀ k : ℕ, V k = X ∩ Ioo (c k) (r k) := fun k ↦ by
    ext x; simp only [V, mem_inter_iff, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨hxX, hdx, hxr⟩ ↦ ⟨hxX, (hcd k).trans_le hdx,
        lt_of_le_of_ne hxr fun heq ↦ hr_compl k (heq ▸ hxX)⟩,
      fun ⟨hxX, hcx, hxr⟩ ↦ ⟨hxX, by_contra fun hlt ↦
        hcompl_k k ⟨hcx, not_le.mp hlt⟩ hxX, hxr.le⟩⟩
  have hseg : ∀ k : ℕ, IsSegmentLike X (V k) := fun k ↦ by
    refine isSegmentLike_iff.mpr ⟨⟨d k, hd_mem_V k⟩, inter_subset_left, ?_,
      ⟨d k, r k, (hdr k).le, rfl⟩, ?_⟩
    · have hpre_c : (Subtype.val ⁻¹' V k : Set ↥X) = Subtype.val ⁻¹' Icc (d k) (r k) := by
        ext z; simp [V]
      have hpre_o : (Subtype.val ⁻¹' V k : Set ↥X) = Subtype.val ⁻¹' Ioo (c k) (r k) := by
        rw [hV_eq_Ioo k]; ext z; simp
      exact ⟨hpre_c ▸ isClosed_Icc.preimage continuous_subtype_val,
        hpre_o ▸ isOpen_Ioo.preimage continuous_subtype_val⟩
    · obtain ⟨I, hI, hdI, hIfree⟩ := mem_freeLeftEndpoints_iff.mp (hd_free k)
      have hsInf_eq : sInf (V k) = d k := le_antisymm
        (csInf_le ⟨d k, fun _ hx ↦ hx.2.1⟩ (hd_mem_V k))
        (le_csInf ⟨d k, hd_mem_V k⟩ fun _ hx ↦ hx.2.1)
      have hI' := mem_intervalsOf_iff.mp hI
      have hd_mem_I : d k ∈ I := by
        rw [hdI]
        exact (hI'.isCompact hXc).sInf_mem hI'.nonempty
      exact ⟨I, hI, hsInf_eq ▸ hd_mem_I⟩
  have hdec : ∀ k : ℕ, sSup (V (k + 1)) < sInf (V k) := fun k ↦ by
    have hs1 : sSup (V (k + 1)) ≤ r (k + 1) :=
      csSup_le ⟨d (k + 1), hd_mem_V (k + 1)⟩ fun _ hx ↦ hx.2.2
    have hs2 : r (k + 1) < d k := by change (c k + d k) / 2 < d k; linarith [hcd k]
    have hs3 : sInf (V k) = d k := le_antisymm
      (csInf_le ⟨d k, fun _ hx ↦ hx.2.1⟩ (hd_mem_V k))
      (le_csInf ⟨d k, hd_mem_V k⟩ fun _ hx ↦ hx.2.1)
    exact hs3 ▸ hs1.trans_lt hs2
  have hUnion : (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η) := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨k, hxX, hdx, hxr⟩
      exact ⟨hxX, (hc_lt k).trans ((hcd k).trans_le hdx),
        lt_of_le_of_ne (hxr.trans (hr_le k)) fun heq ↦ hr₀_compl (heq ▸ hxX)⟩
    · rintro ⟨hxX, hbx, hxη⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hbx)
      have hex_le : ∃ k : ℕ, d k ≤ x :=
        ⟨N, (hd_bound N).le.trans (by linarith [hN])⟩
      let k₀ := Nat.find hex_le
      have hk₀_le : d k₀ ≤ x := Nat.find_spec hex_le
      refine ⟨k₀, hxX, hk₀_le, ?_⟩
      cases hk : k₀ with
      | zero => exact hxη.le
      | succ m =>
        have hxm : x < d m := by
          by_contra hle
          have hm := Nat.find_min' hex_le (not_lt.mp hle)
          omega
        exact (by_contra fun hlt ↦ hcompl_k m ⟨lt_trans
          (show c m < r (m + 1) from by change c m < (c m + d m) / 2; linarith [hcd m])
          (not_le.mp hlt), hxm⟩ hxX : x ≤ r (m + 1))
  have hcomp_V : ∀ k : ℕ, sInf (V k) ≤ sSup (V k) := fun k ↦ by
    obtain ⟨hne, hsub, hclopen, _, _⟩ := isSegmentLike_iff.mp (hseg k)
    have _ : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
    have himg : Subtype.val '' (Subtype.val ⁻¹' V k : Set ↥X) = V k := by
      ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
    have hVc : IsCompact (V k) := himg ▸ (hclopen.isClosed.isCompact.image continuous_subtype_val)
    exact csInf_le hVc.bddBelow (hVc.sSup_mem hne)
  have hlt_step : ∀ m n : ℕ, sSup (V (m + n + 1)) < sInf (V m) := fun m n ↦ by
    induction n with
    | zero => exact hdec m
    | succ n ih =>
      simpa [add_assoc, add_left_comm, add_comm] using
        lt_of_lt_of_le (hdec (m + n + 1)) (le_trans (hcomp_V (m + n + 1)) ih.le)
  have hdisj : ∀ {i j : ℕ}, i ≠ j → Disjoint (V i) (V j) := fun {i j} hne ↦
    disjoint_left.mpr fun x hxi hxj ↦ by
      have hbi : BddBelow (V i) := ⟨d i, fun _ hy ↦ hy.2.1⟩
      have hbj : BddBelow (V j) := ⟨d j, fun _ hy ↦ hy.2.1⟩
      have hai : BddAbove (V i) := ⟨r i, fun _ hy ↦ hy.2.2⟩
      have haj : BddAbove (V j) := ⟨r j, fun _ hy ↦ hy.2.2⟩
      rcases lt_or_gt_of_ne hne with hij | hji
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
        have hlt := hlt_step i n
        rw [add_assoc] at hlt
        exact hlt.not_ge ((csInf_le hbi hxi).trans (le_csSup haj hxj))
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hji
        have hlt := hlt_step j n
        rw [add_assoc] at hlt
        exact hlt.not_ge ((csInf_le hbj hxj).trans (le_csSup hai hxi))
  let f : ℝ → ℝ := fun x ↦
    if h : ∃ k : ℕ, 0 < k ∧ x ∈ V k then
      x - (sSup (V h.choose) + sInf (V h.choose) - 2 * b)
    else x
  refine ⟨f, V, η, hη0, hηM.trans_le (min_le_left _ _), hηM.trans_le (min_le_right _ _), hUnion,
    hXc, hab, hcompl, hbX, hacc, hε, hseg, ⟨η, hη0, hηM.trans_le (min_le_left _ _), hUnion⟩,
    hdec, ?_, ?_⟩
  · intro k hk0 x hxVk
    have hex : ∃ j : ℕ, 0 < j ∧ x ∈ V j := ⟨k, hk0, hxVk⟩
    simp only [f, hex, ↓reduceDIte]
    have hkeq : hex.choose = k := by_contra fun hne ↦
      (hdisj hne).notMem_of_mem_left hex.choose_spec.2 hxVk
    rw [hkeq]
  · intro x ⟨_, hxU⟩
    have hno : ¬ ∃ k : ℕ, 0 < k ∧ x ∈ V k := fun ⟨k, hk0, hxVk⟩ ↦
      hxU (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk0, hxVk⟩⟩)
    simp only [f, hno, ↓reduceDIte]

/-- Existence of an $\varepsilon$-correction for any inappropriate $X$-gap `(a, b)` of a compact
subset $X \subseteq \mathbb{R}$. -/
theorem exists_isGapCorrection_of_accPt {X : Set ℝ} {a b ε : ℝ}
    (hXc : IsCompact X) (hgap : IsInappropriateGap X a b) (hε : 0 < ε) :
    ∃ (f : ℝ → ℝ) (V : ℕ → Set ℝ), IsGapCorrection X a b ε f V := by
  obtain ⟨hab, hgap_mem, hacc⟩ := isInappropriateGap_iff.mp hgap
  obtain ⟨e, ⟨_, he_free⟩, _⟩ := (accPt_iff_nhds.mp hacc) Set.univ Filter.univ_mem
  obtain ⟨I, _, rfl, hIfree⟩ := mem_freeLeftEndpoints_iff.mp he_free
  have hXne : X.Nonempty := ⟨sInf I, hIfree.1⟩
  have hbX : b ∈ X := by
    simpa [csSup_Ioo hab] using (IsGapOf.bddAbove_endpoints hXc hXne hgap_mem bddAbove_Ioo).1
  obtain ⟨f, V, η, hη0, hη_lt, _, hUnion, _, _, _, _, _, _, hseg, _, hdec, hfV, hfOff⟩ :=
    exists_isRightGapCorrection hXc hab (mem_gapsOf_iff.mp hgap_mem).subset_compl hbX hacc
      hε zero_lt_one
  exact ⟨f, V, hXc, hgap, hε, hseg, ⟨η, hη0, hη_lt, hUnion⟩, hdec, hfV, hfOff⟩

end CorrectionExistence

end Papers.arxiv_2312_13047

end
