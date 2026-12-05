module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Victoria Gould, Craig Miller,
   Thomas Quinn‐Gregson, Nik Ruškuc, "On the diameter of semigroups of transformations and
   partitions", arXiv:2310.07655, https://arxiv.org/abs/2310.07655, DOI:
   https://doi.org/10.1112/jlms.12944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07655.RightDiameter

/-!
# Right Diameter of Injective and Baer–Levi Transformation Semigroups

This module formalizes the second half of Section 3 (`\label{sec:right}`, `main.tex:808-977`) of
`arXiv:2310.07655`, determining the right diameter of $\mathcal{BL}_X$, $\mathcal{BL}_X^1$,
$G \cup \mathcal{BL}_X$, $\mathcal{S}_X \cup \mathcal{BL}_X$, $\mathcal{I}\mathit{nj}_X$, and
general $|X|$-transitive subsemigroups of $\mathcal{I}\mathit{nj}_X$:

- Proposition `\label{prop:Inj,BL}` (`injSubmonoid_subsemigroup_rightDiameter_tfae`): four
  equivalent characterizations for a subsemigroup $S \le \mathcal{I}\mathit{nj}_X$ to be
  $|X|$-transitive with finitely generated $\omega_S^r$ and $D_r(S) \in \{3, 4\}$.
- Theorem `\label{thm:BL}` (`rightDiameter_eq_three_of_baerLevi_le_finite_diff`,
  `rightDiameter_baerLevi`, `rightDiameter_baerLeviWithOne`,
  `rightDiameter_groupUnionBaerLevi_of_finite`): $D_r(S) = 3$ whenever $\mathcal{BL}_X \le S \le
  \mathcal{I}\mathit{nj}_X$ and $S \setminus \mathcal{BL}_X$ is finite (plus the subgroup
  observation `main.tex:903`).
- Proposition `\label{prop:S,Inj}` (`four_le_rightDiameter_of_diffBaerLevi_finitelyTransitive`),
  Theorem `\label{thm:S,Inj}` (`rightDiameter_eq_four_of_diffBaerLevi_cardTransitive_tfae`),
  Theorem `\label{thm:Sym,Inj}` (`rightDiameter_eq_four_of_sym_le_inj_tfae`,
  `rightDiameter_symUnionBaerLevi`, `rightDiameter_injSubmonoid`), and the union-of-Baer–Levi
  construction (`unionBaerLeviSubsemigroup`, Remark `main.tex:975-977`).

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - `\label{prop:Inj,BL}` (`main.tex:827-835`): `injSubmonoid_subsemigroup_rightDiameter_tfae`.
  - Observation (`main.tex:903`): `mem_symSubmonoid_and_inv_mem_of_finite_diffBaerLevi`.
  - `\label{thm:BL}` (`main.tex:906-909`): `rightDiameter_eq_three_of_baerLevi_le_finite_diff`,
    `rightDiameter_baerLevi`, `rightDiameter_baerLeviWithOne`,
    `rightDiameter_groupUnionBaerLevi_of_finite`.
  - `\label{prop:S,Inj}` (`main.tex:931-933`):
    `four_le_rightDiameter_of_diffBaerLevi_finitelyTransitive`.
  - `\label{thm:S,Inj}` (`main.tex:952-960`):
    `rightDiameter_eq_four_of_diffBaerLevi_cardTransitive_tfae`.
  - `\label{thm:Sym,Inj}` (`main.tex:964-973`): `rightDiameter_eq_four_of_sym_le_inj_tfae`,
    `rightDiameter_symUnionBaerLevi`, `rightDiameter_injSubmonoid`.
  - Remark (`main.tex:975-977`): `unionBaerLeviSubsemigroup`,
    `unionBaerLeviSubsemigroup_rightDiameter_eq_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Cardinal Semigroup InverseSemigroup

universe u

/-! ### Proposition `\label{prop:Inj,BL}` (`main.tex:827-899`) -/

private lemma pad_uSeq_two_of_ne {S : Type*} [Semigroup S] {V : Set S} {k : ℕ} {θ φ : S}
    (hne : θ ≠ φ) (hk : k ≤ 2) (hseq : USeq (V ×ˢ V) k θ φ) :
    ∃ γ δ γ' δ' : V, ∃ s s' : WithOne S,
      rmulOne γ.1 s = θ ∧ rmulOne δ.1 s = rmulOne γ'.1 s' ∧ rmulOne δ'.1 s' = φ := by
  cases k with
  | zero => exact absurd (uSeq_zero_iff.mp hseq) hne
  | succ m =>
    obtain ⟨ψ, hs1, ht1⟩ := uSeq_succ_iff.mp hseq
    obtain ⟨u, v, s, huv, hu, hv⟩ := uSeqStep_iff.mp hs1
    have huV : u ∈ V := huv.elim And.left And.right
    have hvV : v ∈ V := huv.elim And.right And.left
    cases m with
    | zero =>
      obtain rfl : ψ = φ := uSeq_zero_iff.mp ht1
      exact ⟨⟨u, huV⟩, ⟨v, hvV⟩, ⟨v, hvV⟩, ⟨v, hvV⟩, s, s, hu, rfl, hv⟩
    | succ m' =>
      have hm'0 : m' = 0 := by omega
      subst hm'0
      obtain ⟨ψ', hs2, ht2⟩ := uSeq_succ_iff.mp ht1
      obtain rfl : ψ' = φ := uSeq_zero_iff.mp ht2
      obtain ⟨u', v', s', huv', hu', hv'⟩ := uSeqStep_iff.mp hs2
      have hu'V : u' ∈ V := huv'.elim And.left And.right
      have hv'V : v' ∈ V := huv'.elim And.right And.left
      exact ⟨⟨u, huV⟩, ⟨v, hvV⟩, ⟨u', hu'V⟩, ⟨v', hv'V⟩, s, s', hu, hv.trans hu'.symm, hv'⟩

private lemma three_le_rightDiameter_of_baerLevi_le_inj {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (hBL : baerLevi X ≤ S) :
    (3 : ℕ∞) ≤ rightDiameter S := by
  by_contra hlt
  push Not at hlt
  have hle2 : rightDiameter S ≤ 2 := by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top 3)).ne
    rw [← hd] at hlt ⊢
    have hd3 : d < 3 := by exact_mod_cast hlt
    exact_mod_cast (by omega : d ≤ 2)
  obtain ⟨U₀, hU₀fin, _, hU₀diam⟩ := rightDiameter_le_nat_iff.mp hle2
  let haS : hatAlpha X ∈ S := hBL (hatAlpha_mem_baerLevi X)
  let V : Set S := supportSet U₀ ∪ {⟨hatAlpha X, haS⟩}
  have hVfin : V.Finite := (supportSet_finite hU₀fin).union (Set.finite_singleton _)
  have hU₀_sub : U₀ ⊆ V ×ˢ V := fun ⟨x, y⟩ hxy ↦
    ⟨Or.inl (mem_supportSet_iff.mpr ⟨y, Or.inr hxy⟩),
      Or.inl (mem_supportSet_iff.mpr ⟨x, Or.inl hxy⟩)⟩
  let InterPair : Type u :=
    { p : V × V // (p.1.1.1.im ∩ p.2.1.1.im).Nonempty }
  have : Finite V := hVfin.to_subtype
  have : Finite InterPair := Subtype.finite
  classical
  have hxy_inter : ∀ p : InterPair, ∃ q : X × X,
      p.1.1.1.1.toFn q.1 = p.1.2.1.1.toFn q.2 := fun p ↦ by
    obtain ⟨w, ⟨x, hx⟩, ⟨y, hy⟩⟩ := p.2
    exact ⟨(x, y), hx.trans hy.symm⟩
  let xOf : InterPair → X := fun p ↦ (Classical.choose (hxy_inter p)).1
  let yOf : InterPair → X := fun p ↦ (Classical.choose (hxy_inter p)).2
  have hxy_eq : ∀ p : InterPair, p.1.1.1.1.toFn (xOf p) = p.1.2.1.1.toFn (yOf p) := fun p ↦
    Classical.choose_spec (hxy_inter p)
  let badCell : InterPair × InterPair → Set X := fun jk ↦
    if h : ∃ w : X, jk.2.1.1.1.1.toFn (yOf jk.1) = jk.2.1.2.1.1.toFn w then
      {Classical.choose h}
    else ∅
  have hbadCell_fin : ∀ jk : InterPair × InterPair, (badCell jk).Finite := fun jk ↦ by
    dsimp only [badCell]
    split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  let ForbidW : Set X := Set.range yOf ∪ ⋃ jk : InterPair × InterPair, badCell jk
  have hForbidW_fin : ForbidW.Finite :=
    (Set.finite_range yOf).union (Set.finite_iUnion hbadCell_fin)
  have : Finite ForbidW := hForbidW_fin.to_subtype
  have hForbidW_lt : #ForbidW < #X :=
    (Cardinal.lt_aleph0_of_finite ForbidW).trans_le (Cardinal.aleph0_le_mk X)
  have hcForbidW : #(↑(Set.univ \ ForbidW)) = #X := by
    simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rw [Cardinal.mk_univ]; exact hForbidW_lt)
  have : Finite ↑(Set.range xOf) := (Set.finite_range xOf).to_subtype
  have hxRange_le : #(↑(Set.range xOf)) ≤ #(↑(Set.univ \ ForbidW)) := by
    rw [hcForbidW]
    exact ((Cardinal.lt_aleph0_of_finite _).trans_le (Cardinal.aleph0_le_mk X)).le
  obtain ⟨fw⟩ := (Cardinal.le_def ↑(Set.range xOf) ↑(Set.univ \ ForbidW)).mp hxRange_le
  let wOf : InterPair → X := fun p ↦ (fw ⟨xOf p, ⟨p, rfl⟩⟩).1
  have hw_not_forbid : ∀ p : InterPair, wOf p ∉ ForbidW := fun p ↦ (fw ⟨xOf p, ⟨p, rfl⟩⟩).2.2
  have hw_iff : ∀ p q : InterPair, wOf p = wOf q ↔ xOf p = xOf q := fun p q ↦
    ⟨fun h ↦ congrArg Subtype.val (fw.injective (Subtype.ext h)),
      fun h ↦ congrArg (Subtype.val ∘ fw) (Subtype.ext h)⟩
  let θ : S := ⟨hatAlpha X, haS⟩
  have hθ_im_card : #(θ.1.im) = #X :=
    Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective (hatAlpha_injective X))
  let ForbidZ : Set X := Set.range fun p : InterPair ↦ θ.1.toFn (xOf p)
  have : Finite ForbidZ := (Set.finite_range _).to_subtype
  have hForbidZ_lt : #ForbidZ < #(θ.1.im) := by
    rw [hθ_im_card]
    exact (Cardinal.lt_aleph0_of_finite ForbidZ).trans_le (Cardinal.aleph0_le_mk X)
  have hcForbidZ : #(↑(θ.1.im \ ForbidZ)) = #X :=
    (card_diff_eq_of_lt (hθ_im_card ▸ Cardinal.aleph0_le_mk X) hForbidZ_lt).trans hθ_im_card
  have : Finite ↑(Set.range yOf) := (Set.finite_range yOf).to_subtype
  have hyRange_le : #(↑(Set.range yOf)) ≤ #(↑(θ.1.im \ ForbidZ)) := by
    rw [hcForbidZ]
    exact ((Cardinal.lt_aleph0_of_finite _).trans_le (Cardinal.aleph0_le_mk X)).le
  obtain ⟨fz⟩ := (Cardinal.le_def ↑(Set.range yOf) ↑(θ.1.im \ ForbidZ)).mp hyRange_le
  let zOf : InterPair → X := fun p ↦ (fz ⟨yOf p, ⟨p, rfl⟩⟩).1
  have hz_mem_im : ∀ p : InterPair, zOf p ∈ θ.1.im := fun p ↦ (fz ⟨yOf p, ⟨p, rfl⟩⟩).2.1
  have hz_not_xθ : ∀ p q : InterPair, zOf p ≠ θ.1.toFn (xOf q) := fun p q h ↦
    (fz ⟨yOf p, ⟨p, rfl⟩⟩).2.2 ⟨q, h.symm⟩
  have hz_iff : ∀ p q : InterPair, zOf p = zOf q ↔ yOf p = yOf q := fun p q ↦
    ⟨fun h ↦ congrArg Subtype.val (fz.injective (Subtype.ext h)),
      fun h ↦ congrArg (Subtype.val ∘ fz) (Subtype.ext h)⟩
  let A : Set X := Set.range wOf ∪ Set.range yOf
  let B : Set X := ForbidZ ∪ Set.range zOf
  have hdisj_wy : Disjoint (Set.range wOf) (Set.range yOf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hw_not_forbid p (Or.inl ⟨q, hq⟩)
  have hdisj_xz : Disjoint ForbidZ (Set.range zOf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨p, hp⟩
    exact hz_not_xθ p q hp
  let RestA : Set X := (Set.univ \ θ.1.im) \ A
  let RestB : Set X := (Set.univ \ θ.1.im) \ B
  have hA_fin : A.Finite := (Set.finite_range wOf).union (Set.finite_range yOf)
  have hB_fin : B.Finite := (Set.finite_range _).union (Set.finite_range zOf)
  have : Finite A := hA_fin.to_subtype
  have : Finite B := hB_fin.to_subtype
  have hA_lt : #A < #X := (Cardinal.lt_aleph0_of_finite A).trans_le (Cardinal.aleph0_le_mk X)
  have hB_lt : #B < #X := (Cardinal.lt_aleph0_of_finite B).trans_le (Cardinal.aleph0_le_mk X)
  have hθ_compl_card : #(↑(Set.univ \ θ.1.im)) = #X := (hatAlpha_mem_baerLevi X).2
  have hRestA_card : #RestA = #X :=
    (card_diff_eq_of_lt (hθ_compl_card ▸ Cardinal.aleph0_le_mk X)
      (hθ_compl_card.symm ▸ hA_lt)).trans hθ_compl_card
  have hRestB_card : #RestB = #X :=
    (card_diff_eq_of_lt (hθ_compl_card ▸ Cardinal.aleph0_le_mk X)
      (hθ_compl_card.symm ▸ hB_lt)).trans hθ_compl_card
  have eRest : RestA ≃ RestB :=
    Classical.choice (Cardinal.eq.mp (hRestA_card.trans hRestB_card.symm))
  let mapAB : A → B := fun a ↦
    if hw : a.1 ∈ Set.range wOf then
      ⟨θ.1.toFn (xOf (Classical.choose hw)), Or.inl ⟨Classical.choose hw, rfl⟩⟩
    else
      have hy : a.1 ∈ Set.range yOf := a.2.resolve_left hw
      ⟨zOf (Classical.choose hy), Or.inr ⟨Classical.choose hy, rfl⟩⟩
  let invBA : B → A := fun b ↦
    if hx : b.1 ∈ ForbidZ then
      ⟨wOf (Classical.choose hx), Or.inl ⟨Classical.choose hx, rfl⟩⟩
    else
      have hz : b.1 ∈ Set.range zOf := b.2.resolve_left hx
      ⟨yOf (Classical.choose hz), Or.inr ⟨Classical.choose hz, rfl⟩⟩
  have hmap_inv : Function.LeftInverse invBA mapAB ∧ Function.RightInverse invBA mapAB := by
    constructor
    · intro a
      apply Subtype.ext
      dsimp only [mapAB, invBA]
      by_cases hw : a.1 ∈ Set.range wOf
      · simp only [hw, ↓reduceDIte]
        have hxF : θ.1.toFn (xOf (Classical.choose hw)) ∈ ForbidZ := ⟨Classical.choose hw, rfl⟩
        simp only [hxF, ↓reduceDIte]
        have hspec_x := Classical.choose_spec hxF
        have hx_eq : xOf (Classical.choose hxF) = xOf (Classical.choose hw) :=
          hatAlpha_injective X hspec_x
        rw [(hw_iff _ _).mpr hx_eq]
        exact Classical.choose_spec hw
      · simp only [hw, ↓reduceDIte]
        have hy : a.1 ∈ Set.range yOf := a.2.resolve_left hw
        have hznotF : zOf (Classical.choose hy) ∉ ForbidZ := fun ⟨q, hq⟩ ↦
          hz_not_xθ (Classical.choose hy) q hq.symm
        simp only [hznotF, ↓reduceDIte]
        have hzR : zOf (Classical.choose hy) ∈ Set.range zOf := ⟨Classical.choose hy, rfl⟩
        have hy_eq : yOf (Classical.choose hzR) = yOf (Classical.choose hy) :=
          (hz_iff _ _).mp (Classical.choose_spec hzR)
        rw [hy_eq]
        exact Classical.choose_spec hy
    · intro b
      apply Subtype.ext
      dsimp only [mapAB, invBA]
      by_cases hx : b.1 ∈ ForbidZ
      · simp only [hx, ↓reduceDIte]
        have hwR : wOf (Classical.choose hx) ∈ Set.range wOf := ⟨Classical.choose hx, rfl⟩
        simp only [hwR, ↓reduceDIte]
        have hx_eq : xOf (Classical.choose hwR) = xOf (Classical.choose hx) :=
          (hw_iff _ _).mp (Classical.choose_spec hwR)
        rw [hx_eq]
        exact Classical.choose_spec hx
      · simp only [hx, ↓reduceDIte]
        have hz : b.1 ∈ Set.range zOf := b.2.resolve_left hx
        have hynotW : yOf (Classical.choose hz) ∉ Set.range wOf := fun hw ↦
          Set.disjoint_left.mp hdisj_wy hw ⟨Classical.choose hz, rfl⟩
        simp only [hynotW, ↓reduceDIte]
        have hyR : yOf (Classical.choose hz) ∈ Set.range yOf := ⟨Classical.choose hz, rfl⟩
        have hz_eq : zOf (Classical.choose hyR) = zOf (Classical.choose hz) :=
          (hz_iff _ _).mpr (Classical.choose_spec hyR)
        rw [hz_eq]
        exact Classical.choose_spec hz
  let lam' : PartialPerm X :=
    ⟨{ toFun := fun u ↦
         if hA : u ∈ A then some (mapAB ⟨u, hA⟩).1
         else if hR : u ∈ RestA then some (eRest ⟨u, hR⟩).1
         else none
       invFun := fun v ↦
         if hB : v ∈ B then some (invBA ⟨v, hB⟩).1
         else if hR : v ∈ RestB then some (eRest.symm ⟨v, hR⟩).1
         else none
       inv := fun u v ↦ by
         constructor
         · intro h
           split_ifs at h with hB hR
           · obtain rfl := Option.some.inj h
             have hA : (invBA ⟨v, hB⟩).1 ∈ A := (invBA ⟨v, hB⟩).2
             simp only [hA, ↓reduceDIte]
             have hsub : (⟨(invBA ⟨v, hB⟩).1, hA⟩ : A) = invBA ⟨v, hB⟩ := Subtype.ext rfl
             rw [hsub, hmap_inv.2 ⟨v, hB⟩]
           · obtain rfl := Option.some.inj h
             have hRA : (eRest.symm ⟨v, hR⟩).1 ∈ RestA := (eRest.symm ⟨v, hR⟩).2
             have hnotA : (eRest.symm ⟨v, hR⟩).1 ∉ A := hRA.2
             simp only [hnotA, hRA, ↓reduceDIte]
             have hsub : (⟨(eRest.symm ⟨v, hR⟩).1, hRA⟩ : RestA) = eRest.symm ⟨v, hR⟩ :=
               Subtype.ext rfl
             rw [hsub, eRest.apply_symm_apply]
         · intro h
           split_ifs at h with hA hR
           · obtain rfl := Option.some.inj h
             have hB : (mapAB ⟨u, hA⟩).1 ∈ B := (mapAB ⟨u, hA⟩).2
             simp only [hB, ↓reduceDIte]
             have hsub : (⟨(mapAB ⟨u, hA⟩).1, hB⟩ : B) = mapAB ⟨u, hA⟩ := Subtype.ext rfl
             rw [hsub, hmap_inv.1 ⟨u, hA⟩]
           · obtain rfl := Option.some.inj h
             have hRB : (eRest ⟨u, hR⟩).1 ∈ RestB := (eRest ⟨u, hR⟩).2
             have hnotB : (eRest ⟨u, hR⟩).1 ∉ B := hRB.2
             simp only [hnotB, hRB, ↓reduceDIte]
             have hsub : (⟨(eRest ⟨u, hR⟩).1, hRB⟩ : RestB) = eRest ⟨u, hR⟩ := Subtype.ext rfl
             rw [hsub, eRest.symm_apply_apply] }⟩
  have hdom_lam' : partialPermDom lam' = (Set.univ \ θ.1.im) ∪ A := by
    ext u
    by_cases hA : u ∈ A
    · simp [partialPermDom_def, lam', hA]
    · by_cases hR : u ∈ RestA
      · have hu_c : u ∈ Set.univ \ θ.1.im := hR.1
        simp [partialPermDom_def, lam', hA, hR, hu_c]
      · have hnotc : u ∉ Set.univ \ θ.1.im := fun hc ↦ hR ⟨hc, hA⟩
        simp [partialPermDom_def, lam', hA, hR, hnotc]
  have him_lam' : partialPermIm lam' = (Set.univ \ θ.1.im) ∪ B := by
    ext v
    rw [mem_partialPermIm_iff]
    constructor
    · rintro ⟨u, huv⟩
      change v ∈ (if hA : u ∈ A then some (mapAB ⟨u, hA⟩).1
        else if hR : u ∈ RestA then some (eRest ⟨u, hR⟩).1 else none) at huv
      split_ifs at huv with hA hR
      · obtain rfl := Option.some.inj huv
        exact Or.inr (mapAB ⟨u, hA⟩).2
      · obtain rfl := Option.some.inj huv
        exact Or.inl (eRest ⟨u, hR⟩).2.1
      · cases huv
    · intro hv
      by_cases hvB : v ∈ B
      · refine ⟨(invBA ⟨v, hvB⟩).1, ?_⟩
        let u₀ := (invBA ⟨v, hvB⟩).1
        have hA : u₀ ∈ A := (invBA ⟨v, hvB⟩).2
        change v ∈ (if h : u₀ ∈ A then some (mapAB ⟨u₀, h⟩).1
          else if hR : u₀ ∈ RestA then some (eRest ⟨u₀, hR⟩).1 else none)
        simp only [hA, ↓reduceDIte]
        have hsub : (⟨u₀, hA⟩ : A) = invBA ⟨v, hvB⟩ := Subtype.ext rfl
        rw [hsub, hmap_inv.2 ⟨v, hvB⟩]
        rfl
      · have hRB : v ∈ RestB := ⟨hv.resolve_right hvB, hvB⟩
        refine ⟨(eRest.symm ⟨v, hRB⟩).1, ?_⟩
        let u₀ := (eRest.symm ⟨v, hRB⟩).1
        have hRA : u₀ ∈ RestA := (eRest.symm ⟨v, hRB⟩).2
        have hnotA : u₀ ∉ A := hRA.2
        change v ∈ (if h : u₀ ∈ A then some (mapAB ⟨u₀, h⟩).1
          else if hR : u₀ ∈ RestA then some (eRest ⟨u₀, hR⟩).1 else none)
        simp only [hnotA, hRA, ↓reduceDIte]
        have hsub : (⟨u₀, hRA⟩ : RestA) = eRest.symm ⟨v, hRB⟩ := Subtype.ext rfl
        rw [hsub, eRest.apply_symm_apply]
        rfl
  have hcdom_lam' : #(↑(Set.univ \ partialPermDom lam')) = #X := by
    have heq : Set.univ \ ((Set.univ \ θ.1.im) ∪ A) = θ.1.im \ A := by
      ext u; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or,
        Classical.not_not]
    rw [hdom_lam', heq]
    exact (card_diff_eq_of_lt (hθ_im_card ▸ Cardinal.aleph0_le_mk X)
      (hθ_im_card.symm ▸ hA_lt)).trans hθ_im_card
  have hcim_lam' : #(↑(Set.univ \ partialPermIm lam')) = #X := by
    have heq : Set.univ \ ((Set.univ \ θ.1.im) ∪ B) = θ.1.im \ B := by
      ext u; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or,
        Classical.not_not]
    rw [him_lam', heq]
    exact (card_diff_eq_of_lt (hθ_im_card ▸ Cardinal.aleph0_le_mk X)
      (hθ_im_card.symm ▸ hB_lt)).trans hθ_im_card
  have hS_tr : IsCardTransitive S (#X) := (isCardTransitive_baerLevi X).mono hBL
  obtain ⟨φ₀, hφ₀S, hφext⟩ := hS_tr lam'
    ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
    hcdom_lam' hcim_lam'
  let φ : S := ⟨φ₀, hφ₀S⟩
  have hφ_w : ∀ p : InterPair, φ.1.toFn (wOf p) = θ.1.toFn (xOf p) := fun p ↦ by
    apply hφext
    have hwA : wOf p ∈ A := Or.inl ⟨p, rfl⟩
    have hwR : wOf p ∈ Set.range wOf := ⟨p, rfl⟩
    change θ.1.toFn (xOf p) ∈ (if h : wOf p ∈ A then some (mapAB ⟨wOf p, h⟩).1
      else if hR : wOf p ∈ RestA then some (eRest ⟨wOf p, hR⟩).1 else none)
    simp only [hwA, ↓reduceDIte]
    change θ.1.toFn (xOf p) ∈ some (if hw : wOf p ∈ Set.range wOf
      then (⟨θ.1.toFn (xOf (Classical.choose hw)), _⟩ : B) else _).1
    simp only [hwR, ↓reduceDIte]
    exact congrArg (some ∘ θ.1.toFn) ((hw_iff _ _).mp (Classical.choose_spec hwR))
  have hφ_y : ∀ p : InterPair, φ.1.toFn (yOf p) = zOf p := fun p ↦ by
    apply hφext
    have hyA : yOf p ∈ A := Or.inr ⟨p, rfl⟩
    have hynotW : yOf p ∉ Set.range wOf := fun hw ↦
      Set.disjoint_left.mp hdisj_wy hw ⟨p, rfl⟩
    have hyR : yOf p ∈ Set.range yOf := ⟨p, rfl⟩
    change zOf p ∈ (if h : yOf p ∈ A then some (mapAB ⟨yOf p, h⟩).1
      else if hR : yOf p ∈ RestA then some (eRest ⟨yOf p, hR⟩).1 else none)
    simp only [hyA, ↓reduceDIte]
    change zOf p ∈ some (if hw : yOf p ∈ Set.range wOf
      then (⟨θ.1.toFn (xOf (Classical.choose hw)), _⟩ : B)
      else ⟨zOf (Classical.choose (hyA.resolve_left hw)), _⟩).1
    simp only [hynotW, ↓reduceDIte]
    exact congrArg some ((hz_iff _ _).mpr (Classical.choose_spec hyR))
  have him_union : θ.1.im ∪ φ.1.im = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    by_cases hyθ : y ∈ θ.1.im
    · exact Or.inl hyθ
    · have hy_im : y ∈ partialPermIm lam' := him_lam' ▸ Or.inl ⟨Set.mem_univ y, hyθ⟩
      obtain ⟨u, huv⟩ := mem_partialPermIm_iff.mp hy_im
      exact Or.inr ⟨u, hφext u y huv⟩
  have hθ_ne_φ : θ ≠ φ := fun heq ↦ by
    have him_eq : θ.1.im = Set.univ := by
      rw [← him_union, ← heq, Set.union_self]
    rw [him_eq, Set.sdiff_self, Cardinal.mk_eq_zero] at hθ_compl_card
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne hθ_compl_card
  obtain ⟨k, hk2, hseq₀⟩ := hU₀diam θ φ
  obtain ⟨γ, δ, γ', δ', s, s', h1, h2, h3⟩ :=
    pad_uSeq_two_of_ne hθ_ne_φ hk2 (hseq₀.mono hU₀_sub)
  let toInj : WithOne S → injSubmonoid X :=
    WithOne.recOneCoe 1 fun c ↦ ⟨c.1, hInj c.2⟩
  have hrm_fn : ∀ (a : S) (t : WithOne S) (u : X),
      (rmulOne a t).1.toFn u = (toInj t).1.toFn (a.1.toFn u) := by
    intro a t u
    cases t <;> rfl
  by_cases hinter1 : (γ.1.1.im ∩ δ.1.1.im).Nonempty
  · let p₁ : InterPair := ⟨(γ, δ), hinter1⟩
    have hstep_mid : (toInj s').1.toFn (γ'.1.1.toFn (yOf p₁)) =
        (toInj s').1.toFn (δ'.1.1.toFn (wOf p₁)) := by
      calc (toInj s').1.toFn (γ'.1.1.toFn (yOf p₁))
          = (rmulOne γ'.1 s').1.toFn (yOf p₁) := (hrm_fn γ'.1 s' (yOf p₁)).symm
        _ = (rmulOne δ.1 s).1.toFn (yOf p₁) := by rw [← h2]
        _ = (toInj s).1.toFn (δ.1.1.toFn (yOf p₁)) := hrm_fn δ.1 s (yOf p₁)
        _ = (toInj s).1.toFn (γ.1.1.toFn (xOf p₁)) := by rw [← hxy_eq p₁]
        _ = θ.1.toFn (xOf p₁) := by rw [← hrm_fn γ.1 s, h1]
        _ = φ.1.toFn (wOf p₁) := (hφ_w p₁).symm
        _ = (toInj s').1.toFn (δ'.1.1.toFn (wOf p₁)) := by rw [← h3, hrm_fn]
    have hγ'δ' : γ'.1.1.toFn (yOf p₁) = δ'.1.1.toFn (wOf p₁) := (toInj s').2 hstep_mid
    have hinter2 : (γ'.1.1.im ∩ δ'.1.1.im).Nonempty :=
      ⟨γ'.1.1.toFn (yOf p₁), ⟨yOf p₁, rfl⟩, ⟨wOf p₁, hγ'δ'.symm⟩⟩
    let p₂ : InterPair := ⟨(γ', δ'), hinter2⟩
    have hex_bad : ∃ w : X, p₂.1.1.1.1.toFn (yOf p₁) = p₂.1.2.1.1.toFn w := ⟨wOf p₁, hγ'δ'⟩
    have hw_eq : Classical.choose hex_bad = wOf p₁ :=
      (hInj δ'.1.2) ((Classical.choose_spec hex_bad).symm.trans hγ'δ')
    have hw_in_bad : wOf p₁ ∈ badCell (p₁, p₂) := by
      dsimp only [badCell]
      simp only [hex_bad, ↓reduceDIte, Set.mem_singleton_iff, hw_eq]
    exact hw_not_forbid p₁ (Or.inr (Set.mem_iUnion.mpr ⟨(p₁, p₂), hw_in_bad⟩))
  · by_cases hinter2 : (γ'.1.1.im ∩ δ'.1.1.im).Nonempty
    · let p₂ : InterPair := ⟨(γ', δ'), hinter2⟩
      obtain ⟨x, hxθ⟩ := hz_mem_im p₂
      have hstep_left : (toInj s).1.toFn (γ.1.1.toFn x) =
          (toInj s).1.toFn (δ.1.1.toFn (xOf p₂)) := by
        calc (toInj s).1.toFn (γ.1.1.toFn x)
            = θ.1.toFn x := by rw [← hrm_fn γ.1 s, h1]
          _ = zOf p₂ := hxθ
          _ = φ.1.toFn (yOf p₂) := (hφ_y p₂).symm
          _ = (toInj s').1.toFn (δ'.1.1.toFn (yOf p₂)) := by rw [← h3, hrm_fn]
          _ = (toInj s').1.toFn (γ'.1.1.toFn (xOf p₂)) := by rw [← hxy_eq p₂]
          _ = (toInj s).1.toFn (δ.1.1.toFn (xOf p₂)) := by rw [← hrm_fn γ'.1 s', ← h2, hrm_fn]
      have hγδ : γ.1.1.toFn x = δ.1.1.toFn (xOf p₂) := (toInj s).2 hstep_left
      exact hinter1 ⟨γ.1.1.toFn x, ⟨x, rfl⟩, ⟨xOf p₂, hγδ.symm⟩⟩
    · obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
      let z := (rmulOne δ.1 s).1.toFn u₀
      have hz_not_θ : z ∉ θ.1.im := by
        rintro ⟨x, hx⟩
        rw [← h1] at hx
        have heq := (toInj s).2 ((hrm_fn γ.1 s x).symm.trans (hx.trans (hrm_fn δ.1 s u₀)))
        exact hinter1 ⟨γ.1.1.toFn x, ⟨x, rfl⟩, ⟨u₀, heq.symm⟩⟩
      have hz_not_φ : z ∉ φ.1.im := by
        rintro ⟨y, hy⟩
        have hz_eq : z = (rmulOne γ'.1 s').1.toFn u₀ :=
          congrFun (congrArg (Transf.toFn ∘ Subtype.val) h2) u₀
        rw [← h3] at hy
        have heq := (toInj s').2
          ((hrm_fn γ'.1 s' u₀).symm.trans (hz_eq.symm.trans (hy.symm.trans (hrm_fn δ'.1 s' y))))
        exact hinter2 ⟨γ'.1.1.toFn u₀, ⟨u₀, rfl⟩, ⟨y, heq.symm⟩⟩
      have hz_univ : z ∈ θ.1.im ∪ φ.1.im := him_union ▸ Set.mem_univ z
      exact hz_univ.elim hz_not_θ hz_not_φ

/-- Proposition `\label{prop:Inj,BL}` (`main.tex:827-835`): for a subsemigroup
$S \le \mathcal{I}\mathit{nj}_X$, the following four conditions are equivalent:
(1) $S$ is $|X|$-transitive, $\omega_S^r$ is f.g., and $D_r(S) \in \{3, 4\}$;
(2) $S$ is $|X|$-transitive and $\omega_S^r$ is f.g.;
(3) $S$ is $|X|$-transitive, $S^r$ is f.g., and $S \cap \mathcal{BL}_X \neq \emptyset$;
(4) $S^r$ is f.g. and $\mathcal{BL}_X \le S$. -/
theorem injSubmonoid_subsemigroup_rightDiameter_tfae {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup) :
    List.TFAE
      [IsCardTransitive S (#X) ∧ IsRightUniversalFG S ∧
        (rightDiameter S = 3 ∨ rightDiameter S = 4),
       IsCardTransitive S (#X) ∧ IsRightUniversalFG S,
       IsCardTransitive S (#X) ∧ IsRightIdealFG S ∧
        ((S : Set (Transf X)) ∩ (baerLevi X : Set (Transf X))).Nonempty,
       IsRightIdealFG S ∧ baerLevi X ≤ S] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.1, h.2.1⟩
  tfae_have 2 → 3 := by
    rintro ⟨hTr, hFG⟩
    have : Nontrivial S := (hTr.isFinitelyTransitive (Cardinal.aleph0_le_mk X)).nontrivial
    refine ⟨hTr, isRightIdealFG_of_isRightUniversalFG hFG, ?_⟩
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hdisj : ∀ α ∈ S, α ∉ baerLevi X := fun α hα hBL ↦ by
      have : α ∈ (∅ : Set (Transf X)) := hnot ▸ ⟨hα, hBL⟩
      exact this
    have hTr0 : IsCardTransitive S ℵ₀ :=
      isCardTransitive_iff_forall_le.mp hTr ℵ₀ (Cardinal.aleph0_le_mk X)
    exact (not_isRightUniversalFG_of_aleph0_transitive_le_inj_disjoint_baerLevi hInj hdisj hTr0).2.1
      hFG
  tfae_have 3 → 4 := by
    rintro ⟨hTr, hIdFG, ⟨α, hαS, hαBL⟩⟩
    refine ⟨hIdFG, fun β hβBL ↦ ?_⟩
    classical
    let lam : PartialPerm X :=
      ⟨{ toFun := fun y ↦ if hy : y ∈ α.im then some (β.toFn (Classical.choose hy)) else none
         invFun := fun z ↦ if hz : z ∈ β.im then some (α.toFn (Classical.choose hz)) else none
         inv := fun y z ↦ by
           constructor
           · intro h
             split_ifs at h with hz
             obtain rfl := Option.some.inj h
             have hy : α.toFn (Classical.choose hz) ∈ α.im := ⟨Classical.choose hz, rfl⟩
             simp only [hy, ↓reduceDIte]
             rw [hαBL.1 (Classical.choose_spec hy), Classical.choose_spec hz]
           · intro h
             split_ifs at h with hy
             obtain rfl := Option.some.inj h
             have hz : β.toFn (Classical.choose hy) ∈ β.im := ⟨Classical.choose hy, rfl⟩
             simp only [hz, ↓reduceDIte]
             rw [hβBL.1 (Classical.choose_spec hz), Classical.choose_spec hy] }⟩
    have hdom : partialPermDom lam = α.im := by
      ext y
      change (if hy : y ∈ α.im then some (β.toFn (Classical.choose hy)) else none).isSome = true ↔
        y ∈ α.im
      split_ifs with hy
      · exact ⟨fun _ ↦ hy, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ absurd h hy⟩
    have him : partialPermIm lam = β.im := by
      ext z
      rw [mem_partialPermIm_iff]
      constructor
      · rintro ⟨y, hyz⟩
        change z ∈ (if hy : y ∈ α.im then some (β.toFn (Classical.choose hy)) else none) at hyz
        split_ifs at hyz with hy
        · obtain rfl := Option.some.inj hyz
          exact ⟨Classical.choose hy, rfl⟩
        · cases hyz
      · rintro ⟨x, rfl⟩
        refine ⟨α.toFn x, ?_⟩
        have hy : α.toFn x ∈ α.im := ⟨x, rfl⟩
        change β.toFn x ∈ (if h : α.toFn x ∈ α.im then some (β.toFn (Classical.choose h)) else none)
        simp only [hy, ↓reduceDIte]
        exact congrArg (some ∘ β.toFn) (hαBL.1 (Classical.choose_spec hy))
    obtain ⟨γ, hγS, hγext⟩ := hTr lam
      ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
      (hdom ▸ hαBL.2) (him ▸ hβBL.2)
    have hmul : α * γ = β := by
      ext x
      change γ.toFn (α.toFn x) = β.toFn x
      apply hγext
      have hy : α.toFn x ∈ α.im := ⟨x, rfl⟩
      change β.toFn x ∈ (if h : α.toFn x ∈ α.im then some (β.toFn (Classical.choose h)) else none)
      simp only [hy, ↓reduceDIte]
      exact congrArg (some ∘ β.toFn) (hαBL.1 (Classical.choose_spec hy))
    exact hmul ▸ S.mul_mem hαS hγS
  tfae_have 4 → 1 := by
    rintro ⟨hIdFG, hBL⟩
    have hTr : IsCardTransitive S (#X) := (isCardTransitive_baerLevi X).mono hBL
    obtain ⟨V, hVfin, hVgen⟩ := isRightIdealFG_iff.mp hIdFG
    let haS : hatAlpha X ∈ S := hBL (hatAlpha_mem_baerLevi X)
    let hbS : hatBeta X ∈ S := hBL (hatBeta_mem_baerLevi X)
    let W : Set S := V ∪ {⟨hatAlpha X, haS⟩, ⟨hatBeta X, hbS⟩}
    have hWfin : W.Finite :=
      hVfin.union ((Set.finite_singleton _).insert _)
    have haW : (⟨hatAlpha X, haS⟩ : S) ∈ W := Or.inr (Or.inl rfl)
    have hbW : (⟨hatBeta X, hbS⟩ : S) ∈ W := Or.inr (Or.inr rfl)
    have hrm_BL : ∀ {u : S} (_ : u.1 ∈ baerLevi X) (t : WithOne S),
        (rmulOne u t).1 ∈ baerLevi X := fun {u} hu t ↦ by
      cases t with
      | one => exact hu
      | coe c => exact mul_mem_baerLevi_of_inj hu.1 (hInj c.2) (Or.inl hu)
    have hseq4 : ∀ θ φ : S, ∃ k ≤ 4, USeq (W ×ˢ W) k θ φ := by
      intro θ φ
      obtain ⟨g, hgV, s, hgs⟩ := isRightGenSet_iff.mp hVgen θ
      obtain ⟨d, hdV, t, hdt⟩ := isRightGenSet_iff.mp hVgen φ
      let θ' : S := rmulOne ⟨hatAlpha X, haS⟩ s
      have hθ'BL : θ'.1 ∈ baerLevi X := hrm_BL (hatAlpha_mem_baerLevi X) s
      have hstep1 : USeqStep (W ×ˢ W) θ θ' :=
        uSeqStep_iff.mpr ⟨g, ⟨hatAlpha X, haS⟩, s, Or.inl ⟨Or.inl hgV, haW⟩, hgs, rfl⟩
      let φ₁ : S := rmulOne ⟨hatAlpha X, haS⟩ t
      let φ₂ : S := rmulOne ⟨hatBeta X, hbS⟩ t
      have hφ₁BL : φ₁.1 ∈ baerLevi X := hrm_BL (hatAlpha_mem_baerLevi X) t
      have hφ₂BL : φ₂.1 ∈ baerLevi X := hrm_BL (hatBeta_mem_baerLevi X) t
      have hdisj_φ : Disjoint φ₁.1.im φ₂.1.im := by
        cases t with
        | one => exact disjoint_im_hatAlpha_hatBeta X
        | coe τ =>
          rw [Set.disjoint_left]
          rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
          have heq := (hInj τ.2) hx₂
          exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) ⟨x₁, rfl⟩ ⟨x₂, heq⟩
      have hsub_compl : Set.univ \ θ'.1.im ⊆
          (Set.univ \ (θ'.1.im ∪ φ₁.1.im)) ∪ (Set.univ \ (θ'.1.im ∪ φ₂.1.im)) := by
        intro z hz
        by_cases hz₁ : z ∈ φ₁.1.im
        · refine Or.inr ⟨Set.mem_univ z, fun h ↦ h.elim hz.2 ?_⟩
          intro hz₂
          exact Set.disjoint_left.mp hdisj_φ hz₁ hz₂
        · exact Or.inl ⟨Set.mem_univ z, fun h ↦ h.elim hz.2 hz₁⟩
      have hmax : #X ≤ #(↑(Set.univ \ (θ'.1.im ∪ φ₁.1.im))) +
          #(↑(Set.univ \ (θ'.1.im ∪ φ₂.1.im))) := by
        calc #X = #(↑(Set.univ \ θ'.1.im)) := hθ'BL.2.symm
          _ ≤ _ := (Cardinal.mk_subtype_mono hsub_compl).trans (Cardinal.mk_union_le _ _)
      have hchoice : #(↑(Set.univ \ (θ'.1.im ∪ φ₁.1.im))) = #X ∨
          #(↑(Set.univ \ (θ'.1.im ∪ φ₂.1.im))) = #X := by
        by_contra hboth
        push Not at hboth
        have hlt₁ : #(↑(Set.univ \ (θ'.1.im ∪ φ₁.1.im))) < #X :=
          lt_of_le_of_ne
            ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hboth.1
        have hlt₂ : #(↑(Set.univ \ (θ'.1.im ∪ φ₂.1.im))) < #X :=
          lt_of_le_of_ne
            ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hboth.2
        exact (hmax.trans_lt
          (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) hlt₁ hlt₂)).false
      rcases hchoice with hc₁ | hc₂
      · have hmid : USeq (W ×ˢ W) 2 θ' φ₁ :=
          ((exists_strictHatRightSeq_two_baerLevi ⟨θ'.1, hθ'BL⟩ ⟨φ₁.1, hφ₁BL⟩ hc₁).mono
            hBL).toUSeq.mono (by rintro _ rfl; exact ⟨haW, hbW⟩)
        have hstep4 : USeqStep (W ×ˢ W) φ₁ φ :=
          uSeqStep_iff.mpr ⟨⟨hatAlpha X, haS⟩, d, t, Or.inl ⟨haW, Or.inl hdV⟩, rfl, hdt⟩
        exact ⟨4, le_rfl, USeq.step hstep1 (hmid.trans (USeq.single hstep4))⟩
      · have hmid : USeq (W ×ˢ W) 2 θ' φ₂ :=
          ((exists_strictHatRightSeq_two_baerLevi ⟨θ'.1, hθ'BL⟩ ⟨φ₂.1, hφ₂BL⟩ hc₂).mono
            hBL).toUSeq.mono (by rintro _ rfl; exact ⟨haW, hbW⟩)
        have hstep4 : USeqStep (W ×ˢ W) φ₂ φ :=
          uSeqStep_iff.mpr ⟨⟨hatBeta X, hbS⟩, d, t, Or.inl ⟨hbW, Or.inl hdV⟩, rfl, hdt⟩
        exact ⟨4, le_rfl, USeq.step hstep1 (hmid.trans (USeq.single hstep4))⟩
    have hWgen : IsRightUniversalGen S (W ×ˢ W) :=
      isRightUniversalGen_iff.mpr fun θ φ ↦ let ⟨k, _, hk⟩ := hseq4 θ φ; ⟨k, hk⟩
    have hFG : IsRightUniversalFG S := ⟨W ×ˢ W, hWfin.prod hWfin, hWgen⟩
    have hle4 : rightDiameter S ≤ 4 :=
      rightDiameter_le_nat_iff.mpr ⟨W ×ˢ W, hWfin.prod hWfin, hWgen, hseq4⟩
    have hge3 : (3 : ℕ∞) ≤ rightDiameter S := three_le_rightDiameter_of_baerLevi_le_inj hInj hBL
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hle4.trans_lt (ENat.natCast_lt_top 4)).ne
    rw [← hd] at hge3 hle4 ⊢
    have hd3 : 3 ≤ d := by exact_mod_cast hge3
    have hd4 : d ≤ 4 := by exact_mod_cast hle4
    have hd_or : d = 3 ∨ d = 4 := by omega
    exact ⟨hTr, hFG, hd_or.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  tfae_finish

/-! ### Theorem `\label{thm:BL}` (`main.tex:903-927`) -/

/-- For any subsemigroup $S \le \mathcal{I}\mathit{nj}_X$, $S \setminus \mathcal{BL}_X$ is a
(possibly empty) subsemigroup of $\mathcal{T}_X$ (`main.tex:903`). -/
def diffBaerLeviSubsemigroup {X : Type u} [Infinite X] (S : Subsemigroup (Transf X))
    (hInj : S ≤ (injSubmonoid X).toSubsemigroup) : Subsemigroup (Transf X) where
  carrier := (S : Set (Transf X)) \ (baerLevi X : Set (Transf X))
  mul_mem' {α β} hα hβ := ⟨S.mul_mem hα.1 hβ.1, fun hBL ↦ by
    have hαK := (mem_kSubmonoid_and_inj_iff.mpr ⟨hInj hα.1, hα.2⟩).1
    have hβK := (mem_kSubmonoid_and_inj_iff.mpr ⟨hInj hβ.1, hβ.2⟩).1
    exact ((mem_kSubmonoid_and_inj_iff.mp
      ⟨(kSubmonoid X).mul_mem hαK hβK, (injSubmonoid X).mul_mem (hInj hα.1) (hInj hβ.1)⟩).2) hBL⟩

/-- If $S \le \mathcal{I}\mathit{nj}_X$ has $S \setminus \mathcal{BL}_X$ finite, then every
$\alpha \in S \setminus \mathcal{BL}_X$ belongs to $\mathcal{S}_X$ and has finite order with
$1 \in S \setminus \mathcal{BL}_X$ (`main.tex:903`). -/
theorem mem_symSubmonoid_and_inv_mem_of_finite_diffBaerLevi {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (hfin : ((S : Set (Transf X)) \ (baerLevi X : Set (Transf X))).Finite)
    {α : Transf X} (hα : α ∈ (S : Set (Transf X)) \ (baerLevi X : Set (Transf X))) :
    α ∈ symSubmonoid X ∧ (1 : Transf X) ∈ (S : Set (Transf X)) \ (baerLevi X : Set (Transf X)) := by
  let D := diffBaerLeviSubsemigroup S hInj
  have hαD : α ∈ (D : Set (Transf X)) := hα
  have hpow_mem_D : ∀ r : ℕ, 1 ≤ r → α ^ r ∈ (D : Set (Transf X)) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r' ih =>
      cases r' with
      | zero => simpa only [Nat.zero_add, pow_one] using hαD
      | succ r'' =>
        rw [pow_succ]
        exact D.mul_mem (ih (Nat.succ_le_succ (Nat.zero_le r''))) hαD
  have : Finite D := hfin.to_subtype
  have hpow_not_inj : ¬ Function.Injective
      (fun n : ℕ ↦ (⟨α ^ (n + 1), hpow_mem_D (n + 1) (Nat.succ_pos n)⟩ : D)) := fun hinj ↦ by
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.not_injective_iff] at hpow_not_inj
  obtain ⟨m, n, hmn_eq, hmn_ne⟩ := hpow_not_inj
  have hval : α ^ (m + 1) = α ^ (n + 1) := Subtype.ext_iff.mp hmn_eq
  have hex_pos : ∃ p k : ℕ, 1 ≤ k ∧ (⟨α, hInj hα.1⟩ : injSubmonoid X) ^ (p + 1) =
      (⟨α, hInj hα.1⟩ : injSubmonoid X) ^ (p + 1 + k) := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · refine ⟨m, n - m, by omega, Subtype.ext ?_⟩
      change α ^ (m + 1) = α ^ (m + 1 + (n - m))
      have : m + 1 + (n - m) = n + 1 := by omega
      rw [this, hval]
    · exact absurd heq hmn_ne
    · refine ⟨n, m - n, by omega, Subtype.ext ?_⟩
      change α ^ (n + 1) = α ^ (n + 1 + (m - n))
      have : n + 1 + (m - n) = m + 1 := by omega
      rw [this, hval.symm]
  obtain ⟨p, k, hk1, hpow_eq⟩ := hex_pos
  let αI : injSubmonoid X := ⟨α, hInj hα.1⟩
  have hcancel : ∀ q : ℕ, αI ^ q = αI ^ (q + k) → (1 : injSubmonoid X) = αI ^ k := by
    intro q
    induction q with
    | zero => simp
    | succ q' ih =>
      intro hq
      apply ih
      apply injSubmonoid_mul_right_cancel (α := αI)
      simpa [pow_succ, mul_assoc, Nat.succ_add] using hq
  have hone_pow : (1 : Transf X) = α ^ k := Subtype.ext_iff.mp (hcancel (p + 1) hpow_eq)
  have hone_D : (1 : Transf X) ∈ (D : Set (Transf X)) := hone_pow.symm ▸ hpow_mem_D k hk1
  have hsurj : Function.Surjective α.toFn := by
    intro y
    refine ⟨(α ^ (k - 1)).toFn y, ?_⟩
    have hmul : α ^ (k - 1) * α = 1 := by
      rw [← pow_succ, show k - 1 + 1 = k from by omega, ← hone_pow]
    exact congrFun (congrArg Transf.toFn hmul) y
  exact ⟨⟨hInj hα.1, hsurj⟩, hone_D⟩

/-- Theorem `\label{thm:BL}` (`main.tex:906-909`): if $\mathcal{BL}_X \le S \le
\mathcal{I}\mathit{nj}_X$ and $S \setminus \mathcal{BL}_X$ is finite, then $\omega_S^r$ is finitely
generated and $D_r(S) = 3$. -/
theorem rightDiameter_eq_three_of_baerLevi_le_finite_diff {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hBL : baerLevi X ≤ S)
    (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (hfin : ((S : Set (Transf X)) \ (baerLevi X : Set (Transf X))).Finite) :
    IsRightUniversalFG S ∧ rightDiameter S = 3 := by
  let haS : hatAlpha X ∈ S := hBL (hatAlpha_mem_baerLevi X)
  let hbS : hatBeta X ∈ S := hBL (hatBeta_mem_baerLevi X)
  let D : Set S := { u : S | u.1 ∉ baerLevi X }
  have hDfin : D.Finite := by
    refine (hfin.preimage (Subtype.val_injective.injOn)).subset fun u hu ↦ ⟨u.2, hu⟩
  let V : Set S := D ∪ {⟨hatAlpha X, haS⟩, ⟨hatBeta X, hbS⟩}
  have hVfin : V.Finite := hDfin.union ((Set.finite_singleton _).insert _)
  have haV : (⟨hatAlpha X, haS⟩ : S) ∈ V := Or.inr (Or.inl rfl)
  have hbV : (⟨hatBeta X, hbS⟩ : S) ∈ V := Or.inr (Or.inr rfl)
  have hliftBL : ∀ {x y : S} (hx : x.1 ∈ baerLevi X) (hy : y.1 ∈ baerLevi X),
      #(↑(Set.univ \ (x.1.im ∪ y.1.im))) = #X → USeq (V ×ˢ V) 2 x y :=
    fun {x y} hx hy hc ↦
      ((exists_strictHatRightSeq_two_baerLevi ⟨x.1, hx⟩ ⟨y.1, hy⟩ hc).mono hBL).toUSeq.mono
        (by rintro _ rfl; exact ⟨haV, hbV⟩)
  have hbl_to_diff : ∀ {θ φ : S}, θ.1 ∈ baerLevi X → φ.1 ∉ baerLevi X → USeq (V ×ˢ V) 3 θ φ := by
    intro θ φ hθ hφ
    have hsub : Set.univ \ θ.1.im ⊆
        (Set.univ \ (θ.1.im ∪ (hatAlpha X).im)) ∪ (Set.univ \ (θ.1.im ∪ (hatBeta X).im)) := by
      intro z hz
      by_cases hza : z ∈ (hatAlpha X).im
      · refine Or.inr ⟨Set.mem_univ z, fun h ↦ h.elim hz.2 fun hzb ↦ ?_⟩
        exact Set.disjoint_left.mp (disjoint_im_hatAlpha_hatBeta X) hza hzb
      · exact Or.inl ⟨Set.mem_univ z, fun h ↦ h.elim hz.2 hza⟩
    have hmax : #X ≤ #(↑(Set.univ \ (θ.1.im ∪ (hatAlpha X).im))) +
        #(↑(Set.univ \ (θ.1.im ∪ (hatBeta X).im))) := by
      calc #X = #(↑(Set.univ \ θ.1.im)) := hθ.2.symm
        _ ≤ _ := (Cardinal.mk_subtype_mono hsub).trans (Cardinal.mk_union_le _ _)
    have hchoice : #(↑(Set.univ \ (θ.1.im ∪ (hatAlpha X).im))) = #X ∨
        #(↑(Set.univ \ (θ.1.im ∪ (hatBeta X).im))) = #X := by
      by_contra hboth
      push Not at hboth
      have h1 : #(↑(Set.univ \ (θ.1.im ∪ (hatAlpha X).im))) < #X :=
        lt_of_le_of_ne
          ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hboth.1
      have h2 : #(↑(Set.univ \ (θ.1.im ∪ (hatBeta X).im))) < #X :=
        lt_of_le_of_ne
          ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hboth.2
      exact (hmax.trans_lt (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) h1 h2)).false
    rcases hchoice with hcA | hcB
    · have h2 := hliftBL (y := ⟨hatAlpha X, haS⟩) hθ (hatAlpha_mem_baerLevi X) hcA
      have h1 : USeq (V ×ˢ V) 1 ⟨hatAlpha X, haS⟩ φ :=
        USeq.single (uSeqStep_iff.mpr ⟨⟨hatAlpha X, haS⟩, φ, 1, Or.inl ⟨haV, Or.inl hφ⟩, rfl, rfl⟩)
      exact h2.trans h1
    · have h2 := hliftBL (y := ⟨hatBeta X, hbS⟩) hθ (hatBeta_mem_baerLevi X) hcB
      have h1 : USeq (V ×ˢ V) 1 ⟨hatBeta X, hbS⟩ φ :=
        USeq.single (uSeqStep_iff.mpr ⟨⟨hatBeta X, hbS⟩, φ, 1, Or.inl ⟨hbV, Or.inl hφ⟩, rfl, rfl⟩)
      exact h2.trans h1
  have hseq3 : ∀ θ φ : S, ∃ k ≤ 3, USeq (V ×ˢ V) k θ φ := by
    intro θ φ
    by_cases hθ : θ.1 ∈ baerLevi X
    · by_cases hφ : φ.1 ∈ baerLevi X
      · by_cases hc : #(↑(Set.univ \ (θ.1.im ∪ φ.1.im))) = #X
        · exact ⟨2, by omega, hliftBL hθ hφ hc⟩
        · have hclt : #(↑(Set.univ \ (θ.1.im ∪ φ.1.im))) < #X :=
            lt_of_le_of_ne
              ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ) hc
          let Y : Set X := φ.1.im \ θ.1.im
          have hY_eq : (Set.univ \ θ.1.im) \ (Set.univ \ (θ.1.im ∪ φ.1.im)) = Y := by
            ext z
            simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or, not_and,
              Classical.not_not, Y]
            tauto
          have hY_card : #Y = #X := by
            rw [← hY_eq]
            exact (card_diff_eq_of_lt (hθ.2 ▸ Cardinal.aleph0_le_mk X)
              (hθ.2.symm ▸ hclt)).trans hθ.2
          obtain ⟨W₁, W₂, hdisjW, hunionW, hW₁, hW₂⟩ :=
            exists_disjoint_union_eq_card (S := Y) (q := #X)
              (hY_card ▸ Cardinal.aleph0_le_mk X) (hY_card ▸ le_rfl)
          rw [hY_card] at hW₁
          have e : X ≃ W₁ := Classical.choice (Cardinal.eq.mp hW₁.symm)
          let lam : Transf X := Transf.ofFn fun x ↦ (e x).1
          have hlam_inj : Function.Injective lam.toFn := Subtype.val_injective.comp e.injective
          have hlam_im : lam.im = W₁ := by
            ext z
            simp only [Transf.im_def, lam, Transf.toFn_ofFn, Set.mem_range]
            exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
          have hW₁_Y : W₁ ⊆ Y := fun z hz ↦ hunionW ▸ Or.inl hz
          have hW₂_Y : W₂ ⊆ Y := fun z hz ↦ hunionW ▸ Or.inr hz
          have hW₂_compl : W₂ ⊆ Set.univ \ (θ.1.im ∪ W₁) := fun z hzW₂ ↦
            ⟨Set.mem_univ z, fun h ↦ h.elim (hW₂_Y hzW₂).2
              (fun hzW₁ ↦ Set.disjoint_left.mp hdisjW hzW₁ hzW₂)⟩
          have hlam_BL : lam ∈ baerLevi X := ⟨hlam_inj, le_antisymm
            ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
            (hW₂ ▸ Cardinal.mk_subtype_mono (hW₂_compl.trans <|
              Set.sdiff_subset_sdiff_right (hlam_im ▸ Set.subset_union_right)))⟩
          have hdisj_θlam : Disjoint θ.1.im lam.im := by
            rw [hlam_im, Set.disjoint_left]
            intro z hzθ hzW₁
            exact (hW₁_Y hzW₁).2 hzθ
          have hγ_BL : hatGamma θ.1 lam ∈ baerLevi X :=
            ⟨hatGamma_injective_of_disjoint hθ.1 hlam_inj hdisj_θlam, le_antisymm
              ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
              (hW₂ ▸ Cardinal.mk_subtype_mono (hW₂_compl.trans <| by
                rw [im_hatGamma, hlam_im]))⟩
          let lamS : S := ⟨lam, hBL hlam_BL⟩
          let γS : S := ⟨hatGamma θ.1 lam, hBL hγ_BL⟩
          have hstep1 : USeqStep (V ×ˢ V) θ lamS :=
            uSeqStep_iff.mpr ⟨⟨hatAlpha X, haS⟩, ⟨hatBeta X, hbS⟩, WithOne.coe γS,
              Or.inl ⟨haV, hbV⟩, Subtype.ext (hatAlpha_mul_hatGamma θ.1 lam),
              Subtype.ext (hatBeta_mul_hatGamma θ.1 lam)⟩
          have hunion_lamφ : lam.im ∪ φ.1.im = φ.1.im :=
            Set.union_eq_right.mpr ((hlam_im ▸ hW₁_Y).trans Set.sdiff_subset)
          have hc_lamφ : #(↑(Set.univ \ (lamS.1.im ∪ φ.1.im))) = #X := by
            change #(↑(Set.univ \ (lam.im ∪ φ.1.im))) = #X
            rw [hunion_lamφ]
            exact hφ.2
          exact ⟨3, le_rfl, USeq.step hstep1 (hliftBL hlam_BL hφ hc_lamφ)⟩
      · exact ⟨3, le_rfl, hbl_to_diff hθ hφ⟩
    · by_cases hφ : φ.1 ∈ baerLevi X
      · exact ⟨3, le_rfl, (hbl_to_diff hφ hθ).symm⟩
      · exact ⟨1, by omega, USeq.single (uSeqStep_iff.mpr
          ⟨θ, φ, 1, Or.inl ⟨Or.inl hθ, Or.inl hφ⟩, rfl, rfl⟩)⟩
  have hVgen : IsRightUniversalGen S (V ×ˢ V) :=
    isRightUniversalGen_iff.mpr fun θ φ ↦ let ⟨k, _, hk⟩ := hseq3 θ φ; ⟨k, hk⟩
  have hFG : IsRightUniversalFG S := ⟨V ×ˢ V, hVfin.prod hVfin, hVgen⟩
  have hle3 : rightDiameter S ≤ 3 :=
    rightDiameter_le_nat_iff.mpr ⟨V ×ˢ V, hVfin.prod hVfin, hVgen, hseq3⟩
  have hge3 : (3 : ℕ∞) ≤ rightDiameter S := three_le_rightDiameter_of_baerLevi_le_inj hInj hBL
  exact ⟨hFG, le_antisymm hle3 hge3⟩

/-- $\mathcal{BL}_X$ has finitely generated universal right congruence and right diameter `3`
(`\label{thm:BL}`, `main.tex:908`). -/
theorem rightDiameter_baerLevi (X : Type u) [Infinite X] :
    IsRightUniversalFG (baerLevi X) ∧ rightDiameter (baerLevi X) = 3 :=
  rightDiameter_eq_three_of_baerLevi_le_finite_diff le_rfl (fun _ hα ↦ hα.1)
    (by rw [Set.sdiff_self]; exact Set.finite_empty)

/-- $\mathcal{BL}_X^1$ has finitely generated universal right congruence and right diameter `3`
(`\label{thm:BL}`, `main.tex:908`). -/
theorem rightDiameter_baerLeviWithOne (X : Type u) [Infinite X] :
    IsRightUniversalFG (baerLeviWithOne X) ∧ rightDiameter (baerLeviWithOne X) = 3 := by
  have hInj : (baerLeviWithOne X).toSubsemigroup ≤ (injSubmonoid X).toSubsemigroup := by
    rintro α (rfl | hα)
    · exact Function.injective_id
    · exact hα.1
  have hfin : (((baerLeviWithOne X).toSubsemigroup : Set (Transf X)) \
      (baerLevi X : Set (Transf X))).Finite :=
    (Set.finite_singleton (1 : Transf X)).subset fun α hα ↦
      hα.1.resolve_right hα.2
  exact rightDiameter_eq_three_of_baerLevi_le_finite_diff (fun _ hα ↦ Or.inr hα) hInj hfin

/-- For any finite subgroup $G \le \mathcal{S}_X$, $G \cup \mathcal{BL}_X$ has finitely generated
universal right congruence and right diameter `3`. -/
theorem rightDiameter_groupUnionBaerLevi_of_finite (X : Type u) [Infinite X]
    (G : Subgroup (symSubmonoid X)) [Finite G] :
    IsRightUniversalFG (groupUnionBaerLevi X G) ∧
      rightDiameter (groupUnionBaerLevi X G) = 3 := by
  have hInj : (groupUnionBaerLevi X G).toSubsemigroup ≤ (injSubmonoid X).toSubsemigroup := by
    rintro α (⟨g, _, rfl⟩ | hα)
    · exact g.2.injective
    · exact hα.1
  have hfin : (((groupUnionBaerLevi X G).toSubsemigroup : Set (Transf X)) \
      (baerLevi X : Set (Transf X))).Finite := by
    refine (Set.finite_range fun g : G ↦ g.1.1).subset ?_
    rintro α ⟨hα, hnotBL⟩
    obtain ⟨g, hgG, rfl⟩ := hα.resolve_right hnotBL
    exact ⟨⟨g, hgG⟩, rfl⟩
  exact rightDiameter_eq_three_of_baerLevi_le_finite_diff (fun _ hα ↦ Or.inr hα) hInj hfin

/-! ### Proposition `\label{prop:S,Inj}` and Theorems `\label{thm:S,Inj}`, `\label{thm:Sym,Inj}` -/

private lemma pad_uSeq_three_of_ne {S : Type*} [Semigroup S] {V : Set S} {k : ℕ} {θ φ : S}
    (hne : θ ≠ φ) (hk : k ≤ 3) (hseq : USeq (V ×ˢ V) k θ φ) :
    ∃ α₁ β₁ α₂ β₂ α₃ β₃ : V, ∃ g₁ g₂ g₃ : WithOne S,
      rmulOne α₁.1 g₁ = θ ∧
      rmulOne β₁.1 g₁ = rmulOne α₂.1 g₂ ∧
      rmulOne β₂.1 g₂ = rmulOne α₃.1 g₃ ∧
      rmulOne β₃.1 g₃ = φ := by
  cases k with
  | zero => exact absurd (uSeq_zero_iff.mp hseq) hne
  | succ m =>
    obtain ⟨ψ₁, hs1, ht1⟩ := uSeq_succ_iff.mp hseq
    obtain ⟨u₁, v₁, g₁, huv₁, hu₁, hv₁⟩ := uSeqStep_iff.mp hs1
    have hu₁V : u₁ ∈ V := huv₁.elim And.left And.right
    have hv₁V : v₁ ∈ V := huv₁.elim And.right And.left
    cases m with
    | zero =>
      obtain rfl : ψ₁ = φ := uSeq_zero_iff.mp ht1
      exact ⟨⟨u₁, hu₁V⟩, ⟨v₁, hv₁V⟩, ⟨v₁, hv₁V⟩, ⟨v₁, hv₁V⟩, ⟨v₁, hv₁V⟩, ⟨v₁, hv₁V⟩,
        g₁, g₁, g₁, hu₁, rfl, rfl, hv₁⟩
    | succ m' =>
      obtain ⟨ψ₂, hs2, ht2⟩ := uSeq_succ_iff.mp ht1
      obtain ⟨u₂, v₂, g₂, huv₂, hu₂, hv₂⟩ := uSeqStep_iff.mp hs2
      have hu₂V : u₂ ∈ V := huv₂.elim And.left And.right
      have hv₂V : v₂ ∈ V := huv₂.elim And.right And.left
      cases m' with
      | zero =>
        obtain rfl : ψ₂ = φ := uSeq_zero_iff.mp ht2
        exact ⟨⟨u₁, hu₁V⟩, ⟨v₁, hv₁V⟩, ⟨u₂, hu₂V⟩, ⟨v₂, hv₂V⟩, ⟨v₂, hv₂V⟩, ⟨v₂, hv₂V⟩,
          g₁, g₂, g₂, hu₁, hv₁.trans hu₂.symm, rfl, hv₂⟩
      | succ m'' =>
        have hm''0 : m'' = 0 := by omega
        subst hm''0
        obtain ⟨ψ₃, hs3, ht3⟩ := uSeq_succ_iff.mp ht2
        obtain rfl : ψ₃ = φ := uSeq_zero_iff.mp ht3
        obtain ⟨u₃, v₃, g₃, huv₃, hu₃, hv₃⟩ := uSeqStep_iff.mp hs3
        have hu₃V : u₃ ∈ V := huv₃.elim And.left And.right
        have hv₃V : v₃ ∈ V := huv₃.elim And.right And.left
        exact ⟨⟨u₁, hu₁V⟩, ⟨v₁, hv₁V⟩, ⟨u₂, hu₂V⟩, ⟨v₂, hv₂V⟩, ⟨u₃, hu₃V⟩, ⟨v₃, hv₃V⟩,
          g₁, g₂, g₃, hu₁, hv₁.trans hu₂.symm, hv₂.trans hu₃.symm, hv₃⟩

private lemma card_preimage_im_of_inj_not_baerLevi {X : Type u} [Infinite X] {α β : Transf X}
    (hα_inj : Function.Injective α.toFn) (hα_notBL : α ∉ baerLevi X)
    (hβ_inj : Function.Injective β.toFn) :
    #(↑{ x : X | α.toFn x ∈ β.im }) = #X := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ
  · have hαc_lt : #(↑(Set.univ \ α.im)) < #X :=
      lt_of_le_of_ne
        ((Cardinal.mk_subtype_mono (Set.subset_univ _)).trans_eq Cardinal.mk_univ)
        fun hc ↦ hα_notBL ⟨hα_inj, hc⟩
    have hβ_im : #(β.im) = #X := Cardinal.lift_inj.mp (Cardinal.mk_range_eq_of_injective hβ_inj)
    have hdiff_lt : #(↑(β.im \ α.im)) < #(β.im) := by
      rw [hβ_im]
      exact (Cardinal.mk_subtype_mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))).trans_lt
        hαc_lt
    have hinter : #(↑(β.im ∩ α.im)) = #X := by
      have heq : β.im \ (β.im \ α.im) = β.im ∩ α.im := Set.sdiff_sdiff_right_self β.im α.im
      rw [← heq]
      exact (card_diff_eq_of_lt (hβ_im ▸ Cardinal.aleph0_le_mk X) hdiff_lt).trans hβ_im
    rw [← hinter]
    classical
    refine Cardinal.mk_le_of_injective
      (f := fun w : ↑(β.im ∩ α.im) ↦ (⟨Classical.choose w.2.2, ?_⟩ :
        ↑{ x : X | α.toFn x ∈ β.im })) ?_
    · change α.toFn (Classical.choose w.2.2) ∈ β.im
      rw [Classical.choose_spec w.2.2]
      exact w.2.1
    · intro w₁ w₂ hw
      apply Subtype.ext
      have h1 := congrArg (α.toFn ∘ Subtype.val) hw
      dsimp only [Function.comp_apply] at h1
      rw [Classical.choose_spec w₁.2.2, Classical.choose_spec w₂.2.2] at h1
      exact h1

/-- Proposition `\label{prop:S,Inj}` (`main.tex:931-933`): if $S \le \mathcal{I}\mathit{nj}_X$ is a
subsemigroup such that $S \setminus \mathcal{BL}_X$ is finitely transitive and $\omega_S^r$ is
finitely generated, then $D_r(S) \ge 4$. -/
theorem four_le_rightDiameter_of_diffBaerLevi_finitelyTransitive {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (hFT : IsFinitelyTransitive (diffBaerLeviSubsemigroup S hInj))
    (_ : IsRightUniversalFG S) :
    (4 : ℕ∞) ≤ rightDiameter S := by
  by_contra hlt
  push Not at hlt
  have hle3 : rightDiameter S ≤ 3 := by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top 4)).ne
    rw [← hd] at hlt ⊢
    have hd4 : d < 4 := by exact_mod_cast hlt
    exact_mod_cast (by omega : d ≤ 3)
  obtain ⟨U₀, hU₀fin, _, hU₀diam⟩ := rightDiameter_le_nat_iff.mp hle3
  let D := diffBaerLeviSubsemigroup S hInj
  obtain ⟨d₀, hd₀D⟩ := hFT.nonempty
  let V : Set S := supportSet U₀ ∪ {⟨d₀, hd₀D.1⟩}
  have hVfin : V.Finite := (supportSet_finite hU₀fin).union (Set.finite_singleton _)
  have hU₀_sub : U₀ ⊆ V ×ˢ V := fun ⟨x, y⟩ hxy ↦
    ⟨Or.inl (mem_supportSet_iff.mpr ⟨y, Or.inr hxy⟩),
      Or.inl (mem_supportSet_iff.mpr ⟨x, Or.inl hxy⟩)⟩
  have : Finite V := hVfin.to_subtype
  let SixTuple : Type u :=
    { p : V × V × V × V × V × V //
      p.1.1.1 ∉ baerLevi X ∧ p.2.2.2.2.2.1.1 ∉ baerLevi X }
  have : Finite SixTuple := Subtype.finite
  classical
  let n := Nat.card SixTuple
  have eSix : Fin n ≃ SixTuple := (Finite.equivFin SixTuple).symm
  have hstep_pick : ∀ (p : SixTuple) (Used : Set X), Used.Finite →
      ∃ xy : X × X,
        xy.1 ∉ Used ∧ xy.2 ∉ Used ∧ xy.1 ≠ xy.2 ∧
        p.1.1.1.1.toFn xy.1 ∈ p.1.2.1.1.1.im ∧
        p.1.2.2.2.2.2.1.1.toFn xy.2 ∈ p.1.2.2.2.2.1.1.1.im ∧
        ∀ u v : X,
          p.1.2.1.1.1.toFn u = p.1.1.1.1.toFn xy.1 →
          p.1.2.2.2.2.1.1.1.toFn v = p.1.2.2.2.2.2.1.1.toFn xy.2 →
          p.1.2.2.1.1.1.toFn u ≠ p.1.2.2.2.1.1.1.toFn v := by
    intro p Used hUsedFin
    set α₁ := p.1.1.1.1
    set β₁ := p.1.2.1.1.1
    set α₂ := p.1.2.2.1.1.1
    set β₂ := p.1.2.2.2.1.1.1
    set α₃ := p.1.2.2.2.2.1.1.1
    set β₃ := p.1.2.2.2.2.2.1.1
    have hX1 : #(↑{ x : X | α₁.toFn x ∈ β₁.im }) = #X :=
      card_preimage_im_of_inj_not_baerLevi (hInj p.1.1.1.2) p.2.1 (hInj p.1.2.1.1.2)
    have hY1 : #(↑{ y : X | β₃.toFn y ∈ α₃.im }) = #X :=
      card_preimage_im_of_inj_not_baerLevi (hInj p.1.2.2.2.2.2.1.2) p.2.2
        (hInj p.1.2.2.2.2.1.1.2)
    have : Finite Used := hUsedFin.to_subtype
    have hUsed_lt : #Used < #X :=
      (Cardinal.lt_aleph0_of_finite Used).trans_le (Cardinal.aleph0_le_mk X)
    have hX1_diff : #(↑({ x : X | α₁.toFn x ∈ β₁.im } \ Used)) = #X :=
      (card_diff_eq_of_lt (hX1 ▸ Cardinal.aleph0_le_mk X) (hX1.symm ▸ hUsed_lt)).trans hX1
    have hneX : ({ x : X | α₁.toFn x ∈ β₁.im } \ Used).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hX1_diff]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨x₀, hx₀_im, hx₀_used⟩ := hneX
    obtain ⟨u₀, hu₀⟩ := hx₀_im
    let BadY : Set X :=
      { y : X | ∃ v : X, α₃.toFn v = β₃.toFn y ∧ α₂.toFn u₀ = β₂.toFn v }
    have hBadY_sub : BadY.Subsingleton := by
      rintro y₁ ⟨v₁, hv₁, hβ₁⟩ y₂ ⟨v₂, hv₂, hβ₂⟩
      have hv_eq : v₁ = v₂ := (hInj p.1.2.2.2.1.1.2) (hβ₁.symm.trans hβ₂)
      subst hv_eq
      exact (hInj p.1.2.2.2.2.2.1.2) (hv₁.symm.trans hv₂)
    let Avoid : Set X := Used ∪ {x₀} ∪ BadY
    have hAvoid_fin : Avoid.Finite :=
      (hUsedFin.union (Set.finite_singleton x₀)).union hBadY_sub.finite
    have : Finite Avoid := hAvoid_fin.to_subtype
    have hAvoid_lt : #Avoid < #X :=
      (Cardinal.lt_aleph0_of_finite Avoid).trans_le (Cardinal.aleph0_le_mk X)
    have hY1_diff : #(↑({ y : X | β₃.toFn y ∈ α₃.im } \ Avoid)) = #X :=
      (card_diff_eq_of_lt (hY1 ▸ Cardinal.aleph0_le_mk X) (hY1.symm ▸ hAvoid_lt)).trans hY1
    have hneY : ({ y : X | β₃.toFn y ∈ α₃.im } \ Avoid).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hY1_diff]
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne'
    obtain ⟨y₀, hy₀_im, hy₀_avoid⟩ := hneY
    refine ⟨(x₀, y₀), hx₀_used, fun hyU ↦ hy₀_avoid (Or.inl (Or.inl hyU)),
      fun hxy ↦ hy₀_avoid (Or.inl (Or.inr hxy.symm)), ⟨u₀, hu₀⟩, hy₀_im, ?_⟩
    intro u v hu hv heq_mid
    have hu_eq : u = u₀ := (hInj p.1.2.1.1.2) (hu.trans hu₀.symm)
    subst hu_eq
    exact hy₀_avoid (Or.inr ⟨v, hv, heq_mid⟩)
  have hex_vec : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ f : Fin m → X × X,
        (∀ i j : Fin m, i ≠ j →
          (f i).1 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2 ∧ (f i).1 ≠ (f j).2) ∧
        (∀ i : Fin m, (f i).1 ≠ (f i).2) ∧
        (∀ i : Fin m,
          let p := eSix ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
          p.1.1.1.1.toFn (f i).1 ∈ p.1.2.1.1.1.im ∧
          p.1.2.2.2.2.2.1.1.toFn (f i).2 ∈ p.1.2.2.2.2.1.1.1.im ∧
          ∀ u v : X,
            p.1.2.1.1.1.toFn u = p.1.1.1.1.toFn (f i).1 →
            p.1.2.2.2.2.1.1.1.toFn v = p.1.2.2.2.2.2.1.1.toFn (f i).2 →
            p.1.2.2.1.1.1.toFn u ≠ p.1.2.2.2.1.1.1.toFn v) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m' ih =>
      obtain ⟨f', hdisj', hne_self', hprop'⟩ := ih (Nat.le_of_succ_le hm)
      let Used : Set X := (Set.range fun i : Fin m' ↦ (f' i).1) ∪
        (Set.range fun i : Fin m' ↦ (f' i).2)
      have hUsed_fin : Used.Finite := (Set.finite_range _).union (Set.finite_range _)
      let pLast := eSix ⟨m', hm⟩
      obtain ⟨xy, hxy1_not, hxy2_not, hxy_ne, hprop_last⟩ := hstep_pick pLast Used hUsed_fin
      let f : Fin (m' + 1) → X × X := Fin.snoc f' xy
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro hij
            exact absurd rfl hij
          · intro _
            simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            exact ⟨fun h ↦ hxy1_not (Or.inl ⟨j', h.symm⟩),
              fun h ↦ hxy2_not (Or.inr ⟨j', h.symm⟩),
              fun h ↦ hxy1_not (Or.inr ⟨j', h.symm⟩)⟩
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            exact ⟨fun h ↦ hxy1_not (Or.inl ⟨i', h⟩),
              fun h ↦ hxy2_not (Or.inr ⟨i', h⟩),
              fun h ↦ hxy2_not (Or.inl ⟨i', h⟩)⟩
          · intro hij
            simp only [f, Fin.snoc_castSucc]
            exact hdisj' i' j' fun heq ↦ hij (congrArg Fin.castSucc heq)
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [f] using hxy_ne
        · simpa [f] using hne_self' i'
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [f, pLast] using hprop_last
        · simpa [f] using hprop' i'
  obtain ⟨f, hdisj, hne_self, hprop⟩ := hex_vec n le_rfl
  let AllXY : Set X := (Set.range fun i : Fin n ↦ (f i).1) ∪
    (Set.range fun i : Fin n ↦ (f i).2)
  have hAllXY_fin : AllXY.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite AllXY := hAllXY_fin.to_subtype
  have hAllXY_lt : #AllXY < #X :=
    (Cardinal.lt_aleph0_of_finite AllXY).trans_le (Cardinal.aleph0_le_mk X)
  have hcAll : #(↑(Set.univ \ AllXY)) = #X := by
    simpa only [Cardinal.mk_univ] using card_diff_eq_of_lt (B := (Set.univ : Set X))
      (by rw [Cardinal.mk_univ]; exact Cardinal.aleph0_le_mk X)
      (by rw [Cardinal.mk_univ]; exact hAllXY_lt)
  have h2_le : (2 : Cardinal.{u}) ≤ #(↑(Set.univ \ AllXY)) := by
    rw [hcAll]
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (Cardinal.aleph0_le_mk X)
  obtain ⟨pairEmb⟩ := (Cardinal.le_def (ULift.{u} Bool) ↑(Set.univ \ AllXY)).mp
    (by simpa [Cardinal.mk_uLift, Cardinal.mk_bool] using h2_le)
  let z₀ : X := (pairEmb (ULift.up false)).1
  let z₁ : X := (pairEmb (ULift.up true)).1
  have hz₀_not : z₀ ∉ AllXY := (pairEmb (ULift.up false)).2.2
  have hz₁_not : z₁ ∉ AllXY := (pairEmb (ULift.up true)).2.2
  have hz_ne : z₀ ≠ z₁ := fun h ↦ by
    have he := pairEmb.injective (Subtype.ext h)
    exact Bool.noConfusion (ULift.up.inj he)
  let Domθ : Set X := insert z₀ (Set.range fun i : Fin n ↦ (f i).1)
  let lamθ : PartialPerm X := ⟨PEquiv.ofSet Domθ⟩
  have hDomθ_fin : Domθ.Finite := (Set.finite_range _).insert z₀
  have : Finite Domθ := hDomθ_fin.to_subtype
  have hdom_lamθ : partialPermDom lamθ = Domθ := by
    ext x
    by_cases hx : x ∈ Domθ <;> simp [partialPermDom_def, lamθ, PEquiv.ofSet, hx]
  have hDomθ_aleph : #Domθ < ℵ₀ := Cardinal.lt_aleph0_of_finite Domθ
  have hDomθ_X : #Domθ < #X := hDomθ_aleph.trans_le (Cardinal.aleph0_le_mk X)
  obtain ⟨θ₀, hθ₀D, hθext⟩ :=
    (isCardTransitive_of_lt_card_iff hDomθ_X).mp (hFT (#Domθ) hDomθ_aleph)
      lamθ (by rw [hdom_lamθ])
  have hf1_inj : Function.Injective (fun i : Fin n ↦ (f i).1) := fun i j h ↦ by
    by_contra hij; exact (hdisj i j hij).1 h
  have hf2_inj : Function.Injective (fun i : Fin n ↦ (f i).2) := fun i j h ↦ by
    by_contra hij; exact (hdisj i j hij).2.1 h
  let lamφ : PartialPerm X :=
    ⟨{ toFun := fun y ↦
         if hyz : y = z₀ then some z₁
         else if hy : ∃ i : Fin n, (f i).2 = y then some (f (Classical.choose hy)).1
         else none
       invFun := fun x ↦
         if hxz : x = z₁ then some z₀
         else if hx : ∃ i : Fin n, (f i).1 = x then some (f (Classical.choose hx)).2
         else none
       inv := fun y x ↦ by
         constructor
         · intro h
           split_ifs at h with hxz hx
           · obtain rfl := Option.some.inj h
             subst hxz
             simp
           · obtain rfl := Option.some.inj h
             have hnotz₀ : (f (Classical.choose hx)).2 ≠ z₀ := fun hz ↦
               hz₀_not (Or.inr ⟨Classical.choose hx, hz⟩)
             have hy : ∃ i : Fin n, (f i).2 = (f (Classical.choose hx)).2 :=
               ⟨Classical.choose hx, rfl⟩
             simp only [hnotz₀, hy, ↓reduceDIte]
             have hi_eq := hf2_inj (Classical.choose_spec hy)
             rw [hi_eq, Classical.choose_spec hx]
         · intro h
           split_ifs at h with hyz hy
           · obtain rfl := Option.some.inj h
             subst hyz
             simp
           · obtain rfl := Option.some.inj h
             have hnotz₁ : (f (Classical.choose hy)).1 ≠ z₁ := fun hz ↦
               hz₁_not (Or.inl ⟨Classical.choose hy, hz⟩)
             have hx : ∃ i : Fin n, (f i).1 = (f (Classical.choose hy)).1 :=
               ⟨Classical.choose hy, rfl⟩
             simp only [hnotz₁, hx, ↓reduceDIte]
             have hi_eq := hf1_inj (Classical.choose_spec hx)
             rw [hi_eq, Classical.choose_spec hy] }⟩
  let Domφ : Set X := insert z₀ (Set.range fun i : Fin n ↦ (f i).2)
  have hDomφ_fin : Domφ.Finite := (Set.finite_range _).insert z₀
  have : Finite Domφ := hDomφ_fin.to_subtype
  have hdom_lamφ : partialPermDom lamφ = Domφ := by
    ext y
    by_cases hyz : y = z₀
    · subst hyz; simp [partialPermDom_def, lamφ, Domφ]
    · by_cases hy : ∃ i : Fin n, (f i).2 = y
      · simp [partialPermDom_def, lamφ, Domφ, hyz, hy]
      · simp [partialPermDom_def, lamφ, Domφ, hyz, hy]
  have hDomφ_aleph : #Domφ < ℵ₀ := Cardinal.lt_aleph0_of_finite Domφ
  have hDomφ_X : #Domφ < #X := hDomφ_aleph.trans_le (Cardinal.aleph0_le_mk X)
  obtain ⟨φ₀, hφ₀D, hφext⟩ :=
    (isCardTransitive_of_lt_card_iff hDomφ_X).mp (hFT (#Domφ) hDomφ_aleph)
      lamφ (by rw [hdom_lamφ])
  let θ : S := ⟨θ₀, hθ₀D.1⟩
  let φ : S := ⟨φ₀, hφ₀D.1⟩
  have hθ_z₀ : θ.1.toFn z₀ = z₀ :=
    hθext z₀ z₀ ((PEquiv.mem_ofSet_self_iff (a := z₀)).mpr (Or.inl rfl))
  have hφ_z₀ : φ.1.toFn z₀ = z₁ :=
    hφext z₀ z₁ (by simp [lamφ])
  have hθ_ne_φ : θ ≠ φ := fun heq ↦ hz_ne <| by
    rw [← hθ_z₀, ← hφ_z₀]
    exact congrFun (congrArg (Transf.toFn ∘ Subtype.val) heq) z₀
  obtain ⟨k, hk3, hseq₀⟩ := hU₀diam θ φ
  obtain ⟨α₁, β₁, α₂, β₂, α₃, β₃, g₁, g₂, g₃, h1, h2, h3, h4⟩ :=
    pad_uSeq_three_of_ne hθ_ne_φ hk3 (hseq₀.mono hU₀_sub)
  let toInj : WithOne S → injSubmonoid X :=
    WithOne.recOneCoe 1 fun c ↦ ⟨c.1, hInj c.2⟩
  have hrm_fn : ∀ (a : S) (t : WithOne S) (u : X),
      (rmulOne a t).1.toFn u = (toInj t).1.toFn (a.1.toFn u) := by
    intro a t u
    cases t <;> rfl
  have hα₁_notBL : α₁.1.1 ∉ baerLevi X := fun hBL ↦ hθ₀D.2 <| by
    have : (rmulOne α₁.1 g₁).1 ∈ baerLevi X := by
      cases g₁ with
      | one => exact hBL
      | coe c => exact mul_mem_baerLevi_of_inj hBL.1 (hInj c.2) (Or.inl hBL)
    rwa [h1] at this
  have hβ₃_notBL : β₃.1.1 ∉ baerLevi X := fun hBL ↦ hφ₀D.2 <| by
    have : (rmulOne β₃.1 g₃).1 ∈ baerLevi X := by
      cases g₃ with
      | one => exact hBL
      | coe c => exact mul_mem_baerLevi_of_inj hBL.1 (hInj c.2) (Or.inl hBL)
    rwa [h4] at this
  let p : SixTuple := ⟨(α₁, β₁, α₂, β₂, α₃, β₃), hα₁_notBL, hβ₃_notBL⟩
  let i : Fin n := eSix.symm p
  have hi_p : eSix i = p := eSix.apply_symm_apply p
  obtain ⟨hxim, hyim, hneq_mid⟩ := by
    have hp_i := hprop i
    simpa only [Fin.eta, hi_p] using hp_i
  obtain ⟨u, hu⟩ := hxim
  obtain ⟨v, hv⟩ := hyim
  have hθ_xi : θ.1.toFn (f i).1 = (f i).1 :=
    hθext (f i).1 (f i).1 ((PEquiv.mem_ofSet_self_iff (a := (f i).1)).mpr (Or.inr ⟨i, rfl⟩))
  have hφ_yi : φ.1.toFn (f i).2 = (f i).1 := by
    apply hφext
    have hynotz₀ : (f i).2 ≠ z₀ := fun h ↦ hz₀_not (Or.inr ⟨i, h⟩)
    have hex : ∃ j : Fin n, (f j).2 = (f i).2 := ⟨i, rfl⟩
    change (f i).1 ∈ (if hyz : (f i).2 = z₀ then some z₁
      else if hy : ∃ j : Fin n, (f j).2 = (f i).2 then some (f (Classical.choose hy)).1
      else none)
    simp only [hynotz₀, hex, ↓reduceDIte]
    exact congrArg (fun j ↦ some (f j).1) (hf2_inj (Classical.choose_spec hex))
  have hchain : (toInj g₂).1.toFn (α₂.1.1.toFn u) = (toInj g₂).1.toFn (β₂.1.1.toFn v) := by
    calc (toInj g₂).1.toFn (α₂.1.1.toFn u)
        = (rmulOne α₂.1 g₂).1.toFn u := (hrm_fn α₂.1 g₂ u).symm
      _ = (rmulOne β₁.1 g₁).1.toFn u := by rw [← h2]
      _ = (toInj g₁).1.toFn (β₁.1.1.toFn u) := hrm_fn β₁.1 g₁ u
      _ = (toInj g₁).1.toFn (α₁.1.1.toFn (f i).1) := by rw [hu]
      _ = θ.1.toFn (f i).1 := by rw [← hrm_fn α₁.1 g₁, h1]
      _ = (f i).1 := hθ_xi
      _ = φ.1.toFn (f i).2 := hφ_yi.symm
      _ = (toInj g₃).1.toFn (β₃.1.1.toFn (f i).2) := by rw [← h4, hrm_fn]
      _ = (toInj g₃).1.toFn (α₃.1.1.toFn v) := by rw [← hv]
      _ = (rmulOne α₃.1 g₃).1.toFn v := (hrm_fn α₃.1 g₃ v).symm
      _ = (rmulOne β₂.1 g₂).1.toFn v := by rw [← h3]
      _ = (toInj g₂).1.toFn (β₂.1.1.toFn v) := hrm_fn β₂.1 g₂ v
  exact hneq_mid u v hu hv ((toInj g₂).2 hchain)

/-- Theorem `\label{thm:S,Inj}` (`main.tex:952-960`): for a subsemigroup $S \le
\mathcal{I}\mathit{nj}_X$ such that $S \setminus \mathcal{BL}_X$ is $|X|$-transitive, the following
four conditions are equivalent:
(1) $\omega_S^r$ is f.g. and $D_r(S) = 4$;
(2) $\omega_S^r$ is f.g.;
(3) $S^r$ is f.g. and $S \cap \mathcal{BL}_X \neq \emptyset$;
(4) $S^r$ is f.g. and $\mathcal{BL}_X \le S$. -/
theorem rightDiameter_eq_four_of_diffBaerLevi_cardTransitive_tfae {X : Type u} [Infinite X]
    {S : Subsemigroup (Transf X)} (hInj : S ≤ (injSubmonoid X).toSubsemigroup)
    (hDiffTr : IsCardTransitive (diffBaerLeviSubsemigroup S hInj) (#X)) :
    List.TFAE
      [IsRightUniversalFG S ∧ rightDiameter S = 4,
       IsRightUniversalFG S,
       IsRightIdealFG S ∧ ((S : Set (Transf X)) ∩ (baerLevi X : Set (Transf X))).Nonempty,
       IsRightIdealFG S ∧ baerLevi X ≤ S] := by
  have hSTr : IsCardTransitive S (#X) :=
    hDiffTr.mono fun _ (h : _ ∈ diffBaerLeviSubsemigroup S hInj) ↦ h.1
  have hFT : IsFinitelyTransitive (diffBaerLeviSubsemigroup S hInj) :=
    hDiffTr.isFinitelyTransitive (Cardinal.aleph0_le_mk X)
  have htfae := injSubmonoid_subsemigroup_rightDiameter_tfae hInj
  tfae_have 1 → 2 := And.left
  tfae_have 2 → 3 := fun hFG ↦ by
    have h3 := (htfae.out 2 3 (h₁ := rfl) (h₂ := rfl)).mp ⟨hSTr, hFG⟩
    exact ⟨h3.2.1, h3.2.2⟩
  tfae_have 3 → 4 := fun ⟨hId, hne⟩ ↦
    (htfae.out 3 4 (h₁ := rfl) (h₂ := rfl)).mp ⟨hSTr, hId, hne⟩
  tfae_have 4 → 1 := fun h4 ↦ by
    obtain ⟨_, hFG, h34⟩ := (htfae.out 4 1 (h₁ := rfl) (h₂ := rfl)).mp h4
    have hge4 : (4 : ℕ∞) ≤ rightDiameter S :=
      four_le_rightDiameter_of_diffBaerLevi_finitelyTransitive hInj hFT hFG
    refine ⟨hFG, h34.resolve_left fun h3 ↦ ?_⟩
    rw [h3] at hge4
    exact absurd (by exact_mod_cast hge4 : 4 ≤ 3) (by omega)
  tfae_finish

/-- Theorem `\label{thm:Sym,Inj}` (`main.tex:964-973`): for any submonoid $S$ with
$\mathcal{S}_X \le S \le \mathcal{I}\mathit{nj}_X$, the following four conditions are equivalent:
(1) $\omega_S^r$ is f.g. and $D_r(S) = 4$;
(2) $\omega_S^r$ is f.g.;
(3) $S \cap \mathcal{BL}_X \neq \emptyset$;
(4) $\mathcal{BL}_X \le S$. -/
theorem rightDiameter_eq_four_of_sym_le_inj_tfae {X : Type u} [Infinite X]
    {S : Submonoid (Transf X)} (hSym : symSubmonoid X ≤ S) (hInj : S ≤ injSubmonoid X) :
    List.TFAE
      [IsRightUniversalFG S ∧ rightDiameter S = 4,
       IsRightUniversalFG S,
       ((S : Set (Transf X)) ∩ (baerLevi X : Set (Transf X))).Nonempty,
       baerLevi X ≤ S.toSubsemigroup] := by
  have hInj' : S.toSubsemigroup ≤ (injSubmonoid X).toSubsemigroup := hInj
  have hSymDiff : (symSubmonoid X).toSubsemigroup ≤
      diffBaerLeviSubsemigroup S.toSubsemigroup hInj' := fun α hα ↦
    ⟨hSym hα, fun hBL ↦ by
      have him : α.im = Set.univ := Set.range_eq_univ.mpr hα.surjective
      have hc := hBL.2
      rw [him, Set.sdiff_self, Cardinal.mk_eq_zero] at hc
      exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk X)).ne hc⟩
  have hDiffTr : IsCardTransitive (diffBaerLeviSubsemigroup S.toSubsemigroup hInj') (#X) :=
    (isCardTransitive_symSubmonoid X).mono hSymDiff
  have hIdFG : IsRightIdealFG S.toSubsemigroup := isRightIdealFG_of_monoid S
  have htfae := rightDiameter_eq_four_of_diffBaerLevi_cardTransitive_tfae hInj' hDiffTr
  tfae_have 1 → 2 := And.left
  tfae_have 2 → 3 := fun hFG ↦ ((htfae.out 2 3 (h₁ := rfl) (h₂ := rfl)).mp hFG).2
  tfae_have 3 → 4 := fun hne ↦ ((htfae.out 3 4 (h₁ := rfl) (h₂ := rfl)).mp ⟨hIdFG, hne⟩).2
  tfae_have 4 → 1 := fun hBL ↦ (htfae.out 4 1 (h₁ := rfl) (h₂ := rfl)).mp ⟨hIdFG, hBL⟩
  tfae_finish

/-- $\mathcal{S}_X \cup \mathcal{BL}_X$ has finitely generated universal right congruence and right
diameter `4` (`\label{thm:Sym,Inj}`, `main.tex:972`). -/
theorem rightDiameter_symUnionBaerLevi (X : Type u) [Infinite X] :
    IsRightUniversalFG (symUnionBaerLevi X) ∧ rightDiameter (symUnionBaerLevi X) = 4 := by
  have hSym : symSubmonoid X ≤ symUnionBaerLevi X := fun α hα ↦
    Or.inl ⟨⟨α, hα⟩, Subgroup.mem_top _, rfl⟩
  have hInj : symUnionBaerLevi X ≤ injSubmonoid X := by
    rintro α (⟨g, _, rfl⟩ | hα)
    · exact g.2.injective
    · exact hα.1
  exact ((rightDiameter_eq_four_of_sym_le_inj_tfae hSym hInj).out 4 1 (h₁ := rfl) (h₂ := rfl)).mp
    fun _ hα ↦ Or.inr hα

/-- $\mathcal{I}\mathit{nj}_X$ has finitely generated universal right congruence and right
diameter `4` (`\label{thm:Sym,Inj}`, `main.tex:972`). -/
theorem rightDiameter_injSubmonoid (X : Type u) [Infinite X] :
    IsRightUniversalFG (injSubmonoid X) ∧ rightDiameter (injSubmonoid X) = 4 :=
  ((rightDiameter_eq_four_of_sym_le_inj_tfae (fun _ (hα : _ ∈ symSubmonoid X) ↦ hα.injective)
    le_rfl).out 4 1 (h₁ := rfl) (h₂ := rfl)).mp fun _ hα ↦ hα.1

/-! ### Remark (`main.tex:975-977`): Unions of Baer–Levi Semigroups -/

private theorem compl_im_mul_of_inj {X : Type u} {α β : Transf X}
    (hβ : Function.Injective β.toFn) :
    Set.univ \ (α * β).im = (Set.univ \ β.im) ∪ (β.toFn '' (Set.univ \ α.im)) := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Transf.mem_im_iff, Transf.toFn_mul_apply,
    Set.mem_union, Set.mem_image]
  constructor
  · intro hy
    by_cases hyβ : ∃ z : X, β.toFn z = y
    · obtain ⟨z, hz⟩ := hyβ
      exact Or.inr ⟨z, fun ⟨x, hx⟩ ↦ hy ⟨x, (congrArg β.toFn hx).trans hz⟩, hz⟩
    · exact Or.inl hyβ
  · rintro (hyβ | ⟨z, hzα, hzy⟩) ⟨x, hx⟩
    · exact hyβ ⟨α.toFn x, hx⟩
    · exact hzα ⟨x, hβ (hx.trans hzy.symm)⟩

/-- For any set `I` of infinite cardinals `q ≤ |X|`, $\bigcup_{q \in I} \mathcal{BL}_{X,q}$ is a
subsemigroup of $\mathcal{I}\mathit{nj}_X$ (`Remark`, `main.tex:975-977`). -/
def unionBaerLeviSubsemigroup (X : Type u) (I : Set Cardinal.{u})
    (hI : ∀ q ∈ I, ℵ₀ ≤ q) : Subsemigroup (Transf X) where
  carrier := { α : Transf X | Function.Injective α.toFn ∧ #(↑(Set.univ \ α.im)) ∈ I }
  mul_mem' {α β} hα hβ := by
    refine ⟨hβ.1.comp hα.1, ?_⟩
    have hdisj : Disjoint (Set.univ \ β.im) (β.toFn '' (Set.univ \ α.im)) := by
      rw [Set.disjoint_left]; rintro _ hyβ ⟨z, _, rfl⟩; exact hyβ.2 ⟨z, rfl⟩
    rw [compl_im_mul_of_inj hβ.1, Cardinal.mk_union_of_disjoint hdisj,
      Cardinal.mk_image_eq_of_injOn β.toFn (Set.univ \ α.im) hβ.1.injOn]
    rcases le_total #(↑(Set.univ \ β.im)) #(↑(Set.univ \ α.im)) with hle | hle
    · rw [Cardinal.add_eq_right (hI _ hα.2) hle]; exact hα.2
    · rw [Cardinal.add_eq_left (hI _ hβ.2) hle]; exact hβ.2

/-- Remark (`main.tex:975-977`): for any nonempty set `I` of infinite cardinals `q ≤ |X|`,
$S = \bigcup_{q \in I} \mathcal{BL}_{X,q}$ is $|X|$-transitive and generated as a right ideal by any
element of $\mathcal{BL}_{X,\inf I}$; moreover, if $|X| \in I$ and $I$ contains some $q < |X|$, then
$\omega_S^r$ is finitely generated and $D_r(S) = 4$. -/
theorem unionBaerLeviSubsemigroup_rightDiameter_eq_four (X : Type u) [Infinite X]
    (I : Set Cardinal.{u}) (hI_inf : ∀ q ∈ I, ℵ₀ ≤ q) (hI_le : ∀ q ∈ I, q ≤ #X)
    (hX_mem : #X ∈ I) {q₁ : Cardinal.{u}} (hq₁_mem : q₁ ∈ I) (hq₁_lt : q₁ < #X) :
    let S := unionBaerLeviSubsemigroup X I hI_inf
    IsCardTransitive S (#X) ∧ IsRightIdealFG S ∧ IsRightUniversalFG S ∧ rightDiameter S = 4 := by
  intro S
  have hInj : S ≤ (injSubmonoid X).toSubsemigroup := fun _ hα ↦ hα.1
  have hBL_le : baerLevi X ≤ S := fun α hα ↦ ⟨hα.1, hα.2.symm ▸ hX_mem⟩
  have hDiff_le : baerLeviSubsemigroup X q₁ (hI_inf q₁ hq₁_mem) ≤
      diffBaerLeviSubsemigroup S hInj := fun α hα ↦
    ⟨⟨hα.1, hα.2.symm ▸ hq₁_mem⟩, fun hBL ↦ hq₁_lt.ne (hα.2.symm.trans hBL.2)⟩
  have hDiffTr : IsCardTransitive (diffBaerLeviSubsemigroup S hInj) (#X) :=
    (isCardTransitive_baerLeviSubsemigroup X q₁ (hI_inf q₁ hq₁_mem) hq₁_lt.le).mono hDiff_le
  have hSTr : IsCardTransitive S (#X) := (isCardTransitive_baerLevi X).mono hBL_le
  have hne : I.Nonempty := ⟨q₁, hq₁_mem⟩
  have hmin_mem : sInf I ∈ I := csInf_mem hne
  obtain ⟨α₀, hα₀⟩ :=
    baerLeviSubsemigroup_nonempty X (sInf I) (hI_inf _ hmin_mem) (hI_le _ hmin_mem)
  let u₀ : S := ⟨α₀, hα₀.1, hα₀.2.symm ▸ hmin_mem⟩
  have hIdFG : IsRightIdealFG S := by
    refine isRightIdealFG_iff.mpr ⟨{u₀}, Set.finite_singleton u₀, isRightGenSet_iff.mpr fun θ ↦ ?_⟩
    have hle_card : #(↑(Set.univ \ α₀.im)) ≤ #(↑(Set.univ \ θ.1.im)) := by
      rw [hα₀.2]
      exact csInf_le ⟨0, fun _ _ ↦ zero_le⟩ θ.2.2
    obtain ⟨γ, hγ⟩ :=
      injSubmonoid_rightIdeal_iff_card (α := ⟨θ.1, θ.2.1⟩) (β := ⟨α₀, hα₀.1⟩) |>.mpr hle_card
    by_cases hγ_compl : #(↑(Set.univ \ γ.1.im)) ∈ I
    · have hval : α₀ * γ.1 = θ.1 := congrArg Subtype.val hγ.symm
      exact ⟨u₀, rfl, WithOne.coe ⟨γ.1, γ.2, hγ_compl⟩, Subtype.ext hval⟩
    · obtain ⟨β₀, hβ₀⟩ :=
        baerLeviSubsemigroup_nonempty X (#(↑(Set.univ \ θ.1.im))) (hI_inf _ θ.2.2) (hI_le _ θ.2.2)
      obtain ⟨_, hR_bl, _⟩ :=
        baerLeviSubsemigroup_properties X (#(↑(Set.univ \ θ.1.im))) (hI_inf _ θ.2.2) (hI_le _ θ.2.2)
      have hle_u₀_β₀ : #(↑(Set.univ \ α₀.im)) ≤ #(↑(Set.univ \ β₀.im)) := by
        rw [hα₀.2, hβ₀.2]
        exact csInf_le ⟨0, fun _ _ ↦ zero_le⟩ θ.2.2
      obtain ⟨δ, hδ⟩ :=
        injSubmonoid_rightIdeal_iff_card (α := ⟨β₀, hβ₀.1⟩) (β := ⟨α₀, hα₀.1⟩) |>.mpr hle_u₀_β₀
      obtain ⟨⟨t, ht⟩, _⟩ := hR_bl ⟨θ.1, θ.2.1, rfl⟩ ⟨β₀, hβ₀⟩
      cases t with
      | one =>
        have hθβ : θ.1 = β₀ :=
          (congrArg Subtype.val (WithOne.coe_inj.mp (by simpa only [mul_one] using ht))).symm
        subst hθβ
        have : #(↑(Set.univ \ α₀.im)) = #(↑(Set.univ \ θ.1.im)) ∨
            #(↑(Set.univ \ α₀.im)) < #(↑(Set.univ \ θ.1.im)) :=
          eq_or_lt_of_le hle_card
        rcases this with heq_q | hlt_q
        · obtain ⟨⟨w, hw⟩, _⟩ := (baerLeviSubsemigroup_properties X (sInf I)
            (hI_inf _ hmin_mem) (hI_le _ hmin_mem)).2.1
            ⟨θ.1, θ.2.1, hα₀.2.symm.trans heq_q |>.symm⟩ ⟨α₀, hα₀⟩
          cases w with
          | one =>
            have hval : α₀ = θ.1 :=
              congrArg Subtype.val (WithOne.coe_inj.mp (by simpa only [mul_one] using hw))
            exact ⟨u₀, rfl, 1, Subtype.ext hval⟩
          | coe wS =>
            have hval : α₀ * wS.1 = θ.1 := congrArg Subtype.val (WithOne.coe_inj.mp hw)
            exact ⟨u₀, rfl, WithOne.coe ⟨wS.1, wS.2.1, wS.2.2.symm ▸ hmin_mem⟩, Subtype.ext hval⟩
        · have hmul : α₀ * δ.1 = θ.1 := congrArg Subtype.val hδ.symm
          have hsplit : Set.univ \ θ.1.im =
              (Set.univ \ δ.1.im) ∪ (δ.1.toFn '' (Set.univ \ α₀.im)) := by
            rw [← hmul]
            exact compl_im_mul_of_inj δ.2
          have himg_lt : #(↑(δ.1.toFn '' (Set.univ \ α₀.im))) < #(↑(Set.univ \ θ.1.im)) := by
            rw [Cardinal.mk_image_eq_of_injOn δ.1.toFn _ δ.2.injOn]
            exact hlt_q
          have hδc_eq : #(↑(Set.univ \ δ.1.im)) = #(↑(Set.univ \ θ.1.im)) := by
            apply le_antisymm
            · exact Cardinal.mk_subtype_mono fun y hy ↦ hsplit ▸ Or.inl hy
            · by_contra hlt_δ
              push Not at hlt_δ
              have hle_sum : #(↑(Set.univ \ θ.1.im)) ≤
                  #(↑(Set.univ \ δ.1.im)) + #(↑(δ.1.toFn '' (Set.univ \ α₀.im))) := by
                conv_lhs => rw [hsplit]
                exact Cardinal.mk_union_le _ _
              exact (hle_sum.trans_lt
                (Cardinal.add_lt_of_lt (hI_inf _ θ.2.2) hlt_δ himg_lt)).false
          exact ⟨u₀, rfl, WithOne.coe ⟨δ.1, δ.2, hδc_eq.symm ▸ θ.2.2⟩, Subtype.ext hmul⟩
      | coe tS =>
        obtain ⟨⟨w, hw⟩, _⟩ := (baerLeviSubsemigroup_properties X (#(↑(Set.univ \ θ.1.im)))
          (hI_inf _ θ.2.2) (hI_le _ θ.2.2)).2.1
          ⟨θ.1, θ.2.1, rfl⟩ ⟨α₀ * tS.1, (u₀ * ⟨tS.1, tS.2.1, tS.2.2.symm ▸ θ.2.2⟩).2.1, by
              have hdisj : Disjoint (Set.univ \ tS.1.im) (tS.1.toFn '' (Set.univ \ α₀.im)) := by
                rw [Set.disjoint_left]; rintro _ hyt ⟨z, _, rfl⟩; exact hyt.2 ⟨z, rfl⟩
              rw [compl_im_mul_of_inj tS.2.1, Cardinal.mk_union_of_disjoint hdisj,
                Cardinal.mk_image_eq_of_injOn tS.1.toFn _ tS.2.1.injOn, tS.2.2]
              exact Cardinal.add_eq_left (hI_inf _ θ.2.2) hle_card⟩
        cases w with
        | one =>
          have hval : α₀ * tS.1 = θ.1 :=
            congrArg Subtype.val (WithOne.coe_inj.mp (by simpa only [mul_one] using hw))
          exact ⟨u₀, rfl, WithOne.coe ⟨tS.1, tS.2.1, tS.2.2.symm ▸ θ.2.2⟩, Subtype.ext hval⟩
        | coe wS =>
          let tw : S := ⟨tS.1, tS.2.1, tS.2.2.symm ▸ θ.2.2⟩ *
            ⟨wS.1, wS.2.1, wS.2.2.symm ▸ θ.2.2⟩
          have hval : α₀ * (tS.1 * wS.1) = θ.1 := by
            rw [← mul_assoc]
            exact congrArg Subtype.val (WithOne.coe_inj.mp hw)
          exact ⟨u₀, rfl, WithOne.coe tw, Subtype.ext hval⟩
  obtain ⟨hFG, hDr⟩ :=
    ((rightDiameter_eq_four_of_diffBaerLevi_cardTransitive_tfae hInj hDiffTr).out 4 1
      (h₁ := rfl) (h₂ := rfl)).mp ⟨hIdFG, hBL_le⟩
  exact ⟨hSTr, hIdFG, hFG, hDr⟩

end Papers.arxiv_2310_07655
