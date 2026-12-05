module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "Classical Mereology is
   Axiomatizable Using Primitive Fusion in Two Sorted Logic", arXiv:2312.15381,
   https://arxiv.org/abs/2312.15381. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15381.Axioms

/-!
# Deriving $\mathsf{GEM}^{\mathsf{pl}}_F + \mathtt{df}P_F$ from $\mathsf{GEM}^{\mathsf{pl}}_P$

This module formalizes the second direction of Section 4 of Marcin Łyczak, *Classical Mereology
is Axiomatizable Using Primitive Fusion in Two-Sorted Logic* (`arXiv:2312.15381`): every axiom
and definition of $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ is derivable from
$\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$.

The proofs operate directly on an arbitrary two-sorted `mereologyLang`-structure `M` modeling
`gemPDefTheory`, using the syntactic comprehension schema of `pluralLogicTheory` (in particular
for the plurality $zz^*$ in Lemma `\label{LMScomp}` and for the Weak Supplementation Principle
`\label{wsp}` and Tarski's fusion = minimal upper bound theorem `\label{sum=sup}`), without
assuming any extra second-order fullness beyond the paper's first-order two-sorted comprehension
schema.

## Main declarations

- `Papers.arxiv_2312_15381.gemP_wsp` (Lemma 7, part (a), `\label{wsp}`):
  $PP x y \to \exists z, PP z y \land \neg O z x$.
- `Papers.arxiv_2312_15381.gemP_fusion_iff_mub` (Lemma 7, part (b), `\label{sum=sup}`):
  $F_{zz} x \leftrightarrow \mathrm{Mub}_{zz} x$.
- `Papers.arxiv_2312_15381.gemP_id_fusion` (Lemma 8, `\label{lid}`): $F_{\mathsf{I} y} x \to x = y$.
- `Papers.arxiv_2312_15381.gemP_ext_fusion` (Lemma 9, `\label{ext}`):
  $F_{zz} x \land F_{yy} x \land F_{uu \cup zz} v \to F_{uu \cup yy} v$.
- `Papers.arxiv_2312_15381.gemP_comp_fusion` (Lemma 10, `\label{LMScomp}`):
  $F_{zz \cup \mathsf{I} x} y \land F_{zz} y \to
  \exists vv, vv \preccurlyeq \mathsf{U} zz \land F_{vv} x \land \exists z, z \prec vv$.
- `Papers.arxiv_2312_15381.gemP_wsp_fusion` (Lemma 11, `\label{WSP+tosep}`):
  $F_{\mathsf{I} x \cup \mathsf{I} y} y \land x \ne y \to
  \exists z, z \prec \mathsf{U}\mathsf{I} y \land
  \neg \exists u, F_{\mathsf{U}\mathsf{I} x \cap \mathsf{U}\mathsf{I} z} u$.
- `Papers.arxiv_2312_15381.gemP_cong_fusion` (Lemma 12, `\label{lemextF}`):
  $F_{zz} x \land zz \approx yy \to F_{yy} x$.
- `Papers.arxiv_2312_15381.gemP_defPartFromFusion` (Lemma 13, `\label{defPF}`):
  $P x y \leftrightarrow \exists zz, F_{zz} y \land x \prec zz$.
- `Papers.arxiv_2312_15381.gemP_defCompFusion` (Lemma 14, `\label{defUF}`):
  $x \prec \mathsf{U} zz \leftrightarrow
  \exists z, z \prec zz \land \exists yy, F_{yy} z \land x \prec yy$.
- `Papers.arxiv_2312_15381.models_gemFDefTheory_of_models_gemPDefTheory` and
  `Papers.arxiv_2312_15381.gemPDefTheory_entails_gemFDefTheory` (Theorem 2, `\label{FsubP}`):
  $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing} \subseteq
  \mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 194–277):
- Lemma 7 (`\label{wsp}`, `\label{sum=sup}`): `Papers.arxiv_2312_15381.gemP_wsp`,
  `Papers.arxiv_2312_15381.gemP_fusion_iff_mub`,
  `Papers.arxiv_2312_15381.gemPTheory_entails_wsp`,
  `Papers.arxiv_2312_15381.gemPTheory_entails_fusionIffMub`.
- Lemma 8 (`\label{lid}`): `Papers.arxiv_2312_15381.gemP_id_fusion`.
- Lemma 9 (`\label{ext}`): `Papers.arxiv_2312_15381.gemP_ext_fusion`.
- Lemma 10 (`\label{LMScomp}`): `Papers.arxiv_2312_15381.gemP_comp_fusion`.
- Lemma 11 (`\label{WSP+tosep}`): `Papers.arxiv_2312_15381.gemP_wsp_fusion`.
- Lemma 12 (`\label{lemextF}`): `Papers.arxiv_2312_15381.gemP_cong_fusion`.
- Lemma 13 (`\label{defPF}`): `Papers.arxiv_2312_15381.gemP_defPartFromFusion`.
- Lemma 14 (`\label{defUF}`): `Papers.arxiv_2312_15381.gemP_defCompFusion`.
- Theorem 2 (`\label{FsubP}`):
  `Papers.arxiv_2312_15381.models_gemFDefTheory_of_models_gemPDefTheory`,
  `Papers.arxiv_2312_15381.gemPDefTheory_entails_gemFDefTheory`.
-/

@[expose] public section

namespace Papers.arxiv_2312_15381

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. Syntactic Sentences for Lemma 7 (`\label{wsp}` and `\label{sum=sup}`) -/

/-- Sentence `(\mathtt{WSP})` (`\label{wsp}`):
$\forall x, \forall y, PP x y \to \exists z, (PP z y \land \neg O z x)$. -/
def sentWsp : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (properPartFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⟹
      MSBoundedFormula.ex .ind
        (properPartFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⊓
          ∼(overlapFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero)))))))

/-- Sentence `(F_P = \mathrm{Mub})` (`\label{sum=sup}`):
$\forall zz, \forall x, F_{zz} x \leftrightarrow \mathrm{Mub}_{zz} x$. -/
def sentFusionIffMub : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (fusionFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      mubFormula (bvarTerm (.succ .zero)) (bvarTerm .zero)))

/-! ### 2. Semantic Extraction Helpers for Models of `gemPTheory` and `gemPDefTheory` -/

section PartToFusionProofs

variable {M : MereologySort → Type*} [mereologyLang.MSStructure M]

private lemma isPluralModel_of_models_gemPTheory (hM : M ⊨ gemPTheory) :
    IsPluralModel M :=
  ⟨fun φ hφ ↦ hM φ (Or.inl hφ)⟩

private lemma gemP_refl (hM : M ⊨ gemPTheory) : ∀ x : M .ind, relPart M x x :=
  realize_axReflPart_iff.mp (hM axReflPart (by simp))

private lemma gemP_antisymm (hM : M ⊨ gemPTheory) :
    ∀ x y : M .ind, relPart M x y → relPart M y x → x = y :=
  realize_axAntisymPart_iff.mp (hM axAntisymPart (by simp))

private lemma gemP_trans (hM : M ⊨ gemPTheory) :
    ∀ x y z : M .ind, relPart M x y → relPart M y z → relPart M x z :=
  realize_axTransPart_iff.mp (hM axTransPart (by simp))

private lemma gemP_axEx (hM : M ⊨ gemPTheory) :
    ∀ zz : M .plur, (∃ x : M .ind, relIsOneOf M x zz) → ∃ y : M .ind, relFusion M zz y :=
  realize_axExFusion_iff.mp (hM axExFusion (by simp))

private lemma gemP_axFun (hM : M ⊨ gemPTheory) :
    ∀ zz : M .plur, ∀ x y : M .ind, relFusion M zz x → relFusion M zz y → x = y :=
  realize_axFunFusion_iff.mp (hM axFunFusion (by simp))

private lemma gemP_defFusion (hM : M ⊨ gemPTheory) :
    ∀ zz : M .plur, ∀ x : M .ind,
      relFusion M zz x ↔
        (∀ y : M .ind, relIsOneOf M y zz → relPart M y x) ∧
        (∀ y : M .ind, relPart M y x → ∃ v : M .ind, relIsOneOf M v zz ∧ relOverlap M v y) :=
  realize_defFusionFromPart_iff.mp (hM defFusionFromPart (by simp))

private lemma gemP_defOverlap (hM : M ⊨ gemPTheory) :
    ∀ x y : M .ind, relOverlap M x y ↔ ∃ z : M .ind, relPart M z x ∧ relPart M z y :=
  realize_defOverlap_iff.mp (hM defOverlap (by simp))

private lemma gemP_defPP (hM : M ⊨ gemPTheory) :
    ∀ x y : M .ind, relProperPart M x y ↔ relPart M x y ∧ x ≠ y :=
  realize_defPPFromPart_iff.mp (hM defPPFromPart (by simp))

private lemma gemP_defMub (hM : M ⊨ gemPTheory) :
    ∀ zz : M .plur, ∀ x : M .ind,
      relMub M zz x ↔
        (∃ y : M .ind, relIsOneOf M y zz) ∧
        (∀ y : M .ind, relIsOneOf M y zz → relPart M y x) ∧
        (∀ y : M .ind, (∀ v : M .ind, relIsOneOf M v zz → relPart M v y) → relPart M x y) :=
  realize_defMub_iff.mp (hM defMub (by simp))

private lemma gemP_of_gemPDef (hM : M ⊨ gemPDefTheory) : M ⊨ gemPTheory :=
  fun φ hφ ↦ hM φ (Or.inl hφ)

private lemma gemPDef_defComp (hM : M ⊨ gemPDefTheory) :
    ∀ zz : M .plur, ∀ x : M .ind,
      relIsOneOf M x (funComp M zz) ↔ ∃ y : M .ind, relIsOneOf M y zz ∧ relPart M x y :=
  realize_defCompPart_iff.mp (hM defCompPart (by simp))

private lemma gemP_overlap_symm (hM : M ⊨ gemPTheory) {x y : M .ind}
    (h : relOverlap M x y) : relOverlap M y x := by
  obtain ⟨z, hzx, hzy⟩ := (gemP_defOverlap hM x y).mp h
  exact (gemP_defOverlap hM y x).mpr ⟨z, hzy, hzx⟩

private lemma gemP_overlap_refl (hM : M ⊨ gemPTheory) (x : M .ind) :
    relOverlap M x x :=
  (gemP_defOverlap hM x x).mpr ⟨x, gemP_refl hM x, gemP_refl hM x⟩

private lemma gemP_overlap_of_part (hM : M ⊨ gemPTheory) {x y : M .ind}
    (h : relPart M x y) : relOverlap M x y :=
  (gemP_defOverlap hM x y).mpr ⟨x, gemP_refl hM x, h⟩

private lemma gemP_overlap_mono_right (hM : M ⊨ gemPTheory) {x y z : M .ind}
    (hxy : relOverlap M x y) (hyz : relPart M y z) : relOverlap M x z := by
  obtain ⟨w, hwx, hwy⟩ := (gemP_defOverlap hM x y).mp hxy
  exact (gemP_defOverlap hM x z).mpr ⟨w, hwx, gemP_trans hM w y z hwy hyz⟩

/-! ### 3. Section 4 Lemmas in $\mathsf{GEM}^{\mathsf{pl}}_P$ -/

/-- Strong Supplementation (helper for Lemma 7): in $\mathsf{GEM}^{\mathsf{pl}}_P$, if
$\neg P x y$, then there exists $z$ with $P z x$ and $\neg O z y$.
Proved directly from uniqueness of fusion (`\label{fsum}`) and unrestricted comprehension on
$\{w \mid P w x \land P w y\}$. -/
lemma gemP_strong_supplementation (hM : M ⊨ gemPTheory) {x y : M .ind}
    (hnP : ¬ relPart M x y) :
    ∃ z : M .ind, relPart M z x ∧ ¬ relOverlap M z y := by
  let _ := isPluralModel_of_models_gemPTheory hM
  by_contra h
  push Not at h
  let φCommon : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) [.ind, .ind, .ind] :=
    partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⊓
      partFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero)))
  let envCommon : ∀ ⦃s⦄, BVar ([.ind, .ind] : List MereologySort) s → M s
    | _, .zero => x
    | _, .succ .zero => y
  obtain ⟨zz, hzz_spec⟩ := IsPluralModel.comprehension φCommon envCommon
  have hzz : ∀ w : M .ind, relIsOneOf M w zz ↔ relPart M w x ∧ relPart M w y := by
    intro w
    simpa [φCommon, envCommon] using hzz_spec w
  have hF_zzy_y : relFusion M (funUnion M zz (funSing M y)) y := by
    rw [gemP_defFusion hM]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [IsPluralModel.mem_union_iff, IsPluralModel.mem_sing_iff] at hw
      rcases hw with hw_zz | hwy
      · exact ((hzz w).mp hw_zz).2
      · rw [hwy]; exact gemP_refl hM y
    · intro w hwy
      exact ⟨y, (IsPluralModel.mem_union_iff y _ _).mpr
          (Or.inr ((IsPluralModel.mem_sing_iff y y).mpr rfl)),
        gemP_overlap_symm hM (gemP_overlap_of_part hM hwy)⟩
  have hxy_ne : ∃ w : M .ind, relIsOneOf M w (funUnion M (funSing M x) (funSing M y)) :=
    ⟨x, (IsPluralModel.mem_union_iff x _ _).mpr
      (Or.inl ((IsPluralModel.mem_sing_iff x x).mpr rfl))⟩
  obtain ⟨s, hF_xy_s⟩ := gemP_axEx hM (funUnion M (funSing M x) (funSing M y)) hxy_ne
  have ⟨hub_s, hcov_s⟩ := (gemP_defFusion hM _ s).mp hF_xy_s
  have hPxs : relPart M x s :=
    hub_s x ((IsPluralModel.mem_union_iff x _ _).mpr
      (Or.inl ((IsPluralModel.mem_sing_iff x x).mpr rfl)))
  have hPys : relPart M y s :=
    hub_s y ((IsPluralModel.mem_union_iff y _ _).mpr
      (Or.inr ((IsPluralModel.mem_sing_iff y y).mpr rfl)))
  have hF_zzy_s : relFusion M (funUnion M zz (funSing M y)) s := by
    rw [gemP_defFusion hM]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [IsPluralModel.mem_union_iff, IsPluralModel.mem_sing_iff] at hw
      rcases hw with hw_zz | hwy
      · exact gemP_trans hM w y s ((hzz w).mp hw_zz).2 hPys
      · rw [hwy]; exact hPys
    · intro w hws
      obtain ⟨v, hv_xy, hOvw⟩ := hcov_s w hws
      rw [IsPluralModel.mem_union_iff, IsPluralModel.mem_sing_iff,
        IsPluralModel.mem_sing_iff] at hv_xy
      rcases hv_xy with hvx | hvy
      · rw [hvx] at hOvw
        obtain ⟨t, htx, htw⟩ := (gemP_defOverlap hM x w).mp hOvw
        obtain ⟨u, hut, huy⟩ := (gemP_defOverlap hM t y).mp (h t htx)
        have hux : relPart M u x := gemP_trans hM u t x hut htx
        have huw : relPart M u w := gemP_trans hM u t w hut htw
        exact ⟨u, (IsPluralModel.mem_union_iff u _ _).mpr (Or.inl ((hzz u).mpr ⟨hux, huy⟩)),
          gemP_overlap_of_part hM huw⟩
      · rw [hvy] at hOvw
        exact ⟨y, (IsPluralModel.mem_union_iff y _ _).mpr
          (Or.inr ((IsPluralModel.mem_sing_iff y y).mpr rfl)), hOvw⟩
  have hsy : s = y := gemP_axFun hM (funUnion M zz (funSing M y)) s y hF_zzy_s hF_zzy_y
  exact hnP (hsy ▸ hPxs)

/-- Lemma 7, part (a) (`\label{wsp}`): Weak Supplementation Principle in
$\mathsf{GEM}^{\mathsf{pl}}_P$: $PP x y \to \exists z, PP z y \land \neg O z x$. -/
theorem gemP_wsp (hM : M ⊨ gemPTheory) {x y : M .ind}
    (hPP : relProperPart M x y) :
    ∃ z : M .ind, relProperPart M z y ∧ ¬ relOverlap M z x := by
  obtain ⟨hPxy, hne⟩ := (gemP_defPP hM x y).mp hPP
  have hnPyx : ¬ relPart M y x := fun hPyx ↦ hne (gemP_antisymm hM x y hPxy hPyx)
  obtain ⟨z, hPzy, hndisj⟩ := gemP_strong_supplementation hM hnPyx
  refine ⟨z, (gemP_defPP hM z y).mpr ⟨hPzy, ?_⟩, hndisj⟩
  intro hzy
  rw [hzy] at hndisj
  exact hndisj (gemP_overlap_symm hM (gemP_overlap_of_part hM hPxy))

/-- Lemma 7, part (b) (`\label{sum=sup}`): Tarski's theorem in $\mathsf{GEM}^{\mathsf{pl}}_P$
that fusion coincides with minimal upper bound:
$F_{zz} x \leftrightarrow \mathrm{Mub}_{zz} x$. -/
theorem gemP_fusion_iff_mub (hM : M ⊨ gemPTheory) (zz : M .plur) (x : M .ind) :
    relFusion M zz x ↔ relMub M zz x := by
  rw [gemP_defFusion hM, gemP_defMub hM]
  constructor
  · rintro ⟨hub, hcov⟩
    refine ⟨?_, hub, ?_⟩
    · obtain ⟨v, hv, _⟩ := hcov x (gemP_refl hM x)
      exact ⟨v, hv⟩
    · intro y hy
      by_contra hnPxy
      obtain ⟨z, hPzx, hndisj⟩ := gemP_strong_supplementation hM hnPxy
      obtain ⟨v, hv_zz, hOvz⟩ := hcov z hPzx
      have hPvy : relPart M v y := hy v hv_zz
      have hOzy : relOverlap M z y :=
        gemP_overlap_mono_right hM (gemP_overlap_symm hM hOvz) hPvy
      exact hndisj hOzy
  · rintro ⟨hne, hub, hmin⟩
    obtain ⟨a, hFzz_a⟩ := gemP_axEx hM zz hne
    have ⟨hub_a, hcov_a⟩ := (gemP_defFusion hM zz a).mp hFzz_a
    have hPxa : relPart M x a := hmin a hub_a
    have hPax : relPart M a x := by
      by_contra hnPax
      obtain ⟨z, hPza, hndisj⟩ := gemP_strong_supplementation hM hnPax
      obtain ⟨v, hv_zz, hOvz⟩ := hcov_a z hPza
      have hPvx : relPart M v x := hub v hv_zz
      have hOzx : relOverlap M z x :=
        gemP_overlap_mono_right hM (gemP_overlap_symm hM hOvz) hPvx
      exact hndisj hOzx
    have hxa : x = a := gemP_antisymm hM x a hPxa hPax
    exact hxa ▸ ⟨hub_a, hcov_a⟩

/-- Lemma 8 (`\label{lid}`): in $\mathsf{GEM}^{\mathsf{pl}}_P$, axiom `\label{fs}` holds:
$F_{\mathsf{I} y} x \to x = y$. -/
theorem gemP_id_fusion (hM : M ⊨ gemPTheory) {y x : M .ind}
    (hF : relFusion M (funSing M y) x) : x = y := by
  let _ := isPluralModel_of_models_gemPTheory hM
  have ⟨hub, _⟩ := (gemP_defFusion hM (funSing M y) x).mp hF
  have hPyx : relPart M y x := hub y ((IsPluralModel.mem_sing_iff y y).mpr rfl)
  have ⟨_, _, hmin⟩ := (gemP_defMub hM (funSing M y) x).mp ((gemP_fusion_iff_mub hM _ x).mp hF)
  have hPxy : relPart M x y := hmin y fun v hv ↦ by
    rw [IsPluralModel.mem_sing_iff] at hv
    exact hv ▸ gemP_refl hM y
  exact gemP_antisymm hM x y hPxy hPyx

/-- Lemma 9 (fusion extensionality, `\label{ext}`): in $\mathsf{GEM}^{\mathsf{pl}}_P$,
$F_{zz} x \land F_{yy} x \land F_{uu \cup zz} v \to F_{uu \cup yy} v$. -/
theorem gemP_ext_fusion (hM : M ⊨ gemPTheory) {zz yy uu : M .plur} {x v : M .ind}
    (h1 : relFusion M zz x) (h2 : relFusion M yy x)
    (h3 : relFusion M (funUnion M uu zz) v) :
    relFusion M (funUnion M uu yy) v := by
  let _ := isPluralModel_of_models_gemPTheory hM
  have ⟨hub3, hcov3⟩ := (gemP_defFusion hM (funUnion M uu zz) v).mp h3
  have ⟨_, _, hmin1⟩ := (gemP_defMub hM zz x).mp ((gemP_fusion_iff_mub hM zz x).mp h1)
  have hPxv : relPart M x v :=
    hmin1 v fun z hz ↦ hub3 z ((IsPluralModel.mem_union_iff z uu zz).mpr (Or.inr hz))
  have ⟨hub2, hcov2⟩ := (gemP_defFusion hM yy x).mp h2
  have ⟨hub1, _⟩ := (gemP_defFusion hM zz x).mp h1
  rw [gemP_defFusion hM]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [IsPluralModel.mem_union_iff] at hz
    rcases hz with hzu | hzy
    · exact hub3 z ((IsPluralModel.mem_union_iff z uu zz).mpr (Or.inl hzu))
    · exact gemP_trans hM z x v (hub2 z hzy) hPxv
  · intro u huv
    by_contra hnone
    push Not at hnone
    have hstar : ∀ y : M .ind, relIsOneOf M y uu → ¬ relOverlap M u y := fun y hy hOu ↦
      hnone y ((IsPluralModel.mem_union_iff y uu yy).mpr (Or.inl hy)) (gemP_overlap_symm hM hOu)
    have hstar2 : ∀ y : M .ind, relIsOneOf M y yy → ¬ relOverlap M u y := fun y hy hOu ↦
      hnone y ((IsPluralModel.mem_union_iff y uu yy).mpr (Or.inr hy)) (gemP_overlap_symm hM hOu)
    obtain ⟨a, ha_uz, hOau⟩ := hcov3 u huv
    rw [IsPluralModel.mem_union_iff] at ha_uz
    rcases ha_uz with ha_uu | ha_zz
    · exact hstar a ha_uu (gemP_overlap_symm hM hOau)
    · have hPax : relPart M a x := hub1 a ha_zz
      have hOux : relOverlap M u x :=
        gemP_overlap_mono_right hM (gemP_overlap_symm hM hOau) hPax
      obtain ⟨b, hbu, hbx⟩ := (gemP_defOverlap hM u x).mp hOux
      obtain ⟨y, hy_yy, hOyb⟩ := hcov2 b hbx
      have hOuy : relOverlap M u y :=
        gemP_overlap_symm hM (gemP_overlap_mono_right hM hOyb hbu)
      exact hstar2 y hy_yy hOuy

/-- Lemma 10 (`\label{LMScomp}`): in $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$, the principle
of constructiveness of composition `\label{comp}` holds:
$F_{zz \cup \mathsf{I} x} y \land F_{zz} y \to
\exists vv, vv \preccurlyeq \mathsf{U} zz \land F_{vv} x \land \exists z, z \prec vv$. -/
theorem gemP_comp_fusion (hM : M ⊨ gemPDefTheory) {zz : M .plur} {x y : M .ind}
    (hFzx : relFusion M (funUnion M zz (funSing M x)) y) (hFz : relFusion M zz y) :
    ∃ vv : M .plur,
      Subplur M vv (funComp M zz) ∧ relFusion M vv x ∧ ∃ z : M .ind, relIsOneOf M z vv := by
  have hP := gemP_of_gemPDef hM
  let _ := isPluralModel_of_models_gemPTheory hP
  have ⟨hub_zx, _⟩ := (gemP_defFusion hP (funUnion M zz (funSing M x)) y).mp hFzx
  have hPxy : relPart M x y :=
    hub_zx x ((IsPluralModel.mem_union_iff x zz (funSing M x)).mpr
      (Or.inr ((IsPluralModel.mem_sing_iff x x).mpr rfl)))
  -- Instantiate syntactic unrestricted comprehension for `u ≺ zz* ↔ P u x ∧ u ≺ U zz`
  let φStar : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) [.ind, .ind, .plur] :=
    partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⊓
      isOneOfFormula (bvarTerm .zero) (compTerm (bvarTerm (.succ (.succ .zero))))
  let env : ∀ ⦃s⦄, BVar ([.ind, .plur] : List MereologySort) s → M s
    | _, .zero => x
    | _, .succ .zero => zz
  obtain ⟨zzStar, hzzStar_spec⟩ := IsPluralModel.comprehension φStar env
  have hzzStar : ∀ u : M .ind,
      relIsOneOf M u zzStar ↔ relPart M u x ∧ relIsOneOf M u (funComp M zz) := by
    intro u
    simpa [φStar, env] using hzzStar_spec u
  have hzzStar_sub : Subplur M zzStar (funComp M zz) := fun u hu ↦ ((hzzStar u).mp hu).2
  have ⟨_, hcov_z⟩ := (gemP_defFusion hP zz y).mp hFz
  have hzzStar_ne : ∃ u : M .ind, relIsOneOf M u zzStar := by
    obtain ⟨z, hz_zz, hOzx⟩ := hcov_z x hPxy
    obtain ⟨u, huz, hux⟩ := (gemP_defOverlap hP z x).mp hOzx
    exact ⟨u, (hzzStar u).mpr ⟨hux, (gemPDef_defComp hM zz u).mpr ⟨z, hz_zz, huz⟩⟩⟩
  obtain ⟨a, hFstar_a⟩ := gemP_axEx hP zzStar hzzStar_ne
  have ⟨_, _, hmin_a⟩ :=
    (gemP_defMub hP zzStar a).mp ((gemP_fusion_iff_mub hP zzStar a).mp hFstar_a)
  have hPax : relPart M a x := hmin_a x fun u hu ↦ ((hzzStar u).mp hu).1
  have hax : a = x := by
    by_contra hne
    have hPPax : relProperPart M a x := (gemP_defPP hP a x).mpr ⟨hPax, hne⟩
    obtain ⟨v, hPPvx, hndisj⟩ := gemP_wsp hP hPPax
    have hPvx : relPart M v x := ((gemP_defPP hP v x).mp hPPvx).1
    have hno_Ovt : ∀ t : M .ind, relIsOneOf M t zz → ¬ relOverlap M v t := by
      intro t ht hOvt
      obtain ⟨u, huv, hut⟩ := (gemP_defOverlap hP v t).mp hOvt
      have hPux : relPart M u x := gemP_trans hP u v x huv hPvx
      have hu_star : relIsOneOf M u zzStar :=
        (hzzStar u).mpr ⟨hPux, (gemPDef_defComp hM zz u).mpr ⟨t, ht, hut⟩⟩
      have hPua : relPart M u a := ((gemP_defFusion hP zzStar a).mp hFstar_a).1 u hu_star
      exact hndisj ((gemP_defOverlap hP v a).mpr ⟨u, huv, hPua⟩)
    have hPvy : relPart M v y := gemP_trans hP v x y hPvx hPxy
    obtain ⟨t, ht_zz, hOtv⟩ := hcov_z v hPvy
    exact hno_Ovt t ht_zz (gemP_overlap_symm hP hOtv)
  exact ⟨zzStar, hzzStar_sub, hax ▸ hFstar_a, hzzStar_ne⟩

/-- Lemma 11 (`\label{WSP+tosep}`): in $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$, axiom
`\label{WSP}` holds. -/
theorem gemP_wsp_fusion (hM : M ⊨ gemPDefTheory) {x y : M .ind}
    (hF : relFusion M (funUnion M (funSing M x) (funSing M y)) y) (hne : x ≠ y) :
    ∃ z : M .ind,
      relIsOneOf M z (funComp M (funSing M y)) ∧
      ¬ ∃ u : M .ind,
        relFusion M (funInter M (funComp M (funSing M x)) (funComp M (funSing M z))) u := by
  have hP := gemP_of_gemPDef hM
  let _ := isPluralModel_of_models_gemPTheory hP
  have hPxy : relPart M x y :=
    ((gemP_defFusion hP _ y).mp hF).1 x
      ((IsPluralModel.mem_union_iff x (funSing M x) (funSing M y)).mpr
        (Or.inl ((IsPluralModel.mem_sing_iff x x).mpr rfl)))
  have hPPxy : relProperPart M x y := (gemP_defPP hP x y).mpr ⟨hPxy, hne⟩
  obtain ⟨a, hPPay, hndisj⟩ := gemP_wsp hP hPPxy
  have hPay : relPart M a y := ((gemP_defPP hP a y).mp hPPay).1
  refine ⟨a, (gemPDef_defComp hM (funSing M y) a).mpr
    ⟨y, (IsPluralModel.mem_sing_iff y y).mpr rfl, hPay⟩, ?_⟩
  rintro ⟨b, hFb⟩
  obtain ⟨z, hz_inter, _⟩ := ((gemP_defFusion hP _ b).mp hFb).2 b (gemP_refl hP b)
  rw [IsPluralModel.mem_inter_iff] at hz_inter
  obtain ⟨w₁, hw₁, hPzw₁⟩ := (gemPDef_defComp hM (funSing M x) z).mp hz_inter.1
  obtain ⟨w₂, hw₂, hPzw₂⟩ := (gemPDef_defComp hM (funSing M a) z).mp hz_inter.2
  rw [IsPluralModel.mem_sing_iff] at hw₁ hw₂
  rw [hw₁] at hPzw₁
  rw [hw₂] at hPzw₂
  exact hndisj ((gemP_defOverlap hP a x).mpr ⟨z, hPzw₂, hPzw₁⟩)

/-- Lemma 12 (`\label{lemextF}`): in $\mathsf{GEM}^{\mathsf{pl}}_P$, axiom `\label{F=}` holds:
$F_{zz} x \land zz \approx yy \to F_{yy} x$. -/
theorem gemP_cong_fusion (hM : M ⊨ gemPTheory) {zz yy : M .plur} {x : M .ind}
    (hF : relFusion M zz x) (heq : PlurEq M zz yy) :
    relFusion M yy x := by
  have ⟨hub, hcov⟩ := (gemP_defFusion hM zz x).mp hF
  rw [gemP_defFusion hM]
  refine ⟨fun a ha ↦ hub a (heq.2 a ha), fun b hbx ↦ ?_⟩
  obtain ⟨c, hc_zz, hOcb⟩ := hcov b hbx
  exact ⟨c, heq.1 c hc_zz, hOcb⟩

/-- Lemma 13 (`\label{defPF}`): in $\mathsf{GEM}^{\mathsf{pl}}_P$, definition `\label{dfing}`
is a thesis: $P x y \leftrightarrow \exists zz, F_{zz} y \land x \prec zz$. -/
theorem gemP_defPartFromFusion (hM : M ⊨ gemPTheory) (x y : M .ind) :
    relPart M x y ↔ ∃ zz : M .plur, relFusion M zz y ∧ relIsOneOf M x zz := by
  let _ := isPluralModel_of_models_gemPTheory hM
  constructor
  · intro hPxy
    refine ⟨funUnion M (funSing M x) (funSing M y), ?_,
      (IsPluralModel.mem_union_iff x _ _).mpr
        (Or.inl ((IsPluralModel.mem_sing_iff x x).mpr rfl))⟩
    rw [gemP_defFusion hM]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [IsPluralModel.mem_union_iff, IsPluralModel.mem_sing_iff,
        IsPluralModel.mem_sing_iff] at hz
      rcases hz with hzx | hzy
      · rw [hzx]; exact hPxy
      · rw [hzy]; exact gemP_refl hM y
    · intro a hay
      exact ⟨y, (IsPluralModel.mem_union_iff y _ _).mpr
          (Or.inr ((IsPluralModel.mem_sing_iff y y).mpr rfl)),
        gemP_overlap_symm hM (gemP_overlap_of_part hM hay)⟩
  · rintro ⟨zz, hF, hx⟩
    exact ((gemP_defFusion hM zz y).mp hF).1 x hx

/-- Lemma 14 (`\label{defUF}`): in $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$, definition
`\label{defUcpn}` is a thesis:
$x \prec \mathsf{U} zz \leftrightarrow
\exists z, z \prec zz \land \exists yy, F_{yy} z \land x \prec yy$. -/
theorem gemP_defCompFusion (hM : M ⊨ gemPDefTheory) (zz : M .plur) (x : M .ind) :
    relIsOneOf M x (funComp M zz) ↔
      ∃ z : M .ind, relIsOneOf M z zz ∧
        ∃ yy : M .plur, relFusion M yy z ∧ relIsOneOf M x yy := by
  rw [gemPDef_defComp hM zz x]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  exact gemP_defPartFromFusion (gemP_of_gemPDef hM) x z

/-- Theorem 2 (`\label{FsubP}`), model-theoretic form: every model of
$\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$ models
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$. -/
theorem models_gemFDefTheory_of_models_gemPDefTheory (hM : M ⊨ gemPDefTheory) :
    M ⊨ gemFDefTheory := by
  have hP := gemP_of_gemPDef hM
  intro φ hφ
  rcases hφ with hF | hrest
  · rcases hF with hpl | hax
    · exact hP φ (Or.inl hpl)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact realize_axExFusion_iff.mpr (gemP_axEx hP)
      · exact realize_axCongFusion_iff.mpr fun _ _ _ hF heq ↦ gemP_cong_fusion hP hF heq
      · exact realize_axExtFusion_iff.mpr fun _ _ _ _ _ h1 h2 h3 ↦ gemP_ext_fusion hP h1 h2 h3
      · exact realize_axIdFusion_iff.mpr fun _ _ hF ↦ gemP_id_fusion hP hF
      · exact realize_axCompFusion_iff.mpr fun _ _ _ h1 h2 ↦ gemP_comp_fusion hM h1 h2
      · exact realize_axWspFusion_iff.mpr fun _ _ hF hne ↦ gemP_wsp_fusion hM hF hne
      · exact realize_defCompFusion_iff.mpr (gemP_defCompFusion hM)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrest
    rcases hrest with rfl | rfl | rfl | rfl
    · exact realize_defPartFromFusion_iff.mpr (gemP_defPartFromFusion hP)
    · exact hP defOverlap (by simp)
    · exact hP defPPFromPart (by simp)
    · exact hP defMub (by simp)

end PartToFusionProofs

/-! ### 4. Semantic Consequence Theorems in `FirstOrder.MSLanguage` -/

private lemma emptyVal_eq {M : MereologySort → Type*} (v : ∀ s, Empty → M s) :
    v = fun _ ↦ Empty.elim :=
  funext fun _ ↦ funext fun e ↦ e.elim

/-- Syntactic/semantic entailment for Lemma 7, part (a) (`\label{wsp}`):
$\mathsf{GEM}^{\mathsf{pl}}_P \models \mathtt{WSP}$. -/
theorem gemPTheory_entails_wsp : gemPTheory ⊨ᵇ sentWsp := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentWsp
  simp only [sentWsp, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf,
    MSBoundedFormula.realize_not, realize_properPartFormula, realize_overlapFormula,
    MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact fun _ _ hPP ↦ gemP_wsp hM hPP

/-- Syntactic/semantic entailment for Lemma 7, part (b) (`\label{sum=sup}`):
$\mathsf{GEM}^{\mathsf{pl}}_P \models F_{zz} x \leftrightarrow \mathrm{Mub}_{zz} x$. -/
theorem gemPTheory_entails_fusionIffMub : gemPTheory ⊨ᵇ sentFusionIffMub := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentFusionIffMub
  simp only [sentFusionIffMub, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_iff, realize_fusionFormula, realize_mubFormula, MSTerm.realize_var,
    Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact gemP_fusion_iff_mub hM

/-- Theorem 2 (`\label{FsubP}`), entailment form: every sentence of
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ is a logical consequence of
$\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$. -/
theorem gemPDefTheory_entails_gemFDefTheory :
    ∀ φ ∈ gemFDefTheory, gemPDefTheory ⊨ᵇ φ := by
  intro φ hφ M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  exact models_gemFDefTheory_of_models_gemPDefTheory hM φ hφ

end Papers.arxiv_2312_15381
