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
# Deriving $\mathsf{GEM}^{\mathsf{pl}}_P$ from $\mathsf{GEM}^{\mathsf{pl}}_F + \mathtt{df}P_F$

This module formalizes the first direction of Section 4 of Marcin Łyczak, *Classical Mereology is
Axiomatizable Using Primitive Fusion in Two-Sorted Logic* (`arXiv:2312.15381`): every theorem and
definition of $\mathsf{GEM}^{\mathsf{pl}}_P$ (and the defining axiom `\label{UP}` for
$\mathsf{U}$) is derivable from $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$.

Every lemma follows the proof in `main.tex` inside an arbitrary
two-sorted `mereologyLang`-structure `M` modeling `gemFDefTheory`, and also exports the
corresponding syntactic semantic-consequence theorem `gemFDefTheory ⊨ᵇ σ` for every derived
sentence `σ`.

## Main declarations

- `Papers.arxiv_2312_15381.gemF_fusion_sing` (`\label{FIx}`): $F_{\mathsf{I} x} x$.
- `Papers.arxiv_2312_15381.gemF_part_iff_fusion_pair` (`\label{PP}`):
  $P x y \leftrightarrow F_{\mathsf{I} x \cup \mathsf{I} y} y$.
- `Papers.arxiv_2312_15381.gemF_part_refl`, `Papers.arxiv_2312_15381.gemF_part_antisymm`,
  `Papers.arxiv_2312_15381.gemF_part_trans` (Lemma `\label{lemmartrant}`): reflexivity
  (`\label{ring}`), antisymmetry (`\label{antising}`), and transitivity (`\label{transing}`)
  of $P$.
- `Papers.arxiv_2312_15381.gemF_fusion_unique` (uniqueness of fusion, `\label{fsum}`):
  $F_{zz} x \land F_{zz} y \to x = y$.
- `Papers.arxiv_2312_15381.gemF_fusion_imp_lesniewski` (Lemma `\label{cltosum}`):
  $F_{zz} x \to \forall_{y \prec zz}(P y x) \land \forall y(P y x \to \exists_{v \prec zz} O v y)$.
- `Papers.arxiv_2312_15381.gemF_fusion_comp_sing` (Lemma `\label{FUIx}`):
  $F_{\mathsf{U}\mathsf{I} x} x$.
- `Papers.arxiv_2312_15381.gemF_lesniewski_imp_fusion` (Lemma `\label{sumtocl}`):
  $\forall_{y \prec zz}(P y x) \land
  \forall y(P y x \to \exists_{v \prec zz} O v y) \to F_{zz} x$.
- `Papers.arxiv_2312_15381.gemF_mem_comp_iff`: derivation of `\label{UP}` in
  $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$.
- `Papers.arxiv_2312_15381.models_gemPTheory_of_models_gemFDefTheory` and
  `Papers.arxiv_2312_15381.models_gemPDefTheory_of_models_gemFDefTheory` (Theorem `\label{PsubF}`):
  $\mathsf{GEM}^{\mathsf{pl}}_P \subseteq \mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ and
  $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP} \subseteq
  \mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 135–192 and 278):
- Lemma 1 (`\label{FIx}`, `\label{PP}`): `Papers.arxiv_2312_15381.gemF_fusion_sing`,
  `Papers.arxiv_2312_15381.gemF_part_iff_fusion_pair`,
  `Papers.arxiv_2312_15381.gemFDefTheory_entails_fusionSing`,
  `Papers.arxiv_2312_15381.gemFDefTheory_entails_partIffFusionPair`.
- Lemma 2 (`\label{lemmartrant}`): `Papers.arxiv_2312_15381.gemF_part_refl`,
  `Papers.arxiv_2312_15381.gemF_part_antisymm`, `Papers.arxiv_2312_15381.gemF_part_trans`.
- Lemma 3 (uniqueness of fusion, `\label{fsum}`): `Papers.arxiv_2312_15381.gemF_fusion_unique`.
- Lemma 4 (`\label{cltosum}`): `Papers.arxiv_2312_15381.gemF_fusion_imp_lesniewski`.
- Lemma 5 (`\label{FUIx}`): `Papers.arxiv_2312_15381.gemF_fusion_comp_sing`.
- Lemma 6 (`\label{sumtocl}`): `Papers.arxiv_2312_15381.gemF_lesniewski_imp_fusion`.
- Theorem 1 (`\label{PsubF}`): `Papers.arxiv_2312_15381.models_gemPTheory_of_models_gemFDefTheory`,
  `Papers.arxiv_2312_15381.gemFDefTheory_entails_gemPTheory`.
-/

@[expose] public section

namespace Papers.arxiv_2312_15381

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. Syntactic Sentences for Intermediate Lemmas in Section 4 (F → P) -/

/-- Sentence `(\label{FIx})`: $\forall x, F_{\mathsf{I} x} x$. -/
def sentFusionSing : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind
    (fusionFormula (singTerm (bvarTerm .zero)) (bvarTerm .zero))

/-- Sentence `(\label{PP})`: $\forall x, \forall y, P x y \leftrightarrow
F_{\mathsf{I} x \cup \mathsf{I} y} y$. -/
def sentPartIffFusionPair : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      fusionFormula
        (unionTerm (singTerm (bvarTerm (.succ .zero))) (singTerm (bvarTerm .zero)))
        (bvarTerm .zero)))

/-- Sentence for Lemma `\label{cltosum}`:
$\forall zz, \forall x, F_{zz} x \to
(\forall y, y \prec zz \to P y x) \land
(\forall y, P y x \to \exists v, v \prec zz \land O v y)$. -/
def sentFusionImpLesniewski : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (fusionFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⟹
      (MSBoundedFormula.all .ind
          (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⟹
            partFormula (bvarTerm .zero) (bvarTerm (.succ .zero))) ⊓
        MSBoundedFormula.all .ind
          (partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⟹
            MSBoundedFormula.ex .ind
              (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ (.succ .zero)))) ⊓
                overlapFormula (bvarTerm .zero) (bvarTerm (.succ .zero)))))))

/-- Sentence for Lemma `\label{FUIx}`: $\forall x, F_{\mathsf{U} \mathsf{I} x} x$. -/
def sentFusionCompSing : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind
    (fusionFormula (compTerm (singTerm (bvarTerm .zero))) (bvarTerm .zero))

/-- Sentence for Lemma `\label{sumtocl}`:
$\forall zz, \forall x,
((\forall y, y \prec zz \to P y x) \land
(\forall y, P y x \to \exists v, v \prec zz \land O v y)) \to F_{zz} x$. -/
def sentLesniewskiImpFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    ((MSBoundedFormula.all .ind
          (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⟹
            partFormula (bvarTerm .zero) (bvarTerm (.succ .zero))) ⊓
        MSBoundedFormula.all .ind
          (partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⟹
            MSBoundedFormula.ex .ind
              (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ (.succ .zero)))) ⊓
                overlapFormula (bvarTerm .zero) (bvarTerm (.succ .zero))))) ⟹
      fusionFormula (bvarTerm (.succ .zero)) (bvarTerm .zero)))

/-! ### 2. Semantic Extraction Helpers for Models of `gemFDefTheory` -/

section FusionToPartProofs

variable {M : MereologySort → Type*} [mereologyLang.MSStructure M]

private lemma isPluralModel_of_models_gemFDefTheory (hM : M ⊨ gemFDefTheory) :
    IsPluralModel M :=
  ⟨fun φ hφ ↦ hM φ (Or.inl (Or.inl hφ))⟩

private lemma gemF_axEx (hM : M ⊨ gemFDefTheory) :
    ∀ zz : M .plur, (∃ x : M .ind, relIsOneOf M x zz) → ∃ y : M .ind, relFusion M zz y :=
  realize_axExFusion_iff.mp (hM axExFusion (by simp))

private lemma gemF_axCong (hM : M ⊨ gemFDefTheory) :
    ∀ xx yy : M .plur, ∀ z : M .ind,
      relFusion M xx z → PlurEq M xx yy → relFusion M yy z :=
  realize_axCongFusion_iff.mp (hM axCongFusion (by simp))

private lemma gemF_axExt (hM : M ⊨ gemFDefTheory) :
    ∀ zz yy uu : M .plur, ∀ x v : M .ind,
      relFusion M zz x → relFusion M yy x → relFusion M (funUnion M uu zz) v →
        relFusion M (funUnion M uu yy) v :=
  realize_axExtFusion_iff.mp (hM axExtFusion (by simp))

private lemma gemF_axId (hM : M ⊨ gemFDefTheory) :
    ∀ y x : M .ind, relFusion M (funSing M y) x → x = y :=
  realize_axIdFusion_iff.mp (hM axIdFusion (by simp))

private lemma gemF_axComp (hM : M ⊨ gemFDefTheory) :
    ∀ zz : M .plur, ∀ x y : M .ind,
      relFusion M (funUnion M zz (funSing M x)) y → relFusion M zz y →
        ∃ vv : M .plur,
          Subplur M vv (funComp M zz) ∧ relFusion M vv x ∧ ∃ z : M .ind, relIsOneOf M z vv :=
  realize_axCompFusion_iff.mp (hM axCompFusion (by simp))

private lemma gemF_axWsp (hM : M ⊨ gemFDefTheory) :
    ∀ x y : M .ind,
      relFusion M (funUnion M (funSing M x) (funSing M y)) y → x ≠ y →
        ∃ z : M .ind,
          relIsOneOf M z (funComp M (funSing M y)) ∧
          ¬ ∃ u : M .ind,
            relFusion M (funInter M (funComp M (funSing M x)) (funComp M (funSing M z))) u :=
  realize_axWspFusion_iff.mp (hM axWspFusion (by simp))

private lemma gemF_defComp (hM : M ⊨ gemFDefTheory) :
    ∀ zz : M .plur, ∀ x : M .ind,
      relIsOneOf M x (funComp M zz) ↔
        ∃ z : M .ind, relIsOneOf M z zz ∧
          ∃ yy : M .plur, relFusion M yy z ∧ relIsOneOf M x yy :=
  realize_defCompFusion_iff.mp (hM defCompFusion (by simp))

private lemma gemF_defPart (hM : M ⊨ gemFDefTheory) :
    ∀ x y : M .ind, relPart M x y ↔ ∃ zz : M .plur, relFusion M zz y ∧ relIsOneOf M x zz :=
  realize_defPartFromFusion_iff.mp (hM defPartFromFusion (by simp))

private lemma gemF_defOverlap (hM : M ⊨ gemFDefTheory) :
    ∀ x y : M .ind, relOverlap M x y ↔ ∃ z : M .ind, relPart M z x ∧ relPart M z y :=
  realize_defOverlap_iff.mp (hM defOverlap (by simp))

/-! ### 3. Section 4 Lemmas in $\mathsf{GEM}^{\mathsf{pl}}_F + \mathtt{df}P_F$ -/

/-- Lemma 1, part (a) (`\label{FIx}`): every individual $x$ is a fusion of its singleton
plurality $\mathsf{I} x$, i.e., $F_{\mathsf{I} x} x$. -/
theorem gemF_fusion_sing (hM : M ⊨ gemFDefTheory) (x : M .ind) :
    relFusion M (funSing M x) x := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  have hx : ∃ z : M .ind, relIsOneOf M z (funSing M x) :=
    ⟨x, (IsPluralModel.mem_sing_iff x x).mpr rfl⟩
  obtain ⟨y, hy⟩ := gemF_axEx hM (funSing M x) hx
  have hyx : y = x := gemF_axId hM x y hy
  exact hyx ▸ hy

/-- Lemma 1, part (b) (`\label{PP}`):
$P x y \leftrightarrow F_{\mathsf{I} x \cup \mathsf{I} y} y$. -/
theorem gemF_part_iff_fusion_pair (hM : M ⊨ gemFDefTheory) (x y : M .ind) :
    relPart M x y ↔ relFusion M (funUnion M (funSing M x) (funSing M y)) y := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  constructor
  · intro hPxy
    obtain ⟨aa, hFaa, hxaa⟩ := (gemF_defPart hM x y).mp hPxy
    have heq : PlurEq M aa (funUnion M (funSing M x) aa) :=
      IsPluralModel.plurEq_sing_union_of_mem hxaa
    have hFxa : relFusion M (funUnion M (funSing M x) aa) y :=
      gemF_axCong hM aa _ y hFaa heq
    exact gemF_axExt hM aa (funSing M y) (funSing M x) y y hFaa (gemF_fusion_sing hM y) hFxa
  · intro hF
    refine (gemF_defPart hM x y).mpr ⟨funUnion M (funSing M x) (funSing M y), hF, ?_⟩
    rw [IsPluralModel.mem_union_iff, IsPluralModel.mem_sing_iff]
    exact Or.inl rfl

/-- Lemma 2 (`\label{lemmartrant}`), reflexivity (`\label{ring}`): $P x x$. -/
theorem gemF_part_refl (hM : M ⊨ gemFDefTheory) (x : M .ind) :
    relPart M x x := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  exact (gemF_defPart hM x x).mpr
    ⟨funSing M x, gemF_fusion_sing hM x, (IsPluralModel.mem_sing_iff x x).mpr rfl⟩

/-- Lemma 2 (`\label{lemmartrant}`), antisymmetry (`\label{antising}`):
$P x y \land P y x \to x = y$. -/
theorem gemF_part_antisymm (hM : M ⊨ gemFDefTheory) {x y : M .ind}
    (hxy : relPart M x y) (hyx : relPart M y x) : x = y := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  have hFxy_y : relFusion M (funUnion M (funSing M x) (funSing M y)) y :=
    (gemF_part_iff_fusion_pair hM x y).mp hxy
  have hFyx_x : relFusion M (funUnion M (funSing M y) (funSing M x)) x :=
    (gemF_part_iff_fusion_pair hM y x).mp hyx
  have hFxy_x : relFusion M (funUnion M (funSing M x) (funSing M y)) x :=
    gemF_axCong hM _ _ x hFyx_x (IsPluralModel.plurEq_union_comm _ _)
  have heq1 : PlurEq M (funUnion M (funSing M x) (funSing M y))
      (funUnion M (funSing M x) (funUnion M (funSing M x) (funSing M y))) := by
    rw [plurEq_iff]; intro z
    simp only [IsPluralModel.mem_union_iff]
    tauto
  have hFxxy_y :
      relFusion M (funUnion M (funSing M x) (funUnion M (funSing M x) (funSing M y))) y :=
    gemF_axCong hM _ _ y hFxy_y heq1
  have hFxx_y : relFusion M (funUnion M (funSing M x) (funSing M x)) y :=
    gemF_axExt hM (funUnion M (funSing M x) (funSing M y)) (funSing M x) (funSing M x) x y
      hFxy_x (gemF_fusion_sing hM x) hFxxy_y
  have hFx_y : relFusion M (funSing M x) y :=
    gemF_axCong hM _ _ y hFxx_y (IsPluralModel.plurEq_union_self _)
  exact (gemF_axId hM x y hFx_y).symm

/-- Lemma 2 (`\label{lemmartrant}`), transitivity (`\label{transing}`):
$P x y \land P y z \to P x z$. -/
theorem gemF_part_trans (hM : M ⊨ gemFDefTheory) {x y z : M .ind}
    (hxy : relPart M x y) (hyz : relPart M y z) : relPart M x z := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  have hFxy_y : relFusion M (funUnion M (funSing M x) (funSing M y)) y :=
    (gemF_part_iff_fusion_pair hM x y).mp hxy
  have hFyz_z : relFusion M (funUnion M (funSing M y) (funSing M z)) z :=
    (gemF_part_iff_fusion_pair hM y z).mp hyz
  have hFzy_z : relFusion M (funUnion M (funSing M z) (funSing M y)) z :=
    gemF_axCong hM _ _ z hFyz_z (IsPluralModel.plurEq_union_comm _ _)
  have hFzxy_z :
      relFusion M (funUnion M (funSing M z) (funUnion M (funSing M x) (funSing M y))) z :=
    gemF_axExt hM (funSing M y) (funUnion M (funSing M x) (funSing M y)) (funSing M z) y z
      (gemF_fusion_sing hM y) hFxy_y hFzy_z
  refine (gemF_defPart hM x z).mpr ⟨_, hFzxy_z, ?_⟩
  simp

/-- Lemma 3 (uniqueness of fusion, `\label{fsum}`): $F_{zz} x \land F_{zz} y \to x = y$. -/
theorem gemF_fusion_unique (hM : M ⊨ gemFDefTheory) {zz : M .plur} {x y : M .ind}
    (hx : relFusion M zz x) (hy : relFusion M zz y) : x = y := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  have hzz_y : relFusion M (funUnion M zz zz) y :=
    gemF_axCong hM zz (funUnion M zz zz) y hy (plurEq_symm (IsPluralModel.plurEq_union_self zz))
  have hzx_y : relFusion M (funUnion M zz (funSing M x)) y :=
    gemF_axExt hM zz (funSing M x) zz x y hx (gemF_fusion_sing hM x) hzz_y
  have hPxy : relPart M x y := by
    refine (gemF_defPart hM x y).mpr ⟨funUnion M zz (funSing M x), hzx_y, ?_⟩
    simp
  have hzz_x : relFusion M (funUnion M zz zz) x :=
    gemF_axCong hM zz (funUnion M zz zz) x hx (plurEq_symm (IsPluralModel.plurEq_union_self zz))
  have hzy_x : relFusion M (funUnion M zz (funSing M y)) x :=
    gemF_axExt hM zz (funSing M y) zz y x hy (gemF_fusion_sing hM y) hzz_x
  have hPyx : relPart M y x := by
    refine (gemF_defPart hM y x).mpr ⟨funUnion M zz (funSing M y), hzy_x, ?_⟩
    simp
  exact gemF_part_antisymm hM hPxy hPyx

/-- Auxiliary observation connecting `\label{defUcpn}` and `\label{dfing}`:
$x \prec \mathsf{U} zz \leftrightarrow \exists y, y \prec zz \land P x y$ (`\label{UP}`). -/
theorem gemF_mem_comp_iff (hM : M ⊨ gemFDefTheory) (zz : M .plur) (x : M .ind) :
    relIsOneOf M x (funComp M zz) ↔ ∃ y : M .ind, relIsOneOf M y zz ∧ relPart M x y := by
  rw [gemF_defComp hM zz x]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  exact (gemF_defPart hM x y).symm

/-- Specialization of `gemF_mem_comp_iff` to a singleton plurality:
$z \prec \mathsf{U} \mathsf{I} x \leftrightarrow P z x$. -/
lemma gemF_mem_comp_sing_iff (hM : M ⊨ gemFDefTheory) (x z : M .ind) :
    relIsOneOf M z (funComp M (funSing M x)) ↔ relPart M z x := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  rw [gemF_mem_comp_iff hM (funSing M x) z]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rw [IsPluralModel.mem_sing_iff] at hy
    exact hy ▸ hzy
  · intro hzx
    exact ⟨x, (IsPluralModel.mem_sing_iff x x).mpr rfl, hzx⟩

/-- Lemma 4 (`\label{cltosum}`): any fusion in $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$
satisfies Leśniewski's fusion condition:
$F_{zz} x \to (\forall_{y \prec zz} P y x) \land
(\forall y, P y x \to \exists_{v \prec zz} O v y)$. -/
theorem gemF_fusion_imp_lesniewski (hM : M ⊨ gemFDefTheory) {zz : M .plur} {x : M .ind}
    (hF : relFusion M zz x) :
    (∀ y : M .ind, relIsOneOf M y zz → relPart M y x) ∧
    (∀ y : M .ind, relPart M y x → ∃ v : M .ind, relIsOneOf M v zz ∧ relOverlap M v y) := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  refine ⟨fun y hy ↦ (gemF_defPart hM y x).mpr ⟨zz, hF, hy⟩, fun y hPyx ↦ ?_⟩
  have hFyx_x : relFusion M (funUnion M (funSing M y) (funSing M x)) x :=
    (gemF_part_iff_fusion_pair hM y x).mp hPyx
  have hFxy_x : relFusion M (funUnion M (funSing M x) (funSing M y)) x :=
    gemF_axCong hM _ _ x hFyx_x (IsPluralModel.plurEq_union_comm _ _)
  have hFzy_x : relFusion M (funUnion M zz (funSing M y)) x := by
    have h1 := gemF_axExt hM (funSing M x) zz (funSing M y) x x
      (gemF_fusion_sing hM x) hF hFyx_x
    exact gemF_axCong hM _ _ x h1 (IsPluralModel.plurEq_union_comm _ _)
  obtain ⟨aa, haa_sub, hFaa_y, a, ha_aa⟩ := gemF_axComp hM zz y x hFzy_x hF
  have ha_Uzz : relIsOneOf M a (funComp M zz) := haa_sub a ha_aa
  obtain ⟨v, hv_zz, yy, hFyy_v, ha_yy⟩ := (gemF_defComp hM zz a).mp ha_Uzz
  have hPav : relPart M a v := (gemF_defPart hM a v).mpr ⟨yy, hFyy_v, ha_yy⟩
  have hPay : relPart M a y := (gemF_defPart hM a y).mpr ⟨aa, hFaa_y, ha_aa⟩
  exact ⟨v, hv_zz, (gemF_defOverlap hM v y).mpr ⟨a, hPav, hPay⟩⟩

/-- Lemma 5 (`\label{FUIx}`): every individual $x$ is a fusion of its plurality of components
$\mathsf{U} \mathsf{I} x$, i.e., $F_{\mathsf{U}\mathsf{I} x} x$. -/
theorem gemF_fusion_comp_sing (hM : M ⊨ gemFDefTheory) (x : M .ind) :
    relFusion M (funComp M (funSing M x)) x := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  have huniq : ∀ y : M .ind, relFusion M (funComp M (funSing M x)) y → x = y := by
    intro y hFUxy
    by_contra hne
    have hx_mem : relIsOneOf M x (funComp M (funSing M x)) :=
      (gemF_mem_comp_sing_iff hM x x).mpr (gemF_part_refl hM x)
    have hEq_add_x :
        PlurEq M (funComp M (funSing M x))
          (funUnion M (funSing M x) (funComp M (funSing M x))) :=
      IsPluralModel.plurEq_sing_union_of_mem hx_mem
    have hFUx_x_y :
        relFusion M (funUnion M (funSing M x) (funComp M (funSing M x))) y :=
      gemF_axCong hM _ _ y hFUxy hEq_add_x
    have hFxy_y : relFusion M (funUnion M (funSing M x) (funSing M y)) y :=
      gemF_axExt hM (funComp M (funSing M x)) (funSing M y) (funSing M x) y y
        hFUxy (gemF_fusion_sing hM y) hFUx_x_y
    obtain ⟨a, ha_Uy, hno_u⟩ := gemF_axWsp hM x y hFxy_y hne
    obtain ⟨w, hw_Iy, aa, hFaa_w, ha_aa⟩ := (gemF_defComp hM (funSing M y) a).mp ha_Uy
    have hwy : w = y := (IsPluralModel.mem_sing_iff w y).mp hw_Iy
    rw [hwy] at hFaa_w
    have hEq_aa_a : PlurEq M aa (funUnion M (funSing M a) aa) :=
      IsPluralModel.plurEq_sing_union_of_mem ha_aa
    have hFaa_a_y : relFusion M (funUnion M (funSing M a) aa) y :=
      gemF_axCong hM _ _ y hFaa_w hEq_aa_a
    have hFa_Ux_y :
        relFusion M (funUnion M (funSing M a) (funComp M (funSing M x))) y :=
      gemF_axExt hM aa (funComp M (funSing M x)) (funSing M a) y y
        hFaa_w hFUxy hFaa_a_y
    have hFUx_a_y :
        relFusion M (funUnion M (funComp M (funSing M x)) (funSing M a)) y :=
      gemF_axCong hM _ _ y hFa_Ux_y (IsPluralModel.plurEq_union_comm _ _)
    obtain ⟨bb, hbb_sub, hFbb_a, b, hb_bb⟩ :=
      gemF_axComp hM (funComp M (funSing M x)) a y hFUx_a_y hFUxy
    have hPba : relPart M b a := (gemF_defPart hM b a).mpr ⟨bb, hFbb_a, hb_bb⟩
    have hb_UUx : relIsOneOf M b (funComp M (funComp M (funSing M x))) := hbb_sub b hb_bb
    obtain ⟨c, hc_Ux, cc, hFcc_c, hb_cc⟩ :=
      (gemF_defComp hM (funComp M (funSing M x)) b).mp hb_UUx
    have hPbc : relPart M b c := (gemF_defPart hM b c).mpr ⟨cc, hFcc_c, hb_cc⟩
    have hPcx : relPart M c x := (gemF_mem_comp_sing_iff hM x c).mp hc_Ux
    have hPbx : relPart M b x := gemF_part_trans hM hPbc hPcx
    have hb_inter :
        relIsOneOf M b
          (funInter M (funComp M (funSing M x)) (funComp M (funSing M a))) := by
      rw [IsPluralModel.mem_inter_iff]
      exact ⟨(gemF_mem_comp_sing_iff hM x b).mpr hPbx,
        (gemF_mem_comp_sing_iff hM a b).mpr hPba⟩
    exact hno_u (gemF_axEx hM _ ⟨b, hb_inter⟩)
  have hx_mem : relIsOneOf M x (funComp M (funSing M x)) :=
    (gemF_mem_comp_sing_iff hM x x).mpr (gemF_part_refl hM x)
  obtain ⟨d, hd⟩ := gemF_axEx hM (funComp M (funSing M x)) ⟨x, hx_mem⟩
  exact (huniq d hd) ▸ hd

/-- Lemma 6 (`\label{sumtocl}`): converse implication of Leśniewski's fusion definition in
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$:
$(\forall_{y \prec zz} P y x) \land (\forall y, P y x \to \exists_{v \prec zz} O v y) \to
F_{zz} x$. -/
theorem gemF_lesniewski_imp_fusion (hM : M ⊨ gemFDefTheory) {zz : M .plur} {x : M .ind}
    (hub : ∀ y : M .ind, relIsOneOf M y zz → relPart M y x)
    (hcov : ∀ y : M .ind, relPart M y x → ∃ v : M .ind, relIsOneOf M v zz ∧ relOverlap M v y) :
    relFusion M zz x := by
  let _ := isPluralModel_of_models_gemFDefTheory hM
  have hzz_sub : Subplur M zz (funComp M (funSing M x)) :=
    fun y hy ↦ (gemF_mem_comp_sing_iff hM x y).mpr (hub y hy)
  have hEq_Ux :
      PlurEq M (funComp M (funSing M x))
        (funUnion M zz (funComp M (funSing M x))) :=
    IsPluralModel.plurEq_union_of_subplur hzz_sub
  have hFUx_x : relFusion M (funComp M (funSing M x)) x := gemF_fusion_comp_sing hM x
  have hFzzUx_x : relFusion M (funUnion M zz (funComp M (funSing M x))) x :=
    gemF_axCong hM _ _ x hFUx_x hEq_Ux
  have hzz_ne : ∃ v : M .ind, relIsOneOf M v zz := by
    obtain ⟨v, hv, _⟩ := hcov x (gemF_part_refl hM x)
    exact ⟨v, hv⟩
  obtain ⟨a, hFzz_a⟩ := gemF_axEx hM zz hzz_ne
  have hFUx_zz_x : relFusion M (funUnion M (funComp M (funSing M x)) zz) x :=
    gemF_axCong hM _ _ x hFzzUx_x (IsPluralModel.plurEq_union_comm _ _)
  have hFUx_Ia_x : relFusion M (funUnion M (funComp M (funSing M x)) (funSing M a)) x :=
    gemF_axExt hM zz (funSing M a) (funComp M (funSing M x)) a x
      hFzz_a (gemF_fusion_sing hM a) hFUx_zz_x
  have hFIa_Ux_x : relFusion M (funUnion M (funSing M a) (funComp M (funSing M x))) x :=
    gemF_axCong hM _ _ x hFUx_Ia_x (IsPluralModel.plurEq_union_comm _ _)
  have hFIa_Ix_x : relFusion M (funUnion M (funSing M a) (funSing M x)) x :=
    gemF_axExt hM (funComp M (funSing M x)) (funSing M x) (funSing M a) x x
      hFUx_x (gemF_fusion_sing hM x) hFIa_Ux_x
  have hax : a = x := by
    by_contra hne
    obtain ⟨b, hb_Ux, hno_u⟩ := gemF_axWsp hM a x hFIa_Ix_x hne
    have hPbx : relPart M b x := (gemF_mem_comp_sing_iff hM x b).mp hb_Ux
    obtain ⟨c, hc_zz, hOcb⟩ := hcov b hPbx
    obtain ⟨d, hPdc, hPdb⟩ := (gemF_defOverlap hM c b).mp hOcb
    have hPca : relPart M c a := (gemF_defPart hM c a).mpr ⟨zz, hFzz_a, hc_zz⟩
    have hPda : relPart M d a := gemF_part_trans hM hPdc hPca
    have hd_inter :
        relIsOneOf M d
          (funInter M (funComp M (funSing M a)) (funComp M (funSing M b))) := by
      rw [IsPluralModel.mem_inter_iff]
      exact ⟨(gemF_mem_comp_sing_iff hM a d).mpr hPda,
        (gemF_mem_comp_sing_iff hM b d).mpr hPdb⟩
    exact hno_u (gemF_axEx hM _ ⟨d, hd_inter⟩)
  exact hax ▸ hFzz_a

/-- Theorem 1 (`\label{PsubF}`), model-theoretic form: every model of
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ models $\mathsf{GEM}^{\mathsf{pl}}_P$. -/
theorem models_gemPTheory_of_models_gemFDefTheory (hM : M ⊨ gemFDefTheory) :
    M ⊨ gemPTheory := by
  intro φ hφ
  rcases hφ with hpl | hrest
  · exact hM φ (Or.inl (Or.inl hpl))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrest
    rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realize_axReflPart_iff.mpr (gemF_part_refl hM)
    · exact realize_axAntisymPart_iff.mpr fun _ _ h₁ h₂ ↦ gemF_part_antisymm hM h₁ h₂
    · exact realize_axTransPart_iff.mpr fun _ _ _ h₁ h₂ ↦ gemF_part_trans hM h₁ h₂
    · exact realize_axExFusion_iff.mpr (gemF_axEx hM)
    · exact realize_axFunFusion_iff.mpr fun _ _ _ h₁ h₂ ↦ gemF_fusion_unique hM h₁ h₂
    · exact realize_defFusionFromPart_iff.mpr fun _ _ ↦
        ⟨gemF_fusion_imp_lesniewski hM, fun ⟨h₁, h₂⟩ ↦ gemF_lesniewski_imp_fusion hM h₁ h₂⟩
    · exact hM defOverlap (by simp)
    · exact hM defPPFromPart (by simp)
    · exact hM defMub (by simp)

/-- Theorem 1 (`\label{PsubF}`) plus derivation of `\label{UP}`: every model of
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ models
$\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$. -/
theorem models_gemPDefTheory_of_models_gemFDefTheory (hM : M ⊨ gemFDefTheory) :
    M ⊨ gemPDefTheory := by
  intro φ hφ
  rcases hφ with hP | hUP
  · exact models_gemPTheory_of_models_gemFDefTheory hM φ hP
  · rw [Set.mem_singleton_iff] at hUP
    rw [hUP]
    exact realize_defCompPart_iff.mpr (gemF_mem_comp_iff hM)

end FusionToPartProofs

/-! ### 4. Semantic Consequence Theorems in `FirstOrder.MSLanguage` -/

private lemma emptyVal_eq {M : MereologySort → Type*} (v : ∀ s, Empty → M s) :
    v = fun _ ↦ Empty.elim :=
  funext fun _ ↦ funext fun e ↦ e.elim

/-- Syntactic/semantic entailment for Lemma 1 (`\label{FIx}`):
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing} \models F_{\mathsf{I} x} x$. -/
theorem gemFDefTheory_entails_fusionSing :
    gemFDefTheory ⊨ᵇ sentFusionSing := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentFusionSing
  simp only [sentFusionSing, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    realize_fusionFormula, realize_singTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero]
  exact gemF_fusion_sing hM

/-- Syntactic/semantic entailment for Lemma 1 (`\label{PP}`):
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing} \models
P x y \leftrightarrow F_{\mathsf{I} x \cup \mathsf{I} y} y$. -/
theorem gemFDefTheory_entails_partIffFusionPair :
    gemFDefTheory ⊨ᵇ sentPartIffFusionPair := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentPartIffFusionPair
  simp only [sentPartIffFusionPair, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_iff, realize_partFormula, realize_fusionFormula, realize_unionTerm,
    realize_singTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact gemF_part_iff_fusion_pair hM

/-- Syntactic/semantic entailment for Lemma 4 (`\label{cltosum}`). -/
theorem gemFDefTheory_entails_fusionImpLesniewski :
    gemFDefTheory ⊨ᵇ sentFusionImpLesniewski := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentFusionImpLesniewski
  simp only [sentFusionImpLesniewski, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf, MSBoundedFormula.realize_ex,
    realize_fusionFormula, realize_isOneOfFormula, realize_partFormula, realize_overlapFormula,
    MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact fun _ _ hF ↦ gemF_fusion_imp_lesniewski hM hF

/-- Syntactic/semantic entailment for Lemma 5 (`\label{FUIx}`). -/
theorem gemFDefTheory_entails_fusionCompSing :
    gemFDefTheory ⊨ᵇ sentFusionCompSing := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentFusionCompSing
  simp only [sentFusionCompSing, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    realize_fusionFormula, realize_compTerm, realize_singTerm, MSTerm.realize_var, Sum.elim_inr,
    BVar.cons_zero]
  exact gemF_fusion_comp_sing hM

/-- Syntactic/semantic entailment for Lemma 6 (`\label{sumtocl}`). -/
theorem gemFDefTheory_entails_lesniewskiImpFusion :
    gemFDefTheory ⊨ᵇ sentLesniewskiImpFusion := by
  intro M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  change M ⊨ sentLesniewskiImpFusion
  simp only [sentLesniewskiImpFusion, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf, MSBoundedFormula.realize_ex,
    realize_fusionFormula, realize_isOneOfFormula, realize_partFormula, realize_overlapFormula,
    MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact fun _ _ ⟨h₁, h₂⟩ ↦ gemF_lesniewski_imp_fusion hM h₁ h₂

/-- Theorem 1 (`\label{PsubF}`), entailment form: every sentence of
$\mathsf{GEM}^{\mathsf{pl}}_P$ is a logical consequence of
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$. -/
theorem gemFDefTheory_entails_gemPTheory :
    ∀ φ ∈ gemPTheory, gemFDefTheory ⊨ᵇ φ := by
  intro φ hφ M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  exact models_gemPTheory_of_models_gemFDefTheory hM φ hφ

/-- Every sentence of $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$ is a logical consequence of
$\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$. -/
theorem gemFDefTheory_entails_gemPDefTheory :
    ∀ φ ∈ gemPDefTheory, gemFDefTheory ⊨ᵇ φ := by
  intro φ hφ M _ hM v xs
  rw [emptyVal_eq v, BVar.eq_elimNil xs]
  exact models_gemPDefTheory_of_models_gemFDefTheory hM φ hφ

end Papers.arxiv_2312_15381
