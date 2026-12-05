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

public import Papers.arxiv_2312_15381.TwoSortedLogic

/-!
# Axiomatizations of Classical Mereology with Primitive Fusion and Primitive Part

This module formalizes Sections 2 and 3 of Marcin Łyczak, *Classical Mereology is Axiomatizable
Using Primitive Fusion in Two-Sorted Logic* (`arXiv:2312.15381`), encoding every axiom and
definition of $\mathsf{GEM}^{\mathsf{pl}}_F$, $\mathsf{GEM}^{\mathsf{pl}}_P$, and the
proper-part formulation as exact multi-sorted first-order sentences in `mereologyLang`
(`FirstOrder.MSLanguage`), together with their semantic satisfaction characterizations.

## Main declarations

- Section 2 ($\mathsf{GEM}^{\mathsf{pl}}_F$):
  - `Papers.arxiv_2312_15381.axExFusion` ($\exists_F$, `\label{esum}`),
    `Papers.arxiv_2312_15381.axCongFusion` ($\approx_F$, `\label{F=}`),
    `Papers.arxiv_2312_15381.axExtFusion` ($\mathsf{ext}_F$, `\label{ext}`),
    `Papers.arxiv_2312_15381.axIdFusion` ($\mathtt{id}_F$, `\label{fs}`),
    `Papers.arxiv_2312_15381.axCompFusion` ($\mathtt{comp}_F$, `\label{comp}`),
    `Papers.arxiv_2312_15381.axWspFusion` ($\mathtt{wsp}_F$, `\label{WSP}`),
    `Papers.arxiv_2312_15381.defCompFusion` ($\mathtt{df}\mathsf{U}_F$, `\label{defUcpn}`),
    `Papers.arxiv_2312_15381.defPartFromFusion` ($\mathtt{df}P_F$, `\label{dfing}`).
  - `Papers.arxiv_2312_15381.gemFTheory` ($\mathsf{GEM}^{\mathsf{pl}}_F$) and
    `Papers.arxiv_2312_15381.gemFDefTheory` ($\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$).
- Section 3 ($\mathsf{GEM}^{\mathsf{pl}}_P$ and proper-part variant):
  - `Papers.arxiv_2312_15381.axAsymPP` ($\mathtt{as}_{PP}$, `\label{aspr}`),
    `Papers.arxiv_2312_15381.axTransPP` ($\mathtt{trans}_{PP}$, `\label{transpr}`),
    `Papers.arxiv_2312_15381.axFunFusion` ($\mathtt{fun}_F$, `\label{fsum}`),
    `Papers.arxiv_2312_15381.defFusionFromPart` ($\mathtt{df}F_P$, `\label{defsum}`),
    `Papers.arxiv_2312_15381.defPartFromPP` ($\mathtt{df}P_{PP}$, `\label{ing/pr}`),
    `Papers.arxiv_2312_15381.defOverlap` ($\mathtt{df}O$, `\label{O}`),
    `Papers.arxiv_2312_15381.axReflPart` ($\mathtt{ref}_P$, `\label{ring}`),
    `Papers.arxiv_2312_15381.axAntisymPart` ($\mathtt{antis}_P$, `\label{antising}`),
    `Papers.arxiv_2312_15381.axTransPart` ($\mathtt{trans}_P$, `\label{transing}`),
    `Papers.arxiv_2312_15381.defPPFromPart` ($\mathtt{df}PP_P$, `\label{defpring}`),
    `Papers.arxiv_2312_15381.defCompPart` ($\mathtt{df}\mathsf{U}_P$, `\label{UP}`),
    `Papers.arxiv_2312_15381.defMub` ($\mathtt{df\,Mub}$, `\label{defsup}`).
  - `Papers.arxiv_2312_15381.gemPTheory` ($\mathsf{GEM}^{\mathsf{pl}}_P$),
    `Papers.arxiv_2312_15381.gemPDefTheory` ($\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$),
    and the equivalence of the $P$- and $PP$-order axioms
    (`Papers.arxiv_2312_15381.models_partOrderTheory_iff_ppOrderTheory`).

## Source correspondence

Corresponds to `main.tex`, Sections 2 and 3 (plus $(\mathtt{df}\mathsf{U}_P)$ and
$(\mathtt{df\,Mub})$ from Section 4):
- `\label{esum}`, `\label{F=}`, `\label{ext}`, `\label{fs}`, `\label{comp}`, `\label{WSP}`,
  `\label{defUcpn}`, `\label{dfing}`, `\label{aspr}`, `\label{transpr}`, `\label{eFP}`,
  `\label{fsum}`, `\label{defsum}`, `\label{ing/pr}`, `\label{O}`, `\label{ring}`,
  `\label{antising}`, `\label{transing}`, `\label{defpring}`, `\label{UP}`, `\label{defsup}`.
- Section 3 well-known equivalence
  $\eqref{ring}+\eqref{antising}+\eqref{transing}+\eqref{defpring} =
   \eqref{aspr}+\eqref{transpr}+\eqref{ing/pr}$:
  `Papers.arxiv_2312_15381.partOrderTheory_semanticallyEquivalent_ppOrderTheory`.
- Note on $(\mathtt{df}F_P)$: `Papers.arxiv_2312_15381.defFusionFromPart` uses the intended bound
  variable $\forall_{y \prec zz}(P y x)$ rather than the printed free-variable slip
  $\forall_{y \prec zz}(P z x)$; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_15381

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. Section 2: Axioms and Definitions of $\mathsf{GEM}^{\mathsf{pl}}_F$ -/

/-- Axiom `(\exists_F)` (`\label{esum}` / `\label{eFP}`):
$\forall zz, (\exists x, x \prec zz) \to \exists y, F_{zz} y$. -/
def axExFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur
    (MSBoundedFormula.ex .ind (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ .zero))) ⟹
      MSBoundedFormula.ex .ind (fusionFormula (bvarTerm (.succ .zero)) (bvarTerm .zero)))

/-- Axiom `(\approx_F)` (`\label{F=}`):
$\forall xx, \forall yy, \forall z, (F_{xx} z \land xx \approx yy) \to F_{yy} z$. -/
def axCongFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    ((fusionFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero) ⊓
      plurEqFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ .zero))) ⟹
      fusionFormula (bvarTerm (.succ .zero)) (bvarTerm .zero))))

/-- Axiom `(\mathsf{ext}_F)` (`\label{ext}`):
$\forall zz, \forall yy, \forall uu, \forall x, \forall v,
(F_{zz} x \land F_{yy} x \land F_{uu \cup zz} v) \to F_{uu \cup yy} v$. -/
def axExtFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .plur (MSBoundedFormula.all .plur
    (MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
      (((fusionFormula (bvarTerm (.succ (.succ (.succ (.succ .zero))))) (bvarTerm (.succ .zero)) ⊓
        fusionFormula (bvarTerm (.succ (.succ (.succ .zero)))) (bvarTerm (.succ .zero))) ⊓
        fusionFormula
          (unionTerm (bvarTerm (.succ (.succ .zero)))
            (bvarTerm (.succ (.succ (.succ (.succ .zero))))))
          (bvarTerm .zero)) ⟹
        fusionFormula
          (unionTerm (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ (.succ (.succ .zero)))))
          (bvarTerm .zero))))))

/-- Axiom `(\mathtt{id}_F)` (`\label{fs}`):
$\forall y, \forall x, F_{\mathsf{I} y} x \to x = y$. -/
def axIdFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (fusionFormula (singTerm (bvarTerm (.succ .zero))) (bvarTerm .zero) ⟹
      MSBoundedFormula.equal (bvarTerm .zero) (bvarTerm (.succ .zero))))

/-- Axiom `(\mathtt{comp}_F)` (`\label{comp}`):
$\forall zz, \forall x, \forall y,
(F_{zz \cup \mathsf{I} x} y \land F_{zz} y) \to
\exists vv, (vv \preccurlyeq \mathsf{U} zz \land F_{vv} x \land \exists z, z \prec vv)$. -/
def axCompFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    ((fusionFormula
        (unionTerm (bvarTerm (.succ (.succ .zero))) (singTerm (bvarTerm (.succ .zero))))
        (bvarTerm .zero) ⊓
      fusionFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero)) ⟹
      MSBoundedFormula.ex .plur
        ((subplurFormula (bvarTerm .zero) (compTerm (bvarTerm (.succ (.succ (.succ .zero))))) ⊓
          fusionFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero)))) ⊓
          MSBoundedFormula.ex .ind
            (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ .zero)))))))

/-- Axiom `(\mathtt{wsp}_F)` (`\label{WSP}`):
$\forall x, \forall y, (F_{\mathsf{I} x \cup \mathsf{I} y} y \land x \ne y) \to
\exists z, (z \prec \mathsf{U} \mathsf{I} y \land \neg \exists u,
F_{\mathsf{U} \mathsf{I} x \cap \mathsf{U} \mathsf{I} z} u)$. -/
def axWspFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    ((fusionFormula
        (unionTerm (singTerm (bvarTerm (.succ .zero))) (singTerm (bvarTerm .zero)))
        (bvarTerm .zero) ⊓
      ∼(MSBoundedFormula.equal (bvarTerm (.succ .zero)) (bvarTerm .zero))) ⟹
      MSBoundedFormula.ex .ind
        (isOneOfFormula (bvarTerm .zero) (compTerm (singTerm (bvarTerm (.succ .zero)))) ⊓
          ∼(MSBoundedFormula.ex .ind
            (fusionFormula
              (interTerm
                (compTerm (singTerm (bvarTerm (.succ (.succ (.succ .zero))))))
                (compTerm (singTerm (bvarTerm (.succ .zero)))))
              (bvarTerm .zero))))))

/-- Definition `(\mathtt{df}\mathsf{U}_F)` (`\label{defUcpn}`):
$\forall zz, \forall x,
(x \prec \mathsf{U} zz \leftrightarrow \exists z, (z \prec zz \land \exists yy,
(F_{yy} z \land x \prec yy)))$. -/
def defCompFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (isOneOfFormula (bvarTerm .zero) (compTerm (bvarTerm (.succ .zero))) ⇔
      MSBoundedFormula.ex .ind
        (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⊓
          MSBoundedFormula.ex .plur
            (fusionFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⊓
              isOneOfFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero)))))

/-- Definition `(\mathtt{df}P_F)` (`\label{dfing}`):
$\forall x, \forall y, (P x y \leftrightarrow \exists zz, (F_{zz} y \land x \prec zz))$. -/
def defPartFromFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      MSBoundedFormula.ex .plur
        (fusionFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⊓
          isOneOfFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero))))

/-! ### 2. Section 3: Axioms and Definitions of $\mathsf{GEM}^{\mathsf{pl}}_P$ and $PP$ -/

/-- Axiom `(\mathtt{as}_{PP})` (`\label{aspr}`):
$\forall x, \forall y, PP x y \to \neg PP y x$. -/
def axAsymPP : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (properPartFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⟹
      ∼(properPartFormula (bvarTerm .zero) (bvarTerm (.succ .zero)))))

/-- Axiom `(\mathtt{trans}_{PP})` (`\label{transpr}`):
$\forall x, \forall y, \forall z, (PP x y \land PP y z) \to PP x z$. -/
def axTransPP : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    ((properPartFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ .zero)) ⊓
      properPartFormula (bvarTerm (.succ .zero)) (bvarTerm .zero)) ⟹
      properPartFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero))))

/-- Axiom `(\mathtt{fun}_F)` (`\label{fsum}`):
$\forall zz, \forall x, \forall y, (F_{zz} x \land F_{zz} y) \to x = y$. -/
def axFunFusion : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    ((fusionFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ .zero)) ⊓
      fusionFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero)) ⟹
      MSBoundedFormula.equal (bvarTerm (.succ .zero)) (bvarTerm .zero))))

/-- Definition `(\mathtt{df}F_P)` (`\label{defsum}`):
$\forall zz, \forall x,
(F_{zz} x \leftrightarrow (\forall y, y \prec zz \to P y x) \land
(\forall y, P y x \to \exists v, (v \prec zz \land O v y)))$. -/
def defFusionFromPart : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (fusionFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      (MSBoundedFormula.all .ind
          (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⟹
            partFormula (bvarTerm .zero) (bvarTerm (.succ .zero))) ⊓
        MSBoundedFormula.all .ind
          (partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⟹
            MSBoundedFormula.ex .ind
              (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ (.succ .zero)))) ⊓
                overlapFormula (bvarTerm .zero) (bvarTerm (.succ .zero)))))))

/-- Definition `(\mathtt{df}P_{PP})` (`\label{ing/pr}`):
$\forall x, \forall y, (P x y \leftrightarrow PP x y \lor x = y)$. -/
def defPartFromPP : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      (properPartFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⊔
        MSBoundedFormula.equal (bvarTerm (.succ .zero)) (bvarTerm .zero))))

/-- Definition `(\mathtt{df}O)` (`\label{O}`):
$\forall x, \forall y, (O x y \leftrightarrow \exists z, (P z x \land P z y))$. -/
def defOverlap : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (overlapFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      MSBoundedFormula.ex .ind
        (partFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⊓
          partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)))))

/-- Axiom `(\mathtt{ref}_P)` (`\label{ring}`):
$\forall x, P x x$. -/
def axReflPart : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (partFormula (bvarTerm .zero) (bvarTerm .zero))

/-- Axiom `(\mathtt{antis}_P)` (`\label{antising}`):
$\forall x, \forall y, (P x y \land P y x) \to x = y$. -/
def axAntisymPart : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    ((partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⊓
      partFormula (bvarTerm .zero) (bvarTerm (.succ .zero))) ⟹
      MSBoundedFormula.equal (bvarTerm (.succ .zero)) (bvarTerm .zero)))

/-- Axiom `(\mathtt{trans}_P)` (`\label{transing}`):
$\forall x, \forall y, \forall z, (P x y \land P y z) \to P x z$. -/
def axTransPart : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    ((partFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ .zero)) ⊓
      partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero)) ⟹
      partFormula (bvarTerm (.succ (.succ .zero))) (bvarTerm .zero))))

/-- Definition `(\mathtt{df}PP_P)` (`\label{defpring}`):
$\forall x, \forall y, (PP x y \leftrightarrow P x y \land x \ne y)$. -/
def defPPFromPart : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (properPartFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      (partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⊓
        ∼(MSBoundedFormula.equal (bvarTerm (.succ .zero)) (bvarTerm .zero)))))

/-- Definition `(\mathtt{df}\mathsf{U}_P)` (`\label{UP}`):
$\forall zz, \forall x,
(x \prec \mathsf{U} zz \leftrightarrow \exists y, (y \prec zz \land P x y))$. -/
def defCompPart : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (isOneOfFormula (bvarTerm .zero) (compTerm (bvarTerm (.succ .zero))) ⇔
      MSBoundedFormula.ex .ind
        (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⊓
          partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero))))

/-- Definition `(\mathtt{df\,Mub})` (`\label{defsup}`):
$\forall zz, \forall x, (\mathrm{Mub}_{zz} x \leftrightarrow
(\exists y, y \prec zz) \land (\forall y, y \prec zz \to P y x) \land
(\forall y, (\forall v, v \prec zz \to P v y) \to P x y))$. -/
def defMub : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (mubFormula (bvarTerm (.succ .zero)) (bvarTerm .zero) ⇔
      ((MSBoundedFormula.ex .ind
            (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero)))) ⊓
          MSBoundedFormula.all .ind
            (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⟹
              partFormula (bvarTerm .zero) (bvarTerm (.succ .zero)))) ⊓
        MSBoundedFormula.all .ind
          (MSBoundedFormula.all .ind
              (isOneOfFormula (bvarTerm .zero)
                (bvarTerm (.succ (.succ (.succ .zero)))) ⟹
                partFormula (bvarTerm .zero) (bvarTerm (.succ .zero))) ⟹
            partFormula (bvarTerm (.succ .zero)) (bvarTerm .zero)))))

/-! ### 3. The Two-Sorted Theories -/

/-- The order-axioms theory with primitive inclusive parthood $P$ and defined proper parthood
$PP$: $\eqref{ring} + \eqref{antising} + \eqref{transing} + \eqref{defpring}$. -/
def partOrderTheory : mereologyLang.MSTheory :=
  {axReflPart, axAntisymPart, axTransPart, defPPFromPart}

/-- The order-axioms theory with primitive proper parthood $PP$ and defined inclusive parthood
$P$: $\eqref{aspr} + \eqref{transpr} + \eqref{ing/pr}$. -/
def ppOrderTheory : mereologyLang.MSTheory :=
  {axAsymPP, axTransPP, defPartFromPP}

/-- The fusion-primitive theory $\mathsf{GEM}^{\mathsf{pl}}_F$ (over the two-sorted plural
background logic `pluralLogicTheory` plus `\label{defUcpn}`):
$\eqref{esum} + \eqref{F=} + \eqref{fs} + \eqref{ext} + \eqref{comp} + \eqref{WSP}$. -/
def gemFTheory : mereologyLang.MSTheory :=
  pluralLogicTheory ∪
    {axExFusion, axCongFusion, axExtFusion, axIdFusion, axCompFusion, axWspFusion, defCompFusion}

/-- Definitional unfolding of `gemFTheory`. -/
lemma gemFTheory_def :
    gemFTheory =
      pluralLogicTheory ∪
        {axExFusion, axCongFusion, axExtFusion, axIdFusion, axCompFusion,
          axWspFusion, defCompFusion} := rfl

/-- Membership characterization of `gemFTheory`. -/
@[simp, grind =] lemma mem_gemFTheory_iff {φ : mereologyLang.MSSentence} :
    φ ∈ gemFTheory ↔
      φ ∈ pluralLogicTheory ∨
      φ = axExFusion ∨ φ = axCongFusion ∨ φ = axExtFusion ∨ φ = axIdFusion ∨
      φ = axCompFusion ∨ φ = axWspFusion ∨ φ = defCompFusion := by
  simp only [gemFTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The definitional extension $\mathsf{GEM}^{\mathsf{pl}}_F + \eqref{dfing}$ (augmented with
the standard definitions `\label{O}`, `\label{defpring}`, and `\label{defsup}` of the auxiliary
predicates $O$, $PP$, and $\mathrm{Mub}$ in the shared signature `mereologyLang`). -/
def gemFDefTheory : mereologyLang.MSTheory :=
  gemFTheory ∪ {defPartFromFusion, defOverlap, defPPFromPart, defMub}

/-- Definitional unfolding of `gemFDefTheory`. -/
lemma gemFDefTheory_def :
    gemFDefTheory = gemFTheory ∪ {defPartFromFusion, defOverlap, defPPFromPart, defMub} := rfl

/-- Membership characterization of `gemFDefTheory`. -/
@[simp, grind =] lemma mem_gemFDefTheory_iff {φ : mereologyLang.MSSentence} :
    φ ∈ gemFDefTheory ↔
      φ ∈ gemFTheory ∨
      φ = defPartFromFusion ∨ φ = defOverlap ∨ φ = defPPFromPart ∨ φ = defMub := by
  simp only [gemFDefTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The inclusive-part-primitive theory $\mathsf{GEM}^{\mathsf{pl}}_P$ (over `pluralLogicTheory`
plus `\label{defsum}`, `\label{O}`, `\label{defpring}`, and `\label{defsup}`):
$\eqref{ring} + \eqref{antising} + \eqref{transing} + \eqref{esum} + \eqref{fsum}$. -/
def gemPTheory : mereologyLang.MSTheory :=
  pluralLogicTheory ∪
    {axReflPart, axAntisymPart, axTransPart, axExFusion, axFunFusion,
      defFusionFromPart, defOverlap, defPPFromPart, defMub}

/-- Definitional unfolding of `gemPTheory`. -/
lemma gemPTheory_def :
    gemPTheory =
      pluralLogicTheory ∪
        {axReflPart, axAntisymPart, axTransPart, axExFusion, axFunFusion,
          defFusionFromPart, defOverlap, defPPFromPart, defMub} := rfl

/-- Membership characterization of `gemPTheory`. -/
@[simp, grind =] lemma mem_gemPTheory_iff {φ : mereologyLang.MSSentence} :
    φ ∈ gemPTheory ↔
      φ ∈ pluralLogicTheory ∨
      φ = axReflPart ∨ φ = axAntisymPart ∨ φ = axTransPart ∨ φ = axExFusion ∨
      φ = axFunFusion ∨ φ = defFusionFromPart ∨ φ = defOverlap ∨
      φ = defPPFromPart ∨ φ = defMub := by
  simp only [gemPTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The definitional extension $\mathsf{GEM}^{\mathsf{pl}}_P + \eqref{UP}$ in the shared
signature `mereologyLang`. -/
def gemPDefTheory : mereologyLang.MSTheory :=
  gemPTheory ∪ {defCompPart}

/-- Definitional unfolding of `gemPDefTheory`. -/
lemma gemPDefTheory_def : gemPDefTheory = gemPTheory ∪ {defCompPart} := rfl

/-- Membership characterization of `gemPDefTheory`. -/
@[simp, grind =] lemma mem_gemPDefTheory_iff {φ : mereologyLang.MSSentence} :
    φ ∈ gemPDefTheory ↔ φ ∈ gemPTheory ∨ φ = defCompPart := by
  simp only [gemPDefTheory, Set.mem_union, Set.mem_singleton_iff]

/-! ### 4. Semantic Satisfaction Characterizations of Every Axiom and Definition -/

section RealizeAxioms

variable {M : MereologySort → Type*} [mereologyLang.MSStructure M]

/-- Semantic characterization of `axExFusion` (`\label{esum}` / `\label{eFP}`). -/
@[grind =] lemma realize_axExFusion_iff :
    M ⊨ axExFusion ↔
      ∀ zz : M .plur, (∃ x : M .ind, relIsOneOf M x zz) → ∃ y : M .ind, relFusion M zz y := by
  simp [axExFusion, MSSentence.realize_iff]

/-- Semantic characterization of `axCongFusion` (`\label{F=}`). -/
@[grind =] lemma realize_axCongFusion_iff :
    M ⊨ axCongFusion ↔
      ∀ xx yy : M .plur, ∀ z : M .ind,
        relFusion M xx z → PlurEq M xx yy → relFusion M yy z := by
  simp only [axCongFusion, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf, realize_fusionFormula,
    realize_plurEqFormula, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  refine forall_congr' fun xx ↦ forall_congr' fun yy ↦ forall_congr' fun z ↦ ?_
  rw [and_imp, plurEq_iff_subplur]

/-- Semantic characterization of `axExtFusion` (`\label{ext}`). -/
@[grind =] lemma realize_axExtFusion_iff :
    M ⊨ axExtFusion ↔
      ∀ zz yy uu : M .plur, ∀ x v : M .ind,
        relFusion M zz x → relFusion M yy x → relFusion M (funUnion M uu zz) v →
          relFusion M (funUnion M uu yy) v := by
  simp [axExtFusion, MSSentence.realize_iff, and_imp]

/-- Semantic characterization of `axIdFusion` (`\label{fs}`). -/
@[grind =] lemma realize_axIdFusion_iff :
    M ⊨ axIdFusion ↔ ∀ y x : M .ind, relFusion M (funSing M y) x → x = y := by
  simp [axIdFusion, MSSentence.realize_iff]

/-- Semantic characterization of `axCompFusion` (`\label{comp}`). -/
@[grind =] lemma realize_axCompFusion_iff :
    M ⊨ axCompFusion ↔
      ∀ zz : M .plur, ∀ x y : M .ind,
        relFusion M (funUnion M zz (funSing M x)) y → relFusion M zz y →
          ∃ vv : M .plur,
            Subplur M vv (funComp M zz) ∧
            relFusion M vv x ∧
            ∃ z : M .ind, relIsOneOf M z vv := by
  simp only [axCompFusion, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf, MSBoundedFormula.realize_ex,
    realize_fusionFormula, realize_subplurFormula, realize_isOneOfFormula, realize_unionTerm,
    realize_singTerm, realize_compTerm, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
    BVar.cons_succ, and_imp, and_assoc]
  refine forall_congr' fun zz ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  refine imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun vv ↦ ?_))
  rw [subplur_iff]

/-- Semantic characterization of `axWspFusion` (`\label{WSP}`). -/
@[grind =] lemma realize_axWspFusion_iff :
    M ⊨ axWspFusion ↔
      ∀ x y : M .ind,
        relFusion M (funUnion M (funSing M x) (funSing M y)) y → x ≠ y →
          ∃ z : M .ind,
            relIsOneOf M z (funComp M (funSing M y)) ∧
            ¬ ∃ u : M .ind,
              relFusion M (funInter M (funComp M (funSing M x)) (funComp M (funSing M z))) u := by
  simp [axWspFusion, MSSentence.realize_iff, and_imp]

/-- Semantic characterization of `defCompFusion` (`\label{defUcpn}`). -/
@[grind =] lemma realize_defCompFusion_iff :
    M ⊨ defCompFusion ↔
      ∀ zz : M .plur, ∀ x : M .ind,
        relIsOneOf M x (funComp M zz) ↔
          ∃ z : M .ind, relIsOneOf M z zz ∧
            ∃ yy : M .plur, relFusion M yy z ∧ relIsOneOf M x yy := by
  simp [defCompFusion, MSSentence.realize_iff]

/-- Semantic characterization of `defPartFromFusion` (`\label{dfing}`). -/
@[grind =] lemma realize_defPartFromFusion_iff :
    M ⊨ defPartFromFusion ↔
      ∀ x y : M .ind, relPart M x y ↔ ∃ zz : M .plur, relFusion M zz y ∧ relIsOneOf M x zz := by
  simp [defPartFromFusion, MSSentence.realize_iff]

/-- Semantic characterization of `axAsymPP` (`\label{aspr}`). -/
@[grind =] lemma realize_axAsymPP_iff :
    M ⊨ axAsymPP ↔ ∀ x y : M .ind, relProperPart M x y → ¬ relProperPart M y x := by
  simp [axAsymPP, MSSentence.realize_iff]

/-- Semantic characterization of `axTransPP` (`\label{transpr}`). -/
@[grind =] lemma realize_axTransPP_iff :
    M ⊨ axTransPP ↔
      ∀ x y z : M .ind, relProperPart M x y → relProperPart M y z → relProperPart M x z := by
  simp [axTransPP, MSSentence.realize_iff, and_imp]

/-- Semantic characterization of `axFunFusion` (`\label{fsum}`). -/
@[grind =] lemma realize_axFunFusion_iff :
    M ⊨ axFunFusion ↔
      ∀ zz : M .plur, ∀ x y : M .ind, relFusion M zz x → relFusion M zz y → x = y := by
  simp [axFunFusion, MSSentence.realize_iff, and_imp]

/-- Semantic characterization of `defFusionFromPart` (`\label{defsum}`). -/
@[grind =] lemma realize_defFusionFromPart_iff :
    M ⊨ defFusionFromPart ↔
      ∀ zz : M .plur, ∀ x : M .ind,
        relFusion M zz x ↔
          (∀ y : M .ind, relIsOneOf M y zz → relPart M y x) ∧
          (∀ y : M .ind, relPart M y x → ∃ v : M .ind, relIsOneOf M v zz ∧ relOverlap M v y) := by
  simp [defFusionFromPart, MSSentence.realize_iff]

/-- Semantic characterization of `defPartFromPP` (`\label{ing/pr}`). -/
@[grind =] lemma realize_defPartFromPP_iff :
    M ⊨ defPartFromPP ↔ ∀ x y : M .ind, relPart M x y ↔ relProperPart M x y ∨ x = y := by
  simp [defPartFromPP, MSSentence.realize_iff]

/-- Semantic characterization of `defOverlap` (`\label{O}`). -/
@[grind =] lemma realize_defOverlap_iff :
    M ⊨ defOverlap ↔
      ∀ x y : M .ind, relOverlap M x y ↔ ∃ z : M .ind, relPart M z x ∧ relPart M z y := by
  simp [defOverlap, MSSentence.realize_iff]

/-- Semantic characterization of `axReflPart` (`\label{ring}`). -/
@[grind =] lemma realize_axReflPart_iff :
    M ⊨ axReflPart ↔ ∀ x : M .ind, relPart M x x := by
  simp [axReflPart, MSSentence.realize_iff]

/-- Semantic characterization of `axAntisymPart` (`\label{antising}`). -/
@[grind =] lemma realize_axAntisymPart_iff :
    M ⊨ axAntisymPart ↔ ∀ x y : M .ind, relPart M x y → relPart M y x → x = y := by
  simp [axAntisymPart, MSSentence.realize_iff, and_imp]

/-- Semantic characterization of `axTransPart` (`\label{transing}`). -/
@[grind =] lemma realize_axTransPart_iff :
    M ⊨ axTransPart ↔
      ∀ x y z : M .ind, relPart M x y → relPart M y z → relPart M x z := by
  simp [axTransPart, MSSentence.realize_iff, and_imp]

/-- Definition `defPPFromPart` semantic characterization (`\label{defpring}`). -/
@[grind =] lemma realize_defPPFromPart_iff :
    M ⊨ defPPFromPart ↔ ∀ x y : M .ind, relProperPart M x y ↔ relPart M x y ∧ x ≠ y := by
  simp [defPPFromPart, MSSentence.realize_iff]

/-- Semantic characterization of `defCompPart` (`\label{UP}`). -/
@[grind =] lemma realize_defCompPart_iff :
    M ⊨ defCompPart ↔
      ∀ zz : M .plur, ∀ x : M .ind,
        relIsOneOf M x (funComp M zz) ↔ ∃ y : M .ind, relIsOneOf M y zz ∧ relPart M x y := by
  simp [defCompPart, MSSentence.realize_iff]

/-- Semantic characterization of `defMub` (`\label{defsup}`). -/
@[grind =] lemma realize_defMub_iff :
    M ⊨ defMub ↔
      ∀ zz : M .plur, ∀ x : M .ind,
        relMub M zz x ↔
          (∃ y : M .ind, relIsOneOf M y zz) ∧
          (∀ y : M .ind, relIsOneOf M y zz → relPart M y x) ∧
          (∀ y : M .ind, (∀ v : M .ind, relIsOneOf M v zz → relPart M v y) → relPart M x y) := by
  simp [defMub, MSSentence.realize_iff, and_assoc]

/-! ### 5. Section 3 Equivalence of Inclusive-Part and Proper-Part Order Axioms -/

/-- Section 3 well-known equivalence in every `mereologyLang`-structure `M`:
$\eqref{ring} + \eqref{antising} + \eqref{transing} + \eqref{defpring}$ and
$\eqref{aspr} + \eqref{transpr} + \eqref{ing/pr}$ have the exact same models. -/
theorem models_partOrderTheory_iff_ppOrderTheory :
    M ⊨ partOrderTheory ↔ M ⊨ ppOrderTheory := by
  simp only [partOrderTheory, ppOrderTheory, MSTheory.models_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, realize_axReflPart_iff,
    realize_axAntisymPart_iff, realize_axTransPart_iff, realize_defPPFromPart_iff,
    realize_axAsymPP_iff, realize_axTransPP_iff, realize_defPartFromPP_iff]
  constructor
  · rintro ⟨hrefl, hantis, htrans, hdefPP⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy hyx
      rw [hdefPP] at hxy hyx
      exact hxy.2 (hantis x y hxy.1 hyx.1)
    · intro x y z hxy hyz
      rw [hdefPP] at hxy hyz ⊢
      refine ⟨htrans x y z hxy.1 hyz.1, fun hxz ↦ ?_⟩
      exact hxy.2 (hantis x y hxy.1 (hxz ▸ hyz.1))
    · intro x y
      rw [hdefPP]
      constructor
      · intro hxy
        by_cases heq : x = y
        · exact Or.inr heq
        · exact Or.inl ⟨hxy, heq⟩
      · rintro (⟨hxy, _⟩ | rfl)
        · exact hxy
        · exact hrefl x
  · rintro ⟨hasym, htrans, hdefP⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; exact (hdefP x x).mpr (Or.inr rfl)
    · intro x y hxy hyx
      rw [hdefP] at hxy hyx
      rcases hxy with hxy | rfl
      · rcases hyx with hyx | rfl
        · exact (hasym x y hxy hyx).elim
        · rfl
      · rfl
    · intro x y z hxy hyz
      rw [hdefP] at hxy hyz ⊢
      rcases hxy with hxy | rfl
      · rcases hyz with hyz | rfl
        · exact Or.inl (htrans x y z hxy hyz)
        · exact Or.inl hxy
      · exact hyz
    · intro x y
      rw [hdefP]
      constructor
      · intro hxy
        exact ⟨Or.inl hxy, fun heq ↦ hasym x x (heq ▸ hxy) (heq ▸ hxy)⟩
      · rintro ⟨hxy | hxy, hne⟩
        · exact hxy
        · exact (hne hxy).elim

/-- Semantic equivalence of the inclusive-part and proper-part order theories in `mereologyLang`. -/
theorem partOrderTheory_semanticallyEquivalent_ppOrderTheory :
    partOrderTheory.SemanticallyEquivalent ppOrderTheory :=
  fun _ _ ↦ models_partOrderTheory_iff_ppOrderTheory

end RealizeAxioms

end Papers.arxiv_2312_15381
