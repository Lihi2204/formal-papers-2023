module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.PCAApplications
public import Papers.arxiv_2308_14096.LambdaInterpretation
public import PaperLib.Computability.TypeTheory.PartialCombinatoryAlgebra

/-!
# Lax Combinatory Posets and Strong Arrow Algebras (`arXiv:2308.14096v5`)

Formalizes lax partial combinatory algebras (`LaxCombinatoryPoset`), multivariable combinatory
completeness over `PCATerm`, downset and PER arrow/implicative algebras induced by lax combinatory
posets, and the canonical total `LaxCombinatoryPoset` structure on every strong arrow algebra
from Benno van den Berg and Marcus Briet, *"Arrow algebras"* (`arXiv:2308.14096v5`), verified
under standard Lean axioms.

## Main declarations

- `LaxCombinatoryPoset`, `LaxCombinatoryPoset.ofPartialCombinatoryAlgebra`,
  `LaxCombinatoryPoset.iComb`, `LaxCombinatoryPoset.iComb_mem`, `LaxCombinatoryPoset.iComb_dom`,
  `LaxCombinatoryPoset.iComb_app_le`: lax combinatory posets (`(K a) b ≤ a`), embedding of
  strict PCAs, and derived identity combinator (`{pca}`).
- `LaxCombinatoryPoset.abstract`, `LaxCombinatoryPoset.abstractFin`,
  `LaxCombinatoryPoset.combinatory_completeness`: bracket abstraction and multivariable
  combinatory completeness over `PartialCombinatoryAlgebra.PCATerm` (`{combcompleteness}`).
- `laxDownSetSep`, `laxDownSetImplicativeStructure`, `isSeparator_laxDownSetSep`,
  `laxDownSetArrowAlgebra`, `isImplicativeSeparator_laxDownSetSep`, `laxDownSetImplicativeAlgebra`,
  `laxPERSep`, `isSeparator_laxPERSep`, `laxPERArrowAlgebra`: downset and PER arrow/implicative
  algebras over lax combinatory posets (`{impalgfromtcas}`, `{arrowalgfrompcas}`,
  `{PERsasanarrowalgebra}`).
- `ArrowStructure.totalApplicativePoset`, `ArrowStructure.totalApplicativePoset_isTotal`,
  `ArrowAlgebra.IsStrong.toLaxCombinatoryPoset`, `exists_nontrivial_strong_arrowAlgebra_laxTCA`:
  strong arrow algebras as total lax combinatory posets (`{arrowalgebratca}`).

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`v5`):
Definition `{pca}` (L198–205), Theorem `{combcompleteness}` (L218–226),
Theorem `{impalgfromtcas}` (L247–254), Theorem `{arrowalgfrompcas}` (L420–446),
Theorem `{PERsasanarrowalgebra}` (L453–463), and Proposition `{arrowalgebratca}` (L686–703).
Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

universe u v w

/-! ### Section 1: Lax Combinatory Posets, Combinatory Completeness, and Downset/PER Algebras -/

section LaxCombinatoryPosets

open PartialApplicativePoset

/-- A lax partial combinatory algebra (lax combinatory poset): identical to
`PartialCombinatoryAlgebra` except that `(K a) b = a` is relaxed to `(K a) b ≤ a` (`{pca}`). -/
class LaxCombinatoryPoset (P : Type u) : Type u extends PartialApplicativePoset P where
  /-- Distinguished applicative filter of the lax combinatory poset. -/
  filter : Set P
  /-- Proof that `filter` is an applicative filter. -/
  isFilter : IsApplicativeFilter filter
  /-- The constant combinator $K \in P$. -/
  kComb : P
  /-- The substitution combinator $S \in P$. -/
  sComb : P
  /-- Membership of $K$ in `filter`. -/
  kComb_mem : kComb ∈ filter
  /-- Membership of $S$ in `filter`. -/
  sComb_mem : sComb ∈ filter
  /-- Total unary definedness $K a \downarrow$. -/
  kComb_dom₁ : ∀ a : P, (app kComb a).Dom
  /-- Total binary definedness $(K a) b \downarrow$. -/
  kComb_dom₂ : ∀ a b : P, (app ((app kComb a).get (kComb_dom₁ a)) b).Dom
  /-- Lax reduction law $(K a) b \le a$. -/
  kComb_app_le : ∀ a b : P,
    (app ((app kComb a).get (kComb_dom₁ a)) b).get (kComb_dom₂ a b) ≤ a
  /-- Total unary definedness $S a \downarrow$. -/
  sComb_dom₁ : ∀ a : P, (app sComb a).Dom
  /-- Total binary definedness $(S a) b \downarrow$. -/
  sComb_dom₂ : ∀ a b : P, (app ((app sComb a).get (sComb_dom₁ a)) b).Dom
  /-- Conditional ternary definedness of $S$. -/
  sComb_app_dom : ∀ {a b c : P} (hac : (app a c).Dom) (hbc : (app b c).Dom),
    (app ((app a c).get hac) ((app b c).get hbc)).Dom →
    (app ((app ((app sComb a).get (sComb_dom₁ a)) b).get (sComb_dom₂ a b)) c).Dom
  /-- Order-theoretic reduction law $((S a) b) c \le (a c)(b c)$ when defined. -/
  sComb_app_le : ∀ {a b c : P} (hac : (app a c).Dom) (hbc : (app b c).Dom)
    (habc : (app ((app a c).get hac) ((app b c).get hbc)).Dom),
    (app ((app ((app sComb a).get (sComb_dom₁ a)) b).get (sComb_dom₂ a b)) c).get
      (sComb_app_dom hac hbc habc) ≤ (app ((app a c).get hac) ((app b c).get hbc)).get habc

namespace LaxCombinatoryPoset

/-- Every `PartialCombinatoryAlgebra` induces a `LaxCombinatoryPoset` with the same filter and
combinators. -/
@[instance_reducible]
def ofPartialCombinatoryAlgebra (P : Type u) [inst : PartialCombinatoryAlgebra P] :
    LaxCombinatoryPoset P where
  toPartialApplicativePoset := inst.toPartialApplicativePoset
  filter := inst.filter
  isFilter := inst.isFilter
  kComb := inst.kComb
  sComb := inst.sComb
  kComb_mem := inst.kComb_mem
  sComb_mem := inst.sComb_mem
  kComb_dom₁ := inst.kComb_dom₁
  kComb_dom₂ := inst.kComb_dom₂
  kComb_app_le a b := le_of_eq (inst.kComb_app a b)
  sComb_dom₁ := inst.sComb_dom₁
  sComb_dom₂ := inst.sComb_dom₂
  sComb_app_dom := inst.sComb_app_dom
  sComb_app_le := inst.sComb_app_le

/-- The derived identity combinator $I = (S K) K$ in a `LaxCombinatoryPoset`. -/
def iComb {P : Type u} [LaxCombinatoryPoset P] : P :=
  (app ((app (sComb : P) kComb).get (sComb_dom₁ kComb)) kComb).get (sComb_dom₂ kComb kComb)

/-- Definitional unfolding of `LaxCombinatoryPoset.iComb`. -/
theorem iComb_def {P : Type u} [LaxCombinatoryPoset P] :
    (iComb : P) =
      (app ((app (sComb : P) kComb).get (sComb_dom₁ kComb)) kComb).get
        (sComb_dom₂ kComb kComb) := by
  rfl

/-- Membership of $I$ in `filter`. -/
theorem iComb_mem {P : Type u} [LaxCombinatoryPoset P] : (iComb : P) ∈ (filter : Set P) :=
  isFilter.app_mem (sComb_dom₂ kComb kComb)
    (isFilter.app_mem (sComb_dom₁ kComb) sComb_mem kComb_mem) kComb_mem

/-- Total definedness $I a \downarrow$. -/
theorem iComb_dom {P : Type u} [LaxCombinatoryPoset P] (a : P) : (app (iComb : P) a).Dom :=
  sComb_app_dom (kComb_dom₁ a) (kComb_dom₁ a)
    (kComb_dom₂ a ((app (kComb : P) a).get (kComb_dom₁ a)))

/-- Lax identity law $I a \le a$ in a `LaxCombinatoryPoset`. -/
theorem iComb_app_le {P : Type u} [LaxCombinatoryPoset P] (a : P) :
    (app (iComb : P) a).get (iComb_dom a) ≤ a :=
  (sComb_app_le (kComb_dom₁ a) (kComb_dom₁ a)
    (kComb_dom₂ a ((app (kComb : P) a).get (kComb_dom₁ a)))).trans
    (kComb_app_le a ((app (kComb : P) a).get (kComb_dom₁ a)))

private def bComb {P : Type u} [LaxCombinatoryPoset P] : P :=
  (app ((app (sComb : P) ((app kComb sComb).get (kComb_dom₁ sComb))).get (sComb_dom₁ _))
    kComb).get (sComb_dom₂ _ kComb)

private lemma bComb_mem {P : Type u} [LaxCombinatoryPoset P] : (bComb : P) ∈ (filter : Set P) :=
  isFilter.app_mem (sComb_dom₂ _ kComb)
    (isFilter.app_mem (sComb_dom₁ _) sComb_mem
      (isFilter.app_mem (kComb_dom₁ sComb) kComb_mem sComb_mem)) kComb_mem

local infixl:70 " ⬝ₚ " => appPart

private lemma appPart_mem_filter {P : Type u} [LaxCombinatoryPoset P] {x y : Part P}
    (hx : x.Dom) (hy : y.Dom) (hxF : x.get hx ∈ (filter : Set P))
    (hyF : y.get hy ∈ (filter : Set P)) (hxy : (x ⬝ₚ y).Dom) :
    (x ⬝ₚ y).get hxy ∈ (filter : Set P) :=
  isFilter.appPart_mem hx hy hxF hyF hxy

private lemma partLe_dom {P : Type u} [PartialOrder P] {x y : Part P}
    (h : PartLe x y) (hy : y.Dom) : x.Dom := (partLe_iff.mp h hy).1

private lemma partLe_k₁ {P : Type u} [LaxCombinatoryPoset P] {a : Part P} (ha : a.Dom) :
    (Part.some (kComb : P) ⬝ₚ a).Dom := by
  rw [Part.eq_some_iff.mpr (Part.get_mem ha), appPart_some_some]; exact kComb_dom₁ _

private lemma partLe_k₂ {P : Type u} [LaxCombinatoryPoset P] {a b : Part P}
    (ha : a.Dom) (hb : b.Dom) : PartLe ((Part.some (kComb : P) ⬝ₚ a) ⬝ₚ b) a := by
  rw [Part.eq_some_iff.mpr (Part.get_mem ha), Part.eq_some_iff.mpr (Part.get_mem hb),
    appPart_some_some, Part.eq_some_iff.mpr (Part.get_mem (kComb_dom₁ (a.get ha))),
    appPart_some_some, partLe_iff]
  intro _; exact ⟨kComb_dom₂ _ _, kComb_app_le _ _⟩

private lemma partLe_s₁ {P : Type u} [LaxCombinatoryPoset P] {a : Part P} (ha : a.Dom) :
    (Part.some (sComb : P) ⬝ₚ a).Dom := by
  rw [Part.eq_some_iff.mpr (Part.get_mem ha), appPart_some_some]; exact sComb_dom₁ _

private lemma partLe_s₂ {P : Type u} [LaxCombinatoryPoset P] {a b : Part P}
    (ha : a.Dom) (hb : b.Dom) : ((Part.some (sComb : P) ⬝ₚ a) ⬝ₚ b).Dom := by
  rw [Part.eq_some_iff.mpr (Part.get_mem ha), Part.eq_some_iff.mpr (Part.get_mem hb),
    appPart_some_some]
  exact dom_appPart_iff.mpr ⟨sComb_dom₁ _, Part.some_dom _, sComb_dom₂ _ _⟩

private lemma partLe_s₃ {P : Type u} [LaxCombinatoryPoset P] {a b c : Part P}
    (ha : a.Dom) (hb : b.Dom) (hc : c.Dom) :
    PartLe (((Part.some (sComb : P) ⬝ₚ a) ⬝ₚ b) ⬝ₚ c) ((a ⬝ₚ c) ⬝ₚ (b ⬝ₚ c)) := by
  rw [Part.eq_some_iff.mpr (Part.get_mem ha), Part.eq_some_iff.mpr (Part.get_mem hb),
    Part.eq_some_iff.mpr (Part.get_mem hc), partLe_iff]
  intro h
  simp only [appPart_some_some] at h ⊢
  obtain ⟨hac, hbc, habc⟩ := dom_appPart_iff.mp h
  have hs1 := sComb_dom₁ (a.get ha)
  have hs2 := sComb_dom₂ (a.get ha) (b.get hb)
  have hs3 := sComb_app_dom hac hbc habc
  have h12 : (appPart (app (sComb : P) (a.get ha)) (Part.some (b.get hb))).Dom :=
    dom_appPart_iff.mpr ⟨hs1, Part.some_dom _, hs2⟩
  have heq : (appPart (app (sComb : P) (a.get ha)) (Part.some (b.get hb))).get h12 =
      (app ((app (sComb : P) (a.get ha)).get hs1) (b.get hb)).get hs2 :=
    appPart_get_eq hs1 (Part.some_dom _) hs2 h12
  have hd : (appPart (appPart (app (sComb : P) (a.get ha)) (Part.some (b.get hb)))
      (Part.some (c.get hc))).Dom :=
    dom_appPart_iff.mpr ⟨h12, Part.some_dom _, by rwa [heq]⟩
  refine ⟨hd, ?_⟩
  rw [appPart_get_eq h12 (Part.some_dom _) (by rwa [heq]) hd, appPart_get_eq hac hbc habc h]
  have hmem : (app ((app ((app (sComb : P) (a.get ha)).get hs1) (b.get hb)).get hs2)
      (c.get hc)).get hs3 ∈
      app ((appPart (app (sComb : P) (a.get ha)) (Part.some (b.get hb))).get h12)
        (c.get hc) := by
    rw [heq]; exact Part.get_mem hs3
  exact (le_of_eq (Part.get_eq_of_mem hmem _)).trans (sComb_app_le hac hbc habc)

private lemma partLe_i {P : Type u} [LaxCombinatoryPoset P] {a : Part P} (ha : a.Dom) :
    PartLe (Part.some (iComb : P) ⬝ₚ a) a := by
  rw [Part.eq_some_iff.mpr (Part.get_mem ha), appPart_some_some, partLe_iff]
  intro _; exact ⟨iComb_dom _, iComb_app_le _⟩

private lemma some_bComb_eq {P : Type u} [LaxCombinatoryPoset P] :
    Part.some (bComb : P) =
      ((Part.some sComb ⬝ₚ (Part.some kComb ⬝ₚ Part.some sComb)) ⬝ₚ Part.some kComb) := by
  have h1 : Part.some ((app (kComb : P) sComb).get (kComb_dom₁ sComb)) =
      Part.some (kComb : P) ⬝ₚ Part.some sComb := by
    rw [appPart_some_some]; exact (Part.eq_some_iff.mpr (Part.get_mem _)).symm
  have h2 : Part.some ((app (sComb : P) ((app kComb sComb).get (kComb_dom₁ sComb))).get
      (sComb_dom₁ _)) = Part.some (sComb : P) ⬝ₚ (Part.some kComb ⬝ₚ Part.some sComb) := by
    rw [← h1, appPart_some_some]; exact (Part.eq_some_iff.mpr (Part.get_mem _)).symm
  change Part.some ((app ((app (sComb : P) _).get _) kComb).get _) = _
  rw [← h2, appPart_some_some]; exact (Part.eq_some_iff.mpr (Part.get_mem _)).symm

private lemma partLe_b₃ {P : Type u} [LaxCombinatoryPoset P] {a b c : Part P}
    (ha : a.Dom) (hb : b.Dom) (hc : c.Dom) :
    PartLe (((Part.some (bComb : P) ⬝ₚ a) ⬝ₚ b) ⬝ₚ c) (a ⬝ₚ (b ⬝ₚ c)) := by
  rw [some_bComb_eq]
  have h1 := partLe_s₃ (partLe_k₁ (Part.some_dom (sComb : P))) (Part.some_dom (kComb : P)) ha
  have h2 := appPart_mono (partLe_k₂ (Part.some_dom (sComb : P)) ha)
    (partLe_refl (Part.some (kComb : P) ⬝ₚ a))
  refine partLe_trans
    (appPart_mono (appPart_mono (partLe_trans h1 h2) (partLe_refl b)) (partLe_refl c)) ?_
  exact partLe_trans (partLe_s₃ (partLe_k₁ ha) hb hc)
    (appPart_mono (partLe_k₂ ha hc) (partLe_refl (b ⬝ₚ c)))

private lemma partLe_b₁ {P : Type u} [LaxCombinatoryPoset P] {a : Part P} (ha : a.Dom) :
    (Part.some (bComb : P) ⬝ₚ a).Dom := by
  rw [some_bComb_eq]
  exact partLe_dom (partLe_s₃ (partLe_k₁ (Part.some_dom _)) (Part.some_dom _) ha)
    (partLe_dom (appPart_mono (partLe_k₂ (Part.some_dom _) ha) (partLe_refl _))
      (partLe_s₁ (partLe_k₁ ha)))

private lemma partLe_b₂ {P : Type u} [LaxCombinatoryPoset P] {a b : Part P}
    (ha : a.Dom) (hb : b.Dom) : ((Part.some (bComb : P) ⬝ₚ a) ⬝ₚ b).Dom := by
  rw [some_bComb_eq]
  have h1 := partLe_s₃ (partLe_k₁ (Part.some_dom (sComb : P))) (Part.some_dom (kComb : P)) ha
  have h2 := appPart_mono (partLe_k₂ (Part.some_dom (sComb : P)) ha)
    (partLe_refl (Part.some (kComb : P) ⬝ₚ a))
  exact partLe_dom (appPart_mono (partLe_trans h1 h2) (partLe_refl b)) (partLe_s₂ (partLe_k₁ ha) hb)

private lemma exists_tripleApp_combinator_lax (P : Type u) [LaxCombinatoryPoset P] :
    ∃ f : P, f ∈ (filter : Set P) ∧
      (∀ s x : P, ∃ hfs : (app f s).Dom, (app ((app f s).get hfs) x).Dom) ∧
      (∀ s x y : P, ∀ (hsx : (app s x).Dom) (hsxy : (app ((app s x).get hsx) y).Dom),
        ∃ (hfs : (app f s).Dom) (hfsx : (app ((app f s).get hfs) x).Dom)
          (happ : (app ((app ((app f s).get hfs) x).get hfsx) y).Dom),
          (app ((app ((app f s).get hfs) x).get hfsx) y).get happ ≤
            (app ((app s x).get hsx) y).get hsxy) := by
  let bskP : Part P := (Part.some bComb ⬝ₚ Part.some sComb) ⬝ₚ Part.some kComb
  have hbsk_dom : bskP.Dom := partLe_b₂ (Part.some_dom _) (Part.some_dom _)
  have hbsk_mem : bskP.get hbsk_dom ∈ (filter : Set P) :=
    appPart_mem_filter (partLe_b₁ (Part.some_dom _)) (Part.some_dom _)
      (appPart_mem_filter (Part.some_dom _) (Part.some_dom _) bComb_mem sComb_mem _) kComb_mem _
  let bb_bskP : Part P := (Part.some bComb ⬝ₚ Part.some bComb) ⬝ₚ bskP
  have hbb_dom : bb_bskP.Dom := partLe_b₂ (Part.some_dom _) hbsk_dom
  have hbb_mem : bb_bskP.get hbb_dom ∈ (filter : Set P) :=
    appPart_mem_filter (partLe_b₁ (Part.some_dom _)) hbsk_dom
      (appPart_mem_filter (Part.some_dom _) (Part.some_dom _) bComb_mem bComb_mem _) hbsk_mem _
  let kkP : Part P := Part.some kComb ⬝ₚ Part.some kComb
  have hkk_dom : kkP.Dom := partLe_k₁ (Part.some_dom _)
  have hkk_mem : kkP.get hkk_dom ∈ (filter : Set P) :=
    appPart_mem_filter (Part.some_dom _) (Part.some_dom _) kComb_mem kComb_mem _
  let p1P : Part P := (Part.some sComb ⬝ₚ bb_bskP) ⬝ₚ kkP
  have hp1_dom : p1P.Dom := partLe_s₂ hbb_dom hkk_dom
  let p1 : P := p1P.get hp1_dom
  have hp1_mem : p1 ∈ (filter : Set P) :=
    appPart_mem_filter (partLe_s₁ hbb_dom) hkk_dom
      (appPart_mem_filter (Part.some_dom _) hbb_dom sComb_mem hbb_mem _) hkk_mem _
  let bbsP : Part P := Part.some bComb ⬝ₚ Part.some sComb
  have hbbs_dom : bbsP.Dom := partLe_b₁ (Part.some_dom _)
  have hbbs_mem : bbsP.get hbbs_dom ∈ (filter : Set P) :=
    appPart_mem_filter (Part.some_dom _) (Part.some_dom _) bComb_mem sComb_mem _
  let b_bbsP : Part P := (Part.some bComb ⬝ₚ bbsP) ⬝ₚ Part.some p1
  have hb_bbs_dom : b_bbsP.Dom := partLe_b₂ hbbs_dom (Part.some_dom _)
  have hb_bbs_mem : b_bbsP.get hb_bbs_dom ∈ (filter : Set P) :=
    appPart_mem_filter (partLe_b₁ hbbs_dom) (Part.some_dom _)
      (appPart_mem_filter (Part.some_dom _) hbbs_dom bComb_mem hbbs_mem _) hp1_mem _
  let bs_bP : Part P := (Part.some bComb ⬝ₚ Part.some sComb) ⬝ₚ b_bbsP
  have hbs_b_dom : bs_bP.Dom := partLe_b₂ (Part.some_dom _) hb_bbs_dom
  have hbs_b_mem : bs_bP.get hbs_b_dom ∈ (filter : Set P) :=
    appPart_mem_filter (partLe_b₁ (Part.some_dom _)) hb_bbs_dom hbbs_mem hb_bbs_mem _
  let kiP : Part P := Part.some kComb ⬝ₚ Part.some iComb
  have hki_dom : kiP.Dom := partLe_k₁ (Part.some_dom _)
  have hki_mem : kiP.get hki_dom ∈ (filter : Set P) :=
    appPart_mem_filter (Part.some_dom _) (Part.some_dom _) kComb_mem iComb_mem _
  let k_kiP : Part P := Part.some kComb ⬝ₚ kiP
  have hk_ki_dom : k_kiP.Dom := partLe_k₁ hki_dom
  have hk_ki_mem : k_kiP.get hk_ki_dom ∈ (filter : Set P) :=
    appPart_mem_filter (Part.some_dom _) hki_dom kComb_mem hki_mem _
  let fP : Part P := (Part.some sComb ⬝ₚ bs_bP) ⬝ₚ k_kiP
  have hf_dom : fP.Dom := partLe_s₂ hbs_b_dom hk_ki_dom
  let f : P := fP.get hf_dom
  have hf_mem : f ∈ (filter : Set P) :=
    appPart_mem_filter (partLe_s₁ hbs_b_dom) hk_ki_dom
      (appPart_mem_filter (Part.some_dom _) hbs_b_dom sComb_mem hbs_b_mem _) hk_ki_mem _
  have hp1_spec : ∀ s : P, PartLe (Part.some p1 ⬝ₚ Part.some s)
      ((Part.some bComb ⬝ₚ (Part.some sComb ⬝ₚ (Part.some kComb ⬝ₚ Part.some s))) ⬝ₚ
        Part.some kComb) := fun s ↦ by
    rw [show Part.some p1 = p1P from (Part.eq_some_iff.mpr (Part.get_mem hp1_dom)).symm]
    refine partLe_trans (partLe_s₃ hbb_dom hkk_dom (Part.some_dom s)) ?_
    exact appPart_mono (partLe_trans (partLe_b₃ (Part.some_dom _) hbsk_dom (Part.some_dom s))
      (appPart_mono (partLe_refl _) (partLe_b₃ (Part.some_dom _) (Part.some_dom _)
        (Part.some_dom s)))) (partLe_k₂ (Part.some_dom _) (Part.some_dom s))
  have hfs_spec : ∀ s : P, PartLe (Part.some f ⬝ₚ Part.some s)
      ((Part.some sComb ⬝ₚ ((Part.some bComb ⬝ₚ Part.some sComb) ⬝ₚ
        ((Part.some bComb ⬝ₚ (Part.some sComb ⬝ₚ (Part.some kComb ⬝ₚ Part.some s))) ⬝ₚ
          Part.some kComb))) ⬝ₚ kiP) := fun s ↦ by
    rw [show Part.some f = fP from (Part.eq_some_iff.mpr (Part.get_mem hf_dom)).symm]
    refine partLe_trans (partLe_s₃ hbs_b_dom hk_ki_dom (Part.some_dom s)) ?_
    have h2 := partLe_trans (partLe_b₃ hbbs_dom (Part.some_dom p1) (Part.some_dom s))
      (appPart_mono (partLe_refl _) (hp1_spec s))
    have h4 := partLe_trans (partLe_b₃ (Part.some_dom (sComb : P)) hb_bbs_dom (Part.some_dom s))
      (appPart_mono (partLe_refl (Part.some (sComb : P))) h2)
    exact appPart_mono h4 (partLe_k₂ hki_dom (Part.some_dom s))
  have hfsx_spec : ∀ s x : P, PartLe ((Part.some f ⬝ₚ Part.some s) ⬝ₚ Part.some x)
      ((Part.some sComb ⬝ₚ ((Part.some sComb ⬝ₚ (Part.some kComb ⬝ₚ Part.some s)) ⬝ₚ
        (Part.some kComb ⬝ₚ Part.some x))) ⬝ₚ Part.some iComb) := fun s x ↦ by
    refine partLe_trans (appPart_mono (hfs_spec s) (partLe_refl (Part.some x))) ?_
    have hks := partLe_s₁ (partLe_k₁ (Part.some_dom s))
    have hbk := partLe_b₂ hks (Part.some_dom (kComb : P))
    refine partLe_trans (partLe_s₃ (partLe_b₂ (Part.some_dom _) hbk) hki_dom (Part.some_dom x)) ?_
    have h4 := partLe_trans (partLe_b₃ (Part.some_dom (sComb : P)) hbk (Part.some_dom x))
      (appPart_mono (partLe_refl (Part.some (sComb : P)))
        (partLe_b₃ hks (Part.some_dom (kComb : P)) (Part.some_dom x)))
    dsimp only [kiP]
    exact appPart_mono h4 (partLe_k₂ (Part.some_dom (iComb : P)) (Part.some_dom x))
  have hfs_dom : ∀ s : P, (app f s).Dom := fun s ↦ by
    rw [← appPart_some_some]
    exact partLe_dom (hfs_spec s) (partLe_s₂
      (partLe_b₂ (Part.some_dom _) (partLe_b₂ (partLe_s₁ (partLe_k₁ (Part.some_dom s)))
        (Part.some_dom kComb))) hki_dom)
  have hfsx_dom : ∀ s x : P, (app ((app f s).get (hfs_dom s)) x).Dom := fun s x ↦ by
    have hdom := partLe_dom (hfsx_spec s x) (partLe_s₂
      (partLe_s₂ (partLe_k₁ (Part.some_dom s)) (partLe_k₁ (Part.some_dom x)))
      (Part.some_dom iComb))
    have hget : app f s = Part.some ((app f s).get (hfs_dom s)) :=
      Part.eq_some_iff.mpr (Part.get_mem (hfs_dom s))
    rwa [appPart_some_some, hget, appPart_some_some] at hdom
  refine ⟨f, hf_mem, fun s x ↦ ⟨hfs_dom s, hfsx_dom s x⟩, fun s x y hsx hsxy ↦ ?_⟩
  have hfsxy : PartLe (((Part.some f ⬝ₚ Part.some s) ⬝ₚ Part.some x) ⬝ₚ Part.some y)
      ((Part.some s ⬝ₚ Part.some x) ⬝ₚ Part.some y) := by
    refine partLe_trans (appPart_mono (hfsx_spec s x) (partLe_refl (Part.some y))) ?_
    refine partLe_trans (partLe_s₃
      (partLe_s₂ (partLe_k₁ (Part.some_dom s)) (partLe_k₁ (Part.some_dom x)))
      (Part.some_dom iComb) (Part.some_dom y)) ?_
    refine appPart_mono ?_ (partLe_i (Part.some_dom y))
    refine partLe_trans (partLe_s₃ (partLe_k₁ (Part.some_dom s)) (partLe_k₁ (Part.some_dom x))
      (Part.some_dom y)) ?_
    exact appPart_mono (partLe_k₂ (Part.some_dom s) (Part.some_dom y))
      (partLe_k₂ (Part.some_dom x) (Part.some_dom y))
  have hsxy_part : ((Part.some s ⬝ₚ Part.some x) ⬝ₚ Part.some y).Dom := by
    rw [appPart_some_some]; exact dom_appPart_iff.mpr ⟨hsx, Part.some_dom y, hsxy⟩
  obtain ⟨hpart, hle⟩ := partLe_iff.mp hfsxy hsxy_part
  have hf_part_eq : (Part.some f ⬝ₚ Part.some s) ⬝ₚ Part.some x =
      Part.some ((app ((app f s).get (hfs_dom s)) x).get (hfsx_dom s x)) := by
    refine Part.eq_some_iff.mpr ?_
    rw [appPart_some_some, mem_appPart_iff]
    exact ⟨(app f s).get (hfs_dom s), Part.get_mem (hfs_dom s), x, Part.mem_some x,
      Part.get_mem (hfsx_dom s x)⟩
  have happ : (app ((app ((app f s).get (hfs_dom s)) x).get (hfsx_dom s x)) y).Dom := by
    rwa [hf_part_eq, appPart_some_some] at hpart
  refine ⟨hfs_dom s, hfsx_dom s x, happ, ?_⟩
  have h1 : (((Part.some f ⬝ₚ Part.some s) ⬝ₚ Part.some x) ⬝ₚ Part.some y).get hpart =
      (app ((app ((app f s).get (hfs_dom s)) x).get (hfsx_dom s x)) y).get happ := by
    refine Part.get_eq_of_mem ?_ hpart
    rw [hf_part_eq, appPart_some_some]; exact Part.get_mem happ
  have h2 : ((Part.some s ⬝ₚ Part.some x) ⬝ₚ Part.some y).get hsxy_part =
      (app ((app s x).get hsx) y).get hsxy := by
    refine Part.get_eq_of_mem ?_ hsxy_part
    rw [appPart_some_some, mem_appPart_iff]
    exact ⟨(app s x).get hsx, Part.get_mem hsx, y, Part.mem_some y, Part.get_mem hsxy⟩
  rwa [← h1, ← h2]

section TermsAndCompleteness

open PartialCombinatoryAlgebra (PCATerm)

private def envFin {P : Type u} {V : Type v} [DecidableEq V] :
    ∀ {n : ℕ}, (Fin n → V) → (Fin n → P) → (V → P) → V → P
  | 0, _, _, ρ => ρ
  | _ + 1, xs, a, ρ =>
    envFin (xs ∘ Fin.succ) (a ∘ Fin.succ) (Function.update ρ (xs 0) (a 0))

private lemma envFin_not_mem {P : Type u} {V : Type v} [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V) (a : Fin n → P) (ρ : V → P) {v : V},
      (∀ i, xs i ≠ v) → envFin xs a ρ v = ρ v
  | 0, _, _, _, _, _ => rfl
  | _ + 1, xs, a, ρ, v, hv => by
    change envFin (xs ∘ Fin.succ) (a ∘ Fin.succ) (Function.update ρ (xs 0) (a 0)) v = ρ v
    rw [envFin_not_mem (xs ∘ Fin.succ) (a ∘ Fin.succ) _ (fun i ↦ hv i.succ),
      Function.update_of_ne (Ne.symm (hv 0))]

private lemma envFin_apply {P : Type u} {V : Type v} [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V), Function.Injective xs → ∀ (a : Fin n → P) (ρ : V → P)
      (i : Fin n), envFin xs a ρ (xs i) = a i
  | 0, _, _, _, _, i => Fin.elim0 i
  | _ + 1, xs, hxs, a, ρ, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change envFin (xs ∘ Fin.succ) (a ∘ Fin.succ) (Function.update ρ (xs 0) (a 0)) (xs 0) = a 0
      rw [envFin_not_mem (xs ∘ Fin.succ) (a ∘ Fin.succ) _ (fun j ↦ hxs.ne (Fin.succ_ne_zero j)),
        Function.update_self]
    · exact envFin_apply (xs ∘ Fin.succ) (hxs.comp (Fin.succ_injective _)) (a ∘ Fin.succ) _ j

section
variable {P : Type u} {V : Type v} [LaxCombinatoryPoset P] [DecidableEq V]

/-- Bracket abstraction $\lambda^* x.\; t$ eliminating `x : V` from `t : PCATerm P V`
in a `LaxCombinatoryPoset`. -/
def abstract (x : V) : PCATerm P V → PCATerm P V
  | .var v => if v = x then .const iComb else .app (.const kComb) (.var v)
  | .const p => .app (.const kComb) (.const p)
  | .app s t => .app (.app (.const sComb) (abstract x s)) (abstract x t)

/-- Bracket abstraction of the bound variable `x` yields `.const iComb`. -/
@[simp, grind =]
theorem abstract_var_self (x : V) :
    (abstract x (.var x) : PCATerm P V) = .const iComb := by
  simp [abstract]

/-- Bracket abstraction of a distinct variable `v ≠ x` yields `.app (.const kComb) (.var v)`. -/
@[simp, grind =]
theorem abstract_var_of_ne {x v : V} (h : v ≠ x) :
    (abstract x (.var v) : PCATerm P V) = .app (.const kComb) (.var v) := by
  simp [abstract, h]

/-- Bracket abstraction of a constant `p` yields `.app (.const kComb) (.const p)`. -/
@[simp, grind =]
theorem abstract_const (x : V) (p : P) :
    (abstract x (.const p) : PCATerm P V) = .app (.const kComb) (.const p) := by rfl

/-- Bracket abstraction distributes over application via `sComb`. -/
@[simp, grind =]
theorem abstract_app (x : V) (s t : PCATerm P V) :
    abstract x (.app s t) = .app (.app (.const sComb) (abstract x s)) (abstract x t) := by rfl

/-- Bracket abstraction eliminates `x` from `freeVars`. -/
theorem freeVars_abstract (x : V) :
    ∀ t : PCATerm P V, (abstract x t).freeVars ⊆ t.freeVars \ {x}
  | .var v => by by_cases hv : v = x <;> simp [hv]
  | .const _ => by simp
  | .app s t => fun v hv ↦ by
    simp only [abstract_app, PCATerm.freeVars_app, PCATerm.freeVars_const,
      Set.empty_union, Set.mem_union] at hv
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, PCATerm.freeVars_app, Set.mem_union]
    rcases hv with h | h
    · exact ⟨Or.inl (freeVars_abstract x s h).1, (freeVars_abstract x s h).2⟩
    · exact ⟨Or.inr (freeVars_abstract x t h).1, (freeVars_abstract x t h).2⟩

/-- Constants introduced by `abstract` lie in `t.constSet ∪ {iComb, kComb, sComb}`. -/
theorem constSet_abstract (x : V) :
    ∀ t : PCATerm P V, (abstract x t).constSet ⊆ t.constSet ∪ {iComb, kComb, sComb}
  | .var v => fun _ hc ↦ by
    by_cases hv : v = x
    · subst hv
      simp only [abstract_var_self, PCATerm.constSet_const, Set.mem_singleton_iff] at hc
      subst hc; simp
    · simp only [abstract_var_of_ne hv, PCATerm.constSet_app, PCATerm.constSet_const,
        PCATerm.constSet_var, Set.union_empty, Set.mem_singleton_iff] at hc
      subst hc; simp
  | .const p => fun _ hc ↦ by
    simp only [abstract_const, PCATerm.constSet_app, PCATerm.constSet_const, Set.mem_union,
      Set.mem_singleton_iff] at hc ⊢
    rcases hc with rfl | rfl <;> simp
  | .app s t => fun _ hc ↦ by
    simp only [abstract_app, PCATerm.constSet_app, PCATerm.constSet_const,
      Set.mem_union] at hc ⊢
    rcases hc with (rfl | h) | h
    · simp
    · rcases constSet_abstract x s h with h' | h' <;> simp_all
    · rcases constSet_abstract x t h with h' | h' <;> simp_all

/-- Evaluating `abstract x t` under any total assignment `ρ : V → P` is always defined. -/
theorem eval_abstract_dom (x : V) :
    ∀ (t : PCATerm P V) (ρ : V → P), ((abstract x t).eval ρ).Dom
  | .var v, ρ => by
    by_cases hv : v = x
    · subst hv; simp only [abstract_var_self, PCATerm.eval_const]; exact Part.some_dom _
    · simp only [abstract_var_of_ne hv, PCATerm.eval_app, PCATerm.eval_const,
        PCATerm.eval_var, appPart_some_some]
      exact kComb_dom₁ (ρ v)
  | .const p, _ => by
    simp only [abstract_const, PCATerm.eval_app, PCATerm.eval_const, appPart_some_some]
    exact kComb_dom₁ p
  | .app s t, ρ => by
    have hs := eval_abstract_dom x s ρ; have ht := eval_abstract_dom x t ρ
    simp only [abstract_app, PCATerm.eval_app, PCATerm.eval_const]
    refine dom_appPart_iff.mpr ⟨dom_appPart_iff.mpr ⟨Part.some_dom sComb, hs, sComb_dom₁ _⟩,
      ht, ?_⟩
    rw [appPart_get_eq (Part.some_dom sComb) hs (sComb_dom₁ _)]; exact sComb_dom₂ _ _

private lemma partLe_app_of_eq {u b v : P} {x : Part P} (hmem : u ∈ x)
    (hd : (app u b).Dom) (hle : (app u b).get hd ≤ v) :
    PartLe (app (x.get hmem.1) b) (Part.some v) := partLe_iff.mpr fun _ ↦ by
  have hm : (app u b).get hd ∈ app (x.get hmem.1) b := by
    rw [Part.get_eq_of_mem hmem hmem.1]; exact Part.get_mem hd
  refine ⟨hm.1, ?_⟩; rwa [Part.get_eq_of_mem hm hm.1]

private lemma eval_abstract_app_aux (x : V) (t : PCATerm P V) (ρ : V → P) (b : P)
    (ht : (t.eval (Function.update ρ x b)).Dom) :
    PartLe (app (((abstract x t).eval ρ).get (eval_abstract_dom x t ρ)) b)
      (t.eval (Function.update ρ x b)) := by
  induction t with
  | var v =>
    by_cases hv : v = x
    · subst hv
      have hm : (iComb : P) ∈ (abstract v (.var v)).eval ρ := by
        rw [abstract_var_self, PCATerm.eval_const]; exact Part.mem_some _
      simpa using partLe_app_of_eq hm (iComb_dom b) (iComb_app_le b)
    · have hm : (app kComb (ρ v)).get (kComb_dom₁ (ρ v)) ∈
          (abstract x (.var v)).eval ρ := by
        simp only [abstract_var_of_ne hv, PCATerm.eval_app, PCATerm.eval_const,
          PCATerm.eval_var, appPart_some_some]
        exact Part.get_mem (kComb_dom₁ (ρ v))
      simpa [hv] using partLe_app_of_eq hm (kComb_dom₂ (ρ v) b) (kComb_app_le (ρ v) b)
  | const p =>
    have hm : (app kComb p).get (kComb_dom₁ p) ∈ (abstract x (.const p)).eval ρ := by
      simp only [abstract_const, PCATerm.eval_app, PCATerm.eval_const, appPart_some_some]
      exact Part.get_mem (kComb_dom₁ p)
    simpa using partLe_app_of_eq hm (kComb_dom₂ p b) (kComb_app_le p b)
  | app s t ihs iht =>
    rw [PCATerm.eval_app] at ht
    obtain ⟨hs, ht', hst_app⟩ := dom_appPart_iff.mp ht
    obtain ⟨hsu, hsu_le⟩ := partLe_iff.mp (ihs hs) hs
    obtain ⟨htu, htu_le⟩ := partLe_iff.mp (iht ht') ht'
    have hst_u := app_dom_mono hsu_le htu_le hst_app
    let us := ((abstract x s).eval ρ).get (eval_abstract_dom x s ρ)
    let ut := ((abstract x t).eval ρ).get (eval_abstract_dom x t ρ)
    have hm : (app ((app sComb us).get (sComb_dom₁ us)) ut).get (sComb_dom₂ us ut) ∈
        (abstract x (.app s t)).eval ρ := by
      simp only [abstract_app, PCATerm.eval_app, PCATerm.eval_const, mem_appPart_iff,
        Part.mem_some_iff, exists_eq_left]
      exact ⟨_, ⟨_, Part.get_mem (eval_abstract_dom x s ρ), Part.get_mem (sComb_dom₁ us)⟩,
        ut, Part.get_mem (eval_abstract_dom x t ρ), Part.get_mem (sComb_dom₂ us ut)⟩
    have hp := partLe_app_of_eq hm (sComb_app_dom hsu htu hst_u)
      ((sComb_app_le hsu htu hst_u).trans (app_get_le hsu_le htu_le hst_app))
    refine partLe_iff.mpr fun hst ↦ ?_
    have hst' : (appPart (s.eval (Function.update ρ x b))
        (t.eval (Function.update ρ x b))).Dom := by
      rwa [← PCATerm.eval_app]
    obtain ⟨hd, hle⟩ := partLe_iff.mp hp (Part.some_dom _)
    exact ⟨hd, hle.trans (le_of_eq ((appPart_get_eq hs ht' hst_app hst').symm.trans
      (Part.get_eq_get_of_eq _ hst' (PCATerm.eval_app _ _ _).symm)))⟩

/-- Definedness part of single-variable combinatory completeness in a `LaxCombinatoryPoset`. -/
theorem eval_abstract_app_dom (x : V) (t : PCATerm P V) (ρ : V → P) (b : P)
    (ht : (t.eval (Function.update ρ x b)).Dom) :
    (app (((abstract x t).eval ρ).get (eval_abstract_dom x t ρ)) b).Dom :=
  (partLe_iff.mp (eval_abstract_app_aux x t ρ b ht) ht).1

/-- Single-variable combinatory completeness inequality:
`((abstract x t).eval ρ) · b ≤ t.eval (Function.update ρ x b)` whenever defined. -/
theorem eval_abstract_app_le (x : V) (t : PCATerm P V) (ρ : V → P) (b : P)
    (ht : (t.eval (Function.update ρ x b)).Dom) :
    (app (((abstract x t).eval ρ).get (eval_abstract_dom x t ρ)) b).get
      (eval_abstract_app_dom x t ρ b ht) ≤ (t.eval (Function.update ρ x b)).get ht :=
  (partLe_iff.mp (eval_abstract_app_aux x t ρ b ht) ht).2

/-- Filter preservation for `abstract` in a `LaxCombinatoryPoset`. -/
theorem eval_abstract_mem_filter (x : V) (t : PCATerm P V) (ρ : V → P)
    (hc : t.constSet ⊆ filter) (hρ : ∀ v ∈ t.freeVars \ {x}, ρ v ∈ filter) :
    ((abstract x t).eval ρ).get (eval_abstract_dom x t ρ) ∈ (filter : Set P) := by
  refine PCATerm.eval_mem_filter isFilter ρ (abstract x t) ?_ ?_ (eval_abstract_dom x t ρ)
  · intro c hc'; rcases constSet_abstract x t hc' with h | h
    · exact hc h
    · rcases h with rfl | rfl | rfl <;> simp [iComb_mem, kComb_mem, sComb_mem]
  · exact fun v hv ↦ hρ v (freeVars_abstract x t hv)

/-- Iterated bracket abstraction eliminating a finite tuple of variables `xs : Fin n → V`. -/
def abstractFin : ∀ {n : ℕ}, (Fin n → V) → PCATerm P V → PCATerm P V
  | 0, _, t => t
  | _ + 1, xs, t => abstract (xs 0) (abstractFin (xs ∘ Fin.succ) t)

/-- Iterated bracket abstraction over `Fin 0` leaves a term unchanged. -/
@[simp, grind =]
theorem abstractFin_zero (xs : Fin 0 → V) (t : PCATerm P V) :
    abstractFin xs t = t := by rfl

/-- Iterated bracket abstraction over `Fin (n + 1)` abstracts `xs 0` outside the tail. -/
@[simp, grind =]
theorem abstractFin_succ {n : ℕ} (xs : Fin (n + 1) → V) (t : PCATerm P V) :
    abstractFin xs t = abstract (xs 0) (abstractFin (xs ∘ Fin.succ) t) := by rfl

private lemma freeVars_abstractFin : ∀ {n : ℕ} (xs : Fin n → V) (t : PCATerm P V),
    (abstractFin xs t).freeVars ⊆ t.freeVars \ Set.range xs
  | 0, _, t => by simp [Set.range_eq_empty]
  | _ + 1, xs, t => fun v hv ↦ by
    have hv' := freeVars_abstract (xs 0) (abstractFin (xs ∘ Fin.succ) t) hv
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hv'
    have hsub := freeVars_abstractFin (xs ∘ Fin.succ) t hv'.1
    refine ⟨hsub.1, ?_⟩; rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact hv'.2 rfl
    | succ j => exact hsub.2 ⟨j, rfl⟩

private lemma constSet_abstractFin : ∀ {n : ℕ} (xs : Fin n → V) (t : PCATerm P V),
    (abstractFin xs t).constSet ⊆ t.constSet ∪ {iComb, kComb, sComb}
  | 0, _, _ => Set.subset_union_left
  | _ + 1, xs, t => fun _ hc ↦ (constSet_abstract (xs 0) _ hc).elim
    (fun h ↦ constSet_abstractFin (xs ∘ Fin.succ) t h) (fun h ↦ Set.mem_union_right _ h)

private lemma abstractFin_foldlApp :
    ∀ {n : ℕ} (xs : Fin n → V) (a : Fin n → P) (s : PCATerm P V)
      (hs : ∀ ρ', (s.eval ρ').Dom) (ρ : V → P),
      ∃ h₁ : ((abstractFin xs s).eval ρ).Dom,
        ∃ h₂ : (foldlApp (((abstractFin xs s).eval ρ).get h₁) (List.ofFn a)).Dom,
          (foldlApp (((abstractFin xs s).eval ρ).get h₁) (List.ofFn a)).get h₂ ≤
            (s.eval (envFin xs a ρ)).get (hs _)
  | 0, _, a, s, hs, ρ => by
    refine ⟨hs ρ, ?_, ?_⟩
    · simp only [List.ofFn_zero, foldlApp_nil, Part.some_dom]
    · simp only [abstractFin_zero, List.ofFn_zero, foldlApp_nil]
      exact le_of_eq (Part.get_eq_of_mem (Part.mem_some _) _)
  | _ + 1, xs, a, s, hs, ρ => by
    obtain ⟨h_abs, h_fold, h_le⟩ :=
      abstractFin_foldlApp (xs ∘ Fin.succ) (a ∘ Fin.succ) s hs (Function.update ρ (xs 0) (a 0))
    have h₁ := eval_abstract_dom (xs 0) (abstractFin (xs ∘ Fin.succ) s) ρ
    have h_app := eval_abstract_app_dom (xs 0) (abstractFin (xs ∘ Fin.succ) s) ρ (a 0) h_abs
    obtain ⟨h_fold', h_le'⟩ := partLe_iff.mp (foldlApp_mono_head (List.ofFn (a ∘ Fin.succ))
      (eval_abstract_app_le (xs 0) (abstractFin (xs ∘ Fin.succ) s) ρ (a 0) h_abs)) h_fold
    have hcons : (foldlApp (((abstractFin xs s).eval ρ).get h₁) (List.ofFn a)).Dom := by
      simp only [abstractFin_succ, List.ofFn_succ, foldlApp_cons, Part.bind_dom]
      exact ⟨h_app, h_fold'⟩
    refine ⟨h₁, hcons, ?_⟩
    have heq : (foldlApp (((abstractFin xs s).eval ρ).get h₁) (List.ofFn a)).get hcons =
        (foldlApp ((app (((abstract (xs 0) (abstractFin (xs ∘ Fin.succ) s)).eval ρ).get h₁)
          (a 0)).get h_app) (List.ofFn (a ∘ Fin.succ))).get h_fold' := by
      refine Part.get_eq_of_mem ?_ hcons
      simp only [abstractFin_succ, List.ofFn_succ, foldlApp_cons, Part.mem_bind_iff]
      exact ⟨_, Part.get_mem h_app, Part.get_mem h_fold'⟩
    rw [heq]
    exact h_le'.trans h_le

end

/-- Multivariable combinatory completeness for any `LaxCombinatoryPoset P`
(`{combcompleteness}`). -/
theorem combinatory_completeness {P : Type u} {V : Type v} [LaxCombinatoryPoset P]
    {n : ℕ} (xs : Fin n → V) (hxs : Function.Injective xs) (y : V) (hy : ∀ i, xs i ≠ y)
    (t : PCATerm P V) (ht : t.freeVars ⊆ Set.range xs ∪ {y}) :
    ∃ f : P, (∀ a : Fin n → P, (foldlApp f (List.ofFn a)).Dom) ∧
      (∀ (a : Fin n → P) (b : P) (ρ : V → P), (∀ i, ρ (xs i) = a i) → ρ y = b →
        ∀ (hfold : (foldlApp f (List.ofFn a)).Dom) (ht_dom : (t.eval ρ).Dom),
          ∃ happ : (PartialApplicativePoset.app ((foldlApp f (List.ofFn a)).get hfold) b).Dom,
            (PartialApplicativePoset.app ((foldlApp f (List.ofFn a)).get hfold) b).get happ ≤
              (t.eval ρ).get ht_dom) ∧ (t.constSet ⊆ filter → f ∈ filter) := by
  classical
  let ρ₀ : V → P := fun _ ↦ kComb
  let s := abstract y t
  have hs : ∀ ρ', (s.eval ρ').Dom := eval_abstract_dom y t
  let termF := abstractFin xs s
  have hterm_dom : (termF.eval ρ₀).Dom := (abstractFin_foldlApp xs (fun _ ↦ kComb) s hs ρ₀).1
  let f : P := (termF.eval ρ₀).get hterm_dom
  refine ⟨f, fun a ↦ (abstractFin_foldlApp xs a s hs ρ₀).2.1, ?_, ?_⟩
  · intro a b ρ hρx hρy hfold ht_dom
    let ρ₁ := envFin xs a ρ₀
    obtain ⟨_, _, hle_u⟩ := abstractFin_foldlApp xs a s hs ρ₀
    have heq_t : t.eval (Function.update ρ₁ y b) = t.eval ρ := by
      refine PCATerm.eval_congr t fun v hv ↦ ?_
      rcases ht hv with ⟨i, rfl⟩ | rfl
      · dsimp only [ρ₁]; rw [Function.update_of_ne (hy i), envFin_apply xs hxs a ρ₀ i, hρx i]
      · simp [hρy]
    have ht_dom₁ : (t.eval (Function.update ρ₁ y b)).Dom := by rwa [heq_t]
    have h_abs := eval_abstract_app_dom y t ρ₁ b ht_dom₁
    refine ⟨app_dom_mono hle_u le_rfl h_abs, (app_get_le hle_u (le_refl b) h_abs).trans
      ((eval_abstract_app_le y t ρ₁ b ht_dom₁).trans
        (le_of_eq (Part.get_eq_get_of_eq _ _ heq_t)))⟩
  · intro hc; refine PCATerm.eval_mem_filter isFilter ρ₀ termF ?_ ?_ hterm_dom
    · intro c hc'
      rcases constSet_abstractFin xs s hc' with h | h
      · rcases constSet_abstract y t h with h' | h'
        · exact hc h'
        · rcases h' with rfl | rfl | rfl <;> simp [iComb_mem, kComb_mem, sComb_mem]
      · rcases h with rfl | rfl | rfl <;> simp [iComb_mem, kComb_mem, sComb_mem]
    · intro v hv; exfalso
      have hv₁ := freeVars_abstractFin xs s hv; have hv₂ := freeVars_abstract y t hv₁.1
      simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hv₂
      rcases ht hv₂.1 with ⟨i, rfl⟩ | rfl
      · exact hv₁.2 ⟨i, rfl⟩
      · exact hv₂.2 rfl

end TermsAndCompleteness

end LaxCombinatoryPoset

end LaxCombinatoryPosets

section LaxAlgebras

open PartialApplicativePoset LaxCombinatoryPoset

/-- Separator of lower sets on a `LaxCombinatoryPoset P` intersecting
`LaxCombinatoryPoset.filter`. -/
def laxDownSetSep (P : Type u) [LaxCombinatoryPoset P] : Set (LowerSet P) :=
  { X : LowerSet P | ∃ x ∈ X, x ∈ (LaxCombinatoryPoset.filter : Set P) }

/-- Membership characterization for `laxDownSetSep`. -/
@[simp, grind =]
theorem mem_laxDownSetSep_iff {P : Type u} [LaxCombinatoryPoset P] {X : LowerSet P} :
    X ∈ laxDownSetSep P ↔ ∃ x ∈ X, x ∈ (LaxCombinatoryPoset.filter : Set P) := Iff.rfl

/-- Implicative structure on `LowerSet P` for any total `PartialApplicativePoset P`
(`{impalgfromtcas}`). -/
@[expose] def laxDownSetImplicativeStructure (P : Type u) [PartialApplicativePoset P]
    (htot : PartialApplicativePoset.IsTotal P) : ImplicativeStructure.{u} where
  toArrowStructure := pcaArrowStructure P
  himp_sInf' X B := by
    rw [← ArrowStructure.sInf_def (pcaArrowStructure P) B,
      ← ArrowStructure.sInf_def (pcaArrowStructure P)]
    exact pcaDownSetHimp_sInf htot X B

private lemma pcaArrowStructure_aComb_eq (P : Type u) [PartialApplicativePoset P] :
    @id (LowerSet P) (pcaArrowStructure P).aComb =
      ⨅ X' : LowerSet P,
        ⨅ B' : {B : Set (LowerSet P) // ∀ b ∈ B, ∃ Y Z : LowerSet P, pcaDownSetHimp Y Z = b},
          pcaDownSetHimp (InfSet.sInf ((pcaDownSetHimp X') '' B'.1))
            (pcaDownSetHimp X' (InfSet.sInf B'.1)) := by
  change (pcaArrowStructure P).aComb = _
  rw [ArrowStructure.aComb_def]
  refine (pcaArrowStructure_iInf (P := P) _).trans ?_; congr 1; funext X'
  refine (pcaArrowStructure_iInf (P := P) _).trans ?_; congr 1; funext ⟨B', _⟩
  let X'' : LowerSet P := X'; let B'' : Set (LowerSet P) := B'
  have hs₁ : (pcaArrowStructure P).sInf ((pcaArrowStructure P).himp X' '' B') =
      InfSet.sInf ((pcaDownSetHimp X'') '' B'') :=
    pcaArrowStructure_sInf ((pcaDownSetHimp X'') '' B'')
  have hs₂ : (pcaArrowStructure P).sInf B' = InfSet.sInf B'' := pcaArrowStructure_sInf B''
  change pcaDownSetHimp ((pcaArrowStructure P).sInf ((pcaArrowStructure P).himp X' '' B'))
      (pcaDownSetHimp X'' ((pcaArrowStructure P).sInf B')) = _
  rw [hs₁, hs₂]

private lemma lax_kComb_mem_pcaArrowStructure_kComb (P : Type u) [LaxCombinatoryPoset P] :
    (LaxCombinatoryPoset.kComb : P) ∈ @id (LowerSet P) (pcaArrowStructure P).kComb := by
  have hk : @id (LowerSet P) (pcaArrowStructure P).kComb =
      ⨅ X : LowerSet P, ⨅ Y : LowerSet P, pcaDownSetHimp X (pcaDownSetHimp Y X) := by
    change (pcaArrowStructure P).kComb = _; rw [ArrowStructure.kComb_def]
    exact (pcaArrowStructure_iInf (P := P) _).trans
      (by congr 1; funext X; exact pcaArrowStructure_iInf (P := P) _)
  rw [hk]; simp only [LowerSet.mem_iInf_iff, mem_pcaDownSetHimp_iff]
  intro X Y x hx
  exact ⟨LaxCombinatoryPoset.kComb_dom₁ x, fun y _ ↦
    ⟨LaxCombinatoryPoset.kComb_dom₂ x y, X.lower' (LaxCombinatoryPoset.kComb_app_le x y) hx⟩⟩

private lemma lax_sComb_mem_pcaArrowStructure_sComb (P : Type u) [LaxCombinatoryPoset P] :
    (LaxCombinatoryPoset.sComb : P) ∈ @id (LowerSet P) (pcaArrowStructure P).sComb := by
  have hs : @id (LowerSet P) (pcaArrowStructure P).sComb =
      ⨅ X : LowerSet P, ⨅ Y : LowerSet P, ⨅ Z : LowerSet P,
        pcaDownSetHimp (pcaDownSetHimp X (pcaDownSetHimp Y Z))
          (pcaDownSetHimp (pcaDownSetHimp X Y) (pcaDownSetHimp X Z)) := by
    change (pcaArrowStructure P).sComb = _; rw [ArrowStructure.sComb_def]
    exact (pcaArrowStructure_iInf (P := P) _).trans (by
      congr 1; funext X; exact (pcaArrowStructure_iInf (P := P) _).trans
        (by congr 1; funext Y; exact pcaArrowStructure_iInf (P := P) _))
  rw [hs]; simp only [LowerSet.mem_iInf_iff, mem_pcaDownSetHimp_iff]
  intro X Y Z a ha
  refine ⟨LaxCombinatoryPoset.sComb_dom₁ a, fun b hb ↦
    ⟨LaxCombinatoryPoset.sComb_dom₂ a b, fun c hc ↦ ?_⟩⟩
  obtain ⟨hac, hac_mem⟩ := ha c hc; obtain ⟨hbc, hbc_mem⟩ := hb c hc
  obtain ⟨habc, habc_mem⟩ := hac_mem _ hbc_mem
  exact ⟨LaxCombinatoryPoset.sComb_app_dom hac hbc habc,
    Z.lower' (LaxCombinatoryPoset.sComb_app_le hac hbc habc) habc_mem⟩

/-- `laxDownSetSep P` is a separator on `pcaArrowStructure P` for every `LaxCombinatoryPoset P`
(`{arrowalgfrompcas}`). -/
theorem isSeparator_laxDownSetSep (P : Type u) [LaxCombinatoryPoset P] :
    (pcaArrowStructure P).IsSeparator (laxDownSetSep P) := by
  refine (ArrowStructure.isSeparator_iff (pcaArrowStructure P)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hle
    let X' : LowerSet P := X; let Y' : LowerSet P := Y
    have hle' : X' ≤ Y' := (pcaArrowStructure_le_iff (P := P)).mp hle
    obtain ⟨x, hxX, hxf⟩ := hX; exact ⟨x, hle' (show x ∈ X' from hxX), hxf⟩
  · intro X Y hXY hX
    let X' : LowerSet P := X; let Y' : LowerSet P := Y
    obtain ⟨z, hzXY, hzf⟩ := hXY; obtain ⟨x, hxX, hxf⟩ := hX
    obtain ⟨hd, hy⟩ := mem_pcaDownSetHimp_iff.mp (show z ∈ pcaDownSetHimp X' Y' from hzXY)
      x (show x ∈ X' from hxX)
    exact ⟨(app z x).get hd, hy, LaxCombinatoryPoset.isFilter.app_mem hd hzf hxf⟩
  · exact ⟨LaxCombinatoryPoset.kComb, lax_kComb_mem_pcaArrowStructure_kComb P,
      LaxCombinatoryPoset.kComb_mem⟩
  · exact ⟨LaxCombinatoryPoset.sComb, lax_sComb_mem_pcaArrowStructure_sComb P,
      LaxCombinatoryPoset.sComb_mem⟩
  · obtain ⟨f, hff, hdom₂, hspec⟩ := exists_tripleApp_combinator_lax P
    refine ⟨f, ?_, hff⟩
    change f ∈ @id (LowerSet P) (pcaArrowStructure P).aComb
    rw [pcaArrowStructure_aComb_eq]; simp only [LowerSet.mem_iInf_iff, mem_pcaDownSetHimp_iff]
    intro X ⟨B, hB⟩ s hs
    refine ⟨(hdom₂ s LaxCombinatoryPoset.kComb).1, fun x hx ↦ ⟨(hdom₂ s x).2, ?_⟩⟩
    rw [LowerSet.mem_sInf_iff]; intro b hb; obtain ⟨Y, Z, rfl⟩ := hB b hb
    rw [LowerSet.mem_sInf_iff] at hs
    obtain ⟨hsx, hsx_mem⟩ := mem_pcaDownSetHimp_iff.mp (hs _ ⟨_, hb, rfl⟩) x hx
    rw [mem_pcaDownSetHimp_iff] at hsx_mem ⊢; intro y hy
    obtain ⟨hsxy, hz⟩ := hsx_mem y hy; obtain ⟨_, _, happ, hle⟩ := hspec s x y hsx hsxy
    exact ⟨happ, Z.lower' hle hz⟩

/-- Arrow algebra on `LowerSet P` over any `LaxCombinatoryPoset P` (`{arrowalgfrompcas}`). -/
@[expose] def laxDownSetArrowAlgebra (P : Type u) [LaxCombinatoryPoset P] : ArrowAlgebra.{u} where
  toArrowStructure := pcaArrowStructure P
  sep := laxDownSetSep P
  isSeparator' := isSeparator_laxDownSetSep P

/-- `laxDownSetSep P` is an implicative separator when `P` is a total `LaxCombinatoryPoset`
(`{impalgfromtcas}`). -/
theorem isImplicativeSeparator_laxDownSetSep (P : Type u) [LaxCombinatoryPoset P]
    (htot : PartialApplicativePoset.IsTotal P) :
    (laxDownSetImplicativeStructure P htot).IsImplicativeSeparator (laxDownSetSep P) := by
  have hs :=
    (ArrowStructure.isSeparator_iff (pcaArrowStructure P)).mp (isSeparator_laxDownSetSep P)
  exact (ImplicativeStructure.isImplicativeSeparator_iff
    (laxDownSetImplicativeStructure P htot)).mpr ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-- Implicative algebra on `LowerSet P` induced by any total `LaxCombinatoryPoset P`
(`{impalgfromtcas}`). -/
@[expose] def laxDownSetImplicativeAlgebra (P : Type u) [LaxCombinatoryPoset P]
    (htot : PartialApplicativePoset.IsTotal P) : ImplicativeAlgebra.{u} where
  toImplicativeStructure := laxDownSetImplicativeStructure P htot
  sep := laxDownSetSep P
  isImplicativeSeparator' := isImplicativeSeparator_laxDownSetSep P htot

/-- Separator of PERs over a `LaxCombinatoryPoset P` containing a pair of filter elements
(`{PERsasanarrowalgebra}`). -/
def laxPERSep (P : Type u) [LaxCombinatoryPoset P] : Set (PER P) :=
  { R : PER P | ∃ x y : P, x ∈ (LaxCombinatoryPoset.filter : Set P) ∧
    y ∈ (LaxCombinatoryPoset.filter : Set P) ∧ (x, y) ∈ R }

/-- Membership characterization for `laxPERSep`. -/
@[simp, grind =]
theorem mem_laxPERSep_iff {P : Type u} [LaxCombinatoryPoset P] {R : PER P} :
    R ∈ laxPERSep P ↔ ∃ x y : P, x ∈ (LaxCombinatoryPoset.filter : Set P) ∧
      y ∈ (LaxCombinatoryPoset.filter : Set P) ∧ (x, y) ∈ R := Iff.rfl

private theorem mem_laxPERSep_iff_diag {P : Type u} [LaxCombinatoryPoset P] {R : PER P} :
    R ∈ laxPERSep P ↔ ∃ x : P, x ∈ (LaxCombinatoryPoset.filter : Set P) ∧ (x, x) ∈ R :=
  ⟨fun ⟨x, _, hxf, _, hxy⟩ ↦ ⟨x, hxf, R.trans hxy (R.symm hxy)⟩,
    fun ⟨x, hxf, hxx⟩ ↦ ⟨x, x, hxf, hxf, hxx⟩⟩

private lemma perArrowStructure_aComb_eq (P : Type u) [PartialApplicativePoset P] :
    @id (PER P) (perArrowStructure P).aComb =
      ⨅ X' : PER P,
        ⨅ B' : {B : Set (PER P) // ∀ b ∈ B, ∃ Y Z : PER P, perHimp Y Z = b},
          perHimp (InfSet.sInf ((perHimp X') '' B'.1)) (perHimp X' (InfSet.sInf B'.1)) := by
  change (perArrowStructure P).aComb = _
  rw [ArrowStructure.aComb_def]
  refine (perArrowStructure_iInf (P := P) _).trans ?_; congr 1; funext X'
  refine (perArrowStructure_iInf (P := P) _).trans ?_; congr 1; funext ⟨B', _⟩
  let X'' : PER P := X'; let B'' : Set (PER P) := B'
  have hs₁ : (perArrowStructure P).sInf ((perArrowStructure P).himp X' '' B') =
      InfSet.sInf ((perHimp X'') '' B'') :=
    perArrowStructure_sInf ((perHimp X'') '' B'')
  have hs₂ : (perArrowStructure P).sInf B' = InfSet.sInf B'' := perArrowStructure_sInf B''
  change perHimp ((perArrowStructure P).sInf ((perArrowStructure P).himp X' '' B'))
      (perHimp X'' ((perArrowStructure P).sInf B')) = _
  rw [hs₁, hs₂]

private lemma lax_kComb_diag_mem_perArrowStructure_kComb (P : Type u) [LaxCombinatoryPoset P] :
    (LaxCombinatoryPoset.kComb, LaxCombinatoryPoset.kComb) ∈
      @id (PER P) (perArrowStructure P).kComb := by
  have hk : @id (PER P) (perArrowStructure P).kComb =
      ⨅ R : PER P, ⨅ S : PER P, perHimp R (perHimp S R) := by
    change (perArrowStructure P).kComb = _; rw [ArrowStructure.kComb_def]
    exact (perArrowStructure_iInf (P := P) _).trans
      (by congr 1; funext R; exact perArrowStructure_iInf (P := P) _)
  rw [hk]; simp only [PER.mem_iInf_iff, mem_perHimp_iff]
  intro R S y y' hy
  exact ⟨LaxCombinatoryPoset.kComb_dom₁ y, LaxCombinatoryPoset.kComb_dom₁ y', fun z z' _ ↦
    ⟨LaxCombinatoryPoset.kComb_dom₂ y z, LaxCombinatoryPoset.kComb_dom₂ y' z',
      R.mem_of_le (LaxCombinatoryPoset.kComb_app_le y z)
        (LaxCombinatoryPoset.kComb_app_le y' z') hy⟩⟩

private lemma lax_sComb_diag_mem_perArrowStructure_sComb (P : Type u) [LaxCombinatoryPoset P] :
    (LaxCombinatoryPoset.sComb, LaxCombinatoryPoset.sComb) ∈
      @id (PER P) (perArrowStructure P).sComb := by
  have hs : @id (PER P) (perArrowStructure P).sComb =
      ⨅ R : PER P, ⨅ S : PER P, ⨅ T : PER P,
        perHimp (perHimp R (perHimp S T)) (perHimp (perHimp R S) (perHimp R T)) := by
    change (perArrowStructure P).sComb = _; rw [ArrowStructure.sComb_def]
    exact (perArrowStructure_iInf (P := P) _).trans (by
      congr 1; funext R; exact (perArrowStructure_iInf (P := P) _).trans
        (by congr 1; funext S; exact perArrowStructure_iInf (P := P) _))
  rw [hs]; simp only [PER.mem_iInf_iff, mem_perHimp_iff]
  intro R S T a a' ha
  refine ⟨LaxCombinatoryPoset.sComb_dom₁ a, LaxCombinatoryPoset.sComb_dom₁ a', fun b b' hb ↦
    ⟨LaxCombinatoryPoset.sComb_dom₂ a b, LaxCombinatoryPoset.sComb_dom₂ a' b', fun c c' hc ↦ ?_⟩⟩
  obtain ⟨hac, hac', hac_mem⟩ := ha c c' hc; obtain ⟨hbc, hbc', hbc_mem⟩ := hb c c' hc
  obtain ⟨habc, habc', hT⟩ := hac_mem _ _ hbc_mem
  exact ⟨LaxCombinatoryPoset.sComb_app_dom hac hbc habc,
    LaxCombinatoryPoset.sComb_app_dom hac' hbc' habc',
    T.mem_of_le (LaxCombinatoryPoset.sComb_app_le hac hbc habc)
      (LaxCombinatoryPoset.sComb_app_le hac' hbc' habc') hT⟩

/-- `laxPERSep P` is a separator on `perArrowStructure P` for every `LaxCombinatoryPoset P`
(`{PERsasanarrowalgebra}`). -/
theorem isSeparator_laxPERSep (P : Type u) [LaxCombinatoryPoset P] :
    (perArrowStructure P).IsSeparator (laxPERSep P) := by
  refine (ArrowStructure.isSeparator_iff (perArrowStructure P)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S hR hle
    let R' : PER P := R; let S' : PER P := S
    have hle' : R' ≤ S' := (perArrowStructure_le_iff (P := P)).mp hle
    obtain ⟨x, y, hxf, hyf, hxy⟩ := hR; exact ⟨x, y, hxf, hyf, hle' (show (x, y) ∈ R' from hxy)⟩
  · intro R S hRS hR
    let R' : PER P := R; let S' : PER P := S
    obtain ⟨x, x', hxf, hx'f, hxx'⟩ := hRS; obtain ⟨y, y', hyf, hy'f, hyy'⟩ := hR
    obtain ⟨h₁, h₂, hS⟩ := mem_perHimp_iff.mp (show (x, x') ∈ perHimp R' S' from hxx')
      y y' (show (y, y') ∈ R' from hyy')
    exact ⟨(app x y).get h₁, (app x' y').get h₂,
      LaxCombinatoryPoset.isFilter.app_mem h₁ hxf hyf,
      LaxCombinatoryPoset.isFilter.app_mem h₂ hx'f hy'f, hS⟩
  · exact mem_laxPERSep_iff_diag.mpr ⟨LaxCombinatoryPoset.kComb,
      LaxCombinatoryPoset.kComb_mem, lax_kComb_diag_mem_perArrowStructure_kComb P⟩
  · exact mem_laxPERSep_iff_diag.mpr ⟨LaxCombinatoryPoset.sComb,
      LaxCombinatoryPoset.sComb_mem, lax_sComb_diag_mem_perArrowStructure_sComb P⟩
  · obtain ⟨f, hff, hdom₂, hspec⟩ := exists_tripleApp_combinator_lax P
    refine mem_laxPERSep_iff_diag.mpr ⟨f, hff, ?_⟩
    change (f, f) ∈ @id (PER P) (perArrowStructure P).aComb
    rw [perArrowStructure_aComb_eq]; simp only [PER.mem_iInf_iff, mem_perHimp_iff]
    intro X ⟨B, hB⟩ s s' hs
    refine ⟨(hdom₂ s LaxCombinatoryPoset.kComb).1, (hdom₂ s' LaxCombinatoryPoset.kComb).1,
      fun x x' hx ↦ ⟨(hdom₂ s x).2, (hdom₂ s' x').2, ?_⟩⟩
    rw [PER.mem_sInf_iff]; intro b hb; obtain ⟨Y, Z, rfl⟩ := hB b hb
    rw [PER.mem_sInf_iff] at hs
    obtain ⟨hsx, hs'x', hsx_mem⟩ := mem_perHimp_iff.mp (hs _ ⟨_, hb, rfl⟩) x x' hx
    rw [mem_perHimp_iff] at hsx_mem ⊢; intro y y' hy
    obtain ⟨hsxy, hs'x'y', hZ⟩ := hsx_mem y y' hy
    obtain ⟨_, _, happ, hle⟩ := hspec s x y hsx hsxy
    obtain ⟨_, _, happ', hle'⟩ := hspec s' x' y' hs'x' hs'x'y'
    exact ⟨happ, happ', Z.mem_of_le hle hle' hZ⟩

/-- Arrow algebra on `PER P` over any `LaxCombinatoryPoset P` (`{PERsasanarrowalgebra}`). -/
@[expose] def laxPERArrowAlgebra (P : Type u) [LaxCombinatoryPoset P] : ArrowAlgebra.{u} where
  toArrowStructure := perArrowStructure P
  sep := laxPERSep P
  isSeparator' := isSeparator_laxPERSep P

end LaxAlgebras

/-! ### Section 2: Strong Arrow Algebras as Total `LaxCombinatoryPoset`s (`{arrowalgebratca}`) -/

section StrongArrowAlgebraLaxTCA

/-- Canonical total `PartialApplicativePoset` on `A.carrier` equipped with intrinsic application
`A.app` (explicit definition rather than an `instance`, avoiding diamonds with
`A.completeLattice`). -/
@[expose, instance_reducible]
def ArrowStructure.totalApplicativePoset (A : ArrowStructure.{u}) :
    PartialApplicativePoset A.carrier where
  toPartialOrder := A.completeLattice.toPartialOrder
  app a b := Part.some (A.app a b)
  app_dom_mono := fun _ _ _ ↦ trivial
  app_get_le ha hb _ :=
    (A.le_def _ _).mp (A.app_mono ((A.le_def _ _).mpr ha) ((A.le_def _ _).mpr hb))

/-- Ordering in `A.totalApplicativePoset` coincides with `A.le`. -/
@[simp]
theorem ArrowStructure.totalApplicativePoset_le_iff (A : ArrowStructure.{u})
    {a b : A.carrier} :
    @LE.le A.carrier A.totalApplicativePoset.toPartialOrder.toLE a b ↔ A.le a b := by
  rw [A.le_def]

/-- Application in `A.totalApplicativePoset` is `Part.some (A.app a b)`. -/
@[simp]
theorem ArrowStructure.totalApplicativePoset_app (A : ArrowStructure.{u}) (a b : A.carrier) :
    @PartialApplicativePoset.app A.carrier A.totalApplicativePoset a b =
      Part.some (A.app a b) := by
  rfl

/-- `A.totalApplicativePoset` is total (`{arrowalgebratca}`). -/
theorem ArrowStructure.totalApplicativePoset_isTotal (A : ArrowStructure.{u}) :
    @PartialApplicativePoset.IsTotal A.carrier A.totalApplicativePoset :=
  (@PartialApplicativePoset.isTotal_iff A.carrier A.totalApplicativePoset).mpr fun _ _ ↦ trivial

/-- Every strong arrow algebra induces a total `LaxCombinatoryPoset` on `A.carrier` with filter
`A.sep` and combinators `A.kCombTCA`, `A.sCombTCA` (`{arrowalgebratca}`). -/
@[expose, instance_reducible]
def ArrowAlgebra.IsStrong.toLaxCombinatoryPoset (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) : LaxCombinatoryPoset A.carrier where
  toPartialApplicativePoset := A.toArrowStructure.totalApplicativePoset
  filter := A.sep
  isFilter := (@PartialApplicativePoset.isApplicativeFilter_iff A.carrier
    A.toArrowStructure.totalApplicativePoset A.sep).mpr
    ⟨fun _ ha hb ↦ hstrong.app_mem ha hb, fun hab ha ↦ A.mem_sep_of_le ha ((A.le_def _ _).mpr hab)⟩
  kComb := A.kCombTCA
  sComb := A.sCombTCA
  kComb_mem := A.kCombTCA_mem
  sComb_mem := hstrong.sCombTCA_mem
  kComb_dom₁ _ := trivial
  kComb_dom₂ _ _ := trivial
  kComb_app_le a b := (A.le_def _ _).mp (A.app_app_kCombTCA_le a b)
  sComb_dom₁ _ := trivial
  sComb_dom₂ _ _ := trivial
  sComb_app_dom _ _ _ := trivial
  sComb_app_le _ _ _ := (A.le_def _ _).mp (A.app_app_app_sCombTCA_le _ _ _)

/-- Underlying `PartialApplicativePoset` of `toLaxCombinatoryPoset` is
`A.toArrowStructure.totalApplicativePoset`. -/
@[simp]
theorem ArrowAlgebra.IsStrong.toLaxCombinatoryPoset_toPartialApplicativePoset
    (A : ArrowAlgebra.{u}) (hstrong : A.IsStrong) :
    (ArrowAlgebra.IsStrong.toLaxCombinatoryPoset A hstrong).toPartialApplicativePoset =
      A.toArrowStructure.totalApplicativePoset := by
  rfl

/-- Distinguished filter of `toLaxCombinatoryPoset` coincides with `A.sep`. -/
@[simp]
theorem ArrowAlgebra.IsStrong.toLaxCombinatoryPoset_filter (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) :
    (ArrowAlgebra.IsStrong.toLaxCombinatoryPoset A hstrong).filter = A.sep := by
  rfl

/-- Combinator `kComb` of `toLaxCombinatoryPoset` is `A.kCombTCA`. -/
@[simp]
theorem ArrowAlgebra.IsStrong.toLaxCombinatoryPoset_kComb (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) :
    (ArrowAlgebra.IsStrong.toLaxCombinatoryPoset A hstrong).kComb = A.kCombTCA := by
  rfl

/-- Combinator `sComb` of `toLaxCombinatoryPoset` is `A.sCombTCA`. -/
@[simp]
theorem ArrowAlgebra.IsStrong.toLaxCombinatoryPoset_sComb (A : ArrowAlgebra.{u})
    (hstrong : A.IsStrong) :
    (ArrowAlgebra.IsStrong.toLaxCombinatoryPoset A hstrong).sComb = A.sCombTCA := by
  rfl

/-- Non-vacuity witness: `(ImplicativeAlgebra.ofFrameTop Prop).toArrowAlgebra` yields a nontrivial
strong arrow algebra whose induced `LaxCombinatoryPoset` is total. -/
theorem exists_nontrivial_strong_arrowAlgebra_laxTCA :
    ∃ (A : ArrowAlgebra.{0}) (hstrong : A.IsStrong),
      Nontrivial A.carrier ∧
        @PartialApplicativePoset.IsTotal A.carrier
          (ArrowAlgebra.IsStrong.toLaxCombinatoryPoset A hstrong).toPartialApplicativePoset :=
  let A := (ImplicativeAlgebra.ofFrameTop Prop).toArrowAlgebra
  ⟨A, (ImplicativeAlgebra.ofFrameTop Prop).isStrong,
    show Nontrivial Prop from inferInstance, A.toArrowStructure.totalApplicativePoset_isTotal⟩

end StrongArrowAlgebraLaxTCA

end Papers.arxiv_2308_14096
