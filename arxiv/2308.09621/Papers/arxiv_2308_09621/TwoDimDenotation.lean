module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 Dmitry Filippov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09621.TwoDimSyntax
public import Papers.arxiv_2308_09621.TwoDimGroupoidTypeEqLaws

/-!
# Syntax-Directed Groupoid Denotation Relations for 2DTT

Defines the mutual syntax-directed denotation relations `DenCtx`, `DenTy`, `DenSub`, `DenSubEq`,
`DenTm`, and `DenTmEq` interpreting Church-style 2DTT raw syntax in the pure groupoid model `𝒢`,
proves their functional uniqueness (`denCtx_unique`..`denTmEq_unique`), and establishes denotation
lemmas for the derived syntactic combinators (`liftSub`, `subSingle`, `subEqSingle`, `wkEqSub`,
`arrTy`, `wkApp`, `coeU`, `coeUEq`, `uaRightInvTy`).
-/

open CategoryTheory

namespace Papers.arxiv_2308_09621

public section

private lemma eqToHom_rfl_conj_d {C : Type*} [Category C] {a b : C} (m : a ⟶ b) :
    m = eqToHom rfl ≫ m ≫ eqToHom rfl := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_left_heq_d {C : Type*} [Category C] {a b c : C}
    (h : a = b) (m : b ⟶ c) : HEq (eqToHom h ≫ m) m := by
  subst h; simp only [eqToHom_refl, Category.id_comp, heq_eq_eq]

private lemma depSection_obj_heq_d {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M : DepSection Γ A} {N : DepSection Γ B} (hMN : HEq M N) (x : Γ) :
    HEq (M.obj x) (N.obj x) := by
  subst hAB; cases hMN; rfl

private lemma depHomotopy_app_heq_d {Γ : Grpd.{1, 1}} {A B : Γ ⥤ Grpd.{1, 1}}
    (hAB : A = B) {M₁ M₂ : DepSection Γ A} {N₁ N₂ : DepSection Γ B}
    (h1 : HEq M₁ N₁) (h2 : HEq M₂ N₂) {α : DepHomotopy M₁ M₂} {β : DepHomotopy N₁ N₂}
    (hαβ : HEq α β) (x : Γ) : HEq (α.app x) (β.app x) := by
  subst hAB; cases h1; cases h2; cases hαβ; rfl

private lemma depSec_cast_heq_d {G : Grpd.{1, 1}} {P₁ P₂ : G ⥤ Grpd.{1, 1}} (h : P₁ = P₂)
    (s : DepSection G P₁) : HEq (h ▸ s : DepSection G P₂) s := by
  subst h; rfl

private lemma depHom_cast_src_heq_d {G : Grpd.{1, 1}} {P : G ⥤ Grpd.{1, 1}}
    {s₁ s₁' s₂ : DepSection G P} (h : s₁ = s₁') (α : DepHomotopy s₁ s₂) :
    HEq (h ▸ α : DepHomotopy s₁' s₂) α := by
  subst h; rfl

/-- `gExtSub (gWk Γ (θ ⋙ A) ⋙ θ) (gQ Γ (θ ⋙ A)) = gLiftSub A θ` in `𝒢`. -/
theorem gExtSub_wk_q_eq_gLiftSub {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) :
    gExtSub (gWk Γ (θ ⋙ A) ⋙ θ) (gQ Γ (θ ⋙ A)) = gLiftSub A θ :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_d _)

/-- `gExtSubEq (𝟙 (𝟭 Γ)) α' = gSubEqSingle α` when `α' ≍ α` in `𝒢`. -/
theorem gExtSubEq_id_eq_gSubEqSingle {Γ : Grpd.{1, 1}} {A : Γ ⥤ Grpd.{1, 1}}
    {a₁ a₂ : DepSection Γ A} (α : DepHomotopy a₁ a₂)
    (α' : DepHomotopy (gMap A (𝟙 (𝟭 Γ)) a₁) a₂) (hα' : HEq α' α) :
    gExtSubEq (𝟙 (𝟭 Γ)) α' = gSubEqSingle α := by
  ext x
  refine GrothendieckHom.ext rfl ?_
  have hαx : HEq (α'.app x) (α.app x) :=
    depHomotopy_app_heq_d rfl (heq_of_eq (gMap_refl A (𝟭 Γ) a₁)) HEq.rfl hα' x
  exact hαx.trans (eqToHom_left_heq_d _ (α.app x)).symm

/-- `gLiftSub A θ ⋙ gWk Δ A = gWk Γ (θ ⋙ A) ⋙ θ` in `𝒢`. -/
theorem gLiftSub_comp_gWk {Γ Δ : Grpd.{1, 1}} (A : Δ ⥤ Grpd.{1, 1}) (θ : Γ ⥤ Δ) :
    gLiftSub A θ ⋙ gWk Δ A = gWk Γ (θ ⋙ A) ⋙ θ :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) (fun _ _ _ ↦ eqToHom_rfl_conj_d _)

/-! ### Mutual Syntax-Directed Denotation Relations in `𝒢` -/

mutual

/-- Syntax-directed denotation of a raw 2DTT context `Γ` as a groupoid `G : Grpd.{1, 1}`. -/
inductive DenCtx : RawCtx → Grpd.{1, 1} → Prop
  | empty : DenCtx .empty gEmpty
  | ext {Γ G A P} : DenCtx Γ G → DenTy G A P → DenCtx (.ext Γ A) (gExt G P)

/-- Syntax-directed denotation of a raw 2DTT type `A` over `G` as a functor `P : G ⥤ Grpd`. -/
inductive DenTy : (G : Grpd.{1, 1}) → RawTy → (G ⥤ Grpd.{1, 1}) → Prop
  | substTy {G D Δ A θ P f} : DenCtx Δ D → DenTy D A P → DenSub G D θ f →
      DenTy G (.substTy Δ A θ) (f ⋙ P)
  | bool {G} : DenTy G .bool (gConst G gBool)
  | unit {G} : DenTy G .unit (gConst G gUnit)
  | pi {G A B P Q} : DenTy G A P → DenTy (gExt G P) B Q → DenTy G (.pi A B) (gPi P Q)
  | sigma {G A B P Q} : DenTy G A P → DenTy (gExt G P) B Q → DenTy G (.sigma A B) (gSigma P Q)
  | idTy {G A M N P sM sN} : DenTy G A P → DenTm G P M sM → DenTm G P N sN →
      DenTy G (.idTy A M N) (gIdTy P sM sN)
  | univ {G} : DenTy G .univ (gConst G gUnivGrpd)
  | el {G c sc} : DenTm G (gConst G gUnivGrpd) c sc → DenTy G (.el c) (gEl sc)

/-- Syntax-directed denotation of a raw 2DTT substitution `θ : G → D` as a functor `f : G ⥤ D`. -/
inductive DenSub : (G D : Grpd.{1, 1}) → RawSub → (G ⥤ D) → Prop
  | id {G Γ} : DenCtx Γ G → DenSub G G (.id Γ) (𝟭 G)
  | comp {G D X Δ θ₁ θ₂ f₁ f₂} : DenCtx Δ D → DenSub G D θ₁ f₁ → DenSub D X θ₂ f₂ →
      DenSub G X (.comp Δ θ₁ θ₂) (f₁ ⋙ f₂)
  | emp {G Γ} : DenCtx Γ G → DenSub G gEmpty (.emp Γ) (gEmp G)
  | ext {G D Δ A θ M P f s} : DenCtx Δ D → DenTy D A P → DenSub G D θ f →
      DenTm G (f ⋙ P) M s → DenSub G (gExt D P) (.ext Δ A θ M) (gExtSub f s)
  | wk {G Γ A P} : DenCtx Γ G → DenTy G A P → DenSub (gExt G P) G (.wk Γ A) (gWk G P)

/-- Syntax-directed denotation of a raw 2DTT substitution equivalence `δ` as a natural
transformation `η : f₁ ⟶ f₂`. -/
inductive DenSubEq : (G D : Grpd.{1, 1}) → RawSubEq → {f₁ f₂ : G ⥤ D} → (f₁ ⟶ f₂) → Prop
  | refl {G D θ f} : DenSub G D θ f → DenSubEq G D (.refl θ) (𝟙 f)
  | symm {G D δ f₁ f₂} {η : f₁ ⟶ f₂} : DenSubEq G D δ η →
      DenSubEq G D (.symm δ) (gSubEqSymm η)
  | trans {G D θ₂ δ₁ δ₂ f₁ f₂ f₃} {η₁ : f₁ ⟶ f₂} {η₂ : f₂ ⟶ f₃} :
      DenSub G D θ₂ f₂ → DenSubEq G D δ₁ η₁ → DenSubEq G D δ₂ η₂ →
      DenSubEq G D (.trans θ₂ δ₁ δ₂) (η₁ ≫ η₂)
  | compEq {G D X Δ δ₁ δ₂ f₁ f₂ g₁ g₂} {η₁ : f₁ ⟶ f₂} {η₂ : g₁ ⟶ g₂} :
      DenCtx Δ D → DenSubEq G D δ₁ η₁ → DenSubEq D X δ₂ η₂ →
      DenSubEq G X (.compEq Δ δ₁ δ₂) (η₁ ◫ η₂)
  | empEq {G Γ} : DenCtx Γ G → DenSubEq G gEmpty (.empEq Γ) (gEmpEq G)
  | extEq {G D Δ A M₁ M₂ δ α P f₁ f₂} {η : f₁ ⟶ f₂}
      {s₁ : DepSection G (f₁ ⋙ P)} {s₂ : DepSection G (f₂ ⋙ P)}
      {β : DepHomotopy (gMap P η s₁) s₂} :
      DenCtx Δ D → DenTy D A P → DenSubEq G D δ η →
      DenTm G (f₁ ⋙ P) M₁ s₁ → DenTm G (f₂ ⋙ P) M₂ s₂ →
      DenTmEq G (f₂ ⋙ P) α β →
      DenSubEq G (gExt D P) (.extEq Δ A M₁ M₂ δ α) (gExtSubEq η β)

/-- Syntax-directed denotation of a raw 2DTT term `M : P` over `G` as a `DepSection G P`. -/
inductive DenTm : (G : Grpd.{1, 1}) → (P : G ⥤ Grpd.{1, 1}) → RawTm → DepSection G P → Prop
  | substTm {G D Δ A M θ P f s} : DenCtx Δ D → DenTy D A P → DenSub G D θ f →
      DenTm D P M s → DenTm G (f ⋙ P) (.substTm Δ A M θ) (gSubstTm s f)
  | q {G Γ A P} : DenCtx Γ G → DenTy G A P → DenTm (gExt G P) (gWk G P ⋙ P) (.q Γ A) (gQ G P)
  | map {G D Δ A δ M P f₁ f₂} {η : f₁ ⟶ f₂} {s : DepSection G (f₁ ⋙ P)} :
      DenCtx Δ D → DenTy D A P → DenSubEq G D δ η → DenTm G (f₁ ⋙ P) M s →
      DenTm G (f₂ ⋙ P) (.map Δ A δ M) (gMap P η s)
  | true {G} : DenTm G (gConst G gBool) .true (gTrue G)
  | false {G} : DenTm G (gConst G gBool) .false (gFalse G)
  | boolInd {G C t f b P st sf sb} :
      DenTy (gExt G (gConst G gBool)) C P →
      DenTm G (gSubSingle (gTrue G) ⋙ P) t st →
      DenTm G (gSubSingle (gFalse G) ⋙ P) f sf →
      DenTm G (gConst G gBool) b sb →
      DenTm G (gSubSingle sb ⋙ P) (.boolInd C t f b) (gBoolInd P st sf sb)
  | tt {G} : DenTm G (gConst G gUnit) .tt (gTt G)
  | lam {G A B b P Q sb} :
      DenTy G A P → DenTy (gExt G P) B Q → DenTm (gExt G P) Q b sb →
      DenTm G (gPi P Q) (.lam A B b) (gLam sb)
  | app {G A B f a P Q sf sa} :
      DenTy G A P → DenTy (gExt G P) B Q → DenTm G (gPi P Q) f sf → DenTm G P a sa →
      DenTm G (gSubSingle sa ⋙ Q) (.app A B f a) (gApp sf sa)
  | pair {G A B a b P Q sa sb} :
      DenTy G A P → DenTy (gExt G P) B Q → DenTm G P a sa →
      DenTm G (gSubSingle sa ⋙ Q) b sb → DenTm G (gSigma P Q) (.pair A B a b) (gPair sa sb)
  | fst {G A B p P Q sp} :
      DenTy G A P → DenTy (gExt G P) B Q → DenTm G (gSigma P Q) p sp →
      DenTm G P (.fst A B p) (gFst sp)
  | snd {G A B p P Q sp} :
      DenTy G A P → DenTy (gExt G P) B Q → DenTm G (gSigma P Q) p sp →
      DenTm G (gSubSingle (gFst sp) ⋙ Q) (.snd A B p) (gSnd sp)
  | homIntro {G A M N α P s₁ s₂} {β : DepHomotopy s₁ s₂} :
      DenTy G A P → DenTm G P M s₁ → DenTm G P N s₂ → DenTmEq G P α β →
      DenTm G (gIdTy P s₁ s₂) (.homIntro A M N α) (gHomIntro β)
  | boolCode {G} : DenTm G (gConst G gUnivGrpd) .boolCode (gBoolCode G)
  | unitCode {G} : DenTm G (gConst G gUnivGrpd) .unitCode (gUnitCode G)

/-- Syntax-directed denotation of a raw 2DTT term equivalence `α` over `G, P` as a
`DepHomotopy s₁ s₂`. -/
inductive DenTmEq : (G : Grpd.{1, 1}) → (P : G ⥤ Grpd.{1, 1}) → RawTmEq →
    {s₁ s₂ : DepSection G P} → DepHomotopy s₁ s₂ → Prop
  | refl {G P M s} : DenTm G P M s → DenTmEq G P (.refl M) (gRefl s)
  | symm {G P α s₁ s₂} {β : DepHomotopy s₁ s₂} : DenTmEq G P α β →
      DenTmEq G P (.symm α) (gSymm β)
  | trans {G P M₂ α₁ α₂ s₁ s₂ s₃} {β₁ : DepHomotopy s₁ s₂} {β₂ : DepHomotopy s₂ s₃} :
      DenTm G P M₂ s₂ → DenTmEq G P α₁ β₁ → DenTmEq G P α₂ β₂ →
      DenTmEq G P (.trans M₂ α₁ α₂) (gTrans β₁ β₂)
  | substTmEq {G D Δ A M₁ M₂ α θ P f s₁ s₂} {β : DepHomotopy s₁ s₂} :
      DenCtx Δ D → DenTy D A P → DenSub G D θ f →
      DenTm D P M₁ s₁ → DenTm D P M₂ s₂ → DenTmEq D P α β →
      DenTmEq G (f ⋙ P) (.substTmEq Δ A M₁ M₂ α θ) (gSubstTmEq β f)
  | resp {G D Δ A M δ P f₁ f₂} {η : f₁ ⟶ f₂} {s : DepSection D P} :
      DenCtx Δ D → DenTy D A P → DenTm D P M s → DenSubEq G D δ η →
      DenTmEq G (f₂ ⋙ P) (.resp Δ A M δ) (gResp P s η)
  | mapEq {G D Δ A δ M₁ M₂ α P f₁ f₂} {η : f₁ ⟶ f₂}
      {s₁ s₂ : DepSection G (f₁ ⋙ P)} {β : DepHomotopy s₁ s₂} :
      DenCtx Δ D → DenTy D A P → DenSubEq G D δ η →
      DenTm G (f₁ ⋙ P) M₁ s₁ → DenTm G (f₁ ⋙ P) M₂ s₂ → DenTmEq G (f₁ ⋙ P) α β →
      DenTmEq G (f₂ ⋙ P) (.mapEq Δ A δ M₁ M₂ α) (gMapEq P η β)
  | qEq {G D Δ A δ P f₁ f₂} {η : f₁ ⟶ f₂} :
      DenCtx Δ D → DenTy D A P → DenSubEq G (gExt D P) δ η →
      DenTmEq G (f₂ ⋙ gWk D P ⋙ P) (.qEq Δ A δ) (gQEq η)
  | funext {G A B f₁ f₂ α P Q sf₁ sf₂} {β : DepHomotopy (gWkApp sf₁) (gWkApp sf₂)} :
      DenTy G A P → DenTy (gExt G P) B Q →
      DenTm G (gPi P Q) f₁ sf₁ → DenTm G (gPi P Q) f₂ sf₂ →
      DenTmEq (gExt G P) Q α β →
      DenTmEq G (gPi P Q) (.funext A B f₁ f₂ α) (gFunext β)
  | appEq {G A B f₁ f₂ a₁ a₂ α β P Q sf₁ sf₂ sa₁ sa₂}
      {hα : DepHomotopy sf₁ sf₂} {hβ : DepHomotopy sa₁ sa₂} :
      DenTy G A P → DenTy (gExt G P) B Q →
      DenTm G (gPi P Q) f₁ sf₁ → DenTm G (gPi P Q) f₂ sf₂ →
      DenTm G P a₁ sa₁ → DenTm G P a₂ sa₂ →
      DenTmEq G (gPi P Q) α hα → DenTmEq G P β hβ →
      DenTmEq G (gSubSingle sa₂ ⋙ Q) (.appEq A B f₁ f₂ a₁ a₂ α β) (gAppEq hα hβ)
  | pairEq {G A B a₁ a₂ b₁ b₂ α β P Q sa₁ sa₂ sb₁ sb₂}
      {hα : DepHomotopy sa₁ sa₂} {hβ : DepHomotopy (gMap Q (gSubEqSingle hα) sb₁) sb₂} :
      DenTy G A P → DenTy (gExt G P) B Q →
      DenTm G P a₁ sa₁ → DenTm G P a₂ sa₂ →
      DenTm G (gSubSingle sa₁ ⋙ Q) b₁ sb₁ → DenTm G (gSubSingle sa₂ ⋙ Q) b₂ sb₂ →
      DenTmEq G P α hα → DenTmEq G (gSubSingle sa₂ ⋙ Q) β hβ →
      DenTmEq G (gSigma P Q) (.pairEq A B a₁ a₂ b₁ b₂ α β) (gPairEq hα hβ)
  | fstEq {G A B p₁ p₂ α P Q sp₁ sp₂} {hα : DepHomotopy sp₁ sp₂} :
      DenTy G A P → DenTy (gExt G P) B Q →
      DenTm G (gSigma P Q) p₁ sp₁ → DenTm G (gSigma P Q) p₂ sp₂ →
      DenTmEq G (gSigma P Q) α hα →
      DenTmEq G P (.fstEq A B p₁ p₂ α) (gFstEq hα)
  | sndEq {G A B p₁ p₂ α P Q sp₁ sp₂} {hα : DepHomotopy sp₁ sp₂} :
      DenTy G A P → DenTy (gExt G P) B Q →
      DenTm G (gSigma P Q) p₁ sp₁ → DenTm G (gSigma P Q) p₂ sp₂ →
      DenTmEq G (gSigma P Q) α hα →
      DenTmEq G (gSubSingle (gFst sp₂) ⋙ Q) (.sndEq A B p₁ p₂ α) (gSndEq hα)
  | homElim {G A M N p P sM sN sp} :
      DenTy G A P → DenTm G P M sM → DenTm G P N sN →
      DenTm G (gIdTy P sM sN) p sp →
      DenTmEq G P (.homElim A M N p) (gHomElim sp)
  | ua {G a b f g fg gf sa sb}
      {sf : DepSection G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb))}
      {sg : DepSection G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa))}
      (ha : DenTm G (gConst G gUnivGrpd) a sa)
      (hb : DenTm G (gConst G gUnivGrpd) b sb)
      (hf : DenTm G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb)) f sf)
      (hg : DenTm G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa)) g sg)
      (hfg : ∀ (x : G) (v : (sb.obj x).carrier),
        ((sf.obj x).obj (Discrete.mk (ULift.up
          (((sg.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v)
      (hgf : ∀ (x : G) (u : (sa.obj x).carrier),
        ((sg.obj x).obj (Discrete.mk (ULift.up
          (((sf.obj x).obj (Discrete.mk (ULift.up u))).as.down)))).as.down = u) :
      DenTmEq G (gConst G gUnivGrpd) (.ua a b f g fg gf) (gUa sf sg hfg hgf)

end

private lemma denTm_cast_ty_d {G : Grpd.{1, 1}} {P₁ P₂ : G ⥤ Grpd.{1, 1}} {M : RawTm}
    (h : P₁ = P₂) {s : DepSection G P₁} (hd : DenTm G P₁ M s) :
    DenTm G P₂ M (h ▸ s) := by
  subst h; exact hd

private lemma denTmEq_cast_src_d {G : Grpd.{1, 1}} {P : G ⥤ Grpd.{1, 1}} {α : RawTmEq}
    {s₁ s₁' s₂ : DepSection G P} (h : s₁ = s₁') {β : DepHomotopy s₁ s₂}
    (hd : DenTmEq G P α β) : DenTmEq G P α (h ▸ β : DepHomotopy s₁' s₂) := by
  subst h; exact hd

/-! ### Functional Uniqueness of the 6 Denotation Relations -/

mutual

/-- Functional uniqueness of `DenCtx`. -/
theorem denCtx_unique {Γ : RawCtx} {G₁ G₂ : Grpd.{1, 1}}
    (h₁ : DenCtx Γ G₁) (h₂ : DenCtx Γ G₂) : G₁ = G₂ := by
  cases h₁ with
  | empty => cases h₂; rfl
  | ext hG₁ hA₁ =>
    cases h₂ with
    | ext hG₂ hA₂ =>
      have hG := denCtx_unique hG₁ hG₂; subst hG
      rw [eq_of_heq (denTy_unique_heq rfl hA₁ hA₂)]

private theorem denTy_unique_heq {G₁ G₂ : Grpd.{1, 1}} {A : RawTy}
    {P₁ : G₁ ⥤ Grpd.{1, 1}} {P₂ : G₂ ⥤ Grpd.{1, 1}}
    (hG : G₁ = G₂) (h₁ : DenTy G₁ A P₁) (h₂ : DenTy G₂ A P₂) : HEq P₁ P₂ := by
  cases h₁ with
  | substTy hD₁ hA₁ hθ₁ =>
    cases h₂ with
    | substTy hD₂ hA₂ hθ₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hθ := eq_of_heq (denSub_unique_heq rfl rfl hθ₁ hθ₂); subst hθ; exact HEq.rfl
  | bool => cases h₂; subst hG; exact HEq.rfl
  | unit => cases h₂; subst hG; exact HEq.rfl
  | pi hA₁ hB₁ =>
    cases h₂ with
    | pi hA₂ hB₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB; exact HEq.rfl
  | sigma hA₁ hB₁ =>
    cases h₂ with
    | sigma hA₂ hB₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB; exact HEq.rfl
  | idTy hA₁ hM₁ hN₁ =>
    cases h₂ with
    | idTy hA₂ hM₂ hN₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM
      have hN := eq_of_heq (denTm_unique_heq rfl hN₁ hN₂).2; subst hN; exact HEq.rfl
  | univ => cases h₂; subst hG; exact HEq.rfl
  | el hc₁ =>
    cases h₂ with
    | el hc₂ =>
      subst hG
      have hc := eq_of_heq (denTm_unique_heq rfl hc₁ hc₂).2; subst hc; exact HEq.rfl

private theorem denSub_unique_heq {G₁ G₂ D₁ D₂ : Grpd.{1, 1}} {θ : RawSub}
    {f₁ : G₁ ⥤ D₁} {f₂ : G₂ ⥤ D₂}
    (hG : G₁ = G₂) (hD : D₁ = D₂) (h₁ : DenSub G₁ D₁ θ f₁) (h₂ : DenSub G₂ D₂ θ f₂) :
    HEq f₁ f₂ := by
  cases h₁ with
  | id hG₁ =>
    cases h₂ with
    | id hG₂ =>
      have h := denCtx_unique hG₁ hG₂; subst h; exact HEq.rfl
  | comp hD₁ h1₁ h2₁ =>
    cases h₂ with
    | comp hD₂ h1₂ h2₂ =>
      have hDm := denCtx_unique hD₁ hD₂; subst hDm; subst hG; subst hD
      have h1 := eq_of_heq (denSub_unique_heq rfl rfl h1₁ h1₂); subst h1
      have h2 := eq_of_heq (denSub_unique_heq rfl rfl h2₁ h2₂); subst h2; exact HEq.rfl
  | emp hG₁ =>
    cases h₂ with
    | emp hG₂ =>
      have h := denCtx_unique hG₁ hG₂; subst h; exact HEq.rfl
  | ext hD₁ hA₁ hθ₁ hM₁ =>
    cases h₂ with
    | ext hD₂ hA₂ hθ₂ hM₂ =>
      have hDb := denCtx_unique hD₁ hD₂; subst hDb; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hθ := eq_of_heq (denSub_unique_heq rfl rfl hθ₁ hθ₂); subst hθ
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM; exact HEq.rfl
  | wk hG₁ hA₁ =>
    cases h₂ with
    | wk hG₂ hA₂ =>
      have hGb := denCtx_unique hG₁ hG₂; subst hGb
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA; exact HEq.rfl

private theorem denSubEq_unique_heq {G₁ G₂ D₁ D₂ : Grpd.{1, 1}} {δ : RawSubEq}
    {f₁ f₂ : G₁ ⥤ D₁} {g₁ g₂ : G₂ ⥤ D₂} {η₁ : f₁ ⟶ f₂} {η₂ : g₁ ⟶ g₂}
    (hG : G₁ = G₂) (hD : D₁ = D₂)
    (h₁ : DenSubEq G₁ D₁ δ η₁) (h₂ : DenSubEq G₂ D₂ δ η₂) :
    HEq f₁ g₁ ∧ HEq f₂ g₂ ∧ HEq η₁ η₂ := by
  cases h₁ with
  | refl hf₁ =>
    cases h₂ with
    | refl hf₂ =>
      subst hG; subst hD
      have hf := eq_of_heq (denSub_unique_heq rfl rfl hf₁ hf₂); subst hf
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  | symm hd₁ =>
    cases h₂ with
    | symm hd₂ =>
      subst hG; subst hD
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁ hd₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  | trans hm₁ hd₁₁ hd₁₂ =>
    cases h₂ with
    | trans hm₂ hd₂₁ hd₂₂ =>
      subst hG; subst hD
      have hm := eq_of_heq (denSub_unique_heq rfl rfl hm₁ hm₂); subst hm
      obtain ⟨h1, _, h3⟩ := denSubEq_unique_heq rfl rfl hd₁₁ hd₂₁
      obtain ⟨_, h2, h4⟩ := denSubEq_unique_heq rfl rfl hd₁₂ hd₂₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3; cases h4; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  | compEq hD₁ hd₁₁ hd₁₂ =>
    cases h₂ with
    | compEq hD₂ hd₂₁ hd₂₂ =>
      have hDm := denCtx_unique hD₁ hD₂; subst hDm; subst hG; subst hD
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁₁ hd₂₁
      obtain ⟨h4, h5, h6⟩ := denSubEq_unique_heq rfl rfl hd₁₂ hd₂₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      have h4' := eq_of_heq h4; subst h4'
      have h5' := eq_of_heq h5; subst h5'
      cases h3; cases h6; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  | empEq hG₁ =>
    cases h₂ with
    | empEq hG₂ =>
      have h := denCtx_unique hG₁ hG₂; subst h; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩
  | extEq hD₁ hA₁ hd₁ hM₁₁ hM₁₂ hα₁ =>
    cases h₂ with
    | extEq hD₂ hA₂ hd₂ hM₂₁ hM₂₂ hα₂ =>
      have hDb := denCtx_unique hD₁ hD₂; subst hDb; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁ hd₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3
      have hs1 := eq_of_heq (denTm_unique_heq rfl hM₁₁ hM₂₁).2; subst hs1
      have hs2 := eq_of_heq (denTm_unique_heq rfl hM₁₂ hM₂₂).2; subst hs2
      obtain ⟨_, _, _, hβ⟩ := denTmEq_unique_heq rfl hα₁ hα₂
      cases hβ; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem denTm_unique_heq {G₁ G₂ : Grpd.{1, 1}}
    {P₁ : G₁ ⥤ Grpd.{1, 1}} {P₂ : G₂ ⥤ Grpd.{1, 1}} {M : RawTm}
    {s₁ : DepSection G₁ P₁} {s₂ : DepSection G₂ P₂}
    (hG : G₁ = G₂) (h₁ : DenTm G₁ P₁ M s₁) (h₂ : DenTm G₂ P₂ M s₂) :
    HEq P₁ P₂ ∧ HEq s₁ s₂ := by
  cases h₁ with
  | substTm hD₁ hA₁ hθ₁ hM₁ =>
    cases h₂ with
    | substTm hD₂ hA₂ hθ₂ hM₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hθ := eq_of_heq (denSub_unique_heq rfl rfl hθ₁ hθ₂); subst hθ
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM; exact ⟨HEq.rfl, HEq.rfl⟩
  | q hG₁ hA₁ =>
    cases h₂ with
    | q hG₂ hA₂ =>
      have hGb := denCtx_unique hG₁ hG₂; subst hGb
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA; exact ⟨HEq.rfl, HEq.rfl⟩
  | map hD₁ hA₁ hd₁ hM₁ =>
    cases h₂ with
    | map hD₂ hA₂ hd₂ hM₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁ hd₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM; exact ⟨HEq.rfl, HEq.rfl⟩
  | true => cases h₂; subst hG; exact ⟨HEq.rfl, HEq.rfl⟩
  | false => cases h₂; subst hG; exact ⟨HEq.rfl, HEq.rfl⟩
  | boolInd hC₁ ht₁ hf₁ hb₁ =>
    cases h₂ with
    | boolInd hC₂ ht₂ hf₂ hb₂ =>
      subst hG
      have hC := eq_of_heq (denTy_unique_heq rfl hC₁ hC₂); subst hC
      have ht := eq_of_heq (denTm_unique_heq rfl ht₁ ht₂).2; subst ht
      have hf := eq_of_heq (denTm_unique_heq rfl hf₁ hf₂).2; subst hf
      have hb := eq_of_heq (denTm_unique_heq rfl hb₁ hb₂).2; subst hb; exact ⟨HEq.rfl, HEq.rfl⟩
  | tt => cases h₂; subst hG; exact ⟨HEq.rfl, HEq.rfl⟩
  | lam hA₁ hB₁ hb₁ =>
    cases h₂ with
    | lam hA₂ hB₂ hb₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hb := eq_of_heq (denTm_unique_heq rfl hb₁ hb₂).2; subst hb; exact ⟨HEq.rfl, HEq.rfl⟩
  | app hA₁ hB₁ hf₁ ha₁ =>
    cases h₂ with
    | app hA₂ hB₂ hf₂ ha₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hf := eq_of_heq (denTm_unique_heq rfl hf₁ hf₂).2; subst hf
      have ha := eq_of_heq (denTm_unique_heq rfl ha₁ ha₂).2; subst ha; exact ⟨HEq.rfl, HEq.rfl⟩
  | pair hA₁ hB₁ ha₁ hb₁ =>
    cases h₂ with
    | pair hA₂ hB₂ ha₂ hb₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have ha := eq_of_heq (denTm_unique_heq rfl ha₁ ha₂).2; subst ha
      have hb := eq_of_heq (denTm_unique_heq rfl hb₁ hb₂).2; subst hb; exact ⟨HEq.rfl, HEq.rfl⟩
  | fst hA₁ hB₁ hp₁ =>
    cases h₂ with
    | fst hA₂ hB₂ hp₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hp := eq_of_heq (denTm_unique_heq rfl hp₁ hp₂).2; subst hp; exact ⟨HEq.rfl, HEq.rfl⟩
  | snd hA₁ hB₁ hp₁ =>
    cases h₂ with
    | snd hA₂ hB₂ hp₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hp := eq_of_heq (denTm_unique_heq rfl hp₁ hp₂).2; subst hp; exact ⟨HEq.rfl, HEq.rfl⟩
  | homIntro hA₁ hM₁ hN₁ hα₁ =>
    cases h₂ with
    | homIntro hA₂ hM₂ hN₂ hα₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM
      have hN := eq_of_heq (denTm_unique_heq rfl hN₁ hN₂).2; subst hN
      obtain ⟨_, _, _, hβ⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases hβ; exact ⟨HEq.rfl, HEq.rfl⟩
  | boolCode => cases h₂; subst hG; exact ⟨HEq.rfl, HEq.rfl⟩
  | unitCode => cases h₂; subst hG; exact ⟨HEq.rfl, HEq.rfl⟩

private theorem denTmEq_unique_heq {G₁ G₂ : Grpd.{1, 1}}
    {P₁ : G₁ ⥤ Grpd.{1, 1}} {P₂ : G₂ ⥤ Grpd.{1, 1}} {α : RawTmEq}
    {s₁ s₂ : DepSection G₁ P₁} {t₁ t₂ : DepSection G₂ P₂}
    {β₁ : DepHomotopy s₁ s₂} {β₂ : DepHomotopy t₁ t₂}
    (hG : G₁ = G₂) (h₁ : DenTmEq G₁ P₁ α β₁) (h₂ : DenTmEq G₂ P₂ α β₂) :
    HEq P₁ P₂ ∧ HEq s₁ t₁ ∧ HEq s₂ t₂ ∧ HEq β₁ β₂ := by
  cases h₁ with
  | refl hM₁ =>
    cases h₂ with
    | refl hM₂ =>
      subst hG
      obtain ⟨hP, hs⟩ := denTm_unique_heq rfl hM₁ hM₂
      have hP' := eq_of_heq hP; subst hP'; cases hs
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | symm hα₁ =>
    cases h₂ with
    | symm hα₂ =>
      subst hG
      obtain ⟨hP, h1, h2, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂
      have hP' := eq_of_heq hP; subst hP'; cases h1; cases h2; cases h3
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | trans hM₁ hα₁₁ hα₁₂ =>
    cases h₂ with
    | trans hM₂ hα₂₁ hα₂₂ =>
      subst hG
      obtain ⟨hP, hM⟩ := denTm_unique_heq rfl hM₁ hM₂
      have hP' := eq_of_heq hP; subst hP'; cases hM
      obtain ⟨_, h1, _, h3⟩ := denTmEq_unique_heq rfl hα₁₁ hα₂₁
      obtain ⟨_, _, h2, h4⟩ := denTmEq_unique_heq rfl hα₁₂ hα₂₂
      cases h1; cases h2; cases h3; cases h4; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | substTmEq hD₁ hA₁ hθ₁ hM₁₁ hM₁₂ hα₁ =>
    cases h₂ with
    | substTmEq hD₂ hA₂ hθ₂ hM₂₁ hM₂₂ hα₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hθ := eq_of_heq (denSub_unique_heq rfl rfl hθ₁ hθ₂); subst hθ
      have h1 := eq_of_heq (denTm_unique_heq rfl hM₁₁ hM₂₁).2; subst h1
      have h2 := eq_of_heq (denTm_unique_heq rfl hM₁₂ hM₂₂).2; subst h2
      obtain ⟨_, _, _, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h3
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | resp hD₁ hA₁ hM₁ hd₁ =>
    cases h₂ with
    | resp hD₂ hA₂ hM₂ hd₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁ hd₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | mapEq hD₁ hA₁ hd₁ hM₁₁ hM₁₂ hα₁ =>
    cases h₂ with
    | mapEq hD₂ hA₂ hd₂ hM₂₁ hM₂₂ hα₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁ hd₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3
      have hm1 := eq_of_heq (denTm_unique_heq rfl hM₁₁ hM₂₁).2; subst hm1
      have hm2 := eq_of_heq (denTm_unique_heq rfl hM₁₂ hM₂₂).2; subst hm2
      obtain ⟨_, _, _, h4⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h4
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | qEq hD₁ hA₁ hd₁ =>
    cases h₂ with
    | qEq hD₂ hA₂ hd₂ =>
      have hD := denCtx_unique hD₁ hD₂; subst hD; subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      obtain ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl hd₁ hd₂
      have h1' := eq_of_heq h1; subst h1'
      have h2' := eq_of_heq h2; subst h2'
      cases h3; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | funext hA₁ hB₁ hf₁₁ hf₁₂ hα₁ =>
    cases h₂ with
    | funext hA₂ hB₂ hf₂₁ hf₂₂ hα₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hf1 := eq_of_heq (denTm_unique_heq rfl hf₁₁ hf₂₁).2; subst hf1
      have hf2 := eq_of_heq (denTm_unique_heq rfl hf₁₂ hf₂₂).2; subst hf2
      obtain ⟨_, _, _, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h3
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | appEq hA₁ hB₁ hf₁₁ hf₁₂ ha₁₁ ha₁₂ hα₁ hβ₁ =>
    cases h₂ with
    | appEq hA₂ hB₂ hf₂₁ hf₂₂ ha₂₁ ha₂₂ hα₂ hβ₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hf1 := eq_of_heq (denTm_unique_heq rfl hf₁₁ hf₂₁).2; subst hf1
      have hf2 := eq_of_heq (denTm_unique_heq rfl hf₁₂ hf₂₂).2; subst hf2
      have ha1 := eq_of_heq (denTm_unique_heq rfl ha₁₁ ha₂₁).2; subst ha1
      have ha2 := eq_of_heq (denTm_unique_heq rfl ha₁₂ ha₂₂).2; subst ha2
      obtain ⟨_, _, _, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h3
      obtain ⟨_, _, _, h4⟩ := denTmEq_unique_heq rfl hβ₁ hβ₂; cases h4
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | pairEq hA₁ hB₁ ha₁₁ ha₁₂ hb₁₁ hb₁₂ hα₁ hβ₁ =>
    cases h₂ with
    | pairEq hA₂ hB₂ ha₂₁ ha₂₂ hb₂₁ hb₂₂ hα₂ hβ₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have ha1 := eq_of_heq (denTm_unique_heq rfl ha₁₁ ha₂₁).2; subst ha1
      have ha2 := eq_of_heq (denTm_unique_heq rfl ha₁₂ ha₂₂).2; subst ha2
      have hb1 := eq_of_heq (denTm_unique_heq rfl hb₁₁ hb₂₁).2; subst hb1
      have hb2 := eq_of_heq (denTm_unique_heq rfl hb₁₂ hb₂₂).2; subst hb2
      obtain ⟨_, _, _, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h3
      obtain ⟨_, _, _, h4⟩ := denTmEq_unique_heq rfl hβ₁ hβ₂; cases h4
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | fstEq hA₁ hB₁ hp₁₁ hp₁₂ hα₁ =>
    cases h₂ with
    | fstEq hA₂ hB₂ hp₂₁ hp₂₂ hα₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hp1 := eq_of_heq (denTm_unique_heq rfl hp₁₁ hp₂₁).2; subst hp1
      have hp2 := eq_of_heq (denTm_unique_heq rfl hp₁₂ hp₂₂).2; subst hp2
      obtain ⟨_, _, _, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h3
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | sndEq hA₁ hB₁ hp₁₁ hp₁₂ hα₁ =>
    cases h₂ with
    | sndEq hA₂ hB₂ hp₂₁ hp₂₂ hα₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hB := eq_of_heq (denTy_unique_heq rfl hB₁ hB₂); subst hB
      have hp1 := eq_of_heq (denTm_unique_heq rfl hp₁₁ hp₂₁).2; subst hp1
      have hp2 := eq_of_heq (denTm_unique_heq rfl hp₁₂ hp₂₂).2; subst hp2
      obtain ⟨_, _, _, h3⟩ := denTmEq_unique_heq rfl hα₁ hα₂; cases h3
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | homElim hA₁ hM₁ hN₁ hp₁ =>
    cases h₂ with
    | homElim hA₂ hM₂ hN₂ hp₂ =>
      subst hG
      have hA := eq_of_heq (denTy_unique_heq rfl hA₁ hA₂); subst hA
      have hM := eq_of_heq (denTm_unique_heq rfl hM₁ hM₂).2; subst hM
      have hN := eq_of_heq (denTm_unique_heq rfl hN₁ hN₂).2; subst hN
      have hp := eq_of_heq (denTm_unique_heq rfl hp₁ hp₂).2; subst hp
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | ua ha₁ hb₁ hf₁ hg₁ _ _ =>
    cases h₂ with
    | ua ha₂ hb₂ hf₂ hg₂ _ _ =>
      subst hG
      have ha := eq_of_heq (denTm_unique_heq rfl ha₁ ha₂).2; subst ha
      have hb := eq_of_heq (denTm_unique_heq rfl hb₁ hb₂).2; subst hb
      have hf := eq_of_heq (denTm_unique_heq rfl hf₁ hf₂).2; subst hf
      have hg := eq_of_heq (denTm_unique_heq rfl hg₁ hg₂).2; subst hg
      exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end

/-- Functional uniqueness of `DenTy`. -/
theorem denTy_unique {G : Grpd.{1, 1}} {A : RawTy} {P₁ P₂ : G ⥤ Grpd.{1, 1}}
    (h₁ : DenTy G A P₁) (h₂ : DenTy G A P₂) : P₁ = P₂ :=
  eq_of_heq (denTy_unique_heq rfl h₁ h₂)

/-- Functional uniqueness of `DenSub`. -/
theorem denSub_unique {G D : Grpd.{1, 1}} {θ : RawSub} {f₁ f₂ : G ⥤ D}
    (h₁ : DenSub G D θ f₁) (h₂ : DenSub G D θ f₂) : f₁ = f₂ :=
  eq_of_heq (denSub_unique_heq rfl rfl h₁ h₂)

/-- Functional uniqueness of `DenSubEq`. -/
theorem denSubEq_unique {G D : Grpd.{1, 1}} {δ : RawSubEq}
    {f₁ f₂ g₁ g₂ : G ⥤ D} {η₁ : f₁ ⟶ f₂} {η₂ : g₁ ⟶ g₂}
    (h₁ : DenSubEq G D δ η₁) (h₂ : DenSubEq G D δ η₂) :
    f₁ = g₁ ∧ f₂ = g₂ ∧ HEq η₁ η₂ :=
  let ⟨h1, h2, h3⟩ := denSubEq_unique_heq rfl rfl h₁ h₂
  ⟨eq_of_heq h1, eq_of_heq h2, h3⟩

/-- Functional uniqueness of `DenTm`. -/
theorem denTm_unique {G : Grpd.{1, 1}} {P₁ P₂ : G ⥤ Grpd.{1, 1}} {M : RawTm}
    {s₁ : DepSection G P₁} {s₂ : DepSection G P₂}
    (h₁ : DenTm G P₁ M s₁) (h₂ : DenTm G P₂ M s₂) : P₁ = P₂ ∧ HEq s₁ s₂ :=
  let ⟨h1, h2⟩ := denTm_unique_heq rfl h₁ h₂
  ⟨eq_of_heq h1, h2⟩

/-- Functional uniqueness of `DenTmEq`. -/
theorem denTmEq_unique {G : Grpd.{1, 1}} {P₁ P₂ : G ⥤ Grpd.{1, 1}} {α : RawTmEq}
    {s₁ s₂ : DepSection G P₁} {t₁ t₂ : DepSection G P₂}
    {β₁ : DepHomotopy s₁ s₂} {β₂ : DepHomotopy t₁ t₂}
    (h₁ : DenTmEq G P₁ α β₁) (h₂ : DenTmEq G P₂ α β₂) :
    P₁ = P₂ ∧ HEq s₁ t₁ ∧ HEq s₂ t₂ ∧ HEq β₁ β₂ :=
  let ⟨h1, h2, h3, h4⟩ := denTmEq_unique_heq rfl h₁ h₂
  ⟨eq_of_heq h1, h2, h3, h4⟩

/-! ### Derived Combinator Denotation Lemmas -/

/-- Denotation of `wkEqSub Δ A δ` is `η ◫ 𝟙 (gWk D P)`. -/
theorem denSubEq_wkEqSub {G D : Grpd.{1, 1}} {Δ : RawCtx} {A : RawTy} {δ : RawSubEq}
    {P : D ⥤ Grpd.{1, 1}} {f₁ f₂ : G ⥤ gExt D P} {η : f₁ ⟶ f₂}
    (hD : DenCtx Δ D) (hA : DenTy D A P) (hδ : DenSubEq G (gExt D P) δ η) :
    DenSubEq G D (wkEqSub Δ A δ) (η ◫ 𝟙 (gWk D P)) :=
  .compEq (.ext hD hA) hδ (.refl (.wk hD hA))

/-- Denotation of `liftSub Γ Δ A θ` is `gLiftSub P f`. -/
theorem denSub_liftSub {G D : Grpd.{1, 1}} {Γ Δ : RawCtx} {A : RawTy} {θ : RawSub}
    {P : D ⥤ Grpd.{1, 1}} {f : G ⥤ D}
    (hG : DenCtx Γ G) (hD : DenCtx Δ D) (hA : DenTy D A P) (hθ : DenSub G D θ f) :
    DenSub (gExt G (f ⋙ P)) (gExt D P) (liftSub Γ Δ A θ) (gLiftSub P f) := by
  rw [← gExtSub_wk_q_eq_gLiftSub P f]
  exact .ext hD hA (.comp hG (.wk hG (.substTy hD hA hθ)) hθ) (.q hG (.substTy hD hA hθ))

/-- Denotation of `subSingle Γ A a` is `gSubSingle sa`. -/
theorem denSub_subSingle {G : Grpd.{1, 1}} {Γ : RawCtx} {A : RawTy} {a : RawTm}
    {P : G ⥤ Grpd.{1, 1}} {sa : DepSection G P}
    (hG : DenCtx Γ G) (hA : DenTy G A P) (ha : DenTm G P a sa) :
    DenSub G (gExt G P) (subSingle Γ A a) (gSubSingle sa) :=
  .ext hG hA (.id hG) ha

/-- Denotation of `subEqSingle Γ A a₁ a₂ α` is `gSubEqSingle hα`. -/
theorem denSubEq_subEqSingle {G : Grpd.{1, 1}} {Γ : RawCtx} {A : RawTy} {a₁ a₂ : RawTm}
    {α : RawTmEq} {P : G ⥤ Grpd.{1, 1}} {sa₁ sa₂ : DepSection G P} {hα : DepHomotopy sa₁ sa₂}
    (hG : DenCtx Γ G) (hA : DenTy G A P) (ha₁ : DenTm G P a₁ sa₁) (ha₂ : DenTm G P a₂ sa₂)
    (hαd : DenTmEq G P α hα) :
    DenSubEq G (gExt G P) (subEqSingle Γ A a₁ a₂ α) (gSubEqSingle hα) := by
  have hm : gMap P (𝟙 (𝟭 G)) sa₁ = sa₁ := gMap_refl P (𝟭 G) sa₁
  let hα' : DepHomotopy (gMap P (𝟙 (𝟭 G)) sa₁) sa₂ := hm.symm ▸ hα
  have hhα' : HEq hα' hα := depHom_cast_src_heq_d hm.symm hα
  have hd : DenTmEq G P α hα' := denTmEq_cast_src_d hm.symm hαd
  rw [← gExtSubEq_id_eq_gSubEqSingle hα hα' hhα']
  exact .extEq hG hA (.refl (.id hG)) ha₁ ha₂ hd

/-- Denotation of `arrTy Γ A B` is `gPi P (gWk G P ⋙ Q)`. -/
theorem denTy_arrTy {G : Grpd.{1, 1}} {Γ : RawCtx} {A B : RawTy}
    {P Q : G ⥤ Grpd.{1, 1}} (hG : DenCtx Γ G) (hA : DenTy G A P) (hB : DenTy G B Q) :
    DenTy G (arrTy Γ A B) (gPi P (gWk G P ⋙ Q)) :=
  .pi hA (.substTy hG hB (.wk hG hA))

/-- Denotation of `wkApp Γ A B f` is `gWkApp sf` in `Q`. -/
theorem denTm_wkApp {G : Grpd.{1, 1}} {Γ : RawCtx} {A B : RawTy} {f : RawTm}
    {P : G ⥤ Grpd.{1, 1}} {Q : gExt G P ⥤ Grpd.{1, 1}} {sf : DepSection G (gPi P Q)}
    (hG : DenCtx Γ G) (hA : DenTy G A P) (hB : DenTy (gExt G P) B Q)
    (hf : DenTm G (gPi P Q) f sf) :
    DenTm (gExt G P) Q (wkApp Γ A B f) (gWkApp sf) := by
  have hwk : DenSub (gExt G P) G (.wk Γ A) (gWk G P) := .wk hG hA
  have hpi : gPi (gWk G P ⋙ P) (gLiftSub P (gWk G P) ⋙ Q) = gWk G P ⋙ gPi P Q :=
    gPi_subst (gWk G P) P Q
  have hf_sub : DenTm (gExt G P) (gWk G P ⋙ gPi P Q) (.substTm Γ (.pi A B) f (.wk Γ A))
      (gSubstTm sf (gWk G P)) := .substTm hG (.pi hA hB) hwk hf
  let sf' : DepSection (gExt G P) (gPi (gWk G P ⋙ P) (gLiftSub P (gWk G P) ⋙ Q)) :=
    hpi.symm ▸ gSubstTm sf (gWk G P)
  have hsf' : HEq sf' (gSubstTm sf (gWk G P)) := depSec_cast_heq_d hpi.symm (gSubstTm sf (gWk G P))
  have hf' : DenTm (gExt G P) (gPi (gWk G P ⋙ P) (gLiftSub P (gWk G P) ⋙ Q))
      (.substTm Γ (.pi A B) f (.wk Γ A)) sf' := denTm_cast_ty_d hpi.symm hf_sub
  have happ : DenTm (gExt G P) (gSubSingle (gQ G P) ⋙ (gLiftSub P (gWk G P) ⋙ Q))
      (wkApp Γ A B f) (gApp sf' (gQ G P)) :=
    .app (.substTy hG hA hwk) (.substTy (.ext hG hA) hB (denSub_liftSub (.ext hG hA) hG hA hwk))
      hf' (.q hG hA)
  have hty : gSubSingle (gQ G P) ⋙ (gLiftSub P (gWk G P) ⋙ Q) = Q :=
    congrArg (· ⋙ Q) ((gSubSingle_comp_gLiftSub (gWk G P) (gQ G P)).trans
      (gExtSub_eta (𝟭 (gExt G P))))
  have heq := gWkApp_eq_synWkApp sf sf' hsf'
  have hcast : ∀ {R₁ R₂ : gExt G P ⥤ Grpd.{1, 1}} (hR : R₁ = R₂)
      {u₁ : DepSection (gExt G P) R₁} {u₂ : DepSection (gExt G P) R₂} (hu : HEq u₁ u₂),
      DenTm (gExt G P) R₁ (wkApp Γ A B f) u₁ → DenTm (gExt G P) R₂ (wkApp Γ A B f) u₂ := by
    intro R₁ R₂ hR u₁ u₂ hu h; subst hR; cases hu; exact h
  exact hcast hty heq happ

/-- Denotation of `coeU Γ a b α M` is `gCoeU hα sM` in `gEl sb`. -/
theorem denTm_coeU {G : Grpd.{1, 1}} {Γ : RawCtx} {a b M : RawTm} {α : RawTmEq}
    {sa sb : DepSection G (gConst G gUnivGrpd)} {hα : DepHomotopy sa sb}
    {sM : DepSection G (gEl sa)}
    (hG : DenCtx Γ G) (ha : DenTm G (gConst G gUnivGrpd) a sa)
    (hb : DenTm G (gConst G gUnivGrpd) b sb) (hαd : DenTmEq G (gConst G gUnivGrpd) α hα)
    (hM : DenTm G (gEl sa) M sM) :
    DenTm G (gEl sb) (coeU Γ a b α M) (gCoeU hα sM) := by
  have hm : gMap (gConst gEmpty gUnivGrpd) (gEmpEq G) sa = sa :=
    gMap_const gUnivGrpd (gEmpEq G) sa
  let hα' : DepHomotopy (gMap (gConst gEmpty gUnivGrpd) (gEmpEq G) sa) sb := hm.symm ▸ hα
  have hhα' : HEq hα' hα := depHom_cast_src_heq_d hm.symm hα
  have hdα : DenTmEq G (gConst G gUnivGrpd) α hα' := denTmEq_cast_src_d hm.symm hαd
  have hsubEq : DenSubEq G (gExt gEmpty (gConst gEmpty gUnivGrpd))
      (.extEq .empty .univ a b (.empEq Γ) α) (gExtSubEq (gEmpEq G) hα') :=
    .extEq .empty .univ (.empEq hG) ha hb hdα
  have hty_a := gExtSub_gEl_q sa
  let sM' : DepSection G (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp G) sa ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) := hty_a.symm ▸ sM
  have hsM' : HEq sM' sM := depSec_cast_heq_d hty_a.symm sM
  have hdM' : DenTm G (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp G) sa ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) M sM' := denTm_cast_ty_d hty_a.symm hM
  have hmap : DenTm G (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp G) sb ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) (coeU Γ a b α M)
      (gMap (gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) (gExtSubEq (gEmpEq G) hα') sM') :=
    .map (.ext .empty .univ) (.el (.q .empty .univ)) hsubEq hdM'
  have heq := gMap_gEl_q_eq_gCoeU hα sM sM' hsM' hα' hhα'
  have hcast : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (hR : R₁ = R₂)
      {u₁ : DepSection G R₁} {u₂ : DepSection G R₂} (hu : HEq u₁ u₂),
      DenTm G R₁ (coeU Γ a b α M) u₁ → DenTm G R₂ (coeU Γ a b α M) u₂ := by
    intro R₁ R₂ hR u₁ u₂ hu h; subst hR; cases hu; exact h
  exact hcast (gExtSub_gEl_q sb) heq hmap

/-- Denotation of `coeUEq Γ a b α M₁ M₂ β` is `gCoeUEq hα hβ` in `gEl sb`. -/
theorem denTmEq_coeUEq {G : Grpd.{1, 1}} {Γ : RawCtx} {a b M₁ M₂ : RawTm} {α β : RawTmEq}
    {sa sb : DepSection G (gConst G gUnivGrpd)} {hα : DepHomotopy sa sb}
    {sM₁ sM₂ : DepSection G (gEl sa)} {hβ : DepHomotopy sM₁ sM₂}
    (hG : DenCtx Γ G) (ha : DenTm G (gConst G gUnivGrpd) a sa)
    (hb : DenTm G (gConst G gUnivGrpd) b sb) (hαd : DenTmEq G (gConst G gUnivGrpd) α hα)
    (hM₁ : DenTm G (gEl sa) M₁ sM₁) (hM₂ : DenTm G (gEl sa) M₂ sM₂)
    (hβd : DenTmEq G (gEl sa) β hβ) :
    DenTmEq G (gEl sb) (coeUEq Γ a b α M₁ M₂ β) (gCoeUEq hα hβ) := by
  have hm : gMap (gConst gEmpty gUnivGrpd) (gEmpEq G) sa = sa :=
    gMap_const gUnivGrpd (gEmpEq G) sa
  let hα' : DepHomotopy (gMap (gConst gEmpty gUnivGrpd) (gEmpEq G) sa) sb := hm.symm ▸ hα
  have hhα' : HEq hα' hα := depHom_cast_src_heq_d hm.symm hα
  have hdα : DenTmEq G (gConst G gUnivGrpd) α hα' := denTmEq_cast_src_d hm.symm hαd
  have hsubEq : DenSubEq G (gExt gEmpty (gConst gEmpty gUnivGrpd))
      (.extEq .empty .univ a b (.empEq Γ) α) (gExtSubEq (gEmpEq G) hα') :=
    .extEq .empty .univ (.empEq hG) ha hb hdα
  have hty_a := gExtSub_gEl_q sa
  let sM₁' : DepSection G (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp G) sa ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) := hty_a.symm ▸ sM₁
  let sM₂' : DepSection G (gExtSub (A := gConst gEmpty gUnivGrpd) (gEmp G) sa ⋙
      gEl (gQ gEmpty (gConst gEmpty gUnivGrpd))) := hty_a.symm ▸ sM₂
  have hsM₁' : HEq sM₁' sM₁ := depSec_cast_heq_d hty_a.symm sM₁
  have hsM₂' : HEq sM₂' sM₂ := depSec_cast_heq_d hty_a.symm sM₂
  have haux_d : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (hR : R₁ = R₂)
      {u₁ v₁ : DepSection G R₁} (γ : DepHomotopy u₁ v₁),
      DenTm G R₁ M₁ u₁ → DenTm G R₁ M₂ v₁ → DenTmEq G R₁ β γ →
      ∃ (γ' : DepHomotopy (hR ▸ u₁ : DepSection G R₂) (hR ▸ v₁ : DepSection G R₂)),
        DenTm G R₂ M₁ (hR ▸ u₁) ∧ DenTm G R₂ M₂ (hR ▸ v₁) ∧ DenTmEq G R₂ β γ' := by
    intro R₁ R₂ hR u₁ v₁ γ h1 h2 h3; subst hR; exact ⟨γ, h1, h2, h3⟩
  obtain ⟨hβ', hdM₁', hdM₂', hdβ'⟩ := haux_d hty_a.symm hβ hM₁ hM₂ hβd
  have hmapEq := DenTmEq.mapEq (.ext .empty .univ) (.el (.q .empty .univ)) hsubEq hdM₁' hdM₂' hdβ'
  have h1 := gMap_gEl_q_eq_gCoeU hα sM₁ sM₁' hsM₁' hα' hhα'
  have h2 := gMap_gEl_q_eq_gCoeU hα sM₂ sM₂' hsM₂' hα' hhα'
  have heq := gMapEq_gEl_q_eq_gCoeUEq hα hβ hsM₁' hsM₂' hα' hhα' hβ'
  have hcast : ∀ {R₁ R₂ : G ⥤ Grpd.{1, 1}} (hR : R₁ = R₂)
      {u₁ v₁ : DepSection G R₁} {u₂ v₂ : DepSection G R₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
      {γ₁ : DepHomotopy u₁ v₁} {γ₂ : DepHomotopy u₂ v₂} (hγ : HEq γ₁ γ₂),
      DenTmEq G R₁ (coeUEq Γ a b α M₁ M₂ β) γ₁ → DenTmEq G R₂ (coeUEq Γ a b α M₁ M₂ β) γ₂ := by
    intro R₁ R₂ hR u₁ v₁ u₂ v₂ hu hv γ₁ γ₂ hγ h; subst hR; cases hu; cases hv; cases hγ; exact h
  exact hcast (gExtSub_gEl_q sb) h1 h2 heq hmapEq

/-- Extracting the pointwise right-inverse law `f (g v) = v` from a semantic witness of
`uaRightInvTy Γ a b f g` in `𝒢`. -/
theorem uaRightInv_extract {G : Grpd.{1, 1}} {Γ : RawCtx} {a b f g fg : RawTm}
    {sa sb : DepSection G (gConst G gUnivGrpd)}
    {sf : DepSection G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb))}
    {sg : DepSection G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa))}
    {R : G ⥤ Grpd.{1, 1}} {sfg : DepSection G R}
    (hG : DenCtx Γ G)
    (ha : DenTm G (gConst G gUnivGrpd) a sa) (hb : DenTm G (gConst G gUnivGrpd) b sb)
    (hf : DenTm G (gPi (gEl sa) (gWk G (gEl sa) ⋙ gEl sb)) f sf)
    (hg : DenTm G (gPi (gEl sb) (gWk G (gEl sb) ⋙ gEl sa)) g sg)
    (hR : DenTy G (uaRightInvTy Γ a b f g) R) (hfg : DenTm G R fg sfg) :
    ∀ (x : G) (v : (sb.obj x).carrier),
      ((sf.obj x).obj (Discrete.mk (ULift.up
        (((sg.obj x).obj (Discrete.mk (ULift.up v))).as.down)))).as.down = v := by
  intro x v
  let eb := RawTy.el b
  let ea := RawTy.el a
  let w := RawSub.wk Γ eb
  let P_a := gEl sa
  let P_b := gEl sb
  let G1 := gExt G P_b
  let wkB := gWk G P_b
  have hEb : DenTy G eb P_b := .el hb
  have hEa : DenTy G ea P_a := .el ha
  have hw : DenSub G1 G w wkB := .wk hG hEb
  have hG1 : DenCtx (.ext Γ eb) G1 := .ext hG hEb
  have hEbW : DenTy G1 (.substTy Γ eb w) (wkB ⋙ P_b) := .substTy hG hEb hw
  have hEaW : DenTy G1 (.substTy Γ ea w) (wkB ⋙ P_a) := .substTy hG hEa hw
  -- Build denotation of `g'` and `gx := app g' q`
  have hcomp_a : gWk G1 (wkB ⋙ P_b) ⋙ wkB = gLiftSub P_b wkB ⋙ wkB :=
    (gLiftSub_comp_gWk P_b wkB).symm
  have hEaWW_eq : (gWk G1 (wkB ⋙ P_b) ⋙ wkB) ⋙ P_a = gLiftSub P_b wkB ⋙ (wkB ⋙ P_a) :=
    congrArg (· ⋙ P_a) hcomp_a
  have hEaWW : DenTy (gExt G1 (wkB ⋙ P_b))
      (.substTy Γ ea (.comp (.ext Γ eb) (.wk (.ext Γ eb) (.substTy Γ eb w)) w))
      (gLiftSub P_b wkB ⋙ (wkB ⋙ P_a)) :=
    hEaWW_eq ▸ .substTy hG hEa (.comp hG1 (.wk hG1 hEbW) hw)
  have hpi_g : gPi (wkB ⋙ P_b) (gLiftSub P_b wkB ⋙ (wkB ⋙ P_a)) =
      wkB ⋙ gPi P_b (wkB ⋙ P_a) := gPi_subst wkB P_b (wkB ⋙ P_a)
  let sg' : DepSection G1 (gPi (wkB ⋙ P_b) (gLiftSub P_b wkB ⋙ (wkB ⋙ P_a))) :=
    hpi_g.symm ▸ gSubstTm sg wkB
  have hsg' : HEq sg' (gSubstTm sg wkB) := depSec_cast_heq_d hpi_g.symm (gSubstTm sg wkB)
  have hdg' : DenTm G1 (gPi (wkB ⋙ P_b) (gLiftSub P_b wkB ⋙ (wkB ⋙ P_a)))
      (.substTm Γ (arrTy Γ eb ea) g w) sg' :=
    denTm_cast_ty_d hpi_g.symm (.substTm hG (denTy_arrTy hG hEb hEa) hw hg)
  have hgx_raw := DenTm.app hEbW hEaWW hdg' (.q hG hEb)
  have hgx_ty : gSubSingle (gQ G P_b) ⋙ (gLiftSub P_b wkB ⋙ (wkB ⋙ P_a)) = wkB ⋙ P_a :=
    congrArg (· ⋙ (wkB ⋙ P_a)) ((gSubSingle_comp_gLiftSub wkB (gQ G P_b)).trans
      (gExtSub_eta (𝟭 G1)))
  have hgx_heq : HEq (gApp sg' (gQ G P_b)) (gWkApp sg) := gWkApp_eq_synWkApp sg sg' hsg'
  have hcast_tm : ∀ {M : RawTm} {R₁ R₂ : G1 ⥤ Grpd.{1, 1}} (hR' : R₁ = R₂)
      {u₁ : DepSection G1 R₁} {u₂ : DepSection G1 R₂} (hu : HEq u₁ u₂),
      DenTm G1 R₁ M u₁ → DenTm G1 R₂ M u₂ := by
    intro M R₁ R₂ hR' u₁ u₂ hu h; subst hR'; cases hu; exact h
  have hgx : DenTm G1 (wkB ⋙ P_a)
      (.app (.substTy Γ eb w)
        (.substTy Γ ea (.comp (.ext Γ eb) (.wk (.ext Γ eb) (.substTy Γ eb w)) w))
        (.substTm Γ (arrTy Γ eb ea) g w) (.q Γ eb)) (gWkApp sg) :=
    hcast_tm hgx_ty hgx_heq hgx_raw
  -- Build denotation of `f'` and `fgx := app f' gx`
  have hcomp_b : gWk G1 (wkB ⋙ P_a) ⋙ wkB = gLiftSub P_a wkB ⋙ gWk G P_a :=
    (gLiftSub_comp_gWk P_a wkB).symm
  have hEbWW_eq : (gWk G1 (wkB ⋙ P_a) ⋙ wkB) ⋙ P_b = gLiftSub P_a wkB ⋙ (gWk G P_a ⋙ P_b) :=
    congrArg (· ⋙ P_b) hcomp_b
  have hEbWW : DenTy (gExt G1 (wkB ⋙ P_a))
      (.substTy Γ eb (.comp (.ext Γ eb) (.wk (.ext Γ eb) (.substTy Γ ea w)) w))
      (gLiftSub P_a wkB ⋙ (gWk G P_a ⋙ P_b)) :=
    hEbWW_eq ▸ .substTy hG hEb (.comp hG1 (.wk hG1 hEaW) hw)
  have hpi_f : gPi (wkB ⋙ P_a) (gLiftSub P_a wkB ⋙ (gWk G P_a ⋙ P_b)) =
      wkB ⋙ gPi P_a (gWk G P_a ⋙ P_b) := gPi_subst wkB P_a (gWk G P_a ⋙ P_b)
  let sf' : DepSection G1 (gPi (wkB ⋙ P_a) (gLiftSub P_a wkB ⋙ (gWk G P_a ⋙ P_b))) :=
    hpi_f.symm ▸ gSubstTm sf wkB
  have hsf' : HEq sf' (gSubstTm sf wkB) := depSec_cast_heq_d hpi_f.symm (gSubstTm sf wkB)
  have hdf' : DenTm G1 (gPi (wkB ⋙ P_a) (gLiftSub P_a wkB ⋙ (gWk G P_a ⋙ P_b)))
      (.substTm Γ (arrTy Γ ea eb) f w) sf' :=
    denTm_cast_ty_d hpi_f.symm (.substTm hG (denTy_arrTy hG hEa hEb) hw hf)
  have hfgx_raw := DenTm.app hEaW hEbWW hdf' hgx
  have hfgx_ty : gSubSingle (gWkApp sg) ⋙ (gLiftSub P_a wkB ⋙ (gWk G P_a ⋙ P_b)) =
      wkB ⋙ P_b := by
    have h1 : gSubSingle (gWkApp sg) ⋙ gLiftSub P_a wkB ⋙ gWk G P_a = wkB := by
      have h2 : gLiftSub P_a wkB ⋙ gWk G P_a = gWk G1 (wkB ⋙ P_a) ⋙ wkB :=
        gLiftSub_comp_gWk P_a wkB
      exact (congrArg (gSubSingle (gWkApp sg) ⋙ ·) h2).trans
        ((Functor.assoc _ _ _).symm.trans (congrArg (· ⋙ wkB)
          (gExtSub_wk (A := wkB ⋙ P_a) (𝟭 G1) (gWkApp sg))))
    exact congrArg (· ⋙ P_b) h1
  let s_fgx : DepSection G1 (wkB ⋙ P_b) := hfgx_ty ▸ gApp sf' (gWkApp sg)
  have hs_fgx_heq : HEq s_fgx (gApp sf' (gWkApp sg)) :=
    depSec_cast_heq_d hfgx_ty (gApp sf' (gWkApp sg))
  have hfgx : DenTm G1 (wkB ⋙ P_b) _ s_fgx := denTm_cast_ty_d hfgx_ty hfgx_raw
  -- Unify `R` with the built denotation of `uaRightInvTy Γ a b f g`
  have hR_built : DenTy G (uaRightInvTy Γ a b f g)
      (gPi P_b (gIdTy (wkB ⋙ P_b) s_fgx (gQ G P_b))) :=
    .pi hEb (.idTy hEbW hfgx (.q hG hEb))
  have hReq := denTy_unique hR hR_built
  subst hReq
  -- Extract the discrete equality from `(sfg.obj x).obj v₀`
  let v₀ : P_b.obj x := Discrete.mk (ULift.up v)
  have hmor : (s_fgx.obj ⟨x, v₀⟩).as = ((gQ G P_b).obj ⟨x, v₀⟩).as :=
    Discrete.eq_of_hom ((sfg.obj x).obj v₀).as
  have hfin : (s_fgx.obj ⟨x, v₀⟩).as.down = v := congrArg ULift.down hmor
  have hf_obj : HEq ((gApp sf' (gWkApp sg)).obj ⟨x, v₀⟩) ((sf.obj x).obj ((sg.obj x).obj v₀)) := by
    have hfo := depSection_obj_heq_d hpi_f hsf' ⟨x, v₀⟩
    have haux : ∀ {P₁ P₂ : P_a.obj x ⥤ Grpd.{1, 1}} (hP : P₁ = P₂)
        {u₁ : DepSection (P_a.obj x) P₁} {u₂ : DepSection (P_a.obj x) P₂}
        (hu : HEq u₁ u₂), HEq (u₁.obj ((sg.obj x).obj v₀)) (u₂.obj ((sg.obj x).obj v₀)) := by
      intro P₁ P₂ hP u₁ u₂ hu; subst hP; cases hu; rfl
    exact haux (gFiber_liftSub P_a (gWk G P_a ⋙ P_b) wkB ⟨x, v₀⟩) hfo
  have hL_heq : HEq (s_fgx.obj ⟨x, v₀⟩) ((sf.obj x).obj ((sg.obj x).obj v₀)) :=
    (depSection_obj_heq_d hfgx_ty.symm hs_fgx_heq ⟨x, v₀⟩).trans hf_obj
  have hL : s_fgx.obj ⟨x, v₀⟩ = (sf.obj x).obj ((sg.obj x).obj v₀) := eq_of_heq hL_heq
  exact (congrArg (fun z : P_b.obj x ↦ z.as.down) hL).symm.trans hfin

end

end Papers.arxiv_2308_09621
