module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Filippov, "Canonicity and
   Computability in Homotopy Type Theory", arXiv:2308.09621, https://arxiv.org/abs/2308.09621.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Two-Dimensional Type Theory (2DTT): Syntax, Substitution Calculus, and Judgements

Formalization of Sections 4.1 and 4.4 (`main.tex:932-1055`, Definitions 18–19 and the 2DTT
substitution calculus following Licata–Harper, POPL 2012) of Dmitry Filippov, *Canonicity and
Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

We define the Church-style substitution-calculus raw syntax of Two-Dimensional Type Theory
(contexts, substitutions, substitution equivalences, types, terms, and term equivalences) with:
* groupoid equivalence constructors `refl`, `symm`, `trans` and horizontal composition `compEq`;
* functorial equivalence eliminators `map` (for type families) and `resp` (for term families);
* `Bool` (`true`, `false`, dependent `boolInd`), `Unit` (`tt`), dependent function types `Π`
  (with `β`, `η`, and `funext`), dependent pair types `Σ` (with `β`, `η`), hom/identity types
  `Id` (with `homIntro`, `homElim`, deriving `refl` and path induction `J`), and a univalent
  universe `U` (`univ`, `el`, `boolCode`, `unitCode`, `ua` with computational transport rules).

We also formalize Definitions 18–19 (eager/lazy canonical terms and canonicity,
`main.tex:937-957`) and demonstrate computational univalence by proving that transporting `true`
across `ua boolCode boolCode not not ...` is definitionally equal to `false`.

## Main definitions

* `Papers.«arxiv-2308.09621».RawCtx`, `RawSub`, `RawSubEq`, `RawTy`, `RawTm`, `RawTmEq`:
  Church-style substitution-calculus raw syntax of 2DTT.
* `Papers.«arxiv-2308.09621».Judge` and the 12 judgement abbreviations `WfCtx`, `EqCtx`,
  `WfSub`, `EqSub`, `WfSubEq`, `EqSubEq`, `WfTy`, `EqTy`, `WfTm`, `EqTm`, `WfTmEq`, `EqTmEq`.
* `Papers.«arxiv-2308.09621».IsEagerCanonical`, `IsLazyCanonical`, `EnjoysCanonicity`:
  canonical terms and canonicity (Definitions 18–19, `main.tex:937-957`).

## Main results

* `Papers.«arxiv-2308.09621».isLazyCanonical_of_isEagerCanonical`: every eager canonical term
  is lazy canonical.
* `Papers.«arxiv-2308.09621».eqTm_computational_univalence`: computational univalence in 2DTT,
  showing `coeU (ua a b f g fg gf) M ≡ app f M`.
-/

public section

namespace Papers.arxiv_2308_09621

mutual

/-- Raw contexts `Γ` of 2DTT (`•` and `Γ, A`). -/
inductive RawCtx : Type
  /-- Empty context `•`. -/
  | empty : RawCtx
  /-- Context extension `Γ, A`. -/
  | ext (Γ : RawCtx) (A : RawTy) : RawCtx

/-- Raw substitutions `Γ ⊢ θ : Δ` of 2DTT. -/
inductive RawSub : Type
  /-- Identity substitution `id_Γ : Γ → Γ`. -/
  | id (Γ : RawCtx) : RawSub
  /-- Substitution composition `θ₁ ≫ θ₂ : Γ → Ξ` via `Δ`. -/
  | comp (Δ : RawCtx) (θ₁ θ₂ : RawSub) : RawSub
  /-- Terminal substitution `• : Γ → •`. -/
  | emp (Γ : RawCtx) : RawSub
  /-- Substitution extension `(θ, M) : Γ → (Δ, A)`. -/
  | ext (Δ : RawCtx) (A : RawTy) (θ : RawSub) (M : RawTm) : RawSub
  /-- Weakening / first projection `p : (Γ, A) → Γ`. -/
  | wk (Γ : RawCtx) (A : RawTy) : RawSub

/-- Raw substitution equivalences `Γ ⊢ δ : θ₁ ≃_Δ θ₂` of 2DTT. -/
inductive RawSubEq : Type
  /-- Reflexivity `refl_θ : θ ≃_Δ θ` (`main.tex:1023`). -/
  | refl (θ : RawSub) : RawSubEq
  /-- Inverse `δ⁻¹ : θ₂ ≃_Δ θ₁` (`main.tex:1024`). -/
  | symm (δ : RawSubEq) : RawSubEq
  /-- Vertical composition `δ₁ ≫ δ₂ : θ₁ ≃_Δ θ₃` (`main.tex:1025`). -/
  | trans (θ₂ : RawSub) (δ₁ δ₂ : RawSubEq) : RawSubEq
  /-- Horizontal composition `δ₁ ◫ δ₂ : (θ₁ ≫ σ₁) ≃_Ξ (θ₂ ≫ σ₂)` (`δ₂[δ₁]`). -/
  | compEq (Δ : RawCtx) (δ₁ δ₂ : RawSubEq) : RawSubEq
  /-- Unique equivalence in the empty context `• : emp Γ ≃_• emp Γ`. -/
  | empEq (Γ : RawCtx) : RawSubEq
  /-- Equivalence extension `(δ, α) : (θ₁, M₁) ≃_{Δ,A} (θ₂, M₂)`. -/
  | extEq (Δ : RawCtx) (A : RawTy) (M₁ M₂ : RawTm) (δ : RawSubEq) (α : RawTmEq) : RawSubEq

/-- Raw types `Γ ⊢ A Type` of 2DTT. -/
inductive RawTy : Type
  /-- Explicit substitution `A[θ]`. -/
  | substTy (Δ : RawCtx) (A : RawTy) (θ : RawSub) : RawTy
  /-- Boolean type `Boolean`. -/
  | bool : RawTy
  /-- Unit type `1`. -/
  | unit : RawTy
  /-- Dependent function type `Π(x : A). B`. -/
  | pi (A B : RawTy) : RawTy
  /-- Dependent pair type `Σ(x : A). B`. -/
  | sigma (A B : RawTy) : RawTy
  /-- Hom / identity type `Id_A(M, N)` (`main.tex:1011-1012`). -/
  | idTy (A : RawTy) (M N : RawTm) : RawTy
  /-- Univalent universe `U` of discrete types. -/
  | univ : RawTy
  /-- Decoding `El c` of a type code `c : U`. -/
  | el (c : RawTm) : RawTy

/-- Raw terms `Γ ⊢ M : A` of 2DTT. -/
inductive RawTm : Type
  /-- Explicit substitution `M[θ]`. -/
  | substTm (Δ : RawCtx) (A : RawTy) (M : RawTm) (θ : RawSub) : RawTm
  /-- Top variable `q : (Γ, A) ⊢ A[wk]`. -/
  | q (Γ : RawCtx) (A : RawTy) : RawTm
  /-- Type-family equivalence transport `map_A δ M : A[θ₂]` (`main.tex:1034-1039`). -/
  | map (Δ : RawCtx) (A : RawTy) (δ : RawSubEq) (M : RawTm) : RawTm
  /-- Boolean constructor `true`. -/
  | true : RawTm
  /-- Boolean constructor `false`. -/
  | false : RawTm
  /-- Dependent Boolean eliminator `boolInd C t f b`. -/
  | boolInd (C : RawTy) (t f b : RawTm) : RawTm
  /-- Unit constructor `*`. -/
  | tt : RawTm
  /-- Dependent lambda abstraction `λ x : A. b`. -/
  | lam (A B : RawTy) (b : RawTm) : RawTm
  /-- Dependent function application `f a`. -/
  | app (A B : RawTy) (f a : RawTm) : RawTm
  /-- Dependent pair constructor `(a, b)`. -/
  | pair (A B : RawTy) (a b : RawTm) : RawTm
  /-- First projection `fst p`. -/
  | fst (A B : RawTy) (p : RawTm) : RawTm
  /-- Second projection `snd p`. -/
  | snd (A B : RawTy) (p : RawTm) : RawTm
  /-- Hom-type introduction `hom_intro α : Id_A(M, N)`. -/
  | homIntro (A : RawTy) (M N : RawTm) (α : RawTmEq) : RawTm
  /-- Universe code `boolCode : U` decoding to `Bool`. -/
  | boolCode : RawTm
  /-- Universe code `unitCode : U` decoding to `Unit`. -/
  | unitCode : RawTm

/-- Raw term equivalences `Γ ⊢ α : M₁ ≃_A M₂` of 2DTT. -/
inductive RawTmEq : Type
  /-- Reflexivity `refl_M : M ≃_A M`. -/
  | refl (M : RawTm) : RawTmEq
  /-- Inverse `α⁻¹ : M₂ ≃_A M₁`. -/
  | symm (α : RawTmEq) : RawTmEq
  /-- Transitivity `α₁ ≫ α₂ : M₁ ≃_A M₃`. -/
  | trans (M₂ : RawTm) (α₁ α₂ : RawTmEq) : RawTmEq
  /-- Substitution on term equivalences `α[θ]`. -/
  | substTmEq (Δ : RawCtx) (A : RawTy) (M₁ M₂ : RawTm) (α : RawTmEq) (θ : RawSub) : RawTmEq
  /-- Term-family functoriality `resp M δ : map_A δ M[θ₁] ≃_{A[θ₂]} M[θ₂]`
  (`main.tex:1041-1045, 1133`). -/
  | resp (Δ : RawCtx) (A : RawTy) (M : RawTm) (δ : RawSubEq) : RawTmEq
  /-- Action of `map_A δ` on term equivalences `map_A δ α`. -/
  | mapEq (Δ : RawCtx) (A : RawTy) (δ : RawSubEq) (M₁ M₂ : RawTm) (α : RawTmEq) : RawTmEq
  /-- Second projection of a substitution equivalence `qEq δ`. -/
  | qEq (Δ : RawCtx) (A : RawTy) (δ : RawSubEq) : RawTmEq
  /-- Function extensionality `funext` for `Π`-types (`main.tex:1018`). -/
  | funext (A B : RawTy) (f₁ f₂ : RawTm) (α : RawTmEq) : RawTmEq
  /-- Congruence of application `appEq α β`. -/
  | appEq (A B : RawTy) (f₁ f₂ a₁ a₂ : RawTm) (α β : RawTmEq) : RawTmEq
  /-- Equivalence constructor for `Σ`-types `pairEq α β`. -/
  | pairEq (A B : RawTy) (a₁ a₂ b₁ b₂ : RawTm) (α β : RawTmEq) : RawTmEq
  /-- First projection of a `Σ`-equivalence `fstEq α`. -/
  | fstEq (A B : RawTy) (p₁ p₂ : RawTm) (α : RawTmEq) : RawTmEq
  /-- Second projection of a `Σ`-equivalence `sndEq α`. -/
  | sndEq (A B : RawTy) (p₁ p₂ : RawTm) (α : RawTmEq) : RawTmEq
  /-- Hom-type elimination `hom_elim p : M ≃_A N`. -/
  | homElim (A : RawTy) (M N p : RawTm) : RawTmEq
  /-- Univalence constructor `ua a b f g fg gf : a ≃_U b` (`main.tex:1018`). -/
  | ua (a b f g fg gf : RawTm) : RawTmEq

end

/-! ### Derived Syntactic Combinators -/

/-- Weakened substitution equivalence `p(δ) : (θ₁ ≫ wk) ≃_Δ (θ₂ ≫ wk)`. -/
@[expose]
def wkEqSub (Δ : RawCtx) (A : RawTy) (δ : RawSubEq) : RawSubEq :=
  .compEq (.ext Δ A) δ (.refl (.wk Δ A))

/-- Lifted substitution `θ⁺ : (Γ, A[θ]) → (Δ, A)` for `Γ ⊢ θ : Δ`. -/
@[expose]
def liftSub (Γ Δ : RawCtx) (A : RawTy) (θ : RawSub) : RawSub :=
  .ext Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ) (.q Γ (.substTy Δ A θ))

/-- Singleton substitution `(id Γ, a) : Γ → (Γ, A)`. -/
@[expose]
def subSingle (Γ : RawCtx) (A : RawTy) (a : RawTm) : RawSub :=
  .ext Γ A (.id Γ) a

/-- Singleton substitution equivalence `(refl (id Γ), α) : (id Γ, a₁) ≃_{Γ, A} (id Γ, a₂)`. -/
@[expose]
def subEqSingle (Γ : RawCtx) (A : RawTy) (a₁ a₂ : RawTm) (α : RawTmEq) : RawSubEq :=
  .extEq Γ A a₁ a₂ (.refl (.id Γ)) α

/-- Non-dependent function type `A → B` in context `Γ`. -/
@[expose]
def arrTy (Γ : RawCtx) (A B : RawTy) : RawTy :=
  .pi A (.substTy Γ B (.wk Γ A))

/-- Weakened application `app f[wk] q` in context `(Γ, A)`. -/
@[expose]
def wkApp (Γ : RawCtx) (A B : RawTy) (f : RawTm) : RawTm :=
  .app (.substTy Γ A (.wk Γ A))
    (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
    (.substTm Γ (.pi A B) f (.wk Γ A)) (.q Γ A)

/-- Transport `coeU Γ a b α M : El b` along a universe equivalence `Γ ⊢ α : a ≃_U b`. -/
@[expose]
def coeU (Γ : RawCtx) (a b : RawTm) (α : RawTmEq) (M : RawTm) : RawTm :=
  .map (.ext .empty .univ) (.el (.q .empty .univ))
    (.extEq .empty .univ a b (.empEq Γ) α) M

/-- Action of `coeU` on a term equivalence `β : M₁ ≃_{El a} M₂`. -/
@[expose]
def coeUEq (Γ : RawCtx) (a b : RawTm) (α : RawTmEq) (M₁ M₂ : RawTm) (β : RawTmEq) : RawTmEq :=
  .mapEq (.ext .empty .univ) (.el (.q .empty .univ))
    (.extEq .empty .univ a b (.empEq Γ) α) M₁ M₂ β

/-- Type of the right-inverse witness `∀ y : El b, f (g y) =_{El b} y` for `ua`. -/
@[expose]
def uaRightInvTy (Γ : RawCtx) (a b f g : RawTm) : RawTy :=
  let eb := RawTy.el b
  let ea := RawTy.el a
  let w := RawSub.wk Γ eb
  let f' := RawTm.substTm Γ (arrTy Γ ea eb) f w
  let g' := RawTm.substTm Γ (arrTy Γ eb ea) g w
  let gx := RawTm.app (.substTy Γ eb w)
    (.substTy Γ ea (.comp (.ext Γ eb) (.wk (.ext Γ eb) (.substTy Γ eb w)) w))
    g' (.q Γ eb)
  let fgx := RawTm.app (.substTy Γ ea w)
    (.substTy Γ eb (.comp (.ext Γ eb) (.wk (.ext Γ eb) (.substTy Γ ea w)) w))
    f' gx
  .pi eb (.idTy (.substTy Γ eb w) fgx (.q Γ eb))

/-- Type of the left-inverse witness `∀ x : El a, g (f x) =_{El a} x` for `ua`. -/
@[expose]
def uaLeftInvTy (Γ : RawCtx) (a b f g : RawTm) : RawTy :=
  uaRightInvTy Γ b a g f

/-- The 12 judgement forms of Two-Dimensional Type Theory (`main.tex:329-341, 1008-1045`). -/
inductive Judgement : Type
  /-- Context well-formedness `⊢ Γ ctx`. -/
  | wfCtx (Γ : RawCtx)
  /-- Context definitional equality `⊢ Γ₁ ≡ Γ₂ ctx`. -/
  | eqCtx (Γ₁ Γ₂ : RawCtx)
  /-- Substitution typing `Γ ⊢ θ : Δ`. -/
  | wfSub (Γ : RawCtx) (θ : RawSub) (Δ : RawCtx)
  /-- Substitution definitional equality `Γ ⊢ θ₁ ≡ θ₂ : Δ`. -/
  | eqSub (Γ : RawCtx) (θ₁ θ₂ : RawSub) (Δ : RawCtx)
  /-- Substitution equivalence typing `Γ ⊢ δ : θ₁ ≃_Δ θ₂`. -/
  | wfSubEq (Γ : RawCtx) (δ : RawSubEq) (θ₁ θ₂ : RawSub) (Δ : RawCtx)
  /-- Substitution equivalence equality `Γ ⊢ δ₁ ≡ δ₂ : θ₁ ≃_Δ θ₂`. -/
  | eqSubEq (Γ : RawCtx) (δ₁ δ₂ : RawSubEq) (θ₁ θ₂ : RawSub) (Δ : RawCtx)
  /-- Type formation `Γ ⊢ A Type`. -/
  | wfTy (Γ : RawCtx) (A : RawTy)
  /-- Type definitional equality `Γ ⊢ A₁ ≡ A₂ Type`. -/
  | eqTy (Γ : RawCtx) (A₁ A₂ : RawTy)
  /-- Term typing `Γ ⊢ M : A`. -/
  | wfTm (Γ : RawCtx) (M : RawTm) (A : RawTy)
  /-- Term definitional equality `Γ ⊢ M₁ ≡ M₂ : A`. -/
  | eqTm (Γ : RawCtx) (M₁ M₂ : RawTm) (A : RawTy)
  /-- Term equivalence typing `Γ ⊢ α : M₁ ≃_A M₂`. -/
  | wfTmEq (Γ : RawCtx) (α : RawTmEq) (M₁ M₂ : RawTm) (A : RawTy)
  /-- Term equivalence equality `Γ ⊢ α₁ ≡ α₂ : M₁ ≃_A M₂`. -/
  | eqTmEq (Γ : RawCtx) (α₁ α₂ : RawTmEq) (M₁ M₂ : RawTm) (A : RawTy)

/-- Inductive definition of all 12 judgement forms of Two-Dimensional Type Theory
(Licata–Harper 2012, `main.tex:1002-1055`). -/
inductive Judge : Judgement → Prop
  -- Contexts
  | wfCtx_empty : Judge (.wfCtx .empty)
  | wfCtx_ext {Γ A} : Judge (.wfCtx Γ) → Judge (.wfTy Γ A) → Judge (.wfCtx (.ext Γ A))
  | eqCtx_refl {Γ} : Judge (.wfCtx Γ) → Judge (.eqCtx Γ Γ)
  | eqCtx_symm {Γ₁ Γ₂} : Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqCtx Γ₂ Γ₁)
  | eqCtx_trans {Γ₁ Γ₂ Γ₃} : Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqCtx Γ₂ Γ₃) → Judge (.eqCtx Γ₁ Γ₃)
  | eqCtx_ext {Γ₁ Γ₂ A₁ A₂} : Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqTy Γ₁ A₁ A₂) →
      Judge (.eqCtx (.ext Γ₁ A₁) (.ext Γ₂ A₂))
  -- Substitutions
  | wfSub_id {Γ} : Judge (.wfCtx Γ) → Judge (.wfSub Γ (.id Γ) Γ)
  | wfSub_comp {Γ Δ Ξ θ₁ θ₂} : Judge (.wfSub Γ θ₁ Δ) → Judge (.wfSub Δ θ₂ Ξ) →
      Judge (.wfSub Γ (.comp Δ θ₁ θ₂) Ξ)
  | wfSub_emp {Γ} : Judge (.wfCtx Γ) → Judge (.wfSub Γ (.emp Γ) .empty)
  | wfSub_ext {Γ Δ A θ M} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Γ M (.substTy Δ A θ)) → Judge (.wfSub Γ (.ext Δ A θ M) (.ext Δ A))
  | wfSub_wk {Γ A} : Judge (.wfCtx Γ) → Judge (.wfTy Γ A) → Judge (.wfSub (.ext Γ A) (.wk Γ A) Γ)
  | wfSub_conv {Γ₁ Γ₂ Δ₁ Δ₂ θ} : Judge (.wfSub Γ₁ θ Δ₁) → Judge (.eqCtx Γ₁ Γ₂) →
      Judge (.eqCtx Δ₁ Δ₂) → Judge (.wfSub Γ₂ θ Δ₂)
  | eqSub_refl {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.eqSub Γ θ θ Δ)
  | eqSub_symm {Γ Δ θ₁ θ₂} : Judge (.eqSub Γ θ₁ θ₂ Δ) → Judge (.eqSub Γ θ₂ θ₁ Δ)
  | eqSub_trans {Γ Δ θ₁ θ₂ θ₃} : Judge (.eqSub Γ θ₁ θ₂ Δ) → Judge (.eqSub Γ θ₂ θ₃ Δ) →
      Judge (.eqSub Γ θ₁ θ₃ Δ)
  | eqSub_conv {Γ₁ Γ₂ Δ₁ Δ₂ θ₁ θ₂} : Judge (.eqSub Γ₁ θ₁ θ₂ Δ₁) → Judge (.eqCtx Γ₁ Γ₂) →
      Judge (.eqCtx Δ₁ Δ₂) → Judge (.eqSub Γ₂ θ₁ θ₂ Δ₂)
  | eqSub_id_cong {Γ₁ Γ₂} : Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqSub Γ₁ (.id Γ₁) (.id Γ₂) Γ₁)
  | eqSub_wk_cong {Γ₁ Γ₂ A₁ A₂} : Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqTy Γ₁ A₁ A₂) →
      Judge (.eqSub (.ext Γ₁ A₁) (.wk Γ₁ A₁) (.wk Γ₂ A₂) Γ₁)
  | eqSub_comp_cong {Γ Δ₁ Δ₂ Ξ θ₁ θ₁' θ₂ θ₂'} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqSub Γ θ₁ θ₁' Δ₁) → Judge (.eqSub Δ₁ θ₂ θ₂' Ξ) →
      Judge (.eqSub Γ (.comp Δ₁ θ₁ θ₂) (.comp Δ₂ θ₁' θ₂') Ξ)
  | eqSub_ext_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ M₁ M₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqSub Γ θ₁ θ₂ Δ₁) →
      Judge (.eqTm Γ M₁ M₂ (.substTy Δ₁ A₁ θ₁)) →
      Judge (.eqSub Γ (.ext Δ₁ A₁ θ₁ M₁) (.ext Δ₂ A₂ θ₂ M₂) (.ext Δ₁ A₁))
  | eqSub_id_comp {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.eqSub Γ (.comp Γ (.id Γ) θ) θ Δ)
  | eqSub_comp_id {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.eqSub Γ (.comp Δ θ (.id Δ)) θ Δ)
  | eqSub_comp_assoc {Γ Δ Ξ Θ θ₁ θ₂ θ₃} : Judge (.wfSub Γ θ₁ Δ) → Judge (.wfSub Δ θ₂ Ξ) →
      Judge (.wfSub Ξ θ₃ Θ) →
      Judge (.eqSub Γ (.comp Ξ (.comp Δ θ₁ θ₂) θ₃) (.comp Δ θ₁ (.comp Ξ θ₂ θ₃)) Θ)
  | eqSub_emp_uniq {Γ θ} : Judge (.wfSub Γ θ .empty) → Judge (.eqSub Γ θ (.emp Γ) .empty)
  | eqSub_ext_wk {Γ Δ A θ M} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Γ M (.substTy Δ A θ)) →
      Judge (.eqSub Γ (.comp (.ext Δ A) (.ext Δ A θ M) (.wk Δ A)) θ Δ)
  | eqSub_ext_eta {Γ Δ A θ} : Judge (.wfTy Δ A) → Judge (.wfSub Γ θ (.ext Δ A)) →
      Judge (.eqSub Γ (.ext Δ A (.comp (.ext Δ A) θ (.wk Δ A))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ)) θ (.ext Δ A))
  | eqSub_ext_comp {Γ' Γ Δ A σ θ M} : Judge (.wfSub Γ' σ Γ) → Judge (.wfSub Γ θ Δ) →
      Judge (.wfTy Δ A) → Judge (.wfTm Γ M (.substTy Δ A θ)) →
      Judge (.eqSub Γ' (.comp Γ σ (.ext Δ A θ M))
        (.ext Δ A (.comp Γ σ θ) (.substTm Γ (.substTy Δ A θ) M σ)) (.ext Δ A))
  -- Substitution Equivalences
  | wfSubEq_refl {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfSubEq Γ (.refl θ) θ θ Δ)
  | wfSubEq_symm {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ (.symm δ) θ₂ θ₁ Δ)
  | wfSubEq_trans {Γ Δ θ₁ θ₂ θ₃ δ₁ δ₂} : Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) →
      Judge (.wfSubEq Γ δ₂ θ₂ θ₃ Δ) → Judge (.wfSubEq Γ (.trans θ₂ δ₁ δ₂) θ₁ θ₃ Δ)
  | wfSubEq_compEq {Γ Δ Ξ θ₁ θ₂ σ₁ σ₂ δ₁ δ₂} : Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) →
      Judge (.wfSubEq Δ δ₂ σ₁ σ₂ Ξ) →
      Judge (.wfSubEq Γ (.compEq Δ δ₁ δ₂) (.comp Δ θ₁ σ₁) (.comp Δ θ₂ σ₂) Ξ)
  | wfSubEq_empEq {Γ} : Judge (.wfCtx Γ) → Judge (.wfSubEq Γ (.empEq Γ) (.emp Γ) (.emp Γ) .empty)
  | wfSubEq_extEq {Γ Δ A θ₁ θ₂ M₁ M₂ δ α} : Judge (.wfTy Δ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M₁ (.substTy Δ A θ₁)) → Judge (.wfTm Γ M₂ (.substTy Δ A θ₂)) →
      Judge (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)) →
      Judge (.wfSubEq Γ (.extEq Δ A M₁ M₂ δ α) (.ext Δ A θ₁ M₁) (.ext Δ A θ₂ M₂) (.ext Δ A))
  | wfSubEq_conv {Γ₁ Γ₂ Δ₁ Δ₂ θ₁ θ₁' θ₂ θ₂' δ} : Judge (.wfSubEq Γ₁ δ θ₁ θ₂ Δ₁) →
      Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqSub Γ₁ θ₁ θ₁' Δ₁) → Judge (.eqSub Γ₁ θ₂ θ₂' Δ₁) →
      Judge (.wfSubEq Γ₂ δ θ₁' θ₂' Δ₂)
  | eqSubEq_refl {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.eqSubEq Γ δ δ θ₁ θ₂ Δ)
  | eqSubEq_symm {Γ Δ θ₁ θ₂ δ₁ δ₂} : Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ δ₂ δ₁ θ₁ θ₂ Δ)
  | eqSubEq_trans {Γ Δ θ₁ θ₂ δ₁ δ₂ δ₃} : Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ δ₂ δ₃ θ₁ θ₂ Δ) → Judge (.eqSubEq Γ δ₁ δ₃ θ₁ θ₂ Δ)
  | eqSubEq_conv {Γ₁ Γ₂ Δ₁ Δ₂ θ₁ θ₁' θ₂ θ₂' δ₁ δ₂} : Judge (.eqSubEq Γ₁ δ₁ δ₂ θ₁ θ₂ Δ₁) →
      Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqSub Γ₁ θ₁ θ₁' Δ₁) → Judge (.eqSub Γ₁ θ₂ θ₂' Δ₁) →
      Judge (.eqSubEq Γ₂ δ₁ δ₂ θ₁' θ₂' Δ₂)
  | eqSubEq_refl_cong {Γ Δ θ₁ θ₂} : Judge (.eqSub Γ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.refl θ₁) (.refl θ₂) θ₁ θ₂ Δ)
  | eqSubEq_symm_cong {Γ Δ θ₁ θ₂ δ₁ δ₂} : Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.symm δ₁) (.symm δ₂) θ₂ θ₁ Δ)
  | eqSubEq_trans_cong {Γ Δ θ₁ θ₂ θ₂' θ₃ δ₁ δ₁' δ₂ δ₂'} : Judge (.eqSub Γ θ₂ θ₂' Δ) →
      Judge (.eqSubEq Γ δ₁ δ₁' θ₁ θ₂ Δ) → Judge (.eqSubEq Γ δ₂ δ₂' θ₂ θ₃ Δ) →
      Judge (.eqSubEq Γ (.trans θ₂ δ₁ δ₂) (.trans θ₂' δ₁' δ₂') θ₁ θ₃ Δ)
  | eqSubEq_compEq_cong {Γ Δ₁ Δ₂ Ξ θ₁ θ₂ σ₁ σ₂ δ₁ δ₁' δ₂ δ₂'} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqSubEq Γ δ₁ δ₁' θ₁ θ₂ Δ₁) → Judge (.eqSubEq Δ₁ δ₂ δ₂' σ₁ σ₂ Ξ) →
      Judge (.eqSubEq Γ (.compEq Δ₁ δ₁ δ₂) (.compEq Δ₂ δ₁' δ₂')
        (.comp Δ₁ θ₁ σ₁) (.comp Δ₁ θ₂ σ₂) Ξ)
  | eqSubEq_extEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ M₁ M₁' M₂ M₂' δ₁ δ₂ α₁ α₂} :
      Judge (.eqCtx Δ₁ Δ₂) → Judge (.eqTy Δ₁ A₁ A₂) →
      Judge (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)) → Judge (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₂)) →
      Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁) →
      Judge (.eqTmEq Γ α₁ α₂ (.map Δ₁ A₁ δ₁ M₁) M₂ (.substTy Δ₁ A₁ θ₂)) →
      Judge (.eqSubEq Γ (.extEq Δ₁ A₁ M₁ M₂ δ₁ α₁) (.extEq Δ₂ A₂ M₁' M₂' δ₂ α₂)
        (.ext Δ₁ A₁ θ₁ M₁) (.ext Δ₁ A₁ θ₂ M₂) (.ext Δ₁ A₁))
  | eqSubEq_id_trans {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.trans θ₁ (.refl θ₁) δ) δ θ₁ θ₂ Δ)
  | eqSubEq_trans_id {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.trans θ₂ δ (.refl θ₂)) δ θ₁ θ₂ Δ)
  | eqSubEq_trans_assoc {Γ Δ θ₁ θ₂ θ₃ θ₄ δ₁ δ₂ δ₃} :
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ δ₂ θ₂ θ₃ Δ) →
      Judge (.wfSubEq Γ δ₃ θ₃ θ₄ Δ) →
      Judge (.eqSubEq Γ (.trans θ₃ (.trans θ₂ δ₁ δ₂) δ₃)
        (.trans θ₂ δ₁ (.trans θ₃ δ₂ δ₃)) θ₁ θ₄ Δ)
  | eqSubEq_symm_trans {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.trans θ₁ (.symm δ) δ) (.refl θ₂) θ₂ θ₂ Δ)
  | eqSubEq_trans_symm {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.trans θ₂ δ (.symm δ)) (.refl θ₁) θ₁ θ₁ Δ)
  | eqSubEq_compEq_refl {Γ Δ Ξ θ σ} : Judge (.wfSub Γ θ Δ) → Judge (.wfSub Δ σ Ξ) →
      Judge (.eqSubEq Γ (.compEq Δ (.refl θ) (.refl σ)) (.refl (.comp Δ θ σ))
        (.comp Δ θ σ) (.comp Δ θ σ) Ξ)
  | eqSubEq_compEq_interchange {Γ Δ Ξ θ₁ θ₂ θ₃ σ₁ σ₂ σ₃ δ₁ δ₁' δ₂ δ₂'} :
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ δ₁' θ₂ θ₃ Δ) →
      Judge (.wfSubEq Δ δ₂ σ₁ σ₂ Ξ) → Judge (.wfSubEq Δ δ₂' σ₂ σ₃ Ξ) →
      Judge (.eqSubEq Γ (.compEq Δ (.trans θ₂ δ₁ δ₁') (.trans σ₂ δ₂ δ₂'))
        (.trans (.comp Δ θ₂ σ₂) (.compEq Δ δ₁ δ₂) (.compEq Δ δ₁' δ₂'))
        (.comp Δ θ₁ σ₁) (.comp Δ θ₃ σ₃) Ξ)
  | eqSubEq_compEq_id_left {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.compEq Γ (.refl (.id Γ)) δ) δ θ₁ θ₂ Δ)
  | eqSubEq_compEq_id_right {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqSubEq Γ (.compEq Δ δ (.refl (.id Δ))) δ θ₁ θ₂ Δ)
  | eqSubEq_compEq_assoc {Γ Δ Ξ Θ θ₁ θ₂ σ₁ σ₂ τ₁ τ₂ δ₁ δ₂ δ₃} :
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Δ δ₂ σ₁ σ₂ Ξ) →
      Judge (.wfSubEq Ξ δ₃ τ₁ τ₂ Θ) →
      Judge (.eqSubEq Γ (.compEq Ξ (.compEq Δ δ₁ δ₂) δ₃) (.compEq Δ δ₁ (.compEq Ξ δ₂ δ₃))
        (.comp Ξ (.comp Δ θ₁ σ₁) τ₁) (.comp Ξ (.comp Δ θ₂ σ₂) τ₂) Θ)
  | eqSubEq_empEq_uniq {Γ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ .empty) →
      Judge (.eqSubEq Γ δ (.empEq Γ) (.emp Γ) (.emp Γ) .empty)
  | eqSubEq_extEq_wk {Γ Δ A θ₁ θ₂ M₁ M₂ δ α} : Judge (.wfTy Δ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M₁ (.substTy Δ A θ₁)) → Judge (.wfTm Γ M₂ (.substTy Δ A θ₂)) →
      Judge (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)) →
      Judge (.eqSubEq Γ (wkEqSub Δ A (.extEq Δ A M₁ M₂ δ α)) δ θ₁ θ₂ Δ)
  | eqSubEq_extEq_eta {Γ Δ A θ₁ θ₂ δ} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) →
      Judge (.eqSubEq Γ (.extEq Δ A
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
          (wkEqSub Δ A δ) (.qEq Δ A δ)) δ θ₁ θ₂ (.ext Δ A))
  | eqSubEq_extEq_refl {Γ Δ A θ M} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Γ M (.substTy Δ A θ)) →
      Judge (.eqSubEq Γ (.extEq Δ A M M (.refl θ) (.refl M)) (.refl (.ext Δ A θ M))
        (.ext Δ A θ M) (.ext Δ A θ M) (.ext Δ A))
  | eqSubEq_extEq_trans {Γ Δ A θ₁ θ₂ θ₃ M₁ M₂ M₃ δ₁ δ₂ α₁ α₂} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ δ₂ θ₂ θ₃ Δ) →
      Judge (.wfTm Γ M₁ (.substTy Δ A θ₁)) → Judge (.wfTm Γ M₂ (.substTy Δ A θ₂)) →
      Judge (.wfTm Γ M₃ (.substTy Δ A θ₃)) →
      Judge (.wfTmEq Γ α₁ (.map Δ A δ₁ M₁) M₂ (.substTy Δ A θ₂)) →
      Judge (.wfTmEq Γ α₂ (.map Δ A δ₂ M₂) M₃ (.substTy Δ A θ₃)) →
      Judge (.eqSubEq Γ
        (.trans (.ext Δ A θ₂ M₂) (.extEq Δ A M₁ M₂ δ₁ α₁) (.extEq Δ A M₂ M₃ δ₂ α₂))
        (.extEq Δ A M₁ M₃ (.trans θ₂ δ₁ δ₂)
          (.trans (.map Δ A δ₂ M₂) (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) M₂ α₁) α₂))
        (.ext Δ A θ₁ M₁) (.ext Δ A θ₃ M₃) (.ext Δ A))
  | eqSubEq_extEq_comp_left {Γ' Γ Δ A σ θ₁ θ₂ M₁ M₂ δ α} : Judge (.wfSub Γ' σ Γ) →
      Judge (.wfTy Δ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M₁ (.substTy Δ A θ₁)) → Judge (.wfTm Γ M₂ (.substTy Δ A θ₂)) →
      Judge (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)) →
      Judge (.eqSubEq Γ' (.compEq Γ (.refl σ) (.extEq Δ A M₁ M₂ δ α))
        (.extEq Δ A (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₂) M₂ σ)
          (.compEq Γ (.refl σ) δ) (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) M₂ α σ))
        (.comp Γ σ (.ext Δ A θ₁ M₁)) (.comp Γ σ (.ext Δ A θ₂ M₂)) (.ext Δ A))
  | eqSubEq_ext_compEq {Γ' Γ Δ A σ₁ σ₂ δ θ M} :
      Judge (.wfSubEq Γ' δ σ₁ σ₂ Γ) → Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Γ M (.substTy Δ A θ)) →
      Judge (.eqSubEq Γ' (.compEq Γ δ (.refl (.ext Δ A θ M)))
        (.extEq Δ A (.substTm Γ (.substTy Δ A θ) M σ₁) (.substTm Γ (.substTy Δ A θ) M σ₂)
          (.compEq Γ δ (.refl θ)) (.resp Γ (.substTy Δ A θ) M δ))
        (.comp Γ σ₁ (.ext Δ A θ M)) (.comp Γ σ₂ (.ext Δ A θ M)) (.ext Δ A))
  -- Types
  | wfTy_substTy {Γ Δ A θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy Γ (.substTy Δ A θ))
  | wfTy_bool {Γ} : Judge (.wfCtx Γ) → Judge (.wfTy Γ .bool)
  | wfTy_unit {Γ} : Judge (.wfCtx Γ) → Judge (.wfTy Γ .unit)
  | wfTy_pi {Γ A B} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) → Judge (.wfTy Γ (.pi A B))
  | wfTy_sigma {Γ A B} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTy Γ (.sigma A B))
  | wfTy_idTy {Γ A M N} : Judge (.wfTy Γ A) → Judge (.wfTm Γ M A) → Judge (.wfTm Γ N A) →
      Judge (.wfTy Γ (.idTy A M N))
  | wfTy_univ {Γ} : Judge (.wfCtx Γ) → Judge (.wfTy Γ .univ)
  | wfTy_el {Γ c} : Judge (.wfTm Γ c .univ) → Judge (.wfTy Γ (.el c))
  | wfTy_conv {Γ₁ Γ₂ A} : Judge (.wfTy Γ₁ A) → Judge (.eqCtx Γ₁ Γ₂) → Judge (.wfTy Γ₂ A)
  | eqTy_refl {Γ A} : Judge (.wfTy Γ A) → Judge (.eqTy Γ A A)
  | eqTy_symm {Γ A₁ A₂} : Judge (.eqTy Γ A₁ A₂) → Judge (.eqTy Γ A₂ A₁)
  | eqTy_trans {Γ A₁ A₂ A₃} : Judge (.eqTy Γ A₁ A₂) → Judge (.eqTy Γ A₂ A₃) →
      Judge (.eqTy Γ A₁ A₃)
  | eqTy_conv {Γ₁ Γ₂ A₁ A₂} : Judge (.eqTy Γ₁ A₁ A₂) → Judge (.eqCtx Γ₁ Γ₂) →
      Judge (.eqTy Γ₂ A₁ A₂)
  | eqTy_substTy_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqSub Γ θ₁ θ₂ Δ₁) → Judge (.eqTy Δ₁ A₁ A₂) →
      Judge (.eqTy Γ (.substTy Δ₁ A₁ θ₁) (.substTy Δ₂ A₂ θ₂))
  | eqTy_pi_cong {Γ A₁ A₂ B₁ B₂} : Judge (.eqTy Γ A₁ A₂) → Judge (.eqTy (.ext Γ A₁) B₁ B₂) →
      Judge (.eqTy Γ (.pi A₁ B₁) (.pi A₂ B₂))
  | eqTy_sigma_cong {Γ A₁ A₂ B₁ B₂} : Judge (.eqTy Γ A₁ A₂) → Judge (.eqTy (.ext Γ A₁) B₁ B₂) →
      Judge (.eqTy Γ (.sigma A₁ B₁) (.sigma A₂ B₂))
  | eqTy_idTy_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTm Γ M₁ M₂ A₁) → Judge (.eqTm Γ N₁ N₂ A₁) →
      Judge (.eqTy Γ (.idTy A₁ M₁ N₁) (.idTy A₂ M₂ N₂))
  | eqTy_el_cong {Γ c₁ c₂} : Judge (.eqTm Γ c₁ c₂ .univ) → Judge (.eqTy Γ (.el c₁) (.el c₂))
  | eqTy_substTy_id {Γ A} : Judge (.wfTy Γ A) → Judge (.eqTy Γ (.substTy Γ A (.id Γ)) A)
  | eqTy_substTy_comp {Γ Δ Ξ A θ₁ θ₂} : Judge (.wfSub Γ θ₁ Δ) → Judge (.wfSub Δ θ₂ Ξ) →
      Judge (.wfTy Ξ A) →
      Judge (.eqTy Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁) (.substTy Ξ A (.comp Δ θ₁ θ₂)))
  | eqTy_bool_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.eqTy Γ (.substTy Δ .bool θ) .bool)
  | eqTy_unit_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.eqTy Γ (.substTy Δ .unit θ) .unit)
  | eqTy_pi_subst {Γ Δ A B θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) →
      Judge (.eqTy Γ (.substTy Δ (.pi A B) θ)
        (.pi (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))))
  | eqTy_sigma_subst {Γ Δ A B θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) →
      Judge (.eqTy Γ (.substTy Δ (.sigma A B) θ)
        (.sigma (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))))
  | eqTy_idTy_subst {Γ Δ A M N θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Δ M A) → Judge (.wfTm Δ N A) →
      Judge (.eqTy Γ (.substTy Δ (.idTy A M N) θ)
        (.idTy (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)))
  | eqTy_univ_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) → Judge (.eqTy Γ (.substTy Δ .univ θ) .univ)
  | eqTy_el_subst {Γ Δ c θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTm Δ c .univ) →
      Judge (.eqTy Γ (.substTy Δ (.el c) θ) (.el (.substTm Δ .univ c θ)))
  | eqTy_el_boolCode {Γ} : Judge (.wfCtx Γ) → Judge (.eqTy Γ (.el .boolCode) .bool)
  | eqTy_el_unitCode {Γ} : Judge (.wfCtx Γ) → Judge (.eqTy Γ (.el .unitCode) .unit)

  -- Terms
  | wfTm_substTm {Γ Δ A M θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Δ M A) → Judge (.wfTm Γ (.substTm Δ A M θ) (.substTy Δ A θ))
  | wfTm_q {Γ A} : Judge (.wfCtx Γ) → Judge (.wfTy Γ A) →
      Judge (.wfTm (.ext Γ A) (.q Γ A) (.substTy Γ A (.wk Γ A)))
  | wfTm_map {Γ Δ A θ₁ θ₂ δ M} : Judge (.wfTy Δ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M (.substTy Δ A θ₁)) →
      Judge (.wfTm Γ (.map Δ A δ M) (.substTy Δ A θ₂))
  | wfTm_true {Γ} : Judge (.wfCtx Γ) → Judge (.wfTm Γ .true .bool)
  | wfTm_false {Γ} : Judge (.wfCtx Γ) → Judge (.wfTm Γ .false .bool)
  | wfTm_boolInd {Γ C t f b} : Judge (.wfTy (.ext Γ .bool) C) →
      Judge (.wfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true))) →
      Judge (.wfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false))) →
      Judge (.wfTm Γ b .bool) →
      Judge (.wfTm Γ (.boolInd C t f b) (.substTy (.ext Γ .bool) C (subSingle Γ .bool b)))
  | wfTm_tt {Γ} : Judge (.wfCtx Γ) → Judge (.wfTm Γ .tt .unit)
  | wfTm_lam {Γ A B b} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm (.ext Γ A) b B) → Judge (.wfTm Γ (.lam A B b) (.pi A B))
  | wfTm_app {Γ A B f a} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ f (.pi A B)) → Judge (.wfTm Γ a A) →
      Judge (.wfTm Γ (.app A B f a) (.substTy (.ext Γ A) B (subSingle Γ A a)))
  | wfTm_pair {Γ A B a b} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ a A) → Judge (.wfTm Γ b (.substTy (.ext Γ A) B (subSingle Γ A a))) →
      Judge (.wfTm Γ (.pair A B a b) (.sigma A B))
  | wfTm_fst {Γ A B p} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ p (.sigma A B)) → Judge (.wfTm Γ (.fst A B p) A)
  | wfTm_snd {Γ A B p} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ p (.sigma A B)) →
      Judge (.wfTm Γ (.snd A B p) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))))
  | wfTm_homIntro {Γ A M N α} : Judge (.wfTy Γ A) → Judge (.wfTmEq Γ α M N A) →
      Judge (.wfTm Γ (.homIntro A M N α) (.idTy A M N))
  | wfTm_boolCode {Γ} : Judge (.wfCtx Γ) → Judge (.wfTm Γ .boolCode .univ)
  | wfTm_unitCode {Γ} : Judge (.wfCtx Γ) → Judge (.wfTm Γ .unitCode .univ)
  | wfTm_conv {Γ₁ Γ₂ A₁ A₂ M} : Judge (.wfTm Γ₁ M A₁) → Judge (.eqCtx Γ₁ Γ₂) →
      Judge (.eqTy Γ₁ A₁ A₂) → Judge (.wfTm Γ₂ M A₂)

  | eqTm_refl {Γ A M} : Judge (.wfTm Γ M A) → Judge (.eqTm Γ M M A)
  | eqTm_symm {Γ A M₁ M₂} : Judge (.eqTm Γ M₁ M₂ A) → Judge (.eqTm Γ M₂ M₁ A)
  | eqTm_trans {Γ A M₁ M₂ M₃} : Judge (.eqTm Γ M₁ M₂ A) → Judge (.eqTm Γ M₂ M₃ A) →
      Judge (.eqTm Γ M₁ M₃ A)
  | eqTm_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₂} : Judge (.eqTm Γ₁ M₁ M₂ A₁) → Judge (.eqCtx Γ₁ Γ₂) →
      Judge (.eqTy Γ₁ A₁ A₂) → Judge (.eqTm Γ₂ M₁ M₂ A₂)
  | eqTm_substTm_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₂ θ₁ θ₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqSub Γ θ₁ θ₂ Δ₁) → Judge (.eqTm Δ₁ M₁ M₂ A₁) →
      Judge (.eqTm Γ (.substTm Δ₁ A₁ M₁ θ₁) (.substTm Δ₂ A₂ M₂ θ₂) (.substTy Δ₁ A₁ θ₁))
  | eqTm_q_cong {Γ₁ Γ₂ A₁ A₂} : Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqTy Γ₁ A₁ A₂) →
      Judge (.eqTm (.ext Γ₁ A₁) (.q Γ₁ A₁) (.q Γ₂ A₂) (.substTy Γ₁ A₁ (.wk Γ₁ A₁)))
  | eqTm_map_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂ M₁ M₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁) →
      Judge (.eqTm Γ M₁ M₂ (.substTy Δ₁ A₁ θ₁)) →
      Judge (.eqTm Γ (.map Δ₁ A₁ δ₁ M₁) (.map Δ₂ A₂ δ₂ M₂) (.substTy Δ₁ A₁ θ₂))
  | eqTm_boolInd_cong {Γ C₁ C₂ t₁ t₂ f₁ f₂ b₁ b₂} : Judge (.eqTy (.ext Γ .bool) C₁ C₂) →
      Judge (.eqTm Γ t₁ t₂ (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool .true))) →
      Judge (.eqTm Γ f₁ f₂ (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool .false))) →
      Judge (.eqTm Γ b₁ b₂ .bool) → Judge (.eqTm Γ (.boolInd C₁ t₁ f₁ b₁) (.boolInd C₂ t₂ f₂ b₂)
        (.substTy (.ext Γ .bool) C₁ (subSingle Γ .bool b₁)))
  | eqTm_lam_cong {Γ A₁ A₂ B₁ B₂ b₁ b₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm (.ext Γ A₁) b₁ b₂ B₁) →
      Judge (.eqTm Γ (.lam A₁ B₁ b₁) (.lam A₂ B₂ b₂) (.pi A₁ B₁))
  | eqTm_app_cong {Γ A₁ A₂ B₁ B₂ f₁ f₂ a₁ a₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ f₁ f₂ (.pi A₁ B₁)) →
      Judge (.eqTm Γ a₁ a₂ A₁) → Judge (.eqTm Γ (.app A₁ B₁ f₁ a₁) (.app A₂ B₂ f₂ a₂)
        (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁)))
  | eqTm_pair_cong {Γ A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ a₁ a₂ A₁) →
      Judge (.eqTm Γ b₁ b₂ (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))) →
      Judge (.eqTm Γ (.pair A₁ B₁ a₁ b₁) (.pair A₂ B₂ a₂ b₂) (.sigma A₁ B₁))
  | eqTm_fst_cong {Γ A₁ A₂ B₁ B₂ p₁ p₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ p₁ p₂ (.sigma A₁ B₁)) →
      Judge (.eqTm Γ (.fst A₁ B₁ p₁) (.fst A₂ B₂ p₂) A₁)
  | eqTm_snd_cong {Γ A₁ A₂ B₁ B₂ p₁ p₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ p₁ p₂ (.sigma A₁ B₁)) →
      Judge (.eqTm Γ (.snd A₁ B₁ p₁) (.snd A₂ B₂ p₂)
        (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ (.fst A₁ B₁ p₁))))
  | eqTm_homIntro_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂ α₁ α₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTm Γ M₁ M₂ A₁) → Judge (.eqTm Γ N₁ N₂ A₁) →
      Judge (.eqTmEq Γ α₁ α₂ M₁ N₁ A₁) →
      Judge (.eqTm Γ (.homIntro A₁ M₁ N₁ α₁) (.homIntro A₂ M₂ N₂ α₂) (.idTy A₁ M₁ N₁))
  | eqTm_substTm_id {Γ A M} : Judge (.wfTy Γ A) → Judge (.wfTm Γ M A) →
      Judge (.eqTm Γ (.substTm Γ A M (.id Γ)) M A)
  | eqTm_substTm_comp {Γ Δ Ξ A M θ₁ θ₂} : Judge (.wfSub Γ θ₁ Δ) → Judge (.wfSub Δ θ₂ Ξ) →
      Judge (.wfTy Ξ A) → Judge (.wfTm Ξ M A) →
      Judge (.eqTm Γ (.substTm Δ (.substTy Ξ A θ₂) (.substTm Ξ A M θ₂) θ₁)
        (.substTm Ξ A M (.comp Δ θ₁ θ₂)) (.substTy Ξ A (.comp Δ θ₁ θ₂)))
  | eqTm_q_ext {Γ Δ A θ M} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Γ M (.substTy Δ A θ)) →
      Judge (.eqTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.ext Δ A θ M))
        M (.substTy Δ A θ))
  | eqTm_map_subst {Γ' Γ Δ A θ₁ θ₂ σ δ M} : Judge (.wfSub Γ' σ Γ) → Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ M (.substTy Δ A θ₁)) →
      Judge (.eqTm Γ' (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ)
        (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M σ))
        (.substTy Δ A (.comp Γ σ θ₂)))
  | eqTm_true_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.eqTm Γ (.substTm Δ .bool .true θ) .true .bool)
  | eqTm_false_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.eqTm Γ (.substTm Δ .bool .false θ) .false .bool)
  | eqTm_boolInd_subst {Γ Δ C t f b θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.wfTy (.ext Δ .bool) C) →
      Judge (.wfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true))) →
      Judge (.wfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false))) →
      Judge (.wfTm Δ b .bool) →
      Judge (.eqTm Γ
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b)) (.boolInd C t f b) θ)
        (.boolInd (.substTy (.ext Δ .bool) C (liftSub Γ Δ .bool θ))
          (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ)
          (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ)
          (.substTm Δ .bool b θ))
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ (.substTm Δ .bool b θ))))
  | eqTm_tt_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.eqTm Γ (.substTm Δ .unit .tt θ) .tt .unit)
  | eqTm_lam_subst {Γ Δ A B b θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm (.ext Δ A) b B) →
      Judge (.eqTm Γ (.substTm Δ (.pi A B) (.lam A B b) θ)
        (.lam (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm (.ext Δ A) B b (liftSub Γ Δ A θ)))
        (.substTy Δ (.pi A B) θ))
  | eqTm_app_subst {Γ Δ A B f a θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm Δ f (.pi A B)) → Judge (.wfTm Δ a A) →
      Judge (.eqTm Γ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ)
        (.app (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.pi A B) f θ) (.substTm Δ A a θ))
        (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a θ))))
  | eqTm_pair_subst {Γ Δ A B a b θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm Δ a A) →
      Judge (.wfTm Δ b (.substTy (.ext Δ A) B (subSingle Δ A a))) →
      Judge (.eqTm Γ (.substTm Δ (.sigma A B) (.pair A B a b) θ)
        (.pair (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ A a θ)
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) b θ))
        (.substTy Δ (.sigma A B) θ))
  | eqTm_fst_subst {Γ Δ A B p θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm Δ p (.sigma A B)) →
      Judge (.eqTm Γ (.substTm Δ A (.fst A B p) θ)
        (.fst (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.sigma A B) p θ))
        (.substTy Δ A θ))
  | eqTm_snd_subst {Γ Δ A B p θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm Δ p (.sigma A B)) →
      Judge (.eqTm Γ
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ)
        (.snd (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.sigma A B) p θ))
        (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p) θ))))
  | eqTm_homIntro_subst {Γ Δ A M N α θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTmEq Δ α M N A) →
      Judge (.eqTm Γ (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ)
        (.homIntro (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)
          (.substTmEq Δ A M N α θ))
        (.substTy Δ (.idTy A M N) θ))
  | eqTm_boolCode_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.eqTm Γ (.substTm Δ .univ .boolCode θ) .boolCode .univ)
  | eqTm_unitCode_subst {Γ Δ θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.eqTm Γ (.substTm Δ .univ .unitCode θ) .unitCode .univ)
  | eqTm_map_refl {Γ Δ A θ M} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Γ M (.substTy Δ A θ)) →
      Judge (.eqTm Γ (.map Δ A (.refl θ) M) M (.substTy Δ A θ))
  | eqTm_map_trans {Γ Δ A θ₁ θ₂ θ₃ δ₁ δ₂ M} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ δ₂ θ₂ θ₃ Δ) →
      Judge (.wfTm Γ M (.substTy Δ A θ₁)) →
      Judge (.eqTm Γ (.map Δ A (.trans θ₂ δ₁ δ₂) M)
        (.map Δ A δ₂ (.map Δ A δ₁ M)) (.substTy Δ A θ₃))
  | eqTm_map_substTy {Γ Δ Ξ A θ₁ θ₂ σ δ M} : Judge (.wfSub Δ σ Ξ) → Judge (.wfTy Ξ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ M (.substTy Ξ A (.comp Δ θ₁ σ))) →
      Judge (.eqTm Γ (.map Δ (.substTy Ξ A σ) δ M)
        (.map Ξ A (.compEq Δ δ (.refl σ)) M) (.substTy Ξ A (.comp Δ θ₂ σ)))
  | eqTm_map_bool {Γ Δ θ₁ θ₂ δ M} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ M .bool) →
      Judge (.eqTm Γ (.map Δ .bool δ M) M .bool)
  | eqTm_map_unit {Γ Δ θ₁ θ₂ δ M} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ M .unit) →
      Judge (.eqTm Γ (.map Δ .unit δ M) M .unit)
  | eqTm_map_univ {Γ Δ θ₁ θ₂ δ M} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ M .univ) →
      Judge (.eqTm Γ (.map Δ .univ δ M) M .univ)
  | eqTm_map_pi_app {Γ Δ A B θ₁ θ₂ δ f a} : Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ f (.substTy Δ (.pi A B) θ₁)) →
      Judge (.wfTm Γ a (.substTy Δ A θ₂)) →
      Judge (.eqTm Γ
        (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ f) a)
        (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
          (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            f (.map Δ A (.symm δ) a)))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ a)))
  | eqTm_map_sigma_fst {Γ Δ A B θ₁ θ₂ δ p} : Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ p (.substTy Δ (.sigma A B) θ₁)) →
      Judge (.eqTm Γ
        (.fst (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ p))
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
        (.substTy Δ A θ₂))
  | eqTm_map_sigma_snd {Γ Δ A B θ₁ θ₂ δ p} : Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ p (.substTy Δ (.sigma A B) θ₁)) →
      Judge (.eqTm Γ
        (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ p))
        (.map (.ext Δ A) B
          (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)
            (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
            δ (.refl (.map Δ A δ
              (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))))
          (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p)))))
  | eqTm_map_idTy {Γ Δ A M N θ₁ θ₂ δ p} : Judge (.wfTy Δ A) → Judge (.wfTm Δ M A) →
      Judge (.wfTm Δ N A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ p (.substTy Δ (.idTy A M N) θ₁)) →
      Judge (.eqTm Γ
        (.map Δ (.idTy A M N) δ p)
        (.homIntro (.substTy Δ A θ₂) (.substTm Δ A M θ₂) (.substTm Δ A N θ₂)
          (.trans (.map Δ A δ (.substTm Δ A M θ₁))
            (.symm (.resp Δ A M δ))
            (.trans (.map Δ A δ (.substTm Δ A N θ₁))
              (.mapEq Δ A δ (.substTm Δ A M θ₁) (.substTm Δ A N θ₁)
                (.homElim (.substTy Δ A θ₁) (.substTm Δ A M θ₁) (.substTm Δ A N θ₁) p))
              (.resp Δ A N δ))))
        (.substTy Δ (.idTy A M N) θ₂))
  | eqTm_map_el {Γ Δ c θ₁ θ₂ δ M} : Judge (.wfTm Δ c .univ) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M (.el (.substTm Δ .univ c θ₁))) →
      Judge (.eqTm Γ (.map Δ (.el c) δ M)
        (coeU Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M)
        (.el (.substTm Δ .univ c θ₂)))
  | eqTm_coeU_ua {Γ a b f g fg gf M} : Judge (.wfTm Γ a .univ) → Judge (.wfTm Γ b .univ) →
      Judge (.wfTm Γ f (arrTy Γ (.el a) (.el b))) →
      Judge (.wfTm Γ g (arrTy Γ (.el b) (.el a))) →
      Judge (.wfTm Γ fg (uaRightInvTy Γ a b f g)) →
      Judge (.wfTm Γ gf (uaLeftInvTy Γ a b f g)) →
      Judge (.wfTm Γ M (.el a)) →
      Judge (.eqTm Γ (coeU Γ a b (.ua a b f g fg gf) M)
        (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M) (.el b))
  | eqTm_coeU_symm_ua {Γ a b f g fg gf N} : Judge (.wfTm Γ a .univ) → Judge (.wfTm Γ b .univ) →
      Judge (.wfTm Γ f (arrTy Γ (.el a) (.el b))) →
      Judge (.wfTm Γ g (arrTy Γ (.el b) (.el a))) →
      Judge (.wfTm Γ fg (uaRightInvTy Γ a b f g)) →
      Judge (.wfTm Γ gf (uaLeftInvTy Γ a b f g)) →
      Judge (.wfTm Γ N (.el b)) →
      Judge (.eqTm Γ (coeU Γ b a (.symm (.ua a b f g fg gf)) N)
        (.app (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g N) (.el a))
  | eqTm_boolInd_true {Γ C t f} : Judge (.wfTy (.ext Γ .bool) C) →
      Judge (.wfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true))) →
      Judge (.wfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false))) →
      Judge (.eqTm Γ (.boolInd C t f .true) t
        (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true)))
  | eqTm_boolInd_false {Γ C t f} : Judge (.wfTy (.ext Γ .bool) C) →
      Judge (.wfTm Γ t (.substTy (.ext Γ .bool) C (subSingle Γ .bool .true))) →
      Judge (.wfTm Γ f (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false))) →
      Judge (.eqTm Γ (.boolInd C t f .false) f
        (.substTy (.ext Γ .bool) C (subSingle Γ .bool .false)))
  | eqTm_unit_eta {Γ M} : Judge (.wfTm Γ M .unit) → Judge (.eqTm Γ M .tt .unit)
  | eqTm_pi_beta {Γ A B b a} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm (.ext Γ A) b B) → Judge (.wfTm Γ a A) →
      Judge (.eqTm Γ (.app A B (.lam A B b) a)
        (.substTm (.ext Γ A) B b (subSingle Γ A a))
        (.substTy (.ext Γ A) B (subSingle Γ A a)))
  | eqTm_pi_eta {Γ A B f} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ f (.pi A B)) →
      Judge (.eqTm Γ (.lam A B (wkApp Γ A B f)) f (.pi A B))
  | eqTm_sigma_beta1 {Γ A B a b} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ a A) → Judge (.wfTm Γ b (.substTy (.ext Γ A) B (subSingle Γ A a))) →
      Judge (.eqTm Γ (.fst A B (.pair A B a b)) a A)
  | eqTm_sigma_beta2 {Γ A B a b} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ a A) → Judge (.wfTm Γ b (.substTy (.ext Γ A) B (subSingle Γ A a))) →
      Judge (.eqTm Γ (.snd A B (.pair A B a b)) b
        (.substTy (.ext Γ A) B (subSingle Γ A a)))
  | eqTm_sigma_eta {Γ A B p} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ p (.sigma A B)) →
      Judge (.eqTm Γ (.pair A B (.fst A B p) (.snd A B p)) p (.sigma A B))
  | eqTm_id_eta {Γ A M N p} : Judge (.wfTy Γ A) → Judge (.wfTm Γ M A) →
      Judge (.wfTm Γ N A) → Judge (.wfTm Γ p (.idTy A M N)) →
      Judge (.eqTm Γ (.homIntro A M N (.homElim A M N p)) p (.idTy A M N))

  -- Term Equivalences
  | wfTmEq_refl {Γ A M} : Judge (.wfTm Γ M A) → Judge (.wfTmEq Γ (.refl M) M M A)
  | wfTmEq_symm {Γ A M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.wfTmEq Γ (.symm α) M₂ M₁ A)
  | wfTmEq_trans {Γ A M₁ M₂ M₃ α₁ α₂} : Judge (.wfTmEq Γ α₁ M₁ M₂ A) →
      Judge (.wfTmEq Γ α₂ M₂ M₃ A) → Judge (.wfTmEq Γ (.trans M₂ α₁ α₂) M₁ M₃ A)
  | wfTmEq_substTmEq {Γ Δ A M₁ M₂ α θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTmEq Δ α M₁ M₂ A) →
      Judge (.wfTmEq Γ (.substTmEq Δ A M₁ M₂ α θ)
        (.substTm Δ A M₁ θ) (.substTm Δ A M₂ θ) (.substTy Δ A θ))
  | wfTmEq_resp {Γ Δ A M θ₁ θ₂ δ} : Judge (.wfTy Δ A) → Judge (.wfTm Δ M A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ (.resp Δ A M δ) (.map Δ A δ (.substTm Δ A M θ₁))
        (.substTm Δ A M θ₂) (.substTy Δ A θ₂))
  | wfTmEq_mapEq {Γ Δ A θ₁ θ₂ δ M₁ M₂ α} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁)) →
      Judge (.wfTmEq Γ (.mapEq Δ A δ M₁ M₂ α)
        (.map Δ A δ M₁) (.map Δ A δ M₂) (.substTy Δ A θ₂))
  | wfTmEq_qEq {Γ Δ A θ₁ θ₂ δ} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) →
      Judge (.wfTmEq Γ (.qEq Δ A δ)
        (.map Δ A (wkEqSub Δ A δ)
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
        (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))))
  | wfTmEq_funext {Γ A B f₁ f₂ α} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ f₁ (.pi A B)) → Judge (.wfTm Γ f₂ (.pi A B)) →
      Judge (.wfTmEq (.ext Γ A) α (wkApp Γ A B f₁) (wkApp Γ A B f₂) B) →
      Judge (.wfTmEq Γ (.funext A B f₁ f₂ α) f₁ f₂ (.pi A B))
  | wfTmEq_appEq {Γ A B f₁ f₂ a₁ a₂ α β} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTmEq Γ α f₁ f₂ (.pi A B)) → Judge (.wfTmEq Γ β a₁ a₂ A) →
      Judge (.wfTmEq Γ (.appEq A B f₁ f₂ a₁ a₂ α β)
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B f₁ a₁))
        (.app A B f₂ a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂)))
  | wfTmEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTmEq Γ α a₁ a₂ A) →
      Judge (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁))) →
      Judge (.wfTm Γ b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂))) →
      Judge (.wfTmEq Γ β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂
        (.substTy (.ext Γ A) B (subSingle Γ A a₂))) →
      Judge (.wfTmEq Γ (.pairEq A B a₁ a₂ b₁ b₂ α β)
        (.pair A B a₁ b₁) (.pair A B a₂ b₂) (.sigma A B))
  | wfTmEq_fstEq {Γ A B p₁ p₂ α} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTmEq Γ α p₁ p₂ (.sigma A B)) →
      Judge (.wfTmEq Γ (.fstEq A B p₁ p₂ α) (.fst A B p₁) (.fst A B p₂) A)
  | wfTmEq_sndEq {Γ A B p₁ p₂ α} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTmEq Γ α p₁ p₂ (.sigma A B)) →
      Judge (.wfTmEq Γ (.sndEq A B p₁ p₂ α)
        (.map (.ext Γ A) B
          (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α)) (.snd A B p₁))
        (.snd A B p₂) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₂))))
  | wfTmEq_homElim {Γ A M N p} : Judge (.wfTy Γ A) → Judge (.wfTm Γ M A) →
      Judge (.wfTm Γ N A) → Judge (.wfTm Γ p (.idTy A M N)) →
      Judge (.wfTmEq Γ (.homElim A M N p) M N A)
  | wfTmEq_ua {Γ a b f g fg gf} : Judge (.wfTm Γ a .univ) → Judge (.wfTm Γ b .univ) →
      Judge (.wfTm Γ f (arrTy Γ (.el a) (.el b))) →
      Judge (.wfTm Γ g (arrTy Γ (.el b) (.el a))) →
      Judge (.wfTm Γ fg (uaRightInvTy Γ a b f g)) →
      Judge (.wfTm Γ gf (uaLeftInvTy Γ a b f g)) →
      Judge (.wfTmEq Γ (.ua a b f g fg gf) a b .univ)
  | wfTmEq_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₁' M₂ M₂' α} : Judge (.wfTmEq Γ₁ α M₁ M₂ A₁) →
      Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqTy Γ₁ A₁ A₂) →
      Judge (.eqTm Γ₁ M₁ M₁' A₁) → Judge (.eqTm Γ₁ M₂ M₂' A₁) →
      Judge (.wfTmEq Γ₂ α M₁' M₂' A₂)

  | eqTmEq_refl {Γ A M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.eqTmEq Γ α α M₁ M₂ A)
  | eqTmEq_symm {Γ A M₁ M₂ α₁ α₂} : Judge (.eqTmEq Γ α₁ α₂ M₁ M₂ A) →
      Judge (.eqTmEq Γ α₂ α₁ M₁ M₂ A)
  | eqTmEq_trans {Γ A M₁ M₂ α₁ α₂ α₃} : Judge (.eqTmEq Γ α₁ α₂ M₁ M₂ A) →
      Judge (.eqTmEq Γ α₂ α₃ M₁ M₂ A) → Judge (.eqTmEq Γ α₁ α₃ M₁ M₂ A)
  | eqTmEq_conv {Γ₁ Γ₂ A₁ A₂ M₁ M₁' M₂ M₂' α₁ α₂} : Judge (.eqTmEq Γ₁ α₁ α₂ M₁ M₂ A₁) →
      Judge (.eqCtx Γ₁ Γ₂) → Judge (.eqTy Γ₁ A₁ A₂) →
      Judge (.eqTm Γ₁ M₁ M₁' A₁) → Judge (.eqTm Γ₁ M₂ M₂' A₁) →
      Judge (.eqTmEq Γ₂ α₁ α₂ M₁' M₂' A₂)
  | eqTmEq_refl_cong {Γ A M₁ M₂} : Judge (.eqTm Γ M₁ M₂ A) →
      Judge (.eqTmEq Γ (.refl M₁) (.refl M₂) M₁ M₂ A)
  | eqTmEq_symm_cong {Γ A M₁ M₂ α₁ α₂} : Judge (.eqTmEq Γ α₁ α₂ M₁ M₂ A) →
      Judge (.eqTmEq Γ (.symm α₁) (.symm α₂) M₂ M₁ A)
  | eqTmEq_trans_cong {Γ A M₁ M₂ M₂' M₃ α₁ α₁' α₂ α₂'} : Judge (.eqTm Γ M₂ M₂' A) →
      Judge (.eqTmEq Γ α₁ α₁' M₁ M₂ A) → Judge (.eqTmEq Γ α₂ α₂' M₂ M₃ A) →
      Judge (.eqTmEq Γ (.trans M₂ α₁ α₂) (.trans M₂' α₁' α₂') M₁ M₃ A)
  | eqTmEq_substTmEq_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₁' M₂ M₂' α₁ α₂ θ₁ θ₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqTm Δ₁ M₁ M₁' A₁) → Judge (.eqTm Δ₁ M₂ M₂' A₁) →
      Judge (.eqSub Γ θ₁ θ₂ Δ₁) → Judge (.eqTmEq Δ₁ α₁ α₂ M₁ M₂ A₁) →
      Judge (.eqTmEq Γ (.substTmEq Δ₁ A₁ M₁ M₂ α₁ θ₁) (.substTmEq Δ₂ A₂ M₁' M₂' α₂ θ₂)
        (.substTm Δ₁ A₁ M₁ θ₁) (.substTm Δ₁ A₁ M₂ θ₁) (.substTy Δ₁ A₁ θ₁))
  | eqTmEq_resp_cong {Γ Δ₁ Δ₂ A₁ A₂ M₁ M₂ θ₁ θ₂ δ₁ δ₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqTm Δ₁ M₁ M₂ A₁) → Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁) →
      Judge (.eqTmEq Γ (.resp Δ₁ A₁ M₁ δ₁) (.resp Δ₂ A₂ M₂ δ₂)
        (.map Δ₁ A₁ δ₁ (.substTm Δ₁ A₁ M₁ θ₁)) (.substTm Δ₁ A₁ M₁ θ₂) (.substTy Δ₁ A₁ θ₂))
  | eqTmEq_mapEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂ M₁ M₁' M₂ M₂' α₁ α₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ₁) →
      Judge (.eqTm Γ M₁ M₁' (.substTy Δ₁ A₁ θ₁)) → Judge (.eqTm Γ M₂ M₂' (.substTy Δ₁ A₁ θ₁)) →
      Judge (.eqTmEq Γ α₁ α₂ M₁ M₂ (.substTy Δ₁ A₁ θ₁)) →
      Judge (.eqTmEq Γ (.mapEq Δ₁ A₁ δ₁ M₁ M₂ α₁) (.mapEq Δ₂ A₂ δ₂ M₁' M₂' α₂)
        (.map Δ₁ A₁ δ₁ M₁) (.map Δ₁ A₁ δ₁ M₂) (.substTy Δ₁ A₁ θ₂))
  | eqTmEq_qEq_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂} : Judge (.eqCtx Δ₁ Δ₂) →
      Judge (.eqTy Δ₁ A₁ A₂) → Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ (.ext Δ₁ A₁)) →
      Judge (.eqTmEq Γ (.qEq Δ₁ A₁ δ₁) (.qEq Δ₂ A₂ δ₂)
        (.map Δ₁ A₁ (wkEqSub Δ₁ A₁ δ₁)
          (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₁))
        (.substTm (.ext Δ₁ A₁) (.substTy Δ₁ A₁ (.wk Δ₁ A₁)) (.q Δ₁ A₁) θ₂)
        (.substTy Δ₁ A₁ (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁))))
  | eqTmEq_funext_cong {Γ A₁ A₂ B₁ B₂ f₁ f₁' f₂ f₂' α₁ α₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ f₁ f₁' (.pi A₁ B₁)) →
      Judge (.eqTm Γ f₂ f₂' (.pi A₁ B₁)) →
      Judge (.eqTmEq (.ext Γ A₁) α₁ α₂ (wkApp Γ A₁ B₁ f₁) (wkApp Γ A₁ B₁ f₂) B₁) →
      Judge (.eqTmEq Γ (.funext A₁ B₁ f₁ f₂ α₁) (.funext A₂ B₂ f₁' f₂' α₂) f₁ f₂ (.pi A₁ B₁))
  | eqTmEq_appEq_cong {Γ A₁ A₂ B₁ B₂ f₁ f₁' f₂ f₂' a₁ a₁' a₂ a₂' α₁ α₂ β₁ β₂} :
      Judge (.eqTy Γ A₁ A₂) → Judge (.eqTy (.ext Γ A₁) B₁ B₂) →
      Judge (.eqTm Γ f₁ f₁' (.pi A₁ B₁)) → Judge (.eqTm Γ f₂ f₂' (.pi A₁ B₁)) →
      Judge (.eqTm Γ a₁ a₁' A₁) → Judge (.eqTm Γ a₂ a₂' A₁) →
      Judge (.eqTmEq Γ α₁ α₂ f₁ f₂ (.pi A₁ B₁)) → Judge (.eqTmEq Γ β₁ β₂ a₁ a₂ A₁) →
      Judge (.eqTmEq Γ (.appEq A₁ B₁ f₁ f₂ a₁ a₂ α₁ β₁) (.appEq A₂ B₂ f₁' f₂' a₁' a₂' α₂ β₂)
        (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ β₁) (.app A₁ B₁ f₁ a₁))
        (.app A₁ B₁ f₂ a₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂)))
  | eqTmEq_pairEq_cong {Γ A₁ A₂ B₁ B₂ a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' α₁ α₂ β₁ β₂} :
      Judge (.eqTy Γ A₁ A₂) → Judge (.eqTy (.ext Γ A₁) B₁ B₂) →
      Judge (.eqTm Γ a₁ a₁' A₁) → Judge (.eqTm Γ a₂ a₂' A₁) →
      Judge (.eqTmEq Γ α₁ α₂ a₁ a₂ A₁) →
      Judge (.eqTm Γ b₁ b₁' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₁))) →
      Judge (.eqTm Γ b₂ b₂' (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))) →
      Judge (.eqTmEq Γ β₁ β₂ (.map (.ext Γ A₁) B₁ (subEqSingle Γ A₁ a₁ a₂ α₁) b₁) b₂
        (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ a₂))) →
      Judge (.eqTmEq Γ (.pairEq A₁ B₁ a₁ a₂ b₁ b₂ α₁ β₁) (.pairEq A₂ B₂ a₁' a₂' b₁' b₂' α₂ β₂)
        (.pair A₁ B₁ a₁ b₁) (.pair A₁ B₁ a₂ b₂) (.sigma A₁ B₁))
  | eqTmEq_fstEq_cong {Γ A₁ A₂ B₁ B₂ p₁ p₁' p₂ p₂' α₁ α₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)) →
      Judge (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)) → Judge (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)) →
      Judge (.eqTmEq Γ (.fstEq A₁ B₁ p₁ p₂ α₁) (.fstEq A₂ B₂ p₁' p₂' α₂)
        (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) A₁)
  | eqTmEq_sndEq_cong {Γ A₁ A₂ B₁ B₂ p₁ p₁' p₂ p₂' α₁ α₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTy (.ext Γ A₁) B₁ B₂) → Judge (.eqTm Γ p₁ p₁' (.sigma A₁ B₁)) →
      Judge (.eqTm Γ p₂ p₂' (.sigma A₁ B₁)) → Judge (.eqTmEq Γ α₁ α₂ p₁ p₂ (.sigma A₁ B₁)) →
      Judge (.eqTmEq Γ (.sndEq A₁ B₁ p₁ p₂ α₁) (.sndEq A₂ B₂ p₁' p₂' α₂)
        (.map (.ext Γ A₁) B₁
          (subEqSingle Γ A₁ (.fst A₁ B₁ p₁) (.fst A₁ B₁ p₂) (.fstEq A₁ B₁ p₁ p₂ α₁))
          (.snd A₁ B₁ p₁))
        (.snd A₁ B₁ p₂) (.substTy (.ext Γ A₁) B₁ (subSingle Γ A₁ (.fst A₁ B₁ p₂))))
  | eqTmEq_homElim_cong {Γ A₁ A₂ M₁ M₂ N₁ N₂ p₁ p₂} : Judge (.eqTy Γ A₁ A₂) →
      Judge (.eqTm Γ M₁ M₂ A₁) → Judge (.eqTm Γ N₁ N₂ A₁) →
      Judge (.eqTm Γ p₁ p₂ (.idTy A₁ M₁ N₁)) →
      Judge (.eqTmEq Γ (.homElim A₁ M₁ N₁ p₁) (.homElim A₂ M₂ N₂ p₂) M₁ N₁ A₁)
  | eqTmEq_id_trans {Γ A M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.trans M₁ (.refl M₁) α) α M₁ M₂ A)
  | eqTmEq_trans_id {Γ A M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.trans M₂ α (.refl M₂)) α M₁ M₂ A)
  | eqTmEq_trans_assoc {Γ A M₁ M₂ M₃ M₄ α₁ α₂ α₃} : Judge (.wfTmEq Γ α₁ M₁ M₂ A) →
      Judge (.wfTmEq Γ α₂ M₂ M₃ A) → Judge (.wfTmEq Γ α₃ M₃ M₄ A) →
      Judge (.eqTmEq Γ (.trans M₃ (.trans M₂ α₁ α₂) α₃)
        (.trans M₂ α₁ (.trans M₃ α₂ α₃)) M₁ M₄ A)
  | eqTmEq_symm_trans {Γ A M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.trans M₁ (.symm α) α) (.refl M₂) M₂ M₂ A)
  | eqTmEq_trans_symm {Γ A M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.trans M₂ α (.symm α)) (.refl M₁) M₁ M₁ A)
  | eqTmEq_substTmEq_id {Γ A M₁ M₂ α} : Judge (.wfTy Γ A) → Judge (.wfTmEq Γ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.substTmEq Γ A M₁ M₂ α (.id Γ)) α M₁ M₂ A)
  | eqTmEq_substTmEq_comp {Γ Δ Ξ A M₁ M₂ α θ₁ θ₂} : Judge (.wfSub Γ θ₁ Δ) →
      Judge (.wfSub Δ θ₂ Ξ) → Judge (.wfTy Ξ A) → Judge (.wfTmEq Ξ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.substTmEq Δ (.substTy Ξ A θ₂) (.substTm Ξ A M₁ θ₂)
          (.substTm Ξ A M₂ θ₂) (.substTmEq Ξ A M₁ M₂ α θ₂) θ₁)
        (.substTmEq Ξ A M₁ M₂ α (.comp Δ θ₁ θ₂)) (.substTm Ξ A M₁ (.comp Δ θ₁ θ₂))
        (.substTm Ξ A M₂ (.comp Δ θ₁ θ₂)) (.substTy Ξ A (.comp Δ θ₁ θ₂)))
  | eqTmEq_substTmEq_refl {Γ Δ A M θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Δ M A) → Judge (.eqTmEq Γ (.substTmEq Δ A M M (.refl M) θ)
        (.refl (.substTm Δ A M θ)) (.substTm Δ A M θ) (.substTm Δ A M θ) (.substTy Δ A θ))
  | eqTmEq_substTmEq_trans {Γ Δ A M₁ M₂ M₃ α₁ α₂ θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.wfTy Δ A) → Judge (.wfTmEq Δ α₁ M₁ M₂ A) → Judge (.wfTmEq Δ α₂ M₂ M₃ A) →
      Judge (.eqTmEq Γ (.substTmEq Δ A M₁ M₃ (.trans M₂ α₁ α₂) θ)
        (.trans (.substTm Δ A M₂ θ) (.substTmEq Δ A M₁ M₂ α₁ θ) (.substTmEq Δ A M₂ M₃ α₂ θ))
        (.substTm Δ A M₁ θ) (.substTm Δ A M₃ θ) (.substTy Δ A θ))
  | eqTmEq_mapEq_refl_sub {Γ Δ A θ M₁ M₂ α} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ)) →
      Judge (.eqTmEq Γ (.mapEq Δ A (.refl θ) M₁ M₂ α) α M₁ M₂ (.substTy Δ A θ))
  | eqTmEq_mapEq_refl_tm {Γ Δ A θ₁ θ₂ δ M} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ M (.substTy Δ A θ₁)) →
      Judge (.eqTmEq Γ (.mapEq Δ A δ M M (.refl M)) (.refl (.map Δ A δ M))
        (.map Δ A δ M) (.map Δ A δ M) (.substTy Δ A θ₂))
  | eqTmEq_mapEq_trans_tm {Γ Δ A θ₁ θ₂ δ M₁ M₂ M₃ α₁ α₂} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTmEq Γ α₁ M₁ M₂ (.substTy Δ A θ₁)) →
      Judge (.wfTmEq Γ α₂ M₂ M₃ (.substTy Δ A θ₁)) →
      Judge (.eqTmEq Γ (.mapEq Δ A δ M₁ M₃ (.trans M₂ α₁ α₂))
        (.trans (.map Δ A δ M₂) (.mapEq Δ A δ M₁ M₂ α₁) (.mapEq Δ A δ M₂ M₃ α₂))
        (.map Δ A δ M₁) (.map Δ A δ M₃) (.substTy Δ A θ₂))
  | eqTmEq_mapEq_trans_sub {Γ Δ A θ₁ θ₂ θ₃ δ₁ δ₂ M₁ M₂ α} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ δ₂ θ₂ θ₃ Δ) →
      Judge (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁)) →
      Judge (.eqTmEq Γ (.mapEq Δ A (.trans θ₂ δ₁ δ₂) M₁ M₂ α)
        (.mapEq Δ A δ₂ (.map Δ A δ₁ M₁) (.map Δ A δ₁ M₂) (.mapEq Δ A δ₁ M₁ M₂ α))
        (.map Δ A (.trans θ₂ δ₁ δ₂) M₁) (.map Δ A (.trans θ₂ δ₁ δ₂) M₂) (.substTy Δ A θ₃))
  | eqTmEq_mapEq_bool {Γ Δ θ₁ θ₂ δ M₁ M₂ α} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α M₁ M₂ .bool) → Judge (.eqTmEq Γ (.mapEq Δ .bool δ M₁ M₂ α) α M₁ M₂ .bool)
  | eqTmEq_mapEq_unit {Γ Δ θ₁ θ₂ δ M₁ M₂ α} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α M₁ M₂ .unit) → Judge (.eqTmEq Γ (.mapEq Δ .unit δ M₁ M₂ α) α M₁ M₂ .unit)
  | eqTmEq_mapEq_univ {Γ Δ θ₁ θ₂ δ M₁ M₂ α} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α M₁ M₂ .univ) → Judge (.eqTmEq Γ (.mapEq Δ .univ δ M₁ M₂ α) α M₁ M₂ .univ)
  | eqTmEq_mapEq_el {Γ Δ c θ₁ θ₂ δ M₁ M₂ α} : Judge (.wfTm Δ c .univ) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTmEq Γ α M₁ M₂ (.el (.substTm Δ .univ c θ₁))) →
      Judge (.eqTmEq Γ (.mapEq Δ (.el c) δ M₁ M₂ α)
        (coeUEq Γ (.substTm Δ .univ c θ₁) (.substTm Δ .univ c θ₂) (.resp Δ .univ c δ) M₁ M₂ α)
        (.map Δ (.el c) δ M₁) (.map Δ (.el c) δ M₂) (.el (.substTm Δ .univ c θ₂)))
  | eqTmEq_coeUEq_ua {Γ a b f g fg gf M₁ M₂ β} : Judge (.wfTm Γ a .univ) →
      Judge (.wfTm Γ b .univ) → Judge (.wfTm Γ f (arrTy Γ (.el a) (.el b))) →
      Judge (.wfTm Γ g (arrTy Γ (.el b) (.el a))) → Judge (.wfTm Γ fg (uaRightInvTy Γ a b f g)) →
      Judge (.wfTm Γ gf (uaLeftInvTy Γ a b f g)) → Judge (.wfTmEq Γ β M₁ M₂ (.el a)) →
      Judge (.eqTmEq Γ (coeUEq Γ a b (.ua a b f g fg gf) M₁ M₂ β)
        (.appEq (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f f M₁ M₂ (.refl f) β)
        (coeU Γ a b (.ua a b f g fg gf) M₁) (coeU Γ a b (.ua a b f g fg gf) M₂) (.el b))
  | eqTmEq_coeUEq_symm_ua {Γ a b f g fg gf N₁ N₂ β} : Judge (.wfTm Γ a .univ) →
      Judge (.wfTm Γ b .univ) → Judge (.wfTm Γ f (arrTy Γ (.el a) (.el b))) →
      Judge (.wfTm Γ g (arrTy Γ (.el b) (.el a))) → Judge (.wfTm Γ fg (uaRightInvTy Γ a b f g)) →
      Judge (.wfTm Γ gf (uaLeftInvTy Γ a b f g)) → Judge (.wfTmEq Γ β N₁ N₂ (.el b)) →
      Judge (.eqTmEq Γ (coeUEq Γ b a (.symm (.ua a b f g fg gf)) N₁ N₂ β)
        (.appEq (.el b) (.substTy Γ (.el a) (.wk Γ (.el b))) g g N₁ N₂ (.refl g) β)
        (coeU Γ b a (.symm (.ua a b f g fg gf)) N₁)
        (coeU Γ b a (.symm (.ua a b f g fg gf)) N₂) (.el a))
  | eqTmEq_resp_refl {Γ Δ A M θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Δ M A) → Judge (.eqTmEq Γ (.resp Δ A M (.refl θ))
        (.refl (.substTm Δ A M θ)) (.substTm Δ A M θ) (.substTm Δ A M θ) (.substTy Δ A θ))
  | eqTmEq_resp_trans {Γ Δ A M θ₁ θ₂ θ₃ δ₁ δ₂} : Judge (.wfTy Δ A) → Judge (.wfTm Δ M A) →
      Judge (.wfSubEq Γ δ₁ θ₁ θ₂ Δ) → Judge (.wfSubEq Γ δ₂ θ₂ θ₃ Δ) →
      Judge (.eqTmEq Γ (.resp Δ A M (.trans θ₂ δ₁ δ₂))
        (.trans (.map Δ A δ₂ (.substTm Δ A M θ₂))
          (.mapEq Δ A δ₂ (.map Δ A δ₁ (.substTm Δ A M θ₁)) (.substTm Δ A M θ₂)
            (.resp Δ A M δ₁))
          (.resp Δ A M δ₂))
        (.map Δ A (.trans θ₂ δ₁ δ₂) (.substTm Δ A M θ₁)) (.substTm Δ A M θ₃) (.substTy Δ A θ₃))
  | eqTmEq_resp_subst {Γ Δ Ξ A M θ₁ θ₂ σ δ} : Judge (.wfSub Δ σ Ξ) → Judge (.wfTy Ξ A) →
      Judge (.wfTm Ξ M A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ (.substTy Ξ A σ) (.substTm Ξ A M σ) δ)
        (.resp Ξ A M (.compEq Δ δ (.refl σ)))
        (.map Ξ A (.compEq Δ δ (.refl σ)) (.substTm Ξ A M (.comp Δ θ₁ σ)))
        (.substTm Ξ A M (.comp Δ θ₂ σ)) (.substTy Ξ A (.comp Δ θ₂ σ)))
  | eqTmEq_resp_q {Γ Δ A θ₁ θ₂ δ} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) →
      Judge (.eqTmEq Γ (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ)
        (.qEq Δ A δ)
        (.map Δ A (wkEqSub Δ A δ)
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
        (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))))
  | eqTmEq_resp_nat {Γ Δ A M₁ M₂ α θ₁ θ₂ δ} : Judge (.wfTy Δ A) →
      Judge (.wfTmEq Δ α M₁ M₂ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ
        (.trans (.map Δ A δ (.substTm Δ A M₂ θ₁))
          (.mapEq Δ A δ (.substTm Δ A M₁ θ₁) (.substTm Δ A M₂ θ₁) (.substTmEq Δ A M₁ M₂ α θ₁))
          (.resp Δ A M₂ δ))
        (.trans (.substTm Δ A M₁ θ₂)
          (.resp Δ A M₁ δ)
          (.substTmEq Δ A M₁ M₂ α θ₂))
        (.map Δ A δ (.substTm Δ A M₁ θ₁)) (.substTm Δ A M₂ θ₂) (.substTy Δ A θ₂))
  | eqTmEq_qEq_extEq {Γ Δ A θ₁ θ₂ M₁ M₂ δ α} : Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M₁ (.substTy Δ A θ₁)) → Judge (.wfTm Γ M₂ (.substTy Δ A θ₂)) →
      Judge (.wfTmEq Γ α (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂)) →
      Judge (.eqTmEq Γ (.qEq Δ A (.extEq Δ A M₁ M₂ δ α)) α
        (.map Δ A δ M₁) M₂ (.substTy Δ A θ₂))
  | eqTmEq_appEq_funext {Γ A B f₁ f₂ a α} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ f₁ (.pi A B)) → Judge (.wfTm Γ f₂ (.pi A B)) →
      Judge (.wfTmEq (.ext Γ A) α (wkApp Γ A B f₁) (wkApp Γ A B f₂) B) →
      Judge (.wfTm Γ a A) →
      Judge (.eqTmEq Γ (.appEq A B f₁ f₂ a a (.funext A B f₁ f₂ α) (.refl a))
        (.substTmEq (.ext Γ A) B (wkApp Γ A B f₁) (wkApp Γ A B f₂) α (subSingle Γ A a))
        (.app A B f₁ a) (.app A B f₂ a) (.substTy (.ext Γ A) B (subSingle Γ A a)))
  | eqTmEq_appEq_refl_lam {Γ A B b a₁ a₂ β} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm (.ext Γ A) b B) → Judge (.wfTmEq Γ β a₁ a₂ A) →
      Judge (.eqTmEq Γ (.appEq A B (.lam A B b) (.lam A B b) a₁ a₂ (.refl (.lam A B b)) β)
        (.resp (.ext Γ A) B b (subEqSingle Γ A a₁ a₂ β))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β) (.app A B (.lam A B b) a₁))
        (.app A B (.lam A B b) a₂) (.substTy (.ext Γ A) B (subSingle Γ A a₂)))
  | eqTmEq_fstEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β} : Judge (.wfTy Γ A) →
      Judge (.wfTy (.ext Γ A) B) → Judge (.wfTmEq Γ α a₁ a₂ A) →
      Judge (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁))) →
      Judge (.wfTm Γ b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂))) →
      Judge (.wfTmEq Γ β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂
        (.substTy (.ext Γ A) B (subSingle Γ A a₂))) →
      Judge (.eqTmEq Γ (.fstEq A B (.pair A B a₁ b₁) (.pair A B a₂ b₂)
        (.pairEq A B a₁ a₂ b₁ b₂ α β)) α a₁ a₂ A)
  | eqTmEq_sndEq_pairEq {Γ A B a₁ a₂ b₁ b₂ α β} : Judge (.wfTy Γ A) →
      Judge (.wfTy (.ext Γ A) B) → Judge (.wfTmEq Γ α a₁ a₂ A) →
      Judge (.wfTm Γ b₁ (.substTy (.ext Γ A) B (subSingle Γ A a₁))) →
      Judge (.wfTm Γ b₂ (.substTy (.ext Γ A) B (subSingle Γ A a₂))) →
      Judge (.wfTmEq Γ β (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂
        (.substTy (.ext Γ A) B (subSingle Γ A a₂))) →
      Judge (.eqTmEq Γ (.sndEq A B (.pair A B a₁ b₁) (.pair A B a₂ b₂)
        (.pairEq A B a₁ a₂ b₁ b₂ α β)) β
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ α) b₁) b₂
        (.substTy (.ext Γ A) B (subSingle Γ A a₂)))
  | eqTmEq_homElim_homIntro {Γ A M N α} : Judge (.wfTy Γ A) → Judge (.wfTmEq Γ α M N A) →
      Judge (.eqTmEq Γ (.homElim A M N (.homIntro A M N α)) α M N A)
  | eqTmEq_unit_uniq {Γ M₁ M₂ α} : Judge (.wfTmEq Γ α M₁ M₂ .unit) →
      Judge (.eqTmEq Γ α (.refl .tt) .tt .tt .unit)
  | eqTmEq_substTmEq_symm {Γ Δ A M₁ M₂ α θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTmEq Δ α M₁ M₂ A) →
      Judge (.eqTmEq Γ (.substTmEq Δ A M₂ M₁ (.symm α) θ)
        (.symm (.substTmEq Δ A M₁ M₂ α θ))
        (.substTm Δ A M₂ θ) (.substTm Δ A M₁ θ) (.substTy Δ A θ))
  | eqTmEq_mapEq_substTy {Γ Δ Ξ A θ₁ θ₂ σ δ M₁ M₂ α} : Judge (.wfSub Δ σ Ξ) →
      Judge (.wfTy Ξ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α M₁ M₂ (.substTy Ξ A (.comp Δ θ₁ σ))) →
      Judge (.eqTmEq Γ (.mapEq Δ (.substTy Ξ A σ) δ M₁ M₂ α)
        (.mapEq Ξ A (.compEq Δ δ (.refl σ)) M₁ M₂ α)
        (.map Ξ A (.compEq Δ δ (.refl σ)) M₁) (.map Ξ A (.compEq Δ δ (.refl σ)) M₂)
        (.substTy Ξ A (.comp Δ θ₂ σ)))
  | eqTmEq_resp_subst_left {Γ' Γ Δ A M θ₁ θ₂ σ δ} : Judge (.wfSub Γ' σ Γ) →
      Judge (.wfTy Δ A) → Judge (.wfTm Δ M A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ'
        (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ (.substTm Δ A M θ₁))
          (.substTm Δ A M θ₂) (.resp Δ A M δ) σ)
        (.resp Δ A M (.compEq Γ (.refl σ) δ))
        (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Δ A M (.comp Γ σ θ₁)))
        (.substTm Δ A M (.comp Γ σ θ₂)) (.substTy Δ A (.comp Γ σ θ₂)))
  | eqTmEq_mapEq_subst {Γ' Γ Δ A θ₁ θ₂ σ δ M₁ M₂ α} : Judge (.wfSub Γ' σ Γ) →
      Judge (.wfTy Δ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁)) →
      Judge (.eqTmEq Γ'
        (.substTmEq Γ (.substTy Δ A θ₂) (.map Δ A δ M₁) (.map Δ A δ M₂)
          (.mapEq Δ A δ M₁ M₂ α) σ)
        (.mapEq Δ A (.compEq Γ (.refl σ) δ)
          (.substTm Γ (.substTy Δ A θ₁) M₁ σ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ)
          (.substTmEq Γ (.substTy Δ A θ₁) M₁ M₂ α σ))
        (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₁ σ))
        (.map Δ A (.compEq Γ (.refl σ) δ) (.substTm Γ (.substTy Δ A θ₁) M₂ σ))
        (.substTy Δ A (.comp Γ σ θ₂)))
  | eqTmEq_qEq_subst {Γ' Γ Δ A θ₁ θ₂ σ δ} : Judge (.wfSub Γ' σ Γ) → Judge (.wfTy Δ A) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) →
      Judge (.eqTmEq Γ'
        (.substTmEq Γ (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A)))
          (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ) σ)
        (.qEq Δ A (.compEq Γ (.refl σ) δ))
        (.map Δ A (wkEqSub Δ A (.compEq Γ (.refl σ) δ))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₁)))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.comp Γ σ θ₂))
        (.substTy Δ A (.comp (.ext Δ A) (.comp Γ σ θ₂) (.wk Δ A))))
  | eqTmEq_funext_subst {Γ Δ A B f₁ f₂ α θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm Δ f₁ (.pi A B)) → Judge (.wfTm Δ f₂ (.pi A B)) →
      Judge (.wfTmEq (.ext Δ A) α (wkApp Δ A B f₁) (wkApp Δ A B f₂) B) →
      Judge (.eqTmEq Γ (.substTmEq Δ (.pi A B) f₁ f₂ (.funext A B f₁ f₂ α) θ)
        (.funext (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
          (.substTmEq (.ext Δ A) B (wkApp Δ A B f₁) (wkApp Δ A B f₂) α (liftSub Γ Δ A θ)))
        (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ) (.substTy Δ (.pi A B) θ))
  | eqTmEq_appEq_subst {Γ Δ A B f₁ f₂ a₁ a₂ α β θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTmEq Δ α f₁ f₂ (.pi A B)) →
      Judge (.wfTmEq Δ β a₁ a₂ A) →
      Judge (.eqTmEq Γ
        (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
          (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ β) (.app A B f₁ a₁)) (.app A B f₂ a₂)
          (.appEq A B f₁ f₂ a₁ a₂ α β) θ)
        (.appEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.pi A B) f₁ θ) (.substTm Δ (.pi A B) f₂ θ)
          (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
          (.substTmEq Δ (.pi A B) f₁ f₂ α θ) (.substTmEq Δ A a₁ a₂ β θ))
        (.map (.ext Δ A) B
          (.extEq Δ A (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ) (.refl θ)
            (.substTmEq Δ A a₁ a₂ β θ))
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) (.app A B f₁ a₁) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) (.app A B f₂ a₂) θ)
        (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A a₂ θ))))
  | eqTmEq_pairEq_subst {Γ Δ A B a₁ a₂ b₁ b₂ α β θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) → Judge (.wfTmEq Δ α a₁ a₂ A) →
      Judge (.wfTm Δ b₁ (.substTy (.ext Δ A) B (subSingle Δ A a₁))) →
      Judge (.wfTm Δ b₂ (.substTy (.ext Δ A) B (subSingle Δ A a₂))) →
      Judge (.wfTmEq Δ β (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂
        (.substTy (.ext Δ A) B (subSingle Δ A a₂))) →
      Judge (.eqTmEq Γ
        (.substTmEq Δ (.sigma A B) (.pair A B a₁ b₁) (.pair A B a₂ b₂)
          (.pairEq A B a₁ a₂ b₁ b₂ α β) θ)
        (.pairEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ A a₁ θ) (.substTm Δ A a₂ θ)
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₁)) b₁ θ)
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂)) b₂ θ)
          (.substTmEq Δ A a₁ a₂ α θ)
          (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A a₂))
            (.map (.ext Δ A) B (subEqSingle Δ A a₁ a₂ α) b₁) b₂ β θ))
        (.substTm Δ (.sigma A B) (.pair A B a₁ b₁) θ)
        (.substTm Δ (.sigma A B) (.pair A B a₂ b₂) θ) (.substTy Δ (.sigma A B) θ))
  | eqTmEq_fstEq_subst {Γ Δ A B p₁ p₂ α θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTmEq Δ α p₁ p₂ (.sigma A B)) →
      Judge (.eqTmEq Γ
        (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ)
        (.fstEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
          (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
        (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.substTy Δ A θ))
  | eqTmEq_sndEq_subst {Γ Δ A B p₁ p₂ α θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTmEq Δ α p₁ p₂ (.sigma A B)) →
      Judge (.eqTmEq Γ
        (.substTmEq Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂)))
          (.map (.ext Δ A) B (subEqSingle Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α))
            (.snd A B p₁))
          (.snd A B p₂) (.sndEq A B p₁ p₂ α) θ)
        (.sndEq (.substTy Δ A θ) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ))
          (.substTm Δ (.sigma A B) p₁ θ) (.substTm Δ (.sigma A B) p₂ θ)
          (.substTmEq Δ (.sigma A B) p₁ p₂ α θ))
        (.map (.ext Δ A) B
          (.extEq Δ A (.substTm Δ A (.fst A B p₁) θ) (.substTm Δ A (.fst A B p₂) θ) (.refl θ)
            (.substTmEq Δ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α) θ))
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₁))) (.snd A B p₁) θ))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p₂))) (.snd A B p₂) θ)
        (.substTy (.ext Δ A) B (.ext Δ A θ (.substTm Δ A (.fst A B p₂) θ))))
  | eqTmEq_homElim_subst {Γ Δ A M N p θ} : Judge (.wfSub Γ θ Δ) → Judge (.wfTy Δ A) →
      Judge (.wfTm Δ M A) → Judge (.wfTm Δ N A) → Judge (.wfTm Δ p (.idTy A M N)) →
      Judge (.eqTmEq Γ (.substTmEq Δ A M N (.homElim A M N p) θ)
        (.homElim (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)
          (.substTm Δ (.idTy A M N) p θ))
        (.substTm Δ A M θ) (.substTm Δ A N θ) (.substTy Δ A θ))
  | eqTmEq_ua_subst {Γ Δ a b f g fg gf θ} : Judge (.wfSub Γ θ Δ) →
      Judge (.wfTm Δ a .univ) → Judge (.wfTm Δ b .univ) →
      Judge (.wfTm Δ f (arrTy Δ (.el a) (.el b))) →
      Judge (.wfTm Δ g (arrTy Δ (.el b) (.el a))) →
      Judge (.wfTm Δ fg (uaRightInvTy Δ a b f g)) →
      Judge (.wfTm Δ gf (uaLeftInvTy Δ a b f g)) →
      Judge (.eqTmEq Γ (.substTmEq Δ .univ a b (.ua a b f g fg gf) θ)
        (.ua (.substTm Δ .univ a θ) (.substTm Δ .univ b θ)
          (.substTm Δ (arrTy Δ (.el a) (.el b)) f θ)
          (.substTm Δ (arrTy Δ (.el b) (.el a)) g θ)
          (.substTm Δ (uaRightInvTy Δ a b f g) fg θ)
          (.substTm Δ (uaLeftInvTy Δ a b f g) gf θ))
        (.substTm Δ .univ a θ) (.substTm Δ .univ b θ) .univ)
  | eqTmEq_resp_map {Γ' Γ Δ A θ₁ θ₂ σ₁ σ₂ γ δ M} : Judge (.wfSubEq Γ' γ σ₁ σ₂ Γ) →
      Judge (.wfTy Δ A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTm Γ M (.substTy Δ A θ₁)) →
      Judge (.eqTmEq Γ' (.resp Γ (.substTy Δ A θ₂) (.map Δ A δ M) γ)
        (.mapEq Δ A (.compEq Γ (.refl σ₂) δ)
          (.map Γ (.substTy Δ A θ₁) γ (.substTm Γ (.substTy Δ A θ₁) M σ₁))
          (.substTm Γ (.substTy Δ A θ₁) M σ₂) (.resp Γ (.substTy Δ A θ₁) M γ))
        (.map Γ (.substTy Δ A θ₂) γ (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₁))
        (.substTm Γ (.substTy Δ A θ₂) (.map Δ A δ M) σ₂) (.substTy Δ A (.comp Γ σ₂ θ₂)))
  | eqTmEq_resp_true {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ .bool .true δ) (.refl .true) .true .true .bool)
  | eqTmEq_resp_false {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ .bool .false δ) (.refl .false) .false .false .bool)
  | eqTmEq_resp_boolCode {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ .univ .boolCode δ) (.refl .boolCode) .boolCode .boolCode .univ)
  | eqTmEq_resp_unitCode {Γ Δ θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ .univ .unitCode δ) (.refl .unitCode) .unitCode .unitCode .univ)
  | eqTmEq_resp_boolInd_true {Γ Δ C t f b θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTy (.ext Δ .bool) C) →
      Judge (.wfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true))) →
      Judge (.wfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false))) →
      Judge (.wfTm Δ b .bool) →
      Judge (.eqTm Γ (.substTm Δ .bool b θ₁) .true .bool) →
      Judge (.eqTm Γ (.substTm Δ .bool b θ₂) .true .bool) →
      Judge (.eqTmEq Γ (.resp Δ .bool b δ) (.refl .true) .true .true .bool) →
      Judge (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
          (.boolInd C t f b) δ)
        (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t δ)
        (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) δ
          (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₁))
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true)) t θ₂)
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .true)))
  | eqTmEq_resp_boolInd_false {Γ Δ C t f b θ₁ θ₂ δ} : Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTy (.ext Δ .bool) C) →
      Judge (.wfTm Δ t (.substTy (.ext Δ .bool) C (subSingle Δ .bool .true))) →
      Judge (.wfTm Δ f (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false))) →
      Judge (.wfTm Δ b .bool) →
      Judge (.eqTm Γ (.substTm Δ .bool b θ₁) .false .bool) →
      Judge (.eqTm Γ (.substTm Δ .bool b θ₂) .false .bool) →
      Judge (.eqTmEq Γ (.resp Δ .bool b δ) (.refl .false) .false .false .bool) →
      Judge (.eqTmEq Γ (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool b))
          (.boolInd C t f b) δ)
        (.resp Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f δ)
        (.map Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) δ
          (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ₁))
        (.substTm Δ (.substTy (.ext Δ .bool) C (subSingle Δ .bool .false)) f θ₂)
        (.substTy (.ext Δ .bool) C (.ext Δ .bool θ₂ .false)))
  | eqTmEq_resp_homIntro {Γ Δ A M N α θ₁ θ₂ δ} : Judge (.wfTy Δ A) →
      Judge (.wfTmEq Δ α M N A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ (.idTy A M N) (.homIntro A M N α) δ)
        (.refl (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂))
        (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂)
        (.substTm Δ (.idTy A M N) (.homIntro A M N α) θ₂) (.substTy Δ (.idTy A M N) θ₂))
  | eqTmEq_appEq_refl {Γ A B f a} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ f (.pi A B)) → Judge (.wfTm Γ a A) →
      Judge (.eqTmEq Γ (.appEq A B f f a a (.refl f) (.refl a)) (.refl (.app A B f a))
        (.app A B f a) (.app A B f a) (.substTy (.ext Γ A) B (subSingle Γ A a)))
  | eqTmEq_appEq_trans {Γ A B f₁ f₂ f₃ a₁ a₂ a₃ α₁ α₂ β₁ β₂} :
      Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTmEq Γ α₁ f₁ f₂ (.pi A B)) → Judge (.wfTmEq Γ α₂ f₂ f₃ (.pi A B)) →
      Judge (.wfTmEq Γ β₁ a₁ a₂ A) → Judge (.wfTmEq Γ β₂ a₂ a₃ A) →
      Judge (.eqTmEq Γ
        (.appEq A B f₁ f₃ a₁ a₃ (.trans f₂ α₁ α₂) (.trans a₂ β₁ β₂))
        (.trans (.map (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂) (.app A B f₂ a₂))
          (.mapEq (.ext Γ A) B (subEqSingle Γ A a₂ a₃ β₂)
            (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₂ β₁) (.app A B f₁ a₁)) (.app A B f₂ a₂)
            (.appEq A B f₁ f₂ a₁ a₂ α₁ β₁))
          (.appEq A B f₂ f₃ a₂ a₃ α₂ β₂))
        (.map (.ext Γ A) B (subEqSingle Γ A a₁ a₃ (.trans a₂ β₁ β₂)) (.app A B f₁ a₁))
        (.app A B f₃ a₃) (.substTy (.ext Γ A) B (subSingle Γ A a₃)))
  | eqTmEq_appEq_mapEq_pi {Γ Δ A B θ₁ θ₂ δ f₁ f₂ a₁ a₂ α β} :
      Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α f₁ f₂ (.substTy Δ (.pi A B) θ₁)) →
      Judge (.wfTmEq Γ β a₁ a₂ (.substTy Δ A θ₂)) →
      Judge (.eqTmEq Γ
        (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ f₁) (.map Δ (.pi A B) δ f₂) a₁ a₂
          (.mapEq Δ (.pi A B) δ f₁ f₂ α) β)
        (.mapEq (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₂) a₂ δ (.refl a₂))
          (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            (subEqSingle Γ (.substTy Δ A θ₁) (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂)
              (.mapEq Δ A (.symm δ) a₁ a₂ β))
            (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
              f₁ (.map Δ A (.symm δ) a₁)))
          (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            f₂ (.map Δ A (.symm δ) a₂))
          (.appEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            f₁ f₂ (.map Δ A (.symm δ) a₁) (.map Δ A (.symm δ) a₂)
            α (.mapEq Δ A (.symm δ) a₁ a₂ β)))
        (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a₁) a₂ δ β)
          (.app (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            f₁ (.map Δ A (.symm δ) a₁)))
        (.app (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ f₂) a₂)
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ a₂)))
  | eqTmEq_appEq_resp_lam {Γ Δ A B b θ₁ θ₂ δ a} : Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfTm (.ext Δ A) b B) →
      Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) → Judge (.wfTm Γ a (.substTy Δ A θ₂)) →
      Judge (.eqTmEq Γ
        (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) (.lam A B b) θ₁))
          (.substTm Δ (.pi A B) (.lam A B b) θ₂) a a
          (.resp Δ (.pi A B) (.lam A B b) δ) (.refl a))
        (.resp (.ext Δ A) B b (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a)))
        (.map (.ext Δ A) B (.extEq Δ A (.map Δ A (.symm δ) a) a δ (.refl a))
          (.substTm (.ext Δ A) B b (.ext Δ A θ₁ (.map Δ A (.symm δ) a))))
        (.substTm (.ext Δ A) B b (.ext Δ A θ₂ a))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ a)))
  | eqTmEq_fstEq_refl {Γ A B p} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ p (.sigma A B)) →
      Judge (.eqTmEq Γ (.fstEq A B p p (.refl p)) (.refl (.fst A B p))
        (.fst A B p) (.fst A B p) A)
  | eqTmEq_fstEq_trans {Γ A B p₁ p₂ p₃ α₁ α₂} : Judge (.wfTy Γ A) →
      Judge (.wfTy (.ext Γ A) B) → Judge (.wfTmEq Γ α₁ p₁ p₂ (.sigma A B)) →
      Judge (.wfTmEq Γ α₂ p₂ p₃ (.sigma A B)) →
      Judge (.eqTmEq Γ (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂))
        (.trans (.fst A B p₂) (.fstEq A B p₁ p₂ α₁) (.fstEq A B p₂ p₃ α₂))
        (.fst A B p₁) (.fst A B p₃) A)
  | eqTmEq_sndEq_refl {Γ A B p} : Judge (.wfTy Γ A) → Judge (.wfTy (.ext Γ A) B) →
      Judge (.wfTm Γ p (.sigma A B)) →
      Judge (.eqTmEq Γ (.sndEq A B p p (.refl p)) (.refl (.snd A B p))
        (.snd A B p) (.snd A B p) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p))))
  | eqTmEq_sndEq_trans {Γ A B p₁ p₂ p₃ α₁ α₂} : Judge (.wfTy Γ A) →
      Judge (.wfTy (.ext Γ A) B) → Judge (.wfTmEq Γ α₁ p₁ p₂ (.sigma A B)) →
      Judge (.wfTmEq Γ α₂ p₂ p₃ (.sigma A B)) →
      Judge (.eqTmEq Γ (.sndEq A B p₁ p₃ (.trans p₂ α₁ α₂))
        (.trans (.map (.ext Γ A) B
            (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂)) (.snd A B p₂))
          (.mapEq (.ext Γ A) B
            (subEqSingle Γ A (.fst A B p₂) (.fst A B p₃) (.fstEq A B p₂ p₃ α₂))
            (.map (.ext Γ A) B
              (subEqSingle Γ A (.fst A B p₁) (.fst A B p₂) (.fstEq A B p₁ p₂ α₁)) (.snd A B p₁))
            (.snd A B p₂) (.sndEq A B p₁ p₂ α₁))
          (.sndEq A B p₂ p₃ α₂))
        (.map (.ext Γ A) B
          (subEqSingle Γ A (.fst A B p₁) (.fst A B p₃) (.fstEq A B p₁ p₃ (.trans p₂ α₁ α₂)))
          (.snd A B p₁))
        (.snd A B p₃) (.substTy (.ext Γ A) B (subSingle Γ A (.fst A B p₃))))
  | eqTmEq_fstEq_mapEq_sigma {Γ Δ A B θ₁ θ₂ δ p₁ p₂ α} : Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α p₁ p₂ (.substTy Δ (.sigma A B) θ₁)) →
      Judge (.eqTmEq Γ
        (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
          (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
        (.mapEq Δ A δ
          (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
          (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
          (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
        (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
        (.substTy Δ A θ₂))
  | eqTmEq_sndEq_mapEq_sigma {Γ Δ A B θ₁ θ₂ δ p₁ p₂ α} : Judge (.wfTy Δ A) →
      Judge (.wfTy (.ext Δ A) B) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.wfTmEq Γ α p₁ p₂ (.substTy Δ (.sigma A B) θ₁)) →
      Judge (.eqTmEq Γ
        (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ p₁) (.map Δ (.sigma A B) δ p₂)
          (.mapEq Δ (.sigma A B) δ p₁ p₂ α))
        (.mapEq (.ext Δ A) B
          (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
            (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
            δ (.refl (.map Δ A δ
              (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))))
          (.map (.ext Γ (.substTy Δ A θ₁)) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁))
            (subEqSingle Γ (.substTy Δ A θ₁)
              (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
              (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
              (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
            (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
          (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
          (.sndEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α))
        (.map (.ext Δ A) B
          (.extEq Δ A (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
            (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂))
            δ (.mapEq Δ A δ
              (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁)
              (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)
              (.fstEq (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁ p₂ α)))
          (.snd (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₁))
        (.snd (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ p₂))
        (.substTy (.ext Δ A) B (.ext Δ A θ₂
          (.map Δ A δ (.fst (.substTy Δ A θ₁) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₁)) p₂)))))
  | eqTmEq_resp_app {Γ Δ A B f a θ₁ θ₂ δ} : Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) →
      Judge (.wfTm Δ f (.pi A B)) → Judge (.wfTm Δ a A) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ
        (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) δ)
        (.appEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.pi A B) δ (.substTm Δ (.pi A B) f θ₁)) (.substTm Δ (.pi A B) f θ₂)
          (.map Δ A δ (.substTm Δ A a θ₁)) (.substTm Δ A a θ₂)
          (.resp Δ (.pi A B) f δ) (.resp Δ A a δ))
        (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) δ
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₁))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A a)) (.app A B f a) θ₂)
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A a θ₂))))
  | eqTmEq_resp_fst {Γ Δ A B p θ₁ θ₂ δ} : Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) →
      Judge (.wfTm Δ p (.sigma A B)) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ (.resp Δ A (.fst A B p) δ)
        (.fstEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
          (.resp Δ (.sigma A B) p δ))
        (.map Δ A δ (.substTm Δ A (.fst A B p) θ₁))
        (.substTm Δ A (.fst A B p) θ₂) (.substTy Δ A θ₂))
  | eqTmEq_resp_snd {Γ Δ A B p θ₁ θ₂ δ} : Judge (.wfTy Δ A) → Judge (.wfTy (.ext Δ A) B) →
      Judge (.wfTm Δ p (.sigma A B)) → Judge (.wfSubEq Γ δ θ₁ θ₂ Δ) →
      Judge (.eqTmEq Γ
        (.resp Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) δ)
        (.sndEq (.substTy Δ A θ₂) (.substTy (.ext Δ A) B (liftSub Γ Δ A θ₂))
          (.map Δ (.sigma A B) δ (.substTm Δ (.sigma A B) p θ₁)) (.substTm Δ (.sigma A B) p θ₂)
          (.resp Δ (.sigma A B) p δ))
        (.map Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) δ
          (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₁))
        (.substTm Δ (.substTy (.ext Δ A) B (subSingle Δ A (.fst A B p))) (.snd A B p) θ₂)
        (.substTy (.ext Δ A) B (.ext Δ A θ₂ (.substTm Δ A (.fst A B p) θ₂))))

/-! ### Named Judgement Abbreviations -/

/-- Context well-formedness judgement `⊢ Γ ctx`. -/
abbrev WfCtx (Γ : RawCtx) : Prop := Judge (.wfCtx Γ)
/-- Context definitional equality `⊢ Γ₁ ≡ Γ₂ ctx`. -/
abbrev EqCtx (Γ₁ Γ₂ : RawCtx) : Prop := Judge (.eqCtx Γ₁ Γ₂)
/-- Substitution typing `Γ ⊢ θ : Δ`. -/
abbrev WfSub (Γ : RawCtx) (θ : RawSub) (Δ : RawCtx) : Prop := Judge (.wfSub Γ θ Δ)
/-- Substitution definitional equality `Γ ⊢ θ₁ ≡ θ₂ : Δ`. -/
abbrev EqSub (Γ : RawCtx) (θ₁ θ₂ : RawSub) (Δ : RawCtx) : Prop := Judge (.eqSub Γ θ₁ θ₂ Δ)
/-- Substitution equivalence `Γ ⊢ δ : θ₁ ≃_Δ θ₂`. -/
abbrev WfSubEq (Γ : RawCtx) (δ : RawSubEq) (θ₁ θ₂ : RawSub) (Δ : RawCtx) : Prop :=
  Judge (.wfSubEq Γ δ θ₁ θ₂ Δ)
/-- Substitution equivalence equality `Γ ⊢ δ₁ ≡ δ₂ : θ₁ ≃_Δ θ₂`. -/
abbrev EqSubEq (Γ : RawCtx) (δ₁ δ₂ : RawSubEq) (θ₁ θ₂ : RawSub) (Δ : RawCtx) : Prop :=
  Judge (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ)
/-- Type formation `Γ ⊢ A Type`. -/
abbrev WfTy (Γ : RawCtx) (A : RawTy) : Prop := Judge (.wfTy Γ A)
/-- Type definitional equality `Γ ⊢ A₁ ≡ A₂ Type`. -/
abbrev EqTy (Γ : RawCtx) (A₁ A₂ : RawTy) : Prop := Judge (.eqTy Γ A₁ A₂)
/-- Term typing `Γ ⊢ M : A`. -/
abbrev WfTm (Γ : RawCtx) (M : RawTm) (A : RawTy) : Prop := Judge (.wfTm Γ M A)
/-- Term definitional equality `Γ ⊢ M₁ ≡ M₂ : A`. -/
abbrev EqTm (Γ : RawCtx) (M₁ M₂ : RawTm) (A : RawTy) : Prop := Judge (.eqTm Γ M₁ M₂ A)
/-- Term equivalence `Γ ⊢ α : M₁ ≃_A M₂`. -/
abbrev WfTmEq (Γ : RawCtx) (α : RawTmEq) (M₁ M₂ : RawTm) (A : RawTy) : Prop :=
  Judge (.wfTmEq Γ α M₁ M₂ A)
/-- Term equivalence equality `Γ ⊢ α₁ ≡ α₂ : M₁ ≃_A M₂`. -/
abbrev EqTmEq (Γ : RawCtx) (α₁ α₂ : RawTmEq) (M₁ M₂ : RawTm) (A : RawTy) : Prop :=
  Judge (.eqTmEq Γ α₁ α₂ M₁ M₂ A)

/-! ### Definitions 18–19 (`main.tex:937-957`): Canonical Terms and Canonicity -/

/-- **Definition 18 (Eager Canonical Term, `main.tex:942-944`)**: Closed terms built solely
from value constructors (`true`, `false`, `tt`, `boolCode`, `unitCode`, and recursively pairs
of eager canonical terms). -/
inductive IsEagerCanonical : RawTm → Prop
  | true : IsEagerCanonical .true
  | false : IsEagerCanonical .false
  | tt : IsEagerCanonical .tt
  | boolCode : IsEagerCanonical .boolCode
  | unitCode : IsEagerCanonical .unitCode
  | pair {A B a b} : IsEagerCanonical a → IsEagerCanonical b → IsEagerCanonical (.pair A B a b)

/-- **Definition 18 (Lazy Canonical Term, `main.tex:945-948`)**: Closed terms whose outermost
head is a type constructor (`true`, `false`, `tt`, `lam`, `pair`, `homIntro`, `boolCode`,
`unitCode`), regardless of whether subterms are evaluated. -/
inductive IsLazyCanonical : RawTm → Prop
  | true : IsLazyCanonical .true
  | false : IsLazyCanonical .false
  | tt : IsLazyCanonical .tt
  | lam (A B b) : IsLazyCanonical (.lam A B b)
  | pair (A B a b) : IsLazyCanonical (.pair A B a b)
  | homIntro (A M N α) : IsLazyCanonical (.homIntro A M N α)
  | boolCode : IsLazyCanonical .boolCode
  | unitCode : IsLazyCanonical .unitCode

/-- Every eager canonical term is a lazy canonical term. -/
theorem isLazyCanonical_of_isEagerCanonical {M : RawTm} (h : IsEagerCanonical M) :
    IsLazyCanonical M := by
  cases h with
  | true => exact .true
  | false => exact .false
  | tt => exact .tt
  | boolCode => exact .boolCode
  | unitCode => exact .unitCode
  | pair _ _ => exact .pair _ _ _ _

/-- **Definition 19 (`main.tex:955-957`, Canonicity)**: 2DTT enjoys canonicity at a closed
type `A` if every closed term `• ⊢ M : A` is definitionally equal to a canonical term of `A`. -/
@[expose]
def EnjoysCanonicity (A : RawTy) : Prop :=
  ∀ M : RawTm, WfTm .empty M A → ∃ V : RawTm, IsEagerCanonical V ∧ EqTm .empty M V A

/-! ### Computational Univalence in 2DTT -/

/-- **Computational Univalence in 2DTT (`main.tex:1004-1020`)**: Transporting any term
`M : El a` across a univalence equivalence `ua a b f g fg gf : a ≃_U b` computes definitionally
to `app f M` (and symmetrically for `symm (ua ...)` to `app g N`). -/
theorem eqTm_computational_univalence {Γ a b f g fg gf M}
    (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ)
    (hf : WfTm Γ f (arrTy Γ (.el a) (.el b))) (hg : WfTm Γ g (arrTy Γ (.el b) (.el a)))
    (hfg : WfTm Γ fg (uaRightInvTy Γ a b f g)) (hgf : WfTm Γ gf (uaLeftInvTy Γ a b f g))
    (hM : WfTm Γ M (.el a)) :
    EqTm Γ (coeU Γ a b (.ua a b f g fg gf) M)
      (.app (.el a) (.substTy Γ (.el b) (.wk Γ (.el a))) f M) (.el b) :=
  Judge.eqTm_coeU_ua ha hb hf hg hfg hgf hM

end Papers.arxiv_2308_09621
