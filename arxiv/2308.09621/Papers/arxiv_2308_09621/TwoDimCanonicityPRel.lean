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

public import Papers.arxiv_2308_09621.TwoDimPresPi
public import Papers.arxiv_2308_09621.TwoDimPresSigma
public import Papers.arxiv_2308_09621.TwoDimPresId

/-!
# Compositional Presentation Relations and Canonicity Induction Motive

Defines the syntax-directed compositional interpretation relations `PRelCtx` and `PRelTy`
assigning groupoid presentations to 2DTT contexts and type families, proves their uniqueness,
presentation soundness, and invariance under context definitional equality, and defines the
induction motive `CanProp` for Theorem 27 (`arXiv:2308.09621`, `main.tex:1137-1155`).

## Main definitions

* `Papers.«arxiv-2308.09621».PRelCtx`: syntax-directed context presentation relation `⟦Γ⟧ = G`.
* `Papers.«arxiv-2308.09621».PRelTy`: syntax-directed type-family presentation relation `⟦A⟧_Γ = P`.
* `Papers.«arxiv-2308.09621».CanProp`: mutual induction predicate over all 12 2DTT judgement forms.

## Main results

* `Papers.«arxiv-2308.09621».pRelCtx_presented`, `pRelTy_presented`: every related presentation
  is presented by its syntax.
* `Papers.«arxiv-2308.09621».pRelCtx_unique`, `pRelTy_unique`: `PRelCtx` and `PRelTy` are
  deterministic (single-valued partial functions).
* `Papers.«arxiv-2308.09621».pRelTy_of_eqCtx`: `PRelTy` is invariant under context equality.
* `Papers.«arxiv-2308.09621».canEqSub_of_left`, `canEqSub_of_right`, `canEqSubEq_of_left`,
  `canEqSubEq_of_right`, `canEqTm_of_left`, `canEqTm_of_right`, `canEqTmEq_of_left`,
  `canEqTmEq_of_right`: one-sided constructors for equality judgement motives.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Compositional Presentation Relations `PRelCtx` and `PRelTy` -/

mutual
/-- Syntax-directed relation associating a well-formed 2DTT context `Γ` with its compositional
groupoid presentation `G` (`main.tex:1137-1142`). -/
inductive PRelCtx : RawCtx → CtxPres → Prop
  | empty : PRelCtx .empty emptyPres
  | ext {Γ G A P} : PRelCtx Γ G → PRelTy Γ G A P → PRelCtx (.ext Γ A) (extPres G Γ A P)

/-- Syntax-directed relation associating a well-formed 2DTT type `Γ ⊢ A Type` (over `⟦Γ⟧ = G`)
with its compositional type-family presentation `P` (`main.tex:1137-1146`). -/
inductive PRelTy : RawCtx → CtxPres → RawTy → TyFamPres → Prop
  | bool {Γ G} : PRelCtx Γ G → PRelTy Γ G .bool (boolFam G)
  | unit {Γ G} : PRelCtx Γ G → PRelTy Γ G .unit (unitFam G)
  | univ {Γ G} : PRelCtx Γ G → PRelTy Γ G .univ (univFam G)
  | substTy {Γ Δ G D A P θ} :
      PRelCtx Γ G → PRelCtx Δ D → PRelTy Δ D A P → RedSub Γ Δ G D θ →
      PRelTy Γ G (.substTy Δ A θ) (substTyFam G Γ Δ P θ)
  | el {Γ G c} :
      PRelCtx Γ G → RedTm Γ .univ G (univFam G) c → PRelTy Γ G (.el c) (elFam G Γ c)
  | pi {Γ G A B P Q} :
      PRelCtx Γ G → PRelTy Γ G A P → PRelTy (.ext Γ A) (extPres G Γ A P) B Q →
      PRelTy Γ G (.pi A B) (piFam G Γ A B P Q)
  | sigma {Γ G A B P Q} :
      PRelCtx Γ G → PRelTy Γ G A P → PRelTy (.ext Γ A) (extPres G Γ A P) B Q →
      PRelTy Γ G (.sigma A B) (sigmaFam G Γ A B P Q)
  | idTy {Γ G A P M N} :
      PRelCtx Γ G → PRelTy Γ G A P → RedTm Γ A G P M → RedTm Γ A G P N →
      PRelTy Γ G (.idTy A M N) (idTyFam G Γ A M N P)
end

/-- Extract the underlying context relation `PRelCtx Γ G` from `PRelTy Γ G A P`. -/
theorem pRelTy_ctx {Γ G A P} (h : PRelTy Γ G A P) : PRelCtx Γ G := by
  cases h with
  | bool hG => exact hG
  | unit hG => exact hG
  | univ hG => exact hG
  | substTy hG _ _ _ => exact hG
  | el hG _ => exact hG
  | pi hG _ _ => exact hG
  | sigma hG _ _ => exact hG
  | idTy hG _ _ _ => exact hG

/-! ### Presentation Soundness (`pRelCtx_presented`, `pRelTy_presented`) -/

/-- Every context presentation related by `PRelCtx Γ G` is presented by `Γ`. -/
theorem pRelCtx_presented {Γ G} (h : PRelCtx Γ G) : PresentedByCtx Γ G :=
  @PRelCtx.rec
    (motive_1 := fun Γ G _ ↦ PresentedByCtx Γ G)
    (motive_2 := fun Γ G A P _ ↦ PresentedByTyFamily Γ G A P)
    presentedByCtx_empty
    (fun _ _ ihG ihP ↦ presentedByCtx_ext ihG ihP)
    (fun _ ihG ↦ presentedByTyFamily_bool ihG)
    (fun _ ihG ↦ presentedByTyFamily_unit ihG)
    (fun _ ihG ↦ presentedByTyFamily_univ ihG)
    (fun _ _ _ hθ ihG ihD ihP ↦ presentedByTyFamily_substTy ihG ihD ihP hθ)
    (fun _ hc ihG ↦ presentedByTyFamily_el ihG hc)
    (fun _ _ _ ihG ihP ihQ ↦ presentedByTyFamily_pi ihG ihP ihQ)
    (fun _ _ _ ihG ihP ihQ ↦ presentedByTyFamily_sigma ihG ihP ihQ)
    (fun _ _ hM hN ihG ihP ↦ presentedByTyFamily_idTy ihG ihP hM hN)
    Γ G h

/-- Every type-family presentation related by `PRelTy Γ G A P` is presented by `Γ ⊢ A Type`. -/
theorem pRelTy_presented {Γ G A P} (h : PRelTy Γ G A P) : PresentedByTyFamily Γ G A P :=
  @PRelTy.rec
    (motive_1 := fun Γ G _ ↦ PresentedByCtx Γ G)
    (motive_2 := fun Γ G A P _ ↦ PresentedByTyFamily Γ G A P)
    presentedByCtx_empty
    (fun _ _ ihG ihP ↦ presentedByCtx_ext ihG ihP)
    (fun _ ihG ↦ presentedByTyFamily_bool ihG)
    (fun _ ihG ↦ presentedByTyFamily_unit ihG)
    (fun _ ihG ↦ presentedByTyFamily_univ ihG)
    (fun _ _ _ hθ ihG ihD ihP ↦ presentedByTyFamily_substTy ihG ihD ihP hθ)
    (fun _ hc ihG ↦ presentedByTyFamily_el ihG hc)
    (fun _ _ _ ihG ihP ihQ ↦ presentedByTyFamily_pi ihG ihP ihQ)
    (fun _ _ _ ihG ihP ihQ ↦ presentedByTyFamily_sigma ihG ihP ihQ)
    (fun _ _ hM hN ihG ihP ↦ presentedByTyFamily_idTy ihG ihP hM hN)
    Γ G A P h

/-! ### Determinism / Uniqueness (`pRelCtx_unique`, `pRelTy_unique`) -/

/-- `PRelCtx` is deterministic: any two presentations of `Γ` are equal. -/
theorem pRelCtx_unique {Γ G₁ G₂} (h₁ : PRelCtx Γ G₁) (h₂ : PRelCtx Γ G₂) : G₁ = G₂ :=
  @PRelCtx.rec
    (motive_1 := fun Γ G₁ _ ↦ ∀ G₂, PRelCtx Γ G₂ → G₁ = G₂)
    (motive_2 := fun Γ G₁ A P₁ _ ↦ ∀ G₂ P₂, PRelTy Γ G₂ A P₂ → G₁ = G₂ → P₁ = P₂)
    (fun _ h₂ ↦ by cases h₂; rfl)
    (fun _ _ ihG ihP _ h₂ ↦ by
      cases h₂ with
      | ext hG₂ hP₂ =>
        have hG := ihG _ hG₂
        subst hG
        have hP := ihP _ _ hP₂ rfl
        subst hP
        rfl)
    (fun _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ _ ihD ihP _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | substTy _ hD₂ hP₂ _ =>
        have hD := ihD _ hD₂
        have hP := ihP _ _ hP₂ hD
        subst hD; subst hP; rfl)
    (fun _ _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ ihP ihQ _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | pi _ hP₂ hQ₂ =>
        have hP := ihP _ _ hP₂ rfl
        subst hP
        have hQ := ihQ _ _ hQ₂ rfl
        subst hQ; rfl)
    (fun _ _ _ _ ihP ihQ _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | sigma _ hP₂ hQ₂ =>
        have hP := ihP _ _ hP₂ rfl
        subst hP
        have hQ := ihQ _ _ hQ₂ rfl
        subst hQ; rfl)
    (fun _ _ _ _ _ ihP _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | idTy _ hP₂ _ _ =>
        have hP := ihP _ _ hP₂ rfl
        subst hP; rfl)
    Γ G₁ h₁ G₂ h₂

/-- `PRelTy` is deterministic: any two presentations of `Γ ⊢ A Type` are equal. -/
theorem pRelTy_unique {Γ G₁ G₂ A P₁ P₂} (h₁ : PRelTy Γ G₁ A P₁) (h₂ : PRelTy Γ G₂ A P₂) :
    P₁ = P₂ :=
  @PRelTy.rec
    (motive_1 := fun Γ G₁ _ ↦ ∀ G₂, PRelCtx Γ G₂ → G₁ = G₂)
    (motive_2 := fun Γ G₁ A P₁ _ ↦ ∀ G₂ P₂, PRelTy Γ G₂ A P₂ → G₁ = G₂ → P₁ = P₂)
    (fun _ h₂ ↦ by cases h₂; rfl)
    (fun _ _ ihG ihP _ h₂ ↦ by
      cases h₂ with
      | ext hG₂ hP₂ =>
        have hG := ihG _ hG₂
        subst hG
        have hP := ihP _ _ hP₂ rfl
        subst hP
        rfl)
    (fun _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ _ ihD ihP _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | substTy _ hD₂ hP₂ _ =>
        have hD := ihD _ hD₂
        have hP := ihP _ _ hP₂ hD
        subst hD; subst hP; rfl)
    (fun _ _ _ _ _ h₂ hG ↦ by subst hG; cases h₂; rfl)
    (fun _ _ _ _ ihP ihQ _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | pi _ hP₂ hQ₂ =>
        have hP := ihP _ _ hP₂ rfl
        subst hP
        have hQ := ihQ _ _ hQ₂ rfl
        subst hQ; rfl)
    (fun _ _ _ _ ihP ihQ _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | sigma _ hP₂ hQ₂ =>
        have hP := ihP _ _ hP₂ rfl
        subst hP
        have hQ := ihQ _ _ hQ₂ rfl
        subst hQ; rfl)
    (fun _ _ _ _ _ ihP _ _ h₂ hG ↦ by
      subst hG
      cases h₂ with
      | idTy _ hP₂ _ _ =>
        have hP := ihP _ _ hP₂ rfl
        subst hP; rfl)
    Γ G₁ A P₁ h₁ G₂ P₂ h₂ (pRelCtx_unique (pRelTy_ctx h₁) (pRelTy_ctx h₂))

/-! ### Context-Equality Invariance (`pRelTy_of_eqCtx`) -/

/-- `PRelTy` is invariant under context definitional equality `Γ₁ ≡ Γ₂` sharing presentation `G`. -/
theorem pRelTy_of_eqCtx {Γ₁ Γ₂ G A P} (h₁ : PRelTy Γ₁ G A P)
    (hG₂ : PRelCtx Γ₂ G) (hΓ : EqCtx Γ₁ Γ₂) : PRelTy Γ₂ G A P := by
  exact @PRelTy.rec
    (motive_1 := fun _ _ _ ↦ True)
    (motive_2 := fun Γ₁ G A P _ ↦ ∀ Γ₂, PRelCtx Γ₂ G → EqCtx Γ₁ Γ₂ → PRelTy Γ₂ G A P)
    trivial
    (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ hG₂ _ ↦ .bool hG₂)
    (fun _ _ _ hG₂ _ ↦ .unit hG₂)
    (fun _ _ _ hG₂ _ ↦ .univ hG₂)
    (fun hG₁ hD hP hθ _ _ _ _ hG₂ hΓ ↦ by
      have hGp₁ := pRelCtx_presented hG₁
      have hGp₂ := pRelCtx_presented hG₂
      have hDp := pRelCtx_presented hD
      have hθ₂ := redSub_of_eqCtx hGp₁ hDp hGp₂.wfCtx hΓ (.eqCtx_refl hDp.wfCtx) hθ
      rw [substTyFam_eq_of_eqCtx hGp₁ hΓ hθ.wf]
      exact .substTy hG₂ hD hP hθ₂)
    (fun hG₁ hc _ _ hG₂ hΓ ↦ by
      have hGp₁ := pRelCtx_presented hG₁
      have hGp₂ := pRelCtx_presented hG₂
      have hu₁ := Judge.wfTy_univ hGp₁.wfCtx
      have hc₂ := redTm_of_eq hGp₁ (presentedByTyFamily_univ hGp₁) hGp₂.wfCtx
        (.wfTy_univ hGp₂.wfCtx) hΓ (.eqTy_refl hu₁) hc
        (.wfTm_conv hc.wf hΓ (.eqTy_refl hu₁)) (.eqTm_refl hc.wf)
      rw [elFam_eq_of_eqCtx hGp₁ hΓ hc.wf]
      exact .el hG₂ hc₂)
    (fun hG₁ hP hQ _ ihP ihQ _ hG₂ hΓ ↦ by
      have hGp₁ := pRelCtx_presented hG₁
      have hGp₂ := pRelCtx_presented hG₂
      have hPp₁ := pRelTy_presented hP
      have hQp₁ := pRelTy_presented hQ
      have hP₂ := ihP _ hG₂ hΓ
      have hPp₂ := pRelTy_presented hP₂
      have hExtEq := extPres_eq_of_eq hGp₁ hPp₁ hGp₂.wfCtx hPp₂.wfTy hΓ (.eqTy_refl hPp₁.wfTy)
      have hG2A : PRelCtx (.ext _ _) (extPres _ _ _ _) := hExtEq ▸ PRelCtx.ext hG₂ hP₂
      have hQ₂_raw := ihQ _ hG2A (.eqCtx_ext hΓ (.eqTy_refl hPp₁.wfTy))
      have hQ₂ : PRelTy (.ext _ _) (extPres _ _ _ _) _ _ := hExtEq ▸ hQ₂_raw
      have hQp₂ := pRelTy_presented hQ₂
      rw [piFam_eq_of_eq hGp₁ hGp₂.wfCtx hΓ hPp₁ hPp₂.wfTy (.eqTy_refl hPp₁.wfTy)
        hQp₁ hQp₂.wfTy (.eqTy_refl hQp₁.wfTy)]
      exact .pi hG₂ hP₂ hQ₂)
    (fun hG₁ hP hQ _ ihP ihQ _ hG₂ hΓ ↦ by
      have hGp₁ := pRelCtx_presented hG₁
      have hGp₂ := pRelCtx_presented hG₂
      have hPp₁ := pRelTy_presented hP
      have hQp₁ := pRelTy_presented hQ
      have hP₂ := ihP _ hG₂ hΓ
      have hPp₂ := pRelTy_presented hP₂
      have hExtEq := extPres_eq_of_eq hGp₁ hPp₁ hGp₂.wfCtx hPp₂.wfTy hΓ (.eqTy_refl hPp₁.wfTy)
      have hG2A : PRelCtx (.ext _ _) (extPres _ _ _ _) := hExtEq ▸ PRelCtx.ext hG₂ hP₂
      have hQ₂_raw := ihQ _ hG2A (.eqCtx_ext hΓ (.eqTy_refl hPp₁.wfTy))
      have hQ₂ : PRelTy (.ext _ _) (extPres _ _ _ _) _ _ := hExtEq ▸ hQ₂_raw
      have hQp₂ := pRelTy_presented hQ₂
      rw [sigmaFam_eq_of_eq hGp₁ hGp₂.wfCtx hΓ hPp₁ hPp₂.wfTy (.eqTy_refl hPp₁.wfTy)
        hQp₁ hQp₂.wfTy (.eqTy_refl hQp₁.wfTy)]
      exact .sigma hG₂ hP₂ hQ₂)
    (fun hG₁ hP hM hN _ ihP _ hG₂ hΓ ↦ by
      have hGp₁ := pRelCtx_presented hG₁
      have hGp₂ := pRelCtx_presented hG₂
      have hPp₁ := pRelTy_presented hP
      have hP₂ := ihP _ hG₂ hΓ
      have hPp₂ := pRelTy_presented hP₂
      have hM₂ := redTm_of_eq hGp₁ hPp₁ hGp₂.wfCtx hPp₂.wfTy hΓ (.eqTy_refl hPp₁.wfTy) hM
        (.wfTm_conv hM.wf hΓ (.eqTy_refl hPp₁.wfTy)) (.eqTm_refl hM.wf)
      have hN₂ := redTm_of_eq hGp₁ hPp₁ hGp₂.wfCtx hPp₂.wfTy hΓ (.eqTy_refl hPp₁.wfTy) hN
        (.wfTm_conv hN.wf hΓ (.eqTy_refl hPp₁.wfTy)) (.eqTm_refl hN.wf)
      rw [idTyFam_eq_of_eq hGp₁ hGp₂.wfCtx hΓ hPp₁ hPp₂.wfTy (.eqTy_refl hPp₁.wfTy)
        hM.wf hM₂.wf (.eqTm_refl hM.wf) hN.wf hN₂.wf (.eqTm_refl hN.wf)]
      exact .idTy hG₂ hP₂ hM₂ hN₂)
    Γ₁ G A P h₁ Γ₂ hG₂ hΓ

/-! ### Canonicity Induction Motive `CanProp` and One-Sided Equality Builders -/

/-- Mutual induction motive over all 12 judgement forms of 2DTT for Theorem 27
(`arXiv:2308.09621`, `main.tex:1137-1155`). -/
@[expose]
def CanProp : Judgement → Prop
  | .wfCtx Γ => ∃ G, PRelCtx Γ G
  | .eqCtx Γ₁ Γ₂ => ∃ G, PRelCtx Γ₁ G ∧ PRelCtx Γ₂ G
  | .wfSub Γ θ Δ => ∃ G D, PRelCtx Γ G ∧ PRelCtx Δ D ∧ RedSub Γ Δ G D θ
  | .eqSub Γ θ₁ θ₂ Δ =>
      ∃ G D, PRelCtx Γ G ∧ PRelCtx Δ D ∧ RedSub Γ Δ G D θ₁ ∧ RedSub Γ Δ G D θ₂
  | .wfSubEq Γ δ θ₁ θ₂ Δ =>
      ∃ G D, PRelCtx Γ G ∧ PRelCtx Δ D ∧
        RedSub Γ Δ G D θ₁ ∧ RedSub Γ Δ G D θ₂ ∧ RedSubEquiv Γ Δ G D δ θ₁ θ₂
  | .eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ =>
      ∃ G D, PRelCtx Γ G ∧ PRelCtx Δ D ∧
        RedSub Γ Δ G D θ₁ ∧ RedSub Γ Δ G D θ₂ ∧
        RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂ ∧ RedSubEquiv Γ Δ G D δ₂ θ₁ θ₂
  | .wfTy Γ A => ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A P
  | .eqTy Γ A₁ A₂ => ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A₁ P ∧ PRelTy Γ G A₂ P
  | .wfTm Γ M A => ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A P ∧ RedTm Γ A G P M
  | .eqTm Γ M₁ M₂ A =>
      ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A P ∧ RedTm Γ A G P M₁ ∧ RedTm Γ A G P M₂
  | .wfTmEq Γ α M₁ M₂ A =>
      ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A P ∧
        RedTm Γ A G P M₁ ∧ RedTm Γ A G P M₂ ∧ RedTmEquiv Γ A G P α M₁ M₂
  | .eqTmEq Γ α₁ α₂ M₁ M₂ A =>
      ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A P ∧
        RedTm Γ A G P M₁ ∧ RedTm Γ A G P M₂ ∧
        RedTmEquiv Γ A G P α₁ M₁ M₂ ∧ RedTmEquiv Γ A G P α₂ M₁ M₂

/-- Build `CanProp (.eqSub Γ θ₁ θ₂ Δ)` from `RedSub` on the left and `WfSub` on the right. -/
theorem canEqSub_of_left {Γ Δ G D θ₁ θ₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (h1 : RedSub Γ Δ G D θ₁) (h2 : WfSub Γ θ₂ Δ) (he : EqSub Γ θ₁ θ₂ Δ) :
    CanProp (.eqSub Γ θ₁ θ₂ Δ) :=
  ⟨G, D, hG, hD, h1, redSub_of_eqSub (pRelCtx_presented hG) (pRelCtx_presented hD) h1 h2 he⟩

/-- Build `CanProp (.eqSub Γ θ₁ θ₂ Δ)` from `RedSub` on the right and `WfSub` on the left. -/
theorem canEqSub_of_right {Γ Δ G D θ₁ θ₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (h1 : WfSub Γ θ₁ Δ) (h2 : RedSub Γ Δ G D θ₂) (he : EqSub Γ θ₁ θ₂ Δ) :
    CanProp (.eqSub Γ θ₁ θ₂ Δ) :=
  ⟨G, D, hG, hD,
    redSub_of_eqSub (pRelCtx_presented hG) (pRelCtx_presented hD) h2 h1 (.eqSub_symm he), h2⟩

/-- Build `CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ)` from `RedSubEquiv` on the left and `WfSubEq`
on the right. -/
theorem canEqSubEq_of_left {Γ Δ G D θ₁ θ₂ δ₁ δ₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (h1 : RedSubEquiv Γ Δ G D δ₁ θ₁ θ₂) (h2 : WfSubEq Γ δ₂ θ₁ θ₂ Δ)
    (he : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) :
    CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) :=
  let hGp := pRelCtx_presented hG; let hDp := pRelCtx_presented hD
  ⟨G, D, hG, hD, hθ₁, hθ₂, h1,
    redSubEquiv_of_eq hGp hDp hGp.wfCtx (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
      hθ₁.wf hθ₂.wf (.eqSub_refl hθ₁.wf) (.eqSub_refl hθ₂.wf) h1 h2 he⟩

/-- Build `CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ)` from `RedSubEquiv` on the right and `WfSubEq`
on the left. -/
theorem canEqSubEq_of_right {Γ Δ G D θ₁ θ₂ δ₁ δ₂}
    (hG : PRelCtx Γ G) (hD : PRelCtx Δ D)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Γ Δ G D θ₂)
    (h1 : WfSubEq Γ δ₁ θ₁ θ₂ Δ) (h2 : RedSubEquiv Γ Δ G D δ₂ θ₁ θ₂)
    (he : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) :
    CanProp (.eqSubEq Γ δ₁ δ₂ θ₁ θ₂ Δ) :=
  let hGp := pRelCtx_presented hG; let hDp := pRelCtx_presented hD
  ⟨G, D, hG, hD, hθ₁, hθ₂,
    redSubEquiv_of_eq hGp hDp hGp.wfCtx (.eqCtx_refl hGp.wfCtx) (.eqCtx_refl hDp.wfCtx)
      hθ₁.wf hθ₂.wf (.eqSub_refl hθ₁.wf) (.eqSub_refl hθ₂.wf) h2 h1 (.eqSubEq_symm he), h2⟩

/-- Build `CanProp (.eqTm Γ M₁ M₂ A)` from `RedTm` on the left and `WfTm` on the right. -/
theorem canEqTm_of_left {Γ G A P M₁ M₂}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (h1 : RedTm Γ A G P M₁) (h2 : WfTm Γ M₂ A) (he : EqTm Γ M₁ M₂ A) :
    CanProp (.eqTm Γ M₁ M₂ A) :=
  let hGp := pRelCtx_presented hG; let hPp := pRelTy_presented hP
  ⟨G, P, hG, hP, h1,
    redTm_of_eq hGp hPp hGp.wfCtx hPp.wfTy (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy) h1 h2 he⟩

/-- Build `CanProp (.eqTm Γ M₁ M₂ A)` from `RedTm` on the right and `WfTm` on the left. -/
theorem canEqTm_of_right {Γ G A P M₁ M₂}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (h1 : WfTm Γ M₁ A) (h2 : RedTm Γ A G P M₂) (he : EqTm Γ M₁ M₂ A) :
    CanProp (.eqTm Γ M₁ M₂ A) :=
  let hGp := pRelCtx_presented hG; let hPp := pRelTy_presented hP
  ⟨G, P, hG, hP,
    redTm_of_eq hGp hPp hGp.wfCtx hPp.wfTy (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy)
      h2 h1 (.eqTm_symm he), h2⟩

/-- Build `CanProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A)` from `RedTmEquiv` on the left and `WfTmEq`
on the right. -/
theorem canEqTmEq_of_left {Γ G A P M₁ M₂ α₁ α₂}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hM₁ : RedTm Γ A G P M₁) (hM₂ : RedTm Γ A G P M₂)
    (h1 : RedTmEquiv Γ A G P α₁ M₁ M₂) (h2 : WfTmEq Γ α₂ M₁ M₂ A)
    (he : EqTmEq Γ α₁ α₂ M₁ M₂ A) :
    CanProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A) :=
  let hGp := pRelCtx_presented hG; let hPp := pRelTy_presented hP
  ⟨G, P, hG, hP, hM₁, hM₂, h1,
    redTmEquiv_of_eq hGp hPp hGp.wfCtx hPp.wfTy (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy)
      hM₁.wf hM₂.wf (.eqTm_refl hM₁.wf) (.eqTm_refl hM₂.wf) h1 h2 he⟩

/-- Build `CanProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A)` from `RedTmEquiv` on the right and `WfTmEq`
on the left. -/
theorem canEqTmEq_of_right {Γ G A P M₁ M₂ α₁ α₂}
    (hG : PRelCtx Γ G) (hP : PRelTy Γ G A P)
    (hM₁ : RedTm Γ A G P M₁) (hM₂ : RedTm Γ A G P M₂)
    (h1 : WfTmEq Γ α₁ M₁ M₂ A) (h2 : RedTmEquiv Γ A G P α₂ M₁ M₂)
    (he : EqTmEq Γ α₁ α₂ M₁ M₂ A) :
    CanProp (.eqTmEq Γ α₁ α₂ M₁ M₂ A) :=
  let hGp := pRelCtx_presented hG; let hPp := pRelTy_presented hP
  ⟨G, P, hG, hP, hM₁, hM₂,
    redTmEquiv_of_eq hGp hPp hGp.wfCtx hPp.wfTy (.eqCtx_refl hGp.wfCtx) (.eqTy_refl hPp.wfTy)
      hM₁.wf hM₂.wf (.eqTm_refl hM₁.wf) (.eqTm_refl hM₂.wf) h2 h1 (.eqTmEq_symm he), h2⟩

end

end Papers.arxiv_2308_09621
