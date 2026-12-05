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

public import Papers.arxiv_2308_09621.TwoDimPresGrpd

/-!
# Base Syntactically Presented Constructors for 2DTT Canonicity

Constructs the base syntactically presented groupoids and type families (`•`, `Γ, A`, `A[θ]`,
`Bool`, `Unit`, `U`, `El`) and proves their presentation, congruence, and substitution laws for
Dmitry Filippov, *Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

## Main definitions

* `Papers.«arxiv-2308.09621».emptyPres`, `extPres`: presented context groupoids for `•` and `Γ, A`.
* `Papers.«arxiv-2308.09621».substTyFam`: substitution of presented type families via `EqSub`
  saturation.
* `Papers.«arxiv-2308.09621».boolPres`, `boolFam`, `unitPres`, `unitFam`: discrete/contractible
  presented groupoids and constant families for `Bool` and `Unit`.
* `Papers.«arxiv-2308.09621».elPresObj`, `univPres`, `univFam`, `elFam`: univalent universe `U`
  and decoding family `El c`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Base Presented Constructors: `•`, `Γ, A`, `A[θ]`, `Bool`, `Unit`, `U`, `El` -/

/-- Presented groupoid `⟨•⟩` for the empty context (`main.tex:1161`). -/
@[expose]
def emptyPres : CtxPres where
  obj θ := WfSub .empty θ .empty
  hom θ₁ θ₂ δ := WfSub .empty θ₁ .empty ∧ WfSub .empty θ₂ .empty ∧ WfSubEq .empty δ θ₁ θ₂ .empty

/-- `emptyPres` is presented by `.empty`. -/
theorem presentedByCtx_empty : PresentedByCtx .empty emptyPres where
  wfCtx := .wfCtx_empty
  obj_wf h := h
  obj_resp hwf _ _ := hwf
  hom_wf h := h
  hom_resp h1 h2 hδ _ _ _ _ := ⟨h1, h2, hδ⟩
  hom_refl h := ⟨h, h, .wfSubEq_refl h⟩
  hom_symm h := ⟨h.2.1, h.1, .wfSubEq_symm h.2.2⟩
  hom_trans h1 h2 := ⟨h1.1, h2.2.1, .wfSubEq_trans h1.2.2 h2.2.2⟩

/-- Presented groupoid `⟨Γ, A⟩` for context extension. -/
@[expose]
def extPres (G : CtxPres) (Γ : RawCtx) (A : RawTy) (P : TyFamPres) : CtxPres where
  obj θ := WfSub .empty θ (.ext Γ A) ∧
    G.obj (.comp (.ext Γ A) θ (.wk Γ A)) ∧
    (P.fiber (.comp (.ext Γ A) θ (.wk Γ A))).obj
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ)
  hom θ₁ θ₂ δ := WfSub .empty θ₁ (.ext Γ A) ∧ WfSub .empty θ₂ (.ext Γ A) ∧
    WfSubEq .empty δ θ₁ θ₂ (.ext Γ A) ∧
    G.hom (.comp (.ext Γ A) θ₁ (.wk Γ A)) (.comp (.ext Γ A) θ₂ (.wk Γ A)) (wkEqSub Γ A δ) ∧
    (P.fiber (.comp (.ext Γ A) θ₁ (.wk Γ A))).obj
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁) ∧
    (P.fiber (.comp (.ext Γ A) θ₂ (.wk Γ A))).hom
      (.map Γ A (wkEqSub Γ A δ) (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁))
      (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂) (.qEq Γ A δ)

/-- `extPres G Γ A P` is presented by `.ext Γ A`. -/
theorem presentedByCtx_ext {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P) :
    PresentedByCtx (.ext Γ A) (extPres G Γ A P) := by
  have hΓ := hG.wfCtx
  have hA := hP.wfTy
  have hwk := Judge.wfSub_wk hΓ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hq := Judge.wfTm_q hΓ hA
  have hΓA := Judge.wfCtx_ext hΓ hA
  refine ⟨hΓA, fun h ↦ h.1, fun {θ₁ θ₂} h2 heq h1 ↦ ?_, fun h ↦ ?_,
    fun {θ₁ θ₁' θ₂ θ₂' δ₁ δ₂} h1' h2' hδ2 e1 e2 eδ h ↦ ?_,
    fun {θ} hθ ↦ ?_, fun {θ₁ θ₂ δ} hδ ↦ ?_, fun {θ₁ θ₂ θ₃ δ₁ δ₂} h1 h2 ↦ ?_⟩
  · have hwk_eq : EqSub .empty (.comp (.ext Γ A) θ₁ (.wk Γ A))
        (.comp (.ext Γ A) θ₂ (.wk Γ A)) Γ :=
      .eqSub_comp_cong (.eqCtx_refl hΓA) heq (.eqSub_refl hwk)
    have hg2 : G.obj (.comp (.ext Γ A) θ₂ (.wk Γ A)) :=
      hG.obj_resp (.wfSub_comp h2 hwk) hwk_eq h1.2.1
    have hq_eq : EqTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂)
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hAwk) heq (.eqTm_refl hq))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h1.1 hwk hA)
    have hq2_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂)
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm h2 hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp h2 hwk hA)
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hwk_eq) (.eqTy_refl hA)))
    refine ⟨h2, hg2, ?_⟩
    rw [← hP.fiber_resp h1.2.1 hg2 hwk_eq]
    exact (hP.fiber_pres h1.2.1).obj_resp hq2_wf hq_eq h1.2.2
  · obtain ⟨hw1, hw2, _⟩ := hG.hom_wf h.2.2.2.1
    have hq2 := ((hP.fiber_pres hw2).hom_wf h.2.2.2.2.2).2.1
    exact ⟨⟨h.1, hw1, h.2.2.2.2.1⟩, ⟨h.2.1, hw2, hq2⟩, h.2.2.1⟩
  · obtain ⟨h1, h2, hδ1, hwδ, hq1, hqeq⟩ := h
    obtain ⟨hw1, hw2, _⟩ := hG.hom_wf hwδ
    have hw1_eq : EqSub .empty (.comp (.ext Γ A) θ₁ (.wk Γ A))
        (.comp (.ext Γ A) θ₁' (.wk Γ A)) Γ :=
      .eqSub_comp_cong (.eqCtx_refl hΓA) e1 (.eqSub_refl hwk)
    have hw2_eq : EqSub .empty (.comp (.ext Γ A) θ₂ (.wk Γ A))
        (.comp (.ext Γ A) θ₂' (.wk Γ A)) Γ :=
      .eqSub_comp_cong (.eqCtx_refl hΓA) e2 (.eqSub_refl hwk)
    have hwδ_eq : EqSubEq .empty (wkEqSub Γ A δ₁) (wkEqSub Γ A δ₂)
        (.comp (.ext Γ A) θ₁ (.wk Γ A)) (.comp (.ext Γ A) θ₂ (.wk Γ A)) Γ :=
      eqSubEq_wkEqSub_cong hΓ hA (.eqCtx_refl hΓ) (.eqTy_refl hA) eδ
    have hwδ2 : G.hom (.comp (.ext Γ A) θ₁' (.wk Γ A)) (.comp (.ext Γ A) θ₂' (.wk Γ A))
        (wkEqSub Γ A δ₂) :=
      hG.hom_resp (.wfSub_comp h1' hwk) (.wfSub_comp h2' hwk)
        (wfSubEq_wkEqSub hΓ hA hδ2) hw1_eq hw2_eq hwδ_eq hwδ
    have hw1' : G.obj (.comp (.ext Γ A) θ₁' (.wk Γ A)) := (hG.hom_wf hwδ2).1
    have hw2' : G.obj (.comp (.ext Γ A) θ₂' (.wk Γ A)) := (hG.hom_wf hwδ2).2.1
    have hq1_eq : EqTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁')
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hAwk) e1 (.eqTm_refl hq))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h1 hwk hA)
    have hq1'_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁')
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm h1' hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp h1' hwk hA)
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hw1_eq) (.eqTy_refl hA)))
    have hq1' : (P.fiber (.comp (.ext Γ A) θ₁' (.wk Γ A))).obj
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁') := by
      rw [← hP.fiber_resp hw1 hw1' hw1_eq]
      exact (hP.fiber_pres hw1).obj_resp hq1'_wf hq1_eq hq1
    have hq2_eq : EqTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂')
        (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A))) :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓA) (.eqTy_refl hAwk) e2 (.eqTm_refl hq))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h2 hwk hA)
    have hty2 : EqTy .empty (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A)))
        (.substTy Γ A (.comp (.ext Γ A) θ₂' (.wk Γ A))) :=
      .eqTy_substTy_cong (.eqCtx_refl hΓ) hw2_eq (.eqTy_refl hA)
    have hm_eq : EqTm .empty
        (.map Γ A (wkEqSub Γ A δ₁) (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁))
        (.map Γ A (wkEqSub Γ A δ₂) (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁'))
        (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A))) :=
      .eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hwδ_eq hq1_eq
    have hqeq' : (P.fiber (.comp (.ext Γ A) θ₂' (.wk Γ A))).hom
        (.map Γ A (wkEqSub Γ A δ₂) (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁'))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂') (.qEq Γ A δ₂) := by
      rw [← hP.fiber_resp hw2 hw2' hw2_eq]
      have hsrc : WfTm .empty
          (.map Γ A (wkEqSub Γ A δ₂) (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁'))
          (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A))) :=
        .wfTm_conv (.wfTm_map hA (wfSubEq_wkEqSub hΓ hA hδ2)
          (.wfTm_conv (.wfTm_substTm h1' hAwk hq) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_comp h1' hwk hA)))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)
      have htgt : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂')
          (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A))) :=
        .wfTm_conv (.wfTm_substTm h2' hAwk hq) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (.eqTy_substTy_comp h2' hwk hA) (.eqTy_symm hty2))
      have hq2wf : WfTmEq .empty (.qEq Γ A δ₂)
          (.map Γ A (wkEqSub Γ A δ₂) (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁'))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂')
          (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A))) :=
        .wfTmEq_conv (.wfTmEq_qEq hA hδ2) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)
          (.eqTm_refl (.wfTm_map hA (wfSubEq_wkEqSub hΓ hA hδ2)
            (.wfTm_conv (.wfTm_substTm h1' hAwk hq) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp h1' hwk hA))))
          (.eqTm_refl (.wfTm_conv (.wfTm_substTm h2' hAwk hq) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_comp h2' hwk hA)))
      exact (hP.fiber_pres hw2).hom_resp hsrc htgt hq2wf hm_eq hq2_eq
        (.eqTmEq_qEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) eδ) hqeq
    exact ⟨h1', h2', hδ2, hwδ2, hq1', hqeq'⟩
  · have hqwf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ)
        (.substTy Γ A (.comp (.ext Γ A) θ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm hθ.1 hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp hθ.1 hwk hA)
    have hwk_r : G.hom (.comp (.ext Γ A) θ (.wk Γ A)) (.comp (.ext Γ A) θ (.wk Γ A))
        (wkEqSub Γ A (.refl θ)) :=
      hG.hom_resp (.wfSub_comp hθ.1 hwk) (.wfSub_comp hθ.1 hwk)
        (wfSubEq_wkEqSub hΓ hA (.wfSubEq_refl hθ.1))
        (.eqSub_refl (.wfSub_comp hθ.1 hwk)) (.eqSub_refl (.wfSub_comp hθ.1 hwk))
        (.eqSubEq_symm (eqSubEq_wkEqSub_refl hΓ hA hθ.1)) (hG.hom_refl hθ.2.1)
    have hm_eq : EqTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ)
        (.map Γ A (wkEqSub Γ A (.refl θ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ))
        (.substTy Γ A (.comp (.ext Γ A) θ (.wk Γ A))) :=
      .eqTm_symm (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (eqSubEq_wkEqSub_refl hΓ hA hθ.1) (.eqTm_refl hqwf))
        (.eqTm_map_refl (.wfSub_comp hθ.1 hwk) hA hqwf))
    have hqr : (P.fiber (.comp (.ext Γ A) θ (.wk Γ A))).hom
        (.map Γ A (wkEqSub Γ A (.refl θ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ) (.qEq Γ A (.refl θ)) :=
      (hP.fiber_pres hθ.2.1).hom_resp
        (.wfTm_map hA (wfSubEq_wkEqSub hΓ hA (.wfSubEq_refl hθ.1)) hqwf) hqwf
        (.wfTmEq_qEq hA (.wfSubEq_refl hθ.1)) hm_eq (.eqTm_refl hqwf)
        (.eqTmEq_conv (.eqTmEq_symm (eqTmEq_qEq_refl .wfCtx_empty hΓ hA hθ.1))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_comp hθ.1 hwk) hA))
          (.eqTm_symm hm_eq) (.eqTm_refl hqwf))
        ((hP.fiber_pres hθ.2.1).hom_refl hθ.2.2)
    exact ⟨hθ.1, hθ.1, .wfSubEq_refl hθ.1, hwk_r, hθ.2.2, hqr⟩
  · obtain ⟨h1, h2, hδwf, hwδ, hq1, hqeq⟩ := hδ
    obtain ⟨hw1, hw2, _⟩ := hG.hom_wf hwδ
    have hq1_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm h1 hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h1 hwk hA)
    have hq2_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂)
        (.substTy Γ A (.comp (.ext Γ A) θ₂ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm h2 hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h2 hwk hA)
    have hwδs : G.hom (.comp (.ext Γ A) θ₂ (.wk Γ A)) (.comp (.ext Γ A) θ₁ (.wk Γ A))
        (wkEqSub Γ A (.symm δ)) :=
      hG.hom_resp (.wfSub_comp h2 hwk) (.wfSub_comp h1 hwk)
        (wfSubEq_wkEqSub hΓ hA (.wfSubEq_symm hδwf))
        (.eqSub_refl (.wfSub_comp h2 hwk)) (.eqSub_refl (.wfSub_comp h1 hwk))
        (.eqSubEq_symm (eqSubEq_wkEqSub_symm hΓ hA h1 h2 hδwf)) (hG.hom_symm hwδ)
    have hq2 : (P.fiber (.comp (.ext Γ A) θ₂ (.wk Γ A))).obj
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂) :=
      ((hP.fiber_pres hw2).hom_wf hqeq).2.1
    have hstep := hP.map_hom (hG.hom_symm hwδ) ((hP.fiber_pres hw2).hom_symm hqeq)
    have hmsrc : EqTm .empty
        (.map Γ A (.symm (wkEqSub Γ A δ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂))
        (.map Γ A (wkEqSub Γ A (.symm δ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂))
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqSubEq_symm (eqSubEq_wkEqSub_symm hΓ hA h1 h2 hδwf)) (.eqTm_refl hq2_wf)
    have hmtgt : EqTm .empty
        (.map Γ A (.symm (wkEqSub Γ A δ)) (.map Γ A (wkEqSub Γ A δ)
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      eqTm_map_symm_map hΓ hA (.wfSub_comp h1 hwk) (wfSubEq_wkEqSub hΓ hA hδwf) hq1_wf
    have hqsym : (P.fiber (.comp (.ext Γ A) θ₁ (.wk Γ A))).hom
        (.map Γ A (wkEqSub Γ A (.symm δ))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₂))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁) (.qEq Γ A (.symm δ)) :=
      (hP.fiber_pres hw1).hom_resp
        (.wfTm_map hA (wfSubEq_wkEqSub hΓ hA (.wfSubEq_symm hδwf)) hq2_wf) hq1_wf
        (.wfTmEq_qEq hA (.wfSubEq_symm hδwf)) hmsrc hmtgt
        (.eqTmEq_conv (.eqTmEq_symm (eqTmEq_qEq_symm .wfCtx_empty hΓ hA h1 h2 hδwf))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_comp h1 hwk) hA))
          (.eqTm_symm hmsrc) (.eqTm_symm hmtgt))
        hstep
    exact ⟨h2, h1, .wfSubEq_symm hδwf, hwδs, hq2, hqsym⟩
  · obtain ⟨h1a, h2a, hδ1, hwδ1, hq1, hqeq1⟩ := h1
    obtain ⟨_, h3a, hδ2, hwδ2, _, hqeq2⟩ := h2
    obtain ⟨hw1, hw2, _⟩ := hG.hom_wf hwδ1
    obtain ⟨_, hw3, _⟩ := hG.hom_wf hwδ2
    have hq1_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)
        (.substTy Γ A (.comp (.ext Γ A) θ₁ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm h1a hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h1a hwk hA)
    have hq3_wf : WfTm .empty (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₃)
        (.substTy Γ A (.comp (.ext Γ A) θ₃ (.wk Γ A))) :=
      .wfTm_conv (.wfTm_substTm h3a hAwk hq) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_substTy_comp h3a hwk hA)
    have hwtr : G.hom (.comp (.ext Γ A) θ₁ (.wk Γ A)) (.comp (.ext Γ A) θ₃ (.wk Γ A))
        (wkEqSub Γ A (.trans θ₂ δ₁ δ₂)) :=
      hG.hom_resp (.wfSub_comp h1a hwk) (.wfSub_comp h3a hwk)
        (wfSubEq_wkEqSub hΓ hA (.wfSubEq_trans hδ1 hδ2))
        (.eqSub_refl (.wfSub_comp h1a hwk)) (.eqSub_refl (.wfSub_comp h3a hwk))
        (.eqSubEq_symm (eqSubEq_wkEqSub_trans hΓ hA hδ1 hδ2)) (hG.hom_trans hwδ1 hwδ2)
    have hstep := (hP.fiber_pres hw3).hom_trans (hP.map_hom hwδ2 hqeq1) hqeq2
    have hmsrc : EqTm .empty
        (.map Γ A (wkEqSub Γ A δ₂) (.map Γ A (wkEqSub Γ A δ₁)
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁)))
        (.map Γ A (wkEqSub Γ A (.trans θ₂ δ₁ δ₂))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁))
        (.substTy Γ A (.comp (.ext Γ A) θ₃ (.wk Γ A))) :=
      .eqTm_trans (.eqTm_symm (.eqTm_map_trans hA (wfSubEq_wkEqSub hΓ hA hδ1)
          (wfSubEq_wkEqSub hΓ hA hδ2) hq1_wf))
        (.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (.eqSubEq_symm (eqSubEq_wkEqSub_trans hΓ hA hδ1 hδ2)) (.eqTm_refl hq1_wf))
    have hqtr : (P.fiber (.comp (.ext Γ A) θ₃ (.wk Γ A))).hom
        (.map Γ A (wkEqSub Γ A (.trans θ₂ δ₁ δ₂))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₁))
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) θ₃)
        (.qEq Γ A (.trans θ₂ δ₁ δ₂)) :=
      (hP.fiber_pres hw3).hom_resp
        (.wfTm_map hA (wfSubEq_wkEqSub hΓ hA (.wfSubEq_trans hδ1 hδ2)) hq1_wf) hq3_wf
        (.wfTmEq_qEq hA (.wfSubEq_trans hδ1 hδ2)) hmsrc (.eqTm_refl hq3_wf)
        (.eqTmEq_conv (.eqTmEq_symm (eqTmEq_qEq_trans .wfCtx_empty hΓ hA h1a h2a h3a hδ1 hδ2))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_substTy (.wfSub_comp h3a hwk) hA))
          (.eqTm_symm hmsrc) (.eqTm_refl hq3_wf))
        hstep
    exact ⟨h1a, h3a, .wfSubEq_trans hδ1 hδ2, hwtr, hq1, hqtr⟩

/-- `extPres` respects `Γ₁ ≡ Γ₂` and `A₁ ≡ A₂` on the nose. -/
theorem extPres_eq_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ : RawTy} {P : TyFamPres}
    (hG : PresentedByCtx Γ₁ G) (hP : PresentedByTyFamily Γ₁ G A₁ P)
    (hΓ₂ : WfCtx Γ₂) (hA₂ : WfTy Γ₂ A₂) (hΓ : EqCtx Γ₁ Γ₂) (hA : EqTy Γ₁ A₁ A₂) :
    extPres G Γ₁ A₁ P = extPres G Γ₂ A₂ P := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  have hP2 := presentedByTyFamily_of_eq hG hP hΓ₂ hA₂ hΓ hA
  have hdir : ∀ {Γa Γb : RawCtx} {Aa Ab : RawTy}
      (hGa : PresentedByCtx Γa G) (hPa : PresentedByTyFamily Γa G Aa P)
      (hGb : PresentedByCtx Γb G) (hPb : PresentedByTyFamily Γb G Ab P),
      EqCtx Γa Γb → EqTy Γa Aa Ab →
      (∀ θ, (extPres G Γa Aa P).obj θ → (extPres G Γb Ab P).obj θ) ∧
      (∀ θ₁ θ₂ δ, (extPres G Γa Aa P).hom θ₁ θ₂ δ → (extPres G Γb Ab P).hom θ₁ θ₂ δ) := by
    intro Γa Γb Aa Ab hGa hPa hGb hPb heΓ heA
    have hEab : EqCtx (.ext Γa Aa) (.ext Γb Ab) := .eqCtx_ext heΓ heA
    have hwka := Judge.wfSub_wk hGa.wfCtx hPa.wfTy
    have hwkb := Judge.wfSub_wk hGb.wfCtx hPb.wfTy
    have hAwka := Judge.wfTy_substTy hwka hPa.wfTy
    have hAwkb := Judge.wfTy_substTy hwkb hPb.wfTy
    have hqa := Judge.wfTm_q hGa.wfCtx hPa.wfTy
    have hqb := Judge.wfTm_q hGb.wfCtx hPb.wfTy
    refine ⟨fun θ h ↦ ?_, fun θ₁ θ₂ δ h ↦ ?_⟩
    · have hθb : WfSub .empty θ (.ext Γb Ab) := .wfSub_conv h.1 (.eqCtx_refl .wfCtx_empty) hEab
      have hwk_eq : EqSub .empty (.comp (.ext Γa Aa) θ (.wk Γa Aa))
          (.comp (.ext Γb Ab) θ (.wk Γb Ab)) Γa :=
        .eqSub_comp_cong hEab (.eqSub_refl h.1) (.eqSub_wk_cong heΓ heA)
      have hgb : G.obj (.comp (.ext Γb Ab) θ (.wk Γb Ab)) :=
        hGa.obj_resp (.wfSub_conv (.wfSub_comp hθb hwkb) (.eqCtx_refl .wfCtx_empty)
          (.eqCtx_symm heΓ)) hwk_eq h.2.1
      have hty_eq : EqTy .empty (.substTy Γa Aa (.comp (.ext Γa Aa) θ (.wk Γa Aa)))
          (.substTy Γb Ab (.comp (.ext Γb Ab) θ (.wk Γb Ab))) :=
        .eqTy_substTy_cong heΓ hwk_eq heA
      have hq_eq : EqTm .empty (.substTm (.ext Γa Aa) (.substTy Γa Aa (.wk Γa Aa)) (.q Γa Aa) θ)
          (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ)
          (.substTy Γa Aa (.comp (.ext Γa Aa) θ (.wk Γa Aa))) :=
        .eqTm_conv (.eqTm_substTm_cong hEab
            (.eqTy_substTy_cong heΓ (.eqSub_wk_cong heΓ heA) heA) (.eqSub_refl h.1)
            (.eqTm_q_cong heΓ heA))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h.1 hwka hPa.wfTy)
      have hqb_wf : WfTm .empty (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ)
          (.substTy Γa Aa (.comp (.ext Γa Aa) θ (.wk Γa Aa))) :=
        .wfTm_conv (.wfTm_substTm hθb hAwkb hqb) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_trans (.eqTy_substTy_comp hθb hwkb hPb.wfTy) (.eqTy_symm hty_eq))
      refine ⟨hθb, hgb, ?_⟩
      rw [← hPa.fiber_resp h.2.1 hgb hwk_eq]
      exact (hPa.fiber_pres h.2.1).obj_resp hqb_wf hq_eq h.2.2
    · obtain ⟨h1a, h2a, hδa, hwδ, hq1a, hqeqa⟩ := h
      obtain ⟨hw1a, hw2a, _⟩ := hGa.hom_wf hwδ
      have h1b : WfSub .empty θ₁ (.ext Γb Ab) := .wfSub_conv h1a (.eqCtx_refl .wfCtx_empty) hEab
      have h2b : WfSub .empty θ₂ (.ext Γb Ab) := .wfSub_conv h2a (.eqCtx_refl .wfCtx_empty) hEab
      have hδb : WfSubEq .empty δ θ₁ θ₂ (.ext Γb Ab) :=
        .wfSubEq_conv hδa (.eqCtx_refl .wfCtx_empty) hEab (.eqSub_refl h1a) (.eqSub_refl h2a)
      have hw1_eq : EqSub .empty (.comp (.ext Γa Aa) θ₁ (.wk Γa Aa))
          (.comp (.ext Γb Ab) θ₁ (.wk Γb Ab)) Γa :=
        .eqSub_comp_cong hEab (.eqSub_refl h1a) (.eqSub_wk_cong heΓ heA)
      have hw2_eq : EqSub .empty (.comp (.ext Γa Aa) θ₂ (.wk Γa Aa))
          (.comp (.ext Γb Ab) θ₂ (.wk Γb Ab)) Γa :=
        .eqSub_comp_cong hEab (.eqSub_refl h2a) (.eqSub_wk_cong heΓ heA)
      have hwδ_eq : EqSubEq .empty (wkEqSub Γa Aa δ) (wkEqSub Γb Ab δ)
          (.comp (.ext Γa Aa) θ₁ (.wk Γa Aa)) (.comp (.ext Γa Aa) θ₂ (.wk Γa Aa)) Γa :=
        eqSubEq_wkEqSub_cong hGa.wfCtx hPa.wfTy heΓ heA (.eqSubEq_refl hδa)
      have hwδb : G.hom (.comp (.ext Γb Ab) θ₁ (.wk Γb Ab)) (.comp (.ext Γb Ab) θ₂ (.wk Γb Ab))
          (wkEqSub Γb Ab δ) :=
        hGa.hom_resp
          (.wfSub_conv (.wfSub_comp h1b hwkb) (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm heΓ))
          (.wfSub_conv (.wfSub_comp h2b hwkb) (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm heΓ))
          (.wfSubEq_conv (wfSubEq_wkEqSub hGb.wfCtx hPb.wfTy hδb) (.eqCtx_refl .wfCtx_empty)
            (.eqCtx_symm heΓ) (.eqSub_refl (.wfSub_comp h1b hwkb))
            (.eqSub_refl (.wfSub_comp h2b hwkb)))
          hw1_eq hw2_eq hwδ_eq hwδ
      have hw1b := (hGa.hom_wf hwδb).1
      have hw2b := (hGa.hom_wf hwδb).2.1
      have hty1 : EqTy .empty (.substTy Γa Aa (.comp (.ext Γa Aa) θ₁ (.wk Γa Aa)))
          (.substTy Γb Ab (.comp (.ext Γb Ab) θ₁ (.wk Γb Ab))) :=
        .eqTy_substTy_cong heΓ hw1_eq heA
      have hty2 : EqTy .empty (.substTy Γa Aa (.comp (.ext Γa Aa) θ₂ (.wk Γa Aa)))
          (.substTy Γb Ab (.comp (.ext Γb Ab) θ₂ (.wk Γb Ab))) :=
        .eqTy_substTy_cong heΓ hw2_eq heA
      have hq1_eq : EqTm .empty (.substTm (.ext Γa Aa) (.substTy Γa Aa (.wk Γa Aa)) (.q Γa Aa) θ₁)
          (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₁)
          (.substTy Γa Aa (.comp (.ext Γa Aa) θ₁ (.wk Γa Aa))) :=
        .eqTm_conv (.eqTm_substTm_cong hEab
            (.eqTy_substTy_cong heΓ (.eqSub_wk_cong heΓ heA) heA) (.eqSub_refl h1a)
            (.eqTm_q_cong heΓ heA))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h1a hwka hPa.wfTy)
      have hq2_eq : EqTm .empty (.substTm (.ext Γa Aa) (.substTy Γa Aa (.wk Γa Aa)) (.q Γa Aa) θ₂)
          (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₂)
          (.substTy Γa Aa (.comp (.ext Γa Aa) θ₂ (.wk Γa Aa))) :=
        .eqTm_conv (.eqTm_substTm_cong hEab
            (.eqTy_substTy_cong heΓ (.eqSub_wk_cong heΓ heA) heA) (.eqSub_refl h2a)
            (.eqTm_q_cong heΓ heA))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp h2a hwka hPa.wfTy)
      have hq1b : (P.fiber (.comp (.ext Γb Ab) θ₁ (.wk Γb Ab))).obj
          (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₁) := by
        rw [← hPa.fiber_resp hw1a hw1b hw1_eq]
        exact (hPa.fiber_pres hw1a).obj_resp
          (.wfTm_conv (.wfTm_substTm h1b hAwkb hqb) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_trans (.eqTy_substTy_comp h1b hwkb hPb.wfTy) (.eqTy_symm hty1)))
          hq1_eq hq1a
      have hqeqb : (P.fiber (.comp (.ext Γb Ab) θ₂ (.wk Γb Ab))).hom
          (.map Γb Ab (wkEqSub Γb Ab δ)
            (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₁))
          (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₂) (.qEq Γb Ab δ) := by
        rw [← hPa.fiber_resp hw2a hw2b hw2_eq]
        have hmb : WfTm .empty (.map Γb Ab (wkEqSub Γb Ab δ)
            (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₁))
            (.substTy Γb Ab (.comp (.ext Γb Ab) θ₂ (.wk Γb Ab))) :=
          .wfTm_map hPb.wfTy (wfSubEq_wkEqSub hGb.wfCtx hPb.wfTy hδb)
            (.wfTm_conv (.wfTm_substTm h1b hAwkb hqb) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_substTy_comp h1b hwkb hPb.wfTy))
        have hqb2 : WfTm .empty (.substTm (.ext Γb Ab) (.substTy Γb Ab (.wk Γb Ab)) (.q Γb Ab) θ₂)
            (.substTy Γb Ab (.comp (.ext Γb Ab) θ₂ (.wk Γb Ab))) :=
          .wfTm_conv (.wfTm_substTm h2b hAwkb hqb) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_substTy_comp h2b hwkb hPb.wfTy)
        exact (hPa.fiber_pres hw2a).hom_resp
          (.wfTm_conv hmb (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
          (.wfTm_conv hqb2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2))
          (.wfTmEq_conv (.wfTmEq_qEq hPb.wfTy hδb) (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty2)
            (.eqTm_refl hmb) (.eqTm_refl hqb2))
          (.eqTm_map_cong heΓ heA hwδ_eq hq1_eq) hq2_eq
          (.eqTmEq_qEq_cong heΓ heA (.eqSubEq_refl hδa)) hqeqa
      exact ⟨h1b, h2b, hδb, hwδb, hq1b, hqeqb⟩
  have h1 := hdir hG hP hG2 hP2 hΓ hA
  have h2 := hdir hG2 hP2 hG hP (.eqCtx_symm hΓ) (.eqTy_conv (.eqTy_symm hA) hΓ)
  ext θ
  · exact ⟨h1.1 θ, h2.1 θ⟩
  · exact ⟨h1.2 _ _ _, h2.2 _ _ _⟩

/-- Presented type family `⟨A[θ]⟩` via existential saturation over `EqSub`. -/
@[expose]
def substTyFam (G : CtxPres) (Γ Δ : RawCtx) (P : TyFamPres) (θ : RawSub) : TyFamPres where
  fiber σ :=
    { obj := fun M ↦ G.obj σ ∧ ∃ τ, EqSub .empty τ (.comp Γ σ θ) Δ ∧ (P.fiber τ).obj M
      hom := fun M₁ M₂ α ↦
        G.obj σ ∧ ∃ τ, EqSub .empty τ (.comp Γ σ θ) Δ ∧ (P.fiber τ).hom M₁ M₂ α }

/-- On any `σ ∈ G.obj` with reducible `θ`, `(substTyFam G Γ Δ P θ).fiber σ = P.fiber (σ ≫ θ)`. -/
theorem substTyFam_fiber_of_redSub {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ σ : RawSub} (hD : PresentedByCtx Δ D) (hP : PresentedByTyFamily Δ D A P)
    (hθ : RedSub Γ Δ G D θ) (hσ : G.obj σ) :
    (substTyFam G Γ Δ P θ).fiber σ = P.fiber (.comp Γ σ θ) := by
  have hσθ : D.obj (.comp Γ σ θ) := hθ.obj hσ
  ext M
  · constructor
    · rintro ⟨_, τ, heq, hM⟩
      have hτ : D.obj τ := presentedByTyFamily_obj_ctx hP hM
      rwa [← hP.fiber_resp hτ hσθ heq]
    · intro hM
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf hσθ), hM⟩
  · constructor
    · rintro ⟨_, τ, heq, hα⟩
      have hτ : D.obj τ := presentedByTyFamily_hom_ctx hP hα
      rwa [← hP.fiber_resp hτ hσθ heq]
    · intro hα
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf hσθ), hα⟩

/-- `substTyFam` is presented by `.substTy Δ A θ` whenever `θ` is reducible. -/
theorem presentedByTyFamily_substTy {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {P : TyFamPres}
    {θ : RawSub} (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hP : PresentedByTyFamily Δ D A P) (hθ : RedSub Γ Δ G D θ) :
    PresentedByTyFamily Γ G (.substTy Δ A θ) (substTyFam G Γ Δ P θ) := by
  refine ⟨.wfTy_substTy hθ.wf hP.wfTy, ?_, fun {σ} hσ ↦ ?_, fun {σ₁ σ₂} h1 h2 heq ↦ ?_,
    fun {σ₁ σ₂ δ M} hδ hM ↦ ?_, fun {σ₁ σ₂ δ M₁ M₂ α} hδ hα ↦ ?_⟩
  · ext σ M <;> simp [TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, substTyFam]
  · rw [substTyFam_fiber_of_redSub hD hP hθ hσ]
    exact presentedByTy_of_eqTy (hP.fiber_pres (hθ.obj hσ))
      (.wfTy_substTy (hG.obj_wf hσ) (.wfTy_substTy hθ.wf hP.wfTy))
      (.eqTy_symm (.eqTy_substTy_comp (hG.obj_wf hσ) hθ.wf hP.wfTy))
  · rw [substTyFam_fiber_of_redSub hD hP hθ h1, substTyFam_fiber_of_redSub hD hP hθ h2]
    exact hP.fiber_resp (hθ.obj h1) (hθ.obj h2)
      (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx) heq (.eqSub_refl hθ.wf))
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    rw [substTyFam_fiber_of_redSub hD hP hθ h1] at hM
    rw [substTyFam_fiber_of_redSub hD hP hθ h2]
    have hm1 := hP.map_obj (hθ.hom hδ) hM
    have hMwf := (hP.fiber_pres (hθ.obj h1)).obj_wf hM
    have hm_eq := Judge.eqTm_map_substTy hθ.wf hP.wfTy hδwf hMwf
    exact (hP.fiber_pres (hθ.obj h2)).obj_resp
      (.wfTm_conv (.wfTm_map (.wfTy_substTy hθ.wf hP.wfTy) hδwf
          (.wfTm_conv hMwf (.eqCtx_refl .wfCtx_empty)
            (.eqTy_symm (.eqTy_substTy_comp (hG.obj_wf h1) hθ.wf hP.wfTy))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_substTy_comp (hG.obj_wf h2) hθ.wf hP.wfTy))
      (.eqTm_symm hm_eq) hm1
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    rw [substTyFam_fiber_of_redSub hD hP hθ h1] at hα
    rw [substTyFam_fiber_of_redSub hD hP hθ h2]
    obtain ⟨hm1, hm2, hαwf⟩ := (hP.fiber_pres (hθ.obj h1)).hom_wf hα
    have hM1wf := (hP.fiber_pres (hθ.obj h1)).obj_wf hm1
    have hM2wf := (hP.fiber_pres (hθ.obj h1)).obj_wf hm2
    have hty1 := Judge.eqTy_substTy_comp (hG.obj_wf h1) hθ.wf hP.wfTy
    have hty2 := Judge.eqTy_substTy_comp (hG.obj_wf h2) hθ.wf hP.wfTy
    have hm1_eq := Judge.eqTm_map_substTy hθ.wf hP.wfTy hδwf hM1wf
    have hm2_eq := Judge.eqTm_map_substTy hθ.wf hP.wfTy hδwf hM2wf
    have hme_eq := Judge.eqTmEq_mapEq_substTy hθ.wf hP.wfTy hδwf hαwf
    have hM1_2 : WfTm .empty (.map Γ (.substTy Δ A θ) δ M₁) (.substTy Δ A (.comp Γ σ₂ θ)) :=
      .wfTm_conv (.wfTm_map (.wfTy_substTy hθ.wf hP.wfTy) hδwf
        (.wfTm_conv hM1wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1)))
        (.eqCtx_refl .wfCtx_empty) hty2
    have hM2_2 : WfTm .empty (.map Γ (.substTy Δ A θ) δ M₂) (.substTy Δ A (.comp Γ σ₂ θ)) :=
      .wfTm_conv (.wfTm_map (.wfTy_substTy hθ.wf hP.wfTy) hδwf
        (.wfTm_conv hM2wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1)))
        (.eqCtx_refl .wfCtx_empty) hty2
    have hme_2 : WfTmEq .empty (.mapEq Γ (.substTy Δ A θ) δ M₁ M₂ α)
        (.map Γ (.substTy Δ A θ) δ M₁) (.map Γ (.substTy Δ A θ) δ M₂)
        (.substTy Δ A (.comp Γ σ₂ θ)) :=
      .wfTmEq_conv (.wfTmEq_mapEq (.wfTy_substTy hθ.wf hP.wfTy) hδwf
        (.wfTmEq_conv hαwf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1)
          (.eqTm_refl hM1wf) (.eqTm_refl hM2wf)))
        (.eqCtx_refl .wfCtx_empty) hty2
        (.eqTm_refl (.wfTm_map (.wfTy_substTy hθ.wf hP.wfTy) hδwf
          (.wfTm_conv hM1wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1))))
        (.eqTm_refl (.wfTm_map (.wfTy_substTy hθ.wf hP.wfTy) hδwf
          (.wfTm_conv hM2wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1))))
    exact (hP.fiber_pres (hθ.obj h2)).hom_resp hM1_2 hM2_2 hme_2
      (.eqTm_symm hm1_eq) (.eqTm_symm hm2_eq) (.eqTmEq_symm hme_eq)
      (hP.map_hom (hθ.hom hδ) hα)

/-- `substTyFam` respects `Δ₁ ≡ Δ₂` and `θ₁ ≡ θ₂` on the nose (no `RedSub` needed!). -/
theorem substTyFam_eq_of_eq {Γ Δ₁ Δ₂ : RawCtx} {G : CtxPres} {P : TyFamPres} {θ₁ θ₂ : RawSub}
    (hG : PresentedByCtx Γ G) (hΔ : EqCtx Δ₁ Δ₂) (hθ : EqSub Γ θ₁ θ₂ Δ₁) :
    substTyFam G Γ Δ₁ P θ₁ = substTyFam G Γ Δ₂ P θ₂ := by
  ext σ M
  · constructor
    · rintro ⟨hσ, τ, hτ, hM⟩
      exact ⟨hσ, τ, .eqSub_conv (.eqSub_trans hτ (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx)
        (.eqSub_refl (hG.obj_wf hσ)) hθ)) (.eqCtx_refl .wfCtx_empty) hΔ, hM⟩
    · rintro ⟨hσ, τ, hτ, hM⟩
      exact ⟨hσ, τ, .eqSub_trans (.eqSub_conv hτ (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
        (.eqSub_symm (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl (hG.obj_wf hσ)) hθ)), hM⟩
  · constructor
    · rintro ⟨hσ, τ, hτ, hα⟩
      exact ⟨hσ, τ, .eqSub_conv (.eqSub_trans hτ (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx)
        (.eqSub_refl (hG.obj_wf hσ)) hθ)) (.eqCtx_refl .wfCtx_empty) hΔ, hα⟩
    · rintro ⟨hσ, τ, hτ, hα⟩
      exact ⟨hσ, τ, .eqSub_trans (.eqSub_conv hτ (.eqCtx_refl .wfCtx_empty) (.eqCtx_symm hΔ))
        (.eqSub_symm (.eqSub_comp_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl (hG.obj_wf hσ)) hθ)), hα⟩

/-- `substTyFam G Γ Γ P (id Γ) = P` on the nose. -/
theorem substTyFam_id {Γ : RawCtx} {G : CtxPres} {A : RawTy} {P : TyFamPres}
    (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P) :
    substTyFam G Γ Γ P (.id Γ) = P := by
  ext σ M
  · constructor
    · rintro ⟨hσ, τ, hτ, hM⟩
      have hτG : G.obj τ := presentedByTyFamily_obj_ctx hP hM
      rwa [← hP.fiber_resp hτG hσ (.eqSub_trans hτ (.eqSub_comp_id (hG.obj_wf hσ)))]
    · intro hM
      have hσ : G.obj σ := presentedByTyFamily_obj_ctx hP hM
      exact ⟨hσ, σ, .eqSub_symm (.eqSub_comp_id (hG.obj_wf hσ)), hM⟩
  · constructor
    · rintro ⟨hσ, τ, hτ, hα⟩
      have hτG : G.obj τ := presentedByTyFamily_hom_ctx hP hα
      rwa [← hP.fiber_resp hτG hσ (.eqSub_trans hτ (.eqSub_comp_id (hG.obj_wf hσ)))]
    · intro hα
      have hσ : G.obj σ := presentedByTyFamily_hom_ctx hP hα
      exact ⟨hσ, σ, .eqSub_symm (.eqSub_comp_id (hG.obj_wf hσ)), hα⟩

/-- Composition of reducible substitutions is reducible. -/
theorem redSub_comp {Γ Δ Ξ : RawCtx} {G D X : CtxPres} {θ₁ θ₂ : RawSub}
    (hG : PresentedByCtx Γ G) (hX : PresentedByCtx Ξ X)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : RedSub Δ Ξ D X θ₂) :
    RedSub Γ Ξ G X (.comp Δ θ₁ θ₂) where
  wf := .wfSub_comp hθ₁.wf hθ₂.wf
  obj {σ} hσ :=
    hX.obj_resp (.wfSub_comp (hG.obj_wf hσ) (.wfSub_comp hθ₁.wf hθ₂.wf))
      (.eqSub_comp_assoc (hG.obj_wf hσ) hθ₁.wf hθ₂.wf) (hθ₂.obj (hθ₁.obj hσ))
  hom {σ₁ σ₂ δ} hδ := by
    obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hstep := hθ₂.hom (hθ₁.hom hδ)
    have ha1 := Judge.eqSub_comp_assoc (hG.obj_wf h1) hθ₁.wf hθ₂.wf
    have ha2 := Judge.eqSub_comp_assoc (hG.obj_wf h2) hθ₁.wf hθ₂.wf
    have heq := Judge.eqSubEq_trans
      (.eqSubEq_compEq_assoc hδwf (.wfSubEq_refl hθ₁.wf) (.wfSubEq_refl hθ₂.wf))
      (.eqSubEq_conv (.eqSubEq_compEq_cong (.eqCtx_refl hG.wfCtx) (.eqSubEq_refl hδwf)
          (.eqSubEq_compEq_refl hθ₁.wf hθ₂.wf))
        (.eqCtx_refl .wfCtx_empty) (.eqCtx_refl hX.wfCtx) (.eqSub_symm ha1) (.eqSub_symm ha2))
    exact hX.hom_resp (.wfSub_comp (hG.obj_wf h1) (.wfSub_comp hθ₁.wf hθ₂.wf))
      (.wfSub_comp (hG.obj_wf h2) (.wfSub_comp hθ₁.wf hθ₂.wf))
      (.wfSubEq_compEq hδwf (.wfSubEq_refl (.wfSub_comp hθ₁.wf hθ₂.wf)))
      ha1 ha2 heq hstep

/-- `substTyFam G Γ Δ (substTyFam D Δ Ξ P θ₂) θ₁ = substTyFam G Γ Ξ P (comp Δ θ₁ θ₂)`. -/
theorem substTyFam_comp {Γ Δ Ξ : RawCtx} {G D : CtxPres} {P : TyFamPres}
    {θ₁ θ₂ : RawSub} (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hθ₁ : RedSub Γ Δ G D θ₁) (hθ₂ : WfSub Δ θ₂ Ξ) :
    substTyFam G Γ Δ (substTyFam D Δ Ξ P θ₂) θ₁ =
      substTyFam G Γ Ξ P (.comp Δ θ₁ θ₂) := by
  ext σ M
  · constructor
    · rintro ⟨hσ, τ, hτ, _, υ, hυ, hM⟩
      have heq : EqSub .empty υ (.comp Γ σ (.comp Δ θ₁ θ₂)) Ξ :=
        .eqSub_trans hυ (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hD.wfCtx) hτ
          (.eqSub_refl hθ₂)) (.eqSub_comp_assoc (hG.obj_wf hσ) hθ₁.wf hθ₂))
      exact ⟨hσ, υ, heq, hM⟩
    · rintro ⟨hσ, υ, hυ, hM⟩
      refine ⟨hσ, .comp Γ σ θ₁, .eqSub_refl (hD.obj_wf (hθ₁.obj hσ)), hθ₁.obj hσ, υ, ?_, hM⟩
      exact .eqSub_trans hυ (.eqSub_symm (.eqSub_comp_assoc (hG.obj_wf hσ) hθ₁.wf hθ₂))
  · constructor
    · rintro ⟨hσ, τ, hτ, _, υ, hυ, hα⟩
      have heq : EqSub .empty υ (.comp Γ σ (.comp Δ θ₁ θ₂)) Ξ :=
        .eqSub_trans hυ (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hD.wfCtx) hτ
          (.eqSub_refl hθ₂)) (.eqSub_comp_assoc (hG.obj_wf hσ) hθ₁.wf hθ₂))
      exact ⟨hσ, υ, heq, hα⟩
    · rintro ⟨hσ, υ, hυ, hα⟩
      refine ⟨hσ, .comp Γ σ θ₁, .eqSub_refl (hD.obj_wf (hθ₁.obj hσ)), hθ₁.obj hσ, υ, ?_, hα⟩
      exact .eqSub_trans hυ (.eqSub_symm (.eqSub_comp_assoc (hG.obj_wf hσ) hθ₁.wf hθ₂))

/-! ### Constant Type Families: `Bool`, `Unit`, `U` -/

/-- Discrete presented groupoid `𝔹` for `Bool` (`main.tex:1160-1164`). -/
@[expose]
def boolPres : TyPres where
  obj M := WfTm .empty M .bool ∧ (EqTm .empty M .true .bool ∨ EqTm .empty M .false .bool)
  hom M₁ M₂ α := WfTm .empty M₁ .bool ∧ WfTm .empty M₂ .bool ∧
    (EqTm .empty M₁ .true .bool ∨ EqTm .empty M₁ .false .bool) ∧
    WfTmEq .empty α M₁ M₂ .bool ∧ EqTm .empty M₁ M₂ .bool ∧
    EqTmEq .empty α (.refl M₁) M₁ M₂ .bool

/-- `boolPres` is presented by `.bool`. -/
theorem presentedByTy_bool : PresentedByTy .bool boolPres where
  wfTy := .wfTy_bool .wfCtx_empty
  obj_wf h := h.1
  obj_resp hwf heq h :=
    ⟨hwf, h.2.imp (fun ht ↦ .eqTm_trans (.eqTm_symm heq) ht)
      (fun hf ↦ .eqTm_trans (.eqTm_symm heq) hf)⟩
  hom_wf h :=
    ⟨⟨h.1, h.2.2.1⟩,
      ⟨h.2.1, h.2.2.1.imp (fun ht ↦ .eqTm_trans (.eqTm_symm h.2.2.2.2.1) ht)
        (fun hf ↦ .eqTm_trans (.eqTm_symm h.2.2.2.2.1) hf)⟩,
      h.2.2.2.1⟩
  hom_resp h1 h2 hα e1 e2 eα h :=
    ⟨h1, h2,
      h.2.2.1.imp (fun ht ↦ .eqTm_trans (.eqTm_symm e1) ht)
        (fun hf ↦ .eqTm_trans (.eqTm_symm e1) hf),
      hα, .eqTm_trans (.eqTm_symm e1) (.eqTm_trans h.2.2.2.2.1 e2),
      .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm eα)
          (.eqTmEq_trans h.2.2.2.2.2
            (.eqTmEq_conv (.eqTmEq_refl_cong e1) (.eqCtx_refl .wfCtx_empty)
              (.eqTy_refl (.wfTy_bool .wfCtx_empty)) (.eqTm_refl h.1)
              (.eqTm_trans (.eqTm_symm e1) h.2.2.2.2.1))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_bool .wfCtx_empty)) e1 e2⟩
  hom_refl h := ⟨h.1, h.1, h.2, .wfTmEq_refl h.1, .eqTm_refl h.1, .eqTmEq_refl (.wfTmEq_refl h.1)⟩
  hom_symm h :=
    have h2 : EqTm .empty _ .true .bool ∨ EqTm .empty _ .false .bool :=
      h.2.2.1.imp (fun ht ↦ .eqTm_trans (.eqTm_symm h.2.2.2.2.1) ht)
        (fun hf ↦ .eqTm_trans (.eqTm_symm h.2.2.2.2.1) hf)
    have hsym : EqTmEq .empty (.symm _) (.refl _) _ _ .bool :=
      .eqTmEq_trans (.eqTmEq_symm_cong h.2.2.2.2.2)
        (.eqTmEq_trans (.eqTmEq_conv (eqTmEq_symm_refl h.1) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_bool .wfCtx_empty)) h.2.2.2.2.1 (.eqTm_refl h.1))
          (.eqTmEq_conv (.eqTmEq_refl_cong h.2.2.2.2.1) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl (.wfTy_bool .wfCtx_empty)) h.2.2.2.2.1 (.eqTm_symm h.2.2.2.2.1)))
    ⟨h.2.1, h.1, h2, .wfTmEq_symm h.2.2.2.1, .eqTm_symm h.2.2.2.2.1, hsym⟩
  hom_trans h1 h2 :=
    have htr : EqTmEq .empty (.trans _ _ _) (.refl _) _ _ .bool :=
      .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_symm h1.2.2.2.2.1) h1.2.2.2.2.2
          (.eqTmEq_trans h2.2.2.2.2.2 (.eqTmEq_conv (.eqTmEq_refl_cong (.eqTm_symm h1.2.2.2.2.1))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_bool .wfCtx_empty))
            (.eqTm_refl h1.2.1) (.eqTm_trans h1.2.2.2.2.1 h2.2.2.2.2.1))))
        (.eqTmEq_conv (.eqTmEq_id_trans (.wfTmEq_refl h1.1)) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl (.wfTy_bool .wfCtx_empty)) (.eqTm_refl h1.1)
          (.eqTm_trans h1.2.2.2.2.1 h2.2.2.2.2.1))
    ⟨h1.1, h2.2.1, h1.2.2.1, .wfTmEq_trans h1.2.2.2.1 h2.2.2.2.1,
      .eqTm_trans h1.2.2.2.2.1 h2.2.2.2.2.1, htr⟩

/-- Constant presented type family `const(𝔹)` for `Bool`. -/
@[expose]
def boolFam (G : CtxPres) : TyFamPres :=
  (TyFamPres.mk (fun _ ↦ boolPres)).restrict G

/-- `boolFam G` is presented by `.bool`. -/
theorem presentedByTyFamily_bool {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    PresentedByTyFamily Γ G .bool (boolFam G) := by
  have hb : WfTy Γ .bool := .wfTy_bool hG.wfCtx
  refine ⟨hb, (TyFamPres.restrict_restrict G _).symm, fun {θ} hθ ↦ ?_, fun {θ₁ θ₂} h1 h2 _ ↦ ?_,
    fun {θ₁ θ₂ δ M} hδ hM ↦ ?_, fun {θ₁ θ₂ δ M₁ M₂ α} hδ hα ↦ ?_⟩
  · have heq : (boolFam G).fiber θ = boolPres := by
      ext M <;> simp [boolFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hθ]
    rw [heq]
    exact presentedByTy_of_eqTy presentedByTy_bool (.wfTy_substTy (hG.obj_wf hθ) hb)
      (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf hθ)))
  · ext M <;> simp [boolFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, h1, h2]
  · obtain ⟨_, h2, hδwf⟩ := hG.hom_wf hδ
    have hm := Judge.eqTm_map_bool hδwf hM.2.1
    exact ⟨h2, presentedByTy_bool.obj_resp (.wfTm_conv (.wfTm_map hb hδwf
        (.wfTm_conv hM.2.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf (hG.hom_wf hδ).1)))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst (hG.obj_wf h2)))
      (.eqTm_symm hm) hM.2⟩
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    obtain ⟨hm1, hm2, hαwf⟩ := presentedByTy_bool.hom_wf hα.2
    have hme := Judge.eqTmEq_mapEq_bool hδwf hαwf
    have hm1e := Judge.eqTm_map_bool hδwf hm1.1
    have hm2e := Judge.eqTm_map_bool hδwf hm2.1
    exact ⟨h2, presentedByTy_bool.hom_resp
      (.wfTm_conv (.wfTm_map hb hδwf (.wfTm_conv hm1.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf h1)))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst (hG.obj_wf h2)))
      (.wfTm_conv (.wfTm_map hb hδwf (.wfTm_conv hm2.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf h1)))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst (hG.obj_wf h2)))
      (.wfTmEq_conv (.wfTmEq_mapEq hb hδwf (.wfTmEq_conv hαwf (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf h1))) (.eqTm_refl hm1.1) (.eqTm_refl hm2.1)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_bool_subst (hG.obj_wf h2))
        (.eqTm_refl (.wfTm_map hb hδwf (.wfTm_conv hm1.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf h1))))))
        (.eqTm_refl (.wfTm_map hb hδwf (.wfTm_conv hm2.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_bool_subst (hG.obj_wf h1)))))))
      (.eqTm_symm hm1e) (.eqTm_symm hm2e) (.eqTmEq_symm hme) hα.2⟩

/-- `substTyFam G Γ Δ (boolFam D) θ = boolFam G` for reducible `θ`. -/
theorem substTyFam_bool {Γ Δ : RawCtx} {G D : CtxPres} {θ : RawSub}
    (hD : PresentedByCtx Δ D) (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (boolFam D) θ = boolFam G := by
  ext σ M
  · constructor
    · rintro ⟨hσ, _, _, _, hM⟩; exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf (hθ.obj hσ)), hθ.obj hσ, hM⟩
  · constructor
    · rintro ⟨hσ, _, _, _, hα⟩; exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf (hθ.obj hσ)), hθ.obj hσ, hα⟩

/-- Presented groupoid `𝟙` for `Unit`. -/
@[expose]
def unitPres : TyPres where
  obj M := WfTm .empty M .unit
  hom M₁ M₂ α := WfTm .empty M₁ .unit ∧ WfTm .empty M₂ .unit ∧ WfTmEq .empty α M₁ M₂ .unit

/-- `unitPres` is presented by `.unit`. -/
theorem presentedByTy_unit : PresentedByTy .unit unitPres where
  wfTy := .wfTy_unit .wfCtx_empty
  obj_wf h := h
  obj_resp hwf _ _ := hwf
  hom_wf h := h
  hom_resp h1 h2 hα _ _ _ _ := ⟨h1, h2, hα⟩
  hom_refl h := ⟨h, h, .wfTmEq_refl h⟩
  hom_symm h := ⟨h.2.1, h.1, .wfTmEq_symm h.2.2⟩
  hom_trans h1 h2 := ⟨h1.1, h2.2.1, .wfTmEq_trans h1.2.2 h2.2.2⟩

/-- Constant presented type family `const(𝟙)` for `Unit`. -/
@[expose]
def unitFam (G : CtxPres) : TyFamPres :=
  (TyFamPres.mk (fun _ ↦ unitPres)).restrict G

/-- `unitFam G` is presented by `.unit`. -/
theorem presentedByTyFamily_unit {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    PresentedByTyFamily Γ G .unit (unitFam G) := by
  have hu : WfTy Γ .unit := .wfTy_unit hG.wfCtx
  refine ⟨hu, (TyFamPres.restrict_restrict G _).symm, fun {θ} hθ ↦ ?_, fun {θ₁ θ₂} h1 h2 _ ↦ ?_,
    fun {θ₁ θ₂ δ M} hδ hM ↦ ?_, fun {θ₁ θ₂ δ M₁ M₂ α} hδ hα ↦ ?_⟩
  · have heq : (unitFam G).fiber θ = unitPres := by
      ext M <;> simp [unitFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hθ]
    rw [heq]
    exact presentedByTy_of_eqTy presentedByTy_unit (.wfTy_substTy (hG.obj_wf hθ) hu)
      (.eqTy_symm (.eqTy_unit_subst (hG.obj_wf hθ)))
  · ext M <;> simp [unitFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, h1, h2]
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    exact ⟨h2, .wfTm_conv (.wfTm_map hu hδwf (.wfTm_conv hM.2 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_symm (.eqTy_unit_subst (hG.obj_wf h1)))))
      (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst (hG.obj_wf h2))⟩
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    obtain ⟨hm1, hm2, hαwf⟩ := hα.2
    have hm1' := Judge.wfTm_map hu hδwf (.wfTm_conv hm1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_symm (.eqTy_unit_subst (hG.obj_wf h1))))
    have hm2' := Judge.wfTm_map hu hδwf (.wfTm_conv hm2 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_symm (.eqTy_unit_subst (hG.obj_wf h1))))
    exact ⟨h2, .wfTm_conv hm1' (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst (hG.obj_wf h2)),
      .wfTm_conv hm2' (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst (hG.obj_wf h2)),
      .wfTmEq_conv (.wfTmEq_mapEq hu hδwf (.wfTmEq_conv hαwf (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_unit_subst (hG.obj_wf h1))) (.eqTm_refl hm1) (.eqTm_refl hm2)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_unit_subst (hG.obj_wf h2))
        (.eqTm_refl hm1') (.eqTm_refl hm2')⟩

/-- `substTyFam G Γ Δ (unitFam D) θ = unitFam G` for reducible `θ`. -/
theorem substTyFam_unit {Γ Δ : RawCtx} {G D : CtxPres} {θ : RawSub}
    (hD : PresentedByCtx Δ D) (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (unitFam D) θ = unitFam G := by
  ext σ M
  · constructor
    · rintro ⟨hσ, _, _, _, hM⟩; exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf (hθ.obj hσ)), hθ.obj hσ, hM⟩
  · constructor
    · rintro ⟨hσ, _, _, _, hα⟩; exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf (hθ.obj hσ)), hθ.obj hσ, hα⟩

/-! ### Univalent Universe `U` and Decoding `El c` -/

/-- Presented type groupoid for `El c` at a closed code `c : U`. -/
@[expose]
def elPresObj (c : RawTm) : TyPres where
  obj M := (EqTm .empty c .boolCode .univ ∧ boolPres.obj M) ∨
    (EqTm .empty c .unitCode .univ ∧ unitPres.obj M)
  hom M₁ M₂ α := (EqTm .empty c .boolCode .univ ∧ boolPres.hom M₁ M₂ α) ∨
    (EqTm .empty c .unitCode .univ ∧ unitPres.hom M₁ M₂ α)

/-- `elPresObj .boolCode = boolPres` (using consistency `twoDim_boolCode_ne_unitCode`). -/
theorem elPresObj_boolCode : elPresObj .boolCode = boolPres := by
  ext M
  · constructor
    · rintro (⟨_, h⟩ | ⟨hc, _⟩)
      · exact h
      · exact (twoDim_boolCode_ne_unitCode hc).elim
    · intro h; exact Or.inl ⟨.eqTm_refl (.wfTm_boolCode .wfCtx_empty), h⟩
  · constructor
    · rintro (⟨_, h⟩ | ⟨hc, _⟩)
      · exact h
      · exact (twoDim_boolCode_ne_unitCode hc).elim
    · intro h; exact Or.inl ⟨.eqTm_refl (.wfTm_boolCode .wfCtx_empty), h⟩

/-- `elPresObj .unitCode = unitPres` (using consistency `twoDim_boolCode_ne_unitCode`). -/
theorem elPresObj_unitCode : elPresObj .unitCode = unitPres := by
  ext M
  · constructor
    · rintro (⟨hc, _⟩ | ⟨_, h⟩)
      · exact (twoDim_boolCode_ne_unitCode (.eqTm_symm hc)).elim
      · exact h
    · intro h; exact Or.inr ⟨.eqTm_refl (.wfTm_unitCode .wfCtx_empty), h⟩
  · constructor
    · rintro (⟨hc, _⟩ | ⟨_, h⟩)
      · exact (twoDim_boolCode_ne_unitCode (.eqTm_symm hc)).elim
      · exact h
    · intro h; exact Or.inr ⟨.eqTm_refl (.wfTm_unitCode .wfCtx_empty), h⟩

/-- `elPresObj` respects `EqTm .empty c₁ c₂ .univ`. -/
theorem elPresObj_eq_of_eqTm {c₁ c₂ : RawTm} (hc : EqTm .empty c₁ c₂ .univ) :
    elPresObj c₁ = elPresObj c₂ := by
  ext M
  · constructor
    · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
      · exact Or.inl ⟨.eqTm_trans (.eqTm_symm hc) h, hm⟩
      · exact Or.inr ⟨.eqTm_trans (.eqTm_symm hc) h, hm⟩
    · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
      · exact Or.inl ⟨.eqTm_trans hc h, hm⟩
      · exact Or.inr ⟨.eqTm_trans hc h, hm⟩
  · constructor
    · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
      · exact Or.inl ⟨.eqTm_trans (.eqTm_symm hc) h, hm⟩
      · exact Or.inr ⟨.eqTm_trans (.eqTm_symm hc) h, hm⟩
    · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
      · exact Or.inl ⟨.eqTm_trans hc h, hm⟩
      · exact Or.inr ⟨.eqTm_trans hc h, hm⟩

/-- `elPresObj c` is presented by `.el c` whenever `c ≡ boolCode ∨ c ≡ unitCode`. -/
theorem presentedByTy_elPresObj {c : RawTm} (hc : WfTm .empty c .univ)
    (hcode : EqTm .empty c .boolCode .univ ∨ EqTm .empty c .unitCode .univ) :
    PresentedByTy (.el c) (elPresObj c) := by
  rcases hcode with hb | hu
  · rw [elPresObj_eq_of_eqTm hb, elPresObj_boolCode]
    exact presentedByTy_of_eqTy presentedByTy_bool (.wfTy_el hc)
      (.eqTy_symm (.eqTy_trans (.eqTy_el_cong hb) (.eqTy_el_boolCode .wfCtx_empty)))
  · rw [elPresObj_eq_of_eqTm hu, elPresObj_unitCode]
    exact presentedByTy_of_eqTy presentedByTy_unit (.wfTy_el hc)
      (.eqTy_symm (.eqTy_trans (.eqTy_el_cong hu) (.eqTy_el_unitCode .wfCtx_empty)))

/-- Presented groupoid for the univalent universe `U`. -/
@[expose]
def univPres : TyPres where
  obj c := WfTm .empty c .univ ∧ (EqTm .empty c .boolCode .univ ∨ EqTm .empty c .unitCode .univ)
  hom c₁ c₂ α :=
    WfTm .empty c₁ .univ ∧ (EqTm .empty c₁ .boolCode .univ ∨ EqTm .empty c₁ .unitCode .univ) ∧
    WfTm .empty c₂ .univ ∧ (EqTm .empty c₂ .boolCode .univ ∨ EqTm .empty c₂ .unitCode .univ) ∧
    WfTmEq .empty α c₁ c₂ .univ ∧
    (∀ M, (elPresObj c₁).obj M → (elPresObj c₂).obj (coeU .empty c₁ c₂ α M)) ∧
    (∀ M₁ M₂ β, (elPresObj c₁).hom M₁ M₂ β →
      (elPresObj c₂).hom (coeU .empty c₁ c₂ α M₁) (coeU .empty c₁ c₂ α M₂)
        (coeUEq .empty c₁ c₂ α M₁ M₂ β)) ∧
    (∀ N, (elPresObj c₂).obj N → (elPresObj c₁).obj (coeU .empty c₂ c₁ (.symm α) N)) ∧
    (∀ N₁ N₂ γ, (elPresObj c₂).hom N₁ N₂ γ →
      (elPresObj c₁).hom (coeU .empty c₂ c₁ (.symm α) N₁) (coeU .empty c₂ c₁ (.symm α) N₂)
        (coeUEq .empty c₂ c₁ (.symm α) N₁ N₂ γ))

/-- `univPres` is presented by `.univ`. -/
theorem presentedByTy_univ : PresentedByTy .univ univPres := by
  refine ⟨.wfTy_univ .wfCtx_empty, fun h ↦ h.1, fun hwf heq h ↦
    ⟨hwf, h.2.imp (fun hb ↦ .eqTm_trans (.eqTm_symm heq) hb)
      (fun hu ↦ .eqTm_trans (.eqTm_symm heq) hu)⟩,
    fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩,
    fun {c₁ c₁' c₂ c₂' α₁ α₂} h1' h2' hα2 e1 e2 eα h ↦ ?_,
    fun {c} hc ↦ ?_, fun {c₁ c₂ α} h ↦ ?_, fun {c₁ c₂ c₃ α₁ α₂} h1 h2 ↦ ?_⟩
  · obtain ⟨h1, hc1, h2, hc2, hα1, hfO, hfH, hbO, hbH⟩ := h
    have hc1' : EqTm .empty c₁' .boolCode .univ ∨ EqTm .empty c₁' .unitCode .univ :=
      hc1.imp (fun hb ↦ .eqTm_trans (.eqTm_symm e1) hb) (fun hu ↦ .eqTm_trans (.eqTm_symm e1) hu)
    have hc2' : EqTm .empty c₂' .boolCode .univ ∨ EqTm .empty c₂' .unitCode .univ :=
      hc2.imp (fun hb ↦ .eqTm_trans (.eqTm_symm e2) hb) (fun hu ↦ .eqTm_trans (.eqTm_symm e2) hu)
    have hp1 := presentedByTy_elPresObj h1 hc1
    have hp2 := presentedByTy_elPresObj h2 hc2
    have hp1' := presentedByTy_elPresObj h1' hc1'
    have hp2' := presentedByTy_elPresObj h2' hc2'
    have hel1 := elPresObj_eq_of_eqTm e1
    have hel2 := elPresObj_eq_of_eqTm e2
    refine ⟨h1', hc1', h2', hc2', hα2, fun M hM ↦ ?_, fun M₁ M₂ β hβ ↦ ?_,
      fun N hN ↦ ?_, fun N₁ N₂ γ hγ ↦ ?_⟩
    · rw [← hel1] at hM; rw [← hel2]
      have hMwf := hp1.obj_wf hM
      have hMwf' := hp1'.obj_wf (hel1 ▸ hM)
      exact hp2.obj_resp (.wfTm_conv (wfTm_coeU .wfCtx_empty h1' h2' hα2 hMwf')
        (.eqCtx_refl .wfCtx_empty) (.eqTy_el_cong (.eqTm_symm e2)))
        (eqTm_coeU_cong .wfCtx_empty h1 h2 e1 e2 eα (.eqTm_refl hMwf)) (hfO M hM)
    · rw [← hel1] at hβ; rw [← hel2]
      obtain ⟨hm1, hm2, hβwf⟩ := hp1.hom_wf hβ
      have hM1wf := hp1.obj_wf hm1; have hM2wf := hp1.obj_wf hm2
      have hM1wf' := hp1'.obj_wf (hel1 ▸ hm1); have hM2wf' := hp1'.obj_wf (hel1 ▸ hm2)
      have hβwf' := (hp1'.hom_wf (hel1 ▸ hβ)).2.2
      exact hp2.hom_resp
        (.wfTm_conv (wfTm_coeU .wfCtx_empty h1' h2' hα2 hM1wf') (.eqCtx_refl .wfCtx_empty)
          (.eqTy_el_cong (.eqTm_symm e2)))
        (.wfTm_conv (wfTm_coeU .wfCtx_empty h1' h2' hα2 hM2wf') (.eqCtx_refl .wfCtx_empty)
          (.eqTy_el_cong (.eqTm_symm e2)))
        (.wfTmEq_conv (wfTmEq_coeUEq .wfCtx_empty h1' h2' hα2 hM1wf' hM2wf' hβwf')
          (.eqCtx_refl .wfCtx_empty) (.eqTy_el_cong (.eqTm_symm e2))
          (.eqTm_refl (wfTm_coeU .wfCtx_empty h1' h2' hα2 hM1wf'))
          (.eqTm_refl (wfTm_coeU .wfCtx_empty h1' h2' hα2 hM2wf')))
        (eqTm_coeU_cong .wfCtx_empty h1 h2 e1 e2 eα (.eqTm_refl hM1wf))
        (eqTm_coeU_cong .wfCtx_empty h1 h2 e1 e2 eα (.eqTm_refl hM2wf))
        (eqTmEq_coeUEq_cong .wfCtx_empty h1 h2 hM1wf hM2wf hα1 e1 e2 eα
          (.eqTm_refl hM1wf) (.eqTm_refl hM2wf) (.eqTmEq_refl hβwf))
        (hfH M₁ M₂ β hβ)
    · rw [← hel2] at hN; rw [← hel1]
      have hNwf := hp2.obj_wf hN
      have hNwf' := hp2'.obj_wf (hel2 ▸ hN)
      exact hp1.obj_resp (.wfTm_conv (wfTm_coeU .wfCtx_empty h2' h1' (.wfTmEq_symm hα2) hNwf')
        (.eqCtx_refl .wfCtx_empty) (.eqTy_el_cong (.eqTm_symm e1)))
        (eqTm_coeU_cong .wfCtx_empty h2 h1 e2 e1 (.eqTmEq_symm_cong eα) (.eqTm_refl hNwf))
        (hbO N hN)
    · rw [← hel2] at hγ; rw [← hel1]
      obtain ⟨hn1, hn2, hγwf⟩ := hp2.hom_wf hγ
      have hN1wf := hp2.obj_wf hn1; have hN2wf := hp2.obj_wf hn2
      have hN1wf' := hp2'.obj_wf (hel2 ▸ hn1); have hN2wf' := hp2'.obj_wf (hel2 ▸ hn2)
      have hγwf' := (hp2'.hom_wf (hel2 ▸ hγ)).2.2
      exact hp1.hom_resp
        (.wfTm_conv (wfTm_coeU .wfCtx_empty h2' h1' (.wfTmEq_symm hα2) hN1wf')
          (.eqCtx_refl .wfCtx_empty) (.eqTy_el_cong (.eqTm_symm e1)))
        (.wfTm_conv (wfTm_coeU .wfCtx_empty h2' h1' (.wfTmEq_symm hα2) hN2wf')
          (.eqCtx_refl .wfCtx_empty) (.eqTy_el_cong (.eqTm_symm e1)))
        (.wfTmEq_conv (wfTmEq_coeUEq .wfCtx_empty h2' h1' (.wfTmEq_symm hα2) hN1wf' hN2wf' hγwf')
          (.eqCtx_refl .wfCtx_empty) (.eqTy_el_cong (.eqTm_symm e1))
          (.eqTm_refl (wfTm_coeU .wfCtx_empty h2' h1' (.wfTmEq_symm hα2) hN1wf'))
          (.eqTm_refl (wfTm_coeU .wfCtx_empty h2' h1' (.wfTmEq_symm hα2) hN2wf')))
        (eqTm_coeU_cong .wfCtx_empty h2 h1 e2 e1 (.eqTmEq_symm_cong eα) (.eqTm_refl hN1wf))
        (eqTm_coeU_cong .wfCtx_empty h2 h1 e2 e1 (.eqTmEq_symm_cong eα) (.eqTm_refl hN2wf))
        (eqTmEq_coeUEq_cong .wfCtx_empty h2 h1 hN1wf hN2wf (.wfTmEq_symm hα1) e2 e1
          (.eqTmEq_symm_cong eα) (.eqTm_refl hN1wf) (.eqTm_refl hN2wf) (.eqTmEq_refl hγwf))
        (hbH N₁ N₂ γ hγ)
  · have hp := presentedByTy_elPresObj hc.1 hc.2
    have hsr := eqTmEq_symm_refl hc.1
    refine ⟨hc.1, hc.2, hc.1, hc.2, .wfTmEq_refl hc.1,
      fun M hM ↦ hp.obj_resp (wfTm_coeU .wfCtx_empty hc.1 hc.1 (.wfTmEq_refl hc.1) (hp.obj_wf hM))
        (.eqTm_symm (eqTm_coeU_refl .wfCtx_empty hc.1 (hp.obj_wf hM))) hM,
      fun M₁ M₂ β hβ ↦ by
        obtain ⟨hm1, hm2, hβwf⟩ := hp.hom_wf hβ
        have h1 := hp.obj_wf hm1; have h2 := hp.obj_wf hm2
        exact hp.hom_resp
          (wfTm_coeU .wfCtx_empty hc.1 hc.1 (.wfTmEq_refl hc.1) h1)
          (wfTm_coeU .wfCtx_empty hc.1 hc.1 (.wfTmEq_refl hc.1) h2)
          (wfTmEq_coeUEq .wfCtx_empty hc.1 hc.1 (.wfTmEq_refl hc.1) h1 h2 hβwf)
          (.eqTm_symm (eqTm_coeU_refl .wfCtx_empty hc.1 h1))
          (.eqTm_symm (eqTm_coeU_refl .wfCtx_empty hc.1 h2))
          (.eqTmEq_symm (eqTmEq_coeUEq_refl_sub .wfCtx_empty hc.1 h1 h2 hβwf)) hβ,
      fun N hN ↦ by
        have hNwf := hp.obj_wf hN
        have heq := Judge.eqTm_trans (eqTm_coeU_cong .wfCtx_empty hc.1 hc.1 (.eqTm_refl hc.1)
          (.eqTm_refl hc.1) hsr (.eqTm_refl hNwf)) (eqTm_coeU_refl .wfCtx_empty hc.1 hNwf)
        exact hp.obj_resp (wfTm_coeU .wfCtx_empty hc.1 hc.1 (.wfTmEq_symm (.wfTmEq_refl hc.1)) hNwf)
          (.eqTm_symm heq) hN,
      fun N₁ N₂ γ hγ ↦ by
        obtain ⟨hn1, hn2, hγwf⟩ := hp.hom_wf hγ
        have h1 := hp.obj_wf hn1; have h2 := hp.obj_wf hn2
        have he1 := Judge.eqTm_trans (eqTm_coeU_cong .wfCtx_empty hc.1 hc.1 (.eqTm_refl hc.1)
          (.eqTm_refl hc.1) hsr (.eqTm_refl h1)) (eqTm_coeU_refl .wfCtx_empty hc.1 h1)
        have he2 := Judge.eqTm_trans (eqTm_coeU_cong .wfCtx_empty hc.1 hc.1 (.eqTm_refl hc.1)
          (.eqTm_refl hc.1) hsr (.eqTm_refl h2)) (eqTm_coeU_refl .wfCtx_empty hc.1 h2)
        have heγ := Judge.eqTmEq_trans
          (.eqTmEq_conv (eqTmEq_coeUEq_cong .wfCtx_empty hc.1 hc.1 h1 h2
              (.wfTmEq_symm (.wfTmEq_refl hc.1)) (.eqTm_refl hc.1) (.eqTm_refl hc.1) hsr
              (.eqTm_refl h1) (.eqTm_refl h2) (.eqTmEq_refl hγwf))
            (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el hc.1)) he1 he2)
          (eqTmEq_coeUEq_refl_sub .wfCtx_empty hc.1 h1 h2 hγwf)
        exact hp.hom_resp
          (wfTm_coeU .wfCtx_empty hc.1 hc.1 (.wfTmEq_symm (.wfTmEq_refl hc.1)) h1)
          (wfTm_coeU .wfCtx_empty hc.1 hc.1 (.wfTmEq_symm (.wfTmEq_refl hc.1)) h2)
          (wfTmEq_coeUEq .wfCtx_empty hc.1 hc.1 (.wfTmEq_symm (.wfTmEq_refl hc.1)) h1 h2 hγwf)
          (.eqTm_symm he1) (.eqTm_symm he2) (.eqTmEq_symm heγ) hγ⟩
  · obtain ⟨h1, hc1, h2, hc2, hα, hfO, hfH, hbO, hbH⟩ := h
    have hp1 := presentedByTy_elPresObj h1 hc1
    have hp2 := presentedByTy_elPresObj h2 hc2
    have hss := eqTmEq_symm_symm h1 h2 hα
    refine ⟨h2, hc2, h1, hc1, .wfTmEq_symm hα, hbO, hbH, fun M hM ↦ ?_, fun M₁ M₂ β hβ ↦ ?_⟩
    · have hMwf := hp1.obj_wf hM
      exact hp2.obj_resp (wfTm_coeU .wfCtx_empty h1 h2 (.wfTmEq_symm (.wfTmEq_symm hα)) hMwf)
        (.eqTm_symm (eqTm_coeU_cong .wfCtx_empty h1 h2 (.eqTm_refl h1) (.eqTm_refl h2) hss
          (.eqTm_refl hMwf)))
        (hfO M hM)
    · obtain ⟨hm1, hm2, hβwf⟩ := hp1.hom_wf hβ
      have hm1w := hp1.obj_wf hm1; have hm2w := hp1.obj_wf hm2
      exact hp2.hom_resp
        (wfTm_coeU .wfCtx_empty h1 h2 (.wfTmEq_symm (.wfTmEq_symm hα)) hm1w)
        (wfTm_coeU .wfCtx_empty h1 h2 (.wfTmEq_symm (.wfTmEq_symm hα)) hm2w)
        (wfTmEq_coeUEq .wfCtx_empty h1 h2 (.wfTmEq_symm (.wfTmEq_symm hα)) hm1w hm2w hβwf)
        (.eqTm_symm (eqTm_coeU_cong .wfCtx_empty h1 h2 (.eqTm_refl h1) (.eqTm_refl h2) hss
          (.eqTm_refl hm1w)))
        (.eqTm_symm (eqTm_coeU_cong .wfCtx_empty h1 h2 (.eqTm_refl h1) (.eqTm_refl h2) hss
          (.eqTm_refl hm2w)))
        (.eqTmEq_conv (.eqTmEq_symm (eqTmEq_coeUEq_cong .wfCtx_empty h1 h2 hm1w hm2w
            (.wfTmEq_symm (.wfTmEq_symm hα)) (.eqTm_refl h1) (.eqTm_refl h2) hss
            (.eqTm_refl hm1w) (.eqTm_refl hm2w) (.eqTmEq_refl hβwf)))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el h2))
          (eqTm_coeU_cong .wfCtx_empty h1 h2 (.eqTm_refl h1) (.eqTm_refl h2) hss (.eqTm_refl hm1w))
          (eqTm_coeU_cong .wfCtx_empty h1 h2 (.eqTm_refl h1) (.eqTm_refl h2) hss (.eqTm_refl hm2w)))
        (hfH M₁ M₂ β hβ)
  · obtain ⟨h1a, hc1, h2a, hc2, hα1, hfO1, hfH1, hbO1, hbH1⟩ := h1
    obtain ⟨_, _, h3a, hc3, hα2, hfO2, hfH2, hbO2, hbH2⟩ := h2
    have hp1 := presentedByTy_elPresObj h1a hc1
    have hp2 := presentedByTy_elPresObj h2a hc2
    have hp3 := presentedByTy_elPresObj h3a hc3
    have hst := eqTmEq_symm_trans h1a h2a h3a hα1 hα2
    refine ⟨h1a, hc1, h3a, hc3, .wfTmEq_trans hα1 hα2, fun M hM ↦ ?_, fun M₁ M₂ β hβ ↦ ?_,
      fun N hN ↦ ?_, fun N₁ N₂ γ hγ ↦ ?_⟩
    · have hMwf := hp1.obj_wf hM
      exact hp3.obj_resp (wfTm_coeU .wfCtx_empty h1a h3a (.wfTmEq_trans hα1 hα2) hMwf)
        (.eqTm_symm (eqTm_coeU_trans .wfCtx_empty h1a h2a h3a hα1 hα2 hMwf))
        (hfO2 _ (hfO1 M hM))
    · obtain ⟨hm1, hm2, hβwf⟩ := hp1.hom_wf hβ
      have hm1w := hp1.obj_wf hm1; have hm2w := hp1.obj_wf hm2
      exact hp3.hom_resp
        (wfTm_coeU .wfCtx_empty h1a h3a (.wfTmEq_trans hα1 hα2) hm1w)
        (wfTm_coeU .wfCtx_empty h1a h3a (.wfTmEq_trans hα1 hα2) hm2w)
        (wfTmEq_coeUEq .wfCtx_empty h1a h3a (.wfTmEq_trans hα1 hα2) hm1w hm2w hβwf)
        (.eqTm_symm (eqTm_coeU_trans .wfCtx_empty h1a h2a h3a hα1 hα2 hm1w))
        (.eqTm_symm (eqTm_coeU_trans .wfCtx_empty h1a h2a h3a hα1 hα2 hm2w))
        (.eqTmEq_conv (.eqTmEq_symm (eqTmEq_coeUEq_trans_sub .wfCtx_empty h1a h2a h3a hα1 hα2
            hm1w hm2w hβwf))
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el h3a))
          (eqTm_coeU_trans .wfCtx_empty h1a h2a h3a hα1 hα2 hm1w)
          (eqTm_coeU_trans .wfCtx_empty h1a h2a h3a hα1 hα2 hm2w))
        (hfH2 _ _ _ (hfH1 M₁ M₂ β hβ))
    · have hNwf := hp3.obj_wf hN
      have heq := Judge.eqTm_trans (eqTm_coeU_cong .wfCtx_empty h3a h1a (.eqTm_refl h3a)
          (.eqTm_refl h1a) hst (.eqTm_refl hNwf))
        (eqTm_coeU_trans .wfCtx_empty h3a h2a h1a (.wfTmEq_symm hα2) (.wfTmEq_symm hα1) hNwf)
      exact hp1.obj_resp
        (wfTm_coeU .wfCtx_empty h3a h1a (.wfTmEq_symm (.wfTmEq_trans hα1 hα2)) hNwf)
        (.eqTm_symm heq) (hbO1 _ (hbO2 N hN))
    · obtain ⟨hn1, hn2, hγwf⟩ := hp3.hom_wf hγ
      have hn1w := hp3.obj_wf hn1; have hn2w := hp3.obj_wf hn2
      have he1 := Judge.eqTm_trans (eqTm_coeU_cong .wfCtx_empty h3a h1a (.eqTm_refl h3a)
          (.eqTm_refl h1a) hst (.eqTm_refl hn1w))
        (eqTm_coeU_trans .wfCtx_empty h3a h2a h1a (.wfTmEq_symm hα2) (.wfTmEq_symm hα1) hn1w)
      have he2 := Judge.eqTm_trans (eqTm_coeU_cong .wfCtx_empty h3a h1a (.eqTm_refl h3a)
          (.eqTm_refl h1a) hst (.eqTm_refl hn2w))
        (eqTm_coeU_trans .wfCtx_empty h3a h2a h1a (.wfTmEq_symm hα2) (.wfTmEq_symm hα1) hn2w)
      have heγ := Judge.eqTmEq_trans
        (eqTmEq_coeUEq_cong .wfCtx_empty h3a h1a hn1w hn2w
          (.wfTmEq_symm (.wfTmEq_trans hα1 hα2)) (.eqTm_refl h3a) (.eqTm_refl h1a) hst
          (.eqTm_refl hn1w) (.eqTm_refl hn2w) (.eqTmEq_refl hγwf))
        (.eqTmEq_conv (eqTmEq_coeUEq_trans_sub .wfCtx_empty h3a h2a h1a (.wfTmEq_symm hα2)
            (.wfTmEq_symm hα1) hn1w hn2w hγwf)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el h1a))
          (.eqTm_symm (eqTm_coeU_cong .wfCtx_empty h3a h1a (.eqTm_refl h3a) (.eqTm_refl h1a)
            hst (.eqTm_refl hn1w)))
          (.eqTm_symm (eqTm_coeU_cong .wfCtx_empty h3a h1a (.eqTm_refl h3a) (.eqTm_refl h1a)
            hst (.eqTm_refl hn2w))))
      exact hp1.hom_resp
        (wfTm_coeU .wfCtx_empty h3a h1a (.wfTmEq_symm (.wfTmEq_trans hα1 hα2)) hn1w)
        (wfTm_coeU .wfCtx_empty h3a h1a (.wfTmEq_symm (.wfTmEq_trans hα1 hα2)) hn2w)
        (wfTmEq_coeUEq .wfCtx_empty h3a h1a (.wfTmEq_symm (.wfTmEq_trans hα1 hα2)) hn1w hn2w hγwf)
        (.eqTm_symm he1) (.eqTm_symm he2)
        (.eqTmEq_conv (.eqTmEq_symm heγ) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el h1a))
          he1 he2)
        (hbH1 _ _ _ (hbH2 N₁ N₂ γ hγ))

/-- Constant presented type family `const(U)` for `.univ`. -/
@[expose]
def univFam (G : CtxPres) : TyFamPres :=
  (TyFamPres.mk (fun _ ↦ univPres)).restrict G

/-- `univFam G` is presented by `.univ`. -/
theorem presentedByTyFamily_univ {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    PresentedByTyFamily Γ G .univ (univFam G) := by
  have hu : WfTy Γ .univ := .wfTy_univ hG.wfCtx
  refine ⟨hu, (TyFamPres.restrict_restrict G _).symm, fun {θ} hθ ↦ ?_, fun {θ₁ θ₂} h1 h2 _ ↦ ?_,
    fun {θ₁ θ₂ δ M} hδ hM ↦ ?_, fun {θ₁ θ₂ δ M₁ M₂ α} hδ hα ↦ ?_⟩
  · have heq : (univFam G).fiber θ = univPres := by
      ext M <;> simp [univFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hθ]
    rw [heq]
    exact presentedByTy_of_eqTy presentedByTy_univ (.wfTy_substTy (hG.obj_wf hθ) hu)
      (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf hθ)))
  · ext M <;> simp [univFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, h1, h2]
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hm := Judge.eqTm_map_univ hδwf hM.2.1
    exact ⟨h2, presentedByTy_univ.obj_resp (.wfTm_conv (.wfTm_map hu hδwf
        (.wfTm_conv hM.2.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf h1)))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h2)))
      (.eqTm_symm hm) hM.2⟩
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    obtain ⟨hm1, hm2, hαwf⟩ := presentedByTy_univ.hom_wf hα.2
    have hme := Judge.eqTmEq_mapEq_univ hδwf hαwf
    have hm1e := Judge.eqTm_map_univ hδwf hm1.1
    have hm2e := Judge.eqTm_map_univ hδwf hm2.1
    have hm1' := Judge.wfTm_map hu hδwf (.wfTm_conv hm1.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf h1))))
    have hm2' := Judge.wfTm_map hu hδwf (.wfTm_conv hm2.1 (.eqCtx_refl .wfCtx_empty)
      (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf h1))))
    exact ⟨h2, presentedByTy_univ.hom_resp
      (.wfTm_conv hm1' (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h2)))
      (.wfTm_conv hm2' (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h2)))
      (.wfTmEq_conv (.wfTmEq_mapEq hu hδwf (.wfTmEq_conv hαwf (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf h1))) (.eqTm_refl hm1.1) (.eqTm_refl hm2.1)))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h2))
        (.eqTm_refl hm1') (.eqTm_refl hm2'))
      (.eqTm_symm hm1e) (.eqTm_symm hm2e) (.eqTmEq_symm hme) hα.2⟩

/-- `substTyFam G Γ Δ (univFam D) θ = univFam G` for reducible `θ`. -/
theorem substTyFam_univ {Γ Δ : RawCtx} {G D : CtxPres} {θ : RawSub}
    (hD : PresentedByCtx Δ D) (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (univFam D) θ = univFam G := by
  ext σ M
  · constructor
    · rintro ⟨hσ, _, _, _, hM⟩; exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf (hθ.obj hσ)), hθ.obj hσ, hM⟩
  · constructor
    · rintro ⟨hσ, _, _, _, hα⟩; exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩
      exact ⟨hσ, .comp Γ σ θ, .eqSub_refl (hD.obj_wf (hθ.obj hσ)), hθ.obj hσ, hα⟩

/-- Presented type family `⟨El c⟩` over `G`. -/
@[expose]
def elFam (G : CtxPres) (Γ : RawCtx) (c : RawTm) : TyFamPres :=
  (TyFamPres.mk (fun σ ↦ elPresObj (.substTm Γ .univ c σ))).restrict G

/-- Fiber object membership of `elFam G Γ c`. -/
theorem elFam_fiber_obj (G : CtxPres) (Γ : RawCtx) (c : RawTm) (σ : RawSub) (M : RawTm) :
    ((elFam G Γ c).fiber σ).obj M ↔ G.obj σ ∧ (elPresObj (.substTm Γ .univ c σ)).obj M :=
  Iff.rfl

/-- Fiber morphism membership of `elFam G Γ c`. -/
theorem elFam_fiber_hom (G : CtxPres) (Γ : RawCtx) (c : RawTm) (σ : RawSub)
    (M₁ M₂ : RawTm) (α : RawTmEq) :
    ((elFam G Γ c).fiber σ).hom M₁ M₂ α ↔
      G.obj σ ∧ (elPresObj (.substTm Γ .univ c σ)).hom M₁ M₂ α :=
  Iff.rfl

/-- `elFam G Γ c` is presented by `.el c` whenever `c` is a reducible term of `.univ`. -/
theorem presentedByTyFamily_el {Γ : RawCtx} {G : CtxPres} {c : RawTm}
    (hG : PresentedByCtx Γ G) (hc : RedTm Γ .univ G (univFam G) c) :
    PresentedByTyFamily Γ G (.el c) (elFam G Γ c) := by
  refine ⟨.wfTy_el hc.wf, (TyFamPres.restrict_restrict G _).symm, fun {σ} hσ ↦ ?_,
    fun {σ₁ σ₂} h1 h2 heq ↦ ?_, fun {σ₁ σ₂ δ M} hδ hM ↦ ?_,
    fun {σ₁ σ₂ δ M₁ M₂ α} hδ hα ↦ ?_⟩
  · have hcs := (hc.obj hσ).2
    have heq : (elFam G Γ c).fiber σ = elPresObj (.substTm Γ .univ c σ) := by
      ext M <;> simp [elFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hσ]
    rw [heq]
    exact presentedByTy_of_eqTy (presentedByTy_elPresObj hcs.1 hcs.2)
      (.wfTy_substTy (hG.obj_wf hσ) (.wfTy_el hc.wf))
      (.eqTy_symm (.eqTy_el_subst (hG.obj_wf hσ) hc.wf))
  · have hce : EqTm .empty (.substTm Γ .univ c σ₁) (.substTm Γ .univ c σ₂) .univ :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl (.wfTy_univ hG.wfCtx))
        heq (.eqTm_refl hc.wf)) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h1))
    ext M <;> simp [elFam_fiber_obj, elFam_fiber_hom, h1, h2, elPresObj_eq_of_eqTm hce]
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hresp := (hc.resp hδ).2
    have hcs1 := (hc.obj h1).2
    have hcs2 := (hc.obj h2).2
    have hmapU := Judge.eqTm_map_univ hδwf hcs1.1
    have hresp' : univPres.hom (.substTm Γ .univ c σ₁) (.substTm Γ .univ c σ₂)
        (.resp Γ .univ c δ) :=
      presentedByTy_univ.hom_resp hcs1.1 hcs2.1
        (.wfTmEq_conv (.wfTmEq_resp (.wfTy_univ hG.wfCtx) hc.wf hδwf)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h2))
          (.eqTm_conv hmapU (.eqCtx_refl .wfCtx_empty)
            (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf h2))))
          (.eqTm_refl (.wfTm_substTm (hG.obj_wf h2) (.wfTy_univ hG.wfCtx) hc.wf)))
        hmapU (.eqTm_refl hcs2.1)
        (.eqTmEq_refl (presentedByTy_univ.hom_wf hresp).2.2) hresp
    have hcoe := hresp'.2.2.2.2.2.1 M hM.2
    have hMwf := (presentedByTy_elPresObj hcs1.1 hcs1.2).obj_wf hM.2
    have hm_eq := Judge.eqTm_map_el hc.wf hδwf hMwf
    exact ⟨h2, (presentedByTy_elPresObj hcs2.1 hcs2.2).obj_resp
      (.wfTm_conv (.wfTm_map (.wfTy_el hc.wf) hδwf
          (.wfTm_conv hMwf (.eqCtx_refl .wfCtx_empty)
            (.eqTy_symm (.eqTy_el_subst (hG.obj_wf h1) hc.wf))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_el_subst (hG.obj_wf h2) hc.wf))
      (.eqTm_symm hm_eq) hcoe⟩
  · obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hresp := (hc.resp hδ).2
    have hcs1 := (hc.obj h1).2
    have hcs2 := (hc.obj h2).2
    have hp1 := presentedByTy_elPresObj hcs1.1 hcs1.2
    have hp2 := presentedByTy_elPresObj hcs2.1 hcs2.2
    obtain ⟨hm1, hm2, hαwf⟩ := hp1.hom_wf hα.2
    have hM1wf := hp1.obj_wf hm1; have hM2wf := hp1.obj_wf hm2
    have hmapU := Judge.eqTm_map_univ hδwf hcs1.1
    have hresp' : univPres.hom (.substTm Γ .univ c σ₁) (.substTm Γ .univ c σ₂)
        (.resp Γ .univ c δ) :=
      presentedByTy_univ.hom_resp hcs1.1 hcs2.1
        (.wfTmEq_conv (.wfTmEq_resp (.wfTy_univ hG.wfCtx) hc.wf hδwf)
          (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (hG.obj_wf h2))
          (.eqTm_conv hmapU (.eqCtx_refl .wfCtx_empty)
            (.eqTy_symm (.eqTy_univ_subst (hG.obj_wf h2))))
          (.eqTm_refl (.wfTm_substTm (hG.obj_wf h2) (.wfTy_univ hG.wfCtx) hc.wf)))
        hmapU (.eqTm_refl hcs2.1)
        (.eqTmEq_refl (presentedByTy_univ.hom_wf hresp).2.2) hresp
    have hcoe := hresp'.2.2.2.2.2.2.1 M₁ M₂ α hα.2
    have hm1e := Judge.eqTm_map_el hc.wf hδwf hM1wf
    have hm2e := Judge.eqTm_map_el hc.wf hδwf hM2wf
    have hme := Judge.eqTmEq_mapEq_el hc.wf hδwf hαwf
    have hty1 := Judge.eqTy_el_subst (hG.obj_wf h1) hc.wf
    have hty2 := Judge.eqTy_el_subst (hG.obj_wf h2) hc.wf
    have hm1' := Judge.wfTm_map (.wfTy_el hc.wf) hδwf
      (.wfTm_conv hM1wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1))
    have hm2' := Judge.wfTm_map (.wfTy_el hc.wf) hδwf
      (.wfTm_conv hM2wf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1))
    exact ⟨h2, hp2.hom_resp
      (.wfTm_conv hm1' (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTm_conv hm2' (.eqCtx_refl .wfCtx_empty) hty2)
      (.wfTmEq_conv (.wfTmEq_mapEq (.wfTy_el hc.wf) hδwf
        (.wfTmEq_conv hαwf (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hty1)
          (.eqTm_refl hM1wf) (.eqTm_refl hM2wf)))
        (.eqCtx_refl .wfCtx_empty) hty2 (.eqTm_refl hm1') (.eqTm_refl hm2'))
      (.eqTm_symm hm1e) (.eqTm_symm hm2e)
      (.eqTmEq_conv (.eqTmEq_symm hme) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_el hcs2.1))
        hm1e hm2e)
      hcoe⟩

/-- `elFam` respects `EqTm Γ c₁ c₂ .univ`. -/
theorem elFam_eq_of_eqTm {Γ : RawCtx} {G : CtxPres} {c₁ c₂ : RawTm}
    (hG : PresentedByCtx Γ G) (hc : EqTm Γ c₁ c₂ .univ) :
    elFam G Γ c₁ = elFam G Γ c₂ := by
  ext σ M
  · simp only [elFam, TyFamPres.restrict_fiber_obj]
    constructor
    · rintro ⟨hσ, hM⟩
      have he : EqTm .empty (.substTm Γ .univ c₁ σ) (.substTm Γ .univ c₂ σ) .univ :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl (.wfTy_univ hG.wfCtx))
          (.eqSub_refl (hG.obj_wf hσ)) hc) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_univ_subst (hG.obj_wf hσ))
      rw [elPresObj_eq_of_eqTm he] at hM; exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩
      have he : EqTm .empty (.substTm Γ .univ c₁ σ) (.substTm Γ .univ c₂ σ) .univ :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl (.wfTy_univ hG.wfCtx))
          (.eqSub_refl (hG.obj_wf hσ)) hc) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_univ_subst (hG.obj_wf hσ))
      rw [← elPresObj_eq_of_eqTm he] at hM; exact ⟨hσ, hM⟩
  · simp only [elFam, TyFamPres.restrict_fiber_hom]
    constructor
    · rintro ⟨hσ, hα⟩
      have he : EqTm .empty (.substTm Γ .univ c₁ σ) (.substTm Γ .univ c₂ σ) .univ :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl (.wfTy_univ hG.wfCtx))
          (.eqSub_refl (hG.obj_wf hσ)) hc) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_univ_subst (hG.obj_wf hσ))
      rw [elPresObj_eq_of_eqTm he] at hα; exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩
      have he : EqTm .empty (.substTm Γ .univ c₁ σ) (.substTm Γ .univ c₂ σ) .univ :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx) (.eqTy_refl (.wfTy_univ hG.wfCtx))
          (.eqSub_refl (hG.obj_wf hσ)) hc) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_univ_subst (hG.obj_wf hσ))
      rw [← elPresObj_eq_of_eqTm he] at hα; exact ⟨hσ, hα⟩

/-- `elFam G Γ .boolCode = boolFam G`. -/
theorem elFam_boolCode {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    elFam G Γ .boolCode = boolFam G := by
  ext σ M
  · simp only [elFam, boolFam, TyFamPres.restrict_fiber_obj]
    constructor
    · rintro ⟨hσ, hM⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_boolCode_subst (hG.obj_wf hσ)),
        elPresObj_boolCode] at hM
      exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩
      refine ⟨hσ, ?_⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_boolCode_subst (hG.obj_wf hσ)), elPresObj_boolCode]
      exact hM
  · simp only [elFam, boolFam, TyFamPres.restrict_fiber_hom]
    constructor
    · rintro ⟨hσ, hα⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_boolCode_subst (hG.obj_wf hσ)),
        elPresObj_boolCode] at hα
      exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩
      refine ⟨hσ, ?_⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_boolCode_subst (hG.obj_wf hσ)), elPresObj_boolCode]
      exact hα

/-- `elFam G Γ .unitCode = unitFam G`. -/
theorem elFam_unitCode {Γ : RawCtx} {G : CtxPres} (hG : PresentedByCtx Γ G) :
    elFam G Γ .unitCode = unitFam G := by
  ext σ M
  · simp only [elFam, unitFam, TyFamPres.restrict_fiber_obj]
    constructor
    · rintro ⟨hσ, hM⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_unitCode_subst (hG.obj_wf hσ)),
        elPresObj_unitCode] at hM
      exact ⟨hσ, hM⟩
    · rintro ⟨hσ, hM⟩
      refine ⟨hσ, ?_⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_unitCode_subst (hG.obj_wf hσ)), elPresObj_unitCode]
      exact hM
  · simp only [elFam, unitFam, TyFamPres.restrict_fiber_hom]
    constructor
    · rintro ⟨hσ, hα⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_unitCode_subst (hG.obj_wf hσ)),
        elPresObj_unitCode] at hα
      exact ⟨hσ, hα⟩
    · rintro ⟨hσ, hα⟩
      refine ⟨hσ, ?_⟩
      rw [elPresObj_eq_of_eqTm (Judge.eqTm_unitCode_subst (hG.obj_wf hσ)), elPresObj_unitCode]
      exact hα

/-- `substTyFam G Γ Δ (elFam D Δ c) θ = elFam G Γ (.substTm Δ .univ c θ)`. -/
theorem substTyFam_el {Γ Δ : RawCtx} {G D : CtxPres} {c : RawTm} {θ : RawSub}
    (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hc : RedTm Δ .univ D (univFam D) c) (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (elFam D Δ c) θ = elFam G Γ (.substTm Δ .univ c θ) := by
  have hPel := presentedByTyFamily_el hD hc
  have hcode : ∀ {σ}, G.obj σ →
      EqTm .empty (.substTm Γ .univ (.substTm Δ .univ c θ) σ)
        (.substTm Δ .univ c (.comp Γ σ θ)) .univ := fun {σ} hσ ↦ by
    have he := Judge.eqTm_conv (.eqTm_substTm_comp (hG.obj_wf hσ) hθ.wf (.wfTy_univ hD.wfCtx)
      hc.wf) (.eqCtx_refl .wfCtx_empty) (.eqTy_univ_subst (.wfSub_comp (hG.obj_wf hσ) hθ.wf))
    have he2 : EqTm .empty (.substTm Γ (.substTy Δ .univ θ) (.substTm Δ .univ c θ) σ)
        (.substTm Γ .univ (.substTm Δ .univ c θ) σ) .univ :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hG.wfCtx) (.eqTy_univ_subst hθ.wf)
          (.eqSub_refl (hG.obj_wf hσ))
          (.eqTm_refl (.wfTm_substTm hθ.wf (.wfTy_univ hD.wfCtx) hc.wf)))
        (.eqCtx_refl .wfCtx_empty)
        (.eqTy_trans (.eqTy_substTy_comp (hG.obj_wf hσ) hθ.wf (.wfTy_univ hD.wfCtx))
          (.eqTy_univ_subst (.wfSub_comp (hG.obj_wf hσ) hθ.wf)))
    exact .eqTm_trans (.eqTm_symm he2) he
  ext σ M
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPel hθ hσ] at h
      simp only [elFam, TyFamPres.restrict_fiber_obj] at h ⊢
      refine ⟨hσ, ?_⟩
      rw [elPresObj_eq_of_eqTm (hcode hσ)]
      exact h.2
    · intro h
      simp only [elFam, TyFamPres.restrict_fiber_obj] at h
      obtain ⟨hσ, hM⟩ := h
      rw [substTyFam_fiber_of_redSub hD hPel hθ hσ]
      simp only [elFam, TyFamPres.restrict_fiber_obj]
      refine ⟨hθ.obj hσ, ?_⟩
      rw [← elPresObj_eq_of_eqTm (hcode hσ)]
      exact hM
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPel hθ hσ] at h
      simp only [elFam, TyFamPres.restrict_fiber_hom] at h ⊢
      refine ⟨hσ, ?_⟩
      rw [elPresObj_eq_of_eqTm (hcode hσ)]
      exact h.2
    · intro h
      simp only [elFam, TyFamPres.restrict_fiber_hom] at h
      obtain ⟨hσ, hα⟩ := h
      rw [substTyFam_fiber_of_redSub hD hPel hθ hσ]
      simp only [elFam, TyFamPres.restrict_fiber_hom]
      refine ⟨hθ.obj hσ, ?_⟩
      rw [← elPresObj_eq_of_eqTm (hcode hσ)]
      exact hα

end

end Papers.arxiv_2308_09621
