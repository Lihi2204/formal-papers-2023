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

public import Papers.arxiv_2308_09621.TwoDimPresExt

/-!
# Presented Identity (`Id`) Type Families for 2DTT Canonicity

Constructs the discrete presented identity type family `idTyFam` (`Id_A M N`) and proves its
presentation (`presentedByTy_idTyFiber`, `presentedByTyFamily_idTy`), congruence
(`idTyFam_eq_of_eq`), and substitution (`substTyFam_idTy`) laws for Dmitry Filippov,
*Canonicity and Computability in Homotopy Type Theory* (`arXiv:2308.09621`).

## Main definitions

* `Papers.«arxiv-2308.09621».idTyFiber`, `idTyFam`: presented discrete identity type family
  `⟨Id_A M N⟩`.

## Main results

* `Papers.«arxiv-2308.09621».presentedByTyFamily_idTy`, `idTyFam_eq_of_eq`, `substTyFam_idTy`:
  presentation, congruence, and substitution laws for `idTyFam`.
-/

namespace Papers.arxiv_2308_09621

public section

/-- Fiber carrier of the discrete presented identity type family `⟨Id_A M N⟩` at `σ`. -/
@[expose]
def idTyFiber (Γ : RawCtx) (A : RawTy) (M N : RawTm) (P : TyFamPres) (σ : RawSub) : TyPres :=
  let A' := RawTy.substTy Γ A σ
  let M' := RawTm.substTm Γ A M σ
  let N' := RawTm.substTm Γ A N σ
  { obj := fun p ↦
      WfTm .empty p (.substTy Γ (.idTy A M N) σ) ∧
      (P.fiber σ).hom M' N' (.homElim A' M' N' p)
    hom := fun p₁ p₂ γ ↦
      WfTm .empty p₁ (.substTy Γ (.idTy A M N) σ) ∧
      (P.fiber σ).hom M' N' (.homElim A' M' N' p₁) ∧
      WfTm .empty p₂ (.substTy Γ (.idTy A M N) σ) ∧
      (P.fiber σ).hom M' N' (.homElim A' M' N' p₂) ∧
      WfTmEq .empty γ p₁ p₂ (.substTy Γ (.idTy A M N) σ) ∧
      EqTm .empty p₁ p₂ (.substTy Γ (.idTy A M N) σ) ∧
      EqTmEq .empty γ (.refl p₁) p₁ p₂ (.substTy Γ (.idTy A M N) σ) }

/-- Presented type family `⟨Id_A M N⟩` over `G`. -/
@[expose]
def idTyFam (G : CtxPres) (Γ : RawCtx) (A : RawTy) (M N : RawTm) (P : TyFamPres) : TyFamPres :=
  (TyFamPres.mk (idTyFiber Γ A M N P)).restrict G

/-- `idTyFiber Γ A M N P σ` is presented by `.substTy Γ (.idTy A M N) σ`. -/
theorem presentedByTy_idTyFiber {Γ : RawCtx} {G : CtxPres} {A : RawTy} {M N : RawTm}
    {P : TyFamPres} {σ : RawSub} (hG : PresentedByCtx Γ G)
    (hP : PresentedByTyFamily Γ G A P) (hM : WfTm Γ M A) (hN : WfTm Γ N A) (hσ : G.obj σ) :
    PresentedByTy (.substTy Γ (.idTy A M N) σ) (idTyFiber Γ A M N P σ) := by
  have hσw := hG.obj_wf hσ
  have hA' := Judge.wfTy_substTy hσw hP.wfTy
  have hM' := Judge.wfTm_substTm hσw hP.wfTy hM
  have hN' := Judge.wfTm_substTm hσw hP.wfTy hN
  have hid_eq := Judge.eqTy_idTy_subst hσw hP.wfTy hM hN
  have hty := Judge.wfTy_substTy hσw (.wfTy_idTy hP.wfTy hM hN)
  have hobj_resp : ∀ {p₁ p₂}, WfTm .empty p₂ (.substTy Γ (.idTy A M N) σ) →
      EqTm .empty p₁ p₂ (.substTy Γ (.idTy A M N) σ) →
      (idTyFiber Γ A M N P σ).obj p₁ → (idTyFiber Γ A M N P σ).obj p₂ := by
    intro p₁ p₂ hp2 heq hp1
    have hp2' := Judge.wfTm_conv hp2 (.eqCtx_refl .wfCtx_empty) hid_eq
    have heq' := Judge.eqTm_conv heq (.eqCtx_refl .wfCtx_empty) hid_eq
    exact ⟨hp2, (hP.fiber_pres hσ).hom_resp hM' hN' (.wfTmEq_homElim hA' hM' hN' hp2')
      (.eqTm_refl hM') (.eqTm_refl hN')
      (.eqTmEq_homElim_cong (.eqTy_refl hA') (.eqTm_refl hM') (.eqTm_refl hN') heq') hp1.2⟩
  refine ⟨hty, fun h ↦ h.1, hobj_resp, fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩,
    fun {p₁ p₁' p₂ p₂' γ₁ γ₂} h1' h2' hγ2 e1 e2 eγ h ↦ ?_,
    fun {p} hp ↦ ⟨hp.1, hp.2, hp.1, hp.2, .wfTmEq_refl hp.1, .eqTm_refl hp.1,
      .eqTmEq_refl (.wfTmEq_refl hp.1)⟩,
    fun {p₁ p₂ γ} h ↦ ?_, fun {p₁ p₂ p₃ γ₁ γ₂} h1 h2 ↦ ?_⟩
  · have h1'_obj := hobj_resp h1' e1 ⟨h.1, h.2.1⟩
    have h2'_obj := hobj_resp h2' e2 ⟨h.2.2.1, h.2.2.2.1⟩
    exact ⟨h1'_obj.1, h1'_obj.2, h2'_obj.1, h2'_obj.2, hγ2,
      .eqTm_trans (.eqTm_symm e1) (.eqTm_trans h.2.2.2.2.2.1 e2),
      .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm eγ)
          (.eqTmEq_trans h.2.2.2.2.2.2
            (.eqTmEq_conv (.eqTmEq_refl_cong e1) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hty)
              (.eqTm_refl h.1) (.eqTm_trans (.eqTm_symm e1) h.2.2.2.2.2.1))))
        (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hty) e1 e2⟩
  · have hsym : EqTmEq .empty (.symm γ) (.refl p₂) p₂ p₁ (.substTy Γ (.idTy A M N) σ) :=
      .eqTmEq_trans (.eqTmEq_symm_cong h.2.2.2.2.2.2)
        (.eqTmEq_trans (.eqTmEq_conv (eqTmEq_symm_refl h.1) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl hty) h.2.2.2.2.2.1 (.eqTm_refl h.1))
          (.eqTmEq_conv (.eqTmEq_refl_cong h.2.2.2.2.2.1) (.eqCtx_refl .wfCtx_empty)
            (.eqTy_refl hty) h.2.2.2.2.2.1 (.eqTm_symm h.2.2.2.2.2.1)))
    exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, .wfTmEq_symm h.2.2.2.2.1,
      .eqTm_symm h.2.2.2.2.2.1, hsym⟩
  · have htr : EqTmEq .empty (.trans p₂ γ₁ γ₂) (.refl p₁) p₁ p₃ (.substTy Γ (.idTy A M N) σ) :=
      .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_symm h1.2.2.2.2.2.1) h1.2.2.2.2.2.2
          (.eqTmEq_trans h2.2.2.2.2.2.2 (.eqTmEq_conv (.eqTmEq_refl_cong (.eqTm_symm
            h1.2.2.2.2.2.1)) (.eqCtx_refl .wfCtx_empty) (.eqTy_refl hty)
            (.eqTm_refl h1.2.2.1) (.eqTm_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1))))
        (.eqTmEq_conv (.eqTmEq_id_trans (.wfTmEq_refl h1.1)) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl hty) (.eqTm_refl h1.1) (.eqTm_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1))
    exact ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2.1, .wfTmEq_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
      .eqTm_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1, htr⟩

/-- `idTyFam G Γ A M N P` is presented by `.idTy A M N` whenever `M, N` are reducible. -/
theorem presentedByTyFamily_idTy {Γ : RawCtx} {G : CtxPres} {A : RawTy} {M N : RawTm}
    {P : TyFamPres} (hG : PresentedByCtx Γ G) (hP : PresentedByTyFamily Γ G A P)
    (hM : RedTm Γ A G P M) (hN : RedTm Γ A G P N) :
    PresentedByTyFamily Γ G (.idTy A M N) (idTyFam G Γ A M N P) := by
  have hΓ := hG.wfCtx; have hA := hP.wfTy
  have hid := Judge.wfTy_idTy hA hM.wf hN.wf
  have hmap_obj : ∀ {σ₁ σ₂ δ p}, G.hom σ₁ σ₂ δ → (idTyFiber Γ A M N P σ₁).obj p →
      (idTyFiber Γ A M N P σ₂).obj (.map Γ (.idTy A M N) δ p) := by
    intro σ₁ σ₂ δ p hδ hp
    obtain ⟨h1, h2, hδwf⟩ := hG.hom_wf hδ
    have hσ1 := hG.obj_wf h1; have hσ2 := hG.obj_wf h2
    have hA1 := Judge.wfTy_substTy hσ1 hA; have hA2 := Judge.wfTy_substTy hσ2 hA
    have hM1 := Judge.wfTm_substTm hσ1 hA hM.wf; have hN1 := Judge.wfTm_substTm hσ1 hA hN.wf
    have hM2 := Judge.wfTm_substTm hσ2 hA hM.wf; have hN2 := Judge.wfTm_substTm hσ2 hA hN.wf
    have hpm := Judge.wfTm_map hid hδwf hp.1
    have hpm' := Judge.wfTm_conv hpm (.eqCtx_refl .wfCtx_empty)
      (.eqTy_idTy_subst hσ2 hA hM.wf hN.wf)
    have hconj : (P.fiber σ₂).hom (.substTm Γ A M σ₂) (.substTm Γ A N σ₂)
        (.trans (.map Γ A δ (.substTm Γ A M σ₁)) (.symm (.resp Γ A M δ))
          (.trans (.map Γ A δ (.substTm Γ A N σ₁))
            (.mapEq Γ A δ (.substTm Γ A M σ₁) (.substTm Γ A N σ₁)
              (.homElim (.substTy Γ A σ₁) (.substTm Γ A M σ₁) (.substTm Γ A N σ₁) p))
            (.resp Γ A N δ))) :=
      (hP.fiber_pres h2).hom_trans ((hP.fiber_pres h2).hom_symm (hM.resp hδ))
        ((hP.fiber_pres h2).hom_trans (hP.map_hom hδ hp.2) (hN.resp hδ))
    have hmap_eq := Judge.eqTm_map_idTy hA hM.wf hN.wf hδwf hp.1
    have helim_eq : EqTmEq .empty
        (.homElim (.substTy Γ A σ₂) (.substTm Γ A M σ₂) (.substTm Γ A N σ₂)
          (.map Γ (.idTy A M N) δ p))
        (.trans (.map Γ A δ (.substTm Γ A M σ₁)) (.symm (.resp Γ A M δ))
          (.trans (.map Γ A δ (.substTm Γ A N σ₁))
            (.mapEq Γ A δ (.substTm Γ A M σ₁) (.substTm Γ A N σ₁)
              (.homElim (.substTy Γ A σ₁) (.substTm Γ A M σ₁) (.substTm Γ A N σ₁) p))
            (.resp Γ A N δ)))
        (.substTm Γ A M σ₂) (.substTm Γ A N σ₂) (.substTy Γ A σ₂) :=
      .eqTmEq_trans (.eqTmEq_homElim_cong (.eqTy_refl hA2) (.eqTm_refl hM2) (.eqTm_refl hN2)
          (.eqTm_conv hmap_eq (.eqCtx_refl .wfCtx_empty) (.eqTy_idTy_subst hσ2 hA hM.wf hN.wf)))
        (.eqTmEq_homElim_homIntro hA2 ((hP.fiber_pres h2).hom_wf hconj).2.2)
    exact ⟨hpm, (hP.fiber_pres h2).hom_resp hM2 hN2 (.wfTmEq_homElim hA2 hM2 hN2 hpm')
      (.eqTm_refl hM2) (.eqTm_refl hN2) (.eqTmEq_symm helim_eq) hconj⟩
  refine ⟨hid, (TyFamPres.restrict_restrict G _).symm, fun {σ} hσ ↦ ?_,
    fun {σ₁ σ₂} h1 h2 heq ↦ ?_, fun {σ₁ σ₂ δ p} hδ hp ↦ ⟨(hG.hom_wf hδ).2.1, hmap_obj hδ hp.2⟩,
    fun {σ₁ σ₂ δ p₁ p₂ γ} hδ hγ ↦ ?_⟩
  · have heq : (idTyFam G Γ A M N P).fiber σ = idTyFiber Γ A M N P σ := by
      ext p <;> simp [idTyFam, TyFamPres.restrict_fiber_obj, TyFamPres.restrict_fiber_hom, hσ]
    rw [heq]
    exact presentedByTy_idTyFiber hG hP hM.wf hN.wf hσ
  · have hdir : ∀ {sa sb} (hsa : G.obj sa) (hsb : G.obj sb), EqSub .empty sa sb Γ →
        (∀ p, (idTyFiber Γ A M N P sa).obj p → (idTyFiber Γ A M N P sb).obj p) ∧
        (∀ p₁ p₂ γ, (idTyFiber Γ A M N P sa).hom p₁ p₂ γ →
          (idTyFiber Γ A M N P sb).hom p₁ p₂ γ) := by
      intro sa sb hsa hsb he
      have hsaw := hG.obj_wf hsa; have hsbw := hG.obj_wf hsb
      have hAa := Judge.wfTy_substTy hsaw hA; have hAb := Judge.wfTy_substTy hsbw hA
      have hMa := Judge.wfTm_substTm hsaw hA hM.wf; have hMb := Judge.wfTm_substTm hsbw hA hM.wf
      have hNa := Judge.wfTm_substTm hsaw hA hN.wf; have hNb := Judge.wfTm_substTm hsbw hA hN.wf
      have hAeq : EqTy .empty (.substTy Γ A sa) (.substTy Γ A sb) :=
        .eqTy_substTy_cong (.eqCtx_refl hΓ) he (.eqTy_refl hA)
      have hMeq : EqTm .empty (.substTm Γ A M sa) (.substTm Γ A M sb) (.substTy Γ A sa) :=
        .eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he (.eqTm_refl hM.wf)
      have hNeq : EqTm .empty (.substTm Γ A N sa) (.substTm Γ A N sb) (.substTy Γ A sa) :=
        .eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) he (.eqTm_refl hN.wf)
      have hIdeq : EqTy .empty (.substTy Γ (.idTy A M N) sa) (.substTy Γ (.idTy A M N) sb) :=
        .eqTy_substTy_cong (.eqCtx_refl hΓ) he (.eqTy_refl hid)
      have hPf := hP.fiber_resp hsa hsb he
      have hobj : ∀ p, (idTyFiber Γ A M N P sa).obj p → (idTyFiber Γ A M N P sb).obj p := by
        intro p hp
        have hpb := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hIdeq
        have hpa' := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty)
          (.eqTy_idTy_subst hsaw hA hM.wf hN.wf)
        have hpb' := Judge.wfTm_conv hpb (.eqCtx_refl .wfCtx_empty)
          (.eqTy_idTy_subst hsbw hA hM.wf hN.wf)
        refine ⟨hpb, ?_⟩
        rw [← hPf]
        exact (hP.fiber_pres hsa).hom_resp
          (.wfTm_conv hMb (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
          (.wfTm_conv hNb (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
          (.wfTmEq_conv (.wfTmEq_homElim hAb hMb hNb hpb') (.eqCtx_refl .wfCtx_empty)
            (.eqTy_symm hAeq) (.eqTm_refl hMb) (.eqTm_refl hNb))
          hMeq hNeq
          (.eqTmEq_homElim_cong hAeq hMeq hNeq (.eqTm_refl hpa')) hp.2
      exact ⟨hobj, fun p₁ p₂ γ h ↦
        have h1b := hobj p₁ ⟨h.1, h.2.1⟩
        have h2b := hobj p₂ ⟨h.2.2.1, h.2.2.2.1⟩
        ⟨h1b.1, h1b.2, h2b.1, h2b.2,
          .wfTmEq_conv h.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) hIdeq
            (.eqTm_refl h.1) (.eqTm_refl h.2.2.1),
          .eqTm_conv h.2.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) hIdeq,
          .eqTmEq_conv h.2.2.2.2.2.2 (.eqCtx_refl .wfCtx_empty) hIdeq
            (.eqTm_refl h.1) (.eqTm_refl h.2.2.1)⟩⟩
    have hd1 := hdir h1 h2 heq
    have hd2 := hdir h2 h1 (.eqSub_symm heq)
    ext p
    · simp only [idTyFam, TyFamPres.restrict_fiber_obj]
      exact ⟨fun h ↦ ⟨h2, hd1.1 p h.2⟩, fun h ↦ ⟨h1, hd2.1 p h.2⟩⟩
    · simp only [idTyFam, TyFamPres.restrict_fiber_hom]
      exact ⟨fun h ↦ ⟨h2, hd1.2 _ _ _ h.2⟩, fun h ↦ ⟨h1, hd2.2 _ _ _ h.2⟩⟩
  · obtain ⟨_, h2, hδwf⟩ := hG.hom_wf hδ
    have h1m := hmap_obj hδ ⟨hγ.2.1, hγ.2.2.1⟩
    have h2m := hmap_obj hδ ⟨hγ.2.2.2.1, hγ.2.2.2.2.1⟩
    have hpeq := Judge.eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hid) (.eqSubEq_refl hδwf)
      hγ.2.2.2.2.2.2.1
    have hmeq : EqTmEq .empty (.mapEq Γ (.idTy A M N) δ p₁ p₂ γ)
        (.refl (.map Γ (.idTy A M N) δ p₁))
        (.map Γ (.idTy A M N) δ p₁) (.map Γ (.idTy A M N) δ p₂)
        (.substTy Γ (.idTy A M N) σ₂) :=
      .eqTmEq_trans (.eqTmEq_mapEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hid) (.eqSubEq_refl hδwf)
          (.eqTm_refl hγ.2.1) (.eqTm_symm hγ.2.2.2.2.2.2.1) hγ.2.2.2.2.2.2.2)
        (.eqTmEq_conv (.eqTmEq_mapEq_refl_tm hid hδwf hγ.2.1) (.eqCtx_refl .wfCtx_empty)
          (.eqTy_refl (.wfTy_substTy (hG.obj_wf h2) hid))
          (.eqTm_refl h1m.1) hpeq)
    exact ⟨h2, h1m.1, h1m.2, h2m.1, h2m.2, .wfTmEq_mapEq hid hδwf hγ.2.2.2.2.2.1, hpeq, hmeq⟩

/-- `idTyFam` respects `Γ₁ ≡ Γ₂`, `A₁ ≡ A₂`, `M₁ ≡ M₂`, `N₁ ≡ N₂`. -/
theorem idTyFam_eq_of_eq {Γ₁ Γ₂ : RawCtx} {G : CtxPres} {A₁ A₂ : RawTy}
    {M₁ M₂ N₁ N₂ : RawTm} {P : TyFamPres}
    (hG : PresentedByCtx Γ₁ G) (hΓ₂ : WfCtx Γ₂) (hΓ : EqCtx Γ₁ Γ₂)
    (hP1 : PresentedByTyFamily Γ₁ G A₁ P) (hA₂ : WfTy Γ₂ A₂) (hA : EqTy Γ₁ A₁ A₂)
    (hM₁ : WfTm Γ₁ M₁ A₁) (hM₂ : WfTm Γ₂ M₂ A₂) (hM : EqTm Γ₁ M₁ M₂ A₁)
    (hN₁ : WfTm Γ₁ N₁ A₁) (hN₂ : WfTm Γ₂ N₂ A₂) (hN : EqTm Γ₁ N₁ N₂ A₁) :
    idTyFam G Γ₁ A₁ M₁ N₁ P = idTyFam G Γ₂ A₂ M₂ N₂ P := by
  have hG2 := presentedByCtx_of_eqCtx hG hΓ₂ hΓ
  have hP2 := presentedByTyFamily_of_eq hG hP1 hΓ₂ hA₂ hΓ hA
  have hdir : ∀ {Γa Γb : RawCtx} {Aa Ab : RawTy} {Ma Mb Na Nb : RawTm}
      (hGa : PresentedByCtx Γa G) (hGb : PresentedByCtx Γb G)
      (hPa : PresentedByTyFamily Γa G Aa P) (hPb : PresentedByTyFamily Γb G Ab P),
      WfTm Γa Ma Aa → WfTm Γb Mb Ab → WfTm Γa Na Aa → WfTm Γb Nb Ab →
      EqCtx Γa Γb → EqTy Γa Aa Ab → EqTm Γa Ma Mb Aa → EqTm Γa Na Nb Aa →
      ∀ σ, G.obj σ →
      (∀ p, (idTyFiber Γa Aa Ma Na P σ).obj p → (idTyFiber Γb Ab Mb Nb P σ).obj p) ∧
      (∀ p₁ p₂ γ, (idTyFiber Γa Aa Ma Na P σ).hom p₁ p₂ γ →
        (idTyFiber Γb Ab Mb Nb P σ).hom p₁ p₂ γ) := by
    intro Γa Γb Aa Ab Ma Mb Na Nb hGa hGb hPa hPb hMa hMb hNa hNb eΓ eA eM eN σ hσ
    have hσa := hGa.obj_wf hσ; have hσb := hGb.obj_wf hσ
    have hAb' := Judge.wfTy_substTy hσb hPb.wfTy
    have hMb' := Judge.wfTm_substTm hσb hPb.wfTy hMb
    have hNb' := Judge.wfTm_substTm hσb hPb.wfTy hNb
    have hAeq : EqTy .empty (.substTy Γa Aa σ) (.substTy Γb Ab σ) :=
      .eqTy_substTy_cong eΓ (.eqSub_refl hσa) eA
    have hMeq : EqTm .empty (.substTm Γa Aa Ma σ) (.substTm Γb Ab Mb σ) (.substTy Γa Aa σ) :=
      .eqTm_substTm_cong eΓ eA (.eqSub_refl hσa) eM
    have hNeq : EqTm .empty (.substTm Γa Aa Na σ) (.substTm Γb Ab Nb σ) (.substTy Γa Aa σ) :=
      .eqTm_substTm_cong eΓ eA (.eqSub_refl hσa) eN
    have hIdeq : EqTy .empty (.substTy Γa (.idTy Aa Ma Na) σ) (.substTy Γb (.idTy Ab Mb Nb) σ) :=
      .eqTy_substTy_cong eΓ (.eqSub_refl hσa) (.eqTy_idTy_cong eA eM eN)
    have hobj : ∀ p, (idTyFiber Γa Aa Ma Na P σ).obj p → (idTyFiber Γb Ab Mb Nb P σ).obj p := by
      intro p hp
      have hpb := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hIdeq
      have hpa' := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_idTy_subst hσa hPa.wfTy hMa hNa)
      have hpb' := Judge.wfTm_conv hpb (.eqCtx_refl .wfCtx_empty)
        (.eqTy_idTy_subst hσb hPb.wfTy hMb hNb)
      exact ⟨hpb, (hPa.fiber_pres hσ).hom_resp
        (.wfTm_conv hMb' (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
        (.wfTm_conv hNb' (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hAeq))
        (.wfTmEq_conv (.wfTmEq_homElim hAb' hMb' hNb' hpb') (.eqCtx_refl .wfCtx_empty)
          (.eqTy_symm hAeq) (.eqTm_refl hMb') (.eqTm_refl hNb'))
        hMeq hNeq (.eqTmEq_homElim_cong hAeq hMeq hNeq (.eqTm_refl hpa')) hp.2⟩
    exact ⟨hobj, fun p₁ p₂ γ h ↦
      have h1b := hobj p₁ ⟨h.1, h.2.1⟩
      have h2b := hobj p₂ ⟨h.2.2.1, h.2.2.2.1⟩
      ⟨h1b.1, h1b.2, h2b.1, h2b.2,
        .wfTmEq_conv h.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) hIdeq
          (.eqTm_refl h.1) (.eqTm_refl h.2.2.1),
        .eqTm_conv h.2.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) hIdeq,
        .eqTmEq_conv h.2.2.2.2.2.2 (.eqCtx_refl .wfCtx_empty) hIdeq
          (.eqTm_refl h.1) (.eqTm_refl h.2.2.1)⟩⟩
  ext σ p
  · simp only [idTyFam, TyFamPres.restrict_fiber_obj]
    exact ⟨fun ⟨hσ, hp⟩ ↦ ⟨hσ, (hdir hG hG2 hP1 hP2 hM₁ hM₂ hN₁ hN₂ hΓ hA hM hN σ hσ).1 p hp⟩,
      fun ⟨hσ, hp⟩ ↦ ⟨hσ, (hdir hG2 hG hP2 hP1 hM₂ hM₁ hN₂ hN₁ (.eqCtx_symm hΓ)
        (.eqTy_conv (.eqTy_symm hA) hΓ) (.eqTm_conv (.eqTm_symm hM) hΓ hA)
        (.eqTm_conv (.eqTm_symm hN) hΓ hA) σ hσ).1 p hp⟩⟩
  · simp only [idTyFam, TyFamPres.restrict_fiber_hom]
    exact ⟨fun ⟨hσ, hγ⟩ ↦ ⟨hσ, (hdir hG hG2 hP1 hP2 hM₁ hM₂ hN₁ hN₂ hΓ hA hM hN σ hσ).2 _ _ _ hγ⟩,
      fun ⟨hσ, hγ⟩ ↦ ⟨hσ, (hdir hG2 hG hP2 hP1 hM₂ hM₁ hN₂ hN₁ (.eqCtx_symm hΓ)
        (.eqTy_conv (.eqTy_symm hA) hΓ) (.eqTm_conv (.eqTm_symm hM) hΓ hA)
        (.eqTm_conv (.eqTm_symm hN) hΓ hA) σ hσ).2 _ _ _ hγ⟩⟩

/-- Substitution law `substTyFam` distributes over `idTyFam` on the nose. -/
theorem substTyFam_idTy {Γ Δ : RawCtx} {G D : CtxPres} {A : RawTy} {M N : RawTm}
    {P : TyFamPres} {θ : RawSub} (hG : PresentedByCtx Γ G) (hD : PresentedByCtx Δ D)
    (hP : PresentedByTyFamily Δ D A P) (hM : RedTm Δ A D P M) (hN : RedTm Δ A D P N)
    (hθ : RedSub Γ Δ G D θ) :
    substTyFam G Γ Δ (idTyFam D Δ A M N P) θ =
      idTyFam G Γ (.substTy Δ A θ) (.substTm Δ A M θ) (.substTm Δ A N θ)
        (substTyFam G Γ Δ P θ) := by
  have hPid := presentedByTyFamily_idTy hD hP hM hN
  have hAθ := Judge.wfTy_substTy hθ.wf hP.wfTy
  have hMθ := Judge.wfTm_substTm hθ.wf hP.wfTy hM.wf
  have hNθ := Judge.wfTm_substTm hθ.wf hP.wfTy hN.wf
  set Aθ := RawTy.substTy Δ A θ
  set Mθ := RawTm.substTm Δ A M θ
  set Nθ := RawTm.substTm Δ A N θ
  set Pθ := substTyFam G Γ Δ P θ
  have hfiber : ∀ {σ}, G.obj σ →
      idTyFiber Δ A M N P (.comp Γ σ θ) = idTyFiber Γ Aθ Mθ Nθ Pθ σ := by
    intro σ hσ
    have hσw := hG.obj_wf hσ; have hσθ := hθ.obj hσ; have hσθw := hD.obj_wf hσθ
    have hA_R := Judge.wfTy_substTy hσw hAθ; have hA_L := Judge.wfTy_substTy hσθw hP.wfTy
    have hM_R := Judge.wfTm_substTm hσw hAθ hMθ; have hN_R := Judge.wfTm_substTm hσw hAθ hNθ
    have hM_L := Judge.wfTm_substTm hσθw hP.wfTy hM.wf
    have hN_L := Judge.wfTm_substTm hσθw hP.wfTy hN.wf
    have hAeq : EqTy .empty (.substTy Γ Aθ σ) (.substTy Δ A (.comp Γ σ θ)) :=
      .eqTy_substTy_comp hσw hθ.wf hP.wfTy
    have hMeq : EqTm .empty (.substTm Γ Aθ Mθ σ) (.substTm Δ A M (.comp Γ σ θ))
        (.substTy Γ Aθ σ) :=
      .eqTm_conv (.eqTm_substTm_comp hσw hθ.wf hP.wfTy hM.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm hAeq)
    have hNeq : EqTm .empty (.substTm Γ Aθ Nθ σ) (.substTm Δ A N (.comp Γ σ θ))
        (.substTy Γ Aθ σ) :=
      .eqTm_conv (.eqTm_substTm_comp hσw hθ.wf hP.wfTy hN.wf) (.eqCtx_refl .wfCtx_empty)
        (.eqTy_symm hAeq)
    have hIdeq : EqTy .empty (.substTy Γ (.idTy Aθ Mθ Nθ) σ)
        (.substTy Δ (.idTy A M N) (.comp Γ σ θ)) :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hG.wfCtx) (.eqSub_refl hσw)
          (.eqTy_symm (.eqTy_idTy_subst hθ.wf hP.wfTy hM.wf hN.wf)))
        (.eqTy_substTy_comp hσw hθ.wf (.wfTy_idTy hP.wfTy hM.wf hN.wf))
    have hPf : Pθ.fiber σ = P.fiber (.comp Γ σ θ) := substTyFam_fiber_of_redSub hD hP hθ hσ
    have hfwd_obj : ∀ p, (idTyFiber Δ A M N P (.comp Γ σ θ)).obj p →
        (idTyFiber Γ Aθ Mθ Nθ Pθ σ).obj p := by
      intro p hp
      have hpR := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hIdeq)
      have hpRp := Judge.wfTm_conv hpR (.eqCtx_refl .wfCtx_empty) (.eqTy_idTy_subst hσw hAθ hMθ hNθ)
      refine ⟨hpR, ?_⟩
      rw [hPf]
      exact (hP.fiber_pres hσθ).hom_resp
        (.wfTm_conv hM_R (.eqCtx_refl .wfCtx_empty) hAeq)
        (.wfTm_conv hN_R (.eqCtx_refl .wfCtx_empty) hAeq)
        (.wfTmEq_conv (.wfTmEq_homElim hA_R hM_R hN_R hpRp) (.eqCtx_refl .wfCtx_empty) hAeq
          (.eqTm_refl hM_R) (.eqTm_refl hN_R))
        (.eqTm_conv (.eqTm_symm hMeq) (.eqCtx_refl .wfCtx_empty) hAeq)
        (.eqTm_conv (.eqTm_symm hNeq) (.eqCtx_refl .wfCtx_empty) hAeq)
        (.eqTmEq_conv (.eqTmEq_symm (.eqTmEq_homElim_cong hAeq hMeq hNeq (.eqTm_refl hpRp)))
          (.eqCtx_refl .wfCtx_empty) hAeq hMeq hNeq) hp.2
    have hbwd_obj : ∀ p, (idTyFiber Γ Aθ Mθ Nθ Pθ σ).obj p →
        (idTyFiber Δ A M N P (.comp Γ σ θ)).obj p := by
      intro p hp
      have hpL := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty) hIdeq
      have hpRp := Judge.wfTm_conv hp.1 (.eqCtx_refl .wfCtx_empty)
        (.eqTy_idTy_subst hσw hAθ hMθ hNθ)
      have hpLp := Judge.wfTm_conv hpL (.eqCtx_refl .wfCtx_empty)
        (.eqTy_idTy_subst hσθw hP.wfTy hM.wf hN.wf)
      have hmem := hp.2; rw [hPf] at hmem
      exact ⟨hpL, (hP.fiber_pres hσθ).hom_resp hM_L hN_L (.wfTmEq_homElim hA_L hM_L hN_L hpLp)
        (.eqTm_conv hMeq (.eqCtx_refl .wfCtx_empty) hAeq)
        (.eqTm_conv hNeq (.eqCtx_refl .wfCtx_empty) hAeq)
        (.eqTmEq_conv (.eqTmEq_homElim_cong hAeq hMeq hNeq (.eqTm_refl hpRp))
          (.eqCtx_refl .wfCtx_empty) hAeq (.eqTm_refl hM_R) (.eqTm_refl hN_R)) hmem⟩
    ext p
    · exact ⟨hfwd_obj p, hbwd_obj p⟩
    · constructor
      · intro h
        have h1R := hfwd_obj _ ⟨h.1, h.2.1⟩; have h2R := hfwd_obj _ ⟨h.2.2.1, h.2.2.2.1⟩
        exact ⟨h1R.1, h1R.2, h2R.1, h2R.2,
          .wfTmEq_conv h.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hIdeq)
            (.eqTm_refl h.1) (.eqTm_refl h.2.2.1),
          .eqTm_conv h.2.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hIdeq),
          .eqTmEq_conv h.2.2.2.2.2.2 (.eqCtx_refl .wfCtx_empty) (.eqTy_symm hIdeq)
            (.eqTm_refl h.1) (.eqTm_refl h.2.2.1)⟩
      · intro h
        have h1L := hbwd_obj _ ⟨h.1, h.2.1⟩; have h2L := hbwd_obj _ ⟨h.2.2.1, h.2.2.2.1⟩
        exact ⟨h1L.1, h1L.2, h2L.1, h2L.2,
          .wfTmEq_conv h.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) hIdeq
            (.eqTm_refl h.1) (.eqTm_refl h.2.2.1),
          .eqTm_conv h.2.2.2.2.2.1 (.eqCtx_refl .wfCtx_empty) hIdeq,
          .eqTmEq_conv h.2.2.2.2.2.2 (.eqCtx_refl .wfCtx_empty) hIdeq
            (.eqTm_refl h.1) (.eqTm_refl h.2.2.1)⟩
  ext σ p
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPid hθ hσ] at h
      simp only [idTyFam, TyFamPres.restrict_fiber_obj] at h ⊢
      exact ⟨hσ, hfiber hσ ▸ h.2⟩
    · intro h
      simp only [idTyFam, TyFamPres.restrict_fiber_obj] at h
      rw [substTyFam_fiber_of_redSub hD hPid hθ h.1]
      simp only [idTyFam, TyFamPres.restrict_fiber_obj]
      exact ⟨hθ.obj h.1, (hfiber h.1).symm ▸ h.2⟩
  · constructor
    · intro h
      have hσ : G.obj σ := h.1
      rw [substTyFam_fiber_of_redSub hD hPid hθ hσ] at h
      simp only [idTyFam, TyFamPres.restrict_fiber_hom] at h ⊢
      exact ⟨hσ, hfiber hσ ▸ h.2⟩
    · intro h
      simp only [idTyFam, TyFamPres.restrict_fiber_hom] at h
      rw [substTyFam_fiber_of_redSub hD hPid hθ h.1]
      simp only [idTyFam, TyFamPres.restrict_fiber_hom]
      exact ⟨hθ.obj h.1, (hfiber h.1).symm ▸ h.2⟩

end

end Papers.arxiv_2308_09621
