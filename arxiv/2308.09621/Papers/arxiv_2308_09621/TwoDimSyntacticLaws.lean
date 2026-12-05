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

public import Papers.arxiv_2308_09621.TwoDimSemantics

/-!
# Derived Syntactic Typing, Congruence, and Groupoid Laws of 2DTT

Proves admissible typing, congruence, groupoid-inversion, and substitution-combinator equations
directly inside the syntactic judgement calculus `Judge` of 2DTT (`TwoDimSyntax.lean`), supporting
syntactically presented groupoids (`TwoDimPresGrpd.lean`) and the Fundamental Theorem of
Canonicity (`TwoDimCanonicity.lean`).
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Groupoid Uniqueness of Inverses for `EqSubEq` -/

/-- Left-inverse uniqueness in `EqSubEq`: if `δ₁ ≫ δ₂ ≡ refl θ₂`, then `δ₁ ≡ symm δ₂`. -/
theorem eqSubEq_eq_symm_of_trans_refl {Γ Δ θ₁ θ₂ δ₁ δ₂}
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ)
    (h1 : WfSubEq Γ δ₁ θ₂ θ₁ Δ) (h2 : WfSubEq Γ δ₂ θ₁ θ₂ Δ)
    (ht : EqSubEq Γ (.trans θ₁ δ₁ δ₂) (.refl θ₂) θ₂ θ₂ Δ) :
    EqSubEq Γ δ₁ (.symm δ₂) θ₂ θ₁ Δ := by
  have hs2 : WfSubEq Γ (.symm δ₂) θ₂ θ₁ Δ := .wfSubEq_symm h2
  have hstep1 : EqSubEq Γ δ₁ (.trans θ₁ δ₁ (.trans θ₂ δ₂ (.symm δ₂))) θ₂ θ₁ Δ :=
    .eqSubEq_trans (.eqSubEq_symm (.eqSubEq_trans_id h1))
      (.eqSubEq_trans_cong (.eqSub_refl hθ₁) (.eqSubEq_refl h1)
        (.eqSubEq_symm (.eqSubEq_trans_symm h2)))
  have hstep2 : EqSubEq Γ (.trans θ₁ δ₁ (.trans θ₂ δ₂ (.symm δ₂)))
      (.trans θ₂ (.trans θ₁ δ₁ δ₂) (.symm δ₂)) θ₂ θ₁ Δ :=
    .eqSubEq_symm (.eqSubEq_trans_assoc h1 h2 hs2)
  have hstep3 : EqSubEq Γ (.trans θ₂ (.trans θ₁ δ₁ δ₂) (.symm δ₂)) (.symm δ₂) θ₂ θ₁ Δ :=
    .eqSubEq_trans (.eqSubEq_trans_cong (.eqSub_refl hθ₂) ht (.eqSubEq_refl hs2))
      (.eqSubEq_id_trans hs2)
  exact .eqSubEq_trans hstep1 (.eqSubEq_trans hstep2 hstep3)

/-- `symm (refl θ) ≡ refl θ` in `EqSubEq`. -/
theorem eqSubEq_symm_refl {Γ Δ θ} (hθ : WfSub Γ θ Δ) :
    EqSubEq Γ (.symm (.refl θ)) (.refl θ) θ θ Δ :=
  .eqSubEq_symm (eqSubEq_eq_symm_of_trans_refl hθ hθ (.wfSubEq_refl hθ) (.wfSubEq_refl hθ)
    (.eqSubEq_id_trans (.wfSubEq_refl hθ)))

/-- `symm (symm δ) ≡ δ` in `EqSubEq`. -/
theorem eqSubEq_symm_symm {Γ Δ θ₁ θ₂ δ}
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ) (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) :
    EqSubEq Γ (.symm (.symm δ)) δ θ₁ θ₂ Δ :=
  .eqSubEq_symm (eqSubEq_eq_symm_of_trans_refl hθ₂ hθ₁ hδ (.wfSubEq_symm hδ)
    (.eqSubEq_trans_symm hδ))

/-- `symm (trans θ₂ δ₁ δ₂) ≡ trans θ₂ (symm δ₂) (symm δ₁)` in `EqSubEq`. -/
theorem eqSubEq_symm_trans {Γ Δ θ₁ θ₂ θ₃ δ₁ δ₂}
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ) (hθ₃ : WfSub Γ θ₃ Δ)
    (h1 : WfSubEq Γ δ₁ θ₁ θ₂ Δ) (h2 : WfSubEq Γ δ₂ θ₂ θ₃ Δ) :
    EqSubEq Γ (.symm (.trans θ₂ δ₁ δ₂)) (.trans θ₂ (.symm δ₂) (.symm δ₁)) θ₃ θ₁ Δ := by
  have hs1 : WfSubEq Γ (.symm δ₁) θ₂ θ₁ Δ := .wfSubEq_symm h1
  have hs2 : WfSubEq Γ (.symm δ₂) θ₃ θ₂ Δ := .wfSubEq_symm h2
  have ht : EqSubEq Γ (.trans θ₁ (.trans θ₂ (.symm δ₂) (.symm δ₁)) (.trans θ₂ δ₁ δ₂))
      (.refl θ₃) θ₃ θ₃ Δ := by
    have ha1 : EqSubEq Γ (.trans θ₁ (.trans θ₂ (.symm δ₂) (.symm δ₁)) (.trans θ₂ δ₁ δ₂))
        (.trans θ₂ (.symm δ₂) (.trans θ₁ (.symm δ₁) (.trans θ₂ δ₁ δ₂))) θ₃ θ₃ Δ :=
      .eqSubEq_trans_assoc hs2 hs1 (.wfSubEq_trans h1 h2)
    have ha2 : EqSubEq Γ (.trans θ₁ (.symm δ₁) (.trans θ₂ δ₁ δ₂)) δ₂ θ₂ θ₃ Δ :=
      .eqSubEq_trans (.eqSubEq_symm (.eqSubEq_trans_assoc hs1 h1 h2))
        (.eqSubEq_trans (.eqSubEq_trans_cong (.eqSub_refl hθ₂) (.eqSubEq_symm_trans h1)
          (.eqSubEq_refl h2)) (.eqSubEq_id_trans h2))
    exact .eqSubEq_trans ha1
      (.eqSubEq_trans (.eqSubEq_trans_cong (.eqSub_refl hθ₂) (.eqSubEq_refl hs2) ha2)
        (.eqSubEq_symm_trans h2))
  exact .eqSubEq_symm (eqSubEq_eq_symm_of_trans_refl hθ₁ hθ₃ (.wfSubEq_trans hs2 hs1)
    (.wfSubEq_trans h1 h2) ht)

/-- `compEq Δ (symm δ₁) (symm δ₂) ≡ symm (compEq Δ δ₁ δ₂)` in `EqSubEq`. -/
theorem eqSubEq_compEq_symm {Γ Δ Ξ θ₁ θ₂ σ₁ σ₂ δ₁ δ₂}
    (hΔ : WfCtx Δ) (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ)
    (hσ₁ : WfSub Δ σ₁ Ξ) (hσ₂ : WfSub Δ σ₂ Ξ)
    (h1 : WfSubEq Γ δ₁ θ₁ θ₂ Δ) (h2 : WfSubEq Δ δ₂ σ₁ σ₂ Ξ) :
    EqSubEq Γ (.compEq Δ (.symm δ₁) (.symm δ₂)) (.symm (.compEq Δ δ₁ δ₂))
      (.comp Δ θ₂ σ₂) (.comp Δ θ₁ σ₁) Ξ := by
  have hs1 : WfSubEq Γ (.symm δ₁) θ₂ θ₁ Δ := .wfSubEq_symm h1
  have hs2 : WfSubEq Δ (.symm δ₂) σ₂ σ₁ Ξ := .wfSubEq_symm h2
  have ht : EqSubEq Γ (.trans (.comp Δ θ₁ σ₁) (.compEq Δ (.symm δ₁) (.symm δ₂)) (.compEq Δ δ₁ δ₂))
      (.refl (.comp Δ θ₂ σ₂)) (.comp Δ θ₂ σ₂) (.comp Δ θ₂ σ₂) Ξ :=
    .eqSubEq_trans (.eqSubEq_symm (.eqSubEq_compEq_interchange hs1 h1 hs2 h2))
      (.eqSubEq_trans (.eqSubEq_compEq_cong (.eqCtx_refl hΔ) (.eqSubEq_symm_trans h1)
          (.eqSubEq_symm_trans h2))
        (.eqSubEq_compEq_refl hθ₂ hσ₂))
  exact eqSubEq_eq_symm_of_trans_refl (.wfSub_comp hθ₁ hσ₁) (.wfSub_comp hθ₂ hσ₂)
    (.wfSubEq_compEq hs1 hs2) (.wfSubEq_compEq h1 h2) ht

/-! ### Groupoid Uniqueness of Inverses for `EqTmEq` -/

/-- Left-inverse uniqueness in `EqTmEq`: if `α₁ ≫ α₂ ≡ refl M₂`, then `α₁ ≡ symm α₂`. -/
theorem eqTmEq_eq_symm_of_trans_refl {Γ A M₁ M₂ α₁ α₂}
    (hM₁ : WfTm Γ M₁ A) (hM₂ : WfTm Γ M₂ A)
    (h1 : WfTmEq Γ α₁ M₂ M₁ A) (h2 : WfTmEq Γ α₂ M₁ M₂ A)
    (ht : EqTmEq Γ (.trans M₁ α₁ α₂) (.refl M₂) M₂ M₂ A) :
    EqTmEq Γ α₁ (.symm α₂) M₂ M₁ A := by
  have hs2 : WfTmEq Γ (.symm α₂) M₂ M₁ A := .wfTmEq_symm h2
  have hstep1 : EqTmEq Γ α₁ (.trans M₁ α₁ (.trans M₂ α₂ (.symm α₂))) M₂ M₁ A :=
    .eqTmEq_trans (.eqTmEq_symm (.eqTmEq_trans_id h1))
      (.eqTmEq_trans_cong (.eqTm_refl hM₁) (.eqTmEq_refl h1)
        (.eqTmEq_symm (.eqTmEq_trans_symm h2)))
  have hstep2 : EqTmEq Γ (.trans M₁ α₁ (.trans M₂ α₂ (.symm α₂)))
      (.trans M₂ (.trans M₁ α₁ α₂) (.symm α₂)) M₂ M₁ A :=
    .eqTmEq_symm (.eqTmEq_trans_assoc h1 h2 hs2)
  have hstep3 : EqTmEq Γ (.trans M₂ (.trans M₁ α₁ α₂) (.symm α₂)) (.symm α₂) M₂ M₁ A :=
    .eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl hM₂) ht (.eqTmEq_refl hs2))
      (.eqTmEq_id_trans hs2)
  exact .eqTmEq_trans hstep1 (.eqTmEq_trans hstep2 hstep3)

/-- `symm (refl M) ≡ refl M` in `EqTmEq`. -/
theorem eqTmEq_symm_refl {Γ A M} (hM : WfTm Γ M A) :
    EqTmEq Γ (.symm (.refl M)) (.refl M) M M A :=
  .eqTmEq_symm (eqTmEq_eq_symm_of_trans_refl hM hM (.wfTmEq_refl hM) (.wfTmEq_refl hM)
    (.eqTmEq_id_trans (.wfTmEq_refl hM)))

/-- `symm (symm α) ≡ α` in `EqTmEq`. -/
theorem eqTmEq_symm_symm {Γ A M₁ M₂ α}
    (hM₁ : WfTm Γ M₁ A) (hM₂ : WfTm Γ M₂ A) (hα : WfTmEq Γ α M₁ M₂ A) :
    EqTmEq Γ (.symm (.symm α)) α M₁ M₂ A :=
  .eqTmEq_symm (eqTmEq_eq_symm_of_trans_refl hM₂ hM₁ hα (.wfTmEq_symm hα)
    (.eqTmEq_trans_symm hα))

/-- `symm (trans M₂ α₁ α₂) ≡ trans M₂ (symm α₂) (symm α₁)` in `EqTmEq`. -/
theorem eqTmEq_symm_trans {Γ A M₁ M₂ M₃ α₁ α₂}
    (hM₁ : WfTm Γ M₁ A) (hM₂ : WfTm Γ M₂ A) (hM₃ : WfTm Γ M₃ A)
    (h1 : WfTmEq Γ α₁ M₁ M₂ A) (h2 : WfTmEq Γ α₂ M₂ M₃ A) :
    EqTmEq Γ (.symm (.trans M₂ α₁ α₂)) (.trans M₂ (.symm α₂) (.symm α₁)) M₃ M₁ A := by
  have hs1 : WfTmEq Γ (.symm α₁) M₂ M₁ A := .wfTmEq_symm h1
  have hs2 : WfTmEq Γ (.symm α₂) M₃ M₂ A := .wfTmEq_symm h2
  have ht : EqTmEq Γ (.trans M₁ (.trans M₂ (.symm α₂) (.symm α₁)) (.trans M₂ α₁ α₂))
      (.refl M₃) M₃ M₃ A := by
    have ha1 : EqTmEq Γ (.trans M₁ (.trans M₂ (.symm α₂) (.symm α₁)) (.trans M₂ α₁ α₂))
        (.trans M₂ (.symm α₂) (.trans M₁ (.symm α₁) (.trans M₂ α₁ α₂))) M₃ M₃ A :=
      .eqTmEq_trans_assoc hs2 hs1 (.wfTmEq_trans h1 h2)
    have ha2 : EqTmEq Γ (.trans M₁ (.symm α₁) (.trans M₂ α₁ α₂)) α₂ M₂ M₃ A :=
      .eqTmEq_trans (.eqTmEq_symm (.eqTmEq_trans_assoc hs1 h1 h2))
        (.eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl hM₂) (.eqTmEq_symm_trans h1)
          (.eqTmEq_refl h2)) (.eqTmEq_id_trans h2))
    exact .eqTmEq_trans ha1
      (.eqTmEq_trans (.eqTmEq_trans_cong (.eqTm_refl hM₂) (.eqTmEq_refl hs2) ha2)
        (.eqTmEq_symm_trans h2))
  exact .eqTmEq_symm (eqTmEq_eq_symm_of_trans_refl hM₁ hM₃ (.wfTmEq_trans hs2 hs1)
    (.wfTmEq_trans h1 h2) ht)

/-- `mapEq Δ A δ M₂ M₁ (symm α) ≡ symm (mapEq Δ A δ M₁ M₂ α)` in `EqTmEq`. -/
theorem eqTmEq_mapEq_symm_tm {Γ Δ A θ₁ θ₂ δ M₁ M₂ α}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hδ : WfSubEq Γ δ θ₁ θ₂ Δ)
    (hM₁ : WfTm Γ M₁ (.substTy Δ A θ₁)) (hM₂ : WfTm Γ M₂ (.substTy Δ A θ₁))
    (hα : WfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁)) :
    EqTmEq Γ (.mapEq Δ A δ M₂ M₁ (.symm α)) (.symm (.mapEq Δ A δ M₁ M₂ α))
      (.map Δ A δ M₂) (.map Δ A δ M₁) (.substTy Δ A θ₂) := by
  have hsα : WfTmEq Γ (.symm α) M₂ M₁ (.substTy Δ A θ₁) := .wfTmEq_symm hα
  have ht : EqTmEq Γ (.trans (.map Δ A δ M₁) (.mapEq Δ A δ M₂ M₁ (.symm α))
      (.mapEq Δ A δ M₁ M₂ α)) (.refl (.map Δ A δ M₂))
      (.map Δ A δ M₂) (.map Δ A δ M₂) (.substTy Δ A θ₂) :=
    .eqTmEq_trans (.eqTmEq_symm (.eqTmEq_mapEq_trans_tm hA hδ hsα hα))
      (.eqTmEq_trans (.eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hδ)
          (.eqTm_refl hM₂) (.eqTm_refl hM₂) (.eqTmEq_symm_trans hα))
        (.eqTmEq_mapEq_refl_tm hA hδ hM₂))
  exact eqTmEq_eq_symm_of_trans_refl (.wfTm_map hA hδ hM₁) (.wfTm_map hA hδ hM₂)
    (.wfTmEq_mapEq hA hδ hsα) (.wfTmEq_mapEq hA hδ hα) ht

/-- `map Δ A δ (map Δ A (symm δ) M) ≡ M` in `EqTm`. -/
theorem eqTm_map_map_symm {Γ Δ A θ₁ θ₂ δ M}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ₂ : WfSub Γ θ₂ Δ)
    (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) (hM : WfTm Γ M (.substTy Δ A θ₂)) :
    EqTm Γ (.map Δ A δ (.map Δ A (.symm δ) M)) M (.substTy Δ A θ₂) :=
  .eqTm_trans (.eqTm_symm (.eqTm_map_trans hA (.wfSubEq_symm hδ) hδ hM))
    (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_symm_trans hδ)
        (.eqTm_refl hM))
      (.eqTm_map_refl hθ₂ hA hM))

/-- `map Δ A (symm δ) (map Δ A δ M) ≡ M` in `EqTm`. -/
theorem eqTm_map_symm_map {Γ Δ A θ₁ θ₂ δ M}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ₁ : WfSub Γ θ₁ Δ)
    (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) (hM : WfTm Γ M (.substTy Δ A θ₁)) :
    EqTm Γ (.map Δ A (.symm δ) (.map Δ A δ M)) M (.substTy Δ A θ₁) :=
  .eqTm_trans (.eqTm_symm (.eqTm_map_trans hA hδ (.wfSubEq_symm hδ) hM))
    (.eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_trans_symm hδ)
        (.eqTm_refl hM))
      (.eqTm_map_refl hθ₁ hA hM))

/-- `mapEq Δ A (symm δ) _ _ (mapEq Δ A δ M₁ M₂ α) ≡ α` in `EqTmEq`. -/
theorem eqTmEq_mapEq_symm_mapEq {Γ Δ A θ₁ θ₂ δ M₁ M₂ α}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ₁ : WfSub Γ θ₁ Δ)
    (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) (hM₁ : WfTm Γ M₁ (.substTy Δ A θ₁))
    (hM₂ : WfTm Γ M₂ (.substTy Δ A θ₁)) (hα : WfTmEq Γ α M₁ M₂ (.substTy Δ A θ₁)) :
    EqTmEq Γ (.mapEq Δ A (.symm δ) (.map Δ A δ M₁) (.map Δ A δ M₂) (.mapEq Δ A δ M₁ M₂ α))
      α M₁ M₂ (.substTy Δ A θ₁) := by
  have h1 : EqTmEq Γ (.mapEq Δ A (.trans θ₂ δ (.symm δ)) M₁ M₂ α)
      (.mapEq Δ A (.symm δ) (.map Δ A δ M₁) (.map Δ A δ M₂) (.mapEq Δ A δ M₁ M₂ α))
      (.map Δ A (.trans θ₂ δ (.symm δ)) M₁) (.map Δ A (.trans θ₂ δ (.symm δ)) M₂)
      (.substTy Δ A θ₁) :=
    .eqTmEq_mapEq_trans_sub hA hδ (.wfSubEq_symm hδ) hα
  have h2 : EqTmEq Γ (.mapEq Δ A (.trans θ₂ δ (.symm δ)) M₁ M₂ α)
      (.mapEq Δ A (.refl θ₁) M₁ M₂ α)
      (.map Δ A (.trans θ₂ δ (.symm δ)) M₁) (.map Δ A (.trans θ₂ δ (.symm δ)) M₂)
      (.substTy Δ A θ₁) :=
    .eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_trans_symm hδ)
      (.eqTm_refl hM₁) (.eqTm_refl hM₂) (.eqTmEq_refl hα)
  have hm1 : EqTm Γ (.map Δ A (.trans θ₂ δ (.symm δ)) M₁) M₁ (.substTy Δ A θ₁) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_trans_symm hδ)
        (.eqTm_refl hM₁))
      (.eqTm_map_refl hθ₁ hA hM₁)
  have hm2 : EqTm Γ (.map Δ A (.trans θ₂ δ (.symm δ)) M₂) M₂ (.substTy Δ A θ₁) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_trans_symm hδ)
        (.eqTm_refl hM₂))
      (.eqTm_map_refl hθ₁ hA hM₂)
  have hcomb : EqTmEq Γ
      (.mapEq Δ A (.symm δ) (.map Δ A δ M₁) (.map Δ A δ M₂) (.mapEq Δ A δ M₁ M₂ α))
      (.mapEq Δ A (.refl θ₁) M₁ M₂ α) M₁ M₂ (.substTy Δ A θ₁) :=
    .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm h1) h2)
      (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_substTy hθ₁ hA)) hm1 hm2
  exact .eqTmEq_trans hcomb (.eqTmEq_mapEq_refl_sub hθ₁ hA hα)

/-- `mapEq Δ A δ _ _ (mapEq Δ A (symm δ) M₁ M₂ α) ≡ α` in `EqTmEq`. -/
theorem eqTmEq_mapEq_mapEq_symm {Γ Δ A θ₁ θ₂ δ M₁ M₂ α}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Γ θ₂ Δ)
    (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) (hM₁ : WfTm Γ M₁ (.substTy Δ A θ₂))
    (hM₂ : WfTm Γ M₂ (.substTy Δ A θ₂)) (hα : WfTmEq Γ α M₁ M₂ (.substTy Δ A θ₂)) :
    EqTmEq Γ (.mapEq Δ A δ (.map Δ A (.symm δ) M₁) (.map Δ A (.symm δ) M₂)
      (.mapEq Δ A (.symm δ) M₁ M₂ α)) α M₁ M₂ (.substTy Δ A θ₂) := by
  have h1 := eqTmEq_mapEq_symm_mapEq hΓ hΔ hA hθ₂ (.wfSubEq_symm hδ) hM₁ hM₂ hα
  have h2 : EqTmEq Γ
      (.mapEq Δ A (.symm (.symm δ)) (.map Δ A (.symm δ) M₁) (.map Δ A (.symm δ) M₂)
        (.mapEq Δ A (.symm δ) M₁ M₂ α))
      (.mapEq Δ A δ (.map Δ A (.symm δ) M₁) (.map Δ A (.symm δ) M₂)
        (.mapEq Δ A (.symm δ) M₁ M₂ α))
      (.map Δ A (.symm (.symm δ)) (.map Δ A (.symm δ) M₁))
      (.map Δ A (.symm (.symm δ)) (.map Δ A (.symm δ) M₂)) (.substTy Δ A θ₂) :=
    .eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (eqSubEq_symm_symm hθ₁ hθ₂ hδ)
      (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδ) hM₁))
      (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδ) hM₂))
      (.eqTmEq_refl (.wfTmEq_mapEq hA (.wfSubEq_symm hδ) hα))
  have hm1 : EqTm Γ (.map Δ A (.symm (.symm δ)) (.map Δ A (.symm δ) M₁)) M₁ (.substTy Δ A θ₂) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (eqSubEq_symm_symm hθ₁ hθ₂ hδ)
      (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδ) hM₁))) (eqTm_map_map_symm hΔ hA hθ₂ hδ hM₁)
  have hm2 : EqTm Γ (.map Δ A (.symm (.symm δ)) (.map Δ A (.symm δ) M₂)) M₂ (.substTy Δ A θ₂) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (eqSubEq_symm_symm hθ₁ hθ₂ hδ)
      (.eqTm_refl (.wfTm_map hA (.wfSubEq_symm hδ) hM₂))) (eqTm_map_map_symm hΔ hA hθ₂ hδ hM₂)
  exact .eqTmEq_trans (.eqTmEq_symm (.eqTmEq_conv h2 (.eqCtx_refl hΓ)
    (.eqTy_refl (.wfTy_substTy hθ₂ hA)) hm1 hm2)) h1

/-! ### Typing and Congruence of Derived Syntactic Combinators -/

/-- Typing of `wkEqSub Δ A δ`. -/
theorem wfSubEq_wkEqSub {Γ Δ A θ₁ θ₂ δ}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hδ : WfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) :
    WfSubEq Γ (wkEqSub Δ A δ) (.comp (.ext Δ A) θ₁ (.wk Δ A))
      (.comp (.ext Δ A) θ₂ (.wk Δ A)) Δ :=
  .wfSubEq_compEq hδ (.wfSubEq_refl (.wfSub_wk hΔ hA))

/-- Congruence of `wkEqSub`. -/
theorem eqSubEq_wkEqSub_cong {Γ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂ δ₁ δ₂}
    (hΔ1 : WfCtx Δ₁) (hA1 : WfTy Δ₁ A₁)
    (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hδ : EqSubEq Γ δ₁ δ₂ θ₁ θ₂ (.ext Δ₁ A₁)) :
    EqSubEq Γ (wkEqSub Δ₁ A₁ δ₁) (wkEqSub Δ₂ A₂ δ₂)
      (.comp (.ext Δ₁ A₁) θ₁ (.wk Δ₁ A₁)) (.comp (.ext Δ₁ A₁) θ₂ (.wk Δ₁ A₁)) Δ₁ :=
  .eqSubEq_compEq_cong (.eqCtx_ext hΔ hA) hδ
    (.eqSubEq_conv (.eqSubEq_refl_cong (.eqSub_wk_cong hΔ hA))
      (.eqCtx_refl (.wfCtx_ext hΔ1 hA1)) (.eqCtx_refl hΔ1)
      (.eqSub_refl (.wfSub_wk hΔ1 hA1)) (.eqSub_symm (.eqSub_wk_cong hΔ hA)))

/-- Typing of `liftSub Γ Δ A θ`. -/
theorem wfSub_liftSub {Γ Δ A θ}
    (hΓ : WfCtx Γ) (hA : WfTy Δ A) (hθ : WfSub Γ θ Δ) :
    WfSub (.ext Γ (.substTy Δ A θ)) (liftSub Γ Δ A θ) (.ext Δ A) := by
  have hAθ : WfTy Γ (.substTy Δ A θ) := .wfTy_substTy hθ hA
  have hwk : WfSub (.ext Γ (.substTy Δ A θ)) (.wk Γ (.substTy Δ A θ)) Γ := .wfSub_wk hΓ hAθ
  have hq : WfTm (.ext Γ (.substTy Δ A θ)) (.q Γ (.substTy Δ A θ))
      (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) :=
    .wfTm_conv (.wfTm_q hΓ hAθ) (.eqCtx_refl (.wfCtx_ext hΓ hAθ))
      (.eqTy_substTy_comp hwk hθ hA)
  exact .wfSub_ext (.wfSub_comp hwk hθ) hA hq

/-- Congruence of `liftSub`. -/
theorem eqSub_liftSub_cong {Γ₁ Γ₂ Δ₁ Δ₂ A₁ A₂ θ₁ θ₂}
    (hΓ1 : WfCtx Γ₁) (hA1 : WfTy Δ₁ A₁) (hθ1 : WfSub Γ₁ θ₁ Δ₁)
    (hΓ : EqCtx Γ₁ Γ₂) (hΔ : EqCtx Δ₁ Δ₂) (hA : EqTy Δ₁ A₁ A₂)
    (hθ : EqSub Γ₁ θ₁ θ₂ Δ₁) :
    EqSub (.ext Γ₁ (.substTy Δ₁ A₁ θ₁)) (liftSub Γ₁ Δ₁ A₁ θ₁) (liftSub Γ₂ Δ₂ A₂ θ₂)
      (.ext Δ₁ A₁) := by
  have hAθ1 : WfTy Γ₁ (.substTy Δ₁ A₁ θ₁) := .wfTy_substTy hθ1 hA1
  have hAθ : EqTy Γ₁ (.substTy Δ₁ A₁ θ₁) (.substTy Δ₂ A₂ θ₂) := .eqTy_substTy_cong hΔ hθ hA
  have hwk1 : WfSub (.ext Γ₁ (.substTy Δ₁ A₁ θ₁)) (.wk Γ₁ (.substTy Δ₁ A₁ θ₁)) Γ₁ :=
    .wfSub_wk hΓ1 hAθ1
  have hwk : EqSub (.ext Γ₁ (.substTy Δ₁ A₁ θ₁))
      (.wk Γ₁ (.substTy Δ₁ A₁ θ₁)) (.wk Γ₂ (.substTy Δ₂ A₂ θ₂)) Γ₁ :=
    .eqSub_wk_cong hΓ hAθ
  have hq : EqTm (.ext Γ₁ (.substTy Δ₁ A₁ θ₁))
      (.q Γ₁ (.substTy Δ₁ A₁ θ₁)) (.q Γ₂ (.substTy Δ₂ A₂ θ₂))
      (.substTy Δ₁ A₁ (.comp Γ₁ (.wk Γ₁ (.substTy Δ₁ A₁ θ₁)) θ₁)) :=
    .eqTm_conv (.eqTm_q_cong hΓ hAθ) (.eqCtx_refl (.wfCtx_ext hΓ1 hAθ1))
      (.eqTy_substTy_comp hwk1 hθ1 hA1)
  exact .eqSub_ext_cong hΔ hA (.eqSub_comp_cong hΓ hwk hθ) hq

/-- Typing of `subSingle Γ A a`. -/
theorem wfSub_subSingle {Γ A a} (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha : WfTm Γ a A) :
    WfSub Γ (subSingle Γ A a) (.ext Γ A) :=
  .wfSub_ext (.wfSub_id hΓ) hA (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))

/-- Congruence of `subSingle`. -/
theorem eqSub_subSingle_cong {Γ₁ Γ₂ A₁ A₂ a₁ a₂}
    (hΓ1 : WfCtx Γ₁) (hA1 : WfTy Γ₁ A₁)
    (hΓ : EqCtx Γ₁ Γ₂) (hA : EqTy Γ₁ A₁ A₂) (ha : EqTm Γ₁ a₁ a₂ A₁) :
    EqSub Γ₁ (subSingle Γ₁ A₁ a₁) (subSingle Γ₂ A₂ a₂) (.ext Γ₁ A₁) :=
  .eqSub_ext_cong hΓ hA (.eqSub_id_cong hΓ)
    (.eqTm_conv ha (.eqCtx_refl hΓ1) (.eqTy_symm (.eqTy_substTy_id hA1)))

/-- Typing of `subEqSingle Γ A a₁ a₂ α`. -/
theorem wfSubEq_subEqSingle {Γ A a₁ a₂ α}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha₁ : WfTm Γ a₁ A) (ha₂ : WfTm Γ a₂ A)
    (hα : WfTmEq Γ α a₁ a₂ A) :
    WfSubEq Γ (subEqSingle Γ A a₁ a₂ α) (subSingle Γ A a₁) (subSingle Γ A a₂) (.ext Γ A) := by
  have h1 : WfTm Γ a₁ (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha₁ (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have h2 : WfTm Γ a₂ (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha₂ (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have hm : EqTm Γ (.map Γ A (.refl (.id Γ)) a₁) a₁ A :=
    .eqTm_conv (.eqTm_map_refl (.wfSub_id hΓ) hA h1) (.eqCtx_refl hΓ) (.eqTy_substTy_id hA)
  have hα' : WfTmEq Γ α (.map Γ A (.refl (.id Γ)) a₁) a₂ (.substTy Γ A (.id Γ)) :=
    .wfTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
      (.eqTm_symm hm) (.eqTm_refl ha₂)
  exact .wfSubEq_extEq hA (.wfSubEq_refl (.wfSub_id hΓ)) h1 h2 hα'

/-- Congruence of `subEqSingle`. -/
theorem eqSubEq_subEqSingle_cong {Γ₁ Γ₂ A₁ A₂ a₁ a₁' a₂ a₂' α₁ α₂}
    (hΓ1 : WfCtx Γ₁) (hA1 : WfTy Γ₁ A₁) (ha1 : WfTm Γ₁ a₁ A₁) (ha2 : WfTm Γ₁ a₂ A₁)
    (hΓ : EqCtx Γ₁ Γ₂) (hA : EqTy Γ₁ A₁ A₂)
    (he1 : EqTm Γ₁ a₁ a₁' A₁) (he2 : EqTm Γ₁ a₂ a₂' A₁) (hα : EqTmEq Γ₁ α₁ α₂ a₁ a₂ A₁) :
    EqSubEq Γ₁ (subEqSingle Γ₁ A₁ a₁ a₂ α₁) (subEqSingle Γ₂ A₂ a₁' a₂' α₂)
      (subSingle Γ₁ A₁ a₁) (subSingle Γ₁ A₁ a₂) (.ext Γ₁ A₁) := by
  have h1 : WfTm Γ₁ a₁ (.substTy Γ₁ A₁ (.id Γ₁)) :=
    .wfTm_conv ha1 (.eqCtx_refl hΓ1) (.eqTy_symm (.eqTy_substTy_id hA1))
  have hm : EqTm Γ₁ (.map Γ₁ A₁ (.refl (.id Γ₁)) a₁) a₁ A₁ :=
    .eqTm_conv (.eqTm_map_refl (.wfSub_id hΓ1) hA1 h1) (.eqCtx_refl hΓ1) (.eqTy_substTy_id hA1)
  have hα' : EqTmEq Γ₁ α₁ α₂ (.map Γ₁ A₁ (.refl (.id Γ₁)) a₁) a₂ (.substTy Γ₁ A₁ (.id Γ₁)) :=
    .eqTmEq_conv hα (.eqCtx_refl hΓ1) (.eqTy_symm (.eqTy_substTy_id hA1))
      (.eqTm_symm hm) (.eqTm_refl ha2)
  exact .eqSubEq_extEq_cong hΓ hA
    (.eqTm_conv he1 (.eqCtx_refl hΓ1) (.eqTy_symm (.eqTy_substTy_id hA1)))
    (.eqTm_conv he2 (.eqCtx_refl hΓ1) (.eqTy_symm (.eqTy_substTy_id hA1)))
    (.eqSubEq_conv (.eqSubEq_refl_cong (.eqSub_id_cong hΓ)) (.eqCtx_refl hΓ1) (.eqCtx_refl hΓ1)
      (.eqSub_refl (.wfSub_id hΓ1)) (.eqSub_symm (.eqSub_id_cong hΓ))) hα'

/-- Typing of `arrTy Γ A B`. -/
theorem wfTy_arrTy {Γ A B} (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy Γ B) :
    WfTy Γ (arrTy Γ A B) :=
  .wfTy_pi hA (.wfTy_substTy (.wfSub_wk hΓ hA) hB)

/-- Typing of `wkApp Γ A B f`. -/
theorem wfTm_wkApp {Γ A B f}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (hB : WfTy (.ext Γ A) B) (hf : WfTm Γ f (.pi A B)) :
    WfTm (.ext Γ A) (wkApp Γ A B f) B := by
  have hΓA : WfCtx (.ext Γ A) := .wfCtx_ext hΓ hA
  have hwk : WfSub (.ext Γ A) (.wk Γ A) Γ := .wfSub_wk hΓ hA
  have hAwk : WfTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) := .wfTy_substTy hwk hA
  have hlift : WfSub (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
      (liftSub (.ext Γ A) Γ A (.wk Γ A)) (.ext Γ A) := wfSub_liftSub hΓA hA hwk
  have hBlift : WfTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
      (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A))) :=
    .wfTy_substTy hlift hB
  have hfwk : WfTm (.ext Γ A) (.substTm Γ (.pi A B) f (.wk Γ A))
      (.pi (.substTy Γ A (.wk Γ A)) (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))) :=
    .wfTm_conv (.wfTm_substTm hwk (.wfTy_pi hA hB) hf) (.eqCtx_refl hΓA)
      (.eqTy_pi_subst hwk hA hB)
  have hq : WfTm (.ext Γ A) (.q Γ A) (.substTy Γ A (.wk Γ A)) := .wfTm_q hΓ hA
  have happ := Judge.wfTm_app hAwk hBlift hfwk hq
  -- Show `subSingle (.ext Γ A) A[wk] q ≫ liftSub (.ext Γ A) Γ A wk ≡ id (.ext Γ A)`
  have hcomp_eq : EqSub (.ext Γ A)
      (.comp (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))
        (liftSub (.ext Γ A) Γ A (.wk Γ A)))
      (.id (.ext Γ A)) (.ext Γ A) := by
    have hsubQ : WfSub (.ext Γ A) (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))
        (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A))) := wfSub_subSingle hΓA hAwk hq
    have hwk2 : WfSub (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.ext Γ A) := .wfSub_wk hΓA hAwk
    have hq2 : WfTm (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.q (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy Γ A (.comp (.ext Γ A) (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.wk Γ A))) :=
      .wfTm_conv (.wfTm_q hΓA hAwk) (.eqCtx_refl (.wfCtx_ext hΓA hAwk))
        (.eqTy_substTy_comp hwk2 hwk hA)
    have hstep1 := Judge.eqSub_ext_comp hsubQ (.wfSub_comp hwk2 hwk) hA hq2
    have hfst : EqSub (.ext Γ A)
        (.comp (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))
          (.comp (.ext Γ A) (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.wk Γ A)))
        (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A)) Γ :=
      .eqSub_trans (.eqSub_symm (.eqSub_comp_assoc hsubQ hwk2 hwk))
        (.eqSub_comp_cong (.eqCtx_refl hΓA)
          (.eqSub_ext_wk (.wfSub_id hΓA) hAwk
            (.wfTm_conv hq (.eqCtx_refl hΓA) (.eqTy_symm (.eqTy_substTy_id hAwk))))
          (.eqSub_refl hwk))
    have hsnd1 : EqTm (.ext Γ A)
        (.substTm (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (.substTy Γ A (.comp (.ext Γ A) (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.wk Γ A)))
          (.q (.ext Γ A) (.substTy Γ A (.wk Γ A)))
          (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)))
        (.q Γ A) (.substTy Γ A (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A))) := by
      have hconv1 : EqTm (.ext Γ A)
          (.substTm (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (.substTy Γ A (.comp (.ext Γ A) (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.wk Γ A)))
            (.q (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)))
          (.substTm (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A))
              (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))))
            (.q (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A)))
          (.substTy (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.id (.ext Γ A))) :=
        .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl (.wfCtx_ext hΓA hAwk))
            (.eqTy_symm (.eqTy_substTy_comp hwk2 hwk hA)) (.eqSub_refl hsubQ) (.eqTm_refl hq2))
          (.eqCtx_refl hΓA)
          (.eqTy_trans (.eqTy_substTy_comp hsubQ (.wfSub_comp hwk2 hwk) hA)
            (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) hfst (.eqTy_refl hA))
              (.eqTy_symm (.eqTy_substTy_comp (.wfSub_id hΓA) hwk hA))))
      have hqext := Judge.eqTm_q_ext (.wfSub_id hΓA) hAwk
        (.wfTm_conv hq (.eqCtx_refl hΓA) (.eqTy_symm (.eqTy_substTy_id hAwk)))
      exact .eqTm_conv (.eqTm_trans hconv1 hqext) (.eqCtx_refl hΓA)
        (.eqTy_substTy_comp (.wfSub_id hΓA) hwk hA)
    have hq_id : EqTm (.ext Γ A)
        (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.id (.ext Γ A)))
        (.q Γ A) (.substTy Γ A (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A))) :=
      .eqTm_conv (.eqTm_substTm_id hAwk hq) (.eqCtx_refl hΓA)
        (.eqTy_symm (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_id_comp hwk)
          (.eqTy_refl hA)) (.eqTy_refl hAwk)))
    have hstep2 : EqSub (.ext Γ A)
        (.ext Γ A
          (.comp (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))
            (.comp (.ext Γ A) (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.wk Γ A)))
          (.substTm (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (.substTy Γ A (.comp (.ext Γ A) (.wk (.ext Γ A) (.substTy Γ A (.wk Γ A))) (.wk Γ A)))
            (.q (.ext Γ A) (.substTy Γ A (.wk Γ A)))
            (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))))
        (.ext Γ A (.comp (.ext Γ A) (.id (.ext Γ A)) (.wk Γ A))
          (.substTm (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A) (.id (.ext Γ A))))
        (.ext Γ A) :=
      .eqSub_ext_cong (.eqCtx_refl hΓ) (.eqTy_refl hA) hfst
        (.eqTm_conv (.eqTm_trans hsnd1 (.eqTm_symm hq_id)) (.eqCtx_refl hΓA)
          (.eqTy_substTy_cong (.eqCtx_refl hΓ) (.eqSub_symm hfst) (.eqTy_refl hA)))
    exact .eqSub_trans hstep1 (.eqSub_trans hstep2 (.eqSub_ext_eta hA (.wfSub_id hΓA)))
  have hty : EqTy (.ext Γ A)
      (.substTy (.ext (.ext Γ A) (.substTy Γ A (.wk Γ A)))
        (.substTy (.ext Γ A) B (liftSub (.ext Γ A) Γ A (.wk Γ A)))
        (subSingle (.ext Γ A) (.substTy Γ A (.wk Γ A)) (.q Γ A))) B :=
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hΓA hAwk hq) hlift hB)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΓA) hcomp_eq (.eqTy_refl hB))
        (.eqTy_substTy_id hB))
  exact .wfTm_conv happ (.eqCtx_refl hΓA) hty

private lemma wfTm_q_empty_univ : WfTm (.ext .empty .univ) (.q .empty .univ) .univ :=
  .wfTm_conv (.wfTm_q .wfCtx_empty (.wfTy_univ .wfCtx_empty))
    (.eqCtx_refl (.wfCtx_ext .wfCtx_empty (.wfTy_univ .wfCtx_empty)))
    (.eqTy_univ_subst (.wfSub_wk .wfCtx_empty (.wfTy_univ .wfCtx_empty)))

private lemma wfTm_univ_emp {Γ a} (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) :
    WfTm Γ a (.substTy .empty .univ (.emp Γ)) :=
  .wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))

private lemma wfSubEq_extEq_univ {Γ a b α}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ) (hα : WfTmEq Γ α a b .univ) :
    WfSubEq Γ (.extEq .empty .univ a b (.empEq Γ) α)
      (.ext .empty .univ (.emp Γ) a) (.ext .empty .univ (.emp Γ) b) (.ext .empty .univ) :=
  .wfSubEq_extEq (.wfTy_univ .wfCtx_empty) (.wfSubEq_empEq hΓ)
    (wfTm_univ_emp hΓ ha) (wfTm_univ_emp hΓ hb)
    (.wfTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) ha)) (.eqTm_refl hb))

private lemma eqSubEq_extEq_univ_cong {Γ a₁ a₂ b₁ b₂ α₁ α₂}
    (hΓ : WfCtx Γ) (ha₁ : WfTm Γ a₁ .univ) (hb₁ : WfTm Γ b₁ .univ)
    (ha : EqTm Γ a₁ a₂ .univ) (hb : EqTm Γ b₁ b₂ .univ)
    (hα : EqTmEq Γ α₁ α₂ a₁ b₁ .univ) :
    EqSubEq Γ (.extEq .empty .univ a₁ b₁ (.empEq Γ) α₁)
      (.extEq .empty .univ a₂ b₂ (.empEq Γ) α₂)
      (.ext .empty .univ (.emp Γ) a₁) (.ext .empty .univ (.emp Γ) b₁) (.ext .empty .univ) :=
  .eqSubEq_extEq_cong (.eqCtx_refl .wfCtx_empty) (.eqTy_refl (.wfTy_univ .wfCtx_empty))
    (.eqTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ))))
    (.eqTm_conv hb (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ))))
    (.eqSubEq_refl (.wfSubEq_empEq hΓ))
    (.eqTmEq_conv hα (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_univ_subst (.wfSub_emp hΓ)))
      (.eqTm_symm (.eqTm_map_univ (.wfSubEq_empEq hΓ) ha₁)) (.eqTm_refl hb₁))

/-- Helper: `(El (q • U))[ext • U (emp Γ) a] ≡ El a`. -/
theorem eqTy_el_q_ext {Γ a} (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) :
    EqTy Γ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) (.el a) := by
  have hU : WfTy .empty .univ := .wfTy_univ .wfCtx_empty
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty hU
  have ha' := wfTm_univ_emp hΓ ha
  have hex : WfSub Γ (.ext .empty .univ (.emp Γ) a) (.ext .empty .univ) :=
    .wfSub_ext (.wfSub_emp hΓ) hU ha'
  have hqext : EqTm Γ (.substTm (.ext .empty .univ) .univ (.q .empty .univ)
      (.ext .empty .univ (.emp Γ) a)) a .univ := by
    have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hEU)
      (.eqTy_symm (.eqTy_univ_subst (.wfSub_wk .wfCtx_empty hU))) (.eqSub_refl hex)
      (.eqTm_refl wfTm_q_empty_univ)
    have h2 := Judge.eqTm_q_ext (.wfSub_emp hΓ) hU ha'
    exact .eqTm_conv (.eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hΓ)
      (.eqTy_substTy_cong (.eqCtx_refl hEU) (.eqSub_refl hex)
        (.eqTy_symm (.eqTy_univ_subst (.wfSub_wk .wfCtx_empty hU)))))
      (.eqTm_conv h2 (.eqCtx_refl hΓ)
        (.eqTy_trans (.eqTy_univ_subst (.wfSub_emp hΓ))
          (.eqTy_symm (.eqTy_trans (.eqTy_substTy_comp hex (.wfSub_wk .wfCtx_empty hU) hU)
            (.eqTy_univ_subst (.wfSub_comp hex (.wfSub_wk .wfCtx_empty hU))))))))
      (.eqCtx_refl hΓ)
      (.eqTy_trans (.eqTy_substTy_comp hex (.wfSub_wk .wfCtx_empty hU) hU)
        (.eqTy_univ_subst (.wfSub_comp hex (.wfSub_wk .wfCtx_empty hU))))
  exact .eqTy_trans (.eqTy_el_subst hex wfTm_q_empty_univ) (.eqTy_el_cong hqext)

/-- Typing of `coeU Γ a b α M`. -/
theorem wfTm_coeU {Γ a b α M}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ)
    (hα : WfTmEq Γ α a b .univ) (hM : WfTm Γ M (.el a)) :
    WfTm Γ (coeU Γ a b α M) (.el b) := by
  have hδ := wfSubEq_extEq_univ hΓ ha hb hα
  have hM' : WfTm Γ M (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTm_conv hM (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
  exact .wfTm_conv (.wfTm_map (.wfTy_el wfTm_q_empty_univ) hδ hM')
    (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ hb)

/-- Typing of `coeUEq Γ a b α M₁ M₂ β`. -/
theorem wfTmEq_coeUEq {Γ a b α M₁ M₂ β}
    (hΓ : WfCtx Γ) (ha : WfTm Γ a .univ) (hb : WfTm Γ b .univ)
    (hα : WfTmEq Γ α a b .univ) (hM₁ : WfTm Γ M₁ (.el a)) (hM₂ : WfTm Γ M₂ (.el a))
    (hβ : WfTmEq Γ β M₁ M₂ (.el a)) :
    WfTmEq Γ (coeUEq Γ a b α M₁ M₂ β) (coeU Γ a b α M₁) (coeU Γ a b α M₂) (.el b) := by
  have hδ := wfSubEq_extEq_univ hΓ ha hb hα
  have hβ' : WfTmEq Γ β M₁ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a)) :=
    .wfTmEq_conv hβ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha))
      (.eqTm_refl hM₁) (.eqTm_refl hM₂)
  have hm := Judge.wfTmEq_mapEq (.wfTy_el wfTm_q_empty_univ) hδ hβ'
  have h1 : WfTm Γ (coeU Γ a b α M₁) (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) b)) :=
    .wfTm_map (.wfTy_el wfTm_q_empty_univ) hδ
      (.wfTm_conv hM₁ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha)))
  have h2 : WfTm Γ (coeU Γ a b α M₂) (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) b)) :=
    .wfTm_map (.wfTy_el wfTm_q_empty_univ) hδ
      (.wfTm_conv hM₂ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha)))
  exact .wfTmEq_conv hm (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ hb) (.eqTm_refl h1) (.eqTm_refl h2)

/-- Congruence of `coeU`. -/
theorem eqTm_coeU_cong {Γ a₁ a₂ b₁ b₂ α₁ α₂ M₁ M₂}
    (hΓ : WfCtx Γ) (ha₁ : WfTm Γ a₁ .univ) (hb₁ : WfTm Γ b₁ .univ)
    (ha : EqTm Γ a₁ a₂ .univ) (hb : EqTm Γ b₁ b₂ .univ)
    (hα : EqTmEq Γ α₁ α₂ a₁ b₁ .univ) (hM : EqTm Γ M₁ M₂ (.el a₁)) :
    EqTm Γ (coeU Γ a₁ b₁ α₁ M₁) (coeU Γ a₂ b₂ α₂ M₂) (.el b₁) := by
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty (.wfTy_univ .wfCtx_empty)
  have hδ := eqSubEq_extEq_univ_cong hΓ ha₁ hb₁ ha hb hα
  have hM' : EqTm Γ M₁ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a₁)) :=
    .eqTm_conv hM (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha₁))
  exact .eqTm_conv (.eqTm_map_cong (.eqCtx_refl hEU)
    (.eqTy_refl (.wfTy_el wfTm_q_empty_univ)) hδ hM') (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ hb₁)

/-- Congruence of `coeUEq`. -/
theorem eqTmEq_coeUEq_cong {Γ a₁ a₂ b₁ b₂ α₁ α₂ M₁ M₁' M₂ M₂' β₁ β₂}
    (hΓ : WfCtx Γ) (ha₁ : WfTm Γ a₁ .univ) (hb₁ : WfTm Γ b₁ .univ)
    (hM1 : WfTm Γ M₁ (.el a₁)) (hM2 : WfTm Γ M₂ (.el a₁))
    (hα1 : WfTmEq Γ α₁ a₁ b₁ .univ)
    (ha : EqTm Γ a₁ a₂ .univ) (hb : EqTm Γ b₁ b₂ .univ)
    (hα : EqTmEq Γ α₁ α₂ a₁ b₁ .univ)
    (hm1 : EqTm Γ M₁ M₁' (.el a₁)) (hm2 : EqTm Γ M₂ M₂' (.el a₁))
    (hβ : EqTmEq Γ β₁ β₂ M₁ M₂ (.el a₁)) :
    EqTmEq Γ (coeUEq Γ a₁ b₁ α₁ M₁ M₂ β₁) (coeUEq Γ a₂ b₂ α₂ M₁' M₂' β₂)
      (coeU Γ a₁ b₁ α₁ M₁) (coeU Γ a₁ b₁ α₁ M₂) (.el b₁) := by
  have hEU : WfCtx (.ext .empty .univ) := .wfCtx_ext .wfCtx_empty (.wfTy_univ .wfCtx_empty)
  have hδ := eqSubEq_extEq_univ_cong hΓ ha₁ hb₁ ha hb hα
  have hm1' : EqTm Γ M₁ M₁' (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a₁)) :=
    .eqTm_conv hm1 (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha₁))
  have hm2' : EqTm Γ M₂ M₂' (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a₁)) :=
    .eqTm_conv hm2 (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha₁))
  have hβ' : EqTmEq Γ β₁ β₂ M₁ M₂ (.substTy (.ext .empty .univ) (.el (.q .empty .univ))
      (.ext .empty .univ (.emp Γ) a₁)) :=
    .eqTmEq_conv hβ (.eqCtx_refl hΓ) (.eqTy_symm (eqTy_el_q_ext hΓ ha₁))
      (.eqTm_refl hM1) (.eqTm_refl hM2)
  have hme := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hEU)
    (.eqTy_refl (.wfTy_el wfTm_q_empty_univ)) hδ hm1' hm2' hβ'
  have hc1 := Judge.wfTm_conv (wfTm_coeU hΓ ha₁ hb₁ hα1 hM1) (.eqCtx_refl hΓ)
    (.eqTy_symm (eqTy_el_q_ext hΓ hb₁))
  have hc2 := Judge.wfTm_conv (wfTm_coeU hΓ ha₁ hb₁ hα1 hM2) (.eqCtx_refl hΓ)
    (.eqTy_symm (eqTy_el_q_ext hΓ hb₁))
  exact .eqTmEq_conv hme (.eqCtx_refl hΓ) (eqTy_el_q_ext hΓ hb₁) (.eqTm_refl hc1) (.eqTm_refl hc2)

/-! ### Derived Combinator Equations -/

/-- `wkEqSub Δ A (refl θ) ≡ refl (comp (Δ, A) θ (wk Δ A))`. -/
theorem eqSubEq_wkEqSub_refl {Γ Δ A θ}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ : WfSub Γ θ (.ext Δ A)) :
    EqSubEq Γ (wkEqSub Δ A (.refl θ)) (.refl (.comp (.ext Δ A) θ (.wk Δ A)))
      (.comp (.ext Δ A) θ (.wk Δ A)) (.comp (.ext Δ A) θ (.wk Δ A)) Δ :=
  .eqSubEq_compEq_refl hθ (.wfSub_wk hΔ hA)

/-- `wkEqSub Δ A (trans θ₂ δ₁ δ₂) ≡ trans (θ₂ ≫ wk) (wkEqSub Δ A δ₁) (wkEqSub Δ A δ₂)`. -/
theorem eqSubEq_wkEqSub_trans {Γ Δ A θ₁ θ₂ θ₃ δ₁ δ₂}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A)
    (h1 : WfSubEq Γ δ₁ θ₁ θ₂ (.ext Δ A)) (h2 : WfSubEq Γ δ₂ θ₂ θ₃ (.ext Δ A)) :
    EqSubEq Γ (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
      (.trans (.comp (.ext Δ A) θ₂ (.wk Δ A)) (wkEqSub Δ A δ₁) (wkEqSub Δ A δ₂))
      (.comp (.ext Δ A) θ₁ (.wk Δ A)) (.comp (.ext Δ A) θ₃ (.wk Δ A)) Δ := by
  have hwk := Judge.wfSub_wk hΔ hA
  have hrwk := Judge.wfSubEq_refl hwk
  have h0 : EqSubEq Γ (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
      (.compEq (.ext Δ A) (.trans θ₂ δ₁ δ₂) (.trans (.wk Δ A) (.refl (.wk Δ A)) (.refl (.wk Δ A))))
      (.comp (.ext Δ A) θ₁ (.wk Δ A)) (.comp (.ext Δ A) θ₃ (.wk Δ A)) Δ :=
    .eqSubEq_compEq_cong (.eqCtx_refl (.wfCtx_ext hΔ hA))
      (.eqSubEq_refl (.wfSubEq_trans h1 h2)) (.eqSubEq_symm (.eqSubEq_id_trans hrwk))
  exact .eqSubEq_trans h0 (.eqSubEq_compEq_interchange h1 h2 hrwk hrwk)

/-- `wkEqSub Δ A (symm δ) ≡ symm (wkEqSub Δ A δ)`. -/
theorem eqSubEq_wkEqSub_symm {Γ Δ A θ₁ θ₂ δ}
    (hΔ : WfCtx Δ) (hA : WfTy Δ A)
    (hθ₁ : WfSub Γ θ₁ (.ext Δ A)) (hθ₂ : WfSub Γ θ₂ (.ext Δ A))
    (hδ : WfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) :
    EqSubEq Γ (wkEqSub Δ A (.symm δ)) (.symm (wkEqSub Δ A δ))
      (.comp (.ext Δ A) θ₂ (.wk Δ A)) (.comp (.ext Δ A) θ₁ (.wk Δ A)) Δ := by
  have hwk := Judge.wfSub_wk hΔ hA
  exact .eqSubEq_trans (.eqSubEq_compEq_cong (.eqCtx_refl (.wfCtx_ext hΔ hA))
      (.eqSubEq_refl (.wfSubEq_symm hδ)) (.eqSubEq_symm (eqSubEq_symm_refl hwk)))
    (eqSubEq_compEq_symm (.wfCtx_ext hΔ hA) hθ₁ hθ₂ hwk hwk hδ (.wfSubEq_refl hwk))

/-- `liftSub Γ Δ A θ ≫ wk Δ A ≡ wk Γ A[θ] ≫ θ`. -/
theorem eqSub_liftSub_wk {Γ Δ A θ}
    (hΓ : WfCtx Γ) (hA : WfTy Δ A) (hθ : WfSub Γ θ Δ) :
    EqSub (.ext Γ (.substTy Δ A θ)) (.comp (.ext Δ A) (liftSub Γ Δ A θ) (.wk Δ A))
      (.comp Γ (.wk Γ (.substTy Δ A θ)) θ) Δ := by
  have hAθ : WfTy Γ (.substTy Δ A θ) := .wfTy_substTy hθ hA
  have hwk : WfSub (.ext Γ (.substTy Δ A θ)) (.wk Γ (.substTy Δ A θ)) Γ := .wfSub_wk hΓ hAθ
  have hq : WfTm (.ext Γ (.substTy Δ A θ)) (.q Γ (.substTy Δ A θ))
      (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) :=
    .wfTm_conv (.wfTm_q hΓ hAθ) (.eqCtx_refl (.wfCtx_ext hΓ hAθ)) (.eqTy_substTy_comp hwk hθ hA)
  exact .eqSub_ext_wk (.wfSub_comp hwk hθ) hA hq

/-- `subSingle Γ A a ≫ wk Γ A ≡ id Γ`. -/
theorem eqSub_subSingle_wk {Γ A a}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha : WfTm Γ a A) :
    EqSub Γ (.comp (.ext Γ A) (subSingle Γ A a) (.wk Γ A)) (.id Γ) Γ :=
  .eqSub_ext_wk (.wfSub_id hΓ) hA
    (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))

/-- `subSingle Γ A[θ] a ≫ liftSub Γ Δ A θ ≡ ext Δ A θ a`. -/
theorem eqSub_subSingle_comp_liftSub {Γ Δ A θ a}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ : WfSub Γ θ Δ)
    (ha : WfTm Γ a (.substTy Δ A θ)) :
    EqSub Γ (.comp (.ext Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a) (liftSub Γ Δ A θ))
      (.ext Δ A θ a) (.ext Δ A) := by
  have hAθ : WfTy Γ (.substTy Δ A θ) := .wfTy_substTy hθ hA
  have hsubA : WfSub Γ (subSingle Γ (.substTy Δ A θ) a) (.ext Γ (.substTy Δ A θ)) :=
    wfSub_subSingle hΓ hAθ ha
  have hwk : WfSub (.ext Γ (.substTy Δ A θ)) (.wk Γ (.substTy Δ A θ)) Γ := .wfSub_wk hΓ hAθ
  have hq : WfTm (.ext Γ (.substTy Δ A θ)) (.q Γ (.substTy Δ A θ))
      (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) :=
    .wfTm_conv (.wfTm_q hΓ hAθ) (.eqCtx_refl (.wfCtx_ext hΓ hAθ)) (.eqTy_substTy_comp hwk hθ hA)
  have h1 := Judge.eqSub_ext_comp hsubA (.wfSub_comp hwk hθ) hA hq
  have hfst : EqSub Γ
      (.comp (.ext Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a)
        (.comp Γ (.wk Γ (.substTy Δ A θ)) θ)) θ Δ :=
    .eqSub_trans (.eqSub_symm (.eqSub_comp_assoc hsubA hwk hθ))
      (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓ) (eqSub_subSingle_wk hΓ hAθ ha)
          (.eqSub_refl hθ))
        (.eqSub_id_comp hθ))
  have hsnd : EqTm Γ
      (.substTm (.ext Γ (.substTy Δ A θ))
        (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))
        (.q Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a))
      a (.substTy Δ A
        (.comp (.ext Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a)
          (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))) := by
    have hqconv : EqTm Γ
        (.substTm (.ext Γ (.substTy Δ A θ))
          (.substTy Δ A (.comp Γ (.wk Γ (.substTy Δ A θ)) θ))
          (.q Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a))
        (.substTm (.ext Γ (.substTy Δ A θ))
          (.substTy Γ (.substTy Δ A θ) (.wk Γ (.substTy Δ A θ)))
          (.q Γ (.substTy Δ A θ)) (subSingle Γ (.substTy Δ A θ) a))
        (.substTy Γ (.substTy Δ A θ) (.id Γ)) :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl (.wfCtx_ext hΓ hAθ))
          (.eqTy_symm (.eqTy_substTy_comp hwk hθ hA)) (.eqSub_refl hsubA) (.eqTm_refl hq))
        (.eqCtx_refl hΓ)
        (.eqTy_trans (.eqTy_substTy_comp hsubA (.wfSub_comp hwk hθ) hA)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΔ) hfst (.eqTy_refl hA))
            (.eqTy_symm (.eqTy_substTy_id hAθ))))
    have hqext := Judge.eqTm_q_ext (.wfSub_id hΓ) hAθ
      (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hAθ)))
    exact .eqTm_conv (.eqTm_trans hqconv hqext) (.eqCtx_refl hΓ)
      (.eqTy_trans (.eqTy_substTy_id hAθ)
        (.eqTy_substTy_cong (.eqCtx_refl hΔ) (.eqSub_symm hfst) (.eqTy_refl hA)))
  exact .eqSub_trans h1 (.eqSub_ext_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) hfst hsnd)

/-- `ext Δ A θ a ≫ liftSub Δ Ξ B σ ≡ ext Ξ B (θ ≫ σ) a`. -/
theorem eqSub_ext_comp_liftSub {Γ Δ Ξ B θ σ a}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hΞ : WfCtx Ξ) (hB : WfTy Ξ B)
    (hθ : WfSub Γ θ Δ) (hσ : WfSub Δ σ Ξ)
    (ha : WfTm Γ a (.substTy Δ (.substTy Ξ B σ) θ)) :
    EqSub Γ (.comp (.ext Δ (.substTy Ξ B σ)) (.ext Δ (.substTy Ξ B σ) θ a) (liftSub Δ Ξ B σ))
      (.ext Ξ B (.comp Δ θ σ) a) (.ext Ξ B) := by
  have hBσ : WfTy Δ (.substTy Ξ B σ) := .wfTy_substTy hσ hB
  have hex : WfSub Γ (.ext Δ (.substTy Ξ B σ) θ a) (.ext Δ (.substTy Ξ B σ)) :=
    .wfSub_ext hθ hBσ ha
  have hwk : WfSub (.ext Δ (.substTy Ξ B σ)) (.wk Δ (.substTy Ξ B σ)) Δ := .wfSub_wk hΔ hBσ
  have hq : WfTm (.ext Δ (.substTy Ξ B σ)) (.q Δ (.substTy Ξ B σ))
      (.substTy Ξ B (.comp Δ (.wk Δ (.substTy Ξ B σ)) σ)) :=
    .wfTm_conv (.wfTm_q hΔ hBσ) (.eqCtx_refl (.wfCtx_ext hΔ hBσ)) (.eqTy_substTy_comp hwk hσ hB)
  have h1 := Judge.eqSub_ext_comp hex (.wfSub_comp hwk hσ) hB hq
  have hfst : EqSub Γ
      (.comp (.ext Δ (.substTy Ξ B σ)) (.ext Δ (.substTy Ξ B σ) θ a)
        (.comp Δ (.wk Δ (.substTy Ξ B σ)) σ))
      (.comp Δ θ σ) Ξ :=
    .eqSub_trans (.eqSub_symm (.eqSub_comp_assoc hex hwk hσ))
      (.eqSub_comp_cong (.eqCtx_refl hΔ) (.eqSub_ext_wk hθ hBσ ha) (.eqSub_refl hσ))
  have hsnd : EqTm Γ
      (.substTm (.ext Δ (.substTy Ξ B σ))
        (.substTy Ξ B (.comp Δ (.wk Δ (.substTy Ξ B σ)) σ))
        (.q Δ (.substTy Ξ B σ)) (.ext Δ (.substTy Ξ B σ) θ a))
      a (.substTy Ξ B (.comp (.ext Δ (.substTy Ξ B σ)) (.ext Δ (.substTy Ξ B σ) θ a)
        (.comp Δ (.wk Δ (.substTy Ξ B σ)) σ))) := by
    have hqconv : EqTm Γ
        (.substTm (.ext Δ (.substTy Ξ B σ))
          (.substTy Ξ B (.comp Δ (.wk Δ (.substTy Ξ B σ)) σ))
          (.q Δ (.substTy Ξ B σ)) (.ext Δ (.substTy Ξ B σ) θ a))
        (.substTm (.ext Δ (.substTy Ξ B σ))
          (.substTy Δ (.substTy Ξ B σ) (.wk Δ (.substTy Ξ B σ)))
          (.q Δ (.substTy Ξ B σ)) (.ext Δ (.substTy Ξ B σ) θ a))
        (.substTy Δ (.substTy Ξ B σ) θ) :=
      .eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl (.wfCtx_ext hΔ hBσ))
          (.eqTy_symm (.eqTy_substTy_comp hwk hσ hB)) (.eqSub_refl hex) (.eqTm_refl hq))
        (.eqCtx_refl hΓ)
        (.eqTy_trans (.eqTy_substTy_comp hex (.wfSub_comp hwk hσ) hB)
          (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hΞ) hfst (.eqTy_refl hB))
            (.eqTy_symm (.eqTy_substTy_comp hθ hσ hB))))
    have hqext := Judge.eqTm_q_ext hθ hBσ ha
    exact .eqTm_conv (.eqTm_trans hqconv hqext) (.eqCtx_refl hΓ)
      (.eqTy_trans (.eqTy_substTy_comp hθ hσ hB)
        (.eqTy_substTy_cong (.eqCtx_refl hΞ) (.eqSub_symm hfst) (.eqTy_refl hB)))
  exact .eqSub_trans h1 (.eqSub_ext_cong (.eqCtx_refl hΞ) (.eqTy_refl hB) hfst hsnd)

/-- `liftSub Γ Δ A[θ₂] θ₁ ≫ liftSub Δ Ξ A θ₂ ≡ liftSub Γ Ξ A (θ₁ ≫ θ₂)`. -/
theorem eqSub_comp_liftSub_liftSub {Γ Δ Ξ A θ₁ θ₂}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hΞ : WfCtx Ξ) (hA : WfTy Ξ A)
    (hθ₁ : WfSub Γ θ₁ Δ) (hθ₂ : WfSub Δ θ₂ Ξ) :
    EqSub (.ext Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.comp (.ext Δ (.substTy Ξ A θ₂)) (liftSub Γ Δ (.substTy Ξ A θ₂) θ₁) (liftSub Δ Ξ A θ₂))
      (liftSub Γ Ξ A (.comp Δ θ₁ θ₂)) (.ext Ξ A) := by
  have hA2 : WfTy Δ (.substTy Ξ A θ₂) := .wfTy_substTy hθ₂ hA
  have hA12 : WfTy Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁) := .wfTy_substTy hθ₁ hA2
  have hE1 : WfCtx (.ext Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁)) := .wfCtx_ext hΓ hA12
  have hwk1 : WfSub (.ext Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.wk Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁)) Γ := .wfSub_wk hΓ hA12
  have hq1 : WfTm (.ext Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.q Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.substTy Δ (.substTy Ξ A θ₂) (.comp Γ (.wk Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁)) θ₁)) :=
    .wfTm_conv (.wfTm_q hΓ hA12) (.eqCtx_refl hE1) (.eqTy_substTy_comp hwk1 hθ₁ hA2)
  have hstep1 := eqSub_ext_comp_liftSub hE1 hΔ hΞ hA (.wfSub_comp hwk1 hθ₁) hθ₂ hq1
  have hty_eq : EqTy Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁) (.substTy Ξ A (.comp Δ θ₁ θ₂)) :=
    .eqTy_substTy_comp hθ₁ hθ₂ hA
  have hfst : EqSub (.ext Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.comp Δ (.comp Γ (.wk Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁)) θ₁) θ₂)
      (.comp Γ (.wk Γ (.substTy Ξ A (.comp Δ θ₁ θ₂))) (.comp Δ θ₁ θ₂)) Ξ :=
    .eqSub_trans (.eqSub_comp_assoc hwk1 hθ₁ hθ₂)
      (.eqSub_comp_cong (.eqCtx_refl hΓ) (.eqSub_wk_cong (.eqCtx_refl hΓ) hty_eq)
        (.eqSub_refl (.wfSub_comp hθ₁ hθ₂)))
  have hsnd : EqTm (.ext Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.q Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁))
      (.q Γ (.substTy Ξ A (.comp Δ θ₁ θ₂)))
      (.substTy Ξ A (.comp Δ (.comp Γ (.wk Γ (.substTy Δ (.substTy Ξ A θ₂) θ₁)) θ₁) θ₂)) :=
    .eqTm_conv (.eqTm_q_cong (.eqCtx_refl hΓ) hty_eq) (.eqCtx_refl hE1)
      (.eqTy_trans (.eqTy_substTy_comp hwk1 hθ₁ hA2)
        (.eqTy_substTy_comp (.wfSub_comp hwk1 hθ₁) hθ₂ hA))
  exact .eqSub_trans hstep1 (.eqSub_ext_cong (.eqCtx_refl hΞ) (.eqTy_refl hA) hfst hsnd)

/-- `subEqSingle Γ A a a (refl a) ≡ refl (subSingle Γ A a)`. -/
theorem eqSubEq_subEqSingle_refl {Γ A a}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha : WfTm Γ a A) :
    EqSubEq Γ (subEqSingle Γ A a a (.refl a)) (.refl (subSingle Γ A a))
      (subSingle Γ A a) (subSingle Γ A a) (.ext Γ A) :=
  .eqSubEq_extEq_refl (.wfSub_id hΓ) hA
    (.wfTm_conv ha (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA)))

/-- `trans (subSingle a₂) (subEqSingle α₁) (subEqSingle α₂) ≡ subEqSingle (trans α₁ α₂)`. -/
theorem eqSubEq_subEqSingle_trans {Γ A a₁ a₂ a₃ α₁ α₂}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A)
    (ha₁ : WfTm Γ a₁ A) (ha₂ : WfTm Γ a₂ A) (ha₃ : WfTm Γ a₃ A)
    (h1 : WfTmEq Γ α₁ a₁ a₂ A) (h2 : WfTmEq Γ α₂ a₂ a₃ A) :
    EqSubEq Γ (.trans (subSingle Γ A a₂) (subEqSingle Γ A a₁ a₂ α₁) (subEqSingle Γ A a₂ a₃ α₂))
      (subEqSingle Γ A a₁ a₃ (.trans a₂ α₁ α₂))
      (subSingle Γ A a₁) (subSingle Γ A a₃) (.ext Γ A) := by
  have hAid : WfTy Γ (.substTy Γ A (.id Γ)) := .wfTy_substTy (.wfSub_id hΓ) hA
  have h1' : WfTm Γ a₁ (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha₁ (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have h2' : WfTm Γ a₂ (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha₂ (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have h3' : WfTm Γ a₃ (.substTy Γ A (.id Γ)) :=
    .wfTm_conv ha₃ (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
  have hm1 : EqTm Γ (.map Γ A (.refl (.id Γ)) a₁) a₁ (.substTy Γ A (.id Γ)) :=
    .eqTm_map_refl (.wfSub_id hΓ) hA h1'
  have hm2 : EqTm Γ (.map Γ A (.refl (.id Γ)) a₂) a₂ (.substTy Γ A (.id Γ)) :=
    .eqTm_map_refl (.wfSub_id hΓ) hA h2'
  have hα1 : WfTmEq Γ α₁ (.map Γ A (.refl (.id Γ)) a₁) a₂ (.substTy Γ A (.id Γ)) :=
    .wfTmEq_conv h1 (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
      (.eqTm_symm (.eqTm_conv hm1 (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))) (.eqTm_refl ha₂)
  have hα2 : WfTmEq Γ α₂ (.map Γ A (.refl (.id Γ)) a₂) a₃ (.substTy Γ A (.id Γ)) :=
    .wfTmEq_conv h2 (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_substTy_id hA))
      (.eqTm_symm (.eqTm_conv hm2 (.eqCtx_refl hΓ) (.eqTy_substTy_id hA))) (.eqTm_refl ha₃)
  have hstep1 := Judge.eqSubEq_extEq_trans hA (.wfSubEq_refl (.wfSub_id hΓ))
    (.wfSubEq_refl (.wfSub_id hΓ)) h1' h2' h3' hα1 hα2
  have hmid : EqTmEq Γ (.mapEq Γ A (.refl (.id Γ)) (.map Γ A (.refl (.id Γ)) a₁) a₂ α₁)
      α₁ (.map Γ A (.refl (.id Γ)) a₁) a₂ (.substTy Γ A (.id Γ)) :=
    .eqTmEq_mapEq_refl_sub (.wfSub_id hΓ) hA hα1
  have htr : EqTmEq Γ
      (.trans (.map Γ A (.refl (.id Γ)) a₂)
        (.mapEq Γ A (.refl (.id Γ)) (.map Γ A (.refl (.id Γ)) a₁) a₂ α₁) α₂)
      (.trans a₂ α₁ α₂)
      (.map Γ A (.trans (.id Γ) (.refl (.id Γ)) (.refl (.id Γ))) a₁) a₃
      (.substTy Γ A (.id Γ)) := by
    have htr0 : EqTmEq Γ
        (.trans (.map Γ A (.refl (.id Γ)) a₂)
          (.mapEq Γ A (.refl (.id Γ)) (.map Γ A (.refl (.id Γ)) a₁) a₂ α₁) α₂)
        (.trans a₂ α₁ α₂)
        (.map Γ A (.refl (.id Γ)) a₁) a₃ (.substTy Γ A (.id Γ)) :=
      .eqTmEq_trans_cong hm2
        (.eqTmEq_conv hmid (.eqCtx_refl hΓ) (.eqTy_refl hAid)
          (.eqTm_refl (.wfTm_map hA (.wfSubEq_refl (.wfSub_id hΓ)) h1')) (.eqTm_symm hm2))
        (.eqTmEq_refl hα2)
    have hmap_eq : EqTm Γ (.map Γ A (.refl (.id Γ)) a₁)
        (.map Γ A (.trans (.id Γ) (.refl (.id Γ)) (.refl (.id Γ))) a₁) (.substTy Γ A (.id Γ)) :=
      .eqTm_map_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
        (.eqSubEq_symm (.eqSubEq_id_trans (.wfSubEq_refl (.wfSub_id hΓ)))) (.eqTm_refl h1')
    exact .eqTmEq_conv htr0 (.eqCtx_refl hΓ) (.eqTy_refl hAid) hmap_eq (.eqTm_refl h3')
  exact .eqSubEq_trans hstep1 (.eqSubEq_extEq_cong (.eqCtx_refl hΓ) (.eqTy_refl hA)
    (.eqTm_refl h1') (.eqTm_refl h3') (.eqSubEq_id_trans (.wfSubEq_refl (.wfSub_id hΓ))) htr)

/-- `subEqSingle Γ A a₂ a₁ (symm α) ≡ symm (subEqSingle Γ A a₁ a₂ α)`. -/
theorem eqSubEq_subEqSingle_symm {Γ A a₁ a₂ α}
    (hΓ : WfCtx Γ) (hA : WfTy Γ A) (ha₁ : WfTm Γ a₁ A) (ha₂ : WfTm Γ a₂ A)
    (hα : WfTmEq Γ α a₁ a₂ A) :
    EqSubEq Γ (subEqSingle Γ A a₂ a₁ (.symm α)) (.symm (subEqSingle Γ A a₁ a₂ α))
      (subSingle Γ A a₂) (subSingle Γ A a₁) (.ext Γ A) := by
  have ht : EqSubEq Γ (.trans (subSingle Γ A a₁)
      (subEqSingle Γ A a₂ a₁ (.symm α)) (subEqSingle Γ A a₁ a₂ α))
      (.refl (subSingle Γ A a₂)) (subSingle Γ A a₂) (subSingle Γ A a₂) (.ext Γ A) :=
    .eqSubEq_trans (eqSubEq_subEqSingle_trans hΓ hA ha₂ ha₁ ha₂ (.wfTmEq_symm hα) hα)
      (.eqSubEq_trans (eqSubEq_subEqSingle_cong hΓ hA ha₂ ha₂ (.eqCtx_refl hΓ) (.eqTy_refl hA)
          (.eqTm_refl ha₂) (.eqTm_refl ha₂) (.eqTmEq_symm_trans hα))
        (eqSubEq_subEqSingle_refl hΓ hA ha₂))
  exact eqSubEq_eq_symm_of_trans_refl (wfSub_subSingle hΓ hA ha₁) (wfSub_subSingle hΓ hA ha₂)
    (wfSubEq_subEqSingle hΓ hA ha₂ ha₁ (.wfTmEq_symm hα))
    (wfSubEq_subEqSingle hΓ hA ha₁ ha₂ hα) ht

/-- `qEq Δ A (refl θ) ≡ refl (q[θ])`. -/
theorem eqTmEq_qEq_refl {Γ Δ A θ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A) (hθ : WfSub Γ θ (.ext Δ A)) :
    EqTmEq Γ (.qEq Δ A (.refl θ))
      (.refl (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ))
      (.map Δ A (wkEqSub Δ A (.refl θ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ)
      (.substTy Δ A (.comp (.ext Δ A) θ (.wk Δ A))) := by
  have h1 := Judge.eqTmEq_resp_q hA (.wfSubEq_refl hθ)
  have h2 := Judge.eqTmEq_resp_refl hθ (.wfTy_substTy (.wfSub_wk hΔ hA) hA) (.wfTm_q hΔ hA)
  have hqθ : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ)
      (.substTy Δ A (.comp (.ext Δ A) θ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ (.wfTy_substTy (.wfSub_wk hΔ hA) hA) (.wfTm_q hΔ hA))
      (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ (.wfSub_wk hΔ hA) hA)
  have hmap_eq : EqTm Γ
      (.map Δ A (wkEqSub Δ A (.refl θ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ)
      (.substTy Δ A (.comp (.ext Δ A) θ (.wk Δ A))) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
        (eqSubEq_wkEqSub_refl hΔ hA hθ) (.eqTm_refl hqθ))
      (.eqTm_map_refl (.wfSub_comp hθ (.wfSub_wk hΔ hA)) hA hqθ)
  have h2' : EqTmEq Γ (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.refl θ))
      (.refl (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ))
      (.map Δ A (wkEqSub Δ A (.refl θ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ)
      (.substTy Δ A (.comp (.ext Δ A) θ (.wk Δ A))) :=
    .eqTmEq_conv h2 (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ (.wfSub_wk hΔ hA) hA)
      (.eqTm_conv (.eqTm_symm hmap_eq) (.eqCtx_refl hΓ)
        (.eqTy_symm (.eqTy_substTy_comp hθ (.wfSub_wk hΔ hA) hA)))
      (.eqTm_refl (.wfTm_substTm hθ (.wfTy_substTy (.wfSub_wk hΔ hA) hA) (.wfTm_q hΔ hA)))
  exact .eqTmEq_trans (.eqTmEq_symm h1) h2'

/-- `qEq Δ A (trans θ₂ δ₁ δ₂) ≡ trans (mapEq (wkEqSub δ₂) (qEq δ₁)) (qEq δ₂)`. -/
theorem eqTmEq_qEq_trans {Γ Δ A θ₁ θ₂ θ₃ δ₁ δ₂}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A)
    (hθ₁ : WfSub Γ θ₁ (.ext Δ A)) (hθ₂ : WfSub Γ θ₂ (.ext Δ A)) (hθ₃ : WfSub Γ θ₃ (.ext Δ A))
    (h1 : WfSubEq Γ δ₁ θ₁ θ₂ (.ext Δ A)) (h2 : WfSubEq Γ δ₂ θ₂ θ₃ (.ext Δ A)) :
    EqTmEq Γ (.qEq Δ A (.trans θ₂ δ₁ δ₂))
      (.trans (.map Δ A (wkEqSub Δ A δ₂)
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
        (.mapEq Δ A (wkEqSub Δ A δ₂)
          (.map Δ A (wkEqSub Δ A δ₁) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ₁))
        (.qEq Δ A δ₂))
      (.map Δ A (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₃)
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) := by
  have hwk := Judge.wfSub_wk hΔ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hq := Judge.wfTm_q hΔ hA
  have hq1 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
      (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₁ hAwk hq) (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ₁ hwk hA)
  have hq2 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₂ hAwk hq) (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ₂ hwk hA)
  have hq3 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₃)
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₃ hAwk hq) (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ₃ hwk hA)
  have hty3 := Judge.eqTy_substTy_comp hθ₃ hwk hA
  have hrq := Judge.eqTmEq_resp_q hA (.wfSubEq_trans h1 h2)
  have hrt := Judge.eqTmEq_resp_trans hAwk hq h1 h2
  have hmap_lhs : EqTm Γ
      (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.trans θ₂ δ₁ δ₂)
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.map Δ A (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) :=
    .eqTm_map_substTy hwk hA (.wfSubEq_trans h1 h2) hq1
  have hrt' : EqTmEq Γ (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) (.trans θ₂ δ₁ δ₂))
      (.trans (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₂
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
        (.mapEq (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₂
          (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₁
            (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
          (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ₁))
        (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ₂))
      (.map Δ A (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₃)
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) :=
    .eqTmEq_conv hrt (.eqCtx_refl hΓ) hty3
      (.eqTm_conv hmap_lhs (.eqCtx_refl hΓ) (.eqTy_symm hty3))
      (.eqTm_refl (.wfTm_substTm hθ₃ hAwk hq))
  have hm1 : EqTm Γ
      (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₁
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.map Δ A (wkEqSub Δ A δ₁) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .eqTm_map_substTy hwk hA h1 hq1
  have hm2 : EqTm Γ
      (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₂
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.map Δ A (wkEqSub Δ A δ₂) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) :=
    .eqTm_map_substTy hwk hA h2 hq2
  have hme1 : EqTmEq Γ
      (.mapEq (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₂
        (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₁
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
        (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ₁))
      (.mapEq Δ A (wkEqSub Δ A δ₂)
        (.map Δ A (wkEqSub Δ A δ₁) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ₁))
      (.map Δ A (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.map Δ A (wkEqSub Δ A δ₂) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) := by
    have ha := Judge.eqTmEq_mapEq_substTy hwk hA h2
      (.wfTmEq_conv (.wfTmEq_resp hAwk hq h1) (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ₂ hwk hA)
        (.eqTm_refl (.wfTm_map hAwk h1 (.wfTm_substTm hθ₁ hAwk hq)))
        (.eqTm_refl (.wfTm_substTm hθ₂ hAwk hq)))
    have hb := Judge.eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
      (.eqSubEq_refl (wfSubEq_wkEqSub hΔ hA h2)) hm1 (.eqTm_refl hq2)
      (.eqTmEq_conv (.eqTmEq_resp_q hA h1) (.eqCtx_refl hΓ)
        (.eqTy_refl (.wfTy_substTy (.wfSub_comp hθ₂ hwk) hA)) (.eqTm_symm hm1) (.eqTm_refl hq2))
    have hsrc : EqTm Γ
        (.map Δ A (wkEqSub Δ A δ₂)
          (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₁
            (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)))
        (.map Δ A (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) :=
      .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
          (.eqSubEq_refl (wfSubEq_wkEqSub hΔ hA h2)) hm1)
        (.eqTm_trans (.eqTm_symm (.eqTm_map_trans hA (wfSubEq_wkEqSub hΔ hA h1)
            (wfSubEq_wkEqSub hΔ hA h2) hq1))
          (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
            (.eqSubEq_symm (eqSubEq_wkEqSub_trans hΔ hA h1 h2)) (.eqTm_refl hq1)))
    exact .eqTmEq_conv (.eqTmEq_trans ha hb) (.eqCtx_refl hΓ)
      (.eqTy_refl (.wfTy_substTy (.wfSub_comp hθ₃ hwk) hA)) hsrc (.eqTm_refl (.wfTm_map hA
        (wfSubEq_wkEqSub hΔ hA h2) hq2))
  have hr2 : EqTmEq Γ (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ₂) (.qEq Δ A δ₂)
      (.map Δ A (wkEqSub Δ A δ₂) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₃)
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) := .eqTmEq_resp_q hA h2
  have htr_cong : EqTmEq Γ
      (.trans (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₂
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
        (.mapEq (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₂
          (.map (.ext Δ A) (.substTy Δ A (.wk Δ A)) δ₁
            (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
          (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ₁))
        (.resp (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) δ₂))
      (.trans (.map Δ A (wkEqSub Δ A δ₂)
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
        (.mapEq Δ A (wkEqSub Δ A δ₂)
          (.map Δ A (wkEqSub Δ A δ₁) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂) (.qEq Δ A δ₁))
        (.qEq Δ A δ₂))
      (.map Δ A (wkEqSub Δ A (.trans θ₂ δ₁ δ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₃)
      (.substTy Δ A (.comp (.ext Δ A) θ₃ (.wk Δ A))) :=
    .eqTmEq_trans_cong hm2
      (.eqTmEq_conv hme1 (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_substTy (.wfSub_comp hθ₃ hwk) hA))
        (.eqTm_refl (.wfTm_map hA (wfSubEq_wkEqSub hΔ hA (.wfSubEq_trans h1 h2)) hq1))
        (.eqTm_symm hm2))
      (.eqTmEq_conv hr2 (.eqCtx_refl hΓ) (.eqTy_refl (.wfTy_substTy (.wfSub_comp hθ₃ hwk) hA))
        (.eqTm_symm hm2) (.eqTm_refl hq3))
  exact .eqTmEq_trans (.eqTmEq_symm hrq) (.eqTmEq_trans hrt' htr_cong)

/-- `qEq Δ A (symm δ) ≡ mapEq (symm (wkEqSub Δ A δ)) (symm (qEq Δ A δ))`. -/
theorem eqTmEq_qEq_symm {Γ Δ A θ₁ θ₂ δ}
    (hΓ : WfCtx Γ) (hΔ : WfCtx Δ) (hA : WfTy Δ A)
    (hθ₁ : WfSub Γ θ₁ (.ext Δ A)) (hθ₂ : WfSub Γ θ₂ (.ext Δ A))
    (hδ : WfSubEq Γ δ θ₁ θ₂ (.ext Δ A)) :
    EqTmEq Γ (.qEq Δ A (.symm δ))
      (.mapEq Δ A (.symm (wkEqSub Δ A δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
        (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.symm (.qEq Δ A δ)))
      (.map Δ A (wkEqSub Δ A (.symm δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
      (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) := by
  have hwk := Judge.wfSub_wk hΔ hA
  have hAwk := Judge.wfTy_substTy hwk hA
  have hq := Judge.wfTm_q hΔ hA
  have hq1 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
      (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₁ hAwk hq) (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ₁ hwk hA)
  have hq2 : WfTm Γ (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .wfTm_conv (.wfTm_substTm hθ₂ hAwk hq) (.eqCtx_refl hΓ) (.eqTy_substTy_comp hθ₂ hwk hA)
  have hwδ := wfSubEq_wkEqSub hΔ hA hδ
  have hwδs := wfSubEq_wkEqSub hΔ hA (.wfSubEq_symm hδ)
  have hqδ := Judge.wfTmEq_qEq hA hδ
  have hqδs := Judge.wfTmEq_qEq hA (.wfSubEq_symm hδ)
  have hty1 := Judge.wfTy_substTy (.wfSub_comp hθ₁ hwk) hA
  have hty2 := Judge.wfTy_substTy (.wfSub_comp hθ₂ hwk) hA
  have htr := eqTmEq_qEq_trans hΓ hΔ hA hθ₂ hθ₁ hθ₂ (.wfSubEq_symm hδ) hδ
  have hm_wk : EqTm Γ
      (.map Δ A (wkEqSub Δ A (.trans θ₁ (.symm δ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.map Δ A (wkEqSub Δ A (.refl θ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
      (eqSubEq_wkEqSub_cong hΔ hA (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_symm_trans hδ))
      (.eqTm_refl hq2)
  have htr_refl : EqTmEq Γ (.qEq Δ A (.trans θ₁ (.symm δ) δ)) (.refl (.substTm (.ext Δ A)
      (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.map Δ A (wkEqSub Δ A (.trans θ₁ (.symm δ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .eqTmEq_trans (.eqTmEq_qEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_symm_trans hδ))
      (.eqTmEq_conv (eqTmEq_qEq_refl hΓ hΔ hA hθ₂) (.eqCtx_refl hΓ) (.eqTy_refl hty2)
        (.eqTm_symm hm_wk) (.eqTm_refl hq2))
  have hm_src : EqTm Γ
      (.map Δ A (wkEqSub Δ A (.trans θ₁ (.symm δ) δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
        (.eqSubEq_trans (eqSubEq_wkEqSub_cong hΔ hA (.eqCtx_refl hΔ) (.eqTy_refl hA)
          (.eqSubEq_symm_trans hδ)) (eqSubEq_wkEqSub_refl hΔ hA hθ₂))
        (.eqTm_refl hq2))
      (.eqTm_map_refl (.wfSub_comp hθ₂ hwk) hA hq2)
  have hprod : EqTmEq Γ
      (.trans (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.mapEq Δ A (wkEqSub Δ A δ)
          (.map Δ A (wkEqSub Δ A (.symm δ))
            (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁) (.qEq Δ A (.symm δ)))
        (.qEq Δ A δ))
      (.refl (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .eqTmEq_conv (.eqTmEq_trans (.eqTmEq_symm htr) htr_refl) (.eqCtx_refl hΓ) (.eqTy_refl hty2)
      hm_src (.eqTm_refl hq2)
  have hm2 : EqTm Γ
      (.map Δ A (wkEqSub Δ A δ) (.map Δ A (wkEqSub Δ A (.symm δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    .eqTm_trans (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA) (.eqSubEq_refl hwδ)
        (.eqTm_map_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
          (eqSubEq_wkEqSub_symm hΔ hA hθ₁ hθ₂ hδ) (.eqTm_refl hq2)))
      (eqTm_map_map_symm hΔ hA (.wfSub_comp hθ₂ hwk) hwδ hq2)
  have hinv : EqTmEq Γ
      (.mapEq Δ A (wkEqSub Δ A δ)
        (.map Δ A (wkEqSub Δ A (.symm δ))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁) (.qEq Δ A (.symm δ)))
      (.symm (.qEq Δ A δ))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
      (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
      (.substTy Δ A (.comp (.ext Δ A) θ₂ (.wk Δ A))) :=
    eqTmEq_eq_symm_of_trans_refl (.wfTm_map hA hwδ hq1) hq2
      (.wfTmEq_conv (.wfTmEq_mapEq hA hwδ hqδs) (.eqCtx_refl hΓ) (.eqTy_refl hty2) hm2
        (.eqTm_refl (.wfTm_map hA hwδ hq1)))
      hqδ hprod
  have hback : EqTmEq Γ
      (.mapEq Δ A (.symm (wkEqSub Δ A δ))
        (.map Δ A (wkEqSub Δ A δ) (.map Δ A (wkEqSub Δ A (.symm δ))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)))
        (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.mapEq Δ A (wkEqSub Δ A δ)
          (.map Δ A (wkEqSub Δ A (.symm δ))
            (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
          (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁) (.qEq Δ A (.symm δ))))
      (.mapEq Δ A (.symm (wkEqSub Δ A δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂)
        (.map Δ A (wkEqSub Δ A δ) (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁))
        (.symm (.qEq Δ A δ)))
      (.map Δ A (wkEqSub Δ A (.symm δ))
        (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₂))
      (.substTm (.ext Δ A) (.substTy Δ A (.wk Δ A)) (.q Δ A) θ₁)
      (.substTy Δ A (.comp (.ext Δ A) θ₁ (.wk Δ A))) :=
    .eqTmEq_conv (.eqTmEq_mapEq_cong (.eqCtx_refl hΔ) (.eqTy_refl hA)
        (.eqSubEq_refl (.wfSubEq_symm hwδ)) hm2 (.eqTm_refl (.wfTm_map hA hwδ hq1))
        (.eqTmEq_conv hinv (.eqCtx_refl hΓ) (.eqTy_refl hty2) (.eqTm_symm hm2)
          (.eqTm_refl (.wfTm_map hA hwδ hq1))))
      (.eqCtx_refl hΓ) (.eqTy_refl hty1)
      (eqTm_map_symm_map hΔ hA (.wfSub_comp hθ₁ hwk) hwδ (.wfTm_map hA hwδs hq2))
      (eqTm_map_symm_map hΔ hA (.wfSub_comp hθ₁ hwk) hwδ hq1)
  have hcancel := eqTmEq_mapEq_symm_mapEq hΓ hΔ hA (.wfSub_comp hθ₁ hwk) hwδ
    (.wfTm_map hA hwδs hq2) hq1 hqδs
  exact .eqTmEq_trans (.eqTmEq_symm hcancel) hback


end

end Papers.arxiv_2308_09621
