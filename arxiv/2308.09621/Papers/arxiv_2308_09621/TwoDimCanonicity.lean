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

public import Papers.arxiv_2308_09621.TwoDimCanonicityPRel
public import Papers.arxiv_2308_09621.TwoDimPresGrpd
public import Papers.arxiv_2308_09621.TwoDimSemantics
import Papers.arxiv_2308_09621.TwoDimCanonicityInduction
import Papers.arxiv_2308_09621.TwoDimCanonicityBaseTmSteps
import Papers.arxiv_2308_09621.TwoDimCanonicityPiUaEqSteps

/-!
# Theorem 27 (Fundamental Theorem) and Canonicity of 2DTT

Proves **Theorem 27 (Fundamental Theorem of 2DTT Canonicity, `arXiv:2308.09621`,
`main.tex:1137-1155`)** and its **Canonicity Corollary (`main.tex:1157-1164`)**: every closed
term `• ⊢ M : Bool` in Two-Dimensional Type Theory (with computational univalence `ua`) is
definitionally equal to a unique canonical boolean (`true` or `false`), and analogously for
`Unit` and the universe `U`.

## Main definitions

* `Papers.arxiv_2308_09621.interpCtxPartial`: partial context-presentation function `⟦Γ⟧`.
* `Papers.arxiv_2308_09621.interpTyPartial`: partial type-family presentation function `⟦A⟧_Γ`.

## Main results

* `Papers.arxiv_2308_09621.fundamental_theorem_2dtt`: **Theorem 27 (`main.tex:1137-1155`)**,
  establishing all eight clauses of the Fundamental Theorem of 2DTT logical relations.
* `Papers.arxiv_2308_09621.canonicity_bool`, `Papers.arxiv_2308_09621.canonicity_bool_unique`:
  **Canonicity Corollary (`main.tex:1157-1164`)** for closed booleans (existence and uniqueness).
* `Papers.arxiv_2308_09621.canonicity_unit`, `Papers.arxiv_2308_09621.canonicity_univ`,
  `Papers.arxiv_2308_09621.canonicity_univ_unique`: canonicity for `Unit` and the universe `U`.
* `Papers.arxiv_2308_09621.enjoysCanonicity_bool`,
  `Papers.arxiv_2308_09621.enjoysCanonicity_unit`,
  `Papers.arxiv_2308_09621.enjoysCanonicity_univ`: `EnjoysCanonicity` at `.bool`, `.unit`,
  and `.univ` (Definition 19, `main.tex:955-957`).
* `Papers.arxiv_2308_09621.canonicity_nonvacuity_ua_witness`: unconditional non-degenerate witness
  instantiating computational univalence (`ua`), Boolean negation (`boolInd`/`lam`/`app`),
  Theorem 27, and `canonicity_bool_unique`.
-/

namespace Papers.arxiv_2308_09621

public section

/-! ### Partial Interpretation Functions `⟦Γ⟧` and `⟦A⟧_Γ` (`main.tex:1137-1149`) -/

/-- Partial function `⟦Γ⟧ : RawCtx ⇀ CtxPres` sending each well-formed 2DTT context `Γ` to its
unique compositional groupoid presentation (`main.tex:1138-1142`). -/
noncomputable def interpCtxPartial (Γ : RawCtx) : Option CtxPres := by
  classical
  exact if h : ∃ G, PRelCtx Γ G then some (Classical.choose h) else none

/-- Partial function `⟦A⟧_Γ : RawCtx → RawTy ⇀ TyFamPres` sending each well-formed 2DTT type
`Γ ⊢ A Type` to its unique compositional type-family presentation (`main.tex:1138-1146`). -/
noncomputable def interpTyPartial (Γ : RawCtx) (A : RawTy) : Option TyFamPres := by
  classical
  exact if h : ∃ G P, PRelCtx Γ G ∧ PRelTy Γ G A P then
    some (Classical.choose (Classical.choose_spec h))
  else none

/-- Characterization of `interpCtxPartial Γ = some G` via `PRelCtx Γ G`. -/
theorem interpCtxPartial_eq_some_iff {Γ : RawCtx} {G : CtxPres} :
    interpCtxPartial Γ = some G ↔ PRelCtx Γ G := by
  unfold interpCtxPartial
  constructor
  · intro h
    split at h
    · rename_i hex
      injection h with hEq
      exact hEq ▸ Classical.choose_spec hex
    · cases h
  · intro hG
    have hex : ∃ G', PRelCtx Γ G' := ⟨G, hG⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (pRelCtx_unique (Classical.choose_spec hex) hG)

/-- Characterization of `interpTyPartial Γ A = some P` via `PRelCtx` and `PRelTy`. -/
theorem interpTyPartial_eq_some_iff {Γ : RawCtx} {A : RawTy} {P : TyFamPres} :
    interpTyPartial Γ A = some P ↔ ∃ G, PRelCtx Γ G ∧ PRelTy Γ G A P := by
  unfold interpTyPartial
  constructor
  · intro h
    split at h
    · rename_i hex
      injection h with hEq
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      exact ⟨Classical.choose hex, hspec.1, hEq ▸ hspec.2⟩
    · cases h
  · rintro ⟨G, hG, hP⟩
    have hex : ∃ G' P', PRelCtx Γ G' ∧ PRelTy Γ G' A P' := ⟨G, P, hG, hP⟩
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    exact congrArg some (pRelTy_unique hspec.2 hP)

/-- On the empty context `•`, `interpCtxPartial .empty = some emptyPres`. -/
theorem interpCtxPartial_empty : interpCtxPartial .empty = some emptyPres :=
  interpCtxPartial_eq_some_iff.mpr .empty

/-- On `• ⊢ Bool Type`, `interpTyPartial .empty .bool = some (boolFam emptyPres)`. -/
theorem interpTyPartial_empty_bool :
    interpTyPartial .empty .bool = some (boolFam emptyPres) :=
  interpTyPartial_eq_some_iff.mpr ⟨emptyPres, .empty, .bool .empty⟩

/-! ### Theorem 27 (`main.tex:1137-1155`): Individual Clauses and Packaged Statement -/

/-- **Theorem 27, Clause 1 (`main.tex:1141`)**: Every well-formed context `⊢ Γ ctx` has a
defined presentation `⟦Γ⟧ = some G` presented by `Γ` (yielding the groupoid `PresCtxGrpd`). -/
theorem fundamental_ctx {Γ : RawCtx} (hΓ : WfCtx Γ) :
    ∃ G, interpCtxPartial Γ = some G ∧ PresentedByCtx Γ G := by
  rcases canonicity_induction hΓ with ⟨G, hG⟩
  exact ⟨G, interpCtxPartial_eq_some_iff.mpr hG, pRelCtx_presented hG⟩

/-- **Theorem 27, Clause 2 (`main.tex:1142`)**: Definitionally equal contexts have identical
presentations `⟦Γ⟧ = ⟦Γ'⟧`. -/
theorem fundamental_eqCtx {Γ Γ' : RawCtx} (h : EqCtx Γ Γ') :
    interpCtxPartial Γ = interpCtxPartial Γ' := by
  rcases canonicity_induction h with ⟨G, h1, h2⟩
  rw [interpCtxPartial_eq_some_iff.mpr h1, interpCtxPartial_eq_some_iff.mpr h2]

/-- **Theorem 27, Clause 3 (`main.tex:1143`)**: Every well-typed substitution `Γ ⊢ θ : Δ` is
reducible between `⟦Γ⟧` and `⟦Δ⟧`. -/
theorem fundamental_sub {Γ Δ : RawCtx} {θ : RawSub} (hθ : WfSub Γ θ Δ) :
    ∃ G D, interpCtxPartial Γ = some G ∧ interpCtxPartial Δ = some D ∧ RedSub Γ Δ G D θ := by
  rcases canonicity_induction hθ with ⟨G, D, hG, hD, hr⟩
  exact ⟨G, D, interpCtxPartial_eq_some_iff.mpr hG, interpCtxPartial_eq_some_iff.mpr hD, hr⟩

/-- **Theorem 27, Clause 4 (`main.tex:1144`)**: Every well-typed substitution equivalence
`Γ ⊢ δ : θ₁ ≃_Δ θ₂` is reducible between `⟦Γ⟧` and `⟦Δ⟧`. -/
theorem fundamental_subEq {Γ Δ : RawCtx} {δ : RawSubEq} {θ₁ θ₂ : RawSub}
    (hδ : WfSubEq Γ δ θ₁ θ₂ Δ) :
    ∃ G D, interpCtxPartial Γ = some G ∧ interpCtxPartial Δ = some D ∧
      RedSubEquiv Γ Δ G D δ θ₁ θ₂ := by
  rcases canonicity_induction hδ with ⟨G, D, hG, hD, _, _, hr⟩
  exact ⟨G, D, interpCtxPartial_eq_some_iff.mpr hG, interpCtxPartial_eq_some_iff.mpr hD, hr⟩

/-- **Theorem 27, Clause 5 (`main.tex:1145`)**: Every well-formed type `Γ ⊢ A Type` has a
defined type-family presentation `⟦A⟧_Γ = some P` presented by `A` over `⟦Γ⟧` (yielding the
functor `PresTyFamFunctor : PresCtxGrpd Γ G hG ⥤ Grpd`). -/
theorem fundamental_ty {Γ : RawCtx} {A : RawTy} (hA : WfTy Γ A) :
    ∃ G P, interpCtxPartial Γ = some G ∧ interpTyPartial Γ A = some P ∧
      PresentedByCtx Γ G ∧ PresentedByTyFamily Γ G A P := by
  rcases canonicity_induction hA with ⟨G, P, hG, hP⟩
  exact ⟨G, P, interpCtxPartial_eq_some_iff.mpr hG,
    interpTyPartial_eq_some_iff.mpr ⟨G, hG, hP⟩, pRelCtx_presented hG, pRelTy_presented hP⟩

/-- **Theorem 27, Clause 6 (`main.tex:1146`)**: Definitionally equal types `Γ ⊢ A ≡ A' Type`
have identical type-family presentations `⟦A⟧_Γ = ⟦A'⟧_Γ`. -/
theorem fundamental_eqTy {Γ : RawCtx} {A A' : RawTy} (h : EqTy Γ A A') :
    interpTyPartial Γ A = interpTyPartial Γ A' := by
  rcases canonicity_induction h with ⟨G, P, hG, h1, h2⟩
  rw [interpTyPartial_eq_some_iff.mpr ⟨G, hG, h1⟩, interpTyPartial_eq_some_iff.mpr ⟨G, hG, h2⟩]

/-- **Theorem 27, Clause 7 (`main.tex:1147`)**: Every well-typed term `Γ ⊢ M : A` is reducible
in `⟦A⟧_Γ` over `⟦Γ⟧`. -/
theorem fundamental_tm {Γ : RawCtx} {M : RawTm} {A : RawTy} (hM : WfTm Γ M A) :
    ∃ G P, interpCtxPartial Γ = some G ∧ interpTyPartial Γ A = some P ∧ RedTm Γ A G P M := by
  rcases canonicity_induction hM with ⟨G, P, hG, hP, hr⟩
  exact ⟨G, P, interpCtxPartial_eq_some_iff.mpr hG,
    interpTyPartial_eq_some_iff.mpr ⟨G, hG, hP⟩, hr⟩

/-- **Theorem 27, Clause 8 (`main.tex:1148`)**: Every well-typed term equivalence
`Γ ⊢ α : M ≃_A N` is reducible in `⟦A⟧_Γ` over `⟦Γ⟧`. -/
theorem fundamental_tmEq {Γ : RawCtx} {α : RawTmEq} {M N : RawTm} {A : RawTy}
    (hα : WfTmEq Γ α M N A) :
    ∃ G P, interpCtxPartial Γ = some G ∧ interpTyPartial Γ A = some P ∧
      RedTmEquiv Γ A G P α M N := by
  rcases canonicity_induction hα with ⟨G, P, hG, hP, _, _, hr⟩
  exact ⟨G, P, interpCtxPartial_eq_some_iff.mpr hG,
    interpTyPartial_eq_some_iff.mpr ⟨G, hG, hP⟩, hr⟩

/-- **Theorem 27 (Fundamental Theorem of 2DTT Canonicity, `arXiv:2308.09621`,
`main.tex:1137-1155`)**: There exist partial functions `interpCtx : RawCtx → Option CtxPres`
and `interpTy : RawCtx → RawTy → Option TyFamPres` sending well-formed contexts and types to
their groupoid and functor presentations while respecting definitional equality and making
every well-typed substitution, substitution equivalence, term, and term equivalence reducible.
Moreover `interpCtx .empty = some emptyPres` and `interpTy .empty .bool = some (boolFam emptyPres)`
(and `unitFam`, `univFam`). -/
theorem fundamental_theorem_2dtt :
    ∃ (interpCtx : RawCtx → Option CtxPres) (interpTy : RawCtx → RawTy → Option TyFamPres),
      (interpCtx .empty = some emptyPres) ∧
      (interpTy .empty .bool = some (boolFam emptyPres)) ∧
      (interpTy .empty .unit = some (unitFam emptyPres)) ∧
      (interpTy .empty .univ = some (univFam emptyPres)) ∧
      (∀ {Γ}, WfCtx Γ → ∃ G, interpCtx Γ = some G ∧ PresentedByCtx Γ G) ∧
      (∀ {Γ Γ'}, EqCtx Γ Γ' → interpCtx Γ = interpCtx Γ') ∧
      (∀ {Γ Δ θ}, WfSub Γ θ Δ →
        ∃ G D, interpCtx Γ = some G ∧ interpCtx Δ = some D ∧ RedSub Γ Δ G D θ) ∧
      (∀ {Γ Δ δ θ₁ θ₂}, WfSubEq Γ δ θ₁ θ₂ Δ →
        ∃ G D, interpCtx Γ = some G ∧ interpCtx Δ = some D ∧ RedSubEquiv Γ Δ G D δ θ₁ θ₂) ∧
      (∀ {Γ A}, WfTy Γ A →
        ∃ G P, interpCtx Γ = some G ∧ interpTy Γ A = some P ∧
          PresentedByCtx Γ G ∧ PresentedByTyFamily Γ G A P) ∧
      (∀ {Γ A A'}, EqTy Γ A A' → interpTy Γ A = interpTy Γ A') ∧
      (∀ {Γ M A}, WfTm Γ M A →
        ∃ G P, interpCtx Γ = some G ∧ interpTy Γ A = some P ∧ RedTm Γ A G P M) ∧
      (∀ {Γ α M N A}, WfTmEq Γ α M N A →
        ∃ G P, interpCtx Γ = some G ∧ interpTy Γ A = some P ∧ RedTmEquiv Γ A G P α M N) :=
  ⟨interpCtxPartial, interpTyPartial,
    interpCtxPartial_empty,
    interpTyPartial_empty_bool,
    interpTyPartial_eq_some_iff.mpr ⟨emptyPres, .empty, .unit .empty⟩,
    interpTyPartial_eq_some_iff.mpr ⟨emptyPres, .empty, .univ .empty⟩,
    fundamental_ctx,
    fundamental_eqCtx,
    fundamental_sub,
    fundamental_subEq,
    fundamental_ty,
    fundamental_eqTy,
    fundamental_tm,
    fundamental_tmEq⟩

/-! ### Canonicity Corollary (`main.tex:1157-1164`) -/

/-- **Canonicity Corollary for `Bool` (`arXiv:2308.09621`, `main.tex:1157-1164`)**: Every closed
boolean term `• ⊢ M : Bool` in 2DTT (including terms using computational univalence `ua`) is
definitionally equal to `true` or `false`. -/
theorem canonicity_bool {M : RawTm} (hM : WfTm .empty M .bool) :
    EqTm .empty M .true .bool ∨ EqTm .empty M .false .bool := by
  rcases canonicity_induction hM with ⟨G, P, hG, hP, hred⟩
  obtain rfl := pRelCtx_unique hG .empty
  obtain rfl := pRelTy_unique hP (.bool .empty)
  have hid : emptyPres.obj (.id .empty) := Judge.wfSub_id .wfCtx_empty
  have hobj := (hred.obj hid).2.2
  have hMid : EqTm .empty M (.substTm .empty .bool M (.id .empty)) .bool :=
    .eqTm_symm (.eqTm_substTm_id (.wfTy_bool .wfCtx_empty) hM)
  rcases hobj with ht | hf
  · exact Or.inl (.eqTm_trans hMid ht)
  · exact Or.inr (.eqTm_trans hMid hf)

/-- **Unique Canonicity for `Bool`**: Combining `canonicity_bool` with groupoid-model
consistency (`twoDim_consistent_eq`), every closed boolean `• ⊢ M : Bool` equals *exactly one*
of `true` or `false`. -/
theorem canonicity_bool_unique {M : RawTm} (hM : WfTm .empty M .bool) :
    (EqTm .empty M .true .bool ∧ ¬ EqTm .empty M .false .bool) ∨
    (EqTm .empty M .false .bool ∧ ¬ EqTm .empty M .true .bool) := by
  rcases canonicity_bool hM with ht | hf
  · exact Or.inl ⟨ht, fun hf ↦ twoDim_consistent_eq (.eqTm_trans (.eqTm_symm ht) hf)⟩
  · exact Or.inr ⟨hf, fun ht ↦ twoDim_consistent_eq (.eqTm_trans (.eqTm_symm ht) hf)⟩

/-- **Canonicity for `Unit`**: Every closed unit term `• ⊢ M : Unit` is definitionally equal to
`tt`. -/
theorem canonicity_unit {M : RawTm} (hM : WfTm .empty M .unit) :
    EqTm .empty M .tt .unit :=
  Judge.eqTm_unit_eta hM

/-- **Canonicity for the Universe `U`**: Every closed universe code `• ⊢ c : U` in 2DTT is
definitionally equal to `boolCode` or `unitCode`. -/
theorem canonicity_univ {c : RawTm} (hc : WfTm .empty c .univ) :
    EqTm .empty c .boolCode .univ ∨ EqTm .empty c .unitCode .univ := by
  rcases canonicity_induction hc with ⟨G, P, hG, hP, hred⟩
  obtain rfl := pRelCtx_unique hG .empty
  obtain rfl := pRelTy_unique hP (.univ .empty)
  have hid : emptyPres.obj (.id .empty) := Judge.wfSub_id .wfCtx_empty
  have hobj := (hred.obj hid).2.2
  have hcid : EqTm .empty c (.substTm .empty .univ c (.id .empty)) .univ :=
    .eqTm_symm (.eqTm_substTm_id (.wfTy_univ .wfCtx_empty) hc)
  rcases hobj with hb | hu
  · exact Or.inl (.eqTm_trans hcid hb)
  · exact Or.inr (.eqTm_trans hcid hu)

/-- **Unique Canonicity for the Universe `U`**: Every closed universe code `• ⊢ c : U` equals
*exactly one* of `boolCode` or `unitCode`. -/
theorem canonicity_univ_unique {c : RawTm} (hc : WfTm .empty c .univ) :
    (EqTm .empty c .boolCode .univ ∧ ¬ EqTm .empty c .unitCode .univ) ∨
    (EqTm .empty c .unitCode .univ ∧ ¬ EqTm .empty c .boolCode .univ) := by
  rcases canonicity_univ hc with hb | hu
  · exact Or.inl ⟨hb, fun hu ↦ twoDim_boolCode_ne_unitCode (.eqTm_trans (.eqTm_symm hb) hu)⟩
  · exact Or.inr ⟨hu, fun hb ↦ twoDim_boolCode_ne_unitCode (.eqTm_trans (.eqTm_symm hb) hu)⟩

/-- **Definition 19 (`main.tex:955-957`) at `Bool`**: 2DTT enjoys canonicity at `.bool`. -/
theorem enjoysCanonicity_bool : EnjoysCanonicity .bool := fun _ hM ↦ by
  rcases canonicity_bool hM with ht | hf
  · exact ⟨.true, .true, ht⟩
  · exact ⟨.false, .false, hf⟩

/-- **Definition 19 (`main.tex:955-957`) at `Unit`**: 2DTT enjoys canonicity at `.unit`. -/
theorem enjoysCanonicity_unit : EnjoysCanonicity .unit := fun _ hM ↦
  ⟨.tt, .tt, canonicity_unit hM⟩

/-- **Definition 19 (`main.tex:955-957`) at `U`**: 2DTT enjoys canonicity at `.univ`. -/
theorem enjoysCanonicity_univ : EnjoysCanonicity .univ := fun _ hc ↦ by
  rcases canonicity_univ hc with hb | hu
  · exact ⟨.boolCode, .boolCode, hb⟩
  · exact ⟨.unitCode, .unitCode, hu⟩

/-! ### Unconditional Non-Degenerate Witness (Computational Univalence on `Bool`) -/

/-- Closed Boolean negation function `not : El boolCode → El boolCode` in 2DTT. -/
private def boolNotEl : RawTm :=
  .lam (.el .boolCode) (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
    (.boolInd .bool .false .true (.q .empty (.el .boolCode)))

/-- Closed identity function `id : El boolCode → El boolCode` in 2DTT. -/
private def idElBool : RawTm :=
  .lam (.el .boolCode) (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
    (.q .empty (.el .boolCode))

/-- Proof that `boolNotEl` is well-typed at `arrTy .empty (.el .boolCode) (.el .boolCode)`. -/
private theorem wfTm_boolNotEl :
    WfTm .empty boolNotEl (arrTy .empty (.el .boolCode) (.el .boolCode)) := by
  have hE : WfCtx .empty := .wfCtx_empty
  have hEl : WfTy .empty (.el .boolCode) := .wfTy_el (.wfTm_boolCode hE)
  have hElB : EqTy .empty (.el .boolCode) .bool := .eqTy_el_boolCode hE
  have hΓ : WfCtx (.ext .empty (.el .boolCode)) := .wfCtx_ext hE hEl
  have hB : WfTy (.ext .empty (.el .boolCode)) .bool := .wfTy_bool hΓ
  have hwk : WfSub (.ext .empty (.el .boolCode)) (.wk .empty (.el .boolCode)) .empty :=
    .wfSub_wk hE hEl
  have hC : WfTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool := .wfTy_bool (.wfCtx_ext hΓ hB)
  have hElwB : EqTy (.ext .empty (.el .boolCode))
      (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))) .bool :=
    .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hE) (.eqSub_refl hwk) hElB) (.eqTy_bool_subst hwk)
  have hq : WfTm (.ext .empty (.el .boolCode)) (.q .empty (.el .boolCode)) .bool :=
    .wfTm_conv (.wfTm_q hE hEl) (.eqCtx_refl hΓ) hElwB
  have hsubT := wfSub_subSingle hΓ hB (.wfTm_true hΓ)
  have hsubF := wfSub_subSingle hΓ hB (.wfTm_false hΓ)
  have hsubQ := wfSub_subSingle hΓ hB hq
  have ht : WfTm (.ext .empty (.el .boolCode)) .false
      (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
        (subSingle (.ext .empty (.el .boolCode)) .bool .true)) :=
    .wfTm_conv (.wfTm_false hΓ) (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hsubT))
  have hf : WfTm (.ext .empty (.el .boolCode)) .true
      (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
        (subSingle (.ext .empty (.el .boolCode)) .bool .false)) :=
    .wfTm_conv (.wfTm_true hΓ) (.eqCtx_refl hΓ) (.eqTy_symm (.eqTy_bool_subst hsubF))
  have hbi : WfTm (.ext .empty (.el .boolCode))
      (.boolInd .bool .false .true (.q .empty (.el .boolCode)))
      (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))) :=
    .wfTm_conv (.wfTm_boolInd hC ht hf hq) (.eqCtx_refl hΓ)
      (.eqTy_trans (.eqTy_bool_subst hsubQ) (.eqTy_symm hElwB))
  exact .wfTm_lam hEl (.wfTy_substTy hwk hEl) hbi

/-- Proof that `idElBool` is well-typed at `arrTy .empty (.el .boolCode) (.el .boolCode)`. -/
private theorem wfTm_idElBool :
    WfTm .empty idElBool (arrTy .empty (.el .boolCode) (.el .boolCode)) := by
  have hE : WfCtx .empty := .wfCtx_empty
  have hEl : WfTy .empty (.el .boolCode) := .wfTy_el (.wfTm_boolCode hE)
  exact .wfTm_lam hEl (.wfTy_substTy (.wfSub_wk hE hEl) hEl) (.wfTm_q hE hEl)

/-- Applying `idElBool` in context `Γ₁ = (.ext .empty (.el .boolCode))` computes to its argument. -/
private theorem eqTm_app_idElBool_wk {x : RawTm}
    (hx : WfTm (.ext .empty (.el .boolCode)) x
      (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))) :
    EqTm (.ext .empty (.el .boolCode))
      (.app (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
        (.substTy .empty (.el .boolCode)
          (.comp (.ext .empty (.el .boolCode))
            (.wk (.ext .empty (.el .boolCode))
              (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))))
            (.wk .empty (.el .boolCode))))
        (.substTm .empty (arrTy .empty (.el .boolCode) (.el .boolCode)) idElBool
          (.wk .empty (.el .boolCode))) x)
      x (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))) := by
  set eb := RawTy.el .boolCode
  set Γ₁ := RawCtx.ext .empty eb
  set w := RawSub.wk .empty eb
  set eb' := RawTy.substTy .empty eb w
  set w2 := RawSub.wk Γ₁ eb'
  set lift := liftSub Γ₁ .empty eb w
  have hE : WfCtx .empty := .wfCtx_empty
  have hEl : WfTy .empty eb := .wfTy_el (.wfTm_boolCode hE)
  have hΓ₁ : WfCtx Γ₁ := .wfCtx_ext hE hEl
  have hw : WfSub Γ₁ w .empty := .wfSub_wk hE hEl
  have hEl' : WfTy Γ₁ eb' := .wfTy_substTy hw hEl
  have hlift : WfSub (.ext Γ₁ eb') lift Γ₁ := wfSub_liftSub hΓ₁ hEl hw
  have hsub : WfSub Γ₁ (subSingle Γ₁ eb' x) (.ext Γ₁ eb') := wfSub_subSingle hΓ₁ hEl' hx
  have hcomp_lift : EqTy (.ext Γ₁ eb') (.substTy Γ₁ eb' lift)
      (.substTy .empty eb (.comp Γ₁ w2 w)) :=
    .eqTy_trans (.eqTy_substTy_comp hlift hw hEl)
      (.eqTy_substTy_cong (.eqCtx_refl hE) (.eqSub_ext_wk (.wfSub_comp (.wfSub_wk hΓ₁ hEl') hw) hEl
        (.wfTm_conv (.wfTm_q hΓ₁ hEl') (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl'))
          (.eqTy_substTy_comp (.wfSub_wk hΓ₁ hEl') hw hEl))) (.eqTy_refl hEl))
  have hlam_s : EqTm Γ₁ (.substTm .empty (arrTy .empty eb eb) idElBool w)
      (.lam eb' (.substTy .empty eb (.comp Γ₁ w2 w)) (.substTm Γ₁ eb' (.q .empty eb) lift))
      (.pi eb' (.substTy .empty eb (.comp Γ₁ w2 w))) :=
    .eqTm_conv (.eqTm_trans (.eqTm_conv (.eqTm_lam_subst hw hEl hEl' (.wfTm_q hE hEl))
        (.eqCtx_refl hΓ₁) (.eqTy_pi_subst hw hEl hEl'))
      (.eqTm_lam_cong (.eqTy_refl hEl') hcomp_lift
        (.eqTm_refl (.wfTm_substTm hlift hEl' (.wfTm_q hE hEl)))))
      (.eqCtx_refl hΓ₁) (.eqTy_pi_cong (.eqTy_refl hEl') hcomp_lift)
  have hcod : WfTy (.ext Γ₁ eb') (.substTy .empty eb (.comp Γ₁ w2 w)) :=
    .wfTy_substTy (.wfSub_comp (.wfSub_wk hΓ₁ hEl') hw) hEl
  have hq_lift : EqTm (.ext Γ₁ eb') (.substTm Γ₁ eb' (.q .empty eb) lift) (.q Γ₁ eb')
      (.substTy .empty eb (.comp Γ₁ w2 w)) :=
    .eqTm_conv (.eqTm_q_ext (.wfSub_comp (.wfSub_wk hΓ₁ hEl') hw) hEl
        (.wfTm_conv (.wfTm_q hΓ₁ hEl') (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl'))
          (.eqTy_substTy_comp (.wfSub_wk hΓ₁ hEl') hw hEl)))
      (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl')) (.eqTy_refl hcod)
  have hty_sub : EqTy Γ₁ (.substTy (.ext Γ₁ eb') (.substTy .empty eb (.comp Γ₁ w2 w))
      (subSingle Γ₁ eb' x)) eb' :=
    .eqTy_trans (.eqTy_substTy_comp hsub (.wfSub_comp (.wfSub_wk hΓ₁ hEl') hw) hEl)
      (.eqTy_substTy_cong (.eqCtx_refl hE)
        (.eqSub_trans (.eqSub_symm (.eqSub_comp_assoc hsub (.wfSub_wk hΓ₁ hEl') hw))
          (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓ₁) (eqSub_subSingle_wk hΓ₁ hEl' hx)
            (.eqSub_refl hw)) (.eqSub_id_comp hw))) (.eqTy_refl hEl))
  have hstep1 := Judge.eqTm_app_cong (.eqTy_refl hEl') (.eqTy_refl hcod) hlam_s (.eqTm_refl hx)
  have hstep2 := Judge.eqTm_pi_beta hEl' hcod
    (.wfTm_conv (.wfTm_substTm hlift hEl' (.wfTm_q hE hEl)) (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl'))
      hcomp_lift) hx
  have hstep3 := Judge.eqTm_substTm_cong (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl')) (.eqTy_refl hcod)
    (.eqSub_refl hsub) hq_lift
  have hstep4 : EqTm Γ₁ (.substTm (.ext Γ₁ eb') (.substTy .empty eb (.comp Γ₁ w2 w))
        (.q Γ₁ eb') (subSingle Γ₁ eb' x)) x eb' :=
    .eqTm_trans
      (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl'))
          (.eqTy_symm (.eqTy_substTy_comp (.wfSub_wk hΓ₁ hEl') hw hEl)) (.eqSub_refl hsub)
          (.eqTm_refl (.wfTm_conv (.wfTm_q hΓ₁ hEl') (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl'))
            (.eqTy_substTy_comp (.wfSub_wk hΓ₁ hEl') hw hEl))))
        (.eqCtx_refl hΓ₁) hty_sub)
      (.eqTm_conv (.eqTm_q_ext (.wfSub_id hΓ₁) hEl'
          (.wfTm_conv hx (.eqCtx_refl hΓ₁) (.eqTy_symm (.eqTy_substTy_id hEl'))))
        (.eqCtx_refl hΓ₁) (.eqTy_substTy_id hEl'))
  exact .eqTm_trans (.eqTm_conv hstep1 (.eqCtx_refl hΓ₁) hty_sub)
    (.eqTm_trans (.eqTm_conv hstep2 (.eqCtx_refl hΓ₁) hty_sub)
      (.eqTm_trans (.eqTm_conv hstep3 (.eqCtx_refl hΓ₁) hty_sub) hstep4))

/-- Right/left inverse witness `∀ y : El boolCode, id (id y) = y` for `ua` on `idElBool`. -/
private theorem wfTm_idElBool_inv :
    ∃ inv, WfTm .empty inv (uaRightInvTy .empty .boolCode .boolCode idElBool idElBool) := by
  set eb := RawTy.el .boolCode
  set Γ₁ := RawCtx.ext .empty eb
  set w := RawSub.wk .empty eb
  set eb' := RawTy.substTy .empty eb w
  set w2 := RawSub.wk Γ₁ eb'
  set f' := RawTm.substTm .empty (arrTy .empty eb eb) idElBool w
  set gx := RawTm.app eb' (.substTy .empty eb (.comp Γ₁ w2 w)) f' (.q .empty eb)
  set fgx := RawTm.app eb' (.substTy .empty eb (.comp Γ₁ w2 w)) f' gx
  have hE : WfCtx .empty := .wfCtx_empty
  have hEl : WfTy .empty eb := .wfTy_el (.wfTm_boolCode hE)
  have hΓ₁ : WfCtx Γ₁ := .wfCtx_ext hE hEl
  have hEl' : WfTy Γ₁ eb' := .wfTy_substTy (.wfSub_wk hE hEl) hEl
  have hq : WfTm Γ₁ (.q .empty eb) eb' := .wfTm_q hE hEl
  have hgx_eq : EqTm Γ₁ gx (.q .empty eb) eb' := eqTm_app_idElBool_wk hq
  have hf'_wf : WfTm Γ₁ f' (.pi eb' (.substTy .empty eb (.comp Γ₁ w2 w))) :=
    .wfTm_conv (.wfTm_substTm (.wfSub_wk hE hEl) (wfTy_arrTy hE hEl hEl) wfTm_idElBool)
      (.eqCtx_refl hΓ₁)
      (.eqTy_trans (.eqTy_pi_subst (.wfSub_wk hE hEl) hEl hEl')
        (.eqTy_pi_cong (.eqTy_refl hEl')
          (.eqTy_trans (.eqTy_substTy_comp (wfSub_liftSub hΓ₁ hEl (.wfSub_wk hE hEl))
              (.wfSub_wk hE hEl) hEl)
            (.eqTy_substTy_cong (.eqCtx_refl hE)
              (.eqSub_ext_wk (.wfSub_comp (.wfSub_wk hΓ₁ hEl') (.wfSub_wk hE hEl)) hEl
                (.wfTm_conv (.wfTm_q hΓ₁ hEl') (.eqCtx_refl (.wfCtx_ext hΓ₁ hEl'))
                  (.eqTy_substTy_comp (.wfSub_wk hΓ₁ hEl') (.wfSub_wk hE hEl) hEl)))
              (.eqTy_refl hEl)))))
  have hcod : WfTy (.ext Γ₁ eb') (.substTy .empty eb (.comp Γ₁ w2 w)) :=
    .wfTy_substTy (.wfSub_comp (.wfSub_wk hΓ₁ hEl') (.wfSub_wk hE hEl)) hEl
  have hty_app : ∀ {x : RawTm} (hx : WfTm Γ₁ x eb'),
      EqTy Γ₁ (.substTy (.ext Γ₁ eb') (.substTy .empty eb (.comp Γ₁ w2 w))
        (subSingle Γ₁ eb' x)) eb' := fun {x} hx ↦
    .eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hΓ₁ hEl' hx)
        (.wfSub_comp (.wfSub_wk hΓ₁ hEl') (.wfSub_wk hE hEl)) hEl)
      (.eqTy_substTy_cong (.eqCtx_refl hE)
        (.eqSub_trans (.eqSub_symm (.eqSub_comp_assoc (wfSub_subSingle hΓ₁ hEl' hx)
            (.wfSub_wk hΓ₁ hEl') (.wfSub_wk hE hEl)))
          (.eqSub_trans (.eqSub_comp_cong (.eqCtx_refl hΓ₁) (eqSub_subSingle_wk hΓ₁ hEl' hx)
            (.eqSub_refl (.wfSub_wk hE hEl))) (.eqSub_id_comp (.wfSub_wk hE hEl))))
        (.eqTy_refl hEl))
  have hgx_wf : WfTm Γ₁ gx eb' :=
    .wfTm_conv (.wfTm_app hEl' hcod hf'_wf hq) (.eqCtx_refl hΓ₁) (hty_app hq)
  have hfgx_wf : WfTm Γ₁ fgx eb' :=
    .wfTm_conv (.wfTm_app hEl' hcod hf'_wf hgx_wf) (.eqCtx_refl hΓ₁) (hty_app hgx_wf)
  have hfgx_eq : EqTm Γ₁ fgx (.q .empty eb) eb' :=
    .eqTm_trans (eqTm_app_idElBool_wk hgx_wf) hgx_eq
  have hα : WfTmEq Γ₁ (.refl (.q .empty eb)) fgx (.q .empty eb) eb' :=
    .wfTmEq_conv (.wfTmEq_refl hq) (.eqCtx_refl hΓ₁) (.eqTy_refl hEl')
      (.eqTm_symm hfgx_eq) (.eqTm_refl hq)
  exact ⟨.lam eb (.idTy eb' fgx (.q .empty eb))
      (.homIntro eb' fgx (.q .empty eb) (.refl (.q .empty eb))),
    .wfTm_lam hEl (.wfTy_idTy hEl' hfgx_wf hq) (.wfTm_homIntro hEl' hα)⟩

/-- **Unconditional Non-Degenerate Witness (Computational Univalence + Theorem 27 + Canonicity)**:
Constructs a closed non-canonical 2DTT boolean `M := coeU (ua idElBool) (app boolNotEl true)`
combining computational univalence (`ua`), `coeU`, `boolInd`, `lam`, and `app`, verifies its
well-typedness `• ⊢ M : Bool`, applies `canonicity_bool_unique`, and proves `M ≡ false` while
`¬ (M ≡ true)`. -/
theorem canonicity_nonvacuity_ua_witness :
    ∃ M : RawTm, WfTm .empty M .bool ∧
      EqTm .empty M .false .bool ∧ ¬ EqTm .empty M .true .bool := by
  have hE : WfCtx .empty := .wfCtx_empty
  have hEl : WfTy .empty (.el .boolCode) := .wfTy_el (.wfTm_boolCode hE)
  have hElB : EqTy .empty (.el .boolCode) .bool := .eqTy_el_boolCode hE
  have hwk : WfSub (.ext .empty (.el .boolCode)) (.wk .empty (.el .boolCode)) .empty :=
    .wfSub_wk hE hEl
  have htrueEl : WfTm .empty .true (.el .boolCode) :=
    .wfTm_conv (.wfTm_true hE) (.eqCtx_refl hE) (.eqTy_symm hElB)
  have hsubT := wfSub_subSingle hE hEl htrueEl
  have hty_sub : EqTy .empty (.substTy (.ext .empty (.el .boolCode))
      (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
      (subSingle .empty (.el .boolCode) .true)) (.el .boolCode) :=
    .eqTy_trans (.eqTy_substTy_comp hsubT hwk hEl)
      (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hE)
        (eqSub_subSingle_wk hE hEl htrueEl) (.eqTy_refl hEl)) (.eqTy_substTy_id hEl))
  set appNot := RawTm.app (.el .boolCode)
    (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))) boolNotEl .true
  have happNot_wf : WfTm .empty appNot (.el .boolCode) :=
    .wfTm_conv (.wfTm_app hEl (.wfTy_substTy hwk hEl) wfTm_boolNotEl htrueEl)
      (.eqCtx_refl hE) hty_sub
  obtain ⟨inv, hinv⟩ := wfTm_idElBool_inv
  have hua : WfTmEq .empty (.ua .boolCode .boolCode idElBool idElBool inv inv)
      .boolCode .boolCode .univ :=
    .wfTmEq_ua (.wfTm_boolCode hE) (.wfTm_boolCode hE) wfTm_idElBool wfTm_idElBool hinv hinv
  set M := coeU .empty .boolCode .boolCode
    (.ua .boolCode .boolCode idElBool idElBool inv inv) appNot
  have hM_el : WfTm .empty M (.el .boolCode) :=
    wfTm_coeU hE (.wfTm_boolCode hE) (.wfTm_boolCode hE) hua happNot_wf
  have hM_bool : WfTm .empty M .bool := .wfTm_conv hM_el (.eqCtx_refl hE) hElB
  have hcoe : EqTm .empty M
      (.app (.el .boolCode) (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
        idElBool appNot) (.el .boolCode) :=
    eqTm_computational_univalence (.wfTm_boolCode hE) (.wfTm_boolCode hE)
      wfTm_idElBool wfTm_idElBool hinv hinv happNot_wf
  have hid_app : EqTm .empty
      (.app (.el .boolCode) (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
        idElBool appNot) appNot (.el .boolCode) := by
    have hsubA := wfSub_subSingle hE hEl happNot_wf
    have htyA : EqTy .empty (.substTy (.ext .empty (.el .boolCode))
        (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
        (subSingle .empty (.el .boolCode) appNot)) (.el .boolCode) :=
      .eqTy_trans (.eqTy_substTy_comp hsubA hwk hEl)
        (.eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hE)
          (eqSub_subSingle_wk hE hEl happNot_wf) (.eqTy_refl hEl)) (.eqTy_substTy_id hEl))
    exact .eqTm_trans
      (.eqTm_conv (.eqTm_pi_beta hEl (.wfTy_substTy hwk hEl) (.wfTm_q hE hEl) happNot_wf)
        (.eqCtx_refl hE) htyA)
      (.eqTm_conv (.eqTm_q_ext (.wfSub_id hE) hEl
          (.wfTm_conv happNot_wf (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hEl))))
        (.eqCtx_refl hE) (.eqTy_substTy_id hEl))
  have hnot_true : EqTm .empty appNot .false .bool := by
    have hΓ := Judge.wfCtx_ext hE hEl
    have hB := Judge.wfTy_bool hΓ
    have hElwB : EqTy (.ext .empty (.el .boolCode))
        (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))) .bool :=
      .eqTy_trans (.eqTy_substTy_cong (.eqCtx_refl hE) (.eqSub_refl hwk) hElB)
        (.eqTy_bool_subst hwk)
    have hq : WfTm (.ext .empty (.el .boolCode)) (.q .empty (.el .boolCode)) .bool :=
      .wfTm_conv (.wfTm_q hE hEl) (.eqCtx_refl hΓ) hElwB
    have hbi_wf : WfTm (.ext .empty (.el .boolCode))
        (.boolInd .bool .false .true (.q .empty (.el .boolCode)))
        (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode))) :=
      .wfTm_conv (.wfTm_boolInd (.wfTy_bool (.wfCtx_ext hΓ hB))
          (.wfTm_conv (.wfTm_false hΓ) (.eqCtx_refl hΓ)
            (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_true hΓ)))))
          (.wfTm_conv (.wfTm_true hΓ) (.eqCtx_refl hΓ)
            (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_false hΓ))))) hq)
        (.eqCtx_refl hΓ)
        (.eqTy_trans (.eqTy_bool_subst (wfSub_subSingle hΓ hB hq)) (.eqTy_symm hElwB))
    have hbeta := Judge.eqTm_conv
      (.eqTm_pi_beta hEl (.wfTy_substTy hwk hEl) hbi_wf htrueEl) (.eqCtx_refl hE)
      (.eqTy_trans hty_sub hElB)
    have hsub_bi : EqTm .empty
        (.substTm (.ext .empty (.el .boolCode))
          (.substTy .empty (.el .boolCode) (.wk .empty (.el .boolCode)))
          (.boolInd .bool .false .true (.q .empty (.el .boolCode)))
          (subSingle .empty (.el .boolCode) .true))
        (.boolInd (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
            (liftSub .empty (.ext .empty (.el .boolCode)) .bool
              (subSingle .empty (.el .boolCode) .true)))
          (.substTm (.ext .empty (.el .boolCode))
            (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
              (subSingle (.ext .empty (.el .boolCode)) .bool .true))
            .false (subSingle .empty (.el .boolCode) .true))
          (.substTm (.ext .empty (.el .boolCode))
            (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
              (subSingle (.ext .empty (.el .boolCode)) .bool .false))
            .true (subSingle .empty (.el .boolCode) .true))
          (.substTm (.ext .empty (.el .boolCode)) .bool (.q .empty (.el .boolCode))
            (subSingle .empty (.el .boolCode) .true))) .bool := by
      have h1 := Judge.eqTm_substTm_cong (.eqCtx_refl hΓ)
        (.eqTy_trans hElwB (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB hq))))
        (.eqSub_refl hsubT) (.eqTm_refl hbi_wf)
      have h2 := Judge.eqTm_boolInd_subst hsubT (.wfTy_bool (.wfCtx_ext hΓ hB))
        (.wfTm_conv (.wfTm_false hΓ) (.eqCtx_refl hΓ)
          (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_true hΓ)))))
        (.wfTm_conv (.wfTm_true hΓ) (.eqCtx_refl hΓ)
          (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_false hΓ))))) hq
      exact .eqTm_trans (.eqTm_conv h1 (.eqCtx_refl hE) (.eqTy_trans hty_sub hElB))
        (.eqTm_conv h2 (.eqCtx_refl hE)
          (.eqTy_bool_subst (.wfSub_ext hsubT hB (.wfTm_substTm hsubT hB hq))))
    have hq_sub : EqTm .empty (.substTm (.ext .empty (.el .boolCode)) .bool
        (.q .empty (.el .boolCode)) (subSingle .empty (.el .boolCode) .true)) .true .bool :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ) (.eqTy_symm hElwB)
          (.eqSub_refl hsubT) (.eqTm_refl hq)) (.eqCtx_refl hE) (.eqTy_bool_subst hsubT))
        (.eqTm_conv (.eqTm_q_ext (.wfSub_id hE) hEl
            (.wfTm_conv htrueEl (.eqCtx_refl hE) (.eqTy_symm (.eqTy_substTy_id hEl))))
          (.eqCtx_refl hE) (.eqTy_trans (.eqTy_substTy_id hEl) hElB))
    have hlift_b : WfSub (.ext .empty .bool)
        (liftSub .empty (.ext .empty (.el .boolCode)) .bool
          (subSingle .empty (.el .boolCode) .true))
        (.ext (.ext .empty (.el .boolCode)) .bool) :=
      .wfSub_conv (wfSub_liftSub hE hB hsubT)
        (.eqCtx_ext (.eqCtx_refl hE) (.eqTy_bool_subst hsubT)) (.eqCtx_refl (.wfCtx_ext hΓ hB))
    have hCb_eq : EqTy (.ext .empty .bool)
        (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
          (liftSub .empty (.ext .empty (.el .boolCode)) .bool
            (subSingle .empty (.el .boolCode) .true))) .bool :=
      .eqTy_bool_subst hlift_b
    have hf_sub : EqTm .empty
        (.substTm (.ext .empty (.el .boolCode))
          (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
            (subSingle (.ext .empty (.el .boolCode)) .bool .true))
          .false (subSingle .empty (.el .boolCode) .true)) .false .bool :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ)
          (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_true hΓ))) (.eqSub_refl hsubT)
          (.eqTm_refl (.wfTm_conv (.wfTm_false hΓ) (.eqCtx_refl hΓ)
            (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_true hΓ)))))))
          (.eqCtx_refl hE) (.eqTy_trans (.eqTy_substTy_comp hsubT
            (wfSub_subSingle hΓ hB (.wfTm_true hΓ)) (.wfTy_bool (.wfCtx_ext hΓ hB)))
            (.eqTy_bool_subst (.wfSub_comp hsubT (wfSub_subSingle hΓ hB (.wfTm_true hΓ))))))
        (.eqTm_false_subst hsubT)
    have ht_sub : EqTm .empty
        (.substTm (.ext .empty (.el .boolCode))
          (.substTy (.ext (.ext .empty (.el .boolCode)) .bool) .bool
            (subSingle (.ext .empty (.el .boolCode)) .bool .false))
          .true (subSingle .empty (.el .boolCode) .true)) .true .bool :=
      .eqTm_trans (.eqTm_conv (.eqTm_substTm_cong (.eqCtx_refl hΓ)
          (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_false hΓ))) (.eqSub_refl hsubT)
          (.eqTm_refl (.wfTm_conv (.wfTm_true hΓ) (.eqCtx_refl hΓ)
            (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hΓ hB (.wfTm_false hΓ)))))))
          (.eqCtx_refl hE) (.eqTy_trans (.eqTy_substTy_comp hsubT
            (wfSub_subSingle hΓ hB (.wfTm_false hΓ)) (.wfTy_bool (.wfCtx_ext hΓ hB)))
            (.eqTy_bool_subst (.wfSub_comp hsubT (wfSub_subSingle hΓ hB (.wfTm_false hΓ))))))
        (.eqTm_true_subst hsubT)
    have hBe := Judge.wfTy_bool hE
    have hq_sub_wf : WfTm .empty (.substTm (.ext .empty (.el .boolCode)) .bool
        (.q .empty (.el .boolCode)) (subSingle .empty (.el .boolCode) .true)) .bool :=
      .wfTm_conv (.wfTm_substTm hsubT hB hq) (.eqCtx_refl hE) (.eqTy_bool_subst hsubT)
    have hbi_cong := Judge.eqTm_boolInd_cong hCb_eq
      (.eqTm_conv hf_sub (.eqCtx_refl hE)
        (.eqTy_symm (.eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hE hBe (.wfTm_true hE))
          hlift_b (.wfTy_bool (.wfCtx_ext hΓ hB)))
          (.eqTy_bool_subst (.wfSub_comp (wfSub_subSingle hE hBe (.wfTm_true hE)) hlift_b)))))
      (.eqTm_conv ht_sub (.eqCtx_refl hE)
        (.eqTy_symm (.eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hE hBe (.wfTm_false hE))
          hlift_b (.wfTy_bool (.wfCtx_ext hΓ hB)))
          (.eqTy_bool_subst (.wfSub_comp (wfSub_subSingle hE hBe (.wfTm_false hE)) hlift_b)))))
      hq_sub
    have hbi_red := Judge.eqTm_boolInd_true (.wfTy_bool (.wfCtx_ext hE hBe))
      (.wfTm_conv (.wfTm_false hE) (.eqCtx_refl hE)
        (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hE hBe (.wfTm_true hE)))))
      (.wfTm_conv (.wfTm_true hE) (.eqCtx_refl hE)
        (.eqTy_symm (.eqTy_bool_subst (wfSub_subSingle hE hBe (.wfTm_false hE)))))
    exact .eqTm_trans hbeta (.eqTm_trans hsub_bi
      (.eqTm_trans (.eqTm_conv hbi_cong (.eqCtx_refl hE)
          (.eqTy_trans (.eqTy_substTy_comp (wfSub_subSingle hE hBe hq_sub_wf)
            hlift_b (.wfTy_bool (.wfCtx_ext hΓ hB)))
            (.eqTy_bool_subst (.wfSub_comp (wfSub_subSingle hE hBe hq_sub_wf)
              hlift_b))))
        (.eqTm_conv hbi_red (.eqCtx_refl hE)
          (.eqTy_bool_subst (wfSub_subSingle hE hBe (.wfTm_true hE))))))
  have hM_false : EqTm .empty M .false .bool :=
    .eqTm_trans (.eqTm_conv (.eqTm_trans hcoe hid_app) (.eqCtx_refl hE) hElB) hnot_true
  rcases canonicity_bool_unique hM_bool with ⟨ht, hnf⟩ | ⟨hf, hnt⟩
  · exact absurd hM_false hnf
  · exact ⟨M, hM_bool, hf, hnt⟩

end

end Papers.arxiv_2308_09621
