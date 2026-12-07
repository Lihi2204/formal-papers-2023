module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, Alexander V. Gheorghiu, David J.
   Pym, "Proof-theoretic Semantics for the Logic of Bunched Implications", arXiv:2311.16719
   (v2), https://arxiv.org/abs/2311.16719v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16719.BaseSemantics

/-!
# Preliminary Properties of Support in BI Base-Extension Semantics

Formalization of Section 3.3 (`sec:preliminary`) of *Proof-theoretic Semantics for the Logic
of Bunched Implications* (`arXiv:2311.16719v2`): monotonicity of formula, bunch, and contextual
support with respect to base and bunch extensions, equivalence of validity with empty-base
support, identity support for atomic bunches, deep structural weakening and contraction on
resources and formula bunches, coherent-equivalence invariance of support, and compositionality
of contextual support under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16719.supportsFormula_mono_base`,
  `Papers.arxiv_2311_16719.supportsFormula_mono_resource`,
  `Papers.arxiv_2311_16719.supportsFormula_mono`: monotonicity of formula support across bases
  and resources.
- `Papers.arxiv_2311_16719.supportsBunch_mono_base`,
  `Papers.arxiv_2311_16719.supportsBunch_mono_resource`,
  `Papers.arxiv_2311_16719.supportsBunch_mono`: monotonicity of bunch support across bases and
  resources.
- `Papers.arxiv_2311_16719.supportsCtx_mono_base`,
  `Papers.arxiv_2311_16719.supportsCtx_mono_resource`: monotonicity of contextual support.
- `Papers.arxiv_2311_16719.valid_iff_supportsCtx_empty`: equivalence between validity and
  empty-context support in the empty base.
- `Papers.arxiv_2311_16719.supportsBunch_self`: every atomic bunch supports itself.
- `Papers.arxiv_2311_16719.supportsFormula_weaken_deep`,
  `Papers.arxiv_2311_16719.supportsFormula_contract_deep`: deep additive weakening and
  contraction on resource bunches in formula support.
- `Papers.arxiv_2311_16719.supportsBunch_weaken_deep`,
  `Papers.arxiv_2311_16719.supportsBunch_contract_deep`: deep additive weakening and
  contraction on formula bunches in bunch support.
- `Papers.arxiv_2311_16719.supportsBunch_equiv_iff`: invariance of bunch support under
  coherent equivalence.
- `Papers.arxiv_2311_16719.supportsCtx_comp`,
  `Papers.arxiv_2311_16719.supportsCtx_comp_bunch`: compositionality of contextual support.

## Source correspondence

- `manuscript.tex` (`prop:monotonicity`, line 875;
  `lem:supp-formula-monotone-on-bases`, line 881; `lem:supp-formula-monotone-on-resource`,
  line 905): `supportsFormula_mono_base`, `supportsFormula_mono_resource`,
  `supportsFormula_mono`.
- `lem:supp-bunch-monotone-on-bases` (line 957), `lem:supp-bunch-monotone-on-resource`
  (line 972): `supportsBunch_mono_base`, `supportsBunch_mono_resource`, `supportsBunch_mono`.
- Empty-base characterization of validity (line 992): `valid_iff_supportsCtx_empty`.
- `prop:support-identity` (line 1002): `supportsBunch_self`.
- `prop:supp-resource-weaken-contract-deep` (line 1019): `supportsFormula_weaken_deep`,
  `supportsFormula_contract_deep`.
- `lem:supp-bunch-weaken-contract-deep` (line 1056): `supportsBunch_weaken_deep`,
  `supportsBunch_contract_deep`.
- `lem:support-compositionality` (line 1084): `supportsCtx_comp`, `supportsCtx_comp_bunch`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u

/-! ### Monotonicity of Support and Empty-Base Validity -/

/-- Formula support is monotone with respect to base extension `B ⊆ C`. -/
theorem supportsFormula_mono_base {At : Type u} {B C : Base At} {T : Bunch At}
    {φ : BIFormula At} (h : SupportsFormula B T φ) (hBC : B ⊆ C) :
    SupportsFormula C T φ := by
  cases φ with
  | atom p =>
    rw [supportsFormula_atom_iff] at h ⊢
    exact BaseDerives.mono_base hBC h
  | top =>
    rw [supportsFormula_top_iff] at h ⊢
    exact fun _ hCX U p hU => h (hBC.trans hCX) U p hU
  | bot =>
    rw [supportsFormula_bot_iff] at h ⊢
    intro U p
    rw [supportsFormula_atom_iff]
    exact BaseDerives.mono_base hBC ((supportsFormula_atom_iff B (U.plug T) p).mp (h U p))
  | mtop =>
    rw [supportsFormula_mtop_iff] at h ⊢
    exact fun _ hCX U p hU => h (hBC.trans hCX) U p hU
  | and _ _ =>
    rw [supportsFormula_and_iff] at h ⊢
    exact fun _ hCX U p hCtx => h (hBC.trans hCX) U p hCtx
  | or _ _ =>
    rw [supportsFormula_or_iff] at h ⊢
    exact fun _ hCX U p h1 h2 => h (hBC.trans hCX) U p h1 h2
  | imp _ _ =>
    rw [supportsFormula_imp_iff, supportsCtx_iff] at h ⊢
    exact fun _ hCX U hU => h (hBC.trans hCX) U hU
  | mand _ _ =>
    rw [supportsFormula_mand_iff] at h ⊢
    exact fun _ hCX U p hCtx => h (hBC.trans hCX) U p hCtx
  | wand _ _ =>
    rw [supportsFormula_wand_iff, supportsCtx_iff] at h ⊢
    exact fun _ hCX U hU => h (hBC.trans hCX) U hU

private theorem supportsFormula_atom_mono_plug {At : Type u} {X : Base At} (U : CtxBunch At)
    {S T : Bunch At} {p : At} (hST : S ⪰ T)
    (h : SupportsFormula X (U.plug T) (.atom p)) :
    SupportsFormula X (U.plug S) (.atom p) := by
  rw [supportsFormula_atom_iff] at h ⊢
  exact BaseDerives.mono_bunchExt (BunchExt.plug U hST) h

/-- Formula support is monotone with respect to bunch extension `S ⪰ T`. -/
theorem supportsFormula_mono_resource {At : Type u} {B : Base At} {S T : Bunch At}
    {φ : BIFormula At} (h : SupportsFormula B T φ) (hST : S ⪰ T) :
    SupportsFormula B S φ := by
  induction φ generalizing B S T with
  | atom p =>
    rw [supportsFormula_atom_iff] at h ⊢
    exact BaseDerives.mono_bunchExt hST h
  | top =>
    rw [supportsFormula_top_iff] at h ⊢
    exact fun _ hBX U _ hU => supportsFormula_atom_mono_plug U hST (h hBX U _ hU)
  | bot =>
    rw [supportsFormula_bot_iff] at h ⊢
    exact fun U _ => supportsFormula_atom_mono_plug U hST (h U _)
  | mtop =>
    rw [supportsFormula_mtop_iff] at h ⊢
    exact fun _ hBX U _ hU => supportsFormula_atom_mono_plug U hST (h hBX U _ hU)
  | and _ _ _ _ =>
    rw [supportsFormula_and_iff] at h ⊢
    exact fun _ hBX U _ hCtx => supportsFormula_atom_mono_plug U hST (h hBX U _ hCtx)
  | or _ _ _ _ =>
    rw [supportsFormula_or_iff] at h ⊢
    exact fun _ hBX U _ h1 h2 => supportsFormula_atom_mono_plug U hST (h hBX U _ h1 h2)
  | imp _ _ _ ihψ =>
    rw [supportsFormula_imp_iff, supportsCtx_iff] at h ⊢
    exact fun _ hBX U hU => ihψ (h hBX U hU) (BunchExt.acomma_left U hST)
  | mand _ _ _ _ =>
    rw [supportsFormula_mand_iff] at h ⊢
    exact fun _ hBX U _ hCtx => supportsFormula_atom_mono_plug U hST (h hBX U _ hCtx)
  | wand _ _ _ ihψ =>
    rw [supportsFormula_wand_iff, supportsCtx_iff] at h ⊢
    exact fun _ hBX U hU => ihψ (h hBX U hU) (BunchExt.mcomma_left U hST)

/-- Joint monotonicity of formula support with respect to base extension `B ⊆ C` and bunch
extension `S ⪰ T`. -/
theorem supportsFormula_mono {At : Type u} {B C : Base At} {S T : Bunch At}
    {φ : BIFormula At} (h : SupportsFormula B T φ) (hBC : B ⊆ C) (hST : S ⪰ T) :
    SupportsFormula C S φ :=
  supportsFormula_mono_resource (supportsFormula_mono_base h hBC) hST

/-- Formula support is invariant under coherent equivalence of the supporting atomic bunch. -/
theorem supportsFormula_equiv_iff {At : Type u} {B : Base At} {S T : Bunch At}
    {φ : BIFormula At} (hEq : S ≡ T) :
    SupportsFormula B S φ ↔ SupportsFormula B T φ :=
  ⟨fun h => supportsFormula_mono_resource h (BunchExt.of_equiv hEq.symm),
   fun h => supportsFormula_mono_resource h (BunchExt.of_equiv hEq)⟩

/-- Bunch support is monotone with respect to base extension `B ⊆ C`. -/
theorem supportsBunch_mono_base {At : Type u} {B C : Base At} {T : Bunch At}
    {Γ : Bunch (BIFormula At)} (h : SupportsBunch B T Γ) (hBC : B ⊆ C) :
    SupportsBunch C T Γ := by
  induction Γ generalizing T with
  | leaf φ =>
    rw [supportsBunch_leaf_iff] at h ⊢
    exact supportsFormula_mono_base h hBC
  | aunit =>
    rw [supportsBunch_aunit_iff]
    trivial
  | munit =>
    rw [supportsBunch_munit_iff] at h ⊢
    exact h
  | acomma Γ₁ Γ₂ ih₁ ih₂ =>
    rw [supportsBunch_acomma_iff] at h ⊢
    rcases h with ⟨Q₁, Q₂, hT1, hT2, h1, h2⟩
    exact ⟨Q₁, Q₂, hT1, hT2, ih₁ h1, ih₂ h2⟩
  | mcomma Γ₁ Γ₂ ih₁ ih₂ =>
    rw [supportsBunch_mcomma_iff] at h ⊢
    rcases h with ⟨Q₁, Q₂, hT, h1, h2⟩
    exact ⟨Q₁, Q₂, hT, ih₁ h1, ih₂ h2⟩

/-- Bunch support is monotone with respect to bunch extension `S ⪰ T`. -/
theorem supportsBunch_mono_resource {At : Type u} {B : Base At} {S T : Bunch At}
    {Γ : Bunch (BIFormula At)} (h : SupportsBunch B T Γ) (hST : S ⪰ T) :
    SupportsBunch B S Γ := by
  cases Γ with
  | leaf φ =>
    rw [supportsBunch_leaf_iff] at h ⊢
    exact supportsFormula_mono_resource h hST
  | aunit =>
    rw [supportsBunch_aunit_iff]
    trivial
  | munit =>
    rw [supportsBunch_munit_iff] at h ⊢
    exact BunchExt.trans hST h
  | acomma Γ₁ Γ₂ =>
    rw [supportsBunch_acomma_iff] at h ⊢
    rcases h with ⟨Q₁, Q₂, hT1, hT2, h1, h2⟩
    exact ⟨Q₁, Q₂, BunchExt.trans hST hT1, BunchExt.trans hST hT2, h1, h2⟩
  | mcomma Γ₁ Γ₂ =>
    rw [supportsBunch_mcomma_iff] at h ⊢
    rcases h with ⟨Q₁, Q₂, hT, h1, h2⟩
    exact ⟨Q₁, Q₂, BunchExt.trans hST hT, h1, h2⟩

/-- Joint monotonicity of bunch support with respect to base extension `B ⊆ C` and bunch
extension `S ⪰ T`. -/
theorem supportsBunch_mono {At : Type u} {B C : Base At} {S T : Bunch At}
    {Γ : Bunch (BIFormula At)} (h : SupportsBunch B T Γ) (hBC : B ⊆ C) (hST : S ⪰ T) :
    SupportsBunch C S Γ :=
  supportsBunch_mono_resource (supportsBunch_mono_base h hBC) hST

/-- Bunch support is invariant under coherent equivalence of the supporting atomic bunch. -/
theorem supportsBunch_resource_equiv_iff {At : Type u} {B : Base At} {S T : Bunch At}
    {Γ : Bunch (BIFormula At)} (hEq : S ≡ T) :
    SupportsBunch B S Γ ↔ SupportsBunch B T Γ :=
  ⟨fun h => supportsBunch_mono_resource h (BunchExt.of_equiv hEq.symm),
   fun h => supportsBunch_mono_resource h (BunchExt.of_equiv hEq)⟩

/-- Contextual support is monotone with respect to base extension `B ⊆ C`. -/
theorem supportsCtx_mono_base {At : Type u} {B C : Base At} {R : CtxBunch At}
    {Γ : Bunch (BIFormula At)} {ψ : BIFormula At}
    (h : SupportsCtx B R Γ ψ) (hBC : B ⊆ C) : SupportsCtx C R Γ ψ := by
  rw [supportsCtx_iff] at h ⊢
  intro X hCX U hU
  exact h (hBC.trans hCX) U hU

/-- Contextual support is monotone with respect to pointwise bunch extension `S(T) ⪰ R(T)`. -/
theorem supportsCtx_mono_resource {At : Type u} {B : Base At} {R S : CtxBunch At}
    {Γ : Bunch (BIFormula At)} {ψ : BIFormula At}
    (h : SupportsCtx B R Γ ψ) (hSR : ∀ T : Bunch At, S.plug T ⪰ R.plug T) :
    SupportsCtx B S Γ ψ := by
  rw [supportsCtx_iff] at h ⊢
  intro X hBX U hU
  exact supportsFormula_mono_resource (h hBX U hU) (hSR U)

/-- Joint monotonicity of contextual support across bases and pointwise-stronger contexts. -/
theorem supportsCtx_mono {At : Type u} {B C : Base At} {R S : CtxBunch At}
    {Γ : Bunch (BIFormula At)} {ψ : BIFormula At}
    (h : SupportsCtx B R Γ ψ) (hBC : B ⊆ C) (hSR : ∀ T : Bunch At, S.plug T ⪰ R.plug T) :
    SupportsCtx C S Γ ψ :=
  supportsCtx_mono_resource (supportsCtx_mono_base h hBC) hSR

/-- Applying a contextual support judgment at an extended base `X ⊇ B` and supporting bunch `U`. -/
theorem supportsCtx_apply {At : Type u} {B X : Base At} {R : CtxBunch At}
    {Γ : Bunch (BIFormula At)} {ψ : BIFormula At} {U : Bunch At}
    (h : SupportsCtx B R Γ ψ) (hBX : B ⊆ X) (hU : SupportsBunch X U Γ) :
    SupportsFormula X (R.plug U) ψ :=
  (supportsCtx_iff B R Γ ψ).mp h hBX U hU

/-- Applying semantic validity of `Γ ▷ φ` to a bunch `S` supporting `Γ` in a base `B`. -/
theorem valid_apply {At : Type u} {Γ : Bunch (BIFormula At)} {φ : BIFormula At}
    (h : Valid Γ φ) {B : Base At} {S : Bunch At} (hS : SupportsBunch B S Γ) :
    SupportsFormula B S φ :=
  supportsCtx_apply ((valid_iff Γ φ).mp h B) Set.Subset.rfl hS

/-- A sequent `Γ ▷ φ` is valid if and only if empty-context support holds in `emptyBase`. -/
theorem valid_iff_supportsCtx_empty {At : Type u} (Γ : Bunch (BIFormula At))
    (φ : BIFormula At) :
    Valid Γ φ ↔ SupportsCtx emptyBase .hole Γ φ := by
  rw [valid_iff]
  refine ⟨fun h => h emptyBase, fun h B => supportsCtx_mono_base h (emptyBase_subset B)⟩

/-! ### Support Identity and Deep Structural Rules -/

/-- Support identity: every atomic bunch `P` supports its own formula image `P.map .atom` in
every base `B`. -/
theorem supportsBunch_self {At : Type u} (B : Base At) (P : Bunch At) :
    SupportsBunch B P (P.map .atom) := by
  induction P with
  | leaf p =>
    rw [Bunch.map_leaf, supportsBunch_leaf_iff, supportsFormula_atom_iff]
    exact BaseDerives.taut p
  | aunit =>
    rw [Bunch.map_aunit, supportsBunch_aunit_iff]
    trivial
  | munit =>
    rw [Bunch.map_munit, supportsBunch_munit_iff]
  | acomma P₁ P₂ ih₁ ih₂ =>
    rw [Bunch.map_acomma, supportsBunch_acomma_iff]
    exact ⟨P₁, P₂, BunchExt.acomma_weak P₁ P₂, BunchExt.acomma_weak_left P₁ P₂, ih₁, ih₂⟩
  | mcomma P₁ P₂ ih₁ ih₂ =>
    rw [Bunch.map_mcomma, supportsBunch_mcomma_iff]
    exact ⟨P₁, P₂, BunchExt.rfl, ih₁, ih₂⟩

/-- Additive-comma support reduces to supporting both components at the same resource bunch. -/
theorem supportsBunch_acomma_iff_and {At : Type u} (B : Base At) (S : Bunch At)
    (Γ Δ : Bunch (BIFormula At)) :
    SupportsBunch B S (.acomma Γ Δ) ↔ SupportsBunch B S Γ ∧ SupportsBunch B S Δ := by
  rw [supportsBunch_acomma_iff]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨S, S, BunchExt.rfl, BunchExt.rfl, h1, h2⟩⟩
  rintro ⟨Q₁, Q₂, hS1, hS2, h1, h2⟩
  exact ⟨supportsBunch_mono_resource h1 hS1, supportsBunch_mono_resource h2 hS2⟩

/-- Combining support of two components along an additive comma. -/
theorem supportsBunch_acomma_intro {At : Type u} {B : Base At} {S T : Bunch At}
    {Γ Δ : Bunch (BIFormula At)} (hS : SupportsBunch B S Γ) (hT : SupportsBunch B T Δ) :
    SupportsBunch B (.acomma S T) (.acomma Γ Δ) := by
  rw [supportsBunch_acomma_iff]
  exact ⟨S, T, BunchExt.acomma_weak S T, BunchExt.acomma_weak_left S T, hS, hT⟩

/-- Combining support of two components along a multiplicative comma. -/
theorem supportsBunch_mcomma_intro {At : Type u} {B : Base At} {S T : Bunch At}
    {Γ Δ : Bunch (BIFormula At)} (hS : SupportsBunch B S Γ) (hT : SupportsBunch B T Δ) :
    SupportsBunch B (.mcomma S T) (.mcomma Γ Δ) := by
  rw [supportsBunch_mcomma_iff]
  exact ⟨S, T, BunchExt.rfl, hS, hT⟩

/-- Plugging `Q` supporting `Γ` into an atomic context `C` yields a bunch supporting the
embedded formula context `(C.map .atom).plug Γ`. -/
theorem supportsBunch_plug_map_atom {At : Type u} (B : Base At) (C : CtxBunch At)
    {Q : Bunch At} {Γ : Bunch (BIFormula At)} (hQ : SupportsBunch B Q Γ) :
    SupportsBunch B (C.plug Q) ((C.map .atom).plug Γ) := by
  induction C with
  | hole =>
    simpa only [CtxBunch.plug_hole, CtxBunch.map_hole] using hQ
  | acommaLeft C' Θ ih => exact supportsBunch_acomma_intro ih (supportsBunch_self B Θ)
  | acommaRight Θ C' ih => exact supportsBunch_acomma_intro (supportsBunch_self B Θ) ih
  | mcommaLeft C' Θ ih => exact supportsBunch_mcomma_intro ih (supportsBunch_self B Θ)
  | mcommaRight Θ C' ih => exact supportsBunch_mcomma_intro (supportsBunch_self B Θ) ih

/-- Special case of `supportsBunch_plug_map_atom` when `Γ = P.map .atom`. -/
theorem supportsBunch_plug_map_atom_self {At : Type u} (B : Base At) (C : CtxBunch At)
    {Q P : Bunch At} (hQ : SupportsBunch B Q (P.map .atom)) :
    SupportsBunch B (C.plug Q) ((C.plug P).map .atom) := by
  rw [← CtxBunch.plug_map BIFormula.atom C P]
  exact supportsBunch_plug_map_atom B C hQ

/-- Deep right additive weakening on the resource bunch in formula support. -/
theorem supportsFormula_weaken_deep {At : Type u} {B : Base At} (P : CtxBunch At)
    (S S' : Bunch At) {φ : BIFormula At} (h : SupportsFormula B (P.plug S) φ) :
    SupportsFormula B (P.plug (.acomma S S')) φ :=
  supportsFormula_mono_resource h (BunchExt.plug P (BunchExt.acomma_weak S S'))

/-- Deep left additive weakening on the resource bunch in formula support. -/
theorem supportsFormula_weaken_left_deep {At : Type u} {B : Base At} (P : CtxBunch At)
    (S' S : Bunch At) {φ : BIFormula At} (h : SupportsFormula B (P.plug S) φ) :
    SupportsFormula B (P.plug (.acomma S' S)) φ :=
  supportsFormula_mono_resource h (BunchExt.plug P (BunchExt.acomma_weak_left S' S))

private theorem supportsFormula_atom_cont_comp {At : Type u} {X : Base At}
    (U P : CtxBunch At) (S : Bunch At) {p : At}
    (h : SupportsFormula X (U.plug (P.plug (.acomma S S))) (.atom p)) :
    SupportsFormula X (U.plug (P.plug S)) (.atom p) := by
  rw [supportsFormula_atom_iff] at h ⊢
  rw [← CtxBunch.plug_comp]
  exact BaseDerives.cont (U.comp P) (by rw [CtxBunch.plug_comp]; exact h)

/-- Deep additive contraction on the resource bunch in formula support. -/
theorem supportsFormula_contract_deep {At : Type u} {B : Base At} (P : CtxBunch At)
    (S : Bunch At) {φ : BIFormula At} (h : SupportsFormula B (P.plug (.acomma S S)) φ) :
    SupportsFormula B (P.plug S) φ := by
  induction φ generalizing B P with
  | atom p =>
    rw [supportsFormula_atom_iff] at h ⊢
    exact BaseDerives.cont P h
  | top =>
    rw [supportsFormula_top_iff] at h ⊢
    exact fun _ hBX U _ hU => supportsFormula_atom_cont_comp U P S (h hBX U _ hU)
  | bot =>
    rw [supportsFormula_bot_iff] at h ⊢
    exact fun U _ => supportsFormula_atom_cont_comp U P S (h U _)
  | mtop =>
    rw [supportsFormula_mtop_iff] at h ⊢
    exact fun _ hBX U _ hU => supportsFormula_atom_cont_comp U P S (h hBX U _ hU)
  | and _ _ _ _ =>
    rw [supportsFormula_and_iff] at h ⊢
    exact fun _ hBX U _ hCtx => supportsFormula_atom_cont_comp U P S (h hBX U _ hCtx)
  | or _ _ _ _ =>
    rw [supportsFormula_or_iff] at h ⊢
    exact fun _ hBX U _ h1 h2 => supportsFormula_atom_cont_comp U P S (h hBX U _ h1 h2)
  | imp _ _ _ ihψ =>
    rw [supportsFormula_imp_iff, supportsCtx_iff] at h ⊢
    exact fun _ hBX U hU => ihψ (.acommaLeft P U) (h hBX U hU)
  | mand _ _ _ _ =>
    rw [supportsFormula_mand_iff] at h ⊢
    exact fun _ hBX U _ hCtx => supportsFormula_atom_cont_comp U P S (h hBX U _ hCtx)
  | wand _ _ _ ihψ =>
    rw [supportsFormula_wand_iff, supportsCtx_iff] at h ⊢
    exact fun _ hBX U hU => ihψ (.mcommaLeft P U) (h hBX U hU)

private theorem supportsBunch_plug_mono {At : Type u} {B : Base At}
    {Δ₁ Δ₂ : Bunch (BIFormula At)}
    (hΔ : ∀ T : Bunch At, SupportsBunch B T Δ₁ → SupportsBunch B T Δ₂) :
    ∀ (C : CtxBunch (BIFormula At)) (S : Bunch At),
      SupportsBunch B S (C.plug Δ₁) → SupportsBunch B S (C.plug Δ₂) := by
  intro C
  induction C with
  | hole => exact hΔ
  | acommaLeft C' Θ ih =>
    intro S h
    simp only [CtxBunch.plug_acommaLeft, supportsBunch_acomma_iff_and] at h ⊢
    exact ⟨ih S h.1, h.2⟩
  | acommaRight Γ' C' ih =>
    intro S h
    simp only [CtxBunch.plug_acommaRight, supportsBunch_acomma_iff_and] at h ⊢
    exact ⟨h.1, ih S h.2⟩
  | mcommaLeft C' Θ ih =>
    intro S h
    simp only [CtxBunch.plug_mcommaLeft, supportsBunch_mcomma_iff] at h ⊢
    rcases h with ⟨Q₁, Q₂, hS, h1, h2⟩
    exact ⟨Q₁, Q₂, hS, ih Q₁ h1, h2⟩
  | mcommaRight Γ' C' ih =>
    intro S h
    simp only [CtxBunch.plug_mcommaRight, supportsBunch_mcomma_iff] at h ⊢
    rcases h with ⟨Q₁, Q₂, hS, h1, h2⟩
    exact ⟨Q₁, Q₂, hS, h1, ih Q₂ h2⟩

/-- Deep right additive weakening on a formula bunch in bunch support. -/
theorem supportsBunch_weaken_deep {At : Type u} {B : Base At} {S : Bunch At}
    (C : CtxBunch (BIFormula At)) (Δ Δ' : Bunch (BIFormula At))
    (h : SupportsBunch B S (C.plug (.acomma Δ Δ'))) :
    SupportsBunch B S (C.plug Δ) :=
  supportsBunch_plug_mono (fun T hT => ((supportsBunch_acomma_iff_and B T Δ Δ').mp hT).1) C S h

/-- Deep additive contraction on a formula bunch in bunch support. -/
theorem supportsBunch_contract_deep {At : Type u} {B : Base At} {S : Bunch At}
    (C : CtxBunch (BIFormula At)) (Δ : Bunch (BIFormula At))
    (h : SupportsBunch B S (C.plug Δ)) :
    SupportsBunch B S (C.plug (.acomma Δ Δ)) :=
  supportsBunch_plug_mono (fun T hT => (supportsBunch_acomma_iff_and B T Δ Δ).mpr ⟨hT, hT⟩) C S h

/-- Deep additive weakening of the antecedent bunch in contextual support. -/
theorem supportsCtx_weaken_deep {At : Type u} {B : Base At} {R : CtxBunch At}
    (C : CtxBunch (BIFormula At)) (Δ Δ' : Bunch (BIFormula At)) {ψ : BIFormula At}
    (h : SupportsCtx B R (C.plug Δ) ψ) :
    SupportsCtx B R (C.plug (.acomma Δ Δ')) ψ := by
  rw [supportsCtx_iff] at h ⊢
  intro X hBX U hU
  exact h hBX U (supportsBunch_weaken_deep C Δ Δ' hU)

/-- Deep additive contraction of the antecedent bunch in contextual support. -/
theorem supportsCtx_contract_deep {At : Type u} {B : Base At} {R : CtxBunch At}
    (C : CtxBunch (BIFormula At)) (Δ : Bunch (BIFormula At)) {ψ : BIFormula At}
    (h : SupportsCtx B R (C.plug (.acomma Δ Δ)) ψ) :
    SupportsCtx B R (C.plug Δ) ψ := by
  rw [supportsCtx_iff] at h ⊢
  intro X hBX U hU
  exact h hBX U (supportsBunch_contract_deep C Δ hU)

/-- Deep additive weakening of the antecedent bunch in semantic validity. -/
theorem valid_weaken_deep {At : Type u} (C : CtxBunch (BIFormula At))
    (Δ Δ' : Bunch (BIFormula At)) {ψ : BIFormula At} (h : Valid (C.plug Δ) ψ) :
    Valid (C.plug (.acomma Δ Δ')) ψ := by
  rw [valid_iff] at h ⊢
  intro B
  exact supportsCtx_weaken_deep C Δ Δ' (h B)

/-- Deep additive contraction of the antecedent bunch in semantic validity. -/
theorem valid_contract_deep {At : Type u} (C : CtxBunch (BIFormula At))
    (Δ : Bunch (BIFormula At)) {ψ : BIFormula At} (h : Valid (C.plug (.acomma Δ Δ)) ψ) :
    Valid (C.plug Δ) ψ := by
  rw [valid_iff] at h ⊢
  intro B
  exact supportsCtx_contract_deep C Δ (h B)

/-! ### Coherent Equivalence Invariance of Support -/

private theorem supportsBunch_mcomma_assoc {At : Type u} (B : Base At) (S : Bunch At)
    (Γ₁ Γ₂ Γ₃ : Bunch (BIFormula At)) :
    SupportsBunch B S (.mcomma (.mcomma Γ₁ Γ₂) Γ₃) ↔
      SupportsBunch B S (.mcomma Γ₁ (.mcomma Γ₂ Γ₃)) := by
  simp only [supportsBunch_mcomma_iff]
  constructor
  · rintro ⟨Q₁₂, Q₃, hS, ⟨Q₁, Q₂, hQ12, h1, h2⟩, h3⟩
    have hExt : S ⪰ .mcomma Q₁ (.mcomma Q₂ Q₃) :=
      BunchExt.of_equiv_right
        (BunchExt.trans hS (BunchExt.mcomma_left Q₃ hQ12))
        (BunchEquiv.mcomma_assoc Q₁ Q₂ Q₃)
    exact ⟨Q₁, .mcomma Q₂ Q₃, hExt, h1, Q₂, Q₃, BunchExt.rfl, h2, h3⟩
  · rintro ⟨Q₁, Q₂₃, hS, h1, ⟨Q₂, Q₃, hQ23, h2, h3⟩⟩
    have hExt : S ⪰ .mcomma (.mcomma Q₁ Q₂) Q₃ :=
      BunchExt.of_equiv_right
        (BunchExt.trans hS (BunchExt.mcomma_right Q₁ hQ23))
        (BunchEquiv.mcomma_assoc Q₁ Q₂ Q₃).symm
    exact ⟨.mcomma Q₁ Q₂, Q₃, hExt, ⟨Q₁, Q₂, BunchExt.rfl, h1, h2⟩, h3⟩

private theorem supportsBunch_mcomma_comm {At : Type u} (B : Base At) (S : Bunch At)
    (Γ₁ Γ₂ : Bunch (BIFormula At)) :
    SupportsBunch B S (.mcomma Γ₁ Γ₂) ↔ SupportsBunch B S (.mcomma Γ₂ Γ₁) := by
  simp only [supportsBunch_mcomma_iff]
  constructor
  · rintro ⟨Q₁, Q₂, hS, h1, h2⟩
    exact ⟨Q₂, Q₁, BunchExt.of_equiv_right hS (BunchEquiv.mcomma_comm Q₁ Q₂), h2, h1⟩
  · rintro ⟨Q₂, Q₁, hS, h2, h1⟩
    exact ⟨Q₁, Q₂, BunchExt.of_equiv_right hS (BunchEquiv.mcomma_comm Q₂ Q₁), h1, h2⟩

private theorem supportsBunch_mcomma_munit {At : Type u} (B : Base At) (S : Bunch At)
    (Γ : Bunch (BIFormula At)) :
    SupportsBunch B S (.mcomma Γ .munit) ↔ SupportsBunch B S Γ := by
  simp only [supportsBunch_mcomma_iff, supportsBunch_munit_iff]
  constructor
  · rintro ⟨Q₁, Q₂, hS, h1, hQ2⟩
    have hSQ1 : S ⪰ Q₁ :=
      BunchExt.of_equiv_right
        (BunchExt.trans hS (BunchExt.mcomma_right Q₁ hQ2))
        (BunchEquiv.mcomma_munit Q₁)
    exact supportsBunch_mono_resource h1 hSQ1
  · intro h
    exact ⟨S, .munit, BunchExt.of_equiv (BunchEquiv.mcomma_munit S).symm, h, BunchExt.rfl⟩

/-- Support of a formula bunch is invariant under coherent equivalence `Γ ≡ Γ'`. -/
theorem supportsBunch_equiv_iff {At : Type u} {B : Base At} {S : Bunch At}
    {Γ Γ' : Bunch (BIFormula At)} (hEq : Γ ≡ Γ') :
    SupportsBunch B S Γ ↔ SupportsBunch B S Γ' := by
  suffices hAll : ∀ T : Bunch At, SupportsBunch B T Γ ↔ SupportsBunch B T Γ' from hAll S
  induction hEq with
  | refl _ => intro _; exact Iff.rfl
  | symm _ ih => intro T; exact (ih T).symm
  | trans _ _ ih₁ ih₂ => intro T; exact (ih₁ T).trans (ih₂ T)
  | acomma_assoc _ _ _ =>
    intro T; simp only [supportsBunch_acomma_iff_and]; exact and_assoc
  | acomma_comm _ _ =>
    intro T; simp only [supportsBunch_acomma_iff_and]; exact and_comm
  | acomma_aunit _ =>
    intro T; simp only [supportsBunch_acomma_iff_and, supportsBunch_aunit_iff, and_true]
  | mcomma_assoc Γ₁ Γ₂ Γ₃ => intro T; exact supportsBunch_mcomma_assoc B T Γ₁ Γ₂ Γ₃
  | mcomma_comm Γ₁ Γ₂ => intro T; exact supportsBunch_mcomma_comm B T Γ₁ Γ₂
  | mcomma_munit Γ₁ => intro T; exact supportsBunch_mcomma_munit B T Γ₁
  | cong C _ ih =>
    intro T
    exact ⟨supportsBunch_plug_mono (fun Q h => (ih Q).mp h) C T,
      supportsBunch_plug_mono (fun Q h => (ih Q).mpr h) C T⟩

/-- Deep left additive weakening on a formula bunch in bunch support. -/
theorem supportsBunch_weaken_left_deep {At : Type u} {B : Base At} {S : Bunch At}
    (C : CtxBunch (BIFormula At)) (Δ' Δ : Bunch (BIFormula At))
    (h : SupportsBunch B S (C.plug (.acomma Δ' Δ))) :
    SupportsBunch B S (C.plug Δ) :=
  supportsBunch_weaken_deep C Δ Δ'
    ((supportsBunch_equiv_iff (BunchEquiv.cong C (BunchEquiv.acomma_comm Δ' Δ))).mp h)

/-- Contextual support is invariant under coherent equivalence of the antecedent bunch. -/
theorem supportsCtx_equiv_iff {At : Type u} {B : Base At} {R : CtxBunch At}
    {Γ Γ' : Bunch (BIFormula At)} {ψ : BIFormula At} (hEq : Γ ≡ Γ') :
    SupportsCtx B R Γ ψ ↔ SupportsCtx B R Γ' ψ := by
  simp only [supportsCtx_iff]
  constructor
  · intro h X hBX U hU
    exact h hBX U ((supportsBunch_equiv_iff hEq).mpr hU)
  · intro h X hBX U hU
    exact h hBX U ((supportsBunch_equiv_iff hEq).mp hU)

/-- Semantic validity is invariant under coherent equivalence of the antecedent bunch. -/
theorem valid_equiv_iff {At : Type u} {Γ Γ' : Bunch (BIFormula At)} {ψ : BIFormula At}
    (hEq : Γ ≡ Γ') : Valid Γ ψ ↔ Valid Γ' ψ := by
  simp only [valid_iff]
  exact forall_congr' (fun _ => supportsCtx_equiv_iff hEq)

/-! ### Compositionality of Contextual Support -/

/-- Identity contextual support: `φ` supports `φ` in the hole context `(·)` over any base. -/
theorem supportsCtx_refl {At : Type u} (B : Base At) (φ : BIFormula At) :
    SupportsCtx B .hole (.leaf φ) φ := by
  rw [supportsCtx_iff]
  intro X _ U hU
  rw [supportsBunch_leaf_iff] at hU
  exact hU

/-- Generalized compositionality of contextual support for an arbitrary antecedent bunch `Γ`. -/
theorem supportsCtx_comp_bunch {At : Type u} {B : Base At} {S T : CtxBunch At}
    {Γ : Bunch (BIFormula At)} {ψ χ : BIFormula At}
    (h₁ : SupportsCtx B S Γ ψ) (h₂ : SupportsCtx B T (.leaf ψ) χ) :
    SupportsCtx B (T.comp S) Γ χ := by
  rw [supportsCtx_iff] at h₁ h₂ ⊢
  intro X hBX U hU
  rw [CtxBunch.plug_comp]
  refine h₂ hBX (S.plug U) ?_
  rw [supportsBunch_leaf_iff]
  exact h₁ hBX U hU

/-- Compositionality of contextual support for single-formula antecedents. -/
theorem supportsCtx_comp {At : Type u} {B : Base At} {S T : CtxBunch At}
    {φ ψ χ : BIFormula At}
    (h₁ : SupportsCtx B S (.leaf φ) ψ) (h₂ : SupportsCtx B T (.leaf ψ) χ) :
    SupportsCtx B (T.comp S) (.leaf φ) χ :=
  supportsCtx_comp_bunch h₁ h₂

/-- Categorical composition of contextual support across two bases `B₁` and `B₂` over
`B₁ ∪ B₂`. -/
theorem supportsCtx_comp_union {At : Type u} {B₁ B₂ : Base At} {S T : CtxBunch At}
    {Γ : Bunch (BIFormula At)} {ψ χ : BIFormula At}
    (h₁ : SupportsCtx B₁ S Γ ψ) (h₂ : SupportsCtx B₂ T (.leaf ψ) χ) :
    SupportsCtx (B₁ ∪ B₂) (T.comp S) Γ χ :=
  supportsCtx_comp_bunch
    (supportsCtx_mono_base h₁ Set.subset_union_left)
    (supportsCtx_mono_base h₂ Set.subset_union_right)

end Papers.arxiv_2311_16719
