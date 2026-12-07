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

public import Papers.arxiv_2311_16719.NBI
public import Papers.arxiv_2311_16719.Preliminary

/-!
# Soundness of NBI with Respect to Base-Extension Semantics

Formalization of the soundness proof (`sec:soundness`) of *Proof-theoretic Semantics for the Logic
of Bunched Implications* (`arXiv:2311.16719v2`): base elimination lemmas for contextual support,
general contextual lifting across arbitrary formula contexts and contextual falsity elimination, and
the soundness theorem `soundness` (`Γ ▷ φ → Valid Γ φ`) for all rules of `NBI` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_16719.supportsCtx_mtop_elim_base`,
  `Papers.arxiv_2311_16719.supportsCtx_top_elim_base`,
  `Papers.arxiv_2311_16719.supportsCtx_mand_elim_base`,
  `Papers.arxiv_2311_16719.supportsCtx_and_elim_base`,
  `Papers.arxiv_2311_16719.supportsCtx_or_elim_base`: base elimination lemmas for contextual
  support proved by structural induction on the goal formula.
- `Papers.arxiv_2311_16719.supportsCtx_mtop_elim_general`,
  `Papers.arxiv_2311_16719.supportsCtx_mand_elim_general`,
  `Papers.arxiv_2311_16719.supportsCtx_top_elim_general`,
  `Papers.arxiv_2311_16719.supportsCtx_and_elim_general`,
  `Papers.arxiv_2311_16719.supportsCtx_or_elim_general`,
  `Papers.arxiv_2311_16719.supportsCtx_bot_elim_general`: general contextual elimination lemmas
  proved by structural induction on the formula context `CtxBunch (BIFormula At)` and on the target
  formula for falsity elimination.
- `Papers.arxiv_2311_16719.soundness` and `Papers.arxiv_2311_16719.sequent_soundness`:
  soundness of `NBI` derivability with respect to base-extension validity `Valid`.

## Source correspondence

- `manuscript.tex` (`lem:soundness-key-base`):
  `supportsCtx_mtop_elim_base`, `supportsCtx_top_elim_base`, `supportsCtx_mand_elim_base`,
  `supportsCtx_and_elim_base`, `supportsCtx_or_elim_base`.
- `lem:soundness-key-general`:
  `supportsCtx_mtop_elim_general`, `supportsCtx_mand_elim_general`,
  `supportsCtx_top_elim_general`, `supportsCtx_and_elim_general`,
  `supportsCtx_or_elim_general`, `supportsCtx_bot_elim_general`.
- `thm:BI-BeS-soundness`: `soundness`, `sequent_soundness`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u

/-! ### Base Elimination Lemmas for Contextual Support -/

/-- Structural induction on `χ` lifting an atomic elimination condition at `Q` through an
arbitrary context `T` for an indexed family of premise bunches `Γ`. -/
private theorem supportsFormula_elim_of_atom {At : Type u} {ι : Type*}
    (Γ : ι → Bunch (BIFormula At)) :
    ∀ (χ : BIFormula At) {B : Base At} {T : CtxBunch At} {Q : Bunch At},
      (∀ i, SupportsCtx B T (Γ i) χ) →
      (∀ ⦃X : Base At⦄, B ⊆ X → ∀ (R : CtxBunch At) (p : At),
        (∀ i, SupportsCtx X R (Γ i) (.atom p)) →
        SupportsFormula X (R.plug Q) (.atom p)) →
      SupportsFormula B (T.plug Q) χ
  | .atom p, _, T, _, hT, hQ => hQ Set.Subset.rfl T p hT
  | .top, B, T, _, hT, hQ => by
    rw [supportsFormula_top_iff]
    intro X hBX U p hU
    rw [← CtxBunch.plug_comp]
    refine hQ hBX (U.comp T) p fun i => ?_
    rw [supportsCtx_iff]
    intro Y hXY V hV
    rw [CtxBunch.plug_comp]
    have htop : SupportsFormula Y (T.plug V) .top :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    exact (supportsFormula_top_iff Y (T.plug V)).mp htop Set.Subset.rfl U p
      (supportsFormula_mono_base hU hXY)
  | .bot, B, T, _, hT, hQ => by
    rw [supportsFormula_bot_iff]
    intro U p
    rw [← CtxBunch.plug_comp]
    refine hQ Set.Subset.rfl (U.comp T) p fun i => ?_
    rw [supportsCtx_iff]
    intro Y hBY V hV
    rw [CtxBunch.plug_comp]
    have hbot : SupportsFormula Y (T.plug V) .bot :=
      supportsCtx_apply (hT i) hBY hV
    exact (supportsFormula_bot_iff Y (T.plug V)).mp hbot U p
  | .mtop, B, T, _, hT, hQ => by
    rw [supportsFormula_mtop_iff]
    intro X hBX U p hU
    rw [← CtxBunch.plug_comp]
    refine hQ hBX (U.comp T) p fun i => ?_
    rw [supportsCtx_iff]
    intro Y hXY V hV
    rw [CtxBunch.plug_comp]
    have hmtop : SupportsFormula Y (T.plug V) .mtop :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    exact (supportsFormula_mtop_iff Y (T.plug V)).mp hmtop Set.Subset.rfl U p
      (supportsFormula_mono_base hU hXY)
  | .and σ τ, B, T, _, hT, hQ => by
    rw [supportsFormula_and_iff]
    intro X hBX U p hCtx
    rw [← CtxBunch.plug_comp]
    refine hQ hBX (U.comp T) p fun i => ?_
    rw [supportsCtx_iff]
    intro Y hXY V hV
    rw [CtxBunch.plug_comp]
    have hand : SupportsFormula Y (T.plug V) (.and σ τ) :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    exact (supportsFormula_and_iff Y (T.plug V) σ τ).mp hand Set.Subset.rfl U p
      (supportsCtx_mono_base hCtx hXY)
  | .or σ τ, B, T, _, hT, hQ => by
    rw [supportsFormula_or_iff]
    intro X hBX U p hσ hτ
    rw [← CtxBunch.plug_comp]
    refine hQ hBX (U.comp T) p fun i => ?_
    rw [supportsCtx_iff]
    intro Y hXY V hV
    rw [CtxBunch.plug_comp]
    have hor : SupportsFormula Y (T.plug V) (.or σ τ) :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    exact (supportsFormula_or_iff Y (T.plug V) σ τ).mp hor Set.Subset.rfl U p
      (supportsCtx_mono_base hσ hXY) (supportsCtx_mono_base hτ hXY)
  | .mand σ τ, B, T, _, hT, hQ => by
    rw [supportsFormula_mand_iff]
    intro X hBX U p hCtx
    rw [← CtxBunch.plug_comp]
    refine hQ hBX (U.comp T) p fun i => ?_
    rw [supportsCtx_iff]
    intro Y hXY V hV
    rw [CtxBunch.plug_comp]
    have hmand : SupportsFormula Y (T.plug V) (.mand σ τ) :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    exact (supportsFormula_mand_iff Y (T.plug V) σ τ).mp hmand Set.Subset.rfl U p
      (supportsCtx_mono_base hCtx hXY)
  | .imp σ τ, B, T, Q, hT, hQ => by
    rw [supportsFormula_imp_iff, supportsCtx_iff]
    intro X hBX R hR
    rw [supportsBunch_leaf_iff] at hR
    change SupportsFormula X ((CtxBunch.acommaLeft T R).plug Q) τ
    refine supportsFormula_elim_of_atom Γ τ (fun i => ?_)
      (fun Y hXY R' p h => hQ (hBX.trans hXY) R' p h)
    rw [supportsCtx_iff]
    intro Y hXY V hV
    have himp : SupportsFormula Y (T.plug V) (.imp σ τ) :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    have hR' : SupportsBunch Y R (.leaf σ) := by
      rw [supportsBunch_leaf_iff]
      exact supportsFormula_mono_base hR hXY
    have hRes := supportsCtx_apply ((supportsFormula_imp_iff Y (T.plug V) σ τ).mp himp)
      Set.Subset.rfl hR'
    simpa only [CtxBunch.plug_acommaLeft, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
      using hRes
  | .wand σ τ, B, T, Q, hT, hQ => by
    rw [supportsFormula_wand_iff, supportsCtx_iff]
    intro X hBX R hR
    rw [supportsBunch_leaf_iff] at hR
    change SupportsFormula X ((CtxBunch.mcommaLeft T R).plug Q) τ
    refine supportsFormula_elim_of_atom Γ τ (fun i => ?_)
      (fun Y hXY R' p h => hQ (hBX.trans hXY) R' p h)
    rw [supportsCtx_iff]
    intro Y hXY V hV
    have hwand : SupportsFormula Y (T.plug V) (.wand σ τ) :=
      supportsCtx_apply (hT i) (hBX.trans hXY) hV
    have hR' : SupportsBunch Y R (.leaf σ) := by
      rw [supportsBunch_leaf_iff]
      exact supportsFormula_mono_base hR hXY
    have hRes := supportsCtx_apply ((supportsFormula_wand_iff Y (T.plug V) σ τ).mp hwand)
      Set.Subset.rfl hR'
    simpa only [CtxBunch.plug_mcommaLeft, CtxBunch.plug_mcommaRight, CtxBunch.plug_hole]
      using hRes

/-- Base case for multiplicative truth elimination: if `∅_× ⊩_B^{T(·)} χ` and `Δ ⊩_B^{S(·)} ⊤*`,
then `Δ ⊩_B^{T(S(·))} χ`. -/
theorem supportsCtx_mtop_elim_base {At : Type u} {B : Base At} {S T : CtxBunch At}
    {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (hT : SupportsCtx B T .munit χ) (hS : SupportsCtx B S Δ .mtop) :
    SupportsCtx B (T.comp S) Δ χ := by
  rw [supportsCtx_iff]
  intro C hBC P hP
  rw [CtxBunch.plug_comp]
  have hmtop : SupportsFormula C (S.plug P) .mtop := supportsCtx_apply hS hBC hP
  refine supportsFormula_elim_of_atom (fun (_ : PUnit.{1}) => .munit) χ
    (fun _ => supportsCtx_mono_base hT hBC) (fun X hCX R p hR => ?_)
  have hRm : SupportsFormula X (R.plug .munit) (.atom p) :=
    supportsCtx_apply (hR PUnit.unit) Set.Subset.rfl
      ((supportsBunch_munit_iff X .munit).mpr BunchExt.rfl)
  exact (supportsFormula_mtop_iff X (S.plug P)).mp
    (supportsFormula_mono_base hmtop hCX) Set.Subset.rfl R p hRm

/-- Base case for additive truth elimination: if `∅_+ ⊩_B^{T(·)} χ` and `Δ ⊩_B^{S(·)} ⊤`,
then `Δ ⊩_B^{T(S(·))} χ`. -/
theorem supportsCtx_top_elim_base {At : Type u} {B : Base At} {S T : CtxBunch At}
    {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (hT : SupportsCtx B T .aunit χ) (hS : SupportsCtx B S Δ .top) :
    SupportsCtx B (T.comp S) Δ χ := by
  rw [supportsCtx_iff]
  intro C hBC P hP
  rw [CtxBunch.plug_comp]
  have htop : SupportsFormula C (S.plug P) .top := supportsCtx_apply hS hBC hP
  refine supportsFormula_elim_of_atom (fun (_ : PUnit.{1}) => .aunit) χ
    (fun _ => supportsCtx_mono_base hT hBC) (fun X hCX R p hR => ?_)
  have hRa : SupportsFormula X (R.plug .aunit) (.atom p) :=
    supportsCtx_apply (hR PUnit.unit) Set.Subset.rfl trivial
  exact (supportsFormula_top_iff X (S.plug P)).mp
    (supportsFormula_mono_base htop hCX) Set.Subset.rfl R p hRa

/-- Base case for multiplicative conjunction elimination: if `Δ ⊩_B^{S(·)} φ * ψ` and
`(φ , ψ) ⊩_B^{T(·)} χ`, then `Δ ⊩_B^{T(S(·))} χ`. -/
theorem supportsCtx_mand_elim_base {At : Type u} {B : Base At} {S T : CtxBunch At}
    {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At}
    (hS : SupportsCtx B S Δ (.mand φ ψ))
    (hT : SupportsCtx B T (.mcomma (.leaf φ) (.leaf ψ)) χ) :
    SupportsCtx B (T.comp S) Δ χ := by
  rw [supportsCtx_iff]
  intro C hBC P hP
  rw [CtxBunch.plug_comp]
  have hmand : SupportsFormula C (S.plug P) (.mand φ ψ) := supportsCtx_apply hS hBC hP
  refine supportsFormula_elim_of_atom
    (fun (_ : PUnit.{1}) => .mcomma (.leaf φ) (.leaf ψ)) χ
    (fun _ => supportsCtx_mono_base hT hBC) (fun X hCX R p hR => ?_)
  exact (supportsFormula_mand_iff X (S.plug P) φ ψ).mp
    (supportsFormula_mono_base hmand hCX) Set.Subset.rfl R p (hR PUnit.unit)

/-- Base case for additive conjunction elimination: if `Δ ⊩_B^{S(·)} φ ∧ ψ` and
`(φ ; ψ) ⊩_B^{T(·)} χ`, then `Δ ⊩_B^{T(S(·))} χ`. -/
theorem supportsCtx_and_elim_base {At : Type u} {B : Base At} {S T : CtxBunch At}
    {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At}
    (hS : SupportsCtx B S Δ (.and φ ψ))
    (hT : SupportsCtx B T (.acomma (.leaf φ) (.leaf ψ)) χ) :
    SupportsCtx B (T.comp S) Δ χ := by
  rw [supportsCtx_iff]
  intro C hBC P hP
  rw [CtxBunch.plug_comp]
  have hand : SupportsFormula C (S.plug P) (.and φ ψ) := supportsCtx_apply hS hBC hP
  refine supportsFormula_elim_of_atom
    (fun (_ : PUnit.{1}) => .acomma (.leaf φ) (.leaf ψ)) χ
    (fun _ => supportsCtx_mono_base hT hBC) (fun X hCX R p hR => ?_)
  exact (supportsFormula_and_iff X (S.plug P) φ ψ).mp
    (supportsFormula_mono_base hand hCX) Set.Subset.rfl R p (hR PUnit.unit)

/-- Base case for additive disjunction elimination: if `Δ ⊩_B^{S(·)} φ ∨ ψ`, `φ ⊩_B^{T(·)} χ`,
and `ψ ⊩_B^{T(·)} χ`, then `Δ ⊩_B^{T(S(·))} χ`. -/
theorem supportsCtx_or_elim_base {At : Type u} {B : Base At} {S T : CtxBunch At}
    {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At}
    (hS : SupportsCtx B S Δ (.or φ ψ))
    (hTφ : SupportsCtx B T (.leaf φ) χ)
    (hTψ : SupportsCtx B T (.leaf ψ) χ) :
    SupportsCtx B (T.comp S) Δ χ := by
  rw [supportsCtx_iff]
  intro C hBC P hP
  rw [CtxBunch.plug_comp]
  have hor : SupportsFormula C (S.plug P) (.or φ ψ) := supportsCtx_apply hS hBC hP
  refine supportsFormula_elim_of_atom
    (fun b : Bool => cond b (.leaf φ) (.leaf ψ)) χ
    (fun b => by
      cases b with
      | true => exact supportsCtx_mono_base hTφ hBC
      | false => exact supportsCtx_mono_base hTψ hBC)
    (fun X hCX R p hR => ?_)
  exact (supportsFormula_or_iff X (S.plug P) φ ψ).mp
    (supportsFormula_mono_base hor hCX) Set.Subset.rfl R p (hR true) (hR false)

/-! ### General Contextual Elimination Lemmas -/

/-- Structural induction on `C : CtxBunch (BIFormula At)` lifting a base contextual-support
substitution rule across arbitrary additive and multiplicative contexts. -/
private theorem supportsCtx_lift_general {At : Type u} {ι : Type*}
    {Ξ : ι → Bunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (hBase : ∀ {B' : Base At} {R' : CtxBunch At},
      (∀ i, SupportsCtx B' R' (Ξ i) χ) → SupportsCtx B' R' Δ χ) :
    ∀ (C : CtxBunch (BIFormula At)) {B : Base At} {R : CtxBunch At},
      (∀ i, SupportsCtx B R (C.plug (Ξ i)) χ) → SupportsCtx B R (C.plug Δ) χ
  | .hole, _, _, h => hBase h
  | .acommaLeft C' Θ, B, R, h => by
    rw [supportsCtx_iff]
    intro X hBX P hP
    rw [CtxBunch.plug_acommaLeft, supportsBunch_acomma_iff] at hP
    rcases hP with ⟨Q₁, Q₂, hPQ1, hPQ2, hQ1, hQ2⟩
    have hLift : SupportsCtx X (R.comp (.acommaLeft .hole Q₂)) (C'.plug Δ) χ := by
      refine supportsCtx_lift_general hBase C' fun i => ?_
      rw [supportsCtx_iff]
      intro Y hXY U hU
      rw [CtxBunch.plug_comp, CtxBunch.plug_acommaLeft, CtxBunch.plug_hole]
      exact supportsCtx_apply (h i) (hBX.trans hXY)
        (supportsBunch_acomma_intro hU (supportsBunch_mono_base hQ2 hXY))
    have hRes : SupportsFormula X (R.plug (.acomma Q₁ Q₂)) χ := by
      simpa only [CtxBunch.plug_comp, CtxBunch.plug_acommaLeft, CtxBunch.plug_hole] using
        supportsCtx_apply hLift Set.Subset.rfl hQ1
    have hPP : SupportsFormula X (R.plug (.acomma P P)) χ :=
      supportsFormula_mono_resource hRes (BunchExt.plug R (BunchExt.acomma_mono hPQ1 hPQ2))
    exact supportsFormula_contract_deep R P hPP
  | .acommaRight Γ C', B, R, h => by
    rw [supportsCtx_iff]
    intro X hBX P hP
    rw [CtxBunch.plug_acommaRight, supportsBunch_acomma_iff] at hP
    rcases hP with ⟨Q₁, Q₂, hPQ1, hPQ2, hQ1, hQ2⟩
    have hLift : SupportsCtx X (R.comp (.acommaRight Q₁ .hole)) (C'.plug Δ) χ := by
      refine supportsCtx_lift_general hBase C' fun i => ?_
      rw [supportsCtx_iff]
      intro Y hXY U hU
      rw [CtxBunch.plug_comp, CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
      exact supportsCtx_apply (h i) (hBX.trans hXY)
        (supportsBunch_acomma_intro (supportsBunch_mono_base hQ1 hXY) hU)
    have hRes : SupportsFormula X (R.plug (.acomma Q₁ Q₂)) χ := by
      simpa only [CtxBunch.plug_comp, CtxBunch.plug_acommaRight, CtxBunch.plug_hole] using
        supportsCtx_apply hLift Set.Subset.rfl hQ2
    have hPP : SupportsFormula X (R.plug (.acomma P P)) χ :=
      supportsFormula_mono_resource hRes (BunchExt.plug R (BunchExt.acomma_mono hPQ1 hPQ2))
    exact supportsFormula_contract_deep R P hPP
  | .mcommaLeft C' Θ, B, R, h => by
    rw [supportsCtx_iff]
    intro X hBX P hP
    rw [CtxBunch.plug_mcommaLeft, supportsBunch_mcomma_iff] at hP
    rcases hP with ⟨Q₁, Q₂, hPQ, hQ1, hQ2⟩
    have hLift : SupportsCtx X (R.comp (.mcommaLeft .hole Q₂)) (C'.plug Δ) χ := by
      refine supportsCtx_lift_general hBase C' fun i => ?_
      rw [supportsCtx_iff]
      intro Y hXY U hU
      rw [CtxBunch.plug_comp, CtxBunch.plug_mcommaLeft, CtxBunch.plug_hole]
      exact supportsCtx_apply (h i) (hBX.trans hXY)
        (supportsBunch_mcomma_intro hU (supportsBunch_mono_base hQ2 hXY))
    have hRes : SupportsFormula X (R.plug (.mcomma Q₁ Q₂)) χ := by
      simpa only [CtxBunch.plug_comp, CtxBunch.plug_mcommaLeft, CtxBunch.plug_hole] using
        supportsCtx_apply hLift Set.Subset.rfl hQ1
    exact supportsFormula_mono_resource hRes (BunchExt.plug R hPQ)
  | .mcommaRight Γ C', B, R, h => by
    rw [supportsCtx_iff]
    intro X hBX P hP
    rw [CtxBunch.plug_mcommaRight, supportsBunch_mcomma_iff] at hP
    rcases hP with ⟨Q₁, Q₂, hPQ, hQ1, hQ2⟩
    have hLift : SupportsCtx X (R.comp (.mcommaRight Q₁ .hole)) (C'.plug Δ) χ := by
      refine supportsCtx_lift_general hBase C' fun i => ?_
      rw [supportsCtx_iff]
      intro Y hXY U hU
      rw [CtxBunch.plug_comp, CtxBunch.plug_mcommaRight, CtxBunch.plug_hole]
      exact supportsCtx_apply (h i) (hBX.trans hXY)
        (supportsBunch_mcomma_intro (supportsBunch_mono_base hQ1 hXY) hU)
    have hRes : SupportsFormula X (R.plug (.mcomma Q₁ Q₂)) χ := by
      simpa only [CtxBunch.plug_comp, CtxBunch.plug_mcommaRight, CtxBunch.plug_hole] using
        supportsCtx_apply hLift Set.Subset.rfl hQ2
    exact supportsFormula_mono_resource hRes (BunchExt.plug R hPQ)

/-- General contextual lifting for multiplicative truth elimination: if `C(∅_×) ⊩_B^{R(·)} χ`
and `Δ` validly entails `⊤*`, then `C(Δ) ⊩_B^{R(·)} χ`. -/
theorem supportsCtx_mtop_elim_general {At : Type u} {B : Base At} {R : CtxBunch At}
    {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (hC : SupportsCtx B R (C.plug .munit) χ) (hΔ : Valid Δ .mtop) :
    SupportsCtx B R (C.plug Δ) χ := by
  refine supportsCtx_lift_general (Ξ := fun (_ : PUnit.{1}) => .munit) (fun {B' R'} h => ?_) C
    (fun _ => hC)
  have hBase := supportsCtx_mtop_elim_base (h PUnit.unit) ((valid_iff Δ .mtop).mp hΔ B')
  rwa [CtxBunch.comp_hole] at hBase

/-- General contextual lifting for multiplicative conjunction elimination: if
`C(φ , ψ) ⊩_B^{R(·)} χ` and `Δ` validly entails `φ * ψ`, then `C(Δ) ⊩_B^{R(·)} χ`. -/
theorem supportsCtx_mand_elim_general {At : Type u} {B : Base At} {R : CtxBunch At}
    {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At}
    (hC : SupportsCtx B R (C.plug (.mcomma (.leaf φ) (.leaf ψ))) χ)
    (hΔ : Valid Δ (.mand φ ψ)) :
    SupportsCtx B R (C.plug Δ) χ := by
  refine supportsCtx_lift_general
    (Ξ := fun (_ : PUnit.{1}) => .mcomma (.leaf φ) (.leaf ψ))
    (fun {B' R'} h => ?_) C (fun _ => hC)
  have hBase := supportsCtx_mand_elim_base ((valid_iff Δ (.mand φ ψ)).mp hΔ B') (h PUnit.unit)
  rwa [CtxBunch.comp_hole] at hBase

/-- General contextual lifting for additive truth elimination: if `C(∅_+) ⊩_B^{R(·)} χ` and `Δ`
validly entails `⊤`, then `C(Δ) ⊩_B^{R(·)} χ`. -/
theorem supportsCtx_top_elim_general {At : Type u} {B : Base At} {R : CtxBunch At}
    {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (hC : SupportsCtx B R (C.plug .aunit) χ) (hΔ : Valid Δ .top) :
    SupportsCtx B R (C.plug Δ) χ := by
  refine supportsCtx_lift_general (Ξ := fun (_ : PUnit.{1}) => .aunit) (fun {B' R'} h => ?_) C
    (fun _ => hC)
  have hBase := supportsCtx_top_elim_base (h PUnit.unit) ((valid_iff Δ .top).mp hΔ B')
  rwa [CtxBunch.comp_hole] at hBase

/-- General contextual lifting for additive conjunction elimination: if `C(φ ; ψ) ⊩_B^{R(·)} χ`
and `Δ` validly entails `φ ∧ ψ`, then `C(Δ) ⊩_B^{R(·)} χ`. -/
theorem supportsCtx_and_elim_general {At : Type u} {B : Base At} {R : CtxBunch At}
    {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At}
    (hC : SupportsCtx B R (C.plug (.acomma (.leaf φ) (.leaf ψ))) χ)
    (hΔ : Valid Δ (.and φ ψ)) :
    SupportsCtx B R (C.plug Δ) χ := by
  refine supportsCtx_lift_general
    (Ξ := fun (_ : PUnit.{1}) => .acomma (.leaf φ) (.leaf ψ))
    (fun {B' R'} h => ?_) C (fun _ => hC)
  have hBase := supportsCtx_and_elim_base ((valid_iff Δ (.and φ ψ)).mp hΔ B') (h PUnit.unit)
  rwa [CtxBunch.comp_hole] at hBase

/-- General contextual lifting for additive disjunction elimination: if `Δ` validly entails
`φ ∨ ψ`, `C(φ) ⊩_B^{R(·)} χ`, and `C(ψ) ⊩_B^{R(·)} χ`, then `C(Δ) ⊩_B^{R(·)} χ`. -/
theorem supportsCtx_or_elim_general {At : Type u} {B : Base At} {R : CtxBunch At}
    {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At}
    (hΔ : Valid Δ (.or φ ψ))
    (hφ : SupportsCtx B R (C.plug (.leaf φ)) χ)
    (hψ : SupportsCtx B R (C.plug (.leaf ψ)) χ) :
    SupportsCtx B R (C.plug Δ) χ := by
  refine supportsCtx_lift_general
    (Ξ := fun b : Bool => cond b (.leaf φ) (.leaf ψ))
    (fun {B' R'} h => ?_) C
    (fun b => by
      cases b with
      | true => exact hφ
      | false => exact hψ)
  have hBase := supportsCtx_or_elim_base ((valid_iff Δ (.or φ ψ)).mp hΔ B') (h true) (h false)
  rwa [CtxBunch.comp_hole] at hBase

/-- General falsity elimination for contextual support: `⊥ ⊩_B^{R(·)} φ` for any base `B`,
atomic context `R`, and formula `φ`. -/
theorem supportsCtx_bot_elim_general {At : Type u} (B : Base At) (R : CtxBunch At)
    (φ : BIFormula At) : SupportsCtx B R (.leaf .bot) φ := by
  induction φ generalizing B R with
  | atom p =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    exact hP R p
  | top =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    rw [supportsFormula_top_iff]
    intro Y hXY U p _
    rw [← CtxBunch.plug_comp]
    exact supportsFormula_mono_base (hP (U.comp R) p) hXY
  | bot =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    rw [supportsFormula_bot_iff]
    intro U p
    rw [← CtxBunch.plug_comp]
    exact hP (U.comp R) p
  | mtop =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    rw [supportsFormula_mtop_iff]
    intro Y hXY U p _
    rw [← CtxBunch.plug_comp]
    exact supportsFormula_mono_base (hP (U.comp R) p) hXY
  | and σ τ _ _ =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    rw [supportsFormula_and_iff]
    intro Y hXY U p _
    rw [← CtxBunch.plug_comp]
    exact supportsFormula_mono_base (hP (U.comp R) p) hXY
  | or σ τ _ _ =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    rw [supportsFormula_or_iff]
    intro Y hXY U p _ _
    rw [← CtxBunch.plug_comp]
    exact supportsFormula_mono_base (hP (U.comp R) p) hXY
  | mand σ τ _ _ =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff, supportsFormula_bot_iff] at hP
    rw [supportsFormula_mand_iff]
    intro Y hXY U p _
    rw [← CtxBunch.plug_comp]
    exact supportsFormula_mono_base (hP (U.comp R) p) hXY
  | imp σ τ _ ihτ =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff] at hP
    rw [supportsFormula_imp_iff, supportsCtx_iff]
    intro Y hXY Q _
    change SupportsFormula Y ((CtxBunch.acommaLeft R Q).plug P) τ
    exact supportsCtx_apply (ihτ Y (.acommaLeft R Q)) Set.Subset.rfl
      (by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base hP hXY)
  | wand σ τ _ ihτ =>
    rw [supportsCtx_iff]
    intro X _ P hP
    rw [supportsBunch_leaf_iff] at hP
    rw [supportsFormula_wand_iff, supportsCtx_iff]
    intro Y hXY Q _
    change SupportsFormula Y ((CtxBunch.mcommaLeft R Q).plug P) τ
    exact supportsCtx_apply (ihτ Y (.mcommaLeft R Q)) Set.Subset.rfl
      (by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base hP hXY)

/-! ### Main Soundness Theorem -/

/-- Soundness of the natural deduction calculus `NBI` with respect to base-extension semantics:
every derivable sequent `Γ ▷ φ` is semantically valid (`Valid Γ φ`). -/
theorem soundness {At : Type u} {Γ : Bunch (BIFormula At)} {φ : BIFormula At}
    (h : Γ ▷ φ) : Valid Γ φ := by
  induction h with
  | id ψ =>
    rw [valid_iff]
    intro B
    exact supportsCtx_refl B ψ
  | exch _ he ih => exact (valid_equiv_iff he).mpr ih
  | weak C Δ' _ ih => exact valid_weaken_deep C _ Δ' ih
  | cont C _ ih => exact valid_contract_deep C _ ih
  | mtopI =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [supportsBunch_munit_iff] at hS
    rw [supportsFormula_mtop_iff]
    intro Y _ P q hP
    exact supportsFormula_mono_resource hP (BunchExt.plug P hS)
  | mtopE C _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    exact supportsCtx_mtop_elim_general ((valid_iff _ _).mp ih₁ B) ih₂
  | wandI _ ih =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [CtxBunch.plug_hole, supportsFormula_wand_iff, supportsCtx_iff]
    intro Y hXY T hT
    rw [CtxBunch.plug_mcommaRight, CtxBunch.plug_hole]
    exact valid_apply ih (supportsBunch_mcomma_intro (supportsBunch_mono_base hS hXY) hT)
  | wandE _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [supportsBunch_mcomma_iff] at hS
    rcases hS with ⟨T₁, T₂, hST, hT1, hT2⟩
    have hWand := valid_apply ih₁ hT1
    have hArg := valid_apply ih₂ hT2
    rw [supportsFormula_wand_iff] at hWand
    have hApp : SupportsFormula X (.mcomma T₁ T₂) _ :=
      supportsCtx_apply hWand Set.Subset.rfl (by rw [supportsBunch_leaf_iff]; exact hArg)
    exact supportsFormula_mono_resource hApp hST
  | mandI _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [supportsBunch_mcomma_iff] at hS
    rcases hS with ⟨T₁, T₂, hST, hT1, hT2⟩
    have h1 := valid_apply ih₁ hT1
    have h2 := valid_apply ih₂ hT2
    rw [CtxBunch.plug_hole, supportsFormula_mand_iff]
    intro Y hXY P q hCtx
    have hBunch : SupportsBunch Y S (.mcomma (.leaf _) (.leaf _)) :=
      supportsBunch_mono_resource
        (supportsBunch_mcomma_intro
          (by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base h1 hXY)
          (by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base h2 hXY))
        hST
    exact supportsCtx_apply hCtx Set.Subset.rfl hBunch
  | mandE C _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    exact supportsCtx_mand_elim_general ((valid_iff _ _).mp ih₁ B) ih₂
  | topI =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S _
    rw [supportsFormula_top_iff]
    intro Y _ P q hP
    have hSa : S ⪰ .aunit :=
      BunchExt.step .hole .aunit S (BunchEquiv.aunit_acomma S).symm
    exact supportsFormula_mono_resource hP (BunchExt.plug P hSa)
  | topE C _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    exact supportsCtx_top_elim_general ((valid_iff _ _).mp ih₁ B) ih₂
  | impI _ ih =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [CtxBunch.plug_hole, supportsFormula_imp_iff, supportsCtx_iff]
    intro Y hXY T hT
    rw [CtxBunch.plug_acommaRight, CtxBunch.plug_hole]
    exact valid_apply ih (supportsBunch_acomma_intro (supportsBunch_mono_base hS hXY) hT)
  | impE _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [supportsBunch_acomma_iff] at hS
    rcases hS with ⟨T₁, T₂, hST1, hST2, hT1, hT2⟩
    have hImp := valid_apply ih₁ hT1
    have hArg := valid_apply ih₂ hT2
    rw [supportsFormula_imp_iff] at hImp
    have hApp : SupportsFormula X (.acomma T₁ T₂) _ :=
      supportsCtx_apply hImp Set.Subset.rfl (by rw [supportsBunch_leaf_iff]; exact hArg)
    have hSS : SupportsFormula X (.acomma S S) _ :=
      supportsFormula_mono_resource hApp (BunchExt.acomma_mono hST1 hST2)
    exact supportsFormula_contract_deep .hole S hSS
  | andI _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    rw [supportsBunch_acomma_iff] at hS
    rcases hS with ⟨T₁, T₂, hST1, hST2, hT1, hT2⟩
    have h1 := valid_apply ih₁ hT1
    have h2 := valid_apply ih₂ hT2
    rw [CtxBunch.plug_hole, supportsFormula_and_iff]
    intro Y hXY P q hCtx
    refine supportsCtx_apply hCtx Set.Subset.rfl ?_
    rw [supportsBunch_acomma_iff]
    exact ⟨T₁, T₂, hST1, hST2,
      by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base h1 hXY,
      by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base h2 hXY⟩
  | andE C _ _ ih₁ ih₂ =>
    rw [valid_iff]
    intro B
    exact supportsCtx_and_elim_general ((valid_iff _ _).mp ih₁ B) ih₂
  | orIL _ ih =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    have h1 := valid_apply ih hS
    rw [CtxBunch.plug_hole, supportsFormula_or_iff]
    intro Y hXY P q hP1 _
    exact supportsCtx_apply hP1 Set.Subset.rfl
      (by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base h1 hXY)
  | orIR _ ih =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    have h2 := valid_apply ih hS
    rw [CtxBunch.plug_hole, supportsFormula_or_iff]
    intro Y hXY P q _ hP2
    exact supportsCtx_apply hP2 Set.Subset.rfl
      (by rw [supportsBunch_leaf_iff]; exact supportsFormula_mono_base h2 hXY)
  | orE C _ _ _ ih₁ ih₂ ih₃ =>
    rw [valid_iff]
    intro B
    exact supportsCtx_or_elim_general ih₃ ((valid_iff _ _).mp ih₁ B) ((valid_iff _ _).mp ih₂ B)
  | botE ψ _ ih =>
    rw [valid_iff]
    intro B
    rw [supportsCtx_iff]
    intro X _ S hS
    have hbot := valid_apply ih hS
    exact supportsCtx_apply (supportsCtx_bot_elim_general X .hole ψ) Set.Subset.rfl
      (by rw [supportsBunch_leaf_iff]; exact hbot)

/-- Soundness expressed directly on `Sequent`: every provable sequent is semantically valid. -/
theorem sequent_soundness {At : Type u} {s : Sequent At} (h : s.Proves) :
    Valid s.ctx s.goal :=
  soundness h

end Papers.arxiv_2311_16719
