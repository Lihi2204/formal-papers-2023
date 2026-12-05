module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Filter
public import PaperLib.Algebra.MVAlgebra.Polyhedra.Duality
public import PaperLib.Algebra.MVAlgebra.Representation
public import PaperLib.Logic.ManyValued.Lukasiewicz
public import Mathlib.Analysis.Real.Hyperreal

/-!
# Łukasiewicz Logic, Finitely Presented MV-Algebras, `FP(Ł, Ł)`, and States

Formalizes Section 2 of Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz
logic and MV-algebras*, `arXiv:2303.06963`) under standard Lean axioms:
- Substitution of equivalents and local deduction for Łukasiewicz logic, the congruence–filter
  order isomorphism, and finitely presented MV-algebras (`IsFinitelyPresentedMV`).
- Free MV-algebras, McNaughton representation, oneset–polyhedron duality, principal filters on
  restricted McNaughton algebras (`claim1Rest`, `eqRestInt`, `eqRestInt2`), iterated quotients
  (`propFOIntersection`), and closure of finitely presented MV-algebras under finitely generated
  quotients (`corFinitelyPresentedQuotient`).
- The two-layered probability logic `FP(Ł, Ł)`, inner and outer substitution of equivalents
  (`FP.propSubstitution`, `FP.propSubstitution2`), syntactic additivity laws, ordered-abelian-group
  states (`GroupState`), standard `[0, 1]`-states (`MVState`), hyperstates (`HyperState`), Chang's
  additivity identity, and soundness of `FP(Ł, Ł)`.

## Main declarations

- `Papers.arxiv_2303_06963.eqFiltIso`, `Papers.arxiv_2303_06963.IsFinitelyPresentedMV`,
  `Papers.arxiv_2303_06963.freeQuotient`
- `Papers.arxiv_2303_06963.claim1Rest`, `Papers.arxiv_2303_06963.eqRestInt`,
  `Papers.arxiv_2303_06963.eqRestInt2`, `Papers.arxiv_2303_06963.propFOIntersection`,
  `Papers.arxiv_2303_06963.corFinitelyPresentedQuotient`
- `Papers.arxiv_2303_06963.EventForm`, `Papers.arxiv_2303_06963.ModalForm`,
  `Papers.arxiv_2303_06963.P`, `Papers.arxiv_2303_06963.FP.IsAxiom`,
  `Papers.arxiv_2303_06963.FP.Derivable`, `Papers.arxiv_2303_06963.FP.Provable`,
  `Papers.arxiv_2303_06963.FP.propSubstitution`,
  `Papers.arxiv_2303_06963.FP.propSubstitution2`
- `Papers.arxiv_2303_06963.GroupState`, `Papers.arxiv_2303_06963.MVState`,
  `Papers.arxiv_2303_06963.HyperState`, `Papers.arxiv_2303_06963.evalGroupState`,
  `Papers.arxiv_2303_06963.SatisfiesMVState`, `Papers.arxiv_2303_06963.SatisfiesHyperState`

## Source correspondence

- Proposition 2.1 (, `main.tex:124`): `propBasicPropLukSE`,
  `propBasicPropLukLDT`.
- Definition 2.2 (`main.tex:137`) and Eqs. (1)–(2) (, ,
  `main.tex:152-153`): `eqFiltIso`, `IsFinitelyPresentedMV`.
- Remark 2.3 (, `main.tex:168`): `remFreeEquiv`.
- Theorem 2.4 (, `main.tex:174`): `thmISO1FreeToLindenbaum`,
  `thmISO1FreeToMcNaughton`.
- Proposition 2.5 (, `main.tex:185`): `propPolyForm1`, `propPolyForm2`,
  `propPolyForm3`.
- Notation 2.6 (`main.tex:198`): `freeQuotient`.
- Proposition 2.7 (, `main.tex:204`): `propFOIntersection`.
- Claim 2.8 (, `main.tex:215`) and Eqs. (,
  , `main.tex:221-227`): `claim1Rest`, `eqRestInt`, `eqRestInt2`.
- Corollary 2.9 (`main.tex:237`): `corFinitelyPresentedQuotient`.
- Notation 2.10 (`main.tex:245`) and Section 2.3 `FP(Ł, Ł)` (`main.tex:249-286`): `EventForm`,
  `ModalForm`, `P`, `eventVars`, `modalEvents`, `modalVars`, `varInFree`, `freeOfEvent`,
  `FP.IsAxiom`, `FP.Derivable`, `FP.Provable`.
- Proposition 2.11 (, `main.tex:288`): `FP.propSubstitution`,
  `FP.isTheorem_equiv_bind_of_forall_luk_equiv`.
- Proposition 2.12 (, `main.tex:298`): `FP.propSubstitution2`,
  `FP.isTheorem_p_one_equiv_one`, `FP.isTheorem_p_zero_equiv_zero`,
  `FP.isTheorem_p_add_of_neg_mul`, `FP.isTheorem_neg_mul_p_of_neg_mul`.
- Definition 2.13 (, `main.tex:302`): `GroupState`, `MVState`,
  `GroupState.coe_map_mvAdd_add_coe_map_mvMul`, `GroupState.coe_map_mvSup_add_coe_map_mvInf`.
- Definition 2.14 (`main.tex:322`) and Section 2.3 semantics/soundness (`main.tex:314-331`):
  `HyperState`, `evalGroupState`, `evalMVState`, `evalHyperState`, `SatisfiesMVState`,
  `SatisfiesHyperState`, `FP.Derivable.evalGroupState_eq_one_of_forall_eq_one`,
  `FP.Provable.evalGroupState_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

/-! ### Łukasiewicz Calculus, Free and Finitely Presented MV-Algebras -/

section PrelimMV

/-- Canonical unit-interval witness `0 ≤ 1` in `Hyperreal` (`ℝ*`), scoped to the paper. -/
scoped instance instFactZeroLeOneHyperreal : Fact ((0 : ℝ*) ≤ 1) := ⟨zero_le_one⟩

/-- The hyperreal unit interval `[0, 1]*` inside `Hyperreal`. -/
abbrev HyperUnitInterval : Type := Set.Icc (0 : ℝ*) 1

/-- Substitution of equivalents in Łukasiewicz logic. -/
theorem propBasicPropLukSE {k : ℕ} (φ : MVTerm (Fin k))
    {ψ γ : Fin k → MVTerm ℕ}
    (heq : ∀ i : Fin k, LukasiewiczLogic.IsTheorem (MVTerm.equiv (ψ i) (γ i))) :
    LukasiewiczLogic.IsTheorem (MVTerm.equiv (φ.bind ψ) (φ.bind γ)) :=
  LukasiewiczLogic.IsTheorem.equiv_bind_of_forall_equiv φ heq

/-- Local deduction theorem for Łukasiewicz logic. -/
theorem propBasicPropLukLDT {V : Type*} (φ ψ : MVTerm V) :
    LukasiewiczLogic.Derivable {φ} ψ ↔
      ∃ n : ℕ, 1 ≤ n ∧ LukasiewiczLogic.IsTheorem (MVTerm.imp (φ.pow n) ψ) :=
  LukasiewiczLogic.derivable_singleton_iff_exists_pow_imp φ ψ

/-- Order isomorphism between the congruence lattice `MVCongruence A` and the MV-filter lattice
`MVAlgebra.Filter A`. -/
def eqFiltIso (A : Type*) [MVAlgebra A] : MVCongruence A ≃o MVAlgebra.Filter A :=
  MVCongruence.orderIsoFilter

/-- An MV-algebra `A` is finitely presented if it is isomorphic to the quotient of a finitely
generated free MV-algebra by a finitely generated (hence principal) congruence / polyhedral filter.
-/
def IsFinitelyPresentedMV (A : Type*) [MVAlgebra A] : Prop :=
  ∃ (k : ℕ) (P : Set (Fin k → unitInterval)),
    McNaughton.IsRationalPolyhedronCube k P ∧
      Nonempty (MVEquiv A (MVAlgebra.FreeMVAlgebra.polyFilter P).Quotient)

/-- Any free MV-algebra `Free(X)` on a finite type `X` is isomorphic to
`Free(Fin (Fintype.card X))`. -/
noncomputable def remFreeEquiv (X : Type*) [Fintype X] :
    MVEquiv (MVAlgebra.FreeMVAlgebra X) (MVAlgebra.FreeMVAlgebra (Fin (Fintype.card X))) :=
  MVAlgebra.FreeMVAlgebra.equivFinOfFintype X

/-- Isomorphism between `Free(k)` and the Lindenbaum–Tarski algebra `L(k)`. -/
noncomputable def thmISO1FreeToLindenbaum (k : ℕ) :
    MVEquiv (MVAlgebra.FreeMVAlgebra (Fin k))
      (LukasiewiczLogic.LindenbaumAlgebra (V := Fin k) ∅) :=
  LukasiewiczLogic.LindenbaumAlgebra.equivFreeMVAlgebra.symm

/-- Isomorphism between `Free(k)` and `McNaughtonFun k`. -/
noncomputable def thmISO1FreeToMcNaughton (k : ℕ) :
    MVEquiv (MVAlgebra.FreeMVAlgebra (Fin k)) (McNaughton.McNaughtonFun k) :=
  MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun k

/-- Every rational polyhedron `P ⊆ [0, 1]^k` is the oneset of a Łukasiewicz formula. -/
theorem propPolyForm1 {k : ℕ} {P : Set (Fin k → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube k P) :
    ∃ χ : MVTerm (Fin k), χ.oneset = P :=
  McNaughton.exists_term_oneset_eq_of_isRationalPolyhedronCube hP

/-- The oneset of every formula `φ : MVTerm (Fin k)` is a rational polyhedron in `[0, 1]^k`. -/
theorem propPolyForm2 {k : ℕ} (φ : MVTerm (Fin k)) :
    McNaughton.IsRationalPolyhedronCube k φ.oneset :=
  φ.isRationalPolyhedronCube_oneset

/-- Single-premise Łukasiewicz derivability `φ ⊢_Ł ψ` is equivalent to oneset inclusion
`φ.oneset ⊆ ψ.oneset`. -/
theorem propPolyForm3 {k : ℕ} (φ ψ : MVTerm (Fin k)) :
    LukasiewiczLogic.Derivable {φ} ψ ↔ φ.oneset ⊆ ψ.oneset :=
  LukasiewiczLogic.derivable_singleton_iff_oneset_subset φ ψ

/-- Finitely presented quotient MV-algebra `Free(k)/P`. -/
abbrev freeQuotient (k : ℕ) (P : Set (Fin k → unitInterval)) : Type :=
  (MVAlgebra.FreeMVAlgebra.polyFilter P).Quotient

/-- Principal MV-filter membership for restricted McNaughton functions on a rational polyhedron
`P ⊆ [0, 1]^k` is equivalent to inclusion of onesets on `P`. -/
theorem claim1Rest {k : ℕ} {P : Set (Fin k → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube k P) (f g : McNaughton.McNaughtonFun k) :
    f.restrictOn P ∈ MVAlgebra.Filter.principal (g.restrictOn P) ↔
      {x : P | g.restrictOn P x = MVAlgebra.mvOne} ⊆
        {x : P | f.restrictOn P x = MVAlgebra.mvOne} := by
  rw [MVAlgebra.Filter.mem_principal_iff]
  constructor
  · rintro ⟨n, hn⟩ x hx
    have hpow : MVAlgebra.mvPow (g.restrictOn P) n x = MVAlgebra.mvOne := by
      rw [← McNaughton.McNaughtonOn.evalMVHom_apply, MVHom.map_mvPow,
        McNaughton.McNaughtonOn.evalMVHom_apply, hx]
      clear hn
      induction n with
      | zero => exact MVAlgebra.mvPow_zero _
      | succ m ihm => rw [MVAlgebra.mvPow_succ, ihm, MVAlgebra.one_mvMul]
    have hle : (1 : ℝ) ≤ (f.restrictOn P x : ℝ) := by
      have hle' := McNaughton.McNaughtonOn.mvLe_iff.mp hn x
      rw [hpow] at hle'
      simpa [coe_mvOne_icc] using Subtype.mk_le_mk.mp hle'
    exact Subtype.ext ((le_antisymm (f.restrictOn P x).2.2 hle).trans coe_mvOne_icc.symm)
  · intro hsub
    obtain ⟨hP_el, hhP_el⟩ := McNaughton.exists_freeMV_oneset_eq_of_isRationalPolyhedronCube hP
    let e := MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun k
    let f₀ := e.symm f
    let g₀ := e.symm g
    have hf₀ : f₀.oneset = f.oneset := by
      rw [← MVAlgebra.FreeMVAlgebra.oneset_toMcNaughtonFun,
        ← MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun_apply, e.apply_symm_apply]
    have hg₀ : g₀.oneset = g.oneset := by
      rw [← MVAlgebra.FreeMVAlgebra.oneset_toMcNaughtonFun,
        ← MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun_apply, e.apply_symm_apply]
    let f₁ := MVAlgebra.mvInf f₀ hP_el
    let g₁ := MVAlgebra.mvInf g₀ hP_el
    have hsub₁ : g₁.oneset ⊆ f₁.oneset := by
      intro x hx
      rw [MVAlgebra.FreeMVAlgebra.oneset_mvInf, hg₀, hhP_el] at hx
      rw [MVAlgebra.FreeMVAlgebra.oneset_mvInf, hf₀, hhP_el]
      refine ⟨?_, hx.2⟩
      have hx' : (⟨x, hx.2⟩ : P) ∈ {y : P | g.restrictOn P y = MVAlgebra.mvOne} := by
        simpa [McNaughton.McNaughtonFun.restrictOn_apply] using hx.1
      simpa [McNaughton.McNaughtonFun.restrictOn_apply] using hsub hx'
    have hprin : f₁ ∈ MVAlgebra.Filter.principal g₁ :=
      MVAlgebra.Filter.principal_le_iff.mp
        ((MVAlgebra.FreeMVAlgebra.filter_principal_le_iff_oneset_subset f₁ g₁).mpr hsub₁)
    obtain ⟨n, hn⟩ := MVAlgebra.Filter.mem_principal_iff.mp hprin
    refine ⟨n, McNaughton.McNaughtonOn.mvLe_iff.mpr fun x ↦ ?_⟩
    have hxP : MVAlgebra.FreeMVAlgebra.evalCube hP_el x.1 = MVAlgebra.mvOne := by
      rw [← MVAlgebra.FreeMVAlgebra.mem_oneset_iff, hhP_el]; exact x.2
    have hinf_one (a : unitInterval) : MVAlgebra.mvInf a MVAlgebra.mvOne = a :=
      Subtype.ext (by rw [coe_mvInf_icc, coe_mvOne_icc, inf_eq_left.mpr a.2.2])
    have hfx : MVAlgebra.FreeMVAlgebra.evalCube f₁ x.1 = f.restrictOn P x := by
      have hfapp : e f₀ = f := e.apply_symm_apply f
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mvInf, hxP, hinf_one,
        ← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply,
        ← MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun_apply, hfapp,
        McNaughton.McNaughtonFun.restrictOn_apply]
    have hgx : MVAlgebra.FreeMVAlgebra.evalCube g₁ x.1 = g.restrictOn P x := by
      have hgapp : e g₀ = g := e.apply_symm_apply g
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mvInf, hxP, hinf_one,
        ← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply,
        ← MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun_apply, hgapp,
        McNaughton.McNaughtonFun.restrictOn_apply]
    have heval_le : MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvPow g₁ n) x.1 ≤
        MVAlgebra.FreeMVAlgebra.evalCube f₁ x.1 :=
      MVAlgebra.FreeMVAlgebra.mvLe_iff_evalCube_le.mp hn x.1
    have hpow_eval : MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvPow g₁ n) x.1 =
        MVAlgebra.mvPow (MVAlgebra.FreeMVAlgebra.evalCube g₁ x.1) n :=
      (MVAlgebra.FreeMVAlgebra.lift x.1).map_mvPow g₁ n
    rw [hpow_eval, hgx, hfx] at heval_le
    rw [← McNaughton.McNaughtonOn.evalMVHom_apply x (MVAlgebra.mvPow _ n),
      MVHom.map_mvPow, McNaughton.McNaughtonOn.evalMVHom_apply]
    exact heval_le

/-- Ambient-cube image of the oneset of `g.restrictOn P` equals `g.oneset ∩ P`. -/
theorem eqRestInt {k : ℕ} (P : Set (Fin k → unitInterval)) (g : McNaughton.McNaughtonFun k) :
    Subtype.val '' {x : P | g.restrictOn P x = MVAlgebra.mvOne} = g.oneset ∩ P := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
    McNaughton.McNaughtonFun.restrictOn_apply, Set.mem_inter_iff,
    McNaughton.McNaughtonFun.mem_oneset_iff]
  exact ⟨fun ⟨x, hxP, hgx, hxy⟩ ↦ hxy ▸ ⟨hgx, hxP⟩, fun ⟨hgy, hyP⟩ ↦ ⟨y, hyP, hgy, rfl⟩⟩

/-- Principal MV-filter membership for restricted McNaughton functions on a rational polyhedron
`P ⊆ [0, 1]^k` is equivalent to `g.oneset ∩ P ⊆ f.oneset ∩ P`. -/
theorem eqRestInt2 {k : ℕ} {P : Set (Fin k → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube k P) (f g : McNaughton.McNaughtonFun k) :
    f.restrictOn P ∈ MVAlgebra.Filter.principal (g.restrictOn P) ↔
      g.oneset ∩ P ⊆ f.oneset ∩ P := by
  rw [claim1Rest hP f g, ← eqRestInt P g, ← eqRestInt P f]
  exact ⟨Set.image_mono, fun h x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
    exact Subtype.val_injective hyx ▸ hy⟩

/-- For rational polyhedra `P, Q ⊆ [0, 1]^k`, quotienting `Free(k)/P` by the congruence generated
by the images of generators of the congruence for `Q` yields an algebra isomorphic to
`Free(k)/(P ∩ Q)`. -/
noncomputable def propFOIntersection {k : ℕ} {P Q : Set (Fin k → unitInterval)}
    (hP : McNaughton.IsRationalPolyhedronCube k P)
    (hQ : McNaughton.IsRationalPolyhedronCube k Q)
    {R : Set (MVAlgebra.FreeMVAlgebra (Fin k) × MVAlgebra.FreeMVAlgebra (Fin k))}
    (hR : MVCongruence.span R = (MVAlgebra.FreeMVAlgebra.polyFilter Q).toCongruence) :
    MVEquiv
      (MVCongruence.span
        ((fun p : MVAlgebra.FreeMVAlgebra (Fin k) × MVAlgebra.FreeMVAlgebra (Fin k) ↦
          ((MVAlgebra.FreeMVAlgebra.polyFilter P).quotientMk p.1,
            (MVAlgebra.FreeMVAlgebra.polyFilter P).quotientMk p.2)) '' R)).toFilter.Quotient
      (freeQuotient k (P ∩ Q)) :=
  MVAlgebra.FreeMVAlgebra.polyQuotientCongruenceEquivInter hP hQ hR

/-- Every finitely generated quotient of a finitely presented MV-algebra is finitely presented. -/
theorem corFinitelyPresentedQuotient {A : Type*} [MVAlgebra A] (hA : IsFinitelyPresentedMV A)
    (S : Finset (A × A)) :
    IsFinitelyPresentedMV (MVCongruence.span (S : Set (A × A))).toFilter.Quotient := by
  classical
  obtain ⟨k, P, hP, ⟨e⟩⟩ := hA
  let mapPair : A × A → freeQuotient k P × freeQuotient k P := fun p ↦ (e p.1, e p.2)
  let S' : Finset (freeQuotient k P × freeQuotient k P) := S.image mapPair
  obtain ⟨Q, hQ, ⟨eInter⟩⟩ :=
    MVAlgebra.FreeMVAlgebra.exists_polyQuotient_mvEquiv_inter_of_fg_congruence hP S'
  let F₁ := (MVCongruence.span (S : Set (A × A))).toFilter
  let F₂ := (MVCongruence.span (S' : Set (freeQuotient k P × freeQuotient k P))).toFilter
  let π₁ : MVHom A F₂.Quotient := F₂.quotientMkHom.comp e.toMVHom
  have hcok : F₁ = MVAlgebra.Filter.coker π₁ := by
    apply MVAlgebra.Filter.ext; intro a
    rw [MVAlgebra.Filter.mem_coker, MVHom.comp_apply, MVEquiv.toMVHom_apply,
      MVAlgebra.Filter.quotientMkHom_apply, F₂.quotientMk_eq_one_iff]
    change a ∈ F₁ ↔ e a ∈ F₂
    have hmap : F₂ = F₁.map e.toMVHom := by
      have himg : (⋃ p ∈ (S' : Set (freeQuotient k P × freeQuotient k P)),
          {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1}) =
          e.toMVHom '' (⋃ p ∈ (S : Set (A × A)),
            {MVAlgebra.mvImp p.1 p.2, MVAlgebra.mvImp p.2 p.1}) := by
        ext z
        simp only [S', Finset.coe_image, mapPair, Set.mem_iUnion, Finset.mem_coe,
          Set.mem_image, Prod.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, ⟨a, b, hab, hmk⟩, hz⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
          rcases hz with rfl | rfl
          · exact ⟨_, ⟨a, b, hab, Or.inl rfl⟩,
              by simp only [MVEquiv.toMVHom_apply, MVHom.map_mvImp]⟩
          · exact ⟨_, ⟨a, b, hab, Or.inr rfl⟩,
              by simp only [MVEquiv.toMVHom_apply, MVHom.map_mvImp]⟩
        · rintro ⟨w, ⟨a, b, hab, hw⟩, rfl⟩
          refine ⟨e a, e b, ⟨a, b, hab, rfl⟩, ?_⟩
          rcases hw with rfl | rfl
          · exact Or.inl (by simp only [MVEquiv.toMVHom_apply, MVHom.map_mvImp])
          · exact Or.inr (by simp only [MVEquiv.toMVHom_apply, MVHom.map_mvImp])
      dsimp only [F₂, F₁]
      rw [MVCongruence.toFilter_span, MVCongruence.toFilter_span, himg]
      refine le_antisymm ?_ ?_
      · rw [MVAlgebra.Filter.span_le]
        rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, MVAlgebra.Filter.mem_map_iff_of_surjective e.surjective]
        exact ⟨x, MVAlgebra.Filter.subset_span _ hx, rfl⟩
      · rw [MVAlgebra.Filter.gc_map_comap e.toMVHom, MVAlgebra.Filter.span_le]
        intro x hx
        rw [SetLike.mem_coe, MVAlgebra.Filter.mem_comap]
        exact MVAlgebra.Filter.subset_span _ ⟨x, hx, rfl⟩
    rw [hmap, MVAlgebra.Filter.mem_map_iff_of_surjective e.surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨x, hx, hxe⟩ ↦ (e.injective hxe) ▸ hx⟩
  have hsurj : Function.Surjective π₁ := F₂.quotientMkHom_surjective.comp e.surjective
  refine ⟨k, P ∩ Q, hP.inter hQ,
    ⟨(MVAlgebra.FreeMVAlgebra.quotientEquivOfSurjective π₁ hsurj hcok).trans eInter⟩⟩

end PrelimMV

/-! ### Section 2.3: Syntax and Hilbert Calculus of `FP(Ł, Ł)` -/

/-- Event formulas of `FP(Ł, Ł)`: Łukasiewicz propositional terms over `ℕ`-indexed variables. -/
abbrev EventForm : Type := MVTerm ℕ

/-- Modal formulas of `FP(Ł, Ł)`: outer Łukasiewicz propositional terms whose atoms are `P(φ)`. -/
abbrev ModalForm : Type := MVTerm EventForm

/-- Atomic modal formula `P(φ)` ("`φ` is probable"). -/
def P (φ : EventForm) : ModalForm := .var φ

/-- Definitional unfolding of `P`. -/
theorem P_def (φ : EventForm) : P φ = .var φ := rfl

/-- Syntactic list of Łukasiewicz variables occurring in an `EventForm`. -/
def eventVarList : EventForm → List ℕ
  | .var k => [k]
  | .zero => []
  | .neg t => eventVarList t
  | .add a b => eventVarList a ++ eventVarList b

/-- Finite set of Łukasiewicz variables occurring in an `EventForm`. -/
def eventVars (φ : EventForm) : Finset ℕ := (eventVarList φ).toFinset

@[simp] theorem mem_eventVars_var (k : ℕ) : k ∈ eventVars (.var k) := by
  simp [eventVars, eventVarList]

@[simp] theorem eventVars_zero : eventVars .zero = ∅ := by
  simp [eventVars, eventVarList]

@[simp] theorem eventVars_neg (φ : EventForm) : eventVars (.neg φ) = eventVars φ := rfl

@[simp] theorem eventVars_add (φ ψ : EventForm) :
    eventVars (.add φ ψ) = eventVars φ ∪ eventVars ψ := by
  simp [eventVars, eventVarList]

/-- List of inner event formulas occurring as atomic `P(φ)` in a `ModalForm`. -/
def modalEventsRaw : ModalForm → List EventForm
  | .var φ => [φ]
  | .zero => []
  | .neg Φ => modalEventsRaw Φ
  | .add Φ Ψ => modalEventsRaw Φ ++ modalEventsRaw Ψ

/-- Deduplicated list of events occurring in a `ModalForm`. -/
def modalEventsList (Φ : ModalForm) : List EventForm := (modalEventsRaw Φ).dedup

/-- Finite set of events occurring in a `ModalForm`. -/
def modalEvents (Φ : ModalForm) : Finset EventForm := (modalEventsRaw Φ).toFinset

@[simp] theorem modalEvents_p (φ : EventForm) : modalEvents (P φ) = {φ} := by
  simp [modalEvents, modalEventsRaw, P]

@[simp] theorem modalEvents_zero : modalEvents (.zero : ModalForm) = ∅ := by
  simp [modalEvents, modalEventsRaw]

@[simp] theorem modalEvents_neg (Φ : ModalForm) : modalEvents (.neg Φ) = modalEvents Φ := rfl

@[simp] theorem modalEvents_add (Φ Ψ : ModalForm) :
    modalEvents (.add Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  simp [modalEvents, modalEventsRaw]

/-- Finite set `Var(Φ)` of inner Łukasiewicz propositional variables occurring in `Φ`. -/
def modalVars (Φ : ModalForm) : Finset ℕ := (modalEvents Φ).biUnion eventVars

/-- Sorted canonical variable list of a finite set `vs : Finset ℕ`. -/
def sortedVars (vs : Finset ℕ) : List ℕ := vs.sort (· ≤ ·)

theorem sortedVars_nodup (vs : Finset ℕ) : (sortedVars vs).Nodup :=
  Finset.sort_nodup vs (· ≤ ·)

@[simp] theorem mem_sortedVars {vs : Finset ℕ} {k : ℕ} : k ∈ sortedVars vs ↔ k ∈ vs :=
  Finset.mem_sort (· ≤ ·)

theorem length_sortedVars (vs : Finset ℕ) : (sortedVars vs).length = vs.card :=
  Finset.length_sort (· ≤ ·)

/-- Map a variable index `k : ℕ` along a list `vs : List ℕ` into `FreeMVAlgebra (Fin vs.length)`,
defaulting out-of-scope indices to `mvZero`. -/
noncomputable def varInFree (vs : List ℕ) (k : ℕ) :
    MVAlgebra.FreeMVAlgebra (Fin vs.length) :=
  if h : k ∈ vs then MVAlgebra.FreeMVAlgebra.var ⟨vs.idxOf k, List.idxOf_lt_length_iff.mpr h⟩
  else MVAlgebra.mvZero

/-- Interpret an `EventForm` in `FreeMVAlgebra (Fin vs.length)` using `vs`. -/
noncomputable def freeOfEvent (vs : List ℕ) (φ : EventForm) :
    MVAlgebra.FreeMVAlgebra (Fin vs.length) :=
  φ.eval (varInFree vs)

@[simp] theorem freeOfEvent_zero (vs : List ℕ) :
    freeOfEvent vs .zero = MVAlgebra.mvZero := rfl

@[simp] theorem freeOfEvent_neg (vs : List ℕ) (φ : EventForm) :
    freeOfEvent vs (.neg φ) = MVAlgebra.mvNeg (freeOfEvent vs φ) := rfl

@[simp] theorem freeOfEvent_add (vs : List ℕ) (φ ψ : EventForm) :
    freeOfEvent vs (.add φ ψ) = MVAlgebra.mvAdd (freeOfEvent vs φ) (freeOfEvent vs ψ) := rfl

@[simp] theorem freeOfEvent_one (vs : List ℕ) :
    freeOfEvent vs .one = MVAlgebra.mvOne := rfl

@[simp] theorem freeOfEvent_mul (vs : List ℕ) (φ ψ : EventForm) :
    freeOfEvent vs (.mul φ ψ) = MVAlgebra.mvMul (freeOfEvent vs φ) (freeOfEvent vs ψ) := rfl

/-- If `⊢_Ł φ ↔ ψ`, then `freeOfEvent vs φ = freeOfEvent vs ψ`. -/
theorem freeOfEvent_eq_of_equiv {vs : List ℕ} {φ ψ : EventForm}
    (h : LukasiewiczLogic.IsTheorem (MVTerm.equiv φ ψ)) :
    freeOfEvent vs φ = freeOfEvent vs ψ := by
  have heq := LukasiewiczLogic.IsTheorem.eval_eq_one h (varInFree vs)
  rw [MVTerm.eval_equiv_eq_one_iff] at heq
  exact heq

/-- If `⊢_Ł φ`, then `freeOfEvent vs φ = 1`. -/
theorem freeOfEvent_eq_one_of_isTheorem {vs : List ℕ} {φ : EventForm}
    (h : LukasiewiczLogic.IsTheorem φ) : freeOfEvent vs φ = MVAlgebra.mvOne :=
  LukasiewiczLogic.IsTheorem.eval_eq_one h (varInFree vs)

namespace FP

/-- Axiom schemas of `FP(Ł, Ł)`: outer Łukasiewicz propositional schemas together with the
probability modality schemas for negation, implication, and finite additivity. -/
inductive IsAxiom : ModalForm → Prop
  /-- Outer Łukasiewicz propositional logic axioms on modal formulas. -/
  | luk {Φ : ModalForm} (h : LukasiewiczLogic.IsAxiom Φ) : IsAxiom Φ
  /-- Probability of negation: `¬P(φ) ↔ P(¬φ)`. -/
  | p1 (φ : EventForm) : IsAxiom (MVTerm.equiv (.neg (P φ)) (P (.neg φ)))
  /-- Distributivity over implication: `P(φ → ψ) → (P(φ) → P(ψ))`. -/
  | p2 (φ ψ : EventForm) :
      IsAxiom (MVTerm.imp (P (MVTerm.imp φ ψ)) (MVTerm.imp (P φ) (P ψ)))
  /-- Finite additivity law: `P(φ ⊕ ψ) ↔ ((P(φ) → P(φ ⊙ ψ)) → P(ψ))`. -/
  | p3 (φ ψ : EventForm) :
      IsAxiom (MVTerm.equiv (P (.add φ ψ))
        (MVTerm.imp (MVTerm.imp (P φ) (P (MVTerm.mul φ ψ))) (P ψ)))

/-- Syntactic derivability `Γ ⊢_FP Φ` in `FP(Ł, Ł)` with modus ponens and necessitation from
theorems of Łukasiewicz event logic. -/
inductive Derivable (Γ : Set ModalForm) : ModalForm → Prop
  /-- Premise rule. -/
  | premise {Φ : ModalForm} (h : Φ ∈ Γ) : Derivable Γ Φ
  /-- Axiom schema instance of `FP(Ł, Ł)`. -/
  | ax {Φ : ModalForm} (h : IsAxiom Φ) : Derivable Γ Φ
  /-- Necessitation rule: from `⊢_Ł φ`, derive `P(φ)`. -/
  | nec {φ : EventForm} (h : LukasiewiczLogic.IsTheorem φ) : Derivable Γ (P φ)
  /-- Modus ponens on modal formulas. -/
  | mp {Φ Ψ : ModalForm} (hΦ : Derivable Γ Φ) (hΦΨ : Derivable Γ (MVTerm.imp Φ Ψ)) :
      Derivable Γ Ψ

/-- Provability `⊢_FP Φ` in `FP(Ł, Ł)` (`∅ ⊢_FP Φ`). -/
def Provable (Φ : ModalForm) : Prop := Derivable ∅ Φ

/-- Definitional unfolding of `FP.Provable`. -/
theorem provable_def (Φ : ModalForm) : Provable Φ = Derivable ∅ Φ := rfl

/-- Monotonicity of `FP.Derivable` under premise inclusion. -/
theorem Derivable.mono {Γ Δ : Set ModalForm} (hsub : Γ ⊆ Δ) {Φ : ModalForm}
    (h : Derivable Γ Φ) : Derivable Δ Φ := by
  induction h with
  | premise hm => exact .premise (hsub hm)
  | ax ha => exact .ax ha
  | nec ht => exact .nec ht
  | mp _ _ i1 i2 => exact .mp i1 i2

/-- Cut rule for `FP.Derivable`. -/
theorem Derivable.cut {Γ Δ : Set ModalForm} (hΔ : ∀ Ψ ∈ Δ, Derivable Γ Ψ) {Φ : ModalForm}
    (h : Derivable Δ Φ) : Derivable Γ Φ := by
  induction h with
  | premise hm => exact hΔ _ hm
  | ax ha => exact .ax ha
  | nec ht => exact .nec ht
  | mp _ _ i1 i2 => exact .mp i1 i2

/-- Every provable formula of `FP(Ł, Ł)` is derivable from any premise set `Γ`. -/
theorem Provable.derivable {Γ : Set ModalForm} {Φ : ModalForm} (h : Provable Φ) :
    Derivable Γ Φ :=
  h.mono (Set.empty_subset Γ)

/-- Every outer Łukasiewicz derivation transfers directly into `FP.Derivable`. -/
theorem Derivable.ofLuk {Γ : Set ModalForm} {Φ : ModalForm}
    (h : LukasiewiczLogic.Derivable Γ Φ) : Derivable Γ Φ := by
  induction h with
  | premise hm => exact .premise hm
  | ax ha => exact .ax (.luk ha)
  | mp _ _ i1 i2 => exact .mp i1 i2

/-- Every outer Łukasiewicz theorem transfers directly into `FP.Provable`. -/
theorem Provable.ofLuk {Φ : ModalForm} (h : LukasiewiczLogic.IsTheorem Φ) : Provable Φ :=
  Derivable.ofLuk h

/-- Hypothetical syllogism in `FP`. -/
theorem derivable_imp_trans {Γ : Set ModalForm} {Φ Ψ Χ : ModalForm}
    (h1 : Derivable Γ (MVTerm.imp Φ Ψ)) (h2 : Derivable Γ (MVTerm.imp Ψ Χ)) :
    Derivable Γ (MVTerm.imp Φ Χ) :=
  .mp h2 (.mp h1 (Derivable.ofLuk (LukasiewiczLogic.Derivable.ax (.l2 Φ Ψ Χ))))

/-- Biconditional introduction in `FP`. -/
theorem derivable_equiv_intro {Γ : Set ModalForm} {Φ Ψ : ModalForm}
    (h1 : Derivable Γ (MVTerm.imp Φ Ψ)) (h2 : Derivable Γ (MVTerm.imp Ψ Φ)) :
    Derivable Γ (MVTerm.equiv Φ Ψ) :=
  (Derivable.ofLuk (LukasiewiczLogic.derivable_equiv_intro
    (LukasiewiczLogic.Derivable.premise (Set.mem_insert _ _))
    (LukasiewiczLogic.Derivable.premise (Set.mem_insert_of_mem _ (Set.mem_singleton _))))).cut
      fun _ hm ↦ by
        rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact h1
        · rcases Set.mem_singleton_iff.mp hm' with rfl; exact h2

/-- Left elimination of biconditional in `FP`. -/
theorem derivable_equiv_elim_left {Γ : Set ModalForm} {Φ Ψ : ModalForm}
    (h : Derivable Γ (MVTerm.equiv Φ Ψ)) : Derivable Γ (MVTerm.imp Φ Ψ) :=
  (Derivable.ofLuk (LukasiewiczLogic.derivable_equiv_elim_left
    (LukasiewiczLogic.Derivable.premise (Set.mem_singleton _)))).cut
      fun _ hm ↦ by rcases Set.mem_singleton_iff.mp hm with rfl; exact h

/-- Right elimination of biconditional in `FP`. -/
theorem derivable_equiv_elim_right {Γ : Set ModalForm} {Φ Ψ : ModalForm}
    (h : Derivable Γ (MVTerm.equiv Φ Ψ)) : Derivable Γ (MVTerm.imp Ψ Φ) :=
  (Derivable.ofLuk (LukasiewiczLogic.derivable_equiv_elim_right
    (LukasiewiczLogic.Derivable.premise (Set.mem_singleton _)))).cut
      fun _ hm ↦ by rcases Set.mem_singleton_iff.mp hm with rfl; exact h

/-- Reflexivity of provable biconditional in `FP`. -/
theorem derivable_equiv_refl {Γ : Set ModalForm} (Φ : ModalForm) :
    Derivable Γ (MVTerm.equiv Φ Φ) :=
  Derivable.ofLuk (LukasiewiczLogic.derivable_equiv_refl Φ)

/-- Symmetry of provable biconditional in `FP`. -/
theorem derivable_equiv_symm {Γ : Set ModalForm} {Φ Ψ : ModalForm}
    (h : Derivable Γ (MVTerm.equiv Φ Ψ)) : Derivable Γ (MVTerm.equiv Ψ Φ) :=
  derivable_equiv_intro (derivable_equiv_elim_right h) (derivable_equiv_elim_left h)

/-- Transitivity of provable biconditional in `FP`. -/
theorem derivable_equiv_trans {Γ : Set ModalForm} {Φ Ψ Χ : ModalForm}
    (h1 : Derivable Γ (MVTerm.equiv Φ Ψ)) (h2 : Derivable Γ (MVTerm.equiv Ψ Χ)) :
    Derivable Γ (MVTerm.equiv Φ Χ) :=
  derivable_equiv_intro
    (derivable_imp_trans (derivable_equiv_elim_left h1) (derivable_equiv_elim_left h2))
    (derivable_imp_trans (derivable_equiv_elim_right h2) (derivable_equiv_elim_right h1))

/-- Contraposition rule in `FP`. -/
theorem derivable_contrapose {Γ : Set ModalForm} {Φ Ψ : ModalForm}
    (h : Derivable Γ (MVTerm.imp Φ Ψ)) : Derivable Γ (MVTerm.imp (.neg Ψ) (.neg Φ)) :=
  (Derivable.ofLuk (LukasiewiczLogic.derivable_contrapose
    (LukasiewiczLogic.Derivable.premise (Set.mem_singleton _)))).cut
      fun _ hm ↦ by rcases Set.mem_singleton_iff.mp hm with rfl; exact h

/-- Monotonicity of truncated sum in `FP`. -/
theorem derivable_add_mono {Γ : Set ModalForm} {Φ₁ Φ₂ Ψ₁ Ψ₂ : ModalForm}
    (h1 : Derivable Γ (MVTerm.imp Φ₁ Φ₂)) (h2 : Derivable Γ (MVTerm.imp Ψ₁ Ψ₂)) :
    Derivable Γ (MVTerm.imp (.add Φ₁ Ψ₁) (.add Φ₂ Ψ₂)) :=
  (Derivable.ofLuk (LukasiewiczLogic.derivable_add_mono
    (LukasiewiczLogic.Derivable.premise (Set.mem_insert _ _))
    (LukasiewiczLogic.Derivable.premise (Set.mem_insert_of_mem _ (Set.mem_singleton _))))).cut
      fun _ hm ↦ by
        rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact h1
        · rcases Set.mem_singleton_iff.mp hm' with rfl; exact h2

/-- Congruence of provable biconditional under outer negation in `FP`. -/
theorem derivable_equiv_neg {Γ : Set ModalForm} {Φ Ψ : ModalForm}
    (h : Derivable Γ (MVTerm.equiv Φ Ψ)) :
    Derivable Γ (MVTerm.equiv (.neg Φ) (.neg Ψ)) :=
  derivable_equiv_intro
    (derivable_contrapose (derivable_equiv_elim_right h))
    (derivable_contrapose (derivable_equiv_elim_left h))

/-- Congruence of provable biconditional under outer truncated sum in `FP`. -/
theorem derivable_equiv_add {Γ : Set ModalForm} {Φ₁ Φ₂ Ψ₁ Ψ₂ : ModalForm}
    (h1 : Derivable Γ (MVTerm.equiv Φ₁ Φ₂)) (h2 : Derivable Γ (MVTerm.equiv Ψ₁ Ψ₂)) :
    Derivable Γ (MVTerm.equiv (.add Φ₁ Ψ₁) (.add Φ₂ Ψ₂)) :=
  derivable_equiv_intro
    (derivable_add_mono (derivable_equiv_elim_left h1) (derivable_equiv_elim_left h2))
    (derivable_add_mono (derivable_equiv_elim_right h1) (derivable_equiv_elim_right h2))

/-- Congruence of provable biconditional under outer `MVTerm` substitution in `FP`. -/
theorem derivable_equiv_bind {V : Type*} {Γ : Set ModalForm} (t : MVTerm V)
    {σ₁ σ₂ : V → ModalForm} (heq : ∀ i : V, Derivable Γ (MVTerm.equiv (σ₁ i) (σ₂ i))) :
    Derivable Γ (MVTerm.equiv (t.bind σ₁) (t.bind σ₂)) := by
  induction t with
  | var i => exact heq i
  | zero => exact derivable_equiv_refl .zero
  | neg _ ih => exact derivable_equiv_neg ih
  | add _ _ ih1 ih2 => exact derivable_equiv_add ih1 ih2

/-- Substitution of equivalents for the inner layer of `FP(Ł, Ł)`: if `⊢_Ł φ i ↔ φ' i` for all
`i`, then `⊢_FP t[P(φ)] ↔ t[P(φ')]`. -/
theorem propSubstitution {k : ℕ} (t : MVTerm (Fin k)) {φ φ' : Fin k → EventForm}
    (heq : ∀ i : Fin k, LukasiewiczLogic.IsTheorem (MVTerm.equiv (φ i) (φ' i))) :
    Provable (MVTerm.equiv (t.bind fun i ↦ P (φ i)) (t.bind fun i ↦ P (φ' i))) := by
  refine derivable_equiv_bind t fun i ↦ derivable_equiv_intro ?_ ?_
  · exact .mp (.nec (LukasiewiczLogic.derivable_equiv_elim_left (heq i))) (.ax (.p2 (φ i) (φ' i)))
  · exact .mp (.nec (LukasiewiczLogic.derivable_equiv_elim_right (heq i))) (.ax (.p2 (φ' i) (φ i)))

/-- Inner substitution of equivalents across arbitrary `ModalForm`s sharing the same outer
structure under an event equivalence hypothesis. -/
theorem isTheorem_equiv_bind_of_forall_luk_equiv {V : Type*} (t : MVTerm V)
    {φ φ' : V → EventForm}
    (heq : ∀ i : V, LukasiewiczLogic.IsTheorem (MVTerm.equiv (φ i) (φ' i))) :
    Provable (MVTerm.equiv (t.bind fun i ↦ P (φ i)) (t.bind fun i ↦ P (φ' i))) := by
  refine derivable_equiv_bind t fun i ↦ derivable_equiv_intro ?_ ?_
  · exact .mp (.nec (LukasiewiczLogic.derivable_equiv_elim_left (heq i)))
      (.ax (.p2 (φ i) (φ' i)))
  · exact .mp (.nec (LukasiewiczLogic.derivable_equiv_elim_right (heq i)))
      (.ax (.p2 (φ' i) (φ i)))

/-- Substitution of equivalents for the outer layer of `FP(Ł, Ł)`: if `⊢_Ł t ↔ t'`, then
`⊢_FP t[P(φ)] ↔ t'[P(φ)]`. -/
theorem propSubstitution2 {V : Type*} {t t' : MVTerm V}
    (heq : LukasiewiczLogic.IsTheorem (MVTerm.equiv t t')) (σ : V → EventForm) :
    Provable (MVTerm.equiv (t.bind fun i ↦ P (σ i)) (t'.bind fun i ↦ P (σ i))) := by
  have h1 := Provable.ofLuk (heq.bind fun i ↦ P (σ i))
  simpa only [MVTerm.bind_equiv] using h1

/-- Provable normalization in `FP`: `⊢_FP P(⊤) ↔ ⊤`. -/
theorem isTheorem_p_one_equiv_one : Provable (MVTerm.equiv (P .one) .one) := by
  have h1 : Provable (MVTerm.imp (P .one) .one) :=
    Provable.ofLuk (LukasiewiczLogic.derivable_imp_one _)
  have h2 : Provable (MVTerm.imp .one (P .one)) :=
    .mp (.nec LukasiewiczLogic.derivable_one)
      (Provable.ofLuk (LukasiewiczLogic.Derivable.ax (.l1 (P .one) .one)))
  exact derivable_equiv_intro h1 h2

/-- Necessitation of `⊤`: `⊢_FP P(⊤)`. -/
theorem isTheorem_p_one : Provable (P .one) :=
  .nec LukasiewiczLogic.derivable_one

/-- `⊢_FP P(⊥) ↔ ⊥` ("the probability of a contradiction is zero"). -/
theorem isTheorem_p_zero_equiv_zero : Provable (MVTerm.equiv (P .zero) .zero) := by
  have hp1 : Provable (MVTerm.equiv (.neg (P .one)) (P (.neg .one))) := .ax (.p1 .one)
  have heq : LukasiewiczLogic.IsTheorem (MVTerm.equiv (.neg (.one : EventForm)) .zero) := by
    rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one]
    intro v
    rw [MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_neg, MVTerm.eval_one, MVTerm.eval_zero,
      MVAlgebra.mvNeg_one]
  have hsub : Provable (MVTerm.equiv (P (.neg .one)) (P .zero)) := by
    have h1 := isTheorem_equiv_bind_of_forall_luk_equiv (.var () : MVTerm Unit)
      (φ := fun _ ↦ .neg .one) (φ' := fun _ ↦ .zero) (fun _ ↦ heq)
    simpa only [MVTerm.bind_var, P] using h1
  have hneg : Provable (MVTerm.equiv (.neg (P .one)) (.neg .one)) :=
    derivable_equiv_neg isTheorem_p_one_equiv_one
  have hneg1 : Provable (MVTerm.equiv (.neg (.one : ModalForm)) .zero) :=
    Provable.ofLuk ((LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one _).mpr fun v ↦ by
      rw [MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_neg, MVTerm.eval_one, MVTerm.eval_zero,
        MVAlgebra.mvNeg_one])
  exact derivable_equiv_trans (derivable_equiv_symm hsub)
    (derivable_equiv_trans (derivable_equiv_symm hp1) (derivable_equiv_trans hneg hneg1))

/-- Syntactic finite additivity in `FP`: if `⊢_Ł ¬(φ ⊙ ψ)`, then
`⊢_FP P(φ ⊕ ψ) ↔ P(φ) ⊕ P(ψ)`. -/
theorem isTheorem_p_add_of_neg_mul {φ ψ : EventForm}
    (hdisj : LukasiewiczLogic.IsTheorem (MVTerm.neg (MVTerm.mul φ ψ))) :
    Provable (MVTerm.equiv (P (.add φ ψ)) (.add (P φ) (P ψ))) := by
  have hmulZero : LukasiewiczLogic.IsTheorem (MVTerm.equiv (MVTerm.mul φ ψ) .zero) := by
    rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one] at hdisj ⊢
    intro v
    have hv := hdisj v
    rw [MVTerm.eval_neg] at hv
    have hz : (MVTerm.mul φ ψ).eval v = MVAlgebra.mvZero := by
      have := congrArg MVAlgebra.mvNeg hv
      rwa [MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_one] at this
    rw [MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_zero]
    exact hz
  have hpZero : Provable (MVTerm.equiv (P (MVTerm.mul φ ψ)) .zero) := by
    have h1 := isTheorem_equiv_bind_of_forall_luk_equiv (.var () : MVTerm Unit)
      (φ := fun _ ↦ MVTerm.mul φ ψ) (φ' := fun _ ↦ .zero) (fun _ ↦ hmulZero)
    rw [MVTerm.bind_var, MVTerm.bind_var] at h1
    exact derivable_equiv_trans h1 isTheorem_p_zero_equiv_zero
  have houter1 : Provable (MVTerm.equiv
      (MVTerm.imp (MVTerm.imp (P φ) (P (MVTerm.mul φ ψ))) (P ψ))
      (MVTerm.imp (MVTerm.imp (P φ) .zero) (P ψ))) :=
    derivable_equiv_bind
      (MVTerm.imp (MVTerm.imp (.var (0 : Fin 3)) (.var 1)) (.var 2))
      (σ₁ := fun i ↦ match i with | 0 => P φ | 1 => P (MVTerm.mul φ ψ) | 2 => P ψ)
      (σ₂ := fun i ↦ match i with | 0 => P φ | 1 => .zero | 2 => P ψ)
      fun i ↦ by fin_cases i <;> [exact derivable_equiv_refl _; exact hpZero;
        exact derivable_equiv_refl _]
  have houter2 : Provable (MVTerm.equiv
      (MVTerm.imp (MVTerm.imp (P φ) .zero) (P ψ)) (.add (P φ) (P ψ))) :=
    Provable.ofLuk ((LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one _).mpr fun v ↦ by
      rw [MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_imp, MVTerm.eval_imp, MVTerm.eval_zero,
        MVTerm.eval_add, MVAlgebra.mvImp_zero, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg])
  exact derivable_equiv_trans (.ax (.p3 φ ψ)) (derivable_equiv_trans houter1 houter2)

/-- Syntactic disjointness in `FP`: if `⊢_Ł ¬(φ ⊙ ψ)`, then `⊢_FP ¬(P(φ) ⊙ P(ψ))`. -/
theorem isTheorem_neg_mul_p_of_neg_mul {φ ψ : EventForm}
    (hdisj : LukasiewiczLogic.IsTheorem (MVTerm.neg (MVTerm.mul φ ψ))) :
    Provable (MVTerm.neg (MVTerm.mul (P φ) (P ψ))) := by
  have himp : LukasiewiczLogic.IsTheorem (MVTerm.imp φ (.neg ψ)) := by
    rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one] at hdisj ⊢
    intro v
    have hv := hdisj v
    rw [MVTerm.eval_imp, MVTerm.eval_neg, MVAlgebra.mvImp_def]
    rw [MVTerm.eval_neg, MVTerm.eval_mul, MVAlgebra.mvNeg_mvMul] at hv
    exact hv
  have hpimp : Provable (MVTerm.imp (P φ) (P (.neg ψ))) :=
    .mp (.nec himp) (.ax (.p2 φ (.neg ψ)))
  have hneg : Provable (MVTerm.imp (P φ) (.neg (P ψ))) :=
    derivable_imp_trans hpimp (derivable_equiv_elim_right (.ax (.p1 ψ)))
  have hbridge : Provable (MVTerm.imp (MVTerm.imp (P φ) (.neg (P ψ)))
      (.neg (MVTerm.mul (P φ) (P ψ)))) :=
    Provable.ofLuk ((LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one _).mpr fun v ↦ by
      simp only [MVTerm.eval_imp, MVTerm.eval_neg, MVTerm.eval_mul, MVAlgebra.mvNeg_mvMul,
        MVAlgebra.mvImp_def, MVAlgebra.mvNeg_mvAdd_self])
  exact .mp hneg hbridge

end FP

/-! ### MV-Algebra States, Hyperstates, and Soundness of `FP(Ł, Ł)` -/

/-- A `G`-valued state on an MV-algebra `A` with distinguished order unit `u ≥ 0`
(generalizing standard `[0, 1]`-states and `[0, 1]*`-hyperstates). -/
structure GroupState (A : Type*) [MVAlgebra A] (G : Type*) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] where
  /-- Underlying function `A → [0, u]`. -/
  toFun : A → Set.Icc (0 : G) u
  /-- Normalization: `s(⊤) = u`. -/
  map_mvOne' : toFun MVAlgebra.mvOne = MVAlgebra.mvOne
  /-- Finite additivity: `s(a ⊕ b) = s(a) + s(b)` whenever `a ⊙ b = ⊥`. -/
  map_add_of_mul_eq_zero' {a b : A} : MVAlgebra.mvMul a b = MVAlgebra.mvZero →
    ((toFun (MVAlgebra.mvAdd a b) : Set.Icc (0 : G) u) : G) =
      (toFun a : G) + (toFun b : G)

/-- A standard `[0, 1]`-valued MV-algebra state. -/
abbrev MVState (A : Type*) [MVAlgebra A] : Type _ := GroupState A ℝ 1

/-- A `[0, 1]*`-valued hyperstate on an MV-algebra `A`. -/
abbrev HyperState (A : Type*) [MVAlgebra A] : Type _ := GroupState A ℝ* 1

namespace GroupState

section Basic
variable {A : Type*} [MVAlgebra A] {G : Type*} [AddCommGroup G] [Lattice G]
  [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]

instance instFunLike : FunLike (GroupState A G u) A (Set.Icc (0 : G) u) where
  coe s := s.toFun
  coe_injective s t h := by cases s; cases t; congr

@[ext] theorem ext {s t : GroupState A G u} (h : ∀ a : A, s a = t a) : s = t :=
  DFunLike.ext s t h

@[simp] theorem toFun_eq_coe (s : GroupState A G u) : s.toFun = s := rfl

@[simp] theorem map_mvOne (s : GroupState A G u) : s MVAlgebra.mvOne = MVAlgebra.mvOne :=
  s.map_mvOne'

theorem coe_map_mvOne (s : GroupState A G u) :
    ((s MVAlgebra.mvOne : Set.Icc (0 : G) u) : G) = u := by
  rw [map_mvOne, coe_mvOne_icc]

theorem map_add_of_mul_eq_zero (s : GroupState A G u) {a b : A}
    (h : MVAlgebra.mvMul a b = MVAlgebra.mvZero) :
    ((s (MVAlgebra.mvAdd a b) : Set.Icc (0 : G) u) : G) = (s a : G) + (s b : G) :=
  s.map_add_of_mul_eq_zero' h

theorem coe_map_mvZero (s : GroupState A G u) :
    ((s MVAlgebra.mvZero : Set.Icc (0 : G) u) : G) = 0 := by
  have h := s.map_add_of_mul_eq_zero (MVAlgebra.mvMul_zero (MVAlgebra.mvOne : A))
  rw [MVAlgebra.mvAdd_zero, s.coe_map_mvOne] at h
  have h' : u + 0 = u + (s MVAlgebra.mvZero : G) := (add_zero u).trans h
  exact (add_left_cancel h').symm

@[simp] theorem map_mvZero (s : GroupState A G u) : s MVAlgebra.mvZero = MVAlgebra.mvZero :=
  Subtype.ext s.coe_map_mvZero

theorem coe_map_mvNeg (s : GroupState A G u) (a : A) :
    ((s (MVAlgebra.mvNeg a) : Set.Icc (0 : G) u) : G) = u - (s a : G) := by
  have h := s.map_add_of_mul_eq_zero (MVAlgebra.mvMul_mvNeg_self a)
  rw [MVAlgebra.mvAdd_mvNeg_self, s.coe_map_mvOne] at h
  exact eq_sub_of_add_eq' h.symm

@[simp] theorem map_mvNeg (s : GroupState A G u) (a : A) :
    s (MVAlgebra.mvNeg a) = MVAlgebra.mvNeg (s a) :=
  Subtype.ext (by rw [coe_map_mvNeg, coe_mvNeg_icc])

theorem coe_map_mvAdd_mvSub (s : GroupState A G u) (a b : A) :
    ((s b : Set.Icc (0 : G) u) : G) + (s (MVAlgebra.mvSub a b) : G) =
      (s (MVAlgebra.mvSup a b) : G) := by
  have hdisj : MVAlgebra.mvMul b (MVAlgebra.mvSub a b) = MVAlgebra.mvZero := by
    rw [MVAlgebra.mvSub_def, ← MVAlgebra.mvMul_assoc, MVAlgebra.mvMul_comm b a,
      MVAlgebra.mvMul_assoc, MVAlgebra.mvMul_mvNeg_self, MVAlgebra.mvMul_zero]
  have h := s.map_add_of_mul_eq_zero hdisj
  rw [MVAlgebra.mvAdd_comm, ← MVAlgebra.mvSup_eq_mvSub_mvAdd] at h
  exact h.symm

theorem coe_map_mvSub_of_mvLe (s : GroupState A G u) {a b : A} (h : MVAlgebra.mvLe b a) :
    ((s (MVAlgebra.mvSub a b) : Set.Icc (0 : G) u) : G) = (s a : G) - (s b : G) := by
  have hsup := s.coe_map_mvAdd_mvSub a b
  rw [MVAlgebra.mvSup_comm, MVAlgebra.mvSup_eq_right_of_mvLe h] at hsup
  exact eq_sub_of_add_eq' hsup

theorem map_mono (s : GroupState A G u) {a b : A} (h : MVAlgebra.mvLe a b) :
    s a ≤ s b := by
  have hsup := s.coe_map_mvAdd_mvSub b a
  rw [MVAlgebra.mvSup_comm, MVAlgebra.mvSup_eq_right_of_mvLe h] at hsup
  exact Subtype.mk_le_mk.mpr (le_of_le_of_eq (le_add_of_nonneg_right (s _).2.1) hsup)

private lemma coe_mvSub_icc {H : Type*} [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
    {v : H} [Fact (0 ≤ v)] (x y : Set.Icc (0 : H) v) :
    ((MVAlgebra.mvSub x y : Set.Icc (0 : H) v) : H) = ((x : H) - y) ⊔ 0 := by
  rw [MVAlgebra.mvSub_def, coe_mvMul_icc, coe_mvNeg_icc]
  congr 1; abel

private lemma mvSub_mvAdd_left_eq_mvSub_mvMul {B : Type*} [MVAlgebra B] (a b : B) :
    MVAlgebra.mvSub (MVAlgebra.mvAdd a b) a = MVAlgebra.mvSub b (MVAlgebra.mvMul a b) := by
  let t₁ : MVTerm (Fin 2) := MVTerm.sub (.add (.var 0) (.var 1)) (.var 0)
  let t₂ : MVTerm (Fin 2) := MVTerm.sub (.var 1) (MVTerm.mul (.var 0) (.var 1))
  have hall : ∀ v : Fin 2 → unitInterval, t₁.eval v = t₂.eval v := fun v ↦ by
    apply Subtype.ext
    simp only [t₁, t₂, MVTerm.eval_sub, MVTerm.eval_add, MVTerm.eval_mul, MVTerm.eval_var,
      coe_mvSub_icc, coe_mvAdd_icc, coe_mvMul_icc]
    have h0a := (v 0).2.1; have h0b := (v 0).2.2
    have h1a := (v 1).2.1; have h1b := (v 1).2.2
    by_cases h : (v 0 : ℝ) + v 1 ≤ 1
    · have hm1 : max ((v 0 : ℝ) + v 1 - 1) 0 = 0 := max_eq_right (by linarith)
      rw [min_eq_left h, max_eq_left (by linarith), add_sub_cancel_left,
        hm1, sub_zero, max_eq_left h1a]
    · have hgt : 1 < (v 0 : ℝ) + v 1 := lt_of_not_ge h
      rw [min_eq_right hgt.le, max_eq_left (sub_nonneg.mpr h0b),
        max_eq_left (sub_nonneg.mpr hgt.le),
        show (v 1 : ℝ) - ((v 0 : ℝ) + v 1 - 1) = 1 - v 0 by ring,
        max_eq_left (sub_nonneg.mpr h0b)]
  have hmv := (MVTerm.forall_eval_eq_iff_realUnitInterval t₁ t₂).mpr hall B ![a, b]
  simpa only [t₁, t₂, MVTerm.eval_sub, MVTerm.eval_add, MVTerm.eval_mul, MVTerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hmv

private lemma mvSub_mvSup_left_eq_mvSub_mvInf {B : Type*} [MVAlgebra B] (a b : B) :
    MVAlgebra.mvSub (MVAlgebra.mvSup a b) a = MVAlgebra.mvSub b (MVAlgebra.mvInf a b) := by
  let t₁ : MVTerm (Fin 2) := MVTerm.sub (MVTerm.sup (.var 0) (.var 1)) (.var 0)
  let t₂ : MVTerm (Fin 2) := MVTerm.sub (.var 1) (MVTerm.inf (.var 0) (.var 1))
  have hall : ∀ v : Fin 2 → unitInterval, t₁.eval v = t₂.eval v := fun v ↦ by
    apply Subtype.ext
    simp only [t₁, t₂, MVTerm.eval_sub, MVTerm.eval_sup, MVTerm.eval_inf, MVTerm.eval_var,
      coe_mvSub_icc, coe_mvSup_icc, coe_mvInf_icc]
    by_cases h : (v 0 : ℝ) ≤ v 1
    · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, max_eq_left (sub_nonneg.mpr h)]
    · have hgt : (v 1 : ℝ) < v 0 := lt_of_not_ge h
      rw [sup_eq_left.mpr hgt.le, inf_eq_right.mpr hgt.le, sub_self, sub_self]
  have hmv := (MVTerm.forall_eval_eq_iff_realUnitInterval t₁ t₂).mpr hall B ![a, b]
  simpa only [t₁, t₂, MVTerm.eval_sub, MVTerm.eval_sup, MVTerm.eval_inf, MVTerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hmv

/-- Chang's additivity identity: `s(a ⊕ b) + s(a ⊙ b) = s(a) + s(b)`. -/
theorem coe_map_mvAdd_add_coe_map_mvMul (s : GroupState A G u) (a b : A) :
    ((s (MVAlgebra.mvAdd a b) : Set.Icc (0 : G) u) : G) + (s (MVAlgebra.mvMul a b) : G) =
      (s a : G) + (s b : G) := by
  have h1 := s.coe_map_mvSub_of_mvLe (MVAlgebra.mvLe_mvAdd_left a b)
  have h2 := s.coe_map_mvSub_of_mvLe (MVAlgebra.mvMul_le_right a b)
  rw [mvSub_mvAdd_left_eq_mvSub_mvMul] at h1
  have hsub : ((s (MVAlgebra.mvAdd a b) : Set.Icc (0 : G) u) : G) - (s a : G) =
      (s b : G) - (s (MVAlgebra.mvMul a b) : G) := h1.symm.trans h2
  have h3 := congrArg (· + ((s a : G) + (s (MVAlgebra.mvMul a b) : G))) hsub
  calc ((s (MVAlgebra.mvAdd a b) : Set.Icc (0 : G) u) : G) + (s (MVAlgebra.mvMul a b) : G)
      = ((s (MVAlgebra.mvAdd a b) : G) - (s a : G)) +
          ((s a : G) + (s (MVAlgebra.mvMul a b) : G)) := by abel
    _ = ((s b : G) - (s (MVAlgebra.mvMul a b) : G)) +
          ((s a : G) + (s (MVAlgebra.mvMul a b) : G)) := h3
    _ = (s a : G) + (s b : G) := by abel

/-- Lattice valuation identity: `s(a ∨ b) + s(a ∧ b) = s(a) + s(b)`. -/
theorem coe_map_mvSup_add_coe_map_mvInf (s : GroupState A G u) (a b : A) :
    ((s (MVAlgebra.mvSup a b) : Set.Icc (0 : G) u) : G) + (s (MVAlgebra.mvInf a b) : G) =
      (s a : G) + (s b : G) := by
  have h1 := s.coe_map_mvSub_of_mvLe (MVAlgebra.mvLe_mvSup_left a b)
  have h2 := s.coe_map_mvSub_of_mvLe (MVAlgebra.mvInf_le_right a b)
  rw [mvSub_mvSup_left_eq_mvSub_mvInf] at h1
  have hsub : ((s (MVAlgebra.mvSup a b) : Set.Icc (0 : G) u) : G) - (s a : G) =
      (s b : G) - (s (MVAlgebra.mvInf a b) : G) := h1.symm.trans h2
  have h3 := congrArg (· + ((s a : G) + (s (MVAlgebra.mvInf a b) : G))) hsub
  calc ((s (MVAlgebra.mvSup a b) : Set.Icc (0 : G) u) : G) + (s (MVAlgebra.mvInf a b) : G)
      = ((s (MVAlgebra.mvSup a b) : G) - (s a : G)) +
          ((s a : G) + (s (MVAlgebra.mvInf a b) : G)) := by abel
    _ = ((s b : G) - (s (MVAlgebra.mvInf a b) : G)) +
          ((s a : G) + (s (MVAlgebra.mvInf a b) : G)) := h3
    _ = (s a : G) + (s b : G) := by abel

/-- Pull back a state along an MV-algebra homomorphism `f : MVHom B A`. -/
def compMVHom {B : Type*} [MVAlgebra B] (s : GroupState A G u) (f : MVHom B A) :
    GroupState B G u where
  toFun b := s (f b)
  map_mvOne' := by rw [f.map_mvOne, s.map_mvOne]
  map_add_of_mul_eq_zero' {a b} hab := by
    rw [f.map_mvAdd]
    exact s.map_add_of_mul_eq_zero (by rw [← f.map_mvMul, hab, f.map_mvZero])

@[simp] theorem compMVHom_apply {B : Type*} [MVAlgebra B] (s : GroupState A G u)
    (f : MVHom B A) (b : B) : s.compMVHom f b = s (f b) := rfl

/-- Every MV-homomorphism `f : MVHom A (Set.Icc 0 u)` is a `GroupState A G u`. -/
def ofMVHom (f : MVHom A (Set.Icc (0 : G) u)) : GroupState A G u where
  toFun a := f a
  map_mvOne' := f.map_mvOne
  map_add_of_mul_eq_zero' {a b} hab := by
    have hmul : MVAlgebra.mvMul (f a) (f b) = MVAlgebra.mvZero := by
      rw [← f.map_mvMul, hab, f.map_mvZero]
    have hmul' : ((f a : Set.Icc (0 : G) u) : G) + (f b : G) - u ≤ 0 := by
      have hc := congrArg Subtype.val hmul
      rw [coe_mvMul_icc, coe_mvZero_icc] at hc
      exact sup_eq_right.mp hc
    have hle : ((f a : Set.Icc (0 : G) u) : G) + (f b : G) ≤ u := sub_nonpos.mp hmul'
    rw [f.map_mvAdd, coe_mvAdd_icc, inf_eq_left.mpr hle]

@[simp] theorem ofMVHom_apply (f : MVHom A (Set.Icc (0 : G) u)) (a : A) :
    ofMVHom f a = f a := rfl

/-- State monotonicity under Łukasiewicz implication: `s(a → b) ≤ s(a) → s(b)` in `Set.Icc 0 u`. -/
theorem map_mvImp_le (s : GroupState A G u) (a b : A) :
    s (MVAlgebra.mvImp a b) ≤ MVAlgebra.mvImp (s a) (s b) := by
  have hid := s.coe_map_mvAdd_add_coe_map_mvMul (MVAlgebra.mvNeg a) b
  have hle1 : ((s (MVAlgebra.mvImp a b) : Set.Icc (0 : G) u) : G) ≤
      (s (MVAlgebra.mvNeg a) : G) + (s b : G) := by
    rw [MVAlgebra.mvImp_def]
    have hnonneg : (0 : G) ≤ (s (MVAlgebra.mvMul (MVAlgebra.mvNeg a) b) : G) := (s _).2.1
    exact (le_add_of_nonneg_right (a := (s (MVAlgebra.mvAdd (MVAlgebra.mvNeg a) b) : G))
      hnonneg).trans_eq hid
  rw [coe_map_mvNeg] at hle1
  refine Subtype.mk_le_mk.mpr ?_
  calc ((s (MVAlgebra.mvImp a b) : Set.Icc (0 : G) u) : G)
      ≤ (u - (s a : G) + (s b : G)) ⊓ u := le_inf hle1 (s _).2.2
    _ = ((MVAlgebra.mvImp (s a) (s b) : Set.Icc (0 : G) u) : G) := by
      rw [MVAlgebra.mvImp_def, coe_mvAdd_icc, coe_mvNeg_icc]

/-- State additivity identity: `s(a ⊕ b) = ((s(a) → s(a ⊙ b)) → s(b))` in `Set.Icc 0 u`. -/
theorem map_mvAdd_eq_imp_imp (s : GroupState A G u) (a b : A) :
    s (MVAlgebra.mvAdd a b) =
      MVAlgebra.mvImp (MVAlgebra.mvImp (s a) (s (MVAlgebra.mvMul a b))) (s b) := by
  have hmul : s (MVAlgebra.mvMul a b) ≤ s a := s.map_mono (MVAlgebra.mvMul_le_left a b)
  have h1 : ((MVAlgebra.mvImp (s a) (s (MVAlgebra.mvMul a b)) : Set.Icc (0 : G) u) : G) =
      u - (s a : G) + (s (MVAlgebra.mvMul a b) : G) := by
    rw [MVAlgebra.mvImp_def, coe_mvAdd_icc, coe_mvNeg_icc]
    refine inf_eq_left.mpr ?_
    have hdiff : (s (MVAlgebra.mvMul a b) : G) - (s a : G) ≤ 0 :=
      sub_nonpos.mpr (Subtype.mk_le_mk.mp hmul)
    calc u - (s a : G) + (s (MVAlgebra.mvMul a b) : G)
        = u + ((s (MVAlgebra.mvMul a b) : G) - (s a : G)) := by abel
      _ ≤ u + 0 := add_le_add_right hdiff u
      _ = u := add_zero u
  have hid := s.coe_map_mvAdd_add_coe_map_mvMul a b
  have h2 : u - (u - (s a : G) + (s (MVAlgebra.mvMul a b) : G)) + (s b : G) =
      (s (MVAlgebra.mvAdd a b) : G) := by
    have hsub : (s (MVAlgebra.mvAdd a b) : G) =
        (s a : G) + (s b : G) - (s (MVAlgebra.mvMul a b) : G) :=
      eq_sub_of_add_eq hid
    rw [hsub]
    abel
  apply Subtype.ext
  rw [MVAlgebra.mvImp_def, coe_mvAdd_icc, coe_mvNeg_icc, h1, h2, inf_eq_left.mpr (s _).2.2]

end Basic

end GroupState

section ModalSemantics

/-- Evaluate a `ModalForm` under a `G`-valued state `s` of `FreeMVAlgebra (Fin vs.length)`. -/
noncomputable def evalGroupState {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (vs : List ℕ)
    (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin vs.length)) G u) (Φ : ModalForm) :
    Set.Icc (0 : G) u :=
  Φ.eval fun φ ↦ s (freeOfEvent vs φ)

/-- Evaluate a `ModalForm` under a standard `[0, 1]`-state `s` on variable list `vs`. -/
noncomputable abbrev evalMVState (vs : List ℕ)
    (s : MVState (MVAlgebra.FreeMVAlgebra (Fin vs.length))) (Φ : ModalForm) : unitInterval :=
  evalGroupState vs s Φ

/-- Evaluate a `ModalForm` under a `[0, 1]*`-hyperstate `s` on variable list `vs`. -/
noncomputable abbrev evalHyperState (vs : List ℕ)
    (s : HyperState (MVAlgebra.FreeMVAlgebra (Fin vs.length))) (Φ : ModalForm) :
    HyperUnitInterval :=
  evalGroupState vs s Φ

/-- Satisfaction `s ⊨ Φ` over the exact variable list `sortedVars (modalVars Φ)`
(`n = |Var(Φ)|`). -/
noncomputable def SatisfiesMVState (Φ : ModalForm)
    (s : MVState (MVAlgebra.FreeMVAlgebra (Fin (sortedVars (modalVars Φ)).length))) : Prop :=
  evalGroupState (sortedVars (modalVars Φ)) s Φ = MVAlgebra.mvOne

/-- Hyperstate satisfaction `s* ⊨ Φ` over `sortedVars (modalVars Φ)`. -/
noncomputable def SatisfiesHyperState (Φ : ModalForm)
    (s : HyperState (MVAlgebra.FreeMVAlgebra (Fin (sortedVars (modalVars Φ)).length))) : Prop :=
  evalGroupState (sortedVars (modalVars Φ)) s Φ = MVAlgebra.mvOne

private lemma varInFree_hom_of_subset {vs ws : List ℕ}
    (hsub : ∀ x ∈ vs, x ∈ ws) {k : ℕ} (hk : k ∈ vs) :
    (MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i))
      (varInFree vs k) = varInFree ws k := by
  simp only [varInFree, hk, ↓reduceDIte, hsub k hk, MVAlgebra.FreeMVAlgebra.lift_var,
    List.get_eq_getElem, List.getElem_idxOf]

private lemma freeOfEvent_hom_of_subset {vs ws : List ℕ}
    (hsub : ∀ x ∈ vs, x ∈ ws) (φ : EventForm) (hφ : ∀ x ∈ eventVars φ, x ∈ vs) :
    (MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i))
      (freeOfEvent vs φ) = freeOfEvent ws φ := by
  let f : MVHom (MVAlgebra.FreeMVAlgebra (Fin vs.length))
      (MVAlgebra.FreeMVAlgebra (Fin ws.length)) :=
    MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i)
  change f (φ.eval (varInFree vs)) = φ.eval (varInFree ws)
  induction φ with
  | var k =>
    simp only [MVTerm.eval_var]
    exact varInFree_hom_of_subset hsub (hφ k (mem_eventVars_var k))
  | zero => simp only [MVTerm.eval_zero, MVHom.map_mvZero]
  | neg _ ih =>
    simp only [eventVars_neg] at hφ
    simp only [MVTerm.eval_neg, MVHom.map_mvNeg, ih hφ]
  | add a b iha ihb =>
    simp only [eventVars_add, Finset.mem_union] at hφ
    simp only [MVTerm.eval_add, MVHom.map_mvAdd,
      iha fun x hx ↦ hφ x (Or.inl hx), ihb fun x hx ↦ hφ x (Or.inr hx)]

/-- Evaluating `Φ` is invariant under extending a variable list containing `modalVars Φ`. -/
theorem evalGroupState_comp_lift {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] {vs ws : List ℕ}
    (hsub : ∀ x ∈ vs, x ∈ ws) (Φ : ModalForm) (hΦ : ∀ x ∈ modalVars Φ, x ∈ vs)
    (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin ws.length)) G u) :
    evalGroupState vs
      (s.compMVHom (MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i)))
      Φ = evalGroupState ws s Φ := by
  let f := MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i)
  change (Φ.eval fun φ ↦ s (f (freeOfEvent vs φ))) = Φ.eval fun φ ↦ s (freeOfEvent ws φ)
  induction Φ with
  | var φ =>
    simp only [MVTerm.eval_var]
    congr 1
    exact freeOfEvent_hom_of_subset hsub φ fun x hx ↦
      hΦ x (Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents, modalEventsRaw], hx⟩)
  | zero => rfl
  | neg _ ih =>
    simp only [MVTerm.eval_neg]
    congr 1
    exact ih fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨φ, hφ, hxv⟩
      exact hΦ x (Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents_neg, hφ], hxv⟩)
  | add _ _ iha ihb =>
    simp only [MVTerm.eval_add]
    have ha := iha fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨φ, hφ, hxv⟩
      exact hΦ x (Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents_add, hφ], hxv⟩)
    have hb := ihb fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨φ, hφ, hxv⟩
      exact hΦ x (Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents_add, hφ], hxv⟩)
    rw [ha, hb]

/-- Lifting a `GroupState` along a retraction from `vs ⊆ ws` (`vs.Nodup`). -/
theorem exists_groupState_extend_of_subset {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] {vs ws : List ℕ}
    (hnd : vs.Nodup) (hsub : ∀ x ∈ vs, x ∈ ws)
    (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin vs.length)) G u) :
    ∃ s' : GroupState (MVAlgebra.FreeMVAlgebra (Fin ws.length)) G u,
      s'.compMVHom
        (MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i)) = s := by
  let ι := MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦ varInFree ws (vs.get i)
  let π := MVAlgebra.FreeMVAlgebra.lift fun j : Fin ws.length ↦ varInFree vs (ws.get j)
  refine ⟨s.compMVHom π, GroupState.ext fun a ↦ ?_⟩
  change s (π (ι a)) = s a
  have hcomp : π.comp ι = MVHom.id _ := by
    apply MVAlgebra.FreeMVAlgebra.ext_hom
    intro i
    have hi_vs : vs.get i ∈ vs := List.get_mem _ _
    have hi_ws : vs.get i ∈ ws := hsub _ hi_vs
    dsimp only [ι, π]
    rw [MVHom.comp_apply, MVAlgebra.FreeMVAlgebra.lift_var, MVHom.id_apply]
    dsimp only [varInFree]
    split_ifs
    rw [MVAlgebra.FreeMVAlgebra.lift_var, List.get_eq_getElem, List.getElem_idxOf]
    split_ifs
    exact congrArg MVAlgebra.FreeMVAlgebra.var (Fin.ext (hnd.idxOf_getElem i.1 i.2))
  have heq : π (ι a) = a := by
    have := congrArg (fun f : MVHom _ _ ↦ f a) hcomp
    simpa only [MVHom.comp_apply, MVHom.id_apply] using this
  rw [heq]

/-- **Soundness of `FP(Ł, Ł)`** for arbitrary `G`-valued states on `FreeMVAlgebra (Fin vs.length)`.
-/
theorem FP.Derivable.evalGroupState_eq_one_of_forall_eq_one {G : Type*} [AddCommGroup G]
    [Lattice G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] {Γ : Set ModalForm}
    {Φ : ModalForm} (h : FP.Derivable Γ Φ) (vs : List ℕ)
    (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin vs.length)) G u)
    (hΓ : ∀ Ψ ∈ Γ, evalGroupState vs s Ψ = MVAlgebra.mvOne) :
    evalGroupState vs s Φ = MVAlgebra.mvOne := by
  induction h with
  | premise hm => exact hΓ _ hm
  | ax hax =>
    cases hax with
    | luk hluk =>
      exact LukasiewiczLogic.IsTheorem.eval_eq_one (.ax hluk) (fun φ ↦ s (freeOfEvent vs φ))
    | p1 φ =>
      dsimp only [evalGroupState, P]
      rw [MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_neg, MVTerm.eval_var, MVTerm.eval_var,
        freeOfEvent_neg, s.map_mvNeg]
    | p2 φ ψ =>
      dsimp only [evalGroupState, P]
      rw [MVTerm.eval_imp, MVTerm.eval_imp, MVTerm.eval_var, MVTerm.eval_var, MVTerm.eval_var,
        MVTerm.imp_def, freeOfEvent_add, freeOfEvent_neg, ← MVAlgebra.mvImp_def,
        ← MVAlgebra.mvLe_iff_mvImp_eq_one, mvLe_icc_iff]
      exact s.map_mvImp_le (freeOfEvent vs φ) (freeOfEvent vs ψ)
    | p3 φ ψ =>
      dsimp only [evalGroupState, P]
      rw [MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_var, MVTerm.eval_imp, MVTerm.eval_imp,
        MVTerm.eval_var, MVTerm.eval_var, MVTerm.eval_var, freeOfEvent_add, freeOfEvent_mul]
      exact s.map_mvAdd_eq_imp_imp (freeOfEvent vs φ) (freeOfEvent vs ψ)
  | nec hthm =>
    dsimp only [evalGroupState, P]
    rw [MVTerm.eval_var, freeOfEvent_eq_one_of_isTheorem hthm, s.map_mvOne]
  | mp _ _ i1 i2 =>
    dsimp only [evalGroupState] at i1 i2 ⊢
    rw [MVTerm.eval_imp, i1, MVAlgebra.one_mvImp] at i2
    exact i2

/-- **Soundness of theorems of `FP(Ł, Ł)`** with respect to `GroupState`. -/
theorem FP.Provable.evalGroupState_eq_one {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] {Φ : ModalForm} (h : FP.Provable Φ)
    (vs : List ℕ) (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin vs.length)) G u) :
    evalGroupState vs s Φ = MVAlgebra.mvOne :=
  h.evalGroupState_eq_one_of_forall_eq_one vs s fun _ hm ↦ False.elim hm

/-- Equivalence between `∀ s` on `sortedVars (modalVars Φ ∪ modalVars Ψ)` and on any
`ws` containing `modalVars Φ ∪ modalVars Ψ`. -/
theorem forall_evalGroupState_pair_iff_subset {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (Φ Ψ : ModalForm) {ws : List ℕ}
    (hws : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ ws) :
    (∀ s : GroupState
        (MVAlgebra.FreeMVAlgebra (Fin (sortedVars (modalVars Φ ∪ modalVars Ψ)).length)) G u,
      evalGroupState (sortedVars (modalVars Φ ∪ modalVars Ψ)) s Φ = MVAlgebra.mvOne →
        evalGroupState (sortedVars (modalVars Φ ∪ modalVars Ψ)) s Ψ = MVAlgebra.mvOne) ↔
    (∀ s : GroupState (MVAlgebra.FreeMVAlgebra (Fin ws.length)) G u,
      evalGroupState ws s Φ = MVAlgebra.mvOne → evalGroupState ws s Ψ = MVAlgebra.mvOne) := by
  let vs := sortedVars (modalVars Φ ∪ modalVars Ψ)
  have hsub : ∀ x ∈ vs, x ∈ ws := fun x hx ↦ hws x (mem_sortedVars.mp hx)
  have hΦ : ∀ x ∈ modalVars Φ, x ∈ vs := fun x hx ↦
    mem_sortedVars.mpr (Finset.mem_union_left _ hx)
  have hΨ : ∀ x ∈ modalVars Ψ, x ∈ vs := fun x hx ↦
    mem_sortedVars.mpr (Finset.mem_union_right _ hx)
  constructor
  · intro h s hsΦ
    let s' := s.compMVHom (MVAlgebra.FreeMVAlgebra.lift fun i : Fin vs.length ↦
      varInFree ws (vs.get i))
    have eΦ := evalGroupState_comp_lift hsub Φ hΦ s
    have eΨ := evalGroupState_comp_lift hsub Ψ hΨ s
    rw [← eΨ]
    exact h s' (eΦ.trans hsΦ)
  · intro h s hsΦ
    obtain ⟨s', hs'⟩ := exists_groupState_extend_of_subset
      (sortedVars_nodup (modalVars Φ ∪ modalVars Ψ)) hsub s
    have eΦ := evalGroupState_comp_lift hsub Φ hΦ s'
    have eΨ := evalGroupState_comp_lift hsub Ψ hΨ s'
    rw [hs'] at eΦ eΨ
    exact eΨ.trans (h s' (eΦ.symm.trans hsΦ))

end ModalSemantics

end Papers.arxiv_2303_06963
