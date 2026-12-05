module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradeep K. Rai, "Bogomolov multiplier of
   Lie algebras", arXiv:2301.01963, https://arxiv.org/abs/2301.01963, DOI:
   https://doi.org/10.1016/j.laa.2023.04.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01963.HopfFormula

/-!
# Isoclinism Invariance of the Bogomolov Multiplier (`arXiv:2301.01963`, Theorem `\ref{thm2}`)

This module formalizes the isoclinism invariance results from Sections 1 and 3 of Pradeep K. Rai,
*Bogomolov multiplier of Lie Algebras* (`main.tex`):

* **Lemma `\ref{lem1}`** (`Papers.arxiv_2301_01963.isoclinismPullbackCocycle`,
  `Papers.arxiv_2301_01963.isoclinismPullbackCocycle_apply`,
  `Papers.arxiv_2301_01963.isoclinismPullbackCocycle_mem_bogomolov`): given an isoclinism
  `e : Isoclinism Ω L M` and a `2`-cocycle `f` vanishing on commuting pairs in `L`, constructs the
  well-defined pullback `2`-cocycle `c_f` on `M` with `[c_f] ∈ B₀(M)`.
* **Unlabelled Lemma (`main.tex:475-477`)**
  (`Papers.arxiv_2301_01963.bogomolovCohomologyIsoOfIsoclinism`):
  for any isoclinism `e : Isoclinism Ω L M` (without assuming finite dimensionality), `[f] ↦ [c_f]`
  induces an `Ω`-linear isomorphism `B₀(L) ≃ₗ[Ω] B₀(M)`.
* **Theorem `\ref{thm2}`** (`Papers.arxiv_2301_01963.bogomolovMultiplier_iso_of_areIsoclinic`):
  two isoclinic finite-dimensional Lie algebras `L` and `M` over a field `Ω` have isomorphic
  Bogomolov multipliers `B(L) ≃ₗ[Ω] B(M)`.

## Main declarations

* `Papers.arxiv_2301_01963.isoclinismPullbackCocycle`,
  `Papers.arxiv_2301_01963.isoclinismPullbackCocycle_apply`,
  `Papers.arxiv_2301_01963.isoclinismPullbackCocycle_mem_bogomolov`.
* `Papers.arxiv_2301_01963.bogomolovCohomologyIsoOfIsoclinism`,
  `Papers.arxiv_2301_01963.coe_bogomolovCohomologyIsoOfIsoclinism_eq`,
  `Papers.arxiv_2301_01963.coe_bogomolovCohomologyIsoOfIsoclinism_mk`,
  `Papers.arxiv_2301_01963.bogomolovCohomologyIsoOfIsoclinism_symm`,
  `Papers.arxiv_2301_01963.bogomolovMultiplier_iso_of_areIsoclinic`.

## Source correspondence

* `main.tex`:
  Lemma `\ref{lem1}` (lines 451–473), unlabelled `Lemma` `\eta` (lines 475–487), Theorem
  `\ref{thm2}` (lines 222–224, 448–492).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem `\ref{thm9}` and
Theorem `\ref{thm0}`).
-/

public section

namespace Papers.arxiv_2301_01963

open LieAlgebra LieModule.Cohomology

/-! ### Isoclinism Invariance (`\ref{lem1}`, `eta` Lemma, `\ref{thm2}`) -/

section IsoclinismInvariance

variable {Ω L M : Type*} [Field Ω] [LieRing L] [LieAlgebra Ω L] [LieRing M] [LieAlgebra Ω M]

private noncomputable def bogomolovQuotTwoCocycle
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0) :
    twoCocycle Ω (L ⧸ center Ω L) (TrivialLieModule Ω (L ⧸ center Ω L) Ω) :=
  let eL := TrivialLieModule.equiv Ω L Ω
  let eQ := TrivialLieModule.equiv Ω (L ⧸ center Ω L) Ω
  have hf_right (x : L) : (center Ω L).toSubmodule ≤
      LinearMap.ker (eL.toLinearMap.comp (f.1 x)) := fun z hz ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have hbr : ⁅x, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule Ω L L z).mp hz x
    have hf0 : f.1 x z = 0 := hf x z hbr
    rw [hf0, map_zero]
  let fRight (x : L) : (L ⧸ center Ω L) →ₗ[Ω] Ω :=
    (center Ω L).toSubmodule.liftQ (eL.toLinearMap.comp (f.1 x)) (hf_right x)
  let fRightMap : L →ₗ[Ω] ((L ⧸ center Ω L) →ₗ[Ω] Ω) :=
    { toFun := fRight
      map_add' := fun x₁ x₂ ↦ Submodule.quot_hom_ext _ _ _ fun y ↦ by
        simp [fRight, map_add]
      map_smul' := fun r x ↦ Submodule.quot_hom_ext _ _ _ fun y ↦ by
        simp [fRight, map_smul] }
  have hf_left : (center Ω L).toSubmodule ≤ LinearMap.ker fRightMap := fun z hz ↦ by
    rw [LinearMap.mem_ker]
    refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
    simp only [fRightMap, LinearMap.coe_mk, AddHom.coe_mk, fRight, Submodule.liftQ_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
    have hbr : ⁅z, y⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule Ω L L z).mp hz y, neg_zero]
    rw [hf z y hbr, map_zero]
  let fBilin : (L ⧸ center Ω L) →ₗ[Ω] (L ⧸ center Ω L) →ₗ[Ω] Ω :=
    (center Ω L).toSubmodule.liftQ fRightMap hf_left
  let cochain : twoCochain Ω (L ⧸ center Ω L) (TrivialLieModule Ω (L ⧸ center Ω L) Ω) :=
    ⟨{ toFun := fun u ↦ eQ.symm.toLinearMap.comp (fBilin u)
       map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
       map_smul' := fun r u ↦ by
         ext v
         simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul,
           LinearMap.smul_apply, smul_eq_mul]
         rw [← smul_eq_mul, map_smul, RingHom.id_apply] },
     fun u ↦ by
       obtain ⟨x, rfl⟩ := (center Ω L).surjective_mkQ u
       apply eQ.injective
       change fBilin ((center Ω L).mkQ x) ((center Ω L).mkQ x) = 0
       change eL (f.1 x x) = 0
       have hxx : f.1 x x = 0 := f.1.2 x
       rw [hxx, map_zero]⟩
  ⟨cochain, by
    rw [mem_twoCocycle_iff_of_trivial]
    intro u v w
    obtain ⟨x, rfl⟩ := (center Ω L).surjective_mkQ u
    obtain ⟨y, rfl⟩ := (center Ω L).surjective_mkQ v
    obtain ⟨z, rfl⟩ := (center Ω L).surjective_mkQ w
    apply eQ.injective
    simp only [map_add]
    have hmem := (mem_twoCocycle_iff_of_trivial Ω L (TrivialLieModule Ω L Ω) _).mp f.2 x y z
    have he := congrArg eL hmem
    rw [map_add] at he
    exact he⟩

private theorem bogomolovQuotTwoCocycle_apply
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0) (x y : L) :
    (TrivialLieModule.equiv Ω (L ⧸ center Ω L) Ω)
        ((bogomolovQuotTwoCocycle f hf).1 ((center Ω L).mkQ x) ((center Ω L).mkQ y)) =
      (TrivialLieModule.equiv Ω L Ω) (f.1 x y) := rfl

/-- The pullback `2`-cocycle `c_f` on `M` constructed from `f` (vanishing on commuting pairs in
`L`) along an isoclinism `e : Isoclinism Ω L M`. -/
noncomputable def isoclinismPullbackCocycle (e : Isoclinism Ω L M)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0) :
    twoCocycle Ω M (TrivialLieModule Ω M Ω) :=
  twoCocycleMap
    ((TrivialLieModule.equiv Ω M Ω).symm.toLinearMap.comp
      (TrivialLieModule.equiv Ω (L ⧸ center Ω L) Ω).toLinearMap)
    (e.toQuotEquiv.symm.toLieHom.comp (center Ω M).mkQ)
    (bogomolovQuotTwoCocycle f hf)

/-- Well-definedness of `isoclinismPullbackCocycle`: for any `m₁, m₂ ∈ M` and any lifts
`l₁, l₂ ∈ L` with `e.toQuotEquiv.symm (mᵢ + Z(M)) = lᵢ + Z(L)`, `c_f(m₁, m₂) = f(l₁, l₂)`. -/
theorem isoclinismPullbackCocycle_apply (e : Isoclinism Ω L M)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0)
    {m₁ m₂ : M} {l₁ l₂ : L}
    (h₁ : e.toQuotEquiv.symm ((center Ω M).mkQ m₁) = (center Ω L).mkQ l₁)
    (h₂ : e.toQuotEquiv.symm ((center Ω M).mkQ m₂) = (center Ω L).mkQ l₂) :
    (TrivialLieModule.equiv Ω M Ω) ((isoclinismPullbackCocycle e f hf).1 m₁ m₂) =
      (TrivialLieModule.equiv Ω L Ω) (f.1 l₁ l₂) := by
  simp only [isoclinismPullbackCocycle, coe_twoCocycleMap, twoCochainMap_apply_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LieHom.comp_apply, LieEquiv.coe_toLieHom, h₁, h₂, bogomolovQuotTwoCocycle_apply]

/-- The cohomology class `[isoclinismPullbackCocycle e f hf]` belongs to `B₀(M)`. -/
theorem isoclinismPullbackCocycle_mem_bogomolov (e : Isoclinism Ω L M)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0) :
    secondCohomologyMk Ω M (TrivialLieModule Ω M Ω) (isoclinismPullbackCocycle e f hf) ∈
      bogomolovCohomology Ω M := by
  rw [mem_bogomolovCohomology_mk_iff]
  intro m₁ m₂ hm
  obtain ⟨l₁, hl₁⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₁))
  obtain ⟨l₂, hl₂⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₂))
  have hcomm := e.comm_bracket ((center Ω L).mkQ l₁) ((center Ω L).mkQ l₂)
  have hql₁ : e.toQuotEquiv ((center Ω L).mkQ l₁) = (center Ω M).mkQ m₁ := by
    rw [hl₁, e.toQuotEquiv.apply_symm_apply]
  have hql₂ : e.toQuotEquiv ((center Ω L).mkQ l₂) = (center Ω M).mkQ m₂ := by
    rw [hl₂, e.toQuotEquiv.apply_symm_apply]
  rw [hql₁, hql₂, centralQuotientBracket_mk, centralQuotientBracket_mk] at hcomm
  have hder0 : (⟨⁅m₁, m₂⁆, bracket_mem_derivedSeries_one Ω M m₁ m₂⟩ : derivedSeries Ω M 1) = 0 :=
    Subtype.ext hm
  rw [hder0, map_eq_zero_iff e.toDerivedEquiv e.toDerivedEquiv.injective] at hcomm
  have hl_br : ⁅l₁, l₂⁆ = 0 := congrArg Subtype.val hcomm
  apply (TrivialLieModule.equiv Ω M Ω).injective
  rw [map_zero, isoclinismPullbackCocycle_apply e f hf hl₁.symm hl₂.symm, hf l₁ l₂ hl_br,
    map_zero]

private theorem isoclinismPullbackCocycle_coboundary (e : Isoclinism Ω L M)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0)
    (hcob : ∃ g : oneCochain Ω L (TrivialLieModule Ω L Ω),
      d₁₂Cocycle Ω L (TrivialLieModule Ω L Ω) g = f) :
    ∃ gM : oneCochain Ω M (TrivialLieModule Ω M Ω),
      d₁₂Cocycle Ω M (TrivialLieModule Ω M Ω) gM = isoclinismPullbackCocycle e f hf := by
  obtain ⟨g, hg⟩ := hcob
  let eL := TrivialLieModule.equiv Ω L Ω
  let eM := TrivialLieModule.equiv Ω M Ω
  let W : Submodule Ω M := (derivedSeries Ω M 1).toSubmodule
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let hW : W →ₗ[Ω] Ω :=
    { toFun := fun w ↦ eL (g (e.toDerivedEquiv.symm w).1)
      map_add' := fun w₁ w₂ ↦ by
        change eL (g (e.toDerivedEquiv.symm (w₁ + w₂)).1) = _
        rw [map_add, LieSubmodule.coe_add, map_add, map_add]
      map_smul' := fun r w ↦ by
        change eL (g (e.toDerivedEquiv.symm (r • w)).1) = _
        rw [map_smul, LieSubmodule.coe_smul, map_smul, map_smul, RingHom.id_apply] }
  let gM : oneCochain Ω M (TrivialLieModule Ω M Ω) :=
    eM.symm.toLinearMap.comp (hW.comp (W.projectionOnto C hC))
  refine ⟨gM, Subtype.ext <| Subtype.ext <| LinearMap.ext fun m₁ ↦ LinearMap.ext fun m₂ ↦ ?_⟩
  simp only [twoCochain_val_apply]
  rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial]
  apply eM.injective
  obtain ⟨l₁, hl₁⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₁))
  obtain ⟨l₂, hl₂⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₂))
  rw [isoclinismPullbackCocycle_apply e f hf hl₁.symm hl₂.symm]
  have hm_mem : ⁅m₁, m₂⁆ ∈ W := bracket_mem_derivedSeries_one Ω M m₁ m₂
  have hproj : W.projectionOnto C hC ⁅m₁, m₂⁆ = ⟨⁅m₁, m₂⁆, hm_mem⟩ :=
    Submodule.projectionOnto_apply_left hC ⟨⁅m₁, m₂⁆, hm_mem⟩
  rw [map_neg]
  change -eM (eM.symm (hW (W.projectionOnto C hC ⁅m₁, m₂⁆))) = eL (f.1 l₁ l₂)
  rw [hproj, LinearEquiv.apply_symm_apply]
  have hcomm := e.comm_bracket ((center Ω L).mkQ l₁) ((center Ω L).mkQ l₂)
  have hql₁ : e.toQuotEquiv ((center Ω L).mkQ l₁) = (center Ω M).mkQ m₁ := by
    rw [hl₁, e.toQuotEquiv.apply_symm_apply]
  have hql₂ : e.toQuotEquiv ((center Ω L).mkQ l₂) = (center Ω M).mkQ m₂ := by
    rw [hl₂, e.toQuotEquiv.apply_symm_apply]
  rw [hql₁, hql₂, centralQuotientBracket_mk, centralQuotientBracket_mk] at hcomm
  have hder : e.toDerivedEquiv.symm ⟨⁅m₁, m₂⁆, hm_mem⟩ =
      ⟨⁅l₁, l₂⁆, bracket_mem_derivedSeries_one Ω L l₁ l₂⟩ := by
    apply e.toDerivedEquiv.injective
    change e.toDerivedEquiv (e.toDerivedEquiv.symm ⟨⁅m₁, m₂⁆, hm_mem⟩) =
      e.toDerivedEquiv ⟨⁅l₁, l₂⁆, bracket_mem_derivedSeries_one Ω L l₁ l₂⟩
    rw [e.toDerivedEquiv.apply_symm_apply]
    exact hcomm.symm
  have hf_ev := congrArg (fun d : twoCocycle Ω L (TrivialLieModule Ω L Ω) ↦ eL (d.1 l₁ l₂)) hg
  rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, map_neg] at hf_ev
  change -eL (g ⁅l₁, l₂⁆) = eL (f.1 l₁ l₂) at hf_ev
  change -eL (g (e.toDerivedEquiv.symm ⟨⁅m₁, m₂⁆, hm_mem⟩).1) = eL (f.1 l₁ l₂)
  rw [hder, hf_ev]

private noncomputable def isoclinismBogomolovFun (e : Isoclinism Ω L M)
    (q : bogomolovCohomology Ω L) : bogomolovCohomology Ω M :=
  let h := (mem_bogomolovCohomology_iff_exists q.1).mp q.2
  ⟨secondCohomologyMk Ω M (TrivialLieModule Ω M Ω)
      (isoclinismPullbackCocycle e h.choose h.choose_spec.2),
    isoclinismPullbackCocycle_mem_bogomolov e h.choose h.choose_spec.2⟩

private theorem isoclinismBogomolovFun_eq (e : Isoclinism Ω L M) (q : bogomolovCohomology Ω L)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0)
    (hfq : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) f = q.1) :
    (isoclinismBogomolovFun e q : secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω) (isoclinismPullbackCocycle e f hf) := by
  let h := (mem_bogomolovCohomology_iff_exists q.1).mp q.2
  let f₀ := h.choose
  have hf₀_q : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) f₀ = q.1 := h.choose_spec.1
  have hf₀_van : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f₀.1 x₁ x₂ = 0 := h.choose_spec.2
  have hdiff_q : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) (f₀ - f) = 0 := by
    rw [map_sub, hf₀_q, hfq, sub_self]
  rw [secondCohomologyMk_eq_zero_iff] at hdiff_q
  have hdiff_van : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → (f₀ - f).1 x₁ x₂ = 0 := fun x₁ x₂ hbr ↦ by
    change f₀.1 x₁ x₂ - f.1 x₁ x₂ = 0
    rw [hf₀_van x₁ x₂ hbr, hf x₁ x₂ hbr, sub_zero]
  obtain ⟨gM, hgM⟩ := isoclinismPullbackCocycle_coboundary e (f₀ - f) hdiff_van hdiff_q
  change secondCohomologyMk Ω M (TrivialLieModule Ω M Ω)
      (isoclinismPullbackCocycle e f₀ hf₀_van) = _
  rw [secondCohomologyMk_eq_iff]
  refine ⟨gM, ?_⟩
  rw [hgM]
  refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun m₁ ↦ LinearMap.ext fun m₂ ↦ ?_
  apply (TrivialLieModule.equiv Ω M Ω).injective
  obtain ⟨l₁, hl₁⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₁))
  obtain ⟨l₂, hl₂⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₂))
  change (TrivialLieModule.equiv Ω M Ω)
      ((isoclinismPullbackCocycle e f₀ hf₀_van).1 m₁ m₂ -
        (isoclinismPullbackCocycle e f hf).1 m₁ m₂) =
    (TrivialLieModule.equiv Ω M Ω) ((isoclinismPullbackCocycle e (f₀ - f) hdiff_van).1 m₁ m₂)
  rw [map_sub, isoclinismPullbackCocycle_apply e f₀ hf₀_van hl₁.symm hl₂.symm,
    isoclinismPullbackCocycle_apply e f hf hl₁.symm hl₂.symm,
    isoclinismPullbackCocycle_apply e (f₀ - f) hdiff_van hl₁.symm hl₂.symm]
  simp [map_sub]

private theorem isoclinismPullbackCocycle_add (e : Isoclinism Ω L M)
    (f₁ f₂ : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf₁ : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f₁.1 x₁ x₂ = 0)
    (hf₂ : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f₂.1 x₁ x₂ = 0)
    (hf₁₂ : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → (f₁ + f₂).1 x₁ x₂ = 0) :
    isoclinismPullbackCocycle e (f₁ + f₂) hf₁₂ =
      isoclinismPullbackCocycle e f₁ hf₁ + isoclinismPullbackCocycle e f₂ hf₂ := by
  refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun m₁ ↦ LinearMap.ext fun m₂ ↦ ?_
  apply (TrivialLieModule.equiv Ω M Ω).injective
  obtain ⟨l₁, hl₁⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₁))
  obtain ⟨l₂, hl₂⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₂))
  change (TrivialLieModule.equiv Ω M Ω) ((isoclinismPullbackCocycle e (f₁ + f₂) hf₁₂).1 m₁ m₂) =
    (TrivialLieModule.equiv Ω M Ω)
      ((isoclinismPullbackCocycle e f₁ hf₁).1 m₁ m₂ +
        (isoclinismPullbackCocycle e f₂ hf₂).1 m₁ m₂)
  rw [map_add, isoclinismPullbackCocycle_apply e (f₁ + f₂) hf₁₂ hl₁.symm hl₂.symm,
    isoclinismPullbackCocycle_apply e f₁ hf₁ hl₁.symm hl₂.symm,
    isoclinismPullbackCocycle_apply e f₂ hf₂ hl₁.symm hl₂.symm]
  simp [map_add]

private theorem isoclinismPullbackCocycle_smul (e : Isoclinism Ω L M) (r : Ω)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0)
    (hrf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → (r • f).1 x₁ x₂ = 0) :
    isoclinismPullbackCocycle e (r • f) hrf = r • isoclinismPullbackCocycle e f hf := by
  refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun m₁ ↦ LinearMap.ext fun m₂ ↦ ?_
  apply (TrivialLieModule.equiv Ω M Ω).injective
  obtain ⟨l₁, hl₁⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₁))
  obtain ⟨l₂, hl₂⟩ := (center Ω L).surjective_mkQ (e.toQuotEquiv.symm ((center Ω M).mkQ m₂))
  change (TrivialLieModule.equiv Ω M Ω) ((isoclinismPullbackCocycle e (r • f) hrf).1 m₁ m₂) =
    (TrivialLieModule.equiv Ω M Ω) (r • (isoclinismPullbackCocycle e f hf).1 m₁ m₂)
  rw [map_smul, isoclinismPullbackCocycle_apply e (r • f) hrf hl₁.symm hl₂.symm,
    isoclinismPullbackCocycle_apply e f hf hl₁.symm hl₂.symm]
  simp [map_smul]

private theorem isoclinismBogomolovFun_add (e : Isoclinism Ω L M)
    (q₁ q₂ : bogomolovCohomology Ω L) :
    isoclinismBogomolovFun e (q₁ + q₂) =
       isoclinismBogomolovFun e q₁ + isoclinismBogomolovFun e q₂ := by
  apply Subtype.ext
  let h₁ := (mem_bogomolovCohomology_iff_exists q₁.1).mp q₁.2
  let h₂ := (mem_bogomolovCohomology_iff_exists q₂.1).mp q₂.2
  let f₁ := h₁.choose
  let f₂ := h₂.choose
  have hf₁₂ : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → (f₁ + f₂).1 x₁ x₂ = 0 := fun x₁ x₂ hbr ↦ by
    change f₁.1 x₁ x₂ + f₂.1 x₁ x₂ = 0
    rw [h₁.choose_spec.2 x₁ x₂ hbr, h₂.choose_spec.2 x₁ x₂ hbr, add_zero]
  have hq₁₂ : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) (f₁ + f₂) = (q₁ + q₂).1 := by
    rw [map_add, h₁.choose_spec.1, h₂.choose_spec.1]; rfl
  rw [isoclinismBogomolovFun_eq e (q₁ + q₂) (f₁ + f₂) hf₁₂ hq₁₂]
  have hq₁ : (isoclinismBogomolovFun e q₁ : secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω)
        (isoclinismPullbackCocycle e f₁ h₁.choose_spec.2) := rfl
  have hq₂ : (isoclinismBogomolovFun e q₂ : secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω)
        (isoclinismPullbackCocycle e f₂ h₂.choose_spec.2) := rfl
  change _ = (isoclinismBogomolovFun e q₁).1 + (isoclinismBogomolovFun e q₂).1
  rw [hq₁, hq₂, ← map_add,
    isoclinismPullbackCocycle_add e f₁ f₂ h₁.choose_spec.2 h₂.choose_spec.2 hf₁₂]

private theorem isoclinismBogomolovFun_smul (e : Isoclinism Ω L M) (r : Ω)
    (q : bogomolovCohomology Ω L) :
    isoclinismBogomolovFun e (r • q) = r • isoclinismBogomolovFun e q := by
  apply Subtype.ext
  let h := (mem_bogomolovCohomology_iff_exists q.1).mp q.2
  let f := h.choose
  have hrf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → (r • f).1 x₁ x₂ = 0 := fun x₁ x₂ hbr ↦ by
    change r • f.1 x₁ x₂ = 0
    rw [h.choose_spec.2 x₁ x₂ hbr, smul_zero]
  have hqr : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) (r • f) = (r • q).1 := by
    rw [map_smul, h.choose_spec.1]; rfl
  rw [isoclinismBogomolovFun_eq e (r • q) (r • f) hrf hqr]
  have hq0 : (isoclinismBogomolovFun e q : secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω)
        (isoclinismPullbackCocycle e f h.choose_spec.2) := rfl
  change _ = r • (isoclinismBogomolovFun e q).1
  rw [hq0, ← map_smul, isoclinismPullbackCocycle_smul e r f h.choose_spec.2 hrf]

private noncomputable def isoclinismBogomolovMap (e : Isoclinism Ω L M) :
    bogomolovCohomology Ω L →ₗ[Ω] bogomolovCohomology Ω M where
  toFun := isoclinismBogomolovFun e
  map_add' := isoclinismBogomolovFun_add e
  map_smul' := isoclinismBogomolovFun_smul e

private theorem isoclinismBogomolovMap_comp_symm (e : Isoclinism Ω L M) :
    (isoclinismBogomolovMap e.symm).comp (isoclinismBogomolovMap e) = LinearMap.id := by
  ext q
  let hq := (mem_bogomolovCohomology_iff_exists q.1).mp q.2
  let f := hq.choose
  have hf_van := hq.choose_spec.2
  let c_f := isoclinismPullbackCocycle e f hf_van
  have hc_mem := isoclinismPullbackCocycle_mem_bogomolov e f hf_van
  have hc_van : ∀ m₁ m₂ : M, ⁅m₁, m₂⁆ = 0 → c_f.1 m₁ m₂ = 0 :=
    (mem_bogomolovCohomology_mk_iff c_f).mp hc_mem
  let qM := isoclinismBogomolovMap e q
  let hqM := (mem_bogomolovCohomology_iff_exists qM.1).mp qM.2
  let g := hqM.choose
  have hg_van := hqM.choose_spec.2
  have hqM_eq : (qM : secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω) c_f :=
    isoclinismBogomolovFun_eq e q f hf_van hq.choose_spec.1
  have hdiff_q : secondCohomologyMk Ω M (TrivialLieModule Ω M Ω) (g - c_f) = 0 := by
    rw [map_sub, hqM.choose_spec.1, hqM_eq, sub_self]
  rw [secondCohomologyMk_eq_zero_iff] at hdiff_q
  have hdiff_van : ∀ m₁ m₂ : M, ⁅m₁, m₂⁆ = 0 → (g - c_f).1 m₁ m₂ = 0 := fun m₁ m₂ hbr ↦ by
    change g.1 m₁ m₂ - c_f.1 m₁ m₂ = 0
    rw [hg_van m₁ m₂ hbr, hc_van m₁ m₂ hbr, sub_zero]
  obtain ⟨sL, hsL⟩ := isoclinismPullbackCocycle_coboundary e.symm (g - c_f) hdiff_van hdiff_q
  have hback : isoclinismPullbackCocycle e.symm c_f hc_van = f := by
    refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun l₁ ↦ LinearMap.ext fun l₂ ↦ ?_
    apply (TrivialLieModule.equiv Ω L Ω).injective
    obtain ⟨m₁, hm₁⟩ := (center Ω M).surjective_mkQ (e.toQuotEquiv ((center Ω L).mkQ l₁))
    obtain ⟨m₂, hm₂⟩ := (center Ω M).surjective_mkQ (e.toQuotEquiv ((center Ω L).mkQ l₂))
    have hm₁' : e.symm.toQuotEquiv.symm ((center Ω L).mkQ l₁) = (center Ω M).mkQ m₁ := by
      simp [hm₁]
    have hm₂' : e.symm.toQuotEquiv.symm ((center Ω L).mkQ l₂) = (center Ω M).mkQ m₂ := by
      simp [hm₂]
    have hl₁' : e.toQuotEquiv.symm ((center Ω M).mkQ m₁) = (center Ω L).mkQ l₁ := by
      rw [hm₁, e.toQuotEquiv.symm_apply_apply]
    have hl₂' : e.toQuotEquiv.symm ((center Ω M).mkQ m₂) = (center Ω L).mkQ l₂ := by
      rw [hm₂, e.toQuotEquiv.symm_apply_apply]
    change (TrivialLieModule.equiv Ω L Ω)
        ((isoclinismPullbackCocycle e.symm c_f hc_van).1 l₁ l₂) =
      (TrivialLieModule.equiv Ω L Ω) (f.1 l₁ l₂)
    rw [isoclinismPullbackCocycle_apply e.symm c_f hc_van hm₁' hm₂',
      isoclinismPullbackCocycle_apply e f hf_van hl₁' hl₂']
  have hfq : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) f = q.1 := hq.choose_spec.1
  change (isoclinismBogomolovFun e.symm qM : secondCohomology Ω L (TrivialLieModule Ω L Ω)) = q.1
  rw [isoclinismBogomolovFun_eq e.symm qM g hg_van hqM.choose_spec.1, ← hfq, ← hback,
    secondCohomologyMk_eq_iff]
  refine ⟨sL, ?_⟩
  rw [hsL]
  refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun l₁ ↦ LinearMap.ext fun l₂ ↦ ?_
  apply (TrivialLieModule.equiv Ω L Ω).injective
  obtain ⟨m₁, hm₁⟩ := (center Ω M).surjective_mkQ (e.toQuotEquiv ((center Ω L).mkQ l₁))
  obtain ⟨m₂, hm₂⟩ := (center Ω M).surjective_mkQ (e.toQuotEquiv ((center Ω L).mkQ l₂))
  have hm₁' : e.symm.toQuotEquiv.symm ((center Ω L).mkQ l₁) = (center Ω M).mkQ m₁ := by
    simp [hm₁]
  have hm₂' : e.symm.toQuotEquiv.symm ((center Ω L).mkQ l₂) = (center Ω M).mkQ m₂ := by
    simp [hm₂]
  change (TrivialLieModule.equiv Ω L Ω)
      ((isoclinismPullbackCocycle e.symm g hg_van).1 l₁ l₂ -
        (isoclinismPullbackCocycle e.symm c_f hc_van).1 l₁ l₂) =
    (TrivialLieModule.equiv Ω L Ω)
      ((isoclinismPullbackCocycle e.symm (g - c_f) hdiff_van).1 l₁ l₂)
  rw [map_sub, isoclinismPullbackCocycle_apply e.symm g hg_van hm₁' hm₂',
    isoclinismPullbackCocycle_apply e.symm c_f hc_van hm₁' hm₂',
    isoclinismPullbackCocycle_apply e.symm (g - c_f) hdiff_van hm₁' hm₂']
  simp [map_sub]

/-- For any isoclinism `e : Isoclinism Ω L M` (without assuming finite dimensionality), the
assignment `[f] ↦ [c_f]` induces an `Ω`-linear isomorphism `B₀(L) ≃ₗ[Ω] B₀(M)`. -/
noncomputable def bogomolovCohomologyIsoOfIsoclinism (e : Isoclinism Ω L M) :
    bogomolovCohomology Ω L ≃ₗ[Ω] bogomolovCohomology Ω M :=
  LinearEquiv.ofLinearMap (isoclinismBogomolovMap e) (isoclinismBogomolovMap e.symm)
    (by simpa using isoclinismBogomolovMap_comp_symm e.symm) (isoclinismBogomolovMap_comp_symm e)

/-- Explicit evaluation of `bogomolovCohomologyIsoOfIsoclinism e` on any cocycle representative
`f` of `q ∈ bogomolovCohomology Ω L`: `η([f]) = [isoclinismPullbackCocycle e f hf]`. -/
theorem coe_bogomolovCohomologyIsoOfIsoclinism_eq (e : Isoclinism Ω L M)
    (q : bogomolovCohomology Ω L)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0)
    (hfq : secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) f = q.1) :
    (bogomolovCohomologyIsoOfIsoclinism e q : secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω) (isoclinismPullbackCocycle e f hf) :=
  isoclinismBogomolovFun_eq e q f hf hfq

/-- `bogomolovCohomologyIsoOfIsoclinism e` acts on `[f] ∈ B₀(L)` via `η([f]) = [c_f]`. -/
@[simp, grind =]
theorem coe_bogomolovCohomologyIsoOfIsoclinism_mk (e : Isoclinism Ω L M)
    (f : twoCocycle Ω L (TrivialLieModule Ω L Ω))
    (hf : ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → f.1 x₁ x₂ = 0) :
    (bogomolovCohomologyIsoOfIsoclinism e
        ⟨secondCohomologyMk Ω L (TrivialLieModule Ω L Ω) f,
          (mem_bogomolovCohomology_mk_iff f).mpr hf⟩ :
        secondCohomology Ω M (TrivialLieModule Ω M Ω)) =
      secondCohomologyMk Ω M (TrivialLieModule Ω M Ω) (isoclinismPullbackCocycle e f hf) :=
  isoclinismBogomolovFun_eq e _ f hf rfl

@[simp]
theorem bogomolovCohomologyIsoOfIsoclinism_symm (e : Isoclinism Ω L M) :
    (bogomolovCohomologyIsoOfIsoclinism e).symm = bogomolovCohomologyIsoOfIsoclinism e.symm := by
  ext q
  rfl

/-- Two isoclinic finite-dimensional Lie algebras `L` and `M` over a field `Ω` have isomorphic
Bogomolov multipliers `B(L) ≃ₗ[Ω] B(M)`. -/
theorem bogomolovMultiplier_iso_of_areIsoclinic [FiniteDimensional Ω L] [FiniteDimensional Ω M]
    (h : AreIsoclinic Ω L M) :
    Nonempty (ExteriorSquare.BogomolovMultiplier Ω L ≃ₗ[Ω]
      ExteriorSquare.BogomolovMultiplier Ω M) :=
  h.elim fun e ↦
    ⟨bogomolovMultiplierEquivBogomolovCohomology.trans
      ((bogomolovCohomologyIsoOfIsoclinism e).trans
        bogomolovMultiplierEquivBogomolovCohomology.symm)⟩

end IsoclinismInvariance

end Papers.arxiv_2301_01963
