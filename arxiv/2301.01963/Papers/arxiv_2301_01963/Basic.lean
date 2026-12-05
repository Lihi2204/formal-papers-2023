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

public import PaperLib.Algebra.Lie.SchurMultiplier.ExteriorSquare
public import PaperLib.Algebra.Lie.SchurMultiplier.FiveTerm
public import PaperLib.Algebra.Lie.SchurMultiplier.FreeClassTwo
public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg
public import PaperLib.Algebra.Lie.SchurMultiplier.HopfFormula
public import PaperLib.Algebra.Lie.SchurMultiplier.Isoclinism

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Foundations for *Bogomolov Multiplier of Lie Algebras* (`arXiv:2301.01963`)

This module establishes the paper-level definitions and structural bridges for Pradeep K. Rai,
*Bogomolov multiplier of Lie Algebras* (`main.tex`):

1. **Cohomological Bogomolov multiplier `B₀(L)`**
   (`Papers.arxiv_2301_01963.bogomolovCohomology`,
   `Papers.arxiv_2301_01963.mem_bogomolovCohomology_mk_iff`):
   defines `B₀(L) = { [f] ∈ H²(L, Ω) | ∀ x₁ x₂, ⁅x₁, x₂⁆ = 0 → f x₁ x₂ = 0 }` as a submodule of
   `secondCohomology Ω L (TrivialLieModule Ω L Ω)`, proves cocycle-representative independence,
   isomorphism invariance (`Papers.arxiv_2301_01963.bogomolovCohomologyCongr` and its
   `_mk`/`_symm`/`_refl`/`_trans` evaluation API), and central-ideal inflation
   (`Papers.arxiv_2301_01963.bogomolovInf`).
2. **Duality with the homological Bogomolov multiplier `B(L)`**
   (`Papers.arxiv_2301_01963.bogomolovCohomologyEquivDualBogomolovMultiplier`,
   `Papers.arxiv_2301_01963.bogomolovCohomologyEquivBogomolovMultiplier`):
   identifies `B₀(L)` unconditionally with `Module.Dual Ω (ExteriorSquare.BogomolovMultiplier Ω L)`
   for every `Ω`-Lie algebra `L`, and with `ExteriorSquare.BogomolovMultiplier Ω L` when `L` is
   finite-dimensional.
3. **Vanishing-on-`T` Lie homomorphisms `Hom_T(H, A)` and generalized Heisenberg Lie algebras**
   (`Papers.arxiv_2301_01963.homVanishingOn`,
   `Papers.arxiv_2301_01963.homVanishingOnEquivDualQuot`,
   `Papers.arxiv_2301_01963.IsGeneralizedHeisenberg`,
   `Papers.arxiv_2301_01963.freeClassTwo_isGeneralizedHeisenberg`):
   models `Hom_T(H, A)` for `T ≤ L` and `H : LieIdeal R L`, dualizes it for abelian `H`, defines
   `IsGeneralizedHeisenberg K L n` with `FiniteDimensional K (derivedSeries K L 1)` guarding
   `Module.finrank`, and characterizes `FreeClassTwo Ω (Fin d)` as the freest generalized
   Heisenberg Lie algebra `L_d`.

## Main declarations

* `Papers.arxiv_2301_01963.bogomolovCohomology`,
  `Papers.arxiv_2301_01963.mem_bogomolovCohomology_mk_iff`,
  `Papers.arxiv_2301_01963.subsingleton_bogomolovCohomology_iff`.
* `Papers.arxiv_2301_01963.bogomolovCohomologyEquivDualBogomolovMultiplier`,
  `Papers.arxiv_2301_01963.bogomolovCohomologyEquivBogomolovMultiplier`.
* `Papers.arxiv_2301_01963.bogomolovCohomologyCongr`,
  `Papers.arxiv_2301_01963.coe_bogomolovCohomologyCongr_mk`,
  `Papers.arxiv_2301_01963.bogomolovCohomologyCongr_symm`,
  `Papers.arxiv_2301_01963.bogomolovInf`.
* `Papers.arxiv_2301_01963.homVanishingOn`,
  `Papers.arxiv_2301_01963.homVanishingOnEquivDualQuot`.
* `Papers.arxiv_2301_01963.IsGeneralizedHeisenberg`,
  `Papers.arxiv_2301_01963.isGeneralizedHeisenberg_iff`,
  `Papers.arxiv_2301_01963.IsGeneralizedHeisenberg.congr`,
  `Papers.arxiv_2301_01963.freeClassTwo_isGeneralizedHeisenberg`.

## Source correspondence

* `main.tex`:
  Section 1 definition of `B_0(L)` (lines 171–174), Section 2 definitions of `Hom_T` and `\inff`
  (lines 235–267), Section 3 definition of generalized Heisenberg Lie algebras and `L_d`
  (lines 365–371).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem `\ref{thm9}` and
Theorem `\ref{thm0}`).
-/

public section

namespace Papers.arxiv_2301_01963

open LieAlgebra LieModule.Cohomology

/-! ### Cohomological Bogomolov Multiplier `B₀(L)` -/

section BogomolovCohomology

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- The cohomological Bogomolov multiplier `B₀(L)` as the `K`-submodule of
`secondCohomology K L (TrivialLieModule K L K)` consisting of classes represented by `2`-cocycles
vanishing on all commuting pairs `⁅x₁, x₂⁆ = 0`. -/
def bogomolovCohomology :
    Submodule K (secondCohomology K L (TrivialLieModule K L K)) where
  carrier :=
    {q | ∃ c : twoCocycle K L (TrivialLieModule K L K),
      secondCohomologyMk K L (TrivialLieModule K L K) c = q ∧
        ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → c.1 x₁ x₂ = 0}
  zero_mem' := ⟨0, map_zero _, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro q₁ q₂ ⟨c₁, rfl, h₁⟩ ⟨c₂, rfl, h₂⟩
    refine ⟨c₁ + c₂, map_add _ _ _, fun x₁ x₂ hbr ↦ ?_⟩
    change c₁.1 x₁ x₂ + c₂.1 x₁ x₂ = 0
    rw [h₁ x₁ x₂ hbr, h₂ x₁ x₂ hbr, add_zero]
  smul_mem' := by
    rintro r q ⟨c, rfl, hc⟩
    refine ⟨r • c, map_smul _ _ _, fun x₁ x₂ hbr ↦ ?_⟩
    change r • c.1 x₁ x₂ = 0
    rw [hc x₁ x₂ hbr, smul_zero]

variable {K L}

/-- Definitional characterization of membership in `bogomolovCohomology K L`. -/
theorem mem_bogomolovCohomology_iff_exists
    (q : secondCohomology K L (TrivialLieModule K L K)) :
    q ∈ bogomolovCohomology K L ↔
      ∃ c : twoCocycle K L (TrivialLieModule K L K),
        secondCohomologyMk K L (TrivialLieModule K L K) c = q ∧
          ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → c.1 x₁ x₂ = 0 :=
  Iff.rfl

/-- Well-definedness of `B₀(L)`: a cohomology class `[c]` lies in `bogomolovCohomology K L` iff
`c` itself vanishes on all commuting pairs `⁅x₁, x₂⁆ = 0`. -/
@[simp, grind =]
theorem mem_bogomolovCohomology_mk_iff
    (c : twoCocycle K L (TrivialLieModule K L K)) :
    secondCohomologyMk K L (TrivialLieModule K L K) c ∈ bogomolovCohomology K L ↔
      ∀ x₁ x₂ : L, ⁅x₁, x₂⁆ = 0 → c.1 x₁ x₂ = 0 := by
  constructor
  · rintro ⟨c', hc', hvan⟩ x₁ x₂ hbr
    have hdiff : ∃ f : oneCochain K L (TrivialLieModule K L K),
        c - c' = d₁₂Cocycle K L (TrivialLieModule K L K) f :=
      secondCohomologyMk_eq_iff.mp hc'.symm
    obtain ⟨f, hf⟩ := hdiff
    have hev := congrArg (fun d : twoCocycle K L (TrivialLieModule K L K) ↦
      d.1 x₁ x₂) hf
    change c.1 x₁ x₂ - c'.1 x₁ x₂ =
      (d₁₂Cocycle K L (TrivialLieModule K L K) f).1 x₁ x₂ at hev
    rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, hbr, map_zero, neg_zero, sub_eq_zero] at hev
    exact hev.trans (hvan x₁ x₂ hbr)
  · intro h
    exact ⟨c, rfl, h⟩

/-- `bogomolovCohomology K L` is subsingleton iff it equals `⊥`. -/
theorem subsingleton_bogomolovCohomology_iff :
    Subsingleton (bogomolovCohomology K L) ↔ bogomolovCohomology K L = ⊥ :=
  Submodule.subsingleton_iff_eq_bot

variable (K L)

private noncomputable def cohomologyToDualSecondHomology :
    secondCohomology K L (TrivialLieModule K L K) ≃ₗ[K] Module.Dual K (SecondHomology K L) :=
  (cohomologyToHomSecondHomologyEquivOfField' K L (TrivialLieModule K L K)).trans
    (TrivialLieModule.equiv K L K).congrRight

private theorem cohomologyToDualSecondHomology_mk_apply
    (c : twoCocycle K L (TrivialLieModule K L K)) (z : SecondHomology K L) :
    cohomologyToDualSecondHomology K L
        (secondCohomologyMk K L (TrivialLieModule K L K) c) z =
      (TrivialLieModule.equiv K L K) (twoCocycleEquivGarlandHom K L _ c z.1) := by
  simp [cohomologyToDualSecondHomology]

private theorem map_bogomolovCohomology_eq_dualAnnihilator :
    (bogomolovCohomology K L).map (cohomologyToDualSecondHomology K L).toLinearMap =
      (ExteriorSquare.commutingHomologySubmodule K L).dualAnnihilator := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro q hq
    obtain ⟨c, rfl, hvan⟩ := (mem_bogomolovCohomology_iff_exists q).mp hq
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator]
    intro z hz
    rw [ExteriorSquare.commutingHomologySubmodule_def] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, y, hxy, hzx⟩ := h
      rw [cohomologyToDualSecondHomology_mk_apply, hzx, twoCocycleEquivGarlandHom_apply_pair]
      exact hvan x y hxy
    | zero => exact map_zero _
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r _ _ ha => rw [map_smul, ha, smul_zero]
  · intro α hα
    obtain ⟨q, rfl⟩ := (cohomologyToDualSecondHomology K L).surjective α
    obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective K L (TrivialLieModule K L K) q
    refine ⟨_, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_bogomolovCohomology_mk_iff]
    intro x₁ x₂ hbr
    let z : SecondHomology K L :=
      ⟨GarlandCover.pair K L ![x₁, x₂], by rw [LieHom.mem_ker, GarlandCover.proj_pair]; exact hbr⟩
    have hz : z ∈ ExteriorSquare.commutingHomologySubmodule K L := by
      rw [ExteriorSquare.commutingHomologySubmodule_def]
      exact Submodule.subset_span ⟨x₁, x₂, hbr, rfl⟩
    have h0 := (Submodule.mem_dualAnnihilator _).mp hα z hz
    rwa [cohomologyToDualSecondHomology_mk_apply, twoCocycleEquivGarlandHom_apply_pair] at h0

/-- Unconditional `K`-linear isomorphism identifying `bogomolovCohomology K L` (`B₀(L)`) with
`Module.Dual K (ExteriorSquare.BogomolovMultiplier K L)` for **every** `K`-Lie algebra `L`
(without finite-dimensionality). -/
noncomputable def bogomolovCohomologyEquivDualBogomolovMultiplier :
    bogomolovCohomology K L ≃ₗ[K] Module.Dual K (ExteriorSquare.BogomolovMultiplier K L) :=
  let e1 : bogomolovCohomology K L ≃ₗ[K]
      ((ExteriorSquare.commutingHomologySubmodule K L).dualAnnihilator :
        Submodule K (Module.Dual K (SecondHomology K L))) :=
    (cohomologyToDualSecondHomology K L).submoduleMap (bogomolovCohomology K L) ≪≫ₗ
      LinearEquiv.ofEq _ _ (map_bogomolovCohomology_eq_dualAnnihilator K L)
  let e2 : (ExteriorSquare.commutingHomologySubmodule K L).dualAnnihilator ≃ₗ[K]
      Module.Dual K (SecondHomology K L ⧸ ExteriorSquare.commutingHomologySubmodule K L) :=
    (Submodule.dualQuotEquivDualAnnihilator (ExteriorSquare.commutingHomologySubmodule K L)).symm
  let e3 : Module.Dual K (SecondHomology K L ⧸ ExteriorSquare.commutingHomologySubmodule K L) ≃ₗ[K]
      Module.Dual K (ExteriorSquare.BogomolovMultiplier K L) :=
    (ExteriorSquare.bogomolovMultiplierEquivSecondHomologyQuot K L).dualMap
  e1.trans (e2.trans e3)

/-- Finite-dimensional `K`-linear isomorphism identifying `bogomolovCohomology K L` (`B₀(L)`)
with `ExteriorSquare.BogomolovMultiplier K L` (`B(L)`). -/
noncomputable def bogomolovCohomologyEquivBogomolovMultiplier [FiniteDimensional K L] :
    bogomolovCohomology K L ≃ₗ[K] ExteriorSquare.BogomolovMultiplier K L :=
  (bogomolovCohomologyEquivDualBogomolovMultiplier K L).trans
    (Module.Free.chooseBasis K (ExteriorSquare.BogomolovMultiplier K L)).toDualEquiv.symm

variable {K L}

/-- Functorial isomorphism on `bogomolovCohomology` induced by a Lie algebra isomorphism
`e : L ≃ₗ⁅K⁆ M`. -/
noncomputable def bogomolovCohomologyCongr {M : Type*} [LieRing M] [LieAlgebra K M]
    (e : L ≃ₗ⁅K⁆ M) :
    bogomolovCohomology K L ≃ₗ[K] bogomolovCohomology K M :=
  let eTriv : TrivialLieModule K L K ≃ₗ[K] TrivialLieModule K M K :=
    (TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K M K).symm
  let eH2 := secondCohomologyEquiv eTriv e.symm
  have hmap : (bogomolovCohomology K L).map eH2.toLinearMap = bogomolovCohomology K M := by
    ext q
    obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective K M (TrivialLieModule K M K) q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨q₀, hq₀, hqe⟩
      obtain ⟨c₀, rfl, hvan⟩ := (mem_bogomolovCohomology_iff_exists q₀).mp hq₀
      rw [← hqe, LinearEquiv.coe_coe,
        show eH2 (secondCohomologyMk K L (TrivialLieModule K L K) c₀) =
          secondCohomologyMk K M (TrivialLieModule K M K)
            (twoCocycleMap eTriv.toLinearMap e.symm.toLieHom c₀) from
          secondCohomologyEquiv_mk eTriv e.symm c₀,
        mem_bogomolovCohomology_mk_iff]
      intro m₁ m₂ hm
      simp only [coe_twoCocycleMap, twoCochainMap_apply_apply, LinearEquiv.coe_coe,
        LieEquiv.coe_toLieHom, eTriv, LinearEquiv.trans_apply]
      have hbr : ⁅e.symm m₁, e.symm m₂⁆ = 0 := by
        rw [← e.symm.map_lie, hm, map_zero]
      have hc0 := hvan (e.symm m₁) (e.symm m₂) hbr
      change (TrivialLieModule.equiv K M K).symm ((TrivialLieModule.equiv K L K) (c₀.1 _ _)) = 0
      change c₀.1 (e.symm m₁) (e.symm m₂) = 0 at hc0
      rw [hc0, map_zero, map_zero]
    · intro hq
      have hvan := (mem_bogomolovCohomology_mk_iff c).mp hq
      let c₀ := twoCocycleMap eTriv.symm.toLinearMap e.toLieHom c
      refine ⟨secondCohomologyMk K L (TrivialLieModule K L K) c₀, ?_, ?_⟩
      · rw [mem_bogomolovCohomology_mk_iff]
        intro l₁ l₂ hl
        simp only [c₀, coe_twoCocycleMap, twoCochainMap_apply_apply, LinearEquiv.coe_coe,
          LieEquiv.coe_toLieHom]
        have hbr : ⁅e l₁, e l₂⁆ = 0 := by rw [← e.map_lie, hl, map_zero]
        have hc := hvan (e l₁) (e l₂) hbr
        change eTriv.symm (c.1 (e l₁) (e l₂)) = 0
        change c.1 (e l₁) (e l₂) = 0 at hc
        rw [hc, map_zero]
      · have hc₀_eq : secondCohomologyMk K L (TrivialLieModule K L K) c₀ =
            eH2.symm (secondCohomologyMk K M (TrivialLieModule K M K) c) := by
          change secondCohomologyMk K L (TrivialLieModule K L K)
              (twoCocycleMap eTriv.symm.toLinearMap e.toLieHom c) =
            (secondCohomologyEquiv eTriv e.symm).symm
              (secondCohomologyMk K M (TrivialLieModule K M K) c)
          rw [secondCohomologyEquiv_symm]
          have he_symm : e.symm.symm = e := rfl
          rw [he_symm]
          exact (secondCohomologyEquiv_mk eTriv.symm e c).symm
        rw [LinearEquiv.coe_coe, hc₀_eq, eH2.apply_symm_apply]
  (eH2.submoduleMap (bogomolovCohomology K L)).trans (LinearEquiv.ofEq _ _ hmap)

@[simp, grind =]
theorem coe_bogomolovCohomologyCongr_apply {M : Type*} [LieRing M] [LieAlgebra K M]
    (e : L ≃ₗ⁅K⁆ M) (q : bogomolovCohomology K L) :
    (bogomolovCohomologyCongr e q : secondCohomology K M (TrivialLieModule K M K)) =
      secondCohomologyEquiv
        ((TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K M K).symm)
        e.symm q.1 := by
  rfl

/-- Evaluation of `bogomolovCohomologyCongr e` on a cocycle representative `[c] ∈ B₀(L)`. -/
theorem coe_bogomolovCohomologyCongr_mk {M : Type*} [LieRing M] [LieAlgebra K M]
    (e : L ≃ₗ⁅K⁆ M) (c : twoCocycle K L (TrivialLieModule K L K))
    (hc : secondCohomologyMk K L (TrivialLieModule K L K) c ∈ bogomolovCohomology K L) :
    (bogomolovCohomologyCongr e ⟨secondCohomologyMk K L (TrivialLieModule K L K) c, hc⟩ :
        secondCohomology K M (TrivialLieModule K M K)) =
      secondCohomologyMk K M (TrivialLieModule K M K)
        (twoCocycleMap
          (((TrivialLieModule.equiv K L K).trans
            (TrivialLieModule.equiv K M K).symm).toLinearMap)
          e.symm.toLieHom c) := by
  rw [coe_bogomolovCohomologyCongr_apply, secondCohomologyEquiv_mk]

@[simp]
theorem bogomolovCohomologyCongr_symm {M : Type*} [LieRing M] [LieAlgebra K M]
    (e : L ≃ₗ⁅K⁆ M) :
    (bogomolovCohomologyCongr e).symm = bogomolovCohomologyCongr e.symm := by
  apply LinearEquiv.ext
  intro q
  apply (bogomolovCohomologyCongr e).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, coe_bogomolovCohomologyCongr_apply,
    coe_bogomolovCohomologyCongr_apply]
  have heTriv :
      ((TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K M K).symm).symm =
        (TrivialLieModule.equiv K M K).trans (TrivialLieModule.equiv K L K).symm := rfl
  have he : e.symm.symm = e := rfl
  rw [← heTriv, ← he, ← secondCohomologyEquiv_symm]
  exact ((secondCohomologyEquiv
    ((TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K M K).symm)
    e.symm).apply_symm_apply q.1).symm

@[simp]
theorem bogomolovCohomologyCongr_refl :
    bogomolovCohomologyCongr (LieEquiv.refl : L ≃ₗ⁅K⁆ L) = LinearEquiv.refl K _ := by
  ext q
  obtain ⟨c, hcq, _⟩ := (mem_bogomolovCohomology_iff_exists q.1).mp q.2
  simp only [LinearEquiv.refl_apply, coe_bogomolovCohomologyCongr_apply]
  rw [← hcq, secondCohomologyEquiv_mk]
  refine congrArg (secondCohomologyMk K L (TrivialLieModule K L K)) (Subtype.ext ?_)
  have heTriv :
      (((TrivialLieModule.equiv K L K).trans
        (TrivialLieModule.equiv K L K).symm).toLinearMap) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp
  have heRefl : (LieEquiv.refl : L ≃ₗ⁅K⁆ L).symm.toLieHom = LieHom.id := rfl
  rw [coe_twoCocycleMap, heTriv, heRefl, twoCochainMap_id, LinearMap.id_apply]

/-- Composition law for `bogomolovCohomologyCongr`. -/
theorem bogomolovCohomologyCongr_trans {M N : Type*}
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    (e₁ : L ≃ₗ⁅K⁆ M) (e₂ : M ≃ₗ⁅K⁆ N) :
    bogomolovCohomologyCongr (e₁.trans e₂) =
      (bogomolovCohomologyCongr e₁).trans (bogomolovCohomologyCongr e₂) := by
  ext q
  obtain ⟨c, hcq, _⟩ := (mem_bogomolovCohomology_iff_exists q.1).mp q.2
  simp only [LinearEquiv.trans_apply, coe_bogomolovCohomologyCongr_apply]
  rw [← hcq, secondCohomologyEquiv_mk, secondCohomologyEquiv_mk, secondCohomologyEquiv_mk]
  refine congrArg (secondCohomologyMk K N (TrivialLieModule K N K)) (Subtype.ext ?_)
  rw [coe_twoCocycleMap, coe_twoCocycleMap, coe_twoCocycleMap, ← LinearMap.comp_apply,
    twoCochainMap_comp]
  have heTriv :
      (((TrivialLieModule.equiv K M K).trans (TrivialLieModule.equiv K N K).symm).toLinearMap.comp
        ((TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K M K).symm).toLinearMap) =
      ((TrivialLieModule.equiv K L K).trans (TrivialLieModule.equiv K N K).symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    simp
  have heHom : e₁.symm.toLieHom.comp e₂.symm.toLieHom = (e₁.trans e₂).symm.toLieHom := rfl
  rw [heTriv, heHom]

/-- Inflation `centralInf H K : H²(L ⧸ H, K) → H²(L, K)` maps `B₀(L ⧸ H)` into `B₀(L)`. -/
theorem centralInf_mem_bogomolovCohomology (H : LieIdeal K L)
    {q : secondCohomology K (L ⧸ H) (TrivialLieModule K (L ⧸ H) K)}
    (hq : q ∈ bogomolovCohomology K (L ⧸ H)) :
    centralInf H K q ∈ bogomolovCohomology K L := by
  obtain ⟨c, rfl, hvan⟩ := (mem_bogomolovCohomology_iff_exists q).mp hq
  rw [centralInf_mk, mem_bogomolovCohomology_mk_iff]
  intro x₁ x₂ hbr
  simp only [coe_twoCocycleMap, twoCochainMap_apply_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  have hbrQ : ⁅H.mkQ x₁, H.mkQ x₂⁆ = 0 := by rw [← H.mkQ.map_lie, hbr, map_zero]
  have hc0 := hvan (H.mkQ x₁) (H.mkQ x₂) hbrQ
  change (TrivialLieModule.equiv K L K).symm
      ((TrivialLieModule.equiv K (L ⧸ H) K) (c.1 (H.mkQ x₁) (H.mkQ x₂))) = 0
  change c.1 (H.mkQ x₁) (H.mkQ x₂) = 0 at hc0
  rw [hc0, map_zero, map_zero]

/-- Restricted inflation map `inff : B₀(L ⧸ H) →ₗ[K] B₀(L)`. -/
def bogomolovInf (H : LieIdeal K L) :
    bogomolovCohomology K (L ⧸ H) →ₗ[K] bogomolovCohomology K L :=
  ((centralInf H K).comp (bogomolovCohomology K (L ⧸ H)).subtype).codRestrict
    (bogomolovCohomology K L) fun x ↦ centralInf_mem_bogomolovCohomology H x.2

@[simp, grind =]
theorem coe_bogomolovInf_apply (H : LieIdeal K L) (x : bogomolovCohomology K (L ⧸ H)) :
    (bogomolovInf H x : secondCohomology K L (TrivialLieModule K L K)) =
      centralInf H K x.1 := by rfl

end BogomolovCohomology

/-! ### `Hom_T(H, A)` and Generalized Heisenberg Lie Algebras -/

section HomVanishingOn

/-- The submodule `Hom_T(H, A)` of Lie algebra homomorphisms `H →ₗ⁅R⁆ A` vanishing on `T ≤ L`. -/
def homVanishingOn {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (T : Submodule R L) (H : LieIdeal R L) (A : Type*)
    [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    Submodule R (H →ₗ⁅R⁆ A) where
  carrier := {χ | ∀ h : H, (h : L) ∈ T → χ h = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {f g} hf hg h hh ↦ by
    change f h + g h = 0
    rw [hf h hh, hg h hh, add_zero]
  smul_mem' := fun r {f} hf h hh ↦ by
    change r • f h = 0
    rw [hf h hh, smul_zero]

@[simp, grind =]
theorem mem_homVanishingOn_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {T : Submodule R L} {H : LieIdeal R L} {A : Type*}
    [LieRing A] [LieAlgebra R A] [IsLieAbelian A] (χ : H →ₗ⁅R⁆ A) :
    χ ∈ homVanishingOn T H A ↔ ∀ h : H, (h : L) ∈ T → χ h = 0 :=
  Iff.rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- For an abelian ideal `H` of a `K`-Lie algebra `L` and a subspace `T ≤ L`,
`Hom_T(H, K) ≃ₗ[K] Module.Dual K (H ⧸ T.comap H.toSubmodule.subtype)`. -/
noncomputable def homVanishingOnEquivDualQuot {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (T : Submodule K L) (H : LieIdeal K L) [IsLieAbelian H] :
    homVanishingOn T H K ≃ₗ[K]
      Module.Dual K (↥H ⧸ T.comap H.toSubmodule.subtype) := by
  let _ : LieRing K := LieRing.ofAssociativeRing
  let _ : IsLieAbelian K := Ring.instIsLieAbelian
  let eHom : (H →ₗ⁅K⁆ K) ≃ₗ[K] Module.Dual K H :=
    { toFun := fun χ ↦ χ.toLinearMap
      invFun := fun f ↦ { f with map_lie' := by simp [trivial_lie_zero] }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hmap : (homVanishingOn T H K).map eHom.toLinearMap =
      (T.comap H.toSubmodule.subtype).dualAnnihilator := by
    ext α
    rw [Submodule.mem_map, Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨χ, hχ, rfl⟩ h hh
      exact hχ h hh
    · intro hα
      refine ⟨eHom.symm α, fun h hh ↦ hα h hh, eHom.apply_symm_apply α⟩
  exact (eHom.submoduleMap (homVanishingOn T H K)).trans
    ((LinearEquiv.ofEq _ _ hmap).trans
      (Submodule.dualQuotEquivDualAnnihilator (T.comap H.toSubmodule.subtype)).symm)

end HomVanishingOn

section GeneralizedHeisenberg

/-- A `K`-Lie algebra `L` is **generalized Heisenberg of rank `n`** if `L' = Z(L)` and `L'` is
finite-dimensional over `K` of dimension `n`. -/
def IsGeneralizedHeisenberg (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (n : ℕ) : Prop :=
  derivedSeries K L 1 = center K L ∧
    FiniteDimensional K (derivedSeries K L 1) ∧
    Module.finrank K (derivedSeries K L 1) = n

/-- Definitional expansion of `Papers.arxiv_2301_01963.IsGeneralizedHeisenberg`. -/
theorem isGeneralizedHeisenberg_def (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (n : ℕ) :
    IsGeneralizedHeisenberg K L n =
      (derivedSeries K L 1 = center K L ∧
        FiniteDimensional K (derivedSeries K L 1) ∧
        Module.finrank K (derivedSeries K L 1) = n) := by rfl

@[simp, grind =]
theorem isGeneralizedHeisenberg_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {n : ℕ} :
    IsGeneralizedHeisenberg K L n ↔
      derivedSeries K L 1 = center K L ∧
        FiniteDimensional K (derivedSeries K L 1) ∧
        Module.finrank K (derivedSeries K L 1) = n := by
  exact Iff.rfl

private lemma map_center_eq_center {K A B : Type*} [Field K]
    [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (f : A ≃ₗ⁅K⁆ B) : LieIdeal.map f.toLieHom (center K A) = center K B := by
  ext y
  constructor
  · intro hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := LieIdeal.mem_map_of_surjective f.surjective hy
    rw [LieModule.mem_maxTrivSubmodule]
    intro b
    obtain ⟨a, rfl⟩ := f.surjective b
    change ⁅f a, f x⁆ = 0
    rw [← f.map_lie, (LieModule.mem_maxTrivSubmodule K A A x).mp hx a, map_zero]
  · intro hy
    have hx : f.symm y ∈ center K A := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro a
      apply f.injective
      change f ⁅a, f.symm y⁆ = f 0
      rw [f.map_lie, f.apply_symm_apply, map_zero]
      exact (LieModule.mem_maxTrivSubmodule K B B y).mp hy (f a)
    simpa [f.apply_symm_apply] using LieIdeal.mem_map (f := f.toLieHom) hx

/-- Isomorphism invariance of `Papers.arxiv_2301_01963.IsGeneralizedHeisenberg`. -/
theorem IsGeneralizedHeisenberg.congr {K L M : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    (e : L ≃ₗ⁅K⁆ M) {n : ℕ} :
    IsGeneralizedHeisenberg K L n ↔ IsGeneralizedHeisenberg K M n := by
  have heIso := Isoclinism.ofLieEquiv e
  have hDZ : derivedSeries K L 1 = center K L ↔ derivedSeries K M 1 = center K M := by
    constructor
    · intro h
      rw [← LieIdeal.derivedSeries_map_eq 1 e.surjective, h, map_center_eq_center e]
    · intro h
      rw [← LieIdeal.derivedSeries_map_eq 1 e.symm.surjective, h, map_center_eq_center e.symm]
  have hfin : FiniteDimensional K (derivedSeries K L 1) ↔
      FiniteDimensional K (derivedSeries K M 1) :=
    ⟨fun _ ↦ Module.Finite.equiv heIso.toDerivedEquiv.toLinearEquiv,
      fun _ ↦ Module.Finite.equiv heIso.toDerivedEquiv.symm.toLinearEquiv⟩
  rw [isGeneralizedHeisenberg_iff, isGeneralizedHeisenberg_iff, hDZ, hfin,
    heIso.toDerivedEquiv.toLinearEquiv.finrank_eq]

/-- For `d ≥ 2`, `FreeClassTwo K (Fin d)` is a generalized Heisenberg Lie algebra of rank
`d.choose 2` and total dimension `d + d.choose 2`. -/
theorem freeClassTwo_isGeneralizedHeisenberg (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    IsGeneralizedHeisenberg K (FreeClassTwo K (Fin d)) (d.choose 2) ∧
      Module.finrank K (FreeClassTwo K (Fin d)) = d + d.choose 2 := by
  have _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hfin : FiniteDimensional K (derivedSeries K (FreeClassTwo K (Fin d)) 1) :=
    Submodule.finiteDimensional_of_le (le_top : (derivedSeries K _ 1).toSubmodule ≤ ⊤)
  exact ⟨⟨(FreeClassTwo.center_eq_derivedSeries_one K (Fin d)).symm, hfin,
    FreeClassTwo.finrank_derivedSeries_fin d⟩, FreeClassTwo.finrank_fin d⟩

end GeneralizedHeisenberg

end Papers.arxiv_2301_01963
