module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, Benjamin
   Sambale, "Common transversals and complements in abelian groups", arXiv:2308.06559,
   https://arxiv.org/abs/2308.06559, DOI: https://doi.org/10.1007/s10801-024-01299-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06559.Defs

import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient
import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import TauCeti.RingTheory.KrullSchmidt.Exchange

/-!
# Common Complements in Finite Abelian Groups

This module formalizes the common-complement theory of Section 3 of Aivazidis, Loukaki, and
Sambale (`arXiv:2308.06559`), together with non-abelian and sharpness witnesses:

* Primary-decomposition complement criterion (`exists_iSupIndep_isCyclic_isPGroup_eq_top`,
  `isComplement'_iff_exists_bijective_proj_pi`): Krull--Remak--Schmidt characterization of
  complemented subgroups via bijective coordinate projections.
* Cyclic $p$-group common-complement theorem
  (`commonComplements_nonempty_of_isPGroup_isCyclic`):
  if $t$ complemented cyclic subgroups of equal order in a finite abelian $p$-group determine at
  most $p$ distinct subgroups of order $p$, they share a common complement.
* Main common-complement theorem (`commonComplements_nonempty_of_isComplemented_iso`):
  isomorphic complemented subgroups $A_1, \dots, A_t$ of a finite abelian group share a common
  complement whenever every prime divisor of $|A_1|$ is at least $t$.
* Non-abelian failure in `DihedralGroup 4` (`dihedralGroup_four_commonComplements_empty`)
  and $(p + 1)$-subgroup sharpness in elementary abelian $p$-groups of rank $2$
  (`exists_commonTransversals_eq_empty_sharpness_p_add_one`).

## Main declarations

* `mulEquivPiOfISupIndep`, `piProjOfISupIndep`,
  `exists_iSupIndep_isCyclic_isPGroup_eq_top`,
  `isComplement'_iff_exists_bijective_proj_pi`.
* `commonComplements_nonempty_of_isPGroup_isCyclic`.
* `commonComplements_nonempty_of_isComplemented_iso`.
* `dihedralGroup_four_commonComplements_empty`,
  `exists_commonTransversals_eq_empty_sharpness_p_add_one`.

## Source correspondence

* `main.tex` (`arXiv:2308.06559`):
  - `\label{KRS}`: `exists_iSupIndep_isCyclic_isPGroup_eq_top`,
    `isComplement'_iff_exists_bijective_proj_pi`.
  - `\label{cor:pgrps}`: `commonComplements_nonempty_of_isPGroup_isCyclic`.
  - `\label{Thm:A}`: `commonComplements_nonempty_of_isComplemented_iso`.
  - Section 1 & 3 witnesses (`L193`, `L210`, `L378–L380`):
    `dihedralGroup_four_commonComplements_empty`,
    `exists_commonTransversals_eq_empty_sharpness_p_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup

/-! ### Krull--Remak--Schmidt complement criterion (`KRS`) -/

section KRS

private lemma isComplement'_iff_disjoint_and_sup_eq_top_krs {G : Type*} [CommGroup G]
    {H K : Subgroup G} : H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ := by
  have h := mem_commonComplements_iff_disjoint_and_sup_eq_top (A := fun _ : Unit ↦ H) (H := K)
  have hc : H.IsComplement' K ↔ K ∈ commonComplements (fun _ : Unit ↦ H) := by
    simp [mem_commonComplements_iff]
  rw [hc, h]
  simp only [forall_const]
  exact ⟨fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm K H ▸ hs⟩,
    fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm H K ▸ hs⟩⟩

private theorem isPGroup_multiplicative_zmod_pow (p e : ℕ) :
    IsPGroup p (Multiplicative (ZMod (p ^ e))) := by
  intro x
  refine ⟨e, ?_⟩
  change (p ^ e) • x.toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ e)), ZMod.natCast_self, zero_smul]

private noncomputable def mulEquivMultiplicativeZMod {G : Type*} [CommGroup G] {κ : Type*}
    {p e : κ → ℕ} (iso : Additive G ≃+ ∀ i, ZMod (p i ^ e i)) :
    G ≃* ∀ i, Multiplicative (ZMod (p i ^ e i)) where
  toFun g i := Multiplicative.ofAdd (iso (Additive.ofMul g) i)
  invFun x := Additive.toMul (iso.symm fun i ↦ (x i).toAdd)
  left_inv g := by simp
  right_inv x := by ext i; simp
  map_mul' g₁ g₂ := by ext i; exact congrFun (map_add iso (Additive.ofMul g₁) (Additive.ofMul g₂)) i

private theorem iSupIndep_range_monoidHom_mulSingle {κ : Type*} [DecidableEq κ]
    (M : κ → Type*) [∀ i, Group (M i)] :
    iSupIndep fun i : κ ↦ (MonoidHom.mulSingle M i).range := by
  intro i
  rw [disjoint_iff_inf_le]
  rintro x ⟨⟨y, rfl⟩, hsup⟩
  have hle : (⨆ j, ⨆ (_ : j ≠ i), (MonoidHom.mulSingle M j).range) ≤
      (Pi.evalMonoidHom M i).ker := by
    refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    rintro _ ⟨z, rfl⟩
    rw [MonoidHom.mem_ker, Pi.evalMonoidHom_apply, MonoidHom.mulSingle_apply,
      Pi.mulSingle_eq_of_ne hj.symm]
  have hxi : (MonoidHom.mulSingle M i y) i = 1 := hle hsup
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at hxi
  simp [hxi]

/-- Any finite abelian group admits an internal direct-product decomposition into nontrivial
cyclic prime-power subgroups. -/
theorem exists_iSupIndep_isCyclic_isPGroup_eq_top (G : Type*) [CommGroup G] [Finite G] :
    ∃ (κ : Type) (_ : Finite κ) (p : κ → ℕ) (C : κ → Subgroup G),
      iSupIndep C ∧ (⨆ i, C i) = ⊤ ∧
        ∀ i, (p i).Prime ∧ IsPGroup (p i) (C i) ∧ IsCyclic (C i) ∧ Nontrivial (C i) := by
  classical
  obtain ⟨κ, p, e, hfin, hp, he, ⟨iso⟩⟩ :=
    AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv (Additive G)
  let _ := Fintype.ofFinite κ
  let eG := mulEquivMultiplicativeZMod iso
  let M : κ → Type := fun i ↦ Multiplicative (ZMod (p i ^ e i))
  let Q : κ → Subgroup (∀ i, M i) := fun i ↦ (MonoidHom.mulSingle M i).range
  let C : κ → Subgroup G := fun i ↦ (Q i).map eG.symm.toMonoidHom
  have hQi : iSupIndep Q := iSupIndep_range_monoidHom_mulSingle M
  have hQt : (⨆ i, Q i) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x = ∏ i : κ, Pi.mulSingle i (x i) := by ext j; simp [Finset.prod_apply]
    exact hx ▸ Subgroup.prod_mem _ fun i _ ↦ le_iSup Q i ⟨x i, rfl⟩
  have hCi : iSupIndep C := fun i ↦ by
    have hsup_eq : (⨆ j, ⨆ (_ : j ≠ i), C j) =
        (⨆ j, ⨆ (_ : j ≠ i), Q j).map eG.symm.toMonoidHom := by simp only [C, Subgroup.map_iSup]
    rw [disjoint_iff, hsup_eq]; dsimp only [C]
    rw [← Subgroup.map_inf (Q i) _ eG.symm.toMonoidHom eG.symm.injective,
      (hQi i).eq_bot, Subgroup.map_bot]
  have hCt : (⨆ i, C i) = ⊤ := by
    have hsup : (⨆ i, C i) = (⨆ i, Q i).map eG.symm.toMonoidHom := by
      simpa [C] using (Subgroup.map_iSup eG.symm.toMonoidHom Q).symm
    rw [hsup, hQt, Subgroup.map_top, MonoidHom.range_eq_top]; exact eG.symm.surjective
  refine ⟨κ, hfin, p, C, hCi, hCt, fun i ↦ ?_⟩
  have heqi : C i ≃* M i :=
    (Subgroup.equivMapOfInjective (Q i) eG.symm.toMonoidHom eG.symm.injective).symm.trans
      (MulEquiv.ofBijective (MonoidHom.mulSingle M i).rangeRestrict
        ⟨fun _ _ h ↦ Pi.mulSingle_injective i (congrArg Subtype.val h),
          (MonoidHom.mulSingle M i).rangeRestrict_surjective⟩).symm
  have hpg : IsPGroup (p i) (C i) := fun x ↦
    let ⟨k, hk⟩ := isPGroup_multiplicative_zmod_pow (p i) (e i) (heqi x)
    ⟨k, heqi.injective (by simpa [map_pow] using hk)⟩
  have _ : IsCyclic (M i) := inferInstance
  have _ : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  refine ⟨hp i, hpg, isCyclic_of_surjective heqi.symm heqi.symm.surjective,
    Finite.one_lt_card_iff_nontrivial.mp ?_⟩
  rw [Nat.card_congr heqi.toEquiv]
  change 1 < Nat.card (ZMod (p i ^ e i))
  rw [Nat.card_zmod]; exact Nat.one_lt_pow (he i).ne' (hp i).one_lt

/-- Canonical internal direct-product isomorphism `(∀ i, C i) ≃* G` induced by an independent
spanning family of subgroups `C : κ → Subgroup G` in a finite abelian group. -/
@[expose]
noncomputable def mulEquivPiOfISupIndep {κ G : Type*} [CommGroup G] [Finite κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) :
    (∀ i, C i) ≃* G :=
  MulEquiv.ofBijective
    (@Subgroup.noncommPiCoprod G _ κ C (Fintype.ofFinite κ)
      (show Pairwise fun i j ↦ ∀ x y : G, x ∈ C i → y ∈ C j → Commute x y from
        fun _ _ _ x y _ _ ↦ Commute.all x y))
    ⟨@Subgroup.injective_noncommPiCoprod_of_iSupIndep G _ κ C (Fintype.ofFinite κ) _ hCi, by
      let _ := Fintype.ofFinite κ
      rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, hCt]⟩

/-- Applying `mulEquivPiOfISupIndep` multiplies the components in `G`. -/
@[simp]
theorem mulEquivPiOfISupIndep_apply {κ G : Type*} [CommGroup G] [Fintype κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (x : ∀ i, C i) :
    mulEquivPiOfISupIndep hCi hCt x = ∏ i : κ, (x i : G) := by
  change (@Subgroup.noncommPiCoprod G _ κ C (Fintype.ofFinite κ)
    (show Pairwise fun i j ↦ ∀ a b : G, a ∈ C i → b ∈ C j → Commute a b from
      fun _ _ _ a b _ _ ↦ Commute.all a b)) x = _
  have hfin : Fintype.ofFinite κ = ‹Fintype κ› := Subsingleton.elim _ _
  rw [hfin, Subgroup.noncommPiCoprod_apply, Finset.noncommProd_eq_prod]

/-- Applying `mulEquivPiOfISupIndep` to a single-index tuple `Pi.mulSingle` returns the
underlying element. -/
@[simp]
theorem mulEquivPiOfISupIndep_mulSingle {κ G : Type*} [CommGroup G] [Finite κ] [DecidableEq κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (i : κ) (y : C i) :
    mulEquivPiOfISupIndep hCi hCt (Pi.mulSingle i y) = (y : G) := by
  classical
  let _ := Fintype.ofFinite κ
  rw [mulEquivPiOfISupIndep_apply, Finset.prod_eq_single i]
  · simp [Pi.mulSingle_eq_same]
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Applying `(mulEquivPiOfISupIndep hCi hCt).symm` to `(y : G)` for `y : C i` returns
`Pi.mulSingle i y`. -/
@[simp]
theorem mulEquivPiOfISupIndep_symm_coe {κ G : Type*} [CommGroup G] [Finite κ] [DecidableEq κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (i : κ) (y : C i) :
    (mulEquivPiOfISupIndep hCi hCt).symm (y : G) = Pi.mulSingle i y :=
  (mulEquivPiOfISupIndep hCi hCt).symm_apply_eq.mpr
    (mulEquivPiOfISupIndep_mulSingle hCi hCt i y).symm

/-- Projection `G →* (∀ i : I, C i)` onto a subset `I : Set κ` of coordinates of an internal
direct-product decomposition. -/
@[expose]
noncomputable def piProjOfISupIndep {κ G : Type*} [CommGroup G] [Finite κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (I : Set κ) :
    G →* (∀ i : I, C i) :=
  (MonoidHom.pi fun i : I ↦ Pi.evalMonoidHom (fun j ↦ C j) i.1).comp
    (mulEquivPiOfISupIndep hCi hCt).symm.toMonoidHom

/-- Definitional unfolding of `piProjOfISupIndep`. -/
theorem piProjOfISupIndep_def {κ G : Type*} [CommGroup G] [Finite κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (I : Set κ) :
    piProjOfISupIndep hCi hCt I =
      (MonoidHom.pi fun i : I ↦ Pi.evalMonoidHom (fun j ↦ C j) i.1).comp
        (mulEquivPiOfISupIndep hCi hCt).symm.toMonoidHom :=
  rfl

/-- Evaluation of `piProjOfISupIndep` at `g : G` and `i : I`. -/
@[simp, grind =]
theorem piProjOfISupIndep_apply {κ G : Type*} [CommGroup G] [Finite κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (I : Set κ)
    (g : G) (i : I) :
    piProjOfISupIndep hCi hCt I g i = (mulEquivPiOfISupIndep hCi hCt).symm g i.1 :=
  rfl

private theorem mem_biSup_compl_iff {κ G : Type*} [CommGroup G] [Finite κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤) (I : Set κ) (g : G) :
    g ∈ (⨆ j, ⨆ (_ : j ∉ I), C j) ↔ ∀ i ∈ I, (mulEquivPiOfISupIndep hCi hCt).symm g i = 1 := by
  classical
  let _ := Fintype.ofFinite κ
  let e := mulEquivPiOfISupIndep hCi hCt
  let R : Subgroup G := ⨆ j, ⨆ (_ : j ∉ I), C j
  let S : Subgroup G := {
    carrier := {x : G | ∀ i ∈ I, e.symm x i = 1}
    one_mem' := fun i _ ↦ by simp
    mul_mem' := fun {x y} hx hy i hi ↦ by simp [map_mul, hx i hi, hy i hi]
    inv_mem' := fun {x} hx i hi ↦ by simp [map_inv, hx i hi]
  }
  have hRS : R = S := by
    apply le_antisymm
    · refine iSup_le fun j ↦ iSup_le fun hj x hx ↦ ?_
      change ∀ i ∈ I, e.symm x i = 1
      intro i hi
      have hne : i ≠ j := fun hij ↦ hj (hij ▸ hi)
      have heq : e.symm x = Pi.mulSingle j (⟨x, hx⟩ : C j) :=
        mulEquivPiOfISupIndep_symm_coe hCi hCt j ⟨x, hx⟩
      rw [heq, Pi.mulSingle_eq_of_ne hne]
    · intro x hx
      have hx_eq : x = ∏ j : κ, ((e.symm x j : C j) : G) := by
        calc
          x = e (e.symm x) := (e.apply_symm_apply x).symm
          _ = ∏ j : κ, ((e.symm x j : C j) : G) := mulEquivPiOfISupIndep_apply hCi hCt _
      rw [hx_eq]
      refine Subgroup.prod_mem R fun j _ ↦ ?_
      by_cases hj : j ∈ I
      · have h1 : (e.symm x j : C j) = 1 := hx j hj
        simp [h1]
      · exact le_iSup₂ (f := fun k (_ : k ∉ I) ↦ C k) j hj (e.symm x j).2
  exact SetLike.ext_iff.mp hRS g

private theorem bijective_piProj_iff_isComplement'_biSup {κ G : Type*} [CommGroup G] [Finite κ]
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤)
    (A : Subgroup G) (I : Set κ) :
    Function.Bijective ((piProjOfISupIndep hCi hCt I).comp A.subtype) ↔
      A.IsComplement' (⨆ j, ⨆ (_ : j ∉ I), C j) := by
  classical
  let e := mulEquivPiOfISupIndep hCi hCt
  let R : Subgroup G := ⨆ j, ⨆ (_ : j ∉ I), C j
  let f := (piProjOfISupIndep hCi hCt I).comp A.subtype
  have hker : f.ker = (A ⊓ R).subgroupOf A := by
    ext ⟨a, ha⟩
    rw [MonoidHom.mem_ker, funext_iff, mem_subgroupOf, mem_inf, mem_biSup_compl_iff hCi hCt I a]
    simp only [f, MonoidHom.coe_comp, Function.comp_apply, coe_subtype, piProjOfISupIndep_apply,
      Pi.one_apply, Subtype.forall, ha, true_and]
  constructor
  · intro hbij
    rw [isComplement'_iff_disjoint_and_sup_eq_top_krs]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxA, hxR⟩ ↦ ?_), eq_top_iff.mpr fun g _ ↦ ?_⟩
    · have hkerx : ⟨x, hxA⟩ ∈ f.ker := by rw [hker, mem_subgroupOf, mem_inf]; exact ⟨hxA, hxR⟩
      have hbot : f.ker = ⊥ := (MonoidHom.ker_eq_bot_iff f).mpr hbij.1
      rw [hbot, mem_bot] at hkerx; exact congrArg Subtype.val hkerx
    · obtain ⟨⟨a, ha⟩, hay⟩ := hbij.2 (fun i ↦ e.symm g i.1)
      have hsub : a⁻¹ * g ∈ R := (mem_biSup_compl_iff hCi hCt I _).mpr fun i hi ↦ by
        have hai : e.symm a i = e.symm g i := congrFun hay ⟨i, hi⟩
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hai, inv_mul_cancel]
      exact (show g = a * (a⁻¹ * g) by group) ▸ mul_mem (mem_sup_left ha) (mem_sup_right hsub)
  · intro hcompl
    rw [isComplement'_iff_disjoint_and_sup_eq_top_krs] at hcompl
    refine ⟨(MonoidHom.ker_eq_bot_iff f).mp (hker ▸ eq_bot_iff.mpr fun ⟨a, _⟩ hmem ↦ ?_),
      fun y ↦ ?_⟩
    · rw [mem_subgroupOf, mem_inf] at hmem
      exact Subtype.ext (mem_bot.mp (hcompl.1.eq_bot ▸ (hmem : a ∈ A ⊓ R)))
    · let g : G := e fun i ↦ if hi : i ∈ I then y ⟨i, hi⟩ else 1
      obtain ⟨a, ha, r, hr, har⟩ := Subgroup.mem_sup.mp (hcompl.2 ▸ mem_top g)
      refine ⟨⟨a, ha⟩, funext fun ⟨i, hi⟩ ↦ ?_⟩
      change e.symm a i = y ⟨i, hi⟩
      have hge : e.symm g i = e.symm a i * e.symm r i := by rw [← har, map_mul, Pi.mul_apply]
      rw [(mem_biSup_compl_iff hCi hCt I r).mp hr i hi, mul_one] at hge
      have hg_val : e.symm g i = y ⟨i, hi⟩ := by dsimp only [g]; rw [e.symm_apply_apply]; simp [hi]
      exact hge.symm.trans hg_val

private theorem isFiniteLength_int_of_finite (M : Type*) [AddCommGroup M] [Finite M] :
    IsFiniteLength ℤ M := by
  have hsub : Finite (Submodule ℤ M) :=
    Finite.of_injective (SetLike.coe : Submodule ℤ M → Set M) SetLike.coe_injective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_iff.mpr Finite.to_wellFoundedGT, Finite.to_wellFoundedLT⟩

private theorem isIndecomposableModule_int_additive_of_isCyclic_isPGroup {C : Type*} [CommGroup C]
    [Finite C] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p C) (hcyc : IsCyclic C)
    (hnt : Nontrivial C) :
    TauCeti.IsIndecomposableModule ℤ (Additive C) := by
  refine TauCeti.isIndecomposableModule_of_forall_isCompl fun N P hNP ↦ ?_
  let o := Subgroup.toAddSubgroup.trans (AddSubgroup.toIntSubmodule (M := Additive C))
  let N₀ : Subgroup C := o.symm N; let P₀ : Subgroup C := o.symm P
  have hNP₀ : IsCompl N₀ P₀ := o.symm.isCompl hNP
  by_contra hnot; push Not at hnot
  have hN0 : N₀ ≠ ⊥ := fun h ↦ hnot.1 (o.symm.injective (by simpa [N₀] using h))
  have hP0 : P₀ ≠ ⊥ := fun h ↦ hnot.2 (o.symm.injective (by simpa [P₀] using h))
  let _ : Fact p.Prime := ⟨hp⟩
  have pdvd : ∀ {K : Subgroup C}, K ≠ ⊥ → p ∣ Nat.card K := fun {K} hK ↦ by
    obtain ⟨m, hm⟩ := (hP.to_subgroup K).exists_card_eq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, pow_zero] at hm
      exact (Finite.one_lt_card_iff_nontrivial.mpr (K.nontrivial_iff_ne_bot.mpr hK)).ne' hm
    exact hm ▸ dvd_pow_self p hm_pos.ne'
  obtain ⟨⟨x, hxN⟩, hxord⟩ := exists_prime_orderOf_dvd_card' p (pdvd hN0)
  obtain ⟨⟨y, hyP⟩, hyord⟩ := exists_prime_orderOf_dvd_card' p (pdvd hP0)
  have hxord' : orderOf x = p := by simpa using hxord
  have hyord' : orderOf y = p := by simpa using hyord
  have hker_card : Nat.card (powMonoidHom (α := C) p).ker = p := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm,
      Nat.gcd_eq_left (dvd_trans (pdvd hN0) (Subgroup.card_subgroup_dvd_card N₀))]
  have hzp : ∀ {z : C}, orderOf z = p → Subgroup.zpowers z = (powMonoidHom (α := C) p).ker :=
    fun {z} hz ↦ Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (by rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hz,
        pow_orderOf_eq_one]))
      (by rw [Nat.card_zpowers, hz, hker_card])
  have hxP : x ∈ P₀ := Subgroup.zpowers_le.mpr hyP
    (by rw [hzp hyord', ← hzp hxord']; exact Subgroup.mem_zpowers x)
  have hx1 : x = 1 := Subgroup.mem_bot.mp (hNP₀.inf_eq_bot ▸ ⟨hxN, hxP⟩)
  rw [hx1, orderOf_one] at hxord'; exact hp.ne_one hxord'.symm

private lemma isCompl_comap_subtype {M : Type*} [AddCommGroup M] {X Y S : Submodule ℤ M}
    (hXY : Disjoint X Y) (hXS : X ≤ S) (hYS : Y ≤ S) (hsup : X ⊔ Y = S) :
    IsCompl (X.comap S.subtype) (Y.comap S.subtype) := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro ⟨z, hzS⟩ ⟨hzX, hzY⟩
    exact (Submodule.mem_bot ℤ).mpr (Subtype.ext ((Submodule.mem_bot ℤ).mp (hXY.le_bot ⟨hzX, hzY⟩)))
  · rw [codisjoint_iff_le_sup]
    rintro ⟨z, hzS⟩ _
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hzS)
    rw [show (⟨z, hzS⟩ : S) = ⟨x, hXS hx⟩ + ⟨y, hYS hy⟩ from Subtype.ext hxy.symm]
    exact Submodule.add_mem_sup hx hy

private theorem exists_isCompl_biSup_of_isCompl_aux :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Finite M]
      {κ : Type*} [Finite κ] {Q : κ → Submodule ℤ M},
      iSupIndep Q → (⨆ i, Q i) = ⊤ →
      (∀ i, TauCeti.IsIndecomposableModule ℤ (Q i)) →
      ∀ {A' B' : Submodule ℤ M}, Nat.card A' = n → IsCompl A' B' →
      ∃ J : Set κ, IsCompl A' (⨆ j, ⨆ (_ : j ∈ J), Q j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ κ _ Q hQi hQt hQind A' B' hcard hAB
  classical
  rcases eq_or_ne A' ⊥ with rfl | hAne
  · exact ⟨Set.univ, by simpa using hQt ▸ isCompl_bot_top⟩
  let _ : Nontrivial A' := Submodule.nontrivial_iff_ne_bot.mpr hAne
  let S_cand : Set (Submodule ℤ A') := {X : Submodule ℤ A' | X ≠ ⊥ ∧ ∃ Y, IsCompl X Y}
  have hfin_sub : Finite (Submodule ℤ A') :=
    Finite.of_injective (SetLike.coe : Submodule ℤ A' → Set A') SetLike.coe_injective
  obtain ⟨N₀, ⟨hN₀_ne, A₀₀, hN₀A₀₀⟩, hN₀_min⟩ :=
    Finite.to_wellFoundedLT.has_min S_cand ⟨⊤, top_ne_bot, ⊥, isCompl_top_bot⟩
  have hN₀_ind : TauCeti.IsIndecomposableModule ℤ N₀ := by
    rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
    refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hN₀_ne, fun X Y hXY ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    let X' := X.map N₀.subtype
    let Y' := Y.map N₀.subtype
    have hXY' : Disjoint X' Y' ∧ X' ⊔ Y' = N₀ := by
      simpa [X', Y', Set.Iic.isCompl_iff] using (Submodule.mapIic N₀).isCompl_iff.mp hXY
    have hX'_ne : X' ≠ ⊥ := fun h ↦ hnot.1
      (N₀.mapIic.injective (Subtype.ext (by simpa [X'] using h)))
    have hY'_ne : Y' ≠ ⊥ := fun h ↦ hnot.2
      (N₀.mapIic.injective (Subtype.ext (by simpa [Y'] using h)))
    have hcompl_X' : IsCompl X' (Y' ⊔ A₀₀) := by
      refine ⟨disjoint_iff_inf_le.mpr fun z ⟨hzX, hzYA⟩ ↦ ?_,
        codisjoint_iff_le_sup.mpr (top_le_iff.mpr (by rw [← sup_assoc, hXY'.2, hN₀A₀₀.sup_eq_top]))⟩
      obtain ⟨y, hy, a, ha, hya⟩ := Submodule.mem_sup.mp hzYA
      have haN₀ : a ∈ N₀ := by
        have : z - y = a := by rw [← hya, add_comm, add_sub_cancel_right]
        exact this ▸ N₀.sub_mem (hXY'.2 ▸ Submodule.mem_sup_left hzX)
          (hXY'.2 ▸ Submodule.mem_sup_right hy)
      have ha0 : a = 0 := (Submodule.mem_bot ℤ).mp (hN₀A₀₀.disjoint.le_bot ⟨haN₀, ha⟩)
      exact hXY'.1.le_bot ⟨hzX, (by rw [← hya, ha0, add_zero] : z = y) ▸ hy⟩
    have hlt : X' < N₀ := lt_of_le_of_ne (hXY'.2 ▸ le_sup_left) fun heq ↦ hY'_ne <|
      hXY'.1.symm.eq_bot_of_le (heq ▸ hXY'.2 ▸ le_sup_right)
    exact hN₀_min X' ⟨hX'_ne, Y' ⊔ A₀₀, hcompl_X'⟩ hlt
  let N : Submodule ℤ M := N₀.map A'.subtype
  let A₀ : Submodule ℤ M := A₀₀.map A'.subtype
  have hNA₀ : Disjoint N A₀ ∧ N ⊔ A₀ = A' :=
    ⟨by rw [disjoint_iff, ← Submodule.map_inf A'.subtype A'.subtype_injective,
        hN₀A₀₀.inf_eq_bot, Submodule.map_bot],
      by simp [N, A₀, ← Submodule.map_sup, hN₀A₀₀.sup_eq_top]⟩
  have hN_ne : N ≠ ⊥ := fun h ↦ hN₀_ne <| (Submodule.eq_bot_iff N₀).mpr fun ⟨x, _⟩ hxN ↦
    Subtype.ext ((Submodule.mem_bot ℤ).mp (h ▸ Submodule.mem_map_of_mem hxN))
  have hN_ind : TauCeti.IsIndecomposableModule ℤ N :=
    hN₀_ind.of_linearEquiv (Submodule.equivMapOfInjective A'.subtype A'.subtype_injective N₀)
  let _ : IsLocalRing (Module.End ℤ N) :=
    TauCeti.isLocalRing_end_of_isIndecomposable (isFiniteLength_int_of_finite N) hN_ind
  let S : Submodule ℤ M := A₀ ⊔ B'
  have hNS : IsCompl N S := by
    refine ⟨disjoint_iff_inf_le.mpr fun z ⟨hzN, hzS⟩ ↦ ?_,
      codisjoint_iff_le_sup.mpr (top_le_iff.mpr (by rw [← sup_assoc, hNA₀.2, hAB.sup_eq_top]))⟩
    obtain ⟨a₀, ha₀, b, hb, hab⟩ := Submodule.mem_sup.mp hzS
    have hbA' : b ∈ A' := by
      have : z - a₀ = b := by rw [← hab, add_comm, add_sub_cancel_right]
      exact this ▸ A'.sub_mem (hNA₀.2 ▸ Submodule.mem_sup_left hzN)
        (hNA₀.2 ▸ Submodule.mem_sup_right ha₀)
    have hb0 : b = 0 := (Submodule.mem_bot ℤ).mp (hAB.disjoint.le_bot ⟨hbA', hb⟩)
    exact hNA₀.1.le_bot ⟨hzN, (by rw [← hab, hb0, add_zero] : z = a₀) ▸ ha₀⟩
  obtain ⟨j₀, -, hNT⟩ := TauCeti.exists_linearEquiv_and_isCompl_biSup_ne hQi hQt hQind hNS
  let t : Set κ := {j | j ≠ j₀}
  let T : Submodule ℤ M := ⨆ j, ⨆ (_ : j ≠ j₀), Q j
  let φ : S ≃ₗ[ℤ] T :=
    (Submodule.quotientEquivOfIsCompl N S hNS).symm ≪≫ₗ Submodule.quotientEquivOfIsCompl N T hNT
  have hφ_sub (x : S) : ((φ x : T) : M) - (x : M) ∈ N :=
    (Submodule.Quotient.eq (p := N)).mp
      (Submodule.mk_quotientEquivOfIsCompl_apply hNT (Submodule.Quotient.mk (x : M)))
  let A₀' : Submodule ℤ T := (A₀.comap S.subtype).map (φ : S →ₗ[ℤ] T)
  let B'' : Submodule ℤ T := (B'.comap S.subtype).map (φ : S →ₗ[ℤ] T)
  have hAB'' : IsCompl A₀' B'' := (Submodule.orderIsoMapComap φ).isCompl
    (isCompl_comap_subtype (hAB.disjoint.mono_left (hNA₀.2 ▸ le_sup_right)) le_sup_left le_sup_right
      rfl)
  have hcard_lt : Nat.card A₀' < n := by
    have heq1 : Nat.card A₀' = Nat.card A₀ := by
      have e1 : A₀.comap S.subtype ≃ₗ[ℤ] A₀ := Submodule.comapSubtypeEquivOfLe le_sup_left
      have e2 : A₀.comap S.subtype ≃ₗ[ℤ] A₀' :=
        Submodule.equivMapOfInjective (φ : S →ₗ[ℤ] T) φ.injective (A₀.comap S.subtype)
      exact Nat.card_congr (e2.symm.trans e1).toEquiv
    have heq2 : Nat.card N * Nat.card A₀ = Nat.card A' := by
      have hcomplA := isCompl_comap_subtype hNA₀.1 (hNA₀.2 ▸ le_sup_left)
        (hNA₀.2 ▸ le_sup_right) hNA₀.2
      have eN := Submodule.comapSubtypeEquivOfLe (hNA₀.2 ▸ le_sup_left : N ≤ A')
      have eA₀ := Submodule.comapSubtypeEquivOfLe (hNA₀.2 ▸ le_sup_right : A₀ ≤ A')
      have ep := Submodule.prodEquivOfIsCompl _ _ hcomplA
      rw [← Nat.card_congr eN.toEquiv, ← Nat.card_congr eA₀.toEquiv, ← Nat.card_prod,
        Nat.card_congr ep.toEquiv]
    have hgt1 : 1 < Nat.card N :=
      Finite.one_lt_card_iff_nontrivial.mpr (Submodule.nontrivial_iff_ne_bot.mpr hN_ne)
    rw [heq1, ← hcard, ← heq2]
    exact lt_mul_of_one_lt_left Nat.card_pos hgt1
  let Q' : t → Submodule ℤ T := fun j ↦ (Q j.1).comap T.subtype
  have hQle : ∀ j : t, Q j.1 ≤ T := fun j ↦ le_iSup₂ (f := fun k (_ : k ≠ j₀) ↦ Q k) j.1 j.2
  have hQi' : iSupIndep Q' := fun j ↦ disjoint_iff_inf_le.mpr fun ⟨x, _⟩ ⟨hxj, hxsup⟩ ↦ by
    have hle : (⨆ k : t, ⨆ (_ : k ≠ j), Q' k).map T.subtype ≤
        ⨆ k : t, ⨆ (_ : k ≠ j), Q k.1 := by
      rw [Submodule.map_le_iff_le_comap]
      exact iSup_le fun k ↦ iSup_le fun hkj _ hy ↦
        le_iSup₂ (f := fun m (_ : m ≠ j) ↦ Q m.1) k hkj (by simpa [Q'] using hy)
    exact Subtype.ext ((Submodule.mem_bot ℤ).mp
      (((hQi.comp Subtype.val_injective) j).le_bot ⟨hxj, hle (Submodule.mem_map_of_mem hxsup)⟩))
  have hQt' : (⨆ j : t, Q' j) = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
    have hle : T ≤ (⨆ j : t, Q' j).map T.subtype :=
      iSup_le fun k ↦ iSup_le fun hk _ hxk ↦ ⟨⟨_, hQle ⟨k, hk⟩ hxk⟩, le_iSup Q' ⟨k, hk⟩ hxk, rfl⟩
    obtain ⟨⟨y, hyT⟩, hy, hyx⟩ := hle hx
    exact (show (⟨x, hx⟩ : T) = ⟨y, hyT⟩ from Subtype.ext hyx.symm) ▸ hy
  have hQind' : ∀ j : t, TauCeti.IsIndecomposableModule ℤ (Q' j) := fun j ↦
    (hQind j.1).of_linearEquiv (Submodule.comapSubtypeEquivOfLe (hQle j)).symm
  obtain ⟨J', hJ'⟩ := ih (Nat.card A₀') hcard_lt hQi' hQt' hQind' rfl hAB''
  let J : Set κ := Subtype.val '' J'
  let R : Submodule ℤ M := ⨆ j, ⨆ (_ : j ∈ J), Q j
  let A₀'' : Submodule ℤ M := A₀'.map T.subtype
  have hRT : R ≤ T := iSup_le fun _ ↦ iSup_le fun ⟨⟨k, hk⟩, _, hkj⟩ ↦ hkj ▸ hQle ⟨k, hk⟩
  have hR_map : (⨆ j : t, ⨆ (_ : j ∈ J'), Q' j).map T.subtype = R := by
    simp_rw [Submodule.map_iSup]
    refine le_antisymm (iSup_le fun k ↦ iSup_le fun hkJ' ↦ ?_)
      (iSup_le fun _ ↦ iSup_le fun ⟨k, hkJ', hkj⟩ ↦ ?_)
    · rw [Submodule.map_comap_eq_of_le (T.range_subtype.symm ▸ hQle k)]
      exact le_iSup₂ (f := fun m (_ : m ∈ J) ↦ Q m) k.1 ⟨k, hkJ', rfl⟩
    · have hle := le_iSup₂ (f := fun m (_ : m ∈ J') ↦ (Q' m).map T.subtype) k hkJ'
      rw [Submodule.map_comap_eq_of_le (T.range_subtype.symm ▸ hQle k)] at hle
      exact hkj ▸ hle
  have hR_comap : R.comap T.subtype = ⨆ j : t, ⨆ (_ : j ∈ J'), Q' j := by
    rw [← hR_map, Submodule.comap_map_eq_of_injective T.subtype_injective]
  have hA₀''R : Disjoint A₀'' R ∧ A₀'' ⊔ R = T := by
    have h1 : Disjoint A₀' (R.comap T.subtype) := hR_comap ▸ hJ'.disjoint
    have h2 : A₀' ⊔ R.comap T.subtype = ⊤ := hR_comap ▸ hJ'.sup_eq_top
    refine ⟨disjoint_iff_inf_le.mpr fun z ⟨⟨⟨z', hzT⟩, hz', hzz'⟩, hzR⟩ ↦
      hzz' ▸ congrArg Subtype.val ((Submodule.mem_bot ℤ).mp (h1.le_bot
        ⟨hz', show (⟨z', hzT⟩ : T) ∈ R.comap T.subtype from by
          change z' ∈ R; rw [show z' = z from hzz']; exact hzR⟩)), ?_⟩
    have htopT : (⊤ : Submodule ℤ T).map T.subtype = T := by rw [Submodule.map_top, T.range_subtype]
    rw [← htopT, ← h2, Submodule.map_sup, Submodule.map_comap_eq_of_le (T.range_subtype.symm ▸ hRT)]
  have hNA₀'' : N ⊔ A₀'' = A' := by
    refine le_antisymm (sup_le (hNA₀.2 ▸ le_sup_left) ?_) (hNA₀.2 ▸ sup_le le_sup_left ?_)
    · rintro y ⟨w, ⟨⟨z, hzS⟩, hzA₀, rfl⟩, rfl⟩
      change ((φ ⟨z, hzS⟩ : T) : M) ∈ A'
      rw [(sub_add_cancel ((φ ⟨z, hzS⟩ : T) : M) z).symm]
      exact A'.add_mem (hNA₀.2 ▸ Submodule.mem_sup_left (hφ_sub ⟨z, hzS⟩))
        (hNA₀.2 ▸ Submodule.mem_sup_right hzA₀)
    · intro z hzA₀
      have hzs : z ∈ S := Submodule.mem_sup_left hzA₀
      rw [(by abel : z = ((φ ⟨z, hzs⟩ : T) : M) - (((φ ⟨z, hzs⟩ : T) : M) - z))]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right ⟨φ ⟨z, hzs⟩, Submodule.mem_map_of_mem hzA₀, rfl⟩)
        (Submodule.mem_sup_left (hφ_sub ⟨z, hzs⟩))
  refine ⟨J, disjoint_iff_inf_le.mpr fun r ⟨hrA', hrR⟩ ↦ ?_,
    codisjoint_iff_le_sup.mpr (top_le_iff.mpr (by
      rw [← hNA₀'', sup_assoc, hA₀''R.2, hNT.sup_eq_top]))⟩
  obtain ⟨n', hn', a, ha, hna⟩ := Submodule.mem_sup.mp (hNA₀'' ▸ hrA')
  have hnT : n' ∈ T := by
    have : r - a = n' := by rw [← hna, add_sub_cancel_right]
    exact this ▸ T.sub_mem (hRT hrR) (hA₀''R.2 ▸ Submodule.mem_sup_left ha)
  have hn0 : n' = 0 := (Submodule.mem_bot ℤ).mp (hNT.disjoint.le_bot ⟨hn', hnT⟩)
  exact hA₀''R.1.le_bot ⟨(by rw [← hna, hn0, zero_add] : r = a) ▸ ha, hrR⟩

/-- **Krull--Remak--Schmidt complement criterion**: given a primary decomposition
`C : κ → Subgroup G` of a finite abelian group `G`, a subgroup `A ≤ G` has a complement in `G` if
and only if there exists a subset `I ⊆ κ` such that the coordinate projection `A →* (∀ i : I, C i)`
is bijective. -/
theorem isComplement'_iff_exists_bijective_proj_pi {κ G : Type*} [CommGroup G] [Finite G]
    [Finite κ] {p : κ → ℕ} {C : κ → Subgroup G}
    (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤)
    (hC : ∀ i, (p i).Prime ∧ IsPGroup (p i) (C i) ∧ IsCyclic (C i) ∧ Nontrivial (C i))
    (A : Subgroup G) :
    (∃ B : Subgroup G, A.IsComplement' B) ↔
      ∃ I : Set κ, Function.Bijective ((piProjOfISupIndep hCi hCt I).comp A.subtype) := by
  constructor
  · rintro ⟨B, hAB⟩
    let o := Subgroup.toAddSubgroup.trans (AddSubgroup.toIntSubmodule (M := Additive G))
    let Q : κ → Submodule ℤ (Additive G) := fun i ↦ o (C i)
    have hQi : iSupIndep Q := hCi.map_orderIso o
    have hQt : (⨆ i, Q i) = ⊤ := by
      simp [Q, ← o.map_iSup, hCt]
    have hQind : ∀ i, TauCeti.IsIndecomposableModule ℤ (Q i) := fun i ↦ by
      rcases hC i with ⟨hpi, hpg, hcyc, hnt⟩
      have hindC := isIndecomposableModule_int_additive_of_isCyclic_isPGroup hpi hpg hcyc hnt
      let e₁ : Additive (C i) ≃ₗ[ℤ] AddSubgroup.toIntSubmodule (C i).toAddSubgroup := {
        toFun := fun x ↦ ⟨Additive.ofMul x.toMul.1, x.toMul.2⟩
        invFun := fun y ↦ Additive.ofMul ⟨Additive.toMul y.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
      }
      exact hindC.of_linearEquiv e₁
    have hAB' : IsCompl (o A) (o B) := by
      rw [isComplement'_iff_disjoint_and_sup_eq_top_krs] at hAB
      exact o.isCompl (isCompl_iff.mpr ⟨hAB.1, codisjoint_iff.mpr hAB.2⟩)
    obtain ⟨J, hJ⟩ := exists_isCompl_biSup_of_isCompl_aux (Nat.card (o A)) hQi hQt hQind rfl hAB'
    refine ⟨Jᶜ, (bijective_piProj_iff_isComplement'_biSup hCi hCt A Jᶜ).mpr ?_⟩
    have hR : o (⨆ j, ⨆ (_ : j ∉ Jᶜ), C j) = ⨆ j, ⨆ (_ : j ∈ J), Q j := by
      simp_rw [Set.notMem_compl_iff]
      simp [Q, o.map_iSup]
    rw [isComplement'_iff_disjoint_and_sup_eq_top_krs]
    have hcompl_G : IsCompl A (⨆ j, ⨆ (_ : j ∉ Jᶜ), C j) :=
      (o.isCompl_iff (x := A) (y := ⨆ j, ⨆ (_ : j ∉ Jᶜ), C j)).mpr (by rwa [hR])
    exact ⟨hcompl_G.disjoint, hcompl_G.sup_eq_top⟩
  · rintro ⟨I, hbij⟩
    exact ⟨⨆ j, ⨆ (_ : j ∉ I), C j, (bijective_piProj_iff_isComplement'_biSup hCi hCt A I).mp hbij⟩

end KRS

/-! ### Cyclic $p$-group common-complement criterion (`cor:pgrps`) -/

section CyclicPGroup

private theorem exists_singleton_bijective_proj_of_isCyclic {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {κ : Type*} [Finite κ] {q : κ → ℕ}
    {C : κ → Subgroup G} (hCi : iSupIndep C) (hCt : (⨆ i, C i) = ⊤)
    (hC : ∀ i, (q i).Prime ∧ IsPGroup (q i) (C i) ∧ IsCyclic (C i) ∧ Nontrivial (C i))
    {A : Subgroup G} (hcyc : IsCyclic A) (hnt : Nontrivial A) (hcompl : ∃ K, A.IsComplement' K) :
    ∃ j : κ, Function.Bijective (((Pi.evalMonoidHom (fun u ↦ C u) j).comp
      (mulEquivPiOfISupIndep hCi hCt).symm.toMonoidHom).comp A.subtype) := by
  classical
  obtain ⟨I, hbij⟩ := (isComplement'_iff_exists_bijective_proj_pi hCi hCt hC A).mp hcompl
  have hIne : I.Nonempty := by
    by_contra hI; rw [Set.not_nonempty_iff_eq_empty] at hI; subst hI
    have : Subsingleton (∀ u : (∅ : Set κ), C u.1) := ⟨fun _ _ ↦ funext fun u ↦ u.2.elim⟩
    have : Subsingleton A := (Equiv.ofBijective _ hbij).subsingleton
    exact false_of_nontrivial_of_subsingleton A
  obtain ⟨j₁, hj₁⟩ := hIne
  have huniq : ∀ j₂ ∈ I, j₂ = j₁ := fun j₂ hj₂ ↦ by
    by_contra hne
    let eI : A ≃* (∀ u : I, C u.1) := MulEquiv.ofBijective _ hbij
    let π₁₂ : (∀ u : I, C u.1) →* C j₁ × C j₂ :=
      ⟨⟨fun y ↦ (y ⟨j₁, hj₁⟩, y ⟨j₂, hj₂⟩), rfl⟩, fun _ _ ↦ rfl⟩
    have hsurj : Function.Surjective (π₁₂.comp eI.toMonoidHom) := fun ⟨x₁, x₂⟩ ↦ by
      let y : ∀ u : I, C u.1 := fun u ↦
        if h1 : u.1 = j₁ then h1 ▸ x₁ else if h2 : u.1 = j₂ then h2 ▸ x₂ else 1
      refine ⟨eI.symm y, Prod.ext ?_ ?_⟩
      · change (eI (eI.symm y)) ⟨j₁, hj₁⟩ = x₁; rw [eI.apply_symm_apply]; simp [y]
      · change (eI (eI.symm y)) ⟨j₂, hj₂⟩ = x₂; rw [eI.apply_symm_apply]; simp [y, hne]
    let _ : IsCyclic A := hcyc
    have hcyc_prod : IsCyclic (C j₁ × C j₂) := isCyclic_of_surjective _ hsurj
    let _ : Fact p.Prime := ⟨hp⟩
    have hp_dvd : ∀ j : κ, p ∣ Nat.card (C j) := fun j ↦ by
      obtain ⟨m, hm⟩ := (hG.to_subgroup (C j)).exists_card_eq
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, pow_zero] at hm; exact (Finite.one_lt_card_iff_nontrivial.mpr (hC j).2.2.2).ne' hm
      exact hm ▸ dvd_pow_self p hm_pos.ne'
    obtain ⟨x₁, hx₁⟩ := exists_prime_orderOf_dvd_card' p (hp_dvd j₁)
    obtain ⟨x₂, hx₂⟩ := exists_prime_orderOf_dvd_card' p (hp_dvd j₂)
    let ker_p := (powMonoidHom (α := C j₁ × C j₂) p).ker
    let S_p : Subgroup (C j₁ × C j₂) := (zpowers x₁).prod (zpowers x₂)
    have hS_le : S_p ≤ ker_p := fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ by
      obtain ⟨a, rfl⟩ := mem_zpowers_iff.mp hu; obtain ⟨b, rfl⟩ := mem_zpowers_iff.mp hv
      rw [MonoidHom.mem_ker, powMonoidHom_apply]; apply Prod.ext
      · change (x₁ ^ a) ^ p = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx₁, pow_orderOf_eq_one,
          one_zpow]
      · change (x₂ ^ b) ^ p = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx₂, pow_orderOf_eq_one,
          one_zpow]
    have hcard_S : Nat.card S_p = p * p := by
      rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
        Nat.card_zpowers, Nat.card_zpowers, hx₁, hx₂]
    have hcard_ker : Nat.card ker_p = p := by
      rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm,
        Nat.gcd_eq_left (by rw [Nat.card_prod]; exact dvd_mul_of_dvd_left (hp_dvd j₁) _)]
    have := Subgroup.card_le_of_le hS_le; rw [hcard_S, hcard_ker] at this; nlinarith [hp.one_lt]
  let e_sing : (∀ u : I, C u.1) ≃* C j₁ := ⟨⟨fun y ↦ y ⟨j₁, hj₁⟩, fun c u ↦ (huniq u.1 u.2) ▸ c,
    fun _ ↦ funext fun ⟨u, hu⟩ ↦ by obtain rfl : u = j₁ := huniq u hu; rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
  have hcomp : (((Pi.evalMonoidHom (fun u ↦ C u) j₁).comp
      (mulEquivPiOfISupIndep hCi hCt).symm.toMonoidHom).comp A.subtype) =
      e_sing.toMonoidHom.comp ((piProjOfISupIndep hCi hCt I).comp A.subtype) := by ext a; rfl
  exact ⟨j₁, by rw [hcomp]; exact e_sing.bijective.comp hbij⟩

private theorem exists_dot_ne_zero_of_finset_card_le {J : Type*} [Fintype J] [Nonempty J]
    {p : ℕ} (hp : p.Prime) (S : Finset (J → ZMod p)) (hS0 : ∀ v ∈ S, v ≠ 0) (hScard : S.card ≤ p) :
    ∃ a : J → ZMod p, a ≠ 0 ∧ ∀ v ∈ S, ∑ j : J, a j * v j ≠ 0 := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩; let _ : Fact p.Prime := ⟨hp⟩
  let φ (v : J → ZMod p) : (J → ZMod p) →+ ZMod p :=
    ⟨⟨fun a ↦ ∑ j : J, a j * v j, by simp⟩, fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]⟩
  have hsurj (v : J → ZMod p) (hv : v ≠ 0) : Function.Surjective (φ v) := fun y ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, v j₀ ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
    refine ⟨Pi.single j₀ (y * (v j₀)⁻¹), ?_⟩; simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single j₀ (fun _ _ hjn ↦ by rw [Pi.single_eq_of_ne hjn, zero_mul])
      (fun hj ↦ (hj (Finset.mem_univ j₀)).elim), Pi.single_eq_same, mul_assoc,
      inv_mul_cancel₀ hj₀, mul_one]
  have hcard_ker (v : J → ZMod p) (hv : v ≠ 0) : Nat.card (φ v).ker = p ^ (Fintype.card J - 1) := by
    have hmul := AddSubgroup.card_mul_index (φ v).ker
    rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (φ v) (hsurj v hv)).toEquiv, Nat.card_zmod, Nat.card_pi] at hmul
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ] at hmul
    exact Nat.mul_right_cancel hp.pos
      ((by rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos] :
        p ^ Fintype.card J = p ^ (Fintype.card J - 1) * p) ▸ hmul)
  let bad_ker (v : J → ZMod p) := (Finset.univ.filter fun a ↦ φ v a = 0).erase 0
  have hcard_bad_ker (v : J → ZMod p) (hv : v ≠ 0) :
      (bad_ker v).card = p ^ (Fintype.card J - 1) - 1 := by
    have hker_eq : (Finset.univ.filter fun a ↦ φ v a = 0).card = Nat.card (φ v).ker := by
      rw [← Fintype.card_subtype]; exact (Nat.card_eq_fintype_card (α := (φ v).ker)).symm
    dsimp only [bad_ker]; rw [Finset.card_erase_of_mem (by simp [φ]), hker_eq, hcard_ker v hv]
  let bad : Finset (J → ZMod p) := insert 0 (S.biUnion bad_ker)
  have hbad_lt : bad.card < Fintype.card (J → ZMod p) := by
    have h1 : bad.card ≤ 1 + (S.biUnion bad_ker).card :=
      (Finset.card_insert_le 0 _).trans (by omega)
    have h3 : ∑ v ∈ S, (bad_ker v).card = S.card * (p ^ (Fintype.card J - 1) - 1) := by
      rw [Finset.sum_congr rfl fun v hv ↦ hcard_bad_ker v (hS0 v hv), Finset.sum_const, smul_eq_mul]
    have hlt_arith : 1 + S.card * (p ^ (Fintype.card J - 1) - 1) < p ^ Fintype.card J := by
      calc 1 + S.card * (p ^ (Fintype.card J - 1) - 1)
          ≤ 1 + p * (p ^ (Fintype.card J - 1) - 1) := by gcongr
        _ < p + p * (p ^ (Fintype.card J - 1) - 1) := by have := hp.two_le; omega
        _ = p * (1 + (p ^ (Fintype.card J - 1) - 1)) := by ring
        _ = p ^ Fintype.card J := by
            rw [Nat.add_sub_cancel' (Nat.one_le_pow _ _ hp.pos), ← pow_succ',
              Nat.sub_add_cancel Fintype.card_pos]
    exact lt_of_le_of_lt (h1.trans (by gcongr; exact Finset.card_biUnion_le.trans h3.le))
      ((by simp : Fintype.card (J → ZMod p) = p ^ Fintype.card J) ▸ hlt_arith)
  obtain ⟨a, ha⟩ : (Finset.univ \ bad).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at hle; omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ Finset.mem_insert_self 0 _)
  exact ⟨a, ha0, fun v hv hdot ↦ ha (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨v, hv, Finset.mem_erase.mpr ⟨ha0, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdot⟩⟩⟩))⟩

private theorem card_sup_of_disjoint {G : Type*} [CommGroup G] {U V : Subgroup G}
    (hUV : Disjoint U V) : Nat.card ↥(U ⊔ V) = Nat.card U * Nat.card V := by
  let eUV : U × V ≃* ↥(U ⊔ V) := MulEquiv.ofBijective
    ((U.subtype.coprod V.subtype).codRestrict (U ⊔ V) fun ⟨u, v⟩ ↦
      mul_mem (mem_sup_left u.2) (mem_sup_right v.2))
    ⟨fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      have h1 : (u₁ : G) * v₁ = u₂ * v₂ := congrArg Subtype.val h
      have h2 : (u₂ : G)⁻¹ * u₁ = (v₂ : G) * (v₁ : G)⁻¹ := by
        calc (u₂ : G)⁻¹ * u₁ = (u₂ : G)⁻¹ * ((u₁ : G) * v₁) * (v₁ : G)⁻¹ := by group
          _ = (u₂ : G)⁻¹ * ((u₂ : G) * v₂) * (v₁ : G)⁻¹ := by rw [h1]
          _ = (v₂ : G) * (v₁ : G)⁻¹ := by group
      have hbot : ((u₂ : G)⁻¹ * u₁ : G) ∈ U ⊓ V :=
        ⟨U.mul_mem (U.inv_mem u₂.2) u₁.2, h2 ▸ V.mul_mem v₂.2 (V.inv_mem v₁.2)⟩
      rw [hUV.eq_bot, mem_bot] at hbot
      have hu : u₁ = u₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
      exact Prod.ext hu (Subtype.ext (by subst hu; simpa using h1)),
    fun ⟨_, hx⟩ ↦ let ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup.mp hx
      ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, Subtype.ext huv⟩⟩
  rw [← Nat.card_congr eUV.toEquiv, Nat.card_prod]

/-- **Cyclic $p$-group common-complement criterion**: if $A_1, \dots, A_t$
are complemented cyclic subgroups of equal order in a finite abelian $p$-group $G$ such that the
collection of order-$p$ subgroups $\{\Omega_1(A_i)\}$ has cardinality at most $p$, then
$A_1, \dots, A_t$ admit a common complement in $G$. -/
theorem commonComplements_nonempty_of_isPGroup_isCyclic {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {ι : Type*} [Finite ι] (A : ι → Subgroup G)
    (hcyc : ∀ i, IsCyclic (A i)) (hcard : ∀ i j, Nat.card (A i) = Nat.card (A j))
    (hcompl : ∀ i, ∃ K, (A i).IsComplement' K)
    (hrange : Nat.card (Set.range fun i ↦ (A i).ohm p 1) ≤ p) :
    (commonComplements A).Nonempty := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ isEmptyElim i⟩
  by_cases h1 : Nat.card (A i₀) ≤ 1
  · refine ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ ?_⟩
    have hbot : A i = ⊥ := Subgroup.card_eq_one.mp (by
      have : 0 < Nat.card (A i) := Nat.card_pos; have := hcard i i₀; omega)
    rw [hbot, isComplement'_iff_disjoint_and_sup_eq_top_krs]
    exact ⟨disjoint_bot_left, bot_sup_eq ⊤⟩
  push Not at h1; let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk_pos, hk_card⟩ : ∃ k : ℕ, 1 ≤ k ∧ Nat.card (A i₀) = p ^ k := by
    obtain ⟨k, hk⟩ := (hG.to_subgroup (A i₀)).exists_card_eq
    exact ⟨k, Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, pow_zero] at hk; omega, hk⟩
  have hcard_all : ∀ i, Nat.card (A i) = p ^ k := fun i ↦ (hcard i i₀).trans hk_card
  have hnt_all : ∀ i, Nontrivial (A i) := fun i ↦
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard_all i, ← hk_card]; exact h1)
  obtain ⟨κ, _, q, C, hCi, hCt, hC⟩ := exists_iSupIndep_isCyclic_isPGroup_eq_top G
  let e := mulEquivPiOfISupIndep hCi hCt
  choose j hj_bij using fun i ↦ exists_singleton_bijective_proj_of_isCyclic hp hG hCi hCt hC
    (hcyc i) (hnt_all i) (hcompl i)
  let J : Set κ := Set.range j; let _ : Fintype J := Fintype.ofFinite J
  let _ : Nonempty J := ⟨⟨j i₀, ⟨i₀, rfl⟩⟩⟩
  let H : Subgroup G := ⨆ u, ⨆ (_ : u ∉ Jᶜ), C u
  let K : Subgroup G := ⨆ v, ⨆ (_ : v ∉ J), C v
  have hHK : H.IsComplement' K := isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr
    ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxH, hxK⟩ ↦ by
      change x ∈ ⨆ u, ⨆ (_ : u ∉ Jᶜ), C u at hxH; change x ∈ ⨆ v, ⨆ (_ : v ∉ J), C v at hxK
      rw [mem_biSup_compl_iff hCi hCt Jᶜ] at hxH; rw [mem_biSup_compl_iff hCi hCt J] at hxK
      have he1 : e.symm x = 1 := funext fun u ↦ by by_cases hu : u ∈ J; exacts [hxK u hu, hxH u hu]
      exact mem_bot.mpr (e.symm.injective (by simpa using he1))),
     eq_top_iff.mpr fun g _ ↦ by
      let gH : G := e fun u ↦ if u ∈ J then e.symm g u else 1
      let gK : G := e fun u ↦ if u ∈ J then 1 else e.symm g u
      have hgH : gH ∈ H := (mem_biSup_compl_iff hCi hCt Jᶜ gH).mpr fun u hu ↦ by
        dsimp only [gH]; rw [e.symm_apply_apply]; simp [show u ∉ J from hu]
      have hgK : gK ∈ K := (mem_biSup_compl_iff hCi hCt J gK).mpr fun u hu ↦ by
        dsimp only [gK]; rw [e.symm_apply_apply]; simp [hu]
      have hmul : gH * gK = g := e.symm.injective (funext fun u ↦ by
        dsimp only [gH, gK]; rw [map_mul, Pi.mul_apply, e.symm_apply_apply, e.symm_apply_apply]
        split_ifs <;> simp)
      exact hmul ▸ mul_mem (mem_sup_left hgH) (mem_sup_right hgK)⟩
  let eH_pi : H ≃* (∀ u : J, C u.1) := MulEquiv.ofBijective
    ((piProjOfISupIndep hCi hCt J).comp H.subtype)
    ((bijective_piProj_iff_isComplement'_biSup hCi hCt H J).mpr hHK)
  let π_H : G →* H := eH_pi.symm.toMonoidHom.comp (piProjOfISupIndep hCi hCt J)
  have hπH_on_H (h : H) : π_H (h : G) = h := eH_pi.symm_apply_apply h
  have hπH_on_K {x : G} (hx : x ∈ K) : π_H x = 1 := by
    have hp1 : piProjOfISupIndep hCi hCt J x = 1 :=
      funext fun u ↦ (mem_biSup_compl_iff hCi hCt J x).mp hx u.1 u.2
    change eH_pi.symm (piProjOfISupIndep hCi hCt J x) = 1; rw [hp1, map_one]
  have hπH_inj (i : ι) : Function.Injective (π_H.comp (A i).subtype) := fun a₁ a₂ ha ↦
    (hj_bij i).1 <| by
      have h1 := congrArg (fun z : H ↦ (eH_pi z) (⟨j i, ⟨i, rfl⟩⟩ : J)) ha
      simpa [π_H, eH_pi] using h1
  have hCu_card (u : J) : Nat.card (C u.1) = p ^ k := by
    obtain ⟨i, hi⟩ := u.2; rw [← hi, ← hcard_all i]
    exact (Nat.card_congr (Equiv.ofBijective _ (hj_bij i))).symm
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let eH : Additive H ≃+ (J → ZMod (p ^ k)) := (MulEquiv.toAdditive eH_pi).trans
    (AddEquiv.piCongrRight fun u : J ↦
      (zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.2 (hC u.1).2.2.1)).symm.trans
        (ZMod.ringEquivCongr (by rw [Nat.card_congr Additive.toMul, hCu_card u])).toAddEquiv)
  have hohm_card (i : ι) : Nat.card ((A i).ohm p 1) = p := by
    let P_ker := (powMonoidHom (α := A i) p).ker
    have hP_card : Nat.card P_ker = p := by
      have : IsCyclic (A i) := hcyc i
      rw [IsCyclic.card_powMonoidHom_ker, hcard_all i, Nat.gcd_comm,
        Nat.gcd_eq_left (dvd_pow_self p (by omega))]
    have hmap : P_ker.map (A i).subtype = (A i).ohm p 1 := by
      ext x; rw [Subgroup.mem_map, Subgroup.mem_ohm_iff_pow_eq_one]
      refine ⟨fun ⟨⟨_, ha⟩, hpa, hax⟩ ↦ ⟨hax ▸ ha, ?_⟩,
        fun ⟨hx, hxp⟩ ↦ ⟨⟨x, hx⟩, by
          rw [MonoidHom.mem_ker, powMonoidHom_apply, Subtype.ext_iff]
          simpa [pow_one] using hxp, rfl⟩⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hpa
      have hpa' : (⟨_, ha⟩ : A i) ^ p = 1 := hpa
      simpa [pow_one, ← hax] using congrArg Subtype.val hpa'
    exact hmap ▸ (Nat.card_congr (Subgroup.equivMapOfInjective P_ker (A i).subtype
      (A i).subtype_injective).symm.toEquiv).trans hP_card
  let gen_ohm (i : ι) :
      {g : G // g ∈ (A i).ohm p 1 ∧ g ≠ 1 ∧ (A i).ohm p 1 = Subgroup.zpowers g} :=
    let _ : Nontrivial ((A i).ohm p 1) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hohm_card i]; exact hp.one_lt)
    let g₀ := Classical.choose (exists_ne (1 : (A i).ohm p 1))
    have hg₀ : g₀.1 ≠ 1 :=
      fun h ↦ Classical.choose_spec (exists_ne (1 : (A i).ohm p 1)) (Subtype.ext h)
    have hord : orderOf g₀.1 = p := ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr hg₀)).mp
      (orderOf_dvd_of_pow_eq_one (by simpa [pow_one] using
        (Subgroup.mem_ohm_iff_pow_eq_one.mp g₀.2).2))).symm
    ⟨g₀.1, g₀.2, hg₀, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g₀.2)
      (by rw [Nat.card_zpowers, hord, hohm_card i])).symm⟩
  let x_vec (i : ι) : J → ZMod (p ^ k) := eH (Additive.ofMul (π_H (gen_ohm i).1))
  let v_vec (i : ι) : J → ZMod p := fun u ↦ (((x_vec i u).val / p ^ (k - 1) : ℕ) : ZMod p)
  have hx_mul_v (i : ι) (u : J) :
      x_vec i u = (((v_vec i u).val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
    have hpow_g : (gen_ohm i).1 ^ p = 1 := by
      simpa [pow_one] using (Subgroup.mem_ohm_iff_pow_eq_one.mp (gen_ohm i).2.1).2
    have hpx : p • x_vec i u = 0 := congrFun (by
      change p • eH (Additive.ofMul (π_H (gen_ohm i).1)) = 0
      rw [← map_nsmul, ← ofMul_pow, ← map_pow, hpow_g, map_one, ofMul_one, map_zero]) u
    have hpow_split : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    have hdvd : p ^ (k - 1) ∣ (x_vec i u).val := (Nat.mul_dvd_mul_iff_left hp.pos).mp
      ((dvd_of_eq hpow_split).trans (by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
        exact hpx))
    have hq_lt : (x_vec i u).val / p ^ (k - 1) < p := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
      (by have hlt := (by rw [hpow_split]; exact ZMod.val_lt (x_vec i u) :
            (x_vec i u).val < p * p ^ (k - 1)); linarith)
    have hv_val : (v_vec i u).val = (x_vec i u).val / p ^ (k - 1) := by
      dsimp only [v_vec]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
    rw [hv_val, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
  have hv_ne (i : ι) : v_vec i ≠ 0 := fun hv0 ↦ by
    have hx0 : x_vec i = 0 := funext fun u ↦ by
      have hu0 : v_vec i u = 0 := congrFun hv0 u
      rw [hx_mul_v i u, hu0, ZMod.val_zero, zero_mul, Nat.cast_zero]; rfl
    have h1 : (⟨(gen_ohm i).1, Subgroup.ohm_le_self (gen_ohm i).2.1⟩ : A i) = 1 :=
      (hπH_inj i) (by
        simpa using Additive.ofMul.injective (eH.injective (by simpa [x_vec] using hx0)))
    exact (gen_ohm i).2.2.1 (congrArg Subtype.val h1)
  let R₀ := Set.range (fun i : ι ↦ (A i).ohm p 1); let _ : Fintype R₀ := Fintype.ofFinite R₀
  let rep (r : R₀) : ι := Classical.choose r.2
  let S : Finset (J → ZMod p) := Finset.univ.image (fun r : R₀ ↦ v_vec (rep r))
  obtain ⟨a, ha0, ha_dot⟩ := exists_dot_ne_zero_of_finset_card_le hp S
    (fun _ hw ↦ let ⟨r, _, hwr⟩ := Finset.mem_image.mp hw; hwr ▸ hv_ne (rep r))
    (Finset.card_image_le.trans (by simpa [← Nat.card_eq_fintype_card] using hrange))
  let F : (J → ZMod (p ^ k)) →+ ZMod (p ^ k) :=
    ⟨⟨fun x ↦ ∑ u : J, ((a u).val : ZMod (p ^ k)) * x u, by simp⟩,
     fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]⟩
  have hF_surj : Function.Surjective F := fun y ↦ by
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : J, a u₀ ≠ 0 := by by_contra h0; push Not at h0; exact ha0 (funext h0)
    have hpos : 0 < (a u₀).val := Nat.pos_of_ne_zero fun h0 ↦ hu₀
      (by rw [← ZMod.natCast_zmod_val (a u₀), h0, Nat.cast_zero])
    let u_unit := ZMod.unitOfCoprime (a u₀).val
      ((hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt _))).symm.pow_right k)
    refine ⟨Pi.single u₀ (u_unit⁻¹ * y), ?_⟩; simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hval : ((a u₀).val : ZMod (p ^ k)) = (u_unit : ZMod (p ^ k)) := rfl
    rw [Finset.sum_eq_single u₀ (fun _ _ hun ↦ by rw [Pi.single_eq_of_ne hun, mul_zero])
      (fun hu ↦ (hu (Finset.mem_univ u₀)).elim), Pi.single_eq_same, hval,
      ← mul_assoc, Units.mul_inv, one_mul]
  let F_mult : H →* Multiplicative (ZMod (p ^ k)) :=
    AddMonoidHom.toMultiplicative (F.comp eH.toAddMonoidHom)
  let L : Subgroup H := F_mult.ker
  have hL_card : Nat.card L * p ^ k = (p ^ k) ^ Fintype.card J := by
    have hF_surj' : Function.Surjective F_mult := fun z ↦
      let ⟨x, hx⟩ := hF_surj z.toAdd; ⟨Additive.toMul (eH.symm x), by
        change Multiplicative.ofAdd (F (eH (Additive.ofMul (Additive.toMul (eH.symm x))))) = z
        simp [hx]⟩
    have hmul := Subgroup.card_mul_index L
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective F_mult
      hF_surj').toEquiv] at hmul
    change Nat.card L * Nat.card (ZMod (p ^ k)) = Nat.card H at hmul
    rw [Nat.card_zmod, Nat.card_congr (Additive.ofMul.trans eH.toEquiv), Nat.card_pi] at hmul
    simpa [Nat.card_zmod] using hmul
  have hL_disj (i : ι) : Disjoint L ((A i).map π_H) := disjoint_iff.mpr <| eq_bot_iff.mpr
    fun y ⟨hyL, hyA⟩ ↦ by
      by_contra hy1; obtain ⟨_, hm⟩ := (hG.to_subgroup H) y
      obtain ⟨t, ht_pos, ht_eq⟩ : ∃ t, 1 ≤ t ∧ orderOf y = p ^ t := by
        obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hm)
        exact ⟨t, Nat.pos_of_ne_zero fun ht0 ↦
          hy1 (orderOf_eq_one_iff.mp (by simpa [ht0] using ht)), ht⟩
      let z : H := y ^ (p ^ (t - 1))
      have hz_ord : orderOf z = p := by
        dsimp only [z]; rw [orderOf_pow' y (pow_ne_zero _ hp.ne_zero), ht_eq,
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le t 1)),
          (by rw [← pow_succ', Nat.sub_add_cancel ht_pos] : p ^ t = p * p ^ (t - 1)),
          Nat.mul_div_left _ (pow_pos hp.pos _)]
      have hz1 : z ≠ 1 := orderOf_eq_one_iff.not.mp (hz_ord.symm ▸ hp.ne_one)
      obtain ⟨w, hwA, hzw⟩ := Subgroup.pow_mem _ hyA (p ^ (t - 1))
      have hwp : w ^ p = 1 := by
        have hw1 : (⟨w, hwA⟩ : A i) ^ p = 1 := hπH_inj i <| by
          rw [map_pow, map_one]; change (π_H w) ^ p = 1; rw [hzw]
          exact show z ^ p = 1 from hz_ord ▸ pow_orderOf_eq_one z
        simpa [Subtype.ext_iff] using hw1
      let r : R₀ := ⟨(A i).ohm p 1, ⟨i, rfl⟩⟩
      have hrep : (A (rep r)).ohm p 1 = r.1 := Classical.choose_spec r.2
      have hwohm_r : w ∈ (A (rep r)).ohm p 1 := hrep.symm ▸
        Subgroup.mem_ohm_iff_pow_eq_one.mpr ⟨hwA, by simpa [pow_one] using hwp⟩
      rw [(gen_ohm (rep r)).2.2.2, Subgroup.mem_zpowers_iff] at hwohm_r; obtain ⟨c, rfl⟩ := hwohm_r
      have hc_ndvd : ¬ (p : ℤ) ∣ c := fun ⟨q₀, hq₀⟩ ↦ hz1 <| by
        have hpow_r : (gen_ohm (rep r)).1 ^ p = 1 := by
          simpa [pow_one] using (Subgroup.mem_ohm_iff_pow_eq_one.mp (gen_ohm (rep r)).2.1).2
        rw [hq₀, zpow_mul, zpow_natCast, hpow_r, one_zpow, map_one] at hzw; exact hzw.symm
      have hFz0 : F (eH (Additive.ofMul z)) = 0 := MonoidHom.mem_ker.mp (L.pow_mem hyL _)
      dsimp only [z] at hFz0; rw [← hzw, map_zpow, ofMul_zpow, map_zsmul, map_zsmul] at hFz0
      have hFx : F (x_vec (rep r)) =
          (((∑ u : J, (a u).val * (v_vec (rep r) u).val) * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := by
        simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_congr rfl (fun u _ ↦ by
            rw [hx_mul_v (rep r) u, ← Nat.cast_mul, ← mul_assoc]),
          ← Nat.cast_sum, Finset.sum_mul]
      rw [hFx] at hFz0
      have hcz_div : ((p ^ k : ℕ) : ℤ) ∣
          c * (((∑ u : J, (a u).val * (v_vec (rep r) u).val) * p ^ (k - 1) : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa [zsmul_eq_mul] using hFz0
      have hpow_split : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast (show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk_pos])
      have hp_div : (p : ℤ) ∣ c * ((∑ u : J, (a u).val * (v_vec (rep r) u).val : ℕ) : ℤ) :=
        (Int.mul_dvd_mul_iff_right (Int.natCast_pos.mpr (pow_pos hp.pos _)).ne').mp <| by
          rw [show (c * ((∑ u : J, (a u).val * (v_vec (rep r) u).val : ℕ) : ℤ)) *
              ((p ^ (k - 1) : ℕ) : ℤ) =
            c * (((∑ u : J, (a u).val * (v_vec (rep r) u).val) * p ^ (k - 1) : ℕ) : ℤ) by
              push_cast; ring]
          exact hpow_split ▸ hcz_div
      have hp_nat : p ∣ c.natAbs * (∑ u : J, (a u).val * (v_vec (rep r) u).val) := by
        have h1 := Int.natCast_dvd.mp hp_div; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      rcases hp.dvd_mul.mp hp_nat with hc | hsum_p
      · exact hc_ndvd (Int.natCast_dvd.mpr hc)
      · exact ha_dot (v_vec (rep r)) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
          (by rw [← ZMod.natCast_eq_zero_iff] at hsum_p; simpa using hsum_p)
  let M : Subgroup G := L.map H.subtype ⊔ K; refine ⟨M, mem_commonComplements_iff.mpr fun i ↦ ?_⟩
  refine isComplement'_of_card_mul_and_disjoint ?_ (disjoint_iff.mpr <| eq_bot_iff.mpr
    fun g ⟨hgA, hgM⟩ ↦ ?_)
  · have hcard_LK : Nat.card M = Nat.card L * Nat.card K := by
      rw [← Nat.card_congr
        (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm.toEquiv]
      exact card_sup_of_disjoint ((hHK.disjoint).mono_left (Subgroup.map_subtype_le L))
    have hcard_H : Nat.card H = (p ^ k) ^ Fintype.card J := by
      rw [Nat.card_congr (Additive.ofMul.trans eH.toEquiv), Nat.card_pi]; simp
    rw [hcard_LK, hcard_all i, ← mul_assoc, mul_comm (p ^ k) (Nat.card L), hL_card,
      ← hcard_H, hHK.card_mul_card]
  · obtain ⟨_, ⟨l, hlL, rfl⟩, _, hk'K, hlk⟩ := Subgroup.mem_sup.mp hgM
    simp only [coe_subtype] at hlk
    have hπ_in : π_H g ∈ L ⊓ (A i).map π_H :=
      ⟨(by rw [← hlk, map_mul, hπH_on_H l, hπH_on_K hk'K, mul_one] : π_H g = l) ▸ hlL,
        ⟨g, hgA, rfl⟩⟩
    rw [(hL_disj i).eq_bot, mem_bot] at hπ_in
    exact mem_bot.mpr (congrArg Subtype.val ((hπH_inj i) (by simpa using hπ_in :
      (π_H.comp (A i).subtype) ⟨g, hgA⟩ = (π_H.comp (A i).subtype) 1)))

end CyclicPGroup

/-! ### Main common-complement theorem (`Thm:A`) -/

section MainComplementTheorem

private theorem commonComplements_nonempty_of_isPGroup_iso_aux :
    ∀ (n : ℕ) {G : Type*} [CommGroup G] [Finite G] {p : ℕ}, p.Prime →
      IsPGroup p G → ∀ {ι : Type*} [Finite ι] (A : ι → Subgroup G),
      (∀ i, ∃ K, (A i).IsComplement' K) → (∀ i j, Nonempty (A i ≃* A j)) →
      (∀ i, Nat.card (A i) = n) → Nat.card ι ≤ p →
      (commonComplements A).Nonempty := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ p hp hG ι _ A hcompl hiso hcard hι
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ isEmptyElim i⟩
  by_cases hn : n ≤ 1
  · refine ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ ?_⟩
    have hAi : Nat.card (A i) = 1 := by
      have : 0 < Nat.card (A i) := Nat.card_pos; have := hcard i; omega
    rw [Subgroup.card_eq_one.mp hAi, isComplement'_iff_disjoint_and_sup_eq_top_krs]
    exact ⟨disjoint_bot_left, bot_sup_eq ⊤⟩
  push Not at hn
  by_cases hcyc : IsCyclic (A i₀)
  · have hrange : Nat.card (Set.range fun i ↦ (A i).ohm p 1) ≤ p := hι.trans' <| by
      rw [show (Set.range fun i ↦ (A i).ohm p 1) = (fun i ↦ (A i).ohm p 1) '' Set.univ from
        Set.image_univ.symm]
      exact (Nat.card_image_le (Set.toFinite Set.univ)).trans_eq (Nat.card_congr (Equiv.Set.univ ι))
    exact commonComplements_nonempty_of_isPGroup_isCyclic hp hG A
      (fun i ↦ let ⟨e⟩ := hiso i₀ i; isCyclic_of_surjective e e.surjective)
      (fun i j ↦ (hcard i).trans (hcard j).symm) hcompl hrange
  · obtain ⟨x, hx⟩ :=
      Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A i₀))
    let C₀ : Subgroup (A i₀) := Subgroup.zpowers x
    have hC₀_card : Nat.card C₀ = Monoid.exponent (A i₀) := by rw [Nat.card_zpowers, hx]
    have hnt_Ai₀ : Nontrivial (A i₀) := Finite.one_lt_card_iff_nontrivial.mp (hcard i₀ ▸ hn)
    have hC₀_gt1 : 1 < Nat.card C₀ := hC₀_card ▸ Monoid.one_lt_exponent
    have hC₀_lt : Nat.card C₀ < n := lt_of_le_of_ne
      (hcard i₀ ▸ by simpa using Subgroup.card_le_of_le (le_top : C₀ ≤ ⊤)) fun heq ↦ hcyc <| by
        let e_top := (MulEquiv.subgroupCongr
          (Subgroup.eq_top_of_card_eq C₀ (heq.trans (hcard i₀).symm))).trans Subgroup.topEquiv
        exact isCyclic_of_surjective e_top.toMonoidHom e_top.surjective
    have hC₀_add_card : Nat.card C₀.toAddSubgroup = AddMonoid.exponent (Additive (A i₀)) := by
      have he1 : C₀ ≃ C₀.toAddSubgroup := ⟨fun z ↦ ⟨Additive.ofMul z.1, z.2⟩,
        fun z ↦ ⟨Additive.toMul z.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_congr he1, hC₀_card]
      exact (Monoid.exponent_eq_of_mulEquiv (MulEquiv.refl (A i₀))).trans rfl
    have hC₀_add_cyc : IsAddCyclic C₀.toAddSubgroup :=
      isAddCyclic_additive_iff.mpr (isCyclic_zpowers x)
    obtain ⟨D₀_add, hCD_add⟩ :=
      AddCommGroup.exists_isCompl_of_isAddCyclic_card_eq_exponent hC₀_add_cyc hC₀_add_card
    let D₀ : Subgroup (A i₀) := Subgroup.toAddSubgroup.symm D₀_add
    have hCD₀ : IsCompl C₀ D₀ :=
      Subgroup.toAddSubgroup.isCompl_iff.mpr (by simpa [D₀] using hCD_add)
    have hCD₀_compl : C₀.IsComplement' D₀ :=
      isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr ⟨hCD₀.disjoint, hCD₀.sup_eq_top⟩
    have hD₀_lt : Nat.card D₀ < n := by
      have hmul : Nat.card C₀ * Nat.card D₀ = n := by rw [hCD₀_compl.card_mul_card, hcard i₀]
      have hpos : 0 < Nat.card D₀ := Nat.card_pos; nlinarith
    let e_iso (i : ι) : A i₀ ≃* A i := Classical.choice (hiso i₀ i)
    let A₁ (i : ι) : Subgroup G := (C₀.map (e_iso i).toMonoidHom).map (A i).subtype
    let A₂ (i : ι) : Subgroup G := (D₀.map (e_iso i).toMonoidHom).map (A i).subtype
    let e₁ (i : ι) : C₀ ≃* A₁ i :=
      (Subgroup.equivMapOfInjective C₀ (e_iso i).toMonoidHom (e_iso i).injective).trans
        (Subgroup.equivMapOfInjective _ (A i).subtype (A i).subtype_injective)
    let e₂ (i : ι) : D₀ ≃* A₂ i :=
      (Subgroup.equivMapOfInjective D₀ (e_iso i).toMonoidHom (e_iso i).injective).trans
        (Subgroup.equivMapOfInjective _ (A i).subtype (A i).subtype_injective)
    have hA₁₂ (i : ι) : Disjoint (A₁ i) (A₂ i) ∧ A₁ i ⊔ A₂ i = A i := by
      let φ : A i₀ →* G := (A i).subtype.comp (e_iso i).toMonoidHom
      have hφ_inj : Function.Injective φ := (A i).subtype_injective.comp (e_iso i).injective
      have h1 : A₁ i = C₀.map φ := by dsimp only [A₁, φ]; rw [← Subgroup.map_map]
      have h2 : A₂ i = D₀.map φ := by dsimp only [A₂, φ]; rw [← Subgroup.map_map]
      refine ⟨by rw [disjoint_iff, h1, h2, ← Subgroup.map_inf C₀ D₀ φ hφ_inj,
          hCD₀.inf_eq_bot, Subgroup.map_bot], ?_⟩
      rw [h1, h2, ← Subgroup.map_sup, hCD₀.sup_eq_top, Subgroup.map_top]; ext g
      simp only [φ, MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply, coe_subtype]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e_iso i a).2, fun hg ↦ ⟨(e_iso i).symm ⟨g, hg⟩, by simp⟩⟩
    have hcompl_A₁ : ∀ i, ∃ K', (A₁ i).IsComplement' K' := fun i ↦ by
      obtain ⟨Ki, hKi⟩ := hcompl i; rw [isComplement'_iff_disjoint_and_sup_eq_top_krs] at hKi
      refine ⟨A₂ i ⊔ Ki, isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr ⟨disjoint_iff.mpr
        (eq_bot_iff.mpr fun z ⟨hz1, hz2K⟩ ↦ ?_), by rw [← sup_assoc, (hA₁₂ i).2, hKi.2]⟩⟩
      obtain ⟨a₂, ha₂, k, hk, hak⟩ := Subgroup.mem_sup.mp hz2K
      have hkA : k ∈ A i := (show k = a₂⁻¹ * z by rw [← hak]; group) ▸ (A i).mul_mem
        ((A i).inv_mem ((hA₁₂ i).2 ▸ mem_sup_right ha₂)) ((hA₁₂ i).2 ▸ mem_sup_left hz1)
      exact (hA₁₂ i).1.le_bot ⟨hz1, (by rw [← hak, mem_bot.mp (hKi.1.le_bot ⟨hkA, hk⟩),
        mul_one] : z = a₂) ▸ ha₂⟩
    obtain ⟨H, hH⟩ := ih (Nat.card C₀) hC₀_lt hp hG A₁ hcompl_A₁
      (fun i j ↦ ⟨(e₁ i).symm.trans (e₁ j)⟩) (fun i ↦ Nat.card_congr (e₁ i).symm.toEquiv) hι
    let B (i : ι) : Subgroup H := (A i).subgroupOf H
    have hA₁H_compl (i : ι) : Disjoint (A₁ i) (A i ⊓ H) ∧ A₁ i ⊔ (A i ⊓ H) = A i := by
      have hHi := mem_commonComplements_iff_disjoint_and_sup_eq_top.mp hH i
      refine ⟨hHi.1.symm.mono_right inf_le_right,
        le_antisymm (sup_le ((hA₁₂ i).2 ▸ le_sup_left) inf_le_left) fun a ha ↦ ?_⟩
      obtain ⟨h, hh, a₁, ha₁, hha⟩ := Subgroup.mem_sup.mp (hHi.2 ▸ mem_top a)
      have hhA : h ∈ A i := (show h = a * a₁⁻¹ by rw [← hha]; group) ▸
        (A i).mul_mem ha ((A i).inv_mem ((hA₁₂ i).2 ▸ mem_sup_left ha₁))
      rw [← hha, mul_comm]; exact mul_mem (mem_sup_left ha₁) (mem_sup_right ⟨hhA, hh⟩)
    have isCompl_sub_Ai : ∀ {i : ι} {X Y : Subgroup G},
        Disjoint X Y → X ≤ A i → Y ≤ A i → X ⊔ Y = A i →
        (X.subgroupOf (A i)).IsComplement' (Y.subgroupOf (A i)) := fun {i X Y} hXY hXA hYA hsup ↦
      isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr
        ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨_, _⟩ ⟨hz1, hz2⟩ ↦
          Subtype.ext (mem_bot.mp (hXY.le_bot ⟨hz1, hz2⟩))),
        eq_top_iff.mpr fun ⟨a, haA⟩ _ ↦ by
          obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup.mp (hsup.symm ▸ haA)
          rw [show (⟨a, haA⟩ : A i) = ⟨u, hXA hu⟩ * ⟨v, hYA hv⟩ from Subtype.ext huv.symm]
          exact mul_mem (mem_sup_left hu) (mem_sup_right hv)⟩
    have hB_iso (i : ι) : Nonempty (B i ≃* D₀) := by
      have hU₁₂ := isCompl_sub_Ai (hA₁₂ i).1 ((hA₁₂ i).2 ▸ le_sup_left)
        ((hA₁₂ i).2 ▸ le_sup_right) (hA₁₂ i).2
      have hU₁H := isCompl_sub_Ai (hA₁H_compl i).1 ((hA₁₂ i).2 ▸ le_sup_left) inf_le_left
        (hA₁H_compl i).2
      let eB_UH : B i ≃* (A i ⊓ H).subgroupOf (A i) :=
        ⟨⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, ⟨x.2, x.1.2⟩⟩, fun y ↦ ⟨⟨y.1.1, y.2.2⟩, y.2.1⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      exact ⟨eB_UH.trans ((hU₁H.symm.QuotientMulEquiv.symm.trans hU₁₂.symm.QuotientMulEquiv).trans
        ((Subgroup.subgroupOfEquivOfLe ((hA₁₂ i).2 ▸ le_sup_right)).trans (e₂ i).symm))⟩
    have hB_compl (i : ι) : ∃ L', (B i).IsComplement' L' := by
      obtain ⟨Ki, hKi⟩ := hcompl i; rw [isComplement'_iff_disjoint_and_sup_eq_top_krs] at hKi
      refine ⟨(A₁ i ⊔ Ki).subgroupOf H, isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr
        ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨z, hzH⟩ ⟨hzB, hzL⟩ ↦ ?_),
        eq_top_iff.mpr fun ⟨h, hhH⟩ _ ↦ ?_⟩⟩
      · obtain ⟨a₁, ha₁, k, hk, hak⟩ := Subgroup.mem_sup.mp (mem_subgroupOf.mp hzL)
        change a₁ * k = z at hak
        have hkA : k ∈ A i := (show k = a₁⁻¹ * z by rw [← hak]; group) ▸
          (A i).mul_mem ((A i).inv_mem ((hA₁₂ i).2 ▸ mem_sup_left ha₁)) (mem_subgroupOf.mp hzB)
        have hza₁ : z = a₁ := by rw [← hak, mem_bot.mp (hKi.1.le_bot ⟨hkA, hk⟩), mul_one]
        exact Subtype.ext (mem_bot.mp
          ((mem_commonComplements_iff_disjoint_and_sup_eq_top.mp hH i).1.le_bot ⟨hzH, hza₁ ▸ ha₁⟩))
      · have htop_G : (A i ⊓ H) ⊔ (A₁ i ⊔ Ki) = ⊤ := by
          rw [← sup_assoc, sup_comm (A i ⊓ H) (A₁ i), (hA₁H_compl i).2, hKi.2]
        obtain ⟨x, hxAH, y, hyL, hxy⟩ := Subgroup.mem_sup.mp (htop_G ▸ mem_top h)
        have hyH : y ∈ H :=
          (show y = x⁻¹ * h by rw [← hxy]; group) ▸ H.mul_mem (H.inv_mem hxAH.2) hhH
        rw [show (⟨h, hhH⟩ : H) = ⟨x, hxAH.2⟩ * ⟨y, hyH⟩ from Subtype.ext hxy.symm]
        exact mul_mem (mem_sup_left hxAH.1) (mem_sup_right hyL)
    obtain ⟨K, hK⟩ := ih (Nat.card D₀) hD₀_lt hp (hG.to_subgroup H) B hB_compl
      (fun i j ↦ ⟨(hB_iso i).some.trans (hB_iso j).some.symm⟩)
      (fun i ↦ Nat.card_congr (hB_iso i).some.toEquiv) hι
    refine ⟨K.map H.subtype, mem_commonComplements_iff.mpr fun i ↦ ?_⟩
    rw [isComplement'_iff_disjoint_and_sup_eq_top_krs]
    have hKi := mem_commonComplements_iff_disjoint_and_sup_eq_top.mp hK i
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxA, k, hkK, hkx⟩ ↦ by
        rw [coe_subtype] at hkx
        have hkB : k ∈ B i := mem_subgroupOf.mpr (hkx.symm ▸ hxA)
        exact mem_bot.mpr (hkx.symm.trans
          (congrArg Subtype.val (mem_bot.mp (hKi.1.le_bot ⟨hkK, hkB⟩))))),
      eq_top_iff.mpr fun g _ ↦ ?_⟩
    obtain ⟨h, hhH, a₁, ha₁, hha⟩ := Subgroup.mem_sup.mp
      ((mem_commonComplements_iff_disjoint_and_sup_eq_top.mp hH i).2 ▸ mem_top g)
    obtain ⟨k, hkK, b, hbB, hkb⟩ := Subgroup.mem_sup.mp (hKi.2 ▸ mem_top (⟨h, hhH⟩ : H))
    have hkb_G : (k : G) * (b : G) = h := congrArg Subtype.val hkb
    have hgb : g = (b * a₁) * k := by
      calc g = h * a₁ := hha.symm
        _ = ((k : G) * b) * a₁ := by rw [hkb_G]
        _ = (b * a₁) * k := by ac_rfl
    exact hgb ▸ mul_mem (mem_sup_left ((A i).mul_mem (mem_subgroupOf.mp hbB)
      ((hA₁₂ i).2 ▸ mem_sup_left ha₁))) (mem_sup_right ⟨k, hkK, rfl⟩)

private def subgroupOfPrimaryEquiv {G : Type*} [CommGroup G] (A : Subgroup G) (p : ℕ) :
    ↥(A.subgroupOf (CommGroup.primaryComponent G p)) ≃* CommGroup.primaryComponent A p :=
  ⟨⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, let ⟨k, hk⟩ := x.1.2; ⟨k, Subtype.ext hk⟩⟩,
    fun y ↦ ⟨⟨y.1.1, let ⟨k, hk⟩ := y.2; ⟨k, congrArg Subtype.val hk⟩⟩, y.1.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def primaryComponentMulEquivCongr {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (p : ℕ) : CommGroup.primaryComponent G p ≃* CommGroup.primaryComponent H p :=
  ⟨⟨fun x ↦ ⟨e x.1, let ⟨k, hk⟩ := x.2; ⟨k, by rw [← map_pow, hk, map_one]⟩⟩,
    fun y ↦ ⟨e.symm y.1, let ⟨k, hk⟩ := y.2; ⟨k, by rw [← map_pow, hk, map_one]⟩⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
    fun _ _ ↦ Subtype.ext (e.map_mul _ _)⟩

/-- **Main common-complement theorem**: if $A_1, \dots, A_t$ are pairwise
isomorphic complemented subgroups of a finite abelian group $G$ and every prime divisor of $|A_1|$
is at least $t$, then $A_1, \dots, A_t$ admit a common complement in $G$. -/
theorem commonComplements_nonempty_of_isComplemented_iso {G : Type*} [CommGroup G] [Finite G]
    {ι : Type*} [Finite ι] (A : ι → Subgroup G) (hcompl : ∀ i, ∃ K, (A i).IsComplement' K)
    (hiso : ∀ i j, Nonempty (A i ≃* A j))
    (hprime : ∀ i (p : ℕ), p.Prime → p ∣ Nat.card (A i) → Nat.card ι ≤ p) :
    (commonComplements A).Nonempty := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ isEmptyElim i⟩
  rw [commonComplements_nonempty_iff_forall_prime]; intro p hp hdvd
  let Gp := CommGroup.primaryComponent G p
  let Ap : ι → Subgroup Gp := fun i ↦ (A i).subgroupOf Gp
  have hGp_p : IsPGroup p Gp := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  have hiso_p : ∀ i j, Nonempty (Ap i ≃* Ap j) := fun i j ↦ let ⟨e⟩ := hiso i j
    ⟨(subgroupOfPrimaryEquiv (A i) p).trans
      ((primaryComponentMulEquivCongr e p).trans (subgroupOfPrimaryEquiv (A j) p).symm)⟩
  by_cases hbot : Ap i₀ = ⊥
  · refine ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ ?_⟩
    have hAi_bot : Ap i = ⊥ := Subgroup.card_eq_one.mp <| by
      rw [Nat.card_congr (hiso_p i i₀).some.toEquiv, hbot, Subgroup.card_bot]
    change (Ap i).IsComplement' ⊤
    rw [hAi_bot, isComplement'_iff_disjoint_and_sup_eq_top_krs]
    exact ⟨disjoint_bot_left, bot_sup_eq ⊤⟩
  have hcompl_p : ∀ i, ∃ K, (Ap i).IsComplement' K := fun i ↦ by
    obtain ⟨K, hK⟩ := hcompl i
    exact ⟨K.subgroupOf Gp, (isComplement'_iff_forall_subgroupOf_primaryComponent (A i) K).mp hK
      ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩⟩
  have hι_le : Nat.card ι ≤ p := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hnt : Nontrivial (Ap i₀) := (Ap i₀).nontrivial_iff_ne_bot.mpr hbot
    obtain ⟨m, hm⟩ := (hGp_p.to_subgroup (Ap i₀)).exists_card_eq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, pow_zero] at hm; exact (Finite.one_lt_card_iff_nontrivial.mpr hnt).ne' hm
    have hAp_dvd : Nat.card (Ap i₀) ∣ Nat.card (A i₀) := by
      rw [Nat.card_congr (subgroupOfPrimaryEquiv (A i₀) p).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    exact hprime i₀ p hp ((hm ▸ dvd_pow_self p hm_pos.ne').trans hAp_dvd)
  exact commonComplements_nonempty_of_isPGroup_iso_aux (Nat.card (Ap i₀)) hp hGp_p Ap hcompl_p
    hiso_p (fun i ↦ Nat.card_congr (hiso_p i i₀).some.toEquiv) hι_le

end MainComplementTheorem

/-! ### Non-abelian and sharpness witnesses (`L193`, `L210`, `L378–L380`) -/

section Witnesses

/-- Non-abelian failure of `\label{Thm:A}` (`L193`): in `DihedralGroup 4`, the two isomorphic
Klein-four subgroups `closure {r 2, sr 0}` and `closure {r 2, sr 1}` are each complemented yet admit
no common complement. -/
theorem dihedralGroup_four_commonComplements_empty :
    let A : Fin 2 → Subgroup (DihedralGroup 4) :=
      ![Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0},
        Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 1}]
    Nonempty (A 0 ≃* A 1) ∧ (∀ i, ∃ K, (A i).IsComplement' K) ∧ commonComplements A = ∅ := by
  intro A
  let φ : DihedralGroup 4 ≃* DihedralGroup 4 := ⟨⟨
    fun | .r i => .r i | .sr i => .sr (i + 1),
    fun | .r i => .r i | .sr i => .sr (i - 1),
    by decide, by decide⟩, by decide⟩
  have hmap : (A 0).map φ.toMonoidHom = A 1 := by
    change (Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0}).map φ.toMonoidHom =
      Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 1}
    rw [MonoidHom.map_closure]; congr 1; ext x; simp [φ]
  have hiso : Nonempty (A 0 ≃* A 1) :=
    ⟨(Subgroup.equivMapOfInjective (A 0) φ.toMonoidHom φ.injective).trans
      (MulEquiv.subgroupCongr hmap)⟩
  let S₀_fin : Finset (DihedralGroup 4) := {.r 0, .r 2, .sr 0, .sr 2}
  let S₁_fin : Finset (DihedralGroup 4) := {.r 0, .r 2, .sr 1, .sr 3}
  let S₀ : Subgroup (DihedralGroup 4) :=
    { carrier := S₀_fin, one_mem' := by decide, mul_mem' := by decide, inv_mem' := by decide }
  have hA₀_eq : A 0 = S₀ := le_antisymm
    (by change Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0} ≤ S₀
        rw [Subgroup.closure_le]; rintro y (rfl | rfl) <;> change _ ∈ S₀_fin <;> decide)
    fun x hx ↦ by
      rcases (by simpa [S₀, S₀_fin] using hx :
        x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2) with rfl | rfl | rfl | rfl
      · exact (A 0).one_mem
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · rw [show DihedralGroup.sr 2 = DihedralGroup.r 2 * DihedralGroup.sr 0 by decide]
        exact (A 0).mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  let K₀ : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 1)
  have hcard_A₀ : Nat.card (A 0) = 4 := by
    rw [hA₀_eq, Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl : S₀ ≃ S₀_fin),
      Nat.card_eq_fintype_card]; decide
  have hcard_K₀ : Nat.card K₀ = 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  have hcard_D4 : Nat.card (DihedralGroup 4) = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hA₀K₀ : (A 0).IsComplement' K₀ := isComplement'_of_card_mul_and_disjoint
    (by rw [hcard_A₀, hcard_K₀, hcard_D4])
    (disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
      rw [hA₀_eq] at hx1; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx2
      have hpow2 : (DihedralGroup.sr (1 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
      rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
      · rw [← Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm0), zpow_mul, hpow2, one_zpow]
        exact mem_bot.mpr rfl
      · rw [← Int.mul_ediv_add_emod m 2, hm1, zpow_add, zpow_mul, hpow2, one_zpow, one_mul,
          zpow_one] at hx1
        change DihedralGroup.sr (1 : ZMod 4) ∈ S₀_fin at hx1
        exact absurd hx1 (by decide)))
  refine ⟨hiso, fun i ↦ by
    fin_cases i
    · exact ⟨K₀, hA₀K₀⟩
    · exact ⟨K₀.map φ.toMonoidHom, isComplement'_of_card_mul_and_disjoint (by
        rw [show (A ⟨1, by decide⟩ : Subgroup _) = A 1 from rfl,
          (Nat.card_congr hiso.some.toEquiv).symm, Nat.card_congr
            (Subgroup.equivMapOfInjective K₀ φ.toMonoidHom φ.injective).symm.toEquiv]
        exact hA₀K₀.card_mul_card)
        (by rw [show (A ⟨1, by decide⟩ : Subgroup _) = A 1 from rfl, ← hmap, disjoint_iff,
          ← Subgroup.map_inf (A 0) K₀ φ.toMonoidHom φ.injective, hA₀K₀.disjoint.eq_bot,
          Subgroup.map_bot])⟩, Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_⟩
  have hK0 := mem_commonComplements_iff.mp hK 0; have hK1 := mem_commonComplements_iff.mp hK 1
  have hK_card : Nat.card K = 2 := by
    have hmul := hK0.card_mul_card; rw [hcard_A₀, hcard_D4] at hmul; omega
  have _ : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨k, hk⟩, hk1⟩ := exists_ne (1 : K); have hne1 : k ≠ 1 := fun h ↦ hk1 (Subtype.ext h)
  have hS₁_sub : ∀ x ∈ S₁_fin, x ∈ A 1 := fun x hx ↦ by
    rcases (by simpa [S₁_fin] using hx :
      x = .r 0 ∨ x = .r 2 ∨ x = .sr 1 ∨ x = .sr 3) with rfl | rfl | rfl | rfl
    · exact (A 1).one_mem
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [show DihedralGroup.sr 3 = DihedralGroup.r 2 * DihedralGroup.sr 1 by decide]
      exact (A 1).mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have h8 : ∀ x : DihedralGroup 4, x = 1 ∨ x ∈ S₀_fin ∨ x ∈ S₁_fin ∨ x * x = .r 2 := by decide
  rcases h8 k with rfl | hx0 | hx1 | hx2
  · exact hne1 rfl
  · exact hne1 (mem_bot.mp (hK0.disjoint.le_bot ⟨hA₀_eq ▸ hx0, hk⟩))
  · exact hne1 (mem_bot.mp (hK1.disjoint.le_bot ⟨hS₁_sub k hx1, hk⟩))
  · exact (by decide : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1)
      (mem_bot.mp (hK0.disjoint.le_bot ⟨Subgroup.subset_closure (by simp), hx2 ▸ K.mul_mem hk hk⟩))

/-- Sharpness of the $(p + 1)$-subgroup bound (`L210`, `L378–L380`): for every prime $p$, in
$\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$, the $p + 1$ distinct cyclic subgroups of
order $p$ are pairwise isomorphic and complemented yet admit no common transversal (and hence no
common complement). -/
theorem exists_commonTransversals_eq_empty_sharpness_p_add_one {p : ℕ} (hp : p.Prime) :
    ∃ A : Option (ZMod p) → Subgroup (Multiplicative (ZMod p × ZMod p)),
      Nat.card (Option (ZMod p)) = p + 1 ∧ Function.Injective A ∧ (∀ i, IsCyclic (A i)) ∧
      (∀ i, Nat.card (A i) = p) ∧ (∀ i j, Nonempty (A i ≃* A j)) ∧
      (∀ i, ∃ K, (A i).IsComplement' K) ∧
      commonTransversals A = ∅ ∧ commonComplements A = ∅ := by
  let _ : Fact p.Prime := ⟨hp⟩; let G := Multiplicative (ZMod p × ZMod p)
  let gen : Option (ZMod p) → G := fun i ↦
    Option.elim i (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)))
      fun a ↦ Multiplicative.ofAdd ((1 : ZMod p), a)
  let A : Option (ZMod p) → Subgroup G := fun i ↦ Subgroup.zpowers (gen i)
  have hord : ∀ i, orderOf (gen i) = p := fun i ↦
    ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr fun h ↦ by
      rcases i with _ | a <;> [have h1 := congrArg (fun z : G ↦ z.toAdd.2) h;
        have h1 := congrArg (fun z : G ↦ z.toAdd.1) h] <;> simp [gen] at h1)).mp
      (orderOf_dvd_of_pow_eq_one <| by
        rcases i with _ | a <;> [change Multiplicative.ofAdd (p • ((0 : ZMod p), (1 : ZMod p))) = 1;
          change Multiplicative.ofAdd (p • ((1 : ZMod p), a)) = 1] <;> simp [Prod.smul_mk])).symm
  have hcard : ∀ i, Nat.card (A i) = p := fun i ↦ by rw [Nat.card_zpowers, hord i]
  have hcyc : ∀ i, IsCyclic (A i) := fun i ↦ isCyclic_zpowers (gen i)
  have hiso : ∀ i j, Nonempty (A i ≃* A j) := fun i j ↦ by
    let _ := hcyc i; let _ := hcyc j; have _ : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨(zmodCyclicMulEquiv (hcyc i)).symm.trans
      ((AddEquiv.toMultiplicative (ZMod.ringEquivCongr (by rw [hcard i, hcard j])).toAddEquiv).trans
        (zmodCyclicMulEquiv (hcyc j)))⟩
  have hmem_zpow (i : Option (ZMod p)) (g : G) :
      g ∈ A i ↔ ∃ k : ZMod p, g = Multiplicative.ofAdd (k.val • (gen i).toAdd) := by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨(c : ZMod p), ?_⟩,
      fun ⟨k, hk⟩ ↦ ⟨(k.val : ℤ), by rw [zpow_natCast]; exact hk.symm⟩⟩
    have hd : (p : ℤ) ∣ c - (c : ZMod p).val := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    have hordp : (gen i) ^ p = 1 := by have h := pow_orderOf_eq_one (gen i); rwa [hord i] at h
    have hpow_eq : (gen i) ^ c = (gen i) ^ ((c : ZMod p).val : ℤ) := by
      nth_rw 1 [← sub_add_cancel c ((c : ZMod p).val : ℤ)]
      rw [(Int.mul_ediv_cancel' hd).symm, zpow_add, zpow_mul, zpow_natCast, hordp,
        one_zpow, one_mul]
    rw [← hc, hpow_eq, zpow_natCast]; rfl
  have hinj : Function.Injective A := fun i j hij ↦ by
    obtain ⟨k, hk⟩ := (hmem_zpow j (gen i)).mp (hij ▸ Subgroup.mem_zpowers _)
    rcases i with _ | a <;> rcases j with _ | b
    · rfl
    · have hk0 : k = 0 := by
        simpa [gen, nsmul_eq_mul] using (congrArg (fun z : G ↦ z.toAdd.1) hk).symm
      have hk2 : (1 : ZMod p) = (k.val : ℕ) • b := by
        simpa [gen] using congrArg (fun z : G ↦ z.toAdd.2) hk
      rw [hk0, ZMod.val_zero, zero_smul] at hk2; exact absurd hk2 one_ne_zero
    · exact absurd (congrArg (fun z : G ↦ z.toAdd.1) hk) (by simp [gen])
    · have hk1 : k = 1 := by
        simpa [gen, nsmul_eq_mul] using (congrArg (fun z : G ↦ z.toAdd.1) hk).symm
      have hk2 : a = (k.val : ℕ) • b := by
        simpa [gen] using congrArg (fun z : G ↦ z.toAdd.2) hk
      rw [hk1] at hk2; simpa [nsmul_eq_mul] using congrArg some hk2
  have hG_card : Nat.card G = p * p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hcompl : ∀ i, ∃ K, (A i).IsComplement' K := fun i ↦ by
    rcases i with _ | a
    · refine ⟨A (some 0), isComplement'_of_card_mul_and_disjoint
        (by rw [hcard, hcard, hG_card]) (disjoint_iff.mpr (eq_bot_iff.mpr fun g ⟨hg1, hg2⟩ ↦ ?_))⟩
      obtain ⟨k₁, hk₁⟩ := (hmem_zpow none g).mp hg1
      obtain ⟨k₂, hk₂⟩ := (hmem_zpow (some 0) g).mp hg2
      have hk1 : k₁ = 0 := by
        simpa [gen, Prod.smul_mk, nsmul_eq_mul] using
          congrArg (fun z : G ↦ z.toAdd.2) (hk₁.symm.trans hk₂)
      rw [hk₁, hk1]; simp [gen]
    · refine ⟨A none, isComplement'_of_card_mul_and_disjoint
        (by rw [hcard, hcard, hG_card]) (disjoint_iff.mpr (eq_bot_iff.mpr fun g ⟨hg1, hg2⟩ ↦ ?_))⟩
      obtain ⟨k₁, hk₁⟩ := (hmem_zpow (some a) g).mp hg1
      obtain ⟨k₂, hk₂⟩ := (hmem_zpow none g).mp hg2
      have hk1 : k₁ = 0 := by
        simpa [gen, Prod.smul_mk, nsmul_eq_mul] using
          congrArg (fun z : G ↦ z.toAdd.1) (hk₁.symm.trans hk₂)
      rw [hk₁, hk1]; simp [gen]
  have htrans_empty : commonTransversals A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
    have hT_card : Nat.card T = p := Nat.mul_right_cancel hp.pos <| by
      have hmul := (mem_commonTransversals_iff.mp hT none).card_mul_card
      have hcard_set : Nat.card (A none : Set G) = p := by simpa using hcard none
      rwa [hcard_set, hG_card] at hmul
    obtain ⟨t₀, ht₀⟩ : T.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hp.ne_zero (by simpa [hemp] using hT_card.symm)
    let T' : Set G := (fun x ↦ t₀⁻¹ * x) '' T
    have hT' : T' ∈ commonTransversals A := mem_commonTransversals_iff.mpr fun i ↦ by
      have hi := (isComplement_iff_existsUnique_inv_mul_mem.mp (mem_commonTransversals_iff.mp hT i))
      rw [isComplement_iff_existsUnique_inv_mul_mem]; intro g
      obtain ⟨⟨s, hsT⟩, hs_mem, hs_uniq⟩ := hi (t₀ * g)
      refine ⟨⟨t₀⁻¹ * s, s, hsT, rfl⟩, by simpa [mul_assoc] using hs_mem,
        fun ⟨_, s', hs', rfl⟩ hmem ↦ Subtype.ext (congrArg (fun x ↦ t₀⁻¹ * x)
          (congrArg Subtype.val (hs_uniq ⟨s', hs'⟩ (by simpa [mul_assoc] using hmem))))⟩
    have h1T' : (1 : G) ∈ T' := ⟨t₀, ht₀, inv_mul_cancel t₀⟩
    have hT'_sub : T' ⊆ ({1} : Set G) := fun t ht ↦ by
      rcases ht_eq : t.toAdd with ⟨x, y⟩
      have hcover : ∃ i, t ∈ A i := by
        by_cases hx : x = 0
        · refine ⟨none, (hmem_zpow none t).mpr ⟨y, Multiplicative.toAdd.injective ?_⟩⟩
          change t.toAdd = y.val • ((0 : ZMod p), (1 : ZMod p))
          rw [ht_eq, Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one, hx, ZMod.natCast_zmod_val]
        · refine ⟨some (x⁻¹ * y), (hmem_zpow (some (x⁻¹ * y)) t).mpr ⟨x,
            Multiplicative.toAdd.injective ?_⟩⟩
          change t.toAdd = x.val • ((1 : ZMod p), x⁻¹ * y)
          rw [ht_eq, Prod.smul_mk, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one,
            mul_inv_cancel_left₀ hx]
      obtain ⟨i, hi⟩ := hcover
      obtain ⟨_, -, hs_uniq⟩ := isComplement_iff_existsUnique_inv_mul_mem.mp
        (mem_commonTransversals_iff.mp hT' i) t
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
        ((hs_uniq ⟨t, ht⟩ (by simp)).trans (hs_uniq ⟨1, h1T'⟩ (by simpa using hi)).symm))
    have hle1 : Nat.card T' ≤ 1 := by
      have hle := Nat.card_le_card_of_injective (Set.inclusion hT'_sub)
        (Set.inclusion_injective hT'_sub)
      simpa [Nat.card_eq_fintype_card] using hle
    have hT'_card : Nat.card T' = p := by
      rw [← hT_card]; exact Nat.card_congr ((Equiv.mulLeft t₀⁻¹).image T).symm
    have := hp.two_le; omega
  refine ⟨A, by rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card p], hinj, hcyc,
    hcard, hiso, hcompl, htrans_empty, Set.eq_empty_iff_forall_notMem.mpr fun H hH ↦ ?_⟩
  have hmem := mem_commonTransversals_of_mem_commonComplements hH; rwa [htrans_empty] at hmem

end Witnesses

end Papers.arxiv_2308_06559
