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

import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Counting Complements and Direct-Product Common Complements

Formalization of the complement-counting and direct-product results of Section 3 (Part 2) of
Aivazidis, Loukaki, and Sambale (`arXiv:2308.06559`, `L417–L481`): complement counts via
homomorphisms and duality, complement counts via $\Gamma_n(G/A)$, and common-complement counts in
internal direct products.

## Main declarations

* `complementEquivMonoidHom`, `natCard_hom_comm`,
  `natCard_complement_eq_quotient_hom`, `natCard_complement_eq_hom_quotient`,
  `commonComplementsUnitEquiv`,
  `natCard_commonComplements_unit_eq_quotient_hom`,
  `natCard_commonComplements_unit_eq_hom_quotient`.
* `natCard_complement_eq_prod_natCard_gammaSubgroup`,
  `natCard_complement_of_isCyclic`.
* `natCard_commonComplements_of_iSupIndep`,
  `natCard_commonComplements_of_isCyclic_iSupIndep`.

## Source correspondence

* `main.tex` (`arXiv:2308.06559`, Section 3 Part 2, `L417–L481`):
  - `\label{numcompl}`: `complementEquivMonoidHom`, `natCard_hom_comm`,
    `natCard_complement_eq_quotient_hom`, `natCard_complement_eq_hom_quotient`,
    `commonComplementsUnitEquiv`,
    `natCard_commonComplements_unit_eq_quotient_hom`,
    `natCard_commonComplements_unit_eq_hom_quotient`.
  - `\label{corNrComp}`: `natCard_complement_eq_prod_natCard_gammaSubgroup`,
    `natCard_complement_of_isCyclic`.
  - `\label{Lem:ProdA_i}`: `natCard_commonComplements_of_iSupIndep`.
  - `\label{Cor:cor1}`: `natCard_commonComplements_of_isCyclic_iSupIndep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup

/-! ### Complements as homomorphisms and duality -/

section NumCompl

private theorem isComplement'_iff_disjoint_and_sup_eq_top {G : Type*} [CommGroup G]
    {H K : Subgroup G} : H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ :=
  ⟨fun h ↦ ⟨h.disjoint, h.sup_eq_top⟩, fun ⟨hd, hs⟩ ↦
    isComplement'_of_disjoint_and_mul_eq_univ hd <| Set.eq_univ_iff_forall.mpr fun g ↦ by
      obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup.mp (hs ▸ mem_top g)
      exact ⟨h, hh, k, hk, rfl⟩⟩

private theorem equiv_fst_mul_inv_eq {G : Type*} [CommGroup G] {A U : Subgroup G}
    (hAU : A.IsComplement' U) (x : G) :
    ((hAU.equiv x).1 : G) * x⁻¹ = ((hAU.equiv x).2 : G)⁻¹ := by
  have hx := hAU.equiv_fst_mul_equiv_snd x
  conv_lhs => rhs; rw [← hx]
  rw [mul_inv_rev, mul_comm ((hAU.equiv x).2 : G)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

private noncomputable def complementHomOf {G : Type*} [CommGroup G] {A U T : Subgroup G}
    (hAU : A.IsComplement' U) : T →* A where
  toFun t := (hAU.equiv (t : G)).1
  map_one' := Subtype.ext (congrArg (fun p : A × U ↦ (p.1 : G))
    (hAU.equiv_one A.one_mem U.one_mem))
  map_mul' t₁ t₂ := by
    let p₁ := hAU.equiv (t₁ : G); let p₂ := hAU.equiv (t₂ : G)
    have hmul : hAU.equiv.symm (p₁.1 * p₂.1, p₁.2 * p₂.2) = ((t₁ * t₂ : T) : G) := by
      rw [IsComplement.equiv_symm_apply]
      change (p₁.1 : G) * (p₂.1 : G) * ((p₁.2 : G) * (p₂.2 : G)) = (t₁ : G) * (t₂ : G)
      rw [mul_mul_mul_comm, hAU.equiv_fst_mul_equiv_snd, hAU.equiv_fst_mul_equiv_snd]
    simpa [Equiv.apply_symm_apply] using (congrArg (fun x ↦ (hAU.equiv x).1) hmul).symm

private def complementSubgroupOfHom {G : Type*} [CommGroup G] {A T : Subgroup G}
    (τ : T →* A) : Subgroup G where
  carrier := {x : G | ∃ t : T, (τ t : G) * (t : G)⁻¹ = x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨t₁ * t₂, by simp only [map_mul, coe_mul, mul_inv_rev]; ac_rfl⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t⁻¹, by simp only [map_inv, coe_inv, mul_inv_rev, inv_inv]; exact mul_comm _ _⟩

private theorem isComplement'_complementSubgroupOfHom {G : Type*} [CommGroup G]
    {A T : Subgroup G} (hAT : A.IsComplement' T) (τ : T →* A) :
    A.IsComplement' (complementSubgroupOfHom τ) := by
  have hdisj : Disjoint A (complementSubgroupOfHom τ) := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxA, t, htx⟩
    have htA : (t : G) ∈ A := by
      simpa [← htx, mul_comm] using A.mul_mem (A.inv_mem hxA) (τ t).2
    have ht1 : t = 1 := Subtype.ext (hAT.disjoint.le_bot ⟨htA, t.2⟩)
    simp [← htx, ht1]
  refine ⟨mul_injective_of_disjoint hdisj, fun g ↦ ?_⟩
  let a₀ := (hAT.equiv g).1; let t := (hAT.equiv g).2
  refine ⟨(a₀ * τ t, ⟨(τ t⁻¹ : G) * (t⁻¹ : T)⁻¹, ⟨t⁻¹, rfl⟩⟩), ?_⟩
  change (a₀ : G) * (τ t : G) * ((τ t⁻¹ : G) * (t⁻¹ : T)⁻¹) = g
  simp only [map_inv, coe_inv, inv_inv]
  rw [mul_assoc, ← mul_assoc (τ t : G), mul_inv_cancel, one_mul, hAT.equiv_fst_mul_equiv_snd]

private theorem complementEquivMonoidHom_left_inv {G : Type*} [CommGroup G]
    {A T : Subgroup G} (hAT : A.IsComplement' T) (U : {U : Subgroup G // A.IsComplement' U}) :
    complementSubgroupOfHom (complementHomOf U.2 : T →* A) = U.1 := by
  ext x
  change (∃ t : T, ((U.2.equiv (t : G)).1 : G) * (t : G)⁻¹ = x) ↔ x ∈ U.1
  constructor
  · rintro ⟨t, rfl⟩
    rw [equiv_fst_mul_inv_eq]
    exact U.1.inv_mem (U.2.equiv (t : G)).2.2
  · intro hx
    let a := (hAT.equiv x).1; let s := (hAT.equiv x).2
    have hxs : (a : G) * (s : G) = x := hAT.equiv_fst_mul_equiv_snd x
    refine ⟨s⁻¹, ?_⟩
    have hu : (U.2.equiv (s⁻¹ : T)).1 = a := by
      have hsymm : U.2.equiv.symm (a, ⟨x⁻¹, U.1.inv_mem hx⟩) = ((s⁻¹ : T) : G) := by
        rw [IsComplement.equiv_symm_apply]
        change (a : G) * x⁻¹ = (s : G)⁻¹
        rw [← hxs, mul_inv_rev, mul_comm (s : G)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
      simpa [Equiv.apply_symm_apply] using (congrArg (fun z ↦ (U.2.equiv z).1) hsymm).symm
    rw [hu]; simpa using hxs

private theorem complementEquivMonoidHom_right_inv {G : Type*} [CommGroup G]
    {A T : Subgroup G} (hAT : A.IsComplement' T) (τ : T →* A) :
    (complementHomOf (isComplement'_complementSubgroupOfHom hAT τ) : T →* A) = τ := by
  ext t
  let hU := isComplement'_complementSubgroupOfHom hAT τ
  let u : complementSubgroupOfHom τ :=
    ⟨((τ t : G) * (t : G)⁻¹)⁻¹, (complementSubgroupOfHom τ).inv_mem ⟨t, rfl⟩⟩
  have hsymm : hU.equiv.symm (τ t, u) = (t : G) := by
    rw [IsComplement.equiv_symm_apply]
    change (τ t : G) * ((τ t : G) * (t : G)⁻¹)⁻¹ = (t : G)
    rw [mul_inv_rev, inv_inv, mul_comm (t : G), ← mul_assoc, mul_inv_cancel, one_mul]
  simpa [complementHomOf, Equiv.apply_symm_apply] using
    (congrArg (fun z ↦ (hU.equiv z).1) hsymm).symm

/-- Given a fixed complement $T$ of a subgroup $A$ in a commutative group $G$, complements $U$ of
$A$ correspond bijectively to group homomorphisms $\tau : T \to A$ via
$\tau_U(t) \equiv t \pmod{U}$ and $\tau \mapsto \{\tau(t) t^{-1} : t \in T\}$.
-/
noncomputable def complementEquivMonoidHom {G : Type*} [CommGroup G] {A T : Subgroup G}
    (hAT : A.IsComplement' T) :
    {U : Subgroup G // A.IsComplement' U} ≃ (T →* A) where
  toFun U := complementHomOf U.2
  invFun τ := ⟨complementSubgroupOfHom τ, isComplement'_complementSubgroupOfHom hAT τ⟩
  left_inv U := Subtype.ext (complementEquivMonoidHom_left_inv hAT U)
  right_inv τ := complementEquivMonoidHom_right_inv hAT τ

/-- The image of $t \in T$ under `complementEquivMonoidHom hAT U` satisfies
$\tau_U(t) t^{-1} \in U$. -/
theorem complementEquivMonoidHom_apply_mul_inv_mem {G : Type*} [CommGroup G] {A T : Subgroup G}
    (hAT : A.IsComplement' T) (U : {U : Subgroup G // A.IsComplement' U}) (t : T) :
    ((complementEquivMonoidHom hAT U t : A) : G) * (t : G)⁻¹ ∈ U.1 := by
  change ((U.2.equiv (t : G)).1 : G) * (t : G)⁻¹ ∈ U.1
  rw [equiv_fst_mul_inv_eq]
  exact U.1.inv_mem (U.2.equiv (t : G)).2.2

/-- Congruence form of `complementEquivMonoidHom`: $\tau_U(t) \equiv t \pmod{U}$. -/
@[simp]
theorem mk_coe_complementEquivMonoidHom_apply {G : Type*} [CommGroup G] {A T : Subgroup G}
    (hAT : A.IsComplement' T) (U : {U : Subgroup G // A.IsComplement' U}) (t : T) :
    (((complementEquivMonoidHom hAT U t : A) : G) : G ⧸ U.1) = (t : G ⧸ U.1) := by
  rw [QuotientGroup.eq]
  simpa [mul_inv_rev, inv_inv, mul_comm] using
    U.1.inv_mem (complementEquivMonoidHom_apply_mul_inv_mem hAT U t)

/-- Characterization of `complementEquivMonoidHom hAT U t = a` as $a t^{-1} \in U$. -/
theorem complementEquivMonoidHom_apply_eq_iff {G : Type*} [CommGroup G] {A T : Subgroup G}
    (hAT : A.IsComplement' T) (U : {U : Subgroup G // A.IsComplement' U}) (t : T) (a : A) :
    complementEquivMonoidHom hAT U t = a ↔ (a : G) * (t : G)⁻¹ ∈ U.1 := by
  refine ⟨fun h ↦ h ▸ complementEquivMonoidHom_apply_mul_inv_mem hAT U t, fun haU ↦ ?_⟩
  have hmem : ((complementEquivMonoidHom hAT U t : A) : G) * (a : G)⁻¹ ∈ U.1 := by
    have h1 := U.1.mul_mem (complementEquivMonoidHom_apply_mul_inv_mem hAT U t) (U.1.inv_mem haU)
    simpa [mul_inv_rev, mul_assoc, mul_left_comm] using h1
  exact Subtype.ext <| mul_inv_eq_one.mp <|
    U.2.disjoint.le_bot ⟨A.mul_mem (complementEquivMonoidHom hAT U t).2 (A.inv_mem a.2), hmem⟩

/-- Membership in the complement `(complementEquivMonoidHom hAT).symm τ`. -/
@[simp, grind =]
theorem mem_complementEquivMonoidHom_symm_iff {G : Type*} [CommGroup G] {A T : Subgroup G}
    (hAT : A.IsComplement' T) (τ : T →* A) {x : G} :
    x ∈ ((complementEquivMonoidHom hAT).symm τ).1 ↔ ∃ t : T, (τ t : G) * (t : G)⁻¹ = x :=
  Iff.rfl

/-- Every element $\tau(t) t^{-1}$ lies in `(complementEquivMonoidHom hAT).symm τ`. -/
theorem mul_inv_mem_complementEquivMonoidHom_symm {G : Type*} [CommGroup G] {A T : Subgroup G}
    (hAT : A.IsComplement' T) (τ : T →* A) (t : T) :
    (τ t : G) * (t : G)⁻¹ ∈ ((complementEquivMonoidHom hAT).symm τ).1 :=
  ⟨t, rfl⟩

private def addMonoidHomPiDomEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] (N : Type*) [AddCommGroup N] :
    ((∀ i, M i) →+ N) ≃ ∀ i, (M i →+ N) where
  toFun φ i := φ.comp (AddMonoidHom.single M i)
  invFun g :=
    { toFun := fun f ↦ ∑ i : ι, g i (f i)
      map_zero' := by simp
      map_add' := fun f₁ f₂ ↦ by simp [Finset.sum_add_distrib] }
  left_inv φ := AddMonoidHom.ext fun f ↦ by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
      AddMonoidHom.single_apply, ← map_sum]
    exact congrArg φ (Finset.univ_sum_single f)
  right_inv g := funext fun i ↦ AddMonoidHom.ext fun x ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private def addMonoidHomPiCodEquiv {M : Type*} [AddCommGroup M] {κ : Type*}
    (N : κ → Type*) [∀ j, AddCommGroup (N j)] : (M →+ ∀ j, N j) ≃ ∀ j, (M →+ N j) :=
  ⟨fun φ j ↦ (Pi.evalAddMonoidHom N j).comp φ, AddMonoidHom.pi, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def addMonoidHomCongrEquiv {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] (eA : A ≃+ A') (eB : B ≃+ B') :
    (A →+ B) ≃ (A' →+ B') :=
  ⟨fun φ ↦ eB.toAddMonoidHom.comp (φ.comp eA.symm.toAddMonoidHom),
    fun ψ ↦ eB.symm.toAddMonoidHom.comp (ψ.comp eA.toAddMonoidHom),
    fun φ ↦ AddMonoidHom.ext fun a ↦ by simp, fun ψ ↦ AddMonoidHom.ext fun a' ↦ by simp⟩

private def monoidHomCongrEquiv {A A' B B' : Type*} [CommGroup A] [CommGroup A']
    [CommGroup B] [CommGroup B'] (eA : A ≃* A') (eB : B ≃* B') : (A →* B) ≃ (A' →* B') :=
  ⟨fun φ ↦ eB.toMonoidHom.comp (φ.comp eA.symm.toMonoidHom),
    fun ψ ↦ eB.symm.toMonoidHom.comp (ψ.comp eA.toMonoidHom),
    fun φ ↦ MonoidHom.ext fun a ↦ by simp, fun ψ ↦ MonoidHom.ext fun a' ↦ by simp⟩

private theorem neZero_invariantFactors_getElem (G : Type*) [CommGroup G] [Finite G]
    (i : Fin (CommGroup.invariantFactors G).length) :
    NeZero (CommGroup.invariantFactors G)[i] :=
  ⟨(CommGroup.isInvariantFactorChain_invariantFactors G).pos (List.getElem_mem i.2) |>.ne'⟩

/-- Symmetry of homomorphism counts for finite abelian groups:
$|\mathrm{Hom}(H, K)| = |\mathrm{Hom}(K, H)|$. -/
theorem natCard_hom_comm (H K : Type*) [CommGroup H] [Finite H]
    [CommGroup K] [Finite K] :
    Nat.card (H →* K) = Nat.card (K →* H) := by
  obtain ⟨eH⟩ := CommGroup.nonempty_mulEquiv_invariantFactors H
  obtain ⟨eK⟩ := CommGroup.nonempty_mulEquiv_invariantFactors K
  let piMul (d : List ℕ) :=
    (MulEquiv.piMultiplicative fun i : Fin d.length ↦ ZMod d[i]).symm.toAdditiveLeft
  let aH := (MulEquiv.toAdditive eH).trans (piMul (CommGroup.invariantFactors H))
  let aK := (MulEquiv.toAdditive eK).trans (piMul (CommGroup.invariantFactors K))
  have cardHom (r s : ℕ) (a : Fin r → ℕ) (b : Fin s → ℕ) (hb : ∀ j, NeZero (b j)) :
      Nat.card ((∀ i : Fin r, ZMod (a i)) →+ (∀ j : Fin s, ZMod (b j))) =
        ∏ i : Fin r, ∏ j : Fin s, Nat.gcd (a i) (b j) := by
    rw [Nat.card_congr ((addMonoidHomPiDomEquiv _ _).trans
      (Equiv.piCongrRight fun _ ↦ addMonoidHomPiCodEquiv _)), Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl fun j _ ↦ by
      have := hb j
      exact ZMod.natCard_addMonoidHom (a i) (b j)
  rw [Nat.card_congr (MonoidHom.toAdditive.trans (addMonoidHomCongrEquiv aH aK)),
    Nat.card_congr (MonoidHom.toAdditive.trans (addMonoidHomCongrEquiv aK aH)),
    cardHom _ _ _ _ (neZero_invariantFactors_getElem K),
    cardHom _ _ _ _ (neZero_invariantFactors_getElem H), Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ Nat.gcd_comm _ _

/-- Number of complements of a complemented subgroup $A$ of an abelian group $G$:
$|\mathcal{X}_G(A)| = |\mathrm{Hom}(G/A, A)|$. -/
theorem natCard_complement_eq_quotient_hom {G : Type*} [CommGroup G] {A : Subgroup G}
    (hcomp : ∃ T : Subgroup G, A.IsComplement' T) :
    Nat.card {U : Subgroup G // A.IsComplement' U} = Nat.card ((G ⧸ A) →* A) := by
  obtain ⟨T, hAT⟩ := hcomp
  exact Nat.card_congr <| (complementEquivMonoidHom hAT).trans
    (monoidHomCongrEquiv hAT.symm.QuotientMulEquiv.symm (MulEquiv.refl A))

/-- Dual count of complements of a complemented subgroup $A$ of a finite abelian group $G$:
$|\mathcal{X}_G(A)| = |\mathrm{Hom}(A, G/A)|$. -/
theorem natCard_complement_eq_hom_quotient {G : Type*} [CommGroup G] [Finite G] {A : Subgroup G}
    (hcomp : ∃ T : Subgroup G, A.IsComplement' T) :
    Nat.card {U : Subgroup G // A.IsComplement' U} = Nat.card (A →* (G ⧸ A)) := by
  rw [natCard_complement_eq_quotient_hom hcomp, natCard_hom_comm]

/-- Equivalence between `commonComplements (fun _ : Unit ↦ A)` and complements of $A$. -/
@[expose] def commonComplementsUnitEquiv {G : Type*} [Group G] (A : Subgroup G) :
    ↥(commonComplements (fun _ : Unit ↦ A)) ≃ {U : Subgroup G // A.IsComplement' U} where
  toFun U := ⟨U.1, (mem_commonComplements_iff.mp U.2) ()⟩
  invFun U := ⟨U.1, mem_commonComplements_iff.mpr fun _ ↦ U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying subgroup of `commonComplementsUnitEquiv A U`. -/
@[simp]
theorem commonComplementsUnitEquiv_apply_coe {G : Type*} [Group G] (A : Subgroup G)
    (U : ↥(commonComplements (fun _ : Unit ↦ A))) :
    ((commonComplementsUnitEquiv A U : {V : Subgroup G // A.IsComplement' V}) : Subgroup G) =
      U.1 := rfl

/-- Underlying subgroup of `(commonComplementsUnitEquiv A).symm U`. -/
@[simp]
theorem commonComplementsUnitEquiv_symm_apply_coe {G : Type*} [Group G] (A : Subgroup G)
    (U : {V : Subgroup G // A.IsComplement' V}) :
    (((commonComplementsUnitEquiv A).symm U :
      ↥(commonComplements (fun _ : Unit ↦ A))) : Subgroup G) = U.1 := rfl

/-- Single-subgroup `commonComplements` variant of `natCard_complement_eq_quotient_hom`. -/
theorem natCard_commonComplements_unit_eq_quotient_hom {G : Type*} [CommGroup G] {A : Subgroup G}
    (hcomp : ∃ T : Subgroup G, A.IsComplement' T) :
    Nat.card (commonComplements (fun _ : Unit ↦ A)) = Nat.card ((G ⧸ A) →* A) := by
  rw [Nat.card_congr (commonComplementsUnitEquiv A), natCard_complement_eq_quotient_hom hcomp]

/-- Single-subgroup `commonComplements` variant of `natCard_complement_eq_hom_quotient`. -/
theorem natCard_commonComplements_unit_eq_hom_quotient {G : Type*} [CommGroup G] [Finite G]
    {A : Subgroup G} (hcomp : ∃ T : Subgroup G, A.IsComplement' T) :
    Nat.card (commonComplements (fun _ : Unit ↦ A)) = Nat.card (A →* (G ⧸ A)) := by
  rw [Nat.card_congr (commonComplementsUnitEquiv A), natCard_complement_eq_hom_quotient hcomp]

end NumCompl

/-! ### Complement count via $\Gamma_n(G/A)$ -/

section CorNrComp

private def torsionByEquivGammaSubgroup (Q : Type*) [CommGroup Q] (n : ℕ) :
    AddSubgroup.torsionBy (Additive Q) (n : ℤ) ≃ gammaSubgroup Q (n : ℤ) where
  toFun x := ⟨Additive.toMul x.1, mem_gammaSubgroup_natCast_iff.mpr <| by
    simpa [← toMul_nsmul] using congrArg Additive.toMul (AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩
  invFun y := ⟨Additive.ofMul y.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
    simpa [← ofMul_pow] using congrArg Additive.ofMul (mem_gammaSubgroup_natCast_iff.mp y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def zmodMonoidHomEquivGammaSubgroup (Q : Type*) [CommGroup Q] (n : ℕ)
    (hn : 0 < n) : (Multiplicative (ZMod n) →* Q) ≃ gammaSubgroup Q (n : ℤ) :=
  have : NeZero n := ⟨hn.ne'⟩
  { toFun := fun φ ↦ ⟨φ (.ofAdd 1), mem_gammaSubgroup_natCast_iff.mpr <| by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]⟩
    invFun := fun y ↦ (ZMod.lift n ⟨zmultiplesHom (Additive Q) (Additive.ofMul y.1), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow,
        mem_gammaSubgroup_natCast_iff.mp y.2, ofMul_one]⟩).toMultiplicativeLeft
    left_inv := fun φ ↦ MonoidHom.ext fun z ↦ by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = .ofAdd (k : ZMod n) :=
        ⟨z.toAdd.val, by rw [ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
      change (Additive.toMul (ZMod.lift n _ (k : ZMod n))) = φ (.ofAdd (k : ZMod n))
      rw [← Int.cast_natCast k, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, toMul_nsmul,
        toMul_ofMul, ← map_pow, ← ofAdd_nsmul, nsmul_one, Int.cast_natCast]
    right_inv := fun y ↦ Subtype.ext <| by
      change Additive.toMul (ZMod.lift n _ (1 : ZMod n)) = y.1
      rw [← Int.cast_one (R := ZMod n), ZMod.lift_coe, zmultiplesHom_apply, one_zsmul,
        toMul_ofMul] }

private theorem natCard_zmod_monoidHom_eq_gammaSubgroup (Q : Type*) [CommGroup Q] (n : ℕ) :
    Nat.card (Multiplicative (ZMod n) →* Q) = Nat.card (gammaSubgroup Q (n : ℤ)) := by
  have h1 : (Multiplicative (ZMod n) →* Q) ≃ (ZMod n →+ Additive Q) :=
    MonoidHom.toAdditive.trans
      (addMonoidHomCongrEquiv (MulEquiv.toAdditive (MulEquiv.refl _)).symm (AddEquiv.refl _))
  rw [Nat.card_congr h1, ZMod.natCard_addMonoidHom_eq_torsionBy,
    Nat.card_congr (torsionByEquivGammaSubgroup Q n)]

private theorem nonempty_mulEquiv_zmod_of_isCyclic (A : Type*) [CommGroup A] [Finite A]
    [IsCyclic A] : Nonempty (A ≃* Multiplicative (ZMod (Nat.card A))) := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩]
    exact ⟨⟨⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors A
    have hinv := CommGroup.invariantFactors_eq_singleton_card_of_isCyclic (G := A)
    have hlen : (CommGroup.invariantFactors A).length = 1 := by simp [hinv]
    let _ : Unique (Fin (CommGroup.invariantFactors A).length) := hlen ▸ inferInstance
    let e' := e.trans (MulEquiv.piUnique fun i : Fin (CommGroup.invariantFactors A).length ↦
      Multiplicative (ZMod (CommGroup.invariantFactors A)[i]))
    have hd : (default : Fin (CommGroup.invariantFactors A).length).1 = 0 := by omega
    have h0 :
        (CommGroup.invariantFactors A)[(default : Fin (CommGroup.invariantFactors A).length)] =
          Nat.card A := by
      simp only [Fin.getElem_fin, hd, hinv, List.getElem_singleton]
    exact ⟨e'.trans
      { toFun := fun x ↦ Multiplicative.ofAdd ((ZMod.ringEquivCongr h0) x.toAdd)
        invFun := fun y ↦ Multiplicative.ofAdd ((ZMod.ringEquivCongr h0).symm y.toAdd)
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        map_mul' := fun x y ↦ by simp [map_add] }⟩

/-- For a complemented subgroup $A \cong \prod_i C_{n_i}$ of a finite abelian group $G$,
$|\mathcal{X}_G(A)| = \prod_i |\Gamma_{n_i}(G/A)|$. -/
theorem natCard_complement_eq_prod_natCard_gammaSubgroup {G : Type*} [CommGroup G] [Finite G]
    {A : Subgroup G} (hcomp : ∃ T : Subgroup G, A.IsComplement' T)
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (e : A ≃* ∀ i, Multiplicative (ZMod (n i))) :
    Nat.card {H : Subgroup G // A.IsComplement' H} =
      ∏ i : ι, Nat.card (gammaSubgroup (G ⧸ A) (n i : ℤ)) := by
  classical
  have h1 : (A →* (G ⧸ A)) ≃ ((∀ i : ι, ZMod (n i)) →+ Additive (G ⧸ A)) :=
    (monoidHomCongrEquiv e (MulEquiv.refl (G ⧸ A))).trans
      (MonoidHom.toAdditive.trans (addMonoidHomCongrEquiv
        (MulEquiv.piMultiplicative fun i : ι ↦ ZMod (n i)).symm.toAdditiveLeft (AddEquiv.refl _)))
  rw [natCard_complement_eq_hom_quotient hcomp, Nat.card_congr h1,
    Nat.card_congr (addMonoidHomPiDomEquiv _ _), Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h2 : (ZMod (n i) →+ Additive (G ⧸ A)) ≃ (Multiplicative (ZMod (n i)) →* (G ⧸ A)) :=
    { toFun := fun ψ ↦ ⟨⟨fun x ↦ Additive.toMul (ψ x.toAdd), by simp⟩,
        fun x y ↦ by simp [toAdd_mul]⟩
      invFun := fun φ ↦ ⟨⟨fun x ↦ Additive.ofMul (φ (.ofAdd x)), by simp⟩,
        fun x y ↦ by simp [ofAdd_add]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (h2.trans (zmodMonoidHomEquivGammaSubgroup (G ⧸ A) (n i) (hn i)))]

/-- Cyclic specialization of `natCard_complement_eq_prod_natCard_gammaSubgroup`:
when $A$ is cyclic and complemented, $|\mathcal{X}_G(A)| = |\Gamma_{|A|}(G/A)|$. -/
theorem natCard_complement_of_isCyclic {G : Type*} [CommGroup G] [Finite G] {A : Subgroup G}
    (hcomp : ∃ T : Subgroup G, A.IsComplement' T) (hA : IsCyclic A) :
    Nat.card {H : Subgroup G // A.IsComplement' H} =
      Nat.card (gammaSubgroup (G ⧸ A) (Nat.card A : ℤ)) := by
  obtain ⟨eA⟩ := nonempty_mulEquiv_zmod_of_isCyclic A
  simpa using natCard_complement_eq_prod_natCard_gammaSubgroup hcomp (fun _ : Unit ↦ Nat.card A)
    (fun _ ↦ Nat.card_pos) (eA.trans (MulEquiv.piUnique fun _ : Unit ↦ _).symm)

end CorNrComp

/-! ### Common complements in direct products -/

section DirectProduct

private noncomputable def iSupEraseProdEquiv {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) (A : ι → Subgroup G) (B : Subgroup G)
    (h_indep : iSupIndep (Option.elim' B A)) :
    ((∀ i : {i : ι // i ≠ i₀}, A i.1) × B) ≃*
      ↥((⨆ i ∈ Finset.univ.erase i₀, A i) ⊔ B) := by
  let T : Subgroup G := (⨆ i ∈ Finset.univ.erase i₀, A i) ⊔ B
  let κ := {i : ι // i ≠ i₀}
  have hmemA : ∀ (i : κ) (a : A i.1), (a : G) ∈ T := fun i a ↦
    mem_sup_left <| (le_iSup₂ (f := fun j (_ : j ∈ Finset.univ.erase i₀) ↦ A j) i.1
      (Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩)) a.2
  let φ : ((∀ i : κ, A i.1) × B) →* T :=
    { toFun := fun p ↦
        ⟨(∏ i : κ, (p.1 i : G)) * (p.2 : G),
          T.mul_mem (T.prod_mem fun i _ ↦ hmemA i (p.1 i)) (mem_sup_right p.2.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q ↦ Subtype.ext <| by simp [Finset.prod_mul_distrib, mul_mul_mul_comm] }
  have hdisjB : Disjoint (⨆ i, A i) B := by
    have hnone := h_indep none
    rw [Option.elim'_none] at hnone
    exact (hnone.mono_right (iSup_le fun i ↦
      le_iSup₂ (f := fun k (_ : k ≠ none) ↦ Option.elim' B A k) (some i)
        (Option.some_ne_none i))).symm
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, b⟩ hxb
    have hval : (∏ i : κ, (x i : G)) * (b : G) = 1 := congrArg Subtype.val hxb
    have hprod_mem : (∏ i : κ, (x i : G)) ∈ ⨆ i, A i :=
      Subgroup.prod_mem _ fun i _ ↦ le_iSup A i.1 (x i).2
    have hb_inv : (b : G)⁻¹ ∈ ⨆ i, A i := (eq_inv_of_mul_eq_one_left hval).symm ▸ hprod_mem
    have hb1 : (b : G) = 1 := hdisjB.le_bot ⟨by simpa using (⨆ i, A i).inv_mem hb_inv, b.2⟩
    have hprod1 : (∏ i : κ, (x i : G)) = 1 := by simpa [hb1] using hval
    have hx1 : ∀ i : κ, x i = 1 := fun i ↦ by
      have hsplit := Finset.mul_prod_erase Finset.univ (fun j : κ ↦ (x j : G)) (Finset.mem_univ i)
      rw [hprod1] at hsplit
      have hxi_mem : (x i : G) ∈ ⨆ (k : Option ι) (_ : k ≠ some i.1), Option.elim' B A k := by
        rw [eq_inv_of_mul_eq_one_left hsplit]
        refine Subgroup.inv_mem _ (Subgroup.prod_mem _ fun j hj ↦ ?_)
        exact le_iSup₂ (f := fun k (_ : k ≠ some i.1) ↦ Option.elim' B A k) (some j.1)
          (fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext (Option.some.inj h))) (x j).2
      exact Subtype.ext ((h_indep (some i.1)).le_bot ⟨(x i).2, hxi_mem⟩)
    exact Prod.ext (funext hx1) (Subtype.ext hb1)
  have hφ_surj : Function.Surjective φ := by
    let T' : Subgroup G := φ.range.map T.subtype
    have hTT' : T ≤ T' := by
      refine sup_le (iSup₂_le fun i hi x hx ↦ ?_) (fun b hb ↦ ?_)
      · let j : κ := ⟨i, (Finset.mem_erase.mp hi).1⟩
        refine ⟨φ (Pi.mulSingle (M := fun k : κ ↦ A k.1) j ⟨x, hx⟩, 1), ⟨_, rfl⟩, ?_⟩
        change (∏ k : κ, ((Pi.mulSingle (M := fun l : κ ↦ A l.1) j ⟨x, hx⟩ k : A k.1) : G)) *
          1 = x
        rw [mul_one, Finset.prod_eq_single j (fun k _ hkj ↦ by simp [Pi.mulSingle_eq_of_ne hkj])
          (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
        simp
      · refine ⟨φ (1, ⟨b, hb⟩), ⟨_, rfl⟩, ?_⟩
        change (∏ _ : κ, ((1 : A _) : G)) * b = b
        simp
    intro ⟨y, hy⟩
    obtain ⟨_, ⟨p, rfl⟩, hpy⟩ := hTT' hy
    exact ⟨p, Subtype.ext hpy⟩
  exact MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

@[simp]
private theorem iSupEraseProdEquiv_mulSingle {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) (A : ι → Subgroup G) (B : Subgroup G)
    (h_indep : iSupIndep (Option.elim' B A)) (i : {i : ι // i ≠ i₀}) (a : A i.1) :
    ((iSupEraseProdEquiv i₀ A B h_indep
      (Pi.mulSingle (M := fun j : {j : ι // j ≠ i₀} ↦ A j.1) i a, 1) :
      ↥((⨆ j ∈ Finset.univ.erase i₀, A j) ⊔ B)) : G) = (a : G) := by
  change (∏ j : {j : ι // j ≠ i₀},
    ((Pi.mulSingle (M := fun k : {k : ι // k ≠ i₀} ↦ A k.1) i a j : A j.1) : G)) * 1 = (a : G)
  rw [mul_one, Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

private theorem isComplement'_iSupErase {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) (A : ι → Subgroup G) (B : Subgroup G)
    (h_indep : iSupIndep (Option.elim' B A)) (h_sup : (⨆ i, A i) ⊔ B = ⊤) :
    (A i₀).IsComplement' ((⨆ i ∈ Finset.univ.erase i₀, A i) ⊔ B) := by
  rw [isComplement'_iff_disjoint_and_sup_eq_top]
  refine ⟨(h_indep (some i₀)).mono_right (sup_le (iSup₂_le fun i hi ↦ ?_) ?_), ?_⟩
  · exact le_iSup₂ (f := fun k (_ : k ≠ some i₀) ↦ Option.elim' B A k) (some i)
      fun h ↦ (Finset.mem_erase.mp hi).1 (Option.some.inj h)
  · exact le_iSup₂ (f := fun k (_ : k ≠ some i₀) ↦ Option.elim' B A k) none (by simp)
  · have h2 : A i₀ ⊔ (⨆ i ∈ Finset.univ.erase i₀, A i) = ⨆ i, A i := by
      refine le_antisymm (sup_le (le_iSup A i₀) (iSup₂_le fun i _ ↦ le_iSup A i))
        (iSup_le fun i ↦ ?_)
      rcases eq_or_ne i i₀ with rfl | hii₀
      · exact le_sup_left
      · exact (le_iSup₂ (f := fun j (_ : j ∈ Finset.univ.erase i₀) ↦ A j) i
          (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩)).trans le_sup_right
    rw [← sup_assoc, h2, h_sup]

private def prodPiSplitHomEquiv {κ : Type*} [Fintype κ] [DecidableEq κ] (M : κ → Type*)
    [∀ i, CommGroup (M i)] (B C : Type*) [CommGroup B] [CommGroup C] :
    (((∀ i, M i) × B) →* C) ≃ (∀ i, M i →* C) × (B →* C) where
  toFun τ :=
    (fun i ↦
      { toFun := fun a ↦ τ (Pi.mulSingle i a, 1)
        map_one' := by rw [Pi.mulSingle_one, ← Prod.one_eq_mk, map_one]
        map_mul' := fun a₁ a₂ ↦ by
          have h : (Pi.mulSingle i (a₁ * a₂), (1 : B)) =
              (Pi.mulSingle i a₁, 1) * (Pi.mulSingle i a₂, 1) := by
            ext j <;> simp [Pi.mulSingle_mul]
          rw [h, map_mul] },
     { toFun := fun b ↦ τ (1, b)
       map_one' := by rw [← Prod.one_eq_mk, map_one]
       map_mul' := fun b₁ b₂ ↦ by
         have h : ((1 : ∀ i, M i), b₁ * b₂) = (1, b₁) * (1, b₂) := by ext <;> simp
         rw [h, map_mul] })
  invFun p :=
    { toFun := fun xb ↦ (∏ i : κ, p.1 i (xb.1 i)) * p.2 xb.2
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Pi.mul_apply, map_mul, Prod.snd_mul, Finset.prod_mul_distrib]
        ac_rfl }
  left_inv τ := MonoidHom.ext fun ⟨x, b⟩ ↦ by
    have hdecomp : (x, b) = (∏ i : κ, (Pi.mulSingle i (x i), (1 : B))) * (1, b) := by
      ext1
      · change x = (∏ i : κ, (Pi.mulSingle i (x i), (1 : B))).1 * 1
        rw [mul_one, Prod.fst_prod]
        exact (Finset.univ_prod_mulSingle x).symm
      · change b = (∏ i : κ, (Pi.mulSingle i (x i), (1 : B))).2 * b
        rw [Prod.snd_prod, Finset.prod_const_one, one_mul]
    conv_rhs => rw [hdecomp]
    simp [map_mul, map_prod]
  right_inv p := Prod.ext (funext fun i ↦ MonoidHom.ext fun a ↦ by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp) (MonoidHom.ext fun b ↦ by simp)

private theorem mem_commonComplements_iff_bijective_split {G : Type*} [CommGroup G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i₀ : ι) (A : ι → Subgroup G) (B : Subgroup G)
    (h_indep : iSupIndep (Option.elim' B A)) (h_sup : (⨆ i, A i) ⊔ B = ⊤)
    (U : {U : Subgroup G // (A i₀).IsComplement' U}) :
    U.1 ∈ commonComplements A ↔
      ∀ i : {i : ι // i ≠ i₀}, Function.Bijective
        ((prodPiSplitHomEquiv (fun j : {j : ι // j ≠ i₀} ↦ A j.1) B (A i₀)
          (monoidHomCongrEquiv (iSupEraseProdEquiv i₀ A B h_indep).symm (MulEquiv.refl _)
            (complementEquivMonoidHom (isComplement'_iSupErase i₀ A B h_indep h_sup) U))).1 i) := by
  let hAT := isComplement'_iSupErase i₀ A B h_indep h_sup
  let eT := iSupEraseProdEquiv i₀ A B h_indep
  let eCompl := complementEquivMonoidHom hAT
  let κ := {i : ι // i ≠ i₀}
  let τ : ∀ i : κ, A i.1 →* A i₀ := fun i ↦
    (prodPiSplitHomEquiv (fun j : κ ↦ A j.1) B (A i₀)
      (monoidHomCongrEquiv eT.symm (MulEquiv.refl _) (eCompl U))).1 i
  have heval : ∀ (i : κ) (a : A i.1),
      τ i a = eCompl U (eT (Pi.mulSingle (M := fun j : κ ↦ A j.1) i a, 1)) := fun i a ↦ by
    change eCompl U (eT.symm.symm (Pi.mulSingle (M := fun j : κ ↦ A j.1) i a, 1)) = _
    rw [MulEquiv.symm_symm]
  change U.1 ∈ commonComplements A ↔ ∀ i : κ, Function.Bijective (τ i)
  constructor
  · intro hU i
    have hUi : (A i.1).IsComplement' U.1 := (mem_commonComplements_iff.mp hU) i.1
    refine ⟨(injective_iff_map_eq_one (τ i)).mpr fun a ha ↦ ?_, fun y ↦ ?_⟩
    · have ha_mem := complementEquivMonoidHom_apply_mul_inv_mem hAT U
        (eT (Pi.mulSingle (M := fun j : κ ↦ A j.1) i a, 1))
      rw [← heval, ha, OneMemClass.coe_one, one_mul, iSupEraseProdEquiv_mulSingle] at ha_mem
      exact Subtype.ext (hUi.disjoint.le_bot ⟨a.2, by simpa using U.1.inv_mem ha_mem⟩)
    · obtain ⟨⟨a, u⟩, hau⟩ := hUi.2 (y : G)
      have hyu : (y : G) * (a : G)⁻¹ ∈ U.1 := by
        have hinv : (u : G) = (y : G) * (a : G)⁻¹ := by
          calc (u : G) = ((a : G) * (u : G)) * (a : G)⁻¹ := by
                  rw [mul_comm (a : G), mul_assoc, mul_inv_cancel, mul_one]
            _ = (y : G) * (a : G)⁻¹ := by rw [show (a : G) * (u : G) = (y : G) from hau]
        exact hinv ▸ u.2
      refine ⟨a, ?_⟩
      rw [heval]
      refine (complementEquivMonoidHom_apply_eq_iff hAT U
        (eT (Pi.mulSingle (M := fun j : κ ↦ A j.1) i a, 1)) y).mpr ?_
      rwa [iSupEraseProdEquiv_mulSingle]
  · intro hbij
    rw [mem_commonComplements_iff]
    intro i
    rcases eq_or_ne i i₀ with rfl | hii₀
    · exact U.2
    · let j : κ := ⟨i, hii₀⟩
      have hdisj : Disjoint (A i) U.1 := by
        rw [disjoint_iff_inf_le]
        rintro x ⟨hxA, hxU⟩
        obtain ⟨t, htx⟩ := (mem_complementEquivMonoidHom_symm_iff hAT (eCompl U)).mp
          (by simpa [eCompl] using hxU)
        have htT : (eCompl U t : G) = x * (t : G) := by
          calc (eCompl U t : G) = ((eCompl U t : G) * (t : G)⁻¹) * (t : G) := by
                  rw [mul_assoc, inv_mul_cancel, mul_one]
            _ = x * (t : G) := by rw [htx]
        have hxT : x ∈ (⨆ k ∈ Finset.univ.erase i₀, A k) ⊔ B := mem_sup_left <|
          (le_iSup₂ (f := fun k (_ : k ∈ Finset.univ.erase i₀) ↦ A k) i
            (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩)) hxA
        have h1 : (eCompl U t : G) = 1 :=
          hAT.disjoint.le_bot ⟨(eCompl U t).2, htT ▸ Subgroup.mul_mem _ hxT t.2⟩
        have hxt1 : x * (t : G) = 1 := htT ▸ h1
        have htA : (t : G) ∈ A i := (eq_inv_of_mul_eq_one_right hxt1) ▸ (A i).inv_mem hxA
        have hte : t = eT (Pi.mulSingle (M := fun k : κ ↦ A k.1) j ⟨(t : G), htA⟩, 1) :=
          Subtype.ext (iSupEraseProdEquiv_mulSingle i₀ A B h_indep j ⟨(t : G), htA⟩).symm
        have htau1 : τ j ⟨(t : G), htA⟩ = 1 := by
          rw [heval, ← hte]
          exact Subtype.ext h1
        have ht_eq1 : (t : G) = 1 :=
          congrArg Subtype.val ((hbij j).1 (htau1.trans (map_one (τ j)).symm))
        simpa [ht_eq1] using hxt1
      have hsup : A i ⊔ U.1 = ⊤ := by
        have hA0 : A i₀ ≤ A i ⊔ U.1 := fun y hy ↦ by
          obtain ⟨a, ha⟩ := (hbij j).2 ⟨y, hy⟩
          have hmem' := complementEquivMonoidHom_apply_mul_inv_mem hAT U
            (eT (Pi.mulSingle (M := fun k : κ ↦ A k.1) j a, 1))
          have ha' : ((eCompl U (eT (Pi.mulSingle (M := fun k : κ ↦ A k.1) j a, 1)) : A i₀) : G) =
              y := congrArg Subtype.val ((heval j a).symm.trans ha)
          have hmem : y * (a : G)⁻¹ ∈ U.1 := by
            rw [← ha', ← iSupEraseProdEquiv_mulSingle i₀ A B h_indep j a]
            exact hmem'
          have hy_eq : y = (a : G) * (y * (a : G)⁻¹) := by
            rw [mul_comm y, ← mul_assoc, mul_inv_cancel, one_mul]
          exact hy_eq ▸ mul_mem (mem_sup_left a.2) (mem_sup_right hmem)
        exact top_unique (U.2.sup_eq_top ▸ sup_le hA0 le_sup_right)
      exact isComplement'_iff_disjoint_and_sup_eq_top.mpr ⟨hdisj, hsup⟩

/-- Counting common complements in an internal direct product $G = (\prod_i A_i) \times B$:
$|\mathcal{X}_G(A)| = \prod_{i \neq i_0} |\mathrm{Iso}(A_{i_0}, A_i)| \cdot
|\mathrm{Hom}(A_{i_0}, B)|$. -/
theorem natCard_commonComplements_of_iSupIndep {G : Type*} [CommGroup G] [Finite G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (A : ι → Subgroup G) (B : Subgroup G)
    (h_indep : iSupIndep (Option.elim' B A)) (h_sup : (⨆ i, A i) ⊔ B = ⊤) :
    Nat.card (commonComplements A) =
      (∏ i ∈ Finset.univ.erase i₀, Nat.card (A i₀ ≃* A i)) * Nat.card (A i₀ →* B) := by
  by_cases hiso : ∀ i, Nonempty (A i₀ ≃* A i)
  · let hAT := isComplement'_iSupErase i₀ A B h_indep h_sup
    let κ := {i : ι // i ≠ i₀}
    let eAll : {U : Subgroup G // (A i₀).IsComplement' U} ≃
        (∀ i : κ, A i.1 →* A i₀) × (B →* A i₀) :=
      (complementEquivMonoidHom hAT).trans <|
        (monoidHomCongrEquiv (iSupEraseProdEquiv i₀ A B h_indep).symm (MulEquiv.refl _)).trans
          (prodPiSplitHomEquiv (fun j : κ ↦ A j.1) B (A i₀))
    let isoEquiv : {U : {U : Subgroup G // (A i₀).IsComplement' U} //
          ∀ i : κ, Function.Bijective ((eAll U).1 i)} ≃
        (∀ i : κ, A i.1 ≃* A i₀) × (B →* A i₀) :=
      { toFun := fun ⟨U, hU⟩ ↦ (fun i ↦ MulEquiv.ofBijective ((eAll U).1 i) (hU i), (eAll U).2)
        invFun := fun p ↦ ⟨eAll.symm (fun i ↦ (p.1 i).toMonoidHom, p.2), fun i ↦ by
          rw [eAll.apply_symm_apply]; exact (p.1 i).bijective⟩
        left_inv := fun ⟨U, _⟩ ↦ Subtype.ext (eAll.symm_apply_apply U)
        right_inv := fun ⟨f, g⟩ ↦ Prod.ext (funext fun i ↦ by ext a; simp) (by simp) }
    have hcard_cc : Nat.card (commonComplements A) =
        Nat.card {U : {U : Subgroup G // (A i₀).IsComplement' U} //
          ∀ i : κ, Function.Bijective ((eAll U).1 i)} :=
      Nat.card_congr
        { toFun := fun ⟨U, hU⟩ ↦
            ⟨⟨U, (mem_commonComplements_iff.mp hU) i₀⟩,
              (mem_commonComplements_iff_bijective_split i₀ A B h_indep h_sup
                ⟨U, (mem_commonComplements_iff.mp hU) i₀⟩).mp hU⟩
          invFun := fun ⟨U, hU⟩ ↦
            ⟨U.1, (mem_commonComplements_iff_bijective_split i₀ A B h_indep h_sup U).mpr hU⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_cc, Nat.card_congr isoEquiv, Nat.card_prod, Nat.card_pi,
      natCard_hom_comm B (A i₀)]
    congr 1
    have hprod_eq : (∏ i : κ, Nat.card (A i.1 ≃* A i₀)) =
        ∏ i : κ, Nat.card (A i₀ ≃* A i.1) :=
      Finset.prod_congr rfl fun i _ ↦ Nat.card_congr ⟨MulEquiv.symm, MulEquiv.symm,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcoe_eq : (∏ i : κ, Nat.card (A i₀ ≃* A i.1)) =
        ∏ i : (Finset.univ.erase i₀), Nat.card (A i₀ ≃* A i.1) :=
      Fintype.prod_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
    rw [hprod_eq, hcoe_eq,
      Finset.prod_coe_sort (Finset.univ.erase i₀) fun i ↦ Nat.card (A i₀ ≃* A i)]
  · push Not at hiso
    obtain ⟨i, hi⟩ := hiso
    have hii₀ : i ≠ i₀ := by rintro rfl; exact hi.false (MulEquiv.refl _)
    have hprod_zero : ∏ j ∈ Finset.univ.erase i₀, Nat.card (A i₀ ≃* A j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩)
        (@Nat.card_of_isEmpty _ hi)
    have hcc_empty : IsEmpty ↥(commonComplements A) := ⟨fun ⟨U, hU⟩ ↦ hi.false
      (((mem_commonComplements_iff.mp hU) i₀).QuotientMulEquiv.symm.trans
        ((mem_commonComplements_iff.mp hU) i).QuotientMulEquiv)⟩
    rw [@Nat.card_of_isEmpty _ hcc_empty, hprod_zero, zero_mul]

private theorem natCard_mulEquiv_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n) ≃* Multiplicative (ZMod n)) = Nat.totient n := by
  have hpow : ∀ (e : Multiplicative (ZMod n) ≃* Multiplicative (ZMod n)) (k : ℕ),
      e (.ofAdd (k : ZMod n)) = .ofAdd ((k : ZMod n) * (e (.ofAdd 1)).toAdd) := fun e k ↦ by
    have hk : (.ofAdd (k : ZMod n) : Multiplicative (ZMod n)) = (.ofAdd 1) ^ k := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [hk, map_pow, ← ofAdd_toAdd (e (.ofAdd 1)), ← ofAdd_nsmul, nsmul_eq_mul, toAdd_ofAdd]
  have heq : (Multiplicative (ZMod n) ≃* Multiplicative (ZMod n)) ≃ (ZMod n)ˣ :=
    { toFun := fun e ↦
        ⟨(e (.ofAdd 1)).toAdd, (e.symm (.ofAdd 1)).toAdd,
          by
            have h2 := hpow e (e.symm (.ofAdd 1)).toAdd.val
            rw [ZMod.natCast_zmod_val, ofAdd_toAdd, e.apply_symm_apply] at h2
            simpa [mul_comm] using (congrArg Multiplicative.toAdd h2).symm,
          by
            have h2 := hpow e (e.symm (.ofAdd 1)).toAdd.val
            rw [ZMod.natCast_zmod_val, ofAdd_toAdd, e.apply_symm_apply] at h2
            simpa using (congrArg Multiplicative.toAdd h2).symm⟩
      invFun := fun u ↦
        { toFun := fun x ↦ .ofAdd ((u : ZMod n) * x.toAdd)
          invFun := fun y ↦ .ofAdd ((u⁻¹ : (ZMod n)ˣ) * y.toAdd)
          left_inv := fun x ↦ by simp [← mul_assoc, ← Units.val_mul]
          right_inv := fun y ↦ by simp [← mul_assoc, ← Units.val_mul]
          map_mul' := fun x y ↦ by simp [mul_add] }
      left_inv := fun e ↦ MulEquiv.ext fun x ↦ by
        have hx := hpow e x.toAdd.val
        rw [ZMod.natCast_zmod_val, ofAdd_toAdd] at hx
        simpa [mul_comm, ofAdd_toAdd] using hx.symm
      right_inv := fun u ↦ Units.ext (by simp) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Counting common complements of cyclic factors of equal order $n$ in
$G = A_1 \times \cdots \times A_t \times B$:
$|\mathcal{X}_G(A)| = \varphi(n)^{t - 1} |\Gamma_n(B)|$. -/
theorem natCard_commonComplements_of_isCyclic_iSupIndep {G : Type*} [CommGroup G] [Finite G]
    {ι : Type*} [Fintype ι] (i₀ : ι) (A : ι → Subgroup G) (B : Subgroup G)
    (h_indep : iSupIndep (Option.elim' B A)) (h_sup : (⨆ i, A i) ⊔ B = ⊤)
    (hcyc : ∀ i, IsCyclic (A i)) {n : ℕ} (hcard : ∀ i, Nat.card (A i) = n) :
    Nat.card (commonComplements A) =
      (Nat.totient n) ^ (Fintype.card ι - 1) * Nat.card (gammaSubgroup B (n : ℤ)) := by
  classical
  have : NeZero n := ⟨(hcard i₀ ▸ Nat.card_pos).ne'⟩
  have he : ∀ i, Nonempty (A i ≃* Multiplicative (ZMod n)) := fun i ↦ by
    have : IsCyclic (A i) := hcyc i
    obtain ⟨ei⟩ := nonempty_mulEquiv_zmod_of_isCyclic (A i)
    exact ⟨hcard i ▸ ei⟩
  let eA (i : ι) : A i ≃* Multiplicative (ZMod n) := Classical.choice (he i)
  rw [natCard_commonComplements_of_iSupIndep i₀ A B h_indep h_sup]
  have hcongr : (∏ i ∈ Finset.univ.erase i₀, Nat.card (A i₀ ≃* A i)) =
      ∏ _i ∈ Finset.univ.erase i₀, Nat.totient n := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq : (A i₀ ≃* A i) ≃ (Multiplicative (ZMod n) ≃* Multiplicative (ZMod n)) :=
      ⟨fun φ ↦ (eA i₀).symm.trans (φ.trans (eA i)), fun ψ ↦ (eA i₀).trans (ψ.trans (eA i).symm),
        fun φ ↦ by ext x; simp, fun ψ ↦ by ext x; simp⟩
    rw [Nat.card_congr heq, natCard_mulEquiv_zmod n]
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Nat.card_congr (monoidHomCongrEquiv (eA i₀) (MulEquiv.refl B)),
    natCard_zmod_monoidHom_eq_gammaSubgroup]

end DirectProduct

end Papers.arxiv_2308_06559
