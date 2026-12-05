module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salma Kuhlmann, Michele Serra,
   "Automorphisms of valued Hahn groups", arXiv:2302.06290 (v4),
   https://arxiv.org/abs/2302.06290v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.HahnGroup.LexOrder
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2302_06290.MatrixDecomposition
public import Papers.arxiv_2302_06290.Skeleton
public import Papers.arxiv_2302_06290.SkeletonLifting

import Mathlib.Data.Rat.Cast.Order

/-!
# Full Order-Automorphism Semidirect Decomposition and Joint Witness

Formalizes the remainder of Section 4 (`sec:matrices`) of Kuhlmann and Serra,
*Automorphisms of valued Hahn groups* (`arXiv:2302.06290`):

1. Remark (L867–870): `uToOAut_mem_oAutRankIdSubgroup`, `uToOAut_leading_eq_self_iff`, and
   `uToOAut_mem_intSkeletonOAut_iff` identifying `U¹` with `Int Aut G` inside `U`.
2. Existence of a complement `Aut_Γ' S(G)` of `Aut_Γ S(G)` in `OrderSkeletonAut Γ A` (L884):
   `orderSkeletonAutRankSection`, `orderSkeletonAutComplement`,
   `isComplement'_orderSkeletonAutRankId`, and `exists_orderSkeletonAut_complement`.
3. Canonical ordered skeleton section on `hahnSumSubgroup Γ A` and Theorem
   `thm:DG-semidirect-enhanced` (L887–897): `oAut_mulEquiv_rankId_semidirect_complement`,
   `thm_DG_semidirect_enhanced`, and `thm_DG_semidirect_enhanced_canonical`.
4. Joint intended-domain non-vacuity witness on `∐ ℤ, ℚ`.
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

section RemarkOnUAndInternal

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

/-- Every unit `u ∈ U` induces a valuation-preserving order automorphism lying in
`oAutRankIdSubgroup (hahnSumSubgroup Γ A)` (L867–868). -/
theorem uToOAut_mem_oAutRankIdSubgroup (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    uToOAut u ∈ oAutRankIdSubgroup (hahnSumSubgroup Γ A) :=
  mem_oAutRankIdSubgroup_iff.mpr fun g ↦ by
    rw [uToOAut_apply_coe]
    exact conrad_lemma0_val u.val.2 g

/-- A unit `u ∈ U` acts as the identity on all leading coefficients of `hahnSumSubgroup Γ A` if
and only if `u ∈ unitriangularSubgroup Γ A` (L868–870). -/
theorem uToOAut_leading_eq_self_iff (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    (∀ (g : hahnSumSubgroup Γ A) (hg : (g : HahnProduct Γ A) ≠ 0),
      ((uToOAut u).1.toAdd g : hahnSumSubgroup Γ A).1 ((g : HahnProduct Γ A).valUntop hg) =
        (g : HahnProduct Γ A) ((g : HahnProduct Γ A).valUntop hg)) ↔
      u ∈ unitriangularSubgroup Γ A := by
  rw [mem_unitriangularSubgroup_iff]
  constructor
  · intro h α
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · let sg : hahnSumSubgroup Γ A := ⟨single α a, single_mem_hahnSumSubgroup α a⟩
      have hne : (sg : HahnProduct Γ A) ≠ 0 := single_ne_zero ha
      have hlead := h sg hne
      have huntop : (sg : HahnProduct Γ A).valUntop hne = α := valUntop_single ha
      rw [huntop] at hlead
      simpa [sg, uToOAut_apply_coe, colFiniteMatrixRingEquivEnd_single] using hlead
  · intro hu g hg
    let γ := (g : HahnProduct Γ A).valUntop hg
    change (((uToOAut u).1.toAdd g : hahnSumSubgroup Γ A) : HahnProduct Γ A) γ =
      (g : HahnProduct Γ A) γ
    have hcoeff : ((uToOAut u).1.toAdd g : hahnSumSubgroup Γ A) =
        colFiniteMatrixRingEquivEnd (u : ColFiniteMatrix Γ A) g := uToOAut_apply_coe u g
    rw [hcoeff, colFiniteMatrixRingEquivEnd_apply_apply]
    rw [Finset.sum_eq_single γ (fun β hβ hne ↦ ?_) (fun hnot ↦ ?_)]
    · rw [hu γ, AddMonoidHom.id_apply]
    · have hle := valUntop_le_of_apply_ne_zero hg
        ((mem_hahnSumSubgroup_iff.mp g.2).mem_toFinset.mp hβ)
      have hlt : γ < β := lt_of_le_of_ne hle hne.symm
      rw [(mem_lowerTriangularOrderSubmonoid_iff.mp u.val.2).1 hlt, AddMonoidHom.zero_apply]
    · exact absurd ((mem_hahnSumSubgroup_iff.mp g.2).mem_toFinset.mpr
        (apply_valUntop_ne_zero hg)) hnot

section ArchimedeanRemark

variable [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]

/-- Every `uToOAut u` induces `OrderIso.refl Γ` on the rank chain (L867–868). -/
theorem uToOAut_rank (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    (oAutOrderSkeletonAutHom isHahnGroup_hahnSumSubgroup (uToOAut u)).rank = OrderIso.refl Γ := by
  rw [oAutOrderSkeletonAutHom_rank]
  exact valAutRankHom_eq isHahnGroup_hahnSumSubgroup _ fun g ↦ by
    simpa [uToOAut_apply_coe] using (conrad_lemma0_val u.val.2 g).symm

/-- The component map induced by `uToOAut u` at `α : Γ` coincides with the diagonal entry
`u.entry α α` (L868–870). -/
theorem uToOAut_comp (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) (α : Γ) (a : A α) :
    orderFiberCast A (DFunLike.congr_fun (uToOAut_rank u) α)
      ((oAutOrderSkeletonAutHom isHahnGroup_hahnSumSubgroup (uToOAut u)).comp α a) =
      (u : ColFiniteMatrix Γ A).entry α α a := by
  have helper : ∀ (δ : Γ) (hδ : δ = α),
      orderFiberCast A hδ (((uToOAut u).1.toAdd ⟨single α a,
        single_mem_hahnSumSubgroup α a⟩ : hahnSumSubgroup Γ A).1 δ) =
        (u : ColFiniteMatrix Γ A).entry α α a := by
    intro δ hδ
    subst hδ
    rw [orderFiberCast_rfl, uToOAut_apply_coe, colFiniteMatrixRingEquivEnd_single]
  rw [oAutOrderSkeletonAutHom_comp]
  exact helper _ (DFunLike.congr_fun (uToOAut_rank u) α)

/-- `uToOAut u` is an internal automorphism in `intSkeletonOAut` if and only if
`u ∈ unitriangularSubgroup Γ A` (L868–870). -/
theorem uToOAut_mem_intSkeletonOAut_iff (u : (lowerTriangularOrderSubmonoid Γ A)ˣ) :
    uToOAut u ∈ intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)) ↔
      u ∈ unitriangularSubgroup Γ A := by
  constructor
  · intro hu
    let u' := u1MulEquivIntSkeletonOAut.symm ⟨uToOAut u, hu⟩
    have heq : uToOAut u'.1 = uToOAut u := by
      rw [← u1MulEquivIntSkeletonOAut_apply u', u1MulEquivIntSkeletonOAut.apply_symm_apply]
    exact uToOAut_injective heq ▸ u'.2
  · intro hu
    exact u1MulEquivIntSkeletonOAut_apply ⟨u, hu⟩ ▸ (u1MulEquivIntSkeletonOAut ⟨u, hu⟩).2

end ArchimedeanRemark

end RemarkOnUAndInternal

section OrderSkeletonAutComplement

variable (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, PartialOrder (A γ)]

/-- Orbit equivalence relation on `Γ` induced by the rank action of `OrderSkeletonAut Γ A`. -/
def rankOrbitSetoid : Setoid Γ where
  r γ₁ γ₂ := ∃ τ : OrderSkeletonAut Γ A, τ.rank γ₁ = γ₂
  iseqv :=
    { refl := fun γ ↦ ⟨1, rfl⟩
      symm := fun {γ₁ γ₂} ⟨τ, hτ⟩ ↦ ⟨τ⁻¹, by rw [← hτ, OrderSkeletonAut.inv_rank,
        τ.rank.symm_apply_apply]⟩
      trans := fun {γ₁ γ₂ γ₃} ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ ⟨τ₂ * τ₁, by simp [h₁, h₂]⟩ }

private noncomputable def orbitRep (c : Quotient (rankOrbitSetoid Γ A)) : Γ :=
  Quotient.out c

private lemma orbitRep_rel (γ : Γ) :
    (rankOrbitSetoid Γ A).r (orbitRep Γ A ⟦γ⟧) γ :=
  Quotient.exact (Quotient.out_eq ⟦γ⟧)

private noncomputable def orbitCompIso (γ : Γ) : A (orbitRep Γ A ⟦γ⟧) ≃+o A γ :=
  let h := orbitRep_rel Γ A γ
  (h.choose.comp (orbitRep Γ A ⟦γ⟧)).trans (orderFiberCast A h.choose_spec)

private lemma orbitRep_apply_eq
    (f : (OrderSkeletonAut.rankHom (Γ := Γ) (A := A)).range) (γ : Γ) :
    orbitRep Γ A ⟦γ⟧ = orbitRep Γ A ⟦f.1 γ⟧ := by
  obtain ⟨τ, hτ⟩ := f.2
  have hrel : (rankOrbitSetoid Γ A).r γ (f.1 γ) := ⟨τ, hτ ▸ rfl⟩
  rw [Quotient.sound hrel]

/-- Splitting homomorphism from `(OrderSkeletonAut.rankHom).range` into `OrderSkeletonAut Γ A`,
providing a complement `Aut_Γ' S(G)` of `orderSkeletonAutRankId Γ A` (L884). -/
noncomputable def orderSkeletonAutRankSection :
    (OrderSkeletonAut.rankHom (Γ := Γ) (A := A)).range →* OrderSkeletonAut Γ A where
  toFun f :=
    { rank := f.1
      comp := fun γ ↦
        ((orbitCompIso Γ A γ).symm.trans (orderFiberCast A (orbitRep_apply_eq Γ A f γ))).trans
          (orbitCompIso Γ A (f.1 γ)) }
  map_one' := by
    refine OrderSkeletonIso.ext rfl fun γ a ↦ ?_
    change orbitCompIso Γ A ((1 : (OrderSkeletonAut.rankHom (Γ := Γ) (A := A)).range).1 γ)
      (orderFiberCast A (orbitRep_apply_eq Γ A 1 γ) ((orbitCompIso Γ A γ).symm a)) = a
    have helper : ∀ (δ : Γ) (hδ : δ = γ) (h : orbitRep Γ A ⟦γ⟧ = orbitRep Γ A ⟦δ⟧),
        orderFiberCast A hδ (orbitCompIso Γ A δ
          (orderFiberCast A h ((orbitCompIso Γ A γ).symm a))) = a := by
      intro δ hδ h
      subst hδ
      rw [orderFiberCast_rfl, orderFiberCast_rfl, OrderAddMonoidIso.apply_symm_apply]
    exact (orderFiberCast_rfl A γ _).symm.trans (helper _ rfl (orbitRep_apply_eq Γ A 1 γ))
  map_mul' f₁ f₂ := by
    refine OrderSkeletonIso.ext rfl fun γ a ↦ ?_
    change orbitCompIso Γ A ((f₁ * f₂).1 γ)
      (orderFiberCast A (orbitRep_apply_eq Γ A (f₁ * f₂) γ) ((orbitCompIso Γ A γ).symm a)) =
      orbitCompIso Γ A (f₁.1 (f₂.1 γ)) (orderFiberCast A (orbitRep_apply_eq Γ A f₁ (f₂.1 γ))
        ((orbitCompIso Γ A (f₂.1 γ)).symm (orbitCompIso Γ A (f₂.1 γ)
          (orderFiberCast A (orbitRep_apply_eq Γ A f₂ γ) ((orbitCompIso Γ A γ).symm a)))))
    rw [OrderAddMonoidIso.symm_apply_apply, orderFiberCast_trans]
    rfl

@[simp]
theorem orderSkeletonAutRankSection_rank
    (f : (OrderSkeletonAut.rankHom (Γ := Γ) (A := A)).range) :
    (orderSkeletonAutRankSection Γ A f).rank = f.1 := by
  rfl

/-- Canonical complement `Aut_Γ' S(G)` of `orderSkeletonAutRankId Γ A` in `OrderSkeletonAut Γ A`
(L884). -/
noncomputable def orderSkeletonAutComplement : Subgroup (OrderSkeletonAut Γ A) :=
  (orderSkeletonAutRankSection Γ A).range

/-- Definitional characterization of `orderSkeletonAutComplement`. -/
theorem orderSkeletonAutComplement_def :
    orderSkeletonAutComplement Γ A = (orderSkeletonAutRankSection Γ A).range := by
  rfl

/-- `orderSkeletonAutRankId Γ A` and `orderSkeletonAutComplement Γ A` are complementary subgroups
of `OrderSkeletonAut Γ A` (L884). -/
theorem isComplement'_orderSkeletonAutRankId :
    (orderSkeletonAutRankId Γ A).IsComplement' (orderSkeletonAutComplement Γ A) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
  intro τ
  let r : (OrderSkeletonAut.rankHom (Γ := Γ) (A := A)).range := ⟨τ.rank, ⟨τ, rfl⟩⟩
  let k : OrderSkeletonAut Γ A := orderSkeletonAutRankSection Γ A r
  refine ⟨(⟨τ * k⁻¹, ?_⟩, ⟨k, r, rfl⟩), inv_mul_cancel_right τ k, ?_⟩
  · rw [SetLike.mem_coe, mem_orderSkeletonAutRankId_iff, OrderSkeletonAut.mul_rank,
      OrderSkeletonAut.inv_rank, orderSkeletonAutRankSection_rank]
    exact r.1.symm_trans_self
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    obtain ⟨r', rfl⟩ := hy
    have hrank : r'.1 = r.1 := by
      have h := congrArg OrderSkeletonAut.rankHom hxy
      rw [map_mul, OrderSkeletonAut.rankHom_apply, OrderSkeletonAut.rankHom_apply,
        mem_orderSkeletonAutRankId_iff.mp hx, orderSkeletonAutRankSection_rank] at h
      change (1 : Γ ≃o Γ) * r'.1 = r.1 at h
      rwa [one_mul] at h
    obtain rfl : r' = r := Subtype.ext hrank
    exact Prod.ext (Subtype.ext (eq_mul_inv_of_mul_eq hxy)) rfl

/-- Existence of a complement `Aut_Γ' S(G)` of `Aut_Γ S(G)` in `OrderSkeletonAut Γ A` (L884). -/
theorem exists_orderSkeletonAut_complement :
    ∃ K : Subgroup (OrderSkeletonAut Γ A), (orderSkeletonAutRankId Γ A).IsComplement' K :=
  ⟨orderSkeletonAutComplement Γ A, isComplement'_orderSkeletonAutRankId Γ A⟩

end OrderSkeletonAutComplement

section FullOrderAutDecomposition

section CanonicalSectionHahnSum

variable (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)]

/-- Every ordered skeleton automorphism lifts canonically to `hahnSumSubgroup Γ A` (L884). -/
theorem canonicalOrderSkeletonLifts_hahnSumSubgroup :
    ∀ τ : OrderSkeletonAut Γ A, CanonicalOrderSkeletonLifts (hahnSumSubgroup Γ A) τ := by
  intro τ
  rw [canonicalOrderSkeletonLifts_iff]
  intro g
  simp only [mem_hahnSumSubgroup_iff, canonicalSkeletonLiftFun_support,
    OrderSkeletonIso.toSkeletonIso_rank]
  exact (Set.finite_image_iff τ.rank.injective.injOn).symm

variable [∀ γ, IsOrderedAddMonoid (A γ)]

/-- Canonical ordered skeleton section `OrderSkeletonAut Γ A →* oAutSubgroup (hahnSumSubgroup Γ A)`
(L884). -/
def hahnSumOrderSkeletonSection :
    OrderSkeletonAut Γ A →* oAutSubgroup (hahnSumSubgroup Γ A) :=
  canonicalOrderSkeletonSection (canonicalOrderSkeletonLifts_hahnSumSubgroup Γ A)

@[simp]
theorem hahnSumOrderSkeletonSection_apply_coe (τ : OrderSkeletonAut Γ A)
    (g : hahnSumSubgroup Γ A) :
    (((hahnSumOrderSkeletonSection Γ A τ).1 g : hahnSumSubgroup Γ A) : HahnProduct Γ A) =
      canonicalSkeletonLiftFun τ.toSkeletonIso g :=
  canonicalOrderSkeletonSection_apply_coe (canonicalOrderSkeletonLifts_hahnSumSubgroup Γ A) τ g

variable [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]

/-- `hahnSumOrderSkeletonSection` is a right inverse of `oAutOrderSkeletonAutHom` on
`hahnSumSubgroup Γ A`. -/
theorem oAutOrderSkeletonAutHom_comp_hahnSumOrderSkeletonSection :
    (oAutOrderSkeletonAutHom (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A))).comp
        (hahnSumOrderSkeletonSection Γ A) =
      MonoidHom.id (OrderSkeletonAut Γ A) :=
  oAutOrderSkeletonAutHom_comp_canonicalOrderSkeletonSection isHahnGroup_hahnSumSubgroup
    (canonicalOrderSkeletonLifts_hahnSumSubgroup Γ A)

/-- `hahnSumOrderSkeletonSection` is injective. -/
theorem hahnSumOrderSkeletonSection_injective :
    Function.Injective (hahnSumOrderSkeletonSection Γ A) :=
  Function.LeftInverse.injective fun τ ↦ by
    simpa using DFunLike.congr_fun
      (oAutOrderSkeletonAutHom_comp_hahnSumOrderSkeletonSection Γ A) τ

end CanonicalSectionHahnSum

section LiftedComplement

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

/-- Image of a subgroup `K ≤ OrderSkeletonAut Γ A` under a section `s` into `oAutSubgroup G`. -/
def liftedOrderSkeletonComplement {G : AddSubgroup (HahnProduct Γ A)}
    (s : OrderSkeletonAut Γ A →* oAutSubgroup G) (K : Subgroup (OrderSkeletonAut Γ A)) :
    Subgroup (oAutSubgroup G) :=
  K.map s

@[simp, grind =]
theorem mem_liftedOrderSkeletonComplement_iff {G : AddSubgroup (HahnProduct Γ A)}
    (s : OrderSkeletonAut Γ A →* oAutSubgroup G) (K : Subgroup (OrderSkeletonAut Γ A))
    {σ : oAutSubgroup G} :
    σ ∈ liftedOrderSkeletonComplement s K ↔ ∃ τ ∈ K, s τ = σ :=
  Iff.rfl

end LiftedComplement

section SemidirectTheorem

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]
  [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]

/-- Under Archimedean nontrivial components, `oAutRankIdSubgroup G` is normal in `oAutSubgroup G`
(L895–896). -/
theorem oAutRankIdSubgroup_normal {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    (oAutRankIdSubgroup G).Normal := by
  rw [oAutRankIdSubgroup_eq_ker hG]
  exact MonoidHom.normal_ker _

/-- For any right inverse `s` of `oAutOrderSkeletonAutHom hG` and any complement `K` of
`orderSkeletonAutRankId Γ A`, `oAutRankIdSubgroup G` and `K.map s` are complementary in
`oAutSubgroup G` (L895–896). -/
theorem oAutRankId_isComplement'_liftedComplement {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsHahnGroup G) {s : OrderSkeletonAut Γ A →* oAutSubgroup G}
    (hs : (oAutOrderSkeletonAutHom hG).comp s = MonoidHom.id (OrderSkeletonAut Γ A))
    {K : Subgroup (OrderSkeletonAut Γ A)} (hK : (orderSkeletonAutRankId Γ A).IsComplement' K) :
    (oAutRankIdSubgroup G).IsComplement' (liftedOrderSkeletonComplement s K) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique] at hK ⊢
  intro σ
  set π := oAutOrderSkeletonAutHom hG
  obtain ⟨⟨⟨τ₀, hτ₀⟩, ⟨k, hk⟩⟩, hfac, huniq⟩ := hK (π σ)
  have hπs : ∀ τ : OrderSkeletonAut Γ A, π (s τ) = τ := DFunLike.congr_fun hs
  refine ⟨(⟨σ * (s k)⁻¹, ?_⟩, ⟨s k, k, hk, rfl⟩), inv_mul_cancel_right σ (s k), ?_⟩
  · rw [oAutRankIdSubgroup_eq_ker hG, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply,
      map_mul, map_inv, hπs k, ← hfac, mul_inv_cancel_right]
    exact mem_orderSkeletonAutRankId_iff.mp hτ₀
  · rintro ⟨⟨n', hn'⟩, ⟨m', hm'⟩⟩ hnm
    obtain ⟨k', hk', rfl⟩ := hm'
    have hπn' : π n' ∈ orderSkeletonAutRankId Γ A := by
      rw [oAutRankIdSubgroup_eq_ker hG, SetLike.mem_coe, MonoidHom.mem_ker,
        MonoidHom.comp_apply] at hn'
      exact mem_orderSkeletonAutRankId_iff.mpr hn'
    have hmul : π n' * k' = π σ := by
      have h := congrArg π hnm
      rwa [map_mul, hπs k'] at h
    have hp := huniq ⟨⟨π n', hπn'⟩, ⟨k', hk'⟩⟩ hmul
    have hk_eq : k' = k := congrArg (fun p ↦ p.2.1) hp
    subst hk_eq
    exact Prod.ext (Subtype.ext (eq_mul_inv_of_mul_eq hnm)) rfl

/-- Conjugation action of `OrderSkeletonAut Γ A` on `oAutRankIdSubgroup (hahnSumSubgroup Γ A)`
via `hahnSumOrderSkeletonSection Γ A`. -/
noncomputable def rankIdComplConjAction :
    OrderSkeletonAut Γ A →* MulAut (oAutRankIdSubgroup (hahnSumSubgroup Γ A)) where
  toFun τ :=
    let g := hahnSumOrderSkeletonSection Γ A τ
    { toFun := fun n ↦
        ⟨g * n.1 * g⁻¹, (oAutRankIdSubgroup_normal isHahnGroup_hahnSumSubgroup).conj_mem _ n.2 _⟩
      invFun := fun n ↦
        ⟨g⁻¹ * n.1 * g, (oAutRankIdSubgroup_normal isHahnGroup_hahnSumSubgroup).conj_mem' _ n.2 _⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc])

@[simp]
theorem rankIdComplConjAction_apply_coe (τ : OrderSkeletonAut Γ A)
    (n : oAutRankIdSubgroup (hahnSumSubgroup Γ A)) :
    ((rankIdComplConjAction τ n : oAutRankIdSubgroup (hahnSumSubgroup Γ A)) :
      oAutSubgroup (hahnSumSubgroup Γ A)) =
      hahnSumOrderSkeletonSection Γ A τ * n.1 * (hahnSumOrderSkeletonSection Γ A τ)⁻¹ := by
  rfl

private noncomputable def rankIdSemidirectComplementEquivOAut
    {K : Subgroup (OrderSkeletonAut Γ A)} (hK : (orderSkeletonAutRankId Γ A).IsComplement' K) :
    ((oAutRankIdSubgroup (hahnSumSubgroup Γ A)) ⋊[(rankIdComplConjAction (Γ := Γ) (A :=
      A)).comp K.subtype] K) ≃*
      oAutSubgroup (hahnSumSubgroup Γ A) :=
  let _ : (oAutRankIdSubgroup (hahnSumSubgroup Γ A)).Normal :=
    oAutRankIdSubgroup_normal isHahnGroup_hahnSumSubgroup
  let hcomp := oAutRankId_isComplement'_liftedComplement isHahnGroup_hahnSumSubgroup
    (oAutOrderSkeletonAutHom_comp_hahnSumOrderSkeletonSection Γ A) hK
  let eK : K ≃* liftedOrderSkeletonComplement (hahnSumOrderSkeletonSection Γ A) K :=
    K.equivMapOfInjective (hahnSumOrderSkeletonSection Γ A)
      (hahnSumOrderSkeletonSection_injective Γ A)
  (SemidirectProduct.congr (MulEquiv.refl _) eK fun _ ↦ MulEquiv.ext fun _ ↦
    Subtype.ext rfl).trans (SemidirectProduct.mulEquivSubgroup hcomp)

/-- Semidirect product decomposition `oAut (∐ A_γ) ≃* oAut_Γ (∐ A_γ) ⋊ K` for any complement `K`
of `orderSkeletonAutRankId Γ A` (L895–896). -/
noncomputable def oAut_mulEquiv_rankId_semidirect_complement {K : Subgroup (OrderSkeletonAut Γ A)}
    (hK : (orderSkeletonAutRankId Γ A).IsComplement' K) :
    oAutSubgroup (hahnSumSubgroup Γ A) ≃*
      ((oAutRankIdSubgroup (hahnSumSubgroup Γ A)) ⋊[(rankIdComplConjAction (Γ := Γ) (A :=
        A)).comp K.subtype] K) :=
  (rankIdSemidirectComplementEquivOAut hK).symm

@[simp]
theorem oAut_mulEquiv_rankId_semidirect_complement_symm_apply
    {K : Subgroup (OrderSkeletonAut Γ A)} (hK : (orderSkeletonAutRankId Γ A).IsComplement' K)
    (x : (oAutRankIdSubgroup (hahnSumSubgroup Γ A)) ⋊[(rankIdComplConjAction (Γ := Γ) (A :=
      A)).comp K.subtype] K) :
    (oAut_mulEquiv_rankId_semidirect_complement hK).symm x =
      x.left.1 * hahnSumOrderSkeletonSection Γ A x.right.1 := by
  rfl

private noncomputable def matSemidirectEquivOAutRankId :
    ((unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
      (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
      (diagonalOrderSubgroup Γ A)) ≃* oAutRankIdSubgroup (hahnSumSubgroup Γ A) :=
  uMulEquivUnitriangularSemidirectDiag.symm.trans uMulEquivOAutRankId

/-- Conjugation action of `K ≤ OrderSkeletonAut Γ A` on `U¹ ⋊ Uᵈ` induced by
`uMulEquivUnitriangularSemidirectDiag` and `hahnSumOrderSkeletonSection`. -/
noncomputable def matrixSemidirectConjAction (K : Subgroup (OrderSkeletonAut Γ A)) :
    K →*
      MulAut ((unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
        (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
        (diagonalOrderSubgroup Γ A)) where
  toFun k :=
    let e := matSemidirectEquivOAutRankId (Γ := Γ) (A := A)
    { toFun := fun m ↦ e.symm (rankIdComplConjAction k.1 (e m))
      invFun := fun m ↦ e.symm ((rankIdComplConjAction k.1).symm (e m))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_mul' := fun _ _ ↦ by simp }
  map_one' := MulEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ by simp [map_mul]

/-- Full semidirect product decomposition `oAut G ≃* (U¹ ⋊ Uᵈ) ⋊ Aut_Γ' S(G)` for any complement
`K = Aut_Γ' S(G)` of `Aut_Γ S(G)` in `OrderSkeletonAut Γ A` (`thm:DG-semidirect-enhanced`). -/
noncomputable def thm_DG_semidirect_enhanced {K : Subgroup (OrderSkeletonAut Γ A)}
    (hK : (orderSkeletonAutRankId Γ A).IsComplement' K) :
    oAutSubgroup (hahnSumSubgroup Γ A) ≃*
      (((unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
        (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
        (diagonalOrderSubgroup Γ A)) ⋊[matrixSemidirectConjAction K] K) :=
  (oAut_mulEquiv_rankId_semidirect_complement hK).trans <|
    SemidirectProduct.congr (matSemidirectEquivOAutRankId (Γ := Γ) (A := A)).symm
      (MulEquiv.refl K) fun k ↦ MulEquiv.ext fun n ↦ by
        change (matSemidirectEquivOAutRankId (Γ := Γ) (A := A)).symm
          (rankIdComplConjAction k.1 n) =
          (matrixSemidirectConjAction K k)
            ((matSemidirectEquivOAutRankId (Γ := Γ) (A := A)).symm n)
        dsimp only [matrixSemidirectConjAction]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          MulEquiv.apply_symm_apply]

@[simp]
theorem thm_DG_semidirect_enhanced_symm_apply {K : Subgroup (OrderSkeletonAut Γ A)}
    (hK : (orderSkeletonAutRankId Γ A).IsComplement' K)
    (x : (((unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
      (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
      (diagonalOrderSubgroup Γ A)) ⋊[matrixSemidirectConjAction K] K)) :
    (thm_DG_semidirect_enhanced hK).symm x =
      uToOAut (x.left.left.1 * x.left.right.1) * hahnSumOrderSkeletonSection Γ A x.right.1 := by
  change (oAut_mulEquiv_rankId_semidirect_complement hK).symm
    ⟨(matSemidirectEquivOAutRankId (Γ := Γ) (A := A)) x.left, x.right⟩ = _
  rw [oAut_mulEquiv_rankId_semidirect_complement_symm_apply]
  change (uMulEquivOAutRankId (uMulEquivUnitriangularSemidirectDiag.symm x.left)).1 * _ = _
  rw [uMulEquivUnitriangularSemidirectDiag_symm_apply, uMulEquivOAutRankId_apply]

/-- Canonical form of `thm:DG-semidirect-enhanced` using `orderSkeletonAutComplement Γ A`. -/
noncomputable def thm_DG_semidirect_enhanced_canonical :
    oAutSubgroup (hahnSumSubgroup Γ A) ≃*
      (((unitriangularSubgroup Γ A) ⋊[(unitriangularSubgroup Γ A).normalizerMonoidHom.comp
        (Subgroup.inclusion ((unitriangularSubgroup Γ A).normalizer_eq_top ▸ le_top))]
        (diagonalOrderSubgroup Γ A)) ⋊[matrixSemidirectConjAction
          (orderSkeletonAutComplement Γ A)] (orderSkeletonAutComplement Γ A)) :=
  thm_DG_semidirect_enhanced (isComplement'_orderSkeletonAutRankId Γ A)

/-- Conjugation action of `K ≤ OrderSkeletonAut Γ A` on `Int Aut G ⋊ Aut_Γ S(G)`. -/
noncomputable def intRankIdSemidirectConjAction (K : Subgroup (OrderSkeletonAut Γ A)) :
    K →*
      MulAut ((intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)))
        ⋊[rankIdConjAction] (orderSkeletonAutRankId Γ A)) where
  toFun k :=
    let e := prop_oAutGamma_direct_product_rankId (Γ := Γ) (A := A)
    { toFun := fun x ↦ e (rankIdComplConjAction k.1 (e.symm x))
      invFun := fun x ↦ e ((rankIdComplConjAction k.1).symm (e.symm x))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_mul' := fun _ _ ↦ by simp }
  map_one' := MulEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ by simp [map_mul]

/-- Alternative skeleton-side decomposition `oAut G ≃* (Int Aut G ⋊ Aut_Γ S(G)) ⋊ Aut_Γ' S(G)`
matching `prop:oAutGamma-G-direct product` in the proof of `thm:DG-semidirect-enhanced` (L895–896).
-/
noncomputable def oAut_mulEquiv_int_semidirect_rankId_semidirect_complement
    {K : Subgroup (OrderSkeletonAut Γ A)} (hK : (orderSkeletonAutRankId Γ A).IsComplement' K) :
    oAutSubgroup (hahnSumSubgroup Γ A) ≃*
      (((intSkeletonOAut (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := A)))
        ⋊[rankIdConjAction] (orderSkeletonAutRankId Γ A))
        ⋊[intRankIdSemidirectConjAction K] K) :=
  (oAut_mulEquiv_rankId_semidirect_complement hK).trans <|
    SemidirectProduct.congr prop_oAutGamma_direct_product_rankId (MulEquiv.refl K) fun _ ↦
      MulEquiv.ext fun _ ↦ by
        simp [intRankIdSemidirectConjAction]

end SemidirectTheorem

end FullOrderAutDecomposition

section IntendedDomainWitness

private def ratScaleOrderIso (q : ℚ) (hq : 0 < q) : ℚ ≃+o ℚ where
  toFun x := q * x
  invFun x := q⁻¹ * x
  left_inv x := by simp [hq.ne']
  right_inv x := by simp [hq.ne']
  map_add' x y := mul_add q x y
  map_le_map_iff' {x y} := mul_le_mul_iff_right₀ hq

/-- Intended-domain joint non-vacuity witness: on `∐ ℤ, ℚ` (non-degenerate infinite-rank Hahn sum
with Archimedean nontrivial ordered components), `IsHahnGroup`, all three factors `U¹`, `Uᵈ`, and
`orderSkeletonAutComplement ℤ (fun _ ↦ ℚ)` are simultaneously nontrivial, and
`thm_DG_semidirect_enhanced_canonical` yields an explicit isomorphism. -/
theorem intended_domain_hahnSum_Z_Q_witness :
    let G := hahnSumSubgroup ℤ (fun _ : ℤ ↦ ℚ)
    IsHahnGroup G ∧
      Nontrivial (unitriangularSubgroup ℤ (fun _ : ℤ ↦ ℚ)) ∧
      Nontrivial (diagonalOrderSubgroup ℤ (fun _ : ℤ ↦ ℚ)) ∧
      Nontrivial (orderSkeletonAutComplement ℤ (fun _ : ℤ ↦ ℚ)) ∧
      Nonempty (oAutSubgroup G ≃*
        (((unitriangularSubgroup ℤ (fun _ : ℤ ↦ ℚ)) ⋊[(unitriangularSubgroup ℤ
          (fun _ : ℤ ↦ ℚ)).normalizerMonoidHom.comp (Subgroup.inclusion
            ((unitriangularSubgroup ℤ (fun _ : ℤ ↦ ℚ)).normalizer_eq_top ▸ le_top))]
          (diagonalOrderSubgroup ℤ (fun _ : ℤ ↦ ℚ))) ⋊[matrixSemidirectConjAction
            (orderSkeletonAutComplement ℤ (fun _ : ℤ ↦ ℚ))]
          (orderSkeletonAutComplement ℤ (fun _ : ℤ ↦ ℚ)))) := by
  let M10 : ColFiniteMatrix ℤ (fun _ : ℤ ↦ ℚ) :=
    { entry := fun α β ↦
        if α = β then AddMonoidHom.id ℚ
        else if α = 1 ∧ β = 0 then AddMonoidHom.id ℚ
        else 0
      col_finite := fun β _ ↦ (({β, (1 : ℤ)} : Finset ℤ).finite_toSet).subset fun α hα ↦ by
        by_contra hmem
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hmem
        exact hα (by simp [hmem.1, hmem.2]) }
  let M10Inv : ColFiniteMatrix ℤ (fun _ : ℤ ↦ ℚ) :=
    { entry := fun α β ↦
        if α = β then AddMonoidHom.id ℚ
        else if α = 1 ∧ β = 0 then -AddMonoidHom.id ℚ
        else 0
      col_finite := fun β _ ↦ (({β, (1 : ℤ)} : Finset ℤ).finite_toSet).subset fun α hα ↦ by
        by_contra hmem
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hmem
        exact hα (by simp [hmem.1, hmem.2]) }
  have hT10 : M10 ∈ lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ ?_, fun α ↦ ⟨OrderAddMonoidIso.refl ℚ, by simp [M10]; rfl⟩⟩
    have hne : α ≠ β := hlt.ne
    have hnot : ¬ (α = 1 ∧ β = 0) := fun ⟨h1, h0⟩ ↦ by omega
    simp [M10, hne, hnot]
  have hT10Inv : M10Inv ∈ lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ ?_, fun α ↦ ⟨OrderAddMonoidIso.refl ℚ, by simp [M10Inv]; rfl⟩⟩
    have hne : α ≠ β := hlt.ne
    have hnot : ¬ (α = 1 ∧ β = 0) := fun ⟨h1, h0⟩ ↦ by omega
    simp [M10Inv, hne, hnot]
  have hmul1 : (⟨M10, hT10⟩ : lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ)) *
      ⟨M10Inv, hT10Inv⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (M10 * M10Inv).entry α β c = (1 : ColFiniteMatrix ℤ (fun _ ↦ ℚ)).entry α β c
    rw [mul_entry_apply_of_subset (S := {β, (1 : ℤ)}) fun γ hγ ↦ by
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      have hne : ¬ (γ = β) := hmem.1
      have hne1 : ¬ (γ = 1) := hmem.2
      exact hγ (by simp [M10Inv, hne, hne1])]
    by_cases h1β : (1 : ℤ) = β
    · subst h1β
      rw [Finset.pair_eq_singleton, Finset.sum_singleton]
      by_cases hα1 : α = 1 <;> simp [M10, M10Inv, hα1]
    · rw [Finset.sum_pair (Ne.symm h1β)]
      by_cases hβ0 : β = 0
      · subst hβ0
        rcases eq_or_ne α 0 with rfl | hα0
        · simp [M10, M10Inv]
        · rcases eq_or_ne α 1 with rfl | hα1
          · simp [M10, M10Inv]
          · simp [M10, M10Inv, hα0, hα1]
      · rcases eq_or_ne α β with rfl | hαβ
        · simp [M10, M10Inv, hβ0, h1β, Ne.symm h1β]
        · simp [M10, M10Inv, hβ0, hαβ, h1β]
  have hmul2 : (⟨M10Inv, hT10Inv⟩ : lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ)) *
      ⟨M10, hT10⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (M10Inv * M10).entry α β c = (1 : ColFiniteMatrix ℤ (fun _ ↦ ℚ)).entry α β c
    rw [mul_entry_apply_of_subset (S := {β, (1 : ℤ)}) fun γ hγ ↦ by
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      have hne : ¬ (γ = β) := hmem.1
      have hne1 : ¬ (γ = 1) := hmem.2
      exact hγ (by simp [M10, hne, hne1])]
    by_cases h1β : (1 : ℤ) = β
    · subst h1β
      rw [Finset.pair_eq_singleton, Finset.sum_singleton]
      by_cases hα1 : α = 1 <;> simp [M10, M10Inv, hα1]
    · rw [Finset.sum_pair (Ne.symm h1β)]
      by_cases hβ0 : β = 0
      · subst hβ0
        rcases eq_or_ne α 0 with rfl | hα0
        · simp [M10, M10Inv]
        · rcases eq_or_ne α 1 with rfl | hα1
          · simp [M10, M10Inv]
          · simp [M10, M10Inv, hα0, hα1]
      · rcases eq_or_ne α β with rfl | hαβ
        · simp [M10, M10Inv, hβ0, h1β, Ne.symm h1β]
        · simp [M10, M10Inv, hβ0, hαβ, h1β]
  let u1 : unitriangularSubgroup ℤ (fun _ : ℤ ↦ ℚ) :=
    ⟨⟨⟨M10, hT10⟩, ⟨M10Inv, hT10Inv⟩, hmul1, hmul2⟩,
      mem_unitriangularSubgroup_iff.mpr fun α ↦ by simp [M10]⟩
  have hu1_ne : u1 ≠ 1 := by
    intro h
    have h10 := congrArg (fun x : unitriangularSubgroup ℤ (fun _ ↦ ℚ) ↦
      (x.1 : ColFiniteMatrix ℤ (fun _ ↦ ℚ)).entry 1 0 1) h
    simp [u1, M10] at h10
  let s2 : ℚ ≃+o ℚ := ratScaleOrderIso 2 (by norm_num)
  let D2 : ColFiniteMatrix ℤ (fun _ : ℤ ↦ ℚ) :=
    { entry := fun α β ↦
        if α = β then if α = 0 then s2.toAddMonoidHom else AddMonoidHom.id ℚ else 0
      col_finite := fun β _ ↦ (Set.finite_singleton β).subset fun α hα ↦ by
        by_contra hne
        have hne' : α ≠ β := hne
        exact hα (by simp [hne']) }
  let D2Inv : ColFiniteMatrix ℤ (fun _ : ℤ ↦ ℚ) :=
    { entry := fun α β ↦
        if α = β then if α = 0 then s2.symm.toAddMonoidHom else AddMonoidHom.id ℚ else 0
      col_finite := fun β _ ↦ (Set.finite_singleton β).subset fun α hα ↦ by
        by_contra hne
        have hne' : α ≠ β := hne
        exact hα (by simp [hne']) }
  have hTD2 : D2 ∈ lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ by simp [D2, hlt.ne], fun α ↦ ?_⟩
    by_cases h0 : α = 0
    · subst h0; exact ⟨s2, by simp [D2]; rfl⟩
    · exact ⟨OrderAddMonoidIso.refl ℚ, by simp [D2, h0]; rfl⟩
  have hTD2Inv : D2Inv ∈ lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ) := by
    rw [mem_lowerTriangularOrderSubmonoid_iff]
    refine ⟨fun {α β} hlt ↦ by simp [D2Inv, hlt.ne], fun α ↦ ?_⟩
    by_cases h0 : α = 0
    · subst h0; exact ⟨s2.symm, by simp [D2Inv]; rfl⟩
    · exact ⟨OrderAddMonoidIso.refl ℚ, by simp [D2Inv, h0]; rfl⟩
  have hdmul1 : (⟨D2, hTD2⟩ : lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ)) *
      ⟨D2Inv, hTD2Inv⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (D2 * D2Inv).entry α β c = (1 : ColFiniteMatrix ℤ (fun _ ↦ ℚ)).entry α β c
    rw [mul_entry_apply_of_subset (S := {β}) fun γ hγ ↦ by
      by_contra hne
      have hne' : γ ≠ β := Finset.mem_singleton.not.mp hne
      exact hγ (by simp [D2Inv, hne'])]
    rw [Finset.sum_singleton]
    rcases eq_or_ne α β with rfl | hne
    · by_cases h0 : α = 0 <;> simp [D2, D2Inv, h0]
    · simp [D2, D2Inv, hne]
  have hdmul2 : (⟨D2Inv, hTD2Inv⟩ : lowerTriangularOrderSubmonoid ℤ (fun _ ↦ ℚ)) *
      ⟨D2, hTD2⟩ = 1 := by
    refine Subtype.ext <| ColFiniteMatrix.ext fun α β ↦ AddMonoidHom.ext fun c ↦ ?_
    change (D2Inv * D2).entry α β c = (1 : ColFiniteMatrix ℤ (fun _ ↦ ℚ)).entry α β c
    rw [mul_entry_apply_of_subset (S := {β}) fun γ hγ ↦ by
      by_contra hne
      have hne' : γ ≠ β := Finset.mem_singleton.not.mp hne
      exact hγ (by simp [D2, hne'])]
    rw [Finset.sum_singleton]
    rcases eq_or_ne α β with rfl | hne
    · by_cases h0 : α = 0 <;> simp [D2, D2Inv, h0]
    · simp [D2, D2Inv, hne]
  let ud : diagonalOrderSubgroup ℤ (fun _ : ℤ ↦ ℚ) :=
    ⟨⟨⟨D2, hTD2⟩, ⟨D2Inv, hTD2Inv⟩, hdmul1, hdmul2⟩,
      mem_diagonalOrderSubgroup_iff.mpr fun {α β} hne ↦ by simp [D2, hne]⟩
  have hud_ne : ud ≠ 1 := by
    intro h
    have h00 := congrArg (fun x : diagonalOrderSubgroup ℤ (fun _ ↦ ℚ) ↦
      (x.1 : ColFiniteMatrix ℤ (fun _ ↦ ℚ)).entry 0 0 1) h
    simp [ud, D2, s2, ratScaleOrderIso] at h00
  let τ : OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ) :=
    { rank := shiftOneOrderIso, comp := fun _ ↦ OrderAddMonoidIso.refl ℚ }
  let k : orderSkeletonAutComplement ℤ (fun _ : ℤ ↦ ℚ) :=
    ⟨orderSkeletonAutRankSection ℤ (fun _ ↦ ℚ) ⟨shiftOneOrderIso, ⟨τ, rfl⟩⟩,
      ⟨⟨shiftOneOrderIso, ⟨τ, rfl⟩⟩, rfl⟩⟩
  have hk_ne : k ≠ 1 := by
    intro h
    have hr := congrArg (fun x : orderSkeletonAutComplement ℤ (fun _ ↦ ℚ) ↦ x.1.rank 0) h
    simp [k, shiftOneOrderIso_apply] at hr
  exact ⟨isHahnGroup_hahnSumSubgroup, ⟨⟨u1, 1, hu1_ne⟩⟩, ⟨⟨ud, 1, hud_ne⟩⟩, ⟨⟨k, 1, hk_ne⟩⟩,
    ⟨thm_DG_semidirect_enhanced_canonical⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2302_06290
