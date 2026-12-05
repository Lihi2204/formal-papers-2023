module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.ReflectionFactorization
public import Papers.arxiv_2306_12846.FiniteClassification
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.GroupTheory.Coxeter.Matrix

/-!
# Classification of Reflection Representations via Admissible Partitions

Subsection 6.2 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups and Homology of
Coxeter Graphs"* (`arXiv:2306.12846`): admissible partitions and quotient Coxeter systems,
universe-polymorphic isomorphism classes `SpannedReflRepIsoClass` and `RRepIsoClass` with the
classification equivalence `spannedReflRepClassificationEquiv`, the trivial partition and sign
representation `coxeterSignRep`, type `A_n` / `\mathfrak{S}_{n+1}` (via `coxeterMatrixA_ne_zero`
and uniqueness of `stdGeomRep` among R-representations), and affine type `Ã_n`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

open scoped TensorProduct

/-! ### Admissible Partitions and Quotient Coxeter Systems -/

section AdmissiblePartitions

variable {B W V : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℂ V]

/-- A partition `P` of `B` is *admissible* for `M` if `partCoxeterEntry M I J ≠ 1` for distinct
parts `I ≠ J` and every part `I` is inseparable with respect to finite entries. -/
def IsAdmissiblePartition (M : CoxeterMatrix B) (P : Setoid.Partitions B) : Prop :=
  (∀ I ∈ P.toSet, ∀ J ∈ P.toSet, I ≠ J → partCoxeterEntry M I J ≠ 1) ∧
    ∀ I ∈ P.toSet, IsFiniteEntryInseparable M I

theorem isAdmissiblePartition_def (M : CoxeterMatrix B) (P : Setoid.Partitions B) :
    IsAdmissiblePartition M P =
      ((∀ I ∈ P.toSet, ∀ J ∈ P.toSet, I ≠ J → partCoxeterEntry M I J ≠ 1) ∧
        ∀ I ∈ P.toSet, IsFiniteEntryInseparable M I) := (rfl)

@[simp] theorem isAdmissiblePartition_iff {M : CoxeterMatrix B} {P : Setoid.Partitions B} :
    IsAdmissiblePartition M P ↔
      (∀ I ∈ P.toSet, ∀ J ∈ P.toSet, I ≠ J → partCoxeterEntry M I J ≠ 1) ∧
        ∀ I ∈ P.toSet, IsFiniteEntryInseparable M I := Iff.rfl

theorem isFiniteEntryInseparable_of_matrix_ne_zero (hm : ∀ r t : B, M r t ≠ 0) (I : Set B) :
    IsFiniteEntryInseparable M I :=
  isFiniteEntryInseparable_iff.mpr fun ⟨_, _, ⟨r, hr⟩, ⟨t, ht⟩, _, _, hz⟩ ↦ hm r t (hz r hr t ht)

theorem isFiniteEntryInseparable_singleton (M : CoxeterMatrix B) (s : B) :
    IsFiniteEntryInseparable M {s} := by
  rw [isFiniteEntryInseparable_iff]; rintro ⟨_, _, ⟨r, hr⟩, ⟨t, ht⟩, hdisj, heq, _⟩
  have hrs : r = s := by simpa using (heq ▸ Or.inl hr : r ∈ ({s} : Set B))
  have hts : t = s := by simpa using (heq ▸ Or.inr ht : t ∈ ({s} : Set B))
  exact Set.disjoint_left.mp hdisj hr (hrs.trans hts.symm ▸ ht)

theorem partOf_eq_of_coprime_entries {P : Setoid.Partitions B} (hP : IsAdmissiblePartition M P)
    {r t s : B} (hrt : partOf P r = partOf P t) (hcop : Nat.Coprime (M s r) (M s t)) :
    partOf P s = partOf P r := by
  by_contra hne
  exact hP.1 _ (partOf P s).2 _ (partOf P r).2 (fun h ↦ hne (Subtype.ext h))
    (Nat.eq_one_of_dvd_coprimes hcop (partCoxeterEntry_dvd M (mem_partOf P s) (mem_partOf P r))
      (partCoxeterEntry_dvd M (mem_partOf P s) (hrt ▸ mem_partOf P t)))

/-- Bundled admissible partition of a Coxeter matrix `M`. -/
@[ext] structure AdmissiblePartition (M : CoxeterMatrix B) where
  /-- The underlying partition of `B`. -/
  partition : Setoid.Partitions B
  /-- Admissibility of `partition` with respect to `M`. -/
  isAdmissible : IsAdmissiblePartition M partition

namespace AdmissiblePartition

theorem subtype_partCoxeterEntry_ne_one (P : AdmissiblePartition M)
    {I J : ↑P.partition.toSet} (hIJ : I ≠ J) : partCoxeterEntry M I.1 J.1 ≠ 1 :=
  P.isAdmissible.1 I.1 I.2 J.1 J.2 (fun h ↦ hIJ (Subtype.ext h))

/-- Quotient Coxeter matrix `(d_{I,J})` indexed by `↑P.partition.toSet`. -/
@[expose] noncomputable def quotCoxeterMatrix (P : AdmissiblePartition M) :
    CoxeterMatrix ↑P.partition.toSet :=
  partCoxeterMatrix M P.partition fun _ _ hIJ ↦ P.subtype_partCoxeterEntry_ne_one hIJ

/-- Quotient Coxeter group `\overline{W}` associated to an admissible partition `P`. -/
abbrev QuotGroup (P : AdmissiblePartition M) : Type _ := P.quotCoxeterMatrix.Group

/-- Canonical surjective quotient homomorphism `π : W →* P.QuotGroup` sending `s ∈ I` to `θ_I`. -/
@[expose] noncomputable def quotHom (P : AdmissiblePartition M) (cs : CoxeterSystem M W) :
    W →* P.QuotGroup :=
  partQuotHom cs P.partition fun _ _ hIJ ↦ P.subtype_partCoxeterEntry_ne_one hIJ

@[simp] theorem quotHom_simple (P : AdmissiblePartition M) (cs : CoxeterSystem M W) (s : B) :
    P.quotHom cs (cs.simple s) = P.quotCoxeterMatrix.simple (partOf P.partition s) :=
  partQuotHom_simple cs P.partition _ s

theorem quotHom_surjective (P : AdmissiblePartition M) (cs : CoxeterSystem M W) :
    Function.Surjective (P.quotHom cs) := partQuotHom_surjective cs P.partition _

theorem isSpannedReflectionRep_comp_quotHom (P : AdmissiblePartition M) (cs : CoxeterSystem M W)
    {barRho : Representation ℂ P.QuotGroup V} :
    IsSpannedReflectionRep cs (barRho.comp (P.quotHom cs)) ↔
      IsSpannedReflectionRep P.quotCoxeterMatrix.toCoxeterSystem barRho :=
  isSpannedReflectionRep_comp_of_surjective_simple barRho (P.quotHom cs)
    (partOf_surjective P.partition) fun s ↦ (P.quotHom_simple cs s).trans
      (congrFun (CoxeterMatrix.toCoxeterSystem_simple P.quotCoxeterMatrix) _).symm

theorem isSpannedReflectionRep_comp_of_isRRep (P : AdmissiblePartition M) (cs : CoxeterSystem M W)
    {barRho : Representation ℂ P.QuotGroup V}
    (hbar : IsRRep P.quotCoxeterMatrix.toCoxeterSystem barRho) :
    IsSpannedReflectionRep cs (barRho.comp (P.quotHom cs)) :=
  (P.isSpannedReflectionRep_comp_quotHom cs).mpr hbar.isSpannedReflectionRep

end AdmissiblePartition

/-- For any reflection representation `ρ` of `(W, S)`, `reflPartition cs ρ` is admissible. -/
theorem isAdmissiblePartition_reflPartition {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) : IsAdmissiblePartition M (reflPartition cs ρ) :=
  ⟨fun I hI J hJ hIJ ↦ partCoxeterEntry_reflPartition_ne_one cs hρ
    (I := ⟨I, hI⟩) (J := ⟨J, hJ⟩) (fun h ↦ hIJ (congrArg Subtype.val h)),
   fun _ hI ↦ isFiniteEntryInseparable_of_mem_reflPartition cs hI⟩

/-- The bundled admissible partition `reflPartition cs ρ` of a reflection representation `ρ`. -/
@[expose] def reflAdmissiblePartition {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) : AdmissiblePartition M :=
  ⟨reflPartition cs ρ, isAdmissiblePartition_reflPartition cs hρ⟩

@[simp] theorem reflAdmissiblePartition_partition {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) :
    (reflAdmissiblePartition cs hρ).partition = reflPartition cs ρ := rfl

end AdmissiblePartitions

/-! ### Classification of Spanned Reflection Representations -/

section ClassificationTheorem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def transportRep {G U₁ U₂ : Type*} [Group G]
    [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]
    (ρ : Representation ℂ G U₁) (e : U₁ ≃ₗ[ℂ] U₂) : Representation ℂ G U₂ where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp [Module.End.mul_eq_comp]

private noncomputable def equivTransportRep {G U₁ U₂ : Type*} [Group G]
    [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]
    (ρ : Representation ℂ G U₁) (e : U₁ ≃ₗ[ℂ] U₂) : ρ.Equiv (transportRep ρ e) :=
  Representation.Equiv.mk e fun _ ↦ by ext x; simp [transportRep]

/-- Canonical small-universe carrier `(K, ρ)` of spanned reflection representations on quotients
`(B →₀ ℂ) ⧸ K`. -/
abbrev SpannedReflRepCarrier : Type _ :=
  (K : Submodule ℂ (B →₀ ℂ)) ×
    {ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K) // IsSpannedReflectionRep cs ρ}

/-- Representation-equivalence setoid on `SpannedReflRepCarrier cs`. -/
@[expose] def spannedReflRepSetoid : Setoid (SpannedReflRepCarrier cs) where
  r x y := Nonempty (x.2.1.Equiv y.2.1)
  iseqv := ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Universe-polymorphic isomorphism classes of spanned reflection representations of `(W, S)`. -/
@[expose] def SpannedReflRepIsoClass : Type _ := Quotient (spannedReflRepSetoid cs)

private noncomputable def spannedModel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsSpannedReflectionRep cs ρ) :
    (x : SpannedReflRepCarrier cs) × ρ.Equiv x.2.1 :=
  let φ : (B →₀ ℂ) →ₗ[ℂ] V :=
    Finsupp.linearCombination ℂ (isSpannedReflectionRep_iff.mp hρ).choose
  have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp <| by
    rw [Finsupp.range_linearCombination, (isSpannedReflectionRep_iff.mp hρ).choose_spec.2]
  let e : V ≃ₗ[ℂ] ((B →₀ ℂ) ⧸ LinearMap.ker φ) := (φ.quotKerEquivOfSurjective hsurj).symm
  ⟨⟨LinearMap.ker φ, ⟨transportRep ρ e, hρ.of_equiv (equivTransportRep ρ e)⟩⟩,
    equivTransportRep ρ e⟩

/-- Canonical isomorphism class in `SpannedReflRepIsoClass cs` from an arbitrary `V : Type*`. -/
noncomputable def toSpannedReflRepIsoClass {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsSpannedReflectionRep cs ρ) : SpannedReflRepIsoClass cs :=
  Quotient.mk (spannedReflRepSetoid cs) (spannedModel cs hρ).1

theorem toSpannedReflRepIsoClass_eq_iff {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ W V₁} {ρ₂ : Representation ℂ W V₂}
    (h₁ : IsSpannedReflectionRep cs ρ₁) (h₂ : IsSpannedReflectionRep cs ρ₂) :
    toSpannedReflRepIsoClass cs h₁ = toSpannedReflRepIsoClass cs h₂ ↔ Nonempty (ρ₁.Equiv ρ₂) := by
  change Quotient.mk (spannedReflRepSetoid cs) _ = Quotient.mk (spannedReflRepSetoid cs) _ ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨f⟩ ↦ ⟨(spannedModel cs h₁).2.trans (f.trans (spannedModel cs h₂).2.symm)⟩,
    fun ⟨f⟩ ↦ ⟨(spannedModel cs h₁).2.symm.trans (f.trans (spannedModel cs h₂).2)⟩⟩

private theorem toSpannedReflRepIsoClass_carrier (x : SpannedReflRepCarrier cs) :
    toSpannedReflRepIsoClass cs x.2.2 = Quotient.mk (spannedReflRepSetoid cs) x :=
  Quotient.sound ⟨(spannedModel cs x.2.2).2.symm⟩

theorem exists_rep_toSpannedReflRepIsoClass_eq (q : SpannedReflRepIsoClass cs) :
    ∃ (K : Submodule ℂ (B →₀ ℂ)) (ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K))
      (hρ : IsSpannedReflectionRep cs ρ), toSpannedReflRepIsoClass cs hρ = q :=
  Quotient.inductionOn q fun x ↦ ⟨x.1, x.2.1, x.2.2, toSpannedReflRepIsoClass_carrier cs x⟩

/-- Canonical small-universe carrier `(K, ρ)` of R-representations on `(B →₀ ℂ) ⧸ K`. -/
abbrev RRepCarrier : Type _ :=
  (K : Submodule ℂ (B →₀ ℂ)) × {ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K) // IsRRep cs ρ}

/-- Representation-equivalence setoid on `RRepCarrier cs`. -/
@[expose] def rRepSetoid : Setoid (RRepCarrier cs) where
  r x y := Nonempty (x.2.1.Equiv y.2.1)
  iseqv := ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Universe-polymorphic isomorphism classes of R-representations of `(W, S)`. -/
@[expose] def RRepIsoClass : Type _ := Quotient (rRepSetoid cs)

private noncomputable def rRepModel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) : (x : RRepCarrier cs) × ρ.Equiv x.2.1 :=
  let m := spannedModel cs hρ.isSpannedReflectionRep
  ⟨⟨m.1.1, ⟨m.1.2.1, hρ.of_equiv m.2⟩⟩, m.2⟩

/-- Canonical isomorphism class in `RRepIsoClass cs` from an arbitrary `V : Type*`. -/
noncomputable def toRRepIsoClass {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) : RRepIsoClass cs :=
  Quotient.mk (rRepSetoid cs) (rRepModel cs hρ).1

theorem toRRepIsoClass_eq_iff {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ W V₁} {ρ₂ : Representation ℂ W V₂}
    (h₁ : IsRRep cs ρ₁) (h₂ : IsRRep cs ρ₂) :
    toRRepIsoClass cs h₁ = toRRepIsoClass cs h₂ ↔ Nonempty (ρ₁.Equiv ρ₂) := by
  change Quotient.mk (rRepSetoid cs) _ = Quotient.mk (rRepSetoid cs) _ ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨f⟩ ↦ ⟨(rRepModel cs h₁).2.trans (f.trans (rRepModel cs h₂).2.symm)⟩,
    fun ⟨f⟩ ↦ ⟨(rRepModel cs h₁).2.symm.trans (f.trans (rRepModel cs h₂).2)⟩⟩

private theorem toRRepIsoClass_carrier (x : RRepCarrier cs) :
    toRRepIsoClass cs x.2.2 = Quotient.mk (rRepSetoid cs) x :=
  Quotient.sound ⟨(rRepModel cs x.2.2).2.symm⟩

theorem exists_rep_toRRepIsoClass_eq (q : RRepIsoClass cs) :
    ∃ (K : Submodule ℂ (B →₀ ℂ)) (ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K))
      (hρ : IsRRep cs ρ), toRRepIsoClass cs hρ = q :=
  Quotient.inductionOn q fun x ↦ ⟨x.1, x.2.1, x.2.2, toRRepIsoClass_carrier cs x⟩

/-- Pullback of an R-representation isomorphism class along `P.quotHom cs`. -/
noncomputable def pullbackRRepIsoClass (P : AdmissiblePartition M) :
    RRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem → SpannedReflRepIsoClass cs :=
  Quotient.lift
    (fun x ↦ toSpannedReflRepIsoClass cs (P.isSpannedReflectionRep_comp_of_isRRep cs x.2.2))
    fun _ _ ⟨e⟩ ↦ (toSpannedReflRepIsoClass_eq_iff cs _ _).mpr
      ⟨Representation.Equiv.mk e.toLinearEquiv fun w ↦
        e.toIntertwiningMap.isIntertwining' (P.quotHom cs w)⟩

@[simp] theorem pullbackRRepIsoClass_toRRepIsoClass (P : AdmissiblePartition M)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {barRho : Representation ℂ P.QuotGroup V}
    (hbar : IsRRep P.quotCoxeterMatrix.toCoxeterSystem barRho) :
    pullbackRRepIsoClass cs P (toRRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem hbar) =
      toSpannedReflRepIsoClass cs (P.isSpannedReflectionRep_comp_of_isRRep cs hbar) := by
  dsimp only [pullbackRRepIsoClass, toRRepIsoClass, Quotient.lift_mk]
  rw [toSpannedReflRepIsoClass_eq_iff]
  let e := (rRepModel P.quotCoxeterMatrix.toCoxeterSystem hbar).2
  exact ⟨Representation.Equiv.mk e.symm.toLinearEquiv fun w ↦
    e.symm.toIntertwiningMap.isIntertwining' (P.quotHom cs w)⟩

private theorem pullbackRRepIsoClass_sigma_injective :
    Function.Injective
      (fun p : (P : AdmissiblePartition M) × RRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem ↦
        pullbackRRepIsoClass cs p.1 p.2) := by
  rintro ⟨P₁, q₁⟩ ⟨P₂, q₂⟩ heq
  obtain ⟨_, b₁, hb₁, rfl⟩ := exists_rep_toRRepIsoClass_eq P₁.quotCoxeterMatrix.toCoxeterSystem q₁
  obtain ⟨_, b₂, hb₂, rfl⟩ := exists_rep_toRRepIsoClass_eq P₂.quotCoxeterMatrix.toCoxeterSystem q₂
  dsimp only at heq
  rw [pullbackRRepIsoClass_toRRepIsoClass, pullbackRRepIsoClass_toRRepIsoClass,
    toSpannedReflRepIsoClass_eq_iff] at heq
  obtain ⟨e⟩ := heq
  have hP : P₁ = P₂ := AdmissiblePartition.ext <|
    (reflPartition_comp_partQuotHom cs P₁.partition _ P₁.isAdmissible.2 hb₁).symm.trans
      ((reflPartition_eq_of_equiv cs e).trans
        (reflPartition_comp_partQuotHom cs P₂.partition _ P₂.isAdmissible.2 hb₂))
  subst hP
  exact Sigma.ext rfl (heq_of_eq ((toRRepIsoClass_eq_iff _ _ _).mpr
    ⟨rRepEquivOfCompPartQuotHom cs P₁.partition _ e⟩))

private noncomputable def classifyModel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsSpannedReflectionRep cs ρ) :
    (P : AdmissiblePartition M) × RRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem :=
  let P := reflAdmissiblePartition cs hρ.isReflectionRep
  ⟨P, toRRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem (isRRep_reflQuotRep cs hρ)⟩

private theorem pullback_classifyModel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsSpannedReflectionRep cs ρ) :
    pullbackRRepIsoClass cs (classifyModel cs hρ).1 (classifyModel cs hρ).2 =
      toSpannedReflRepIsoClass cs hρ := by
  refine (pullbackRRepIsoClass_toRRepIsoClass cs (reflAdmissiblePartition cs hρ.isReflectionRep)
    (isRRep_reflQuotRep cs hρ)).trans ((toSpannedReflRepIsoClass_eq_iff cs _ hρ).mpr ?_)
  have hcomp : (reflQuotRep cs hρ.isReflectionRep).comp
      ((reflAdmissiblePartition cs hρ.isReflectionRep).quotHom cs) = ρ := by
    change (reflQuotRep cs hρ.isReflectionRep).comp (partQuotHom cs (reflPartition cs ρ) _) = ρ
    rw [← reflQuotHom_def cs hρ.isReflectionRep]; exact comp_reflQuotHom_eq cs hρ.isReflectionRep
  exact ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun w ↦
    LinearMap.ext fun v ↦ DFunLike.congr_fun (DFunLike.congr_fun hcomp w) v⟩

/-- Explicit bijection between isomorphism classes of spanned reflection representations of `W`
and pairs `(P, [barRho])` of an admissible partition `P` and a quotient R-representation class. -/
noncomputable def spannedReflRepClassificationEquiv :
    SpannedReflRepIsoClass cs ≃
      (P : AdmissiblePartition M) × RRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem :=
  let toFun : SpannedReflRepIsoClass cs →
      (P : AdmissiblePartition M) × RRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem :=
    Quotient.lift (fun x ↦ classifyModel cs x.2.2) fun x y hxy ↦
      pullbackRRepIsoClass_sigma_injective cs <| (pullback_classifyModel cs x.2.2).trans
        (((toSpannedReflRepIsoClass_eq_iff cs x.2.2 y.2.2).mpr hxy).trans
          (pullback_classifyModel cs y.2.2).symm)
  have hleft : ∀ q, pullbackRRepIsoClass cs (toFun q).1 (toFun q).2 = q := fun q ↦
    Quotient.inductionOn (motive := fun q ↦ pullbackRRepIsoClass cs (toFun q).1 (toFun q).2 = q)
      q fun x ↦ (pullback_classifyModel cs x.2.2).trans (toSpannedReflRepIsoClass_carrier cs x)
  { toFun := toFun
    invFun := fun p ↦ pullbackRRepIsoClass cs p.1 p.2
    left_inv := hleft
    right_inv := fun p ↦
      pullbackRRepIsoClass_sigma_injective cs (hleft (pullbackRRepIsoClass cs p.1 p.2)) }

@[simp] theorem spannedReflRepClassificationEquiv_toSpannedReflRepIsoClass
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V}
    (hρ : IsSpannedReflectionRep cs ρ) :
    spannedReflRepClassificationEquiv cs (toSpannedReflRepIsoClass cs hρ) =
      ⟨reflAdmissiblePartition cs hρ.isReflectionRep,
        toRRepIsoClass
          (reflAdmissiblePartition cs hρ.isReflectionRep).quotCoxeterMatrix.toCoxeterSystem
          (isRRep_reflQuotRep cs hρ)⟩ :=
  pullbackRRepIsoClass_sigma_injective cs <| by
    change (spannedReflRepClassificationEquiv cs).symm
      (spannedReflRepClassificationEquiv cs (toSpannedReflRepIsoClass cs hρ)) =
      pullbackRRepIsoClass cs (classifyModel cs hρ).1 (classifyModel cs hρ).2
    rw [Equiv.symm_apply_apply, pullback_classifyModel]

@[simp] theorem spannedReflRepClassificationEquiv_symm_toRRepIsoClass (P : AdmissiblePartition M)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {barRho : Representation ℂ P.QuotGroup V}
    (hbar : IsRRep P.quotCoxeterMatrix.toCoxeterSystem barRho) :
    (spannedReflRepClassificationEquiv cs).symm
        ⟨P, toRRepIsoClass P.quotCoxeterMatrix.toCoxeterSystem hbar⟩ =
      toSpannedReflRepIsoClass cs (P.isSpannedReflectionRep_comp_of_isRRep cs hbar) :=
  pullbackRRepIsoClass_toRRepIsoClass cs P hbar

end ClassificationTheorem

/-! ### Trivial and Discrete Partitions, and the Sign Representation -/

section ExtremalPartitionsAndSign

variable {B W V : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℂ V]

private theorem partOf_eq_partOf_iff_mkClasses {P : Setoid.Partitions B} {r t : B} :
    partOf P r = partOf P t ↔ Setoid.mkClasses P.toSet P.isPartition.2 r t :=
  ⟨fun h S hS hrS ↦ (partOf_eq_iff (P := P) (I := ⟨S, hS⟩)).mp
      (h.symm.trans ((partOf_eq_iff (P := P) (I := ⟨S, hS⟩)).mpr hrS)),
   fun h ↦ (partOf_eq_iff.mpr (h (partOf P r).1 (partOf P r).2 (mem_partOf P r))).symm⟩

theorem partitions_eq_iff_partOf {P Q : Setoid.Partitions B} :
    P = Q ↔ ∀ r t : B, partOf P r = partOf P t ↔ partOf Q r = partOf Q t := by
  rw [← (Setoid.Partition.orderIso B).symm.injective.eq_iff, Setoid.ext_iff]
  change (∀ r t, Setoid.mkClasses P.toSet P.isPartition.2 r t ↔
      Setoid.mkClasses Q.toSet Q.isPartition.2 r t) ↔ _
  simp only [← partOf_eq_partOf_iff_mkClasses]

/-- Partition of `B` into the nonempty fibers of `f : B → α`. -/
def kerPartition {α : Type*} (f : B → α) : Setoid.Partitions B :=
  Setoid.Partition.orderIso B (Setoid.ker f)

@[simp] theorem partOf_kerPartition_eq_iff {α : Type*} {f : B → α} {r t : B} :
    partOf (kerPartition f) r = partOf (kerPartition f) t ↔ f r = f t := by
  rw [partOf_eq_partOf_iff_mkClasses]
  change ((Setoid.Partition.orderIso B).symm (Setoid.Partition.orderIso B (Setoid.ker f))) r t ↔ _
  rw [OrderIso.symm_apply_apply]; rfl

/-- A partition `P` of `B` is *trivial* if `P = ⊤` (`P.toSet = {univ}` when `B` is nonempty). -/
def IsTrivialPartition (P : Setoid.Partitions B) : Prop := P = ⊤

@[simp] theorem isTrivialPartition_iff {P : Setoid.Partitions B} :
    IsTrivialPartition P ↔ P = ⊤ := Iff.rfl

theorem isTrivialPartition_iff_partOf_eq {P : Setoid.Partitions B} :
    IsTrivialPartition P ↔ ∀ r t : B, partOf P r = partOf P t := by
  have htop : ∀ r t : B, partOf (⊤ : Setoid.Partitions B) r = partOf ⊤ t := fun r t ↦ by
    rw [partOf_eq_partOf_iff_mkClasses, ← (Setoid.Partition.orderIso B).map_top]
    change ((Setoid.Partition.orderIso B).symm (Setoid.Partition.orderIso B ⊤)) r t
    rw [OrderIso.symm_apply_apply]; trivial
  rw [isTrivialPartition_iff, partitions_eq_iff_partOf]
  exact ⟨fun h r t ↦ (h r t).mpr (htop r t), fun h r t ↦ iff_of_true (h r t) (htop r t)⟩

theorem top_partition_toSet [Nonempty B] : (⊤ : Setoid.Partitions B).toSet = {Set.univ} := by
  rw [← (Setoid.Partition.orderIso B).map_top]; change (⊤ : Setoid B).classes = {Set.univ}
  ext I; exact ⟨by rintro ⟨_, rfl⟩; simp, by rintro rfl; exact ⟨Classical.arbitrary B, by simp⟩⟩

theorem isTrivialPartition_iff_toSet_eq_singleton_univ [Nonempty B] {P : Setoid.Partitions B} :
    IsTrivialPartition P ↔ P.toSet = {Set.univ} := by
  rw [isTrivialPartition_iff, Setoid.Partitions.ext_iff, top_partition_toSet]

/-- A partition `P` of `B` is *discrete* if `P = ⊥`, i.e., every part is a singleton `{s}`. -/
def IsDiscretePartition (P : Setoid.Partitions B) : Prop := P = ⊥

@[simp] theorem isDiscretePartition_iff {P : Setoid.Partitions B} :
    IsDiscretePartition P ↔ P = ⊥ := Iff.rfl

theorem isDiscretePartition_iff_partOf_injective {P : Setoid.Partitions B} :
    IsDiscretePartition P ↔ Function.Injective (partOf P) := by
  have hbot : ∀ {r t : B}, partOf (⊥ : Setoid.Partitions B) r = partOf ⊥ t ↔ r = t := by
    intro r t; rw [partOf_eq_partOf_iff_mkClasses, ← (Setoid.Partition.orderIso B).map_bot]
    change ((Setoid.Partition.orderIso B).symm (Setoid.Partition.orderIso B ⊥)) r t ↔ r = t
    rw [OrderIso.symm_apply_apply]; rfl
  rw [isDiscretePartition_iff, partitions_eq_iff_partOf]; simp only [hbot]
  exact ⟨fun h r t hrt ↦ (h r t).mp hrt, fun hinj r t ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩⟩

theorem not_isDiscretePartition_iff {P : Setoid.Partitions B} :
    ¬ IsDiscretePartition P ↔ ∃ r t : B, r ≠ t ∧ partOf P r = partOf P t := by
  rw [isDiscretePartition_iff_partOf_injective, Function.Injective]; push Not
  exact ⟨fun ⟨r, t, h, hne⟩ ↦ ⟨r, t, hne, h⟩, fun ⟨r, t, hne, h⟩ ↦ ⟨r, t, h, hne⟩⟩

theorem isDiscretePartition_iff_forall_singleton {P : Setoid.Partitions B} :
    IsDiscretePartition P ↔ ∀ I ∈ P.toSet, ∃ s : B, I = {s} := by
  rw [isDiscretePartition_iff_partOf_injective]
  refine ⟨fun hinj I hI ↦ ?_, fun hsing r t hrt ↦ ?_⟩
  · obtain ⟨s, hs⟩ := Setoid.nonempty_of_mem_partition P.isPartition hI
    exact ⟨s, Set.ext fun x ↦ ⟨fun hx ↦ hinj ((partOf_eq_iff (I := ⟨I, hI⟩)).mpr hx |>.trans
      ((partOf_eq_iff (I := ⟨I, hI⟩)).mpr hs).symm), fun hx ↦ hx.symm ▸ hs⟩⟩
  · obtain ⟨s, hs⟩ := hsing (partOf P r).1 (partOf P r).2
    exact (by simpa [hs] using mem_partOf P r : r = s).trans
      (by simpa [hs] using (hrt ▸ mem_partOf P t : t ∈ (partOf P r).1) : t = s).symm

@[simp] theorem partCoxeterEntry_singleton_singleton (M : CoxeterMatrix B) (r t : B) :
    partCoxeterEntry M {r} {t} = M r t :=
  Nat.dvd_antisymm (partCoxeterEntry_dvd M (Set.mem_singleton r) (Set.mem_singleton t))
    ((dvd_partCoxeterEntry_iff M {r} {t} (M r t)).mpr fun _ hx _ hy _ ↦ by
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy])

/-- The discrete partition `⊥` is admissible for every Coxeter matrix `M`. -/
theorem isAdmissiblePartition_bot (M : CoxeterMatrix B) : IsAdmissiblePartition M ⊥ := by
  have hsing := isDiscretePartition_iff_forall_singleton.mp
    (isDiscretePartition_iff.mpr (rfl : (⊥ : Setoid.Partitions B) = ⊥))
  refine isAdmissiblePartition_iff.mpr ⟨fun I hI J hJ hne ↦ ?_, fun I hI ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hsing I hI; obtain ⟨t, rfl⟩ := hsing J hJ
    rw [partCoxeterEntry_singleton_singleton]
    exact M.off_diagonal r t fun hrt ↦ hne (congrArg Set.singleton hrt)
  · obtain ⟨s, rfl⟩ := hsing I hI; exact isFiniteEntryInseparable_singleton M s

/-- Bundled discrete admissible partition `⊥`. -/
@[expose] def discreteAdmissiblePartition (M : CoxeterMatrix B) : AdmissiblePartition M :=
  ⟨⊥, isAdmissiblePartition_bot M⟩

/-- A spanned reflection representation has discrete `reflPartition` iff it is an
R-representation. -/
theorem isDiscretePartition_reflPartition_iff_isRRep {ρ : Representation ℂ W V}
    (hρ : IsSpannedReflectionRep cs ρ) :
    IsDiscretePartition (reflPartition cs ρ) ↔ IsRRep cs ρ := by
  rw [isDiscretePartition_iff_partOf_injective]
  refine ⟨fun hinj ↦ ?_, fun hR r t hpart ↦ ?_⟩
  · obtain ⟨α, hα, hspan⟩ := isSpannedReflectionRep_iff.mp hρ
    refine isRRep_iff.mpr ⟨α, hα, hspan, fun r t hrt hm ↦ Classical.byContradiction fun hdep ↦ ?_⟩
    have hsim : reflSim cs ρ r t := (reflSim_iff cs hρ.isReflectionRep).mpr
      ⟨hm, (areProportionalReflections_iff_not_linearIndependent cs hα).mpr hdep⟩
    obtain ⟨I, hI, hrI, htI⟩ := (reflApprox_iff_exists_part cs).mp (reflApprox_of_reflSim cs hsim)
    exact hrt (hinj ((partOf_eq_iff (I := ⟨I, hI⟩)).mpr hrI |>.trans
      ((partOf_eq_iff (I := ⟨I, hI⟩)).mpr htI).symm))
  · obtain ⟨α, hα, _, hli⟩ := isRRep_iff.mp hR
    have hbot : ∀ {x y : B}, Relation.EqvGen (reflSim cs ρ) x y → x = y := fun hxy ↦ by
      induction hxy with
      | rel u v huv =>
        rw [reflSim_def] at huv; rcases huv with rfl | ⟨hm, hprop⟩
        · rfl
        · exact Classical.byContradiction fun huv_ne ↦
            (areProportionalReflections_iff_not_linearIndependent cs hα).mp hprop
              (hli u v huv_ne hm)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hbot ((reflApprox_iff cs).mp (reflApprox_of_mem_part cs
      (partOf (reflPartition cs ρ) r).2 (mem_partOf _ r) (hpart ▸ mem_partOf _ t)))

/-- The one-dimensional complex sign representation of `(W, S)`, sending `cs.simple s` to `-1`. -/
noncomputable def coxeterSignRep : Representation ℂ W ℂ := cs.lift ⟨fun _ ↦ -1, fun _ _ ↦ by simp⟩

@[simp] theorem coxeterSignRep_simple (s : B) : coxeterSignRep cs (cs.simple s) = -1 :=
  cs.lift_apply_simple _ s

theorem coxeterSignRep_simple_apply (s : B) (z : ℂ) :
    coxeterSignRep cs (cs.simple s) z = -z := by
  rw [coxeterSignRep_simple, LinearMap.neg_apply, one_apply_eq_self]

theorem isReflectionAt_coxeterSignRep (s : B) :
    IsReflectionAt (coxeterSignRep cs (cs.simple s)) (1 : ℂ) := by
  refine isReflectionAt_iff.mpr ⟨⊥, isReflectionFor_iff.mpr
    ⟨one_ne_zero, ?_, by simp, fun v hv ↦ by simp_all⟩⟩
  rw [(Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, Module.finrank_self]

theorem isReflectionRep_coxeterSignRep : IsReflectionRep cs (coxeterSignRep cs) :=
  isReflectionRep_iff.mpr fun s ↦ (isReflectionAt_coxeterSignRep cs s).isReflection

theorem isSpannedReflectionRep_coxeterSignRep [Nonempty B] :
    IsSpannedReflectionRep cs (coxeterSignRep cs) := by
  refine isSpannedReflectionRep_iff.mpr ⟨fun _ ↦ (1 : ℂ), isReflectionAt_coxeterSignRep cs, ?_⟩
  have hrange : Set.range (fun _ : B ↦ (1 : ℂ)) = {(1 : ℂ)} :=
    Set.ext fun _ ↦ ⟨fun ⟨_, hz⟩ ↦ hz.symm, fun hz ↦ ⟨Classical.arbitrary B, hz.symm⟩⟩
  rw [hrange, Submodule.eq_top_iff']
  exact fun z ↦ Submodule.mem_span_singleton.mpr ⟨z, by simp⟩

/-- On nonempty `B`, `⊤` is admissible iff `Set.univ` is finite-entry inseparable. -/
theorem isAdmissiblePartition_top_iff [Nonempty B] :
    IsAdmissiblePartition M ⊤ ↔ IsFiniteEntryInseparable M Set.univ := by
  rw [isAdmissiblePartition_iff, top_partition_toSet]; simp

/-- Bundled trivial admissible partition `⊤` when `B` is nonempty and `Set.univ` is
inseparable. -/
@[expose] def trivialAdmissiblePartition [Nonempty B] (h : IsFiniteEntryInseparable M Set.univ) :
    AdmissiblePartition M := ⟨⊤, isAdmissiblePartition_top_iff.mpr h⟩

/-- The quotient Coxeter group of `trivialAdmissiblePartition h` is isomorphic to
`Multiplicative (ZMod 2)`. -/
noncomputable def trivialAdmissiblePartition_quotGroupMulEquiv [Nonempty B]
    (h : IsFiniteEntryInseparable M Set.univ) :
    (trivialAdmissiblePartition h).QuotGroup ≃* Multiplicative (ZMod 2) := by
  let P := trivialAdmissiblePartition h; let csQ := P.quotCoxeterMatrix.toCoxeterSystem
  let I₀ : ↑P.partition.toSet := ⟨Set.univ, by
    change Set.univ ∈ (⊤ : Setoid.Partitions B).toSet; rw [top_partition_toSet]; simp⟩
  have huniq : ∀ I : ↑P.partition.toSet, I = I₀ := fun I ↦ Subtype.ext <| by
    have hI : I.1 ∈ (⊤ : Setoid.Partitions B).toSet := I.2
    rwa [top_partition_toSet, Set.mem_singleton_iff] at hI
  let s₀ : P.QuotGroup := csQ.simple I₀
  have hsq : s₀ * s₀ = 1 := csQ.simple_mul_simple_self I₀
  let u₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hu₁_ne : u₁ ≠ 1 := by decide
  have hu₁_sq : u₁ * u₁ = 1 := by decide
  have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = u₁ := fun x ↦ by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
  let toHom : P.QuotGroup →* Multiplicative (ZMod 2) := csQ.lift ⟨fun _ ↦ u₁, fun I J ↦ by
    rw [huniq I, huniq J, P.quotCoxeterMatrix.diagonal, pow_one]; exact hu₁_sq⟩
  let invHom : Multiplicative (ZMod 2) →* P.QuotGroup :=
    { toFun := fun x ↦ if x = 1 then 1 else s₀, map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;>
          simp [hu₁_sq, hu₁_ne, hsq] }
  have hto : toHom s₀ = u₁ := csQ.lift_apply_simple _ I₀
  refine MonoidHom.toMulEquiv toHom invHom (csQ.ext_simple fun I ↦ ?_) (MonoidHom.ext fun x ↦ ?_)
  · rw [huniq I, MonoidHom.comp_apply, MonoidHom.id_apply]
    change (if toHom s₀ = 1 then 1 else s₀) = s₀
    rw [hto]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hu₁_ne
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]; rcases hcases x with rfl | rfl
    · change toHom (if (1 : Multiplicative (ZMod 2)) = 1 then 1 else s₀) = 1; simp
    · change toHom (if u₁ = 1 then 1 else s₀) = u₁
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hu₁_ne, hto]

/-- `reflPartition cs (coxeterSignRep cs) = ⊤` iff `Set.univ` is finite-entry inseparable. -/
theorem reflPartition_coxeterSignRep_eq_top_iff [Nonempty B] :
    reflPartition cs (coxeterSignRep cs) = ⊤ ↔ IsFiniteEntryInseparable M Set.univ := by
  refine ⟨fun h ↦ isAdmissiblePartition_top_iff.mp
    (h ▸ isAdmissiblePartition_reflPartition cs (isReflectionRep_coxeterSignRep cs)),
    fun hconn ↦ isTrivialPartition_iff.mp (isTrivialPartition_iff_partOf_eq.mpr fun r t ↦ ?_)⟩
  by_contra hne
  let J : Set B := {x : B | reflApprox cs (coxeterSignRep cs) r x}
  rw [isFiniteEntryInseparable_iff] at hconn
  refine hconn ⟨J, Set.univ \ J, ⟨r, reflApprox_refl cs _ r⟩,
    ⟨t, Set.mem_univ t, fun htJ ↦ hne <| by
      obtain ⟨I, hI, hrI, htI⟩ := (reflApprox_iff_exists_part cs).mp htJ
      exact (partOf_eq_iff (I := ⟨I, hI⟩)).mpr hrI |>.trans
        ((partOf_eq_iff (I := ⟨I, hI⟩)).mpr htI).symm⟩,
    disjoint_sdiff_self_right, (Set.union_sdiff_cancel (Set.subset_univ J)).symm,
    fun u hu v hv ↦ ?_⟩
  by_contra hm
  exact hv.2 (reflApprox_trans cs hu (reflApprox_of_reflSim cs
    ((reflSim_iff cs (isReflectionRep_coxeterSignRep cs)).mpr ⟨hm,
      (areProportionalReflections_iff cs).mpr ⟨1, 1, isReflectionAt_coxeterSignRep cs u,
        isReflectionAt_coxeterSignRep cs v, 1, by simp⟩⟩)))

/-- Any spanned reflection representation with trivial `reflPartition` is equivalent to
`coxeterSignRep cs`. -/
theorem equiv_coxeterSignRep_of_isTrivialPartition [Nonempty B] {ρ : Representation ℂ W V}
    (hρ : IsSpannedReflectionRep cs ρ) (htriv : IsTrivialPartition (reflPartition cs ρ)) :
    Nonempty (ρ.Equiv (coxeterSignRep cs)) := by
  have hset : (reflPartition cs ρ).toSet = {Set.univ} :=
    isTrivialPartition_iff_toSet_eq_singleton_univ.mp htriv
  let I₀ : ↑(reflPartition cs ρ).toSet := ⟨Set.univ, by rw [hset]; simp⟩
  have huniq : ∀ I : ↑(reflPartition cs ρ).toSet, I = I₀ := fun I ↦
    Subtype.ext (Set.mem_singleton_iff.mp (hset ▸ I.2))
  let v₀ : V := classReflectionVec cs hρ.isReflectionRep I₀
  have hv₀_ne : v₀ ≠ 0 := (isReflectionAt_classReflectionVec_rep cs hρ.isReflectionRep I₀).ne_zero
  have hspan : Submodule.span ℂ {v₀} = ⊤ := by
    have htop := span_classReflectionVec_eq_top cs hρ
    have hrange : Set.range (classReflectionVec cs hρ.isReflectionRep) = {v₀} :=
      Set.ext fun _ ↦ ⟨fun ⟨I, hI⟩ ↦ hI ▸ congrArg _ (huniq I), fun hx ↦ ⟨I₀, hx.symm⟩⟩
    rwa [hrange] at htop
  let φ : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v₀
  let e : ℂ ≃ₗ[ℂ] V := LinearEquiv.ofBijective φ ⟨fun _ _ hxy ↦ smul_left_injective ℂ hv₀_ne hxy,
    LinearMap.range_eq_top.mp (by rw [LinearMap.range_toSpanSingleton, hspan])⟩
  refine ⟨(Representation.Equiv.mk e fun w ↦ cs.simple_induction
    (p := fun g ↦ e.toLinearMap ∘ₗ coxeterSignRep cs g = ρ g ∘ₗ e.toLinearMap) w
    (fun s ↦ LinearMap.ext fun c ↦ ?_) (by ext; simp) (fun _ _ h₁ h₂ ↦ by
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])).symm⟩
  have hs :=
    (isReflectionAt_classReflectionVec cs hρ.isReflectionRep I₀ (Set.mem_univ s)).apply_self
  change φ (coxeterSignRep cs (cs.simple s) c) = ρ (cs.simple s) (φ c)
  rw [coxeterSignRep_simple_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.toSpanSingleton_apply, map_smul, hs, neg_smul, smul_neg]

/-- When `Set.univ` is inseparable, a spanned reflection representation has trivial
`reflPartition` iff it is equivalent to `coxeterSignRep cs`. -/
theorem isTrivialPartition_reflPartition_iff_equiv_coxeterSignRep [Nonempty B]
    (h : IsFiniteEntryInseparable M Set.univ) {ρ : Representation ℂ W V}
    (hρ : IsSpannedReflectionRep cs ρ) :
    IsTrivialPartition (reflPartition cs ρ) ↔ Nonempty (ρ.Equiv (coxeterSignRep cs)) :=
  ⟨equiv_coxeterSignRep_of_isTrivialPartition cs hρ, fun ⟨e⟩ ↦ by
    rw [isTrivialPartition_iff, reflPartition_eq_of_equiv cs e]
    exact (reflPartition_coxeterSignRep_eq_top_iff cs).mpr h⟩

/-- The quotient Coxeter group of `trivialAdmissiblePartition h` has a unique isomorphism class of
R-representations. -/
noncomputable instance instUniqueRRepIsoClassTrivial [Nonempty B]
    (h : IsFiniteEntryInseparable M Set.univ) :
    Unique (RRepIsoClass (trivialAdmissiblePartition h).quotCoxeterMatrix.toCoxeterSystem) := by
  let csQ := (trivialAdmissiblePartition h).quotCoxeterMatrix.toCoxeterSystem
  have hmem : ∀ x : ↑(trivialAdmissiblePartition h).partition.toSet, x.1 = Set.univ := fun x ↦ by
    have hx : x.1 ∈ (⊤ : Setoid.Partitions B).toSet := x.2
    rwa [top_partition_toSet, Set.mem_singleton_iff] at hx
  let _ : Nonempty ↑(trivialAdmissiblePartition h).partition.toSet := ⟨⟨Set.univ, by
    change Set.univ ∈ (⊤ : Setoid.Partitions B).toSet; rw [top_partition_toSet]; simp⟩⟩
  have _ : Subsingleton ↑(trivialAdmissiblePartition h).partition.toSet :=
    ⟨fun a b ↦ Subtype.ext ((hmem a).trans (hmem b).symm)⟩
  have hR : IsRRep csQ (coxeterSignRep csQ) := by
    obtain ⟨α, hα, hspan⟩ :=
      isSpannedReflectionRep_iff.mp (isSpannedReflectionRep_coxeterSignRep csQ)
    exact isRRep_iff.mpr ⟨α, hα, hspan, fun r t hrt _ ↦ absurd (Subsingleton.elim r t) hrt⟩
  exact { default := toRRepIsoClass csQ hR
          uniq := fun q ↦ by
            obtain ⟨_, bar, hbar, rfl⟩ := exists_rep_toRRepIsoClass_eq csQ q
            obtain ⟨e⟩ := equiv_coxeterSignRep_of_isTrivialPartition csQ
              hbar.isSpannedReflectionRep
              (isTrivialPartition_iff_partOf_eq.mpr fun r t ↦ congrArg _ (Subsingleton.elim r t))
            exact (toRRepIsoClass_eq_iff csQ hbar hR).mpr ⟨e⟩ }

private theorem sigma_eq_of_unique {α : Type*} {β : α → Type*} {a₁ a₂ : α} {b₁ : β a₁}
    {b₂ : β a₂} (ha : a₁ = a₂) [Unique (β a₂)] : (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩ := by
  subst ha
  exact congrArg (Sigma.mk a₁) ((Unique.eq_default b₁).trans (Unique.eq_default b₂).symm)

/-- Under `spannedReflRepClassificationEquiv`, `(⊤, default)` corresponds to `coxeterSignRep`. -/
theorem spannedReflRepClassificationEquiv_coxeterSignRep [Nonempty B]
    (h : IsFiniteEntryInseparable M Set.univ) :
    (spannedReflRepClassificationEquiv cs).symm ⟨trivialAdmissiblePartition h, default⟩ =
      toSpannedReflRepIsoClass cs (isSpannedReflectionRep_coxeterSignRep cs) := by
  apply (spannedReflRepClassificationEquiv cs).injective
  rw [Equiv.apply_symm_apply, spannedReflRepClassificationEquiv_toSpannedReflRepIsoClass]
  exact (sigma_eq_of_unique
    (AdmissiblePartition.ext ((reflPartition_coxeterSignRep_eq_top_iff cs).mpr h))).symm

end ExtremalPartitionsAndSign

/-! ### Type `A_n` and the Symmetric Group `\mathfrak{S}_{n+1}` -/

section ExampleTypeA

private theorem fiber_congr {B α : Type*} (f : B → α) {y z : B} (h : f y = f z) :
    {x : B | f x = f y} = {x : B | f x = f z} :=
  Set.ext fun x ↦ by change f x = f y ↔ f x = f z; rw [h]

private theorem kerPartition_toSet_two {B α : Type*} (f : B → α) (y₁ y₂ : B) (S₁ S₂ : Set B)
    (h₁ : {x | f x = f y₁} = S₁) (h₂ : {x | f x = f y₂} = S₂)
    (hcov : ∀ y : B, f y = f y₁ ∨ f y = f y₂) : (kerPartition f).toSet = {S₁, S₂} :=
  Set.ext fun I ↦ ⟨fun ⟨y, hy⟩ ↦ (hcov y).imp
      (fun h ↦ hy.trans ((fiber_congr f h).trans h₁))
      (fun h ↦ hy.trans ((fiber_congr f h).trans h₂)),
    by rintro (rfl | rfl); exacts [⟨y₁, h₁.symm⟩, ⟨y₂, h₂.symm⟩]⟩

private theorem kerPartition_toSet_three {B α : Type*} (f : B → α) (y₁ y₂ y₃ : B)
    (S₁ S₂ S₃ : Set B) (h₁ : {x | f x = f y₁} = S₁) (h₂ : {x | f x = f y₂} = S₂)
    (h₃ : {x | f x = f y₃} = S₃) (hcov : ∀ y : B, f y = f y₁ ∨ f y = f y₂ ∨ f y = f y₃) :
    (kerPartition f).toSet = {S₁, S₂, S₃} :=
  Set.ext fun I ↦ ⟨fun ⟨y, hy⟩ ↦ (hcov y).imp
      (fun h ↦ hy.trans ((fiber_congr f h).trans h₁))
      (Or.imp (fun h ↦ hy.trans ((fiber_congr f h).trans h₂))
        (fun h ↦ hy.trans ((fiber_congr f h).trans h₃))),
    by rintro (rfl | rfl | rfl); exacts [⟨y₁, h₁.symm⟩, ⟨y₂, h₂.symm⟩, ⟨y₃, h₃.symm⟩]⟩

private theorem fin_fiber1 {m : ℕ} {α : Type*} (f : Fin m → α) (y a : Fin m)
    (h : ∀ x : Fin m, f x = f y ↔ x = a) : {x : Fin m | f x = f y} = {a} :=
  Set.ext fun x ↦ (h x).trans Set.mem_singleton_iff.symm

private theorem fin_fiber2 {m : ℕ} {α : Type*} (f : Fin m → α) (y a b : Fin m)
    (h : ∀ x : Fin m, f x = f y ↔ x = a ∨ x = b) : {x : Fin m | f x = f y} = {a, b} :=
  Set.ext fun x ↦ (h x).trans (by simp)

private theorem kerPartition_admissible_nontriv_nondisc {m : ℕ} {M : CoxeterMatrix (Fin m)}
    (m_val : Fin m → Fin m → ℕ) (hM : ∀ r t, M r t = m_val r t) (hm0 : ∀ r t, m_val r t ≠ 0)
    {α : Type*} (f : Fin m → α)
    (hdvd : ∀ a b : Fin m, f a ≠ f b →
      (∀ r t : Fin m, f r = f a → f t = f b → 2 ∣ m_val r t) ∨
      (∀ r t : Fin m, f r = f a → f t = f b → 3 ∣ m_val r t))
    {u v : Fin m} (huv : f u ≠ f v) {r t : Fin m} (hrt : r ≠ t) (hfrt : f r = f t) :
    IsAdmissiblePartition M (kerPartition f) ∧
      ¬ IsTrivialPartition (kerPartition f) ∧ ¬ IsDiscretePartition (kerPartition f) := by
  refine ⟨⟨fun I hI J hJ hIJ ↦ ?_,
      fun I _ ↦ isFiniteEntryInseparable_of_matrix_ne_zero (fun x y ↦ hM x y ▸ hm0 x y) I⟩,
    fun htriv ↦
      huv (partOf_kerPartition_eq_iff.mp (isTrivialPartition_iff_partOf_eq.mp htriv u v)),
    not_isDiscretePartition_iff.mpr ⟨r, t, hrt, partOf_kerPartition_eq_iff.mpr hfrt⟩⟩
  obtain ⟨a, ha⟩ := hI; obtain ⟨b, hb⟩ := hJ
  have hne : ∀ d : ℕ, d ≠ 1 → (∀ x y : Fin m, f x = f a → f y = f b → d ∣ m_val x y) →
      partCoxeterEntry M I J ≠ 1 := fun d hd1 hd h1 ↦ hd1 <|
    Nat.dvd_one.mp (h1 ▸ (dvd_partCoxeterEntry_iff M I J d).mpr fun x hx y hy _ ↦
      hM x y ▸ hd x y (by simpa [ha] using hx) (by simpa [hb] using hy))
  have hfab : f a ≠ f b := fun h ↦ hIJ (ha.trans ((fiber_congr f h).trans hb.symm))
  exact (hdvd a b hfab).elim (hne 2 (by decide)) (hne 3 (by decide))

theorem coxeterMatrixA_ne_zero (n : ℕ) (i j : Fin n) : CoxeterMatrix.A n i j ≠ 0 := by
  rw [TauCeti.coxeterMatrixA_apply]; split_ifs <;> omega

theorem typeAGraph_adj_iff (n : ℕ) (i j : Fin n) :
    (CoxeterMatrix.A n).graph.Adj i j ↔ (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
  rw [CoxeterMatrix.graph_adj, TauCeti.coxeterMatrixA_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, ne_eq]; split_ifs with h <;> simp [h]

theorem typeAGraph_connected {n : ℕ} (hn : 1 ≤ n) : (CoxeterMatrix.A n).graph.Connected := by
  have hreach : ∀ (m : ℕ) (hm : m < n), (CoxeterMatrix.A n).graph.Reachable ⟨0, hn⟩ ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => exact fun _ ↦ .refl _
    | succ k ih => exact fun hk ↦
        (ih (by omega)).trans (((typeAGraph_adj_iff n _ _).mpr (Or.inr rfl)).reachable)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun i j ↦ (hreach i.val i.isLt).symm.trans (hreach j.val j.isLt)⟩

theorem typeAGraph_card_edgeFinset {n : ℕ} (hn : 1 ≤ n)
    [Fintype (CoxeterMatrix.A n).graph.edgeSet] :
    (CoxeterMatrix.A n).graph.edgeFinset.card = n - 1 := by
  classical
  let G := (CoxeterMatrix.A n).graph
  let φ : Fin (n - 1) → G.edgeFinset := fun k ↦ ⟨s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩),
    SimpleGraph.mem_edgeFinset.mpr ((typeAGraph_adj_iff n _ _).mpr (Or.inr rfl))⟩
  have hbij : Function.Bijective φ := ⟨fun i j hij ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        dsimp only at hv1 hv2; omega,
    fun ⟨e, he⟩ ↦ Sym2.ind (fun u v he ↦ by
      rcases (typeAGraph_adj_iff n u v).mp (SimpleGraph.mem_edgeFinset.mp he) with h | h
      · have hvu : (⟨v.val + 1, by omega⟩ : Fin n) = u := Fin.ext h
        exact ⟨⟨v.val, by omega⟩, Subtype.ext (by simp [φ, hvu, Sym2.eq_swap])⟩
      · have huv : (⟨u.val + 1, by omega⟩ : Fin n) = v := Fin.ext h
        exact ⟨⟨u.val, by omega⟩, Subtype.ext (by simp [φ, huv])⟩) e he⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin, Fintype.card_coe] at hcard; exact hcard.symm

theorem subsingleton_firstHomology_typeAGraph (n : ℕ) :
    Subsingleton (CoxeterMatrix.A n).graph.FirstHomology := by
  classical
  let G := (CoxeterMatrix.A n).graph; have : Fintype G.edgeSet := Fintype.ofFinite _
  have h0 : Module.finrank ℤ G.FirstHomology = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨O, hO⟩ := G.exists_isOrientation
      have : IsEmpty O := ⟨fun o ↦ Fin.elim0 o.1.fst⟩
      have : Subsingleton G.ChainOne := (G.chainOneEquivFinsupp hO).toEquiv.subsingleton
      exact Module.finrank_zero_of_subsingleton
    · have hconn := typeAGraph_connected hn
      have : Unique G.ConnectedComponent := ⟨⟨G.connectedComponentMk ⟨0, hn⟩⟩,
        fun C ↦ C.ind fun v ↦ SimpleGraph.ConnectedComponent.sound (hconn v ⟨0, hn⟩)⟩
      have hsum := SimpleGraph.finrank_firstHomology_add_card_verts G
      rw [Fintype.card_fin, typeAGraph_card_edgeFinset hn, Nat.card_unique] at hsum; omega
  exact (Module.finrank_zero_iff (R := ℤ) (M := G.FirstHomology)).mp h0

theorem typeAAngle_eq_oneAngle (n : ℕ) (ang : FiniteGGRAngle (CoxeterMatrix.A n)) :
    ang = oneAngle (CoxeterMatrix.A n) (coxeterMatrixA_ne_zero n) := by
  rw [FiniteGGRAngle.ext_iff']; intro i j
  by_cases hij : i = j
  · subst hij; simp
  · have h1 := ang.one_le hij; have h2 := ang.two_mul_le hij
    have hle : CoxeterMatrix.A n i j ≤ 3 := by
      rw [TauCeti.coxeterMatrixA_apply]; split_ifs <;> omega
    rw [oneAngle_k_of_ne _ hij]; omega

private theorem exists_ggrRep_surjective_of_isRRep {B W V : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hm : ∀ r t : B, M r t ≠ 0)
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) :
    ∃ (c : FiniteGGRCoeff M) (π : (B →₀ ℂ) →ₗ[ℂ] V),
      Function.Surjective π ∧ (∀ g : W, π ∘ₗ ggrRep cs c g = ρ g ∘ₗ π) ∧
      (∀ v ∈ LinearMap.ker π, ∀ s : B, ggrRep cs c (cs.simple s) v = v) := by
  classical
  obtain ⟨α, hα, hspan, hli⟩ := isRRep_iff.mp hρ
  have pair_data : ∀ {r t : B} (_ : r ≠ t),
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : 2 * k ≤ M r t) (a_r a_t : ℂˣ),
        ρ (cs.simple r) (α t) = α t +
          (2 * ((a_r : ℂ) / (a_t : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • α r ∧
        ρ (cs.simple t) (α r) = α r +
          (2 * ((a_t : ℂ) / (a_r : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • α t := by
    intro r t hrt
    obtain ⟨k, hk, hkm, a_r, a_t, ψ, hψr, hψt⟩ :=
      exists_rhoK_equiv_pairSubrepresentation cs hrt (hm r t) (hα r) (hα t) (hli r t hrt (hm r t))
    have step (g e_in e_out s x y) (u v : ℂˣ) (hg : dihedralPairHom cs r t g = cs.simple s)
        (hrho : rhoK (M r t) k hk hkm g e_in =
          e_in + (2 * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • e_out)
        (hin : (ψ e_in : V) = (u : ℂ) • x) (hout : (ψ e_out : V) = (v : ℂ) • y) :
        ρ (cs.simple s) x = x +
          (2 * ((v : ℂ) / (u : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • y := by
      have hi := congrArg (fun z ↦ (u⁻¹ : ℂ) • z.1)
        (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) e_in)
      simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, hrho, map_add,
        map_smul, Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
        MonoidHom.comp_apply, hg, Submodule.coe_add, Submodule.coe_smul, hin, hout, smul_add,
        smul_smul, inv_mul_cancel₀ (Units.ne_zero u), one_smul] at hi
      rw [← hi]; congr 2; field_simp
    exact ⟨k, hk, hkm, a_r, a_t,
      step (.sr 0) (Pi.single 1 1) (Pi.single 0 1) r (α t) (α r) a_t a_r
        (dihedralPairHom_sr_zero cs r t)
        ((rhoK_sr_zero_single_one hk hkm).trans (add_comm _ _)) hψt hψr,
      step (.sr 1) (Pi.single 0 1) (Pi.single 1 1) t (α r) (α t) a_r a_t
        (dihedralPairHom_sr_one cs r t) (rhoK_sr_one_single_zero hk hkm) hψr hψt⟩
  have hne : ∀ {x y : B}, WellOrderingRel x y → x ≠ y :=
    fun h heq ↦ irrefl_of WellOrderingRel _ (heq ▸ h)
  let kfn : B → B → ℕ := fun r t ↦
    if h : WellOrderingRel r t then (pair_data (hne h)).choose
    else if h' : WellOrderingRel t r then (pair_data (hne h')).choose else 0
  let afn : B → B → ℂˣ := fun r t ↦
    if h : WellOrderingRel r t then (pair_data (hne h)).choose_spec.2.2.choose
    else if h' : WellOrderingRel t r then
      (pair_data (hne h')).choose_spec.2.2.choose_spec.choose else 1
  have hpair : ∀ {r t : B}, r ≠ t → 1 ≤ kfn r t ∧ 2 * kfn r t ≤ M r t ∧
      ρ (cs.simple r) (α t) = α t + (2 * ((afn r t : ℂ) / (afn t r : ℂ)) *
        (Real.cos ((kfn r t : ℝ) * Real.pi / M r t) : ℂ)) • α r := fun {r t} hrt ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | heq | h
    · simp only [kfn, afn, h, asymm_of WellOrderingRel h, ↓reduceDIte]
      exact ⟨(pair_data (hne h)).choose_spec.1, (pair_data (hne h)).choose_spec.2.1,
        (pair_data (hne h)).choose_spec.2.2.choose_spec.choose_spec.1⟩
    · exact absurd heq hrt
    · simp only [kfn, afn, h, asymm_of WellOrderingRel h, ↓reduceDIte]
      refine ⟨(pair_data (hne h)).choose_spec.1,
        (pair_data (hne h)).choose_spec.2.1.trans_eq (M.symmetric t r), ?_⟩
      simpa [M.symmetric t r] using
        (pair_data (hne h)).choose_spec.2.2.choose_spec.choose_spec.2
  let c : FiniteGGRCoeff M :=
    ⟨⟨kfn, fun r t ↦ by
        rcases trichotomous_of WellOrderingRel r t with h | rfl | h
        · simp [kfn, h, asymm_of WellOrderingRel h]
        · simp [kfn]
        · simp [kfn, h, asymm_of WellOrderingRel h],
      fun r ↦ by simp [kfn, irrefl_of WellOrderingRel r],
      fun hrt ↦ (hpair hrt).1, fun hrt ↦ (hpair hrt).2.1⟩,
      afn, fun r ↦ by simp [afn, irrefl_of WellOrderingRel r]⟩
  let π : (B →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ α
  have hint : ∀ g : W, π ∘ₗ ggrRep cs c g = ρ g ∘ₗ π := fun g ↦
    cs.simple_induction (p := fun y ↦ π ∘ₗ ggrRep cs c y = ρ y ∘ₗ π) g
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ by
        simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, ggrRep_simple, π]
        by_cases hrt : r = t
        · subst hrt; rw [ggrSimpleEnd_single_self, map_neg, Finsupp.linearCombination_single,
            one_smul, (hα r).apply_self]
        · rw [ggrSimpleEnd_single_of_ne c hrt, map_add, map_smul,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single,
            one_smul, one_smul]
          exact ((hpair hrt).2.2).symm)
      (by simp [Module.End.one_eq_id]) fun _ _ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc]
  refine ⟨c, π, LinearMap.range_eq_top.mp (by rw [Finsupp.range_linearCombination, hspan]),
    hint, fun v hv s ↦ Classical.byContradiction fun hne_fix ↦ ?_⟩
  have hinv : ∀ x ∈ LinearMap.ker π, ggrRep cs c (cs.simple s) x ∈ LinearMap.ker π :=
    fun x hx ↦ LinearMap.mem_ker.mpr <| by
      have hc := LinearMap.congr_fun (hint (cs.simple s)) x
      simp only [LinearMap.comp_apply] at hc; rw [hc, LinearMap.mem_ker.mp hx, map_zero]
  exact (hα s).ne_zero (by
    simpa [π] using LinearMap.mem_ker.mp
      ((isReflectionAt_ggrRep_simple cs c s).alpha_mem_of_not_fixed hinv hv hne_fix))

private theorem two_mul_stdGeomForm_typeA_basis (n : ℕ) (i j : Fin n) :
    (2 : ℂ) * stdGeomForm (CoxeterMatrix.A n) (stdGeomBasis (Fin n) i) (stdGeomBasis (Fin n) j) =
      (if j = i then (2 : ℂ) else 0) - (if (j : ℕ) + 1 = i then 1 else 0) -
        (if (i : ℕ) + 1 = j then 1 else 0) := by
  rw [stdGeomForm_apply_basis, TauCeti.coxeterMatrixA_apply]
  by_cases hij : i = j
  · subst hij; simp [Real.cos_pi]
  · have hji : j ≠ i := Ne.symm hij
    by_cases hleft : (j : ℕ) + 1 = i
    · simp [hij, hji, hleft, show ¬ (i : ℕ) + 1 = j by omega, Real.cos_pi_div_three]
    · by_cases hright : (i : ℕ) + 1 = j <;>
        simp [hij, hji, hleft, hright, Real.cos_pi_div_three, Real.cos_pi_div_two]

private theorem sum_fin_ite_val {n : ℕ} (x : Fin n → ℂ) (m : ℕ) :
    (∑ j : Fin n, if j.val = m then x j else 0) = if hm : m < n then x ⟨m, hm⟩ else 0 := by
  by_cases hm : m < n
  · have heq : ∀ j : Fin n, (j.val = m) ↔ j = ⟨m, hm⟩ :=
      fun j ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
    simp only [heq, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ↓reduceIte, hm, ↓reduceDIte]
  · rw [Finset.sum_eq_zero fun j _ ↦ ?_]
    · simp [hm]
    · split_ifs with h
      · exact absurd (h ▸ j.isLt) hm
      · rfl

private theorem stdGeomRep_typeA_fixed_eq_zero {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (v : ℂ ⊗[ℝ] (Fin n →₀ ℝ))
    (hfix : ∀ s : Fin n, stdGeomRep cs (cs.simple s) v = v) : v = 0 := by
  let x : Fin n → ℂ := fun j ↦ (stdGeomBasis (Fin n)).repr v j
  have hv_sum : v = ∑ j : Fin n, x j • stdGeomBasis (Fin n) j :=
    ((stdGeomBasis (Fin n)).sum_repr v).symm
  let z : ℕ → ℂ := fun m ↦ if hm : m < n then x ⟨m, hm⟩ else 0
  have hz_rec : ∀ k : ℕ, k < n →
      2 * z k - (if k = 0 then 0 else z (k - 1)) - z (k + 1) = 0 := fun k hk ↦ by
    let i : Fin n := ⟨k, hk⟩
    have hs := congrArg (fun u ↦ v - u) ((hfix i).symm.trans (stdGeomRep_simple_apply cs i v))
    have hform0 : 2 * stdGeomForm (CoxeterMatrix.A n) (stdGeomBasis (Fin n) i) v = 0 :=
      (smul_eq_zero.mp (by simpa [sub_sub_cancel] using hs.symm)).resolve_right
        ((stdGeomBasis (Fin n)).ne_zero i)
    rw [hv_sum, map_sum, Finset.mul_sum] at hform0
    have hterm : ∀ j : Fin n, 2 * stdGeomForm (CoxeterMatrix.A n) (stdGeomBasis (Fin n) i)
        (x j • stdGeomBasis (Fin n) j) = (if j = i then 2 * x j else 0) -
          (if (j : ℕ) + 1 = k then x j else 0) - (if j.val = k + 1 then x j else 0) := fun j ↦ by
      rw [map_smul, smul_eq_mul, mul_left_comm 2 (x j) _, two_mul_stdGeomForm_typeA_basis]
      change x j * ((if j = i then 2 else 0) - (if (j : ℕ) + 1 = k then 1 else 0) -
        (if k + 1 = j.val then 1 else 0)) = _
      have hswap : (if k + 1 = j.val then (1 : ℂ) else 0) = if j.val = k + 1 then 1 else 0 := by
        by_cases h : j.val = k + 1
        · rw [h]
        · have h' : k + 1 ≠ j.val := Ne.symm h; simp [h, h']
      rw [hswap]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, sum_fin_ite_val] at hform0
    have hs1 : (∑ j : Fin n, if j = i then 2 * x j else 0) = 2 * z k := by
      rw [Finset.sum_ite_eq' Finset.univ i]; simp [z, hk, i]
    have hs2 : (∑ j : Fin n, if (j : ℕ) + 1 = k then x j else 0) =
        if k = 0 then 0 else z (k - 1) := by
      rcases k with _ | m
      · simp
      · simp_rw [Nat.add_right_cancel_iff, sum_fin_ite_val]; rfl
    rwa [hs1, hs2] at hform0
  have hz_lin : ∀ m : ℕ, m ≤ n → z m = ((m + 1 : ℕ) : ℂ) * z 0 := fun m ↦
    Nat.strongRecOn m fun m ih hm ↦ by
      rcases m with _ | _ | k
      · simp
      · have h0 := hz_rec 0 (by omega); simp only [↓reduceIte, sub_zero] at h0
        push_cast; linear_combination -h0
      · have hk := hz_rec (k + 1) (by omega)
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
        rw [show z (k + 2) = 2 * z (k + 1) - z k by linear_combination -hk,
          ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]
        push_cast; ring
  have hz0 : z 0 = 0 := by
    have hlast := hz_lin n le_rfl; simp only [z, lt_irrefl, ↓reduceDIte] at hlast
    exact (mul_eq_zero.mp hlast.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [hv_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hxj : x j = z j.val := by simp [z, j.isLt]
  rw [hxj, hz_lin j.val j.isLt.le, hz0, mul_zero, zero_smul]

/-- Every R-representation of a Coxeter system of type `A_n` (`CoxeterMatrix.A n`) is equivalent
to `stdGeomRep cs`. -/
theorem equiv_stdGeomRep_of_isRRep_typeA {n : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) :
    Nonempty (ρ.Equiv (stdGeomRep cs)) := by
  obtain ⟨c, π, hsurj, hint, hker_fix⟩ :=
    exists_ggrRep_surjective_of_isRRep cs (coxeterMatrixA_ne_zero n) hρ
  let c₀ := oneCoeff (CoxeterMatrix.A n) (coxeterMatrixA_ne_zero n)
  let p₁ : (ang : FiniteGGRAngle (CoxeterMatrix.A n)) ×
      (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ) := ⟨c.toFiniteGGRAngle, c.assocChar⟩
  let p₂ : (ang : FiniteGGRAngle (CoxeterMatrix.A n)) ×
      (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ) := ⟨c₀.toFiniteGGRAngle, c₀.assocChar⟩
  have hp : p₁ = p₂ := by
    have hang : p₁.1 = p₂.1 := typeAAngle_eq_oneAngle n c.toFiniteGGRAngle
    have hsub : ∀ ang : FiniteGGRAngle (CoxeterMatrix.A n),
        Subsingleton ang.assocGraph.FirstHomology := fun ang ↦ by
      rw [typeAAngle_eq_oneAngle n ang, oneAngle_assocGraph]
      exact subsingleton_firstHomology_typeAGraph n
    have h_eq : ∀ {ang₁ ang₂ : FiniteGGRAngle (CoxeterMatrix.A n)} (h : ang₁ = ang₂)
        (χ₁ : Multiplicative ang₁.assocGraph.FirstHomology →* ℂˣ)
        (χ₂ : Multiplicative ang₂.assocGraph.FirstHomology →* ℂˣ),
        (⟨ang₁, χ₁⟩ : (ang : FiniteGGRAngle (CoxeterMatrix.A n)) ×
          (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)) = ⟨ang₂, χ₂⟩ := by
      rintro ang₁ ang₂ rfl χ₁ χ₂
      congr 1
      have := hsub ang₁
      apply MonoidHom.ext; intro u; obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective u
      rw [Subsingleton.elim z 0, ofAdd_zero, map_one, map_one]
    exact h_eq hang c.assocChar c₀.assocChar
  obtain ⟨e_one⟩ := (ggrRep_equiv_iff cs).mpr hp
  let e_geom : (stdGeomRep cs).Equiv (ggrRep cs c) :=
    (stdGeomRepEquivGgrRep cs (coxeterMatrixA_ne_zero n)).trans e_one.symm
  let ψ : (ℂ ⊗[ℝ] (Fin n →₀ ℝ)) →ₗ[ℂ] V := π ∘ₗ e_geom.toLinearMap
  have hψ_inj : Function.Injective ψ := LinearMap.ker_eq_bot.mp <|
    (Submodule.eq_bot_iff _).mpr fun v hv ↦ stdGeomRep_typeA_fixed_eq_zero cs v fun s ↦ by
      have hi := LinearMap.congr_fun (e_geom.toIntertwiningMap.isIntertwining' (cs.simple s)) v
      simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at hi
      exact e_geom.injective (hi.trans (hker_fix (e_geom v) hv s))
  exact ⟨(Representation.Equiv.mk
    (LinearEquiv.ofBijective ψ ⟨hψ_inj, hsurj.comp e_geom.toLinearEquiv.surjective⟩) fun g ↦ by
      change (π ∘ₗ e_geom.toLinearMap) ∘ₗ stdGeomRep cs g = ρ g ∘ₗ (π ∘ₗ e_geom.toLinearMap)
      rw [LinearMap.comp_assoc, e_geom.toIntertwiningMap.isIntertwining' g,
        ← LinearMap.comp_assoc, hint g, LinearMap.comp_assoc]).symm⟩

/-- On `\mathfrak{S}_{n+1}` (`TauCeti.permCoxeterSystem (n + 1)`), a complex representation is an
R-representation iff it is equivalent to `stdGeomRep`. -/
theorem isRRep_permCoxeterSystem_iff_equiv_stdGeomRep {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Equiv.Perm (Fin (n + 1))) V} :
    IsRRep (TauCeti.permCoxeterSystem (n + 1)) ρ ↔
      Nonempty (ρ.Equiv (stdGeomRep (TauCeti.permCoxeterSystem (n + 1)))) :=
  ⟨equiv_stdGeomRep_of_isRRep_typeA (TauCeti.permCoxeterSystem (n + 1)),
   fun ⟨e⟩ ↦ (isRRep_stdGeomRep (TauCeti.permCoxeterSystem (n + 1))).of_equiv e.symm⟩

/-- On `TauCeti.permCoxeterSystem (n + 1)`, `coxeterSignRep` agrees with `Equiv.Perm.sign`. -/
theorem coxeterSignRep_permCoxeterSystem_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (z : ℂ) :
    coxeterSignRep (TauCeti.permCoxeterSystem (n + 1)) σ z =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * z := by
  induction σ using (TauCeti.permCoxeterSystem (n + 1)).simple_induction generalizing z with
  | simple i =>
    have hs : Equiv.Perm.sign ((TauCeti.permCoxeterSystem (n + 1)).simple i) = -1 := by
      rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
      exact Equiv.Perm.sign_swap (TauCeti.BraidGroup.strand_ne_strandSucc i)
    simp [hs]
  | one => simp
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul, mul_apply_eq_comp, ih₂, ih₁, map_mul, Units.val_mul, Int.cast_mul, mul_assoc]

/-- The unique non-trivial, non-discrete admissible partition `{{0, 2}, {1}}` of
`CoxeterMatrix.A 3`. -/
def typeA3SpecialPartition : Setoid.Partitions (Fin 3) :=
  kerPartition fun i : Fin 3 ↦ decide (i = 1)

theorem typeA3SpecialPartition_toSet :
    typeA3SpecialPartition.toSet = {{(0 : Fin 3), 2}, {1}} :=
  kerPartition_toSet_two _ 0 1 _ _ (fin_fiber2 _ 0 0 2 (by decide))
    (fin_fiber1 _ 1 1 (by decide)) (by decide)

/-- For `n = 3` (`CoxeterMatrix.A 3`), `typeA3SpecialPartition` (`{{0, 2}, {1}}`) is the unique
admissible partition that is neither trivial nor discrete. -/
theorem isAdmissiblePartition_typeA3_nontrivial_nondiscrete_iff
    {P : Setoid.Partitions (Fin 3)} :
    (IsAdmissiblePartition (CoxeterMatrix.A 3) P ∧
      ¬ IsTrivialPartition P ∧ ¬ IsDiscretePartition P) ↔ P = typeA3SpecialPartition := by
  refine ⟨fun ⟨hP, hntriv, hndisc⟩ ↦ ?_, fun h ↦ h ▸ kerPartition_admissible_nontriv_nondisc
    (fun i j : Fin 3 ↦ if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2)
    (fun r t ↦ TauCeti.coxeterMatrixA_apply r t) (by decide) _ (by decide)
    (u := 0) (v := 1) (by decide) (r := 0) (t := 2) (by decide) rfl⟩
  have hcop01 : Nat.Coprime (CoxeterMatrix.A 3 2 0) (CoxeterMatrix.A 3 2 1) := by
    rw [TauCeti.coxeterMatrixA_apply, TauCeti.coxeterMatrixA_apply]; decide
  have hcop21 : Nat.Coprime (CoxeterMatrix.A 3 0 1) (CoxeterMatrix.A 3 0 2) := by
    rw [TauCeti.coxeterMatrixA_apply, TauCeti.coxeterMatrixA_apply]; decide
  have hne01 : partOf P 0 ≠ partOf P 1 := fun h01 ↦ hntriv <|
    isTrivialPartition_iff_partOf_eq.mpr fun r t ↦ by
      have := partOf_eq_of_coprime_entries hP h01 hcop01; fin_cases r <;> fin_cases t <;> simp_all
  have hne12 : partOf P 1 ≠ partOf P 2 := fun h12 ↦ hntriv <|
    isTrivialPartition_iff_partOf_eq.mpr fun r t ↦ by
      have := partOf_eq_of_coprime_entries hP h12 hcop21; fin_cases r <;> fin_cases t <;> simp_all
  obtain ⟨r, t, hrt, heq⟩ := not_isDiscretePartition_iff.mp hndisc
  have h20 : partOf P 2 = partOf P 0 := by
    fin_cases r <;> fin_cases t <;>
      first | exact heq.symm | exact heq | exact absurd rfl hrt |
        exact absurd heq hne01 | exact absurd heq.symm hne01 |
        exact absurd heq hne12 | exact absurd heq.symm hne12
  refine partitions_eq_iff_partOf.mpr fun a b ↦ ?_
  rw [typeA3SpecialPartition, partOf_kerPartition_eq_iff]
  fin_cases a <;> fin_cases b <;> simp [h20, hne01, Ne.symm hne01]

private theorem typeA_partOf_mk_step {n : ℕ} {P : Setoid.Partitions (Fin n)}
    (hP : IsAdmissiblePartition (CoxeterMatrix.A n) P) {r t s : ℕ}
    (hr : r < n) (ht : t < n) (hs : s < n)
    (hrt : partOf P ⟨r, hr⟩ = partOf P ⟨t, ht⟩)
    (hsr : r + 1 = s ∨ s + 1 = r) (hst : t + 2 ≤ s ∨ s + 2 ≤ t) :
    partOf P ⟨s, hs⟩ = partOf P ⟨r, hr⟩ := by
  have h3 : CoxeterMatrix.A n ⟨s, hs⟩ ⟨r, hr⟩ = 3 := by
    rw [TauCeti.coxeterMatrixA_apply]
    have hne : (⟨s, hs⟩ : Fin n) ≠ ⟨r, hr⟩ := fun h ↦ by
      have hv : s = r := congrArg Fin.val h; omega
    simp only [hne, ↓reduceIte]; exact ite_eq_left_iff.mpr fun hc ↦ absurd hsr hc
  have h2 : CoxeterMatrix.A n ⟨s, hs⟩ ⟨t, ht⟩ = 2 := by
    rw [TauCeti.coxeterMatrixA_apply]
    have hne : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun h ↦ by
      have hv : s = t := congrArg Fin.val h; omega
    simp only [hne, ↓reduceIte]; exact ite_eq_right_iff.mpr fun _ ↦ by omega
  exact partOf_eq_of_coprime_entries hP hrt (by rw [h3, h2]; decide)

private theorem typeA_partOf_eq_all_of_adj {n : ℕ} {P : Setoid.Partitions (Fin n)}
    (hP : IsAdmissiblePartition (CoxeterMatrix.A n) P) {k : ℕ} (hk : k + 1 < n)
    (hadj : partOf P ⟨k, by omega⟩ = partOf P ⟨k + 1, hk⟩) :
    ∀ x : Fin n, partOf P x = partOf P ⟨0, by omega⟩ := by
  have h01 : partOf P ⟨0, by omega⟩ = partOf P ⟨1, by omega⟩ := by
    induction k with
    | zero => exact hadj
    | succ m ih =>
      exact ih (by omega)
        (typeA_partOf_mk_step hP (by omega) hk (by omega) hadj (by omega) (by omega))
  have hup : ∀ m : ℕ, (hm : m < n) → partOf P ⟨m, hm⟩ = partOf P ⟨0, by omega⟩ := fun m ↦
    Nat.strongRecOn m fun m ih hm ↦ by
      rcases m with _ | _ | k
      · rfl
      · exact h01.symm
      · have ih1 := ih (k + 1) (by omega) (by omega); have ih0 := ih k (by omega) (by omega)
        exact (typeA_partOf_mk_step hP (by omega) (by omega) hm (ih1.trans ih0.symm)
          (by omega) (by omega)).trans ih1
  exact fun x ↦ hup x.val x.isLt

/-- For `n ≥ 4`, a partition of `Fin n` is admissible for `CoxeterMatrix.A n` iff it is trivial
(`⊤`) or discrete (`⊥`). -/
theorem isAdmissiblePartition_typeA_iff_trivial_or_discrete {n : ℕ} (hn : 4 ≤ n)
    {P : Setoid.Partitions (Fin n)} :
    IsAdmissiblePartition (CoxeterMatrix.A n) P ↔
      IsTrivialPartition P ∨ IsDiscretePartition P := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · by_cases hdisc : IsDiscretePartition P
    · exact Or.inr hdisc
    · refine Or.inl (isTrivialPartition_iff_partOf_eq.mpr ?_)
      obtain ⟨r, t, hrt, heq⟩ := not_isDiscretePartition_iff.mp hdisc
      have hwlog : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a < b →
          partOf P ⟨a, ha⟩ = partOf P ⟨b, hb⟩ → ∀ x y : Fin n, partOf P x = partOf P y := by
        intro a b ha hb hab hpab x y
        have hadj_ex : ∃ (k : ℕ) (hk : k + 1 < n),
            partOf P ⟨k, by omega⟩ = partOf P ⟨k + 1, hk⟩ := by
          by_cases h1 : b = a + 1
          · subst h1; exact ⟨a, hb, hpab⟩
          · by_cases h2 : b = a + 2
            · by_cases ha0 : 0 < a
              · have hs := typeA_partOf_mk_step hP ha hb (s := a - 1) (by omega) hpab
                  (by omega) (by omega)
                have ha' : (⟨a - 1 + 1, by omega⟩ : Fin n) = ⟨a, ha⟩ := Fin.ext (by dsimp; omega)
                exact ⟨a - 1, by omega, by simpa [ha'] using hs⟩
              · have hs := typeA_partOf_mk_step hP hb ha (s := 3) (by omega) hpab.symm
                  (by omega) (by omega)
                have hb' : (⟨b, hb⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
                exact ⟨2, by omega, by simpa [hb'] using hs.symm⟩
            · exact ⟨a, by omega, (typeA_partOf_mk_step hP ha hb (s := a + 1) (by omega) hpab
                (by omega) (by omega)).symm⟩
        obtain ⟨k, hk, hadj⟩ := hadj_ex
        exact (typeA_partOf_eq_all_of_adj hP hk hadj x).trans
          (typeA_partOf_eq_all_of_adj hP hk hadj y).symm
      rcases lt_trichotomy r.val t.val with hlt | hval | hgt
      · exact hwlog r.isLt t.isLt hlt heq
      · exact absurd (Fin.ext hval) hrt
      · exact hwlog t.isLt r.isLt hgt heq.symm
  · rintro (htriv | hdisc)
    · rw [isTrivialPartition_iff.mp htriv]; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact isAdmissiblePartition_top_iff.mpr
        (isFiniteEntryInseparable_of_matrix_ne_zero (coxeterMatrixA_ne_zero n) Set.univ)
    · rw [isDiscretePartition_iff.mp hdisc]; exact isAdmissiblePartition_bot (CoxeterMatrix.A n)

/-- For `n ≥ 4`, every spanned reflection representation of `\mathfrak{S}_{n+1}` is either
equivalent to `coxeterSignRep` or an R-representation. -/
theorem spannedReflectionRep_permCoxeterSystem_sign_or_isRRep {n : ℕ} (hn : 4 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Equiv.Perm (Fin (n + 1))) V}
    (hρ : IsSpannedReflectionRep (TauCeti.permCoxeterSystem (n + 1)) ρ) :
    Nonempty (ρ.Equiv (coxeterSignRep (TauCeti.permCoxeterSystem (n + 1)))) ∨
      IsRRep (TauCeti.permCoxeterSystem (n + 1)) ρ := by
  let cs := TauCeti.permCoxeterSystem (n + 1)
  have : Nonempty (Fin ((n + 1) - 1)) := ⟨⟨0, by omega⟩⟩
  rcases (isAdmissiblePartition_typeA_iff_trivial_or_discrete (n := (n + 1) - 1) (by omega)).mp
      (isAdmissiblePartition_reflPartition cs hρ.isReflectionRep) with htriv | hdisc
  · exact Or.inl (equiv_coxeterSignRep_of_isTrivialPartition cs hρ htriv)
  · exact Or.inr ((isDiscretePartition_reflPartition_iff_isRRep cs hρ).mp hdisc)

/-- For `n ≥ 4`, a representation of `\mathfrak{S}_{n+1}` is a spanned reflection representation
iff it is equivalent to `coxeterSignRep` or `stdGeomRep`. -/
theorem isSpannedReflectionRep_permCoxeterSystem_iff {n : ℕ} (hn : 4 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Equiv.Perm (Fin (n + 1))) V} :
    IsSpannedReflectionRep (TauCeti.permCoxeterSystem (n + 1)) ρ ↔
      Nonempty (ρ.Equiv (coxeterSignRep (TauCeti.permCoxeterSystem (n + 1)))) ∨
        Nonempty (ρ.Equiv (stdGeomRep (TauCeti.permCoxeterSystem (n + 1)))) := by
  let cs := TauCeti.permCoxeterSystem (n + 1)
  have : Nonempty (Fin ((n + 1) - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun hρ ↦ (spannedReflectionRep_permCoxeterSystem_sign_or_isRRep hn hρ).imp id
    isRRep_permCoxeterSystem_iff_equiv_stdGeomRep.mp, ?_⟩
  rintro (h | h)
  · obtain ⟨e⟩ := h; exact (isSpannedReflectionRep_coxeterSignRep cs).of_equiv e.symm
  · obtain ⟨e⟩ := h
    exact (isGeneralizedGeometricRep_stdGeomRep cs).isSpannedReflectionRep.of_equiv e.symm

end ExampleTypeA

/-! ### Affine Type `Ã_n` (`affineACoxeterMatrix n hn`) -/

section ExampleAffineTypeA

private def affineAMatrixVal (n : ℕ) (i j : Fin (n + 1)) : ℕ :=
  if i = j then 1 else if i + 1 = j ∨ j + 1 = i then 3 else 2

private theorem fin_val_add_one_cases {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1)) :
    ((x + 1).val = x.val + 1 ∧ x.val + 1 < n + 1) ∨ ((x + 1).val = 0 ∧ x.val = n) := by
  have h1 : (1 : Fin (n + 1)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  by_cases h : x.val + 1 < n + 1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have hx : x.val = n := by omega
    exact Or.inr ⟨by rw [hx, Nat.mod_self], hx⟩

private theorem affineA_adj_three {n : ℕ} (hn2 : 2 ≤ n) (x : Fin (n + 1)) :
    affineACoxeterMatrix n hn2 (x + 1) x = 3 ∧ affineACoxeterMatrix n hn2 (x - 1) x = 3 := by
  have hc_x := fin_val_add_one_cases (by omega) x
  have hc_xm : ((x - 1 + 1).val = (x - 1).val + 1 ∧ (x - 1).val + 1 < n + 1) ∨
      ((x - 1 + 1).val = 0 ∧ (x - 1).val = n) := fin_val_add_one_cases (by omega) (x - 1)
  rw [sub_add_cancel] at hc_xm
  have hne1 : x + 1 ≠ x := fun h ↦ by have := congrArg Fin.val h; omega
  have hne2 : x - 1 ≠ x := fun h ↦ by have := congrArg Fin.val h; omega
  exact ⟨by simp [affineACoxeterMatrix_apply, hne1],
    by simp [affineACoxeterMatrix_apply, hne2, sub_add_cancel x 1]⟩

/-- The partition `{{0}, {1, 2}}` (`{s_0} ⊔ {s_1, s_2}`) of `Fin 3` for affine type `Ã_2`. -/
def affineA2SpecialPartition : Setoid.Partitions (Fin 3) :=
  kerPartition fun i : Fin 3 ↦ decide (i = 0)

theorem affineA2SpecialPartition_toSet :
    affineA2SpecialPartition.toSet = {{(0 : Fin 3)}, {1, 2}} :=
  kerPartition_toSet_two _ 0 1 _ _ (fin_fiber1 _ 0 0 (by decide))
    (fin_fiber2 _ 1 1 2 (by decide)) (by decide)

/-- For `n = 2` (`affineACoxeterMatrix 2`), `{{0}, {1, 2}}` is admissible, non-trivial, and
non-discrete. -/
theorem isAdmissiblePartition_affineA2SpecialPartition :
    IsAdmissiblePartition (affineACoxeterMatrix 2 (by decide)) affineA2SpecialPartition ∧
      ¬ IsTrivialPartition affineA2SpecialPartition ∧
      ¬ IsDiscretePartition affineA2SpecialPartition :=
  kerPartition_admissible_nontriv_nondisc (affineAMatrixVal 2)
    (affineACoxeterMatrix_apply 2 (by decide)) (by decide) _ (by decide)
    (u := 0) (v := 1) (by decide) (r := 1) (t := 2) (by decide) rfl

/-- The two-part opposite-vertex partition `{{0, 2}, {1, 3}}` for affine type `Ã_3`. -/
def affineA3SpecialPartition : Setoid.Partitions (Fin 4) := kerPartition fun i : Fin 4 ↦ i.val % 2

/-- The three-part partition `{{0, 2}, {1}, {3}}` for affine type `Ã_3`. -/
def affineA3HalfPartitionEven : Setoid.Partitions (Fin 4) :=
  kerPartition fun i : Fin 4 ↦ if i = 2 then (0 : Fin 4) else i

/-- The three-part partition `{{1, 3}, {0}, {2}}` for affine type `Ã_3`. -/
def affineA3HalfPartitionOdd : Setoid.Partitions (Fin 4) :=
  kerPartition fun i : Fin 4 ↦ if i = 3 then (1 : Fin 4) else i

theorem affineA3SpecialPartition_toSet :
    affineA3SpecialPartition.toSet = {{(0 : Fin 4), 2}, {1, 3}} :=
  kerPartition_toSet_two _ 0 1 _ _ (fin_fiber2 _ 0 0 2 (by decide))
    (fin_fiber2 _ 1 1 3 (by decide)) (by decide)

theorem affineA3HalfPartitionEven_toSet :
    affineA3HalfPartitionEven.toSet = {{(0 : Fin 4), 2}, {1}, {3}} :=
  kerPartition_toSet_three _ 0 1 3 _ _ _ (fin_fiber2 _ 0 0 2 (by decide))
    (fin_fiber1 _ 1 1 (by decide)) (fin_fiber1 _ 3 3 (by decide)) (by decide)

theorem affineA3HalfPartitionOdd_toSet :
    affineA3HalfPartitionOdd.toSet = {{(1 : Fin 4), 3}, {0}, {2}} :=
  kerPartition_toSet_three _ 1 0 2 _ _ _ (fin_fiber2 _ 1 1 3 (by decide))
    (fin_fiber1 _ 0 0 (by decide)) (fin_fiber1 _ 2 2 (by decide)) (by decide)

private theorem affineA_isTrivialPartition_of_adj {n : ℕ} (hn2 : 2 ≤ n) (hn3 : 3 ≤ n)
    {P : Setoid.Partitions (Fin (n + 1))}
    (hP : IsAdmissiblePartition (affineACoxeterMatrix n hn2) P)
    {a : Fin (n + 1)} (hadj : partOf P a = partOf P (a + 1)) : IsTrivialPartition P := by
  have hstep : ∀ b : Fin (n + 1), partOf P b = partOf P (b + 1) →
      partOf P (b + 1) = partOf P (b + 1 + 1) := fun b hb ↦ by
    have hc1 := fin_val_add_one_cases (by omega) b
    have hc2 := fin_val_add_one_cases (by omega) (b + 1)
    have hc3 := fin_val_add_one_cases (by omega) (b + 1 + 1)
    have h2 : affineACoxeterMatrix n hn2 (b + 1 + 1) b = 2 := by
      rw [affineACoxeterMatrix_apply]
      have hne2 : b + 1 + 1 ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
      have hne1 : b + 1 + 1 + 1 ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
      have hne3 : b + 1 ≠ b + 1 + 1 := fun h ↦ by have := congrArg Fin.val h; omega
      simp [hne2, hne1, hne3]
    exact (partOf_eq_of_coprime_entries hP hb.symm
      (by rw [(affineA_adj_three hn2 (b + 1)).1, h2]; decide)).symm
  have hall_nat : ∀ k : ℕ, partOf P (a + k • (1 : Fin (n + 1))) = partOf P a ∧
      partOf P (a + k • (1 : Fin (n + 1))) =
        partOf P (a + k • (1 : Fin (n + 1)) + 1) := fun k ↦ by
    induction k with
    | zero => simpa using hadj
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact ⟨ih.2.symm.trans ih.1, hstep _ ih.2⟩
  have hnsmul : ∀ (m : ℕ) (hm : m < n + 1), m • (1 : Fin (n + 1)) = ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      exact fun hm ↦ Fin.ext <| by
        rw [succ_nsmul, ih (by omega), Fin.val_add, Fin.val_one']
        change (m + 1 % (n + 1)) % (n + 1) = m + 1
        rw [Nat.mod_eq_of_lt (a := 1) (b := n + 1) (by omega), Nat.mod_eq_of_lt hm]
  refine isTrivialPartition_iff_partOf_eq.mpr fun x y ↦ ?_
  have hx : x = a + (x - a).val • (1 : Fin (n + 1)) := by
    rw [hnsmul _ (x - a).isLt, add_sub_cancel]
  have hy : y = a + (y - a).val • (1 : Fin (n + 1)) := by
    rw [hnsmul _ (y - a).isLt, add_sub_cancel]
  exact (congrArg (partOf P) hx).trans ((hall_nat (x - a).val).1.trans
    ((hall_nat (y - a).val).1.symm.trans (congrArg (partOf P) hy).symm))

private theorem affineA3_ker_adm {α : Type*} (f : Fin 4 → α)
    (hdvd : ∀ a b : Fin 4, f a ≠ f b →
      (∀ r t : Fin 4, f r = f a → f t = f b → 2 ∣ affineAMatrixVal 3 r t) ∨
      (∀ r t : Fin 4, f r = f a → f t = f b → 3 ∣ affineAMatrixVal 3 r t))
    {u v r t : Fin 4} (huv : f u ≠ f v) (hrt : r ≠ t) (hfrt : f r = f t) :
    IsAdmissiblePartition (affineACoxeterMatrix 3 (by decide)) (kerPartition f) ∧
      ¬ IsTrivialPartition (kerPartition f) ∧ ¬ IsDiscretePartition (kerPartition f) :=
  kerPartition_admissible_nontriv_nondisc (affineAMatrixVal 3)
    (affineACoxeterMatrix_apply 3 (by decide)) (by decide) f hdvd huv hrt hfrt

/-- Counterexample on affine type `Ã_3`: `affineA3HalfPartitionEven` (`{{0, 2}, {1}, {3}}`) is
admissible, non-trivial, and non-discrete, yet distinct from `affineA3SpecialPartition`. -/
theorem affineA3HalfPartitionEven_counterexample :
    IsAdmissiblePartition (affineACoxeterMatrix 3 (by decide)) affineA3HalfPartitionEven ∧
      ¬ IsTrivialPartition affineA3HalfPartitionEven ∧
      ¬ IsDiscretePartition affineA3HalfPartitionEven ∧
      affineA3HalfPartitionEven ≠ affineA3SpecialPartition := by
  have hadm := affineA3_ker_adm (fun i : Fin 4 ↦ if i = 2 then (0 : Fin 4) else i) (by decide)
    (u := 0) (v := 1) (by decide) (r := 0) (t := 2) (by decide) rfl
  refine ⟨hadm.1, hadm.2.1, hadm.2.2, fun heq ↦ ?_⟩
  have h13 := (partitions_eq_iff_partOf.mp heq) 1 3
  rw [affineA3HalfPartitionEven, affineA3SpecialPartition,
    partOf_kerPartition_eq_iff, partOf_kerPartition_eq_iff] at h13
  revert h13; decide

/-- Negation of naive uniqueness for affine type `Ã_3`: `{{0, 2}, {1, 3}}` is not the sole
non-trivial, non-discrete admissible partition of `affineACoxeterMatrix 3`. -/
theorem not_forall_admissiblePartition_affineA3_eq_special :
    ¬ (∀ P : Setoid.Partitions (Fin 4),
      IsAdmissiblePartition (affineACoxeterMatrix 3 (by decide)) P →
      ¬ IsTrivialPartition P → ¬ IsDiscretePartition P →
      P = affineA3SpecialPartition) := fun h ↦
  let ⟨hadm, hntriv, hndisc, hne⟩ := affineA3HalfPartitionEven_counterexample
  hne (h affineA3HalfPartitionEven hadm hntriv hndisc)

/-- Sharp complete classification for affine type `Ã_3`: the non-trivial, non-discrete admissible
partitions of `affineACoxeterMatrix 3` are precisely `{{0, 2}, {1, 3}}`, `{{0, 2}, {1}, {3}}`,
and `{{1, 3}, {0}, {2}}`. -/
theorem isAdmissiblePartition_affineA3_nontrivial_nondiscrete_iff
    {P : Setoid.Partitions (Fin 4)} :
    (IsAdmissiblePartition (affineACoxeterMatrix 3 (by decide)) P ∧
      ¬ IsTrivialPartition P ∧ ¬ IsDiscretePartition P) ↔
      P = affineA3SpecialPartition ∨
        P = affineA3HalfPartitionEven ∨
        P = affineA3HalfPartitionOdd := by
  refine ⟨fun ⟨hP, hntriv, hndisc⟩ ↦ ?_, ?_⟩
  · have hadj : ∀ a : Fin 4, partOf P a ≠ partOf P (a + 1) := fun a h ↦
      hntriv (affineA_isTrivialPartition_of_adj (by decide) (by decide) hP h)
    have h01 : partOf P 0 ≠ partOf P 1 := hadj 0
    have h12 : partOf P 1 ≠ partOf P 2 := hadj 1
    have h23 : partOf P 2 ≠ partOf P 3 := hadj 2
    have h30 : partOf P 3 ≠ partOf P 0 := hadj 3
    obtain ⟨r, t, hrt, heq⟩ := not_isDiscretePartition_iff.mp hndisc
    by_cases h02 : partOf P 0 = partOf P 2 <;> by_cases h13 : partOf P 1 = partOf P 3
    · refine Or.inl (partitions_eq_iff_partOf.mpr fun a b ↦ ?_)
      rw [affineA3SpecialPartition, partOf_kerPartition_eq_iff]
      fin_cases a <;> fin_cases b <;> simp [h02.symm, h13.symm, h01, Ne.symm h01]
    · refine Or.inr (Or.inl (partitions_eq_iff_partOf.mpr fun a b ↦ ?_))
      rw [affineA3HalfPartitionEven, partOf_kerPartition_eq_iff]
      fin_cases a <;> fin_cases b <;>
        simp [h02.symm, h13, Ne.symm h13, h01, Ne.symm h01, h30, Ne.symm h30]
    · refine Or.inr (Or.inr (partitions_eq_iff_partOf.mpr fun a b ↦ ?_))
      rw [affineA3HalfPartitionOdd, partOf_kerPartition_eq_iff]
      fin_cases a <;> fin_cases b <;>
        simp [h13.symm, h02, Ne.symm h02, h01, Ne.symm h01, h12, Ne.symm h12]
    · exfalso; fin_cases r <;> fin_cases t <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact affineA3_ker_adm _ (by decide) (u := 0) (v := 1) (by decide)
        (r := 0) (t := 2) (by decide) rfl
    · exact affineA3_ker_adm _ (by decide) (u := 0) (v := 1) (by decide)
        (r := 0) (t := 2) (by decide) rfl
    · exact affineA3_ker_adm _ (by decide) (u := 0) (v := 1) (by decide)
        (r := 1) (t := 3) (by decide) rfl

/-- Sharp uniqueness of `affineA3SpecialPartition` (`{{0, 2}, {1, 3}}`): it is the unique
non-trivial admissible partition of `affineACoxeterMatrix 3` having no singleton parts. -/
theorem isAdmissiblePartition_affineA3_no_singleton_iff {P : Setoid.Partitions (Fin 4)} :
    (IsAdmissiblePartition (affineACoxeterMatrix 3 (by decide)) P ∧
      ¬ IsTrivialPartition P ∧ ∀ I ∈ P.toSet, ∀ s : Fin 4, I ≠ {s}) ↔
      P = affineA3SpecialPartition := by
  refine ⟨fun ⟨hP, hntriv, hnsing⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hndisc : ¬ IsDiscretePartition P := fun hdisc ↦ by
      obtain ⟨s, hs⟩ := (isDiscretePartition_iff_forall_singleton.mp hdisc) _ (partOf P 0).2
      exact hnsing _ (partOf P 0).2 s hs
    rcases isAdmissiblePartition_affineA3_nontrivial_nondiscrete_iff.mp
        ⟨hP, hntriv, hndisc⟩ with rfl | rfl | rfl
    · rfl
    · rw [affineA3HalfPartitionEven_toSet] at hnsing; exact absurd rfl (hnsing {1} (by simp) 1)
    · rw [affineA3HalfPartitionOdd_toSet] at hnsing; exact absurd rfl (hnsing {0} (by simp) 0)
  · subst h
    have hadm := affineA3_ker_adm (fun i : Fin 4 ↦ i.val % 2) (by decide)
      (u := 0) (v := 1) (by decide) (r := 0) (t := 2) (by decide) rfl
    refine ⟨hadm.1, hadm.2.1, ?_⟩
    rw [affineA3SpecialPartition_toSet]; rintro I (rfl | rfl) s heq
    · have h02 := (Set.mem_singleton_iff.mp (heq ▸ by simp : (0 : Fin 4) ∈ {s})).trans
        (Set.mem_singleton_iff.mp (heq ▸ by simp : (2 : Fin 4) ∈ {s})).symm
      revert h02; decide
    · have h13 := (Set.mem_singleton_iff.mp (heq ▸ by simp : (1 : Fin 4) ∈ {s})).trans
        (Set.mem_singleton_iff.mp (heq ▸ by simp : (3 : Fin 4) ∈ {s})).symm
      revert h13; decide

/-- For `n ≥ 4`, a partition of `Fin (n + 1)` is admissible for `affineACoxeterMatrix n hn` iff
it is trivial (`⊤`) or discrete (`⊥`). -/
theorem isAdmissiblePartition_affineA_iff_trivial_or_discrete {n : ℕ} (hn2 : 2 ≤ n) (hn4 : 4 ≤ n)
    {P : Setoid.Partitions (Fin (n + 1))} :
    IsAdmissiblePartition (affineACoxeterMatrix n hn2) P ↔
      IsTrivialPartition P ∨ IsDiscretePartition P := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · by_cases hdisc : IsDiscretePartition P
    · exact Or.inr hdisc
    · refine Or.inl ?_
      obtain ⟨i, j, hij, hpij⟩ := not_isDiscretePartition_iff.mp hdisc
      by_cases hij1 : i + 1 = j
      · exact affineA_isTrivialPartition_of_adj hn2 (by omega) hP (hij1 ▸ hpij)
      · by_cases hji1 : j + 1 = i
        · exact affineA_isTrivialPartition_of_adj hn2 (by omega) hP (hji1 ▸ hpij.symm)
        · by_cases hplus_j : affineACoxeterMatrix n hn2 (i + 1) j = 2
          · exact affineA_isTrivialPartition_of_adj hn2 (by omega) hP
              (partOf_eq_of_coprime_entries hP hpij
                (by rw [(affineA_adj_three hn2 i).1, hplus_j]; decide)).symm
          · have hp3 : i + 1 + 1 = j := by
              rw [affineACoxeterMatrix_apply] at hplus_j
              have hne_ji : j + 1 ≠ i + 1 := fun h ↦ hij (add_right_cancel h).symm
              by_contra hnot; exact hplus_j (by simp [hij1, hne_ji, hnot])
            have hc_im : ((i - 1 + 1).val = (i - 1).val + 1 ∧ (i - 1).val + 1 < n + 1) ∨
                ((i - 1 + 1).val = 0 ∧ (i - 1).val = n) :=
              fin_val_add_one_cases (by omega) (i - 1)
            rw [sub_add_cancel] at hc_im
            have hc_i := fin_val_add_one_cases (by omega) i
            have hc_ip := fin_val_add_one_cases (by omega) (i + 1)
            have hc_j := fin_val_add_one_cases (by omega) j
            have hv3 : (i + 1 + 1).val = j.val := congrArg Fin.val hp3
            have hminus_j : affineACoxeterMatrix n hn2 (i - 1) j = 2 := by
              rw [affineACoxeterMatrix_apply]
              have hne1 : i - 1 ≠ j := fun h ↦ hji1 (by rw [← h, sub_add_cancel])
              have hne3 : j + 1 ≠ i - 1 := fun h ↦ by have := congrArg Fin.val h; omega
              simp [hne1, sub_add_cancel, hij, hne3]
            have hs : partOf P (i - 1) = partOf P i := partOf_eq_of_coprime_entries hP hpij
              (by rw [(affineA_adj_three hn2 i).2, hminus_j]; decide)
            exact affineA_isTrivialPartition_of_adj hn2 (by omega) hP (a := i - 1)
              (by rwa [sub_add_cancel])
  · rintro (htriv | hdisc)
    · rw [isTrivialPartition_iff.mp htriv]
      exact isAdmissiblePartition_top_iff.mpr
        (isFiniteEntryInseparable_of_matrix_ne_zero (affineACoxeterMatrix_ne_zero n hn2) Set.univ)
    · rw [isDiscretePartition_iff.mp hdisc]
      exact isAdmissiblePartition_bot (affineACoxeterMatrix n hn2)

end ExampleAffineTypeA

end Papers.arxiv_2306_12846
