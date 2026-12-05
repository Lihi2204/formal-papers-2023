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

public import Papers.arxiv_2306_12846.Defs
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.RepresentationTheory.Subrepresentation

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Factorization of Reflection Representations Through R-Representations

This module formalizes Subsection 6.1 of Hongsheng Hu, *"Reflection Representations of Coxeter
Groups and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), showing that every reflection
representation spanned by its reflection vectors factors uniquely through an R-representation of a
quotient Coxeter group:

* Canonical reflection-vector span subrepresentation `spanReflectionVectorsSubrep` with trivial
  quotient action, and `IsSpannedReflectionRep` (`span_reflectionVectors_eq`).
* `eq_of_isReflectionAt_pow_eq_one` (equality of reflections sharing a vector under finite-order
  product), proportionality `AreProportionalReflections`, equivalence `reflApproxSetoid` /
  `reflPartition`, class reflection vectors `classReflectionVec`, image generation, and
  cross-class linear independence.
* Partition GCD entry `partCoxeterEntry`, quotient Coxeter matrix `partCoxeterMatrix` and map
  `partQuotHom`, induced R-representation `reflQuotRep` with factorization `comp_reflQuotHom_eq`,
  uniqueness (`reflQuotRepEquivOfEquiv`), and recovery (`reflPartition_comp_partQuotHom`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Subrepresentation Spanned by Reflection Vectors -/

section SpanSubrepresentation

variable {B W V U : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Any two choices of reflection vectors for the simple reflections of `ρ` span the same
complex subspace of `V`. -/
theorem span_reflectionVectors_eq {ρ : Representation ℂ W V} {α α' : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s))
    (hα' : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α' s)) :
    Submodule.span ℂ (Set.range α) = Submodule.span ℂ (Set.range α') := by
  refine Submodule.span_eq_span ?_ ?_
  · rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := (hα' s).unique_vector (hα s)
    exact hc ▸ Submodule.smul_mem _ (c : ℂ) (Submodule.subset_span ⟨s, rfl⟩)
  · rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := (hα s).unique_vector (hα' s)
    exact hc ▸ Submodule.smul_mem _ (c : ℂ) (Submodule.subset_span ⟨s, rfl⟩)

/-- For every `w : W` and `v : V`, `v - ρ w v` lies in the subspace spanned by any family of
reflection vectors for `ρ`. -/
theorem sub_apply_mem_span_reflectionVectors {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) (w : W) (v : V) :
    v - ρ w v ∈ Submodule.span ℂ (Set.range α) := by
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w s ih =>
    have hdecomp : v - ρ (cs.simple s * w) v =
        (v - ρ w v) + (ρ w v - ρ (cs.simple s) (ρ w v)) := by
      rw [map_mul, mul_apply_eq_comp]; abel
    exact hdecomp ▸ Submodule.add_mem _ ih
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self s))
        ((hα s).sub_apply_mem_span (ρ w v)))

/-- The subrepresentation of `ρ` spanned by reflection vectors of the simple reflections. -/
def spanReflectionVectorsSubrep (ρ : Representation ℂ W V) {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) : Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ (Set.range α)
  apply_mem_toSubmodule w v hv := by
    have heq : ρ w v = v - (v - ρ w v) := by abel
    exact heq ▸ Submodule.sub_mem _ hv (sub_apply_mem_span_reflectionVectors cs hα w v)

theorem spanReflectionVectorsSubrep_def (ρ : Representation ℂ W V) {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) :
    (spanReflectionVectorsSubrep cs ρ hα).toSubmodule = Submodule.span ℂ (Set.range α) := (rfl)

@[simp]
theorem spanReflectionVectorsSubrep_toSubmodule (ρ : Representation ℂ W V) {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) :
    (spanReflectionVectorsSubrep cs ρ hα).toSubmodule = Submodule.span ℂ (Set.range α) := (rfl)

theorem mem_spanReflectionVectorsSubrep_self {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) (s : B) :
    α s ∈ spanReflectionVectorsSubrep cs ρ hα :=
  Submodule.subset_span (Set.mem_range_self s)

private theorem isReflectionAt_restrict_of_mem {T : Module.End ℂ V} {α : V}
    (hT : IsReflectionAt T α) {S : Submodule ℂ V} (hinv : ∀ v ∈ S, T v ∈ S) (hαS : α ∈ S) :
    IsReflectionAt (T.restrict hinv) ⟨α, hαS⟩ := by
  obtain ⟨f, hf, rfl⟩ := hT.exists_dual_eq_reflection
  have hfS : (f.comp S.subtype) ⟨α, hαS⟩ = 2 := hf
  have heq : ((Module.reflection hf).toLinearMap).restrict hinv =
      (Module.reflection hfS).toLinearMap := by ext ⟨v, _⟩; simp [Module.reflection_apply]
  exact heq ▸ isReflectionAt_reflection hfS

/-- The subrepresentation spanned by reflection vectors is itself a reflection representation. -/
theorem isReflectionAt_spanReflectionVectorsSubrep {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) (s : B) :
    IsReflectionAt ((spanReflectionVectorsSubrep cs ρ hα).toRepresentation (cs.simple s))
      ⟨α s, mem_spanReflectionVectorsSubrep_self cs hα s⟩ := by
  rw [Subrepresentation.toRepresentation_apply]
  exact isReflectionAt_restrict_of_mem (hα s) _ (mem_spanReflectionVectorsSubrep_self cs hα s)

theorem isReflectionRep_spanReflectionVectorsSubrep {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) :
    IsReflectionRep cs (spanReflectionVectorsSubrep cs ρ hα).toRepresentation :=
  isReflectionRep_iff.mpr fun s ↦
    (isReflectionAt_spanReflectionVectorsSubrep cs hα s).isReflection

/-- The Coxeter group `W` acts trivially on the quotient by `spanReflectionVectorsSubrep`. -/
@[simp]
theorem spanReflectionVectorsSubrep_quotient_apply {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) (w : W)
    (q : V ⧸ (spanReflectionVectorsSubrep cs ρ hα).toSubmodule) :
    (spanReflectionVectorsSubrep cs ρ hα).quotient w q = q := by
  induction q using Quotient.inductionOn with
  | h v =>
    rw [Subrepresentation.quotient_apply_mk]
    change Submodule.Quotient.mk (ρ w v) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq, spanReflectionVectorsSubrep_toSubmodule]
    simpa [neg_sub] using Submodule.neg_mem _ (sub_apply_mem_span_reflectionVectors cs hα w v)

theorem isTrivial_spanReflectionVectorsSubrep_quotient {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) :
    ((spanReflectionVectorsSubrep cs ρ hα).quotient).IsTrivial :=
  ⟨fun w ↦ LinearMap.ext (spanReflectionVectorsSubrep_quotient_apply cs hα w)⟩

/-- A representation `ρ` of `(W, S)` is a *spanned reflection representation* if every simple
generator acts by a reflection and the reflection vectors span `V`. -/
def IsSpannedReflectionRep (ρ : Representation ℂ W V) : Prop :=
  ∃ α : B → V, (∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) ∧
    Submodule.span ℂ (Set.range α) = ⊤

variable {cs}

theorem isSpannedReflectionRep_iff {ρ : Representation ℂ W V} :
    IsSpannedReflectionRep cs ρ ↔
      ∃ α : B → V, (∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) ∧
        Submodule.span ℂ (Set.range α) = ⊤ := Iff.rfl

theorem IsSpannedReflectionRep.isReflectionRep {ρ : Representation ℂ W V}
    (h : IsSpannedReflectionRep cs ρ) : IsReflectionRep cs ρ :=
  let ⟨_, hα, _⟩ := h
  isReflectionRep_iff.mpr fun s ↦ (hα s).isReflection

theorem isSpannedReflectionRep_spanReflectionVectorsSubrep {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) :
    IsSpannedReflectionRep cs (spanReflectionVectorsSubrep cs ρ hα).toRepresentation := by
  let β : B → (spanReflectionVectorsSubrep cs ρ hα).toSubmodule :=
    fun s ↦ ⟨α s, mem_spanReflectionVectorsSubrep_self cs hα s⟩
  refine ⟨β, isReflectionAt_spanReflectionVectorsSubrep cs hα, Submodule.eq_top_iff'.mpr ?_⟩
  rintro ⟨v, hv⟩
  change v ∈ Submodule.span ℂ (Set.range α) at hv
  induction hv using Submodule.span_induction with
  | mem _ hx => obtain ⟨s, rfl⟩ := hx; exact Submodule.subset_span (Set.mem_range_self s)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => exact Submodule.add_mem (Submodule.span ℂ (Set.range β)) ihx ihy
  | smul c _ _ ihx => exact Submodule.smul_mem (Submodule.span ℂ (Set.range β)) c ihx

theorem IsRRep.isSpannedReflectionRep {ρ : Representation ℂ W V}
    (h : IsRRep cs ρ) : IsSpannedReflectionRep cs ρ :=
  let ⟨α, hα, hspan, _⟩ := isRRep_iff.mp h; ⟨α, hα, hspan⟩

theorem IsGeneralizedGeometricRep.isSpannedReflectionRep {ρ : Representation ℂ W V}
    (h : IsGeneralizedGeometricRep cs ρ) : IsSpannedReflectionRep cs ρ :=
  h.isRRep.isSpannedReflectionRep

theorem IsSpannedReflectionRep.of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) (h : IsSpannedReflectionRep cs ρ) : IsSpannedReflectionRep cs σ := by
  obtain ⟨α, hα, hspan⟩ := h
  refine ⟨e.toLinearEquiv ∘ α, fun s ↦ ?_, ?_⟩
  · rw [Function.comp_apply, ← e.conj_apply_self (cs.simple s)]; exact (hα s).conj e.toLinearEquiv
  · rw [Set.range_comp]
    change Submodule.span ℂ ((e.toLinearEquiv : V →ₗ[ℂ] U) '' Set.range α) = ⊤
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearEquiv.range]

theorem isSpannedReflectionRep_iff_of_equiv {ρ : Representation ℂ W V}
    {σ : Representation ℂ W U} (e : ρ.Equiv σ) :
    IsSpannedReflectionRep cs ρ ↔ IsSpannedReflectionRep cs σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

theorem isSpannedReflectionRep_comp_of_surjective_simple {B' W' : Type*} [Group W']
    {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} (ρ' : Representation ℂ W' V)
    (π : W →* W') {f : B → B'} (hf : Function.Surjective f)
    (hπ : ∀ s : B, π (cs.simple s) = cs'.simple (f s)) :
    IsSpannedReflectionRep cs (ρ'.comp π) ↔ IsSpannedReflectionRep cs' ρ' := by
  constructor
  · rintro ⟨α, hα, hspan⟩
    let g : B' → B := fun b' ↦ (hf b').choose
    have hfg : ∀ b' : B', f (g b') = b' := fun b' ↦ (hf b').choose_spec
    refine ⟨α ∘ g, fun b' ↦ by
      simpa [Function.comp_apply, MonoidHom.comp_apply, hπ (g b'), hfg b'] using hα (g b'), ?_⟩
    rw [← top_le_iff, ← hspan]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    have hαs : IsReflectionAt (ρ' (cs'.simple (f s))) (α s) := by
      simpa [MonoidHom.comp_apply, hπ s] using hα s
    have hαg : IsReflectionAt (ρ' (cs'.simple (f s))) (α (g (f s))) := by
      simpa [MonoidHom.comp_apply, hπ (g (f s)), hfg (f s)] using hα (g (f s))
    obtain ⟨c, hc⟩ := hαg.unique_vector hαs
    exact hc ▸ Submodule.smul_mem _ (c : ℂ) (Submodule.subset_span ⟨f s, rfl⟩)
  · rintro ⟨α', hα', hspan'⟩
    exact ⟨α' ∘ f,
      fun s ↦ by simpa [Function.comp_apply, MonoidHom.comp_apply, hπ s] using hα' (f s),
      by rw [Set.range_comp, hf.range_eq, Set.image_univ, hspan']⟩

end SpanSubrepresentation

/-! ### Lemma 6.1: Equality of Reflections Sharing a Reflection Vector -/

section Lemma61

/-- Two reflections on a complex vector space sharing a reflection vector `α` whose product has
finite positive order `m > 0` are equal. -/
theorem eq_of_isReflectionAt_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {α : V} {σ τ : Module.End ℂ V} (hσ : IsReflectionAt σ α) (hτ : IsReflectionAt τ α)
    {m : ℕ} (hm : 0 < m) (hpow : (σ * τ) ^ m = 1) : σ = τ := by
  obtain ⟨Hσ, hHσ⟩ := isReflectionAt_iff.mp hσ
  obtain ⟨Hτ, hHτ⟩ := isReflectionAt_iff.mp hτ
  have hHeq : Hτ = Hσ := by
    by_contra hne
    have hnotle : ¬ Hτ ≤ Hσ := fun hle ↦ hne <| Submodule.ext fun v ↦
      ⟨fun hv ↦ hle hv, fun hv ↦ by
        obtain ⟨vτ, hvτ, c, rfl⟩ := hHτ.decomp v
        have hcα : c • α ∈ Hσ := by simpa using Hσ.sub_mem hv (hle hvτ)
        by_cases hc : c = 0
        · simpa [hc] using hvτ
        · exact absurd (by simpa [hc] using Hσ.smul_mem c⁻¹ hcα) hHσ.notMem⟩
    obtain ⟨v, hvτ, hvσ_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    obtain ⟨vσ, hvσ, a, hv_eq⟩ := hHσ.decomp v
    have ha : a ≠ 0 := by
      rintro rfl; simp only [zero_smul, add_zero] at hv_eq; exact hvσ_not (hv_eq ▸ hvσ)
    have hstep1 : (σ * τ) v = v - (2 * a) • α := by
      rw [mul_apply_eq_comp, hHτ.apply_of_mem hvτ, hv_eq, map_add, map_smul,
        hHσ.apply_of_mem hvσ, hHσ.apply_self, smul_neg]
      module
    have hstepα : (σ * τ) α = α := by
      rw [mul_apply_eq_comp, hHτ.apply_self, map_neg, hHσ.apply_self, neg_neg]
    have hiter : ∀ k : ℕ, ((σ * τ) ^ k) v = v - (2 * (k : ℂ) * a) • α := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_sub, map_smul, hstep1, hstepα]
        push_cast; module
    have hm_eq := hiter m
    rw [hpow, one_apply_eq_self] at hm_eq
    rcases smul_eq_zero.mp (by simpa using sub_eq_zero.mpr hm_eq : (2 * (m : ℂ) * a) • α = 0)
      with hscalar | hα0
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)))
        ha hscalar
    · exact hHσ.ne_zero hα0
  ext v
  obtain ⟨vH, hvH, c, rfl⟩ := hHσ.decomp v
  rw [map_add, map_smul, hHσ.apply_of_mem hvH, hHσ.apply_self,
    map_add, map_smul, hHτ.apply_of_mem (hHeq.symm ▸ hvH), hHτ.apply_self]

end Lemma61

/-! ### Proportionality, Equivalence Relation `\papp`, and Lemma 6.2 -/

section ProportionalityAndEquivalence

variable {B W V U : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

private theorem linearIndependent_pair_iff_not_smul' {x y : V} (hy : y ≠ 0) :
    LinearIndependent ℂ ![x, y] ↔ ∀ c : ℂ, x ≠ c • y := by
  rw [linearIndependent_fin2]; simp [hy, eq_comm]

/-- Two Coxeter generators `r, t` have proportional reflection vectors under `ρ` if
`ρ (cs.simple r)` and `ρ (cs.simple t)` act as reflections whose reflection vectors differ by a
nonzero complex scalar. -/
def AreProportionalReflections (ρ : Representation ℂ W V) (r t : B) : Prop :=
  ∃ α_r α_t : V, IsReflectionAt (ρ (cs.simple r)) α_r ∧
    IsReflectionAt (ρ (cs.simple t)) α_t ∧ ∃ c : ℂˣ, α_r = (c : ℂ) • α_t

theorem areProportionalReflections_iff {ρ : Representation ℂ W V} {r t : B} :
    AreProportionalReflections cs ρ r t ↔
      ∃ α_r α_t : V, IsReflectionAt (ρ (cs.simple r)) α_r ∧
        IsReflectionAt (ρ (cs.simple t)) α_t ∧ ∃ c : ℂˣ, α_r = (c : ℂ) • α_t := Iff.rfl

/-- Equivalently, `AreProportionalReflections cs ρ r t` holds iff `ρ (cs.simple r)` and
`ρ (cs.simple t)` share a common reflection vector. -/
theorem areProportionalReflections_iff_exists_common {ρ : Representation ℂ W V} {r t : B} :
    AreProportionalReflections cs ρ r t ↔
      ∃ α : V, IsReflectionAt (ρ (cs.simple r)) α ∧ IsReflectionAt (ρ (cs.simple t)) α :=
  ⟨fun ⟨_, α_t, hr, ht, c, hc⟩ ↦ ⟨(c : ℂ) • α_t, hc ▸ hr, ht.smul (Units.ne_zero c)⟩,
   fun ⟨α, hr, ht⟩ ↦ ⟨α, α, hr, ht, 1, by simp⟩⟩

theorem AreProportionalReflections.symm {cs : CoxeterSystem M W} {ρ : Representation ℂ W V}
    {r t : B} (h : AreProportionalReflections cs ρ r t) :
    AreProportionalReflections cs ρ t r :=
  (areProportionalReflections_iff_exists_common cs).mpr <|
    ((areProportionalReflections_iff_exists_common cs).mp h).imp fun _ ⟨hr, ht⟩ ↦ ⟨ht, hr⟩

theorem AreProportionalReflections.trans {cs : CoxeterSystem M W} {ρ : Representation ℂ W V}
    {r s t : B} (hrs : AreProportionalReflections cs ρ r s)
    (hst : AreProportionalReflections cs ρ s t) :
    AreProportionalReflections cs ρ r t := by
  obtain ⟨_, hr, hs₁⟩ := (areProportionalReflections_iff_exists_common cs).mp hrs
  obtain ⟨α₂, hs₂, ht⟩ := (areProportionalReflections_iff_exists_common cs).mp hst
  obtain ⟨c, rfl⟩ := hs₂.unique_vector hs₁
  exact (areProportionalReflections_iff_exists_common cs).mpr
    ⟨(c : ℂ) • α₂, hr, ht.smul (Units.ne_zero c)⟩

theorem areProportionalReflections_refl_of_isReflection {ρ : Representation ℂ W V} {r : B}
    (hr : IsReflection (ρ (cs.simple r))) : AreProportionalReflections cs ρ r r :=
  let ⟨α, hα⟩ := isReflection_iff_exists_isReflectionAt.mp hr
  (areProportionalReflections_iff_exists_common cs).mpr ⟨α, hα, hα⟩

/-- Characterization of `AreProportionalReflections` in terms of any fixed choice of reflection
vectors `α : B → V`. -/
theorem areProportionalReflections_iff_of_isReflectionAt {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) {r t : B} :
    AreProportionalReflections cs ρ r t ↔ ∃ c : ℂˣ, α r = (c : ℂ) • α t := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨α r, α t, hα r, hα t, c, hc⟩⟩
  obtain ⟨_, hr, ht⟩ := (areProportionalReflections_iff_exists_common cs).mp h
  obtain ⟨c₁, hc₁⟩ := hr.unique_vector (hα r)
  obtain ⟨c₂, hc₂⟩ := (hα t).unique_vector ht
  exact ⟨c₁ * c₂, by rw [hc₁, hc₂, Units.val_mul, mul_smul]⟩

/-- Characterization of `AreProportionalReflections` via linear dependence of `α r` and `α t`. -/
theorem areProportionalReflections_iff_not_linearIndependent {ρ : Representation ℂ W V}
    {α : B → V} (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) {r t : B} :
    AreProportionalReflections cs ρ r t ↔ ¬ LinearIndependent ℂ ![α r, α t] := by
  rw [areProportionalReflections_iff_of_isReflectionAt cs hα,
    linearIndependent_pair_iff_not_smul' (hα t).ne_zero]
  push Not
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨(c : ℂ), hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact (hα r).ne_zero hc
  exact ⟨Units.mk0 c hc0, hc⟩

theorem AreProportionalReflections.of_equiv {cs : CoxeterSystem M W} {ρ : Representation ℂ W V}
    {σ : Representation ℂ W U} (e : ρ.Equiv σ) {r t : B}
    (h : AreProportionalReflections cs ρ r t) : AreProportionalReflections cs σ r t := by
  obtain ⟨α, hr, ht⟩ := (areProportionalReflections_iff_exists_common cs).mp h
  refine (areProportionalReflections_iff_exists_common cs).mpr ⟨e α, ?_, ?_⟩
  · rw [← e.conj_apply_self (cs.simple r)]; exact hr.conj e.toLinearEquiv
  · rw [← e.conj_apply_self (cs.simple t)]; exact ht.conj e.toLinearEquiv

theorem areProportionalReflections_iff_of_equiv {ρ : Representation ℂ W V}
    {σ : Representation ℂ W U} (e : ρ.Equiv σ) {r t : B} :
    AreProportionalReflections cs ρ r t ↔ AreProportionalReflections cs σ r t :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- The reflexive symmetric generating relation `\psim` on `B`: `r = t`, or `M r t ≠ 0`
(`m_{rt} < ∞`) and `r, t` have proportional reflection vectors. -/
def reflSim (ρ : Representation ℂ W V) (r t : B) : Prop :=
  r = t ∨ (M r t ≠ 0 ∧ AreProportionalReflections cs ρ r t)

theorem reflSim_def (ρ : Representation ℂ W V) (r t : B) :
    reflSim cs ρ r t = (r = t ∨ (M r t ≠ 0 ∧ AreProportionalReflections cs ρ r t)) := (rfl)

theorem reflSim_refl (ρ : Representation ℂ W V) (r : B) : reflSim cs ρ r r := Or.inl rfl

theorem reflSim_symm {ρ : Representation ℂ W V} {r t : B} (h : reflSim cs ρ r t) :
    reflSim cs ρ t r :=
  h.elim (fun hrt ↦ Or.inl hrt.symm) fun ⟨hm, hp⟩ ↦ Or.inr ⟨by rwa [M.symmetric t r], hp.symm⟩

/-- When `ρ` is a reflection representation, `reflSim cs ρ r t` coincides with
`M r t ≠ 0 ∧ AreProportionalReflections cs ρ r t` since `M r r = 1 ≠ 0`. -/
theorem reflSim_iff {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) {r t : B} :
    reflSim cs ρ r t ↔ M r t ≠ 0 ∧ AreProportionalReflections cs ρ r t := by
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · exact ⟨by simp,
      areProportionalReflections_refl_of_isReflection cs (isReflectionRep_iff.mp hρ r)⟩
  · exact h

theorem reflSim_iff_of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) {r t : B} : reflSim cs ρ r t ↔ reflSim cs σ r t := by
  simp only [reflSim_def, areProportionalReflections_iff_of_equiv cs e]

/-- The equivalence relation `\papp` on `B` generated by `reflSim cs ρ`. -/
def reflApproxSetoid (ρ : Representation ℂ W V) : Setoid B :=
  Relation.EqvGen.setoid (reflSim cs ρ)

/-- The underlying binary relation `r \papp t` of `reflApproxSetoid cs ρ`. -/
def reflApprox (ρ : Representation ℂ W V) (r t : B) : Prop :=
  (reflApproxSetoid cs ρ).r r t

/-- The partition of `B` into equivalence classes under `\papp`. -/
def reflPartition (ρ : Representation ℂ W V) : Setoid.Partitions B :=
  Setoid.Partition.orderIso B (reflApproxSetoid cs ρ)

theorem reflApprox_iff {ρ : Representation ℂ W V} {r t : B} :
    reflApprox cs ρ r t ↔ Relation.EqvGen (reflSim cs ρ) r t := Iff.rfl

@[simp]
theorem reflApproxSetoid_rel {ρ : Representation ℂ W V} {r t : B} :
    (reflApproxSetoid cs ρ) r t ↔ reflApprox cs ρ r t := Iff.rfl

theorem reflApprox_refl (ρ : Representation ℂ W V) (r : B) : reflApprox cs ρ r r :=
  Relation.EqvGen.refl r

theorem reflApprox_symm {ρ : Representation ℂ W V} {r t : B} (h : reflApprox cs ρ r t) :
    reflApprox cs ρ t r := Relation.EqvGen.symm _ _ h

theorem reflApprox_trans {ρ : Representation ℂ W V} {r s t : B}
    (hrs : reflApprox cs ρ r s) (hst : reflApprox cs ρ s t) : reflApprox cs ρ r t :=
  Relation.EqvGen.trans _ _ _ hrs hst

theorem reflApprox_of_reflSim {ρ : Representation ℂ W V} {r t : B} (h : reflSim cs ρ r t) :
    reflApprox cs ρ r t := Relation.EqvGen.rel r t h

theorem reflPartition_def (ρ : Representation ℂ W V) :
    reflPartition cs ρ = Setoid.Partition.orderIso B (reflApproxSetoid cs ρ) := (rfl)

@[simp]
theorem reflPartition_toSet (ρ : Representation ℂ W V) :
    (reflPartition cs ρ).toSet = (reflApproxSetoid cs ρ).classes := (rfl)

theorem mem_reflPartition_iff {ρ : Representation ℂ W V} {I : Set B} :
    I ∈ (reflPartition cs ρ).toSet ↔ ∃ s : B, I = {x : B | reflApprox cs ρ x s} := Iff.rfl

theorem reflApprox_iff_exists_part {ρ : Representation ℂ W V} {r t : B} :
    reflApprox cs ρ r t ↔ ∃ I ∈ (reflPartition cs ρ).toSet, r ∈ I ∧ t ∈ I := by
  rw [reflPartition_toSet, ← reflApproxSetoid_rel]
  exact (reflApproxSetoid cs ρ).rel_iff_exists_classes

theorem reflApprox_of_mem_part {ρ : Representation ℂ W V} {I : Set B}
    (hI : I ∈ (reflPartition cs ρ).toSet) {r t : B} (hr : r ∈ I) (ht : t ∈ I) :
    reflApprox cs ρ r t :=
  (reflApprox_iff_exists_part cs).mpr ⟨I, hI, hr, ht⟩

theorem eq_of_mem_reflPartition_of_reflApprox {ρ : Representation ℂ W V} {I J : Set B}
    (hI : I ∈ (reflPartition cs ρ).toSet) (hJ : J ∈ (reflPartition cs ρ).toSet)
    {r t : B} (hr : r ∈ I) (ht : t ∈ J) (hrt : reflApprox cs ρ r t) : I = J := by
  obtain ⟨K, hK, hrK, htK⟩ := (reflApprox_iff_exists_part cs).mp hrt
  exact (Setoid.eq_of_mem_classes (r := reflApproxSetoid cs ρ) hI hr hK hrK).trans
    (Setoid.eq_of_mem_classes (r := reflApproxSetoid cs ρ) hJ ht hK htK).symm

/-- Equivalent representations induce the same equivalence relation `reflApproxSetoid`. -/
theorem reflApproxSetoid_eq_of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) : reflApproxSetoid cs ρ = reflApproxSetoid cs σ := by
  have hrel : reflSim cs ρ = reflSim cs σ := funext₂ fun _ _ ↦ propext (reflSim_iff_of_equiv cs e)
  ext r t; change Relation.EqvGen (reflSim cs ρ) r t ↔ Relation.EqvGen (reflSim cs σ) r t
  rw [hrel]

theorem reflApprox_iff_of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) {r t : B} : reflApprox cs ρ r t ↔ reflApprox cs σ r t := by
  rw [← reflApproxSetoid_rel, ← reflApproxSetoid_rel, reflApproxSetoid_eq_of_equiv cs e]

/-- Equivalent representations induce the exact same partition `reflPartition`. -/
theorem reflPartition_eq_of_equiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) : reflPartition cs ρ = reflPartition cs σ := by
  rw [reflPartition_def, reflPartition_def, reflApproxSetoid_eq_of_equiv cs e]

/-- In a reflection representation, `r \papp t` implies that `r` and `t` have proportional
reflection vectors. -/
theorem areProportionalReflections_of_reflApprox {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) {r t : B} (h : reflApprox cs ρ r t) :
    AreProportionalReflections cs ρ r t := by
  induction h with
  | rel _ _ hxy => exact ((reflSim_iff cs hρ).mp hxy).2
  | refl x =>
    exact areProportionalReflections_refl_of_isReflection cs (isReflectionRep_iff.mp hρ x)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Lemma 6.2(1): In a reflection representation `ρ`, if `r \papp t`, then
`ρ (cs.simple r) = ρ (cs.simple t)`. -/
theorem apply_simple_eq_of_reflApprox {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    {r t : B} (h : reflApprox cs ρ r t) : ρ (cs.simple r) = ρ (cs.simple t) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hm, hprop⟩ := (reflSim_iff cs hρ).mp hxy
    obtain ⟨_, hx, hy⟩ := (areProportionalReflections_iff_exists_common cs).mp hprop
    refine eq_of_isReflectionAt_pow_eq_one hx hy (Nat.pos_of_ne_zero hm) ?_
    rw [← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical representative `s_I ∈ I` for each equivalence class `I` of `reflPartition cs ρ`. -/
noncomputable def reflPartRep {ρ : Representation ℂ W V} (I : ↑(reflPartition cs ρ).toSet) : B :=
  (Setoid.nonempty_of_mem_partition (reflPartition cs ρ).isPartition I.2).some

theorem reflPartRep_mem {ρ : Representation ℂ W V} (I : ↑(reflPartition cs ρ).toSet) :
    reflPartRep cs I ∈ (I : Set B) :=
  (Setoid.nonempty_of_mem_partition (reflPartition cs ρ).isPartition I.2).some_mem

/-- Coherent rescaled reflection vector `α_I` associated to each class `I` of `reflPartition`:
chosen at `reflPartRep cs I`, and valid for every `s ∈ I` by Lemma 6.2(1). -/
noncomputable def classReflectionVec {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (I : ↑(reflPartition cs ρ).toSet) : V :=
  (isReflection_iff_exists_isReflectionAt.mp
    (isReflectionRep_iff.mp hρ (reflPartRep cs I))).choose

theorem isReflectionAt_classReflectionVec_rep {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) (I : ↑(reflPartition cs ρ).toSet) :
    IsReflectionAt (ρ (cs.simple (reflPartRep cs I))) (classReflectionVec cs hρ I) :=
  (isReflection_iff_exists_isReflectionAt.mp
    (isReflectionRep_iff.mp hρ (reflPartRep cs I))).choose_spec

/-- Every element `s ∈ I` acts as a reflection with reflection vector
`classReflectionVec cs hρ I`. -/
theorem isReflectionAt_classReflectionVec {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (I : ↑(reflPartition cs ρ).toSet) {s : B} (hs : s ∈ (I : Set B)) :
    IsReflectionAt (ρ (cs.simple s)) (classReflectionVec cs hρ I) := by
  rw [apply_simple_eq_of_reflApprox cs hρ
    (reflApprox_of_mem_part cs I.2 hs (reflPartRep_mem cs I))]
  exact isReflectionAt_classReflectionVec_rep cs hρ I

/-- In a spanned reflection representation, the class reflection vectors span `V`. -/
theorem span_classReflectionVec_eq_top {ρ : Representation ℂ W V}
    (hρ : IsSpannedReflectionRep cs ρ) :
    Submodule.span ℂ (Set.range (classReflectionVec cs hρ.isReflectionRep)) = ⊤ := by
  obtain ⟨α, hα, hspan⟩ := isSpannedReflectionRep_iff.mp hρ
  rw [← top_le_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨I, ⟨hI, hsI⟩, _⟩ := (reflPartition cs ρ).isPartition.2 s
  let J : ↑(reflPartition cs ρ).toSet := ⟨I, hI⟩
  obtain ⟨c, hc⟩ := (isReflectionAt_classReflectionVec cs hρ.isReflectionRep J hsI).unique_vector
    (hα s)
  exact hc ▸ Submodule.smul_mem _ (c : ℂ)
    (Submodule.subset_span (Set.mem_range_self (f := classReflectionVec cs hρ.isReflectionRep) J))

/-- Lemma 6.2(2): For any choice of class representatives `rep : ↑(reflPartition cs ρ).toSet → B`
with `rep I ∈ I.1`, the image group `ρ.asGroupHom.range` in `GL(V)` is generated by
`{ρ (cs.simple (rep I))}`. -/
theorem range_asGroupHom_eq_closure_reps {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (rep : ↑(reflPartition cs ρ).toSet → B) (hrep : ∀ I, rep I ∈ I.1) :
    ρ.asGroupHom.range =
      Subgroup.closure (Set.range fun I : ↑(reflPartition cs ρ).toSet ↦
        ρ.asGroupHom (cs.simple (rep I))) := by
  refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr ?_)
  · rintro _ ⟨w, rfl⟩
    induction w using cs.simple_induction with
    | simple s =>
      obtain ⟨I, ⟨hI, hsI⟩, _⟩ := (reflPartition cs ρ).isPartition.2 s
      let J : ↑(reflPartition cs ρ).toSet := ⟨I, hI⟩
      have heq : ρ.asGroupHom (cs.simple s) = ρ.asGroupHom (cs.simple (rep J)) := by
        ext v; exact DFunLike.congr_fun
          (apply_simple_eq_of_reflApprox cs hρ (reflApprox_of_mem_part cs hI hsI (hrep J))) v
      exact heq ▸ Subgroup.subset_closure
        (Set.mem_range_self (f := fun K : ↑(reflPartition cs ρ).toSet ↦
          ρ.asGroupHom (cs.simple (rep K))) J)
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  · rintro _ ⟨I, rfl⟩; exact ⟨cs.simple (rep I), rfl⟩

/-- Monoid-level counterpart of Lemma 6.2(2): the image of `ρ` in `Module.End ℂ V` is the
submonoid generated by `{ρ (cs.simple (rep I))}`. -/
theorem range_eq_submonoid_closure_reps {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (rep : ↑(reflPartition cs ρ).toSet → B) (hrep : ∀ I, rep I ∈ I.1) :
    MonoidHom.mrange ρ =
      Submonoid.closure (Set.range fun I : ↑(reflPartition cs ρ).toSet ↦
        ρ (cs.simple (rep I))) := by
  refine le_antisymm ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨w, rfl⟩
    induction w using cs.simple_induction with
    | simple s =>
      obtain ⟨I, ⟨hI, hsI⟩, _⟩ := (reflPartition cs ρ).isPartition.2 s
      let J : ↑(reflPartition cs ρ).toSet := ⟨I, hI⟩
      rw [apply_simple_eq_of_reflApprox cs hρ (reflApprox_of_mem_part cs hI hsI (hrep J))]
      exact Submonoid.subset_closure
        (Set.mem_range_self (f := fun K : ↑(reflPartition cs ρ).toSet ↦ ρ (cs.simple (rep K))) J)
    | one => rw [map_one]; exact Submonoid.one_mem _
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact Submonoid.mul_mem _ ih₁ ih₂
  · rintro _ ⟨I, rfl⟩; exact ⟨cs.simple (rep I), rfl⟩

/-- Lemma 6.2(3): If `r ∈ I` and `t ∈ J` lie in distinct equivalence classes `I ≠ J` of
`reflPartition cs ρ` and `M r t ≠ 0` (`m_{rt} < ∞`), then `classReflectionVec cs hρ I` and
`classReflectionVec cs hρ J` are linearly independent. -/
theorem linearIndependent_classReflectionVec_of_ne {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) {I J : ↑(reflPartition cs ρ).toSet} (hIJ : I ≠ J)
    {r t : B} (hr : r ∈ (I : Set B)) (ht : t ∈ (J : Set B)) (hm : M r t ≠ 0) :
    LinearIndependent ℂ ![classReflectionVec cs hρ I, classReflectionVec cs hρ J] := by
  by_contra hdep
  have hr_refl := isReflectionAt_classReflectionVec cs hρ I hr
  have ht_refl := isReflectionAt_classReflectionVec cs hρ J ht
  rw [linearIndependent_pair_iff_not_smul' ht_refl.ne_zero] at hdep; push Not at hdep
  obtain ⟨c, hc⟩ := hdep
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hr_refl.ne_zero hc
  have hprop : AreProportionalReflections cs ρ r t :=
    ⟨classReflectionVec cs hρ I, classReflectionVec cs hρ J, hr_refl, ht_refl,
      Units.mk0 c hc0, hc⟩
  exact hIJ (Subtype.ext (eq_of_mem_reflPartition_of_reflApprox cs I.2 J.2 hr ht
    (reflApprox_of_reflSim cs (Or.inr ⟨hm, hprop⟩))))

end ProportionalityAndEquivalence

/-! ### Partition GCD Entry, Lemma 6.3, Quotient Coxeter System, Theorem 6.4, and Uniqueness -/

section PartitionFactorization

variable {B W V U : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Greatest common divisor `d_{I,J}` of the finite Coxeter matrix entries `M r t` (`M r t ≠ 0`)
between `I` and `J`, defined without finiteness assumptions as the `natAbs` of a generator of the
principal ideal spanned by `{(M r t : ℤ) | r ∈ I ∧ t ∈ J}` (yielding `0` when all `M r t = 0`,
matching the convention `\gcd \emptyset = \infty` under `0 ↔ ∞`). -/
noncomputable def partCoxeterEntry (M : CoxeterMatrix B) (I J : Set B) : ℕ :=
  let J_id : Ideal ℤ := Ideal.span {(M r t : ℤ) | (r ∈ I) (t ∈ J)}
  (Submodule.IsPrincipal.generator J_id).natAbs

theorem partCoxeterEntry_def (M : CoxeterMatrix B) (I J : Set B) :
    partCoxeterEntry M I J =
      (Submodule.IsPrincipal.generator
        (Ideal.span {(M r t : ℤ) | (r ∈ I) (t ∈ J)} : Ideal ℤ)).natAbs := (rfl)

private theorem span_partCoxeterEntry (M : CoxeterMatrix B) (I J : Set B) :
    Ideal.span ({(partCoxeterEntry M I J : ℤ)} : Set ℤ) =
      Ideal.span {(M r t : ℤ) | (r ∈ I) (t ∈ J)} := by
  rw [partCoxeterEntry_def, Int.span_natAbs, Ideal.span_singleton_generator]

theorem partCoxeterEntry_symm (M : CoxeterMatrix B) (I J : Set B) :
    partCoxeterEntry M I J = partCoxeterEntry M J I := by
  have hset : {(M r t : ℤ) | (r ∈ I) (t ∈ J)} = {(M t r : ℤ) | (t ∈ J) (r ∈ I)} := Set.ext fun _ ↦
    ⟨fun ⟨r, hr, t, ht, hz⟩ ↦ ⟨t, ht, r, hr, by rwa [M.symmetric t r]⟩,
     fun ⟨t, ht, r, hr, hz⟩ ↦ ⟨r, hr, t, ht, by rwa [M.symmetric r t]⟩⟩
  have hspan : Ideal.span ({(partCoxeterEntry M I J : ℤ)} : Set ℤ) =
      Ideal.span ({(partCoxeterEntry M J I : ℤ)} : Set ℤ) := by
    rw [span_partCoxeterEntry, span_partCoxeterEntry, hset]
  exact Nat.dvd_antisymm
    (Int.ofNat_dvd.mp <| Ideal.mem_span_singleton.mp <| hspan ▸ Ideal.subset_span rfl)
    (Int.ofNat_dvd.mp <| Ideal.mem_span_singleton.mp <| hspan.symm ▸ Ideal.subset_span rfl)

theorem dvd_partCoxeterEntry_iff (M : CoxeterMatrix B) (I J : Set B) (k : ℕ) :
    k ∣ partCoxeterEntry M I J ↔ ∀ r ∈ I, ∀ t ∈ J, M r t ≠ 0 → k ∣ M r t := by
  rw [← Int.ofNat_dvd, partCoxeterEntry_def, Int.dvd_natAbs,
    Submodule.IsPrincipal.dvd_generator_span_iff]
  refine ⟨fun h r hr t ht _ ↦ Int.ofNat_dvd.mp (h (M r t : ℤ) ⟨r, hr, t, ht, rfl⟩), ?_⟩
  rintro h _ ⟨r, hr, t, ht, rfl⟩
  by_cases hm : M r t = 0
  · simp [hm]
  · exact Int.ofNat_dvd.mpr (h r hr t ht hm)

theorem partCoxeterEntry_dvd (M : CoxeterMatrix B) {I J : Set B} {r t : B}
    (hr : r ∈ I) (ht : t ∈ J) : partCoxeterEntry M I J ∣ M r t := by
  by_cases hm : M r t = 0
  · simp [hm]
  · exact (dvd_partCoxeterEntry_iff M I J (partCoxeterEntry M I J)).mp dvd_rfl r hr t ht hm

theorem partCoxeterEntry_eq_zero_iff (M : CoxeterMatrix B) (I J : Set B) :
    partCoxeterEntry M I J = 0 ↔ ∀ r ∈ I, ∀ t ∈ J, M r t = 0 := by
  rw [← Nat.zero_dvd, dvd_partCoxeterEntry_iff]
  exact ⟨fun h r hr t ht ↦ by by_contra hm; exact hm (Nat.eq_zero_of_zero_dvd (h r hr t ht hm)),
    fun h r hr t ht hm ↦ absurd (h r hr t ht) hm⟩

theorem exists_ne_zero_of_partCoxeterEntry_ne_zero {M : CoxeterMatrix B} {I J : Set B}
    (h : partCoxeterEntry M I J ≠ 0) : ∃ r ∈ I, ∃ t ∈ J, M r t ≠ 0 := by
  by_contra hnot; push Not at hnot; exact h ((partCoxeterEntry_eq_zero_iff M I J).mpr hnot)

/-- If an element `u` of a group satisfies `u ^ M r t = 1` whenever `r ∈ I`, `t ∈ J`, and
`M r t ≠ 0`, then `u ^ partCoxeterEntry M I J = 1`. -/
theorem pow_partCoxeterEntry_eq_one {G : Type*} [Group G] (M : CoxeterMatrix B) (I J : Set B)
    (u : G) (hu : ∀ r ∈ I, ∀ t ∈ J, M r t ≠ 0 → u ^ M r t = 1) :
    u ^ partCoxeterEntry M I J = 1 := by
  have hmem : (partCoxeterEntry M I J : ℤ) ∈
      (Ideal.span {(M r t : ℤ) | (r ∈ I) (t ∈ J)} : Ideal ℤ) :=
    span_partCoxeterEntry M I J ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzpow : ∀ z ∈ (Ideal.span {(M r t : ℤ) | (r ∈ I) (t ∈ J)} : Ideal ℤ), u ^ z = 1 :=
    fun _ hz ↦ Submodule.span_induction (fun _ ⟨r, hr, t, ht, h⟩ ↦ by
        subst h; rw [zpow_natCast]; by_cases hm : M r t = 0 <;> simp [hm, hu r hr t ht])
      (by simp) (fun _ _ _ _ ihx ihy ↦ by rw [zpow_add, ihx, ihy, mul_one])
      (fun a _ _ ihx ↦ by rw [smul_eq_mul, mul_comm, zpow_mul, ihx, one_zpow]) hz
  simpa [zpow_natCast] using hzpow (partCoxeterEntry M I J : ℤ) hmem

/-- Lemma 6.3(1): For any class representatives `rep I ∈ I.1` of `reflPartition cs ρ`,
`(ρ (cs.simple (rep I)) * ρ (cs.simple (rep J))) ^ partCoxeterEntry M I.1 J.1 = 1`. -/
theorem pow_partCoxeterEntry_reps_eq_one {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (rep : ↑(reflPartition cs ρ).toSet → B) (hrep : ∀ K, rep K ∈ K.1)
    (I J : ↑(reflPartition cs ρ).toSet) :
    (ρ (cs.simple (rep I)) * ρ (cs.simple (rep J))) ^ partCoxeterEntry M I.1 J.1 = 1 := by
  have hu : (ρ.asGroupHom (cs.simple (rep I)) * ρ.asGroupHom (cs.simple (rep J))) ^
      partCoxeterEntry M I.1 J.1 = 1 := by
    refine pow_partCoxeterEntry_eq_one M I.1 J.1 _ fun r hr t ht _ ↦ ?_
    have hr_eq : ρ.asGroupHom (cs.simple (rep I)) = ρ.asGroupHom (cs.simple r) := by
      ext v; exact DFunLike.congr_fun
        (apply_simple_eq_of_reflApprox cs hρ (reflApprox_of_mem_part cs I.2 (hrep I) hr)) v
    have ht_eq : ρ.asGroupHom (cs.simple (rep J)) = ρ.asGroupHom (cs.simple t) := by
      ext v; exact DFunLike.congr_fun
        (apply_simple_eq_of_reflApprox cs hρ (reflApprox_of_mem_part cs J.2 (hrep J) ht)) v
    rw [hr_eq, ht_eq, ← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
  simpa [Units.ext_iff, Units.val_pow_eq_pow_val, Representation.asGroupHom_apply] using hu

/-- Lemma 6.3(2): For distinct classes `I ≠ J` of `reflPartition cs ρ`,
`partCoxeterEntry M I.1 J.1 ≠ 1`. -/
theorem partCoxeterEntry_reflPartition_ne_one {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) {I J : ↑(reflPartition cs ρ).toSet} (hIJ : I ≠ J) :
    partCoxeterEntry M I.1 J.1 ≠ 1 := by
  intro hone
  obtain ⟨r, hr, t, ht, hm⟩ := exists_ne_zero_of_partCoxeterEntry_ne_zero (by omega :
    partCoxeterEntry M I.1 J.1 ≠ 0)
  have hpow := pow_partCoxeterEntry_reps_eq_one cs hρ (reflPartRep cs) (reflPartRep_mem cs) I J
  rw [hone, pow_one] at hpow
  have hJinv := (isReflectionAt_classReflectionVec_rep cs hρ J).mul_self_eq_one
  have heq : ρ (cs.simple (reflPartRep cs I)) = ρ (cs.simple (reflPartRep cs J)) := by
    calc ρ (cs.simple (reflPartRep cs I))
        = (ρ (cs.simple (reflPartRep cs I)) * ρ (cs.simple (reflPartRep cs J))) *
            ρ (cs.simple (reflPartRep cs J)) := by rw [mul_assoc, hJinv, mul_one]
      _ = ρ (cs.simple (reflPartRep cs J)) := by rw [hpow, one_mul]
  have hαI : IsReflectionAt (ρ (cs.simple (reflPartRep cs J))) (classReflectionVec cs hρ I) :=
    heq ▸ isReflectionAt_classReflectionVec_rep cs hρ I
  have hαJ := isReflectionAt_classReflectionVec_rep cs hρ J
  obtain ⟨c, hc⟩ := hαJ.unique_vector hαI
  exact ((linearIndependent_pair_iff_not_smul' hαJ.ne_zero).mp
    (linearIndependent_classReflectionVec_of_ne cs hρ hIJ hr ht hm)) (c : ℂ) hc

/-- Sharp positivity form of Lemma 6.3(2): when `I ≠ J` and `partCoxeterEntry M I.1 J.1 ≠ 0`
(`d_{ij} < ∞`), `1 < partCoxeterEntry M I.1 J.1`. -/
theorem one_lt_partCoxeterEntry_reflPartition {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) {I J : ↑(reflPartition cs ρ).toSet} (hIJ : I ≠ J)
    (hne0 : partCoxeterEntry M I.1 J.1 ≠ 0) : 1 < partCoxeterEntry M I.1 J.1 := by
  have := partCoxeterEntry_reflPartition_ne_one cs hρ hIJ; omega

/-- The unique part `I : ↑P.toSet` containing `s : B` for `P : Setoid.Partitions B`. -/
noncomputable def partOf (P : Setoid.Partitions B) (s : B) : ↑P.toSet :=
  ⟨(P.isPartition.2 s).choose, (P.isPartition.2 s).choose_spec.1.1⟩

theorem mem_partOf (P : Setoid.Partitions B) (s : B) : s ∈ (partOf P s).1 :=
  (P.isPartition.2 s).choose_spec.1.2

theorem partOf_eq_iff {P : Setoid.Partitions B} {s : B} {I : ↑P.toSet} :
    partOf P s = I ↔ s ∈ I.1 :=
  ⟨fun h ↦ h ▸ mem_partOf P s,
   fun hs ↦ Subtype.ext ((P.isPartition.2 s).choose_spec.2 I.1 ⟨I.2, hs⟩).symm⟩

theorem partOf_surjective (P : Setoid.Partitions B) : Function.Surjective (partOf P) := fun I ↦
  let ⟨s, hs⟩ := Setoid.nonempty_of_mem_partition P.isPartition I.2
  ⟨s, partOf_eq_iff.mpr hs⟩

/-- Quotient Coxeter matrix `(d_{I,J})` indexed by `↑P.toSet` for any partition `P` satisfying
`partCoxeterEntry M I.1 J.1 ≠ 1` whenever `I ≠ J`. -/
noncomputable def partCoxeterMatrix (M : CoxeterMatrix B) (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1) :
    CoxeterMatrix ↑P.toSet where
  M := Matrix.of fun I J ↦ by classical exact if I = J then 1 else partCoxeterEntry M I.1 J.1
  isSymm := by
    ext I J; classical dsimp [Matrix.transpose, Function.swap]
    by_cases h : I = J
    · subst h; simp
    · simp [h, Ne.symm h, partCoxeterEntry_symm]
  diagonal _ := by classical simp
  off_diagonal I J hIJ := by
    classical dsimp; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIJ]; exact hP I J hIJ

theorem partCoxeterMatrix_diagonal (M : CoxeterMatrix B) (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1) (I : ↑P.toSet) :
    partCoxeterMatrix M P hP I I = 1 := (partCoxeterMatrix M P hP).diagonal I

theorem partCoxeterMatrix_off_diagonal (M : CoxeterMatrix B) (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1)
    {I J : ↑P.toSet} (hIJ : I ≠ J) :
    partCoxeterMatrix M P hP I J = partCoxeterEntry M I.1 J.1 := by
  classical
  change (if I = J then 1 else partCoxeterEntry M I.1 J.1) = partCoxeterEntry M I.1 J.1
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hIJ

theorem partCoxeterMatrix_dvd (M : CoxeterMatrix B) (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1) (r t : B) :
    partCoxeterMatrix M P hP (partOf P r) (partOf P t) ∣ M r t := by
  by_cases h : partOf P r = partOf P t
  · rw [h, partCoxeterMatrix_diagonal]; exact one_dvd _
  · rw [partCoxeterMatrix_off_diagonal M P hP h]
    exact partCoxeterEntry_dvd M (mem_partOf P r) (mem_partOf P t)

/-- Canonical quotient homomorphism `W →* (partCoxeterMatrix M P hP).Group` sending `cs.simple s`
to `.simple (partOf P s)`. -/
noncomputable def partQuotHom (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1) :
    W →* (partCoxeterMatrix M P hP).Group :=
  cs.lift ⟨fun s ↦ (partCoxeterMatrix M P hP).simple (partOf P s), fun r t ↦ by
    obtain ⟨q, hq⟩ := partCoxeterMatrix_dvd M P hP r t
    rw [hq, pow_mul, ← CoxeterMatrix.toCoxeterSystem_simple,
      (partCoxeterMatrix M P hP).toCoxeterSystem.simple_mul_simple_pow, one_pow]⟩

@[simp]
theorem partQuotHom_simple (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1) (s : B) :
    partQuotHom cs P hP (cs.simple s) = (partCoxeterMatrix M P hP).simple (partOf P s) :=
  cs.lift_apply_simple _ s

theorem partQuotHom_simple_of_mem (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1)
    {I : ↑P.toSet} {s : B} (hs : s ∈ I.1) :
    partQuotHom cs P hP (cs.simple s) = (partCoxeterMatrix M P hP).simple I := by
  rw [partQuotHom_simple, partOf_eq_iff.mpr hs]

theorem partQuotHom_surjective (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1) :
    Function.Surjective (partQuotHom cs P hP) := fun w ↦
  (partCoxeterMatrix M P hP).toCoxeterSystem.simple_induction
    (p := fun y ↦ ∃ x, partQuotHom cs P hP x = y) w
    (fun I ↦ let ⟨s, hs⟩ := partOf_surjective P I
      ⟨cs.simple s, by rw [partQuotHom_simple, hs, CoxeterMatrix.toCoxeterSystem_simple]⟩)
    ⟨1, map_one _⟩
    (fun _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ * x₂, by rw [map_mul, hx₁, hx₂]⟩)

/-- Quotient Coxeter matrix `(d_{ij})` associated to a reflection representation `ρ`. -/
@[expose] noncomputable def reflQuotCoxeterMatrix {ρ : Representation ℂ W V}
    (hρ : IsReflectionRep cs ρ) : CoxeterMatrix ↑(reflPartition cs ρ).toSet :=
  partCoxeterMatrix M (reflPartition cs ρ)
    (fun _ _ hIJ ↦ partCoxeterEntry_reflPartition_ne_one cs hρ hIJ)

theorem reflQuotCoxeterMatrix_def {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) :
    reflQuotCoxeterMatrix cs hρ =
      partCoxeterMatrix M (reflPartition cs ρ)
        (fun _ _ hIJ ↦ partCoxeterEntry_reflPartition_ne_one cs hρ hIJ) := rfl

theorem reflQuotCoxeterMatrix_off_diagonal {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    {I J : ↑(reflPartition cs ρ).toSet} (hIJ : I ≠ J) :
    reflQuotCoxeterMatrix cs hρ I J = partCoxeterEntry M I.1 J.1 :=
  partCoxeterMatrix_off_diagonal M (reflPartition cs ρ) _ hIJ

/-- Theorem 6.4(1): Surjective homomorphism `π_V : W →* \overline{W}` sending `s ∈ I` to `θ_I`. -/
noncomputable def reflQuotHom {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) :
    W →* (reflQuotCoxeterMatrix cs hρ).Group :=
  partQuotHom cs (reflPartition cs ρ)
    (fun _ _ hIJ ↦ partCoxeterEntry_reflPartition_ne_one cs hρ hIJ)

theorem reflQuotHom_def {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) :
    reflQuotHom cs hρ =
      partQuotHom cs (reflPartition cs ρ)
        (fun _ _ hIJ ↦ partCoxeterEntry_reflPartition_ne_one cs hρ hIJ) := (rfl)

@[simp]
theorem reflQuotHom_simple {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) (s : B) :
    reflQuotHom cs hρ (cs.simple s) =
      (reflQuotCoxeterMatrix cs hρ).simple (partOf (reflPartition cs ρ) s) :=
  partQuotHom_simple cs (reflPartition cs ρ) _ s

theorem reflQuotHom_simple_of_mem {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    {I : ↑(reflPartition cs ρ).toSet} {s : B} (hs : s ∈ I.1) :
    reflQuotHom cs hρ (cs.simple s) = (reflQuotCoxeterMatrix cs hρ).simple I :=
  partQuotHom_simple_of_mem cs (reflPartition cs ρ) _ hs

theorem reflQuotHom_surjective {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) :
    Function.Surjective (reflQuotHom cs hρ) :=
  partQuotHom_surjective cs (reflPartition cs ρ) _

/-- Representation `\overline{\rho}` of `(reflQuotCoxeterMatrix cs hρ).Group` on `V` sending each
quotient generator `θ_I` to `ρ (cs.simple (reflPartRep cs I))`. -/
noncomputable def reflQuotRep {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) :
    Representation ℂ (reflQuotCoxeterMatrix cs hρ).Group V :=
  (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.lift
    ⟨fun I ↦ ρ (cs.simple (reflPartRep cs I)), fun I J ↦ by
      by_cases hIJ : I = J
      · subst hIJ; rw [(reflQuotCoxeterMatrix cs hρ).diagonal I, pow_one]
        exact (isReflectionAt_classReflectionVec_rep cs hρ I).mul_self_eq_one
      · rw [reflQuotCoxeterMatrix_off_diagonal cs hρ hIJ]
        exact pow_partCoxeterEntry_reps_eq_one cs hρ (reflPartRep cs) (reflPartRep_mem cs) I J⟩

@[simp]
theorem reflQuotRep_simple {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (I : ↑(reflPartition cs ρ).toSet) :
    reflQuotRep cs hρ ((reflQuotCoxeterMatrix cs hρ).simple I) =
      ρ (cs.simple (reflPartRep cs I)) := by
  rw [← CoxeterMatrix.toCoxeterSystem_simple]
  exact (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.lift_apply_simple _ I

theorem reflQuotRep_simple_of_mem {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    {I : ↑(reflPartition cs ρ).toSet} {s : B} (hs : s ∈ I.1) :
    reflQuotRep cs hρ ((reflQuotCoxeterMatrix cs hρ).simple I) = ρ (cs.simple s) := by
  rw [reflQuotRep_simple]
  exact apply_simple_eq_of_reflApprox cs hρ
    (reflApprox_of_mem_part cs I.2 (reflPartRep_mem cs I) hs)

/-- Theorem 6.4(2): For any spanned reflection representation `ρ`, the quotient representation
`reflQuotRep cs hρ.isReflectionRep` is an R-representation of `\overline{W}`. -/
theorem isRRep_reflQuotRep {ρ : Representation ℂ W V} (hρ : IsSpannedReflectionRep cs ρ) :
    IsRRep (reflQuotCoxeterMatrix cs hρ.isReflectionRep).toCoxeterSystem
      (reflQuotRep cs hρ.isReflectionRep) := by
  refine isRRep_iff.mpr ⟨classReflectionVec cs hρ.isReflectionRep, fun I ↦ ?_,
    span_classReflectionVec_eq_top cs hρ, fun I J hIJ hd ↦ ?_⟩
  · rw [CoxeterMatrix.toCoxeterSystem_simple, reflQuotRep_simple]
    exact isReflectionAt_classReflectionVec_rep cs hρ.isReflectionRep I
  · rw [reflQuotCoxeterMatrix_off_diagonal cs hρ.isReflectionRep hIJ] at hd
    obtain ⟨r, hr, t, ht, hm⟩ := exists_ne_zero_of_partCoxeterEntry_ne_zero hd
    exact linearIndependent_classReflectionVec_of_ne cs hρ.isReflectionRep hIJ hr ht hm

/-- Theorem 6.4(3): Factorization `ρ = (reflQuotRep cs hρ).comp (reflQuotHom cs hρ)` through
`\overline{W}`. -/
theorem comp_reflQuotHom_eq {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ) :
    (reflQuotRep cs hρ).comp (reflQuotHom cs hρ) = ρ :=
  cs.ext_simple fun s ↦ by
    rw [MonoidHom.comp_apply, reflQuotHom_simple,
      reflQuotRep_simple_of_mem cs hρ (mem_partOf (reflPartition cs ρ) s)]

/-- Canonical bijection between the parts of `reflPartition` for equivalent representations. -/
def reflPartitionSubtypeEquiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (e : ρ.Equiv σ) : ↑(reflPartition cs ρ).toSet ≃ ↑(reflPartition cs σ).toSet where
  toFun I := ⟨I.1, by rw [← reflPartition_eq_of_equiv cs e]; exact I.2⟩
  invFun J := ⟨J.1, by rw [reflPartition_eq_of_equiv cs e]; exact J.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reflQuotCoxeterMatrix_eq_of_equiv {ρ : Representation ℂ W V}
    {σ : Representation ℂ W U} (hρ : IsReflectionRep cs ρ) (hσ : IsReflectionRep cs σ)
    (e : ρ.Equiv σ) (I J : ↑(reflPartition cs ρ).toSet) :
    reflQuotCoxeterMatrix cs hρ I J =
      reflQuotCoxeterMatrix cs hσ (reflPartitionSubtypeEquiv cs e I)
        (reflPartitionSubtypeEquiv cs e J) := by
  by_cases hIJ : I = J
  · subst hIJ; simp
  · rw [reflQuotCoxeterMatrix_off_diagonal cs hρ hIJ,
      reflQuotCoxeterMatrix_off_diagonal cs hσ
        ((reflPartitionSubtypeEquiv cs e).injective.ne hIJ)]; rfl

/-- Remark (uniqueness of quotient R-representation up to equivalence): An equivalence `e : ρ ≃ σ`
between reflection representations induces a canonical Coxeter-group isomorphism between their
quotient groups. -/
noncomputable def reflQuotGroupEquivOfEquiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (hρ : IsReflectionRep cs ρ) (hσ : IsReflectionRep cs σ) (e : ρ.Equiv σ) :
    (reflQuotCoxeterMatrix cs hρ).Group ≃* (reflQuotCoxeterMatrix cs hσ).Group := by
  let eqP := reflPartitionSubtypeEquiv cs e
  let toHom : (reflQuotCoxeterMatrix cs hρ).Group →* (reflQuotCoxeterMatrix cs hσ).Group :=
    (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.lift
      ⟨fun I ↦ (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple (eqP I), fun I J ↦ by
        rw [reflQuotCoxeterMatrix_eq_of_equiv cs hρ hσ e I J]
        exact (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple_mul_simple_pow (eqP I) (eqP J)⟩
  let invHom : (reflQuotCoxeterMatrix cs hσ).Group →* (reflQuotCoxeterMatrix cs hρ).Group :=
    (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.lift
      ⟨fun J ↦ (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.simple (eqP.symm J), fun I J ↦ by
        have hM' := reflQuotCoxeterMatrix_eq_of_equiv cs hρ hσ e (eqP.symm I) (eqP.symm J)
        simp only [eqP, Equiv.apply_symm_apply] at hM'; rw [← hM']
        exact (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.simple_mul_simple_pow _ _⟩
  have hto : ∀ I, toHom ((reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.simple I) =
      (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple (eqP I) :=
    (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.lift_apply_simple _
  have hinv : ∀ J, invHom ((reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple J) =
      (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.simple (eqP.symm J) :=
    (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.lift_apply_simple _
  exact MonoidHom.toMulEquiv toHom invHom
    ((reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.ext_simple fun I ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hto, hinv, Equiv.symm_apply_apply])
    ((reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.ext_simple fun J ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hinv, hto, Equiv.apply_symm_apply])

@[simp]
theorem reflQuotGroupEquivOfEquiv_simple {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (hρ : IsReflectionRep cs ρ) (hσ : IsReflectionRep cs σ) (e : ρ.Equiv σ)
    (I : ↑(reflPartition cs ρ).toSet) :
    reflQuotGroupEquivOfEquiv cs hρ hσ e ((reflQuotCoxeterMatrix cs hρ).simple I) =
      (reflQuotCoxeterMatrix cs hσ).simple (reflPartitionSubtypeEquiv cs e I) := by
  let eqP := reflPartitionSubtypeEquiv cs e
  have hlift : ((reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.lift
      ⟨fun K ↦ (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple (eqP K), fun K L ↦ by
        rw [reflQuotCoxeterMatrix_eq_of_equiv cs hρ hσ e K L]
        exact (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple_mul_simple_pow
          (eqP K) (eqP L)⟩)
      ((reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.simple I) =
      (reflQuotCoxeterMatrix cs hσ).toCoxeterSystem.simple (eqP I) :=
    (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.lift_apply_simple _ I
  simpa [reflQuotGroupEquivOfEquiv, MonoidHom.toMulEquiv_apply,
    CoxeterMatrix.toCoxeterSystem_simple] using hlift

/-- Remark: Equivalent reflection representations have equivalent quotient representations
`reflQuotRep` along `reflQuotGroupEquivOfEquiv`. -/
noncomputable def reflQuotRepEquivOfEquiv {ρ : Representation ℂ W V} {σ : Representation ℂ W U}
    (hρ : IsReflectionRep cs ρ) (hσ : IsReflectionRep cs σ) (e : ρ.Equiv σ) :
    Representation.Equiv (reflQuotRep cs hρ)
      ((reflQuotRep cs hσ).comp (reflQuotGroupEquivOfEquiv cs hρ hσ e).toMonoidHom) :=
  Representation.Equiv.mk e.toLinearEquiv fun g ↦ by
    induction g using (reflQuotCoxeterMatrix cs hρ).toCoxeterSystem.simple_induction with
    | simple I =>
      rw [CoxeterMatrix.toCoxeterSystem_simple, reflQuotRep_simple, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, reflQuotGroupEquivOfEquiv_simple,
        reflQuotRep_simple_of_mem cs hσ (reflPartRep_mem cs I)]
      exact e.toIntertwiningMap.isIntertwining' (cs.simple (reflPartRep cs I))
    | one => ext v; simp
    | mul _ g₂ ih₁ ih₂ =>
      ext v
      have h1 := LinearMap.congr_fun ih₁ (reflQuotRep cs hρ g₂ v)
      have h2 := LinearMap.congr_fun ih₂ v
      simp only [map_mul, LinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
      rw [h1, h2]

/-- Two representations pulled back along the surjective quotient map `partQuotHom cs P hP` are
equivalent as `W`-representations iff they are equivalent as `\overline{W}`-representations. -/
noncomputable def rRepEquivOfCompPartQuotHom (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1)
    {ρ₁ : Representation ℂ (partCoxeterMatrix M P hP).Group V}
    {ρ₂ : Representation ℂ (partCoxeterMatrix M P hP).Group U}
    (e : Representation.Equiv (ρ₁.comp (partQuotHom cs P hP)) (ρ₂.comp (partQuotHom cs P hP))) :
    Representation.Equiv ρ₁ ρ₂ :=
  Representation.Equiv.mk e.toLinearEquiv fun g ↦
    let ⟨w, hw⟩ := partQuotHom_surjective cs P hP g
    hw ▸ e.toIntertwiningMap.isIntertwining' w

/-- Condition 2 of admissibility: a subset `I : Set B` is *inseparable* with respect to finite
Coxeter entries if `I` cannot be split into two nonempty disjoint subsets `J` and `J'` with
`M r t = 0` for all `r ∈ J` and `t ∈ J'`. -/
def IsFiniteEntryInseparable (M : CoxeterMatrix B) (I : Set B) : Prop :=
  ¬ ∃ J J' : Set B, J.Nonempty ∧ J'.Nonempty ∧ Disjoint J J' ∧ I = J ∪ J' ∧
    ∀ r ∈ J, ∀ t ∈ J', M r t = 0

theorem isFiniteEntryInseparable_iff {M : CoxeterMatrix B} {I : Set B} :
    IsFiniteEntryInseparable M I ↔
      ¬ ∃ J J' : Set B, J.Nonempty ∧ J'.Nonempty ∧ Disjoint J J' ∧ I = J ∪ J' ∧
        ∀ r ∈ J, ∀ t ∈ J', M r t = 0 := Iff.rfl

/-- Every equivalence class `I` of `reflPartition cs ρ` is finite-entry inseparable. -/
theorem isFiniteEntryInseparable_of_mem_reflPartition {ρ : Representation ℂ W V}
    {I : Set B} (hI : I ∈ (reflPartition cs ρ).toSet) :
    IsFiniteEntryInseparable M I := by
  rintro ⟨J, J', ⟨r₀, hr₀⟩, ⟨t₀, ht₀⟩, hdisj, hIeq, hzero⟩
  have hrel : reflApprox cs ρ r₀ t₀ :=
    reflApprox_of_mem_part cs hI (hIeq ▸ Or.inl hr₀) (hIeq ▸ Or.inr ht₀)
  have hstep : ∀ {u v : B}, reflSim cs ρ u v → u ∈ J → v ∈ J := fun {u v} huv huJ ↦ by
    rcases huv with rfl | ⟨hm, hprop⟩
    · exact huJ
    · obtain ⟨K, ⟨hK, hvK⟩, _⟩ := (reflPartition cs ρ).isPartition.2 v
      have hIK := eq_of_mem_reflPartition_of_reflApprox cs hI hK (hIeq ▸ Or.inl huJ) hvK
        (reflApprox_of_reflSim cs (Or.inr ⟨hm, hprop⟩))
      have hvI : v ∈ I := hIK.symm ▸ hvK
      rw [hIeq] at hvI
      exact hvI.resolve_right fun hvJ' ↦ hm (hzero u huJ v hvJ')
  have hstay : ∀ {x y : B}, reflApprox cs ρ x y → (x ∈ J ↔ y ∈ J) := fun hxy ↦ by
    induction hxy with
    | rel _ _ huv => exact ⟨hstep huv, hstep (reflSim_symm cs huv)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Set.disjoint_left.mp hdisj ((hstay hrel).mp hr₀) ht₀

/-- Converse recovery for §6.2: if `P : Setoid.Partitions B` satisfies Condition 1 (`d_{I,J} ≠ 1`
for `I ≠ J`) and Condition 2 (every `I ∈ P.toSet` is `IsFiniteEntryInseparable M`), and `barRho`
is any R-representation of `(partCoxeterMatrix M P hP).toCoxeterSystem`, then the reflection
partition of the pullback `barRho.comp (partQuotHom cs P hP)` equals `P`. -/
theorem reflPartition_comp_partQuotHom (P : Setoid.Partitions B)
    (hP : ∀ I J : ↑P.toSet, I ≠ J → partCoxeterEntry M I.1 J.1 ≠ 1)
    (hconn : ∀ I ∈ P.toSet, IsFiniteEntryInseparable M I)
    {barRho : Representation ℂ (partCoxeterMatrix M P hP).Group V}
    (hbar : IsRRep (partCoxeterMatrix M P hP).toCoxeterSystem barRho) :
    reflPartition cs (barRho.comp (partQuotHom cs P hP)) = P := by
  let ρ : Representation ℂ W V := barRho.comp (partQuotHom cs P hP)
  obtain ⟨α, hα, _, hli⟩ := isRRep_iff.mp hbar
  have hρ_at : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α (partOf P s)) := fun s ↦ by
    simpa [ρ, MonoidHom.comp_apply, partQuotHom_simple, CoxeterMatrix.toCoxeterSystem_simple]
      using hα (partOf P s)
  have hsetoid : reflApproxSetoid cs ρ = Setoid.mkClasses P.toSet P.isPartition.2 := by
    ext r t
    constructor
    · intro hrt
      have hpartOf : partOf P r = partOf P t := by
        induction hrt with
        | rel u v huv =>
          rcases huv with rfl | ⟨hm, hprop⟩
          · rfl
          · by_contra hne
            have hd : partCoxeterMatrix M P hP (partOf P u) (partOf P v) ≠ 0 := by
              rw [partCoxeterMatrix_off_diagonal M P hP hne]
              exact fun h0 ↦ hm ((partCoxeterEntry_eq_zero_iff M _ _).mp h0 u
                (mem_partOf P u) v (mem_partOf P v))
            exact (areProportionalReflections_iff_not_linearIndependent cs hρ_at).mp hprop
              (hli (partOf P u) (partOf P v) hne hd)
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      intro S hS hrS
      exact (partOf_eq_iff (P := P) (I := ⟨S, hS⟩)).mp
        (hpartOf.symm.trans (partOf_eq_iff.mpr hrS))
    · intro hsame
      have hmem_t : t ∈ (partOf P r).1 := hsame (partOf P r).1 (partOf P r).2 (mem_partOf P r)
      by_contra hnot
      let I : Set B := (partOf P r).1
      let J : Set B := {x : B | x ∈ I ∧ reflApprox cs ρ r x}
      have hJI : J ⊆ I := fun _ hx ↦ hx.1
      refine hconn I (partOf P r).2 ⟨J, I \ J, ⟨r, mem_partOf P r, reflApprox_refl cs ρ r⟩,
        ⟨t, hmem_t, fun htJ ↦ hnot htJ.2⟩, disjoint_sdiff_self_right,
        (Set.union_sdiff_cancel hJI).symm, fun u hu v hv ↦ ?_⟩
      by_contra hm
      have hprop_uv : AreProportionalReflections cs ρ u v :=
        (areProportionalReflections_iff_of_isReflectionAt cs hρ_at).mpr
          ⟨1, by rw [partOf_eq_iff.mpr hu.1, partOf_eq_iff.mpr hv.1, Units.val_one, one_smul]⟩
      exact hv.2
        ⟨hv.1, reflApprox_trans cs hu.2 (reflApprox_of_reflSim cs (Or.inr ⟨hm, hprop_uv⟩))⟩
  rw [Setoid.Partitions.ext_iff, reflPartition_toSet, hsetoid,
    Setoid.classes_mkClasses P.toSet P.isPartition]

end PartitionFactorization

end Papers.arxiv_2306_12846
