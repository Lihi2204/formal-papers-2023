module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Papers.arxiv_2305_03163.IsoscelesFreeQuotient

/-!
# Sections of Quotient Automorphisms and Semidirect Product Decompositions

Formalizes parts (4) and (5) of Theorem `\ref{thm:isosceles-free-quotient}` and the complemented
semidirect product / $2^m$ component cardinality corollary from Section 5 of Christian Bargetz,
Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 1283–1289, 1332–1352) under
standard Lean axioms.

## Main declarations

- Sections, $\mathbb{Z}_2$-linear bases, and semidirect product decompositions:
  `injective_of_isoGenQuotientSection`, `isComplement'_autFixSubgroup_range`,
  `isoGenQuotientSectionAct`, `isoGenQuotientSectionAct_apply`,
  `semidirectProductMulEquivOfSection`, `semidirectProductMulEquivOfSection_symm_apply`,
  `isoGenQuotientAutAddCommGroup`, `isoGenQuotientAutModule`,
  `existsUnique_hom_of_basis_isoGenQuotient`, `exists_semidirectProduct_isoGenQuotient`.
- Complemented normal subgroup and $2^m$ component cardinality corollary:
  `exists_isComplement'_autFixSubgroup`, `exists_semidirectProduct_quotient`,
  `exists_card_quotient_isoGenSetoid_eq_two_pow`.

## Source correspondence

- `\label{thm:isosceles-free-quotient}` (items (4) & (5), `main.tex` lines 1283–1288,
  1332–1344): `injective_of_isoGenQuotientSection`, `isComplement'_autFixSubgroup_range`,
  `semidirectProductMulEquivOfSection`, `isoGenQuotientAutAddCommGroup`,
  `isoGenQuotientAutModule`, `existsUnique_hom_of_basis_isoGenQuotient`,
  `exists_semidirectProduct_isoGenQuotient`.
- Complement and $2^m$ corollary (`main.tex` lines 1348–1352):
  `exists_isComplement'_autFixSubgroup`, `exists_semidirectProduct_quotient`,
  `exists_card_quotient_isoGenSetoid_eq_two_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Sections, $\mathbb{Z}_2$-linear bases, and semidirect products -/

section IsoGenQuotientSections

/-- Every section `S` of `isoGenQuotientAutHom` is injective. -/
theorem injective_of_isoGenQuotientSection {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (S : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X))
    (hS : (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).comp S = MonoidHom.id _) :
    Function.Injective S :=
  Function.HasLeftInverse.injective ⟨isoGenQuotientAutHom h1 q hq0 ha hq_Icc,
    fun g ↦ DFunLike.congr_fun hS g⟩

/-- For every section `S` of `isoGenQuotientAutHom`, `S.range` is a group complement of
`autFixSubgroup (isoGenSetoid X)`. -/
theorem isComplement'_autFixSubgroup_range {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (S : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X))
    (hS : (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).comp S = MonoidHom.id _) :
    (autFixSubgroup (isoGenSetoid X)).IsComplement' S.range := by
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let Q := isoGenQuotientAutHom h1 q hq0 ha hq_Icc
  have hker : Q.ker = autFixSubgroup (isoGenSetoid X) :=
    ker_isoGenQuotientAutHom h1 q hq0 ha hq_Icc
  refine ⟨?_, ?_⟩
  · rintro ⟨h₁, s₁, hs₁⟩ ⟨h₂, s₂, hs₂⟩ heq
    change h₁.1 * s₁ = h₂.1 * s₂ at heq
    have hQ1 : Q h₁.1 = 1 := Q.mem_ker.mp (by rw [hker]; exact h₁.2)
    have hQ2 : Q h₂.1 = 1 := Q.mem_ker.mp (by rw [hker]; exact h₂.2)
    obtain ⟨g₁, rfl⟩ := hs₁
    obtain ⟨g₂, rfl⟩ := hs₂
    have hQg : g₁ = g₂ := by
      have h1' : Q (h₁.1 * S g₁) = g₁ := by
        rw [map_mul, hQ1, one_mul]
        exact DFunLike.congr_fun hS g₁
      have h2' : Q (h₂.1 * S g₂) = g₂ := by
        rw [map_mul, hQ2, one_mul]
        exact DFunLike.congr_fun hS g₂
      exact h1'.symm.trans ((congrArg Q heq).trans h2')
    have hs_eq : S g₁ = S g₂ := congrArg S hQg
    rw [hs_eq] at heq
    exact Prod.ext (Subtype.ext (mul_right_cancel heq)) (Subtype.ext hs_eq)
  · intro f
    let g := Q f
    have hQg : Q (S g) = g := DFunLike.congr_fun hS g
    have hmem : f * (S g)⁻¹ ∈ autFixSubgroup (isoGenSetoid X) := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hQg, mul_inv_cancel]
    exact ⟨⟨⟨f * (S g)⁻¹, hmem⟩, ⟨S g, g, rfl⟩⟩, inv_mul_cancel_right f (S g)⟩

/-- Conjugation action of the quotient automorphism group on `autFixSubgroup (isoGenSetoid X)`
induced by a homomorphism `S`. -/
noncomputable def isoGenQuotientSectionAct {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (S : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X)) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →*
      MulAut (autFixSubgroup (isoGenSetoid X)) :=
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := (isInvariantSetoid_isoGenSetoid X).autFixSubgroup_normal
  (autFixSubgroup (isoGenSetoid X)).normalizerMonoidHom.comp
    (S.codRestrict (Subgroup.normalizer (autFixSubgroup (isoGenSetoid X) : Set (X ≃ᵢ X)))
      fun g ↦ (autFixSubgroup (isoGenSetoid X)).normalizer_eq_top ▸ Subgroup.mem_top (S g))

@[simp, grind =]
theorem isoGenQuotientSectionAct_apply {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (S : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X))
    (g : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))
    (h : autFixSubgroup (isoGenSetoid X)) :
    (isoGenQuotientSectionAct h1 q hq0 ha hq_Icc S g h : X ≃ᵢ X) = S g * h.1 * (S g)⁻¹ := rfl

/-- Given a section `S` of `isoGenQuotientAutHom`, `X ≃ᵢ X` decomposes as the semidirect product
of `autFixSubgroup (isoGenSetoid X)` and the quotient automorphism group. -/
noncomputable def semidirectProductMulEquivOfSection {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (S : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X))
    (hS : (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).comp S = MonoidHom.id _) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    (X ≃ᵢ X) ≃*
      (autFixSubgroup (isoGenSetoid X) ⋊[isoGenQuotientSectionAct h1 q hq0 ha hq_Icc S]
        (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))) :=
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := (isInvariantSetoid_isoGenSetoid X).autFixSubgroup_normal
  let hComp := isComplement'_autFixSubgroup_range h1 q hq0 ha hq_Icc S hS
  let eS := MonoidHom.ofInjective (injective_of_isoGenQuotientSection h1 q hq0 ha hq_Icc S hS)
  ((SemidirectProduct.congr (MulEquiv.refl (autFixSubgroup (isoGenSetoid X))) eS
      fun _ ↦ by ext; rfl).trans
    (SemidirectProduct.mulEquivSubgroup hComp)).symm

@[simp, grind =]
theorem semidirectProductMulEquivOfSection_symm_apply {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (S : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X))
    (hS : (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).comp S = MonoidHom.id _)
    (p : let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
      autFixSubgroup (isoGenSetoid X) ⋊[isoGenQuotientSectionAct h1 q hq0 ha hq_Icc S]
        (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))) :
    (semidirectProductMulEquivOfSection h1 q hq0 ha hq_Icc S hS).symm p =
      p.left.1 * S p.right := rfl

/-- When `q` is injective, the quotient automorphism group is Boolean and hence Abelian, giving an
`AddCommGroup` structure on `Additive (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))`.
-/
@[instance_reducible]
noncomputable def isoGenQuotientAutAddCommGroup {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    AddCommGroup (Additive (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))) :=
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  have _ := isIsoscelesFree_isoGenQuotient h1 q hq0 ha hq_Icc hq_inj
  let _ := commGroupOfComm (X := Quotient (isoGenSetoid X))
    fun f g ↦ IsIsoscelesFree.isBooleanGroup_isometryEquiv.mul_comm f g
  inferInstance

/-- When `q` is injective, `Additive (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))`
carries a $\mathbb{Z}_2$-vector space structure. -/
@[instance_reducible]
noncomputable def isoGenQuotientAutModule {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
    Module (ZMod 2) (Additive (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))) :=
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
  have _ := isIsoscelesFree_isoGenQuotient h1 q hq0 ha hq_Icc hq_inj
  AddCommGroup.zmodModule (n := 2) fun f ↦ by
    rw [two_nsmul]
    exact Additive.toMul.injective
      (IsIsoscelesFree.isBooleanGroup_isometryEquiv.mul_self_eq_one f.toMul)

private lemma isBooleanGroup_closure_range_of_basis {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
    let _ := isoGenQuotientAutModule h1 q hq0 ha hq_Icc hq_inj
    ∀ (B : Set (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))),
      LinearIndependent (ZMod 2) (fun b : B ↦ Additive.ofMul b.1) →
      ∀ (β : B → (X ≃ᵢ X)),
        (∀ b : B, isoGenQuotientAutHom h1 q hq0 ha hq_Icc (β b) = b.1) →
        IsBooleanGroup (Subgroup.closure (Set.range β)) := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
  let _ := isoGenQuotientAutModule h1 q hq0 ha hq_Icc hq_inj
  have _ := isIsoscelesFree_isoGenQuotient h1 q hq0 ha hq_Icc hq_inj
  intro B hB_ind β hβ
  by_cases h3 : ∃ c₀ c₁ c₂ : Quotient (isoGenSetoid X), c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₀ ≠ c₂
  · exact (isBoolean_of_three_isoGen_components h1 h3).1.subgroup _
  · have hsub : Subsingleton B := ⟨fun b₁ b₂ ↦ by
      have hne1 : b₁.1 ≠ 1 := fun heq ↦ hB_ind.ne_zero b₁ (congrArg Additive.ofMul heq)
      have hne2 : b₂.1 ≠ 1 := fun heq ↦ hB_ind.ne_zero b₂ (congrArg Additive.ofMul heq)
      have hex : ∃ c₀ : Quotient (isoGenSetoid X), b₁.1 c₀ ≠ c₀ := by
        by_contra hall
        push Not at hall
        exact hne1 (IsometryEquiv.ext hall)
      obtain ⟨c₀, hc₀⟩ := hex
      have hc2 : b₂.1 c₀ ≠ c₀ := fun heq ↦ hne2 (IsometryEquiv.ext (congrFun
        (IsIsoscelesFree.isometry_eq_of_eq_at b₂.1.isometry
          (1 : Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)).isometry heq)))
      have hc12 : b₁.1 c₀ = b₂.1 c₀ := by
        by_contra hne12
        exact h3 ⟨c₀, b₁.1 c₀, b₂.1 c₀, hc₀.symm, hne12, hc2.symm⟩
      exact Subtype.ext (IsometryEquiv.ext (congrFun
        (IsIsoscelesFree.isometry_eq_of_eq_at b₁.1.isometry b₂.1.isometry hc12)))⟩
    by_cases hneB : Nonempty B
    · obtain ⟨b₀⟩ := hneB
      have hne0 : b₀.1 ≠ 1 := fun heq ↦ hB_ind.ne_zero b₀ (congrArg Additive.ofMul heq)
      have hnotfix : β b₀ ∉ autFixSubgroup (isoGenSetoid X) := by
        rw [← ker_isoGenQuotientAutHom h1 q hq0 ha hq_Icc, MonoidHom.mem_ker, hβ b₀]
        exact hne0
      have hsq : β b₀ * β b₀ = 1 :=
        ((aut_mem_autFixSubgroup_or_moves_all_sq_one h1 (β b₀)).resolve_left hnotfix).2
      have hmem_or : ∀ x ∈ Subgroup.closure (Set.range β), x = 1 ∨ x = β b₀ := fun x hx ↦ by
        induction hx using Subgroup.closure_induction with
        | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          rw [Subsingleton.elim b b₀]
          exact Or.inr rfl
        | one => exact Or.inl rfl
        | mul x y _ _ ihx ihy =>
          rcases ihx with rfl | rfl <;> rcases ihy with rfl | rfl
          · exact Or.inl (mul_one 1)
          · exact Or.inr (one_mul _)
          · exact Or.inr (mul_one _)
          · exact Or.inl hsq
        | inv x _ ihx =>
          rcases ihx with rfl | rfl
          · exact Or.inl inv_one
          · exact Or.inr (inv_eq_of_mul_eq_one_right hsq)
      intro ⟨x, hx⟩
      apply Subtype.ext
      rcases hmem_or x hx with rfl | rfl
      · exact mul_one 1
      · exact hsq
    · rw [not_nonempty_iff] at hneB
      have hbot : Subgroup.closure (Set.range β) = ⊥ := by
        rw [Set.range_eq_empty, Subgroup.closure_empty]
      intro ⟨x, hx⟩
      rw [hbot, Subgroup.mem_bot] at hx
      exact Subtype.ext (by simp [hx])

/-- For every $\mathbb{Z}_2$-linear basis `B` of the quotient automorphism group and every section
choice `β : B → (X ≃ᵢ X)`, there is a unique group homomorphism extending `β`, and this
homomorphism is an injective section of `isoGenQuotientAutHom`. -/
theorem existsUnique_hom_of_basis_isoGenQuotient {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
    let _ := isoGenQuotientAutModule h1 q hq0 ha hq_Icc hq_inj
    ∀ (B : Set (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))),
      LinearIndependent (ZMod 2) (fun b : B ↦ Additive.ofMul b.1) →
      Submodule.span (ZMod 2) (Additive.ofMul '' B) = ⊤ →
      ∀ (β : B → (X ≃ᵢ X)),
        (∀ b : B, isoGenQuotientAutHom h1 q hq0 ha hq_Icc (β b) = b.1) →
        ∃ S : (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X),
          (∀ b : B, S b.1 = β b) ∧
          (∀ S' : (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X),
            (∀ b : B, S' b.1 = β b) → S' = S) ∧
          Function.Injective S ∧
          (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).comp S = MonoidHom.id _ := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
  let _ := isoGenQuotientAutModule h1 q hq0 ha hq_Icc hq_inj
  intro B hB_ind hB_span β hβ
  let Q := isoGenQuotientAutHom h1 q hq0 ha hq_Icc
  let Q_aut := Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)
  let H : Subgroup (X ≃ᵢ X) := Subgroup.closure (Set.range β)
  have hH : IsBooleanGroup H :=
    isBooleanGroup_closure_range_of_basis h1 q hq0 ha hq_Icc hq_inj B hB_ind β hβ
  let _ : CommGroup H := { mul_comm := fun x y ↦ hH.mul_comm x y }
  let _ : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule (n := 2) fun x ↦ by
    rw [two_nsmul]
    exact Additive.toMul.injective (hH.mul_self_eq_one x.toMul)
  have hrange : Set.range (fun b : B ↦ Additive.ofMul b.1) = Additive.ofMul '' B := by
    ext x
    exact ⟨fun ⟨⟨b, hb⟩, h⟩ ↦ ⟨b, hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨⟨b, hb⟩, h⟩⟩
  let bas : Module.Basis B (ZMod 2) (Additive Q_aut) :=
    Module.Basis.mk hB_ind (by rw [hrange]; exact hB_span.ge)
  let φ_lin : Additive Q_aut →ₗ[ZMod 2] Additive H :=
    bas.constr (ZMod 2) fun b : B ↦ Additive.ofMul ⟨β b, Subgroup.subset_closure ⟨b, rfl⟩⟩
  let S : Q_aut →* (X ≃ᵢ X) :=
    { toFun := fun g ↦ (Additive.toMul (φ_lin (Additive.ofMul g))).1
      map_one' := by
        change (Additive.toMul (φ_lin 0)).1 = 1
        rw [map_zero]
        rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hm : Additive.ofMul (g₁ * g₂) = Additive.ofMul g₁ + Additive.ofMul g₂ := rfl
        change (Additive.toMul (φ_lin (Additive.ofMul (g₁ * g₂)))).1 =
          (Additive.toMul (φ_lin (Additive.ofMul g₁))).1 *
            (Additive.toMul (φ_lin (Additive.ofMul g₂))).1
        rw [hm, map_add]
        rfl }
  have hS_ext : ∀ b : B, S b.1 = β b := fun b ↦ by
    have hbas : bas b = Additive.ofMul b.1 := Module.Basis.mk_apply _ _ b
    change (Additive.toMul (φ_lin (Additive.ofMul b.1))).1 = β b
    rw [← hbas, Module.Basis.constr_basis]
    rfl
  have hS_uniq : ∀ S' : Q_aut →* (X ≃ᵢ X), (∀ b : B, S' b.1 = β b) → S' = S := fun S' hS' ↦ by
    let E : Submodule (ZMod 2) (Additive Q_aut) :=
      { carrier := {g | S' g.toMul = S g.toMul}
        zero_mem' := by change S' 1 = S 1; simp
        add_mem' := fun {u v} hu hv ↦ by
          change S' (u.toMul * v.toMul) = S (u.toMul * v.toMul)
          rw [map_mul, map_mul, hu, hv]
        smul_mem' := fun c u hu ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · rw [zero_smul]
            change S' 1 = S 1
            simp
          · rwa [one_smul] }
    have hsubE : Additive.ofMul '' B ⊆ E := by
      rintro _ ⟨b, hb, rfl⟩
      exact (hS' ⟨b, hb⟩).trans (hS_ext ⟨b, hb⟩).symm
    have htopE : (⊤ : Submodule (ZMod 2) (Additive Q_aut)) ≤ E := by
      rw [← hB_span, Submodule.span_le]
      exact hsubE
    exact MonoidHom.ext fun g ↦ htopE (Submodule.mem_top : Additive.ofMul g ∈ ⊤)
  have hQ_comp : Q.comp S = MonoidHom.id Q_aut := by
    let F : Submodule (ZMod 2) (Additive Q_aut) :=
      { carrier := {g | Q (S g.toMul) = g.toMul}
        zero_mem' := by change Q (S 1) = 1; simp
        add_mem' := fun {u v} hu hv ↦ by
          change Q (S (u.toMul * v.toMul)) = u.toMul * v.toMul
          rw [map_mul, map_mul, hu, hv]
        smul_mem' := fun c u hu ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · rw [zero_smul]
            change Q (S 1) = 1
            simp
          · rwa [one_smul] }
    have hsubF : Additive.ofMul '' B ⊆ F := by
      rintro _ ⟨b, hb, rfl⟩
      change Q (S b) = b
      rw [hS_ext ⟨b, hb⟩, hβ ⟨b, hb⟩]
    have htopF : (⊤ : Submodule (ZMod 2) (Additive Q_aut)) ≤ F := by
      rw [← hB_span, Submodule.span_le]
      exact hsubF
    exact MonoidHom.ext fun g ↦ htopF (Submodule.mem_top : Additive.ofMul g ∈ ⊤)
  exact ⟨S, hS_ext, hS_uniq, injective_of_isoGenQuotientSection h1 q hq0 ha hq_Icc S hQ_comp,
    hQ_comp⟩

private lemma exists_isoGenQuotient_section {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    ∃ S : (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) →* (X ≃ᵢ X),
      (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).comp S = MonoidHom.id _ := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := isoGenQuotientAutAddCommGroup h1 q hq0 ha hq_Icc hq_inj
  let _ := isoGenQuotientAutModule h1 q hq0 ha hq_Icc hq_inj
  let Q_aut := Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)
  let I := Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive Q_aut)
  let B : Set Q_aut := {g | Additive.ofMul g ∈ I}
  have himg : Additive.ofMul '' B = I := by
    ext v
    exact ⟨fun ⟨g, hg, heq⟩ ↦ heq ▸ hg, fun hv ↦ ⟨Additive.toMul v, hv, rfl⟩⟩
  have hB_span : Submodule.span (ZMod 2) (Additive.ofMul '' B) = ⊤ := by
    rw [himg]
    change Submodule.span (ZMod 2) (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive Q_aut)) = ⊤
    rw [← Module.Basis.range_ofVectorSpace (ZMod 2) (Additive Q_aut)]
    exact (Module.Basis.ofVectorSpace (ZMod 2) (Additive Q_aut)).span_eq
  let e : B ≃ I :=
    ⟨fun b ↦ ⟨Additive.ofMul b.1, b.2⟩, fun i ↦ ⟨Additive.toMul i.1, i.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hB_ind : LinearIndependent (ZMod 2) (fun b : B ↦ Additive.ofMul b.1) := by
    have hI := Module.Basis.ofVectorSpaceIndex.linearIndependent (ZMod 2) (Additive Q_aut)
    exact hI.comp e e.injective
  have hsurj := surjective_isoGenQuotientAutHom h1 q hq0 ha hq_Icc hq_inj
  let β : B → (X ≃ᵢ X) := fun b ↦ (hsurj b.1).choose
  have hβ : ∀ b : B, isoGenQuotientAutHom h1 q hq0 ha hq_Icc (β b) = b.1 :=
    fun b ↦ (hsurj b.1).choose_spec
  obtain ⟨S, _, _, _, hQ_comp⟩ :=
    existsUnique_hom_of_basis_isoGenQuotient h1 q hq0 ha hq_Icc hq_inj B hB_ind hB_span β hβ
  exact ⟨S, hQ_comp⟩

/-- The isometry group `X ≃ᵢ X` decomposes as a semidirect product of
`autFixSubgroup (isoGenSetoid X)` and the quotient automorphism group. -/
theorem exists_semidirectProduct_isoGenQuotient {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    ∃ φ, Nonempty
      ((autFixSubgroup (isoGenSetoid X) ⋊[φ]
        (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X))) ≃* (X ≃ᵢ X)) := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  obtain ⟨S, hS⟩ := exists_isoGenQuotient_section h1 q hq0 ha hq_Icc hq_inj
  exact ⟨isoGenQuotientSectionAct h1 q hq0 ha hq_Icc S,
    ⟨(semidirectProductMulEquivOfSection h1 q hq0 ha hq_Icc S hS).symm⟩⟩

end IsoGenQuotientSections

/-! ### Complement, quotient semidirect product, and $2^m$ cardinality corollary -/

section IsoGenQuotientCorollary

private lemma canonicalIsoGenDist_Icc_mul_one {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (R : Quotient (isoGenDistSetoid h1))
    (hR : ∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) :
    canonicalIsoGenDist h1 R ∈ Set.Icc (1 : ℝ) (2 * 1) := by
  simpa using canonicalIsoGenDist_mem_Icc h1 R hR

/-- For any $1$-homogeneous metric space `X`, the normal subgroup
`autFixSubgroup (isoGenSetoid X)` admits a subgroup complement in `X ≃ᵢ X`. -/
theorem exists_isComplement'_autFixSubgroup {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) :
    ∃ K : Subgroup (X ≃ᵢ X), (autFixSubgroup (isoGenSetoid X)).IsComplement' K := by
  obtain ⟨S, hS⟩ := exists_isoGenQuotient_section h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1)
    (canonicalIsoGenDist_injective h1)
  exact ⟨S.range, isComplement'_autFixSubgroup_range h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1) S hS⟩

/-- For any $1$-homogeneous metric space `X`, `X ≃ᵢ X` is isomorphic to a semidirect product of
`autFixSubgroup (isoGenSetoid X)` by `(X ≃ᵢ X) ⧸ autFixSubgroup (isoGenSetoid X)`. -/
theorem exists_semidirectProduct_quotient {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) :
    let _ := (isInvariantSetoid_isoGenSetoid X).autFixSubgroup_normal
    ∃ φ, Nonempty
      ((autFixSubgroup (isoGenSetoid X) ⋊[φ]
        ((X ≃ᵢ X) ⧸ autFixSubgroup (isoGenSetoid X))) ≃* (X ≃ᵢ X)) := by
  dsimp only
  let _ := (isInvariantSetoid_isoGenSetoid X).autFixSubgroup_normal
  let _ := isoGenQuotientMetricSpace h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1)
  obtain ⟨φ, ⟨eSemi⟩⟩ := exists_semidirectProduct_isoGenQuotient h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1)
    (canonicalIsoGenDist_injective h1)
  let eQ := quotientAutFixSubgroupMulEquiv h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1)
    (canonicalIsoGenDist_injective h1)
  exact ⟨_, ⟨(SemidirectProduct.congr' (MulEquiv.refl (autFixSubgroup (isoGenSetoid X)))
    eQ.symm).symm.trans eSemi⟩⟩

/-- For any nonempty finite $1$-homogeneous metric space `X`, the number of isosceles-generated
components of `X` is a power of $2$. -/
theorem exists_card_quotient_isoGenSetoid_eq_two_pow {X : Type*} [MetricSpace X] [Nonempty X]
    [Finite X] (h1 : IsHomogeneousOfDegree X 1) :
    ∃ m : ℕ, Nat.card (Quotient (isoGenSetoid X)) = 2 ^ m := by
  let _ := isoGenQuotientMetricSpace h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1)
  have _ : Nonempty (Quotient (isoGenSetoid X)) := ⟨⟦Classical.arbitrary X⟧⟩
  have _ : Finite (Quotient (isoGenSetoid X)) :=
    Finite.of_surjective (Quotient.mk (isoGenSetoid X)) Quotient.mk_surjective
  have _ := isIsoscelesFree_isoGenQuotient h1 (canonicalIsoGenDist h1)
    (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1)
    (canonicalIsoGenDist_injective h1)
  exact IsIsoscelesFree.exists_card_eq_two_pow
    (isHomogeneousOfDegree_one_isoGenQuotient h1 (canonicalIsoGenDist h1)
      (canonicalIsoGenDist_zero h1) one_pos (canonicalIsoGenDist_Icc_mul_one h1))

end IsoGenQuotientCorollary

end Papers.arxiv_2305_03163
