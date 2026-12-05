module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Generalized Cartesian Symmetry Classes", arXiv:2304.11917, https://arxiv.org/abs/2304.11917.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Unitary

/-!
# Generalized Cartesian Symmetry Classes: Preliminaries

This module formalizes the generalized trace function, Cartesian permutation operators,
generalized Cartesian symmetrizers, symmetry classes, and stabilizer projections from Section 1 of
`arXiv:2304.11917`.

## Main declarations

* `Papers.arxiv_2304_11917.generalizedTrace`: the operator-valued generalized trace
  $\mathrm{Tr}_{\mathfrak{X}}(A) = \sum_{\sigma \in G} \mathfrak{X}(\sigma)
  \sum_{i=1}^m a_{i,\sigma(i)}$.
* `Papers.arxiv_2304_11917.cartesianPerm`: the Cartesian permutation representation $Q(\sigma)$
  on $\times^m V$ (`PiLp 2 (fun _ : Fin m => V)`).
* `Papers.arxiv_2304_11917.cartesianSymmetrizer`: the generalized Cartesian symmetrizer
  $C_{\mathfrak{X}} = \frac{1}{|G|} \sum_{\sigma \in G} \mathfrak{X}(\sigma) \otimes Q(\sigma)$.
* `Papers.arxiv_2304_11917.isSymmetricProjection_cartesianSymmetrizer`: $C_{\mathfrak{X}}$ is
  an orthogonal projection on $U \otimes \times^m V$.
* `Papers.arxiv_2304_11917.symmClass`: the generalized Cartesian symmetry class
  $V^{\mathfrak{X}}(G) = \mathrm{range}(C_{\mathfrak{X}})$.
* `Papers.arxiv_2304_11917.cartesianSymmetrizer_tmul_eq_iff_generalizedTrace`:
  characterization of equality of generalized Cartesian symmetrized tensors via
  $\mathrm{Tr}_{\mathfrak{X}}$.
* `Papers.arxiv_2304_11917.inner_cartesianSymmetrizer_tmul`: inner product of generalized
  symmetrized tensors in terms of $\mathrm{Tr}_{\mathfrak{X}}$.
* `Papers.arxiv_2304_11917.cartesianSymmetrizer_tmul_cartesianPerm_symm`: the permutation
  shift identity $C_{\mathfrak{X}}(u \otimes x_\sigma^\times) =
  C_{\mathfrak{X}}(\mathfrak{X}(\sigma)u \otimes x^\times)$.
* `Papers.arxiv_2304_11917.stabilizerProj`,
  `Papers.arxiv_2304_11917.isSymmetricProjection_stabilizerProj`, and
  `Papers.arxiv_2304_11917.finrank_range_stabilizerProj_eq`: the stabilizer orthogonal
  projection $T_p$ and its rank formula.

## Source correspondence

* `main.tex` (`arXiv:2304.11917`), Section 1:
  $\mathrm{Tr}_{\mathfrak{X}}(A)$ and adjointness, $Q(\sigma)$, $C_{\mathfrak{X}}$,
  Theorem `\label{projection}`, definition of $V^{\mathfrak{X}}(G)$,
  Theorem `\label{Corollary 5.9}`, Theorem `\label{inner}`, Lemma `\label{1}`,
  and Definition / Theorem `\label{T_p}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexConjugate BigOperators Matrix

namespace Papers.arxiv_2304_11917

/-! ### Finite subgroup sums and group-algebra averaging idempotents -/

section SubgroupFinset

variable {G : Type*} [Group G] [Finite G]

/-- The finite set of elements of a subgroup `H` of a finite group `G`. -/
noncomputable def subgroupFinset (H : Subgroup G) : Finset G :=
  (Set.toFinite (H : Set G)).toFinset

@[simp]
theorem mem_subgroupFinset (H : Subgroup G) {g : G} :
    g ∈ subgroupFinset H ↔ g ∈ H :=
  Set.Finite.mem_toFinset _

/-- `subgroupFinset H` is the image of `Finset.univ : Finset H` under subtype coercion. -/
theorem subgroupFinset_eq_univ (H : Subgroup G) [Fintype H] :
    subgroupFinset H = Finset.univ.map ⟨(Subtype.val : H → G), Subtype.val_injective⟩ := by
  ext g
  simp

@[simp]
theorem card_subgroupFinset (H : Subgroup G) :
    (subgroupFinset H).card = Nat.card H := by
  let _ := Fintype.ofFinite H
  rw [subgroupFinset_eq_univ H, Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Rewrites a sum over `subgroupFinset H` as a `Fintype` sum over the subtype `H`. -/
theorem sum_subgroupFinset_eq_sum_subtype {M : Type*} [AddCommMonoid M]
    (H : Subgroup G) [Fintype H] (f : G → M) :
    ∑ g ∈ subgroupFinset H, f g = ∑ g : H, f g := by
  rw [subgroupFinset_eq_univ, Finset.sum_map]
  rfl

/-- The normalized averaging idempotent $\frac{1}{|H|} \sum_{h \in H} h$ in `MonoidAlgebra ℂ G`. -/
noncomputable def subgroupAvgIdempotent (H : Subgroup G) : MonoidAlgebra ℂ G :=
  (1 / (Nat.card H : ℂ)) • ∑ h ∈ subgroupFinset H, MonoidAlgebra.single h (1 : ℂ)

theorem subgroupAvgIdempotent_def (H : Subgroup G) :
    subgroupAvgIdempotent H =
      (1 / (Nat.card H : ℂ)) • ∑ h ∈ subgroupFinset H, MonoidAlgebra.single h (1 : ℂ) :=
  rfl

private lemma coeff_finset_sum {R G ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.cons_induction <;> simp

/-- Coefficient of `subgroupAvgIdempotent H` at an element `g ∈ H`. -/
theorem coeff_subgroupAvgIdempotent_of_mem (H : Subgroup G) {g : G} (hg : g ∈ H) :
    (subgroupAvgIdempotent H).coeff g = 1 / (Nat.card H : ℂ) := by
  classical
  rw [subgroupAvgIdempotent_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_finset_sum,
    smul_eq_mul]
  change (1 / (Nat.card H : ℂ)) *
    ∑ h ∈ subgroupFinset H, (Finsupp.single h (1 : ℂ)) g = 1 / (Nat.card H : ℂ)
  simp_rw [Finsupp.single_apply]
  have hmem : g ∈ subgroupFinset H := (mem_subgroupFinset H).mpr hg
  rw [Finset.sum_eq_single g
    (fun h _ hne => ite_eq_right hne)
    (fun hnot => absurd hmem hnot), ite_eq_left rfl, mul_one]

/-- Coefficient of `subgroupAvgIdempotent H` vanishes off `H`. -/
theorem coeff_subgroupAvgIdempotent_of_not_mem (H : Subgroup G) {g : G} (hg : g ∉ H) :
    (subgroupAvgIdempotent H).coeff g = 0 := by
  classical
  rw [subgroupAvgIdempotent_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_finset_sum,
    smul_eq_mul]
  change (1 / (Nat.card H : ℂ)) *
    ∑ h ∈ subgroupFinset H, (Finsupp.single h (1 : ℂ)) g = 0
  simp_rw [Finsupp.single_apply]
  have hnot : g ∉ subgroupFinset H := fun hm => hg ((mem_subgroupFinset H).mp hm)
  rw [Finset.sum_eq_zero
    (fun h hh => ite_eq_right (fun (heq : h = g) => hnot (heq ▸ hh))), mul_zero]

/-- Star symmetry of the coefficients of `subgroupAvgIdempotent H`. -/
theorem coeff_inv_subgroupAvgIdempotent (H : Subgroup G) (g : G) :
    (subgroupAvgIdempotent H).coeff g⁻¹ = star ((subgroupAvgIdempotent H).coeff g) := by
  classical
  by_cases hg : g ∈ H
  · rw [coeff_subgroupAvgIdempotent_of_mem H (H.inv_mem hg),
      coeff_subgroupAvgIdempotent_of_mem H hg]
    simp
  · have hginv : g⁻¹ ∉ H := fun h => hg (by simpa using H.inv_mem h)
    rw [coeff_subgroupAvgIdempotent_of_not_mem H hginv,
      coeff_subgroupAvgIdempotent_of_not_mem H hg, star_zero]

/-- The subgroup averaging element `subgroupAvgIdempotent H` is idempotent. -/
theorem isIdempotentElem_subgroupAvgIdempotent (H : Subgroup G) :
    IsIdempotentElem (subgroupAvgIdempotent H) := by
  classical
  have hcard_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext g
  change (subgroupAvgIdempotent H * subgroupAvgIdempotent H).coeff g =
    (subgroupAvgIdempotent H).coeff g
  nth_rw 1 [subgroupAvgIdempotent_def, subgroupAvgIdempotent_def]
  rw [smul_mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, coeff_finset_sum]
  change (1 / (Nat.card H : ℂ)) * (1 / (Nat.card H : ℂ)) *
    ∑ x ∈ subgroupFinset H, ∑ y ∈ subgroupFinset H, (Finsupp.single (x * y) (1 : ℂ)) g =
    (subgroupAvgIdempotent H).coeff g
  simp_rw [Finsupp.single_apply]
  by_cases hg : g ∈ H
  · have hinner : ∀ x ∈ subgroupFinset H,
        (∑ y ∈ subgroupFinset H, if x * y = g then (1 : ℂ) else 0) = 1 := by
      intro x hx
      have hxH : x ∈ H := (mem_subgroupFinset H).mp hx
      have hxyH : x⁻¹ * g ∈ subgroupFinset H :=
        (mem_subgroupFinset H).mpr (H.mul_mem (H.inv_mem hxH) hg)
      rw [Finset.sum_eq_single (x⁻¹ * g)
        (fun y _ hne => ite_eq_right (fun hmul => hne (eq_inv_mul_of_mul_eq hmul)))
        (fun hnot => absurd hxyH hnot), ite_eq_left (mul_inv_cancel_left _ _)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_subgroupFinset, nsmul_eq_mul,
      mul_one, coeff_subgroupAvgIdempotent_of_mem H hg]
    field_simp [hcard_ne]
  · have hzero : ∀ x ∈ subgroupFinset H,
        (∑ y ∈ subgroupFinset H, if x * y = g then (1 : ℂ) else 0) = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun y hy => ite_eq_right fun hmul => hg ?_
      rw [← hmul]
      exact H.mul_mem ((mem_subgroupFinset H).mp hx) ((mem_subgroupFinset H).mp hy)
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero,
      coeff_subgroupAvgIdempotent_of_not_mem H hg]

end SubgroupFinset

/-! ### Generalized trace function -/

section GeneralizedTrace

variable {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The operator-valued generalized trace function
$\mathrm{Tr}_{\mathfrak{X}}(A) = \sum_{\sigma \in G} \mathfrak{X}(\sigma)
\sum_{i=1}^m a_{i,\sigma(i)}$ for $A \in \mathbb{C}_{m \times m}$. -/
noncomputable def generalizedTrace (X : Representation ℂ G U)
    (A : Matrix (Fin m) (Fin m) ℂ) : U →ₗ[ℂ] U :=
  ∑ σ ∈ subgroupFinset (⊤ : Subgroup G),
    (∑ i : Fin m, A i ((σ : Equiv.Perm (Fin m)) i)) • X σ

theorem generalizedTrace_def (X : Representation ℂ G U) (A : Matrix (Fin m) (Fin m) ℂ) :
    generalizedTrace X A =
      ∑ σ ∈ subgroupFinset (⊤ : Subgroup G),
        (∑ i : Fin m, A i ((σ : Equiv.Perm (Fin m)) i)) • X σ :=
  rfl

@[simp]
theorem generalizedTrace_apply (X : Representation ℂ G U)
    (A : Matrix (Fin m) (Fin m) ℂ) (u : U) :
    generalizedTrace X A u =
      ∑ σ ∈ subgroupFinset (⊤ : Subgroup G),
        (∑ i : Fin m, A i ((σ : Equiv.Perm (Fin m)) i)) • X σ u := by
  rw [generalizedTrace_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply]

/-- For a unitary representation $\mathfrak{X}$, $\mathrm{Tr}_{\mathfrak{X}}(A^*) =
\mathrm{Tr}_{\mathfrak{X}}(A)^*$. -/
theorem generalizedTrace_conjTranspose [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    (generalizedTrace X A).adjoint = generalizedTrace X Aᴴ := by
  symm
  refine (LinearMap.eq_adjoint_iff (generalizedTrace X Aᴴ) (generalizedTrace X A)).2
    fun u v => ?_
  simp only [generalizedTrace_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Matrix.conjTranspose_apply, star_sum, starRingEnd_apply]
  refine Finset.sum_nbij' (·⁻¹) (·⁻¹) (fun σ _ => by simp) (fun σ _ => by simp)
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) fun σ _ => ?_
  have hinner : ⟪X σ u, v⟫_ℂ = ⟪u, X σ⁻¹ v⟫_ℂ := by
    rw [← hX σ⁻¹ (X σ u) v, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  rw [hinner]
  congr 1
  refine Finset.sum_nbij' (fun i => (σ : Equiv.Perm (Fin m)) i)
    (fun j => (σ⁻¹ : Equiv.Perm (Fin m)) j)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => (σ : Equiv.Perm (Fin m)).symm_apply_apply i)
    (fun j _ => (σ : Equiv.Perm (Fin m)).apply_symm_apply j) fun i _ => ?_
  rw [star_star, Subgroup.coe_inv]
  congr 2
  rw [Equiv.Perm.inv_def]
  exact ((σ : Equiv.Perm (Fin m)).symm_apply_apply i).symm

/-- If $A$ is Hermitian, then $\mathrm{Tr}_{\mathfrak{X}}(A)$ is self-adjoint (Hermitian). -/
theorem isSymmetric_generalizedTrace_of_isHermitian [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    (generalizedTrace X A).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
    generalizedTrace_conjTranspose X hX A, hA.eq]

end GeneralizedTrace

/-! ### Cartesian permutation operator and generalized Cartesian symmetrizer -/

section Symmetrizer

variable {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The Cartesian permutation operator $Q(\sigma)(v_1, \dots, v_m) =
(v_{\sigma^{-1}(1)}, \dots, v_{\sigma^{-1}(m)})$ as a representation of $S_m$ on $\times^m V$. -/
noncomputable def cartesianPerm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : ℕ) : Representation ℂ (Equiv.Perm (Fin m)) (PiLp 2 (fun _ : Fin m => V)) where
  toFun σ :=
    { toFun := fun v => WithLp.toLp 2 (fun i => v (σ⁻¹ i))
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  map_one' := by ext x i; rfl
  map_mul' σ π := by
    ext x i
    change x.ofLp ((σ * π)⁻¹ i) = x.ofLp (π⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
theorem cartesianPerm_apply (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : ℕ) (σ : Equiv.Perm (Fin m)) (v : PiLp 2 (fun _ : Fin m => V)) (i : Fin m) :
    cartesianPerm V m σ v i = v (σ⁻¹ i) :=
  rfl

/-- Each Cartesian permutation operator $Q(\sigma)$ preserves the inner product on $\times^m V$. -/
theorem inner_cartesianPerm_map_map (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : ℕ) (σ : Equiv.Perm (Fin m)) (x y : PiLp 2 (fun _ : Fin m => V)) :
    ⟪cartesianPerm V m σ x, cartesianPerm V m σ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, cartesianPerm_apply]
  exact Finset.sum_nbij' (fun i => σ⁻¹ i) (fun j => σ j)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => σ.apply_symm_apply i) (fun j _ => σ.symm_apply_apply j) fun _ _ => rfl

/-- The tensor product representation $\sigma \mapsto \mathfrak{X}(\sigma) \otimes Q(\sigma)$
of $G$ on $U \otimes \times^m V$. -/
noncomputable def ambientTensorRep (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Representation ℂ G (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  Representation.tprod X ((cartesianPerm V m).comp G.subtype)

@[simp]
theorem ambientTensorRep_apply (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (σ : G) :
    ambientTensorRep X V σ =
      TensorProduct.map (X σ) (cartesianPerm V m (σ : Equiv.Perm (Fin m))) :=
  rfl

/-- Each ambient tensor operator $\mathfrak{X}(\sigma) \otimes Q(\sigma)$ preserves inner products
when $\mathfrak{X}$ is unitary. -/
theorem inner_ambientTensorRep_map_map (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (σ : G) (z w : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :
    ⟪ambientTensorRep X V σ z, ambientTensorRep X V σ w⟫_ℂ = ⟪z, w⟫_ℂ := by
  induction z using TensorProduct.inductionOn with
  | tmul u x =>
    induction w using TensorProduct.inductionOn with
    | tmul v y =>
      simp only [ambientTensorRep_apply, TensorProduct.map_tmul, TensorProduct.inner_tmul,
        hX, inner_cartesianPerm_map_map]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [map_add, inner_add_right] at hw₁ hw₂ ⊢
      rw [hw₁, hw₂]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, inner_add_left] at hz₁ hz₂ ⊢
    rw [hz₁, hz₂]

/-- The generalized Cartesian symmetrizer associated with $G$ and $\mathfrak{X}$,
$C_{\mathfrak{X}} = \frac{1}{|G|} \sum_{\sigma \in G} \mathfrak{X}(\sigma) \otimes Q(\sigma)$. -/
noncomputable def cartesianSymmetrizer (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) →ₗ[ℂ] (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  (1 / (Nat.card G : ℂ)) •
    ∑ σ ∈ subgroupFinset (⊤ : Subgroup G), ambientTensorRep X V σ

theorem cartesianSymmetrizer_def (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    cartesianSymmetrizer X V =
      (1 / (Nat.card G : ℂ)) •
        ∑ σ ∈ subgroupFinset (⊤ : Subgroup G), ambientTensorRep X V σ :=
  rfl

@[simp]
theorem cartesianSymmetrizer_tmul (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u : U) (x : PiLp 2 (fun _ : Fin m => V)) :
    cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x) =
      (1 / (Nat.card G : ℂ)) •
        ∑ σ ∈ subgroupFinset (⊤ : Subgroup G),
          (X σ u) ⊗ₜ[ℂ] (cartesianPerm V m (σ : Equiv.Perm (Fin m)) x) := by
  rw [cartesianSymmetrizer_def, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

/-- Expresses `cartesianSymmetrizer X V` as the group-algebra action of
`subgroupAvgIdempotent ⊤`. -/
theorem cartesianSymmetrizer_eq_asAlgebraHom (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    cartesianSymmetrizer X V =
      (ambientTensorRep X V).asAlgebraHom (subgroupAvgIdempotent (⊤ : Subgroup G)) := by
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [cartesianSymmetrizer_def, subgroupAvgIdempotent_def, map_smul, map_sum, htop]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Representation.asAlgebraHom_single_one (ambientTensorRep X V) σ]

/-- If $\mathfrak{X}$ is a unitary representation of $G$ over $U$, then $C_{\mathfrak{X}}$ is an
orthogonal projection on $U \otimes \times^m V$. -/
theorem isSymmetricProjection_cartesianSymmetrizer (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    (cartesianSymmetrizer X V).IsSymmetricProjection := by
  rw [cartesianSymmetrizer_eq_asAlgebraHom]
  exact (ambientTensorRep X V).isSymmetricProjection_asAlgebraHom
    (inner_ambientTensorRep_map_map X hX V)
    (coeff_inv_subgroupAvgIdempotent (⊤ : Subgroup G))
    (isIdempotentElem_subgroupAvgIdempotent (⊤ : Subgroup G))

/-- The generalized Cartesian symmetrizer $C_{\mathfrak{X}}$ coincides with the orthogonal
projection onto its range $V^{\mathfrak{X}}(G)$. -/
theorem cartesianSymmetrizer_eq_starProjection (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [(LinearMap.range (cartesianSymmetrizer X V)).HasOrthogonalProjection] :
    cartesianSymmetrizer X V =
      ((LinearMap.range (cartesianSymmetrizer X V)).starProjection :
        (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) →ₗ[ℂ]
          (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V))) := by
  obtain ⟨_, heq⟩ :=
    LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
      (isSymmetricProjection_cartesianSymmetrizer X hX V)
  exact heq

/-- The generalized Cartesian symmetry class
$V^{\mathfrak{X}}(G) := C_{\mathfrak{X}}(U \otimes \times^m V)$
over $V$ associated with $G$ and $\mathfrak{X}$. -/
noncomputable def symmClass (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Submodule ℂ (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  LinearMap.range (cartesianSymmetrizer X V)

theorem symmClass_def (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    symmClass X V = LinearMap.range (cartesianSymmetrizer X V) :=
  rfl

@[simp]
theorem mem_symmClass_iff (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {z : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)} :
    z ∈ symmClass X V ↔ ∃ w, cartesianSymmetrizer X V w = z :=
  Iff.rfl

/-- Every vector of the form $C_{\mathfrak{X}}(w)$ belongs to $V^{\mathfrak{X}}(G)$. -/
theorem cartesianSymmetrizer_mem_symmClass (X : Representation ℂ G U) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (w : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :
    cartesianSymmetrizer X V w ∈ symmClass X V :=
  ⟨w, rfl⟩

/-- Elements of $V^{\mathfrak{X}}(G)$ are fixed by $C_{\mathfrak{X}}$. -/
theorem cartesianSymmetrizer_eq_self_of_mem (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {z : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)} (hz : z ∈ symmClass X V) :
    cartesianSymmetrizer X V z = z := by
  obtain ⟨w, rfl⟩ := hz
  have hidem := (isSymmetricProjection_cartesianSymmetrizer X hX V).isIdempotentElem
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun hidem w

/-- Inner product identity $\langle C_{\mathfrak{X}} z, C_{\mathfrak{X}} w \rangle =
\langle C_{\mathfrak{X}} z, w \rangle$ for an orthogonal projection $C_{\mathfrak{X}}$. -/
theorem inner_cartesianSymmetrizer_left (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (z w : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :
    ⟪cartesianSymmetrizer X V z, cartesianSymmetrizer X V w⟫_ℂ =
      ⟪cartesianSymmetrizer X V z, w⟫_ℂ := by
  have hproj := isSymmetricProjection_cartesianSymmetrizer X hX V
  have hidem : cartesianSymmetrizer X V (cartesianSymmetrizer X V w) =
      cartesianSymmetrizer X V w := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun hproj.isIdempotentElem w
  rw [hproj.isSymmetric z (cartesianSymmetrizer X V w), hidem]
  exact (hproj.isSymmetric z w).symm

/-! ### Inner product and equality of generalized Cartesian symmetrized tensors -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For all $u, v \in U$ and $x^\times, y^\times \in \times^m V$,
$$\langle C_{\mathfrak{X}}(u \otimes x^\times), v \otimes y^\times \rangle =
\frac{1}{|G|} \langle \mathrm{Tr}_{\mathfrak{X}}(A) u, v \rangle,$$
where $A = [a_{ij}] \in \mathbb{C}_{m \times m}$ has $(i,j)$-entry $\langle y_j, x_i \rangle$
(the sesquilinear pairing linear in $x_i$ and conjugate-linear in $y_j$). -/
theorem inner_cartesianSymmetrizer_tmul (X : Representation ℂ G U)
    (u v : U) (x y : PiLp 2 (fun _ : Fin m => V)) :
    ⟪cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x), v ⊗ₜ[ℂ] y⟫_ℂ =
      (1 / (Nat.card G : ℂ)) *
        ⟪generalizedTrace X (Matrix.of fun i j => ⟪y j, x i⟫_ℂ) u, v⟫_ℂ := by
  rw [cartesianSymmetrizer_tmul, generalizedTrace_apply]
  simp_rw [Matrix.of_apply]
  rw [inner_smul_left, sum_inner, sum_inner]
  have hconj : starRingEnd ℂ (1 / (Nat.card G : ℂ)) = 1 / (Nat.card G : ℂ) := by simp
  rw [hconj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [TensorProduct.inner_tmul, PiLp.inner_apply, inner_smul_left]
  simp only [map_sum]
  congr 1
  rw [mul_comm]
  congr 1
  refine Finset.sum_nbij' (fun i => (σ⁻¹ : Equiv.Perm (Fin m)) i)
    (fun j => (σ : Equiv.Perm (Fin m)) j)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => (σ : Equiv.Perm (Fin m)).apply_symm_apply i)
    (fun j _ => (σ : Equiv.Perm (Fin m)).symm_apply_apply j) fun i _ => ?_
  rw [cartesianPerm_apply, inner_conj_symm]
  congr 1
  rw [Equiv.Perm.inv_def]
  exact congrArg y ((σ : Equiv.Perm (Fin m)).apply_symm_apply i).symm

/-- Coordinate form of the symmetrizer inner product identity with respect to an orthonormal basis
$\{e_1, \dots, e_n\}$ of $V$: if $x_i = \sum_{j=1}^n a_{ij} e_j$ and $y_i = \sum_{j=1}^n b_{ij}
e_j$, then $\langle C_{\mathfrak{X}}(u \otimes x^\times), v \otimes y^\times \rangle =
\frac{1}{|G|} \langle \mathrm{Tr}_{\mathfrak{X}}(A B^*) u, v \rangle$. -/
theorem inner_cartesianSymmetrizer_tmul_coords {n : ℕ} (X : Representation ℂ G U)
    (e : OrthonormalBasis (Fin n) ℂ V) (u v : U)
    (x y : PiLp 2 (fun _ : Fin m => V)) (A B : Matrix (Fin m) (Fin n) ℂ)
    (hx : ∀ i, x i = ∑ j, A i j • e j) (hy : ∀ i, y i = ∑ j, B i j • e j) :
    ⟪cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x), v ⊗ₜ[ℂ] y⟫_ℂ =
      (1 / (Nat.card G : ℂ)) * ⟪generalizedTrace X (A * Bᴴ) u, v⟫_ℂ := by
  rw [inner_cartesianSymmetrizer_tmul]
  have hmat : (Matrix.of fun i j => ⟪y j, x i⟫_ℂ) = A * Bᴴ := by
    ext i j
    simp only [Matrix.of_apply, hx i, hy j, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
      Matrix.conjTranspose_apply, starRingEnd_apply]
  rw [hmat]

/-- Let $\mathfrak{X}$ be a unitary representation of $G$ over finite-dimensional $U$ and let
$x^\times, y^\times \in \times^m V$ have coordinate matrices $A, B \in \mathbb{C}_{m \times n}$
with respect to an orthonormal basis $\{e_1, \dots, e_n\}$ of $V$. Then
$C_{\mathfrak{X}}(u \otimes x^\times) = C_{\mathfrak{X}}(u \otimes y^\times)$ for all
$u \in U$ if and only if
$\mathrm{Tr}_{\mathfrak{X}}(AA^*) = \mathrm{Tr}_{\mathfrak{X}}(AB^*) =
\mathrm{Tr}_{\mathfrak{X}}(BB^*)$. -/
theorem cartesianSymmetrizer_tmul_eq_iff_generalizedTrace [FiniteDimensional ℂ U] {n : ℕ}
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (x y : PiLp 2 (fun _ : Fin m => V))
    (A B : Matrix (Fin m) (Fin n) ℂ)
    (hx : ∀ i, x i = ∑ j, A i j • e j) (hy : ∀ i, y i = ∑ j, B i j • e j) :
    (∀ u : U, cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x) = cartesianSymmetrizer X V (u ⊗ₜ[ℂ] y)) ↔
      (generalizedTrace X (A * Aᴴ) = generalizedTrace X (A * Bᴴ) ∧
       generalizedTrace X (A * Bᴴ) = generalizedTrace X (B * Bᴴ)) := by
  have hpair : ∀ (z w : PiLp 2 (fun _ : Fin m => V))
      (M N : Matrix (Fin m) (Fin n) ℂ),
      (∀ i, z i = ∑ j, M i j • e j) → (∀ i, w i = ∑ j, N i j • e j) →
      ∀ u v : U,
        ⟪cartesianSymmetrizer X V (u ⊗ₜ[ℂ] z), cartesianSymmetrizer X V (v ⊗ₜ[ℂ] w)⟫_ℂ =
          (1 / (Nat.card G : ℂ)) * ⟪generalizedTrace X (M * Nᴴ) u, v⟫_ℂ := by
    intro z w M N hz hw u v
    rw [inner_cartesianSymmetrizer_left X hX V]
    exact inner_cartesianSymmetrizer_tmul_coords X e u v z w M N hz hw
  have hcard : (1 / (Nat.card G : ℂ)) ≠ 0 := by
    simp [Nat.cast_ne_zero.mpr Nat.card_pos.ne']
  constructor
  · intro heq
    have hAA_AB : generalizedTrace X (A * Aᴴ) = generalizedTrace X (A * Bᴴ) := by
      ext u
      refine ext_inner_right ℂ fun v => ?_
      have h1 := hpair x x A A hx hx u v
      have h2 := hpair x y A B hx hy u v
      rw [← heq v, h1] at h2
      exact mul_left_cancel₀ hcard h2
    have hAB_BB : generalizedTrace X (A * Bᴴ) = generalizedTrace X (B * Bᴴ) := by
      ext u
      refine ext_inner_right ℂ fun v => ?_
      have h1 := hpair x y A B hx hy u v
      have h2 := hpair y y B B hy hy u v
      rw [← heq u, h1] at h2
      exact mul_left_cancel₀ hcard h2
    exact ⟨hAA_AB, hAB_BB⟩
  · rintro ⟨hAA_AB, hAB_BB⟩ u
    have hBA_AA : generalizedTrace X (B * Aᴴ) = generalizedTrace X (A * Aᴴ) := by
      have h1 : (A * Bᴴ)ᴴ = B * Aᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h2 : (A * Aᴴ)ᴴ = A * Aᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← h1, ← generalizedTrace_conjTranspose X hX, ← hAA_AB,
        generalizedTrace_conjTranspose X hX, h2]
    have hnorm :
        ⟪cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x) - cartesianSymmetrizer X V (u ⊗ₜ[ℂ] y),
         cartesianSymmetrizer X V (u ⊗ₜ[ℂ] x) - cartesianSymmetrizer X V (u ⊗ₜ[ℂ] y)⟫_ℂ = 0 := by
      simp only [inner_sub_left, inner_sub_right,
        hpair x x A A hx hx u u, hpair x y A B hx hy u u,
        hpair y x B A hy hx u u, hpair y y B B hy hy u u,
        hAA_AB, hBA_AA, hAB_BB]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)

/-- For $\sigma \in G$, $u \in U$, and $x^\times \in \times^m V$,
$C_{\mathfrak{X}}(u \otimes x_\sigma^\times) =
C_{\mathfrak{X}}(\mathfrak{X}(\sigma)u \otimes x^\times)$,
where $x_\sigma^\times = Q(\sigma^{-1}) x^\times = (x_{\sigma(1)}, \dots, x_{\sigma(m)})$. -/
theorem cartesianSymmetrizer_tmul_cartesianPerm_symm (X : Representation ℂ G U)
    (σ : G) (u : U) (x : PiLp 2 (fun _ : Fin m => V)) :
    cartesianSymmetrizer X V (u ⊗ₜ[ℂ] cartesianPerm V m (σ⁻¹ : G) x) =
      cartesianSymmetrizer X V (X σ u ⊗ₜ[ℂ] x) := by
  simp only [cartesianSymmetrizer_tmul]
  congr 1
  refine Finset.sum_nbij' (fun τ => τ * σ⁻¹) (fun π => π * σ)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun τ _ => by simp) (fun π _ => by simp) fun τ _ => ?_
  have hu : X σ⁻¹ (X σ u) = u := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_apply_eq_comp, hu]

/-- Companion permutation shift identity:
$C_{\mathfrak{X}}(u \otimes Q(\sigma) x^\times) =
C_{\mathfrak{X}}(\mathfrak{X}(\sigma^{-1}) u \otimes x^\times)$. -/
theorem cartesianSymmetrizer_tmul_cartesianPerm (X : Representation ℂ G U)
    (σ : G) (u : U) (x : PiLp 2 (fun _ : Fin m => V)) :
    cartesianSymmetrizer X V (u ⊗ₜ[ℂ] cartesianPerm V m (σ : Equiv.Perm (Fin m)) x) =
      cartesianSymmetrizer X V (X σ⁻¹ u ⊗ₜ[ℂ] x) := by
  simpa using cartesianSymmetrizer_tmul_cartesianPerm_symm X σ⁻¹ u x

/-! ### Stabilizer projections $T_p$ -/

/-- For $p \in \{1, \dots, m\}$, the linear map $T_p : U \to U$ defined by
$T_p = \frac{1}{|G_p|} \sum_{\sigma \in G_p} \mathfrak{X}(\sigma)$, where $G_p$ is the stabilizer
of $p$ in $G$. -/
noncomputable def stabilizerProj (X : Representation ℂ G U) (p : Fin m) : U →ₗ[ℂ] U :=
  (1 / (Nat.card (MulAction.stabilizer G p) : ℂ)) •
    ∑ σ ∈ subgroupFinset (MulAction.stabilizer G p), X σ

theorem stabilizerProj_def (X : Representation ℂ G U) (p : Fin m) :
    stabilizerProj X p =
      (1 / (Nat.card (MulAction.stabilizer G p) : ℂ)) •
        ∑ σ ∈ subgroupFinset (MulAction.stabilizer G p), X σ :=
  rfl

@[simp]
theorem stabilizerProj_apply (X : Representation ℂ G U) (p : Fin m) (u : U) :
    stabilizerProj X p u =
      (1 / (Nat.card (MulAction.stabilizer G p) : ℂ)) •
        ∑ σ ∈ subgroupFinset (MulAction.stabilizer G p), X σ u := by
  rw [stabilizerProj_def, LinearMap.smul_apply, LinearMap.sum_apply]

/-- Expresses `stabilizerProj X p` as the group-algebra action of
`subgroupAvgIdempotent (MulAction.stabilizer G p)`. -/
theorem stabilizerProj_eq_asAlgebraHom (X : Representation ℂ G U) (p : Fin m) :
    stabilizerProj X p =
      X.asAlgebraHom (subgroupAvgIdempotent (MulAction.stabilizer G p)) := by
  rw [stabilizerProj_def, subgroupAvgIdempotent_def, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Representation.asAlgebraHom_single_one X σ]

/-- The stabilizer averaging operator $T_p$ is an orthogonal projection on $U$. -/
theorem isSymmetricProjection_stabilizerProj (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (p : Fin m) :
    (stabilizerProj X p).IsSymmetricProjection := by
  rw [stabilizerProj_eq_asAlgebraHom]
  exact X.isSymmetricProjection_asAlgebraHom hX
    (coeff_inv_subgroupAvgIdempotent (MulAction.stabilizer G p))
    (isIdempotentElem_subgroupAvgIdempotent (MulAction.stabilizer G p))

/-- Idempotence $T_p \circ T_p = T_p$ of the stabilizer projection $T_p$. -/
theorem stabilizerProj_idem (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (p : Fin m) :
    stabilizerProj X p ∘ₗ stabilizerProj X p = stabilizerProj X p :=
  (isSymmetricProjection_stabilizerProj X hX p).isIdempotentElem.eq

/-- Self-adjointness (symmetry) of the stabilizer projection $T_p$. -/
theorem stabilizerProj_isSymmetric (X : Representation ℂ G U)
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (p : Fin m) :
    (stabilizerProj X p).IsSymmetric :=
  (isSymmetricProjection_stabilizerProj X hX p).isSymmetric

/-- Rank formula $\mathrm{rank}\, T_p = \frac{1}{|G_p|} \sum_{\sigma \in G_p} \chi(\sigma)$,
where $\chi(\sigma) = \mathrm{tr}(\mathfrak{X}(\sigma))$ is the character of $\mathfrak{X}$. -/
theorem finrank_range_stabilizerProj_eq [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (p : Fin m) :
    (Module.finrank ℂ (LinearMap.range (stabilizerProj X p)) : ℂ) =
      (1 / (Nat.card (MulAction.stabilizer G p) : ℂ)) *
        ∑ σ ∈ subgroupFinset (MulAction.stabilizer G p), LinearMap.trace ℂ U (X σ) := by
  have hproj :=
    (LinearMap.isProj_range_iff_isIdempotentElem (stabilizerProj X p)).mpr
      (isSymmetricProjection_stabilizerProj X hX p).isIdempotentElem
  rw [← hproj.trace, stabilizerProj_def, map_smul, map_sum, smul_eq_mul]

end Symmetrizer

end Papers.arxiv_2304_11917
