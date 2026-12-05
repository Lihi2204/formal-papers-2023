module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite-Field Point Counting and Prime-Modulus Order Isomorphism

Formalization of Theorem 5.1 and the prime-modulus order
isomorphism for integer hyperplane arrangements in Lemma 5.2 of Hang Cai,
Houshan Fu, and Suijie Wang, *"One-element Extensions of Hyperplane Arrangements"*
(`arXiv:2308.09885`):

- **Theorem 5.1**:
  - `charPolyAffine_eval_card_eq_card_complement_of_finite` and
    `charPolyExt_eval_card_eq_card_complement`: over any finite field `F`, evaluating
    `charPolyExt A` at `Fintype.card F` counts `arrComplement A`.
  - `charPolyAffine_eq_of_orderIso` and `charPolyExt_eq_of_orderIso`:
    order-isomorphic affine intersection posets in the same ambient dimension have identical
    characteristic polynomials.
- **Rational arrangements, base change, and prime reduction**:
  - `intHypArr`, `IsRationalArr`, `modPrimeArr`, `mapRingHomArr`,
    `affineFlatOrderIso_mapRingHomArr`, `exists_nat_bound_rank_map_intCast_eq`, and
    `exists_nat_bound_affineFlatOrderIso_modPrime`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module Polynomial

/-! ### 1. Theorem 5.1: Finite-field point count & order-isomorphism invariance -/

section Theorem51

/-- The vector span of the entire ambient module equals `⊤`. -/
lemma vectorSpan_univ_eq_top (F W : Type*) [Field F] [AddCommGroup W] [Module F W] :
    vectorSpan F (Set.univ : Set W) = ⊤ :=
  top_unique fun w _ ↦ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan F (Set.mem_univ w) (Set.mem_univ (0 : W))

private lemma affineFlatDim_bot (F V ι : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] (A : ι → (V →ₗ[F] F) × F) :
    affineFlatDim (⊥ : AffineFlat A) = finrank F V := by
  rw [affineFlatDim_def, AffineFlat.set_bot, vectorSpan_univ_eq_top, finrank_top]

private lemma affineFlatDim_mono {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Fintype ι] {A : ι → (V →ₗ[F] F) × F}
    {X Y : AffineFlat A} (h : X ≤ Y) :
    affineFlatDim Y ≤ affineFlatDim X := by
  rw [affineFlatDim_def, affineFlatDim_def]
  exact Submodule.finrank_mono (vectorSpan_mono F (AffineFlat.le_iff.mp h))

/-- The finrank of the direction subspace `dirSubspace X` equals `affineFlatDim X`. -/
lemma finrank_dirSubspace_eq_dim {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A) :
    finrank F ↥(dirSubspace X) = affineFlatDim X := by
  classical
  have hbot_eq : (affineFlatRestrictOrderIso A X (⊥ : AffineFlat (arrRestrict A X))).1 = X := by
    apply AffineFlat.ext
    rw [set_affineFlatRestrictOrderIso, AffineFlat.set_bot]
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, mem_affineFlat_set_iff_add_dirSubspace]
  have hdim := affineFlatDim_affineFlatRestrictOrderIso A X (⊥ : AffineFlat (arrRestrict A X))
  rw [hbot_eq, affineFlatDim_bot] at hdim
  exact hdim.symm

private lemma mu_congr_orderIso {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b; simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding,
          OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]; congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

/-- An order isomorphism between affine flat posets preserves the Möbius function. -/
lemma affineMobius_congr_orderIso {F₁ V₁ ι₁ F₂ V₂ ι₂ : Type*}
    [Field F₁] [AddCommGroup V₁] [Module F₁ V₁] [Fintype ι₁]
    [Field F₂] [AddCommGroup V₂] [Module F₂ V₂] [Fintype ι₂]
    {A : ι₁ → (V₁ →ₗ[F₁] F₁) × F₁} {B : ι₂ → (V₂ →ₗ[F₂] F₂) × F₂}
    (e : AffineFlat A ≃o AffineFlat B) (X Y : AffineFlat A) :
    affineMobius B (e X) (e Y) = affineMobius A X Y := by
  classical
  rw [affineMobius_def, affineMobius_def]
  exact mu_congr_orderIso e X Y

private lemma sum_affineMobius_Icc {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] (A : ι → (V →ₗ[F] F) × F) (X Y : AffineFlat A) [Decidable (X = Y)] :
    ∑ Z ∈ Finset.Icc X Y, affineMobius A X Z = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · classical
    simp only [affineMobius_def]
    rw [IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ), ite_eq_right h]

/-- **Theorem 5.1 (i) (`charPolyAffine` on finite-dimensional spaces)**: over a finite field `F`,
when no hyperplane is `(0, 0)`, evaluating `charPolyAffine A` at `Fintype.card F` counts
`arrComplement A`. -/
theorem charPolyAffine_eval_card_eq_card_complement_of_finite {F V ι : Type*}
    [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Module.Finite F V] [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (hA : ∀ i : ι, A i ≠ 0) :
    (charPolyAffine A).eval (Fintype.card F : ℤ) = (Nat.card (arrComplement A) : ℤ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  rw [charPolyAffine_def]
  have hcard_flat : ∀ X : AffineFlat A,
      ((Fintype.card F : ℤ) ^ affineFlatDim X) = (Nat.card X.set : ℤ) := by
    intro X
    have hequiv : ↥(dirSubspace X) ≃ X.set :=
      { toFun := fun v ↦ ⟨basePoint X + v.1,
          (mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v, rfl⟩⟩
        invFun := fun x ↦ ⟨x.1 - basePoint X, by
          obtain ⟨v, hv⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp x.2
          rw [sub_eq_of_eq_add' hv.symm]; exact v.2⟩
        left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left _ _)
        right_inv := fun x ↦ Subtype.ext (add_sub_cancel _ _) }
    rw [← Nat.card_congr hequiv, Module.natCard_eq_pow_finrank (K := F),
      Fintype.card_eq_nat_card, finrank_dirSubspace_eq_dim]
    norm_cast
  have hsplit : ∀ X : AffineFlat A,
      (Nat.card X.set : ℤ) =
        ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y),
          (Nat.card (arrStratum A Y) : ℤ) := by
    intro X
    let U := Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y)
    have hsig : (Σ Y : U, arrStratum A Y.1) ≃ X.set :=
      { toFun := fun p ↦ ⟨p.2.1, (le_stratumFlat_iff A p.2.1 X).mp (by
          have hst := (mem_arrStratum_iff_stratumFlat_eq A p.2.1 p.1.1).mp p.2.2
          rw [hst]; exact (Finset.mem_filter.mp p.1.2).2)⟩
        invFun := fun x ↦ ⟨⟨stratumFlat A x.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (le_stratumFlat_iff A x.1 X).mpr x.2⟩⟩,
          ⟨x.1, mem_arrStratum_self A x.1⟩⟩
        left_inv := fun ⟨⟨Y, hY⟩, ⟨x, hx⟩⟩ ↦ by
          have hst : stratumFlat A x = Y := (mem_arrStratum_iff_stratumFlat_eq A x Y).mp hx
          subst hst; rfl
        right_inv := fun _ ↦ rfl }
    have : ∀ Y : U, Finite (arrStratum A Y.1) := fun _ ↦ Subtype.finite
    have hnat : Nat.card X.set = ∑ Y ∈ U, Nat.card (arrStratum A Y) := by
      rw [← Nat.card_congr hsig, Nat.card_sigma, ← Finset.sum_coe_sort U]
    exact_mod_cast hnat
  have heval :
      (∑ X : AffineFlat A, Polynomial.C (affineMobius A ⊥ X) *
        Polynomial.X ^ affineFlatDim X).eval (Fintype.card F : ℤ) =
        ∑ X : AffineFlat A, affineMobius A ⊥ X * (Nat.card X.set : ℤ) := by
    rw [show Polynomial.eval (Fintype.card F : ℤ) _ =
      Polynomial.eval₂ (RingHom.id ℤ) (Fintype.card F : ℤ) _ from rfl,
      Polynomial.eval₂_finsetSum]
    exact Finset.sum_congr rfl fun X _ ↦ by simp [hcard_flat X]
  rw [heval]; simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := (Finset.univ : Finset (AffineFlat A)))
    (s' := fun Y ↦ Finset.Icc ⊥ Y) fun X Y ↦ by simp [Finset.mem_filter]]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single (⊥ : AffineFlat A)]
  · rw [sum_affineMobius_Icc, ite_eq_left rfl, one_mul]
    have hbot : arrStratum A ⊥ = arrComplement A := by
      ext x; simp only [mem_arrStratum_iff, AffineFlat.set_bot, Set.mem_univ, true_and,
        mem_arrComplement_iff]
      refine forall_congr' fun i ↦ ?_
      refine ⟨fun h hxi ↦ h (fun hsub ↦ ?_) hxi, fun h _ ↦ h⟩
      apply hA i; refine Prod.ext ?_ ?_
      · ext v
        have hv := mem_affineHyperplaneSet_iff.mp (hsub (Set.mem_univ v))
        have h0 := mem_affineHyperplaneSet_iff.mp (hsub (Set.mem_univ (0 : V)))
        simp at h0; simp [hv, h0]
      · have h0 := mem_affineHyperplaneSet_iff.mp (hsub (Set.mem_univ (0 : V)))
        simp at h0; exact h0.symm
    rw [hbot]
  · intro Y _ hY; rw [sum_affineMobius_Icc, ite_eq_right hY.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Theorem 5.1 (i)**: over a finite field `F`, evaluating
`charPolyExt A` at `Fintype.card F` equals the cardinality of `arrComplement A`. -/
theorem charPolyExt_eval_card_eq_card_complement {F V ι : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) :
    (charPolyExt A).eval (Fintype.card F : ℤ) = (Nat.card (arrComplement A) : ℤ) := by
  by_cases hA_amb : hasAmbientHyperplane A
  · rw [charPolyExt_of_hasAmbientHyperplane hA_amb, Polynomial.eval_zero]
    obtain ⟨i₀, hi₀⟩ := (hasAmbientHyperplane_def A).mp hA_amb
    have hemp : IsEmpty (arrComplement A) := ⟨fun x ↦
      mem_arrComplement_iff.mp x.2 i₀ (by rw [mem_affineHyperplaneSet_iff, hi₀]; simp)⟩
    have : Finite V := Module.finite_of_finite F
    have : Fintype (arrComplement A) := Fintype.ofFinite _
    simp [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [charPolyExt_of_not_hasAmbientHyperplane hA_amb]
    exact charPolyAffine_eval_card_eq_card_complement_of_finite A fun i hi ↦
      hA_amb ((hasAmbientHyperplane_def A).mpr ⟨i, hi⟩)

/-- Stratum point count via restriction:
`(charPolyAffine (arrRestrict A X)).eval q = #M(A / X)`. -/
theorem charPolyAffine_arrRestrict_eval_card {F V ι : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [Fintype ι]
    (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}] :
    (charPolyAffine (arrRestrict A X)).eval (Fintype.card F : ℤ) =
      (Nat.card (arrStratum A X) : ℤ) := by
  have hne : ∀ k : {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}, arrRestrict A X k ≠ 0 := by
    intro k hk; apply k.2; intro x hxX
    obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hxX
    rw [← mem_affineHyperplaneSet_arrRestrict, hk]; simp
  rw [charPolyAffine_eval_card_eq_card_complement_of_finite _ hne,
    Nat.card_congr (arrStratumEquivComplementRestrict A X)]

private lemma exists_lt_le_affineFlatDim_sub_one {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [Fintype ι] {A : ι → (V →ₗ[F] F) × F}
    {X Y : AffineFlat A} (hXY : X < Y) :
    ∃ Z : AffineFlat A, X < Z ∧ Z ≤ Y ∧ affineFlatDim Z + 1 = affineFlatDim X := by
  classical
  obtain ⟨⟨y₀, hy₀⟩, S, hS, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
  obtain ⟨_, SX, hSX_ne, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  have hy₀X : y₀ ∈ X.set := (AffineFlat.le_iff.mp hXY.le) hy₀
  have hnotall : ∃ i ∈ S, ¬ vectorSpan F X.set ≤ LinearMap.ker (A i).1 := by
    by_contra hall; push Not at hall
    have hdir : vectorSpan F X.set ≤ vectorSpan F Y.set := by
      have hYset : Y.set = OrderDual.ofDual Y.1 := rfl
      rw [hYset, vectorSpan_affineFlat_eq_iInf_ker ⟨y₀, hy₀⟩ hSY]
      exact le_iInf₂ fun i hi ↦ hall i hi
    apply hXY.ne; apply AffineFlat.ext; ext x
    refine ⟨fun hxX ↦ ?_, fun hxY ↦ (AffineFlat.le_iff.mp hXY.le) hxY⟩
    have hvY := hdir (vsub_mem_vectorSpan F hxX hy₀X)
    have hYset : Y.set = OrderDual.ofDual Y.1 := rfl
    rw [hYset, vectorSpan_affineFlat_eq_iInf_ker ⟨y₀, hy₀⟩ hSY] at hvY
    change x ∈ OrderDual.ofDual Y.1; rw [← hSY]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    have hker : (A i).1 (x - y₀) = 0 := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hvY i) hi)
    have hy₀i : (A i).1 y₀ = (A i).2 :=
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hSY.symm ▸ hy₀) i hi)
    rw [mem_affineHyperplaneSet_iff]; rw [map_sub, sub_eq_zero] at hker; exact hker.trans hy₀i
  obtain ⟨i₀, hi₀S, hi₀not⟩ := hnotall
  have hy₀i₀ : y₀ ∈ affineHyperplaneSet (A i₀) := by
    rw [← hSY] at hy₀; exact Set.mem_iInter₂.mp hy₀ i₀ hi₀S
  let Z : AffineFlat A := ⟨OrderDual.toDual (⋂ j ∈ insert i₀ SX, affineHyperplaneSet (A j)),
    mem_affineFlatFinset_iff.mpr ⟨⟨y₀, Set.mem_iInter₂.mpr fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with hji | hjX
      · exact hji ▸ hy₀i₀
      · have hy₀X' : y₀ ∈ OrderDual.ofDual X.1 := hy₀X
        rw [← hSX] at hy₀X'; exact Set.mem_iInter₂.mp hy₀X' j hjX⟩,
      insert i₀ SX, fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ hS i₀ hi₀S) (hSX_ne j), rfl⟩⟩
  have hZset : Z.set = X.set ∩ affineHyperplaneSet (A i₀) := by
    change (⋂ j ∈ insert i₀ SX, affineHyperplaneSet (A j)) =
      OrderDual.ofDual X.1 ∩ affineHyperplaneSet (A i₀)
    rw [← hSX]; ext x; simp [and_comm]
  have hXZ : X ≤ Z := by rw [AffineFlat.le_iff, hZset]; exact Set.inter_subset_left
  have hZY : Z ≤ Y := by
    rw [AffineFlat.le_iff, hZset]
    exact Set.subset_inter (AffineFlat.le_iff.mp hXY.le) fun y hy ↦ by
      have hy' : y ∈ OrderDual.ofDual Y.1 := hy
      rw [← hSY] at hy'; exact Set.mem_iInter₂.mp hy' i₀ hi₀S
  have hZdir : vectorSpan F Z.set = vectorSpan F X.set ⊓ LinearMap.ker (A i₀).1 := by
    rw [vectorSpan_affineFlat_eq_iInf_ker Z.set_nonempty (rfl : Z.set = Z.set),
      vectorSpan_affineFlat_eq_iInf_ker X.set_nonempty hSX]
    ext v; simp [and_comm]
  let φ : ↥(vectorSpan F X.set) →ₗ[F] F := (A i₀).1.comp (vectorSpan F X.set).subtype
  have hrange : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']; intro c
    have hex : ∃ v ∈ vectorSpan F X.set, (A i₀).1 v ≠ 0 := by
      by_contra h0; push Not at h0; exact hi₀not fun v hv ↦ LinearMap.mem_ker.mpr (h0 v hv)
    obtain ⟨v, hv, hv0⟩ := hex
    exact ⟨(c * ((A i₀).1 v)⁻¹) • ⟨v, hv⟩, by simp [φ, mul_assoc, inv_mul_cancel₀ hv0]⟩
  let eker : ↥(LinearMap.ker φ) ≃ₗ[F] ↥(vectorSpan F Z.set) :=
    { toFun := fun v ↦ ⟨v.1.1, by rw [hZdir]; exact ⟨v.1.2, v.2⟩⟩
      invFun := fun v ↦
        have hv' : v.1 ∈ vectorSpan F X.set ⊓ LinearMap.ker (A i₀).1 := by
          rw [← hZdir]; exact v.2
        ⟨⟨v.1, hv'.1⟩, hv'.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdim : affineFlatDim Z + 1 = affineFlatDim X := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, eker.finrank_eq] at hrn
    rw [affineFlatDim_def, affineFlatDim_def]; omega
  exact ⟨Z, lt_of_le_of_ne hXZ fun heq ↦ by rw [heq] at hdim; omega, hZY, hdim⟩

private lemma covBy_affineFlat_iff {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [Fintype ι] {A : ι → (V →ₗ[F] F) × F}
    {X Y : AffineFlat A} :
    X ⋖ Y ↔ X < Y ∧ affineFlatDim Y + 1 = affineFlatDim X := by
  refine ⟨fun h ↦ ?_, fun ⟨hXY, hdim⟩ ↦ ⟨hXY, fun Z hXZ hZY ↦ ?_⟩⟩
  · obtain ⟨Z, hXZ, hZY, hdim⟩ := exists_lt_le_affineFlatDim_sub_one h.1
    have hZeq : Z = Y := le_antisymm hZY
      (by by_contra hnot; exact h.2 hXZ (lt_of_le_of_ne hZY fun heq ↦ hnot (heq ▸ le_rfl)))
    subst hZeq; exact ⟨h.1, hdim⟩
  · obtain ⟨W₁, _, hW₁Z, h1⟩ := exists_lt_le_affineFlatDim_sub_one hXZ
    obtain ⟨W₂, _, hW₂Y, h2⟩ := exists_lt_le_affineFlatDim_sub_one hZY
    have := affineFlatDim_mono hW₁Z; have := affineFlatDim_mono hW₂Y; omega

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {x y : α} : e x ⋖ e y ↔ x ⋖ y :=
  ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.1, fun z hxz hzy ↦ h.2 (e.lt_iff_lt.mpr hxz) (e.lt_iff_lt.mpr hzy)⟩,
   fun h ↦ ⟨e.lt_iff_lt.mpr h.1, fun w hxw hwy ↦
    h.2 (e.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hxw))
      (e.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hwy))⟩⟩

/-- Any order isomorphism between affine intersection posets in spaces of equal dimension
preserves `affineFlatDim`. -/
theorem affineFlatDim_orderIso_eq {F₁ V₁ ι₁ F₂ V₂ ι₂ : Type*}
    [Field F₁] [AddCommGroup V₁] [Module F₁ V₁] [Module.Finite F₁ V₁] [Fintype ι₁]
    [Field F₂] [AddCommGroup V₂] [Module F₂ V₂] [Module.Finite F₂ V₂] [Fintype ι₂]
    {A : ι₁ → (V₁ →ₗ[F₁] F₁) × F₁} {B : ι₂ → (V₂ →ₗ[F₂] F₂) × F₂}
    (hdim : finrank F₁ V₁ = finrank F₂ V₂)
    (e : AffineFlat A ≃o AffineFlat B) (X : AffineFlat A) :
    affineFlatDim (e X) = affineFlatDim X := by
  have hbot : affineFlatDim (⊥ : AffineFlat A) = affineFlatDim (⊥ : AffineFlat B) := by
    rw [affineFlatDim_bot, affineFlatDim_bot, hdim]
  suffices hdiff : ∀ Y : AffineFlat A, Y ≤ X →
      affineFlatDim (e Y) - affineFlatDim (e X) = affineFlatDim Y - affineFlatDim X by
    have h0 := hdiff ⊥ bot_le; rw [map_bot e, ← hbot] at h0
    have := affineFlatDim_mono (bot_le : (⊥ : AffineFlat A) ≤ X)
    have hle2 := affineFlatDim_mono (bot_le : (⊥ : AffineFlat B) ≤ e X)
    rw [← hbot] at hle2; omega
  intro Y hYX
  induction hm : affineFlatDim Y - affineFlatDim X using Nat.strong_induction_on
    generalizing Y with
  | _ m ihm =>
    by_cases hYXeq : Y = X
    · subst hYXeq; rw [← hm]; simp
    · obtain ⟨W, hYW, hWX, hWdim⟩ :=
        exists_lt_le_affineFlatDim_sub_one (lt_of_le_of_ne hYX hYXeq)
      have heWdim := (covBy_affineFlat_iff.mp
        ((orderIso_covBy_iff e).mpr (covBy_affineFlat_iff.mpr ⟨hYW, hWdim⟩))).2
      have := affineFlatDim_mono hWX
      have := affineFlatDim_mono (e.map_rel_iff.mpr hWX)
      have hsub := ihm (affineFlatDim W - affineFlatDim X) (by omega) W hWX rfl
      omega

/-- **Theorem 5.1 (ii)** (`charPolyAffine` form): an order isomorphism between affine
intersection posets in spaces of equal dimension preserves `charPolyAffine`. -/
theorem charPolyAffine_eq_of_orderIso {F₁ ι₁ F₂ ι₂ : Type*}
    [Field F₁] [Fintype ι₁] [Field F₂] [Fintype ι₂] {d : ℕ}
    {A : ι₁ → ((Fin d → F₁) →ₗ[F₁] F₁) × F₁} {B : ι₂ → ((Fin d → F₂) →ₗ[F₂] F₂) × F₂}
    (e : AffineFlat A ≃o AffineFlat B) :
    charPolyAffine A = charPolyAffine B := by
  rw [charPolyAffine_def, charPolyAffine_def]
  refine Fintype.sum_equiv e.toEquiv
    (fun X : AffineFlat A ↦ Polynomial.C (affineMobius A ⊥ X) * Polynomial.X ^ affineFlatDim X)
    (fun Y : AffineFlat B ↦ Polynomial.C (affineMobius B ⊥ Y) * Polynomial.X ^ affineFlatDim Y)
    fun X ↦ ?_
  have hbot : e ⊥ = ⊥ := map_bot e
  have hmu := affineMobius_congr_orderIso e ⊥ X
  rw [hbot] at hmu
  have hdim := affineFlatDim_orderIso_eq
    (by simp : finrank F₁ (Fin d → F₁) = finrank F₂ (Fin d → F₂)) e X
  dsimp only [OrderIso.coe_toEquiv]
  rw [hmu, hdim]

/-- **Theorem 5.1 (ii)** (`charPolyExt` form): when no hyperplane in `A` or `B` is `(0, 0)`,
an order isomorphism `AffineFlat A ≃o AffineFlat B` implies `charPolyExt A = charPolyExt B`. -/
theorem charPolyExt_eq_of_orderIso {F₁ ι₁ F₂ ι₂ : Type*}
    [Field F₁] [Fintype ι₁] [Field F₂] [Fintype ι₂] {d : ℕ}
    {A : ι₁ → ((Fin d → F₁) →ₗ[F₁] F₁) × F₁} {B : ι₂ → ((Fin d → F₂) →ₗ[F₂] F₂) × F₂}
    (hA : ∀ i, A i ≠ 0) (hB : ∀ j, B j ≠ 0)
    (e : AffineFlat A ≃o AffineFlat B) :
    charPolyExt A = charPolyExt B := by
  rw [charPolyExt_of_not_hasAmbientHyperplane
      (fun h ↦ let ⟨i, hi⟩ := (hasAmbientHyperplane_def A).mp h; hA i hi),
    charPolyExt_of_not_hasAmbientHyperplane
      (fun h ↦ let ⟨j, hj⟩ := (hasAmbientHyperplane_def B).mp h; hB j hj)]
  exact charPolyAffine_eq_of_orderIso e

end Theorem51

/-! ### 2. Rational arrangements, base change, and prime reduction -/

section RationalAndPrimeReduction

/-- Realize an integer hyperplane family `B : ι → (Fin d → ℤ) × ℤ` over a field `R`. -/
@[expose] def intHypArr (R : Type*) [Field R] {ι : Type*} {d : ℕ} (B : ι → (Fin d → ℤ) × ℤ) :
    ι → ((Fin d → R) →ₗ[R] R) × R :=
  fun i ↦ hypPair (fun j ↦ ((B i).1 j : R)) ((B i).2 : R)

lemma intHypArr_apply (R : Type*) [Field R] {ι : Type*} {d : ℕ}
    (B : ι → (Fin d → ℤ) × ℤ) (i : ι) :
    intHypArr R B i = hypPair (fun j ↦ ((B i).1 j : R)) ((B i).2 : R) := rfl

lemma normalVec_apply_eq {F : Type*} [Field F] {ι : Type*} {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) (i : ι) (j : Fin d) :
    normalVec A i j = (A i).1 (Pi.single j 1) := by
  have h1 := LinearMap.congr_fun (dotForm_normalVec A i) (Pi.single j 1)
  rw [dotForm_apply] at h1
  simpa [Pi.single_apply] using h1

lemma normalVec_intHypArr (R : Type*) [Field R] {ι : Type*} {d : ℕ}
    (B : ι → (Fin d → ℤ) × ℤ) (i : ι) (j : Fin d) :
    normalVec (intHypArr R B) i j = ((B i).1 j : R) := by
  rw [normalVec_apply_eq, intHypArr_apply, hypPair_def]
  simp [dotForm_apply, Pi.single_apply]

/-- A real coordinate hyperplane arrangement is rational if it is cut out by integer
hyperplanes `(α_i, a_i) ∈ ℤ^d × ℤ`. -/
@[expose] def IsRationalArr {ι : Type*} {d : ℕ} (A : ι → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  ∃ B : ι → (Fin d → ℤ) × ℤ, A = intHypArr ℝ B

/-- Reduction modulo a prime `p` of an integer hyperplane family `B : ι → (Fin d → ℤ) × ℤ`. -/
@[expose] def modPrimeArr {ι : Type*} {d : ℕ} (B : ι → (Fin d → ℤ) × ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] :
    ι → ((Fin d → ZMod p) →ₗ[ZMod p] ZMod p) × ZMod p :=
  intHypArr (ZMod p) B

lemma modPrimeArr_apply {ι : Type*} {d : ℕ} (B : ι → (Fin d → ℤ) × ℤ) (p : ℕ)
    [Fact (Nat.Prime p)] (i : ι) :
    modPrimeArr B p i = hypPair (fun j ↦ ((B i).1 j : ZMod p)) ((B i).2 : ZMod p) := rfl

/-- Base-change of a coordinate hyperplane arrangement along a ring homomorphism `φ : F →+* E`. -/
@[expose] def mapRingHomArr {F E : Type*} [Field F] [Field E] (φ : F →+* E) {ι : Type*} {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) : ι → ((Fin d → E) →ₗ[E] E) × E :=
  fun i ↦ hypPair (fun j ↦ φ (normalVec A i j)) (φ (A i).2)

lemma mapRingHomArr_apply {F E : Type*} [Field F] [Field E] (φ : F →+* E) {ι : Type*} {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) (i : ι) :
    mapRingHomArr φ A i = hypPair (fun j ↦ φ (normalVec A i j)) (φ (A i).2) := rfl

lemma normalVec_mapRingHomArr {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {ι : Type*} {d : ℕ} (A : ι → ((Fin d → F) →ₗ[F] F) × F) (i : ι) (j : Fin d) :
    normalVec (mapRingHomArr φ A) i j = φ (normalVec A i j) := by
  rw [normalVec_apply_eq]
  dsimp only [mapRingHomArr]
  rw [hypPair_def]
  simp [dotForm_apply, Pi.single_apply]

lemma mapRingHomArr_intHypArr {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {ι : Type*} {d : ℕ} (B : ι → (Fin d → ℤ) × ℤ) :
    mapRingHomArr φ (intHypArr F B) = intHypArr E B := by
  ext i : 1
  dsimp only [mapRingHomArr]
  rw [intHypArr_apply]
  congr 1
  · ext j; simp [normalVec_intHypArr]
  · rw [hypPair_def]; simp

private lemma exists_linearIndependent_subfamily {K m W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [Module.Finite K W] (v : m → W) {k : ℕ}
    (hk : k ≤ finrank K (Submodule.span K (Set.range v))) :
    ∃ r : Fin k → m, LinearIndependent K (fun i : Fin k ↦ v (r i)) := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (Nat.le_of_succ_le hk)
    have hnot : ∃ i : m, v i ∉ Submodule.span K (Set.range (fun t : Fin k ↦ v (r t))) := by
      by_contra hall
      push Not at hall
      have hsp : Submodule.span K (Set.range v) ≤
          Submodule.span K (Set.range (fun t : Fin k ↦ v (r t))) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
      have hfin := Submodule.finrank_mono hsp
      rw [finrank_span_eq_card hr, Fintype.card_fin] at hfin
      omega
    obtain ⟨i₀, hi₀⟩ := hnot
    refine ⟨Fin.snoc r i₀, ?_⟩
    have hsnoc : (fun t : Fin (k + 1) ↦ v ((Fin.snoc r i₀ : Fin (k + 1) → m) t)) =
        Fin.snoc (fun t : Fin k ↦ v (r t)) (v i₀) := by
      ext t; refine Fin.lastCases ?_ ?_ t <;> simp
    rw [hsnoc]
    exact hr.finSnoc hi₀

private lemma le_matrix_rank_iff_exists_det_ne_zero {K m n : Type*} [Field K]
    [Finite m] [Fintype n] (M : Matrix m n K) (k : ℕ) :
    k ≤ M.rank ↔ ∃ (r : Fin k → m) (c : Fin k → n), (M.submatrix r c).det ≠ 0 := by
  refine ⟨fun hk ↦ ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_row] at hk
    obtain ⟨r, hr⟩ := exists_linearIndependent_subfamily M.row hk
    let N : Matrix (Fin k) n K := M.submatrix r id
    have hNrow : N.row = fun t : Fin k ↦ M.row (r t) := by
      ext t j; rfl
    have hNrank : k ≤ N.rank := by
      rw [Matrix.rank_eq_finrank_span_row, hNrow, finrank_span_eq_card hr, Fintype.card_fin]
    rw [Matrix.rank_eq_finrank_span_cols] at hNrank
    obtain ⟨c, hc⟩ := exists_linearIndependent_subfamily N.col hNrank
    have hcol : (M.submatrix r c).col = fun j : Fin k ↦ N.col (c j) := rfl
    have hu : IsUnit (M.submatrix r c) := Matrix.linearIndependent_col_iff_isUnit.mp (hcol ▸ hc)
    exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩
  · rintro ⟨r, c, hdet⟩
    calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = (M.submatrix r c).rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M r c

/-- Mapping matrix entries along a field homomorphism `φ : F →+* E` preserves matrix rank. -/
lemma matrix_rank_map_ringHom {F E m n : Type*} [Field F] [Field E]
    [Finite m] [Fintype n] (φ : F →+* E) (M : Matrix m n F) :
    (M.map φ).rank = M.rank := by
  apply le_antisymm
  · obtain ⟨r, c, hdet⟩ :=
      (le_matrix_rank_iff_exists_det_ne_zero (M.map φ) (M.map φ).rank).mp le_rfl
    have hdet' : φ ((M.submatrix r c).det) ≠ 0 := by
      change (RingHom.mapMatrix φ (M.submatrix r c)).det ≠ 0 at hdet
      rw [← RingHom.map_det] at hdet
      exact hdet
    exact (le_matrix_rank_iff_exists_det_ne_zero M _).mpr ⟨r, c, fun h0 ↦ hdet' (by simp [h0])⟩
  · obtain ⟨r, c, hdet⟩ := (le_matrix_rank_iff_exists_det_ne_zero M M.rank).mp le_rfl
    refine (le_matrix_rank_iff_exists_det_ne_zero (M.map φ) _).mpr ⟨r, c, ?_⟩
    change (RingHom.mapMatrix φ (M.submatrix r c)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero φ).mpr hdet

/-- For any integer matrix `M`, there exists `N : ℕ` such that for all primes `p > N`, the rank
of `M` over `ZMod p` equals its rank over `ℝ`. -/
theorem exists_nat_bound_rank_map_intCast_eq {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℤ) :
    ∃ N : ℕ, ∀ p : ℕ, [Fact (Nat.Prime p)] → N < p →
      (M.map (Int.cast : ℤ → ZMod p)).rank = (M.map (Int.cast : ℤ → ℝ)).rank := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let Kmax := min (Fintype.card m) (Fintype.card n)
  let N : ℕ := (Finset.Iic Kmax).sup fun k ↦
    Finset.univ.sup fun p : (Fin k → m) × (Fin k → n) ↦ ((M.submatrix p.1 p.2).det).natAbs
  refine ⟨N, fun p hp hNp ↦ ?_⟩
  let Mp : Matrix m n (ZMod p) := M.map (Int.cast : ℤ → ZMod p)
  let Mr : Matrix m n ℝ := M.map (Int.cast : ℤ → ℝ)
  change Mp.rank = Mr.rank
  have hdet_iff : ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      (Mp.submatrix r c).det ≠ 0 ↔ (Mr.submatrix r c).det ≠ 0 := by
    intro k r c
    have h1 : (Mp.submatrix r c).det = ((M.submatrix r c).det : ZMod p) :=
      (RingHom.map_det (Int.castRingHom (ZMod p)) (M.submatrix r c)).symm
    have h2 : (Mr.submatrix r c).det = ((M.submatrix r c).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) (M.submatrix r c)).symm
    rw [h1, h2]
    simp only [ne_eq, Int.cast_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun hndvd hd0 ↦ hndvd (hd0 ▸ dvd_zero _), fun hd0 hdvd ↦ hd0 ?_⟩
    by_contra hne0
    have hkle : k ≤ Kmax := by
      refine le_min ?_ ?_
      · have hinj : Function.Injective r := fun i j hij ↦ by
          by_contra hne
          exact hne0 (Matrix.det_zero_of_row_eq hne
            (by ext t; simp [Matrix.submatrix, hij]))
        simpa using Fintype.card_le_of_injective r hinj
      · have hinj : Function.Injective c := fun i j hij ↦ by
          by_contra hne
          exact hne0 (Matrix.det_zero_of_column_eq hne
            (fun t ↦ by simp [Matrix.submatrix, hij]))
        simpa using Fintype.card_le_of_injective c hinj
    have hleN : ((M.submatrix r c).det).natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun q : (Fin k → m) × (Fin k → n) ↦
        ((M.submatrix q.1 q.2).det).natAbs) (Finset.mem_univ (r, c)))
        (Finset.le_sup (f := fun l : ℕ ↦
          Finset.univ.sup fun q : (Fin l → m) × (Fin l → n) ↦
            ((M.submatrix q.1 q.2).det).natAbs) (Finset.mem_Iic.mpr hkle))
    have hple := Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.ofNat_dvd_left.mp hdvd)
    omega
  apply le_antisymm
  · obtain ⟨r, c, hdet⟩ := (le_matrix_rank_iff_exists_det_ne_zero Mp Mp.rank).mp le_rfl
    exact (le_matrix_rank_iff_exists_det_ne_zero Mr _).mpr ⟨r, c, (hdet_iff _ r c).mp hdet⟩
  · obtain ⟨r, c, hdet⟩ := (le_matrix_rank_iff_exists_det_ne_zero Mr Mr.rank).mp le_rfl
    exact (le_matrix_rank_iff_exists_det_ne_zero Mp _).mpr ⟨r, c, (hdet_iff _ r c).mpr hdet⟩

/-- Coefficient matrix of normal vectors for a subset `S` of hyperplanes. -/
@[expose] def coeffMat {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (S : Finset ι) : Matrix S (Fin d) K :=
  fun i j ↦ normalVec A i.1 j

/-- Augmented matrix `(normalVec | rhs)` for a subset `S` of hyperplanes. -/
@[expose] def augMat {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (S : Finset ι) : Matrix S (Fin (d + 1)) K :=
  fun i k ↦ (Fin.snoc (normalVec A i.1) (A i.1).2 : Fin (d + 1) → K) k

lemma coeffMat_apply {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (S : Finset ι) (i : S) (j : Fin d) :
    coeffMat A S i j = normalVec A i.1 j := rfl

lemma augMat_apply {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (S : Finset ι) (i : S) (k : Fin (d + 1)) :
    augMat A S i k = (Fin.snoc (normalVec A i.1) (A i.1).2 : Fin (d + 1) → K) k := rfl

/-- The kernel of `coeffMat A T` is the intersection of kernels of the linear forms in `T`. -/
lemma ker_coeffMat_eq {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (T : Finset ι) :
    LinearMap.ker (coeffMat A T).mulVecLin = ⨅ i ∈ T, LinearMap.ker (A i).1 := by
  ext v; simp only [LinearMap.mem_ker, Submodule.mem_iInf]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · rw [← dotForm_normalVec A i, dotForm_apply]
    simpa [coeffMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
      congrFun h ⟨i, hi⟩
  · have hi' := h i.1 i.2; rw [← dotForm_normalVec A i.1, dotForm_apply] at hi'
    simpa [coeffMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hi'

/-- The column space of `augMat A S` is the join of the column space of `coeffMat A S` and the
span of the constant-term vector. -/
lemma range_augMat_eq {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (S : Finset ι) :
    LinearMap.range (augMat A S).mulVecLin =
      LinearMap.range (coeffMat A S).mulVecLin ⊔
        Submodule.span K ({fun i : S ↦ (A i.1).2} : Set (S → K)) := by
  let b : S → K := fun i ↦ (A i.1).2
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have heq : (augMat A S).mulVecLin y =
        (coeffMat A S).mulVecLin (Fin.init y) + y (Fin.last d) • b := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augMat, coeffMat, b,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.init]
      ring
    rw [heq]; exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · refine sup_le (fun _ ⟨x, hx⟩ ↦ ⟨Fin.snoc x 0, ?_⟩)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Fin.snoc 0 1, ?_⟩))
    · rw [← hx]; ext i
      simp [Matrix.mulVec, dotProduct, augMat, coeffMat, Fin.sum_univ_castSucc]
    · ext i; simp [Matrix.mulVec, dotProduct, augMat, Fin.sum_univ_castSucc]

/-- Rouché–Capelli consistency criterion for a finite subfamily `S` of affine hyperplanes. -/
lemma nonempty_iInter_iff_rank_eq {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) (S : Finset ι) :
    (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty ↔
      (coeffMat A S).rank = (augMat A S).rank := by
  let b : S → K := fun i ↦ (A i.1).2
  have hmem_iff : ∀ x : Fin d → K,
      x ∈ (⋂ i ∈ S, affineHyperplaneSet (A i)) ↔ (coeffMat A S).mulVecLin x = b := by
    intro x; simp only [Set.mem_iInter, mem_affineHyperplaneSet_iff]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' := h i.1 i.2; rw [← dotForm_normalVec A i.1, dotForm_apply] at hi'
      simpa [coeffMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, b] using hi'
    · have hi' := congrFun h ⟨i, hi⟩; rw [← dotForm_normalVec A i, dotForm_apply]
      simpa [coeffMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, b] using hi'
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hrk ↦ ?_⟩
  · have hsp : Submodule.span K ({b} : Set (S → K)) ≤
        LinearMap.range (coeffMat A S).mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x, (hmem_iff x).mp hx⟩)
    rw [Matrix.rank, Matrix.rank, range_augMat_eq, sup_of_le_left hsp]
  · by_contra hnot
    have hb : b ∉ LinearMap.range (coeffMat A S).mulVecLin :=
      fun ⟨x, hx⟩ ↦ hnot ⟨x, (hmem_iff x).mpr hx⟩
    have hlt : LinearMap.range (coeffMat A S).mulVecLin <
        LinearMap.range (augMat A S).mulVecLin := by
      rw [range_augMat_eq]; refine lt_of_le_of_ne le_sup_left fun heq ↦ hb ?_
      rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    exact ne_of_lt hlt (Submodule.eq_of_le_of_finrank_eq
      (by rw [range_augMat_eq]; exact le_sup_left) hrk)

/-- Rank criterion for a nonempty flat `⋂ i ∈ S, H_i` to be contained in a hyperplane `H_j`. -/
lemma subset_hyperplane_iff_rank_eq {K ι : Type*} [Field K] {d : ℕ}
    (A : ι → ((Fin d → K) →ₗ[K] K) × K) {S : Finset ι} [DecidableEq ι]
    (hne : (⋂ i ∈ S, affineHyperplaneSet (A i)).Nonempty) (j : ι) :
    (⋂ i ∈ S, affineHyperplaneSet (A i)) ⊆ affineHyperplaneSet (A j) ↔
      (⋂ i ∈ insert j S, affineHyperplaneSet (A i)).Nonempty ∧
        (coeffMat A (insert j S)).rank = (coeffMat A S).rank := by
  have hker_le : LinearMap.ker (coeffMat A (insert j S)).mulVecLin ≤
      LinearMap.ker (coeffMat A S).mulVecLin := by
    rw [ker_coeffMat_eq, ker_coeffMat_eq]
    exact le_iInf₂ fun i hi ↦ iInf₂_le i (Finset.mem_insert_of_mem hi)
  refine ⟨fun hsub ↦ ?_, fun ⟨hne', hrk⟩ ↦ ?_⟩
  · have heq_set : (⋂ i ∈ insert j S, affineHyperplaneSet (A i)) =
        ⋂ i ∈ S, affineHyperplaneSet (A i) := by
      ext x; simp only [Finset.mem_insert, Set.mem_iInter]
      exact ⟨fun h i hi ↦ h i (Or.inr hi),
        fun h i hi ↦ hi.elim (· ▸ hsub (Set.mem_iInter₂.mpr h)) (h i)⟩
    refine ⟨heq_set ▸ hne, ?_⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (coeffMat A (insert j S)).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (coeffMat A S).mulVecLin
    have hker_same : LinearMap.ker (coeffMat A (insert j S)).mulVecLin =
        LinearMap.ker (coeffMat A S).mulVecLin := by
      rw [ker_coeffMat_eq, ker_coeffMat_eq]; ext v
      simp only [Submodule.mem_iInf, Finset.mem_insert, LinearMap.mem_ker]
      refine ⟨fun h i hi ↦ h i (Or.inr hi), fun h i hi ↦ hi.elim (fun hji ↦ ?_) (h i)⟩
      subst hji; obtain ⟨x₀, hx₀⟩ := hne
      have hx₀v : x₀ + v ∈ ⋂ k ∈ S, affineHyperplaneSet (A k) :=
        Set.mem_iInter₂.mpr fun k hk ↦ by
          rw [mem_affineHyperplaneSet_iff, map_add,
            mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ k hk), h k hk, add_zero]
      have hj1 := mem_affineHyperplaneSet_iff.mp (hsub hx₀)
      have hj2 := mem_affineHyperplaneSet_iff.mp (hsub hx₀v)
      rw [map_add, hj1] at hj2; exact add_left_cancel (hj2.trans (add_zero _).symm)
    rw [hker_same] at h1
    change (coeffMat A (insert j S)).rank + _ = _ at h1
    change (coeffMat A S).rank + _ = _ at h2; omega
  · have h1 := LinearMap.finrank_range_add_finrank_ker (coeffMat A (insert j S)).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (coeffMat A S).mulVecLin
    change (coeffMat A (insert j S)).rank + _ = _ at h1
    change (coeffMat A S).rank + _ = _ at h2; rw [hrk] at h1
    have hker_same := Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    obtain ⟨x₀, hx₀⟩ := hne'
    have hx₀j := mem_affineHyperplaneSet_iff.mp
      (Set.mem_iInter₂.mp hx₀ j (Finset.mem_insert_self j S))
    have hx₀S : ∀ k ∈ S, (A k).1 x₀ = (A k).2 := fun k hk ↦
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ k (Finset.mem_insert_of_mem hk))
    intro x hx
    have hv : x - x₀ ∈ LinearMap.ker (coeffMat A S).mulVecLin := by
      rw [ker_coeffMat_eq, Submodule.mem_iInf]; intro k; rw [Submodule.mem_iInf]; intro hk
      rw [LinearMap.mem_ker, map_sub, hx₀S k hk,
        mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx k hk), sub_self]
    rw [← hker_same, ker_coeffMat_eq, Submodule.mem_iInf] at hv
    have hvj := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp (hv j) (Finset.mem_insert_self j S))
    rw [mem_affineHyperplaneSet_iff]
    rw [map_sub, sub_eq_zero] at hvj; exact hvj.trans hx₀j

/-- Construct an order isomorphism `AffineFlat A₁ ≃o AffineFlat A₂` between equally indexed
coordinate arrangements having identical subfamily coefficient and augmented ranks. -/
noncomputable def affineFlatOrderIsoOfRankEq {K₁ K₂ ι : Type*} [Field K₁] [Field K₂]
    [Fintype ι] {d : ℕ}
    (A₁ : ι → ((Fin d → K₁) →ₗ[K₁] K₁) × K₁)
    (A₂ : ι → ((Fin d → K₂) →ₗ[K₂] K₂) × K₂)
    (h_nz : ∀ i : ι, (A₁ i).1 ≠ 0 ↔ (A₂ i).1 ≠ 0)
    (h_coeff : ∀ S : Finset ι, (coeffMat A₁ S).rank = (coeffMat A₂ S).rank)
    (h_aug : ∀ S : Finset ι, (augMat A₁ S).rank = (augMat A₂ S).rank) :
    AffineFlat A₁ ≃o AffineFlat A₂ := by
  classical
  have hne_iff : ∀ S : Finset ι,
      (⋂ i ∈ S, affineHyperplaneSet (A₁ i)).Nonempty ↔
        (⋂ i ∈ S, affineHyperplaneSet (A₂ i)).Nonempty := fun S ↦ by
    rw [nonempty_iInter_iff_rank_eq, nonempty_iInter_iff_rank_eq, h_coeff S, h_aug S]
  have hsub_iff : ∀ S T : Finset ι,
      (⋂ i ∈ S, affineHyperplaneSet (A₁ i)).Nonempty →
        (((⋂ i ∈ S, affineHyperplaneSet (A₁ i)) ⊆ ⋂ j ∈ T, affineHyperplaneSet (A₁ j)) ↔
          ((⋂ i ∈ S, affineHyperplaneSet (A₂ i)) ⊆
            ⋂ j ∈ T, affineHyperplaneSet (A₂ j))) := by
    intro S T hneS; simp only [Set.subset_iInter₂_iff]; refine forall₂_congr fun j _ ↦ ?_
    rw [subset_hyperplane_iff_rank_eq A₁ hneS j,
      subset_hyperplane_iff_rank_eq A₂ ((hne_iff S).mp hneS) j, hne_iff, h_coeff, h_coeff]
  choose rep₁ hrep₁_ne hrep₁_eq using fun X : AffineFlat A₁ ↦ (mem_affineFlatFinset_iff.mp X.2).2
  choose rep₂ hrep₂_ne hrep₂_eq using fun Y : AffineFlat A₂ ↦ (mem_affineFlatFinset_iff.mp Y.2).2
  change ∀ X : AffineFlat A₁, (⋂ i ∈ rep₁ X, affineHyperplaneSet (A₁ i)) = X.set at hrep₁_eq
  change ∀ Y : AffineFlat A₂, (⋂ i ∈ rep₂ Y, affineHyperplaneSet (A₂ i)) = Y.set at hrep₂_eq
  let f : AffineFlat A₁ → AffineFlat A₂ := fun X ↦
    ⟨OrderDual.toDual (⋂ i ∈ rep₁ X, affineHyperplaneSet (A₂ i)), mem_affineFlatFinset_iff.mpr
      ⟨(hne_iff (rep₁ X)).mp ((hrep₁_eq X).symm ▸ X.set_nonempty),
        rep₁ X, fun i hi ↦ (h_nz i).mp (hrep₁_ne X i hi), rfl⟩⟩
  let g : AffineFlat A₂ → AffineFlat A₁ := fun Y ↦
    ⟨OrderDual.toDual (⋂ i ∈ rep₂ Y, affineHyperplaneSet (A₁ i)), mem_affineFlatFinset_iff.mpr
      ⟨(hne_iff (rep₂ Y)).mpr ((hrep₂_eq Y).symm ▸ Y.set_nonempty),
        rep₂ Y, fun i hi ↦ (h_nz i).mpr (hrep₂_ne Y i hi), rfl⟩⟩
  refine
    { toFun := f, invFun := g
      left_inv := fun X ↦ AffineFlat.ext (by
        change (⋂ i ∈ rep₂ (f X), affineHyperplaneSet (A₁ i)) = X.set
        have hf_eq : (⋂ i ∈ rep₂ (f X), affineHyperplaneSet (A₂ i)) =
            ⋂ i ∈ rep₁ X, affineHyperplaneSet (A₂ i) := hrep₂_eq (f X)
        rw [← hrep₁_eq X]; exact le_antisymm
          ((hsub_iff (rep₂ (f X)) (rep₁ X)
            ((hne_iff (rep₂ (f X))).mpr ((hrep₂_eq (f X)).symm ▸ (f X).set_nonempty))).mpr
            (hf_eq ▸ subset_rfl))
          ((hsub_iff (rep₁ X) (rep₂ (f X)) ((hrep₁_eq X).symm ▸ X.set_nonempty)).mpr
            (hf_eq.symm ▸ subset_rfl)))
      right_inv := fun Y ↦ AffineFlat.ext (by
        change (⋂ i ∈ rep₁ (g Y), affineHyperplaneSet (A₂ i)) = Y.set
        have hg_eq : (⋂ i ∈ rep₁ (g Y), affineHyperplaneSet (A₁ i)) =
            ⋂ i ∈ rep₂ Y, affineHyperplaneSet (A₁ i) := hrep₁_eq (g Y)
        rw [← hrep₂_eq Y]; exact le_antisymm
          ((hsub_iff (rep₁ (g Y)) (rep₂ Y)
            ((hrep₁_eq (g Y)).symm ▸ (g Y).set_nonempty)).mp (hg_eq ▸ subset_rfl))
          ((hsub_iff (rep₂ Y) (rep₁ (g Y))
            ((hne_iff (rep₂ Y)).mpr ((hrep₂_eq Y).symm ▸ Y.set_nonempty))).mp
            (hg_eq.symm ▸ subset_rfl)))
      map_rel_iff' := fun {X₁ X₂} ↦ by
        change (⋂ i ∈ rep₁ X₂, affineHyperplaneSet (A₂ i)) ⊆
            (⋂ i ∈ rep₁ X₁, affineHyperplaneSet (A₂ i)) ↔ X₂.set ⊆ X₁.set
        rw [← hrep₁_eq X₂, ← hrep₁_eq X₁]
        exact (hsub_iff (rep₁ X₂) (rep₁ X₁)
          ((hrep₁_eq X₂).symm ▸ X₂.set_nonempty)).symm }

/-- Underlying set of the image of a flat under `affineFlatOrderIsoOfRankEq`. -/
lemma set_affineFlatOrderIsoOfRankEq {K₁ K₂ ι : Type*} [Field K₁] [Field K₂]
    [Fintype ι] {d : ℕ}
    (A₁ : ι → ((Fin d → K₁) →ₗ[K₁] K₁) × K₁)
    (A₂ : ι → ((Fin d → K₂) →ₗ[K₂] K₂) × K₂)
    (h_nz : ∀ i : ι, (A₁ i).1 ≠ 0 ↔ (A₂ i).1 ≠ 0)
    (h_coeff : ∀ S : Finset ι, (coeffMat A₁ S).rank = (coeffMat A₂ S).rank)
    (h_aug : ∀ S : Finset ι, (augMat A₁ S).rank = (augMat A₂ S).rank)
    (X : AffineFlat A₁) :
    (affineFlatOrderIsoOfRankEq A₁ A₂ h_nz h_coeff h_aug X).set =
      ⋂ i ∈ (mem_affineFlatFinset_iff.mp X.2).2.choose, affineHyperplaneSet (A₂ i) := by
  dsimp only [affineFlatOrderIsoOfRankEq]; rfl

/-- Extending scalars along any field homomorphism `φ : F →+* E` preserves the affine intersection
poset up to canonical order isomorphism. -/
noncomputable def affineFlatOrderIso_mapRingHomArr {F E ι : Type*} [Field F] [Field E]
    [Fintype ι] {d : ℕ} (φ : F →+* E) (A : ι → ((Fin d → F) →ₗ[F] F) × F) :
    AffineFlat A ≃o AffineFlat (mapRingHomArr φ A) :=
  affineFlatOrderIsoOfRankEq A (mapRingHomArr φ A)
    (fun i ↦ by
      have h1 : (A i).1 = dotForm (normalVec A i) := (dotForm_normalVec A i).symm
      have h2 : (mapRingHomArr φ A i).1 = dotForm (fun j ↦ φ (normalVec A i j)) := by
        dsimp only [mapRingHomArr]; rw [hypPair_def]
      rw [h1, h2]; simp only [ne_eq, dotForm_eq_zero_iff]
      refine ⟨fun h h0 ↦ h (funext fun j ↦ φ.injective ?_),
        fun h h0 ↦ h (by ext j; simp [h0])⟩
      simpa using congrFun h0 j)
    (fun S ↦ by
      have hm : coeffMat (mapRingHomArr φ A) S = (coeffMat A S).map φ := by
        ext i j; simp [coeffMat, normalVec_mapRingHomArr]
      rw [hm, matrix_rank_map_ringHom])
    (fun S ↦ by
      have hm : augMat (mapRingHomArr φ A) S = (augMat A S).map φ := by
        ext i k; change augMat (mapRingHomArr φ A) S i k = φ (augMat A S i k)
        refine Fin.lastCases ?_ ?_ k
        · dsimp only [augMat, mapRingHomArr]; rw [hypPair_def]; simp
        · intro j; dsimp only [augMat]; simp [normalVec_mapRingHomArr]
      rw [hm, matrix_rank_map_ringHom])

/-- Underlying set of the image of a flat under `affineFlatOrderIso_mapRingHomArr`. -/
lemma set_affineFlatOrderIso_mapRingHomArr {F E ι : Type*} [Field F] [Field E]
    [Fintype ι] {d : ℕ} (φ : F →+* E) (A : ι → ((Fin d → F) →ₗ[F] F) × F)
    (X : AffineFlat A) :
    (affineFlatOrderIso_mapRingHomArr φ A X).set =
      ⋂ i ∈ (mem_affineFlatFinset_iff.mp X.2).2.choose,
        affineHyperplaneSet (mapRingHomArr φ A i) := by
  dsimp only [affineFlatOrderIso_mapRingHomArr, affineFlatOrderIsoOfRankEq]; rfl

private lemma augMat_intHypArr_eq (R : Type*) [Field R] {ι : Type*} {d : ℕ}
    (B : ι → (Fin d → ℤ) × ℤ) (S : Finset ι) :
    augMat (intHypArr R B) S =
      Matrix.map (fun i : S ↦ fun k : Fin (d + 1) ↦
        (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k) (Int.cast : ℤ → R) := by
  ext i k
  change augMat (intHypArr R B) S i k =
    ((Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k : R)
  refine Fin.lastCases ?_ ?_ k
  · dsimp only [augMat]; rw [intHypArr_apply, hypPair_def]; simp
  · intro j; dsimp only [augMat]; simp [normalVec_intHypArr]

/-- **Prime-modulus order isomorphism for integer hyperplane arrangements**: for any finite
family `B : ι → (Fin d → ℤ) × ℤ`, there exists `N : ℕ` such that for all primes `p > N`,
`AffineFlat (intHypArr ℝ B) ≃o AffineFlat (modPrimeArr B p)`. -/
theorem exists_nat_bound_affineFlatOrderIso_modPrime {ι : Type*} [Fintype ι] {d : ℕ}
    (B : ι → (Fin d → ℤ) × ℤ) :
    ∃ N : ℕ, ∀ p : ℕ, [Fact (Nat.Prime p)] → N < p →
      Nonempty (AffineFlat (intHypArr ℝ B) ≃o AffineFlat (modPrimeArr B p)) := by
  classical
  choose N₁ hN₁ using fun S : Finset ι ↦
    exists_nat_bound_rank_map_intCast_eq (fun (i : S) (j : Fin d) ↦ (B i.1).1 j)
  choose N₂ hN₂ using fun S : Finset ι ↦ exists_nat_bound_rank_map_intCast_eq
    (fun (i : S) (k : Fin (d + 1)) ↦ (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k)
  let N_nz : ℕ :=
    Finset.univ.sup fun i : ι ↦ Finset.univ.sup fun j : Fin d ↦ ((B i).1 j).natAbs
  let S_sup : ℕ := Finset.univ.sup fun S : Finset ι ↦ max (N₁ S) (N₂ S)
  refine ⟨max N_nz S_sup, fun p hp hNp ↦
    ⟨affineFlatOrderIsoOfRankEq (intHypArr ℝ B) (modPrimeArr B p)
      (fun i ↦ ?_) (fun S ↦ ?_) (fun S ↦ ?_)⟩⟩
  · rw [intHypArr_apply, modPrimeArr_apply, hypPair_def, hypPair_def]
    simp only [ne_eq, dotForm_eq_zero_iff]
    refine ⟨fun h h0 ↦ h (funext fun j ↦ ?_),
      fun h h0 ↦ h (by ext j; simp [(Int.cast_eq_zero (α := ℝ)).mp (congrFun h0 j)])⟩
    have hj0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 j)
    by_contra hne0
    have hle : ((B i).1 j).natAbs ≤ max N_nz S_sup := le_trans
      (le_trans (Finset.le_sup (f := fun l : Fin d ↦ ((B i).1 l).natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun k : ι ↦
          Finset.sup Finset.univ fun l : Fin d ↦ ((B k).1 l).natAbs)
          (Finset.mem_univ i))) (le_max_left _ _)
    have hple :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (Int.cast_ne_zero.mp hne0)) (Int.ofNat_dvd_left.mp hj0)
    omega
  · have hlt : N₁ S < p := lt_of_le_of_lt (le_trans (le_max_left _ _)
      (le_trans (Finset.le_sup (f := fun T : Finset ι ↦ max (N₁ T) (N₂ T))
        (Finset.mem_univ S)) (le_max_right _ _))) hNp
    have hm1 : coeffMat (modPrimeArr B p) S =
        Matrix.map (fun (i : S) (j : Fin d) ↦ (B i.1).1 j) (Int.cast : ℤ → ZMod p) := by
      ext i j; simp [coeffMat, modPrimeArr, normalVec_intHypArr]; rfl
    have hm2 : coeffMat (intHypArr ℝ B) S =
        Matrix.map (fun (i : S) (j : Fin d) ↦ (B i.1).1 j) (Int.cast : ℤ → ℝ) := by
      ext i j; simp [coeffMat, normalVec_intHypArr]; rfl
    rw [hm1, hm2]; exact (hN₁ S p hlt).symm
  · have hlt : N₂ S < p := lt_of_le_of_lt (le_trans (le_max_right _ _)
      (le_trans (Finset.le_sup (f := fun T : Finset ι ↦ max (N₁ T) (N₂ T))
        (Finset.mem_univ S)) (le_max_right _ _))) hNp
    rw [modPrimeArr, augMat_intHypArr_eq (ZMod p), augMat_intHypArr_eq ℝ]
    exact (hN₂ S p hlt).symm

private lemma affineFlatFinset_subset_of_same_hyperplanes {K V κ₁ κ₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype κ₁] [Fintype κ₂]
    (B₁ : κ₁ → (V →ₗ[K] K) × K) (B₂ : κ₂ → (V →ₗ[K] K) × K)
    (hmap : ∀ i : κ₁, (B₁ i).1 ≠ 0 →
      ∃ j : κ₂, (B₂ j).1 ≠ 0 ∧ affineHyperplaneSet (B₂ j) = affineHyperplaneSet (B₁ i)) :
    affineFlatFinset B₁ ⊆ affineFlatFinset B₂ := by
  classical
  intro X hX
  obtain ⟨hne, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp hX
  choose f hf_ne hf_eq using fun i : S ↦ hmap i.1 (hS i.1 i.2)
  refine mem_affineFlatFinset_iff.mpr ⟨hne, S.attach.image f, ?_, ?_⟩
  · intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact hf_ne i
  · rw [← hSX]; ext x
    simp only [Set.mem_iInter, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun h i hi ↦ (hf_eq ⟨i, hi⟩) ▸ h (f ⟨i, hi⟩) ⟨⟨i, hi⟩, rfl⟩,
      fun h j ⟨i, hj⟩ ↦ hj ▸ (hf_eq i).symm ▸ h i.1 i.2⟩

private lemma affineFlatFinset_eq_of_same_hyperplanes {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι₁] [Fintype ι₂]
    (A₁ : ι₁ → (V →ₗ[K] K) × K) (A₂ : ι₂ → (V →ₗ[K] K) × K)
    (h₁₂ : ∀ i : ι₁, (A₁ i).1 ≠ 0 →
      ∃ j : ι₂, (A₂ j).1 ≠ 0 ∧ affineHyperplaneSet (A₂ j) = affineHyperplaneSet (A₁ i))
    (h₂₁ : ∀ j : ι₂, (A₂ j).1 ≠ 0 →
      ∃ i : ι₁, (A₁ i).1 ≠ 0 ∧ affineHyperplaneSet (A₁ i) = affineHyperplaneSet (A₂ j)) :
    affineFlatFinset A₁ = affineFlatFinset A₂ :=
  le_antisymm (affineFlatFinset_subset_of_same_hyperplanes A₁ A₂ h₁₂)
    (affineFlatFinset_subset_of_same_hyperplanes A₂ A₁ h₂₁)

/-- Canonical order isomorphism `AffineFlat A₁ ≃o AffineFlat A₂` between two arrangements in the
same space with identical sets of non-degenerate hyperplanes. -/
noncomputable def affineFlatOrderIsoOfSameHyperplanes {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι₁] [Fintype ι₂]
    (A₁ : ι₁ → (V →ₗ[K] K) × K) (A₂ : ι₂ → (V →ₗ[K] K) × K)
    (h₁₂ : ∀ i : ι₁, (A₁ i).1 ≠ 0 →
      ∃ j : ι₂, (A₂ j).1 ≠ 0 ∧ affineHyperplaneSet (A₂ j) = affineHyperplaneSet (A₁ i))
    (h₂₁ : ∀ j : ι₂, (A₂ j).1 ≠ 0 →
      ∃ i : ι₁, (A₁ i).1 ≠ 0 ∧ affineHyperplaneSet (A₁ i) = affineHyperplaneSet (A₂ j)) :
    AffineFlat A₁ ≃o AffineFlat A₂ where
  toFun X := ⟨X.1, by rw [← affineFlatFinset_eq_of_same_hyperplanes A₁ A₂ h₁₂ h₂₁]; exact X.2⟩
  invFun Y := ⟨Y.1, by rw [affineFlatFinset_eq_of_same_hyperplanes A₁ A₂ h₁₂ h₂₁]; exact Y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Construct an integer basis for the real kernel of an integer matrix `M`. -/
lemma exists_int_ker_basis {m n : Type*} [Finite m] [Fintype n] (M : Matrix m n ℤ) :
    let k := Fintype.card n - (M.map (Int.cast : ℤ → ℝ)).rank
    ∃ w : Fin k → n → ℤ,
      Submodule.span ℝ (Set.range (fun s : Fin k ↦ fun j : n ↦ (w s j : ℝ))) =
        LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin ∧
      ∀ s : Fin k, M.mulVec (w s) = 0 := by
  classical
  have : Fintype m := Fintype.ofFinite m
  set Mr : Matrix m n ℝ := M.map (Int.cast : ℤ → ℝ) with hMr_def; clear_value Mr
  have hrk_add := LinearMap.finrank_range_add_finrank_ker Mr.mulVecLin
  have hdom : finrank ℝ (n → ℝ) = Fintype.card n := by simp
  rw [hdom] at hrk_add
  change Mr.rank + finrank ℝ ↥(LinearMap.ker Mr.mulVecLin) = Fintype.card n at hrk_add
  set rk : ℕ := Mr.rank with hrk_def; clear_value rk
  obtain ⟨r, c, hdetR⟩ := (le_matrix_rank_iff_exists_det_ne_zero Mr rk).mp (hrk_def ▸ le_rfl)
  let M₀ : Matrix (Fin rk) (Fin rk) ℤ := M.submatrix r c
  have hD : M₀.det ≠ 0 := fun h0 ↦ hdetR (by
    have hmap : Mr.submatrix r c = (Int.castRingHom ℝ).mapMatrix M₀ := by
      ext i j; simp [hMr_def, M₀]
    rw [hmap, ← RingHom.map_det, h0, map_zero])
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    by_contra hne
    exact hD (Matrix.det_zero_of_column_eq hne (fun t ↦ by simp [M₀, Matrix.submatrix, hij]))
  let rem : Finset n := Finset.univ \ Finset.univ.image c
  have hrem_card : rem.card = Fintype.card n - rk := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  let eRem : Fin (Fintype.card n - rk) ≃ rem :=
    (Fintype.equivFinOfCardEq (by simpa using hrem_card)).symm
  let w : Fin (Fintype.card n - rk) → n → ℤ := fun s j ↦
    if h : ∃ t : Fin rk, c t = j then
      (M₀.adjugate.mulVec (fun t ↦ - M (r t) (eRem s).1)) h.choose
    else if j = (eRem s).1 then M₀.det else 0
  have hw_c : ∀ (s : Fin (Fintype.card n - rk)) (t : Fin rk),
      w s (c t) = (M₀.adjugate.mulVec (fun u ↦ - M (r u) (eRem s).1)) t := fun s t ↦ by
    have hex : ∃ u : Fin rk, c u = c t := ⟨t, rfl⟩
    simp only [w, hex, ↓reduceDIte]; rw [hc_inj hex.choose_spec]
  have hw_rem : ∀ s t : Fin (Fintype.card n - rk),
      w s (eRem t).1 = if s = t then M₀.det else 0 := by
    intro s t
    have hnot : ¬ ∃ u : Fin rk, c u = (eRem t).1 := by
      rintro ⟨u, hu⟩; have hmem := (eRem t).2; rw [Finset.mem_sdiff, Finset.mem_image] at hmem
      exact hmem.2 ⟨u, Finset.mem_univ u, hu⟩
    simp only [w, hnot, ↓reduceDIte, Subtype.coe_inj, eRem.injective.eq_iff, eq_comm]
  have hw_all : ∀ s : Fin (Fintype.card n - rk), M.mulVec (w s) = 0 := by
    intro s
    have hw_sub : ∀ t : Fin rk, M.mulVec (w s) (r t) = 0 := by
      intro t
      have hsplit : Finset.univ = rem ∪ Finset.univ.image c := by ext j; simp [rem]
      simp only [Matrix.mulVec, dotProduct]
      rw [hsplit, Finset.sum_union Finset.sdiff_disjoint,
        Finset.sum_image (fun a _ b _ hab ↦ hc_inj hab)]
      have hrem_sum : ∑ j ∈ rem, M (r t) j * w s j = M (r t) (eRem s).1 * M₀.det := by
        rw [← Finset.sum_coe_sort rem, ← Equiv.sum_comp eRem, Finset.sum_eq_single s]
        · simp [hw_rem s s]
        · intro u _ hus; simp [hw_rem s u, hus.symm]
        · intro hs'; exact (hs' (Finset.mem_univ s)).elim
      rw [hrem_sum]; simp only [hw_c]
      have hadj : (M₀ * M₀.adjugate).mulVec (fun u ↦ - M (r u) (eRem s).1) t =
          M₀.det * (- M (r t) (eRem s).1) := by
        rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec] at hadj
      change ∑ u : Fin rk, M (r t) (c u) *
        (M₀.adjugate.mulVec (fun v ↦ - M (r v) (eRem s).1)) u =
        M₀.det * (- M (r t) (eRem s).1) at hadj
      linarith
    ext i; rw [← Int.cast_inj (α := ℝ), Pi.zero_apply, Int.cast_zero]
    have hrow_li : LinearIndependent ℝ (Mr.submatrix r id).row := by
      have hli0 := Matrix.linearIndependent_rows_of_det_ne_zero hdetR
      rw [Fintype.linearIndependent_iff] at hli0 ⊢; intro g hg
      refine hli0 g (funext fun u ↦ ?_)
      simpa [Matrix.row_apply, Matrix.submatrix] using congrFun hg (c u)
    have hsp_eq : Submodule.span ℝ (Set.range (Mr.submatrix r id).row) =
        Submodule.span ℝ (Set.range Mr.row) := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr
          (by rintro _ ⟨t, rfl⟩; exact Submodule.subset_span ⟨r t, rfl⟩)) ?_
      rw [finrank_span_eq_card hrow_li, Fintype.card_fin,
        ← Matrix.rank_eq_finrank_span_row, ← hrk_def]
    have hi_mem : Mr.row i ∈ Submodule.span ℝ (Set.range (Mr.submatrix r id).row) := by
      rw [hsp_eq]; exact Submodule.subset_span ⟨i, rfl⟩
    have hvan : ∀ row ∈ Submodule.span ℝ (Set.range (Mr.submatrix r id).row),
        ∑ j : n, row j * (w s j : ℝ) = 0 := by
      intro row hrow
      induction hrow using Submodule.span_induction with
      | mem _ h => obtain ⟨t, rfl⟩ := h
                   simpa [hMr_def, Matrix.mulVec, dotProduct, Matrix.submatrix] using
                     congrArg (Int.cast : ℤ → ℝ) (hw_sub t)
      | zero => simp
      | add u v _ _ ihu ihv => simp [add_mul, Finset.sum_add_distrib, ihu, ihv]
      | smul a u _ ihu => simp [mul_assoc, ← Finset.mul_sum, ihu]
    simpa [hMr_def, Matrix.mulVec, dotProduct] using hvan (Mr.row i) hi_mem
  have hli : LinearIndependent ℝ
      (fun s : Fin (Fintype.card n - rk) ↦ fun j : n ↦ (w s j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg t
    have ht := congrFun hg (eRem t).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    rw [Finset.sum_eq_single t] at ht
    · simp only [hw_rem t t, ↓reduceIte, mul_eq_zero, Int.cast_eq_zero, hD, or_false] at ht
      exact ht
    · intro s _ hst; simp [hw_rem s t, hst]
    · intro ht'; exact (ht' (Finset.mem_univ t)).elim
  have hle_ker : Submodule.span ℝ
      (Set.range (fun s : Fin (Fintype.card n - rk) ↦ fun j : n ↦ (w s j : ℝ))) ≤
      LinearMap.ker Mr.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]; ext i
    simpa [hMr_def, Matrix.mulVec, dotProduct] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun (hw_all s) i)
  refine ⟨w, Submodule.eq_of_le_of_finrank_eq hle_ker ?_, hw_all⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]; omega

private lemma exists_int_ker_of_finrank_eq_one {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℤ)
    (hker : finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = 1) :
    ∃ w : n → ℤ, w ≠ 0 ∧ M.mulVec w = 0 := by
  have hrk_add := LinearMap.finrank_range_add_finrank_ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin
  have hdom : finrank ℝ (n → ℝ) = Fintype.card n := by simp
  rw [hker, hdom] at hrk_add
  have hk1 : Fintype.card n - (M.map (Int.cast : ℤ → ℝ)).rank = 1 := by
    change (M.map (Int.cast : ℤ → ℝ)).rank + 1 = Fintype.card n at hrk_add; omega
  obtain ⟨w, hsp, hw⟩ := exists_int_ker_basis M
  let i0 : Fin (Fintype.card n - (M.map (Int.cast : ℤ → ℝ)).rank) := ⟨0, by omega⟩
  refine ⟨w i0, fun h0 ↦ ?_, hw i0⟩
  have hsp0 : Submodule.span ℝ
      (Set.range (fun s : Fin (Fintype.card n - (M.map (Int.cast : ℤ → ℝ)).rank) ↦
        fun j : n ↦ (w s j : ℝ))) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨s, rfl⟩
    have hs : s = i0 := Fin.ext (by omega); subst hs; ext j; simp [h0]
  rw [← hsp, hsp0, finrank_bot] at hker; omega

private lemma zeroFlat_aug_ker_eq {K : Type*} [Field K] {d m : ℕ}
    (B : Fin m → (Fin d → ℤ) × ℤ) {S : Finset (Fin m)} {v : Fin d → K}
    (hS_eq : (⋂ i ∈ S, affineHyperplaneSet (intHypArr K B i)) = {v}) :
    let M : Matrix S (Fin (d + 1)) ℤ :=
      fun i k ↦ (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k
    LinearMap.ker (M.map (Int.cast : ℤ → K)).mulVecLin =
      Submodule.span K ({Fin.snoc v (-1)} : Set (Fin (d + 1) → K)) := by
  intro M; ext y; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  have hrow_iff : (M.map (Int.cast : ℤ → K)).mulVecLin y = 0 ↔
      ∀ i ∈ S, ∑ j : Fin d, ((B i).1 j : K) * y (Fin.castSucc j) +
        ((B i).2 : K) * y (Fin.last d) = 0 := by
    rw [funext_iff, Subtype.forall]; refine forall₂_congr fun i hi ↦ ?_
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_castSucc, Pi.zero_apply]
    change ∑ j : Fin d, ((M ⟨i, hi⟩ (Fin.castSucc j) : ℤ) : K) * y (Fin.castSucc j) +
        ((M ⟨i, hi⟩ (Fin.last d) : ℤ) : K) * y (Fin.last d) = 0 ↔ _; simp [M]
  have hv_mem : ∀ i ∈ S, ∑ j : Fin d, ((B i).1 j : K) * v j = ((B i).2 : K) := fun i hi ↦ by
    have h1 := Set.mem_iInter₂.mp (hS_eq.symm ▸ Set.mem_singleton v) i hi
    rwa [intHypArr_apply, mem_affineHyperplaneSet_hypPair] at h1
  rw [hrow_iff]; refine ⟨fun hall ↦ ?_, ?_⟩
  · by_cases hy0 : y (Fin.last d) = 0
    · have hv1 : v + Fin.init y ∈ ({v} : Set (Fin d → K)) := by
        rw [← hS_eq, Set.mem_iInter₂]; intro i hi
        rw [intHypArr_apply, mem_affineHyperplaneSet_hypPair]
        have hyi := hall i hi; rw [hy0, mul_zero, add_zero] at hyi
        simp only [Pi.add_apply, Fin.init, mul_add, Finset.sum_add_distrib,
          hv_mem i hi, hyi, add_zero]
      have hinit0 : Fin.init y = 0 :=
        add_left_cancel ((Set.mem_singleton_iff.mp hv1).trans (add_zero _).symm)
      refine ⟨0, ?_⟩; ext k
      exact Fin.lastCases (by simp [hy0])
        (fun j ↦ by simpa [Fin.init] using (congrFun hinit0 j).symm) k
    · let c : K := - y (Fin.last d)
      have hc : c ≠ 0 := neg_ne_zero.mpr hy0
      have hv1 : c⁻¹ • Fin.init y ∈ ({v} : Set (Fin d → K)) := by
        rw [← hS_eq, Set.mem_iInter₂]; intro i hi
        rw [intHypArr_apply, mem_affineHyperplaneSet_hypPair]
        have hyi := hall i hi
        have hsum : ∑ j : Fin d, ((B i).1 j : K) * y (Fin.castSucc j) = ((B i).2 : K) * c := by
          dsimp only [c]; linear_combination hyi
        simp only [Pi.smul_apply, smul_eq_mul, Fin.init]
        calc ∑ j : Fin d, ((B i).1 j : K) * (c⁻¹ * y (Fin.castSucc j))
            = c⁻¹ * ∑ j : Fin d, ((B i).1 j : K) * y (Fin.castSucc j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = c⁻¹ * (((B i).2 : K) * c) := by rw [hsum]
          _ = ((B i).2 : K) := by field_simp [hc]
      have hinit_eq : Fin.init y = c • v := by
        have h1 : c⁻¹ • Fin.init y = v := Set.mem_singleton_iff.mp hv1
        rw [← h1, smul_smul, mul_inv_cancel₀ hc, one_smul]
      refine ⟨c, ?_⟩; ext k
      exact Fin.lastCases (by simp [c])
        (fun j ↦ by simpa [Fin.init] using (congrFun hinit_eq j).symm) k
  · rintro ⟨c, rfl⟩ i hi
    simp only [Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
    calc ∑ j : Fin d, ((B i).1 j : K) * (c * v j) + ((B i).2 : K) * (c * -1)
        = c * (∑ j : Fin d, ((B i).1 j : K) * v j - ((B i).2 : K)) := by
          rw [mul_sub, Finset.mul_sum, sub_eq_add_neg]; congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
          · ring
      _ = 0 := by rw [hv_mem i hi, sub_self, mul_zero]

/-- Existence of a primitive integer vector proportional to `(v, -1)` for `v ∈ zeroFlats`. -/
lemma exists_zeroFlatRatWitness {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (v : zeroFlats (intHypArr ℝ B)) :
    ∃ w : Fin (d + 1) → ℤ, ∃ c : ℝ, c ≠ 0 ∧
      (fun k : Fin (d + 1) ↦ (w k : ℝ)) = c • Fin.snoc v.1 (-1) := by
  classical
  let S : Finset (Fin m) := (mem_affineFlatFinset_iff.mp (mem_zeroFlats_iff.mp v.2)).2.choose
  let M : Matrix S (Fin (d + 1)) ℤ :=
    fun i k ↦ (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k
  have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (intHypArr ℝ B i)) = {v.1} :=
    (mem_affineFlatFinset_iff.mp (mem_zeroFlats_iff.mp v.2)).2.choose_spec.2
  have hker : finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = 1 := by
    rw [zeroFlat_aug_ker_eq B hS_eq]
    exact finrank_span_singleton (fun h0 ↦ by simpa using congrFun h0 (Fin.last d))
  obtain ⟨w, hw_ne, hw_ker0⟩ := exists_int_ker_of_finrank_eq_one M hker
  have hw_ker : (fun k : Fin (d + 1) ↦ (w k : ℝ)) ∈
      LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin := by
    rw [LinearMap.mem_ker]; ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℝ) (congrFun hw_ker0 i)
  rw [zeroFlat_aug_ker_eq B hS_eq, Submodule.mem_span_singleton] at hw_ker
  obtain ⟨c, hc_eq⟩ := hw_ker
  refine ⟨w, c, fun hc0 ↦ hw_ne (funext fun k ↦ (Int.cast_eq_zero (α := ℝ)).mp ?_), hc_eq.symm⟩
  have hk0 := congrFun hc_eq k; simpa [hc0] using hk0.symm

/-- Chosen integer homogeneous coordinate vector representing `v ∈ zeroFlats`. -/
noncomputable def zeroFlatRatWitness {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (v : zeroFlats (intHypArr ℝ B)) : Fin (d + 1) → ℤ :=
  (exists_zeroFlatRatWitness B v).choose

lemma zeroFlatRatWitness_def {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (v : zeroFlats (intHypArr ℝ B)) :
    zeroFlatRatWitness B v = (exists_zeroFlatRatWitness B v).choose := by
  dsimp only [zeroFlatRatWitness]

/-- Existence of an integer direction vector proportional to `oneFlatGen` for `L ∈ oneFlats`. -/
lemma exists_oneFlatRatWitness {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (L : oneFlats (intHypArr ℝ B)) :
    ∃ u : Fin d → ℤ, ∃ c : ℝ, c ≠ 0 ∧
      (fun j : Fin d ↦ (u j : ℝ)) = c • oneFlatGen (intHypArr ℝ B) L := by
  classical
  let X : AffineFlat (linearizeArr (intHypArr ℝ B)) := (mem_oneFlats_iff.mp L.2).2.choose
  have hXL : vectorSpan ℝ X.set = L.1 := (mem_oneFlats_iff.mp L.2).2.choose_spec
  let S : Finset (Fin m) := (mem_affineFlatFinset_iff.mp X.2).2.choose
  have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (linearizeArr (intHypArr ℝ B) i)) = X.set :=
    (mem_affineFlatFinset_iff.mp X.2).2.choose_spec.2
  let M : Matrix S (Fin d) ℤ := fun i j ↦ (B i.1).1 j
  have hker_eq : LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin = L.1 := by
    rw [← hXL, vectorSpan_affineFlat_eq_iInf_ker X.set_nonempty hS_eq]; ext u
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, funext_iff, Pi.zero_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Subtype.forall,
      linearizeArr_apply, intHypArr_apply, hypPair_def, dotForm_apply]; rfl
  have hker : finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = 1 := by
    rw [hker_eq]; exact (mem_oneFlats_iff.mp L.2).1
  obtain ⟨u, hu_ne, hu_ker0⟩ := exists_int_ker_of_finrank_eq_one M hker
  have hu_ker : (fun j : Fin d ↦ (u j : ℝ)) ∈ L.1 := by
    rw [← hker_eq, LinearMap.mem_ker]; ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℝ) (congrFun hu_ker0 i)
  rw [← span_oneFlatGen_eq (intHypArr ℝ B) L, Submodule.mem_span_singleton] at hu_ker
  obtain ⟨c, hc_eq⟩ := hu_ker
  refine ⟨u, c, fun hc0 ↦ hu_ne (funext fun j ↦ (Int.cast_eq_zero (α := ℝ)).mp ?_), hc_eq.symm⟩
  have hj0 := congrFun hc_eq j; simpa [hc0] using hj0.symm

/-- Chosen integer direction vector representing `L ∈ oneFlats`. -/
noncomputable def oneFlatRatWitness {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (L : oneFlats (intHypArr ℝ B)) : Fin d → ℤ :=
  (exists_oneFlatRatWitness B L).choose

lemma oneFlatRatWitness_def {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (L : oneFlats (intHypArr ℝ B)) :
    oneFlatRatWitness B L = (exists_oneFlatRatWitness B L).choose := by
  dsimp only [oneFlatRatWitness]

end RationalAndPrimeReduction

end Papers.arxiv_2308_09885
