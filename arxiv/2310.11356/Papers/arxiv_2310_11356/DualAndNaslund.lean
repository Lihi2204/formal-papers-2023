module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2310_11356.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Dual Families with Small Support and Naslund's Partition Rank Lower Bound

This module proves two foundational ingredients for Thomas Karam's *The interplay between bounded
ranks of tensors arising from partitions* (`arXiv:2310.11356`), under standard Lean axioms:

1. **Dual families and annihilators with small support**: given a linearly independent family
   `A : Fin r → (X → F)` on a finite set `X`, there exist dual functions `Astar` supported in a
   single subset `U` of cardinality `r` (`exists_dual_family_supported`), an annihilator of small
   support separating a vector outside the span (`exists_annihilator_supported`), and an element
   of any subspace `W` taking the value `1` on a subset of size `dim W`
   (`exists_full_support_in_subspace`).
2. **Naslund's partition rank lower bound for the identity tensor**: the partition rank of the
   order-`|s|` identity tensor `Δ_s` equals `|α|` for `|s| ≥ 2` (`hasRRankLe_R_pr_deltaId_ge`,
   `rRank_R_pr_deltaId_ge`, `rRank_R_pr_deltaId`), and more generally its `R`-rank is at least
   `|α|` for every nonempty partition family `R` not containing `⊤` (`rRank_deltaId_ge`).
-/

namespace Papers.arxiv_2310_11356

public section

section DualFamilies

/-- Evaluation linear map restricting functions in a subspace `W ≤ (X → F)` to a subset `U`. -/
private def restrictSubspace {F : Type*} [Field F] {X : Type*}
    (W : Submodule F (X → F)) (U : Finset X) : W →ₗ[F] (U → F) where
  toFun v u := v.1 u.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation functional at `x : X` on a subspace `W ≤ (X → F)`. -/
private def evalDual {F : Type*} [Field F] {X : Type*}
    (W : Submodule F (X → F)) (x : X) : Module.Dual F W :=
  (LinearMap.proj x).comp W.subtype

private theorem span_range_evalDual {F : Type*} [Field F] {X : Type*} [Finite X]
    (W : Submodule F (X → F)) :
    Submodule.span F (Set.range (evalDual W)) = ⊤ := by
  classical
  have := Fintype.ofFinite X
  rw [eq_top_iff]
  intro φ _
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  let proj : (X → F) →ₗ[F] W := W.projectionOnto W' hcompl
  let ψ : Module.Dual F (X → F) := φ.comp proj
  have hφ : φ = ∑ x : X, ψ (Pi.single x (1 : F)) • evalDual W x := by
    ext v
    have hv_eq : v.1 = ∑ x : X, v.1 x • Pi.single x (1 : F) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    have hproj : proj v.1 = v := Submodule.projectionOnto_apply_left hcompl v
    calc
      φ v = ψ v.1 := by simp [ψ, hproj]
      _ = ψ (∑ x : X, v.1 x • Pi.single x (1 : F)) := by rw [← hv_eq]
      _ = ∑ x : X, v.1 x * ψ (Pi.single x (1 : F)) := by
        simp [map_sum, map_smul, smul_eq_mul]
      _ = (∑ x : X, ψ (Pi.single x (1 : F)) • evalDual W x) v := by
        simp [LinearMap.sum_apply, LinearMap.smul_apply, evalDual, smul_eq_mul, mul_comm]
  rw [hφ]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨x, rfl⟩

/-- Every subspace `W` of `X → F` has a subset `U ⊆ X` of size `dim W` such that restriction
`W →ₗ[F] (U → F)` is bijective. -/
private theorem exists_finset_bijective_restrict {F : Type*} [Field F] {X : Type*} [Finite X]
    (W : Submodule F (X → F)) :
    ∃ U : Finset X, U.card = Module.finrank F W ∧
      Function.Bijective (restrictSubspace W U) := by
  classical
  have := Fintype.ofFinite X
  rcases exists_linearIndependent F (Set.range (evalDual W)) with ⟨b, hb_sub, hb_span, hb_li⟩
  have hspan_top : Submodule.span F b = ⊤ := by
    rw [hb_span, span_range_evalDual]
  have hb_fin : b.Finite := (Set.finite_range (evalDual W)).subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  let pick : ∀ φ : b, X := fun φ => Classical.choose (hb_sub φ.2)
  have hpick : ∀ φ : b, evalDual W (pick φ) = φ.1 :=
    fun φ => Classical.choose_spec (hb_sub φ.2)
  have hpick_inj : Function.Injective pick := by
    intro φ₁ φ₂ h
    apply Subtype.ext
    rw [← hpick φ₁, ← hpick φ₂, h]
  let bFin : Finset (Module.Dual F W) := hb_fin.toFinset
  let U : Finset X := bFin.attach.image fun φ => pick ⟨φ.1, hb_fin.mem_toFinset.mp φ.2⟩
  have hU_card : U.card = bFin.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro φ₁ φ₂ h
      have h' := hpick_inj h
      exact Subtype.ext (congrArg (fun x : b => x.1) h')
  have hspan_U : Submodule.span F (Set.range (fun u : U => evalDual W u.1)) = ⊤ := by
    rw [eq_top_iff, ← hspan_top]
    refine Submodule.span_mono ?_
    intro φ hφ
    have hφ' : φ ∈ bFin := hb_fin.mem_toFinset.mpr hφ
    have hu : pick ⟨φ, hφ⟩ ∈ U :=
      Finset.mem_image.mpr ⟨⟨φ, hφ'⟩, Finset.mem_attach _ _, rfl⟩
    exact ⟨⟨pick ⟨φ, hφ⟩, hu⟩, hpick ⟨φ, hφ⟩⟩
  have hli_U : LinearIndependent F (fun u : U => evalDual W u.1) := by
    have hcard_eq : Fintype.card U = Fintype.card b := by
      let eB : bFin ≃ b :=
        { toFun := fun φ => ⟨φ.1, hb_fin.mem_toFinset.mp φ.2⟩
          invFun := fun φ => ⟨φ.1, hb_fin.mem_toFinset.mpr φ.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_coe, hU_card, ← Fintype.card_coe bFin]
      exact Fintype.card_congr eB
    let toB : U → b := fun u =>
      ⟨evalDual W u.1, by
        rcases Finset.mem_image.mp u.2 with ⟨φ, _, hφu⟩
        rw [← hφu, hpick]
        exact hb_fin.mem_toFinset.mp φ.2⟩
    have htoB_surj : Function.Surjective toB := by
      intro φ
      have hφ' : φ.1 ∈ bFin := hb_fin.mem_toFinset.mpr φ.2
      have hu : pick φ ∈ U :=
        Finset.mem_image.mpr ⟨⟨φ.1, hφ'⟩, Finset.mem_attach _ _, rfl⟩
      exact ⟨⟨pick φ, hu⟩, Subtype.ext (hpick φ)⟩
    have htoB_bij : Function.Bijective toB :=
      (Fintype.bijective_iff_surjective_and_card toB).mpr ⟨htoB_surj, hcard_eq⟩
    let e : U ≃ b := Equiv.ofBijective toB htoB_bij
    have hcomp : (fun u : U => evalDual W u.1) = ((↑) : b → Module.Dual F W) ∘ e := by
      funext u; rfl
    rw [hcomp]
    exact hb_li.comp e e.injective
  let bas : Module.Basis U F (Module.Dual F W) := Module.Basis.mk hli_U (le_of_eq hspan_U.symm)
  have hcardW : U.card = Module.finrank F W := by
    calc
      U.card = Fintype.card U := (Fintype.card_coe U).symm
      _ = Module.finrank F (Module.Dual F W) := (Module.finrank_eq_card_basis bas).symm
      _ = Module.finrank F W := Subspace.dual_finrank_eq
  have hinj : Function.Injective (restrictSubspace W U) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvU : ∀ u : U, evalDual W u.1 v = 0 := fun u => congrFun hv u
    have hvAll : ∀ φ : Module.Dual F W, φ v = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span F (Set.range (fun u : U => evalDual W u.1)) := by
        rw [hspan_U]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨u, rfl⟩; exact hvU u
      · simp
      · intro ψ₁ ψ₂ _ _ h₁ h₂; simp [h₁, h₂]
      · intro c ψ _ hψ; simp [hψ]
    apply Subtype.ext
    ext x
    exact hvAll (evalDual W x)
  have hfinrank : Module.finrank F W = Module.finrank F (U → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcardW]
  have hsurj : Function.Surjective (restrictSubspace W U) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  exact ⟨U, hcardW, hinj, hsurj⟩

/-- Every subspace `W ≤ (X → F)` of dimension `m` contains a function equal to `1` on a subset
`S ⊆ X` of cardinality `m`. -/
theorem exists_full_support_in_subspace
    {F : Type*} [Field F] {X : Type*} [Finite X]
    (W : Submodule F (X → F)) {m : ℕ} (hW : Module.finrank F W = m) :
    ∃ (S : Finset X) (v : X → F),
      S.card = m ∧ v ∈ W ∧ ∀ x ∈ S, v x = 1 := by
  rcases exists_finset_bijective_restrict W with ⟨S, hScard, _, hsurj⟩
  rcases hsurj (fun _ => (1 : F)) with ⟨v, hv⟩
  refine ⟨S, v.1, hScard.trans hW, v.2, fun x hx => ?_⟩
  exact congrFun hv ⟨x, hx⟩

/-- Given a linearly independent family `A : Fin r → (X → F)` on a finite set `X`, there exist a
subset `U ⊆ X` of cardinality `r` and dual functions `Astar : Fin r → (X → F)` supported in `U`
satisfying `∑ x, Astar i x * A j x = δ_{ij}` (Section 2). -/
theorem exists_dual_family_supported
    {F : Type*} [Field F] {X : Type*} [Fintype X]
    {r : ℕ} (A : Fin r → (X → F)) (hA : LinearIndependent F A) :
    ∃ (U : Finset X) (Astar : Fin r → (X → F)),
      U.card = r ∧
      (∀ i x, x ∉ U → Astar i x = 0) ∧
      (∀ i j, ∑ x : X, Astar i x * A j x = if i = j then 1 else 0) := by
  classical
  let W : Submodule F (X → F) := Submodule.span F (Set.range A)
  let bA : Module.Basis (Fin r) F W := Module.Basis.span hA
  have hdimW : Module.finrank F W = r := by
    rw [Module.finrank_eq_card_basis bA, Fintype.card_fin]
  rcases exists_finset_bijective_restrict W with ⟨U, hUcard, hbij⟩
  let eW : W ≃ₗ[F] (U → F) := LinearEquiv.ofBijective (restrictSubspace W U) hbij
  let ψ : Fin r → (U → F) →ₗ[F] F :=
    fun i => (LinearMap.proj i).comp (bA.equivFun.toLinearMap.comp eW.symm.toLinearMap)
  let Astar : Fin r → (X → F) :=
    fun i x => if hx : x ∈ U then ψ i (Pi.single ⟨x, hx⟩ (1 : F)) else 0
  refine ⟨U, Astar, hUcard.trans hdimW, ?_, ?_⟩
  · intro i x hx
    simp [Astar, hx]
  · intro i j
    have hsumU : ∑ x : X, Astar i x * A j x =
        ∑ u : U, ψ i (Pi.single u (1 : F)) * A j u.1 := by
      calc
        ∑ x : X, Astar i x * A j x
            = ∑ x ∈ U, Astar i x * A j x := by
              refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
              intro x _ hx
              simp [Astar, hx]
        _ = ∑ u : U, Astar i u.1 * A j u.1 := (Finset.sum_coe_sort U _).symm
        _ = ∑ u : U, ψ i (Pi.single u (1 : F)) * A j u.1 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              simp [Astar, u.2]
    have hrestrict : eW (bA j) = ∑ u : U, A j u.1 • Pi.single u (1 : F) := by
      ext u
      have hbAj : (bA j).1 = A j := congrArg Subtype.val (Module.Basis.span_apply hA j)
      change (bA j).1 u.1 = (∑ v : U, A j v.1 • Pi.single v (1 : F)) u
      rw [hbAj]
      simp [Finset.sum_apply, Pi.single_apply]
    have hψ_eval : ψ i (eW (bA j)) = if i = j then 1 else 0 := by
      have h1 : ψ i (eW (bA j)) = bA.equivFun (bA j) i := by simp [ψ]
      rw [h1, bA.equivFun_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hsumU, ← hψ_eval, hrestrict, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

/-- Given `A : Fin r → (X → F)` and `B : X → F` outside the linear span of `A`, there exist a
subset `U ⊆ X` of cardinality at most `r + 1` and a function `u : X → F` supported in `U` that
annihilates every `A i` and satisfies `∑ x, u x * B x = 1` (Section 2). -/
theorem exists_annihilator_supported
    {F : Type*} [Field F] {X : Type*} [Fintype X]
    {r : ℕ} (A : Fin r → (X → F)) (B : X → F)
    (hB : B ∉ Submodule.span F (Set.range A)) :
    ∃ (U : Finset X) (u : X → F),
      U.card ≤ r + 1 ∧
      (∀ x, x ∉ U → u x = 0) ∧
      (∀ i, ∑ x : X, u x * A i x = 0) ∧
      ∑ x : X, u x * B x = 1 := by
  classical
  rcases exists_linearIndependent F (Set.range A) with ⟨t, ht_sub, ht_span, ht_li⟩
  have ht_fin : t.Finite := (Set.finite_range A).subset ht_sub
  let tFin : Finset (X → F) := ht_fin.toFinset
  have ht_card_le : tFin.card ≤ r := by
    have hsub : tFin ⊆ Finset.univ.image A := by
      intro f hf
      rcases ht_sub (ht_fin.mem_toFinset.mp hf) with ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    calc
      tFin.card ≤ (Finset.univ.image A).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Fintype.card_fin r
  let m : ℕ := tFin.card
  let e : Fin m ≃ tFin := tFin.equivFin.symm
  let C0 : Fin m → (X → F) := fun k => (e k).1
  have hC0_range : Set.range C0 = t := by
    ext f
    constructor
    · rintro ⟨k, rfl⟩
      exact ht_fin.mem_toFinset.mp (e k).2
    · intro hf
      let x : tFin := ⟨f, ht_fin.mem_toFinset.mpr hf⟩
      refine ⟨e.symm x, ?_⟩
      simp [C0, x]
  have hC0_li : LinearIndependent F C0 := by
    let e' : Fin m ≃ t :=
      { toFun := fun k => ⟨(e k).1, ht_fin.mem_toFinset.mp (e k).2⟩
        invFun := fun f => e.symm ⟨f.1, ht_fin.mem_toFinset.mpr f.2⟩
        left_inv := fun k => by simp
        right_inv := fun f => by ext; simp }
    have hcomp : C0 = ((↑) : t → (X → F)) ∘ e' := by funext k; rfl
    rw [hcomp]
    exact ht_li.comp e' e'.injective
  let C : Fin (m + 1) → (X → F) := Fin.snoc C0 B
  have hC_li : LinearIndependent F C := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ k : Fin m, c k.castSucc • C0 k) + c (Fin.last m) • B = 0 := by
      simpa [C, Fin.sum_univ_castSucc] using hc
    have hlast : c (Fin.last m) = 0 := by
      by_contra hne
      have hBmem : B ∈ Submodule.span F (Set.range A) := by
        rw [← ht_span, ← hC0_range]
        have hBeq : B = -(c (Fin.last m))⁻¹ • ∑ k : Fin m, c k.castSucc • C0 k := by
          have h1 : c (Fin.last m) • B = -(∑ k : Fin m, c k.castSucc • C0 k) :=
            eq_neg_of_add_eq_zero_right hsplit
          calc
            B = (c (Fin.last m))⁻¹ • (c (Fin.last m) • B) := by rw [inv_smul_smul₀ hne]
            _ = (c (Fin.last m))⁻¹ • (-(∑ k : Fin m, c k.castSucc • C0 k)) := by rw [h1]
            _ = -(c (Fin.last m))⁻¹ • ∑ k : Fin m, c k.castSucc • C0 k := by
              rw [smul_neg, neg_smul]
        rw [hBeq]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact hB hBmem
    have hc0 : ∀ k : Fin m, c k.castSucc = 0 := by
      rw [hlast, zero_smul, add_zero] at hsplit
      exact (Fintype.linearIndependent_iff.mp hC0_li) (fun k => c k.castSucc) hsplit
    intro i
    refine Fin.lastCases hlast hc0 i
  rcases exists_dual_family_supported C hC_li with ⟨U, Cstar, hUcard, hsupp, hdual⟩
  let u : X → F := Cstar (Fin.last m)
  refine ⟨U, u, ?_, ?_, ?_, ?_⟩
  · omega
  · intro x hx; exact hsupp (Fin.last m) x hx
  · intro i
    have hAi_mem : A i ∈ Submodule.span F (Set.range C0) := by
      rw [hC0_range, ht_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hAi_mem
    · rintro _ ⟨k, rfl⟩
      have hne : Fin.last m ≠ k.castSucc := Fin.ne_of_gt k.is_lt
      have hk := hdual (Fin.last m) k.castSucc
      simpa [u, C, hne] using hk
    · simp
    · intro f g _ _ hf hg
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf, hg, add_zero]
    · intro a f _ hf
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ x : X, u x * (a * f x) = ∑ x : X, a * (u x * f x) := by
          refine Finset.sum_congr rfl fun x _ => by ring
        _ = a * ∑ x : X, u x * f x := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hf, mul_zero]
  · have hlast := hdual (Fin.last m) (Fin.last m)
    simpa [u, C] using hlast

end DualFamilies

section NaslundLemma

/-- Construct the bipartition `{J, s \ J}` of `s` from a proper nonempty subset `J ⊆ s`. -/
private def bipartitionOfSubset {ι : Type*} [DecidableEq ι] {s J : Finset ι}
    (hJs : J ⊆ s) (hJne : J.Nonempty) (hcomp : (s \ J).Nonempty) : Finpartition s where
  parts := {J, s \ J}
  supIndep := by
    have hne : J ≠ s \ J := by
      intro h
      rcases hJne with ⟨a, ha⟩
      exact (Finset.mem_sdiff.mp (h ▸ ha)).2 ha
    rw [Finset.supIndep_pair hne]
    exact Finset.disjoint_sdiff
  sup_parts := by
    rw [Finset.sup_insert, Finset.sup_singleton]
    exact Finset.union_sdiff_of_subset hJs
  bot_notMem := by
    simp [Finset.bot_eq_empty, hJne.ne_empty.symm, hcomp.ne_empty.symm]

private theorem bipartitionOfSubset_mem_R_pr {ι : Type*} [DecidableEq ι] {s J : Finset ι}
    (hJs : J ⊆ s) (hJne : J.Nonempty) (hcomp : (s \ J).Nonempty) :
    bipartitionOfSubset hJs hJne hcomp ∈ R_pr s := by
  have hne : J ≠ s \ J := by
    intro h
    rcases hJne with ⟨a, ha⟩
    exact (Finset.mem_sdiff.mp (h ▸ ha)).2 ha
  rw [mem_R_pr]
  change ({J, s \ J} : Finset (Finset ι)).card = 2
  exact Finset.card_pair hne

/-- A tensor of `R_pr s`-rank at most `1` factors across `{J, s \ J}` for a proper subset `J ⊆ s`
containing any prescribed coordinate `j₀ ∈ s`. -/
private theorem exists_bipartition_factor_of_hasRRankOne_R_pr
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {j₀ : ι} (hj₀ : j₀ ∈ s)
    {F : Type*} [CommMonoid F] {α : Type*} {T : Tensor (fun _ => α) F s}
    (hT : HasRRankOne (R_pr s) T) :
    ∃ (J : Finset ι) (hJs : J ⊆ s), j₀ ∈ J ∧ J ≠ s ∧
      ∃ (g : Tensor (fun _ => α) F J) (h : Tensor (fun _ => α) F (s \ J)),
        ∀ x, T x = g (restrict (X := fun _ => α) hJs x) *
          h (restrict (X := fun _ => α) Finset.sdiff_subset x) := by
  rw [hasRRankOne_def] at hT
  rcases hT with ⟨P, hPR, hP⟩
  rw [mem_R_pr] at hPR
  rw [hasPartRankOne_def] at hP
  rcases hP with ⟨a, ha⟩
  rcases P.exists_mem hj₀ with ⟨J, hJparts, hj₀J⟩
  have hJs : J ⊆ s := P.subset hJparts
  have herase_card : (P.parts.erase J).card = 1 := by
    rw [Finset.card_erase_of_mem hJparts, hPR]
  rcases Finset.card_eq_one.mp herase_card with ⟨K, hKerase⟩
  have hKparts : K ∈ P.parts := by
    have : K ∈ P.parts.erase J := by rw [hKerase]; exact Finset.mem_singleton_self K
    exact Finset.mem_of_mem_erase this
  have hJK : J ≠ K := by
    intro h
    have : J ∈ P.parts.erase J := by rw [hKerase, h]; exact Finset.mem_singleton_self K
    exact (Finset.notMem_erase J P.parts) this
  have hPparts : P.parts = {J, K} := by
    rw [← Finset.insert_erase hJparts, hKerase]
  have hdisj : Disjoint J K := P.disjoint hJparts hKparts hJK
  have hunion : J ∪ K = s := by
    have hsup := P.sup_parts
    rw [hPparts, Finset.sup_insert, Finset.sup_singleton] at hsup
    exact hsup
  have hKeq : K = s \ J := by
    ext x
    rw [← hunion, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hx
      exact ⟨Or.inr hx, Finset.disjoint_right.mp hdisj hx⟩
    · rintro ⟨hx | hx, hnot⟩
      · exact absurd hx hnot
      · exact hx
  have hKne : K.Nonempty := P.nonempty_of_mem_parts hKparts
  have hJne_s : J ≠ s := by
    intro h
    rcases hKne with ⟨x, hx⟩
    have hx' : x ∈ s \ J := hKeq ▸ hx
    rw [h, Finset.sdiff_self] at hx'
    exact Finset.notMem_empty x hx'
  let g : Tensor (fun _ => α) F J := a ⟨J, hJparts⟩
  let h : Tensor (fun _ => α) F (s \ J) :=
    fun y => a ⟨K, hKparts⟩ (fun j => y ⟨j.1, hKeq ▸ j.2⟩)
  refine ⟨J, hJs, hj₀J, hJne_s, g, h, fun x => ?_⟩
  rw [ha x]
  have hprod :
      (∏ L : P.parts, a L (restrict (X := fun _ => α) (P.subset L.2) x)) =
        a ⟨J, hJparts⟩ (restrict (X := fun _ => α) (P.subset hJparts) x) *
          a ⟨K, hKparts⟩ (restrict (X := fun _ => α) (P.subset hKparts) x) := by
    let pJ : P.parts := ⟨J, hJparts⟩
    let pK : P.parts := ⟨K, hKparts⟩
    have hpne : pJ ≠ pK := fun heq => hJK (congrArg Subtype.val heq)
    have huniv : (Finset.univ : Finset P.parts) = {pJ, pK} := by
      ext L
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hL : L.1 ∈ ({J, K} : Finset (Finset ι)) := hPparts ▸ L.2
      rcases Finset.mem_insert.mp hL with hL1 | hL2
      · exact Or.inl (Subtype.ext hL1)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hL2))
    rw [huniv, Finset.prod_pair hpne]
  rw [hprod]
  congr 1
  congr 1
  funext j
  simp [restrict_apply]

/-- A product of two tensors on complementary proper nonempty subsets `J` and `s \ J` has
`R_pr s`-rank at most `1`. -/
private theorem hasRRankOne_R_pr_of_bipartition
    {ι : Type*} [DecidableEq ι] {s J : Finset ι} (hJs : J ⊆ s)
    (hJne : J.Nonempty) (hcomp : (s \ J).Nonempty)
    {F : Type*} [CommMonoid F] {α : Type*}
    (g : Tensor (fun _ => α) F J) (h : Tensor (fun _ => α) F (s \ J)) :
    HasRRankOne (R_pr s) (X := fun _ => α) (fun x =>
      g (restrict (X := fun _ => α) hJs x) *
        h (restrict (X := fun _ => α) Finset.sdiff_subset x)) := by
  let P := bipartitionOfSubset hJs hJne hcomp
  rw [hasRRankOne_def]
  refine ⟨P, bipartitionOfSubset_mem_R_pr hJs hJne hcomp, ?_⟩
  rw [hasPartRankOne_def]
  have hne : J ≠ s \ J := by
    intro heq
    rcases hJne with ⟨a, ha⟩
    exact (Finset.mem_sdiff.mp (heq ▸ ha)).2 ha
  let a : ∀ L : P.parts, Tensor (fun _ => α) F L.1 := fun L z =>
    if hL : L.1 = J then g (fun j => z ⟨j.1, by rw [hL]; exact j.2⟩)
    else h (fun j => z ⟨j.1, by
      have hmem : L.1 ∈ ({J, s \ J} : Finset (Finset ι)) := L.2
      have hLC : L.1 = s \ J := by
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact absurd h1 hL
        · exact Finset.mem_singleton.mp h2
      rw [hLC]
      exact j.2⟩)
  refine ⟨a, fun x => ?_⟩
  have hJmem : J ∈ P.parts := Finset.mem_insert_self J {s \ J}
  have hCmem : s \ J ∈ P.parts :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self (s \ J))
  let pJ : P.parts := ⟨J, hJmem⟩
  let pC : P.parts := ⟨s \ J, hCmem⟩
  have hpne : pJ ≠ pC := fun heq => hne (congrArg Subtype.val heq)
  have huniv : (Finset.univ : Finset P.parts) = {pJ, pC} := by
    ext L
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hL : L.1 ∈ ({J, s \ J} : Finset (Finset ι)) := L.2
    rcases Finset.mem_insert.mp hL with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
  rw [huniv, Finset.prod_pair hpne]
  have h1 : a pJ (restrict (X := fun _ => α) (P.subset hJmem) x) =
      g (restrict (X := fun _ => α) hJs x) := by
    simp only [a, pJ, ↓reduceDIte]
  have h2 : a pC (restrict (X := fun _ => α) (P.subset hCmem) x) =
      h (restrict (X := fun _ => α) Finset.sdiff_subset x) := by
    simp only [a, pC, hne.symm, ↓reduceDIte]
  rw [h1, h2]

/-- Extend a coordinate tuple on `s.erase j₀` by assigning `a` to coordinate `j₀`. -/
private def extendAt {ι : Type*} [DecidableEq ι] {s : Finset ι} {j₀ : ι} {α : Type*}
    (y : ∀ _ : ↥(s.erase j₀), α) (a : α) : ∀ _ : s, α :=
  fun j => if hj : j.1 = j₀ then a else y ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩

/-- Contracting `deltaId F s` against `v : α → F` along `j₀` and restricting the remaining
coordinates to `S` (on which `v` equals `1`) reproduces `deltaId F (α := ↥S) (s.erase j₀)`. -/
private theorem sum_contract_deltaId {ι : Type*} [DecidableEq ι] {s : Finset ι} {j₀ : ι}
    (hj₀ : j₀ ∈ s) (hs' : (s.erase j₀).Nonempty)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {v : α → F} (hvS : ∀ a ∈ S, v a = 1)
    (y : ∀ _ : ↥(s.erase j₀), ↥S) :
    ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) (fun j => (y j).1) a) =
      deltaId F (α := ↥S) (s.erase j₀) y := by
  let y' : ∀ _ : ↥(s.erase j₀), α := fun j => (y j).1
  by_cases hy : ∀ i j : ↥(s.erase j₀), y i = y j
  · rcases hs' with ⟨j₁, hj₁⟩
    let a₀ : ↥S := y ⟨j₁, hj₁⟩
    have hy_eq : ∀ j : ↥(s.erase j₀), y' j = a₀.1 := fun j =>
      congrArg Subtype.val (hy j ⟨j₁, hj₁⟩)
    have hiff : ∀ a : α,
        (∀ i j : s, extendAt (j₀ := j₀) y' a i = extendAt (j₀ := j₀) y' a j) ↔ a = a₀.1 := by
      intro a
      constructor
      · intro hall
        have hcmp := hall ⟨j₀, hj₀⟩ ⟨j₁, Finset.mem_of_mem_erase hj₁⟩
        have hj₁ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁).1
        simp only [extendAt, ↓reduceDIte, hj₁ne] at hcmp
        exact hcmp.trans (hy_eq ⟨j₁, hj₁⟩)
      · rintro rfl i j
        have heval : ∀ l : s, extendAt (j₀ := j₀) y' a₀.1 l = a₀.1 := by
          intro l
          by_cases hl : l.1 = j₀
          · simp [extendAt, hl]
          · simp [extendAt, hl, hy_eq]
        rw [heval i, heval j]
    calc
      ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) y' a)
          = ∑ a : α, if a = a₀.1 then v a else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [deltaId_apply]
            by_cases ha : a = a₀.1
            · rw [ite_eq_left_iff.mpr fun h => absurd ((hiff a).mpr ha) h,
                  ite_eq_left_iff.mpr fun h => absurd ha h, mul_one]
            · rw [ite_eq_right_iff.mpr fun h => absurd ((hiff a).mp h) ha,
                  ite_eq_right_iff.mpr fun h => absurd h ha, mul_zero]
      _ = v a₀.1 := by simp
      _ = 1 := hvS a₀.1 a₀.2
      _ = deltaId F (α := ↥S) (s.erase j₀) y := by
            rw [deltaId_apply]
            symm
            exact ite_eq_left_iff.mpr fun h => absurd hy h
  · have hzero : ∀ a : α, deltaId F s (extendAt (j₀ := j₀) y' a) = 0 := by
      intro a
      rw [deltaId_apply]
      refine ite_eq_right_iff.mpr fun hall => False.elim ?_
      apply hy
      intro i j
      have hi_ne : i.1 ≠ j₀ := (Finset.mem_erase.mp i.2).1
      have hj_ne : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
      have hcmp := hall ⟨i.1, Finset.mem_of_mem_erase i.2⟩ ⟨j.1, Finset.mem_of_mem_erase j.2⟩
      simp only [extendAt, hi_ne, hj_ne, ↓reduceDIte] at hcmp
      exact Subtype.ext hcmp
    calc
      ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) y' a)
          = ∑ a : α, (0 : F) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hzero a, mul_zero]
      _ = 0 := by simp
      _ = deltaId F (α := ↥S) (s.erase j₀) y := by
            rw [deltaId_apply]
            symm
            exact ite_eq_right_iff.mpr fun h => absurd h hy

/-- Auxiliary inductive form of Naslund's Lemma 11 parameterized by `n = |s| - 2`. -/
private theorem hasRRankLe_R_pr_deltaId_ge_aux
    {ι : Type*} [DecidableEq ι] {F : Type*} [Field F] :
    ∀ (n : ℕ) (s : Finset ι), s.card = n + 2 →
      ∀ {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ},
        HasRRankLe (R_pr s) k (deltaId F (α := α) s) → Fintype.card α ≤ k := by
  intro n
  induction n with
  | zero =>
    intro s hs α _ _ k hk
    rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨j₀, hj₀⟩
    let s' : Finset ι := s.erase j₀
    have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₀]; omega)
    rw [hasRRankLe_def] at hk
    rcases hk with ⟨f, hf_rank, hsum⟩
    have hfac : ∀ i : Fin k, ∃ (J : Finset ι) (hJs : J ⊆ s), j₀ ∈ J ∧ J ≠ s ∧
        ∃ (g : Tensor (fun _ => α) F J) (h : Tensor (fun _ => α) F (s \ J)),
          ∀ x, f i x = g (restrict (X := fun _ => α) hJs x) *
            h (restrict (X := fun _ => α) Finset.sdiff_subset x) :=
      fun i => exists_bipartition_factor_of_hasRRankOne_R_pr hj₀ (hf_rank i)
    choose J hJs hj₀J hJne g h hf using hfac
    have hJeq : ∀ i : Fin k, J i = {j₀} := by
      intro i
      have hlt : (J i).card < s.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hJs i, hJne i⟩)
      have hge : 1 ≤ (J i).card := Finset.card_pos.mpr ⟨j₀, hj₀J i⟩
      rcases Finset.card_eq_one.mp (by omega : (J i).card = 1) with ⟨x, hx⟩
      have hx0 : j₀ = x := Finset.mem_singleton.mp (hx ▸ hj₀J i)
      rw [hx, hx0]
    let L : (α → F) →ₗ[F] (Fin k → F) :=
      { toFun := fun v i => ∑ a : α, v a * g i (fun _ => a)
        map_add' := fun v w => by
          ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          calc
            ∑ a : α, c * v a * g i (fun _ => a)
                = ∑ a : α, c * (v a * g i (fun _ => a)) :=
                  Finset.sum_congr rfl fun a _ => by ring
            _ = c * ∑ a : α, v a * g i (fun _ => a) := (Finset.mul_sum _ _ _).symm }
    have hdim_bound : Fintype.card α ≤ Module.finrank F (LinearMap.ker L) + k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hrange : Module.finrank F (LinearMap.range L) ≤ k := by
        calc
          Module.finrank F (LinearMap.range L)
              ≤ Module.finrank F (Fin k → F) := Submodule.finrank_le _
          _ = k := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hdom : Module.finrank F (α → F) = Fintype.card α :=
        Module.finrank_fintype_fun_eq_card F
      omega
    rcases exists_full_support_in_subspace (LinearMap.ker L) rfl with ⟨S, v, hScard, hvW, hvS⟩
    have hSempty : S = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨a₀, ha₀⟩
      let y : ∀ _ : ↥s', ↥S := fun _ => ⟨a₀, ha₀⟩
      let y' : ∀ _ : ↥s', α := fun _ => a₀
      have hrhs : ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) y' a) = 1 := by
        rw [sum_contract_deltaId hj₀ hs'_ne hvS y, deltaId_apply]
        exact ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h
      have hlhs : ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) y' a) = 0 := by
        calc
          ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) y' a)
              = ∑ a : α, ∑ i : Fin k, v a * f i (extendAt (j₀ := j₀) y' a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hsum, Finset.sum_apply, Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a) := Finset.sum_comm
          _ = ∑ i : Fin k, (0 : F) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                let yC : ∀ _ : ↥(s \ J i), α := fun j =>
                  y' ⟨j.1, Finset.mem_erase.mpr
                    ⟨fun hj => (Finset.mem_sdiff.mp j.2).2 (hj ▸ hj₀J i),
                      (Finset.mem_sdiff.mp j.2).1⟩⟩
                have hterm : ∀ a : α,
                    f i (extendAt (j₀ := j₀) y' a) = g i (fun _ => a) * h i yC := by
                  intro a
                  rw [hf i]
                  congr 1
                  · congr 1
                    funext j
                    have hj0 : j.1 = j₀ := Finset.mem_singleton.mp (hJeq i ▸ j.2)
                    simp [restrict_apply, extendAt, hj0]
                  · congr 1
                    funext j
                    have hjne : j.1 ≠ j₀ := fun hj =>
                      (Finset.mem_sdiff.mp j.2).2 (hj ▸ hj₀J i)
                    simp [restrict_apply, extendAt, hjne, yC]
                calc
                  ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a)
                      = ∑ a : α, (v a * g i (fun _ => a)) * h i yC :=
                        Finset.sum_congr rfl fun a _ => by rw [hterm a, mul_assoc]
                  _ = (∑ a : α, v a * g i (fun _ => a)) * h i yC :=
                        (Finset.sum_mul _ _ _).symm
                  _ = 0 := by
                        have h0 : ∑ a : α, v a * g i (fun _ => a) = 0 :=
                          congrFun (LinearMap.mem_ker.mp hvW) i
                        rw [h0, zero_mul]
          _ = 0 := by simp
      exact zero_ne_one (hlhs.symm.trans hrhs)
    have hWzero : Module.finrank F (LinearMap.ker L) = 0 := by
      rw [← hScard, hSempty, Finset.card_empty]
    omega
  | succ n ih =>
    intro s hs α _ _ k hk
    rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨j₀, hj₀⟩
    let s' : Finset ι := s.erase j₀
    have hs'_card : s'.card = n + 2 := by
      rw [Finset.card_erase_of_mem hj₀, hs]; omega
    have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
    rw [hasRRankLe_def] at hk
    rcases hk with ⟨f, hf_rank, hsum⟩
    have hfac : ∀ i : Fin k, ∃ (J : Finset ι) (hJs : J ⊆ s), j₀ ∈ J ∧ J ≠ s ∧
        ∃ (g : Tensor (fun _ => α) F J) (h : Tensor (fun _ => α) F (s \ J)),
          ∀ x, f i x = g (restrict (X := fun _ => α) hJs x) *
            h (restrict (X := fun _ => α) Finset.sdiff_subset x) :=
      fun i => exists_bipartition_factor_of_hasRRankOne_R_pr hj₀ (hf_rank i)
    choose J hJs hj₀J hJne g h hf using hfac
    let I₀ : Finset (Fin k) := Finset.univ.filter fun i => J i = {j₀}
    let I₁ : Finset (Fin k) := Finset.univ.filter fun i => J i ≠ {j₀}
    have hIcard : I₀.card + I₁.card = k := by
      have hdisj : Disjoint I₀ I₁ := by
        rw [Finset.disjoint_left]
        intro i hi0 hi1
        exact (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi0).2
      have hunion : I₀ ∪ I₁ = Finset.univ := by
        ext i
        simp [I₀, I₁, em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    let L : (α → F) →ₗ[F] (I₀ → F) :=
      { toFun := fun v i => ∑ a : α, v a * g i.1 (fun _ => a)
        map_add' := fun v w => by
          ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          calc
            ∑ a : α, c * v a * g i.1 (fun _ => a)
                = ∑ a : α, c * (v a * g i.1 (fun _ => a)) :=
                  Finset.sum_congr rfl fun a _ => by ring
            _ = c * ∑ a : α, v a * g i.1 (fun _ => a) := (Finset.mul_sum _ _ _).symm }
    have hdim_bound : Fintype.card α ≤ Module.finrank F (LinearMap.ker L) + I₀.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hrange : Module.finrank F (LinearMap.range L) ≤ I₀.card := by
        calc
          Module.finrank F (LinearMap.range L)
              ≤ Module.finrank F (I₀ → F) := Submodule.finrank_le _
          _ = I₀.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      have hdom : Module.finrank F (α → F) = Fintype.card α :=
        Module.finrank_fintype_fun_eq_card F
      omega
    rcases exists_full_support_in_subspace (LinearMap.ker L) rfl with ⟨S, v, hScard, hvW, hvS⟩
    have hcontract_rank : HasRRankLe (R_pr s') I₁.card (deltaId F (α := ↥S) s') := by
      let e₁ : Fin I₁.card ≃ I₁ := I₁.equivFin.symm
      let f' : Fin I₁.card → Tensor (fun _ => ↥S) F s' := fun idx y =>
        ∑ a : α, v a * f (e₁ idx).1 (extendAt (j₀ := j₀) (fun j => (y j).1) a)
      rw [hasRRankLe_def]
      refine ⟨f', ?_, ?_⟩
      · intro idx
        let i : Fin k := (e₁ idx).1
        have hiI₁ : J i ≠ {j₀} := (Finset.mem_filter.mp (e₁ idx).2).2
        let J' : Finset ι := (J i).erase j₀
        have hJ's' : J' ⊆ s' := Finset.erase_subset_erase j₀ (hJs i)
        have hJ'ne : J'.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hiI₁
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have hx' : x ∈ J' := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hempty] at hx'
            exact Finset.notMem_empty x hx'
          · rintro rfl; exact hj₀J i
        have hsdiff_eq : s' \ J' = s \ J i := by
          ext x
          simp only [s', J', Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hxne, hxs⟩, hnot⟩
            exact ⟨hxs, fun hxJ => hnot ⟨hxne, hxJ⟩⟩
          · rintro ⟨hxs, hxJ⟩
            exact ⟨⟨fun h => hxJ (h ▸ hj₀J i), hxs⟩, fun h => hxJ h.2⟩
        have hcomp_ne : (s' \ J').Nonempty := by
          rw [hsdiff_eq]
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hJne i (Finset.Subset.antisymm (hJs i) hempty)
        let g' : Tensor (fun _ => ↥S) F J' := fun w =>
          ∑ a : α, v a * g i (fun j =>
            if hj : j.1 = j₀ then a else (w ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩).1)
        let h' : Tensor (fun _ => ↥S) F (s' \ J') := fun z =>
          h i (fun j => (z ⟨j.1, hsdiff_eq.symm ▸ j.2⟩).1)
        have hfeq : f' idx = fun y =>
            g' (restrict (X := fun _ => ↥S) hJ's' y) *
              h' (restrict (X := fun _ => ↥S) Finset.sdiff_subset y) := by
          funext y
          change ∑ a : α, v a * f i (extendAt (j₀ := j₀) (fun j => (y j).1) a) = _
          have hterm : ∀ a : α,
              f i (extendAt (j₀ := j₀) (fun j => (y j).1) a) =
                g i (fun j => if hj : j.1 = j₀ then a
                  else (y ⟨j.1, Finset.mem_erase.mpr ⟨hj, hJs i j.2⟩⟩).1) *
                h' (restrict (X := fun _ => ↥S) Finset.sdiff_subset y) := by
            intro a
            rw [hf i]
            congr 1
            · congr 1
              funext j
              by_cases hj : j.1 = j₀ <;> simp [restrict_apply, extendAt, hj]
            · congr 1
              funext j
              have hjne : j.1 ≠ j₀ := fun hj =>
                (Finset.mem_sdiff.mp j.2).2 (hj ▸ hj₀J i)
              simp [restrict_apply, extendAt, hjne]
          calc
            ∑ a : α, v a * f i (extendAt (j₀ := j₀) (fun j => (y j).1) a)
                = ∑ a : α, (v a * g i (fun j => if hj : j.1 = j₀ then a
                    else (y ⟨j.1, Finset.mem_erase.mpr ⟨hj, hJs i j.2⟩⟩).1)) *
                    h' (restrict (X := fun _ => ↥S) Finset.sdiff_subset y) :=
                  Finset.sum_congr rfl fun a _ => by rw [hterm a, mul_assoc]
            _ = (∑ a : α, v a * g i (fun j => if hj : j.1 = j₀ then a
                    else (y ⟨j.1, Finset.mem_erase.mpr ⟨hj, hJs i j.2⟩⟩).1)) *
                    h' (restrict (X := fun _ => ↥S) Finset.sdiff_subset y) :=
                  (Finset.sum_mul _ _ _).symm
            _ = g' (restrict (X := fun _ => ↥S) hJ's' y) *
                  h' (restrict (X := fun _ => ↥S) Finset.sdiff_subset y) := by
                  congr 1
                  refine Finset.sum_congr rfl fun a _ => ?_
                  congr 1
                  congr 1
                  funext j
                  by_cases hj : j.1 = j₀ <;> simp [restrict_apply, hj]
        rw [hfeq]
        exact hasRRankOne_R_pr_of_bipartition hJ's' hJ'ne hcomp_ne g' h'
      · funext y
        rw [Finset.sum_apply, ← sum_contract_deltaId hj₀ hs'_ne hvS y]
        let y' : ∀ _ : ↥s', α := fun j => (y j).1
        calc
          ∑ a : α, v a * deltaId F s (extendAt (j₀ := j₀) y' a)
              = ∑ a : α, ∑ i : Fin k, v a * f i (extendAt (j₀ := j₀) y' a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hsum, Finset.sum_apply, Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a) := Finset.sum_comm
          _ = (∑ i ∈ I₀, ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a)) +
              (∑ i ∈ I₁, ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a)) := by
                exact (Finset.sum_filter_add_sum_filter_not
                  (s := (Finset.univ : Finset (Fin k)))
                  (p := fun i => J i = {j₀})
                  (f := fun i => ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a))).symm
          _ = 0 + ∑ i ∈ I₁, ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a) := by
                congr 1
                refine Finset.sum_eq_zero fun i hi => ?_
                have hJeq : J i = {j₀} := (Finset.mem_filter.mp hi).2
                let yC : ∀ _ : ↥(s \ J i), α := fun j =>
                  y' ⟨j.1, Finset.mem_erase.mpr
                    ⟨fun hj => (Finset.mem_sdiff.mp j.2).2 (hj ▸ hj₀J i),
                      (Finset.mem_sdiff.mp j.2).1⟩⟩
                have hterm : ∀ a : α,
                    f i (extendAt (j₀ := j₀) y' a) = g i (fun _ => a) * h i yC := by
                  intro a
                  rw [hf i]
                  congr 1
                  · congr 1
                    funext j
                    have hj0 : j.1 = j₀ := Finset.mem_singleton.mp (hJeq ▸ j.2)
                    simp [restrict_apply, extendAt, hj0]
                  · congr 1
                    funext j
                    have hjne : j.1 ≠ j₀ := fun hj =>
                      (Finset.mem_sdiff.mp j.2).2 (hj ▸ hj₀J i)
                    simp [restrict_apply, extendAt, hjne, yC]
                calc
                  ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a)
                      = ∑ a : α, (v a * g i (fun _ => a)) * h i yC :=
                        Finset.sum_congr rfl fun a _ => by rw [hterm a, mul_assoc]
                  _ = (∑ a : α, v a * g i (fun _ => a)) * h i yC :=
                        (Finset.sum_mul _ _ _).symm
                  _ = 0 := by
                        have h0 : ∑ a : α, v a * g i (fun _ => a) = 0 :=
                          congrFun (LinearMap.mem_ker.mp hvW) ⟨i, hi⟩
                        rw [h0, zero_mul]
          _ = ∑ i ∈ I₁, ∑ a : α, v a * f i (extendAt (j₀ := j₀) y' a) := zero_add _
          _ = ∑ i : I₁, ∑ a : α, v a * f i.1 (extendAt (j₀ := j₀) y' a) :=
                (Finset.sum_coe_sort I₁ _).symm
          _ = ∑ idx : Fin I₁.card, f' idx y :=
                (Fintype.sum_equiv e₁ _ _ (fun _ => rfl)).symm
    have hIH : Fintype.card ↥S ≤ I₁.card := ih s' hs'_card hcontract_rank
    rw [Fintype.card_coe] at hIH
    omega

/-- Naslund's Lemma 11 (rank-bound form): any partition-rank decomposition of the order-`|s|`
identity tensor `Δ_s` (for `|s| ≥ 2`) requires at least `|α|` terms. -/
theorem hasRRankLe_R_pr_deltaId_ge
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : HasRRankLe (R_pr s) k (deltaId F (α := α) s)) :
    Fintype.card α ≤ k := by
  exact hasRRankLe_R_pr_deltaId_ge_aux (s.card - 2) s (by omega) hk

/-- Every identity tensor `Δ_s` on a nonempty coordinate set `s` admits an `R`-rank decomposition
of length `|α|` for any nonempty family `R` of partitions of `s`. -/
private theorem hasRRankLe_deltaId_card
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {R : Finset (Finpartition s)} (hR : R.Nonempty)
    {F : Type*} [CommSemiring F] {α : Type*} [Fintype α] [DecidableEq α] :
    HasRRankLe R (Fintype.card α) (deltaId F (α := α) s) := by
  rcases hR with ⟨P, hPR⟩
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let f : Fin (Fintype.card α) → Tensor (fun _ => α) F s := fun i x =>
    ∏ J : P.parts, if ∀ j : J.1, x ⟨j.1, P.subset J.2 j.2⟩ = e i then (1 : F) else 0
  rw [hasRRankLe_def]
  refine ⟨f, ?_, ?_⟩
  · intro i
    rw [hasRRankOne_def]
    refine ⟨P, hPR, ?_⟩
    rw [hasPartRankOne_def]
    refine ⟨fun J z => if ∀ j : J.1, z j = e i then (1 : F) else 0, fun x => ?_⟩
    refine Finset.prod_congr rfl fun J _ => ?_
    simp [restrict_apply]
  · funext x
    rw [Finset.sum_apply, deltaId_apply]
    have hterm : ∀ i : Fin (Fintype.card α),
        f i x = if ∀ j : s, x j = e i then (1 : F) else 0 := by
      intro i
      dsimp only [f]
      by_cases hall : ∀ j : s, x j = e i
      · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
        refine Finset.prod_eq_one fun J _ => ?_
        have hJ : ∀ j : J.1, x ⟨j.1, P.subset J.2 j.2⟩ = e i := fun j =>
          hall ⟨j.1, P.subset J.2 j.2⟩
        exact ite_eq_left_iff.mpr fun h => absurd hJ h
      · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
        push Not at hall
        rcases hall with ⟨j, hjne⟩
        rcases P.exists_mem j.2 with ⟨J, hJparts, hjJ⟩
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨J, hJparts⟩) ?_
        exact ite_eq_right_iff.mpr fun hJall => False.elim (hjne (hJall ⟨j.1, hjJ⟩))
    calc
      (if ∀ i j : s, x i = x j then (1 : F) else 0)
          = ∑ a : α, if ∀ j : s, x j = a then (1 : F) else 0 := by
            by_cases hconst : ∀ i j : s, x i = x j
            · rcases hs with ⟨j₀, hj₀⟩
              let a₀ : α := x ⟨j₀, hj₀⟩
              have hiff : ∀ a : α, (∀ j : s, x j = a) ↔ a = a₀ := by
                intro a
                constructor
                · intro h; exact (h ⟨j₀, hj₀⟩).symm
                · rintro rfl j; exact hconst j ⟨j₀, hj₀⟩
              rw [ite_eq_left_iff.mpr fun h => absurd hconst h]
              symm
              calc
                ∑ a : α, (if ∀ j : s, x j = a then (1 : F) else 0)
                    = ∑ a : α, if a = a₀ then (1 : F) else 0 := by
                      refine Finset.sum_congr rfl fun a _ => ?_
                      by_cases ha : a = a₀
                      · rw [ite_eq_left_iff.mpr fun h => absurd ((hiff a).mpr ha) h,
                            ite_eq_left_iff.mpr fun h => absurd ha h]
                      · rw [ite_eq_right_iff.mpr fun h => absurd ((hiff a).mp h) ha,
                            ite_eq_right_iff.mpr fun h => absurd h ha]
                _ = 1 := by simp
            · rw [ite_eq_right_iff.mpr fun h => absurd h hconst]
              symm
              refine Finset.sum_eq_zero fun a _ => ?_
              refine ite_eq_right_iff.mpr fun hall => False.elim ?_
              apply hconst
              intro i j
              rw [hall i, hall j]
      _ = ∑ i : Fin (Fintype.card α), if ∀ j : s, x j = e i then (1 : F) else 0 :=
            (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ i : Fin (Fintype.card α), f i x :=
            Finset.sum_congr rfl fun i _ => (hterm i).symm

/-- For `|s| ≥ 2`, the family `R_pr s` of bipartitions of `s` is nonempty. -/
private theorem R_pr_nonempty {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card) :
    (R_pr s).Nonempty := by
  rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨j₀, hj₀⟩
  have hsub : ({j₀} : Finset ι) ⊆ s := Finset.singleton_subset_iff.mpr hj₀
  have hcomp : (s \ {j₀}).Nonempty := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₀]; omega)
  exact ⟨bipartitionOfSubset hsub (Finset.singleton_nonempty j₀) hcomp,
    bipartitionOfSubset_mem_R_pr hsub (Finset.singleton_nonempty j₀) hcomp⟩

/-- Naslund's Lemma 11 (`rRank (R_pr s)` form): the `R_pr s`-rank of the order-`|s|` identity
tensor `Δ_s` is at least `|α|` whenever `|s| ≥ 2` (Section 1.2). -/
theorem rRank_R_pr_deltaId_ge
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card α ≤ rRank (R_pr s) (deltaId (F := F) (α := α) s) := by
  have hne : {k : ℕ | HasRRankLe (R_pr s) k (deltaId F (α := α) s)}.Nonempty :=
    ⟨Fintype.card α, hasRRankLe_deltaId_card (Finset.card_pos.mp (by omega)) (R_pr_nonempty hs)⟩
  rw [rRank_def]
  exact le_csInf hne fun k hk => hasRRankLe_R_pr_deltaId_ge (F := F) hs hk

/-- Naslund's Lemma 11 (`rRank (R_pr s)` form): the `R_pr s`-rank of the order-`|s|` identity
tensor `Δ_s` equals `|α|` whenever `|s| ≥ 2` (Section 1.2). -/
theorem rRank_R_pr_deltaId
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    rRank (R_pr s) (deltaId (F := F) (α := α) s) = Fintype.card α := by
  refine le_antisymm ?_ (rRank_R_pr_deltaId_ge (F := F) hs)
  rw [rRank_def]
  exact Nat.sInf_le (hasRRankLe_deltaId_card (Finset.card_pos.mp (by omega)) (R_pr_nonempty hs))

/-- Coarsening a partition preserves having part-rank at most `1`. -/
private theorem hasPartRankOne_of_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {X : ι → Type*} {F : Type*} [CommMonoid F] {P Q : Finpartition s} (hPQ : P ≤ Q)
    {T : Tensor X F s} (hT : HasPartRankOne P T) : HasPartRankOne Q T := by
  classical
  rw [hasPartRankOne_def] at hT ⊢
  rcases hT with ⟨a, ha⟩
  have hmap : ∀ J : P.parts, ∃ K : Q.parts, J.1 ⊆ K.1 := by
    intro J
    rcases hPQ J.2 with ⟨K, hKQ, hJK⟩
    exact ⟨⟨K, hKQ⟩, hJK⟩
  choose f hf using hmap
  let b : ∀ K : Q.parts, Tensor X F K.1 := fun K y =>
    ∏ J ∈ (Finset.univ.filter (fun J : P.parts => f J = K)).attach,
      a J.1 (fun j => y ⟨j.1, by
        have hJK : (f J.1).1 = K.1 := congrArg Subtype.val (Finset.mem_filter.mp J.2).2
        rw [← hJK]
        exact hf J.1 j.2⟩)
  refine ⟨b, fun x => ?_⟩
  rw [ha x]
  symm
  have hfib :
      (∏ K : Q.parts, ∏ J ∈ Finset.univ.filter (fun J : P.parts => f J = K),
        a J (restrict (P.subset J.2) x)) =
      ∏ J : P.parts, a J (restrict (P.subset J.2) x) :=
    Finset.prod_fiberwise_of_maps_to (fun J _ => Finset.mem_univ (f J)) _
  rw [← hfib]
  refine Finset.prod_congr rfl fun K _ => ?_
  rw [← Finset.prod_attach (Finset.univ.filter (fun J : P.parts => f J = K))]
  refine Finset.prod_congr rfl fun J _ => ?_
  congr 1
  funext j
  simp [restrict_apply]

/-- Every non-trivial partition of `s` is finer than some bipartition of `s`. -/
private theorem exists_le_R_pr_of_ne_top {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) {P : Finpartition s} (hP : P ≠ ⊤) :
    ∃ Q ∈ R_pr s, P ≤ Q := by
  rcases P.parts_nonempty hs.ne_empty with ⟨J, hJparts⟩
  have hJs : J ⊆ s := P.subset hJparts
  have hJne : J.Nonempty := P.nonempty_of_mem_parts hJparts
  have hJne_s : J ≠ s := by
    intro hEq
    have htop_parts : (⊤ : Finpartition s).parts = {s} := by
      refine Finset.Subset.antisymm (Finpartition.parts_top_subset s) ?_
      rcases (⊤ : Finpartition s).parts_nonempty hs.ne_empty with ⟨A, hA⟩
      have hAs : A = s := Finset.mem_singleton.mp (Finpartition.parts_top_subset s hA)
      exact Finset.singleton_subset_iff.mpr (hAs ▸ hA)
    apply hP
    ext K
    rw [htop_parts]
    constructor
    · intro hK
      have hKeq : K = J := by
        by_contra hne
        have hdisj : Disjoint K J := P.disjoint hK hJparts hne
        rcases P.nonempty_of_mem_parts hK with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hdisj hx (hEq.symm ▸ P.subset hK hx)
      rw [hKeq, hEq]
      exact Finset.mem_singleton_self s
    · intro hK
      rw [Finset.mem_singleton.mp hK]
      exact hEq ▸ hJparts
  have hcomp : (s \ J).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hJne_s (Finset.Subset.antisymm hJs hempty)
  let Q := bipartitionOfSubset hJs hJne hcomp
  refine ⟨Q, bipartitionOfSubset_mem_R_pr hJs hJne hcomp, ?_⟩
  intro K hK
  by_cases hKJ : K = J
  · refine ⟨J, Finset.mem_insert_self J {s \ J}, hKJ.le⟩
  · refine ⟨s \ J, Finset.mem_insert_of_mem (Finset.mem_singleton_self (s \ J)), ?_⟩
    have hdisj : Disjoint K J := P.disjoint hK hJparts hKJ
    exact Finset.subset_sdiff.mpr ⟨P.subset hK, hdisj⟩

/-- Example 3.1: for any `|s| ≥ 2` and any nonempty partition family `R` not containing the
trivial partition `⊤`, the `R`-rank of the identity tensor `Δ_s` is at least `|α|`. -/
theorem rRank_deltaId_ge
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card)
    {R : Finset (Finpartition s)} (hR : R.Nonempty) (htop : ⊤ ∉ R)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card α ≤ rRank R (deltaId (F := F) (α := α) s) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hne : {k : ℕ | HasRRankLe R k (deltaId F (α := α) s)}.Nonempty :=
    ⟨Fintype.card α, hasRRankLe_deltaId_card hsne hR⟩
  rw [rRank_def]
  refine le_csInf hne fun k hk => ?_
  apply hasRRankLe_R_pr_deltaId_ge (F := F) hs
  change HasRRankLe R k (deltaId F (α := α) s) at hk
  rw [hasRRankLe_def] at hk ⊢
  rcases hk with ⟨f, hf, hsum⟩
  refine ⟨f, fun i => ?_, hsum⟩
  rw [hasRRankOne_def]
  rcases (hasRRankOne_def _ _).mp (hf i) with ⟨P, hPR, hP⟩
  have hPne : P ≠ ⊤ := fun h => htop (h ▸ hPR)
  rcases exists_le_R_pr_of_ne_top hsne hPne with ⟨Q, hQR, hPQ⟩
  exact ⟨Q, hQR, hasPartRankOne_of_le hPQ hP⟩

/-- Naslund's Lemma 11 (lower bound): the partition rank of `Δ_s` is at least `|α|`. -/
theorem partitionRank_deltaId_ge
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card α ≤ partitionRank (deltaId (F := F) (α := α) s) := by
  rw [partitionRank_def]
  exact rRank_R_pr_deltaId_ge hs

/-- Naslund's Lemma 11: the partition rank of the order-`|s|` identity tensor `Δ_s` equals
`|α|` whenever `2 ≤ |s|`. -/
theorem partitionRank_deltaId
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : 2 ≤ s.card)
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] :
    partitionRank (deltaId (F := F) (α := α) s) = Fintype.card α := by
  rw [partitionRank_def]
  exact rRank_R_pr_deltaId hs

end NaslundLemma

end

end Papers.arxiv_2310_11356
