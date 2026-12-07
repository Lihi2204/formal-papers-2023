module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $\ell$-torsion in class groups", arXiv:2309.07204v1,
   https://arxiv.org/abs/2309.07204v1, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright © 2023–2024 Peter Koymans, Jesse Thorner, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07204.DihedralConductor
public import Papers.arxiv_2309_07204.MomentBounds
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.FieldTheory.Normal.Closure

/-!
# Klüners' Fiber Bound and Weighted Quadratic Moment for Dihedral Counting

This module provides the shared analytic, Galois-closure, and ray-class fiber-counting machinery
underlying Corollary 1.2 of Peter Koymans and Jesse Thorner, *Bounds for moments of $\ell$-torsion
in class groups* (`TorsionV7.tex`, Section 1, lines 268–283):

1. **Elementary divisor and weighted quadratic moment bounds**:
   - `exists_pow_primeFactors_card_le_mul_rpow`: $(p^2)^{\omega(m)} \ll_{p, \delta} m^\delta$.
   - `exists_weighted_sum_classGroupTorsionCard_quadratic_rat_le`: dyadic summation of
     `exists_sum_classGroupTorsionCard_quadratic_rat_le` yields
     $$\sum_{\substack{F \in \mathscr{F}_{\mathbb{Q}}^2 \\ |d_F| \le X}}
         |\mathrm{Cl}_F[p]| \cdot |d_F|^{-\gamma}
       \ll_{p, \gamma, \varepsilon} X^{3/2 - 1/(p+1) - \gamma + \varepsilon}$$
     for every $0 \le \gamma < 3/2 - 1/(p+1)$.
2. **Normal-closure Galoisness and unique quadratic subfield extraction**:
   - `intermediateField_eq_of_algEquiv_of_normal`,
     `isGalois_normalClosure_of_mem_galoisGroupFamily`, and
     `exists_quadratic_subfield_of_galois_dihedral` (showing that every Galois $D_p$-extension
     $L \subseteq \Omega$ over $\mathbb{Q}$ contains a unique quadratic subfield $F \subseteq L$
     with $|d_F|^p \le |d_L|$).
3. **Klüners' fiber bound (`exists_ncard_galoisDihedralOver_le`)**:
   for an odd prime $p$ and $\delta > 0$, the number of Galois $D_p$-extensions $L / \mathbb{Q}$
   in $\Omega$ containing a fixed quadratic subfield $F$ with $|d_L| \le |d_F|^p M^{2(p-1)}$ is
   $\ll_{p, \delta} |\mathrm{Cl}_F[p]| \cdot M^{1 + \delta}$.

## Main declarations

- `Papers.arxiv_2309_07204.intermediateField_eq_of_le_of_finrank_eq`,
  `Papers.arxiv_2309_07204.intermediateField_eq_of_algEquiv_of_normal`,
  `Papers.arxiv_2309_07204.isGalois_normalClosure_of_mem_galoisGroupFamily`.
- `Papers.arxiv_2309_07204.exists_weighted_sum_classGroupTorsionCard_quadratic_rat_le`.
- `Papers.arxiv_2309_07204.galoisDihedralOver`,
  `Papers.arxiv_2309_07204.exists_quadratic_subfield_of_galois_dihedral`,
  `Papers.arxiv_2309_07204.exists_ncard_galoisDihedralOver_le`.

## Source correspondence

- `TorsionV7.tex`, Section 1 (lines 268–283): weighted quadratic
  first moment and Klüners' fiber reduction supporting Corollary 1.2.

## Formalization notes

None.
-/

public section

open Ideal IntermediateField IsDedekindDomain Module NumberField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField

namespace Papers.arxiv_2309_07204

/-! ### 1. Intermediate-Field and Normal-Closure Helpers -/

section FieldHelpers

/-- Any two `Algebra ℚ E` instances on a field `E` are equal. -/
private lemma rat_algebra_eq {E : Type*} [Field E] (a₁ a₂ : Algebra ℚ E) : a₁ = a₂ :=
  Algebra.algebra_ext a₁ a₂ (RingHom.congr_fun (Subsingleton.elim _ _))

/-- Any ring equivalence between characteristic-zero fields is `ℚ`-linear. -/
private def ratLinearEquivOfRingEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [CharZero E₁] [CharZero E₂] (e : E₁ ≃+* E₂) : E₁ ≃ₗ[ℚ] E₂ where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_smul' q x := by
    change e (q • x) = q • e x
    rw [Algebra.smul_def, Algebra.smul_def, eq_ratCast (algebraMap ℚ E₁) q,
      eq_ratCast (algebraMap ℚ E₂) q, map_mul, map_ratCast]

/-- Any ring equivalence between `ℚ`-algebras is a `ℚ`-algebra equivalence for arbitrary `Algebra ℚ`
instances on domain and codomain. -/
private def ratAlgEquivOfRingEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    {a₁ : Algebra ℚ E₁} {a₂ : Algebra ℚ E₂} (e : E₁ ≃+* E₂) :
    @AlgEquiv ℚ E₁ E₂ _ _ _ a₁ a₂ where
  toRingEquiv := e
  commutes' q := by
    change e (@algebraMap ℚ E₁ _ _ a₁ q) = @algebraMap ℚ E₂ _ _ a₂ q
    rw [eq_ratCast (@algebraMap ℚ E₁ _ _ a₁) q, eq_ratCast (@algebraMap ℚ E₂ _ _ a₂) q, map_ratCast]

/-- Transport `FiniteDimensional ℚ` across any ring equivalence between fields for arbitrary
`Module ℚ` instances. -/
private lemma finiteDimensional_rat_of_ringEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [CharZero E₁] [CharZero E₂] {m₁ : Module ℚ E₁} {m₂ : Module ℚ E₂}
    (h₁ : @FiniteDimensional ℚ E₁ _ _ m₁) (e : E₁ ≃+* E₂) :
    @FiniteDimensional ℚ E₂ _ _ m₂ := by
  obtain rfl : m₁ = Algebra.toModule := Subsingleton.elim _ _
  obtain rfl : m₂ = Algebra.toModule := Subsingleton.elim _ _
  exact (ratLinearEquivOfRingEquiv e).finiteDimensional

/-- Transport `Module.finrank ℚ` across any ring equivalence between fields for arbitrary
`Module ℚ` instances. -/
private lemma finrank_rat_eq_of_ringEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [CharZero E₁] [CharZero E₂] {m₁ : Module ℚ E₁} {m₂ : Module ℚ E₂} (e : E₁ ≃+* E₂) :
    @Module.finrank ℚ E₁ _ _ m₁ = @Module.finrank ℚ E₂ _ _ m₂ := by
  obtain rfl : m₁ = Algebra.toModule := Subsingleton.elim _ _
  obtain rfl : m₂ = Algebra.toModule := Subsingleton.elim _ _
  exact (ratLinearEquivOfRingEquiv e).finrank_eq

/-- Two finite intermediate fields `E ≤ F` of `Ω / k` with equal `k`-dimensions are equal. -/
theorem intermediateField_eq_of_le_of_finrank_eq {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {E F : IntermediateField k Ω} [FiniteDimensional k E] [FiniteDimensional k F]
    (hle : E ≤ F) (hfr : Module.finrank k E = Module.finrank k F) : E = F := by
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (IntermediateField.inclusion hle).toLinearMap) hfr).mp
    (fun _ _ h ↦ (IntermediateField.inclusion hle).injective h)
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨z, hz⟩ := hsurj ⟨x, hx⟩
  have hz' : (z : Ω) = x := congrArg Subtype.val hz
  exact hz' ▸ z.2

/-- Two finite intermediate fields of `Ω / k` that are `k`-isomorphic are equal if one of them
is normal over `k`. -/
theorem intermediateField_eq_of_algEquiv_of_normal {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {L₁ L₂ : IntermediateField k Ω} [FiniteDimensional k L₁] [FiniteDimensional k L₂]
    [Normal k L₁] (ψ : L₁ ≃ₐ[k] L₂) : L₁ = L₂ := by
  have hle : L₂ ≤ L₁ := by
    intro y hy
    obtain ⟨x, hx⟩ := ψ.surjective ⟨y, hy⟩
    have hy_eq : y = (ψ x : Ω) := (congrArg Subtype.val hx).symm
    let P := minpoly k x
    have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hsplits : (P.map (algebraMap k L₁)).Splits :=
      Normal.splits (F := k) (K := L₁) inferInstance x
    have hprod := hsplits.eq_prod_roots
    rw [(hP_monic.map (algebraMap k L₁)).leadingCoeff, map_one, one_mul] at hprod
    have hmap_prod : P.map (algebraMap k Ω) =
        (((P.map (algebraMap k L₁)).roots.map L₁.val).map
          (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
      have h1 := congrArg (Polynomial.map L₁.val.toRingHom) hprod
      rw [Polynomial.map_map] at h1
      have hcomp : L₁.val.toRingHom.comp (algebraMap k L₁) = algebraMap k Ω := by
        ext q; simp
      rw [hcomp, Polynomial.map_multiset_prod] at h1
      simpa [Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C] using h1
    have hroot : Polynomial.eval y (P.map (algebraMap k Ω)) = 0 := by
      rw [hy_eq, Polynomial.eval_map, ← Polynomial.aeval_def]
      have h1 : Polynomial.aeval (ψ x) P = 0 := by
        rw [show ψ x = ψ.toAlgHom x from rfl, Polynomial.aeval_algHom_apply]
        simp [P]
      have h2 := congrArg L₂.val h1
      simpa [Polynomial.aeval_algHom_apply] using h2
    rw [hmap_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hroot
    simp only [Multiset.mem_map] at hroot
    obtain ⟨_, ⟨r, ⟨r₀, _, rfl⟩, rfl⟩, hr⟩ := hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
    exact hr ▸ r₀.2
  exact (intermediateField_eq_of_le_of_finrank_eq hle ψ.symm.toLinearEquiv.finrank_eq).symm

/-- Every extension `K ∈ galoisGroupFamily k Ω d G` over a characteristic-zero field `k` has
Galois normal closure `IntermediateField.normalClosure k K.1 Ω` over `k`. -/
theorem isGalois_normalClosure_of_mem_galoisGroupFamily {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [Algebra k Ω] {d : ℕ} {G : Subgroup (Equiv.Perm (Fin d))}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}}
    (hK : K ∈ NumberField.galoisGroupFamily k Ω d G) :
    IsGalois k (IntermediateField.normalClosure k K.1 Ω) := by
  classical
  obtain ⟨hdeg, e, _, _⟩ := NumberField.mem_galoisGroupFamily_iff.mp hK
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k K.1
  have hK_eq : IntermediateField.adjoin k {(α : Ω)} = K.1 := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact α.2
    · intro x hx
      have hx' : (⟨x, hx⟩ : K.1) ∈ (⊤ : IntermediateField k K.1) := trivial
      rw [← hα] at hx'
      have hmap : (IntermediateField.adjoin k {α}).map K.1.val =
          IntermediateField.adjoin k {(α : Ω)} := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
      rw [← hmap]
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  let P := minpoly k (α : Ω)
  have hP_int : IsIntegral k (α : Ω) := (Algebra.IsIntegral.isIntegral α).map K.1.val
  have hP_ne : P ≠ 0 := minpoly.ne_zero hP_int
  have hP_deg : P.natDegree = d := by
    have h1 : P = minpoly k α := minpoly.algHom_eq K.1.val K.1.val.injective α
    rw [h1, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα,
      IntermediateField.finrank_top', hdeg]
  have hmap_ne : P.map (algebraMap k Ω) ≠ 0 := Polynomial.map_ne_zero hP_ne
  let ι : (K.1 →ₐ[k] IntermediateField.normalClosure k K.1 Ω) →
      {r : Ω // r ∈ (P.map (algebraMap k Ω)).roots.toFinset} := fun τ ↦
    ⟨(τ α : Ω), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap_ne).mpr (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      have h1 : Polynomial.aeval α P = 0 := by
        have : P = minpoly k α := minpoly.algHom_eq K.1.val K.1.val.injective α
        rw [this, minpoly.aeval]
      have h2 := congrArg ((IntermediateField.normalClosure k K.1 Ω).val.comp τ) h1
      simpa [Polynomial.aeval_algHom_apply] using h2))⟩
  have hι_inj : Function.Injective ι := by
    intro τ₁ τ₂ h
    have hα_val : (ι τ₁).1 = (ι τ₂).1 := congrArg Subtype.val h
    have hα_eq : τ₁ α = τ₂ α := Subtype.ext hα_val
    let E_eq : IntermediateField k K.1 :=
      { carrier := {x : K.1 | τ₁ x = τ₂ x}
        mul_mem' := fun hx hy ↦ by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_mul, map_mul, hx, hy]
        one_mem' := by simp
        add_mem' := fun hx hy ↦ by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_add, map_add, hx, hy]
        zero_mem' := by simp
        algebraMap_mem' := fun q ↦ by simp
        inv_mem' := fun _ hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx ⊢; rw [map_inv₀, map_inv₀, hx] }
    have htop : (⊤ : IntermediateField k K.1) ≤ E_eq := by
      rw [← hα, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hα_eq
    ext x
    have hx_eq : τ₁ x = τ₂ x := htop (IntermediateField.mem_top (x := x))
    exact congrArg Subtype.val hx_eq
  have hcard_roots : (P.map (algebraMap k Ω)).roots.card = (P.map (algebraMap k Ω)).natDegree := by
    have hle1 : d ≤ (P.map (algebraMap k Ω)).roots.card := by
      have _ := Fintype.ofEquiv (Fin d) e.symm
      calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
        _ = Fintype.card (K.1 →ₐ[k] IntermediateField.normalClosure k K.1 Ω) :=
              (Fintype.card_congr e).symm
        _ ≤ Fintype.card {r : Ω // r ∈ (P.map (algebraMap k Ω)).roots.toFinset} :=
              Fintype.card_le_of_injective ι hι_inj
        _ = (P.map (algebraMap k Ω)).roots.toFinset.card := Fintype.card_coe _
        _ ≤ (P.map (algebraMap k Ω)).roots.card := Multiset.toFinset_card_le _
    have hle2 : (P.map (algebraMap k Ω)).roots.card ≤ (P.map (algebraMap k Ω)).natDegree :=
      Polynomial.card_roots' _
    have hdeg_map : (P.map (algebraMap k Ω)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k Ω).injective, hP_deg]
    omega
  have hsplits : (P.map (algebraMap k Ω)).Splits :=
    Polynomial.splits_iff_card_roots.mpr hcard_roots
  rw [← hK_eq]
  exact TauCeti.isGalois_normalClosure_adjoin (F := k) (E := Ω) (S := {(α : Ω)})
    (fun s hs ↦ by
      rw [Set.mem_singleton_iff] at hs; subst hs
      exact ⟨(minpoly.irreducible hP_int).separable, hsplits⟩)

end FieldHelpers

/-! ### 2. Divisor and Weighted Quadratic Moment Bounds -/

section AnalyticHelpers

/-- Product-of-rpow identity over a finite set of nonnegative reals. -/
private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (f i) ^ δ = (∏ i ∈ s, f i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Nonnegative sum over a `Finset.biUnion` is bounded by the double sum. -/
private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

/-- Elementary divisor-type bound: for any prime `p` and `δ > 0`, there is `C > 0` such that
`(p ^ 2) ^ ω(m) ≤ C * m ^ δ` for every positive integer `m`. -/
private theorem exists_pow_primeFactors_card_le_mul_rpow {p : ℕ} (hp : p.Prime)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {m : ℕ}, 0 < m →
      ((p ^ 2 : ℝ) ^ m.primeFactors.card) ≤ C * (m : ℝ) ^ δ := by
  let B : ℝ := (p : ℝ) ^ 2
  have hB_ge1 : (1 : ℝ) ≤ B := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    dsimp only [B]; nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let M : ℕ := ⌈B ^ δ⁻¹⌉₊
  refine ⟨B ^ (M + 1), pow_pos hB_pos _, fun {m} hm ↦ ?_⟩
  have hprod_le : (∏ q ∈ m.primeFactors, (q : ℝ)) ≤ (m : ℝ) := by
    have hnat : ∏ q ∈ m.primeFactors, q ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have hprod_pos : (0 : ℝ) < ∏ q ∈ m.primeFactors, (q : ℝ) :=
    Finset.prod_pos fun q hq ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos
  have hprod_rpow : (∏ q ∈ m.primeFactors, (q : ℝ) ^ δ) ≤ (m : ℝ) ^ δ := by
    rw [prod_rpow_eq_rpow_prod _ _ _ (fun q _ ↦ Nat.cast_nonneg q)]
    exact Real.rpow_le_rpow hprod_pos.le hprod_le hδ.le
  suffices hdiv : B ^ m.primeFactors.card ≤ B ^ (M + 1) * ∏ q ∈ m.primeFactors, (q : ℝ) ^ δ by
    exact hdiv.trans (mul_le_mul_of_nonneg_left hprod_rpow (pow_nonneg hB_pos.le _))
  have hprod_pos_rpow : (0 : ℝ) < ∏ q ∈ m.primeFactors, (q : ℝ) ^ δ :=
    Finset.prod_pos fun q hq ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos) δ
  rw [← div_le_iff₀ hprod_pos_rpow]
  have hratio : B ^ m.primeFactors.card / ∏ q ∈ m.primeFactors, (q : ℝ) ^ δ =
      ∏ q ∈ m.primeFactors, (B / (q : ℝ) ^ δ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [hratio, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ M)]
  have hsmall : ∏ q ∈ m.primeFactors.filter (· ≤ M), (B / (q : ℝ) ^ δ) ≤ B ^ (M + 1) := by
    calc ∏ q ∈ m.primeFactors.filter (· ≤ M), (B / (q : ℝ) ^ δ)
        ≤ ∏ _q ∈ m.primeFactors.filter (· ≤ M), B := by
          refine Finset.prod_le_prod₀ (fun q _ ↦ ?_) (fun q hq ↦ ?_)
          · exact div_nonneg hB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg q) δ)
          · have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ δ :=
              Real.one_le_rpow (by exact_mod_cast hqp.one_le) hδ.le
            exact div_le_self hB_pos.le hq1
      _ = B ^ (m.primeFactors.filter (· ≤ M)).card := Finset.prod_const B
      _ ≤ B ^ (M + 1) := by
          refine pow_le_pow_right₀ hB_ge1 ?_
          have hsub : m.primeFactors.filter (· ≤ M) ⊆ Finset.range (M + 1) := fun q hq ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hq).2)
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (M + 1))
  have hlarge : ∏ q ∈ m.primeFactors.filter (fun q ↦ ¬ q ≤ M), (B / (q : ℝ) ^ δ) ≤ 1 := by
    calc ∏ q ∈ m.primeFactors.filter (fun q ↦ ¬ q ≤ M), (B / (q : ℝ) ^ δ)
        ≤ ∏ _q ∈ m.primeFactors.filter (fun q ↦ ¬ q ≤ M), (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun q _ ↦ ?_) (fun q hq ↦ ?_)
          · exact div_nonneg hB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg q) δ)
          · have hgt : M < q := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
            have hq_ge : B ^ δ⁻¹ ≤ (q : ℝ) :=
              (Nat.le_ceil (B ^ δ⁻¹)).trans (by exact_mod_cast hgt.le)
            have hB_le : B ≤ (q : ℝ) ^ δ := by
              have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hq_ge hδ.le
              rwa [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h1
            have hq_pos : (0 : ℝ) < (q : ℝ) ^ δ :=
              Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hq).1).pos) δ
            exact (div_le_one hq_pos).mpr hB_le
      _ = 1 := Finset.prod_const_one
  have hsmall_nn : 0 ≤ ∏ q ∈ m.primeFactors.filter (· ≤ M), (B / (q : ℝ) ^ δ) :=
    Finset.prod_nonneg fun q _ ↦ div_nonneg hB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg q) δ)
  calc (∏ q ∈ m.primeFactors.filter (· ≤ M), (B / (q : ℝ) ^ δ)) *
        (∏ q ∈ m.primeFactors.filter (fun q ↦ ¬ q ≤ M), (B / (q : ℝ) ^ δ))
      ≤ (∏ q ∈ m.primeFactors.filter (· ≤ M), (B / (q : ℝ) ^ δ)) * 1 :=
        mul_le_mul_of_nonneg_left hlarge hsmall_nn
    _ = ∏ q ∈ m.primeFactors.filter (· ≤ M), (B / (q : ℝ) ^ δ) := mul_one _
    _ ≤ B ^ (M + 1) := hsmall

universe v

/-- Weighted cumulative first moment of `p`-torsion over quadratic extensions of `ℚ`:
for `p ≥ 2`, `0 ≤ γ < 3 / 2 - 1 / (p + 1)`, and `ε > 0`,
$$\sum_{\substack{F \in \mathscr{F}_{\mathbb{Q}}^2 \\ |d_F| \le X}}
    |\mathrm{Cl}_F[p]| \cdot |d_F|^{-\gamma}
  \ll_{p, \gamma, \varepsilon} X^{3/2 - 1/(p+1) - \gamma + \varepsilon}$$
for all `X ≥ 1`. -/
theorem exists_weighted_sum_classGroupTorsionCard_quadratic_rat_le
    (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
    {p : ℕ} (hp : 2 ≤ p) {γ ε : ℝ} (hγ0 : 0 ≤ γ)
    (hγ_lt : γ < (3 : ℝ) / 2 - 1 / ((p : ℝ) + 1)) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {X : ℝ}, 1 ≤ X →
      let S_X := {F ∈ NumberField.extFamily ℚ Ω 2 | |(NumberField.discr F.1 : ℝ)| ≤ X}
      S_X.Finite ∧
        (∑ᶠ F ∈ S_X, (classGroupTorsionCard F.1 p : ℝ) *
            |(NumberField.discr F.1 : ℝ)| ^ (-γ)) ≤
          C * X ^ ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε) := by
  classical
  obtain ⟨C₀, hC₀, hmom⟩ := exists_sum_classGroupTorsionCard_quadratic_rat_le Ω hp hε
  let θ : ℝ := (3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have h2θ_gt1 : (1 : ℝ) < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ_pos
  have hdenom_pos : 0 < (2 : ℝ) ^ θ - 1 := sub_pos.mpr h2θ_gt1
  let C : ℝ := C₀ * ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {X} hX ↦ ?_⟩
  intro S_X
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let J : ℕ := ⌊Real.log X / Real.log 2⌋₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2J_le_X : (2 : ℝ) ^ J ≤ X := by
    have h1 : (J : ℝ) ≤ Real.log X / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hX) hlog2_pos.le)
    have h2 : Real.log 2 * (J : ℝ) ≤ Real.log X := by
      rw [mul_comm]; exact (le_div_iff₀ hlog2_pos).mp h1
    have h3 : Real.exp (Real.log 2 * (J : ℝ)) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h2
    rw [Real.exp_log hX_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at h3
    exact h3
  let W : ℕ → Set {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} :=
    fun j ↦ NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) ((2 : ℝ) ^ j)
  have hcov : S_X ⊆ ⋃ j ∈ Finset.range (J + 1), W j := by
    intro F ⟨hF_ext, hF_le⟩
    have h3 : (3 : ℝ) ≤ |(NumberField.discr F.1 : ℝ)| :=
      NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hF_ext
    let n : ℕ := (NumberField.discr F.1).natAbs
    have hn_cast : |(NumberField.discr F.1 : ℝ)| = (n : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hn_ge3 : 3 ≤ n := by
      have : (3 : ℝ) ≤ (n : ℝ) := hn_cast ▸ h3
      exact_mod_cast this
    let j : ℕ := ⌊Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2⌋₊
    have hn1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
    have h2j_le : (2 : ℝ) ^ j ≤ ((n - 1 : ℕ) : ℝ) := by
      have h1 : (j : ℝ) ≤ Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hn1_ge1) hlog2_pos.le)
      have h2 : Real.log 2 * (j : ℝ) ≤ Real.log ((n - 1 : ℕ) : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ hlog2_pos).mp h1
      have h3' := Real.exp_le_exp.mpr h2
      rw [Real.exp_log hn1_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast] at h3'
      exact h3'
    have hn1_lt : ((n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (j + 1) := by
      have h1 : Real.log ((n - 1 : ℕ) : ℝ) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : Real.log ((n - 1 : ℕ) : ℝ) < Real.log 2 * ((j : ℝ) + 1) := by
        rw [mul_comm]; exact (div_lt_iff₀ hlog2_pos).mp h1
      have h3' := Real.exp_lt_exp.mpr h2
      rw [Real.exp_log hn1_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Nat.cast_add_one, Real.rpow_natCast] at h3'
      exact h3'
    have hn_le_2j1 : (n : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      have hnat : n - 1 < 2 ^ (j + 1) := by exact_mod_cast hn1_lt
      have hnat' : n ≤ 2 ^ (j + 1) := by omega
      have : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hnat'
      simpa [pow_succ, mul_comm] using this
    have h2j_lt_n : (2 : ℝ) ^ j < (n : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
      linarith
    have hj_le_J : j ≤ J := by
      have hn1_le_X : ((n - 1 : ℕ) : ℝ) ≤ X := by
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
        linarith [hn_cast ▸ hF_le]
      exact Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log hn1_pos hn1_le_X) hlog2_pos.le)
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_J), ?_⟩
    exact NumberField.mem_dyadicDiscrWindow_iff.mpr ⟨hF_ext, by rw [hn_cast]; exact h2j_lt_n,
      by rw [hn_cast]; exact hn_le_2j1⟩
  have hSX_fin : S_X.Finite :=
    ((Finset.range (J + 1)).finite_toSet.biUnion fun j _ ↦
      NumberField.finite_dyadicDiscrWindow _ _).subset hcov
  refine ⟨hSX_fin, ?_⟩
  let f : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} → ℝ :=
    fun F ↦ (classGroupTorsionCard F.1 p : ℝ) * |(NumberField.discr F.1 : ℝ)| ^ (-γ)
  have hf_nn : ∀ F, 0 ≤ f F := fun F ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_le_biUnion : (∑ᶠ F ∈ S_X, f F) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ᶠ F ∈ W j, f F := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hSX_fin]
    have hsub : hSX_fin.toFinset ⊆
        (Finset.range (J + 1)).biUnion (fun j ↦ (NumberField.finite_dyadicDiscrWindow
          (NumberField.extFamily ℚ Ω 2) ((2 : ℝ) ^ j)).toFinset) := by
      intro F hF
      obtain ⟨j, hj, hFj⟩ := Set.mem_iUnion₂.mp (hcov (hSX_fin.mem_toFinset.mp hF))
      exact Finset.mem_biUnion.mpr ⟨j, hj,
        (NumberField.finite_dyadicDiscrWindow _ _).mem_toFinset.mpr hFj⟩
    calc ∑ F ∈ hSX_fin.toFinset, f F
        ≤ ∑ F ∈ (Finset.range (J + 1)).biUnion (fun j ↦ (NumberField.finite_dyadicDiscrWindow
            (NumberField.extFamily ℚ Ω 2) ((2 : ℝ) ^ j)).toFinset), f F :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun F _ _ ↦ hf_nn F
      _ ≤ ∑ j ∈ Finset.range (J + 1),
            ∑ F ∈ (NumberField.finite_dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2)
              ((2 : ℝ) ^ j)).toFinset, f F :=
          sum_biUnion_le_sum _ _ f hf_nn
      _ = ∑ j ∈ Finset.range (J + 1), ∑ᶠ F ∈ W j, f F := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [finsum_mem_eq_finite_toFinset_sum _ (NumberField.finite_dyadicDiscrWindow _ _)]
  have hterm_le : ∀ j ∈ Finset.range (J + 1),
      (∑ᶠ F ∈ W j, f F) ≤ C₀ * ((2 : ℝ) ^ θ) ^ j := by
    intro j _
    have hQj_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hQj_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hWj_fin := NumberField.finite_dyadicDiscrWindow (NumberField.extFamily ℚ Ω 2) ((2 : ℝ) ^ j)
    rw [finsum_mem_eq_finite_toFinset_sum _ hWj_fin]
    have hpt : ∀ F ∈ hWj_fin.toFinset,
        f F ≤ (classGroupTorsionCard F.1 p : ℝ) * ((2 : ℝ) ^ j) ^ (-γ) := by
      intro F hF
      have hgt := (NumberField.mem_dyadicDiscrWindow_iff.mp (hWj_fin.mem_toFinset.mp hF)).2.1
      have hrp : |(NumberField.discr F.1 : ℝ)| ^ (-γ) ≤ ((2 : ℝ) ^ j) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hQj_pos hgt.le (neg_nonpos.mpr hγ0)
      exact mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg _)
    calc ∑ F ∈ hWj_fin.toFinset, f F
        ≤ ∑ F ∈ hWj_fin.toFinset, (classGroupTorsionCard F.1 p : ℝ) * ((2 : ℝ) ^ j) ^ (-γ) :=
          Finset.sum_le_sum hpt
      _ = (∑ᶠ F ∈ W j, (classGroupTorsionCard F.1 p : ℝ)) * ((2 : ℝ) ^ j) ^ (-γ) := by
          rw [← Finset.sum_mul, finsum_mem_eq_finite_toFinset_sum _ hWj_fin]
      _ ≤ (C₀ * ((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) + ε)) * ((2 : ℝ) ^ j) ^ (-γ) :=
          mul_le_mul_of_nonneg_right (hmom hQj_ge1) (Real.rpow_nonneg hQj_pos.le _)
      _ = C₀ * (((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) + ε) *
            ((2 : ℝ) ^ j) ^ (-γ)) := by ring
      _ = C₀ * ((2 : ℝ) ^ j) ^ θ := by
          rw [← Real.rpow_add hQj_pos]; congr 2; dsimp only [θ]; ring
      _ = C₀ * ((2 : ℝ) ^ θ) ^ j := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm (j : ℝ) θ, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ θ) ^ j ≤
      ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1)) * X ^ θ := by
    rw [geom_sum_eq h2θ_gt1.ne']
    have hpow_le : ((2 : ℝ) ^ θ) ^ (J + 1) ≤ (2 : ℝ) ^ θ * X ^ θ := by
      rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ θ) J, ← Real.rpow_mul (by norm_num),
        mul_comm θ (J : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h2J_le_X hθ_pos.le) (by positivity)
    calc (((2 : ℝ) ^ θ) ^ (J + 1) - 1) / ((2 : ℝ) ^ θ - 1)
        ≤ ((2 : ℝ) ^ θ) ^ (J + 1) / ((2 : ℝ) ^ θ - 1) :=
          div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
      _ ≤ ((2 : ℝ) ^ θ * X ^ θ) / ((2 : ℝ) ^ θ - 1) :=
          div_le_div_of_nonneg_right hpow_le hdenom_pos.le
      _ = ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1)) * X ^ θ := by ring
  calc (∑ᶠ F ∈ S_X, f F)
      ≤ ∑ j ∈ Finset.range (J + 1), ∑ᶠ F ∈ W j, f F := hsum_le_biUnion
    _ ≤ ∑ j ∈ Finset.range (J + 1), C₀ * ((2 : ℝ) ^ θ) ^ j := Finset.sum_le_sum hterm_le
    _ = C₀ * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ θ) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * (((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1)) * X ^ θ) :=
        mul_le_mul_of_nonneg_left hgeom hC₀.le
    _ = C * X ^ θ := by dsimp only [C]; ring

end AnalyticHelpers

/-! ### 3. Galois Dihedral Extensions over a Fixed Quadratic Subfield -/

section FixedQuadraticFiber

universe v

/-- For a fixed quadratic subfield `F ⊆ Ω`, odd prime `p`, and bound `M`, the set of Galois
$D_p$-extensions `L / ℚ` inside `Ω` containing `F` with
`|d_L| ≤ |d_F|^p * (M^2)^(p - 1)`. -/
def galoisDihedralOver {Ω : Type v} [Field Ω] [Algebra ℚ Ω]
    (F : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}) (p : ℕ) (M : ℝ) :
    Set {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E} :=
  {L | F.1 ≤ L.1 ∧ IsGalois ℚ L.1 ∧ Nonempty ((L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup p) ∧
    ((NumberField.discr L.1).natAbs : ℝ) ≤
      ((NumberField.discr F.1).natAbs : ℝ) ^ p * (M ^ 2) ^ (p - 1)}

/-- Defining equation for `galoisDihedralOver`. -/
theorem galoisDihedralOver_def {Ω : Type v} [Field Ω] [Algebra ℚ Ω]
    (F : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}) (p : ℕ) (M : ℝ) :
    galoisDihedralOver F p M =
      {L | F.1 ≤ L.1 ∧ IsGalois ℚ L.1 ∧ Nonempty ((L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup p) ∧
        ((NumberField.discr L.1).natAbs : ℝ) ≤
          ((NumberField.discr F.1).natAbs : ℝ) ^ p * (M ^ 2) ^ (p - 1)} := by
  rw [galoisDihedralOver]

/-- Membership criterion for `galoisDihedralOver`. -/
@[simp]
theorem mem_galoisDihedralOver_iff {Ω : Type v} [Field Ω] [Algebra ℚ Ω]
    {F L : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}} {p : ℕ} {M : ℝ} :
    L ∈ galoisDihedralOver F p M ↔
      F.1 ≤ L.1 ∧ IsGalois ℚ L.1 ∧ Nonempty ((L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup p) ∧
        ((NumberField.discr L.1).natAbs : ℝ) ≤
          ((NumberField.discr F.1).natAbs : ℝ) ^ p * (M ^ 2) ^ (p - 1) := by
  rw [galoisDihedralOver_def]; rfl

/-- Push a `Subfield` of `L` forward along a ring hom `L →+* Ω` as an `IntermediateField ℚ Ω`,
avoiding `ℚ`-algebra instance diamonds on `L`. -/
private def mapSubfieldToIntermediateField {L Ω : Type*} [Field L] [Field Ω] [Algebra ℚ Ω]
    (f : L →+* Ω) (S : Subfield L) : IntermediateField ℚ Ω :=
  { S.map f with
    algebraMap_mem' := fun q ↦ by
      refine ⟨(q : L), ?_, ?_⟩
      · rw [Rat.cast_def]
        exact div_mem (intCast_mem S q.num) (natCast_mem S q.den)
      · rw [map_ratCast, eq_ratCast (algebraMap ℚ Ω) q] }

/-- Ring equivalence between a subfield `S` of `L` and `mapSubfieldToIntermediateField f S`. -/
private noncomputable def mapSubfieldRingEquiv {L Ω : Type*} [Field L] [Field Ω] [Algebra ℚ Ω]
    (f : L →+* Ω) (S : Subfield L) : S ≃+* mapSubfieldToIntermediateField f S :=
  RingEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
       map_one' := Subtype.ext (map_one f)
       map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1)
       map_zero' := Subtype.ext (map_zero f)
       map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1) } :
      S →+* mapSubfieldToIntermediateField f S)
    ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩

/-- Conjugation isomorphism `(E₂ ≃ₐ[ℚ] E₂) ≃* (E₁ ≃ₐ[ℚ] E₁)` induced by `e : E₁ ≃ₐ[ℚ] E₂`. -/
private def galConjMulEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    {a₁ : Algebra ℚ E₁} {a₂ : Algebra ℚ E₂} (e : E₁ ≃ₐ[ℚ] E₂) :
    (E₂ ≃ₐ[ℚ] E₂) ≃* (E₁ ≃ₐ[ℚ] E₁) where
  toFun σ := (e.trans σ).trans e.symm
  invFun τ := (e.symm.trans τ).trans e
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; simp

/-- Helper in `Type 0` proving `|d_F|^p ≤ |d_L|` for a Galois `D_p`-extension `L / ℚ` with
quadratic subfield `F`. -/
private theorem discr_pow_le_discr_of_dihedral_type0 {F₀ L₀ : Type} [Field F₀] [NumberField F₀]
    [Field L₀] [NumberField L₀] [Algebra F₀ L₀] [IsScalarTower ℚ F₀ L₀] [IsGalois ℚ L₀]
    (hF₀_deg : Module.finrank ℚ F₀ = 2) {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : (L₀ ≃ₐ[ℚ] L₀) ≃* DihedralGroup p) :
    (NumberField.discr F₀).natAbs ^ p ≤ (NumberField.discr L₀).natAbs := by
  have hL₀_deg : Module.finrank ℚ L₀ = 2 * p := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card,
      DihedralGroup.card]
  have hL₀F₀_deg : Module.finrank F₀ L₀ = p := by
    have htower := Module.finrank_mul_finrank ℚ F₀ L₀
    rw [hF₀_deg, hL₀_deg] at htower
    exact Nat.mul_left_cancel two_pos htower
  have _ : IsGalois F₀ L₀ := IsGalois.tower_top_of_isGalois ℚ F₀ L₀
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : IsCyclic (L₀ ≃ₐ[F₀] L₀) :=
    isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, hL₀F₀_deg])
  have _ : IsAbelianGalois F₀ L₀ := IsAbelianGalois.of_isCyclic F₀ L₀
  obtain ⟨a_p, m, _, _, hap_dvd, hm0, _, _, _, hdiscr_eq⟩ :=
    exists_conductor_decomposition_of_dihedral (F := F₀) (L := L₀) hF₀_deg hp hp2 φ
  rw [hdiscr_eq]
  have hp2_ne : (Ideal.span {(p ^ 2 : 𝓞 F₀)} : Ideal (𝓞 F₀)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hap_ne : a_p ≠ 0 := fun h0 ↦ hp2_ne (zero_dvd_iff.mp (h0 ▸ hap_dvd))
  have h1 : 1 ≤ Ideal.absNorm a_p :=
    Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hap_ne)
  have h2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.mul_pos h1 h2))

/-- Given a Galois `D_p`-extension `L / ℚ` inside `Ω` (`p` odd prime) with `φ : Gal(L/ℚ) ≃* D_p`,
its rotation-fixed subfield `F = L^{C_p}` maps into `Ω` as a quadratic extension `F ∈ extFamily
ℚ Ω 2` satisfying `F.1 ≤ L.1`, `|d_F| = |d_{L^{C_p}}|`, and `|d_F|^p ≤ |d_L|`. -/
theorem exists_quadratic_subfield_of_galois_dihedral {Ω : Type v} [Field Ω] [Algebra ℚ Ω]
    {L : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}} [IsGalois ℚ L.1]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : (L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup p) :
    let H_F := (TauCeti.dihedralRotations p).comap φ.toMonoidHom
    ∃ F : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E},
      F ∈ NumberField.extFamily ℚ Ω 2 ∧
      F.1 ≤ L.1 ∧
      (NumberField.discr F.1).natAbs = (NumberField.discr (fixedField H_F)).natAbs ∧
      (NumberField.discr F.1).natAbs ^ p ≤ (NumberField.discr L.1).natAbs := by
  classical
  intro H_F
  let F_in : IntermediateField ℚ L.1 := fixedField H_F
  have hL_deg_gal : @Module.finrank ℚ L.1 _ _ Algebra.toModule = 2 * p := by
    have h1 := IsGalois.card_aut_eq_finrank (F := ℚ) (E := L.1)
    rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card] at h1
    exact h1.symm
  have hcardH : Nat.card H_F = p := by
    have eH : H_F ≃ TauCeti.dihedralRotations p :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨φ g, hg⟩
        invFun := fun ⟨h, hh⟩ ↦ ⟨φ.symm h, by simpa [H_F] using hh⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (φ.symm_apply_apply g)
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (φ.apply_symm_apply h) }
    rw [Nat.card_congr eH, TauCeti.card_dihedralRotations p]
  have hFin_deg : @Module.finrank ℚ F_in _ _ Algebra.toModule = 2 := by
    have htower := Module.finrank_mul_finrank ℚ F_in L.1
    rw [IntermediateField.finrank_fixedField_eq_card, hcardH] at htower
    have hL_eq : @Module.finrank ℚ L.1 _ _ _ = 2 * p :=
      (finrank_rat_eq_of_ringEquiv (m₂ := Algebra.toModule) (RingEquiv.refl L.1)).trans hL_deg_gal
    rw [hL_eq] at htower
    have hfin_eq : @Module.finrank ℚ F_in _ _ Algebra.toModule = Module.finrank ℚ F_in :=
      finrank_rat_eq_of_ringEquiv (RingEquiv.refl F_in)
    exact hfin_eq.trans (Nat.mul_right_cancel hp.pos htower)
  let F_Ω : IntermediateField ℚ Ω :=
    mapSubfieldToIntermediateField L.1.toSubfield.subtype F_in.toSubfield
  let eF_in : F_in ≃+* F_Ω := mapSubfieldRingEquiv L.1.toSubfield.subtype F_in.toSubfield
  have hFin_fd : @FiniteDimensional ℚ F_in _ _ Algebra.toModule :=
    Module.finite_of_finrank_pos (by rw [hFin_deg]; norm_num)
  have hF_fd_m : @FiniteDimensional ℚ F_Ω _ _ F_Ω.module' :=
    finiteDimensional_rat_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := F_Ω.module') hFin_fd eF_in
  have _ : @FiniteDimensional ℚ F_Ω _ _ Algebra.toModule :=
    finiteDimensional_rat_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := Algebra.toModule) hFin_fd
      eF_in
  have _ : NumberField F_Ω := NumberField.of_module_finite (K := ℚ) (L := F_Ω)
  let F : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E} := ⟨F_Ω, hF_fd_m⟩
  have hF_deg : @Module.finrank ℚ F.1 _ _ F.1.module' = 2 :=
    (finrank_rat_eq_of_ringEquiv (m₁ := F.1.module') (m₂ := Algebra.toModule) eF_in.symm).trans
      hFin_deg
  have hFL : F.1 ≤ L.1 := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hF_discr_eq : (NumberField.discr F.1).natAbs = (NumberField.discr F_in).natAbs :=
    congrArg Int.natAbs
      (NumberField.discr_eq_discr_of_ringEquiv (K := F.1) (L := F_in) eF_in.symm)
  let ιL : L.1 →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := ιL.fieldRange
  let eL₀ : L.1 ≃+* L₀ := ιL.equivFieldRange.toRingEquiv
  have _ : FiniteDimensional ℚ L₀ :=
    finiteDimensional_rat_of_ringEquiv (m₁ := L.1.module') (m₂ := Algebra.toModule) L.2 eL₀
  have _ : NumberField L₀ := NumberField.of_module_finite (K := ℚ) (L := L₀)
  let F₀ : IntermediateField ℚ L₀ := mapSubfieldToIntermediateField eL₀.toRingHom F_in.toSubfield
  let eF₀ : F_in ≃+* F₀ := mapSubfieldRingEquiv eL₀.toRingHom F_in.toSubfield
  have _ : FiniteDimensional ℚ F₀ :=
    finiteDimensional_rat_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := Algebra.toModule) hFin_fd eF₀
  have _ : NumberField F₀ := NumberField.of_module_finite (K := ℚ) (L := F₀)
  have hF₀_deg : Module.finrank ℚ F₀ = 2 :=
    (finrank_rat_eq_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := Algebra.toModule) eF₀.symm).trans
      hFin_deg
  have hL₀_deg : Module.finrank ℚ L₀ = 2 * p :=
    (finrank_rat_eq_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := Algebra.toModule) eL₀.symm).trans
      hL_deg_gal
  let conj0 : (L₀ ≃ₐ[ℚ] L₀) ≃* (L.1 ≃ₐ[ℚ] L.1) := galConjMulEquiv (ratAlgEquivOfRingEquiv eL₀)
  have _ : IsGalois ℚ L₀ := IsGalois.of_card_aut_eq_finrank ℚ L₀ (by
    rw [Nat.card_congr conj0.toEquiv, IsGalois.card_aut_eq_finrank, hL_deg_gal, hL₀_deg])
  have _ : IsScalarTower ℚ F₀ L₀ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFp_le_L0 : (NumberField.discr F₀).natAbs ^ p ≤ (NumberField.discr L₀).natAbs :=
    discr_pow_le_discr_of_dihedral_type0 (F₀ := F₀) (L₀ := L₀) hF₀_deg hp hp2 (conj0.trans φ)
  have hdiscr_L0 : (NumberField.discr L₀).natAbs = (NumberField.discr L.1).natAbs :=
    congrArg Int.natAbs (NumberField.discr_eq_discr_of_ringEquiv (K := L₀) (L := L.1) eL₀.symm)
  have hdiscr_F0 : (NumberField.discr F₀).natAbs = (NumberField.discr F.1).natAbs :=
    congrArg Int.natAbs
      (NumberField.discr_eq_discr_of_ringEquiv (K := F₀) (L := F.1) (eF₀.symm.trans eF_in))
  rw [hdiscr_F0, hdiscr_L0] at hFp_le_L0
  exact ⟨F, NumberField.mem_extFamily_iff.mpr hF_deg, hFL, hF_discr_eq, hFp_le_L0⟩

/-- Core fiber bound parameterized over an abstract `Type 0` quadratic field `F₀ ≃+* F.1`,
preventing `AlgebraicClosure` unfolding during global CFT typeclass synthesis. -/
private theorem ncard_galoisDihedralOver_le_of_type0 {Ω : Type v} [Field Ω] [Algebra ℚ Ω]
    {F : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}}
    {F₀ : Type} [Field F₀] [NumberField F₀] (eF : F.1 ≃+* F₀)
    (hF₀_deg : Module.finrank ℚ F₀ = 2)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {δ C_div : ℝ} (hδ : 0 < δ) (hC_div : 0 < C_div)
    (hdiv_bd : ∀ {m : ℕ}, 0 < m → ((p ^ 2 : ℝ) ^ m.primeFactors.card) ≤ C_div * (m : ℝ) ^ δ)
    {M : ℝ} (hM : 1 ≤ M) :
    (galoisDihedralOver F p M).Finite ∧
      ((galoisDihedralOver F p M).ncard : ℝ) ≤
        25 * (p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ (1 + δ) := by
  classical
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hdiscr_F : (NumberField.discr F₀).natAbs = (NumberField.discr F.1).natAbs :=
    congrArg Int.natAbs (NumberField.discr_eq_discr_of_ringEquiv (K := F₀) (L := F.1) eF.symm)
  have hCl_F : classGroupTorsionCard F₀ p = classGroupTorsionCard F.1 p :=
    classGroupTorsionCard_eq_of_ringEquiv eF.symm p
  have hp2_ne : (Ideal.span {(p ^ 2 : 𝓞 F₀)} : Ideal (𝓞 F₀)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  let A_p : Set (Ideal (𝓞 F₀)) := {a | a ∣ Ideal.span {(p ^ 2 : 𝓞 F₀)}}
  have hAp_fin : A_p.Finite := by
    have hfin_q : Finite (𝓞 F₀ ⧸ Ideal.span {(p ^ 2 : 𝓞 F₀)}) := by
      have hpos : 0 < Ideal.absNorm (Ideal.span {(p ^ 2 : 𝓞 F₀)}) :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp2_ne)
      rw [Ideal.absNorm_eq_natCard] at hpos
      exact Nat.finite_of_card_ne_zero hpos.ne'
    let π := Ideal.Quotient.mk (Ideal.span {(p ^ 2 : 𝓞 F₀)})
    let g : A_p → Set (𝓞 F₀ ⧸ Ideal.span {(p ^ 2 : 𝓞 F₀)}) := fun a ↦ (a.1.map π : Set _)
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have hmap : a.1.map π = b.1.map π := SetLike.coe_injective hab
      have hcomap : ∀ c : A_p, (c.1.map π).comap π = c.1 := fun c ↦ by
        rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective]
        have hker : Ideal.comap π ⊥ = Ideal.span {(p ^ 2 : 𝓞 F₀)} := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr (Ideal.le_of_dvd c.2)]
      rw [← hcomap a, ← hcomap b, hmap]
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)
  have hAp_card : hAp_fin.toFinset.card ≤ 25 := by
    rw [← Set.ncard_eq_toFinset_card A_p hAp_fin]
    exact ncard_divisors_span_prime_sq_le hF₀_deg hp
  let M_set : Finset ℕ := (Finset.Icc 1 ⌊M⌋₊).filter fun m ↦
    Squarefree m ∧ Nat.Coprime m p ∧
      ∀ v : HeightOneSpectrum (𝓞 F₀),
        v.asIdeal ∣ Ideal.span {(m : 𝓞 F₀)} → v.asIdeal.ramificationIdx ℤ = 1
  let mkMod : ∀ (a : hAp_fin.toFinset) (m : M_set), Modulus F₀ := fun a m ↦
    { finitePart := a.1 * Ideal.span {(m.1 : 𝓞 F₀)}
      finitePart_ne_bot := by
        have ha_ne : a.1 ≠ 0 := fun h0 ↦
          hp2_ne (zero_dvd_iff.mp (h0 ▸ (hAp_fin.mem_toFinset.mp a.2)))
        have hm_pos : 0 < m.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp m.2).1).1
        have hm_ne : (Ideal.span {(m.1 : 𝓞 F₀)} : Ideal (𝓞 F₀)) ≠ 0 := by
          rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
          exact Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [← Ideal.zero_eq_bot]
        exact mul_ne_zero ha_ne hm_ne
      infinitePart := ∅ }
  let SubExt (a : hAp_fin.toFinset) (m : M_set) : Set (IntermediateField F₀
      (rayClassField (mkMod a m))) :=
    {E | Module.finrank F₀ E = p}
  have hSubExt_fin : ∀ (a : hAp_fin.toFinset) (m : M_set), (SubExt a m).Finite := fun a m ↦ by
    let iso : IntermediateField F₀ (rayClassField (mkMod a m)) ≃
        Subgroup (rayClassField (mkMod a m) ≃ₐ[F₀] rayClassField (mkMod a m)) :=
      (IsGalois.intermediateFieldEquivSubgroup (F := F₀)
        (E := rayClassField (mkMod a m))).toEquiv.trans OrderDual.ofDual
    have _ : Finite (Subgroup (rayClassField (mkMod a m) ≃ₐ[F₀] rayClassField (mkMod a m))) :=
      Finite.of_injective (SetLike.coe : Subgroup _ → Set _) SetLike.coe_injective
    have _ : Finite (IntermediateField F₀ (rayClassField (mkMod a m))) :=
      Finite.of_equiv _ iso.symm
    exact Set.toFinite _
  let Target := Σ (a : hAp_fin.toFinset) (m : M_set), (hSubExt_fin a m).toFinset
  let targetField : Target → IntermediateField F₀ (SeparableClosure F₀) :=
    fun t ↦ t.2.2.1.map (rayClassField (mkMod t.1 t.2.1)).val
  have hfiber_exists : ∀ L : galoisDihedralOver F p M,
      ∃ t : Target, Nonempty (L.1.1 ≃+* targetField t) := by
    rintro ⟨L, hFL, hGalL, ⟨φL⟩, hdiscrL⟩
    let incFL : F.1 →+* L.1 :=
      { toFun := fun x ↦ ⟨x.1, hFL x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let _ : Algebra F₀ L.1 := (incFL.comp eF.symm.toRingHom).toAlgebra
    have _ : IsScalarTower ℚ F₀ L.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have _ : FiniteDimensional F₀ L.1 := Module.Finite.of_restrictScalars_finite ℚ F₀ L.1
    let j : L.1 →ₐ[F₀] SeparableClosure F₀ := IsSepClosed.lift
    let L₀ : IntermediateField F₀ (SeparableClosure F₀) := j.fieldRange
    let eL : L.1 ≃ₐ[F₀] L₀ := j.equivFieldRange
    let eL_ring : L.1 ≃+* L₀ := eL.toRingEquiv
    have _ : FiniteDimensional F₀ L₀ := eL.toLinearEquiv.finiteDimensional
    have _ : IsScalarTower ℚ F₀ L₀ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have _ : FiniteDimensional ℚ L₀ := Module.Finite.trans F₀ L₀
    have _ : NumberField L₀ := NumberField.of_module_finite (K := ℚ) (L := L₀)
    have hLdeg : @Module.finrank ℚ L.1 _ _ Algebra.toModule = 2 * p := by
      have h1 := IsGalois.card_aut_eq_finrank (F := ℚ) (E := L.1)
      rw [Nat.card_congr φL.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card] at h1
      exact h1.symm
    have hL₀deg : Module.finrank ℚ L₀ = 2 * p :=
      (finrank_rat_eq_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := Algebra.toModule)
        eL_ring.symm).trans hLdeg
    let conjG : (L₀ ≃ₐ[ℚ] L₀) ≃* (L.1 ≃ₐ[ℚ] L.1) :=
      galConjMulEquiv (ratAlgEquivOfRingEquiv eL_ring)
    have _ : IsGalois ℚ L₀ := IsGalois.of_card_aut_eq_finrank ℚ L₀ (by
      rw [Nat.card_congr conjG.toEquiv, IsGalois.card_aut_eq_finrank, hLdeg, hL₀deg])
    let φ₀ : (L₀ ≃ₐ[ℚ] L₀) ≃* DihedralGroup p := conjG.trans φL
    have hL₀F₀_deg : Module.finrank F₀ L₀ = p := by
      have htower := Module.finrank_mul_finrank ℚ F₀ L₀
      rw [hF₀_deg, hL₀deg] at htower
      exact Nat.mul_left_cancel two_pos htower
    have _ : IsGalois F₀ L₀ := IsGalois.tower_top_of_isGalois ℚ F₀ L₀
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : IsCyclic (L₀ ≃ₐ[F₀] L₀) :=
      isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, hL₀F₀_deg])
    have _ : IsAbelianGalois F₀ L₀ := IsAbelianGalois.of_isCyclic F₀ L₀
    obtain ⟨a_p, m, hfin_eq, hinf_eq, hap_dvd, hm0, hmsf, hmp, hunram, hdiscr_eq⟩ :=
      exists_conductor_decomposition_of_dihedral (F := F₀) (L := L₀) hF₀_deg hp hp2 φ₀
    have hm_le_M : (m : ℝ) ≤ M := by
      have hdiscr_L : (NumberField.discr L₀).natAbs = (NumberField.discr L.1).natAbs :=
        congrArg Int.natAbs
          (NumberField.discr_eq_discr_of_ringEquiv (K := L₀) (L := L.1) eL_ring.symm)
      have hF_pos : (0 : ℝ) < ((NumberField.discr F.1).natAbs : ℝ) :=
        Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F.1))
      have hap_ne : a_p ≠ 0 := fun h0 ↦ hp2_ne (zero_dvd_iff.mp (h0 ▸ hap_dvd))
      have hNap_ge1 : (1 : ℝ) ≤ (Ideal.absNorm a_p : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hap_ne)
      have hpow_le : ((m : ℝ) ^ 2) ^ (p - 1) ≤ (M ^ 2) ^ (p - 1) := by
        have h1 : ((NumberField.discr F.1).natAbs : ℝ) ^ p *
            ((Ideal.absNorm a_p : ℝ) * (m : ℝ) ^ 2) ^ (p - 1) ≤
            ((NumberField.discr F.1).natAbs : ℝ) ^ p * (M ^ 2) ^ (p - 1) := by
          have hcast : ((NumberField.discr L.1).natAbs : ℝ) =
              ((NumberField.discr F.1).natAbs : ℝ) ^ p *
                ((Ideal.absNorm a_p : ℝ) * (m : ℝ) ^ 2) ^ (p - 1) := by
            rw [← hdiscr_L, hdiscr_eq, hdiscr_F]; push_cast; rfl
          rwa [← hcast]
        have h2 := le_of_mul_le_mul_left h1 (pow_pos hF_pos p)
        have h3 : ((m : ℝ) ^ 2) ^ (p - 1) ≤ ((Ideal.absNorm a_p : ℝ) * (m : ℝ) ^ 2) ^ (p - 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (m : ℝ)]) (p - 1)
        exact h3.trans h2
      have h2p1_pos : 0 < 2 * (p - 1) := by have := hp.two_le; omega
      have hpow_le' : (m : ℝ) ^ (2 * (p - 1)) ≤ M ^ (2 * (p - 1)) := by
        simpa [pow_mul] using hpow_le
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt hM_pos.le h2p1_pos.ne'
      linarith
    let a_sub : hAp_fin.toFinset := ⟨a_p, hAp_fin.mem_toFinset.mpr hap_dvd⟩
    let m_sub : M_set := ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, Nat.le_floor hm_le_M⟩, hmsf, hmp, hunram⟩⟩
    have hcond_eq : abelianConductor F₀ L₀ = mkMod a_sub m_sub := Modulus.ext hfin_eq hinf_eq
    have hadm : IsAdmissibleModulus F₀ L₀ (mkMod a_sub m_sub) :=
      (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr (hcond_eq ▸ Modulus.dvd_refl _)
    have hle_rcf : L₀ ≤ rayClassField (mkMod a_sub m_sub) := by
      have h1 := (isAdmissibleModulus_iff_le_rayClassField (K := F₀) (L := L₀)
        (𝔪 := mkMod a_sub m_sub) L₀.val).mp hadm
      rwa [IntermediateField.fieldRange_val] at h1
    let E : IntermediateField F₀ (rayClassField (mkMod a_sub m_sub)) :=
      (IntermediateField.inclusion hle_rcf).fieldRange
    have hE_deg : Module.finrank F₀ E = p :=
      (IntermediateField.inclusion hle_rcf).equivFieldRange.symm.toLinearEquiv.finrank_eq.trans
        hL₀F₀_deg
    have hE_map : E.map (rayClassField (mkMod a_sub m_sub)).val = L₀ := by
      ext x
      simp only [IntermediateField.mem_map, E, AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hle_rcf hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    let E_sub : (hSubExt_fin a_sub m_sub).toFinset :=
      ⟨E, (hSubExt_fin a_sub m_sub).mem_toFinset.mpr hE_deg⟩
    exact ⟨⟨a_sub, m_sub, E_sub⟩,
      ⟨eL_ring.trans (IntermediateField.equivOfEq hE_map.symm).toRingEquiv⟩⟩
  let Φ : galoisDihedralOver F p M → Target := fun L ↦ (hfiber_exists L).choose
  have hΦ_inj : Function.Injective Φ := by
    intro L₁ L₂ hEq
    obtain ⟨e₁⟩ := (hfiber_exists L₁).choose_spec
    obtain ⟨e₂⟩ := (hfiber_exists L₂).choose_spec
    have hEqF : targetField (Φ L₁) = targetField (Φ L₂) := congrArg targetField hEq
    have e12 : L₁.1.1 ≃+* L₂.1.1 :=
      e₁.trans ((IntermediateField.equivOfEq hEqF).toRingEquiv.trans e₂.symm)
    have _ : IsGalois ℚ L₁.1.1 := L₁.2.2.1
    have hL₁_norm : @Normal ℚ L₁.1.1 _ _ L₁.1.1.algebra' := by
      have hnorm : Normal ℚ L₁.1.1 := inferInstance
      rw [rat_algebra_eq L₁.1.1.algebra' DivisionRing.toRatAlgebra]
      exact hnorm
    exact Subtype.ext (Subtype.ext
      (@intermediateField_eq_of_algEquiv_of_normal ℚ Ω _ _ _ L₁.1.1 L₂.1.1 L₁.1.2 L₂.1.2
        hL₁_norm (@ratAlgEquivOfRingEquiv L₁.1.1 L₂.1.1 _ _ L₁.1.1.algebra' L₂.1.1.algebra' e12)))
  have hfin : (galoisDihedralOver F p M).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective Φ hΦ_inj)
  have _ := hfin.fintype
  refine ⟨hfin, ?_⟩
  have hcard_le : (galoisDihedralOver F p M).ncard ≤ Fintype.card Target := by
    rw [Set.ncard_eq_toFinset_card _ hfin, ← Fintype.card_coe]
    have e : hfin.toFinset ≃ galoisDihedralOver F p M :=
      Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset
    rw [Fintype.card_congr e]
    exact Fintype.card_le_of_injective Φ hΦ_inj
  have hfiber_bd : ∀ (a : hAp_fin.toFinset) (m : M_set),
      ((hSubExt_fin a m).toFinset.card : ℝ) ≤
        (p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ δ := by
    intro a m
    have ha_dvd : a.1 ∣ Ideal.span {(p ^ 2 : 𝓞 F₀)} := hAp_fin.mem_toFinset.mp a.2
    have hm_flt := Finset.mem_filter.mp m.2
    have hm_icc := Finset.mem_Icc.mp hm_flt.1
    have hm_pos : 0 < m.1 := hm_icc.1
    have hm_le_M : (m.1 : ℝ) ≤ M := (Nat.le_floor_iff hM_pos.le).mp hm_icc.2
    have h1 : (hSubExt_fin a m).toFinset.card ≤
        p ^ 4 * (p ^ 2) ^ m.1.primeFactors.card * classGroupTorsionCard F.1 p := by
      rw [← Set.ncard_eq_toFinset_card _ (hSubExt_fin a m), ← hCl_F]
      exact (ncard_degree_prime_subextensions_le_rayClassGroup_powKer (mkMod a m) hp).trans
        ((card_rayClassGroup_powKer_le (mkMod a m) rfl p).trans
          (Nat.mul_le_mul_right _ (card_units_quotient_powKer_le_of_decomposition
            hF₀_deg hp ha_dvd hm_pos.ne' hm_flt.2.1 hm_flt.2.2.1 hm_flt.2.2.2)))
    have h1R : ((hSubExt_fin a m).toFinset.card : ℝ) ≤
        (p : ℝ) ^ 4 * ((p ^ 2 : ℝ) ^ m.1.primeFactors.card) *
          (classGroupTorsionCard F.1 p : ℝ) := by
      exact_mod_cast h1
    have hdiv := hdiv_bd hm_pos
    have hm_rpow : (m.1 : ℝ) ^ δ ≤ M ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_M hδ.le
    calc ((hSubExt_fin a m).toFinset.card : ℝ)
        ≤ (p : ℝ) ^ 4 * (C_div * (m.1 : ℝ) ^ δ) * (classGroupTorsionCard F.1 p : ℝ) :=
          h1R.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv (by positivity)) (Nat.cast_nonneg _))
      _ ≤ (p : ℝ) ^ 4 * (C_div * M ^ δ) * (classGroupTorsionCard F.1 p : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_rpow hC_div.le)
              (by positivity)) (Nat.cast_nonneg _)
      _ = (p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ δ := by ring
  have hMset_card : (M_set.card : ℝ) ≤ M := by
    have hnat : M_set.card ≤ ⌊M⌋₊ := by
      have h1 : M_set.card ≤ (Finset.Icc 1 ⌊M⌋₊).card := Finset.card_filter_le _ _
      simpa [Nat.card_Icc] using h1
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hM_pos.le)
  have htarget_card : (Fintype.card Target : ℝ) ≤
      25 * (p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ (1 + δ) := by
    have hcast : (Fintype.card Target : ℝ) =
        ∑ a : hAp_fin.toFinset, ∑ m : M_set, ((hSubExt_fin a m).toFinset.card : ℝ) := by
      simp only [Target, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    rw [hcast]
    calc ∑ a : hAp_fin.toFinset, ∑ m : M_set, ((hSubExt_fin a m).toFinset.card : ℝ)
        ≤ ∑ _a : hAp_fin.toFinset, ∑ _m : M_set,
            ((p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ δ) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun m _ ↦ hfiber_bd a m
      _ = (hAp_fin.toFinset.card : ℝ) * (M_set.card : ℝ) *
            ((p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ δ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 25 * M * ((p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ δ) := by
          have hApR : (hAp_fin.toFinset.card : ℝ) ≤ 25 := by exact_mod_cast hAp_card
          have h1 : (hAp_fin.toFinset.card : ℝ) * (M_set.card : ℝ) ≤ 25 * M :=
            mul_le_mul hApR hMset_card (Nat.cast_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 25 * (p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * (M * M ^ δ) := by ring
      _ = 25 * (p : ℝ) ^ 4 * C_div * (classGroupTorsionCard F.1 p : ℝ) * M ^ (1 + δ) := by
          rw [Real.rpow_add hM_pos, Real.rpow_one]
  exact (Nat.cast_le.mpr hcard_le).trans htarget_card

/-- **Klüners' fiber bound over a fixed quadratic field**: for an odd prime `p` and `δ > 0`,
there exists `C > 0` (independent of `Ω`, `F`, `M`) such that for every quadratic subfield `F ⊆ Ω`
and every `M ≥ 1`, `galoisDihedralOver F p M` is finite and has cardinality at most
`C * |Cl_F[p]| * M ^ (1 + δ)`. -/
theorem exists_ncard_galoisDihedralOver_le {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
      (F : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}),
      F ∈ NumberField.extFamily ℚ Ω 2 →
      ∀ {M : ℝ}, 1 ≤ M →
        (galoisDihedralOver F p M).Finite ∧
          ((galoisDihedralOver F p M).ncard : ℝ) ≤
            C * (classGroupTorsionCard F.1 p : ℝ) * M ^ (1 + δ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨C_div, hC_div, hdiv_bd⟩ := exists_pow_primeFactors_card_le_mul_rpow hp hδ
  refine ⟨25 * (p : ℝ) ^ 4 * C_div, by positivity, fun Ω _ _ F hF {M} hM ↦ ?_⟩
  let ιF : F.1 →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let F₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := ιF.fieldRange
  let eF : F.1 ≃+* F₀ := ιF.equivFieldRange.toRingEquiv
  have _ : FiniteDimensional ℚ F₀ :=
    finiteDimensional_rat_of_ringEquiv (m₁ := F.1.module') (m₂ := Algebra.toModule) F.2 eF
  have _ : NumberField F₀ := NumberField.of_module_finite (K := ℚ) (L := F₀)
  have hF₀_deg : Module.finrank ℚ F₀ = 2 :=
    (finrank_rat_eq_of_ringEquiv (m₁ := Algebra.toModule) (m₂ := F.1.module') eF.symm).trans
      (NumberField.mem_extFamily_iff.mp hF)
  exact ncard_galoisDihedralOver_le_of_type0 (F₀ := F₀) eF hF₀_deg hp hp2 hδ hC_div hdiv_bd hM

end FixedQuadraticFiber

end Papers.arxiv_2309_07204
