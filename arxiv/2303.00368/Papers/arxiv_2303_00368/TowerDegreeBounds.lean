module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00368.MissingPoints

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Tower-Index and Bézout-Type Missing-Point Bounds (`rem:cota1bis`)

This module formalizes Remark `\label{rem:cota1bis}` (Section 5, L759–763) of
`main.tex` under standard Lean axioms via valuation rings on the
component function fields of the radical tower:

* `Papers.«arxiv-2303.00368».RadicalParam.ncard_XPBar_diff_projAP_le_eProd`:
  `|\overline{X(P)} \setminus \pi(AP)| ≤ ∏ i, e_i`.
* `Papers.«arxiv-2303.00368».RadicalParam.ncard_XPBar_diff_projAP_le_prod_max_e_totalDegree`:
  `|\overline{X(P)} \setminus \pi(AP)| ≤ ∏ i, max (e_i, deg(g_i))`.

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

/-! ### 1. Valuation-ring and function-field degree bounds (`\label{rem:cota1bis}`) -/

section Cota1BisHelpers

private lemma sup_eq_top_of_isMaximal_ne {R : Type*} [CommRing R] {I J : Ideal R}
    (hI : I.IsMaximal) (hJ : J.IsMaximal) (hne : I ≠ J) : I ⊔ J = ⊤ := by
  by_contra hne_top
  exact hne ((hI.eq_of_le hne_top le_sup_left).trans (hJ.eq_of_le hne_top le_sup_right).symm)


variable {m n : ℕ} {T : RadicalTower m}

private lemma sum_finrank_quotient_le_of_pairwise_coprime {K A ι : Type*} [Field K] [CommRing A]
    [Algebra K A] [FiniteDimensional K A] (s : Finset ι) (I : ι → Ideal A)
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ IsCoprime (I i) (I j)) :
    ∑ i ∈ s, Module.finrank K (A ⧸ I i) ≤ Module.finrank K A := by
  let f : s → Ideal A := fun i ↦ I i.1
  have hf : Pairwise (Function.onFun IsCoprime f) := fun i j hij ↦
    hcop i.2 j.2 (fun h ↦ hij (Subtype.ext h))
  let e := Ideal.quotientInfRingEquivPiQuotient f hf
  let Φ : A →ₗ[K] ∀ i : s, A ⧸ f i :=
    { toFun := fun a i ↦ Ideal.Quotient.mk (f i) a
      map_add' := fun a b ↦ by ext i; exact map_add _ a b
      map_smul' := fun c a ↦ by ext i; exact map_smul (Ideal.Quotient.mkₐ K (f i)) c a }
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := ⨅ i : s, f i) (e.symm y)
    refine ⟨a, funext fun i ↦ ?_⟩
    have h1 := congrFun (e.apply_symm_apply y) i
    rwa [← ha, Ideal.quotientInfRingEquivPiQuotient_mk_apply] at h1
  have _ (i : s) : FiniteDimensional K (A ⧸ f i) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (f i)).toLinearMap
      Ideal.Quotient.mk_surjective
  calc ∑ i ∈ s, Module.finrank K (A ⧸ I i)
      = ∑ i : s, Module.finrank K (A ⧸ f i) := (Finset.sum_attach s _).symm
    _ = Module.finrank K (∀ i : s, A ⧸ f i) := (Module.finrank_pi_fintype K).symm
    _ ≤ Module.finrank K A := LinearMap.finrank_le_finrank_of_surjective hΦ_surj

private lemma finite_and_ncard_le_of_finset_card_le {α : Type*} {S : Set α} {N : ℕ}
    (h : ∀ s : Finset α, (s : Set α) ⊆ S → s.card ≤ N) : S.Finite ∧ S.ncard ≤ N := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨s, hsS, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := h s hsS; omega
  exact ⟨hfin, by rw [Set.ncard_eq_toFinset_card S hfin]; exact h hfin.toFinset (by simp)⟩

private lemma ncard_maximal_containing_X_le {R : Type*} [CommRing R] [Algebra (Polynomial ℂ) R]
    [Module.Free (Polynomial ℂ) R] [Module.Finite (Polynomial ℂ) R] :
    let Smax : Set (Ideal R) := {𝔪 | 𝔪.IsMaximal ∧ algebraMap (Polynomial ℂ) R Polynomial.X ∈ 𝔪}
    Smax.Finite ∧ Smax.ncard ≤ Module.finrank (Polynomial ℂ) R := by
  classical
  let u : R := algebraMap (Polynomial ℂ) R Polynomial.X
  let _ : Algebra ℂ R := ((algebraMap (Polynomial ℂ) R).comp Polynomial.C).toAlgebra
  have _ : IsScalarTower ℂ (Polynomial ℂ) R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let A := R ⧸ Ideal.span {u}; let d := Module.finrank (Polynomial ℂ) R
  let b : Module.Basis (Fin d) (Polynomial ℂ) R := Module.finBasis (Polynomial ℂ) R
  let mkA : R →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ (Ideal.span {u})
  let eA : (Fin d → ℂ) →ₗ[ℂ] A :=
    { toFun := fun c ↦ mkA (∑ i, c i • b i)
      map_add' := fun a c ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← map_smul, Finset.smul_sum,
          mul_smul] }
  have heA_surj : Function.Surjective eA := fun a ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨fun i ↦ (b.repr y i).coeff 0, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {u}) _ = Ideal.Quotient.mk _ y; rw [Ideal.Quotient.eq]
    have hdiff_sum : (∑ i, (b.repr y i).coeff 0 • b i) - y =
        ∑ i, ((b.repr y i).coeff 0 • b i - (b.repr y i) • b i) := by
      conv_lhs => arg 2; rw [← b.sum_repr y]
      rw [← Finset.sum_sub_distrib]
    rw [hdiff_sum]; refine Ideal.sum_mem _ fun i _ ↦ ?_
    let p := b.repr y i
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr
      (show (p - Polynomial.C (p.coeff 0)).coeff 0 = 0 by simp)
    have hsub : (p.coeff 0) • b i - p • b i = u * (-(q • b i)) := by
      rw [← algebraMap_smul (Polynomial ℂ), ← sub_smul]
      have hdiff : Polynomial.C (p.coeff 0) - p = -(Polynomial.X * q) := by linear_combination -hq
      rw [Polynomial.algebraMap_eq, hdiff, neg_smul, mul_smul, Algebra.smul_def]
      change -(u * (q • b i)) = u * -(q • b i); ring
    rw [hsub]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton u))
  have _ : FiniteDimensional ℂ A := Module.Finite.of_surjective eA heA_surj
  have hfinA : Module.finrank ℂ A ≤ d :=
    (LinearMap.finrank_le_finrank_of_surjective heA_surj).trans
      (by rw [Module.finrank_pi, Fintype.card_fin])
  refine finite_and_ncard_le_of_finset_card_le fun s hs ↦ ?_
  have hcop : Set.Pairwise (s : Set (Ideal R)) fun 𝔪₁ 𝔪₂ ↦
      IsCoprime (𝔪₁.map mkA.toRingHom) (𝔪₂.map mkA.toRingHom) := fun 𝔪₁ h₁ 𝔪₂ h₂ hne ↦ by
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Submodule.mem_sup.mp
      ((sup_eq_top_of_isMaximal_ne (hs h₁).1 (hs h₂).1 hne).symm ▸ Submodule.mem_top :
        (1 : R) ∈ 𝔪₁ ⊔ 𝔪₂)
    rw [Ideal.isCoprime_iff_exists]
    exact ⟨mkA x₁, Ideal.mem_map_of_mem mkA.toRingHom hx₁, mkA x₂,
      Ideal.mem_map_of_mem mkA.toRingHom hx₂, by rw [← map_add, hx12, map_one]⟩
  have hpos : ∀ 𝔪 ∈ s, 1 ≤ Module.finrank ℂ (A ⧸ 𝔪.map mkA.toRingHom) := fun 𝔪 h𝔪 ↦ by
    have _ : FiniteDimensional ℂ (A ⧸ 𝔪.map mkA.toRingHom) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ _).toLinearMap Ideal.Quotient.mk_surjective
    have hne_top : 𝔪.map mkA.toRingHom ≠ ⊤ := fun htop ↦ by
      obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective mkA.toRingHom
        Ideal.Quotient.mk_surjective).mp (htop.symm ▸ Submodule.mem_top : (1 : A) ∈ _)
      have hsub : 1 - x ∈ Ideal.span {u} := Ideal.Quotient.eq.mp
        (show Ideal.Quotient.mk (Ideal.span {u}) 1 = Ideal.Quotient.mk _ x from hx1.symm)
      exact (hs h𝔪).1.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr (by
        rw [show (1 : R) = (1 - x) + x by ring]
        exact 𝔪.add_mem ((Ideal.span_singleton_le_iff_mem 𝔪).mpr (hs h𝔪).2 hsub) hx))
    have _ : Nontrivial (A ⧸ 𝔪.map mkA.toRingHom) := Ideal.Quotient.nontrivial_iff.mpr hne_top
    exact Module.finrank_pos
  calc s.card = ∑ _ ∈ s, 1 := by simp
    _ ≤ ∑ 𝔪 ∈ s, Module.finrank ℂ (A ⧸ 𝔪.map mkA.toRingHom) := Finset.sum_le_sum hpos
    _ ≤ Module.finrank ℂ A := sum_finrank_quotient_le_of_pairwise_coprime s _ hcop
    _ ≤ d := hfinA

private noncomputable def invPolyHom : Polynomial ℂ →+* RatFunc ℂ :=
  (Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℂ)).toRingHom

private lemma invPolyHom_injective : Function.Injective invPolyHom := by
  rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp0
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero
    (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (h0.trans (map_zero _).symm))
  let d := p.natDegree
  let q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (d - k)
  have hq_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) q = RatFunc.X ^ d * invPolyHom p := by
    have hp_sum : invPolyHom p =
        ∑ k ∈ Finset.range (d + 1), RatFunc.C (p.coeff k) * (RatFunc.X⁻¹) ^ k := by
      change Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℂ) p = _
      rw [Polynomial.aeval_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def]; rfl
    rw [hp_sum, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_pow]
    change RatFunc.C (p.coeff k) * RatFunc.X ^ (d - k) =
      RatFunc.X ^ d * (RatFunc.C (p.coeff k) * (RatFunc.X⁻¹) ^ k)
    rw [inv_pow, mul_comm (RatFunc.X ^ d), mul_assoc]; congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k hXne), ← pow_add, Nat.add_sub_cancel' hk_le]
  rw [hp, mul_zero] at hq_alg
  have hq0 : q = 0 := IsFractionRing.injective _ _ (hq_alg.trans (map_zero _).symm)
  have hc0 : q.coeff 0 = p.leadingCoeff := by
    change Polynomial.lcoeff ℂ 0 q = p.coeff d
    rw [map_sum, Finset.sum_eq_single d]
    · simp [Polynomial.lcoeff_apply]
    · intro k hk hkd
      have hpos : 0 < d - k := by have := Finset.mem_range.mp hk; omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hpos.ne]
    · intro hnt; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnt
  rw [hq0, Polynomial.coeff_zero] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc0.symm

private noncomputable def ratFuncInvHom : RatFunc ℂ →+* RatFunc ℂ :=
  IsFractionRing.lift invPolyHom_injective

private lemma ratFuncInvHom_C (c : ℂ) : ratFuncInvHom (RatFunc.C c) = RatFunc.C c := by
  change ratFuncInvHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) = _
  rw [ratFuncInvHom, IsFractionRing.lift_algebraMap]; simp [invPolyHom]

private lemma ratFuncInvHom_X : ratFuncInvHom RatFunc.X = RatFunc.X⁻¹ := by
  change ratFuncInvHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) = _
  rw [ratFuncInvHom, IsFractionRing.lift_algebraMap]; simp [invPolyHom]

private lemma ratFuncInvHom_comp_self : ratFuncInvHom.comp ratFuncInvHom = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℂ)) ?_
  apply Polynomial.ringHom_ext'
  · ext c; change ratFuncInvHom (ratFuncInvHom (RatFunc.C c)) = RatFunc.C c
    rw [ratFuncInvHom_C, ratFuncInvHom_C]
  · change ratFuncInvHom (ratFuncInvHom RatFunc.X) = RatFunc.X
    rw [ratFuncInvHom_X, map_inv₀, ratFuncInvHom_X, inv_inv]

private noncomputable def ratFuncInvEquiv : RatFunc ℂ ≃+* RatFunc ℂ :=
  { ratFuncInvHom with
    invFun := ratFuncInvHom
    left_inv := RingHom.congr_fun ratFuncInvHom_comp_self
    right_inv := RingHom.congr_fun ratFuncInvHom_comp_self }

private lemma finiteDimensional_and_finrank_comp_equiv {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (e : K ≃+* K)
    (hfin : let _ := f.toAlgebra; FiniteDimensional K L) :
    let _ := (f.comp e.toRingHom).toAlgebra
    FiniteDimensional K L ∧
      Module.finrank K L = (let _ := f.toAlgebra; Module.finrank K L) := by
  have hbasis : ∃ (d : ℕ) (v : Fin d → L),
      d = (let _ := f.toAlgebra; Module.finrank K L) ∧
      (∀ g : Fin d → K, (∑ i, f (g i) * v i = 0) → ∀ i, g i = 0) ∧
      (∀ y : L, ∃ c : Fin d → K, ∑ i, f (c i) * v i = y) := by
    let _ : Algebra K L := f.toAlgebra; have _ : FiniteDimensional K L := hfin
    let b := Module.finBasis K L
    refine ⟨Module.finrank K L, b, rfl, fun g hg i ↦ ?_, fun y ↦ ⟨b.repr y, ?_⟩⟩
    · exact Fintype.linearIndependent_iff.mp b.linearIndependent g
        (by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hg) i
    · simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using b.sum_repr y
  obtain ⟨d, v, hd, hli_f, hsp_f⟩ := hbasis
  let _ : Algebra K L := (f.comp e.toRingHom).toAlgebra
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : e (g i) = 0 := hli_f (fun j ↦ e (g j))
      (by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using hg) i
    exact e.injective (h0.trans (map_zero _).symm)
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := fun y _ ↦ by
    obtain ⟨c, hc⟩ := hsp_f y
    have hsum : ∑ i, e.symm (c i) • v i = y := by
      simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e.apply_symm_apply] using hc
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b2 : Module.Basis (Fin d) K L := Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis b2, by rw [Module.finrank_eq_card_basis b2, Fintype.card_fin, hd]⟩

private lemma exists_eq_of_eval₂_eq_zero_complex {K : Type*} [Field K] (ι : ℂ →+* K)
    {p : Polynomial ℂ} (hp : p ≠ 0) {u : K} (hu : p.eval₂ ι u = 0) : ∃ a : ℂ, ι a = u := by
  have hsp : p.Splits := by simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) p
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.splits_iff_card_roots.mp hsp)
  rw [← hfac, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hu
  have hlc : ι p.leadingCoeff ≠ 0 :=
    mt (map_eq_zero_iff ι ι.injective).mp (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hprod : (Polynomial.eval₂RingHom ι u)
      (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = 0 :=
    (mul_eq_zero.mp hu).resolve_left hlc
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
  obtain ⟨q, hq, hy0⟩ := Multiset.mem_map.mp hprod
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hq
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hy0
  exact ⟨a, (sub_eq_zero.mp hy0).symm⟩

private lemma toTowerFrac_mem_of_t_mem (T : RadicalTower m)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (W : ValuationSubring (towerFrac m 𝔭)) (hC : ∀ c : ℂ, algebraMap ℂ _ c ∈ W)
    (htW : toTowerFrac m 𝔭 (X .t) ∈ W) (f : MvPolynomial (TowerVar m) ℂ) :
    toTowerFrac m 𝔭 f ∈ W :=
  LocalSubring.mem_of_isMax_of_isIntegral (ValuationSubring.isMax_toLocalSubring W)
    (isIntegral_of_tower_ringHom (A := W.toLocalSubring.toSubring) T (toTowerFrac m 𝔭).toRingHom
      (fun i ↦ (toTowerFrac_eq_zero_iff 𝔭 _).mpr (h𝔭.1.2 (T.E_mem_ideal i)))
      (fun c ↦ ⟨⟨algebraMap ℂ (towerFrac m 𝔭) c, hC c⟩, by
        change algebraMap ℂ (towerFrac m 𝔭) c = toTowerFrac m 𝔭 (C c)
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]⟩)
      ⟨⟨toTowerFrac m 𝔭 (X .t), htW⟩, rfl⟩ f)

private lemma apToFrac_mem_of_t_mem (P : RadicalParam T n)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (W : ValuationSubring (towerFrac m 𝔭)) (hC : ∀ c : ℂ, algebraMap ℂ _ c ∈ W)
    (hX : ∀ j : Fin n, P.apToFrac 𝔭 (X (Sum.inr j)) ∈ W)
    (htW : toTowerFrac m 𝔭 (X .t) ∈ W) (F : MvPolynomial (APVar m n) ℂ) :
    P.apToFrac 𝔭 F ∈ W := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact hC c
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | mul_X a w ha =>
    rw [map_mul]; refine mul_mem ha ?_
    cases w with
    | inl v =>
      rw [P.apToFrac_X_inl]; exact toTowerFrac_mem_of_t_mem T h𝔭 W hC htW (X v)
    | inr j => exact hX j

private noncomputable def residueComplexHom {L : Type*} [Field L] [Algebra ℂ L]
    (W : ValuationSubring L) (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ W) :
    ℂ →+* (W ⧸ IsLocalRing.maximalIdeal W) :=
  (Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)).comp
    ((algebraMap ℂ L).codRestrict W.toSubring hC)

private lemma exists_residue_t_of_valuationSubring (T : RadicalTower m)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (W : ValuationSubring (towerFrac m 𝔭)) (hC : ∀ c : ℂ, algebraMap ℂ _ c ∈ W)
    (htW : toTowerFrac m 𝔭 (X .t) ∈ W) (hm : IsLocalRing.maximalIdeal W ≠ ⊥) :
    ∃ t₀ : ℂ, Ideal.Quotient.mk (IsLocalRing.maximalIdeal W) ⟨toTowerFrac m 𝔭 (X .t), htW⟩ =
      residueComplexHom W hC t₀ := by
  let L := towerFrac m 𝔭
  let _ : Field (W ⧸ IsLocalRing.maximalIdeal W) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal W)
  let mkW := Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
  let ιC := residueComplexHom W hC
  by_contra hno; push Not at hno
  let gP : Polynomial ℂ →+* W :=
    ((toTowerFrac m 𝔭).toRingHom.comp (liftTPoly m).toRingHom).codRestrict W.toSubring
      fun p ↦ toTowerFrac_mem_of_t_mem T h𝔭 W hC htW (liftTPoly m p)
  have hgP_eval (p : Polynomial ℂ) :
      mkW (gP p) = p.eval₂ ιC (mkW ⟨toTowerFrac m 𝔭 (X .t), htW⟩) := by
    have hcomp : mkW.comp gP =
        Polynomial.eval₂RingHom ιC (mkW ⟨toTowerFrac m 𝔭 (X .t), htW⟩) := by
      apply Polynomial.ringHom_ext'
      · ext c
        change mkW ⟨toTowerFrac m 𝔭 (liftTPoly m (Polynomial.C c)), _⟩ =
          (Polynomial.eval₂RingHom ιC _) (Polynomial.C c)
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        dsimp only [ιC, residueComplexHom, RingHom.comp_apply, RingHom.codRestrict_apply]
        congr 1; apply Subtype.ext
        change toTowerFrac m 𝔭 (liftTPoly m (Polynomial.C c)) = algebraMap ℂ L c
        rw [liftTPoly_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      · change mkW ⟨toTowerFrac m 𝔭 (liftTPoly m Polynomial.X), _⟩ =
          (Polynomial.eval₂RingHom ιC _) Polynomial.X
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; congr 1; apply Subtype.ext
        change toTowerFrac m 𝔭 (liftTPoly m Polynomial.X) = toTowerFrac m 𝔭 (X .t)
        rw [liftTPoly_X]
    exact RingHom.congr_fun hcomp p
  have hgP_unit (p : Polynomial ℂ) (hp : p ≠ 0) : IsUnit (gP p) := by
    by_contra hnu
    have h0 : p.eval₂ ιC (mkW ⟨toTowerFrac m 𝔭 (X .t), htW⟩) = 0 := by
      rw [← hgP_eval p]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨a, ha⟩ := exists_eq_of_eval₂_eq_zero_complex ιC hp h0
    exact hno a ha.symm
  have hrat_W (r : RatFunc ℂ) : ratFuncToTowerFrac T h𝔭 r ∈ W := by
    obtain ⟨⟨p, q⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) r
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (hgP_unit q.1 (nonZeroDivisors.ne_zero q.2))
    have hrL := congrArg (ratFuncToTowerFrac T h𝔭) hr
    rw [map_mul, ratFuncToTowerFrac_algebraMap, ratFuncToTowerFrac_algebraMap] at hrL
    have hq_inv : toTowerFrac m 𝔭 (liftTPoly m q.1) * (v : L) = 1 := congrArg Subtype.val hv
    have hr_eq : ratFuncToTowerFrac T h𝔭 r = toTowerFrac m 𝔭 (liftTPoly m p) * (v : L) := by
      calc ratFuncToTowerFrac T h𝔭 r
          = ratFuncToTowerFrac T h𝔭 r * (toTowerFrac m 𝔭 (liftTPoly m q.1) * (v : L)) := by
            rw [hq_inv, mul_one]
        _ = (ratFuncToTowerFrac T h𝔭 r * toTowerFrac m 𝔭 (liftTPoly m q.1)) * (v : L) := by ring
        _ = toTowerFrac m 𝔭 (liftTPoly m p) * (v : L) := by rw [hrL]
    rw [hr_eq]; exact mul_mem (toTowerFrac_mem_of_t_mem T h𝔭 W hC htW _) v.2
  have hL_W (z : L) : z ∈ W := by
    let _ : Algebra (RatFunc ℂ) L := (ratFuncToTowerFrac T h𝔭).toAlgebra
    have _ : FiniteDimensional (RatFunc ℂ) L := finiteDimensional_towerFrac T h𝔭
    obtain ⟨Q, hQmon, hQ0⟩ := (Algebra.IsIntegral.of_finite (RatFunc ℂ) L).isIntegral z
    exact LocalSubring.mem_of_isMax_of_isIntegral (ValuationSubring.isMax_toLocalSubring W)
      ⟨Q.map ((ratFuncToTowerFrac T h𝔭).codRestrict W.toLocalSubring.toSubring hrat_W),
        hQmon.map _, by rw [Polynomial.eval₂_map]; exact hQ0⟩
  apply hm; rw [Submodule.eq_bot_iff]; intro w hw; by_contra hw0
  refine (IsLocalRing.mem_maximalIdeal _).mp hw
    (isUnit_iff_exists_inv.mpr ⟨⟨(w : L)⁻¹, hL_W (w : L)⁻¹⟩, Subtype.ext ?_⟩)
  exact mul_inv_cancel₀ fun h0 ↦ hw0 (Subtype.ext h0)

private lemma exists_residue_delta_of_valuationSubring (T : RadicalTower m)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (W : ValuationSubring (towerFrac m 𝔭)) (hC : ∀ c : ℂ, algebraMap ℂ _ c ∈ W)
    (htW : toTowerFrac m 𝔭 (X .t) ∈ W) (t₀ : ℂ)
    (ht₀ : Ideal.Quotient.mk (IsLocalRing.maximalIdeal W) ⟨toTowerFrac m 𝔭 (X .t), htW⟩ =
      residueComplexHom W hC t₀) :
    ∀ k : ℕ, ∀ i : Fin m, i.1 < k →
      ∃ c : ℂ, Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
          ⟨toTowerFrac m 𝔭 (X (.delta i)), toTowerFrac_mem_of_t_mem T h𝔭 W hC htW _⟩ =
        residueComplexHom W hC c := by
  let L := towerFrac m 𝔭
  let _ : Field (W ⧸ IsLocalRing.maximalIdeal W) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal W)
  let mkW := Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
  let ιC := residueComplexHom W hC
  let htoL_W := toTowerFrac_mem_of_t_mem T h𝔭 W hC htW
  intro k; induction k with
  | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    let c_of : Fin m → ℂ := fun j ↦
      if h : j < i then (ih j (lt_of_lt_of_le h (Nat.lt_succ_iff.mp hi))).choose else 0
    let v : TowerVar m → ℂ := TowerVar.elim t₀ c_of
    have hgi : mkW ⟨toTowerFrac m 𝔭 (T.g i), htoL_W _⟩ = ιC (aeval v (T.g i)) := by
      have hstep (f : MvPolynomial (TowerVar m) ℂ) (hf : ∀ d ∈ f.support, ∀ j : Fin m,
          TowerVar.delta j ∈ d.support → j < i) :
          mkW ⟨toTowerFrac m 𝔭 f, htoL_W f⟩ = ιC (aeval v f) := by
        have hcoe1 : (((∑ d ∈ f.support,
            (⟨toTowerFrac m 𝔭 (monomial d (f.coeff d)), htoL_W _⟩ : W) : W)) : L) =
            ∑ d ∈ f.support, toTowerFrac m 𝔭 (monomial d (f.coeff d)) := by
          change W.toSubring.subtype (∑ d ∈ f.support,
            (⟨toTowerFrac m 𝔭 (monomial d (f.coeff d)), htoL_W _⟩ : W)) = _
          exact map_sum W.toSubring.subtype _ _
        have hsumW : (⟨toTowerFrac m 𝔭 f, htoL_W f⟩ : W) =
            ∑ d ∈ f.support, ⟨toTowerFrac m 𝔭 (monomial d (f.coeff d)), htoL_W _⟩ :=
          Subtype.ext (((congrArg (toTowerFrac m 𝔭) f.as_sum).trans (map_sum _ _ _)).trans
            hcoe1.symm)
        rw [hsumW, map_sum]; conv_rhs => rw [f.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hcoe2 : ((⟨algebraMap ℂ L (f.coeff d), hC _⟩ *
            ∏ w ∈ d.support, (⟨toTowerFrac m 𝔭 (X w), htoL_W _⟩ : W) ^ d w : W) : L) =
            algebraMap ℂ L (f.coeff d) * ∏ w ∈ d.support, toTowerFrac m 𝔭 (X w) ^ d w := by
          change W.toSubring.subtype (⟨algebraMap ℂ L (f.coeff d), hC _⟩ *
            ∏ w ∈ d.support, (⟨toTowerFrac m 𝔭 (X w), htoL_W _⟩ : W) ^ d w) = _
          rw [map_mul, map_prod]
          simp only [map_pow]; rfl
        have hmonW : (⟨toTowerFrac m 𝔭 (monomial d (f.coeff d)), htoL_W _⟩ : W) =
            ⟨algebraMap ℂ L (f.coeff d), hC _⟩ *
              ∏ w ∈ d.support, ⟨toTowerFrac m 𝔭 (X w), htoL_W _⟩ ^ d w :=
          Subtype.ext <| by
            have h1 : toTowerFrac m 𝔭 (monomial d (f.coeff d)) =
                algebraMap ℂ L (f.coeff d) * ∏ w ∈ d.support, toTowerFrac m 𝔭 (X w) ^ d w := by
              rw [monomial_eq, map_mul, map_finsuppProd, Finsupp.prod]
              have hprod : (∏ a ∈ d.support, (toTowerFrac m 𝔭) (X a ^ d a)) =
                  ∏ w ∈ d.support, toTowerFrac m 𝔭 (X w) ^ d w :=
                Finset.prod_congr rfl fun w _ ↦ map_pow _ _ _
              rw [hprod, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
            exact h1.trans hcoe2.symm
        rw [hmonW, map_mul, map_prod, monomial_eq, map_mul (aeval v), aeval_C, map_mul,
          Finsupp.prod, map_prod, map_prod]; congr 1
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        rw [map_pow, map_pow, map_pow]; congr 1
        cases w with
        | t => rw [aeval_X]; exact ht₀
        | delta j =>
          have hji := hf d hd j hw
          have hspec := (ih j (lt_of_lt_of_le hji (Nat.lt_succ_iff.mp hi))).choose_spec
          have hvj : v (.delta j) =
              (ih j (lt_of_lt_of_le hji (Nat.lt_succ_iff.mp hi))).choose := by
            change c_of j = _; dsimp only [c_of]; split_ifs; rfl
          rw [aeval_X, hvj]; exact hspec
      exact hstep (T.g i) fun d hd j hj ↦ lt_of_mem_support_g T hd hj
    have hpow0 : (Polynomial.X ^ T.e i - Polynomial.C (aeval v (T.g i))).eval₂ ιC
        (mkW ⟨toTowerFrac m 𝔭 (X (.delta i)), htoL_W _⟩) = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ← hgi, ← map_pow,
        ← map_sub]
      have hE0 : (⟨toTowerFrac m 𝔭 (X (.delta i)), htoL_W _⟩ : W) ^ T.e i -
          ⟨toTowerFrac m 𝔭 (T.g i), htoL_W _⟩ = 0 := Subtype.ext <| by
        have h0 := (toTowerFrac_eq_zero_iff 𝔭 (T.E i)).mpr (h𝔭.1.2 (T.E_mem_ideal i))
        rwa [RadicalTower.E_def, map_sub, map_pow] at h0
      rw [hE0, map_zero]
    obtain ⟨c, hc⟩ := exists_eq_of_eval₂_eq_zero_complex ιC
      (Polynomial.monic_X_pow_sub_C _ (T.e_pos i).ne').ne_zero hpow0
    exact ⟨c, hc.symm⟩

private lemma notMem_X_t_of_valuationSubring (P : RadicalParam T n)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (hlcm : P.towerLcm ∉ 𝔭) {x : Fin n → ℂ} (hx_not : x ∉ P.projAP)
    (W : ValuationSubring (towerFrac m 𝔭)) (hC : ∀ c : ℂ, algebraMap ℂ _ c ∈ W)
    (hX : ∀ j : Fin n, P.apToFrac 𝔭 (X (Sum.inr j)) ∈ W)
    (hdiff : ∀ j : Fin n, P.apToFrac 𝔭 (X (Sum.inr j)) - algebraMap ℂ _ (x j) ∈ W.nonunits)
    (hm : IsLocalRing.maximalIdeal W ≠ ⊥) : toTowerFrac m 𝔭 (X .t) ∉ W := by
  intro htW
  let L := towerFrac m 𝔭
  let htoL_W := toTowerFrac_mem_of_t_mem T h𝔭 W hC htW
  let hap_W := apToFrac_mem_of_t_mem P h𝔭 W hC hX htW
  let _ : Field (W ⧸ IsLocalRing.maximalIdeal W) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal W)
  let mkW := Ideal.Quotient.mk (IsLocalRing.maximalIdeal W)
  let ιC := residueComplexHom W hC
  obtain ⟨t₀, ht₀⟩ := exists_residue_t_of_valuationSubring T h𝔭 W hC htW hm
  have hdelta_c := exists_residue_delta_of_valuationSubring T h𝔭 W hC htW t₀ ht₀
  let δ : Fin m → ℂ := fun i ↦ (hdelta_c m i i.2).choose
  let y : APVar m n → ℂ := Sum.elim (TowerVar.elim t₀ δ) x
  have haeval_y (F : MvPolynomial (APVar m n) ℂ) :
      ιC (aeval y F) = mkW ⟨P.apToFrac 𝔭 F, hap_W F⟩ := by
    let φ : MvPolynomial (APVar m n) ℂ →+* (W ⧸ IsLocalRing.maximalIdeal W) :=
      mkW.comp ((P.apToFrac 𝔭).toRingHom.codRestrict W.toSubring hap_W)
    have hcomp : ιC.comp (aeval (R := ℂ) y).toRingHom = φ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change ιC (aeval y (C c)) = mkW ⟨P.apToFrac 𝔭 (C c), hap_W (C c)⟩
        rw [aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        refine congrArg mkW (Subtype.ext ?_)
        change algebraMap ℂ L c = P.apToFrac 𝔭 (C c)
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      · intro w
        change ιC (aeval y (X w : MvPolynomial (APVar m n) ℂ)) =
          mkW ⟨P.apToFrac 𝔭 (X w : MvPolynomial (APVar m n) ℂ), hap_W (X w)⟩
        rw [aeval_X]; cases w with
        | inl v =>
          have hsub : (⟨P.apToFrac 𝔭 (X (Sum.inl v)), hap_W (X (Sum.inl v))⟩ : W) =
              ⟨toTowerFrac m 𝔭 (X v), htoL_W (X v)⟩ :=
            Subtype.ext (P.apToFrac_X_inl 𝔭 v)
          rw [congrArg mkW hsub]
          cases v with
          | t => exact ht₀.symm
          | delta k => exact (hdelta_c m k k.2).choose_spec.symm
        | inr j =>
          obtain ⟨hdW, hdM⟩ :=
            ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hdiff j)
          have h0 : mkW ⟨P.apToFrac 𝔭 (X (Sum.inr j)) - algebraMap ℂ L (x j), hdW⟩ = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr hdM
          have hsub : (⟨P.apToFrac 𝔭 (X (Sum.inr j)) - algebraMap ℂ L (x j), hdW⟩ : W) =
              ⟨P.apToFrac 𝔭 (X (Sum.inr j)), hap_W _⟩ - ⟨algebraMap ℂ L (x j), hC (x j)⟩ :=
            Subtype.ext rfl
          rw [hsub, map_sub] at h0; exact (sub_eq_zero.mp h0).symm
    exact RingHom.congr_fun hcomp F
  have hyAP : y ∈ P.AP := by
    rw [P.AP_def, P.projDP_eq_biUnion_towerComp, MvPolynomial.mem_zariskiClosure_iff]
    intro F hF
    have hF' : F ∈ MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭) :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun z hz ↦
        hF z (Set.mem_biUnion (x := 𝔭)
          (s := {𝔭 ∈ T.ideal.minimalPrimes | P.towerLcm ∉ 𝔭}) ⟨h𝔭, hlcm⟩ hz)
    rw [P.vanishingIdeal_towerComp_eq_ker h𝔭 hlcm, RingHom.mem_ker] at hF'
    have hW0 : (⟨P.apToFrac 𝔭 F, hap_W F⟩ : W) = 0 := Subtype.ext hF'
    have h0 := haeval_y F
    rw [hW0, map_zero] at h0
    exact ιC.injective (h0.trans (map_zero _).symm)
  exact hx_not ⟨y, hyAP, rfl⟩

private lemma valuationSubring_eq_of_comap_maximalIdeal_eq {K O : Type*} [Field K] [CommRing O]
    [IsDedekindDomain O] [Algebra O K] [IsFractionRing O K]
    {W₁ W₂ : ValuationSubring K}
    (f₁ : O →+* W₁) (hf₁ : W₁.subtype.comp f₁ = algebraMap O K)
    (f₂ : O →+* W₂) (hf₂ : W₂.subtype.comp f₂ = algebraMap O K)
    {𝔪 : Ideal O} (h𝔪_ne : 𝔪 ≠ ⊥)
    (hm₁ : (IsLocalRing.maximalIdeal W₁).comap f₁ = 𝔪)
    (hm₂ : (IsLocalRing.maximalIdeal W₂).comap f₂ = 𝔪) : W₁ = W₂ := by
  have : 𝔪.IsPrime := hm₁ ▸ Ideal.IsPrime.comap _
  let D := Localization.AtPrime 𝔪
  have _ : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O h𝔪_ne D
  have hsub_nzd : 𝔪.primeCompl ≤ nonZeroDivisors O := fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ 𝔪.zero_mem)
  have hO_inj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  let ιD : D →+* K := IsLocalization.lift (M := 𝔪.primeCompl) (g := algebraMap O K) fun s ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2
      ((hO_inj (h0.trans (map_zero _).symm) : s.1 = 0) ▸ 𝔪.zero_mem)
  have hιD_inj : Function.Injective ιD := by
    rw [IsLocalization.lift_injective_iff]; intro x y
    have h1 : Function.Injective (algebraMap O D) := IsLocalization.injective D hsub_nzd
    exact ⟨fun h ↦ by rw [h1 h], fun h ↦ by rw [hO_inj h]⟩
  let _ : Algebra D K := ιD.toAlgebra
  have _ : IsFractionRing D K :=
    { map_units := fun s ↦ isUnit_iff_ne_zero.mpr
        (mt (map_eq_zero_iff ιD hιD_inj).mp (nonZeroDivisors.ne_zero s.2))
      surj := fun y ↦ by
        obtain ⟨⟨r, s⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors O) y
        have hs_ne : algebraMap O D s.1 ≠ 0 :=
          mt (map_eq_zero_iff _ (IsLocalization.injective D hsub_nzd)).mp
            (nonZeroDivisors.ne_zero s.2)
        refine ⟨(algebraMap O D r, ⟨algebraMap O D s.1, mem_nonZeroDivisors_of_ne_zero hs_ne⟩), ?_⟩
        change y * ιD (algebraMap O D s.1) = ιD (algebraMap O D r)
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq]; exact hy
      exists_of_eq := fun h ↦ ⟨1, by simp [hιD_inj h]⟩ }
  have hrange (W : ValuationSubring K) (f0 : O →+* W) (hf0 : W.subtype.comp f0 = algebraMap O K)
      (hm : (IsLocalRing.maximalIdeal W).comap f0 = 𝔪) : W.toSubring = ιD.range := by
    let f : D →+* W := IsLocalization.lift (M := 𝔪.primeCompl) (g := f0) fun s ↦ by
      by_contra hnu; exact s.2 (hm ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hcomp : W.subtype.comp f = ιD := IsLocalization.ringHom_ext 𝔪.primeCompl
      (RingHom.ext fun x ↦ by
        change W.subtype (f (algebraMap O D x)) = ιD (algebraMap O D x)
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq, ← RingHom.comp_apply, hf0])
    apply le_antisymm
    · intro y hyW
      by_cases hy0 : y = 0
      · exact hy0 ▸ zero_mem ιD.range
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := D)
      have hfϖ_nu : ¬ IsUnit (f ϖ) := by
        obtain ⟨⟨r, s⟩, hϖ_eq⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl ϖ
        dsimp only at hϖ_eq
        have hr_mem : r ∈ 𝔪 := by
          by_contra hr_nmem
          have hmul : ϖ * algebraMap O D s.1 = algebraMap O D r := by
            rw [← hϖ_eq]; exact IsLocalization.mk'_spec D r s
          exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left
            (hmul.symm ▸ IsLocalization.map_units D (⟨r, hr_nmem⟩ : 𝔪.primeCompl)))
        have hfr : f (algebraMap O D r) ∈ IsLocalRing.maximalIdeal W := by
          rw [IsLocalization.lift_eq]; rwa [← Ideal.mem_comap, hm]
        have hfϖ_mem : f ϖ ∈ IsLocalRing.maximalIdeal W := by
          rw [← hϖ_eq, IsLocalization.mk'_eq_mul_mk'_one, map_mul]
          exact Ideal.mul_mem_right _ _ hfr
        exact (IsLocalRing.mem_maximalIdeal _).mp hfϖ_mem
      obtain ⟨n, u, hy_eq⟩ :=
        IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := K) hϖ hy0
      rcases le_or_gt 0 n with hn | hn
      · refine ⟨u.val * ϖ ^ n.toNat, ?_⟩
        rw [hy_eq, Units.smul_def, Algebra.smul_def, map_mul, map_pow]
        change ιD u.val * ιD ϖ ^ n.toNat = ιD u.val * ιD ϖ ^ n
        rw [← zpow_natCast, Int.toNat_of_nonneg hn]
      · exfalso; let k := (-n).toNat; have hk_pos : 0 < k := by omega
        have hnk : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hmulK : ιD ϖ ^ k * y = ιD u.val := by
          rw [hy_eq, Units.smul_def, Algebra.smul_def]
          change ιD ϖ ^ k * (ιD u.val * ιD ϖ ^ n) = ιD u.val
          rw [← mul_assoc, mul_comm (ιD ϖ ^ k), mul_assoc, ← zpow_natCast, hnk,
            ← zpow_add₀ (mt (map_eq_zero_iff ιD hιD_inj).mp hϖ.ne_zero), neg_add_cancel, zpow_zero,
            mul_one]
        have hmulW : f ϖ ^ k * ⟨y, hyW⟩ = f u.val := Subtype.ext (by
          change W.subtype (f ϖ ^ k * ⟨y, hyW⟩) = W.subtype (f u.val)
          rw [map_mul, map_pow, ← RingHom.comp_apply, ← RingHom.comp_apply, hcomp]; exact hmulK)
        have hfu : IsUnit (f u.val) := u.isUnit.map f; rw [← hmulW] at hfu
        exact hfϖ_nu ((isUnit_pow_iff hk_pos.ne').mp (isUnit_of_mul_isUnit_left hfu))
    · rintro _ ⟨d, rfl⟩; rw [← hcomp]; exact (f d).2
  exact ValuationSubring.toSubring_injective
    ((hrange W₁ f₁ hf₁ hm₁).trans (hrange W₂ f₂ hf₂ hm₂).symm)

private lemma eq_of_sub_mem_nonunits_valuationSubring {L : Type*} [Field L] [Algebra ℂ L]
    (W : ValuationSubring L) (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ W) {z : L} {c₁ c₂ : ℂ}
    (h1 : z - algebraMap ℂ L c₁ ∈ W.nonunits) (h2 : z - algebraMap ℂ L c₂ ∈ W.nonunits) :
    c₁ = c₂ := by
  obtain ⟨_, hm1⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp h1
  obtain ⟨_, hm2⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp h2
  have hdiff : (⟨algebraMap ℂ L (c₂ - c₁), hC (c₂ - c₁)⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
    convert Submodule.sub_mem _ hm1 hm2 using 1
    apply Subtype.ext
    change algebraMap ℂ L (c₂ - c₁) = (z - algebraMap ℂ L c₁) - (z - algebraMap ℂ L c₂)
    rw [map_sub]; ring
  by_contra hne; have hne' : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine (IsLocalRing.mem_maximalIdeal _).mp hdiff
    (isUnit_iff_exists_inv.mpr ⟨⟨algebraMap ℂ L (c₂ - c₁)⁻¹, hC _⟩, Subtype.ext ?_⟩)
  change algebraMap ℂ L (c₂ - c₁) * algebraMap ℂ L (c₂ - c₁)⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ hne', map_one]

private noncomputable def towerFracFinrank (T : RadicalTower m)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) : ℕ :=
  let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭) := (ratFuncToTowerFrac T h𝔭).toAlgebra
  Module.finrank (RatFunc ℂ) (towerFrac m 𝔭)

private lemma ncard_zariskiClosure_img_diff_projAP_le_aux (P : RadicalParam T n)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (hlcm : P.towerLcm ∉ 𝔭) :
    (MvPolynomial.zariskiClosure ℂ
      ((fun y : APVar m n → ℂ ↦ fun j ↦ y (Sum.inr j)) '' P.towerComp 𝔭) \ P.projAP).ncard ≤
      towerFracFinrank T h𝔭 := by
  let L := towerFrac m 𝔭
  let fInf : RatFunc ℂ →+* L := (ratFuncToTowerFrac T h𝔭).comp ratFuncInvEquiv.toRingHom
  let _ : Algebra (RatFunc ℂ) L := fInf.toAlgebra
  obtain ⟨hfinL, hfinrank_eq⟩ := finiteDimensional_and_finrank_comp_equiv (ratFuncToTowerFrac T h𝔭)
    ratFuncInvEquiv (finiteDimensional_towerFrac T h𝔭)
  have _ : FiniteDimensional (RatFunc ℂ) L := hfinL
  let _ : Algebra (Polynomial ℂ) L :=
    (fInf.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  have _ : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.IsTorsionFree.of_smul_eq_zero fun p y hp ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at hp
      exact hp.imp (fun h ↦ IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
        ((fInf.injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)) id
  let Or := integralClosure (Polynomial ℂ) L
  have _ : IsDedekindDomain Or := integralClosure.isDedekindDomain (Polynomial ℂ) (RatFunc ℂ) L
  have _ : Module.Free (Polynomial ℂ) Or :=
    IsIntegralClosure.module_free (Polynomial ℂ) (RatFunc ℂ) L Or
  have _ : Module.Finite (Polynomial ℂ) Or :=
    IsIntegralClosure.finite (Polynomial ℂ) (RatFunc ℂ) L Or
  have hrank : Module.finrank (Polynomial ℂ) Or = towerFracFinrank T h𝔭 :=
    (IsIntegralClosure.rank (Polynomial ℂ) (RatFunc ℂ) L Or).trans hfinrank_eq
  have _ : IsFractionRing Or L := by
    have _ : IsLocalization (Algebra.algebraMapSubmonoid Or (nonZeroDivisors (Polynomial ℂ))) L :=
      IsIntegralClosure.isLocalization (Polynomial ℂ) (RatFunc ℂ) L Or
    exact
      { map_units := fun s ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ nonZeroDivisors.ne_zero s.2
          (Subtype.ext h0))
        surj := fun y ↦ by
          obtain ⟨⟨r, s⟩, hy⟩ := IsLocalization.surj
            (Algebra.algebraMapSubmonoid Or (nonZeroDivisors (Polynomial ℂ))) y
          obtain ⟨p, hp, hps⟩ := s.2
          have hs_ne : s.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hp
            (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) ((fInf.injective (by
              have : (algebraMap (Polynomial ℂ) Or p : L) = 0 := by rw [hps, h0]; rfl
              exact this.trans (map_zero _).symm)).trans (map_zero _).symm))
          exact ⟨(r, ⟨s.1, mem_nonZeroDivisors_of_ne_zero hs_ne⟩), hy⟩
        exists_of_eq := fun h ↦ ⟨1, by simp [Subtype.ext h]⟩ }
  let uO : Or := algebraMap (Polynomial ℂ) Or Polynomial.X
  have huO_val : (uO : L) = (toTowerFrac m 𝔭 (X .t))⁻¹ := by
    change ratFuncToTowerFrac T h𝔭 (ratFuncInvHom RatFunc.X) = _
    rw [ratFuncInvHom_X, map_inv₀]
    change (ratFuncToTowerFrac T h𝔭 (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X))⁻¹ = _
    rw [ratFuncToTowerFrac_algebraMap, liftTPoly_X]
  let Smax : Set (Ideal Or) := {𝔪 : Ideal Or | 𝔪.IsMaximal ∧ uO ∈ 𝔪}
  have hSmax : Smax.Finite ∧ Smax.ncard ≤ towerFracFinrank T h𝔭 := by
    simpa [Smax, uO, hrank] using ncard_maximal_containing_X_le (R := Or)
  let img := (fun y : APVar m n → ℂ ↦ y ∘ Sum.inr) '' P.towerComp 𝔭
  let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] L := (P.apToFrac 𝔭).comp (rename Sum.inr)
  have hker_ψ : RingHom.ker ψ.toRingHom = MvPolynomial.vanishingIdeal ℂ img := by
    dsimp only [img]
    rw [RadicalParam.vanishingIdeal_image_comp_eq_comap, P.vanishingIdeal_towerComp_eq_ker h𝔭 hlcm]
    ext f; rfl
  have hval_of (x : Fin n → ℂ) (hx : x ∈ MvPolynomial.zariskiClosure ℂ img \ P.projAP) :
      ∃ W : ValuationSubring L, ∃ fOW : Or →+* W, W.subtype.comp fOW = algebraMap Or L ∧
        (∀ c : ℂ, algebraMap ℂ L c ∈ W) ∧
        (∀ j : Fin n, ψ (X j) - algebraMap ℂ L (x j) ∈ W.nonunits) ∧
        (IsLocalRing.maximalIdeal W).comap fOW ∈ Smax := by
    have hkx : RingHom.ker ψ.rangeRestrict.toRingHom ≤ RingHom.ker (aeval (R := ℂ) x).toRingHom :=
      fun f hf ↦ (MvPolynomial.mem_zariskiClosure_iff.mp hx.1) f
        (MvPolynomial.mem_vanishingIdeal_iff.mp (by rw [← hker_ψ]; exact congrArg Subtype.val hf))
    let eR := Ideal.quotientKerAlgEquivOfSurjective ψ.rangeRestrict_surjective
    let evx : ψ.range →ₐ[ℂ] ℂ :=
      (Ideal.Quotient.liftₐ (RingHom.ker ψ.rangeRestrict.toRingHom) (aeval x) hkx).comp
        eR.symm.toAlgHom
    have hevx_apply (f : MvPolynomial (Fin n) ℂ) : evx ⟨ψ f, ⟨f, rfl⟩⟩ = aeval x f := by
      change Ideal.Quotient.liftₐ _ (aeval x) hkx (eR.symm (ψ.rangeRestrict f)) = aeval x f
      rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]; rfl
    let nx : Ideal ψ.range.toSubring := RingHom.ker evx.toRingHom
    have hmem_nx (j : Fin n) :
        (⟨ψ (X j - C (x j)), ⟨X j - C (x j), rfl⟩⟩ : ψ.range.toSubring) ∈ nx := by
      change evx ⟨ψ (X j - C (x j)), ⟨X j - C (x j), rfl⟩⟩ = 0; rw [hevx_apply]; simp
    have hnx_ne_top : nx ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : ψ.range.toSubring) ∈ nx := htop.symm ▸ Submodule.mem_top
      have h0 : evx 1 = 0 := h1; rw [map_one] at h0; exact one_ne_zero h0
    have hnx_ne_bot : nx ≠ ⊥ := fun hbot ↦ by
      have hnotrad : P.towerLcm ∉ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ 𝔭) := by
        rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, h𝔭.1.1.radical]
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hnotrad; push Not at hnotrad
      obtain ⟨v, hv𝔭, hvlcm⟩ := hnotrad
      let y : APVar m n → ℂ := Sum.elim v fun j ↦ aeval v (P.p j) / aeval v (P.q j)
      have hy : y ∈ P.towerComp 𝔭 := by
        rw [P.towerComp_def]
        exact ⟨hv𝔭, hvlcm, fun _ ↦ rfl⟩
      apply hx.2; refine ⟨y, ?_, funext fun j ↦ ?_⟩
      · rw [P.AP_def, P.projDP_eq_biUnion_towerComp]
        exact (MvPolynomial.zariskiClosure ℂ).le_closure _ (Set.mem_biUnion ⟨h𝔭, hlcm⟩ hy)
      · have hmj := hmem_nx j; rw [hbot, Ideal.mem_bot] at hmj
        have hker : X j - C (x j) ∈ MvPolynomial.vanishingIdeal ℂ img := by
          rw [← hker_ψ]; exact congrArg Subtype.val hmj
        have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hker) _ ⟨y, hy, rfl⟩
        rw [map_sub, aeval_X, aeval_C] at h0; exact sub_eq_zero.mp h0
    obtain ⟨W, hSW, hnxW⟩ := Ideal.image_subset_nonunits_valuationSubring nx hnx_ne_top
    have hCW : ∀ c : ℂ, algebraMap ℂ L c ∈ W := fun c ↦
      hSW ⟨C c, by change ψ (C c) = algebraMap ℂ L c; rw [← MvPolynomial.algebraMap_eq,
        AlgHom.commutes]⟩
    have hmW_ne : IsLocalRing.maximalIdeal W ≠ ⊥ := fun hbot ↦ hnx_ne_bot <| by
      rw [Submodule.eq_bot_iff]; intro a ha
      obtain ⟨_, haM⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
        (hnxW ⟨a, ha, rfl⟩)
      rw [hbot, Ideal.mem_bot] at haM
      exact Subtype.ext (show (a : L) = 0 from congrArg Subtype.val haM)
    have hdiff_nu (j : Fin n) : ψ (X j) - algebraMap ℂ L (x j) ∈ W.nonunits := by
      have h := hnxW ⟨_, hmem_nx j, rfl⟩; change ψ (X j - C (x j)) ∈ W.nonunits at h
      simpa [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] using h
    have ht_nmem : toTowerFrac m 𝔭 (X .t) ∉ W :=
      notMem_X_t_of_valuationSubring P h𝔭 hlcm hx.2 W hCW (fun j ↦ hSW ⟨X j, by simp [ψ]⟩)
        (fun j ↦ by simpa [ψ] using hdiff_nu j) hmW_ne
    have huW : (uO : L) ∈ W := by
      rw [huO_val]; exact (W.mem_or_inv_mem (toTowerFrac m 𝔭 (X .t))).resolve_left ht_nmem
    have hpoly_W (p : Polynomial ℂ) : algebraMap (Polynomial ℂ) L p ∈ W := by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        refine mul_mem ?_ (pow_mem huW k)
        have h1 : algebraMap (Polynomial ℂ) L (Polynomial.C c) = algebraMap ℂ L c := by
          change ratFuncToTowerFrac T h𝔭 (ratFuncInvHom (RatFunc.C c)) = _
          rw [ratFuncInvHom_C]
          change ratFuncToTowerFrac T h𝔭 (algebraMap _ _ (Polynomial.C c)) = _
          rw [ratFuncToTowerFrac_algebraMap, liftTPoly_C, ← MvPolynomial.algebraMap_eq,
            AlgHom.commutes]
        rw [h1]; exact hCW c
    have hOW : ∀ a : Or, (a : L) ∈ W := fun ⟨y, P, hPmon, hP0⟩ ↦
      LocalSubring.mem_of_isMax_of_isIntegral (ValuationSubring.isMax_toLocalSubring W)
        ⟨P.map ((algebraMap (Polynomial ℂ) L).codRestrict W.toLocalSubring.toSubring hpoly_W),
          hPmon.map _, by rw [Polynomial.eval₂_map]; exact hP0⟩
    let fOW : Or →+* W := (algebraMap Or L).codRestrict W.toSubring hOW
    have huO_mem_M : uO ∈ (IsLocalRing.maximalIdeal W).comap fOW := by
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]; intro huUnit
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp huUnit
      have hv_eq : (v : L) = toTowerFrac m 𝔭 (X .t) := by
        have h1 : (uO : L) * (v : L) = 1 := congrArg Subtype.val hv; rw [huO_val] at h1
        have h2 := congrArg (toTowerFrac m 𝔭 (X .t) * ·) h1
        rwa [← mul_assoc, mul_inv_cancel₀ (toTowerFrac_X_t_ne_zero T h𝔭), one_mul, mul_one] at h2
      exact ht_nmem (hv_eq ▸ v.2)
    have h𝔪_ne_bot : (IsLocalRing.maximalIdeal W).comap fOW ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Ideal.mem_bot] at huO_mem_M
      have h0 : (uO : L) = 0 := congrArg Subtype.val huO_mem_M
      rw [huO_val, inv_eq_zero] at h0; exact toTowerFrac_X_t_ne_zero T h𝔭 h0
    exact ⟨W, fOW, rfl, hCW, hdiff_nu, (Ideal.IsPrime.comap _).isMaximal h𝔪_ne_bot, huO_mem_M⟩
  classical
  let fMap : (Fin n → ℂ) → Ideal Or := fun x ↦
    if hx : x ∈ MvPolynomial.zariskiClosure ℂ img \ P.projAP then
      (IsLocalRing.maximalIdeal (hval_of x hx).choose).comap (hval_of x hx).choose_spec.choose
    else ⊥
  have hmaps : Set.MapsTo fMap (MvPolynomial.zariskiClosure ℂ img \ P.projAP) Smax := fun x hx ↦ by
    dsimp only [fMap]; split_ifs; exact (hval_of x hx).choose_spec.choose_spec.2.2.2
  have hinj : Set.InjOn fMap (MvPolynomial.zariskiClosure ℂ img \ P.projAP) := by
    intro x₁ hx₁ x₂ hx₂ heq; dsimp only [fMap] at heq; split_ifs at heq
    let W₁ := (hval_of x₁ hx₁).choose; let fOW₁ := (hval_of x₁ hx₁).choose_spec.choose
    have hspec₁ := (hval_of x₁ hx₁).choose_spec.choose_spec
    let W₂ := (hval_of x₂ hx₂).choose; let fOW₂ := (hval_of x₂ hx₂).choose_spec.choose
    have hspec₂ := (hval_of x₂ hx₂).choose_spec.choose_spec
    have h𝔪_ne : (IsLocalRing.maximalIdeal W₁).comap fOW₁ ≠ ⊥ := fun hbot ↦ by
      have h0 : (uO : L) = 0 := congrArg Subtype.val (Ideal.mem_bot.mp (hbot ▸ hspec₁.2.2.2.2))
      rw [huO_val, inv_eq_zero] at h0; exact toTowerFrac_X_t_ne_zero T h𝔭 h0
    have hWeq : W₁ = W₂ := valuationSubring_eq_of_comap_maximalIdeal_eq fOW₁ hspec₁.1 fOW₂ hspec₂.1
      h𝔪_ne rfl heq.symm
    exact funext fun j ↦ eq_of_sub_mem_nonunits_valuationSubring W₁ hspec₁.2.1
      (hspec₁.2.2.1 j) (hWeq.symm ▸ hspec₂.2.2.1 j)
  exact (Set.ncard_le_ncard_of_injOn fMap hmaps hinj hSmax.1).trans hSmax.2

private lemma sum_finrank_towerFrac_le_eProd (T : RadicalTower m)
    (s : Finset (Ideal (MvPolynomial (TowerVar m) ℂ)))
    (hs : ∀ 𝔭 ∈ s, 𝔭 ∈ T.ideal.minimalPrimes) :
    ∑ 𝔭 : s, (have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1; towerFracFinrank T (hs 𝔭.1 𝔭.2)) ≤
      T.eProd := by
  classical
  let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let ratIdeal : Ideal (MvPolynomial (Fin m) (RatFunc ℂ)) :=
    Ideal.span (Set.range fun i : Fin m ↦
      MvPolynomial.map ι (RadicalTower.splitPolyEquiv m (T.E i)))
  let B := MvPolynomial (Fin m) (RatFunc ℂ) ⧸ ratIdeal
  let mkB : MvPolynomial (Fin m) (RatFunc ℂ) →ₐ[RatFunc ℂ] B :=
    Ideal.Quotient.mkₐ (RatFunc ℂ) ratIdeal
  let A (k : ℕ) : Subalgebra (RatFunc ℂ) B :=
    Algebra.adjoin (RatFunc ℂ) {b | ∃ i : Fin m, i.1 < k ∧ b = mkB (X i)}
  have hAk : ∀ k : ℕ, FiniteDimensional (RatFunc ℂ) (A k) ∧
      Module.finrank (RatFunc ℂ) (A k) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), T.e i := by
    intro k; induction k with
    | zero =>
      have hbot : A 0 = ⊥ :=
        eq_bot_iff.mpr (Algebra.adjoin_le fun _ ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _))
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < 0) = ∅ := by ext i; simp
      rw [hfilt, Finset.prod_empty]
      have hsp : ∀ x : A 0, ∃ c : RatFunc ℂ, c • (1 : A 0) = x := fun x ↦ by
        obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hbot ▸ x.2 : x.1 ∈ (⊥ : Subalgebra (RatFunc ℂ) B))
        exact ⟨c, Subtype.ext ((Algebra.smul_def c (1 : B)).trans (by rw [mul_one, hc]))⟩
      have htop : Submodule.span (RatFunc ℂ) {(1 : A 0)} = ⊤ :=
        eq_top_iff.mpr fun x _ ↦
          let ⟨c, hc⟩ := hsp x; hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      have hfin0 : FiniteDimensional (RatFunc ℂ) (A 0) :=
        Module.finite_def.mpr ⟨{(1 : A 0)}, by simpa using htop⟩
      exact ⟨hfin0, finrank_le_one_iff.mpr ⟨1, hsp⟩⟩
    | succ k ih =>
      obtain ⟨hfin_k, hrank_k⟩ := ih
      by_cases hk : k < m
      · let i₀ : Fin m := ⟨k, hk⟩; let δ : B := mkB (X i₀)
        have hpow_mem : δ ^ T.e i₀ ∈ A k := by
          have hE0 : mkB (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m (T.E i₀))) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i₀, rfl⟩)
          rw [RadicalTower.E_def, map_sub, map_pow, RadicalTower.splitPolyEquiv_X_delta, map_sub,
            map_pow, map_X, map_sub, map_pow] at hE0
          rw [show δ ^ T.e i₀ = mkB (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m (T.g i₀)))
            from sub_eq_zero.mp hE0, (T.g i₀).as_sum, map_sum, map_sum, map_sum]
          refine sum_mem fun d hd ↦ ?_
          rw [monomial_eq, map_mul, map_mul, map_mul, map_finsuppProd, map_finsuppProd,
            map_finsuppProd]
          refine mul_mem ?_ (prod_mem fun v hv ↦ ?_)
          · rw [RadicalTower.splitPolyEquiv_C, map_C, ← MvPolynomial.algebraMap_eq,
              AlgHom.commutes]
            exact Subalgebra.algebraMap_mem _ _
          · dsimp only; rw [map_pow, map_pow, map_pow]; refine pow_mem ?_ _
            cases v with
            | t =>
              rw [RadicalTower.splitPolyEquiv_X_t, map_C, ← MvPolynomial.algebraMap_eq,
                AlgHom.commutes]
              exact Subalgebra.algebraMap_mem _ _
            | delta j =>
              rw [RadicalTower.splitPolyEquiv_X_delta, map_X]
              exact Algebra.subset_adjoin ⟨j, lt_of_mem_support_g T hd hv, rfl⟩
        let g₀ : A k := ⟨δ ^ T.e i₀, hpow_mem⟩
        let Φ : (Fin (T.e i₀) → A k) →ₗ[RatFunc ℂ] B :=
          { toFun := fun c ↦ ∑ r, (c r : B) * δ ^ r.1
            map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r c ↦ by simp [Finset.smul_sum] }
        have hmem_single (a : A k) (r : Fin (T.e i₀)) : (a : B) * δ ^ r.1 ∈ LinearMap.range Φ :=
          ⟨Pi.single r a, by
            simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
              (fun h ↦ absurd (Finset.mem_univ r) h)]; simp⟩
        have hmul_δ (x : B) (hx : x ∈ LinearMap.range Φ) : x * δ ∈ LinearMap.range Φ := by
          obtain ⟨c, rfl⟩ := hx; change (∑ r, (c r : B) * δ ^ r.1) * δ ∈ _
          rw [Finset.sum_mul]; refine sum_mem fun r _ ↦ ?_
          rw [mul_assoc, ← pow_succ]
          by_cases hlt : r.1 + 1 < T.e i₀
          · exact hmem_single (c r) ⟨r.1 + 1, hlt⟩
          · have heq : r.1 + 1 = T.e i₀ := by omega
            rw [heq]; simpa [g₀] using hmem_single (c r * g₀) ⟨0, T.e_pos i₀⟩
        have hmul_δ_pow (x : B) (hx : x ∈ LinearMap.range Φ) (r : ℕ) :
            x * δ ^ r ∈ LinearMap.range Φ := by
          induction r with
          | zero => simpa using hx
          | succ r hr => rw [pow_succ, ← mul_assoc]; exact hmul_δ _ hr
        have hrange_mul (x y : B) (hx : x ∈ LinearMap.range Φ) (hy : y ∈ LinearMap.range Φ) :
            x * y ∈ LinearMap.range Φ := by
          obtain ⟨c, rfl⟩ := hx; change (∑ r, (c r : B) * δ ^ r.1) * y ∈ _
          rw [Finset.sum_mul]; refine sum_mem fun r _ ↦ ?_
          rw [mul_right_comm]; refine hmul_δ_pow _ ?_ r.1
          obtain ⟨d, rfl⟩ := hy; refine ⟨fun s ↦ c r * d s, ?_⟩
          change ∑ s, ((c r : B) * (d s : B)) * δ ^ s.1 = (c r : B) * ∑ s, (d s : B) * δ ^ s.1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
        let Ssub : Subalgebra (RatFunc ℂ) B :=
          { LinearMap.range Φ with
            one_mem' := by simpa using hmem_single 1 ⟨0, T.e_pos i₀⟩
            mul_mem' := fun hx hy ↦ hrange_mul _ _ hx hy
            algebraMap_mem' := fun c ↦ by
              rw [Algebra.algebraMap_eq_smul_one]
              exact Submodule.smul_mem _ c (by simpa using hmem_single 1 ⟨0, T.e_pos i₀⟩) }
        have hle : A (k + 1) ≤ Ssub := Algebra.adjoin_le fun b ⟨i, hi, hb⟩ ↦ by
          rw [hb]; change mkB (X i) ∈ LinearMap.range Φ
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · simpa using hmem_single ⟨mkB (X i), Algebra.subset_adjoin ⟨i, hlt, rfl⟩⟩
              ⟨0, T.e_pos i₀⟩
          · have : i = i₀ := Fin.ext heq; subst this
            simpa [δ] using hmul_δ 1 (by simpa using hmem_single 1 ⟨0, T.e_pos i₀⟩)
        have hle_sub : (A (k + 1)).toSubmodule ≤ LinearMap.range Φ := hle
        have hfin_next : FiniteDimensional (RatFunc ℂ) (A (k + 1)) :=
          Submodule.finiteDimensional_of_le hle_sub
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i₀]; omega
        have hi0_nmem : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by simp [i₀]
        refine ⟨hfin_next, ?_⟩
        calc Module.finrank (RatFunc ℂ) (A (k + 1))
            ≤ Module.finrank (RatFunc ℂ) (LinearMap.range Φ) := Submodule.finrank_mono hle_sub
          _ ≤ Module.finrank (RatFunc ℂ) (Fin (T.e i₀) → A k) := Φ.finrank_range_le
          _ = T.e i₀ * Module.finrank (RatFunc ℂ) (A k) := by
              rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
          _ ≤ T.e i₀ * ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), T.e i :=
              Nat.mul_le_mul_left _ hrank_k
          _ = ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1), T.e i := by
              rw [hfilt, Finset.prod_insert hi0_nmem]
      · have hset : {b : B | ∃ i : Fin m, i.1 < k + 1 ∧ b = mkB (X i)} =
            {b : B | ∃ i : Fin m, i.1 < k ∧ b = mkB (X i)} := by
          ext b; simp only [Set.mem_ofPred_eq]
          exact exists_congr fun i ↦ and_congr_left fun _ ↦
            ⟨fun _ ↦ lt_of_lt_of_le i.2 (not_lt.mp hk), fun h ↦ Nat.lt_succ_of_lt h⟩
        have hAeq : A (k + 1) = A k := by dsimp only [A]; rw [hset]
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1) =
            Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ lt_of_lt_of_le i.2 (not_lt.mp hk), fun h ↦ Nat.lt_succ_of_lt h⟩
        rw [hAeq, hfilt]; exact ⟨hfin_k, hrank_k⟩
  have hAm_top : A m = ⊤ := eq_top_iff.mpr fun b _ ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem (f : MvPolynomial (Fin m) (RatFunc ℂ)) : mkB f ∈ A m := by
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha => rw [map_mul]; exact mul_mem ha (Algebra.subset_adjoin ⟨i, i.2, rfl⟩)
    exact hmem f
  let eB : A m ≃ₗ[RatFunc ℂ] B :=
    ((Subalgebra.equivOfEq _ _ hAm_top).trans Subalgebra.topEquiv).toLinearEquiv
  have _ : FiniteDimensional (RatFunc ℂ) B := by have _ := (hAk m).1; exact Module.Finite.equiv eB
  have hfinB : Module.finrank (RatFunc ℂ) B ≤ T.eProd := by
    rw [← eB.finrank_eq]
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
    simpa [hfilt, T.eProd_def] using (hAk m).2
  have hpi (𝔭 : s) :
      have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1
      let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭.1) :=
        (ratFuncToTowerFrac T (hs 𝔭.1 𝔭.2)).toAlgebra
      ∃ π : B →ₐ[RatFunc ℂ] towerFrac m 𝔭.1, Function.Surjective π ∧
        ∀ h : MvPolynomial (TowerVar m) ℂ,
          π (Ideal.Quotient.mk ratIdeal (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m h))) =
            toTowerFrac m 𝔭.1 h := by
    have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1
    let L := towerFrac m 𝔭.1
    let _ : Algebra (RatFunc ℂ) L := (ratFuncToTowerFrac T (hs 𝔭.1 𝔭.2)).toAlgebra
    let ev : MvPolynomial (Fin m) (RatFunc ℂ) →ₐ[RatFunc ℂ] L :=
      aeval fun i : Fin m ↦ toTowerFrac m 𝔭.1 (X (.delta i))
    have hev_split (h : MvPolynomial (TowerVar m) ℂ) :
        ev (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m h)) = toTowerFrac m 𝔭.1 h := by
      have hcomp : ev.toRingHom.comp ((MvPolynomial.map ι).comp
          (RadicalTower.splitPolyEquiv m).toRingHom) = (toTowerFrac m 𝔭.1).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; change ev (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m (C c))) = _
          rw [RadicalTower.splitPolyEquiv_C, map_C, aeval_C]
          exact (ratFuncToTowerFrac_algebraMap T (hs 𝔭.1 𝔭.2) (Polynomial.C c)).trans
            (by rw [liftTPoly_C]; rfl)
        · rintro (_ | i)
          · change ev (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m (X .t))) = _
            rw [RadicalTower.splitPolyEquiv_X_t, map_C, aeval_C]
            exact (ratFuncToTowerFrac_algebraMap T (hs 𝔭.1 𝔭.2) Polynomial.X).trans
              (by rw [liftTPoly_X]; rfl)
          · change ev (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m (X (.delta i)))) = _
            rw [RadicalTower.splitPolyEquiv_X_delta, map_X, aeval_X]; rfl
      exact RingHom.congr_fun hcomp h
    have hkill : ∀ f ∈ ratIdeal, ev f = 0 := fun f hf ↦ by
      refine Submodule.span_induction ?_ (map_zero ev)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by change ev (r * a) = 0; rw [map_mul, ha, mul_zero]) hf
      rintro _ ⟨i, rfl⟩
      rw [hev_split]; exact (toTowerFrac_eq_zero_iff 𝔭.1 _).mpr ((hs 𝔭.1 𝔭.2).1.2 (T.E_mem_ideal i))
    let π : B →ₐ[RatFunc ℂ] L := Ideal.Quotient.liftₐ ratIdeal ev hkill
    have hπ_surj : Function.Surjective π := by
      have _ : FiniteDimensional (RatFunc ℂ) π.range :=
        Module.Finite.of_surjective π.rangeRestrict.toLinearMap π.rangeRestrict_surjective
      have _ : Algebra.IsIntegral (RatFunc ℂ) π.range := Algebra.IsIntegral.of_finite _ _
      have hfield : IsField π.range :=
        (Algebra.IsIntegral.isField_iff_isField (R := RatFunc ℂ) (S := π.range)
          (algebraMap (RatFunc ℂ) π.range).injective).mp (Field.toIsField (RatFunc ℂ))
      intro z
      obtain ⟨⟨r, t⟩, hz⟩ :=
        IsLocalization.surj (nonZeroDivisors (MvPolynomial (TowerVar m) ℂ ⧸ 𝔭.1)) z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := 𝔭.1) r
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := 𝔭.1) t.1
      have hfm : toTowerFrac m 𝔭.1 f ∈ π.range := ⟨Ideal.Quotient.mk ratIdeal
        (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m f)), hev_split f⟩
      have hgm : toTowerFrac m 𝔭.1 g ∈ π.range := ⟨Ideal.Quotient.mk ratIdeal
        (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m g)), hev_split g⟩
      have hgne : (⟨toTowerFrac m 𝔭.1 g, hgm⟩ : π.range) ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero t.2 (by
          rw [← hg, Ideal.Quotient.eq_zero_iff_mem]
          exact (toTowerFrac_eq_zero_iff 𝔭.1 g).mp (congrArg Subtype.val h0))
      obtain ⟨u, hu⟩ := hfield.mul_inv_cancel hgne
      have hEq : z = toTowerFrac m 𝔭.1 f * (u : L) := by
        have h1 : toTowerFrac m 𝔭.1 g * (u : L) = 1 := congrArg Subtype.val hu
        have h2 : z * toTowerFrac m 𝔭.1 g = toTowerFrac m 𝔭.1 f := by
          rw [toTowerFrac_def, toTowerFrac_def, hg]; exact hz
        calc z = z * (toTowerFrac m 𝔭.1 g * (u : L)) := by rw [h1, mul_one]
          _ = (z * toTowerFrac m 𝔭.1 g) * (u : L) := by ring
          _ = toTowerFrac m 𝔭.1 f * (u : L) := by rw [h2]
      exact hEq ▸ mul_mem hfm u.2
    exact ⟨π, hπ_surj, hev_split⟩
  choose π hπ_surj hπ_split using hpi
  let I : s → Ideal B := fun 𝔭 ↦
    have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1
    let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭.1) := (ratFuncToTowerFrac T (hs 𝔭.1 𝔭.2)).toAlgebra
    RingHom.ker (π 𝔭).toRingHom
  have hmax (𝔭 : s) : (I 𝔭).IsMaximal := by
    have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1
    let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭.1) := (ratFuncToTowerFrac T (hs 𝔭.1 𝔭.2)).toAlgebra
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient (I 𝔭)).mpr
      ((Ideal.quotientKerAlgEquivOfSurjective (hπ_surj 𝔭)).toRingEquiv.toMulEquiv.isField
        (Field.toIsField (towerFrac m 𝔭.1)))
  have hmem_I (𝔭 : s) (h : MvPolynomial (TowerVar m) ℂ) :
      h ∈ 𝔭.1 ↔ Ideal.Quotient.mk ratIdeal
        (MvPolynomial.map ι (RadicalTower.splitPolyEquiv m h)) ∈ I 𝔭 := by
    have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1
    let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭.1) := (ratFuncToTowerFrac T (hs 𝔭.1 𝔭.2)).toAlgebra
    change h ∈ 𝔭.1 ↔ π 𝔭 _ = 0; rw [hπ_split 𝔭, toTowerFrac_eq_zero_iff]
  have hcop : Set.Pairwise ((Finset.univ : Finset s) : Set s) fun 𝔭₁ 𝔭₂ ↦
      IsCoprime (I 𝔭₁) (I 𝔭₂) := fun 𝔭₁ _ 𝔭₂ _ hne ↦ by
    have hIne : I 𝔭₁ ≠ I 𝔭₂ := fun heq ↦ hne <| Subtype.ext <| by
      ext h; rw [hmem_I 𝔭₁, hmem_I 𝔭₂, heq]
    exact Ideal.isCoprime_iff_sup_eq.mpr (sup_eq_top_of_isMaximal_ne (hmax 𝔭₁) (hmax 𝔭₂) hIne)
  have hfin_eq (𝔭 : s) :
      (have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1; towerFracFinrank T (hs 𝔭.1 𝔭.2)) =
        Module.finrank (RatFunc ℂ) (B ⧸ I 𝔭) := by
    have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1
    let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭.1) := (ratFuncToTowerFrac T (hs 𝔭.1 𝔭.2)).toAlgebra
    exact (Ideal.quotientKerAlgEquivOfSurjective (hπ_surj 𝔭)).toLinearEquiv.finrank_eq.symm
  calc ∑ 𝔭 : s, (have : 𝔭.1.IsPrime := (hs 𝔭.1 𝔭.2).1.1; towerFracFinrank T (hs 𝔭.1 𝔭.2))
      = ∑ 𝔭 : s, Module.finrank (RatFunc ℂ) (B ⧸ I 𝔭) := Finset.sum_congr rfl fun 𝔭 _ ↦ hfin_eq 𝔭
    _ ≤ Module.finrank (RatFunc ℂ) B :=
        sum_finrank_quotient_le_of_pairwise_coprime Finset.univ I hcop
    _ ≤ T.eProd := hfinB

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ i ∈ s, (f i).Finite) : (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by ext x; simp]
    exact (Set.ncard_union_le (f a) _).trans
      (Nat.add_le_add_left (ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)) _)

end Cota1BisHelpers

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

/-- **Remark `\label{rem:cota1bis}` (tower-index bound)**: the number of points in
`\overline{X(P)} \setminus \pi(AP)` is at most the tower index `T.eProd = ∏ i, e_i`. -/
theorem ncard_XPBar_diff_projAP_le_eProd (P : RadicalParam T n) :
    (P.XPBar \ P.projAP).ncard ≤ T.eProd := by
  classical
  let M : Set (Ideal (MvPolynomial (TowerVar m) ℂ)) :=
    {𝔭 ∈ T.ideal.minimalPrimes | P.towerLcm ∉ 𝔭}
  have hMfin : M.Finite := (MvPolynomial.finite_minimalPrimes T.ideal).subset fun _ h ↦ h.1
  let img : Ideal (MvPolynomial (TowerVar m) ℂ) → Set (Fin n → ℂ) := fun 𝔭 ↦
    (fun y : APVar m n → ℂ ↦ fun j ↦ y (Sum.inr j)) '' P.towerComp 𝔭
  have hXP_eq : P.XP = ⋃ 𝔭 ∈ M, img 𝔭 := by
    rw [← P.DP_proj_eq_XP,
      show (fun pt : DPVar m n → ℂ ↦ fun j ↦ pt (some (Sum.inr j))) '' P.DP =
        (fun y : APVar m n → ℂ ↦ fun j ↦ y (Sum.inr j)) ''
          ((fun pt : DPVar m n → ℂ ↦ fun v : APVar m n ↦ pt (some v)) '' P.DP) by
        rw [Set.image_image],
      P.projDP_eq_biUnion_towerComp, Set.image_iUnion₂]
  have hsub : P.XPBar \ P.projAP ⊆
      ⋃ 𝔭 ∈ hMfin.toFinset, (MvPolynomial.zariskiClosure ℂ (img 𝔭) \ P.projAP) := by
    intro x ⟨hxBar, hxAP⟩; rw [P.XPBar_def, hXP_eq] at hxBar
    obtain ⟨𝔭, h𝔭M, hx𝔭⟩ := Set.mem_iUnion₂.mp (zariskiClosure_biUnion_subset hMfin img hxBar)
    exact Set.mem_biUnion (hMfin.mem_toFinset.mpr h𝔭M) ⟨hx𝔭, hxAP⟩
  obtain ⟨_, _, _, _, hfin_diff, _⟩ := P.exists_principal_generators_rem_cota1
  have hfin_each (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) (h𝔭 : 𝔭 ∈ hMfin.toFinset) :
      (MvPolynomial.zariskiClosure ℂ (img 𝔭) \ P.projAP).Finite :=
    hfin_diff.subset fun x ⟨hxCl, hxAP⟩ ↦ ⟨by
      rw [P.XPBar_def, hXP_eq]
      exact (MvPolynomial.zariskiClosure ℂ).monotone
        (Set.subset_biUnion_of_mem (hMfin.mem_toFinset.mp h𝔭)) hxCl, hxAP⟩
  have hfin_uni : (⋃ 𝔭 ∈ hMfin.toFinset,
      (MvPolynomial.zariskiClosure ℂ (img 𝔭) \ P.projAP)).Finite :=
    (Finset.finite_toSet hMfin.toFinset).biUnion hfin_each
  calc (P.XPBar \ P.projAP).ncard
      ≤ (⋃ 𝔭 ∈ hMfin.toFinset, (MvPolynomial.zariskiClosure ℂ (img 𝔭) \ P.projAP)).ncard :=
        Set.ncard_le_ncard hsub hfin_uni
    _ ≤ ∑ 𝔭 ∈ hMfin.toFinset, (MvPolynomial.zariskiClosure ℂ (img 𝔭) \ P.projAP).ncard :=
        ncard_biUnion_finset_le hMfin.toFinset _ hfin_each
    _ = ∑ 𝔭 : hMfin.toFinset, (MvPolynomial.zariskiClosure ℂ (img 𝔭.1) \ P.projAP).ncard :=
        (Finset.sum_coe_sort hMfin.toFinset _).symm
    _ ≤ ∑ 𝔭 : hMfin.toFinset,
        (have : 𝔭.1.IsPrime := (hMfin.mem_toFinset.mp 𝔭.2).1.1.1
         towerFracFinrank T (hMfin.mem_toFinset.mp 𝔭.2).1) :=
        Finset.sum_le_sum fun 𝔭 _ ↦ by
          have h𝔭M := hMfin.mem_toFinset.mp 𝔭.2; have : 𝔭.1.IsPrime := h𝔭M.1.1.1
          exact ncard_zariskiClosure_img_diff_projAP_le_aux P h𝔭M.1 h𝔭M.2
    _ ≤ T.eProd := sum_finrank_towerFrac_le_eProd T hMfin.toFinset
        fun 𝔭 h𝔭 ↦ (hMfin.mem_toFinset.mp h𝔭).1

/-- **Remark `\label{rem:cota1bis}` (Bézout-type degree bound)**: the number of points in
`\overline{X(P)} \setminus \pi(AP)` is at most `∏ i, max (T.e i) (T.g i).totalDegree`. -/
theorem ncard_XPBar_diff_projAP_le_prod_max_e_totalDegree (P : RadicalParam T n) :
    (P.XPBar \ P.projAP).ncard ≤ ∏ i : Fin m, max (T.e i) (T.g i).totalDegree := by
  calc (P.XPBar \ P.projAP).ncard
      ≤ T.eProd := P.ncard_XPBar_diff_projAP_le_eProd
    _ = ∏ i : Fin m, T.e i := T.eProd_def
    _ ≤ ∏ i : Fin m, max (T.e i) (T.g i).totalDegree :=
      Finset.prod_le_prod fun i _ ↦ le_max_left _ _


end RadicalParam

end

end Papers.arxiv_2303_00368
