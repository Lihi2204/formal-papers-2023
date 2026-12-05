module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2311_02860.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Universal Generic Quadratic Ideals, Specialization Minimality, and Threshold `φ(n)`

Universal generic quadratic model for `R_{n, r, s} = S_n / I^s` (Section 2, lines 163–199) of Ralf
Fröberg, *Hilbert coefficients of quadratic algebras* (`arXiv:2311.02860v1`), under standard Lean
axioms.

Over any base field `k`, `n` variables, and `r` generators, we adjoin indeterminate coefficients
`c_{j, m}` for all `j : Fin r` and degree-`2` monomials `m : QuadMonomialIdx n`, pass to the
rational function field `GenericQuadricField k n r`, and define the universal generic quadratic
ideal `genericQuadricIdeal k n r`. We prove that specializing to any `r` quadratic forms over `k`
can only increase `quotientHilbertFun` on every power `I ^ s` and degree `i`, deduce Artinianness
whenever `n ≤ r`, and define the Veronese stabilization generator threshold
`minVeroneseQuadricCount k n` (`φ(n)` in Question 2.1).

## Main declarations

* `Papers.«arxiv-2311.02860».QuadMonomialIdx`,
  `Papers.«arxiv-2311.02860».GenericQuadricCoeffRing`,
  `Papers.«arxiv-2311.02860».GenericQuadricField`,
  `Papers.«arxiv-2311.02860».genericQuadricIntegral`,
  `Papers.«arxiv-2311.02860».genericQuadric`,
  `Papers.«arxiv-2311.02860».genericQuadricIdeal`: universal generic quadratic forms and ideals.
* `Papers.«arxiv-2311.02860».quotientHilbertFun_genericQuadricIdeal_pow_le`,
  `Papers.«arxiv-2311.02860».genericQuadricIdeal_mono`,
  `Papers.«arxiv-2311.02860».isArtinianRing_quotient_genericQuadricIdeal_of_le`: specialization
  minimality of Hilbert functions of powers and Artinianness for `n ≤ r`.
* `Papers.«arxiv-2311.02860».VeroneseStabilizesAt`,
  `Papers.«arxiv-2311.02860».veroneseStabilizesAt_card_quadMonomialIdx`,
  `Papers.«arxiv-2311.02860».minVeroneseQuadricCount`: stabilization predicate and minimal
  generator count `φ(n)` such that `I_{n, r}^s = (x_1, ..., x_n)^{2s}` for all large `s`.

## Source correspondence

* `arXiv:2311.02860v1`, Section 2 (lines 167–182): `GenericQuadricField`, `genericQuadric`,
  `genericQuadricIdeal`, `quotientHilbertFun_genericQuadricIdeal_pow_le`,
  `isArtinianRing_quotient_genericQuadricIdeal_of_le`.
* `arXiv:2311.02860v1`, Section 2, Question 2.1 (lines 195–199): `VeroneseStabilizesAt`,
  `veroneseStabilizesAt_card_quadMonomialIdx`, `minVeroneseQuadricCount`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Universal generic quadratic forms and specialization minimality -/

/-- Index type `{α : Fin n →₀ ℕ // α.degree = 2}` of degree-`2` monomials in `n` variables. -/
abbrev QuadMonomialIdx (n : ℕ) : Type := {α : Fin n →₀ ℕ // α.degree = 2}

/-- Finite enumeration of `QuadMonomialIdx n` via `finsuppAntidiag 2`. -/
scoped instance instFintypeQuadMonomialIdx (n : ℕ) : Fintype (QuadMonomialIdx n) :=
  Fintype.subtype ((Finset.univ : Finset (Fin n)).finsuppAntidiag 2) fun α ↦ by
    rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _), ← Finsupp.degree_eq_sum]

/-- The number of quadratic monomials in `n` variables equals `n.multichoose 2`. -/
theorem card_quadMonomialIdx (n : ℕ) : Fintype.card (QuadMonomialIdx n) = n.multichoose 2 := by
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).finsuppAntidiag 2),
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  intro α
  rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _), ← Finsupp.degree_eq_sum]

/-- Polynomial coefficient ring `k[c_{j, m}]` of universal coefficients for `r` quadratic forms in
`n` variables. -/
abbrev GenericQuadricCoeffRing (k : Type*) [CommRing k] (n r : ℕ) : Type _ :=
  MvPolynomial (Fin r × QuadMonomialIdx n) k

/-- Rational function field `k(c_{j, m})` over which the universal generic quadratic forms live. -/
abbrev GenericQuadricField (k : Type*) [Field k] (n r : ℕ) : Type _ :=
  FractionRing (GenericQuadricCoeffRing k n r)

/-- The `j`-th universal quadratic form with coefficients in `GenericQuadricCoeffRing k n r`. -/
noncomputable def genericQuadricIntegral (k : Type*) [CommRing k] (n r : ℕ) (j : Fin r) :
    MvPolynomial (Fin n) (GenericQuadricCoeffRing k n r) :=
  ∑ m : QuadMonomialIdx n, C (X (j, m)) * monomial m.1 1

lemma genericQuadricIntegral_def (k : Type*) [CommRing k] (n r : ℕ) (j : Fin r) :
    genericQuadricIntegral k n r j =
      ∑ m : QuadMonomialIdx n, C (X (j, m)) * monomial m.1 1 := by
  rfl

/-- Every `genericQuadricIntegral k n r j` is homogeneous of degree `2`. -/
theorem isHomogeneous_genericQuadricIntegral (k : Type*) [CommRing k] (n r : ℕ) (j : Fin r) :
    (genericQuadricIntegral k n r j).IsHomogeneous 2 := by
  rw [genericQuadricIntegral_def, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [mem_homogeneousSubmodule, C_mul_monomial, mul_one]
  exact isHomogeneous_monomial _ m.2

/-- The `j`-th universal generic quadratic form over `GenericQuadricField k n r`. -/
noncomputable def genericQuadric (k : Type*) [Field k] (n r : ℕ) (j : Fin r) :
    MvPolynomial (Fin n) (GenericQuadricField k n r) :=
  MvPolynomial.map
    (algebraMap (GenericQuadricCoeffRing k n r) (GenericQuadricField k n r))
    (genericQuadricIntegral k n r j)

lemma genericQuadric_def (k : Type*) [Field k] (n r : ℕ) (j : Fin r) :
    genericQuadric k n r j =
      MvPolynomial.map
        (algebraMap (GenericQuadricCoeffRing k n r) (GenericQuadricField k n r))
        (genericQuadricIntegral k n r j) := by
  rfl

/-- Every `genericQuadric k n r j` is homogeneous of degree `2`. -/
theorem isHomogeneous_genericQuadric (k : Type*) [Field k] (n r : ℕ) (j : Fin r) :
    (genericQuadric k n r j).IsHomogeneous 2 :=
  (isHomogeneous_genericQuadricIntegral k n r j).map _

/-- Ideal generated by `r` universal generic quadratic forms in `n` variables over
`GenericQuadricField k n r`. -/
noncomputable def genericQuadricIdeal (k : Type*) [Field k] (n r : ℕ) :
    Ideal (MvPolynomial (Fin n) (GenericQuadricField k n r)) :=
  Ideal.span (Set.range (genericQuadric k n r))

lemma genericQuadricIdeal_def (k : Type*) [Field k] (n r : ℕ) :
    genericQuadricIdeal k n r = Ideal.span (Set.range (genericQuadric k n r)) := by
  rfl

/-- `genericQuadricIdeal k n r` is a quadratic ideal. -/
theorem isQuadraticIdeal_genericQuadricIdeal (k : Type*) [Field k] (n r : ℕ) :
    IsQuadraticIdeal (genericQuadricIdeal k n r) := by
  rw [isQuadraticIdeal_iff, genericQuadricIdeal_def]
  exact ⟨Set.range (genericQuadric k n r),
    by rintro _ ⟨j, rfl⟩; exact isHomogeneous_genericQuadric k n r j, rfl⟩

/-- `genericQuadricIdeal k n r` is homogeneous with respect to the standard grading. -/
theorem isHomogeneous_genericQuadricIdeal (k : Type*) [Field k] (n r : ℕ) :
    (genericQuadricIdeal k n r).IsHomogeneous
      (homogeneousSubmodule (Fin n) (GenericQuadricField k n r)) :=
  (isQuadraticIdeal_genericQuadricIdeal k n r).isHomogeneous

private lemma exists_nonsingular_minor_of_linearIndependent {k Idx : Type*} [Field k]
    [Finite Idx] {q : ℕ} {v : Fin q → Idx → k} (hv : LinearIndependent k v) :
    ∃ colIdx : Fin q → Idx, (Matrix.of fun l j ↦ v l (colIdx j)).det ≠ 0 := by
  classical
  let _ : Fintype Idx := Fintype.ofFinite Idx
  let c : Idx → Fin q → k := fun α l ↦ v l α
  have hspan_top : Submodule.span k (Set.range c) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ_ker⟩ :=
      (Submodule.span k (Set.range c)).exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr hne) Module.Projective.of_free
    let w : Fin q → k := fun l ↦ φ (Pi.single l 1)
    have hsum_zero : ∑ l : Fin q, w l • v l = 0 := by
      ext α
      have hcα : φ (c α) = 0 := by
        have hm : φ (c α) ∈ (Submodule.span k (Set.range c)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨α, rfl⟩)
        rwa [hφ_ker, Submodule.mem_bot] at hm
      have hexp : c α = ∑ l : Fin q, c α l • Pi.single l 1 := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      have hφc : φ (c α) = ∑ l : Fin q, w l * v l α := by
        conv_lhs => rw [hexp]
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφc] using hcα
    have hw0 : ∀ l : Fin q, w l = 0 := Fintype.linearIndependent_iff.mp hv w hsum_zero
    refine hφ0 (LinearMap.ext fun u ↦ ?_)
    have hu : u = ∑ l : Fin q, u l • Pi.single l 1 := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [map_smul, smul_eq_mul]
      change u l * w l = 0
      rw [hw0 l, mul_zero]
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ := exists_linearIndependent k (Set.range c)
  rw [hspan_top] at ht_span
  have ht_fin : t.Finite := (Set.finite_range c).subset ht_sub
  let : Fintype t := ht_fin.fintype
  let bt : Module.Basis t k (Fin q → k) :=
    Module.Basis.mk ht_indep (by rw [Subtype.range_coe, ht_span])
  have hcard : Fintype.card t = q := by
    have hfr := Module.finrank_eq_card_basis bt
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let e : Fin q ≃ t := (finCongr hcard).symm.trans (Fintype.equivFin t).symm
  choose colIdx hcolIdx using fun j : Fin q ↦ ht_sub (e j).2
  refine ⟨colIdx, ?_⟩
  let B : Matrix (Fin q) (Fin q) k := Matrix.of fun l j ↦ v l (colIdx j)
  have hcol_eq : B.col = fun j ↦ c (colIdx j) := by ext j l; simp [B, c]
  have hcol_li : LinearIndependent k B.col := by
    rw [hcol_eq]
    have heq : (fun j : Fin q ↦ c (colIdx j)) = ((↑) : t → Fin q → k) ∘ e :=
      funext fun j ↦ hcolIdx j
    rw [heq]
    exact ht_indep.comp e e.injective
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hcol_li)

private lemma map_homogeneousComponent_eq {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (homogeneousComponent i p) =
      homogeneousComponent i (MvPolynomial.map φ p) := by
  ext α
  rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map, apply_ite φ,
    map_zero]

private lemma map_aeval_genericQuadricIntegral {k : Type*} [CommRing k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (j : Fin r) :
    MvPolynomial.map
      ((aeval fun p : Fin r × QuadMonomialIdx n ↦ (f p.1).coeff p.2.1).toRingHom)
      (genericQuadricIntegral k n r j) = f j := by
  rw [genericQuadricIntegral_def, map_sum]
  ext α
  rw [coeff_sum]
  have hterm : ∀ m : QuadMonomialIdx n,
      (MvPolynomial.map
        ((aeval fun p : Fin r × QuadMonomialIdx n ↦ (f p.1).coeff p.2.1).toRingHom)
        (C (X (j, m)) * monomial m.1 1)).coeff α =
        if m.1 = α then (f j).coeff m.1 else 0 := fun m ↦ by
    rw [C_mul_monomial, mul_one, map_monomial, coeff_monomial]
    split_ifs with h
    · exact aeval_X (R := k) (fun p : Fin r × QuadMonomialIdx n ↦ (f p.1).coeff p.2.1) (j, m)
    · rfl
  simp_rw [hterm]
  by_cases hdeg : α.degree = 2
  · have hmem : (⟨α, hdeg⟩ : QuadMonomialIdx n) ∈ (Finset.univ : Finset (QuadMonomialIdx n)) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨α, hdeg⟩ : QuadMonomialIdx n)
      (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hm (Subtype.ext h)))
      (fun hnot ↦ False.elim (hnot hmem)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero fun m _ ↦
      ite_eq_right_iff.mpr fun (h : m.1 = α) ↦ False.elim (hdeg (h ▸ m.2))]
    by_contra hne
    apply hdeg
    rw [Finsupp.degree_eq_weight_one]
    exact hf j (Ne.symm hne)

private def homCoordSubmodule {L : Type*} [Field L] {n m : ℕ}
    (J : Ideal (MvPolynomial (Fin n) L)) (i : ℕ) (g : Fin m → Fin n →₀ ℕ) :
    Submodule L (Fin m → L) where
  carrier := {v | ∃ p ∈ J, p.IsHomogeneous i ∧ ∀ j, p.coeff (g j) = v j}
  zero_mem' := ⟨0, J.zero_mem, isHomogeneous_zero _ _ _, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨p, hpJ, hpH, hpC⟩ ⟨q, hqJ, hqH, hqC⟩
    exact ⟨p + q, J.add_mem hpJ hqJ, hpH.add hqH, fun j ↦ by simp [hpC j, hqC j]⟩
  smul_mem' := by
    rintro c _ ⟨p, hpJ, hpH, hpC⟩
    refine ⟨C c * p, J.mul_mem_left _ hpJ, ?_, fun j ↦ by simp [hpC j]⟩
    simpa only [zero_add] using (isHomogeneous_C _ c).mul hpH

private lemma quotientHilbertFun_add_finrank_homCoordSubmodule {L : Type*} [Field L] {n m i : ℕ}
    (J : Ideal (MvPolynomial (Fin n) L)) {g : Fin m → Fin n →₀ ℕ}
    (hg_inj : Function.Injective g) (hg_deg : ∀ j, (g j).degree = i)
    (hg_surj : ∀ α : Fin n →₀ ℕ, α.degree = i → ∃ j, g j = α) :
    quotientHilbertFun L n J i + Module.finrank L (homCoordSubmodule J i g) = m := by
  have hp_hom : ∀ v : Fin m → L, (∑ j : Fin m, monomial (g j) (v j)).IsHomogeneous i := fun v ↦ by
    rw [← mem_homogeneousSubmodule]
    exact Submodule.sum_mem _ fun j _ ↦
      (mem_homogeneousSubmodule i _).mpr (isHomogeneous_monomial _ (hg_deg j))
  have hp_coeff : ∀ (v : Fin m → L) (j : Fin m),
      (∑ r : Fin m, monomial (g r) (v r)).coeff (g j) = v j := fun v j ↦ by
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single j
      (fun r _ hrj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hrj (hg_inj h)))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j))),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  let Φ : (Fin m → L) →ₗ[L]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) L) J i :=
    { toFun := fun v ↦ ⟨Ideal.Quotient.mk J (∑ j : Fin m, monomial (g j) (v j)),
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J
          ((mem_homogeneousSubmodule i _).mpr (hp_hom v))⟩
      map_add' := fun u v ↦ Subtype.ext <| by
        change Ideal.Quotient.mk J _ = Ideal.Quotient.mk J _ + Ideal.Quotient.mk J _
        rw [← map_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ map_add (monomial (g j)) (u j) (v j)
      map_smul' := fun c v ↦ Subtype.ext <| by
        change Ideal.Quotient.mk J _ = c • Ideal.Quotient.mk J _
        rw [← Ideal.Quotient.mkₐ_eq_mk L, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_monomial, smul_eq_mul]; rfl }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp_mem, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ J).mp hy
    have hpH : p.IsHomogeneous i := (mem_homogeneousSubmodule i p).mp hp_mem
    refine ⟨fun j ↦ p.coeff (g j), Subtype.ext ?_⟩
    change Ideal.Quotient.mk J (∑ j : Fin m, monomial (g j) (p.coeff (g j))) =
      Ideal.Quotient.mk J p
    congr 1; ext β
    by_cases hβ : β.degree = i
    · obtain ⟨j, rfl⟩ := hg_surj β hβ
      exact hp_coeff (fun r ↦ p.coeff (g r)) j
    · rw [coeff_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun (h : g j = β) ↦ False.elim (hβ (h ▸ hg_deg j))]
      symm; by_contra hne
      apply hβ; rw [Finsupp.degree_eq_weight_one]; exact hpH hne
  have hΦ_ker : LinearMap.ker Φ = homCoordSubmodule J i g := by
    ext v
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change Ideal.Quotient.mk J (∑ j : Fin m, monomial (g j) (v j)) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hmem ↦ ⟨_, hmem, hp_hom v, hp_coeff v⟩, ?_⟩
    rintro ⟨p, hpJ, hpH, hpC⟩
    have heq : (∑ j : Fin m, monomial (g j) (v j)) = p := by
      ext β
      by_cases hβ : β.degree = i
      · obtain ⟨j, rfl⟩ := hg_surj β hβ
        rw [hp_coeff v j, hpC j]
      · rw [coeff_sum]
        simp only [coeff_monomial]
        rw [Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun (h : g j = β) ↦ False.elim (hβ (h ▸ hg_deg j))]
        symm; by_contra hne
        apply hβ; rw [Finsupp.degree_eq_weight_one]; exact hpH hne
    rwa [heq]
  have hequiv : ((Fin m → L) ⧸ homCoordSubmodule J i g) ≃ₗ[L]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) L) J i :=
    (Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)
  rw [quotientHilbertFun_def, ← hequiv.finrank_eq, Submodule.finrank_quotient_add_finrank,
    Module.finrank_fin_fun]

private lemma exists_homog_preimage_of_mem_map {R₀ k : Type*} [CommRing R₀] [CommRing k] {n : ℕ}
    {ev : R₀ →+* k} (hev : ∃ σ : k →+* R₀, ev.comp σ = RingHom.id k)
    {J₀ : Ideal (MvPolynomial (Fin n) R₀)}
    (hJ₀ : J₀.IsHomogeneous (homogeneousSubmodule (Fin n) R₀)) {i : ℕ}
    {y : MvPolynomial (Fin n) k} (hy_hom : y.IsHomogeneous i)
    (hy_mem : y ∈ J₀.map (MvPolynomial.map ev)) :
    ∃ x : MvPolynomial (Fin n) R₀,
      x ∈ J₀ ∧ x.IsHomogeneous i ∧ MvPolynomial.map ev x = y := by
  obtain ⟨σ, hσ⟩ := hev
  have hsurj : Function.Surjective (MvPolynomial.map ev : MvPolynomial (Fin n) R₀ →+* _) :=
    fun p ↦ ⟨MvPolynomial.map σ p, by rw [MvPolynomial.map_map, hσ, MvPolynomial.map_id]⟩
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hy_mem
  refine ⟨homogeneousComponent i x₀, homogeneousComponent_mem_of_mem hJ₀ hx₀ i,
    homogeneousComponent_isHomogeneous i x₀, ?_⟩
  rw [map_homogeneousComponent_eq, hx₀_eq, homogeneousComponent_of_mem hy_hom,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma finrank_homCoordSubmodule_map_le {R₀ K k : Type*} [CommRing R₀] [Field K] [Field k]
    {n m : ℕ} (ev : R₀ →+* k) (hev : ∃ σ : k →+* R₀, ev.comp σ = RingHom.id k)
    (ιK : R₀ →+* K) (hι : Function.Injective ιK)
    {J₀ : Ideal (MvPolynomial (Fin n) R₀)}
    (hJ₀ : J₀.IsHomogeneous (homogeneousSubmodule (Fin n) R₀)) (i : ℕ)
    (g : Fin m → Fin n →₀ ℕ) :
    Module.finrank k (homCoordSubmodule (J₀.map (MvPolynomial.map ev)) i g) ≤
      Module.finrank K (homCoordSubmodule (J₀.map (MvPolynomial.map ιK)) i g) := by
  let Uk := homCoordSubmodule (J₀.map (MvPolynomial.map ev)) i g
  let UK := homCoordSubmodule (J₀.map (MvPolynomial.map ιK)) i g
  generalize hq : Module.finrank k Uk = q
  obtain ⟨bk, hbk_li⟩ := exists_linearIndependent_of_le_finrank hq.ge
  let vk : Fin q → Fin m → k := Subtype.val ∘ bk
  have hvk_li : LinearIndependent k vk := hbk_li.map' Uk.subtype (Submodule.ker_subtype Uk)
  obtain ⟨colIdx, hdet_k⟩ := exists_nonsingular_minor_of_linearIndependent hvk_li
  have hlift : ∀ l : Fin q, ∃ x : MvPolynomial (Fin n) R₀,
      x ∈ J₀ ∧ x.IsHomogeneous i ∧ ∀ j : Fin m, ev ((x.coeff (g j))) = vk l j := fun l ↦ by
    obtain ⟨y, hyJ, hyH, hyC⟩ := (bk l).2
    obtain ⟨x, hxJ, hxH, hxy⟩ := exists_homog_preimage_of_mem_map hev hJ₀ hyH hyJ
    refine ⟨x, hxJ, hxH, fun j ↦ ?_⟩
    rw [← coeff_map, hxy, hyC j]
    rfl
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hlift
  let B₀ : Matrix (Fin q) (Fin q) R₀ := Matrix.of fun l r ↦ (x l).coeff (g (colIdx r))
  have hmap_B₀ : ev.mapMatrix B₀ = Matrix.of fun l r ↦ vk l (colIdx r) := by
    ext l r; dsimp only [B₀]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
    exact (hx l).2.2 (colIdx r)
  have hdet_B₀ : B₀.det ≠ 0 := fun h0 ↦ hdet_k <| by
    rw [← hmap_B₀, ← RingHom.map_det, h0, map_zero]
  let BK : Matrix (Fin q) (Fin q) K := Matrix.of fun l r ↦ ιK ((x l).coeff (g (colIdx r)))
  have hdet_BK : BK.det ≠ 0 := by
    have hBK_eq : BK = ιK.mapMatrix B₀ := by
      ext l r; dsimp only [BK, B₀]
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
    rw [hBK_eq, ← RingHom.map_det]
    exact fun h0 ↦ hdet_B₀ (hι (h0.trans (map_zero ιK).symm))
  have hrows_li : LinearIndependent K (fun l ↦ BK l) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet_BK
  let zK : Fin q → UK := fun l ↦
    ⟨fun j ↦ ιK ((x l).coeff (g j)), MvPolynomial.map ιK (x l),
      Ideal.mem_map_of_mem (MvPolynomial.map ιK) (hx l).1, ((hx l).2.1).map ιK,
      fun j ↦ coeff_map ιK (x l) (g j)⟩
  let projCol : UK →ₗ[K] Fin q → K :=
    { toFun := fun u r ↦ u.1 (colIdx r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hBK_rows : (fun l ↦ BK l) = projCol ∘ zK := by
    ext l r; dsimp only [BK]; exact Matrix.of_apply _ l r
  rw [hBK_rows] at hrows_li
  have hzK_li : LinearIndependent K zK := LinearIndependent.of_comp projCol hrows_li
  have hcard_le := hzK_li.fintype_card_le_finrank
  rwa [Fintype.card_fin] at hcard_le

private lemma quotientHilbertFun_map_fieldHom {k L : Type*} [Field k] [Field L] (φ : k →+* L)
    {n : ℕ} {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin n) k)) (i : ℕ) :
    quotientHilbertFun L n (J.map (MvPolynomial.map φ)) i = quotientHilbertFun k n J i := by
  let S_anti := (Finset.univ : Finset (Fin n)).finsuppAntidiag i
  let e_anti := (Fintype.equivFin S_anti).symm
  let g : Fin (Fintype.card S_anti) → Fin n →₀ ℕ := fun j ↦ (e_anti j).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp e_anti.injective
  have hg_deg : ∀ j, (g j).degree = i := fun j ↦
    (Finsupp.degree_eq_sum (g j)).trans (Finset.mem_finsuppAntidiag.mp (e_anti j).2).1
  have hg_surj : ∀ α : Fin n →₀ ℕ, α.degree = i → ∃ j, g j = α := fun α hα ↦ by
    have hmem : α ∈ S_anti := Finset.mem_finsuppAntidiag.mpr
      ⟨(Finsupp.degree_eq_sum α).symm.trans hα, Finset.subset_univ _⟩
    exact ⟨e_anti.symm ⟨α, hmem⟩, congrArg Subtype.val (e_anti.apply_symm_apply ⟨α, hmem⟩)⟩
  have h1 := quotientHilbertFun_add_finrank_homCoordSubmodule J hg_inj hg_deg hg_surj
  have h2 := quotientHilbertFun_add_finrank_homCoordSubmodule
    (J.map (MvPolynomial.map φ)) hg_inj hg_deg hg_surj
  let _ : Algebra k L := φ.toAlgebra
  have hspan_hom : ∀ y : MvPolynomial (Fin n) L, y ∈ J.map (MvPolynomial.map φ) →
      ∀ d : ℕ, ∃ l : List (L × MvPolynomial (Fin n) k),
        (∀ p ∈ l, p.2 ∈ J ∧ p.2.IsHomogeneous d) ∧
        homogeneousComponent d y = (l.map fun p ↦ C p.1 * MvPolynomial.map φ p.2).sum := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦
      ∀ d : ℕ, ∃ l : List (L × MvPolynomial (Fin n) k),
        (∀ p ∈ l, p.2 ∈ J ∧ p.2.IsHomogeneous d) ∧
        homogeneousComponent d y = (l.map fun p ↦ C p.1 * MvPolynomial.map φ p.2).sum)
      ?_ ?_ ?_ ?_
      (show y ∈ (J.map (MvPolynomial.map φ) : Submodule (MvPolynomial (Fin n) L) _) from hy)
    · rintro _ ⟨q, hqJ, rfl⟩ d
      refine ⟨[(1, homogeneousComponent d q)], fun p hp ↦ ?_, ?_⟩
      · rw [List.mem_singleton] at hp; subst hp
        exact ⟨homogeneousComponent_mem_of_mem hJ hqJ d, homogeneousComponent_isHomogeneous d q⟩
      · rw [← map_homogeneousComponent_eq, List.map_singleton, List.sum_singleton, map_one,
          one_mul]
    · intro d; exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
    · intro y₁ y₂ _ _ IH₁ IH₂ d
      obtain ⟨l₁, hl₁, hy₁⟩ := IH₁ d
      obtain ⟨l₂, hl₂, hy₂⟩ := IH₂ d
      refine ⟨l₁ ++ l₂, List.forall_mem_append.mpr ⟨hl₁, hl₂⟩, ?_⟩
      rw [map_add, hy₁, hy₂, List.map_append, List.sum_append]
    · intro a y _ IH d
      rw [smul_eq_mul, a.as_sum, Finset.sum_mul, map_sum]
      have hmul_left : ∀ (α : Fin n →₀ ℕ) (c : L) (z : MvPolynomial (Fin n) L) (m : ℕ),
          homogeneousComponent m (monomial α c * z) =
            if α.degree ≤ m then monomial α c * homogeneousComponent (m - α.degree) z else 0 := by
        intro α c z m
        have hhom_m : (monomial α c).IsHomogeneous α.degree :=
          isHomogeneous_monomial c rfl
        rw [mul_comm, hhom_m.homogeneousComponent_mul_right z m]
        split_ifs <;> simp [mul_comm]
      refine a.support.induction_on (motive := fun T : Finset (Fin n →₀ ℕ) ↦
          ∃ l : List (L × MvPolynomial (Fin n) k),
            (∀ p ∈ l, p.2 ∈ J ∧ p.2.IsHomogeneous d) ∧
            (∑ α ∈ T, homogeneousComponent d (monomial α (a.coeff α) * y)) =
              (l.map fun p ↦ C p.1 * MvPolynomial.map φ p.2).sum)
        ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
        fun α T hαT ih ↦ by
          obtain ⟨lT, hlT, hsumT⟩ := ih
          have hmul_comp := hmul_left α (a.coeff α) y d
          by_cases hαd : α.degree ≤ d
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hαd h] at hmul_comp
            obtain ⟨l, hl, hcomp⟩ := IH (d - α.degree)
            let l' := l.map fun p ↦ (a.coeff α * p.1, monomial α 1 * p.2)
            refine ⟨l' ++ lT, List.forall_mem_append.mpr ⟨?_, hlT⟩, ?_⟩
            · rintro _ hmem
              rw [List.mem_map] at hmem
              obtain ⟨p, hp, rfl⟩ := hmem
              refine ⟨J.mul_mem_left _ (hl p hp).1, ?_⟩
              rw [show d = α.degree + (d - α.degree) by omega]
              exact (isHomogeneous_monomial 1 rfl).mul (hl p hp).2
            · rw [Finset.sum_insert hαT, hsumT, List.map_append, List.sum_append]
              congr 1
              rw [hmul_comp, hcomp, ← mul_one (a.coeff α), ← C_mul_monomial]
              have hdist : ∀ l₀ : List (L × MvPolynomial (Fin n) k),
                  C (a.coeff α) * monomial α 1 *
                      (l₀.map fun p ↦ C p.1 * MvPolynomial.map φ p.2).sum =
                    ((l₀.map fun p ↦ (a.coeff α * p.1, monomial α 1 * p.2)).map
                      fun p ↦ C p.1 * MvPolynomial.map φ p.2).sum := by
                intro l₀
                induction l₀ with
                | nil => simp
                | cons hd tl ih_l =>
                  simp only [List.map_cons, List.sum_cons, mul_add, ih_l]
                  congr 1
                  have hmono_map : MvPolynomial.map φ (monomial α (1 : k)) =
                      monomial α (1 : L) := by rw [map_monomial, map_one]
                  rw [map_mul (MvPolynomial.map φ), hmono_map,
                    map_mul (C : L →+* MvPolynomial (Fin n) L)]
                  ring
              exact hdist l
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαd] at hmul_comp
            exact ⟨lT, hlT, by rw [Finset.sum_insert hαT, hmul_comp, zero_add, hsumT]⟩
  have hU_eq : Module.finrank L (homCoordSubmodule (J.map (MvPolynomial.map φ)) i g) =
      Module.finrank k (homCoordSubmodule J i g) := by
    let Uk := homCoordSubmodule J i g
    let UL := homCoordSubmodule (J.map (MvPolynomial.map φ)) i g
    let B := Module.finBasis k Uk
    let q := Module.finrank k Uk
    have hvL_spec : ∀ l : Fin q,
        (fun j ↦ φ ((B l).1 j)) ∈ UL := fun l ↦ by
      obtain ⟨p, hpJ, hpH, hpC⟩ := (B l).2
      exact ⟨MvPolynomial.map φ p, Ideal.mem_map_of_mem _ hpJ, hpH.map φ,
        fun j ↦ by rw [coeff_map, hpC j]⟩
    let vL : Fin q → UL := fun l ↦ ⟨fun j ↦ φ ((B l).1 j), hvL_spec l⟩
    have hvL_li : LinearIndependent L vL := by
      let A : Matrix (Fin q) (Fin (Fintype.card S_anti)) k := Matrix.of fun l j ↦ (B l).1 j
      have hB_li : LinearIndependent k (fun l ↦ A l) :=
        B.linearIndependent.map' Uk.subtype (Submodule.ker_subtype Uk)
      obtain ⟨colIdx, hdet_k⟩ := exists_nonsingular_minor_of_linearIndependent hB_li
      let subMatk : Matrix (Fin q) (Fin q) k := Matrix.of fun l j ↦ (B l).1 (colIdx j)
      have hdet_L : (φ.mapMatrix subMatk).det ≠ 0 := by
        rw [← RingHom.map_det]
        exact fun h0 ↦ hdet_k (φ.injective (h0.trans (map_zero φ).symm))
      have hrows_L : LinearIndependent L (fun l ↦ (φ.mapMatrix subMatk) l) :=
        Matrix.linearIndependent_rows_of_det_ne_zero hdet_L
      let projCol : UL →ₗ[L] Fin q → L :=
        { toFun := fun u j ↦ u.1 (colIdx j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hcomp : (fun l ↦ (φ.mapMatrix subMatk) l) = projCol ∘ vL := by
        ext l j; dsimp only [subMatk]
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        rfl
      rw [hcomp] at hrows_L
      exact LinearIndependent.of_comp projCol hrows_L
    have hvL_span : ⊤ ≤ Submodule.span L (Set.range vL) := by
      rintro ⟨w, p, hpJ, hpH, hpC⟩ _
      obtain ⟨l, hl, hp_eq⟩ := hspan_hom p hpJ i
      rw [homogeneousComponent_of_mem hpH, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hp_eq
      have hmem_elem : ∀ u : MvPolynomial (Fin n) k,
          ∀ (huJ : u ∈ J) (huH : u.IsHomogeneous i),
          (⟨fun j ↦ φ (u.coeff (g j)), MvPolynomial.map φ u,
            Ideal.mem_map_of_mem _ huJ, huH.map φ,
            fun j ↦ coeff_map φ u (g j)⟩ : UL) ∈ Submodule.span L (Set.range vL) := by
        intro u huJ huH
        let u_k : Uk := ⟨fun j ↦ u.coeff (g j), u, huJ, huH, fun _ ↦ rfl⟩
        have hrepr := B.sum_repr u_k
        have hsum_L : (⟨fun j ↦ φ (u.coeff (g j)), MvPolynomial.map φ u,
            Ideal.mem_map_of_mem _ huJ, huH.map φ,
            fun j ↦ coeff_map φ u (g j)⟩ : UL) =
            ∑ m : Fin q, φ (B.repr u_k m) • vL m := by
          ext j
          have hj : ∑ m : Fin q, (B.repr u_k m) * (B m).1 j = u.coeff (g j) := by
            have hj0 := congrFun (congrArg Subtype.val hrepr) j
            simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, u_k] using hj0
          have hj_phi := congrArg φ hj
          rw [map_sum] at hj_phi
          have hrhs : (∑ m : Fin q, φ (B.repr u_k m) • vL m).1 j =
              ∑ m : Fin q, φ (B.repr u_k m * (B m).1 j) := by
            rw [Submodule.coe_sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun m _ ↦ by
              rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_mul]
          exact hj_phi.symm.trans hrhs.symm
        rw [hsum_L]
        exact Submodule.sum_mem _ fun m _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      have hlist_mem : ∀ l₀ : List (L × MvPolynomial (Fin n) k),
          (∀ item ∈ l₀, item.2 ∈ J ∧ item.2.IsHomogeneous i) →
          ∃ z : UL,
            z ∈ Submodule.span L (Set.range vL) ∧
            ∀ j, z.1 j =
              ((l₀.map fun item : L × MvPolynomial (Fin n) k ↦
                C item.1 * MvPolynomial.map φ item.2).sum).coeff (g j) := by
        intro l₀ hl₀
        induction l₀ with
        | nil => exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
        | cons hd tl ih_l =>
          obtain ⟨z_tl, hz_tl, hc_tl⟩ :=
            ih_l (fun item hq ↦ hl₀ item (List.mem_cons_of_mem hd hq))
          obtain ⟨hhdJ, hhdH⟩ := hl₀ hd List.mem_cons_self
          let z_hd : UL := ⟨fun j ↦ φ (hd.2.coeff (g j)), MvPolynomial.map φ hd.2,
            Ideal.mem_map_of_mem _ hhdJ, hhdH.map φ, fun j ↦ coeff_map φ hd.2 (g j)⟩
          refine ⟨hd.1 • z_hd + z_tl,
            Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem_elem hd.2 hhdJ hhdH)) hz_tl,
            fun j ↦ ?_⟩
          change hd.1 * φ (hd.2.coeff (g j)) + z_tl.1 j =
            ((C hd.1 * MvPolynomial.map φ hd.2) +
              (tl.map fun item : L × MvPolynomial (Fin n) k ↦
                C item.1 * MvPolynomial.map φ item.2).sum).coeff (g j)
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_map, hc_tl j]
      obtain ⟨z, hz_mem, hz_c⟩ := hlist_mem l hl
      have heq_z : (⟨w, p, hpJ, hpH, hpC⟩ : UL) = z := by
        ext j
        rw [hz_c j, ← hp_eq, hpC j]
      rwa [heq_z]
    let bL : Module.Basis (Fin q) L UL := Module.Basis.mk hvL_li hvL_span
    rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
  omega

/-- **Specialization minimality for powers of generic quadratic ideals**: for any `r` quadratic
forms `f : Fin r → MvPolynomial (Fin n) k` over a field `k`, every power `s : ℕ`, and every degree
`i : ℕ`, the Hilbert function of `genericQuadricIdeal k n r ^ s` over `GenericQuadricField k n r`
is less than or equal to the Hilbert function of `Ideal.span (Set.range f) ^ s` over `k`. -/
theorem quotientHilbertFun_genericQuadricIdeal_pow_le {k : Type*} [Field k] {n r : ℕ}
    {f : Fin r → MvPolynomial (Fin n) k} (hf : ∀ j, (f j).IsHomogeneous 2) (s i : ℕ) :
    quotientHilbertFun (GenericQuadricField k n r) n (genericQuadricIdeal k n r ^ s) i ≤
      quotientHilbertFun k n (Ideal.span (Set.range f) ^ s) i := by
  let R₀ := GenericQuadricCoeffRing k n r
  let K := GenericQuadricField k n r
  let ev : R₀ →+* k := (aeval fun p : Fin r × QuadMonomialIdx n ↦ (f p.1).coeff p.2.1).toRingHom
  let ιK : R₀ →+* K := algebraMap R₀ K
  let I₀ : Ideal (MvPolynomial (Fin n) R₀) := Ideal.span (Set.range (genericQuadricIntegral k n r))
  have hI₀_pow_hom : (I₀ ^ s).IsHomogeneous (homogeneousSubmodule (Fin n) R₀) :=
    isHomogeneous_ideal_pow
      (Ideal.homogeneous_span _ _
        (by rintro _ ⟨j, rfl⟩; exact ⟨2, isHomogeneous_genericQuadricIntegral k n r j⟩)) s
  have hmap_k : (I₀ ^ s).map (MvPolynomial.map ev) = Ideal.span (Set.range f) ^ s := by
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp,
      show MvPolynomial.map ev ∘ genericQuadricIntegral k n r = f from
        funext (map_aeval_genericQuadricIntegral hf)]
  have hmap_K : (I₀ ^ s).map (MvPolynomial.map ιK) = genericQuadricIdeal k n r ^ s := by
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp, genericQuadricIdeal_def]
    rfl
  let S_anti := (Finset.univ : Finset (Fin n)).finsuppAntidiag i
  let e_anti := (Fintype.equivFin S_anti).symm
  let g : Fin (Fintype.card S_anti) → Fin n →₀ ℕ := fun j ↦ (e_anti j).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp e_anti.injective
  have hg_deg : ∀ j, (g j).degree = i := fun j ↦
    (Finsupp.degree_eq_sum (g j)).trans (Finset.mem_finsuppAntidiag.mp (e_anti j).2).1
  have hg_surj : ∀ α : Fin n →₀ ℕ, α.degree = i → ∃ j, g j = α := fun α hα ↦ by
    have hmem : α ∈ S_anti := Finset.mem_finsuppAntidiag.mpr
      ⟨(Finsupp.degree_eq_sum α).symm.trans hα, Finset.subset_univ _⟩
    exact ⟨e_anti.symm ⟨α, hmem⟩, congrArg Subtype.val (e_anti.apply_symm_apply ⟨α, hmem⟩)⟩
  have hfin_le := finrank_homCoordSubmodule_map_le ev ⟨C, by ext c; exact aeval_C _ c⟩
    ιK (IsFractionRing.injective R₀ K) hI₀_pow_hom i g
  rw [hmap_k, hmap_K] at hfin_le
  have hk := quotientHilbertFun_add_finrank_homCoordSubmodule
    (Ideal.span (Set.range f) ^ s) hg_inj hg_deg hg_surj
  have hK := quotientHilbertFun_add_finrank_homCoordSubmodule
    (genericQuadricIdeal k n r ^ s) hg_inj hg_deg hg_surj
  dsimp only [K] at hfin_le hK ⊢
  omega

private lemma quotientHilbertFun_genericQuadricIdeal_pow_le_of_alg {k L : Type*} [Field k] [Field L]
    [Algebra k L] {n r : ℕ} {f : Fin r → MvPolynomial (Fin n) L}
    (hf : ∀ j, (f j).IsHomogeneous 2) (s i : ℕ) :
    quotientHilbertFun (GenericQuadricField k n r) n (genericQuadricIdeal k n r ^ s) i ≤
      quotientHilbertFun L n (Ideal.span (Set.range f) ^ s) i := by
  let R₀ := GenericQuadricCoeffRing k n r
  let K := GenericQuadricField k n r
  let KL := GenericQuadricField L n r
  have hspecL := quotientHilbertFun_genericQuadricIdeal_pow_le hf s i
  let φ₀ : GenericQuadricCoeffRing k n r →+* GenericQuadricCoeffRing L n r :=
    MvPolynomial.map (algebraMap k L)
  have hφ₀_inj : Function.Injective φ₀ :=
    MvPolynomial.map_injective _ (RingHom.injective (algebraMap k L))
  let g_lift : R₀ →+* KL :=
    (algebraMap (GenericQuadricCoeffRing L n r) KL).comp φ₀
  have hg_inj : Function.Injective g_lift :=
    (IsFractionRing.injective (GenericQuadricCoeffRing L n r) KL).comp hφ₀_inj
  let φ : GenericQuadricField k n r →+* GenericQuadricField L n r :=
    IsFractionRing.lift hg_inj
  have hmap_gen : ∀ j, MvPolynomial.map φ (genericQuadric k n r j) = genericQuadric L n r j := by
    intro j
    rw [genericQuadric_def, genericQuadric_def, MvPolynomial.map_map, genericQuadricIntegral_def,
      genericQuadricIntegral_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_mul, map_C, map_C, map_monomial, map_monomial]
    have hm1 : (φ.comp (algebraMap R₀ K)) (1 : R₀) = (1 : KL) :=
      map_one (φ.comp (algebraMap R₀ K))
    have hm2 : (algebraMap (GenericQuadricCoeffRing L n r) KL)
        (1 : GenericQuadricCoeffRing L n r) = (1 : KL) :=
      map_one (algebraMap (GenericQuadricCoeffRing L n r) KL)
    rw [hm1, hm2]
    congr 2
    rw [RingHom.comp_apply]
    change φ (algebraMap R₀ K (X (j, m))) =
      algebraMap (GenericQuadricCoeffRing L n r) KL (X (j, m))
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    change (algebraMap (GenericQuadricCoeffRing L n r) KL)
        (MvPolynomial.map (algebraMap k L) (X (j, m))) =
      (algebraMap (GenericQuadricCoeffRing L n r) KL) (X (j, m))
    rw [MvPolynomial.map_X]
  have hmap_ideal : (genericQuadricIdeal k n r ^ s).map (MvPolynomial.map φ) =
      genericQuadricIdeal L n r ^ s := by
    rw [Ideal.map_pow, genericQuadricIdeal_def, genericQuadricIdeal_def, Ideal.map_span,
      ← Set.range_comp]
    congr 2
    exact congrArg Set.range (funext hmap_gen)
  have hinv := quotientHilbertFun_map_fieldHom φ
    (isHomogeneous_ideal_pow (isHomogeneous_genericQuadricIdeal k n r) s) i
  rw [hmap_ideal] at hinv
  omega

/-- Monotonicity of Hilbert functions of generic quadratic powers with respect to generator count:
for `r₁ ≤ r₂`, increasing the number of generic quadrics can only decrease `quotientHilbertFun`. -/
theorem genericQuadricIdeal_mono {k : Type*} [Field k] {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (s i : ℕ) :
    quotientHilbertFun (GenericQuadricField k n r₂) n (genericQuadricIdeal k n r₂ ^ s) i ≤
      quotientHilbertFun (GenericQuadricField k n r₁) n (genericQuadricIdeal k n r₁ ^ s) i := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    have hzero : genericQuadricIdeal k n 0 = ⊥ := by
      rw [genericQuadricIdeal_def, Set.range_eq_empty, Ideal.span_empty]
    rw [hzero]
    cases s with
    | zero => simp [pow_zero, Ideal.one_eq_top]
    | succ s =>
      rw [Ideal.bot_pow (Nat.succ_ne_zero s), quotientHilbertFun_bot]
      exact quotientHilbertFun_bot (GenericQuadricField k n r₂) n i ▸
        quotientHilbertFun_anti bot_le i
  · have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero hr₁
    let f : Fin r₂ → MvPolynomial (Fin n) (GenericQuadricField k n r₁) := fun j ↦
      if h : j.1 < r₁ then genericQuadric k n r₁ ⟨j.1, h⟩
      else genericQuadric k n r₁ ⟨0, hr₁_pos⟩
    have hf : ∀ j, (f j).IsHomogeneous 2 := fun j ↦ by
      dsimp only [f]; split_ifs <;> exact isHomogeneous_genericQuadric k n r₁ _
    have hrange : Set.range f = Set.range (genericQuadric k n r₁) := by
      ext p; simp only [Set.mem_range, f]
      constructor
      · rintro ⟨j, rfl⟩
        split_ifs with hj
        · exact ⟨⟨j.1, hj⟩, rfl⟩
        · exact ⟨⟨0, hr₁_pos⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        refine ⟨⟨j.1, j.2.trans_le hr⟩, ?_⟩
        simp [j.2]
    let alg₀ : Algebra k (GenericQuadricField k n r₁) :=
      ((algebraMap (GenericQuadricCoeffRing k n r₁)
        (GenericQuadricField k n r₁)).comp C).toAlgebra
    have hle := @quotientHilbertFun_genericQuadricIdeal_pow_le_of_alg k
      (GenericQuadricField k n r₁) _ _ alg₀ n r₂ f hf s i
    rwa [hrange, ← genericQuadricIdeal_def] at hle

private noncomputable def sqOrZero {k : Type*} [Field k] (n r : ℕ) (j : Fin r) :
    MvPolynomial (Fin n) k :=
  if h : j.1 < n then (X ⟨j.1, h⟩) ^ 2 else 0

private lemma sqOrZero_isHomogeneous {k : Type*} [Field k] (n r : ℕ) (j : Fin r) :
    (sqOrZero (k := k) n r j).IsHomogeneous 2 := by
  dsimp only [sqOrZero]
  split_ifs with h
  · rw [X_pow_eq_monomial]
    exact isHomogeneous_monomial 1 (by simp)
  · exact isHomogeneous_zero _ _ 2

private lemma sqOrZero_eq_of_lt {k : Type*} [Field k] {n r : ℕ} (hnr : n ≤ r) (i : Fin n) :
    sqOrZero (k := k) n r ⟨i.1, i.2.trans_le hnr⟩ = (X i : MvPolynomial (Fin n) k) ^ 2 := by
  dsimp only [sqOrZero]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

/-- Whenever `n ≤ r`, the quotient by `genericQuadricIdeal k n r` is an Artinian ring. -/
theorem isArtinianRing_quotient_genericQuadricIdeal_of_le {k : Type*} [Field k] {n r : ℕ}
    (hnr : n ≤ r) :
    IsArtinianRing
      (MvPolynomial (Fin n) (GenericQuadricField k n r) ⧸ genericQuadricIdeal k n r) := by
  have hvars_le : idealOfVars (Fin n) k ^ (n + 1) ≤
      Ideal.span (Set.range (sqOrZero (k := k) n r)) := by
    intro p hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hdeg : n + 1 ≤ ∑ i : Fin n, α i :=
      Finsupp.degree_eq_sum α ▸ (mem_pow_idealOfVars_iff (n + 1) p).mp hp α hα
    obtain ⟨i, hi⟩ : ∃ i : Fin n, 2 ≤ α i := by
      by_contra! hlt
      have hsum_le : ∑ i : Fin n, α i ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (hlt i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
      omega
    obtain ⟨δ, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    have hsplit : monomial (Finsupp.single i 2 + δ) (p.coeff (Finsupp.single i 2 + δ)) =
        (C (p.coeff (Finsupp.single i 2 + δ)) * monomial δ 1) *
          sqOrZero (k := k) n r ⟨i.1, i.2.trans_le hnr⟩ := by
      rw [sqOrZero_eq_of_lt hnr i, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, mul_one,
        C_mul_monomial, mul_one, add_comm]
    exact hsplit ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i.1, i.2.trans_le hnr⟩, rfl⟩)
  have hzero_k : quotientHilbertFun k n (Ideal.span (Set.range (sqOrZero (k := k) n r)) ^ 1)
      (n + 1) = 0 := by
    rw [pow_one]
    exact quotientHilbertFun_eq_zero_of_pow_idealOfVars_le hvars_le le_rfl
  have hzero_K : quotientHilbertFun (GenericQuadricField k n r) n
      (genericQuadricIdeal k n r) (n + 1) = 0 := by
    have hle := quotientHilbertFun_genericQuadricIdeal_pow_le
      (sqOrZero_isHomogeneous (k := k) n r) 1 (n + 1)
    rw [pow_one, hzero_k] at hle; omega
  refine (isArtinianRing_quotient_iff_exists_pow_idealOfVars_le
    (isHomogeneous_genericQuadricIdeal k n r)).mpr ⟨n + 1, ?_⟩
  rw [pow_idealOfVars_eq_span, Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  let S_anti := (Finset.univ : Finset (Fin n)).finsuppAntidiag (n + 1)
  let e_anti := (Fintype.equivFin S_anti).symm
  let g : Fin (Fintype.card S_anti) → Fin n →₀ ℕ := fun j ↦ (e_anti j).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp e_anti.injective
  have hg_deg : ∀ j, (g j).degree = n + 1 := fun j ↦
    (Finsupp.degree_eq_sum (g j)).trans (Finset.mem_finsuppAntidiag.mp (e_anti j).2).1
  have hg_surj : ∀ β : Fin n →₀ ℕ, β.degree = n + 1 → ∃ j, g j = β := fun β hβ ↦ by
    have hmem : β ∈ S_anti := Finset.mem_finsuppAntidiag.mpr
      ⟨(Finsupp.degree_eq_sum β).symm.trans hβ, Finset.subset_univ _⟩
    exact ⟨e_anti.symm ⟨β, hmem⟩, congrArg Subtype.val (e_anti.apply_symm_apply ⟨β, hmem⟩)⟩
  have hsum := quotientHilbertFun_add_finrank_homCoordSubmodule
    (genericQuadricIdeal k n r) hg_inj hg_deg hg_surj
  rw [hzero_K, zero_add] at hsum
  have hfin_eq : Module.finrank (GenericQuadricField k n r)
      (homCoordSubmodule (genericQuadricIdeal k n r) (n + 1) g) =
      Module.finrank (GenericQuadricField k n r)
        (Fin (Fintype.card S_anti) → GenericQuadricField k n r) := by
    rw [Module.finrank_fin_fun]; exact hsum
  have hsub_top : homCoordSubmodule (genericQuadricIdeal k n r) (n + 1) g = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin_eq
  obtain ⟨j₀, hj₀⟩ := hg_surj α hα
  have hmem_top : (Pi.single j₀ (1 : GenericQuadricField k n r)) ∈
      homCoordSubmodule (genericQuadricIdeal k n r) (n + 1) g := by
    rw [hsub_top]; trivial
  obtain ⟨p, hpJ, hpH, hpC⟩ := hmem_top
  have hp_eq : p = monomial α (1 : GenericQuadricField k n r) := by
    ext β
    by_cases hβ : β.degree = n + 1
    · obtain ⟨j, rfl⟩ := hg_surj β hβ
      rw [hpC j, coeff_monomial]
      by_cases hjj : j = j₀
      · subst hjj
        rw [Pi.single_eq_same, hj₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [Pi.single_eq_of_ne hjj,
          ite_eq_right_iff.mpr fun h ↦ absurd (hg_inj (hj₀.trans h)) (Ne.symm hjj)]
    · rw [coeff_monomial, ite_eq_right_iff.mpr fun (h : α = β) ↦ absurd (h ▸ hα) hβ]
      by_contra hne
      apply hβ; rw [Finsupp.degree_eq_weight_one]; exact hpH hne
  change monomial α (1 : GenericQuadricField k n r) ∈ genericQuadricIdeal k n r
  rwa [← hp_eq]

/-! ### 2. Stabilization predicate and minimal Veronese generator threshold `φ(n)` -/

/-- Predicate asserting that `r` generic quadratic forms in `n` variables over `k` eventually reach
the full Veronese powers: `genericQuadricIdeal k n r ^ s = idealOfVars ^ (2 * s)` for all
sufficiently large `s ≥ 1`. -/
def VeroneseStabilizesAt (k : Type*) [Field k] (n r : ℕ) : Prop :=
  ∃ s₀ ≥ 1, ∀ s ≥ s₀,
    genericQuadricIdeal k n r ^ s =
      idealOfVars (Fin n) (GenericQuadricField k n r) ^ (2 * s)

lemma veroneseStabilizesAt_def (k : Type*) [Field k] (n r : ℕ) :
    VeroneseStabilizesAt k n r =
      (∃ s₀ ≥ 1, ∀ s ≥ s₀,
        genericQuadricIdeal k n r ^ s =
          idealOfVars (Fin n) (GenericQuadricField k n r) ^ (2 * s)) := by
  rfl

@[simp, grind =]
theorem veroneseStabilizesAt_iff (k : Type*) [Field k] (n r : ℕ) :
    VeroneseStabilizesAt k n r ↔
      ∃ s₀ ≥ 1, ∀ s ≥ s₀,
        genericQuadricIdeal k n r ^ s =
          idealOfVars (Fin n) (GenericQuadricField k n r) ^ (2 * s) := by
  rfl

/-- Taking `r = Fintype.card (QuadMonomialIdx n)` (all quadratic monomials) stabilizes already at
`s₀ = 1` for every field `k` and `n : ℕ`. -/
theorem veroneseStabilizesAt_card_quadMonomialIdx (k : Type*) [Field k] (n : ℕ) :
    VeroneseStabilizesAt k n (Fintype.card (QuadMonomialIdx n)) := by
  let r := Fintype.card (QuadMonomialIdx n)
  let e : Fin r ≃ QuadMonomialIdx n := (Fintype.equivFin (QuadMonomialIdx n)).symm
  let f : Fin r → MvPolynomial (Fin n) k := fun j ↦ monomial (e j).1 1
  have hf : ∀ j, (f j).IsHomogeneous 2 := fun j ↦ isHomogeneous_monomial 1 (e j).2
  have hspan_f : Ideal.span (Set.range f) = idealOfVars (Fin n) k ^ 2 := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (mem_pow_idealOfVars_iff 2 (f j)).mpr fun α hα ↦ by
        rw [Finsupp.degree_eq_weight_one]
        exact (hf j (mem_support_iff.mp hα)).ge
    · rw [pow_idealOfVars_eq_span, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      have hdeg : α.degree = 2 := hα
      exact Ideal.subset_span ⟨e.symm ⟨α, hdeg⟩, by
        change monomial (e (e.symm ⟨α, hdeg⟩)).1 1 = monomial α 1
        rw [e.apply_symm_apply]⟩
  have hI_eq : genericQuadricIdeal k n r =
      idealOfVars (Fin n) (GenericQuadricField k n r) ^ 2 := by
    have hle := (isQuadraticIdeal_genericQuadricIdeal k n r).le_idealOfVars_sq
    have hvars_hom :
        (idealOfVars (Fin n) (GenericQuadricField k n r) ^ 2).IsHomogeneous
          (homogeneousSubmodule (Fin n) (GenericQuadricField k n r)) :=
      isHomogeneous_ideal_pow
        (Ideal.homogeneous_span _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨1, isHomogeneous_X _ j⟩)) 2
    refine eq_of_le_of_quotientHilbertFun_eq hle hvars_hom fun i ↦ ?_
    by_cases hi : i < 2
    · have h1 := quotientHilbertFun_pow_of_le_idealOfVars_sq hle (s := 1) (by omega : i < 2 * 1)
      have h2 := quotientHilbertFun_pow_of_le_idealOfVars_sq
        (le_rfl : idealOfVars (Fin n) (GenericQuadricField k n r) ^ 2 ≤ _)
        (s := 1) (by omega : i < 2 * 1)
      rw [pow_one] at h1 h2; exact h1.trans h2.symm
    · have hspec := quotientHilbertFun_genericQuadricIdeal_pow_le hf 1 i
      rw [pow_one, pow_one, hspan_f,
        quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl (Nat.le_of_not_lt hi)] at hspec
      have h0 : quotientHilbertFun (GenericQuadricField k n r) n
          (genericQuadricIdeal k n r) i = 0 := Nat.eq_zero_of_le_zero hspec
      rw [h0, quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl (Nat.le_of_not_lt hi)]
  refine ⟨1, le_rfl, fun s _ ↦ ?_⟩
  rw [hI_eq, ← pow_mul]

/-- Minimal number `φ(n)` of generic quadratic generators in `n` variables over `k` whose high
powers coincide with `idealOfVars ^ (2 * s)` (`sInf {r : ℕ | VeroneseStabilizesAt k n r}`). -/
noncomputable def minVeroneseQuadricCount (k : Type*) [Field k] (n : ℕ) : ℕ :=
  sInf {r : ℕ | VeroneseStabilizesAt k n r}

lemma minVeroneseQuadricCount_def (k : Type*) [Field k] (n : ℕ) :
    minVeroneseQuadricCount k n = sInf {r : ℕ | VeroneseStabilizesAt k n r} := by
  rfl

/-- `minVeroneseQuadricCount k n` itself satisfies `VeroneseStabilizesAt k n`. -/
theorem veroneseStabilizesAt_minVeroneseQuadricCount (k : Type*) [Field k] (n : ℕ) :
    VeroneseStabilizesAt k n (minVeroneseQuadricCount k n) :=
  Nat.sInf_mem (s := {r : ℕ | VeroneseStabilizesAt k n r})
    ⟨Fintype.card (QuadMonomialIdx n), veroneseStabilizesAt_card_quadMonomialIdx k n⟩

/-- Every `r` satisfying `VeroneseStabilizesAt k n r` is at least `minVeroneseQuadricCount k n`. -/
theorem minVeroneseQuadricCount_le {k : Type*} [Field k] {n r : ℕ}
    (hr : VeroneseStabilizesAt k n r) :
    minVeroneseQuadricCount k n ≤ r :=
  Nat.sInf_le hr

/-- Exact characterization `minVeroneseQuadricCount k n = m` from attainment at `m` and failure
for all `r < m`. -/
theorem minVeroneseQuadricCount_eq_iff {k : Type*} [Field k] {n m : ℕ} :
    minVeroneseQuadricCount k n = m ↔
      VeroneseStabilizesAt k n m ∧ ∀ r < m, ¬ VeroneseStabilizesAt k n r := by
  refine ⟨?_, fun ⟨hm, hlt⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨veroneseStabilizesAt_minVeroneseQuadricCount k n,
      fun r hr hmem ↦ (Nat.sInf_le hmem).not_gt hr⟩
  · exact le_antisymm (minVeroneseQuadricCount_le hm)
      (by_contra fun h ↦ hlt _ (Nat.lt_of_not_ge h)
        (veroneseStabilizesAt_minVeroneseQuadricCount k n))

end Papers.arxiv_2311_02860
