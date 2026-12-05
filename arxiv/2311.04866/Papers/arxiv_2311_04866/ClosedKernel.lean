module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. I. Efimov, A. P. Petravchuk, M. S.
   Sydorov, "Centralizers of Jacobian derivations", arXiv:2311.04866v1,
   https://arxiv.org/abs/2311.04866v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2311_04866.PolyFibration

import PaperLib.FieldTheory.Transcendence.RationalFunctionField
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.Derivation.Algebraic

/-!
# Rings and Fields of Constants of Bivariate Jacobian Derivations

This module establishes the kernel structure of Jacobian derivations $D_f$ on $\mathbb{K}[x, y]$
and on its fraction field $R = \mathbb{K}(x, y)$ over an algebraically closed field $\mathbb{K}$
of characteristic zero:

- `Papers.«arxiv-2311.04866».ratJacobianDeriv`: extension of $D_p$ to
  `FractionRing (MvPolynomial (Fin 2) K)`.
- `Papers.«arxiv-2311.04866».isAlgebraic_ratAdjoin_of_ratJacobianDeriv_eq_zero`: every rational
  function $\varphi \in \ker_R(D_p)$ is algebraic over $\mathbb{K}(p)$ when $p \notin \mathbb{K}$.
- `Papers.«arxiv-2311.04866».ratJacobianDeriv_ker_eq_adjoin`: $\ker_R(D_p) = \mathbb{K}(p)$ for
  nonconstant closed $p \in \mathbb{K}[x, y] \setminus \mathbb{K}$ (Section 3, `main.tex:409`).
- `Papers.«arxiv-2311.04866».kerSubalgebra_jacobianDeriv_eq_adjoin`: **Lemma 1(2)**
  (`\label{lem1}`, `main.tex:162-164`), $\ker(D_f) = \mathbb{K}[p]$ for nonconstant $f$ with
  generative closed polynomial $p$.

## Source correspondence

- Lemma 1(2) (`\label{lem1}`, `main.tex:162-164`): `kerSubalgebra_jacobianDeriv_eq_adjoin`.
- Section 3 (`main.tex:409`): `ratJacobianDeriv_ker_eq_adjoin` ($\ker_R D_p = \mathbb{K}(p)$).
-/

@[expose] public section

namespace Papers.arxiv_2311_04866

open MvPolynomial
open scoped Polynomial

section RationalExtension

variable {K : Type*} [Field K]

/-- The extension of the Jacobian derivation $D_p$ to the rational function field
$R = \mathbb{K}(x, y) = \mathrm{FractionRing}(\mathbb{K}[x, y])$. -/
noncomputable def ratJacobianDeriv (p : MvPolynomial (Fin 2) K) :
    Derivation K (FractionRing (MvPolynomial (Fin 2) K))
      (FractionRing (MvPolynomial (Fin 2) K)) :=
  (jacobianDeriv p).localization (nonZeroDivisors (MvPolynomial (Fin 2) K))
    (FractionRing (MvPolynomial (Fin 2) K))

theorem ratJacobianDeriv_def (p : MvPolynomial (Fin 2) K) :
    ratJacobianDeriv p = (jacobianDeriv p).localization
      (nonZeroDivisors (MvPolynomial (Fin 2) K)) (FractionRing (MvPolynomial (Fin 2) K)) := rfl

@[simp]
theorem ratJacobianDeriv_algebraMap (p a : MvPolynomial (Fin 2) K) :
    ratJacobianDeriv p
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) a) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (jacobianDeriv p a) :=
  Derivation.localization_algebraMap (nonZeroDivisors (MvPolynomial (Fin 2) K))
    (FractionRing (MvPolynomial (Fin 2) K)) (jacobianDeriv p) a

end RationalExtension

section KernelTheorems

private noncomputable def finOneAlgEquivPolyLocal (K : Type*) [CommRing K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X))
    (Polynomial.aeval (X (0 : Fin 1)))
    (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)

private lemma aeval_eq_zero_of_transcendental {K F : Type*} [CommRing K] [CommRing F]
    [Algebra K F] {x : F} (hx : Transcendental K x) {P : K[X]}
    (hP : Polynomial.aeval x P = 0) : P = 0 := by
  by_contra hP0
  exact hx ⟨P, hP0, hP⟩

private lemma transcendental_algebraMap_fractionRing {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} (hp : Transcendental K p) :
    Transcendental K
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) p) := by
  intro ⟨P, hP0, hPa⟩
  apply hp
  refine ⟨P, hP0, ?_⟩
  apply IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  rw [map_zero, ← hPa]
  exact (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K))) p P).symm

private lemma eq_C_of_isUnit_mvPoly {K : Type*} [Field K]
    {q : MvPolynomial (Fin 2) K} (hq : IsUnit q) :
    q ∈ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial K[X] :=
    (MvPolynomial.finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (finOneAlgEquivPolyLocal K))
  have h1 : IsUnit (e q) := hq.map e.toRingHom
  obtain ⟨p1, hp1_unit, hp1_eq⟩ := Polynomial.isUnit_iff.mp h1
  obtain ⟨c, _, hc_eq⟩ := Polynomial.isUnit_iff.mp hp1_unit
  refine ⟨c, e.injective ?_⟩
  rw [← hp1_eq, ← hc_eq]
  simp [e, finSuccEquiv_apply, finOneAlgEquivPolyLocal]

private lemma algebraicIndependent_pair_of_transcendental {K F : Type*} [Field K] [Field F]
    [Algebra K F] {a b : F} (ha : Transcendental K a)
    (hb : Transcendental (IntermediateField.adjoin K ({a} : Set F)) b) :
    AlgebraicIndependent K ![a, b] := by
  let Ka := IntermediateField.adjoin K ({a} : Set F)
  have ha_mem : a ∈ Ka := IntermediateField.subset_adjoin K _ rfl
  let e1 : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] := finOneAlgEquivPolyLocal K
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial K[X] :=
    ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans
      (MvPolynomial.finSuccEquiv K 1)).trans (Polynomial.mapAlgEquiv e1)
  let evalKa : K[X] →+* Ka :=
    (Polynomial.aeval (⟨a, ha_mem⟩ : Ka) : K[X] →ₐ[K] Ka).toRingHom
  have he_eval : ∀ Q : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![a, b] Q =
        Polynomial.eval₂ (algebraMap Ka F) b (Polynomial.map evalKa (e Q)) := by
    let phiRing : MvPolynomial (Fin 2) K →+* F :=
      ((Polynomial.eval₂RingHom (algebraMap Ka F) b).comp (Polynomial.mapRingHom evalKa)).comp
        e.toRingHom
    let phi : MvPolynomial (Fin 2) K →ₐ[K] F :=
      { phiRing with
        commutes' := fun c ↦ by
          have hc : e (C c) = Polynomial.C (Polynomial.C c) := AlgEquiv.commutes e c
          simp [phiRing, RingHom.comp_apply, hc, evalKa, Polynomial.coe_eval₂RingHom] }
    have hphi : MvPolynomial.aeval ![a, b] = phi := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i
      · have h0 : e (X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
          have h1 : (MvPolynomial.finSuccEquiv K 1) (X (1 : Fin 2)) =
              Polynomial.C (X (0 : Fin 1)) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
          simp [e, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1, e1,
            finOneAlgEquivPolyLocal]
        simp [phi, phiRing, RingHom.comp_apply, h0, evalKa, Polynomial.coe_eval₂RingHom]
      · have h1 : e (X (1 : Fin 2)) = Polynomial.X := by
          simp [e, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, finSuccEquiv_X_zero]
        simp [phi, phiRing, RingHom.comp_apply, h1, evalKa, Polynomial.coe_eval₂RingHom]
    intro Q
    exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] F ↦ f Q) hphi
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q hPQ
  have hsub : MvPolynomial.aeval ![a, b] (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  rw [he_eval] at hsub
  have hpoly0 : Polynomial.map evalKa (e (P - Q)) = 0 := by
    by_contra hne
    exact hb ⟨Polynomial.map evalKa (e (P - Q)), hne, hsub⟩
  have he0 : e (P - Q) = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    have hj := congrArg (fun R : Ka[X] ↦ R.coeff j) hpoly0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
    have hj' : Polynomial.aeval a ((e (P - Q)).coeff j) = 0 := by
      have h1 : algebraMap Ka F (evalKa ((e (P - Q)).coeff j)) =
          Polynomial.aeval a ((e (P - Q)).coeff j) := by
        rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq K Ka F]
        exact Polynomial.hom_eval₂ ((e (P - Q)).coeff j) (algebraMap K Ka)
          (algebraMap Ka F) ⟨a, ha_mem⟩
      rw [← h1, hj, map_zero]
    exact aeval_eq_zero_of_transcendental ha hj'
  exact sub_eq_zero.mp (e.injective (he0.trans (map_zero e).symm))

/-- Over a field of characteristic zero, if $p \in \mathbb{K}[x, y] \setminus \mathbb{K}$, then
every rational function $\varphi \in \ker_R(D_p)$ is algebraic over $\mathbb{K}(p)$. -/
theorem isAlgebraic_ratAdjoin_of_ratJacobianDeriv_eq_zero {K : Type*} [Field K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} (hp : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {φ : FractionRing (MvPolynomial (Fin 2) K)} (hφ : ratJacobianDeriv p φ = 0) :
    IsAlgebraic (ratAdjoin p) φ := by
  by_contra hnotalg
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  let pR : R := algebraMap A R p
  have hp_tr : Transcendental K p := transcendental_of_not_mem_range_C hp
  have hpR_tr : Transcendental K pR := transcendental_algebraMap_fractionRing hp_tr
  have hind : AlgebraicIndependent K ![pR, φ] :=
    algebraicIndependent_pair_of_transcendental hpR_tr hnotalg
  have hind_lift : AlgebraicIndependent K (fun i : ULift (Fin 2) ↦ ![pR, φ] i.down) :=
    hind.comp ULift.down ULift.down_injective
  have htrdeg : Algebra.trdeg K R = 2 := by
    simp [R, A]
  have htb : IsTranscendenceBasis K (fun i : ULift (Fin 2) ↦ ![pR, φ] i.down) :=
    hind_lift.isTranscendenceBasis_of_trdeg_le (by simp [htrdeg]) (by simp [htrdeg])
  let B := Algebra.adjoin K (Set.range (fun i : ULift (Fin 2) ↦ ![pR, φ] i.down))
  let F := IntermediateField.adjoin K ({pR, φ} : Set R)
  have hBF : B ≤ F.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro x ⟨⟨i⟩, rfl⟩
    fin_cases i
    · exact IntermediateField.subset_adjoin K _ (Or.inl rfl)
    · exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
  have halg_B : Algebra.IsAlgebraic B R := htb.isAlgebraic
  have halg_F : ∀ z : R, IsAlgebraic F z := by
    intro z
    obtain ⟨P, hP0, hPz⟩ := halg_B.isAlgebraic z
    let incl : B →+* F := (Subalgebra.inclusion hBF).toRingHom
    refine ⟨P.map incl, ?_, ?_⟩
    · intro h0
      exact hP0 (Polynomial.map_injective incl (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (h0.trans (Polynomial.map_zero _).symm))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hPz
  have hD_vanish : ∀ b ∈ F.toSubalgebra, ratJacobianDeriv p b = 0 := by
    let S : Subfield R :=
      { carrier := {z : R | ratJacobianDeriv p z = 0}
        mul_mem' := fun {x y} hx hy ↦ by
          change ratJacobianDeriv p (x * y) = 0
          rw [(ratJacobianDeriv p).leibniz, hx, hy, smul_zero, smul_zero, add_zero]
        one_mem' := (ratJacobianDeriv p).map_one_eq_zero
        add_mem' := fun {x y} hx hy ↦ by
          change ratJacobianDeriv p (x + y) = 0
          rw [map_add, hx, hy, add_zero]
        zero_mem' := map_zero _
        neg_mem' := fun {x} hx ↦ by
          change ratJacobianDeriv p (-x) = 0
          rw [map_neg, hx, neg_zero]
        inv_mem' := fun {x} hx ↦ by
          change ratJacobianDeriv p x⁻¹ = 0
          by_cases hx0 : x = 0
          · subst hx0; simp
          · have hmul := (ratJacobianDeriv p).leibniz x x⁻¹
            rw [mul_inv_cancel₀ hx0, (ratJacobianDeriv p).map_one_eq_zero, hx, smul_zero,
              add_zero, smul_eq_mul] at hmul
            exact (mul_eq_zero.mp hmul.symm).resolve_left hx0 }
    let L : IntermediateField K R :=
      { S with
        algebraMap_mem' := fun c ↦ (ratJacobianDeriv p).map_algebraMap c }
    have hle : F ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · rw [hz]
        change ratJacobianDeriv p pR = 0
        rw [ratJacobianDeriv_algebraMap, jacobianDeriv_self, map_zero]
      · rw [hz]
        exact hφ
    intro b hb
    exact hle hb
  have : CharZero R :=
    ⟨fun a b h ↦ Nat.cast_injective
      ((algebraMap K R).injective (by simpa only [map_natCast] using h))⟩
  have hD_zero : ∀ z : R, ratJacobianDeriv p z = 0 :=
    fun z ↦ Derivation.apply_eq_zero_of_isAlgebraic (ratJacobianDeriv p) hD_vanish (halg_F z)
  have hDp0 : jacobianDeriv p = 0 := by
    refine derivation_fin2_ext ?_ ?_
    · apply IsFractionRing.injective A R
      have h0 := hD_zero (algebraMap A R (X 0))
      rw [ratJacobianDeriv_algebraMap] at h0
      exact h0.trans (map_zero (algebraMap A R)).symm
    · apply IsFractionRing.injective A R
      have h1 := hD_zero (algebraMap A R (X 1))
      rw [ratJacobianDeriv_algebraMap] at h1
      exact h1.trans (map_zero (algebraMap A R)).symm
  exact hp ((jacobianDeriv_eq_zero_iff p).mp hDp0)

/-- **Rational Kernel Theorem** (Section 3, `main.tex:409`): over an algebraically closed field
$\mathbb{K}$ of characteristic zero, if $p \in \mathbb{K}[x, y] \setminus \mathbb{K}$ is closed,
then $\ker_R(D_p) = \mathbb{K}(p)$ in $R = \mathbb{K}(x, y)$. -/
theorem ratJacobianDeriv_ker_eq_adjoin {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} (hp_notC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    (hp_closed : IsClosedPolynomial p) (φ : FractionRing (MvPolynomial (Fin 2) K)) :
    ratJacobianDeriv p φ = 0 ↔ φ ∈ ratAdjoin p := by
  constructor
  · intro hφ0
    have hφ_alg : IsAlgebraic (ratAdjoin p) φ :=
      isAlgebraic_ratAdjoin_of_ratJacobianDeriv_eq_zero hp_notC hφ0
    let A := MvPolynomial (Fin 2) K
    obtain ⟨w, hp_w, hw_φ, _⟩ := exists_poly_generator_of_isAlgebraic_ratAdjoin hp_notC hφ_alg
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hp_w
    obtain ⟨P, hP⟩ := hp_w
    change Polynomial.aeval w P = p at hP
    have hP_deg : 0 < P.natDegree := by
      by_contra h0
      obtain ⟨cP, hcP⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      rw [← hcP, Polynomial.aeval_C] at hP
      exact hp_notC ⟨cP, hP⟩
    let Kp := Algebra.adjoin K ({p} : Set A)
    let lc_P : K := P.leadingCoeff
    have hlc_ne : lc_P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt hP_deg)
    let Φ : Kp[X] := Polynomial.C (algebraMap K Kp lc_P⁻¹) *
      (P.map (algebraMap K Kp) - Polynomial.C ⟨p, Algebra.subset_adjoin rfl⟩)
    have hΦ_monic : Φ.Monic := by
      have hdeg_lt : (Polynomial.C (⟨p, Algebra.subset_adjoin rfl⟩ : Kp) : Kp[X]).degree <
          (P.map (algebraMap K Kp)).degree := by
        rw [Polynomial.degree_eq_natDegree
          (Polynomial.map_ne_zero (Polynomial.ne_zero_of_natDegree_gt hP_deg)),
          Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective K Kp)]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hP_deg)
      have hdeg_lt' : (-Polynomial.C (⟨p, Algebra.subset_adjoin rfl⟩ : Kp)).degree <
          (P.map (algebraMap K Kp)).degree := by
        simpa only [Polynomial.degree_neg] using hdeg_lt
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt',
        Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective K Kp),
        ← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
    have hΦ_eval : Polynomial.aeval w Φ = 0 := by
      simp only [Φ, map_mul, map_sub, Polynomial.aeval_C]
      have hmap_eval : Polynomial.aeval w (P.map (algebraMap K Kp)) = Polynomial.aeval w P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      rw [hmap_eval, hP]
      change (algebraMap Kp A) ((algebraMap K Kp) lc_P⁻¹) * (p - p) = 0
      rw [sub_self, mul_zero]
    have hw_int : IsIntegral Kp w := ⟨Φ, hΦ_monic, hΦ_eval⟩
    have hw_Kp : w ∈ Kp := by
      have hicl : IsIntegralClosure Kp Kp A := hp_closed
      obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (R := Kp) (A := Kp) (B := A)).mp hw_int
      exact hy ▸ y.2
    have hrat_le : ratAdjoin w ≤ ratAdjoin p := by
      rw [ratAdjoin_def, IntermediateField.adjoin_le_iff]
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact algebraMap_mem_ratAdjoin_of_mem_adjoin hw_Kp
    exact hrat_le hw_φ
  · intro hφ
    rw [ratAdjoin_def, IntermediateField.mem_adjoin_simple_iff] at hφ
    obtain ⟨N, D, hdiv⟩ := hφ
    by_cases hD0 : D = 0
    · rw [hD0, map_zero, div_zero] at hdiv
      rw [hdiv]
      exact (ratJacobianDeriv p).map_zero
    let A := MvPolynomial (Fin 2) K
    let R := FractionRing A
    have hp_tr : Transcendental K p := transcendental_of_not_mem_range_C hp_notC
    have hpR_tr : Transcendental K (algebraMap A R p) :=
      transcendental_algebraMap_fractionRing hp_tr
    have hD_ne : Polynomial.aeval (algebraMap A R p) D ≠ 0 :=
      fun h ↦ hD0 (aeval_eq_zero_of_transcendental hpR_tr h)
    have hker_poly : ∀ Q : K[X],
        ratJacobianDeriv p (Polynomial.aeval (algebraMap A R p) Q) = 0 := by
      intro Q
      rw [← IsScalarTower.coe_toAlgHom' K A R, Polynomial.aeval_algHom_apply,
        IsScalarTower.coe_toAlgHom' K A R, ratJacobianDeriv_algebraMap, derivation_aeval,
        jacobianDeriv_self, mul_zero, map_zero]
    rw [hdiv, ← mul_inv_cancel_right₀ hD_ne (ratJacobianDeriv p _)]
    have hleib := (ratJacobianDeriv p).leibniz
      (Polynomial.aeval (algebraMap A R p) N / Polynomial.aeval (algebraMap A R p) D)
      (Polynomial.aeval (algebraMap A R p) D)
    rw [div_mul_cancel₀ _ hD_ne, hker_poly N, hker_poly D, smul_zero, zero_add,
      smul_eq_mul] at hleib
    have h0 : ratJacobianDeriv p
        (Polynomial.aeval (algebraMap A R p) N / Polynomial.aeval (algebraMap A R p) D) = 0 :=
      (mul_eq_zero.mp hleib.symm).resolve_left hD_ne
    rw [h0, zero_mul, zero_mul]

/-- **Lemma 1(2)** (`\label{lem1}`): over an algebraically closed field $\mathbb{K}$ of
characteristic zero, if $f \in \mathbb{K}[x, y] \setminus \mathbb{K}$ and $p$ is a generative
closed polynomial for $f$, then $\ker(D_f) = \mathbb{K}[p]$. -/
theorem kerSubalgebra_jacobianDeriv_eq_adjoin {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {f p : MvPolynomial (Fin 2) K} (hf : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    (hgen : IsGenerativeClosedFor p f) :
    (jacobianDeriv f).kerSubalgebra =
      Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)) := by
  classical
  obtain ⟨hp_closed, θ, hθ⟩ := hgen
  have hp_notC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
    rintro ⟨c, rfl⟩
    apply hf
    have haeval_C : ∀ Q : K[X],
        Polynomial.aeval (C c : MvPolynomial (Fin 2) K) Q = C (Polynomial.eval c Q) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
      | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    refine ⟨Polynomial.eval c θ, ?_⟩
    rw [← hθ, haeval_C]
  have hθ_deg : 1 ≤ θ.natDegree := by
    by_contra h0
    have hdeg0 : θ.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    apply hf
    refine ⟨c, ?_⟩
    simp [← hθ, ← hc]
  have hθ'_ne : Polynomial.aeval p (Polynomial.derivative θ) ≠ 0 := by
    have hp_tr := transcendental_of_not_mem_range_C hp_notC
    intro h0
    have hd0 := aeval_eq_zero_of_transcendental hp_tr h0
    have hcoeff : (Polynomial.derivative θ).coeff (θ.natDegree - 1) =
        θ.coeff θ.natDegree * (θ.natDegree : K) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hθ_deg, Nat.cast_sub hθ_deg,
        Nat.cast_one, sub_add_cancel]
    rw [hd0, Polynomial.coeff_zero] at hcoeff
    have hne0 : θ.natDegree ≠ 0 := by omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hne0))
    have hcast : (θ.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hne0
    exact mul_ne_zero hlc hcast hcoeff.symm
  have hDf_eq : jacobianDeriv f =
      Polynomial.aeval p (Polynomial.derivative θ) • jacobianDeriv p := by
    rw [← hθ, jacobianDeriv_aeval]
  ext h
  simp only [Derivation.mem_kerSubalgebra_iff, hDf_eq, smul_apply, smul_eq_mul, mul_eq_zero,
    hθ'_ne, false_or]
  constructor
  · intro hDph
    let A := MvPolynomial (Fin 2) K
    let R := FractionRing A
    have hrat0 : ratJacobianDeriv p (algebraMap A R h) = 0 := by
      rw [ratJacobianDeriv_algebraMap, hDph, map_zero]
    have hmem_rat : algebraMap A R h ∈ ratAdjoin p :=
      (ratJacobianDeriv_ker_eq_adjoin hp_notC hp_closed _).mp hrat0
    rw [ratAdjoin_def, IntermediateField.mem_adjoin_simple_iff] at hmem_rat
    obtain ⟨N, D, hdiv⟩ := hmem_rat
    by_cases hD0 : D = 0
    · rw [hD0, map_zero, div_zero] at hdiv
      have hh0 : h = 0 :=
        IsFractionRing.injective A R (hdiv.trans (map_zero (algebraMap A R)).symm)
      rw [hh0]
      exact zero_mem _
    let d_gcd := EuclideanDomain.gcd N D
    have hd0 : d_gcd ≠ 0 := fun h0 ↦ hD0 (by
      have := EuclideanDomain.gcd_dvd_right N D
      rw [show EuclideanDomain.gcd N D = 0 from h0, zero_dvd_iff] at this
      exact this)
    let N' := N / d_gcd
    let D' := D / d_gcd
    have hN_eq : N = d_gcd * N' := (EuclideanDomain.mul_div_cancel' hd0
      (EuclideanDomain.gcd_dvd_left N D)).symm
    have hD_eq : D = d_gcd * D' := (EuclideanDomain.mul_div_cancel' hd0
      (EuclideanDomain.gcd_dvd_right N D)).symm
    have hD'0 : D' ≠ 0 := fun h0 ↦ hD0 (by rw [hD_eq, h0, mul_zero])
    have hp_tr := transcendental_of_not_mem_range_C hp_notC
    have hpR_tr : Transcendental K (algebraMap A R p) :=
      transcendental_algebraMap_fractionRing hp_tr
    have hd_ne : Polynomial.aeval (algebraMap A R p) d_gcd ≠ 0 :=
      fun h0 ↦ hd0 (aeval_eq_zero_of_transcendental hpR_tr h0)
    have hD'_ne : Polynomial.aeval (algebraMap A R p) D' ≠ 0 :=
      fun h0 ↦ hD'0 (aeval_eq_zero_of_transcendental hpR_tr h0)
    have haev : ∀ Q : K[X],
        algebraMap A R (Polynomial.aeval p Q) = Polynomial.aeval (algebraMap A R p) Q := by
      intro Q
      rw [← IsScalarTower.coe_toAlgHom' K A R, Polynomial.aeval_algHom_apply,
        IsScalarTower.coe_toAlgHom' K A R]
    have hmul_A : h * Polynomial.aeval p D' = Polynomial.aeval p N' := by
      apply IsFractionRing.injective A R
      rw [map_mul, haev D', haev N']
      rw [hN_eq, hD_eq, map_mul, map_mul, mul_div_mul_left _ _ hd_ne] at hdiv
      change algebraMap A R h =
        Polynomial.aeval (algebraMap A R p) N' / Polynomial.aeval (algebraMap A R p) D' at hdiv
      rw [hdiv, div_mul_cancel₀ _ hD'_ne]
    obtain ⟨U, V, hUV⟩ : ∃ U V : K[X], U * N' + V * D' = 1 := by
      refine ⟨EuclideanDomain.gcdA N D, EuclideanDomain.gcdB N D, ?_⟩
      have h1 := EuclideanDomain.gcd_eq_gcd_ab N D
      apply mul_left_cancel₀ hd0
      calc d_gcd * (EuclideanDomain.gcdA N D * N' + EuclideanDomain.gcdB N D * D')
          = (d_gcd * N') * EuclideanDomain.gcdA N D +
              (d_gcd * D') * EuclideanDomain.gcdB N D := by ring
        _ = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D := by rw [← hN_eq, ← hD_eq]
        _ = d_gcd * 1 := by rw [← h1, mul_one]
    have hbez_p :
        Polynomial.aeval p D' * (Polynomial.aeval p U * h + Polynomial.aeval p V) = 1 := by
      have h1 := congrArg (Polynomial.aeval p) hUV
      simp only [map_add, map_mul, map_one] at h1
      calc Polynomial.aeval p D' * (Polynomial.aeval p U * h + Polynomial.aeval p V)
          = Polynomial.aeval p U * (h * Polynomial.aeval p D') +
              Polynomial.aeval p V * Polynomial.aeval p D' := by ring
        _ = Polynomial.aeval p U * Polynomial.aeval p N' +
              Polynomial.aeval p V * Polynomial.aeval p D' := by rw [hmul_A]
        _ = 1 := h1
    have hD'p_unit : IsUnit (Polynomial.aeval p D') :=
      isUnit_iff_exists_inv.mpr ⟨_, hbez_p⟩
    obtain ⟨c_val, hc_val⟩ := eq_C_of_isUnit_mvPoly hD'p_unit
    have hD'_deg0 : D'.natDegree = 0 := by
      by_contra hpos
      have hsub_ne : D' - Polynomial.C c_val ≠ 0 := by
        intro h0
        have h1 : D' = Polynomial.C c_val := sub_eq_zero.mp h0
        apply hpos
        rw [h1, Polynomial.natDegree_C]
      apply hp_tr
      refine ⟨D' - Polynomial.C c_val, hsub_ne, ?_⟩
      rw [map_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, hc_val, sub_self]
    obtain ⟨cD, hcD⟩ := Polynomial.natDegree_eq_zero.mp hD'_deg0
    have hcD0 : cD ≠ 0 := fun h0 ↦ hD'0 (by rw [← hcD, h0, map_zero])
    have hh_eq : h = Polynomial.aeval p (Polynomial.C cD⁻¹ * N') := by
      rw [← hcD, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hmul_A
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hmul_A]
      calc h = C (cD⁻¹ * cD) * h := by rw [inv_mul_cancel₀ hcD0, map_one, one_mul]
        _ = C cD⁻¹ * (h * C cD) := by rw [map_mul]; ring
    rw [hh_eq, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨Polynomial.C cD⁻¹ * N', rfl⟩
  · intro hh
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hh
    obtain ⟨Q, hQ⟩ := hh
    change Polynomial.aeval p Q = h at hQ
    rw [← hQ, derivation_aeval, jacobianDeriv_self, mul_zero]

end KernelTheorems

end Papers.arxiv_2311_04866
