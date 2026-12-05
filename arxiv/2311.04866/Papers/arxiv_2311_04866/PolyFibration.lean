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

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2311_04866.Basic
public import Papers.arxiv_2311_04866.RatFuncLurothPoly

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PolynomialLuroth
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Polynomial Generators and Closed Polynomials in Two Variables

This module establishes the bivariate polynomial Lüroth-type generator theorem and closedness
properties for polynomials in $\mathbb{K}[x, y]$ over an algebraically closed field $\mathbb{K}$
of characteristic zero:

- `Papers.«arxiv-2311.04866».ratAdjoin`: the subfield $\mathbb{K}(p) \subseteq \mathbb{K}(x, y)$.
- `Papers.«arxiv-2311.04866».transcendental_of_not_mem_range_C`: nonconstant bivariate polynomials
  are transcendental over $\mathbb{K}$.
- `Papers.«arxiv-2311.04866».exists_poly_generator_of_isAlgebraic_ratAdjoin`: any rational
  function $\varphi \in \mathbb{K}(x, y)$ algebraic over $\mathbb{K}(p)$ ($p \notin \mathbb{K}$)
  lies in $\mathbb{K}(w)$ for some polynomial $w \in \mathbb{K}[x, y]$ with $p \in \mathbb{K}[w]$
  and $\mathbb{K}[x, y] \cap \mathbb{K}(w) = \mathbb{K}[w]$.
- `Papers.«arxiv-2311.04866».IsClosedPolynomial.of_irreducible`: every irreducible polynomial
  $f \in \mathbb{K}[x, y]$ over an algebraically closed field of characteristic zero is closed
  (Corollary 4, `main.tex:379`).
- `Papers.«arxiv-2311.04866».IsClosedPolynomial.C_mul_add` and
  `Papers.«arxiv-2311.04866».IsClosedPolynomial.sub_C`: invariance of closedness under affine
  transformations $p \mapsto a p + b$ ($a \neq 0$) and translations $p \mapsto p - c$ (used in
  Theorem 1, `main.tex:305-306, 369-371`).

## Source correspondence

- Theorem 1 (`\label{Th1}`, `main.tex:305-306, 369-371`): `IsClosedPolynomial.sub_C`,
  `IsClosedPolynomial.C_mul_add`.
- Corollary 4 (`\label{cor4}`, `main.tex:379-380`): `IsClosedPolynomial.of_irreducible`.
-/

@[expose] public section

namespace Papers.arxiv_2311_04866

open MvPolynomial
open scoped Polynomial

section RationalSubfield

variable {K : Type*} [Field K]

/-- The subfield $\mathbb{K}(p) \subseteq \mathbb{K}(x, y)$ generated over $\mathbb{K}$ by
$p \in \mathbb{K}[x, y]$. -/
noncomputable def ratAdjoin (p : MvPolynomial (Fin 2) K) :
    IntermediateField K (FractionRing (MvPolynomial (Fin 2) K)) :=
  IntermediateField.adjoin K
    ({algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) p} :
      Set (FractionRing (MvPolynomial (Fin 2) K)))

theorem ratAdjoin_def (p : MvPolynomial (Fin 2) K) :
    ratAdjoin p = IntermediateField.adjoin K
      ({algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) p} :
        Set (FractionRing (MvPolynomial (Fin 2) K))) := rfl

/-- Every polynomial in $\mathbb{K}[p]$ maps into $\mathbb{K}(p) \subseteq \mathbb{K}(x, y)$. -/
theorem algebraMap_mem_ratAdjoin_of_mem_adjoin {p a : MvPolynomial (Fin 2) K}
    (ha : a ∈ Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K))) :
    algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) a ∈
      ratAdjoin p := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.subset_adjoin K _ rfl
  | algebraMap c => exact (ratAdjoin p).algebraMap_mem c
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (ratAdjoin p).add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact (ratAdjoin p).mul_mem hx hy

/-- Any nonconstant bivariate polynomial over a field is transcendental over the base field. -/
theorem transcendental_of_not_mem_range_C {p : MvPolynomial (Fin 2) K}
    (hp : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K)) :
    Transcendental K p := by
  classical
  rw [Transcendental]
  rintro ⟨P, hP0, hPa⟩
  let p₀ : MvPolynomial (Fin 2) K := p - C (p.coeff 0)
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0
    apply hp
    refine ⟨p.coeff 0, ?_⟩
    exact (sub_eq_zero.mp h0).symm
  let Q : K[X] := P.comp (Polynomial.X + Polynomial.C (p.coeff 0))
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun R : K[X] ↦ R.comp (Polynomial.X - Polynomial.C (p.coeff 0))) h0
    have hX : (Polynomial.X + Polynomial.C (p.coeff 0)).comp
        (Polynomial.X - Polynomial.C (p.coeff 0)) = Polynomial.X := by
      simp [Polynomial.add_comp]
    dsimp only [Q] at hcomp
    rw [Polynomial.comp_assoc, hX, Polynomial.comp_X, Polynomial.zero_comp] at hcomp
    exact hP0 hcomp
  have hQa : Polynomial.aeval p₀ Q = 0 := by
    dsimp only [Q]
    rw [Polynomial.aeval_comp]
    have hev : Polynomial.aeval p₀ (Polynomial.X + Polynomial.C (p.coeff 0)) = p := by
      simp [p₀]
    rw [hev, hPa]
  have hex : ∃ n, ∃ R : K[X], R ≠ 0 ∧ Polynomial.aeval p₀ R = 0 ∧ R.natDegree = n :=
    ⟨Q.natDegree, Q, hQ0, hQa, rfl⟩
  obtain ⟨R, hR0, hRa, hRdeg⟩ := Nat.find_spec hex
  have hR_coeff0 : R.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨R₁, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hR₁0 : R₁ ≠ 0 := right_ne_zero_of_mul hR0
    have hR₁a : Polynomial.aeval p₀ R₁ = 0 := by
      rw [map_mul, Polynomial.aeval_X] at hRa
      exact (mul_eq_zero.mp hRa).resolve_left hp₀_ne
    have hlt : R₁.natDegree < (Polynomial.X * R₁).natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hR₁0, Polynomial.natDegree_X]
      omega
    exact Nat.find_min hex (hRdeg ▸ hlt) ⟨R₁, hR₁0, hR₁a, rfl⟩
  have hconst := congrArg (fun f : MvPolynomial (Fin 2) K ↦ f.coeff 0) hRa
  have hp₀_c0 : p₀.coeff 0 = 0 := by simp [p₀]
  have hpow_c0 : ∀ k : ℕ, 1 ≤ k → (p₀ ^ k).coeff 0 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_succ, MvPolynomial.coeff_mul]
    simp [hp₀_c0]
  have hsum_c0 : (Polynomial.aeval p₀ R).coeff 0 = R.coeff 0 := by
    rw [Polynomial.aeval_eq_sum_range, coeff_sum]
    rw [Finset.sum_eq_single 0]
    · simp [Algebra.smul_def]
    · intro k _ hk0
      simp [Algebra.smul_def, coeff_C_mul, hpow_c0 k (Nat.one_le_iff_ne_zero.mpr hk0)]
    · intro h0
      simp at h0
  rw [hsum_c0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hconst
  exact hR_coeff0 hconst

end RationalSubfield

section PolynomialGenerator

private noncomputable def evalVar1 {K : Type*} [CommRing K] (y₀ : K) :
    MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C y₀]

private lemma evalVar1_X_zero {K : Type*} [CommRing K] (y₀ : K) :
    evalVar1 y₀ (X (0 : Fin 2)) = Polynomial.X := by
  simp [evalVar1]

private lemma evalVar1_X_one {K : Type*} [CommRing K] (y₀ : K) :
    evalVar1 y₀ (X (1 : Fin 2)) = Polynomial.C y₀ := by
  simp [evalVar1]

private noncomputable def finOneAlgEquivPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X))
    (Polynomial.aeval (X (0 : Fin 1)))
    (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)

private lemma exists_evalVar1_pos_natDegree {K : Type*} [Field K] [IsAlgClosed K]
    {p v : MvPolynomial (Fin 2) K} (hp : p ∉ Algebra.adjoin K ({X (1 : Fin 2)} : Set _))
    (hv : v ≠ 0) :
    ∃ y₀ : K, 0 < (evalVar1 y₀ p).natDegree ∧ evalVar1 y₀ v ≠ 0 := by
  classical
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    MvPolynomial.finSuccEquiv K 1
  let e1 : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] := finOneAlgEquivPoly K
  have he_eval : ∀ (y₀ : K) (q : MvPolynomial (Fin 2) K),
      evalVar1 y₀ q = ((e q).map e1.toRingHom).map (Polynomial.evalRingHom y₀) := by
    intro y₀ q
    let phi : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
      (Polynomial.mapAlgHom (Polynomial.aeval y₀)).comp
        ((Polynomial.mapAlgHom e1.toAlgHom).comp e.toAlgHom)
    have hphi : evalVar1 y₀ = phi := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i
      · simp [phi, e, evalVar1_X_zero, MvPolynomial.finSuccEquiv_X_zero]
      · have h1 : (MvPolynomial.finSuccEquiv K 1) (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
          MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
        simp [phi, e, e1, evalVar1_X_one, h1, finOneAlgEquivPoly]
    exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] K[X] ↦ f q) hphi
  have hp_deg : 0 < (e p).natDegree := by
    by_contra h0
    have hdeg0 : (e p).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    apply hp
    have hp_eq : p = e.symm (Polynomial.C ((e p).coeff 0)) := by
      rw [← hC, AlgEquiv.symm_apply_apply]
    rw [hp_eq]
    have hmem : ∀ r : MvPolynomial (Fin 1) K,
        e.symm (Polynomial.C r) ∈ Algebra.adjoin K ({X (1 : Fin 2)} : Set _) := by
      intro r
      induction r using MvPolynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => simp [map_add, add_mem ih₁ ih₂]
      | monomial m c =>
        have hm1 : m = Finsupp.single 0 (m 0) :=
          Finsupp.ext fun a ↦ by fin_cases a; simp
        have hm_prod : monomial (Finsupp.single 0 (m 0)) c = C c * X (0 : Fin 1) ^ m 0 := by
          rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
        rw [hm1, hm_prod, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow]
        have hC0 : e.symm (Polynomial.C (C c)) = C c := by
          apply e.injective; simp [e, finSuccEquiv_apply]
        have hX0 : e.symm (Polynomial.C (X (0 : Fin 1))) = X (1 : Fin 2) := by
          apply e.injective
          rw [AlgEquiv.apply_symm_apply, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
            MvPolynomial.finSuccEquiv_X_succ]
        rw [hC0, hX0]
        exact mul_mem (Subalgebra.algebraMap_mem _ c)
          (pow_mem (Algebra.subset_adjoin rfl) _)
    exact hmem _
  have hv_ne : e v ≠ 0 := fun h ↦ hv (e.injective (h.trans (map_zero e).symm))
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hv_ne
  let lc_p : K[X] := e1 ((e p).leadingCoeff)
  let c_v : K[X] := e1 ((e v).coeff j₀)
  have hlc_p0 : lc_p ≠ 0 := by
    intro h
    exact (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hp_deg))
      (e1.injective (h.trans (map_zero e1).symm))
  have hc_v0 : c_v ≠ 0 := by
    intro h
    exact (Polynomial.mem_support_iff.mp hj₀) (e1.injective (h.trans (map_zero e1).symm))
  let bad : Finset K := (lc_p * c_v).roots.toFinset
  have hinf : Infinite K := Infinite.of_not_fintype fun hfin ↦ by
    have hcard : 0 < @Fintype.card K hfin := (@Fintype.card_pos_iff K hfin).mpr ⟨0⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
      (∏ x : K, (Polynomial.X - Polynomial.C x) + 1)
      (by
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · rw [Polynomial.degree_prod]
          simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          exact Nat.cast_ne_zero.mpr hcard.ne'
        · rw [Polynomial.degree_one, Polynomial.degree_prod]
          simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          exact WithBot.coe_pos.mpr hcard)
    have hprod0 : ∏ x : K, (r - x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
    simp [Polynomial.eval_add, Polynomial.eval_prod, hprod0] at hr
  obtain ⟨y₀, hy₀⟩ := Infinite.exists_notMem_finset bad
  have hprod_eval : (lc_p * c_v).eval y₀ ≠ 0 := by
    intro h0
    apply hy₀
    dsimp only [bad]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hlc_p0 hc_v0)]
    exact h0
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hprod_eval
  refine ⟨y₀, ?_, ?_⟩
  · rw [he_eval]
    have hlc_eval : (((e p).map e1.toRingHom).map (Polynomial.evalRingHom y₀)).coeff
        (e p).natDegree = lc_p.eval y₀ := by
      simp only [lc_p, Polynomial.leadingCoeff, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      rfl
    have hge : (e p).natDegree ≤
        (((e p).map e1.toRingHom).map (Polynomial.evalRingHom y₀)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hlc_eval ▸ hprod_eval.1)
    exact lt_of_lt_of_le hp_deg hge
  · rw [he_eval]
    intro h0
    have hc : c_v.eval y₀ = 0 := by
      have h1 := congrArg (fun R : K[X] ↦ R.coeff j₀) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        Polynomial.coeff_zero] at h1
      exact h1
    exact hprod_eval.2 hc

private lemma mem_adjoin_of_fractionRing_subalgebra {K A locV R : Type*}
    [Field K] [CommRing A] [Algebra K A] [CommRing locV] [Algebra K locV] [Algebra A locV]
    [Field R] [Algebra K R] [Algebra A R]
    {v : A} (hv0 : v ≠ 0)
    (liftLoc : locV →ₐ[K] RatFunc K) (toR : locV →ₐ[K] R)
    (htoR_inj : Function.Injective toR)
    (htoR_A : ∀ q : A, toR (algebraMap A locV q) = algebraMap A R q)
    (evalA : A →ₐ[K] K[X])
    (hlift_A : ∀ q : A, liftLoc (algebraMap A locV q) = algebraMap K[X] (RatFunc K) (evalA q))
    (B : Subalgebra K locV) [IsDomain B]
    (hB_inj : Function.Injective (liftLoc.comp B.val))
    (ι : FractionRing B →ₐ[K] RatFunc K) (hι_inj : Function.Injective ι)
    (hι_alg : ∀ b : B, ι (algebraMap B (FractionRing B) b) = liftLoc b.1)
    (toR_frac : FractionRing B →ₐ[K] R)
    (htoR_frac_alg : ∀ b : B, toR_frac (algebraMap B (FractionRing B) b) = toR b.1)
    (w_bar : K[X]) (w_frac : FractionRing B)
    (hw_frac_eq : ι w_frac = algebraMap K[X] (RatFunc K) w_bar)
    (hw_bar_spec : ∀ q : K[X],
      algebraMap K[X] (RatFunc K) q ∈ ι.fieldRange ↔ q ∈ Algebra.adjoin K ({w_bar} : Set K[X]))
    (q : A) (hq : algebraMap A R q ∈ toR_frac.fieldRange) :
    ∃ Q : K[X], algebraMap A R q = Polynomial.aeval (toR_frac w_frac) Q := by
  classical
  have _ := hv0
  obtain ⟨z_frac, hz_eq⟩ := hq
  obtain ⟨⟨n_b, d_b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) z_frac
  let dB : B := d_b.1
  have hd_b0 : dB.1 ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero d_b.2 (Subtype.ext h)
  have hmul_R : algebraMap A R q * toR dB.1 = toR n_b.1 := by
    have hmk : IsLocalization.mk' (FractionRing B) n_b d_b *
        algebraMap B (FractionRing B) dB = algebraMap B (FractionRing B) n_b :=
      IsLocalization.mk'_spec (FractionRing B) n_b d_b
    have h1 := congrArg toR_frac hmk
    change toR_frac (IsLocalization.mk' (FractionRing B) n_b d_b) = algebraMap A R q at hz_eq
    rw [map_mul, htoR_frac_alg n_b, htoR_frac_alg dB, hz_eq] at h1
    exact h1
  have hmul_loc : algebraMap A locV q * dB.1 = n_b.1 := by
    apply htoR_inj
    rw [map_mul, htoR_A q]
    exact hmul_R
  have hlift_db : liftLoc dB.1 ≠ 0 :=
    fun h ↦ hd_b0 (congrArg Subtype.val
      ((injective_iff_map_eq_zero (liftLoc.comp B.val)).mp hB_inj dB h))
  have hι_mk : ι (IsLocalization.mk' (FractionRing B) n_b d_b) =
      algebraMap K[X] (RatFunc K) (evalA q) := by
    apply mul_right_cancel₀ hlift_db
    have hmk : IsLocalization.mk' (FractionRing B) n_b d_b *
        algebraMap B (FractionRing B) dB = algebraMap B (FractionRing B) n_b :=
      IsLocalization.mk'_spec (FractionRing B) n_b d_b
    have h1 := congrArg ι hmk
    rw [map_mul, hι_alg n_b, hι_alg dB] at h1
    rw [h1, ← hmul_loc, map_mul, hlift_A q]
  have hmem_K₀ : algebraMap K[X] (RatFunc K) (evalA q) ∈ ι.fieldRange := by
    rw [← hι_mk]
    exact ⟨IsLocalization.mk' (FractionRing B) n_b d_b, rfl⟩
  have hmem_adj : evalA q ∈ Algebra.adjoin K ({w_bar} : Set K[X]) :=
    (hw_bar_spec (evalA q)).mp hmem_K₀
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_adj
  obtain ⟨Q', hQ'⟩ := hmem_adj
  change Polynomial.aeval w_bar Q' = evalA q at hQ'
  refine ⟨Q', ?_⟩
  rw [← hz_eq]
  have hz_w : IsLocalization.mk' (FractionRing B) n_b d_b = Polynomial.aeval w_frac Q' := by
    apply hι_inj
    have h1 : (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (Polynomial.aeval w_bar Q') =
        Polynomial.aeval (ι w_frac) Q' := by
      rw [hw_frac_eq]
      exact (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom K K[X] (RatFunc K)) w_bar Q').symm
    rw [hι_mk]
    change (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (evalA q) = ι (Polynomial.aeval w_frac Q')
    rw [← hQ', h1, Polynomial.aeval_algHom_apply ι w_frac Q']
  exact (congrArg toR_frac hz_w).trans (Polynomial.aeval_algHom_apply toR_frac w_frac Q').symm

private lemma isUnit_den_of_poly_aeval_eq {K A R : Type*}
    [Field K] [CommRing A] [UniqueFactorizationMonoid A] [Algebra K A]
    [Field R] [Algebra K R] [Algebra A R] [IsScalarTower K A R] [IsFractionRing A R]
    {p u₀ v₀ : A} (hv₀0 : v₀ ≠ 0)
    (hrel_uv : ∀ π : A, Irreducible π → ¬ (π ∣ u₀ ∧ π ∣ v₀))
    {P_p : K[X]} (hP_p_deg : 0 < P_p.natDegree)
    (hP_p : algebraMap A R p = Polynomial.aeval (algebraMap A R u₀ / algebraMap A R v₀) P_p) :
    IsUnit v₀ := by
  by_contra hv₀_nu
  obtain ⟨π, hπ, hπv⟩ := WfDvdMonoid.exists_irreducible_factor hv₀_nu hv₀0
  let m := P_p.natDegree
  have hclear : p * v₀ ^ m =
      ∑ i ∈ Finset.range (m + 1), algebraMap K A (P_p.coeff i) * u₀ ^ i * v₀ ^ (m - i) := by
    apply IsFractionRing.injective A R
    have hv₀R : algebraMap A R v₀ ≠ 0 :=
      fun h ↦ hv₀0 (IsFractionRing.injective A R (h.trans (map_zero _).symm))
    rw [map_mul, map_pow, hP_p, Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, div_pow, map_mul, map_mul, map_pow, map_pow,
      ← IsScalarTower.algebraMap_apply K A R]
    have hvpow : algebraMap A R v₀ ^ m =
        algebraMap A R v₀ ^ i * algebraMap A R v₀ ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hvpow]
    calc (algebraMap K R (P_p.coeff i)) *
          ((algebraMap A R u₀) ^ i / (algebraMap A R v₀) ^ i) *
          ((algebraMap A R v₀) ^ i * (algebraMap A R v₀) ^ (m - i))
        = (algebraMap K R (P_p.coeff i)) *
            (((algebraMap A R u₀) ^ i / (algebraMap A R v₀) ^ i) * (algebraMap A R v₀) ^ i) *
            (algebraMap A R v₀) ^ (m - i) := by ring
      _ = (algebraMap K R (P_p.coeff i)) * (algebraMap A R u₀) ^ i *
            (algebraMap A R v₀) ^ (m - i) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero i hv₀R)]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hclear
  have hπ_lhs : π ∣ p * v₀ ^ m := dvd_mul_of_dvd_right (dvd_pow hπv (Nat.ne_of_gt hP_p_deg)) _
  have hπ_sum : π ∣ ∑ i ∈ Finset.range m,
      algebraMap K A (P_p.coeff i) * u₀ ^ i * v₀ ^ (m - i) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hilt : i < m := Finset.mem_range.mp hi
    have hsub_pos : 0 < m - i := Nat.sub_pos_of_lt hilt
    exact dvd_mul_of_dvd_right (dvd_pow hπv (Nat.ne_of_gt hsub_pos)) _
  have hπ_lead : π ∣ algebraMap K A (P_p.coeff m) * u₀ ^ m := by
    have h1 := dvd_sub (hclear ▸ hπ_lhs) hπ_sum
    simpa using h1
  have hlc_unit : IsUnit (algebraMap K A (P_p.coeff m)) :=
    IsUnit.map (algebraMap K A) (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt hP_p_deg)))
  have hπ_um : π ∣ u₀ ^ m := hlc_unit.dvd_mul_left.mp hπ_lead
  exact hrel_uv π hπ ⟨hπ.prime.dvd_of_dvd_pow hπ_um, hπv⟩

private lemma fieldRange_eq_adjoin_of_top_eq_adjoin {K F R : Type*}
    [Field K] [Field F] [Algebra K F] [Field R] [Algebra K R]
    (f : F →ₐ[K] R) (w : F)
    (hF : (⊤ : IntermediateField K F) = IntermediateField.adjoin K ({w} : Set F)) :
    f.fieldRange = IntermediateField.adjoin K ({f w} : Set R) := by
  apply le_antisymm
  · rintro _ ⟨z_frac, rfl⟩
    have hz_mem : z_frac ∈ IntermediateField.adjoin K ({w} : Set F) := by
      rw [← hF]; trivial
    rw [IntermediateField.mem_adjoin_simple_iff] at hz_mem
    obtain ⟨N, D, hdiv⟩ := hz_mem
    rw [IntermediateField.mem_adjoin_simple_iff]
    refine ⟨N, D, ?_⟩
    have h1 := congrArg f hdiv
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h1
    exact h1
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨w, rfl⟩

private lemma top_eq_adjoin_of_fieldRange_eq_adjoin {K F E : Type*}
    [Field K] [Field F] [Algebra K F] [Field E] [Algebra K E]
    (ι : F →ₐ[K] E) (hι_inj : Function.Injective ι) (w_frac : F) (w_bar : E)
    (hw_frac_eq : ι w_frac = w_bar)
    (hK₀_eq : ι.fieldRange = IntermediateField.adjoin K ({w_bar} : Set E)) :
    (⊤ : IntermediateField K F) = IntermediateField.adjoin K ({w_frac} : Set F) := by
  apply le_antisymm
  · intro z_frac _
    have hιz : ι z_frac ∈ ι.fieldRange := ⟨z_frac, rfl⟩
    rw [hK₀_eq, ← hw_frac_eq, IntermediateField.mem_adjoin_simple_iff] at hιz
    obtain ⟨N, D, hdiv⟩ := hιz
    have hz_eq : z_frac = Polynomial.aeval w_frac N / Polynomial.aeval w_frac D := by
      apply hι_inj
      rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
      exact hdiv
    rw [IntermediateField.mem_adjoin_simple_iff]
    exact ⟨N, D, hz_eq⟩
  · exact le_top

private lemma exists_poly_generator_of_fieldRange_eq_adjoin {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K}
    (hp_notC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {φ w₀ : FractionRing (MvPolynomial (Fin 2) K)}
    (hp_w₀ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) p ∈
      IntermediateField.adjoin K ({w₀} : Set (FractionRing (MvPolynomial (Fin 2) K))))
    (hφ_w₀ : φ ∈ IntermediateField.adjoin K ({w₀} : Set (FractionRing (MvPolynomial (Fin 2) K))))
    (hq_poly_w₀ : ∀ q : MvPolynomial (Fin 2) K,
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) q ∈
        IntermediateField.adjoin K ({w₀} : Set (FractionRing (MvPolynomial (Fin 2) K))) →
      ∃ Q : K[X],
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) q =
          Polynomial.aeval w₀ Q) :
    ∃ w : MvPolynomial (Fin 2) K,
      p ∈ Algebra.adjoin K ({w} : Set (MvPolynomial (Fin 2) K)) ∧
      φ ∈ ratAdjoin w ∧
      ∀ q : MvPolynomial (Fin 2) K,
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) q ∈
          ratAdjoin w → q ∈ Algebra.adjoin K ({w} : Set (MvPolynomial (Fin 2) K)) := by
  classical
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  let a_num : A := IsFractionRing.num A w₀
  let b_den : A := (IsFractionRing.den A w₀ : A)
  have hb0 : b_den ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den A w₀).2
  have hw₀_ab : w₀ = algebraMap A R a_num / algebraMap A R b_den :=
    (IsFractionRing.mk'_num_den' A w₀).symm
  have : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  let g_ufd : A := gcd a_num b_den
  have hg0 : g_ufd ≠ 0 := fun h ↦ hb0 (by
    have hdvd := gcd_dvd_right a_num b_den
    rw [show gcd a_num b_den = 0 from h, zero_dvd_iff] at hdvd
    exact hdvd)
  have hgu_dvd : g_ufd ∣ a_num := gcd_dvd_left a_num b_den
  have hgv_dvd : g_ufd ∣ b_den := gcd_dvd_right a_num b_den
  let u₀ : A := Classical.choose hgu_dvd
  let v₀ : A := Classical.choose hgv_dvd
  have ha_eq : a_num = g_ufd * u₀ := Classical.choose_spec hgu_dvd
  have hb_eq : b_den = g_ufd * v₀ := Classical.choose_spec hgv_dvd
  have hv₀0 : v₀ ≠ 0 := fun h ↦ hb0 (by rw [hb_eq, h, mul_zero])
  have hgR : algebraMap A R g_ufd ≠ 0 :=
    fun h ↦ hg0 (IsFractionRing.injective A R (h.trans (map_zero _).symm))
  have hw₀_uv : w₀ = algebraMap A R u₀ / algebraMap A R v₀ := by
    rw [hw₀_ab, ha_eq, hb_eq, map_mul, map_mul, mul_div_mul_left _ _ hgR]
  have hrel_uv : ∀ π : A, Irreducible π → ¬ (π ∣ u₀ ∧ π ∣ v₀) := by
    rintro π hπ ⟨hπu, hπv⟩
    have hπ_gcd : π ∣ gcd u₀ v₀ := dvd_gcd hπu hπv
    have hg_assoc : Associated (g_ufd * gcd u₀ v₀) g_ufd := by
      have h1 := gcd_mul_left' g_ufd u₀ v₀
      rw [← ha_eq, ← hb_eq] at h1
      exact h1.symm
    obtain ⟨unit_g, hunit_g⟩ := hg_assoc
    have hgcd_unit : IsUnit (gcd u₀ v₀) := by
      have heq1 : gcd u₀ v₀ * (unit_g : A) = 1 := by
        apply mul_left_cancel₀ hg0
        calc g_ufd * (gcd u₀ v₀ * (unit_g : A))
            = (g_ufd * gcd u₀ v₀) * (unit_g : A) := by ring
          _ = g_ufd * 1 := by rw [hunit_g, mul_one]
      exact isUnit_iff_exists_inv.mpr ⟨(unit_g : A), heq1⟩
    exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_gcd hgcd_unit)
  obtain ⟨P_p, hP_p⟩ := hq_poly_w₀ p hp_w₀
  have hP_p_deg : 0 < P_p.natDegree := by
    by_contra h0
    obtain ⟨cP, hcP⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    rw [← hcP, Polynomial.aeval_C] at hP_p
    have hpC : p = C cP :=
      IsFractionRing.injective A R (hP_p.trans (IsScalarTower.algebraMap_apply K A R cP).symm)
    exact hp_notC ⟨cP, hpC.symm⟩
  have hv₀_unit : IsUnit v₀ :=
    isUnit_den_of_poly_aeval_eq hv₀0 hrel_uv hP_p_deg (hw₀_uv ▸ hP_p)
  obtain ⟨uv₀, huv₀⟩ := hv₀_unit
  let w : A := u₀ * (uv₀⁻¹ : Aˣ)
  have hw_eq : algebraMap A R w = w₀ := by
    rw [hw₀_uv, ← huv₀]
    have hinv : algebraMap A R ((uv₀⁻¹ : Aˣ) : A) = (algebraMap A R (uv₀ : A))⁻¹ := by
      apply mul_left_cancel₀ (a := algebraMap A R (uv₀ : A))
      · intro h
        exact uv₀.ne_zero (IsFractionRing.injective A R (h.trans (map_zero _).symm))
      · rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀
          (fun h ↦ uv₀.ne_zero (IsFractionRing.injective A R (h.trans (map_zero _).symm)))]
    rw [map_mul, hinv, div_eq_mul_inv]
  have hrat_w : ratAdjoin w = IntermediateField.adjoin K ({w₀} : Set R) := by
    rw [ratAdjoin_def, hw_eq]
  have hw_spec : ∀ q : A, algebraMap A R q ∈ ratAdjoin w → q ∈ Algebra.adjoin K ({w} : Set A) := by
    intro q hq
    rw [hrat_w] at hq
    obtain ⟨Q, hQ⟩ := hq_poly_w₀ q hq
    have hmap_aeval : (IsScalarTower.toAlgHom K A R) (Polynomial.aeval w Q) =
        Polynomial.aeval (algebraMap A R w) Q :=
      (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K A R) w Q).symm
    change (IsScalarTower.toAlgHom K A R) q = Polynomial.aeval w₀ Q at hQ
    rw [← hw_eq, ← hmap_aeval] at hQ
    have hq_eq : q = Polynomial.aeval w Q := IsFractionRing.injective A R hQ
    rw [hq_eq, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨Q, rfl⟩
  exact ⟨w, hw_spec p (hrat_w.symm ▸ hp_w₀), hrat_w.symm ▸ hφ_w₀, hw_spec⟩

private lemma injective_liftLoc_comp_adjoin {K locV R : Type*}
    [Field K] [CommRing locV] [Algebra K locV] [Field R] [Algebra K R]
    (liftLoc : locV →ₐ[K] RatFunc K) (toR : locV →ₐ[K] R) (htoR_inj : Function.Injective toR)
    (p_loc φ_loc : locV) (pR φ : R) (htoR_p : toR p_loc = pR) (htoR_φ : toR φ_loc = φ)
    (hpR_tr : Transcendental K pR)
    (hφ : IsAlgebraic (IntermediateField.adjoin K ({pR} : Set R)) φ)
    (p_bar : K[X]) (hp_bar_deg : 0 < p_bar.natDegree)
    (hlift_p : liftLoc p_loc = algebraMap K[X] (RatFunc K) p_bar) :
    Function.Injective (liftLoc.comp (Algebra.adjoin K ({p_loc, φ_loc} : Set locV)).val) := by
  classical
  let B := Algebra.adjoin K ({p_loc, φ_loc} : Set locV)
  let KpR := IntermediateField.adjoin K ({pR} : Set R)
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  rintro ⟨z, hz⟩ hz0
  by_contra hzne
  have htz_ne : toR z ≠ 0 := fun h ↦ hzne (Subtype.ext (htoR_inj (h.trans (map_zero toR).symm)))
  have htz_mem : toR z ∈ IntermediateField.adjoin K ({pR, φ} : Set R) := by
    have hsub : B ≤ (IntermediateField.adjoin K ({pR, φ} : Set R)).toSubalgebra.comap toR := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · rw [hx]
        change toR p_loc ∈ IntermediateField.adjoin K ({pR, φ} : Set R)
        rw [htoR_p]; exact IntermediateField.subset_adjoin K _ (Or.inl rfl)
      · rw [hx]
        change toR φ_loc ∈ IntermediateField.adjoin K ({pR, φ} : Set R)
        rw [htoR_φ]; exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
    exact hsub hz
  have htz_mem_adj : toR z ∈ IntermediateField.adjoin KpR ({φ} : Set R) := by
    have hle : IntermediateField.adjoin K ({pR, φ} : Set R) ≤
        (IntermediateField.adjoin KpR ({φ} : Set R)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · rw [hx]
        exact IntermediateField.algebraMap_mem
          (IntermediateField.adjoin KpR ({φ} : Set R))
          (⟨pR, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩ : KpR)
      · rw [hx]
        exact IntermediateField.subset_adjoin KpR _ (Set.mem_singleton _)
    exact hle htz_mem
  have halg_field : Algebra.IsAlgebraic KpR
      (IntermediateField.adjoin KpR ({φ} : Set R)) :=
    IntermediateField.isAlgebraic_adjoin (by rintro x rfl; exact hφ.isIntegral)
  obtain ⟨Q, hQ0, hQa_sub⟩ := halg_field.isAlgebraic ⟨toR z, htz_mem_adj⟩
  have hQa : Polynomial.aeval (toR z) Q = 0 := by
    have h1 := congrArg (IntermediateField.adjoin KpR ({φ} : Set R)).val hQa_sub
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
    exact h1
  have hp_bar_tr : Transcendental K (algebraMap K[X] (RatFunc K) p_bar) := by
    rintro ⟨P, hP0, hPa⟩
    have hPa' : Polynomial.aeval p_bar P = 0 := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      rw [map_zero]
      have hhom : ∀ Q : K[X],
          algebraMap K[X] (RatFunc K) (Polynomial.aeval p_bar Q) =
            Polynomial.aeval (algebraMap K[X] (RatFunc K) p_bar) Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial n c =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow]
          rw [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
      exact (hhom P).trans hPa
    have hcomp : P.comp p_bar = 0 := by
      rw [Polynomial.comp_eq_sum_left, ← Polynomial.eval₂_eq_sum]
      exact hPa'
    rcases Polynomial.comp_eq_zero_iff.mp hcomp with hP0' | ⟨_, hC_eq⟩
    · exact hP0 hP0'
    · have hdeg0 := congrArg Polynomial.natDegree hC_eq
      rw [Polynomial.natDegree_C] at hdeg0
      omega
  let psi : K[X] →ₐ[K] B := Polynomial.aeval ⟨p_loc, Algebra.subset_adjoin (Or.inl rfl)⟩
  have hpsi_val : ∀ P : K[X], toR (psi P).1 = Polynomial.aeval pR P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [map_add, Subalgebra.coe_add, ih₁, ih₂]
    | monomial n c =>
      simp [psi, Polynomial.aeval_monomial, htoR_p]
  have hlift_psi : ∀ P : K[X], liftLoc (psi P).1 =
      Polynomial.aeval (algebraMap K[X] (RatFunc K) p_bar) P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [map_add, Subalgebra.coe_add, ih₁, ih₂]
    | monomial n c =>
      simp [psi, Polynomial.aeval_monomial, hlift_p]
  have hex_poly : ∃ (P₀ : K[X]) (rest : B),
      P₀ ≠ 0 ∧ (⟨z, hz⟩ : B) * rest = psi P₀ := by
    have hrat_div : ∀ x : KpR, ∃ N D : K[X], D ≠ 0 ∧
        (x : R) * Polynomial.aeval pR D = Polynomial.aeval pR N := by
      intro x
      have hx : x.1 ∈ IntermediateField.adjoin K ({pR} : Set R) := x.2
      rw [IntermediateField.mem_adjoin_simple_iff] at hx
      obtain ⟨N, D, hdiv⟩ := hx
      change (x : R) = Polynomial.aeval pR N / Polynomial.aeval pR D at hdiv
      by_cases hD0 : D = 0
      · rw [hD0, map_zero, div_zero] at hdiv
        exact ⟨0, 1, one_ne_zero, by simp [hdiv]⟩
      · refine ⟨N, D, hD0, ?_⟩
        have hD_ne : Polynomial.aeval pR D ≠ 0 :=
          fun h ↦ hpR_tr ⟨D, hD0, h⟩
        rw [hdiv, div_mul_cancel₀ _ hD_ne]
    choose N D hD0 hND using fun i : Fin (Q.natDegree + 1) ↦ hrat_div (Q.coeff i)
    let Dprod : K[X] := ∏ i : Fin (Q.natDegree + 1), D i
    have hDprod0 : Dprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD0 i
    let Q' : K[X][X] := ∑ i : Fin (Q.natDegree + 1),
      Polynomial.monomial (i : ℕ) (N i * ∏ j ∈ Finset.univ.erase i, D j)
    have hQ'0 : Q' ≠ 0 := by
      intro h0
      apply hQ0
      ext m
      by_cases hm : m < Q.natDegree + 1
      · have hcm := congrArg (Polynomial.lcoeff K[X] m) h0
        dsimp only [Q'] at hcm
        rw [map_sum, map_zero] at hcm
        change ∑ i : Fin (Q.natDegree + 1),
          (Polynomial.monomial (i : ℕ) (N i * ∏ j ∈ Finset.univ.erase i, D j)).coeff m = 0 at hcm
        rw [Finset.sum_eq_single ⟨m, hm⟩] at hcm
        · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, mul_eq_zero,
            Finset.prod_eq_zero_iff] at hcm
          rcases hcm with hNm | ⟨j, hj_mem, hDj⟩
          · have hxm := hND ⟨m, hm⟩
            rw [hNm, map_zero, mul_eq_zero] at hxm
            rcases hxm with hzm | hDm
            · exact hzm
            · exact absurd hDm (fun h ↦ hpR_tr ⟨D ⟨m, hm⟩, hD0 ⟨m, hm⟩, h⟩)
          · exact absurd hDj (hD0 j)
        · intro b _ hbm
          have hne : (b : ℕ) ≠ m := fun h ↦ hbm (Fin.ext h)
          simp [Polynomial.coeff_monomial, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · exact congrArg Subtype.val (Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hm))
    have hQ'a : Polynomial.aeval (toR z) (Q'.map (Polynomial.aeval pR).toRingHom) = 0 := by
      have h1 : Polynomial.aeval pR Dprod * Polynomial.aeval (toR z)
          (Q.map (algebraMap KpR R)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap, hQa, mul_zero]
      have h2 : Polynomial.aeval (toR z) (Q'.map (Polynomial.aeval pR).toRingHom) =
          Polynomial.aeval pR Dprod * Polynomial.aeval (toR z)
            (Q.map (algebraMap KpR R)) := by
        dsimp only [Q']
        simp only [Polynomial.map_sum, Polynomial.map_monomial, map_sum,
          Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
        rw [Polynomial.aeval_eq_sum_range (x := toR z),
          Polynomial.natDegree_map_eq_of_injective (algebraMap KpR R).injective,
          Finset.sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Polynomial.coeff_map, Algebra.smul_def]
        dsimp only [Dprod]
        change (Polynomial.aeval pR) (N i * ∏ j ∈ Finset.univ.erase i, D j) * toR z ^ (i : ℕ) =
          (Polynomial.aeval pR) (∏ j, D j) * ((Q.coeff (i : ℕ) : R) * toR z ^ (i : ℕ))
        rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i),
          map_mul, map_prod, ← mul_assoc, ← hND i]
        ring
      rw [h2, h1]
    have hex_min : ∃ d, ∃ R' : K[X][X], R' ≠ 0 ∧
        Polynomial.aeval (toR z) (R'.map (Polynomial.aeval pR).toRingHom) = 0 ∧
          R'.natDegree = d :=
      ⟨Q'.natDegree, Q', hQ'0, hQ'a, rfl⟩
    obtain ⟨R', hR'0, hR'a, hR'deg⟩ := Nat.find_spec hex_min
    have hR'c0 : R'.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨R₁, hR₁⟩ := Polynomial.X_dvd_iff.mpr hc0
      rw [hR₁] at hR'0 hR'a hR'deg
      have hR₁0 : R₁ ≠ 0 := right_ne_zero_of_mul hR'0
      have hR₁a : Polynomial.aeval (toR z) (R₁.map (Polynomial.aeval pR).toRingHom) = 0 := by
        rw [Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X] at hR'a
        exact (mul_eq_zero.mp hR'a).resolve_left htz_ne
      have hlt : R₁.natDegree < (Polynomial.X * R₁).natDegree := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hR₁0, Polynomial.natDegree_X]; omega
      exact Nat.find_min hex_min (hR'deg ▸ hlt) ⟨R₁, hR₁0, hR₁a, rfl⟩
    let degR' : ℕ := R'.natDegree
    let rest : B := -∑ i ∈ Finset.range degR',
      psi (R'.coeff (i + 1)) * (⟨z, hz⟩ : B) ^ i
    refine ⟨R'.coeff 0, rest, hR'c0, ?_⟩
    apply Subtype.ext
    apply htoR_inj
    have hmul_val : toR ((⟨z, hz⟩ : B) * rest).1 = toR z * toR rest.1 := map_mul toR z rest.1
    rw [hmul_val, hpsi_val]
    have hsum_R' : Polynomial.aeval (toR z) (R'.map (Polynomial.aeval pR).toRingHom) =
        Polynomial.aeval pR (R'.coeff 0) +
          toR z * ∑ i ∈ Finset.range degR',
            Polynomial.aeval pR (R'.coeff (i + 1)) * toR z ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
        ((injective_iff_map_eq_zero _).mpr fun P hP ↦ by
          by_contra hP0
          exact hpR_tr ⟨P, hP0, hP⟩)]
      change ∑ i ∈ Finset.range (degR' + 1),
        ((R'.map (Polynomial.aeval pR).toRingHom).coeff i) * toR z ^ i = _
      rw [Finset.sum_range_succ']
      simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        pow_zero, mul_one]
      rw [add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsum_R'] at hR'a
    dsimp only [rest]
    have hrest_coe : (-∑ i ∈ Finset.range degR',
        psi (R'.coeff (i + 1)) * (⟨z, hz⟩ : B) ^ i).1 =
        -∑ i ∈ Finset.range degR', (psi (R'.coeff (i + 1))).1 * z ^ i := by
      change -(Subalgebra.val B (∑ i ∈ Finset.range degR',
        psi (R'.coeff (i + 1)) * (⟨z, hz⟩ : B) ^ i)) = _
      rw [map_sum]
      rfl
    rw [hrest_coe, map_neg, map_sum]
    simp only [map_mul, map_pow, hpsi_val]
    linear_combination -hR'a
  obtain ⟨P₀, rest, hP₀0, hmul_z⟩ := hex_poly
  have hlift_mul := congrArg (fun b : B ↦ liftLoc b.1) hmul_z
  rw [Subalgebra.coe_mul, map_mul, hlift_psi] at hlift_mul
  have hmul0 : (liftLoc.comp B.val) ⟨z, hz⟩ * liftLoc rest.1 =
      Polynomial.aeval (algebraMap K[X] (RatFunc K) p_bar) P₀ := hlift_mul
  rw [hz0, zero_mul] at hmul0
  exact hp_bar_tr ⟨P₀, hP₀0, hmul0.symm⟩

private lemma exists_poly_generator_with_x0_pos {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} (hp : p ∉ Algebra.adjoin K ({X (1 : Fin 2)} : Set _))
    {φ : FractionRing (MvPolynomial (Fin 2) K)} (hφ : IsAlgebraic (ratAdjoin p) φ) :
    ∃ w : MvPolynomial (Fin 2) K,
      p ∈ Algebra.adjoin K ({w} : Set (MvPolynomial (Fin 2) K)) ∧
      φ ∈ ratAdjoin w ∧
      ∀ q : MvPolynomial (Fin 2) K,
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) q ∈
          ratAdjoin w → q ∈ Algebra.adjoin K ({w} : Set (MvPolynomial (Fin 2) K)) := by
  classical
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  let pR : R := algebraMap A R p
  have hp_notC : p ∉ Set.range (C : K → A) := by
    rintro ⟨c, rfl⟩
    exact hp (Subalgebra.algebraMap_mem _ c)
  have hp_tr : Transcendental K p := transcendental_of_not_mem_range_C hp_notC
  have hpR_tr : Transcendental K pR := by
    rintro ⟨P, hP0, hPa⟩
    apply hp_tr
    refine ⟨P, hP0, IsFractionRing.injective A R ?_⟩
    rw [map_zero]
    have hhom : ∀ Q : K[X], algebraMap A R (Polynomial.aeval p Q) = Polynomial.aeval pR Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow]
        rw [← IsScalarTower.algebraMap_apply K A R]
    exact (hhom P).trans hPa
  let u : A := IsFractionRing.num A φ
  let v : A := (IsFractionRing.den A φ : A)
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den A φ).2
  have hφ_eq : φ = algebraMap A R u / algebraMap A R v :=
    (IsFractionRing.mk'_num_den' A φ).symm
  obtain ⟨y₀, hp_y₀_deg, hv_y₀_ne⟩ := exists_evalVar1_pos_natDegree hp hv0
  let ev : A →ₐ[K] RatFunc K := (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp (evalVar1 y₀)
  have hev_v : IsUnit (ev v) := by
    refine IsUnit.mk0 _ ?_
    change algebraMap K[X] (RatFunc K) (evalVar1 y₀ v) ≠ 0
    exact fun h ↦ hv_y₀_ne (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))
  let locV := Localization.Away v
  let liftLocRing : locV →+* RatFunc K :=
    IsLocalization.Away.lift v (g := ev.toRingHom) hev_v
  let liftLoc : locV →ₐ[K] RatFunc K :=
    { liftLocRing with
      commutes' := fun c ↦ by
        change liftLocRing (algebraMap A locV (algebraMap K A c)) = algebraMap K (RatFunc K) c
        rw [IsLocalization.Away.lift_eq v hev_v (algebraMap K A c)]
        exact ev.commutes c }
  have hvR_unit : IsUnit (algebraMap A R v) :=
    IsUnit.mk0 (algebraMap A R v)
      (fun h ↦ hv0 (IsFractionRing.injective A R (h.trans (map_zero _).symm)))
  let toRRing : locV →+* R :=
    IsLocalization.Away.lift v (g := algebraMap A R) hvR_unit
  let toR : locV →ₐ[K] R :=
    { toRRing with
      commutes' := fun c ↦ by
        change toRRing (algebraMap A locV (algebraMap K A c)) = algebraMap K R c
        rw [IsLocalization.Away.lift_eq v hvR_unit (algebraMap K A c)]
        exact (IsScalarTower.toAlgHom K A R).commutes c }
  have htoR_A : ∀ q : A, toR (algebraMap A locV q) = algebraMap A R q :=
    fun q ↦ IsLocalization.Away.lift_eq v hvR_unit q
  have htoR_inj : Function.Injective toR := by
    intro x y hxy
    obtain ⟨n₁, a₁, hx₁⟩ := IsLocalization.Away.surj v x
    obtain ⟨n₂, a₂, hy₂⟩ := IsLocalization.Away.surj v y
    have hxR : toR x * algebraMap A R v ^ n₁ = algebraMap A R a₁ := by
      have h := congrArg toR hx₁
      rwa [map_mul, map_pow, htoR_A, htoR_A] at h
    have hyR : toR y * algebraMap A R v ^ n₂ = algebraMap A R a₂ := by
      have h := congrArg toR hy₂
      rwa [map_mul, map_pow, htoR_A, htoR_A] at h
    have ha_eq : a₁ * v ^ n₂ = a₂ * v ^ n₁ := by
      apply IsFractionRing.injective A R
      simp only [map_mul, map_pow]
      calc algebraMap A R a₁ * algebraMap A R v ^ n₂
          = (toR x * algebraMap A R v ^ n₁) * algebraMap A R v ^ n₂ := by rw [hxR]
        _ = (toR y * algebraMap A R v ^ n₂) * algebraMap A R v ^ n₁ := by rw [hxy]; ring
        _ = algebraMap A R a₂ * algebraMap A R v ^ n₁ := by rw [hyR]
    have hu : IsUnit (algebraMap A locV (v ^ (n₁ + n₂))) :=
      IsLocalization.map_units locV (⟨v ^ (n₁ + n₂), ⟨n₁ + n₂, rfl⟩⟩ : Submonoid.powers v)
    apply hu.mul_right_cancel
    calc x * algebraMap A locV (v ^ (n₁ + n₂))
        = (x * algebraMap A locV v ^ n₁) * algebraMap A locV v ^ n₂ := by
          simp [pow_add, map_mul, mul_assoc]
      _ = algebraMap A locV (a₁ * v ^ n₂) := by rw [hx₁, ← map_pow, ← map_mul]
      _ = algebraMap A locV (a₂ * v ^ n₁) := by rw [ha_eq]
      _ = (y * algebraMap A locV v ^ n₂) * algebraMap A locV v ^ n₁ := by
          rw [hy₂, ← map_pow, ← map_mul]
      _ = y * algebraMap A locV (v ^ (n₁ + n₂)) := by
          simp [pow_add, map_mul]; ring
  let p_loc : locV := algebraMap A locV p
  let φ_loc : locV := IsLocalization.mk' locV u ⟨v, Submonoid.mem_powers v⟩
  have htoR_p : toR p_loc = pR := IsLocalization.Away.lift_eq v hvR_unit p
  have htoR_φ : toR φ_loc = φ := by
    have hvR : algebraMap A R v ≠ 0 :=
      fun h ↦ hv0 (IsFractionRing.injective A R (h.trans (map_zero _).symm))
    apply mul_right_cancel₀ hvR
    have hmk : φ_loc * algebraMap A locV v = algebraMap A locV u :=
      IsLocalization.mk'_spec locV u ⟨v, Submonoid.mem_powers v⟩
    have h1 := congrArg toR hmk
    rw [map_mul, htoR_A, htoR_A] at h1
    rw [h1, hφ_eq, div_mul_cancel₀ _ hvR]
  let B : Subalgebra K locV := Algebra.adjoin K ({p_loc, φ_loc} : Set locV)
  have hlift_p : liftLoc p_loc = algebraMap K[X] (RatFunc K) (evalVar1 y₀ p) :=
    IsLocalization.Away.lift_eq v hev_v p
  have hB_inj : Function.Injective (liftLoc.comp B.val) :=
    injective_liftLoc_comp_adjoin liftLoc toR htoR_inj p_loc φ_loc pR φ htoR_p htoR_φ
      hpR_tr hφ (evalVar1 y₀ p) hp_y₀_deg hlift_p
  have hlocV_dom : IsDomain locV :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hv0))
  have hB_dom : IsDomain B := by
    let _ : IsDomain locV := hlocV_dom
    infer_instance
  let ι : FractionRing B →ₐ[K] RatFunc K := by
    let _ : IsDomain B := hB_dom
    exact IsFractionRing.liftAlgHom (K := FractionRing B) (g := liftLoc.comp B.val) hB_inj
  have hι_alg : ∀ b : B, ι (algebraMap B (FractionRing B) b) = liftLoc b.1 :=
    fun b ↦ IsLocalization.lift_eq _ b
  let K₀ : IntermediateField K (RatFunc K) := ι.fieldRange
  have hp_K₀ : algebraMap K[X] (RatFunc K) (evalVar1 y₀ p) ∈ K₀ := by
    refine ⟨algebraMap B (FractionRing B) ⟨p_loc, Algebra.subset_adjoin (Or.inl rfl)⟩, ?_⟩
    exact (hι_alg _).trans hlift_p
  obtain ⟨w_bar, hw_bar_deg, hw_bar_mem, hw_bar_spec⟩ :=
    Polynomial.PlaneFibration.exists_poly_generator_of_intermediateField_ratFunc
      K₀ hp_y₀_deg hp_K₀
  obtain ⟨w_frac, hw_frac_eq⟩ := hw_bar_mem
  have hK₀_eq : K₀ = IntermediateField.adjoin K
      ({algebraMap K[X] (RatFunc K) w_bar} : Set (RatFunc K)) := by
    obtain ⟨w_poly, hK₀_poly⟩ := exists_poly_generator_ratFunc K₀ hp_y₀_deg hp_K₀
    have hw_poly_mem : algebraMap K[X] (RatFunc K) w_poly ∈ K₀ := by
      rw [hK₀_poly]
      exact IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
    have hw_in_wbar : w_poly ∈ Algebra.adjoin K ({w_bar} : Set K[X]) :=
      (hw_bar_spec w_poly).mp hw_poly_mem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw_in_wbar
    apply le_antisymm
    · rw [hK₀_poly, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      obtain ⟨Q', hQ'_eq⟩ := hw_in_wbar
      rw [← hQ'_eq]
      clear hK₀_poly hw_poly_mem hQ'_eq
      change (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (Polynomial.aeval w_bar Q') ∈
        IntermediateField.adjoin K ({algebraMap K[X] (RatFunc K) w_bar} : Set (RatFunc K))
      rw [← Polynomial.aeval_algHom_apply]
      induction Q' using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) n)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨w_frac, hw_frac_eq⟩
  let toR_frac : FractionRing B →ₐ[K] R := by
    let _ : IsDomain B := hB_dom
    exact IsFractionRing.liftAlgHom (K := FractionRing B) (g := toR.comp B.val)
      (fun x y hxy ↦ Subtype.ext (htoR_inj hxy))
  have htoR_frac_alg : ∀ b : B, toR_frac (algebraMap B (FractionRing B) b) = toR b.1 :=
    fun b ↦ IsLocalization.lift_eq _ b
  let w₀ : R := toR_frac w_frac
  have hι_inj : Function.Injective ι := RingHom.injective ι.toRingHom
  have htoR_frac_inj : Function.Injective toR_frac := RingHom.injective toR_frac.toRingHom
  have hp_in_range : pR ∈ toR_frac.fieldRange := by
    refine ⟨algebraMap B (FractionRing B) ⟨p_loc, Algebra.subset_adjoin (Or.inl rfl)⟩, ?_⟩
    exact (htoR_frac_alg _).trans htoR_p
  have hφ_in_range : φ ∈ toR_frac.fieldRange := by
    refine ⟨algebraMap B (FractionRing B) ⟨φ_loc, Algebra.subset_adjoin (Or.inr rfl)⟩, ?_⟩
    exact (htoR_frac_alg _).trans htoR_φ
  let _ : IsDomain B := hB_dom
  let _ : Field (FractionRing B) := inferInstance
  have hFB_eq : (⊤ : IntermediateField K (FractionRing B)) =
      IntermediateField.adjoin K ({w_frac} : Set (FractionRing B)) :=
    top_eq_adjoin_of_fieldRange_eq_adjoin ι hι_inj w_frac
      (algebraMap K[X] (RatFunc K) w_bar) hw_frac_eq hK₀_eq
  have hrange_eq_w₀ : toR_frac.fieldRange = IntermediateField.adjoin K ({w₀} : Set R) :=
    fieldRange_eq_adjoin_of_top_eq_adjoin toR_frac w_frac hFB_eq
  refine exists_poly_generator_of_fieldRange_eq_adjoin hp_notC
    (hrange_eq_w₀ ▸ hp_in_range) (hrange_eq_w₀ ▸ hφ_in_range) fun q hq ↦ ?_
  rw [← hrange_eq_w₀] at hq
  exact mem_adjoin_of_fractionRing_subalgebra hv0 liftLoc toR htoR_inj htoR_A (evalVar1 y₀)
    (fun q' ↦ IsLocalization.Away.lift_eq v hev_v q') B hB_inj ι hι_inj hι_alg toR_frac
    htoR_frac_alg w_bar w_frac hw_frac_eq hw_bar_spec q hq

/-- Given a nonconstant polynomial $p \in \mathbb{K}[x, y]$ and a rational function
$\varphi \in \mathbb{K}(x, y)$ algebraic over $\mathbb{K}(p)$, there exists a polynomial
$w \in \mathbb{K}[x, y]$ such that $p \in \mathbb{K}[w]$, $\varphi \in \mathbb{K}(w)$, and
$\mathbb{K}[x, y] \cap \mathbb{K}(w) = \mathbb{K}[w]$. -/
theorem exists_poly_generator_of_isAlgebraic_ratAdjoin {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {p : MvPolynomial (Fin 2) K}
    (hp_notC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {φ : FractionRing (MvPolynomial (Fin 2) K)} (hφ_alg : IsAlgebraic (ratAdjoin p) φ) :
    ∃ w : MvPolynomial (Fin 2) K,
      p ∈ Algebra.adjoin K ({w} : Set (MvPolynomial (Fin 2) K)) ∧
      φ ∈ ratAdjoin w ∧
      ∀ q : MvPolynomial (Fin 2) K,
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) q ∈
          ratAdjoin w → q ∈ Algebra.adjoin K ({w} : Set (MvPolynomial (Fin 2) K)) := by
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  by_cases hp1 : p ∉ Algebra.adjoin K ({X (1 : Fin 2)} : Set A)
  · exact exists_poly_generator_with_x0_pos hp1 hφ_alg
  · push Not at hp1
    let swap : A ≃ₐ[K] A := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
    let swapR : R →ₐ[K] R :=
      IsFractionRing.liftAlgHom (K := R)
        (g := (IsScalarTower.toAlgHom K A R).comp swap.toAlgHom)
        (fun x y hxy ↦ swap.injective (IsFractionRing.injective A R hxy))
    have hswapR_alg : ∀ q : A, swapR (algebraMap A R q) = algebraMap A R (swap q) :=
      fun q ↦ IsLocalization.lift_eq _ q
    have hss : ∀ q : A, swap (swap q) = q := fun q ↦ by
      dsimp only [swap]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_rename]
      have hcomp : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id := by
        ext i; simp
      rw [hcomp, MvPolynomial.rename_id]
      rfl
    have hswapR_ss : ∀ z : R, swapR (swapR z) = z := by
      intro z
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
      have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hbR0 : algebraMap A R (b : A) ≠ 0 :=
        fun h ↦ hb0 (IsFractionRing.injective A R (h.trans (map_zero _).symm))
      apply mul_right_cancel₀ hbR0
      have hmk : IsLocalization.mk' R a b * algebraMap A R (b : A) = algebraMap A R a :=
        IsLocalization.mk'_spec R a b
      have h1 := congrArg (fun x ↦ swapR (swapR x)) hmk
      rw [map_mul, map_mul, hswapR_alg, hswapR_alg, hswapR_alg, hswapR_alg, hss, hss] at h1
      exact h1.trans hmk.symm
    have hswapR_inj : Function.Injective swapR :=
      fun x y hxy ↦ by rw [← hswapR_ss x, ← hswapR_ss y, hxy]
    have hsx : swap (X (1 : Fin 2)) = X (0 : Fin 2) := by
      dsimp only [swap]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      simp
    have hpull_swap : ∀ q w : A, q ∈ Algebra.adjoin K ({w} : Set A) →
        swap q ∈ Algebra.adjoin K ({swap w} : Set A) := by
      intro q w hq
      induction hq using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact Algebra.subset_adjoin rfl
      | algebraMap c =>
        rw [AlgEquiv.commutes]
        exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    have hp0_not : swap p ∉ Algebra.adjoin K ({X (1 : Fin 2)} : Set A) := by
      intro hmem
      apply hp_notC
      have h0 : p ∈ Algebra.adjoin K ({X (0 : Fin 2)} : Set A) := by
        have h1 := hpull_swap (swap p) (X (1 : Fin 2)) hmem
        rwa [hss p, hsx] at h1
      rw [Algebra.adjoin_singleton_eq_range_aeval] at h0 hp1
      obtain ⟨P₀, hP₀⟩ := h0
      obtain ⟨P₁, hP₁⟩ := hp1
      change Polynomial.aeval (X (0 : Fin 2)) P₀ = p at hP₀
      change Polynomial.aeval (X (1 : Fin 2)) P₁ = p at hP₁
      refine ⟨P₀.coeff 0, ?_⟩
      ext m
      by_cases hm0 : m 0 = 0
      · by_cases hm1 : m 1 = 0
        · have hm : m = 0 := by ext i; fin_cases i <;> assumption
          subst hm
          have hcoeff0 : (Polynomial.aeval (X (0 : Fin 2)) P₀).coeff (0 : Fin 2 →₀ ℕ) =
              P₀.coeff 0 := by
            rw [Polynomial.aeval_eq_sum_range, coeff_sum, Finset.sum_eq_single 0]
            · simp [Algebra.smul_def]
            · intro k _ hk0
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hk0)
              have hdeg0 : ((X (0 : Fin 2) : A) ^ (1 + d)).coeff (0 : Fin 2 →₀ ℕ) = 0 := by
                rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right_iff]
                intro h
                have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
                simp at this
              simp [Algebra.smul_def, coeff_C_mul, hdeg0]
            · intro h; simp at h
          have hp0 := congrArg (fun f : A ↦ f.coeff (0 : Fin 2 →₀ ℕ)) hP₀
          simp only [coeff_C, ↓reduceIte]
          exact hcoeff0.symm.trans hp0
        · have hm_ne : (0 : Fin 2 →₀ ℕ) ≠ m := by
            intro h
            have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
            simp at this
            exact hm1 this.symm
          rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), ← hP₀,
            Polynomial.aeval_eq_sum_range, coeff_sum]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, coeff_C_mul, X_pow_eq_monomial,
            coeff_monomial]
          rw [ite_eq_right_iff.mpr (fun heq ↦ by
            have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) heq
            simp at this
            exact absurd this.symm hm1), mul_zero]
      · have hm_ne : (0 : Fin 2 →₀ ℕ) ≠ m := by
          intro h; have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at this; exact hm0 this.symm
        rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), ← hP₁,
          Polynomial.aeval_eq_sum_range, coeff_sum]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, coeff_C_mul, X_pow_eq_monomial,
          coeff_monomial]
        rw [ite_eq_right_iff.mpr (fun heq ↦ by
          have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
          simp at this
          exact absurd this.symm hm0), mul_zero]
    have hswapR_alg' : IsAlgebraic (ratAdjoin (swap p)) (swapR φ) := by
      obtain ⟨Q, hQ0, hQa⟩ := hφ_alg
      let φAdjoin : ratAdjoin p →+* ratAdjoin (swap p) :=
        { toFun := fun x ↦ by
            refine ⟨swapR x.1, ?_⟩
            have hx : x.1 ∈ IntermediateField.adjoin K ({algebraMap A R p} : Set R) := x.2
            rw [IntermediateField.mem_adjoin_simple_iff] at hx
            obtain ⟨N, D, hdiv⟩ := hx
            rw [ratAdjoin_def, IntermediateField.mem_adjoin_simple_iff]
            refine ⟨N, D, ?_⟩
            have h1 := congrArg swapR hdiv
            rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
              hswapR_alg] at h1
            exact h1
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
      have hφAdjoin_inj : Function.Injective φAdjoin :=
        fun x y hxy ↦ Subtype.ext (hswapR_inj (congrArg Subtype.val hxy))
      refine ⟨Q.map φAdjoin, ?_, ?_⟩
      · intro h0
        exact hQ0 (Polynomial.map_injective φAdjoin hφAdjoin_inj
          (h0.trans (Polynomial.map_zero _).symm))
      · have h1 : swapR.toRingHom
            (Polynomial.eval₂ (algebraMap (ratAdjoin p) R) φ Q) = 0 := by
          simpa [Polynomial.aeval_def] using congrArg swapR hQa
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hhom : swapR.toRingHom.comp (algebraMap (ratAdjoin p) R) =
            (algebraMap (ratAdjoin (swap p)) R).comp φAdjoin :=
          RingHom.ext fun _ ↦ rfl
        rw [← hhom]
        exact (Polynomial.hom_eval₂ Q (algebraMap (ratAdjoin p) R) swapR.toRingHom φ).symm.trans h1
    obtain ⟨w', hsp_w', hw'_φ, hw'_spec⟩ := exists_poly_generator_with_x0_pos hp0_not hswapR_alg'
    have hpull : ∀ q : A, swap q ∈ Algebra.adjoin K ({w'} : Set A) →
        q ∈ Algebra.adjoin K ({swap.symm w'} : Set A) := by
      intro q hq
      have h2 := hpull_swap (swap q) w' hq
      have hsym : swap w' = swap.symm w' := by
        apply swap.injective
        rw [hss w', AlgEquiv.apply_symm_apply]
      rwa [hss q, hsym] at h2
    refine ⟨swap.symm w', hpull p hsp_w', ?_, ?_⟩
    · rw [ratAdjoin_def, IntermediateField.mem_adjoin_simple_iff] at hw'_φ ⊢
      obtain ⟨N, D, hdiv⟩ := hw'_φ
      refine ⟨N, D, ?_⟩
      have h1 := congrArg swapR hdiv.symm
      have hsw : swapR (algebraMap A R w') = algebraMap A R (swap.symm w') := by
        rw [hswapR_alg]
        have hsym : swap w' = swap.symm w' := by
          apply swap.injective; rw [hss w', AlgEquiv.apply_symm_apply]
        rw [hsym]
      rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hsw,
        hswapR_ss] at h1
      exact h1.symm
    · intro q hq
      have hq' : algebraMap A R (swap q) ∈ ratAdjoin w' := by
        rw [ratAdjoin_def, IntermediateField.mem_adjoin_simple_iff] at hq ⊢
        obtain ⟨N, D, hdiv⟩ := hq
        refine ⟨N, D, ?_⟩
        have h1 := congrArg swapR hdiv.symm
        have hsw : swapR (algebraMap A R (swap.symm w')) = algebraMap A R w' := by
          rw [hswapR_alg, AlgEquiv.apply_symm_apply]
        rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hsw,
          hswapR_alg] at h1
        exact h1.symm
      exact hpull q (hw'_spec (swap q) hq')

end PolynomialGenerator

section ClosedPolynomialProperties

private lemma eq_C_of_isUnit_mvPoly {K : Type*} [Field K] {q : MvPolynomial (Fin 2) K}
    (hq : IsUnit q) : ∃ c : K, q = C c := by
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    MvPolynomial.finSuccEquiv K 1
  let e1 : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] := finOneAlgEquivPoly K
  have he_unit : IsUnit (e q) := hq.map e.toRingHom
  have he_deg0 : (e q).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit he_unit
  have he_eq : e q = Polynomial.C ((e q).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero he_deg0
  have hc_unit : IsUnit ((e q).coeff 0) := by
    rw [he_eq] at he_unit
    exact Polynomial.isUnit_C.mp he_unit
  have he1_unit : IsUnit (e1 ((e q).coeff 0)) := hc_unit.map e1.toRingHom
  have he1_deg0 : (e1 ((e q).coeff 0)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit he1_unit
  let c0 : K := (e1 ((e q).coeff 0)).coeff 0
  have he1_eq : e1 ((e q).coeff 0) = Polynomial.C c0 :=
    Polynomial.eq_C_of_natDegree_eq_zero he1_deg0
  refine ⟨c0, e.injective ?_⟩
  rw [he_eq]
  have hc_eq : (e q).coeff 0 = C c0 := e1.injective (by
    rw [he1_eq]
    simp [e1, finOneAlgEquivPoly])
  rw [hc_eq]
  apply e.symm.injective
  simp [e, finSuccEquiv_apply]

/-- Over an algebraically closed field $\mathbb{K}$ of characteristic zero, every irreducible
polynomial $f \in \mathbb{K}[x, y]$ is closed (Corollary 4, `main.tex:379`). -/
theorem IsClosedPolynomial.of_irreducible {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) :
    IsClosedPolynomial f := by
  refine ⟨Subtype.val_injective, fun {w} ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · rcases hw with ⟨P, hP_monic, hPa⟩
    let A := MvPolynomial (Fin 2) K
    let R := FractionRing A
    let Kf := Algebra.adjoin K ({f} : Set A)
    have hf_notC : f ∉ Set.range (C : K → A) := by
      rintro ⟨c, rfl⟩
      by_cases hc0 : c = 0
      · subst hc0; simp at hf
      · exact hf.not_isUnit (IsUnit.map C (Ne.isUnit hc0))
    let ιKf : Kf →+* ratAdjoin f :=
      { toFun := fun x ↦ ⟨algebraMap A R x.1, algebraMap_mem_ratAdjoin_of_mem_adjoin x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
    have hφ_alg : IsAlgebraic (ratAdjoin f) (algebraMap A R w) := by
      refine ⟨P.map ιKf, (hP_monic.map ιKf).ne_zero, ?_⟩
      have h1 := congrArg (algebraMap A R) hPa
      rw [map_zero] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hhom : (algebraMap A R).comp (algebraMap Kf A) =
          (algebraMap (ratAdjoin f) R).comp ιKf :=
        RingHom.ext fun _ ↦ rfl
      rw [← hhom]
      exact (Polynomial.hom_eval₂ P (algebraMap Kf A) (algebraMap A R) w).symm.trans h1
    obtain ⟨u, hf_u, hφ_u, hu_spec⟩ := exists_poly_generator_of_isAlgebraic_ratAdjoin hf_notC hφ_alg
    have hw_u : w ∈ Algebra.adjoin K ({u} : Set A) := hu_spec w hφ_u
    have hu_notC : u ∉ Set.range (C : K → A) := by
      rintro ⟨cu, rfl⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf_u
      obtain ⟨Q, hQ⟩ := hf_u
      change Polynomial.aeval (C cu) Q = f at hQ
      apply hf_notC
      refine ⟨Polynomial.eval cu Q, ?_⟩
      rw [← hQ]
      clear hQ
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    have hu_tr : Transcendental K u := transcendental_of_not_mem_range_C hu_notC
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hf_u
    obtain ⟨Q, hQ⟩ := hf_u
    change Polynomial.aeval u Q = f at hQ
    have hQ_pos : 0 < Q.natDegree := by
      by_contra h0
      obtain ⟨cQ, hcQ⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      rw [← hcQ, Polynomial.aeval_C] at hQ
      exact hf_notC ⟨cQ, hQ⟩
    have hQ_deg1 : Q.natDegree = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ Q.natDegree := by omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q
        (Polynomial.natDegree_pos_iff_degree_pos.mp hQ_pos).ne'
      obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hQ0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hQ_pos
      have hQ₁0 : Q₁ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ₁
        exact hQ0 hQ₁
      have hdeg_split : Q.natDegree = 1 + Q₁.natDegree := by
        rw [hQ₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ₁0,
          Polynomial.natDegree_X_sub_C]
      have hQ₁_pos : 0 < Q₁.natDegree := by omega
      have hf_prod : f = (u - C r) * Polynomial.aeval u Q₁ := by
        rw [← hQ, hQ₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        rfl
      rcases hf.isUnit_or_isUnit hf_prod with hu1 | hu2
      · obtain ⟨c1, hc1⟩ := eq_C_of_isUnit_mvPoly hu1
        apply hu_notC
        refine ⟨c1 + r, ?_⟩
        rw [map_add, ← hc1, sub_add_cancel]
      · obtain ⟨c2, hc2⟩ := eq_C_of_isUnit_mvPoly hu2
        have hQ₁_sub : Q₁ - Polynomial.C c2 ≠ 0 := by
          intro h0
          have hc2_eq : Q₁ = Polynomial.C c2 := sub_eq_zero.mp h0
          rw [hc2_eq, Polynomial.natDegree_C] at hQ₁_pos
          omega
        exact hu_tr ⟨Q₁ - Polynomial.C c2, hQ₁_sub, by simp [← hc2]⟩
    have hQ_lin : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hQ_deg1)
    have ha0 : Q.coeff 1 ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hQ_pos)
      rwa [Polynomial.leadingCoeff, hQ_deg1] at hlc
    have hf_lin : f = C (Q.coeff 1) * u + C (Q.coeff 0) := by
      rw [← hQ, hQ_lin]
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
    have hu_in_Kf : u ∈ Kf := by
      have hu_eq : u = C (Q.coeff 1)⁻¹ * (f - C (Q.coeff 0)) := by
        rw [hf_lin, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one,
          one_mul]
      rw [hu_eq]
      exact mul_mem (Subalgebra.algebraMap_mem Kf _)
        (sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem Kf _))
    have hle_Kf : Algebra.adjoin K ({u} : Set A) ≤ Kf := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact hu_in_Kf
    exact ⟨⟨w, hle_Kf hw_u⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact isIntegral_algebraMap

/-- Affine rescaling $p \mapsto a p + b$ ($a \neq 0$) preserves closedness of
$p \in \mathbb{K}[x, y]$ (Theorem 1, `main.tex:305-306, 369-371`). -/
theorem IsClosedPolynomial.C_mul_add {K : Type*} [Field K] {p : MvPolynomial (Fin 2) K}
    (hp : IsClosedPolynomial p) {a : K} (ha : a ≠ 0) (b : K) :
    IsClosedPolynomial (C a * p + C b) := by
  have hadj : Algebra.adjoin K ({C a * p + C b} : Set (MvPolynomial (Fin 2) K)) =
      Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ a) (Algebra.subset_adjoin rfl))
        (Subalgebra.algebraMap_mem _ b)
    · rw [Algebra.adjoin_le_iff]
      rintro _ hx
      rw [Set.mem_singleton_iff.mp hx]
      have hp_eq : p = C a⁻¹ * ((C a * p + C b) - C b) := by
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      have hmem : C a⁻¹ * ((C a * p + C b) - C b) ∈
          Algebra.adjoin K ({C a * p + C b} : Set (MvPolynomial (Fin 2) K)) :=
        mul_mem (Subalgebra.algebraMap_mem _ a⁻¹)
          (sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ b))
      rwa [← hp_eq] at hmem
  have hsub : ∀ S : Subalgebra K (MvPolynomial (Fin 2) K),
      S = Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)) →
      IsIntegrallyClosedIn S (MvPolynomial (Fin 2) K) := by
    rintro S rfl
    exact hp
  exact hsub _ hadj

/-- Translation $p \mapsto p - c$ preserves closedness of $p \in \mathbb{K}[x, y]$
(Theorem 1, `main.tex:305-306`). -/
theorem IsClosedPolynomial.sub_C {K : Type*} [Field K] {p : MvPolynomial (Fin 2) K}
    (hp : IsClosedPolynomial p) (c : K) :
    IsClosedPolynomial (p - C c) := by
  have heq : (p : MvPolynomial (Fin 2) K) - C c = C 1 * p + C (-c) := by
    simp [sub_eq_add_neg]
  rw [heq]
  exact hp.C_mul_add one_ne_zero (-c)

end ClosedPolynomialProperties

end Papers.arxiv_2311_04866
