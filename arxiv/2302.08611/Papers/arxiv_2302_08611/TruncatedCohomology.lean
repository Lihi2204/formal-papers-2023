module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.ReducedCharpoly
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Truncated Crystalline Cohomology, Tangling, and Corollary 1

This module formalizes Section 4.2 of Musleh–Schost (`main.tex:736-809`):
- the quotient rings `F_𝔭 = F[x]/(𝔭)` and `R_k = F[y]/(𝔭^k)` with `θ_k : F[x] →ₐ[F] R_k`;
- the Hensel/Newton lift of `y mod 𝔭` to a root of `𝔭` in `R_k` and the tangling isomorphism
  `T_k : F_𝔭[y]/((y - x̄)^k) ≃ₐ[F] F[y]/(𝔭^k)` (`main.tex:750-751`);
- the bivariate presentation `W_k ≃ R_k[t]/(G_k)` (`eq:Wk`, `main.tex:757-763`) and the `F`-linear
  projection `χ_k : W_k →ₗ[F] R_k` satisfying `χ_k ∘ ι_k = θ_k` (`main.tex:743-768`);
- **Corollary 1** (`corollary_corpoly`, `main.tex:787-794`):
  `(drinfeldCharpoly φ u).map θ_k = mapPolyLinear χ_k (charpolyWk φ k u)`;
- exact coefficient recovery at precision `k = ⌈(d + 1) / m⌉` (`main.tex:796-799`) and at
  precision `k = 1` for `a_1, …, a_{r-1}` in the prime-field Frobenius case (`main.tex:799-801`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2302_08611

noncomputable section

section LinearPolyMap

/-- Apply an `R`-linear map `f : A →ₗ[R] B` coefficient-wise to a polynomial in `A[X]`
(`main.tex:783-785`, denoted `P^χ`). -/
def mapPolyLinear {R A B : Type*} [Semiring R] [Semiring A] [Semiring B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) (p : A[X]) : B[X] :=
  ∑ k ∈ p.support, Polynomial.monomial k (f (p.coeff k))

/-- The `k`-th coefficient of `mapPolyLinear f p` is `f (p.coeff k)`. -/
theorem coeff_mapPolyLinear {R A B : Type*} [Semiring R] [Semiring A] [Semiring B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) (p : A[X]) (k : ℕ) :
    (mapPolyLinear f p).coeff k = f (p.coeff k) := by
  dsimp only [mapPolyLinear]
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (f (p.coeff i))).coeff k =
      ∑ i ∈ p.support, (Polynomial.monomial i (f (p.coeff i))).coeff k := by
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff B k) (fun i => Polynomial.monomial i (f (p.coeff i))) p.support
  rw [hsum]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro h; exact absurd hk h
  · have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [Polynomial.coeff_monomial, hjk]

/-- If an `R`-linear map `f : A →ₗ[R] B` satisfies `f ∘ h = g` for ring homs `h : C →+* A` and
`g : C →+* B`, then `mapPolyLinear f (p.map h) = p.map g`. -/
theorem mapPolyLinear_map {R A B C : Type*} [Semiring R] [Semiring A] [Semiring B] [Semiring C]
    [Module R A] [Module R B] (f : A →ₗ[R] B) (h : C →+* A) (g : C →+* B)
    (hcomm : ∀ c : C, f (h c) = g c) (p : C[X]) :
    mapPolyLinear f (p.map h) = p.map g := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  change (mapPolyLinear f (p.map h)).coeff k = (p.map g).coeff k
  rw [coeff_mapPolyLinear, Polynomial.coeff_map, Polynomial.coeff_map, hcomm]

end LinearPolyMap

section HenselAndTangling

variable {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- The residue field `F_𝔭 = F[x]/(𝔭)` (`main.tex:280`). -/
abbrev PrimeQuot (γ : F[X] →ₐ[F] L) := AdjoinRoot (frakp F L γ)

/-- The truncated ring `F[y]/(𝔭^k)` (`main.tex:746`). -/
abbrev ModFrakpPow (γ : F[X] →ₐ[F] L) (k : ℕ) := AdjoinRoot (frakp F L γ ^ k)

/-- The canonical projection `θ_k : F[x] →ₐ[F] F[y]/(𝔭^k)` (`main.tex:745`). -/
def thetaK (γ : F[X] →ₐ[F] L) (k : ℕ) : F[X] →ₐ[F] ModFrakpPow γ k :=
  Ideal.Quotient.mkₐ F (Ideal.span {frakp F L γ ^ k})

/-- The tangling domain `F_𝔭[y]/((y - x̄)^k)` (`main.tex:750`). -/
abbrev TanglingDom (γ : F[X] →ₐ[F] L) (k : ℕ) :=
  AdjoinRoot ((Polynomial.X - Polynomial.C (AdjoinRoot.root (frakp F L γ))) ^ k)

private theorem pow_add_taylor {R : Type*} [CommRing R] (a h : R) (n : ℕ) :
    ∃ r : R, (a + h) ^ n = a ^ n + h * (n * a ^ (n - 1)) + h ^ 2 * r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨(m + 1 : R) * a ^ m + (a + h) * r, ?_⟩
      rw [pow_succ', hr]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

private theorem aeval_add_taylor {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : R[X]) (a h : S) :
    ∃ r : S, Polynomial.aeval (a + h) p =
      Polynomial.aeval a p + h * Polynomial.aeval a (Polynomial.derivative p) + h ^ 2 * r := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨rp, hrp⟩ := ihp
    obtain ⟨rq, hrq⟩ := ihq
    refine ⟨rp + rq, ?_⟩
    rw [map_add, map_add, Polynomial.derivative_add, map_add, hrp, hrq]
    ring
  | monomial n c =>
    obtain ⟨r, hr⟩ := pow_add_taylor a h n
    refine ⟨algebraMap R S c * r, ?_⟩
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_natCast, hr]
    ring

private theorem isUnit_one_sub_of_pow_eq_zero {R : Type*} [CommRing R] {t : R} {k : ℕ}
    (ht : t ^ k = 0) : IsUnit (1 - t) := by
  refine isUnit_iff_exists_inv.mpr ⟨∑ j ∈ Finset.range k, t ^ j, ?_⟩
  have hgeom : (∑ j ∈ Finset.range k, t ^ j) * (1 - t) = 1 - t ^ k := by
    have h := geom_sum_mul t k
    have hneg : (1 - t) = -(t - 1) := by ring
    rw [hneg, mul_neg, h]
    ring
  rw [mul_comm, hgeom, ht, sub_zero]

private theorem exists_hensel_lift (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    ∃ xtilde : ModFrakpPow γ k,
      Polynomial.aeval xtilde (frakp F L γ) = 0 ∧
      (thetaK γ k Polynomial.X - xtilde) ^ k = 0 := by
  let Rk := ModFrakpPow γ k
  let ybar : Rk := thetaK γ k Polynomial.X
  let pElem : Rk := thetaK γ k (frakp F L γ)
  let Ip : Ideal Rk := Ideal.span {pElem}
  have hp_pow : pElem ^ k = 0 := by
    change (thetaK γ k (frakp F L γ)) ^ k = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hIp_pow_zero : ∀ z ∈ Ip ^ k, z = 0 := by
    intro z hz
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨q, rfl⟩ := hz
    rw [hp_pow, zero_mul]
  have hsep : (frakp F L γ).Separable :=
    PerfectField.separable_iff_squarefree.mpr (frakp_irreducible γ).squarefree
  have hcop : IsCoprime (frakp F L γ) (Polynomial.derivative (frakp F L γ)) := hsep
  obtain ⟨u, v, huv⟩ := hcop
  have haeval_ybar : ∀ f : F[X], Polynomial.aeval ybar f = thetaK γ k f := fun f => by
    have h1 : Polynomial.aeval ybar = thetaK γ k := by
      apply Polynomial.algHom_ext; simp [ybar]
    exact congrArg (fun φ => φ f) h1
  have hsub_dvd : ∀ (f : F[X]) (a b : Rk),
      (a - b) ∣ (Polynomial.aeval a f - Polynomial.aeval b f) := by
    intro f a b
    obtain ⟨r, hr⟩ := aeval_add_taylor f b (a - b)
    have hab : b + (a - b) = a := add_sub_cancel b a
    rw [hab] at hr
    refine ⟨Polynomial.aeval b (Polynomial.derivative f) + (a - b) * r, ?_⟩
    rw [hr]; ring
  have hderiv_unit : ∀ a : Rk, a - ybar ∈ Ip →
      IsUnit (Polynomial.aeval a (Polynomial.derivative (frakp F L γ))) := by
    intro a ha
    have hpa : Polynomial.aeval a (frakp F L γ) ∈ Ip := by
      obtain ⟨q, hq⟩ := hsub_dvd (frakp F L γ) a ybar
      have hdiff : Polynomial.aeval a (frakp F L γ) - Polynomial.aeval ybar (frakp F L γ) ∈ Ip := by
        rw [hq]; exact Ideal.mul_mem_right q Ip ha
      have hy : Polynomial.aeval ybar (frakp F L γ) ∈ Ip := by
        rw [haeval_ybar]; exact Ideal.subset_span rfl
      have hsum := Ideal.add_mem Ip hdiff hy
      simpa using hsum
    have ht_mem : Polynomial.aeval a (u * frakp F L γ) ∈ Ip := by
      rw [map_mul]; exact Ideal.mul_mem_left Ip _ hpa
    have ht_pow : (Polynomial.aeval a (u * frakp F L γ)) ^ k = 0 :=
      hIp_pow_zero _ (Ideal.pow_mem_pow ht_mem k)
    have hunit1 : IsUnit (1 - Polynomial.aeval a (u * frakp F L γ)) :=
      isUnit_one_sub_of_pow_eq_zero ht_pow
    have heq : 1 - Polynomial.aeval a (u * frakp F L γ) =
        Polynomial.aeval a v * Polynomial.aeval a (Polynomial.derivative (frakp F L γ)) := by
      have h1 := congrArg (Polynomial.aeval a) huv
      rw [map_add, map_mul, map_mul, map_one] at h1
      rw [← h1, map_mul]; ring
    rw [heq] at hunit1
    exact isUnit_of_mul_isUnit_right hunit1
  have hlift : ∀ j : ℕ, 1 ≤ j →
      ∃ a : Rk, a - ybar ∈ Ip ∧ Polynomial.aeval a (frakp F L γ) ∈ Ip ^ j := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        refine ⟨ybar, by simp, ?_⟩
        rw [pow_one, haeval_ybar]
        exact Ideal.subset_span rfl
      | succ m' =>
        obtain ⟨a, ha_sub, ha_p⟩ := ih (Nat.succ_pos _)
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp (hderiv_unit a ha_sub)
        let h : Rk := -(Polynomial.aeval a (frakp F L γ) * w)
        have hh_mem : h ∈ Ip ^ (m' + 1) :=
          Submodule.neg_mem _ (Ideal.mul_mem_right w _ ha_p)
        have hh_Ip : h ∈ Ip :=
          Ideal.pow_le_self (Nat.succ_ne_zero m') hh_mem
        obtain ⟨r, hr⟩ := aeval_add_taylor (frakp F L γ) a h
        have hstep : Polynomial.aeval (a + h) (frakp F L γ) = h ^ 2 * r := by
          rw [hr]
          have hcancel : Polynomial.aeval a (frakp F L γ) +
              h * Polynomial.aeval a (Polynomial.derivative (frakp F L γ)) = 0 := by
            dsimp only [h]
            calc Polynomial.aeval a (frakp F L γ) +
                  -(Polynomial.aeval a (frakp F L γ) * w) *
                    Polynomial.aeval a (Polynomial.derivative (frakp F L γ))
                = Polynomial.aeval a (frakp F L γ) -
                    Polynomial.aeval a (frakp F L γ) *
                      (Polynomial.aeval a (Polynomial.derivative (frakp F L γ)) * w) := by ring
              _ = Polynomial.aeval a (frakp F L γ) -
                    Polynomial.aeval a (frakp F L γ) * 1 := by rw [hw]
              _ = 0 := by ring
          rw [hcancel, zero_add]
        have hh2_mem : h ^ 2 ∈ Ip ^ (m' + 2) := by
          have hpow2 : h ^ 2 ∈ (Ip ^ (m' + 1)) ^ 2 := Ideal.pow_mem_pow hh_mem 2
          rw [← pow_mul] at hpow2
          exact Ideal.pow_le_pow_right (by omega : m' + 2 ≤ (m' + 1) * 2) hpow2
        refine ⟨a + h, ?_, ?_⟩
        · have hsub : (a + h) - ybar = (a - ybar) + h := by ring
          rw [hsub]; exact Ideal.add_mem Ip ha_sub hh_Ip
        · rw [hstep]; exact Ideal.mul_mem_right r _ hh2_mem
  obtain ⟨xtilde, hx_sub, hx_p⟩ := hlift k hk
  refine ⟨xtilde, hIp_pow_zero _ hx_p, ?_⟩
  have hneg : ybar - xtilde ∈ Ip := by
    have : ybar - xtilde = -(xtilde - ybar) := by ring
    rw [this]; exact Submodule.neg_mem Ip hx_sub
  exact hIp_pow_zero _ (Ideal.pow_mem_pow hneg k)

/-- The canonical Hensel lift `x̃ ∈ F[y]/(𝔭^k)` of `y mod 𝔭` satisfying `𝔭(x̃) = 0` and
`(y - x̃)^k = 0`. -/
def henselLift (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) : ModFrakpPow γ k :=
  Classical.choose (exists_hensel_lift γ k hk)

theorem henselLift_aeval_frakp (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    Polynomial.aeval (henselLift γ k hk) (frakp F L γ) = 0 :=
  (Classical.choose_spec (exists_hensel_lift γ k hk)).1

theorem henselLift_sub_pow (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    (thetaK γ k Polynomial.X - henselLift γ k hk) ^ k = 0 :=
  (Classical.choose_spec (exists_hensel_lift γ k hk)).2

/-- Embedding `η_k : F_𝔭 →ₐ[F] F[y]/(𝔭^k)` sending `x̄ ↦ x̃`. -/
def primeQuotToModFrakpPow (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    PrimeQuot γ →ₐ[F] ModFrakpPow γ k :=
  AdjoinRoot.liftAlgHom (frakp F L γ) (Algebra.ofId F (ModFrakpPow γ k))
    (henselLift γ k hk) (henselLift_aeval_frakp γ k hk)

private theorem exists_tanglingEquiv (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : TanglingDom γ k ≃ₐ[F] ModFrakpPow γ k,
      T (AdjoinRoot.root _) = thetaK γ k Polynomial.X ∧
      (∀ f : F[X], T (AdjoinRoot.mk _ (f.map (algebraMap F (PrimeQuot γ)))) = thetaK γ k f) ∧
      (∀ c : PrimeQuot γ,
        T (AdjoinRoot.mk _ (Polynomial.C c)) = primeQuotToModFrakpPow γ k hk c) := by
  have _ : Fact (Irreducible (frakp F L γ)) := ⟨frakp_irreducible γ⟩
  let η : PrimeQuot γ →ₐ[F] ModFrakpPow γ k := primeQuotToModFrakpPow γ k hk
  let _ : Algebra (PrimeQuot γ) (ModFrakpPow γ k) := η.toRingHom.toAlgebra
  let _ : IsScalarTower F (PrimeQuot γ) (ModFrakpPow γ k) := IsScalarTower.of_algHom η
  let ybar : ModFrakpPow γ k := thetaK γ k Polynomial.X
  have hroot : Polynomial.aeval ybar
      ((Polynomial.X - Polynomial.C (AdjoinRoot.root (frakp F L γ))) ^ k) = 0 := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    change (ybar - η (AdjoinRoot.root (frakp F L γ))) ^ k = 0
    have hη : η (AdjoinRoot.root (frakp F L γ)) = henselLift γ k hk :=
      AdjoinRoot.liftAlgHom_root _ _ _ (henselLift_aeval_frakp γ k hk)
    rw [hη]
    exact henselLift_sub_pow γ k hk
  let Tkp : TanglingDom γ k →ₐ[PrimeQuot γ] ModFrakpPow γ k :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId (PrimeQuot γ) (ModFrakpPow γ k)) ybar hroot
  let T : TanglingDom γ k →ₐ[F] ModFrakpPow γ k := Tkp.restrictScalars F
  have hT_root : T (AdjoinRoot.root _) = ybar :=
    AdjoinRoot.liftAlgHom_root _ _ _ hroot
  have hT_C : ∀ c : PrimeQuot γ, T (AdjoinRoot.mk _ (Polynomial.C c)) = η c := fun c => by
    change Tkp (algebraMap (PrimeQuot γ) (TanglingDom γ k) c) = η c
    rw [AlgHom.commutes]
    rfl
  have hT_poly : ∀ f : F[X],
      T (AdjoinRoot.mk _ (f.map (algebraMap F (PrimeQuot γ)))) = thetaK γ k f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq => rw [Polynomial.map_add, map_add, map_add, map_add, ihp, ihq]
    | monomial d c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow]
      have hC : T (AdjoinRoot.mk _ (Polynomial.C (algebraMap F (PrimeQuot γ) c))) =
          thetaK γ k (Polynomial.C c) := by
        change T (algebraMap F (TanglingDom γ k) c) = algebraMap F (ModFrakpPow γ k) c
        exact T.commutes c
      rw [hC]
      exact congrArg (fun z => thetaK γ k (Polynomial.C c) * z ^ d) hT_root
  have hsurj : Function.Surjective T := by
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨AdjoinRoot.mk _ (f.map (algebraMap F (PrimeQuot γ))), hT_poly f⟩
  have hmon_dom : ((Polynomial.X - Polynomial.C (AdjoinRoot.root (frakp F L γ))) ^ k).Monic :=
    (Polynomial.monic_X_sub_C _).pow k
  have hmon_cod : (frakp F L γ ^ k).Monic := (frakp_monic γ).pow k
  let bDomKp := AdjoinRoot.powerBasisAux' hmon_dom
  let bKp := AdjoinRoot.powerBasisAux' (frakp_monic γ)
  let bCod := AdjoinRoot.powerBasisAux' hmon_cod
  have _ : FiniteDimensional F (TanglingDom γ k) :=
    let _ : Module.Finite (PrimeQuot γ) (TanglingDom γ k) := Module.Finite.of_basis bDomKp
    let _ : Module.Finite F (PrimeQuot γ) := Module.Finite.of_basis bKp
    Module.Finite.trans (PrimeQuot γ) (TanglingDom γ k)
  have _ : FiniteDimensional F (ModFrakpPow γ k) :=
    Module.Finite.of_basis bCod
  have hrank : Module.finrank F (TanglingDom γ k) = Module.finrank F (ModFrakpPow γ k) := by
    have h1 : Module.finrank F (PrimeQuot γ) = (frakp F L γ).natDegree := by
      rw [Module.finrank_eq_card_basis bKp, Fintype.card_fin]
    have h2 : Module.finrank (PrimeQuot γ) (TanglingDom γ k) = k := by
      rw [Module.finrank_eq_card_basis bDomKp, Fintype.card_fin,
        (Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have h3 : Module.finrank F (ModFrakpPow γ k) = k * (frakp F L γ).natDegree := by
      rw [Module.finrank_eq_card_basis bCod, Fintype.card_fin, (frakp_monic γ).natDegree_pow]
    have htower := Module.finrank_mul_finrank F (PrimeQuot γ) (TanglingDom γ k)
    rw [h1, h2] at htower
    rw [← htower, h3, mul_comm]
  have hbij : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := T.toLinearMap)).mpr hsurj, hsurj⟩
  exact ⟨AlgEquiv.ofBijective T hbij, hT_root, hT_poly, hT_C⟩

/-- The tangling isomorphism `T_k : F_𝔭[y]/((y - x̄)^k) ≃ₐ[F] F[y]/(𝔭^k)` (`main.tex:750-751`). -/
def tanglingEquiv (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    TanglingDom γ k ≃ₐ[F] ModFrakpPow γ k :=
  Classical.choose (exists_tanglingEquiv γ k hk)

/-- `tanglingEquiv` sends `y mod (y - x̄)^k` to `y mod 𝔭^k`. -/
theorem tanglingEquiv_root (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    tanglingEquiv γ k hk (AdjoinRoot.root _) = thetaK γ k Polynomial.X :=
  (Classical.choose_spec (exists_tanglingEquiv γ k hk)).1

/-- `tanglingEquiv` maps `f(y) mod (y - x̄)^k` to `θ_k(f)` for every `f ∈ F[x]`. -/
theorem tanglingEquiv_map_poly (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) (f : F[X]) :
    tanglingEquiv γ k hk (AdjoinRoot.mk _ (f.map (algebraMap F (PrimeQuot γ)))) =
      thetaK γ k f :=
  (Classical.choose_spec (exists_tanglingEquiv γ k hk)).2.1 f

/-- `tanglingEquiv` agrees with `primeQuotToModFrakpPow` on `F_𝔭`. -/
theorem tanglingEquiv_algebraMap (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) (c : PrimeQuot γ) :
    tanglingEquiv γ k hk (AdjoinRoot.mk _ (Polynomial.C c)) =
      primeQuotToModFrakpPow γ k hk c :=
  (Classical.choose_spec (exists_tanglingEquiv γ k hk)).2.2 c

end HenselAndTangling

section BivariateAndChiK

variable {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- Embedding `F_𝔭 ↪ L` induced by `γ : F[x] →ₐ[F] L`. -/
def primeQuotToL (γ : F[X] →ₐ[F] L) : PrimeQuot γ →ₐ[F] L :=
  AdjoinRoot.liftAlgHom (frakp F L γ) (Algebra.ofId F L) (γ Polynomial.X) (by
    change Polynomial.aeval (γ Polynomial.X) (frakp F L γ) = 0
    rw [← gamma_eq_aeval γ]
    exact frakp_aeval_zero γ)

private structure BivarData (γ : F[X] →ₐ[F] L) (k : ℕ) where
  Gk : (ModFrakpPow γ k)[X]
  monic : Gk.Monic
  natDegree_eq : Gk.natDegree = Module.finrank F L / (frakp F L γ).natDegree
  equiv : AdjoinRoot Gk ≃ₐ[F] TruncRing γ k
  map_iotaK : ∀ a : F[X], equiv (AdjoinRoot.mk Gk (Polynomial.C (thetaK γ k a))) = iotaK γ k a

private theorem exists_bivarData (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (BivarData γ k) := by
  have _ : Fact (Irreducible (frakp F L γ)) := ⟨frakp_irreducible γ⟩
  let _ : Algebra (PrimeQuot γ) L := (primeQuotToL γ).toRingHom.toAlgebra
  let _ : IsScalarTower F (PrimeQuot γ) L := IsScalarTower.of_algHom (primeQuotToL γ)
  have _ : Finite L := Module.finite_of_finite F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (F := PrimeQuot γ) (E := L)
  let g : (PrimeQuot γ)[X] := minpoly (PrimeQuot γ) α
  have hg_monic : g.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hfin_Kp : Module.finrank F (PrimeQuot γ) = (frakp F L γ).natDegree := by
    let bKp := AdjoinRoot.powerBasisAux' (frakp_monic γ)
    rw [Module.finrank_eq_card_basis bKp, Fintype.card_fin]
  have hfin_LKp : Module.finrank (PrimeQuot γ) L =
      Module.finrank F L / (frakp F L γ).natDegree := by
    have htower := Module.finrank_mul_finrank F (PrimeQuot γ) L
    rw [hfin_Kp] at htower
    have hm_pos : 0 < (frakp F L γ).natDegree := frakp_natDegree_pos γ
    exact Nat.eq_of_mul_eq_mul_left hm_pos
      (htower.trans (Nat.mul_div_cancel' (frakp_natDegree_dvd_finrank γ)).symm)
  have hg_deg : g.natDegree = Module.finrank F L / (frakp F L γ).natDegree := by
    have hdim : Module.finrank (PrimeQuot γ)
        (IntermediateField.adjoin (PrimeQuot γ) ({α} : Set L)) = g.natDegree :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := PrimeQuot γ) α)
    have htop : Module.finrank (PrimeQuot γ)
        (IntermediateField.adjoin (PrimeQuot γ) ({α} : Set L)) =
        Module.finrank (PrimeQuot γ) L := by
      rw [hα]; exact IntermediateField.finrank_top'
    rw [← hdim, htop, hfin_LKp]
  let η : PrimeQuot γ →ₐ[F] ModFrakpPow γ k := primeQuotToModFrakpPow γ k hk
  let Gk : (ModFrakpPow γ k)[X] := g.map η.toRingHom
  have hGk_monic : Gk.Monic := hg_monic.map η.toRingHom
  have hmon_rk : (frakp F L γ ^ k).Monic := (frakp_monic γ).pow k
  let bRk := AdjoinRoot.powerBasisAux' hmon_rk
  have hRk_nontriv : Nontrivial (ModFrakpPow γ k) := by
    have hpos : 0 < (frakp F L γ ^ k).natDegree := by
      rw [(frakp_monic γ).natDegree_pow]
      exact Nat.mul_pos (by omega) (frakp_natDegree_pos γ)
    exact ⟨⟨0, bRk ⟨0, hpos⟩, fun h => bRk.ne_zero ⟨0, hpos⟩ h.symm⟩⟩
  have hGk_deg : Gk.natDegree = Module.finrank F L / (frakp F L γ).natDegree := by
    rw [Polynomial.Monic.natDegree_map hg_monic, hg_deg]
  -- Build `F`-algebra hom `S_k = TanglingDom γ k →ₐ[F] W_k`.
  let yW : TruncRing γ k := Ideal.Quotient.mk (crysIdeal γ ^ k) Polynomial.X
  have hiotaK_X : iotaK γ k Polynomial.X = yW := by
    have h := congrArg (fun f => f Polynomial.X) (iotaK_toRingHom γ k)
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply, embedAtoLPoly_X] using h
  let embedL : L →ₐ[F] TruncRing γ k :=
    { toFun := fun c => Ideal.Quotient.mk (crysIdeal γ ^ k) (Polynomial.C c)
      map_one' := by rw [Polynomial.C_1, map_one]
      map_mul' := fun a b => by rw [Polynomial.C_mul, map_mul]
      map_zero' := by rw [Polynomial.C_0, map_zero]
      map_add' := fun a b => by rw [Polynomial.C_add, map_add]
      commutes' := fun _ => rfl }
  let embedKpW : PrimeQuot γ →ₐ[F] TruncRing γ k := embedL.comp (primeQuotToL γ)
  have hrootW : Polynomial.aeval yW
      ((Polynomial.X - Polynomial.C (AdjoinRoot.root (frakp F L γ))) ^ k) = 0 := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have hγx : algebraMap (PrimeQuot γ) (TruncRing γ k) (AdjoinRoot.root (frakp F L γ)) =
        Ideal.Quotient.mk (crysIdeal γ ^ k) (Polynomial.C (γ Polynomial.X)) := by
      change embedL (primeQuotToL γ (AdjoinRoot.root (frakp F L γ))) = _
      rw [primeQuotToL, AdjoinRoot.liftAlgHom_root]
      rfl
    rw [hγx]
    change (Ideal.Quotient.mk (crysIdeal γ ^ k) Polynomial.X -
      Ideal.Quotient.mk (crysIdeal γ ^ k) (Polynomial.C (γ Polynomial.X))) ^ k = 0
    rw [← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [crysIdeal_pow_eq_span]; exact Ideal.subset_span rfl)
  let toWkFromDomKp : TanglingDom γ k →ₐ[PrimeQuot γ] TruncRing γ k :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId (PrimeQuot γ) (TruncRing γ k)) yW hrootW
  let toWkFromDom : TanglingDom γ k →ₐ[F] TruncRing γ k := toWkFromDomKp.restrictScalars F
  let ψ : ModFrakpPow γ k →ₐ[F] TruncRing γ k :=
    toWkFromDom.comp (tanglingEquiv γ k hk).symm.toAlgHom
  have hψ_η : ∀ c : PrimeQuot γ, ψ (η c) = embedKpW c := by
    intro c
    have h1 : (tanglingEquiv γ k hk).symm (η c) = AdjoinRoot.mk _ (Polynomial.C c) := by
      apply (tanglingEquiv γ k hk).injective
      rw [AlgEquiv.apply_symm_apply, tanglingEquiv_algebraMap]
    change toWkFromDom ((tanglingEquiv γ k hk).symm (η c)) = _
    rw [h1]
    change toWkFromDomKp (algebraMap (PrimeQuot γ) (TanglingDom γ k) c) = _
    rw [AlgHom.commutes]
    rfl
  have hψ_theta : ∀ a : F[X], ψ (thetaK γ k a) = iotaK γ k a := by
    have heq : ψ.comp (thetaK γ k) = iotaK γ k := by
      apply Polynomial.algHom_ext
      change toWkFromDom ((tanglingEquiv γ k hk).symm (thetaK γ k Polynomial.X)) =
        iotaK γ k Polynomial.X
      have hX : (tanglingEquiv γ k hk).symm (thetaK γ k Polynomial.X) = AdjoinRoot.root _ := by
        apply (tanglingEquiv γ k hk).injective
        rw [AlgEquiv.apply_symm_apply, tanglingEquiv_root]
      rw [hX]
      change toWkFromDomKp (AdjoinRoot.root _) = iotaK γ k Polynomial.X
      rw [AdjoinRoot.liftAlgHom_root _ _ _ hrootW, hiotaK_X]
    intro a
    exact congrArg (fun f => f a) heq
  let _ : Algebra (ModFrakpPow γ k) (TruncRing γ k) := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower F (ModFrakpPow γ k) (TruncRing γ k) := IsScalarTower.of_algHom ψ
  have hGk_root : Polynomial.aeval (embedL α) Gk = 0 := by
    change Polynomial.eval₂ ψ.toRingHom (embedL α) (g.map η.toRingHom) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : ψ.toRingHom.comp η.toRingHom =
        embedL.toRingHom.comp (primeQuotToL γ).toRingHom :=
      RingHom.ext fun c => hψ_η c
    rw [hcomp]
    change Polynomial.eval₂ (embedL.toRingHom.comp (primeQuotToL γ).toRingHom)
      (embedL.toRingHom α) g = 0
    rw [← Polynomial.hom_eval₂]
    have hgα : Polynomial.aeval α g = 0 := minpoly.aeval (PrimeQuot γ) α
    change embedL (Polynomial.aeval α g) = 0
    rw [hgα, map_zero]
  let Ψrk : AdjoinRoot Gk →ₐ[ModFrakpPow γ k] TruncRing γ k :=
    AdjoinRoot.liftAlgHom Gk (Algebra.ofId (ModFrakpPow γ k) (TruncRing γ k))
      (embedL α) hGk_root
  let Ψ : AdjoinRoot Gk →ₐ[F] TruncRing γ k := Ψrk.restrictScalars F
  have hΨ_C : ∀ r : ModFrakpPow γ k, Ψ (AdjoinRoot.mk Gk (Polynomial.C r)) = ψ r := fun r => by
    change Ψrk (algebraMap (ModFrakpPow γ k) (AdjoinRoot Gk) r) = _
    rw [AlgHom.commutes]
    rfl
  have hΨ_root : Ψ (AdjoinRoot.root Gk) = embedL α :=
    AdjoinRoot.liftAlgHom_root _ _ _ hGk_root
  have hsurj : Function.Surjective Ψ := by
    have hL_range : ∀ c : L, ∃ z : AdjoinRoot Gk, Ψ z = embedL c := by
      let pb := IntermediateField.adjoin.powerBasis
        (Algebra.IsIntegral.isIntegral (R := PrimeQuot γ) α)
      intro c
      have hc : c ∈ IntermediateField.adjoin (PrimeQuot γ) ({α} : Set L) := by
        rw [hα]; trivial
      let c' : IntermediateField.adjoin (PrimeQuot γ) ({α} : Set L) := ⟨c, hc⟩
      refine ⟨∑ i : Fin pb.dim,
          AdjoinRoot.mk Gk (Polynomial.C (η (pb.basis.repr c' i))) *
            (AdjoinRoot.root Gk) ^ (i : ℕ), ?_⟩
      rw [map_sum]
      have hc_eq : c = ∑ i : Fin pb.dim,
          (primeQuotToL γ (pb.basis.repr c' i)) * α ^ (i : ℕ) := by
        have hsum := congrArg (IntermediateField.val _) (pb.basis.sum_repr c')
        rw [map_sum] at hsum
        refine hsum.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul, PowerBasis.basis_eq_pow, map_pow]
        rfl
      rw [hc_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hΨ_C, hψ_η, hΨ_root, map_mul, map_pow]
      rfl
    intro w
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨zp, hzp⟩ := ihp; obtain ⟨zq, hzq⟩ := ihq
      exact ⟨zp + zq, by rw [map_add, map_add, hzp, hzq]⟩
    | monomial d c =>
      obtain ⟨zc, hzc⟩ := hL_range c
      refine ⟨zc * (AdjoinRoot.mk Gk (Polynomial.C (thetaK γ k Polynomial.X))) ^ d, ?_⟩
      rw [map_mul, map_pow, hzc, hΨ_C, hψ_theta, hiotaK_X, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow]
      rfl
  let bGk := AdjoinRoot.powerBasisAux' hGk_monic
  have _ : FiniteDimensional F (AdjoinRoot Gk) := by
    let _ : Module.Finite F (ModFrakpPow γ k) := Module.Finite.of_basis bRk
    let _ : Module.Finite (ModFrakpPow γ k) (AdjoinRoot Gk) := Module.Finite.of_basis bGk
    exact Module.Finite.trans (ModFrakpPow γ k) (AdjoinRoot Gk)
  have hmon_Wk : ((Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ k).Monic :=
    (Polynomial.monic_X_sub_C _).pow k
  let eWk : TruncRing γ k ≃ₗ[L] AdjoinRoot ((Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ k) :=
    (Ideal.quotientEquivAlgOfEq L (crysIdeal_pow_eq_span γ k)).toLinearEquiv
  let bWkL : Module.Basis (Fin (((Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ k).natDegree)) L
      (TruncRing γ k) :=
    (AdjoinRoot.powerBasisAux' hmon_Wk).map eWk.symm
  have _ : FiniteDimensional F (TruncRing γ k) := by
    let _ : Module.Finite L (TruncRing γ k) := Module.Finite.of_basis bWkL
    exact Module.Finite.trans L (TruncRing γ k)
  have hrank : Module.finrank F (AdjoinRoot Gk) = Module.finrank F (TruncRing γ k) := by
    let bDomF := basisProdTower bRk bGk
    have hdom : Module.finrank F (AdjoinRoot Gk) =
        (frakp F L γ ^ k).natDegree * Gk.natDegree := by
      rw [Module.finrank_eq_card_basis bDomF, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcod : Module.finrank F (TruncRing γ k) = Module.finrank F L * k := by
      have htower := Module.finrank_mul_finrank F L (TruncRing γ k)
      have hL : Module.finrank L (TruncRing γ k) = k := by
        rw [Module.finrank_eq_card_basis bWkL, Fintype.card_fin,
          (Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [hL] at htower
      exact htower.symm
    rw [hdom, hcod, (frakp_monic γ).natDegree_pow, hGk_deg]
    calc k * (frakp F L γ).natDegree * (Module.finrank F L / (frakp F L γ).natDegree)
        = k * ((frakp F L γ).natDegree * (Module.finrank F L / (frakp F L γ).natDegree)) := by ring
      _ = k * Module.finrank F L := by
          rw [Nat.mul_div_cancel' (frakp_natDegree_dvd_finrank γ)]
      _ = Module.finrank F L * k := mul_comm _ _
  have hbij : Function.Bijective Ψ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := Ψ.toLinearMap)).mpr hsurj, hsurj⟩
  exact ⟨⟨Gk, hGk_monic, hGk_deg, AlgEquiv.ofBijective Ψ hbij, fun a => by
    change Ψ (AdjoinRoot.mk Gk (Polynomial.C (thetaK γ k a))) = _
    rw [hΨ_C, hψ_theta]⟩⟩

private noncomputable def chooseBivarData (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    BivarData γ k :=
  Classical.choice (exists_bivarData γ k hk)

/-- The monic polynomial `G_k ∈ (F[y]/(𝔭^k))[t]` of degree `n / m` in the bivariate
presentation `W_k ≃ (F[y]/(𝔭^k))[t]/(G_k)` (`eq:Wk`, `main.tex:760-763`). -/
def bivarModulus (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) : (ModFrakpPow γ k)[X] :=
  (chooseBivarData γ k hk).Gk

theorem bivarModulus_monic (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    (bivarModulus γ k hk).Monic :=
  (chooseBivarData γ k hk).monic

theorem bivarModulus_natDegree (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    (bivarModulus γ k hk).natDegree = Module.finrank F L / (frakp F L γ).natDegree :=
  (chooseBivarData γ k hk).natDegree_eq

/-- The bivariate presentation isomorphism `W_k ≃ₐ[F] (F[y]/(𝔭^k))[t]/(G_k)`
(`eq:Wk`, `main.tex:757-761`). -/
def truncRingBivarEquiv (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    TruncRing γ k ≃ₐ[F] AdjoinRoot (bivarModulus γ k hk) :=
  (chooseBivarData γ k hk).equiv.symm

theorem truncRingBivarEquiv_iotaK (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) (a : F[X]) :
    truncRingBivarEquiv γ k hk (iotaK γ k a) =
      AdjoinRoot.mk (bivarModulus γ k hk) (Polynomial.C (thetaK γ k a)) := by
  dsimp only [truncRingBivarEquiv, bivarModulus]
  rw [← (chooseBivarData γ k hk).map_iotaK a]
  exact AlgEquiv.symm_apply_apply _ _

/-- The `F`-linear homomorphism `χ_k : W_k →ₗ[F] F[y]/(𝔭^k)` extracting the `t^0`-coefficient
in the bivariate presentation `W_k ≃ (F[y]/(𝔭^k))[t]/(G_k)` (`main.tex:765-767`). -/
def chiK (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) :
    TruncRing γ k →ₗ[F] ModFrakpPow γ k := by
  have hpos : 0 < (AdjoinRoot.powerBasis' (bivarModulus_monic γ k hk)).dim := by
    change 0 < (bivarModulus γ k hk).natDegree
    rw [bivarModulus_natDegree]
    exact Nat.div_pos (Nat.le_of_dvd Module.finrank_pos (frakp_natDegree_dvd_finrank γ))
      (frakp_natDegree_pos γ)
  let pb := AdjoinRoot.powerBasis' (bivarModulus_monic γ k hk)
  let extract0 : AdjoinRoot (bivarModulus γ k hk) →ₗ[F] ModFrakpPow γ k :=
    (pb.basis.coord ⟨0, hpos⟩).restrictScalars F
  exact extract0.comp (truncRingBivarEquiv γ k hk).toLinearMap

/-- Commutativity of the diagram in Section 4.2 (`main.tex:743-748`): `χ_k (ι_k a) = θ_k a`. -/
theorem chiK_iotaK (γ : F[X] →ₐ[F] L) (k : ℕ) (hk : 1 ≤ k) (a : F[X]) :
    chiK γ k hk (iotaK γ k a) = thetaK γ k a := by
  let pb := AdjoinRoot.powerBasis' (bivarModulus_monic γ k hk)
  have hpos : 0 < pb.dim := by
    change 0 < (bivarModulus γ k hk).natDegree
    rw [bivarModulus_natDegree]
    exact Nat.div_pos (Nat.le_of_dvd Module.finrank_pos (frakp_natDegree_dvd_finrank γ))
      (frakp_natDegree_pos γ)
  have h0 : pb.basis ⟨0, hpos⟩ = 1 := by
    rw [PowerBasis.basis_eq_pow, pow_zero]
  have h1 : AdjoinRoot.mk (bivarModulus γ k hk) (Polynomial.C (thetaK γ k a)) =
      thetaK γ k a • pb.basis ⟨0, hpos⟩ := by
    rw [h0, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
    rfl
  change (pb.basis.coord ⟨0, hpos⟩) (truncRingBivarEquiv γ k hk (iotaK γ k a)) = thetaK γ k a
  rw [truncRingBivarEquiv_iotaK, h1, Module.Basis.coord_apply, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end BivariateAndChiK

section CorollaryAndRecovery

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- Canonical remainder map `F[y]/(𝔭^k) → F[x]` lifting an element to its unique representative
of degree `< k * deg(𝔭)`. -/
def liftModFrakpPow (γ : F[X] →ₐ[F] L) (k : ℕ) : ModFrakpPow γ k →ₗ[F] F[X] :=
  AdjoinRoot.modByMonicHom ((frakp_monic γ).pow k)

/-- Lifting `θ_k(a)` returns `a` whenever `a.natDegree < k * deg(𝔭)` (or `a = 0`). -/
theorem liftModFrakpPow_thetaK_eq_self (γ : F[X] →ₐ[F] L) (k : ℕ) (a : F[X])
    (hdeg : a.natDegree < k * (frakp F L γ).natDegree) :
    liftModFrakpPow γ k (thetaK γ k a) = a := by
  dsimp only [liftModFrakpPow, thetaK]
  change AdjoinRoot.modByMonicHom ((frakp_monic γ).pow k) (AdjoinRoot.mk (frakp F L γ ^ k) a) = a
  rw [AdjoinRoot.modByMonicHom_mk]
  refine (Polynomial.modByMonic_eq_self_iff ((frakp_monic γ).pow k)).mpr ?_
  by_cases ha : a = 0
  · subst ha
    rw [Polynomial.degree_zero]
    have hne : frakp F L γ ^ k ≠ 0 := ((frakp_monic γ).pow k).ne_zero
    rw [Polynomial.degree_eq_natDegree hne]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree ha,
      Polynomial.degree_eq_natDegree ((frakp_monic γ).pow k).ne_zero,
      (frakp_monic γ).natDegree_pow]
    exact_mod_cast hdeg

/-- The truncation precision `k = ⌈(d + 1) / m⌉` (`main.tex:798-799`). -/
def truncationPrecision (d m : ℕ) : ℕ :=
  (d + m) / m

theorem truncationPrecision_eq (d m : ℕ) : truncationPrecision d m = (d + m) / m := by
  rfl

theorem one_le_truncationPrecision (d m : ℕ) (hm : 0 < m) :
    1 ≤ truncationPrecision d m := by
  dsimp only [truncationPrecision]
  exact Nat.div_pos (by omega) hm

theorem lt_truncationPrecision_mul (d m : ℕ) (hm : 0 < m) :
    d < truncationPrecision d m * m := by
  dsimp only [truncationPrecision]
  have h := Nat.div_add_mod (d + m) m
  have hmod : (d + m) % m < m := Nat.mod_lt _ hm
  have : d + m < ((d + m) / m) * m + m := by nlinarith
  omega

/-- **Corollary 1** (`corollary_corpoly`, `main.tex:787-794`): for every endomorphism
`u ∈ End_L(φ)` and every `k ≥ 1`,
`charpoly(u)^{θ_k} = charpoly_{W_k}(u^*_k)^{χ_k}`. -/
theorem corollary_corpoly [Fintype F] {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (k : ℕ) (hk : 1 ≤ k) :
    (drinfeldCharpoly φ u).map (thetaK γ k).toRingHom =
      mapPolyLinear (chiK γ k hk) (charpolyWk φ k u) := by
  have hwk : charpolyWk φ k u = (drinfeldCharpoly φ u).map (iotaK γ k).toRingHom := by
    rw [drinfeldCharpoly_eq_crysCharpolyA, map_iotaK_crysCharpolyA]
  rw [hwk]
  exact (mapPolyLinear_map (chiK γ k hk) (iotaK γ k).toRingHom (thetaK γ k).toRingHom
    (chiK_iotaK γ k hk) (drinfeldCharpoly φ u)).symm

/-- Exact coefficient recovery at precision `k = ⌈(deg_τ(u) + 1) / m⌉` (`main.tex:796-799`):
for every `i`, lifting `χ_k` of the `i`-th coefficient of `charpoly_{W_k}(u^*_k)`
recovers the exact coefficient `(drinfeldCharpoly φ u).coeff i ∈ A`. -/
theorem recover_drinfeldCharpoly_coeff [Fintype F] {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (i : ℕ) :
    let k := truncationPrecision (skewNatDegree u.1) (frakp F L γ).natDegree
    let hk := one_le_truncationPrecision (skewNatDegree u.1) (frakp F L γ).natDegree
      (frakp_natDegree_pos γ)
    liftModFrakpPow γ k (chiK γ k hk ((charpolyWk φ k u).coeff i)) =
      (drinfeldCharpoly φ u).coeff i := by
  intro k hk
  have hcor := congrArg (fun p : (ModFrakpPow γ k)[X] => p.coeff i)
    (corollary_corpoly φ u k hk)
  rw [Polynomial.coeff_map, coeff_mapPolyLinear] at hcor
  rw [← hcor]
  refine liftModFrakpPow_thetaK_eq_self γ k _ ?_
  have hpink := natDegree_coeff_drinfeldCharpoly_le φ u i
  have hr_pos : 0 < r := φ.rank_pos
  have hle_d : ((drinfeldCharpoly φ u).coeff i).natDegree ≤ skewNatDegree u.1 := by
    have hmul : r * ((drinfeldCharpoly φ u).coeff i).natDegree ≤ r * skewNatDegree u.1 := by
      calc r * ((drinfeldCharpoly φ u).coeff i).natDegree
          ≤ skewNatDegree u.1 * (r - i) := hpink
        _ ≤ skewNatDegree u.1 * r := Nat.mul_le_mul_left _ (Nat.sub_le r i)
        _ = r * skewNatDegree u.1 := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul hr_pos
  exact lt_of_le_of_lt hle_d (lt_truncationPrecision_mul _ _ (frakp_natDegree_pos γ))

/-- Exact polynomial recovery at precision `k = ⌈(deg_τ(u) + 1) / m⌉` (`main.tex:796-799`). -/
theorem recover_drinfeldCharpoly [Fintype F] {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    let k := truncationPrecision (skewNatDegree u.1) (frakp F L γ).natDegree
    let hk := one_le_truncationPrecision (skewNatDegree u.1) (frakp F L γ).natDegree
      (frakp_natDegree_pos γ)
    mapPolyLinear ((liftModFrakpPow γ k).comp (chiK γ k hk)) (charpolyWk φ k u) =
      drinfeldCharpoly φ u := by
  intro k hk
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  change (mapPolyLinear _ _).coeff i = (drinfeldCharpoly φ u).coeff i
  rw [coeff_mapPolyLinear, LinearMap.comp_apply]
  exact recover_drinfeldCharpoly_coeff φ u i

/-- Prime-field de Rham (`k = 1`) recovery for `a_1, …, a_r` of the Frobenius characteristic
polynomial (`main.tex:799-801`, `1206-1208`). -/
theorem recover_frob_primeField_coeff [Fintype F] {γ : F[X] →ₐ[F] L} {r : ℕ}
    (φ : DrinfeldModule F L γ r) (hprime : IsPrimeField F L γ) (i : ℕ)
    (hi1 : 1 ≤ i) :
    liftModFrakpPow γ 1 (chiK γ 1 le_rfl ((charpolyWk φ 1 (frobEnd φ)).coeff i)) =
      (drinfeldCharpoly φ (frobEnd φ)).coeff i := by
  have hcor := congrArg (fun p : (ModFrakpPow γ 1)[X] => p.coeff i)
    (corollary_corpoly φ (frobEnd φ) 1 le_rfl)
  rw [Polynomial.coeff_map, coeff_mapPolyLinear] at hcor
  rw [← hcor]
  refine liftModFrakpPow_thetaK_eq_self γ 1 _ ?_
  have hpm : (frakp F L γ).natDegree = Module.finrank F L := (isPrimeField_iff F L γ).mp hprime
  rw [one_mul, hpm]
  have hpink := natDegree_coeff_drinfeldCharpoly_le φ (frobEnd φ) i
  have hdeg_frob : skewNatDegree (frobEnd φ).1 = Module.finrank F L := by
    rw [frobEnd_val, skewNatDegree_tau_pow]
  rw [hdeg_frob] at hpink
  have hr_pos : 0 < r := φ.rank_pos
  have hlt : r * ((drinfeldCharpoly φ (frobEnd φ)).coeff i).natDegree <
      r * Module.finrank F L := by
    calc r * ((drinfeldCharpoly φ (frobEnd φ)).coeff i).natDegree
        ≤ Module.finrank F L * (r - i) := hpink
      _ < Module.finrank F L * r :=
          Nat.mul_lt_mul_of_pos_left (by omega) Module.finrank_pos
      _ = r * Module.finrank F L := mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_left hlt

end CorollaryAndRecovery

end

end Papers.arxiv_2302_08611
