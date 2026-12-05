module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.SphereGeometry

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Real Sphere Nullstellensatz and Planar Circle Bézout Bound

Irreducibility of sphere defining polynomials, the real sphere Nullstellensatz in dimension
`n ≥ 2`, and the stereographic Bézout bound on intersections of circles with planar algebraic
curves (`n = 2`), yielding `(4 * D, D)`-non-degeneracy for circle collections with no three
mutually tangent circles.

## Main declarations

* **Irreducibility and Real Sphere Nullstellensatz**:
  `Papers.arxiv_2301_06414.irreducible_spherePoly`,
  `Papers.arxiv_2301_06414.spherePoly_not_associated_of_ne`,
  `Papers.arxiv_2301_06414.spherePoly_dvd_of_subset_zeroLocus`,
  `Papers.arxiv_2301_06414.two_mul_card_le_totalDegree_of_forall_subset`.
* **Planar Circle Bézout Bound (`n = 2`)**:
  `Papers.arxiv_2301_06414.card_inter_circle_zeroLocus_le`,
  `Papers.arxiv_2301_06414.isNonDegenerate_of_noThreeMutuallyTangent_fin2`.

## Source correspondence

Formalizes algebraic preliminaries from `sphere_tangencies.tex`:
- Section 3.2 (Footnote 4, line 244): `irreducible_spherePoly`,
  `spherePoly_dvd_of_subset_zeroLocus`, `two_mul_card_le_totalDegree_of_forall_subset`.
- Section 1 (`Remark 1`, lines 104–106): `card_inter_circle_zeroLocus_le`,
  `isNonDegenerate_of_noThreeMutuallyTangent_fin2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial
open scoped RealInnerProductSpace Topology

/-! ### Irreducibility of `spherePoly` and Real Sphere Nullstellensatz -/

section IrreducibilityAndNullstellensatz

variable {n : ℕ}

private noncomputable def shiftPolyEquiv (c : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (c i)) (aeval fun i ↦ X i - C (c i))
    (algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)

private lemma shiftPolyEquiv_apply (c : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    shiftPolyEquiv c p = aeval (fun i ↦ X i + C (c i)) p := rfl

private lemma eval_shiftPolyEquiv (c y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval y (shiftPolyEquiv c p) = eval (y + c) p := by
  rw [shiftPolyEquiv_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, eval_add, eval_X, eval_C, hp]
    rfl

private lemma totalDegree_shiftPolyEquiv_le (c : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (shiftPolyEquiv c p).totalDegree ≤ p.totalDegree := by
  rw [shiftPolyEquiv_apply]
  conv_lhs => arg 1; arg 2; rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ i ∈ s.support,
      ((X i + C (c i) : MvPolynomial (Fin n) ℝ) ^ s i).totalDegree ≤ s i := fun i _ ↦ by
    refine (totalDegree_pow _ _).trans ?_
    have hdeg1 : (X i + C (c i) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans
        (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))
    nlinarith
  exact (Finset.sum_le_sum hterm).trans (le_totalDegree hs)

private lemma shiftPolyEquiv_neg_spherePoly_eq (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    shiftPolyEquiv (fun j ↦ σ.center j) (-spherePoly σ) =
      ∑ j : Fin n, X j ^ 2 - C (σ.radius ^ 2) := by
  rw [shiftPolyEquiv_apply, spherePoly_def, map_neg, map_sub, map_sum, aeval_C, algebraMap_eq]
  have hsum : ∑ j : Fin n, aeval (fun i ↦ X i + C (σ.center i))
      ((X j - C (σ.center j)) ^ 2) = ∑ j : Fin n, X j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum]; ring

private lemma finSuccEquiv_sum_sq_sub_C {m : ℕ} (r : ℝ) :
    finSuccEquiv ℝ m (∑ j : Fin (m + 1), X j ^ 2 - C (r ^ 2)) =
      Polynomial.X ^ 2 - Polynomial.C (C (r ^ 2) - ∑ j : Fin m, X j ^ 2) := by
  have hC : finSuccEquiv ℝ m (C (r ^ 2)) = Polynomial.C (C (r ^ 2)) := by
    rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
  rw [map_sub, map_sum, Fin.sum_univ_succ, hC]
  have hsum_C : ∑ x : Fin m, (finSuccEquiv ℝ m) (X x.succ ^ 2) =
      Polynomial.C (∑ j : Fin m, X j ^ 2) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_pow, finSuccEquiv_X_succ, ← Polynomial.C_pow]
  have hX0 : (finSuccEquiv ℝ m) (X 0 ^ 2) = Polynomial.X ^ 2 := by
    rw [map_pow, finSuccEquiv_X_zero]
  rw [hX0, hsum_C, Polynomial.C_sub]; ring

private lemma irreducible_X_sq_sub_C_of_not_isSquare {A : Type*} [CommRing A] [IsDomain A]
    {Q : A} (hnsq : ∀ u : A, u ^ 2 ≠ Q) : Irreducible (Polynomial.X ^ 2 - Polynomial.C Q) := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C Q).Monic :=
    Polynomial.monic_X_pow_sub_C Q two_ne_zero
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C Q).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (n := 2) Q
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have hab0 : a * b ≠ 0 := hab ▸ hmon.ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab]; exact hmon.leadingCoeff
  have hua : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlead
  have hub : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlead
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha_deg : a.natDegree = 0
  · exact Or.inl ((Polynomial.eq_C_of_natDegree_eq_zero ha_deg) ▸
      (show a.coeff 0 = a.leadingCoeff by rw [← Polynomial.coeff_natDegree, ha_deg]) ▸
      hua.map Polynomial.C)
  · by_cases hb_deg : b.natDegree = 0
    · exact Or.inr ((Polynomial.eq_C_of_natDegree_eq_zero hb_deg) ▸
        (show b.coeff 0 = b.leadingCoeff by rw [← Polynomial.coeff_natDegree, hb_deg]) ▸
        hub.map Polynomial.C)
    · have ha1 : a.natDegree = 1 := by omega
      have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_eq_one
          ((Polynomial.degree_eq_iff_natDegree_eq ha0).mpr ha1)
      let u : A := -b.leadingCoeff * a.coeff 0
      have hau : a.eval u = 0 := by
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, u]
        calc a.leadingCoeff * (-b.leadingCoeff * a.coeff 0) + a.coeff 0
            = -(a.leadingCoeff * b.leadingCoeff) * a.coeff 0 + a.coeff 0 := by ring
          _ = -1 * a.coeff 0 + a.coeff 0 := by rw [hlead]
          _ = 0 := by ring
      have hSu : (Polynomial.X ^ 2 - Polynomial.C Q).eval u = 0 := by
        rw [hab, Polynomial.eval_mul, hau, zero_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hSu
      exact (hnsq u hSu).elim

/-- In dimension `2 ≤ n`, the defining polynomial `spherePoly σ` of a sphere of positive radius
is irreducible in `MvPolynomial (Fin n) ℝ`. -/
theorem irreducible_spherePoly (hn : 2 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hr : 0 < σ.radius) : Irreducible (spherePoly σ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
  have hnm : n = m + 2 := by omega
  subst hnm
  let φ := (shiftPolyEquiv fun j ↦ σ.center j).trans (finSuccEquiv ℝ (m + 1))
  have hirr_neg : Irreducible (-spherePoly σ) ↔ Irreducible (spherePoly σ) := by
    simpa only [neg_one_mul] using
      irreducible_isUnit_mul (x := (-1 : MvPolynomial (Fin (m + 2)) ℝ))
        (y := spherePoly σ) isUnit_neg_one
  rw [← hirr_neg, ← MulEquiv.irreducible_iff φ.toMulEquiv]
  change Irreducible
    (finSuccEquiv ℝ (m + 1) (shiftPolyEquiv (fun j ↦ σ.center j) (-spherePoly σ)))
  rw [shiftPolyEquiv_neg_spherePoly_eq, finSuccEquiv_sum_sq_sub_C]
  refine irreducible_X_sq_sub_C_of_not_isSquare fun u hu ↦ ?_
  let x : Fin (m + 1) → ℝ := fun _ ↦ 2 * σ.radius
  have hev := congrArg (eval x) hu
  simp only [map_pow, map_sub, eval_C, map_sum, eval_X, x] at hev
  have hsum : ∑ _ : Fin (m + 1), (2 * σ.radius) ^ 2 = ((m + 1 : ℕ) : ℝ) * (4 * σ.radius ^ 2) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hsum] at hev
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos m)
  have hsq_pos : 0 < σ.radius ^ 2 := sq_pos_of_pos hr
  have hle : σ.radius ^ 2 - ((m + 1 : ℕ) : ℝ) * (4 * σ.radius ^ 2) ≤ -(3 * σ.radius ^ 2) := by
    nlinarith
  linarith [sq_nonneg (eval x u)]

/-- Distinct spheres of positive radius in `ℝⁿ` (`1 ≤ n`) have non-associated sphere polynomials. -/
theorem spherePoly_not_associated_of_ne (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    (hne : σ₁ ≠ σ₂) : ¬ Associated (spherePoly σ₁) (spherePoly σ₂) := by
  rintro ⟨u, hu⟩
  have heq : (σ₁ : Set (EuclideanSpace ℝ (Fin n))) = (σ₂ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    rw [Sphere.mem_coe, Sphere.mem_coe, mem_sphere_iff_eval_spherePoly_eq_zero h₁.le,
      mem_sphere_iff_eval_spherePoly_eq_zero h₂.le, ← hu, map_mul, mul_eq_zero]
    have hu_nz : eval (fun j ↦ x j) (u : MvPolynomial (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (eval (fun j ↦ x j)) u.mul_inv
      rw [map_mul, map_one, h0, zero_mul] at h1; exact zero_ne_one h1
    simp [hu_nz]
  exact hne ((ext_coe_of_pos hn h₁ h₂).mp heq)

/-- **Real Sphere Nullstellensatz**: in dimension `2 ≤ n`, if `R : MvPolynomial (Fin n) ℝ`
vanishes on a sphere `σ` of positive radius, then `spherePoly σ` divides `R`. -/
theorem spherePoly_dvd_of_subset_zeroLocus (hn : 2 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hr : 0 < σ.radius)
    {R : MvPolynomial (Fin n) ℝ} (hvan : ∀ x ∈ σ, eval (fun j ↦ x j) R = 0) :
    spherePoly σ ∣ R := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
  have hnm : n = m + 2 := by omega
  subst hnm
  let sh := shiftPolyEquiv (fun j ↦ σ.center j)
  let φ := sh.trans (finSuccEquiv ℝ (m + 1))
  suffices hdiv : φ (-spherePoly σ) ∣ φ R by
    obtain ⟨q, hq⟩ := hdiv; refine ⟨-(φ.symm q), ?_⟩
    have h1 := congrArg φ.symm hq
    rw [map_mul, φ.symm_apply_apply, φ.symm_apply_apply] at h1; rw [h1]; ring
  have hS : φ (-spherePoly σ) =
      Polynomial.X ^ 2 - Polynomial.C (C (σ.radius ^ 2) - ∑ j : Fin (m + 1), X j ^ 2) := by
    change finSuccEquiv ℝ (m + 1) (sh (-spherePoly σ)) = _
    rw [shiftPolyEquiv_neg_spherePoly_eq, finSuccEquiv_sum_sq_sub_C]
  rw [hS]
  set Q : MvPolynomial (Fin (m + 1)) ℝ := C (σ.radius ^ 2) - ∑ j : Fin (m + 1), X j ^ 2
  set S : Polynomial (MvPolynomial (Fin (m + 1)) ℝ) := Polynomial.X ^ 2 - Polynomial.C Q
  have hS_mon : S.Monic := Polynomial.monic_X_pow_sub_C Q two_ne_zero
  let rem := φ R %ₘ S
  have hrem_deg : rem.degree < S.degree := Polynomial.degree_modByMonic_lt (φ R) hS_mon
  have hS_deg : S.degree = (2 : ℕ) := Polynomial.degree_X_pow_sub_C (by omega) Q
  have hrem_eq : rem = Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X := by
    ext (_ | _ | k)
    · simp
    · simp
    · have hk : S.degree ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
        rw [hS_deg]; exact Nat.cast_le.mpr (Nat.le_add_left 2 k)
      rw [Polynomial.coeff_eq_zero_of_degree_lt (hrem_deg.trans_le hk)]; simp
  let U : Set (Fin (m + 1) → ℝ) := {y | ∑ j : Fin (m + 1), y j ^ 2 < σ.radius ^ 2}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hU_zero : (0 : Fin (m + 1) → ℝ) ∈ U := by simp [U, sq_pos_of_pos hr]
  have hrem_van : ∀ y ∈ U, eval y (rem.coeff 0) = 0 ∧ eval y (rem.coeff 1) = 0 := fun y hyU ↦ by
    have hdiff_pos : 0 < σ.radius ^ 2 - ∑ j : Fin (m + 1), y j ^ 2 := sub_pos.mpr hyU
    let t : ℝ := √(σ.radius ^ 2 - ∑ j : Fin (m + 1), y j ^ 2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hdiff_pos
    have ht_sq : t ^ 2 = σ.radius ^ 2 - ∑ j : Fin (m + 1), y j ^ 2 := Real.sq_sqrt hdiff_pos.le
    have hpt_eval : ∀ s : ℝ, s ^ 2 = t ^ 2 →
        Polynomial.eval s (Polynomial.map (eval y) rem) = 0 := fun s hs ↦ by
      let v : Fin (m + 2) → ℝ := Fin.cons s y
      let x : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 (v + fun j ↦ σ.center j)
      have hxσ : x ∈ σ := by
        rw [mem_sphere_iff_eval_spherePoly_eq_zero hr.le, eval_spherePoly_eq]
        have hdist : dist x σ.center ^ 2 = σ.radius ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          have hsum_v : ∑ j : Fin (m + 2), dist (x j) (σ.center j) ^ 2 =
              ∑ j : Fin (m + 2), v j ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [x, sq_abs]
          rw [hsum_v, Fin.sum_univ_succ]; simp only [v, Fin.cons_zero, Fin.cons_succ]
          rw [hs, ht_sq]; ring
        rw [hdist, sub_self]
      have hxR : eval v (sh R) = 0 := by
        change eval v (shiftPolyEquiv (fun j ↦ σ.center j) R) = 0
        rw [eval_shiftPolyEquiv]; exact hvan x hxσ
      have hdiv := congrArg (fun p ↦ Polynomial.eval s (Polynomial.map (eval y) p))
        (Polynomial.modByMonic_add_div (φ R) S).symm
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hdiv
      have hφR : Polynomial.eval s (Polynomial.map (eval y) (φ R)) = 0 := by
        change Polynomial.eval s (Polynomial.map (eval y) (finSuccEquiv ℝ (m + 1) (sh R))) = 0
        rw [← eval_eq_eval_mv_eval']; exact hxR
      have hQ_eval : eval y Q = σ.radius ^ 2 - ∑ j : Fin (m + 1), y j ^ 2 := by simp [Q]
      have hS_eval : Polynomial.eval s (Polynomial.map (eval y) S) = 0 := by
        rw [show S = Polynomial.X ^ 2 - Polynomial.C Q from rfl, Polynomial.map_sub,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hQ_eval, hs, ht_sq, sub_self]
      rw [hφR, hS_eval, zero_mul, add_zero] at hdiv; exact hdiv.symm
    have hplus := hpt_eval t rfl; have hminus := hpt_eval (-t) (neg_sq t)
    rw [hrem_eq] at hplus hminus
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hplus hminus
    constructor <;> nlinarith
  have hrem_zero : rem = 0 := by
    have hc0 : rem.coeff 0 = 0 := by
      simpa using MvPolynomial.eq_C_of_eventually_eval_eq (a := (0 : Fin (m + 1) → ℝ)) (c := 0)
        (Filter.Eventually.mono (hU_open.mem_nhds hU_zero) fun y hy ↦ (hrem_van y hy).1)
    have hc1 : rem.coeff 1 = 0 := by
      simpa using MvPolynomial.eq_C_of_eventually_eval_eq (a := (0 : Fin (m + 1) → ℝ)) (c := 0)
        (Filter.Eventually.mono (hU_open.mem_nhds hU_zero) fun y hy ↦ (hrem_van y hy).2)
    rw [hrem_eq, hc0, hc1]; simp
  refine ⟨φ R /ₘ S, ?_⟩
  have hdiv := (Polynomial.modByMonic_add_div (φ R) S).symm
  rwa [show φ R %ₘ S = rem from rfl, hrem_zero, zero_add] at hdiv

private lemma totalDegree_prod_spherePoly (hn : 1 ≤ n)
    (𝒜 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    (∏ σ ∈ 𝒜, spherePoly σ).totalDegree = 2 * 𝒜.card := by
  classical
  induction 𝒜 using Finset.induction_on with
  | empty => simp
  | insert σ 𝒜' hσ ih =>
    have hprod'_nz : (∏ τ ∈ 𝒜', spherePoly τ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun τ _ ↦ spherePoly_ne_zero hn τ
    rw [Finset.prod_insert hσ, totalDegree_mul_of_isDomain (spherePoly_ne_zero hn σ) hprod'_nz,
      totalDegree_spherePoly hn σ, ih, Finset.card_insert_of_notMem hσ]; ring

/-- **Real Sphere Nullstellensatz degree bound**: in dimension `2 ≤ n`, if `𝒟` is a finite
collection of spheres of positive radius and a nonzero polynomial `R : MvPolynomial (Fin n) ℝ`
vanishes on every sphere in `𝒟`, then `2 * 𝒟.card ≤ R.totalDegree`. -/
theorem two_mul_card_le_totalDegree_of_forall_subset (hn : 2 ≤ n)
    {𝒟 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hpos : ∀ σ ∈ 𝒟, 0 < σ.radius)
    {R : MvPolynomial (Fin n) ℝ} (hR : R ≠ 0)
    (hvan : ∀ σ ∈ 𝒟, ∀ x ∈ σ, eval (fun j ↦ x j) R = 0) :
    2 * 𝒟.card ≤ R.totalDegree := by
  classical
  have hdvd : (∏ σ ∈ 𝒟, spherePoly σ) ∣ R := by
    induction 𝒟 using Finset.induction_on with
    | empty => simp
    | insert σ 𝒟' hσ ih =>
      have hpos' : ∀ τ ∈ 𝒟', 0 < τ.radius := fun τ hτ ↦ hpos τ (Finset.mem_insert_of_mem hτ)
      obtain ⟨Q, hQ⟩ := ih hpos' fun τ hτ ↦ hvan τ (Finset.mem_insert_of_mem hτ)
      have hσ_dvd : spherePoly σ ∣ R :=
        spherePoly_dvd_of_subset_zeroLocus hn (hpos σ (Finset.mem_insert_self σ 𝒟'))
          (hvan σ (Finset.mem_insert_self σ 𝒟'))
      have hσ_irr : Irreducible (spherePoly σ) :=
        irreducible_spherePoly hn (hpos σ (Finset.mem_insert_self σ 𝒟'))
      have hσ_prime : Prime (spherePoly σ) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp hσ_irr
      rcases hσ_prime.dvd_or_dvd (hQ ▸ hσ_dvd) with hprod | ⟨K, rfl⟩
      · obtain ⟨τ, hτ, c, hc⟩ := (hσ_prime.dvd_finsetProd_iff spherePoly).mp hprod
        have hτ_irr : Irreducible (spherePoly τ) := irreducible_spherePoly hn (hpos' τ hτ)
        have hc_unit : IsUnit c := (hτ_irr.isUnit_or_isUnit hc).resolve_left hσ_irr.not_isUnit
        exact (spherePoly_not_associated_of_ne (by omega)
          (hpos σ (Finset.mem_insert_self σ 𝒟')) (hpos' τ hτ)
          (fun heq ↦ hσ (heq ▸ hτ)) ⟨hc_unit.unit, hc.symm⟩).elim
      · rw [Finset.prod_insert hσ]; exact ⟨K, by rw [hQ]; ring⟩
  obtain ⟨K, hK⟩ := hdvd
  have hn1 : 1 ≤ n := by omega
  have hprod_nz : (∏ σ ∈ 𝒟, spherePoly σ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ ↦ spherePoly_ne_zero hn1 σ
  have hdeg_eq : R.totalDegree = (∏ σ ∈ 𝒟, spherePoly σ).totalDegree + K.totalDegree := by
    rw [hK, totalDegree_mul_of_isDomain hprod_nz (right_ne_zero_of_mul (hK ▸ hR))]
  have hdeg_prod := totalDegree_prod_spherePoly hn1 𝒟
  omega

end IrreducibilityAndNullstellensatz

/-! ### Planar Circle Bézout Bound (`n = 2`) -/

section PlanarCircleBezout

private noncomputable def stereoCircle (σ : Sphere (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![σ.center 0 + 2 * σ.radius * t / (1 + t ^ 2),
      σ.center 1 + σ.radius * (1 - t ^ 2) / (1 + t ^ 2)]

private noncomputable def southPole (σ : Sphere (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![σ.center 0, σ.center 1 - σ.radius]

private lemma exists_stereoCircle_eq {σ : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hpos : 0 < σ.radius) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ σ)
    (hne : x ≠ southPole σ) : ∃ t : ℝ, stereoCircle σ t = x := by
  have hsq : (x 0 - σ.center 0) ^ 2 + (x 1 - σ.center 1) ^ 2 = σ.radius ^ 2 := by
    have h := congrArg (· ^ 2) (mem_sphere.mp hx)
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.dist_eq, sq_abs] using h
  have hd : x 1 - σ.center 1 + σ.radius ≠ 0 := by
    intro h0
    have hx1 : x 1 = σ.center 1 - σ.radius := by linarith
    have hx0_sq : (x 0 - σ.center 0) ^ 2 = 0 := by
      have h1 : x 1 - σ.center 1 = -σ.radius := by linarith
      rw [h1] at hsq
      linarith
    have hx0 : x 0 = σ.center 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx0_sq)
    apply hne
    ext i
    fin_cases i <;> simp [southPole, hx0, hx1]
  refine ⟨(x 0 - σ.center 0) / (x 1 - σ.center 1 + σ.radius), ?_⟩
  set t : ℝ := (x 0 - σ.center 0) / (x 1 - σ.center 1 + σ.radius)
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hr : σ.radius ≠ 0 := hpos.ne'
  ext i
  fin_cases i
  · simp [stereoCircle, t]
    field_simp
    linear_combination -(x 0 - σ.center 0) * hsq
  · simp [stereoCircle, t]
    field_simp
    linear_combination -(x 1 - σ.center 1 + σ.radius) * hsq

private lemma tendsto_stereoCircle_atTop (σ : Sphere (EuclideanSpace ℝ (Fin 2))) :
    Filter.Tendsto (fun k : ℕ ↦ stereoCircle σ (k : ℝ))
      Filter.atTop (𝓝 (southPole σ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ k : ℕ,
      ‖stereoCircle σ (k : ℝ) - southPole σ‖ ^ 2 = 4 * σ.radius ^ 2 / (1 + (k : ℝ) ^ 2) := by
    intro k
    have hden : 1 + (k : ℝ) ^ 2 ≠ 0 := by positivity
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, stereoCircle, southPole, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hlim_sq : Filter.Tendsto (fun k : ℕ ↦ ‖stereoCircle σ (k : ℝ) - southPole σ‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have htop : Filter.Tendsto (fun k : ℕ ↦ 4 * σ.radius ^ 2 / (k : ℝ))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ by positivity) ?_ htop
    rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hk_pos hle
  have hlim_sqrt : Filter.Tendsto (fun k : ℕ ↦ √(‖stereoCircle σ (k : ℝ) - southPole σ‖ ^ 2))
      Filter.atTop (𝓝 (√0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim_sqrt

private lemma finsupp_fin2_sum_le {g₀ : MvPolynomial (Fin 2) ℝ} {m : ℕ}
    (hm : g₀.totalDegree ≤ m) {s : Fin 2 →₀ ℕ} (hs : s ∈ g₀.support) : s 0 + s 1 ≤ m := by
  have h1 : s 0 + s 1 = s.sum fun _ k ↦ k := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  exact h1 ▸ (le_totalDegree hs).trans hm

private noncomputable def stereoClearedTerm (σ : Sphere (EuclideanSpace ℝ (Fin 2)))
    (g : MvPolynomial (Fin 2) ℝ) (s : Fin 2 →₀ ℕ) : Polynomial ℝ :=
  let g₀ := shiftPolyEquiv (fun i ↦ σ.center i) g
  Polynomial.C (g₀.coeff s) *
    (Polynomial.C (2 * σ.radius) * Polynomial.X) ^ s 0 *
    (Polynomial.C σ.radius * (1 - Polynomial.X ^ 2)) ^ s 1 *
    (1 + Polynomial.X ^ 2) ^ (g.totalDegree - s 0 - s 1)

private noncomputable def stereoClearedPoly (σ : Sphere (EuclideanSpace ℝ (Fin 2)))
    (g : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ s ∈ (shiftPolyEquiv (fun i ↦ σ.center i) g).support, stereoClearedTerm σ g s

private lemma eval_stereoClearedPoly (σ : Sphere (EuclideanSpace ℝ (Fin 2)))
    (g : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (stereoClearedPoly σ g).eval t =
      (1 + t ^ 2) ^ g.totalDegree * eval (fun i ↦ stereoCircle σ t i) g := by
  set g₀ := shiftPolyEquiv (fun i ↦ σ.center i) g
  set m := g.totalDegree
  have hg₀_deg : g₀.totalDegree ≤ m := totalDegree_shiftPolyEquiv_le _ g
  let δ : Fin 2 → ℝ :=
    ![2 * σ.radius * t / (1 + t ^ 2), σ.radius * (1 - t ^ 2) / (1 + t ^ 2)]
  have hcoord : (fun i ↦ stereoCircle σ t i) = δ + fun i ↦ σ.center i := by
    ext i
    fin_cases i <;> simp [stereoCircle, δ, add_comm]
  have heval_g : eval (fun i ↦ stereoCircle σ t i) g = eval δ g₀ := by
    rw [hcoord, ← eval_shiftPolyEquiv]
  rw [heval_g, eval_eq', Finset.mul_sum, stereoClearedPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s 0 + s 1 ≤ m := finsupp_fin2_sum_le hg₀_deg hs
  have hm_split : m = s 0 + s 1 + (m - s 0 - s 1) := by omega
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [Polynomial.coe_evalRingHom, stereoClearedTerm, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, Fin.prod_univ_two]
  dsimp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h0 : (2 * σ.radius * t / (1 + t ^ 2)) ^ s 0 * (1 + t ^ 2) ^ s 0 =
      (2 * σ.radius * t) ^ s 0 := by rw [← mul_pow, div_mul_cancel₀ _ hden]
  have h1 : (σ.radius * (1 - t ^ 2) / (1 + t ^ 2)) ^ s 1 * (1 + t ^ 2) ^ s 1 =
      (σ.radius * (1 - t ^ 2)) ^ s 1 := by rw [← mul_pow, div_mul_cancel₀ _ hden]
  have hpow : (1 + t ^ 2) ^ s 0 * (1 + t ^ 2) ^ s 1 * (1 + t ^ 2) ^ (m - s 0 - s 1) =
      (1 + t ^ 2) ^ m := by rw [← pow_add, ← pow_add, ← hm_split]
  rw [← h0, ← h1, ← hpow]
  ring

private lemma stereoClearedPoly_ne_zero {σ : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hpos : 0 < σ.radius) {g : MvPolynomial (Fin 2) ℝ}
    (hnvan : ¬ ∀ x ∈ σ, eval (fun i ↦ x i) g = 0) :
    stereoClearedPoly σ g ≠ 0 := by
  intro h0
  have hgamma : ∀ t : ℝ, eval (fun i ↦ stereoCircle σ t i) g = 0 := fun t ↦ by
    have hev := eval_stereoClearedPoly σ g t
    rw [h0, Polynomial.eval_zero, eq_comm, mul_eq_zero] at hev
    exact hev.resolve_left (by positivity)
  apply hnvan
  intro x hx
  by_cases hne : x = southPole σ
  · subst hne
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ eval (fun i ↦ y i) g) :=
      (MvPolynomial.continuous_eval (p := g)).comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i)
    have hlim : Filter.Tendsto
        (fun k : ℕ ↦ eval (fun i ↦ stereoCircle σ (k : ℝ) i) g)
        Filter.atTop (𝓝 (eval (fun i ↦ southPole σ i) g)) :=
      hcont.continuousAt.tendsto.comp (tendsto_stereoCircle_atTop σ)
    rw [show (fun k : ℕ ↦ eval (fun i ↦ stereoCircle σ (k : ℝ) i) g) = fun _ ↦ 0 from
      funext fun k ↦ hgamma (k : ℝ)] at hlim
    exact (tendsto_const_nhds_iff.mp hlim).symm
  · obtain ⟨t, rfl⟩ := exists_stereoCircle_eq hpos hx hne
    exact hgamma t

private lemma natDegree_stereoClearedTerm_le
    (σ : Sphere (EuclideanSpace ℝ (Fin 2))) (g : MvPolynomial (Fin 2) ℝ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ (shiftPolyEquiv (fun i ↦ σ.center i) g).support) :
    (stereoClearedTerm σ g s).natDegree ≤ 2 * g.totalDegree - s 0 := by
  have hs_le : s 0 + s 1 ≤ g.totalDegree :=
    finsupp_fin2_sum_le (totalDegree_shiftPolyEquiv_le _ g) hs
  have d0 : (Polynomial.C ((shiftPolyEquiv (fun i ↦ σ.center i) g).coeff s)).natDegree ≤ 0 :=
    (Polynomial.natDegree_C _).le
  have d1 : ((Polynomial.C (2 * σ.radius) * Polynomial.X) ^ s 0).natDegree ≤ s 0 := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 * σ.radius)) (q := Polynomial.X)
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at h1
    nlinarith
  have d2 : ((Polynomial.C σ.radius * (1 - Polynomial.X ^ 2)) ^ s 1).natDegree ≤ 2 * s 1 := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h2 : (Polynomial.C σ.radius * (1 - Polynomial.X ^ 2)).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans <| by
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by rw [Polynomial.natDegree_one]; omega) (by rw [Polynomial.natDegree_X_pow]))
    nlinarith
  have d3 : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (g.totalDegree - s 0 - s 1)).natDegree ≤
      2 * (g.totalDegree - s 0 - s 1) := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h3 : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by rw [Polynomial.natDegree_one]; omega) (by rw [Polynomial.natDegree_X_pow]))
    nlinarith
  have dmul : (stereoClearedTerm σ g s).natDegree ≤
      0 + s 0 + 2 * s 1 + 2 * (g.totalDegree - s 0 - s 1) :=
    Polynomial.natDegree_mul_le.trans
      (add_le_add (Polynomial.natDegree_mul_le.trans
        (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add d0 d1)) d2)) d3)
  omega

private lemma natDegree_stereoClearedPoly_le (σ : Sphere (EuclideanSpace ℝ (Fin 2)))
    (g : MvPolynomial (Fin 2) ℝ) :
    (stereoClearedPoly σ g).natDegree ≤ 2 * g.totalDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hs ↦
    (natDegree_stereoClearedTerm_le σ g hs).trans (Nat.sub_le _ _)

private lemma coeff_two_mul_natDegree_stereoClearedPoly
    (σ : Sphere (EuclideanSpace ℝ (Fin 2))) (g : MvPolynomial (Fin 2) ℝ) :
    (stereoClearedPoly σ g).coeff (2 * g.totalDegree) =
      eval (fun i ↦ southPole σ i) g := by
  set g₀ := shiftPolyEquiv (fun i ↦ σ.center i) g
  set m := g.totalDegree
  have hg₀_deg : g₀.totalDegree ≤ m := totalDegree_shiftPolyEquiv_le _ g
  let y : Fin 2 → ℝ := ![0, -σ.radius]
  have hcoord : (fun i ↦ southPole σ i) = y + fun i ↦ σ.center i := by
    ext i; fin_cases i <;> simp [southPole, y, sub_eq_neg_add]
  have heval_g : eval (fun i ↦ southPole σ i) g = eval y g₀ := by
    rw [hcoord, ← eval_shiftPolyEquiv]
  rw [heval_g, eval_eq', stereoClearedPoly, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s 0 + s 1 ≤ m := finsupp_fin2_sum_le hg₀_deg hs
  rw [Polynomial.lcoeff_apply, Fin.prod_univ_two]
  dsimp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases hs0 : s 0 = 0
  · have hterm_eq : stereoClearedTerm σ g s =
        Polynomial.C (g₀.coeff s * (-σ.radius) ^ s 1) *
          ((Polynomial.X ^ 2 - 1) ^ s 1 * (Polynomial.X ^ 2 + 1) ^ (m - s 1)) := by
      dsimp only [stereoClearedTerm]
      rw [hs0, pow_zero, mul_one, Nat.sub_zero]
      have hfac1 : Polynomial.C σ.radius * (1 - Polynomial.X ^ 2) =
          Polynomial.C (-σ.radius) * (Polynomial.X ^ 2 - 1) := by rw [map_neg]; ring
      rw [hfac1, mul_pow, ← Polynomial.C_pow, add_comm (1 : Polynomial ℝ), Polynomial.C_mul]
      ring
    set Q : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ s 1 * (Polynomial.X ^ 2 + 1) ^ (m - s 1)
    have h1 : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).Monic :=
      Polynomial.monic_X_pow_sub_C 1 two_ne_zero
    have h2 : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).Monic :=
      Polynomial.monic_X_pow_add_C 1 two_ne_zero
    have hQ_deg : Q.natDegree = 2 * m := by
      rw [Polynomial.natDegree_mul (h1.pow (s 1)).ne_zero (h2.pow (m - s 1)).ne_zero,
        Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_pow_add_C]
      omega
    have hQ_coeff : Q.coeff (2 * m) = 1 :=
      hQ_deg ▸ ((h1.pow (s 1)).mul (h2.pow (m - s 1))).coeff_natDegree
    rw [hterm_eq, Polynomial.coeff_C_mul, hQ_coeff, mul_one]
    simp [hs0]
  · have hdeg_lt : (stereoClearedTerm σ g s).natDegree < 2 * m := by
      have hle := natDegree_stereoClearedTerm_le σ g hs
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
    simp [hs0]

/-- **Planar Circle Bézout Bound (`n = 2`)**: if a polynomial `g : MvPolynomial (Fin 2) ℝ` does
not vanish identically on a positive-radius circle `σ`, then the intersection of `σ` with the
zero locus of `g` is finite and has cardinality at most `2 * g.totalDegree`. -/
theorem card_inter_circle_zeroLocus_le
    {σ : Sphere (EuclideanSpace ℝ (Fin 2))} (hpos : 0 < σ.radius)
    {g : MvPolynomial (Fin 2) ℝ}
    (hnvan : ¬ ∀ x ∈ σ, eval (fun i ↦ x i) g = 0) :
    {x : EuclideanSpace ℝ (Fin 2) | x ∈ σ ∧ eval (fun i ↦ x i) g = 0}.Finite ∧
      {x : EuclideanSpace ℝ (Fin 2) | x ∈ σ ∧ eval (fun i ↦ x i) g = 0}.ncard ≤
        2 * g.totalDegree := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x ∈ σ ∧ eval (fun i ↦ x i) g = 0}
  by_cases hm0 : g.totalDegree = 0
  · set g₀ := shiftPolyEquiv (fun i ↦ σ.center i) g
    have hg₀_deg : g₀.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((totalDegree_shiftPolyEquiv_le _ g).trans hm0.le)
    have hg₀_const : ∀ y : Fin 2 → ℝ, eval y g₀ = g₀.coeff 0 := fun y ↦ by
      rw [eval_eq']
      have hsub0 : g₀.support ⊆ {0} := fun s hs ↦ by
        rw [Finset.mem_singleton]
        have hle := finsupp_fin2_sum_le hg₀_deg.le hs
        ext i; fin_cases i <;> simp <;> omega
      rw [Finset.sum_subset hsub0 (fun s _ hs ↦ by simp [notMem_support_iff.mp hs]),
        Finset.sum_singleton, Fin.prod_univ_two]
      simp
    have hconst : ∀ x : EuclideanSpace ℝ (Fin 2), eval (fun i ↦ x i) g = g₀.coeff 0 := fun x ↦ by
      rw [show (fun i ↦ x i) = (fun i ↦ x i - σ.center i) + fun i ↦ σ.center i from
        funext fun i ↦ (sub_add_cancel _ _).symm, ← eval_shiftPolyEquiv, hg₀_const]
    have hc_ne : g₀.coeff 0 ≠ 0 := fun h0 ↦ hnvan fun x _ ↦ by rw [hconst x, h0]
    have hS_empty : S = ∅ := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; rw [hconst x]; exact hc_ne
    rw [hS_empty]; simp
  · set P := stereoClearedPoly σ g
    have hP_ne : P ≠ 0 := stereoClearedPoly_ne_zero hpos hnvan
    have hP_deg : P.natDegree ≤ 2 * g.totalDegree := natDegree_stereoClearedPoly_le σ g
    let R : Set ℝ := {t : ℝ | P.IsRoot t}
    have hR_eq : R = (P.roots.toFinset : Set ℝ) := by
      ext t; simp [R, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    have hR_fin : R.Finite := hR_eq ▸ P.roots.toFinset.finite_toSet
    have hR_card : R.ncard ≤ P.natDegree := by
      rw [hR_eq, Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    have himg_fin : (stereoCircle σ '' R).Finite := hR_fin.image (stereoCircle σ)
    have himg_card : (stereoCircle σ '' R).ncard ≤ P.natDegree :=
      (Set.ncard_image_le hR_fin).trans hR_card
    have hroot : ∀ x ∈ S, x ≠ southPole σ → x ∈ stereoCircle σ '' R := by
      rintro x ⟨hxσ, hxg⟩ hsp
      obtain ⟨t, rfl⟩ := exists_stereoCircle_eq hpos hxσ hsp
      exact ⟨t, by change P.eval t = 0; rw [eval_stereoClearedPoly, hxg, mul_zero], rfl⟩
    have hsub_ins : S ⊆ insert (southPole σ) (stereoCircle σ '' R) := fun x hx ↦
      (eq_or_ne x (southPole σ)).elim (fun h ↦ h ▸ Set.mem_insert _ _)
        (fun h ↦ Set.mem_insert_of_mem _ (hroot x hx h))
    refine ⟨(himg_fin.insert (southPole σ)).subset hsub_ins, ?_⟩
    by_cases hsp_van : eval (fun i ↦ southPole σ i) g = 0
    · have hcoeff0 : P.coeff (2 * g.totalDegree) = 0 := by
        rw [coeff_two_mul_natDegree_stereoClearedPoly σ g, hsp_van]
      have hP_deg_lt : P.natDegree < 2 * g.totalDegree := lt_of_le_of_ne hP_deg fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hP_ne (by rw [Polynomial.leadingCoeff, heq, hcoeff0])
      calc S.ncard
          ≤ (insert (southPole σ) (stereoCircle σ '' R)).ncard :=
            Set.ncard_le_ncard hsub_ins (himg_fin.insert (southPole σ))
        _ ≤ (stereoCircle σ '' R).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ P.natDegree + 1 := Nat.add_le_add_right himg_card 1
        _ ≤ 2 * g.totalDegree := hP_deg_lt
    · have hsub_img : S ⊆ stereoCircle σ '' R :=
        fun x hx ↦ hroot x hx fun heq ↦ hsp_van (heq ▸ hx.2)
      exact (Set.ncard_le_ncard hsub_img himg_fin).trans (himg_card.trans hP_deg)

/-- In dimension `n = 2`, any finite collection `𝒞` of positive-radius circles with no three
mutually tangent circles at a common point is `(4 * D, D)`-non-degenerate for every `D ≥ 0`. -/
theorem isNonDegenerate_of_noThreeMutuallyTangent_fin2
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin 2)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) (hnt : NoThreeMutuallyTangent 𝒞)
    {D : ℝ} (hD : 0 ≤ D) :
    IsNonDegenerate 𝒞 (4 * D) D := by
  rw [isNonDegenerate_iff]
  refine ⟨hnt, fun σ hσ Γ hΓ ↦ ?_⟩
  rw [isAlgebraicSubvarietyOfDegree_iff] at hΓ
  rcases hΓ with ⟨hΓ_ssub, k, f, _, hf_deg, hf_eq⟩
  obtain ⟨x₀, hx₀σ, hx₀Γ⟩ := Set.exists_of_ssubset hΓ_ssub
  have hx₀_not_zero : (x₀ : Fin 2 → ℝ) ∉ TauCeti.affineZeroLocus f := by
    rw [← hf_eq] at hx₀Γ
    exact hx₀Γ
  rw [TauCeti.mem_affineZeroLocus] at hx₀_not_zero
  push Not at hx₀_not_zero
  obtain ⟨i₀, hi₀⟩ := hx₀_not_zero
  have hnvan : ¬ ∀ x ∈ σ, eval (fun j ↦ x j) (f i₀) = 0 := fun h ↦ hi₀ (h x₀ hx₀σ)
  obtain ⟨hfin_g, hcard_g⟩ := card_inter_circle_zeroLocus_le (hpos σ hσ) hnvan
  have hsub : {x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x} ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x ∈ σ ∧ eval (fun j ↦ x j) (f i₀) = 0} := by
    intro x ⟨hxΓ, _⟩
    refine ⟨hΓ_ssub.1 hxΓ, ?_⟩
    rw [← hf_eq] at hxΓ
    exact (TauCeti.mem_affineZeroLocus.mp hxΓ) i₀
  have hcard_le :
      {x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.ncard ≤ 2 * (f i₀).totalDegree :=
    (Set.ncard_le_ncard hsub hfin_g).trans hcard_g
  have hdeg_single : (f i₀).totalDegree ≤ ∏ i : Fin k, max 1 (f i).totalDegree := by
    refine (le_max_right 1 (f i₀).totalDegree).trans ?_
    exact Finset.single_le_prod (fun i _ ↦ le_max_left 1 (f i).totalDegree)
      (Finset.mem_univ i₀)
  have hdeg_real : ((f i₀).totalDegree : ℝ) ≤ 2 * D :=
    (Nat.cast_le.mpr hdeg_single).trans hf_deg
  by_cases hdeg0 : (f i₀).totalDegree = 0
  · have hcard0 : {x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.ncard = 0 := by omega
    rw [hcard0, Nat.cast_zero]
    exact mul_nonneg (by norm_num) hD
  · have hcard_real :
        ({x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.ncard : ℝ) ≤
          2 * ((f i₀).totalDegree : ℝ) := by
      exact_mod_cast hcard_le
    linarith

end PlanarCircleBezout

end Papers.arxiv_2301_06414

end
