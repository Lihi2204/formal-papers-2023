module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13667.ManyBodyAlgebra
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# General `A`-Body Asymmetric Calogero-like Model (`Section 4.1`)

Formalization of Section 4.1 of M. Znojil, *Calogero-like model without rearrangement symmetry*
(`arXiv:2312.13667v1`), building on `ManyBodyAlgebra`:

1. `Papers.arxiv_2312_13667.calogeroOperatorApply_jastrowGaussianGroundState` and
   `calogeroOperatorApply_manyBodyRadialEigenfun`: exact translation-invariant ground- and
   excited-state eigenvalue equations across the entire open Weyl chamber `openWeylChamber a`
   (without requiring a center-of-mass-free hyperplane restriction).
2. `Papers.arxiv_2312_13667.theorem_five_manyBody_asymmetric_solvable`
   (`Theorem 5`, `Eq. (21)`–`(22)`): exact solvability and `A!`-fold linear
   independence of the `A!`-parametric asymmetric Calogero Hamiltonian for arbitrary `A ≥ 2`.
3. `Papers.arxiv_2312_13667.HasUniformInnerWallCoupling`,
   `theorem_six_inner_boundary_uniformity` (`Theorem 6`), and
   `parityChamberColoring_flips_across_wall`: equivalence between inner-boundary coupling
   uniformity and the solvable direct-sum Hamiltonian, plus universal parity 2-coloring.
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators
open MeasureTheory Set

/-! ### 1. Second Coordinate Derivatives of `Ψ_0^{(a)}` and Exact Eigenvalue Equations -/

private lemma hasDerivAt_logDeriv {A : ℕ} (ω ℓ : ℝ) {x : Fin A → ℝ}
    (hinj : Function.Injective x) (m : Fin A) :
    HasDerivAt
      (fun t => (ℓ + 1) * (∑ j ∈ Finset.univ.erase m,
        (Function.update x m t m - Function.update x m t j)⁻¹) -
        manyBodyOscScale A ω *
          (Function.update x m t m - (∑ r : Fin A, Function.update x m t r) / (A : ℝ)))
      (-(ℓ + 1) * (∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
        manyBodyOscScale A ω * (1 - 1 / (A : ℝ)))
      (x m) := by
  let β := manyBodyOscScale A ω
  let sm := ∑ r ∈ Finset.univ.erase m, x r
  have hfn_eq :
      (fun t => (ℓ + 1) * (∑ j ∈ Finset.univ.erase m,
        (Function.update x m t m - Function.update x m t j)⁻¹) -
        β * (Function.update x m t m - (∑ r : Fin A, Function.update x m t r) / (A : ℝ))) =
      fun t => (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, (t - x j)⁻¹) -
        β * ((1 - 1 / (A : ℝ)) * t - sm / (A : ℝ)) := by
    ext t
    simp only [Function.update_self]
    have hsum_lin : ∑ r : Fin A, Function.update x m t r = t + sm := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hinv : ∑ j ∈ Finset.univ.erase m, (t - Function.update x m t j)⁻¹ =
        ∑ j ∈ Finset.univ.erase m, (t - x j)⁻¹ :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hinv, hsum_lin]; ring
  rw [hfn_eq]
  have hterm : ∀ j ∈ Finset.univ.erase m,
      HasDerivAt (fun t : ℝ => (t - x j)⁻¹) (-((x m - x j) ^ 2)⁻¹) (x m) := by
    intro j hj
    have hne : x m - x j ≠ 0 := sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1.symm)
    have hd : HasDerivAt (fun t : ℝ => t - x j) 1 (x m) := by
      simpa using (hasDerivAt_id (x m)).sub_const (x j)
    refine (hd.inv hne).congr_deriv ?_
    ring
  have hsum_d : HasDerivAt (fun t => ∑ j ∈ Finset.univ.erase m, (t - x j)⁻¹)
      (∑ j ∈ Finset.univ.erase m, -((x m - x j) ^ 2)⁻¹) (x m) := by
    convert HasDerivAt.sum hterm using 1
    ext t; simp
  have hd_lin : HasDerivAt (fun t : ℝ => β * ((1 - 1 / (A : ℝ)) * t - sm / (A : ℝ)))
      (β * (1 - 1 / (A : ℝ))) (x m) := by
    have ha : HasDerivAt (fun t : ℝ => (1 - 1 / (A : ℝ)) * t - sm / (A : ℝ))
        (1 - 1 / (A : ℝ)) (x m) := by
      simpa using ((hasDerivAt_id (x m)).const_mul (1 - 1 / (A : ℝ))).sub_const (sm / (A : ℝ))
    exact ha.const_mul β
  convert (hsum_d.const_mul (ℓ + 1)).sub hd_lin using 1
  simp only [Finset.mul_sum, β]; ring

private lemma hasDerivAt_deriv_jastrowGround {A : ℕ} (hA : 1 ≤ A) (ω ℓ : ℝ)
    (a : Equiv.Perm (Fin A)) {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) (m : Fin A) :
    HasDerivAt (deriv (fun t => jastrowGaussianGroundState ω ℓ a (Function.update x m t)))
      ((((ℓ + 1) * (∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) -
          manyBodyOscScale A ω * (x m - (∑ r : Fin A, x r) / (A : ℝ))) ^ 2 -
        (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
        manyBodyOscScale A ω * (1 - 1 / (A : ℝ))) *
        jastrowGaussianGroundState ω ℓ a x) (x m) := by
  let β := manyBodyOscScale A ω
  let logDeriv : (Fin A → ℝ) → Fin A → ℝ := fun y k =>
    (ℓ + 1) * (∑ j ∈ Finset.univ.erase k, (y k - y j)⁻¹) -
      β * (y k - (∑ r : Fin A, y r) / (A : ℝ))
  have hinj : Function.Injective x := injective_of_mem_openWeylChamber hx
  have hev :
      deriv (fun t => jastrowGaussianGroundState ω ℓ a (Function.update x m t)) =ᶠ[nhds (x m)]
        fun t => logDeriv (Function.update x m t) m *
          jastrowGaussianGroundState ω ℓ a (Function.update x m t) := by
    filter_upwards [mem_nhds_update_openWeylChamber a hx m] with t ht
    have hdt := hasDerivAt_jastrowGround hA ω ℓ a ht m
    simpa [Function.update_self, Function.update_idem, logDeriv, β] using hdt.deriv
  have hprod := (hasDerivAt_logDeriv ω ℓ hinj m).mul (hasDerivAt_jastrowGround hA ω ℓ a hx m)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.update_eq_self]; ring

private lemma iteratedDeriv_two_jastrowGround {A : ℕ} (hA : 1 ≤ A) (ω ℓ : ℝ)
    (a : Equiv.Perm (Fin A)) {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) (m : Fin A) :
    iteratedDeriv 2 (fun t => jastrowGaussianGroundState ω ℓ a (Function.update x m t)) (x m) =
      ((((ℓ + 1) * (∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) -
          manyBodyOscScale A ω * (x m - (∑ r : Fin A, x r) / (A : ℝ))) ^ 2 -
        (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
        manyBodyOscScale A ω * (1 - 1 / (A : ℝ))) *
        jastrowGaussianGroundState ω ℓ a x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_jastrowGround hA ω ℓ a hx m).deriv

/-- Exact ground-state eigenvalue equation for `Ψ_0^{(a)}` everywhere on `openWeylChamber a`
(`Section 4.1`, translation-invariant without requiring zero center of mass). -/
theorem calogeroOperatorApply_jastrowGaussianGroundState {A : ℕ} (ω ℓ : ℝ)
    {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) :
    calogeroOperatorApply ω (calogeroCoupling ℓ) (jastrowGaussianGroundState ω ℓ a) x =
      manyBodyGroundEnergy A ω ℓ * jastrowGaussianGroundState ω ℓ a x := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · rw [calogeroOperatorApply_def, coordLaplacian_def, symmetricCalogeroPotential_def,
      manyBodyGroundEnergy_def, manyBodyOscScale_def]
    simp
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  let β := manyBodyOscScale A ω
  let g₀ := jastrowGaussianGroundState ω ℓ a x
  let xbar := (∑ r : Fin A, x r) / (A : ℝ)
  have hinj : Function.Injective x := injective_of_mem_openWeylChamber hx
  let logDeriv : (Fin A → ℝ) → Fin A → ℝ := fun y m =>
    (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹) -
      β * (y m - (∑ r : Fin A, y r) / (A : ℝ))
  have hsum_sq_log :
      ∑ m : Fin A, logDeriv x m ^ 2 =
        (ℓ + 1) ^ 2 * (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
          β * (ℓ + 1) * (A : ℝ) * ((A : ℝ) - 1) +
          β ^ 2 * relSqNorm x := by
    have hexp1 : ∀ m : Fin A,
        logDeriv x m ^ 2 =
          (ℓ + 1) ^ 2 * (∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) ^ 2 -
            2 * β * (ℓ + 1) * ((x m - xbar) * ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) +
            β ^ 2 * (x m - xbar) ^ 2 := fun m => by
      dsimp only [logDeriv, xbar]; ring
    have hsq_split : ∀ m : Fin A,
        (∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) ^ 2 =
          (∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) +
            (∑ j ∈ Finset.univ.erase m, ∑ k ∈ (Finset.univ.erase m).erase j,
              1 / ((x m - x j) * (x m - x k))) := by
      intro m
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase (Finset.univ.erase m) _ hj]
      congr 1
      · rw [← sq, inv_pow]
      · exact Finset.sum_congr rfl fun k _ => by rw [one_div, mul_inv, mul_comm]
    have hoff0 := sum_off_diag_inv_prod_eq_zero hinj
    have hpair_x := sum_inv_sub_rel_mul_eq_half_choose hinj xbar
    have h1 :
        ∑ m : Fin A, (∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) ^ 2 =
          ∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹ := by
      simp only [hsq_split, Finset.sum_add_distrib, hoff0, add_zero]
    have h2 :
        ∑ m : Fin A, logDeriv x m ^ 2 =
          (ℓ + 1) ^ 2 * (∑ m : Fin A, (∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) ^ 2) -
            2 * β * (ℓ + 1) *
              (∑ m : Fin A, (x m - xbar) * ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) +
            β ^ 2 * (∑ m : Fin A, (x m - xbar) ^ 2) := by
      simp only [hexp1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h2, h1, hpair_x, ← relSqNorm_eq_sum_sub_mean hA]; ring
  have hinv_pair :
      ((ℓ + 1) ^ 2 - (ℓ + 1)) * (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) =
        ∑ i : Fin A, ∑ j ∈ Finset.Ioi i, pairInverseSqTerm (calogeroCoupling ℓ) (x i) (x j) := by
    rw [sum_erase_inv_sq_eq_two_mul_pairs]
    simp only [pairInverseSqTerm_def, calogeroCoupling_def, div_eq_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hβ_sq : β ^ 2 = ((A : ℝ) / 8) * ω ^ 2 := by
    rw [show β = manyBodyOscScale A ω from rfl, manyBodyOscScale_def, div_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg A), mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hconst_sum : ∑ _m : Fin A, β * (1 - 1 / (A : ℝ)) = β * ((A : ℝ) - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hA0]
  have hlap :
      coordLaplacian (jastrowGaussianGroundState ω ℓ a) x =
        (symmetricCalogeroPotential ω (calogeroCoupling ℓ) x - manyBodyGroundEnergy A ω ℓ) *
          g₀ := by
    have hcoord :
        coordLaplacian (jastrowGaussianGroundState ω ℓ a) x =
          (∑ m : Fin A, (logDeriv x m ^ 2 -
            (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
            β * (1 - 1 / (A : ℝ)))) * g₀ := by
      rw [coordLaplacian_def]
      simp only [iteratedDeriv_two_jastrowGround hA ω ℓ a hx, ← Finset.sum_mul, logDeriv, g₀, β]
    rw [hcoord]; congr 1
    have hsum_terms :
        ∑ m : Fin A, (logDeriv x m ^ 2 -
            (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
            β * (1 - 1 / (A : ℝ))) =
          (∑ m : Fin A, logDeriv x m ^ 2) -
            (ℓ + 1) * (∑ m : Fin A, ∑ j ∈ Finset.univ.erase m, ((x m - x j) ^ 2)⁻¹) -
            β * ((A : ℝ) - 1) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hconst_sum]
    have hpot :
        symmetricCalogeroPotential ω (calogeroCoupling ℓ) x =
          ((A : ℝ) / 8) * ω ^ 2 * relSqNorm x +
            ∑ i : Fin A, ∑ j ∈ Finset.Ioi i,
              pairInverseSqTerm (calogeroCoupling ℓ) (x i) (x j) := by
      rw [symmetricCalogeroPotential_def]
      simp only [Finset.sum_add_distrib, sum_pairHarmonicTerm_eq_relSqNorm hA]
    rw [hsum_terms, hsum_sq_log, hpot, ← hinv_pair, ← hβ_sq, manyBodyGroundEnergy_def]
    change _ = _; dsimp only [β]; ring
  rw [calogeroOperatorApply_def]
  simp only [hlap, g₀]; ring

/-- Exact excited-state eigenvalue equation for `Ψ_k^{(a)}` (`k ∈ ℕ`) everywhere on
`openWeylChamber a` (`Section 4.1`), proved via `Polynomial.genLaguerre_ode`. -/
theorem calogeroOperatorApply_manyBodyRadialEigenfun {A : ℕ} (ω ℓ : ℝ)
    {a : Equiv.Perm (Fin A)} (k : ℕ) {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) :
    calogeroOperatorApply ω (calogeroCoupling ℓ) (manyBodyRadialEigenfun ω ℓ a k) x =
      manyBodyRadialEnergy A ω ℓ k * manyBodyRadialEigenfun ω ℓ a k x := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · rw [calogeroOperatorApply_def, coordLaplacian_def, symmetricCalogeroPotential_def,
      manyBodyRadialEnergy_def, manyBodyGroundEnergy_def, manyBodyOscScale_def]
    simp
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  let β := manyBodyOscScale A ω
  let αA := manyBodyLaguerreParam A ℓ
  let L : Polynomial ℝ := Polynomial.genLaguerre ℝ αA k
  have hinj : Function.Injective x := injective_of_mem_openWeylChamber hx
  let logDeriv : (Fin A → ℝ) → Fin A → ℝ := fun y m =>
    (ℓ + 1) * (∑ j ∈ Finset.univ.erase m, (y m - y j)⁻¹) -
      β * (y m - (∑ r : Fin A, y r) / (A : ℝ))
  have hd1_P : ∀ (P : Polynomial ℝ) (y : Fin A → ℝ) (m : Fin A),
      HasDerivAt (fun t => P.eval (β * relSqNorm (Function.update y m t)))
        (P.derivative.eval (β * relSqNorm y) *
          (2 * β * (y m - (∑ r : Fin A, y r) / (A : ℝ)))) (y m) := by
    intro P y m
    have harg : HasDerivAt (fun t => β * relSqNorm (Function.update y m t))
        (2 * β * (y m - (∑ r : Fin A, y r) / (A : ℝ))) (y m) := by
      convert (hasDerivAt_relSqNorm hA y m).const_mul β using 1
      ring
    have hcomp := (P.hasDerivAt (β * relSqNorm (Function.update y m (y m)))).comp (y m) harg
    simpa [Function.comp_def, Function.update_eq_self] using hcomp
  have hd2_full : ∀ m : Fin A,
      iteratedDeriv 2 (fun t => manyBodyRadialEigenfun ω ℓ a k (Function.update x m t)) (x m) =
        iteratedDeriv 2 (fun t => jastrowGaussianGroundState ω ℓ a (Function.update x m t)) (x m) *
          L.eval (β * relSqNorm x) +
        jastrowGaussianGroundState ω ℓ a x *
          (2 * logDeriv x m *
              (L.derivative.eval (β * relSqNorm x) *
                (2 * β * (x m - (∑ r : Fin A, x r) / (A : ℝ)))) +
            (L.derivative.derivative.eval (β * relSqNorm x) *
                (2 * β * (x m - (∑ r : Fin A, x r) / (A : ℝ))) ^ 2 +
              L.derivative.eval (β * relSqNorm x) * (2 * β * (1 - 1 / (A : ℝ))))) := by
    intro m
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev_d1 :
        deriv (fun t => manyBodyRadialEigenfun ω ℓ a k (Function.update x m t)) =ᶠ[nhds (x m)]
          fun t =>
            deriv (fun u => jastrowGaussianGroundState ω ℓ a (Function.update x m u)) t *
              L.eval (β * relSqNorm (Function.update x m t)) +
            jastrowGaussianGroundState ω ℓ a (Function.update x m t) *
              (L.derivative.eval (β * relSqNorm (Function.update x m t)) *
                (2 * β * (Function.update x m t m -
                  (∑ r : Fin A, Function.update x m t r) / (A : ℝ)))) := by
      filter_upwards [mem_nhds_update_openWeylChamber a hx m] with t ht
      have hg_t : HasDerivAt (fun u => jastrowGaussianGroundState ω ℓ a (Function.update x m u))
          (logDeriv (Function.update x m t) m *
            jastrowGaussianGroundState ω ℓ a (Function.update x m t)) t := by
        simpa [Function.update_self, Function.update_idem, logDeriv, β] using
          hasDerivAt_jastrowGround hA ω ℓ a ht m
      have hP_t : HasDerivAt (fun u => L.eval (β * relSqNorm (Function.update x m u)))
          (L.derivative.eval (β * relSqNorm (Function.update x m t)) *
            (2 * β * (Function.update x m t m -
              (∑ r : Fin A, Function.update x m t r) / (A : ℝ)))) t := by
        simpa [Function.update_self, Function.update_idem] using hd1_P L (Function.update x m t) m
      have hfn_t : (fun u => manyBodyRadialEigenfun ω ℓ a k (Function.update x m u)) =
          fun u => jastrowGaussianGroundState ω ℓ a (Function.update x m u) *
            L.eval (β * relSqNorm (Function.update x m u)) := by
        ext u; rw [manyBodyRadialEigenfun_def]
      rw [hfn_t, hg_t.deriv]
      exact (hg_t.mul hP_t).deriv
    rw [hev_d1.deriv_eq]
    have hd_P'_term :
        HasDerivAt
          (fun t => L.derivative.eval (β * relSqNorm (Function.update x m t)) *
            (2 * β * (Function.update x m t m -
              (∑ r : Fin A, Function.update x m t r) / (A : ℝ))))
          (L.derivative.derivative.eval (β * relSqNorm x) *
              (2 * β * (x m - (∑ r : Fin A, x r) / (A : ℝ))) ^ 2 +
            L.derivative.eval (β * relSqNorm x) * (2 * β * (1 - 1 / (A : ℝ)))) (x m) := by
      let sm := ∑ r ∈ Finset.univ.erase m, x r
      have hfn_u :
          (fun t => 2 * β * (Function.update x m t m -
            (∑ r : Fin A, Function.update x m t r) / (A : ℝ))) =
          fun t => 2 * β * ((1 - 1 / (A : ℝ)) * t - sm / (A : ℝ)) := by
        ext t
        have hsum_lin : ∑ r : Fin A, Function.update x m t r = t + sm := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
          congr 1; exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        rw [Function.update_self, hsum_lin]; ring
      have h2 :
          HasDerivAt (fun t => 2 * β * (Function.update x m t m -
              (∑ r : Fin A, Function.update x m t r) / (A : ℝ)))
            (2 * β * (1 - 1 / (A : ℝ))) (x m) := by
        rw [hfn_u]
        have ha : HasDerivAt (fun t : ℝ => (1 - 1 / (A : ℝ)) * t - sm / (A : ℝ))
            (1 - 1 / (A : ℝ)) (x m) := by
          simpa using ((hasDerivAt_id (x m)).const_mul (1 - 1 / (A : ℝ))).sub_const (sm / (A : ℝ))
        exact ha.const_mul (2 * β)
      convert (hd1_P L.derivative x m).mul h2 using 1
      simp only [Function.update_eq_self]; ring
    have htotal := ((hasDerivAt_deriv_jastrowGround hA ω ℓ a hx m).mul (hd1_P L x m)).add
      ((hasDerivAt_jastrowGround hA ω ℓ a hx m).mul hd_P'_term)
    have hd_g0 : deriv (fun t => jastrowGaussianGroundState ω ℓ a (Function.update x m t)) (x m) =
        logDeriv x m * jastrowGaussianGroundState ω ℓ a x :=
      (hasDerivAt_jastrowGround hA ω ℓ a hx m).deriv
    convert htotal.deriv using 1
    rw [hd_g0, iteratedDeriv_two_jastrowGround hA ω ℓ a hx m]
    simp only [Function.update_eq_self, logDeriv, β]; ring
  have hlag_ode :
      (β * relSqNorm x) * L.derivative.derivative.eval (β * relSqNorm x) +
        (αA + 1 - β * relSqNorm x) * L.derivative.eval (β * relSqNorm x) +
        (k : ℝ) * L.eval (β * relSqNorm x) = 0 := by
    simpa [L] using congrArg (fun P : Polynomial ℝ => P.eval (β * relSqNorm x))
      (Polynomial.genLaguerre_ode ℝ αA k)
  let xbar := (∑ r : Fin A, x r) / (A : ℝ)
  have hcross_sum :
      ∑ m : Fin A,
        (2 * logDeriv x m * (L.derivative.eval (β * relSqNorm x) * (2 * β * (x m - xbar))) +
          (L.derivative.derivative.eval (β * relSqNorm x) * (2 * β * (x m - xbar)) ^ 2 +
            L.derivative.eval (β * relSqNorm x) * (2 * β * (1 - 1 / (A : ℝ))))) =
      -(4 * β * (k : ℝ)) * L.eval (β * relSqNorm x) := by
    have h1 :
        ∑ m : Fin A, logDeriv x m * (x m - xbar) =
          (ℓ + 1) * ((A : ℝ) * ((A : ℝ) - 1) / 2) - β * relSqNorm x := by
      have hterm1 : ∀ m : Fin A,
          logDeriv x m * (x m - xbar) =
            (ℓ + 1) * ((x m - xbar) * ∑ j ∈ Finset.univ.erase m, (x m - x j)⁻¹) -
              β * (x m - xbar) ^ 2 := fun m => by
        dsimp only [logDeriv, xbar]; ring
      simp only [hterm1, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_inv_sub_rel_mul_eq_half_choose hinj xbar]
      dsimp only [xbar]; rw [← relSqNorm_eq_sum_sub_mean hA]
    have h2 : ∑ m : Fin A, (2 * β * (x m - xbar)) ^ 2 = 4 * β * (β * relSqNorm x) := by
      have hterm2 : ∀ m : Fin A, (2 * β * (x m - xbar)) ^ 2 = (4 * β ^ 2) * (x m - xbar) ^ 2 :=
        fun m => by ring
      simp_rw [hterm2, ← Finset.mul_sum]
      dsimp only [xbar]; rw [← relSqNorm_eq_sum_sub_mean hA]; ring
    have h3 : ∑ _m : Fin A, (2 * β * (1 - 1 / (A : ℝ))) = 2 * β * ((A : ℝ) - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hA0]
    have hsplit_sum :
        ∑ m : Fin A,
          (2 * logDeriv x m * (L.derivative.eval (β * relSqNorm x) * (2 * β * (x m - xbar))) +
            (L.derivative.derivative.eval (β * relSqNorm x) * (2 * β * (x m - xbar)) ^ 2 +
              L.derivative.eval (β * relSqNorm x) * (2 * β * (1 - 1 / (A : ℝ))))) =
        4 * β * L.derivative.eval (β * relSqNorm x) * (∑ m : Fin A, logDeriv x m * (x m - xbar)) +
          L.derivative.derivative.eval (β * relSqNorm x) *
            (∑ m : Fin A, (2 * β * (x m - xbar)) ^ 2) +
          L.derivative.eval (β * relSqNorm x) * (∑ _m : Fin A, (2 * β * (1 - 1 / (A : ℝ)))) := by
      simp only [Finset.sum_add_distrib, ← add_assoc]
      congr 1
      · congr 1
        · conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        · rw [← Finset.mul_sum]
      · rw [← Finset.mul_sum]
    rw [hsplit_sum, h1, h2, h3]
    have halg :
        4 * β * L.derivative.eval (β * relSqNorm x) *
            ((ℓ + 1) * ((A : ℝ) * ((A : ℝ) - 1) / 2) - β * relSqNorm x) +
          L.derivative.derivative.eval (β * relSqNorm x) * (4 * β * (β * relSqNorm x)) +
          L.derivative.eval (β * relSqNorm x) * (2 * β * ((A : ℝ) - 1)) =
        4 * β * ((β * relSqNorm x) * L.derivative.derivative.eval (β * relSqNorm x) +
          (αA + 1 - β * relSqNorm x) * L.derivative.eval (β * relSqNorm x)) := by
      rw [show αA = manyBodyLaguerreParam A ℓ from rfl, manyBodyLaguerreParam_def]; ring
    rw [halg]
    have hode_mul :
        4 * β * ((β * relSqNorm x) * L.derivative.derivative.eval (β * relSqNorm x) +
          (αA + 1 - β * relSqNorm x) * L.derivative.eval (β * relSqNorm x)) =
        4 * β * (-(k : ℝ) * L.eval (β * relSqNorm x)) := by congr 1; linarith
    rw [hode_mul]; ring
  have hground := calogeroOperatorApply_jastrowGaussianGroundState ω ℓ hx
  have hlap_g : coordLaplacian (jastrowGaussianGroundState ω ℓ a) x =
      (symmetricCalogeroPotential ω (calogeroCoupling ℓ) x - manyBodyGroundEnergy A ω ℓ) *
        jastrowGaussianGroundState ω ℓ a x := by
    rw [calogeroOperatorApply_def] at hground; linarith
  have hlap_full :
      coordLaplacian (manyBodyRadialEigenfun ω ℓ a k) x =
        coordLaplacian (jastrowGaussianGroundState ω ℓ a) x * L.eval (β * relSqNorm x) +
          jastrowGaussianGroundState ω ℓ a x * (-(4 * β * (k : ℝ)) * L.eval (β * relSqNorm x)) := by
    conv_lhs => rw [coordLaplacian_def]
    simp only [hd2_full, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, xbar,
      hcross_sum]
    conv_rhs => rw [coordLaplacian_def]
  have hpot_id :
      symmetricCalogeroPotential ω (calogeroCoupling ℓ) x * manyBodyRadialEigenfun ω ℓ a k x =
        (symmetricCalogeroPotential ω (calogeroCoupling ℓ) x *
          jastrowGaussianGroundState ω ℓ a x) * L.eval (β * relSqNorm x) := by
    rw [manyBodyRadialEigenfun_def]; ring
  rw [calogeroOperatorApply_def, hlap_full, hlap_g, hpot_id, manyBodyRadialEigenfun_def,
    manyBodyRadialEnergy_def]
  change _ = _; dsimp only [β, αA, L]; ring

/-! ### 2. `Theorem 5`: Exact Solvability and `A!`-Fold Independence -/

private lemma linearIndependent_chamber_mul_poly {A : ℕ} (hA : 2 ≤ A) (ω : ℝ)
    (ℓ : Equiv.Perm (Fin A) → ℝ) (P : Equiv.Perm (Fin A) → Polynomial ℝ)
    (hP_ne : ∀ a : Equiv.Perm (Fin A), P a ≠ 0)
    (hP_zero : ∀ a : Equiv.Perm (Fin A), (P a).eval 0 ≠ 0) :
    LinearIndependent ℝ
      (fun a : Equiv.Perm (Fin A) => fun x : Fin A → ℝ =>
        jastrowGaussianGroundState ω (ℓ a) a x *
          (P a).eval (manyBodyOscScale A ω * relSqNorm x)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  obtain ⟨x, hx_open⟩ := openWeylChamber_nonempty a
  by_cases hga : g a = 0
  · exact hga
  · exfalso
    have hsum_pos : 0 < relSqNorm x := relSqNorm_pos_of_mem_openWeylChamber hA hx_open
    have hroot_all : ∀ t : ℝ, 0 < t →
        (P a).eval (manyBodyOscScale A ω * (t ^ 2 * relSqNorm x)) = 0 := by
      intro t ht
      have htx : t • x ∈ openWeylChamber a := by
        intro i j hij
        simpa [Pi.smul_apply, smul_eq_mul] using mul_lt_mul_of_pos_left (hx_open i j hij) ht
      have heval_t := congrFun hg (t • x)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval_t
      rw [Finset.sum_eq_single a] at heval_t
      · have hbase_t : 0 < jastrowGaussianGroundState ω (ℓ a) a (t • x) :=
          jastrowGaussianGroundState_pos_of_mem ω (ℓ a) htx
        have hmul0 : g a * (jastrowGaussianGroundState ω (ℓ a) a (t • x) *
            (P a).eval (manyBodyOscScale A ω * (t ^ 2 * relSqNorm x))) = 0 := by
          simpa [relSqNorm_smul] using heval_t
        rcases mul_eq_zero.mp hmul0 with hga0 | hprod0
        · exact False.elim (hga hga0)
        · rcases mul_eq_zero.mp hprod0 with hb0 | hP0
          · linarith
          · exact hP0
      · intro b _ hba
        have hnot_t : t • x ∉ openWeylChamber b :=
          Set.disjoint_left.mp (disjoint_openWeylChamber hba.symm) htx
        simp [jastrowGaussianGroundState_eq_zero_of_notMem ω (ℓ b) hnot_t]
      · intro ha_mem
        exact False.elim (ha_mem (Finset.mem_univ a))
    by_cases hscale : manyBodyOscScale A ω = 0
    · have h0 := hroot_all 1 zero_lt_one
      simp only [hscale, zero_mul] at h0
      exact hP_zero a h0
    · have hinf : Set.Infinite (Set.Ioi (0 : ℝ)) := Set.Ioi_infinite 0
      have hinj_quad :
          Set.InjOn (fun t : ℝ => manyBodyOscScale A ω * (t ^ 2 * relSqNorm x))
            (Set.Ioi (0 : ℝ)) := by
        intro t₁ ht₁ t₂ ht₂ heq_t
        have hsq_eq : t₁ ^ 2 = t₂ ^ 2 := by
          have h1 := mul_left_cancel₀ hscale heq_t
          exact mul_right_cancel₀ (ne_of_gt hsum_pos) h1
        nlinarith [Set.mem_Ioi.mp ht₁, Set.mem_Ioi.mp ht₂]
      have hroots_inf : ((P a).roots.toFinset : Set ℝ).Infinite := by
        refine (hinf.image hinj_quad).mono ?_
        rintro _ ⟨t, ht, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq,
          Polynomial.IsRoot.def]
        exact ⟨hP_ne a, hroot_all t ht⟩
      exact hroots_inf (Finset.finite_toSet _)

/-- **`Theorem 5` (`\label{Atheo}`, `Eq. (21)`–`(22)`)**: For every `A ≥ 2` and every choice of
chamber couplings `C : Equiv.Perm (Fin A) → ℝ` with `C a > -1/4`, the `A!`-parametric
Weyl-chamber-dependent Calogero Hamiltonian `asymmetricCalogeroOperatorApply ω C` decomposes
into `A!` decoupled chamber-restricted Calogero subsystems, each possessing an infinite ladder of
exact single-chamber eigenfunctions `manyBodyRadialEigenfun ω (angularParam (C a)) a k` (`k ∈ ℕ`)
supported exclusively on `openWeylChamber a` with closed-form energies
`manyBodyRadialEnergy A ω (angularParam (C a)) k`. Moreover, for fixed `k` these `A!`
eigenfunctions are linearly independent, and when `C` is constant they recover the `A!`-fold
degenerate symmetric `A`-body Calogero spectrum. -/
theorem theorem_five_manyBody_asymmetric_solvable {A : ℕ} (hA : 2 ≤ A) (ω : ℝ)
    (C : Equiv.Perm (Fin A) → ℝ) (hC : ∀ a : Equiv.Perm (Fin A), -(1 / 4 : ℝ) < C a) :
    (∀ (a : Equiv.Perm (Fin A)) (k : ℕ) {x : Fin A → ℝ},
      x ∈ openWeylChamber a →
      asymmetricCalogeroOperatorApply ω C
        (manyBodyRadialEigenfun ω (angularParam (C a)) a k) x =
        manyBodyRadialEnergy A ω (angularParam (C a)) k *
          manyBodyRadialEigenfun ω (angularParam (C a)) a k x) ∧
    (∀ (a b : Equiv.Perm (Fin A)) (k : ℕ) {x : Fin A → ℝ},
      a ≠ b → x ∈ openWeylChamber b →
      manyBodyRadialEigenfun ω (angularParam (C a)) a k x = 0) ∧
    (∀ k : ℕ, LinearIndependent ℝ
      (fun a : Equiv.Perm (Fin A) => manyBodyRadialEigenfun ω (angularParam (C a)) a k)) ∧
    (∀ (C₀ : ℝ), C = (fun _ => C₀) →
      ∀ (a b : Equiv.Perm (Fin A)) (k : ℕ),
        manyBodyRadialEnergy A ω (angularParam (C a)) k =
          manyBodyRadialEnergy A ω (angularParam (C b)) k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a k x hx
    rw [asymmetricCalogeroOperatorApply_eq_on_chamber ω C _ hx]
    have hcoup : calogeroCoupling (angularParam (C a)) = C a :=
      calogeroCoupling_angularParam (le_of_lt (hC a))
    simpa only [hcoup] using
      calogeroOperatorApply_manyBodyRadialEigenfun ω (angularParam (C a)) k hx
  · intro a b k x hab hxb
    have hnot : x ∉ openWeylChamber a :=
      Set.disjoint_left.mp (disjoint_openWeylChamber hab.symm) hxb
    exact manyBodyRadialEigenfun_eq_zero_of_notMem ω (angularParam (C a)) hnot
  · intro k
    have hfun :
        (fun a : Equiv.Perm (Fin A) => manyBodyRadialEigenfun ω (angularParam (C a)) a k) =
          fun a => fun x : Fin A → ℝ =>
            jastrowGaussianGroundState ω (angularParam (C a)) a x *
              (Polynomial.genLaguerre ℝ (manyBodyLaguerreParam A (angularParam (C a))) k).eval
                (manyBodyOscScale A ω * relSqNorm x) := by
      ext a x; exact manyBodyRadialEigenfun_def ω (angularParam (C a)) a k x
    rw [hfun]
    refine linearIndependent_chamber_mul_poly hA ω (fun a => angularParam (C a))
      (fun a => Polynomial.genLaguerre ℝ (manyBodyLaguerreParam A (angularParam (C a))) k)
      (fun a => Polynomial.genLaguerre_ne_zero (K := ℝ) _ k) ?_
    intro a hzero
    have hα : -1 < manyBodyLaguerreParam A (angularParam (C a)) :=
      manyBodyLaguerreParam_gt_neg_one hA (angularParam_gt_neg_half (hC a))
    have hroot : (0 : ℝ) ∈
        (Polynomial.genLaguerre ℝ (manyBodyLaguerreParam A (angularParam (C a))) k).roots := by
      rw [Polynomial.mem_roots', Polynomial.IsRoot.def]
      exact ⟨Polynomial.genLaguerre_ne_zero (K := ℝ) _ k, hzero⟩
    exact lt_irrefl (0 : ℝ) (Polynomial.pos_of_mem_roots_genLaguerre hα k hroot)
  · intro C₀ hC₀ a b k
    simp [hC₀]

/-! ### 3. `Theorem 6` and Universal Bipartite Parity Coloring -/

/-- Inner-boundary uniformity condition of `Theorem 6`: all `A - 1` inner
facet boundaries of each chamber `W_a` carry a common chamber coupling `C_a`. -/
def HasUniformInnerWallCoupling {A : ℕ}
    (wallCoupling : Equiv.Perm (Fin A) → Fin (A - 1) → ℝ) : Prop :=
  ∀ a : Equiv.Perm (Fin A), ∃ C_a : ℝ, ∀ r : Fin (A - 1), wallCoupling a r = C_a

/-- **`Theorem 6`**: For `A ≥ 2`, an assignment of couplings
`wallCoupling : Perm (Fin A) → Fin (A - 1) → ℝ` on the inner facets of every chamber `W_a` satisfies
inner-boundary uniformity if and only if it arises from a unique chamber-dependent coupling function
`C : Perm (Fin A) → ℝ`, and when `wallCoupling a r > -1/4` this yields the solvable direct-sum
Hamiltonian `asymmetricCalogeroOperatorApply ω C` of `Theorem 5`. -/
theorem theorem_six_inner_boundary_uniformity {A : ℕ} (hA : 2 ≤ A) (ω : ℝ)
    (wallCoupling : Equiv.Perm (Fin A) → Fin (A - 1) → ℝ) :
    (HasUniformInnerWallCoupling wallCoupling ↔
      ∃! C : Equiv.Perm (Fin A) → ℝ, ∀ (a : Equiv.Perm (Fin A)) (r : Fin (A - 1)),
        wallCoupling a r = C a) ∧
    ((∀ (a : Equiv.Perm (Fin A)) (r : Fin (A - 1)), -(1 / 4 : ℝ) < wallCoupling a r) →
      HasUniformInnerWallCoupling wallCoupling →
      ∃! C : Equiv.Perm (Fin A) → ℝ,
        (∀ (a : Equiv.Perm (Fin A)) (r : Fin (A - 1)), wallCoupling a r = C a) ∧
        (∀ (a : Equiv.Perm (Fin A)) (k : ℕ) {x : Fin A → ℝ},
          x ∈ openWeylChamber a →
          asymmetricCalogeroOperatorApply ω C
            (manyBodyRadialEigenfun ω (angularParam (C a)) a k) x =
            manyBodyRadialEnergy A ω (angularParam (C a)) k *
              manyBodyRadialEigenfun ω (angularParam (C a)) a k x) ∧
        (∀ k : ℕ, LinearIndependent ℝ
          (fun a : Equiv.Perm (Fin A) =>
            manyBodyRadialEigenfun ω (angularParam (C a)) a k))) := by
  have hr0 : 0 < A - 1 := by omega
  have hiff :
      HasUniformInnerWallCoupling wallCoupling ↔
        ∃! C : Equiv.Perm (Fin A) → ℝ, ∀ (a : Equiv.Perm (Fin A)) (r : Fin (A - 1)),
          wallCoupling a r = C a := by
    constructor
    · intro hunif
      refine ⟨fun a => wallCoupling a ⟨0, hr0⟩, ?_, ?_⟩
      · intro a r
        rcases hunif a with ⟨C_a, hCa⟩
        dsimp only
        rw [hCa r, hCa ⟨0, hr0⟩]
      · intro C' hC'
        ext a
        exact (hC' a ⟨0, hr0⟩).symm
    · rintro ⟨C, hC, _⟩ a
      exact ⟨C a, fun r => hC a r⟩
  refine ⟨hiff, ?_⟩
  intro hgt hunif
  obtain ⟨C, hC_eq, hC_uniq⟩ := hiff.mp hunif
  have hC_gt : ∀ a : Equiv.Perm (Fin A), -(1 / 4 : ℝ) < C a := fun a => by
    rw [← hC_eq a ⟨0, hr0⟩]; exact hgt a ⟨0, hr0⟩
  obtain ⟨hsolv, _, hindep, _⟩ := theorem_five_manyBody_asymmetric_solvable hA ω C hC_gt
  refine ⟨C, ⟨hC_eq, hsolv, hindep⟩, ?_⟩
  rintro C' ⟨hC', _, _⟩
  exact hC_uniq C' hC'

/-- Universal bipartite 2-coloring of Weyl chambers in any dimension `A ≥ 2` via permutation
parity (`Equiv.Perm.sign`). -/
@[expose] def parityChamberColoring {A : ℕ} (a : Equiv.Perm (Fin A)) : Bool :=
  decide (Equiv.Perm.sign a = 1)

/-- Across every adjacent-transposition wall separating `W_a` and `W_{a * swap(r, r+1)}`, the
bipartite parity coloring flips color (`parityChamberColoring a ≠ parityChamberColoring (a * s_r)`),
rendering every singular barrier left-right asymmetric for all `A ≥ 2`. -/
theorem parityChamberColoring_flips_across_wall {A : ℕ} (a : Equiv.Perm (Fin A))
    (r : Fin (A - 1)) :
    parityChamberColoring a ≠
      parityChamberColoring (a * Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
  let i : Fin A := ⟨r, by omega⟩
  let j : Fin A := ⟨r + 1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have : (r : ℕ) = r + 1 := congrArg Fin.val h
    omega
  have hsign : Equiv.Perm.sign (a * Equiv.swap i j) = -Equiv.Perm.sign a := by
    rw [map_mul, Equiv.Perm.sign_swap hij, mul_neg_one]
  simp only [parityChamberColoring, ne_eq, decide_eq_decide]
  rw [hsign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h1 | hm1
  · simp [h1]
  · simp [hm1]

end Papers.arxiv_2312_13667
