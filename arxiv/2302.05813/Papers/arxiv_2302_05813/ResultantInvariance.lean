module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Akshar S. Nair, Gregory
   K. Sankaran, Ali K. Uncu, "Lazard-style CAD and Equational Constraints", arXiv:2302.05813,
   https://arxiv.org/abs/2302.05813, DOI: https://doi.org/10.1145/3597066.3597090. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05813.Defs
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.Analytic.Multiset
import TauCeti.Analysis.Polynomial.RootSum
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultant Sign-Invariance and Lazard-Residue Separation (Theorem 2)

This module proves **Theorem 2** (`thm:signinvariant`, `main.tex:608-615`, Nair 2021 Theorem 18)
and its Lazard-residue generalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* If `f` is Lazard delineable on a connected set `S ⊆ ℝⁿ` without a curtain on `S`, and
  `res(f, g) ≠ 0` is lex-least invariant on `S`, then `g` is sign-invariant on every Lazard
  section of `f` over `S`.
* If moreover `g ≠ 0` has constant lex-least semi-valuation on `S`, then the Lazard residue
  `g_α(θ(α))` either vanishes identically on `S` or never vanishes on `S` along every Lazard
  section `θ` of `f` over `S`.

The proof works over arbitrary connected subsets `S ⊆ ℝⁿ` (not only analytic submanifolds) by
complexifying along a monomial Lazard evaluator curve `x + t^c`, holomorphically separating the
roots of `f(x + t^c, z)` near `θ(a)` via the weighted argument principle and Newton's identities,
factoring `res(f, g)(x + t^c) = H₁(x, t) * H₂(x, t)`, and applying upper semicontinuity of the
`t`-vanishing order to conclude that vanishing along `θ` is clopen in `S`.

## Main results

* `lazardResidue_isRoot_const_on_section`: generalized resultant separation for Lazard residues.
* `signInvariant_on_lazardSections_of_resultant`: Theorem 2 (`thm:signinvariant`).
-/

public section

open Complex Filter Metric Polynomial Real Set TauCeti Topology

namespace Papers.arxiv_2302_05813

section HolomorphicFactorization

private noncomputable def circleMapSphere (w : ℂ) {r : ℝ} (hr : 0 ≤ r) : C(ℝ, sphere w r) :=
  ⟨fun θ ↦ ⟨circleMap w r θ, circleMap_mem_sphere w hr θ⟩,
    (continuous_circleMap w r).subtype_mk _⟩

private noncomputable def sphereIntegralCLM (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    C(sphere w r, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ θ in 0..2 * π, circleMap 0 r θ * I * f (circleMapSphere w hr θ)
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
      map_smul' := fun a f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ a]
        exact intervalIntegral.integral_const_mul a _ }
    (r * (2 * π)) fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc _ ≤ r * ‖f‖ * |2 * π - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ by
              rw [norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_nonneg hr]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hr
        _ = r * (2 * π) * ‖f‖ := by
            rw [sub_zero, abs_of_pos two_pi_pos]
            ring

private theorem sphereIntegralCLM_apply {w : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : C(sphere w r, ℂ)}
    {F : ℂ → ℂ} (hF : ∀ t : sphere w r, f t = F t) :
    sphereIntegralCLM w hr f = ∮ t in C(w, r), F t := by
  simp only [sphereIntegralCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    circleIntegral, deriv_circleMap, smul_eq_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [hF, circleMapSphere]
  rfl

private theorem natDegree_multiset_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R]
    (s : Multiset R) :
    (s.map fun z ↦ (X - C z : R[X])).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hmon : (s.map fun z ↦ (X - C z : R[X])).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hmon.ne_zero,
      Polynomial.natDegree_X_sub_C, ih, add_comm]

/-- Contour integral of `g(z) P_p'(z) / P_p(z)` depends analytically on `p` for any bounded-degree
analytic polynomial family `P` whose central member `P p₀` does not vanish on `sphere w r`. -/
private theorem analyticAt_circleIntegral_mul_derivative_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → ℂ[X]} {p₀ : E} {d : ℕ} {w : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hr : 0 ≤ r) (hg : ContinuousOn g (sphere w r))
    (hdeg : ∀ p, (P p).natDegree ≤ d)
    (hcoeff : ∀ i ≤ d, AnalyticAt ℂ (fun p ↦ (P p).coeff i) p₀)
    (hne : ∀ z ∈ sphere w r, (P p₀).eval z ≠ 0) :
    AnalyticAt ℂ (fun p ↦ ∮ z in C(w, r),
      g z * ((P p).derivative.eval z / (P p).eval z)) p₀ := by
  let Λ : ℂ[X] →ₗ[ℂ] C(sphere w r, ℂ) := (toContinuousMapOnAlgHom (sphere w r)).toLinearMap
  let B : E → C(sphere w r, ℂ) := fun p ↦ Λ (P p)
  let D : E → C(sphere w r, ℂ) := fun p ↦ Λ ((P p).derivative)
  let G : C(sphere w r, ℂ) := ⟨fun z ↦ g z, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hP_sum (p : E) : P p = ∑ i ∈ Finset.range (d + 1), C ((P p).coeff i) * X ^ i := by
    conv_lhs => rw [as_sum_range' (P p) (d + 1) (Nat.lt_succ_of_le (hdeg p))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [C_mul_X_pow_eq_monomial]
  have hB_eq : B = fun p ↦ ∑ i ∈ Finset.range (d + 1), (P p).coeff i • Λ (X ^ i) := by
    funext p
    simp only [B]
    conv_lhs => rw [hP_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul]
  have hD_eq : D = fun p ↦ ∑ i ∈ Finset.range (d + 1),
      (P p).coeff i • Λ ((X ^ i : ℂ[X]).derivative) := by
    funext p
    simp only [D]
    conv_lhs => rw [hP_sum p]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, derivative_smul, map_smul]
  have hB : AnalyticAt ℂ B p₀ := by
    rw [hB_eq]
    exact Finset.analyticAt_fun_sum _ fun i hi ↦
      (hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).smul analyticAt_const
  have hD : AnalyticAt ℂ D p₀ := by
    rw [hD_eq]
    exact Finset.analyticAt_fun_sum _ fun i hi ↦
      (hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).smul analyticAt_const
  have hunit : IsUnit (B p₀) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun z ↦ by simpa [B, Λ] using hne z z.2
  have hinv : AnalyticAt ℂ (fun p ↦ Ring.inverse (B p)) p₀ := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit.unit
    rw [hunit.unit_spec] at h
    exact h.comp hB
  refine ((sphereIntegralCLM w hr).analyticAt _ |>.comp
    (analyticAt_const (v := G) |>.mul (hD.mul hinv))).congr ?_
  filter_upwards [hB.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit)] with p hp
  refine sphereIntegralCLM_apply hr fun z ↦ ?_
  have hinvz : Ring.inverse (B p) z = (B p z)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← ContinuousMap.mul_apply, Ring.inverse_mul_cancel _ hp, ContinuousMap.one_apply]
  rw [Pi.mul_apply, Pi.mul_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply, hinvz]
  have hG : G z = g z := rfl
  simp [hG, D, B, Λ, div_eq_mul_inv]

/-- Local holomorphic factorization separating the roots of `P p` inside `ball w r` from the
remaining roots, without requiring `P` to be monic or of constant degree. -/
private theorem exists_analytic_factor_near_root
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → ℂ[X]} {p₀ : E} {d : ℕ} {w : ℂ} {r : ℝ}
    [DecidablePred (· ∈ ball w r)]
    (hr : 0 < r)
    (hdeg : ∀ p, (P p).natDegree ≤ d)
    (hcoeff : ∀ i ≤ d, AnalyticAt ℂ (fun p ↦ (P p).coeff i) p₀)
    (hne : ∀ z ∈ sphere w r, (P p₀).eval z ≠ 0) :
    let m : E → Multiset ℂ := fun p ↦ (P p).roots.filter (· ∈ ball w r)
    let k : ℕ := (m p₀).card
    let F_in : E → ℂ[X] := fun p ↦ ((m p).map fun z ↦ X - C z).prod
    let F_out : E → ℂ[X] := fun p ↦ P p /ₘ F_in p
    k ≤ d ∧
    (∀ᶠ p in 𝓝 p₀, (m p).card = k ∧ (F_in p).Monic ∧ (F_in p).natDegree = k ∧
      (F_out p).natDegree ≤ d - k ∧ F_in p * F_out p = P p) ∧
    (∀ i ≤ k, AnalyticAt ℂ (fun p ↦ (F_in p).coeff i) p₀) ∧
    (∀ j ≤ d - k, AnalyticAt ℂ (fun p ↦ (F_out p).coeff j) p₀) := by
  let m : E → Multiset ℂ := fun p ↦ (P p).roots.filter (· ∈ ball w r)
  let k : ℕ := (m p₀).card
  let F_in : E → ℂ[X] := fun p ↦ ((m p).map fun z ↦ X - C z).prod
  let F_out : E → ℂ[X] := fun p ↦ P p /ₘ F_in p
  have hk_le : k ≤ d := by
    calc k = (m p₀).card := rfl
      _ ≤ (P p₀).roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ (P p₀).natDegree := Polynomial.card_roots' (P p₀)
      _ ≤ d := hdeg p₀
  -- Near `p₀`, `P p` stays nonzero on `sphere w r`.
  let Λ : ℂ[X] →ₗ[ℂ] C(sphere w r, ℂ) := (toContinuousMapOnAlgHom (sphere w r)).toLinearMap
  have hP_sum (p : E) : P p = ∑ i ∈ Finset.range (d + 1), C ((P p).coeff i) * X ^ i := by
    conv_lhs => rw [as_sum_range' (P p) (d + 1) (Nat.lt_succ_of_le (hdeg p))]
    exact Finset.sum_congr rfl fun i _ ↦ C_mul_X_pow_eq_monomial.symm
  have hB_an : AnalyticAt ℂ (fun p ↦ Λ (P p)) p₀ := by
    have hEq : (fun p ↦ Λ (P p)) =
        fun p ↦ ∑ i ∈ Finset.range (d + 1), (P p).coeff i • Λ (X ^ i) := by
      funext p
      conv_lhs => rw [hP_sum p]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Polynomial.smul_eq_C_mul, map_smul]
    rw [hEq]
    exact Finset.analyticAt_fun_sum _ fun i hi ↦
      (hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).smul analyticAt_const
  have hunit0 : IsUnit (Λ (P p₀)) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun z ↦ by simpa [Λ] using hne z z.2
  have hne_ev : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ sphere w r, (P p).eval z ≠ 0 := by
    filter_upwards [hB_an.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit0)] with p hp z
      hz
    have := (ContinuousMap.isUnit_iff_forall_ne_zero _).1 hp ⟨z, hz⟩
    simpa [Λ] using this
  -- Power sums over `m p` are analytic via the weighted argument principle.
  have hpow (j : ℕ) : AnalyticAt ℂ (fun p ↦ ((m p).map (· ^ j)).sum) p₀ := by
    have hint : AnalyticAt ℂ (fun p ↦ (2 * π * I)⁻¹ * ∮ z in C(w, r),
        z ^ j * ((P p).derivative.eval z / (P p).eval z)) p₀ :=
      analyticAt_const.mul (analyticAt_circleIntegral_mul_derivative_div hr.le
        (continuous_pow j).continuousOn hdeg hcoeff hne)
    refine hint.congr ?_
    filter_upwards [hne_ev] with p hp
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ z ^ j) (ball w r) :=
      (differentiable_pow j).differentiableOn.diffContOnCl
    rw [Polynomial.circleIntegral_mul_derivative_div_eval (P p) hr hdiff fun z hz hzs ↦
        hp z hzs (Polynomial.isRoot_of_mem_roots hz),
      inv_mul_cancel_left₀ two_pi_I_ne_zero]
    congr 2
    ext z
    simp [m, Multiset.count_filter]
  -- Cardinality `(m p).card` is locally constant, equal to `k`.
  have hcard_ev : ∀ᶠ p in 𝓝 p₀, (m p).card = k := by
    have h0 := (hpow 0).continuousAt
    have h0_eq : (fun p ↦ ((m p).map (· ^ 0)).sum) = fun p ↦ ((m p).card : ℂ) := by
      funext p
      simp [Multiset.map_const']
    rw [h0_eq] at h0
    filter_upwards [Metric.tendsto_nhds.1 h0 (1 / 2) (by norm_num)] with p hp
    rw [dist_eq_norm] at hp
    by_contra hne_card
    have hge : (1 : ℝ) ≤ ‖((m p).card : ℂ) - (k : ℂ)‖ := by
      let z : ℤ := ((m p).card : ℤ) - (k : ℤ)
      have hz_eq : ((m p).card : ℂ) - (k : ℂ) = (z : ℂ) := by simp [z]
      rw [hz_eq, Complex.norm_intCast]
      have hne_z : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne_card)
      exact_mod_cast Int.one_le_abs hne_z
    linarith
  -- Algebraic factorization `F_in p * F_out p = P p` near `p₀`.
  have hfac_ev : ∀ᶠ p in 𝓝 p₀, (m p).card = k ∧ (F_in p).Monic ∧ (F_in p).natDegree = k ∧
      (F_out p).natDegree ≤ d - k ∧ F_in p * F_out p = P p := by
    filter_upwards [hcard_ev, hne_ev] with p hcard hp
    have hPp_ne : P p ≠ 0 := by
      intro h0
      have hz : w + (r : ℂ) ∈ sphere w r := by
        simp [Complex.norm_real, abs_of_pos hr]
      exact hp _ hz (by simp [h0])
    have hmon : (F_in p).Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun z _ ↦
      Polynomial.monic_X_sub_C z
    have hdeg_in : (F_in p).natDegree = k := by
      rw [natDegree_multiset_prod_X_sub_C, hcard]
    have hdvd : F_in p ∣ P p := by
      have hsplit : (P p).Splits := IsAlgClosed.splits (P p)
      have hle : m p ≤ (P p).roots := Multiset.filter_le _ _
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
      rw [hsplit.eq_prod_roots, ht, Multiset.map_add, Multiset.prod_add]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hmul : F_in p * F_out p = P p := by
      have hrem : P p %ₘ F_in p = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
      have hadd := Polynomial.modByMonic_add_div (P p) (F_in p)
      rwa [hrem, zero_add] at hadd
    have hdeg_out : (F_out p).natDegree ≤ d - k := by
      have hne_out : F_out p ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hPp_ne)
      have hsum_deg : (F_in p).natDegree + (F_out p).natDegree = (P p).natDegree := by
        rw [← Polynomial.natDegree_mul hmon.ne_zero hne_out, hmul]
      have := hdeg p
      omega
    exact ⟨hcard, hmon, hdeg_in, hdeg_out, hmul⟩
  -- Analyticity of coefficients of `F_in p` via Newton's identities (`analyticAt_esymm`).
  have hFin_an (i : ℕ) (hi : i ≤ k) : AnalyticAt ℂ (fun p ↦ (F_in p).coeff i) p₀ := by
    have hes : AnalyticAt ℂ (fun p ↦ (-1 : ℂ) ^ (k - i) * (m p).esymm (k - i)) p₀ :=
      analyticAt_const.mul (TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow (k - i)
        fun j _ _ ↦ hpow j)
    refine hes.congr ?_
    filter_upwards [hcard_ev] with p hcard
    rw [Multiset.prod_X_sub_C_coeff (m p) (by omega), hcard]
  -- Analyticity of coefficients of `F_out p` by downward strong induction from `d - k`.
  have hFout_an_aux : ∀ s ≤ d - k, AnalyticAt ℂ (fun p ↦ (F_out p).coeff (d - k - s)) p₀ := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      have hterm (j : ℕ) (hj : j < s) :
          AnalyticAt ℂ (fun p ↦
            (F_in p).coeff (k - (s - j)) * (F_out p).coeff (d - k - j)) p₀ :=
        (hFin_an (k - (s - j)) (Nat.sub_le k _)).mul (ih j hj (by omega))
      have hrhs : AnalyticAt ℂ (fun p ↦ (P p).coeff (d - s) -
          ∑ j ∈ Finset.Ico (s - k) s,
            (F_in p).coeff (k - (s - j)) * (F_out p).coeff (d - k - j)) p₀ :=
        (hcoeff (d - s) (Nat.sub_le d s)).sub
          (Finset.analyticAt_fun_sum _ fun j hj ↦ hterm j (Finset.mem_Ico.mp hj).2)
      refine hrhs.congr ?_
      filter_upwards [hfac_ev] with p hp
      rcases hp with ⟨-, hmon, hdeg_in, hdeg_out, hmul⟩
      have hcoeff_mul : (P p).coeff (d - s) =
          ∑ ab ∈ Finset.antidiagonal (d - s), (F_in p).coeff ab.1 * (F_out p).coeff ab.2 := by
        rw [← hmul, Polynomial.coeff_mul]
      have hmem : (k, d - k - s) ∈ Finset.antidiagonal (d - s) := by
        rw [Finset.mem_antidiagonal]
        omega
      have hlead_in : (F_in p).coeff k = 1 := by
        rw [← hdeg_in, Polynomial.coeff_natDegree, hmon.leadingCoeff]
      have hsplit_sum :
          ∑ ab ∈ Finset.antidiagonal (d - s), (F_in p).coeff ab.1 * (F_out p).coeff ab.2 =
            (F_out p).coeff (d - k - s) +
            ∑ j ∈ Finset.Ico (s - k) s,
              (F_in p).coeff (k - (s - j)) * (F_out p).coeff (d - k - j) := by
        rw [← Finset.add_sum_erase _ _ hmem, hlead_in, one_mul]
        congr 1
        let good := (Finset.antidiagonal (d - s)).erase (k, d - k - s) |>.filter
          fun ab ↦ ab.1 ≤ k ∧ ab.2 ≤ d - k
        have hsum_good :
            ∑ ab ∈ (Finset.antidiagonal (d - s)).erase (k, d - k - s),
              (F_in p).coeff ab.1 * (F_out p).coeff ab.2 =
            ∑ ab ∈ good, (F_in p).coeff ab.1 * (F_out p).coeff ab.2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_
          rw [Finset.mem_filter] at hnot
          have hgt : k < ab.1 ∨ d - k < ab.2 := by
            by_contra hle
            push Not at hle
            exact hnot ⟨hab, hle⟩
          rcases hgt with h1 | h2
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_in ▸ h1), zero_mul]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_out h2), mul_zero]
        rw [hsum_good]
        refine Finset.sum_nbij'
          (fun ab ↦ d - k - ab.2)
          (fun j ↦ (k - (s - j), d - k - j))
          ?_ ?_ ?_ ?_ ?_
        · intro ab hab
          simp only [good, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hab
          have hne_snd : ab.2 ≠ d - k - s := by
            intro heq
            apply hab.1.1
            ext
            · dsimp only; omega
            · exact heq
          simp only [Finset.mem_Ico]
          omega
        · intro j hj
          simp only [good, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal,
            Finset.mem_Ico] at hj ⊢
          refine ⟨⟨?_, by omega⟩, by omega, by omega⟩
          intro hpair
          have h2 := congrArg Prod.snd hpair
          dsimp only at h2
          omega
        · intro ab hab
          simp only [good, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hab
          ext <;> dsimp only <;> omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          omega
        · intro ab hab
          simp only [good, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hab
          congr 2 <;> omega
      rw [hcoeff_mul, hsplit_sum, add_sub_cancel_right]
  have hFout_an (j : ℕ) (hj : j ≤ d - k) : AnalyticAt ℂ (fun p ↦ (F_out p).coeff j) p₀ := by
    have h := hFout_an_aux (d - k - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at h
  exact ⟨hk_le, hfac_ev, hFin_an, hFout_an⟩

/-- The resultant at fixed degree bounds `(m, k)` of two analytic polynomial families is analytic.
-/
private theorem analyticAt_resultant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → ℂ[X]} {p₀ : E} {m k : ℕ}
    (hA : ∀ i ≤ m, AnalyticAt ℂ (fun p ↦ (A p).coeff i) p₀)
    (hB : ∀ j ≤ k, AnalyticAt ℂ (fun p ↦ (B p).coeff j) p₀) :
    AnalyticAt ℂ (fun p ↦ (A p).resultant (B p) m k) p₀ := by
  have hentry (i j : Fin (m + k)) :
      AnalyticAt ℂ (fun p ↦ Polynomial.sylvester (A p) (B p) m k i j) p₀ := by
    by_cases hj : (j : ℕ) < m
    · simp only [Polynomial.sylvester_apply_of_lt _ _ i j hj]
      split_ifs with h
      · exact hB (i - j) (by omega)
      · exact analyticAt_const
    · simp only [Polynomial.sylvester_apply_of_le _ _ i j (not_lt.mp hj)]
      split_ifs with h
      · exact hA (i + m - j) (by omega)
      · exact analyticAt_const
  have hdet : (fun p ↦ (A p).resultant (B p) m k) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin (m + k)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin (m + k), Polynomial.sylvester (A p) (B p) m k (σ i) i := by
    funext p
    rw [Polynomial.resultant, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hentry (σ i) i)

/-- Partial `k`-th derivative along the second factor of `E × ℂ` equals evaluating
`iteratedFDeriv ℂ k H` on `(0, 1)`. -/
private theorem iteratedDeriv_snd_eq_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E × ℂ → ℂ} {x : E} {t₀ : ℂ} (hH : ContDiffAt ℂ ⊤ H (x, t₀)) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ H (x, t)) t₀ =
      iteratedFDeriv ℂ k H (x, t₀) (fun _ ↦ ((0 : E), (1 : ℂ))) := by
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  have hcomp : (fun t : ℂ ↦ H (x, t)) = fun t ↦ H ((x, (0 : ℂ)) + L t) := by
    funext t
    simp [L]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv]
  have hL_fderiv : ∀ n (t : ℂ), ContDiffAt ℂ ⊤ H (x, t) →
      iteratedFDeriv ℂ n (fun s : ℂ ↦ H ((x, (0 : ℂ)) + L s)) t (fun _ ↦ (1 : ℂ)) =
        iteratedFDeriv ℂ n H ((x, (0 : ℂ)) + L t) (fun _ ↦ L 1) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have ht' : ContDiffAt ℂ ⊤ H ((x, (0 : ℂ)) + L t) := by
        simpa [L] using ht
      have hev : (fun s : ℂ ↦ iteratedFDeriv ℂ n (fun u ↦ H ((x, (0 : ℂ)) + L u)) s (fun _ ↦ 1))
          =ᶠ[𝓝 t]
          fun s ↦ iteratedFDeriv ℂ n H ((x, (0 : ℂ)) + L s) (fun _ ↦ L 1) := by
        have hopen : ∀ᶠ q in 𝓝 ((x, (0 : ℂ)) + L t), ContDiffAt ℂ ⊤ H q :=
          ht'.eventually (by simp)
        have hcontL : ContinuousAt (fun s : ℂ ↦ (x, (0 : ℂ)) + L s) t :=
          continuousAt_const.add L.continuous.continuousAt
        filter_upwards [hcontL.eventually hopen] with s hs
        exact ih s (by simpa [L] using hs)
      have hLHS : iteratedFDeriv ℂ (n + 1) (fun s ↦ H ((x, (0 : ℂ)) + L s)) t (fun _ ↦ 1) =
          deriv (fun s ↦ iteratedFDeriv ℂ n (fun u ↦ H ((x, (0 : ℂ)) + L u)) s (fun _ ↦ 1)) t := by
        rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ]
        congr 1
      rw [hLHS, hev.deriv_eq]
      have hdiff_H : HasFDerivAt (iteratedFDeriv ℂ n H)
          ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) ↦ E × ℂ) ℂ)
            (iteratedFDeriv ℂ (n + 1) H ((x, (0 : ℂ)) + L t)))
          ((x, (0 : ℂ)) + L t) := by
        have hd := (ht'.of_le
          (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ⊤)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self n)
        have hfd : (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) ↦ E × ℂ) ℂ)
            (iteratedFDeriv ℂ (n + 1) H ((x, (0 : ℂ)) + L t)) =
            fderiv ℂ (iteratedFDeriv ℂ n H) ((x, (0 : ℂ)) + L t) := by
          rw [iteratedFDeriv_succ_eq_comp_left]
          exact (continuousMultilinearCurryLeftEquiv ℂ
            (fun _ : Fin (n + 1) ↦ E × ℂ) ℂ).apply_symm_apply
            (fderiv ℂ (iteratedFDeriv ℂ n H) ((x, (0 : ℂ)) + L t))
        rw [hfd]
        exact hd.hasFDerivAt
      have hdiff_eval :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ E × ℂ) ℂ (fun _ ↦ L 1)).hasFDerivAt.comp
          ((x, (0 : ℂ)) + L t) hdiff_H
      have hdiff_line : HasDerivAt (fun s : ℂ ↦ (x, (0 : ℂ)) + L s) (L 1) t := by
        have h := (hasDerivAt_const t (x, (0 : ℂ))).add (L.hasDerivAt (x := t))
        rw [zero_add] at h
        exact h
      have hcomp_deriv := hdiff_eval.comp_hasDerivAt t hdiff_line
      refine hcomp_deriv.deriv.trans ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        continuousMultilinearCurryLeftEquiv_apply]
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
  simpa [L] using hL_fderiv k t₀ hH

/-- Continuity of the `k`-th partial derivative in the `t`-variable at `t = 0` for a jointly
analytic function `H : (Fin n → ℂ) × ℂ → ℂ`. -/
private theorem continuousAt_iteratedDeriv_snd {n : ℕ}
    {H : (Fin n → ℂ) × ℂ → ℂ} {a : Fin n → ℂ}
    (hH : AnalyticAt ℂ H (a, 0)) (k : ℕ) :
    ContinuousAt (fun x : Fin n → ℂ ↦ iteratedDeriv k (fun t : ℂ ↦ H (x, t)) 0) a := by
  have hcd : ContDiffAt ℂ ⊤ H (a, 0) := hH.contDiffAt
  have hcont_fderiv : ContinuousAt (iteratedFDeriv ℂ k H) (a, 0) :=
    hcd.continuousAt_iteratedFDeriv (by simp)
  have hcont_zero : ContinuousAt (fun x : Fin n → ℂ ↦ (x, (0 : ℂ))) a :=
    continuousAt_id.prodMk continuousAt_const
  have hcont_eval : ContinuousAt
      (fun x : Fin n → ℂ ↦
        iteratedFDeriv ℂ k H (x, 0) (fun _ ↦ ((0 : Fin n → ℂ), (1 : ℂ)))) a :=
    (ContinuousMultilinearMap.apply ℂ _ _
      (fun _ ↦ ((0 : Fin n → ℂ), (1 : ℂ)))).continuous.continuousAt.comp
      (ContinuousAt.comp (g := iteratedFDeriv ℂ k H) (f := fun x : Fin n → ℂ ↦ (x, (0 : ℂ)))
        hcont_fderiv hcont_zero)
  refine hcont_eval.congr ?_
  have hopen : ∀ᶠ p in 𝓝 (a, (0 : ℂ)), ContDiffAt ℂ ⊤ H p := hcd.eventually (by simp)
  have hcont0 : ContinuousAt (fun x : Fin n → ℂ ↦ (x, (0 : ℂ))) a :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hcont0.eventually hopen] with x hx
  exact (iteratedDeriv_snd_eq_iteratedFDeriv hx k).symm

/-- Minimal vanishing order (first index `k` with `iteratedDeriv k f 0 ≠ 0`). -/
private theorem iteratedDeriv_mul_vanishOrder {f g : ℂ → ℂ} {k₁ k₂ : ℕ}
    (hf : ContDiffAt ℂ (k₁ + k₂) f 0) (hg : ContDiffAt ℂ (k₁ + k₂) g 0)
    (hf_lt : ∀ j < k₁, iteratedDeriv j f 0 = 0) (hf_ne : iteratedDeriv k₁ f 0 ≠ 0)
    (hg_lt : ∀ j < k₂, iteratedDeriv j g 0 = 0) (hg_ne : iteratedDeriv k₂ g 0 ≠ 0) :
    (∀ j < k₁ + k₂, iteratedDeriv j (f * g) 0 = 0) ∧
      iteratedDeriv (k₁ + k₂) (f * g) 0 ≠ 0 := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [iteratedDeriv_mul (hf.of_le (by exact_mod_cast hj.le))
      (hg.of_le (by exact_mod_cast hj.le))]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < k₁
    · rw [hf_lt i h1, mul_zero, zero_mul]
    · have h2 : j - i < k₂ := by omega
      rw [hg_lt (j - i) h2, mul_zero]
  · rw [iteratedDeriv_mul hf hg]
    have hmem : k₁ ∈ Finset.range (k₁ + k₂ + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem k₁ hmem]
    · rw [Nat.add_sub_cancel_left]
      exact mul_ne_zero (mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k₁ k₂)).ne') hf_ne) hg_ne
    · intro i hi hne
      have hi' : i ≤ k₁ + k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i < k₁
      · rw [hf_lt i h1, mul_zero, zero_mul]
      · have h2 : k₁ + k₂ - i < k₂ := by omega
        rw [hg_lt (k₁ + k₂ - i) h2, mul_zero]

private theorem contDiff_eval_poly (q : ℂ[X]) : ContDiff ℂ ⊤ (fun t : ℂ ↦ q.eval t) := by
  have heq : (fun t : ℂ ↦ q.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * t ^ i := by
    funext t
    rw [Polynomial.eval_eq_sum_range]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

/-- For a univariate complex polynomial `q`, `iteratedDeriv k (eval · q) 0 = k! * q.coeff k`. -/
private theorem iteratedDeriv_eval_poly_zero (q : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ q.eval t) 0 = (k.factorial : ℂ) * q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hfun : (fun t : ℂ ↦ (p₁ + p₂).eval t) = (fun t ↦ p₁.eval t) + (fun t ↦ p₂.eval t) := by
      funext t; simp
    rw [hfun, iteratedDeriv_add ((contDiff_eval_poly p₁).contDiffAt.of_le le_top)
      ((contDiff_eval_poly p₂).contDiffAt.of_le le_top), ih₁, ih₂, coeff_add, mul_add]
  | monomial m c =>
    have hfun : (fun t : ℂ ↦ (monomial m c).eval t) = fun t ↦ c * t ^ m := by
      funext t; simp [eval_monomial]
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; simp [Finsupp.single_eq_same, mul_comm]
    · simp [Ne.symm h]

/-- Vanishing-order pinch lemma: if `H₁, H₂` are jointly analytic at `(a, 0)`, and along a subset
`S` the product `H₁(x, ·) * H₂(x, ·)` has constant `t`-vanishing order `w` at `0`, then `H₁(x, ·)`
has locally constant `t`-vanishing order at `0` for `x ∈ S` near `a`. -/
private theorem eventually_vanishOrder_eq_of_mul_const {n : ℕ}
    {H₁ H₂ : (Fin n → ℂ) × ℂ → ℂ} {a : Fin n → ℂ} {S : Set (Fin n → ℂ)} {w : ℕ}
    (hH₁ : AnalyticAt ℂ H₁ (a, 0)) (hH₂ : AnalyticAt ℂ H₂ (a, 0))
    (haS : a ∈ S)
    (hprod : ∀ᶠ x in 𝓝[S] a,
      (∀ j < w, iteratedDeriv j (fun t ↦ H₁ (x, t) * H₂ (x, t)) 0 = 0) ∧
      iteratedDeriv w (fun t ↦ H₁ (x, t) * H₂ (x, t)) 0 ≠ 0) :
    ∃ k₁ ≤ w, ∀ᶠ x in 𝓝[S] a,
      (∀ j < k₁, iteratedDeriv j (fun t ↦ H₁ (x, t)) 0 = 0) ∧
      iteratedDeriv k₁ (fun t ↦ H₁ (x, t)) 0 ≠ 0 := by
  classical
  have hprod_a := hprod.self_of_nhdsWithin haS
  have hcd₁_ev : ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ⊤ (fun t ↦ H₁ (x, t)) 0 := by
    have hopen : ∀ᶠ p in 𝓝 (a, (0 : ℂ)), ContDiffAt ℂ ⊤ H₁ p := hH₁.contDiffAt.eventually (by simp)
    have hcont : ContinuousAt (fun x : Fin n → ℂ ↦ (x, (0 : ℂ))) a :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hopen] with x hx
    exact hx.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hcd₂_ev : ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ⊤ (fun t ↦ H₂ (x, t)) 0 := by
    have hopen : ∀ᶠ p in 𝓝 (a, (0 : ℂ)), ContDiffAt ℂ ⊤ H₂ p := hH₂.contDiffAt.eventually (by simp)
    have hcont : ContinuousAt (fun x : Fin n → ℂ ↦ (x, (0 : ℂ))) a :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hopen] with x hx
    exact hx.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  -- At `a`, both `H₁(a, ·)` and `H₂(a, ·)` have some nonzero derivative of order `≤ w`.
  have hex₁ : ∃ k ≤ w, iteratedDeriv k (fun t ↦ H₁ (a, t)) 0 ≠ 0 := by
    by_contra! hall
    apply hprod_a.2
    rw [show (fun t ↦ H₁ (a, t) * H₂ (a, t)) = (fun t ↦ H₁ (a, t)) * (fun t ↦ H₂ (a, t)) from rfl,
      iteratedDeriv_mul (hcd₁_ev.self_of_nhds.of_le le_top) (hcd₂_ev.self_of_nhds.of_le le_top)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hall i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_zero, zero_mul]
  have hex₂ : ∃ k ≤ w, iteratedDeriv k (fun t ↦ H₂ (a, t)) 0 ≠ 0 := by
    by_contra! hall
    apply hprod_a.2
    rw [show (fun t ↦ H₁ (a, t) * H₂ (a, t)) = (fun t ↦ H₁ (a, t)) * (fun t ↦ H₂ (a, t)) from rfl,
      iteratedDeriv_mul (hcd₁_ev.self_of_nhds.of_le le_top) (hcd₂_ev.self_of_nhds.of_le le_top)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hall (w - i) (Nat.sub_le w i), mul_zero]
  have hex₁' : ∃ k, iteratedDeriv k (fun t ↦ H₁ (a, t)) 0 ≠ 0 := ⟨hex₁.choose, hex₁.choose_spec.2⟩
  have hex₂' : ∃ k, iteratedDeriv k (fun t ↦ H₂ (a, t)) 0 ≠ 0 := ⟨hex₂.choose, hex₂.choose_spec.2⟩
  let k₁ := Nat.find hex₁'
  let k₂ := Nat.find hex₂'
  have hk₁_ne : iteratedDeriv k₁ (fun t ↦ H₁ (a, t)) 0 ≠ 0 := Nat.find_spec hex₁'
  have hk₁_lt : ∀ j < k₁, iteratedDeriv j (fun t ↦ H₁ (a, t)) 0 = 0 := fun j hj ↦
    not_not.mp (Nat.find_min hex₁' hj)
  have hk₂_ne : iteratedDeriv k₂ (fun t ↦ H₂ (a, t)) 0 ≠ 0 := Nat.find_spec hex₂'
  have hk₂_lt : ∀ j < k₂, iteratedDeriv j (fun t ↦ H₂ (a, t)) 0 = 0 := fun j hj ↦
    not_not.mp (Nat.find_min hex₂' hj)
  have hsum_eq : k₁ + k₂ = w := by
    have hmul := iteratedDeriv_mul_vanishOrder
      (hcd₁_ev.self_of_nhds.of_le le_top) (hcd₂_ev.self_of_nhds.of_le le_top)
      hk₁_lt hk₁_ne hk₂_lt hk₂_ne
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmul.2 (hprod_a.1 (k₁ + k₂) hlt)
    · exact hprod_a.2 (hmul.1 w hgt)
  have hne₁_ev : ∀ᶠ x in 𝓝 a, iteratedDeriv k₁ (fun t ↦ H₁ (x, t)) 0 ≠ 0 :=
    (continuousAt_iteratedDeriv_snd hH₁ k₁).eventually_ne hk₁_ne
  have hne₂_ev : ∀ᶠ x in 𝓝 a, iteratedDeriv k₂ (fun t ↦ H₂ (x, t)) 0 ≠ 0 :=
    (continuousAt_iteratedDeriv_snd hH₂ k₂).eventually_ne hk₂_ne
  refine ⟨k₁, by omega, ?_⟩
  filter_upwards [hprod, hcd₁_ev.filter_mono nhdsWithin_le_nhds,
    hcd₂_ev.filter_mono nhdsWithin_le_nhds,
    hne₁_ev.filter_mono nhdsWithin_le_nhds,
    hne₂_ev.filter_mono nhdsWithin_le_nhds] with x hx hcd₁ hcd₂ hx₁ hx₂
  refine ⟨fun j hj ↦ ?_, hx₁⟩
  by_contra hnz
  have hex_x1 : ∃ r, iteratedDeriv r (fun t ↦ H₁ (x, t)) 0 ≠ 0 := ⟨j, hnz⟩
  have hex_x2 : ∃ r, iteratedDeriv r (fun t ↦ H₂ (x, t)) 0 ≠ 0 := ⟨k₂, hx₂⟩
  let j₁ := Nat.find hex_x1
  let j₂ := Nat.find hex_x2
  have hj₁_le : j₁ ≤ j := Nat.find_min' hex_x1 hnz
  have hj₂_le : j₂ ≤ k₂ := Nat.find_min' hex_x2 hx₂
  have hmul := iteratedDeriv_mul_vanishOrder (hcd₁.of_le le_top) (hcd₂.of_le le_top)
    (fun r hr ↦ not_not.mp (Nat.find_min hex_x1 hr)) (Nat.find_spec hex_x1)
    (fun r hr ↦ not_not.mp (Nat.find_min hex_x2 hr)) (Nat.find_spec hex_x2)
  have hlt : j₁ + j₂ < w := by omega
  exact hmul.2 (hx.1 (j₁ + j₂) hlt)

/-- Auxiliary identity: along the monomial curve `x + t^c`, evaluating a polynomial
`g ∈ ℝ[x₁, ..., xₙ₊₁]` with semi-valuation `u` factors out `t ^ weight c u`, leaving a family
`Q : ℂ → ℂ[X]` of polynomials of degree `≤ (toPolyLast g).natDegree` with analytic coefficients
in `t` and value `Q 0 = (lazardResidue g x).map Complex.ofRealHom`. -/
private theorem map_monomialCurve_eq_C_pow_mul_residue {n : ℕ}
    {g : MvPolynomial (Fin (n + 1)) ℝ} (hg : g ≠ 0) (c : Fin n → ℕ) (x : Fin n → ℝ)
    {u : Fin n →₀ ℕ} (hu : lexLeastSemiVal g x = u) (hc : TauCeti.IsLazardEvaluator {u} c) :
    ∃ Q : ℂ → ℂ[X],
      (∀ t : ℂ, (Q t).natDegree ≤ (toPolyLast g).natDegree) ∧
      (∀ j ≤ (toPolyLast g).natDegree, AnalyticAt ℂ (fun t ↦ (Q t).coeff j) 0) ∧
      Q 0 = (lazardResidue g x).map Complex.ofRealHom ∧
      ∀ t : ℂ,
        (toPolyLast g).map (MvPolynomial.eval₂Hom Complex.ofRealHom
            (fun i ↦ (x i : ℂ) + t ^ c i)) =
          Polynomial.C (t ^ Finsupp.weight c u) * Q t := by
  classical
  let q : MvPolynomial (Fin n) (Polynomial ℝ) := toMvPolyPoly g
  have hq0 : q ≠ 0 := by
    rw [show q = MvPolynomial.optionEquivRight ℝ (Fin n) (MvPolynomial.rename finSuccEquivLast g)
      from toMvPolyPoly_eq g]
    exact (map_ne_zero_iff _ (MvPolynomial.optionEquivRight ℝ (Fin n)).injective).mpr
      ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ finSuccEquivLast.injective)).mpr hg)
  have hqval : q.lazardValuation (Polynomial.C ∘ x) = ((toLex u : Lex (Fin n →₀ ℕ)) :
      WithTop (Lex (Fin n →₀ ℕ))) := by
    rw [MvPolynomial.lazardValuation_eq_lazardExponent hq0]
    have hu' : q.lazardExponent (Polynomial.C ∘ x) = u := by
      simpa only [q, ← lexLeastSemiVal_eq] using hu
    rw [hu']
  let W := Finsupp.weight c u
  let P_poly : Polynomial (Polynomial ℝ) :=
    MvPolynomial.aeval (MvPolynomial.monomialCurve (Polynomial.C ∘ x) c) q
  have hP_lt (r : ℕ) (hr : r < W) : P_poly.coeff r = 0 :=
    MvPolynomial.coeff_aeval_monomialCurve_eq_zero_of_lt_weight hqval (Set.mem_singleton u) hc hr
  have hP_W : P_poly.coeff W = lazardResidue g x := by
    rw [MvPolynomial.coeff_aeval_monomialCurve_weight hqval (Set.mem_singleton u) hc, ← hu,
      lexLeastSemiVal_eq, lazardResidue_eq]
    exact MvPolynomial.coeff_taylor_lazardExponent q (Polynomial.C ∘ x)
  -- Bound the `Xₙ`-degree of every coefficient `P_poly.coeff r`.
  have hP_deg (r : ℕ) : (P_poly.coeff r).natDegree ≤ (toPolyLast g).natDegree := by
    have hq_deg (m : Fin n →₀ ℕ) : ((MvPolynomial.taylor (Polynomial.C ∘ x) q).coeff m).natDegree ≤
        (toPolyLast g).natDegree := by
      have hcoeff_bound : ∀ j, (toPolyLast g).natDegree < j →
          ((MvPolynomial.taylor (Polynomial.C ∘ x) q).coeff m).coeff j = 0 := by
        intro j hj
        have hsnoc := MvPolynomial.coeff_taylor_snoc (R := ℝ) (f := g) x 0 m j
        rw [Polynomial.taylor_zero] at hsnoc
        rw [show q = MvPolynomial.optionEquivRight ℝ (Fin n)
          (MvPolynomial.rename finSuccEquivLast g) from toMvPolyPoly_eq g, ← hsnoc]
        refine MvPolynomial.notMem_support_iff.mp
          (MvPolynomial.notMem_support_of_degreeOf_lt (Fin.last n) ?_)
        rw [MvPolynomial.degreeOf_taylor, Finsupp.snoc_last]
        have hdeg_eq : g.degreeOf (Fin.last n) = (toPolyLast g).natDegree := by
          rw [toPolyLast_eq, MvPolynomial.natDegree_optionEquivLeft]
          have hlast : finSuccEquivLast (Fin.last n) = none := finSuccEquivLast_last
          rw [← hlast, MvPolynomial.degreeOf_rename_of_injective finSuccEquivLast.injective]
        omega
      exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_bound
    rw [MvPolynomial.coeff_aeval_monomialCurve]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦ hq_deg m
  let N := P_poly.natDegree + 1
  let Q_poly : Polynomial (Polynomial ℝ) :=
    ∑ s ∈ Finset.range N, Polynomial.monomial s (P_poly.coeff (s + W))
  have hQ_coeff (s : ℕ) : Q_poly.coeff s = P_poly.coeff (s + W) := by
    simp only [Q_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hs : s < N
    · rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr hs)
        (fun b _ hb ↦ by simp [hb])]
      simp [Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have := Finset.mem_range.mp hb
        simp [show b ≠ s by omega]]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPQ : Polynomial.X ^ W * Q_poly = P_poly := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun r ↦ ?_)
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hr
    · rw [hQ_coeff, Nat.sub_add_cancel hr]
    · exact (hP_lt r (not_le.mp hr)).symm
  let fC : Polynomial ℝ →+* Polynomial ℂ := Polynomial.mapRingHom Complex.ofRealHom
  let Q : ℂ → ℂ[X] := fun t ↦ (Q_poly.map fC).eval (Polynomial.C t)
  have hQ_coeff_eval (t : ℂ) (j : ℕ) :
      (Q t).coeff j = ∑ s ∈ Finset.range N, ((P_poly.coeff (s + W)).coeff j : ℂ) * t ^ s := by
    have hQ_eval : Q t = ∑ s ∈ Finset.range N,
        Polynomial.C (t ^ s) * (P_poly.coeff (s + W)).map Complex.ofRealHom := by
      simp only [Q, Q_poly, Polynomial.map_sum, Polynomial.map_monomial, fC,
        Polynomial.coe_mapRingHom]
      rw [show (∑ x ∈ Finset.range N,
          monomial x (map Complex.ofRealHom (P_poly.coeff (x + W)))).eval (C t) =
          (Polynomial.evalRingHom (C t))
          (∑ x ∈ Finset.range N,
            monomial x (map Complex.ofRealHom (P_poly.coeff (x + W)))) from rfl,
        map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, ← Polynomial.C_pow]
      ring
    rw [hQ_eval, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, mul_comm]
  refine ⟨Q, fun t ↦ ?_, fun j _ ↦ ?_, ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [hQ_coeff_eval]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg (s + W)) hj),
      Complex.ofReal_zero, zero_mul]
  · have heq : (fun t : ℂ ↦ (Q t).coeff j) =
        fun t ↦ ∑ s ∈ Finset.range N, ((P_poly.coeff (s + W)).coeff j : ℂ) * t ^ s :=
      funext fun t ↦ hQ_coeff_eval t j
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun s _ ↦ analyticAt_const.mul (analyticAt_id.pow s)
  · simp only [Q, map_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hQ_coeff,
      zero_add, hP_W, fC, Polynomial.coe_mapRingHom]
  · have hstep := MvPolynomial.aeval_monomialCurve_map_optionEquivRight_eval
      Complex.ofRealHom (toPolyLast g) (fun i ↦ (x i : ℂ)) 1 c t
    simp only [one_smul, one_mul] at hstep
    rw [← hstep]
    have hmap_q : MvPolynomial.map fC (MvPolynomial.optionEquivRight ℝ (Fin n)
        ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm (toPolyLast g))) =
        MvPolynomial.map fC q := by
      congr 1
      dsimp only [q]
      rw [toMvPolyPoly_eq, toPolyLast_eq, AlgEquiv.symm_apply_apply]
    rw [hmap_q]
    have hmap_P : P_poly.map fC =
        MvPolynomial.aeval (MvPolynomial.monomialCurve (Polynomial.C ∘ fun i ↦ (x i : ℂ)) c)
          (MvPolynomial.map fC q) := by
      simp only [P_poly, MvPolynomial.aeval_def, Polynomial.algebraMap_eq,
        MvPolynomial.eval₂_map]
      rw [← Polynomial.coe_mapRingHom (f := fC), MvPolynomial.hom_eval₂]
      congr 1
      · exact RingHom.ext fun p ↦ by simp [fC]
      · funext i
        simp [MvPolynomial.monomialCurve_apply, fC]
    rw [← hmap_P, ← hPQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.C_pow]

/-- **Core Local Clopenness Lemma for Resultant Separation**: let `f, g ∈ ℝ[x₁, ..., xₙ₊₁]` with
`res(f, g) ≠ 0` lex-least invariant on a set `S ⊆ ℝⁿ`, let `D` be a `LazardDelineation` of `f` on
`S`, and assume `f` has no curtain on `S`. For any section `i : Fin D.count`:
1. The vanishing set `{x : S | g(x, D.root i x) = 0}` is clopen in `S`.
2. If in addition `g ≠ 0` has constant semi-valuation on `S`, then the Lazard-residue root set
   `{x : S | (lazardResidue g x.1).IsRoot (D.root i x)}` is clopen in `S`. -/
private theorem isClopen_section_vanishing {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation (fun _ : Unit ↦ f) S)
    (hno : ¬ HasCurtainAt f S)
    (hres_ne : (toPolyLast f).resultant (toPolyLast g) ≠ 0)
    (hres_inv : IsLexLeastInvariant ((toPolyLast f).resultant (toPolyLast g)) S)
    (i : Fin D.count) :
    IsClopen {x : S | MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g = 0} ∧
    (g ≠ 0 → (∀ x y : S, lexLeastSemiVal g x.1 = lexLeastSemiVal g y.1) →
      IsClopen {x : S | (lazardResidue g x.1).IsRoot (D.root i x)}) := by
  classical
  let df := (toPolyLast f).natDegree
  let dg := (toPolyLast g).natDegree
  let R := (toPolyLast f).resultant (toPolyLast g)
  have hf_ne : f ≠ 0 := fun h0 ↦ hno (h0 ▸ hasCurtainAt_zero S)
  have hno_pt : ∀ α ∈ S, ¬ HasCurtainAt f {α} :=
    (IsLazardDelineable.curtain_or_no_curtain hf_ne (isLazardDelineable_iff.mpr ⟨D⟩)).resolve_left
      hno
  have hmap_ne (x : S) : (toPolyLast f).map (MvPolynomial.eval x.1) ≠ 0 := by
    intro h0
    apply hno_pt x.1 x.2
    rw [hasCurtainAt_iff_map_eval_eq_zero]
    intro β hβ
    rw [mem_singleton_iff.mp hβ]
    exact h0
  have hres_f (x : S) : lazardResidue f x.1 = (toPolyLast f).map (MvPolynomial.eval x.1) :=
    lazardResidue_eq_map_of_not_curtain (hno_pt x.1 x.2)
  let m : ℕ := D.multiplicity () i
  have hm_pos : 0 < m := by
    obtain ⟨_, hpos⟩ := D.exists_multiplicity_pos i
    exact hpos
  have hmult_f (x : S) :
      ((toPolyLast f).map (MvPolynomial.eval x.1)).rootMultiplicity (D.root i x) = m := by
    rw [← hres_f x, lazardResidue_eq, toMvPolyPoly_eq]
    exact D.rootMultiplicity_root () i x
  -- Common local analytic factorization around any point `a : S`.
  have hlocal (a : S) :
      (∀ᶠ x : S in 𝓝 a,
        (MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g = 0 ↔
          MvPolynomial.eval (Fin.snoc a.1 (D.root i a)) g = 0)) ∧
      (g ≠ 0 → (∀ x y : S, lexLeastSemiVal g x.1 = lexLeastSemiVal g y.1) →
        ∀ᶠ x : S in 𝓝 a,
          ((lazardResidue g x.1).IsRoot (D.root i x) ↔
            (lazardResidue g a.1).IsRoot (D.root i a))) := by
    let vR : Fin n →₀ ℕ := R.lazardExponent a.1
    let ug : Fin n →₀ ℕ := lexLeastSemiVal g a.1
    obtain ⟨c, hc⟩ := TauCeti.exists_isLazardEvaluator (V := ({vR, ug} : Set (Fin n →₀ ℕ)))
      (Set.toFinite _)
    have hcR : TauCeti.IsLazardEvaluator {vR} c :=
      hc.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have hcG : TauCeti.IsLazardEvaluator {ug} c :=
      hc.mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let w : ℂ := (D.root i a : ℂ)
    let P₀ : ℂ[X] := ((toPolyLast f).map (MvPolynomial.eval a.1)).map Complex.ofRealHom
    have hP₀_ne : P₀ ≠ 0 :=
      (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr (hmap_ne a)
    have hP₀_mult : P₀.rootMultiplicity w = m := by
      dsimp only [P₀, w]
      rw [← Complex.ofRealHom_eq_coe,
        ← Polynomial.eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective]
      exact hmult_f a
    -- Choose `r > 0` isolating `w` from all other roots of `P₀`.
    let others : Finset ℂ := P₀.roots.toFinset.erase w
    obtain ⟨r, hr, hball_only⟩ : ∃ r > 0, ∀ z ∈ P₀.roots, z ≠ w → r < dist z w := by
      by_cases hne_o : others.Nonempty
      · let dmin := others.inf' hne_o fun z ↦ dist z w
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_inf'_iff]
          intro z hz
          exact dist_pos.mpr (Finset.ne_of_mem_erase hz)
        refine ⟨dmin / 2, half_pos hdmin_pos, fun z hz hzw ↦ ?_⟩
        have hzo : z ∈ others := Finset.mem_erase.mpr ⟨hzw, Multiset.mem_toFinset.mpr hz⟩
        have hle : dmin ≤ dist z w := Finset.inf'_le (fun u ↦ dist u w) hzo
        linarith
      · refine ⟨1, zero_lt_one, fun z hz hzw ↦ ?_⟩
        exact absurd ⟨z, Finset.mem_erase.mpr ⟨hzw, Multiset.mem_toFinset.mpr hz⟩⟩ hne_o
    have hne_sphere : ∀ z ∈ sphere w r, P₀.eval z ≠ 0 := by
      intro z hzs hev
      have hzroot : z ∈ P₀.roots := (Polynomial.mem_roots hP₀_ne).mpr hev
      have hzw : z ≠ w := by
        intro heq
        rw [heq, mem_sphere, dist_self] at hzs
        linarith
      have hlt := hball_only z hzroot hzw
      rw [mem_sphere] at hzs
      linarith
    -- Define the analytic polynomial families on `E = (Fin n → ℂ) × ℂ`.
    let aC : Fin n → ℂ := fun j ↦ (a.1 j : ℂ)
    let p₀ : (Fin n → ℂ) × ℂ := (aC, 0)
    let P : (Fin n → ℂ) × ℂ → ℂ[X] := fun p ↦
      (toPolyLast f).map (MvPolynomial.eval₂Hom Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j))
    let Q : (Fin n → ℂ) × ℂ → ℂ[X] := fun p ↦
      (toPolyLast g).map (MvPolynomial.eval₂Hom Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j))
    have hPp₀ : P p₀ = P₀ := by
      have hzero : (fun j : Fin n ↦ aC j + (0 : ℂ) ^ c j) = aC := by
        funext j
        rw [zero_pow (hc.pos j).ne', add_zero]
      have hcomp : MvPolynomial.eval₂Hom Complex.ofRealHom aC =
          Complex.ofRealHom.comp (MvPolynomial.eval a.1) := by
        ext j <;> simp [aC]
      simp only [P, p₀, hzero, hcomp, ← Polynomial.map_map, P₀]
    have hPdeg (p : (Fin n → ℂ) × ℂ) : (P p).natDegree ≤ df := Polynomial.natDegree_map_le
    have hQdeg (p : (Fin n → ℂ) × ℂ) : (Q p).natDegree ≤ dg := Polynomial.natDegree_map_le
    have heval₂_an (h : MvPolynomial (Fin n) ℝ) :
        AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦
          MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j) h) p₀ := by
      have hcoord (j : Fin n) : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.1 j + p.2 ^ c j) p₀ :=
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p₀ |>.add
          ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt p₀ |>.pow (c j))
      induction h using MvPolynomial.induction_on with
      | C r =>
        simpa only [MvPolynomial.eval₂_C] using analyticAt_const
      | add p₁ p₂ ih₁ ih₂ =>
        have : (fun p : (Fin n → ℂ) × ℂ ↦
            MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j) (p₁ + p₂)) =
            (fun p ↦ MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j) p₁) +
            (fun p ↦ MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j) p₂) := by
          funext p; exact MvPolynomial.eval₂_add _ _
        rw [this]
        exact ih₁.add ih₂
      | mul_X p₁ j ih =>
        have : (fun p : (Fin n → ℂ) × ℂ ↦
            MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j)
              (p₁ * MvPolynomial.X j)) =
            (fun p ↦ MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j) p₁) *
            (fun p ↦ p.1 j + p.2 ^ c j) := by
          funext p; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; rfl
        rw [this]
        exact ih.mul (hcoord j)
    have hPcoeff (j : ℕ) (_ : j ≤ df) : AnalyticAt ℂ (fun p ↦ (P p).coeff j) p₀ := by
      simpa only [P, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom] using
        heval₂_an ((toPolyLast f).coeff j)
    have hQcoeff (j : ℕ) (_ : j ≤ dg) : AnalyticAt ℂ (fun p ↦ (Q p).coeff j) p₀ := by
      simpa only [Q, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom] using
        heval₂_an ((toPolyLast g).coeff j)
    -- Apply holomorphic local factorization to `P` around `p₀`.
    obtain ⟨hk_le, hfac_ev, hFin_an, hFout_an⟩ :=
      exists_analytic_factor_near_root hr hPdeg hPcoeff (hPp₀ ▸ hne_sphere)
    let mRoots : (Fin n → ℂ) × ℂ → Multiset ℂ := fun p ↦ (P p).roots.filter (· ∈ ball w r)
    let F_in : (Fin n → ℂ) × ℂ → ℂ[X] := fun p ↦ ((mRoots p).map fun z ↦ X - C z).prod
    let F_out : (Fin n → ℂ) × ℂ → ℂ[X] := fun p ↦ P p /ₘ F_in p
    have hm_card : (mRoots p₀).card = m := by
      have hfilt : mRoots p₀ = Multiset.replicate m w := by
        rw [show mRoots p₀ = P₀.roots.filter (· ∈ ball w r) by simp [mRoots, hPp₀]]
        ext z
        rw [Multiset.count_filter, Multiset.count_replicate]
        split_ifs with hzb hzw hzw
        · rw [← hzw, Polynomial.count_roots, hP₀_mult]
        · by_contra hne0
          have hzroot : z ∈ P₀.roots := Multiset.count_ne_zero.mp hne0
          have hlt := hball_only z hzroot (Ne.symm hzw)
          rw [mem_ball] at hzb
          linarith
        · subst hzw
          exact absurd (mem_ball_self hr) hzb
        · rfl
      rw [hfilt, Multiset.card_replicate]
    -- Define the two analytic resultant factors `H₁` and `H₂`.
    let k : ℕ := (mRoots p₀).card
    let H₁ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ (F_in p).resultant (Q p) k dg
    let H₂ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ (F_out p).resultant (Q p) (df - k) dg
    have hH₁_an : AnalyticAt ℂ H₁ p₀ := analyticAt_resultant hFin_an hQcoeff
    have hH₂_an : AnalyticAt ℂ H₂ p₀ := analyticAt_resultant hFout_an hQcoeff
    -- Along `S`, the product `H₁ * H₂` has constant `t`-vanishing order `wR := weight c vR`.
    let wR : ℕ := Finsupp.weight c vR
    let emb : (Fin n → ℝ) → (Fin n → ℂ) := fun x j ↦ (x j : ℂ)
    have hemb_cont : Continuous emb := continuous_pi fun j ↦
      Complex.continuous_ofReal.comp (continuous_apply j)
    have hprod_eq : ∀ᶠ p in 𝓝 p₀, H₁ p * H₂ p =
        MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ p.1 j + p.2 ^ c j) R := by
      filter_upwards [hfac_ev] with p hp
      rcases hp with ⟨-, -, hdeg_in, hdeg_out, hmul⟩
      have hres_mul := Polynomial.resultant_mul_left_of_natDegree_le
        (f₁ := F_in p) (f₂ := F_out p) (g := Q p)
        (le_of_eq hdeg_in) hdeg_out (hQdeg p)
      rw [hmul, Nat.add_sub_cancel' hk_le] at hres_mul
      rw [← hres_mul]
      simpa only [P, Q, R, df, dg, MvPolynomial.coe_eval₂Hom] using
        Polynomial.resultant_map_map (MvPolynomial.eval₂Hom Complex.ofRealHom
          (fun j ↦ p.1 j + p.2 ^ c j)) (f := toPolyLast f) (g := toPolyLast g)
          (m := (toPolyLast f).natDegree) (n := (toPolyLast g).natDegree)
    have hprod_vanish : ∀ᶠ x in 𝓝[emb '' S] aC,
        (∀ j < wR, iteratedDeriv j (fun t ↦ H₁ (x, t) * H₂ (x, t)) 0 = 0) ∧
        iteratedDeriv wR (fun t ↦ H₁ (x, t) * H₂ (x, t)) 0 ≠ 0 := by
      have hcurried : ∀ᶠ x in 𝓝 aC, ∀ᶠ t in 𝓝 (0 : ℂ),
          H₁ (x, t) * H₂ (x, t) =
            MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ x j + t ^ c j) R := by
        rw [nhds_prod_eq] at hprod_eq
        exact hprod_eq.curry
      filter_upwards [hcurried.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxS
      obtain ⟨y, hyS, rfl⟩ := hxS
      let qR : Polynomial ℂ := (MvPolynomial.aeval (MvPolynomial.monomialCurve y c) R).map
        Complex.ofRealHom
      have hqR_eval (t : ℂ) : qR.eval t =
          MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ (y j : ℂ) + t ^ c j) R := by
        simp only [qR, Polynomial.eval_map, MvPolynomial.aeval_def, Polynomial.algebraMap_eq,
          MvPolynomial.eval₂_eq']
        rw [show Polynomial.eval₂ Complex.ofRealHom t _ =
            Polynomial.eval₂RingHom Complex.ofRealHom t _ from rfl, map_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Complex.ofRealHom_eq_coe]
        congr 1
        rw [show Polynomial.eval₂ Complex.ofRealHom t _ =
            Polynomial.eval₂RingHom Complex.ofRealHom t _ from rfl, map_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [MvPolynomial.monomialCurve_apply, Polynomial.eval₂_pow, Polynomial.eval₂_add,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hfun_ev : (fun t ↦ H₁ (emb y, t) * H₂ (emb y, t)) =ᶠ[𝓝 (0 : ℂ)]
          fun t ↦ qR.eval t :=
        hx.mono fun t ht ↦ ht.trans (hqR_eval t).symm
      have hRval : R.lazardValuation y = toLex vR := by
        have hinv := isLexLeastInvariant_iff.mp hres_inv y hyS a.1 a.2
        change R.lazardValuation y = R.lazardValuation a.1 at hinv
        rw [hinv]
        exact MvPolynomial.lazardValuation_eq_lazardExponent hres_ne a.1
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [hfun_ev.iteratedDeriv_eq j, iteratedDeriv_eval_poly_zero, Polynomial.coeff_map,
          MvPolynomial.coeff_aeval_monomialCurve_eq_zero_of_lt_weight hRval (Set.mem_singleton vR)
            hcR hj,
          map_zero, mul_zero]
      · rw [hfun_ev.iteratedDeriv_eq wR, iteratedDeriv_eval_poly_zero, Polynomial.coeff_map,
          MvPolynomial.coeff_aeval_monomialCurve_weight hRval (Set.mem_singleton vR) hcR]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero wR))
          (Complex.ofReal_ne_zero.mpr
            (MvPolynomial.coeff_taylor_ne_zero_of_lazardValuation_eq hRval))
    -- Apply the vanishing-order pinch lemma to obtain locally constant `t`-vanishing order of `H₁`.
    obtain ⟨k₁, -, hk₁_ev⟩ := eventually_vanishOrder_eq_of_mul_const hH₁_an hH₂_an
      (mem_image_of_mem emb a.2) hprod_vanish
    -- Pull back to `x : S` near `a`, and identify `F_in (emb x, 0) = (X - C (D.root i x : ℂ)) ^ k`.
    have hemb_S : Tendsto (fun x : S ↦ emb x.1) (𝓝 a) (𝓝[emb '' S] aC) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hemb_cont.comp continuous_subtype_val).continuousAt
        (Eventually.of_forall fun x ↦ mem_image_of_mem emb x.2)
    have hcont_p0 : ContinuousAt (fun x : S ↦ (emb x.1, (0 : ℂ))) a :=
      ((hemb_cont.comp continuous_subtype_val).continuousAt).prodMk continuousAt_const
    have hroot_near : ∀ᶠ x : S in 𝓝 a, (D.root i x : ℂ) ∈ ball w r := by
      have hcont_r : ContinuousAt (fun x : S ↦ (D.root i x : ℂ)) a :=
        Complex.continuous_ofReal.continuousAt.comp (D.continuous_root i).continuousAt
      exact hcont_r.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hFin_at_zero : ∀ᶠ x : S in 𝓝 a,
        F_in (emb x.1, 0) = (X - C (D.root i x : ℂ)) ^ k := by
      filter_upwards [hcont_p0.eventually hfac_ev, hroot_near] with x hx hxr
      rcases hx with ⟨hcard, -, -, -, -⟩
      have hPx0 : P (emb x.1, 0) = ((toPolyLast f).map (MvPolynomial.eval x.1)).map
          Complex.ofRealHom := by
        have hzero : (fun j : Fin n ↦ emb x.1 j + (0 : ℂ) ^ c j) = emb x.1 := by
          funext j; rw [zero_pow (hc.pos j).ne', add_zero]
        have hcomp : MvPolynomial.eval₂Hom Complex.ofRealHom (emb x.1) =
            Complex.ofRealHom.comp (MvPolynomial.eval x.1) := by
          ext j <;> simp [emb]
        simp only [P, hzero, hcomp, ← Polynomial.map_map]
      have hmult_x : (P (emb x.1, 0)).rootMultiplicity (D.root i x : ℂ) = k := by
        rw [hPx0, ← Complex.ofRealHom_eq_coe,
          ← Polynomial.eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective,
          hmult_f x, ← hm_card]
      have hle_rep : Multiset.replicate k (D.root i x : ℂ) ≤ mRoots (emb x.1, 0) := by
        rw [Multiset.le_iff_count]
        intro z
        rw [Multiset.count_replicate]
        split_ifs with hzx
        · subst hzx
          rw [Multiset.count_filter_of_pos hxr, Polynomial.count_roots, hmult_x]
        · exact Nat.zero_le _
      have heq_m : mRoots (emb x.1, 0) = Multiset.replicate k (D.root i x : ℂ) :=
        (Multiset.eq_of_le_of_card_le hle_rep (by rw [hcard, Multiset.card_replicate])).symm
      simp only [F_in, heq_m, Multiset.map_replicate, Multiset.prod_replicate]
    -- Part 1: `g(x, D.root i x) = 0 ↔ k₁ > 0` for `x : S` near `a`.
    have hpart1 : ∀ᶠ x : S in 𝓝 a,
        (MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g = 0 ↔
          MvPolynomial.eval (Fin.snoc a.1 (D.root i a)) g = 0) := by
      have hiff : ∀ᶠ x : S in 𝓝 a,
          (MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g = 0 ↔ 0 < k₁) := by
        filter_upwards [hemb_S.eventually hk₁_ev, hFin_at_zero] with x hx hFin0
        have hQx0 : Q (emb x.1, 0) = ((toPolyLast g).map (MvPolynomial.eval x.1)).map
            Complex.ofRealHom := by
          have hzero : (fun j : Fin n ↦ emb x.1 j + (0 : ℂ) ^ c j) = emb x.1 := by
            funext j; rw [zero_pow (hc.pos j).ne', add_zero]
          have hcomp : MvPolynomial.eval₂Hom Complex.ofRealHom (emb x.1) =
              Complex.ofRealHom.comp (MvPolynomial.eval x.1) := by
            ext j <;> simp [emb]
          simp only [Q, hzero, hcomp, ← Polynomial.map_map]
        have hH1_zero : H₁ (emb x.1, 0) =
            ((MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g : ℂ)) ^ k := by
          dsimp only [H₁]
          rw [hFin0, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ (hQdeg _), hQx0,
            ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe,
            ← eval_snoc_eq_eval_map_toPolyLast]
        have hH1_zero_iff : H₁ (emb x.1, 0) = 0 ↔ 0 < k₁ := by
          constructor
          · intro h0
            by_contra hle
            have hk10 : k₁ = 0 := Nat.eq_zero_of_not_pos hle
            have hne := hx.2
            rw [hk10, iteratedDeriv_zero] at hne
            exact hne h0
          · intro hpos
            have h0 := hx.1 0 hpos
            rwa [iteratedDeriv_zero] at h0
        rw [← hH1_zero_iff, hH1_zero, pow_eq_zero_iff (show k ≠ 0 by omega),
          Complex.ofReal_eq_zero]
      have ha_iff := hiff.self_of_nhds
      exact hiff.mono fun x hx ↦ hx.trans ha_iff.symm
    -- Part 2: with constant semi-valuation `ug`, `(g_x).IsRoot (D.root i x) ↔ k * Wg < k₁`.
    refine ⟨hpart1, fun hg0 hsemi_const ↦ ?_⟩
    let Wg : ℕ := Finsupp.weight c ug
    have hiff2 : ∀ᶠ x : S in 𝓝 a,
        ((lazardResidue g x.1).IsRoot (D.root i x) ↔ k * Wg < k₁) := by
      have hcd₁_ev : ∀ᶠ x : S in 𝓝 a, ∀ j ≤ k,
          AnalyticAt ℂ (fun t ↦ (F_in (emb x.1, t)).coeff j) 0 := by
        have hall_an : ∀ᶠ p in 𝓝 p₀, ∀ j ≤ k, AnalyticAt ℂ (fun q ↦ (F_in q).coeff j) p :=
          (eventually_all_finset (Finset.range (k + 1))).2
            (fun j hj ↦
              (hFin_an j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).eventually_analyticAt)
            |>.mono fun p hp j hj ↦ hp j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        filter_upwards [hcont_p0.eventually hall_an] with x hx j hj
        have hline : AnalyticAt ℂ (fun t : ℂ ↦ (emb x.1, t)) 0 := by
          have heq : (fun t : ℂ ↦ (emb x.1, t)) =
              fun t ↦ (emb x.1, (0 : ℂ)) + ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ t := by
            funext t; simp
          rw [heq]
          exact analyticAt_const.add ((ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).analyticAt 0)
        exact (hx j hj).comp hline
      filter_upwards [hemb_S.eventually hk₁_ev, hFin_at_zero, hcd₁_ev] with x hx hFin0 hFin_t_an
      obtain ⟨Qt, hQt_deg, hQt_an, hQt_zero, hQ_fac⟩ :=
        map_monomialCurve_eq_C_pow_mul_residue hg0 c x.1 (hsemi_const x a) hcG
      let Htilde : ℂ → ℂ := fun t ↦ (F_in (emb x.1, t)).resultant (Qt t) k dg
      have hHtilde_an : AnalyticAt ℂ Htilde 0 := analyticAt_resultant hFin_t_an hQt_an
      have hH1_fac : (fun t ↦ H₁ (emb x.1, t)) = (fun t ↦ t ^ (k * Wg)) * Htilde := by
        funext t
        dsimp only [H₁, Pi.mul_apply, Htilde, Q, emb]
        rw [hQ_fac t, Polynomial.resultant_C_mul_right, ← pow_mul, mul_comm Wg k]
      have hHtilde0 : Htilde 0 = Complex.ofReal ((lazardResidue g x.1).eval (D.root i x)) ^ k := by
        dsimp only [Htilde]
        rw [hFin0, hQt_zero, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ (hQt_zero ▸ hQt_deg 0),
          ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
      have hcd_pow : ContDiffAt ℂ ⊤ (fun t : ℂ ↦ t ^ (k * Wg)) 0 :=
        (contDiff_id.pow (k * Wg)).contDiffAt
      have hderiv_lt : ∀ j < k * Wg, iteratedDeriv j (fun t ↦ H₁ (emb x.1, t)) 0 = 0 := by
        intro j hj
        rw [hH1_fac, iteratedDeriv_mul (hcd_pow.of_le le_top)
          (hHtilde_an.contDiffAt.of_le le_top)]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr' : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.cast_zero,
          mul_zero, zero_mul]
      have hderiv_eq : iteratedDeriv (k * Wg) (fun t ↦ H₁ (emb x.1, t)) 0 =
          ((k * Wg).factorial : ℂ) * Htilde 0 := by
        rw [hH1_fac, iteratedDeriv_mul (hcd_pow.of_le le_top)
          (hHtilde_an.contDiffAt.of_le le_top)]
        rw [Finset.sum_eq_single_of_mem (k * Wg) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
        · simp [Nat.descFactorial_self, iteratedDeriv_zero]
        · intro r _ hne
          rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            Nat.cast_zero, mul_zero, zero_mul]
      have hk1_ge : k * Wg ≤ k₁ := by
        by_contra hlt
        exact hx.2 (hderiv_lt k₁ (not_le.mp hlt))
      have hHtilde0_iff : Htilde 0 = 0 ↔ k * Wg < k₁ := by
        constructor
        · intro h0
          refine lt_of_le_of_ne hk1_ge fun heq ↦ ?_
          have hne := hx.2
          rw [← heq, hderiv_eq, h0, mul_zero] at hne
          exact hne rfl
        · intro hlt
          have h0 := hx.1 (k * Wg) hlt
          rw [hderiv_eq] at h0
          exact (mul_eq_zero.mp h0).resolve_left
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [Polynomial.IsRoot.def, ← Complex.ofReal_eq_zero,
        ← pow_eq_zero_iff (show k ≠ 0 by omega), ← hHtilde0, hHtilde0_iff]
    have ha_iff2 := hiff2.self_of_nhds
    exact hiff2.mono fun x hx ↦ hx.trans ha_iff2.symm
  -- Turn local constancy into clopenness in `S`.
  refine ⟨⟨?_, ?_⟩, fun hg0 hsemi ↦ ⟨?_, ?_⟩⟩
  · rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro a ha
    exact (hlocal a).1.mono fun x hx h0 ↦ ha (hx.mp h0)
  · rw [isOpen_iff_eventually]
    intro a ha
    exact (hlocal a).1.mono fun x hx ↦ hx.mpr ha
  · rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro a ha
    exact ((hlocal a).2 hg0 hsemi).mono fun x hx h0 ↦ ha (hx.mp h0)
  · rw [isOpen_iff_eventually]
    intro a ha
    exact ((hlocal a).2 hg0 hsemi).mono fun x hx ↦ hx.mpr ha

/-- **Generalized Theorem 2 (Lazard-residue separation)**: let `f, g ∈ ℝ[x₁, ..., xₙ₊₁]` with
`g ≠ 0` and `res(f, g) ≠ 0`, and let `S ⊆ ℝⁿ` be connected. Suppose `f` has a `LazardDelineation`
`D` over `S` with no curtain on `S`, `res(f, g)` is lex-least invariant on `S`, and `g` has
constant lex-least semi-valuation on `S`. Then on every Lazard section `i` of `f` over `S`, the
Lazard residue `g_α(D.root i α)` either vanishes identically on `S` or never vanishes on `S`. -/
theorem lazardResidue_isRoot_const_on_section {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hconn : IsPreconnected S)
    (D : LazardDelineation (fun _ : Unit ↦ f) S)
    (hno : ¬ HasCurtainAt f S)
    (hg : g ≠ 0) (hsemi : ∀ x y : S, lexLeastSemiVal g x.1 = lexLeastSemiVal g y.1)
    (hres_ne : (toPolyLast f).resultant (toPolyLast g) ≠ 0)
    (hres_inv : IsLexLeastInvariant ((toPolyLast f).resultant (toPolyLast g)) S)
    (i : Fin D.count) (x y : S) :
    (lazardResidue g x.1).IsRoot (D.root i x) ↔ (lazardResidue g y.1).IsRoot (D.root i y) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  have hclopen := (isClopen_section_vanishing D hno hres_ne hres_inv i).2 hg hsemi
  let U : Set S := {z : S | (lazardResidue g z.1).IsRoot (D.root i z)}
  have hmem (z : S) : z ∈ U ↔ (lazardResidue g z.1).IsRoot (D.root i z) := Iff.rfl
  rw [← hmem x, ← hmem y]
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · change U = ∅ at hemp
    rw [hemp]
    simp
  · change U = univ at huniv
    rw [huniv]
    simp

/-- **Theorem 2** (`thm:signinvariant`, `main.tex:608-615`, Nair 2021 Theorem 18): let
`f, g ∈ ℝ[x₁, ..., xₙ₊₁]` have nonzero resultant `res(f, g)`, let `S ⊆ ℝⁿ` be connected, and
suppose `f` has a `LazardDelineation` `D` on `S`, `res(f, g)` is lex-least invariant on `S`, and
`V_f` does not have a curtain on `S`. Then `g` is sign-invariant in each Lazard section of `f`
over `S`. -/
theorem signInvariant_on_lazardSections_of_resultant {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hconn : IsPreconnected S)
    (D : LazardDelineation (fun _ : Unit ↦ f) S)
    (hno : ¬ HasCurtainAt f S)
    (hres_ne : (toPolyLast f).resultant (toPolyLast g) ≠ 0)
    (hres_inv : IsLexLeastInvariant ((toPolyLast f).resultant (toPolyLast g)) S)
    (i : Fin D.count) :
    SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g)
      (sectionSet D.root i) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  have hclopen := (isClopen_section_vanishing D hno hres_ne hres_inv i).1
  let U : Set S := {x : S | MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g = 0}
  have hmem (x : S) : x ∈ U ↔ MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) g = 0 := Iff.rfl
  refine (isPreconnected_sectionSet (D.continuous_root i)).signInvariant_of_eq_zero_iff
    ((MvPolynomial.continuous_eval (p := g)).comp
      ((continuous_subtype_val.comp continuous_fst).finSnoc
        (A := fun _ ↦ ℝ) continuous_snd)).continuousOn fun z hz z' hz' ↦ ?_
  rw [← mem_sectionSet.mp hz, ← mem_sectionSet.mp hz', ← hmem z.1, ← hmem z'.1]
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · change U = ∅ at hemp
    rw [hemp]
    simp
  · change U = univ at huniv
    rw [huniv]
    simp

end HolomorphicFactorization

end Papers.arxiv_2302_05813
