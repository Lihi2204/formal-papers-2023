module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Verbiest, Julian Koellermeier,
   "Capturing vertical information in radially symmetric flow using hyperbolic shallow water
   moment equations", arXiv:2302.07952 (v2), https://arxiv.org/abs/2302.07952v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shifted Legendre Basis, Moment Tensors, and Sigma-Coordinate Reductions

Formalizes in Lean under standard Lean axioms Sections 2.1–2.2 of
`axisymmetric/HASWME.tex` (`arXiv:2302.07952v2`):

1. **Classical and shifted normalized Legendre basis on `[0, 1]`**: $L^2([-1, 1])$
   orthogonality `integral_legendre_mul_legendre`, Legendre basis expansion
   `exists_eq_sum_legendre`, and derivative telescoping identity
   `derivative_legendre_succ_two_sub`; shifted polynomial definition `phiPoly`, evaluations `phi`
   (`phi_zero`–`phi_three`), Rodrigues' formula `phiPoly_eq_rodrigues`, identification
   `phi_eq_legendre_eval` with classical Legendre polynomials, $L^2([0, 1])$ orthogonality
   `integral_phi_mul`, and exact antiderivative `integral_phi_zero_to_zeta`.
2. **Projection tensors and closed forms**: Conservative triple-product tensor `coeffA`,
   non-conservative coupling tensor `coeffB`, viscous stiffness tensor `coeffC`, closed-form
   evaluations (`coeffA_eq_one_right`, `coeffB_eq_one_right`, `coeffC_eq`), and explicit low-order
   entries.
3. **Hydrostatic pressure, $\sigma$-coordinates, and Galerkin projections**: Hydrostatic pressure
   profile `hydrostaticPressure`, $\sigma$-coordinate integral and chain-rule lemmas
   (`integral_sigmaCoord_eq`, `hasDerivAt_sigmaCoord_x`, `hasDerivAt_sigmaCoord_z`), polynomial
   velocity expansion `sigmaVel`, vertical coupling integral `vertCouplingInt`, and Galerkin
   projection identities (`integral_phi_mul_sigmaVel_mul_sigmaVel`,
   `integral_deriv_phi_mul_sigmaVel_mul_vertCoupling`, `galerkin_viscous_zero`,
   `galerkin_viscous_mode`).

## Main declarations

* `integral_legendre_mul_legendre`, `exists_eq_sum_legendre`, `derivative_legendre_succ_two_sub`.
* `phiPoly`, `phi`, `phiPoly_eq_rodrigues`, `phi_eq_legendre_eval`, `phi_zero`, `phi_one`,
  `phi_two`, `phi_three`, `integral_phi_mul`, `integral_phi_zero_to_zeta`.
* `coeffA`, `coeffB`, `coeffC`, `coeffA_eq_one_right`, `coeffB_eq_one_right`,
  `coeffA_add_coeffB_eq_one_right`, `coeffC_eq`.
* `hydrostaticPressure`, `integral_hydrostaticPressure_r_force`, `integral_sigmaCoord_eq`,
  `hasDerivAt_sigmaCoord_x`, `hasDerivAt_sigmaCoord_z`.
* `sigmaVel`, `integral_sigmaVel_eq`, `integral_sigmaVel_mul_phi_eq`,
  `integral_sigmaVel_mul_sigmaVel`, `integral_phi_mul_sigmaVel_mul_sigmaVel`,
  `vertCouplingInt`, `integral_deriv_phi_mul_sigmaVel_mul_vertCoupling`,
  `galerkin_viscous_zero`, `galerkin_viscous_mode`.

## Source correspondence

* `axisymmetric/HASWME.tex` (Sections 2.1–2.2, `HASWME.tex:6-121`:
  cylindrical reference equations `initialSystemCyl1`–`initialSystemCyl4`, hydrostatic pressure,
  $\sigma$-coordinates `refsystemcylindrical1`–`refsystemcylindrical3`, shifted Legendre
  polynomials `legendre`, velocity expansions, Newtonian closure, and Galerkin projection tensors
  and source terms `eq:ProjectedMomentumBalanceRadial`, `eq:ProjectedMomentumBalanceAngular`).

## Formalization Notes (`arXiv:2302.07952v2`)

* Section 2.1 writes $\xi \in [0, 1]$ (`HASWME.tex:20`) instead of $\zeta \in [0, 1]$
  (`HASWME.tex:22`) when introducing $\sigma$-coordinates, and writes $e_y$ instead of $e_\theta$
  in the angular momentum balance (`refsystemcylindrical3`, `HASWME.tex:37`).
* `HASWME.tex:13` (`initialSystemCyl4`) prints the vertical hydrostatic balance as
  $0 = -\frac{1}{\rho}\partial_z p + g e_z$, whereas $p = (h_s - z)\rho g e_z$
  (`HASWME.tex:17`) satisfies $\partial_z p = -\rho g e_z$ and hence
  $\frac{1}{\rho}\partial_z p + g e_z = 0$ (`hydrostaticPressure_z_eq_zero`; counterexample
  `erratum_hydrostaticPressure_z_sign` in `LowOrderAndErrata.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open MeasureTheory Polynomial
open scoped BigOperators Interval Topology

@[fun_prop] private lemma continuous_poly_eval (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  p.differentiable.continuous
private lemma iint {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable 0 1

-- ## 1. Shifted normalized Legendre basis on `[0, 1]`

/-- The `j`-th shifted Legendre polynomial on `[0, 1]` over `ℝ`. -/
def phiPoly (j : ℕ) : ℝ[X] := (Polynomial.shiftedLegendre j).map (algebraMap ℤ ℝ)
lemma phiPoly_def (j : ℕ) :
    phiPoly j = (Polynomial.shiftedLegendre j).map (algebraMap ℤ ℝ) := rfl

/-- Evaluation of the `j`-th shifted Legendre basis polynomial at `ζ : ℝ`. -/
def phi (j : ℕ) (ζ : ℝ) : ℝ := (phiPoly j).eval ζ
lemma phi_def (j : ℕ) : phi j = fun ζ ↦ (phiPoly j).eval ζ := rfl
@[grind =] lemma phi_apply (j : ℕ) (ζ : ℝ) : phi j ζ = (phiPoly j).eval ζ := rfl

/-- Rodrigues' formula: $\phi_j = \frac{1}{j!} \frac{d^j}{dX^j}(X - X^2)^j$. -/
theorem phiPoly_eq_rodrigues (j : ℕ) :
    phiPoly j = C (1 / (j.factorial : ℝ)) * derivative^[j] ((X - X ^ 2) ^ j) := by
  have hZ := Polynomial.factorial_mul_shiftedLegendre_eq j
  rw [show (X : ℤ[X]) ^ j * (1 - X) ^ j = (X - X ^ 2) ^ j by
    rw [← mul_pow, mul_one_sub, ← pow_two] ] at hZ
  have hR := congr_arg (Polynomial.map (algebraMap ℤ ℝ)) hZ
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.iterate_derivative_map,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.map_X] at hR
  have hR' : C (j.factorial : ℝ) * phiPoly j = derivative^[j] ((X - X ^ 2) ^ j) := by
    simpa [phiPoly_def, eq_intCast] using hR
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  calc phiPoly j = (C (1 / (j.factorial : ℝ)) * C (j.factorial : ℝ)) * phiPoly j := by
        rw [← C_mul, one_div_mul_cancel hfac, C_1, one_mul]
    _ = C (1 / (j.factorial : ℝ)) * derivative^[j] ((X - X ^ 2) ^ j) := by rw [mul_assoc, hR']

/-- Identification with classical Legendre polynomials: $\phi_j(\zeta) = P_j(1 - 2\zeta)$. -/
theorem phi_eq_legendre_eval (j : ℕ) (ζ : ℝ) :
    phi j ζ = (Polynomial.legendre j).eval (1 - 2 * ζ) := by
  rw [Polynomial.legendre_eval, show (1 - (1 - 2 * ζ)) / 2 = ζ by ring, aeval_def,
    eval₂_eq_eval_map, phi_apply, phiPoly_def]

@[simp, grind =] theorem phi_zero (ζ : ℝ) : phi 0 ζ = 1 := by simp [phi_eq_legendre_eval]
@[simp, grind =] theorem phi_one (ζ : ℝ) : phi 1 ζ = 1 - 2 * ζ := by simp [phi_eq_legendre_eval]
/-- Explicit quadratic shifted Legendre polynomial $\phi_2(\zeta) = 6\zeta^2 - 6\zeta + 1$. -/
theorem phi_two (ζ : ℝ) : phi 2 ζ = 6 * ζ ^ 2 - 6 * ζ + 1 := by
  rw [phi_eq_legendre_eval, Polynomial.legendre_two]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
/-- Explicit cubic shifted Legendre polynomial
$\phi_3(\zeta) = -20\zeta^3 + 30\zeta^2 - 12\zeta + 1$. -/
theorem phi_three (ζ : ℝ) : phi 3 ζ = -20 * ζ ^ 3 + 30 * ζ ^ 2 - 12 * ζ + 1 := by
  rw [phi_apply, phiPoly_def, ← eval₂_eq_eval_map, Polynomial.shiftedLegendre]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    eval₂_add, eval₂_mul, eval₂_X_pow, eq_intCast]
  norm_num [Nat.choose]
  ring
@[simp, grind =] theorem phi_eval_zero (j : ℕ) : phi j 0 = 1 := by
  rw [phi_eq_legendre_eval]
  simpa [show (1 : ℝ) - 2 * 0 = 1 by ring] using Polynomial.legendre_eval_one j
@[simp, grind =] theorem phi_eval_one (j : ℕ) : phi j 1 = (-1 : ℝ) ^ j := by
  rw [phi_eq_legendre_eval]
  simpa [show (1 : ℝ) - 2 * 1 = -1 by ring] using Polynomial.legendre_eval_neg_one j
/-- Symmetry about $\zeta = 1/2$: $\phi_j(1 - \zeta) = (-1)^j \phi_j(\zeta)$. -/
theorem phi_symm (j : ℕ) (ζ : ℝ) : phi j (1 - ζ) = (-1 : ℝ) ^ j * phi j ζ := by
  rw [phi_eq_legendre_eval, phi_eq_legendre_eval,
    show 1 - 2 * (1 - ζ) = -(1 - 2 * ζ) by ring, Polynomial.legendre_eval_neg]
/-- Continuity of the shifted Legendre basis function `phi j`. -/
@[fun_prop] theorem continuous_phi (j : ℕ) : Continuous (phi j) := by
  rw [phi_def]; exact continuous_poly_eval (phiPoly j)
/-- Derivative of `phi j` at `ζ` via `derivative (phiPoly j)`. -/
theorem hasDerivAt_phi (j : ℕ) (ζ : ℝ) :
    HasDerivAt (phi j) ((derivative (phiPoly j)).eval ζ) ζ := (phiPoly j).hasDerivAt ζ

private lemma degree_lt_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (h : p = 0 ∨ p.natDegree < n) :
    p.degree < (n : WithBot ℕ) := by
  rcases h with rfl | h
  · simp
  · by_cases hp0 : p = 0
    · simp [hp0]
    · rwa [degree_eq_natDegree hp0, Nat.cast_lt]

private lemma eval_sum_C_legendre (m : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ Finset.range m, C (c k) * Polynomial.legendre k).eval t =
      ∑ k ∈ Finset.range m, c k * (Polynomial.legendre k).eval t := by
  change (Polynomial.evalRingHom t) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- $L^2([-1, 1])$ orthogonality and normalization of classical real Legendre polynomials. -/
theorem integral_legendre_mul_legendre (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 := by
  have hfun : (fun t : ℝ ↦ (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t) =
      fun t ↦ Real.assocLegendre m 0 t * Real.assocLegendre k 0 t := by
    ext t; simp [Real.assocLegendre_zero_right]
  rw [hfun]
  split_ifs with hmk
  · subst hmk
    have hself :=
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self (n := m) (m := 0) (by simp)
    simpa [Nat.factorial_ne_zero] using hself
  · exact SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 hmk

/-- Every real polynomial of degree `< n` is a linear combination of `Polynomial.legendre k` for
`k < n`. -/
theorem exists_eq_sum_legendre {p : ℝ[X]} {n : ℕ} (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range n, C (c k) * Polynomial.legendre k := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by
      by_contra hne; rw [degree_eq_natDegree hne, Nat.cast_lt] at hp; omega
    exact ⟨fun _ ↦ 0, by simp [hp0]⟩
  | succ n ih =>
    by_cases hlt : p.degree < (n : WithBot ℕ)
    · obtain ⟨c, hc⟩ := ih hlt
      refine ⟨fun k ↦ if k < n then c k else 0, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      rw [hc]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    · have hp_ne : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.natDegree = n := by
        rw [degree_eq_natDegree hp_ne] at hp hlt
        have hlt1 := Nat.cast_lt.mp hp
        have hge : ¬ p.natDegree < n := fun h ↦ hlt (Nat.cast_lt.mpr h)
        omega
      let α : ℝ := p.leadingCoeff / (Polynomial.legendre n).leadingCoeff
      let q : ℝ[X] := p - C α * Polynomial.legendre n
      have hq_deg : q.degree < (n : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · exact degree_lt_of_natDegree_lt (Or.inl hq0)
        · refine degree_lt_of_natDegree_lt (Or.inr (lt_of_le_of_ne ((natDegree_sub_le _ _).trans
            (max_le hdeg.le ((natDegree_C_mul_le _ _).trans (Polynomial.natDegree_legendre n).le)))
            fun hq_eq ↦ leadingCoeff_ne_zero.mpr hq0 ?_))
          rw [leadingCoeff, hq_eq]
          simp only [q, coeff_sub, coeff_C_mul,
            show p.coeff n = p.leadingCoeff by rw [← hdeg, coeff_natDegree],
            show (Polynomial.legendre n).coeff n = (Polynomial.legendre n).leadingCoeff by
              rw [leadingCoeff, Polynomial.natDegree_legendre], α]
          field_simp [leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero n)]; ring
      obtain ⟨c, hc⟩ := ih hq_deg
      refine ⟨fun k ↦ if k < n then c k else α, ?_⟩
      rw [Finset.sum_range_succ]; simp only [lt_irrefl, ↓reduceIte]
      have hsum : ∑ k ∈ Finset.range n, C (if k < n then c k else α) * Polynomial.legendre k =
          q := by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
      rw [hsum]; dsimp only [q]; ring

/-- Telescoping derivative identity $P_{n+2}' - P_n' = (2n + 3) P_{n+1}$ for real Legendre
polynomials. -/
theorem derivative_legendre_succ_two_sub (n : ℕ) :
    derivative (Polynomial.legendre (n + 2)) - derivative (Polynomial.legendre n) =
      C (2 * (n : ℝ) + 3) * Polynomial.legendre (n + 1) := by
  let F : ℝ[X] := Polynomial.legendre (n + 2) - Polynomial.legendre n
  let D : ℝ[X] := derivative (Polynomial.legendre (n + 2)) - derivative (Polynomial.legendre n)
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre (n := n + 2) (p := D) <|
    degree_lt_of_natDegree_lt <| Or.inr <| (natDegree_sub_le _ _).trans_lt <| max_lt
      ((natDegree_derivative_le _).trans_lt (by rw [Polynomial.natDegree_legendre]; omega))
      ((natDegree_derivative_le _).trans_lt (by rw [Polynomial.natDegree_legendre]; omega))
  have hint_sum (m : ℕ) (d : ℕ → ℝ) (k : ℕ) :
      ∫ t in (-1 : ℝ)..1, (∑ j ∈ Finset.range m, C (d j) * Polynomial.legendre j).eval t *
          (Polynomial.legendre k).eval t =
        if k < m then d k * (2 / (2 * (k : ℝ) + 1)) else 0 := by
    rw [show (fun t ↦ (∑ j ∈ Finset.range m, C (d j) * Polynomial.legendre j).eval t *
          (Polynomial.legendre k).eval t) = fun t ↦ ∑ j ∈ Finset.range m,
          d j * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t) by
        ext t; rw [eval_sum_C_legendre, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable
        (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    split_ifs with hkm
    · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_range.mpr hkm) hk)]
      simp
    · exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show j ≠ k by omega]
  have hc_zero : ∀ k < n + 1, c k = 0 := fun k hk ↦ by
    obtain ⟨d, hd⟩ := exists_eq_sum_legendre (n := n) (p :=
      derivative (Polynomial.legendre k)) <| by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · exact degree_lt_of_natDegree_lt (Or.inr
          ((natDegree_derivative_le _).trans_lt (by rw [Polynomial.natDegree_legendre]; omega)))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1)
      (u := fun t ↦ F.eval t) (v := fun t ↦ (Polynomial.legendre k).eval t)
      (u' := fun t ↦ D.eval t) (v' := fun t ↦ (derivative (Polynomial.legendre k)).eval t)
      (continuous_poly_eval F).continuousOn (continuous_poly_eval _).continuousOn
      (fun t _ ↦ by simpa only [D, ← derivative_sub] using F.hasDerivAt t)
      (fun t _ ↦ (Polynomial.legendre k).hasDerivAt t)
      ((continuous_poly_eval D).intervalIntegrable (-1) 1)
      ((continuous_poly_eval _).intervalIntegrable (-1) 1)
    have hF1 : F.eval 1 = 0 := by
      dsimp [F]; rw [eval_sub, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, sub_self]
    have hFm1 : F.eval (-1) = 0 := by
      dsimp [F]
      rw [eval_sub, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one, pow_add]
      norm_num
    have hF_orth : ∫ t in (-1 : ℝ)..1, F.eval t * (derivative (Polynomial.legendre k)).eval t =
        0 := by
      rw [hd, show (fun t ↦ F.eval t * (∑ j ∈ Finset.range n,
          C (d j) * Polynomial.legendre j).eval t) = fun t ↦
          (∑ j ∈ Finset.range n, C (d j) * Polynomial.legendre j).eval t *
            (Polynomial.legendre (n + 2)).eval t -
          (∑ j ∈ Finset.range n, C (d j) * Polynomial.legendre j).eval t *
            (Polynomial.legendre n).eval t by ext t; simp only [F, eval_sub]; ring,
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        hint_sum, hint_sum]
      simp [show ¬(n + 2 < n) by omega]
    simp only [hF_orth, hF1, hFm1, zero_mul, sub_zero, zero_sub, hc, hint_sum,
      show k < n + 2 by omega, ↓reduceIte] at hibp
    have hck_mul : c k * (2 / (2 * (k : ℝ) + 1)) = 0 := by linarith
    exact (mul_eq_zero.mp hck_mul).resolve_right (by positivity)
  have hD_eq : D = C (c (n + 1)) * Polynomial.legendre (n + 1) := by
    rw [hc, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
  have hd1 (m : ℕ) : (derivative (Polynomial.legendre m)).eval 1 = (m : ℝ) * (m + 1) / 2 := by
    have hode := congr_arg (eval (1 : ℝ)) (Polynomial.legendre_ode m)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Polynomial.legendre_eval_one] at hode
    linarith
  have hc_val : c (n + 1) = 2 * (n : ℝ) + 3 := by
    have h1 := congr_arg (eval (1 : ℝ)) hD_eq
    simp only [D, eval_sub, eval_mul, eval_C, Polynomial.legendre_eval_one, mul_one, hd1] at h1
    push_cast at h1; linarith
  simpa only [D, hc_val] using hD_eq

/-- $L^2([0, 1])$ orthogonality:
$\int_0^1 \phi_m(\zeta)\,\phi_n(\zeta)\,d\zeta = \frac{1}{2n + 1}\delta_{mn}$. -/
theorem integral_phi_mul (m n : ℕ) :
    ∫ ζ in (0 : ℝ)..1, phi m ζ * phi n ζ = if m = n then (2 * (n : ℝ) + 1)⁻¹ else 0 := by
  have hphi (k : ℕ) (ζ : ℝ) :
      phi k ζ = (-1 : ℝ) ^ k * (Polynomial.legendre k).eval (2 * ζ - 1) := by
    rw [phi_eq_legendre_eval, show (1 : ℝ) - 2 * ζ = -(2 * ζ - 1) by ring,
      Polynomial.legendre_eval_neg]
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun t ↦ (Polynomial.legendre m).eval t * (Polynomial.legendre n).eval t)
    (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  rw [show (fun ζ ↦ phi m ζ * phi n ζ) = fun ζ ↦ ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) *
      ((Polynomial.legendre m).eval (2 * ζ - 1) * (Polynomial.legendre n).eval (2 * ζ - 1)) from
      funext fun ζ ↦ by rw [hphi m ζ, hphi n ζ]; ring,
    intervalIntegral.integral_const_mul,
    show ∫ ζ in (0 : ℝ)..1, (Polynomial.legendre m).eval (2 * ζ - 1) *
        (Polynomial.legendre n).eval (2 * ζ - 1) =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (Polynomial.legendre m).eval t *
        (Polynomial.legendre n).eval t by linarith,
    integral_legendre_mul_legendre]
  split_ifs with hmn
  · subst hmn; have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [hsq, one_mul]; field_simp
  · simp

/-- Zero mean of higher shifted Legendre polynomials: $\int_0^1 \phi_j(\zeta)\,d\zeta = 0$
for $j \ge 1$. -/
theorem integral_phi_eq_zero {j : ℕ} (hj : 1 ≤ j) : ∫ ζ in (0 : ℝ)..1, phi j ζ = 0 := by
  have h := integral_phi_mul j 0
  simp only [phi_zero, mul_one, show j ≠ 0 by omega, ↓reduceIte] at h; exact h

/-- Exact antiderivative for $j \ge 1$:
$\int_0^\zeta \phi_j(z)\,dz = \frac{\phi_{j-1}(\zeta) - \phi_{j+1}(\zeta)}{2(2j + 1)}$. -/
theorem integral_phi_zero_to_zeta {j : ℕ} (hj : 1 ≤ j) (ζ : ℝ) :
    ∫ z in (0 : ℝ)..ζ, phi j z = (phi (j - 1) ζ - phi (j + 1) ζ) / (2 * (2 * (j : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  let F : ℝ → ℝ := fun s ↦ (phi k s - phi (k + 2) s) / (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))
  have hderiv (z : ℝ) : HasDerivAt F (phi (k + 1) z) z := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id z).const_mul (2 : ℝ))).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun s ↦ phi k s)
        ((derivative (Polynomial.legendre k)).eval (1 - 2 * z) * (-2)) z := by
      simp_rw [phi_eq_legendre_eval]; exact ((Polynomial.legendre k).hasDerivAt _).comp z hlin
    have h2 : HasDerivAt (fun s ↦ phi (k + 2) s)
        ((derivative (Polynomial.legendre (k + 2))).eval (1 - 2 * z) * (-2)) z := by
      simp_rw [phi_eq_legendre_eval]; exact ((Polynomial.legendre (k + 2)).hasDerivAt _).comp z hlin
    refine ((h1.fun_sub h2).div_const _).congr_deriv ?_
    have hrel := congr_arg (eval (1 - 2 * z)) (derivative_legendre_succ_two_sub k)
    simp only [eval_sub, eval_mul, eval_C] at hrel; rw [phi_eq_legendre_eval]
    have hne : (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
    push_cast at hne ⊢; field_simp [hne]; linear_combination hrel
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := ζ)
    (fun z _ ↦ hderiv z) ((continuous_phi (k + 1)).intervalIntegrable 0 ζ)
  have hF0 : F 0 = 0 := by simp [F]
  simpa [F, hF0, Nat.add_sub_cancel] using hint

/-- Trivial base integral $\int_0^0 \phi_j(z)\,dz = 0$. -/
theorem integral_phi_zero_to_zero (j : ℕ) : ∫ z in (0 : ℝ)..0, phi j z = 0 :=
  intervalIntegral.integral_same
/-- Full-interval integral $\int_0^1 \phi_j(z)\,dz = 0$ for $j \ge 1$. -/
theorem integral_phi_zero_to_one {j : ℕ} (hj : 1 ≤ j) : ∫ z in (0 : ℝ)..1, phi j z = 0 :=
  integral_phi_eq_zero hj

@[fun_prop] private lemma continuous_int_phi (j : ℕ) :
    Continuous fun ζ : ℝ ↦ ∫ z in (0 : ℝ)..ζ, phi j z := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [phi_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact continuous_id
  · rw [show (fun ζ ↦ ∫ z in (0 : ℝ)..ζ, phi j z) = fun ζ ↦
      (phi (j - 1) ζ - phi (j + 1) ζ) / (2 * (2 * (j : ℝ) + 1)) from
      funext (integral_phi_zero_to_zeta (Nat.pos_of_ne_zero hj))]
    fun_prop

-- ## 2. Projection tensors `coeffA`, `coeffB`, `coeffC` and closed forms

/-- Conservative triple-product tensor $A_{ijk} = (2i+1)\int_0^1 \phi_i \phi_j \phi_k\,d\zeta$. -/
def coeffA (i j k : ℕ) : ℝ :=
  (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * phi j ζ * phi k ζ
lemma coeffA_def (i j k : ℕ) :
    coeffA i j k = (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * phi j ζ * phi k ζ := rfl

/-- Non-conservative coupling tensor
$B_{ijk} = (2i+1)\int_0^1 \phi_i'(\zeta)(\int_0^\zeta \phi_j)\phi_k(\zeta)\,d\zeta$. -/
def coeffB (i j k : ℕ) : ℝ := (2 * (i : ℝ) + 1) *
    ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) * phi k ζ
lemma coeffB_def (i j k : ℕ) : coeffB i j k = (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1,
    (derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) * phi k ζ := rfl

/-- Viscous stiffness tensor $C_{ij} = \int_0^1 \phi_i'(\zeta)\phi_j'(\zeta)\,d\zeta$. -/
def coeffC (i j : ℕ) : ℝ :=
  ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * (derivative (phiPoly j)).eval ζ
lemma coeffC_def (i j : ℕ) : coeffC i j =
    ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * (derivative (phiPoly j)).eval ζ := rfl

/-- Symmetry of `coeffA` in its last two indices: $A_{ijk} = A_{ikj}$. -/
theorem coeffA_symm_right (i j k : ℕ) : coeffA i j k = coeffA i k j := by
  simp only [coeffA_def]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
/-- Symmetry of the viscous stiffness tensor: $C_{ij} = C_{ji}$. -/
theorem coeffC_symm (i j : ℕ) : coeffC i j = coeffC j i := by
  simp only [coeffC_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma legendre_three_term_recurrence (n : ℕ) :
    C ((n : ℝ) + 2) * Polynomial.legendre (n + 2) =
      C (2 * (n : ℝ) + 3) * X * Polynomial.legendre (n + 1) -
        C ((n : ℝ) + 1) * Polynomial.legendre n := by
  let Q : ℝ[X] := C ((n : ℝ) + 2) * Polynomial.legendre (n + 2) -
    C (2 * (n : ℝ) + 3) * X * Polynomial.legendre (n + 1) + C ((n : ℝ) + 1) * Polynomial.legendre n
  suffices hQ : Q = 0 by dsimp [Q] at hQ; linear_combination hQ
  have hlt (p : ℝ[X]) (m : ℕ) (hp : p.natDegree < m) : p.degree < (m : WithBot ℕ) := by
    by_cases hp0 : p = 0; · simp [hp0]
    · rwa [degree_eq_natDegree hp0, Nat.cast_lt]
  have hdeg_le : Q.natDegree ≤ n + 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) ?_)) ((natDegree_C_mul_le _ _).trans (by simp)))
    rw [mul_assoc]; exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by simp; omega))
  have hdn2 : (Polynomial.legendre n : ℝ[X]).natDegree < n + 2 := by
    rw [Polynomial.natDegree_legendre]; omega
  have hdn1 : (derivative (Polynomial.legendre n : ℝ[X])).natDegree < n + 1 :=
    Nat.lt_of_le_of_lt (natDegree_derivative_le _) (by rw [Polynomial.natDegree_legendre]; omega)
  have hQ_coeff : Q.coeff (n + 2) = 0 := by
    have hdiff := congr_arg (fun p : ℝ[X] ↦ p.coeff (n + 1)) (derivative_legendre_succ_two_sub n)
    have hd0 : (derivative (Polynomial.legendre n : ℝ[X])).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt hdn1
    simp only [coeff_sub, coeff_derivative, coeff_C_mul, hd0, sub_zero] at hdiff
    dsimp [Q]; simp only [mul_assoc, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt hdn2]
    push_cast at hdiff ⊢; linear_combination hdiff
  have hdegQ : Q.degree < ((n + 2 : ℕ) : WithBot ℕ) := hlt Q (n + 2) (by
    by_cases hQ0 : Q = 0; · simp [hQ0]
    · exact lt_of_le_of_ne hdeg_le fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hQ0 (by rw [leadingCoeff, heq, hQ_coeff]))
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hdegQ
  have hI (k : ℕ) (hk : k < n + 2) :
      ∫ t in (-1 : ℝ)..1, Q.eval t * (Polynomial.legendre k).eval t =
        c k * (2 / (2 * (k : ℝ) + 1)) := by
    have hf : (fun t ↦ Q.eval t * (Polynomial.legendre k).eval t) = fun t ↦
        ∑ j ∈ Finset.range (n + 2),
          c j * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t) := by
      ext t; rw [hc, eval_sum_C_legendre, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hf, intervalIntegral.integral_finsetSum
      fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hc_lt : ∀ k < n, c k = 0 := fun k hk ↦ by
    have hdXk : ((X : ℝ[X]) * Polynomial.legendre k).natDegree < n + 1 :=
      (natDegree_mul_le (p := (X : ℝ[X])) (q := Polynomial.legendre k)).trans_lt
        (by rw [natDegree_X, Polynomial.natDegree_legendre]; omega)
    obtain ⟨d, hd⟩ := exists_eq_sum_legendre (hlt _ (n + 1) hdXk)
    have hXP : ∫ t in (-1 : ℝ)..1,
        (Polynomial.legendre (n + 1)).eval t * (t * (Polynomial.legendre k).eval t) = 0 := by
      have hsub : (fun t : ℝ ↦ (Polynomial.legendre (n + 1)).eval t *
          (t * (Polynomial.legendre k).eval t)) = fun t ↦ ∑ j ∈ Finset.range (n + 1),
          d j * ((Polynomial.legendre (n + 1)).eval t * (Polynomial.legendre j).eval t) := by
        ext t; have hdt := congr_arg (eval t) hd; simp only [eval_mul, eval_X] at hdt
        rw [hdt, eval_sum_C_legendre, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, intervalIntegral.integral_finsetSum fun _ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable _ _]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
        simp [show n + 1 ≠ j by omega]
    have hQint : ∫ t in (-1 : ℝ)..1, Q.eval t * (Polynomial.legendre k).eval t = 0 := by
      rw [show (fun t : ℝ ↦ Q.eval t * (Polynomial.legendre k).eval t) = fun t ↦
          ((n : ℝ) + 2) * ((Polynomial.legendre (n + 2)).eval t * (Polynomial.legendre k).eval t) -
            (2 * (n : ℝ) + 3) *
              ((Polynomial.legendre (n + 1)).eval t * (t * (Polynomial.legendre k).eval t)) +
            ((n : ℝ) + 1) * ((Polynomial.legendre n).eval t * (Polynomial.legendre k).eval t) from
          funext fun t ↦ by simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_X]; ring,
        intervalIntegral.integral_add (((by fun_prop : Continuous _).intervalIntegrable _ _).sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _))
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_legendre_mul_legendre (n + 2) k,
        integral_legendre_mul_legendre n k, hXP]
      simp [show n + 2 ≠ k by omega, show n ≠ k by omega]
    exact (mul_eq_zero.mp ((hI k (by omega)).symm.trans hQint)).resolve_right (by positivity)
  have hc_succ : c (n + 1) = 0 := by
    have hodd (t : ℝ) : Q.eval (-t) * (Polynomial.legendre (n + 1)).eval (-t) =
        -(Q.eval t * (Polynomial.legendre (n + 1)).eval t) := by
      have h1 : (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ (n + 1) = -1 := by
        rw [← pow_add, show n + 2 + (n + 1) = 2 * (n + 1) + 1 by ring, pow_add, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      have h3 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
        rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring, pow_add, pow_mul]; norm_num
      simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_X, Polynomial.legendre_eval_neg]
      calc (((n : ℝ) + 2) * ((-1 : ℝ) ^ (n + 2) * (Polynomial.legendre (n + 2)).eval t) -
            (2 * (n : ℝ) + 3) * -t * ((-1 : ℝ) ^ (n + 1) * (Polynomial.legendre (n + 1)).eval t) +
            ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * (Polynomial.legendre n).eval t)) *
            ((-1 : ℝ) ^ (n + 1) * (Polynomial.legendre (n + 1)).eval t)
          = ((n : ℝ) + 2) * ((-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ (n + 1)) *
              ((Polynomial.legendre (n + 2)).eval t * (Polynomial.legendre (n + 1)).eval t) +
            (2 * (n : ℝ) + 3) * t * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
              ((Polynomial.legendre (n + 1)).eval t * (Polynomial.legendre (n + 1)).eval t) +
            ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)) *
              ((Polynomial.legendre n).eval t * (Polynomial.legendre (n + 1)).eval t) := by ring
        _ = _ := by rw [h1, h2, h3]; ring
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ Q.eval t * (Polynomial.legendre (n + 1)).eval t)
    simp_rw [hodd, intervalIntegral.integral_neg, neg_neg] at hcomp
    exact (mul_eq_zero.mp ((hI (n + 1) (by omega)).symm.trans (by linarith))).resolve_right
      (by positivity)
  have hQ_eq : Q = C (c n) * Polynomial.legendre n := by
    rw [hc, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by rw [hc_lt k (Finset.mem_range.mp hk), map_zero, zero_mul],
      hc_succ, map_zero, zero_mul, zero_add, add_zero]
  have hc_n : c n = 0 := by
    have h1 := congr_arg (eval (1 : ℝ)) hQ_eq
    have hQ1 : Q.eval 1 = 0 := by
      simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_X,
        Polynomial.legendre_eval_one]; ring
    simp only [hQ1, eval_mul, eval_C, Polynomial.legendre_eval_one, mul_one] at h1; exact h1.symm
  rw [hQ_eq, hc_n, map_zero, zero_mul]

/-- Three-term product identity $\phi_j(\zeta)\,\phi_1(\zeta)$ in the shifted Legendre basis. -/
theorem phi_mul_phi_one (j : ℕ) (ζ : ℝ) :
    phi j ζ * phi 1 ζ =
      ((j + 1 : ℝ) / (2 * (j : ℝ) + 1)) * phi (j + 1) ζ +
        if 1 ≤ j then ((j : ℝ) / (2 * (j : ℝ) + 1)) * phi (j - 1) ζ else 0 := by
  cases j with
  | zero => simp
  | succ n =>
    have h := congr_arg (eval (1 - 2 * ζ)) (legendre_three_term_recurrence n)
    simp only [eval_mul, eval_C, eval_X, eval_sub, ← phi_eq_legendre_eval] at h
    rw [phi_one, ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]
    have hne : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]; push_cast at h ⊢; linear_combination -h

/-- Closed form for `coeffA i j 1`. -/
theorem coeffA_eq_one_right (i j : ℕ) :
    coeffA i j 1 =
      if j = i + 1 then (i + 1 : ℝ) / (2 * (i : ℝ) + 3)
      else if j + 1 = i then (i : ℝ) / (2 * (i : ℝ) - 1) else 0 := by
  rw [coeffA_def]
  have hfun : (fun ζ ↦ phi i ζ * phi j ζ * phi 1 ζ) = fun ζ ↦
      ((j + 1 : ℝ) / (2 * (j : ℝ) + 1)) * (phi i ζ * phi (j + 1) ζ) +
        (if 1 ≤ j then ((j : ℝ) / (2 * (j : ℝ) + 1)) else 0) * (phi i ζ * phi (j - 1) ζ) := by
    ext ζ; rw [mul_assoc, phi_mul_phi_one]; split_ifs <;> ring
  rw [hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_phi_mul i (j + 1), integral_phi_mul i (j - 1)]
  by_cases h1 : j = i + 1
  · subst h1; simp only [↓reduceIte, show i ≠ i + 1 + 1 by omega, show 1 ≤ i + 1 by omega,
      Nat.add_sub_cancel, mul_zero, zero_add]
    field_simp [show (2 * (i : ℝ) + 1) ≠ 0 by positivity]; push_cast; ring
  · by_cases h2 : j + 1 = i
    · have hij : i = j + 1 := h2.symm; subst hij; simp only [h1, ↓reduceIte]
      rcases eq_or_ne j 0 with rfl | hj0
      · norm_num
      · simp only [show 1 ≤ j by omega, ↓reduceIte, show j + 1 ≠ j - 1 by omega, mul_zero, add_zero]
        push_cast; have hne : (1 + (j : ℝ) * 2) ≠ 0 := by positivity
        have hcan : (1 + (j : ℝ) * 2) * (1 + (j : ℝ) * 2)⁻¹ = 1 := mul_inv_cancel₀ hne
        field_simp [hne]; linear_combination -hcan
    · simp only [h1, h2, ↓reduceIte, show i ≠ j + 1 by omega]; split_ifs <;> first | omega | ring

/-- Closed form for `coeffB i j 1` (`1 ≤ j`). -/
theorem coeffB_eq_one_right (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    coeffB i j 1 =
      if j = i + 1 then -(i : ℝ) / (2 * (i : ℝ) + 3)
      else if j + 1 = i then -((i : ℝ) + 1) / (2 * (i : ℝ) - 1) else 0 := by
  rw [coeffB_def]
  let v : ℝ → ℝ := fun ζ ↦ (∫ z in (0 : ℝ)..ζ, phi j z) * phi 1 ζ
  let v' : ℝ → ℝ := fun ζ ↦ phi j ζ * phi 1 ζ + (∫ z in (0 : ℝ)..ζ, phi j z) * (-2)
  have hv_hasDeriv (ζ : ℝ) : HasDerivAt v (v' ζ) ζ := by
    have hI := intervalIntegral.integral_hasDerivAt_right
      ((continuous_phi j).intervalIntegrable 0 ζ)
      ((continuous_phi j).stronglyMeasurableAtFilter volume (𝓝 ζ)) (continuous_phi j).continuousAt
    have h1 : HasDerivAt (phi 1) (-2) ζ := by
      rw [show phi 1 = fun s : ℝ ↦ 1 - 2 * s from funext phi_one]
      exact ((hasDerivAt_const ζ (1 : ℝ)).fun_sub ((hasDerivAt_id ζ).const_mul (2 : ℝ))).congr_deriv
        (by ring)
    exact hI.fun_mul h1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := v) (v := phi i) (u' := v')
    (v' := fun ζ ↦ (derivative (phiPoly i)).eval ζ)
    (by fun_prop : Continuous v).continuousOn (continuous_phi i).continuousOn
    (fun ζ _ ↦ hv_hasDeriv ζ) (fun ζ _ ↦ hasDerivAt_phi i ζ) (iint (by fun_prop))
    (iint (continuous_poly_eval _))
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 0 := by simp [v, integral_phi_zero_to_one hj]
  simp only [hv1, hv0, zero_mul, sub_zero, zero_sub] at hibp
  rw [show ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) *
      phi 1 ζ = ∫ ζ in (0 : ℝ)..1, v ζ * (derivative (phiPoly i)).eval ζ from
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp [v]; ring, hibp]
  have hrhs : (fun ζ ↦ v' ζ * phi i ζ) = fun ζ ↦
      phi i ζ * phi j ζ * phi 1 ζ -
        (2 * (j : ℝ) + 1)⁻¹ * (phi i ζ * phi (j - 1) ζ - phi i ζ * phi (j + 1) ζ) := by
    ext ζ; dsimp [v']; rw [integral_phi_zero_to_zeta hj ζ]
    field_simp [show (2 * (j : ℝ) + 1) ≠ 0 by positivity]; ring
  have hA : ∫ ζ in (0 : ℝ)..1, phi i ζ * phi j ζ * phi 1 ζ = coeffA i j 1 / (2 * (i : ℝ) + 1) := by
    rw [coeffA_def]; field_simp [show (2 * (i : ℝ) + 1) ≠ 0 by positivity]
  rw [hrhs, intervalIntegral.integral_sub (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (iint (by fun_prop)) (iint (by fun_prop)),
    integral_phi_mul i (j - 1), integral_phi_mul i (j + 1), hA, coeffA_eq_one_right]
  by_cases h1 : j = i + 1
  · subst h1; simp only [↓reduceIte, Nat.add_sub_cancel, show i ≠ i + 1 + 1 by omega, sub_zero]
    field_simp [show (2 * (i : ℝ) + 1) ≠ 0 by positivity]; push_cast; ring
  · by_cases h2 : j + 1 = i
    · have hij : i = j + 1 := h2.symm; subst hij
      simp only [h1, ↓reduceIte, show j + 1 ≠ j - 1 by omega, zero_sub, mul_neg]; push_cast
      have hne : (1 + (j : ℝ) * 2) ≠ 0 := by positivity
      rw [show (2 : ℝ) * ((j : ℝ) + 1) - 1 = 1 + (j : ℝ) * 2 by ring]
      field_simp [hne]; ring
    · simp only [h1, h2, ↓reduceIte, show i ≠ j - 1 by omega, show i ≠ j + 1 by omega]; ring

/-- Sum identity $A_{ij1} + B_{ij1}$ (`1 ≤ j`) used in tridiagonal HASWME submatrices. -/
theorem coeffA_add_coeffB_eq_one_right (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    coeffA i j 1 + coeffB i j 1 =
      if j = i + 1 then (1 : ℝ) / (2 * (i : ℝ) + 3)
      else if j + 1 = i then -(1 : ℝ) / (2 * (i : ℝ) - 1) else 0 := by
  rw [coeffA_eq_one_right, coeffB_eq_one_right i hj]; split_ifs <;> ring

private lemma phi_deriv_at (i : ℕ) (ζ : ℝ) : (derivative (phiPoly i)).eval ζ =
    -2 * (derivative (Polynomial.legendre i)).eval (1 - 2 * ζ) := by
  have h1 := (hasDerivAt_phi i ζ).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) ζ :=
    ((hasDerivAt_const ζ (1 : ℝ)).fun_sub ((hasDerivAt_id ζ).const_mul (2 : ℝ))).congr_deriv
      (by ring)
  have h2 := (((Polynomial.legendre i).hasDerivAt (1 - 2 * ζ)).comp ζ hlin).deriv
  change deriv (fun s ↦ (Polynomial.legendre i).eval (1 - 2 * s)) ζ = _ at h2
  rw [(funext (phi_eq_legendre_eval i)).symm, h1] at h2; linarith

private lemma phi_deriv_zero (i : ℕ) : (derivative (phiPoly i)).eval 0 = -((i : ℝ) * (i + 1)) := by
  have hode := congr_arg (eval (1 : ℝ)) (Polynomial.legendre_ode i)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
    Polynomial.legendre_eval_one] at hode
  rw [phi_deriv_at i 0, show (1 : ℝ) - 2 * 0 = 1 by ring]; linarith

private lemma phi_deriv_one (i : ℕ) :
    (derivative (phiPoly i)).eval 1 = (-1 : ℝ) ^ i * ((i : ℝ) * (i + 1)) := by
  have hode := congr_arg (eval (-1 : ℝ)) (Polynomial.legendre_ode i)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
    Polynomial.legendre_eval_neg_one] at hode
  rw [phi_deriv_at i 1, show (1 : ℝ) - 2 * 1 = -1 by ring]; norm_num at hode; linarith

private lemma integral_poly_mul_phi_eq_zero {p : ℝ[X]} {j : ℕ}
    (hp : p.degree < (j : WithBot ℕ)) :
    ∫ ζ in (0 : ℝ)..1, p.eval ζ * phi j ζ = 0 := by
  let q : ℝ[X] := p.comp (C (1 / 2 : ℝ) * (1 - X))
  have hlin : (C (1 / 2 : ℝ) * (1 - X)).degree = (1 : WithBot ℕ) := by
    rw [show C (1 / 2 : ℝ) * (1 - X) = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, C_neg]; ring,
      degree_add_C (by rw [degree_C_mul_X (by norm_num)]; exact zero_lt_one),
      degree_C_mul_X (by norm_num)]
  have hq_deg : q.degree < (j : WithBot ℕ) := by
    by_cases hp0 : p = 0; · simp [q, hp0]
    · rwa [degree_comp (by rw [hlin]; exact WithBot.coe_pos.mpr Nat.one_pos), hlin, mul_one]
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hq_deg
  have hfun : (fun ζ ↦ p.eval ζ * phi j ζ) = fun ζ ↦
      ∑ k ∈ Finset.range j, c k * (phi k ζ * phi j ζ) := by
    ext ζ
    rw [show p.eval ζ = q.eval (1 - 2 * ζ) by
        simp only [q, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]; congr 1; ring,
      hc, eval_sum_C_legendre, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← phi_eq_legendre_eval]; ring
  rw [hfun, intervalIntegral.integral_finsetSum fun _ _ ↦ iint (by fun_prop)]
  exact Finset.sum_eq_zero fun k hk ↦ by
    have := Finset.mem_range.mp hk
    rw [intervalIntegral.integral_const_mul, integral_phi_mul k j]; simp [show k ≠ j by omega]

private lemma coeffC_eq_of_le {i j : ℕ} (hij : i ≤ j) :
    coeffC i j = if i % 2 = j % 2 then 2 * (i : ℝ) * ((i : ℝ) + 1) else 0 := by
  rcases eq_or_ne i 0 with rfl | hi0; · simp [coeffC_def, phiPoly_def]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun ζ ↦ (derivative (phiPoly i)).eval ζ) (v := fun ζ ↦ phi j ζ)
    (u' := fun ζ ↦ (derivative (derivative (phiPoly i))).eval ζ)
    (v' := fun ζ ↦ (derivative (phiPoly j)).eval ζ)
    (continuous_poly_eval _).continuousOn (continuous_phi j).continuousOn
    (fun ζ _ ↦ (derivative (phiPoly i)).hasDerivAt ζ) (fun ζ _ ↦ hasDerivAt_phi j ζ)
    (iint (continuous_poly_eval _)) (iint (continuous_poly_eval _))
  have hdeg2 : (derivative (derivative (phiPoly i))).degree < (j : WithBot ℕ) := by
    by_cases h0 : derivative (derivative (phiPoly i)) = 0; · simp [h0]
    · rw [degree_eq_natDegree h0, Nat.cast_lt]
      have hphi_deg : (phiPoly i).natDegree = i := by
        rw [phiPoly_def, natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
          Polynomial.natDegree_shiftedLegendre]
      have hd1 := natDegree_derivative_le (derivative (phiPoly i))
      have hd2 := natDegree_derivative_le (phiPoly i); omega
  rw [← coeffC_def, integral_poly_mul_phi_eq_zero hdeg2, sub_zero, phi_deriv_one, phi_eval_one,
    phi_deriv_zero, phi_eval_zero, mul_one] at hibp
  rw [hibp]
  have hmod : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j + 1 = if i % 2 = j % 2 then 2 else 0 := by
    rw [← pow_add]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
    · rw [hi2, hj2, ite_eq_left_iff.mpr (by omega), show i + j = 2 * (i / 2 + j / 2) by omega,
        pow_mul]; norm_num
    · rw [hi2, hj2, ite_eq_right_iff.mpr (by omega),
        show i + j = 2 * (i / 2 + j / 2) + 1 by omega, pow_add, pow_mul]; norm_num
    · rw [hi2, hj2, ite_eq_right_iff.mpr (by omega),
        show i + j = 2 * (i / 2 + j / 2) + 1 by omega, pow_add, pow_mul]; norm_num
    · rw [hi2, hj2, ite_eq_left_iff.mpr (by omega), show i + j = 2 * (i / 2 + j / 2 + 1) by omega,
        pow_mul]; norm_num
  rw [show (-1 : ℝ) ^ i * ((i : ℝ) * (i + 1)) * (-1 : ℝ) ^ j - -((i : ℝ) * (i + 1)) =
    (i : ℝ) * (i + 1) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j + 1) by ring, hmod]
  split_ifs <;> ring

/-- Closed form for the viscous stiffness tensor $C_{ij}$. -/
theorem coeffC_eq (i j : ℕ) :
    coeffC i j =
      if i % 2 = j % 2 then 2 * ((min i j : ℕ) : ℝ) * (((min i j : ℕ) : ℝ) + 1) else 0 := by
  rcases le_total i j with hij | hji
  · rw [coeffC_eq_of_le hij, Nat.min_eq_left hij]
  · rw [coeffC_symm, coeffC_eq_of_le hji, Nat.min_eq_right hji]; simp only [eq_comm]

-- Low-order entries of `coeffA` and `coeffB`

/-- Value of $A_{111} = 0$. -/
theorem coeffA_one_one_one : coeffA 1 1 1 = 0 := by rw [coeffA_eq_one_right]; norm_num
/-- Value of $A_{112} = 2/5$. -/
theorem coeffA_one_one_two : coeffA 1 1 2 = 2 / 5 := by
  rw [coeffA_symm_right, coeffA_eq_one_right]; norm_num
/-- Value of $A_{121} = 2/5$. -/
theorem coeffA_one_two_one : coeffA 1 2 1 = 2 / 5 := by rw [coeffA_eq_one_right]; norm_num
/-- Value of $A_{211} = 2/3$. -/
theorem coeffA_two_one_one : coeffA 2 1 1 = 2 / 3 := by rw [coeffA_eq_one_right]; norm_num
/-- Value of $A_{221} = 0$. -/
theorem coeffA_two_two_one : coeffA 2 2 1 = 0 := by rw [coeffA_eq_one_right]; norm_num

private lemma phi_one_mul (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ) : phi 1 ζ * phi k ζ =
    ((k + 1 : ℝ) / (2 * (k : ℝ) + 1)) * phi (k + 1) ζ +
      ((k : ℝ) / (2 * (k : ℝ) + 1)) * phi (k - 1) ζ := by
  have h := phi_mul_phi_one k ζ; rw [ite_eq_left_iff.mpr (by omega)] at h; linear_combination h

/-- Value of $A_{122} = 0$. -/
theorem coeffA_one_two_two : coeffA 1 2 2 = 0 := by
  have hfun : (fun ζ ↦ phi 1 ζ * phi 2 ζ * phi 2 ζ) = fun ζ ↦
      (2 / 5 : ℝ) * (phi 1 ζ * phi 2 ζ) + (3 / 5 : ℝ) * (phi 3 ζ * phi 2 ζ) := by
    ext ζ; have h := phi_one_mul 2 (by omega) ζ; simp only [Nat.cast_ofNat] at h
    linear_combination phi 2 ζ * h
  rw [coeffA_def, hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_phi_mul 1 2, integral_phi_mul 3 2]; norm_num

/-- Value of $A_{212} = 0$. -/
theorem coeffA_two_one_two : coeffA 2 1 2 = 0 := by
  have h := coeffA_one_two_two; rw [coeffA_def] at h ⊢
  rw [show ∫ ζ in (0 : ℝ)..1, phi 2 ζ * phi 1 ζ * phi 2 ζ =
      ∫ ζ in (0 : ℝ)..1, phi 1 ζ * phi 2 ζ * phi 2 ζ from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
    show (2 * ((2 : ℕ) : ℝ) + 1) = 5 / 3 * (2 * ((1 : ℕ) : ℝ) + 1) by norm_num,
    mul_assoc, h, mul_zero]

/-- Value of $A_{222} = 2/7$. -/
theorem coeffA_two_two_two : coeffA 2 2 2 = 2 / 7 := by
  have hexp : (fun ζ ↦ phi 2 ζ * phi 2 ζ * phi 2 ζ) = fun ζ ↦
      (18 / 35 : ℝ) * (phi 4 ζ * phi 2 ζ) + (2 / 7 : ℝ) * (phi 2 ζ * phi 2 ζ) +
      (1 / 5 : ℝ) * (phi 0 ζ * phi 2 ζ) := by
    ext ζ
    have h211 : phi 2 ζ = (3 / 2 : ℝ) * (phi 1 ζ * phi 1 ζ) - (1 / 2 : ℝ) * phi 0 ζ := by
      rw [phi_zero, phi_one, phi_two]; ring
    have h12 := phi_one_mul 2 (by omega) ζ; have h13 := phi_one_mul 3 (by omega) ζ
    have h11 := phi_one_mul 1 (by omega) ζ
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub,
      Nat.sub_self] at h12 h13 h11
    calc phi 2 ζ * phi 2 ζ * phi 2 ζ
        = ((3 / 2 : ℝ) * (phi 1 ζ * phi 1 ζ) - (1 / 2 : ℝ) * phi 0 ζ) * phi 2 ζ * phi 2 ζ := by
          rw [← h211]
      _ = ((3 / 2 : ℝ) * (phi 1 ζ * (phi 1 ζ * phi 2 ζ)) - (1 / 2 : ℝ) * phi 2 ζ) * phi 2 ζ := by
          rw [phi_zero]; ring
      _ = ((3 / 2 : ℝ) * ((3 / 5 : ℝ) * (phi 1 ζ * phi 3 ζ) + (2 / 5 : ℝ) * (phi 1 ζ * phi 1 ζ)) -
            (1 / 2 : ℝ) * phi 2 ζ) * phi 2 ζ := by
          linear_combination ((3 / 2 : ℝ) * phi 1 ζ * phi 2 ζ) * h12
      _ = _ := by
          linear_combination ((9 / 10 : ℝ) * phi 2 ζ) * h13 + ((3 / 5 : ℝ) * phi 2 ζ) * h11
  rw [coeffA_def, hexp, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_phi_mul 4 2, integral_phi_mul 2 2,
    integral_phi_mul 0 2]; norm_num

/-- Value of $B_{111} = 0$. -/
theorem coeffB_one_one_one : coeffB 1 1 1 = 0 := by rw [coeffB_eq_one_right 1 (by omega)]; norm_num
/-- Value of $B_{121} = -1/5$. -/
theorem coeffB_one_two_one : coeffB 1 2 1 = -1 / 5 := by
  rw [coeffB_eq_one_right 1 (by omega)]; norm_num
/-- Value of $B_{211} = -1$. -/
theorem coeffB_two_one_one : coeffB 2 1 1 = -1 := by rw [coeffB_eq_one_right 2 (by omega)]; norm_num
/-- Value of $B_{221} = 0$. -/
theorem coeffB_two_two_one : coeffB 2 2 1 = 0 := by rw [coeffB_eq_one_right 2 (by omega)]; norm_num

private lemma phiPoly_one_deriv : derivative (phiPoly 1) = C (-2 : ℝ) := by
  have h : phiPoly 1 = 1 - C (2 : ℝ) * X := by apply Polynomial.funext; intro ζ; simp [← phi_apply]
  rw [h, derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one, zero_sub, C_neg]

private lemma phiPoly_two_deriv : derivative (phiPoly 2) = C (-6 : ℝ) * phiPoly 1 := by
  apply Polynomial.funext; intro ζ
  have h2 : HasDerivAt (phi 2) (-6 * phi 1 ζ) ζ := by
    rw [show phi 2 = fun s : ℝ ↦ 6 * s ^ 2 - 6 * s + 1 from funext phi_two]
    refine (((((hasDerivAt_pow 2 ζ).const_mul 6).fun_sub ((hasDerivAt_id ζ).const_mul 6)).fun_add
      (hasDerivAt_const ζ 1))).congr_deriv (by rw [phi_one]; simp; ring)
  rw [← (hasDerivAt_phi 2 ζ).deriv, h2.deriv]; simp [← phi_apply]

/-- Value of $B_{112} = 1/5$. -/
theorem coeffB_one_one_two : coeffB 1 1 2 = 1 / 5 := by
  have hfun : (fun ζ ↦ (derivative (phiPoly 1)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi 1 z) * phi 2 ζ) =
      fun ζ ↦ (-1 / 3 : ℝ) * (phi 0 ζ * phi 2 ζ) + (1 / 3 : ℝ) * (phi 2 ζ * phi 2 ζ) := by
    ext ζ; rw [phiPoly_one_deriv, eval_C, integral_phi_zero_to_zeta (by omega)]; norm_num; ring
  rw [coeffB_def, hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_phi_mul 0 2, integral_phi_mul 2 2]; norm_num

/-- Value of $B_{122} = 0$. -/
theorem coeffB_one_two_two : coeffB 1 2 2 = 0 := by
  have hfun : (fun ζ ↦ (derivative (phiPoly 1)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi 2 z) * phi 2 ζ) =
      fun ζ ↦ (-1 / 5 : ℝ) * (phi 1 ζ * phi 2 ζ) + (1 / 5 : ℝ) * (phi 3 ζ * phi 2 ζ) := by
    ext ζ; rw [phiPoly_one_deriv, eval_C, integral_phi_zero_to_zeta (by omega)]; norm_num; ring
  rw [coeffB_def, hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_phi_mul 1 2, integral_phi_mul 3 2]; norm_num

/-- Value of $B_{212} = 0$. -/
theorem coeffB_two_one_two : coeffB 2 1 2 = 0 := by
  have hfun : (fun ζ ↦ (derivative (phiPoly 2)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi 1 z) * phi 2 ζ) =
      fun ζ ↦ (-1 : ℝ) * (phi 2 ζ * phi 1 ζ * phi 0 ζ) + (phi 2 ζ * phi 1 ζ * phi 2 ζ) := by
    ext ζ; rw [phiPoly_two_deriv, eval_mul, eval_C, ← phi_apply,
      integral_phi_zero_to_zeta (by omega)]; norm_num; ring
  have h1 : ∫ ζ in (0 : ℝ)..1, phi 2 ζ * phi 1 ζ * phi 0 ζ = 0 := by
    simp only [phi_zero, mul_one, integral_phi_mul 2 1]; norm_num
  have h2 : ∫ ζ in (0 : ℝ)..1, phi 2 ζ * phi 1 ζ * phi 2 ζ = 0 := by
    have h := coeffA_two_one_two; rw [coeffA_def] at h; simp only [Nat.cast_ofNat] at h; linarith
  rw [coeffB_def, hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, h1, h2]; norm_num

/-- Value of $B_{222} = -1/7$. -/
theorem coeffB_two_two_two : coeffB 2 2 2 = -1 / 7 := by
  have hfun : (fun ζ ↦ (derivative (phiPoly 2)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi 2 z) * phi 2 ζ) =
      fun ζ ↦ (-3 / 5 : ℝ) * (phi 2 ζ * phi 1 ζ * phi 1 ζ) +
        (3 / 5 : ℝ) * (phi 2 ζ * phi 3 ζ * phi 1 ζ) := by
    ext ζ; rw [phiPoly_two_deriv, eval_mul, eval_C, ← phi_apply,
      integral_phi_zero_to_zeta (by omega)]; norm_num; ring
  have h211 : ∫ ζ in (0 : ℝ)..1, phi 2 ζ * phi 1 ζ * phi 1 ζ = (2 / 15 : ℝ) := by
    have h := coeffA_two_one_one; rw [coeffA_def] at h; simp only [Nat.cast_ofNat] at h; linarith
  have h231 : ∫ ζ in (0 : ℝ)..1, phi 2 ζ * phi 3 ζ * phi 1 ζ = (3 / 35 : ℝ) := by
    have h := coeffA_eq_one_right 2 3
    rw [ite_eq_left_iff.mpr (by omega), coeffA_def] at h; simp only [Nat.cast_ofNat] at h; linarith
  rw [coeffB_def, hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h211, h231]; norm_num

-- ## 3. Hydrostatic pressure, $\sigma$-coordinates, and Galerkin projections

/-- Hydrostatic pressure profile $p(r, z) = (h_s(r) - z)\,\rho g e_z$. -/
def hydrostaticPressure (hs : ℝ → ℝ) (ρ g ez r z : ℝ) : ℝ := (hs r - z) * ρ * g * ez
lemma hydrostaticPressure_def (hs : ℝ → ℝ) (ρ g ez r : ℝ) :
    hydrostaticPressure hs ρ g ez r = fun z ↦ (hs r - z) * ρ * g * ez := rfl
@[grind =] lemma hydrostaticPressure_apply (hs : ℝ → ℝ) (ρ g ez r z : ℝ) :
    hydrostaticPressure hs ρ g ez r z = (hs r - z) * ρ * g * ez := rfl

/-- Vertical derivative of hydrostatic pressure: $\partial_z p = -\rho g e_z$. -/
theorem hasDerivAt_hydrostaticPressure_z (hs : ℝ → ℝ) (ρ g ez r z : ℝ) :
    HasDerivAt (fun z' ↦ hydrostaticPressure hs ρ g ez r z') (-ρ * g * ez) z := by
  rw [show (fun z' ↦ hydrostaticPressure hs ρ g ez r z') = fun z' ↦ (hs r - z') * (ρ * g * ez)
    from funext fun _ ↦ by simp [hydrostaticPressure_apply]; ring]
  exact (((hasDerivAt_const z (hs r)).fun_sub (hasDerivAt_id z)).mul_const _).congr_deriv (by ring)

/-- Hydrostatic equilibrium in vertical coordinate: $(1/\rho)\,\partial_z p + g e_z = 0$. -/
theorem hydrostaticPressure_z_eq_zero (hs : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (g ez r z : ℝ) :
    (1 / ρ) * deriv (fun z' ↦ hydrostaticPressure hs ρ g ez r z') z + g * ez = 0 := by
  rw [(hasDerivAt_hydrostaticPressure_z hs ρ g ez r z).deriv]; field_simp [hρ]; ring

/-- Radial derivative of hydrostatic pressure: $\partial_r p = h_s'(r)\,\rho g e_z$. -/
theorem hasDerivAt_hydrostaticPressure_r {hs : ℝ → ℝ} {hs' r : ℝ}
    (hhs : HasDerivAt hs hs' r) (ρ g ez z : ℝ) :
    HasDerivAt (fun r' ↦ hydrostaticPressure hs ρ g ez r' z) (hs' * ρ * g * ez) r := by
  rw [show (fun r' ↦ hydrostaticPressure hs ρ g ez r' z) = fun r' ↦ (hs r' - z) * (ρ * g * ez)
    from funext fun _ ↦ by simp [hydrostaticPressure_apply]; ring]
  exact ((hhs.sub_const z).mul_const _).congr_deriv (by ring)

/-- Radial hydrostatic pressure gradient force: $-(1/\rho)\,\partial_r p = -g e_z h_s'(r)$. -/
theorem hydrostaticPressure_r_force_eq {hs : ℝ → ℝ} {hs' r : ℝ}
    (hhs : HasDerivAt hs hs' r) {ρ : ℝ} (hρ : ρ ≠ 0) (g ez z : ℝ) :
    -(1 / ρ) * deriv (fun r' ↦ hydrostaticPressure hs ρ g ez r' z) r = -g * ez * hs' := by
  rw [(hasDerivAt_hydrostaticPressure_r hhs ρ g ez z).deriv]; field_simp [hρ]

/-- Depth-integrated hydrostatic pressure gradient force:
$\int_{h_b}^{h_s} -(1/\rho)\partial_r p\,dz = -\partial_r(\frac{g}{2} e_z h^2) - g h e_z h_b'$. -/
theorem integral_hydrostaticPressure_r_force {hs hb h : ℝ → ℝ} {hs' hb' h' r : ℝ}
    (hhs : HasDerivAt hs hs' r) (hhb : HasDerivAt hb hb' r) (hh : HasDerivAt h h' r)
    (heq : ∀ r', hs r' - hb r' = h r') {ρ : ℝ} (hρ : ρ ≠ 0) (g ez : ℝ) :
    (∫ z in hb r..hs r, -(1 / ρ) * deriv (fun r' ↦ hydrostaticPressure hs ρ g ez r' z) r) =
      -deriv (fun r' ↦ g / 2 * ez * (h r') ^ 2) r - g * h r * ez * hb' := by
  have hsurf : hs' - hb' = h' :=
    (hhs.fun_sub hhb).unique (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))
  have hd_flux : HasDerivAt (fun r' ↦ g / 2 * ez * (h r') ^ 2) (g * ez * h r * h') r := by
    refine ((hh.pow 2).const_mul (g / 2 * ez)).congr_deriv ?_; simp; ring
  rw [show (fun z ↦ -(1 / ρ) * deriv (fun r' ↦ hydrostaticPressure hs ρ g ez r' z) r) =
      fun _ ↦ -g * ez * hs' from funext fun z ↦ hydrostaticPressure_r_force_eq hhs hρ g ez z,
    intervalIntegral.integral_const, smul_eq_mul, heq r, hd_flux.deriv]
  linear_combination -g * ez * h r * hsurf

/-- Change of variables from physical depth $z \in [h_b, h_b + h]$ to $\zeta \in [0, 1]$. -/
theorem integral_sigmaCoord_eq (f : ℝ → ℝ) (hb : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∫ z in hb..(hb + h), f ((z - hb) / h) = h * ∫ ζ in (0 : ℝ)..1, f ζ := by
  have hsub := intervalIntegral.mul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (f := fun z ↦ f ((z - hb) / h)) h hb
  rw [show (fun ζ : ℝ ↦ f ((hb + h * ζ - hb) / h)) = f from
    funext fun _ ↦ by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh] ] at hsub
  simpa using hsub.symm

/-- Chain rule for the horizontal derivative under $\sigma$-coordinate transformation. -/
theorem hasDerivAt_sigmaCoord_x {Ψ : ℝ × ℝ → ℝ} {h hb : ℝ → ℝ} {Ψx Ψζ h' hb' x z : ℝ}
    (hΨ : HasFDerivAt Ψ
      (Ψx • ContinuousLinearMap.fst ℝ ℝ ℝ + Ψζ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, (z - hb x) / h x))
    (hh : HasDerivAt h h' x) (hhb : HasDerivAt hb hb' x) (hx : h x ≠ 0) :
    HasDerivAt (fun x' ↦ Ψ (x', (z - hb x') / h x'))
      (Ψx - ((hb' + ((z - hb x) / h x) * h') / h x) * Ψζ) x := by
  have hζ : HasDerivAt (fun x' ↦ (z - hb x') / h x')
      (-((hb' + ((z - hb x) / h x) * h') / h x)) x :=
    (((hasDerivAt_const x z).fun_sub hhb).fun_div hh hx).congr_deriv (by field_simp [hx]; ring)
  refine (hΨ.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hζ)).congr_deriv ?_; simp; ring

/-- Chain rule for the vertical derivative under $\sigma$-coordinate transformation. -/
theorem hasDerivAt_sigmaCoord_z {Ψ : ℝ × ℝ → ℝ} {Ψx Ψζ x hb h z : ℝ}
    (hΨ : HasFDerivAt Ψ
      (Ψx • ContinuousLinearMap.fst ℝ ℝ ℝ + Ψζ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, (z - hb) / h)) (hh : h ≠ 0) :
    HasDerivAt (fun z' ↦ Ψ (x, (z' - hb) / h)) (Ψζ / h) z := by
  have hζ : HasDerivAt (fun z' ↦ (z' - hb) / h) (1 / h) z :=
    (((hasDerivAt_id z).sub_const hb).div (hasDerivAt_const z h) hh).congr_deriv
      (by field_simp [hh]; ring)
  refine (hΨ.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk hζ)).congr_deriv ?_
  simp [div_eq_mul_inv, mul_comm]

/-- Polynomial velocity expansion in $\sigma$-coordinates:
$v(\zeta) = v_m + \sum_{j=1}^N c_j\,\phi_j(\zeta)$. -/
def sigmaVel (vm : ℝ) (c : ℕ → ℝ) (N : ℕ) (ζ : ℝ) : ℝ :=
  vm + ∑ j ∈ Finset.Icc 1 N, c j * phi j ζ
lemma sigmaVel_def (vm : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    sigmaVel vm c N = fun ζ ↦ vm + ∑ j ∈ Finset.Icc 1 N, c j * phi j ζ := rfl
@[grind =] lemma sigmaVel_apply (vm : ℝ) (c : ℕ → ℝ) (N : ℕ) (ζ : ℝ) :
    sigmaVel vm c N ζ = vm + ∑ j ∈ Finset.Icc 1 N, c j * phi j ζ := rfl
/-- Continuity of the polynomial velocity expansion `sigmaVel vm c N`. -/
@[fun_prop] theorem continuous_sigmaVel (vm : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    Continuous (sigmaVel vm c N) := by rw [sigmaVel_def]; fun_prop

/-- Bottom boundary evaluation of `sigmaVel`: $v(0) = v_m + \sum_{j=1}^N c_j$. -/
theorem sigmaVel_eval_zero (vm : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    sigmaVel vm c N 0 = vm + ∑ j ∈ Finset.Icc 1 N, c j := by simp [sigmaVel_apply]

/-- Mean value of `sigmaVel` over $[0, 1]$ equals $v_m$. -/
theorem integral_sigmaVel_eq (vm : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    ∫ ζ in (0 : ℝ)..1, sigmaVel vm c N ζ = vm := by
  have hsum : ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 N, c j * phi j ζ = 0 := by
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦ iint (by fun_prop)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [intervalIntegral.integral_const_mul,
        integral_phi_eq_zero (Finset.mem_Icc.mp hj).1, mul_zero]
  rw [sigmaVel_def, intervalIntegral.integral_add intervalIntegrable_const (iint (by fun_prop)),
    hsum, add_zero]; simp

/-- Orthogonal projection of `sigmaVel` onto $\phi_i$ for general index $i$. -/
theorem integral_sigmaVel_mul_phi_eq_ite (vm : ℝ) (c : ℕ → ℝ) (N i : ℕ) :
    (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, sigmaVel vm c N ζ * phi i ζ =
      if i = 0 then vm else if i ≤ N then c i else 0 := by
  have hfun : (fun ζ ↦ sigmaVel vm c N ζ * phi i ζ) = fun ζ ↦
      vm * (phi 0 ζ * phi i ζ) + ∑ j ∈ Finset.Icc 1 N, c j * (phi j ζ * phi i ζ) := by
    ext ζ; simp only [sigmaVel_apply, phi_zero, one_mul, add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, integral_phi_mul 0 i,
    intervalIntegral.integral_finsetSum (f := fun j ζ ↦ c j * (phi j ζ * phi i ζ))
      fun _ _ ↦ iint (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, integral_phi_mul]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega] ]
    simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have h0i : (0 : ℕ) ≠ i := hi0.symm
    simp only [hi0, h0i, ↓reduceIte, mul_zero, zero_add]
    by_cases hiN : i ≤ N
    · rw [ite_eq_left_iff.mpr (by omega), Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_Icc.mpr ⟨hi1, hiN⟩) hi), ite_eq_left_iff.mpr (by omega)]
      field_simp [show (2 * (i : ℝ) + 1) ≠ 0 by positivity]
    · rw [ite_eq_right_iff.mpr (by omega), Finset.sum_eq_zero fun j hj ↦ by
        simp [show j ≠ i by have := (Finset.mem_Icc.mp hj).2; omega], mul_zero]

/-- Recovery of the $i$-th velocity moment coefficient $c_i$ for $1 \le i \le N$. -/
theorem integral_sigmaVel_mul_phi_eq {vm : ℝ} {c : ℕ → ℝ} {N i : ℕ}
    (hi : 1 ≤ i) (hiN : i ≤ N) :
    (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, sigmaVel vm c N ζ * phi i ζ = c i := by
  rw [integral_sigmaVel_mul_phi_eq_ite]; simp [show i ≠ 0 by omega, hiN]

/-- Depth-averaged quadratic flux integral of two polynomial velocity profiles. -/
theorem integral_sigmaVel_mul_sigmaVel (vm₁ : ℝ) (c₁ : ℕ → ℝ) (N₁ : ℕ)
    (vm₂ : ℝ) (c₂ : ℕ → ℝ) (N₂ : ℕ) :
    ∫ ζ in (0 : ℝ)..1, sigmaVel vm₁ c₁ N₁ ζ * sigmaVel vm₂ c₂ N₂ ζ =
      vm₁ * vm₂ + ∑ j ∈ Finset.Icc 1 (min N₁ N₂), c₁ j * c₂ j / (2 * (j : ℝ) + 1) := by
  have hfun : (fun ζ ↦ sigmaVel vm₁ c₁ N₁ ζ * sigmaVel vm₂ c₂ N₂ ζ) = fun ζ ↦
      vm₁ * vm₂ + vm₁ * (∑ k ∈ Finset.Icc 1 N₂, c₂ k * phi k ζ) +
        vm₂ * (∑ j ∈ Finset.Icc 1 N₁, c₁ j * phi j ζ) +
        ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, (c₁ j * c₂ k) * (phi j ζ * phi k ζ) := by
    ext ζ; simp only [sigmaVel_apply]
    have hsm : (∑ j ∈ Finset.Icc 1 N₁, c₁ j * phi j ζ) *
        (∑ k ∈ Finset.Icc 1 N₂, c₂ k * phi k ζ) =
        ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, (c₁ j * c₂ k) * (phi j ζ * phi k ζ) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination hsm
  have hs0 (N : ℕ) (c : ℕ → ℝ) : ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 N, c j * phi j ζ = 0 := by
    rw [intervalIntegral.integral_finsetSum (f := fun j ζ ↦ c j * phi j ζ)
      fun _ _ ↦ iint (by fun_prop)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [intervalIntegral.integral_const_mul,
        integral_phi_eq_zero (Finset.mem_Icc.mp hj).1, mul_zero]
  have hdbl : ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂,
      (c₁ j * c₂ k) * (phi j ζ * phi k ζ) =
      ∑ j ∈ Finset.Icc 1 (min N₁ N₂), c₁ j * c₂ j / (2 * (j : ℝ) + 1) := by
    rw [intervalIntegral.integral_finsetSum (f := fun j ζ ↦
        ∑ k ∈ Finset.Icc 1 N₂, (c₁ j * c₂ k) * (phi j ζ * phi k ζ)) fun _ _ ↦ iint (by fun_prop)]
    have hinner : ∀ j : ℕ, ∫ ζ in (0 : ℝ)..1, ∑ k ∈ Finset.Icc 1 N₂,
        (c₁ j * c₂ k) * (phi j ζ * phi k ζ) =
        ∑ k ∈ Finset.Icc 1 N₂, (c₁ j * c₂ k) * (if j = k then (2 * (k : ℝ) + 1)⁻¹ else 0) :=
      fun j ↦ by
        rw [intervalIntegral.integral_finsetSum (f := fun k ζ ↦
            (c₁ j * c₂ k) * (phi j ζ * phi k ζ)) fun _ _ ↦ iint (by fun_prop)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [intervalIntegral.integral_const_mul, integral_phi_mul]
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left N₁ N₂)) (fun j hj1 hjmin ↦ by
      rcases Finset.mem_Icc.mp hj1 with ⟨hj_ge, hj_le⟩
      have hj_gt : N₂ < j := by
        by_contra hle; exact hjmin (Finset.mem_Icc.mpr ⟨hj_ge, le_min hj_le (by omega)⟩)
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show j ≠ k by have := (Finset.mem_Icc.mp hk).2; omega])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj_ge, hj_min⟩
    rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [Ne.symm hkj])
      (fun hj2 ↦ absurd (Finset.mem_Icc.mpr ⟨hj_ge, hj_min.trans (min_le_right _ _)⟩) hj2)]
    simp [div_eq_mul_inv]
  rw [hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_add intervalIntegrable_const (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hs0, hs0, hdbl]; simp

/-- Galerkin projection of the product of two polynomial velocities onto $\phi_i$ ($i \ge 1$). -/
theorem integral_phi_mul_sigmaVel_mul_sigmaVel {i : ℕ} (hi : 1 ≤ i)
    (vm₁ : ℝ) (c₁ : ℕ → ℝ) (N₁ : ℕ) (vm₂ : ℝ) (c₂ : ℕ → ℝ) (N₂ : ℕ) :
    (2 * (i : ℝ) + 1) *
        ∫ ζ in (0 : ℝ)..1, phi i ζ * sigmaVel vm₁ c₁ N₁ ζ * sigmaVel vm₂ c₂ N₂ ζ =
      vm₁ * (if i ≤ N₂ then c₂ i else 0) + vm₂ * (if i ≤ N₁ then c₁ i else 0) +
        ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, coeffA i j k * c₁ j * c₂ k := by
  have hfun : (fun ζ ↦ phi i ζ * sigmaVel vm₁ c₁ N₁ ζ * sigmaVel vm₂ c₂ N₂ ζ) = fun ζ ↦
      vm₁ * (sigmaVel vm₂ c₂ N₂ ζ * phi i ζ) +
        vm₂ * ((∑ j ∈ Finset.Icc 1 N₁, c₁ j * phi j ζ) * phi i ζ) +
        ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂,
          (c₁ j * c₂ k) * (phi i ζ * phi j ζ * phi k ζ) := by
    ext ζ; simp only [sigmaVel_apply]
    have hsm : phi i ζ * ((∑ j ∈ Finset.Icc 1 N₁, c₁ j * phi j ζ) *
        (∑ k ∈ Finset.Icc 1 N₂, c₂ k * phi k ζ)) =
        ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂,
          (c₁ j * c₂ k) * (phi i ζ * phi j ζ * phi k ζ) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination hsm
  have hi0 : i ≠ 0 := by omega
  have ht1 : (2 * (i : ℝ) + 1) * (vm₁ * ∫ ζ in (0 : ℝ)..1, sigmaVel vm₂ c₂ N₂ ζ * phi i ζ) =
      vm₁ * (if i ≤ N₂ then c₂ i else 0) := by
    rw [mul_left_comm, integral_sigmaVel_mul_phi_eq_ite]; simp [hi0]
  have ht2 : (2 * (i : ℝ) + 1) *
      (vm₂ * ∫ ζ in (0 : ℝ)..1, (∑ j ∈ Finset.Icc 1 N₁, c₁ j * phi j ζ) * phi i ζ) =
      vm₂ * (if i ≤ N₁ then c₁ i else 0) := by
    have h0 := integral_sigmaVel_mul_phi_eq_ite 0 c₁ N₁ i
    simp only [sigmaVel_def, zero_add, hi0, ↓reduceIte] at h0; rw [mul_left_comm, h0]
  have ht3 : (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 N₁,
      ∑ k ∈ Finset.Icc 1 N₂, (c₁ j * c₂ k) * (phi i ζ * phi j ζ * phi k ζ) =
      ∑ j ∈ Finset.Icc 1 N₁, ∑ k ∈ Finset.Icc 1 N₂, coeffA i j k * c₁ j * c₂ k := by
    rw [intervalIntegral.integral_finsetSum (f := fun j ζ ↦
        ∑ k ∈ Finset.Icc 1 N₂, (c₁ j * c₂ k) * (phi i ζ * phi j ζ * phi k ζ))
      fun _ _ ↦ iint (by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun k ζ ↦
        (c₁ j * c₂ k) * (phi i ζ * phi j ζ * phi k ζ)) fun _ _ ↦ iint (by fun_prop), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_const_mul, coeffA_def]; ring
  rw [hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_add, mul_add, ht1, ht2, ht3]

/-- Vertical coupling integral $\sum_{j=1}^{N} d_j \int_0^\zeta \phi_j(z)\,dz$. -/
def vertCouplingInt (d : ℕ → ℝ) (N : ℕ) (ζ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, d j * ∫ z in (0 : ℝ)..ζ, phi j z
lemma vertCouplingInt_def (d : ℕ → ℝ) (N : ℕ) :
    vertCouplingInt d N = fun ζ ↦ ∑ j ∈ Finset.Icc 1 N, d j * ∫ z in (0 : ℝ)..ζ, phi j z := rfl
@[grind =] lemma vertCouplingInt_apply (d : ℕ → ℝ) (N : ℕ) (ζ : ℝ) :
    vertCouplingInt d N ζ = ∑ j ∈ Finset.Icc 1 N, d j * ∫ z in (0 : ℝ)..ζ, phi j z := rfl

private lemma integral_deriv_phi_mul_integral_phi {i j : ℕ} (_hi : 1 ≤ i) (hj : 1 ≤ j) :
    (2 * (i : ℝ) + 1) *
        ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z =
      if i = j then -1 else 0 := by
  let u : ℝ → ℝ := fun ζ ↦ ∫ z in (0 : ℝ)..ζ, phi j z
  have hu_deriv (ζ : ℝ) : HasDerivAt u (phi j ζ) ζ :=
    intervalIntegral.integral_hasDerivAt_right ((continuous_phi j).intervalIntegrable 0 ζ)
      ((continuous_phi j).stronglyMeasurableAtFilter volume (𝓝 ζ)) (continuous_phi j).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := u) (v := phi i) (u' := phi j)
    (v' := fun ζ ↦ (derivative (phiPoly i)).eval ζ) (continuous_int_phi j).continuousOn
    (continuous_phi i).continuousOn (fun ζ _ ↦ hu_deriv ζ) (fun ζ _ ↦ hasDerivAt_phi i ζ)
    (iint (continuous_phi j)) (iint (continuous_poly_eval _))
  simp only [show u 1 = 0 from integral_phi_zero_to_one hj,
    show u 0 = 0 from integral_phi_zero_to_zero j, zero_mul, sub_zero, zero_sub] at hibp
  rw [show ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ * u ζ =
      ∫ ζ in (0 : ℝ)..1, u ζ * (derivative (phiPoly i)).eval ζ from
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
    hibp, show (fun ζ ↦ phi j ζ * phi i ζ) = fun ζ ↦ phi i ζ * phi j ζ from
      funext fun _ ↦ mul_comm _ _, mul_neg, integral_phi_mul i j]
  split_ifs with hij
  · subst hij; rw [mul_inv_cancel₀ (by positivity)]
  · simp

/-- Galerkin projection of the vertical-coupling product onto $\phi_i'$ ($i \ge 1$). -/
theorem integral_deriv_phi_mul_sigmaVel_mul_vertCoupling {i : ℕ} (hi : 1 ≤ i)
    (vm : ℝ) (c : ℕ → ℝ) (Nc : ℕ) (d : ℕ → ℝ) (Nd : ℕ) :
    -(2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1,
        (derivative (phiPoly i)).eval ζ * sigmaVel vm c Nc ζ * vertCouplingInt d Nd ζ =
      (if i ≤ Nd then vm * d i else 0) -
        ∑ j ∈ Finset.Icc 1 Nd, ∑ k ∈ Finset.Icc 1 Nc, coeffB i j k * c k * d j := by
  have hfun : (fun ζ ↦ (derivative (phiPoly i)).eval ζ * sigmaVel vm c Nc ζ *
        vertCouplingInt d Nd ζ) = fun ζ ↦
      ∑ j ∈ Finset.Icc 1 Nd, (vm * d j) *
        ((derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z) +
      ∑ j ∈ Finset.Icc 1 Nd, ∑ k ∈ Finset.Icc 1 Nc, (c k * d j) *
        ((derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) * phi k ζ) := by
    ext ζ; simp only [sigmaVel_apply, vertCouplingInt_apply, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpart1 : -(2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 Nd, (vm * d j) *
      ((derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z) =
      if i ≤ Nd then vm * d i else 0 := by
    rw [intervalIntegral.integral_finsetSum (f := fun j ζ ↦ (vm * d j) *
        ((derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z))
        fun _ _ ↦ iint (by fun_prop), Finset.mul_sum]
    have hs : ∀ j ∈ Finset.Icc 1 Nd, -(2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1,
        (vm * d j) * ((derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z) =
        if i = j then vm * d j else 0 := fun j hj ↦ by
      rw [intervalIntegral.integral_const_mul,
        show -(2 * (i : ℝ) + 1) * (vm * d j * ∫ ζ in (0 : ℝ)..1,
          (derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z) =
          (vm * d j) * -((2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1,
            (derivative (phiPoly i)).eval ζ * ∫ z in (0 : ℝ)..ζ, phi j z) by ring,
        integral_deriv_phi_mul_integral_phi hi (Finset.mem_Icc.mp hj).1]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hs]
    by_cases hiN : i ≤ Nd
    · rw [ite_eq_left_iff.mpr (by omega),
        Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Ne.symm hji])
          (fun hi_mem ↦ absurd (Finset.mem_Icc.mpr ⟨hi, hiN⟩) hi_mem)]; simp
    · rw [ite_eq_right_iff.mpr (by omega)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        simp [show i ≠ j by have := (Finset.mem_Icc.mp hj).2; omega]
  have hpart2 : -(2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, ∑ j ∈ Finset.Icc 1 Nd,
      ∑ k ∈ Finset.Icc 1 Nc, (c k * d j) *
        ((derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) * phi k ζ) =
      -∑ j ∈ Finset.Icc 1 Nd, ∑ k ∈ Finset.Icc 1 Nc, coeffB i j k * c k * d j := by
    rw [intervalIntegral.integral_finsetSum (f := fun j ζ ↦ ∑ k ∈ Finset.Icc 1 Nc, (c k * d j) *
        ((derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) * phi k ζ))
      fun _ _ ↦ iint (by fun_prop), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun k ζ ↦ (c k * d j) *
        ((derivative (phiPoly i)).eval ζ * (∫ z in (0 : ℝ)..ζ, phi j z) * phi k ζ))
      fun _ _ ↦ iint (by fun_prop), Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_const_mul, coeffB_def]; ring
  rw [hfun, intervalIntegral.integral_add (iint (by fun_prop)) (iint (by fun_prop)),
    mul_add, hpart1, hpart2, sub_eq_add_neg]

/-- Zeroth-mode Galerkin projection of the Newtonian viscous and slip source term. -/
theorem galerkin_viscous_zero (ν lam h vm : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    -(ν / lam) * sigmaVel vm c N 0 - (ν / h) * ∫ ζ in (0 : ℝ)..1,
        (derivative (phiPoly 0)).eval ζ *
          ∑ j ∈ Finset.Icc 1 N, c j * (derivative (phiPoly j)).eval ζ =
      -(ν / lam) * (vm + ∑ j ∈ Finset.Icc 1 N, c j) := by
  have hd0 : derivative (phiPoly 0) = 0 := by simp [phiPoly_def]
  simp [hd0, sigmaVel_eval_zero]

/-- Mode-$i$ Galerkin projection of the Newtonian viscous and slip source term. -/
theorem galerkin_viscous_mode (ν lam h : ℝ) (hh : h ≠ 0) (hl : lam ≠ 0)
    (vm : ℝ) (c : ℕ → ℝ) (N i : ℕ) :
    -(2 * (i : ℝ) + 1) * (ν / lam) * phi i 0 * sigmaVel vm c N 0 -
      (2 * (i : ℝ) + 1) * (ν / h) * ∫ ζ in (0 : ℝ)..1,
        (derivative (phiPoly i)).eval ζ *
          ∑ j ∈ Finset.Icc 1 N, c j * (derivative (phiPoly j)).eval ζ =
      -(2 * (i : ℝ) + 1) * (ν / lam) *
        (vm + ∑ j ∈ Finset.Icc 1 N, c j * (1 + (lam / h) * coeffC i j)) := by
  have hint : ∫ ζ in (0 : ℝ)..1, (derivative (phiPoly i)).eval ζ *
      ∑ j ∈ Finset.Icc 1 N, c j * (derivative (phiPoly j)).eval ζ =
      ∑ j ∈ Finset.Icc 1 N, c j * coeffC i j := by
    rw [show (fun ζ ↦ (derivative (phiPoly i)).eval ζ *
        ∑ j ∈ Finset.Icc 1 N, c j * (derivative (phiPoly j)).eval ζ) = fun ζ ↦
        ∑ j ∈ Finset.Icc 1 N,
          c j * ((derivative (phiPoly i)).eval ζ * (derivative (phiPoly j)).eval ζ)
        from funext fun ζ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum (f := fun j ζ ↦
        c j * ((derivative (phiPoly i)).eval ζ * (derivative (phiPoly j)).eval ζ))
      fun _ _ ↦ iint (by fun_prop)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [intervalIntegral.integral_const_mul, coeffC_def]
  rw [phi_eval_zero, sigmaVel_eval_zero, hint]
  simp only [mul_add, Finset.mul_sum, mul_one]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hh, hl]; ring

end Papers.arxiv_2302_07952
