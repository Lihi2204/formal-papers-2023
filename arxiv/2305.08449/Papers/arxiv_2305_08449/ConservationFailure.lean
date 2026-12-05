module

public import Papers.arxiv_2305_08449.StructuralProperties

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring

/-!
# Failure of Conservation and Formal `$L^2$` Integration by Parts (`arXiv:2305.08449v1`, Section 5)

This module formalizes the conservation-failure obstructions and boundary-vanishing formal `$L^2$`
integration-by-parts identities from Section 5 (*"Discussion"*, lines 419–426) of Matteo Casati
and Danda Zhang, *"Multidimensional Integrable Deformations of Integrable PDEs"*
(`arXiv:2305.08449v1`):
* Integration-by-parts verification on `[0, 1]^2` for `formalAdjointFirstOrder`
  (`unitSquareIntegral_formalAdjointFirstOrder`).
* Evolution identity `\label{eq:consfail}` for deformed conserved densities
  (`dt_aeval_density_eq_divergence_defect`, `gen_dt_density_eq_divergence_defect`,
  `gen_dt_density_eq_divergence_defect_of_order_le_one`).
* Explicit polynomial non-conservation obstruction against arbitrary currents `(J̃, f)` vanishing
  on the boundary of `[0, 1]^2` (`exists_dt_density_not_total_divergence`).
* Universal 2D Euler–Lagrange variational operator `eulerLagrange2D` (`E_u(∂_x P + ∂_y Q) = 0`)
  proving unconditionally in the 2D `(x, y)`-jet polynomial ring `MvPolynomial (Unit × ℕ × ℕ) ℚ`
  that `∂_t ρ_α` is not in general a total spatial divergence `∂_x J̃ + ∂_y f` without any
  boundary assumptions (`exists_dt_density_not_jet_total_divergence`).

## Source correspondence

* Formal `$L^2$` adjoint integration by parts (Section 5, lines 419–420):
  `unitSquareIntegral_formalAdjointFirstOrder`.
* Failure of conservation `\label{eq:consfail}` (Section 5, lines 421–426):
  `dt_aeval_density_eq_divergence_defect`, `gen_dt_density_eq_divergence_defect`,
  `gen_dt_density_eq_divergence_defect_of_order_le_one`,
  `exists_dt_density_not_total_divergence`, `eulerLagrange2D`, `eulerLagrange2D_add`,
  `eulerLagrange2D_derivX_eq_zero`, `eulerLagrange2D_derivY_eq_zero`,
  `exists_dt_density_not_jet_total_divergence`.

## Formalization notes

* None in Section 5; the boundary-vanishing hypothesis in `exists_dt_density_not_total_divergence`
  algebraizes *"integrated over all the spatial domain"* (line 421) on `[0, 1]^2` for arbitrary
  polynomials vanishing on the boundary, complemented by
  `exists_dt_density_not_jet_total_divergence` in the unconditional 2D jet ring.
-/

public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation

section ConservationFailure

variable {R A κ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Evolution of conserved densities under the deformed flow**: if
`u : κ → A` solves the deformed system `T̂ u^i = F̄^i` and `(ρ α, J α)` is a conservation law for
the `(1+1)`-dimensional system `u^i_t = F^i`, then
`∂_t(ρ_α(u)) = ∂_x J̄_α + ∑_β (ρ_β(u) ∂_{x^β} J̄_α - J̄_β ∂_{x^β}(ρ_α(u)))`. -/
theorem dt_aeval_density_eq_divergence_defect [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i))
    {α : ι} (hcons : IsJetConservationLaw F (ρ α) (J α)) :
    dt (aeval u (ρ α)) =
      dx (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α)) +
        ∑ β : ι,
          (aeval u (ρ β) *
              daux β (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α)) -
            deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J β) *
              daux β (aeval u (ρ α))) := by
  have h0 :=
    deformedTimeDeriv_density_sub_deformedSpatialDeriv_flux_eq_zero
      dt dx daux ρ J F u hu hcons
  rw [deformedTimeDeriv_apply, deformedSpatialDeriv_apply, sub_eq_zero] at h0
  have h1 := eq_sub_of_add_eq h0
  rw [h1, Finset.sum_sub_distrib, add_sub_assoc]

/-- **Generalized density-evolution defect identity (`\label{eq:consfail}` for general densities)**:
whenever `L = dx + ∑_β ρ̄_β ∂_{x^β}` and `T = dt + ∑_β J̄_β ∂_{x^β}` satisfy `T ρ̄_α = L J̄_α`,
`∂_t ρ̄_α = ∂_x J̄_α + ∑_β (ρ̄_β ∂_{x^β} J̄_α - J̄_β ∂_{x^β} ρ̄_α)`. -/
theorem gen_dt_density_eq_divergence_defect [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux ρ u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hLT : ⁅L, T⁆ = 0)
    {α : ι} (hcons : IsBijetConservationLaw (ρ α) (J α)) :
    dt (deformBijetPoly L T u (ρ α)) =
      dx (deformBijetPoly L T u (J α)) +
        ∑ β : ι,
          (deformBijetPoly L T u (ρ β) * daux β (deformBijetPoly L T u (J α)) -
            deformBijetPoly L T u (J β) * daux β (deformBijetPoly L T u (ρ α))) := by
  have h0 := (sub_eq_zero.mp
    (genDeformedSpatialDeriv_flux_sub_genDeformedTimeDeriv_density_eq_zero hLT u hcons)).symm
  have hT_eq : T (deformBijetPoly L T u (ρ α)) =
      dt (deformBijetPoly L T u (ρ α)) +
        ∑ β : ι, deformBijetPoly L T u (J β) * daux β (deformBijetPoly L T u (ρ α)) := by
    have htmp := congrFun (congrArg DFunLike.coe hT) (deformBijetPoly L T u (ρ α))
    simpa only [genDeformedTimeDeriv_apply] using htmp
  have hL_eq : L (deformBijetPoly L T u (J α)) =
      dx (deformBijetPoly L T u (J α)) +
        ∑ β : ι, deformBijetPoly L T u (ρ β) * daux β (deformBijetPoly L T u (J α)) := by
    have htmp := congrFun (congrArg DFunLike.coe hL) (deformBijetPoly L T u (J α))
    simpa only [genDeformedSpatialDeriv_apply] using htmp
  rw [hT_eq, hL_eq] at h0
  rw [eq_sub_of_add_eq h0, Finset.sum_sub_distrib, add_sub_assoc]

/-- **Non-circular density-evolution defect identity (`\label{eq:consfail}` for order-`≤ 1`
densities)**: without assuming `[L, T] = 0` upfront, when each conserved density `ρ₀ α` depends
only on `(u^i, u^i_x)`, `(embedBijetZero (ρ₀ α), J α)` satisfies the `(1+1)`-dimensional
conservation law, and the implicit-function Jacobian determinant is regular (`IsRegular`),
`L` and `T` automatically commute via `lie_genDeformedOperators_eq_zero_of_order_le_one_multi`
and `ρ̄_{0,α}` satisfies
`∂_t ρ̄_{0,α} = ∂_x J̄_α + ∑_β (ρ̄_{0,β} ∂_{x^β} J̄_α - J̄_β ∂_{x^β} ρ̄_{0,α})`. -/
theorem gen_dt_density_eq_divergence_defect_of_order_le_one
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ₀ : ι → MvPolynomial (κ × ℕ) R) (J : ι → MvPolynomial (κ × ℕ × ℕ) R) (u : κ → A)
    (L T : Derivation R A A)
    (hL : L = genDeformedSpatialDeriv dx daux (fun α ↦ embedBijetZero (ρ₀ α)) u L T)
    (hT : T = genDeformedTimeDeriv dt daux J u L T)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hρ₀ : ∀ α, ρ₀ α ∈ supported R {im : κ × ℕ | im.2 ≤ 1})
    (hcons : ∀ α, IsBijetConservationLaw (embedBijetZero (ρ₀ α)) (J α))
    (hreg :
      IsRegular
        (1 - Matrix.of (fun β α : ι ↦
          ∑ i ∈ (ρ₀ β).vars.image Prod.fst,
            deformJetPoly L u (pderiv (i, 1) (ρ₀ β)) * daux α (u i))).det)
    (α : ι) :
    dt (deformJetPoly L u (ρ₀ α)) =
      dx (deformBijetPoly L T u (J α)) +
        ∑ β : ι,
          (deformJetPoly L u (ρ₀ β) * daux β (deformBijetPoly L T u (J α)) -
            deformBijetPoly L T u (J β) * daux β (deformJetPoly L u (ρ₀ α))) := by
  have hLT : ⁅L, T⁆ = 0 :=
    lie_genDeformedOperators_eq_zero_of_order_le_one_multi dt dx daux ρ₀ J u L T
      hL hT hxt hxaux htaux haux hρ₀ hcons hreg
  have hdef :=
    gen_dt_density_eq_divergence_defect dt dx daux (fun β ↦ embedBijetZero (ρ₀ β)) J u L T
      hL hT hLT (hcons α)
  simpa only [deformBijetPoly_embedBijetZero] using hdef

/-- Formal integral `∫_0^1 ∫_0^1 p(x, y) dx dy` of a bivariate rational polynomial `p ∈ ℚ[x, y]`. -/
noncomputable def unitSquareIntegral (p : MvPolynomial (Fin 2) ℚ) : ℚ :=
  ∑ m ∈ p.support, p.coeff m / (((m 0 + 1 : ℕ) : ℚ) * ((m 1 + 1 : ℕ) : ℚ))

private theorem unitSquareIntegral_eq_sum_of_subset
    {p : MvPolynomial (Fin 2) ℚ} {S : Finset (Fin 2 →₀ ℕ)} (hS : p.support ⊆ S) :
    unitSquareIntegral p =
      ∑ m ∈ S, p.coeff m / (((m 0 + 1 : ℕ) : ℚ) * ((m 1 + 1 : ℕ) : ℚ)) := by
  unfold unitSquareIntegral
  refine Finset.sum_subset hS fun m _ hm ↦ ?_
  rw [notMem_support_iff.mp hm, zero_div]

private theorem coeff_add_apply (p q : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  rfl

private theorem coeff_sub_apply (p q : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m :=
  rfl

private theorem unitSquareIntegral_add (p q : MvPolynomial (Fin 2) ℚ) :
    unitSquareIntegral (p + q) = unitSquareIntegral p + unitSquareIntegral q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := support_add
  rw [unitSquareIntegral_eq_sum_of_subset hsub,
    unitSquareIntegral_eq_sum_of_subset Finset.subset_union_left,
    unitSquareIntegral_eq_sum_of_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_add_apply, add_div]

private theorem unitSquareIntegral_sub (p q : MvPolynomial (Fin 2) ℚ) :
    unitSquareIntegral (p - q) = unitSquareIntegral p - unitSquareIntegral q := by
  classical
  have hsub : (p - q).support ⊆ p.support ∪ q.support := by
    intro m hm
    simp only [mem_support_iff, coeff_sub_apply, Finset.mem_union] at hm ⊢
    by_contra hnot
    push Not at hnot
    exact hm (by rw [hnot.1, hnot.2, sub_zero])
  rw [unitSquareIntegral_eq_sum_of_subset hsub,
    unitSquareIntegral_eq_sum_of_subset Finset.subset_union_left,
    unitSquareIntegral_eq_sum_of_subset Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_sub_apply, sub_div]

private theorem unitSquareIntegral_monomial (m : Fin 2 →₀ ℕ) (c : ℚ) :
    unitSquareIntegral (monomial m c) = c / (((m 0 + 1 : ℕ) : ℚ) * ((m 1 + 1 : ℕ) : ℚ)) := by
  by_cases hc : c = 0
  · subst hc
    simp [unitSquareIntegral]
  · unfold unitSquareIntegral
    rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim), Finset.sum_singleton,
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private noncomputable def unitIntervalIntegral1D (q : MvPolynomial Unit ℚ) : ℚ :=
  ∑ m ∈ q.support, q.coeff m / ((m () + 1 : ℕ) : ℚ)

private theorem unitIntervalIntegral1D_eq_sum_of_subset
    {q : MvPolynomial Unit ℚ} {S : Finset (Unit →₀ ℕ)} (hS : q.support ⊆ S) :
    unitIntervalIntegral1D q = ∑ m ∈ S, q.coeff m / ((m () + 1 : ℕ) : ℚ) := by
  unfold unitIntervalIntegral1D
  refine Finset.sum_subset hS fun m _ hm ↦ ?_
  rw [notMem_support_iff.mp hm, zero_div]

private theorem unitIntervalIntegral1D_add (p q : MvPolynomial Unit ℚ) :
    unitIntervalIntegral1D (p + q) = unitIntervalIntegral1D p + unitIntervalIntegral1D q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := support_add
  rw [unitIntervalIntegral1D_eq_sum_of_subset hsub,
    unitIntervalIntegral1D_eq_sum_of_subset Finset.subset_union_left,
    unitIntervalIntegral1D_eq_sum_of_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change (p.coeff m + q.coeff m) / ((m () + 1 : ℕ) : ℚ) =
    p.coeff m / ((m () + 1 : ℕ) : ℚ) + q.coeff m / ((m () + 1 : ℕ) : ℚ)
  rw [add_div]

private theorem unitIntervalIntegral1D_monomial (d : ℕ) (c : ℚ) :
    unitIntervalIntegral1D (monomial (Finsupp.single () d) c) = c / ((d + 1 : ℕ) : ℚ) := by
  by_cases hc : c = 0
  · subst hc
    simp [unitIntervalIntegral1D]
  · unfold unitIntervalIntegral1D
    rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim), Finset.sum_singleton,
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finsupp.single_eq_same]

private noncomputable def eval1Y (x : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial Unit ℚ :=
  eval₂ C (Fin.cases (C x) (fun _ ↦ X ())) p

private noncomputable def eval1X (y : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial Unit ℚ :=
  eval₂ C (Fin.cases (X ()) (fun _ ↦ C y)) p

private theorem eval1Y_add (x : ℚ) (a b : MvPolynomial (Fin 2) ℚ) :
    eval1Y x (a + b) = eval1Y x a + eval1Y x b := by
  simp [eval1Y, eval₂_add]

private theorem eval1X_add (y : ℚ) (a b : MvPolynomial (Fin 2) ℚ) :
    eval1X y (a + b) = eval1X y a + eval1X y b := by
  simp [eval1X, eval₂_add]

private theorem eval_eval1Y (x y : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    eval (fun _ : Unit ↦ y) (eval1Y x p) = eval ![x, y] p := by
  unfold eval1Y
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with ⟨_ | _, hi⟩
    · simp [hp]
    · simp [hp]

private theorem eval_eval1X (x y : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    eval (fun _ : Unit ↦ x) (eval1X y p) = eval ![x, y] p := by
  unfold eval1X
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with ⟨_ | _, hi⟩
    · simp [hp]
    · simp [hp]

private theorem eval1Y_eq_zero_of_forall_eval {x : ℚ} {p : MvPolynomial (Fin 2) ℚ}
    (h : ∀ y : ℚ, eval ![x, y] p = 0) :
    eval1Y x p = 0 := by
  refine MvPolynomial.funext fun f ↦ ?_
  have h1 := eval_eval1Y x (f ()) p
  rw [h (f ())] at h1
  simpa using h1

private theorem eval1X_eq_zero_of_forall_eval {y : ℚ} {p : MvPolynomial (Fin 2) ℚ}
    (h : ∀ x : ℚ, eval ![x, y] p = 0) :
    eval1X y p = 0 := by
  refine MvPolynomial.funext fun f ↦ ?_
  have h1 := eval_eval1X (f ()) y p
  rw [h (f ())] at h1
  simpa using h1

private theorem eval1Y_monomial (x : ℚ) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    eval1Y x (monomial m c) = monomial (Finsupp.single () (m 1)) (c * x ^ m 0) := by
  unfold eval1Y
  rw [eval₂_monomial]
  have hprod :
      (m.prod fun n e ↦ (Fin.cases (C x) (fun _ ↦ X ()) n : MvPolynomial Unit ℚ) ^ e) =
        C x ^ m 0 * X () ^ m 1 := by
    rw [Finsupp.prod,
      Finset.prod_subset (Finset.subset_univ m.support)
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
      Fin.prod_univ_two]
    rfl
  rw [hprod, ← C_pow, ← mul_assoc, ← C_mul]
  have hx : (X () : MvPolynomial Unit ℚ) ^ m 1 = monomial (Finsupp.single () (m 1)) 1 := by
    simp [X, monomial_pow]
  rw [hx, C_mul_monomial, mul_one]

private theorem eval1X_monomial (y : ℚ) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    eval1X y (monomial m c) = monomial (Finsupp.single () (m 0)) (c * y ^ m 1) := by
  unfold eval1X
  rw [eval₂_monomial]
  have hprod :
      (m.prod fun n e ↦ (Fin.cases (X ()) (fun _ ↦ C y) n : MvPolynomial Unit ℚ) ^ e) =
        X () ^ m 0 * C y ^ m 1 := by
    rw [Finsupp.prod,
      Finset.prod_subset (Finset.subset_univ m.support)
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
      Fin.prod_univ_two]
    rfl
  rw [hprod, ← C_pow, mul_left_comm, ← C_mul]
  have hx : (X () : MvPolynomial Unit ℚ) ^ m 0 = monomial (Finsupp.single () (m 0)) 1 := by
    simp [X, monomial_pow]
  rw [mul_comm (X () ^ m 0), hx, C_mul_monomial, mul_one]

private theorem unitSquareIntegral_pderiv_zero_eq (p : MvPolynomial (Fin 2) ℚ) :
    unitSquareIntegral (pderiv 0 p) =
      unitIntervalIntegral1D (eval1Y 1 p) - unitIntervalIntegral1D (eval1Y 0 p) := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, unitSquareIntegral_add, eval1Y_add, eval1Y_add, unitIntervalIntegral1D_add,
      unitIntervalIntegral1D_add, ha, hb]
    ring
  | monomial m c =>
    rw [pderiv_monomial, eval1Y_monomial, eval1Y_monomial,
      unitIntervalIntegral1D_monomial, unitIntervalIntegral1D_monomial]
    cases hm0 : m 0 with
    | zero =>
      simp [unitSquareIntegral]
    | succ k =>
      rw [unitSquareIntegral_monomial]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), hm0, Nat.add_sub_cancel,
        Nat.sub_zero, one_pow, mul_one, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div,
        sub_zero, Nat.cast_add, Nat.cast_one]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hne]

private theorem unitSquareIntegral_pderiv_one_eq (p : MvPolynomial (Fin 2) ℚ) :
    unitSquareIntegral (pderiv 1 p) =
      unitIntervalIntegral1D (eval1X 1 p) - unitIntervalIntegral1D (eval1X 0 p) := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, unitSquareIntegral_add, eval1X_add, eval1X_add, unitIntervalIntegral1D_add,
      unitIntervalIntegral1D_add, ha, hb]
    ring
  | monomial m c =>
    rw [pderiv_monomial, eval1X_monomial, eval1X_monomial,
      unitIntervalIntegral1D_monomial, unitIntervalIntegral1D_monomial]
    cases hm1 : m 1 with
    | zero =>
      simp [unitSquareIntegral]
    | succ k =>
      rw [unitSquareIntegral_monomial]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), hm1, Nat.add_sub_cancel,
        Nat.sub_zero, one_pow, mul_one, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div,
        sub_zero, Nat.cast_add, Nat.cast_one]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hne]

private theorem unitSquareIntegral_pderiv_zero_of_boundary_zero
    {p : MvPolynomial (Fin 2) ℚ}
    (h0 : ∀ y : ℚ, eval ![0, y] p = 0)
    (h1 : ∀ y : ℚ, eval ![1, y] p = 0) :
    unitSquareIntegral (pderiv 0 p) = 0 := by
  rw [unitSquareIntegral_pderiv_zero_eq, eval1Y_eq_zero_of_forall_eval h1,
    eval1Y_eq_zero_of_forall_eval h0, sub_self]

private theorem unitSquareIntegral_pderiv_one_of_boundary_zero
    {p : MvPolynomial (Fin 2) ℚ}
    (h0 : ∀ x : ℚ, eval ![x, 0] p = 0)
    (h1 : ∀ x : ℚ, eval ![x, 1] p = 0) :
    unitSquareIntegral (pderiv 1 p) = 0 := by
  rw [unitSquareIntegral_pderiv_one_eq, eval1X_eq_zero_of_forall_eval h1,
    eval1X_eq_zero_of_forall_eval h0, sub_self]

/-- **Integration-by-parts verification on `[0, 1]^2` for `formalAdjointFirstOrder`**: for any
polynomials `f, g : MvPolynomial (Fin 2) ℚ` such that `f * g` vanishes on `x ∈ {0, 1}` and
`ρ(u) * f * g` vanishes on `y ∈ {0, 1}`, pairing `f` with `L̂ g = (∂_x + ρ(u) ∂_y) g` over
`[0, 1]^2` coincides with pairing `formalAdjointFirstOrder dx (fun _ ↦ dy) (fun _ ↦ ρ(u)) f`
with `g`. -/
theorem unitSquareIntegral_formalAdjointFirstOrder
    (ρ : Unit → MvPolynomial Unit ℚ) (u f g : MvPolynomial (Fin 2) ℚ)
    (hx0 : ∀ y : ℚ, eval ![0, y] (f * g) = 0)
    (hx1 : ∀ y : ℚ, eval ![1, y] (f * g) = 0)
    (hy0 : ∀ x : ℚ, eval ![x, 0] (aeval (fun _ : Unit ↦ u) (ρ ()) * (f * g)) = 0)
    (hy1 : ∀ x : ℚ, eval ![x, 1] (aeval (fun _ : Unit ↦ u) (ρ ()) * (f * g)) = 0) :
    unitSquareIntegral
        (f * deformedSpatialDeriv (pderiv 0) (fun _ : Unit ↦ pderiv 1) ρ (fun _ ↦ u) g) =
      unitSquareIntegral
        (formalAdjointFirstOrder (pderiv 0) (fun _ : Unit ↦ pderiv 1)
          (fun _ ↦ aeval (fun _ : Unit ↦ u) (ρ ())) f * g) := by
  have hid :
      f * deformedSpatialDeriv (pderiv 0) (fun _ : Unit ↦ pderiv 1) ρ (fun _ ↦ u) g -
          formalAdjointFirstOrder (pderiv 0) (fun _ : Unit ↦ pderiv 1)
            (fun _ ↦ aeval (fun _ : Unit ↦ u) (ρ ())) f * g =
        pderiv 0 (f * g) + pderiv 1 (aeval (fun _ : Unit ↦ u) (ρ ()) * (f * g)) := by
    simp only [deformedSpatialDeriv_apply, formalAdjointFirstOrder_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Derivation.leibniz, smul_eq_mul]
    ring
  have hint := congrArg unitSquareIntegral hid
  rw [unitSquareIntegral_sub, unitSquareIntegral_add,
    unitSquareIntegral_pderiv_zero_of_boundary_zero hx0 hx1,
    unitSquareIntegral_pderiv_one_of_boundary_zero hy0 hy1, add_zero] at hint
  exact sub_eq_zero.mp hint

/-- **Failure of conservation in the deformed `t`-evolution (Section 5)**: on the two-variable
polynomial algebra `A = MvPolynomial (Fin 2) ℚ` (`ℚ[x, y]`), for the `(1+1)`-dimensional system
`u_t = u_{xxx}` with conserved density `ρ(u) = u` and flux `J = u_{xx}`, there exists a field `u`
whose deformed density evolution `∂_x J̄ + ρ(u) ∂_y J̄ - J̄ ∂_y(ρ(u))` cannot be written as a total
spatial divergence `∂_x J̃ + ∂_y f` for any polynomial currents `J̃, f : MvPolynomial (Fin 2) ℚ`
vanishing on the boundary of `[0, 1]^2`. -/
theorem exists_dt_density_not_total_divergence :
    ∃ (dx dy : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (u : MvPolynomial (Fin 2) ℚ),
      ⁅dx, dy⁆ = 0 ∧
      ∀ (Jtilde f : MvPolynomial (Fin 2) ℚ),
        (∀ y : ℚ, eval ![0, y] Jtilde = 0) →
        (∀ y : ℚ, eval ![1, y] Jtilde = 0) →
        (∀ x : ℚ, eval ![x, 0] f = 0) →
        (∀ x : ℚ, eval ![x, 1] f = 0) →
        dx (deformJetPoly (deformedSpatialDeriv dx (fun _ : Unit ↦ dy)
              (fun _ ↦ (X () : MvPolynomial Unit ℚ)) (fun _ ↦ u))
            (fun _ ↦ u) (X ((), 2))) +
          u * dy (deformJetPoly (deformedSpatialDeriv dx (fun _ : Unit ↦ dy)
              (fun _ ↦ (X () : MvPolynomial Unit ℚ)) (fun _ ↦ u))
            (fun _ ↦ u) (X ((), 2))) -
          deformJetPoly (deformedSpatialDeriv dx (fun _ : Unit ↦ dy)
              (fun _ ↦ (X () : MvPolynomial Unit ℚ)) (fun _ ↦ u))
            (fun _ ↦ u) (X ((), 2)) * dy u ≠
          dx Jtilde + dy f := by
  let dx : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := pderiv 0
  let dy : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := pderiv 1
  let u : MvPolynomial (Fin 2) ℚ := X 0 + X 1 + X 0 * X 1
  refine ⟨dx, dy, u, ?_, fun Jtilde f hx0 hx1 hy0 hy1 heq ↦ ?_⟩
  · apply Derivation.ext
    intro p
    rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) 0 1 p, sub_self]
    rfl
  · have hzero_rhs : unitSquareIntegral (dx Jtilde + dy f) = 0 := by
      rw [unitSquareIntegral_add, unitSquareIntegral_pderiv_zero_of_boundary_zero hx0 hx1,
        unitSquareIntegral_pderiv_one_of_boundary_zero hy0 hy1, add_zero]
    have hint := congrArg unitSquareIntegral heq
    rw [hzero_rhs] at hint
    revert hint
    simp only [deformJetPoly_X, Function.iterate_succ_apply', Function.iterate_zero_apply,
      deformedSpatialDeriv_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      aeval_X, dx, dy, u, map_add, Derivation.map_one_eq_zero, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    have hpoly :
        (1 : MvPolynomial (Fin 2) ℚ) + X 1 + ((1 + X 1) * X 0 + (X 0 + X 1 + X 0 * X 1)) +
              (1 + X 1 +
                (1 + X 1 + (1 + X 1) +
                  ((1 + X 1) * ((1 + X 0) * X 0) +
                    (X 0 + X 1 + X 0 * X 1) * (X 0 + (1 + X 0))))) +
            (X 0 + X 1 + X 0 * X 1) *
              (1 + X 0 + (1 + (1 + X 0) * X 0) +
                (1 + X 0 + (X 0 + (1 + X 0) + (1 + X 0) * ((1 + X 0) * X 0)))) -
          (1 + (X 0 + X 1 + X 0 * X 1) + (X 1 + (X 0 + X 1 + X 0 * X 1) * X 0) +
              (X 0 + X 1 + X 0 * X 1 +
                ((1 + X 1) * X 0 + (X 0 + X 1 + X 0 * X 1) +
                  (X 0 + X 1 + X 0 * X 1) * ((1 + X 0) * X 0)))) *
            (1 + X 0) =
        monomial 0 3 + monomial (Finsupp.single 0 1) 3 + monomial (Finsupp.single 1 1) 6 +
          monomial (Finsupp.single 0 2) 3 + monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 6 +
          monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 3 := by
      have hring :
          (1 : MvPolynomial (Fin 2) ℚ) + X 1 + ((1 + X 1) * X 0 + (X 0 + X 1 + X 0 * X 1)) +
                (1 + X 1 +
                  (1 + X 1 + (1 + X 1) +
                    ((1 + X 1) * ((1 + X 0) * X 0) +
                      (X 0 + X 1 + X 0 * X 1) * (X 0 + (1 + X 0))))) +
              (X 0 + X 1 + X 0 * X 1) *
                (1 + X 0 + (1 + (1 + X 0) * X 0) +
                  (1 + X 0 + (X 0 + (1 + X 0) + (1 + X 0) * ((1 + X 0) * X 0)))) -
            (1 + (X 0 + X 1 + X 0 * X 1) + (X 1 + (X 0 + X 1 + X 0 * X 1) * X 0) +
                (X 0 + X 1 + X 0 * X 1 +
                  ((1 + X 1) * X 0 + (X 0 + X 1 + X 0 * X 1) +
                    (X 0 + X 1 + X 0 * X 1) * ((1 + X 0) * X 0)))) *
              (1 + X 0) =
          3 + 3 * X 0 + 6 * X 1 + 3 * X 0 ^ 2 + 6 * X 0 * X 1 + 3 * X 0 ^ 2 * X 1 := by
        ring
      rw [hring]
      have h3 : (3 : MvPolynomial (Fin 2) ℚ) = monomial 0 3 := rfl
      have h6 : (6 : MvPolynomial (Fin 2) ℚ) = monomial 0 6 := rfl
      have hx0 :
          (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 0 1) 1 := rfl
      have hx1 :
          (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 1 1) 1 := rfl
      rw [h3, h6, hx0, hx1]
      simp only [sq, monomial_mul_monomial, mul_one, zero_add, ← Finsupp.single_add]
    rw [hpoly, unitSquareIntegral_add, unitSquareIntegral_add, unitSquareIntegral_add,
      unitSquareIntegral_add, unitSquareIntegral_add,
      unitSquareIntegral_monomial, unitSquareIntegral_monomial, unitSquareIntegral_monomial,
      unitSquareIntegral_monomial, unitSquareIntegral_monomial, unitSquareIntegral_monomial]
    simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num

/-- Truncated 2D Euler–Lagrange variational sum up to orders `(M, K)`. -/
@[expose] noncomputable def eulerLagrange2DSum (M K : ℕ) (g : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    MvPolynomial (Unit × ℕ × ℕ) ℚ :=
  ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1),
    (-1 : ℤ) ^ (p + q) •
      ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
        ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (pderiv ((), p, q) g)))

/-- Two-dimensional Euler–Lagrange variational derivative operator
`E_u(g) = ∑_{p, q} (-∂_x)^p (-∂_y)^q (∂g / ∂u_{x^p y^q})` on the 2D `(x, y)`-jet polynomial ring
`MvPolynomial (Unit × ℕ × ℕ) ℚ` (where the second index counts `x`-derivatives and the third
counts `y`-derivatives). -/
@[expose] noncomputable def eulerLagrange2D (g : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    MvPolynomial (Unit × ℕ × ℕ) ℚ :=
  eulerLagrange2DSum (g.vars.sup fun v ↦ v.2.1) (g.vars.sup fun v ↦ v.2.2) g

private theorem iterate_bijetTotalDerivX_zero (p : ℕ) :
    (bijetTotalDerivX (R := ℚ) (κ := Unit))^[p] 0 = 0 := by
  induction p with
  | zero => simp only [Function.iterate_zero_apply]
  | succ p ih => simp only [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_bijetTotalDerivT_zero (q : ℕ) :
    (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] 0 = 0 := by
  induction q with
  | zero => simp only [Function.iterate_zero_apply]
  | succ q ih => simp only [Function.iterate_succ_apply', ih, map_zero]

private theorem eulerLagrange2DSum_eq_of_le {M K : ℕ} {g : MvPolynomial (Unit × ℕ × ℕ) ℚ}
    (hM : (g.vars.sup fun v ↦ v.2.1) ≤ M) (hK : (g.vars.sup fun v ↦ v.2.2) ≤ K) :
    eulerLagrange2DSum M K g = eulerLagrange2D g := by
  unfold eulerLagrange2D eulerLagrange2DSum
  have h1 :
      (∑ p ∈ Finset.range ((g.vars.sup fun v ↦ v.2.1) + 1),
        ∑ q ∈ Finset.range (K + 1),
          (-1 : ℤ) ^ (p + q) •
            ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
              ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (pderiv ((), p, q) g)))) =
      ∑ p ∈ Finset.range (M + 1),
        ∑ q ∈ Finset.range (K + 1),
          (-1 : ℤ) ^ (p + q) •
            ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
              ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (pderiv ((), p, q) g))) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun p _ hp ↦ ?_
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hnot : ((), p, q) ∉ g.vars := by
      intro hmem
      have hle : p ≤ g.vars.sup fun v ↦ v.2.1 := Finset.le_sup (f := fun v ↦ v.2.1) hmem
      exact hp (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [pderiv_eq_zero_of_notMem_vars hnot, iterate_bijetTotalDerivT_zero,
      iterate_bijetTotalDerivX_zero, smul_zero]
  rw [← h1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK)) fun q _ hq ↦ ?_
  have hnot : ((), p, q) ∉ g.vars := by
    intro hmem
    have hle : q ≤ g.vars.sup fun v ↦ v.2.2 := Finset.le_sup (f := fun v ↦ v.2.2) hmem
    exact hq (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  rw [pderiv_eq_zero_of_notMem_vars hnot, iterate_bijetTotalDerivT_zero,
    iterate_bijetTotalDerivX_zero, smul_zero]

private theorem pderiv_bijetTotalDerivX (p q : ℕ) (P : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    pderiv ((), p, q) (bijetTotalDerivX P) =
      bijetTotalDerivX (pderiv ((), p, q) P) +
        match p with
        | 0 => 0
        | m + 1 => pderiv ((), m, q) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    cases p <;> simp
  | add a b ha hb =>
    cases p <;> simp only [map_add, ha, hb] <;> ring
  | mul_X a v ha =>
    rcases v with ⟨i, a1, a2⟩
    cases i
    simp only [Derivation.leibniz, smul_eq_mul, bijetTotalDerivX_X, map_add, ha]
    cases p with
    | zero =>
      have h1 : ((), a1 + 1, a2) ≠ ((), 0, q) := by simp
      by_cases h0 : ((), a1, a2) = ((), 0, q)
      · rcases Prod.mk.inj h0 with ⟨_, h0'⟩
        rcases Prod.mk.inj h0' with ⟨rfl, rfl⟩
        have h1' : ((), 1, a2) ≠ ((), 0, a2) := by simp
        simp only [pderiv_X_self, pderiv_X_of_ne h1', Derivation.map_one_eq_zero,
          mul_zero, mul_one, add_zero]
        ring
      · simp only [pderiv_X_of_ne h1, pderiv_X_of_ne h0, map_zero, mul_zero, add_zero, zero_add]
        ring
    | succ m =>
      by_cases h1 : ((), a1 + 1, a2) = ((), m + 1, q)
      · rcases Prod.mk.inj h1 with ⟨_, h1'⟩
        rcases Prod.mk.inj h1' with ⟨ha1, rfl⟩
        rcases Nat.succ.inj ha1 with rfl
        have hne1 : ((), a1, a2) ≠ ((), a1 + 1, a2) := by simp
        simp only [pderiv_X_self, pderiv_X_of_ne hne1, map_zero, mul_zero, mul_one, add_zero]
        ring
      · by_cases h2 : ((), a1, a2) = ((), m + 1, q)
        · rcases Prod.mk.inj h2 with ⟨_, h2'⟩
          rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          have hne2 : ((), m + 1, a2) ≠ ((), m, a2) := by simp
          dsimp only
          rw [pderiv_X_self, pderiv_X_of_ne h1, pderiv_X_of_ne hne2, Derivation.map_one_eq_zero]
          ring
        · by_cases h3 : ((), a1, a2) = ((), m, q)
          · rcases Prod.mk.inj h3 with ⟨_, h3'⟩
            rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
            exact (h1 rfl).elim
          · simp only [pderiv_X_of_ne h1, pderiv_X_of_ne h2, pderiv_X_of_ne h3,
              map_zero, mul_zero, add_zero, zero_add]
            ring

private theorem pderiv_bijetTotalDerivT (p q : ℕ) (Q : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    pderiv ((), p, q) (bijetTotalDerivT Q) =
      bijetTotalDerivT (pderiv ((), p, q) Q) +
        match q with
        | 0 => 0
        | n + 1 => pderiv ((), p, n) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    cases q <;> simp
  | add a b ha hb =>
    cases q <;> simp only [map_add, ha, hb] <;> ring
  | mul_X a v ha =>
    rcases v with ⟨i, a1, a2⟩
    cases i
    simp only [Derivation.leibniz, smul_eq_mul, bijetTotalDerivT_X, map_add, ha]
    cases q with
    | zero =>
      have h1 : ((), a1, a2 + 1) ≠ ((), p, 0) := by simp
      by_cases h0 : ((), a1, a2) = ((), p, 0)
      · rcases Prod.mk.inj h0 with ⟨_, h0'⟩
        rcases Prod.mk.inj h0' with ⟨rfl, rfl⟩
        have h1' : ((), a1, 1) ≠ ((), a1, 0) := by simp
        simp only [pderiv_X_self, pderiv_X_of_ne h1', Derivation.map_one_eq_zero,
          mul_zero, mul_one, add_zero]
        ring
      · simp only [pderiv_X_of_ne h1, pderiv_X_of_ne h0, map_zero, mul_zero, add_zero, zero_add]
        ring
    | succ n =>
      by_cases h1 : ((), a1, a2 + 1) = ((), p, n + 1)
      · rcases Prod.mk.inj h1 with ⟨_, h1'⟩
        rcases Prod.mk.inj h1' with ⟨rfl, ha2⟩
        rcases Nat.succ.inj ha2 with rfl
        have hne1 : ((), a1, a2) ≠ ((), a1, a2 + 1) := by simp
        simp only [pderiv_X_self, pderiv_X_of_ne hne1, map_zero, mul_zero, mul_one, add_zero]
        ring
      · by_cases h2 : ((), a1, a2) = ((), p, n + 1)
        · rcases Prod.mk.inj h2 with ⟨_, h2'⟩
          rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
          have hne2 : ((), a1, n + 1) ≠ ((), a1, n) := by simp
          dsimp only
          rw [pderiv_X_self, pderiv_X_of_ne h1, pderiv_X_of_ne hne2, Derivation.map_one_eq_zero]
          ring
        · by_cases h3 : ((), a1, a2) = ((), p, n)
          · rcases Prod.mk.inj h3 with ⟨_, h3'⟩
            rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
            exact (h1 rfl).elim
          · simp only [pderiv_X_of_ne h1, pderiv_X_of_ne h2, pderiv_X_of_ne h3,
              map_zero, mul_zero, add_zero, zero_add]
            ring

private theorem iterate_bijetTotalDerivX_T_comm (p q : ℕ) (g : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    (bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
        ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] g) =
      (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q]
        ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p] g) := by
  induction p generalizing g with
  | zero => simp only [Function.iterate_zero_apply]
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    clear ih
    induction q generalizing g with
    | zero =>
      simp only [Function.iterate_zero_apply]
      rw [← Function.iterate_succ_apply' (bijetTotalDerivX (R := ℚ) (κ := Unit)),
        Function.iterate_succ_apply]
    | succ q ihq =>
      have hXT : ∀ h : MvPolynomial (Unit × ℕ × ℕ) ℚ,
          bijetTotalDerivX (bijetTotalDerivT h) = bijetTotalDerivT (bijetTotalDerivX h) := by
        intro h
        have hc := Derivation.congr_fun
          (lie_bijetTotalDerivX_bijetTotalDerivT (R := ℚ) (κ := Unit)) h
        rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at hc
        exact hc
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hXT, ← ihq]

private theorem iterate_bijetTotalDerivX_add (p : ℕ) (a b : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    (bijetTotalDerivX (R := ℚ) (κ := Unit))^[p] (a + b) =
      (bijetTotalDerivX (R := ℚ) (κ := Unit))^[p] a +
        (bijetTotalDerivX (R := ℚ) (κ := Unit))^[p] b := by
  induction p generalizing a b with
  | zero => simp only [Function.iterate_zero_apply]
  | succ p ih => simp only [Function.iterate_succ_apply', map_add, ih]

private theorem iterate_bijetTotalDerivT_add (q : ℕ) (a b : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (a + b) =
      (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] a +
        (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] b := by
  induction q generalizing a b with
  | zero => simp only [Function.iterate_zero_apply]
  | succ q ih => simp only [Function.iterate_succ_apply', map_add, ih]

/-- Additivity of the 2D Euler–Lagrange variational derivative `eulerLagrange2D`. -/
theorem eulerLagrange2D_add (g h : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    eulerLagrange2D (g + h) = eulerLagrange2D g + eulerLagrange2D h := by
  let M := max (g.vars.sup fun v ↦ v.2.1)
    (max (h.vars.sup fun v ↦ v.2.1) ((g + h).vars.sup fun v ↦ v.2.1))
  let K := max (g.vars.sup fun v ↦ v.2.2)
    (max (h.vars.sup fun v ↦ v.2.2) ((g + h).vars.sup fun v ↦ v.2.2))
  rw [← eulerLagrange2DSum_eq_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) (M := M) (K := K),
    ← eulerLagrange2DSum_eq_of_le (le_max_left _ _) (le_max_left _ _) (M := M) (K := K),
    ← eulerLagrange2DSum_eq_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)) (M := M) (K := K)]
  unfold eulerLagrange2DSum
  simp only [map_add, iterate_bijetTotalDerivT_add, iterate_bijetTotalDerivX_add, smul_add,
    Finset.sum_add_distrib]

/-- Vanishing of `eulerLagrange2D` on any total `∂_x`-derivative `bijetTotalDerivX P`. -/
theorem eulerLagrange2D_derivX_eq_zero (P : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    eulerLagrange2D (bijetTotalDerivX P) = 0 := by
  let M := (P.vars.sup fun v ↦ v.2.1) + ((bijetTotalDerivX P).vars.sup fun v ↦ v.2.1) + 1
  let K := (bijetTotalDerivX P).vars.sup fun v ↦ v.2.2
  rw [← eulerLagrange2DSum_eq_of_le (by omega) le_rfl (M := M) (K := K)]
  unfold eulerLagrange2DSum
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  let f : ℕ → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun p ↦
    (-1 : ℤ) ^ (p + q) •
      ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p + 1]
        ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (pderiv ((), p, q) P)))
  have hterm (p : ℕ) :
      (-1 : ℤ) ^ (p + 1 + q) •
          ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p + 1]
            ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q]
              (pderiv ((), p + 1, q) (bijetTotalDerivX P)))) =
        f (p + 1) - f p := by
    rw [pderiv_bijetTotalDerivX]
    dsimp only
    rw [iterate_bijetTotalDerivT_add, iterate_bijetTotalDerivX_add, smul_add]
    have hcomm :
        (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q]
            (bijetTotalDerivX (pderiv ((), p + 1, q) P)) =
          bijetTotalDerivX ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q]
            (pderiv ((), p + 1, q) P)) := by
      have h1 := iterate_bijetTotalDerivX_T_comm 1 q (pderiv ((), p + 1, q) P)
      simpa only [Function.iterate_one] using h1.symm
    rw [hcomm, ← Function.iterate_succ_apply bijetTotalDerivX]
    change f (p + 1) + (-1 : ℤ) ^ (p + 1 + q) •
        ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p + 1]
          ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (pderiv ((), p, q) P))) = f (p + 1) - f p
    have hexp : (-1 : ℤ) ^ (p + 1 + q) = -((-1 : ℤ) ^ (p + q)) := by
      rw [add_right_comm, pow_succ]
      ring
    rw [hexp, neg_zsmul, ← sub_eq_add_neg]
  have hzero :
      (-1 : ℤ) ^ (0 + q) •
          ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[0]
            ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q]
              (pderiv ((), 0, q) (bijetTotalDerivX P)))) =
        f 0 := by
    rw [pderiv_bijetTotalDerivX]
    dsimp only
    rw [add_zero]
    have hcomm :
        (bijetTotalDerivT (R := ℚ) (κ := Unit))^[q] (bijetTotalDerivX (pderiv ((), 0, q) P)) =
          bijetTotalDerivX ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q]
            (pderiv ((), 0, q) P)) := by
      have h1 := iterate_bijetTotalDerivX_T_comm 1 q (pderiv ((), 0, q) P)
      simpa only [Function.iterate_one] using h1.symm
    rw [Function.iterate_zero_apply, hcomm, ← Function.iterate_one (bijetTotalDerivX (R := ℚ))]
  rw [Finset.sum_range_succ', hzero]
  simp_rw [hterm]
  rw [Finset.sum_range_sub f M, sub_add_cancel]
  have hnot : ((), M, q) ∉ P.vars := by
    intro hmem
    have hle : M ≤ P.vars.sup fun v ↦ v.2.1 := Finset.le_sup (f := fun v ↦ v.2.1) hmem
    omega
  simp [f, pderiv_eq_zero_of_notMem_vars hnot]

/-- Vanishing of `eulerLagrange2D` on any total `∂_y`-derivative `bijetTotalDerivT Q`. -/
theorem eulerLagrange2D_derivY_eq_zero (Q : MvPolynomial (Unit × ℕ × ℕ) ℚ) :
    eulerLagrange2D (bijetTotalDerivT Q) = 0 := by
  let M := (bijetTotalDerivT Q).vars.sup fun v ↦ v.2.1
  let K := (Q.vars.sup fun v ↦ v.2.2) + ((bijetTotalDerivT Q).vars.sup fun v ↦ v.2.2) + 1
  rw [← eulerLagrange2DSum_eq_of_le le_rfl (by omega) (M := M) (K := K)]
  unfold eulerLagrange2DSum
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  let f : ℕ → MvPolynomial (Unit × ℕ × ℕ) ℚ := fun q ↦
    (-1 : ℤ) ^ (p + q) •
      ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
        ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q + 1] (pderiv ((), p, q) Q)))
  have hterm (q : ℕ) :
      (-1 : ℤ) ^ (p + (q + 1)) •
          ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
            ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q + 1]
              (pderiv ((), p, q + 1) (bijetTotalDerivT Q)))) =
        f (q + 1) - f q := by
    rw [pderiv_bijetTotalDerivT]
    dsimp only
    rw [iterate_bijetTotalDerivT_add, iterate_bijetTotalDerivX_add, smul_add,
      ← Function.iterate_succ_apply bijetTotalDerivT]
    change f (q + 1) + (-1 : ℤ) ^ (p + (q + 1)) •
        ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
          ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[q + 1] (pderiv ((), p, q) Q))) =
      f (q + 1) - f q
    have hexp : (-1 : ℤ) ^ (p + (q + 1)) = -((-1 : ℤ) ^ (p + q)) := by
      rw [← add_assoc, pow_succ]
      ring
    rw [hexp, neg_zsmul, ← sub_eq_add_neg]
  have hzero :
      (-1 : ℤ) ^ (p + 0) •
          ((bijetTotalDerivX (R := ℚ) (κ := Unit))^[p]
            ((bijetTotalDerivT (R := ℚ) (κ := Unit))^[0]
              (pderiv ((), p, 0) (bijetTotalDerivT Q)))) =
        f 0 := by
    rw [pderiv_bijetTotalDerivT]
    dsimp only [f]
    simp only [add_zero, zero_add, Function.iterate_zero_apply, Function.iterate_one]
  rw [Finset.sum_range_succ', hzero]
  simp_rw [hterm]
  rw [Finset.sum_range_sub f K, sub_add_cancel]
  have hnot : ((), p, K) ∉ Q.vars := by
    intro hmem
    have hle : K ≤ Q.vars.sup fun v ↦ v.2.2 := Finset.le_sup (f := fun v ↦ v.2.2) hmem
    omega
  simp [f, pderiv_eq_zero_of_notMem_vars hnot]

private theorem vars_add_subset_union {σ S : Type*} [CommSemiring S] [DecidableEq σ]
    (p q : MvPolynomial σ S) : (p + q).vars ⊆ p.vars ∪ q.vars := by
  intro v hv
  rw [mem_vars_iff_mem_support] at hv
  rcases hv with ⟨m, hm, hvm⟩
  rw [Finset.mem_union, mem_vars_iff_mem_support, mem_vars_iff_mem_support]
  rcases Finset.mem_union.mp (support_add hm) with hmp | hmq
  · exact Or.inl ⟨m, hmp, hvm⟩
  · exact Or.inr ⟨m, hmq, hvm⟩

/-- **Unconditional 2D jet-ring failure of conservation in the deformed `t`-evolution (Section
5)**: for the `(1+1)`-dimensional PDE `u_t = ∂_x(u_x^2) = 2 u_x u_{xx}` with
conserved density `ρ(u) = u` and flux `J = u_x^2` (`∂_t ρ = ∂_x J`), the deformed evolution
`∂_x J̄ + ρ(u) ∂_y J̄ - J̄ ∂_y(ρ(u))` in the 2D `(x, y)`-jet polynomial ring
`MvPolynomial (Unit × ℕ × ℕ) ℚ` has non-vanishing Euler–Lagrange variational derivative
`eulerLagrange2D`, and therefore cannot be written as `∂_x J̃ + ∂_y f` for *any* 2D differential
polynomials `J̃, f : MvPolynomial (Unit × ℕ × ℕ) ℚ` (without imposing boundary conditions). -/
theorem exists_dt_density_not_jet_total_divergence :
    let F : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ 2 * X ((), 1) * X ((), 2)
    let ρ : MvPolynomial Unit ℚ := X ()
    let J : MvPolynomial (Unit × ℕ) ℚ := X ((), 1) ^ 2
    let u2 : MvPolynomial (Unit × ℕ × ℕ) ℚ := X ((), 0, 0)
    let L2 : Derivation ℚ (MvPolynomial (Unit × ℕ × ℕ) ℚ) (MvPolynomial (Unit × ℕ × ℕ) ℚ) :=
      bijetTotalDerivX + u2 • bijetTotalDerivT
    let Jbar : MvPolynomial (Unit × ℕ × ℕ) ℚ := (L2 u2) ^ 2
    IsJetConservationLaw F ρ J ∧
      ∀ (Jtilde f : MvPolynomial (Unit × ℕ × ℕ) ℚ),
        bijetTotalDerivX Jbar + u2 * bijetTotalDerivT Jbar - Jbar * bijetTotalDerivT u2 ≠
          bijetTotalDerivX Jtilde + bijetTotalDerivT f := by
  intro F ρ J u2 L2 Jbar
  refine ⟨?_, fun Jtilde f heq ↦ ?_⟩
  · simp [isJetConservationLaw_iff, F, ρ, J, sq, Derivation.leibniz, smul_eq_mul]
    ring
  · have hel_rhs : eulerLagrange2D (bijetTotalDerivX Jtilde + bijetTotalDerivT f) = 0 := by
      rw [eulerLagrange2D_add, eulerLagrange2D_derivX_eq_zero, eulerLagrange2D_derivY_eq_zero,
        add_zero]
    have hsplit :
        bijetTotalDerivX Jbar + u2 * bijetTotalDerivT Jbar - Jbar * bijetTotalDerivT u2 =
          (bijetTotalDerivX Jbar + bijetTotalDerivT (u2 * Jbar)) +
            (-(2 : ℤ) • (Jbar * bijetTotalDerivT u2)) := by
      rw [Derivation.leibniz, smul_eq_mul, neg_zsmul, two_zsmul]
      ring
    have hel_lhs := congrArg eulerLagrange2D heq
    rw [hel_rhs, hsplit, eulerLagrange2D_add, eulerLagrange2D_add,
      eulerLagrange2D_derivX_eq_zero, eulerLagrange2D_derivY_eq_zero, zero_add] at hel_lhs
    have hvars : (Jbar * bijetTotalDerivT u2).vars ⊆
        (X ((), 0, 0) : MvPolynomial (Unit × ℕ × ℕ) ℚ).vars ∪
          ((X ((), 1, 0) : MvPolynomial (Unit × ℕ × ℕ) ℚ).vars ∪
            (X ((), 0, 1) : MvPolynomial (Unit × ℕ × ℕ) ℚ).vars) := by
      have hJ : Jbar = (X ((), 1, 0) + X ((), 0, 0) * X ((), 0, 1)) ^ 2 := by
        simp [Jbar, L2, u2]
      rw [hJ, show bijetTotalDerivT u2 = X ((), 0, 1) by simp [u2], sq]
      refine Finset.Subset.trans (vars_mul _ _) (Finset.union_subset ?_ (by simp))
      refine Finset.Subset.trans (vars_mul _ _) (Finset.union_subset ?_ ?_) <;>
      · refine Finset.Subset.trans (vars_add_subset_union _ _) (Finset.union_subset (by simp) ?_)
        exact Finset.Subset.trans (vars_mul _ _) (Finset.union_subset (by simp) (by simp))
    have hsup1 : ((Jbar * bijetTotalDerivT u2).vars.sup fun v ↦ v.2.1) ≤ 1 := by
      refine Finset.sup_le fun v hv ↦ ?_
      have hv' := hvars hv
      simp only [Finset.mem_union, vars_X, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl <;> decide
    have hsup2 : ((Jbar * bijetTotalDerivT u2).vars.sup fun v ↦ v.2.2) ≤ 1 := by
      refine Finset.sup_le fun v hv ↦ ?_
      have hv' := hvars hv
      simp only [Finset.mem_union, vars_X, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl <;> decide
    have hneg :
        -(2 : ℤ) • (Jbar * bijetTotalDerivT u2) =
          C ((-2 : ℤ) : ℚ) * (Jbar * bijetTotalDerivT u2) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
    have hvars_neg : (-(2 : ℤ) • (Jbar * bijetTotalDerivT u2)).vars ⊆
        (Jbar * bijetTotalDerivT u2).vars := by
      rw [hneg]
      exact Finset.Subset.trans (vars_mul _ _) (by simp)
    have hsup1' : ((-(2 : ℤ) • (Jbar * bijetTotalDerivT u2)).vars.sup fun v ↦ v.2.1) ≤ 1 := by
      refine Finset.sup_le fun v hv ↦ ?_
      exact le_trans (Finset.le_sup (f := fun v ↦ v.2.1) (hvars_neg hv)) hsup1
    have hsup2' : ((-(2 : ℤ) • (Jbar * bijetTotalDerivT u2)).vars.sup fun v ↦ v.2.2) ≤ 1 := by
      refine Finset.sup_le fun v hv ↦ ?_
      exact le_trans (Finset.le_sup (f := fun v ↦ v.2.2) (hvars_neg hv)) hsup2
    rw [← eulerLagrange2DSum_eq_of_le hsup1' hsup2'] at hel_lhs
    let val : Unit × ℕ × ℕ → ℚ
      | ((), 1, 0) => 1
      | ((), 0, 1) => 1
      | _ => 0
    have hev := congrArg (MvPolynomial.eval val) hel_lhs
    revert hev
    unfold eulerLagrange2DSum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Function.iterate_zero_apply, Function.iterate_one, Jbar, L2, u2]
    simp only [bijetTotalDerivX_X, bijetTotalDerivT_X, add_apply, smul_apply, smul_eq_mul,
      neg_zsmul, two_zsmul, map_neg, map_add, pow_two,
      pderiv_X_self,
      pderiv_X_of_ne (by decide : ((), 0, 0) ≠ ((), 1, 0)),
      pderiv_X_of_ne (by decide : ((), 0, 0) ≠ ((), 0, 1)),
      pderiv_X_of_ne (by decide : ((), 0, 0) ≠ ((), 1, 1)),
      pderiv_X_of_ne (by decide : ((), 1, 0) ≠ ((), 0, 0)),
      pderiv_X_of_ne (by decide : ((), 1, 0) ≠ ((), 0, 1)),
      pderiv_X_of_ne (by decide : ((), 1, 0) ≠ ((), 1, 1)),
      pderiv_X_of_ne (by decide : ((), 0, 1) ≠ ((), 0, 0)),
      pderiv_X_of_ne (by decide : ((), 0, 1) ≠ ((), 1, 0)),
      pderiv_X_of_ne (by decide : ((), 0, 1) ≠ ((), 1, 1)),
      Derivation.leibniz, map_zero, val]
    norm_num

end ConservationFailure

end Papers.arxiv_2305_08449
