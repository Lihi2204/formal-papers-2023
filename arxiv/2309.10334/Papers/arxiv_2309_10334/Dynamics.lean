/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Mizohata, Tetsuya J. Kobayashi,
   Louis-S. Bouchard, Hideyuki Miyahara, "Information geometric bound on general chemical
   reaction networks", arXiv:2309.10334 (v1), https://arxiv.org/abs/2309.10334v1, DOI:
   https://doi.org/10.1103/PhysRevE.109.044308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10334.Defs

/-!
# Chemical Reaction Network Dynamics, Legendre Duality, and KL Dissipation

Formalization of Section II and Appendix A of Mizohata, Kobayashi, Bouchard, and Miyahara
(`arXiv:2309.10334v1`), establishing the hypergraph incidence identities, mass-action flux and
frenetic activity representations, Legendre duality between thermodynamic forces and fluxes,
detailed-balance characterization of the equilibrium manifold, the geometric form of the chemical
rate equation (CRE), nonpositivity of Kullback--Leibler (KL) divergence dissipation, and the
parameterized Bregman derivation of the KL divergence under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_10334.HypergraphCRN.incidenceMatrix_eq_sub`,
  `incidencePos_of_distinct`, `incidenceNeg_of_distinct`,
  `stoichiometricMatrix_eq_neg_gamma_mul_incidence`, `activityExponentMatrix_eq_add`:
  hypergraph incidence and stoichiometric matrix identities (Section II.A and Eq. (2.40)).
- `Papers.arxiv_2309_10334.HypergraphCRN.forwardFlux_eq_rate_mul_monomial`,
  `reverseFlux_eq_rate_mul_monomial`, `forwardFlux_pos`, `reverseFlux_pos`,
  `freneticActivity_nonneg`, `freneticActivity_pos`: mass-action flux and frenetic activity
  properties (Section II.B--C).
- `Papers.arxiv_2309_10334.HypergraphCRN.gradDissipationPotentialStar_force_eq_netFlux`,
  `creDrift_eq_stoichiometric_mul_gradDissipation`,
  `force_eq_neg_half_stoichiometric_log_add_log_rate`,
  `force_eq_neg_half_gradKlDivVec_add_ne`,
  `freneticActivity_eq_rate_geomMean_mul_rpow`: Legendre duality and mass-action force/activity
  identities (Section II.C--D).
- `Papers.arxiv_2309_10334.HypergraphCRN.mem_equilibriumSet_iff_log_sub_mem_ker`,
  `creDrift_eq_geometric_equilibrium`, `klDivVec_nonneg`, `klDivVec_eq_zero_iff`,
  `dotProduct_gradKlDivVec_creDrift_eq`, `klDiv_dissipation_nonpos`: detailed balance, geometric
  CRE, and KL Lyapunov dissipation (Section II.E).
- `Papers.arxiv_2309_10334.bregmanDiv_klPotentialAlpha_eq_klDivVec`,
  `klPotentialAlpha_zero_eq`: Bregman divergence representation of the KL divergence
  (Appendix A).

## Source correspondence

- `paper_speed-limit_CRN_000_001_main.tex` (`arXiv:2309.10334v1`):
  - Section II.A (`S = -\Gamma B`): `stoichiometricMatrix_eq_neg_gamma_mul_incidence`.
  - Section II.B:
    `incidenceMatrix_eq_sub`, `incidencePos_of_distinct`, `incidenceNeg_of_distinct`,
    `forwardFlux_eq_rate_mul_monomial`, `reverseFlux_eq_rate_mul_monomial`,
    `netFlux_eq_sub_monomial`.
  - Section II.C:
    `gradDissipationPotentialStar_force_eq_netFlux`,
    `creDrift_eq_stoichiometric_mul_gradDissipation`.
  - Section II.D (`\label{main_eq_force_CRN_001_001}`--`\label{main_eq_def_R_001_001}`):
    `force_eq_neg_half_stoichiometric_log_add_log_rate`, `force_eq_neg_half_gradKlDivVec_add_ne`,
    `freneticActivity_eq_rate_geomMean_mul_rpow`, `activityExponentMatrix_eq_add`.
  - Section II.E (`\label{main_eq_chemical_DBC_001_001}`--`\label{main_eq_CRN_001_001}`):
    `mem_equilibriumSet_iff_detailedBalance`, `mem_equilibriumSet_iff_log_sub_mem_ker`,
    `creDrift_eq_geometric_equilibrium`, `klDivVec_nonneg`, `klDivVec_eq_zero_iff`,
    `dotProduct_gradKlDivVec_creDrift_eq`, `klDiv_dissipation_nonpos`.
  - Appendix A:
    `bregmanDiv_klPotentialAlpha_eq_klDivVec`, `klPotentialAlpha_zero_eq`.

## Formalization Notes

None in Section II or Appendix A.
-/

public section

namespace Papers.arxiv_2309_10334

open Matrix ODE Optimization Real

namespace HypergraphCRN

variable {N_X N_v N_e : ℕ} (C : HypergraphCRN N_X N_v N_e)

/-! ## Section II.A--B: Incidence and Stoichiometric Identities -/

/-- Decomposition `B = B^+ - B^-` of the hypergraph incidence matrix into its positive and
negative parts. -/
theorem incidenceMatrix_eq_sub :
    C.incidenceMatrix = C.incidencePos - C.incidenceNeg := by
  ext i e
  simp only [incidencePos_apply, incidenceNeg_apply, Matrix.sub_apply]
  linarith [max_add_min (C.incidenceMatrix i e) 0]

/-- When edge `e` has distinct head and tail complexes, `B^+_{i,e} = 1` iff `i = v_e^+` and `0`
otherwise. -/
theorem incidencePos_of_distinct (h : C.HasDistinctEndpoints) (i : Fin N_v) (e : Fin N_e) :
    C.incidencePos i e = if i = C.head e then 1 else 0 := by
  simp only [incidencePos_apply, incidenceMatrix_apply]
  by_cases hhead : i = C.head e
  · simp [hhead, h e]
  · by_cases htail : i = C.tail e
    · simp [htail, (h e).symm]
    · simp [hhead, htail]

/-- When edge `e` has distinct head and tail complexes, `B^-_{i,e} = 1` iff `i = v_e^-` and `0`
otherwise. -/
theorem incidenceNeg_of_distinct (h : C.HasDistinctEndpoints) (i : Fin N_v) (e : Fin N_e) :
    C.incidenceNeg i e = if i = C.tail e then 1 else 0 := by
  simp only [incidenceNeg_apply, incidenceMatrix_apply]
  by_cases htail : i = C.tail e
  · simp [htail, (h e).symm]
  · by_cases hhead : i = C.head e
    · simp [hhead, h e]
    · simp [hhead, htail]

/-- Factorization `S = -\Gamma B` of the stoichiometric matrix through the complex matrix
`\Gamma` and hypergraph incidence matrix `B`. -/
theorem stoichiometricMatrix_eq_neg_gamma_mul_incidence :
    C.stoichiometricMatrix = -(C.forwardNetwork.complexMatrixRing ℝ * C.incidenceMatrix) := by
  ext j e
  simp only [stoichiometricMatrix_apply, Matrix.neg_apply, Matrix.mul_apply,
    ODE.MassActionNetwork.complexMatrixRing_apply, forwardNetwork_def, incidenceMatrix_apply,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, neg_sub]

/-- Explicit entrywise formula `R_{j,e} = \gamma_{j,v_e^+} + \gamma_{j,v_e^-}` for the activity
exponent matrix `R = \Gamma(B^+ + B^-)` when all edges have distinct endpoints. -/
theorem activityExponentMatrix_eq_add (h : C.HasDistinctEndpoints) (j : Fin N_X) (e : Fin N_e) :
    C.activityExponentMatrix j e =
      (C.gamma j (C.head e) : ℝ) + (C.gamma j (C.tail e) : ℝ) := by
  simp only [activityExponentMatrix_apply, C.incidencePos_of_distinct h,
    C.incidenceNeg_of_distinct h, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## Section II.B--C: Mass-Action Fluxes, Frenetic Activity, and Legendre Duality -/

/-- Forward mass-action flux `j_e^+(x) = k_e^+ \prod_j x_j^{\gamma_{j,v_e^+}}` on a reaction edge
with distinct endpoints. -/
theorem forwardFlux_eq_rate_mul_monomial (h : C.HasDistinctEndpoints) (x : Fin N_X → ℝ)
    (e : Fin N_e) :
    C.forwardFlux x e = C.kPlus e * C.forwardNetwork.complexMonomial x (C.head e) := by
  simp only [forwardFlux_def, C.incidencePos_of_distinct h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Reverse mass-action flux `j_e^-(x) = k_e^- \prod_j x_j^{\gamma_{j,v_e^-}}` on a reaction edge
with distinct endpoints. -/
theorem reverseFlux_eq_rate_mul_monomial (h : C.HasDistinctEndpoints) (x : Fin N_X → ℝ)
    (e : Fin N_e) :
    C.reverseFlux x e = C.kMinus e * C.forwardNetwork.complexMonomial x (C.tail e) := by
  simp only [reverseFlux_def, C.incidenceNeg_of_distinct h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Net mass-action flux `j_e(x) = k_e^+ x^{\gamma_{v_e^+}} - k_e^- x^{\gamma_{v_e^-}}`
(Eq. (2.38)). -/
theorem netFlux_eq_sub_monomial (h : C.HasDistinctEndpoints) (x : Fin N_X → ℝ) (e : Fin N_e) :
    C.netFlux x e =
      C.kPlus e * C.forwardNetwork.complexMonomial x (C.head e) -
        C.kMinus e * C.forwardNetwork.complexMonomial x (C.tail e) := by
  rw [netFlux_def, C.forwardFlux_eq_rate_mul_monomial h, C.reverseFlux_eq_rate_mul_monomial h]

/-- Nonnegativity of forward mass-action fluxes for nonnegative rates and concentrations. -/
theorem forwardFlux_nonneg (hk : ∀ e, 0 ≤ C.kPlus e) {x : Fin N_X → ℝ} (hx : ∀ j, 0 ≤ x j)
    (e : Fin N_e) :
    0 ≤ C.forwardFlux x e := by
  rw [forwardFlux_def]
  refine mul_nonneg (hk e) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (le_max_right _ _) (ODE.MassActionNetwork.complexMonomial_nonneg _ hx i)

/-- Nonnegativity of reverse mass-action fluxes for nonnegative rates and concentrations. -/
theorem reverseFlux_nonneg (hk : ∀ e, 0 ≤ C.kMinus e) {x : Fin N_X → ℝ} (hx : ∀ j, 0 ≤ x j)
    (e : Fin N_e) :
    0 ≤ C.reverseFlux x e := by
  rw [reverseFlux_def]
  refine mul_nonneg (hk e) (Finset.sum_nonneg fun i _ ↦ ?_)
  have hneg : 0 ≤ C.incidenceNeg i e := by
    rw [incidenceNeg_apply]
    linarith [min_le_right (C.incidenceMatrix i e) 0]
  exact mul_nonneg hneg (ODE.MassActionNetwork.complexMonomial_nonneg _ hx i)

/-- Strict positivity of forward mass-action fluxes for positive rates and concentrations. -/
theorem forwardFlux_pos (h : C.HasDistinctEndpoints) (hk : C.HasPosRates) {x : Fin N_X → ℝ}
    (hx : ∀ j, 0 < x j) (e : Fin N_e) :
    0 < C.forwardFlux x e := by
  rw [C.forwardFlux_eq_rate_mul_monomial h]
  exact mul_pos (hk.1 e) (ODE.MassActionNetwork.complexMonomial_pos _ hx (C.head e))

/-- Strict positivity of reverse mass-action fluxes for positive rates and concentrations. -/
theorem reverseFlux_pos (h : C.HasDistinctEndpoints) (hk : C.HasPosRates) {x : Fin N_X → ℝ}
    (hx : ∀ j, 0 < x j) (e : Fin N_e) :
    0 < C.reverseFlux x e := by
  rw [C.reverseFlux_eq_rate_mul_monomial h]
  exact mul_pos (hk.2 e) (ODE.MassActionNetwork.complexMonomial_pos _ hx (C.tail e))

/-- Nonnegativity of the frenetic activity `\omega_e(x) = 2\sqrt{j_e^+(x) j_e^-(x)} \ge 0`. -/
theorem freneticActivity_nonneg (x : Fin N_X → ℝ) (e : Fin N_e) :
    0 ≤ C.freneticActivity x e := by
  rw [freneticActivity_def]
  exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)

/-- Strict positivity of the frenetic activity `\omega_e(x) > 0` for positive rates and
concentrations. -/
theorem freneticActivity_pos (h : C.HasDistinctEndpoints) (hk : C.HasPosRates) {x : Fin N_X → ℝ}
    (hx : ∀ j, 0 < x j) (e : Fin N_e) :
    0 < C.freneticActivity x e := by
  rw [freneticActivity_def]
  exact mul_pos zero_lt_two
    (Real.sqrt_pos.mpr (mul_pos (C.forwardFlux_pos h hk hx e) (C.reverseFlux_pos h hk hx e)))

/-- Legendre duality identity `(\partial_f \Psi^*_{\omega(x)}(f(x)))_e = \omega_e(x) \sinh(f_e(x)) =
j_e(x)` (Eq. (2.28)). -/
theorem gradDissipationPotentialStar_force_eq_netFlux {x : Fin N_X → ℝ} {e : Fin N_e}
    (hplus : 0 < C.forwardFlux x e) (hminus : 0 < C.reverseFlux x e) :
    gradDissipationPotentialStar (C.freneticActivity x) (C.force x) e = C.netFlux x e := by
  set a := C.forwardFlux x e
  set b := C.reverseFlux x e
  have hdiv : 0 < a / b := div_pos hplus hminus
  have hsqrt_ab : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr hdiv
  have hhalf : (1 / 2 : ℝ) * Real.log (a / b) = Real.log (Real.sqrt (a / b)) := by
    rw [Real.log_sqrt hdiv.le]
    ring
  have hexp : Real.exp (C.force x e) = Real.sqrt (a / b) := by
    rw [force_def]
    change Real.exp ((1 / 2 : ℝ) * Real.log (a / b)) = Real.sqrt (a / b)
    rw [hhalf, Real.exp_log hsqrt_ab]
  have hexp_neg : Real.exp (-C.force x e) = (Real.sqrt (a / b))⁻¹ := by
    rw [Real.exp_neg, hexp]
  have hprod1 : Real.sqrt (a * b) * Real.sqrt (a / b) = a := by
    rw [← Real.sqrt_mul (mul_pos hplus hminus).le]
    have hmul : a * b * (a / b) = a ^ 2 := by
      field_simp [hminus.ne']
    rw [hmul, Real.sqrt_sq hplus.le]
  have hprod2 : Real.sqrt (a * b) * (Real.sqrt (a / b))⁻¹ = b := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (mul_pos hplus hminus).le]
    have hmul : a * b * (a / b)⁻¹ = b ^ 2 := by
      field_simp [hplus.ne', hminus.ne']
    rw [hmul, Real.sqrt_sq hminus.le]
  rw [gradDissipationPotentialStar_def, freneticActivity_def, netFlux_def, Real.sinh_eq, hexp,
    hexp_neg]
  change 2 * Real.sqrt (a * b) * ((Real.sqrt (a / b) - (Real.sqrt (a / b))⁻¹) / 2) = a - b
  calc
    2 * Real.sqrt (a * b) * ((Real.sqrt (a / b) - (Real.sqrt (a / b))⁻¹) / 2)
        = Real.sqrt (a * b) * Real.sqrt (a / b) - Real.sqrt (a * b) * (Real.sqrt (a / b))⁻¹ := by
          ring
    _ = a - b := by rw [hprod1, hprod2]

/-- Variational gradient form `S \partial_f \Psi^*_{\omega(x)}(f(x))` of the CRE drift
(Eq. (2.30)). -/
theorem creDrift_eq_stoichiometric_mul_gradDissipation (h : C.HasDistinctEndpoints)
    (hk : C.HasPosRates) {x : Fin N_X → ℝ} (hx : ∀ j, 0 < x j) :
    C.creDrift x =
      C.stoichiometricMatrix *ᵥ
        gradDissipationPotentialStar (C.freneticActivity x) (C.force x) := by
  rw [creDrift_def]
  congr 1
  ext e
  exact (C.gradDissipationPotentialStar_force_eq_netFlux (C.forwardFlux_pos h hk hx e)
    (C.reverseFlux_pos h hk hx e)).symm

/-! ## Section II.D: Mass-Action Force and Frenetic Activity Formulas -/

private theorem log_complexMonomial {x : Fin N_X → ℝ} (hx : ∀ j, 0 < x j) (i : Fin N_v) :
    Real.log (C.forwardNetwork.complexMonomial x i) =
      ∑ j : Fin N_X, (C.gamma j i : ℝ) * Real.log (x j) := by
  rw [ODE.MassActionNetwork.complexMonomial_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [forwardNetwork_def, Real.log_pow]
  · intro j _
    exact (pow_pos (hx j) _).ne'

/-- Mass-action thermodynamic force `f_e(x) = -\frac{1}{2}((S^\intercal \ln x)_e -
\ln(k_e^+/k_e^-))` (Eq. (2.31)). -/
theorem force_eq_neg_half_stoichiometric_log_add_log_rate (h : C.HasDistinctEndpoints)
    (hk : C.HasPosRates) {x : Fin N_X → ℝ} (hx : ∀ j, 0 < x j) (e : Fin N_e) :
    C.force x e =
      -(1 / 2 : ℝ) *
        ((C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (x j)) e -
          Real.log (C.kPlus e / C.kMinus e)) := by
  have hplus := C.forwardFlux_pos h hk hx e
  have hminus := C.reverseFlux_pos h hk hx e
  have hm_head : 0 < C.forwardNetwork.complexMonomial x (C.head e) :=
    ODE.MassActionNetwork.complexMonomial_pos _ hx (C.head e)
  have hm_tail : 0 < C.forwardNetwork.complexMonomial x (C.tail e) :=
    ODE.MassActionNetwork.complexMonomial_pos _ hx (C.tail e)
  have hlog_ratio :
      Real.log (C.forwardFlux x e / C.reverseFlux x e) =
        Real.log (C.kPlus e / C.kMinus e) -
          (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (x j)) e := by
    rw [Real.log_div hplus.ne' hminus.ne', C.forwardFlux_eq_rate_mul_monomial h,
      C.reverseFlux_eq_rate_mul_monomial h, Real.log_mul (hk.1 e).ne' hm_head.ne',
      Real.log_mul (hk.2 e).ne' hm_tail.ne', C.log_complexMonomial hx (C.head e),
      C.log_complexMonomial hx (C.tail e), Real.log_div (hk.1 e).ne' (hk.2 e).ne',
      Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, stoichiometricMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [force_def, hlog_ratio]
  ring

/-- Decomposition `f_e(x) = -\frac{1}{2}(S^\intercal \nabla_x D_{\mathrm{KL}}(x \Vert \hat{x}))_e
+ f_{\mathrm{ne}, e}` separating the KL gradient flow force from the nonequilibrium affinity
(Eq. (2.37)). -/
theorem force_eq_neg_half_gradKlDivVec_add_ne (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {x : Fin N_X → ℝ} (hx : ∀ j, 0 < x j) (xHat : Fin N_X → ℝ) (e : Fin N_e) :
    C.force x e =
      -(1 / 2 : ℝ) * (C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat) e +
        (1 / 2 : ℝ) *
          (Real.log (C.kPlus e / C.kMinus e) -
            (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xHat j)) e) := by
  rw [C.force_eq_neg_half_stoichiometric_log_add_log_rate h hk hx e]
  have hlin :
      (C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat) e =
        (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (x j)) e -
          (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xHat j)) e := by
    simp only [Matrix.mulVec, dotProduct, gradKlDivVec_def, mul_sub, Finset.sum_sub_distrib]
  rw [hlin]
  ring

/-- Mass-action representation `\omega_e(x) = 2\sqrt{k_e^+ k_e^-} \prod_j x_j^{R_{j,e}/2}` of
frenetic activity (Eq. (2.39)). -/
theorem freneticActivity_eq_rate_geomMean_mul_rpow (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {x : Fin N_X → ℝ} (hx : ∀ j, 0 < x j) (e : Fin N_e) :
    C.freneticActivity x e =
      2 * Real.sqrt (C.kPlus e * C.kMinus e) *
        ∏ j : Fin N_X, (x j) ^ (C.activityExponentMatrix j e / 2) := by
  rw [freneticActivity_def, C.forwardFlux_eq_rate_mul_monomial h,
    C.reverseFlux_eq_rate_mul_monomial h]
  have hprod :
      C.forwardNetwork.complexMonomial x (C.head e) *
          C.forwardNetwork.complexMonomial x (C.tail e) =
        (∏ j : Fin N_X, (x j) ^ (C.activityExponentMatrix j e / 2)) ^ (2 : ℕ) := by
    rw [ODE.MassActionNetwork.complexMonomial_def, ODE.MassActionNetwork.complexMonomial_def,
      ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc
      (x j) ^ C.forwardNetwork.complexMatrix j (C.head e) *
          (x j) ^ C.forwardNetwork.complexMatrix j (C.tail e)
          = (x j) ^ (C.gamma j (C.head e) + C.gamma j (C.tail e)) := by
            rw [forwardNetwork_def, ← pow_add]
      _ = (x j) ^ ((C.gamma j (C.head e) : ℝ) + (C.gamma j (C.tail e) : ℝ)) := by
            rw [← Real.rpow_natCast, Nat.cast_add]
      _ = (x j) ^ (C.activityExponentMatrix j e) := by
            rw [C.activityExponentMatrix_eq_add h j e]
      _ = ((x j) ^ (C.activityExponentMatrix j e / 2)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hx j).le, Nat.cast_ofNat,
              div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  have hmul :
      C.kPlus e * C.forwardNetwork.complexMonomial x (C.head e) *
          (C.kMinus e * C.forwardNetwork.complexMonomial x (C.tail e)) =
        (C.kPlus e * C.kMinus e) *
          (∏ j : Fin N_X, (x j) ^ (C.activityExponentMatrix j e / 2)) ^ (2 : ℕ) := by
    rw [← hprod]
    ring
  have hnonneg_prod : 0 ≤ ∏ j : Fin N_X, (x j) ^ (C.activityExponentMatrix j e / 2) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j).le _
  rw [hmul, Real.sqrt_mul (mul_pos (hk.1 e) (hk.2 e)).le, Real.sqrt_sq hnonneg_prod, mul_assoc]

/-! ## Section II.E: Detailed Balance, Geometric CRE, and KL Dissipation -/

/-- Under distinct endpoints and positive rates, membership in the equilibrium set `V_{\mathrm{eq}}`
is equivalent to the detailed-balance identity `\ln(k^+/k^-) = S^\intercal \ln x` (Eq. (2.45)). -/
theorem mem_equilibriumSet_iff_detailedBalance (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    (x : Fin N_X → ℝ) :
    x ∈ C.equilibriumSet ↔ C.SatisfiesDetailedBalance x := by
  rw [mem_equilibriumSet_iff, satisfiesDetailedBalance_def]
  refine and_congr_right fun hx ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun e ↦ ?_
  have hplus := C.forwardFlux_pos h hk hx e
  have hminus := C.reverseFlux_pos h hk hx e
  have hforce :
      C.force x e =
        -(1 / 2 : ℝ) *
          ((C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (x j)) e -
            Real.log (C.kPlus e / C.kMinus e)) :=
    C.force_eq_neg_half_stoichiometric_log_add_log_rate h hk hx e
  constructor
  · intro hnet
    have heq : C.forwardFlux x e = C.reverseFlux x e :=
      sub_eq_zero.mp (by simpa [netFlux_def] using hnet)
    have hf0 : C.force x e = 0 := by
      rw [force_def, heq, div_self hminus.ne', Real.log_one, mul_zero]
    linarith
  · intro hdb
    have hf0 : C.force x e = 0 := by
      rw [hforce, hdb, sub_self, mul_zero]
    have hlog0 : Real.log (C.forwardFlux x e / C.reverseFlux x e) = 0 := by
      rw [force_def] at hf0
      linarith
    have hratio1 : C.forwardFlux x e / C.reverseFlux x e = 1 := by
      rw [← Real.exp_log (div_pos hplus hminus), hlog0, Real.exp_zero]
    simp only [netFlux_def, Pi.zero_apply, sub_eq_zero]
    exact (div_eq_one_iff_eq hminus.ne').mp hratio1

/-- Characterization `x \in V_{\mathrm{eq}} \iff S^\intercal (\ln x - \ln x_{\mathrm{eq}}) = 0`
of the equilibrium manifold relative to a detailed-balance state `x_{\mathrm{eq}}` (Eq. (2.43)). -/
theorem mem_equilibriumSet_iff_log_sub_mem_ker (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {xEq : Fin N_X → ℝ} (hdb : C.SatisfiesDetailedBalance xEq) {x : Fin N_X → ℝ}
    (hx : ∀ j, 0 < x j) :
    x ∈ C.equilibriumSet ↔
      C.stoichiometricMatrixᵀ *ᵥ (fun j ↦ Real.log (x j) - Real.log (xEq j)) = 0 := by
  rw [C.mem_equilibriumSet_iff_detailedBalance h hk, satisfiesDetailedBalance_def, funext_iff]
  have hlin : ∀ e : Fin N_e,
      (C.stoichiometricMatrixᵀ *ᵥ (fun j ↦ Real.log (x j) - Real.log (xEq j))) e =
        (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (x j)) e -
          (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xEq j)) e := by
    intro e
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  refine ⟨fun ⟨_, hdbx⟩ e ↦ ?_, fun hker ↦ ⟨hx, fun e ↦ ?_⟩⟩
  · have h1 := hdbx e
    have h2 := hdb.2 e
    rw [hlin e, Pi.zero_apply]
    linarith
  · have h1 := hker e
    have h2 := hdb.2 e
    rw [hlin e, Pi.zero_apply] at h1
    linarith

/-- Geometric formulation `\dot{x} = S \partial_f \Psi^*_{\omega(x)}(-\frac{1}{2} S^\intercal
\nabla_x D_{\mathrm{KL}}(x \Vert \hat{x}))` of a detailed-balanced CRE (Eq. (2.46)). -/
theorem creDrift_eq_geometric_equilibrium (h : C.HasDistinctEndpoints) (hk : C.HasPosRates)
    {xEq xHat x : Fin N_X → ℝ} (hdb : C.SatisfiesDetailedBalance xEq)
    (hxHat : xHat ∈ C.equilibriumSet) (hx : ∀ j, 0 < x j) :
    C.creDrift x =
      C.stoichiometricMatrix *ᵥ
        gradDissipationPotentialStar (C.freneticActivity x)
          (-(1 / 2 : ℝ) • (C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat)) := by
  have hker := (C.mem_equilibriumSet_iff_log_sub_mem_ker h hk hdb hxHat.1).mp hxHat
  have hforce : C.force x = -(1 / 2 : ℝ) • (C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat) := by
    ext e
    have he := congrFun hker e
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at he
    have hlogHat :
        (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xHat j)) e =
          Real.log (C.kPlus e / C.kMinus e) := by
      rw [hdb.2 e]
      simp only [Matrix.mulVec, dotProduct]
      linarith
    rw [C.force_eq_neg_half_gradKlDivVec_add_ne h hk hx xHat e, hlogHat]
    simp
  rw [C.creDrift_eq_stoichiometric_mul_gradDissipation h hk hx, hforce]

end HypergraphCRN

/-! ## KL Divergence Properties and Lyapunov Dissipation -/

section KLProperties

variable {n N_X N_v N_e : ℕ}

/-- Nonnegativity `0 \le D_{\mathrm{KL}}(x \Vert y)` of the unnormalized vector KL divergence for
`x \ge 0` and `y > 0`. -/
theorem klDivVec_nonneg {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    0 ≤ klDivVec x y :=
  Finset.sum_nonneg fun i _ ↦ Optimization.klDivergenceScalar_nonneg (hx i) (hy i)

/-- Strict positivity / definiteness `D_{\mathrm{KL}}(x \Vert y) = 0 \iff x = y` for `x \ge 0`
and `y > 0`. -/
theorem klDivVec_eq_zero_iff {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    klDivVec x y = 0 ↔ x = y := by
  rw [klDivVec_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Optimization.klDivergenceScalar_nonneg (hx i) (hy i)]
  simp only [Finset.mem_univ, forall_true_left,
    Optimization.klDivergenceScalar_eq_zero_iff (hx _) (hy _), eq_comm, funext_iff]

/-- Entropy-production identity `\langle \nabla_x D_{\mathrm{KL}}(x \Vert \hat{x}), S j(x) \rangle
= -2 \langle f(x), j(x) \rangle` for a detailed-balanced CRN. -/
theorem dotProduct_gradKlDivVec_creDrift_eq (C : HypergraphCRN N_X N_v N_e)
    (h : C.HasDistinctEndpoints) (hk : C.HasPosRates) {xEq xHat x : Fin N_X → ℝ}
    (hdb : C.SatisfiesDetailedBalance xEq) (hxHat : xHat ∈ C.equilibriumSet)
    (hx : ∀ j, 0 < x j) :
    dotProduct (gradKlDivVec x xHat) (C.creDrift x) =
      -2 * dotProduct (C.force x) (C.netFlux x) := by
  have hker := (C.mem_equilibriumSet_iff_log_sub_mem_ker h hk hdb hxHat.1).mp hxHat
  have hST : C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat = (-2 : ℝ) • C.force x := by
    ext e
    have he := congrFun hker e
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at he
    have hlogHat :
        (C.stoichiometricMatrixᵀ *ᵥ fun j ↦ Real.log (xHat j)) e =
          Real.log (C.kPlus e / C.kMinus e) := by
      rw [hdb.2 e]
      simp only [Matrix.mulVec, dotProduct]
      linarith
    have hf := C.force_eq_neg_half_gradKlDivVec_add_ne h hk hx xHat e
    rw [hlogHat] at hf
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  calc
    dotProduct (gradKlDivVec x xHat) (C.creDrift x)
        = dotProduct (gradKlDivVec x xHat) (C.stoichiometricMatrix *ᵥ C.netFlux x) := by
          rw [HypergraphCRN.creDrift_def]
    _ = dotProduct (gradKlDivVec x xHat ᵥ* C.stoichiometricMatrix) (C.netFlux x) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (C.stoichiometricMatrixᵀ *ᵥ gradKlDivVec x xHat) (C.netFlux x) := by
          rw [← Matrix.mulVec_transpose]
    _ = dotProduct ((-2 : ℝ) • C.force x) (C.netFlux x) := by rw [hST]
    _ = -2 * dotProduct (C.force x) (C.netFlux x) := smul_dotProduct _ _ _

/-- Nonpositivity `\langle \nabla_x D_{\mathrm{KL}}(x \Vert \hat{x}), S j(x) \rangle \le 0` of
the time derivative of the KL Lyapunov function along a detailed-balanced CRE. -/
theorem klDiv_dissipation_nonpos (C : HypergraphCRN N_X N_v N_e) (h : C.HasDistinctEndpoints)
    (hk : C.HasPosRates) {xEq xHat x : Fin N_X → ℝ} (hdb : C.SatisfiesDetailedBalance xEq)
    (hxHat : xHat ∈ C.equilibriumSet) (hx : ∀ j, 0 < x j) :
    dotProduct (gradKlDivVec x xHat) (C.creDrift x) ≤ 0 := by
  rw [dotProduct_gradKlDivVec_creDrift_eq C h hk hdb hxHat hx]
  have h_ep : 0 ≤ dotProduct (C.force x) (C.netFlux x) := by
    refine Finset.sum_nonneg fun e _ ↦ ?_
    rw [← C.gradDissipationPotentialStar_force_eq_netFlux (C.forwardFlux_pos h hk hx e)
      (C.reverseFlux_pos h hk hx e), gradDissipationPotentialStar_def]
    have hsinh : 0 ≤ C.force x e * Real.sinh (C.force x e) := by
      rcases le_or_gt 0 (C.force x e) with hf | hf
      · have hpos : 0 ≤ Real.sinh (C.force x e) := by
          rw [Real.sinh_eq]
          have h1 : 1 ≤ Real.exp (C.force x e) := Real.one_le_exp hf
          have h2 : Real.exp (-C.force x e) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hf)
          linarith
        exact mul_nonneg hf hpos
      · have hneg : Real.sinh (C.force x e) ≤ 0 := by
          rw [Real.sinh_eq]
          have h1 : Real.exp (C.force x e) ≤ 1 := Real.exp_le_one_iff.mpr hf.le
          have h2 : 1 ≤ Real.exp (-C.force x e) := Real.one_le_exp (neg_nonneg.mpr hf.le)
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos hf.le hneg
    calc
      0 ≤ C.freneticActivity x e * (C.force x e * Real.sinh (C.force x e)) :=
        mul_nonneg (C.freneticActivity_nonneg x e) hsinh
      _ = C.force x e * (C.freneticActivity x e * Real.sinh (C.force x e)) := by ring
  linarith

/-! ## Appendix A: Derivation of KL Divergence from Parameterized Bregman Potential -/

/-- Equivalence `\mathcal{D}_{\phi_{\mathrm{KL}}^{(\alpha)}}(x \Vert y) =
\mathcal{D}_{\mathrm{KL}}(x \Vert y)` of the Bregman divergence generated by
`\phi_{\mathrm{KL}}^{(\alpha)}(x) = \sum_i x_i(\ln x_i - \alpha)` with the unnormalized KL
divergence for all `\alpha \in \mathbb{R}` and `x, y > 0` (Eqs. (A.2)--(A.6)). -/
theorem bregmanDiv_klPotentialAlpha_eq_klDivVec (alpha : ℝ) {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    bregmanDiv (klPotentialAlpha alpha) (gradKlPotentialAlpha alpha y) x y = klDivVec x y := by
  rw [bregmanDiv_def, klPotentialAlpha_def, klPotentialAlpha_def, klDivVec_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradKlPotentialAlpha_def, Optimization.klDivergenceScalar_def,
    Real.log_div (hx i).ne' (hy i).ne']
  ring

/-- Specialization `\phi_{\mathrm{KL}}^{(0)}(x) = \sum_i x_i \ln x_i` at `\alpha = 0` recovering
Eq. (2.34) from Eq. (A.1). -/
theorem klPotentialAlpha_zero_eq (x : Fin n → ℝ) :
    klPotentialAlpha 0 x = ∑ i : Fin n, x i * Real.log (x i) := by
  simp [klPotentialAlpha_def]

end KLProperties

end Papers.arxiv_2309_10334
