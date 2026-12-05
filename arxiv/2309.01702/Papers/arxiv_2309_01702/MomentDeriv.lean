module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments
public import Papers.arxiv_2309_01702.SpacetimeDeriv

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio

/-!
# Moment Differential Operators on Formal Series and Analytic Polydiscs

This module formalizes Section 2.2 (Definition 2.9 and Proposition 2.10) of Remy–Suwińska
(`arXiv:2309.01702`): formal time and spatial moment differential operators `∂_{m₀;t}` and
`∂_{m;x}^q`, their compatibility with ordinary derivatives when `m(λ) = Γ(1 + λ)`, preservation
of analyticity on polydiscs under regular moment differentiation
(`AnalyticFunctionMomentDerivatives`), and compatibility with the spacetime series embedding
`ofAnalyticSpacetime`.

## Main declarations

* `momentTimeCoeff`, `mkMomentSeries`, `momentDerivT`, `mvMomentDerivMulti`: formal moment
  coefficients, formal reconstruction, time moment differentiation, and spatial moment derivatives
  (`Definition 2.9`).
* `exists_polydisc_analytic_momentDeriv_of_isMomentFunction`, `momentDerivMultiPolydisc`,
  `momentDerivPolydisc`, `spacetimeMomentDeriv`, `powerSeriesMomentDerivMulti`: analytic moment
  differential operators on `HolomorphicPolydisc ρ` and `PowerSeries (HolomorphicPolydisc ρ)`
  (`Proposition 2.10`).
* `momentDerivT_gamma_one_eq_derivative`,
  `momentDerivMultiPolydisc_gamma_one_eq_partialDerivMulti`,
  `ofAnalyticSpacetime_spacetimeMomentDeriv`: reduction to ordinary derivatives and spacetime
  embedding compatibility.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Section 2.2, Definition 2.9 (lines 257–274):
  `momentTimeCoeff`, `mkMomentSeries`, `momentDerivT`, `mvMomentDerivMulti`.
* Section 2.2, Proposition 2.10 (lines 275–308):
  `exists_polydisc_analytic_momentDeriv_of_isMomentFunction`, `momentDerivMultiPolydisc`,
  `momentDerivPolydisc`, `spacetimeMomentDeriv`, `powerSeriesMomentDerivMulti`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

section MomentDifferentiation

/-- The `m₀`-moment coefficient `u_{j,*} = m₀(j) • coeff j u` of `u ∈ 𝒪(D_ρ)[[t]]` (`L259`). -/
noncomputable def momentTimeCoeff {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) : HolomorphicPolydisc ρ :=
  ((momentSeq m₀ j : ℝ) : ℂ) • PowerSeries.coeff j u

/-- Definitional unfolding of `momentTimeCoeff`. -/
theorem momentTimeCoeff_def {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    momentTimeCoeff m₀ u j = ((momentSeq m₀ j : ℝ) : ℂ) • PowerSeries.coeff j u := by
  rw [momentTimeCoeff]

/-- Construct the formal power series `∑_{j ≥ 0} c_j t^j / m₀(j)` from `m₀`-moment
coefficients `c : ℕ → 𝒪(D_ρ)`. -/
noncomputable def mkMomentSeries {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (c : ℕ → HolomorphicPolydisc ρ) : PowerSeries (HolomorphicPolydisc ρ) :=
  PowerSeries.mk fun j ↦ (((momentSeq m₀ j)⁻¹ : ℝ) : ℂ) • c j

/-- Definitional unfolding of `mkMomentSeries`. -/
theorem mkMomentSeries_def {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (c : ℕ → HolomorphicPolydisc ρ) :
    mkMomentSeries m₀ c = PowerSeries.mk fun j ↦ (((momentSeq m₀ j)⁻¹ : ℝ) : ℂ) • c j := by
  rw [mkMomentSeries]

/-- Coefficient extraction for `mkMomentSeries`. -/
@[simp]
theorem coeff_mkMomentSeries {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (c : ℕ → HolomorphicPolydisc ρ) (j : ℕ) :
    PowerSeries.coeff j (mkMomentSeries m₀ c) = (((momentSeq m₀ j)⁻¹ : ℝ) : ℂ) • c j := by
  change PowerSeries.coeff j (PowerSeries.mk fun k ↦ (((momentSeq m₀ k)⁻¹ : ℝ) : ℂ) • c k) = _
  simp

/-- `momentTimeCoeff` recovers `c` from `mkMomentSeries m₀ c`. -/
theorem momentTimeCoeff_mkMomentSeries {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ} {m₀ : ℂ → ℂ}
    (hm₀ : IsMomentFunction s₀ m₀) (c : ℕ → HolomorphicPolydisc ρ) (j : ℕ) :
    momentTimeCoeff m₀ (mkMomentSeries m₀ c) j = c j := by
  rw [momentTimeCoeff_def, coeff_mkMomentSeries, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (hm₀.momentSeq_ne_zero j), Complex.ofReal_one, one_smul]

/-- Every series `u` is reconstructed by `mkMomentSeries m₀ (momentTimeCoeff m₀ u)`. -/
theorem mkMomentSeries_momentTimeCoeff {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ} {m₀ : ℂ → ℂ}
    (hm₀ : IsMomentFunction s₀ m₀) (u : PowerSeries (HolomorphicPolydisc ρ)) :
    mkMomentSeries m₀ (momentTimeCoeff m₀ u) = u := by
  ext j
  rw [coeff_mkMomentSeries, momentTimeCoeff_def, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (hm₀.momentSeq_ne_zero j), Complex.ofReal_one, one_smul]

/-- **Definition 2.9**: Time moment differentiation
operator `∂_{m₀;t} : 𝒪(D_ρ)[[t]] →ₗ[ℂ] 𝒪(D_ρ)[[t]]`. -/
noncomputable def momentDerivT {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ) :
    PowerSeries (HolomorphicPolydisc ρ) →ₗ[ℂ] PowerSeries (HolomorphicPolydisc ρ) where
  toFun u := PowerSeries.mk fun j ↦
    ((momentSeq m₀ (j + 1) / momentSeq m₀ j : ℝ) : ℂ) • PowerSeries.coeff (j + 1) u
  map_add' u v := by ext j; simp [smul_add]
  map_smul' c u := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [PowerSeries.coeff_smul, RingHom.id_apply]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul]
    rw [smul_comm]

/-- Coefficient formula for `momentDerivT m₀ u`. -/
@[simp]
theorem coeff_momentDerivT {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    PowerSeries.coeff j (momentDerivT m₀ u) =
      ((momentSeq m₀ (j + 1) / momentSeq m₀ j : ℝ) : ℂ) • PowerSeries.coeff (j + 1) u := by
  change PowerSeries.coeff j (PowerSeries.mk fun k ↦
    ((momentSeq m₀ (k + 1) / momentSeq m₀ k : ℝ) : ℂ) • PowerSeries.coeff (k + 1) u) = _
  simp

/-- Action of `momentDerivT m₀` on `momentTimeCoeff`: `(∂_{m₀;t} u)_{j,*} = u_{j+1,*}`. -/
theorem momentTimeCoeff_momentDerivT {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ} {m₀ : ℂ → ℂ}
    (hm₀ : IsMomentFunction s₀ m₀) (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    momentTimeCoeff m₀ (momentDerivT m₀ u) j = momentTimeCoeff m₀ u (j + 1) := by
  rw [momentTimeCoeff_def, coeff_momentDerivT, smul_smul, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (hm₀.momentSeq_ne_zero j), momentTimeCoeff_def]

/-- Iterated time moment derivative action (`L270`):
`(∂_{m₀;t}^i u)_{j,*} = u_{j+i,*}`. -/
theorem momentTimeCoeff_iterate_momentDerivT {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ} {m₀ : ℂ → ℂ}
    (hm₀ : IsMomentFunction s₀ m₀) (i : ℕ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    momentTimeCoeff m₀ (((momentDerivT m₀) ^ i) u) j = momentTimeCoeff m₀ u (j + i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply,
      momentTimeCoeff_momentDerivT hm₀, ih, add_right_comm, add_assoc]

/-- For `m₀(λ) = Γ(1 + λ)`, `momentDerivT m₀` coincides with `PowerSeries.derivative` (`L264`). -/
theorem momentDerivT_gamma_one_eq_derivative {N : ℕ} {ρ : Fin N → ℝ}
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    momentDerivT (gammaMomentFunction 1) u = PowerSeries.derivative u := by
  ext j
  rw [coeff_momentDerivT, PowerSeries.coeff_derivative,
    momentSeq_gammaMomentFunction zero_lt_one (j + 1),
    momentSeq_gammaMomentFunction zero_lt_one j]
  simp only [one_mul, Nat.cast_add, Nat.cast_one]
  have hrec : Real.Gamma (1 + ((j : ℝ) + 1)) = ((j : ℝ) + 1) * Real.Gamma (1 + (j : ℝ)) := by
    rw [show (1 : ℝ) + ((j : ℝ) + 1) = (1 + (j : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by positivity), add_comm (1 : ℝ) (j : ℝ)]
  rw [hrec, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne']
  have hnat : ((j : HolomorphicPolydisc ρ) + 1) = ((j + 1 : ℕ) : HolomorphicPolydisc ρ) := by
    push_cast; rfl
  rw [hnat, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast; rfl

/-- Formal multivariate moment differential operator `∂_{m;x}^q` on `MvPowerSeries (Fin N) ℂ`
(`L266–271`). -/
noncomputable def mvMomentDerivMulti {N : ℕ} (m : Fin N → ℂ → ℂ) (q : Fin N → ℕ) :
    MvPowerSeries (Fin N) ℂ →ₗ[ℂ] MvPowerSeries (Fin N) ℂ where
  toFun g := fun α ↦
    (∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
      MvPowerSeries.coeff (α + Finsupp.equivFunOnFinite.symm q) g
  map_add' g h := by
    ext α
    change _ * MvPowerSeries.coeff _ (g + h) =
      _ * MvPowerSeries.coeff _ g + _ * MvPowerSeries.coeff _ h
    rw [map_add, mul_add]
  map_smul' c g := by
    ext α
    change _ * MvPowerSeries.coeff _ (c • g) = c * (_ * MvPowerSeries.coeff _ g)
    rw [map_smul, smul_eq_mul]; ring

/-- Coefficient formula for `mvMomentDerivMulti m q g`. -/
@[simp]
theorem coeff_mvMomentDerivMulti {N : ℕ} (m : Fin N → ℂ → ℂ) (q : Fin N → ℕ)
    (g : MvPowerSeries (Fin N) ℂ) (α : Fin N →₀ ℕ) :
    MvPowerSeries.coeff α (mvMomentDerivMulti m q g) =
      (∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
        MvPowerSeries.coeff (α + Finsupp.equivFunOnFinite.symm q) g := by
  rw [mvMomentDerivMulti, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- `mvMomentDerivMulti m 0` is the identity operator when every `m d` is a moment function. -/
theorem mvMomentDerivMulti_zero {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsMomentFunction (s d) (m d)) :
    mvMomentDerivMulti m 0 = LinearMap.id := by
  refine LinearMap.ext fun g ↦ ?_
  ext α
  rw [coeff_mvMomentDerivMulti]
  have hprod : (∏ d : Fin N, ((momentSeq (m d) (α d + (0 : Fin N → ℕ) d) /
      momentSeq (m d) (α d) : ℝ) : ℂ)) = 1 :=
    Finset.prod_eq_one fun d _ ↦ by simp [div_self ((hm d).momentSeq_ne_zero (α d))]
  have hzero : (Finsupp.equivFunOnFinite.symm (0 : Fin N → ℕ) : Fin N →₀ ℕ) = 0 := by ext d; simp
  rw [hprod, one_mul, hzero, add_zero]; rfl

/-- Composition law `mvMomentDerivMulti m (q₁ + q₂) = (mvMomentDerivMulti m q₁).comp ...`. -/
theorem mvMomentDerivMulti_add {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsMomentFunction (s d) (m d)) (q₁ q₂ : Fin N → ℕ) :
    mvMomentDerivMulti m (q₁ + q₂) =
      (mvMomentDerivMulti m q₁).comp (mvMomentDerivMulti m q₂) := by
  refine LinearMap.ext fun g ↦ ?_
  ext α
  rw [LinearMap.comp_apply, coeff_mvMomentDerivMulti, coeff_mvMomentDerivMulti,
    coeff_mvMomentDerivMulti, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hidx : (α + Finsupp.equivFunOnFinite.symm q₁) + Finsupp.equivFunOnFinite.symm q₂ =
      α + Finsupp.equivFunOnFinite.symm (q₁ + q₂) := by ext d; simp [add_assoc]
  rw [hidx]
  congr 1
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← Complex.ofReal_mul]
  congr 1
  have hne : momentSeq (m d) (α d + q₁ d) ≠ 0 := (hm d).momentSeq_ne_zero (α d + q₁ d)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    ← add_assoc]
  rw [mul_comm (momentSeq (m d) (α d + q₁ d) / momentSeq (m d) (α d)),
    div_mul_div_cancel₀ hne]

/-- Commutativity of multivariate moment derivatives (`L273`). -/
theorem mvMomentDerivMulti_comm {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsMomentFunction (s d) (m d)) (q₁ q₂ : Fin N → ℕ)
    (g : MvPowerSeries (Fin N) ℂ) :
    mvMomentDerivMulti m q₁ (mvMomentDerivMulti m q₂ g) =
      mvMomentDerivMulti m q₂ (mvMomentDerivMulti m q₁ g) := by
  change (mvMomentDerivMulti m q₁).comp (mvMomentDerivMulti m q₂) g =
    (mvMomentDerivMulti m q₂).comp (mvMomentDerivMulti m q₁) g
  rw [← mvMomentDerivMulti_add hm, ← mvMomentDerivMulti_add hm, add_comm]

private lemma norm_monomial_smul_le_of_cauchy_bound {N : ℕ}
    {v : (Fin N → ℕ) → ℂ} {r : Fin N → ℝ} (hr_pos : ∀ d, 0 < r d)
    {M : ℝ} (hM : ∀ α : Fin N → ℕ, ‖v α‖ ≤ M * ∏ d, (r d)⁻¹ ^ α d) (α : Fin N → ℕ) :
    ‖(∏ d, (r d : ℂ) ^ α d) • v α‖ ≤ M := by
  have hw_norm (d : Fin N) : ‖(r d : ℂ)‖ = r d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos d).le]
  rw [norm_smul, norm_prod]
  simp_rw [norm_pow, hw_norm]
  calc (∏ d, r d ^ α d) * ‖v α‖
      ≤ (∏ d, r d ^ α d) * (M * ∏ d, (r d)⁻¹ ^ α d) :=
        mul_le_mul_of_nonneg_left (hM α) (Finset.prod_nonneg fun d _ ↦ pow_nonneg (hr_pos d).le _)
    _ = M * ∏ d, (r d * (r d)⁻¹) ^ α d := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun d _ ↦ (mul_pow _ _ _).symm
    _ = M := by
        simp [mul_inv_cancel₀ (hr_pos _).ne']

private lemma holomorphicPolydiscOfCauchyBound_diff {N : ℕ} {ρ : Fin N → ℝ}
    (v : (Fin N → ℕ) → ℂ)
    (hbd : ∀ r : Fin N → ℝ, (∀ d, 0 < r d) → (∀ d, r d < ρ d) →
      ∃ M ≥ 0, ∀ α : Fin N → ℕ, ‖v α‖ ≤ M * ∏ d, (r d)⁻¹ ^ α d) :
    DifferentiableOn ℂ (fun z : Fin N → ℂ ↦ ∑' α : Fin N → ℕ, (∏ d, z d ^ α d) * v α)
      (polydisc ρ) := fun z hz ↦ by
  have hzρ : ∀ d, ‖z d‖ < ρ d := mem_polydisc_iff.mp hz
  let r : Fin N → ℝ := fun d ↦ (‖z d‖ + ρ d) / 2
  have hr_pos : ∀ d, 0 < r d := fun d ↦ by dsimp only [r]; linarith [norm_nonneg (z d), hzρ d]
  have hr_lt : ∀ d, r d < ρ d := fun d ↦ by dsimp only [r]; linarith [hzρ d]
  obtain ⟨M, _, hM⟩ := hbd r hr_pos hr_lt
  let w : Fin N → ℂ := fun d ↦ (r d : ℂ)
  have hw_norm (d : Fin N) : ‖w d‖ = r d := by
    dsimp only [w]; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos d).le]
  have hdiff := Complex.differentiableOn_monomial_tsum_of_norm_smul_le
    (norm_monomial_smul_le_of_cauchy_bound hr_pos hM)
  have hz_in : z ∈ Set.univ.pi fun d ↦ ball (0 : ℂ) ‖w d‖ := fun d _ ↦ by
    rw [mem_ball_zero_iff, hw_norm]; dsimp only [r]; linarith [hzρ d]
  have hcongr : (fun y : Fin N → ℂ ↦ ∑' α : Fin N → ℕ, (∏ d, y d ^ α d) • v α) =
      fun y : Fin N → ℂ ↦ ∑' α : Fin N → ℕ, (∏ d, y d ^ α d) * v α := by
    ext y; simp [smul_eq_mul]
  rw [hcongr] at hdiff
  have hopen : IsOpen (Set.univ.pi fun d ↦ ball (0 : ℂ) ‖w d‖) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball
  exact ((hdiff z hz_in).differentiableAt (hopen.mem_nhds hz_in)).differentiableWithinAt

private noncomputable def holomorphicPolydiscOfCauchyBound {N : ℕ} {ρ : Fin N → ℝ}
    (v : (Fin N → ℕ) → ℂ)
    (hbd : ∀ r : Fin N → ℝ, (∀ d, 0 < r d) → (∀ d, r d < ρ d) →
      ∃ M ≥ 0, ∀ α : Fin N → ℕ, ‖v α‖ ≤ M * ∏ d, (r d)⁻¹ ^ α d) :
    HolomorphicPolydisc ρ :=
  HolomorphicOn.of (polydisc ρ)
    (fun z ↦ ∑' α : Fin N → ℕ, (∏ d, z d ^ α d) * v α)
    (holomorphicPolydiscOfCauchyBound_diff v hbd)

private lemma taylorCoeff_holomorphicPolydiscOfCauchyBound {N : ℕ} {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) (v : (Fin N → ℕ) → ℂ)
    (hbd : ∀ r : Fin N → ℝ, (∀ d, 0 < r d) → (∀ d, r d < ρ d) →
      ∃ M ≥ 0, ∀ α : Fin N → ℕ, ‖v α‖ ≤ M * ∏ d, (r d)⁻¹ ^ α d)
    (α : Fin N → ℕ) :
    taylorCoeff (holomorphicPolydiscOfCauchyBound v hbd) α = v α := by
  have hEq : v = taylorCoeff (holomorphicPolydiscOfCauchyBound v hbd) := by
    refine eq_taylorCoeff_of_hasSum hρ _ fun z hz ↦ ?_
    rw [holomorphicPolydiscOfCauchyBound, HolomorphicOn.extend_of_mem _ _ hz]
    have hzρ : ∀ d, ‖z d‖ < ρ d := mem_polydisc_iff.mp hz
    let r : Fin N → ℝ := fun d ↦ (‖z d‖ + ρ d) / 2
    have hr_pos : ∀ d, 0 < r d := fun d ↦ by dsimp only [r]; linarith [norm_nonneg (z d), hzρ d]
    have hr_lt : ∀ d, r d < ρ d := fun d ↦ by dsimp only [r]; linarith [hzρ d]
    obtain ⟨M, _, hM⟩ := hbd r hr_pos hr_lt
    have hw_norm (d : Fin N) : ‖(r d : ℂ)‖ = r d := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos d).le]
    have hsum := (Complex.summable_norm_monomial_of_norm_smul_le
      (norm_monomial_smul_le_of_cauchy_bound hr_pos hM) (z := z)
      (fun d ↦ by rw [hw_norm]; dsimp only [r]; linarith [hzρ d])).of_norm.hasSum
    simpa only [smul_eq_mul] using hsum
  exact (congrFun hEq α).symm

private lemma exists_geom_bound_momentSeq_ratio {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) (q : ℕ) :
    ∃ L ≥ 1, ∀ j : ℕ, momentSeq m (j + q) / momentSeq m j ≤ L ^ (j + q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨1, le_rfl, fun j ↦ by simp [div_self (hm.momentSeq_ne_zero j)]⟩
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hs_pos : 0 < s := hm.s_pos
    obtain ⟨c₀, hc₀, C₀, hC₀, a₀, ha₀, A₀, hA₀, hG⟩ := hm.exists_gamma_bounds
    obtain ⟨G₀, hG_pos, hG_ratio⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow
      (a := 1 + s * (q : ℝ)) (b := 1) zero_lt_one
      (by linarith [mul_pos hs_pos (Nat.cast_pos.mpr hq_pos)])
    let K : ℕ := ⌊s⌋₊ + 1
    let C_pre : ℝ := max 1 ((C₀ / c₀) * G₀)
    let B : ℝ := C_pre * max 1 A₀ * max 1 a₀⁻¹ * (1 + s) ^ (K * q)
    have hC_pre1 : 1 ≤ C_pre := le_max_left 1 _
    have hB_ge1 : 1 ≤ B :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hC_pre1 (le_max_left 1 _)) (le_max_left 1 _))
        (one_le_pow₀ (by linarith))
    refine ⟨B, hB_ge1, fun j ↦ ?_⟩
    have hlo_pos : 0 < c₀ * a₀ ^ j * Real.Gamma (1 + s * (j : ℝ)) := by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + s * (j : ℝ)); positivity
    have hdiv : momentSeq m (j + q) / momentSeq m j ≤
        (C₀ * A₀ ^ (j + q) * Real.Gamma (1 + s * ((j + q : ℕ) : ℝ))) /
          (c₀ * a₀ ^ j * Real.Gamma (1 + s * (j : ℝ))) :=
      div_le_div₀ (by positivity) (hG (j + q)).2 hlo_pos (hG j).1
    have hratio_eq : Real.Gamma (1 + s * ((j + q : ℕ) : ℝ)) / Real.Gamma (1 + s * (j : ℝ)) =
        Real.shiftedGammaRatio (1 + s * (q : ℝ)) 1 (s * (j : ℝ)) := by
      rw [Real.shiftedGammaRatio_def]; congr 2; push_cast; ring
    have hsK : s ≤ (K : ℝ) := by dsimp only [K]; push_cast; exact (Nat.lt_floor_add_one s).le
    have hpoly : (s * (j : ℝ) + 1) ^ (s * (q : ℝ)) ≤ ((1 + s) ^ (K * q)) ^ (j + q) := by
      have hbase1 : 1 ≤ s * (j : ℝ) + 1 := by
        linarith [mul_nonneg hs_pos.le (Nat.cast_nonneg (α := ℝ) j)]
      have h1 : (s * (j : ℝ) + 1) ^ (s * (q : ℝ)) ≤ (s * (j : ℝ) + 1) ^ (K * q) := by
        rw [← Real.rpow_natCast (s * (j : ℝ) + 1) (K * q)]
        exact Real.rpow_le_rpow_of_exponent_le hbase1
          (by push_cast; exact mul_le_mul_of_nonneg_right hsK (Nat.cast_nonneg q))
      have h2 : s * (j : ℝ) + 1 ≤ (1 + s) ^ j := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ s) j; linarith
      calc (s * (j : ℝ) + 1) ^ (s * (q : ℝ))
          ≤ ((1 + s) ^ j) ^ (K * q) := h1.trans (pow_le_pow_left₀ (by positivity) h2 _)
        _ = ((1 + s) ^ (K * q)) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((1 + s) ^ (K * q)) ^ (j + q) :=
            pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (Nat.le_add_right j q)
    have hA_pow : A₀ ^ (j + q) ≤ (max 1 A₀) ^ (j + q) :=
      pow_le_pow_left₀ hA₀.le (le_max_right 1 A₀) (j + q)
    have ha_pow : (a₀ ^ j)⁻¹ ≤ (max 1 a₀⁻¹) ^ (j + q) := by
      rw [← inv_pow]
      exact (pow_le_pow_left₀ (inv_nonneg.mpr ha₀.le) (le_max_right 1 a₀⁻¹) j).trans
        (pow_le_pow_right₀ (le_max_left 1 a₀⁻¹) (Nat.le_add_right j q))
    have hC_pow : (C₀ / c₀) * G₀ ≤ C_pre ^ (j + q) :=
      (le_max_right 1 _).trans (le_self_pow₀ hC_pre1 (by omega))
    have hrearr : (C₀ * A₀ ^ (j + q) * Real.Gamma (1 + s * ((j + q : ℕ) : ℝ))) /
        (c₀ * a₀ ^ j * Real.Gamma (1 + s * (j : ℝ))) =
        ((C₀ / c₀) * Real.shiftedGammaRatio (1 + s * (q : ℝ)) 1 (s * (j : ℝ))) *
          A₀ ^ (j + q) * (a₀ ^ j)⁻¹ := by
      rw [← hratio_eq]
      have hG_ne : Real.Gamma (1 + s * (j : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      field_simp [hc₀.ne', pow_ne_zero j ha₀.ne', hG_ne]
    have hratio_bd : Real.shiftedGammaRatio (1 + s * (q : ℝ)) 1 (s * (j : ℝ)) ≤
        G₀ * (s * (j : ℝ) + 1) ^ (s * (q : ℝ)) := by
      convert hG_ratio (s * (j : ℝ)) (by positivity) using 2; ring
    calc momentSeq m (j + q) / momentSeq m j
        ≤ ((C₀ / c₀) * Real.shiftedGammaRatio (1 + s * (q : ℝ)) 1 (s * (j : ℝ))) *
            A₀ ^ (j + q) * (a₀ ^ j)⁻¹ := hrearr ▸ hdiv
      _ ≤ ((C₀ / c₀) * (G₀ * (s * (j : ℝ) + 1) ^ (s * (q : ℝ)))) *
            (max 1 A₀) ^ (j + q) * (max 1 a₀⁻¹) ^ (j + q) := by gcongr
      _ = ((C₀ / c₀) * G₀) * (max 1 A₀) ^ (j + q) * (max 1 a₀⁻¹) ^ (j + q) *
            (s * (j : ℝ) + 1) ^ (s * (q : ℝ)) := by ring
      _ ≤ C_pre ^ (j + q) * (max 1 A₀) ^ (j + q) * (max 1 a₀⁻¹) ^ (j + q) *
            ((1 + s) ^ (K * q)) ^ (j + q) := by gcongr
      _ = B ^ (j + q) := by dsimp only [B]; simp only [mul_pow]

/-- **Observation (`L275`)**: For arbitrary moment functions `m_1, ..., m_N` and `a ∈ 𝒪(D_ρ)`,
`∂_{m;x}^q a` defines an analytic function on some shrunk polydisc `D_{ρ'}` (`0 < ρ' d ≤ ρ d`). -/
theorem exists_polydisc_analytic_momentDeriv_of_isMomentFunction {N : ℕ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (a : HolomorphicPolydisc ρ) (q : Fin N → ℕ) :
    ∃ (ρ' : Fin N → ℝ) (hρ' : ∀ d, 0 < ρ' d) (b : HolomorphicPolydisc ρ'),
      (∀ d, ρ' d ≤ ρ d) ∧
        toMvPowerSeries hρ' b = mvMomentDerivMulti m q (toMvPowerSeries hρ a) := by
  classical
  let r : Fin N → ℝ := fun d ↦ ρ d / 2
  have hr_pos : ∀ d, 0 < r d := fun d ↦ half_pos (hρ d)
  have hr_lt : ∀ d, r d < ρ d := fun d ↦ half_lt_self (hρ d)
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_cauchy_bound_taylorCoeff hr_pos hr_lt a
  choose L hL1 hL_bd using fun d ↦ exists_geom_bound_momentSeq_ratio (hm d) (q d)
  let ρ' : Fin N → ℝ := fun d ↦ r d / L d
  have hρ' : ∀ d, 0 < ρ' d := fun d ↦ div_pos (hr_pos d) (by linarith [hL1 d])
  have hρ'_le : ∀ d, ρ' d ≤ ρ d := fun d ↦
    (div_le_self (hr_pos d).le (hL1 d)).trans (hr_lt d).le
  let v : (Fin N → ℕ) → ℂ := fun α ↦
    (∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
      taylorCoeff a (α + q)
  have hv_bd : ∀ r' : Fin N → ℝ, (∀ d, 0 < r' d) → (∀ d, r' d < ρ' d) →
      ∃ M ≥ 0, ∀ α : Fin N → ℕ, ‖v α‖ ≤ M * ∏ d, (r' d)⁻¹ ^ α d := by
    intro r' hr'_pos hr'_lt
    let M : ℝ := M₀ * ∏ d, (L d / r d) ^ q d
    have hL_pos : ∀ d, 0 < L d := fun d ↦ by linarith [hL1 d]
    have hM_nn : 0 ≤ M := mul_nonneg hM₀_nonneg
      (Finset.prod_nonneg fun d _ ↦ pow_nonneg (div_nonneg (hL_pos d).le (hr_pos d).le) _)
    refine ⟨M, hM_nn, fun α ↦ ?_⟩
    have hL_inv (d : Fin N) : L d * (r d)⁻¹ ≤ (r' d)⁻¹ := by
      have h1 : r' d * L d < r d := (lt_div_iff₀ (hL_pos d)).mp (hr'_lt d)
      have h2 : L d < r d / r' d := (lt_div_iff₀' (hr'_pos d)).mpr h1
      calc L d * (r d)⁻¹ ≤ (r d / r' d) * (r d)⁻¹ :=
            mul_le_mul_of_nonneg_right h2.le (inv_nonneg.mpr (hr_pos d).le)
        _ = (r' d)⁻¹ := by field_simp [(hr_pos d).ne']
    have hprod_ratio : (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) ≤
        ∏ d, L d ^ (α d + q d) :=
      Finset.prod_le_prod₀
        (fun d _ ↦ div_nonneg ((hm d).momentSeq_pos _).le ((hm d).momentSeq_pos _).le)
        (fun d _ ↦ hL_bd d (α d))
    have hnorm_v : ‖v α‖ =
        (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) * ‖taylorCoeff a (α + q)‖ := by
      dsimp only [v]; rw [norm_mul, norm_prod]; congr 1
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg ((hm d).momentSeq_pos _).le ((hm d).momentSeq_pos _).le)]
    rw [hnorm_v]
    calc (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) * ‖taylorCoeff a (α + q)‖
        ≤ (∏ d, L d ^ (α d + q d)) * (M₀ * ∏ d, (r d)⁻¹ ^ (α d + q d)) :=
          mul_le_mul hprod_ratio (hM₀ (α + q)) (norm_nonneg _)
            (Finset.prod_nonneg fun d _ ↦ pow_nonneg (hL_pos d).le _)
      _ = M * ∏ d, (L d * (r d)⁻¹) ^ α d := by
          dsimp only [M]
          rw [mul_left_comm, ← Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
          rw [pow_add, pow_add, div_eq_mul_inv]; ring
      _ ≤ M * ∏ d, (r' d)⁻¹ ^ α d := by
          refine mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun d _ ↦ pow_nonneg
                (mul_nonneg (hL_pos d).le (inv_nonneg.mpr (hr_pos d).le)) _) fun d _ ↦
              pow_le_pow_left₀ (mul_nonneg (hL_pos d).le (inv_nonneg.mpr (hr_pos d).le))
                (hL_inv d) (α d))
            hM_nn
  refine ⟨ρ', hρ', holomorphicPolydiscOfCauchyBound v hv_bd, hρ'_le, ?_⟩
  ext α
  rw [coeff_toMvPowerSeries, coeff_mvMomentDerivMulti, coeff_toMvPowerSeries,
    taylorCoeff_holomorphicPolydiscOfCauchyBound hρ' v hv_bd]
  dsimp only [v]
  have hidx : (α + Finsupp.equivFunOnFinite.symm q : Fin N →₀ ℕ) = (⇑α + q : Fin N → ℕ) := by
    ext d; simp
  rw [hidx]

private lemma exists_poly_geom_bound {D : ℕ} (q : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ B ≥ 0, ∀ j : ℕ, ((j : ℝ) + (q : ℝ) + 1) ^ D * θ ^ j ≤ B := by
  rcases eq_or_ne θ 0 with rfl | hθ_ne
  · refine ⟨((q : ℝ) + 1) ^ D, by positivity, fun j ↦ ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [zero_pow hj, mul_zero]; positivity
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_ne)
    obtain ⟨B₀, hB₀⟩ := ((tendsto_pow_const_mul_const_pow_of_lt_one D hθ0 hθ1).comp
      (tendsto_add_atTop_nat 1)).bddAbove_range
    let C : ℝ := ((q : ℝ) + 1) ^ D * θ⁻¹
    refine ⟨max 0 (C * max 0 B₀), le_max_left 0 _, fun j ↦ ?_⟩
    have hj_step : ((j : ℝ) + (q : ℝ) + 1) ^ D ≤ ((q : ℝ) + 1) ^ D * ((j : ℝ) + 1) ^ D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) q]) D
    have hmem : ((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1) ≤ max 0 B₀ :=
      (hB₀ ⟨j, rfl⟩).trans (le_max_right 0 B₀)
    have hpow_j : ((j : ℝ) + 1) ^ D * θ ^ j =
        (((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1)) * θ⁻¹ := by
      push_cast; rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hθ_pos.ne']
    calc ((j : ℝ) + (q : ℝ) + 1) ^ D * θ ^ j
        ≤ C * (((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1)) := by
          dsimp only [C]
          calc ((j : ℝ) + (q : ℝ) + 1) ^ D * θ ^ j
              ≤ (((q : ℝ) + 1) ^ D * ((j : ℝ) + 1) ^ D) * θ ^ j :=
                mul_le_mul_of_nonneg_right hj_step (pow_nonneg hθ0 j)
            _ = ((q : ℝ) + 1) ^ D * θ⁻¹ * (((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1)) := by
                rw [mul_assoc, hpow_j]; ring
      _ ≤ max 0 (C * max 0 B₀) :=
          (mul_le_mul_of_nonneg_left hmem (by positivity)).trans (le_max_right 0 _)

private lemma regular_momentDeriv_cauchy_bound {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (_hρ : ∀ d, 0 < ρ d) (q : Fin M → ℕ)
    (a : HolomorphicPolydisc ρ) (r : Fin M → ℝ)
    (hr_pos : ∀ d, 0 < r d) (hr_lt : ∀ d, r d < ρ d) :
    ∃ K ≥ 0, ∀ α : Fin M → ℕ,
      ‖(∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
          taylorCoeff a (α + q)‖ ≤ K * ∏ d, (r d)⁻¹ ^ α d := by
  let r' : Fin M → ℝ := fun d ↦ (r d + ρ d) / 2
  have hr'_pos : ∀ d, 0 < r' d := fun d ↦ by dsimp only [r']; linarith [hr_pos d, hr_lt d]
  have hr_r' : ∀ d, r d < r' d := fun d ↦ by dsimp only [r']; linarith [hr_lt d]
  have hr'_ρ : ∀ d, r' d < ρ d := fun d ↦ by dsimp only [r']; linarith [hr_lt d]
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_cauchy_bound_taylorCoeff hr'_pos hr'_ρ a
  choose C_d hC_d_pos hC_d_le using fun d ↦ (hm d).exists_upper_ratio
  let D : Fin M → ℕ := fun d ↦ (⌊s d⌋₊ + 1) * q d
  choose B_d hB_d_nonneg hB_d_le using fun d ↦
    exists_poly_geom_bound (D := D d) (q d) (div_pos (hr_pos d) (hr'_pos d)).le
      ((div_lt_one (hr'_pos d)).mpr (hr_r' d))
  let K : ℝ := M₀ * ∏ d, (C_d d ^ q d * B_d d * (r' d)⁻¹ ^ q d)
  have hK_nn : 0 ≤ K := mul_nonneg hM₀_nonneg (Finset.prod_nonneg fun d _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg (hC_d_pos d).le _) (hB_d_nonneg d))
      (pow_nonneg (inv_nonneg.mpr (hr'_pos d).le) _))
  refine ⟨K, hK_nn, fun α ↦ ?_⟩
  have hnorm : ‖(∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
      taylorCoeff a (α + q)‖ =
      (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) * ‖taylorCoeff a (α + q)‖ := by
    rw [norm_mul, norm_prod]; congr 1
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg ((hm d).isMoment.momentSeq_pos _).le ((hm d).isMoment.momentSeq_pos _).le)]
  have hratio_d (d : Fin M) :
      momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) ≤
        C_d d ^ q d * ((α d : ℝ) + (q d : ℝ) + 1) ^ D d := by
    refine (momentSeq_add_div_le (hm d).isMoment (hC_d_le d) (α d) (q d)).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hC_d_pos d).le _))
    have hprod_le : (∏ k ∈ Finset.range (q d), ((α d : ℝ) + (k : ℝ) + 1) ^ (s d)) ≤
        ∏ _k ∈ Finset.range (q d), ((α d : ℝ) + (q d : ℝ) + 1) ^ (⌊s d⌋₊ + 1) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
      have hk_lt : (k : ℝ) ≤ (q d : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      have hbase1 : 1 ≤ (α d : ℝ) + (k : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (α d), Nat.cast_nonneg (α := ℝ) k]
      have hs_le : s d ≤ ((⌊s d⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.lt_floor_add_one (s d)).le
      exact (Real.rpow_le_rpow_of_exponent_le hbase1 hs_le).trans_eq
        (Real.rpow_natCast _ _) |>.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    rw [Finset.prod_const, Finset.card_range] at hprod_le
    simp only [D, pow_mul]
    exact hprod_le
  have hprod_ratio : (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) ≤
      ∏ d, (C_d d ^ q d * ((α d : ℝ) + (q d : ℝ) + 1) ^ D d) :=
    Finset.prod_le_prod₀ (fun d _ ↦
      div_nonneg ((hm d).isMoment.momentSeq_pos _).le ((hm d).isMoment.momentSeq_pos _).le)
      (fun d _ ↦ hratio_d d)
  rw [hnorm]
  calc (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) * ‖taylorCoeff a (α + q)‖
      ≤ (∏ d, (C_d d ^ q d * ((α d : ℝ) + (q d : ℝ) + 1) ^ D d)) *
          (M₀ * ∏ d, (r' d)⁻¹ ^ (α d + q d)) :=
        mul_le_mul hprod_ratio (hM₀ (α + q)) (norm_nonneg _)
          (Finset.prod_nonneg fun d _ ↦ mul_nonneg (pow_nonneg (hC_d_pos d).le _) (by positivity))
    _ = M₀ * ∏ d, (C_d d ^ q d * (r' d)⁻¹ ^ q d *
          (((α d : ℝ) + (q d : ℝ) + 1) ^ D d * (r d / r' d) ^ α d) * (r d)⁻¹ ^ α d) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
        rw [pow_add, div_eq_mul_inv, mul_pow, inv_pow, inv_pow]
        have hr_ne : r d ^ α d ≠ 0 := pow_ne_zero _ (hr_pos d).ne'
        have hr'a_ne : r' d ^ α d ≠ 0 := pow_ne_zero _ (hr'_pos d).ne'
        have hr'q_ne : r' d ^ q d ≠ 0 := pow_ne_zero _ (hr'_pos d).ne'
        rw [show (r d)⁻¹ ^ α d = (r d ^ α d)⁻¹ by rw [inv_pow]]
        field_simp [hr_ne, hr'a_ne, hr'q_ne]
    _ ≤ M₀ * ∏ d, ((C_d d ^ q d * B_d d * (r' d)⁻¹ ^ q d) * (r d)⁻¹ ^ α d) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun d _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hC_d_pos d).le _)
              (pow_nonneg (inv_nonneg.mpr (hr'_pos d).le) _))
              (mul_nonneg (by positivity)
                (pow_nonneg (div_nonneg (hr_pos d).le (hr'_pos d).le) _)))
              (pow_nonneg (inv_nonneg.mpr (hr_pos d).le) _))
            fun d _ ↦ ?_)
          hM₀_nonneg
        have hstep := hB_d_le d (α d)
        have hfac1 : 0 ≤ C_d d ^ q d * (r' d)⁻¹ ^ q d :=
          mul_nonneg (pow_nonneg (hC_d_pos d).le _) (pow_nonneg (inv_nonneg.mpr (hr'_pos d).le) _)
        have hfac2 : 0 ≤ (r d)⁻¹ ^ α d := pow_nonneg (inv_nonneg.mpr (hr_pos d).le) _
        calc C_d d ^ q d * (r' d)⁻¹ ^ q d *
              (((α d : ℝ) + (q d : ℝ) + 1) ^ D d * (r d / r' d) ^ α d) * (r d)⁻¹ ^ α d
            ≤ C_d d ^ q d * (r' d)⁻¹ ^ q d * B_d d * (r d)⁻¹ ^ α d :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hfac1) hfac2
          _ = (C_d d ^ q d * B_d d * (r' d)⁻¹ ^ q d) * (r d)⁻¹ ^ α d := by ring
    _ = K * ∏ d, (r d)⁻¹ ^ α d := by
        dsimp only [K]; rw [Finset.prod_mul_distrib, mul_assoc]

/-- **Proposition 2.10**: For regular moment
functions `m_1, ..., m_M` and any multi-index `q : Fin M → ℕ`, `∂_{m;x}^q` maps
`HolomorphicPolydisc ρ` linearly into itself without shrinking `ρ`. -/
noncomputable def momentDerivMultiPolydisc {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin M → ℕ) :
    HolomorphicPolydisc ρ →ₗ[ℂ] HolomorphicPolydisc ρ where
  toFun a := holomorphicPolydiscOfCauchyBound
    (fun α ↦ (∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
      taylorCoeff a (α + q))
    (regular_momentDeriv_cauchy_bound hm hρ q a)
  map_add' a b := eq_of_taylorCoeff_eq fun α ↦ by
    rw [taylorCoeff_add hρ, taylorCoeff_holomorphicPolydiscOfCauchyBound hρ,
      taylorCoeff_holomorphicPolydiscOfCauchyBound hρ,
      taylorCoeff_holomorphicPolydiscOfCauchyBound hρ, taylorCoeff_add hρ, mul_add]
  map_smul' c a := eq_of_taylorCoeff_eq fun α ↦ by
    rw [RingHom.id_apply, taylorCoeff_smul hρ, taylorCoeff_holomorphicPolydiscOfCauchyBound hρ,
      taylorCoeff_holomorphicPolydiscOfCauchyBound hρ, taylorCoeff_smul hρ]; ring

/-- Single-variable spatial moment derivative `∂_{m_d;x_d}` on `HolomorphicPolydisc ρ`. -/
noncomputable def momentDerivPolydisc {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (d : Fin M) :
    HolomorphicPolydisc ρ →ₗ[ℂ] HolomorphicPolydisc ρ :=
  momentDerivMultiPolydisc hm hρ (Pi.single d 1)

/-- Exact Taylor coefficient action of `momentDerivMultiPolydisc`. -/
@[simp]
theorem taylorCoeff_momentDerivMultiPolydisc {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin M → ℕ)
    (a : HolomorphicPolydisc ρ) (α : Fin M → ℕ) :
    taylorCoeff (momentDerivMultiPolydisc hm hρ q a) α =
      (∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
        taylorCoeff a (α + q) :=
  taylorCoeff_holomorphicPolydiscOfCauchyBound hρ _
    (regular_momentDeriv_cauchy_bound hm hρ q a) α

/-- Exact Taylor coefficient action of `momentDerivPolydisc hm hρ d`. -/
@[simp]
theorem taylorCoeff_momentDerivPolydisc {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (d : Fin M)
    (a : HolomorphicPolydisc ρ) (α : Fin M → ℕ) :
    taylorCoeff (momentDerivPolydisc hm hρ d a) α =
      ((momentSeq (m d) (α d + 1) / momentSeq (m d) (α d) : ℝ) : ℂ) *
        taylorCoeff a (α + Pi.single d 1) := by
  classical
  rw [momentDerivPolydisc, taylorCoeff_momentDerivMultiPolydisc]
  have hprod : (∏ i : Fin M, ((momentSeq (m i) (α i + (Pi.single d 1 : Fin M → ℕ) i) /
      momentSeq (m i) (α i) : ℝ) : ℂ)) =
      ((momentSeq (m d) (α d + 1) / momentSeq (m d) (α d) : ℝ) : ℂ) := by
    rw [Finset.prod_eq_single d]
    · simp
    · intro i _ hi; simp [hi, div_self ((hm i).isMoment.momentSeq_ne_zero (α i))]
    · intro hd; exact (hd (Finset.mem_univ d)).elim
  rw [hprod]

/-- `momentDerivMultiPolydisc` at `q = 0` is the identity operator. -/
@[simp]
theorem momentDerivMultiPolydisc_zero {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) :
    momentDerivMultiPolydisc hm hρ 0 = LinearMap.id := by
  refine LinearMap.ext fun a ↦ eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [taylorCoeff_momentDerivMultiPolydisc]
  have hprod : (∏ d : Fin M, ((momentSeq (m d) (α d + (0 : Fin M → ℕ) d) /
      momentSeq (m d) (α d) : ℝ) : ℂ)) = 1 :=
    Finset.prod_eq_one fun d _ ↦ by simp [div_self ((hm d).isMoment.momentSeq_ne_zero (α d))]
  rw [hprod, one_mul, add_zero]; rfl

/-- Composition law `momentDerivMultiPolydisc hm hρ (q₁ + q₂) = ...`. -/
theorem momentDerivMultiPolydisc_add {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (q₁ q₂ : Fin M → ℕ) :
    momentDerivMultiPolydisc hm hρ (q₁ + q₂) =
      (momentDerivMultiPolydisc hm hρ q₁).comp (momentDerivMultiPolydisc hm hρ q₂) := by
  refine LinearMap.ext fun a ↦ eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [LinearMap.comp_apply, taylorCoeff_momentDerivMultiPolydisc,
    taylorCoeff_momentDerivMultiPolydisc, taylorCoeff_momentDerivMultiPolydisc,
    ← mul_assoc, ← Finset.prod_mul_distrib, ← add_assoc]
  congr 1
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← Complex.ofReal_mul]
  congr 1
  have hne : momentSeq (m d) (α d + q₁ d) ≠ 0 :=
    (hm d).isMoment.momentSeq_ne_zero (α d + q₁ d)
  simp only [Pi.add_apply, ← add_assoc]
  rw [mul_comm (momentSeq (m d) (α d + q₁ d) / momentSeq (m d) (α d)),
    div_mul_div_cancel₀ hne]

/-- Commutativity of `momentDerivMultiPolydisc`. -/
theorem momentDerivMultiPolydisc_comm {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (q₁ q₂ : Fin M → ℕ) (a : HolomorphicPolydisc ρ) :
    momentDerivMultiPolydisc hm hρ q₁ (momentDerivMultiPolydisc hm hρ q₂ a) =
      momentDerivMultiPolydisc hm hρ q₂ (momentDerivMultiPolydisc hm hρ q₁ a) := by
  change (momentDerivMultiPolydisc hm hρ q₁).comp (momentDerivMultiPolydisc hm hρ q₂) a =
    (momentDerivMultiPolydisc hm hρ q₂).comp (momentDerivMultiPolydisc hm hρ q₁) a
  rw [← momentDerivMultiPolydisc_add hm hρ, ← momentDerivMultiPolydisc_add hm hρ, add_comm]

/-- When every `m d = gammaMomentFunction 1`, `momentDerivMultiPolydisc` coincides with
`partialDerivMulti` (`L264`). -/
theorem momentDerivMultiPolydisc_gamma_one_eq_partialDerivMulti {M : ℕ}
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin M → ℕ) :
    momentDerivMultiPolydisc (fun _ : Fin M ↦ isRegularMomentFunction_gamma zero_lt_one) hρ q =
      partialDerivMulti (U := polydisc ρ) q := by
  refine LinearMap.ext fun a ↦ eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [taylorCoeff_momentDerivMultiPolydisc, taylorCoeff_partialDerivMulti hρ]
  congr 1
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [momentSeq_gammaMomentFunction zero_lt_one (α d + q d),
    momentSeq_gammaMomentFunction zero_lt_one (α d),
    show 1 + (1 : ℝ) * ((α d + q d : ℕ) : ℝ) = ((α d + q d : ℕ) : ℝ) + 1 by ring,
    show 1 + (1 : ℝ) * (α d : ℝ) = (α d : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hdesc : (α d + q d).descFactorial (q d) * (α d).factorial = (α d + q d).factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left (q d) (α d))
    rw [Nat.add_sub_cancel, mul_comm] at h
    exact h
  have hfac_ne : ((α d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (α d).factorial_ne_zero
  have hcast_eq : (((α d + q d).descFactorial (q d) : ℕ) : ℝ) =
      (((α d + q d).factorial : ℝ) / ((α d).factorial : ℝ)) := by
    rw [eq_div_iff hfac_ne]; exact_mod_cast hdesc
  rw [← hcast_eq, Complex.ofReal_natCast]

private lemma cons_pos_moment {N : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d) :
    ∀ d, 0 < (Fin.cons ρ₀ ρ : Fin (N + 1) → ℝ) d :=
  fun d ↦ Fin.cases (by simpa using hρ₀) (fun j ↦ by simpa using hρ j) d

/-- Spacetime regular moment differential operator `∂_{m₀;t}^{i₀} ∂_{m;x}^q` on
`HolomorphicPolydisc (Fin.cons ρ₀ ρ)` (`Proposition 2.10`). -/
noncomputable def spacetimeMomentDeriv {N : ℕ}
    {s₀ : ℝ} {m₀ : ℂ → ℂ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm₀ : IsRegularMomentFunction s₀ m₀) (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d)
    (i₀ : ℕ) (q : Fin N → ℕ) :
    HolomorphicPolydisc (Fin.cons ρ₀ ρ) →ₗ[ℂ] HolomorphicPolydisc (Fin.cons ρ₀ ρ) :=
  momentDerivMultiPolydisc
    (s := Fin.cons s₀ s) (m := Fin.cons m₀ m)
    (fun d ↦ Fin.cases (by simpa using hm₀) (fun j ↦ by simpa using hm j) d)
    (cons_pos_moment hρ₀ hρ) (Fin.cons i₀ q)

/-- Coefficientwise spatial moment derivative `∂_{m;x}^q` on
`PowerSeries (HolomorphicPolydisc ρ)`. -/
noncomputable def powerSeriesMomentDerivMulti {N : ℕ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) :
    PowerSeries (HolomorphicPolydisc ρ) →ₗ[ℂ] PowerSeries (HolomorphicPolydisc ρ) where
  toFun u := PowerSeries.mk fun j ↦ momentDerivMultiPolydisc hm hρ q (PowerSeries.coeff j u)
  map_add' u v := by ext j; simp
  map_smul' c u := by ext j; simp

/-- Coefficient extraction for `powerSeriesMomentDerivMulti`. -/
@[simp]
theorem coeff_powerSeriesMomentDerivMulti {N : ℕ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    PowerSeries.coeff j (powerSeriesMomentDerivMulti hm hρ q u) =
      momentDerivMultiPolydisc hm hρ q (PowerSeries.coeff j u) := by
  change PowerSeries.coeff j
    (PowerSeries.mk fun k ↦ momentDerivMultiPolydisc hm hρ q (PowerSeries.coeff k u)) = _
  simp

/-- Commutativity of `∂_{m;x}^q` with `∂_{m₀;t}` (`L273`). -/
theorem powerSeriesMomentDerivMulti_momentDerivT_comm {N : ℕ}
    (m₀ : ℂ → ℂ) {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    powerSeriesMomentDerivMulti hm hρ q (momentDerivT m₀ u) =
      momentDerivT m₀ (powerSeriesMomentDerivMulti hm hρ q u) := by
  ext j; simp

/-- Commutativity of `∂_{m;x}^q` with iterated time moment differentiation `∂_{m₀;t}^{i₀}`. -/
theorem powerSeriesMomentDerivMulti_iterate_momentDerivT_comm {N : ℕ}
    (m₀ : ℂ → ℂ) {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) (i₀ : ℕ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    powerSeriesMomentDerivMulti hm hρ q (((momentDerivT m₀) ^ i₀) u) =
      ((momentDerivT m₀) ^ i₀) (powerSeriesMomentDerivMulti hm hρ q u) := by
  induction i₀ with
  | zero => simp
  | succ i₀ ih =>
    rw [pow_succ', mul_apply_eq_comp,
      powerSeriesMomentDerivMulti_momentDerivT_comm, ih,
      ← mul_apply_eq_comp, ← pow_succ']

/-- Compatibility of `ofAnalyticSpacetime` with `spacetimeMomentDeriv`. -/
theorem ofAnalyticSpacetime_spacetimeMomentDeriv {N : ℕ}
    {s₀ : ℝ} {m₀ : ℂ → ℂ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm₀ : IsRegularMomentFunction s₀ m₀) (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ₀ : ℝ} {ρ : Fin N → ℝ} (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d)
    (i₀ : ℕ) (q : Fin N → ℕ) (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) :
    ofAnalyticSpacetime hρ₀ hρ (spacetimeMomentDeriv hm₀ hm hρ₀ hρ i₀ q a) =
      ((momentDerivT m₀) ^ i₀)
        (powerSeriesMomentDerivMulti hm hρ q (ofAnalyticSpacetime hρ₀ hρ a)) := by
  refine PowerSeries.ext fun j ↦ ?_
  rw [coeff_ofAnalyticSpacetime]
  refine eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [taylorCoeff_timeTaylorCoeff hρ₀ hρ, spacetimeMomentDeriv,
    taylorCoeff_momentDerivMultiPolydisc, Fin.prod_univ_succ]
  have hpow_coeff : ∀ k : ℕ,
      taylorCoeff (PowerSeries.coeff k (((momentDerivT m₀) ^ i₀)
        (powerSeriesMomentDerivMulti hm hρ q (ofAnalyticSpacetime hρ₀ hρ a)))) α =
      ((momentSeq m₀ (k + i₀) / momentSeq m₀ k : ℝ) : ℂ) *
        ((∏ d : Fin N, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
          taylorCoeff a (Fin.cons (k + i₀) (α + q))) := by
    intro k
    induction i₀ generalizing k with
    | zero =>
      rw [pow_zero, one_apply_eq_self, coeff_powerSeriesMomentDerivMulti,
        coeff_ofAnalyticSpacetime, taylorCoeff_momentDerivMultiPolydisc,
        taylorCoeff_timeTaylorCoeff hρ₀ hρ]
      simp [div_self (hm₀.isMoment.momentSeq_ne_zero k)]
    | succ i₀ ih =>
      rw [pow_succ', mul_apply_eq_comp, coeff_momentDerivT,
        taylorCoeff_smul hρ, ih (k + 1)]
      have hne : momentSeq m₀ (k + 1) ≠ 0 := hm₀.isMoment.momentSeq_ne_zero (k + 1)
      have hidx : k + 1 + i₀ = k + (i₀ + 1) := by ring
      have hm_eq :
          ((momentSeq m₀ (k + 1) / momentSeq m₀ k : ℝ) : ℂ) *
            ((momentSeq m₀ (k + 1 + i₀) / momentSeq m₀ (k + 1) : ℝ) : ℂ) =
            ((momentSeq m₀ (k + (i₀ + 1)) / momentSeq m₀ k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hidx, mul_comm (momentSeq m₀ (k + 1) / momentSeq m₀ k),
          div_mul_div_cancel₀ hne]
      rw [← mul_assoc, ← mul_assoc, hm_eq, hidx]
      ring
  rw [hpow_coeff j]
  have hcons_add : (Fin.cons j α : Fin (N + 1) → ℕ) + Fin.cons i₀ q =
      (Fin.cons (j + i₀) (α + q) : Fin (N + 1) → ℕ) := by
    ext d; refine Fin.cases (by simp) (fun _ ↦ by simp) d
  rw [hcons_add]
  simp [mul_assoc]

end MomentDifferentiation

end Papers.arxiv_2309_01702
