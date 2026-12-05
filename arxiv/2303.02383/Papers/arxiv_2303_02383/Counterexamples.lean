module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02383.Closeness
public import Papers.arxiv_2303_02383.PlaneWaveBackground
public import Papers.arxiv_2303_02383.Solitons

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Vacuity Witnesses and Verified Counterexamples to Source Discrepancies (Items 3–8)

Constructive non-vacuity witnesses and compiling counterexamples for the finite-lattice,
plane-wave, and analytical soliton discrepancies documented in `README.md#formalization-notes`
for `arXiv:2303.02383v1` (Items 1–2 for the focusing/defocusing AL bounds are in
`ALCounterexamples.lean`):

0. **Non-vacuity witnesses**:
   - `nonvacuity_dgl_al_inviscid_limit`: simultaneous instantiation of
     `dgl_al_inviscid_limit_same_init` on nonzero `ℓ²(ℤ, ℂ)` initial data.
   - `nonvacuity_fap_regimes`: simultaneous instantiation of `fap_case1_periodic`,
     `fap_case2_periodic`, and `fap_case3_periodic` on `altMode4 : ZMod 4 → ℂ`.
3. **Finite-lattice `l^p` equivalence `\eqref{equi}`**: `errata_equi_lower_disproof` and
   `errata_equi_upper_disproof` exhibit missing `h`-scaling factors.
4. **Finite-lattice Case 1 `\eqref{est1}`**: `errata_est1_disproof` exhibits the missing `h`
   scaling in `periodicChiH`.
5. **Finite-lattice Case 2 `\eqref{est2}`**: `errata_est2_disproof` refutes the sign of
   `1 - exp(2 e1 t)`.
6. **Finite-lattice Case 3 `\eqref{estim3}`, `\eqref{estim3a}`, `\eqref{enes2}`**:
   `errata_estim3_l2_vs_chi_disproof`, `errata_estim3_boundary_equality_disproof`,
   `errata_estim3_upper_l2_disproof`, `errata_estim3a_factor_disproof`, and
   `errata_enes2_factor_disproof`.
7. **Plane-wave background `\eqref{ans2}`, polar reduction, `\eqref{ans9}`**:
   `errata_ans2_sign_disproof`, `errata_polar_dissipation_disproof`,
   `errata_polar_phase_disproof`, `errata_ans9_factor_disproof`.
8. **Bright and dark soliton parameter errata `\eqref{eq:one-soliton}`, `\eqref{eq:dark-soliton}`**:
   `errata_bright_omega_disproof` and `errata_dark_omega_speed_disproof`.
-/

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal

namespace Papers.arxiv_2303_02383

public section

/-! ## Public Test Profiles -/

/-- Alternating period-`4` discrete Fourier mode `n ↦ (-1)^{n.val}` on `ZMod 4 → ℂ`. -/
def altMode4 (n : ZMod 4) : ℂ := if n.val % 2 = 0 then 1 else -1

theorem altMode4_def :
    altMode4 = fun n : ZMod 4 ↦ if n.val % 2 = 0 then 1 else -1 := by rfl

@[simp]
theorem altMode4_apply (n : ZMod 4) :
    altMode4 n = if n.val % 2 = 0 then 1 else -1 := by rfl

/-- Literal bright soliton formula from `\eqref{eq:one-soliton}` (`ω = -2 cos α cosh β`). -/
def alBrightErrata (α β t : ℝ) (n : ℤ) : ℂ :=
  ((Real.sinh β /
      Real.cosh (β * ((n : ℝ) - (2 * β⁻¹ * Real.sin α * Real.sinh β) * t)) : ℝ) : ℂ) *
    Complex.exp (-I * ((-2 * Real.cos α * Real.cosh β : ℝ) * (t : ℂ) - (α : ℂ) * (n : ℂ)))

theorem alBrightErrata_def (α β t : ℝ) :
    alBrightErrata α β t = fun n : ℤ ↦
      ((Real.sinh β /
          Real.cosh (β * ((n : ℝ) - (2 * β⁻¹ * Real.sin α * Real.sinh β) * t)) : ℝ) : ℂ) *
        Complex.exp
          (-I * ((-2 * Real.cos α * Real.cosh β : ℝ) * (t : ℂ) - (α : ℂ) * (n : ℂ))) := by rfl

@[simp]
theorem alBrightErrata_apply (α β t : ℝ) (n : ℤ) :
    alBrightErrata α β t n =
      ((Real.sinh β /
          Real.cosh (β * ((n : ℝ) - (2 * β⁻¹ * Real.sin α * Real.sinh β) * t)) : ℝ) : ℂ) *
        Complex.exp
          (-I * ((-2 * Real.cos α * Real.cosh β : ℝ) * (t : ℂ) - (α : ℂ) * (n : ℂ))) := by rfl

/-- Literal dark soliton formula from `\eqref{eq:dark-soliton}`
(`ω = cos α sech β`, `c = -β⁻¹ sin α tanh β`). -/
def alDarkErrata (α β t : ℝ) (n : ℤ) : ℂ :=
  ((Real.tanh β *
      Real.tanh (β * ((n : ℝ) - (-β⁻¹ * Real.sin α * Real.tanh β) * t)) : ℝ) : ℂ) *
    Complex.exp (-I * (((Real.cos α * (Real.cosh β)⁻¹ : ℝ) : ℂ) * (t : ℂ) -
      (α : ℂ) * (n : ℂ)))

theorem alDarkErrata_def (α β t : ℝ) :
    alDarkErrata α β t = fun n : ℤ ↦
      ((Real.tanh β *
          Real.tanh (β * ((n : ℝ) - (-β⁻¹ * Real.sin α * Real.tanh β) * t)) : ℝ) : ℂ) *
        Complex.exp (-I * (((Real.cos α * (Real.cosh β)⁻¹ : ℝ) : ℂ) * (t : ℂ) -
          (α : ℂ) * (n : ℂ))) := by rfl

@[simp]
theorem alDarkErrata_apply (α β t : ℝ) (n : ℤ) :
    alDarkErrata α β t n =
      ((Real.tanh β *
          Real.tanh (β * ((n : ℝ) - (-β⁻¹ * Real.sin α * Real.tanh β) * t)) : ℝ) : ℂ) *
        Complex.exp (-I * (((Real.cos α * (Real.cosh β)⁻¹ : ℝ) : ℂ) * (t : ℂ) -
          (α : ℂ) * (n : ℂ))) := by rfl

/-! ## 0. Non-Vacuity Witnesses -/

private lemma norm_lp_single_one (n : ℤ) : ‖(lp.single 2 n (1 : ℂ) : ℓ²(ℤ, ℂ))‖ = 1 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖(lp.single 2 n (1 : ℂ) : ℓ²(ℤ, ℂ))‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum h2 (lp.single 2 n (1 : ℂ) : ℓ²(ℤ, ℂ))
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
    rw [h]
    have hsum : (fun m : ℤ ↦ ‖(lp.single 2 n (1 : ℂ) : ℓ²(ℤ, ℂ)) m‖ ^ 2) =
        fun m ↦ if m = n then (1 : ℝ) else 0 := by
      ext m
      rw [lp.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hsum, tsum_ite_eq]
  nlinarith [norm_nonneg (lp.single 2 n (1 : ℂ) : ℓ²(ℤ, ℂ))]

private lemma altMode4_ne_zero : altMode4 ≠ 0 := by
  intro h; have h0 : altMode4 0 = 0 := congrFun h 0; simp [altMode4_apply] at h0

private lemma altMode4_zero : altMode4 0 = 1 := by
  rw [altMode4_apply, show (0 : ZMod 4).val = 0 by decide]; simp

private lemma altMode4_one : altMode4 1 = -1 := by
  rw [altMode4_apply, show (1 : ZMod 4).val = 1 by decide]; simp

private lemma altMode4_two : altMode4 2 = 1 := by
  rw [altMode4_apply, show (2 : ZMod 4).val = 2 by decide]; simp

private lemma altMode4_three : altMode4 3 = -1 := by
  rw [altMode4_apply, show (3 : ZMod 4).val = 3 by decide]; simp

private lemma altMode4_norm_sq (n : ZMod 4) : ‖altMode4 n‖ ^ 2 = 1 := by
  rcases (show ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by decide) n with
    rfl | rfl | rfl | rfl
  · rw [altMode4_zero]; norm_num
  · rw [altMode4_one]; norm_num
  · rw [altMode4_two]; norm_num
  · rw [altMode4_three]; norm_num

private lemma sum_norm_sq_altMode4 : ∑ n : ZMod 4, ‖altMode4 n‖ ^ 2 = 4 := by
  simp only [altMode4_norm_sq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]
  norm_num

private lemma periodicChiAvg_altMode4 : periodicChiAvg 4 altMode4 = 1 := by
  rw [periodicChiAvg_def, sum_norm_sq_altMode4]; norm_num

/-- Non-vacuity of the DGL–AL inviscid limit `dgl_al_inviscid_limit_same_init` on nonzero `ℓ²`
initial data (`κ = -1`, `T_f = 1`, `C_ψ = 1`). -/
theorem nonvacuity_dgl_al_inviscid_limit :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ),
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ ψ₀ : ℓ²(ℤ, ℂ), ψ₀ ≠ 0 ∧ ‖ψ₀‖ ≤ 1 * ε ∧
          ∃ ψ u : ℝ → ℓ²(ℤ, ℂ),
            IsGlobalALSol (-1) ψ₀ ψ ∧
            IsDGLSolOn ε ε ε (-1) ψ₀ 1 u ∧
            ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - ψ t‖ ≤ C₁ * ε := by
  obtain ⟨ε₀, hε₀, C₁, hC₁, hlim⟩ :=
    dgl_al_inviscid_limit_same_init (-1) zero_lt_one zero_lt_one
  refine ⟨ε₀, hε₀, C₁, hC₁, fun {ε} hε hεlt ↦ ?_⟩
  let ψ₀ : ℓ²(ℤ, ℂ) := (ε / 2) • lp.single 2 (0 : ℤ) (1 : ℂ)
  have hnorm : ‖ψ₀‖ = ε / 2 := by
    dsimp only [ψ₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_lp_single_one, mul_one]
  have hψ₀_ne : ψ₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
  obtain ⟨ψ, hψ, _⟩ := al_global_wellPosedness_nonpos (by norm_num : (-1 : ℝ) ≤ 0) ψ₀
  have hεabs : |ε| ≤ ε := (abs_of_pos hε).le
  obtain ⟨u, hu, hclose⟩ := hlim hε hεlt hεabs hεabs hεabs hψ (by linarith)
  exact ⟨ψ₀, hψ₀_ne, by linarith, ψ, u, hψ, hu, hclose⟩

/-- Simultaneous non-vacuity of `fap_case1_periodic`, `fap_case2_periodic`, and
`fap_case3_periodic` on `N = 4` and `altMode4 ≠ 0`. -/
theorem nonvacuity_fap_regimes :
    altMode4 ≠ 0 ∧
    GlobalCase1Alt (periodicDglField 4 1 1 1 1) (periodicChiAvg 4) 1 1 altMode4 ∧
    GlobalCase2Alt (periodicDglField 4 (-1) 1 1 1) (periodicChiAvg 4) 1 1 altMode4 ∧
    FiniteTimeBlowUp (periodicDglField 4 4 1 (-1) 1) altMode4
      (riccatiBlowUpTime (4 - 4 * 1) 1 (periodicChiAvg 4 altMode4)) := by
  refine ⟨altMode4_ne_zero,
    fap_case1_periodic 4 1 zero_lt_one zero_lt_one zero_lt_one altMode4,
    fap_case2_periodic 4 1 zero_lt_one zero_lt_one zero_lt_one altMode4,
    fap_case3_periodic 4 1 zero_lt_one zero_lt_one altMode4_ne_zero ?_⟩
  rw [periodicChiAvg_altMode4]; norm_num

/-! ## 3. Finite-Lattice Norm Equivalence `\eqref{equi}` (L438) -/

/-- Disproof of the lower bound in `\eqref{equi}` (`‖U‖_{l^q} ≤ ‖U‖_{l^p}`): for `N = 2`,
`h = 1/4`, `p = 1`, `q = 2`, and `U = fun _ ↦ 1`, `‖U‖_{l^1} < ‖U‖_{l^2}`. -/
theorem errata_equi_lower_disproof :
    periodicLpNorm 2 (1 / 4) 1 (fun _ : ZMod 2 ↦ (1 : ℂ)) <
      periodicLpNorm 2 (1 / 4) 2 (fun _ : ZMod 2 ↦ (1 : ℂ)) := by
  rw [periodicLpNorm_def, periodicLpNorm_def]
  have hsum1 : ∑ _n : ZMod 2, ‖(1 : ℂ)‖ ^ (1 : ℝ) = 2 := by simp
  have hsum2 : ∑ _n : ZMod 2, ‖(1 : ℂ)‖ ^ (2 : ℝ) = 2 := by simp
  rw [hsum1, hsum2]
  have h1 : ((1 / 4 : ℝ) * 2) ^ (1 / (1 : ℝ)) = 1 / 2 := by norm_num
  have h2 : ((1 / 4 : ℝ) * 2) ^ (1 / (2 : ℝ)) = Real.sqrt (1 / 2) := by
    rw [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [h1, h2]
  nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- Disproof of the upper bound in `\eqref{equi}` (`‖U‖_{l^p} ≤ N^{(q-p)/(pq)} ‖U‖_{l^q}`):
for `N = 2`, `h = 4`, `p = 1`, `q = 2`, and `U = δ_0`, `2^{1/2} ‖U‖_{l^2} < ‖U‖_{l^1}`. -/
theorem errata_equi_upper_disproof :
    (2 : ℝ) ^ (((2 : ℝ) - 1) / (1 * 2)) *
        periodicLpNorm 2 4 2 (fun n : ZMod 2 ↦ if n = 0 then (1 : ℂ) else 0) <
      periodicLpNorm 2 4 1 (fun n : ZMod 2 ↦ if n = 0 then (1 : ℂ) else 0) := by
  rw [periodicLpNorm_def, periodicLpNorm_def]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum1 : ∑ n : ZMod 2, ‖if n = 0 then (1 : ℂ) else 0‖ ^ (1 : ℝ) = 1 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num
  have hsum2 : ∑ n : ZMod 2, ‖if n = 0 then (1 : ℂ) else 0‖ ^ (2 : ℝ) = 1 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num
  rw [hsum1, hsum2]
  have h41 : ((4 : ℝ) * 1) ^ (1 / (1 : ℝ)) = 4 := by norm_num
  have h42 : ((4 : ℝ) * 1) ^ (1 / (2 : ℝ)) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow : (2 : ℝ) ^ (((2 : ℝ) - 1) / (1 * 2)) = Real.sqrt 2 := by
    rw [show ((2 : ℝ) - 1) / (1 * 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [h41, h42, hpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 2 * 2 = Real.sqrt 8 by
      calc Real.sqrt 2 * 2 = Real.sqrt 2 * Real.sqrt (2 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 * 2 ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt 8 := by norm_num]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-! ## 4. Finite-Lattice Case 1 `\eqref{est1}` and `\eqref{feq3}` (L498–499, L531–532) -/

/-- Disproof of literal `\eqref{est1}` (L498–499) for `h`-weighted `periodicChiH`: at `N = 2`,
`h = 2`, `ε₁ = ε₂ = ε₃ = 1`, `κ = 0`, constant `u(t) ≡ 1` has `periodicChiH = 2 > 1 = ε₁/ε₃`
and violates the literal Bernoulli upper bound at `t = 1`. -/
theorem errata_est1_disproof :
    ∃ (u₀ : ZMod 2 → ℂ) (u : ℝ → ZMod 2 → ℂ),
      u₀ = (fun _ ↦ 1) ∧
      ODE.IsGlobalForwardODESol (periodicDglField 2 1 1 1 0) Set.univ u₀ u ∧
      (1 : ℝ) / 1 < periodicChiH 2 2 (u 1) ∧
      (1 : ℝ) / 1 < Filter.limsup (fun t ↦ periodicChiH 2 2 (u t)) atTop ∧
      (Real.exp (-2 * 1 * 1) / periodicChiH 2 2 u₀ +
        ((1 : ℝ) / 1) * (1 - Real.exp (-2 * 1 * 1)))⁻¹ < periodicChiH 2 2 (u 1) := by
  let u₀ : ZMod 2 → ℂ := fun _ ↦ 1
  let u : ℝ → ZMod 2 → ℂ := fun _ ↦ u₀
  have hfield : periodicDglField 2 1 1 1 0 u₀ = 0 := by
    ext n; simp only [periodicDglField_apply, u₀, Pi.zero_apply]; norm_num
  have hsol : ODE.IsGlobalForwardODESol (periodicDglField 2 1 1 1 0) Set.univ u₀ u := by
    refine ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    change HasDerivWithinAt u (periodicDglField 2 1 1 1 0 u₀) (Ici 0) t
    rw [hfield]; exact hasDerivWithinAt_const t (Ici 0) u₀
  have hchi : ∀ t : ℝ, periodicChiH 2 2 (u t) = 2 := fun t ↦ by
    rw [periodicChiH_def, periodicChiAvg_def]
    change 2 * ((∑ _n : ZMod 2, ‖(1 : ℂ)‖ ^ 2) / (2 : ℝ)) = 2
    simp
  have hlim : Filter.limsup (fun t ↦ periodicChiH 2 2 (u t)) atTop = 2 := by
    simp_rw [hchi]; exact limsup_const 2
  refine ⟨u₀, u, rfl, hsol, by rw [hchi 1]; norm_num, by rw [hlim]; norm_num, ?_⟩
  rw [hchi 1]
  have hexp_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_gt : 1 / 2 < Real.exp (-2 * 1 * 1) / 2 + 1 / 1 * (1 - Real.exp (-2 * 1 * 1)) := by
    rw [show (-2 * 1 * 1 : ℝ) = -2 by norm_num]; linarith
  calc (Real.exp (-2 * 1 * 1) / 2 + 1 / 1 * (1 - Real.exp (-2 * 1 * 1)))⁻¹
    _ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) hden_gt
    _ = 2 := by norm_num

/-! ## 5. Finite-Lattice Case 2 `\eqref{est2}` (L504) -/

/-- Disproof of literal `\eqref{est2}` (L504): at `N = 1`, `e1 = 1`, `ε₂ = 1`, `ε₃ = 1`, `κ = 0`,
`u₀ = fun _ ↦ 2`, the paper's sign `1 - exp(2 e1 t)` makes the denominator negative at `t = 1`
while `0 ≤ periodicChiAvg 1 (u 1)`. -/
theorem errata_est2_disproof :
    ∃ (u₀ : ZMod 1 → ℂ) (u : ℝ → ZMod 1 → ℂ),
      u₀ ≠ 0 ∧
      ODE.IsGlobalForwardODESol (periodicDglField 1 (-1) 1 1 0) Set.univ u₀ u ∧
      (Real.exp (2 * 1 * 1) / periodicChiAvg 1 u₀ +
        ((1 : ℝ) / 1) * (1 - Real.exp (2 * 1 * 1)))⁻¹ < 0 ∧
      0 ≤ periodicChiAvg 1 (u 1) := by
  let u₀ : ZMod 1 → ℂ := fun _ ↦ 2
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [u₀] at h
  have hchi0 : periodicChiAvg 1 u₀ = 4 := by
    rw [periodicChiAvg_def]; simp [u₀]; norm_num
  obtain ⟨u, hu, _⟩ := fap_case2_periodic 1 0 zero_lt_one zero_lt_one zero_lt_one u₀
  refine ⟨u₀, u, hu₀_ne, hu, ?_, periodicChiAvg_nonneg 1 (u 1)⟩
  rw [hchi0]
  have hexp_ge : 4 < Real.exp 2 := by
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg zero_le_one 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
      norm_num at hs; exact hs
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  rw [show (2 * 1 * 1 : ℝ) = 2 by norm_num]
  exact inv_lt_zero.mpr (by linarith)

/-! ## 6. `Theorem FAP` Case 3 (`\eqref{estim3}`, `\eqref{estim3a}`, `\eqref{enes2}`) -/

private lemma altMode4_laplacian (n : ZMod 4) :
    altMode4 (n + 1) - 2 * altMode4 n + altMode4 (n - 1) = -4 * altMode4 n := by
  rcases (show ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by decide) n with
    rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
      altMode4_one, altMode4_zero, altMode4_three]; norm_num
  · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
      altMode4_two, altMode4_one, altMode4_zero]; norm_num
  · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
      altMode4_three, altMode4_two, altMode4_one]; norm_num
  · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
      altMode4_zero, altMode4_three, altMode4_two]; norm_num

private lemma altMode4_radial_hasDerivWithinAt {ε₁ ε₂ e3 : ℝ} {r : ℝ → ℝ}
    {S : Set ℝ} {t : ℝ} (hr_nn : 0 ≤ r t)
    (hr_d : HasDerivWithinAt r ((ε₁ - 4 * ε₂) * r t + e3 * r t ^ 3) S t) :
    HasDerivWithinAt (fun τ ↦ ((r τ : ℂ) * Complex.exp (-4 * I * (τ : ℂ))) • altMode4)
      (periodicDglField 4 ε₁ ε₂ (-e3) 0
        (((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) • altMode4)) S t := by
  have hrc : HasDerivWithinAt (fun τ : ℝ ↦ (r τ : ℂ))
      ((((ε₁ - 4 * ε₂) * r t + e3 * r t ^ 3 : ℝ) : ℂ)) S t := hr_d.ofReal_comp
  have hexp_arg : HasDerivWithinAt (fun τ : ℝ ↦ -4 * I * (τ : ℂ)) (-4 * I) S t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      (hasDerivWithinAt_id t S).ofReal_comp.const_mul (-4 * I)
  have hexp : HasDerivWithinAt (fun τ : ℝ ↦ Complex.exp (-4 * I * (τ : ℂ)))
      (Complex.exp (-4 * I * (t : ℂ)) * (-4 * I)) S t := hexp_arg.cexp
  have hz : HasDerivWithinAt (fun τ ↦ (r τ : ℂ) * Complex.exp (-4 * I * (τ : ℂ)))
      (((((ε₁ - 4 * ε₂) * r t + e3 * r t ^ 3 : ℝ) : ℂ) - 4 * I * (r t : ℂ)) *
        Complex.exp (-4 * I * (t : ℂ))) S t :=
    (hrc.fun_mul hexp).congr_deriv (by ring)
  refine (hz.smul_const altMode4).congr_deriv ?_
  ext n
  simp only [Pi.smul_apply, smul_eq_mul, periodicDglField_apply]
  have hlap :
      ((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) * altMode4 (n + 1) -
        2 * (((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) * altMode4 n) +
        ((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) * altMode4 (n - 1) =
      ((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) * (-4 * altMode4 n) := by
    calc _ = ((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) *
              (altMode4 (n + 1) - 2 * altMode4 n + altMode4 (n - 1)) := by ring
      _ = ((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) * (-4 * altMode4 n) := by
            rw [altMode4_laplacian]
  have hnorm : ‖((r t : ℂ) * Complex.exp (-4 * I * (t : ℂ))) * altMode4 n‖ ^ 2 = r t ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
      show -4 * I * (t : ℂ) = ((-4 * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, altMode4_norm_sq, mul_one]
  rw [hlap, hnorm]
  push_cast; ring

/-- Disproof of `‖u₀‖_2^2` in `\eqref{estim3}` (L507–510): at `N = 4`, `u₀ = altMode4`,
`ε₁ = 2`, `ε₂ = 1`, `e3 = 1`, `κ = 0`, `ε₁ = 2 > 0 = 4 ε₂ - e3 ‖u₀‖_2^2`, yet a global
solution exists on `[0, ∞)`. -/
theorem errata_estim3_l2_vs_chi_disproof :
    4 * (1 : ℝ) - 1 * (∑ n : ZMod 4, ‖altMode4 n‖ ^ 2) < 2 ∧
    ∃ u : ℝ → ZMod 4 → ℂ,
      ODE.IsGlobalForwardODESol (periodicDglField 4 2 1 (-1) 0) Set.univ altMode4 u := by
  refine ⟨by rw [sum_norm_sq_altMode4]; norm_num, ?_⟩
  let y : ℝ → ℝ := fun τ ↦ 2 / (1 + Real.exp (4 * τ))
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (y τ)
  let u : ℝ → ZMod 4 → ℂ := fun τ ↦
    ((r τ : ℂ) * Complex.exp (-4 * I * (τ : ℂ))) • altMode4
  have hy_pos : ∀ τ : ℝ, 0 < y τ := fun τ ↦ div_pos (by norm_num) (by positivity)
  have hr_pos : ∀ τ : ℝ, 0 < r τ := fun τ ↦ Real.sqrt_pos.mpr (hy_pos τ)
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r ((2 - 4 * 1) * r τ + 1 * r τ ^ 3) τ := fun τ ↦ by
    have he := HasDerivAt.exp ((hasDerivAt_id' τ).const_mul (4 : ℝ))
    have hden : 1 + Real.exp (4 * τ) ≠ 0 := by positivity
    have hy' : HasDerivAt y (-4 * y τ + 2 * y τ ^ 2) τ := by
      refine ((hasDerivAt_const τ (2 : ℝ)).fun_div
        ((hasDerivAt_const τ (1 : ℝ)).fun_add (by simpa using he)) hden).congr_deriv ?_
      dsimp only [y]; field_simp [hden]; ring
    refine (hy'.sqrt (hy_pos τ).ne').congr_deriv ?_
    have hrsq : r τ ^ 2 = y τ := Real.sq_sqrt (hy_pos τ).le
    have hr3 : r τ ^ 3 = y τ * r τ := by rw [pow_succ, hrsq]
    rw [hr3]
    change (-4 * y τ + 2 * y τ ^ 2) / (2 * r τ) = (2 - 4 * 1) * r τ + 1 * (y τ * r τ)
    field_simp [(hr_pos τ).ne']; rw [← hrsq]; ring
  refine ⟨u, ?_, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
  · ext n
    simp only [u, y, r, mul_zero, Real.exp_zero, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_zero, Complex.exp_zero]
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one, one_mul,
      one_mul]
  · exact altMode4_radial_hasDerivWithinAt (hr_pos t).le (hr_deriv t).hasDerivWithinAt

/-- Disproof of boundary equality `ε₁ ≥ ε₁^{crit}` and `u₀ = 0` in `\eqref{estim3}` (L507–510):
both `(u₀ = altMode4, ε₁ = 3)` and `(u₀ = 0, ε₁ = 4)` satisfy `ε₁ = 4 ε₂ - e3 χ(0)` yet have
global forward solutions. -/
theorem errata_estim3_boundary_equality_disproof :
    ((3 : ℝ) = 4 * 1 - 1 * periodicChiAvg 4 altMode4 ∧
      altMode4 ≠ 0 ∧
      ∃ u : ℝ → ZMod 4 → ℂ,
        ODE.IsGlobalForwardODESol (periodicDglField 4 3 1 (-1) 0) Set.univ altMode4 u) ∧
    ((4 : ℝ) = 4 * 1 - 1 * periodicChiAvg 4 (0 : ZMod 4 → ℂ) ∧
      ODE.IsGlobalForwardODESol (periodicDglField 4 4 1 (-1) 0) Set.univ
        (0 : ZMod 4 → ℂ) 0) := by
  refine ⟨⟨by rw [periodicChiAvg_altMode4]; norm_num, altMode4_ne_zero, ?_⟩,
    ⟨by rw [periodicChiAvg_def]; simp, ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩⟩⟩
  · let u : ℝ → ZMod 4 → ℂ := fun τ ↦ Complex.exp (-4 * I * (τ : ℂ)) • altMode4
    refine ⟨u, ?_, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    · ext n; simp [u]
    · have hr : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) ((3 - 4 * 1) * 1 + 1 * (1 : ℝ) ^ 3)
          (Ici 0) t := by
        convert hasDerivWithinAt_const t (Ici 0) (1 : ℝ) using 1; norm_num
      simpa only [u, Complex.ofReal_one, one_mul] using
        altMode4_radial_hasDerivWithinAt zero_le_one hr
  · simp only [Pi.zero_apply, periodicDglField_zero]
    exact hasDerivWithinAt_const t (Ici 0) (0 : ZMod 4 → ℂ)

/-- Disproof of the `‖u₀‖_2^2` blow-up time upper bound in `\eqref{estim3}` (L510): at `N = 4`,
`u₀ = altMode4`, `ε₁ = 5`, `ε₂ = 1`, `e3 = 1`, `κ = 0`, a local solution exists up to
`(1/2) log(3/2) > (1/2) log(5/4)`. -/
theorem errata_estim3_upper_l2_disproof :
    ∃ (T : ℝ) (u : ℝ → ZMod 4 → ℂ),
      (1 / (2 * ((5 : ℝ) - 4 * 1))) *
          Real.log (1 + (5 - 4 * 1) / (1 * ∑ n : ZMod 4, ‖altMode4 n‖ ^ 2)) < T ∧
      ODE.IsLocalForwardODESol (periodicDglField 4 5 1 (-1) 0) Set.univ altMode4 T u := by
  let T : ℝ := (1 / 2 : ℝ) * Real.log (3 / 2)
  have hT_pos : 0 ≤ T := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  let y : ℝ → ℝ := fun τ ↦ Real.exp (2 * τ) / (2 - Real.exp (2 * τ))
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (y τ)
  let u : ℝ → ZMod 4 → ℂ := fun τ ↦
    ((r τ : ℂ) * Complex.exp (-4 * I * (τ : ℂ))) • altMode4
  have hden_pos : ∀ τ ∈ Icc 0 T, 0 < 2 - Real.exp (2 * τ) := fun τ hτ ↦ by
    have h2τ : 2 * τ ≤ Real.log (3 / 2) := by dsimp only [T] at hτ; linarith [hτ.2]
    have hexp : Real.exp (2 * τ) ≤ 3 / 2 :=
      (Real.exp_le_exp.mpr h2τ).trans_eq (Real.exp_log (by norm_num))
    linarith
  have hy_pos : ∀ τ ∈ Icc 0 T, 0 < y τ := fun τ hτ ↦ div_pos (Real.exp_pos _) (hden_pos τ hτ)
  have hr_pos : ∀ τ ∈ Icc 0 T, 0 < r τ := fun τ hτ ↦ Real.sqrt_pos.mpr (hy_pos τ hτ)
  refine ⟨T, u, ?_, hT_pos, ?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  · rw [sum_norm_sq_altMode4, show (1 : ℝ) / (2 * ((5 : ℝ) - 4 * 1)) = 1 / 2 by norm_num,
      show 1 + ((5 : ℝ) - 4 * 1) / (1 * 4) = 5 / 4 by norm_num]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  · ext n
    simp only [u, y, r, mul_zero, Real.exp_zero, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_zero, Complex.exp_zero]
    rw [show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one, one_mul,
      one_mul]
  · have hden_ne : 2 - Real.exp (2 * t) ≠ 0 := (hden_pos t ht).ne'
    have h1 : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (Real.exp (2 * t) * 2) t := by
      simpa using HasDerivAt.exp ((hasDerivAt_id' t).const_mul (2 : ℝ))
    have h2 : HasDerivAt (fun τ ↦ 2 - Real.exp (2 * τ)) (-(Real.exp (2 * t) * 2)) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub h1
    have hy' : HasDerivAt y (2 * y t + 2 * y t ^ 2) t := by
      refine (h1.fun_div h2 hden_ne).congr_deriv ?_
      dsimp only [y]; field_simp [hden_ne]; ring
    have hr' : HasDerivAt r ((5 - 4 * 1) * r t + 1 * r t ^ 3) t := by
      refine (hy'.sqrt (hy_pos t ht).ne').congr_deriv ?_
      have hrsq : r t ^ 2 = y t := Real.sq_sqrt (hy_pos t ht).le
      have hr3 : r t ^ 3 = y t * r t := by rw [pow_succ, hrsq]
      rw [hr3]
      change (2 * y t + 2 * y t ^ 2) / (2 * r t) = (5 - 4 * 1) * r t + 1 * (y t * r t)
      field_simp [(hr_pos t ht).ne']; rw [← hrsq]; ring
    exact altMode4_radial_hasDerivWithinAt (hr_pos t ht).le hr'.hasDerivWithinAt

private lemma inv_one_sub_two_sqrt_hasDerivAt {t : ℝ} (ht : 0 < 1 - 2 * t) :
    HasDerivAt (fun τ ↦ Real.sqrt (1 - 2 * τ)⁻¹) ((Real.sqrt (1 - 2 * t)⁻¹) ^ 3) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * τ) (-2 : ℝ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (2 : ℝ))
  have hy' : HasDerivAt (fun τ ↦ (1 - 2 * τ)⁻¹) (2 * ((1 - 2 * t)⁻¹) ^ 2) t := by
    refine (hlin.inv ht.ne').congr_deriv ?_; field_simp [ht.ne']
  have hrsq : Real.sqrt (1 - 2 * t)⁻¹ ^ 2 = (1 - 2 * t)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
  have hrpos : 0 < Real.sqrt (1 - 2 * t)⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr ht)
  refine (hy'.sqrt (inv_pos.mpr ht).ne').congr_deriv ?_
  rw [show Real.sqrt (1 - 2 * t)⁻¹ ^ 3 = (1 - 2 * t)⁻¹ * Real.sqrt (1 - 2 * t)⁻¹ by
    rw [pow_succ, hrsq]]
  field_simp [hrpos.ne']; simp only [one_div] at *; rw [hrsq]; field_simp [ht.ne']

/-- Disproof of the factor `1` vs `1/2` and `‖u₀‖_2^2` in `\eqref{estim3a}` (L513): at `N = 4`,
`u₀ = altMode4`, `ε₁ = 4`, `ε₂ = 1`, `e3 = 1`, `κ = 0`, a local solution exists on `[0, 3/8]`,
exceeding `1 / (1 * ∑ ‖u₀ n‖^2) = 1/4`. -/
theorem errata_estim3a_factor_disproof :
    ∃ (T : ℝ) (u : ℝ → ZMod 4 → ℂ),
      1 / (1 * ∑ n : ZMod 4, ‖altMode4 n‖ ^ 2) < T ∧
      ODE.IsLocalForwardODESol (periodicDglField 4 4 1 (-1) 0) Set.univ altMode4 T u := by
  let T : ℝ := 3 / 8
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (1 - 2 * τ)⁻¹
  let u : ℝ → ZMod 4 → ℂ := fun τ ↦ ((r τ : ℂ) * Complex.exp (-4 * I * (τ : ℂ))) • altMode4
  have h1m : ∀ τ ∈ Icc 0 T, 0 < 1 - 2 * τ := fun τ hτ ↦ by dsimp only [T] at hτ; linarith [hτ.2]
  refine ⟨T, u, by rw [sum_norm_sq_altMode4]; dsimp only [T]; norm_num,
    by dsimp only [T]; norm_num, ?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  · ext n
    simp only [u, r, mul_zero, sub_zero, inv_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, Complex.exp_zero, Pi.smul_apply, smul_eq_mul]
  · have hr' : HasDerivAt r ((4 - 4 * 1) * r t + 1 * r t ^ 3) t := by
      convert inv_one_sub_two_sqrt_hasDerivAt (h1m t ht) using 1; ring
    exact altMode4_radial_hasDerivWithinAt (Real.sqrt_nonneg _) hr'.hasDerivWithinAt

/-- Disproof of the factor `1` vs `1/2` in `\eqref{enes2}` (L578): at `N = 4`, `u₀ = 1`,
`ε₁ = ε₂ = κ = 0`, `e3 = 1`, the spatially homogeneous solution exists on `[0, 3/8]`, exceeding
`1 / (1 * ∑ ‖u₀ n‖^2) = 1/4`. -/
theorem errata_enes2_factor_disproof :
    ∃ (T : ℝ) (u : ℝ → ZMod 4 → ℂ),
      1 / (1 * ∑ _n : ZMod 4, ‖(1 : ℂ)‖ ^ 2) < T ∧
      ODE.IsLocalForwardODESol (periodicDglField 4 0 0 (-1) 0) Set.univ (fun _ ↦ 1) T u := by
  let T : ℝ := 3 / 8
  let r : ℝ → ℝ := fun τ ↦ Real.sqrt (1 - 2 * τ)⁻¹
  let u : ℝ → ZMod 4 → ℂ := fun τ _ ↦ (r τ : ℂ)
  have h1m : ∀ τ ∈ Icc 0 T, 0 < 1 - 2 * τ := fun τ hτ ↦ by dsimp only [T] at hτ; linarith [hτ.2]
  have hsum : ∑ _n : ZMod 4, ‖(1 : ℂ)‖ ^ 2 = 4 := by
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
    norm_num
  refine ⟨T, u, by rw [hsum]; dsimp only [T]; norm_num,
    by dsimp only [T]; norm_num, ?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  · ext n; simp only [u, r, mul_zero, sub_zero, inv_one, Real.sqrt_one, Complex.ofReal_one]
  · have hrc : HasDerivWithinAt (fun τ ↦ (r τ : ℂ)) ((r t ^ 3 : ℝ) : ℂ) (Icc 0 T) t :=
      (inv_one_sub_two_sqrt_hasDerivAt (h1m t ht)).hasDerivWithinAt.ofReal_comp
    have hpi : HasDerivWithinAt u (fun _ : ZMod 4 ↦ ((r t ^ 3 : ℝ) : ℂ)) (Icc 0 T) t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt,
        show ContinuousLinearMap.toSpanSingleton ℝ (fun _ : ZMod 4 ↦ ((r t ^ 3 : ℝ) : ℂ)) =
          ContinuousLinearMap.pi fun _ : ZMod 4 ↦
            ContinuousLinearMap.toSpanSingleton ℝ ((r t ^ 3 : ℝ) : ℂ) by ext c; simp,
        hasFDerivWithinAt_pi]
      intro _; rw [← hasDerivWithinAt_iff_hasFDerivWithinAt]; exact hrc
    refine hpi.congr_deriv ?_
    ext n; have hr_nn : 0 ≤ r t := Real.sqrt_nonneg _
    simp only [periodicDglField_apply, u, Complex.norm_real, Real.norm_of_nonneg hr_nn]
    push_cast; ring

/-! ## 7. Plane-Wave Background Errata (`\eqref{ans2}`, Polar Reduction, `\eqref{ans9}`) -/

/-- Disproof of the literal sign of `Λ` in `\eqref{ans2}` (L606–608): at `N = 4`, `L = 2`,
`k = 1`, `ε₁ = ε₂ = ε₃ = κ = 0`, the paper's `Φ(t) = exp(2 I t)` solves `i Φ' = Λ_paper Φ`
with `Λ_paper = -2`, yet fails `planeWaveAnsatz` solving `periodicDglField 4 0 0 0 0` at `t = 0`. -/
theorem errata_ans2_sign_disproof :
    let Λ_paper : ℂ :=
      4 * (I * (0 : ℂ) - 1) * (((Real.sin (Real.pi * 1 / 4)) ^ 2 : ℝ) : ℂ)
    let Φ : ℝ → ℂ := fun t ↦ Complex.exp (2 * I * (t : ℂ))
    (∀ t : ℝ, HasDerivAt Φ (2 * I * Φ t) t ∧ I * (2 * I * Φ t) = Λ_paper * Φ t) ∧
    ¬ HasDerivAt (planeWaveAnsatz 4 2 1 Φ)
      (periodicDglField 4 0 0 0 0 (planeWaveAnsatz 4 2 1 Φ 0)) 0 := by
  intro Λ_paper Φ
  have hsin : Real.sin (Real.pi * 1 / 4) ^ 2 = 1 / 2 := by
    rw [mul_one, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hΛ : Λ_paper = -2 := by dsimp only [Λ_paper]; rw [hsin]; push_cast; ring
  have hd : ∀ t : ℝ, HasDerivAt Φ (2 * I * Φ t) t := fun t ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ 2 * I * (τ : ℂ)) (2 * I) t := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (2 * I)
    simpa only [Φ, mul_comm (Complex.exp _)] using harg.cexp
  refine ⟨fun t ↦ ⟨hd t, ?_⟩, fun hsol ↦ ?_⟩
  · rw [hΛ]; calc I * (2 * I * Φ t) = 2 * (I * I) * Φ t := by ring
      _ = -2 * Φ t := by rw [Complex.I_mul_I]; ring
  · have hproj : HasDerivAt (fun τ ↦ planeWaveAnsatz 4 2 1 Φ τ 0)
        (periodicDglField 4 0 0 0 0 (planeWaveAnsatz 4 2 1 Φ 0) 0) 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (0 : ZMod 4)).hasFDerivAt.comp_hasDerivAt 0 hsol
    set p0 : ℝ := planeWavePhase 4 2 1 0
    set p1 : ℝ := planeWavePhase 4 2 1 1
    set p3 : ℝ := planeWavePhase 4 2 1 (-1)
    set E0 : ℂ := Complex.exp (I * (p0 : ℂ))
    have hfn : (fun τ ↦ planeWaveAnsatz 4 2 1 Φ τ 0) = fun τ ↦ Φ τ * E0 := by
      ext τ; exact planeWaveAnsatz_def 4 2 1 Φ τ 0
    have hd_calc : HasDerivAt (fun τ ↦ planeWaveAnsatz 4 2 1 Φ τ 0) ((2 * I * Φ 0) * E0) 0 := by
      rw [hfn]; exact (hd 0).mul_const E0
    have heq := hd_calc.unique hproj
    rw [periodicDglField_apply] at heq
    simp only [planeWaveAnsatz_def, Complex.ofReal_zero, zero_mul, zero_add, zero_sub, add_zero,
      mul_zero, sub_zero] at heq
    have hΦ0 : Φ 0 = 1 := by simp [Φ]
    rw [hΦ0, one_mul, mul_one] at heq
    have hI : 2 * E0 = Complex.exp (I * (p1 : ℂ)) - 2 * E0 + Complex.exp (I * (p3 : ℂ)) :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination heq)
    have hdiv : (2 : ℂ) = Complex.exp (I * ((p1 - p0 : ℝ) : ℂ)) - 2 +
        Complex.exp (I * ((p3 - p0 : ℝ) : ℂ)) := by
      have he0 : E0 * Complex.exp (-I * (p0 : ℂ)) = 1 := by
        dsimp only [E0]; rw [← Complex.exp_add]; simp
      have he1 : Complex.exp (I * (p1 : ℂ)) * Complex.exp (-I * (p0 : ℂ)) =
          Complex.exp (I * ((p1 - p0 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he3 : Complex.exp (I * (p3 : ℂ)) * Complex.exp (-I * (p0 : ℂ)) =
          Complex.exp (I * ((p3 - p0 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (2 : ℂ) = (2 * E0) * Complex.exp (-I * (p0 : ℂ)) := by rw [mul_assoc, he0, mul_one]
        _ = (Complex.exp (I * (p1 : ℂ)) - 2 * E0 + Complex.exp (I * (p3 : ℂ))) *
              Complex.exp (-I * (p0 : ℂ)) := by nth_rw 1 [hI]
        _ = Complex.exp (I * (p1 : ℂ)) * Complex.exp (-I * (p0 : ℂ)) -
              2 * (E0 * Complex.exp (-I * (p0 : ℂ))) +
              Complex.exp (I * (p3 : ℂ)) * Complex.exp (-I * (p0 : ℂ)) := by ring
        _ = Complex.exp (I * ((p1 - p0 : ℝ) : ℂ)) - 2 +
              Complex.exp (I * ((p3 - p0 : ℝ) : ℂ)) := by rw [he0, he1, he3, mul_one]
    have hre := congrArg Complex.re hdiv
    have hcos : ∀ x : ℝ, (Complex.exp (I * (x : ℂ))).re = Real.cos x := fun x ↦ by
      rw [show I * (x : ℂ) = (x : ℂ) * I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    simp only [Complex.re_ofNat, Complex.add_re, Complex.sub_re, hcos] at hre
    linarith [Real.cos_le_one (p1 - p0), Real.cos_le_one (p3 - p0)]

/-- Disproof of unqualified polar reduction `\eqref{ans4}` (`φ' = 0` when `ε₁ = ε₃ = 0`, L626):
for `N = 4`, `L = 2`, `k = 1`, `ε₁ = 0`, `ε₂ = 1`, `ε₃ = 0`, `κ = 0`, `Φ(t) = exp((-2 - 2 I) t)`
solves `periodicDglField` via `planeWaveAnsatz`, yet `‖Φ 1‖ = exp(-2) ≠ 1 = ‖Φ 0‖`. -/
theorem errata_polar_dissipation_disproof :
    ∃ Φ : ℝ → ℂ,
      (∀ t : ℝ, HasDerivAt (planeWaveAnsatz 4 2 1 Φ)
        (periodicDglField 4 0 1 0 0 (planeWaveAnsatz 4 2 1 Φ t)) t) ∧
      ‖Φ 0‖ = 1 ∧ ‖Φ 1‖ = Real.exp (-2) ∧ ‖Φ 1‖ ≠ ‖Φ 0‖ := by
  let Φ : ℝ → ℂ := fun t ↦ Complex.exp ((-2 - 2 * I) * (t : ℂ))
  have hdΦ : ∀ t : ℝ, HasDerivAt Φ ((-2 - 2 * I) * Φ t) t := fun t ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ (-2 - 2 * I) * (τ : ℂ)) (-2 - 2 * I) t := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (-2 - 2 * I)
    simpa only [Φ, mul_comm (Complex.exp _)] using harg.cexp
  refine ⟨Φ, fun t ↦ ?_, by simp [Φ], ?_, ?_⟩
  · rw [planeWaveAnsatz_hasDerivAt_iff 4 (by norm_num) 1 0 1 0 0 Φ t]
    exact (hdΦ t).congr_deriv (by
      have hsf : planeWaveScalarField 4 1 0 1 0 0 (Φ t) = (-2 - 2 * I) * Φ t := by
        rw [planeWaveScalarField_def, planeWaveLambda_def]
        simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, Real.sin_pi_div_four, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        calc _ = (2 * I ^ 2 - 2 * I) * Φ t := by push_cast; ring
          _ = (-2 - 2 * I) * Φ t := by rw [Complex.I_sq]; ring
      exact hsf.symm)
  · dsimp only [Φ]; rw [Complex.ofReal_one, mul_one, Complex.norm_exp]; simp
  · rw [show ‖Φ 0‖ = 1 by simp [Φ], show ‖Φ 1‖ = Real.exp (-2) by
      dsimp only [Φ]; rw [Complex.ofReal_one, mul_one, Complex.norm_exp]; simp]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne

/-- Disproof of the literal polar phase ODE `θ' = φ²` (L621): with `ε₁ = ε₂ = ε₃ = 0` and
`κ ≠ -1`, `b(t) = φ(t) exp(i θ(t))` with `φ ≡ 1` and `θ(t) = t` satisfies `θ' = φ²` and
`\eqref{ans4}`, yet fails `\eqref{ans3}` (`b'(t) = ε₁ b - (ε₃ + i κ) ‖b‖² b`) at `t = 0`. -/
theorem errata_polar_phase_disproof {κ : ℝ} (hκ : κ ≠ -1) :
    let φ : ℝ → ℝ := fun _ ↦ 1
    let θ : ℝ → ℝ := id
    let b : ℝ → ℂ := fun t ↦ (φ t : ℂ) * Complex.exp (I * (θ t : ℂ))
    (∀ t : ℝ, HasDerivAt θ (φ t ^ 2) t ∧ HasDerivAt φ (0 * φ t - 0 * φ t ^ 3) t) ∧
    ¬ HasDerivAt b ((0 : ℂ) * b 0 - ((0 : ℂ) + I * (κ : ℂ)) * (((‖b 0‖ ^ 2 : ℝ) : ℂ) * b 0)) 0 := by
  intro φ θ b
  refine ⟨fun t ↦ ⟨by simpa [θ, φ] using hasDerivAt_id t, by
    simpa [φ] using hasDerivAt_const t (1 : ℝ)⟩, fun hb ↦ ?_⟩
  have harg : HasDerivAt (fun τ : ℝ ↦ I * (τ : ℂ)) I 0 := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      (hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul I
  have hd_calc : HasDerivAt b I 0 := by
    have hfn : b = fun τ : ℝ ↦ Complex.exp (I * (τ : ℂ)) := by
      ext τ; simp [b, φ, θ]
    rw [hfn]
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using harg.cexp
  have heq := hd_calc.unique hb
  have hb0 : b 0 = 1 := by simp [b, φ, θ]
  rw [hb0, norm_one, one_pow, Complex.ofReal_one, zero_mul, zero_add, zero_sub, one_mul,
    mul_one] at heq
  have h1 : (1 : ℝ) = -κ := by
    apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
    calc ((1 : ℝ) : ℂ) * I = I := by simp
      _ = -(I * (κ : ℂ)) := heq
      _ = ((-κ : ℝ) : ℂ) * I := by push_cast; ring
  exact hκ (by linarith)

/-- Disproof of the missing factor `2` in `\eqref{ans9}` (L662): at `ε₁ = 0`, `e3 = 1`,
`φ₀ = 1`, `backgroundAmpSq 0 (-1) 1` blows up at `1 / 2 < 1 = 1 / (e3 * φ₀^2)`. -/
theorem errata_ans9_factor_disproof :
    (1 / 2 : ℝ) < 1 / (1 * (1 : ℝ) ^ 2) ∧
    Tendsto (backgroundAmpSq 0 (-1) 1) (𝓝[<] (1 / 2)) atTop := by
  refine ⟨by norm_num, ?_⟩
  have h := backgroundAmpSq_tendsto_atTop (ε₁ := 0) (e3 := 1) (φ₀ := 1)
    zero_lt_one one_ne_zero (by norm_num)
  have hT : riccatiBlowUpTime 0 1 ((1 : ℝ) ^ 2) = 1 / 2 := by rw [riccatiBlowUpTime_def]; norm_num
  rwa [hT] at h

/-! ## 8. Soliton Parameter Errata (`\eqref{eq:one-soliton}`, `\eqref{eq:dark-soliton}`) -/

private lemma cosh_ge_exp_abs_half (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]

private lemma memℓp_alBrightErrata_zero_one (t : ℝ) : Memℓp (alBrightErrata 0 1 t) 2 := by
  refine memℓp_gen ?_
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg zero_le_one 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs; norm_num at hs; exact hs
  have hgeom : Summable (fun k : ℕ ↦ (2 * Real.sinh 1) ^ 2 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hbd : ∀ n : ℤ, ‖alBrightErrata 0 1 t n‖ ^ (2 : ℝ) ≤
      (2 * Real.sinh 1) ^ 2 * (1 / 4 : ℝ) ^ n.natAbs := fun n ↦ by
    rw [alBrightErrata_apply, Real.rpow_two, norm_mul, Complex.norm_real]
    simp only [Real.sin_zero, mul_zero, zero_mul, sub_zero, Real.cos_zero, one_mul,
      Complex.ofReal_zero]
    rw [show -I * ((-2 * 1 * Real.cosh 1 : ℝ) * (t : ℂ)) =
        ((2 * Real.cosh 1 * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (div_nonneg (Real.sinh_pos_iff.mpr zero_lt_one).le
        (Real.cosh_pos _).le)]
    have hcosh : Real.exp |(n : ℝ)| / 2 ≤ Real.cosh (n : ℝ) := cosh_ge_exp_abs_half _
    have hexp_n : (2 : ℝ) ^ n.natAbs ≤ Real.exp |(n : ℝ)| := by
      have habs : |(n : ℝ)| = (n.natAbs : ℝ) * 1 := by
        rw [mul_one, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) hexp1 n.natAbs
    have hdiv : Real.sinh 1 / Real.cosh (n : ℝ) ≤ 2 * Real.sinh 1 / (2 : ℝ) ^ n.natAbs := by
      have hden_le : (2 : ℝ) ^ n.natAbs / 2 ≤ Real.cosh (n : ℝ) := by linarith
      calc Real.sinh 1 / Real.cosh (n : ℝ)
        _ ≤ Real.sinh 1 / ((2 : ℝ) ^ n.natAbs / 2) :=
            div_le_div_of_nonneg_left (Real.sinh_pos_iff.mpr zero_lt_one).le
              (by positivity) hden_le
        _ = 2 * Real.sinh 1 / (2 : ℝ) ^ n.natAbs := by ring
    have hsq : (Real.sinh 1 / Real.cosh (n : ℝ)) ^ 2 ≤
        (2 * Real.sinh 1 / (2 : ℝ) ^ n.natAbs) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.sinh_pos_iff.mpr zero_lt_one).le
        (Real.cosh_pos _).le) hdiv 2
    refine hsq.trans_eq ?_
    rw [div_pow, ← pow_mul, mul_comm n.natAbs 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      div_eq_mul_inv, ← inv_pow, one_div]
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hbd ?_
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hgeom, by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hgeom⟩

/-- Disproof of the missing `+ 2` shift in `\eqref{eq:one-soliton}` (`ω = -2 cos α cosh β`, L725):
at `κ = -1`, `α = 0`, `β = 1`, `alBrightErrata 0 1` defines a curve in `ℓ²(ℤ, ℂ)` failing the AL
ODE at `t = 0`, `n = 0`. -/
theorem errata_bright_omega_disproof :
    ∃ ψ : ℝ → ℓ²(ℤ, ℂ),
      (∀ (t : ℝ) (n : ℤ), ψ t n = alBrightErrata 0 1 t n) ∧
      ¬ HasDerivAt (fun τ ↦ ψ τ 0) (alField (-1) (ψ 0) 0) 0 ∧
      ¬ HasDerivAt ψ (alField (-1) (ψ 0)) 0 := by
  let ψ : ℝ → ℓ²(ℤ, ℂ) := fun t ↦ ⟨alBrightErrata 0 1 t, memℓp_alBrightErrata_zero_one t⟩
  have hpt : ∀ (t : ℝ) (n : ℤ), ψ t n = alBrightErrata 0 1 t n := fun _ _ ↦ rfl
  have h0 : ¬ HasDerivAt (fun τ ↦ ψ τ 0) (alField (-1) (ψ 0) 0) 0 := by
    intro hd
    have hfn : (fun τ ↦ ψ τ 0) =
        fun τ : ℝ ↦ ((Real.sinh 1 : ℝ) : ℂ) * Complex.exp (2 * I * Real.cosh 1 * (τ : ℂ)) := by
      ext τ; rw [hpt, alBrightErrata_apply]
      simp only [Int.cast_zero, Real.sin_zero, mul_zero, zero_mul, sub_zero, Real.cosh_zero,
        div_one, Real.cos_zero, mul_one, Complex.ofReal_zero]
      congr 2; push_cast; ring
    have hd_calc : HasDerivAt (fun τ ↦ ψ τ 0)
        (((Real.sinh 1 : ℝ) : ℂ) * (2 * I * Real.cosh 1)) 0 := by
      rw [hfn]
      have harg : HasDerivAt (fun τ : ℝ ↦ 2 * I * (Real.cosh 1 : ℂ) * (τ : ℂ))
          (2 * I * Real.cosh 1) 0 := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          (hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (2 * I * Real.cosh 1)
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one] using
        harg.cexp.const_mul ((Real.sinh 1 : ℝ) : ℂ)
    have heq := hd_calc.unique hd
    rw [alField_apply] at heq
    simp only [hpt, alBrightErrata_apply, Complex.ofReal_zero, mul_zero, sub_zero,
      Complex.exp_zero, mul_one, Real.sin_zero, zero_mul, Int.cast_zero, Real.cosh_zero, div_one,
      one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_mul] at heq
    have hnorm : ‖((Real.sinh 1 : ℝ) : ℂ)‖ ^ 2 = Real.sinh 1 ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sinh_pos_iff.mpr zero_lt_one).le]
    rw [hnorm, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
      Int.cast_one, Int.cast_neg, Real.cosh_neg] at heq
    have him : 2 * Real.sinh 1 * Real.cosh 1 =
        2 * (Real.sinh 1 / Real.cosh 1) - 2 * Real.sinh 1 +
          2 * (Real.sinh 1 / Real.cosh 1) * Real.sinh 1 ^ 2 := by
      apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
      calc ((2 * Real.sinh 1 * Real.cosh 1 : ℝ) : ℂ) * I
        _ = ((Real.sinh 1 : ℝ) : ℂ) * (2 * I * Real.cosh 1) := by push_cast; ring
        _ = _ := heq
        _ = ((2 * (Real.sinh 1 / Real.cosh 1) - 2 * Real.sinh 1 +
              2 * (Real.sinh 1 / Real.cosh 1) * Real.sinh 1 ^ 2 : ℝ) : ℂ) * I := by
            push_cast; ring
    have hcosh_ne : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
    have hsq : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
    field_simp [hcosh_ne] at him
    linarith [Real.cosh_pos 1]
  refine ⟨ψ, hpt, h0, fun hd ↦ h0 ?_⟩
  exact ((lp.evalCLM (𝕜 := ℂ) (fun _ : ℤ ↦ ℂ) 2 0).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt 0 hd

private lemma cosh_one_gt_three_halves : (3 / 2 : ℝ) ≤ Real.cosh 1 := by
  have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg zero_le_one 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hs
    norm_num at hs; exact hs
  rw [Real.cosh_eq, Real.exp_neg]
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiff : (Real.exp 1 + (Real.exp 1)⁻¹) - (8 / 3 + 3 / 8) =
      (Real.exp 1 - 8 / 3) * (1 - 3 / (8 * Real.exp 1)) := by field_simp [h1.ne']; ring
  have hnn : 0 ≤ (Real.exp 1 - 8 / 3) * (1 - 3 / (8 * Real.exp 1)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
  linarith

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
  have hfn : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

/-- Disproof of the literal dark-soliton frequency `\eqref{eq:dark-soliton}` (`ω = cos α sech β`,
L688) and speed (`c = -β⁻¹ sin α tanh β`, L689): `alDarkErrata` fails `alPointwiseRhs` at
`(α = 0, β = 1, t = 0, n = 1)` and at `(α = π/2, β = 1, t = 0, n = 0)`. -/
theorem errata_dark_omega_speed_disproof :
    ¬ HasDerivAt (fun τ ↦ alDarkErrata 0 1 τ 1)
        (alPointwiseRhs 1 (alDarkErrata 0 1 0) 1) 0 ∧
    ¬ HasDerivAt (fun τ ↦ alDarkErrata (Real.pi / 2) 1 τ 0)
        (alPointwiseRhs 1 (alDarkErrata (Real.pi / 2) 1 0) 0) 0 := by
  have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have htanh_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) hcosh_pos
  refine ⟨fun hd1 ↦ ?_, fun hd2 ↦ ?_⟩
  · have hfn : (fun τ ↦ alDarkErrata 0 1 τ 1) = fun τ : ℝ ↦
        ((Real.tanh 1 ^ 2 : ℝ) : ℂ) * Complex.exp (-I * ((Real.cosh 1)⁻¹ : ℂ) * (τ : ℂ)) := by
      ext τ; rw [alDarkErrata_apply]
      simp only [Real.sin_zero, mul_zero, zero_mul, sub_zero, Real.cos_zero, one_mul,
        Int.cast_one, Complex.ofReal_zero]
      push_cast; ring
    have hd_calc : HasDerivAt (fun τ ↦ alDarkErrata 0 1 τ 1)
        (((Real.tanh 1 ^ 2 : ℝ) : ℂ) * (-I * ((Real.cosh 1)⁻¹ : ℂ))) 0 := by
      rw [hfn]
      have harg : HasDerivAt (fun τ : ℝ ↦ -I * ((Real.cosh 1)⁻¹ : ℂ) * (τ : ℂ))
          (-I * ((Real.cosh 1)⁻¹ : ℂ)) 0 := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          (hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (-I * ((Real.cosh 1)⁻¹ : ℂ))
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one] using
        harg.cexp.const_mul ((Real.tanh 1 ^ 2 : ℝ) : ℂ)
    have heq := hd_calc.unique hd1
    rw [alPointwiseRhs_def] at heq
    simp only [alDarkErrata_apply, Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero,
      mul_one, Real.sin_zero, zero_mul, Int.cast_one] at heq
    rw [show (1 : ℝ) * (((1 : ℤ) + 1 : ℤ) : ℝ) = 2 by norm_num,
      show (1 : ℝ) * (((1 : ℤ) - 1 : ℤ) : ℝ) = 0 by norm_num, Real.tanh_zero, mul_zero,
      Complex.ofReal_zero, add_zero] at heq
    have hnorm : ‖((Real.tanh 1 * Real.tanh 1 : ℝ) : ℂ)‖ ^ 2 = Real.tanh 1 ^ 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg htanh_pos.le htanh_pos.le)]; ring
    rw [hnorm] at heq
    have him : -(Real.tanh 1 ^ 2 * (Real.cosh 1)⁻¹) =
        Real.tanh 1 * Real.tanh 2 - 2 * Real.tanh 1 ^ 2 -
          Real.tanh 1 * Real.tanh 2 * Real.tanh 1 ^ 4 := by
      apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
      calc ((-(Real.tanh 1 ^ 2 * (Real.cosh 1)⁻¹) : ℝ) : ℂ) * I
        _ = ((Real.tanh 1 ^ 2 : ℝ) : ℂ) * (-I * ((Real.cosh 1)⁻¹ : ℂ)) := by push_cast; ring
        _ = _ := heq
        _ = ((Real.tanh 1 * Real.tanh 2 - 2 * Real.tanh 1 ^ 2 -
              Real.tanh 1 * Real.tanh 2 * Real.tanh 1 ^ 4 : ℝ) : ℂ) * I := by
            push_cast; ring
    have htanh2 : Real.tanh 2 = 2 * Real.tanh 1 / (1 + Real.tanh 1 ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul, Real.cosh_two_mul]
      have hsq := Real.cosh_sq_sub_sinh_sq 1; field_simp [hcosh_pos.ne']
    have htanh_sq : Real.tanh 1 ^ 2 = 1 - (Real.cosh 1 ^ 2)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hsq := Real.cosh_sq_sub_sinh_sq 1; field_simp [hcosh_pos.ne']; linarith
    have hc := cosh_one_gt_three_halves; rw [htanh2] at him
    have hden : 1 + Real.tanh 1 ^ 2 ≠ 0 := by positivity
    have hmain : Real.tanh 1 ^ 2 * (Real.cosh 1)⁻¹ = 2 * Real.tanh 1 ^ 4 := by
      have h1 : 1 - Real.tanh 1 ^ 4 = (1 + Real.tanh 1 ^ 2) * (Real.cosh 1 ^ 2)⁻¹ := by
        rw [show Real.tanh 1 ^ 4 = (Real.tanh 1 ^ 2) ^ 2 by ring, htanh_sq]
        field_simp [hcosh_pos.ne']; ring
      have h2 : Real.tanh 1 * (2 * Real.tanh 1 / (1 + Real.tanh 1 ^ 2)) * (1 - Real.tanh 1 ^ 4) =
          2 * Real.tanh 1 ^ 2 * (Real.cosh 1 ^ 2)⁻¹ := by
        rw [h1]; field_simp [hden, hcosh_pos.ne']
      have h3 : 2 * Real.tanh 1 ^ 2 * (Real.cosh 1 ^ 2)⁻¹ - 2 * Real.tanh 1 ^ 2 =
          -2 * Real.tanh 1 ^ 4 := by
        rw [show Real.tanh 1 ^ 4 = (Real.tanh 1 ^ 2) ^ 2 by ring, htanh_sq]
        field_simp [hcosh_pos.ne']; ring
      linarith
    have hcancel : (Real.cosh 1)⁻¹ = 2 * Real.tanh 1 ^ 2 :=
      mul_left_cancel₀ (sq_pos_of_pos htanh_pos).ne' (by linarith)
    rw [htanh_sq] at hcancel
    have hpoly : 2 * Real.cosh 1 ^ 2 - Real.cosh 1 - 2 = 0 := by
      field_simp [hcosh_pos.ne'] at hcancel; linarith
    nlinarith
  · have hfn : (fun τ ↦ alDarkErrata (Real.pi / 2) 1 τ 0) =
        fun τ ↦ ((Real.tanh 1 * Real.tanh (Real.tanh 1 * τ) : ℝ) : ℂ) := by
      ext τ; rw [alDarkErrata_apply]
      simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, Int.cast_zero, zero_sub,
        mul_zero, one_mul, inv_one, neg_mul, neg_neg, Complex.ofReal_zero]
      simp
    have hd_real : HasDerivAt (fun τ : ℝ ↦ Real.tanh 1 * Real.tanh (Real.tanh 1 * τ))
        (Real.tanh 1 ^ 2) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ Real.tanh 1 * τ) (Real.tanh 1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (Real.tanh 1)
      simpa [Real.cosh_zero, sq] using
        ((hasDerivAt_tanh_real (Real.tanh 1 * 0)).comp 0 hlin).const_mul (Real.tanh 1)
    have hd_calc : HasDerivAt (fun τ ↦ alDarkErrata (Real.pi / 2) 1 τ 0)
        ((Real.tanh 1 ^ 2 : ℝ) : ℂ) 0 := by rw [hfn]; exact hd_real.ofReal_comp
    have heq := hd_calc.unique hd2
    have hexp_p : alDarkErrata (Real.pi / 2) 1 0 (0 + 1) =
        ((Real.tanh 1 * Real.tanh 1 : ℝ) : ℂ) * I := by
      rw [alDarkErrata_apply]
      simp only [Real.cos_pi_div_two, zero_mul, zero_sub, mul_zero, sub_zero, one_mul, zero_add,
        Int.cast_one, neg_mul, Complex.ofReal_zero]
      rw [show -(I * -((Real.pi / 2 : ℝ) * (1 : ℂ))) = ((Real.pi / 2 : ℝ) : ℂ) * I by ring,
        Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have hexp_m : alDarkErrata (Real.pi / 2) 1 0 (0 - 1) =
        ((Real.tanh 1 * Real.tanh (-1) : ℝ) : ℂ) * (-I) := by
      rw [alDarkErrata_apply]
      simp only [Real.cos_pi_div_two, zero_mul, zero_sub, mul_zero, sub_zero, one_mul,
        Int.cast_neg, Int.cast_one, mul_neg, neg_neg, neg_mul, Complex.ofReal_zero]
      rw [show -(I * ((Real.pi / 2 : ℝ) * (1 : ℂ))) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have h0_val : alDarkErrata (Real.pi / 2) 1 0 0 = 0 := by
      rw [alDarkErrata_apply]; simp [Real.tanh_zero]
    rw [alPointwiseRhs_def, hexp_p, hexp_m, h0_val] at heq
    simp only [Real.tanh_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, mul_zero, sub_zero] at heq
    have hre : Real.tanh 1 ^ 2 = -2 * Real.tanh 1 ^ 2 := by
      apply Complex.ofReal_injective
      calc ((Real.tanh 1 ^ 2 : ℝ) : ℂ)
        _ = _ := heq
        _ = ((-2 * Real.tanh 1 ^ 2 : ℝ) : ℂ) := by
            have hI2 : I ^ 2 = -1 := Complex.I_sq
            calc I * (((Real.tanh 1 * Real.tanh 1 : ℝ) : ℂ) * I +
                    ((Real.tanh 1 * -Real.tanh 1 : ℝ) : ℂ) * -I)
              _ = (2 * ((Real.tanh 1 ^ 2 : ℝ) : ℂ)) * I ^ 2 := by push_cast; ring
              _ = ((-2 * Real.tanh 1 ^ 2 : ℝ) : ℂ) := by rw [hI2]; push_cast; ring
    nlinarith [sq_pos_of_pos htanh_pos]

end

end Papers.arxiv_2303_02383
