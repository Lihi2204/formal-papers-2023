module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "Existence and uniqueness of periodic pseudospherical surfaces emanating from Cauchy
   problems", arXiv:2309.06291v1, https://arxiv.org/abs/2309.06291v1, DOI:
   https://doi.org/10.1098/rspa.2023.0670. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06291.PositivityAndConservation
public import Papers.arxiv_2309_06291.UniversalConnections

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence, Rolle Wedge Obstruction, and Periodic Pseudospherical Surfaces

Formalizes the finite-horizon `H^2 → H^4` a priori bound, Theorem 1.3 (`\label{thm1.3}`),
canonical initial data witnessing non-vacuity, the Rolle-theorem wedge obstruction and Cauchy
counterexample (`erratum_thm1_1_cauchy_wedge_vanishes_with_nonzero_grad`), Theorem 1.1
(`\label{thm1.1}`), and the Section 5 uniqueness remark (`main.tex:1111-1113`) of Mutlubas–Freire
(`arXiv:2309.06291`).

## Main declarations

- `Papers.«arxiv-2309.06291».thm1_3`,
  `Papers.«arxiv-2309.06291».canonicalInitialDatum`,
  `Papers.«arxiv-2309.06291».canonicalInitialDatum_satisfies_hypotheses`,
  `Papers.«arxiv-2309.06291».exists_initial_datum_satisfying_thm1_1`.
- `Papers.«arxiv-2309.06291».rolle_exists_wedge_novikovOmega_eq_zero`,
  `Papers.«arxiv-2309.06291».erratum_thm1_1_cauchy_wedge_vanishes_with_nonzero_grad`.
- `Papers.«arxiv-2309.06291».thm1_1`,
  `Papers.«arxiv-2309.06291».remark_sec5_uniqueness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06291

open Filter MeasureTheory MovingFrame PeriodicBessel QuasilinearEvolution Set
open scoped ContDiff ENNReal InnerProductSpace Real RealInnerProductSpace Topology
open scoped Papers.arxiv_2309_06291

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 4. Finite-Horizon $H^2 \to H^4$ Bound and Theorem 1.3 (`\label{thm1.3}`) -/

private lemma inner_inclusion_one_eq_integral (a b : PeriodicSobolev 1) :
    ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) a, inclusion (by norm_num : (0 : ℝ) ≤ 1) b⟫_ℝ =
      ∫ x in (0 : ℝ)..1, toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) a x *
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) b x := by
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  have hcoe (q : PeriodicSobolev 1) :
      (toRealLpₗᵢ 1 (inclusion (by norm_num : (0 : ℝ) ≤ 1) q) : AddCircle (1 : ℝ) → ℝ)
        =ᵐ[μ] toContinuousMap 1 (by norm_num) q := by
    rw [toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by norm_num) q]
    exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) _
  rw [inner_eq_integral_toRealLp, integral_congr_ae (by
      filter_upwards [hcoe a, hcoe b] with x hx₁ hx₂; rw [hx₁, hx₂]),
    AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  simp_rw [toPeriodicFun_def]

private lemma norm_l2_novikovMomentum_eq_h2 (w : PeriodicSobolev 4) :
    ‖inclusion (by norm_num : (0 : ℝ) ≤ 4 - 2) (novikovMomentum 4 (by norm_num) w)‖ =
      ‖inclusion (by norm_num : (2 : ℝ) ≤ 4) w‖ := by
  have heq : inclusion (by norm_num : (0 : ℝ) + 2 ≤ 4) w =
      helmholtzInv 1 1 0 one_ne_zero
        (inclusion (by norm_num : (0 : ℝ) ≤ 4 - 2) (novikovMomentum 4 (by norm_num) w)) := by
    ext k
    have hpos : 0 < 1 + besselFreq 1 k ^ 2 := by positivity
    simp only [coeff_inclusion, coeff_helmholtzInv, coeff_novikovMomentum, one_mul, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]
  have hnorm_eq : ‖inclusion (by norm_num : (0 : ℝ) + 2 ≤ 4) w‖ =
      ‖inclusion (by norm_num : (2 : ℝ) ≤ 4) w‖ := by
    refine le_antisymm ?_ ?_
    · rw [← inclusion_inclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)]
      exact norm_inclusion_le _ _
    · rw [← inclusion_inclusion (by norm_num : (2 : ℝ) ≤ 0 + 2) (by norm_num : (0 : ℝ) + 2 ≤ 4)]
      exact norm_inclusion_le _ _
  rw [← hnorm_eq, heq, norm_helmholtzInv_one]

private lemma novikov_h4_bdd_on_finite_lifespan (u₀ : PeriodicSobolev 4)
    (hm₀ : ∀ x : ℝ, 0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) u₀) x)
    {T : ℝ≥0∞} (hT0 : 0 < T) (hT_fin : T < ⊤) {u : ℝ → PeriodicSobolev 4}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ T u) :
    ∃ M : ℝ, ∀ t ∈ lifespanIco T, ‖u t‖ ≤ M := by
  let T₀ : ℝ := T.toReal
  have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos hT0.ne' hT_fin.ne
  have hofT₀ : ENNReal.ofReal T₀ = T := ENNReal.ofReal_toReal hT_fin.ne
  have hu3 := isQuasilinearSolutionOn_novikov_inclusion
    (by norm_num : (3 / 2 : ℝ) < 3) (by norm_num : (3 / 2 : ℝ) < 4)
    (by norm_num : (3 : ℝ) ≤ 4) hu
  have hm₀3 : ∀ x : ℝ, 0 ≤ toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
      (novikovMomentum 3 (by norm_num) (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀)) x := by
    intro x
    have hmom_inc : novikovMomentum 3 (by norm_num)
        (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀) =
        inclusion (by norm_num : (3 : ℝ) - 2 ≤ 4 - 2) (novikovMomentum 4 (by norm_num) u₀) := by
      ext k; simp
    rw [hmom_inc, toPeriodicFun_inclusion]
    exact hm₀ x
  let K₁ : ℝ := ∫ r in (0 : ℝ)..1,
    toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
      (novikovMomentum 3 (by norm_num) (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀)) r
  have hK₁_nn : 0 ≤ K₁ := intervalIntegral.integral_nonneg zero_le_one fun r _ ↦ hm₀3 r
  have hlem41 := (lem4_1 (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀) hm₀3 hu3).2.1
  have hthm41 := (thm4_1 (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀) hu3).1 hm₀3
  let B₀ : ℝ := novikovGreenNInf * K₁
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg novikovGreenKernel_bounds.2.1.le hK₁_nn
  let A : ℝ := 10 * K₁ + 4 * B₀ + 2 * (B₀ + K₁) ^ 2 + 1
  have hA_pos : 0 < A := by positivity
  let m₁ : ℝ → PeriodicSobolev 1 := fun t ↦
    inclusion (by norm_num : (1 : ℝ) ≤ 4 - 2) (novikovMomentum 4 (by norm_num) (u t))
  let m₀_l2 : ℝ → PeriodicSobolev 0 := fun t ↦ inclusion (by norm_num : (0 : ℝ) ≤ 1) (m₁ t)
  let φ : ℝ → ℝ := fun t ↦ ‖m₀_l2 t‖ ^ 2
  have hφ_cont : ContinuousOn φ (lifespanIco T) := by
    have hclm : Continuous (fun w : PeriodicSobolev 4 ↦
        inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (inclusion (by norm_num : (1 : ℝ) ≤ 4 - 2) (novikovMomentum 4 (by norm_num) w))) :=
      (inclusion (T := 1) (by norm_num : (0 : ℝ) ≤ 1)).continuous.comp
        ((inclusion (T := 1) (by norm_num : (1 : ℝ) ≤ 4 - 2)).continuous.comp
          (inclusion (T := 1) (by norm_num : (4 : ℝ) - 2 ≤ 4) -
            iterDerivCLM 1 2 (by push_cast; norm_num : (4 - 2 : ℝ) + (2 : ℕ) ≤ 4)).continuous)
    exact ((hclm.comp_continuousOn hu.continuousOn).norm).pow 2
  have hφ_deriv_le : ∀ t ∈ lifespanIco T,
      ∃ d : ℝ, HasDerivWithinAt φ d (lifespanIco T) t ∧ d ≤ A * (φ t + 1) := by
    intro t ht
    let L_m0 : PeriodicSobolev (4 - 1) →L[ℝ] PeriodicSobolev 0 :=
      (inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp helmholtz4to1
    have hd_m0 : HasDerivWithinAt m₀_l2
        (L_m0 (novikovRhsFull 4 (by norm_num) (u t))) (lifespanIco T) t := by
      have hd := L_m0.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
      have hfun : (L_m0 ∘ (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4) ∘ u)) = m₀_l2 := by
        ext τ k
        simpa [L_m0, m₀_l2, m₁] using congrArg (fun q : PeriodicSobolev 1 ↦ q.coeff k)
          (helmholtz4to1_inclusion (u τ))
      rwa [hfun] at hd
    have hd_φ : HasDerivWithinAt φ
        (2 * ⟪m₀_l2 t, L_m0 (novikovRhsFull 4 (by norm_num) (u t))⟫_ℝ) (lifespanIco T) t := by
      have hinner := hd_m0.inner ℝ hd_m0
      have hfn : (fun r ↦ ⟪m₀_l2 r, m₀_l2 r⟫_ℝ) = φ :=
        funext fun r ↦ real_inner_self_eq_norm_sq (m₀_l2 r)
      have hd_eq : ⟪m₀_l2 t, L_m0 (novikovRhsFull 4 (by norm_num) (u t))⟫_ℝ +
          ⟪L_m0 (novikovRhsFull 4 (by norm_num) (u t)), m₀_l2 t⟫_ℝ =
          2 * ⟪m₀_l2 t, L_m0 (novikovRhsFull 4 (by norm_num) (u t))⟫_ℝ := by
        rw [real_inner_comm (L_m0 _) (m₀_l2 t)]; ring
      rwa [hfn, hd_eq] at hinner
    refine ⟨_, hd_φ, ?_⟩
    rw [show 2 * ⟪m₀_l2 t, L_m0 (novikovRhsFull 4 (by norm_num) (u t))⟫_ℝ =
        2 * ∫ x in (0 : ℝ)..1,
          toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (m₁ t) x *
            toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
              (helmholtz4to1 (novikovRhsFull 4 (by norm_num) (u t))) x by
      dsimp only [m₀_l2, L_m0, ContinuousLinearMap.comp_apply]
      rw [inner_inclusion_one_eq_integral]]
    let U_fn := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u t)
    let M_fn := toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) (u t))
    have hU_c3 : ContDiff ℝ 3 U_fn :=
      contDiff_toPeriodicFun 1 (m := 3) (by norm_num : (3 : ℝ) + 1 / 2 < 4) (u t)
    have hdU_c2 : ContDiff ℝ 2 (deriv U_fn) := (contDiff_succ_iff_deriv.mp hU_c3).2.2
    have hd2U_c1 : ContDiff ℝ 1 (deriv (deriv U_fn)) := (contDiff_succ_iff_deriv.mp hdU_c2).2.2
    have hM_c1 : ContDiff ℝ 1 M_fn :=
      contDiff_toPeriodicFun 1 (m := 1) (by push_cast; norm_num) _
    have hdM_c0 : ContDiff ℝ 0 (deriv M_fn) := (contDiff_succ_iff_deriv.mp hM_c1).2.2
    have hm1_eq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (m₁ t) = M_fn := by
      ext x; simp [m₁, M_fn]
    have hdM_eq : ∀ x : ℝ, deriv M_fn x = deriv U_fn x - iteratedDeriv 3 U_fn x := by
      intro x
      have hM_def : M_fn = fun y ↦ U_fn y - iteratedDeriv 2 U_fn y :=
        funext (toPeriodicFun_novikovMomentum (by norm_num : (5 / 2 : ℝ) < 4) (u t))
      have hd2_diff : DifferentiableAt ℝ (iteratedDeriv 2 U_fn) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact hd2U_c1.differentiable one_ne_zero x
      rw [hM_def]
      change deriv (U_fn - iteratedDeriv 2 U_fn) x = _
      rw [((hU_c3.differentiable (by norm_num) x).hasDerivAt.sub hd2_diff.hasDerivAt).deriv,
        ← iteratedDeriv_succ]
    have hrhs_eq : ∀ x : ℝ,
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
          (helmholtz4to1 (novikovRhsFull 4 (by norm_num) (u t))) x =
        2 * U_fn x * deriv M_fn x + (6 * deriv U_fn x - 2 * U_fn x) * M_fn x +
          2 * (U_fn x - deriv U_fn x) ^ 2 := by
      intro x
      rw [toPeriodicFun_helmholtz4to1_novikovRhsFull (u t) x, hdM_eq x,
        show M_fn x = U_fn x - iteratedDeriv 2 U_fn x from
          toPeriodicFun_novikovMomentum (by norm_num : (5 / 2 : ℝ) < 4) (u t) x]
      ring
    have hibp : (∫ x in (0 : ℝ)..1,
        (deriv U_fn x * M_fn x ^ 2 + 4 * U_fn x * M_fn x * deriv M_fn x)) =
        -(∫ x in (0 : ℝ)..1, deriv U_fn x * M_fn x ^ 2) := by
      let P : ℝ → ℝ := fun x ↦ 2 * U_fn x * M_fn x ^ 2
      have hP_per : P 1 = P 0 := by
        have hU1 : U_fn 1 = U_fn 0 := by
          simpa only [U_fn, zero_add] using periodic_toPeriodicFun 1 _ (u t) 0
        have hM1 : M_fn 1 = M_fn 0 := by
          simpa only [M_fn, zero_add] using periodic_toPeriodicFun 1 _ (novikovMomentum 4 _ (u t)) 0
        dsimp [P]; rw [hU1, hM1]
      have hP_deriv : ∀ x : ℝ, HasDerivAt P
          (deriv U_fn x * M_fn x ^ 2 +
            (deriv U_fn x * M_fn x ^ 2 + 4 * U_fn x * M_fn x * deriv M_fn x)) x := by
        intro x
        have hd := (((hU_c3.differentiable (by norm_num) x).hasDerivAt.const_mul 2).mul
          (((hM_c1.differentiable one_ne_zero x).hasDerivAt).pow 2))
        convert hd using 1
        simp only [Pi.pow_apply, Nat.cast_ofNat]
        ring
      have hcont1 : Continuous (fun x ↦ deriv U_fn x * M_fn x ^ 2) :=
        hdU_c2.continuous.mul (hM_c1.continuous.pow 2)
      have hcont2 : Continuous (fun x ↦
          deriv U_fn x * M_fn x ^ 2 + 4 * U_fn x * M_fn x * deriv M_fn x) :=
        hcont1.add (((continuous_const.mul hU_c3.continuous).mul hM_c1.continuous).mul
          hdM_c0.continuous)
      have hcont12 : Continuous (fun x ↦
          deriv U_fn x * M_fn x ^ 2 +
            (deriv U_fn x * M_fn x ^ 2 + 4 * U_fn x * M_fn x * deriv M_fn x)) :=
        hcont1.add hcont2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun x _ ↦ hP_deriv x) (hcont12.intervalIntegrable 0 1)
      rw [hP_per, sub_self, intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
        (hcont2.intervalIntegrable 0 1)] at hftc
      linarith
    have hint_rewrite : 2 * (∫ x in (0 : ℝ)..1,
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (m₁ t) x *
          toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
            (helmholtz4to1 (novikovRhsFull 4 (by norm_num) (u t))) x) =
        ∫ x in (0 : ℝ)..1,
          ((10 * deriv U_fn x - 4 * U_fn x) * M_fn x ^ 2 +
            4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcongr : (∫ x in (0 : ℝ)..1,
          2 * (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (m₁ t) x *
            toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
              (helmholtz4to1 (novikovRhsFull 4 (by norm_num) (u t))) x)) =
          ∫ x in (0 : ℝ)..1,
            ((deriv U_fn x * M_fn x ^ 2 + 4 * U_fn x * M_fn x * deriv M_fn x) +
              ((11 * deriv U_fn x - 4 * U_fn x) * M_fn x ^ 2 +
                4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [hm1_eq, hrhs_eq x]; ring
      have hcont_a : Continuous (fun x ↦
          deriv U_fn x * M_fn x ^ 2 + 4 * U_fn x * M_fn x * deriv M_fn x) :=
        (hdU_c2.continuous.mul (hM_c1.continuous.pow 2)).add
          (((continuous_const.mul hU_c3.continuous).mul hM_c1.continuous).mul hdM_c0.continuous)
      have hcont_b : Continuous (fun x ↦
          (11 * deriv U_fn x - 4 * U_fn x) * M_fn x ^ 2 +
            4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x) :=
        (((continuous_const.mul hdU_c2.continuous).sub
          (continuous_const.mul hU_c3.continuous)).mul (hM_c1.continuous.pow 2)).add
          ((continuous_const.mul ((hU_c3.continuous.sub hdU_c2.continuous).pow 2)).mul
            hM_c1.continuous)
      have hcont_nc : Continuous (fun x ↦ -(deriv U_fn x * M_fn x ^ 2)) :=
        (hdU_c2.continuous.mul (hM_c1.continuous.pow 2)).neg
      rw [hcongr, intervalIntegral.integral_add (hcont_a.intervalIntegrable 0 1)
        (hcont_b.intervalIntegrable 0 1), hibp, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_add (hcont_nc.intervalIntegrable 0 1)
          (hcont_b.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hint_rewrite]
    have hφ_eq_int : φ t = ∫ x in (0 : ℝ)..1, M_fn x ^ 2 := by
      dsimp [φ, m₀_l2]
      rw [← real_inner_self_eq_norm_sq, inner_inclusion_one_eq_integral, hm1_eq]
      exact intervalIntegral.integral_congr fun x _ ↦ (sq (M_fn x)).symm
    have hcont_lhs : Continuous (fun x ↦
        (10 * deriv U_fn x - 4 * U_fn x) * M_fn x ^ 2 +
          4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x) :=
      (((continuous_const.mul hdU_c2.continuous).sub
        (continuous_const.mul hU_c3.continuous)).mul (hM_c1.continuous.pow 2)).add
        ((continuous_const.mul ((hU_c3.continuous.sub hdU_c2.continuous).pow 2)).mul
          hM_c1.continuous)
    have hcont_rhs : Continuous (fun x ↦ A * M_fn x ^ 2 + A) :=
      ((continuous_const.mul (hM_c1.continuous.pow 2)).add continuous_const)
    have hmono : (∫ x in (0 : ℝ)..1,
        ((10 * deriv U_fn x - 4 * U_fn x) * M_fn x ^ 2 +
          4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x)) ≤
        ∫ x in (0 : ℝ)..1, (A * M_fn x ^ 2 + A) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun x _ ↦ ?_
      have hb_pt := hlem41 t ht x
      have hm_pt := (hthm41 t ht x).1
      have hU_eq : toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3)
          (inclusion (by norm_num : (3 : ℝ) ≤ 4) (u t)) = U_fn := by
        ext y; simp [U_fn]
      have hM_nn : 0 ≤ M_fn x := by
        have hmom_inc : novikovMomentum 3 (by norm_num)
            (inclusion (by norm_num : (3 : ℝ) ≤ 4) (u t)) =
            inclusion (by norm_num : (3 : ℝ) - 2 ≤ 4 - 2)
              (novikovMomentum 4 (by norm_num) (u t)) := by
          ext k; simp
        rw [hmom_inc, toPeriodicFun_inclusion] at hm_pt
        exact hm_pt
      rw [hU_eq] at hb_pt
      have hdx_bd : |deriv U_fn x| ≤ K₁ := hb_pt.1
      have hu_nn : 0 ≤ U_fn x := hb_pt.2.1
      have hu_bd : U_fn x ≤ B₀ := hb_pt.2.2
      have h10 : 10 * deriv U_fn x - 4 * U_fn x ≤ 10 * K₁ + 4 * B₀ := by
        linarith [(abs_le.mp hdx_bd).2, hu_nn, hB₀_nn]
      have hdiff_sq : (U_fn x - deriv U_fn x) ^ 2 ≤ (B₀ + K₁) ^ 2 := by
        have habs_sub : |U_fn x - deriv U_fn x| ≤ B₀ + K₁ := by
          calc |U_fn x - deriv U_fn x| ≤ |U_fn x| + |deriv U_fn x| := abs_sub _ _
            _ = U_fn x + |deriv U_fn x| := by rw [abs_of_nonneg hu_nn]
            _ ≤ B₀ + K₁ := add_le_add hu_bd hdx_bd
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_sub 2
      have h2m : 2 * M_fn x ≤ M_fn x ^ 2 + 1 := by nlinarith [sq_nonneg (M_fn x - 1)]
      have ht1 : (10 * deriv U_fn x - 4 * U_fn x) * M_fn x ^ 2 ≤
          (10 * K₁ + 4 * B₀) * M_fn x ^ 2 :=
        mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
      have ht2 : 4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x ≤
          2 * (B₀ + K₁) ^ 2 * (M_fn x ^ 2 + 1) := by
        calc 4 * (U_fn x - deriv U_fn x) ^ 2 * M_fn x
            = 2 * (U_fn x - deriv U_fn x) ^ 2 * (2 * M_fn x) := by ring
          _ ≤ 2 * (B₀ + K₁) ^ 2 * (M_fn x ^ 2 + 1) := by
              gcongr
      dsimp [A]
      nlinarith [sq_nonneg (M_fn x), sq_nonneg (B₀ + K₁)]
    have hrhs_val : (∫ x in (0 : ℝ)..1, (A * M_fn x ^ 2 + A)) = A * (φ t + 1) := by
      have hcont_A : Continuous (fun x ↦ A * M_fn x ^ 2) :=
        continuous_const.mul (hM_c1.continuous.pow 2)
      rw [intervalIntegral.integral_add (hcont_A.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, one_smul, ← hφ_eq_int]
      ring
    exact hmono.trans_eq hrhs_val
  let B₂ : ℝ := √((φ 0 + 1) * Real.exp (A * T₀))
  have hB₂_nn : 0 ≤ B₂ := Real.sqrt_nonneg _
  have hφ_bd : ∀ t ∈ lifespanIco T, ‖inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)‖ ≤ B₂ := by
    intro t ht
    have ht_le_T₀ : t ≤ T₀ := by
      rw [mem_lifespanIco, ← hofT₀, ENNReal.ofReal_lt_ofReal_iff hT₀_pos] at ht
      exact ht.2.le
    have hφt : φ t ≤ (φ 0 + 1) * Real.exp (A * t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [mul_zero, Real.exp_zero, mul_one]; linarith
      · let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-A * τ) * (φ τ + 1)
        have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
            ((hφ_cont.mono (Icc_subset_lifespanIco ht.2)).add continuousOn_const)
        have hψ_deriv : ∀ τ ∈ Ioo 0 t,
            ∃ d_ψ : ℝ, HasDerivAt ψ d_ψ τ ∧ d_ψ ≤ 0 := by
          intro τ hτ
          have hτ_mem : τ ∈ lifespanIco T :=
            ⟨hτ.1.le, (ENNReal.ofReal_le_ofReal hτ.2.le).trans_lt ht.2⟩
          obtain ⟨d_φ, hd_φ, hd_le⟩ := hφ_deriv_le τ hτ_mem
          have hd_φ_at : HasDerivAt (fun s ↦ φ s + 1) d_φ τ :=
            (hd_φ.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2)
              (fun s hs ↦ ⟨hs.1.le, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2⟩))).add_const 1
          have hd_exp : HasDerivAt (fun s ↦ Real.exp (-A * s)) (Real.exp (-A * τ) * -A) τ := by
            simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul (-A)).exp
          refine ⟨_, hd_exp.mul hd_φ_at, ?_⟩
          have hexp_pos : 0 < Real.exp (-A * τ) := Real.exp_pos _
          nlinarith
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ
          (fun τ ↦ if h : τ ∈ Ioo 0 t then (hψ_deriv τ h).choose else 0) ht_pos hψ_cont
          fun τ hτ ↦ by simp only [hτ, ↓reduceDIte]; exact (hψ_deriv τ hτ).choose_spec.1
        simp only [hξ, ↓reduceDIte] at hslope
        have hd_nonpos : (hψ_deriv ξ hξ).choose ≤ 0 := (hψ_deriv ξ hξ).choose_spec.2
        have hψ_le : ψ t ≤ ψ 0 := by
          rw [eq_div_iff (sub_ne_zero.mpr ht_pos.ne')] at hslope
          have : (hψ_deriv ξ hξ).choose * (t - 0) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hd_nonpos (by linarith)
          linarith
        dsimp [ψ] at hψ_le
        simp only [mul_zero, Real.exp_zero, one_mul] at hψ_le
        have hmul := mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos (A * t)).le
        rw [← mul_assoc, ← Real.exp_add, show A * t + -A * t = 0 by ring, Real.exp_zero,
          one_mul, mul_comm] at hmul
        linarith
    have hexp_mono : Real.exp (A * t) ≤ Real.exp (A * T₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_T₀ hA_pos.le)
    have hsq_le : ‖inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)‖ ^ 2 ≤
        (φ 0 + 1) * Real.exp (A * T₀) := by
      have hm0_eq : m₀_l2 t =
          inclusion (by norm_num : (0 : ℝ) ≤ 4 - 2) (novikovMomentum 4 (by norm_num) (u t)) := by
        ext k; simp [m₀_l2, m₁]
      rw [← norm_l2_novikovMomentum_eq_h2 (u t), ← hm0_eq]
      exact hφt.trans (mul_le_mul_of_nonneg_left hexp_mono (by dsimp [φ]; positivity))
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  obtain ⟨K_tame, _, htame⟩ := tame_novikov_persistence_bound
    (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
  refine ⟨√(‖u₀‖ ^ 2 * Real.exp (K_tame * (B₂ + 1) * T₀)), fun t ht ↦ ?_⟩
  have ht_le_T₀ : t ≤ T₀ := by
    rw [mem_lifespanIco, ← hofT₀, ENNReal.ofReal_lt_ofReal_iff hT₀_pos] at ht
    exact ht.2.le
  have hsq := htame ht.1 hB₂_nn ht.2 hu
    (fun τ hτ ↦ hφ_bd τ ((Icc_subset_lifespanIco ht.2) hτ)) t ⟨ht.1, le_rfl⟩
  have hexp_le : Real.exp (K_tame * (B₂ + 1) * t) ≤ Real.exp (K_tame * (B₂ + 1) * T₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_T₀ (by positivity))
  have htop : ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 * Real.exp (K_tame * (B₂ + 1) * T₀) :=
    hsq.trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg (u t))]
  exact Real.sqrt_le_sqrt htop

/-- **Theorem 1.3 (`\label{thm1.3}`, `main.tex:226-228`, Global Existence and Classical
Regularity).** Let `u₀ ∈ H^4(𝕊)` be a non-trivial initial datum (`u₀ ≠ 0`) satisfying
`u₀(x) - u₀''(x) > 0` for all `x ∈ ℝ`. Then:
1. the maximal time of existence of `(1.0.5)` is `novikovMaxTime 4 _ u₀ = ⊤` (`∞`), and there
   exists a unique global solution `u ∈ C⁰([0, ∞), H^4(𝕊)) ∩ C¹([0, ∞), H^3(𝕊))`;
2. its spacetime realization `u_st(x, t)` satisfies `u_st ∈ C¹(ℝ × (0, ∞))` (and `IsC31On`),
   `x ↦ u_st(x, t)` is a `1`-periodic `C³` function for every `t > 0`, and `u_st` is a strictly
   positive classical solution of `(1.0.2)` on `ℝ × (0, ∞)`. -/
theorem thm1_3 (u₀ : PeriodicSobolev 4)
    (hm₀_pos : ∀ x : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) u₀) x) :
    u₀ ≠ 0 ∧ novikovMaxTime 4 (by norm_num) u₀ = ⊤ ∧
      ∃ u : ℝ → PeriodicSobolev 4,
        IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
          (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ ⊤ u ∧
        (∀ v : ℝ → PeriodicSobolev 4,
          IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
            (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ ⊤ v →
          EqOn v u (Ici 0)) ∧
        let u_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u
        ContDiffOn ℝ 1 u_st ((univ : Set ℝ) ×ˢ Ioi 0) ∧
          IsC31On ((univ : Set ℝ) ×ˢ Ioi 0) u_st ∧
          (∀ t > 0, ContDiff ℝ 3 (fun x ↦ u_st (x, t)) ∧
            Function.Periodic (fun x ↦ u_st (x, t)) 1) ∧
          (∀ x : ℝ, u_st (x, 0) = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) u₀ x) ∧
          (∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), novikovResidual u_st p = 0 ∧ 0 < u_st p) := by
  obtain ⟨u, hu, huniq⟩ :=
    exists_unique_global_isQuasilinearSolutionOn_of_bdd_on_finite_lifespan
      (inclusion_injective (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (dense_range_inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovIsoS 4) (lemma3_1_opA 4 (by norm_num)) (lemma3_6_A_Lipschitz 4 (by norm_num))
      (lemma3_8_B_estimate 4 (by norm_num)).1 (lemma3_9_A4 4 (by norm_num)).2
      (fun T v hT0 hT_fin hv ↦
        novikov_h4_bdd_on_finite_lifespan u₀ (fun x ↦ (hm₀_pos x).le) hT0 hT_fin hv)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hpos0 := hm₀_pos 0
    rw [novikovMomentum_def] at hpos0
    simp [h0] at hpos0
  have hmax_top : novikovMaxTime 4 (by norm_num) u₀ = ⊤ :=
    top_unique (le_sSup ⟨u, hu⟩)
  refine ⟨hu₀_ne, hmax_top, u, hu, fun v hv ↦ by simpa [lifespanIco_top] using huniq v hv, ?_⟩
  have hreg := isC31On_and_residual_novikovSpacetime hu
  rw [novikovOpenStrip_top] at hreg
  rcases hreg with ⟨hc31, hper, hinit, hres⟩
  have hu3 := isQuasilinearSolutionOn_novikov_inclusion
    (by norm_num : (3 / 2 : ℝ) < 3) (by norm_num : (3 / 2 : ℝ) < 4)
    (by norm_num : (3 : ℝ) ≤ 4) hu
  have hm₀3_pos : ∀ x : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3 - 2)
      (novikovMomentum 3 (by norm_num) (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀)) x := by
    intro x
    have hmom_inc : novikovMomentum 3 (by norm_num)
        (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀) =
        inclusion (by norm_num : (3 : ℝ) - 2 ≤ 4 - 2) (novikovMomentum 4 (by norm_num) u₀) := by
      ext k; simp
    rw [hmom_inc, toPeriodicFun_inclusion]
    exact hm₀_pos x
  have hpos3 := (thm4_1 (inclusion (by norm_num : (3 : ℝ) ≤ 4) u₀) hu3).2
    hm₀3_pos
  refine ⟨(isC31On_iff.mp hc31).1, hc31,
    fun t _ ↦ ⟨contDiff_toPeriodicFun 1 (m := 3) (by norm_num : (3 : ℝ) + 1 / 2 < 4) (u t),
      periodic_toPeriodicFun 1 _ (u t)⟩,
    hinit, fun ⟨x, t⟩ hp ↦ ⟨hres (x, t) hp, ?_⟩⟩
  have hpt := (hpos3 t (by simp [lifespanIco_top, hp.2.le]) x).2
  simpa [novikovSpacetime_apply] using hpt

/-! ### 5. Canonical Initial Datum, Rolle Obstruction, Theorem 1.1 (`\label{thm1.1}`), and Remark -/

/-- Explicit smooth `1`-periodic initial datum `u₀(x) = 100 + sin(2π x) ∈ H^4(𝕊)` witnessing
simultaneous satisfiability of all hypotheses of Theorems 1.1 and 1.3. -/
@[expose] def canonicalInitialDatum : PeriodicSobolev 4 :=
  ofSmoothPeriodic 1 4 (f := fun x : ℝ ↦ 100 + Real.sin (2 * π * x))
    (fun x ↦ by
      dsimp only
      rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.sin_add_two_pi])
    (contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

@[simp] theorem toPeriodicFun_canonicalInitialDatum (x : ℝ) :
    toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) canonicalInitialDatum x =
      100 + Real.sin (2 * π * x) := by
  dsimp [canonicalInitialDatum]
  exact congrFun (toPeriodicFun_ofSmoothPeriodic 1 (by norm_num : (1 / 2 : ℝ) < 4) _ _) x

/-- Non-vacuity witness for Theorems 1.1 and 1.3: `canonicalInitialDatum` is non-zero,
non-constant, and satisfies `u₀(x) - u₀''(x) > 0` for all `x ∈ ℝ`. -/
theorem canonicalInitialDatum_satisfies_hypotheses :
    canonicalInitialDatum ≠ 0 ∧
      (¬ ∃ c : ℝ, ∀ x : ℝ,
        toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) canonicalInitialDatum x = c) ∧
      (∀ x : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) canonicalInitialDatum) x) := by
  have hd1 : deriv (fun y : ℝ ↦ 100 + Real.sin (2 * π * y)) =
      fun y ↦ 2 * π * Real.cos (2 * π * y) := by
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ 100 + Real.sin (2 * π * z))
        (0 + Real.cos (2 * π * y) * (2 * π * 1)) y :=
      (hasDerivAt_const y (100 : ℝ)).add (((hasDerivAt_id y).const_mul (2 * π)).sin)
    rw [hd.deriv]; ring
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ 100 + Real.sin (2 * π * y)) =
      fun y ↦ -(4 * π ^ 2 * Real.sin (2 * π * y)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * π * Real.cos (2 * π * z))
        (2 * π * (-Real.sin (2 * π * y) * (2 * π * 1))) y :=
      (((hasDerivAt_id y).const_mul (2 * π)).cos).const_mul (2 * π)
    rw [hd.deriv]; ring
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · intro h0
    have hval := toPeriodicFun_canonicalInitialDatum 0
    rw [h0, toPeriodicFun_zero] at hval
    simp at hval
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have hq := hc (1 / 4)
    rw [toPeriodicFun_canonicalInitialDatum, mul_zero, Real.sin_zero, add_zero] at h0
    rw [toPeriodicFun_canonicalInitialDatum, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring,
      Real.sin_pi_div_two] at hq
    linarith
  · rw [toPeriodicFun_novikovMomentum (by norm_num : (5 / 2 : ℝ) < 4),
      funext toPeriodicFun_canonicalInitialDatum, hd2]
    dsimp only
    nlinarith [Real.pi_pos, Real.pi_lt_four, Real.neg_one_le_sin (2 * π * x),
      Real.sin_le_one (2 * π * x)]

/-- Existential witness that the initial-datum hypotheses of Theorem 1.1 are non-vacuous. -/
theorem exists_initial_datum_satisfying_thm1_1 :
    ∃ u₀ : PeriodicSobolev 4, u₀ ≠ 0 ∧
      (¬ ∃ c : ℝ, ∀ x : ℝ, toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) u₀ x = c) ∧
      (∀ x : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
        (novikovMomentum 4 (by norm_num) u₀) x) :=
  ⟨canonicalInitialDatum, canonicalInitialDatum_satisfies_hypotheses⟩

/-- **Rolle Wedge Obstruction.** Since `2 m₁ u u_{xx} - 4 u u_x + 2 m₁ u_x² =
∂_x(2 m₁ u u_x - 2 u²)`,
for EVERY `1`-periodic `C^{3,1}` function `u` on `ℝ × J` (`J` open) and every `t ∈ J`, there exists
`x_* ∈ (0, 1)` where `(novikovOmega1 m₁ u (x_*, t)).wedge (novikovOmega2 m₁ μ ε u (x_*, t)) = 0`. -/
theorem rolle_exists_wedge_novikovOmega_eq_zero {J : Set ℝ} (hJ_open : IsOpen J)
    {u : ℝ × ℝ → ℝ} (hu : IsC31On ((univ : Set ℝ) ×ˢ J) u) (hper : IsXPeriodic u)
    (m₁ μ ε : ℝ) (hm₁ : m₁ ≠ 0) {t : ℝ} (ht : t ∈ J) :
    ∃ x_star ∈ Ioo (0 : ℝ) 1,
      (novikovOmega1 m₁ u (x_star, t)).wedge (novikovOmega2 m₁ μ ε u (x_star, t)) = 0 := by
  let f : ℝ → ℝ := fun x ↦ u (x, t)
  have hf_c3 : ContDiff ℝ 3 f := contDiffOn_univ.mp
    ((hu.contDiffOn_three_slice (isOpen_univ.prod hJ_open) t).mono fun _ _ ↦ ⟨trivial, ht⟩)
  have hdf_c2 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf_c3).2.2
  let Φ : ℝ → ℝ := fun x ↦ 2 * m₁ * f x * deriv f x - 2 * f x ^ 2
  have hΦ_per : Φ 0 = Φ 1 := by
    have hf1 : f 1 = f 0 := by simpa [f] using isXPeriodic_iff.mp hper 0 t
    have hdf1 : deriv f 1 = deriv f 0 := by
      have hp1 : partialX u (0 + 1, t) = partialX u (0, t) :=
        isXPeriodic_iff.mp hper.partialX 0 t
      simpa [f, partialX_apply] using hp1
    dsimp [Φ]; rw [hf1, hdf1]
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ
      (2 * m₁ * f x * deriv (deriv f) x - 4 * f x * deriv f x + 2 * m₁ * deriv f x ^ 2) x := by
    intro x
    have hd1 := (((hf_c3.differentiable (by norm_num) x).hasDerivAt.const_mul (2 * m₁)).mul
      ((hdf_c2.differentiable (by norm_num) x).hasDerivAt))
    have hd2 := (((hf_c3.differentiable (by norm_num) x).hasDerivAt).pow 2).const_mul 2
    convert hd1.sub hd2 using 1; ring
  obtain ⟨x_star, hx_mem, hx_zero⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun x _ ↦ (hΦ_deriv x).continuousAt.continuousWithinAt) hΦ_per
    (fun x _ ↦ hΦ_deriv x)
  refine ⟨x_star, hx_mem, ?_⟩
  rw [novikovOmega1_wedge_novikovOmega2 hm₁]
  have hd1_eq : partialX u (x_star, t) = deriv f x_star := partialX_apply u x_star t
  have hd2_eq : iterPartialX 2 u (x_star, t) = deriv (deriv f) x_star := by
    rw [iterPartialX_eq_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd1_eq, hd2_eq, smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]
  have : 2 * m₁ * f x_star * deriv (deriv f) x_star - 4 * f x_star * deriv f x_star +
      2 * m₁ * deriv f x_star ^ 2 = 0 := hx_zero
  dsimp [f] at this
  rw [this, mul_zero]

/-- **Standard-Lean-Axioms Cauchy Counterexample to Literal `∇u ≠ (0, 0)` in Theorem 1.1
(`main.tex:181`, `1016`).** For ANY global solution `u` of `(1.0.5)` emanating from
`canonicalInitialDatum` (`u₀(x) = 100 + sin(2π x)`), and any `m₁ ∈ {-2, 1}`, `μ ∈ ℝ`, `ε ∈ {-1, 1}`,
there exists `(x_*, t_*) ∈ ℝ × (0, ∞)` where `∇u_st(x_*, t_*) ≠ (0, 0)` yet
`(ω₁ ∧ ω₂)_{(x_*, t_*)} = 0`. Proved strictly under standard Lean axioms (`0` megatheorems). -/
theorem erratum_thm1_1_cauchy_wedge_vanishes_with_nonzero_grad_of_sol
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ))
    {u : ℝ → PeriodicSobolev 4}
    (hu : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) canonicalInitialDatum ⊤ u) :
    let u_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u
    ∃ p_star ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
      (partialX u_st p_star, partialT u_st p_star) ≠ (0, 0) ∧
      (novikovOmega1 m₁ u_st p_star).wedge (novikovOmega2 m₁ μ ε u_st p_star) = 0 := by
  intro u_st
  have hc31 : IsC31On ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) u_st := by
    have hreg := (isC31On_and_residual_novikovSpacetime hu).1
    rwa [novikovOpenStrip_top] at hreg
  let L0 := toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 4)
  let L1 := (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 3)).comp
    (derivCLM 1 (by norm_num : (3 : ℝ) + 1 ≤ 4))
  let L2 := (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 2)).comp
    (iterDerivCLM 1 2 (by push_cast; norm_num : (2 : ℝ) + (2 : ℕ) ≤ 4))
  let C_op : ℝ := ‖L0‖ + ‖L1‖ + ‖L2‖ + 1
  have hC_pos : 0 < C_op := by positivity
  have hcont0 := hu.continuousOn 0 (by simp [lifespanIco_top])
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (1 / C_op) (div_pos one_pos hC_pos)
  let t_star : ℝ := δ / 2
  have ht_pos : 0 < t_star := half_pos hδ_pos
  have hnorm_lt : ‖u t_star - canonicalInitialDatum‖ < 1 / C_op := by
    have hd : dist t_star 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp [t_star]; linarith
    simpa [dist_eq_norm, hu.apply_zero] using hδ ⟨ht_pos.le, by simp⟩ hd
  have hm_ne : m₁ ≠ 0 := by rcases hm₁ with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨x_star, _, hw_zero⟩ := rolle_exists_wedge_novikovOmega_eq_zero isOpen_Ioi hc31
    (isXPeriodic_iff.mpr fun x t ↦ periodic_toPeriodicFun 1 _ (u t) x) m₁ μ ε hm_ne ht_pos
  refine ⟨(x_star, t_star), ⟨trivial, ht_pos⟩, ?_, hw_zero⟩
  intro hgrad0
  have hux0 : partialX u_st (x_star, t_star) = 0 := (Prod.ext_iff.mp hgrad0).1
  have hu0_diff : |u_st (x_star, t_star) - (100 + Real.sin (2 * π * x_star))| < 1 := by
    dsimp only [u_st]
    rw [novikovSpacetime_apply, ← toPeriodicFun_canonicalInitialDatum x_star, ← toPeriodicFun_sub]
    calc |toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4)
            (u t_star - canonicalInitialDatum) x_star|
        ≤ ‖L0‖ * ‖u t_star - canonicalInitialDatum‖ := by
          rw [toPeriodicFun_def, ← Real.norm_eq_abs]
          exact (ContinuousMap.norm_coe_le_norm _ _).trans (L0.le_opNorm _)
      _ ≤ C_op * ‖u t_star - canonicalInitialDatum‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C_op]; linarith [norm_nonneg L1, norm_nonneg L2])
            (norm_nonneg _)
      _ < C_op * (1 / C_op) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
      _ = 1 := mul_one_div_cancel hC_pos.ne'
  have hu_pos : 0 < u_st (x_star, t_star) := by
    linarith [(abs_lt.mp hu0_diff).1, Real.neg_one_le_sin (2 * π * x_star)]
  have huxx0 : iterPartialX 2 u_st (x_star, t_star) = 0 := by
    rw [novikovOmega1_wedge_novikovOmega2 hm_ne, hux0,
      smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff] at hw_zero
    have hprod : 2 * m₁ * u_st (x_star, t_star) * iterPartialX 2 u_st (x_star, t_star) = 0 := by
      have hpre_ne : ε * √(1 + μ ^ 2) ≠ 0 :=
        mul_ne_zero hε_ne (Real.sqrt_pos.mpr (by positivity)).ne'
      have hquad := (mul_eq_zero.mp hw_zero).resolve_left hpre_ne
      linarith
    have hcoef_ne : 2 * m₁ * u_st (x_star, t_star) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hm_ne) hu_pos.ne'
    exact (mul_eq_zero.mp hprod).resolve_left hcoef_ne
  have hd1_init : deriv (fun y : ℝ ↦ 100 + Real.sin (2 * π * y)) x_star =
      2 * π * Real.cos (2 * π * x_star) := by
    have hd : HasDerivAt (fun z : ℝ ↦ 100 + Real.sin (2 * π * z))
        (0 + Real.cos (2 * π * x_star) * (2 * π * 1)) x_star :=
      (hasDerivAt_const x_star (100 : ℝ)).add
        (((hasDerivAt_id x_star).const_mul (2 * π)).sin)
    rw [hd.deriv]; ring
  have hd2_init : iteratedDeriv 2 (fun y : ℝ ↦ 100 + Real.sin (2 * π * y)) x_star =
      -(4 * π ^ 2 * Real.sin (2 * π * x_star)) := by
    have hd1_all : deriv (fun y : ℝ ↦ 100 + Real.sin (2 * π * y)) =
        fun y ↦ 2 * π * Real.cos (2 * π * y) := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ 100 + Real.sin (2 * π * z))
          (0 + Real.cos (2 * π * y) * (2 * π * 1)) y :=
        (hasDerivAt_const y (100 : ℝ)).add
          (((hasDerivAt_id y).const_mul (2 * π)).sin)
      rw [hd.deriv]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_all]
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * π * Real.cos (2 * π * z))
        (2 * π * (-Real.sin (2 * π * x_star) * (2 * π * 1))) x_star :=
      (((hasDerivAt_id x_star).const_mul (2 * π)).cos).const_mul (2 * π)
    rw [hd.deriv]; ring
  have hcos_small : |2 * π * Real.cos (2 * π * x_star)| < 1 := by
    have h1 : partialX u_st (x_star, t_star) - 2 * π * Real.cos (2 * π * x_star) =
        L1 (u t_star - canonicalInitialDatum) (x_star : AddCircle (1 : ℝ)) := by
      rw [partialX_apply]
      dsimp only [u_st]
      simp_rw [novikovSpacetime_apply]
      rw [(hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3)
          (by norm_num : (3 : ℝ) + 1 ≤ 4) (u t_star) x_star).deriv,
        ← hd1_init, ← funext toPeriodicFun_canonicalInitialDatum,
        (hasDerivAt_toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 3)
          (by norm_num : (3 : ℝ) + 1 ≤ 4) canonicalInitialDatum x_star).deriv]
      simp only [L1, ContinuousLinearMap.comp_apply, map_sub, ContinuousMap.coe_sub,
        Pi.sub_apply, ← toPeriodicFun_def]
    have h2 : |L1 (u t_star - canonicalInitialDatum) (x_star : AddCircle (1 : ℝ))| < 1 := by
      rw [← Real.norm_eq_abs]
      calc ‖L1 (u t_star - canonicalInitialDatum) (x_star : AddCircle (1 : ℝ))‖
          ≤ ‖L1‖ * ‖u t_star - canonicalInitialDatum‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans (L1.le_opNorm _)
        _ ≤ C_op * ‖u t_star - canonicalInitialDatum‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C_op]; linarith [norm_nonneg L0, norm_nonneg L2])
              (norm_nonneg _)
        _ < C_op * (1 / C_op) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
        _ = 1 := mul_one_div_cancel hC_pos.ne'
    rw [hux0, zero_sub] at h1
    rw [← abs_neg, h1]
    exact h2
  have hsin_small : |4 * π ^ 2 * Real.sin (2 * π * x_star)| < 1 := by
    have h1 : iterPartialX 2 u_st (x_star, t_star) -
        (-(4 * π ^ 2 * Real.sin (2 * π * x_star))) =
        L2 (u t_star - canonicalInitialDatum) (x_star : AddCircle (1 : ℝ)) := by
      have hpxx_t : iterPartialX 2 u_st (x_star, t_star) =
          iteratedDeriv 2 (toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) (u t_star)) x_star :=
        iterPartialX_eq_iteratedDeriv 2 u_st (x_star, t_star)
      rw [hpxx_t, iteratedDeriv_toPeriodicFun 1 2 (by norm_num : (1 / 2 : ℝ) < 2)
          (by push_cast; norm_num : (2 : ℝ) + (2 : ℕ) ≤ 4) (u t_star),
        ← hd2_init, ← funext toPeriodicFun_canonicalInitialDatum,
        iteratedDeriv_toPeriodicFun 1 2 (by norm_num : (1 / 2 : ℝ) < 2)
          (by push_cast; norm_num : (2 : ℝ) + (2 : ℕ) ≤ 4) canonicalInitialDatum]
      simp only [L2, ContinuousLinearMap.comp_apply, map_sub, ContinuousMap.coe_sub,
        Pi.sub_apply, ← toPeriodicFun_def]
    have h2 : |L2 (u t_star - canonicalInitialDatum) (x_star : AddCircle (1 : ℝ))| < 1 := by
      rw [← Real.norm_eq_abs]
      calc ‖L2 (u t_star - canonicalInitialDatum) (x_star : AddCircle (1 : ℝ))‖
          ≤ ‖L2‖ * ‖u t_star - canonicalInitialDatum‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans (L2.le_opNorm _)
        _ ≤ C_op * ‖u t_star - canonicalInitialDatum‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C_op]; linarith [norm_nonneg L0, norm_nonneg L1])
              (norm_nonneg _)
        _ < C_op * (1 / C_op) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
        _ = 1 := mul_one_div_cancel hC_pos.ne'
    rw [huxx0, zero_sub, neg_neg] at h1
    rwa [h1]
  have hpi3 : 3 < π := Real.pi_gt_three
  have hcos_sq : Real.cos (2 * π * x_star) ^ 2 < 1 / 4 := by
    have hlt : |Real.cos (2 * π * x_star)| < 1 / 2 := by
      have h6 : 6 * |Real.cos (2 * π * x_star)| ≤ |2 * π * Real.cos (2 * π * x_star)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    have hsq := pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    rw [sq_abs] at hsq
    norm_num at hsq
    exact hsq
  have hsin_sq : Real.sin (2 * π * x_star) ^ 2 < 1 / 4 := by
    have hlt : |Real.sin (2 * π * x_star)| < 1 / 2 := by
      have h36 : 36 * |Real.sin (2 * π * x_star)| ≤ |4 * π ^ 2 * Real.sin (2 * π * x_star)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * π ^ 2)]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      linarith
    have hsq := pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    rw [sq_abs] at hsq
    norm_num at hsq
    exact hsq
  linarith [Real.sin_sq_add_cos_sq (2 * π * x_star)]

/-- **Cauchy Counterexample to Literal `∇u ≠ (0, 0)` in Theorem 1.1 (`main.tex:181`, `1016`).**
Combines Theorem 1.3 with `erratum_thm1_1_cauchy_wedge_vanishes_with_nonzero_grad_of_sol` to
exhibit a global classical solution `u_st` of `(1.0.2)` from `canonicalInitialDatum` having a point
`(x_*, t_*) ∈ ℝ × (0, ∞)` where `∇u_st(x_*, t_*) ≠ (0, 0)` yet `(ω₁ ∧ ω₂)_{(x_*, t_*)} = 0`. -/
theorem erratum_thm1_1_cauchy_wedge_vanishes_with_nonzero_grad
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    ∃ u : ℝ → PeriodicSobolev 4,
      IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
        (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) canonicalInitialDatum ⊤ u ∧
      let u_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u
      ∃ p_star ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ),
        (partialX u_st p_star, partialT u_st p_star) ≠ (0, 0) ∧
        (novikovOmega1 m₁ u_st p_star).wedge (novikovOmega2 m₁ μ ε u_st p_star) = 0 := by
  rcases canonicalInitialDatum_satisfies_hypotheses with ⟨_, _, hm₀_pos⟩
  obtain ⟨_, _, u, hu, _, _⟩ := thm1_3 canonicalInitialDatum hm₀_pos
  exact ⟨u, hu, erratum_thm1_1_cauchy_wedge_vanishes_with_nonzero_grad_of_sol hm₁ hε hu⟩

/-- **Theorem 1.1 (`\label{thm1.1}`, `main.tex:161-184`, Existence and Uniqueness of Periodic
Pseudospherical Surfaces Emanating from Cauchy Problems).**
Let `u₀ ∈ H^4(𝕊)` be a non-trivial (`u₀ ≠ 0`) and non-constant initial datum with
`u₀(x) - u₀''(x) > 0` for all `x ∈ ℝ`, and fix parameters `m₁ ∈ {-2, 1}`, `μ ∈ ℝ`, `ε ∈ {-1, 1}`
for the Novikov one-form triad `(2.3.6)`. Then there exists a unique global solution `u` of
`(1.0.5)` on `[0, ∞)` whose spacetime realization `u_st` solves the periodic Cauchy problem
`(1.0.2)` classically on `U = ℝ × (0, ∞)`, and the `C¹` `x`-periodic one-forms
`ω₁ = novikovOmega1 m₁ u_st`, `ω₂ = novikovOmega2 m₁ μ ε u_st`, `ω₃ = novikovOmega3 m₁ μ ε u_st`
satisfy `(1.0.4)`, solve the pseudospherical structure equations on `U`, admit a nonempty open
connected coframe domain with nonvanishing `∇u_st` where `ω₃` is the Levi-Civita connection of
`ω₁² + ω₂²`, and around every generic coframe point `p₀ ∈ U` (`ω₁ ∧ ω₂ ≠ 0`) admit local `C^∞`
connection coefficients `a, b, c` on an open neighborhood `V ⊆ U` of `p₀` (`ω₁₃ = a ω₁ + b ω₂`,
`ω₂₃ = b ω₁ + c ω₂`) and a local Bonnet surface immersion `σ` in `ℝ³` of Gaussian curvature
`𝒦 = -1`. -/
theorem thm1_1 (u₀ : PeriodicSobolev 4)
    (hnonconst : ¬ ∃ c : ℝ, ∀ x : ℝ, toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) u₀ x = c)
    (hm₀_pos : ∀ x : ℝ, 0 < toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4 - 2)
      (novikovMomentum 4 (by norm_num) u₀) x)
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    ∃ u : ℝ → PeriodicSobolev 4,
      IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
        (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ ⊤ u ∧
      (∀ v : ℝ → PeriodicSobolev 4,
        IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
          (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ ⊤ v →
        EqOn v u (Ici 0)) ∧
      let u_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u
      let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioi 0
      let ω₁ := novikovOmega1 m₁ u_st
      let ω₂ := novikovOmega2 m₁ μ ε u_st
      let ω₃ := novikovOmega3 m₁ μ ε u_st
      (IsC31On U u_st ∧
        (∀ p ∈ U, novikovResidual u_st p = 0 ∧ 0 < u_st p) ∧
        (∀ x : ℝ, u_st (x, 0) = toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 4) u₀ x) ∧
        (∀ x : ℝ, ∀ t > 0, u_st (x, t) = u_st (x + 1, t))) ∧
      (ContDiffOn ℝ 1 ω₁ U ∧ ContDiffOn ℝ 1 ω₂ U ∧ ContDiffOn ℝ 1 ω₃ U ∧
        (∀ x t : ℝ,
          (coeffDx ω₁ (x + 1, t) = coeffDx ω₁ (x, t) ∧
            coeffDy ω₁ (x + 1, t) = coeffDy ω₁ (x, t)) ∧
          (coeffDx ω₂ (x + 1, t) = coeffDx ω₂ (x, t) ∧
            coeffDy ω₂ (x + 1, t) = coeffDy ω₂ (x, t)) ∧
          (coeffDx ω₃ (x + 1, t) = coeffDx ω₃ (x, t) ∧
            coeffDy ω₃ (x + 1, t) = coeffDy ω₃ (x, t))) ∧
        (∃ μ₁ η₁ μ₂ η₂ : ℝ, ∀ p : ℝ × ℝ,
          coeffDx ω₁ p = μ₁ * coeffDx ω₁ p + η₁ ∧
          coeffDx ω₂ p = μ₂ * coeffDx ω₁ p + η₂)) ∧
      (IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ ∧
        IsOpen {p ∈ U | (ω₁ p).wedge (ω₂ p) ≠ 0} ∧
        (∃ V_conn ⊆ {p ∈ U | (ω₁ p).wedge (ω₂ p) ≠ 0},
          IsOpen V_conn ∧ IsConnected V_conn ∧
          ∀ p ∈ V_conn, (partialX u_st p, partialT u_st p) ≠ (0, 0)) ∧
        (∀ p ∈ {p ∈ U | (ω₁ p).wedge (ω₂ p) ≠ 0}, ω₃ p = leviCivitaForm ω₁ ω₂ p)) ∧
      (∀ p₀ ∈ {p ∈ U | (ω₁ p).wedge (ω₂ p) ≠ 0},
        ∃ V ⊆ U, IsOpen V ∧ p₀ ∈ V ∧
          ∃ a b c : ℝ × ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) a V ∧ ContDiffOn ℝ (⊤ : ℕ∞) b V ∧
              ContDiffOn ℝ (⊤ : ℕ∞) c V ∧
            (∀ p ∈ V, a p * c p ≠ 0 ∧ b p ≠ 0) ∧ IsCoframeOn V ω₁ ω₂ ∧
            IsSurfaceFrameFormsOn V ω₁ ω₂ ω₃ (a • ω₁ + b • ω₂) (b • ω₁ + c • ω₂) ∧
            ∃ W ⊆ V, IsOpen W ∧ IsConnected W ∧ p₀ ∈ W ∧
              ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³,
                RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₃
                  (a • ω₁ + b • ω₂) (b • ω₁ + c • ω₂) ∧
                ∀ p ∈ W, ParametricSurface.gaussCurvature (σ ∘ planeEquivEuclidean.symm)
                  (planeEquivEuclidean p) = -1) := by
  obtain ⟨_, _, u, hu, huniq, _, hc31, _, hinit, hres_pos⟩ := thm1_3 u₀ hm₀_pos
  refine ⟨u, hu, huniq, ?_⟩
  intro u_st U ω₁ ω₂ ω₃
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioi
  have hper : IsXPeriodic u_st :=
    isXPeriodic_iff.mpr fun x t ↦ periodic_toPeriodicFun 1 _ (u t) x
  have hres : ∀ p ∈ U, novikovResidual u_st p = 0 := fun p hp ↦ (hres_pos p hp).1
  rcases contDiffOn_novikovForms hc31 m₁ μ ε with ⟨hc1, hc2, hc3⟩
  have htriad : IsPseudosphericalTriadOn U ω₁ ω₂ ω₃ :=
    (isPseudosphericalTriadOn_novikov_iff hU_open hc31 hm₁ hε).2.mpr hres
  have hnonconst_U : ¬ ∃ c : ℝ, ∀ p ∈ U, u_st p = c := by
    rintro ⟨c, hc⟩
    apply hnonconst
    refine ⟨c, fun x ↦ ?_⟩
    rw [← hinit x]
    let ev_x : PeriodicSobolev 4 →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
        (toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 4))
    have hcont_t : ContinuousWithinAt (fun t ↦ u_st (x, t)) (Ici 0) 0 := by
      have hev_eq : (ev_x ∘ u) = fun t ↦ u_st (x, t) := by
        ext t
        simp only [ev_x, u_st, novikovSpacetime_apply, Function.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, ← toPeriodicFun_def]
      rw [← hev_eq, ← lifespanIco_top]
      exact ev_x.continuous.continuousAt.comp_continuousWithinAt (hu.continuousOn 0 (by simp))
    have hlim : Tendsto (fun t ↦ u_st (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (u_st (x, 0))) :=
      hcont_t.mono Ioi_subset_Ici_self
    have hconst_lim : Tendsto (fun t ↦ u_st (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun t ht ↦ (hc (x, t) ⟨trivial, ht⟩).symm))
    exact tendsto_nhds_unique hlim hconst_lim
  obtain ⟨V_conn, hV_U, hV_open, hV_conn, hV_gen, hV_grad, _⟩ :=
    exists_open_coframe_of_periodic_nonconst isOpen_Ioi isConnected_Ioi hc31 hper hres
      hnonconst_U hm₁ hε
  have hgen_open : IsOpen {p ∈ U | (ω₁ p).wedge (ω₂ p) ≠ 0} := by
    have hdet_cont : ContinuousOn (fun p ↦
        coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p) U :=
      ((contDiffOn_planeOneForm_iff.mp hc1).1.continuousOn.mul
        (contDiffOn_planeOneForm_iff.mp hc2).2.continuousOn).sub
        ((contDiffOn_planeOneForm_iff.mp hc1).2.continuousOn.mul
          (contDiffOn_planeOneForm_iff.mp hc2).1.continuousOn)
    have heq_set : {p ∈ U | (ω₁ p).wedge (ω₂ p) ≠ 0} =
        {p ∈ U | coeffDx ω₁ p * coeffDy ω₂ p - coeffDy ω₁ p * coeffDx ω₂ p ≠ 0} := by
      ext p; simp [wedge_ne_zero_iff_det_ne_zero]
    rw [heq_set]
    exact hdet_cont.isOpen_inter_preimage hU_open isOpen_ne
  refine ⟨⟨hc31, hres_pos, hinit, fun x t _ ↦ (isXPeriodic_iff.mp hper x t).symm⟩,
    ⟨hc1, hc2, hc3, fun x t ↦ by
        rcases novikovForms_xPeriodic hper m₁ μ ε x t with ⟨h1, h2, h3⟩
        exact ⟨⟨congrArg (fun β ↦ β (fun _ ↦ (1, 0))) h1,
            congrArg (fun β ↦ β (fun _ ↦ (0, 1))) h1⟩,
          ⟨congrArg (fun β ↦ β (fun _ ↦ (1, 0))) h2,
            congrArg (fun β ↦ β (fun _ ↦ (0, 1))) h2⟩,
          ⟨congrArg (fun β ↦ β (fun _ ↦ (1, 0))) h3,
            congrArg (fun β ↦ β (fun _ ↦ (0, 1))) h3⟩⟩,
      ⟨1, 0, μ, ε * m₁ * √(1 + μ ^ 2), fun p ↦ novikov_dx_linear_relation m₁ μ ε u_st p⟩⟩,
    ⟨htriad, hgen_open,
      ⟨V_conn, fun p hp ↦ ⟨hV_U hp, isNovikovGenericOn_iff.mp hV_gen p hp⟩,
        hV_open, hV_conn, hV_grad⟩,
      fun p hp ↦ (isPseudosphericalTriadOn_iff_isIntrinsicSurfaceTriadOn.mp htriad)
        |>.conn_eq_leviCivitaForm hp.1 hp.2⟩,
    fun p₀ hp₀ ↦ exists_local_novikov_pseudospherical_surface hU_open hc31 hres hm₁ hε hp₀.1 hp₀.2⟩

/-- **Section 5 Uniqueness Remark (`main.tex:1111-1113`).**
1. Because the solution `u` of `(1.0.5)` emanating from `u₀ ∈ H^4(𝕊)` is unique on `lifespanIco T`
   (by Theorem 1.2), any two solutions `u₁, u₂` produce identical one-forms `(ω₁, ω₂, ω₃)` of
   `(2.3.6)` on `U = ℝ × novikovOpenStrip T` for fixed parameters `(m₁, μ, ε)`.
2. Moreover, on any open coframe domain `V ⊆ U` (`IsCoframeOn V ω₁ ω₂`), the Levi-Civita connection
   one-form `ω₃` and Gaussian curvature `K = -1` are uniquely determined by `(ω₁, ω₂)`: any
   `ω₃'` and `K'` satisfying `IsIntrinsicSurfaceTriadOn V ω₁ ω₂ ω₃' K'` obey `ω₃' = ω₃` and
   `K' = -1` on `V`. -/
theorem remark_sec5_uniqueness (u₀ : PeriodicSobolev 4) {T : ℝ≥0∞}
    {u₁ u₂ : ℝ → PeriodicSobolev 4}
    (hu₁ : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ T u₁)
    (hu₂ : IsQuasilinearSolutionOn (inclusion (by norm_num : (4 : ℝ) - 1 ≤ 4))
      (novikovOpAY 4 (by norm_num)) (novikovForcing 4 (by norm_num)) u₀ T u₂)
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ novikovOpenStrip T
    let u₁_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u₁
    let u₂_st := novikovSpacetime 4 (by norm_num : (1 / 2 : ℝ) < 4) u₂
    EqOn u₁ u₂ (lifespanIco T) ∧
      (∀ p ∈ U,
        novikovOmega1 m₁ u₁_st p = novikovOmega1 m₁ u₂_st p ∧
        novikovOmega2 m₁ μ ε u₁_st p = novikovOmega2 m₁ μ ε u₂_st p ∧
        novikovOmega3 m₁ μ ε u₁_st p = novikovOmega3 m₁ μ ε u₂_st p) ∧
      (∀ (V : Set (ℝ × ℝ)), V ⊆ U → IsOpen V →
        IsCoframeOn V (novikovOmega1 m₁ u₁_st) (novikovOmega2 m₁ μ ε u₁_st) →
        ∀ (ω₃' : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (K' : ℝ × ℝ → ℝ),
          IsIntrinsicSurfaceTriadOn V (novikovOmega1 m₁ u₁_st) (novikovOmega2 m₁ μ ε u₁_st)
            ω₃' K' →
          ∀ p ∈ V, ω₃' p = novikovOmega3 m₁ μ ε u₁_st p ∧ K' p = -1) := by
  intro U u₁_st u₂_st
  obtain ⟨sol4, _, _, hmax4, _, _⟩ := thm1_2 4 (by norm_num)
  have heq1 := (hmax4 u₀ T u₁ hu₁).2
  have heq2 := (hmax4 u₀ T u₂ hu₂).2
  have heq12 : EqOn u₁ u₂ (lifespanIco T) := fun t ht ↦ (heq1 ht).trans (heq2 ht).symm
  have hU_open : IsOpen U := isOpen_univ.prod (isOpen_novikovOpenStrip T)
  have heq_st : EqOn u₁_st u₂_st U := fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
    dsimp only [u₁_st, u₂_st]
    rw [novikovSpacetime_apply, novikovSpacetime_apply,
      heq12 (novikovOpenStrip_subset_lifespanIco T ht)]
  refine ⟨heq12, fun p hp ↦ ?_, fun V hV_U hV_open hcof ω₃' K' htriad' p hp ↦ ?_⟩
  · have hnhds : u₁_st =ᶠ[𝓝 p] u₂_st :=
      Filter.eventually_of_mem (hU_open.mem_nhds hp) fun q hq ↦ heq_st hq
    have hpx_nhds : partialX u₁_st =ᶠ[𝓝 p] partialX u₂_st := by
      filter_upwards [hU_open.mem_nhds hp] with q hq
      rw [partialX_apply, partialX_apply]
      exact Filter.EventuallyEq.deriv_eq <|
        ((continuous_id.prodMk continuous_const).continuousAt.eventually
          (Filter.eventually_of_mem (hU_open.mem_nhds hq) fun z hz ↦ heq_st hz))
    have hpx : partialX u₁_st p = partialX u₂_st p := hpx_nhds.eq_of_nhds
    have hpxx : iterPartialX 2 u₁_st p = iterPartialX 2 u₂_st p := by
      rw [iterPartialX_two, iterPartialX_two, partialX_apply, partialX_apply]
      exact Filter.EventuallyEq.deriv_eq <|
        ((continuous_id.prodMk continuous_const).continuousAt.eventually hpx_nhds)
    have h12 : u₁_st p = u₂_st p := heq_st hp
    have hpsi : novikovPsi m₁ u₁_st p = novikovPsi m₁ u₂_st p := by
      rw [novikovPsi_def, novikovPsi_def, h12, hpx]
    refine ⟨?_, ?_, ?_⟩ <;> (ext v; rw [apply_eq_coeffDx_mul_add_coeffDy_mul,
      apply_eq_coeffDx_mul_add_coeffDy_mul]; simp only [coeffDx_novikovOmega1,
        coeffDy_novikovOmega1, coeffDx_novikovOmega2, coeffDy_novikovOmega2,
        coeffDx_novikovOmega3, coeffDy_novikovOmega3, h12, hpxx, hpsi])
  · rcases isC31On_and_residual_novikovSpacetime hu₁ with ⟨hc31, _, _, hres⟩
    have htriad_U : IsPseudosphericalTriadOn U
        (novikovOmega1 m₁ u₁_st) (novikovOmega2 m₁ μ ε u₁_st) (novikovOmega3 m₁ μ ε u₁_st) :=
      (isPseudosphericalTriadOn_novikov_iff hU_open hc31 hm₁ hε).2.mpr hres
    have htriad_V : IsIntrinsicSurfaceTriadOn V
        (novikovOmega1 m₁ u₁_st) (novikovOmega2 m₁ μ ε u₁_st) (novikovOmega3 m₁ μ ε u₁_st)
        (fun _ ↦ -1) :=
      fun q hq ↦ (isPseudosphericalTriadOn_iff_isIntrinsicSurfaceTriadOn.mp htriad_U) q (hV_U hq)
    exact ⟨htriad'.conn_unique hcof htriad_V hp,
      htriad'.curvature_unique hV_open hcof htriad_V hp⟩

end Papers.arxiv_2309_06291

end

