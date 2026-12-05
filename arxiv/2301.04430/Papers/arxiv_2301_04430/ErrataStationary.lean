module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.StationaryOptimality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.OrderClosed

/-!
# Counterexamples for `claim:tL=0` Boundary and Non-Smooth Stationary Optimality

Formal counterexamples demonstrating that literal `claim:tL=0` (`arXiv:2301.04430v1`,
`main.tex` L2137–2149) fails unconditionally in two complementary regimes under all standing
assumptions (`ErrorSuffStatAssump`, `StrictCommDelayAssump`, `MarkovNetworkAssump`,
`StrictConvexOn tildeT`, and `StrictPseudoconvexStationaryAssump`) under standard Lean axioms:

1. **Boundary minimizer even in smooth 1C1NS**: at `r = rMin N h`, `optWctLeftDeriv r ≤ 0`
   (as `⊥ ≤ 0`) and `0 ≤ optWctRightDeriv r` hold while `tildeT` is `C^∞` on `RPolicyBox`, yet
   `fderivWithin ℝ tildeT (RPolicyBox ...) (rv r) ≠ 0`, no points `r' < rMin N h` belong to the
   domain `[rMin, rMax]` (or are realizable in `RPolicyBox`), and the smooth linear 1C1NS curve
   satisfies `fderivWithin ℝ tildeT RPolicyBox (rv r) vL > 0`.
2. **Interior non-differentiability with monotone `ℓ_∞` norm**: with `m = 2`, `C = Fin 1`,
   `N v = max |v 0| |v 1|`, and strictly convex strictly decreasing quadratic `d_dur`, the
   strictly convex proxy `tildeT` attains its unique stationary point at an interior
   `r₁ ∈ (rMin, rMax)` with `rv r₁ ∈ interior RPolicyBox` and
   `optWctLeftDeriv r₁ = 0 = optWctRightDeriv r₁`, yet `tildeT` is not differentiable at
   `rv r₁` (`¬ DifferentiableAt ℝ tildeT (rv r₁)`).

## Main declarations

- `erratum_claim_tL0_boundary_and_nonsmooth`.

## Source correspondence

- `claim:tL=0` (`main.tex` L2137–2149): `erratum_claim_tL0_boundary_and_nonsmooth`.

## Formalization notes

Documents and refutes literal `claim:tL=0` (`README.md#formalization-notes` §6), complementing the
guarded smooth
interior version `claim_tildeT_stationary_of_optWctDeriv` in `StationaryOptimality.lean`.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Shared Local Helpers -/

private lemma stat_errorSuffStatAssump_ten (m : ℕ) (hm : 0 < m)
    {N : (Fin m → ℝ) → ℝ} (hN : MonotoneNorm m N) :
    ErrorSuffStatAssump m 1 N (fun q ↦ q + 10) where
  hm := hm
  hq_max := zero_lt_one
  hN := hN
  h_pos := by norm_num
  h_cont := continuousOn_id.add continuousOn_const
  h_mono := fun _ _ _ _ hxy ↦ by dsimp only; linarith

private lemma stat_markovNetworkAssump_fin1 :
    MarkovNetworkAssump (Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) := by
  have hsto : ProbabilityTheory.IsStochasticMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    ProbabilityTheory.isStochasticMatrix_one
  have hprim : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsPrimitive :=
    ⟨hsto.nonneg, 1, Nat.zero_lt_one, fun i j ↦ by fin_cases i; fin_cases j; simp⟩
  obtain ⟨hirred, haper⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hprim
  refine ⟨inferInstance, hsto, hirred, haper, ⟨fun _ ↦ zero_le_one, by simp⟩, ?_⟩
  rw [isStationaryMeasure_iff]
  ext v; fin_cases v; simp

private lemma stat_scalarInv_one_add_ten {y : ℝ} (hy : y ∈ Set.Icc (10 : ℝ) 11) :
    scalarInv 1 (fun q ↦ q + 10) y = y - 10 := by
  have hmem : y - 10 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := scalarInv_apply_self (q_max := 1) (h := fun q ↦ q + 10)
    zero_le_one (fun _ _ _ _ hxy ↦ by dsimp only; linarith) hmem
  simpa using h

private lemma stat_euclideanClientNorm_fin1_eq {x : Fin 1 → ℝ} (hx : 0 ≤ x 0) :
    euclideanClientNorm 1 x = x 0 := by
  rw [euclideanClientNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq hx]

/-! ### 2. Smooth 1C1NS Boundary Failure at `r = rMin` -/

private lemma claim_tL0_smooth_boundary_witness :
    ∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (M : Matrix (Fin 1) (Fin 1) ℝ) (μ : Fin 1 → ℝ) (rv : ℝ → Fin 1 → Fin 1 → ℝ),
      ErrorSuffStatAssump 1 q_max N h ∧
      StrictCommDelayAssump 1 q_max h d_dur ∧
      MarkovNetworkAssump (Fin 1) M μ ∧
      ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max) ∧
      RadialUniqueStationaryAssump (Fin 1) 1 q_max N h d_dur μ ∧
      StrictConvexOn ℝ (RPolicyBox (Fin 1) 1 h q_max) (tildeT N h q_max d_dur μ) ∧
      StrictPseudoconvexStationaryAssump (Fin 1) 1 q_max N h d_dur μ ∧
      MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox (Fin 1) 1 h q_max) ∧
      (∀ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
        tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r ∧
        tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = optDelayCurve q_max N h d_dur μ r) ∧
      (optWctLeftDeriv q_max N h d_dur μ (rMin N h) ≤ 0 ∧
        0 ≤ optWctRightDeriv q_max N h d_dur μ (rMin N h)) ∧
      DifferentiableWithinAt ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
        (rv (rMin N h)) ∧
      fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
        (rv (rMin N h)) ≠ 0 ∧
      Set.Iio (rMin N h) ∩ Set.Icc (rMin N h) (rMax N h q_max) = ∅ ∧
      (∀ r' < rMin N h, ∀ y ∈ RPolicyBox (Fin 1) 1 h q_max,
        tildeR N h μ (fun c ↦ vecInv q_max h (y c)) ≠ r') ∧
      HasDerivWithinAt rv (fun _ _ ↦ 1) (Set.Iio (rMin N h)) (rMin N h) ∧
      0 < fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
        (rv (rMin N h)) (fun _ _ ↦ 1) := by
  let q_max : ℝ := 1
  let N := euclideanClientNorm 1
  let h : ℝ → ℝ := fun q ↦ q + 10
  let d_dur : (Fin 1 → ℝ) → Fin 1 → ℝ := fun q _ ↦ 11 - q 0 + q 0 ^ 2 / 4
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  let rv : ℝ → Fin 1 → Fin 1 → ℝ := fun r _ _ ↦ r
  have hass := stat_errorSuffStatAssump_ten 1 Nat.zero_lt_one (monotoneNorm_euclideanClientNorm 1)
  have hM := stat_markovNetworkAssump_fin1
  have hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0| := fun v ↦ by
    dsimp only [N]
    rw [euclideanClientNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hd_form (c : Fin 1) {r : Fin 1 → ℝ} (hr : r ∈ RVecSet 1 h q_max) :
      d_dur (vecInv q_max h r) c = 11 - (r 0 - 10) + (r 0 - 10) ^ 2 / 4 := by
    have hr0 : r 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    dsimp only [d_dur]
    rw [vecInv_apply, stat_scalarInv_one_add_ten hr0]
  have hd : StrictCommDelayAssump 1 q_max h d_dur := by
    refine StrictCommDelayAssump.mk' ⟨10, 12, by norm_num, by norm_num, fun q hq _ ↦ ?_⟩ ?_ ?_ ?_
    · have hq0 := (mem_compVecSet_iff.mp hq) 0
      dsimp only [d_dur]
      exact ⟨by nlinarith [hq0.1, hq0.2], by nlinarith [hq0.1, hq0.2]⟩
    · intro _
      dsimp only [d_dur]
      exact (((continuous_const.sub (continuous_apply 0)).add
        (((continuous_apply 0).pow 2).div_const 4))).continuousOn
    · intro c
      refine ⟨convex_rVecSet 1 h q_max, fun r₁ hr₁ r₂ hr₂ hne u v hu hv huv ↦ ?_⟩
      have hmid : u • r₁ + v • r₂ ∈ RVecSet 1 h q_max :=
        (convex_rVecSet 1 h q_max) hr₁ hr₂ hu.le hv.le huv
      dsimp only
      rw [hd_form c hr₁, hd_form c hr₂, hd_form c hmid]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne0 : r₁ 0 ≠ r₂ 0 :=
        fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      have hpos : 0 < u * v * (1 / 4 : ℝ) * (r₁ 0 - r₂ 0) ^ 2 :=
        mul_pos (mul_pos (mul_pos hu hv) (by norm_num)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0))
      have hid : u * (11 - (r₁ 0 - 10) + (r₁ 0 - 10) ^ 2 / 4) +
          v * (11 - (r₂ 0 - 10) + (r₂ 0 - 10) ^ 2 / 4) -
          (11 - (u * r₁ 0 + v * r₂ 0 - 10) + (u * r₁ 0 + v * r₂ 0 - 10) ^ 2 / 4) =
          u * v * (1 / 4 : ℝ) * (r₁ 0 - r₂ 0) ^ 2 := by
        rw [show v = 1 - u by linarith]; ring
      change _ < u * _ + v * _
      linarith
    · intro c r₁ hr₁ r₂ hr₂ hle hne
      rw [hd_form c hr₁, hd_form c hr₂]
      have hne0 : r₁ 0 ≠ r₂ 0 :=
        fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      have hlt0 : r₁ 0 < r₂ 0 := lt_of_le_of_ne (hle 0) hne0
      have hr₁_Icc : r₁ 0 ∈ Set.Icc (10 : ℝ) 11 := by
        have h' := hr₁ 0; dsimp only [h, q_max] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      have hr₂_Icc : r₂ 0 ∈ Set.Icc (10 : ℝ) 11 := by
        have h' := hr₂ 0; dsimp only [h, q_max] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      nlinarith [hr₁_Icc.1, hr₁_Icc.2, hr₂_Icc.1, hr₂_Icc.2, hlt0]
  let c00 : (Fin 1 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) 0)
  let F : (Fin 1 → Fin 1 → ℝ) → ℝ := fun x ↦
    c00 x * (11 - (c00 x - 10) + (c00 x - 10) ^ 2 / 4)
  let gF (x : Fin 1 → Fin 1 → ℝ) : (Fin 1 → Fin 1 → ℝ) →L[ℝ] ℝ :=
    ((1 + 3 * (c00 x - 10) + 3 * (c00 x - 10) ^ 2 / 4 : ℝ)) • c00
  have heq : Set.EqOn (tildeT N h q_max d_dur μ) F (RPolicyBox (Fin 1) 1 h q_max) := fun x hx ↦ by
    have hx0 : x 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hx 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hx, Fin.sum_univ_one, Fin.sum_univ_one,
      stat_euclideanClientNorm_fin1_eq (by linarith [hx0.1]), hd_form 0 (hx 0)]
    dsimp only [F, c00, μ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
  have hF_c2 : ContDiff ℝ 2 F := by
    have hc : ContDiff ℝ 2 (fun x ↦ c00 x - 10) := c00.contDiff.sub contDiff_const
    exact c00.contDiff.mul ((contDiff_const.sub hc).add ((hc.pow 2).div_const 4))
  have hC2 : ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max) :=
    hF_c2.contDiffOn.congr heq
  have hderiv : ∀ x ∈ RPolicyBox (Fin 1) 1 h q_max, HasFDerivAt F (gF x) x := fun x _ ↦ by
    have hsub : HasFDerivAt (fun w ↦ c00 w - 10) c00 x := c00.hasFDerivAt.sub_const (10 : ℝ)
    have hsq : HasFDerivAt (fun w ↦ (c00 w - 10) ^ 2) ((2 * (c00 x - 10)) • c00) x := by
      simpa [pow_one] using hsub.pow 2
    have hD : HasFDerivAt (fun w ↦ 11 - (c00 w - 10) + (c00 w - 10) ^ 2 / 4)
        ((-1 + (c00 x - 10) / 2) • c00) x := by
      have h1 := (hsub.neg.const_add (11 : ℝ)).add (hsq.const_mul (1 / 4 : ℝ))
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
      · simp only [Pi.add_apply, Pi.neg_apply]; ring
      · ext v; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
    have hmul := c00.hasFDerivAt.mul hD
    refine hmul.congr_fderiv ?_
    ext v
    simp only [gF, add_apply, smul_apply, smul_eq_mul]
    ring
  have hne_rad : ∀ x ∈ RPolicyBox (Fin 1) 1 h q_max, gF x x ≠ 0 := fun x hx ↦ by
    have hx0 : x 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hx 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hc : c00 x ∈ Set.Icc (10 : ℝ) 11 := by simpa [c00] using hx0
    have hpos : 0 < (1 + 3 * (c00 x - 10) + 3 * (c00 x - 10) ^ 2 / 4) * c00 x := by
      nlinarith [hc.1, hc.2, sq_nonneg (c00 x - 10)]
    simpa [gF] using hpos.ne'
  have hrad : RadialUniqueStationaryAssump (Fin 1) 1 q_max N h d_dur μ :=
    radialUniqueStationaryAssump_of_fderiv_ne_zero (by norm_num [h]) heq hderiv hne_rad
  have hT_scvx : StrictConvexOn ℝ (RPolicyBox (Fin 1) 1 h q_max) (tildeT N h q_max d_dur μ) := by
    refine ⟨convex_rPolicyBox (Fin 1) 1 h q_max, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hmid : a • x + b • y ∈ RPolicyBox (Fin 1) 1 h q_max :=
      (convex_rPolicyBox (Fin 1) 1 h q_max) hx hy ha.le hb.le hab
    rw [heq hx, heq hy, heq hmid]
    set u := x 0 0 - 10; set w := y 0 0 - 10
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
      have h' := hx 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hw : w ∈ Set.Icc (0 : ℝ) 1 := by
      have h' := hy 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hduw : u - w ≠ 0 := fun h0 ↦ hxy (funext fun c ↦ funext fun j ↦ by
      rw [Fin.eq_zero c, Fin.eq_zero j]; linarith)
    set t : ℝ := (1 + a) / 3
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    set m₀ : ℝ := (1 - t) * w + t * u
    have hm₀ : m₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hw.1, hu.1, ht.1, ht.2], by nlinarith [hw.2, hu.2, ht.1, ht.2]⟩
    have hid : a * F x + b * F y - F (a • x + b • y) =
        (a * b / 2) * (3 + 3 / 2 * m₀) * (u - w) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      have hx00 : x 0 0 = u + 10 := by dsimp [u]; ring
      have hy00 : y 0 0 = w + 10 := by dsimp [w]; ring
      dsimp only [F, c00]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx00, hy00]
      rw [hb_eq]
      dsimp only [m₀, t]
      ring
    have hpos : 0 < (a * b / 2) * (3 + 3 / 2 * m₀) * (u - w) ^ 2 :=
      mul_pos (mul_pos (div_pos (mul_pos ha hb) two_pos) (by linarith [hm₀.1]))
        (sq_pos_of_ne_zero hduw)
    change F (a • x + b • y) < a * F x + b * F y
    linarith
  have hstat := StrictPseudoconvexStationaryAssump.of_strictConvexOn hT_scvx
  have hrmin : rMin N h = 10 := by
    dsimp only [N]
    rw [rMin_def, stat_euclideanClientNorm_fin1_eq (by norm_num [h])]; norm_num [h]
  have hrmax : rMax N h q_max = 11 := by
    dsimp only [N]
    rw [rMax_def, stat_euclideanClientNorm_fin1_eq (by norm_num [h, q_max])]; norm_num [h, q_max]
  have hrv_maps : MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox (Fin 1) 1 h q_max) :=
    fun r hr _ _ ↦ by
      rw [hrmin, hrmax] at hr
      dsimp only [rv, h, q_max]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcurve {r : ℝ} (hr : r ∈ Set.Icc (10 : ℝ) 11) :
      optDelayCurve q_max N h d_dur μ r = 11 - (r - 10) + (r - 10) ^ 2 / 4 := by
    rw [optDelayCurve_subsingleton hass hN1 (0 : Fin 1) rfl
      ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    dsimp only [d_dur]
    rw [stat_scalarInv_one_add_ten hr]
  have hrv_prop : ∀ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
      tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r ∧
      tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = optDelayCurve q_max N h d_dur μ r := by
    intro r hr
    have hr10 : r ∈ Set.Icc (10 : ℝ) 11 := by rwa [hrmin, hrmax] at hr
    refine ⟨?_, ?_⟩
    · rw [tildeR_vecInv_eq_on_rPolicyBox hass μ (hrv_maps hr), Fin.sum_univ_one]
      dsimp only [μ, rv]
      rw [one_mul, stat_euclideanClientNorm_fin1_eq (by linarith [hr10.1])]
    · rw [tildeD_apply, Fin.sum_univ_one, hcurve hr10]
      dsimp only [μ, rv]
      rw [one_mul, hd_form 0 (hrv_maps hr 0)]
  have hderivs : optWctLeftDeriv q_max N h d_dur μ (rMin N h) ≤ 0 ∧
      0 ≤ optWctRightDeriv q_max N h d_dur μ (rMin N h) := by
    refine (isFFWFixedPoint_optDelayCurve_iff hass hd.commDelay hM
      ⟨le_rfl, hass.rMin_lt_rMax.le⟩).mp ?_
    rw [isFFWFixedPoint_iff]
    refine ⟨subset_convFeasibleSet _ _ _ _ _
      (optDelayCurve_mem_feasibleSet hass hd.commDelay hM ⟨le_rfl, hass.rMin_lt_rMax.le⟩),
      fun v hv ↦ ?_⟩
    have hp := pos_of_mem_convFeasibleSet hass hd.commDelay hM hv
    have hfd := optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hv
    have hv1 : v.1 ∈ Set.Icc (10 : ℝ) 11 := by rw [← hrmin, ← hrmax]; exact ⟨hp.1, hp.2.1⟩
    have hc10 : optDelayCurve q_max N h d_dur μ 10 = 11 := by
      rw [hcurve (by norm_num)]; norm_num
    have hcv : 11 - (v.1 - 10) + (v.1 - 10) ^ 2 / 4 ≤ v.2 := by
      rwa [hcurve hv1] at hfd
    simp only [pairDot_apply, gradProdObj_apply]
    rw [hrmin, hc10]
    nlinarith [hv1.1, sq_nonneg (v.1 - 10), hcv]
  have hfw : DifferentiableWithinAt ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
      (rv (rMin N h)) ∧
      fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
        (rv (rMin N h)) (fun _ _ ↦ 1) = 1 := by
    have hmem0 : rv (rMin N h) ∈ RPolicyBox (Fin 1) 1 h q_max :=
      hrv_maps ⟨le_rfl, hass.rMin_lt_rMax.le⟩
    have hfw_at := (hderiv (rv (rMin N h)) hmem0).hasFDerivWithinAt.congr heq (heq hmem0)
    have heq_fd := hfw_at.fderivWithin (uniqueDiffOn_rPolicyBox (Fin 1) 1
      hass.h_zero_lt_h_q_max _ hmem0)
    refine ⟨hfw_at.differentiableWithinAt, ?_⟩
    rw [heq_fd]
    dsimp only [gF, c00, rv]
    rw [hrmin]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    norm_num
  have hfderiv_ne : fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
      (rv (rMin N h)) ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg DFunLike.coe h0) (fun _ _ ↦ 1)
    rw [hfw.2] at hval
    norm_num at hval
  have hIio_emp : Set.Iio (rMin N h) ∩ Set.Icc (rMin N h) (rMax N h q_max) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, _⟩ ↦ not_lt_of_ge h2 h1
  have hno_left : ∀ r' < rMin N h, ∀ y ∈ RPolicyBox (Fin 1) 1 h q_max,
      tildeR N h μ (fun c ↦ vecInv q_max h (y c)) ≠ r' := by
    intro r' hr' y hy heq_r
    rw [tildeR_vecInv_eq_on_rPolicyBox hass μ hy, Fin.sum_univ_one] at heq_r
    have hy0 : 10 ≤ y 0 0 := by have h' := hy 0 0; dsimp only [h] at h'; linarith [h'.1]
    dsimp only [μ] at heq_r
    rw [one_mul, stat_euclideanClientNorm_fin1_eq (by linarith)] at heq_r
    linarith [hrmin]
  have hrv_deriv : HasDerivWithinAt rv (fun _ _ ↦ 1) (Set.Iio (rMin N h)) (rMin N h) := by
    have h1 := ((hasDerivAt_id' (rMin N h)).smul_const
      (fun _ _ : Fin 1 ↦ (1 : ℝ))).hasDerivWithinAt (s := Set.Iio (rMin N h))
    exact (h1.congr (fun y _ ↦ funext fun _ ↦ funext fun _ ↦ (mul_one y).symm)
      (funext fun _ ↦ funext fun _ ↦ (mul_one _).symm)).congr_deriv (one_smul ℝ _)
  exact ⟨q_max, N, h, d_dur, M, μ, rv, hass, hd, hM, hC2, hrad, hT_scvx, hstat,
    hrv_maps, hrv_prop, hderivs, hfw.1, hfderiv_ne, hIio_emp, hno_left, hrv_deriv,
    by rw [hfw.2]; exact zero_lt_one⟩

/-! ### 3. Interior Non-Differentiability Under Monotone `ℓ_∞` Norm -/

private lemma strictConvexOn_cubic_box (a : ℝ) :
    ∀ x₀ x₁ y₀ y₁ u v : ℝ, x₀ ∈ Set.Icc (10 : ℝ) 11 → x₁ ∈ Set.Icc (10 : ℝ) 11 →
      y₀ ∈ Set.Icc (10 : ℝ) 11 → y₁ ∈ Set.Icc (10 : ℝ) 11 → (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 > 0 →
      0 < u → 0 < v → u + v = 1 →
      (u * x₀ + v * y₀) * ((u * x₀ + v * y₀ - 23 / 2) ^ 2 + (u * x₁ + v * y₁ - 23 / 2) ^ 2 + 40) <
        u * (x₀ * ((x₀ - 23 / 2) ^ 2 + (x₁ - 23 / 2) ^ 2 + 40)) +
          v * (y₀ * ((y₀ - 23 / 2) ^ 2 + (y₁ - 23 / 2) ^ 2 + 40)) := by
  intro x₀ x₁ y₀ y₁ u v hx₀ hx₁ hy₀ hy₁ hne hu hv huv
  have _ := a
  set t : ℝ := (1 + u) / 3
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  set m₀ : ℝ := (1 - t) * y₀ + t * x₀
  set m₁ : ℝ := (1 - t) * y₁ + t * x₁
  have hm₀ : m₀ ∈ Set.Icc (10 : ℝ) 11 :=
    ⟨by nlinarith [hy₀.1, hx₀.1, ht.1, ht.2], by nlinarith [hy₀.2, hx₀.2, ht.1, ht.2]⟩
  have hm₁ : m₁ ∈ Set.Icc (10 : ℝ) 11 :=
    ⟨by nlinarith [hy₁.1, hx₁.1, ht.1, ht.2], by nlinarith [hy₁.2, hx₁.2, ht.1, ht.2]⟩
  set d₀ : ℝ := x₀ - y₀
  set d₁ : ℝ := x₁ - y₁
  set A00 : ℝ := 6 * m₀ - 46
  set A11 : ℝ := 2 * m₀
  set B01 : ℝ := 2 * m₁ - 23
  have hA00 : 14 ≤ A00 := by dsimp [A00]; linarith [hm₀.1]
  have hA11 : 20 ≤ A11 := by dsimp [A11]; linarith [hm₀.1]
  have hB01 : |2 * B01| ≤ 6 := by rw [abs_le]; dsimp [B01]; constructor <;> linarith [hm₁.1, hm₁.2]
  have hcross : -3 * (d₀ ^ 2 + d₁ ^ 2) ≤ 2 * B01 * d₀ * d₁ := by
    have h1 : |2 * B01 * d₀ * d₁| ≤ 6 * |d₀ * d₁| := by
      rw [mul_assoc (2 * B01), abs_mul]
      exact mul_le_mul_of_nonneg_right hB01 (abs_nonneg _)
    have h2 : 2 * |d₀ * d₁| ≤ d₀ ^ 2 + d₁ ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|d₀| - |d₁|), sq_abs d₀, sq_abs d₁]
    linarith [neg_le_abs (2 * B01 * d₀ * d₁)]
  have hQ : 0 < A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2 := by
    have hdiag : 14 * d₀ ^ 2 + 20 * d₁ ^ 2 ≤ A00 * d₀ ^ 2 + A11 * d₁ ^ 2 := by
      nlinarith [sq_nonneg d₀, sq_nonneg d₁, hA00, hA11]
    linarith only [hdiag, hcross, hne, sq_nonneg d₀, sq_nonneg d₁]
  have hcubic : u * (x₀ * ((x₀ - 23 / 2) ^ 2 + (x₁ - 23 / 2) ^ 2 + 40)) +
      v * (y₀ * ((y₀ - 23 / 2) ^ 2 + (y₁ - 23 / 2) ^ 2 + 40)) -
      ((u * x₀ + v * y₀) *
        ((u * x₀ + v * y₀ - 23 / 2) ^ 2 + (u * x₁ + v * y₁ - 23 / 2) ^ 2 + 40)) =
      (u * v / 2) * (A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2) := by
    have hv_eq : v = 1 - u := by linarith
    rw [hv_eq]
    dsimp only [A00, A11, B01, d₀, d₁, m₀, m₁, t]
    ring
  have habQ : 0 < (u * v / 2) * (A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2) :=
    mul_pos (div_pos (mul_pos hu hv) two_pos) hQ
  linarith

private lemma claim_tL0_linf_nonsmooth_witness :
    ∃ (q_max : ℝ) (N : (Fin 2 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 2 → ℝ) → Fin 1 → ℝ)
      (M : Matrix (Fin 1) (Fin 1) ℝ) (μ : Fin 1 → ℝ) (rv : ℝ → Fin 1 → Fin 2 → ℝ) (r₁ : ℝ),
      ErrorSuffStatAssump 2 q_max N h ∧
      StrictCommDelayAssump 2 q_max h d_dur ∧
      MarkovNetworkAssump (Fin 1) M μ ∧
      StrictConvexOn ℝ (RPolicyBox (Fin 1) 2 h q_max) (tildeT N h q_max d_dur μ) ∧
      StrictPseudoconvexStationaryAssump (Fin 1) 2 q_max N h d_dur μ ∧
      r₁ ∈ Set.Ioo (rMin N h) (rMax N h q_max) ∧
      MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox (Fin 1) 2 h q_max) ∧
      rv r₁ ∈ interior (RPolicyBox (Fin 1) 2 h q_max) ∧
      (∀ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
        tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r ∧
        tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = optDelayCurve q_max N h d_dur μ r ∧
        ∀ y ∈ RPolicyBox (Fin 1) 2 h q_max,
          tildeR N h μ (fun c ↦ vecInv q_max h (y c)) = r →
          tildeD d_dur μ (fun c ↦ vecInv q_max h (y c)) ≤ optDelayCurve q_max N h d_dur μ r →
          y = rv r) ∧
      (optWctLeftDeriv q_max N h d_dur μ r₁ ≤ 0 ∧
        0 ≤ optWctRightDeriv q_max N h d_dur μ r₁) ∧
      ¬ DifferentiableAt ℝ (tildeT N h q_max d_dur μ) (rv r₁) := by
  let q_max : ℝ := 1
  let N : (Fin 2 → ℝ) → ℝ := fun v ↦ max |v 0| |v 1|
  let h : ℝ → ℝ := fun q ↦ q + 10
  let d_dur : (Fin 2 → ℝ) → Fin 1 → ℝ := fun q _ ↦ (q 0 - 3 / 2) ^ 2 + (q 1 - 3 / 2) ^ 2 + 40
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  let rv : ℝ → Fin 1 → Fin 2 → ℝ := fun r _ _ ↦ r
  let r₁ : ℝ := 21 / 2
  have hN : MonotoneNorm 2 N := {
    map_zero := by simp [N]
    nonneg := fun v ↦ le_max_of_le_left (abs_nonneg _)
    smul := fun c v ↦ by
      dsimp only [N]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_max_of_nonneg |v 0| |v 1| (abs_nonneg c)).symm
    triangle := fun u v ↦ by
      dsimp only [N]
      exact max_le
        ((abs_add_le (u 0) (v 0)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((abs_add_le (u 1) (v 1)).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    eq_zero := fun v hv ↦ by
      dsimp only [N] at hv
      have h0 : |v 0| = 0 := le_antisymm (le_trans (le_max_left _ _) hv.le) (abs_nonneg _)
      have h1 : |v 1| = 0 := le_antisymm (le_trans (le_max_right _ _) hv.le) (abs_nonneg _)
      ext j; fin_cases j
      · exact abs_eq_zero.mp h0
      · exact abs_eq_zero.mp h1
    mono_nonneg := fun u v hu hle ↦ by
      dsimp only [N]
      rw [abs_of_nonneg (hu 0), abs_of_nonneg (hu 1),
        abs_of_nonneg ((hu 0).trans (hle 0)), abs_of_nonneg ((hu 1).trans (hle 1))]
      exact max_le_max (hle 0) (hle 1) }
  have hass := stat_errorSuffStatAssump_ten 2 (by norm_num) hN
  have hM := stat_markovNetworkAssump_fin1
  have hd_form (c : Fin 1) {r : Fin 2 → ℝ} (hr : r ∈ RVecSet 2 h q_max) :
      d_dur (vecInv q_max h r) c = (r 0 - 23 / 2) ^ 2 + (r 1 - 23 / 2) ^ 2 + 40 := by
    have hr0 : r 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hr1 : r 1 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hr 1; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    dsimp only [d_dur]
    rw [vecInv_apply, vecInv_apply, stat_scalarInv_one_add_ten hr0, stat_scalarInv_one_add_ten hr1]
    ring
  have hd : StrictCommDelayAssump 2 q_max h d_dur := by
    refine StrictCommDelayAssump.mk' ⟨40, 45, by norm_num, by norm_num, fun q hq _ ↦ ?_⟩ ?_ ?_ ?_
    · have h0 := (mem_compVecSet_iff.mp hq) 0
      have h1 := (mem_compVecSet_iff.mp hq) 1
      dsimp only [d_dur]
      exact ⟨by nlinarith [sq_nonneg (q 0 - 3 / 2), sq_nonneg (q 1 - 3 / 2)],
        by nlinarith [h0.1, h0.2, h1.1, h1.2]⟩
    · intro _
      dsimp only [d_dur]
      exact (((((continuous_apply 0).sub continuous_const).pow 2).add
        (((continuous_apply 1).sub continuous_const).pow 2)).add continuous_const).continuousOn
    · intro c
      refine ⟨convex_rVecSet 2 h q_max, fun r₁ hr₁ r₂ hr₂ hne u v hu hv huv ↦ ?_⟩
      have hmid : u • r₁ + v • r₂ ∈ RVecSet 2 h q_max :=
        (convex_rVecSet 2 h q_max) hr₁ hr₂ hu.le hv.le huv
      dsimp only
      rw [hd_form c hr₁, hd_form c hr₂, hd_form c hmid]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne_sq : 0 < (r₁ 0 - r₂ 0) ^ 2 + (r₁ 1 - r₂ 1) ^ 2 := by
        by_contra! hle
        have h0' : r₁ 0 = r₂ 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg (r₁ 1 - r₂ 1)]))
        have h1' : r₁ 1 = r₂ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg (r₁ 0 - r₂ 0)]))
        exact hne (funext fun j ↦ match j with | 0 => h0' | 1 => h1')
      have hid : u * ((r₁ 0 - 23 / 2) ^ 2 + (r₁ 1 - 23 / 2) ^ 2 + 40) +
          v * ((r₂ 0 - 23 / 2) ^ 2 + (r₂ 1 - 23 / 2) ^ 2 + 40) -
          ((u * r₁ 0 + v * r₂ 0 - 23 / 2) ^ 2 + (u * r₁ 1 + v * r₂ 1 - 23 / 2) ^ 2 + 40) =
          u * v * ((r₁ 0 - r₂ 0) ^ 2 + (r₁ 1 - r₂ 1) ^ 2) := by
        rw [show v = 1 - u by linarith]; ring
      have hpos : 0 < u * v * ((r₁ 0 - r₂ 0) ^ 2 + (r₁ 1 - r₂ 1) ^ 2) :=
        mul_pos (mul_pos hu hv) hne_sq
      linarith
    · intro c r₁ hr₁ r₂ hr₂ hle hne
      rw [hd_form c hr₁, hd_form c hr₂]
      have hr₁₀ : r₁ 0 ∈ Set.Icc (10 : ℝ) 11 := by
        have h' := hr₁ 0; dsimp only [h, q_max] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      have hr₁₁ : r₁ 1 ∈ Set.Icc (10 : ℝ) 11 := by
        have h' := hr₁ 1; dsimp only [h, q_max] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      have hr₂₀ : r₂ 0 ∈ Set.Icc (10 : ℝ) 11 := by
        have h' := hr₂ 0; dsimp only [h, q_max] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      have hr₂₁ : r₂ 1 ∈ Set.Icc (10 : ℝ) 11 := by
        have h' := hr₂ 1; dsimp only [h, q_max] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      have hlt_or : r₁ 0 < r₂ 0 ∨ r₁ 1 < r₂ 1 := by
        by_contra! hall
        exact hne (funext fun j ↦ match j with
          | 0 => le_antisymm (hle 0) hall.1
          | 1 => le_antisymm (hle 1) hall.2)
      have hdiff0 : (r₂ 0 - 23 / 2) ^ 2 ≤ (r₁ 0 - 23 / 2) ^ 2 := by
        nlinarith [hr₁₀.1, hr₁₀.2, hr₂₀.1, hr₂₀.2, hle 0]
      have hdiff1 : (r₂ 1 - 23 / 2) ^ 2 ≤ (r₁ 1 - 23 / 2) ^ 2 := by
        nlinarith [hr₁₁.1, hr₁₁.2, hr₂₁.1, hr₂₁.2, hle 1]
      rcases hlt_or with hlt0 | hlt1
      · have hstrict0 : (r₂ 0 - 23 / 2) ^ 2 < (r₁ 0 - 23 / 2) ^ 2 := by
          nlinarith [hr₁₀.1, hr₁₀.2, hr₂₀.1, hr₂₀.2, hlt0]
        linarith
      · have hstrict1 : (r₂ 1 - 23 / 2) ^ 2 < (r₁ 1 - 23 / 2) ^ 2 := by
          nlinarith [hr₁₁.1, hr₁₁.2, hr₂₁.1, hr₂₁.2, hlt1]
        linarith
  have hrmin : rMin N h = 10 := by
    rw [rMin_def]; dsimp only [N, h]; norm_num
  have hrmax : rMax N h q_max = 11 := by
    rw [rMax_def]; dsimp only [N, h, q_max]; norm_num
  have hT_eq {x : Fin 1 → Fin 2 → ℝ} (hx : x ∈ RPolicyBox (Fin 1) 2 h q_max) :
      tildeT N h q_max d_dur μ x =
        max (x 0 0 * ((x 0 0 - 23 / 2) ^ 2 + (x 0 1 - 23 / 2) ^ 2 + 40))
          (x 0 1 * ((x 0 0 - 23 / 2) ^ 2 + (x 0 1 - 23 / 2) ^ 2 + 40)) := by
    have hx0 : x 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hx 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hx1 : x 0 1 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hx 0 1; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hx, Fin.sum_univ_one, Fin.sum_univ_one,
      hd_form 0 (hx 0)]
    dsimp only [N, μ]
    rw [one_mul, one_mul, abs_of_nonneg (by linarith [hx0.1]),
      abs_of_nonneg (by linarith [hx1.1])]
    exact max_mul_of_nonneg (x 0 0) (x 0 1) (by positivity)
  have hT_scvx : StrictConvexOn ℝ (RPolicyBox (Fin 1) 2 h q_max) (tildeT N h q_max d_dur μ) := by
    refine ⟨convex_rPolicyBox (Fin 1) 2 h q_max, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    have hmid : u • x + v • y ∈ RPolicyBox (Fin 1) 2 h q_max :=
      (convex_rPolicyBox (Fin 1) 2 h q_max) hx hy hu.le hv.le huv
    rw [hT_eq hx, hT_eq hy, hT_eq hmid]
    have hx0 : x 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hx 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hx1 : x 0 1 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hx 0 1; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hy0 : y 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hy 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hy1 : y 0 1 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hy 0 1; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hne_sq : (x 0 0 - y 0 0) ^ 2 + (x 0 1 - y 0 1) ^ 2 > 0 := by
      by_contra! hle
      have h0' : x 0 0 = y 0 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg (x 0 1 - y 0 1)]))
      have h1' : x 0 1 = y 0 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg (x 0 0 - y 0 0)]))
      exact hxy (funext fun c ↦ funext fun j ↦ by
        rw [Fin.eq_zero c]; match j with | 0 => exact h0' | 1 => exact h1')
    have h0_lt := strictConvexOn_cubic_box 0 (x 0 0) (x 0 1) (y 0 0) (y 0 1) u v
      hx0 hx1 hy0 hy1 hne_sq hu hv huv
    have h1_lt := strictConvexOn_cubic_box 0 (x 0 1) (x 0 0) (y 0 1) (y 0 0) u v
      hx1 hx0 hy1 hy0 (by linarith [hne_sq]) hu hv huv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmax1 : (u * x 0 0 + v * y 0 0) * ((u * x 0 0 + v * y 0 0 - 23 / 2) ^ 2 +
        (u * x 0 1 + v * y 0 1 - 23 / 2) ^ 2 + 40) <
        u * max (x 0 0 * ((x 0 0 - 23 / 2) ^ 2 + (x 0 1 - 23 / 2) ^ 2 + 40))
            (x 0 1 * ((x 0 0 - 23 / 2) ^ 2 + (x 0 1 - 23 / 2) ^ 2 + 40)) +
          v * max (y 0 0 * ((y 0 0 - 23 / 2) ^ 2 + (y 0 1 - 23 / 2) ^ 2 + 40))
            (y 0 1 * ((y 0 0 - 23 / 2) ^ 2 + (y 0 1 - 23 / 2) ^ 2 + 40)) :=
      h0_lt.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hv.le))
    have hmax2 : (u * x 0 1 + v * y 0 1) * ((u * x 0 0 + v * y 0 0 - 23 / 2) ^ 2 +
        (u * x 0 1 + v * y 0 1 - 23 / 2) ^ 2 + 40) <
        u * max (x 0 0 * ((x 0 0 - 23 / 2) ^ 2 + (x 0 1 - 23 / 2) ^ 2 + 40))
            (x 0 1 * ((x 0 0 - 23 / 2) ^ 2 + (x 0 1 - 23 / 2) ^ 2 + 40)) +
          v * max (y 0 0 * ((y 0 0 - 23 / 2) ^ 2 + (y 0 1 - 23 / 2) ^ 2 + 40))
            (y 0 1 * ((y 0 0 - 23 / 2) ^ 2 + (y 0 1 - 23 / 2) ^ 2 + 40)) := by
      have hcomm := h1_lt
      rw [add_comm ((u * x 0 1 + v * y 0 1 - 23 / 2) ^ 2) ((u * x 0 0 + v * y 0 0 - 23 / 2) ^ 2),
        add_comm ((x 0 1 - 23 / 2) ^ 2) ((x 0 0 - 23 / 2) ^ 2),
        add_comm ((y 0 1 - 23 / 2) ^ 2) ((y 0 0 - 23 / 2) ^ 2)] at hcomm
      exact hcomm.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le))
    exact max_lt hmax1 hmax2
  have hstat := StrictPseudoconvexStationaryAssump.of_strictConvexOn hT_scvx
  have hr1_mem : r₁ ∈ Set.Ioo (rMin N h) (rMax N h q_max) := by
    rw [hrmin, hrmax]; norm_num [r₁]
  have hrv_maps : MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox (Fin 1) 2 h q_max) :=
    fun r hr _ _ ↦ by
      rw [hrmin, hrmax] at hr; dsimp only [rv, h, q_max]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hrv_int : rv r₁ ∈ interior (RPolicyBox (Fin 1) 2 h q_max) := by
    refine mem_interior.mpr ⟨Metric.ball (rv r₁) (1 / 4 : ℝ), fun y hy c j ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    have hdist : |y c j - rv r₁ c j| < 1 / 4 := by
      have h1 : dist (y c) (rv r₁ c) ≤ dist y (rv r₁) := dist_le_pi_dist y (rv r₁) c
      have h2 : dist (y c j) (rv r₁ c j) ≤ dist (y c) (rv r₁ c) := dist_le_pi_dist (y c) (rv r₁ c) j
      rw [Real.dist_eq] at h2
      exact (h2.trans h1).trans_lt (Metric.mem_ball.mp hy)
    obtain ⟨hl, hr⟩ := abs_lt.mp hdist
    dsimp only [rv, r₁, h, q_max] at hl hr ⊢
    exact ⟨by linarith, by linarith⟩
  have hrv_R {r : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
      tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r := by
    have hr10 : r ∈ Set.Icc (10 : ℝ) 11 := by rwa [hrmin, hrmax] at hr
    rw [tildeR_vecInv_eq_on_rPolicyBox hass μ (hrv_maps hr), Fin.sum_univ_one]
    dsimp only [μ, N, rv]
    rw [one_mul, abs_of_nonneg (by linarith [hr10.1]), max_self]
  have hrv_D {r : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
      tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = 2 * (r - 23 / 2) ^ 2 + 40 := by
    rw [tildeD_apply, Fin.sum_univ_one]
    dsimp only [μ, rv]
    rw [one_mul, hd_form 0 (hrv_maps hr 0)]
    ring
  have hfib_ge {r : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max))
      {y : Fin 1 → Fin 2 → ℝ} (hy : y ∈ RPolicyBox (Fin 1) 2 h q_max)
      (hyR : tildeR N h μ (fun c ↦ vecInv q_max h (y c)) = r) :
      2 * (r - 23 / 2) ^ 2 + 40 ≤ tildeD d_dur μ (fun c ↦ vecInv q_max h (y c)) ∧
      (tildeD d_dur μ (fun c ↦ vecInv q_max h (y c)) ≤ 2 * (r - 23 / 2) ^ 2 + 40 → y = rv r) := by
    have hr10 : r ∈ Set.Icc (10 : ℝ) 11 := by rwa [hrmin, hrmax] at hr
    have hy0 : y 0 0 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hy 0 0; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hy1 : y 0 1 ∈ Set.Icc (10 : ℝ) 11 := by
      have h' := hy 0 1; dsimp only [h, q_max] at h'; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [tildeR_vecInv_eq_on_rPolicyBox hass μ hy, Fin.sum_univ_one] at hyR
    dsimp only [μ, N] at hyR
    rw [one_mul, abs_of_nonneg (by linarith [hy0.1]), abs_of_nonneg (by linarith [hy1.1])] at hyR
    have hy0_le : y 0 0 ≤ r := hyR ▸ le_max_left _ _
    have hy1_le : y 0 1 ≤ r := hyR ▸ le_max_right _ _
    have hD_y : tildeD d_dur μ (fun c ↦ vecInv q_max h (y c)) =
        (y 0 0 - 23 / 2) ^ 2 + (y 0 1 - 23 / 2) ^ 2 + 40 := by
      rw [tildeD_apply, Fin.sum_univ_one]; dsimp only [μ]; rw [one_mul, hd_form 0 (hy 0)]
    have hsq0 : (r - 23 / 2) ^ 2 ≤ (y 0 0 - 23 / 2) ^ 2 := by
      nlinarith [hy0.1, hy0.2, hr10.1, hr10.2, hy0_le]
    have hsq1 : (r - 23 / 2) ^ 2 ≤ (y 0 1 - 23 / 2) ^ 2 := by
      nlinarith [hy1.1, hy1.2, hr10.1, hr10.2, hy1_le]
    rw [hD_y]
    refine ⟨by linarith, fun hle ↦ funext fun c ↦ funext fun j ↦ ?_⟩
    rw [Fin.eq_zero c]
    have hsq0_eq : (y 0 0 - 23 / 2) ^ 2 = (r - 23 / 2) ^ 2 := by linarith
    have hsq1_eq : (y 0 1 - 23 / 2) ^ 2 = (r - 23 / 2) ^ 2 := by linarith
    have h0' : y 0 0 = r := by nlinarith [hy0.1, hy0.2, hr10.1, hr10.2, hy0_le, hsq0_eq]
    have h1' : y 0 1 = r := by nlinarith [hy1.1, hy1.2, hr10.1, hr10.2, hy1_le, hsq1_eq]
    dsimp only [rv]
    match j with
    | 0 => exact h0'
    | 1 => exact h1'
  have hcurve {r : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
      optDelayCurve q_max N h d_dur μ r = 2 * (r - 23 / 2) ^ 2 + 40 := by
    obtain ⟨π, hπ, hπR, hπD⟩ := exists_policy_optDelayCurve hass hd.commDelay hM hr
    have hy : (fun c ↦ vecMap h (π c)) ∈ RPolicyBox (Fin 1) 2 h q_max :=
      fun c ↦ hass.vecMap_mem_rVecSet (hπ c)
    have hinv_eq : (fun c ↦ vecInv q_max h (vecMap h (π c))) = π :=
      funext fun c ↦ hass.vecInv_vecMap (hπ c)
    have hle := (hfib_ge hr hy (hinv_eq.symm ▸ hπR)).1
    rw [hinv_eq, hπD] at hle
    have hge := (hrv_D hr) ▸ (hrv_R hr ▸ optDelayCurve_le_tildeD hd.commDelay hM
      (fun c ↦ hass.vecInv_mem_compVecSet (rv r c)))
    exact le_antisymm hge hle
  have hrv_full : ∀ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
      tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r ∧
      tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = optDelayCurve q_max N h d_dur μ r ∧
      ∀ y ∈ RPolicyBox (Fin 1) 2 h q_max,
        tildeR N h μ (fun c ↦ vecInv q_max h (y c)) = r →
        tildeD d_dur μ (fun c ↦ vecInv q_max h (y c)) ≤ optDelayCurve q_max N h d_dur μ r →
        y = rv r := fun r hr ↦
    ⟨hrv_R hr, (hrv_D hr).trans (hcurve hr).symm, fun y hy hyR hyD ↦
      (hfib_ge hr hy hyR).2 ((hcurve hr) ▸ hyD)⟩
  have hderivs : optWctLeftDeriv q_max N h d_dur μ r₁ ≤ 0 ∧
      0 ≤ optWctRightDeriv q_max N h d_dur μ r₁ := by
    let f_d : ℝ → ℝ := fun r ↦ 2 * (r - 23 / 2) ^ 2 + 40
    have hfd_deriv : HasDerivAt f_d (-4 : ℝ) r₁ := by
      have h1 : HasDerivAt (fun r ↦ (r - 23 / 2) ^ 2) (2 * (r₁ - 23 / 2) ^ 1 * 1) r₁ :=
        ((hasDerivAt_id r₁).sub_const (23 / 2 : ℝ)).pow 2
      have h2 := ((h1.const_mul (2 : ℝ)).add_const (40 : ℝ))
      refine h2.congr_deriv ?_
      dsimp only [r₁]; norm_num
    have hcurve_eq : Set.EqOn (optDelayCurve q_max N h d_dur μ) f_d
        (Set.Ioo (rMin N h) (rMax N h q_max)) := fun r hr ↦ hcurve ⟨hr.1.le, hr.2.le⟩
    have hcurve_deriv : HasDerivAt (optDelayCurve q_max N h d_dur μ) (-4 : ℝ) r₁ :=
      hfd_deriv.congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem hr1_mem).mono fun r hr ↦ hcurve_eq hr)
    obtain ⟨dL, _, hL_eq, hWL_eq, hderiv_L, _⟩ :=
      exists_hasDerivWithinAt_Iio_optDelayCurve hass hd.commDelay hM ⟨hr1_mem.1, hr1_mem.2.le⟩
    have hdL_eq : dL = -4 := by
      rw [← hderiv_L.derivWithin (uniqueDiffWithinAt_Iio r₁),
        ← (hcurve_deriv.hasDerivWithinAt (s := Set.Iio r₁)).derivWithin (uniqueDiffWithinAt_Iio r₁)]
    obtain ⟨dR, _, _, hR_eq, hWR_eq, hderiv_R, _⟩ :=
      exists_hasDerivWithinAt_Ioi_optDelayCurve hass hd.commDelay hM hr1_mem
    have hdR_eq : dR = -4 := by
      rw [← hderiv_R.derivWithin (uniqueDiffWithinAt_Ioi r₁),
        ← (hcurve_deriv.hasDerivWithinAt (s := Set.Ioi r₁)).derivWithin (uniqueDiffWithinAt_Ioi r₁)]
    have hval : optDelayCurve q_max N h d_dur μ r₁ = 42 := by
      rw [hcurve ⟨hr1_mem.1.le, hr1_mem.2.le⟩]; dsimp only [r₁]; norm_num
    rw [hWL_eq, hWR_eq, hdL_eq, hdR_eq, hval]
    dsimp only [r₁]
    norm_num [← EReal.coe_zero]
  have hnot_diff : ¬ DifferentiableAt ℝ (tildeT N h q_max d_dur μ) (rv r₁) := by
    intro hdif
    let e₀ : Fin 1 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    let φ : ℝ → Fin 1 → Fin 2 → ℝ := fun s ↦ rv r₁ + s • e₀
    have hφ_deriv : HasDerivAt φ e₀ 0 :=
      ((hasDerivAt_const (0 : ℝ) (rv r₁)).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const e₀)).congr_deriv (by rw [zero_add, one_smul])
    have hcomp : HasDerivAt (tildeT N h q_max d_dur μ ∘ φ)
        (fderiv ℝ (tildeT N h q_max d_dur μ) (rv r₁) e₀) 0 := by
      have h0 : φ 0 = rv r₁ := by simp [φ]
      rw [← h0] at hdif
      have h1 := hdif.hasFDerivAt.comp_hasDerivAt 0 hφ_deriv
      simpa [h0] using h1
    have hcomp_R : HasDerivAt (fun s : ℝ ↦ (21 / 2 + s) * ((s - 1) ^ 2 + 41)) 21 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 21 / 2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 + 41) (-2) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * ((0 : ℝ) - 1) ^ 1 * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)).pow 2
        refine (h1.add_const 41).congr_deriv (by norm_num)
      refine (hlin.mul hsq).congr_deriv (by norm_num)
    have hcomp_L : HasDerivAt (fun s : ℝ ↦ (21 / 2 : ℝ) * ((s - 1) ^ 2 + 41)) (-21) 0 := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 + 41) (-2) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * ((0 : ℝ) - 1) ^ 1 * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)).pow 2
        refine (h1.add_const 41).congr_deriv (by norm_num)
      refine (hsq.const_mul (21 / 2 : ℝ)).congr_deriv (by norm_num)
    have hφ_mem {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
        φ s ∈ RPolicyBox (Fin 1) 2 h q_max := fun c j ↦ by
      rw [Fin.eq_zero c]
      simp only [φ, rv, r₁, e₀, h, q_max, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hval_R : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2),
        (tildeT N h q_max d_dur μ ∘ φ) s = (21 / 2 + s) * ((s - 1) ^ 2 + 41) := fun s hs ↦ by
      have hs_Ioo : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs.1], hs.2⟩
      dsimp only [Function.comp_def]
      rw [hT_eq (hφ_mem hs_Ioo)]
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      have h0_eq : φ s 0 0 = 21 / 2 + s := by
        simp [φ, rv, r₁, e₀]
      have h1_eq : φ s 0 1 = 21 / 2 := by
        simp [φ, rv, r₁, e₀, h10]
      rw [h0_eq, h1_eq]
      have hd_eq : (21 / 2 + s - 23 / 2) ^ 2 + (21 / 2 - 23 / 2 : ℝ) ^ 2 + 40 =
          (s - 1) ^ 2 + 41 := by ring
      rw [hd_eq, max_eq_left (by nlinarith [hs.1])]
    have hval_L : ∀ s ∈ Set.Ioc (-1 / 2 : ℝ) 0,
        (tildeT N h q_max d_dur μ ∘ φ) s = (21 / 2 : ℝ) * ((s - 1) ^ 2 + 41) := fun s hs ↦ by
      have hs_Ioo : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨hs.1, by linarith [hs.2]⟩
      dsimp only [Function.comp_def]
      rw [hT_eq (hφ_mem hs_Ioo)]
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      have h0_eq : φ s 0 0 = 21 / 2 + s := by simp [φ, rv, r₁, e₀]
      have h1_eq : φ s 0 1 = 21 / 2 := by simp [φ, rv, r₁, e₀, h10]
      rw [h0_eq, h1_eq]
      have hd_eq : (21 / 2 + s - 23 / 2) ^ 2 + (21 / 2 - 23 / 2 : ℝ) ^ 2 + 40 =
          (s - 1) ^ 2 + 41 := by ring
      rw [hd_eq, max_eq_right (by nlinarith [hs.2])]
    have h_Ioi : HasDerivWithinAt (tildeT N h q_max d_dur μ ∘ φ) 21 (Set.Ioi 0) 0 := by
      have h1 := (hcomp_R.hasDerivWithinAt (s := Set.Ioi 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun s hs ↦
          hval_R s ⟨hs.1.le, hs.2⟩) (hval_R 0 ⟨le_rfl, by norm_num⟩)
      exact h1
    have h_Iio : HasDerivWithinAt (tildeT N h q_max d_dur μ ∘ φ) (-21) (Set.Iio 0) 0 := by
      have h1 := (hcomp_L.hasDerivWithinAt (s := Set.Iio 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)) fun s hs ↦
          hval_L s ⟨hs.1, hs.2.le⟩) (hval_L 0 ⟨by norm_num, le_rfl⟩)
      exact h1
    have h21 : fderiv ℝ (tildeT N h q_max d_dur μ) (rv r₁) e₀ = 21 := by
      rw [← (hcomp.hasDerivWithinAt (s := Set.Ioi 0)).derivWithin (uniqueDiffWithinAt_Ioi 0),
        h_Ioi.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    have hn21 : fderiv ℝ (tildeT N h q_max d_dur μ) (rv r₁) e₀ = -21 := by
      rw [← (hcomp.hasDerivWithinAt (s := Set.Iio 0)).derivWithin (uniqueDiffWithinAt_Iio 0),
        h_Iio.derivWithin (uniqueDiffWithinAt_Iio 0)]
    linarith
  exact ⟨q_max, N, h, d_dur, M, μ, rv, r₁, hass, hd, hM, hT_scvx, hstat, hr1_mem, hrv_maps,
    hrv_int, hrv_full, hderivs, hnot_diff⟩

/-! ### 4. Combined Erratum Theorem for `claim:tL=0` -/

/-- Counterexample refuting the unconditional statement of `claim:tL=0` (`arXiv:2301.04430v1`,
`main.tex` L2137–2149) under all standing hypotheses (`ErrorSuffStatAssump`,
`StrictCommDelayAssump`, `MarkovNetworkAssump`, `StrictConvexOn tildeT`, and
`StrictPseudoconvexStationaryAssump`):
1. Even when `tildeT` is `C^∞` in 1C1NS (`C = Fin 1`, `m = 1`), at the boundary stationary point
   `r = rMin N h`, `optWctLeftDeriv ≤ 0` and `0 ≤ optWctRightDeriv` hold yet
   `fderivWithin ℝ tildeT RPolicyBox (rv r) ≠ 0`, `Iio (rMin N h) ∩ Icc rMin rMax = ∅`, no
   policy in `RPolicyBox` realizes `r' < rMin N h`, and the smooth linear curve satisfies
   `0 < fderivWithin ℝ tildeT RPolicyBox (rv r) vL`.
2. Even at an interior stationary point `r₁ ∈ Ioo rMin rMax` with
   `rv r₁ ∈ interior RPolicyBox` and `optWctLeftDeriv r₁ ≤ 0 ≤ optWctRightDeriv r₁` under a
   monotone `ℓ_∞` norm (`m = 2`, `C = Fin 1`), `tildeT` fails differentiability at the unique
   constrained optimal policy `rv r₁`. -/
theorem erratum_claim_tL0_boundary_and_nonsmooth :
    (∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 1 → ℝ)
        (M : Matrix (Fin 1) (Fin 1) ℝ) (μ : Fin 1 → ℝ) (rv : ℝ → Fin 1 → Fin 1 → ℝ),
        ErrorSuffStatAssump 1 q_max N h ∧
        StrictCommDelayAssump 1 q_max h d_dur ∧
        MarkovNetworkAssump (Fin 1) M μ ∧
        ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max) ∧
        RadialUniqueStationaryAssump (Fin 1) 1 q_max N h d_dur μ ∧
        StrictConvexOn ℝ (RPolicyBox (Fin 1) 1 h q_max) (tildeT N h q_max d_dur μ) ∧
        StrictPseudoconvexStationaryAssump (Fin 1) 1 q_max N h d_dur μ ∧
        MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox (Fin 1) 1 h q_max) ∧
        (∀ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
          tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r ∧
          tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = optDelayCurve q_max N h d_dur μ r) ∧
        (optWctLeftDeriv q_max N h d_dur μ (rMin N h) ≤ 0 ∧
          0 ≤ optWctRightDeriv q_max N h d_dur μ (rMin N h)) ∧
        DifferentiableWithinAt ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
          (rv (rMin N h)) ∧
        fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
          (rv (rMin N h)) ≠ 0 ∧
        Set.Iio (rMin N h) ∩ Set.Icc (rMin N h) (rMax N h q_max) = ∅ ∧
        (∀ r' < rMin N h, ∀ y ∈ RPolicyBox (Fin 1) 1 h q_max,
          tildeR N h μ (fun c ↦ vecInv q_max h (y c)) ≠ r') ∧
        HasDerivWithinAt rv (fun _ _ ↦ 1) (Set.Iio (rMin N h)) (rMin N h) ∧
        0 < fderivWithin ℝ (tildeT N h q_max d_dur μ) (RPolicyBox (Fin 1) 1 h q_max)
          (rv (rMin N h)) (fun _ _ ↦ 1)) ∧
    (∃ (q_max : ℝ) (N : (Fin 2 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 2 → ℝ) → Fin 1 → ℝ)
        (M : Matrix (Fin 1) (Fin 1) ℝ) (μ : Fin 1 → ℝ) (rv : ℝ → Fin 1 → Fin 2 → ℝ) (r₁ : ℝ),
        ErrorSuffStatAssump 2 q_max N h ∧
        StrictCommDelayAssump 2 q_max h d_dur ∧
        MarkovNetworkAssump (Fin 1) M μ ∧
        StrictConvexOn ℝ (RPolicyBox (Fin 1) 2 h q_max) (tildeT N h q_max d_dur μ) ∧
        StrictPseudoconvexStationaryAssump (Fin 1) 2 q_max N h d_dur μ ∧
        r₁ ∈ Set.Ioo (rMin N h) (rMax N h q_max) ∧
        MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox (Fin 1) 2 h q_max) ∧
        rv r₁ ∈ interior (RPolicyBox (Fin 1) 2 h q_max) ∧
        (∀ r ∈ Set.Icc (rMin N h) (rMax N h q_max),
          tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r ∧
          tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) = optDelayCurve q_max N h d_dur μ r ∧
          ∀ y ∈ RPolicyBox (Fin 1) 2 h q_max,
            tildeR N h μ (fun c ↦ vecInv q_max h (y c)) = r →
            tildeD d_dur μ (fun c ↦ vecInv q_max h (y c)) ≤ optDelayCurve q_max N h d_dur μ r →
            y = rv r) ∧
        (optWctLeftDeriv q_max N h d_dur μ r₁ ≤ 0 ∧
          0 ≤ optWctRightDeriv q_max N h d_dur μ r₁) ∧
        ¬ DifferentiableAt ℝ (tildeT N h q_max d_dur μ) (rv r₁)) :=
  ⟨claim_tL0_smooth_boundary_witness, claim_tL0_linf_nonsmooth_witness⟩

end Papers.arxiv_2301_04430
