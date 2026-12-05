module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration

/-!
# Spectral Covariance Representations and Coordinate-Swap Symmetry

Formalizes the moving-average and spectral covariance representations (`\eqref{Rcov}`),
positive semidefiniteness of `scaledCov` and its pointwise limits, and coordinate-swap
symmetry for linear random fields on $\mathbb{Z}^2$ in Donatas Surgailis, *Scaling transition for
singular linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `cov_X_eq_tsum`, `cov_X_eq_spectral`, `scaledCov_eq_expectation`: moving-average and spectral
  representations of the autocovariance and normalized partial-sum covariance (`\eqref{Rcov}`).
- `isCovarianceKernel_scaledCov`, `isCovarianceKernel_tendsto`: positive semidefiniteness of
  `scaledCov` and closure of `IsCovarianceKernel` under pointwise limits.
- `LinearRandomField2D.swap`, `AssumptionFLRD.swap`, `AssumptionFND.swap`, `partialSum_swap`,
  `scaledCov_swap`, `tendstoFDD_of_swap`, `exhibitsScalingTransition_of_swap`: coordinate-swap
  symmetry reducing $\upsilon_2$-dominated regimes to $\upsilon_1$-dominated regimes.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Eq. (2.2), Section 2,
  proofs of Theorems 1 and 2 (symmetry reductions).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Matrix

section Covariance

private noncomputable def symBox2D (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ))

private lemma mem_symBox2D_iff {N : ℕ} {u : ℤ × ℤ} :
    u ∈ symBox2D N ↔ -(N : ℤ) ≤ u.1 ∧ u.1 ≤ N ∧ -(N : ℤ) ≤ u.2 ∧ u.2 ≤ N := by
  simp only [symBox2D, Finset.mem_Icc, Prod.le_def]
  tauto

private lemma integral_eps_mul_eps {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) (u v : ℤ × ℤ) :
    ∫ ω, X.eps u ω * X.eps v ω ∂P = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp_rw [← sq]
    simpa using X.integral_eps_sq u
  · simp only [huv, ↓reduceIte]
    have hind : IndepFun (X.eps u) (X.eps v) P := X.indep_eps.indepFun huv
    rw [hind.integral_fun_mul_eq_mul_integral
      (X.memLp_eps u).aestronglyMeasurable (X.memLp_eps v).aestronglyMeasurable,
      X.integral_eps u, X.integral_eps v, mul_zero]

private lemma tendsto_integral_mul_of_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} {fSeq gSeq : ℕ → Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfSeq : ∀ n, MemLp (fSeq n) 2 P) (hgSeq : ∀ n, MemLp (gSeq n) 2 P)
    (htf : Tendsto (fun n ↦ eLpNorm (fSeq n - f) 2 P) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ eLpNorm (gSeq n - g) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, fSeq n ω * gSeq n ω ∂P) atTop (𝓝 (∫ ω, f ω * g ω ∂P)) := by
  have htf_real : Tendsto (fun n ↦ (eLpNorm (fSeq n - f) 2 P).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htf
  have htg_real : Tendsto (fun n ↦ (eLpNorm (gSeq n - g) 2 P).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htg
  have hg_bdd : ∃ C : ℝ, ∀ n, (eLpNorm (gSeq n) 2 P).toReal ≤ C := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htg_real).2 1 zero_lt_one)
    refine ⟨max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ (eLpNorm (gSeq n) 2 P).toReal) (1 + (eLpNorm g 2 P).toReal), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact le_max_of_le_left
        (Finset.le_sup' (fun k ↦ (eLpNorm (gSeq k) 2 P).toReal)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    · refine le_max_of_le_right ?_
      have htri : eLpNorm (gSeq n) 2 P ≤ eLpNorm (gSeq n - g) 2 P + eLpNorm g 2 P := by
        simpa using eLpNorm_add_le (f := gSeq n - g) (g := g) one_le_two
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hgSeq n).sub hg |>.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add ((hgSeq n).sub hg |>.eLpNorm_ne_top) hg.eLpNorm_ne_top] at hreal
      linarith [hN n (not_le.mp hn).le]
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hCg0 : 0 ≤ Cg := le_trans ENNReal.toReal_nonneg (hCg 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_rhs : Tendsto (fun n ↦ (eLpNorm (fSeq n - f) 2 P).toReal * Cg +
      (eLpNorm f 2 P).toReal * (eLpNorm (gSeq n - g) 2 P).toReal) atTop (𝓝 0) := by
    simpa using (htf_real.mul_const Cg).add (htg_real.const_mul (eLpNorm f 2 P).toReal)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hdiff : ∫ ω, fSeq n ω * gSeq n ω ∂P - ∫ ω, f ω * g ω ∂P =
      ∫ ω, ((fSeq n ω - f ω) * gSeq n ω + f ω * (gSeq n ω - g ω)) ∂P := by
    rw [← integral_sub (f := fun ω ↦ fSeq n ω * gSeq n ω) (g := fun ω ↦ f ω * g ω)
      ((hfSeq n).integrable_mul (hgSeq n)) (hf.integrable_mul hg)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    ring
  rw [hdiff, integral_add (f := fun ω ↦ (fSeq n ω - f ω) * gSeq n ω)
    (g := fun ω ↦ f ω * (gSeq n ω - g ω)) (((hfSeq n).sub hf).integrable_mul (hgSeq n))
    (hf.integrable_mul ((hgSeq n).sub hg))]
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have htoReal : ∀ {h : Ω → ℝ}, MemLp h 2 P →
      (eLpNorm h 2 P).toReal = (∫ ω, ‖h ω‖ ^ 2 ∂P) ^ (2 : ℝ)⁻¹ := fun {h} hh ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable,
      ← ENNReal.toReal_rpow]
    have hlin : ∫⁻ ω, ‖h ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P =
        ENNReal.ofReal (∫ ω, ‖h ω‖ ^ 2 ∂P) := by
      simp only [Real.norm_eq_abs, sq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal hh.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      one_div, ENNReal.toReal_ofNat]
  have hcs1 : ‖∫ ω, (fSeq n ω - f ω) * gSeq n ω ∂P‖ ≤
      (eLpNorm (fSeq n - f) 2 P).toReal * (eLpNorm (gSeq n) 2 P).toReal := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [htoReal ((hfSeq n).sub hf), htoReal (hgSeq n)]
    have hmul := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) Real.HolderConjugate.two_two
      (h2 ▸ ((hfSeq n).sub hf)) (h2 ▸ (hgSeq n))
    simp only [Real.rpow_two, one_div] at hmul
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))) hmul
    simp only [Pi.sub_apply, norm_mul]
  have hcs2 : ‖∫ ω, f ω * (gSeq n ω - g ω) ∂P‖ ≤
      (eLpNorm f 2 P).toReal * (eLpNorm (gSeq n - g) 2 P).toReal := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [htoReal hf, htoReal ((hgSeq n).sub hg)]
    have hmul := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) Real.HolderConjugate.two_two
      (h2 ▸ hf) (h2 ▸ ((hgSeq n).sub hg))
    simp only [Real.rpow_two, one_div] at hmul
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))) hmul
    simp only [Pi.sub_apply, norm_mul]
  calc ‖(∫ ω, (fSeq n ω - f ω) * gSeq n ω ∂P) + ∫ ω, f ω * (gSeq n ω - g ω) ∂P‖
      ≤ ‖∫ ω, (fSeq n ω - f ω) * gSeq n ω ∂P‖ + ‖∫ ω, f ω * (gSeq n ω - g ω) ∂P‖ :=
        norm_add_le _ _
    _ ≤ (eLpNorm (fSeq n - f) 2 P).toReal * (eLpNorm (gSeq n) 2 P).toReal +
          (eLpNorm f 2 P).toReal * (eLpNorm (gSeq n - g) 2 P).toReal := add_le_add hcs1 hcs2
    _ ≤ (eLpNorm (fSeq n - f) 2 P).toReal * Cg +
          (eLpNorm f 2 P).toReal * (eLpNorm (gSeq n - g) 2 P).toReal := by
        gcongr
        exact hCg n

private lemma summable_a_mul_shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) (h : ℤ × ℤ) :
    Summable (fun k : ℤ × ℤ ↦ X.a k * X.a (k + h)) := by
  have hshift : Summable (fun k : ℤ × ℤ ↦ X.a (k + h) ^ 2) :=
    (Equiv.addRight h).summable_iff.mpr X.summable_a_sq
  refine Summable.of_norm_bounded ((X.summable_a_sq.add hshift).div_const 2) fun k ↦ ?_
  rw [Real.norm_eq_abs]
  have hsq : 0 ≤ (|X.a k| - |X.a (k + h)|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  nlinarith [sq_abs (X.a k), sq_abs (X.a (k + h))]

/-- Moving-average series representation of the autocovariance of $X(\mathbf{t})$. -/
theorem cov_X_eq_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) (t s : ℤ × ℤ) :
    ∫ ω, X.X t ω * X.X s ω ∂P = ∑' k : ℤ × ℤ, X.a k * X.a (k + (s - t)) := by
  let S : (ℤ × ℤ) → ℕ → Ω → ℝ := fun r N ω ↦ ∑ u ∈ symBox2D N, X.a (r - u) * X.eps u ω
  have hS_mem : ∀ r N, MemLp (S r N) 2 P := fun r N ↦
    memLp_finsetSum _ fun u _ ↦ (X.memLp_eps u).const_mul _
  have hS_tend : ∀ r, Tendsto (fun N ↦ eLpNorm (S r N - X.X r) 2 P) atTop (𝓝 0) := fun r ↦ by
    refine (X.hasL2Expansion r).congr fun N ↦ ?_
    rw [eLpNorm_sub_comm]
    rfl
  have hlim1 : Tendsto (fun N ↦ ∫ ω, S t N ω * S s N ω ∂P) atTop
      (𝓝 (∫ ω, X.X t ω * X.X s ω ∂P)) :=
    tendsto_integral_mul_of_tendsto_eLpNorm (X.memLp_X t) (X.memLp_X s)
      (hS_mem t) (hS_mem s) (hS_tend t) (hS_tend s)
  have hS_int : ∀ N, ∫ ω, S t N ω * S s N ω ∂P =
      ∑ u ∈ symBox2D N, X.a (t - u) * X.a (s - u) := fun N ↦ by
    have hprod : (fun ω ↦ S t N ω * S s N ω) =
        fun ω ↦ ∑ u ∈ symBox2D N, ∑ v ∈ symBox2D N,
          (X.a (t - u) * X.a (s - v)) * (X.eps u ω * X.eps v ω) := by
      ext ω
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hprod]
    rw [integral_finsetSum (f := fun u ω ↦ ∑ v ∈ symBox2D N,
      (X.a (t - u) * X.a (s - v)) * (X.eps u ω * X.eps v ω)) _ fun u _ ↦
        integrable_finsetSum (f := fun v ω ↦
          (X.a (t - u) * X.a (s - v)) * (X.eps u ω * X.eps v ω)) _ fun v _ ↦
          ((X.memLp_eps u).integrable_mul (X.memLp_eps v)).const_mul _]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [integral_finsetSum (f := fun v ω ↦
      (X.a (t - u) * X.a (s - v)) * (X.eps u ω * X.eps v ω)) _ fun v _ ↦
      ((X.memLp_eps u).integrable_mul (X.memLp_eps v)).const_mul _]
    simp_rw [integral_const_mul, integral_eps_mul_eps, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    simp [hu]
  have hsum_hasSum : HasSum (fun u : ℤ × ℤ ↦ X.a (t - u) * X.a (s - u))
      (∑' k : ℤ × ℤ, X.a k * X.a (k + (s - t))) := by
    let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.subLeft t
    have hcomp : ((fun k : ℤ × ℤ ↦ X.a k * X.a (k + (s - t))) ∘ e) =
        fun u : ℤ × ℤ ↦ X.a (t - u) * X.a (s - u) := by
      ext u
      simp only [Function.comp_apply, e, Equiv.subLeft_apply]
      have hsub : t - u + (s - t) = s - u := by abel
      rw [hsub]
    rw [← hcomp]
    exact e.hasSum_iff.mpr (summable_a_mul_shift X (s - t)).hasSum
  have hmon : Tendsto (fun N : ℕ ↦ symBox2D N) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b.sup fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs, fun N hN p hp ↦ ?_⟩
    rw [mem_symBox2D_iff]
    have hsup : max p.1.natAbs p.2.natAbs ≤ N :=
      (Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp).trans hN
    have h1 : (p.1.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr ((le_max_left _ _).trans hsup)
    have h2 : (p.2.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr ((le_max_right _ _).trans hsup)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hlim2 : Tendsto (fun N ↦ ∫ ω, S t N ω * S s N ω ∂P) atTop
      (𝓝 (∑' k : ℤ × ℤ, X.a k * X.a (k + (s - t)))) := by
    simp_rw [hS_int]
    exact hsum_hasSum.comp hmon
  exact tendsto_nhds_unique hlim1 hlim2

/-- Spectral representation of the autocovariance of $X(\mathbf{t})$ (`\eqref{Rcov}`). -/
theorem cov_X_eq_spectral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) (t s : ℤ × ℤ) :
    ∫ ω, X.X t ω * X.X s ω ∂P =
      ∫ u in piBox,
        (Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
          ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ))) * (X.f u : ℂ)).re := by
  rw [cov_X_eq_tsum X t s, X.spectral_cov (s - t)]
  rfl

private lemma intInterval1To_eq_Icc_toNat {b : ℝ} (hb : 0 ≤ b) :
    intInterval1To b = Finset.Icc (1 : ℤ) (⌊b⌋.toNat : ℤ) := by
  rw [intInterval1To_def, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hb)]

/-- Spectral representation of the normalized partial-sum covariance (`\eqref{Rcov}`). -/
theorem scaledCov_eq_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) (d : ℝ → ℝ → ℝ)
    {lam gamma : ℝ} (hlam : 0 < lam) (_ : 0 < gamma) (_ : d lam gamma ≠ 0)
    (x y : PosQuad) :
    (d lam gamma) ^ (-2 : ℤ) *
        ∫ ω, partialSum X.X lam gamma x ω * partialSum X.X lam gamma y ω ∂P =
      scaledCov X.f d lam gamma x y := by
  rw [scaledCov_def]
  congr 1
  let Kx := rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2)
  let Ky := rectIndexSet (lam * y.1.1) (lam ^ gamma * y.1.2)
  have hprod : (fun ω ↦ partialSum X.X lam gamma x ω * partialSum X.X lam gamma y ω) =
      fun ω ↦ ∑ t ∈ Kx, ∑ s ∈ Ky, X.X t ω * X.X s ω := by
    ext ω
    rw [partialSum_def, partialSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
  rw [hprod]
  rw [integral_finsetSum (f := fun t ω ↦ ∑ s ∈ Ky, X.X t ω * X.X s ω) _ fun t _ ↦
    integrable_finsetSum (f := fun s ω ↦ X.X t ω * X.X s ω) _ fun s _ ↦
      (X.memLp_X t).integrable_mul (X.memLp_X s)]
  let term : ℤ × ℤ → ℤ × ℤ → ℝ × ℝ → ℝ := fun t s u ↦
    (Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
      ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ))) * (X.f u : ℂ)).re
  have hint_term : ∀ t ∈ Kx, ∀ s ∈ Ky, IntegrableOn (term t s) piBox volume := by
    intro t _ s _
    refine X.integrable_f.mono' ?_ (.of_forall fun u ↦ ?_)
    · exact Complex.continuous_re.comp_aestronglyMeasurable
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable X.integrable_f.aestronglyMeasurable))
    · rw [Real.norm_eq_abs]
      have hexp_norm : ‖Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
          ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      calc |term t s u|
          ≤ ‖Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
              ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ))) * (X.f u : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.exp _‖ * ‖(X.f u : ℂ)‖ := norm_mul _ _
        _ = 1 * |X.f u| := by rw [hexp_norm, Complex.norm_real, Real.norm_eq_abs]
        _ = X.f u := by rw [one_mul, abs_of_nonneg (X.nonneg_f u)]
  have hswap : (∑ t ∈ Kx, ∫ ω, ∑ s ∈ Ky, X.X t ω * X.X s ω ∂P) =
      ∫ u in piBox, ∑ t ∈ Kx, ∑ s ∈ Ky, term t s u := by
    have hinner1 : ∀ t ∈ Kx, ∫ ω, ∑ s ∈ Ky, X.X t ω * X.X s ω ∂P =
        ∑ s ∈ Ky, ∫ ω, X.X t ω * X.X s ω ∂P := fun t _ ↦
      integral_finsetSum (f := fun s ω ↦ X.X t ω * X.X s ω) Ky fun s _ ↦
        (X.memLp_X t).integrable_mul (X.memLp_X s)
    have hinner2 : ∀ t ∈ Kx, (∑ s ∈ Ky, ∫ u in piBox, term t s u) =
        ∫ u in piBox, ∑ s ∈ Ky, term t s u := fun t ht ↦
      (integral_finsetSum (μ := volume.restrict piBox) (f := fun s u ↦ term t s u) Ky
        fun s hs ↦ hint_term t ht s hs).symm
    calc ∑ t ∈ Kx, ∫ ω, ∑ s ∈ Ky, X.X t ω * X.X s ω ∂P
        = ∑ t ∈ Kx, ∑ s ∈ Ky, ∫ ω, X.X t ω * X.X s ω ∂P := Finset.sum_congr rfl hinner1
      _ = ∑ t ∈ Kx, ∑ s ∈ Ky, ∫ u in piBox, term t s u := by
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          exact cov_X_eq_spectral X t s
      _ = ∑ t ∈ Kx, ∫ u in piBox, ∑ s ∈ Ky, term t s u := Finset.sum_congr rfl hinner2
      _ = ∫ u in piBox, ∑ t ∈ Kx, ∑ s ∈ Ky, term t s u :=
          (integral_finsetSum (μ := volume.restrict piBox)
            (f := fun t u ↦ ∑ s ∈ Ky, term t s u) Kx
            fun t ht ↦ integrable_finsetSum Ky fun s hs ↦ hint_term t ht s hs).symm
  rw [hswap]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
  dsimp only [term]
  have hre_term : ∀ t s : ℤ × ℤ,
      (Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
        ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ))) * (X.f u : ℂ)).re =
      ((Complex.exp (Complex.I * (t.1 : ℂ) * (u.1 : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (s.1 : ℂ) * (u.1 : ℂ))) *
        Complex.exp (Complex.I * (t.2 : ℂ) * (u.2 : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (s.2 : ℂ) * (u.2 : ℂ)))) * (X.f u : ℂ)).re := by
    intro t s
    have hconj1 : starRingEnd ℂ (Complex.exp (Complex.I * (s.1 : ℂ) * (u.1 : ℂ))) =
        Complex.exp (-Complex.I * (s.1 : ℂ) * (u.1 : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [mul_comm, mul_left_comm]
    have hconj2 : starRingEnd ℂ (Complex.exp (Complex.I * (s.2 : ℂ) * (u.2 : ℂ))) =
        Complex.exp (-Complex.I * (s.2 : ℂ) * (u.2 : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [mul_comm, mul_left_comm]
    rw [hconj1, hconj2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have harg : Complex.I * (t.1 : ℂ) * (u.1 : ℂ) + -Complex.I * (s.1 : ℂ) * (u.1 : ℂ) +
        Complex.I * (t.2 : ℂ) * (u.2 : ℂ) + -Complex.I * (s.2 : ℂ) * (u.2 : ℂ) =
        -(Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
          ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ))) := by
      push_cast; ring
    have hnorm1 : Complex.normSq (Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
        ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ)))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp
    have hre1 : (Complex.exp (Complex.I * (((s.1 - t.1 : ℤ) : ℂ) * (u.1 : ℂ) +
        ((s.2 - t.2 : ℤ) : ℂ) * (u.2 : ℂ)))).re =
        (Complex.exp (Complex.I * (t.1 : ℂ) * (u.1 : ℂ) + -Complex.I * (s.1 : ℂ) * (u.1 : ℂ) +
          Complex.I * (t.2 : ℂ) * (u.2 : ℂ) + -Complex.I * (s.2 : ℂ) * (u.2 : ℂ))).re := by
      rw [harg, Complex.exp_neg, Complex.inv_re, hnorm1, div_one]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre1]
  simp_rw [hre_term, ← Complex.re_sum, ← Finset.sum_mul]
  congr 2
  have hKx_fac : (∑ t ∈ Kx,
      Complex.exp (Complex.I * (t.1 : ℂ) * (u.1 : ℂ)) *
        Complex.exp (Complex.I * (t.2 : ℂ) * (u.2 : ℂ))) =
      dirichletSum ⌊lam * x.1.1⌋.toNat u.1 * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 := by
    simp only [Kx, rectIndexSet_def,
      intInterval1To_eq_Icc_toNat (mul_pos hlam x.2.1).le,
      intInterval1To_eq_Icc_toNat (mul_pos (Real.rpow_pos_of_pos hlam gamma) x.2.2).le,
      dirichletSum_def, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  have hKy_fac : (∑ s ∈ Ky,
      starRingEnd ℂ (Complex.exp (Complex.I * (s.1 : ℂ) * (u.1 : ℂ))) *
        starRingEnd ℂ (Complex.exp (Complex.I * (s.2 : ℂ) * (u.2 : ℂ)))) =
      starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) := by
    simp only [Ky, rectIndexSet_def,
      intInterval1To_eq_Icc_toNat (mul_pos hlam y.2.1).le,
      intInterval1To_eq_Icc_toNat (mul_pos (Real.rpow_pos_of_pos hlam gamma) y.2.2).le,
      dirichletSum_def, map_sum, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  calc ∑ t ∈ Kx, ∑ s ∈ Ky,
        Complex.exp (Complex.I * (t.1 : ℂ) * (u.1 : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (s.1 : ℂ) * (u.1 : ℂ))) *
          Complex.exp (Complex.I * (t.2 : ℂ) * (u.2 : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (s.2 : ℂ) * (u.2 : ℂ)))
      = (∑ t ∈ Kx, Complex.exp (Complex.I * (t.1 : ℂ) * (u.1 : ℂ)) *
          Complex.exp (Complex.I * (t.2 : ℂ) * (u.2 : ℂ))) *
        (∑ s ∈ Ky, starRingEnd ℂ (Complex.exp (Complex.I * (s.1 : ℂ) * (u.1 : ℂ))) *
          starRingEnd ℂ (Complex.exp (Complex.I * (s.2 : ℂ) * (u.2 : ℂ)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) := by
        rw [hKx_fac, hKy_fac]
        ring

/-- For fixed $\lambda > 0$ and $\gamma > 0$, `scaledCov X.f d lam gamma` is a valid covariance
kernel on $\mathbb{R}^2_+$. -/
theorem isCovarianceKernel_scaledCov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (X : LinearRandomField2D P) (d : ℝ → ℝ → ℝ)
    {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma) :
    IsCovarianceKernel (scaledCov X.f d lam gamma) := by
  by_cases hd : d lam gamma = 0
  · have hzero : scaledCov X.f d lam gamma = fun _ _ ↦ 0 := by
      ext x y
      simp [scaledCov_def, hd]
    rw [hzero]
    exact isCovarianceKernel_zero
  · let Y : PosQuad → Ω → ℝ := fun x ω ↦ (d lam gamma)⁻¹ * partialSum X.X lam gamma x ω
    have hY_mem : ∀ x : PosQuad, MemLp (Y x) 2 P := fun x ↦
      (memLp_finsetSum _ fun t _ ↦ X.memLp_X t).const_mul _
    have hY_int : ∀ x : PosQuad, ∫ ω, Y x ω ∂P = 0 := fun x ↦ by
      simp only [Y, partialSum_def, integral_const_mul]
      rw [integral_finsetSum _ fun t _ ↦ (X.memLp_X t).integrable one_le_two]
      simp [X.integral_X]
    have hcov_eq : (fun x y : PosQuad ↦ cov[Y x, Y y; P]) = scaledCov X.f d lam gamma := by
      ext x y
      rw [covariance_eq_sub (hY_mem x) (hY_mem y), hY_int x, hY_int y, mul_zero, sub_zero,
        ← scaledCov_eq_expectation X d hlam hgamma hd x y]
      have hmul : (fun ω ↦ Y x ω * Y y ω) =
          fun ω ↦ (d lam gamma) ^ (-2 : ℤ) *
            (partialSum X.X lam gamma x ω * partialSum X.X lam gamma y ω) := by
        ext ω
        simp only [Y, zpow_neg, zpow_two, mul_inv]
        ring
      change ∫ ω, Y x ω * Y y ω ∂P = _
      rw [hmul, integral_const_mul]
    rw [← hcov_eq]
    exact isCovarianceKernel_covariance P hY_mem

/-- Pointwise limits of covariance kernels along a nontrivial filter are covariance kernels. -/
theorem isCovarianceKernel_tendsto {ι T : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → T → T → ℝ} {R : T → T → ℝ}
    (hK : ∀ᶠ i in l, IsCovarianceKernel (K i))
    (hlim : ∀ x y : T, Tendsto (fun i ↦ K i x y) l (𝓝 (R x y))) :
    IsCovarianceKernel R := by
  intro I
  have hsymm : (Matrix.of fun x y : I ↦ R x.1 y.1).IsHermitian := by
    refine Matrix.IsHermitian.ext fun x y ↦ ?_
    have heq : (fun i ↦ K i y.1 x.1) =ᶠ[l] fun i ↦ K i x.1 y.1 :=
      hK.mono fun i hi ↦ hi.symm y.1 x.1
    exact tendsto_nhds_unique (hlim y.1 x.1) ((hlim x.1 y.1).congr' heq.symm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  have hquad_lim : Tendsto (fun i ↦ star v ⬝ᵥ ((Matrix.of fun a b : I ↦ K i a.1 b.1) *ᵥ v))
      l (𝓝 (star v ⬝ᵥ ((Matrix.of fun a b : I ↦ R a.1 b.1) *ᵥ v))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum Finset.univ fun b _ ↦ ?_
    exact ((hlim a.1 b.1).mul_const (v b)).const_mul (v a)
  have hquad_nonneg : ∀ᶠ i in l, 0 ≤ star v ⬝ᵥ ((Matrix.of fun a b : I ↦ K i a.1 b.1) *ᵥ v) :=
    hK.mono fun i hi ↦ (hi I).dotProduct_mulVec_nonneg v
  exact ge_of_tendsto hquad_lim hquad_nonneg

end Covariance

section CoordinateSwap

private lemma prod_swap_preimage_piBox : Prod.swap ⁻¹' piBox = piBox := by
  ext u
  simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_swap, Prod.snd_swap, and_comm]

private lemma measurePreserving_volume_swap :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
  simpa only [Measure.volume_eq_prod] using
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

private lemma measurableEmbedding_swap :
    MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
  (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding

/-- Coordinate-swap transformation of a stationary linear random field on $\mathbb{Z}^2$,
exchanging $(t_1, t_2) \mapsto (t_2, t_1)$ and $(u_1, u_2) \mapsto (u_2, u_1)$. -/
noncomputable def LinearRandomField2D.swap {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) : LinearRandomField2D P where
  a t := X.a t.swap
  summable_a_sq := (Equiv.prodComm ℤ ℤ).summable_iff.mpr X.summable_a_sq
  eps s := X.eps s.swap
  memLp_eps s := X.memLp_eps s.swap
  integral_eps s := X.integral_eps s.swap
  integral_eps_sq s := X.integral_eps_sq s.swap
  indep_eps := X.indep_eps.precomp (Equiv.prodComm ℤ ℤ).injective
  ident_eps s := X.ident_eps s.swap
  X t := X.X t.swap
  memLp_X t := X.memLp_X t.swap
  integral_X t := X.integral_X t.swap
  hasL2Expansion t := by
    refine (X.hasL2Expansion t.swap).congr fun N ↦ ?_
    congr 1
    ext ω
    have hsum : (∑ s ∈ symBox2D N, X.a (t.swap - s) * X.eps s ω) =
        ∑ s ∈ symBox2D N, X.a (t.swap - s.swap) * X.eps s.swap ω := by
      refine Finset.sum_equiv (Equiv.prodComm ℤ ℤ) (fun s ↦ ?_) (fun s _ ↦ rfl)
      simp only [mem_symBox2D_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      tauto
    simp only [symBox2D] at hsum
    rw [hsum]
    rfl
  f u := X.f u.swap
  nonneg_f u := X.nonneg_f u.swap
  integrable_f := by
    have h := (measurePreserving_volume_swap.integrableOn_comp_preimage
      measurableEmbedding_swap (f := X.f) (s := piBox)).mpr X.integrable_f
    rwa [prod_swap_preimage_piBox] at h
  spectral_cov h := by
    have htsum : (∑' s : ℤ × ℤ, X.a s.swap * X.a (s + h).swap) =
        ∑' r : ℤ × ℤ, X.a r * X.a (r + h.swap) := by
      simpa only [Equiv.prodComm_apply, Prod.swap_add] using
        (Equiv.prodComm ℤ ℤ).tsum_eq (fun r ↦ X.a r * X.a (r + h.swap))
    rw [htsum, X.spectral_cov h.swap]
    have hint := measurePreserving_volume_swap.setIntegral_preimage_emb measurableEmbedding_swap
      (fun u : ℝ × ℝ ↦ (Complex.exp (Complex.I * ((h.swap.1 : ℂ) * (u.1 : ℂ) +
        (h.swap.2 : ℂ) * (u.2 : ℂ))) * (X.f u : ℂ)).re) piBox
    rw [prod_swap_preimage_piBox] at hint
    rw [← hint]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring_nf

private lemma swap_ne_zero {x : ℝ × ℝ} (hx : x ≠ (0, 0)) : x.swap ≠ (0, 0) := by
  intro h0
  exact hx (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))

/-- Coordinate-swap symmetry of `AssumptionFLRD`. -/
theorem AssumptionFLRD.swap {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (h : AssumptionFLRD v₁ v₂ L f) :
    AssumptionFLRD v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) where
  v₁_pos := h.v₂_pos
  v₂_pos := h.v₁_pos
  upsilon_gt_one := by
    simpa [anisoOrder_def, add_comm] using h.upsilon_gt_one
  cont_L := h.cont_L.comp continuous_swap.continuousOn fun _ hx ↦ swap_ne_zero hx
  pos_L _ hx := h.pos_L _ (swap_ne_zero hx)
  even_L x := h.even_L x.swap
  inv_L lam hlam x hx := by
    simpa [Prod.swap] using h.inv_L lam hlam x.swap (swap_ne_zero hx)
  asymp_f := by
    have hcomp : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)})
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦ swap_ne_zero hx
    refine (h.asymp_f.comp hcomp).congr fun x ↦ ?_
    simp [anisoRadial_def, add_comm]
  bdd_away delta hdelta := by
    obtain ⟨M, hM⟩ := h.bdd_away delta hdelta
    refine ⟨M, fun x hx hdx ↦ hM x.swap ?_ ?_⟩
    · exact mem_piBox_iff.mpr ⟨(mem_piBox_iff.mp hx).2, (mem_piBox_iff.mp hx).1⟩
    · simpa [l1Norm2_def, add_comm] using hdx

/-- Coordinate-swap symmetry of `AssumptionFND`. -/
theorem AssumptionFND.swap {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (h : AssumptionFND v₁ v₂ L f) :
    AssumptionFND v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) where
  v₁_pos := h.v₂_pos
  v₂_pos := h.v₁_pos
  cont_f := h.cont_f.comp continuous_swap.continuousOn fun x hx ↦
    mem_piBox_iff.mpr ⟨(mem_piBox_iff.mp hx).2, (mem_piBox_iff.mp hx).1⟩
  cont_L := h.cont_L.comp continuous_swap.continuousOn fun _ hx ↦ swap_ne_zero hx
  pos_L _ hx := h.pos_L _ (swap_ne_zero hx)
  even_L x := h.even_L x.swap
  inv_L lam hlam x hx := by
    simpa [Prod.swap] using h.inv_L lam hlam x.swap (swap_ne_zero hx)
  asymp_f := by
    have hcomp : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)})
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦ swap_ne_zero hx
    refine (h.asymp_f.comp hcomp).congr fun x ↦ ?_
    simp [anisoRadial_def, add_comm]

private lemma rpow_gamma_rpow_inv {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma) :
    (lam ^ gamma) ^ gamma⁻¹ = lam := by
  rw [← Real.rpow_mul hlam.le, mul_inv_cancel₀ hgamma.ne', Real.rpow_one]

/-- Coordinate-swap invariance of rectangular partial sums under
$(\lambda, \gamma) \leftrightarrow (\lambda^\gamma, \gamma^{-1})$. -/
theorem partialSum_swap {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) {lam gamma : ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) (x : PosQuad) (ω : Ω) :
    partialSum (fun t ω' ↦ X t.swap ω') (lam ^ gamma) gamma⁻¹
        (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) ω =
      partialSum X lam gamma x ω := by
  simp only [partialSum_def, mkPosQuad_fst, mkPosQuad_snd, rpow_gamma_rpow_inv hlam hgamma]
  refine Finset.sum_equiv (Equiv.prodComm ℤ ℤ) (fun t ↦ ?_) (fun _ _ ↦ rfl)
  simp only [mem_rectIndexSet_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- Coordinate-swap invariance of `scaledCov` under
$(\lambda, \gamma) \leftrightarrow (\lambda^\gamma, \gamma^{-1})$. -/
theorem scaledCov_swap (f : ℝ × ℝ → ℝ) (d d' : ℝ → ℝ → ℝ) {lam gamma : ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) (hd : d' (lam ^ gamma) gamma⁻¹ = d lam gamma)
    (x y : PosQuad) :
    scaledCov (fun u ↦ f u.swap) d' (lam ^ gamma) gamma⁻¹
        (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1) =
      scaledCov f d lam gamma x y := by
  simp only [scaledCov_def, mkPosQuad_fst, mkPosQuad_snd, rpow_gamma_rpow_inv hlam hgamma, hd]
  congr 1
  have hint := measurePreserving_volume_swap.setIntegral_preimage_emb measurableEmbedding_swap
    (fun u : ℝ × ℝ ↦ (dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
      starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
      dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
      starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) * (f u : ℂ)).re) piBox
  rw [prod_swap_preimage_piBox] at hint
  rw [← hint]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  congr 1
  ring

private noncomputable def swapPosQuad (x : PosQuad) : PosQuad :=
  mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1

private lemma swapPosQuad_swap (x : PosQuad) : swapPosQuad (swapPosQuad x) = x :=
  Subtype.ext (Prod.ext rfl rfl)

private lemma continuous_restrict_swap (I : Finset PosQuad) :
    Continuous (fun f : (I.image swapPosQuad) → ℝ ↦
      fun i : I ↦ f ⟨swapPosQuad i.1, Finset.mem_image_of_mem swapPosQuad i.2⟩) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- Coordinate-swap invariance of finite-dimensional convergence (`TendstoFDD`). -/
theorem tendstoFDD_of_swap {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (ℤ × ℤ) → Ω → ℝ} {gamma : ℝ} (hgamma : 0 < gamma)
    {d : ℝ → ℝ} {V : PosQuad → Ω' → ℝ}
    (hT : TendstoFDD
      (fun lam x ω ↦ (d lam)⁻¹ * partialSum (fun t ω ↦ X t.swap ω) lam gamma⁻¹ x ω) P V P') :
    TendstoFDD (fun lam x ω ↦ (d (lam ^ gamma))⁻¹ * partialSum X lam gamma x ω) P
      (fun x ω' ↦ V (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1) ω') P' := by
  intro I
  have hbase := (hT (I.image swapPosQuad)).continuous_comp (continuous_restrict_swap I)
  have hcomp_tend : Tendsto (fun lam : ℝ ↦ lam ^ gamma) atTop atTop :=
    tendsto_rpow_atTop hgamma
  have hpow : TendstoInDistribution
      (fun lam ω ↦ I.restrict fun x ↦ (d (lam ^ gamma))⁻¹ *
        partialSum (fun t ω ↦ X t.swap ω) (lam ^ gamma) gamma⁻¹ (swapPosQuad x) ω)
      atTop (fun ω' ↦ I.restrict fun x ↦ V (swapPosQuad x) ω') (fun _ ↦ P) P' :=
    ⟨fun lam ↦ hbase.forall_aemeasurable (lam ^ gamma), hbase.aemeasurable_limit,
      hbase.tendsto.comp hcomp_tend⟩
  have hmeas : ∀ lam : ℝ, AEMeasurable
      (fun ω ↦ I.restrict fun x ↦ (d (lam ^ gamma))⁻¹ * partialSum X lam gamma x ω) P := by
    intro lam
    by_cases hlam : 0 < lam
    · have heq : (fun ω ↦ I.restrict
          fun x ↦ (d (lam ^ gamma))⁻¹ * partialSum X lam gamma x ω) =
          fun ω ↦ I.restrict fun x ↦ (d (lam ^ gamma))⁻¹ *
            partialSum (fun t ω ↦ X t.swap ω) (lam ^ gamma) gamma⁻¹ (swapPosQuad x) ω := by
        ext ω i
        exact congrArg ((d (lam ^ gamma))⁻¹ * ·) (partialSum_swap X hlam hgamma i.1 ω).symm
      rw [heq]
      exact hpow.forall_aemeasurable lam
    · have hlam_le : lam ≤ 0 := not_lt.mp hlam
      have heq : (fun ω ↦ I.restrict
          fun x ↦ (d (lam ^ gamma))⁻¹ * partialSum X lam gamma x ω) =
          fun _ ↦ (0 : I → ℝ) := by
        ext ω i
        have hfl : ⌊lam * i.1.1.1⌋ ≤ 0 := by
          exact_mod_cast (Int.floor_le _).trans (mul_nonpos_of_nonpos_of_nonneg hlam_le i.1.2.1.le)
        have hempty : intInterval1To (lam * i.1.1.1) = ∅ := by
          rw [intInterval1To_def, Finset.Icc_eq_empty_iff]
          exact not_le.mpr (lt_of_le_of_lt hfl zero_lt_one)
        simp [partialSum_def, rectIndexSet_def, hempty]
      rw [heq]
      exact aemeasurable_const
  refine ⟨hmeas, hpow.aemeasurable_limit, hpow.tendsto.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  refine Subtype.ext (congrArg (Measure.map · P) ?_)
  ext ω i
  exact congrArg ((d (lam ^ gamma))⁻¹ * ·) (partialSum_swap X hlam hgamma i.1 ω)

private lemma mem_of_mem_image_swapPosQuad {I : Finset PosQuad} {j : PosQuad}
    (hj : j ∈ I.image swapPosQuad) : swapPosQuad j ∈ I := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  rwa [swapPosQuad_swap]

private lemma eqFDD_swap_scale {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {mΩ₂ : MeasurableSpace Ω₂} {V₁ : PosQuad → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {V₂ : PosQuad → Ω₂ → ℝ} {P₂ : Measure Ω₂} {a : ℝ} (ha : a ≠ 0)
    (hAEm₁ : ∀ I : Finset PosQuad, AEMeasurable (fun ω ↦ I.restrict (V₁ · ω)) P₁)
    (hAEm₂ : ∀ I : Finset PosQuad, AEMeasurable (fun ω ↦ I.restrict (V₂ · ω)) P₂)
    (h : EqFDD (fun x ω ↦ V₁ (swapPosQuad x) ω) P₁ (fun x ω ↦ a * V₂ (swapPosQuad x) ω) P₂) :
    EqFDD V₂ P₂ (fun x ω ↦ a⁻¹ * V₁ x ω) P₁ := by
  intro I
  have hI := (h (I.image swapPosQuad)).symm
  let g : (I.image swapPosQuad → ℝ) → (I → ℝ) := fun f i ↦
    a⁻¹ * f ⟨swapPosQuad i.1, Finset.mem_image_of_mem swapPosQuad i.2⟩
  have hg : Measurable g :=
    (continuous_pi fun _ ↦ continuous_const.mul (continuous_apply _)).measurable
  let e₁ : (I → ℝ) → (I.image swapPosQuad → ℝ) := fun f j ↦
    f ⟨swapPosQuad j.1, mem_of_mem_image_swapPosQuad j.2⟩
  let e₂ : (I → ℝ) → (I.image swapPosQuad → ℝ) := fun f j ↦
    a * f ⟨swapPosQuad j.1, mem_of_mem_image_swapPosQuad j.2⟩
  have he₁ : Measurable e₁ := (continuous_pi fun _ ↦ continuous_apply _).measurable
  have he₂ : Measurable e₂ :=
    (continuous_pi fun _ ↦ continuous_const.mul (continuous_apply _)).measurable
  have hm₁ : AEMeasurable
      (fun ω ↦ (I.image swapPosQuad).restrict fun x ↦ V₁ (swapPosQuad x) ω) P₁ := by
    have hcomp : (fun ω ↦ (I.image swapPosQuad).restrict fun x ↦ V₁ (swapPosQuad x) ω) =
        e₁ ∘ fun ω ↦ I.restrict (V₁ · ω) := by
      ext ω j
      simp [e₁, Finset.restrict_def]
    rw [hcomp]
    exact he₁.comp_aemeasurable (hAEm₁ I)
  have hm₂ : AEMeasurable
      (fun ω ↦ (I.image swapPosQuad).restrict fun x ↦ a * V₂ (swapPosQuad x) ω) P₂ := by
    have hcomp : (fun ω ↦ (I.image swapPosQuad).restrict fun x ↦ a * V₂ (swapPosQuad x) ω) =
        e₂ ∘ fun ω ↦ I.restrict (V₂ · ω) := by
      ext ω j
      simp [e₂, Finset.restrict_def]
    rw [hcomp]
    exact he₂.comp_aemeasurable (hAEm₂ I)
  have hmap := congrArg (Measure.map g) hI
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hm₂,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hm₁] at hmap
  have hc₂ : g ∘ (fun ω ↦ (I.image swapPosQuad).restrict fun x ↦ a * V₂ (swapPosQuad x) ω) =
      fun ω ↦ I.restrict (V₂ · ω) := by
    ext ω i
    simp [g, Finset.restrict_def, swapPosQuad_swap, inv_mul_cancel_left₀ ha]
  have hc₁ : g ∘ (fun ω ↦ (I.image swapPosQuad).restrict fun x ↦ V₁ (swapPosQuad x) ω) =
      fun ω ↦ I.restrict fun x ↦ a⁻¹ * V₁ x ω := by
    ext ω i
    simp [g, Finset.restrict_def, swapPosQuad_swap]
  simpa only [hc₁, hc₂] using hmap

/-- Coordinate-swap invariance of `ExhibitsScalingTransition`. -/
theorem exhibitsScalingTransition_of_swap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : (ℤ × ℤ) → Ω → ℝ}
    (h : ExhibitsScalingTransition P (fun t ω ↦ X t.swap ω)) :
    ExhibitsScalingTransition P X := by
  rcases h with ⟨hex, gamma₀, Ωp, Ωm, mΩp, mΩm, Pp, Pm, hPp, hPm, Vp, Vm,
    hgamma₀, hVp_nt, hVm_nt, hgt, hlt, hne⟩
  have hAEm_p : ∀ I : Finset PosQuad, AEMeasurable (fun ω ↦ I.restrict (Vp · ω)) Pp := fun I ↦
    (hgt (gamma₀ + 1) (by linarith)).choose_spec I |>.aemeasurable_limit
  have hAEm_m : ∀ I : Finset PosQuad, AEMeasurable (fun ω ↦ I.restrict (Vm · ω)) Pm := fun I ↦
    (hlt (gamma₀ / 2) (by positivity) (by linarith)).choose_spec I |>.aemeasurable_limit
  refine ⟨fun gamma hgamma ↦ ?_, gamma₀⁻¹, Ωm, Ωp, mΩm, mΩp, Pm, Pp, hPm, hPp,
    fun x ω ↦ Vm (swapPosQuad x) ω, fun x ω ↦ Vp (swapPosQuad x) ω, inv_pos.mpr hgamma₀, ?_, ?_,
    fun gamma hgamma ↦ ?_, fun gamma hgamma0 hgamma ↦ ?_, fun a ha heq ↦ ?_⟩
  · obtain ⟨d, Ω', mΩ', P', hP', V, hV_nt, hT⟩ := hex gamma⁻¹ (inv_pos.mpr hgamma)
    refine ⟨fun lam ↦ d (lam ^ gamma), Ω', mΩ', P', hP', fun x ω ↦ V (swapPosQuad x) ω, ?_,
      tendstoFDD_of_swap hgamma hT⟩
    obtain ⟨x, hx⟩ := hV_nt
    exact ⟨swapPosQuad x, by simpa only [swapPosQuad_swap] using hx⟩
  · obtain ⟨x, hx⟩ := hVm_nt
    exact ⟨swapPosQuad x, by simpa only [swapPosQuad_swap] using hx⟩
  · obtain ⟨x, hx⟩ := hVp_nt
    exact ⟨swapPosQuad x, by simpa only [swapPosQuad_swap] using hx⟩
  · have hpos : 0 < gamma := lt_trans (inv_pos.mpr hgamma₀) hgamma
    have hinv : gamma⁻¹ < gamma₀ := inv_lt_of_inv_lt₀ hgamma₀ hgamma
    obtain ⟨d, hT⟩ := hlt gamma⁻¹ (inv_pos.mpr hpos) hinv
    exact ⟨fun lam ↦ d (lam ^ gamma), tendstoFDD_of_swap hpos hT⟩
  · have hinv : gamma₀ < gamma⁻¹ := lt_inv_of_lt_inv₀ hgamma0 hgamma
    obtain ⟨d, hT⟩ := hgt gamma⁻¹ hinv
    exact ⟨fun lam ↦ d (lam ^ gamma), tendstoFDD_of_swap hgamma0 hT⟩
  · exact hne a⁻¹ (inv_pos.mpr ha) (eqFDD_swap_scale ha.ne' hAEm_m hAEm_p heq)

end CoordinateSwap

end Papers.arxiv_2301_02015
