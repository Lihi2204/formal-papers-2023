module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.Existence
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import Papers.arxiv_2310_03467.WaveODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Positivity and Minimal Period of Real Even Periodic Minimizers (arXiv:2310.03467)

This module proves:
1. Smooth-approximation minimization extraction (`exists_real_minimizer_of_approx`) and smooth
   modulus properties (`smoothAbs_props`).
2. Strict positivity (or strict negativity) on `ℝ` of every real even minimizer on
   `evenConstraintSet L α τ` (`real_even_minimizer_pos_or_neg`).
3. Minimal period $L$ and absence of interior critical points on $(0, L/2)$ for every non-constant
   real even minimizer (`real_even_minimizer_hasMinimalPeriod`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-! ### 1. Smooth Approximation Extraction and Smooth Modulus Properties -/

/-- General variational approximation lemma: if a real minimizer `u` in sector `S` is approximated
uniformly by $C^1$ $L$-periodic functions `f n` in `S` with $|f_n| \le |u|$, $|f_n'| \le |u'|$,
and $f_n \to g$ uniformly where $|g| = |u|$, then `g` is realized by a real minimizer `w` in `S`.
-/
theorem exists_real_minimizer_of_approx {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ)
    (S : Submodule ℝ (L2Per L)) (hS_closed : IsClosed (S : Set (L2Per L)))
    {u : H1Per L} (hu_c1 : ContDiff ℝ 1 (eval1D u))
    (hu_tau : lpPowerIntegral L α (WithLp.toLp 2 (u, (0 : H1Per L))) = τ)
    (hu_min : ∀ v : ProdH1Per L, v.ofLp.1.val ∈ S → v.ofLp.2.val ∈ S →
      lpPowerIntegral L α v = τ →
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) ≤ energyB L ω v)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf_c1 : ∀ n, ContDiff ℝ 1 (f n)) (hf_per : ∀ n, Function.Periodic (f n) L)
    (hf_S : ∀ n, (ofContDiffPeriodicH1 (f n) (hf_c1 n) (hf_per n)).val ∈ S)
    (hf_le : ∀ n x, |f n x| ≤ |eval1D u x|)
    (hf_dle : ∀ n x, |deriv (f n) x| ≤ |deriv (eval1D u) x|)
    (hf_unif : ∀ n x, |f n x - g x| ≤ 1 / ((n : ℝ) + 1))
    (hg_abs : ∀ x, |g x| = |eval1D u x|) :
    ∃ w : H1Per L, w.val ∈ S ∧
      lpPowerIntegral L α (WithLp.toLp 2 (w, (0 : H1Per L))) = τ ∧
      energyB L ω (WithLp.toLp 2 (w, (0 : H1Per L))) =
        energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) ∧
      ∀ x, eval1D w x = g x := by
  let Φ : ProdH1Per L := WithLp.toLp 2 (u, (0 : H1Per L))
  let un : ℕ → H1Per L := fun n ↦ ofContDiffPeriodicH1 (f n) (hf_c1 n) (hf_per n)
  let Φn : ℕ → ProdH1Per L := fun n ↦ WithLp.toLp 2 (un n, (0 : H1Per L))
  have hE_le (n : ℕ) : energyB L ω (Φn n) ≤ energyB L ω Φ := by
    have hc1_n : ContDiff ℝ 1 (eval1D (un n)) := by
      rw [eval1D_ofContDiffPeriodicH1]; exact hf_c1 n
    rw [energyB_real_eq_integral hc1_n, energyB_real_eq_integral hu_c1, eval1D_ofContDiffPeriodicH1]
    have h1 : ∫ x in (0 : ℝ)..L, (deriv (f n) x) ^ 2 ≤
        ∫ x in (0 : ℝ)..L, (deriv (eval1D u) x) ^ 2 :=
      intervalIntegral.integral_mono_on hL.out.le
        (((hf_c1 n).continuous_deriv le_rfl).pow 2 |>.intervalIntegrable 0 L)
        ((hu_c1.continuous_deriv le_rfl).pow 2 |>.intervalIntegrable 0 L)
        fun x _ ↦ sq_le_sq.2 (hf_dle n x)
    have h2 : ∫ x in (0 : ℝ)..L, (f n x) ^ 2 ≤ ∫ x in (0 : ℝ)..L, (eval1D u x) ^ 2 :=
      intervalIntegral.integral_mono_on hL.out.le
        ((hf_c1 n).continuous.pow 2 |>.intervalIntegrable 0 L)
        (hu_c1.continuous.pow 2 |>.intervalIntegrable 0 L)
        fun x _ ↦ sq_le_sq.2 (hf_le n x)
    nlinarith
  have hI_tend : Tendsto (fun n ↦ lpPowerIntegral L α (Φn n)) atTop (𝓝 τ) := by
    rw [← hu_tau]
    obtain ⟨R, _, hR_bd⟩ := exists_bound_periodic hL.out hu_c1.continuous
      (eval1D_periodic hL.out.ne' u)
    let p : ℝ → ℝ := fun t ↦ t ^ (α + 2)
    have hp_unif : UniformContinuousOn p (Set.Icc 0 R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (Real.continuous_rpow_const (by linarith)).continuousOn
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hp_unif
      (ε / (2 * L)) (div_pos hε (mul_pos two_pos hL.out))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, lpPowerIntegral_real_eq_integral, lpPowerIntegral_real_eq_integral,
      eval1D_ofContDiffPeriodicH1]
    have hcont_n : Continuous fun x ↦ |f n x| ^ (α + 2) :=
      (hf_c1 n).continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hcont_u : Continuous fun x ↦ |eval1D u x| ^ (α + 2) :=
      hu_c1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    rw [← intervalIntegral.integral_sub (hcont_n.intervalIntegrable 0 L)
      (hcont_u.intervalIntegrable 0 L)]
    have hpt (x : ℝ) : ‖|f n x| ^ (α + 2) - |eval1D u x| ^ (α + 2)‖ ≤ ε / (2 * L) := by
      have hdist : dist |f n x| |eval1D u x| < δ := by
        rw [Real.dist_eq, ← hg_abs x]
        calc |(|f n x| - |g x|)| ≤ |f n x - g x| := abs_abs_sub_abs_le _ _
          _ ≤ 1 / ((n : ℝ) + 1) := hf_unif n x
          _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
          _ < δ := hN
      have h := hδ |f n x| ⟨abs_nonneg _, (hf_le n x).trans (hR_bd x)⟩
        |eval1D u x| ⟨abs_nonneg _, hR_bd x⟩ hdist
      simpa only [Real.dist_eq, Real.norm_eq_abs, p] using h.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (C := ε / (2 * L)) fun x _ ↦ hpt x
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL.out] at hle
    have hmul : ε / (2 * L) * L = ε / 2 := by field_simp [hL.out.ne']
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hI_tend.eventually (Ioi_mem_nhds (half_lt_self hτ)))
  let cn : ℕ → ℝ := fun n ↦ (τ / lpPowerIntegral L α (Φn (n + N))) ^ (1 / (α + 2))
  let Ψn : ℕ → ProdH1Per L := fun n ↦ cn n • Φn (n + N)
  have hI_pos (n : ℕ) : 0 < lpPowerIntegral L α (Φn (n + N)) :=
    lt_trans (half_pos hτ) (hN (n + N) (Nat.le_add_left N n))
  have hcn_pos (n : ℕ) : 0 < cn n := Real.rpow_pos_of_pos (div_pos hτ (hI_pos n)) _
  have hΨn_S1 (n : ℕ) : (Ψn n).ofLp.1.val ∈ S := by
    change (cn n • un (n + N)).val ∈ S
    rw [PeriodicSobolev.val_smul]; exact S.smul_mem _ (hf_S (n + N))
  have hΨn_snd (n : ℕ) : (Ψn n).ofLp.2 = 0 := smul_zero _
  have hΨn_tau (n : ℕ) : lpPowerIntegral L α (Ψn n) = τ := by
    dsimp [Ψn]; rw [lpPowerIntegral_smul (hcn_pos n).le]
    dsimp [cn]
    rw [← Real.rpow_mul (div_pos hτ (hI_pos n)).le, one_div_mul_cancel (by linarith : α + 2 ≠ 0),
      Real.rpow_one, div_mul_cancel₀ τ (hI_pos n).ne']
  have hcn_tend : Tendsto cn atTop (𝓝 1) := by
    have hshift : Tendsto (fun n ↦ lpPowerIntegral L α (Φn (n + N))) atTop (𝓝 τ) :=
      hI_tend.comp (tendsto_add_atTop_nat N)
    have hdiv : Tendsto (fun n ↦ τ / lpPowerIntegral L α (Φn (n + N))) atTop (𝓝 (τ / τ)) :=
      tendsto_const_nhds.div hshift hτ.ne'
    rw [div_self hτ.ne'] at hdiv
    have h1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (α + 2))).tendsto
      1).comp hdiv
    rw [Real.one_rpow] at h1
    exact h1
  have hE_Ψn_tend : Tendsto (fun n ↦ energyB L ω (Ψn n)) atTop (𝓝 (energyB L ω Φ)) := by
    have hupper : Tendsto (fun n ↦ (cn n) ^ 2 * energyB L ω Φ) atTop (𝓝 (energyB L ω Φ)) := by
      simpa using (hcn_tend.pow 2).mul_const (energyB L ω Φ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hu_min (Ψn n) (hΨn_S1 n) (by rw [hΨn_snd n]; exact S.zero_mem) (hΨn_tau n))
      (fun n ↦ by
        dsimp [Ψn]; rw [energyB_smul]
        exact mul_le_mul_of_nonneg_left (hE_le (n + N)) (sq_nonneg _))
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ n : ℕ, ‖energyB L ω (Ψn n)‖ ≤ M₀ := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hE_Ψn_tend).subset_closedBall 0
    exact ⟨B, fun n ↦ by simpa [Real.norm_eq_abs] using hB (mem_range_self n)⟩
  let M : ℝ := Real.sqrt (2 * max M₀ 0 / min 1 ω)
  have hΨn_bd (n : ℕ) : ‖Ψn n‖ ≤ M := by
    obtain ⟨hmin_pos, hlo, _⟩ := energyB_equiv_norm_sq hω (Ψn n)
    have hE_bd : energyB L ω (Ψn n) ≤ max M₀ 0 := by
      have h := hM₀ n
      rw [Real.norm_eq_abs, abs_of_nonneg (energyB_nonneg hω.le _)] at h
      exact h.trans (le_max_left _ _)
    have hsq : ‖Ψn n‖ ^ 2 ≤ 2 * max M₀ 0 / min 1 ω := by rw [le_div_iff₀ hmin_pos]; linarith
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨Ψstar, σ, hσ, hL2, hE_le_star⟩ :=
    exists_subseq_prodH1_tendsto_L2_energyB_le hω hΨn_bd hE_Ψn_tend
  have hL2_1 : Tendsto (fun j ↦ PeriodicSobolev.toL2 (Ψn (σ j)).ofLp.1) atTop
      (𝓝 (PeriodicSobolev.toL2 Ψstar.ofLp.1)) := by
    have hcont : Continuous (fun v : ProdL2Per L ↦ WithLp.fst v) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous
    simpa [Function.comp_def, prodH1ToL2_fst] using (hcont.tendsto _).comp hL2
  have hL2_2 : Tendsto (fun j ↦ PeriodicSobolev.toL2 (Ψn (σ j)).ofLp.2) atTop
      (𝓝 (PeriodicSobolev.toL2 Ψstar.ofLp.2)) := by
    have hcont : Continuous (fun v : ProdL2Per L ↦ WithLp.snd v) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous
    simpa [Function.comp_def, prodH1ToL2_snd] using (hcont.tendsto _).comp hL2
  have hS1_star : Ψstar.ofLp.1.val ∈ S :=
    hS_closed.mem_of_tendsto (by simpa only [PeriodicSobolev.toL2_apply] using hL2_1)
      (Eventually.of_forall fun j ↦ hΨn_S1 (σ j))
  have h2_zero : Ψstar.ofLp.2 = 0 := by
    have hzero_tend : Tendsto (fun _ : ℕ ↦ (0 : L2Per L)) atTop
        (𝓝 Ψstar.ofLp.2.val) := by
      rw [← PeriodicSobolev.toL2_apply]
      refine hL2_2.congr fun j ↦ ?_
      rw [hΨn_snd (σ j), map_zero]
    exact PeriodicSobolev.ext
      ((tendsto_nhds_unique hzero_tend tendsto_const_nhds).trans
        (PeriodicSobolev.val_zero (d := 1) (L := L) (m := 1)).symm)
  have hstar_eq : Ψstar = WithLp.toLp 2 (Ψstar.ofLp.1, (0 : H1Per L)) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl h2_zero)
  have htau_star : lpPowerIntegral L α Ψstar = τ := by
    have ht := tendsto_lpPowerIntegral_of_bounded_tendsto_L2 hα (fun j ↦ hΨn_bd (σ j)) hL2
    have hconst : (fun j ↦ lpPowerIntegral L α (Ψn (σ j))) = fun _ ↦ τ :=
      funext fun j ↦ hΨn_tau (σ j)
    rw [hconst] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  have hE_eq_star : energyB L ω Ψstar = energyB L ω Φ :=
    le_antisymm hE_le_star (hu_min Ψstar hS1_star (by rw [h2_zero]; exact S.zero_mem) htau_star)
  have heval_star : ∀ x, eval1D Ψstar.ofLp.1 x = g x := by
    have hM1 (j : ℕ) : ‖(Ψn (σ j)).ofLp.1‖ ≤ M := by
      have hsq : ‖Ψn (σ j)‖ ^ 2 = ‖(Ψn (σ j)).ofLp.1‖ ^ 2 + ‖(Ψn (σ j)).ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (Ψn (σ j))
      have h1 : ‖(Ψn (σ j)).ofLp.1‖ ≤ ‖Ψn (σ j)‖ := by
        nlinarith [norm_nonneg (Ψn (σ j)), norm_nonneg (Ψn (σ j)).ofLp.1,
          sq_nonneg ‖(Ψn (σ j)).ofLp.2‖]
      exact h1.trans (hΨn_bd (σ j))
    have hunif := tendsto_eval1D_uniform_of_bounded_tendsto_L2 hM1 hL2_1
    intro x
    have ht1 : Tendsto (fun j ↦ eval1D (Ψn (σ j)).ofLp.1 x) atTop (𝓝 (eval1D Ψstar.ofLp.1 x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨J, hJ⟩ := hunif ε hε
      exact ⟨J, fun j hj ↦ by rw [Real.dist_eq]; exact hJ j hj x⟩
    have hfg : Tendsto (fun j ↦ f (σ j + N) x) atTop (𝓝 (g x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
      refine ⟨K₀, fun j hj ↦ ?_⟩
      rw [Real.dist_eq]
      have hle_j : K₀ ≤ σ j + N := le_trans hj (le_trans (hσ.id_le j) (Nat.le_add_right _ _))
      calc |f (σ j + N) x - g x|
          ≤ 1 / (((σ j + N : ℕ) : ℝ) + 1) := hf_unif (σ j + N) x
        _ ≤ 1 / ((K₀ : ℝ) + 1) := by gcongr
        _ < ε := hK₀
    have ht2 : Tendsto (fun j ↦ eval1D (Ψn (σ j)).ofLp.1 x) atTop (𝓝 (g x)) := by
      have hmul : Tendsto (fun j ↦ cn (σ j) * f (σ j + N) x) atTop (𝓝 (1 * g x)) :=
        (hcn_tend.comp hσ.tendsto_atTop).mul hfg
      rw [one_mul] at hmul
      refine hmul.congr fun j ↦ ?_
      change cn (σ j) * f (σ j + N) x = eval1D (cn (σ j) • un (σ j + N)) x
      rw [eval1D_smul, eval1D_ofContDiffPeriodicH1]
    exact tendsto_nhds_unique ht1 ht2
  exact ⟨Ψstar.ofLp.1, hS1_star, hstar_eq ▸ htau_star, hstar_eq ▸ hE_eq_star, heval_star⟩

/-- Regularized modulus $g_\varepsilon(x) = \sqrt{\varphi(x)^2 + \varepsilon^2} - \varepsilon$
for $C^1$ functions $\varphi$. -/
theorem smoothAbs_props {φ : ℝ → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) :
    let g : ℝ → ℝ := fun x ↦ Real.sqrt (φ x ^ 2 + ε ^ 2) - ε
    ContDiff ℝ 1 g ∧
    (∀ x, HasDerivAt g (φ x * deriv φ x / Real.sqrt (φ x ^ 2 + ε ^ 2)) x) ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ |φ x| ∧ |g x - (|φ x|)| ≤ ε) ∧
    (∀ x, |deriv g x| ≤ |deriv φ x|) := by
  intro g
  have hpos (x : ℝ) : 0 < φ x ^ 2 + ε ^ 2 := by positivity
  have hd (x : ℝ) : HasDerivAt g (φ x * deriv φ x / Real.sqrt (φ x ^ 2 + ε ^ 2)) x := by
    have hφd : HasDerivAt φ (deriv φ x) x := (hφ_c1.differentiable one_ne_zero x).hasDerivAt
    have hsq : HasDerivAt (fun t ↦ φ t ^ 2 + ε ^ 2) (2 * φ x * deriv φ x) x := by
      simpa [mul_assoc] using (hφd.pow 2).add_const (ε ^ 2)
    have hrt : HasDerivAt (fun t ↦ Real.sqrt (φ t ^ 2 + ε ^ 2))
        ((2 * φ x * deriv φ x) / (2 * Real.sqrt (φ x ^ 2 + ε ^ 2))) x := by
      have hrp := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hpos x).ne')
      have heq : (fun t ↦ (φ t ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)) =
          fun t ↦ Real.sqrt (φ t ^ 2 + ε ^ 2) :=
        funext fun t ↦ (Real.sqrt_eq_rpow (φ t ^ 2 + ε ^ 2)).symm
      rw [heq] at hrp
      refine hrp.congr_deriv ?_
      have hne : Real.sqrt (φ x ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos x)).ne'
      have hneg_half : (φ x ^ 2 + ε ^ 2) ^ ((1 / 2 : ℝ) - 1) =
          (Real.sqrt (φ x ^ 2 + ε ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hpos x).le,
          ← Real.sqrt_eq_rpow]
      rw [hneg_half]; field_simp [hne]
    refine (hrt.sub_const ε).congr_deriv ?_
    have hne : Real.sqrt (φ x ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos x)).ne'
    field_simp [hne]
  have hd_eq : deriv g = fun x ↦ φ x * deriv φ x / Real.sqrt (φ x ^ 2 + ε ^ 2) :=
    funext fun x ↦ (hd x).deriv
  have hc1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.2 ⟨fun x ↦ (hd x).differentiableAt, by
    rw [hd_eq]
    exact (hφ_c1.continuous.mul (hφ_c1.continuous_deriv le_rfl)).div
      (((hφ_c1.continuous.pow 2).add continuous_const).sqrt)
      fun x ↦ (Real.sqrt_pos.2 (hpos x)).ne'⟩
  refine ⟨hc1, hd, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ε ≤ Real.sqrt (φ x ^ 2 + ε ^ 2) :=
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt (φ x ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (φ x)])
    have h2 : |φ x| ≤ Real.sqrt (φ x ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    have h3 : Real.sqrt (φ x ^ 2 + ε ^ 2) ≤ |φ x| + ε := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, sq_abs]; nlinarith [abs_nonneg (φ x)]
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith,
      by dsimp [g]; rw [abs_le]; constructor <;> linarith⟩
  · rw [hd_eq, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.2 (hpos x))]
    have hle : |φ x| ≤ Real.sqrt (φ x ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    rw [div_le_iff₀ (Real.sqrt_pos.2 (hpos x)), mul_comm |deriv φ x|]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-! ### 2. Strict Positivity and Minimal Period of Real Even Minimizers -/

/-- Every real even minimizer on `evenConstraintSet L α τ` is strictly positive everywhere or
strictly negative everywhere on `ℝ`. -/
theorem real_even_minimizer_pos_or_neg {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) {u : H1Per L}
    (hmem : WithLp.toLp 2 (u, (0 : H1Per L)) ∈ evenConstraintSet L α τ)
    (hmin : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infEvenEnergy L α ω τ) :
    (∀ x, 0 < eval1D u x) ∨ (∀ x, eval1D u x < 0) := by
  have hm := (mem_evenConstraintSet_iff L α τ _).1 hmem
  have hEL := even_minimizer_euler_lagrange hα hω hτ hmem hmin
  obtain ⟨hφ_c2, hφ_per, _⟩ := real_wave_ode_of_complex_real hEL.2.2
  have hφ_c1 : ContDiff ℝ 1 (eval1D u) := hφ_c2.of_le (by norm_num)
  have hφ_even : ∀ x, eval1D u (-x) = eval1D u x := eval1D_even_of_isEvenL2 hm.1
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  let f : ℕ → ℝ → ℝ := fun n x ↦ Real.sqrt (eval1D u x ^ 2 + ε n ^ 2) - ε n
  have hf_c1 (n : ℕ) : ContDiff ℝ 1 (f n) := (smoothAbs_props hφ_c1 (hε_pos n)).1
  have hf_per (n : ℕ) : Function.Periodic (f n) L := fun x ↦ by dsimp [f]; rw [hφ_per x]
  have hf_even (n : ℕ) (x : ℝ) : f n (-x) = f n x := by dsimp [f]; rw [hφ_even x]
  have hu_min : ∀ v : ProdH1Per L, v.ofLp.1.val ∈ evenL2Submodule L →
      v.ofLp.2.val ∈ evenL2Submodule L → lpPowerIntegral L α v = τ →
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) ≤ energyB L ω v := fun v hv1 hv2 hvt ↦ by
    rw [hmin, infEvenEnergy_def]
    exact csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ energyB_nonneg hω.le w⟩
      ⟨v, (mem_evenConstraintSet_iff L α τ v).2
        ⟨(mem_evenL2Submodule_iff _).1 hv1, (mem_evenL2Submodule_iff _).1 hv2, hvt⟩, rfl⟩
  have hf_abs : ∀ (n : ℕ) (x : ℝ), |f n x| ≤ |eval1D u x| := fun n x ↦ by
    have hp := (smoothAbs_props hφ_c1 (hε_pos n)).2.2.1 x
    rw [abs_of_nonneg hp.1]; exact hp.2.1
  obtain ⟨w, hw_S, hw_tau, hw_E, hw_eval⟩ := exists_real_minimizer_of_approx hα hω hτ
    (evenL2Submodule L) (isClosed_evenL2Submodule L) hφ_c1 hm.2.2 hu_min f (fun x ↦ |eval1D u x|)
    hf_c1 hf_per (fun n ↦ (mem_evenL2Submodule_iff _).2 (isEvenL2_of_even_contDiff (hf_c1 n)
      (hf_per n) (hf_even n)))
    hf_abs (fun n x ↦ (smoothAbs_props hφ_c1 (hε_pos n)).2.2.2 x)
    (fun n x ↦ ((smoothAbs_props hφ_c1 (hε_pos n)).2.2.1 x).2.2) (fun x ↦ abs_abs _)
  have hw_mem : WithLp.toLp 2 (w, (0 : H1Per L)) ∈ evenConstraintSet L α τ :=
    (mem_evenConstraintSet_iff L α τ _).2
      ⟨(mem_evenL2Submodule_iff _).1 hw_S,
       (mem_evenL2Submodule_iff _).1 (evenL2Submodule L).zero_mem, hw_tau⟩
  have hw_EL := even_minimizer_euler_lagrange hα hω hτ hw_mem (hw_E.trans hmin)
  obtain ⟨hw_c2, hw_per, hw_ode⟩ := real_wave_ode_of_complex_real hw_EL.2.2
  have hne : ∀ x, eval1D u x ≠ 0 := fun x₀ hx₀ ↦ by
    have hw0 : eval1D w x₀ = 0 := by rw [hw_eval x₀, hx₀, abs_zero]
    have hmin_loc : IsLocalMin (eval1D w) x₀ :=
      Filter.Eventually.of_forall fun x ↦ by rw [hw0, hw_eval x]; exact abs_nonneg _
    have hzero : ∀ x, eval1D w x = 0 :=
      wave_ode_eq_zero_of_zero_init hL.out hα hw_c2 hw_per hw_ode hw0 hmin_loc.deriv_eq_zero
    have htau0 : lpPowerIntegral L α (WithLp.toLp 2 (w, (0 : H1Per L))) = 0 := by
      rw [lpPowerIntegral_real_eq_integral]
      simp [hzero, Real.zero_rpow (by linarith : α + 2 ≠ 0)]
    linarith [hw_tau, htau0]
  have hIcc := sign_of_nonzero_on_Icc hL.out.le hφ_c2.continuous.continuousOn fun x _ ↦ hne x
  rcases hIcc with hpos | hneg
  · left; intro x
    obtain ⟨y, hy, hxy⟩ := hφ_per.exists_mem_Ico₀ hL.out x
    rw [hxy]; exact hpos y ⟨hy.1, hy.2.le⟩
  · right; intro x
    obtain ⟨y, hy, hxy⟩ := hφ_per.exists_mem_Ico₀ hL.out x
    rw [hxy]; exact hneg y ⟨hy.1, hy.2.le⟩

private theorem periodic_of_int_lin_comb {φ : ℝ → ℝ} {p q : ℝ} (hp : Function.Periodic φ p)
    (hq : Function.Periodic φ q) (a b : ℤ) :
    Function.Periodic φ ((a : ℝ) * p + (b : ℝ) * q) := fun x ↦ by
  have ha := hp.int_mul a
  have hb := hq.int_mul b
  rw [← add_assoc, hb (x + (a : ℝ) * p), ha x]

private theorem exists_div_period_of_smaller_period {L T : ℝ} (hL : 0 < L)
    (hT0 : 0 < T) (hTL : T < L) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ L) (hφ_T : Function.Periodic φ T)
    (hnc : ∃ x y, φ x ≠ φ y) :
    ∃ m : ℕ, 2 ≤ m ∧ Function.Periodic φ (L / (m : ℝ)) := by
  let P : Set ℝ := { p : ℝ | 0 < p ∧ Function.Periodic φ p }
  have hP_ne : P.Nonempty := ⟨T, hT0, hφ_T⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ hp ↦ hp.1.le⟩
  let p₀ : ℝ := sInf P
  have hp₀_nn : 0 ≤ p₀ := le_csInf hP_ne fun _ hp ↦ hp.1.le
  have hp₀_pos : 0 < p₀ := by
    refine lt_of_le_of_ne hp₀_nn fun h0 ↦ ?_
    have hconst : ∀ x, φ x = φ 0 := fun x ↦ by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hφ_cont.continuousAt ε hε
      obtain ⟨p, hp_mem, hp_lt⟩ := exists_lt_of_csInf_lt hP_ne (h0.symm ▸ hδ_pos)
      obtain ⟨y, hy, hxy⟩ := hp_mem.2.exists_mem_Ico₀ hp_mem.1 x
      rw [hxy]; refine (hδ ?_).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      exact hy.2.trans hp_lt
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (by rw [hconst x, hconst y])
  have hp₀_per : Function.Periodic φ p₀ := fun x ↦ by
    have hex (n : ℕ) : ∃ p ∈ P, p < p₀ + 1 / ((n : ℝ) + 1) :=
      exists_lt_of_csInf_lt hP_ne (lt_add_of_pos_right p₀ (by positivity))
    choose pn hpn_mem hpn_lt using hex
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpn_tend : Tendsto pn atTop (𝓝 p₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := p₀)).add h0)
        (fun n ↦ csInf_le hP_bdd (hpn_mem n)) (fun n ↦ (hpn_lt n).le)
    have h1 : Tendsto (fun n ↦ φ (x + pn n)) atTop (𝓝 (φ (x + p₀))) :=
      (hφ_cont.tendsto (x + p₀)).comp (tendsto_const_nhds.add hpn_tend)
    have h2 : (fun n ↦ φ (x + pn n)) = fun _ ↦ φ x := funext fun n ↦ (hpn_mem n).2 x
    rw [h2] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
  let m : ℕ := Nat.floor (L / p₀)
  let r : ℝ := L - (m : ℝ) * p₀
  have hr_nn : 0 ≤ r := by
    dsimp [r, m]
    exact sub_nonneg.2 ((le_div_iff₀ hp₀_pos).1 (Nat.floor_le (div_nonneg hL.le hp₀_pos.le)))
  have hr_lt : r < p₀ := by
    dsimp [r, m]
    have h1 : L < ((m : ℝ) + 1) * p₀ := (div_lt_iff₀ hp₀_pos).1 (Nat.lt_floor_add_one (L / p₀))
    linarith
  have hr_per : Function.Periodic φ r := by
    have h := periodic_of_int_lin_comb hφ_per hp₀_per 1 (-(m : ℤ))
    simpa [r, sub_eq_add_neg] using h
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
    exact not_lt_of_ge (csInf_le hP_bdd ⟨hr_pos, hr_per⟩) hr_lt
  have hL_eq : L = (m : ℝ) * p₀ := by linarith
  have hp₀_lt_L : p₀ < L := (csInf_le hP_bdd ⟨hT0, hφ_T⟩).trans_lt hTL
  have hm_ge2 : 2 ≤ m := by
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by nlinarith
    have : 1 < m := Nat.one_lt_cast.1 hm_gt1
    omega
  refine ⟨m, hm_ge2, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [show L / (m : ℝ) = p₀ by rw [hL_eq]; field_simp [hm_pos.ne']]
  exact hp₀_per

private theorem intervalIntegral_comp_div_periodic {L : ℝ} {m : ℕ} (hm : 0 < m)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (L / (m : ℝ))) :
    ∫ x in (0 : ℝ)..L, g (x / (m : ℝ)) = ∫ y in (0 : ℝ)..L, g y := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : ∫ x in (0 : ℝ)..L, g (x / (m : ℝ)) = (m : ℝ) * ∫ y in (0 : ℝ)..(L / (m : ℝ)), g y := by
    simpa [zero_div, smul_eq_mul] using intervalIntegral.integral_comp_div (f := g) (a := (0 : ℝ))
      (b := L) hmR.ne'
  have hmul : ∀ k : ℕ, ∫ y in (0 : ℝ)..((k : ℝ) * (L / (m : ℝ))), g y =
      (k : ℝ) * ∫ y in (0 : ℝ)..(L / (m : ℝ)), g y := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _), ih]
      have hshift : ∫ y in ((k : ℝ) * (L / (m : ℝ)))..((k : ℝ) * (L / (m : ℝ)) + L / (m : ℝ)), g y =
          ∫ y in (0 : ℝ)..(L / (m : ℝ)), g y := by
        simpa [zero_add] using hg_per.intervalIntegral_add_eq ((k : ℝ) * (L / (m : ℝ))) 0
      rw [hshift]; ring
  rw [h1, ← hmul m, mul_div_cancel₀ L hmR.ne']

/-- Every non-constant real even minimizer on `evenConstraintSet L α τ` has minimal period $L$
and has no critical points in $(0, L/2)$. -/
theorem real_even_minimizer_hasMinimalPeriod {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) {u : H1Per L}
    (hmem : WithLp.toLp 2 (u, (0 : H1Per L)) ∈ evenConstraintSet L α τ)
    (hmin : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infEvenEnergy L α ω τ)
    (hnc : ∃ x y, eval1D u x ≠ eval1D u y) :
    HasMinimalPeriod (eval1D u) L ∧ ∀ x ∈ Set.Ioo 0 (L / 2), deriv (eval1D u) x ≠ 0 := by
  have hm := (mem_evenConstraintSet_iff L α τ _).1 hmem
  have hEL := even_minimizer_euler_lagrange hα hω hτ hmem hmin
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := real_wave_ode_of_complex_real hEL.2.2
  have hφ_c1 : ContDiff ℝ 1 (eval1D u) := hφ_c2.of_le (by norm_num)
  have hφ_even : ∀ x, eval1D u (-x) = eval1D u x := eval1D_even_of_isEvenL2 hm.1
  have hminper : HasMinimalPeriod (eval1D u) L := by
    rw [hasMinimalPeriod_iff]
    refine ⟨hL.out, hφ_per, fun T hT0 hTL hTper ↦ ?_⟩
    obtain ⟨m, hm2, hm_per⟩ := exists_div_period_of_smaller_period hL.out hT0 hTL
      hφ_c2.continuous hφ_per hTper hnc
    have hm_pos : 0 < m := by omega
    let f : ℝ → ℝ := fun x ↦ eval1D u (x / (m : ℝ))
    have hf_c1 : ContDiff ℝ 1 f := hφ_c1.comp (contDiff_id.div_const (m : ℝ))
    have hf_per : Function.Periodic f L := fun x ↦ by
      dsimp [f]; rw [add_div]; exact hm_per (x / (m : ℝ))
    have hf_even : ∀ x, f (-x) = f x := fun x ↦ by dsimp [f]; rw [neg_div, hφ_even]
    have hf_deriv : deriv f = fun x ↦ (m : ℝ)⁻¹ * deriv (eval1D u) (x / (m : ℝ)) :=
      funext fun x ↦ by
        have h1 : HasDerivAt (fun t ↦ t / (m : ℝ)) (1 / (m : ℝ)) x :=
          (hasDerivAt_id x).div_const (m : ℝ)
        have h2 := ((hφ_c1.differentiable one_ne_zero (x / (m : ℝ))).hasDerivAt.comp x h1).deriv
        simpa [f, Function.comp_def, one_div, mul_comm] using h2
    let v : H1Per L := ofContDiffPeriodicH1 f hf_c1 hf_per
    let Ψ : ProdH1Per L := WithLp.toLp 2 (v, (0 : H1Per L))
    have hΨ_tau : lpPowerIntegral L α Ψ = τ := by
      rw [← hm.2.2, lpPowerIntegral_real_eq_integral, lpPowerIntegral_real_eq_integral,
        eval1D_ofContDiffPeriodicH1]
      exact intervalIntegral_comp_div_periodic hm_pos
        (g := fun y ↦ |eval1D u y| ^ (α + 2))
        (hφ_c1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith))
        (fun x ↦ by dsimp only; rw [hm_per x])
    have hΨ_mem : Ψ ∈ evenConstraintSet L α τ :=
      (mem_evenConstraintSet_iff L α τ Ψ).2
        ⟨isEvenL2_of_even_contDiff hf_c1 hf_per hf_even,
         (mem_evenL2Submodule_iff _).1 (evenL2Submodule L).zero_mem, hΨ_tau⟩
    have hL2_eq : ∫ x in (0 : ℝ)..L, (f x) ^ 2 = ∫ y in (0 : ℝ)..L, (eval1D u y) ^ 2 :=
      intervalIntegral_comp_div_periodic hm_pos (g := fun y ↦ (eval1D u y) ^ 2)
        (hφ_c1.continuous.pow 2) (fun x ↦ by dsimp only; rw [hm_per x])
    have hgrad_eq : ∫ x in (0 : ℝ)..L, (deriv f x) ^ 2 =
        ((m : ℝ) ^ 2)⁻¹ * ∫ y in (0 : ℝ)..L, (deriv (eval1D u) y) ^ 2 := by
      rw [hf_deriv]
      have hpull : ∫ x in (0 : ℝ)..L, ((m : ℝ)⁻¹ * deriv (eval1D u) (x / (m : ℝ))) ^ 2 =
          ((m : ℝ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..L, (deriv (eval1D u) (x / (m : ℝ))) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow, inv_pow]
      rw [hpull]; congr 1
      exact intervalIntegral_comp_div_periodic hm_pos (g := fun y ↦ (deriv (eval1D u) y) ^ 2)
        ((hφ_c1.continuous_deriv le_rfl).pow 2)
        (fun x ↦ by dsimp only; rw [periodic_deriv_real hm_per x])
    have hgrad_pos : 0 < ∫ y in (0 : ℝ)..L, (deriv (eval1D u) y) ^ 2 := by
      refine intervalIntegral_sq_pos_of_ne hL.out (hφ_c1.continuous_deriv le_rfl) ?_
      by_contra hall; push Not at hall
      have hall_R : ∀ x : ℝ, deriv (eval1D u) x = 0 := fun x ↦ by
        obtain ⟨y, hy, hxy⟩ := (periodic_deriv_real hφ_per).exists_mem_Ico₀ hL.out x
        rw [hxy]; exact hall y ⟨hy.1, hy.2.le⟩
      obtain ⟨x, y, hxy⟩ := hnc
      exact hxy (is_const_of_deriv_eq_zero (hφ_c1.differentiable one_ne_zero) hall_R x y)
    have hE_lt : energyB L ω Ψ < energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) := by
      have hv_c1 : ContDiff ℝ 1 (eval1D v) := by rw [eval1D_ofContDiffPeriodicH1]; exact hf_c1
      rw [energyB_real_eq_integral hv_c1, energyB_real_eq_integral hφ_c1,
        eval1D_ofContDiffPeriodicH1, hL2_eq, hgrad_eq]
      have hinv_lt : ((m : ℝ) ^ 2)⁻¹ < 1 := by
        have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      nlinarith
    have hle_min : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) ≤ energyB L ω Ψ := by
      rw [hmin, infEvenEnergy_def]
      exact csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ energyB_nonneg hω.le w⟩ ⟨Ψ, hΨ_mem, rfl⟩
    linarith
  refine ⟨hminper, fun x₁ hx₁ hdx₁ ↦ ?_⟩
  have hr := wave_ode_reflect_of_deriv_zero hL.out hα hφ_c2 hφ_per hφ_ode hdx₁
  have h2x_per : Function.Periodic (eval1D u) (2 * x₁) := fun x ↦ by
    have h1 := hr (-x); rw [sub_neg_eq_add, add_comm, hφ_even x] at h1; exact h1
  exact ((hasMinimalPeriod_iff _ _).1 hminper).2.2 (2 * x₁) (by linarith [hx₁.1])
    (by linarith [hx₁.2]) h2x_per

end Papers.arxiv_2310_03467

end
