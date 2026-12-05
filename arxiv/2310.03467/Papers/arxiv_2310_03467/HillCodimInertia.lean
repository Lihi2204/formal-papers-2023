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
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding

public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hill Operator Bridges, ODE Regularity, and Codimension-1 Inertia (arXiv:2310.03467)

This module sets up the general Hill operator `hillOpGen`, quadratic-form identities for
`hillForm1`, $C^2$ ODE differentiability for $\varphi'$ and eigenfunctions, symmetry reflections,
and the codimension-1 negative inertia bound `hill_neg_inertia_eq_one_of_codim_one`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open PeriodicSobolev (toL2 toLower val_add val_smul val_toLower val_zero toL2_apply toL2_toLower)
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-- General periodic Hill operator $-\partial_x^2 + q$ mapping `H2Per L` to `L2Per L`. -/
def hillOpGen {L : ℝ} [Fact (0 < L)] {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u : H2Per L) : L2Per L :=
  -toL2 (periodicLaplacianL 1 L 0 u) + mulPotentialCLM L q hq_cont hq_per (toL2 u)

/-- Action of `hillOpGen` on an element of `H2Per L`. -/
@[simp]
theorem hillOpGen_apply {L : ℝ} [Fact (0 < L)] {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u : H2Per L) :
    hillOpGen hq_cont hq_per u =
      -toL2 (periodicLaplacianL 1 L 0 u) + mulPotentialCLM L q hq_cont hq_per (toL2 u) := by
  rfl

/-- Surjectivity of `toTorus1 L` onto `UnitAddTorus (Fin 1)` for `L ≠ 0`. -/
theorem exists_toTorus1_eq {L : ℝ} (hL : L ≠ 0) (z : UnitAddTorus (Fin 1)) :
    ∃ x : ℝ, z = toTorus1 L x := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (z 0)
  exact ⟨L * t, funext fun i ↦ by
    rw [Subsingleton.elim i 0, toTorus1_def, mul_div_cancel_left₀ t hL, ht]⟩

section Sec1
variable {L α ω : ℝ} [hL : Fact (0 < L)]

/-- Representation of `hillForm1` on `H2Per L` via the $L^2$ inner product with `hillOp1`. -/
theorem hillForm1_toLower_eq_inner (hα : 0 < α) (φ : ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) (u : H2Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per (toLower (by omega) u) (toLower (by omega) u) =
      ⟪hillOp1 L α ω hα φ hφ_cont hφ_per u, toL2 u⟫_ℝ := by
  have h := hillFormGen_eq_inner_hillOpGen (continuous_potential1 (ω := ω) hα hφ_cont)
    (periodic_potential1 (α := α) (ω := ω) hφ_per) u (toLower (by omega) u)
  rw [hillForm1_apply, hillOp1_apply, toL2_toLower]; rwa [toL2_toLower] at h

omit hL in
/-- Diagonal of `periodicGradInner` equals `periodicGradEnergy`. -/
theorem periodicGradInner_self (u : H1Per L) :
    periodicGradInner 1 L u u = periodicGradEnergy 1 L u := by
  rw [periodicGradInner_def, periodicGradEnergy_def]; exact tsum_congr fun _ ↦ by ring

private theorem periodicGradInner_add_left (u₁ u₂ v : H1Per L) :
    periodicGradInner 1 L (u₁ + u₂) v =
      periodicGradInner 1 L u₁ v + periodicGradInner 1 L u₂ v := by
  have h0 := inner_one_eq_L2_add_periodicGradInner (u₁ + u₂) v
  rw [inner_add_left, map_add, inner_add_left] at h0
  linarith [inner_one_eq_L2_add_periodicGradInner u₁ v, inner_one_eq_L2_add_periodicGradInner u₂ v]

private theorem periodicGradInner_smul_left (c : ℝ) (u v : H1Per L) :
    periodicGradInner 1 L (c • u) v = c * periodicGradInner 1 L u v := by
  have h0 := inner_one_eq_L2_add_periodicGradInner (c • u) v
  rw [inner_smul_left, map_smul, inner_smul_left, conj_trivial] at h0
  linarith [congrArg (c * ·) (inner_one_eq_L2_add_periodicGradInner u v)]

section HillFormAlg
variable {hα : 0 < α} {φ : ℝ → ℝ} {hφ_cont : Continuous φ} {hφ_per : Function.Periodic φ L}

/-- Symmetry of `hillForm1`. -/
theorem hillForm1_symm (u v : H1Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per u v = hillForm1 L α ω hα φ hφ_cont hφ_per v u := by
  rw [hillForm1_apply, hillForm1_apply, periodicGradInner_symm, inner_mulPotentialCLM_symm,
    real_inner_comm]

/-- Left additivity of `hillForm1`. -/
theorem hillForm1_add_left (u₁ u₂ v : H1Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per (u₁ + u₂) v =
      hillForm1 L α ω hα φ hφ_cont hφ_per u₁ v + hillForm1 L α ω hα φ hφ_cont hφ_per u₂ v := by
  simp only [hillForm1_apply, periodicGradInner_add_left, map_add, inner_add_left]; ring

/-- Left homogeneity of `hillForm1`. -/
theorem hillForm1_smul_left (c : ℝ) (u v : H1Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per (c • u) v =
      c * hillForm1 L α ω hα φ hφ_cont hφ_per u v := by
  simp only [hillForm1_apply, periodicGradInner_smul_left, map_smul, inner_smul_left,
    conj_trivial]; ring

/-- Right additivity of `hillForm1`. -/
theorem hillForm1_add_right (u v₁ v₂ : H1Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per u (v₁ + v₂) =
      hillForm1 L α ω hα φ hφ_cont hφ_per u v₁ + hillForm1 L α ω hα φ hφ_cont hφ_per u v₂ := by
  rw [hillForm1_symm, hillForm1_add_left, hillForm1_symm v₁ u, hillForm1_symm v₂ u]

/-- Right homogeneity of `hillForm1`. -/
theorem hillForm1_smul_right (c : ℝ) (u v : H1Per L) :
    hillForm1 L α ω hα φ hφ_cont hφ_per u (c • v) =
      c * hillForm1 L α ω hα φ hφ_cont hφ_per u v := by
  rw [hillForm1_symm, hillForm1_smul_left, hillForm1_symm v u]
end HillFormAlg

/-- Pointwise vanishing of `eval1D` implies `u = 0` in `H1Per L`. -/
theorem eq_zero_of_eval1D_eq_zero {u : H1Per L}
    (h0 : ∀ x : ℝ, eval1D u x = 0) : u = 0 := by
  refine PeriodicSobolev.ext ?_; rw [val_zero]; apply Lp.ext
  filter_upwards [evalTorus_ae_eq u, Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L)] with z hz h0z
  obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
  rw [hz, ← eval1D_eq_evalTorus, h0 x, h0z, Pi.zero_apply]

/-- Pointwise vanishing of `eval1D` implies `u = 0` in `H2Per L`. -/
theorem eq_zero_H2_of_eval1D_eq_zero {u : H2Per L}
    (h0 : ∀ x : ℝ, eval1D (toLower (by omega) u) x = 0) : u = 0 :=
  PeriodicSobolev.ext <| by
    simpa only [val_toLower, val_zero] using
      congrArg PeriodicSobolev.val (eq_zero_of_eval1D_eq_zero h0)

/-- Nonzero pointwise value implies `ofContDiffPeriodicH2 f ≠ 0`. -/
theorem ofContDiffPeriodicH2_ne_zero_of_ne {f : ℝ → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) {x₀ : ℝ} (hne : f x₀ ≠ 0) :
    ofContDiffPeriodicH2 f hf_c2 hf_per ≠ 0 := fun h0 ↦ hne <| by
  simpa [h0, map_zero, eval1D_zero] using
    (congrFun (eval1D_ofContDiffPeriodicH2 f hf_c2 hf_per) x₀).symm

/-- Every `H2Per L` eigenfunction matching a Hilbert basis element via an isometry is nonzero. -/
theorem eigvec_ne_zero_of_basis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →ₗᵢ[ℝ] L2Per L) (basis : HilbertBasis ℕ ℝ H) {e : H2Per L} {n : ℕ}
    (h : toL2 e = ι (basis n)) : e ≠ 0 := fun h0 ↦ by
  rw [h0, map_zero] at h; have h1 := basis.orthonormal.1 n
  rw [show basis n = 0 from ι.injective (by rw [map_zero]; exact h.symm), norm_zero] at h1
  norm_num at h1

/-- Linear combinations of odd Sobolev functions are odd. -/
theorem isOddL2_add_smul {s : ℕ} {u v : PeriodicSobolev 1 L s}
    (a b : ℝ) (hu : IsOddL2 u.val) (hv : IsOddL2 v.val) : IsOddL2 (a • u + b • v).val := by
  rw [← mem_oddL2Submodule_iff, val_add, val_smul, val_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a ((mem_oddL2Submodule_iff _).2 hu))
    (Submodule.smul_mem _ b ((mem_oddL2Submodule_iff _).2 hv))

/-- Classical $C^2$ regularity and ODE for eigenfunctions of `hillOpGen`. -/
theorem hillOpGen_eigen_c2 {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) (lam : ℝ) (u : H2Per L)
    (heig : hillOpGen hq_cont hq_per u = lam • toL2 u) :
    ContDiff ℝ 2 (eval1D (toLower (by omega) u)) ∧
    ∀ x : ℝ, -(deriv (deriv (eval1D (toLower (by omega) u))) x) +
      q x * eval1D (toLower (by omega) u) x = lam * eval1D (toLower (by omega) u) x := by
  let ψ : H1Per L := toLower (by omega) u
  let F : ℝ → ℝ := fun x ↦ lam * eval1D ψ x - q x * eval1D ψ x
  have hFc : Continuous F :=
    (continuous_const.mul (continuous_eval1D ψ)).sub (hq_cont.mul (continuous_eval1D ψ))
  have hFp : Function.Periodic F L := fun x ↦ by
    dsimp [F]; rw [eval1D_periodic hL.out.ne' ψ x, hq_per x]
  obtain ⟨hc2, hode⟩ := contDiff_two_of_H2_laplacian_eq_cont u hFc hFp (by
    rw [hillOpGen_apply] at heig
    rw [eq_sub_of_add_eq heig]
    filter_upwards [Lp.coeFn_sub (lam • toL2 u) (mulPotentialCLM L q hq_cont hq_per (toL2 u)),
      Lp.coeFn_smul lam (toL2 u), mulPotentialCLM_coeFn hq_cont hq_per (toL2 u),
      evalTorus_ae_eq ψ] with z hsub hsm hq hψ
    obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
    simp only [ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toL2_apply,
      val_toLower] at hsub hsm hq hψ ⊢
    rw [hsub, hsm, hq, hψ, liftPeriodicToTorus_toTorus1 hL.out.ne',
      liftPeriodicToTorus_toTorus1 hL.out.ne']; dsimp [F]; rw [eval1D_eq_evalTorus])
  exact ⟨hc2, fun x ↦ by have := hode x; dsimp [F, ψ] at this; linarith⟩

/-- Almost-everywhere torus representative of `ofContDiffPeriodicH2 f`. -/
theorem ofContDiffPeriodicH2_ae_eq
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) :
    (toL2 (ofContDiffPeriodicH2 f hf_c2 hf_per) : UnitAddTorus (Fin 1) → ℝ)
      =ᵐ[periodicBoxMeasure 1 L] liftPeriodicToTorus L f hf_per := by
  filter_upwards [evalTorus_ae_eq (toLower (by omega)
    (ofContDiffPeriodicH2 f hf_c2 hf_per))] with z hz
  obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z; simp only [toL2_apply, val_toLower] at hz ⊢
  rw [hz, ← eval1D_eq_evalTorus, congrFun (eval1D_ofContDiffPeriodicH2 f hf_c2 hf_per) x,
    liftPeriodicToTorus_toTorus1 hL.out.ne']

/-- Almost-everywhere torus action of `hillOpGen` on `ofContDiffPeriodicH2 f`. -/
theorem hillOpGen_ofContDiffPeriodicH2_ae_eq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f L) :
    ((hillOpGen hq_cont hq_per (ofContDiffPeriodicH2 f hf_c2 hf_per) : L2Per L) :
        UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L (fun x ↦ -(deriv (deriv f) x) + q x * f x)
        (fun x ↦ by dsimp only; rw [hf_per.deriv.deriv x, hq_per x, hf_per x]) := by
  rw [hillOpGen_apply]
  let u2 := ofContDiffPeriodicH2 f hf_c2 hf_per
  filter_upwards [Lp.coeFn_add (-toL2 (periodicLaplacianL 1 L 0 u2))
      (mulPotentialCLM L q hq_cont hq_per (toL2 u2)),
    neg_periodicLaplacianL_ofContDiffPeriodicH2_ae_eq f hf_c2 hf_per,
    mulPotentialCLM_coeFn hq_cont hq_per (toL2 u2),
    ofContDiffPeriodicH2_ae_eq f hf_c2 hf_per] with z hadd hlap hmul hf
  obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
  rw [hadd, Pi.add_apply, hlap, hmul, hf,
    liftPeriodicToTorus_toTorus1 hL.out.ne' q hq_per x,
    liftPeriodicToTorus_toTorus1 hL.out.ne' f hf_per x]
  exact (congrArg (· + q x * f x)
      (liftPeriodicToTorus_toTorus1 hL.out.ne' (fun t ↦ -deriv (deriv f) t) _ x)).trans
    (liftPeriodicToTorus_toTorus1 hL.out.ne' (fun t ↦ -deriv (deriv f) t + q t * f t) _ x).symm

/-- Classical eigenfunction equation lifted to `hillOpGen` via `ofContDiffPeriodicH2`. -/
theorem hillOpGen_ofContDiffPeriodicH2_eq_smul {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_per : Function.Periodic q L) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f L) {μ : ℝ}
    (hode : ∀ x : ℝ, -(deriv (deriv f) x) + q x * f x = μ * f x) :
    hillOpGen hq_cont hq_per (ofContDiffPeriodicH2 f hf_c2 hf_per) =
      μ • toL2 (ofContDiffPeriodicH2 f hf_c2 hf_per) := by
  apply Lp.ext
  filter_upwards [hillOpGen_ofContDiffPeriodicH2_ae_eq hq_cont hq_per f hf_c2 hf_per,
    Lp.coeFn_smul μ (toL2 (ofContDiffPeriodicH2 f hf_c2 hf_per)),
    ofContDiffPeriodicH2_ae_eq f hf_c2 hf_per] with z hz hsm hf
  obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
  simp only [hz, hsm, Pi.smul_apply, smul_eq_mul, hf, liftPeriodicToTorus_toTorus1 hL.out.ne', hode]
end Sec1

/-- Derivative of $t \mapsto |t|^\alpha t$ for $\alpha > 0$. -/
theorem hasDerivAt_abs_rpow_mul {α : ℝ} (hα : 0 < α) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α * t) ((α + 1) * |y| ^ α) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine (((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (neg_pos.2 hy).ne')).comp y
      (hasDerivAt_neg y)).neg.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hy] with t ht
        dsimp only [Function.comp_def, Pi.neg_apply]
        rw [abs_of_neg ht, Real.rpow_add (neg_pos.2 ht), Real.rpow_one]; ring)).congr_deriv
      (by rw [add_sub_cancel_right, abs_of_neg hy]; ring)
  · rw [hasDerivAt_iff_tendsto_slope]; simp only [abs_zero, Real.zero_rpow hα.ne', mul_zero]
    rw [tendsto_congr' (show slope (fun t : ℝ ↦ |t| ^ α * t) 0 =ᶠ[𝓝[≠] (0 : ℝ)] fun t ↦ |t| ^ α
      by filter_upwards [self_mem_nhdsWithin] with t ht
         simp only [slope_def_field, sub_zero, abs_zero, mul_zero]
         exact mul_div_cancel_right₀ _ ht)]
    simpa [abs_zero, Real.zero_rpow hα.ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · refine ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hy.ne')).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [abs_of_pos ht, Real.rpow_add ht, Real.rpow_one])).congr_deriv
      (by rw [add_sub_cancel_right, abs_of_pos hy])

/-- Any $C^2$ $L$-periodic wave solution `φ` of $-\varphi'' + \omega \varphi - |\varphi|^\alpha
\varphi = 0$ with $\alpha > 0$ has $C^2$ derivative `φ'` satisfying the linearized equation
$-(\varphi')'' + (\omega - (\alpha + 1)|\varphi|^\alpha)\varphi' = 0$. -/
theorem contDiff_two_deriv_of_waveSol {L α ω : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ) :
    ContDiff ℝ 2 (deriv φ) ∧
      ∀ x : ℝ, -(deriv (deriv (deriv φ)) x) + potential1 α ω φ x * deriv φ x = 0 := by
  obtain ⟨hφ_c2, _, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hφ_d := hφ_c2.differentiable (by norm_num)
  have hφ'_c1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.1 hφ_c2).2.2
  have hd2 (x : ℝ) : HasDerivAt (deriv (deriv φ))
      (ω * deriv φ x - (α + 1) * |φ x| ^ α * deriv φ x) x := by
    rw [show deriv (deriv φ) = fun x ↦ ω * φ x - |φ x| ^ α * φ x from
      funext fun x ↦ by linarith [hφ_ode x]]
    exact ((hφ_d x).hasDerivAt.const_mul ω).fun_sub
      ((hasDerivAt_abs_rpow_mul hα (φ x)).comp x (hφ_d x).hasDerivAt)
  refine ⟨(contDiff_succ_iff_deriv (n := (1 : ℕ∞))).2 ⟨hφ'_c1.differentiable one_ne_zero, by simp,
    contDiff_one_iff_deriv.2 ⟨fun x ↦ (hd2 x).differentiableAt, by
      rw [show deriv (deriv (deriv φ)) = fun x ↦ ω * deriv φ x - (α + 1) * |φ x| ^ α * deriv φ x
        from funext fun x ↦ (hd2 x).deriv]
      exact (continuous_const.mul hφ'_c1.continuous).sub ((continuous_const.mul
        (hφ_c2.continuous.abs.rpow_const fun _ ↦ Or.inr hα.le)).mul hφ'_c1.continuous)⟩⟩,
    fun x ↦ by rw [(hd2 x).deriv, potential1_apply]; ring⟩

/-- Spectral Parseval expansion of `⟪hillOpGen w, toL2 w⟫` in an orthonormal eigenbasis. -/
theorem inner_hillOpGen_eq_tsum_eigval {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →ₗᵢ[ℝ] L2Per L) (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L)
    (hbasis : ∀ n, toL2 (eigvec n) = ι (basis n))
    (heig : ∀ n, hillOpGen hq_cont hq_per (eigvec n) = eigval n • toL2 (eigvec n))
    (w : H2Per L) (wH LwH : H) (hwH : toL2 w = ι wH) (hLwH : hillOpGen hq_cont hq_per w = ι LwH) :
    ⟪hillOpGen hq_cont hq_per w, toL2 w⟫_ℝ = ∑' n : ℕ, eigval n * ⟪basis n, wH⟫_ℝ ^ 2 := by
  simp_rw [hillOpGen_apply] at heig
  rw [hillOpGen_apply] at hLwH ⊢
  rw [hLwH, hwH, ι.inner_map_map, ← (basis.hasSum_inner_mul_inner LwH wH).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcoord : ⟪LwH, basis n⟫_ℝ = eigval n * ⟪basis n, wH⟫_ℝ := by
    rw [← ι.inner_map_map LwH (basis n), ← ι.inner_map_map (basis n) wH, ← hbasis n, ← hLwH,
      ← hwH, inner_hillOpGen_symm hq_cont hq_per w (eigvec n), heig n, inner_smul_right,
      real_inner_comm]
  rw [hcoord]; ring

/-- Two-dimensional negative-inertia comparison against a codimension-1 subspace. -/
theorem neg_inertia_le_one_of_pair {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    {e₀ e₁ : H2Per L} {μ₀ μ₁ : ℝ} (h00 : ⟪toL2 e₀, toL2 e₀⟫_ℝ = 1)
    (h11 : ⟪toL2 e₁, toL2 e₁⟫_ℝ = 1) (h01 : ⟪toL2 e₀, toL2 e₁⟫_ℝ = 0)
    (he₀ : hillOpGen hq_cont hq_per e₀ = μ₀ • toL2 e₀)
    (he₁ : hillOpGen hq_cont hq_per e₁ = μ₁ • toL2 e₁) (hμ₀ : μ₀ < 0) (ℓ : H2Per L →ₗ[ℝ] ℝ)
    (hcodim : ∀ a b : ℝ, ℓ (a • e₀ + b • e₁) = 0 →
      0 ≤ ⟪hillOpGen hq_cont hq_per (a • e₀ + b • e₁), toL2 (a • e₀ + b • e₁)⟫_ℝ) : 0 ≤ μ₁ := by
  by_contra hlt; push Not at hlt
  have h10 : ⟪toL2 e₁, toL2 e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  by_cases h0 : ℓ e₀ = 0
  · have hnn := hcodim 1 0 (by simp [h0])
    simp only [one_smul, zero_smul, add_zero, he₀, inner_smul_left, conj_trivial, h00,
      mul_one] at hnn; linarith
  · let a := ℓ e₁; let b := -ℓ e₀; let v := a • e₀ + b • e₁
    have hnn := hcodim a b (by simp only [map_add, map_smul, smul_eq_mul, a, b]; ring)
    let T : H2Per L →L[ℝ] L2Per L := -toL2.comp (periodicLaplacianL 1 L 0) +
      (mulPotentialCLM L q hq_cont hq_per).comp toL2
    have he₀' := he₀; have he₁' := he₁
    rw [hillOpGen_apply] at he₀' he₁'
    have hTv : T v = (a * μ₀) • toL2 e₀ + (b * μ₁) • toL2 e₁ := by
      simp only [v, map_add, map_smul, T, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
        he₀', he₁', smul_smul]
    rw [hillOpGen_apply] at hnn
    change 0 ≤ ⟪T v, toL2 v⟫_ℝ at hnn; rw [hTv] at hnn
    have hval : ⟪(a * μ₀) • toL2 e₀ + (b * μ₁) • toL2 e₁, toL2 v⟫_ℝ =
        a ^ 2 * μ₀ + b ^ 2 * μ₁ := by
      simp only [v, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial, h00, h11, h01, h10]; ring
    nlinarith [sq_nonneg a, sq_pos_of_ne_zero (neg_ne_zero.2 h0)]

/-- Codimension-1 negative inertia bound: given an orthonormal Hilbert eigenbasis `(basis, eigval,
eigvec)` for a periodic Hill operator $-\partial_x^2 + q$ on an invariant closed subspace `H`
with `Monotone eigval`, if the quadratic form is negative on some element of `H` and nonnegative
on the kernel of a linear functional `ℓ`, then `eigval 0 < 0` and `0 ≤ eigval n` for all `n ≥ 1`.
-/
theorem hill_neg_inertia_eq_one_of_codim_one {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →ₗᵢ[ℝ] L2Per L) (basis : HilbertBasis ℕ ℝ H)
    (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L) (hmono : Monotone eigval)
    (hbasis : ∀ n, toL2 (eigvec n) = ι (basis n))
    (heig : ∀ n, -toL2 (periodicLaplacianL 1 L 0 (eigvec n)) +
      mulPotentialCLM L q hq_cont hq_per (toL2 (eigvec n)) = eigval n • toL2 (eigvec n))
    (hneg : ∃ (w : H2Per L) (wH LwH : H), toL2 w = ι wH ∧
      -toL2 (periodicLaplacianL 1 L 0 w) +
        mulPotentialCLM L q hq_cont hq_per (toL2 w) = ι LwH ∧
      ⟪-toL2 (periodicLaplacianL 1 L 0 w) +
        mulPotentialCLM L q hq_cont hq_per (toL2 w), toL2 w⟫_ℝ < 0)
    (ℓ : H2Per L →ₗ[ℝ] ℝ)
    (hcodim : ∀ v : H2Per L, (∃ vH : H, toL2 v = ι vH) → ℓ v = 0 →
      0 ≤ ⟪-toL2 (periodicLaplacianL 1 L 0 v) +
        mulPotentialCLM L q hq_cont hq_per (toL2 v), toL2 v⟫_ℝ) :
    eigval 0 < 0 ∧ ∀ n ≥ 1, 0 ≤ eigval n := by
  have heig0_neg : eigval 0 < 0 := by
    by_contra hge; push Not at hge; obtain ⟨w, wH, LwH, hwH, hLwH, hw_neg⟩ := hneg
    have hinner := inner_hillOpGen_eq_tsum_eigval hq_cont hq_per ι basis eigval eigvec hbasis heig
      w wH LwH hwH hLwH
    rw [hillOpGen_apply] at hinner
    rw [hinner] at hw_neg
    have hnn : 0 ≤ ∑' n : ℕ, eigval n * ⟪basis n, wH⟫_ℝ ^ 2 :=
      tsum_nonneg fun n ↦ mul_nonneg (hge.trans (hmono (Nat.zero_le n))) (sq_nonneg _)
    linarith
  have h1_nn : 0 ≤ eigval 1 := neg_inertia_le_one_of_pair hq_cont hq_per
    (by rw [hbasis 0, ι.inner_map_map, real_inner_self_eq_norm_sq, basis.orthonormal.1 0, one_pow])
    (by rw [hbasis 1, ι.inner_map_map, real_inner_self_eq_norm_sq, basis.orthonormal.1 1, one_pow])
    (by rw [hbasis 0, hbasis 1, ι.inner_map_map]; exact basis.orthonormal.2 Nat.zero_ne_one)
    (heig 0) (heig 1) heig0_neg ℓ fun a b hℓ ↦
      hcodim _ ⟨a • basis 0 + b • basis 1, by simp only [map_add, map_smul, hbasis]⟩ hℓ
  exact ⟨heig0_neg, fun n hn ↦ h1_nn.trans (hmono hn)⟩

/-- Any nonzero kernel element of `hillOpGen` produces an index `n` with `eigval n = 0`. -/
theorem exists_eigval_eq_zero_of_ker {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →ₗᵢ[ℝ] L2Per L) (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L)
    (hbasis : ∀ n, toL2 (eigvec n) = ι (basis n))
    (heig : ∀ n, hillOpGen hq_cont hq_per (eigvec n) = eigval n • toL2 (eigvec n))
    {w : H2Per L} (hw_ne : w ≠ 0) {wH : H} (hwH : toL2 w = ι wH)
    (hw_ker : hillOpGen hq_cont hq_per w = 0) : ∃ n : ℕ, eigval n = 0 := by
  by_contra hne; push Not at hne
  have hcoord (n : ℕ) : ⟪basis n, wH⟫_ℝ = 0 := (mul_eq_zero.1 <| by
    calc eigval n * ⟪basis n, wH⟫_ℝ = ⟪eigval n • toL2 (eigvec n), toL2 w⟫_ℝ := by
            rw [inner_smul_left, conj_trivial, hbasis n, hwH, ι.inner_map_map]
      _ = ⟪hillOpGen hq_cont hq_per (eigvec n), toL2 w⟫_ℝ := by rw [heig n]
      _ = ⟪toL2 (eigvec n), hillOpGen hq_cont hq_per w⟫_ℝ := inner_hillOpGen_symm _ _ _ _
      _ = 0 := by rw [hw_ker, inner_zero_right]).resolve_left (hne n)
  have hsum := basis.hasSum_inner_mul_inner wH wH; rw [real_inner_self_eq_norm_sq] at hsum
  have h0 : (∑' n : ℕ, ⟪wH, basis n⟫_ℝ * ⟪basis n, wH⟫_ℝ) = 0 := by simp [hcoord]
  have hwH0 : wH = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith [hsum.tsum_eq]))
  exact hw_ne (PeriodicSobolev.ext (by simpa [toL2_apply, hwH0] using hwH))

/-- Simplicity of `eigval k = 0` forces `0 < eigval n` for all `n ≥ k + 1`. -/
theorem eigval_pos_of_simple_ker {L : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →ₗᵢ[ℝ] L2Per L) (basis : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (eigvec : ℕ → H2Per L)
    (hmono : Monotone eigval) (hbasis : ∀ n, toL2 (eigvec n) = ι (basis n))
    (heig : ∀ n, hillOpGen hq_cont hq_per (eigvec n) = eigval n • toL2 (eigvec n))
    {k : ℕ} (hk0 : eigval k = 0) {φ : H2Per L}
    (hker : ∀ n, hillOpGen hq_cont hq_per (eigvec n) = 0 → ∃ c : ℝ, eigvec n = c • φ) :
    ∀ n ≥ k + 1, 0 < eigval n := fun n hn ↦ by
  refine lt_of_le_of_ne (hk0 ▸ hmono (by omega)) fun h0 ↦ ?_
  obtain ⟨c₁, hc₁⟩ := hker k (by rw [heig k, hk0, zero_smul])
  obtain ⟨c₂, hc₂⟩ := hker n (by rw [heig n, ← h0, zero_smul])
  have hon (j : ℕ) : ⟪toL2 (eigvec j), toL2 (eigvec j)⟫_ℝ = 1 := by
    rw [hbasis j, ι.inner_map_map, real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow]
  have h11 := hon k; have h22 := hon n
  have h12 : ⟪toL2 (eigvec k), toL2 (eigvec n)⟫_ℝ = 0 := by
    rw [hbasis k, hbasis n, ι.inner_map_map]; exact basis.orthonormal.2 (by omega)
  rw [hc₁] at h11 h12; rw [hc₂] at h22 h12
  simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at h11 h22 h12
  rcases mul_eq_zero.1 (by linarith : (c₁ * c₂) * ⟪toL2 φ, toL2 φ⟫_ℝ = 0) with hc | hφ
  · rcases mul_eq_zero.1 hc with rfl | rfl <;> simp at h11 h22
  · rw [hφ] at h11; norm_num at h11

private theorem toLower_eq_ofContDiffPeriodicH1 {L : ℝ} [hL : Fact (0 < L)] {u : H2Per L}
    (hc1 : ContDiff ℝ 1 (eval1D (toLower (by omega) u))) :
    toLower (by omega : 1 ≤ 2) u = ofContDiffPeriodicH1 _ hc1 (eval1D_periodic hL.out.ne' _) :=
  sub_eq_zero.1 <| eq_zero_of_eval1D_eq_zero fun x ↦ by
    rw [eval1D_sub, eval1D_ofContDiffPeriodicH1, sub_self]

/-- Pointwise evenness of `eval1D (toLower u)` implies `IsEvenL2 u.val`. -/
theorem isEvenL2_of_eval1D_even {L : ℝ} [hL : Fact (0 < L)] {u : H2Per L}
    (hc1 : ContDiff ℝ 1 (eval1D (toLower (by omega) u)))
    (heven : ∀ x, eval1D (toLower (by omega) u) (-x) = eval1D (toLower (by omega) u) x) :
    IsEvenL2 u.val := by
  rw [← val_toLower (by omega : 1 ≤ 2) u, toLower_eq_ofContDiffPeriodicH1 hc1]
  exact isEvenL2_of_even_contDiff hc1 (eval1D_periodic hL.out.ne' _) heven

/-- Pointwise oddness of `eval1D (toLower u)` implies `IsOddL2 u.val`. -/
theorem isOddL2_of_eval1D_odd {L : ℝ} [hL : Fact (0 < L)] {u : H2Per L}
    (hc1 : ContDiff ℝ 1 (eval1D (toLower (by omega) u)))
    (hodd : ∀ x, eval1D (toLower (by omega) u) (-x) = -eval1D (toLower (by omega) u) x) :
    IsOddL2 u.val := by
  rw [← val_toLower (by omega : 1 ≤ 2) u, toLower_eq_ofContDiffPeriodicH1 hc1]
  exact isOddL2_of_odd_contDiff hc1 (eval1D_periodic hL.out.ne' _) hodd

/-- Pointwise oddness of a $C^2$ periodic function lifts to `IsOddL2 (ofContDiffPeriodicH2 f).val`.
-/
theorem isOddL2_ofContDiffPeriodicH2 {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) (hodd : ∀ x, f (-x) = -f x) :
    IsOddL2 (ofContDiffPeriodicH2 f hf_c2 hf_per).val :=
  isOddL2_of_eval1D_odd (by rw [eval1D_ofContDiffPeriodicH2]; exact hf_c2.of_le (by norm_num))
    (by rw [eval1D_ofContDiffPeriodicH2]; exact hodd)

/-- Reflection combination `(f x + s * f (c - x)) / 2` preserves $C^2$, $L$-periodicity, and the
linearized Hill ODE when $q(c - x) = q(x)$. -/
theorem reflected_comb_ode {L c μ : ℝ} {q f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hf_per : Function.Periodic f L) (hq_sym : ∀ x, q (c - x) = q x)
    (hode : ∀ x, -(deriv (deriv f) x) + q x * f x = μ * f x) (s : ℝ) :
    let g : ℝ → ℝ := fun x ↦ (f x + s * f (c - x)) / 2
    ContDiff ℝ 2 g ∧ Function.Periodic g L ∧ ∀ x, -(deriv (deriv g) x) + q x * g x = μ * g x := by
  let g : ℝ → ℝ := fun x ↦ (f x + s * f (c - x)) / 2
  have hfc_c2 : ContDiff ℝ 2 fun t ↦ f (c - t) := hf_c2.comp (contDiff_const.sub contDiff_id)
  have hd_sub (t : ℝ) : HasDerivAt (fun r ↦ c - r) (-1) t := by
    simpa using (hasDerivAt_const t c).fun_sub (hasDerivAt_id t)
  refine ⟨(hf_c2.add (contDiff_const.mul hfc_c2)).div_const 2, fun x ↦ by
    have hp := hf_per (c - x - L); rw [show c - x - L + L = c - x by ring] at hp
    dsimp [g]; rw [hf_per x, show c - (x + L) = c - x - L by ring, hp], fun x ↦ ?_⟩
  have hdfc : deriv (fun t ↦ f (c - t)) = fun t ↦ -deriv f (c - t) := funext fun t ↦ by
    simpa [Function.comp_def] using
      ((hf_c2.differentiable (by norm_num) (c - t)).hasDerivAt.comp t (hd_sub t)).deriv
  have hd2_fc : deriv (deriv fun t ↦ f (c - t)) x = deriv (deriv f) (c - x) := by
    rw [hdfc]; simpa [Function.comp_def] using
      ((((contDiff_succ_iff_deriv.1 hf_c2).2.2.differentiable one_ne_zero (c - x)).hasDerivAt.comp
        x (hd_sub x)).neg).deriv
  have hd1 : deriv g = fun t ↦ (deriv f t + s * deriv (fun r ↦ f (c - r)) t) / 2 := funext fun t ↦
    (((hf_c2.differentiable (by norm_num) t).hasDerivAt.fun_add
      ((hfc_c2.differentiable (by norm_num) t).hasDerivAt.const_mul s)).div_const 2).deriv
  have hd2 : deriv (deriv g) x = (deriv (deriv f) x + s * deriv (deriv f) (c - x)) / 2 := by
    have h1 := ((contDiff_succ_iff_deriv.1 hf_c2).2.2.differentiable one_ne_zero x).hasDerivAt
    have h2 := ((contDiff_succ_iff_deriv.1 hfc_c2).2.2.differentiable one_ne_zero x).hasDerivAt
    rw [hd1, ((h1.fun_add (h2.const_mul s)).div_const 2).deriv, hd2_fc]
  have h2 : -(deriv (deriv f) (c - x)) + q x * f (c - x) = μ * f (c - x) := by
    simpa [hq_sym x] using hode (c - x)
  rw [hd2]; dsimp [g]; linear_combination (hode x + s * h2) / 2

/-- Strict negativity of `⟪hillOp1 φ, φ⟫` for any nontrivial periodic wave solution `φ`. -/
theorem inner_hillOp1_waveSol_neg {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_pos : ∃ x ∈ Icc (0 : ℝ) L, φ x ≠ 0) :
    ⟪hillOp1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1
        (ofContDiffPeriodicH2 φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
          ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1),
      toL2 (ofContDiffPeriodicH2 φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1)⟫_ℝ < 0 := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
  have hper_c : Function.Periodic (fun x ↦ -(deriv (deriv φ) x) + potential1 α ω φ x * φ x) L :=
    fun x ↦ by dsimp only; rw [hφ_per.deriv.deriv x, periodic_potential1 hφ_per x, hφ_per x]
  have hinner : ⟪hillOp1 L α ω hα φ hφ_c2.continuous hφ_per φH2, toL2 φH2⟫_ℝ =
      -α * ∫ x in (0 : ℝ)..L, |φ x| ^ α * (φ x) ^ 2 := by
    rw [hillOp1_apply, L2.inner_def,
      integral_congr_ae (g := fun z ↦ liftPeriodicToTorus L _ hper_c z *
          liftPeriodicToTorus L φ hφ_per z) (by
        filter_upwards [hillOpGen_ofContDiffPeriodicH2_ae_eq
            (continuous_potential1 (ω := ω) hα hφ_c2.continuous)
            (periodic_potential1 (α := α) (ω := ω) hφ_per) φ hφ_c2 hφ_per,
          ofContDiffPeriodicH2_ae_eq φ hφ_c2 hφ_per] with z h1 h2
        rw [hillOpGen_apply] at h1
        rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]; ring),
      integral_periodicBoxMeasure_eq_intervalIntegral hL.out, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [liftPeriodicToTorus_toTorus1 hL.out.ne' _ hper_c x,
      liftPeriodicToTorus_toTorus1 hL.out.ne' φ hφ_per x, potential1_apply]
    linear_combination φ x * hφ_ode x
  obtain ⟨c, hc, hφc⟩ := hφ_pos
  have hint_pos : 0 < ∫ x in (0 : ℝ)..L, |φ x| ^ α * (φ x) ^ 2 :=
    intervalIntegral.integral_pos hL.out ((hφ_c2.continuous.abs.rpow_const fun _ ↦ Or.inr hα.le).mul
      (hφ_c2.continuous.pow 2)).continuousOn
      (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
      ⟨c, hc, mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hφc) α) (sq_pos_of_ne_zero hφc)⟩
  rw [hinner]; nlinarith

/-- Linear constraint functional $v \mapsto \int_0^L |\varphi(x)|^\alpha \varphi(x) v(x)\,dx$ on
`H1Per L`. -/
def weightFunctional1 {L α : ℝ} [Fact (0 < L)] (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) : H1Per L →ₗ[ℝ] ℝ where
  toFun v := ∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D v x
  map_add' u v := by
    have hi (w : H1Per L) : IntervalIntegrable (fun x ↦ |φ x| ^ α * φ x * eval1D w x) volume 0 L :=
      (((hφ_cont.abs.rpow_const fun _ ↦ Or.inr hα.le).mul hφ_cont).mul
        (continuous_eval1D w)).intervalIntegrable 0 L
    simp only [eval1D_add, mul_add]; exact intervalIntegral.integral_add (hi _) (hi _)
  map_smul' c v := by
    simp only [eval1D_smul, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Action of `weightFunctional1` on `H1Per L`. -/
@[simp]
theorem weightFunctional1_apply {L α : ℝ} [Fact (0 < L)] (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (v : H1Per L) :
    weightFunctional1 hα hφ_cont v = ∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D v x := by
  rfl

/-- Lifting an eigenvector `(u, 0)` of `hillOp1` to an eigenvector of `diagOpL`. -/
theorem diagOpL_fst_eig {L α ω : ℝ} [Fact (0 < L)] (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) {u : H2Per L} {μ : ℝ}
    (hu : hillOp1 L α ω hα φ hφ_cont hφ_per u = μ • toL2 u) :
    diagOpL L α ω hα φ hφ_cont hφ_per (WithLp.toLp 2 (u, 0)) =
      μ • prodH2ToL2 L (WithLp.toLp 2 (u, 0)) := by
  apply WithLp.ofLp_injective 2; ext : 1
  · change WithLp.fst _ = μ • WithLp.fst (prodH2ToL2 L _)
    rw [diagOpL_fst, prodH2ToL2_fst]; exact hu
  · change WithLp.snd _ = μ • WithLp.snd (prodH2ToL2 L _)
    rw [diagOpL_snd, prodH2ToL2_snd, hillOp2_apply]
    change -toL2 (periodicLaplacianL 1 L 0 0) + mulPotentialCLM L (potential2 α ω φ)
      (continuous_potential2 hα hφ_cont) (periodic_potential2 hφ_per) (toL2 0) = μ • toL2 0; simp

/-- Kernel characterization of `diagOpL` on a subspace `P` where `hillOp1` has trivial kernel and
`hillOp2` has 1-dimensional kernel spanned by `φH2`. -/
theorem diagOpL_ker_of_trivial_fst {L α ω : ℝ} [Fact (0 < L)] (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L) {P : H2Per L → Prop} {φH2 : H2Per L}
    (hP_smul : ∀ c : ℝ, P (c • φH2))
    (hker1 : ∀ u : H2Per L, P u → hillOp1 L α ω hα φ hφ_cont hφ_per u = 0 → u = 0)
    (hker2 : ∀ u : H2Per L, P u →
      (hillOp2 L α ω hα φ hφ_cont hφ_per u = 0 ↔ ∃ c : ℝ, u = c • φH2))
    {uv : ProdH2Per L} (hfst : P (WithLp.fst uv)) (hsnd : P (WithLp.snd uv)) :
    diagOpL L α ω hα φ hφ_cont hφ_per uv = 0 ↔
      ∃ c : ℝ, uv = c • WithLp.toLp 2 ((0 : H2Per L), φH2) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hu : WithLp.fst uv = 0 := hker1 _ hfst (by
      have := congrArg WithLp.fst h0; rwa [diagOpL_fst] at this)
    obtain ⟨c, hc⟩ := (hker2 _ hsnd).1 (by
      have := congrArg WithLp.snd h0; rwa [diagOpL_snd] at this)
    refine ⟨c, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · change WithLp.fst uv = c • 0; rw [smul_zero, hu]
    · change WithLp.snd uv = c • φH2; exact hc
  · rintro ⟨c, rfl⟩; apply WithLp.ofLp_injective 2; ext : 1
    · change WithLp.fst _ = 0; rw [diagOpL_fst]
      change hillOp1 L α ω hα φ hφ_cont hφ_per (c • 0) = 0; rw [smul_zero, hillOp1_apply]; simp
    · change WithLp.snd _ = 0; rw [diagOpL_snd]
      change hillOp2 L α ω hα φ hφ_cont hφ_per (c • φH2) = 0; exact (hker2 _ (hP_smul c)).2 ⟨c, rfl⟩

private theorem periodicGradInner_toLower_self {L : ℝ} [Fact (0 < L)] (u : H2Per L) :
    periodicGradInner 1 L (toLower (by omega) u) (toLower (by omega) u) =
      ⟪-toL2 (periodicLaplacianL 1 L 0 u), toL2 u⟫_ℝ := by
  have h := inner_neg_periodicLaplacianL_eq_periodicGradInner (d := 1) (L := L)
    u (toLower (by omega) u)
  rw [toL2_toLower] at h
  exact h.symm

/-- Nonnegativity of `hillForm2` on all of `H1Per L` when `hillOp2` is nonnegative on `H2Per L`
(by density of Fourier truncations in `H1Per L`). -/
theorem hillForm2_nonneg_of_op_nonneg {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (hOp_nn : ∀ u : H2Per L,
      0 ≤ ⟪hillOp2 L α ω hα φ hφ_cont hφ_per u, toL2 u⟫_ℝ) :
    ∀ u : H1Per L, 0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u := by
  let Q₂ := mulPotentialCLM L (potential2 α ω φ)
    (continuous_potential2 (ω := ω) hα hφ_cont) (periodic_potential2 (ω := ω) hφ_per)
  have hH2_nn (u : H2Per L) :
      0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per (toLower (by omega) u) (toLower (by omega) u) := by
    rw [hillForm2_apply, toL2_toLower, periodicGradInner_toLower_self, ← inner_add_left]
    simpa only [hillOp2_apply] using hOp_nn u
  let B₀ : H1Per L →ₗ[ℝ] H1Per L →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ hillForm2 L α ω hα φ hφ_cont hφ_per u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [hillForm2_apply, periodicGradInner_symm u (v₁ + v₂),
              periodicGradInner_add_left, periodicGradInner_symm u v₁,
              periodicGradInner_symm u v₂, map_add, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp only [hillForm2_apply, periodicGradInner_symm u (c • v),
              periodicGradInner_smul_left, periodicGradInner_symm u v, map_smul, inner_smul_right,
              RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          hillForm2_apply, periodicGradInner_add_left, map_add, inner_add_left]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          hillForm2_apply, periodicGradInner_smul_left, map_smul, inner_smul_left, conj_trivial,
          RingHom.id_apply, smul_eq_mul]; ring }
  let B : H1Per L →L[ℝ] H1Per L →L[ℝ] ℝ :=
    B₀.mkContinuous₂ (2 + ‖Q₂‖) fun u v ↦ by
      change |hillForm2 L α ω hα φ hφ_cont hφ_per u v| ≤ (2 + ‖Q₂‖) * ‖u‖ * ‖v‖
      rw [hillForm2_apply]
      have h1 : |periodicGradInner 1 L u v| ≤ 2 * ‖u‖ * ‖v‖ := by
        have h0 := inner_one_eq_L2_add_periodicGradInner u v
        have ha : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        have hb : |⟪toL2 u, toL2 v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul (PeriodicSobolev.norm_toL2_le u)
            (PeriodicSobolev.norm_toL2_le v) (norm_nonneg _) (norm_nonneg _))
        rw [abs_le] at ha hb ⊢
        constructor <;> linarith
      have h2 : |⟪Q₂ (toL2 u), toL2 v⟫_ℝ| ≤ ‖Q₂‖ * ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_right (Q₂.le_opNorm _) (norm_nonneg _)).trans <|
            mul_le_mul (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_toL2_le u)
              (norm_nonneg _)) (PeriodicSobolev.norm_toL2_le v) (norm_nonneg _) (by positivity)
      calc |periodicGradInner 1 L u v + ⟪Q₂ (toL2 u), toL2 v⟫_ℝ|
          ≤ |periodicGradInner 1 L u v| + |⟪Q₂ (toL2 u), toL2 v⟫_ℝ| := abs_add_le _ _
        _ ≤ 2 * ‖u‖ * ‖v‖ + ‖Q₂‖ * ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = (2 + ‖Q₂‖) * ‖u‖ * ‖v‖ := by ring
  have hB_cont : Continuous fun u : H1Per L ↦ B u u :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  intro u
  let w2 : Finset (Fin 1 → ℤ) → H2Per L := fun S ↦
    ⟨(PeriodicSobolev.freqTrunc S u).val, by
      rw [memPeriodicSobolev_iff]
      refine summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun k hk ↦ ?_
      rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]
      simp only [ite_eq_right hk]; ring⟩
  have htend : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦ toLower (by omega) (w2 S)) atTop (𝓝 u) :=
    (PeriodicSobolev.tendsto_freqTrunc u).congr fun S ↦
      PeriodicSobolev.ext (by rw [val_toLower])
  have hB_tend : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
      B (toLower (by omega) (w2 S)) (toLower (by omega) (w2 S))) atTop (𝓝 (B u u)) :=
    (hB_cont.tendsto u).comp htend
  have hB_nn : ∀ S : Finset (Fin 1 → ℤ),
      0 ≤ B (toLower (by omega) (w2 S)) (toLower (by omega) (w2 S)) :=
    fun S ↦ hH2_nn (w2 S)
  exact ge_of_tendsto hB_tend (Filter.Eventually.of_forall hB_nn)

private theorem freqTrunc_mem_odd {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin 1 → ℤ)) {u : H1Per L} (hu_odd : IsOddL2 u.val) :
    IsOddL2 (PeriodicSobolev.freqTrunc S u).val := by
  rw [isOddL2_def]
  intro k
  rw [PeriodicSobolev.torusCosCoeff_freqTrunc]
  split_ifs
  · exact (isOddL2_def u.val).1 hu_odd k
  · rfl

/-- Nonnegativity of `hillForm2` on odd functions `u ∈ H1Per L` when `hillOp2` is nonnegative on
odd functions in `H2Per L`. -/
theorem hillForm2_odd_nonneg_of_op_nonneg {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (hOp_nn : ∀ u : H2Per L, IsOddL2 u.val →
      0 ≤ ⟪hillOp2 L α ω hα φ hφ_cont hφ_per u, toL2 u⟫_ℝ) :
    ∀ u : H1Per L, IsOddL2 u.val → 0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u := by
  let Q₂ := mulPotentialCLM L (potential2 α ω φ)
    (continuous_potential2 (ω := ω) hα hφ_cont) (periodic_potential2 (ω := ω) hφ_per)
  have hH2_nn (u : H2Per L) (hu_odd : IsOddL2 u.val) :
      0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per (toLower (by omega) u) (toLower (by omega) u) := by
    rw [hillForm2_apply, toL2_toLower, periodicGradInner_toLower_self, ← inner_add_left]
    simpa only [hillOp2_apply] using hOp_nn u hu_odd
  let B₀ : H1Per L →ₗ[ℝ] H1Per L →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ hillForm2 L α ω hα φ hφ_cont hφ_per u v
          map_add' := fun v₁ v₂ ↦ by
            simp only [hillForm2_apply, periodicGradInner_symm u (v₁ + v₂),
              periodicGradInner_add_left, periodicGradInner_symm u v₁,
              periodicGradInner_symm u v₂, map_add, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp only [hillForm2_apply, periodicGradInner_symm u (c • v),
              periodicGradInner_smul_left, periodicGradInner_symm u v, map_smul, inner_smul_right,
              RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          hillForm2_apply, periodicGradInner_add_left, map_add, inner_add_left]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          hillForm2_apply, periodicGradInner_smul_left, map_smul, inner_smul_left, conj_trivial,
          RingHom.id_apply, smul_eq_mul]; ring }
  let B : H1Per L →L[ℝ] H1Per L →L[ℝ] ℝ :=
    B₀.mkContinuous₂ (2 + ‖Q₂‖) fun u v ↦ by
      change |hillForm2 L α ω hα φ hφ_cont hφ_per u v| ≤ (2 + ‖Q₂‖) * ‖u‖ * ‖v‖
      rw [hillForm2_apply]
      have h1 : |periodicGradInner 1 L u v| ≤ 2 * ‖u‖ * ‖v‖ := by
        have h0 := inner_one_eq_L2_add_periodicGradInner u v
        have ha : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        have hb : |⟪toL2 u, toL2 v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul (PeriodicSobolev.norm_toL2_le u)
            (PeriodicSobolev.norm_toL2_le v) (norm_nonneg _) (norm_nonneg _))
        rw [abs_le] at ha hb ⊢
        constructor <;> linarith
      have h2 : |⟪Q₂ (toL2 u), toL2 v⟫_ℝ| ≤ ‖Q₂‖ * ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_right (Q₂.le_opNorm _) (norm_nonneg _)).trans <|
            mul_le_mul (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_toL2_le u)
              (norm_nonneg _)) (PeriodicSobolev.norm_toL2_le v) (norm_nonneg _) (by positivity)
      calc |periodicGradInner 1 L u v + ⟪Q₂ (toL2 u), toL2 v⟫_ℝ|
          ≤ |periodicGradInner 1 L u v| + |⟪Q₂ (toL2 u), toL2 v⟫_ℝ| := abs_add_le _ _
        _ ≤ 2 * ‖u‖ * ‖v‖ + ‖Q₂‖ * ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = (2 + ‖Q₂‖) * ‖u‖ * ‖v‖ := by ring
  have hB_cont : Continuous fun u : H1Per L ↦ B u u :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  intro u hu_odd
  let w2 : Finset (Fin 1 → ℤ) → H2Per L := fun S ↦
    ⟨(PeriodicSobolev.freqTrunc S u).val, by
      rw [memPeriodicSobolev_iff]
      refine summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun k hk ↦ ?_
      rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]
      simp only [ite_eq_right hk]; ring⟩
  have hw2_odd (S : Finset (Fin 1 → ℤ)) : IsOddL2 (w2 S).val := freqTrunc_mem_odd S hu_odd
  have htend : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦ toLower (by omega) (w2 S)) atTop (𝓝 u) :=
    (PeriodicSobolev.tendsto_freqTrunc u).congr fun S ↦
      PeriodicSobolev.ext (by rw [val_toLower])
  have hB_tend : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
      B (toLower (by omega) (w2 S)) (toLower (by omega) (w2 S))) atTop (𝓝 (B u u)) :=
    (hB_cont.tendsto u).comp htend
  have hB_nn : ∀ S : Finset (Fin 1 → ℤ),
      0 ≤ B (toLower (by omega) (w2 S)) (toLower (by omega) (w2 S)) :=
    fun S ↦ hH2_nn (w2 S) (hw2_odd S)
  exact ge_of_tendsto hB_tend (Filter.Eventually.of_forall hB_nn)

end Papers.arxiv_2310_03467

end
