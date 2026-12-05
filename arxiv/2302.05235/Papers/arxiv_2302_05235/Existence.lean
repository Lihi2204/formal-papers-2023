module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Existence of Relaxation Parameters and Divided-Difference Limits

Formalizes the constructive local existence theory from Section 4 (`body.tex:162-226`, Lemma
) of Biswas and Ketcheson (`arXiv:2302.05235`):
- Baseline invariant defect bound (, `body.tex:190-194`).
- Banach-contraction existence, local uniqueness on `Metric.closedBall 0 r` (`r < 1`), and
  `O(|Δt|^{p-1})` estimate (`body.tex:169-225`), plus `IsUnit B.det` matrix corollary.
- Divided-difference `Δt → 0` limit `B γ + (1/2) D²G(u^n)(D₀ γ, D₀ γ)` and its Fréchet
  derivative `B` at `γ = 0` (`body.tex:204-208`).

## Main declarations

- `invariant_defect_bound_of_order`, `invariant_defect_bigO_of_hasLocalOrderAt`,
  `explicitStepNonauto_invariant_defect_bigO`.
- `existsUnique_mrrk_conservation`, `existsUnique_mrrk_conservation_of_isUnit_det`.
- `tendsto_mrrkDivDiffEuc_zero`, `hasFDerivAt_mrrkDivDiffLimit_zero`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 4 (`body.tex:190-194`, ):
    `invariant_defect_bound_of_order`, `invariant_defect_bigO_of_hasLocalOrderAt`,
    `explicitStepNonauto_invariant_defect_bigO`.
  - Section 4 (`body.tex:169-225`, ): `existsUnique_mrrk_conservation`,
    `existsUnique_mrrk_conservation_of_isUnit_det`, `tendsto_mrrkDivDiffEuc_zero`,
    `hasFDerivAt_mrrkDivDiffLimit_zero`.

## Formalization Notes

- `body.tex:191`: writes `G_i(u(t_n))` in `G(u^{n+1}) - G(u^n)` (typo for `G(u(t_n))`).
- See `Papers/arxiv_2302_05235/Obstructions.lean` and `README.md#formalization-notes` for the
  spurious `-Pi.single 0 1`
  root and universal `ℓ ≥ 2` rank-1 collapse of embedded-RK gradient–direction matrices.
-/

public section

namespace Papers.arxiv_2302_05235

section ExistenceTheory

open scoped Asymptotics Topology NNReal
open Filter Metric Finset Matrix
open ButcherTableau (HasOrder HasLocalOrderAt hasLocalOrderAt_iff explicitStepNonauto)
open NumericalAnalysis (EmbeddedButcherSet)
open NumericalAnalysis.EmbeddedButcherSet (mrrkDirection mrrkDirOp mrrkDirOp_apply
  mrrkGradDirMatrix mrrkGradDirMatrix_toEuclideanLin mrrkStepUpdate_apply)

local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private lemma contDiffAt_one_lip {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {x₀ : E} (hG : ContDiffAt ℝ 1 G x₀) :
    ∃ ρ > 0, ∃ L ≥ 0, ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖G y - G x‖ ≤ L * ‖y - x‖ := by
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hG with ⟨_, ⟨U, hU, hf'⟩, _⟩
  have hbd : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ G z‖ ≤ ‖fderiv ℝ G x₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp (hG.continuousAt_fderiv (by simp)).tendsto 1
      zero_lt_one] with z hz
    rw [dist_eq_norm] at hz; linarith [norm_sub_norm_le (fderiv ℝ G z) (fderiv ℝ G x₀)]
  rcases eventually_nhds_iff_ball.mp ((eventually_of_mem hU fun z hz ↦
    (hf' z hz).differentiableAt).and hbd) with ⟨ρ, hρ, hb⟩
  exact ⟨ρ, hρ, ‖fderiv ℝ G x₀‖ + 1, by positivity, fun x hx y hy ↦ (convex_ball x₀
    ρ).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hb z hz).1)
    (fun z hz ↦ (hb z hz).2) hx hy⟩

private lemma norm_euc_le_sum {ℓ : ℕ} (v : Euc ℓ) : ‖v‖ ≤ ∑ r : Fin ℓ, |v r| := by
  have hv : v = ∑ r : Fin ℓ, v r • EuclideanSpace.single r (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖v‖ = ‖∑ r : Fin ℓ, v r • EuclideanSpace.single r (1 : ℝ)‖ := by conv_lhs => rw [hv]
    _ ≤ ∑ r : Fin ℓ, ‖v r • EuclideanSpace.single r (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ r : Fin ℓ, |v r| := sum_congr rfl fun r _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma nonneg_of_abs_pow {f : ℝ → ℝ} {C δ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hf : ∀ Δt, |Δt| < δ → f Δt ≤ C * |Δt| ^ k) (h0 : ∀ Δt, 0 ≤ f Δt) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((h0 (δ / 2)).trans (hf (δ / 2) (by
    rw [abs_of_pos (half_pos hδ)]; linarith))) (pow_pos (abs_pos.mpr (ne_of_gt (half_pos hδ))) _)

private lemma mul_inv_le_of {a b t k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (ht0 : 0 ≤ t)
    (ht : t ≤ b / (k * (a + 1))) : a * t ≤ b / k := by
  have : 0 < k * (a + 1) := by positivity
  have : (a + 1) * (b / (k * (a + 1))) = b / k := by field_simp
  nlinarith

private lemma squeeze_inv_smul_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → W} {C : ℝ} {lim : W} (hg : ∀ᶠ Δt in 𝓝[≠] 0, ‖Δt • (g Δt - lim)‖ ≤ C * |Δt| ^ 2) :
    Tendsto g (𝓝[≠] 0) (𝓝 lim) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun Δt : ℝ ↦ max C 0 * |Δt|)
    (by filter_upwards [self_mem_nhdsWithin, hg] with Δt hΔt hle
        rw [show g Δt - lim = Δt⁻¹ • (Δt • (g Δt - lim)) by
          rw [smul_smul, inv_mul_cancel₀ hΔt, one_smul], norm_smul, Real.norm_eq_abs, abs_inv]
        have hne : |Δt| ≠ 0 := abs_ne_zero.mpr hΔt
        exact (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (sq_nonneg _))) (by positivity)).trans_eq (by field_simp))
    (by simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ max C 0 * |Δt|).tendsto
      0).mono_left nhdsWithin_le_nhds)

/-- Baseline invariant defect bound (`body.tex:190-194`, ). -/
theorem invariant_defect_bound_of_order {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {f : ℝ → E → E} {D : Set (ℝ × E)}
    {u uNext : ℝ → E} {t₀ : ℝ} {p : ℕ} {r_t δ₀ C_u : ℝ} (hr_t : 0 < r_t) (hδ₀ : 0 < δ₀)
    (hG : ContDiffAt ℝ 1 G (u t₀)) (hinv : IsConservedInvariantOn G f D)
    (hD : ∀ t ∈ ball t₀ r_t, (t, u t) ∈ D)
    (hode : ∀ t ∈ ball t₀ r_t, HasDerivAt u (f t (u t)) t)
    (huNext : ∀ Δt, |Δt| < δ₀ → ‖uNext Δt - u (t₀ + Δt)‖ ≤ C_u * |Δt| ^ (p + 1)) :
    ∃ δ > 0, ∃ C_inv ≥ 0, ∀ Δt, |Δt| < δ →
      ‖G (uNext Δt) - G (u t₀)‖ ≤ C_inv * |Δt| ^ (p + 1) := by
  rcases contDiffAt_one_lip hG with ⟨ρ, hρ, L, hL, hLip⟩
  rcases tendsto_nhds_nhds.mp (hode t₀ (mem_ball_self hr_t)).continuousAt.tendsto (ρ / 2)
    (half_pos hρ) with ⟨δ₁, hδ₁, hbu⟩
  have hCu : 0 ≤ C_u := nonneg_of_abs_pow hδ₀ huNext fun _ ↦ norm_nonneg _
  refine ⟨min (min r_t δ₀) (min δ₁ (min 1 (ρ / (3 * (C_u + 1))))), by positivity,
    L * C_u, mul_nonneg hL hCu, fun Δt hΔt ↦ ?_⟩
  simp only [lt_min_iff] at hΔt; rcases hΔt with ⟨⟨hrt, hδ₀'⟩, ⟨hδ₁', h1', hρ'⟩⟩
  have hdu : dist (u (t₀ + Δt)) (u t₀) < ρ / 2 := hbu (by simpa [Real.dist_eq] using hδ₁')
  have huNm : uNext Δt ∈ ball (u t₀) ρ := by
    have herr := ((huNext Δt hδ₀').trans (mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_of_le_one (abs_nonneg Δt) h1'.le (Nat.le_add_left 1 p)) hCu)).trans
      (mul_inv_le_of hCu (by norm_num) (abs_nonneg _) hρ'.le)
    rw [mem_ball, dist_eq_norm]; rw [dist_eq_norm] at hdu
    exact (norm_sub_le_norm_sub_add_norm_sub _ (u (t₀ + Δt)) _).trans_lt (by linarith)
  have hsub : Set.uIcc t₀ (t₀ + Δt) ⊆ ball t₀ r_t := fun s hs ↦ by
    rw [Set.mem_uIcc] at hs; rw [mem_ball, Real.dist_eq]
    have hle := le_abs_self Δt; have hneg := neg_abs_le Δt
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hrt
  rw [← hinv.eq_on_uIcc (fun s hs ↦ hD s (hsub hs)) (fun s hs ↦ hode s (hsub hs))]
  exact (hLip _ (hdu.trans (half_lt_self hρ)) _ huNm).trans
    ((mul_le_mul_of_nonneg_left (huNext Δt hδ₀') hL).trans_eq (by ring))

/-- Asymptotic `HasLocalOrderAt` version of the baseline invariant defect bound. -/
theorem invariant_defect_bigO_of_hasLocalOrderAt {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {f : ℝ → E → E}
    {D : Set (ℝ × E)} {u uNext : ℝ → E} {t₀ : ℝ} {p : ℕ} (hG : ContDiffAt ℝ 1 G (u t₀))
    (hinv : IsConservedInvariantOn G f D) (hD : ∀ᶠ t in 𝓝 t₀, (t, u t) ∈ D)
    (hode : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) (hord : HasLocalOrderAt uNext u t₀ p) :
    (fun Δt : ℝ ↦ G (uNext Δt) - G (u t₀)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  rcases contDiffAt_one_lip hG with ⟨ρ, hρ, L, hL, hLip⟩
  rcases eventually_nhds_iff_ball.mp (hD.and hode) with ⟨r_t, hr_t, hbt⟩
  have hu_t := (hbt t₀ (mem_ball_self hr_t)).2.continuousAt.tendsto.comp
    (show Tendsto (fun Δt : ℝ ↦ t₀ + Δt) (𝓝[≥] 0) (𝓝 t₀) by
      simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ t₀ + Δt).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  have hord' := (hasLocalOrderAt_iff uNext u t₀ p).mp hord
  have huN_t : Tendsto uNext (𝓝[≥] 0) (𝓝 (u t₀)) := by
    simpa [sub_add_cancel] using (hord'.trans_tendsto (by simpa [zero_pow (Nat.succ_ne_zero p)]
      using ((continuous_pow (p + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)).add hu_t
  rcases hord'.bound with ⟨C_u, hCu⟩
  refine Asymptotics.isBigO_iff.mpr ⟨L * max C_u 0, ?_⟩
  filter_upwards [hu_t (ball_mem_nhds _ hρ), huN_t (ball_mem_nhds _ hρ), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hr_t), hCu] with Δt hm1 hm2 h0 hrt hCm
  have hsub : Set.uIcc t₀ (t₀ + Δt) ⊆ ball t₀ r_t := fun s hs ↦ by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right h0), Set.mem_Icc] at hs
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2, Set.mem_Iio.mp hrt]
  rw [← hinv.eq_on_uIcc (fun s hs ↦ (hbt s (hsub hs)).1) (fun s hs ↦ (hbt s (hsub hs)).2)]
  exact (hLip _ hm1 _ hm2).trans <| (mul_le_mul_of_nonneg_left (hCm.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hL).trans_eq (by ring)

/-- Explicit Runge–Kutta specialization of `invariant_defect_bigO_of_hasLocalOrderAt`. -/
theorem explicitStepNonauto_invariant_defect_bigO.{u, v} {s p : ℕ} {T : ButcherTableau s}
    (hp : T.HasOrder.{u} p) (hT : T.IsExplicit) {E : Type u} {W : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → E → E} {G : E → W} {D : Set (ℝ × E)} {u : ℝ → E} {t₀ : ℝ}
    (hf : ContDiffAt ℝ (max p 1 : ℕ) (Function.uncurry f) (t₀, u t₀))
    (hG : ContDiffAt ℝ 1 G (u t₀)) (hinv : IsConservedInvariantOn G f D)
    (hD : ∀ᶠ t in 𝓝 t₀, (t, u t) ∈ D) (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t) :
    (fun Δt : ℝ ↦ G (T.explicitStepNonauto f t₀ Δt (u t₀)) - G (u t₀)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) :=
  invariant_defect_bigO_of_hasLocalOrderAt hG hinv hD hu (hp.explicitStepNonauto hT hf hu)

private lemma hasFDerivAt_mrrkContraction {E : Type*} {ℓ : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : E → Euc ℓ) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (u₀ : E)
    (B : Euc ℓ ≃L[ℝ] Euc ℓ) {Δt : ℝ} (hΔt : Δt ≠ 0) {γ : Euc ℓ}
    (hd : DifferentiableAt ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)) :
    HasFDerivAt (fun y ↦ y - B.symm (mrrkDivDiffEuc G uNext d u₀ Δt y))
      (Δt⁻¹ • (B.symm.toContinuousLinearMap.comp (Δt • B.toContinuousLinearMap -
        (fderiv ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp (mrrkDirOp (d Δt))))) γ := by
  have hdiv : HasFDerivAt (mrrkDivDiffEuc G uNext d u₀ Δt) ((Δt ^ 2)⁻¹ • ((fderiv ℝ G
      (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp (Δt • mrrkDirOp (d Δt)))) γ := by
    rw [show mrrkDivDiffEuc G uNext d u₀ Δt = fun y ↦ (Δt ^ 2)⁻¹ • (G (uNext Δt +
        (Δt • mrrkDirOp (d Δt)) y) - G u₀) by
      ext y; simp [mrrkDivDiffEuc_apply, mrrkDivDiff_apply, mrrkStepUpdate_apply, mrrkDirOp_apply]]
    have hsum : HasFDerivAt (fun y ↦ uNext Δt + (Δt • mrrkDirOp (d Δt)) y)
        (Δt • mrrkDirOp (d Δt)) γ := by
      simpa [Pi.add_def] using
        (hasFDerivAt_const (uNext Δt) γ).add (Δt • mrrkDirOp (d Δt)).hasFDerivAt
    exact ((hd.hasFDerivAt.comp γ hsum).sub_const (G u₀)).const_smul ((Δt ^ 2)⁻¹)
  rw [show Δt⁻¹ • (B.symm.toContinuousLinearMap.comp (Δt • B.toContinuousLinearMap -
      (fderiv ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp (mrrkDirOp (d Δt)))) =
      ContinuousLinearMap.id ℝ (Euc ℓ) - B.symm.toContinuousLinearMap.comp ((Δt ^ 2)⁻¹ •
        ((fderiv ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp (Δt • mrrkDirOp (d Δt)))) by
    ext1 v; simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sub, map_smul,
      B.symm_apply_apply, smul_sub, smul_smul, inv_mul_cancel₀ hΔt, one_smul]; congr 2; field_simp]
  exact (ContinuousLinearMap.id ℝ (Euc ℓ)).hasFDerivAt.sub
    (B.symm.toContinuousLinearMap.hasFDerivAt.comp γ hdiv)

/-- Existence, local uniqueness on `Metric.closedBall 0 r`, and `O(|Δt|^{p-1})` estimate for
MRRK relaxation parameters (`body.tex:169-225`, Lemma ). -/
theorem existsUnique_mrrk_conservation {E : Type*} {ℓ : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → Euc ℓ} {uNext : ℝ → E} {d : ℝ → Fin ℓ → E} {u₀ : E} {p : ℕ}
    {δ₀ C_inv M_D C_B : ℝ} (hp : 2 ≤ p) (hδ₀ : 0 < δ₀) (hG : ContDiffAt ℝ 2 G u₀)
    (hinv : ∀ Δt, |Δt| < δ₀ → ‖G (uNext Δt) - G u₀‖ ≤ C_inv * |Δt| ^ (p + 1))
    (hD : ∀ Δt, |Δt| < δ₀ → ‖mrrkDirOp (d Δt)‖ ≤ M_D) (huNext : Tendsto uNext (𝓝 0) (𝓝 u₀))
    (B : Euc ℓ ≃L[ℝ] Euc ℓ)
    (hB : ∀ Δt, |Δt| < δ₀ →
      ‖(fderiv ℝ G (uNext Δt)).comp (mrrkDirOp (d Δt)) - Δt • B.toContinuousLinearMap‖ ≤
        C_B * |Δt| ^ 2) :
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc ℓ, r < 1 ∧ γ 0 = 0 ∧
      ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, γ Δt ∈ closedBall (0 : Euc ℓ) r ∧
        mrrkDivDiffEuc G uNext d u₀ Δt (γ Δt) = 0 ∧
        HasMRRKConservation G (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp (γ Δt)) ∧
        (∀ γ' ∈ closedBall (0 : Euc ℓ) r,
          (mrrkDivDiffEuc G uNext d u₀ Δt γ' = 0 ∨
            HasMRRKConservation G (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp γ')) → γ' = γ Δt) ∧
        ‖γ Δt‖ ≤ 2 * ‖(B.symm : Euc ℓ →L[ℝ] Euc ℓ)‖ * C_inv * |Δt| ^ (p - 1) := by
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hG with ⟨_, ⟨U, hU, hf'⟩, _⟩
  rcases eventually_nhds_iff_ball.mp
    (eventually_of_mem hU fun z hz ↦ (hf' z hz).differentiableAt) with ⟨ρ₀, hρ₀, hdb⟩
  rcases contDiffAt_one_lip hG.fderiv_right_succ with ⟨ρ₁, hρ₁, M_H, hMH, hLfd⟩
  let ρ := min ρ₀ ρ₁; have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hCinv : 0 ≤ C_inv := nonneg_of_abs_pow hδ₀ hinv fun _ ↦ norm_nonneg _
  have hMD : 0 ≤ M_D := (norm_nonneg _).trans (hD 0 (by simpa using hδ₀))
  have hCB : 0 ≤ C_B := nonneg_of_abs_pow hδ₀ hB fun _ ↦ norm_nonneg _
  let K_B : ℝ := ‖(B.symm : Euc ℓ →L[ℝ] Euc ℓ)‖; have hKB : 0 ≤ K_B := norm_nonneg _
  let r : ℝ := min (1 / 2) (1 / (4 * (K_B * M_H * M_D ^ 2 + 1)))
  have hr_pos : 0 < r := by positivity
  have hr_lip : K_B * M_H * M_D ^ 2 * r ≤ 1 / 4 :=
    mul_inv_le_of (by positivity) (by norm_num) hr_pos.le (min_le_right _ _)
  rcases tendsto_nhds_nhds.mp huNext (ρ / 2) (half_pos hρ) with ⟨δ₁, hδ₁, hbu⟩
  let δ := min (min δ₀ δ₁) (min 1 (min (ρ / (3 * (M_D * r + 1)))
    (min (1 / (4 * (K_B * C_B + 1))) (r / (2 * (K_B * C_inv + 1))))))
  let B_r := closedBall (0 : Euc ℓ) r; let D := mrrkDivDiffEuc G uNext d u₀
  let P (Δt : ℝ) (γ_pt : Euc ℓ) : Prop := γ_pt ∈ B_r ∧ D Δt γ_pt = 0 ∧
    HasMRRKConservation G (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp γ_pt) ∧
    (∀ γ' ∈ B_r, (D Δt γ' = 0 ∨ HasMRRKConservation G (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp γ')) →
      γ' = γ_pt) ∧ ‖γ_pt‖ ≤ 2 * K_B * C_inv * |Δt| ^ (p - 1)
  have hbr : ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, ∃ γ_pt, P Δt γ_pt := fun Δt hΔt ↦ by
    have hΔt_ne : Δt ≠ 0 := hΔt.2; have hne : |Δt| ≠ 0 := abs_ne_zero.mpr hΔt_ne
    have habs : |Δt| < δ := abs_lt.mpr hΔt.1
    simp only [δ, lt_min_iff] at habs; rcases habs with ⟨⟨hδ₀', hδ₁'⟩, ⟨h1', hρ', hCB', hCinv'⟩⟩
    have hdist : dist (uNext Δt) u₀ < ρ / 2 := hbu (by simpa [Real.dist_eq] using hδ₁')
    have huNm : uNext Δt ∈ ball u₀ ρ := hdist.trans (half_lt_self hρ)
    have hxm : ∀ γ ∈ B_r, uNext Δt + Δt • mrrkDirOp (d Δt) γ ∈ ball u₀ ρ := fun γ hγ ↦ by
      have hγ_le : ‖γ‖ ≤ r := by simpa [B_r, mem_closedBall, dist_eq_norm] using hγ
      have hstep : ‖Δt • mrrkDirOp (d Δt) γ‖ ≤ ρ / 3 := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact ((mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hD Δt hδ₀') hγ_le (norm_nonneg _) hMD)) (abs_nonneg _)).trans_eq
          (by ring)).trans (mul_inv_le_of (mul_nonneg hMD hr_pos.le) (by norm_num) (abs_nonneg _)
            hρ'.le)
      rw [mem_ball, dist_eq_norm]; rw [dist_eq_norm] at hdist
      have := norm_add_le (uNext Δt - u₀) (Δt • mrrkDirOp (d Δt) γ)
      rw [show uNext Δt - u₀ + Δt • mrrkDirOp (d Δt) γ =
        uNext Δt + Δt • mrrkDirOp (d Δt) γ - u₀ by abel] at this; linarith
    let Φ (y : Euc ℓ) := y - B.symm (D Δt y)
    have hfix_iff : ∀ γ, Function.IsFixedPt Φ γ ↔ D Δt γ = 0 := fun γ ↦ by
      rw [Function.IsFixedPt, sub_eq_self]
      exact ⟨fun h ↦ by simpa using congrArg B h, fun h ↦ by rw [h, map_zero]⟩
    have hΦ_fd : ∀ γ ∈ B_r, DifferentiableAt ℝ Φ γ ∧ ‖fderiv ℝ Φ γ‖ ≤ 1 / 2 := fun γ hγ ↦ by
      have hx := hxm γ hγ
      have hfd := hasFDerivAt_mrrkContraction G uNext d u₀ B hΔt_ne
        (hdb _ (ball_subset_ball (min_le_left _ _) hx))
      refine ⟨hfd.differentiableAt, ?_⟩; rw [hfd.fderiv]
      have hγ_le : ‖γ‖ ≤ r := by simpa [B_r, mem_closedBall, dist_eq_norm] using hγ
      have hL := hLfd _ (ball_subset_ball (min_le_right _ _) hx)
        _ (ball_subset_ball (min_le_right _ _) huNm)
      rw [norm_sub_rev (uNext Δt), add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hL
      have ht2 : ‖(fderiv ℝ G (uNext Δt) - fderiv ℝ G (uNext Δt +
          Δt • mrrkDirOp (d Δt) γ)).comp (mrrkDirOp (d Δt))‖ ≤ M_H * M_D ^ 2 * |Δt| * r :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hL.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _
            _).trans (mul_le_mul (hD Δt hδ₀') hγ_le (norm_nonneg _) hMD)) (abs_nonneg _)) hMH))
          (hD Δt hδ₀') (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hKBCB : K_B * C_B * |Δt| ≤ 1 / 4 :=
        mul_inv_le_of (by positivity) (by norm_num) (abs_nonneg _) hCB'.le
      calc _ = |Δt|⁻¹ * ‖B.symm.toContinuousLinearMap.comp (Δt • B.toContinuousLinearMap -
                (fderiv ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp (mrrkDirOp (d Δt)))‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_inv]
        _ ≤ |Δt|⁻¹ * (K_B * (C_B * |Δt| ^ 2 + M_H * M_D ^ 2 * |Δt| * r)) := by
              gcongr; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; gcongr
              rw [show Δt • B.toContinuousLinearMap -
                  (fderiv ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp (mrrkDirOp (d Δt)) =
                  (Δt • B.toContinuousLinearMap - (fderiv ℝ G (uNext Δt)).comp (mrrkDirOp (d Δt))) +
                  ((fderiv ℝ G (uNext Δt) - fderiv ℝ G (uNext Δt + Δt • mrrkDirOp (d Δt) γ)).comp
                    (mrrkDirOp (d Δt))) by ext v; simp [sub_eq_add_neg, add_assoc]]
              exact (norm_add_le _ _).trans
                (add_le_add (by simpa [norm_sub_rev] using hB Δt hδ₀') ht2)
        _ = K_B * C_B * |Δt| + K_B * M_H * M_D ^ 2 * r := by field_simp
        _ ≤ 1 / 2 := by linarith
    have hLip : ∀ γ₁ ∈ B_r, ∀ γ₂ ∈ B_r, ‖Φ γ₁ - Φ γ₂‖ ≤ (1 / 2 : ℝ) * ‖γ₁ - γ₂‖ :=
      fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
        simpa [norm_sub_rev] using (convex_closedBall (0 : Euc ℓ)
          r).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hΦ_fd z hz).1)
          (fun z hz ↦ (hΦ_fd z hz).2) hγ₂ hγ₁
    have hΦ0 : ‖Φ 0‖ ≤ K_B * C_inv * |Δt| ^ (p - 1) := by
      rw [show Φ 0 = -B.symm.toContinuousLinearMap ((Δt ^ 2)⁻¹ • (G (uNext Δt) - G u₀)) by
        simp [Φ, D, mrrkDivDiffEuc_apply, mrrkDivDiff_apply], norm_neg]
      have hpe : |Δt| ^ (p + 1) = |Δt| ^ 2 * |Δt| ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      calc _ ≤ K_B * ((|Δt| ^ 2)⁻¹ * (C_inv * |Δt| ^ (p + 1))) :=
              (B.symm.toContinuousLinearMap.le_opNorm _).trans <| by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]; gcongr; exact hinv Δt hδ₀'
        _ = K_B * C_inv * |Δt| ^ (p - 1) := by rw [hpe]; field_simp
    have hΦ0h : ‖Φ 0‖ ≤ r / 2 := (hΦ0.trans (mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_of_le_one (abs_nonneg Δt) h1'.le (by omega : 1 ≤ p - 1))
      (by positivity))).trans (mul_inv_le_of (by positivity) (by norm_num)
        (abs_nonneg _) hCinv'.le)
    have hMaps : Set.MapsTo Φ B_r B_r := fun γ hγ ↦ by
      rw [mem_closedBall, dist_zero_right]
      have htr := (by simpa using norm_add_le (Φ γ - Φ 0) (Φ 0) : ‖Φ γ‖ ≤ ‖Φ γ - Φ 0‖ + ‖Φ 0‖)
      have hL := hLip γ hγ 0 (mem_closedBall_self hr_pos.le); rw [sub_zero] at hL
      have hγ_le : ‖γ‖ ≤ r := by simpa [B_r, mem_closedBall, dist_eq_norm] using hγ
      linarith
    have hC : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict Φ B_r B_r) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Subtype.dist_eq, dist_eq_norm] using hLip x.1 x.2 y.1 y.2⟩
    rcases hC.exists_fixedPoint' isClosed_closedBall.isComplete hMaps
        (mem_closedBall_self hr_pos.le) (edist_ne_top _ _) with ⟨γ_pt, hγ_m, hfix, -, -⟩
    have hdiv0 : D Δt γ_pt = 0 := (hfix_iff γ_pt).mp hfix
    have hle : ‖γ_pt‖ ≤ 2 * K_B * C_inv * |Δt| ^ (p - 1) := by
      have htr := (by simpa [hfix.eq] using norm_add_le (Φ γ_pt - Φ 0) (Φ 0) :
        ‖γ_pt‖ ≤ ‖Φ γ_pt - Φ 0‖ + ‖Φ 0‖)
      have hL := hLip γ_pt hγ_m 0 (mem_closedBall_self hr_pos.le); rw [sub_zero] at hL; linarith
    refine ⟨γ_pt, hγ_m, hdiv0, (mrrkDivDiffEuc_eq_zero_iff G uNext d u₀ hΔt_ne γ_pt).mp hdiv0,
      fun γ' hγ' hsol ↦ congrArg Subtype.val (hC.fixedPoint_unique' (x := ⟨γ', hγ'⟩)
        (y := ⟨γ_pt, hγ_m⟩) (Subtype.ext ((hfix_iff γ').mpr (hsol.elim _root_.id
          (mrrkDivDiffEuc_eq_zero_iff G uNext d u₀ hΔt_ne γ').mpr))) (Subtype.ext hfix)), hle⟩
  have hch : ∀ Δt : ℝ, ∃ γ_pt, (Δt = 0 → γ_pt = 0) ∧ (Δt ∈ Set.Ioo (-δ) δ \ {0} → P Δt γ_pt) :=
    fun Δt ↦ by
      by_cases hm : Δt ∈ Set.Ioo (-δ) δ \ {0}
      · rcases hbr Δt hm with ⟨γ_pt, hr⟩; exact ⟨γ_pt, fun h0 ↦ False.elim (hm.2 h0), fun _ ↦ hr⟩
      · exact ⟨0, fun _ ↦ rfl, fun h ↦ False.elim (hm h)⟩
  exact ⟨r, hr_pos, δ, by positivity, fun Δt ↦ Classical.choose (hch Δt),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), (Classical.choose_spec (hch 0)).1 rfl,
    fun Δt hΔt ↦ (Classical.choose_spec (hch Δt)).2 hΔt⟩

/-- Matrix-determinant (`IsUnit B.det`) corollary of `existsUnique_mrrk_conservation`. -/
theorem existsUnique_mrrk_conservation_of_isUnit_det {m ℓ : ℕ} {G : Euc m → Euc ℓ}
    {uNext : ℝ → Euc m} {d : ℝ → Fin ℓ → Euc m} {u₀ : Euc m} {p : ℕ} {δ₀ C_inv M_D C_B : ℝ}
    (hp : 2 ≤ p) (hδ₀ : 0 < δ₀) (hG : ContDiffAt ℝ 2 G u₀)
    (hinv : ∀ Δt, |Δt| < δ₀ → ‖G (uNext Δt) - G u₀‖ ≤ C_inv * |Δt| ^ (p + 1))
    (hD : ∀ Δt, |Δt| < δ₀ → ‖mrrkDirOp (d Δt)‖ ≤ M_D) (huNext : Tendsto uNext (𝓝 0) (𝓝 u₀))
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hB_unit : IsUnit B.det)
    (hB : ∀ Δt, |Δt| < δ₀ → ∀ r j : Fin ℓ,
      |mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d Δt) r j - Δt * B r j| ≤ C_B * |Δt| ^ 2) :
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc ℓ, r < 1 ∧ γ 0 = 0 ∧
      ∀ Δt ∈ Set.Ioo (-δ) δ \ {0}, γ Δt ∈ closedBall (0 : Euc ℓ) r ∧
        mrrkDivDiffEuc G uNext d u₀ Δt (γ Δt) = 0 ∧
        HasMRRKConservation G (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp (γ Δt)) ∧
        (∀ γ' ∈ closedBall (0 : Euc ℓ) r,
          (mrrkDivDiffEuc G uNext d u₀ Δt γ' = 0 ∨
            HasMRRKConservation G (uNext Δt) Δt (d Δt) u₀ (WithLp.ofLp γ')) → γ' = γ Δt) ∧
        ‖γ Δt‖ ≤ 2 * ‖B⁻¹.toEuclideanLin.toContinuousLinearMap‖ * C_inv * |Δt| ^ (p - 1) := by
  let Bcle : Euc ℓ ≃L[ℝ] Euc ℓ := LinearEquiv.toContinuousLinearEquiv <|
    LinearEquiv.ofLinearMap B.toEuclideanLin B⁻¹.toEuclideanLin
      (by ext1 v; ext r; change (B.mulVec (B⁻¹.mulVec v.ofLp)) r = v.ofLp r
          rw [mulVec_mulVec, mul_nonsing_inv B hB_unit, one_mulVec])
      (by ext1 v; ext r; change (B⁻¹.mulVec (B.mulVec v.ofLp)) r = v.ofLp r
          rw [mulVec_mulVec, nonsing_inv_mul B hB_unit, one_mulVec])
  refine existsUnique_mrrk_conservation (C_B := (ℓ : ℝ) ^ 2 * max C_B 0)
    hp hδ₀ hG hinv hD huNext Bcle fun Δt hΔt ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let M := mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d Δt) - Δt • B
  rw [show ((fderiv ℝ G (uNext Δt)).comp (mrrkDirOp (d Δt)) - Δt • Bcle.toContinuousLinearMap) v =
      M.toEuclideanLin v by
    ext r; have h1 := congr_arg (fun L : Euc ℓ →ₗ[ℝ] Euc ℓ ↦ L v r)
      (mrrkGradDirMatrix_toEuclideanLin (fderiv ℝ G (uNext Δt)) (d Δt))
    have h2 : M.toEuclideanLin v r = (mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d
        Δt)).toEuclideanLin v r - Δt * B.toEuclideanLin v r := by
      simp [M, map_sub, map_smul, smul_eq_mul]
    rw [h2, h1]; rfl]
  calc ‖M.toEuclideanLin v‖ ≤ ∑ r : Fin ℓ, |M.toEuclideanLin v r| := norm_euc_le_sum _
    _ = ∑ r : Fin ℓ, |∑ j : Fin ℓ, M r j * v j| := sum_congr rfl fun r _ ↦ rfl
    _ ≤ ∑ r : Fin ℓ, ∑ j : Fin ℓ, |M r j| * |v j| :=
        sum_le_sum fun r _ ↦ (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ ≤ ∑ _r : Fin ℓ, ∑ _j : Fin ℓ, (max C_B 0 * |Δt| ^ 2) * ‖v‖ :=
        sum_le_sum fun r _ ↦ sum_le_sum fun j _ ↦ mul_le_mul ((show |M r j| ≤ C_B * |Δt| ^ 2 from
          hB Δt hΔt r j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
          (PiLp.norm_apply_le v j) (abs_nonneg _) (by positivity)
    _ = ((ℓ : ℝ) ^ 2 * max C_B 0) * |Δt| ^ 2 * ‖v‖ := by simp [sum_const, nsmul_eq_mul]; ring

private lemma taylor_second_remainder_bound {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {u₀ : E} (hG : ContDiffAt ℝ 2 G u₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ ball u₀ δ, ∀ w : E, x + w ∈ ball u₀ δ →
      ‖G (x + w) - G x - fderiv ℝ G x w - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ w w‖ ≤
        ε * ‖w‖ ^ 2 := by
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hG with ⟨_, ⟨U₁, hU₁, hf₁⟩, _⟩
  have hG1 : ContDiffAt ℝ 1 (fderiv ℝ G) u₀ := hG.fderiv_right_succ
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hG1 with ⟨_, ⟨U₂, hU₂, hf₂⟩, _⟩
  have hbd2 : ∀ᶠ z in 𝓝 u₀, ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) u₀‖ ≤ ε := by
    filter_upwards [Metric.tendsto_nhds.mp (hG1.continuousAt_fderiv (by simp)).tendsto ε hε]
      with z hz; simpa [dist_eq_norm] using hz.le
  rcases eventually_nhds_iff_ball.mp ((eventually_of_mem hU₁ fun z hz ↦
    (hf₁ z hz).differentiableAt).and ((eventually_of_mem hU₂ fun z hz ↦
    (hf₂ z hz).differentiableAt).and hbd2)) with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun x hx w hxw ↦ ?_⟩
  let H (s : ℝ) := G (x + s • w) - G x - s • fderiv ℝ G x w -
    (s ^ 2 / 2) • fderiv ℝ (fderiv ℝ G) u₀ w w
  have hHm : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • w ∈ ball u₀ δ := fun s hs ↦ by
    rw [show x + s • w = (1 - s) • x + s • (x + w) by rw [smul_add, sub_smul, one_smul]; abel]
    exact (convex_ball u₀ δ) hx hxw (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (fderiv ℝ G (x + s • w) w -
      fderiv ℝ G x w - s • fderiv ℝ (fderiv ℝ G) u₀ w w) s := fun s hs ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    exact ((((hb _ (hHm s hs)).1.hasFDerivAt.comp_hasDerivAt s hl).sub_const _).sub
      (by simpa using (hasDerivAt_id s).smul_const (fderiv ℝ G x w))).sub ((by
      simpa [mul_comm] using (hasDerivAt_pow 2 s).div_const 2 :
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s).smul_const _)
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv H s‖ ≤ ε * ‖w‖ ^ 2 := fun s hs ↦ by
    rw [(hHd s hs).deriv]
    have hdo := (convex_ball u₀ δ).norm_image_sub_le_of_norm_fderiv_le' (f := fderiv ℝ G)
      (φ := fderiv ℝ (fderiv ℝ G) u₀) (fun z hz ↦ (hb z hz).2.1) (fun z hz ↦ (hb z hz).2.2) hx
      (hHm s hs)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hdo
    rw [show fderiv ℝ G (x + s • w) w - fderiv ℝ G x w - s • fderiv ℝ (fderiv ℝ G) u₀ w w =
        (fderiv ℝ G (x + s • w) - fderiv ℝ G x - fderiv ℝ (fderiv ℝ G) u₀ (s • w)) w by
      simp [map_smul]]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdo
      (norm_nonneg _))).trans <| by
        rw [show ε * (s * ‖w‖) * ‖w‖ = s * (ε * ‖w‖ ^ 2) by ring]
        simpa using mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ ε * ‖w‖ ^ 2)
  simpa [H] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hHd s hs).differentiableAt) hHb (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)

/-- Limit of `mrrkDivDiffEuc` as `Δt → 0` (`Δt ≠ 0`), matching `body.tex:204-208`. -/
theorem tendsto_mrrkDivDiffEuc_zero {E W : Type*} {ℓ : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : E → W} {uNext : ℝ → E} {d : ℝ → Fin ℓ → E}
    {u₀ : E} {p : ℕ} {C_inv C_B : ℝ} {D₀ : Euc ℓ →L[ℝ] E} {B : Euc ℓ →L[ℝ] W} (hp : 2 ≤ p)
    (hG : ContDiffAt ℝ 2 G u₀)
    (hinv : ∀ᶠ Δt in 𝓝[≠] 0, ‖G (uNext Δt) - G u₀‖ ≤ C_inv * |Δt| ^ (p + 1))
    (huNext : Tendsto uNext (𝓝[≠] 0) (𝓝 u₀))
    (hD : Tendsto (fun Δt ↦ mrrkDirOp (d Δt)) (𝓝[≠] 0) (𝓝 D₀))
    (hB : ∀ᶠ Δt in 𝓝[≠] 0, ‖(fderiv ℝ G (uNext Δt)).comp (mrrkDirOp (d Δt)) - Δt • B‖ ≤
      C_B * |Δt| ^ 2) (γ : Euc ℓ) :
    Tendsto (fun Δt ↦ mrrkDivDiffEuc G uNext d u₀ Δt γ) (𝓝[≠] 0)
      (𝓝 (B γ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ (D₀ γ) (D₀ γ))) := by
  have ht1 : Tendsto (fun Δt : ℝ ↦ (Δt ^ 2)⁻¹ • (G (uNext Δt) - G u₀)) (𝓝[≠] 0) (𝓝 (0 : W)) :=
    squeeze_zero_norm' (a := fun Δt : ℝ ↦ max C_inv 0 * |Δt| ^ (p - 1)) (by
      filter_upwards [self_mem_nhdsWithin, hinv] with Δt hΔt hle
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
      have hpe : |Δt| ^ (p + 1) = |Δt| ^ 2 * |Δt| ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      have hne : |Δt| ≠ 0 := abs_ne_zero.mpr hΔt
      exact (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity))) (by positivity)).trans_eq (by rw [hpe]; field_simp))
      (by simpa [zero_pow (by omega : p - 1 ≠ 0)] using
        ((by fun_prop : Continuous fun Δt : ℝ ↦ max C_inv 0 * |Δt| ^ (p - 1)).tendsto
          0).mono_left nhdsWithin_le_nhds)
  have ht2 : Tendsto (fun Δt : ℝ ↦ Δt⁻¹ • (fderiv ℝ G (uNext Δt) (mrrkDirOp (d Δt) γ)))
      (𝓝[≠] 0) (𝓝 (B γ)) := squeeze_inv_smul_sq (C := C_B * ‖γ‖) <| by
    filter_upwards [self_mem_nhdsWithin, hB] with Δt hΔt hBle
    rw [show Δt • (Δt⁻¹ • fderiv ℝ G (uNext Δt) (mrrkDirOp (d Δt) γ) - B γ) =
        ((fderiv ℝ G (uNext Δt)).comp (mrrkDirOp (d Δt)) - Δt • B) γ by
      simp [smul_sub, smul_smul, mul_inv_cancel₀ hΔt]]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hBle
      (norm_nonneg _))).trans_eq (by ring)
  have hvt : Tendsto (fun Δt ↦ mrrkDirOp (d Δt) γ) (𝓝[≠] 0) (𝓝 (D₀ γ)) :=
    ((ContinuousLinearMap.apply ℝ E γ).continuous.tendsto D₀).comp hD
  have ht3 : Tendsto (fun Δt : ℝ ↦ (Δt ^ 2)⁻¹ •
      (G (uNext Δt + Δt • mrrkDirOp (d Δt) γ) - G (uNext Δt) -
        fderiv ℝ G (uNext Δt) (Δt • mrrkDirOp (d Δt) γ)))
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ (D₀ γ) (D₀ γ))) := by
    have hbil := (((fderiv ℝ (fderiv ℝ G) u₀).isBoundedBilinearMap.continuous.const_smul
      (1 / 2 : ℝ)).tendsto (D₀ γ, D₀ γ)).comp (hvt.prodMk_nhds hvt)
    have hrem : Tendsto (fun Δt : ℝ ↦ (Δt ^ 2)⁻¹ •
        (G (uNext Δt + Δt • mrrkDirOp (d Δt) γ) - G (uNext Δt) -
          fderiv ℝ G (uNext Δt) (Δt • mrrkDirOp (d Δt) γ)) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ (mrrkDirOp (d Δt) γ) (mrrkDirOp (d Δt) γ))
        (𝓝[≠] 0) (𝓝 (0 : W)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let M : ℝ := (‖D₀ γ‖ + 2) ^ 2; have hM : 0 < M := by positivity
      rcases taylor_second_remainder_bound hG (div_pos hε hM) with ⟨δ_ε, hδ_ε, htb⟩
      have hst : Tendsto (fun Δt : ℝ ↦ uNext Δt + Δt • mrrkDirOp (d Δt) γ) (𝓝[≠] 0) (𝓝 u₀) := by
        simpa using huNext.add ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).smul hvt)
      have hv_bd : ∀ᶠ Δt in 𝓝[≠] 0, ‖mrrkDirOp (d Δt) γ‖ ≤ ‖D₀ γ‖ + 1 := by
        filter_upwards [Metric.tendsto_nhds.mp hvt 1 zero_lt_one] with Δt hΔt
        rw [dist_eq_norm] at hΔt; linarith [norm_sub_norm_le (mrrkDirOp (d Δt) γ) (D₀ γ)]
      filter_upwards [self_mem_nhdsWithin, huNext (ball_mem_nhds u₀ hδ_ε),
        hst (ball_mem_nhds u₀ hδ_ε), hv_bd] with Δt hΔt hu_m hxw_m hv_le
      set w := Δt • mrrkDirOp (d Δt) γ
      have hne0 : Δt ≠ 0 := hΔt; have hne : |Δt| ≠ 0 := abs_ne_zero.mpr hΔt
      have hdiv : (Δt ^ 2)⁻¹ • (G (uNext Δt + w) - G (uNext Δt) - fderiv ℝ G (uNext Δt) w) -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ (mrrkDirOp (d Δt) γ) (mrrkDirOp (d Δt) γ) =
          (Δt ^ 2)⁻¹ • (G (uNext Δt + w) - G (uNext Δt) - fderiv ℝ G (uNext Δt) w -
            (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ w w) := by
        simp only [w, map_smul, smul_apply, smul_sub, smul_smul]; congr 2; field_simp
      rw [dist_zero_right, hdiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
      calc _ ≤ (|Δt| ^ 2)⁻¹ * ((ε / M) * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (htb (uNext Δt) hu_m w hxw_m) (by positivity)
        _ = (ε / M) * ‖mrrkDirOp (d Δt) γ‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow]; field_simp
        _ < (ε / M) * M := mul_lt_mul_of_pos_left
            (by nlinarith [norm_nonneg (mrrkDirOp (d Δt) γ), norm_nonneg (D₀ γ)]) (div_pos hε hM)
        _ = ε := by field_simp
    simpa using hrem.add hbil
  have htot := (ht1.add ht2).add ht3; rw [zero_add] at htot
  refine htot.congr' (by
    filter_upwards [self_mem_nhdsWithin] with Δt hΔt
    have hsm : Δt⁻¹ • (fderiv ℝ G (uNext Δt) (mrrkDirOp (d Δt) γ)) =
        (Δt ^ 2)⁻¹ • fderiv ℝ G (uNext Δt) (Δt • mrrkDirOp (d Δt) γ) := by
      have hne0 : Δt ≠ 0 := hΔt; rw [map_smul, smul_smul]; congr 1; field_simp
    rw [hsm, ← smul_add, ← smul_add]
    simp only [mrrkDivDiffEuc_apply, mrrkDivDiff_apply, mrrkStepUpdate_apply, mrrkDirOp_apply]
    congr 1; abel)

/-- The `Δt → 0` divided-difference limit vanishes at `0` with Fréchet derivative `B`
(`body.tex:207-208`). -/
theorem hasFDerivAt_mrrkDivDiffLimit_zero {E W : Type*} {ℓ : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] (G : E → W) (u₀ : E)
    (D₀ : Euc ℓ →L[ℝ] E) (B : Euc ℓ →L[ℝ] W) :
    (B 0 + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ (D₀ 0) (D₀ 0) = 0) ∧
    HasFDerivAt (fun γ ↦ B γ + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) u₀ (D₀ γ) (D₀ γ)) B 0 := by
  refine ⟨by simp, ?_⟩
  have hq := (((fderiv ℝ (fderiv ℝ G) u₀).isBoundedBilinearMap.hasFDerivAt (D₀ 0, D₀ 0)).comp 0
    (D₀.hasFDerivAt.prodMk D₀.hasFDerivAt)).const_smul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ G) u₀).isBoundedBilinearMap.deriv
    (D₀ 0, D₀ 0)).comp (D₀.prod D₀) = 0 by ext1 v; simp] at hq
  simpa [Pi.add_def] using B.hasFDerivAt.add hq

end ExistenceTheory

end Papers.arxiv_2302_05235
