module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalTaylorPart1

import Mathlib.Topology.Compactness.Compact

/-!
# Local Non-Homogeneous Commutator Estimates and Eight-Box Loops (`th:main_loc`)

Provides trajectory estimates (`quasiDistB_trajZ3_le`, `dist_trajZ3_le`), flow-linearity lemmas
(`YBDeriv_ZBDeriv_eq_sum`, `ZBDeriv_B22_eq_sum`), local directional tail bounds (`loop_YB_tail_loc`,
`loop_ZB_tail_loc`), and the eight-box Taylor polynomial approximation (`commutator_I8_bound_loc`)
for Section 5 of `arXiv:2309.16350v2` under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 5 (`eq:commutator2`, `th:main_loc`): commutator loop estimates feeding into
    `step_XBi_of_IH_loc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Flow Linearity, Trajectory Bounds, and Iterated Directional Helpers -/

private lemma tsum_pow_div_factorial_le_exp_comm {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x :=
  Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
      (fun _ _ _ ↦ by positivity)).trans (Real.sum_le_exp_of_nonneg hx _)

/-- Uniform bound $\|(R_{w,\tau})_1\| \le e^{\|B\|}$ on the spatial remainder series
component for $\|w\| = 1$ and $0 \le \tau \le 1$. -/
theorem norm_remainderSeries_fst_le {B : BlockDrift d} {θ τ : ℝ} (hθ : 0 < θ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) {w : VecSpace d} (hw : ‖w‖ = 1) :
    ‖(remainderSeries B θ w τ).1‖ ≤ Real.exp ‖B.toCLM‖ := by
  have hsum : Summable (fun n : ℕ ↦ ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖B.toCLM‖).comp_injective fun _ _ h ↦ Nat.add_right_cancel h
  have hterm : ∀ n : ℕ, ‖(((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
      ((B.toCLM ^ (n + 2)) ((0 : VecSpace d), w))‖ ≤
      ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg hτ0 _)]
    have hBp : ‖(B.toCLM ^ (n + 2)) ((0 : VecSpace d), w)‖ ≤ ‖B.toCLM‖ ^ (n + 2) := by
      have hw1 : ‖((0 : VecSpace d), w)‖ ≤ 1 := by
        simp only [Prod.norm_mk, norm_zero, hw, max_eq_right zero_le_one, le_rfl]
      exact ((B.toCLM ^ (n + 2)).le_opNorm _).trans
        (((mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)).trans_eq (mul_one _)).trans
          (norm_pow_le' B.toCLM (by omega)))
    exact (mul_le_mul (div_le_div_of_nonneg_right (Real.rpow_le_one hτ0 hτ1 (by positivity))
      (by positivity)) hBp (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum_norm := Summable.of_norm_bounded hsum hterm
  rw [remainderSeries_def]
  have htail_le :
      (∑' n : ℕ, ‖(((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
        ((B.toCLM ^ (n + 2)) ((0 : VecSpace d), w))‖) ≤
      ∑' n : ℕ, ‖B.toCLM‖ ^ (n + 2) / ((n + 2).factorial : ℝ) :=
    hsum_norm.norm.tsum_le_tsum hterm hsum
  refine (norm_fst_le _).trans ((norm_tsum_le_tsum_norm hsum_norm.norm).trans (htail_le.trans ?_))
  have hs := (Real.summable_pow_div_factorial ‖B.toCLM‖).sum_add_tsum_nat_add 2
  have hnn : 0 ≤ ∑ k ∈ Finset.range 2, ‖B.toCLM‖ ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [tsum_pow_div_factorial_le_exp_comm (norm_nonneg B.toCLM)]

private lemma YBDeriv_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    Set.EqOn (YBDeriv B f) (YBDeriv B g) Ω := fun z hz ↦ by
  have hcont : Continuous fun r : ℝ ↦ expYB B r z :=
    (continuous_expYB B).comp (continuous_id.prodMk continuous_const)
  have hev : (fun r : ℝ ↦ f (expYB B r z)) =ᶠ[𝓝 0] fun r : ℝ ↦ g (expYB B r z) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by simpa [expYB_zero] using hΩ.mem_nhds hz)] with r hr
    exact hfg hr
  rw [YBDeriv_def, YBDeriv_def]; exact hev.deriv_eq

private lemma YBDeriv_lincomb_sum {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (f : Fin d → KolmogorovGroup B.toCLM → ℝ) (c : Fin d → ℝ)
    (hd : ∀ i : Fin d, ∀ z ∈ Ω, YBDifferentiableAt B (f i) z)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    YBDeriv B (∑ i : Fin d, c i • f i) z = ∑ i : Fin d, c i * YBDeriv B (f i) z := by
  suffices h : ∀ s : Finset (Fin d),
      YBDifferentiableAt B (∑ i ∈ s, c i • f i) z ∧
      YBDeriv B (∑ i ∈ s, c i • f i) z = ∑ i ∈ s, c i * YBDeriv B (f i) z from
    (h Finset.univ).2
  intro s; induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨(yBDifferentiableAt_def B _ z).mpr (by simp),
      by rw [YBDeriv_def]; simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hda : YBDifferentiableAt B (c a • f a) z :=
      (yBDifferentiableAt_def B _ z).mpr
        (((yBDifferentiableAt_def B _ z).mp (hd a z hz)).const_mul (c a))
    exact ⟨(yBDifferentiableAt_def B _ z).mpr
        (((yBDifferentiableAt_def B _ z).mp hda).add ((yBDifferentiableAt_def B _ z).mp ih.1)),
      (YBDeriv_add hda ih.1).trans (by rw [YBDeriv_smul, ih.2])⟩

/-- Linearity of $Y_B(Z_{B, w} u)(z) = \sum_{i=1}^d w_i Y_B(Z_{B, i} u)(z)$ on open $\Omega$
for $\delta > 1 + \vartheta$. -/
theorem YBDeriv_ZBDeriv_eq_sum {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u)
    (w : VecSpace d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    YBDeriv B (ZBDeriv B w u) z = ∑ i : Fin d, w.ofLp i * YBDeriv B (ZBiDeriv B i u) z := by
  have h1 : 1 < δ := by linarith
  have hZ_eq : Set.EqOn (ZBDeriv B w u) (∑ i : Fin d, w.ofLp i • ZBiDeriv B i u) Ω :=
    fun q hq ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ h1 hu w hq
  rw [YBDeriv_congrOn hΩ hZ_eq hz]
  have hZ_reg := (localStepZBi_of_one_lt hθ h1 hu).2.1
  have hYd : ∀ i : Fin d, ∀ q ∈ Ω, YBDifferentiableAt B (ZBiDeriv B i u) q := fun i q hq ↦
    (yBDifferentiableAt_def B _ q).mpr
      ((localStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_reg i)).1 q hq).differentiableAt
  exact YBDeriv_lincomb_sum (fun i ↦ ZBiDeriv B i u) (fun i ↦ w.ofLp i) hYd hz

/-- Linearity $Z_{B, B_{22} v} u(z) = \sum_{i=1}^d v_i Z_{B, B_{22} e_i} u(z)$ on open $\Omega$
for $\delta > 1$. -/
theorem ZBDeriv_B22_eq_sum {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 < δ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u)
    (v : VecSpace d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    ZBDeriv B (B.B₂₂ v) u z =
      ∑ i : Fin d, v.ofLp i * ZBDeriv B (B.B₂₂ (coordBasis i)) u z := by
  rw [ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hδ hu (B.B₂₂ v) hz]
  have hB22_sum : B.B₂₂ v = ∑ i : Fin d, v.ofLp i • B.B₂₂ (coordBasis i) := by
    calc B.B₂₂ v = B.B₂₂ (∑ i : Fin d, v.ofLp i • coordBasis i) := by rw [sum_coordBasis_repr]
      _ = ∑ i : Fin d, v.ofLp i • B.B₂₂ (coordBasis i) := by rw [map_sum]; simp only [map_smul]
  have hcomp : ∀ k : Fin d, (B.B₂₂ v).ofLp k =
      ∑ i : Fin d, v.ofLp i * (B.B₂₂ (coordBasis i)).ofLp k := fun k ↦ by
    conv_lhs => rw [hB22_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [hcomp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hδ hu (B.B₂₂ (coordBasis i)) hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma trajZ2_eq_comm (B : BlockDrift d) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₂ B w τ z = expZB B w τ z := rfl

private lemma trajZ3_eq_comm (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₃ B θ w τ z = expYB B (τ ^ θ) (trajZ₂ B w τ z) := rfl

/-- Relative time coordinate `(z⁻¹ * trajZ₃ B θ w τ z).t = τ ^ θ`. -/
theorem trajZ3_inv_mul_t (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    (z⁻¹ * trajZ₃ B θ w τ z).t = τ ^ θ := by
  rw [KolmogorovGroup.inv_mul_t, trajZ3_eq_comm, trajZ2_eq_comm]; simp

/-- Relative spatial-velocity coordinate `(z⁻¹ * trajZ₃ B θ w τ z).ξ`. -/
theorem trajZ3_inv_mul_ξ (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    (z⁻¹ * trajZ₃ B θ w τ z).ξ =
      τ • (NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w) := by
  rw [KolmogorovGroup.inv_mul_ξ]
  have ht : (trajZ₃ B θ w τ z).t - z.t = τ ^ θ := by
    rw [trajZ3_eq_comm, trajZ2_eq_comm]; simp
  have hsplit : (trajZ₂ B w τ z).ξ = z.ξ + τ • ((0 : VecSpace d), w) := by
    rw [trajZ2_eq_comm]; ext <;> simp [expZB_ξ]
  rw [ht, trajZ3_eq_comm]; simp only [expYB_ξ, hsplit, map_add, map_smul]; abel

/-- Quasi-distance bound `quasiDistB θ B (trajZ₃ B θ w τ z) z ≤ C_qd * τ` for `0 < τ ≤ 1` and
`‖w‖ = 1`. -/
theorem quasiDistB_trajZ3_le {B : BlockDrift d} {θ τ : ℝ} (hθ : 0 < θ) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) {w : VecSpace d} (hw : ‖w‖ = 1) (z : KolmogorovGroup B.toCLM) :
    quasiDistB θ B (trajZ₃ B θ w τ z) z ≤
      (1 + (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ + 1) ^ (1 / (θ + 1)) +
        (1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖)) * τ := by
  have hτθ0 : 0 ≤ τ ^ θ := Real.rpow_nonneg hτ0.le θ
  have hτθ1 : τ ^ θ ≤ 1 := Real.rpow_le_one hτ0.le hτ1 hθ.le
  have hw1 : ‖((0 : VecSpace d), w)‖ = 1 := by simp [Prod.norm_mk, hw]
  have hexp := norm_exp_smul_sub_le B.toCLM
    (by rwa [abs_of_nonneg hτθ0]) ((0 : VecSpace d), w)
  rw [abs_of_nonneg hτθ0, hw1, mul_one] at hexp
  let M_b : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖
  have hMb : 0 ≤ M_b := by positivity
  have hξ1 : ‖(z⁻¹ * trajZ₃ B θ w τ z).ξ.1‖ ≤ (M_b + 1) * τ ^ (θ + 1) := by
    rw [trajZ3_inv_mul_ξ, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hτ0.le]
    have hfst_sub : ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).1 =
        ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w) -
          ((0 : VecSpace d), w)).1 := by simp
    have hf : ‖((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).1‖ ≤
        (M_b + 1) * τ ^ θ := by
      rw [hfst_sub]
      refine (norm_fst_le _).trans (hexp.trans ?_)
      linarith [hτθ0, show τ ^ θ * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * 1 = M_b * τ ^ θ by
        dsimp [M_b]; ring]
    calc τ * ‖((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).1‖
      _ ≤ τ * ((M_b + 1) * τ ^ θ) := mul_le_mul_of_nonneg_left hf hτ0.le
      _ = (M_b + 1) * τ ^ (θ + 1) := by
        rw [Real.rpow_add hτ0, Real.rpow_one]; ring
  have hξ2 : ‖(z⁻¹ * trajZ₃ B θ w τ z).ξ.2‖ ≤ (1 + M_b) * τ := by
    rw [trajZ3_inv_mul_ξ, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hτ0.le]
    have hnorm : ‖((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).2‖ ≤ 1 + M_b := by
      have h1 : ‖(NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)‖ ≤
          1 + M_b * τ ^ θ := by
        have htri := norm_add_le
          ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w) - ((0 : VecSpace d), w))
          ((0 : VecSpace d), w)
        rw [sub_add_cancel, hw1] at htri; linarith
      exact (norm_snd_le _).trans (h1.trans (by nlinarith))
    exact (mul_le_mul_of_nonneg_left hnorm hτ0.le).trans_eq (mul_comm _ _)
  have ht_pow : |(z⁻¹ * trajZ₃ B θ w τ z).t| ^ (1 / θ) = τ := by
    rw [trajZ3_inv_mul_t, abs_of_pos (Real.rpow_pos_of_pos hτ0 θ),
      ← Real.rpow_mul hτ0.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hx_pow : ‖(z⁻¹ * trajZ₃ B θ w τ z).ξ.1‖ ^ (1 / (θ + 1)) ≤ (M_b + 1) ^ (1 / (θ + 1)) * τ := by
    calc ‖(z⁻¹ * trajZ₃ B θ w τ z).ξ.1‖ ^ (1 / (θ + 1))
      _ ≤ ((M_b + 1) * τ ^ (θ + 1)) ^ (1 / (θ + 1)) :=
        Real.rpow_le_rpow (norm_nonneg _) hξ1 (by positivity)
      _ = (M_b + 1) ^ (1 / (θ + 1)) * τ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτ0.le,
          mul_one_div_cancel (by linarith), Real.rpow_one]
  rw [quasiDistB_eq_add, ht_pow]; linarith

/-- Euclidean product distance bound from `z` to `trajZ₃ B θ w τ z` for `0 < τ ≤ 1` and
`‖w‖ = 1`. -/
theorem dist_trajZ3_le {B : BlockDrift d} {θ τ : ℝ} (hθ : 0 < θ) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) {w : VecSpace d} (hw : ‖w‖ = 1) (z : KolmogorovGroup B.toCLM) :
    dist (z.t, z.ξ) ((trajZ₃ B θ w τ z).t, (trajZ₃ B θ w τ z).ξ) ≤
      (1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (‖z.ξ‖ + 1)) * τ ^ min 1 θ := by
  have hτθ0 : 0 ≤ τ ^ θ := Real.rpow_nonneg hτ0.le θ
  have hτθ1 : τ ^ θ ≤ 1 := Real.rpow_le_one hτ0.le hτ1 hθ.le
  have ht : |(z.t - (trajZ₃ B θ w τ z).t)| ≤ τ ^ min 1 θ := by
    rw [show z.t - (trajZ₃ B θ w τ z).t = -(τ ^ θ) by
        rw [trajZ3_eq_comm, trajZ2_eq_comm]; simp, abs_neg, abs_of_nonneg hτθ0]
    exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (min_le_right 1 θ)
  have hξ_eq : (trajZ₃ B θ w τ z).ξ - z.ξ =
      ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) (z.ξ + ((0 : VecSpace d), τ • w)) -
        (z.ξ + ((0 : VecSpace d), τ • w))) + ((0 : VecSpace d), τ • w) := by
    rw [trajZ3_eq_comm, trajZ2_eq_comm]; simp only [expYB_ξ, expZB_ξ]
    have hp : (z.ξ.1, z.ξ.2 + τ • w) = z.ξ + ((0 : VecSpace d), τ • w) := by ext <;> simp
    rw [hp]; abel
  have hzw : ‖z.ξ + ((0 : VecSpace d), τ • w)‖ ≤ ‖z.ξ‖ + 1 := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0.le, hw, mul_one,
      max_eq_right hτ0.le]; exact hτ1
  have hexp := norm_exp_smul_sub_le B.toCLM (by rwa [abs_of_nonneg hτθ0])
    (z.ξ + ((0 : VecSpace d), τ • w))
  rw [abs_of_nonneg hτθ0] at hexp
  have hξ : dist z.ξ (trajZ₃ B θ w τ z).ξ ≤
      (1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (‖z.ξ‖ + 1)) * τ ^ min 1 θ := by
    rw [dist_eq_norm, norm_sub_rev, hξ_eq]
    have hτm : τ ≤ τ ^ min 1 θ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (min_le_left 1 θ)
    have hτθm : τ ^ θ ≤ τ ^ min 1 θ := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (min_le_right 1 θ)
    have hzw_bd : τ ^ θ * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z.ξ + ((0 : VecSpace d), τ • w)‖ ≤
        ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (‖z.ξ‖ + 1) * τ ^ min 1 θ := by
      have h1 : ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z.ξ + ((0 : VecSpace d), τ • w)‖ ≤
          ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (‖z.ξ‖ + 1) := by gcongr
      calc τ ^ θ * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z.ξ + ((0 : VecSpace d), τ • w)‖
        _ = (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * ‖z.ξ + ((0 : VecSpace d), τ • w)‖) * τ ^ θ := by ring
        _ ≤ (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (‖z.ξ‖ + 1)) * τ ^ min 1 θ :=
          mul_le_mul h1 hτθm hτθ0 (by positivity)
    have hw_bd : ‖((0 : VecSpace d), τ • w)‖ ≤ τ ^ min 1 θ := by
      rw [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hτ0.le, hw, mul_one,
        max_eq_right hτ0.le]; exact hτm
    exact (norm_add_le _ _).trans (by linarith)
  rw [Prod.dist_eq, Real.dist_eq]
  exact max_le (ht.trans (le_mul_of_one_le_left (by positivity) (by
    linarith [mul_nonneg (mul_nonneg (norm_nonneg B.toCLM) (Real.exp_nonneg ‖B.toCLM‖))
      (by linarith [norm_nonneg z.ξ] : 0 ≤ ‖z.ξ‖ + 1)]))) hξ

/-- Iterated local $Y_B$-regularity and homogeneous/inhomogeneous bounds on compact `K`. -/
theorem iterYB_reg_norm_loc {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    {θ a : ℝ} (hθ : 0 < θ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ a u) {j : ℕ} (hj : θ * (j : ℝ) < a) :
    InLocalIntrinsicHolder B Ω θ (a - θ * (j : ℝ)) (iterYBDeriv B j u) ∧
      localIntrinsicHolderSeminorm B Ω K θ (a - θ * (j : ℝ)) (iterYBDeriv B j u) ≤
        localIntrinsicHolderSeminorm B Ω K θ a u ∧
      localInhomogeneousNorm B Ω K θ (a - θ * (j : ℝ)) (iterYBDeriv B j u) ≤
        localInhomogeneousNorm B Ω K θ a u := by
  have h := localIterYExists_of_inLocalIntrinsicHolder hθ hu hj
  exact ⟨h.2.1, h.2.2.1 K, h.2.2.2 K⟩

/-- Iterated local directional $Z_{B, w}$-regularity and homogeneous/inhomogeneous bounds on
compact nonempty `K ⊆ Ω` for `‖w‖ = 1`. -/
theorem iterZBDir_reg_norm_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ a : ℝ} (hθ : 0 < θ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ a u) {w : VecSpace d} (hw : ‖w‖ = 1) {k : ℕ}
    (hk : (k : ℝ) < a) :
    InLocalIntrinsicHolder B Ω θ (a - (k : ℝ)) (iterZBDeriv B w k u) ∧
      localIntrinsicHolderSeminorm B Ω K θ (a - (k : ℝ)) (iterZBDeriv B w k u) ≤
        (Real.sqrt d) ^ k * localIntrinsicHolderSeminorm B Ω K θ a u ∧
      localInhomogeneousNorm B Ω K θ (a - (k : ℝ)) (iterZBDeriv B w k u) ≤
        (Real.sqrt d) ^ k * localInhomogeneousNorm B Ω K θ a u := by
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  obtain ⟨_, hγ0, _, ha_eq⟩ := ceil_decomp_loc ha0 zero_lt_one
  simp only [div_one, one_mul] at hγ0 ha_eq
  have hk_lt : k < Nat.ceil a := by
    by_contra hle; push Not at hle
    have := Nat.le_ceil a; have : (Nat.ceil a : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle; linarith
  have hk_le : k ≤ Nat.ceil a - 1 := by
    have := Nat.ceil_pos.mpr ha0; omega
  have hsub : ((Nat.ceil a - 1 - k : ℕ) : ℝ) + (a - ((Nat.ceil a - 1 : ℕ) : ℝ)) = a - (k : ℝ) := by
    rw [Nat.cast_sub hk_le]; ring
  have hr := localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγ0 (ha_eq.symm ▸ hu) w hk_le
  have hs := localIterZBDeriv_seminorm_le hB hΩ hK hKne hKΩ hθ hγ0 (ha_eq.symm ▸ hu) w hk_le
  have hn := localIterZBDeriv_norm_le hB hΩ hK hKne hKΩ hθ hγ0 (ha_eq.symm ▸ hu) w hk_le
  have hSw : (∑ i : Fin d, |w.ofLp i|) ^ k ≤ (Real.sqrt d) ^ k :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      ((sum_abs_ofLp_le_sqrt_mul_norm w).trans_eq (by rw [hw, mul_one])) k
  rw [hsub] at hr hs hn; rw [ha_eq] at hs hn
  exact ⟨hr, hs.trans (mul_le_mul_of_nonneg_right hSw
      (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)),
    hn.trans (mul_le_mul_of_nonneg_right hSw (localInhomogeneousNorm_nonneg _ _ _ _ _ _))⟩

/-! ### 2. Local Non-Homogeneous Eight-Box Commutator Estimate (`commutator_I8_bound_loc`) -/

private def loopJY_loc (θ δ : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j)

private def loopKZ_loc (δ : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k)

private def loopSjk_loc (θ δ : ℝ) : Finset (ℕ × ℕ) :=
  (loopJY_loc θ δ ×ˢ loopKZ_loc δ).filter (fun p ↦ θ * (p.1 : ℝ) + (p.2 : ℝ) < δ)

private lemma loopSjk_loc_mem_pos {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ) :
    (1, 1) ∈ loopSjk_loc θ δ ∧
    (∀ p ∈ loopSjk_loc θ δ, 0 < δ - (θ * (p.1 : ℝ) + (p.2 : ℝ)) ∧
      δ - (θ * (p.1 : ℝ) + (p.2 : ℝ)) ≤ δ - (1 + θ) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) := by
  have h1J : 1 ∈ loopJY_loc θ δ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one, one_lt_div hθ]; linarith)), le_rfl⟩
  have h1K : 1 ∈ loopKZ_loc δ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith)), le_rfl⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1J, h1K⟩, by push_cast; linarith⟩,
    fun p hp ↦ ?_⟩
  obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
  have hp1 : 1 ≤ p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
  have hp2 : 1 ≤ p.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
  have hp1_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
  have hp2_r : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
  exact ⟨sub_pos.mpr hlt, by nlinarith, hp1, hp2⟩

private lemma one_le_multiNorm_of_ne_loc {γ : Fin d → ℕ} (hγ : γ ≠ 0) :
    (1 : ℝ) ≤ (multiNorm γ : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, γ m ≠ 0 := by by_contra ha; push Not at ha; exact hγ (funext ha)
  exact_mod_cast (by
    rw [multiNorm_apply]
    exact (Nat.one_le_iff_ne_zero.mpr hm).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)))

/-- Regularity and inhomogeneous-norm bound for commutator differences
`iterZBDeriv B w p.2 (iterYBDeriv B p.1 u) - iterYBDeriv B p.1 (iterZBDeriv B w p.2 u)`
over index pairs `(p.1, p.2)` with `1 ≤ p.1`, `1 ≤ p.2`, and `θ * p.1 + p.2 < δ`. -/
theorem commutator_diff_reg_norm_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₂ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₂ : IsCompact K₂)
    (hK₂ne : K₂.Nonempty) (hK₂Ω : K₂ ⊆ Ω) {θ δ : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u)
    {w : VecSpace d} (hw : ‖w‖ = 1) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hlt : θ * (p₁ : ℝ) + (p₂ : ℝ) < δ) :
    InLocalIntrinsicHolder B Ω θ (δ - (θ * (p₁ : ℝ) + (p₂ : ℝ)))
        (iterZBDeriv B w p₂ (iterYBDeriv B p₁ u) - iterYBDeriv B p₁ (iterZBDeriv B w p₂ u)) ∧
      localInhomogeneousNorm B Ω K₂ θ (δ - (θ * (p₁ : ℝ) + (p₂ : ℝ)))
          (iterZBDeriv B w p₂ (iterYBDeriv B p₁ u) - iterYBDeriv B p₁ (iterZBDeriv B w p₂ u)) ≤
        2 * (Real.sqrt d) ^ p₂ * localInhomogeneousNorm B Ω K₂ θ δ u := by
  have hp1_pos : θ * (p₁ : ℝ) < δ := by
    have : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂
    linarith
  have hp2_pos : (p₂ : ℝ) < δ := by
    have : 0 ≤ θ * (p₁ : ℝ) := by positivity
    linarith
  obtain ⟨hY_reg, _, hY_norm⟩ := iterYB_reg_norm_loc (K := K₂) hθ hu hp1_pos
  obtain ⟨hZY_reg, _, hZY_norm⟩ := iterZBDir_reg_norm_loc hB hΩ hK₂ hK₂ne hK₂Ω hθ hY_reg hw
    (by linarith : (p₂ : ℝ) < δ - θ * (p₁ : ℝ))
  obtain ⟨hZ_reg, _, hZ_norm⟩ := iterZBDir_reg_norm_loc hB hΩ hK₂ hK₂ne hK₂Ω hθ hu hw hp2_pos
  obtain ⟨hYZ_reg, _, hYZ_norm⟩ := iterYB_reg_norm_loc (K := K₂) hθ hZ_reg
    (by linarith : θ * (p₁ : ℝ) < δ - (p₂ : ℝ))
  rw [show δ - θ * (p₁ : ℝ) - (p₂ : ℝ) = δ - (θ * (p₁ : ℝ) + (p₂ : ℝ)) by ring] at hZY_reg hZY_norm
  rw [show δ - (p₂ : ℝ) - θ * (p₁ : ℝ) = δ - (θ * (p₁ : ℝ) + (p₂ : ℝ)) by ring] at hYZ_reg hYZ_norm
  refine ⟨inLocalIntrinsicHolder_sub hΩ hZY_reg hYZ_reg, ?_⟩
  have hadd := localInhomogeneousNorm_add_le hB hΩ hK₂ hK₂ne hK₂Ω hZY_reg
    (inLocalIntrinsicHolder_smul hΩ (-1) hYZ_reg)
  rw [localInhomogeneousNorm_smul hB hΩ hK₂ hK₂ne hK₂Ω (-1) hYZ_reg, abs_neg, abs_one,
    one_mul] at hadd
  have h1 : localInhomogeneousNorm B Ω K₂ θ (δ - (θ * (p₁ : ℝ) + (p₂ : ℝ)))
      (iterZBDeriv B w p₂ (iterYBDeriv B p₁ u)) ≤
      (Real.sqrt d) ^ p₂ * localInhomogeneousNorm B Ω K₂ θ δ u :=
    hZY_norm.trans (mul_le_mul_of_nonneg_left hY_norm (pow_nonneg (Real.sqrt_nonneg d) _))
  have h2 : localInhomogeneousNorm B Ω K₂ θ (δ - (θ * (p₁ : ℝ) + (p₂ : ℝ)))
      (iterYBDeriv B p₁ (iterZBDeriv B w p₂ u)) ≤
      (Real.sqrt d) ^ p₂ * localInhomogeneousNorm B Ω K₂ θ δ u :=
    hYZ_norm.trans hZ_norm
  have hsub : iterZBDeriv B w p₂ (iterYBDeriv B p₁ u) +
      (-1 : ℝ) • iterYBDeriv B p₁ (iterZBDeriv B w p₂ u) =
      iterZBDeriv B w p₂ (iterYBDeriv B p₁ u) - iterYBDeriv B p₁ (iterZBDeriv B w p₂ u) :=
    funext fun q ↦ by simp [sub_eq_add_neg]
  rw [hsub] at hadd
  exact hadd.trans (by linarith)

/-- Local eight-box Taylor polynomial approximation `I₈` matching
`τ^(1 + θ) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)` up to
`O(τ ^ (1 + θ + min 1 θ))` uniformly in `‖w‖ = 1` and `0 < τ ≤ 1`. -/
theorem commutator_I8_bound_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₂ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₂ : IsCompact K₂)
    (hK₂Ω : K₂ ⊆ Ω) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a f → LocalPart1Qual B Ω θ a f) ∧
      (∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
        ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
          localInhomogeneousNorm B Ω K₂ θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ f) ≤
            C_γ * localInhomogeneousNorm B Ω K₂ θ a f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ K₂) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ (w : VecSpace d) (τ : ℝ), ‖w‖ = 1 → 0 < τ → τ ≤ 1 →
      let z₃ : KolmogorovGroup B.toCLM := trajZ₃ B θ w τ z
      let αp : ℕ × ℕ → ℝ := fun p ↦ δ - (θ * (p.1 : ℝ) + (p.2 : ℝ))
      let vp : ℕ × ℕ → KolmogorovGroup B.toCLM → ℝ :=
        fun p ↦ iterZBDeriv B w p.2 (iterYBDeriv B p.1 u) -
          iterYBDeriv B p.1 (iterZBDeriv B w p.2 u)
      let S_jk : Finset (ℕ × ℕ) :=
        (((Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j)) ×ˢ
          ((Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k))).filter
            (fun p ↦ θ * (p.1 : ℝ) + (p.2 : ℝ) < δ)
      let I₈ : ℝ := ∑ p ∈ S_jk, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
        ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * intrinsicTaylorPolyB B θ (αp p) (vp p) z z₃
      |I₈ - (τ ^ (1 + θ)) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)| ≤
        C_b * τ ^ (1 + θ + min 1 θ) := by
  have hK₂ne : K₂.Nonempty := ⟨z, hz⟩
  let αp : ℕ × ℕ → ℝ := fun p ↦ δ - (θ * (p.1 : ℝ) + (p.2 : ℝ))
  let vp : VecSpace d → ℕ × ℕ → KolmogorovGroup B.toCLM → ℝ := fun w p ↦
    iterZBDeriv B w p.2 (iterYBDeriv B p.1 u) - iterYBDeriv B p.1 (iterZBDeriv B w p.2 u)
  obtain ⟨h11_mem, hS_pos⟩ := loopSjk_loc_mem_pos hθ hδ
  let S_jk := loopSjk_loc θ δ
  have hvp_reg : ∀ w : VecSpace d, ‖w‖ = 1 → ∀ p ∈ S_jk,
      InLocalIntrinsicHolder B Ω θ (αp p) (vp w p) ∧
      localInhomogeneousNorm B Ω K₂ θ (αp p) (vp w p) ≤
        2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u := fun w hw p hp ↦
    commutator_diff_reg_norm_loc hB hΩ hK₂ hK₂ne hK₂Ω hθ hu hw (hS_pos p hp).2.2.1
      (hS_pos p hp).2.2.2 (Finset.mem_filter.mp hp).2
  let CX_fun : (ℕ × ℕ) → (Fin d → ℕ) → ℝ := fun p γ' ↦
    if hp : p ∈ S_jk then
      if hγ' : (1 + θ) * (multiNorm γ' : ℝ) < αp p then
        Classical.choose ((hIH (hS_pos p hp).1 (hS_pos p hp).2.1).2 γ' hγ')
      else 1
    else 1
  have hcx_nn : ∀ p γ', 0 ≤ CX_fun p γ' := fun p γ' ↦ by
    dsimp [CX_fun]
    by_cases hp : p ∈ S_jk
    · rw [dite_eq_left hp]
      by_cases hγ' : (1 + θ) * (multiNorm γ' : ℝ) < αp p
      · rw [dite_eq_left hγ']
        exact le_trans zero_le_one
          (Classical.choose_spec ((hIH (hS_pos p hp).1 (hS_pos p hp).2.1).2 γ' hγ')).1
      · rw [dite_eq_right hγ']; exact zero_le_one
    · rw [dite_eq_right hp]; exact zero_le_one
  have hderiv_bd : ∀ (p : ℕ × ℕ) (k' : ℕ) (γ' β' : Fin d → ℕ),
      p ∈ S_jk → homDeg θ k' γ' β' < αp p →
      ∀ (w : VecSpace d), ‖w‖ = 1 →
        |mixedDerivB B k' γ' β' (vp w p) z| ≤
          CX_fun p γ' * (2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u) := by
    intro p k' γ' β' hp hdeg w hw
    have hγ' : (1 + θ) * (multiNorm γ' : ℝ) < αp p := by
      have : 0 ≤ θ * (k' : ℝ) := by positivity
      have : 0 ≤ (multiNorm β' : ℝ) := Nat.cast_nonneg _
      rw [homDeg_apply] at hdeg; linarith
    obtain ⟨hvp_in, hvp_norm⟩ := hvp_reg w hw p hp
    have hpart_γ' := (hIH (hS_pos p hp).1 (hS_pos p hp).2.1).2 γ' hγ'
    have hCγ_spec := Classical.choose_spec hpart_γ'
    have hCX_eq : CX_fun p γ' = Classical.choose hpart_γ' := by
      dsimp [CX_fun]; rw [dite_eq_left hp, dite_eq_left hγ']
    have hpx_reg : InLocalIntrinsicHolder B Ω θ (αp p - (1 + θ) * (multiNorm γ' : ℝ))
        (partialXB B γ' (vp w p)) := by
      have hp1 := ((localPart1Qual_iff B Ω θ (αp p) (vp w p)).mp
        ((hIH (hS_pos p hp).1 (hS_pos p hp).2.1).1 hvp_in) 0 γ' 0
          (by simpa [homDeg_apply, multiNorm_apply] using hγ')).2
      have hmd0 : mixedDerivB B 0 γ' 0 (vp w p) = partialXB B γ' (vp w p) := by
        ext q; simp [mixedDerivB_apply, partialVB_zero_idx]
      have hdeg0 : homDeg θ 0 γ' 0 = (1 + θ) * (multiNorm γ' : ℝ) := by
        simp [homDeg_apply, multiNorm_apply]
      rwa [hmd0, hdeg0] at hp1
    have hβ' : (multiNorm β' : ℝ) < αp p - (1 + θ) * (multiNorm γ' : ℝ) := by
      have : 0 ≤ θ * (k' : ℝ) := by positivity
      rw [homDeg_apply] at hdeg; linarith
    have hpv := localPartialVExists_of_inLocalIntrinsicHolder hθ hpx_reg hβ'
    have hk' : θ * (k' : ℝ) < αp p - (1 + θ) * (multiNorm γ' : ℝ) - (multiNorm β' : ℝ) := by
      rw [homDeg_apply] at hdeg; linarith
    have hpy := localIterYExists_of_inLocalIntrinsicHolder hθ hpv.2.1 hk'
    have heq_rem : αp p - (1 + θ) * (multiNorm γ' : ℝ) - (multiNorm β' : ℝ) - θ * (k' : ℝ) =
        αp p - homDeg θ k' γ' β' := by rw [homDeg_apply]; ring
    have hmd_reg : InLocalIntrinsicHolder B Ω θ (αp p - homDeg θ k' γ' β')
        (mixedDerivB B k' γ' β' (vp w p)) := by
      rw [show mixedDerivB B k' γ' β' (vp w p) =
          iterYBDeriv B k' (partialVB B β' (partialXB B γ' (vp w p))) from
            funext fun q ↦ mixedDerivB_apply B k' γ' β' (vp w p) q]
      exact heq_rem ▸ hpy.2.1
    have hmd_cont : ContinuousOn (mixedDerivB B k' γ' β' (vp w p)) Ω :=
      continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hdeg) hmd_reg
    have hmd_abs : |mixedDerivB B k' γ' β' (vp w p) z| ≤
        localInhomogeneousNorm B Ω K₂ θ (αp p - homDeg θ k' γ' β')
          (mixedDerivB B k' γ' β' (vp w p)) :=
      abs_le_localInhomogeneousNorm hK₂ hθ (sub_pos.mpr hdeg) (hmd_cont.mono hK₂Ω) hz
    have hmd_norm : localInhomogeneousNorm B Ω K₂ θ (αp p - homDeg θ k' γ' β')
        (mixedDerivB B k' γ' β' (vp w p)) ≤
        CX_fun p γ' * (2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u) := by
      rw [show mixedDerivB B k' γ' β' (vp w p) =
          iterYBDeriv B k' (partialVB B β' (partialXB B γ' (vp w p))) from
            funext fun q ↦ mixedDerivB_apply B k' γ' β' (vp w p) q, ← heq_rem]
      calc localInhomogeneousNorm B Ω K₂ θ _ (iterYBDeriv B k' _)
        _ ≤ localInhomogeneousNorm B Ω K₂ θ _ (partialVB B β' _) := hpy.2.2.2 K₂
        _ ≤ localInhomogeneousNorm B Ω K₂ θ _ (partialXB B γ' (vp w p)) := hpv.2.2.2 K₂
        _ ≤ Classical.choose hpart_γ' * localInhomogeneousNorm B Ω K₂ θ (αp p) (vp w p) :=
          hCγ_spec.2 hvp_in
        _ ≤ CX_fun p γ' * (2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u) := by
          rw [hCX_eq]
          exact mul_le_mul_of_nonneg_left hvp_norm (le_trans zero_le_one hCγ_spec.1)
    exact hmd_abs.trans hmd_norm
  let M₁ : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ + 1
  let M₂ : ℝ := 1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖
  let Sk : ℝ → Finset ℕ := fun r ↦ Finset.range (Nat.floor (r / θ) + 1)
  let Sγ : ℝ → Finset (Fin d → ℕ) := fun r ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.floor (r / (1 + θ)) + 1)
  let Sβ : ℝ → Finset (Fin d → ℕ) := fun r ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.floor r + 1)
  let coeffTerm : (ℕ × ℕ) → ℕ → (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun p k' γ' β' ↦
    if homDeg θ k' γ' β' < αp p then
      (CX_fun p γ' * (2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u) *
        M₁ ^ (multiNorm γ') * M₂ ^ (multiNorm β')) /
      ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) * (k'.factorial : ℝ) *
        (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))
    else 0
  let remB₁ : ℝ := ∑ p ∈ S_jk.erase (1, 1),
    ∑ k' ∈ Sk (αp p), ∑ γ' ∈ Sγ (αp p), ∑ β' ∈ Sβ (αp p), coeffTerm p k' γ' β'
  let remB₂ : ℝ := ∑ k' ∈ (Sk (αp (1, 1))).erase 0,
    ∑ γ' ∈ Sγ (αp (1, 1)), ∑ β' ∈ Sβ (αp (1, 1)), coeffTerm (1, 1) k' γ' β'
  let remB₃ : ℝ := ∑ γ' ∈ (Sγ (αp (1, 1))).erase 0,
    ∑ β' ∈ Sβ (αp (1, 1)), coeffTerm (1, 1) 0 γ' β'
  let remB₄ : ℝ := ∑ β' ∈ (Sβ (αp (1, 1))).erase 0, coeffTerm (1, 1) 0 0 β'
  have hcoeff_nn : ∀ p k' γ' β', 0 ≤ coeffTerm p k' γ' β' := fun p k' γ' β' ↦ by
    dsimp [coeffTerm]; split_ifs
    · have hcx := hcx_nn p γ'
      have := localInhomogeneousNorm_nonneg B Ω K₂ θ δ u
      positivity
    · rfl
  have hCb_nn : 0 ≤ remB₁ + remB₂ + remB₃ + remB₄ := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
      repeat' (refine Finset.sum_nonneg fun _ _ ↦ ?_)
    all_goals exact hcoeff_nn ..
  refine ⟨remB₁ + remB₂ + remB₃ + remB₄, hCb_nn, fun w τ hw hτ_pos hτ_le ↦ ?_⟩
  dsimp only
  let z₃ : KolmogorovGroup B.toCLM := trajZ₃ B θ w τ z
  let I₈ : ℝ := ∑ p ∈ S_jk, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
    ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * intrinsicTaylorPolyB B θ (αp p) (vp w p) z z₃
  have hτθ_rpow : ∀ p : ℝ, (τ ^ θ) ^ p = τ ^ (θ * p) := fun p ↦ (Real.rpow_mul hτ_pos.le θ p).symm
  have hτθ0 : 0 ≤ τ ^ θ := Real.rpow_nonneg hτ_pos.le θ
  have hτθ1 : τ ^ θ ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_le hθ.le
  have hw1 : ‖((0 : VecSpace d), w)‖ = 1 := by simp [Prod.norm_mk, hw]
  have hexp := norm_exp_smul_sub_le B.toCLM (by rwa [abs_of_nonneg hτθ0]) ((0 : VecSpace d), w)
  rw [abs_of_nonneg hτθ0, hw1, mul_one] at hexp
  have hz₃t : (z⁻¹ * z₃).t = τ ^ θ := trajZ3_inv_mul_t B θ w τ z
  have hx_norm : ‖(z⁻¹ * z₃).ξ.1‖ ≤ M₁ * τ ^ (1 + θ) := by
    rw [trajZ3_inv_mul_ξ, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hfst_sub : ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).1 =
        ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w) -
          ((0 : VecSpace d), w)).1 := by simp
    have hf : ‖((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).1‖ ≤ M₁ * τ ^ θ := by
      rw [hfst_sub]
      refine (norm_fst_le _).trans (hexp.trans ?_)
      linarith [hτθ0, show τ ^ θ * ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * 1 + 1 * τ ^ θ = M₁ * τ ^ θ by
        dsimp [M₁]; ring]
    calc τ * ‖((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).1‖
      _ ≤ τ * (M₁ * τ ^ θ) := mul_le_mul_of_nonneg_left hf hτ_pos.le
      _ = M₁ * τ ^ (1 + θ) := by
        rw [Real.rpow_add hτ_pos, Real.rpow_one]; ring
  have hv_norm : ‖(z⁻¹ * z₃).ξ.2‖ ≤ M₂ * τ := by
    rw [trajZ3_inv_mul_ξ, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hnorm : ‖((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)).2‖ ≤ M₂ := by
      have h1 : ‖(NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w)‖ ≤
          1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * τ ^ θ := by
        have htri := norm_add_le
          ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) ((0 : VecSpace d), w) - ((0 : VecSpace d), w))
          ((0 : VecSpace d), w)
        rw [sub_add_cancel, hw1] at htri; linarith
      have h2 : ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * τ ^ θ ≤ ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ :=
        mul_le_of_le_one_right (by positivity) hτθ1
      exact (norm_snd_le _).trans (h1.trans (by dsimp [M₂]; linarith))
    exact (mul_le_mul_of_nonneg_left hnorm hτ_pos.le).trans_eq (mul_comm _ _)
  let term : (ℕ × ℕ) → ℕ → (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun p k' γ' β' ↦
    ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) * ((-τ) ^ p.2 / (p.2.factorial : ℝ)) *
      (if homDeg θ k' γ' β' < αp p then (mixedDerivB B k' γ' β' (vp w p) z /
        ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))) *
          (z⁻¹ * z₃).t ^ k' * multiPow (z⁻¹ * z₃).ξ.1 γ' * multiPow (z⁻¹ * z₃).ξ.2 β' else 0)
  have hterm_bd : ∀ (p : ℕ × ℕ), p ∈ S_jk → ∀ (k' : ℕ) (γ' β' : Fin d → ℕ), 1 + θ + min 1 θ ≤
      θ * (p.1 : ℝ) + (p.2 : ℝ) + θ * (k' : ℝ) + (1 + θ) * (multiNorm γ' : ℝ) +
        (multiNorm β' : ℝ) →
      |term p k' γ' β'| ≤ coeffTerm p k' γ' β' * τ ^ (1 + θ + min 1 θ) := by
    intro p hp k' γ' β' hdeg_ge; dsimp only [term, coeffTerm]
    by_cases hlt : homDeg θ k' γ' β' < αp p
    · simp only [hlt, ↓reduceIte]
      have hmp_x : |multiPow (z⁻¹ * z₃).ξ.1 γ'| ≤
          M₁ ^ (multiNorm γ') * τ ^ ((1 + θ) * (multiNorm γ' : ℝ)) := by
        calc |multiPow (z⁻¹ * z₃).ξ.1 γ'|
          _ ≤ ‖(z⁻¹ * z₃).ξ.1‖ ^ multiNorm γ' := abs_multiPow_le _ γ'
          _ ≤ (M₁ * τ ^ (1 + θ)) ^ multiNorm γ' := pow_le_pow_left₀ (norm_nonneg _) hx_norm _
          _ = M₁ ^ multiNorm γ' * τ ^ ((1 + θ) * (multiNorm γ' : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (τ ^ (1 + θ)), ← Real.rpow_mul hτ_pos.le]
      have hmp_v : |multiPow (z⁻¹ * z₃).ξ.2 β'| ≤ M₂ ^ (multiNorm β') * τ ^ (multiNorm β' : ℝ) := by
        calc |multiPow (z⁻¹ * z₃).ξ.2 β'|
          _ ≤ ‖(z⁻¹ * z₃).ξ.2‖ ^ multiNorm β' := abs_multiPow_le _ β'
          _ ≤ (M₂ * τ) ^ multiNorm β' := pow_le_pow_left₀ (norm_nonneg _) hv_norm _
          _ = M₂ ^ multiNorm β' * τ ^ (multiNorm β' : ℝ) := by rw [mul_pow, Real.rpow_natCast]
      have hmd_bd := hderiv_bd p k' γ' β' hp hlt w hw
      have hτ_deg := Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le hdeg_ge
      have ht_pow : |(z⁻¹ * z₃).t| ^ k' = (τ ^ θ) ^ k' := by
        rw [hz₃t, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ)]
      have hcx := hcx_nn p γ'
      have hnorm_nn := localInhomogeneousNorm_nonneg B Ω K₂ θ δ u
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ),
        abs_of_pos hτ_pos, Nat.abs_cast]
      rw [ht_pow]
      have hden_pos : 0 < ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) *
          (multiFactorial β' : ℝ)) := by
        have h1 : (0 : ℝ) < (k'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k'
        have h2 : (0 : ℝ) < (multiFactorial γ' : ℝ) := by
          rw [multiFactorial_apply]
          exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (γ' i)
        have h3 : (0 : ℝ) < (multiFactorial β' : ℝ) := by
          rw [multiFactorial_apply]
          exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (β' i)
        positivity
      calc ((τ ^ θ) ^ p.1 / (p.1.factorial : ℝ)) * (τ ^ p.2 / (p.2.factorial : ℝ)) *
            ((|mixedDerivB B k' γ' β' (vp w p) z| /
              ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))) *
              (τ ^ θ) ^ k' * |multiPow (z⁻¹ * z₃).ξ.1 γ'| * |multiPow (z⁻¹ * z₃).ξ.2 β'|)
        _ ≤ ((τ ^ θ) ^ p.1 / (p.1.factorial : ℝ)) * (τ ^ p.2 / (p.2.factorial : ℝ)) *
              (((CX_fun p γ' * (2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u)) /
                ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))) *
                (τ ^ θ) ^ k' * (M₁ ^ multiNorm γ' * τ ^ ((1 + θ) * (multiNorm γ' : ℝ))) *
                (M₂ ^ multiNorm β' * τ ^ (multiNorm β' : ℝ))) := by gcongr
        _ = ((CX_fun p γ' * (2 * (Real.sqrt d) ^ p.2 * localInhomogeneousNorm B Ω K₂ θ δ u) *
              M₁ ^ multiNorm γ' * M₂ ^ multiNorm β') /
              ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) * (k'.factorial : ℝ) *
                (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))) *
              τ ^ (θ * (p.1 : ℝ) + (p.2 : ℝ) + θ * (k' : ℝ) +
                (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ)) := by
          rw [← Real.rpow_natCast (τ ^ θ) p.1, hτθ_rpow, ← Real.rpow_natCast (τ ^ θ) k',
            hτθ_rpow, ← Real.rpow_natCast τ p.2, Real.rpow_add hτ_pos, Real.rpow_add hτ_pos,
            Real.rpow_add hτ_pos, Real.rpow_add hτ_pos]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hτ_deg (by positivity)
    · simp only [hlt, ↓reduceIte, mul_zero, abs_zero, zero_mul, le_rfl]
  have hvp11 : vp w (1, 1) z = ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z := by
    simp [vp, iterYBDeriv_succ, iterYBDeriv_zero, iterZBDeriv_succ, iterZBDeriv_zero]
  have hI₈_term : I₈ = ∑ p ∈ S_jk,
      ∑ k' ∈ Sk (αp p), ∑ γ' ∈ Sγ (αp p), ∑ β' ∈ Sβ (αp p), term p k' γ' β' := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [intrinsicTaylorPolyB_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, (hS_pos p hp).1⟩ h]
    simp only [Finset.mul_sum]; rfl
  have hk0 : 0 ∈ Sk (αp (1, 1)) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hγ0 : (0 : Fin d → ℕ) ∈ Sγ (αp (1, 1)) :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
  have hβ0 : (0 : Fin d → ℕ) ∈ Sβ (αp (1, 1)) :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
  have hlead : term (1, 1) 0 0 0 =
      τ ^ (1 + θ) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z) := by
    have hpow0 : τ ^ θ * τ = τ ^ (1 + θ) := by
      rw [add_comm 1 θ, Real.rpow_add hτ_pos, Real.rpow_one]
    have hmp0 : ∀ x : VecSpace d, multiPow x 0 = 1 := fun x ↦ by simp [multiPow_apply]
    dsimp only [term]
    rw [show homDeg θ 0 (0 : Fin d → ℕ) 0 = 0 by simp [homDeg_apply, multiNorm_apply],
      ite_eq_left_iff.mpr fun h ↦ absurd (hS_pos (1, 1) h11_mem).1 h, mixedDerivB_apply,
      iterYBDeriv_zero, partialVB_zero_idx, partialXB_zero_idx, hvp11,
      show (multiFactorial (0 : Fin d → ℕ) : ℝ) = 1 by simp [multiFactorial_apply]]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, Nat.factorial_zero,
      hmp0, mul_one]
    rw [show (-(τ ^ θ)) * (-τ) = τ ^ θ * τ by ring, hpow0]
  change |I₈ - _| ≤ _
  rw [hI₈_term, ← Finset.add_sum_erase _ _ h11_mem, ← Finset.add_sum_erase _ _ hk0,
    ← Finset.add_sum_erase _ _ hγ0, ← Finset.add_sum_erase _ _ hβ0, hlead,
    add_assoc, add_assoc, add_assoc, add_sub_cancel_left]
  have hmin_θ : min 1 θ ≤ θ := min_le_right 1 θ
  have hmin_1 : min 1 θ ≤ 1 := min_le_left 1 θ
  have hb_sum : ∀ (p : ℕ × ℕ) (_ : p ∈ S_jk) (S_k : Finset ℕ) (S_γ S_β : Finset (Fin d → ℕ)),
      (∀ k' ∈ S_k, ∀ γ' ∈ S_γ, ∀ β' ∈ S_β, 1 + θ + min 1 θ ≤ θ * (p.1 : ℝ) + (p.2 : ℝ) +
        θ * (k' : ℝ) + (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ)) →
      |∑ k' ∈ S_k, ∑ γ' ∈ S_γ, ∑ β' ∈ S_β, term p k' γ' β'| ≤
        (∑ k' ∈ S_k, ∑ γ' ∈ S_γ, ∑ β' ∈ S_β, coeffTerm p k' γ' β') *
          τ ^ (1 + θ + min 1 θ) := fun p hp S_k S_γ S_β hge ↦ by
    simp_rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' hk' ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ' hγ' ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β' hβ' ↦
          hterm_bd p hp k' γ' β' (hge k' hk' γ' hγ' β' hβ'))))
  have hb₁ : |∑ p ∈ S_jk.erase (1, 1), ∑ k' ∈ Sk (αp p), ∑ γ' ∈ Sγ (αp p),
      ∑ β' ∈ Sβ (αp p), term p k' γ' β'| ≤ remB₁ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₁]; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hpS := (Finset.mem_erase.mp hp).2
    obtain ⟨_, _, hp1, hp2⟩ := hS_pos p hpS
    have hge_p : 1 + θ + min 1 θ ≤ θ * (p.1 : ℝ) + (p.2 : ℝ) := by
      rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_gt
      · have hp2_ne : p.2 ≠ 1 := fun h ↦
          (Finset.mem_erase.mp hp).1 (Prod.ext hp1_eq.symm h)
        have hp2_gt : (2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.2)
        rw [← hp1_eq]; push_cast; linarith [hmin_1]
      · have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1_gt
        have : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
        nlinarith [hmin_θ]
    exact hb_sum p hpS _ _ _ fun k' _ γ' _ β' _ ↦ by
      have : 0 ≤ θ * (k' : ℝ) + (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ) := by positivity
      linarith
  have hb₂ : |∑ k' ∈ (Sk (αp (1, 1))).erase 0, ∑ γ' ∈ Sγ (αp (1, 1)), ∑ β' ∈ Sβ (αp (1, 1)),
      term (1, 1) k' γ' β'| ≤ remB₂ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₂]
    exact hb_sum (1, 1) h11_mem _ _ _ fun k' hk' γ' _ β' _ ↦ by
      have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hk').1
      have : 0 ≤ (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ) := by positivity
      push_cast; nlinarith
  have hb₃ : |∑ γ' ∈ (Sγ (αp (1, 1))).erase 0, ∑ β' ∈ Sβ (αp (1, 1)),
      term (1, 1) 0 γ' β'| ≤ remB₃ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₃]
    simpa only [Finset.sum_singleton] using
      hb_sum (1, 1) h11_mem {0} _ _ fun k' hk' γ' hγ' β' _ ↦ by
        rw [Finset.mem_singleton.mp hk']
        have hγ'_r := one_le_multiNorm_of_ne_loc (Finset.mem_erase.mp hγ').1
        have : 0 ≤ (multiNorm β' : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
  have hb₄ : |∑ β' ∈ (Sβ (αp (1, 1))).erase 0, term (1, 1) 0 0 β'| ≤
      remB₄ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₄]
    simpa only [Finset.sum_singleton] using
      hb_sum (1, 1) h11_mem {0} {0} _ fun k' hk' γ' hγ' β' hβ' ↦ by
        rw [Finset.mem_singleton.mp hk', Finset.mem_singleton.mp hγ']
        have hmn0 : multiNorm (0 : Fin d → ℕ) = 0 := by simp [multiNorm_apply]
        have hβ'_r := one_le_multiNorm_of_ne_loc (Finset.mem_erase.mp hβ').1
        rw [hmn0]; push_cast; linarith
  refine ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
    (add_le_add le_rfl (abs_add_le _ _))))).trans ?_
  have hring : ((remB₁ + remB₂ + remB₃ + remB₄) * τ ^ (1 + θ + min 1 θ)) =
      remB₁ * τ ^ (1 + θ + min 1 θ) + remB₂ * τ ^ (1 + θ + min 1 θ) +
      remB₃ * τ ^ (1 + θ + min 1 θ) + remB₄ * τ ^ (1 + θ + min 1 θ) := by ring
  linarith [hb₁, hb₂, hb₃, hb₄, hring]

/-! ### 3. Local Directional Loop Tail Estimates -/

/-- Local $Y_B$-flow Taylor tail bound of order $a$ for step $-(τ^θ)$ on compact `K₁ ⊆ Ω`. -/
theorem loop_YB_tail_loc {B : BlockDrift d} {Ω K₁ : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω)
    {θ a τ : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hτ : 0 < τ)
    {f : KolmogorovGroup B.toCLM → ℝ} (hf : InLocalIntrinsicHolder B Ω θ a f)
    {p : KolmogorovGroup B.toCLM} (hp : p ∈ K₁) (hτθ : τ ^ θ < domainExitRadius B Ω K₁) :
    ∃ C_y ≥ 0, |f (expYB B (-(τ ^ θ)) p) - f p -
        ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
          ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p| ≤
      C_y * localIntrinsicHolderSeminorm B Ω K₁ θ a f * τ ^ a := by
  obtain ⟨C_y, hCy, hbd⟩ := abs_sub_taylorYB_of_pos_loc (B := B) hΩ hK₁ hK₁ne hK₁Ω hθ ha
  refine ⟨C_y, hCy.le, ?_⟩
  have hsum : ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p =
      (∑ j ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p) - f p := by
    have hceil := (ceil_decomp_loc ha hθ).1
    rw [hceil, sum_Icc1_eq_sub_zero_loc]; simp
  rw [show f (expYB B (-(τ ^ θ)) p) - f p -
      ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p =
      f (expYB B (-(τ ^ θ)) p) - ∑ j ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p by rw [hsum]; ring]
  have htb := hbd hf hp (by rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ)])
  rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), ← Real.rpow_mul hτ.le,
    mul_div_cancel₀ a hθ.ne'] at htb

/-- Local directional $Z_{B, w}$-flow Taylor tail bound of order $a$ for step `-τ` on compact
`K₁ ⊆ Ω`. -/
theorem loop_ZB_tail_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₁ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₁ : IsCompact K₁)
    (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω) {θ a τ : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hτ : 0 < τ)
    {w : VecSpace d} (hw : ‖w‖ = 1) {f : KolmogorovGroup B.toCLM → ℝ}
    (hf : InLocalIntrinsicHolder B Ω θ a f) {p : KolmogorovGroup B.toCLM}
    (hmem : ∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
      (⟨p.t, (p.ξ.1, p.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁)
    (hτw : τ * ‖w‖ < domainExitRadius B Ω K₁) :
    |f (expZB B w (-τ) p) - f p -
        ∑ k ∈ (Finset.range (Nat.ceil a)).filter (fun k ↦ 1 ≤ k),
          ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k f p| ≤
      ((Real.sqrt d) ^ a + 1) * localIntrinsicHolderSeminorm B Ω K₁ θ a f * τ ^ a := by
  obtain ⟨hceil_eq, hγ0, hγ1, ha_eq⟩ := ceil_decomp_loc ha zero_lt_one
  simp only [div_one, one_mul] at hceil_eq hγ0 hγ1 ha_eq
  have htb := abs_sub_taylorZBDir_le hB hΩ hK₁ hK₁ne hK₁Ω hθ hγ0 hγ1 (Nat.ceil a - 1)
    (ha_eq.symm ▸ hf) w (fun s hs ↦ hmem s (by rwa [abs_neg, abs_of_pos hτ] at hs))
    (by rwa [abs_neg, abs_of_pos hτ])
  have hsum : ∑ k ∈ (Finset.range (Nat.ceil a)).filter (fun k ↦ 1 ≤ k),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k f p =
      (∑ k ∈ Finset.range ((Nat.ceil a - 1) + 1),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k f p) - f p := by
    rw [hceil_eq, sum_Icc1_eq_sub_zero_loc]; simp
  rw [show f (expZB B w (-τ) p) - f p -
      ∑ k ∈ (Finset.range (Nat.ceil a)).filter (fun k ↦ 1 ≤ k),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k f p =
      f (expZB B w (-τ) p) - ∑ k ∈ Finset.range ((Nat.ceil a - 1) + 1),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k f p by rw [hsum]; ring]
  rw [ha_eq, abs_neg, abs_of_pos hτ] at htb
  have hSw_le : (∑ i : Fin d, |w.ofLp i|) ^ a / ((Nat.ceil a - 1).factorial : ℝ) ≤
      (Real.sqrt d) ^ a + 1 := by
    have hcs := (sum_abs_ofLp_le_sqrt_mul_norm w).trans_eq (by rw [hw, mul_one])
    have hp := (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs ha.le).trans
      (le_add_of_nonneg_right zero_le_one)
    have hfac : (1 : ℝ) ≤ ((Nat.ceil a - 1).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_le_self (by positivity) hfac).trans hp
  refine htb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hSw_le (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _))
    (Real.rpow_nonneg hτ.le _))

end Papers.arxiv_2309_16350
