module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.ParabolicViscPassage

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Parabolic Fractional `p`-Laplacian Scheme Convergence, Existence, and Fixed-Radius Counterexample

Viscosity supersolution, subsolution (via negation duality), and solution limit passage for
CFL-admissible explicit finite-difference approximations as `r_k \to 0^+`, subsequence convergence
in space-time and on discrete lattice nodes, unconditional
viscosity existence, and a non-constant `d = 2`
intended-domain witness under standard Lean axioms.

## Main declarations
* `tendsto_h_and_tau_of_tendsto_r`.
* `isParabolicFracPLapViscSupersol_of_tendstoLocallyUniformly`,
  `isParabolicFracPLapViscSubsol_of_tendstoLocallyUniformly`,
  `isParabolicFracPLapViscSol_of_tendstoLocallyUniformly`.
* `exists_subseq_viscSol_parabolic`, `exists_viscSol_parabolic`.
* `witness_exists_viscSol_parabolic_dim2`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Theorem 2.8 (lines 562–570) and its viscosity-passage proof (lines 1625–1678).

## Formalization notes
* **Missing `r \to 0^+` hypothesis in Theorem 2.8**: Lines 563–568 state viscosity convergence for
  all sequences `h, \tau \to 0^+` under `(A_{CFL})`, without requiring `r \to 0^+`. When
  `r = 1 / 4` is held fixed while `h_k, \tau_k \to 0^+`, the discrete scheme converges to a
  solution driven by `\mathcal{M}_{1/4}^{s,p}` rather than `-(-\Delta)_p^s`
  (`ParabolicFixedRadiusCounterexample.not_parabolic_convergence_fixed_radius`).
  Requiring `r_k \to 0^+` automatically forces `h_k \to 0^+` and `\tau_k \to 0^+`
  (`tendsto_h_and_tau_of_tendsto_r`) and restores full subsequence convergence
  (`exists_subseq_viscSol_parabolic`).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Mesh-Step Decay and Data Negation Helpers -/

section MeshDecayAndNegation

variable {d : ℕ}

/-- Under `IsCFLAdmissible`, `r_k → 0` automatically forces `h_k → 0` and `τ_k → 0`. -/
theorem tendsto_h_and_tau_of_tendsto_r (hd : 1 ≤ d) {s p a T : ℝ} (hp : 2 < p)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {h r τ : ℕ → ℝ}
    (hcfl : ∀ k, IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k))
    (hr_zero : Tendsto r atTop (𝓝 0)) :
    Tendsto h atTop (𝓝 0) ∧ Tendsto τ atTop (𝓝 0) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hh : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hcfl k).h_mem.1.le) (fun k ↦ (hcfl k).h_le)
      (by simpa using hr_zero.const_mul (Real.sqrt d'.succ / 2))
  refine ⟨hh, ?_⟩
  set K := cflConst s p d'.succ a T u₀ f
  have hK : 0 ≤ K := (cflConst_pos hp d'.succ a hT u₀ f).le
  by_cases hlt : a < s * p / (p - 1)
  · have hexp : 0 < 2 * s + (s - a) * (p - 2) := by
      have h1 : a * (p - 1) < s * p := (lt_div_iff₀ (by linarith)).mp hlt
      linarith [ha.1, show 2 * s + (s - a) * (p - 2) = (s * p - a * (p - 1)) + a by ring]
    have hrp : Tendsto (fun k ↦ K * r k ^ (2 * s + (s - a) * (p - 2))) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hexp.ne'] using
        (((Real.continuous_rpow_const hexp.le).tendsto 0).comp hr_zero).const_mul K
    refine squeeze_zero (fun k ↦ (hcfl k).tau_pos.le) (fun k ↦ (hcfl k).tau_le.trans ?_) hrp
    rw [cflBound_def, ite_eq_left_iff.mpr fun h_not ↦ absurd hlt h_not]
  · have hrp : Tendsto (fun k ↦ K * r k ^ a) atTop (𝓝 0) := by
      simpa [Real.zero_rpow ha.1.ne'] using
        (((Real.continuous_rpow_const ha.1.le).tendsto 0).comp hr_zero).const_mul K
    refine squeeze_zero (fun k ↦ (hcfl k).tau_pos.le) (fun k ↦ (hcfl k).tau_le.trans ?_) hrp
    obtain ⟨hr0, hre⟩ := (hcfl k).r_mem
    have hlog_le : Real.log (r k) ≤ -1 := by simpa using Real.log_le_log hr0 hre
    have hlog1 : 1 ≤ |Real.log (r k)| := (by linarith : 1 ≤ -Real.log (r k)).trans (neg_le_abs _)
    rw [cflBound_def, ite_eq_right_iff.mpr fun h_is ↦ absurd h_is hlt]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg hr0.le a) hlog1) hK

private lemma supNorm_neg_eq {X : Type*} (g : X → ℝ) : supNorm (-g) = supNorm g := by
  simp [supNorm_def]

private lemma holderSeminorm_neg_eq {X : Type*} [MetricSpace X] (a : ℝ) (g : X → ℝ) :
    holderSeminorm a (-g) = holderSeminorm a g := by
  have heq : (-g) = ((-1 : ℝ) • g) := by ext x; simp
  rw [holderSeminorm_def, holderSeminorm_def, heq,
    eHolderNorm_smul (r := Real.toNNReal a) (f := g) (-1 : ℝ)]
  simp

private lemma dataConst_neg_eq (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    dataConst a (-g) = dataConst a g := by
  rw [dataConst_def, dataConst_def, holderSeminorm_neg_eq, supNorm_neg_eq]

private lemma isBoundedHolderData_neg {a : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsBoundedHolderData a g) : IsBoundedHolderData a (-g) := by
  have heq : (-g) = (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) - g := by ext x; simp
  rw [heq]; exact (isBoundedHolderData_const a 0).sub hg

private lemma isCFLAdmissible_neg {s p a T h r τ : ℝ} (hp : 2 < p) (hT : 0 ≤ T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    IsCFLAdmissible s p d a T (-u₀) (-f) h r τ :=
  hcfl.mono_data hp hT (dataConst_neg_eq a u₀).le (dataConst_neg_eq a f).le

end MeshDecayAndNegation

/-! ### Section 2: Viscosity Supersolution, Subsolution, and Solution Limit Passage -/

section ViscosityLimitPassage

section TimeSliceCalculus

private lemma time_slice_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {t₀ R : ℝ} {Ψ : E × ℝ → ℝ}
    (hΨ : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ)
    {x : E} (hx : x ∈ Metric.ball x₀ R) {t : ℝ} (ht : t ∈ Set.Ioo (t₀ - R) (t₀ + R)) :
    HasDerivAt (fun s ↦ Ψ (x, s)) (fderiv ℝ Ψ (x, t) (0, 1)) t := by
  have hΩ_open : IsOpen (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) :=
    isOpen_ball.prod isOpen_Ioo
  have hdiff : DifferentiableAt ℝ Ψ (x, t) :=
    (hΨ.contDiffOn.contDiffAt (hΩ_open.mem_nhds ⟨hx, ht⟩)).differentiableAt (by norm_num)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))

private lemma continuousOn_time_slice_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {t₀ R : ℝ} {Ψ : E × ℝ → ℝ}
    (hΨ : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ) :
    ContinuousOn (fun q ↦ fderiv ℝ Ψ q (0, 1))
      (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) := by
  have hΩ_open : IsOpen (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) :=
    isOpen_ball.prod isOpen_Ioo
  exact (hΨ.contDiffOn.continuousOn_fderiv_of_isOpen hΩ_open (by norm_num)).clm_apply
    continuousOn_const

private lemma abs_time_slice_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {t₀ R : ℝ} {Ψ : E × ℝ → ℝ}
    (hΨ : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ)
    {x : E} (hx : x ∈ Metric.ball x₀ R) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Ioo (t₀ - R) (t₀ + R)) (hs₂ : s₂ ∈ Set.Ioo (t₀ - R) (t₀ + R)) :
    |Ψ (x, s₁) - Ψ (x, s₂)| ≤
      iteratedFDerivSupNorm 1 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ * |s₁ - s₂| := by
  let Ω := Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Ψ) (s := Ω)
    (fun q hq ↦ (hΨ.contDiffOn.contDiffAt (hΩ_open.mem_nhds hq)).differentiableAt (by norm_num))
    (fun q hq ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hΨ (by norm_num) hq)
    ((convex_ball x₀ R).prod (convex_Ioo _ _))
    (x := (x, s₂)) (y := (x, s₁)) ⟨hx, hs₂⟩ ⟨hx, hs₁⟩
  rw [Real.norm_eq_abs, show (x, s₁) - (x, s₂) = ((0 : E), s₁ - s₂) by ext <;> simp,
    Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)] at hseg
  exact hseg

end TimeSliceCalculus

variable {d : ℕ}

private lemma tendsto_maximizer_strictifier {x₀ : EuclideanSpace ℝ (Fin d)}
    {t₀ T ρ δ M_tot R_cut : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hM_tot : 0 ≤ M_tot)
    (hR_cut : 0 < R_cut) (ht_sub : Set.Icc (t₀ - ρ) t₀ ⊆ Set.Icc (0 : ℝ) T)
    {u φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hφ_cont : ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (htouch : φ (x₀, t₀) = u (x₀, t₀))
    (hbelow : ∀ x, ∀ t ∈ Set.Icc (t₀ - ρ) t₀, φ (x, t) ≤ u (x, t))
    {U_seq : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hunif : TendstoUniformlyOn U_seq u atTop
      (Metric.closedBall x₀ (2 * R_cut) ×ˢ Set.Icc (t₀ - ρ) t₀))
    {q_seq : ℕ → EuclideanSpace ℝ (Fin d) × ℝ}
    (hq_mem : ∀ k, q_seq k ∈ Metric.closedBall x₀ (2 * R_cut) ×ˢ Set.Icc (t₀ - ρ) t₀)
    (hq_max : ∀ k, viscTestStrictifier x₀ t₀ δ M_tot R_cut φ (x₀, t₀) - U_seq k (x₀, t₀) ≤
      viscTestStrictifier x₀ t₀ δ M_tot R_cut φ (q_seq k) - U_seq k (q_seq k)) :
    Tendsto q_seq atTop (𝓝 (x₀, t₀)) := by
  let K := Metric.closedBall x₀ (2 * R_cut) ×ˢ Set.Icc (t₀ - ρ) t₀
  let Ψ := viscTestStrictifier x₀ t₀ δ M_tot R_cut φ
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ (2 * R_cut)).prod isCompact_Icc
  have hK_slab : K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T :=
    fun q hq ↦ ⟨mem_univ _, ht_sub hq.2⟩
  have hq0_mem : (x₀, t₀) ∈ K :=
    ⟨mem_closedBall_self (by positivity), ⟨by linarith, le_rfl⟩⟩
  have hΨ_cont_K : ContinuousOn Ψ K :=
    (continuousOn_viscTestStrictifier x₀ t₀ T δ M_tot R_cut hφ_cont).mono hK_slab
  have hu_cont_K : ContinuousOn u K := hu_cont.mono hK_slab
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hfar⟩ := hnot
  choose idx hidx_ge hidx_dist using fun n : ℕ ↦ hfar n
  let sub1 : ℕ → ℕ := fun n ↦ Nat.rec (idx 0) (fun _ prev ↦ idx (prev + 1)) n
  have hsub1_mono : StrictMono sub1 := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hidx_ge (sub1 n + 1))
  have hsub1_dist (n : ℕ) : ε₀ ≤ dist (q_seq (sub1 n)) (x₀, t₀) := by
    cases n with
    | zero => exact hidx_dist 0
    | succ m => exact hidx_dist (sub1 m + 1)
  obtain ⟨q_bar, hq_bar_K, sub2, hsub2_mono, hq_lim⟩ :=
    hK_comp.isSeqCompact fun n ↦ hq_mem (sub1 n)
  let σ := sub1 ∘ sub2
  have hσ_top : Tendsto σ atTop atTop :=
    hsub1_mono.tendsto_atTop.comp hsub2_mono.tendsto_atTop
  have hdist_bar : ε₀ ≤ dist q_bar (x₀, t₀) :=
    ge_of_tendsto (hq_lim.dist tendsto_const_nhds)
      (Filter.Eventually.of_forall fun n ↦ hsub1_dist (sub2 n))
  have hne_bar : q_bar ≠ (x₀, t₀) := fun heq ↦ by simp [heq] at hdist_bar; linarith
  have hΨ_lim : Tendsto (fun n ↦ Ψ (q_seq (σ n))) atTop (𝓝 (Ψ q_bar)) :=
    (hΨ_cont_K.continuousWithinAt hq_bar_K).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hq_lim, Filter.Eventually.of_forall fun n ↦ hq_mem (σ n)⟩)
  have hu_lim : Tendsto (fun n ↦ u (q_seq (σ n))) atTop (𝓝 (u q_bar)) :=
    (hu_cont_K.continuousWithinAt hq_bar_K).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hq_lim, Filter.Eventually.of_forall fun n ↦ hq_mem (σ n)⟩)
  have hU_diff_zero : Tendsto (fun n ↦ U_seq (σ n) (q_seq (σ n)) - u (q_seq (σ n)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hσ_top.eventually (hunif ε hε))
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h1 := hN₀ n hn (q_seq (σ n)) (hq_mem (σ n))
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    exact h1
  have hU_lim : Tendsto (fun n ↦ U_seq (σ n) (q_seq (σ n))) atTop (𝓝 (u q_bar)) := by
    simpa using hU_diff_zero.add hu_lim
  have hval_lim : Tendsto (fun n ↦ Ψ (q_seq (σ n)) - U_seq (σ n) (q_seq (σ n)))
      atTop (𝓝 (Ψ q_bar - u q_bar)) := hΨ_lim.sub hU_lim
  have h0_lim : Tendsto (fun n ↦ Ψ (x₀, t₀) - U_seq (σ n) (x₀, t₀)) atTop (𝓝 0) := by
    have hU0 : Tendsto (fun n ↦ U_seq (σ n) (x₀, t₀)) atTop (𝓝 (u (x₀, t₀))) :=
      (hunif.tendsto_at hq0_mem).comp hσ_top
    have hcenter : Ψ (x₀, t₀) = u (x₀, t₀) :=
      (viscTestStrictifier_eval_center x₀ t₀ δ M_tot hR_cut φ).trans htouch
    have hsub0 : Tendsto (fun n ↦ Ψ (x₀, t₀) - U_seq (σ n) (x₀, t₀)) atTop
        (𝓝 (Ψ (x₀, t₀) - u (x₀, t₀))) := tendsto_const_nhds.sub hU0
    rwa [show Ψ (x₀, t₀) - u (x₀, t₀) = 0 by rw [hcenter, sub_self]] at hsub0
  have hge_zero : 0 ≤ Ψ q_bar - u q_bar :=
    le_of_tendsto_of_tendsto h0_lim hval_lim (Filter.Eventually.of_forall fun n ↦ hq_max (σ n))
  have hstrict_pos : 0 < spatialStrictifier (q_bar.1 - x₀) + (q_bar.2 - t₀) ^ 2 := by
    rcases ne_or_eq q_bar.1 x₀ with hx_ne | hx_eq
    · exact add_pos_of_pos_of_nonneg
        (spatialStrictifier_pos_of_ne_zero (sub_ne_zero.mpr hx_ne)) (sq_nonneg _)
    · have ht_ne : q_bar.2 ≠ t₀ := fun ht_eq ↦ hne_bar (Prod.ext hx_eq ht_eq)
      exact add_pos_of_nonneg_of_pos (spatialStrictifier_nonneg _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne))
  have hcut_nn : 0 ≤ M_tot * (1 - cutoffBump R_cut (q_bar.1 - x₀)) :=
    mul_nonneg hM_tot (sub_nonneg.mpr (cutoffBump_le_one _ _))
  have hΨ_eval : Ψ q_bar = φ q_bar - δ * (spatialStrictifier (q_bar.1 - x₀) + (q_bar.2 - t₀) ^ 2) -
      M_tot * (1 - cutoffBump R_cut (q_bar.1 - x₀)) := by
    dsimp [Ψ]; rw [viscTestStrictifier_apply]; ring
  have hφ_le_u : φ q_bar ≤ u q_bar := by
    simpa only [Prod.mk.eta] using hbelow q_bar.1 q_bar.2 hq_bar_K.2
  linarith [mul_pos hδ hstrict_pos]

/-- **Viscosity supersolution limit theorem**: if `(h_k, r_k, τ_k, N_k, ω_k)` are CFL-admissible
with `r_k → 0` and `interpSchemeSol` converges locally uniformly on `ℝ^d × [0, T]` to a continuous
bounded function `u` with `u(x, 0) = u₀(x)`, then `u` is a viscosity supersolution. -/
theorem isParabolicFracPLapViscSupersol_of_tendstoLocallyUniformly (hd : 1 ≤ d) {s p a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    {h r τ : ℕ → ℝ} {N : ℕ → ℕ} {ω : ℕ → (Fin d → ℤ) → ℝ}
    (hadm : ∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = T ∧
      IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧
      IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k))
    (hr_zero : Tendsto r atTop (𝓝 0))
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hu_bdd : BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)))
    (hu_init : ∀ x, u (x, 0) = u₀ x)
    (hunif : ∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
      K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T →
      TendstoUniformlyOn
        (fun k q ↦ interpSchemeSol (ω k) p (h k) (τ k) (N k) u₀ f q.1 q.2) u atTop K) :
    IsParabolicFracPLapViscSupersol s p T u₀ f u := by
  have hht := tendsto_h_and_tau_of_tendsto_r hd hp ha hT.le (fun k ↦ (hadm k).2.2.2) hr_zero
  rw [isParabolicFracPLapViscSupersol_iff]
  refine ⟨hu_bdd, hu_cont.lowerSemicontinuousOn, fun x ↦ (hu_init x).symm.le, ?_⟩
  intro x₀ t₀ ht₀ R hR φ hφ_cd hφ_cont hφ_bdd htouch hbelow
  let ρ : ℝ := (1 / 2) * min t₀ (min R (T - t₀))
  have hρ_pos : 0 < ρ := mul_pos (by norm_num) (lt_min ht₀.1 (lt_min hR (sub_pos.mpr ht₀.2)))
  have hρ_lt_t₀ : ρ < t₀ := by
    dsimp [ρ]; linarith [min_le_left t₀ (min R (T - t₀)), ht₀.1]
  have hρ_lt_R : ρ < R := by
    dsimp [ρ]
    linarith [min_le_right t₀ (min R (T - t₀)), min_le_left R (T - t₀), hR]
  have ht_sub_slab : Set.Icc (t₀ - ρ) t₀ ⊆ Set.Icc (0 : ℝ) T :=
    fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans ht₀.2.le⟩
  have hbelow_Icc : ∀ x, ∀ t ∈ Set.Icc (t₀ - ρ) t₀, φ (x, t) ≤ u (x, t) := by
    intro x t ht
    rcases lt_or_eq_of_le ht.2 with ht_lt | ht_eq
    · exact hbelow x t ⟨max_lt (by linarith [ht.1]) (by linarith [ht.1]), ht_lt⟩
    · rw [ht_eq]
      have hφ_at : ContinuousAt (fun τ ↦ φ (x, τ)) t₀ :=
        (hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hτ ↦ ⟨mem_univ x, hτ⟩)).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      have hu_at : ContinuousAt (fun τ ↦ u (x, τ)) t₀ :=
        (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hτ ↦ ⟨mem_univ x, hτ⟩)).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      exact le_of_tendsto_of_tendsto
        (hφ_at.tendsto.mono_left nhdsWithin_le_nhds)
        (hu_at.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT (max_lt ht₀.1 (by linarith))) (hbelow x))
  rcases hφ_bdd with ⟨M₀, hM₀⟩
  let M_φ : ℝ := max 0 M₀
  have hφ_le (q : EuclideanSpace ℝ (Fin d) × ℝ) (hq : q ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) T) :
      |φ q| ≤ M_φ := (hM₀ ⟨q, hq, rfl⟩).trans (le_max_right _ _)
  let M_U : ℝ := supNorm u₀ + T * supNorm f
  have hMU_nn : 0 ≤ M_U := add_nonneg (supNorm_nonneg u₀) (mul_nonneg hT.le (supNorm_nonneg f))
  let M_tot : ℝ := M_φ + M_U + 2
  have hM_tot_nn : 0 ≤ M_tot := by dsimp [M_tot, M_φ]; linarith [le_max_left (0 : ℝ) M₀]
  let δ_seq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  let R_seq (m : ℕ) : ℝ := (m : ℝ) + R + 2
  have hδ_pos (m : ℕ) : 0 < δ_seq m := by dsimp [δ_seq]; positivity
  have hδ_mem (m : ℕ) : δ_seq m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hδ_pos m).le, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
  have hR_ge (m : ℕ) : R ≤ R_seq m := by dsimp [R_seq]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR_pos (m : ℕ) : 0 < R_seq m := hR.trans_le (hR_ge m)
  have h2R_nonneg (m : ℕ) : 0 ≤ 2 * R_seq m := mul_nonneg zero_le_two (hR_pos m).le
  have hstep_m (m : ℕ) :
      f x₀ ≤ deriv (fun t ↦ φ (x₀, t)) t₀ +
        posFracPLaplacianPV s p
          (fun x ↦ viscTestStrictifier x₀ t₀ (δ_seq m) M_tot (R_seq m) φ (x, t₀)) x₀ := by
    let Ψ := viscTestStrictifier x₀ t₀ (δ_seq m) M_tot (R_seq m) φ
    let K_m := Metric.closedBall x₀ (2 * R_seq m) ×ˢ Set.Icc (t₀ - ρ) t₀
    let U_seq (k : ℕ) (q : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
      interpSchemeSol (ω k) p (h k) (τ k) (N k) u₀ f q.1 q.2
    have hKm_comp : IsCompact K_m := (isCompact_closedBall x₀ (2 * R_seq m)).prod isCompact_Icc
    have hKm_slab : K_m ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T :=
      fun q hq ↦ ⟨mem_univ _, ht_sub_slab hq.2⟩
    have hq0_Km : (x₀, t₀) ∈ K_m :=
      ⟨mem_closedBall_self (h2R_nonneg m), ⟨by linarith, le_rfl⟩⟩
    have hΨ_cd := isBoundedContDiffOn_viscTestStrictifier x₀ t₀ R (δ_seq m) M_tot (R_seq m) hφ_cd
    have hΨ_cont := continuousOn_viscTestStrictifier x₀ t₀ T (δ_seq m) M_tot (R_seq m) hφ_cont
    have hΨ_bdd := bddAbove_viscTestStrictifier x₀ t₀ T (δ_seq m) M_tot (R_seq m) ⟨M₀, hM₀⟩
    have hex_max (k : ℕ) : ∃ q ∈ K_m, IsMaxOn (fun w ↦ Ψ w - U_seq k w) K_m q := by
      have hU_cont := continuousOn_interpSchemeSol hd hs₀ hs₁ hp ha hT (hadm k).1 (hadm k).2.1
        (hadm k).2.2.1 hu₀ hf (hadm k).2.2.2
      exact hKm_comp.exists_isMaxOn ⟨(x₀, t₀), hq0_Km⟩ ((hΨ_cont.sub hU_cont).mono hKm_slab)
    choose q_seq hq_mem hq_isMax using hex_max
    have hunif_Km := hunif K_m hKm_comp hKm_slab
    have hq_lim : Tendsto q_seq atTop (𝓝 (x₀, t₀)) :=
      tendsto_maximizer_strictifier hρ_pos (hδ_pos m) hM_tot_nn (hR_pos m) ht_sub_slab
        hu_cont hφ_cont htouch hbelow_Icc hunif_Km hq_mem
        fun k ↦ hq_isMax k hq0_Km
    have h0_lim : Tendsto (fun k ↦ Ψ (x₀, t₀) - U_seq k (x₀, t₀)) atTop (𝓝 0) := by
      have hcenter : Ψ (x₀, t₀) = u (x₀, t₀) :=
        (viscTestStrictifier_eval_center x₀ t₀ (δ_seq m) M_tot (hR_pos m) φ).trans htouch
      have hsub0 : Tendsto (fun k ↦ Ψ (x₀, t₀) - U_seq k (x₀, t₀)) atTop
          (𝓝 (Ψ (x₀, t₀) - u (x₀, t₀))) :=
        tendsto_const_nhds.sub (hunif_Km.tendsto_at hq0_Km)
      rwa [show Ψ (x₀, t₀) - u (x₀, t₀) = 0 by rw [hcenter, sub_self]] at hsub0
    have hev_glob : ∀ᶠ k in atTop, ∀ x : EuclideanSpace ℝ (Fin d),
        ∀ t ∈ Set.Icc (t₀ - ρ) t₀, Ψ (x, t) - U_seq k (x, t) ≤
          Ψ (q_seq k) - U_seq k (q_seq k) := by
      filter_upwards [h0_lim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with
        k hk0 x t ht
      by_cases hx : x ∈ Metric.closedBall x₀ (2 * R_seq m)
      · exact hq_isMax k ⟨hx, ht⟩
      · have hnorm_gt : 2 * R_seq m < ‖x - x₀‖ := by
          simpa [mem_closedBall, dist_eq_norm] using hx
        have hc0 := cutoffBump_eq_zero_of_le_norm (hR_pos m) hnorm_gt.le
        have hΨ_ub : Ψ (x, t) ≤ M_φ - M_tot := by
          dsimp [Ψ]; rw [viscTestStrictifier_apply]; dsimp only
          rw [hc0, sub_zero, mul_one]
          have h1 : 0 ≤ δ_seq m * spatialStrictifier (x - x₀) :=
            mul_nonneg (hδ_pos m).le (spatialStrictifier_nonneg _)
          have h2 : 0 ≤ δ_seq m * (t - t₀) ^ 2 := mul_nonneg (hδ_pos m).le (sq_nonneg _)
          have h3 : φ (x, t) ≤ M_φ :=
            (le_abs_self _).trans (hφ_le (x, t) ⟨mem_univ x, ht_sub_slab ht⟩)
          linarith
        have hU_lb : -M_U ≤ U_seq k (x, t) :=
          neg_le_of_abs_le (abs_interpSchemeSol_le hd hs₀ hs₁ hp ha hT.le (hadm k).1
            (hadm k).2.1 (hadm k).2.2.1 hu₀ hf (hadm k).2.2.2 x (ht_sub_slab ht))
        have hout_le : Ψ (x, t) - U_seq k (x, t) ≤ -2 := by dsimp [M_tot] at hΨ_ub; linarith
        have hmax0 : Ψ (x₀, t₀) - U_seq k (x₀, t₀) ≤ Ψ (q_seq k) - U_seq k (q_seq k) :=
          hq_isMax k hq0_Km
        linarith
    let Ω := Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)
    let C_t := iteratedFDerivSupNorm 1 Ω Ψ
    have hCt_nn : 0 ≤ C_t := iteratedFDerivSupNorm_nonneg 1 Ω Ψ
    obtain ⟨r_min, hr_min_pos, hr_thresh⟩ :=
      eventually_small_radius_visc_threshold s hp d ha hT.le u₀ f hCt_nn
    have hx_lim : Tendsto (fun k ↦ (q_seq k).1) atTop (𝓝 x₀) :=
      (continuous_fst.tendsto _).comp hq_lim
    have ht_lim : Tendsto (fun k ↦ (q_seq k).2) atTop (𝓝 t₀) :=
      (continuous_snd.tendsto _).comp hq_lim
    have hev_all : ∀ᶠ k in atTop,
        (q_seq k).1 ∈ Metric.ball x₀ (R / 2) ∧
        t₀ - ρ / 2 < (q_seq k).2 ∧
        τ k < ρ / 2 ∧
        r k ≤ min (Real.exp (-1)) r_min ∧
        (∀ x, ∀ t ∈ Set.Icc (t₀ - ρ) t₀,
          Ψ (x, t) - U_seq k (x, t) ≤ Ψ (q_seq k) - U_seq k (q_seq k)) := by
      filter_upwards [hx_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hR))),
        ht_lim.eventually (lt_mem_nhds (by linarith : t₀ - ρ / 2 < t₀)),
        hht.2.eventually (gt_mem_nhds (half_pos hρ_pos)),
        hr_zero.eventually (ge_mem_nhds (lt_min (Real.exp_pos (-1)) hr_min_pos)),
        hev_glob] with k h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_all
    let k_idx (n : ℕ) : ℕ := n + K₀
    have hk_ge (n : ℕ) : K₀ ≤ k_idx n := Nat.le_add_left K₀ n
    have hk_top : Tendsto k_idx atTop atTop :=
      (strictMono_nat_of_lt_succ fun n ↦ by dsimp [k_idx]; omega).tendsto_atTop
    have hex_j (n : ℕ) : ∃ j : Fin (N (k_idx n)),
        (q_seq (k_idx n)).2 ∈ Set.Ioc (timeGridPoint (τ (k_idx n)) j.1)
          (timeGridPoint (τ (k_idx n)) (j.1 + 1)) := by
      obtain ⟨_, ht_gt, _, _, _⟩ := hK₀ (k_idx n) (hk_ge n)
      have ht_le_T : (q_seq (k_idx n)).2 ≤ timeGridPoint (τ (k_idx n)) (N (k_idx n)) := by
        rw [(hadm (k_idx n)).2.1]; exact (hq_mem (k_idx n)).2.2.trans ht₀.2.le
      exact exists_euler_interval_of_pos (hadm (k_idx n)).2.2.2.tau_pos
        ⟨by linarith [hρ_lt_t₀], ht_le_T⟩
    choose j_seq hj_mem using hex_j
    let t_grid (n : ℕ) : ℝ := timeGridPoint (τ (k_idx n)) (j_seq n).1
    have ht_grid_mem (n : ℕ) : t_grid n ∈ Set.Icc (t₀ - ρ) t₀ ∧ t_grid n < (q_seq (k_idx n)).2 := by
      obtain ⟨_, ht_gt, hτ_lt, _, _⟩ := hK₀ (k_idx n) (hk_ge n)
      have h1 := (hj_mem n).1; have h2 := (hj_mem n).2
      rw [timeGridPoint_succ] at h2
      exact ⟨⟨by linarith, h1.le.trans (hq_mem (k_idx n)).2.2⟩, h1⟩
    have ht_grid_lim : Tendsto t_grid atTop (𝓝 t₀) := by
      have hlo : Tendsto (fun n ↦ (q_seq (k_idx n)).2 - τ (k_idx n)) atTop (𝓝 t₀) := by
        simpa using (ht_lim.comp hk_top).sub (hht.2.comp hk_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (ht_lim.comp hk_top)
        (fun n ↦ ?_) (fun n ↦ (ht_grid_mem n).2.le)
      have h2 := (hj_mem n).2; rw [timeGridPoint_succ] at h2; dsimp [t_grid]; linarith
    have hex_θ (n : ℕ) : ∃ θ ∈ Set.Ioo (t_grid n) (q_seq (k_idx n)).2,
        fderiv ℝ Ψ ((q_seq (k_idx n)).1, θ) (0, 1) =
          (Ψ (q_seq (k_idx n)) - Ψ ((q_seq (k_idx n)).1, t_grid n)) /
            ((q_seq (k_idx n)).2 - t_grid n) := by
      obtain ⟨hx_in, _, _, _, _⟩ := hK₀ (k_idx n) (hk_ge n)
      have hx_R : (q_seq (k_idx n)).1 ∈ Metric.ball x₀ R :=
        Metric.ball_subset_ball (by linarith) hx_in
      have hlt_t := (ht_grid_mem n).2
      have hs_in : ∀ s ∈ Set.Icc (t_grid n) (q_seq (k_idx n)).2,
          s ∈ Set.Ioo (t₀ - R) (t₀ + R) := fun s hs ↦
        ⟨by linarith [(ht_grid_mem n).1.1, hs.1], by linarith [(hq_mem (k_idx n)).2.2, hs.2]⟩
      have hderiv_s : ∀ s ∈ Set.Icc (t_grid n) (q_seq (k_idx n)).2,
          HasDerivAt (fun w ↦ Ψ ((q_seq (k_idx n)).1, w))
            (fderiv ℝ Ψ ((q_seq (k_idx n)).1, s) (0, 1)) s :=
        fun s hs ↦ time_slice_hasDerivAt hΨ_cd hx_R (hs_in s hs)
      simpa only [Prod.mk.eta] using exists_hasDerivAt_eq_slope
        (fun w ↦ Ψ ((q_seq (k_idx n)).1, w))
        (fun s ↦ fderiv ℝ Ψ ((q_seq (k_idx n)).1, s) (0, 1)) hlt_t
        (fun s hs ↦ (hderiv_s s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hderiv_s s (Set.Ioo_subset_Icc_self hs))
    choose θ_seq hθ_mem hθ_eq using hex_θ
    have hθ_lim : Tendsto θ_seq atTop (𝓝 t₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ht_grid_lim (ht_lim.comp hk_top)
        (fun n ↦ (hθ_mem n).1.le) (fun n ↦ (hθ_mem n).2.le)
    have hineq_n (n : ℕ) : f ((q_seq (k_idx n)).1) ≤
        fderiv ℝ Ψ ((q_seq (k_idx n)).1, θ_seq n) (0, 1) -
          discreteNonlocalOp (ω (k_idx n)) p (h (k_idx n))
            (fun x ↦ Ψ (x, t_grid n)) ((q_seq (k_idx n)).1) := by
      let k := k_idx n
      obtain ⟨hx_in, _, _, hr_le, hglob⟩ := hK₀ k (hk_ge n)
      obtain ⟨hr_k2, hr_tau⟩ := hr_thresh hr_le (hadm k).2.2.2
      have hx_R : (q_seq k).1 ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hx_in
      have ht_grid_slab : t_grid n ∈ Set.Icc (0 : ℝ) T := ht_sub_slab (ht_grid_mem n).1
      have hΨ_slice_bdd : BddAbove ((fun x ↦ |Ψ (x, t_grid n)|) '' Set.univ) := by
        obtain ⟨B, hB⟩ := hΨ_bdd
        exact ⟨B, by
          rintro _ ⟨x, _, rfl⟩; exact hB ⟨(x, t_grid n), ⟨mem_univ x, ht_grid_slab⟩, rfl⟩⟩
      have hΨ_time : |Ψ (q_seq k) - Ψ ((q_seq k).1, t_grid n)| ≤ C_t * τ k := by
        have hs1 : (q_seq k).2 ∈ Set.Ioo (t₀ - R) (t₀ + R) :=
          ⟨by linarith [(ht_grid_mem n).1.1, (ht_grid_mem n).2],
            by linarith [(hq_mem k).2.2]⟩
        have hs2 : t_grid n ∈ Set.Ioo (t₀ - R) (t₀ + R) :=
          ⟨by linarith [(ht_grid_mem n).1.1], by linarith [(ht_grid_mem n).1.2]⟩
        have h1 := abs_time_slice_sub_le hΨ_cd hx_R hs1 hs2
        rw [Prod.mk.eta] at h1
        have hdt : |(q_seq k).2 - t_grid n| ≤ τ k := by
          have hj2 := (hj_mem n).2; rw [timeGridPoint_succ] at hj2
          rw [abs_of_pos (sub_pos.mpr (ht_grid_mem n).2)]; dsimp [t_grid] at *; linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hdt hCt_nn)
      have heuler := discrete_euler_ineq_at_touch hd hs₀ hs₁ hp ha hT.le (hadm k).2.1
        (hadm k).2.2.1 hu₀ hf (hadm k).2.2.2 (j_seq n) (hj_mem n) hΨ_slice_bdd
        (fun x ↦ by linarith [hglob x (t_grid n) (ht_grid_mem n).1])
        (by simpa only [Prod.mk.eta] using hΨ_time) hr_k2 hr_tau
      have hdt_pos : 0 < (q_seq k).2 - t_grid n := sub_pos.mpr (ht_grid_mem n).2
      have hslope : discreteNonlocalOp (ω k) p (h k) (fun x ↦ Ψ (x, t_grid n)) (q_seq k).1 +
          f (q_seq k).1 ≤
          (Ψ (q_seq k) - Ψ ((q_seq k).1, t_grid n)) / ((q_seq k).2 - t_grid n) := by
        rw [le_div_iff₀ hdt_pos]; dsimp [t_grid] at *
        linarith [Prod.mk.eta (p := q_seq k) ▸ heuler]
      linarith [hθ_eq n]
    have hf_lim : Tendsto (fun n ↦ f ((q_seq (k_idx n)).1)) atTop (𝓝 (f x₀)) :=
      ((hf.holderWith_dataConst.uniformContinuous (Real.toNNReal_pos.mpr ha.1)).continuous.tendsto
        x₀).comp (hx_lim.comp hk_top)
    have hfd_lim : Tendsto (fun n ↦ fderiv ℝ Ψ ((q_seq (k_idx n)).1, θ_seq n) (0, 1)) atTop
        (𝓝 (deriv (fun t ↦ φ (x₀, t)) t₀)) := by
      have hq0_Ω : (x₀, t₀) ∈ Ω := ⟨mem_ball_self hR, by linarith, by linarith⟩
      have hcont_at : ContinuousAt (fun q ↦ fderiv ℝ Ψ q (0, 1)) (x₀, t₀) :=
        (continuousOn_time_slice_fderiv hΨ_cd).continuousAt
          ((isOpen_ball.prod isOpen_Ioo).mem_nhds hq0_Ω)
      have heq_center : fderiv ℝ Ψ (x₀, t₀) (0, 1) = deriv (fun t ↦ φ (x₀, t)) t₀ :=
        (time_slice_hasDerivAt hΨ_cd (mem_ball_self hR) ⟨by linarith, by linarith⟩).deriv.symm.trans
          (deriv_viscTestStrictifier_center x₀ hR (δ_seq m) M_tot (hR_pos m) hφ_cd)
      rw [← heq_center]
      exact hcont_at.tendsto.comp ((hx_lim.comp hk_top).prodMk_nhds hθ_lim)
    have hop_lim : Tendsto (fun n ↦ discreteNonlocalOp (ω (k_idx n)) p (h (k_idx n))
        (fun x ↦ Ψ (x, t_grid n)) ((q_seq (k_idx n)).1)) atTop
        (𝓝 (negFracPLaplacianPV s p (fun x ↦ Ψ (x, t₀)) x₀)) :=
      tendsto_discreteNonlocalOp_negFracPLaplacianPV hd hs₀ hs₁ hp hR ht₀ hΨ_cd hΨ_cont hΨ_bdd
        (fun n ↦ ⟨(hadm (k_idx n)).2.2.2.h_mem, (hadm (k_idx n)).2.2.2.r_mem.1,
          (hadm (k_idx n)).2.2.2.h_le, (hadm (k_idx n)).2.2.1,
          ht_sub_slab (ht_grid_mem n).1⟩)
        (hr_zero.comp hk_top) (hx_lim.comp hk_top) ht_grid_lim
    have hrhs_lim := hfd_lim.sub hop_lim
    have hle := le_of_tendsto_of_tendsto hf_lim hrhs_lim (Filter.Eventually.of_forall hineq_n)
    rw [posFracPLaplacianPV_def]; linarith
  have hδ_zero : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hR_top : Tendsto R_seq atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + (R + 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (R + 2) tendsto_natCast_atTop_atTop
    exact h1.congr fun m ↦ by dsimp [R_seq]; ring
  have hpv_lim := tendsto_posFracPLaplacianPV_viscTestStrictifier hd hs₀ hs₁ hp.le hR ht₀ M_tot
    hφ_cd hφ_cont ⟨M₀, hM₀⟩ hδ_mem hR_ge hδ_zero hR_top
  exact ge_of_tendsto (tendsto_const_nhds.add hpv_lim) (Filter.Eventually.of_forall hstep_m)

/-- **Viscosity subsolution limit theorem** (via exact negation duality). -/
theorem isParabolicFracPLapViscSubsol_of_tendstoLocallyUniformly (hd : 1 ≤ d) {s p a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    {h r τ : ℕ → ℝ} {N : ℕ → ℕ} {ω : ℕ → (Fin d → ℤ) → ℝ}
    (hadm : ∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = T ∧
      IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧
      IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k))
    (hr_zero : Tendsto r atTop (𝓝 0))
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hu_bdd : BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)))
    (hu_init : ∀ x, u (x, 0) = u₀ x)
    (hunif : ∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
      K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T →
      TendstoUniformlyOn
        (fun k q ↦ interpSchemeSol (ω k) p (h k) (τ k) (N k) u₀ f q.1 q.2) u atTop K) :
    IsParabolicFracPLapViscSubsol s p T u₀ f u := by
  rw [isParabolicFracPLapViscSubsol_iff_neg_supersol hd hs₀ hs₁ hp.le]
  refine isParabolicFracPLapViscSupersol_of_tendstoLocallyUniformly hd hs₀ hs₁ hp ha hT
    (isBoundedHolderData_neg hu₀) (isBoundedHolderData_neg hf)
    (fun k ↦ ⟨(hadm k).1, (hadm k).2.1, (hadm k).2.2.1,
      isCFLAdmissible_neg hp hT.le (hadm k).2.2.2⟩)
    hr_zero hu_cont.neg (by simpa using hu_bdd) (fun x ↦ by simp [hu_init x])
    (fun K hK hK_sub ↦ ?_)
  exact (hunif K hK hK_sub).neg.congr (Filter.Eventually.of_forall fun k q _ ↦
    (interpSchemeSol_neg (ω k) p (h k) (τ k) (N k) u₀ f q.1 q.2).symm)

/-- **Viscosity solution limit theorem**: locally uniform limits of CFL-admissible interpolated
scheme solutions as `r_k → 0` are viscosity solutions of `\partial_t u + (-\Delta)_p^s u = f`. -/
theorem isParabolicFracPLapViscSol_of_tendstoLocallyUniformly (hd : 1 ≤ d) {s p a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    {h r τ : ℕ → ℝ} {N : ℕ → ℕ} {ω : ℕ → (Fin d → ℤ) → ℝ}
    (hadm : ∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = T ∧
      IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧
      IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k))
    (hr_zero : Tendsto r atTop (𝓝 0))
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hu_bdd : BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)))
    (hu_init : ∀ x, u (x, 0) = u₀ x)
    (hunif : ∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
      K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T →
      TendstoUniformlyOn
        (fun k q ↦ interpSchemeSol (ω k) p (h k) (τ k) (N k) u₀ f q.1 q.2) u atTop K) :
    IsParabolicFracPLapViscSol s p T u₀ f u :=
  isParabolicFracPLapViscSol_iff.mpr
    ⟨isParabolicFracPLapViscSupersol_of_tendstoLocallyUniformly hd hs₀ hs₁ hp ha hT hu₀ hf hadm
        hr_zero hu_cont hu_bdd hu_init hunif,
      isParabolicFracPLapViscSubsol_of_tendstoLocallyUniformly hd hs₀ hs₁ hp ha hT hu₀ hf hadm
        hr_zero hu_cont hu_bdd hu_init hunif⟩

end ViscosityLimitPassage

/-! ### Section 3: Main Subsequence Convergence Theorem and Unconditional Existence -/

section MainConvergenceAndExistence

variable {d : ℕ}

/-- **Subsequence convergence of the parabolic finite-difference scheme**: for any CFL-admissible
discretization sequence on `ℝ^d × [0, T]` (`1 ≤ d`, `0 < s < 1`, `2 < p`, `a ∈ (0, 1]`, `0 < T`)
with bounded `a`-Hölder data `(u₀, f)` and cutoff parameter `r_k → 0`, there exist a strictly
increasing index subsequence `σ` and a continuous bounded viscosity solution `u` on `ℝ^d × [0, T]`
such that both the continuous-in-time interpolations `interpSchemeSol` and the discrete lattice
values `gridSchemeSol` converge uniformly on every compact subset of `ℝ^d × [0, T]` to `u`. -/
theorem exists_subseq_viscSol_parabolic (hd : 1 ≤ d) {s p a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    {h r τ : ℕ → ℝ} {N : ℕ → ℕ} {ω : ℕ → (Fin d → ℤ) → ℝ}
    (hadm : ∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = T ∧
      IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧
      IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k))
    (hr_zero : Tendsto r atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, |u (x, t)| ≤ supNorm u₀ + T * supNorm f) ∧
      (∀ x, u (x, 0) = u₀ x) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
        K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T →
        TendstoUniformlyOn
          (fun k q ↦ interpSchemeSol (ω (σ k)) p (h (σ k)) (τ (σ k)) (N (σ k)) u₀ f q.1 q.2)
          u atTop K) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
        K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T → ∀ ε > (0 : ℝ),
        ∀ᶠ k in atTop, ∀ (j : Fin (N (σ k) + 1)) (α : Fin d → ℤ),
          (gridPoint (h (σ k)) α, timeGridPoint (τ (σ k)) j) ∈ K →
          |gridSchemeSol (ω (σ k)) p (h (σ k)) (τ (σ k)) (N (σ k)) u₀ f j α -
            u (gridPoint (h (σ k)) α, timeGridPoint (τ (σ k)) j)| < ε) ∧
      IsParabolicFracPLapViscSol s p T u₀ f u := by
  obtain ⟨σ, hσ, u, hu_cont, hu_bd, hu_init, hunif⟩ :=
    exists_subseq_tendstoLocallyUniformly_interpSchemeSol hd hs₀ hs₁ hp ha hT hu₀ hf hadm
  have hu_bdd : BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) :=
    ⟨supNorm u₀ + T * supNorm f, by rintro _ ⟨q, hq, rfl⟩; exact hu_bd q.1 q.2 hq.2⟩
  have hvisc : IsParabolicFracPLapViscSol s p T u₀ f u :=
    isParabolicFracPLapViscSol_of_tendstoLocallyUniformly hd hs₀ hs₁ hp ha hT hu₀ hf
      (fun k ↦ hadm (σ k)) (hr_zero.comp hσ.tendsto_atTop) hu_cont hu_bdd hu_init hunif
  refine ⟨σ, hσ, u, hu_cont, hu_bd, hu_init, hunif, fun K hK hK_sub ε hε ↦ ?_, hvisc⟩
  have hunif_K := (Metric.tendstoUniformlyOn_iff.mp (hunif K hK hK_sub)) ε hε
  filter_upwards [hunif_K] with k hk j α hmem
  have h1 := hk (gridPoint (h (σ k)) α, timeGridPoint (τ (σ k)) j) hmem
  have hgrid : interpSchemeSol (ω (σ k)) p (h (σ k)) (τ (σ k)) (N (σ k)) u₀ f
      (gridPoint (h (σ k)) α) (timeGridPoint (τ (σ k)) j) =
      gridSchemeSol (ω (σ k)) p (h (σ k)) (τ (σ k)) (N (σ k)) u₀ f j α :=
    (interpSchemeSol_timeGridPoint (ω (σ k)) p (h (σ k)) (hadm (σ k)).2.2.2.tau_pos
      (hadm (σ k)).1 u₀ f (gridPoint (h (σ k)) α) j).trans
      (spaceSchemeSol_comp_gridPoint_eq_gridSchemeSol _ _ _ _ _ _ _ j α)
  dsimp only at h1
  rw [Real.dist_eq, abs_sub_comm, hgrid] at h1
  exact h1

/-- Explicit construction of a CFL-admissible discretization sequence with `r_k → 0` for any
bounded `a`-Hölder data `(u₀, f)` on `ℝ^d × [0, T]`. -/
theorem exists_cflAdmissible_seq_tendsto_zero (hd : 1 ≤ d) (s : ℝ) {p a T : ℝ}
    (hp : 2 < p) (hT : 0 < T) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ (h r τ : ℕ → ℝ) (N : ℕ → ℕ) (ω : ℕ → (Fin d → ℤ) → ℝ),
      (∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = T ∧
        IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧
        IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k)) ∧
      Tendsto r atTop (𝓝 0) := by
  let r (k : ℕ) : ℝ := Real.exp (-1) / ((k : ℝ) + 2)
  let h (k : ℕ) : ℝ := r k / 2
  let N (k : ℕ) : ℕ := max 1 ⌈T / cflBound s p d a T u₀ f (r k)⌉₊
  let τ (k : ℕ) : ℝ := T / (N k : ℝ)
  let ω (k : ℕ) : (Fin d → ℤ) → ℝ := schemeWeightMid s p (h k) (r k)
  have hsqrt : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨h, r, τ, N, ω, fun k ↦ ?_, ?_⟩
  · have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr_pos : 0 < r k := div_pos (Real.exp_pos (-1)) hk2_pos
    have hr_le : r k ≤ Real.exp (-1) := div_le_self (Real.exp_pos (-1)).le hk2_ge1
    have hr_mem : r k ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) := ⟨hr_pos, hr_le⟩
    have hh_pos : 0 < h k := half_pos hr_pos
    have hh_lt1 : h k < 1 := by dsimp [h]; linarith [hr_le, hexp_lt1]
    have hhr : h k ≤ (Real.sqrt d / 2) * r k := by
      dsimp [h]; nlinarith [hr_pos, hsqrt]
    have hN1 : 1 ≤ N k := le_max_left _ _
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hTN : timeGridPoint (τ k) (N k) = T := by
      rw [timeGridPoint_def]; dsimp [τ]; exact div_mul_cancel₀ T hN_pos.ne'
    have hcfl_pos : 0 < cflBound s p d a T u₀ f (r k) :=
      cflBound_pos hp d a hT.le u₀ f hr_mem
    have hτ_pos : 0 < τ k := div_pos hT hN_pos
    have hτ_le : τ k ≤ cflBound s p d a T u₀ f (r k) := by
      dsimp [τ]; rw [div_le_iff₀ hN_pos]
      have hceil : T / cflBound s p d a T u₀ f (r k) ≤ (N k : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      exact (div_le_iff₀' hcfl_pos).mp hceil
    exact ⟨hN1, hTN, isSchemeWeightFamily_mid s p (h k) (r k),
      isCFLAdmissible_iff.mpr ⟨⟨hh_pos, hh_lt1⟩, hr_mem, hhr, hτ_pos, hτ_le⟩⟩
  · have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-1) * (1 / (((k + 1 : ℕ) : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).const_mul (Real.exp (-1))
    refine squeeze_zero (fun k ↦ div_nonneg (Real.exp_pos (-1)).le (by positivity))
      (fun k ↦ ?_) h1
    dsimp [r]; push_cast
    rw [div_eq_mul_one_div, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]

/-- **Unconditional existence of viscosity solutions** for the parabolic fractional `p`-Laplace
Cauchy problem on `ℝ^d × (0, T)` (`1 ≤ d`, `0 < s < 1`, `2 < p`, `a ∈ (0, 1]`, `0 < T`) with
bounded `a`-Hölder data `(u₀, f)`. -/
theorem exists_viscSol_parabolic (hd : 1 ≤ d) {s p a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f) :
    ∃ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, |u (x, t)| ≤ supNorm u₀ + T * supNorm f) ∧
      (∀ x, u (x, 0) = u₀ x) ∧
      IsParabolicFracPLapViscSol s p T u₀ f u := by
  obtain ⟨h, r, τ, N, ω, hadm, hr_zero⟩ :=
    exists_cflAdmissible_seq_tendsto_zero hd s hp hT u₀ f
  obtain ⟨_, _, u, hu_cont, hu_bd, hu_init, _, _, hvisc⟩ :=
    exists_subseq_viscSol_parabolic hd hs₀ hs₁ hp ha hT hu₀ hf hadm hr_zero
  exact ⟨u, hu_cont, hu_bd, hu_init, hvisc⟩

end MainConvergenceAndExistence


/-! ### Section 5: Concrete Intended-Domain `[Nontrivial]` Witness in Dimension `d = 2` -/

section Dim2Witness

/-- Non-degenerate `d = 2` intended-domain witness: spatially non-constant data
`u₀(z) = sin(z_0)` and `f(z) = cos(z_1)` on `EuclideanSpace ℝ (Fin 2)` satisfy
`IsBoundedHolderData 1` and admit a global bounded continuous viscosity solution of
`\partial_t u + (-\Delta)_3^{1/2} u = f` on `ℝ^2 × [0, 1]`. -/
theorem witness_exists_viscSol_parabolic_dim2 :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.sin (z 0)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.cos (z 1)
    IsBoundedHolderData 1 u₀ ∧ IsBoundedHolderData 1 f ∧
      ∃ u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
        ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, |u (x, t)| ≤ supNorm u₀ + 1 * supNorm f) ∧
        (∀ x, u (x, 0) = u₀ x) ∧
        IsParabolicFracPLapViscSol (1 / 2) 3 1 u₀ f u := by
  intro u₀ f
  have hu₀ : IsBoundedHolderData 1 u₀ := by
    refine isBoundedHolderData_iff.mpr
      ⟨⟨1, by rintro _ ⟨z, _, rfl⟩; exact Real.abs_sin_le_one (z 0)⟩, 1, ?_⟩
    rw [Real.toNNReal_one, holderWith_one, lipschitzWith_iff_dist_le_mul]
    intro x y; rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
  have hf : IsBoundedHolderData 1 f := by
    refine isBoundedHolderData_iff.mpr
      ⟨⟨1, by rintro _ ⟨z, _, rfl⟩; exact Real.abs_cos_le_one (z 1)⟩, 1, ?_⟩
    rw [Real.toNNReal_one, holderWith_one, lipschitzWith_iff_dist_le_mul]
    intro x y; rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (Real.abs_cos_sub_cos_le (x 1) (y 1)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1)
  exact ⟨hu₀, hf, exists_viscSol_parabolic (by norm_num : 1 ≤ 2) (by norm_num) (by norm_num)
    (by norm_num) ⟨zero_lt_one, le_rfl⟩ zero_lt_one hu₀ hf⟩

end Dim2Witness

end Papers.arxiv_2303_02502
end
end
