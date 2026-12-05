/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_07545.AbstractScheme
public import Papers.arxiv_2302_07545.InexactProximal
public import Papers.arxiv_2302_07545.MeritFunction

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Composite Merit Subsequence Continuity, Coercive Sublevel Sets, and 2D KL Benchmark

Subsequence-continuity verification for $\mathcal{F}(u, \rho) = f_0(u) + f_1(u) + \rho^2 / 2$,
coercive sublevel-set boundedness, and the 2D quadratic Kurdyka–Łojasiewicz benchmark in Silvia
Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract convergence framework with
application to inertial inexact forward--backward methods*, Comput. Optim. Appl. **84** (2023),
319--361 (`arXiv:2302.07545v1`), under standard Lean axioms.

## Main declarations
- `tendsto_d_zero_of_sufficientDecrease_meritSandwich`, `tendsto_rho_and_exists_subgrad_zero`,
  `merit_rho_eq_zero_and_tendsto_of_subseq`, `subseqContinuityCond_meritF_of_tendsto_diff`,
  `exists_counterexample_prop_H4_without_b_lower_bound`.
- `HasBoundedSublevels`, `hasBoundedSublevels_iff_tendsto_cobounded`,
  `isBounded_range_of_hasBoundedSublevels_antitone`,
  `isBounded_range_fst_of_hasBoundedSublevels_sufficientDecrease`.
- `quadSmooth2D`, `zeroConvex2D`, `gradient_quadSmooth2D`, `isProperClosedConvex_zeroConvex2D`,
  `isSmoothOnDomainClosure_quadSmooth2D`, `hasLipschitzGradOnDomain_quadSmooth2D`,
  `isCompositeBoundedBelow_quadSmooth2D`, `isKLFunction_quadComposite2D`,
  `isKLFunction_meritF_quadComposite2D`, `isStationaryPoint_quadComposite2D_iff`,
  `hasBoundedSublevels_quadLyapunov2D`.

## Source correspondence (`arXiv:2302.07545v1`)
- `Section_convergence_COAP.tex:399–419`:
  `tendsto_d_zero_of_sufficientDecrease_meritSandwich`, `tendsto_rho_and_exists_subgrad_zero`,
  `merit_rho_eq_zero_and_tendsto_of_subseq`, `subseqContinuityCond_meritF_of_tendsto_diff`,
  `exists_counterexample_prop_H4_without_b_lower_bound`.
- `Section_applications_COAP.tex:215–217`: `quadSmooth2D`, `zeroConvex2D`,
  `gradient_quadSmooth2D`, `isProperClosedConvex_zeroConvex2D`,
  `isSmoothOnDomainClosure_quadSmooth2D`, `hasLipschitzGradOnDomain_quadSmooth2D`,
  `isCompositeBoundedBelow_quadSmooth2D`, `isKLFunction_quadComposite2D`,
  `isKLFunction_meritF_quadComposite2D`, `isStationaryPoint_quadComposite2D_iff`.
- `Section_applications_COAP.tex:219–221`: `HasBoundedSublevels`,
  `hasBoundedSublevels_def`, `hasBoundedSublevels_iff`,
  `hasBoundedSublevels_iff_tendsto_cobounded`, `isBounded_range_of_hasBoundedSublevels_antitone`,
  `isBounded_range_fst_of_hasBoundedSublevels_sufficientDecrease`,
  `hasBoundedSublevels_quadLyapunov2D`.

## Formalization Notes
In `Section_convergence_COAP.tex:401–406` (, `arXiv:2302.07545v1`), only
`\ref{H1}`, `\ref{H2}`, and `\ref{H3}` are assumed (omitting `\ref{H7}`), yet the proof infers
$d_k \to 0$ from `\ref{H1}` and $\|\partial \mathcal{F}(u^{(k)}, \rho^{(k)})\|_- \to 0$ from
`\ref{H3}`. Requiring `0 < sInf (Set.range a)` ensures $d_k \to 0$, and
`0 < sInf (Set.range (fun k ↦ bSeq (k + 1)))` prevents $b_{k+1} \to 0$ from absorbing
$\rho^* \neq 0$ (`exists_counterexample_prop_H4_without_b_lower_bound`). At
`Section_convergence_COAP.tex:428–429` (and in `iPila`), `{a_k}` and `{b_k}` are positive
constants, so both infima are positive.
-/
@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient
/-! ### Composite Merit Subsequence Continuity and Sharpness Counterexample -/
section CompositeSubseqContinuity
private lemma ofReal_norm_eq_coe_nnnorm {F_sp : Type*} [SeminormedAddCommGroup F_sp] (v : F_sp) :
    ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) := by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
private lemma tendsto_finset_sum_zero {α : Type*} (S : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun k ↦ ∑ i ∈ S, f i k) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    simp_rw [Finset.sum_insert ha]; simpa using (hf a (Finset.mem_insert_self a T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Under lower boundedness of `Φ`, `SufficientDecreaseCond`, `0 < sInf (Set.range a)`,
`MeritSandwichCond`, and `RelativeErrorCond` for `meritF (TauCeti.erealCompositeObj f₀ f₁)`, the
squared decrease quantities satisfy `Summable (fun k ↦ d k ^ 2)` and `d k → 0` without requiring
finiteness of `Φ (x 0, s 0)`. -/
theorem tendsto_d_zero_of_sufficientDecrease_meritSandwich
    {H E₃ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f₀ : H → ℝ} {f₁ : H → EReal} {Φ : WithLp 2 (H × E₃) → EReal}
    {x u : ℕ → H} {ρ d a bSeq r : ℕ → ℝ} {s : ℕ → E₃}
    (hbdd : ∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z) (hd : ∀ k, 0 ≤ d k)
    (hdesc : SufficientDecreaseCond Φ x s d a) (ha : 0 < sInf (Set.range a))
    (hms : MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) Φ x u ρ s r)
    (hrel : RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) u ρ d bSeq) :
    Summable (fun k ↦ d k ^ 2) ∧ Tendsto d atTop (𝓝 0) := by
  set F : WithLp 2 (H × ℝ) → EReal := meritF (TauCeti.erealCompositeObj f₀ f₁)
  obtain ⟨M, hM⟩ := hbdd
  have hbot : ∀ z, Φ z ≠ ⊥ := fun z hz ↦ EReal.coe_ne_bot M (le_bot_iff.1 (hz ▸ hM z))
  rcases hrel with ⟨b, hb, ζ, hζ_nn, _, I, _, θ, hθ_nn, _, hbSeq, hslope⟩
  have hF_top : ∀ k, F (WithLp.toLp 2 (u k, ρ k)) ≠ ⊤ := fun k ↦
    let ⟨⟨_, hξ⟩, _⟩ := nonempty_and_mul_toReal_lazySlope_le (hbSeq (k + 1))
      (add_nonneg (mul_nonneg hb.le (Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hθ_nn i hi) (zeroExtendNeg_nonneg hd _))) (hζ_nn (k + 1))) (hslope k)
    mem_effectiveDomain_of_mem_limitingSubdiff hξ
  have hφ_top : ∀ m, Φ (WithLp.toLp 2 (x (m + 1), s (m + 1))) ≠ ⊤ := fun m htop ↦
    hF_top m (top_le_iff.1 (htop ▸ (hms.2.2 m).1))
  let e : ℕ → ℝ := fun m ↦ (Φ (WithLp.toLp 2 (x (m + 1), s (m + 1)))).toReal
  have he_coe : ∀ m, (e m : EReal) = Φ (WithLp.toLp 2 (x (m + 1), s (m + 1))) :=
    fun m ↦ EReal.coe_toReal (hφ_top m) (hbot _)
  have he_ge : ∀ m, M ≤ e m := fun m ↦ EReal.coe_le_coe_iff.1 ((hM _).trans_eq (he_coe m).symm)
  have he_step : ∀ m, e (m + 1) + a (m + 1) * d (m + 1) ^ 2 ≤ e m := fun m ↦
    EReal.coe_le_coe_iff.1 (by simpa only [he_coe, EReal.coe_add] using hdesc.2 (m + 1))
  let δ : ℝ := sInf (Set.range a)
  have hδ_le : ∀ j, δ ≤ a j := fun j ↦
    csInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (hdesc.1 n).le⟩ ⟨j, rfl⟩
  have htel : ∀ N, ∑ m ∈ Finset.range N, (e m - e (m + 1)) = e 0 - e N := fun N ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_succ : Summable (fun m ↦ d (m + 1) ^ 2) := by
    refine summable_of_sum_range_le (fun m ↦ sq_nonneg (d (m + 1))) (c := (e 0 - M) / δ) ?_
    intro N; rw [le_div_iff₀' ha, Finset.mul_sum]
    have hle : ∑ m ∈ Finset.range N, δ * d (m + 1) ^ 2 ≤
        ∑ m ∈ Finset.range N, (e m - e (m + 1)) := Finset.sum_le_sum fun m _ ↦ by
      linarith [he_step m, mul_le_mul_of_nonneg_right (hδ_le (m + 1)) (sq_nonneg (d (m + 1)))]
    linarith [htel N, he_ge N]
  have hsum : Summable (fun k ↦ d k ^ 2) := (summable_nat_add_iff 1).1 hsum_succ
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (d k ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  exact ⟨hsum, hsqrt.congr fun k ↦ Real.sqrt_sq (hd k)⟩
variable {H E₃ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {Φ : WithLp 2 (H × E₃) → EReal}
  {x u : ℕ → H} {ρ d a bSeq r : ℕ → ℝ} {s : ℕ → E₃}
/-- When `f₁` is proper closed convex, `f₀` is continuously differentiable on `Ω₀`, and both
`sInf (Set.range a)` and `sInf (Set.range (fun k ↦ bSeq (k + 1)))` are strictly positive, `ρ → 0`
and there exist composite subgradients `v_hat k` with `‖v_hat k‖ → 0` and
`v_hat k - gradient f₀ (u k) ∈ TauCeti.subdifferential (innerₗ H) f₁ (u k)`. -/
theorem tendsto_rho_and_exists_subgrad_zero
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hbdd : ∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z) (hd : ∀ k, 0 ≤ d k)
    (hdesc : SufficientDecreaseCond Φ x s d a) (ha : 0 < sInf (Set.range a))
    (hms : MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) Φ x u ρ s r)
    (hrel : RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) u ρ d bSeq)
    (hb : 0 < sInf (Set.range (fun k ↦ bSeq (k + 1)))) :
    Tendsto ρ atTop (𝓝 0) ∧ ∃ v_hat : ℕ → H,
      (∀ k, u k ∈ effectiveDomain f₁ ∧
        v_hat k - gradient f₀ (u k) ∈ TauCeti.subdifferential (innerₗ H) f₁ (u k)) ∧
      Tendsto (fun k ↦ ‖v_hat k‖) atTop (𝓝 0) := by
  have hd_zero := (tendsto_d_zero_of_sufficientDecrease_meritSandwich hbdd hd hdesc ha hms hrel).2
  set f : H → EReal := TauCeti.erealCompositeObj f₀ f₁
  set F : WithLp 2 (H × ℝ) → EReal := meritF f
  rcases hrel with ⟨b_c, hb_c, ζ, hζ_nn, hζ_sum, I, _, θ, hθ_nn, _, hbSeq, hslope⟩
  let rhs : ℕ → ℝ := fun k ↦ b_c * ∑ i ∈ I, θ i * zeroExtendNeg d ((k : ℤ) + 1 - i) + ζ (k + 1)
  have hrhs_nn : ∀ k, 0 ≤ rhs k := fun k ↦ add_nonneg (mul_nonneg hb_c.le (Finset.sum_nonneg
    fun i hi ↦ mul_nonneg (hθ_nn i hi) (zeroExtendNeg_nonneg hd _))) (hζ_nn (k + 1))
  have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
    have hlag : Tendsto (fun k : ℕ ↦ ∑ i ∈ I, θ i * zeroExtendNeg d ((k : ℤ) + 1 - i))
        atTop (𝓝 0) := tendsto_finset_sum_zero I fun i _ ↦ by
      have hsh : Tendsto (fun k : ℕ ↦ zeroExtendNeg d ((k : ℤ) + 1 - i)) atTop (𝓝 0) := by
        simp_rw [(fun k : ℕ ↦ by omega : ∀ k : ℕ, ((k : ℤ) + 1 - i) = ((k : ℤ) - (i - 1)))]
        exact tendsto_zeroExtendNeg_atTop hd_zero (i - 1)
      simpa using hsh.const_mul (θ i)
    simpa [rhs] using (hlag.const_mul b_c).add
      ((tendsto_add_atTop_iff_nat 1).2 hζ_sum.tendsto_atTop_zero)
  let β : ℝ := sInf (Set.range (fun k ↦ bSeq (k + 1)))
  have hβ_le : ∀ k, β ≤ bSeq (k + 1) := fun k ↦
    csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (hbSeq (j + 1)).le⟩ ⟨k, rfl⟩
  let z : ℕ → WithLp 2 (H × ℝ) := fun k ↦ WithLp.toLp 2 (u k, ρ k)
  have hsl_bound : ∀ k, (limitingSubdiff F (z k)).Nonempty ∧
      (lazySlope F (z k)).toReal ≤ rhs k / β := fun k ↦
    let ⟨hne, hle⟩ := nonempty_and_mul_toReal_lazySlope_le (hbSeq (k + 1)) (hrhs_nn k) (hslope k)
    ⟨hne, (le_div_iff₀' hb).2 ((mul_le_mul_of_nonneg_right (hβ_le k)
      ENNReal.toReal_nonneg).trans hle)⟩
  have hsl_lim : Tendsto (fun k ↦ (lazySlope F (z k)).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ (hsl_bound k).2)
      (by simpa using hrhs_lim.div_const β)
  have hex_ξ : ∀ k : ℕ, ∃ ξ ∈ limitingSubdiff f (u k), Real.sqrt (‖ξ‖ ^ 2 + (ρ k) ^ 2) <
      (lazySlope F (z k)).toReal + (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : lazySlope F (z k) <
        ENNReal.ofReal ((lazySlope F (z k)).toReal + (1 : ℝ) / ((k : ℝ) + 1)) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (lazySlope_ne_top_iff.2 (hsl_bound k).1)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (lt_add_of_pos_right _ (by positivity))
    rw [lazySlope_def, sInf_lt_iff] at hlt; obtain ⟨_, ⟨ζ_k, hζ_mem, rfl⟩, hζ_lt⟩ := hlt
    dsimp only at hζ_lt; rw [← ofReal_norm_eq_coe_nnnorm] at hζ_lt
    obtain ⟨ξ, hξ, rfl⟩ := mem_limitingSubdiff_meritF_iff.1 hζ_mem
    exact ⟨ξ, hξ, norm_meritCovector_eq_sqrt (ρ k) ξ ▸
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hζ_lt⟩
  choose ξ hξ_mem hξ_lt using hex_ξ
  have hupper_lim : Tendsto (fun k : ℕ ↦ (lazySlope F (z k)).toReal + (1 : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 0) := by simpa using hsl_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs]; exact (Real.sqrt_sq_eq_abs (ρ k)).symm.trans_le
        ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans (hξ_lt k).le))
      hupper_lim)
  let v_hat : ℕ → H := fun k ↦ (InnerProductSpace.toDual ℝ H).symm (ξ k)
  have hv_lim : Tendsto (fun k ↦ ‖v_hat k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans (hξ_lt k).le))
      hupper_lim
  refine ⟨hρ_lim, v_hat, fun k ↦ ⟨?_, ?_⟩, hv_lim⟩
  · have hdom := mem_effectiveDomain_of_mem_limitingSubdiff (hξ_mem k)
    rwa [effectiveDomain_erealCompositeObj] at hdom
  · rw [← toDual_mem_limitingSubdiff_erealCompositeObj_iff hf₁ hsm,
      (InnerProductSpace.toDual ℝ H).apply_symm_apply]; exact hξ_mem k

/-- **Composite merit subsequence continuity**: along any subsequence `φ_sub` with
`(x (φ_sub j), ρ (φ_sub j)) → (x_star, ρ_star)` and `‖u (φ_sub j) - x (φ_sub j)‖ → 0`,
`ρ_star = 0` and `meritF (TauCeti.erealCompositeObj f₀ f₁) (u (φ_sub j), ρ (φ_sub j))` converges
to `meritF (TauCeti.erealCompositeObj f₀ f₁) (x_star, ρ_star)`. -/
theorem merit_rho_eq_zero_and_tendsto_of_subseq
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hbdd : ∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z) (hd : ∀ k, 0 ≤ d k)
    (hdesc : SufficientDecreaseCond Φ x s d a) (ha : 0 < sInf (Set.range a))
    (hms : MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) Φ x u ρ s r)
    (hrel : RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) u ρ d bSeq)
    (hb : 0 < sInf (Set.range (fun k ↦ bSeq (k + 1))))
    {φ_sub : ℕ → ℕ} {x_star : H} {ρ_star : ℝ} (hmono : StrictMono φ_sub)
    (hsub : Tendsto (fun j ↦ WithLp.toLp 2 (x (φ_sub j), ρ (φ_sub j))) atTop
      (𝓝 (WithLp.toLp 2 (x_star, ρ_star))))
    (hdiff : Tendsto (fun j ↦ ‖u (φ_sub j) - x (φ_sub j)‖) atTop (𝓝 0)) :
    ρ_star = 0 ∧ Tendsto (fun j ↦ meritF (TauCeti.erealCompositeObj f₀ f₁)
        (WithLp.toLp 2 (u (φ_sub j), ρ (φ_sub j)))) atTop
      (𝓝 (meritF (TauCeti.erealCompositeObj f₀ f₁) (WithLp.toLp 2 (x_star, ρ_star)))) := by
  obtain ⟨hρ_zero, v_hat, hv_mem, hv_zero⟩ :=
    tendsto_rho_and_exists_subgrad_zero hf₁ hsm hbdd hd hdesc ha hms hrel hb
  have hx_lim : Tendsto (fun j ↦ x (φ_sub j)) atTop (𝓝 x_star) :=
    ((WithLp.continuous_fst 2 H ℝ).tendsto (WithLp.toLp 2 (x_star, ρ_star))).comp hsub
  have hρ_sub : Tendsto (fun j ↦ ρ (φ_sub j)) atTop (𝓝 ρ_star) :=
    ((WithLp.continuous_snd 2 H ℝ).tendsto (WithLp.toLp 2 (x_star, ρ_star))).comp hsub
  have hρ_star : ρ_star = 0 := tendsto_nhds_unique hρ_sub (hρ_zero.comp hmono.tendsto_atTop)
  have hu_lim : Tendsto (fun j ↦ u (φ_sub j)) atTop (𝓝 x_star) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hdiff).add hx_lim
  let z_star : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x_star, ρ_star)
  let w_pt : ℕ → WithLp 2 (H × ℝ) := fun j ↦ WithLp.toLp 2 (u (φ_sub j), ρ (φ_sub j))
  have hw_lim : Tendsto w_pt atTop (𝓝 z_star) :=
    ((WithLp.homeomorphProd 2 H ℝ).symm.continuous.tendsto (x_star, ρ_star)).comp
      (hu_lim.prodMk_nhds hρ_sub)
  set F : WithLp 2 (H × ℝ) → EReal := meritF (TauCeti.erealCompositeObj f₀ f₁)
  have hlsc_F := lowerSemicontinuous_meritF (lowerSemicontinuous_erealCompositeObj hf₁ hsm)
  refine ⟨hρ_star, ?_⟩
  by_cases hx_top : f₁ x_star = ⊤
  · have hFz_top : F z_star = ⊤ := by
      dsimp only [F, z_star]
      rw [meritF_apply, TauCeti.erealCompositeObj_eq_top_iff.2 hx_top, EReal.top_add_coe]
    rw [hFz_top, EReal.tendsto_nhds_top_iff_real]; intro c
    exact hw_lim.eventually (hlsc_F z_star (c : EReal)
      (hFz_top.symm ▸ EReal.coe_lt_top c : (c : EReal) < F z_star))
  · have hcd : ContDiffAt ℝ 1 f₀ x_star := hsm.contDiffAt_of_mem_effectiveDomain hx_top
    have hf₀_lim : Tendsto (fun j ↦ f₀ (u (φ_sub j))) atTop (𝓝 (f₀ x_star)) :=
      hcd.continuousAt.tendsto.comp hu_lim
    have hgrad_lim : Tendsto (fun j ↦ gradient f₀ (u (φ_sub j))) atTop (𝓝 (gradient f₀ x_star)) :=
      ((hcd.gradient_right (m := 0) (by simp)).continuousAt.tendsto).comp hu_lim
    have hv_sub : Tendsto (fun j ↦ v_hat (φ_sub j)) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.2 hv_zero).comp hmono.tendsto_atTop
    let w_sub : ℕ → H := fun j ↦ v_hat (φ_sub j) - gradient f₀ (u (φ_sub j))
    have hw_sub_lim : Tendsto w_sub atTop (𝓝 (-gradient f₀ x_star)) := by
      simpa [w_sub] using hv_sub.sub hgrad_lim
    have hinner_lim : Tendsto (fun j ↦ ⟪x_star - u (φ_sub j), w_sub j⟫) atTop (𝓝 0) := by
      have hdx : Tendsto (fun j ↦ x_star - u (φ_sub j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := x_star)).sub hu_lim
      simpa using Filter.Tendsto.inner (𝕜 := ℝ) hdx hw_sub_lim
    let val : ℕ → ℝ := fun j ↦
      f₀ (u (φ_sub j)) + (f₁ (u (φ_sub j))).toReal + 1 / 2 * ρ (φ_sub j) ^ 2
    let val_star : ℝ := f₀ x_star + (f₁ x_star).toReal + 1 / 2 * ρ_star ^ 2
    have hval_coe : ∀ j, (val j : EReal) = F (w_pt j) := fun j ↦ by
      conv_rhs => dsimp only [F, w_pt]; rw [meritF_apply, TauCeti.erealCompositeObj_def,
        ← EReal.coe_toReal (hv_mem (φ_sub j)).1 (hf₁.ne_bot _), ← EReal.coe_add, ← EReal.coe_add]
    have hstar_coe : (val_star : EReal) = F z_star := by
      conv_rhs => dsimp only [F, z_star]; rw [meritF_apply, TauCeti.erealCompositeObj_def,
        ← EReal.coe_toReal hx_top (hf₁.ne_bot x_star), ← EReal.coe_add, ← EReal.coe_add]
    let up : ℕ → ℝ := fun j ↦ f₀ (u (φ_sub j)) + (f₁ x_star).toReal -
      ⟪x_star - u (φ_sub j), w_sub j⟫ + 1 / 2 * ρ (φ_sub j) ^ 2
    have hval_le_up : ∀ j, val j ≤ up j := fun j ↦ by
      have hsubg := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
        hf₁.ne_bot (hv_mem (φ_sub j)).1).1 (hv_mem (φ_sub j)).2 x_star hx_top
      rw [innerₗ_apply_apply] at hsubg; dsimp only [val, up]; linarith
    have hup_lim : Tendsto up atTop (𝓝 val_star) := by
      simpa [up, val_star] using
        ((hf₀_lim.add (tendsto_const_nhds (x := (f₁ x_star).toReal))).sub hinner_lim).add
          ((hρ_sub.pow 2).const_mul (2⁻¹ : ℝ))
    have hval_lim : Tendsto val atTop (𝓝 val_star) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hev_lo : ∀ᶠ j in atTop, val_star - ε < val j := by
        have hlt : ((val_star - ε : ℝ) : EReal) < F z_star := by
          rw [← hstar_coe, EReal.coe_lt_coe_iff]; linarith
        filter_upwards [hw_lim.eventually (hlsc_F z_star _ hlt)] with j hj
        exact EReal.coe_lt_coe_iff.1 ((hj : ((val_star - ε : ℝ) : EReal) < F (w_pt j)).trans_eq
          (hval_coe j).symm)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hev_lo.and (hup_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right val_star hε))))
      refine ⟨N, fun j hj ↦ ?_⟩; obtain ⟨hlo, hhi⟩ := hN j hj; rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hval_le_up j]⟩
    change Tendsto (fun j ↦ F (w_pt j)) atTop (𝓝 (F z_star))
    rw [← hstar_coe]; exact ((continuous_coe_real_ereal.tendsto val_star).comp hval_lim).congr
      hval_coe

/-- Global `SubseqContinuityCond` corollary for `meritF (TauCeti.erealCompositeObj f₀ f₁)` when
`‖u k - x k‖ → 0` as `k → ∞`. -/
theorem subseqContinuityCond_meritF_of_tendsto_diff
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hbdd : ∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z) (hd : ∀ k, 0 ≤ d k)
    (hdesc : SufficientDecreaseCond Φ x s d a) (ha : 0 < sInf (Set.range a))
    (hms : MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) Φ x u ρ s r)
    (hrel : RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) u ρ d bSeq)
    (hb : 0 < sInf (Set.range (fun k ↦ bSeq (k + 1))))
    (hdiff : Tendsto (fun k ↦ ‖u k - x k‖) atTop (𝓝 0)) :
    SubseqContinuityCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) x u ρ :=
  fun _ _ _ hmono hsub ↦
    let hdiff_sub := hdiff.comp hmono.tendsto_atTop
    ⟨hdiff_sub, (merit_rho_eq_zero_and_tendsto_of_subseq hf₁ hsm hbdd hd hdesc ha hms hrel hb
      hmono hsub hdiff_sub).2⟩
end CompositeSubseqContinuity

section PropH4Counterexample
/-- **Sharpness counterexample without `0 < sInf (Set.range (fun k ↦ bSeq (k + 1)))`**: on
`H = E₃ = ℝ` with $f_0(t) = \tfrac{1}{2}t^2$, $f_1 \equiv 0$, and
$\Phi(x, s) = \tfrac{1}{2}x^2 + \tfrac{1}{2} + (1 + s^2)^{-1}$, all composite regularity,
properness, lower semicontinuity, and lower boundedness hypotheses on `Φ`,
`SufficientDecreaseCond` with `0 < sInf (Set.range a)`, `MeritSandwichCond`, and
`RelativeErrorCond` hold while `(x j, ρ j) → (0, 1)`, `‖u j - x j‖ → 0`, and `ρ_star = 1 ≠ 0`. -/
theorem exists_counterexample_prop_H4_without_b_lower_bound :
    ∃ (f₀ : ℝ → ℝ) (f₁ : ℝ → EReal) (Φ : WithLp 2 (ℝ × ℝ) → EReal)
      (x u ρ s d a bSeq r : ℕ → ℝ) (φ_sub : ℕ → ℕ) (x_star ρ_star : ℝ),
      IsProperClosedConvex f₁ ∧ IsSmoothOnDomainClosure f₀ f₁ Set.univ ∧
        HasLipschitzGradOnDomain f₀ f₁ 1 ∧ IsCompositeBoundedBelow f₀ f₁ ∧
        IsProperPotential Φ ∧ LowerSemicontinuous Φ ∧ (∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z) ∧
        (∀ k, 0 ≤ d k) ∧ SufficientDecreaseCond Φ x s d a ∧ 0 < sInf (Set.range a) ∧
        MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) Φ x u ρ s r ∧
        RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) u ρ d bSeq ∧
        StrictMono φ_sub ∧
        Tendsto (fun j ↦ WithLp.toLp 2 (x (φ_sub j), ρ (φ_sub j))) atTop
          (𝓝 (WithLp.toLp 2 (x_star, ρ_star))) ∧
        Tendsto (fun j ↦ ‖u (φ_sub j) - x (φ_sub j)‖) atTop (𝓝 0) ∧ ρ_star ≠ 0 := by
  let f₀ : ℝ → ℝ := fun t ↦ 1 / 2 * t ^ 2; let f₁ : ℝ → EReal := fun _ ↦ 0
  let φ_real : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ 1 / 2 * z.fst ^ 2 + 1 / 2 + 1 / (1 + z.snd ^ 2)
  let Φ : WithLp 2 (ℝ × ℝ) → EReal := fun z ↦ (φ_real z : EReal)
  let g : ℕ → ℝ := fun k ↦ 1 / (1 + (k : ℝ) ^ 2)
  have hg_pos : ∀ k, 0 < g k := fun k ↦ by dsimp only [g]; positivity
  have hg_le1 : ∀ k, g k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [sq_nonneg (k : ℝ)]) (by positivity)
  have hg_strict : ∀ k, g (k + 1) < g k := fun k ↦ by
    dsimp only [g]; have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; nlinarith)
  let x : ℕ → ℝ := fun _ ↦ 0; let u : ℕ → ℝ := fun _ ↦ 0; let s : ℕ → ℝ := fun k ↦ (k : ℝ)
  let ρ : ℕ → ℝ := fun k ↦ Real.sqrt (1 + 2 * g (k + 1))
  let d : ℕ → ℝ := fun k ↦ Real.sqrt (g k - g (k + 1))
  let a : ℕ → ℝ := fun _ ↦ 1; let r : ℕ → ℝ := fun _ ↦ 0
  let bSeq : ℕ → ℝ := fun k ↦ Nat.casesOn k 1 d
  have hf₁ : IsProperClosedConvex f₁ :=
    ⟨isProperPotential_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩,
      lowerSemicontinuous_const, fun ⟨_, _⟩ hr₁ ⟨_, _⟩ hr₂ _ _ hc₁ hc₂ _ ↦
        EReal.coe_nonneg.2 (add_nonneg (mul_nonneg hc₁ (EReal.coe_nonneg.1 hr₁))
          (mul_nonneg hc₂ (EReal.coe_nonneg.1 hr₂)))⟩
  have hsm : IsSmoothOnDomainClosure f₀ f₁ Set.univ :=
    ⟨isOpen_univ, subset_univ _, (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 2)).contDiffOn⟩
  have hgrad_f₀ : ∀ t : ℝ, gradient f₀ t = t := fun t ↦ by
    have heq : f₀ = fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by ext y; simp [f₀, Real.norm_eq_abs]
    rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hlip : HasLipschitzGradOnDomain f₀ f₁ 1 :=
    ⟨one_pos, fun t₁ _ t₂ _ ↦ by rw [hgrad_f₀, hgrad_f₀, one_mul]⟩
  have hcomp_bdd : IsCompositeBoundedBelow f₀ f₁ := ⟨0, fun t ↦ by
    rw [TauCeti.erealCompositeObj_def, add_zero, EReal.coe_le_coe_iff]; dsimp [f₀]; positivity⟩
  have hΦ_prop : IsProperPotential Φ :=
    isProperPotential_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hΦ_cont : Continuous φ_real :=
    ((continuous_const.mul ((WithLp.continuous_fst 2 ℝ ℝ).pow 2)).add continuous_const).add
      (continuous_const.div (continuous_const.add ((WithLp.continuous_snd 2 ℝ ℝ).pow 2))
        fun _ ↦ by positivity)
  have hΦ_lsc : LowerSemicontinuous Φ :=
    (continuous_coe_real_ereal.comp hΦ_cont).lowerSemicontinuous
  have hΦ_bdd : ∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z := ⟨1 / 2, fun z ↦ EReal.coe_le_coe_iff.2 (by
    dsimp only [φ_real]; have h1 : 0 ≤ 1 / 2 * z.fst ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (1 + z.snd ^ 2) := by positivity
    linarith)⟩
  have hd_pos : ∀ k, 0 < d k := fun k ↦ Real.sqrt_pos.2 (sub_pos.2 (hg_strict k))
  have hΦ_val : ∀ k, Φ (WithLp.toLp 2 (x k, s k)) = ((1 / 2 + g k : ℝ) : EReal) := fun k ↦ by
    dsimp only [Φ, φ_real, x, s, g]; rw [WithLp.toLp_fst, WithLp.toLp_snd]; congr 1; ring
  have hdesc : SufficientDecreaseCond Φ x s d a := ⟨fun _ ↦ one_pos, fun k ↦ by
    rw [hΦ_val (k + 1), hΦ_val k, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [a, d]; rw [one_mul, Real.sq_sqrt (sub_pos.2 (hg_strict k)).le]; linarith⟩
  have hms : MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) Φ x u ρ s r := by
    refine ⟨fun _ ↦ le_rfl, tendsto_const_nhds, fun k ↦ ?_⟩
    have hmerit_eq : meritF (TauCeti.erealCompositeObj f₀ f₁) (WithLp.toLp 2 (u k, ρ k)) =
        ((1 / 2 + g (k + 1) : ℝ) : EReal) := by
      rw [meritF_apply, TauCeti.erealCompositeObj_def]; dsimp only [f₀, f₁, u, ρ]
      rw [add_zero, ← EReal.coe_add, Real.sq_sqrt (by linarith [hg_pos (k + 1)])]; congr 1; ring
    rw [hmerit_eq, hΦ_val (k + 1), hΦ_val k]; dsimp only [r]; rw [EReal.coe_zero, add_zero]
    exact ⟨le_rfl, EReal.coe_le_coe_iff.2 (by linarith [hg_strict k])⟩
  have hrel : RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) u ρ d bSeq := by
    refine ⟨2, zero_lt_two, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, {1},
      Finset.singleton_nonempty 1, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp,
      fun k ↦ by cases k with | zero => exact one_pos | succ n => exact hd_pos n, fun k ↦ ?_⟩
    have h0_stat : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff (TauCeti.erealCompositeObj f₀ f₁) (u k) := by
      dsimp only [u]; refine isStationaryPoint_of_isLocalMin
        (TauCeti.erealCompositeObj_ne_bot (fun _ ↦ EReal.zero_ne_bot) 0)
        (mt TauCeti.erealCompositeObj_eq_top_iff.1 EReal.zero_ne_top)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, add_zero, add_zero,
        EReal.coe_le_coe_iff]; dsimp only [f₀]; linarith [sq_nonneg y]
    have hsl_le := lazySlope_meritF_le_of_mem (z := WithLp.toLp 2 (u k, ρ k)) h0_stat
    have hρ_le2 : ‖(0 : ℝ →L[ℝ] ℝ)‖ + |ρ k| ≤ 2 := by
      rw [norm_zero, zero_add, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (by linarith [hg_le1 (k + 1)])).trans_eq (Real.sqrt_sq zero_le_two)
    have hprod : ENNReal.ofReal (bSeq (k + 1)) *
        lazySlope (meritF (TauCeti.erealCompositeObj f₀ f₁)) (WithLp.toLp 2 (u k, ρ k)) ≤
        ENNReal.ofReal (2 * d k) := by
      change ENNReal.ofReal (d k) * _ ≤ _
      exact (mul_le_mul_right (hsl_le.trans (ENNReal.ofReal_le_ofReal hρ_le2)) _).trans_eq
        (by rw [← ENNReal.ofReal_mul (hd_pos k).le, mul_comm])
    refine hprod.trans_eq ?_; congr 1
    rw [Finset.sum_singleton, one_mul, add_sub_cancel_right, zeroExtendNeg_natCast, add_zero]
  have hg_lim : Tendsto (fun j ↦ g (j + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hg_pos (j + 1)).le) (fun j ↦ by
      dsimp only [g]; have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      exact one_div_le_one_div_of_le (by positivity)
        (by push_cast; nlinarith [sq_nonneg (j : ℝ)]))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ_lim : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun j ↦ 1 + 2 * g (j + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hg_lim.const_mul 2)
    simpa [ρ, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hz_lim : Tendsto (fun j ↦ WithLp.toLp 2 (x j, ρ j)) atTop (𝓝 (WithLp.toLp 2 (0, 1))) :=
    ((WithLp.homeomorphProd 2 ℝ ℝ).symm.continuous.tendsto (0, 1)).comp
      (tendsto_const_nhds.prodMk_nhds hρ_lim)
  exact ⟨f₀, f₁, Φ, x, u, ρ, s, d, a, bSeq, r, id, 0, 1, hf₁, hsm, hlip, hcomp_bdd, hΦ_prop,
    hΦ_lsc, hΦ_bdd, fun k ↦ (hd_pos k).le, hdesc, by simp [a, Set.range_const], hms, hrel,
    strictMono_id, hz_lim, by simp [u, x], one_ne_zero⟩
end PropH4Counterexample

/-! ### Coercive Sublevel-Set Boundedness -/
section BoundedSublevels
/-- An extended-real functional `Φ : E → EReal` has *bounded sublevel sets* (is coercive) if every
real sublevel set `{z : E | Φ z ≤ (c : EReal)}` is bounded in `E`. -/
def HasBoundedSublevels {E : Type*} [Bornology E] (Φ : E → EReal) : Prop :=
  ∀ c : ℝ, Bornology.IsBounded {z : E | Φ z ≤ (c : EReal)}
/-- Definitional unfolding of `HasBoundedSublevels`. -/
theorem hasBoundedSublevels_def {E : Type*} [Bornology E] (Φ : E → EReal) :
    HasBoundedSublevels Φ = ∀ c : ℝ, Bornology.IsBounded {z : E | Φ z ≤ (c : EReal)} := rfl
/-- Equivalence characterization of `HasBoundedSublevels`. -/
@[simp, grind =] theorem hasBoundedSublevels_iff {E : Type*} [Bornology E] {Φ : E → EReal} :
    HasBoundedSublevels Φ ↔ ∀ c : ℝ, Bornology.IsBounded {z : E | Φ z ≤ (c : EReal)} := Iff.rfl
/-- `HasBoundedSublevels Φ` holds iff `Φ` tends to `⊤` along `Bornology.cobounded E`. -/
theorem hasBoundedSublevels_iff_tendsto_cobounded {E : Type*} [Bornology E] {Φ : E → EReal} :
    HasBoundedSublevels Φ ↔ Tendsto Φ (Bornology.cobounded E) (𝓝 ⊤) := by
  rw [hasBoundedSublevels_iff, EReal.tendsto_nhds_top_iff_real]; refine forall_congr' fun c ↦ ?_
  rw [Bornology.isBounded_def, Filter.eventually_iff]
  have hcompl : {z : E | Φ z ≤ (c : EReal)}ᶜ = {z : E | (c : EReal) < Φ z} := by ext z; simp
  rw [hcompl]
/-- Any sequence `z : ℕ → E` with `Φ (z 0) ≠ ⊤` and `Φ (z (k + 1)) ≤ Φ (z k)` along a functional
with bounded sublevel sets has bounded range. -/
theorem isBounded_range_of_hasBoundedSublevels_antitone {E : Type*} [Bornology E]
    {Φ : E → EReal} {z : ℕ → E} (hsub : HasBoundedSublevels Φ)
    (htop : Φ (z 0) ≠ ⊤) (hstep : ∀ k, Φ (z (k + 1)) ≤ Φ (z k)) :
    Bornology.IsBounded (Set.range z) := by
  have hanti : Antitone (fun k ↦ Φ (z k)) := antitone_nat_of_succ_le hstep
  let c : ℝ := (Φ (z 0)).toReal
  have hc : Φ (z 0) ≤ (c : EReal) := by
    cases h0 : Φ (z 0) using EReal.rec with
    | bot => exact bot_le | top => exact False.elim (htop h0) | coe r => simp [c, h0]
  refine (hsub c).subset ?_; rintro _ ⟨k, rfl⟩; exact (hanti (Nat.zero_le k)).trans hc
/-- If `Φ : WithLp 2 (E₁ × E₃) → EReal` has bounded sublevel sets, `Φ (x 0, s 0) ≠ ⊤`, and
`SufficientDecreaseCond Φ x s d a` holds, then both the joint trajectory `(x k, s k)` and the
primal trajectory `x k` are bounded. -/
theorem isBounded_range_fst_of_hasBoundedSublevels_sufficientDecrease
    {E₁ E₃ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₃]
    {Φ : WithLp 2 (E₁ × E₃) → EReal} {x : ℕ → E₁} {s : ℕ → E₃} {d a : ℕ → ℝ}
    (hsub : HasBoundedSublevels Φ) (htop : Φ (WithLp.toLp 2 (x 0, s 0)) ≠ ⊤)
    (hdesc : SufficientDecreaseCond Φ x s d a) :
    Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, s k))) ∧
      Bornology.IsBounded (Set.range x) := by
  let z : ℕ → WithLp 2 (E₁ × E₃) := fun k ↦ WithLp.toLp 2 (x k, s k)
  have hbdd_z : Bornology.IsBounded (Set.range z) :=
    isBounded_range_of_hasBoundedSublevels_antitone hsub htop fun k ↦ (le_add_of_nonneg_right
      (EReal.coe_nonneg.2 (mul_nonneg (hdesc.1 k).le (sq_nonneg (d k))))).trans (hdesc.2 k)
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hbdd_z
  refine ⟨hbdd_z, Metric.isBounded_iff.2 ⟨C, ?_⟩⟩; rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  have hle : dist (x j) (x k) ≤ dist (z j) (z k) := by
    rw [WithLp.prod_dist_eq_of_L2]; exact (Real.sqrt_sq dist_nonneg).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  exact hle.trans (hC (mem_range_self j) (mem_range_self k))
end BoundedSublevels

/-! ### Shared 2D Kurdyka–Łojasiewicz Composite Benchmark -/
section QuadBenchmark2D
/-- Canonical smooth convex quadratic benchmark $f_0(x) = \frac{1}{2}\|x\|^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadSmooth2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 / 2 * ‖x‖ ^ 2
/-- Definitional unfolding of `quadSmooth2D`. -/
theorem quadSmooth2D_def :
    quadSmooth2D = fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * ‖x‖ ^ 2 := rfl
/-- Pointwise evaluation of `quadSmooth2D`. -/
@[simp, grind =] theorem quadSmooth2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadSmooth2D x = 1 / 2 * ‖x‖ ^ 2 := rfl
/-- Zero extended-real regularizer $f_1 \equiv 0$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def zeroConvex2D : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
/-- Definitional unfolding of `zeroConvex2D`. -/
theorem zeroConvex2D_def : zeroConvex2D = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EReal) := rfl
/-- Pointwise evaluation of `zeroConvex2D`. -/
@[simp, grind =] theorem zeroConvex2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    zeroConvex2D x = 0 := rfl
/-- Exact gradient `∇ quadSmooth2D x = x` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp] theorem gradient_quadSmooth2D (x : EuclideanSpace ℝ (Fin 2)) :
    gradient quadSmooth2D x = x := by
  have heq : quadSmooth2D = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; simp
  rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]
/-- `zeroConvex2D` is proper, lower semicontinuous, and epigraphically convex. -/
theorem isProperClosedConvex_zeroConvex2D : IsProperClosedConvex zeroConvex2D :=
  ⟨isProperPotential_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩,
    lowerSemicontinuous_const, fun ⟨_, _⟩ hr₁ ⟨_, _⟩ hr₂ _ _ ha hb _ ↦
      EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hr₁))
        (mul_nonneg hb (EReal.coe_nonneg.1 hr₂)))⟩
/-- `quadSmooth2D` is $C^1$ on `Set.univ` containing `closure (effectiveDomain zeroConvex2D)`. -/
theorem isSmoothOnDomainClosure_quadSmooth2D :
    IsSmoothOnDomainClosure quadSmooth2D zeroConvex2D Set.univ :=
  ⟨isOpen_univ, subset_univ _, (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn⟩
/-- `gradient quadSmooth2D` is `1`-Lipschitz on `effectiveDomain zeroConvex2D`. -/
theorem hasLipschitzGradOnDomain_quadSmooth2D :
    HasLipschitzGradOnDomain quadSmooth2D zeroConvex2D 1 :=
  ⟨one_pos, fun x _ y _ ↦ by rw [gradient_quadSmooth2D, gradient_quadSmooth2D, one_mul]⟩
/-- `TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D` is bounded below by `0`. -/
theorem isCompositeBoundedBelow_quadSmooth2D :
    IsCompositeBoundedBelow quadSmooth2D zeroConvex2D := ⟨0, fun x ↦ by
  rw [TauCeti.erealCompositeObj_def, zeroConvex2D_apply, add_zero, EReal.coe_le_coe_iff,
    quadSmooth2D_apply]; positivity⟩
private noncomputable def euclideanFin2EquivNestedWithLp :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] WithLp 2 (WithLp 2 (Unit × ℝ) × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 ((), x 0), x 1)
  invFun z := WithLp.toLp 2 ![z.fst.snd, z.snd]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ rfl; apply WithLp.ofLp_injective 2; ext; rfl
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ rfl; apply WithLp.ofLp_injective 2; ext; rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ rfl; apply WithLp.ofLp_injective 2; ext; rfl
  continuous_toFun := (WithLp.prod_continuous_toLp 2 (WithLp 2 (Unit × ℝ)) ℝ).comp
    (((WithLp.prod_continuous_toLp 2 Unit ℝ).comp
      (continuous_const.prodMk (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (WithLp.continuous_snd 2 Unit ℝ).comp
        (WithLp.continuous_fst 2 (WithLp 2 (Unit × ℝ)) ℝ)
    · exact WithLp.continuous_snd 2 (WithLp 2 (Unit × ℝ)) ℝ)
/-- `TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D` satisfies `IsKLFunction`. -/
theorem isKLFunction_quadComposite2D :
    IsKLFunction (TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D) := by
  let q0 : Unit → EReal := fun _ ↦ 0
  have hq0_kl : IsSubdiffKLFun q0 := by
    rw [isSubdiffKLFun_iff]; intro _ _
    refine hasLocalSubdiffKLAt_iff.2 ⟨EReal.zero_ne_bot, EReal.zero_ne_top, Set.univ,
      Filter.univ_mem, 1, TauCeti.lojasiewiczProfile 1 0, satisfiesSubdiffKLOn_iff.2
        ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos ⟨le_rfl, zero_lt_one⟩,
          fun y _ _ _ hyval ↦ ?_⟩⟩
    dsimp only [q0] at hyval; exact False.elim ((lt_irrefl (0 : ℝ)) (by simpa using hyval.1))
  have heq : TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D =
      meritF (meritF q0) ∘ euclideanFin2EquivNestedWithLp := by
    ext x; rw [TauCeti.erealCompositeObj_def, zeroConvex2D_apply, add_zero, quadSmooth2D_apply,
      Function.comp_apply]
    change ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) =
      meritF (meritF q0) (WithLp.toLp 2 (WithLp.toLp 2 ((), x 0), x 1))
    rw [meritF_apply, meritF_apply]; dsimp only [q0]
    rw [zero_add, ← EReal.coe_add, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    congr 1; simp [Real.norm_eq_abs, mul_add]
  refine (isKLFunction_iff_isSubdiffKLFun
    (TauCeti.erealCompositeObj_ne_bot isProperClosedConvex_zeroConvex2D.ne_bot)).2 ?_
  rw [heq, isSubdiffKLFun_comp_continuousLinearEquiv]
  exact isSubdiffKLFun_meritF (isSubdiffKLFun_meritF hq0_kl)
/-- `meritF (TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D)` satisfies `IsKLFunction`. -/
theorem isKLFunction_meritF_quadComposite2D :
    IsKLFunction (meritF (TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D)) :=
  isKLFunction_meritF isKLFunction_quadComposite2D
/-- Stationarity for `TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D` holds iff `x = 0`. -/
theorem isStationaryPoint_quadComposite2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsStationaryPoint (TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D) x ↔ x = 0 := by
  rw [isStationaryPoint_erealCompositeObj_iff isProperClosedConvex_zeroConvex2D
    isSmoothOnDomainClosure_quadSmooth2D, gradient_quadSmooth2D, TauCeti.mem_subdifferential_iff]
  simp only [zeroConvex2D_apply, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top,
    zero_add, innerₗ_apply_apply, EReal.coe_nonpos, true_and]
  refine ⟨fun h ↦ ?_, fun h y ↦ by rw [h]; simp⟩
  have h0 := h 0; rw [zero_sub, real_inner_self_nonpos] at h0; exact neg_eq_zero.1 h0
/-- For `0 < δ`, the 2D quadratic Lyapunov potential has bounded sublevel sets. -/
theorem hasBoundedSublevels_quadLyapunov2D {δ : ℝ} (hδ : 0 < δ) :
    HasBoundedSublevels (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
      TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D z.fst +
        ((δ * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)) := by
  intro c; let M : ℝ := max c 0
  let B : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    Metric.closedBall 0 (Real.sqrt ((6 + 2 / δ) * M))
  refine (Metric.isBounded_closedBall : Bornology.IsBounded B).subset fun z hz ↦ ?_
  change TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D z.fst +
    ((δ * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) ≤ (c : EReal) at hz
  rw [TauCeti.erealCompositeObj_def, zeroConvex2D_apply, add_zero, quadSmooth2D_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
  have hfst_sq : ‖z.fst‖ ^ 2 ≤ 2 * M := by
    have hnn : 0 ≤ δ * ‖z.fst - z.snd‖ ^ 2 := by positivity
    linarith [le_max_left c 0]
  have hdiff_sq : ‖z.fst - z.snd‖ ^ 2 ≤ M / δ := by
    rw [le_div_iff₀' hδ]; linarith [sq_nonneg ‖z.fst‖, le_max_left c 0]
  have hsnd_le : ‖z.snd‖ ≤ ‖z.fst‖ + ‖z.fst - z.snd‖ := by
    simpa [sub_sub_cancel] using norm_sub_le z.fst (z.fst - z.snd)
  have hsnd_sq : ‖z.snd‖ ^ 2 ≤ 2 * ‖z.fst‖ ^ 2 + 2 * ‖z.fst - z.snd‖ ^ 2 := by
    nlinarith [sq_le_sq' (by linarith [norm_nonneg z.snd]) hsnd_le,
      sq_nonneg (‖z.fst‖ - ‖z.fst - z.snd‖)]
  have hnorm_sq : ‖z‖ ^ 2 ≤ (6 + 2 / δ) * M := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; have hdiv : 2 * (M / δ) = 2 / δ * M := by ring
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]; exact Real.le_sqrt_of_sq_le hnorm_sq
end QuadBenchmark2D
end Papers.arxiv_2302_07545
