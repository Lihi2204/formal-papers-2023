module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.RegularizationMollify

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Regularization Limit Passage: Weak Convergence and Pointwise Gradient Convergence

Abstract limit-passage machinery for Section 3 (`Lemma 3.1 (i)`) of
Bildhauer & Fuchs (`arXiv:2301.01072v1`). Re-exports `exists_mollified_seq_of_energy_class` and
`integrableOn_and_integral_le_of_ae_tendsto_gradient` from `RegularizationMollify.lean`, and proves
`weak_convergence_and_ae_grad_of_energy_limit`:

For any sequence $u_m \in W^{1,q}(D) \cap E_f(D)$ on a ball $D = B_R(x_0) \Subset \Omega$ with
$u_m - \varphi_m \in W^{1,q}_0(D)$, $|u_m| \le M_0$ a.e., $\varphi_m \to u$ strongly in
$W^{1,q}(D)$, and $\limsup J[u_m, D] \le J[u, D]$ where $u$ is a local minimizer on $\Omega$:
1. $u_m \rightharpoonup u$ weakly in $W^{1,q}(D)$ (full sequence),
2. $J[u_m, D] \to J[u, D]$ (full sequence), and
3. $\nabla u_{\sigma(m)} \to \nabla u$ pointwise a.e. on $D$ along a subsequence $\sigma$.

## Main declarations

* `Papers.arxiv_2301_01072.weak_convergence_and_ae_grad_of_energy_limit`: weak $W^{1,q}(D)$
  convergence, energy convergence, and a.e. gradient convergence (`Lemma 3.1 (i)`).

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 3 (`\label{regular}`, `Lemma \ref{regular lem 1}`, `(\ref{regular 1})`):
    `weak_convergence_and_ae_grad_of_energy_limit`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section LimitHelpers

/-- Weak convergence is preserved under averaging with the limit. -/
private lemma weak_tendsto_midpoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x_seq : ℕ → X} {x₀ : X}
    (h : Tendsto (fun m ↦ toWeakSpace ℝ X (x_seq m)) atTop (𝓝 (toWeakSpace ℝ X x₀))) :
    Tendsto (fun m ↦ toWeakSpace ℝ X ((1 / 2 : ℝ) • x_seq m + (1 / 2 : ℝ) • x₀)) atTop
      (𝓝 (toWeakSpace ℝ X x₀)) := by
  have h1 := (h.const_smul (1 / 2 : ℝ)).add
    (tendsto_const_nhds (x := (1 / 2 : ℝ) • toWeakSpace ℝ X x₀))
  have hlim : (1 / 2 : ℝ) • toWeakSpace ℝ X x₀ + (1 / 2 : ℝ) • toWeakSpace ℝ X x₀ =
      toWeakSpace ℝ X x₀ := by
    rw [← add_smul]; norm_num
  rw [hlim] at h1
  exact h1.congr fun m ↦ by simp only [map_add, map_smul]

/-- Weak sequential compactness on a closed ball in a closed submodule of a reflexive Banach
space, preserving membership of differences in a closed convex set. -/
private lemma submodule_weak_subseq_limit_mem_closed_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hS_closed : IsClosed (S : Set E))
    (hreflE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set S} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    {B : ℝ} {x_seq φ : ℕ → S} {x₀ : S}
    (hx_bdd : ∀ m, x_seq m ∈ Metric.closedBall (0 : S) B)
    (hφ : Tendsto (fun m ↦ ‖φ m - x₀‖) atTop (𝓝 0))
    (hbc : ∀ m, x_seq m - φ m ∈ C)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ v : S, v - x₀ ∈ C ∧ ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun m ↦ toWeakSpace ℝ S (x_seq (σ (τ m)))) atTop (𝓝 (toWeakSpace ℝ S v)) := by
  have hreflS : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) :=
    Submodule.surjective_inclusionInDoubleDual S hS_closed hreflE
  have hcomp := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hreflS (0 : S) B)
  obtain ⟨v_w, hv_mem, τ, hτ, hv_tendsto⟩ :=
    hcomp (fun m ↦ ⟨x_seq (σ m), hx_bdd (σ m), rfl⟩)
  obtain ⟨v, _, rfl⟩ := hv_mem
  have hφ_weak : Tendsto (fun m ↦ toWeakSpace ℝ S (φ (σ (τ m)))) atTop
      (𝓝 (toWeakSpace ℝ S x₀)) :=
    (toWeakSpaceCLM ℝ S).continuous.continuousAt.tendsto.comp
      ((tendsto_iff_norm_sub_tendsto_zero.mpr hφ).comp (hσ.comp hτ).tendsto_atTop)
  have hdiff_weak : Tendsto (fun m ↦ toWeakSpace ℝ S (x_seq (σ (τ m)) - φ (σ (τ m)))) atTop
      (𝓝 (toWeakSpace ℝ S (v - x₀))) := by
    have h := hv_tendsto.sub hφ_weak
    simpa only [Function.comp_apply, map_sub] using h
  have hv_bc : v - x₀ ∈ C :=
    Convex.mem_of_tendsto_weak hC_conv hC_closed (fun m ↦ hbc (σ (τ m))) hdiff_weak
  exact ⟨v, hv_bc, τ, hτ, hv_tendsto⟩

/-- Urysohn subsequence principle in an arbitrary topological space. -/
private lemma tendsto_of_subseq_tendsto {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {a : α}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun m ↦ x (σ (τ m))) atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨σ, hσ, hσ_not⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨τ, _, hτ_tend⟩ := h σ hσ
  obtain ⟨m, hm⟩ := (hτ_tend.eventually hU).exists
  exact hσ_not (τ m) hm

/-- Strict convexity midpoint-excess criterion: if `h : ℝ → ℝ` is `C²` with `h'' > 0` everywhere,
then `(h (a m) + h b) / 2 - h ((a m + b) / 2) → 0` forces `a m → b`. -/
private lemma tendsto_of_midpoint_excess_tendsto_zero {h : ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 h) (hpos : ∀ t : ℝ, 0 < deriv (deriv h) t)
    {b : ℝ} {a : ℕ → ℝ}
    (hex : Tendsto (fun m ↦ (h (a m) + h b) / 2 - h ((a m + b) / 2)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 b) := by
  let ex : ℝ → ℝ := fun t ↦ (h t + h b) / 2 - h ((t + b) / 2)
  have hsc : StrictConvexOn ℝ univ h :=
    strictConvexOn_of_deriv2_pos convex_univ hc2.continuous.continuousOn fun x _ ↦ by
      simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id_eq] using hpos x
  have hdh_strictMono : StrictMono (deriv h) :=
    strictMono_of_deriv_pos fun x ↦ hpos x
  have hex_deriv : ∀ t, deriv ex t = (deriv h t - deriv h ((t + b) / 2)) / 2 := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (h s + h b) / 2) (deriv h t / 2) t :=
      ((hc2.differentiable (by decide) t).hasDerivAt.add_const (h b)).div_const 2
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (s + b) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).add_const b).div_const 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ h ((s + b) / 2))
        (deriv h ((t + b) / 2) * (1 / 2)) t :=
      (hc2.differentiable (by decide) ((t + b) / 2)).hasDerivAt.comp t hd_lin
    have hfun : ex = (fun s : ℝ ↦ (h s + h b) / 2) - (fun s : ℝ ↦ h ((s + b) / 2)) := rfl
    rw [hfun, (hd1.sub hd2).deriv]
    ring
  have hex_cont : Continuous ex :=
    ((hc2.continuous.add continuous_const).div_const 2).sub
      (hc2.continuous.comp ((continuous_id.add continuous_const).div_const 2))
  have hex_mono_right : StrictMonoOn ex (Ici b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici b) hex_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [hex_deriv]
    have hlt : (t + b) / 2 < t := by linarith
    have := hdh_strictMono hlt
    linarith
  have hex_anti_left : StrictAntiOn ex (Iic b) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic b) hex_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Iic, mem_Iio] at ht
    rw [hex_deriv]
    have hlt : t < (t + b) / 2 := by linarith
    have := hdh_strictMono hlt
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos_r : 0 < ex (b + ε) := by
    have h1 := hsc.2 (mem_univ (b + ε)) (mem_univ b) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    dsimp [ex]
    have heq : (1 / 2 : ℝ) * (b + ε) + (1 / 2 : ℝ) * b = (b + ε + b) / 2 := by ring
    rw [heq] at h1
    linarith
  have hpos_l : 0 < ex (b - ε) := by
    have h1 := hsc.2 (mem_univ (b - ε)) (mem_univ b) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    dsimp [ex]
    have heq : (1 / 2 : ℝ) * (b - ε) + (1 / 2 : ℝ) * b = (b - ε + b) / 2 := by ring
    rw [heq] at h1
    linarith
  let δ : ℝ := min (ex (b - ε)) (ex (b + ε))
  have hδ : 0 < δ := lt_min hpos_l hpos_r
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hex) δ hδ
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlt : ex (a m) < δ := by
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  rcases le_or_gt b (a m) with hba | hab
  · have ha_ge : b + ε ≤ a m := by rw [abs_of_nonneg (by linarith)] at hge; linarith
    have hmono := hex_mono_right.monotoneOn (by simp [hε.le] : b + ε ∈ Ici b) hba ha_ge
    linarith [min_le_right (ex (b - ε)) (ex (b + ε))]
  · have ha_le : a m ≤ b - ε := by rw [abs_of_neg (by linarith)] at hge; linarith
    have hanti := hex_anti_left.antitoneOn hab.le (by simp [hε.le] : b - ε ∈ Iic b) ha_le
    linarith [min_le_left (ex (b - ε)) (ex (b + ε))]

/-- Uniform `W^{1,q}(D)` closed-ball bound from uniform `L^∞` and `splittingEnergy` bounds. -/
private lemma w1p_ball_bound_of_energy_and_linf {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_fin : volume (D : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {M0 E_cap : ℝ} (hM0 : 0 ≤ M0) (hE_cap_nn : 0 ≤ E_cap)
    {u1 : W1p volume D 1} {uq : W1p volume D q}
    (hval : W1p.value uq =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u1)
    (hgrad : W1p.gradient uq =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u1)
    (hlinf : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))), |W1p.value u1 x| ≤ M0)
    (hE : IsInEnergyClass f D u1) (hE_le : splittingEnergy f D u1 ≤ E_cap)
    {Cq : ℝ} (hCq : 0 < Cq)
    (hcoerc : ∀ Z : EuclideanSpace ℝ (Fin n),
      ‖Z‖ ^ q.toReal ≤ Cq * (1 + splittingIntegrand f Z)) :
    ‖uq‖ ≤ M0 * (volume.real (D : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 / q.toReal) +
      (Cq * (volume.real (D : Set (EuclideanSpace ℝ (Fin n))) + E_cap)) ^ (1 / q.toReal) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hq_top hq1
  have hqr_pos : 0 < q.toReal := zero_lt_one.trans hqr_gt1
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hval_le : ‖W1p.value uq‖ ≤ M0 * (volume.real Ds) ^ (1 / q.toReal) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (Lp.aestronglyMeasurable _),
      ← ENNReal.toReal_rpow]
    have h1 : (∫⁻ x in Ds, ‖W1p.value uq x‖ₑ ^ q.toReal) ≤
        ENNReal.ofReal (M0 ^ q.toReal) * volume Ds := by
      calc
        (∫⁻ x in Ds, ‖W1p.value uq x‖ₑ ^ q.toReal)
          ≤ ∫⁻ _ in Ds, ENNReal.ofReal (M0 ^ q.toReal) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hval, hlinf] with x h1 h2
              rw [h1, ← ofReal_norm, Real.norm_eq_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr_pos.le]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h2 hqr_pos.le)
        _ = ENNReal.ofReal (M0 ^ q.toReal) * volume Ds := by rw [setLIntegral_const]
    have h2 : (∫⁻ x in Ds, ‖W1p.value uq x‖ₑ ^ q.toReal).toReal ≤
        M0 ^ q.toReal * volume.real Ds := by
      have hfin : ENNReal.ofReal (M0 ^ q.toReal) * volume Ds ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin.ne
      calc
        (∫⁻ x in Ds, ‖W1p.value uq x‖ₑ ^ q.toReal).toReal
          ≤ (ENNReal.ofReal (M0 ^ q.toReal) * volume Ds).toReal := ENNReal.toReal_mono hfin h1
        _ = M0 ^ q.toReal * volume.real Ds := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hM0 _)]; rfl
    calc
      ((∫⁻ x in Ds, ‖W1p.value uq x‖ₑ ^ q.toReal).toReal) ^ (1 / q.toReal)
        ≤ (M0 ^ q.toReal * volume.real Ds) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg h2 (by positivity)
      _ = (M0 ^ q.toReal) ^ (1 / q.toReal) * (volume.real Ds) ^ (1 / q.toReal) :=
            Real.mul_rpow (Real.rpow_nonneg hM0 _) ENNReal.toReal_nonneg
      _ = M0 * (volume.real Ds) ^ (1 / q.toReal) := by
            rw [← Real.rpow_mul hM0, mul_one_div_cancel hqr_pos.ne', Real.rpow_one]
  have hgrad_le : ‖W1p.gradient uq‖ ≤ (Cq * (volume.real Ds + E_cap)) ^ (1 / q.toReal) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (Lp.aestronglyMeasurable _),
      ← ENNReal.toReal_rpow]
    have hdom_int : IntegrableOn (fun x ↦ Cq * (1 + splittingIntegrand f (W1p.gradient u1 x)))
        Ds volume :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := hD_fin.ne)
        (hC := eNorm_ne_top)).add ((isInEnergyClass_def f D u1).mp hE)).const_mul Cq
    have h1 : (∫⁻ x in Ds, ‖W1p.gradient uq x‖ₑ ^ q.toReal) ≤
        ENNReal.ofReal (Cq * (volume.real Ds + E_cap)) := by
      calc
        (∫⁻ x in Ds, ‖W1p.gradient uq x‖ₑ ^ q.toReal)
          ≤ ∫⁻ x in Ds, ENNReal.ofReal (Cq * (1 + splittingIntegrand f (W1p.gradient u1 x))) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hgrad] with x hx
              rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr_pos.le]
              exact ENNReal.ofReal_le_ofReal (hcoerc _)
        _ = ENNReal.ofReal (∫ x in Ds, Cq * (1 + splittingIntegrand f (W1p.gradient u1 x))) :=
              (ofReal_integral_eq_lintegral_ofReal hdom_int (Filter.Eventually.of_forall fun _ ↦
                mul_nonneg hCq.le (add_nonneg zero_le_one
                  (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)))).symm
        _ ≤ ENNReal.ofReal (Cq * (volume.real Ds + E_cap)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_const_mul, integral_add
                (integrableOn_const (C := (1 : ℝ)) (hs := hD_fin.ne) (hC := eNorm_ne_top))
                ((isInEnergyClass_def f D u1).mp hE),
                setIntegral_const, smul_eq_mul, mul_one]
              rw [splittingEnergy_def] at hE_le
              exact mul_le_mul_of_nonneg_left (by linarith) hCq.le
    have h2 : (∫⁻ x in Ds, ‖W1p.gradient uq x‖ₑ ^ q.toReal).toReal ≤
        Cq * (volume.real Ds + E_cap) := by
      calc
        (∫⁻ x in Ds, ‖W1p.gradient uq x‖ₑ ^ q.toReal).toReal
          ≤ (ENNReal.ofReal (Cq * (volume.real Ds + E_cap))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = Cq * (volume.real Ds + E_cap) :=
              ENNReal.toReal_ofReal (mul_nonneg hCq.le (add_nonneg ENNReal.toReal_nonneg hE_cap_nn))
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg h2 (by positivity)
  exact (W1p.norm_le_norm_value_add_norm_gradient uq).trans (add_le_add hval_le hgrad_le)

/-- `W1p.ofExponentLEL` maps `W^{1,q}_0(D)` into `W^{1,1}_0(D)` on a finite-measure open set. -/
private lemma ofExponentLEL_mem_w1p0Submodule {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (h1_le_q : (1 : ℝ≥0∞) ≤ q)
    {z : W1p volume D q} (hz : z ∈ w1p0Submodule volume D q) :
    W1p.ofExponentLEL h1_le_q z ∈ w1p0Submodule volume D 1 := by
  have hclosed : IsClosed ((W1p.ofExponentLEL (mu := volume) (Omega := D) h1_le_q) ⁻¹'
      (w1p0Submodule volume D 1 : Set (W1p volume D 1))) :=
    (w1p0Submodule volume D 1).isClosed.preimage (W1p.ofExponentLEL h1_le_q).continuous
  refine w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) hz
  change W1p.ofExponentLEL h1_le_q (W1p.ofTestFunctionₗ volume D q ψ) ∈ w1p0Submodule volume D 1
  have heq : W1p.ofExponentLEL h1_le_q (W1p.ofTestFunctionₗ volume D q ψ) =
      W1p.ofTestFunctionₗ volume D 1 ψ := by
    apply W1p.ext
    · apply Lp.ext_iff.mpr
      rw [W1p.value_ofExponentLEL]
      filter_upwards [Filter.EventuallyEq.of_eq
          (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) h1_le_q
            (W1p.value (W1p.ofTestFunctionₗ volume D q ψ))),
        W1p.value_ofTestFunctionₗ_ae (p := q) ψ, W1p.value_ofTestFunctionₗ_ae (p := 1) ψ] with
        x h1 h2 h3
      rw [h1, h2, h3]
    · apply Lp.ext_iff.mpr
      rw [W1p.gradient_ofExponentLEL, W1p.gradient_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ]
      filter_upwards [Filter.EventuallyEq.of_eq
          (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) h1_le_q (gradientTestFunctionLp (mu := volume) q ψ)),
        gradientTestFunctionLp_apply_ae q ψ, gradientTestFunctionLp_apply_ae 1 ψ] with x h1 h2 h3
      rw [h1, h2, h3]
  rw [heq]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

/-- Local-minimality comparison on an open `D ⊆ ball x₀ R` with `closedBall x₀ R ⊆ Ω`. -/
private lemma localMinimizer_energy_le_of_w1p0 {n : ℕ}
    {Ω D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ}
    {u : W1p volume Ω 1} (hmin : IsLocalMinimizer f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hD_ball : (D : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball x₀ R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (h1_le_q : (1 : ℝ≥0∞) ≤ q)
    {u_q v_q : W1p volume D q}
    (hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    (hv_bc : v_q - u_q ∈ w1p0Submodule volume D q)
    (hv_int : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient v_q x))
      (D : Set (EuclideanSpace ℝ (Fin n))) volume) :
    (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (W1p.gradient u x)) ≤
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (W1p.gradient v_q x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  have hD_fin : volume Ds < ⊤ := (measure_mono hD_ball).trans_lt measure_ball_lt_top
  have hD_fin_inst : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin⟩
  have hD_sub_Ω : D ≤ Ω := hD_ball.trans (ball_subset_closedBall.trans hDΩ)
  let d1 : W1p0 volume D 1 :=
    ⟨W1p.ofExponentLEL h1_le_q (v_q - u_q), ofExponentLEL_mem_w1p0Submodule h1_le_q hv_bc⟩
  let dΩ : W1p volume Ω 1 := (W1p0.extendByZeroL hD_sub_Ω d1 : W1p volume Ω 1)
  let w : W1p volume Ω 1 := u + dΩ
  have hdΩ_val_ae : (W1p.value dΩ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      Ds.indicator (W1p.value (d1 : W1p volume D 1)) := by
    change (W1p.value (W1p0.extendByZeroL hD_sub_Ω d1 : W1p volume Ω 1) : E → ℝ) =ᵐ[_] _
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ D.isOpen.nullMeasurableSet hD_sub_Ω _
  have hdΩ_grad_ae : (W1p.gradient dΩ : E → E) =ᵐ[volume.restrict (Ω : Set E)]
      Ds.indicator (W1p.gradient (d1 : W1p volume D 1)) := by
    change (W1p.gradient (W1p0.extendByZeroL hD_sub_Ω d1 : W1p volume Ω 1) : E → E) =ᵐ[_] _
    rw [W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ D.isOpen.nullMeasurableSet hD_sub_Ω _
  have hw_val_ae : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      x ∉ Metric.closedBall x₀ R → W1p.value u x = W1p.value w x := by
    have hadd : (W1p.value w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        (W1p.value u : E → ℝ) + (W1p.value dΩ : E → ℝ) := by
      dsimp only [w]; rw [W1p.value_add]; exact Lp.coeFn_add _ _
    filter_upwards [hadd, hdΩ_val_ae] with x h1 h2 hx
    have hxD : x ∉ Ds := fun h ↦ hx (ball_subset_closedBall (hD_ball h))
    simp only [Pi.add_apply] at h1
    rw [h1, h2, indicator_of_notMem hxD, add_zero]
  have hw_grad_add : (W1p.gradient w : E → E) =ᵐ[volume.restrict (Ω : Set E)]
      (W1p.gradient u : E → E) + (W1p.gradient dΩ : E → E) := by
    dsimp only [w]; rw [W1p.gradient_add]; exact Lp.coeFn_add _ _
  have hw_grad_D : (W1p.gradient w : E → E) =ᵐ[volume.restrict Ds] W1p.gradient v_q := by
    have hd1_grad : (W1p.gradient (d1 : W1p volume D 1) : E → E) =ᵐ[volume.restrict Ds]
        (W1p.gradient v_q : E → E) - (W1p.gradient u_q : E → E) := by
      change (W1p.gradient (W1p.ofExponentLEL h1_le_q (v_q - u_q)) : E → E) =ᵐ[_] _
      rw [W1p.gradient_ofExponentLEL, W1p.gradient_sub]
      exact (Filter.EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL h1_le_q _)).trans
        (Lp.coeFn_sub _ _)
    filter_upwards [hw_grad_add.filter_mono (ae_mono (Measure.restrict_mono hD_sub_Ω le_rfl)),
      hdΩ_grad_ae.filter_mono (ae_mono (Measure.restrict_mono hD_sub_Ω le_rfl)),
      hd1_grad, hu_q_grad, ae_restrict_mem D.isOpen.measurableSet] with x h1 h2 h3 h4 hxD
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h3
    rw [h1, h2, indicator_of_mem hxD, h3, h4]
    abel
  have hw_grad_compl : ∀ᵐ x ∂volume.restrict ((Ω : Set E) \ Ds),
      W1p.gradient w x = W1p.gradient u x := by
    filter_upwards [hw_grad_add.filter_mono (ae_mono (Measure.restrict_mono sdiff_subset le_rfl)),
      hdΩ_grad_ae.filter_mono (ae_mono (Measure.restrict_mono sdiff_subset le_rfl)),
      ae_restrict_mem (Ω.isOpen.measurableSet.diff D.isOpen.measurableSet)] with x h1 h2 hx
    simp only [Pi.add_apply] at h1
    rw [h1, h2, indicator_of_notMem hx.2, add_zero]
  have hE_u_Ω : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x)) (Ω : Set E) volume :=
    (isInEnergyClass_def f Ω u).mp hmin.isInEnergyClass
  have hE_w_D : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient w x)) Ds volume :=
    hv_int.congr_fun_ae (by filter_upwards [hw_grad_D] with x hx; rw [hx])
  have hE_w_diff : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient w x))
      ((Ω : Set E) \ Ds) volume :=
    (hE_u_Ω.mono_set sdiff_subset).congr_fun_ae
      (by filter_upwards [hw_grad_compl] with x hx; rw [hx])
  have hset_eq : (Ω : Set E) = Ds ∪ ((Ω : Set E) \ Ds) := (union_sdiff_cancel hD_sub_Ω).symm
  have hE_w : IsInEnergyClass f Ω w := by
    rw [isInEnergyClass_def]
    exact (hE_w_D.union hE_w_diff).mono_set hset_eq.subset
  have hmin_le : splittingEnergy f Ω u ≤ splittingEnergy f Ω w :=
    ((isLocalMinimizer_def f Ω u).mp hmin).2 w hE_w
      ⟨Metric.closedBall x₀ R, hDΩ, isCompact_closedBall x₀ R, hw_val_ae⟩
  rw [splittingEnergy_def, splittingEnergy_def] at hmin_le
  have hset_ae : (Ω : Set E) =ᵐ[volume] Ds ∪ ((Ω : Set E) \ Ds) := by nth_rw 1 [hset_eq]
  have hsplit_u : (∫ x in (Ω : Set E), splittingIntegrand f (W1p.gradient u x)) =
      (∫ x in Ds, splittingIntegrand f (W1p.gradient u x)) +
        ∫ x in (Ω : Set E) \ Ds, splittingIntegrand f (W1p.gradient u x) := by
    rw [setIntegral_congr_set hset_ae]
    exact setIntegral_union disjoint_sdiff_self_right
      (Ω.isOpen.measurableSet.diff D.isOpen.measurableSet)
      (hE_u_Ω.mono_set hD_sub_Ω) (hE_u_Ω.mono_set sdiff_subset)
  have hsplit_w : (∫ x in (Ω : Set E), splittingIntegrand f (W1p.gradient w x)) =
      (∫ x in Ds, splittingIntegrand f (W1p.gradient v_q x)) +
        ∫ x in (Ω : Set E) \ Ds, splittingIntegrand f (W1p.gradient u x) := by
    have h1 : (∫ x in Ds, splittingIntegrand f (W1p.gradient w x)) =
        ∫ x in Ds, splittingIntegrand f (W1p.gradient v_q x) :=
      integral_congr_ae (by filter_upwards [hw_grad_D] with x hx; rw [hx])
    have h2 : (∫ x in (Ω : Set E) \ Ds, splittingIntegrand f (W1p.gradient w x)) =
        ∫ x in (Ω : Set E) \ Ds, splittingIntegrand f (W1p.gradient u x) :=
      integral_congr_ae (by filter_upwards [hw_grad_compl] with x hx; rw [hx])
    rw [setIntegral_congr_set hset_ae,
      setIntegral_union disjoint_sdiff_self_right
        (Ω.isOpen.measurableSet.diff D.isOpen.measurableSet) hE_w_D hE_w_diff,
      h1, h2]
  linarith only [hmin_le, hsplit_u, hsplit_w]

/-- Uniqueness of the Dirichlet minimizer on `D ⊆ ball x₀ R` by strict convexity + Poincaré. -/
private lemma localMinimizer_unique_of_w1p0 {n : ℕ} (hn : 1 ≤ n)
    {Ω D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hmin : IsLocalMinimizer f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hD_ball : (D : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball x₀ R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (h1_le_q : (1 : ℝ≥0∞) ≤ q)
    {u_q v_q : W1p volume D q}
    (hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    (hv_bc : v_q - u_q ∈ w1p0Submodule volume D q)
    (hv_int : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient v_q x))
      (D : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hle : (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient v_q x)) ≤
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (W1p.gradient u x)) :
    v_q = u_q := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  let E_star : ℝ := ∫ x in Ds, splittingIntegrand f (W1p.gradient u x)
  have hge := localMinimizer_energy_le_of_w1p0 hmin hD_ball hDΩ h1_le_q hu_q_grad hv_bc hv_int
  have heq : (∫ x in Ds, splittingIntegrand f (W1p.gradient v_q x)) = E_star :=
    le_antisymm hle hge
  let mid : W1p volume D q := (1 / 2 : ℝ) • v_q + (1 / 2 : ℝ) • u_q
  have hmid_bc : mid - u_q ∈ w1p0Submodule volume D q := by
    have hrew : mid - u_q = (1 / 2 : ℝ) • (v_q - u_q) := by dsimp [mid]; module
    rw [hrew]; exact (w1p0Submodule volume D q).smul_mem _ hv_bc
  have hmid_grad_ae : (W1p.gradient mid : E → E) =ᵐ[volume.restrict Ds]
      fun x ↦ (1 / 2 : ℝ) • W1p.gradient v_q x + (1 / 2 : ℝ) • W1p.gradient u_q x := by
    dsimp only [mid]
    rw [W1p.gradient_add, W1p.gradient_smul, W1p.gradient_smul]
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • W1p.gradient v_q) ((1 / 2 : ℝ) • W1p.gradient u_q),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient v_q),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u_q)] with x h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3
    rw [h1, h2, h3]
  have hsc_f : StrictConvexOn ℝ univ (splittingIntegrand f) :=
    strictConvexOn_splittingIntegrand fun i ↦ strictConvexOn_of_regularGrowth (hf i)
  have hE_u_Ω : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x)) (Ω : Set E) volume :=
    (isInEnergyClass_def f Ω u).mp hmin.isInEnergyClass
  have hE_u_D : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u_q x)) Ds volume :=
    (hE_u_Ω.mono_set (hD_ball.trans (ball_subset_closedBall.trans hDΩ))).congr_fun_ae
      (by filter_upwards [hu_q_grad] with x hx; rw [hx])
  have hdom_int : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient v_q x) +
      (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient u_q x)) Ds volume :=
    (hv_int.const_mul (1 / 2 : ℝ)).add (hE_u_D.const_mul (1 / 2 : ℝ))
  have hmid_int : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient mid x)) Ds volume := by
    refine hdom_int.mono'
      ((contDiff_splittingIntegrand fun i ↦ (hf i).contDiff).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient mid))) ?_
    filter_upwards [hmid_grad_ae] with x hx
    rw [Real.norm_of_nonneg (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _), hx]
    simpa only [smul_eq_mul] using
      hsc_f.convexOn.2 (mem_univ (W1p.gradient v_q x)) (mem_univ (W1p.gradient u_q x))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_ge : E_star ≤ ∫ x in Ds, splittingIntegrand f (W1p.gradient mid x) :=
    localMinimizer_energy_le_of_w1p0 hmin hD_ball hDΩ h1_le_q hu_q_grad hmid_bc hmid_int
  have hEq_uq : (∫ x in Ds, splittingIntegrand f (W1p.gradient u_q x)) = E_star :=
    integral_congr_ae (by filter_upwards [hu_q_grad] with x hx; rw [hx])
  have hexcess_int_le : (∫ x in Ds, ((1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient v_q x) +
      (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient u_q x) -
      splittingIntegrand f (W1p.gradient mid x))) ≤ 0 := by
    rw [integral_sub hdom_int hmid_int,
      integral_add (hv_int.const_mul (1 / 2 : ℝ)) (hE_u_D.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, hEq_uq, heq]
    linarith only [hmid_ge]
  have hexcess_nn : ∀ᵐ x ∂volume.restrict Ds,
      0 ≤ (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient v_q x) +
        (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient u_q x) -
        splittingIntegrand f (W1p.gradient mid x) := by
    filter_upwards [hmid_grad_ae] with x hx
    rw [hx]
    have h1 := hsc_f.convexOn.2 (mem_univ (W1p.gradient v_q x)) (mem_univ (W1p.gradient u_q x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    linarith
  have hexcess_zero : (fun x ↦ (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient v_q x) +
      (1 / 2 : ℝ) * splittingIntegrand f (W1p.gradient u_q x) -
      splittingIntegrand f (W1p.gradient mid x)) =ᵐ[volume.restrict Ds] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hexcess_nn (hdom_int.sub hmid_int)).mp
      (le_antisymm hexcess_int_le (integral_nonneg_of_ae hexcess_nn))
  have hgrad_eq_ae : W1p.gradient v_q =ᵐ[volume.restrict Ds] W1p.gradient u_q := by
    filter_upwards [hexcess_zero, hmid_grad_ae] with x hx0 hxm
    by_contra hne
    have hlt := hsc_f.2 (mem_univ (W1p.gradient v_q x)) (mem_univ (W1p.gradient u_q x)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [Pi.zero_apply] at hx0
    rw [hxm] at hx0
    simp only [smul_eq_mul] at hlt
    linarith
  have hgrad_sub_zero : W1p.gradient (v_q - u_q) = 0 := by
    apply Lp.ext_iff.mpr
    have hsub : (W1p.gradient (v_q - u_q) : E → E) =ᵐ[volume.restrict Ds]
        (W1p.gradient v_q : E → E) - (W1p.gradient u_q : E → E) := by
      rw [W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hgrad_eq_ae, Lp.coeFn_zero E q (volume.restrict Ds)] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, sub_self, h3, Pi.zero_apply]
  have hval_sub_zero : W1p.value (v_q - u_q) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (c := x₀) (R := R) (Omega := D) hD_ball hv_bc
    rw [hgrad_sub_zero, norm_zero, mul_zero] at hpoinc
    exact norm_le_zero_iff.mp hpoinc
  exact sub_eq_zero.mp (W1p.ext
    (hval_sub_zero.trans W1p.value_zero.symm)
    (hgrad_sub_zero.trans W1p.gradient_zero.symm))

/-- Extract a subsequence with pointwise a.e. gradient convergence from weak `W^{1,q}` convergence
and energy convergence via midpoint excess in `L¹`. -/
private lemma ae_grad_tendsto_subseq_of_energy_limit {n : ℕ}
    {Ω D : Opens (EuclideanSpace ℝ (Fin n))} (hD_sub_Ω : D ≤ Ω)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hE_u : IsInEnergyClass f Ω u)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0)
    {u_q : W1p volume D q}
    (hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    {u_seq : ℕ → W1p volume D 1}
    {u_seq_q : ℕ → W1p volume D q}
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    (hweak_full : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)))
    (hE_full : Tendsto (fun m ↦ splittingEnergy f D (u_seq m)) atTop
      (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient u x)))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun m ↦ W1p.gradient (u_seq (σ m)) x) atTop (𝓝 (W1p.gradient u x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  let E_star : ℝ := ∫ x in Ds, splittingIntegrand f (W1p.gradient u x)
  let mid_q : ℕ → W1p volume D q := fun m ↦ (1 / 2 : ℝ) • u_seq_q m + (1 / 2 : ℝ) • u_q
  have hmid_weak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (mid_q m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)) :=
    weak_tendsto_midpoint hweak_full
  have hE_u_D : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient u x)) Ds volume :=
    ((isInEnergyClass_def f Ω u).mp hE_u).mono_set hD_sub_Ω
  have hconv_f : ConvexOn ℝ univ (splittingIntegrand f) :=
    convexOn_splittingIntegrand fun i ↦ (strictConvexOn_of_regularGrowth (hf i)).convexOn
  let g_ex : ℕ → E → ℝ := fun m x ↦
    (splittingIntegrand f (W1p.gradient (u_seq m) x) +
      splittingIntegrand f (W1p.gradient u x)) / 2 -
    splittingIntegrand f ((1 / 2 : ℝ) • W1p.gradient (u_seq m) x + (1 / 2 : ℝ) • W1p.gradient u x)
  have hg_nn : ∀ m x, 0 ≤ g_ex m x := fun m x ↦ by
    dsimp [g_ex]
    have h := hconv_f.2 (mem_univ (W1p.gradient (u_seq m) x)) (mem_univ (W1p.gradient u x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    linarith
  have hmid_grad_ae : ∀ m, (W1p.gradient (mid_q m) : E → E) =ᵐ[volume.restrict Ds]
      fun x ↦ (1 / 2 : ℝ) • W1p.gradient (u_seq m) x + (1 / 2 : ℝ) • W1p.gradient u x := fun m ↦ by
    dsimp only [mid_q]
    rw [W1p.gradient_add, W1p.gradient_smul, W1p.gradient_smul]
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • W1p.gradient (u_seq_q m))
        ((1 / 2 : ℝ) • W1p.gradient u_q),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient (u_seq_q m)),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u_q), hseq_grad m, hu_q_grad] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3
    rw [h1, h2, h3, h4, h5]
  have havg_int : ∀ m, IntegrableOn (fun x ↦ (splittingIntegrand f (W1p.gradient (u_seq m) x) +
      splittingIntegrand f (W1p.gradient u x)) / 2) Ds volume := fun m ↦
    (((isInEnergyClass_def f D (u_seq m)).mp (hseq_E m)).add hE_u_D).div_const 2
  have hmid_int : ∀ m, IntegrableOn (fun x ↦
      splittingIntegrand f ((1 / 2 : ℝ) • W1p.gradient (u_seq m) x +
        (1 / 2 : ℝ) • W1p.gradient u x)) Ds volume := fun m ↦ by
    refine (havg_int m).mono'
      ((contDiff_splittingIntegrand fun i ↦ (hf i).contDiff).continuous.comp_aestronglyMeasurable
        (((Lp.aestronglyMeasurable (W1p.gradient (u_seq m))).const_smul (1 / 2 : ℝ)).add
          (((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hD_sub_Ω le_rfl)).const_smul (1 / 2 : ℝ)))) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _)]
    have h := hg_nn m x; dsimp [g_ex] at h
    linarith
  have hg_int_tendsto : Tendsto (fun m ↦ ∫ x in Ds, g_ex m x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hE_full) (ε / 2) (half_pos hε)
    have hmid_low : ∀ᶠ m in atTop, E_star - ε / 2 <
        ∫ x in Ds, splittingIntegrand f ((1 / 2 : ℝ) • W1p.gradient (u_seq m) x +
          (1 / 2 : ℝ) • W1p.gradient u x) := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      obtain ⟨σ, hσ, hσ_le⟩ := Filter.extraction_of_frequently_atTop hnot
      have hlsc := splittingEnergy_weak_lsc hf hq0 (hmid_weak.comp hσ.tendsto_atTop)
        (M := max (E_star - ε / 2) 0) (le_max_right _ _) fun m ↦ by
        have hint_m : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient (mid_q (σ m)) x))
            Ds volume :=
          (hmid_int (σ m)).congr_fun_ae
            (by filter_upwards [hmid_grad_ae (σ m)] with x hx; rw [hx])
        have heq_m : (∫ x in Ds, splittingIntegrand f (W1p.gradient (mid_q (σ m)) x)) =
            ∫ x in Ds, splittingIntegrand f ((1 / 2 : ℝ) • W1p.gradient (u_seq (σ m)) x +
              (1 / 2 : ℝ) • W1p.gradient u x) :=
          integral_congr_ae (by filter_upwards [hmid_grad_ae (σ m)] with x hx; rw [hx])
        exact ⟨hint_m, heq_m.le.trans ((not_lt.mp (hσ_le m)).trans (le_max_left _ _))⟩
      have h0_le : 0 ≤ E_star - ε / 2 := by
        have := not_lt.mp (hσ_le 0)
        have hnn : 0 ≤ ∫ x in Ds, splittingIntegrand f ((1 / 2 : ℝ) • W1p.gradient (u_seq (σ 0)) x +
            (1 / 2 : ℝ) • W1p.gradient u x) :=
          integral_nonneg fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _
        linarith
      have hE_eq : (∫ x in Ds, splittingIntegrand f (W1p.gradient u_q x)) = E_star :=
        integral_congr_ae (by filter_upwards [hu_q_grad] with x hx; rw [hx])
      rw [hE_eq, max_eq_left h0_le] at hlsc
      linarith [hlsc.2]
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hmid_low
    refine ⟨max N1 N2, fun m hm ↦ ?_⟩
    have h1 := hN1 m ((le_max_left _ _).trans hm)
    rw [Real.dist_eq] at h1
    have h2 := hN2 m ((le_max_right _ _).trans hm)
    have hge0 : 0 ≤ ∫ x in Ds, g_ex m x := integral_nonneg (hg_nn m)
    have hsplit : (∫ x in Ds, g_ex m x) =
        (splittingEnergy f D (u_seq m) + E_star) / 2 -
        ∫ x in Ds, splittingIntegrand f ((1 / 2 : ℝ) • W1p.gradient (u_seq m) x +
          (1 / 2 : ℝ) • W1p.gradient u x) := by
      have hsub := integral_sub (havg_int m) (hmid_int m)
      have hdiv : (∫ x in Ds, (splittingIntegrand f (W1p.gradient (u_seq m) x) +
          splittingIntegrand f (W1p.gradient u x)) / 2) =
          (splittingEnergy f D (u_seq m) + E_star) / 2 := by
        rw [integral_div, integral_add ((isInEnergyClass_def f D (u_seq m)).mp (hseq_E m)) hE_u_D,
          splittingEnergy_def]
      exact hsub.trans (by rw [hdiv])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hge0, hsplit]
    linarith [(le_abs_self _).trans_lt h1]
  have hg_eLp : Tendsto (fun m ↦ eLpNorm (g_ex m - (0 : E → ℝ)) 1 (volume.restrict Ds))
      atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg_int_tendsto
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hint_g : IntegrableOn (g_ex m) Ds volume := (havg_int m).sub (hmid_int m)
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm hint_g.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall (hg_nn m))]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn m x)]
  obtain ⟨σ, hσ_mono, hσ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg_eLp).exists_seq_tendsto_ae
  refine ⟨σ, hσ_mono, ?_⟩
  filter_upwards [hσ_ae] with x hx
  have hcoord : ∀ i : Fin n,
      Tendsto (fun m ↦ W1p.gradient (u_seq (σ m)) x i) atTop (𝓝 (W1p.gradient u x i)) := fun i ↦ by
    have hex_i : Tendsto (fun m ↦ (f i (W1p.gradient (u_seq (σ m)) x i) +
        f i (W1p.gradient u x i)) / 2 -
        f i ((W1p.gradient (u_seq (σ m)) x i + W1p.gradient u x i) / 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hx
      · have h := (strictConvexOn_of_regularGrowth (hf i)).convexOn.2
          (mem_univ (W1p.gradient (u_seq (σ m)) x i)) (mem_univ (W1p.gradient u x i))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h
        have heq : (1 / 2 : ℝ) * W1p.gradient (u_seq (σ m)) x i +
            (1 / 2 : ℝ) * W1p.gradient u x i =
            (W1p.gradient (u_seq (σ m)) x i + W1p.gradient u x i) / 2 := by ring
        rw [heq] at h; linarith
      · let a_m : Fin n → ℝ := fun j ↦ W1p.gradient (u_seq (σ m)) x j
        let b_m : Fin n → ℝ := fun j ↦ W1p.gradient u x j
        have hg_eq : g_ex (σ m) x =
            ∑ j : Fin n, ((f j (a_m j) + f j (b_m j)) / 2 - f j ((a_m j + b_m j) / 2)) := by
          dsimp only [g_ex]
          rw [splittingIntegrand_def, splittingIntegrand_def, splittingIntegrand_def,
            ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [a_m, b_m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          congr 2; ring
        rw [hg_eq]
        refine Finset.single_le_sum (f := fun j ↦ (f j (a_m j) + f j (b_m j)) / 2 -
            f j ((a_m j + b_m j) / 2)) (fun j _ ↦ ?_) (Finset.mem_univ i)
        have h := (strictConvexOn_of_regularGrowth (hf j)).convexOn.2
          (mem_univ (a_m j)) (mem_univ (b_m j))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h
        have heq : (1 / 2 : ℝ) * a_m j + (1 / 2 : ℝ) * b_m j = (a_m j + b_m j) / 2 := by ring
        rw [heq] at h; linarith
    exact tendsto_of_midpoint_excess_tendsto_zero (hf i).contDiff (hf i).secondDeriv_pos hex_i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hcoord)

/-- Tail lower semicontinuity: if `u_seq_q` converges weakly to `v_q` and energies are bounded
by `E_ub → E_star`, then `v_q` has finite energy at most `E_star`. -/
private lemma integrableOn_and_le_of_weak_tendsto_and_energy_ub {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0)
    {u_seq : ℕ → W1p volume D 1} {u_seq_q : ℕ → W1p volume D q} {v_q : W1p volume D q}
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    {E_ub : ℕ → ℝ} {E_star : ℝ} (hE_star_nn : 0 ≤ E_star)
    (hseq_ub : ∀ m, splittingEnergy f D (u_seq m) ≤ E_ub m)
    (hE_ub_tendsto : Tendsto E_ub atTop (𝓝 E_star))
    (hweak_v : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) v_q))) :
    IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient v_q x))
      (D : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (W1p.gradient v_q x)) ≤ E_star := by
  have htail : ∀ ε > (0 : ℝ),
      IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient v_q x))
        (D : Set (EuclideanSpace ℝ (Fin n))) volume ∧
      (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient v_q x)) ≤ E_star + ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hE_ub_tendsto) ε hε
    refine splittingEnergy_weak_lsc hf hq0
      (hweak_v.comp (tendsto_add_atTop_nat N)) (by linarith) fun m ↦ ?_
    have hidx := hN (m + N) (Nat.le_add_left N m)
    rw [Real.dist_eq] at hidx
    have hub : splittingEnergy f D (u_seq (m + N)) ≤ E_star + ε :=
      (hseq_ub _).trans (by linarith [(le_abs_self _).trans_lt hidx])
    have hint_m : IntegrableOn
        (fun x ↦ splittingIntegrand f (W1p.gradient (u_seq_q (m + N)) x))
        (D : Set (EuclideanSpace ℝ (Fin n))) volume :=
      ((isInEnergyClass_def f D _).mp (hseq_E _)).congr_fun_ae
        (by filter_upwards [hseq_grad _] with x hx; rw [hx])
    have heq_m : (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          splittingIntegrand f (W1p.gradient (u_seq_q (m + N)) x)) =
        splittingEnergy f D (u_seq (m + N)) := by
      rw [splittingEnergy_def]
      exact integral_congr_ae (by filter_upwards [hseq_grad _] with x hx; rw [hx])
    exact ⟨hint_m, heq_m.le.trans hub⟩
  exact ⟨(htail 1 zero_lt_one).1, le_of_forall_pos_le_add fun ε hε ↦ (htail ε hε).2⟩

/-- Energy convergence from weak `W^{1,q}` convergence and an asymptotically sharp upper bound. -/
private lemma energy_tendsto_of_weak_limit {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0)
    {u_seq : ℕ → W1p volume D 1} {u_seq_q : ℕ → W1p volume D q} {u_q : W1p volume D q}
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    {E_ub : ℕ → ℝ} {E_star : ℝ}
    (hE_eq : (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (W1p.gradient u_q x)) = E_star)
    (hseq_ub : ∀ m, splittingEnergy f D (u_seq m) ≤ E_ub m)
    (hE_ub_tendsto : Tendsto E_ub atTop (𝓝 E_star))
    (hweak_full : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q))) :
    Tendsto (fun m ↦ splittingEnergy f D (u_seq m)) atTop (𝓝 E_star) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hE_ub_tendsto) ε hε
  have hlow : ∀ᶠ m in atTop, E_star - ε < splittingEnergy f D (u_seq m) := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨σ, hσ, hσ_le⟩ := Filter.extraction_of_frequently_atTop hnot
    have hlsc := splittingEnergy_weak_lsc hf hq0
      (hweak_full.comp hσ.tendsto_atTop) (M := max (E_star - ε) 0) (le_max_right _ _) fun m ↦ by
      have hint_m : IntegrableOn (fun x ↦ splittingIntegrand f (W1p.gradient (u_seq_q (σ m)) x))
          (D : Set (EuclideanSpace ℝ (Fin n))) volume :=
        ((isInEnergyClass_def f D _).mp (hseq_E _)).congr_fun_ae
          (by filter_upwards [hseq_grad _] with x hx; rw [hx])
      have heq_m : (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
            splittingIntegrand f (W1p.gradient (u_seq_q (σ m)) x)) =
          splittingEnergy f D (u_seq (σ m)) := by
        rw [splittingEnergy_def]
        exact integral_congr_ae (by filter_upwards [hseq_grad _] with x hx; rw [hx])
      exact ⟨hint_m, heq_m.le.trans ((not_lt.mp (hσ_le m)).trans (le_max_left _ _))⟩
    have h0_le : 0 ≤ E_star - ε := by
      have := not_lt.mp (hσ_le 0)
      have hnn : 0 ≤ splittingEnergy f D (u_seq (σ 0)) := by
        rw [splittingEnergy_def]
        exact integral_nonneg fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _
      linarith
    rw [hE_eq, max_eq_left h0_le] at hlsc
    linarith [hlsc.2]
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlow
  refine ⟨max N1 N2, fun m hm ↦ ?_⟩
  have hhi : splittingEnergy f D (u_seq m) < E_star + ε := by
    have h1 := hN1 m ((le_max_left _ _).trans hm)
    rw [Real.dist_eq] at h1
    exact (hseq_ub m).trans_lt (by linarith [(le_abs_self _).trans_lt h1])
  have hlo := hN2 m ((le_max_right _ _).trans hm)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every subsequence of `u_seq_q` has a further subsequence converging weakly in `W^{1,q}(D)`
to `u_q`. -/
private lemma w1p_weak_subseq_tendsto_limit {n : ℕ} (hn : 1 ≤ n)
    {Ω D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hmin : IsLocalMinimizer f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hD_ball : (D : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball x₀ R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {u_q : W1p volume D q}
    (hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    {φ_q : ℕ → W1p volume D q}
    (hφ_tendsto : Tendsto (fun m ↦ ‖φ_q m - u_q‖) atTop (𝓝 0))
    {u_seq : ℕ → W1p volume D 1} {u_seq_q : ℕ → W1p volume D q}
    {B_unif : ℝ} (hseq_bdd : ∀ m, u_seq_q m ∈ Metric.closedBall (0 : W1p volume D q) B_unif)
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_bc : ∀ m, u_seq_q m - φ_q m ∈ w1p0Submodule volume D q)
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    {E_ub : ℕ → ℝ}
    (hseq_ub : ∀ m, splittingEnergy f D (u_seq m) ≤ E_ub m)
    (hE_ub_tendsto : Tendsto E_ub atTop
      (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient u x))))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q (σ (τ m)))) atTop
        (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hE_star_nn : 0 ≤ ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (W1p.gradient u x) :=
    integral_nonneg fun _ ↦ splittingIntegrand_nonneg (fun i ↦ (hf i).nonneg) _
  obtain ⟨v_q, hv_bc, τ, hτ, hweak_v⟩ :=
    submodule_weak_subseq_limit_mem_closed_convex
      (W1p volume D q)
      (w1pSubmodule volume D q).isClosed
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq1 hq_top)
      (w1p0Submodule volume D q).toSubmodule.convex
      (w1p0Submodule volume D q).isClosed
      hseq_bdd hφ_tendsto hseq_bc σ hσ
  have hv_int_and_le :=
    integrableOn_and_le_of_weak_tendsto_and_energy_ub hf hq0
      (fun m ↦ hseq_grad (σ (τ m))) (fun m ↦ hseq_E (σ (τ m)))
      hE_star_nn (fun m ↦ hseq_ub (σ (τ m)))
      (hE_ub_tendsto.comp (hσ.comp hτ).tendsto_atTop) hweak_v
  have hv_eq : v_q = u_q :=
    localMinimizer_unique_of_w1p0 hn hf hmin hD_ball hDΩ hq1.le hu_q_grad hv_bc
      hv_int_and_le.1 hv_int_and_le.2
  rw [hv_eq] at hweak_v
  exact ⟨τ, hτ, hweak_v⟩

/-- Existence of a uniform `W^{1,q}(D)` closed-ball bound from `L^∞` and convergent energy upper
bounds. -/
private lemma w1p_exists_ball_bound {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_fin : volume (D : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hq_le : ∀ i : Fin n, q.toReal ≤ qLower (qPos i) (qNeg i))
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    {u_seq : ℕ → W1p volume D 1} {u_seq_q : ℕ → W1p volume D q}
    (hseq_val : ∀ m, W1p.value (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u_seq m))
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_linf : ∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u_seq m) x| ≤ M0)
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    {E_ub : ℕ → ℝ} {E_star : ℝ}
    (hseq_ub : ∀ m, splittingEnergy f D (u_seq m) ≤ E_ub m)
    (hE_ub_tendsto : Tendsto E_ub atTop (𝓝 E_star)) :
    ∃ B_unif : ℝ, ∀ m, u_seq_q m ∈ Metric.closedBall (0 : W1p volume D q) B_unif := by
  have hqr_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hq_top hq1
  obtain ⟨E_max, hE_max⟩ := hE_ub_tendsto.bddAbove_range
  let E_cap : ℝ := max E_max 0
  have hseq_E_le : ∀ m, splittingEnergy f D (u_seq m) ≤ E_cap := fun m ↦
    (hseq_ub m).trans ((hE_max (mem_range_self m)).trans (le_max_left _ _))
  obtain ⟨Cq, hCq, hcoerc⟩ := norm_rpow_le_splittingIntegrand hf hqr_gt1 hq_le
  refine ⟨M0 * (volume.real (D : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 / q.toReal) +
    (Cq * (volume.real (D : Set (EuclideanSpace ℝ (Fin n))) + E_cap)) ^ (1 / q.toReal),
    fun m ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  exact w1p_ball_bound_of_energy_and_linf hf hD_fin hq1 hq_top hM0 (le_max_right _ _)
    (hseq_val m) (hseq_grad m) (hseq_linf m) (hseq_E m) (hseq_E_le m) hCq hcoerc

/-- Full-sequence weak `W^{1,q}(D)` convergence via Urysohn's subsequence principle. -/
private lemma w1p_weak_tendsto_of_energy_limit {n : ℕ} (hn : 1 ≤ n)
    {Ω D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hmin : IsLocalMinimizer f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hD_ball : (D : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball x₀ R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hq_le : ∀ i : Fin n, q.toReal ≤ qLower (qPos i) (qNeg i))
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    {u_q : W1p volume D q}
    (hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    {φ_q : ℕ → W1p volume D q}
    (hφ_tendsto : Tendsto (fun m ↦ ‖φ_q m - u_q‖) atTop (𝓝 0))
    {u_seq : ℕ → W1p volume D 1} {u_seq_q : ℕ → W1p volume D q}
    (hseq_val : ∀ m, W1p.value (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u_seq m))
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_linf : ∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u_seq m) x| ≤ M0)
    (hseq_bc : ∀ m, u_seq_q m - φ_q m ∈ w1p0Submodule volume D q)
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    {E_ub : ℕ → ℝ}
    (hseq_ub : ∀ m, splittingEnergy f D (u_seq m) ≤ E_ub m)
    (hE_ub_tendsto : Tendsto E_ub atTop
      (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient u x)))) :
    Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)) := by
  have hD_fin : volume (D : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (measure_mono hD_ball).trans_lt measure_ball_lt_top
  obtain ⟨B_unif, hseq_bdd⟩ := w1p_exists_ball_bound hD_fin hf hq1 hq_top hq_le hM0
    hseq_val hseq_grad hseq_linf hseq_E hseq_ub hE_ub_tendsto
  exact tendsto_of_subseq_tendsto fun σ hσ ↦
    w1p_weak_subseq_tendsto_limit hn hf hmin hD_ball hDΩ hq1 hq_top hu_q_grad hφ_tendsto
      hseq_bdd hseq_grad hseq_bc hseq_E hseq_ub hE_ub_tendsto σ hσ

end LimitHelpers

/-! ### Main Weak-Convergence and A.E. Gradient-Convergence Theorem -/

section WeakConvergence

/-- **Weak `W^{1,q}(D)` convergence, energy convergence, and a.e. gradient convergence along a
subsequence (`Lemma 3.1 (i)`).** -/
theorem weak_convergence_and_ae_grad_of_energy_limit {n : ℕ} (hn : 1 ≤ n)
    {Ω D : Opens (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ i : Fin n, IsRegularGrowthComponent (f i) (delta i) (theta i) (qPos i) (qNeg i))
    {u : W1p volume Ω 1} (hmin : IsLocalMinimizer f Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hD_ball : (D : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball x₀ R)
    (hDΩ : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hq_le : ∀ i : Fin n, q.toReal ≤ qLower (qPos i) (qNeg i))
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    {u_q : W1p volume D q}
    (hu_q_grad : W1p.gradient u_q =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    {φ_q : ℕ → W1p volume D q}
    (hφ_tendsto : Tendsto (fun m ↦ ‖φ_q m - u_q‖) atTop (𝓝 0))
    {u_seq : ℕ → W1p volume D 1}
    {u_seq_q : ℕ → W1p volume D q}
    (hseq_val : ∀ m, W1p.value (u_seq_q m) =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u_seq m))
    (hseq_grad : ∀ m, W1p.gradient (u_seq_q m) =ᵐ[volume.restrict
      (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.gradient (u_seq m))
    (hseq_linf : ∀ m, ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u_seq m) x| ≤ M0)
    (hseq_bc : ∀ m, u_seq_q m - φ_q m ∈ w1p0Submodule volume D q)
    (hseq_E : ∀ m, IsInEnergyClass f D (u_seq m))
    {E_ub : ℕ → ℝ}
    (hseq_ub : ∀ m, splittingEnergy f D (u_seq m) ≤ E_ub m)
    (hE_ub_tendsto : Tendsto E_ub atTop
      (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient u x)))) :
    Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D q) (u_seq_q m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D q) u_q)) ∧
    Tendsto (fun m ↦ splittingEnergy f D (u_seq m)) atTop
      (𝓝 (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        splittingIntegrand f (W1p.gradient u x))) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun m ↦ W1p.gradient (u_seq (σ m)) x) atTop (𝓝 (W1p.gradient u x)) := by
  have hD_sub_Ω : D ≤ Ω := hD_ball.trans (ball_subset_closedBall.trans hDΩ)
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hweak_full := w1p_weak_tendsto_of_energy_limit hn hf hmin hD_ball hDΩ hq1 hq_top hq_le
    hM0 hu_q_grad hφ_tendsto hseq_val hseq_grad hseq_linf hseq_bc hseq_E hseq_ub hE_ub_tendsto
  have hE_eq : (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      splittingIntegrand f (W1p.gradient u_q x)) =
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), splittingIntegrand f (W1p.gradient u x) :=
    integral_congr_ae (by filter_upwards [hu_q_grad] with x hx; rw [hx])
  have hE_full := energy_tendsto_of_weak_limit hf hq0 hseq_grad hseq_E hE_eq hseq_ub
    hE_ub_tendsto hweak_full
  obtain ⟨σ, hσ_mono, hσ_ae⟩ := ae_grad_tendsto_subseq_of_energy_limit hD_sub_Ω hf
    hmin.isInEnergyClass hq0 hu_q_grad hseq_grad hseq_E hweak_full hE_full
  exact ⟨hweak_full, hE_full, σ, hσ_mono, hσ_ae⟩

end WeakConvergence

end Papers.arxiv_2301_01072
