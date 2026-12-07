module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.SharpnessAwareEscape
public import Papers.arxiv_2305_15659.SharpnessAwareWarmup
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2305_15659.AuxiliaryGeometry
import Papers.arxiv_2305_15659.MarkovTelescope
import Papers.arxiv_2305_15659.RandomlySmoothedStep
import Papers.arxiv_2305_15659.SharpnessAwareStep
import Papers.arxiv_2305_15659.TaylorCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Escape Guarantees for Sharpness-Aware Perturbation

This module completes the formalization of `Theorem 2` for the Sharpness-Aware
Perturbation algorithm (`Algorithm 2`), establishing:

- the discrete Boolean-Rademacher pushforward measure relating `Fin n × Bool` to
  `samStepMeasure n` and `SAMSampleSpace n T` (`samMeasure n T`),
- the high-probability escape theorem from the invariant sublevel basin
  (`sam_escape_sharp_minima_from_basin`), and
- the full two-stage `Theorem 2` escape and gradient-descent refinement guarantee
  (`sam_escape_sharp_minima`).

## Main declarations

- `Papers.arxiv_2305_15659.sam_escape_sharp_minima_from_basin`: high-probability Stage 1 escape
  guarantee starting inside the invariant basin `f(x₀) - f(Φ(x₀)) ≤ (8 β³ / α) η ρ²`.
- `Papers.arxiv_2305_15659.sam_escape_sharp_minima`: complete `Theorem 2` guarantee with
  `ν = min d (ε ^ (-1 / 3))`, Stage 1 iteration complexity
  `T = ⌈C_T d⁻¹ ε⁻² max(1, 1 / (d³ ε)) δ⁻⁴⌉₊`, and Stage 2 gradient-descent refinement in
  `T_gd ≤ C_gd ε⁻¹ log(1 / ε)` steps.

## Source correspondence

- Main escape and refinement guarantee for Sharpness-Aware Perturbation: `main_ICML.tex`
  (Section 4.1,
  lines 641--649, and Appendix C, lines 1007--1126, `arXiv:2305.15659v3`).
- Remark 2 sample-gradient well-definedness: `main_ICML.tex`
  (Section 4.1, lines 589--593, `arXiv:2305.15659v3`).

## Formalization Notes

- In `Appendix C` (`main_ICML.tex:1122`), the algebraic product `O(ε³ · ε⁻¹ log(1 / ε))` is
  written as `O(ε⁻² log(1 / ε))` instead of `O(ε² log(1 / ε))`; `sam_gd_refinement` proves the
  sharp `O(ε²)` bound and `sam_gd_exponent_counterexample` certifies the exponent sign discrepancy.
- As in `RandomlySmoothedEscape.lean`, `sam_escape_sharp_minima` refines the warm-up
  initialization neighborhood to `ζ₀ ∈ (0, ζ)` because `x₀ ∈ Metric.thickening ζ XStar` can
  exit `Metric.thickening ζ XStar` on the first warm-up step under `LocalMinimaNeighborhood` and
  `SmoothnessBounds` (`fullThickening_warmup_exit_counterexample` in
  `WarmupExitCounterexample.lean` and `fullThickening_sam_warmup_exit_counterexample` in
  `WarmupSAMExitCounterexample.lean`), while `sam_escape_sharp_minima_from_basin` applies on the
  full invariant basin inside `Metric.thickening ζ XStar`.
- The nonvanishing sample-gradient hypothesis (`Remark 2`, `main_ICML.tex:589--593`) is quantified
  over reachable trajectories of length `T' ≤ T + 1` with discrete perturbation signs
  `σ ∈ {-1, 1}`.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section SAMDiscreteSurrogate

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private def boolSampleToReal {n : ℕ} (q : Fin n × Bool) : Fin n × ℝ := (q.1, boolSign q.2)

private lemma boolSampleToReal_abs_le_one {n : ℕ} (q : Fin n × Bool) :
    |(boolSampleToReal q).2| ≤ 1 := by
  dsimp only [boolSampleToReal, boolSign]; cases q.2 <;> norm_num

private def samBoolStepMeasure (n : ℕ) : Measure (Fin n × Bool) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).prod
    (Measure.uniformOfFinset (Finset.univ : Finset Bool))

private instance instIsProbabilityMeasure_samBoolStepMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (samBoolStepMeasure n) := by
  unfold samBoolStepMeasure; infer_instance

private lemma measurePreserving_boolSign :
    MeasurePreserving boolSign (Measure.uniformOfFinset (Finset.univ : Finset Bool))
      TauCeti.Probability.rademacherMeasure := by
  have hmeas : Measurable boolSign := Measurable.of_discrete
  refine ⟨hmeas, ?_⟩
  rw [TauCeti.Probability.rademacherMeasure_eq]
  have hunif : Measure.uniformOfFinset (Finset.univ : Finset Bool) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true := by
    classical
    ext s _
    have hcard_univ : ((Finset.univ : Finset Bool).card : ℝ≥0∞) = 2 := by norm_num
    simp only [Measure.uniformOfFinset_apply, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, hcard_univ]
    have hinv2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.coe_inv (by norm_num)]; simp
    rw [hinv2]
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
    · have hs : Finset.univ.filter (· ∈ s) = Finset.univ := by
        ext b; cases b <;> simp [hf, ht]
      rw [hs, hcard_univ]
      simp only [hf, ht, Set.indicator_of_mem, Pi.one_apply, mul_one,
        ENNReal.inv_two_add_inv_two, ENNReal.div_eq_inv_mul]
      rw [mul_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    · have hs : Finset.univ.filter (· ∈ s) = {false} := by
        ext b; cases b <;> simp [hf, ht]
      rw [hs, Finset.card_singleton]
      simp [hf, ht, div_eq_mul_inv]
    · have hs : Finset.univ.filter (· ∈ s) = {true} := by
        ext b; cases b <;> simp [hf, ht]
      rw [hs, Finset.card_singleton]
      simp [hf, ht, div_eq_mul_inv]
    · have hs : Finset.univ.filter (· ∈ s) = ∅ := by
        ext b; cases b <;> simp [hf, ht]
      rw [hs, Finset.card_empty]
      simp [hf, ht]
  rw [hunif, Measure.map_add, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]
  · have hf : boolSign false = -1 := rfl
    have ht : boolSign true = 1 := rfl
    rw [hf, ht]; rfl
  · exact hmeas.aemeasurable
  · exact hmeas.aemeasurable
  · exact hmeas

private lemma measurePreserving_boolSampleToReal (n : ℕ) :
    MeasurePreserving (boolSampleToReal (n := n)) (samBoolStepMeasure n) (samStepMeasure n) := by
  have hmeas : Measurable (boolSampleToReal (n := n)) := Measurable.of_discrete
  refine ⟨hmeas, ?_⟩
  have h1 : MeasurePreserving (id : Fin n → Fin n)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    MeasurePreserving.id _
  exact (h1.prod measurePreserving_boolSign).map_eq

private lemma boolSampleToReal_integral_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (g : Fin n × ℝ → F) :
    ∫ q : Fin n × Bool, g (boolSampleToReal q) ∂samBoolStepMeasure n =
      ∫ s : Fin n × ℝ, g s ∂samStepMeasure n := by
  have hmp := measurePreserving_boolSampleToReal n
  have hint : Integrable g (samStepMeasure n) := integrable_samStepMeasure n g
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)]

private lemma measurePreserving_samBoolPathToSAM {n T : ℕ} [NeZero n] :
    MeasurePreserving
      (fun ω : (Fin T → Fin n × Bool) × Fin T ↦
        ((fun t : Fin T ↦ boolSampleToReal (ω.1 t)), ω.2))
      ((Measure.pi fun _ : Fin T ↦ samBoolStepMeasure n).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))))
      (samMeasure n T) := by
  have hpi :
      Measure.map (fun ω₁ : Fin T → Fin n × Bool ↦ fun t ↦ boolSampleToReal (ω₁ t))
        (Measure.pi fun _ : Fin T ↦ samBoolStepMeasure n) =
      Measure.pi fun _ : Fin T ↦ samStepMeasure n := by
    have hm : ∀ _ : Fin T, AEMeasurable (boolSampleToReal (n := n)) (samBoolStepMeasure n) :=
      fun _ ↦ (Measurable.of_discrete : Measurable (boolSampleToReal (n := n))).aemeasurable
    rw [Measure.pi_map_pi hm]
    congr 1; funext _; exact (measurePreserving_boolSampleToReal n).map_eq
  have hmp_pi : MeasurePreserving
      (fun ω₁ : Fin T → Fin n × Bool ↦ fun t ↦ boolSampleToReal (ω₁ t))
      (Measure.pi fun _ : Fin T ↦ samBoolStepMeasure n)
      (Measure.pi fun _ : Fin T ↦ samStepMeasure n) :=
    ⟨Measurable.of_eval fun t ↦
      (Measurable.of_discrete : Measurable (boolSampleToReal (n := n))).comp
        (measurable_pi_apply t), hpi⟩
  have heq : samMeasure n T =
      (Measure.pi fun _ : Fin T ↦ samStepMeasure n).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))) := samMeasure_def n T
  rw [heq]
  exact hmp_pi.prod (MeasurePreserving.id _)

end SAMDiscreteSurrogate

section SAMMeasurabilityHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
private lemma closedBall_subset_thickening_of_mem_sub
    {XStar : Set E} {ζ ρ : ℝ} {x : E} (hρ : 0 ≤ ρ)
    (hx : x ∈ Metric.thickening (ζ - ρ) XStar) :
    x ∈ Metric.thickening ζ XStar ∧
    Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
  refine ⟨Metric.mem_thickening_iff.mpr ⟨z, hz, by linarith⟩, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy
  exact Metric.mem_thickening_iff.mpr ⟨z, hz, (dist_triangle y x z).trans_lt (by linarith)⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_gradient_of_contDiffOn
    {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ 4 g U) :
    ContinuousOn (gradient g) U := fun z hz ↦ by
  have hc4 : ContDiffAt ℝ 4 g z := hg.contDiffAt (hU.mem_nhds hz)
  have hc1 : ContDiffAt ℝ 1 (gradient g) z := by
    simpa using TauCeti.contDiffAt_iteratedGradientChain hc4 0 (m := 1) (by norm_num)
  exact hc1.continuousAt.continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_trace_comp_Phi_thickening
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) :
    ContinuousOn (fun z ↦ normalizedHessianTrace f (Φ z)) (Metric.thickening ζ XStar) := by
  have htr_on : ContinuousOn (normalizedHessianTrace f) (Metric.thickening ζ XStar) :=
    fun z hz ↦ by
      have hc3 : ContDiffAt ℝ 3 f z :=
        (hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hz)).of_le (by norm_num)
      exact (differentiableAt_normalizedHessianTrace hc3).continuousAt.continuousWithinAt
  exact htr_on.comp hnb.contDiffOn_Phi.continuousOn fun z hz ↦
    Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma continuousOn_grad_trace_comp_Phi_thickening
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ) :
    ContinuousOn (fun z ↦ gradient (normalizedHessianTrace f ∘ Φ) (Φ z))
      (Metric.thickening ζ XStar) := by
  have hg_lip : ∀ u ∈ Metric.thickening ζ XStar, ∀ v ∈ Metric.thickening ζ XStar,
      ‖fderiv ℝ Φ u (gradient (normalizedHessianTrace f) u) -
          fderiv ℝ Φ v (gradient (normalizedHessianTrace f) v)‖ ≤
        (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) * ‖u - v‖ := by
    intro u hu v hv
    let u₁ := gradient (normalizedHessianTrace f) u
    let u₂ := gradient (normalizedHessianTrace f) v
    have hsplit : fderiv ℝ Φ u u₁ - fderiv ℝ Φ v u₂ =
        (fderiv ℝ Φ u - fderiv ℝ Φ v) u₁ + fderiv ℝ Φ v (u₁ - u₂) := by simp [map_sub]
    rw [hsplit]
    calc
      ‖(fderiv ℝ Φ u - fderiv ℝ Φ v) u₁ + fderiv ℝ Φ v (u₁ - u₂)‖
          ≤ ‖fderiv ℝ Φ u - fderiv ℝ Φ v‖ * ‖u₁‖ + ‖fderiv ℝ Φ v‖ * ‖u₁ - u₂‖ :=
            (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
              (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ (sb.boundD2Phi * ‖u - v‖) * sb.boundD3f + sb.boundDPhi * (sb.boundD4f * ‖u - v‖) :=
          add_le_add
            (mul_le_mul (sb.lipschitz_fderiv_Phi u hu v hv)
              (norm_gradient_normalizedHessianTrace_le hnb.contDiffOn_f sb hu) (norm_nonneg _)
              (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg _)))
            (mul_le_mul (sb.norm_fderiv_Phi_le v hv)
              (lipschitz_gradient_normalizedHessianTrace hnb.contDiffOn_f sb hu hv)
              (norm_nonneg _) sb.bound_dPhi_pos.le)
      _ = (sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f) * ‖u - v‖ := by ring
  have hg_cont : ContinuousOn (fun u ↦ fderiv ℝ Φ u (gradient (normalizedHessianTrace f) u))
      (Metric.thickening ζ XStar) := by
    refine Metric.continuousOn_iff.mpr fun u hu ε hε ↦ ?_
    let L0 := sb.boundD2Phi * sb.boundD3f + sb.boundDPhi * sb.boundD4f
    have hL0_pos : 0 < L0 := add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
      (mul_pos sb.bound_dPhi_pos sb.bound_d4f_pos)
    refine ⟨ε / L0, div_pos hε hL0_pos, fun v hv huv ↦ ?_⟩
    rw [dist_eq_norm] at huv ⊢
    exact (hg_lip v hv u hu).trans_lt
      ((mul_lt_mul_of_pos_left huv hL0_pos).trans_eq (mul_div_cancel₀ ε hL0_pos.ne'))
  have hcomp := hg_cont.comp hnb.contDiffOn_Phi.continuousOn fun z hz ↦
    Metric.self_subset_thickening hnb.zeta_pos XStar (hnb.Phi_mem_xStar z hz)
  refine hcomp.congr fun z hz ↦ ?_
  exact gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb
    (hnb.Phi_mem_xStar z hz)

omit [Nontrivial E] in
private lemma measurable_samSurrogateFromGrad
    {n : ℕ} {g_meas : E → E} {gi_meas : Fin n → E → E}
    (hg_meas : Measurable g_meas) (hgi_meas : ∀ i : Fin n, Measurable (gi_meas i))
    (η η' ρ eps0 : ℝ) :
    Measurable fun p : E × (Fin n × Bool) ↦
      if ‖g_meas p.1‖ ≤ eps0 then
        let gi := gi_meas p.2.1 p.1
        let dir := (‖gi‖⁻¹) • gi
        p.1 - η • (g_meas p.1 + projPerp (g_meas p.1)
          (gi_meas p.2.1 (p.1 + (ρ * boolSign p.2.2) • dir)))
      else
        p.1 - η' • g_meas p.1 := by
  classical
  let projSub (u v : E) : E := v - (⟪u, v⟫ / ‖u‖ ^ 2) • u
  have hproj_sub : ∀ u v : E, projPerp u v = projSub u v := fun u v ↦ projPerp_eq_sub u v
  have hproj_raw : Measurable fun q : E × E ↦ projSub q.1 q.2 := by
    have hinner : Measurable fun q : E × E ↦ ⟪q.1, q.2⟫ :=
      (continuous_fst.inner continuous_snd).measurable
    have hnsq : Measurable fun q : E × E ↦ ‖q.1‖ ^ 2 :=
      ((continuous_fst.norm).pow 2).measurable
    have hq : Measurable fun q : E × E ↦ (⟪q.1, q.2⟫ / ‖q.1‖ ^ 2, q.1) :=
      (hinner.div hnsq).prodMk measurable_fst
    exact measurable_snd.sub (continuous_smul.measurable.comp hq)
  let branch (i : Fin n) (b : Bool) (x : E) : E :=
    if ‖g_meas x‖ ≤ eps0 then
      let gi := gi_meas i x
      let dir := (‖gi‖⁻¹) • gi
      x - η • (g_meas x + projPerp (g_meas x) (gi_meas i (x + (ρ * boolSign b) • dir)))
    else
      x - η' • g_meas x
  have hbranch_i : ∀ (i : Fin n) (b : Bool), Measurable (branch i b) := fun i b ↦ by
    dsimp only [branch]
    simp_rw [hproj_sub]
    have hdir : Measurable fun x : E ↦ (‖gi_meas i x‖⁻¹) • gi_meas i x :=
      continuous_smul.measurable.comp
        (((continuous_norm.measurable.comp (hgi_meas i)).inv).prodMk (hgi_meas i))
    have hshift : Measurable fun x : E ↦
        x + (ρ * boolSign b) • ((‖gi_meas i x‖⁻¹) • gi_meas i x) :=
      measurable_id.add (continuous_smul.measurable.comp (measurable_const.prodMk hdir))
    have hgi_shift : Measurable fun x : E ↦
        gi_meas i (x + (ρ * boolSign b) • ((‖gi_meas i x‖⁻¹) • gi_meas i x)) :=
      (hgi_meas i).comp hshift
    have hproj : Measurable fun x : E ↦ projSub (g_meas x)
        (gi_meas i (x + (ρ * boolSign b) • ((‖gi_meas i x‖⁻¹) • gi_meas i x))) :=
      hproj_raw.comp (hg_meas.prodMk hgi_shift)
    have hb1 : Measurable fun x : E ↦
        x - η • (g_meas x + projSub (g_meas x)
          (gi_meas i (x + (ρ * boolSign b) • ((‖gi_meas i x‖⁻¹) • gi_meas i x)))) :=
      measurable_id.sub (continuous_smul.measurable.comp
        (measurable_const.prodMk (hg_meas.add hproj)))
    have hb2 : Measurable fun x : E ↦ x - η' • g_meas x :=
      measurable_id.sub (continuous_smul.measurable.comp (measurable_const.prodMk hg_meas))
    exact Measurable.ite ((continuous_norm.measurable.comp hg_meas) measurableSet_Iic) hb1 hb2
  intro s hs
  have heq : (fun p : E × (Fin n × Bool) ↦ branch p.2.1 p.2.2 p.1) ⁻¹' s =
      ⋃ (i : Fin n) (b : Bool), (branch i b ⁻¹' s) ×ˢ {(i, b)} := by
    ext ⟨x, i, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · intro hx; exact ⟨i, b, hx, rfl, rfl⟩
    · rintro ⟨i', b', hx, rfl, rfl⟩; exact hx
  change MeasurableSet ((fun p : E × (Fin n × Bool) ↦ branch p.2.1 p.2.2 p.1) ⁻¹' s)
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun b ↦
    ((hbranch_i i b) hs).prod (MeasurableSet.singleton (i, b))

omit [Nontrivial E] in
private lemma exists_measurable_samStep_surrogate
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α η η' ρ eps0 : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {sb : SmoothnessBounds f Φ XStar ζ}
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    (hρ : 0 ≤ ρ) :
    ∃ mstep : E → (Fin n × Bool) → E,
      Measurable (Function.uncurry mstep) ∧
      ∀ x ∈ Metric.thickening (ζ - ρ) XStar, ∀ q : Fin n × Bool,
        samStep f fi η η' ρ eps0 x (boolSampleToReal q) = mstep x q := by
  classical
  let U := Metric.thickening ζ XStar
  let g_meas : E → E := U.piecewise (gradient f) fun _ ↦ 0
  have hg_meas : Measurable g_meas :=
    measurable_piecewise_of_continuousOn_open Metric.isOpen_thickening
      (continuousOn_gradient_of_contDiffOn Metric.isOpen_thickening hnb.contDiffOn_f) 0
  let gi_meas : Fin n → E → E := fun i ↦ U.piecewise (gradient (fi i)) fun _ ↦ 0
  have hgi_meas : ∀ i : Fin n, Measurable (gi_meas i) := fun i ↦
    measurable_piecewise_of_continuousOn_open Metric.isOpen_thickening
      (continuousOn_gradient_of_contDiffOn Metric.isOpen_thickening (ssb.contDiffOn_fi i)) 0
  refine ⟨fun x q ↦
      if ‖g_meas x‖ ≤ eps0 then
        let gi := gi_meas q.1 x
        let dir := (‖gi‖⁻¹) • gi
        x - η • (g_meas x + projPerp (g_meas x)
          (gi_meas q.1 (x + (ρ * boolSign q.2) • dir)))
      else
        x - η' • g_meas x,
    measurable_samSurrogateFromGrad hg_meas hgi_meas η η' ρ eps0, ?_⟩
  intro x hx q
  obtain ⟨hxU, hball⟩ := closedBall_subset_thickening_of_mem_sub hρ hx
  let dir : E := (‖gradient (fi q.1) x‖⁻¹) • gradient (fi q.1) x
  have hdir_le : ‖dir‖ ≤ 1 := by
    dsimp only [dir]
    by_cases hgi0 : gradient (fi q.1) x = 0
    · simp [hgi0]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgi0)]
  have hxρU : x + (ρ * boolSign q.2) • dir ∈ U := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
    have hsb : |boolSign q.2| ≤ 1 := boolSampleToReal_abs_le_one q
    calc ρ * |boolSign q.2| * ‖dir‖ ≤ ρ * 1 * 1 := by gcongr
      _ = ρ := by ring
  dsimp only
  have hg_eq : g_meas x = gradient f x := Set.piecewise_eq_of_mem _ _ _ hxU
  have hgi_eq : gi_meas q.1 x = gradient (fi q.1) x := Set.piecewise_eq_of_mem _ _ _ hxU
  have hgi_shift_eq :
      gi_meas q.1 (x + (ρ * boolSign q.2) • dir) =
        gradient (fi q.1) (x + (ρ * boolSign q.2) • dir) :=
    Set.piecewise_eq_of_mem _ _ _ hxρU
  dsimp only [boolSampleToReal, samStep_def]
  rw [hg_eq, hgi_eq]
  change (if ‖gradient f x‖ ≤ eps0 then
      x - η • (gradient f x + projPerp (gradient f x)
        (gradient (fi q.1) (x + (ρ * boolSign q.2) • dir)))
    else x - η' • gradient f x) =
    if ‖gradient f x‖ ≤ eps0 then
      x - η • (gradient f x + projPerp (gradient f x)
        (gi_meas q.1 (x + (ρ * boolSign q.2) • dir)))
    else x - η' • gradient f x
  rw [hgi_shift_eq]

omit [Nontrivial E] in
private lemma measurableSet_good_and_else_inter_sam
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α ρ r_dist ε eps0 : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (hρ : 0 ≤ ρ) :
    let U_inv := Metric.thickening (ζ - ρ) XStar
    MeasurableSet (U_inv ∩ {x : E | IsApproxFlatLocalMin f Φ r_dist (Real.sqrt ε / 2) x}) ∧
    MeasurableSet (U_inv ∩ {x : E | eps0 < ‖gradient f x‖}) := by
  intro U_inv
  have hU_sub : U_inv ⊆ Metric.thickening ζ XStar :=
    fun x hx ↦ (closedBall_subset_thickening_of_mem_sub hρ hx).1
  have hU_open : IsOpen U_inv := Metric.isOpen_thickening
  have hPhi_cont : ContinuousOn Φ U_inv := hnb.contDiffOn_Phi.continuousOn.mono hU_sub
  have hd_cont : ContinuousOn (fun x ↦ ‖x - Φ x‖) U_inv := (continuousOn_id.sub hPhi_cont).norm
  have hg_cont : ContinuousOn (fun x ↦ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖) U_inv :=
    ((continuousOn_grad_trace_comp_Phi_thickening hnb sb).mono hU_sub).norm
  have hgf_cont : ContinuousOn (fun x ↦ ‖gradient f x‖) U_inv :=
    ((continuousOn_gradient_of_contDiffOn Metric.isOpen_thickening hnb.contDiffOn_f).mono
      hU_sub).norm
  have hgood1 : MeasurableSet (U_inv ∩ {x : E | ‖x - Φ x‖ ≤ r_dist}) := by
    classical
    let dm := U_inv.piecewise (fun x ↦ ‖x - Φ x‖) fun _ ↦ (0 : ℝ)
    have hdm : Measurable dm := measurable_piecewise_of_continuousOn_open hU_open hd_cont 0
    have heq : U_inv ∩ {x : E | ‖x - Φ x‖ ≤ r_dist} = U_inv ∩ dm ⁻¹' Iic r_dist := by
      ext x; by_cases hx : x ∈ U_inv <;> simp [hx, dm, Set.piecewise_eq_of_mem]
    rw [heq]; exact hU_open.measurableSet.inter (hdm measurableSet_Iic)
  have hgood2 : MeasurableSet
      (U_inv ∩ {x : E | ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε / 2}) := by
    classical
    let gm := U_inv.piecewise (fun x ↦ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖)
      fun _ ↦ (0 : ℝ)
    have hgm : Measurable gm := measurable_piecewise_of_continuousOn_open hU_open hg_cont 0
    have heq :
        U_inv ∩ {x : E | ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε / 2} =
          U_inv ∩ gm ⁻¹' Iic (Real.sqrt ε / 2) := by
      ext x; by_cases hx : x ∈ U_inv <;> simp [hx, gm, Set.piecewise_eq_of_mem]
    rw [heq]; exact hU_open.measurableSet.inter (hgm measurableSet_Iic)
  have hgood : MeasurableSet
      (U_inv ∩ {x : E | IsApproxFlatLocalMin f Φ r_dist (Real.sqrt ε / 2) x}) := by
    have heq : U_inv ∩ {x : E | IsApproxFlatLocalMin f Φ r_dist (Real.sqrt ε / 2) x} =
        (U_inv ∩ {x : E | ‖x - Φ x‖ ≤ r_dist}) ∩
          (U_inv ∩
            {x : E | ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε / 2}) := by
      ext x; simp [isApproxFlatLocalMin_iff]; tauto
    rw [heq]; exact hgood1.inter hgood2
  have helse : MeasurableSet (U_inv ∩ {x : E | eps0 < ‖gradient f x‖}) :=
    (hgf_cont.isOpen_inter_preimage hU_open isOpen_Ioi).measurableSet
  exact ⟨hgood, helse⟩

end SAMMeasurabilityHelpers

section EscapeGuaranteesSAM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private def samCInit {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (α : ℝ) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) : ℝ :=
  let L0 := samL0 hn sb ssb
  let c_η := samCEta hn α sb ssb
  let C_η := 1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)
  let C_ρ := 1 / (128 * L0)
  (1 / α) * ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma samCInit_pos {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (hn : 0 < n)
    (sb : SmoothnessBounds f Φ XStar ζ) (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    0 < samCInit hn α sb ssb := by
  have hα := hnb.alpha_pos; have hβ := sb.beta_pos; have hdPhi := sb.bound_dPhi_pos
  have hL0 := samL0_pos hn sb ssb
  have hc : 0 < samCEta hn α sb ssb :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 512) (samCEta_ge hn α sb ssb)
  have hβ52 : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  dsimp only [samCInit]; positivity

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma sam_isOpen_nonvanishing_grad
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    {sb : SmoothnessBounds f Φ XStar ζ}
    (ssb : SampleSmoothnessBounds n p y ell fi sb) {ρ : ℝ} (hρ_nn : 0 ≤ ρ) :
    IsOpen (Metric.thickening (ζ - ρ) XStar ∩ {x : E | ∀ i : Fin n, gradient (fi i) x ≠ 0}) := by
  let U0 := Metric.thickening (ζ - ρ) XStar
  have hU0_open : IsOpen U0 := Metric.isOpen_thickening
  have hU0_sub : U0 ⊆ Metric.thickening ζ XStar := fun x hx ↦
    (closedBall_subset_thickening_of_mem_sub hρ_nn hx).1
  have heq : U0 ∩ {x : E | ∀ i : Fin n, gradient (fi i) x ≠ 0} =
      ⋂ i : Fin n, (U0 ∩ {x : E | gradient (fi i) x ≠ 0}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨hxU, hx⟩ i ↦ ⟨hxU, hx i⟩,
      fun h ↦ ⟨(h ⟨0, her.n_pos⟩).1, fun i ↦ (h i).2⟩⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : ContinuousOn (gradient (fi i)) U0 :=
    (continuousOn_gradient_of_contDiffOn Metric.isOpen_thickening
      (ssb.contDiffOn_fi i)).mono hU0_sub
  exact hcont.isOpen_inter_preimage hU0_open isOpen_ne

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma samNu_rpow32_mul_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε_pos : 0 < ε) :
    samNu d ε ^ (3 / 2 : ℝ) * ε ≤ Real.sqrt ε := by
  have hν_pos : 0 < samNu d ε := samNu_pos hd hε_pos
  have h1 : samNu d ε ^ (3 / 2 : ℝ) ≤ (ε ^ (-1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hν_pos.le (min_le_right _ _) (by norm_num)
  have h2 : (ε ^ (-1 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ε ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hε_pos.le]; congr 1; norm_num
  have h3 : ε ^ (-1 / 2 : ℝ) * ε = Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add hε_pos, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (h1.trans_eq h2) hε_pos.le).trans_eq h3

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma sam_dist_le_sqrt_eps
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (hn : 0 < n)
    (sb : SmoothnessBounds f Φ XStar ζ) (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {d : ℕ} (hd : 0 < d) {ε δ : ℝ} (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    let L0 := samL0 hn sb ssb
    let c_η := samCEta hn α sb ssb
    let C_η := 1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)
    let C_ρ := 1 / (128 * L0)
    let ν := samNu d ε
    let η := C_η * ν * δ * ε
    let ρ := C_ρ * ν * δ * Real.sqrt ε
    let eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
    (1 / α) * eps0 ≤ samCInit hn α sb ssb * Real.sqrt ε ∧
    eps0 = ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ) *
      ν ^ (3 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) * ε := by
  intro L0 c_η C_η C_ρ ν η ρ eps0
  have hα := hnb.alpha_pos; have hβ := sb.beta_pos; have hdPhi := sb.bound_dPhi_pos
  have hL0 := samL0_pos hn sb ssb
  have hc : 0 < c_η := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 512) (samCEta_ge hn α sb ssb)
  have hCη_pos : 0 < C_η := by dsimp only [C_η]; positivity
  have hCρ_pos : 0 < C_ρ := by dsimp only [C_ρ]; positivity
  have hν_pos : 0 < ν := samNu_pos hd hε_pos
  have hsqrt_η : Real.sqrt η = Real.sqrt C_η * Real.sqrt ν * Real.sqrt δ * Real.sqrt ε := by
    dsimp only [η]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
  have hν32_eq : Real.sqrt ν * ν = ν ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add hν_pos, Real.rpow_one]
  have hδ32_eq : Real.sqrt δ * δ = δ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add hδ_pos, Real.rpow_one]
  have hε_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
  have heps0_fact :
      eps0 = ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ) *
        ν ^ (3 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) * ε := by
    dsimp only [eps0, ρ]; rw [hsqrt_η]
    calc (4 * sb.beta ^ (5 / 2 : ℝ) / α) *
            (Real.sqrt C_η * Real.sqrt ν * Real.sqrt δ * Real.sqrt ε) *
            (C_ρ * ν * δ * Real.sqrt ε)
        = ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ) *
            (Real.sqrt ν * ν) * (Real.sqrt δ * δ) * (Real.sqrt ε * Real.sqrt ε) := by ring
      _ = _ := by rw [hν32_eq, hδ32_eq, hε_sq]
  refine ⟨?_, heps0_fact⟩
  have hν32_le : ν ^ (3 / 2 : ℝ) * ε ≤ Real.sqrt ε := samNu_rpow32_mul_le hd hε_pos
  have hδ32_le : δ ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_lt.le (by norm_num)
  have hcoeff_nn : 0 ≤ (1 / α) * ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ) := by
    have : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
    positivity
  calc (1 / α) * eps0
      = ((1 / α) * ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ)) *
          (δ ^ (3 / 2 : ℝ) * (ν ^ (3 / 2 : ℝ) * ε)) := by rw [heps0_fact]; ring
    _ ≤ ((1 / α) * ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ)) *
          (1 * Real.sqrt ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hδ32_le hν32_le (by positivity) zero_le_one) hcoeff_nn
    _ = samCInit hn α sb ssb * Real.sqrt ε := by dsimp [samCInit, L0, c_η, C_η, C_ρ]; ring

private lemma sam_escape_apply_markov
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {ε δ η η' ρ eps0 c_η D Δ : ℝ} {T T0 K : ℕ}
    (hc_eq : c_η = samCEta her.n_pos α sb ssb)
    (hε_pos : 0 < ε)
    (hε_le_sb : ε ≤ (samSmallSixthBound her.n_pos α sb ssb c_η) ^ 6)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hρ_pos : 0 < ρ)
    (hT_pos : 0 < T)
    (hΔ_pos : 0 < Δ)
    (hT0_ceil_le : (T0 : ℝ) ≤ (δ / 2) * (T : ℝ))
    (hK_le : sb.beta + (sb.beta + Δ) * (K : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ)
    (hη_raw : 1 / (c_η * samL0 her.n_pos sb ssb * sb.boundDPhi ^ 2 * sb.beta ^ 2) *
      samNu (Module.finrank ℝ E) ε * δ * ε = η)
    (hρ_raw : 1 / (128 * samL0 her.n_pos sb ssb) *
      samNu (Module.finrank ℝ E) ε * δ * Real.sqrt ε = ρ)
    (heps0_raw : (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ = eps0)
    (hD_raw : samL0 her.n_pos sb ssb ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2 = D)
    (hΔ_eq : 1 / (16 * 128 ^ 2 * c_η * D) * (Module.finrank ℝ E : ℝ) *
      samNu (Module.finrank ℝ E) ε ^ 3 * δ ^ 3 * ε ^ 3 = Δ)
    {x0 : E}
    (hbounds : ∀ samples : Fin T → Fin n × ℝ,
      (∀ s : Fin T, (samples s).2 ∈ ({-1, 1} : Set ℝ)) →
      (∀ t (ht : t ≤ T),
        samIterate f fi η η' ρ eps0 x0 samples t ht ∈ Metric.thickening (ζ - ρ) XStar ∧
        ∀ i : Fin n, gradient (fi i) (samIterate f fi η η' ρ eps0 x0 samples t ht) ≠ 0) ∧
      (∀ q_T : Fin n × ℝ, q_T.2 ∈ ({-1, 1} : Set ℝ) →
        samStep f fi η η' ρ eps0 (samIterate f fi η η' ρ eps0 x0 samples T le_rfl) q_T ∈
          Metric.thickening (ζ - ρ) XStar ∧
        ∀ i : Fin n, gradient (fi i) (samStep f fi η η' ρ eps0
          (samIterate f fi η η' ρ eps0 x0 samples T le_rfl) q_T) ≠ 0) ∧
      (∃ S : Finset (Fin T), S.card ≤ K ∧
        ∀ k : Fin T, T0 ≤ k.val →
          eps0 < ‖gradient f (samIterate f fi η η' ρ eps0 x0 samples (k.val + 1)
            (Nat.succ_le_of_lt k.isLt))‖ →
          k ∈ S)) :
    1 - 2 * δ ≤
      (samMeasure n T).real
        {ω : SAMSampleSpace n T |
          samOutput f fi η η' ρ eps0 x0 T ω ∈ Metric.thickening ζ XStar ∧
          IsApproxFlatLocalMin f Φ ((1 / α) * eps0) (Real.sqrt ε / 2)
            (samOutput f fi η η' ρ eps0 x0 T ω)} := by
  have : NeZero n := ⟨her.n_pos.ne'⟩
  have : NeZero T := ⟨hT_pos.ne'⟩
  let d := (Module.finrank ℝ E : ℝ)
  let U0 := Metric.thickening (ζ - ρ) XStar
  let U_wd := U0 ∩ {x : E | ∀ i : Fin n, gradient (fi i) x ≠ 0}
  have hU_wd_open : IsOpen U_wd := sam_isOpen_nonvanishing_grad her ssb hρ_pos.le
  have hU0_sub : U0 ⊆ Metric.thickening ζ XStar :=
    fun z hz ↦ (closedBall_subset_thickening_of_mem_sub hρ_pos.le hz).1
  have hU_sub : U_wd ⊆ Metric.thickening ζ XStar := fun z hz ↦ hU0_sub hz.1
  obtain ⟨mstep, hmstep, hagree_u0⟩ :=
    exists_measurable_samStep_surrogate hnb ssb (η := η) (η' := η') (eps0 := eps0) hρ_pos.le
  obtain ⟨hGood_u0, hElse_u0⟩ :=
    measurableSet_good_and_else_inter_sam (r_dist := (1 / α) * eps0) (ε := ε) (eps0 := eps0)
      hnb sb hρ_pos.le
  let GoodSet : Set E :=
    Metric.thickening ζ XStar ∩
      {x : E | IsApproxFlatLocalMin f Φ ((1 / α) * eps0) (Real.sqrt ε / 2) x}
  have hGood_meas : MeasurableSet (U_wd ∩ GoodSet) := by
    rw [show U_wd ∩ GoodSet =
        U_wd ∩ (U0 ∩ {x : E | IsApproxFlatLocalMin f Φ ((1 / α) * eps0) (Real.sqrt ε / 2) x}) by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, GoodSet, U_wd]
      exact ⟨fun ⟨⟨hx0, hxwd⟩, _, hxfl⟩ ↦ ⟨⟨hx0, hxwd⟩, hx0, hxfl⟩,
        fun ⟨⟨hx0, hxwd⟩, _, hxfl⟩ ↦ ⟨⟨hx0, hxwd⟩, hU0_sub hx0, hxfl⟩⟩]
    exact hU_wd_open.measurableSet.inter hGood_u0
  have hElse_meas : MeasurableSet (U_wd ∩ {x : E | eps0 < ‖gradient f x‖}) := by
    rw [show U_wd ∩ {x : E | eps0 < ‖gradient f x‖} =
        U_wd ∩ (U0 ∩ {x : E | eps0 < ‖gradient f x‖}) by
      ext x; simp only [Set.mem_inter_iff, U_wd]; tauto]
    exact hU_wd_open.measurableSet.inter hElse_u0
  let ψ : E → ℝ := fun z ↦ normalizedHessianTrace f (Φ z)
  have hψ_cont : ContinuousOn ψ U_wd :=
    (continuousOn_trace_comp_Phi_thickening hnb).mono hU_sub
  have hψ_range : ∀ z ∈ U_wd, 0 ≤ ψ z ∧ ψ z ≤ sb.beta := fun z hz ↦ by
    have hzStar : Φ z ∈ XStar := hnb.Phi_mem_xStar z (hU_sub hz)
    exact ⟨normalizedHessianTrace_nonneg_of_mem_xStar hnb hzStar,
      normalizedHessianTrace_le_beta_of_mem hnb.contDiffOn_f sb
        (Metric.self_subset_thickening hnb.zeta_pos XStar hzStar)⟩
  let toRealPath : (Fin T → Fin n × Bool) → (Fin T → Fin n × ℝ) :=
    fun ω₁ t ↦ boolSampleToReal (ω₁ t)
  let bIter : (Fin T → Fin n × Bool) → (t : ℕ) → t ≤ T → E :=
    fun ω₁ t ht ↦ samIterate f fi η η' ρ eps0 x0 (toRealPath ω₁) t ht
  let bStep : E → (Fin n × Bool) → E :=
    fun x q ↦ samStep f fi η η' ρ eps0 x (boolSampleToReal q)
  have hb_rad : ∀ q : Fin n × Bool, (boolSampleToReal q).2 ∈ ({-1, 1} : Set ℝ) := fun q ↦ by
    cases hq : q.2 <;> simp [boolSampleToReal, boolSign, hq]
  have hb_sigma :
      ∀ ω₁ : Fin T → Fin n × Bool, ∀ s : Fin T, (toRealPath ω₁ s).2 ∈ ({-1, 1} : Set ℝ) :=
    fun ω₁ s ↦ hb_rad (ω₁ s)
  have hc_ge : samCEta her.n_pos α sb ssb ≤ c_η := le_of_eq hc_eq.symm
  have hmarkov := markov_escape_high_prob
    (samBoolStepMeasure n)
    (step := bStep) (mstep := mstep)
    (U := U_wd) hU_wd_open hT_pos
    (iter := bIter)
    (fun ω₁ h ↦ samIterate_zero f fi η η' ρ eps0 x0 (toRealPath ω₁) h)
    (fun ω₁ t ht ↦ samIterate_succ f fi η η' ρ eps0 x0 (toRealPath ω₁) t ht)
    hmstep (fun x hx q ↦ hagree_u0 x hx.1 q)
    (fun ω₁ t ht ↦ (hbounds (toRealPath ω₁) (hb_sigma ω₁)).1 t ht)
    (fun ω₁ q_T ↦
      (hbounds (toRealPath ω₁) (hb_sigma ω₁)).2.1 (boolSampleToReal q_T) (hb_rad q_T))
    hψ_cont sb.beta_pos hψ_range
    (Good := GoodSet)
    (ElseSet := {x : E | eps0 < ‖gradient f x‖})
    hGood_meas hElse_meas
    (T0 := T0) (K_else := K) hΔ_pos hδ_pos hδ_lt
    (fun ω₁ ↦ (hbounds (toRealPath ω₁) (hb_sigma ω₁)).2.2)
    (fun x hxU hxBad hxNotElse ↦ by
      have hgrad : ‖gradient f x‖ ≤ eps0 := not_lt.mp hxNotElse
      have hα_pos : 0 < α := hnb.alpha_pos
      have hxdist : ‖x - Φ x‖ ≤ (1 / α) * eps0 :=
        (local_pl_and_lipschitz_bounds hnb sb (hU_sub hxU)).2.2.1.trans
          (mul_le_mul_of_nonneg_left hgrad (by positivity))
      have hlarge : Real.sqrt ε / 2 ≤ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ := by
        by_contra hlt; exact hxBad ⟨hU_sub hxU, ⟨hxdist, (lt_of_not_ge hlt).le⟩⟩
      have hd := (sam_trace_descent_of_c_ge hnb sb her ssb (η' := η') hc_ge hε_pos hε_le_sb
        hδ_pos hδ_lt (hU_sub hxU) hxU.2
        (by rw [hη_raw, hρ_raw, heps0_raw]; exact hgrad)).1 hlarge
      rw [hη_raw, hρ_raw, heps0_raw, hD_raw] at hd
      have hhd : ∫ sample : Fin n × ℝ, ψ (samStep f fi η η' ρ eps0 x sample) ∂samStepMeasure n -
          ψ x ≤ -Δ := hd.trans_eq (by rw [← hΔ_eq]; ring)
      change ∫ ξ : Fin n × Bool, ψ (samStep f fi η η' ρ eps0 x (boolSampleToReal ξ))
          ∂samBoolStepMeasure n - ψ x ≤ -Δ
      rw [boolSampleToReal_integral_eq n (fun s ↦ ψ (samStep f fi η η' ρ eps0 x s))]
      exact hhd)
    (fun x hxU hxGood hxNotElse ↦ by
      have hgrad : ‖gradient f x‖ ≤ eps0 := not_lt.mp hxNotElse
      have hd := (sam_trace_descent_of_c_ge hnb sb her ssb (η' := η') hc_ge hε_pos hε_le_sb
        hδ_pos hδ_lt (hU_sub hxU) hxU.2
        (by rw [hη_raw, hρ_raw, heps0_raw]; exact hgrad)).2
          (hxGood.2.2.trans (half_le_self (Real.sqrt_nonneg ε)))
      rw [hη_raw, hρ_raw, heps0_raw, hD_raw] at hd
      have hrhs : 1 / (16 * 128 ^ 2 * c_η * D) * (Module.finrank ℝ E : ℝ) *
          samNu (Module.finrank ℝ E) ε ^ 3 * δ ^ 4 * ε ^ 3 = δ * Δ := by
        rw [← hΔ_eq]; ring
      change ∫ ξ : Fin n × Bool, ψ (samStep f fi η η' ρ eps0 x (boolSampleToReal ξ))
          ∂samBoolStepMeasure n - ψ x ≤ δ * Δ
      rw [boolSampleToReal_integral_eq n (fun s ↦ ψ (samStep f fi η η' ρ eps0 x s))]
      exact hd.trans_eq hrhs)
    hT0_ceil_le hK_le
  have hmp_out := measurePreserving_samBoolPathToSAM (n := n) (T := T)
  let outMap : (Fin T → Fin n × Bool) × Fin T → SAMSampleSpace n T :=
    fun ω ↦ (toRealPath ω.1, ω.2)
  let goodBool : Set ((Fin T → Fin n × Bool) × Fin T) :=
    {ω : (Fin T → Fin n × Bool) × Fin T |
      bIter ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt) ∈ GoodSet}
  let goodReal : Set (SAMSampleSpace n T) :=
    {ω : SAMSampleSpace n T |
      samOutput f fi η η' ρ eps0 x0 T ω ∈ Metric.thickening ζ XStar ∧
      IsApproxFlatLocalMin f Φ ((1 / α) * eps0) (Real.sqrt ε / 2)
        (samOutput f fi η η' ρ eps0 x0 T ω)}
  have hpre_eq : goodBool = outMap ⁻¹' goodReal := by
    ext ω
    simp only [goodBool, goodReal, outMap, bIter, samOutput_def, toRealPath, GoodSet,
      Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  let R_rad : Set (SAMSampleSpace n T) :=
    {ω : SAMSampleSpace n T | ∀ t : Fin T, (ω.1 t).2 = 1 ∨ (ω.1 t).2 = -1}
  have hR_null : samMeasure n T R_radᶜ = 0 :=
    ae_iff.mp (ae_snd_mem_rademacher_samMeasure n T)
  have hgood_null_meas : NullMeasurableSet goodReal (samMeasure n T) := by
    let radBoolPath (ω₁ : Fin T → Fin n × ℝ) : Fin T → Fin n × Bool :=
      fun t ↦ ((ω₁ t).1, decide ((ω₁ t).2 = 1))
    have hrad_inv : ∀ ω₁ : Fin T → Fin n × ℝ,
        (∀ t : Fin T, (ω₁ t).2 = 1 ∨ (ω₁ t).2 = -1) → toRealPath (radBoolPath ω₁) = ω₁ := by
      intro ω₁ hω₁
      funext t
      rcases hω₁ t with ht | ht
      · ext <;> simp [toRealPath, radBoolPath, boolSampleToReal, boolSign, ht]
      · have hne : (ω₁ t).2 ≠ 1 := by linarith
        ext
        · rfl
        · change boolSign (decide ((ω₁ t).2 = 1)) = (ω₁ t).2
          rw [decide_eq_false hne]; exact ht.symm
    have himg_eq : goodReal ∩ R_rad = outMap '' (goodBool ∩ Set.univ) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_univ, and_true, R_rad,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hgood, hrad⟩
        refine ⟨(radBoolPath ω.1, ω.2), ?_, ?_⟩
        · have heq : outMap (radBoolPath ω.1, ω.2) = ω := by
            ext <;> simp [outMap, hrad_inv ω.1 hrad]
          change bIter (radBoolPath ω.1) (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt) ∈ GoodSet
          have hpre : (radBoolPath ω.1, ω.2) ∈ outMap ⁻¹' goodReal := by
            rw [Set.mem_preimage, heq]; exact hgood
          rwa [← hpre_eq] at hpre
        · ext <;> simp [outMap, hrad_inv ω.1 hrad]
      · rintro ⟨ωb, hgoodb, rfl⟩
        have hpre : ωb ∈ outMap ⁻¹' goodReal := hpre_eq ▸ hgoodb
        refine ⟨hpre, fun t ↦ ?_⟩
        cases hb : (ωb.1 t).2 <;> simp [outMap, toRealPath, boolSampleToReal, boolSign, hb]
    have hfin_inter : (goodReal ∩ R_rad).Finite := by
      rw [himg_eq]
      exact (Set.finite_univ.subset (Set.subset_univ _)).image outMap
    have hmeas_inter : NullMeasurableSet (goodReal ∩ R_rad) (samMeasure n T) :=
      hfin_inter.measurableSet.nullMeasurableSet
    have hnull_diff : NullMeasurableSet (goodReal ∩ R_radᶜ) (samMeasure n T) :=
      NullMeasurableSet.of_null (measure_mono_null Set.inter_subset_right hR_null)
    have hunion : goodReal = (goodReal ∩ R_rad) ∪ (goodReal ∩ R_radᶜ) :=
      (Set.inter_union_compl goodReal R_rad).symm
    rw [hunion]
    exact hmeas_inter.union hnull_diff
  have hreal_eq := hmp_out.measureReal_preimage hgood_null_meas
  let μ_bool := (Measure.pi fun _ : Fin T ↦ samBoolStepMeasure n).prod
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin T)))
  have hmarkov' : 1 - 2 * δ ≤ μ_bool.real goodBool := hmarkov
  rw [hpre_eq] at hmarkov'
  exact hmarkov'.trans_eq hreal_eq

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private lemma samIterate_snoc_eq {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ)
    (η η' ρ eps0 : ℝ) (x0 : E) {T : ℕ} (samples : Fin T → Fin n × ℝ) (q_T : Fin n × ℝ) :
    (∀ t (ht : t ≤ T),
      samIterate f fi η η' ρ eps0 x0 (Fin.snoc samples q_T) t (ht.trans (Nat.le_succ T)) =
        samIterate f fi η η' ρ eps0 x0 samples t ht) ∧
    samIterate f fi η η' ρ eps0 x0 (Fin.snoc samples q_T) (T + 1) le_rfl =
      samStep f fi η η' ρ eps0 (samIterate f fi η η' ρ eps0 x0 samples T le_rfl) q_T := by
  have hpref : ∀ t (ht : t ≤ T),
      samIterate f fi η η' ρ eps0 x0 (Fin.snoc samples q_T) t (ht.trans (Nat.le_succ T)) =
        samIterate f fi η η' ρ eps0 x0 samples t ht := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [samIterate_succ, samIterate_succ, ih (Nat.le_of_succ_le ht),
        show (⟨t, Nat.lt_of_succ_le (ht.trans (Nat.le_succ T))⟩ : Fin (T + 1)) =
            Fin.castSucc ⟨t, Nat.lt_of_succ_le ht⟩ from rfl,
        Fin.snoc_castSucc]
  refine ⟨hpref, ?_⟩
  rw [samIterate_succ, hpref T le_rfl,
    show (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1)) = Fin.last T from rfl,
    Fin.snoc_last]

/-- High-probability Stage 1 escape from sharp minima starting inside the invariant sublevel basin
`f x₀ - f (Φ x₀) ≤ (8 β³ / α) η ρ²` (`Theorem 2`, basin regime): under `LocalMinimaNeighborhood`,
`SmoothnessBounds`, `EmpiricalRiskLoss`, `SampleSmoothnessBounds`, and Remark 2 sample-gradient
nonvanishing along `samIterate` up to horizon `T + 1`, Sharpness-Aware Perturbation returns an
`((1 / α) * eps0, √ε / 2)`-flat local minimum inside `Metric.thickening ζ XStar` with
probability at least `1 - 2 δ` in `T ≥ ⌈2 β D / (c d ν³ δ⁴ ε³)⌉₊` steps. -/
theorem sam_escape_sharp_minima_from_basin
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    let L0 := samL0 her.n_pos sb ssb
    let D := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
    let c_η := samCEta her.n_pos α sb ssb
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ),
      ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
        let ν := samNu (Module.finrank ℝ E) ε
        let η := (1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)) * ν * δ * ε
        let ρ := (1 / (128 * L0)) * ν * δ * Real.sqrt ε
        let eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
        ∀ ⦃x0 : E⦄, x0 ∈ Metric.thickening ζ XStar →
          f x0 - f (Φ x0) ≤ (8 * sb.beta ^ 3 / α) * η * ρ ^ 2 →
          ∀ ⦃T : ℕ⦄,
            ⌈(2 * sb.beta * D) /
              (c * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3)⌉₊ ≤ T →
            (∀ (T' : ℕ), T' ≤ T + 1 → ∀ (samples : Fin T' → Fin n × ℝ),
              (∀ s : Fin T', (samples s).2 ∈ ({-1, 1} : Set ℝ)) →
              ∀ t (ht : t ≤ T') (i : Fin n),
                gradient (fi i) (samIterate f fi η η' ρ eps0 x0 samples t ht) ≠ 0) →
            1 - 2 * δ ≤
              (samMeasure n T).real
                {ω : SAMSampleSpace n T |
                  samOutput f fi η η' ρ eps0 x0 T ω ∈ Metric.thickening ζ XStar ∧
                  IsApproxFlatLocalMin f Φ ((1 / α) * eps0) (Real.sqrt ε / 2)
                    (samOutput f fi η η' ρ eps0 x0 T ω)} := by
  intro L0 D c_η
  have hα_pos : 0 < α := hnb.alpha_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.boundDPhi := sb.bound_dPhi_pos
  have hd_nat : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hL0_pos : 0 < L0 := samL0_pos her.n_pos sb ssb
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos hdPhi_pos 2))
    (pow_pos hβ_pos 2)
  have hc_ge : 512 ≤ c_η := samCEta_ge her.n_pos α sb ssb
  have hc_pos : 0 < c_η := by linarith only [hc_ge]
  let c : ℝ := 1 / (16 * 128 ^ 2 * c_η)
  have hcc_pos : 0 < c := by positivity
  refine ⟨c, hcc_pos, (samSmallSixthBound her.n_pos α sb ssb c_η) ^ 6,
    pow_pos (samSmallSixthBound_pos hnb her.n_pos sb ssb hc_ge) 6, ?_⟩
  intro ε δ η' hε_pos hε_le hδ_pos hδ_lt ν η ρ eps0 x0 hx0 hbasin T hT_ge hwd
  obtain ⟨hη_pos, hη_beta, hη_alpha, hρ_pos, heps0_pos, hη_rho, h4ρ_lt, _, heps0_ρ3, _, _, _⟩ :=
    sam_params_regimes_of_le_sixthBound hnb her.n_pos sb ssb hd_nat hc_ge hε_pos hε_le hδ_pos hδ_lt
  let U0 := Metric.thickening (ζ - ρ) XStar
  have hmem_sub : ∀ {z : E}, z ∈ Metric.thickening ζ XStar →
      ‖z - Φ z‖ ≤ (1 / α) * eps0 → z ∈ U0 := fun {z} hz hzd ↦
    Metric.mem_thickening_iff.mpr ⟨Φ z, hnb.Phi_mem_xStar z hz, by rw [dist_eq_norm]; linarith⟩
  let Δ : ℝ := (c / D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3
  have hν_pos : 0 < ν := samNu_pos hd_nat hε_pos
  have hΔ_pos : 0 < Δ := by positivity
  have hT_bound_pos :
      0 < (2 * sb.beta * D) / (c * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3) := by
    positivity
  have hT_pos : 0 < T := (Nat.ceil_pos.mpr hT_bound_pos).trans_le hT_ge
  have hT_real :
      (2 * sb.beta * D) / (c * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hT_ge)
  have hK_le : sb.beta + (sb.beta + Δ) * ((0 : ℕ) : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ := by
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hmul := (div_le_iff₀ (by positivity :
      0 < c * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3)).mp hT_real
    dsimp only [Δ]
    calc sb.beta = (1 / 2) * ((2 * sb.beta * D) / D) := by field_simp [hD_pos.ne']
      _ ≤ (1 / 2) * (((T : ℝ) * (c * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3)) / D) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right hmul hD_pos.le
      _ = (δ / 2) * (T : ℝ) * ((c / D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3) := by
            ring
  have hΔ_eq : 1 / (16 * 128 ^ 2 * c_η * D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3 =
      Δ := by
    dsimp only [Δ, c]; field_simp [hc_pos.ne', hD_pos.ne']
  refine sam_escape_apply_markov (T0 := 0) (K := 0) hnb sb her ssb rfl hε_pos hε_le hδ_pos hδ_lt
    hρ_pos hT_pos hΔ_pos
    (by simp only [Nat.cast_zero]; exact (mul_pos (half_pos hδ_pos) (Nat.cast_pos.mpr hT_pos)).le)
    hK_le rfl rfl rfl rfl hΔ_eq ?_
  intro samples hσ
  have hσ_abs : ∀ s : Fin T, |(samples s).2| ≤ 1 := fun s ↦ by
    have h := hσ s
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> rw [h] <;> norm_num
  have hstay := samIterate_stay_near hnb sb her ssb hη_pos hη_beta hη_alpha hρ_pos.le hη_rho h4ρ_lt
    le_rfl hx0 hbasin hσ_abs (η' := η')
  refine ⟨fun t ht ↦ ⟨hmem_sub (hstay t ht).1 (hstay t ht).2.2.2,
      hwd T (Nat.le_succ T) samples hσ t ht⟩,
    fun q_T hq_T ↦ ?_, ⟨∅, le_rfl, fun k _ hk ↦
      False.elim ((not_lt_of_ge (hstay (k.val + 1) (Nat.succ_le_of_lt k.isLt)).2.2.1) hk)⟩⟩
  have hq_T_abs : |q_T.2| ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_T
    rcases hq_T with h | h <;> rw [h] <;> norm_num
  have hs := samStep_stay_near_of_basin (η' := η') hnb sb her ssb hη_pos hη_beta hη_alpha
    hρ_pos.le hη_rho h4ρ_lt le_rfl (hstay T le_rfl).1 (hstay T le_rfl).2.1 hq_T_abs
  have hsnoc := samIterate_snoc_eq f fi η η' ρ eps0 x0 samples q_T
  have hσ_snoc :
      ∀ s : Fin (T + 1), ((Fin.snoc samples q_T : Fin (T + 1) → Fin n × ℝ) s).2 ∈
        ({-1, 1} : Set ℝ) := by
    intro s
    refine Fin.lastCases ?_ (fun j ↦ ?_) s
    · simpa only [Fin.snoc_last] using hq_T
    · simpa only [Fin.snoc_castSucc] using hσ j
  refine ⟨hmem_sub hs.1 hs.2.2.2, ?_⟩
  rw [← hsnoc.2]
  exact hwd (T + 1) le_rfl (Fin.snoc samples q_T) hσ_snoc (T + 1) le_rfl

private lemma sam_nu_dnv_bound {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε_pos : 0 < ε)
    (hε_le_1 : ε ≤ 1) (hε_le_d2 : ε ≤ 1 / (d : ℝ) ^ 2) :
    1 / ((d : ℝ) * samNu d ε ^ 3 * ε ^ 3) ≥ 1 / (samNu d ε ^ (3 / 2 : ℝ) * ε) ∧
      (d : ℝ) * samNu d ε ^ 3 * ε ^ 3 ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let ν := samNu d ε
  have hν_pos : 0 < ν := samNu_pos hd hε_pos
  have hν32_pos : 0 < ν ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hν_pos _
  have hν3_eq : ν ^ 3 = ν ^ (3 / 2 : ℝ) * ν ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ν 3, ← Real.rpow_add hν_pos]; congr 1; norm_num
  have hprod_le1 : (d : ℝ) * ν ^ (3 / 2 : ℝ) * ε ^ 2 ≤ 1 := by
    rcases le_total ((d : ℝ) ^ 3 * ε) 1 with hle | hge
    · have h1 : (d : ℝ) ≤ (ε ^ (1 / 3 : ℝ))⁻¹ := by
        have h3 : (d : ℝ) ^ 3 ≤ ε⁻¹ :=
          ((le_div_iff₀ hε_pos).mpr (by linarith)).trans_eq (one_div _)
        have hr := Real.rpow_le_rpow (pow_nonneg hd_pos.le 3) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul hd_pos.le,
          show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
          Real.inv_rpow hε_pos.le] at hr
        exact hr
      have h2 : (ε ^ (1 / 3 : ℝ))⁻¹ = ε ^ (-1 / 3 : ℝ) := by
        rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hε_pos.le]
      have hν_eq : ν = (d : ℝ) := min_eq_left (h1.trans_eq h2)
      have hd_rpow : (d : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) ^ (5 / 2 : ℝ) := by
        calc (d : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ)
            = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (d : ℝ) ^ ((1 : ℝ) + 3 / 2) := by rw [Real.rpow_add hd_pos]
          _ = (d : ℝ) ^ (5 / 2 : ℝ) := by congr 1; norm_num
      have hd52_le : (d : ℝ) ^ (5 / 2 : ℝ) ≤ (d : ℝ) ^ 4 := by
        have h1d : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        rw [← Real.rpow_natCast (d : ℝ) 4]
        exact Real.rpow_le_rpow_of_exponent_le h1d (by norm_num)
      have hε2_le_d4 : ε ^ 2 ≤ ((d : ℝ) ^ 4)⁻¹ := by
        have hsq : ε ^ 2 ≤ (1 / (d : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le_d2 2
        refine hsq.trans_eq ?_
        field_simp [hd_pos.ne']
      calc (d : ℝ) * ν ^ (3 / 2 : ℝ) * ε ^ 2
          = (d : ℝ) ^ (5 / 2 : ℝ) * ε ^ 2 := by rw [hν_eq, hd_rpow]
        _ ≤ (d : ℝ) ^ 4 * ((d : ℝ) ^ 4)⁻¹ :=
            mul_le_mul hd52_le hε2_le_d4 (sq_nonneg ε) (by positivity)
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hd_pos.ne')
    · have h1 : ε ^ (-1 / 3 : ℝ) ≤ (d : ℝ) := by
        have h2 : ε⁻¹ ≤ (d : ℝ) ^ 3 := (inv_le_iff_one_le_mul₀' hε_pos).mpr (by linarith)
        have hr := Real.rpow_le_rpow (inv_nonneg.mpr hε_pos.le) h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul hd_pos.le,
          show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_neg_one, ← Real.rpow_mul hε_pos.le] at hr
        simpa only [show (-1 : ℝ) * (1 / 3 : ℝ) = -1 / 3 by norm_num] using hr
      have hν_eq : ν = ε ^ (-1 / 3 : ℝ) := min_eq_right h1
      have hν32_eq : ν ^ (3 / 2 : ℝ) = ε ^ (-1 / 2 : ℝ) := by
        rw [hν_eq, ← Real.rpow_mul hε_pos.le]; congr 1; norm_num
      have hd_le_eps : (d : ℝ) ≤ ε ^ (-1 / 2 : ℝ) := by
        have h2 : (d : ℝ) ^ 2 ≤ ε⁻¹ := ((le_div_iff₀ hε_pos).mpr (by
          calc (d : ℝ) ^ 2 * ε ≤ (d : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hε_le_d2 (sq_nonneg _)
            _ = 1 := mul_one_div_cancel (pow_ne_zero 2 hd_pos.ne'))).trans_eq (one_div _)
        have hr := Real.rpow_le_rpow (sq_nonneg (d : ℝ)) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le,
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_neg_one, ← Real.rpow_mul hε_pos.le] at hr
        simpa only [show (-1 : ℝ) * (1 / 2 : ℝ) = -1 / 2 by norm_num] using hr
      have hε_m1_eq : ε ^ (-1 / 2 : ℝ) * ε ^ (-1 / 2 : ℝ) = ε⁻¹ := by
        rw [← Real.rpow_add hε_pos, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      calc (d : ℝ) * ν ^ (3 / 2 : ℝ) * ε ^ 2
          ≤ ε ^ (-1 / 2 : ℝ) * ε ^ (-1 / 2 : ℝ) * ε ^ 2 := by
            rw [hν32_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hd_le_eps (Real.rpow_pos_of_pos hε_pos _).le)
              (sq_nonneg ε)
        _ = ε⁻¹ * ε ^ 2 := by rw [hε_m1_eq]
        _ = ε := by field_simp [hε_pos.ne']
        _ ≤ 1 := hε_le_1
  have hmul : (d : ℝ) * ν ^ 3 * ε ^ 3 ≤ ν ^ (3 / 2 : ℝ) * ε := by
    calc (d : ℝ) * ν ^ 3 * ε ^ 3
        = ((d : ℝ) * ν ^ (3 / 2 : ℝ) * ε ^ 2) * (ν ^ (3 / 2 : ℝ) * ε) := by rw [hν3_eq]; ring
      _ ≤ 1 * (ν ^ (3 / 2 : ℝ) * ε) := mul_le_mul_of_nonneg_right hprod_le1 (by positivity)
      _ = ν ^ (3 / 2 : ℝ) * ε := one_mul _
  have hν32_le : ν ^ (3 / 2 : ℝ) * ε ≤ Real.sqrt ε := samNu_rpow32_mul_le hd hε_pos
  have hsqrt_le1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_sqrt hε_le_1).trans_eq Real.sqrt_one
  exact ⟨one_div_le_one_div_of_le (by positivity) hmul, hmul.trans (hν32_le.trans hsqrt_le1)⟩

private lemma sam_T0_K_bounds
    {d K T : ℕ} {ε δ sb_beta α c_desc D C_eps0 B_ζ C_w C_base C_T Δ eps0 logTerm : ℝ}
    (hd : 0 < d) (hε_pos : 0 < ε) (hε_le_1 : ε ≤ 1) (hε_le_d2 : ε ≤ 1 / (d : ℝ) ^ 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hα : 0 < α) (hβ : 0 < sb_beta)
    (hcd : 0 < c_desc) (hD : 0 < D) (hCeps0 : 0 < C_eps0) (hBζ : 0 < B_ζ)
    (hCw_eq : C_w = (2 / (α * (1 / sb_beta))) * (B_ζ / C_eps0) + 1)
    (hCb_eq : C_base = (2 * (sb_beta + (sb_beta + c_desc / D) * ((K + 2 : ℕ) : ℝ)) * D) / c_desc)
    (hCT_ge4 : 4 ≤ C_T) (hCT_ge_w : 4 * C_w ≤ C_T) (hCT_ge_b : 2 * C_base ≤ C_T)
    (hT_pos : 0 < T) (hT_real : C_T / ((d : ℝ) * samNu d ε ^ 3 * ε ^ 3 * δ ^ 4) ≤ (T : ℝ))
    (hΔ_eq : Δ = (c_desc / D) * (d : ℝ) * samNu d ε ^ 3 * δ ^ 3 * ε ^ 3)
    (heps0_eq : eps0 = C_eps0 * samNu d ε ^ (3 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) * ε)
    (hlog_le :
      logTerm ≤ (2 / (α * (1 / sb_beta))) * (B_ζ / eps0) + 1) :
    let T0 := ⌈max 1 logTerm⌉₊
    0 < Δ ∧ 1 ≤ (T0 : ℝ) ∧ logTerm ≤ (T0 : ℝ) ∧ (T0 : ℝ) ≤ (δ / 2) * (T : ℝ) ∧ T0 ≤ T ∧
      sb_beta + (sb_beta + Δ) * ((K + 2 : ℕ) : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ := by
  intro T0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let ν := samNu d ε
  have hν_pos : 0 < ν := samNu_pos hd hε_pos
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  obtain ⟨hν_ge1_or_bound, hdnv_le1⟩ := sam_nu_dnv_bound hd hε_pos hε_le_1 hε_le_d2
  have hinv_dnv_ge1 : 1 ≤ 1 / ((d : ℝ) * ν ^ 3 * ε ^ 3) := (one_le_div (by positivity)).mpr hdnv_le1
  have hδ3_ge1 : 1 ≤ (δ ^ 3)⁻¹ :=
    (one_le_inv₀ (pow_pos hδ_pos 3)).mpr (pow_le_one₀ hδ_pos.le hδ_lt.le)
  have hδ32_ge1 : 1 ≤ (δ ^ (3 / 2 : ℝ))⁻¹ :=
    (one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)).mpr
      (Real.rpow_le_one hδ_pos.le hδ_lt.le (by norm_num))
  have hδ32_le_3 : (δ ^ (3 / 2 : ℝ))⁻¹ ≤ (δ ^ 3)⁻¹ := by
    refine inv_anti₀ (pow_pos hδ_pos 3) ?_
    have h3 : δ ^ 3 = δ ^ (3 : ℝ) := by norm_cast
    rw [h3]
    exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt.le (by norm_num)
  have hν32_le : ν ^ (3 / 2 : ℝ) * ε ≤ Real.sqrt ε := samNu_rpow32_mul_le hd hε_pos
  have hsqrt_le1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_sqrt hε_le_1).trans_eq Real.sqrt_one
  have h1_le_prod : 1 ≤ (1 / (ν ^ (3 / 2 : ℝ) * ε)) * (δ ^ (3 / 2 : ℝ))⁻¹ :=
    one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).mpr (hν32_le.trans hsqrt_le1))
      hδ32_ge1
  have hB_over_eps :
      B_ζ / eps0 = (B_ζ / C_eps0) * (1 / (ν ^ (3 / 2 : ℝ) * ε)) * (δ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [heps0_eq]
    dsimp only [ν]
    field_simp [hCeps0.ne', (Real.rpow_pos_of_pos hν_pos _).ne', hε_pos.ne',
      (Real.rpow_pos_of_pos hδ_pos _).ne']
  have hCw_pos : 0 < C_w := by rw [hCw_eq]; positivity
  have hCw_ge1 : 1 ≤ C_w := by
    rw [hCw_eq]
    linarith [show 0 ≤ (2 / (α * (1 / sb_beta))) * (B_ζ / C_eps0) by positivity]
  have hlog_le_Cw : logTerm ≤ C_w * (1 / (ν ^ (3 / 2 : ℝ) * ε)) * (δ ^ (3 / 2 : ℝ))⁻¹ := by
    calc logTerm ≤ (2 / (α * (1 / sb_beta))) * (B_ζ / eps0) + 1 := hlog_le
      _ = (2 / (α * (1 / sb_beta))) * ((B_ζ / C_eps0) * (1 / (ν ^ (3 / 2 : ℝ) * ε)) *
            (δ ^ (3 / 2 : ℝ))⁻¹) + 1 := by rw [hB_over_eps]
      _ ≤ (2 / (α * (1 / sb_beta))) * ((B_ζ / C_eps0) * (1 / (ν ^ (3 / 2 : ℝ) * ε)) *
            (δ ^ (3 / 2 : ℝ))⁻¹) + 1 * ((1 / (ν ^ (3 / 2 : ℝ) * ε)) * (δ ^ (3 / 2 : ℝ))⁻¹) := by
          linarith
      _ = C_w * (1 / (ν ^ (3 / 2 : ℝ) * ε)) * (δ ^ (3 / 2 : ℝ))⁻¹ := by rw [hCw_eq]; ring
  have hT0_pos_bd : 1 ≤ (T0 : ℝ) := (le_max_left 1 logTerm).trans (Nat.le_ceil _)
  have hT0_bd : logTerm ≤ (T0 : ℝ) := (le_max_right 1 logTerm).trans (Nat.le_ceil _)
  have hT0_ceil_le : (T0 : ℝ) ≤ (δ / 2) * (T : ℝ) := by
    have h1_le_rhs : 1 ≤ C_w * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCw_ge1 hinv_dnv_ge1) hδ3_ge1
    have hlog2 : logTerm ≤ C_w * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ := by
      calc logTerm ≤ C_w * (1 / (ν ^ (3 / 2 : ℝ) * ε)) * (δ ^ (3 / 2 : ℝ))⁻¹ := hlog_le_Cw
        _ ≤ C_w * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hν_ge1_or_bound hCw_pos.le)
              hδ32_le_3 (inv_nonneg.mpr (Real.rpow_pos_of_pos hδ_pos _).le) (by positivity)
    have hlog_le_half : max 1 logTerm ≤ C_w * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ :=
      max_le h1_le_rhs hlog2
    have hT0_lt : (T0 : ℝ) < max 1 logTerm + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhalf_ge : C_w * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ + 1 ≤ (δ / 2) * (T : ℝ) := by
      have hT_mul : (δ / 2) * (C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4)) ≤ (δ / 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_real (by positivity)
      have h1 : (δ / 2) * (C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4)) =
          (C_T / 2) * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ := by
        field_simp [hd_pos.ne', hν_pos.ne', hε_pos.ne', hδ_pos.ne']
      have hpart1 : C_w * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ ≤
          (C_T / 4) * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      have hpart2 : (1 : ℝ) ≤ (C_T / 4) * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 3)⁻¹ :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith) hinv_dnv_ge1) hδ3_ge1
      linarith
    linarith
  have hT0_le_T : T0 ≤ T := by
    have hT0_lt_T : (T0 : ℝ) < (T : ℝ) := by
      have h1 : (δ / 2) * (T : ℝ) < 1 * (T : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.mpr hT_pos)
      linarith
    exact Nat.cast_le.mp hT0_lt_T.le
  have hK_le : sb_beta + (sb_beta + Δ) * ((K + 2 : ℕ) : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ := by
    have hΔ_le_cD : Δ ≤ c_desc / D := by
      rw [hΔ_eq]
      have h1 : (d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3 ≤ 1 := by
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_lt.le
        calc (d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3 = ((d : ℝ) * ν ^ 3 * ε ^ 3) * δ ^ 3 := by ring
          _ ≤ 1 * 1 := mul_le_mul hdnv_le1 hδ3 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      calc (c_desc / D) * (d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3
          = (c_desc / D) * ((d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3) := by ring
        _ ≤ (c_desc / D) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c_desc / D := mul_one _
    have hlhs_le : sb_beta + (sb_beta + Δ) * ((K + 2 : ℕ) : ℝ) ≤
        sb_beta + (sb_beta + c_desc / D) * ((K + 2 : ℕ) : ℝ) := by gcongr
    have hrhs_ge : C_base * (c_desc / D) ≤ (δ / 2) * (T : ℝ) * Δ := by
      have hT_mul : (δ / 2) * (C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4)) ≤ (δ / 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_real (by positivity)
      have h_eq' : (δ / 2) * (C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4)) * Δ =
          (C_T / 2) * (c_desc / D) := by
        rw [hΔ_eq]
        change (δ / 2) * (C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4)) *
            ((c_desc / D) * (d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3) = (C_T / 2) * (c_desc / D)
        field_simp [hd_pos.ne', hν_pos.ne', hε_pos.ne', hδ_pos.ne', hD.ne']
      calc C_base * (c_desc / D) ≤ (C_T / 2) * (c_desc / D) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (δ / 2) * (C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4)) * Δ := h_eq'.symm
        _ ≤ (δ / 2) * (T : ℝ) * Δ := mul_le_mul_of_nonneg_right hT_mul hΔ_pos.le
    have hCbase_eq : C_base * (c_desc / D) =
        2 * (sb_beta + (sb_beta + c_desc / D) * ((K + 2 : ℕ) : ℝ)) := by
      rw [hCb_eq]; field_simp [hcd.ne', hD.ne']
    have h2pos : 0 ≤ sb_beta + (sb_beta + c_desc / D) * ((K + 2 : ℕ) : ℝ) := by positivity
    linarith
  exact ⟨hΔ_pos, hT0_pos_bd, hT0_bd, hT0_ceil_le, hT0_le_T, hK_le⟩

/-- Main escape theorem for Sharpness-Aware Perturbation:
under `LocalMinimaNeighborhood`, `SmoothnessBounds`, `EmpiricalRiskLoss`, and
`SampleSmoothnessBounds`, for all sufficiently small `ε > 0`, `δ ∈ (0, 1)`, and initial points
`x₀ ∈ Metric.thickening ζ₀ XStar` (with `ζ₀ ∈ (0, ζ)`), taking `ν = min d (ε ^ (-1 / 3))`:
1. Stage 1 (`Algorithm 2`) with `η = C_η ν δ ε`, `η' = 1 / β`, `ρ = C_ρ ν δ √ε`,
   `eps0 = C_{ε₀} ν^{3/2} δ^{3/2} ε`, and `T = ⌈C_T d⁻¹ ε⁻² max 1 (1 / (d³ ε)) δ⁻⁴⌉₊`
   satisfies `(1 / α) * eps0 ≤ C_init √ε` and returns `x̂ ∈ Metric.thickening ζ XStar` which is
   an `((1 / α) * eps0, √ε / 2)`-flat local minimum (`(O(eps0), √ε)`-flat) with probability at
   least `1 - 2 δ` (assuming Remark 2 nonvanishing sample gradients);
2. Stage 2 (unperturbed gradient descent starting from `x̂` with step size `η_gd = c_gd ε`)
   reaches an `(ε, √ε)`-flat local minimum inside `Metric.thickening ζ XStar` in
   `T_gd ≤ C_gd ε⁻¹ log (1 / ε)` steps. -/
theorem sam_escape_sharp_minima
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    ∃ ζ₀ ∈ Ioo (0 : ℝ) ζ, ∃ ε_max > (0 : ℝ),
      ∃ C_η > (0 : ℝ), ∃ C_ρ > (0 : ℝ), ∃ C_eps0 > (0 : ℝ), ∃ C_T > (0 : ℝ),
      ∃ C_init > (0 : ℝ), ∃ c_gd > (0 : ℝ), ∃ C_gd > (0 : ℝ),
        ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
          let d := Module.finrank ℝ E
          let ν := samNu d ε
          let η := C_η * ν * δ * ε
          let ρ := C_ρ * ν * δ * Real.sqrt ε
          let eps0 := C_eps0 * ν ^ (3 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) * ε
          let T := ⌈C_T * (d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε)) *
            δ ^ (-4 : ℝ)⌉₊
          ∀ ⦃x0 : E⦄, x0 ∈ Metric.thickening ζ₀ XStar →
            (∀ (T' : ℕ), T' ≤ T + 1 → ∀ (samples : Fin T' → Fin n × ℝ),
              (∀ s : Fin T', (samples s).2 ∈ ({-1, 1} : Set ℝ)) →
              ∀ t (ht : t ≤ T') (i : Fin n),
                gradient (fi i) (samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples t ht) ≠ 0) →
            ((1 / α) * eps0 ≤ C_init * Real.sqrt ε) ∧
            (1 - 2 * δ ≤
              (samMeasure n T).real
                {ω : SAMSampleSpace n T |
                  samOutput f fi η (1 / sb.beta) ρ eps0 x0 T ω ∈ Metric.thickening ζ XStar ∧
                  IsApproxFlatLocalMin f Φ ((1 / α) * eps0) (Real.sqrt ε / 2)
                    (samOutput f fi η (1 / sb.beta) ρ eps0 x0 T ω)}) ∧
            (∀ xHat : E, xHat ∈ Metric.thickening ζ XStar →
              IsApproxFlatLocalMin f Φ (C_init * Real.sqrt ε) (Real.sqrt ε / 2) xHat →
              let η_gd := c_gd * ε
              let gdIter : ℕ → E := fun k ↦ (fun z ↦ z - η_gd • gradient f z)^[k] xHat
              ∃ T_gd : ℕ,
                (T_gd : ℝ) ≤ C_gd * ε⁻¹ * Real.log (1 / ε) ∧
                gdIter T_gd ∈ Metric.thickening ζ XStar ∧
                IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) (gdIter T_gd)) := by
  have hα_pos : 0 < α := hnb.alpha_pos
  have hζ_pos : 0 < ζ := hnb.zeta_pos
  have hβ_pos : 0 < sb.beta := sb.beta_pos
  have hdPhi_pos : 0 < sb.boundDPhi := sb.bound_dPhi_pos
  have hd_nat : 0 < Module.finrank ℝ E := Module.finrank_pos
  let L0 := samL0 her.n_pos sb ssb
  have hL0_pos : 0 < L0 := samL0_pos her.n_pos sb ssb
  let D : ℝ := L0 ^ 3 * sb.boundDPhi ^ 2 * sb.beta ^ 2
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos hdPhi_pos 2))
    (pow_pos hβ_pos 2)
  let c_η := samCEta her.n_pos α sb ssb
  have hc_ge : 512 ≤ c_η := samCEta_ge her.n_pos α sb ssb
  have hc_pos : 0 < c_η := by linarith only [hc_ge]
  let C_η : ℝ := 1 / (c_η * L0 * sb.boundDPhi ^ 2 * sb.beta ^ 2)
  let C_ρ : ℝ := 1 / (128 * L0)
  let C_eps0 : ℝ := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ
  have hCη_pos : 0 < C_η := by dsimp [C_η]; positivity
  have hCρ_pos : 0 < C_ρ := by dsimp [C_ρ]; positivity
  have hβ52_pos : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
  have hCeps0_pos : 0 < C_eps0 := by dsimp [C_eps0]; positivity
  let C_init := samCInit her.n_pos α sb ssb
  have hCinit_pos : 0 < C_init := samCInit_pos hnb her.n_pos sb ssb
  obtain ⟨c_gd, hc_gd_pos, C_gd, hC_gd_pos, ε_max_gd, hε_gd_pos, hgd_ref⟩ :=
    sam_gd_refinement hnb sb hCinit_pos
  let R_ζ : ℝ := 1 + Real.sqrt (sb.beta / α) +
    (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α)
  have hRζ_ge : 1 ≤ R_ζ := by
    have : 0 ≤ Real.sqrt (sb.beta / α) +
        (2 * sb.beta ^ 2 / α) * (1 / sb.beta) * Real.sqrt (sb.beta / α) := by positivity
    dsimp [R_ζ]; linarith
  let ζ₀ : ℝ := ζ / (4 * R_ζ)
  have hζ₀_pos : 0 < ζ₀ := div_pos hζ_pos (by positivity)
  have hζ₀_lt : ζ₀ < ζ := by rw [div_lt_iff₀ (by positivity)]; nlinarith [hζ_pos, hRζ_ge]
  have hζ₀_rad : R_ζ * ζ₀ < ζ / 2 := by
    have hmul : R_ζ * ζ₀ = ζ / 4 := by
      dsimp [ζ₀]; field_simp [(by linarith : (0 : ℝ) < R_ζ).ne']
    linarith [hζ_pos]
  let c_desc : ℝ := 1 / (16 * 128 ^ 2 * c_η)
  have hcd_pos : 0 < c_desc := by positivity
  let K : ℕ := ⌈sb.beta / α⌉₊
  let B_ζ : ℝ := Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt ((sb.beta / 2) * ζ₀ ^ 2)
  have hBζ_pos : 0 < B_ζ := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))
  let C_w : ℝ := (2 / (α * (1 / sb.beta))) * (B_ζ / C_eps0) + 1
  let C_base : ℝ := (2 * (sb.beta + (sb.beta + c_desc / D) * ((K + 2 : ℕ) : ℝ)) * D) / c_desc
  let C_T : ℝ := max 4 (max (4 * C_w) (2 * C_base))
  have hCT_pos : 0 < C_T := by positivity
  let ε_max : ℝ := min 1 (min (1 / (Module.finrank ℝ E : ℝ) ^ 2)
    (min ((samSmallSixthBound her.n_pos α sb ssb c_η) ^ 6) ε_max_gd))
  have hε_max_pos : 0 < ε_max := lt_min zero_lt_one (lt_min (by positivity) (lt_min
    (pow_pos (samSmallSixthBound_pos hnb her.n_pos sb ssb hc_ge) 6) hε_gd_pos))
  refine ⟨ζ₀, ⟨hζ₀_pos, hζ₀_lt⟩, ε_max, hε_max_pos, C_η, hCη_pos, C_ρ, hCρ_pos,
    C_eps0, hCeps0_pos, C_T, hCT_pos, C_init, hCinit_pos, c_gd, hc_gd_pos, C_gd, hC_gd_pos, ?_⟩
  intro ε δ hε_pos hε_le hδ_pos hδ_lt d ν η ρ eps0 T x0 hx0 hwd
  have hε_le_1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_le_d2 : ε ≤ 1 / (d : ℝ) ^ 2 :=
    hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_sb : ε ≤ (samSmallSixthBound her.n_pos α sb ssb c_η) ^ 6 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_gd : ε ≤ ε_max_gd :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hη_pos, hη_beta, hη_alpha, hρ_pos, _, hη_rho, h4ρ_lt, _, heps0_ρ3_raw, _, _, _⟩ :=
    sam_params_regimes_of_le_sixthBound hnb her.n_pos sb ssb hd_nat hc_ge hε_pos hε_le_sb
      hδ_pos hδ_lt
  have hζ_sub : ζ / 2 ≤ ζ - ρ := by linarith
  obtain ⟨hdist_Cinit, heps0_eq⟩ := sam_dist_le_sqrt_eps hnb her.n_pos sb ssb hd_nat
    hε_pos hδ_pos hδ_lt
  have heps0_raw :
      (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ = eps0 := by
    calc (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
        = C_eps0 * ν ^ (3 / 2 : ℝ) * δ ^ (3 / 2 : ℝ) * ε := heps0_eq
      _ = eps0 := rfl
  have heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ := by
    rw [← heps0_raw]; exact heps0_ρ3_raw
  have hinv_comp : 1 / ((d : ℝ) * ν ^ 3 * ε ^ 3) =
      (d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε)) :=
    one_div_finrank_mul_samNu_cube_mul_eps_cube hd_nat hε_pos
  have hν_pos : 0 < ν := samNu_pos hd_nat hε_pos
  have hT_rew : C_T * (d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε)) * δ ^ (-4 : ℝ) =
      C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4) := by
    calc C_T * (d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε)) * δ ^ (-4 : ℝ)
        = C_T * ((d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε))) * δ ^ (-4 : ℝ) := by
          ring
      _ = C_T * (1 / ((d : ℝ) * ν ^ 3 * ε ^ 3)) * (δ ^ 4)⁻¹ := by
          rw [← hinv_comp, Real.rpow_neg hδ_pos.le,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4) := by ring
  have hT_bound_pos : 0 < C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4) := by positivity
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (hT_rew ▸ hT_bound_pos)
  have hT_real : C_T / ((d : ℝ) * ν ^ 3 * ε ^ 3 * δ ^ 4) ≤ (T : ℝ) := hT_rew ▸ Nat.le_ceil _
  let Δ : ℝ := (c_desc / D) * (d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3
  have hζ₀_lt_half : ζ₀ < ζ / 2 := by
    have : ζ₀ ≤ R_ζ * ζ₀ := by simpa using mul_le_mul_of_nonneg_right hRζ_ge hζ₀_pos.le
    linarith [hζ₀_rad]
  obtain ⟨zStar, hzStar, hxz⟩ := Metric.mem_thickening_iff.mp hx0
  have hseg_z0_full : segment ℝ zStar x0 ⊆ Metric.thickening ζ XStar := by
    have hx0_ball : x0 ∈ Metric.ball zStar (ζ / 2) := by
      simpa [Metric.mem_ball] using hxz.trans hζ₀_lt_half
    exact (((convex_ball zStar (ζ / 2)).segment_subset
      (Metric.mem_ball_self (half_pos hζ_pos)) hx0_ball).trans
      fun w hw ↦ Metric.mem_thickening_iff.mpr ⟨zStar, hzStar, hw⟩).trans
      fun w hw ↦ by
        obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp hw
        exact Metric.mem_thickening_iff.mpr ⟨u, hu, by linarith [hζ_pos]⟩
  have hf_Phi0 : f (Φ x0) = f zStar := by
    rw [f_Phi_eq_of_segment_mem hnb hseg_z0_full, hnb.Phi_eq_self_of_mem zStar hzStar]
  have hx0_sub_bd : f x0 - f (Φ x0) ≤ (sb.beta / 2) * ζ₀ ^ 2 := by
    have hdesc0 := descent_lemma_of_lipschitz_gradient hnb sb hseg_z0_full
    rw [hnb.gradient_eq_zero_of_mem zStar hzStar, inner_zero_left, add_zero] at hdesc0
    rw [hf_Phi0]
    have hdist_sq : ‖x0 - zStar‖ ^ 2 ≤ ζ₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hxz.le) 2
    linarith [mul_le_mul_of_nonneg_left hdist_sq (by positivity : 0 ≤ sb.beta / 2)]
  have hM0_le_B : Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) ≤ B_ζ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx0_sub_bd) (Real.sqrt_nonneg _)
  have heps0_pos' : 0 < eps0 := by
    dsimp only [eps0]
    exact mul_pos (mul_pos (mul_pos hCeps0_pos (Real.rpow_pos_of_pos hν_pos _))
      (Real.rpow_pos_of_pos hδ_pos _)) hε_pos
  let logTerm : ℝ := (2 / (α * (1 / sb.beta))) *
    Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) + 1
  have hlog_bd :
      Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) ≤
        B_ζ / eps0 := by
    have hratio_le : Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0 ≤
        B_ζ / eps0 := div_le_div_of_nonneg_right hM0_le_B heps0_pos'.le
    rcases le_or_gt
        (Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (f x0 - f (Φ x0)) / eps0) 0 with
        hle0 | hgt0
    · have hlog0 : Real.log (Real.sqrt (2 * sb.beta ^ 2 / α) *
          Real.sqrt (f x0 - f (Φ x0)) / eps0) ≤ 0 := by
        rcases eq_or_lt_of_le hle0 with h0 | hlt0
        · rw [h0, Real.log_zero]
        · exact False.elim ((div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)) heps0_pos'.le).not_gt hlt0)
      exact hlog0.trans (div_nonneg hBζ_pos.le heps0_pos'.le)
    · exact (Real.log_le_sub_one_of_pos hgt0).trans (by linarith)
  have hlog_le_rhs : logTerm ≤ (2 / (α * (1 / sb.beta))) * (B_ζ / eps0) + 1 :=
    (add_le_add_left (mul_le_mul_of_nonneg_left hlog_bd
      (div_nonneg zero_le_two (mul_nonneg hα_pos.le (one_div_nonneg.mpr hβ_pos.le)))) 1)
  let T0 : ℕ := ⌈max 1 logTerm⌉₊
  obtain ⟨hΔ_pos, hT0_pos_bd, hT0_bd, hT0_ceil_le, hT0_le_T, hK_le⟩ := sam_T0_K_bounds hd_nat
    hε_pos hε_le_1 hε_le_d2 hδ_pos hδ_lt hα_pos hβ_pos hcd_pos hD_pos hCeps0_pos hBζ_pos rfl rfl
    (le_max_left 4 _) ((le_max_left (4 * C_w) _).trans (le_max_right 4 _))
    ((le_max_right (4 * C_w) _).trans (le_max_right 4 _)) hT_pos hT_real rfl rfl hlog_le_rhs
  have hK_bd : (1 / (2 * α)) * eps0 ^ 2 ≤ (K : ℝ) * (eps0 ^ 2 / (2 * sb.beta)) := by
    have hce : sb.beta / α ≤ (K : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hce (by positivity : 0 ≤ eps0 ^ 2 / (2 * sb.beta))
    have heq_l : (sb.beta / α) * (eps0 ^ 2 / (2 * sb.beta)) = (1 / (2 * α)) * eps0 ^ 2 := by
      field_simp [hα_pos.ne', hβ_pos.ne']
    exact hmul.trans_eq' heq_l
  have hΔ_eq : 1 / (16 * 128 ^ 2 * c_η * D) * (d : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3 = Δ := by
    dsimp only [Δ, c_desc]; field_simp [hc_pos.ne', hD_pos.ne']
  have hbounds_all : ∀ samples : Fin T → Fin n × ℝ,
      (∀ s : Fin T, (samples s).2 ∈ ({-1, 1} : Set ℝ)) →
      (∀ t (ht : t ≤ T),
        samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples t ht ∈ Metric.thickening (ζ - ρ) XStar ∧
        ∀ i : Fin n,
          gradient (fi i) (samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples t ht) ≠ 0) ∧
      (∀ q_T : Fin n × ℝ, q_T.2 ∈ ({-1, 1} : Set ℝ) →
        samStep f fi η (1 / sb.beta) ρ eps0
          (samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples T le_rfl) q_T ∈
            Metric.thickening (ζ - ρ) XStar ∧
        ∀ i : Fin n, gradient (fi i) (samStep f fi η (1 / sb.beta) ρ eps0
          (samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples T le_rfl) q_T) ≠ 0) ∧
      (∃ S : Finset (Fin T), S.card ≤ K + 2 ∧
        ∀ k : Fin T, T0 ≤ k.val →
          eps0 < ‖gradient f (samIterate f fi η (1 / sb.beta) ρ eps0 x0 samples (k.val + 1)
            (Nat.succ_le_of_lt k.isLt))‖ →
          k ∈ S) := fun samples hσ ↦ by
    have hσ_abs : ∀ s : Fin T, |(samples s).2| ≤ 1 := fun s ↦ by
      have h := hσ s
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> rw [h] <;> norm_num
    obtain ⟨h1, h2, ⟨S, hScard, hSmem⟩⟩ := sam_warmup_and_post_bounds hnb sb her ssb
      hη_pos hη_beta hη_alpha hρ_pos hη_rho heps0_raw.le heps0_ρ3 h4ρ_lt hζ₀_pos hζ₀_rad
      hζ_sub hx0 hT0_bd hT0_pos_bd hT0_le_T K hK_bd samples hσ_abs
    refine ⟨fun t ht ↦ ⟨h1 t ht, hwd T (Nat.le_succ T) samples hσ t ht⟩,
      fun q_T hq_T ↦ ?_, ⟨S, hScard, hSmem⟩⟩
    have hq_T_abs : |q_T.2| ≤ 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_T
      rcases hq_T with h | h <;> rw [h] <;> norm_num
    refine ⟨h2 q_T hq_T_abs, ?_⟩
    have hsnoc := samIterate_snoc_eq f fi η (1 / sb.beta) ρ eps0 x0 samples q_T
    have hσ_snoc : ∀ s : Fin (T + 1),
        ((Fin.snoc samples q_T : Fin (T + 1) → Fin n × ℝ) s).2 ∈ ({-1, 1} : Set ℝ) := by
      intro s
      refine Fin.lastCases ?_ (fun j ↦ ?_) s
      · simpa only [Fin.snoc_last] using hq_T
      · simpa only [Fin.snoc_castSucc] using hσ j
    rw [← hsnoc.2]
    exact hwd (T + 1) le_rfl (Fin.snoc samples q_T) hσ_snoc (T + 1) le_rfl
  have hstage1_raw := sam_escape_apply_markov hnb sb her ssb rfl hε_pos hε_le_sb hδ_pos hδ_lt
    hρ_pos hT_pos hΔ_pos hT0_ceil_le hK_le rfl rfl heps0_raw rfl hΔ_eq hbounds_all
  have hdist_Cinit' : (1 / α) * eps0 ≤ C_init * Real.sqrt ε := by
    change (1 / α) * eps0 ≤ samCInit her.n_pos α sb ssb * Real.sqrt ε
    rw [← heps0_raw]
    exact hdist_Cinit
  refine ⟨hdist_Cinit', hstage1_raw,
    fun xHat hxHat hflat ↦ hgd_ref hε_pos hε_le_gd hxHat hflat⟩

end EscapeGuaranteesSAM

end Papers.arxiv_2305_15659
