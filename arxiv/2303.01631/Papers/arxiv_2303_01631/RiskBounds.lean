module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear
   Systems in Uncertain Environments via Motion Primitives", arXiv:2303.01631 (v2),
   https://arxiv.org/abs/2303.01631. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.RiskContour

/-!
# Single-Cycle and Multi-Cycle Risk Bounds and Risk Allocation

This module formalizes the theoretical risk-bounded safety guarantees and user-side risk
allocation rules for real-time tube-based non-Gaussian motion planning in Han, Jasour, and
Williams (`arXiv:2303.01631v2`):

1. **Single-cycle collision probability bounds**:
   - Event-level Law of Total Probability bound `singleCycle_collision_prob_le` showing that if a
     measurable tube event `E` holds with probability at least `1 - Δ_tube` and the conditional
     collision probability inside `E` is at most `Δ_o`, then the unconditional collision
     probability is at most `Δ_o + Δ_tube`.
   - Product-measure Fubini bridges `singleCycle_product_collision_prob_le`,
     `singleCycle_product_collision_prob_le_of_innerRiskContour`, and
     `singleCycle_product_collision_prob_le_of_moments` over independent state and obstacle-noise
     probability spaces `(Ω_x, P_x)` and `(Ω_w, P_w)`, together with multi-obstacle extensions
     `singleCycle_multiObstacle_product_collision_prob_le`,
     `singleCycle_multiObstacle_product_collision_prob_le_of_div`, and
     `singleCycle_multiObstacle_product_collision_prob_le_of_jointInnerRiskContour`, and closed-loop
     rollout specialization `singleCycle_rollout_product_collision_prob_le`.
   - Single-space independent state-and-noise bridge `singleCycle_indep_collision_prob_le`.
2. **Multi-cycle (`N` planning cycles) trajectory containment**:
   - Chain-rule inductive lower bound `multiCycle_tube_containment_ge_of_cond` and mutual
     independence specialization `multiCycle_tube_containment_ge_of_indep` showing
     `(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)`.
   - First-order Bernoulli complement bound `one_sub_pow_le_mul` and complementary multi-cycle
     tube-escape probability bound `multiCycle_tube_escape_prob_le`.
3. **Multi-cycle (`N` planning cycles) collision risk bounds**:
   - Repaired `N`-cycle union-bound theorems `multiCycle_collision_prob_le`,
     `multiCycle_collision_prob_le_of_cond`, `multiCycle_collision_prob_le_of_indep_tubes`, and
     `multiCycle_indep_collision_prob_le` yielding
     `P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N)` and
     `P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube`.
   - Multi-obstacle `N`-cycle bounds `multiCycle_multiObstacle_collision_prob_le` and
     `multiCycle_multiObstacle_collision_prob_le_of_div`.
   - Independent-cycle safe-event product bounds `multiCycle_collision_prob_le_of_indep` and
     `multiCycle_collision_prob_le_of_iIndepSet`, plus conditional-union variant
     `multiCycle_collision_prob_le_of_union_cond`.
4. **User-side risk allocation and end-to-end guarantees**:
   - Repaired user-side risk allocation bounds `riskAllocation_bound` and
     `riskAllocation_multiObstacle_bound`, exact algebraic chain `riskAllocation_paper_algebra`, and
     end-to-end `N`-cycle safety guarantees `multiCycle_collision_prob_le_of_riskAllocation` and
     `multiCycle_multiObstacle_collision_prob_le_of_riskAllocation`.
5. **Non-vacuity witnesses and source erratum counterexample**:
   - Concrete product-measure witness `nonvacuous_singleCycle_product_collision_bound` and
     two-cycle counterexample `erratum_multiCycle_missing_factor_N` on `rademacherMeasure`.

## Main declarations

- `singleCycle_collision_prob_le`, `singleCycle_collision_prob_le_of_joint`,
  `measurableSet_obstacleSet_pair`, `measurableSet_obstacleSet_prod`,
  `measurableSet_jointObstacleSet_prod`, `singleCycle_product_collision_prob_le`,
  `singleCycle_product_collision_prob_le_of_innerRiskContour`,
  `singleCycle_product_collision_prob_le_of_moments`,
  `singleCycle_multiObstacle_product_collision_prob_le`,
  `singleCycle_multiObstacle_product_collision_prob_le_of_div`,
  `singleCycle_multiObstacle_product_collision_prob_le_of_jointInnerRiskContour`,
  `measurable_stochasticRollout`, `singleCycle_rollout_product_collision_prob_le`,
  `singleCycle_indep_collision_prob_le`.
- `multiCycle_tube_containment_ge_of_cond`, `multiCycle_tube_containment_ge_of_indep`,
  `one_sub_pow_le_mul`, `multiCycle_tube_escape_prob_le`.
- `multiCycle_collision_prob_le`, `multiCycle_collision_prob_le_of_cond`,
  `multiCycle_collision_prob_le_of_indep_tubes`, `multiCycle_multiObstacle_collision_prob_le`,
  `multiCycle_multiObstacle_collision_prob_le_of_div`, `multiCycle_collision_prob_le_of_indep`,
  `multiCycle_collision_prob_le_of_iIndepSet`, `multiCycle_collision_prob_le_of_union_cond`,
  `multiCycle_indep_collision_prob_le`.
- `riskAllocation_bound`, `riskAllocation_multiObstacle_bound`, `riskAllocation_paper_algebra`,
  `multiCycle_collision_prob_le_of_riskAllocation`,
  `multiCycle_multiObstacle_collision_prob_le_of_riskAllocation`.
- `nonvacuous_singleCycle_product_collision_bound`, `erratum_multiCycle_missing_factor_N`.

## Source correspondence

In `sec/method/method_6_summary.tex` (`arXiv:2303.01631v2`):
- Single-cycle tube containment `\eqref{eq:theoretical_guarantee_eq1}`, conditional collision
  bound `\eqref{eq:theoretical_guarantee_eq2}`, and Law of Total Probability bound
  `\eqref{eq:bound_one_cycle}`: `singleCycle_collision_prob_le`,
  `singleCycle_product_collision_prob_le`,
  `singleCycle_product_collision_prob_le_of_innerRiskContour`,
  `singleCycle_multiObstacle_product_collision_prob_le`.
- Multi-cycle (`N` planning cycles) trajectory containment (Eq. (21)):
  `multiCycle_tube_containment_ge_of_cond`, `multiCycle_tube_containment_ge_of_indep`,
  `one_sub_pow_le_mul`, `multiCycle_tube_escape_prob_le`.
- Multi-cycle collision risk bounds `\eqref{eq:N_cycle_bound_1}` and `\eqref{eq:N_cycle_bound_2}`:
  `multiCycle_collision_prob_le`, `multiCycle_multiObstacle_collision_prob_le`,
  `multiCycle_collision_prob_le_of_indep`, `multiCycle_collision_prob_le_of_union_cond`.
- User-side risk allocation `\eqref{eq:risk_allocation}` and Eq. (25):
  `riskAllocation_bound`, `riskAllocation_multiObstacle_bound`, `riskAllocation_paper_algebra`,
  `multiCycle_collision_prob_le_of_riskAllocation`.

## Formalization notes

- In `sec/method/method_6_summary.tex` (`arXiv:2303.01631v2`),
  Equations `\eqref{eq:N_cycle_bound_1}`--`\eqref{eq:risk_allocation}` state that when each
  single cycle satisfies conditional collision probability at most $\Delta_o$ inside its tube and
  joint tube containment over $N$ cycles has probability at least $(1 - \Delta_{\mathrm{tube}})^N$,
  the overall $N$-cycle collision probability satisfies
  $\mathrm{Prob}(B_N) \leq \Delta_o + (1 - (1 - \Delta_{\mathrm{tube}})^N) \leq
  \Delta_o + N \Delta_{\mathrm{tube}}$, and that choosing $\Delta_o + M \Delta_{\mathrm{tube}} \leq
  \Delta$ for $N \leq M$ bounds $\mathrm{Prob}(B_N)$ by $\Delta$. Because $B_N = \bigcup_{k=0}^{N-1}
  C_k$ is a union over $N$ planning cycles, summing the per-cycle conditional bounds
  $\mathrm{Prob}(C_k \cap E_k) \leq \Delta_o$ across $k = 0, \ldots, N - 1$ introduces a factor
  of $N$ on $\Delta_o$:
  $$\mathrm{Prob}(B_N) \leq N \Delta_o + (1 - (1 - \Delta_{\mathrm{tube}})^N) \leq
    N \Delta_o + N \Delta_{\mathrm{tube}}$$
  (and $N K \Delta_o + N \Delta_{\mathrm{tube}}$ for $K$ obstacles per cycle), unless one assumes
  the stronger joint union bound $\mathrm{Prob}(B_N \cap A_N) \leq \Delta_o$
  (`multiCycle_collision_prob_le_of_union_cond`). Correspondingly, the user-side risk allocation
  for horizon bound $M \geq N$ requires $M \Delta_o + M \Delta_{\mathrm{tube}} \leq \Delta$
  (`riskAllocation_bound`, `multiCycle_collision_prob_le_of_riskAllocation`). The witness
  `erratum_multiCycle_missing_factor_N` exhibits $N = 2$ cycles with $\Delta_{\mathrm{tube}} = 0$
  and $\Delta_o = 1/2$ where $\mathrm{Prob}(B_2) = 1 > 1/2 = \Delta_o + (1 - (1 - 0)^2)$.
-/

@[expose] public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. Single-Cycle Collision Probability Bounds -/

section SingleCycleBounds

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) :
    P.real A ≤ 1 := by
  rw [← probReal_univ (μ := P)]
  exact measureReal_mono (Set.subset_univ A) (measure_ne_top P Set.univ)

private lemma measureReal_le_inter_add_compl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real B ≤ P.real (B ∩ A) + P.real Aᶜ := by
  have hSplit : P.real B = P.real (B ∩ A) + P.real (B \ A) := by
    rw [← Set.inter_union_sdiff B A, measureReal_union disjoint_inf_sdiff (hB.diff hA),
      Set.inter_union_sdiff]
  have hDiff : P.real (B \ A) ≤ P.real Aᶜ :=
    measureReal_mono (Set.sdiff_subset_compl B A) (measure_ne_top P Aᶜ)
  linarith

/-- **Single-cycle collision probability bound**: on any probability space `(Ω, P)`, if a
measurable tube event `E` holds with probability at least `1 - Δ_tube`, `0 ≤ Δ_o`, and the
joint collision-and-tube probability satisfies `P.real (C ∩ E) ≤ Δ_o * P.real E`, then the
unconditional collision probability satisfies `P.real C ≤ Δ_o + Δ_tube`. -/
theorem singleCycle_collision_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E C : Set Ω}
    (hE : MeasurableSet E) (hC : MeasurableSet C)
    {Δ_tube Δ_o : ℝ} (hTube : 1 - Δ_tube ≤ P.real E) (hΔo : 0 ≤ Δ_o)
    (hCond : P.real (C ∩ E) ≤ Δ_o * P.real E) :
    P.real C ≤ Δ_o + Δ_tube := by
  have hDecomp := measureReal_le_inter_add_compl P hE hC
  have hCompl : P.real E + P.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE, probReal_univ]
  have hMul : Δ_o * P.real E ≤ Δ_o :=
    mul_le_of_le_one_right hΔo (measureReal_le_one_of_prob P E)
  linarith

/-- Joint-event variant of `singleCycle_collision_prob_le`: when `P.real (C ∩ E) ≤ Δ_o` and
`1 - Δ_tube ≤ P.real E` for measurable events `E` and `C`, we have `P.real C ≤ Δ_o + Δ_tube`. -/
theorem singleCycle_collision_prob_le_of_joint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E C : Set Ω}
    (hE : MeasurableSet E) (hC : MeasurableSet C)
    {Δ_tube Δ_o : ℝ} (hTube : 1 - Δ_tube ≤ P.real E)
    (hJoint : P.real (C ∩ E) ≤ Δ_o) :
    P.real C ≤ Δ_o + Δ_tube := by
  have hDecomp := measureReal_le_inter_add_compl P hE hC
  have hCompl : P.real E + P.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE, probReal_univ]
  linarith

private lemma measurable_evalObstaclePoly_pair {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω → Fin d → ℝ} (hw : Measurable w) (t : ℝ) :
    Measurable (fun ω : Ω ↦ evalObstaclePoly p (X ω) (w ω) t) := by
  have heq : (fun ω : Ω ↦ evalObstaclePoly p (X ω) (w ω) t) =
      fun ω : Ω ↦ ∑ γ ∈ p.support, p.coeff γ *
        ∏ s : Fin n ⊕ Fin d ⊕ Unit,
          Sum.elim (X ω) (Sum.elim (w ω) (fun _ ↦ t)) s ^ γ s := by
    ext ω
    rw [evalObstaclePoly_def, MvPolynomial.eval_eq']
  rw [heq]
  refine Finset.measurable_sum p.support fun γ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun s _ ↦ ?_)
  rcases s with i | (j | u)
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hX).pow_const _
  · exact ((measurable_pi_apply j).comp hw).pow_const _
  · simp only [Sum.elim_inr]
    exact measurable_const

/-- Measurability of the polynomial obstacle collision event
`{ω : Ω | X ω ∈ obstacleSet p (w ω) t}` for measurable state `X` and noise `w` on `Ω`. -/
theorem measurableSet_obstacleSet_pair {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω → Fin d → ℝ} (hw : Measurable w) (t : ℝ) :
    MeasurableSet {ω : Ω | X ω ∈ obstacleSet p (w ω) t} := by
  simp_rw [mem_obstacleSet_iff]
  exact measurableSet_le (measurable_evalObstaclePoly_pair p hX hw t) measurable_const

/-- Product-space measurability of the polynomial obstacle collision event
`{ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet p (w ω.2) t}` for measurable state `X` and noise `w`. -/
theorem measurableSet_obstacleSet_prod {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w] {n d : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω_w → Fin d → ℝ} (hw : Measurable w) (t : ℝ) :
    MeasurableSet {ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet p (w ω.2) t} :=
  measurableSet_obstacleSet_pair p (hX.comp measurable_fst) (hw.comp measurable_snd) t

/-- Product-space measurability of the joint `M`-obstacle collision event
`{ω : Ω_x × Ω_w | X ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) t}`. -/
theorem measurableSet_jointObstacleSet_prod {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w] {M n d : ℕ}
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Fin M → Ω_w → Fin d → ℝ} (hw : ∀ i : Fin M, Measurable (w i)) (t : ℝ) :
    MeasurableSet
      {ω : Ω_x × Ω_w | X ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) t} := by
  have heq : {ω : Ω_x × Ω_w | X ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) t} =
      ⋃ i : Fin M, {ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet (p i) (w i ω.2) t} := by
    ext ω
    simp [mem_jointObstacleSet_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_obstacleSet_prod (p i) hX (hw i) t

private lemma product_collision_prob_le_of_pointwise {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x]
    (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {n : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    (O : Ω_w → Set (EuclideanSpace ℝ (Fin n)))
    (hO : MeasurableSet {ω : Ω_x × Ω_w | X ω.1 ∈ O ω.2})
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube δ : ℝ} (hδ : 0 ≤ δ)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S})
    (hPoint : ∀ x ∈ S, P_w.real {ω_w | x ∈ O ω_w} ≤ δ) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w | X ω.1 ∈ O ω.2} ≤ δ + Δ_tube := by
  let C : Set (Ω_x × Ω_w) := {ω | X ω.1 ∈ O ω.2}
  let E : Set (Ω_x × Ω_w) := {ω | X ω.1 ∈ S}
  let A_x : Set Ω_x := {ω_x | X ω_x ∈ S}
  have hAx : MeasurableSet A_x := hS.preimage hX
  have hE : MeasurableSet E := hAx.preimage measurable_fst
  have hE_eq : E = A_x ×ˢ (Set.univ : Set Ω_w) := by
    ext ω
    simp [E, A_x]
  have hE_real : (P_x.prod P_w).real E = P_x.real A_x := by
    rw [hE_eq, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
  have hTube' : 1 - Δ_tube ≤ (P_x.prod P_w).real E := by
    rwa [hE_real]
  have hSlice : ∀ ω_x : Ω_x,
      P_w (Prod.mk ω_x ⁻¹' (C ∩ E)) ≤ A_x.indicator (fun _ ↦ ENNReal.ofReal δ) ω_x := by
    intro ω_x
    by_cases hx : ω_x ∈ A_x
    · have hxS : X ω_x ∈ S := hx
      simp only [Set.indicator_of_mem hx]
      have hpre : Prod.mk ω_x ⁻¹' (C ∩ E) = {ω_w | X ω_x ∈ O ω_w} := by
        ext ω_w
        simp [C, E, hxS]
      rw [hpre, ← ofReal_measureReal (measure_ne_top P_w _)]
      exact ENNReal.ofReal_le_ofReal (hPoint (X ω_x) hxS)
    · have hxS : X ω_x ∉ S := hx
      simp only [Set.indicator_of_notMem hx]
      have hpre : Prod.mk ω_x ⁻¹' (C ∩ E) = ∅ := by
        ext ω_w
        simp [C, E, hxS]
      simp [hpre]
  have hLInt : (P_x.prod P_w) (C ∩ E) ≤ ENNReal.ofReal δ * P_x A_x := by
    rw [Measure.prod_apply (hO.inter hE)]
    refine (lintegral_mono hSlice).trans ?_
    rw [lintegral_indicator hAx, setLIntegral_const]
  have hCond : (P_x.prod P_w).real (C ∩ E) ≤ δ * (P_x.prod P_w).real E := by
    rw [hE_real, Measure.real, Measure.real]
    have hTop : ENNReal.ofReal δ * P_x A_x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P_x A_x)
    calc
      ((P_x.prod P_w) (C ∩ E)).toReal
          ≤ (ENNReal.ofReal δ * P_x A_x).toReal := ENNReal.toReal_mono hTop hLInt
      _ = (ENNReal.ofReal δ).toReal * (P_x A_x).toReal := ENNReal.toReal_mul
      _ = δ * (P_x A_x).toReal := by rw [ENNReal.toReal_ofReal hδ]
  exact singleCycle_collision_prob_le (P_x.prod P_w) hE hO hTube' hδ hCond

/-- **Single-cycle Fubini product-measure collision bound**: given independent state space
`(Ω_x, P_x)` and obstacle-noise space `(Ω_w, P_w)`, measurable random state `X`, measurable
obstacle noise `w`, polynomial `p`, measurable safe set `S`, `0 ≤ Δ_o`, and time `t`, if
`1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S}` and `S ⊆ riskContour P_w w p Δ_o t`, then under the
product probability measure `P_x.prod P_w`,
`(P_x.prod P_w).real {ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet p (w ω.2) t} ≤ Δ_o + Δ_tube`. -/
theorem singleCycle_product_collision_prob_le {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {n d : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω_w → Fin d → ℝ} (hw : Measurable w) (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S}) (hSafe : S ⊆ riskContour P_w w p Δ_o t) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet p (w ω.2) t} ≤
      Δ_o + Δ_tube := by
  refine product_collision_prob_le_of_pointwise P_x P_w hX
    (fun ω_w ↦ obstacleSet p (w ω_w) t)
    (measurableSet_obstacleSet_prod p hX hw t) hS hΔo hTube fun x hx ↦ ?_
  exact (mem_riskContour_iff P_w w p Δ_o t x).mp (hSafe hx)

/-- **Single-cycle inner-risk-contour product collision bound**: combines
`singleCycle_product_collision_prob_le` with Cantelli inner-risk-contour soundness
(`innerRiskContour_subset_riskContour`) when `S ⊆ innerRiskContour P_w w p Δ_o t`. -/
theorem singleCycle_product_collision_prob_le_of_innerRiskContour {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {n d : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω_w → Fin d → ℝ} (hw : Measurable w) (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hp : ∀ x : EuclideanSpace ℝ (Fin n), MemLp (fun ω_w ↦ evalObstaclePoly p x (w ω_w) t) 2 P_w)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S})
    (hSafe : S ⊆ innerRiskContour P_w w p Δ_o t) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet p (w ω.2) t} ≤
      Δ_o + Δ_tube :=
  singleCycle_product_collision_prob_le P_x P_w hX hw p hS hΔo t hTube
    (hSafe.trans (innerRiskContour_subset_riskContour hp))

/-- **Single-cycle moment-polynomial product collision bound**: under finite noise moments up to
order `2 * p.totalDegree`, inclusion `S ⊆ innerRiskContour P_w w p Δ_o t` implies the product-space
collision probability bound `Δ_o + Δ_tube`. -/
theorem singleCycle_product_collision_prob_le_of_moments {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {n d : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω_w → Fin d → ℝ} (hw : Measurable w) (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w ω_w j ^ β j) P_w)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S})
    (hSafe : S ⊆ innerRiskContour P_w w p Δ_o t) :
    (P_x.prod P_w).real {ω : Ω_x × Ω_w | X ω.1 ∈ obstacleSet p (w ω.2) t} ≤
      Δ_o + Δ_tube :=
  singleCycle_product_collision_prob_le P_x P_w hX hw p hS hΔo t hTube
    (hSafe.trans (innerRiskContour_subset_riskContour_of_moments hmom))

/-- **Single-cycle multi-obstacle product collision bound**: for `M` uncertain obstacles
`p 0, ..., p (M - 1)` with per-obstacle risk threshold `Δ_o` (`0 ≤ Δ_o`), if `S` lies in
`jointRiskContour P_w w p Δ_o t` and `1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S}`, then the joint
product-measure collision probability is at most `(M : ℝ) * Δ_o + Δ_tube`. -/
theorem singleCycle_multiObstacle_product_collision_prob_le {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n d : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Fin M → Ω_w → Fin d → ℝ} (hw : ∀ i : Fin M, Measurable (w i))
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S})
    (hSafe : S ⊆ jointRiskContour P_w w p Δ_o t) :
    (P_x.prod P_w).real
        {ω : Ω_x × Ω_w | X ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) t} ≤
      (M : ℝ) * Δ_o + Δ_tube := by
  refine product_collision_prob_le_of_pointwise P_x P_w hX
    (fun ω_w ↦ jointObstacleSet p (fun i ↦ w i ω_w) t)
    (measurableSet_jointObstacleSet_prod p hX hw t) hS
    (mul_nonneg (Nat.cast_nonneg M) hΔo) hTube fun x hx ↦ ?_
  simp_rw [mem_jointObstacleSet_iff]
  exact jointCollision_measureReal_le (hSafe hx)

/-- **Single-cycle multi-obstacle product collision bound under risk budget `Δ_o / M`**: when `S`
lies in `jointRiskContour P_w w p (Δ_o / M) t` with `0 ≤ Δ_o`, the joint product-measure
collision probability across all `M` obstacles is at most `Δ_o + Δ_tube`. -/
theorem singleCycle_multiObstacle_product_collision_prob_le_of_div {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n d : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Fin M → Ω_w → Fin d → ℝ} (hw : ∀ i : Fin M, Measurable (w i))
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S})
    (hSafe : S ⊆ jointRiskContour P_w w p (Δ_o / M) t) :
    (P_x.prod P_w).real
        {ω : Ω_x × Ω_w | X ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) t} ≤
      Δ_o + Δ_tube := by
  refine product_collision_prob_le_of_pointwise P_x P_w hX
    (fun ω_w ↦ jointObstacleSet p (fun i ↦ w i ω_w) t)
    (measurableSet_jointObstacleSet_prod p hX hw t) hS hΔo hTube fun x hx ↦ ?_
  simp_rw [mem_jointObstacleSet_iff]
  exact jointCollision_measureReal_le_of_div hΔo
    ((mem_jointRiskContour_iff P_w w p (Δ_o / M) t x).mp (hSafe hx))

/-- **Single-cycle multi-obstacle inner-risk-contour product collision bound**: combines
`singleCycle_multiObstacle_product_collision_prob_le` with
`jointInnerRiskContour_subset_jointRiskContour`. -/
theorem singleCycle_multiObstacle_product_collision_prob_le_of_jointInnerRiskContour
    {Ω_x Ω_w : Type*} [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {M n d : ℕ} {X : Ω_x → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Fin M → Ω_w → Fin d → ℝ} (hw : ∀ i : Fin M, Measurable (w i))
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hp : ∀ (i : Fin M) (x : EuclideanSpace ℝ (Fin n)),
      MemLp (fun ω_w ↦ evalObstaclePoly (p i) x (w i ω_w) t) 2 P_w)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | X ω_x ∈ S})
    (hSafe : S ⊆ jointInnerRiskContour P_w w p Δ_o t) :
    (P_x.prod P_w).real
        {ω : Ω_x × Ω_w | X ω.1 ∈ jointObstacleSet p (fun i ↦ w i ω.2) t} ≤
      (M : ℝ) * Δ_o + Δ_tube :=
  singleCycle_multiObstacle_product_collision_prob_le P_x P_w hX hw p hS hΔo t hTube
    (hSafe.trans (jointInnerRiskContour_subset_jointRiskContour hp))

/-- Measurability of the closed-loop rolled-out state `ω ↦ stochasticRollout f (x₀ ω) mp (w ω) k`
at every step `k : Fin (T + 1)` when the transition map `f`, initial state `x₀`, feedback laws
`mp t`, and stage noises `w · t` are measurable. -/
theorem measurable_stochasticRollout {Ω Ω_sys : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_sys] {n m T : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_sys → EuclideanSpace ℝ (Fin n))
    (hf : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × Ω_sys ↦ f z.1 z.2.1 z.2.2))
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} (hx₀ : Measurable x₀)
    {mp : MotionPrimitive n m T} (hmp : ∀ t : Fin T, Measurable (mp t))
    {w : Ω → Fin T → Ω_sys} (hw : ∀ t : Fin T, Measurable (fun ω ↦ w ω t)) (k : Fin (T + 1)) :
    Measurable (fun ω ↦ stochasticRollout f (x₀ ω) mp (w ω) k) := by
  have hAux : ∀ (j : ℕ) (hj : j < T + 1),
      Measurable (fun ω ↦ stochasticRollout f (x₀ ω) mp (w ω) ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (⟨0, hj⟩ : Fin (T + 1)) = 0 := rfl
      simp_rw [h0, stochasticRollout_zero]
      exact hx₀
    | succ j ih =>
      intro hj
      have hjT : j < T := Nat.succ_lt_succ_iff.mp hj
      let jFin : Fin T := ⟨j, hjT⟩
      have hSucc : (⟨j + 1, hj⟩ : Fin (T + 1)) = jFin.succ := rfl
      have hCast : (⟨j, Nat.lt_succ_of_lt hjT⟩ : Fin (T + 1)) = jFin.castSucc := rfl
      simp_rw [hSucc, stochasticRollout_succ, ← hCast]
      have ihj := ih (Nat.lt_succ_of_lt hjT)
      exact hf.comp (ihj.prodMk (((hmp jFin).comp ihj).prodMk (hw jFin)))
  exact hAux k.1 k.2

/-- **Single-cycle rolled-out trajectory product collision bound**: if a closed-loop motion
primitive `mp` keeps step `k` of `stochasticRollout f (x₀ ω_x) mp (wSys ω_x) k` inside a
measurable safe set `S` with probability at least `1 - Δ_tube` under `P_x`, and
`S ⊆ innerRiskContour P_w wObs p Δ_o t`, then the joint product collision probability at step `k`
is at most `Δ_o + Δ_tube`. -/
theorem singleCycle_rollout_product_collision_prob_le {Ω_x Ω_w Ω_sys : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w] [MeasurableSpace Ω_sys]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {n m d T : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_sys → EuclideanSpace ℝ (Fin n))
    (hf : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × Ω_sys ↦ f z.1 z.2.1 z.2.2))
    {x₀ : Ω_x → EuclideanSpace ℝ (Fin n)} (hx₀ : Measurable x₀)
    {mp : MotionPrimitive n m T} (hmp : ∀ s : Fin T, Measurable (mp s))
    {wSys : Ω_x → Fin T → Ω_sys} (hwSys : ∀ s : Fin T, Measurable (fun ω_x ↦ wSys ω_x s))
    (k : Fin (T + 1)) {wObs : Ω_w → Fin d → ℝ} (hwObs : Measurable wObs)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hp : ∀ x : EuclideanSpace ℝ (Fin n),
      MemLp (fun ω_w ↦ evalObstaclePoly p x (wObs ω_w) t) 2 P_w)
    (hTube : 1 - Δ_tube ≤ P_x.real {ω_x | stochasticRollout f (x₀ ω_x) mp (wSys ω_x) k ∈ S})
    (hSafe : S ⊆ innerRiskContour P_w wObs p Δ_o t) :
    (P_x.prod P_w).real
        {ω : Ω_x × Ω_w |
          stochasticRollout f (x₀ ω.1) mp (wSys ω.1) k ∈ obstacleSet p (wObs ω.2) t} ≤
      Δ_o + Δ_tube :=
  singleCycle_product_collision_prob_le_of_innerRiskContour P_x P_w
    (measurable_stochasticRollout f hf hx₀ hmp hwSys k) hwObs p hS hΔo t hp hTube hSafe

private lemma indep_joint_collision_and_safe_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω → Fin d → ℝ} (hw : Measurable w) (hInd : X ⟂ᵢ[P] w)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ) (hSafe : S ⊆ riskContour P w p Δ_o t) :
    P.real ({ω | X ω ∈ obstacleSet p (w ω) t} ∩ {ω | X ω ∈ S}) ≤ Δ_o := by
  have hMapEq : P.map (fun ω ↦ (X ω, w ω)) = (P.map X).prod (P.map w) :=
    hInd.map_prod_eq_prod_map_map hX.aemeasurable hw.aemeasurable
  let O_p : Set (EuclideanSpace ℝ (Fin n) × (Fin d → ℝ)) := {z | z.1 ∈ obstacleSet p z.2 t}
  let E_p : Set (EuclideanSpace ℝ (Fin n) × (Fin d → ℝ)) := {z | z.1 ∈ S}
  have hOp : MeasurableSet O_p :=
    measurableSet_obstacleSet_pair p measurable_fst measurable_snd t
  have hEp : MeasurableSet E_p := hS.preimage measurable_fst
  have hPre :
      ({ω | X ω ∈ obstacleSet p (w ω) t} ∩ {ω | X ω ∈ S}) =
        (fun ω ↦ (X ω, w ω)) ⁻¹' (O_p ∩ E_p) := by
    ext ω
    simp [O_p, E_p]
  have hMapApply :
      (P.map (fun ω ↦ (X ω, w ω))).real (O_p ∩ E_p) =
        P.real ((fun ω ↦ (X ω, w ω)) ⁻¹' (O_p ∩ E_p)) :=
    map_measureReal_apply (hX.prodMk hw) (hOp.inter hEp)
  have hSlice : ∀ x : EuclideanSpace ℝ (Fin n),
      (P.map w) (Prod.mk x ⁻¹' (O_p ∩ E_p)) ≤ S.indicator (fun _ ↦ ENNReal.ofReal Δ_o) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' (O_p ∩ E_p) = {w₀ : Fin d → ℝ | x ∈ obstacleSet p w₀ t} := by
        ext w₀
        simp [O_p, E_p, hx]
      have hObsW : MeasurableSet {w₀ : Fin d → ℝ | x ∈ obstacleSet p w₀ t} := by
        simp_rw [mem_obstacleSet_iff]
        exact measurableSet_le
          (measurable_evalObstaclePoly_noise p measurable_id x t) measurable_const
      have hMapW :
          (P.map w).real {w₀ : Fin d → ℝ | x ∈ obstacleSet p w₀ t} =
            P.real {ω | x ∈ obstacleSet p (w ω) t} :=
        map_measureReal_apply hw hObsW
      rw [hpre, ← ofReal_measureReal (measure_ne_top (P.map w) _), hMapW]
      exact ENNReal.ofReal_le_ofReal ((mem_riskContour_iff P w p Δ_o t x).mp (hSafe hx))
    · simp only [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' (O_p ∩ E_p) = ∅ := by
        ext w₀
        simp [O_p, E_p, hx]
      simp [hpre]
  have hLInt : ((P.map X).prod (P.map w)) (O_p ∩ E_p) ≤ ENNReal.ofReal Δ_o * (P.map X) S := by
    rw [Measure.prod_apply (hOp.inter hEp)]
    refine (lintegral_mono hSlice).trans ?_
    rw [lintegral_indicator hS, setLIntegral_const]
  rw [hPre, ← hMapApply, hMapEq, Measure.real]
  have hTop : ENNReal.ofReal Δ_o * (P.map X) S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P.map X) S)
  calc
    (((P.map X).prod (P.map w)) (O_p ∩ E_p)).toReal
        ≤ (ENNReal.ofReal Δ_o * (P.map X) S).toReal := ENNReal.toReal_mono hTop hLInt
    _ = (ENNReal.ofReal Δ_o).toReal * ((P.map X) S).toReal := ENNReal.toReal_mul
    _ = Δ_o * (P.map X).real S := by rw [ENNReal.toReal_ofReal hΔo, Measure.real]
    _ ≤ Δ_o * 1 := mul_le_mul_of_nonneg_left (measureReal_le_one_of_prob (P.map X) S) hΔo
    _ = Δ_o := mul_one Δ_o

/-- **Single-space independent state-and-noise collision bound**: on a single probability space
`(Ω, P)`, if `X : Ω → EuclideanSpace ℝ (Fin n)` and `w : Ω → Fin d → ℝ` are independent
(`X ⟂ᵢ[P] w`), `1 - Δ_tube ≤ P.real {ω | X ω ∈ S}`, and `S ⊆ riskContour P w p Δ_o t`, then
`P.real {ω | X ω ∈ obstacleSet p (w ω) t} ≤ Δ_o + Δ_tube`. -/
theorem singleCycle_indep_collision_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Measurable X)
    {w : Ω → Fin d → ℝ} (hw : Measurable w) (hInd : X ⟂ᵢ[P] w)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (t : ℝ)
    (hTube : 1 - Δ_tube ≤ P.real {ω | X ω ∈ S}) (hSafe : S ⊆ riskContour P w p Δ_o t) :
    P.real {ω | X ω ∈ obstacleSet p (w ω) t} ≤ Δ_o + Δ_tube := by
  have hE : MeasurableSet {ω | X ω ∈ S} := hS.preimage hX
  have hC : MeasurableSet {ω | X ω ∈ obstacleSet p (w ω) t} :=
    measurableSet_obstacleSet_pair p hX hw t
  exact singleCycle_collision_prob_le_of_joint P hE hC hTube
    (indep_joint_collision_and_safe_le P hX hw hInd p hS hΔo t hSafe)

end SingleCycleBounds

/-! ### 2. Multi-Cycle (`N` Planning Cycles) Trajectory Containment -/

section MultiCycleContainment

/-- **Multi-cycle trajectory containment lower bound (conditional chain rule)**: for `N` planning
cycles with tube events `E : ℕ → Set Ω` and `Δ_tube ≤ 1`, if at every step `k < N` the conditional
tube-staying probability satisfies
`(1 - Δ_tube) * P.real (⋂ j ∈ Finset.range k, E j) ≤ P.real (E k ∩ ⋂ j ∈ Finset.range k, E j)`,
then `(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)`. -/
theorem multiCycle_tube_containment_ge_of_cond {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E : ℕ → Set Ω)
    {Δ_tube : ℝ} (hΔ : Δ_tube ≤ 1)
    (hCond : ∀ k < N,
      (1 - Δ_tube) * P.real (⋂ j ∈ Finset.range k, E j) ≤
        P.real (E k ∩ ⋂ j ∈ Finset.range k, E j)) :
    (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j) := by
  induction N with
  | zero => simp [probReal_univ]
  | succ N ih =>
    have ih' := ih (fun k hk ↦ hCond k (Nat.lt_succ_of_lt hk))
    have hInter : (⋂ j ∈ Finset.range (N + 1), E j) = E N ∩ ⋂ j ∈ Finset.range N, E j := by
      simp only [Finset.range_add_one, Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    rw [hInter, pow_succ']
    exact (mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hΔ)).trans (hCond N (Nat.lt_succ_self N))

/-- **Multi-cycle trajectory containment lower bound (independent cycles)**: when the cycle tube
events `E : ℕ → Set Ω` are mutually independent (`ProbabilityTheory.iIndepSet E P`), `Δ_tube ≤ 1`,
and each cycle `k < N` satisfies `1 - Δ_tube ≤ P.real (E k)`, the joint `N`-cycle tube
containment probability satisfies `(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)`. -/
theorem multiCycle_tube_containment_ge_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E : ℕ → Set Ω)
    (hInd : ProbabilityTheory.iIndepSet E P) {Δ_tube : ℝ} (hΔ : Δ_tube ≤ 1)
    (hE : ∀ k < N, 1 - Δ_tube ≤ P.real (E k)) :
    (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j) := by
  refine multiCycle_tube_containment_ge_of_cond P N E hΔ fun k hk ↦ ?_
  have hNotMem : k ∉ Finset.range k := Finset.notMem_range_self
  have hInter : E k ∩ ⋂ j ∈ Finset.range k, E j = ⋂ j ∈ insert k (Finset.range k), E j := by
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
  have hProd : P (⋂ j ∈ insert k (Finset.range k), E j) =
      P (E k) * P (⋂ j ∈ Finset.range k, E j) := by
    rw [hInd.meas_biInter (insert k (Finset.range k)), Finset.prod_insert hNotMem,
      hInd.meas_biInter (Finset.range k)]
  rw [hInter]
  simp_rw [Measure.real]
  rw [hProd, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_right (hE k hk) measureReal_nonneg

/-- First-order Bernoulli complement bound: for `0 ≤ Δ_tube ≤ 1` and any `N : ℕ`,
`1 - (1 - Δ_tube) ^ N ≤ (N : ℝ) * Δ_tube`. -/
theorem one_sub_pow_le_mul (N : ℕ) {Δ_tube : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1) :
    1 - (1 - Δ_tube) ^ N ≤ (N : ℝ) * Δ_tube := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpow_le : (1 - Δ_tube) ^ N ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hΔ1) (sub_le_self 1 hΔ0)
    have hmul : Δ_tube * (1 - Δ_tube) ^ N ≤ Δ_tube := mul_le_of_le_one_right hΔ0 hpow_le
    have hEq : 1 - (1 - Δ_tube) ^ (N + 1) =
        (1 - (1 - Δ_tube) ^ N) + Δ_tube * (1 - Δ_tube) ^ N := by ring
    rw [hEq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih hmul

/-- **Multi-cycle tube escape probability bound**: for `N` measurable cycle tube events `E` and
`0 ≤ Δ_tube ≤ 1` satisfying `(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)`, the
probability of leaving the tube in at least one cycle satisfies
`P.real (⋂ j ∈ Finset.range N, E j)ᶜ ≤ 1 - (1 - Δ_tube) ^ N ≤ (N : ℝ) * Δ_tube`. -/
theorem multiCycle_tube_escape_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E : ℕ → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) {Δ_tube : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)) :
    P.real (⋂ j ∈ Finset.range N, E j)ᶜ ≤ 1 - (1 - Δ_tube) ^ N ∧
      1 - (1 - Δ_tube) ^ N ≤ (N : ℝ) * Δ_tube := by
  have hAN : MeasurableSet (⋂ j ∈ Finset.range N, E j) :=
    Finset.measurableSet_biInter (Finset.range N) fun j hj ↦ hE j (Finset.mem_range.mp hj)
  have hCompl : P.real (⋂ j ∈ Finset.range N, E j) + P.real (⋂ j ∈ Finset.range N, E j)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hAN, probReal_univ]
  exact ⟨by linarith, one_sub_pow_le_mul N hΔ0 hΔ1⟩

end MultiCycleContainment

/-! ### 3. Multi-Cycle (`N` Planning Cycles) Collision Risk Bounds -/

section MultiCycleCollisionBounds

/-- **Multi-cycle collision probability bound**: for `N` planning cycles with measurable tube
events `E : ℕ → Set Ω` and measurable collision events `C : ℕ → Set Ω`, if `0 ≤ Δ_tube ≤ 1`,
`(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)`, and `∀ k < N, P.real (C k ∩ E k) ≤ Δ_o`,
then the overall `N`-cycle collision probability satisfies both
`P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N)` and
`P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_collision_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E C : ℕ → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, MeasurableSet (C k))
    {Δ_tube Δ_o : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hColl : ∀ k < N, P.real (C k ∩ E k) ≤ Δ_o) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube := by
  let A_N : Set Ω := ⋂ j ∈ Finset.range N, E j
  let B_N : Set Ω := ⋃ k ∈ Finset.range N, C k
  have hAN : MeasurableSet A_N :=
    Finset.measurableSet_biInter (Finset.range N) fun j hj ↦ hE j (Finset.mem_range.mp hj)
  have hBN : MeasurableSet B_N :=
    Finset.measurableSet_biUnion (Finset.range N) fun k hk ↦ hC k (Finset.mem_range.mp hk)
  have hDecomp := measureReal_le_inter_add_compl P hAN hBN
  have hInterEq : B_N ∩ A_N = ⋃ k ∈ Finset.range N, C k ∩ A_N := by
    ext ω
    simp only [B_N, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, exists_and_right]
  have hUnion : P.real (B_N ∩ A_N) ≤ (N : ℝ) * Δ_o := by
    rw [hInterEq]
    refine (measureReal_biUnion_finset_le (Finset.range N) (fun k ↦ C k ∩ A_N)).trans ?_
    calc
      ∑ k ∈ Finset.range N, P.real (C k ∩ A_N)
          ≤ ∑ k ∈ Finset.range N, P.real (C k ∩ E k) := by
            refine Finset.sum_le_sum fun k hk ↦ measureReal_mono ?_ (measure_ne_top P _)
            exact Set.inter_subset_inter_right (C k) (Set.biInter_subset_of_mem hk)
      _ ≤ ∑ _k ∈ Finset.range N, Δ_o :=
            Finset.sum_le_sum fun k hk ↦ hColl k (Finset.mem_range.mp hk)
      _ = (N : ℝ) * Δ_o := by simp
  obtain ⟨hEsc1, hEsc2⟩ := multiCycle_tube_escape_prob_le P N E hE hΔ0 hΔ1 hCont
  have h1 : P.real B_N ≤ (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) := by linarith
  exact ⟨h1, h1.trans (add_le_add le_rfl hEsc2)⟩

/-- Conditional-probability variant of `multiCycle_collision_prob_le`: when `0 ≤ Δ_o` and
`P.real (C k ∩ E k) ≤ Δ_o * P.real (E k)` for each cycle `k < N`, the `N`-cycle collision
probability is bounded by `(N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N)` and
`(N : ℝ) * Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_collision_prob_le_of_cond {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E C : ℕ → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, MeasurableSet (C k))
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hCond : ∀ k < N, P.real (C k ∩ E k) ≤ Δ_o * P.real (E k)) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube := by
  refine multiCycle_collision_prob_le P N E C hE hC hΔ0 hΔ1 hCont fun k hk ↦ ?_
  exact (hCond k hk).trans (mul_le_of_le_one_right hΔo (measureReal_le_one_of_prob P (E k)))

/-- Independent-tube specialization of `multiCycle_collision_prob_le`: when the cycle tube events
`E : ℕ → Set Ω` are mutually independent with `1 - Δ_tube ≤ P.real (E k)` for each `k < N`, the
`N`-cycle collision probability is bounded by `(N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N)` and
`(N : ℝ) * Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_collision_prob_le_of_indep_tubes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E C : ℕ → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, MeasurableSet (C k))
    (hInd : ProbabilityTheory.iIndepSet E P)
    {Δ_tube Δ_o : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hTube : ∀ k < N, 1 - Δ_tube ≤ P.real (E k))
    (hColl : ∀ k < N, P.real (C k ∩ E k) ≤ Δ_o) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      P.real (⋃ k ∈ Finset.range N, C k) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube :=
  multiCycle_collision_prob_le P N E C hE hC hΔ0 hΔ1
    (multiCycle_tube_containment_ge_of_indep P N E hInd hΔ1 hTube) hColl

/-- **Multi-cycle multi-obstacle collision probability bound**: for `N` planning cycles and `M`
obstacles per cycle (`C : ℕ → Fin M → Set Ω`), if
`∀ k < N, ∀ i : Fin M, P.real (C k i ∩ E k) ≤ Δ_o`, then
`P.real (⋃ k ∈ Finset.range N, ⋃ i : Fin M, C k i) ≤
  (N : ℝ) * (M : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤
  (N : ℝ) * (M : ℝ) * Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_multiObstacle_collision_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N M : ℕ)
    (E : ℕ → Set Ω) (C : ℕ → Fin M → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, ∀ i : Fin M, MeasurableSet (C k i))
    {Δ_tube Δ_o : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hColl : ∀ k < N, ∀ i : Fin M, P.real (C k i ∩ E k) ≤ Δ_o) :
    P.real (⋃ k ∈ Finset.range N, ⋃ i : Fin M, C k i) ≤
        (N : ℝ) * (M : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      (N : ℝ) * (M : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤
        (N : ℝ) * (M : ℝ) * Δ_o + (N : ℝ) * Δ_tube := by
  let C' : ℕ → Set Ω := fun k ↦ ⋃ i : Fin M, C k i
  have hC' : ∀ k < N, MeasurableSet (C' k) := fun k hk ↦ MeasurableSet.iUnion (hC k hk)
  have hColl' : ∀ k < N, P.real (C' k ∩ E k) ≤ (M : ℝ) * Δ_o := by
    intro k hk
    have hEq : C' k ∩ E k = ⋃ i : Fin M, C k i ∩ E k := by
      ext ω
      simp [C']
    rw [hEq]
    refine (measureReal_iUnion_fintype_le fun i ↦ C k i ∩ E k).trans ?_
    calc
      ∑ i : Fin M, P.real (C k i ∩ E k)
          ≤ ∑ _i : Fin M, Δ_o := Finset.sum_le_sum fun i _ ↦ hColl k hk i
      _ = (M : ℝ) * Δ_o := by simp
  obtain ⟨h1, _⟩ := multiCycle_collision_prob_le P N E C' hE hC' hΔ0 hΔ1 hCont hColl'
  have hMul : (N : ℝ) * ((M : ℝ) * Δ_o) = (N : ℝ) * (M : ℝ) * Δ_o := by ring
  rw [hMul] at h1
  exact ⟨h1, add_le_add le_rfl (one_sub_pow_le_mul N hΔ0 hΔ1)⟩

/-- Multi-cycle multi-obstacle collision bound under per-obstacle risk budget `Δ_o / M` (`0 ≤ Δ_o`):
when `∀ k < N, ∀ i : Fin M, P.real (C k i ∩ E k) ≤ Δ_o / M`, the joint collision probability over
all `N` cycles and `M` obstacles is at most
`(N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_multiObstacle_collision_prob_le_of_div {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N M : ℕ)
    (E : ℕ → Set Ω) (C : ℕ → Fin M → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, ∀ i : Fin M, MeasurableSet (C k i))
    {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hColl : ∀ k < N, ∀ i : Fin M, P.real (C k i ∩ E k) ≤ Δ_o / M) :
    P.real (⋃ k ∈ Finset.range N, ⋃ i : Fin M, C k i) ≤
        (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤
        (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube := by
  obtain ⟨h1, _⟩ := multiCycle_multiObstacle_collision_prob_le P N M E C hE hC hΔ0 hΔ1 hCont hColl
  have hM : (M : ℝ) * (Δ_o / M) ≤ Δ_o := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simpa using hΔo
    · rw [mul_div_cancel₀ Δ_o (Nat.cast_ne_zero.mpr hMpos.ne')]
  have hNM : (N : ℝ) * (M : ℝ) * (Δ_o / M) ≤ (N : ℝ) * Δ_o := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg N)
  exact ⟨h1.trans (add_le_add hNM le_rfl), add_le_add le_rfl (one_sub_pow_le_mul N hΔ0 hΔ1)⟩

/-- **Independent-cycle product collision bound**: when `0 ≤ Δ_o + Δ_tube ≤ 1` and the joint
safe-and-in-tube containment satisfies
`(1 - (Δ_o + Δ_tube)) ^ N ≤ P.real (⋂ k ∈ Finset.range N, (C k)ᶜ ∩ E k)`, the `N`-cycle
collision probability satisfies
`P.real (⋃ k ∈ Finset.range N, C k) ≤ 1 - (1 - (Δ_o + Δ_tube)) ^ N ≤ (N : ℝ) * (Δ_o + Δ_tube)`. -/
theorem multiCycle_collision_prob_le_of_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E C : ℕ → Set Ω)
    (hC : ∀ k < N, MeasurableSet (C k))
    {Δ_tube Δ_o : ℝ} (hSum0 : 0 ≤ Δ_o + Δ_tube) (hSum1 : Δ_o + Δ_tube ≤ 1)
    (hSafe : (1 - (Δ_o + Δ_tube)) ^ N ≤ P.real (⋂ k ∈ Finset.range N, (C k)ᶜ ∩ E k)) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ 1 - (1 - (Δ_o + Δ_tube)) ^ N ∧
      1 - (1 - (Δ_o + Δ_tube)) ^ N ≤ (N : ℝ) * (Δ_o + Δ_tube) := by
  let B_N : Set Ω := ⋃ k ∈ Finset.range N, C k
  let S_N : Set Ω := ⋂ k ∈ Finset.range N, (C k)ᶜ ∩ E k
  have hBN : MeasurableSet B_N :=
    Finset.measurableSet_biUnion (Finset.range N) fun k hk ↦ hC k (Finset.mem_range.mp hk)
  have hSub : S_N ⊆ B_Nᶜ := by
    intro ω hω hmem
    simp only [B_N, Set.mem_iUnion, Finset.mem_range] at hmem
    rcases hmem with ⟨k, hk, hkC⟩
    simp only [S_N, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff] at hω
    exact (hω k hk).1 hkC
  have hMono : P.real S_N ≤ P.real B_Nᶜ := measureReal_mono hSub (measure_ne_top P B_Nᶜ)
  have hCompl : P.real B_N + P.real B_Nᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hBN, probReal_univ]
  exact ⟨by linarith, one_sub_pow_le_mul N hSum0 hSum1⟩

/-- Mutual-independence specialization of `multiCycle_collision_prob_le_of_indep`: when the cycle
safe-and-in-tube events `fun k ↦ (C k)ᶜ ∩ E k` are mutually independent with per-cycle lower
bound `1 - (Δ_o + Δ_tube) ≤ P.real ((C k)ᶜ ∩ E k)`, we obtain
`P.real (⋃ k ∈ Finset.range N, C k) ≤ 1 - (1 - (Δ_o + Δ_tube)) ^ N ≤ (N : ℝ) * (Δ_o + Δ_tube)`. -/
theorem multiCycle_collision_prob_le_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E C : ℕ → Set Ω)
    (hC : ∀ k < N, MeasurableSet (C k))
    (hInd : ProbabilityTheory.iIndepSet (fun k ↦ (C k)ᶜ ∩ E k) P)
    {Δ_tube Δ_o : ℝ} (hSum0 : 0 ≤ Δ_o + Δ_tube) (hSum1 : Δ_o + Δ_tube ≤ 1)
    (hStep : ∀ k < N, 1 - (Δ_o + Δ_tube) ≤ P.real ((C k)ᶜ ∩ E k)) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ 1 - (1 - (Δ_o + Δ_tube)) ^ N ∧
      1 - (1 - (Δ_o + Δ_tube)) ^ N ≤ (N : ℝ) * (Δ_o + Δ_tube) :=
  multiCycle_collision_prob_le_of_indep P N E C hC hSum0 hSum1
    (multiCycle_tube_containment_ge_of_indep P N (fun k ↦ (C k)ᶜ ∩ E k) hInd hSum1 hStep)

/-- **Conditional-union multi-cycle collision bound**: under the stronger joint union hypothesis
`P.real ((⋃ k ∈ Finset.range N, C k) ∩ ⋂ j ∈ Finset.range N, E j) ≤ Δ_o` together with
`(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j)`, one recovers the unscaled-`Δ_o` bound
`P.real (⋃ k ∈ Finset.range N, C k) ≤ Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_collision_prob_le_of_union_cond {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (E C : ℕ → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, MeasurableSet (C k))
    {Δ_tube Δ_o : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hUnionCond : P.real ((⋃ k ∈ Finset.range N, C k) ∩ ⋂ j ∈ Finset.range N, E j) ≤ Δ_o) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ Δ_o + (N : ℝ) * Δ_tube := by
  let A_N : Set Ω := ⋂ j ∈ Finset.range N, E j
  let B_N : Set Ω := ⋃ k ∈ Finset.range N, C k
  have hAN : MeasurableSet A_N :=
    Finset.measurableSet_biInter (Finset.range N) fun j hj ↦ hE j (Finset.mem_range.mp hj)
  have hBN : MeasurableSet B_N :=
    Finset.measurableSet_biUnion (Finset.range N) fun k hk ↦ hC k (Finset.mem_range.mp hk)
  have hDecomp := measureReal_le_inter_add_compl P hAN hBN
  obtain ⟨hEsc1, hEsc2⟩ := multiCycle_tube_escape_prob_le P N E hE hΔ0 hΔ1 hCont
  exact ⟨by linarith, add_le_add le_rfl hEsc2⟩

/-- **Multi-cycle independent state-and-noise trajectory collision bound**: on a probability space
`(Ω, P)`, suppose across `N` planning cycles we have measurable states
`X : ℕ → Ω → EuclideanSpace ℝ (Fin n)`, measurable obstacle noises `w : ℕ → Ω → Fin d → ℝ`
with cycle-wise independence `X k ⟂ᵢ[P] w k`, measurable safe sets
`S : ℕ → Set (EuclideanSpace ℝ (Fin n))` satisfying
`(1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, {ω | X j ω ∈ S j})`, and
`S k ⊆ riskContour P (w k) (p k) Δ_o (t k)` for all `k < N`. Then the `N`-cycle collision
probability is bounded by `(N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N)` and
`(N : ℝ) * Δ_o + (N : ℝ) * Δ_tube`. -/
theorem multiCycle_indep_collision_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N n d : ℕ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hX : ∀ k < N, Measurable (X k))
    (w : ℕ → Ω → Fin d → ℝ) (hw : ∀ k < N, Measurable (w k)) (hInd : ∀ k < N, X k ⟂ᵢ[P] w k)
    (p : ℕ → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hS : ∀ k < N, MeasurableSet (S k))
    (t : ℕ → ℝ) {Δ_tube Δ_o : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, {ω | X j ω ∈ S j}))
    (hSafe : ∀ k < N, S k ⊆ riskContour P (w k) (p k) Δ_o (t k)) :
    P.real (⋃ k ∈ Finset.range N, {ω | X k ω ∈ obstacleSet (p k) (w k ω) (t k)}) ≤
        (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ∧
      P.real (⋃ k ∈ Finset.range N, {ω | X k ω ∈ obstacleSet (p k) (w k ω) (t k)}) ≤
        (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube := by
  let E : ℕ → Set Ω := fun k ↦ {ω | X k ω ∈ S k}
  let C : ℕ → Set Ω := fun k ↦ {ω | X k ω ∈ obstacleSet (p k) (w k ω) (t k)}
  have hE : ∀ j < N, MeasurableSet (E j) := fun j hj ↦ (hS j hj).preimage (hX j hj)
  have hC : ∀ k < N, MeasurableSet (C k) :=
    fun k hk ↦ measurableSet_obstacleSet_pair (p k) (hX k hk) (hw k hk) (t k)
  refine multiCycle_collision_prob_le P N E C hE hC hΔ0 hΔ1 hCont fun k hk ↦ ?_
  exact indep_joint_collision_and_safe_le P (hX k hk) (hw k hk) (hInd k hk)
    (p k) (hS k hk) hΔo (t k) (hSafe k hk)

end MultiCycleCollisionBounds

/-! ### 4. User-Side Risk Allocation and End-to-End Safety Guarantees -/

section RiskAllocation

/-- **Repaired user-side risk allocation bound**: if an upper bound `M` on the number of planning
cycles satisfies `(M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` with `0 ≤ Δ_o` and `0 ≤ Δ_tube ≤ 1`,
then for any actual planning cycle count `N ≤ M`,
`(N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube ≤ Δ`. -/
theorem riskAllocation_bound {N M : ℕ} (hNM : N ≤ M)
    {Δ_o Δ_tube Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ) :
    (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube ∧
      (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube ≤ Δ := by
  have hNM_real : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
  have h1 : (N : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube :=
    add_le_add le_rfl (one_sub_pow_le_mul N hΔ0 hΔ1)
  have h2 : (N : ℝ) * Δ_o + (N : ℝ) * Δ_tube ≤ Δ := by
    have hMo : (N : ℝ) * Δ_o ≤ (M : ℝ) * Δ_o := mul_le_mul_of_nonneg_right hNM_real hΔo
    have hMt : (N : ℝ) * Δ_tube ≤ (M : ℝ) * Δ_tube := mul_le_mul_of_nonneg_right hNM_real hΔ0
    linarith
  exact ⟨h1, h2⟩

/-- **Multi-obstacle repaired user-side risk allocation bound**: for `K` obstacles per cycle and
horizon bound `M ≥ N`, if `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` with `0 ≤ Δ_o` and
`0 ≤ Δ_tube ≤ 1`, then
`(N : ℝ) * (K : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤
  (N : ℝ) * (K : ℝ) * Δ_o + (N : ℝ) * Δ_tube ≤ Δ`. -/
theorem riskAllocation_multiObstacle_bound {N M K : ℕ} (hNM : N ≤ M)
    {Δ_o Δ_tube Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ) :
    (N : ℝ) * (K : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ N) ≤
        (N : ℝ) * (K : ℝ) * Δ_o + (N : ℝ) * Δ_tube ∧
      (N : ℝ) * (K : ℝ) * Δ_o + (N : ℝ) * Δ_tube ≤ Δ := by
  have hKo : 0 ≤ (K : ℝ) * Δ_o := mul_nonneg (Nat.cast_nonneg K) hΔo
  have hAlloc' : (M : ℝ) * ((K : ℝ) * Δ_o) + (M : ℝ) * Δ_tube ≤ Δ := by linarith
  obtain ⟨h1, h2⟩ := riskAllocation_bound hNM hKo hΔ0 hΔ1 hAlloc'
  have hMulN : (N : ℝ) * ((K : ℝ) * Δ_o) = (N : ℝ) * (K : ℝ) * Δ_o := by ring
  rw [hMulN] at h1 h2
  exact ⟨h1, h2⟩

/-- **Algebraic risk allocation chain**: for `N ≤ M` and `0 ≤ Δ_tube ≤ 1`, if
`Δ_o + (M : ℝ) * Δ_tube ≤ Δ`, then
`Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ Δ_o + (N : ℝ) * Δ_tube ≤ Δ_o + (M : ℝ) * Δ_tube ≤ Δ`. -/
theorem riskAllocation_paper_algebra {N M : ℕ} (hNM : N ≤ M)
    {Δ_o Δ_tube Δ : ℝ} (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : Δ_o + (M : ℝ) * Δ_tube ≤ Δ) :
    Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ Δ_o + (N : ℝ) * Δ_tube ∧
      Δ_o + (N : ℝ) * Δ_tube ≤ Δ_o + (M : ℝ) * Δ_tube ∧
      Δ_o + (M : ℝ) * Δ_tube ≤ Δ := by
  have h1 : Δ_o + (1 - (1 - Δ_tube) ^ N) ≤ Δ_o + (N : ℝ) * Δ_tube :=
    add_le_add le_rfl (one_sub_pow_le_mul N hΔ0 hΔ1)
  have h2 : Δ_o + (N : ℝ) * Δ_tube ≤ Δ_o + (M : ℝ) * Δ_tube :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNM) hΔ0)
  exact ⟨h1, h2, hAlloc⟩

/-- **End-to-end `N`-cycle risk-bounded planning guarantee**: under user-side risk budget
`(M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` for horizon bound `M ≥ N`, if tube containment holds over
`N` cycles with probability at least `(1 - Δ_tube) ^ N` and each cycle's collision-in-tube
probability is at most `Δ_o`, then total collision probability over all `N` cycles is at most
`Δ`. -/
theorem multiCycle_collision_prob_le_of_riskAllocation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M : ℕ} (hNM : N ≤ M)
    (E C : ℕ → Set Ω) (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, MeasurableSet (C k))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hColl : ∀ k < N, P.real (C k ∩ E k) ≤ Δ_o) :
    P.real (⋃ k ∈ Finset.range N, C k) ≤ Δ := by
  obtain ⟨_, hCollBound⟩ := multiCycle_collision_prob_le P N E C hE hC hΔ0 hΔ1 hCont hColl
  obtain ⟨_, hAllocBound⟩ := riskAllocation_bound hNM hΔo hΔ0 hΔ1 hAlloc
  exact hCollBound.trans hAllocBound

/-- **End-to-end `N`-cycle multi-obstacle risk-bounded planning guarantee**: for `K` obstacles per
cycle under user-side risk budget `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ` with `N ≤ M`,
total collision probability over all `N` cycles and `K` obstacles is at most `Δ`. -/
theorem multiCycle_multiObstacle_collision_prob_le_of_riskAllocation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M K : ℕ} (hNM : N ≤ M)
    (E : ℕ → Set Ω) (C : ℕ → Fin K → Set Ω)
    (hE : ∀ j < N, MeasurableSet (E j)) (hC : ∀ k < N, ∀ i : Fin K, MeasurableSet (C k i))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hCont : (1 - Δ_tube) ^ N ≤ P.real (⋂ j ∈ Finset.range N, E j))
    (hColl : ∀ k < N, ∀ i : Fin K, P.real (C k i ∩ E k) ≤ Δ_o) :
    P.real (⋃ k ∈ Finset.range N, ⋃ i : Fin K, C k i) ≤ Δ := by
  obtain ⟨h1, h2⟩ := multiCycle_multiObstacle_collision_prob_le P N K E C hE hC hΔ0 hΔ1 hCont hColl
  obtain ⟨_, h3⟩ := riskAllocation_multiObstacle_bound hNM hΔo hΔ0 hΔ1 hAlloc
  exact (h1.trans h2).trans h3

end RiskAllocation

/-! ### 5. Non-Vacuity Witnesses and Source Erratum Counterexample -/

section Witnesses

/-- **Non-vacuity witness for single-cycle product collision bound**: on the product of two
Rademacher probability spaces `(ℝ, rademacherMeasure) × (ℝ, rademacherMeasure)`, with random
state `X ω_x = (1 + ω_x / 5, 0)`, half-plane safe tube `S = {x | 1 ≤ x 0}` (satisfied with
probability `1 / 2 = 1 - 1 / 2`, so `Δ_tube = 1 / 2`), and circular uncertain obstacle
`p(x, y, w, t) = x ^ 2 + y ^ 2 - w ^ 2` with `w ω_w _ = (7 + ω_w) / 20`, we have
`S ⊆ innerRiskContour P_w w p (1 / 10) 0` and product-measure collision probability at most
`1 / 10 + 1 / 2`. -/
theorem nonvacuous_singleCycle_product_collision_bound :
    let P_x := TauCeti.Probability.rademacherMeasure
    let P_w := TauCeti.Probability.rademacherMeasure
    let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun ω_x ↦ WithLp.toLp 2 ![1 + ω_x / 5, 0]
    let w : ℝ → Fin 1 → ℝ := fun ω_w _ ↦ (7 + ω_w) / 20
    let p : MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0}
    S ⊆ innerRiskContour P_w w p (1 / 10) 0 ∧
      (P_x.prod P_w).real {ω : ℝ × ℝ | X ω.1 ∈ obstacleSet p (w ω.2) 0} ≤
        (1 / 10 : ℝ) + (1 / 2 : ℝ) := by
  intro P_x P_w X w p S
  have hX : Measurable X := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).measurable.comp (measurable_pi_iff.mpr ?_)
    intro i
    fin_cases i
    · exact measurable_const.add (measurable_id.div_const 5)
    · exact measurable_const
  have hw : Measurable w :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_const.add measurable_id).div_const 20
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hTubeSet : {ω_x : ℝ | X ω_x ∈ S} = {ω_x : ℝ | 0 ≤ ω_x} := by
    ext ω_x
    simp only [S, X, Set.mem_ofPred_eq, Matrix.cons_val_zero]
    constructor <;> intro h <;> linarith
  have hTube : 1 - (1 / 2 : ℝ) ≤ P_x.real {ω_x | X ω_x ∈ S} := by
    rw [hTubeSet]
    have hSub : {(1 : ℝ)} ⊆ {ω_x : ℝ | 0 ≤ ω_x} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      norm_num
    have hMono : P_x.real {(1 : ℝ)} ≤ P_x.real {ω_x : ℝ | 0 ≤ ω_x} :=
      measureReal_mono hSub (measure_ne_top P_x _)
    have hAtom : P_x.real {(1 : ℝ)} = 1 / 2 := by
      rw [Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    linarith
  have hSafe : S ⊆ innerRiskContour P_w w p (1 / 10) 0 := by
    intro x hx
    rw [mem_innerRiskContour_iff_sq_le]
    have hval : ∀ ω_w : ℝ, negObstacleRV p w x 0 ω_w =
        ((7 + ω_w) / 20) ^ 2 - (x 0 ^ 2 + x 1 ^ 2) := by
      intro ω_w
      simp [p, w]
    have hmean : (∫ ω_w, negObstacleRV p w x 0 ω_w ∂P_w) =
        1 / 8 - (x 0 ^ 2 + x 1 ^ 2) := by
      simp_rw [hval]
      rw [TauCeti.Probability.integral_rademacherMeasure]
      ring
    have hsq : (∫ ω_w, negObstacleRV p w x 0 ω_w ^ 2 ∂P_w) =
        ((3 / 10 : ℝ) ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 / 2 +
        ((2 / 5 : ℝ) ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 / 2 := by
      simp_rw [hval]
      rw [TauCeti.Probability.integral_rademacherMeasure]
      ring
    have hx0 : (1 : ℝ) ≤ x 0 := hx
    have hxsq : (1 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2 := by
      nlinarith [sq_nonneg (x 1)]
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hsq]
      nlinarith
    · rw [hmean, hsq]
      set u : ℝ := x 0 ^ 2 + x 1 ^ 2
      have hQuad : 3 / 40 ≤ u ^ 2 / 10 - u / 40 := by
        nlinarith
      linarith
  have hp : ∀ y : EuclideanSpace ℝ (Fin 2),
      MemLp (fun ω_w ↦ evalObstaclePoly p y (w ω_w) 0) 2 P_w := by
    intro y
    refine memLp_evalObstaclePoly_of_moments P_w w p y 0 fun β _ ↦ ?_
    have hprod : (fun ω_w ↦ ∏ j : Fin 1, w ω_w j ^ β j) =
        fun ω_w ↦ ((7 + ω_w) / 20) ^ β 0 := by
      ext ω_w
      simp [w]
    rw [hprod]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  exact ⟨hSafe, singleCycle_product_collision_prob_le_of_innerRiskContour
    P_x P_w hX hw p hS (by norm_num) 0 hp hTube hSafe⟩

/-- **Counterexample witness to the unscaled multi-cycle collision formula**: on
`(ℝ, rademacherMeasure)` over `N = 2` planning cycles with `Δ_tube = 0`, `Δ_o = 1 / 2`,
`E _ = Set.univ`, `C 0 = {(1 : ℝ)}`, and `C 1 = {(-1 : ℝ)}`, every hypothesis of the multi-cycle
model holds:
- `(1 - Δ_tube) ^ 2 = 1 ≤ P.real (⋂ j ∈ Finset.range 2, E j)`,
- `∀ k < 2, P.real (C k ∩ E k) ≤ 1 / 2`,
yet `P.real (⋃ k ∈ Finset.range 2, C k) = 1`, strictly exceeding the unscaled expression
`Δ_o + (1 - (1 - Δ_tube) ^ 2) = 1 / 2`, while matching the repaired bound
`multiCycle_collision_prob_le` (`2 * (1 / 2) + 0 = 1`). -/
theorem erratum_multiCycle_missing_factor_N :
    let P := TauCeti.Probability.rademacherMeasure
    let E : ℕ → Set ℝ := fun _ ↦ Set.univ
    let C : ℕ → Set ℝ := fun k ↦ if k = 0 then {(1 : ℝ)} else {(-1 : ℝ)}
    let Δ_tube : ℝ := 0
    let Δ_o : ℝ := 1 / 2
    (∀ j < 2, MeasurableSet (E j)) ∧
      (∀ k < 2, MeasurableSet (C k)) ∧
      (1 - Δ_tube) ^ 2 ≤ P.real (⋂ j ∈ Finset.range 2, E j) ∧
      (∀ k < 2, P.real (C k ∩ E k) ≤ Δ_o) ∧
      P.real (⋃ k ∈ Finset.range 2, C k) = 1 ∧
      Δ_o + (1 - (1 - Δ_tube) ^ 2) < P.real (⋃ k ∈ Finset.range 2, C k) := by
  intro P E C Δ_tube Δ_o
  have hE : ∀ j < 2, MeasurableSet (E j) := fun _ _ ↦ MeasurableSet.univ
  have hC : ∀ k < 2, MeasurableSet (C k) := by
    intro k _
    dsimp only [C]
    split_ifs <;> exact MeasurableSet.singleton _
  have hCont : (1 - Δ_tube) ^ 2 ≤ P.real (⋂ j ∈ Finset.range 2, E j) := by
    have hUniv : (⋂ j ∈ Finset.range 2, E j) = Set.univ := by
      ext ω
      simp [E]
    rw [hUniv, probReal_univ]
    norm_num [Δ_tube]
  have hColl : ∀ k < 2, P.real (C k ∩ E k) ≤ Δ_o := by
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have hInter : C 0 ∩ E 0 = {(1 : ℝ)} := by
        ext ω
        simp [C, E]
      rw [hInter, Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num [Δ_o]
    · have hInter : C 1 ∩ E 1 = {(-1 : ℝ)} := by
        ext ω
        simp [C, E]
      rw [hInter, Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num [Δ_o]
  have hUnion : P.real (⋃ k ∈ Finset.range 2, C k) = 1 := by
    have hRange : Finset.range 2 = {0, 1} := by decide
    have hUnionEq : (⋃ k ∈ Finset.range 2, C k) = {(1 : ℝ)} ∪ {(-1 : ℝ)} := by
      rw [hRange]
      ext ω
      simp [C]
    have hDisj : Disjoint {(1 : ℝ)} {(-1 : ℝ)} :=
      (Set.disjoint_singleton (a := (1 : ℝ)) (b := (-1 : ℝ))).mpr (by norm_num)
    rw [hUnionEq, measureReal_union hDisj (MeasurableSet.singleton _),
      Measure.real, TauCeti.Probability.rademacherMeasure_singleton,
      Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  refine ⟨hE, hC, hCont, hColl, hUnion, ?_⟩
  rw [hUnion]
  norm_num [Δ_o, Δ_tube]

end Witnesses

end Papers.arxiv_2303_01631
