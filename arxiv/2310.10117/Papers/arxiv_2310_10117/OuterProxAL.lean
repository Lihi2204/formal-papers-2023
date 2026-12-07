module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v3),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10117.ConvexDual

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Outer Proximal Augmented Lagrangian Analysis and Iteration Complexity

Outer-loop optimality guarantees, resolvent approximation bounds, iterate boundedness, general
inexact proximal point step-size bounds, and $\mathcal{O}(\max\{\epsilon_1^{-2},
\epsilon_2^{-2}\})$ outer iteration complexity for `arXiv:2310.10117v3` under standard Lean
axioms.

## Main declarations

- `linfNormM_smul`: positive homogeneity of the block $\ell_\infty$-norm `linfNormM`.
- `ConstrainedFLProblem.isEpsOptimal_of_centralizedStopCond`,
  `ConstrainedFLProblem.isEpsOptimal_of_outerStopCond`: approximate KKT output optimality upon
  termination (`alg:c-prox-AL`, `thm:output-pal`).
- `ConstrainedFLProblem.norm_sub_resolventOp_le_of_centralized`,
  `ConstrainedFLProblem.norm_sub_resolventOp_le`: resolvent error bound repaired with ambient
  dimension $\sqrt{d}$ in place of client count $\sqrt{n}$ (`lem:tech1`).
- `ConstrainedFLProblem.exists_proxALOrbit_not_norm_sub_resolventOp_le_sqrt_clients`: explicit
  $n = 1$, $d = 9$ counterexample refuting the literal $\sqrt{n}$ bounds in `lem:tech1`,
  `lem:tech2`, and `lem:outloop-bd`.
- `ConstrainedFLProblem.exactSubMinimizer`, `ConstrainedFLProblem.isMinOn_exactSubMinimizer`,
  `ConstrainedFLProblem.exactSubDual_eq`: exact proximal AL subproblem minimizer via
  `resolventOp`.
- `ConstrainedFLProblem.norm_sq_exactSub_add_le`,
  `ConstrainedFLProblem.norm_primalDual_sub_opt_le_sum`, `sum_outerStepTol_le`,
  `ConstrainedFLProblem.outerIterates_bound`: firm nonexpansiveness and boundedness of outer
  iterates and exact subproblem minimizers (`lem:tech2`, `lem:outloop-bd`).
- `inexactPPA_min_step_norm_le`: general Hilbert-space inexact PPA step-norm bound
  (`lem:inclusion`).
- `outerComplexBound`, `ConstrainedFLProblem.outer_complexity_bound`,
  `ConstrainedFLProblem.outer_complexity_bigO`: $\mathcal{O}(\max\{\epsilon_1^{-2},
  \epsilon_2^{-2}\})$ outer iteration complexity (`thm:outer-complex`(a)).

## Source correspondence

- `main.tex:295-297, 676-708`:
  `ConstrainedFLProblem.isEpsOptimal_of_outerStopCond`.
- `main.tex:301-307, 753-759`:
  `outerInitDist`, `outerBoundRadius`, `outerCompactSet`,
  `ConstrainedFLProblem.outerIterates_bound`.
- `main.tex:310-313, 776-794`:
  `outerComplexBound`, `ConstrainedFLProblem.outer_complexity_bound`,
  `ConstrainedFLProblem.outer_complexity_bigO`.
- `main.tex:664-674`: `ConstrainedFLProblem.norm_sub_resolventOp_le`.
- `main.tex:721-751`:
  `ConstrainedFLProblem.norm_sq_exactSub_add_le`,
  `ConstrainedFLProblem.norm_primalDual_sub_opt_le_sum`.
- `main.tex:765-794`: `inexactPPA_min_step_norm_le`.
- `main.tex:1162-1186`:
  `ConstrainedFLProblem.isEpsOptimal_of_centralizedStopCond`,
  `ConstrainedFLProblem.norm_sub_resolventOp_le_of_centralized`.

## Formalization Notes

See `README.md#formalization-notes`: `lem:tech1`, `lem:tech2`,
`lem:outloop-bd`, and `thm:outer-complex`(a) replace the erroneous
client-count factor $\sqrt{n}$ with ambient dimension $\sqrt{d}$ (refuted by
`exists_proxALOrbit_not_norm_sub_resolventOp_le_sqrt_clients`), and `thm:outer-complex`(a) gives
a stopping index $k \le 2 \lceil K_{\epsilon_1,\epsilon_2} \rceil$.
-/

public section

namespace Papers.arxiv_2310_10117

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

section BlockNormAndHelpers

/-- Positive homogeneity of the block $\ell_\infty$-norm `linfNormM`. -/
theorem linfNormM_smul {n : ℕ} {m : Fin (n + 1) → ℕ} (c : ℝ) (μ : DualBlockSpace n m) :
    linfNormM (c • μ) = |c| * linfNormM μ := by
  apply le_antisymm
  · rw [linfNormM_le_iff]
    intro i
    change ‖c • (μ i).ofLp‖ ≤ |c| * linfNormM μ
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (linfNormM_apply_le μ i) (abs_nonneg c)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) ↦ ‖(μ i).ofLp‖)
    rw [← linfNormM_def] at hi₀
    rw [hi₀, ← Real.norm_eq_abs, ← norm_smul]
    exact linfNormM_apply_le (c • μ) i₀

private lemma convexOn_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {σ : ℝ} {u : H → ℝ} (hσ : 0 ≤ σ) (hu : StrongConvexOn Set.univ σ u) :
    ConvexOn ℝ Set.univ u := by
  have hq : ConvexOn ℝ Set.univ (fun z : H ↦ (σ / 2) * ‖z‖ ^ 2) := by
    simpa only [zero_add, sub_zero] using
      (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ) :
        PaperLib.Optimization.IsWeaklyConvexOn 0 (fun _ : H ↦ (0 : ℝ))
          Set.univ).convexOn_add_mul_norm_sub_sq (μ := σ / 2) (by linarith) (0 : H)
  exact ((strongConvexOn_iff_convex.mp hu).add hq).congr fun _ _ ↦ by
    simp only [Pi.add_apply]; ring

private lemma isClosed_subdifferential_primal {d : ℕ} (φ : PrimalSpace d → EReal)
    (w : PrimalSpace d) : IsClosed (TauCeti.subdifferential (innerₗ (PrimalSpace d)) φ w) :=
  TauCeti.isClosed_subdifferential (B := innerₗ (PrimalSpace d)) (fun x ↦ by
    rw [show ⇑(innerₗ (PrimalSpace d) x) = ⇑(innerSL ℝ x) by ext y; simp]
    exact (innerSL ℝ x).continuous) φ w

end BlockNormAndHelpers

namespace ConstrainedFLProblem

section OutputAndResolvent

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Equivalence between `P.IsProxALOrbit` and `P.IsCentralizedProxALOrbit` with `outerStepTol`. -/
theorem isProxALOrbit_iff_isCentralizedProxALOrbit (w0 : PrimalSpace d)
    (μ0 : DualBlockSpace n m) (sBar β : ℝ) (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) :
    P.IsProxALOrbit w0 μ0 sBar β w μ ↔
      P.IsCentralizedProxALOrbit w0 μ0 (outerStepTol sBar) β w μ := by
  rw [P.isProxALOrbit_iff, P.isCentralizedProxALOrbit_iff]

/-- Equivalence between `outerStopCond` and `centralizedStopCond` with `outerStepTol`. -/
theorem outerStopCond_iff_centralizedStopCond (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m)
    (sBar β ε₁ ε₂ : ℝ) (k : ℕ) :
    outerStopCond w μ sBar β ε₁ ε₂ k ↔
      centralizedStopCond w μ (outerStepTol sBar) β ε₁ ε₂ k := by
  rw [outerStopCond_iff, centralizedStopCond_iff]

/-- Termination output optimality of centralized proximal AL (`alg:c-prox-AL`). -/
theorem isEpsOptimal_of_centralizedStopCond (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m} {τ : ℕ → ℝ}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m} {ε₁ ε₂ : ℝ} {k : ℕ}
    (hτ : 0 ≤ τ k) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (horb : P.IsCentralizedProxALOrbit w0 μ0 τ β w μ)
    (hstop : centralizedStopCond w μ τ β ε₁ ε₂ k) :
    P.IsEpsOptimal ε₁ ε₂ (w (k + 1)) (μ (k + 1)) := by
  obtain ⟨_, _, hh_prop, _, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP
  obtain ⟨_, _, hstep⟩ := (P.isCentralizedProxALOrbit_iff w0 μ0 τ β w μ).mp horb
  obtain ⟨hdist, hμ_upd⟩ := hstep k
  obtain ⟨hstop1, hstop2⟩ := (centralizedStopCond_iff w μ τ β ε₁ ε₂ k).mp hstop
  obtain ⟨u, hu_sub, hu_norm⟩ := (linfEDist_le_iff_exists_of_isClosed
    (isClosed_subdifferential_primal (P.proxALSub β (w k) (μ k)) (w (k + 1))) hτ).mp hdist
  rw [zero_sub, linfNorm_neg] at hu_norm
  rw [show P.proxALSub β (w k) (μ k) = fun z ↦ (P.proxALSmooth β (w k) (μ k) z : EReal) + P.h z
    from funext (P.proxALSub_def β (w k) (μ k)),
    mem_subdifferential_add_coe_iff (convexOn_of_strongConvexOn (by positivity)
      (P.strongConvexOn_proxALSmooth hP hβ (w k) (μ k)))
      (fun z ↦ (P.hasGradientAt_proxALSmooth hP hβ (w k) (μ k) z).differentiableAt.hasGradientAt)
      hh_prop.ne_bot hh_prop.exists_ne_top hh_conv,
    P.gradient_proxALSmooth hP hβ (w k) (μ k) (w (k + 1)), ← hμ_upd] at hu_sub
  let g := u - (gradient P.totalObj (w (k + 1)) + P.constraintAdjointMul (w (k + 1)) (μ (k + 1)) +
    β⁻¹ • (w (k + 1) - w k))
  have hg_sub : g ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h (w (k + 1)) := hu_sub
  have hw_top : P.h (w (k + 1)) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (PrimalSpace d)) hg_sub
  have hμ_cone : μ (k + 1) ∈ dualNonnegCone n m := by
    rw [hμ_upd]; exact posPartM_mem_dualNonnegCone _
  have himg_eq : gradient P.totalObj (w (k + 1)) + g +
      P.constraintAdjointMul (w (k + 1)) (μ (k + 1)) =
      u - β⁻¹ • (w (k + 1) - w k) := by dsimp [g]; abel
  have hnorm_p : linfNorm (0 - (u - β⁻¹ • (w (k + 1) - w k))) ≤ ε₁ := by
    rw [zero_sub, linfNorm_neg]
    calc linfNorm (u - β⁻¹ • (w (k + 1) - w k))
        ≤ linfNorm u + linfNorm (-(β⁻¹ • (w (k + 1) - w k))) := by
          simpa only [sub_eq_add_neg] using linfNorm_add_le u (-(β⁻¹ • (w (k + 1) - w k)))
      _ = linfNorm u + β⁻¹ * linfNorm (w (k + 1) - w k) := by
          rw [linfNorm_neg, linfNorm_smul, abs_of_pos (inv_pos.mpr hβ)]
      _ ≤ τ k + β⁻¹ * linfNorm (w (k + 1) - w k) := add_le_add hu_norm le_rfl
      _ = β⁻¹ * (linfNorm (w (k + 1) - w k) + β * τ k) := by
          field_simp [hβ.ne']; ring
      _ ≤ β⁻¹ * (β * ε₁) := mul_le_mul_of_nonneg_left hstop1 (inv_nonneg.mpr hβ.le)
      _ = ε₁ := by field_simp [hβ.ne']
  have hcone_step : (μ k + β • P.totalConstraint (w (k + 1))) - μ (k + 1) ∈
      VariationalAnalysis.convexNormalCone (dualNonnegCone n m) (μ (k + 1)) := by
    simpa only [← hμ_upd] using
      sub_posPartM_mem_convexNormalCone (μ k + β • P.totalConstraint (w (k + 1)))
  let η : DualBlockSpace n m :=
    β⁻¹ • ((μ k + β • P.totalConstraint (w (k + 1))) - μ (k + 1))
  have hη_mem : η ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) (μ (k + 1)) :=
    VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hβ.le) hcone_step
  have hdiff_dual : P.totalConstraint (w (k + 1)) - η = β⁻¹ • (μ (k + 1) - μ k) := by
    dsimp [η]
    rw [show (μ k + β • P.totalConstraint (w (k + 1))) - μ (k + 1) =
        β • P.totalConstraint (w (k + 1)) - (μ (k + 1) - μ k) by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
    abel
  have hnorm_d : linfNormM (P.totalConstraint (w (k + 1)) - η) ≤ ε₂ := by
    rw [hdiff_dual, linfNormM_smul, abs_of_pos (inv_pos.mpr hβ)]
    calc β⁻¹ * linfNormM (μ (k + 1) - μ k)
        ≤ β⁻¹ * (β * ε₂) := mul_le_mul_of_nonneg_left hstop2 (inv_nonneg.mpr hβ.le)
      _ = ε₂ := by field_simp [hβ.ne']
  have hS_pre : (fun v ↦ gradient P.totalObj (w (k + 1)) + v +
        P.constraintAdjointMul (w (k + 1)) (μ (k + 1))) ''
        TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h (w (k + 1)) =
      (fun y ↦ y - (gradient P.totalObj (w (k + 1)) +
        P.constraintAdjointMul (w (k + 1)) (μ (k + 1)))) ⁻¹'
        TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h (w (k + 1)) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨v, hv, heq⟩ ↦ by
        rwa [← heq, show gradient P.totalObj (w (k + 1)) + v +
          P.constraintAdjointMul (w (k + 1)) (μ (k + 1)) -
          (gradient P.totalObj (w (k + 1)) +
            P.constraintAdjointMul (w (k + 1)) (μ (k + 1))) = v by abel],
      fun hy ↦ ⟨_, hy, by abel⟩⟩
  have hS_cl : IsClosed ((fun v ↦ gradient P.totalObj (w (k + 1)) + v +
        P.constraintAdjointMul (w (k + 1)) (μ (k + 1))) ''
        TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h (w (k + 1))) :=
    hS_pre ▸ (isClosed_subdifferential_primal P.h (w (k + 1))).preimage
      (continuous_id.sub continuous_const)
  rw [P.isEpsOptimal_iff]
  refine ⟨hw_top, hμ_cone, ?_, ?_⟩
  · rw [linfEDist_le_iff_exists_of_isClosed hS_cl hε₁]
    exact ⟨u - β⁻¹ • (w (k + 1) - w k), ⟨g, hg_sub, himg_eq⟩, hnorm_p⟩
  · rw [linfEDistM_le_iff_exists_of_isClosed
      (VariationalAnalysis.isClosed_convexNormalCone (dualNonnegCone n m) (μ (k + 1))) hε₂]
    exact ⟨η, hη_mem, hnorm_d⟩

/-- Output optimality of Algorithm 1 (`thm:output-pal`, `main.tex:295-297, 676-708`). -/
theorem isEpsOptimal_of_outerStopCond (hP : P.SatisfiesStandingConvex) {sBar β : ℝ}
    (hsBar : 0 ≤ sBar) (hβ : 0 < β) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m} {ε₁ ε₂ : ℝ} {k : ℕ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) (hstop : outerStopCond w μ sBar β ε₁ ε₂ k) :
    P.IsEpsOptimal ε₁ ε₂ (w (k + 1)) (μ (k + 1)) := by
  have hτ : 0 ≤ outerStepTol sBar k := by rw [outerStepTol_def]; positivity
  exact P.isEpsOptimal_of_centralizedStopCond hP hβ hτ hε₁ hε₂
    ((P.isProxALOrbit_iff_isCentralizedProxALOrbit w0 μ0 sBar β w μ).mp horb)
    ((outerStopCond_iff_centralizedStopCond w μ sBar β ε₁ ε₂ k).mp hstop)

/-- Resolvent approximation bound for centralized proximal AL orbits (repaired with ambient
dimension $\sqrt{d}$). -/
theorem norm_sub_resolventOp_le_of_centralized (hP : P.SatisfiesStandingConvex) {β : ℝ}
    (hβ : 0 < β) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m} {τ : ℕ → ℝ}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m} {k : ℕ}
    (hτ : 0 ≤ τ k) (horb : P.IsCentralizedProxALOrbit w0 μ0 τ β w μ) :
    ‖WithLp.toLp 2 (w (k + 1), μ (k + 1)) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖ ≤
      β * Real.sqrt d * τ k := by
  obtain ⟨_, _, hstep⟩ := (P.isCentralizedProxALOrbit_iff w0 μ0 τ β w μ).mp horb
  obtain ⟨hdist, hμ_upd⟩ := hstep k
  obtain ⟨v, hv_sub, hv_norm⟩ := (linfEDist_le_iff_exists_of_isClosed
    (isClosed_subdifferential_primal (P.proxALSub β (w k) (μ k)) (w (k + 1))) hτ).mp hdist
  rw [zero_sub, linfNorm_neg] at hv_norm
  have hres_eq := P.resolventOp_add_smul_eq hP hβ hv_sub hμ_upd
  have hfirm : IsFirmlyNonexpansive (P.resolventOp β) := by
    rw [P.resolventOp_def]
    exact (P.isMaximalMonotone_kktOperator hP).isFirmlyNonexpansive_resolvent hβ
  have hlip := hfirm.lipschitzWith_one.norm_sub_le
    (WithLp.toLp 2 (w k + β • v, μ k)) (WithLp.toLp 2 (w k, μ k))
  rw [NNReal.coe_one, one_mul, ← hres_eq] at hlip
  have hdiff_norm : ‖WithLp.toLp 2 (w k + β • v, μ k) - WithLp.toLp 2 (w k, μ k)‖ =
      β * ‖v‖ := by
    have hsq : ‖WithLp.toLp 2 (w k + β • v, μ k) - WithLp.toLp 2 (w k, μ k)‖ ^ 2 =
        (β * ‖v‖) ^ 2 := by
      rw [primalDual_norm_sq]
      have h1 : (WithLp.toLp 2 (w k + β • v, μ k) - WithLp.toLp 2 (w k, μ k)).ofLp.1 =
          β • v := by simp
      have h2 : (WithLp.toLp 2 (w k + β • v, μ k) - WithLp.toLp 2 (w k, μ k)).ofLp.2 = 0 := by
        simp
      rw [h1, h2, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
        Real.norm_of_nonneg hβ.le, mul_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 (w k + β • v, μ k) - WithLp.toLp 2 (w k, μ k)),
      mul_nonneg hβ.le (norm_nonneg v)]
  calc ‖WithLp.toLp 2 (w (k + 1), μ (k + 1)) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖
      ≤ ‖WithLp.toLp 2 (w k + β • v, μ k) - WithLp.toLp 2 (w k, μ k)‖ := hlip
    _ = β * ‖v‖ := hdiff_norm
    _ ≤ β * (Real.sqrt d * linfNorm v) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_linfNorm v) hβ.le
    _ ≤ β * (Real.sqrt d * τ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm (Real.sqrt_nonneg d)) hβ.le
    _ = β * Real.sqrt d * τ k := by ring

/-- Resolvent approximation bound for `IsProxALOrbit` (`lem:tech1`, `main.tex:664-674`, repaired
with ambient dimension $\sqrt{d}$ instead of $\sqrt{n}$). -/
theorem norm_sub_resolventOp_le (hP : P.SatisfiesStandingConvex) {sBar β : ℝ} (hsBar : 0 ≤ sBar)
    (hβ : 0 < β) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) (k : ℕ) :
    ‖WithLp.toLp 2 (w (k + 1), μ (k + 1)) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖ ≤
      β * Real.sqrt d * outerStepTol sBar k := by
  have hτ : 0 ≤ outerStepTol sBar k := by rw [outerStepTol_def]; positivity
  exact P.norm_sub_resolventOp_le_of_centralized hP hβ hτ
    ((P.isProxALOrbit_iff_isCentralizedProxALOrbit w0 μ0 sBar β w μ).mp horb)

end OutputAndResolvent

section ExactMinimizerAndTech2

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Exact proximal AL subproblem primal minimizer $w^k_* = \arg\min_w \ell_k(w)$, realized as the
primal component of `P.resolventOp β (wPrev, μPrev)`. -/
noncomputable def exactSubMinimizer (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) : PrimalSpace d :=
  (P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev))).ofLp.1

/-- Definitional unfolding of `exactSubMinimizer`. -/
theorem exactSubMinimizer_def (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    P.exactSubMinimizer β wPrev μPrev =
      (P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev))).ofLp.1 := (rfl)

/-- Optimality of `P.exactSubMinimizer β wPrev μPrev` for the proximal AL subproblem
`proxALSub`. -/
theorem isMinOn_exactSubMinimizer (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    IsMinOn (P.proxALSub β wPrev μPrev) Set.univ (P.exactSubMinimizer β wPrev μPrev) := by
  let z := P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev))
  have hz_eq : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) =
      P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev)) := rfl
  exact ((P.proxALSub_isMinOn_iff_eq_resolventOp hP hβ wPrev z.ofLp.1 μPrev z.ofLp.2).mpr hz_eq).1

/-- Exact dual update identity for `P.resolventOp β (wPrev, μPrev)` in terms of
`P.exactSubMinimizer`. -/
theorem exactSubDual_eq (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    (P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev))).ofLp.2 =
      posPartM (μPrev + β • P.totalConstraint (P.exactSubMinimizer β wPrev μPrev)) := by
  let z := P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev))
  have hz_eq : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) =
      P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev)) := rfl
  exact ((P.proxALSub_isMinOn_iff_eq_resolventOp hP hβ wPrev z.ofLp.1 μPrev z.ofLp.2).mpr hz_eq).2

/-- Any strong duality pair is a fixed point of `P.resolventOp β` (`0 < β`). -/
theorem isFixedPt_resolventOp_of_isStrongDualPair (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {β : ℝ} (hβ : 0 < β) :
    P.resolventOp β (WithLp.toLp 2 (wStar, μStar)) = WithLp.toLp 2 (wStar, μStar) :=
  (P.isFixedPt_resolventOp_iff_isKKTPair hP hβ (WithLp.toLp 2 (wStar, μStar))).mpr
    ((P.isKKTPair_iff_isStrongDualPair hP wStar μStar).mpr hSD)

/-- Firm nonexpansiveness descent identity for exact resolvent steps relative to `(wStar, μStar)`
(`lem:tech2`, `main.tex:724`). -/
theorem norm_sq_exactSub_add_le (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {β : ℝ} (hβ : 0 < β) (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) (k : ℕ) :
    ‖WithLp.toLp 2 (w k, μ k) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖ ^ 2 +
        ‖P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ ^ 2 := by
  have hfirm : IsFirmlyNonexpansive (P.resolventOp β) := by
    rw [P.resolventOp_def]
    exact (P.isMaximalMonotone_kktOperator hP).isFirmlyNonexpansive_resolvent hβ
  have hfix := P.isFixedPt_resolventOp_of_isStrongDualPair hP hSD hβ
  have hineq := (isFirmlyNonexpansive_iff.mp hfirm)
    (WithLp.toLp 2 (w k, μ k)) (WithLp.toLp 2 (wStar, μStar))
  rw [hfix, sub_self, sub_zero] at hineq
  linarith

/-- Cumulative primal-dual distance bound along `IsProxALOrbit` (`lem:tech2`,
`main.tex:725`, repaired with ambient dimension $\sqrt{d}$). -/
theorem norm_primalDual_sub_opt_le_sum (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) (k : ℕ) :
    ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ ≤
      ‖WithLp.toLp 2 (w0, μ0) - WithLp.toLp 2 (wStar, μStar)‖ +
        β * Real.sqrt d * ∑ j ∈ Finset.range k, outerStepTol sBar j := by
  obtain ⟨hw0, hμ0, _⟩ := (P.isProxALOrbit_iff w0 μ0 sBar β w μ).mp horb
  induction k with
  | zero =>
    simp [hw0, hμ0]
  | succ k ih =>
    have htri := norm_add_le
      (WithLp.toLp 2 (w (k + 1), μ (k + 1)) - P.resolventOp β (WithLp.toLp 2 (w k, μ k)))
      (P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar))
    rw [sub_add_sub_cancel] at htri
    have h1 := P.norm_sub_resolventOp_le hP hsBar hβ horb k
    have h2sq := P.norm_sq_exactSub_add_le hP hSD hβ w μ k
    have h2 : ‖P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar)‖ ≤
        ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ := by
      have hnonneg : 0 ≤
          ‖WithLp.toLp 2 (w k, μ k) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖ ^ 2 :=
        sq_nonneg _
      nlinarith [norm_nonneg
          (P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar)),
        norm_nonneg (WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar))]
    rw [Finset.sum_range_succ, mul_add]
    linarith

end ExactMinimizerAndTech2

end ConstrainedFLProblem

section BoundedIteratesDefs

private lemma sum_inv_succ_sq_le_two_sub_inv (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1 : ℝ) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with hm | hm
    · cases hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hterm : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have h1 : (m : ℝ) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) h1
        have h3 : (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          field_simp; ring
        linarith
      rw [Finset.sum_range_succ]
      push_cast
      linarith

/-- Telescoping upper bound $\sum_{j=0}^{k-1} \bar{s}/(j+1)^2 \le 2\bar{s}$ for
$\bar{s} \ge 0$. -/
theorem sum_outerStepTol_le {sBar : ℝ} (hsBar : 0 ≤ sBar) (k : ℕ) :
    ∑ j ∈ Finset.range k, ConstrainedFLProblem.outerStepTol sBar j ≤ 2 * sBar := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [mul_nonneg zero_le_two hsBar]
  · simp_rw [ConstrainedFLProblem.outerStepTol_def]
    have hfactor : ∑ j ∈ Finset.range k, sBar / (j + 1 : ℝ) ^ 2 =
        sBar * ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1 : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum : ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1 : ℝ) ^ 2 ≤ 2 := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      linarith [sum_inv_succ_sq_le_two_sub_inv k hk, show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    rw [hfactor]
    calc sBar * ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1 : ℝ) ^ 2
        ≤ sBar * 2 := mul_le_mul_of_nonneg_left hsum hsBar
      _ = 2 * sBar := mul_comm _ _

/-- Initial primal-dual distance $r_0 = \|(w^0, \mu^0) - (w^*, \mu^*)\|$. -/
noncomputable def outerInitDist {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) : ℝ :=
  ‖WithLp.toLp 2 (w0, μ0) - WithLp.toLp 2 (wStar, μStar)‖

/-- Definitional unfolding of `outerInitDist`. -/
theorem outerInitDist_def {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) :
    outerInitDist w0 μ0 wStar μStar =
      ‖WithLp.toLp 2 (w0, μ0) - WithLp.toLp 2 (wStar, μStar)‖ := (rfl)

/-- Repaired outer iterate radius $r_0 + 2 \sqrt{d} \bar{s} \beta$. -/
noncomputable def outerBoundRadius (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β : ℝ) : ℝ :=
  outerInitDist w0 μ0 wStar μStar + 2 * Real.sqrt d * sBar * β

/-- Definitional unfolding of `outerBoundRadius`. -/
theorem outerBoundRadius_def (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β : ℝ) :
    outerBoundRadius d w0 μ0 wStar μStar sBar β =
      outerInitDist w0 μ0 wStar μStar + 2 * Real.sqrt d * sBar * β := (rfl)

/-- Compact convex enclosing ball $\mathcal{Q}_1$ for outer iterates. -/
noncomputable def outerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β : ℝ) : Set (PrimalSpace d) :=
  Metric.closedBall wStar (outerBoundRadius d w0 μ0 wStar μStar sBar β)

/-- Definitional unfolding of `outerCompactSet`. -/
theorem outerCompactSet_def (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β : ℝ) :
    outerCompactSet d w0 μ0 wStar μStar sBar β =
      Metric.closedBall wStar (outerBoundRadius d w0 μ0 wStar μStar sBar β) := (rfl)

/-- Compactness of `outerCompactSet`. -/
theorem isCompact_outerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β : ℝ) :
    IsCompact (outerCompactSet d w0 μ0 wStar μStar sBar β) := by
  rw [outerCompactSet_def]; exact isCompact_closedBall _ _

/-- Convexity of `outerCompactSet`. -/
theorem convex_outerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β : ℝ) :
    Convex ℝ (outerCompactSet d w0 μ0 wStar μStar sBar β) := by
  rw [outerCompactSet_def]; exact convex_closedBall _ _

end BoundedIteratesDefs

namespace ConstrainedFLProblem

section BoundedIteratesAndCounterexample

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Boundedness of all outer iterates `(w k, μ k)` and exact subproblem minimizers
`P.exactSubMinimizer β (w k) (μ k)` (`lem:outloop-bd`, `main.tex:301-307, 753-759`, repaired
with ambient dimension $\sqrt{d}$). -/
theorem outerIterates_bound (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) (k : ℕ) :
    ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ ≤
        outerBoundRadius d w0 μ0 wStar μStar sBar β ∧
      w k ∈ outerCompactSet d w0 μ0 wStar μStar sBar β ∧
      ‖μ k - μStar‖ ≤ outerBoundRadius d w0 μ0 wStar μStar sBar β ∧
      ‖w k - P.exactSubMinimizer β (w k) (μ k)‖ ≤ outerBoundRadius d w0 μ0 wStar μStar sBar β ∧
      P.exactSubMinimizer β (w k) (μ k) ∈ outerCompactSet d w0 μ0 wStar μStar sBar β := by
  let R := outerBoundRadius d w0 μ0 wStar μStar sBar β
  have hsum_le : β * Real.sqrt d * ∑ j ∈ Finset.range k, outerStepTol sBar j ≤
      2 * Real.sqrt d * sBar * β := by
    calc β * Real.sqrt d * ∑ j ∈ Finset.range k, outerStepTol sBar j
        ≤ β * Real.sqrt d * (2 * sBar) :=
          mul_le_mul_of_nonneg_left (sum_outerStepTol_le hsBar k)
            (mul_nonneg hβ.le (Real.sqrt_nonneg d))
      _ = 2 * Real.sqrt d * sBar * β := by ring
  have hpd : ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ ≤ R := by
    rw [show R = outerInitDist w0 μ0 wStar μStar + 2 * Real.sqrt d * sBar * β from
      outerBoundRadius_def d w0 μ0 wStar μStar sBar β, outerInitDist_def]
    exact (P.norm_primalDual_sub_opt_le_sum hP hSD hsBar hβ horb k).trans
      (add_le_add_right hsum_le _)
  have hw_mem : w k ∈ outerCompactSet d w0 μ0 wStar μStar sBar β := by
    rw [outerCompactSet_def, Metric.mem_closedBall, dist_eq_norm]
    exact (primal_norm_le_primalDual
      (WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar))).trans hpd
  have hμ_le : ‖μ k - μStar‖ ≤ R :=
    (dual_norm_le_primalDual
      (WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar))).trans hpd
  have hfirm := P.norm_sq_exactSub_add_le hP hSD hβ w μ k
  have hgap : ‖WithLp.toLp 2 (w k, μ k) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖ ≤ R := by
    have hsq : ‖WithLp.toLp 2 (w k, μ k) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖ ≤
        ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ := by
      nlinarith [sq_nonneg ‖P.resolventOp β (WithLp.toLp 2 (w k, μ k)) -
          WithLp.toLp 2 (wStar, μStar)‖,
        norm_nonneg (WithLp.toLp 2 (w k, μ k) - P.resolventOp β (WithLp.toLp 2 (w k, μ k))),
        norm_nonneg (WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar))]
    exact hsq.trans hpd
  have hex_dist : ‖P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar)‖ ≤
      R := by
    have hsq : ‖P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar)‖ ≤
        ‖WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar)‖ := by
      nlinarith [sq_nonneg ‖WithLp.toLp 2 (w k, μ k) -
          P.resolventOp β (WithLp.toLp 2 (w k, μ k))‖,
        norm_nonneg (P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar)),
        norm_nonneg (WithLp.toLp 2 (w k, μ k) - WithLp.toLp 2 (wStar, μStar))]
    exact hsq.trans hpd
  have hdiff_ex : ‖w k - P.exactSubMinimizer β (w k) (μ k)‖ ≤ R := by
    rw [P.exactSubMinimizer_def]
    exact (primal_norm_le_primalDual
      (WithLp.toLp 2 (w k, μ k) - P.resolventOp β (WithLp.toLp 2 (w k, μ k)))).trans hgap
  have hex_mem : P.exactSubMinimizer β (w k) (μ k) ∈
      outerCompactSet d w0 μ0 wStar μStar sBar β := by
    rw [outerCompactSet_def, Metric.mem_closedBall, dist_eq_norm, P.exactSubMinimizer_def]
    exact (primal_norm_le_primalDual
      (P.resolventOp β (WithLp.toLp 2 (w k, μ k)) - WithLp.toLp 2 (wStar, μStar))).trans hex_dist
  exact ⟨hpd, hw_mem, hμ_le, hdiff_ex, hex_mem⟩

/-- Explicit $n = 1$, $d = 9$ counterexample (`f = 0`, `c = 0`, `h = 0`, `sBar = 1`, `β = 1`,
`w 1 = ∑ j, single j 1`, `μ 1 = 0`) refuting the literal $\sqrt{n}$ bounds in `lem:tech1`,
`lem:tech2`, and `lem:outloop-bd`. -/
theorem exists_proxALOrbit_not_norm_sub_resolventOp_le_sqrt_clients :
    ∃ (P : ConstrainedFLProblem 9 1 (fun _ ↦ 1))
      (w : ℕ → PrimalSpace 9) (μ : ℕ → DualBlockSpace 1 (fun _ ↦ 1)),
      P.SatisfiesStandingConvex ∧
      P.HasLocallyLipschitzGrads ∧
      P.IsStrongDualPair 0 0 ∧
      P.IsProxALOrbit 0 0 1 1 w μ ∧
      (¬ ∀ k : ℕ,
        ‖WithLp.toLp 2 (w (k + 1), μ (k + 1)) - P.resolventOp 1 (WithLp.toLp 2 (w k, μ k))‖ ≤
          1 * Real.sqrt (1 : ℕ) * outerStepTol 1 k) ∧
      (¬ ∀ k : ℕ,
        ‖WithLp.toLp 2 (w k, μ k) -
            WithLp.toLp 2 ((0 : PrimalSpace 9), (0 : DualBlockSpace 1 (fun _ ↦ 1)))‖ ≤
          outerInitDist (0 : PrimalSpace 9) (0 : DualBlockSpace 1 (fun _ ↦ 1)) 0 0 +
            1 * Real.sqrt (1 : ℕ) * ∑ j ∈ Finset.range k, outerStepTol 1 j) ∧
      (¬ ∀ k : ℕ,
        ‖w k - 0‖ ≤
          outerInitDist (0 : PrimalSpace 9) (0 : DualBlockSpace 1 (fun _ ↦ 1)) 0 0 +
            2 * Real.sqrt (1 : ℕ) * 1 * 1) := by
  let P : ConstrainedFLProblem 9 1 (fun _ ↦ 1) :=
    { f := fun _ _ ↦ 0
      c := fun _ _ ↦ 0
      h := fun _ ↦ 0 }
  let wStar1 : PrimalSpace 9 := ∑ j : Fin 9, EuclideanSpace.single j (1 : ℝ)
  let w : ℕ → PrimalSpace 9 := fun k ↦ if k = 0 then 0 else wStar1
  let μ : ℕ → DualBlockSpace 1 (fun _ ↦ 1) := fun _ ↦ 0
  have hw_coord : ∀ j : Fin 9, wStar1.ofLp j = 1 := fun j ↦ by
    change (∑ j' : Fin 9, (PiLp.single 2 j' (1 : ℝ))).ofLp j = 1
    simp
  have hw_linf : linfNorm wStar1 = 1 := by
    apply le_antisymm
    · rw [linfNorm_le_iff zero_le_one]; intro j; simp [hw_coord j]
    · have hj := linfNorm_apply_le wStar1 0
      simpa [hw_coord 0] using hj
  have hw_norm : ‖wStar1‖ = 3 := by
    have hsq : ‖wStar1‖ ^ 2 = 9 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [hw_coord]
    nlinarith [norm_nonneg wStar1]
  have hP_conv : P.SatisfiesStandingConvex := by
    rw [P.satisfiesStandingConvex_iff]
    refine ⟨fun _ ↦ ⟨convexOn_const 0 convex_univ, contDiff_const⟩,
      fun _ _ ↦ ⟨convexOn_const 0 convex_univ, contDiff_const⟩,
      ⟨fun _ ↦ by simp [P], ⟨0, by simp [P]⟩⟩, continuous_const.lowerSemicontinuous, ?_⟩
    intro p hp q hq a b ha hb hab
    rw [Set.mem_ofPred] at hp hq ⊢
    change (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    change (0 : EReal) ≤ (p.2 : EReal) at hp
    change (0 : EReal) ≤ (q.2 : EReal) at hq
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  have hP_lip : P.HasLocallyLipschitzGrads := by
    rw [P.hasLocallyLipschitzGrads_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hf0 : gradient (P.f i) = 0 := by ext z; simp [P]
      rw [hf0]
      exact (LipschitzWith.const (0 : PrimalSpace 9)).locallyLipschitz
    · have hc0 : fderiv ℝ (P.c i) = 0 := by ext z v; simp [P]
      rw [hc0]
      exact (LipschitzWith.const
        (0 : PrimalSpace 9 →L[ℝ] EuclideanSpace ℝ (Fin 1))).locallyLipschitz
  have hSD : P.IsStrongDualPair 0 0 := by
    rw [P.isStrongDualPair_iff, P.isPrimalOptimal_iff, P.isDualOptimal_iff]
    have hfeas : P.IsFeasible 0 := by
      rw [P.isFeasible_iff]
      exact ⟨by simp [P], fun _ _ ↦ by simp [P]⟩
    have hcost : ∀ z : PrimalSpace 9, P.totalCost z = 0 := fun z ↦ by
      simp [P, totalCost_def, totalObj_def]
    have hdual : ∀ ν : DualBlockSpace 1 (fun _ ↦ 1), P.dualObjective ν = 0 := fun ν ↦ by
      rw [P.dualObjective_def]
      have hconst : (fun z : PrimalSpace 9 ↦ (P.lagrangian z ν : EReal) + P.h z) = fun _ ↦ 0 := by
        ext z
        have htc : P.totalConstraint z = 0 := by ext i j; simp [P, totalConstraint_apply]
        simp [P, lagrangian_def, totalObj_def, htc]
      rw [hconst]
      exact iInf_const
    exact ⟨⟨hfeas, fun z _ ↦ by rw [hcost, hcost]⟩,
      ⟨zero_mem_dualNonnegCone _ _, fun ν _ ↦ by rw [hdual, hdual]⟩, by rw [hcost, hdual]⟩
  have horb : P.IsProxALOrbit 0 0 1 1 w μ := by
    rw [P.isProxALOrbit_iff]
    refine ⟨rfl, rfl, fun k ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨_, _, hh_prop, _, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP_conv
      have hgrad_z : ∀ z : PrimalSpace 9,
          gradient (P.proxALSmooth 1 (w k) (μ k)) z = z - w k := fun z ↦ by
        rw [P.gradient_proxALSmooth hP_conv one_pos (w k) (μ k) z]
        have hf0 : gradient P.totalObj z = 0 := by
          rw [P.gradient_totalObj hP_conv z]
          simp [P]
        have hc0 : P.constraintAdjointMul z
            (posPartM (μ k + (1 : ℝ) • P.totalConstraint z)) = 0 := by
          rw [P.constraintAdjointMul_def]
          simp [P]
        rw [hf0, hc0, zero_add, zero_add, inv_one, one_smul]
      have hsub_mem : w (k + 1) - w k ∈
          TauCeti.subdifferential (innerₗ (PrimalSpace 9))
            (P.proxALSub 1 (w k) (μ k)) (w (k + 1)) := by
        rw [show P.proxALSub 1 (w k) (μ k) =
            fun z ↦ (P.proxALSmooth 1 (w k) (μ k) z : EReal) + P.h z
            from funext (P.proxALSub_def 1 (w k) (μ k)),
          mem_subdifferential_add_coe_iff (convexOn_of_strongConvexOn (by positivity)
            (P.strongConvexOn_proxALSmooth hP_conv one_pos (w k) (μ k)))
            (fun z ↦ (P.hasGradientAt_proxALSmooth hP_conv one_pos
              (w k) (μ k) z).differentiableAt.hasGradientAt)
            hh_prop.ne_bot hh_prop.exists_ne_top hh_conv,
          hgrad_z (w (k + 1)), sub_self]
        exact (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
          (innerₗ (PrimalSpace 9)) hh_prop).mpr (fun _ _ ↦ by simp [P])
      have hnorm_step : linfNorm (0 - (w (k + 1) - w k)) ≤ outerStepTol 1 k := by
        rw [zero_sub, linfNorm_neg, outerStepTol_def]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [w, hw_linf]
        · have hk0 : k ≠ 0 := hk.ne'
          simp only [w, Nat.succ_ne_zero, ↓reduceIte, hk0, sub_self, linfNorm_zero]
          positivity
      exact linfEDist_le_of_mem hsub_mem hnorm_step
    · have htc : P.totalConstraint (w (k + 1)) = 0 := by
        ext i j; simp [P, totalConstraint_apply]
      simp [μ, htc]
  have hres0 : P.resolventOp 1 (WithLp.toLp 2 (w 0, μ 0)) = WithLp.toLp 2 (0, 0) := by
    simpa [w, μ] using P.isFixedPt_resolventOp_of_isStrongDualPair hP_conv hSD one_pos
  have hw1_norm3 : ‖WithLp.toLp 2 (w 1, μ 1) -
      WithLp.toLp 2 ((0 : PrimalSpace 9), (0 : DualBlockSpace 1 (fun _ ↦ 1)))‖ = 3 := by
    have hsq : ‖WithLp.toLp 2 (w 1, μ 1) -
        WithLp.toLp 2 ((0 : PrimalSpace 9), (0 : DualBlockSpace 1 (fun _ ↦ 1)))‖ ^ 2 = 9 := by
      rw [primalDual_norm_sq]
      have h1 : (WithLp.toLp 2 (w 1, μ 1) -
          WithLp.toLp 2 ((0 : PrimalSpace 9), (0 : DualBlockSpace 1 (fun _ ↦ 1)))).ofLp.1 =
          wStar1 := by simp [w]
      have h2 : (WithLp.toLp 2 (w 1, μ 1) -
          WithLp.toLp 2 ((0 : PrimalSpace 9), (0 : DualBlockSpace 1 (fun _ ↦ 1)))).ofLp.2 =
          0 := by simp [μ]
      rw [h1, h2, hw_norm, norm_zero]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (w 1, μ 1) -
      WithLp.toLp 2 ((0 : PrimalSpace 9), (0 : DualBlockSpace 1 (fun _ ↦ 1))))]
  refine ⟨P, w, μ, hP_conv, hP_lip, hSD, horb, ?_, ?_, ?_⟩
  · intro hforall
    have h0 := hforall 0
    rw [hres0, hw1_norm3, outerStepTol_def] at h0
    simp at h0
  · intro hforall
    have h1 := hforall 1
    rw [hw1_norm3, outerInitDist_def] at h1
    simp [outerStepTol_def] at h1
  · intro hforall
    have h1 := hforall 1
    rw [outerInitDist_def] at h1
    have hw1' : ‖w 1 - 0‖ = 3 := by simpa [w, sub_zero] using hw_norm
    rw [hw1'] at h1
    simp at h1
    linarith

end BoundedIteratesAndCounterexample

end ConstrainedFLProblem

section InexactPPAAndComplexityBound

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) :
    ∑ j ∈ s, f j ^ 2 ≤ (∑ j ∈ s, f j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ j ∈ s, f j :=
      Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hrec := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- General Hilbert-space convergence rate for the inexact proximal point algorithm
(`lem:inclusion`, `main.tex:765-794`, Lemma 3 of `[LZ18AL]`), holding for all $K \ge 0$. -/
theorem inexactPPA_min_step_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {zStar : H} (hzStar : (0 : H) ∈ T zStar) {β : ℝ} (hβ : 0 < β)
    {z : ℕ → H} {e : ℕ → ℝ} (he_nn : ∀ k : ℕ, 0 ≤ e k)
    (hstep : ∀ k : ℕ, ‖z (k + 1) - MonotoneOperator.resolvent T β (z k)‖ ≤ e k) (K : ℕ) :
    ∃ k ∈ Finset.Icc K (2 * K),
      ‖z (k + 1) - z k‖ ≤
        Real.sqrt 2 * (‖z 0 - zStar‖ + 2 * ∑ j ∈ Finset.range (2 * K + 1), e j) /
          Real.sqrt ((K : ℝ) + 1) := by
  let J := MonotoneOperator.resolvent T β
  have hfirm : IsFirmlyNonexpansive J := hT.isFirmlyNonexpansive_resolvent hβ
  have hfix : J zStar = zStar := (hT.isFixedPt_resolvent_iff hβ).mpr (by simpa using hzStar)
  have hfirm_at : ∀ k : ℕ,
      ‖z k - J (z k)‖ ^ 2 + ‖J (z k) - zStar‖ ^ 2 ≤ ‖z k - zStar‖ ^ 2 := fun k ↦ by
    have hineq := (isFirmlyNonexpansive_iff.mp hfirm) (z k) zStar
    rw [hfix, sub_self, sub_zero] at hineq
    linarith
  have hJ_le : ∀ k : ℕ, ‖J (z k) - zStar‖ ≤ ‖z k - zStar‖ := fun k ↦ by
    have hsq := hfirm_at k
    nlinarith [sq_nonneg ‖z k - J (z k)‖, norm_nonneg (J (z k) - zStar),
      norm_nonneg (z k - zStar)]
  have hd_sum : ∀ m : ℕ, ‖z m - zStar‖ ≤ ‖z 0 - zStar‖ + ∑ j ∈ Finset.range m, e j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have htri := norm_add_le (z (m + 1) - J (z m)) (J (z m) - zStar)
      rw [sub_add_sub_cancel] at htri
      rw [Finset.sum_range_succ]
      linarith [hstep m, hJ_le m]
  let EK : ℝ := ∑ j ∈ Finset.range K, e j
  let B : ℝ := ∑ j ∈ Finset.Icc K (2 * K), e j
  let E : ℝ := ∑ j ∈ Finset.range (2 * K + 1), e j
  have hE_split : E = EK + B := by
    have hIcc : Finset.Icc K (2 * K) = Finset.Ico K (2 * K + 1) := rfl
    rw [show B = ∑ j ∈ Finset.Ico K (2 * K + 1), e j from by rw [← hIcc],
      Finset.sum_Ico_eq_sub _ (by omega : K ≤ 2 * K + 1)]
    dsimp [E, EK]
    ring
  have hEK_nn : 0 ≤ EK := Finset.sum_nonneg fun j _ ↦ he_nn j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ he_nn j
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun j _ ↦ he_nn j
  let A : ℝ := ‖z 0 - zStar‖ + EK
  have hA_nn : 0 ≤ A := add_nonneg (norm_nonneg _) hEK_nn
  have hd_bound : ∀ k : ℕ, k ≤ 2 * K → ‖J (z k) - zStar‖ ≤ A + B := fun k hk ↦ by
    have hsum_le : ∑ j ∈ Finset.range k, e j ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : k ≤ 2 * K + 1))
        fun j _ _ ↦ he_nn j
    calc ‖J (z k) - zStar‖ ≤ ‖z k - zStar‖ := hJ_le k
      _ ≤ ‖z 0 - zStar‖ + ∑ j ∈ Finset.range k, e j := hd_sum k
      _ ≤ ‖z 0 - zStar‖ + E := add_le_add le_rfl hsum_le
      _ = A + B := by dsimp [A]; rw [hE_split]; ring
  have hs_bound : ∀ k ∈ Finset.Icc K (2 * K),
      ‖z k - J (z k)‖ ^ 2 ≤
        ‖z k - zStar‖ ^ 2 - ‖z (k + 1) - zStar‖ ^ 2 + 2 * (A + B) * e k + e k ^ 2 := by
    intro k hk
    have hk_le : k ≤ 2 * K := (Finset.mem_Icc.mp hk).2
    have hnext : ‖z (k + 1) - zStar‖ ≤ ‖J (z k) - zStar‖ + e k := by
      have htri := norm_add_le (z (k + 1) - J (z k)) (J (z k) - zStar)
      rw [sub_add_sub_cancel] at htri
      linarith [hstep k]
    have hnext_sq : ‖z (k + 1) - zStar‖ ^ 2 ≤
        ‖J (z k) - zStar‖ ^ 2 + 2 * ‖J (z k) - zStar‖ * e k + e k ^ 2 := by
      have h1 : ‖z (k + 1) - zStar‖ ^ 2 ≤ (‖J (z k) - zStar‖ + e k) ^ 2 := by
        nlinarith [norm_nonneg (z (k + 1) - zStar), norm_nonneg (J (z k) - zStar), he_nn k]
      linarith
    have hcross : 2 * ‖J (z k) - zStar‖ * e k ≤ 2 * (A + B) * e k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd_bound k hk_le) zero_le_two) (he_nn k)
    linarith [hfirm_at k]
  have htel : ∑ k ∈ Finset.Icc K (2 * K), (‖z k - zStar‖ ^ 2 - ‖z (k + 1) - zStar‖ ^ 2) =
      ‖z K - zStar‖ ^ 2 - ‖z (2 * K + 1) - zStar‖ ^ 2 := by
    have hIcc : Finset.Icc K (2 * K) = Finset.Ico K (2 * K + 1) := rfl
    rw [hIcc, Finset.sum_Ico_eq_sub _ (by omega : K ≤ 2 * K + 1),
      Finset.sum_range_sub' (fun k ↦ ‖z k - zStar‖ ^ 2) (2 * K + 1),
      Finset.sum_range_sub' (fun k ↦ ‖z k - zStar‖ ^ 2) K]
    ring
  have hs_sum : ∑ k ∈ Finset.Icc K (2 * K), ‖z k - J (z k)‖ ^ 2 ≤
      A ^ 2 + 2 * A * B + 3 * B ^ 2 := by
    have h1 := Finset.sum_le_sum hs_bound
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    rw [htel] at h1
    have hK_sq : ‖z K - zStar‖ ^ 2 ≤ A ^ 2 := by
      have hK := hd_sum K
      nlinarith [norm_nonneg (z K - zStar), hA_nn]
    have hB_sq : ∑ k ∈ Finset.Icc K (2 * K), e k ^ 2 ≤ B ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (Finset.Icc K (2 * K)) fun j _ ↦ he_nn j
    have h2K_nn : 0 ≤ ‖z (2 * K + 1) - zStar‖ ^ 2 := sq_nonneg _
    dsimp [B] at h1 hB_sq ⊢
    linarith
  have hstep_sq : ∀ k : ℕ, ‖z (k + 1) - z k‖ ^ 2 ≤ 2 * ‖z k - J (z k)‖ ^ 2 + 2 * e k ^ 2 := by
    intro k
    have htri : ‖z (k + 1) - z k‖ ≤ ‖z k - J (z k)‖ + e k := by
      have h := norm_add_le (z (k + 1) - J (z k)) (J (z k) - z k)
      rw [sub_add_sub_cancel, norm_sub_rev (J (z k)) (z k)] at h
      linarith [hstep k]
    have hsq : ‖z (k + 1) - z k‖ ^ 2 ≤ (‖z k - J (z k)‖ + e k) ^ 2 := by
      nlinarith [norm_nonneg (z (k + 1) - z k), norm_nonneg (z k - J (z k)), he_nn k]
    have h2ab : (‖z k - J (z k)‖ + e k) ^ 2 ≤ 2 * ‖z k - J (z k)‖ ^ 2 + 2 * e k ^ 2 := by
      nlinarith [sq_nonneg (‖z k - J (z k)‖ - e k)]
    exact hsq.trans h2ab
  have htotal_sq : ∑ k ∈ Finset.Icc K (2 * K), ‖z (k + 1) - z k‖ ^ 2 ≤
      2 * (‖z 0 - zStar‖ + 2 * E) ^ 2 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc K (2 * K)) ↦ hstep_sq k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hB_sq : ∑ k ∈ Finset.Icc K (2 * K), e k ^ 2 ≤ B ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (Finset.Icc K (2 * K)) fun j _ ↦ he_nn j
    have h2AB : 2 * A ^ 2 + 4 * A * B + 8 * B ^ 2 ≤ 2 * (A + 2 * B) ^ 2 := by
      nlinarith [mul_nonneg hA_nn hB_nn]
    have hA2B : A + 2 * B ≤ ‖z 0 - zStar‖ + 2 * E := by
      dsimp [A]; rw [hE_split]; linarith
    have hsq_mono : 2 * (A + 2 * B) ^ 2 ≤ 2 * (‖z 0 - zStar‖ + 2 * E) ^ 2 := by
      nlinarith [hA_nn, hB_nn, hE_nn, norm_nonneg (z 0 - zStar)]
    linarith
  have hne : (Finset.Icc K (2 * K)).Nonempty := ⟨K, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.Icc K (2 * K))
    (fun j ↦ ‖z (j + 1) - z j‖ ^ 2) hne
  have hcard : (Finset.Icc K (2 * K)).card = K + 1 := by
    rw [Nat.card_Icc]; omega
  have hcard_sum : ((K : ℝ) + 1) * ‖z (k + 1) - z k‖ ^ 2 ≤
      ∑ j ∈ Finset.Icc K (2 * K), ‖z (j + 1) - z j‖ ^ 2 := by
    calc ((K : ℝ) + 1) * ‖z (k + 1) - z k‖ ^ 2
        = ((Finset.Icc K (2 * K)).card : ℝ) * ‖z (k + 1) - z k‖ ^ 2 := by
          rw [hcard]; push_cast; ring
      _ = ∑ _j ∈ Finset.Icc K (2 * K), ‖z (k + 1) - z k‖ ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Icc K (2 * K), ‖z (j + 1) - z j‖ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ hk_min j hj
  have hKp1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsqrt_Kp1_pos : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr hKp1_pos
  have hsq_final : ‖z (k + 1) - z k‖ ^ 2 ≤
      (Real.sqrt 2 * (‖z 0 - zStar‖ + 2 * E) / Real.sqrt ((K : ℝ) + 1)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hKp1_pos.le,
      le_div_iff₀ hKp1_pos]
    linarith
  have hRHS_nn : 0 ≤ Real.sqrt 2 * (‖z 0 - zStar‖ + 2 * E) / Real.sqrt ((K : ℝ) + 1) := by
    positivity
  refine ⟨k, hk_mem, ?_⟩
  nlinarith [norm_nonneg (z (k + 1) - z k), hRHS_nn]

/-- Repaired outer iteration-complexity bound $K_{\epsilon_1, \epsilon_2}$
(`\label{def:specific-total-outer}`, `main.tex:791`, with ambient dimension $\sqrt{d}$). -/
noncomputable def outerComplexBound (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β ε₁ ε₂ : ℝ) : ℝ :=
  (sBar + Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) / β) ^ 2 *
    max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2)

/-- Definitional unfolding of `outerComplexBound`. -/
theorem outerComplexBound_def (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) (sBar β ε₁ ε₂ : ℝ) :
    outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ =
      (sBar + Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar +
          4 * Real.sqrt d * sBar * β) / β) ^ 2 *
        max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := (rfl)

end InexactPPAAndComplexityBound

namespace ConstrainedFLProblem

section Complexity

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Quantitative outer iteration complexity of Algorithm 1 (`thm:outer-complex`(a),
`main.tex:310-313, 776-794`, repaired with ambient dimension $\sqrt{d}$ and stopping index
$k \le 2 \lceil K_{\epsilon_1, \epsilon_2} \rceil$). -/
theorem outer_complexity_bound (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ k ∈ Finset.Icc
        (Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂))
        (2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)),
      outerStopCond w μ sBar β ε₁ ε₂ k ∧
      P.IsEpsOptimal ε₁ ε₂ (w (k + 1)) (μ (k + 1)) := by
  let K := Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)
  have hzStar : (0 : PrimalDualSpace d n m) ∈ P.kktOperator (WithLp.toLp 2 (wStar, μStar)) :=
    (P.isKKTPair_iff_zero_mem_kktOperator wStar μStar).mp
      ((P.isKKTPair_iff_isStrongDualPair hP wStar μStar).mpr hSD)
  let z : ℕ → PrimalDualSpace d n m := fun j ↦ WithLp.toLp 2 (w j, μ j)
  let e : ℕ → ℝ := fun j ↦ β * Real.sqrt d * outerStepTol sBar j
  have he_nn : ∀ j : ℕ, 0 ≤ e j := fun j ↦ by
    dsimp [e]; rw [outerStepTol_def]; positivity
  have hstep : ∀ j : ℕ,
      ‖z (j + 1) - MonotoneOperator.resolvent P.kktOperator β (z j)‖ ≤ e j := fun j ↦ by
    simpa only [z, ← P.resolventOp_def β] using
      P.norm_sub_resolventOp_le hP hsBar.le hβ horb j
  obtain ⟨k, hk_mem, hk_norm⟩ :=
    inexactPPA_min_step_norm_le (P.isMaximalMonotone_kktOperator hP) hzStar hβ he_nn hstep K
  have hsum_e : 2 * ∑ j ∈ Finset.range (2 * K + 1), e j ≤ 4 * Real.sqrt d * sBar * β := by
    have hs := sum_outerStepTol_le hsBar.le (2 * K + 1)
    have hcoeff : 0 ≤ 2 * β * Real.sqrt d := by positivity
    calc 2 * ∑ j ∈ Finset.range (2 * K + 1), β * Real.sqrt d * outerStepTol sBar j
        = 2 * β * Real.sqrt d * ∑ j ∈ Finset.range (2 * K + 1), outerStepTol sBar j := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 2 * β * Real.sqrt d * (2 * sBar) := mul_le_mul_of_nonneg_left hs hcoeff
      _ = 4 * Real.sqrt d * sBar * β := by ring
  obtain ⟨hw0, hμ0, _⟩ := (P.isProxALOrbit_iff w0 μ0 sBar β w μ).mp horb
  have hz0 : ‖z 0 - WithLp.toLp 2 (wStar, μStar)‖ = outerInitDist w0 μ0 wStar μStar := by
    rw [outerInitDist_def]; simp [z, hw0, hμ0]
  have hKp1_ge1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hsqrt_Kp1_pos : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hk_step_bd : ‖z (k + 1) - z k‖ ≤
      Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) /
        Real.sqrt ((K : ℝ) + 1) := by
    calc ‖z (k + 1) - z k‖
        ≤ Real.sqrt 2 * (‖z 0 - WithLp.toLp 2 (wStar, μStar)‖ +
            2 * ∑ j ∈ Finset.range (2 * K + 1), e j) / Real.sqrt ((K : ℝ) + 1) := hk_norm
      _ ≤ Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) /
            Real.sqrt ((K : ℝ) + 1) := by
          rw [hz0]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_e) (Real.sqrt_nonneg 2))
            hsqrt_Kp1_pos.le
  have hk_ge_K : K ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hsqrt_le_sq : Real.sqrt ((K : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by
    have hx : Real.sqrt ((K : ℝ) + 1) ≤ (K : ℝ) + 1 := by
      have hsq : (Real.sqrt ((K : ℝ) + 1)) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith [hKp1_ge1]
      nlinarith [Real.sqrt_nonneg ((K : ℝ) + 1), hKp1_ge1]
    have hk_real : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_ge_K
    have hsq2 : (K : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [hKp1_ge1, hk_real]
    exact hx.trans hsq2
  have htau_le : outerStepTol sBar k ≤ sBar / Real.sqrt ((K : ℝ) + 1) := by
    rw [outerStepTol_def]
    exact div_le_div_of_nonneg_left hsBar.le hsqrt_Kp1_pos hsqrt_le_sq
  let A : ℝ := sBar +
    Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) / β
  have hA_pos : 0 < A := by
    have hterm : 0 ≤ Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar +
        4 * Real.sqrt d * sBar * β) / β := by
      have hr : 0 ≤ outerInitDist w0 μ0 wStar μStar := by
        rw [outerInitDist_def]; exact norm_nonneg _
      positivity
    linarith
  have hM_le : outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ ≤ (K : ℝ) + 1 := by
    have hceil := Nat.le_ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)
    linarith
  have hA_eps1 : A / Real.sqrt ((K : ℝ) + 1) ≤ ε₁ := by
    have h1 : (A * ε₁⁻¹) ^ 2 ≤ (K : ℝ) + 1 := by
      calc (A * ε₁⁻¹) ^ 2 = A ^ 2 * ε₁⁻¹ ^ 2 := by ring
        _ ≤ A ^ 2 * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg A)
        _ = outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ := by
            rw [outerComplexBound_def]
        _ ≤ (K : ℝ) + 1 := hM_le
    have h2 : A * ε₁⁻¹ ≤ Real.sqrt ((K : ℝ) + 1) := by
      have hsq : (A * ε₁⁻¹) ^ 2 ≤ (Real.sqrt ((K : ℝ) + 1)) ^ 2 := by
        rwa [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hA_pos.le (inv_nonneg.mpr hε₁.le), hsqrt_Kp1_pos]
    rw [div_le_iff₀ hsqrt_Kp1_pos]
    have h3 := mul_le_mul_of_nonneg_left h2 hε₁.le
    have hcancel : ε₁ * (A * ε₁⁻¹) = A := by field_simp [hε₁.ne']
    linarith
  have hA_eps2 : A / Real.sqrt ((K : ℝ) + 1) ≤ ε₂ := by
    have h1 : (A * ε₂⁻¹) ^ 2 ≤ (K : ℝ) + 1 := by
      calc (A * ε₂⁻¹) ^ 2 = A ^ 2 * ε₂⁻¹ ^ 2 := by ring
        _ ≤ A ^ 2 * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg A)
        _ = outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ := by
            rw [outerComplexBound_def]
        _ ≤ (K : ℝ) + 1 := hM_le
    have h2 : A * ε₂⁻¹ ≤ Real.sqrt ((K : ℝ) + 1) := by
      have hsq : (A * ε₂⁻¹) ^ 2 ≤ (Real.sqrt ((K : ℝ) + 1)) ^ 2 := by
        rwa [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hA_pos.le (inv_nonneg.mpr hε₂.le), hsqrt_Kp1_pos]
    rw [div_le_iff₀ hsqrt_Kp1_pos]
    have h3 := mul_le_mul_of_nonneg_left h2 hε₂.le
    have hcancel : ε₂ * (A * ε₂⁻¹) = A := by field_simp [hε₂.ne']
    linarith
  have hw_diff : linfNorm (w (k + 1) - w k) ≤ ‖z (k + 1) - z k‖ :=
    (linfNorm_le_norm (w (k + 1) - w k)).trans (primal_norm_le_primalDual (z (k + 1) - z k))
  have hμ_diff : linfNormM (μ (k + 1) - μ k) ≤ ‖z (k + 1) - z k‖ :=
    (linfNormM_le_norm (μ (k + 1) - μ k)).trans (dual_norm_le_primalDual (z (k + 1) - z k))
  have hdiv_z : ‖z (k + 1) - z k‖ / β ≤
      (Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) / β) /
        Real.sqrt ((K : ℝ) + 1) := by
    have h1 := div_le_div_of_nonneg_right hk_step_bd hβ.le
    rwa [div_right_comm] at h1
  have hstop1 : linfNorm (w (k + 1) - w k) + β * outerStepTol sBar k ≤ β * ε₁ := by
    have h1 : linfNorm (w (k + 1) - w k) / β + outerStepTol sBar k ≤
        A / Real.sqrt ((K : ℝ) + 1) := by
      calc linfNorm (w (k + 1) - w k) / β + outerStepTol sBar k
          ≤ ‖z (k + 1) - z k‖ / β + sBar / Real.sqrt ((K : ℝ) + 1) :=
            add_le_add (div_le_div_of_nonneg_right hw_diff hβ.le) htau_le
        _ ≤ (Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar +
                4 * Real.sqrt d * sBar * β) / β) /
              Real.sqrt ((K : ℝ) + 1) + sBar / Real.sqrt ((K : ℝ) + 1) :=
            add_le_add hdiv_z le_rfl
        _ = A / Real.sqrt ((K : ℝ) + 1) := by dsimp [A]; ring
    have h2 : linfNorm (w (k + 1) - w k) / β + outerStepTol sBar k ≤ ε₁ := h1.trans hA_eps1
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hmul : β * (linfNorm (w (k + 1) - w k) / β + outerStepTol sBar k) =
        linfNorm (w (k + 1) - w k) + β * outerStepTol sBar k := by
      field_simp [hβ.ne']
    linarith
  have hstop2 : linfNormM (μ (k + 1) - μ k) ≤ β * ε₂ := by
    have h1 : linfNormM (μ (k + 1) - μ k) / β ≤ A / Real.sqrt ((K : ℝ) + 1) := by
      calc linfNormM (μ (k + 1) - μ k) / β
          ≤ ‖z (k + 1) - z k‖ / β := div_le_div_of_nonneg_right hμ_diff hβ.le
        _ ≤ (Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar +
                4 * Real.sqrt d * sBar * β) / β) /
              Real.sqrt ((K : ℝ) + 1) := hdiv_z
        _ ≤ A / Real.sqrt ((K : ℝ) + 1) := by
            refine div_le_div_of_nonneg_right ?_ hsqrt_Kp1_pos.le
            dsimp [A]; linarith [hsBar]
    have h2 : linfNormM (μ (k + 1) - μ k) / β ≤ ε₂ := h1.trans hA_eps2
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hmul : β * (linfNormM (μ (k + 1) - μ k) / β) = linfNormM (μ (k + 1) - μ k) := by
      field_simp [hβ.ne']
    linarith
  have hstop : outerStopCond w μ sBar β ε₁ ε₂ k :=
    (outerStopCond_iff w μ sBar β ε₁ ε₂ k).mpr ⟨hstop1, hstop2⟩
  exact ⟨k, hk_mem, hstop,
    P.isEpsOptimal_of_outerStopCond hP hsBar.le hβ hε₁.le hε₂.le horb hstop⟩

/-- Asymptotic $\mathcal{O}(\max\{\epsilon_1^{-2}, \epsilon_2^{-2}\})$ outer iteration complexity
of Algorithm 1 (`thm:outer-complex`(a), `main.tex:310-313, 776-794`). -/
theorem outer_complexity_bigO (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, ε₁ ∈ Set.Ioo 0 1 → ε₂ ∈ Set.Ioo 0 1 →
      ∃ k : ℕ, (k + 1 : ℝ) ≤ C * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) ∧
        outerStopCond w μ sBar β ε₁ ε₂ k ∧
        P.IsEpsOptimal ε₁ ε₂ (w (k + 1)) (μ (k + 1)) := by
  let A : ℝ := sBar +
    Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) / β
  refine ⟨2 * A ^ 2 + 3, by positivity, fun {ε₁ ε₂} hε₁ hε₂ ↦ ?_⟩
  obtain ⟨k, hk_mem, hstop, hopt⟩ :=
    P.outer_complexity_bound hP hSD hsBar hβ horb hε₁.1 hε₂.1
  have hk_le : k ≤ 2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂) :=
    (Finset.mem_Icc.mp hk_mem).2
  have hM_nn : 0 ≤ outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ := by
    rw [outerComplexBound_def]; positivity
  have hceil_lt : (Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂) : ℝ) <
      outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ + 1 :=
    Nat.ceil_lt_add_one hM_nn
  have hk_real : (k + 1 : ℝ) ≤
      2 * (Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hk_le
  have hmax_ge : 1 ≤ max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := by
    have hinv1 : 1 ≤ ε₁⁻¹ := (one_le_inv₀ hε₁.1).mpr hε₁.2.le
    exact le_trans (by nlinarith) (le_max_left (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2))
  have hk_bound : (k + 1 : ℝ) ≤ (2 * A ^ 2 + 3) * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := by
    have hM_eq : outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ =
        A ^ 2 * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := by
      rw [outerComplexBound_def]
    linarith
  exact ⟨k, hk_bound, hstop, hopt⟩

end Complexity

end ConstrainedFLProblem

end Papers.arxiv_2310_10117
