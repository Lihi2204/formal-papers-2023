module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2306_09659.Defs

import PaperLib.Optimization.GameTheory.NashEquilibrium
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Quasiconvex--Quasiconcave Minimax Duality and Single-Product Applications

This module formalizes the quasiconcave--quasiconvex randomization-proofness theorem for
parametric robust price optimization and its single-product semi-log and log-log applications:

1. **Debreu--Glicksberg--Fan saddle-point theorem and randomization-proofness**: viewing the
   parametric robust price optimization problem on compact convex sets $P$ and $U$ in
   finite-dimensional real normed spaces as a two-player zero-sum game with payoffs
   $g_1(p, u) = R(p, u)$ and $g_2(p, u) = -R(p, u)$, `GameTheory.debreu_glicksberg_fan` yields a
   pure-strategy Nash equilibrium $(p^*, u^*) \in P \times U$, i.e., a saddle point of $R$.
   Combining strong minimax duality at $(p^*, u^*)$ with the weak minimax inequality
   $$Z^*_{\mathrm{RR}} \le \inf_{u \in U} \sup_F \int_P R(p, u)\, \mathrm{d}F(p)
     = \inf_{u \in U} \sup_{p \in P} R(p, u) \le Z^*_{\mathrm{DR}} \le Z^*_{\mathrm{RR}}$$
   establishes $Z^*_{\mathrm{RR}} = Z^*_{\mathrm{DR}}$ directly from joint continuity of $R$,
   quasiconcavity in $p$, and quasiconvexity in $u$ (without assuming quasiconvexity of expected
   revenue $\int_P R(p, u)\, \mathrm{d}F(p)$ in $u$).
2. **Continuity, convexity, and `WeakDual`/Prokhorov minimax bridge**: expected revenue
   $u \mapsto \int_P R(p, u)\, \mathrm{d}F(p)$ is continuous on $U$ whenever $P$ is compact and
   $R$ is jointly continuous on $P \times U$, inherits convexity in $u$ when each $R(p, \cdot)$ is
   convex, and satisfies the probability-measure minimax equality on general topological vector
   spaces when each $u \mapsto \int_P R(p, u)\, \mathrm{d}F(p)$ is quasiconvex on $U$ via
   `WeakDual ℝ (P →ᵇ ℝ)`, Prokhorov compactness, and Sion's minimax theorem.
3. **Single-product semi-log and log-log pricing**: both models satisfy convexity (hence
   quasiconvexity) in the demand parameters and log-concavity (hence quasiconcavity) in price on
   $P \subseteq [0, \infty)$ (respectively $P \subseteq (0, \infty)$ with $\beta < 1$), making
   single-product robust pricing randomization-proof by Theorem 2, together with concrete
   non-degenerate interval witnesses and explicit two-product counterexamples illustrating failure
   of quasiconcavity and log-concavity under sums.

## Main declarations

- `continuousOn_expectedRev`, `convexOn_expectedRev`: continuity and parameter
  convexity of expected revenue on compact price sets.
- `maximinValue_eq_drpoParamValue`, `maximinValue_expectedRev_eq_rrpoParamValue`:
  identification of parametric DRPO and RRPO values with `GameTheory.maximinValue`.
- `rrpoParamValue_eq_minimax_expectedRev`, `rrpoParamValue_eq_minimaxValue`,
  `minimaxValue_eq_drpoParamValue_of_quasiconcaveOn_quasiconvexOn`:
  minimax bridge for probability measures via `WeakDual ℝ (P →ᵇ ℝ)` and Prokhorov compactness,
  and general topological-vector-space minimax-to-DRPO equality.
- `rrpoParamValue_le_minimaxValue`, `randomizationProof_of_exists_saddlePoint`,
  `exists_saddlePoint_of_quasiconcaveOn_quasiconvexOn`,
  `randomizationProof_of_quasiconcaveOn_quasiconvexOn`,
  `randomizationProof_of_quasiconcaveOn_convexOn_param`,
  `quasiconcave_quasiconvex_two_product_witness`,
  `quasiconcave_nonconvex_quasiconvex_witness`:
  Debreu--Glicksberg--Fan saddle-point existence, quasiconcave--quasiconvex
  randomization-proofness theorem (without an integral-quasiconvexity hypothesis),
  infinite-dimensional parameter-convex specialization, and non-degenerate witnesses.
- `concaveOn_log_semiLogRevenue_single`, `quasiconcaveOn_semiLogRevenue_single`,
  `semiLog_single_randomizationProof`, `semiLog_single_concrete_witness`:
  single-product semi-log log-concavity, quasiconcavity, and randomization-proofness.
- `concaveOn_log_logLogRevenue_single`, `quasiconcaveOn_logLogRevenue_single`,
  `logLog_single_randomizationProof`, `logLog_single_concrete_witness`:
  single-product log-log log-concavity, quasiconcavity, and randomization-proofness.
- `not_quasiconcaveOn_add_exp_neg_sq`,
  `not_quasiconcaveOn_semiLogRevenue_two_product`,
  `not_quasiconcaveOn_logLogRevenue_two_product`: failure of quasiconcavity and
  log-concavity for sums and two-product semi-log and log-log revenue functions.

## Source correspondence

Formalizes Section 4.2 (`subsec:benefits_quasiconvexity_quasiconcavity`), Section EC.1.2
(`proof_theorem:quasiconcave_quasiconvex`), and the single-product applications in
`subsec:examples_benefits_quasiconcave_quasiconvex_applications` of `arXiv:2306.09659v2`:

- Quasiconcave--quasiconvex theorem (`theorem:quasiconcave_quasiconvex`) and EC.1.2
  Debreu--Glicksberg--Fan proof chain: `exists_saddlePoint_of_quasiconcaveOn_quasiconvexOn`,
  `rrpoParamValue_le_minimaxValue`, `randomizationProof_of_exists_saddlePoint`,
  `randomizationProof_of_quasiconcaveOn_quasiconvexOn`.
- Single-product semi-log example (Example 5,
  `subsec:examples_benefits_quasiconcave_quasiconvex_applications`):
  `semiLog_single_randomizationProof`, `semiLog_single_concrete_witness`.
- Single-product log-log example (Example 6,
  `subsec:examples_benefits_quasiconcave_quasiconvex_applications`):
  `logLog_single_randomizationProof`, `logLog_single_concrete_witness`.
- Multi-product remark on failure of log-concavity/quasiconcavity under addition:
  `not_quasiconcaveOn_add_exp_neg_sq`,
  `not_quasiconcaveOn_semiLogRevenue_two_product`,
  `not_quasiconcaveOn_logLogRevenue_two_product`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction NNReal

/-! ### Continuity, convexity, and value bridges for expected revenue -/

section ExpectedRevProperties

private lemma quasiconvexOn_congr {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {U : Set E} {f g : E → ℝ} (hf : QuasiconvexOn ℝ U f) (hfg : ∀ u ∈ U, g u = f u) :
    QuasiconvexOn ℝ U g := by
  intro r
  have hset : {u ∈ U | g u ≤ r} = {u ∈ U | f u ≤ r} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hgu⟩
      exact ⟨hu, (hfg u hu) ▸ hgu⟩
    · rintro ⟨hu, hfu⟩
      exact ⟨hu, (hfg u hu).symm ▸ hfu⟩
  rw [hset]
  exact hf r

private lemma quasiconcaveOn_of_concaveOn_log {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf_pos : ∀ x ∈ S, 0 < f x)
    (hlog : ConcaveOn ℝ S (fun x ↦ Real.log (f x))) :
    QuasiconcaveOn ℝ S f := by
  have hqc_exp : QuasiconcaveOn ℝ S (fun x ↦ Real.exp (Real.log (f x))) :=
    hlog.quasiconcaveOn.monotone_comp (g := Real.exp) Real.exp_monotone
  intro r
  have hset : {x ∈ S | r ≤ f x} = {x ∈ S | r ≤ Real.exp (Real.log (f x))} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, (Real.exp_log (hf_pos x hx)).symm ▸ hfx⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, (Real.exp_log (hf_pos x hx)) ▸ hfx⟩
  rw [hset]
  exact hqc_exp r

/-- When `P` is compact and `R` is jointly continuous on `P ×ˢ U`, expected revenue
$u \mapsto \int_P R(p, u)\, \mathrm{d}F(p)$ is continuous on `U` for every probability measure `F`
on `P`. -/
theorem continuousOn_expectedRev {E Θ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace Θ] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_comp : IsCompact P) (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (F : ProbabilityMeasure P) :
    ContinuousOn (fun u ↦ expectedRev F (fun p ↦ R p u)) U := by
  have hP_cs : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
  have hg_cont : Continuous (fun q : P × U ↦ R q.1.1 q.2.1) :=
    hcont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun q ↦ ⟨q.1.2, q.2.2⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let S : Set (P × U) := {q : P × U | |R q.1.1 q.2.1 - R q.1.1 u₀.1| < ε / 2}
  have hS_open : IsOpen S := by
    have hdiff : Continuous (fun q : P × U ↦ |R q.1.1 q.2.1 - R q.1.1 u₀.1|) :=
      (hg_cont.sub (hg_cont.comp (continuous_fst.prodMk continuous_const))).abs
    exact isOpen_lt hdiff continuous_const
  have hS_sub : (Set.univ : Set P) ×ˢ ({u₀} : Set U) ⊆ S := by
    rintro ⟨p, u⟩ ⟨-, hu⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simp [S, hε]
  obtain ⟨W, V, -, hV_open, hW_sub, hu₀_V, hWV⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (Set.univ : Set P)) isCompact_singleton
      hS_open hS_sub
  filter_upwards [hV_open.mem_nhds (hu₀_V rfl)] with u huV
  have hint_u : Integrable (fun p : P ↦ R p.1 u.1) (F : Measure P) :=
    (hg_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_u₀ : Integrable (fun p : P ↦ R p.1 u₀.1) (F : Measure P) :=
    (hg_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  dsimp only [Set.domRestrict]
  rw [Real.dist_eq, expectedRev_def, expectedRev_def, ← integral_sub hint_u hint_u₀]
  have hle : ‖∫ p : P, (R p.1 u.1 - R p.1 u₀.1) ∂(F : Measure P)‖ ≤
      (ε / 2) * (F : Measure P).real Set.univ := by
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun p ↦ ?_)
    have hpq : (p, u) ∈ W ×ˢ V := ⟨hW_sub (Set.mem_univ p), huV⟩
    exact (hWV hpq).le
  rw [probReal_univ, mul_one] at hle
  exact hle.trans_lt (half_lt_self hε)

/-- When `P` is compact, `U` is convex, `R(·, u)` is continuous on `P` for each `u ∈ U`, and
`R(p, ·)` is convex on `U` for each `p ∈ P`, expected revenue
$u \mapsto \int_P R(p, u)\, \mathrm{d}F(p)$ is convex on `U` for every probability measure `F`
on `P`. -/
theorem convexOn_expectedRev {E Θ : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [AddCommGroup Θ] [Module ℝ Θ] {P : Set E} {U : Set Θ}
    {R : E → Θ → ℝ} (hP_comp : IsCompact P) (hU_conv : Convex ℝ U)
    (hcont_p : ∀ u ∈ U, ContinuousOn (fun p ↦ R p u) P)
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (fun u ↦ R p u)) (F : ProbabilityMeasure P) :
    ConvexOn ℝ U (fun u ↦ expectedRev F (fun p ↦ R p u)) := by
  have hP_cs : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
  refine ⟨hU_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hw : a • u + b • v ∈ U := hU_conv hu hv ha hb hab
  have hint : ∀ w ∈ U, Integrable (fun p : P ↦ R p.1 w) (F : Measure P) := fun w hw' ↦
    (hcont_p w hw').domRestrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_u := hint u hu
  have hint_v := hint v hv
  have hint_w := hint (a • u + b • v) hw
  have hpt : ∀ p : P, R p.1 (a • u + b • v) ≤ a * R p.1 u + b * R p.1 v := fun p ↦
    (hconv p.1 p.2).2 hu hv ha hb hab
  calc
    expectedRev F (fun p ↦ R p (a • u + b • v))
      = ∫ p : P, R p.1 (a • u + b • v) ∂(F : Measure P) := expectedRev_def _ _
    _ ≤ ∫ p : P, (a * R p.1 u + b * R p.1 v) ∂(F : Measure P) :=
        integral_mono hint_w ((hint_u.const_mul a).add (hint_v.const_mul b)) hpt
    _ = a * (∫ p : P, R p.1 u ∂(F : Measure P)) + b * (∫ p : P, R p.1 v ∂(F : Measure P)) := by
        rw [integral_add (hint_u.const_mul a) (hint_v.const_mul b),
          integral_const_mul, integral_const_mul]
    _ = a • expectedRev F (fun p ↦ R p u) + b • expectedRev F (fun p ↦ R p v) := by
        rw [expectedRev_def, expectedRev_def, smul_eq_mul, smul_eq_mul]

/-- The deterministic robust price optimization value `drpoParamValue P U R` coincides with the
game-theoretic maximin value `GameTheory.maximinValue U P (fun u p ↦ R p u)`. -/
theorem maximinValue_eq_drpoParamValue {E Θ : Type*} (P : Set E) (U : Set Θ)
    (R : E → Θ → ℝ) :
    GameTheory.maximinValue U P (fun u p ↦ R p u) = drpoParamValue P U R := by
  rw [GameTheory.maximinValue_def, drpoParamValue_def]

/-- The randomized robust price optimization value `rrpoParamValue P U R` coincides with the
game-theoretic maximin value over all probability measures on `P`. -/
theorem maximinValue_expectedRev_eq_rrpoParamValue {E Θ : Type*} [MeasurableSpace E]
    (P : Set E) (U : Set Θ) (R : E → Θ → ℝ) :
    GameTheory.maximinValue U (Set.univ : Set (ProbabilityMeasure P))
      (fun u F ↦ expectedRev F (fun p ↦ R p u)) = rrpoParamValue P U R := by
  rw [GameTheory.maximinValue_def, rrpoParamValue_def]

end ExpectedRevProperties

/-! ### Minimax bridge for probability measures via `WeakDual` -/

section MinimaxBridge

/-- **Minimax bridge for probability measures**: when $P$ and $U$ are nonempty compact sets,
$R$ is jointly continuous on $P \times U$, and $\int_P R(p, u)\, \mathrm{d}F(p)$ is quasiconvex
in $u \in U$ for every Borel probability measure $F$ on $P$, embedding $\mathcal{P}(P)$ into
`WeakDual ℝ (P →ᵇ ℝ)` and applying Sion's minimax theorem yields
$$Z^*_{\mathrm{RR}} = \inf_{u \in U} \sup_{F} \int_P R(p, u)\, \mathrm{d}F(p).$$ -/
theorem rrpoParamValue_eq_minimax_expectedRev
    {E Θ : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
    [IsTopologicalAddGroup Θ] [ContinuousSMul ℝ Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (hqconv_F : ∀ F : ProbabilityMeasure P,
      QuasiconvexOn ℝ U (fun u ↦ expectedRev F (fun p ↦ R p u))) :
    rrpoParamValue P U R =
      GameTheory.minimaxValue U (Set.univ : Set (ProbabilityMeasure P))
        (fun u F ↦ expectedRev F (fun p ↦ R p u)) := by
  classical
  have hP_cs : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
  let revBCF (u : Θ) : P →ᵇ ℝ :=
    if hu : u ∈ U then
      BoundedContinuousFunction.mkOfCompact
        ⟨fun p : P ↦ R p.1 u,
          hcont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
            fun p ↦ ⟨p.2, hu⟩⟩
    else 0
  let K : Set (WeakDual ℝ (P →ᵇ ℝ)) := Set.range (ProbabilityMeasure.toWeakDualBCF (Ω := P))
  let L : Θ → WeakDual ℝ (P →ᵇ ℝ) → ℝ := fun u φ ↦ φ (revBCF u)
  have hL_eval : ∀ (F : ProbabilityMeasure P) {u : Θ}, u ∈ U →
      L u F.toWeakDualBCF = expectedRev F (fun p ↦ R p u) := by
    intro F u hu
    dsimp only [L]
    rw [ProbabilityMeasure.toWeakDualBCF_apply, expectedRev_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [revBCF, hu]
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hK_ne : K.Nonempty :=
    ⟨(diracProb ⟨p₀, hp₀⟩).toWeakDualBCF, ⟨diracProb ⟨p₀, hp₀⟩, rfl⟩⟩
  have hK_comp : IsCompact K := by
    dsimp only [K]
    rw [← Set.image_univ]
    exact isCompact_univ.image continuous_toWeakDualBCF
  have hK_conv : Convex ℝ K := by
    dsimp only [K]
    rw [← Set.image_univ]
    refine convex_image_toWeakDualBCF_of_convex_toMeasure ?_
    rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ a b _ _ hab
    have hprob : IsProbabilityMeasure (a • (μ₁ : Measure P) + b • (μ₂ : Measure P)) := ⟨by
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
    exact ⟨⟨a • (μ₁ : Measure P) + b • (μ₂ : Measure P), hprob⟩, Set.mem_univ _, rfl⟩
  have hcont_L : ∀ φ ∈ K, ContinuousOn (fun u ↦ L u φ) U := by
    rintro _ ⟨F, rfl⟩
    exact (continuousOn_expectedRev hP_comp hcont F).congr fun u hu ↦ hL_eval F hu
  have hbdd_below : ∀ φ ∈ K, BddBelow ((fun u ↦ L u φ) '' U) := fun φ hφ ↦
    (hU_comp.image_of_continuousOn (hcont_L φ hφ)).bddBelow
  have hlsc : ∀ φ ∈ K, LowerSemicontinuousOn (fun u ↦ L u φ) U := fun φ hφ ↦
    (hcont_L φ hφ).lowerSemicontinuousOn
  have hqconv : ∀ φ ∈ K, QuasiconvexOn ℝ U (fun u ↦ L u φ) := by
    rintro _ ⟨F, rfl⟩
    exact quasiconvexOn_congr (hqconv_F F) fun u hu ↦ hL_eval F hu
  have husc : ∀ u ∈ U, UpperSemicontinuousOn (fun φ ↦ L u φ) K := fun u _ ↦
    (WeakDual.eval_continuous (revBCF u)).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ K (fun φ ↦ L u φ) := by
    intro u _
    have hconc : ConcaveOn ℝ K (fun φ ↦ L u φ) := by
      refine ⟨hK_conv, fun φ₁ _ φ₂ _ a b _ _ _ ↦ ?_⟩
      dsimp only [L]
      exact le_rfl
    exact hconc.quasiconcaveOn
  have hsion := Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn
    hU_ne hK_ne hK_comp hbdd_below hlsc hqconv husc hqconc
  have hLHS : rrpoParamValue P U R = GameTheory.maximinValue U K L := by
    rw [← maximinValue_expectedRev_eq_rrpoParamValue, GameTheory.maximinValue_def,
      GameTheory.maximinValue_def]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, K, Set.mem_range]
    constructor
    · rintro ⟨F, rfl⟩
      refine ⟨F.toWeakDualBCF, ⟨F, rfl⟩, ?_⟩
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, (hL_eval F hu).symm⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, hL_eval F hu⟩
    · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
      refine ⟨F, ?_⟩
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, hL_eval F hu⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, (hL_eval F hu).symm⟩
  have hslice_eq : ∀ u ∈ U, (fun φ ↦ L u φ) '' K =
      (fun F : ProbabilityMeasure P ↦ expectedRev F (fun p ↦ R p u)) '' Set.univ := by
    intro u hu
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, K, Set.mem_range]
    exact ⟨fun ⟨_, ⟨F, rfl⟩, h⟩ ↦ ⟨F, (hL_eval F hu) ▸ h⟩,
      fun ⟨F, h⟩ ↦ ⟨F.toWeakDualBCF, ⟨F, rfl⟩, (hL_eval F hu).symm ▸ h⟩⟩
  have hRHS : GameTheory.minimaxValue U K L =
      GameTheory.minimaxValue U (Set.univ : Set (ProbabilityMeasure P))
        (fun u F ↦ expectedRev F (fun p ↦ R p u)) := by
    rw [GameTheory.minimaxValue_def, GameTheory.minimaxValue_def]
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, congrArg sSup (hslice_eq u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, congrArg sSup (hslice_eq u hu)⟩
  exact hLHS.trans (hsion.trans hRHS)

/-- **Reduction of RRPO to minimax over deterministic prices**: under the hypotheses of
`rrpoParamValue_eq_minimax_expectedRev`, replacing the inner supremum over probability measures
with the supremum over deterministic prices `P` yields
$$Z^*_{\mathrm{RR}} = \inf_{u \in U} \sup_{p \in P} R(p, u).$$ -/
theorem rrpoParamValue_eq_minimaxValue
    {E Θ : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
    [IsTopologicalAddGroup Θ] [ContinuousSMul ℝ Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (hqconv_F : ∀ F : ProbabilityMeasure P,
      QuasiconvexOn ℝ U (fun u ↦ expectedRev F (fun p ↦ R p u))) :
    rrpoParamValue P U R = GameTheory.minimaxValue U P (fun u p ↦ R p u) := by
  rw [rrpoParamValue_eq_minimax_expectedRev hP_ne hP_comp hU_ne hU_comp hcont hqconv_F,
    GameTheory.minimaxValue_def, GameTheory.minimaxValue_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hcont_u : ContinuousOn (fun p ↦ R p u) P :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, hu⟩
    exact (sSup_expectedRev_eq_sSup hP_ne hP_comp hcont_u).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hcont_u : ContinuousOn (fun p ↦ R p u) P :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, hu⟩
    exact sSup_expectedRev_eq_sSup hP_ne hP_comp hcont_u

end MinimaxBridge

/-! ### Quasiconcave--quasiconvex randomization-proofness theorem -/

section QuasiconcaveQuasiconvexTheorem

/-- **Minimax-to-DRPO duality step**: when $P \subseteq E$ and $U \subseteq \Theta$ are nonempty
compact subsets of real topological vector spaces, $R : E \to \Theta \to \mathbb{R}$ is jointly
continuous on $P \times U$, $p \mapsto R(p, u)$ is quasiconcave on $P$ for every $u \in U$, and
$u \mapsto R(p, u)$ is quasiconvex on $U$ for every $p \in P$, Sion's minimax theorem gives
$\inf_{u \in U} \sup_{p \in P} R(p, u) = Z^*_{\mathrm{DR}}$. -/
theorem minimaxValue_eq_drpoParamValue_of_quasiconcaveOn_quasiconvexOn
    {E Θ : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
    [IsTopologicalAddGroup Θ] [ContinuousSMul ℝ Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ P (fun p ↦ R p u))
    (hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U (fun u ↦ R p u)) :
    GameTheory.minimaxValue U P (fun u p ↦ R p u) = drpoParamValue P U R := by
  have hbdd_below : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U) := by
    intro p hp
    have hcont_p : ContinuousOn (fun u ↦ R p u) U :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hp, hu⟩
    exact (hU_comp.image_of_continuousOn hcont_p).bddBelow
  have hlsc : ∀ p ∈ P, LowerSemicontinuousOn (fun u ↦ R p u) U := fun p hp ↦
    (hcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu ↦ ⟨hp, hu⟩).lowerSemicontinuousOn
  have husc : ∀ u ∈ U, UpperSemicontinuousOn (fun p ↦ R p u) P := fun u hu ↦
    (hcont.comp (continuousOn_id.prodMk continuousOn_const)
      fun p hp ↦ ⟨hp, hu⟩).upperSemicontinuousOn
  have hsion₂ : GameTheory.maximinValue U P (fun u p ↦ R p u) =
      GameTheory.minimaxValue U P (fun u p ↦ R p u) :=
    Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn
      hU_ne hP_ne hP_comp hbdd_below hlsc hqconv husc hqconc
  rw [← hsion₂, maximinValue_eq_drpoParamValue]

/-- **Weak minimax upper bound for parametric RRPO**: on nonempty compact sets $P$ and $U$ with
jointly continuous revenue $R$ on $P \times U$,
$$Z^*_{\mathrm{RR}} \le \inf_{u \in U} \sup_F \int_P R(p, u)\, \mathrm{d}F(p)
  = \inf_{u \in U} \sup_{p \in P} R(p, u),$$
requiring no convexity or quasiconvexity hypothesis on expected revenue. -/
theorem rrpoParamValue_le_minimaxValue
    {E Θ : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U)) :
    rrpoParamValue P U R ≤ GameTheory.minimaxValue U P (fun u p ↦ R p u) := by
  have hP_cs : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hF_ne : (Set.univ : Set (ProbabilityMeasure P)).Nonempty :=
    ⟨diracProb ⟨p₀, hp₀⟩, Set.mem_univ _⟩
  have hbdd_below : ∀ F ∈ (Set.univ : Set (ProbabilityMeasure P)),
      BddBelow ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U) := fun F _ ↦
    (hU_comp.image_of_continuousOn (continuousOn_expectedRev hP_comp hcont F)).bddBelow
  have hbdd_above : ∀ u ∈ U,
      BddAbove ((fun F : ProbabilityMeasure P ↦ expectedRev F (fun p ↦ R p u)) '' Set.univ) := by
    intro u hu
    have hcont_u : ContinuousOn (fun p ↦ R p u) P :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, hu⟩
    have hBdd_u : BddAbove ((fun p ↦ R p u) '' P) :=
      (hP_comp.image_of_continuousOn hcont_u).bddAbove
    refine ⟨sSup ((fun p ↦ R p u) '' P), ?_⟩
    rintro _ ⟨F, _, rfl⟩
    exact expectedRev_le_sSup F hBdd_u
      (hcont_u.domRestrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hweak : rrpoParamValue P U R ≤
      GameTheory.minimaxValue U (Set.univ : Set (ProbabilityMeasure P))
        (fun u F ↦ expectedRev F (fun p ↦ R p u)) := by
    rw [← maximinValue_expectedRev_eq_rrpoParamValue]
    exact GameTheory.maximinValue_le_minimaxValue hU_ne hF_ne hbdd_below hbdd_above
  have hminimax_eq :
      GameTheory.minimaxValue U (Set.univ : Set (ProbabilityMeasure P))
        (fun u F ↦ expectedRev F (fun p ↦ R p u)) =
      GameTheory.minimaxValue U P (fun u p ↦ R p u) := by
    rw [GameTheory.minimaxValue_def, GameTheory.minimaxValue_def]
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hcont_u : ContinuousOn (fun p ↦ R p u) P :=
        hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, hu⟩
      exact ⟨u, hu, (sSup_expectedRev_eq_sSup ⟨p₀, hp₀⟩ hP_comp hcont_u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      have hcont_u : ContinuousOn (fun p ↦ R p u) P :=
        hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, hu⟩
      exact ⟨u, hu, sSup_expectedRev_eq_sSup ⟨p₀, hp₀⟩ hP_comp hcont_u⟩
  exact hweak.trans_eq hminimax_eq

/-- **Randomization-proofness from a saddle point**: if $P$ and $U$ are compact, $R$ is jointly
continuous on $P \times U$, and $(p^*, u^*) \in P \times U$ is a saddle point satisfying
$R(p, u^*) \le R(p^*, u^*) \le R(p^*, u)$ for all $p \in P$ and $u \in U$, then
$Z^*_{\mathrm{RR}} = Z^*_{\mathrm{DR}}$. -/
theorem randomizationProof_of_exists_saddlePoint
    {E Θ : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_comp : IsCompact P) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    {pStar : E} {uStar : Θ} (hpStar : pStar ∈ P) (huStar : uStar ∈ U)
    (hle_p : ∀ p ∈ P, R p uStar ≤ R pStar uStar)
    (hle_u : ∀ u ∈ U, R pStar uStar ≤ R pStar u) :
    IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  have hP_cs : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
  have hsaddle : IsSaddlePointOn U P (fun u p ↦ R p u) uStar pStar :=
    fun u hu p hp ↦ (hle_p p hp).trans (hle_u u hu)
  have hcont_swap : ContinuousOn (Function.uncurry (fun u p ↦ R p u)) (U ×ˢ P) :=
    hcont.comp continuous_swap.continuousOn fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨hmaximin, hminimax⟩ :=
    GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
      hU_comp hP_comp hcont_swap huStar hpStar hsaddle
  have hrr_le_dr : rrpoParamValue P U R ≤ drpoParamValue P U R := by
    calc
      rrpoParamValue P U R
        ≤ GameTheory.minimaxValue U P (fun u p ↦ R p u) :=
          rrpoParamValue_le_minimaxValue ⟨pStar, hpStar⟩ hP_comp ⟨uStar, huStar⟩ hU_comp hcont
      _ = R pStar uStar := hminimax.symm
      _ = GameTheory.maximinValue U P (fun u p ↦ R p u) := hmaximin.symm
      _ = drpoParamValue P U R := maximinValue_eq_drpoParamValue P U R
  have hBddAbove : BddAbove ((fun F : ProbabilityMeasure P ↦
      sInf ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) '' Set.univ) := by
    refine ⟨R pStar uStar, ?_⟩
    rintro _ ⟨F, _, rfl⟩
    have hbdd_F : BddBelow ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U) :=
      (hU_comp.image_of_continuousOn (continuousOn_expectedRev hP_comp hcont F)).bddBelow
    have hcont_uStar : ContinuousOn (fun p ↦ R p uStar) P :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, huStar⟩
    have hInt : Integrable (fun p : P ↦ R p.1 uStar) (F : Measure P) :=
      hcont_uStar.domRestrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hexp_le : expectedRev F (fun p ↦ R p uStar) ≤ R pStar uStar := by
      rw [expectedRev_def]
      calc
        ∫ p : P, R p.1 uStar ∂(F : Measure P)
          ≤ ∫ _ : P, R pStar uStar ∂(F : Measure P) :=
            integral_mono hInt (integrable_const _) fun p ↦ hle_p p.1 p.2
        _ = R pStar uStar := by rw [integral_const, probReal_univ, one_smul]
    exact (csInf_le hbdd_F ⟨uStar, huStar, rfl⟩).trans hexp_le
  have hdr_le_rr : drpoParamValue P U R ≤ rrpoParamValue P U R :=
    drpoParamValue_le_rrpoParamValue ⟨pStar, hpStar⟩ hBddAbove
  exact le_antisymm hrr_le_dr hdr_le_rr

universe u

private def TwoPlayerSpace (E Θ : Type u) : Bool → Type u
  | false => E
  | true => Θ

private instance instNormedAddCommGroupTwoPlayerSpace {E Θ : Type u}
    [NormedAddCommGroup E] [NormedAddCommGroup Θ] (b : Bool) :
    NormedAddCommGroup (TwoPlayerSpace E Θ b) :=
  match b with
  | false => inferInstanceAs (NormedAddCommGroup E)
  | true => inferInstanceAs (NormedAddCommGroup Θ)

private instance instNormedSpaceTwoPlayerSpace {E Θ : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (b : Bool) :
    NormedSpace ℝ (TwoPlayerSpace E Θ b) :=
  match b with
  | false => inferInstanceAs (NormedSpace ℝ E)
  | true => inferInstanceAs (NormedSpace ℝ Θ)

private instance instFiniteDimensionalTwoPlayerSpace {E Θ : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] (b : Bool) :
    FiniteDimensional ℝ (TwoPlayerSpace E Θ b) :=
  match b with
  | false => inferInstanceAs (FiniteDimensional ℝ E)
  | true => inferInstanceAs (FiniteDimensional ℝ Θ)

/-- **Pure-strategy saddle-point existence via Debreu--Glicksberg--Fan**: on nonempty compact
subsets $P \subseteq E$ and $U \subseteq \Theta$ of finite-dimensional real normed spaces (with
convexity bundled into the quasiconcavity and quasiconvexity hypotheses), if $R$ is jointly
continuous on $P \times U$, quasiconcave in $p \in P$ for each $u \in U$, and quasiconvex in
$u \in U$ for each $p \in P$, then the two-player zero-sum game with payoffs $g_1(p, u) = R(p, u)$
and $g_2(p, u) = -R(p, u)$ admits a pure-strategy Nash equilibrium $(p^*, u^*) \in P \times U$,
which is a saddle point of $R$. -/
theorem exists_saddlePoint_of_quasiconcaveOn_quasiconvexOn
    {E Θ : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ P (fun p ↦ R p u))
    (hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U (fun u ↦ R p u)) :
    ∃ pStar ∈ P, ∃ uStar ∈ U,
      (∀ p ∈ P, R p uStar ≤ R pStar uStar) ∧ (∀ u ∈ U, R pStar uStar ≤ R pStar u) := by
  let S : ∀ b : Bool, Set (TwoPlayerSpace E Θ b) := fun b ↦ match b with
    | false => P
    | true => U
  let g : Bool → (∀ j : Bool, TwoPlayerSpace E Θ j) → ℝ := fun b x ↦ match b with
    | false => R (x false) (x true)
    | true => -R (x false) (x true)
  have hne : ∀ b : Bool, (S b).Nonempty := by
    intro b
    cases b
    · exact hP_ne
    · exact hU_ne
  have hcomp : ∀ b : Bool, IsCompact (S b) := by
    intro b
    cases b
    · exact hP_comp
    · exact hU_comp
  have hcont_pair : Continuous
      (fun x : ∀ j : Bool, TwoPlayerSpace E Θ j ↦ (x false, x true)) :=
    (continuous_apply (false : Bool)).prodMk (continuous_apply (true : Bool))
  have hmaps : Set.MapsTo (fun x : ∀ j : Bool, TwoPlayerSpace E Θ j ↦ (x false, x true))
      (Set.pi Set.univ S) (P ×ˢ U) :=
    fun x hx ↦ ⟨hx false (Set.mem_univ _), hx true (Set.mem_univ _)⟩
  have hcont_g : ∀ b : Bool, ContinuousOn (g b) (Set.pi Set.univ S) := by
    intro b
    cases b
    · exact hcont.comp hcont_pair.continuousOn hmaps
    · exact (hcont.comp hcont_pair.continuousOn hmaps).neg
  have hqc_g : ∀ b : Bool, ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S b) (fun y ↦ g b (Function.update x b y)) := by
    intro b x hx
    cases b
    · have hfun : (fun y : TwoPlayerSpace E Θ false ↦ g false (Function.update x false y)) =
          fun p : E ↦ R p (x true) := by
        funext p
        dsimp only [g]
        rw [Function.update_self, Function.update_of_ne (by decide : (true : Bool) ≠ false)]
      rw [hfun]
      exact hqconc (x true) (hx true (Set.mem_univ _))
    · have hfun : (fun y : TwoPlayerSpace E Θ true ↦ g true (Function.update x true y)) =
          fun u : Θ ↦ -R (x false) u := by
        funext u
        dsimp only [g]
        rw [Function.update_of_ne (by decide : (false : Bool) ≠ true), Function.update_self]
      rw [hfun]
      exact (hqconv (x false) (hx false (Set.mem_univ _))).antitone_comp
        fun _ _ hab ↦ neg_le_neg hab
  obtain ⟨⟨xStar, hxStar⟩, -⟩ :=
    GameTheory.debreu_glicksberg_fan hne hcomp hcont_g hqc_g
  refine ⟨xStar false, hxStar.mem false, xStar true, hxStar.mem true, ?_, ?_⟩
  · intro p hp
    let p' : TwoPlayerSpace E Θ false := p
    have hle := hxStar.le (i := false) (y := p') hp
    dsimp only [g] at hle
    rwa [Function.update_self, Function.update_of_ne (by decide : (true : Bool) ≠ false)] at hle
  · intro u hu
    let u' : TwoPlayerSpace E Θ true := u
    have hle := hxStar.le (i := true) (y := u') hu
    dsimp only [g] at hle
    rw [Function.update_of_ne (by decide : (false : Bool) ≠ true), Function.update_self] at hle
    exact neg_le_neg_iff.mp hle

/-- **Quasiconcave--quasiconvex randomization-proofness theorem**: let $P \subseteq E$ and
$U \subseteq \Theta$ be nonempty compact subsets of finite-dimensional real normed spaces (where
$E$ is Borel measurable; convexity of $P$ and $U$ is bundled into the quasiconcavity and
quasiconvexity hypotheses), and let $R : E \to \Theta \to \mathbb{R}$ be jointly continuous on
$P \times U$. Suppose that:
1. $p \mapsto R(p, u)$ is quasiconcave on $P$ for every $u \in U$;
2. $u \mapsto R(p, u)$ is quasiconvex on $U$ for every $p \in P$.
Then the parametric robust price optimization problem is randomization-proof:
$Z^*_{\mathrm{RR}} = Z^*_{\mathrm{DR}}$, proved via Debreu--Glicksberg--Fan pure-strategy Nash
equilibrium existence without any quasiconvexity assumption on expected revenue. -/
theorem randomizationProof_of_quasiconcaveOn_quasiconvexOn
    {E Θ : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ P (fun p ↦ R p u))
    (hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U (fun u ↦ R p u)) :
    IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  obtain ⟨pStar, hpStar, uStar, huStar, hle_p, hle_u⟩ :=
    exists_saddlePoint_of_quasiconcaveOn_quasiconvexOn
      hP_ne hP_comp hU_ne hU_comp hcont hqconc hqconv
  exact randomizationProof_of_exists_saddlePoint hP_comp hU_comp hcont hpStar huStar hle_p hle_u

/-- **Quasiconcave--convex specialization of randomization-proofness on general topological vector
spaces**: when $P \subseteq E$ and $U \subseteq \Theta$ are nonempty compact sets in real
topological vector spaces, $R$ is jointly continuous on $P \times U$, $p \mapsto R(p, u)$ is
quasiconcave on $P$ for every $u \in U$, and $u \mapsto R(p, u)$ is convex on $U$ for every
$p \in P$, the problem is randomization-proof. -/
theorem randomizationProof_of_quasiconcaveOn_convexOn_param
    {E Θ : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
    [IsTopologicalAddGroup Θ] [ContinuousSMul ℝ Θ]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun q : E × Θ ↦ R q.1 q.2) (P ×ˢ U))
    (hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ P (fun p ↦ R p u))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (fun u ↦ R p u)) :
    IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hU_conv : Convex ℝ U := (hconv p₀ hp₀).1
  have hcont_p : ∀ u ∈ U, ContinuousOn (fun p ↦ R p u) P := fun u hu ↦
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ ⟨hp, hu⟩
  rw [isRandomizationProof_iff,
    rrpoParamValue_eq_minimaxValue ⟨p₀, hp₀⟩ hP_comp hU_ne hU_comp hcont
      (fun F ↦ (convexOn_expectedRev hP_comp hU_conv hcont_p hconv F).quasiconvexOn)]
  exact minimaxValue_eq_drpoParamValue_of_quasiconcaveOn_quasiconvexOn
    ⟨p₀, hp₀⟩ hP_comp hU_ne hU_comp hcont hqconc fun p hp ↦ (hconv p hp).quasiconvexOn

/-- **Concrete non-degenerate two-product witness** for
`randomizationProof_of_quasiconcaveOn_quasiconvexOn` on `P = [1, 2]^2` and `U = [1, 2]^2` with the
strictly positive concave-in-`p`, convex-in-`u` payoff
$R(p, u) = (10 - p_0^2) u_0 + (10 - p_1^2) u_1$. -/
theorem quasiconcave_quasiconvex_two_product_witness :
    let P : Set (Fin 2 → ℝ) :=
      Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ))
    let U : Set (Fin 2 → ℝ) :=
      Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ))
    let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      fun p u ↦ (10 - (p 0) ^ 2) * u 0 + (10 - (p 1) ^ 2) * u 1
    (∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂) ∧ (∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂) ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 < R p u) ∧
      IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  intro P U R
  have hp1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ P := ⟨le_rfl, fun _ ↦ by norm_num⟩
  have hp2 : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ P := ⟨fun _ ↦ by norm_num, le_rfl⟩
  have hu1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ U := ⟨le_rfl, fun _ ↦ by norm_num⟩
  have hu2 : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ U := ⟨fun _ ↦ by norm_num, le_rfl⟩
  have hcont : ContinuousOn (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ R q.1 q.2) (P ×ˢ U) := by
    refine Continuous.continuousOn ?_
    dsimp only [R]
    fun_prop
  have hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ P (fun p ↦ R p u) := by
    intro u hu
    refine ConcaveOn.quasiconcaveOn ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [R]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hu0 : 0 ≤ u 0 := by linarith [hu.1 0]
    have hu1' : 0 ≤ u 1 := by linarith [hu.1 1]
    have hq0 : 0 ≤ a * (1 - a) * (x 0 - y 0) ^ 2 * u 0 := by positivity
    have hq1 : 0 ≤ a * (1 - a) * (x 1 - y 1) ^ 2 * u 1 := by positivity
    linarith [show (10 - (a * x 0 + (1 - a) * y 0) ^ 2) * u 0 +
        (10 - (a * x 1 + (1 - a) * y 1) ^ 2) * u 1 -
        (a * ((10 - (x 0) ^ 2) * u 0 + (10 - (x 1) ^ 2) * u 1) +
          (1 - a) * ((10 - (y 0) ^ 2) * u 0 + (10 - (y 1) ^ 2) * u 1)) =
        a * (1 - a) * (x 0 - y 0) ^ 2 * u 0 + a * (1 - a) * (x 1 - y 1) ^ 2 * u 1 by ring]
  have hconv : ∀ p ∈ P, ConvexOn ℝ U (fun u ↦ R p u) := by
    intro p _
    refine ⟨convex_Icc _ _, fun u _ v _ a b _ _ _ ↦ le_of_eq ?_⟩
    dsimp only [R]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨_, hp1, _, hp2, fun h ↦ by simpa using congrFun h 0⟩,
    ⟨_, hu1, _, hu2, fun h ↦ by simpa using congrFun h 0⟩,
    fun p hp u hu ↦ ?_,
    randomizationProof_of_quasiconcaveOn_quasiconvexOn ⟨_, hp1⟩ isCompact_Icc ⟨_, hu1⟩
      isCompact_Icc hcont hqconc fun p hp ↦ (hconv p hp).quasiconvexOn⟩
  dsimp only [R]
  nlinarith [hp.1 0, hp.2 0, hp.1 1, hp.2 1, hu.1 0, hu.2 0, hu.1 1, hu.2 1]

/-- **Non-convex quasiconvex witness** for `randomizationProof_of_quasiconcaveOn_quasiconvexOn`:
on `P = [1, 2]` and `U = [-1, 1]`, the strictly positive payoff $R(p, u) = (10 - p^2)(2 + u^3)$
is quasiconcave in $p$ and quasiconvex in $u$, is genuinely not convex in $u$ for every $p \in P$,
and is randomization-proof without any integral-quasiconvexity hypothesis. -/
theorem quasiconcave_nonconvex_quasiconvex_witness :
    let P : Set ℝ := Set.Icc 1 2
    let U : Set ℝ := Set.Icc (-1) 1
    let R : ℝ → ℝ → ℝ := fun p u ↦ (10 - p ^ 2) * (2 + u ^ 3)
    (∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂) ∧ (∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂) ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 < R p u) ∧
      (∀ p ∈ P, ¬ ConvexOn ℝ U (fun u ↦ R p u)) ∧
      IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  intro P U R
  have hp1 : (1 : ℝ) ∈ P := ⟨le_rfl, by norm_num⟩
  have hp2 : (2 : ℝ) ∈ P := ⟨by norm_num, le_rfl⟩
  have hu1 : (-1 : ℝ) ∈ U := ⟨le_rfl, by norm_num⟩
  have hu2 : (1 : ℝ) ∈ U := ⟨by norm_num, le_rfl⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ R q.1 q.2) (P ×ˢ U) := by
    refine Continuous.continuousOn ?_
    dsimp only [R]
    fun_prop
  have hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ P (fun p ↦ R p u) := by
    intro u hu
    have hu_pos : 0 < 2 + u ^ 3 := by nlinarith [hu.1, hu.2, sq_nonneg u]
    refine ConcaveOn.quasiconcaveOn ⟨convex_Icc 1 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [R]
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hq : 0 ≤ a * (1 - a) * (x - y) ^ 2 * (2 + u ^ 3) := by positivity
    linarith [show (10 - (a * x + (1 - a) * y) ^ 2) * (2 + u ^ 3) -
        (a * ((10 - x ^ 2) * (2 + u ^ 3)) + (1 - a) * ((10 - y ^ 2) * (2 + u ^ 3))) =
        a * (1 - a) * (x - y) ^ 2 * (2 + u ^ 3) by ring]
  have hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U (fun u ↦ R p u) := by
    intro p hp
    have hp_pos : 0 ≤ 10 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hmono : MonotoneOn (fun u : ℝ ↦ R p u) U := by
      intro u _ v _ huv
      dsimp only [R]
      refine mul_le_mul_of_nonneg_left ?_ hp_pos
      have hcube : u ^ 3 ≤ v ^ 3 := by
        nlinarith [sq_nonneg (u + v / 2), sq_nonneg v]
      linarith
    exact hmono.quasiconvexOn (convex_Icc (-1) 1)
  have hnot_conv : ∀ p ∈ P, ¬ ConvexOn ℝ U (fun u ↦ R p u) := by
    intro p hp hconv
    have hmid := hconv.2 hu1 (show (0 : ℝ) ∈ U from ⟨by norm_num, by norm_num⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hp_pos : 0 < 10 - p ^ 2 := by nlinarith [hp.1, hp.2]
    dsimp only [R] at hmid
    simp only [smul_eq_mul] at hmid
    nlinarith
  refine ⟨⟨1, hp1, 2, hp2, by norm_num⟩, ⟨-1, hu1, 1, hu2, by norm_num⟩,
    fun p hp u hu ↦ ?_, hnot_conv,
    randomizationProof_of_quasiconcaveOn_quasiconvexOn ⟨1, hp1⟩ isCompact_Icc ⟨-1, hu1⟩
      isCompact_Icc hcont hqconc hqconv⟩
  dsimp only [R]
  have hp_pos : 0 < 10 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hu_pos : 0 < 2 + u ^ 3 := by nlinarith [hu.1, hu.2, sq_nonneg u]
  exact mul_pos hp_pos hu_pos

end QuasiconcaveQuasiconvexTheorem

/-! ### Single-product semi-log demand application -/

section SemiLogSingle

private lemma drpoParamValue_demandParams_eq_toProd {P : Set ℝ} {U : Set (DemandParams 1)}
    (R : ℝ → DemandParams 1 → ℝ) :
    drpoParamValue P U R =
      drpoParamValue P (DemandParams.toProd '' U)
        (fun p x ↦ R p (DemandParams.ofProd x)) := by
  simp only [drpoParamValue_def, Set.image_image, DemandParams.ofProd_toProd]

private lemma rrpoParamValue_demandParams_eq_toProd {P : Set ℝ} {U : Set (DemandParams 1)}
    (R : ℝ → DemandParams 1 → ℝ) :
    rrpoParamValue P U R =
      rrpoParamValue P (DemandParams.toProd '' U)
        (fun p x ↦ R p (DemandParams.ofProd x)) := by
  simp only [rrpoParamValue_def, Set.image_image, DemandParams.ofProd_toProd]

private lemma semiLogRevenue_finOne (u : DemandParams 1) (p : ℝ) :
    semiLogRevenue u (fun _ ↦ p) = p * Real.exp (u.alpha 0 - u.beta 0 * p) := by
  simp [semiLogRevenue_def, revenue_def, semiLogDemand_def]

/-- For any single-product demand parameter `u : DemandParams 1`, the logarithm of the semi-log
revenue function $p \mapsto \log(p e^{\alpha_0 - \beta_0 p})$ is concave on $(0, \infty)$. -/
theorem concaveOn_log_semiLogRevenue_single (u : DemandParams 1) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun p ↦ Real.log (semiLogRevenue u (fun _ ↦ p))) := by
  have haff : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun p : ℝ ↦ u.alpha 0 + (-u.beta 0) * p) :=
    (concaveOn_const (u.alpha 0) (convex_Ioi (0 : ℝ))).add
      ((LinearMap.mul ℝ ℝ (-u.beta 0)).concaveOn (convex_Ioi (0 : ℝ)))
  have hsum : ConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun p : ℝ ↦ Real.log p + (u.alpha 0 + (-u.beta 0) * p)) :=
    strictConcaveOn_log_Ioi.concaveOn.add haff
  refine hsum.congr fun p hp ↦ ?_
  have hp_pos : 0 < p := hp
  rw [semiLogRevenue_finOne, Real.log_mul hp_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- For any single-product demand parameter `u : DemandParams 1` and any convex nonnegative price
set `P ⊆ [0, ∞)`, the semi-log revenue function $p \mapsto p e^{\alpha_0 - \beta_0 p}$ is
quasiconcave on `P` (even when `0 ∈ P`). -/
theorem quasiconcaveOn_semiLogRevenue_single (u : DemandParams 1) {P : Set ℝ}
    (hP_conv : Convex ℝ P) (hP_nonneg : P ⊆ Set.Ici (0 : ℝ)) :
    QuasiconcaveOn ℝ P (fun p ↦ semiLogRevenue u (fun _ ↦ p)) := by
  have hqc_pos : QuasiconcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun p ↦ semiLogRevenue u (fun _ ↦ p)) := by
    refine quasiconcaveOn_of_concaveOn_log (fun p hp ↦ ?_) (concaveOn_log_semiLogRevenue_single u)
    rw [semiLogRevenue_finOne]
    exact mul_pos hp (Real.exp_pos _)
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨hP_conv, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le (hP_nonneg hp) with rfl | hp_pos
  · have hq_nonneg : 0 ≤ b * q := mul_nonneg hb (hP_nonneg hq)
    have hmin : min (semiLogRevenue u (fun _ ↦ 0)) (semiLogRevenue u (fun _ ↦ q)) ≤ 0 := by
      refine (min_le_left _ _).trans_eq ?_
      simp [semiLogRevenue_finOne]
    refine hmin.trans ?_
    rw [semiLogRevenue_finOne]
    exact mul_nonneg (by simp [hq_nonneg]) (Real.exp_pos _).le
  · rcases eq_or_lt_of_le (hP_nonneg hq) with rfl | hq_pos
    · have hp_nonneg : 0 ≤ a * p := mul_nonneg ha hp_pos.le
      have hmin : min (semiLogRevenue u (fun _ ↦ p)) (semiLogRevenue u (fun _ ↦ 0)) ≤ 0 := by
        refine (min_le_right _ _).trans_eq ?_
        simp [semiLogRevenue_finOne]
      refine hmin.trans ?_
      rw [semiLogRevenue_finOne]
      exact mul_nonneg (by simp [hp_nonneg]) (Real.exp_pos _).le
    · exact (quasiconcaveOn_iff_min_le.mp hqc_pos).2 hp_pos hq_pos ha hb hab

/-- **Single-product semi-log pricing randomization-proofness**: for any nonempty compact convex
nonnegative price set `P ⊆ [0, ∞)` and nonempty compact convex parameter uncertainty set
`U : Set (DemandParams 1)`, the semi-log robust price optimization problem is
randomization-proof via `randomizationProof_of_quasiconcaveOn_quasiconvexOn`. -/
theorem semiLog_single_randomizationProof
    {P : Set ℝ} {U : Set (DemandParams 1)}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    (hP_nonneg : P ⊆ Set.Ici (0 : ℝ))
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    IsRandomizationProof
      (drpoParamValue P U (fun p u ↦ semiLogRevenue u (fun _ ↦ p)))
      (rrpoParamValue P U (fun p u ↦ semiLogRevenue u (fun _ ↦ p))) := by
  let U' := DemandParams.toProd '' U
  let R' : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) → ℝ :=
    fun p x ↦ semiLogRevenue (DemandParams.ofProd x) (fun _ ↦ p)
  rw [drpoParamValue_demandParams_eq_toProd, rrpoParamValue_demandParams_eq_toProd]
  have hU'_ne : U'.Nonempty := hU_ne.image _
  have hU'_comp : IsCompact U' := hU_comp.image DemandParams.continuous_toProd
  have hU'_conv : Convex ℝ U' :=
    hU_conv.linear_image DemandParams.toProdLinearEquiv.toLinearMap
  have hcont : ContinuousOn (fun q : ℝ × _ ↦ R' q.1 q.2) (P ×ˢ U') := by
    refine Continuous.continuousOn ?_
    have hmap : Continuous
        (fun q : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) ↦
          ((fun _ : Fin 1 ↦ q.1), DemandParams.ofProd q.2)) :=
      (continuous_pi fun _ ↦ continuous_fst).prodMk
        (DemandParams.continuous_ofProd.comp continuous_snd)
    exact continuous_semiLogRevenue.comp hmap
  have hqconc : ∀ x ∈ U', QuasiconcaveOn ℝ P (fun p ↦ R' p x) :=
    fun x _ ↦ quasiconcaveOn_semiLogRevenue_single (DemandParams.ofProd x) hP_conv hP_nonneg
  have hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U' (fun x ↦ R' p x) := by
    intro p hp
    have hbase := convexOn_semiLogRevenue_param (I := 1) (p := fun _ ↦ p) fun _ ↦ hP_nonneg hp
    have hcomp := hbase.comp_linearMap DemandParams.toProdLinearEquiv.symm.toLinearMap
    exact (hcomp.subset (Set.subset_univ _) hU'_conv).quasiconvexOn
  exact randomizationProof_of_quasiconcaveOn_quasiconvexOn
    hP_ne hP_comp hU'_ne hU'_comp hcont hqconc hqconv

private lemma singleParamBox_props :
    let U : Set (DemandParams 1) :=
      (fun x : ℝ × ℝ ↦ DemandParams.single x.1 x.2) '' (Set.Icc 0 1 ×ˢ Set.Icc (1 / 4) (1 / 2))
    U.Nonempty ∧ IsCompact U ∧ Convex ℝ U := by
  intro U
  let Lsingle : ℝ × ℝ →ₗ[ℝ] DemandParams 1 :=
    { toFun := fun x ↦ DemandParams.single x.1 x.2
      map_add' := fun x y ↦ by
        ext i <;> simp only [DemandParams.add_alpha, DemandParams.add_beta, DemandParams.add_gamma,
          Pi.add_apply, DemandParams.single_alpha, DemandParams.single_beta,
          DemandParams.single_gamma, add_zero] <;> rfl
      map_smul' := fun c x ↦ by
        ext i <;> simp only [DemandParams.smul_alpha, DemandParams.smul_beta,
          DemandParams.smul_gamma, Pi.smul_apply, smul_eq_mul, DemandParams.single_alpha,
          DemandParams.single_beta, DemandParams.single_gamma, mul_zero, RingHom.id_apply] <;> rfl }
  have hL_cont : Continuous Lsingle := by
    have hprod : (fun x : ℝ × ℝ ↦
        ((fun _ : Fin 1 ↦ x.1), (fun _ : Fin 1 ↦ x.2), (fun _ _ : Fin 1 ↦ (0 : ℝ)))) =
        fun x : ℝ × ℝ ↦ (Lsingle x).toProd := by
      ext x i <;> rfl
    have hcont_toProd : Continuous (fun x : ℝ × ℝ ↦ (Lsingle x).toProd) := by
      rw [← hprod]
      exact (continuous_pi fun _ ↦ continuous_fst).prodMk
        ((continuous_pi fun _ ↦ continuous_snd).prodMk continuous_const)
    have heq : (⇑Lsingle : ℝ × ℝ → DemandParams 1) =
        fun x ↦ DemandParams.ofProd (Lsingle x).toProd := by
      funext x
      exact (DemandParams.ofProd_toProd (Lsingle x)).symm
    rw [heq]
    exact DemandParams.continuous_ofProd.comp hcont_toProd
  have hbox_ne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)).Nonempty :=
    ⟨(0, 1 / 4), ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have hbox_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hbox_conv : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    (convex_Icc 0 1).prod (convex_Icc (1 / 4) (1 / 2))
  exact ⟨hbox_ne.image _, hbox_comp.image hL_cont, hbox_conv.linear_image Lsingle⟩

/-- **Concrete non-degenerate semi-log randomization-proofness witness**: on `P = [1, 4]` and the
2-dimensional parameter rectangle `{(α, β) | α ∈ [0, 1], β ∈ [1/4, 1/2]}`, single-product semi-log
robust pricing is randomization-proof. -/
theorem semiLog_single_concrete_witness :
    let P : Set ℝ := Set.Icc 1 4
    let U : Set (DemandParams 1) :=
      (fun x : ℝ × ℝ ↦ DemandParams.single x.1 x.2) '' (Set.Icc 0 1 ×ˢ Set.Icc (1 / 4) (1 / 2))
    IsRandomizationProof
      (drpoParamValue P U (fun p u ↦ semiLogRevenue u (fun _ ↦ p)))
      (rrpoParamValue P U (fun p u ↦ semiLogRevenue u (fun _ ↦ p))) := by
  intro P U
  have hP_ne : P.Nonempty := ⟨1, by norm_num, by norm_num⟩
  have hP_sub : P ⊆ Set.Ici (0 : ℝ) := fun p hp ↦ le_trans (by norm_num) hp.1
  obtain ⟨hU_ne, hU_comp, hU_conv⟩ := singleParamBox_props
  exact semiLog_single_randomizationProof hP_ne isCompact_Icc (convex_Icc 1 4) hP_sub
    hU_ne hU_comp hU_conv

end SemiLogSingle

/-! ### Single-product log-log demand application and multi-product counterexamples -/

section LogLogSingleAndCounterexamples

private lemma logLogRevenue_finOne (u : DemandParams 1) (p : ℝ) :
    logLogRevenue u (fun _ ↦ p) = p * Real.exp (u.alpha 0 - u.beta 0 * Real.log p) := by
  simp [logLogRevenue_def, revenue_def, logLogDemand_def]

/-- For any single-product demand parameter `u : DemandParams 1` with `u.beta 0 ≤ 1`, the
logarithm of the log-log revenue function $p \mapsto \log(p e^{\alpha_0 - \beta_0 \log p})$ is
concave on $(0, \infty)$. -/
theorem concaveOn_log_logLogRevenue_single {u : DemandParams 1} (hbeta : u.beta 0 ≤ 1) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun p ↦ Real.log (logLogRevenue u (fun _ ↦ p))) := by
  have hsc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun p : ℝ ↦ (1 - u.beta 0) • Real.log p) :=
    strictConcaveOn_log_Ioi.concaveOn.smul (sub_nonneg.mpr hbeta)
  have hsum : ConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun p : ℝ ↦ (1 - u.beta 0) • Real.log p + u.alpha 0) :=
    hsc.add (concaveOn_const (u.alpha 0) (convex_Ioi (0 : ℝ)))
  refine hsum.congr fun p hp ↦ ?_
  have hp_pos : 0 < p := hp
  dsimp only
  rw [logLogRevenue_finOne, Real.log_mul hp_pos.ne' (Real.exp_ne_zero _), Real.log_exp, smul_eq_mul]
  ring

/-- For any single-product demand parameter `u : DemandParams 1` with `u.beta 0 < 1` and any
convex strictly positive price set `P ⊆ (0, ∞)`, the log-log revenue function
$p \mapsto p e^{\alpha_0 - \beta_0 \log p}$ is quasiconcave on `P`. -/
theorem quasiconcaveOn_logLogRevenue_single {u : DemandParams 1} (hbeta : u.beta 0 < 1)
    {P : Set ℝ} (hP_conv : Convex ℝ P) (hP_pos : ∀ p ∈ P, 0 < p) :
    QuasiconcaveOn ℝ P (fun p ↦ logLogRevenue u (fun _ ↦ p)) := by
  have hqc_pos : QuasiconcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun p ↦ logLogRevenue u (fun _ ↦ p)) := by
    refine quasiconcaveOn_of_concaveOn_log (fun p hp ↦ ?_)
      (concaveOn_log_logLogRevenue_single hbeta.le)
    rw [logLogRevenue_finOne]
    exact mul_pos hp (Real.exp_pos _)
  exact Convex.quasiconcaveOn_restrict hqc_pos (fun p hp ↦ hP_pos p hp) hP_conv

/-- **Single-product log-log pricing randomization-proofness**: for any nonempty compact convex
strictly positive price set `P ⊆ (0, ∞)` and nonempty compact convex parameter uncertainty set
`U : Set (DemandParams 1)` satisfying `u.beta 0 < 1` for all `u ∈ U`, the log-log robust price
optimization problem is randomization-proof via
`randomizationProof_of_quasiconcaveOn_quasiconvexOn`. -/
theorem logLog_single_randomizationProof
    {P : Set ℝ} {U : Set (DemandParams 1)}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    (hP_pos : ∀ p ∈ P, 0 < p)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_beta : ∀ u ∈ U, u.beta 0 < 1) :
    IsRandomizationProof
      (drpoParamValue P U (fun p u ↦ logLogRevenue u (fun _ ↦ p)))
      (rrpoParamValue P U (fun p u ↦ logLogRevenue u (fun _ ↦ p))) := by
  let U' := DemandParams.toProd '' U
  let R' : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) → ℝ :=
    fun p x ↦ logLogRevenue (DemandParams.ofProd x) (fun _ ↦ p)
  rw [drpoParamValue_demandParams_eq_toProd, rrpoParamValue_demandParams_eq_toProd]
  have hU'_ne : U'.Nonempty := hU_ne.image _
  have hU'_comp : IsCompact U' := hU_comp.image DemandParams.continuous_toProd
  have hU'_conv : Convex ℝ U' :=
    hU_conv.linear_image DemandParams.toProdLinearEquiv.toLinearMap
  have hcont : ContinuousOn (fun q : ℝ × _ ↦ R' q.1 q.2) (P ×ˢ U') := by
    have hmap : Continuous
        (fun q : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) ↦
          ((fun _ : Fin 1 ↦ q.1), DemandParams.ofProd q.2)) :=
      (continuous_pi fun _ ↦ continuous_fst).prodMk
        (DemandParams.continuous_ofProd.comp continuous_snd)
    refine continuousOn_logLogRevenue.comp hmap.continuousOn ?_
    rintro ⟨p, x⟩ ⟨hp, _⟩
    exact ⟨fun _ ↦ hP_pos p hp, Set.mem_univ _⟩
  have hqconc : ∀ x ∈ U', QuasiconcaveOn ℝ P (fun p ↦ R' p x) := by
    rintro _ ⟨u, hu, rfl⟩
    simpa only [R', DemandParams.ofProd_toProd] using
      quasiconcaveOn_logLogRevenue_single (hU_beta u hu) hP_conv hP_pos
  have hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U' (fun x ↦ R' p x) := by
    intro p hp
    have hbase := convexOn_logLogRevenue_param (I := 1) (p := fun _ ↦ p)
      fun _ ↦ (hP_pos p hp).le
    have hcomp := hbase.comp_linearMap DemandParams.toProdLinearEquiv.symm.toLinearMap
    exact (hcomp.subset (Set.subset_univ _) hU'_conv).quasiconvexOn
  exact randomizationProof_of_quasiconcaveOn_quasiconvexOn
    hP_ne hP_comp hU'_ne hU'_comp hcont hqconc hqconv

/-- **Concrete non-degenerate log-log randomization-proofness witness**: on `P = [1, 4]` and the
2-dimensional parameter rectangle `{(α, β) | α ∈ [0, 1], β ∈ [1/4, 1/2]}`, single-product log-log
robust pricing is randomization-proof. -/
theorem logLog_single_concrete_witness :
    let P : Set ℝ := Set.Icc 1 4
    let U : Set (DemandParams 1) :=
      (fun x : ℝ × ℝ ↦ DemandParams.single x.1 x.2) '' (Set.Icc 0 1 ×ˢ Set.Icc (1 / 4) (1 / 2))
    IsRandomizationProof
      (drpoParamValue P U (fun p u ↦ logLogRevenue u (fun _ ↦ p)))
      (rrpoParamValue P U (fun p u ↦ logLogRevenue u (fun _ ↦ p))) := by
  intro P U
  have hP_ne : P.Nonempty := ⟨1, by norm_num, by norm_num⟩
  have hP_pos : ∀ p ∈ P, (0 : ℝ) < p := fun p hp ↦ lt_of_lt_of_le (by norm_num) hp.1
  obtain ⟨hU_ne, hU_comp, hU_conv⟩ := singleParamBox_props
  have hU_beta : ∀ u ∈ U, u.beta 0 < 1 := by
    rintro _ ⟨⟨α, β⟩, ⟨-, hβ⟩, rfl⟩
    simp only [DemandParams.single_beta]
    linarith [hβ.2]
  exact logLog_single_randomizationProof hP_ne isCompact_Icc (convex_Icc 1 4) hP_pos
    hU_ne hU_comp hU_conv hU_beta

/-- **Failure of quasiconcavity and log-concavity under addition**: the Gaussian functions
$f_1(x) = e^{-x^2}$ and $f_2(x) = e^{-(x-4)^2}$ are individually log-concave (hence quasiconcave)
on $\mathbb{R}$, yet their sum $f_1 + f_2$ is neither quasiconcave nor log-concave on $\mathbb{R}$.
-/
theorem not_quasiconcaveOn_add_exp_neg_sq :
    let f₁ : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2))
    let f₂ : ℝ → ℝ := fun x ↦ Real.exp (-((x - 4) ^ 2))
    ConcaveOn ℝ Set.univ (fun x ↦ Real.log (f₁ x)) ∧
      ConcaveOn ℝ Set.univ (fun x ↦ Real.log (f₂ x)) ∧
      ¬ QuasiconcaveOn ℝ Set.univ (fun x ↦ f₁ x + f₂ x) ∧
      ¬ ConcaveOn ℝ Set.univ (fun x ↦ Real.log (f₁ x + f₂ x)) := by
  intro f₁ f₂
  have hconc₁ : ConcaveOn ℝ Set.univ (fun x ↦ Real.log (f₁ x)) := by
    have hneg : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -(x ^ 2)) :=
      (Even.convexOn_pow (by decide : Even 2)).neg
    exact hneg.congr fun x _ ↦ (Real.log_exp _).symm
  have hconc₂ : ConcaveOn ℝ Set.univ (fun x ↦ Real.log (f₂ x)) := by
    have hquad : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - 4) ^ 2) := by
      have hcomp := (Even.convexOn_pow (by decide : Even 2)).comp_affineMap
        (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 4)
      refine hcomp.congr fun x _ ↦ ?_
      simp
    have hneg : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -((x - 4) ^ 2)) := hquad.neg
    exact hneg.congr fun x _ ↦ (Real.log_exp _).symm
  have hnot_qc : ¬ QuasiconcaveOn ℝ Set.univ (fun x ↦ f₁ x + f₂ x) := by
    intro hqc
    have hmid := (quasiconcaveOn_iff_min_le.mp hqc).2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (4 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 2 := by norm_num
    rw [hpt] at hmid
    have hf0 : 1 < f₁ 0 + f₂ 0 := by
      dsimp only [f₁, f₂]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero]
      linarith [Real.exp_pos (-((0 - 4 : ℝ) ^ 2))]
    have hf4 : 1 < f₁ 4 + f₂ 4 := by
      dsimp only [f₁, f₂]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        Real.exp_zero]
      linarith [Real.exp_pos (-(4 ^ 2 : ℝ))]
    have hf2 : f₁ 2 + f₂ 2 < 1 := by
      have hexp4 : 2 * Real.exp (-4) < 1 := by
        have hgt : (2 : ℝ) < Real.exp 4 := by
          have hsum := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 2
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
            at hsum
          linarith
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 4), one_mul]
        exact hgt
      dsimp only [f₁, f₂]
      norm_num
      linarith
    have hmin_gt : 1 < min (f₁ 0 + f₂ 0) (f₁ 4 + f₂ 4) := lt_min hf0 hf4
    linarith
  have hnot_lc : ¬ ConcaveOn ℝ Set.univ (fun x ↦ Real.log (f₁ x + f₂ x)) := by
    intro hconc
    apply hnot_qc
    refine quasiconcaveOn_of_concaveOn_log (fun x _ ↦ ?_) hconc
    exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  exact ⟨hconc₁, hconc₂, hnot_qc, hnot_lc⟩

/-- **Multi-product semi-log counterexample**: for $I = 2$ independent products with
$\alpha = (0, 0)$, $\beta = (1, 1)$, and $\gamma = 0$, each product's revenue $p_i e^{-p_i}$ is
log-concave in $p_i$, yet the total revenue $p_0 e^{-p_0} + p_1 e^{-p_1}$ is neither quasiconcave
nor log-concave on the positive orthant $\mathbb{R}_{>0}^2$. -/
theorem not_quasiconcaveOn_semiLogRevenue_two_product :
    let u : DemandParams 2 := ⟨0, ![1, 1], 0⟩
    let S : Set (Fin 2 → ℝ) := {p | ∀ i, 0 < p i}
    ¬ QuasiconcaveOn ℝ S (semiLogRevenue u) ∧
      ¬ ConcaveOn ℝ S (fun p ↦ Real.log (semiLogRevenue u p)) := by
  intro u S
  have heval : ∀ p : Fin 2 → ℝ,
      semiLogRevenue u p = p 0 * Real.exp (-(p 0)) + p 1 * Real.exp (-(p 1)) := by
    intro p
    simp [semiLogRevenue_def, revenue_def, semiLogDemand_def, Fin.sum_univ_two, u]
  have hnot_qc : ¬ QuasiconcaveOn ℝ S (semiLogRevenue u) := by
    intro hqc
    let p : Fin 2 → ℝ := ![1, 7]
    let q : Fin 2 → ℝ := ![7, 1]
    have hpS : p ∈ S := fun i ↦ by fin_cases i <;> norm_num [p]
    have hqS : q ∈ S := fun i ↦ by fin_cases i <;> norm_num [q]
    have hmid := (quasiconcaveOn_iff_min_le.mp hqc).2 hpS hqS (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm_eq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = ![4, 4] := by
      ext i
      fin_cases i <;> norm_num [p, q]
    rw [hm_eq, heval, heval, heval] at hmid
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p, q, one_mul] at hmid
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith
    have hlt_mid : 4 * Real.exp (-4) + 4 * Real.exp (-4) < Real.exp (-1) := by
      have hmul : 8 * Real.exp (-4) < Real.exp (-1) := by
        rw [show (-1 : ℝ) = 3 + (-4) by norm_num, Real.exp_add]
        exact mul_lt_mul_of_pos_right hexp3 (Real.exp_pos (-4))
      linarith
    have hlt_p : Real.exp (-1) < Real.exp (-1) + 7 * Real.exp (-7) :=
      lt_add_of_pos_right _ (mul_pos (by norm_num) (Real.exp_pos (-7)))
    have hlt_q : Real.exp (-1) < 7 * Real.exp (-7) + Real.exp (-1) :=
      lt_add_of_pos_left _ (mul_pos (by norm_num) (Real.exp_pos (-7)))
    have hmin_gt : Real.exp (-1) < min (Real.exp (-1) + 7 * Real.exp (-7))
        (7 * Real.exp (-7) + Real.exp (-1)) := lt_min hlt_p hlt_q
    linarith
  have hnot_lc : ¬ ConcaveOn ℝ S (fun p ↦ Real.log (semiLogRevenue u p)) := by
    intro hconc
    apply hnot_qc
    exact quasiconcaveOn_of_concaveOn_log
      (fun p hp ↦ semiLogRevenue_pos (by norm_num) u hp) hconc
  exact ⟨hnot_qc, hnot_lc⟩

/-- **Multi-product log-log counterexample**: for $I = 2$ complementary products with
$\alpha = (0, 0)$, $\beta = (1/2, 1/2)$ (so $\beta_i < 1$), and $\gamma_{0,1} = \gamma_{1,0} = -2$,
the total revenue $p_0^{1/2} p_1^{-2} + p_1^{1/2} p_0^{-2}$ is neither quasiconcave nor log-concave
on the positive orthant $\mathbb{R}_{>0}^2$. -/
theorem not_quasiconcaveOn_logLogRevenue_two_product :
    let u : DemandParams 2 :=
      ⟨0, fun _ ↦ 1 / 2, Matrix.of fun i j ↦ if i = j then 0 else -2⟩
    let S : Set (Fin 2 → ℝ) := {p | ∀ i, 0 < p i}
    ¬ QuasiconcaveOn ℝ S (logLogRevenue u) ∧
      ¬ ConcaveOn ℝ S (fun p ↦ Real.log (logLogRevenue u p)) := by
  intro u S
  have heval : ∀ {p : Fin 2 → ℝ}, (∀ i, 0 < p i) →
      logLogRevenue u p = (p 0) ^ (1 / 2 : ℝ) * (p 1) ^ (-2 : ℝ) +
        (p 1) ^ (1 / 2 : ℝ) * (p 0) ^ (-2 : ℝ) := by
    intro p hp
    rw [logLogRevenue_eq_rpow u hp]
    simp only [Fin.sum_univ_two, Pi.zero_apply, Real.exp_zero, one_mul, u]
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Matrix.of_apply, Fin.isValue]
    norm_num
  have hnot_qc : ¬ QuasiconcaveOn ℝ S (logLogRevenue u) := by
    intro hqc
    let p : Fin 2 → ℝ := ![1, 4]
    let q : Fin 2 → ℝ := ![4, 1]
    have hpS : p ∈ S := fun i ↦ by fin_cases i <;> norm_num [p]
    have hqS : q ∈ S := fun i ↦ by fin_cases i <;> norm_num [q]
    have hm_eq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = ![5 / 2, 5 / 2] := by
      ext i
      fin_cases i <;> norm_num [p, q]
    have hmS : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∈ S := by
      rw [hm_eq]
      intro i
      fin_cases i <;> norm_num
    have hmid := (quasiconcaveOn_iff_min_le.mp hqc).2 hpS hqS (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [heval hpS, heval hqS, heval hmS, hm_eq] at hmid
    have h4sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp_val : (p 0) ^ (1 / 2 : ℝ) * (p 1) ^ (-2 : ℝ) +
        (p 1) ^ (1 / 2 : ℝ) * (p 0) ^ (-2 : ℝ) = 33 / 16 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p]
      rw [h4sqrt]
      norm_num
    have hq_val : (q 0) ^ (1 / 2 : ℝ) * (q 1) ^ (-2 : ℝ) +
        (q 1) ^ (1 / 2 : ℝ) * (q 0) ^ (-2 : ℝ) = 33 / 16 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, q]
      rw [h4sqrt]
      norm_num
    have hm_le : ((5 / 2 : ℝ) ^ (1 / 2 : ℝ) * (5 / 2 : ℝ) ^ (-2 : ℝ) +
        (5 / 2 : ℝ) ^ (1 / 2 : ℝ) * (5 / 2 : ℝ) ^ (-2 : ℝ)) < 2 := by
      have hsqrt_lt : (5 / 2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
        norm_num
      have hinv2 : (5 / 2 : ℝ) ^ (-2 : ℝ) = 4 / 25 := by norm_num
      rw [hinv2]
      linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmid
    rw [hp_val, hq_val] at hmid
    linarith [min_self (33 / 16 : ℝ)]
  have hnot_lc : ¬ ConcaveOn ℝ S (fun p ↦ Real.log (logLogRevenue u p)) := by
    intro hconc
    apply hnot_qc
    exact quasiconcaveOn_of_concaveOn_log
      (fun p hp ↦ logLogRevenue_pos (by norm_num) u hp) hconc
  exact ⟨hnot_qc, hnot_lc⟩

end LogLogSingleAndCounterexamples

end Papers.arxiv_2306_09659
