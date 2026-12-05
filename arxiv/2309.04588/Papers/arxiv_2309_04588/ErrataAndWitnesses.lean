/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization via Gradient Descent with
   Event-Triggered Zooming over Quantized Communication", arXiv:2309.04588 (v1),
   https://arxiv.org/abs/2309.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04588.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Vacuity Witnesses (`arXiv:2309.04588v1`)

This module proves explicit, standard-Lean-axiom counterexamples showing the exact boundary
hypotheses required for the literal claims of `arXiv:2309.04588v1`, together with joint-hypothesis
non-vacuity witnesses for the repaired and full-range theorems (including Section V's quadratic
cost family and parameters) inside `namespace Papers.arxiv_2309_04588`.

## Main declarations

- **Counterexamples (`README.md#formalization-notes`)**:
  - `erratum_assumption2_global_lipschitz`: `globalCost f` generally has Lipschitz gradient
    constant `n * L` rather than `L = max_i L_i`.
  - `erratum_theorem1_factor_n_divergence`: literal step-size interval
    `α ∈ (n(μ+L)/(4μL), 2n/(μ+L))` permits divergent trajectories along `IsGraDeZoQuCRun` at both
    `k = 0` and `k = 1` for both `α̂ = α` and `α̂ = α / n`.
  - `erratum_theorem1_step_zero_nonconsensus`: without initial consensus (`k = 0`), one step
    violates literal and repaired Theorem 1 (while obeying `theorem1_step_zero_nonconsensus`).
  - `erratum_theorem1_missing_dimension_p`: in ambient dimension `p = 1000`, literal `8 * Δ²` in
    `quantErrorBound` fails even from an optimal consensus start (`x₀ ≡ x*`).
  - `erratum_empty_alpha_interval_high_cond`: for `L = 6 * μ` (`L / μ ≥ 3 + 2√2`), both literal and
    repaired Theorem 1 step-size intervals are empty, whereas `theorem1_full_range_run` applies.
  - `erratum_remark2_zero_eps_early_termination`: under literal non-strict `≤ ε_s` in Step `3c`
    with `ε_s = 0`, Algorithm 1 can terminate at step `k = 2` away from `x*`.
- **Non-vacuity and Section V witnesses**:
  - `repairedStepSize_joint_witness`, `secV_quadratic_witness`, `secV_twentyNode_parameter_witness`.
-/

public section

namespace Papers.arxiv_2309_04588

/-! ### Private Quadratic, FiTQuAC, and Trajectory Helpers -/

section Helpers

private lemma hasLipschitzGrad_quad_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (z : E) :
    TauCeti.HasLipschitzGrad c (fun x ↦ c / 2 * ‖x - z‖ ^ 2) (fun x ↦ c • (x - z)) := by
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasFDerivAt (fun w : E ↦ w - z) (ContinuousLinearMap.id ℝ E) x := by
      have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) z x)
      rw [sub_zero] at hd
      exact hd
    have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (x - z)
    have heq : c • ((innerSL ℝ (id (x - z))).comp (ContinuousLinearMap.id ℝ E)) =
        innerSL ℝ (c • (x - z)) := by
      ext v
      simp [mul_sub]
    convert ((hbase.comp x hsub).const_smul c).congr_fderiv heq using 1
    ext w
    simp [smul_eq_mul]
    ring
  · rw [← smul_sub]
    have hsub : (x - z) - (y - z) = x - y := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hc]

private lemma strongConvexOn_quad_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (z : E) :
    StrongConvexOn Set.univ c (fun x ↦ c / 2 * ‖x - z‖ ^ 2) := by
  have h0 := TauCeti.strongConvexOn_half_mul_norm_sq (E := E) c
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := h0.2 (Set.mem_univ (x - z)) (Set.mem_univ (y - z)) ha hb hab
  dsimp only at h ⊢
  have hlin : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    calc (a • x + b • y) - z
        = (a • x + b • y) - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hdiff : (x - z) - (y - z) = x - y := by abel
  rw [← hlin, hdiff] at h
  exact h

private lemma isMinOn_weighted_quad {V ι : Type*} [Fintype V] [Fintype ι]
    {c : V → ℝ} (hc : ∀ i : V, 0 ≤ c i) (xStar : EuclideanSpace ℝ ι) :
    IsMinOn (globalCost (fun i x ↦ c i / 2 * ‖x - xStar‖ ^ 2)) Set.univ xStar := by
  rw [isMinOn_univ_iff]
  intro y
  rw [globalCost_def, globalCost_def]
  have h0 : ∑ i : V, c i / 2 * ‖xStar - xStar‖ ^ 2 = 0 := by simp
  rw [h0]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hc i) zero_le_two) (sq_nonneg _)

private lemma weightedQuad_costs_and_min {V ι : Type*} [Fintype V] [Fintype ι]
    {c : V → ℝ} (hc : ∀ i : V, 0 < c i) (xStar : EuclideanSpace ℝ ι) :
    HasSmoothStronglyConvexCosts
        (fun i x ↦ (c i / 2) * ‖x - xStar‖ ^ 2) (fun i x ↦ (c i) • (x - xStar)) c c ∧
      IsProblemP1Minimizer (fun i x ↦ (c i / 2) * ‖x - xStar‖ ^ 2) (fun _ ↦ xStar) := by
  refine ⟨?_, ?_⟩
  · rw [hasSmoothStronglyConvexCosts_iff]
    exact ⟨fun i ↦ ⟨hc i, hasLipschitzGrad_quad_shift (hc i).le xStar⟩,
      fun i ↦ ⟨hc i, strongConvexOn_quad_shift (c i) xStar⟩⟩
  · rw [isProblemP1Minimizer_def]
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ isMinOn_weighted_quad (fun i ↦ (hc i).le) xStar⟩

private lemma globalConst_const {V : Type*} [Fintype V] [Nonempty V] (a : ℝ) :
    globalConvexConst (fun _ : V ↦ a) = a ∧ globalSmoothConst (fun _ : V ↦ a) = a :=
  ⟨by rw [globalConvexConst_def]; exact Finset.inf'_const Finset.univ_nonempty a,
   by rw [globalSmoothConst_def]; exact Finset.sup'_const Finset.univ_nonempty a⟩

private lemma fin3_globalConst_bounds {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    globalConvexConst ![a, b, c] = a ∧ globalSmoothConst ![a, b, c] = c := by
  constructor
  · rw [globalConvexConst_def]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans_eq rfl
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> simp <;> linarith
  · rw [globalSmoothConst_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> simp <;> linarith
    · exact (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 3))).trans_eq' rfl

private lemma isGraDeZoQuCStep_noStep3
    {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (α εs : ℝ) (cr : ℕ)
    (f : V → EuclideanSpace ℝ ι → ℝ) (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : ℕ) (st : GraDeZoQuCState V ι) {Δ : ℝ} (hΔ : 0 < Δ)
    (hact : ∀ i : V, st.terminated i = false) (hdelta : ∀ i : V, st.delta i = Δ)
    {xNext : V → EuclideanSpace ℝ ι}
    (hout : IsFtqacConsensusOutput G D Δ (gradHalfStep α g st.x) xNext)
    (hne : ¬ ∀ j : V, xNext j = st.x j) :
    IsGraDeZoQuCStep G D α εs cr f g k st { st with x := xNext, terminated := fun _ ↦ false } := by
  rw [isGraDeZoQuCStep_def]
  exact Or.inr ⟨hact, Δ, hdelta, hΔ, xNext, hout, fun _ ↦ rfl,
    Or.inr ⟨hne, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

private lemma isFtqacConsensusOutput_of_const_code
    {V ι : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (Δ : ℝ) {zVec : V → EuclideanSpace ℝ ι} (c : ι → ℤ)
    (hc : ∀ i : V, ∀ r : ι, asymQuantCode Δ (zVec i r) = c r) :
    IsFtqacConsensusOutput G D Δ zVec (fun _ ↦ WithLp.toLp 2 fun r ↦ (c r : ℝ) * Δ) := by
  rw [isFtqacConsensusOutput_def]
  refine ⟨0, fun _ _ i _ ↦ i, fun _ _ _ _ ↦ Or.inl rfl, ?_⟩
  dsimp only
  have hρ : (fun j r ↦ asymQuantCode Δ (zVec j r)) = fun _ r ↦ c r := by
    ext j r
    exact hc j r
  rw [hρ]
  let s := Optimization.ftqacGraphRun G D (fun _ r ↦ c r) (fun _ _ i _ ↦ i) 1
  have hs :
      s = Optimization.ftqacGraphRound G D
        (Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)) (fun _ i _ ↦ i) := by
    dsimp only [s]
    rw [Optimization.ftqacGraphRun_succ, Optimization.ftqacGraphRun_zero]
  have hb : ∀ i r, s.upper i r = c r ∧ s.lower i r = c r := by
    intro i r
    have hbr := Optimization.ftqacGraphRound_bounds_consensus G hG
      (Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r))
      (fun _ ↦ by simp [Optimization.ftqacGraphInit_z]) (fun _ i _ ↦ i) i r
    rw [← hs] at hbr
    have hl : ∀ j : V,
        Int.fdiv ((Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).y j r)
          ((Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).z j : ℤ) = c r := by
      intro j
      rw [Optimization.ftqacGraphInit_y, Optimization.ftqacGraphInit_z]
      norm_cast
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
      exact Int.mul_ediv_cancel_left (c r) (by decide)
    have hu : ∀ j : V,
        -Int.fdiv (-(Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).y j r)
          ((Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).z j : ℤ) = c r := by
      intro j
      rw [Optimization.ftqacGraphInit_y, Optimization.ftqacGraphInit_z]
      norm_cast
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), show -(2 * c r) = 2 * (-c r) by ring,
        Int.mul_ediv_cancel_left (-c r) (by decide)]
      ring
    have hfun_u : (fun j : V ↦
        -Int.fdiv (-(Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).y j r)
          ((Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).z j : ℤ)) =
        fun _ : V ↦ c r := funext hu
    have hfun_l : (fun j : V ↦
        Int.fdiv ((Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).y j r)
          ((Optimization.ftqacGraphInit (fun (_ : V) (r : ι) ↦ c r)).z j : ℤ)) =
        fun _ : V ↦ c r := funext hl
    refine ⟨?_, ?_⟩
    · rw [hbr.1, hfun_u, Finset.sup'_const]
    · rw [hbr.2.1, hfun_l, Finset.inf'_const]
  refine ⟨fun i r ↦ ?_, fun i ↦ ?_⟩
  · rw [(hb i r).1, (hb i r).2]
    omega
  · ext r
    change (WithLp.toLp 2 (fun r' ↦ (c r' : ℝ) * Δ)) r =
      (WithLp.toLp 2 (fun r' ↦ (s.lower i r' : ℝ) * Δ)) r
    simp [(hb i r).2]

private def ValidState {V ι : Type*} (st : GraDeZoQuCState V ι) : Prop :=
  (∀ i : V, st.terminated i = true) ∨
    ((∀ i : V, st.terminated i = false) ∧ ∃ Δ : ℝ, (∀ i : V, st.delta i = Δ) ∧ 0 < Δ)

private lemma exists_graDeZoQuCRun_from_prefix
    {V ι : Type*} [Fintype V] [Nonempty V] [Finite ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (α εs : ℝ) {cr : ℕ} (hcr : 0 < cr)
    (f : V → EuclideanSpace ℝ ι → ℝ) (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ)
    {K : ℕ} (pref : ℕ → GraDeZoQuCState V ι)
    (hpref0 : pref 0 = graDeZoQuCInit x₀ Δ₀)
    (hpref_step : ∀ k < K, IsGraDeZoQuCStep G D α εs cr f g k (pref k) (pref (k + 1)))
    (hpref_valid : ValidState (pref K)) :
    ∃ tr : ℕ → GraDeZoQuCState V ι,
      IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr ∧ ∀ k ≤ K, tr k = pref k := by
  classical
  cases nonempty_fintype ι
  have hstep : ∀ (k : ℕ) (st : {s : GraDeZoQuCState V ι // ValidState s}),
      ∃ st' : {s : GraDeZoQuCState V ι // ValidState s},
        IsGraDeZoQuCStep G D α εs cr f g k st.1 st'.1 := by
    intro k ⟨st, hvalid⟩
    rcases hvalid with hterm | ⟨hact, Δ, hdelta, hΔpos⟩
    · refine ⟨⟨st, Or.inl hterm⟩, ?_⟩
      rw [isGraDeZoQuCStep_def]
      exact Or.inl ⟨hterm, rfl⟩
    · obtain ⟨xNext, hout⟩ := exists_ftqacConsensusOutput hG Δ (gradHalfStep α g st.x)
      by_cases hfix : ∀ j : V, xNext j = st.x j
      · let vot' : V → ℤ := fun i ↦ if |f i (st.xPrevConv i) - f i (xNext i)| ≤ εs then 0 else 1
        let flag' : V → ℤ := fun i ↦ (G.maxFloodStep^[D]) vot' i
        have hflag_const : ∀ i j : V, flag' i = flag' j := fun i j ↦ by
          simp only [flag', G.iterate_maxFloodStep_eq_sup' hG]
        have i₀ := Classical.arbitrary V
        by_cases hf0 : flag' i₀ = 0
        · let st' : GraDeZoQuCState V ι :=
            { x := xNext
              xPrevConv := xNext
              ind := fun i ↦ st.ind i + 1
              gamma := fun i ↦ Function.update (st.gamma i) (st.ind i + 1) k
              S := fun i ↦ insert k (st.S i)
              delta := st.delta
              vot := vot'
              flag := flag'
              terminated := fun _ ↦ true }
          refine ⟨⟨st', Or.inl fun _ ↦ rfl⟩, ?_⟩
          rw [isGraDeZoQuCStep_def]
          refine Or.inr ⟨hact, Δ, hdelta, hΔpos, xNext, hout, fun _ ↦ rfl,
            Or.inl ⟨hfix, fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_⟩⟩
          · dsimp only [st', vot']
            split_ifs with hc
            · exact Or.inl ⟨hc, rfl⟩
            · exact Or.inr ⟨hc, rfl⟩
          · refine ⟨rfl, rfl, rfl, rfl, Or.inl ⟨(hflag_const i i₀).trans hf0, rfl, rfl⟩⟩
        · let st' : GraDeZoQuCState V ι :=
            { x := xNext
              xPrevConv := xNext
              ind := fun i ↦ st.ind i + 1
              gamma := fun i ↦ Function.update (st.gamma i) (st.ind i + 1) k
              S := fun i ↦ insert k (st.S i)
              delta := fun i ↦ st.delta i / (cr : ℝ)
              vot := vot'
              flag := flag'
              terminated := fun _ ↦ false }
          have hvalid' : ValidState st' := Or.inr ⟨fun _ ↦ rfl, Δ / (cr : ℝ),
            fun i ↦ by simp [st', hdelta i], div_pos hΔpos (Nat.cast_pos.2 hcr)⟩
          refine ⟨⟨st', hvalid'⟩, ?_⟩
          rw [isGraDeZoQuCStep_def]
          refine Or.inr ⟨hact, Δ, hdelta, hΔpos, xNext, hout, fun _ ↦ rfl,
            Or.inl ⟨hfix, fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_⟩⟩
          · dsimp only [st', vot']
            split_ifs with hc
            · exact Or.inl ⟨hc, rfl⟩
            · exact Or.inr ⟨hc, rfl⟩
          · refine ⟨rfl, rfl, rfl, rfl, Or.inr ⟨fun h ↦ hf0 ((hflag_const i₀ i).trans h), rfl, rfl⟩⟩
      · let st' : GraDeZoQuCState V ι :=
          { st with x := xNext, terminated := fun _ ↦ false }
        have hvalid' : ValidState st' :=
          Or.inr ⟨fun _ ↦ rfl, Δ, fun i ↦ hdelta i, hΔpos⟩
        refine ⟨⟨st', hvalid'⟩, ?_⟩
        exact isGraDeZoQuCStep_noStep3 α εs cr f g k st hΔpos hact hdelta hout hfix
  let tail : ℕ → {s : GraDeZoQuCState V ι // ValidState s} :=
    Nat.rec ⟨pref K, hpref_valid⟩ fun m acc ↦ Classical.choose (hstep (K + m) acc)
  have hstep_tail : ∀ m : ℕ,
      IsGraDeZoQuCStep G D α εs cr f g (K + m) (tail m).1 (tail (m + 1)).1 :=
    fun m ↦ Classical.choose_spec (hstep (K + m) (tail m))
  let tr : ℕ → GraDeZoQuCState V ι := fun k ↦ if k ≤ K then pref k else (tail (k - K)).1
  refine ⟨tr, ?_, fun k hk ↦ by simp [tr, hk]⟩
  rw [isGraDeZoQuCRun_def]
  refine ⟨by simp [tr, hpref0], fun k ↦ ?_⟩
  rcases lt_trichotomy k K with hlt | hkeq | hgt
  · have hk0 : k ≤ K := hlt.le
    have hk1 : k + 1 ≤ K := hlt
    simpa [tr, hk0, hk1] using hpref_step k hlt
  · subst hkeq
    have h0 : tr k = (tail 0).1 := by
      simp only [tr, le_refl, ↓reduceIte]
      rfl
    have h1 : tr (k + 1) = (tail 1).1 := by
      have hn : ¬ (k + 1 ≤ k) := by omega
      simp [tr, hn]
    rw [h0, h1]
    exact hstep_tail 0
  · have hk0 : ¬ (k ≤ K) := by omega
    have hk1 : ¬ (k + 1 ≤ K) := by omega
    have heq0 : tr k = (tail (k - K)).1 := by simp [tr, hk0]
    have heq1 : tr (k + 1) = (tail ((k - K) + 1)).1 := by
      have hsub : k + 1 - K = (k - K) + 1 := by omega
      simp [tr, hk1, hsub]
    have hadd : K + (k - K) = k := by omega
    have hsp := hstep_tail (k - K)
    rwa [hadd, ← heq0, ← heq1] at hsp

private lemma norm_sq_fin1 {a b : EuclideanSpace ℝ (Fin 1)} :
    ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma asymQuantCode_eq_floor_of_le {Δ ξ : ℝ} (hΔ : 0 < Δ) {z : ℤ}
    (h1 : (z : ℝ) * Δ ≤ ξ) (h2 : ξ < ((z : ℝ) + 1) * Δ) :
    asymQuantCode Δ ξ = z := by
  rw [asymQuantCode_def, Int.floor_eq_iff]
  constructor
  · exact (le_div_iff₀ hΔ).2 h1
  · exact (div_lt_iff₀ hΔ).2 h2

private lemma nonneg_rat_const_fin {n : ℕ} {q : ℚ} (hq : 0 ≤ q) :
    IsRationalNonnegVec (WithLp.toLp 2 (fun _ : Fin n ↦ (q : ℝ))) := by
  rw [isRationalNonnegVec_iff]
  intro _
  exact ⟨q, hq, rfl⟩

private lemma ftqac_directedThreeCycle_constVal {ι : Type*}
    {Δ val : ℝ} (hΔ : 0 < Δ) (c : ℤ)
    {zVec : Fin 3 → EuclideanSpace ℝ ι} (xOut : Fin 3 → EuclideanSpace ℝ ι)
    (hz : ∀ i : Fin 3, ∀ r : ι, zVec i r = val)
    (h1 : (c : ℝ) * Δ ≤ val) (h2 : val < ((c : ℝ) + 1) * Δ)
    (hx : xOut = fun _ ↦ WithLp.toLp 2 fun _ ↦ (c : ℝ) * Δ) :
    IsFtqacConsensusOutput Digraph.directedThreeCycle 2 Δ zVec xOut := by
  subst hx
  exact isFtqacConsensusOutput_of_const_code Digraph.isStronglyConnectedWithin_directedThreeCycle Δ
    (fun _ ↦ c) fun i r ↦ by
      rw [hz i r]
      exact asymQuantCode_eq_floor_of_le hΔ h1 h2

end Helpers

/-! ### Counterexamples (`README.md#formalization-notes`) -/

section Counterexamples

/-- Counterexample showing `globalCost f` need not inherit the local Lipschitz constant `L`:
although each local cost `f i x = 1/2 * ‖x‖²` is `1`-smooth and `1`-strongly convex
(`globalSmoothConst L = 1`, `globalConvexConst μ = 1`), the global sum `globalCost f x = ∑ i, f i x`
on `Digraph.directedThreeCycle` (`n = 3`) is NOT `1`-smooth (its sharp smoothness constant is
`n * L = 3` by `globalCost_hasLipschitzGrad`, while `avgCost f` is `1`-smooth by
`avgCost_hasLipschitzGrad`). -/
theorem erratum_assumption2_global_lipschitz :
    let G := Digraph.directedThreeCycle
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1 : ℝ) • (x - 0)
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let L : Fin 3 → ℝ := fun _ ↦ 1
    IsNetworkDigraph G 2 ∧
      HasSmoothStronglyConvexCosts f g μ L ∧
      globalSmoothConst L = 1 ∧
      globalConvexConst μ = 1 ∧
      ¬ TauCeti.HasLipschitzGrad (globalSmoothConst L) (globalCost f)
          (fun x ↦ ∑ i : Fin 3, g i x) ∧
      TauCeti.HasLipschitzGrad 3 (globalCost f) (fun x ↦ ∑ i : Fin 3, g i x) ∧
      TauCeti.HasLipschitzGrad (globalSmoothConst L) (avgCost f) (avgGrad g) := by
  intro G f g μ L
  have hf := (weightedQuad_costs_and_min (V := Fin 3) (fun _ ↦ one_pos)
    (0 : EuclideanSpace ℝ (Fin 1))).1
  obtain ⟨hμ, hL⟩ := globalConst_const (V := Fin 3) 1
  have hnot : ¬ TauCeti.HasLipschitzGrad (globalSmoothConst L) (globalCost f)
      (fun x ↦ ∑ i : Fin 3, g i x) := by
    intro hlip
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hbound := hlip.lipschitz x 0
    have hlhs : ‖(∑ i : Fin 3, g i x) - ∑ i : Fin 3, g i 0‖ = 3 := by
      have hsum : (∑ i : Fin 3, g i x) - ∑ i : Fin 3, g i 0 = (3 : ℝ) • x := by
        simp [g]
        module
      rw [hsum, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnx : ‖x‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [x]
      rw [hnx, mul_one]
    have hrhs : globalSmoothConst L * ‖x - 0‖ = 1 := by
      have hnx : ‖x‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [x]
      rw [hL, sub_zero, hnx, mul_one]
    linarith
  have h3 : TauCeti.HasLipschitzGrad 3 (globalCost f) (fun x ↦ ∑ i : Fin 3, g i x) := by
    have hfg := globalCost_hasLipschitzGrad hf
    have hc3 : (Fintype.card (Fin 3) : ℝ) * globalSmoothConst L = 3 := by
      rw [hL]
      norm_num
    rwa [hc3] at hfg
  exact ⟨isNetworkDigraph_directedThreeCycle, hf, hL, hμ, hnot, h3, avgCost_hasLipschitzGrad hf⟩

/-- Counterexample showing the `n`-scaled step-size interval `α ∈ (n(μ+L)/(4μL), 2n/(μ+L))`
permits divergent trajectories: because `globalCost` scales by `n` relative to `avgCost`, on
`Digraph.directedThreeCycle` (`n = 3, p = 1`) with `f_i(x) = 1/2 ‖x - 10000‖²`,
`α = 21/10 ∈ (3/2, 3)`, `δ = 1/2`, `Δ₀ = 1`, and consensus nonnegative rational start
`x₀ i = 11000`, `theta = 81/100 ∈ (0, 1)`, yet `|x^[1] - x*| = 1100` and `|x^[2] - x*| = 1210`,
violating the unrescaled contraction bound at BOTH `k = 0` and `k = 1` (for both `α̂ = α` and
`α̂ = α / n`). -/
theorem erratum_theorem1_factor_n_divergence :
    let G := Digraph.directedThreeCycle
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (10000 : ℝ))
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1 : ℝ) • (x - xStar)
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ (11000 : ℝ))
    let α : ℝ := 21 / 10
    let δ : ℝ := 1 / 2
    let Δ₀ : ℝ := 1
    IsNetworkDigraph G 2 ∧
      HasSmoothStronglyConvexCosts f g μ L ∧
      IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
      (∀ i : Fin 3, IsRationalNonnegVec (x₀ i)) ∧
      (∀ i j : Fin 3, x₀ i = x₀ j) ∧
      IsValidStepSize 3 (globalConvexConst μ) (globalSmoothConst L) α δ ∧
      theta 3 (globalConvexConst μ) (globalSmoothConst L) α δ = 81 / 100 ∧
      ∃ tr : ℕ → GraDeZoQuCState (Fin 3) (Fin 1),
        IsGraDeZoQuCRun G 2 α 1 2 f g x₀ Δ₀ tr ∧
        (∀ i : Fin 3, (tr 0).terminated i = false ∧ (tr 1).terminated i = false) ∧
        (∀ αHat : ℝ, αHat = α ∨ αHat = α / 3 →
          quantErrorBound 3 αHat (globalSmoothConst L) δ 1 +
            theta 3 (globalConvexConst μ) (globalSmoothConst L) α δ *
              ‖nodeMean (tr 0).x - xStar‖ ^ 2 < ‖nodeMean (tr 1).x - xStar‖ ^ 2 ∧
          quantErrorBound 3 αHat (globalSmoothConst L) δ 1 +
            theta 3 (globalConvexConst μ) (globalSmoothConst L) α δ *
              ‖nodeMean (tr 1).x - xStar‖ ^ 2 < ‖nodeMean (tr 2).x - xStar‖ ^ 2) := by
  intro G xStar f g μ L x₀ α δ Δ₀
  obtain ⟨hf, hp1⟩ := weightedQuad_costs_and_min (V := Fin 3) (fun _ ↦ one_pos) xStar
  obtain ⟨hμ, hL⟩ := globalConst_const (V := Fin 3) 1
  have hvalid : IsValidStepSize 3 (globalConvexConst μ) (globalSmoothConst L) α δ := by
    rw [isValidStepSize_iff, hμ, hL, deltaUpperBound_def]
    norm_num [α, δ]
  have htheta : theta 3 (globalConvexConst μ) (globalSmoothConst L) α δ = 81 / 100 := by
    rw [theta_def, hμ, hL]
    norm_num [α, δ]
  let x₁ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (8900 : ℝ))
  let x₂ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (11210 : ℝ))
  let st₀ := graDeZoQuCInit x₀ Δ₀
  let st₁ : GraDeZoQuCState (Fin 3) (Fin 1) := { st₀ with x := x₁, terminated := fun _ ↦ false }
  let st₂ : GraDeZoQuCState (Fin 3) (Fin 1) := { st₁ with x := x₂, terminated := fun _ ↦ false }
  let pref : ℕ → GraDeZoQuCState (Fin 3) (Fin 1)
    | 0 => st₀
    | 1 => st₁
    | _ => st₂
  have hout0 : IsFtqacConsensusOutput G 2 Δ₀ (gradHalfStep α g st₀.x) x₁ :=
    ftqac_directedThreeCycle_constVal (val := 8900) one_pos 8900 x₁
      (fun i r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim r 0
        simp only [st₀, graDeZoQuCInit_x, gradHalfStep_apply, g, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, x₀, xStar, α]
        norm_num)
      (by norm_num [Δ₀]) (by norm_num [Δ₀]) (by ext i r; norm_num [x₁, Δ₀])
  have hout1 : IsFtqacConsensusOutput G 2 Δ₀ (gradHalfStep α g st₁.x) x₂ :=
    ftqac_directedThreeCycle_constVal (val := 11210) one_pos 11210 x₂
      (fun i r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim r 0
        simp only [st₁, gradHalfStep_apply, g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          x₁, xStar, α]
        norm_num)
      (by norm_num [Δ₀]) (by norm_num [Δ₀]) (by ext i r; norm_num [x₂, Δ₀])
  have hstep0 : IsGraDeZoQuCStep G 2 α 1 2 f g 0 st₀ st₁ :=
    isGraDeZoQuCStep_noStep3 α 1 2 f g 0 st₀ one_pos
      (graDeZoQuCInit_terminated x₀ Δ₀) (graDeZoQuCInit_delta x₀ Δ₀) hout0 fun h ↦ by
        have h0 : x₁ 0 0 = st₀.x 0 0 := congrArg (fun v ↦ v 0) (h 0)
        norm_num [x₁, st₀, graDeZoQuCInit_x, x₀] at h0
  have hstep1 : IsGraDeZoQuCStep G 2 α 1 2 f g 1 st₁ st₂ :=
    isGraDeZoQuCStep_noStep3 α 1 2 f g 1 st₁ one_pos
      (fun _ ↦ rfl) (graDeZoQuCInit_delta x₀ Δ₀) hout1 fun h ↦ by
        have h0 : x₂ 0 0 = st₁.x 0 0 := congrArg (fun v ↦ v 0) (h 0)
        norm_num [x₂, st₁, x₁] at h0
  have hpref_step : ∀ k < 2, IsGraDeZoQuCStep G 2 α 1 2 f g k (pref k) (pref (k + 1)) := by
    intro k hk
    interval_cases k
    · exact hstep0
    · exact hstep1
  have hpref_valid : ValidState (pref 2) :=
    Or.inr ⟨fun _ ↦ rfl, Δ₀, fun i ↦ graDeZoQuCInit_delta x₀ Δ₀ i, one_pos⟩
  obtain ⟨tr, htr, hpref⟩ := exists_graDeZoQuCRun_from_prefix G
    Digraph.isStronglyConnectedWithin_directedThreeCycle α 1 (by decide) f g x₀ Δ₀
    pref rfl hpref_step hpref_valid
  have hp0 : pref 0 = st₀ := rfl
  have hp1' : pref 1 = st₁ := rfl
  have hp2 : pref 2 = st₂ := rfl
  refine ⟨isNetworkDigraph_directedThreeCycle, hf, hp1,
    fun _ ↦ nonneg_rat_const_fin (by norm_num), fun _ _ ↦ rfl, hvalid, htheta, tr, htr, ?_, ?_⟩
  · intro i
    rw [hpref 0 (by decide), hp0, hpref 1 (by decide), hp1']
    exact ⟨graDeZoQuCInit_terminated x₀ Δ₀ i, rfl⟩
  · intro αHat hαHat
    have hx0 : nodeMean (tr 0).x = x₀ 0 := by
      rw [hpref 0 (by decide), hp0, graDeZoQuCInit_x]
      exact nodeMean_const (x₀ 0)
    have hx1 : nodeMean (tr 1).x = x₁ 0 := by
      rw [hpref 1 (by decide), hp1']
      exact nodeMean_const (x₁ 0)
    have hx2 : nodeMean (tr 2).x = x₂ 0 := by
      rw [hpref 2 (by decide), hp2]
      exact nodeMean_const (x₂ 0)
    rw [hx0, hx1, hx2, norm_sq_fin1, norm_sq_fin1, norm_sq_fin1, htheta,
      quantErrorBound_def, hL]
    rcases hαHat with rfl | rfl <;> norm_num [x₀, x₁, x₂, xStar, α, δ]

/-- Counterexample at step `k = 0` under initial non-consensus: even under repaired step sizes
`IsRepairedValidStepSize` (`α = 3/7 ∈ (1/3, 1/2)`, `δ = 1/10`), heterogeneous non-consensus
initial points `x₀ = ![2100, 2100, 0]` (`nodeMean x₀ = xStar = 1400`) yield uniform
`gradHalfStep = 1800` at all nodes, so `‖nodeMean (tr 1).x - xStar‖² = 160000` violates both the
repaired floor `8 * Δ²` and `quantErrorBound` at `k = 0` (whereas `theorem1_step_zero_nonconsensus`
holds cleanly once `nodeMeanDev x₀` is accounted for). -/
theorem erratum_theorem1_step_zero_nonconsensus :
    let G := Digraph.directedThreeCycle
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1400 : ℝ))
    let c : Fin 3 → ℝ := ![1, 1, 3]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ (c i / 2) * ‖x - xStar‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ (c i) • (x - xStar)
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (2100 : ℝ)),
        WithLp.toLp 2 (fun _ ↦ (2100 : ℝ)),
        WithLp.toLp 2 (fun _ ↦ (0 : ℝ))]
    let α : ℝ := 3 / 7
    let δ : ℝ := 1 / 10
    IsNetworkDigraph G 2 ∧
      HasSmoothStronglyConvexCosts f g c c ∧
      IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
      (∀ i : Fin 3, IsRationalNonnegVec (x₀ i)) ∧
      IsRepairedValidStepSize (globalConvexConst c) (globalSmoothConst c) α δ ∧
      repairedTheta (globalConvexConst c) (globalSmoothConst c) α δ = 73 / 98 ∧
      ∃ tr : ℕ → GraDeZoQuCState (Fin 3) (Fin 1),
        IsGraDeZoQuCRun G 2 α 1 2 f g x₀ 1 tr ∧
        nodeMean (tr 0).x = xStar ∧
        (repairedTheta (globalConvexConst c) (globalSmoothConst c) α δ *
            ‖nodeMean (tr 0).x - xStar‖ ^ 2 + 8 * (1 : ℝ) ^ 2 < ‖nodeMean (tr 1).x - xStar‖ ^ 2) ∧
        (∀ αHat : ℝ, αHat = α ∨ αHat = α / 3 →
          repairedTheta (globalConvexConst c) (globalSmoothConst c) α δ *
              ‖nodeMean (tr 0).x - xStar‖ ^ 2 +
            quantErrorBound 3 αHat (globalSmoothConst c) δ 1 <
              ‖nodeMean (tr 1).x - xStar‖ ^ 2) := by
  intro G xStar c f g x₀ α δ
  have hc_pos : ∀ i : Fin 3, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  obtain ⟨hf, hp1⟩ := weightedQuad_costs_and_min hc_pos xStar
  have hrat : ∀ i : Fin 3, IsRationalNonnegVec (x₀ i) := by
    intro i
    fin_cases i
    · rw [isRationalNonnegVec_iff]; intro _; exact ⟨2100, by norm_num, by norm_num [x₀]⟩
    · rw [isRationalNonnegVec_iff]; intro _; exact ⟨2100, by norm_num, by norm_num [x₀]⟩
    · rw [isRationalNonnegVec_iff]; intro _; exact ⟨0, le_rfl, by norm_num [x₀]⟩
  obtain ⟨hμ, hL⟩ := fin3_globalConst_bounds (a := 1) (b := 1) (c := 3) le_rfl (by norm_num)
  have hvalid : IsRepairedValidStepSize (globalConvexConst c) (globalSmoothConst c) α δ := by
    rw [isRepairedValidStepSize_iff, hμ, hL, repairedDeltaUpperBound_def]
    norm_num [α, δ]
  have htheta : repairedTheta (globalConvexConst c) (globalSmoothConst c) α δ = 73 / 98 := by
    rw [repairedTheta_def, hμ, hL]
    norm_num [α, δ]
  let x₁ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1800 : ℝ))
  let st₀ := graDeZoQuCInit x₀ 1
  let st₁ : GraDeZoQuCState (Fin 3) (Fin 1) := { st₀ with x := x₁, terminated := fun _ ↦ false }
  let pref : ℕ → GraDeZoQuCState (Fin 3) (Fin 1)
    | 0 => st₀
    | _ => st₁
  have hout0 : IsFtqacConsensusOutput G 2 1 (gradHalfStep α g st₀.x) x₁ :=
    ftqac_directedThreeCycle_constVal (val := 1800) one_pos 1800 x₁
      (fun i r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim r 0
        fin_cases i <;>
          · simp only [st₀, graDeZoQuCInit_x, gradHalfStep_apply, g, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul, x₀, xStar, c, α]
            norm_num)
      (by norm_num) (by norm_num) (by ext i r; norm_num [x₁])
  have hstep0 : IsGraDeZoQuCStep G 2 α 1 2 f g 0 st₀ st₁ :=
    isGraDeZoQuCStep_noStep3 α 1 2 f g 0 st₀ one_pos
      (graDeZoQuCInit_terminated x₀ 1) (graDeZoQuCInit_delta x₀ 1) hout0 fun h ↦ by
        have h0 : x₁ 0 0 = st₀.x 0 0 := congrArg (fun v ↦ v 0) (h 0)
        norm_num [x₁, st₀, graDeZoQuCInit_x, x₀] at h0
  have hpref_step : ∀ k < 1, IsGraDeZoQuCStep G 2 α 1 2 f g k (pref k) (pref (k + 1)) := by
    intro k hk
    interval_cases k
    exact hstep0
  have hpref_valid : ValidState (pref 1) :=
    Or.inr ⟨fun _ ↦ rfl, 1, fun i ↦ graDeZoQuCInit_delta x₀ 1 i, one_pos⟩
  obtain ⟨tr, htr, hpref⟩ := exists_graDeZoQuCRun_from_prefix G
    Digraph.isStronglyConnectedWithin_directedThreeCycle α 1 (by decide) f g x₀ 1
    pref rfl hpref_step hpref_valid
  have hp0 : pref 0 = st₀ := rfl
  have hp1' : pref 1 = st₁ := rfl
  have hm0 : nodeMean (tr 0).x = xStar := by
    rw [hpref 0 (by decide), hp0, graDeZoQuCInit_x]
    ext r
    obtain rfl : r = 0 := Subsingleton.elim r 0
    rw [nodeMean_def]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    norm_num [x₀, xStar]
  have hm1 : nodeMean (tr 1).x = x₁ 0 := by
    rw [hpref 1 (by decide), hp1']
    exact nodeMean_const (x₁ 0)
  refine ⟨isNetworkDigraph_directedThreeCycle, hf, hp1, hrat, hvalid, htheta, tr, htr,
    hm0, ?_, ?_⟩
  · rw [hm0, hm1, norm_sq_fin1, norm_sq_fin1, htheta]
    norm_num [x₁, xStar]
  · intro αHat hαHat
    rw [hm0, hm1, norm_sq_fin1, norm_sq_fin1, htheta, quantErrorBound_def, hL]
    rcases hαHat with rfl | rfl <;> norm_num [x₁, xStar, α, δ]

/-- Counterexample showing the ambient dimension factor `p` is needed in `quantErrorBound`: on
`Digraph.directedThreeCycle` (`n = 3`) in `ℝ^{1000}` (`p = 1000`) with `f_i(x) = 1/2 ‖x - x*‖²`
(`x* r = 99/100`), `α = 3/4`, `δ = 1/2`, `Δ₀ = 1`, and optimal rational consensus start
`x₀ i = x*`, one step yields `x^[1] = 0` (`‖x^[1] - x*‖² = 980.1`), violating both `8 * Δ²` and
`quantErrorBound` (for both `α̂ = α` and `α̂ = α / 3`), whereas the `p`-scaled bound
`8 * p * Δ² = 8000` in `theorem1_repaired_run` holds. -/
theorem erratum_theorem1_missing_dimension_p :
    let G := Digraph.directedThreeCycle
    let xStar : EuclideanSpace ℝ (Fin 1000) := WithLp.toLp 2 (fun _ ↦ (99 / 100 : ℝ))
    let ones : Fin 3 → ℝ := fun _ ↦ 1
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1000) → ℝ :=
      fun i x ↦ (ones i / 2) * ‖x - xStar‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1000) → EuclideanSpace ℝ (Fin 1000) :=
      fun i x ↦ ones i • (x - xStar)
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1000) := fun _ ↦ xStar
    let α : ℝ := 3 / 4
    let δ : ℝ := 1 / 2
    IsNetworkDigraph G 2 ∧
      HasSmoothStronglyConvexCosts f g ones ones ∧
      IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
      (∀ i : Fin 3, IsRationalNonnegVec (x₀ i)) ∧
      (∀ i j : Fin 3, x₀ i = x₀ j) ∧
      IsRepairedValidStepSize (globalConvexConst ones) (globalSmoothConst ones) α δ ∧
      ∃ tr : ℕ → GraDeZoQuCState (Fin 3) (Fin 1000),
        IsGraDeZoQuCRun G 2 α 1 2 f g x₀ 1 tr ∧
        (repairedTheta (globalConvexConst ones) (globalSmoothConst ones) α δ *
            ‖nodeMean (tr 0).x - xStar‖ ^ 2 + 8 * (1 : ℝ) ^ 2 < ‖nodeMean (tr 1).x - xStar‖ ^ 2) ∧
        (∀ αHat : ℝ, αHat = α ∨ αHat = α / 3 →
          repairedTheta (globalConvexConst ones) (globalSmoothConst ones) α δ *
              ‖nodeMean (tr 0).x - xStar‖ ^ 2 +
            quantErrorBound 3 αHat (globalSmoothConst ones) δ 1 <
              ‖nodeMean (tr 1).x - xStar‖ ^ 2) := by
  intro G xStar ones f g x₀ α δ
  obtain ⟨hf, hp1⟩ := weightedQuad_costs_and_min (V := Fin 3) (fun _ ↦ one_pos) xStar
  have hrat : ∀ i : Fin 3, IsRationalNonnegVec (x₀ i) := by
    intro _
    rw [isRationalNonnegVec_iff]
    intro _
    exact ⟨99 / 100, by norm_num, by norm_num [x₀, xStar]⟩
  obtain ⟨hμ, hL⟩ := globalConst_const (V := Fin 3) 1
  have hvalid : IsRepairedValidStepSize (globalConvexConst ones) (globalSmoothConst ones) α δ := by
    rw [isRepairedValidStepSize_iff, hμ, hL, repairedDeltaUpperBound_def]
    norm_num [α, δ]
  let x₁ : Fin 3 → EuclideanSpace ℝ (Fin 1000) := fun _ ↦ 0
  let st₀ := graDeZoQuCInit x₀ 1
  let st₁ : GraDeZoQuCState (Fin 3) (Fin 1000) := { st₀ with x := x₁, terminated := fun _ ↦ false }
  let pref : ℕ → GraDeZoQuCState (Fin 3) (Fin 1000)
    | 0 => st₀
    | _ => st₁
  have hout0 : IsFtqacConsensusOutput G 2 1 (gradHalfStep α g st₀.x) x₁ :=
    ftqac_directedThreeCycle_constVal (val := 99 / 100) one_pos 0 x₁
      (fun i r ↦ by simp [st₀, graDeZoQuCInit_x, gradHalfStep_apply, g, ones, x₀, xStar])
      (by norm_num) (by norm_num) (by ext i r; simp [x₁])
  have hstep0 : IsGraDeZoQuCStep G 2 α 1 2 f g 0 st₀ st₁ :=
    isGraDeZoQuCStep_noStep3 α 1 2 f g 0 st₀ one_pos
      (graDeZoQuCInit_terminated x₀ 1) (graDeZoQuCInit_delta x₀ 1) hout0 fun h ↦ by
        have h0 : x₁ 0 0 = st₀.x 0 0 := congrArg (fun v ↦ v 0) (h 0)
        norm_num [x₁, st₀, graDeZoQuCInit_x, x₀, xStar] at h0
  have hpref_step : ∀ k < 1, IsGraDeZoQuCStep G 2 α 1 2 f g k (pref k) (pref (k + 1)) := by
    intro k hk
    interval_cases k
    exact hstep0
  have hpref_valid : ValidState (pref 1) :=
    Or.inr ⟨fun _ ↦ rfl, 1, fun i ↦ graDeZoQuCInit_delta x₀ 1 i, one_pos⟩
  obtain ⟨tr, htr, hpref⟩ := exists_graDeZoQuCRun_from_prefix G
    Digraph.isStronglyConnectedWithin_directedThreeCycle α 1 (by decide) f g x₀ 1
    pref rfl hpref_step hpref_valid
  have hp0 : pref 0 = st₀ := rfl
  have hp1' : pref 1 = st₁ := rfl
  have hdist0 : ‖nodeMean (tr 0).x - xStar‖ ^ 2 = 0 := by
    rw [hpref 0 (by decide), hp0, graDeZoQuCInit_x]
    have hm : nodeMean x₀ = xStar := nodeMean_const xStar
    rw [hm, sub_self, norm_zero, sq, mul_zero]
  have hdist1 : ‖nodeMean (tr 1).x - xStar‖ ^ 2 = 9801 / 10 := by
    rw [hpref 1 (by decide), hp1']
    have hm : nodeMean st₁.x = (0 : EuclideanSpace ℝ (Fin 1000)) := nodeMean_const 0
    rw [hm, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
    simp only [xStar, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨isNetworkDigraph_directedThreeCycle, hf, hp1,
    hrat, fun _ _ ↦ rfl, hvalid, tr, htr, ?_, ?_⟩
  · rw [hdist0, hdist1, mul_zero, zero_add]
    norm_num
  · intro αHat hαHat
    rw [hdist0, hdist1, mul_zero, zero_add, quantErrorBound_def, hL]
    rcases hαHat with rfl | rfl <;> norm_num [α, δ]

/-- Counterexample showing both `IsValidStepSize` and `IsRepairedValidStepSize` become empty for
high condition numbers `L / μ ≥ 3 + 2√2`: whenever `L² - 6 μ L + μ² ≥ 0` (in particular
`L ≥ 6 μ`), both step-size intervals are empty, even on a valid heterogeneous system on
`Digraph.directedThreeCycle` (`μ = ![1, 1, 6]`), whereas `theorem1_full_range_run` converges for
every `α ∈ (0, 2 / (μG + LG)) = (0, 2 / 7)`. -/
theorem erratum_empty_alpha_interval_high_cond :
    (∀ (n : ℕ) {μ L : ℝ}, 1 ≤ n → 0 < μ → 0 < L → 0 ≤ L ^ 2 - 6 * μ * L + μ ^ 2 →
      ∀ α δ : ℝ, ¬ IsValidStepSize n μ L α δ ∧ ¬ IsRepairedValidStepSize μ L α δ) ∧
    (let G := Digraph.directedThreeCycle
     let c : Fin 3 → ℝ := ![1, 1, 6]
     let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ (c i / 2) * ‖x - 0‖ ^ 2
     let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
       fun i x ↦ (c i) • (x - 0)
     IsNetworkDigraph G 2 ∧
       HasSmoothStronglyConvexCosts f g c c ∧
       globalConvexConst c = 1 ∧
       globalSmoothConst c = 6 ∧
       (∀ α δ : ℝ, ¬ IsValidStepSize 3 (globalConvexConst c) (globalSmoothConst c) α δ ∧
         ¬ IsRepairedValidStepSize (globalConvexConst c) (globalSmoothConst c) α δ) ∧
       (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 2 / (globalConvexConst c + globalSmoothConst c))) := by
  have hgen : ∀ (n : ℕ) {μ L : ℝ}, 1 ≤ n → 0 < μ → 0 < L → 0 ≤ L ^ 2 - 6 * μ * L + μ ^ 2 →
      ∀ α δ : ℝ, ¬ IsValidStepSize n μ L α δ ∧ ¬ IsRepairedValidStepSize μ L α δ := by
    intro n μ L hn hμ hL hquad α δ
    have hnot_n : ¬ (n : ℝ) * (μ + L) / (4 * μ * L) < 2 * (n : ℝ) / (μ + L) := by
      rw [alphaInterval_nonempty_iff hn hμ hL]
      linarith
    have hnot_1 : ¬ (μ + L) / (4 * μ * L) < 2 / (μ + L) := by
      have ha : ((1 : ℕ) : ℝ) * (μ + L) / (4 * μ * L) < 2 * ((1 : ℕ) : ℝ) / (μ + L) ↔
          L ^ 2 - 6 * μ * L + μ ^ 2 < 0 := alphaInterval_nonempty_iff le_rfl hμ hL
      norm_num at ha
      rw [ha]
      linarith
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [isValidStepSize_iff] at h
      exact hnot_n (lt_trans h.1 h.2.1)
    · rw [isRepairedValidStepSize_iff] at h
      exact hnot_1 (lt_trans h.1 h.2.1)
  refine ⟨hgen, ?_⟩
  intro G c f g
  have hc_pos : ∀ i : Fin 3, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hf := (weightedQuad_costs_and_min hc_pos (0 : EuclideanSpace ℝ (Fin 1))).1
  obtain ⟨hμ, hL⟩ := fin3_globalConst_bounds (a := 1) (b := 1) (c := 6) le_rfl (by norm_num)
  refine ⟨isNetworkDigraph_directedThreeCycle, hf, hμ, hL, ?_, ?_⟩
  · intro α δ
    rw [hμ, hL]
    exact hgen 3 (by decide) one_pos (by norm_num) (by norm_num) α δ
  · rw [hμ, hL]
    norm_num

/-- Counterexample showing `ε_s = 0` permits premature termination under non-strict `≤ ε_s`
cost-difference voting: on `Digraph.directedThreeCycle` (`n = 3`) with `f_i(x) = 1/2 ‖x - 1‖²`
(`x* = 1`), `α = 1/2`, `Δ₀ = 10`, `c_r = 2`, `ε_s = 0`, and consensus start `x₀ = 3`, step `0`
jumps to `x^[1] = 0`, step `1` repeats `x^[2] = 0` and triggers quantization refinement
(`Δ ← 5`, `xPrevConv ← 0`), and step `2` again repeats `x^[3] = 0` where
`|f_i(0) - f_i(0)| = 0 ≤ 0 = ε_s`, terminating permanently at `k = 2` with `‖x^[k] - x*‖ = 1 > 0`
for all `k ≥ 3`. -/
theorem erratum_remark2_zero_eps_early_termination :
    let G := Digraph.directedThreeCycle
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1 : ℝ) • (x - xStar)
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
    let α : ℝ := 1 / 2
    let εs : ℝ := 0
    let Δ₀ : ℝ := 10
    IsNetworkDigraph G 2 ∧
      HasSmoothStronglyConvexCosts f g μ L ∧
      IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
      (∀ i : Fin 3, IsRationalNonnegVec (x₀ i)) ∧
      (∀ i j : Fin 3, x₀ i = x₀ j) ∧
      0 < α ∧ α < 2 / (globalConvexConst μ + globalSmoothConst L) ∧
      ∃ tr : ℕ → GraDeZoQuCState (Fin 3) (Fin 1),
        IsGraDeZoQuCRun G 2 α εs 2 f g x₀ Δ₀ tr ∧
        ∀ k ≥ 3, ∀ i : Fin 3,
          (tr k).terminated i = true ∧
          (tr k).x i = 0 ∧
          ‖(tr k).x i - xStar‖ = 1 := by
  intro G xStar f g μ L x₀ α εs Δ₀
  obtain ⟨hf, hp1⟩ := weightedQuad_costs_and_min (V := Fin 3) (fun _ ↦ one_pos) xStar
  obtain ⟨hμ, hL⟩ := globalConst_const (V := Fin 3) 1
  let z0 : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let st₀ := graDeZoQuCInit x₀ Δ₀
  let st₁ : GraDeZoQuCState (Fin 3) (Fin 1) := { st₀ with x := z0, terminated := fun _ ↦ false }
  let st₂ : GraDeZoQuCState (Fin 3) (Fin 1) :=
    { x := z0
      xPrevConv := z0
      ind := fun i ↦ st₁.ind i + 1
      gamma := fun i ↦ Function.update (st₁.gamma i) (st₁.ind i + 1) 1
      S := fun i ↦ insert 1 (st₁.S i)
      delta := fun _ ↦ 5
      vot := fun _ ↦ 1
      flag := fun _ ↦ 1
      terminated := fun _ ↦ false }
  let st₃ : GraDeZoQuCState (Fin 3) (Fin 1) :=
    { x := z0
      xPrevConv := z0
      ind := fun i ↦ st₂.ind i + 1
      gamma := fun i ↦ Function.update (st₂.gamma i) (st₂.ind i + 1) 2
      S := fun i ↦ insert 2 (st₂.S i)
      delta := fun _ ↦ 5
      vot := fun _ ↦ 0
      flag := fun _ ↦ 0
      terminated := fun _ ↦ true }
  let pref : ℕ → GraDeZoQuCState (Fin 3) (Fin 1)
    | 0 => st₀
    | 1 => st₁
    | 2 => st₂
    | _ => st₃
  have hout0 : IsFtqacConsensusOutput G 2 Δ₀ (gradHalfStep α g st₀.x) z0 :=
    ftqac_directedThreeCycle_constVal (val := 2) (by norm_num [Δ₀]) 0 z0
      (fun i r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim r 0
        simp only [st₀, graDeZoQuCInit_x, gradHalfStep_apply, g, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, x₀, xStar, α]
        norm_num)
      (by norm_num [Δ₀]) (by norm_num [Δ₀]) (by ext i r; simp [z0])
  have hout1 : IsFtqacConsensusOutput G 2 10 (gradHalfStep α g z0) z0 :=
    ftqac_directedThreeCycle_constVal (val := 1 / 2) (by norm_num) 0 z0
      (fun i r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim r 0
        simp only [gradHalfStep_apply, g, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, z0, xStar, α]
        norm_num)
      (by norm_num) (by norm_num) (by ext i r; simp [z0])
  have hout2 : IsFtqacConsensusOutput G 2 5 (gradHalfStep α g z0) z0 :=
    ftqac_directedThreeCycle_constVal (val := 1 / 2) (by norm_num) 0 z0
      (fun i r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim r 0
        simp only [gradHalfStep_apply, g, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, z0, xStar, α]
        norm_num)
      (by norm_num) (by norm_num) (by ext i r; simp [z0])
  have hstep0 : IsGraDeZoQuCStep G 2 α εs 2 f g 0 st₀ st₁ :=
    isGraDeZoQuCStep_noStep3 α εs 2 f g 0 st₀ (by norm_num [Δ₀])
      (graDeZoQuCInit_terminated x₀ Δ₀) (graDeZoQuCInit_delta x₀ Δ₀) hout0 fun h ↦ by
        have h0 : z0 0 0 = st₀.x 0 0 := congrArg (fun v ↦ v 0) (h 0)
        norm_num [z0, st₀, graDeZoQuCInit_x, x₀] at h0
  have hstep1 : IsGraDeZoQuCStep G 2 α εs 2 f g 1 st₁ st₂ := by
    rw [isGraDeZoQuCStep_def]
    refine Or.inr ⟨fun _ ↦ rfl, 10, fun i ↦ graDeZoQuCInit_delta x₀ Δ₀ i, by norm_num, z0,
      hout1, fun _ ↦ rfl, Or.inl ⟨fun _ ↦ rfl, fun i ↦ Or.inr ⟨?_, rfl⟩, fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · simp only [f, st₁, st₀, graDeZoQuCInit_xPrevConv, x₀, z0, xStar, εs]
      have hn3 : ‖x₀ i - xStar‖ ^ 2 = 4 := by
        rw [norm_sq_fin1]
        norm_num [x₀, xStar]
      have hn0 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - xStar‖ ^ 2 = 1 := by
        rw [norm_sq_fin1]
        norm_num [xStar]
      rw [hn3, hn0]
      norm_num
    · rw [G.iterate_maxFloodStep_eq_sup' Digraph.isStronglyConnectedWithin_directedThreeCycle]
      exact (Finset.sup'_const Finset.univ_nonempty (1 : ℤ)).symm
    · refine ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by simp [st₂], rfl, ?_⟩⟩
      change (5 : ℝ) = (graDeZoQuCInit x₀ 10).delta i / ((2 : ℕ) : ℝ)
      rw [graDeZoQuCInit_delta]
      norm_num
  have hstep2 : IsGraDeZoQuCStep G 2 α εs 2 f g 2 st₂ st₃ := by
    rw [isGraDeZoQuCStep_def]
    refine Or.inr ⟨fun _ ↦ rfl, 5, fun _ ↦ rfl, by norm_num, z0, hout2, fun _ ↦ rfl,
      Or.inl ⟨fun _ ↦ rfl, fun i ↦ Or.inl ⟨?_, rfl⟩, fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · simp [st₂, z0, εs]
    · rw [G.iterate_maxFloodStep_eq_sup' Digraph.isStronglyConnectedWithin_directedThreeCycle]
      exact (Finset.sup'_const Finset.univ_nonempty (0 : ℤ)).symm
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have hpref_step : ∀ k < 3, IsGraDeZoQuCStep G 2 α εs 2 f g k (pref k) (pref (k + 1)) := by
    intro k hk
    interval_cases k
    · exact hstep0
    · exact hstep1
    · exact hstep2
  have hpref_valid : ValidState (pref 3) := Or.inl fun _ ↦ rfl
  obtain ⟨tr, htr, hpref⟩ := exists_graDeZoQuCRun_from_prefix G
    Digraph.isStronglyConnectedWithin_directedThreeCycle α εs (by decide) f g x₀ Δ₀
    pref rfl hpref_step hpref_valid
  refine ⟨isNetworkDigraph_directedThreeCycle, hf, hp1,
    fun _ ↦ nonneg_rat_const_fin (by norm_num), fun _ _ ↦ rfl, ?_, ?_, tr, htr, ?_⟩
  · norm_num [α]
  · rw [hμ, hL]
    norm_num [α]
  · have hp3 : pref 3 = st₃ := rfl
    have htr3 : ∀ m : ℕ, tr (3 + m) = st₃ := by
      intro m
      induction m with
      | zero => exact (hpref 3 (le_refl 3)).trans hp3
      | succ m ih =>
        have htr' := htr
        rw [isGraDeZoQuCRun_def] at htr'
        have hk := htr'.2 (3 + m)
        rw [isGraDeZoQuCStep_def, ih] at hk
        rcases hk with ⟨_, heq⟩ | ⟨hact, _⟩
        · simpa [Nat.add_assoc] using heq
        · exact False.elim (by simpa [st₃] using hact (0 : Fin 3))
    intro k hk i
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 3 + m := ⟨k - 3, by omega⟩
    rw [htr3 m]
    refine ⟨rfl, rfl, ?_⟩
    have hsq : ‖z0 i - xStar‖ ^ 2 = 1 := by
      rw [norm_sq_fin1]
      norm_num [z0, xStar]
    rw [← Real.sqrt_sq (norm_nonneg (z0 i - xStar)), hsq]
    norm_num

end Counterexamples

/-! ### Non-Vacuity and Parameter Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on `Digraph.directedThreeCycle` (`D = 2`, `¬ G.IsSymmetric`, `n = 3`)
in `ℝ²` (`p = 2`) with heterogeneous local quadratic costs (`μ = L = ![1, 3/2, 2]`, minimizer
`(1, 2)`), satisfying all hypotheses of `theorem1_repaired_run` (`α = 1/2`, `δ = 1/2`,
`repairedTheta = 5/6 ∈ (0, 1)`) and admitting a full trajectory via `exists_graDeZoQuCRun`. -/
theorem repairedStepSize_joint_witness :
    let G := Digraph.directedThreeCycle
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let c : Fin 3 → ℝ := ![1, 3 / 2, 2]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ (c i / 2) * ‖x - xStar‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ (c i) • (x - xStar)
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    IsNetworkDigraph G 2 ∧
      ¬ G.IsSymmetric ∧
      HasSmoothStronglyConvexCosts f g c c ∧
      IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
      (∀ i : Fin 3, IsRationalNonnegVec (x₀ i)) ∧
      globalConvexConst c = 1 ∧
      globalSmoothConst c = 2 ∧
      IsRepairedValidStepSize (globalConvexConst c) (globalSmoothConst c) α δ ∧
      repairedTheta (globalConvexConst c) (globalSmoothConst c) α δ = 5 / 6 ∧
      ∃ tr : ℕ → GraDeZoQuCState (Fin 3) (Fin 2),
        IsGraDeZoQuCRun G 2 α (1 / 100) 10 f g x₀ (1 / 10) tr := by
  intro G xStar c f g x₀ α δ
  have hc_pos : ∀ i : Fin 3, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  obtain ⟨hf, hp1⟩ := weightedQuad_costs_and_min hc_pos xStar
  have hrat : ∀ i : Fin 3, IsRationalNonnegVec (x₀ i) := by
    intro _
    rw [isRationalNonnegVec_iff]
    intro _
    exact ⟨0, le_rfl, by simp [x₀]⟩
  obtain ⟨hμ, hL⟩ := fin3_globalConst_bounds (a := 1) (b := 3 / 2) (c := 2) (by norm_num)
    (by norm_num)
  have hvalid : IsRepairedValidStepSize (globalConvexConst c) (globalSmoothConst c) α δ := by
    rw [isRepairedValidStepSize_iff, hμ, hL, repairedDeltaUpperBound_def]
    norm_num [α, δ]
  have htheta : repairedTheta (globalConvexConst c) (globalSmoothConst c) α δ = 5 / 6 := by
    rw [repairedTheta_def, hμ, hL]
    norm_num [α, δ]
  exact ⟨isNetworkDigraph_directedThreeCycle, Digraph.not_isSymmetric_directedThreeCycle, hf, hp1,
    hrat, hμ, hL, hvalid, htheta, exists_graDeZoQuCRun G
      Digraph.isStronglyConnectedWithin_directedThreeCycle α (1 / 100) (by decide) f g x₀
      (by norm_num)⟩

/-- Heterogeneous quadratic-cost witness on `Digraph.directedThreeCycle` (`D = 2`) with
`f_i(x) = 1/2 β_i ‖x - 3‖²`, `β = ![1, 2, 5]`, `α = 0.12 = 3/25`, `Δ₀ = 0.001`, `ε_s = 0.003`,
`c_r = 10`, and non-consensus initial estimates `x₀ = ![1, 2, 5]`: all hypotheses of
`theorem1_full_range_run`, `theorem1_step_zero_nonconsensus`, and
`remark2_exact_convergence_of_infinite_zooming` hold with `fullRangeRate 1 5 (3/25) = 9/10`, while
`α = 0.12` lies outside both `IsValidStepSize` and `IsRepairedValidStepSize`. -/
theorem secV_quadratic_witness :
    let G := Digraph.directedThreeCycle
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
    let β : Fin 3 → ℝ := ![1, 2, 5]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ (β i / 2) * ‖x - xStar‖ ^ 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ (β i) • (x - xStar)
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
        WithLp.toLp 2 (fun _ ↦ (2 : ℝ)),
        WithLp.toLp 2 (fun _ ↦ (5 : ℝ))]
    let α : ℝ := 3 / 25
    IsNetworkDigraph G 2 ∧
      HasSmoothStronglyConvexCosts f g β β ∧
      IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
      (∀ i : Fin 3, IsRationalNonnegVec (x₀ i)) ∧
      globalConvexConst β = 1 ∧
      globalSmoothConst β = 5 ∧
      0 < α ∧ α < 2 / (globalConvexConst β + globalSmoothConst β) ∧
      fullRangeRate (globalConvexConst β) (globalSmoothConst β) α = 9 / 10 ∧
      (∀ δ : ℝ, ¬ IsValidStepSize 3 (globalConvexConst β) (globalSmoothConst β) α δ ∧
        ¬ IsRepairedValidStepSize (globalConvexConst β) (globalSmoothConst β) α δ) ∧
      ∃ tr : ℕ → GraDeZoQuCState (Fin 3) (Fin 1),
        IsGraDeZoQuCRun G 2 α (3 / 1000) 10 f g x₀ (1 / 1000) tr := by
  intro G xStar β f g x₀ α
  have hβ_pos : ∀ i : Fin 3, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  obtain ⟨hf, hp1⟩ := weightedQuad_costs_and_min hβ_pos xStar
  have hrat : ∀ i : Fin 3, IsRationalNonnegVec (x₀ i) := by
    intro i
    fin_cases i
    · rw [isRationalNonnegVec_iff]; intro _; exact ⟨1, by norm_num, by norm_num [x₀]⟩
    · rw [isRationalNonnegVec_iff]; intro _; exact ⟨2, by norm_num, by norm_num [x₀]⟩
    · rw [isRationalNonnegVec_iff]; intro _; exact ⟨5, by norm_num, by norm_num [x₀]⟩
  obtain ⟨hμ, hL⟩ := fin3_globalConst_bounds (a := 1) (b := 2) (c := 5) (by norm_num)
    (by norm_num)
  refine ⟨isNetworkDigraph_directedThreeCycle, hf, hp1, hrat, hμ, hL,
    by norm_num [α], ?_, ?_, ?_, exists_graDeZoQuCRun G
      Digraph.isStronglyConnectedWithin_directedThreeCycle α (3 / 1000) (by decide) f g x₀
      (by norm_num)⟩
  · rw [hμ, hL]
    norm_num [α]
  · rw [hμ, hL, fullRangeRate_def]
    norm_num [α]
  · intro δ
    rw [hμ, hL, isValidStepSize_iff, isRepairedValidStepSize_iff]
    constructor <;> intro h <;> norm_num [α] at h

/-- Twenty-node parameter witness on a loopless strongly connected directed cycle `G₀` (`D = 19`)
with `μ_i ∈ [1, 5]` (`μ = 1, L = 5`) and `α = 0.12`: `IsLooplessStronglyConnectedNetwork G₀ 19`
and `0 < α < 2 / (μ + L)` hold (`fullRangeRate = 9/10`), whereas both
`IsValidStepSize 20 1 5 (3/25) δ` and `IsRepairedValidStepSize 1 5 (3/25) δ` fail. -/
theorem secV_twentyNode_parameter_witness :
    let G₀ : Digraph (Fin 20) := { Adj := fun u v ↦ v = u + 1 }
    let G := G₀ ⊔ Digraph.diagDigraph (Fin 20)
    let μ : Fin 20 → ℝ := fun i ↦ if i.val = 0 then 1 else 5
    let f : Fin 20 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ (μ i / 2) * ‖x - 0‖ ^ 2
    let g : Fin 20 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ (μ i) • (x - 0)
    IsLooplessStronglyConnectedNetwork G₀ 19 ∧
      IsNetworkDigraph G 19 ∧
      HasSmoothStronglyConvexCosts f g μ μ ∧
      globalConvexConst μ = 1 ∧
      globalSmoothConst μ = 5 ∧
      (0 < (3 / 25 : ℝ) ∧ (3 / 25 : ℝ) < 2 / (globalConvexConst μ + globalSmoothConst μ)) ∧
      fullRangeRate (globalConvexConst μ) (globalSmoothConst μ) (3 / 25) = 9 / 10 ∧
      (∀ δ : ℝ, ¬ IsValidStepSize 20 (globalConvexConst μ) (globalSmoothConst μ) (3 / 25) δ ∧
        ¬ IsRepairedValidStepSize (globalConvexConst μ) (globalSmoothConst μ) (3 / 25) δ) := by
  intro G₀ G μ f g
  have hloop : G₀.IsLoopless := by
    intro u h
    dsimp [G₀] at h
    have hv := congrArg Fin.val h
    have h1 : (u + 1).val = (u.val + 1) % 20 := Fin.val_add u 1
    omega
  have hconn : ∀ u v : Fin 20, Relation.ReflTransGen G₀.Adj u v := by
    intro u v
    let step : Fin 20 → Fin 20 := fun x ↦ x + 1
    have hwalk : ∀ d : ℕ, ∀ w : Fin 20, Relation.ReflTransGen G₀.Adj w (step^[d] w) := by
      intro d w
      induction d with
      | zero => exact .refl
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail rfl
    have hval : ∀ d : ℕ, ∀ w : Fin 20, (step^[d] w).val = (w.val + d) % 20 := by
      intro d w
      induction d with
      | zero => simp [Nat.mod_eq_of_lt w.isLt]
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        have hadd : (step^[d] w + 1).val = ((step^[d] w).val + 1) % 20 := Fin.val_add _ 1
        dsimp only [step]
        rw [hadd, ih]
        omega
    let d : ℕ := (20 + v.val - u.val) % 20
    have hfin : step^[d] u = v := by
      apply Fin.ext
      rw [hval d u]
      omega
    exact hfin ▸ hwalk d u
  have hnet0 : IsLooplessStronglyConnectedNetwork G₀ 19 := by
    simpa using exists_isLooplessStronglyConnectedNetwork_of_stronglyConnected G₀ (by decide)
      hloop hconn
  have hμ_pos : ∀ i : Fin 20, 0 < μ i := fun i ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hf := (weightedQuad_costs_and_min hμ_pos (0 : EuclideanSpace ℝ (Fin 1))).1
  have hμ : globalConvexConst μ = 1 := by
    rw [globalConvexConst_def]
    apply le_antisymm
    · exact (Finset.inf'_le μ (Finset.mem_univ (0 : Fin 20))).trans_eq (by simp [μ])
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      dsimp [μ]
      split_ifs <;> norm_num
  have hL : globalSmoothConst μ = 5 := by
    rw [globalSmoothConst_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      dsimp [μ]
      split_ifs <;> norm_num
    · exact (Finset.le_sup' μ (Finset.mem_univ (1 : Fin 20))).trans_eq' (by simp [μ])
  refine ⟨hnet0, isLooplessStronglyConnectedNetwork_diag_isNetworkDigraph hnet0, hf, hμ, hL,
    ⟨by norm_num, by rw [hμ, hL]; norm_num⟩, by rw [hμ, hL, fullRangeRate_def]; norm_num,
    fun δ ↦ ?_⟩
  rw [hμ, hL, isValidStepSize_iff, isRepairedValidStepSize_iff]
  constructor <;> intro h <;> norm_num at h

end NonVacuityWitnesses

end Papers.arxiv_2309_04588

end
