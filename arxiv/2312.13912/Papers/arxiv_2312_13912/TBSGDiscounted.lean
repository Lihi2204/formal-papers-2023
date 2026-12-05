module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Discounted Turn-Based Stochastic Games and Cramer Rationality

This module proves:
* Banach contraction and existence/uniqueness of the discounted Shapley fixed point
  (`shapleyOp_contracting`, `tbsgDiscValue`),
* Pure positional determinacy of finite TBSGs under discounted-sum objectives (the discounted
  half of Theorem 1 / `\label{thm:determinacy}` of `arXiv:2312.13912`),
* Exact Cramer/adjugate rationality of pure positional discounted values
  `v_γ(σ, π)(s) = numPoly(γ) / denomPoly(γ)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2312_13912

section DiscountedShapley

variable {S A : Type*} [Fintype S] [Fintype A]

/-- One-step Bellman backup `r(s, a) + γ * ∑ s', δ(s, a)(s') * v(s')`. -/
noncomputable def bellmanStep (G : TBSG S A) (γ : ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  G.reward s a + γ * ∑ s' : S, pmfToReal (G.trans s a) s' * v s'

/-- Expansion of `bellmanStep`. -/
theorem bellmanStep_eq (G : TBSG S A) (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    bellmanStep G γ v s a =
      G.reward s a + γ * ∑ s' : S, pmfToReal (G.trans s a) s' * v s' := by rfl

/-- Shapley/Bellman operator `T_γ` on `S → ℝ` for a TBSG `G`. -/
noncomputable def shapleyOp (G : TBSG S A) (γ : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  if G.isMax s = true then
    (G.avail s).sup' (G.avail_nonempty s) (bellmanStep G γ v s)
  else
    (G.avail s).inf' (G.avail_nonempty s) (bellmanStep G γ v s)

/-- `shapleyOp` at a Max state equals the maximum `bellmanStep` over available actions. -/
theorem shapleyOp_of_isMax (G : TBSG S A) (γ : ℝ) (v : S → ℝ) (s : S)
    (hs : G.isMax s = true) :
    shapleyOp G γ v s = (G.avail s).sup' (G.avail_nonempty s) (bellmanStep G γ v s) := by
  simp [shapleyOp, hs]

/-- `shapleyOp` at a Min state equals the minimum `bellmanStep` over available actions. -/
theorem shapleyOp_of_isMin (G : TBSG S A) (γ : ℝ) (v : S → ℝ) (s : S)
    (hs : G.isMax s = false) :
    shapleyOp G γ v s = (G.avail s).inf' (G.avail_nonempty s) (bellmanStep G γ v s) := by
  simp [shapleyOp, hs]

/-- Monotonicity of `bellmanStep` in `v` for `0 ≤ γ`. -/
theorem bellmanStep_mono (G : TBSG S A) {γ : ℝ} (hγ : 0 ≤ γ) {u v : S → ℝ}
    (huv : ∀ s, u s ≤ v s) (s : S) (a : A) :
    bellmanStep G γ u s a ≤ bellmanStep G γ v s a := by
  unfold bellmanStep
  gcongr with s'
  · exact pmfToReal_nonneg _ _
  · exact huv s'

/-- Monotonicity of `shapleyOp` in `v` for `0 ≤ γ`. -/
theorem shapleyOp_mono (G : TBSG S A) {γ : ℝ} (hγ : 0 ≤ γ) {u v : S → ℝ}
    (huv : ∀ s, u s ≤ v s) (s : S) :
    shapleyOp G γ u s ≤ shapleyOp G γ v s := by
  unfold shapleyOp
  split_ifs
  · exact Finset.sup'_le _ _ fun a ha ↦
      (bellmanStep_mono G hγ huv s a).trans (Finset.le_sup' (bellmanStep G γ v s) ha)
  · exact Finset.le_inf' _ _ fun a ha ↦
      (Finset.inf'_le (bellmanStep G γ u s) ha).trans (bellmanStep_mono G hγ huv s a)

private lemma abs_sup'_sub_sup'_le {α : Type*} {t : Finset α} (ht : t.Nonempty)
    (f g : α → ℝ) {c : ℝ} (hfg : ∀ a ∈ t, |f a - g a| ≤ c) :
    |t.sup' ht f - t.sup' ht g| ≤ c := by
  rw [abs_le]
  constructor
  · have : t.sup' ht g ≤ t.sup' ht f + c := Finset.sup'_le ht _ fun a ha ↦ by
      have h1 := (abs_le.mp (hfg a ha)).1
      have h2 := Finset.le_sup' f ha
      linarith
    linarith
  · have : t.sup' ht f ≤ t.sup' ht g + c := Finset.sup'_le ht _ fun a ha ↦ by
      have h1 := (abs_le.mp (hfg a ha)).2
      have h2 := Finset.le_sup' g ha
      linarith
    linarith

private lemma abs_inf'_sub_inf'_le {α : Type*} {t : Finset α} (ht : t.Nonempty)
    (f g : α → ℝ) {c : ℝ} (hfg : ∀ a ∈ t, |f a - g a| ≤ c) :
    |t.inf' ht f - t.inf' ht g| ≤ c := by
  rw [abs_le]
  constructor
  · have : t.inf' ht g - c ≤ t.inf' ht f := Finset.le_inf' ht _ fun a ha ↦ by
      have h1 := (abs_le.mp (hfg a ha)).1
      have h2 := Finset.inf'_le g ha
      linarith
    linarith
  · have : t.inf' ht f - c ≤ t.inf' ht g := Finset.le_inf' ht _ fun a ha ↦ by
      have h1 := (abs_le.mp (hfg a ha)).2
      have h2 := Finset.inf'_le f ha
      linarith
    linarith

/-- For `0 ≤ γ < 1`, the Shapley operator `shapleyOp G γ` is a `γ`-contraction on `S → ℝ`. -/
theorem shapleyOp_contracting (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (shapleyOp G γ) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (shapleyOp G γ u) (shapleyOp G γ v) ≤ γ * dist u v
  rw [dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
  intro s
  have hstep : ∀ a ∈ G.avail s,
      |bellmanStep G γ u s a - bellmanStep G γ v s a| ≤ γ * dist u v := by
    intro a _
    unfold bellmanStep
    have hdiff :
        (G.reward s a + γ * ∑ s' : S, pmfToReal (G.trans s a) s' * u s') -
          (G.reward s a + γ * ∑ s' : S, pmfToReal (G.trans s a) s' * v s') =
          γ * ∑ s' : S, pmfToReal (G.trans s a) s' * (u s' - v s') := by
      have hsub :
          (∑ s' : S, pmfToReal (G.trans s a) s' * u s') -
            (∑ s' : S, pmfToReal (G.trans s a) s' * v s') =
            ∑ s' : S, pmfToReal (G.trans s a) s' * (u s' - v s') := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ ↦ (mul_sub _ _ _).symm
      linear_combination γ * hsub
    rw [hdiff, abs_mul, abs_of_nonneg hγ0]
    gcongr
    calc
      |∑ s' : S, pmfToReal (G.trans s a) s' * (u s' - v s')|
        ≤ ∑ s' : S, |pmfToReal (G.trans s a) s' * (u s' - v s')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, pmfToReal (G.trans s a) s' * dist u v := by
          gcongr with s'
          rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
          gcongr
          · exact pmfToReal_nonneg _ _
          · simpa [Real.dist_eq] using dist_le_pi_dist u v s'
      _ = (∑ s' : S, pmfToReal (G.trans s a) s') * dist u v := (Finset.sum_mul ..).symm
      _ = dist u v := by rw [sum_pmfToReal, one_mul]
  rw [Real.dist_eq]
  unfold shapleyOp
  split_ifs
  · exact abs_sup'_sub_sup'_le (G.avail_nonempty s) _ _ hstep
  · exact abs_inf'_sub_inf'_le (G.avail_nonempty s) _ _ hstep

/-- Unique fixed point `v*_γ : S → ℝ` of the discounted Shapley operator `shapleyOp G γ`. -/
noncomputable def tbsgDiscValue (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : S → ℝ :=
  (shapleyOp_contracting G hγ0 hγ1).fixedPoint (shapleyOp G γ)

/-- Value iteration convergence: `(shapleyOp G γ)^[n] u → tbsgDiscValue G hγ0 hγ1`. -/
theorem tendsto_iterate_shapleyOp (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (u : S → ℝ) :
    Tendsto (fun n ↦ (shapleyOp G γ)^[n] u) atTop (𝓝 (tbsgDiscValue G hγ0 hγ1)) :=
  (shapleyOp_contracting G hγ0 hγ1).tendsto_iterate_fixedPoint u

/-- `tbsgDiscValue` is a fixed point of `shapleyOp`. -/
theorem shapleyOp_tbsgDiscValue (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    shapleyOp G γ (tbsgDiscValue G hγ0 hγ1) = tbsgDiscValue G hγ0 hγ1 :=
  (shapleyOp_contracting G hγ0 hγ1).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `shapleyOp`. -/
theorem tbsgDiscValue_unique (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {v : S → ℝ} (hv : shapleyOp G γ v = v) :
    v = tbsgDiscValue G hγ0 hγ1 :=
  (shapleyOp_contracting G hγ0 hγ1).fixedPoint_unique hv

/-- Greedy pure positional Max policy maximizing `bellmanStep G γ v s` at every Max state. -/
noncomputable def greedyMaxPolicy (G : TBSG S A) (γ : ℝ) (v : S → ℝ) : PurePosMaxPolicy G where
  act s _ := (Finset.exists_mem_eq_sup' (G.avail_nonempty s) (bellmanStep G γ v s)).choose
  mem_avail s _ :=
    (Finset.exists_mem_eq_sup' (G.avail_nonempty s) (bellmanStep G γ v s)).choose_spec.1

/-- Greedy pure positional Min policy minimizing `bellmanStep G γ v s` at every Min state. -/
noncomputable def greedyMinPolicy (G : TBSG S A) (γ : ℝ) (v : S → ℝ) : PurePosMinPolicy G where
  act s _ := (Finset.exists_mem_eq_inf' (G.avail_nonempty s) (bellmanStep G γ v s)).choose
  mem_avail s _ :=
    (Finset.exists_mem_eq_inf' (G.avail_nonempty s) (bellmanStep G γ v s)).choose_spec.1

/-- `greedyMaxPolicy` achieves `shapleyOp` at every Max state. -/
theorem bellmanStep_greedyMaxPolicy (G : TBSG S A) (γ : ℝ) (v : S → ℝ)
    (s : S) (hs : G.isMax s = true) :
    bellmanStep G γ v s ((greedyMaxPolicy G γ v).act s hs) = shapleyOp G γ v s := by
  have hspec :=
    (Finset.exists_mem_eq_sup' (G.avail_nonempty s) (bellmanStep G γ v s)).choose_spec.2
  simp [greedyMaxPolicy, shapleyOp, hs, hspec.symm]

/-- `greedyMinPolicy` achieves `shapleyOp` at every Min state. -/
theorem bellmanStep_greedyMinPolicy (G : TBSG S A) (γ : ℝ) (v : S → ℝ)
    (s : S) (hs : G.isMax s = false) :
    bellmanStep G γ v s ((greedyMinPolicy G γ v).act s hs) = shapleyOp G γ v s := by
  have hspec :=
    (Finset.exists_mem_eq_inf' (G.avail_nonempty s) (bellmanStep G γ v s)).choose_spec.2
  simp [greedyMinPolicy, shapleyOp, hs, hspec.symm]

/-! ### Discounted Telescoping Expectation Bounds -/

/-- One-step expected-state identity under `tbsgTrajMeasureFrom G s₀ σ π`: for any `v : S → ℝ`
and `n : ℕ`, `𝔼[v(S_{n+1})] = 𝔼[∑ s', δ(S_n, A_n)(s') * v(s')]`. -/
theorem integral_tbsg_state_succ (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G)
    (n : ℕ) (v : S → ℝ) :
    ∫ τ, v (τ (n + 1)).val.1 ∂(tbsgTrajMeasureFrom G s₀ σ π) =
      ∫ τ, ∑ s' : S, pmfToReal (G.trans (τ n).val.1 (τ n).val.2) s' * v s'
        ∂(tbsgTrajMeasureFrom G s₀ σ π) := by
  have h := setIntegral_trajMeasureOfStep_succ
    (init := PMF.map (fun a ↦ (s₀, a)) (tbsgActionDist G σ π [] s₀))
    (step := fun h sa ↦ PMF.bind (G.trans sa.1 sa.2) fun s' ↦
      PMF.map (fun a' ↦ (s', a')) (tbsgActionDist G σ π (h ++ [sa]) s'))
    n (fun p : S × A ↦ v p.1) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [tbsgTrajMeasureFrom_eq, h]
  congr 1; ext τ
  let d := G.trans (τ n).val.1 (τ n).val.2
  let q := fun s' : S ↦ tbsgActionDist G σ π
    (prefixHist (Preorder.frestrictLe n τ) ++ [(τ n).val]) s'
  rw [prefixLast_frestrictLe]
  have hsum :
      ∑ y : S × A, pmfToReal (PMF.bind d fun s' ↦ PMF.map (fun a' ↦ (s', a')) (q s')) y * v y.1 =
        ∑ s' : S, pmfToReal d s' * v s' := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hbind : ∀ a' : A,
        (PMF.bind d fun s'' ↦ PMF.map (fun a'' ↦ (s'', a'')) (q s'')) (s', a') =
          d s' * q s' a' := by
      intro a'
      rw [PMF.bind_apply, tsum_eq_single s']
      · rw [PMF.map_apply, tsum_eq_single a']
        · simp
        · intro b hb; simp [hb.symm]
      · intro s'' hs''
        simp [PMF.map_apply, hs''.symm]
    simp_rw [pmfToReal_eq, hbind, ENNReal.toReal_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hq1 : ∑ a' : A, (q s' a').toReal = 1 := by
      simpa only [pmfToReal_eq] using sum_pmfToReal (q s')
    rw [hq1, one_mul]
  exact hsum

/-- Support-filtered initial expectation for `tbsgTrajMeasureFrom`. -/
theorem integral_tbsg_zero (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G)
    (f : S × A → ℝ) :
    ∫ τ, f (τ 0).val ∂(tbsgTrajMeasureFrom G s₀ σ π) =
      ∑ a : A, pmfToReal (tbsgActionDist G σ π [] s₀) a * f (s₀, a) := by
  rw [tbsgTrajMeasureFrom_eq, integral_trajMeasureOfStep_zero]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmap : (PMF.map (fun a' ↦ (s₀, a')) (tbsgActionDist G σ π [] s₀)) (s₀, a) =
        tbsgActionDist G σ π [] s₀ a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro b hb; simp [hb.symm]
    rw [pmfToReal_eq, hmap, ← pmfToReal_eq]
  · intro s _ hs
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hmap : (PMF.map (fun a' ↦ (s₀, a')) (tbsgActionDist G σ π [] s₀)) (s, a) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro b
      simp [hs]
    rw [pmfToReal_eq, hmap]
    simp
  · intro h; exact absurd (Finset.mem_univ s₀) h

/-- Almost every trajectory under `tbsgTrajMeasureFrom G s₀ σ π` only visits actions in the support
of `tbsgActionDist` (in particular, in `G.avail`). -/
theorem ae_tbsg_mem_support (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    ∀ᵐ τ ∂(tbsgTrajMeasureFrom G s₀ σ π),
      ∀ n : ℕ, (τ n).val.2 ∈
        (tbsgActionDist G σ π (prefixHist (Preorder.frestrictLe n τ)) (τ n).val.1).support := by
  classical
  rw [ae_all_iff]
  intro n
  have hzero :
      tbsgTrajMeasureFrom G s₀ σ π
        {τ | (τ n).val.2 ∉
          (tbsgActionDist G σ π (prefixHist (Preorder.frestrictLe n τ)) (τ n).val.1).support} =
        0 := by
    have hcyl :
        {τ : ℕ → Discrete (S × A) | (τ n).val.2 ∉
          (tbsgActionDist G σ π (prefixHist (Preorder.frestrictLe n τ)) (τ n).val.1).support} =
        ⋃ x : {x : Fin (n + 1) → S × A //
            (x (Fin.last n)).2 ∉
              (tbsgActionDist G σ π (List.ofFn fun i : Fin n ↦ x i.castSucc)
                (x (Fin.last n)).1).support},
          {τ | ∀ i : Fin (n + 1), (τ i.1).val = x.1 i} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hτ
        refine ⟨fun i ↦ (τ i.1).val, ?_, fun _ ↦ rfl⟩
        simpa only [prefixHist_frestrictLe, Fin.val_last, Fin.val_castSucc] using hτ
      · rintro ⟨x, hx, hτ⟩
        have hhist :
            prefixHist (Preorder.frestrictLe n τ) = List.ofFn fun i : Fin n ↦ x i.castSucc := by
          rw [prefixHist_frestrictLe]
          congr 1; funext i; exact hτ i.castSucc
        have hlast : (τ n).val = x (Fin.last n) := hτ (Fin.last n)
        simpa [hhist, hlast] using hx
    rw [hcyl]
    refine measure_iUnion_null fun ⟨x, hx⟩ ↦ ?_
    rw [tbsgTrajMeasureFrom_eq, trajMeasureOfStep_cylinder_singleton]
    cases n with
    | zero =>
      rw [prefixProb_zero]
      simp only [Fin.last_zero, List.ofFn_zero] at hx
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro a
      split_ifs with ha
      · have h1 : (x 0).1 = s₀ := congrArg Prod.fst ha
        have h2 : (x 0).2 = a := congrArg Prod.snd ha
        rw [← h1, ← h2]
        exact (PMF.apply_eq_zero_iff _ _).mpr hx
      · rfl
    | succ m =>
      rw [prefixProb_succ]
      have hstep0 :
          (PMF.bind (G.trans (x (Fin.last m).castSucc).1 (x (Fin.last m).castSucc).2) fun s' ↦
            PMF.map (fun a' ↦ (s', a')) (tbsgActionDist G σ π
              ((List.ofFn fun i : Fin m ↦ x i.castSucc.castSucc) ++ [x (Fin.last m).castSucc])
              s'))
            (x (Fin.last (m + 1))) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro s'
        by_cases hs' : s' = (x (Fin.last (m + 1))).1
        · subst hs'
          rw [PMF.map_apply, tsum_eq_single (x (Fin.last (m + 1))).2]
          · simp only [Prod.mk.eta, ite_true]
            have hhist :
                (List.ofFn fun i : Fin m ↦ x i.castSucc.castSucc) ++ [x (Fin.last m).castSucc] =
                  List.ofFn fun i : Fin (m + 1) ↦ x i.castSucc := by
              rw [List.ofFn_succ', List.concat_eq_append]
            rw [hhist, (PMF.apply_eq_zero_iff _ _).mpr hx, mul_zero]
          · intro b hb
            split_ifs with heq
            · exact absurd (congrArg Prod.snd heq).symm hb
            · rfl
        · suffices hmap0 :
              (PMF.map (fun a' ↦ (s', a')) (tbsgActionDist G σ π
                ((List.ofFn fun i : Fin m ↦ x i.castSucc.castSucc) ++ [x (Fin.last m).castSucc])
                s')) (x (Fin.last (m + 1))) = 0 by
            rw [hmap0, mul_zero]
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro b
          split_ifs with heq
          · exact absurd (congrArg Prod.fst heq).symm hs'
          · rfl
      rw [hstep0, mul_zero]
  rw [ae_iff]
  exact hzero

/-- Discounted lower bound: if `v ≤ bellmanStep G γ v` on all actions supported by `(σ, π)`, then
`v s₀ ≤ tbsgValDiscFrom G γ s₀ σ π`. -/
theorem tbsgValDiscFrom_ge_of_bellman (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) (v : S → ℝ)
    (hv : ∀ (h : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π h s).support → v s ≤ bellmanStep G γ v s a) :
    v s₀ ≤ tbsgValDiscFrom G γ s₀ σ π := by
  have _ : Nonempty (S × A) := ⟨(s₀, (G.avail_nonempty s₀).choose)⟩
  let μ := tbsgTrajMeasureFrom G s₀ σ π
  have hint_term : ∀ i : ℕ, Integrable (fun τ : ℕ → Discrete (S × A) ↦
      γ ^ i * G.reward (τ i).val.1 (τ i).val.2) μ := fun i ↦
    (Integrable.of_bound
      ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
        G.reward d.val.1 d.val.2)).comp (measurable_pi_apply i)).aestronglyMeasurable
      (rewardBound (Function.uncurry G.reward))
      (Eventually.of_forall fun τ ↦ by
        simpa [Real.norm_eq_abs, Function.uncurry] using
          abs_le_rewardBound (Function.uncurry G.reward) (τ i).val)).const_mul _
  have hint_sum : ∀ m : ℕ, Integrable (fun τ : ℕ → Discrete (S × A) ↦
      ∑ i ∈ Finset.range m, γ ^ i * G.reward (τ i).val.1 (τ i).val.2) μ := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      simp_rw [Finset.sum_range_succ]
      exact ihk.add (hint_term k)
  have hN : ∀ N : ℕ,
      v s₀ ≤ ∫ τ, (∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2) +
        γ ^ N * v (τ N).val.1 ∂μ := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      have h0 := integral_tbsg_zero G s₀ σ π (fun p : S × A ↦ v p.1)
      have hconst : ∑ a : A, pmfToReal (tbsgActionDist G σ π [] s₀) a * v s₀ = v s₀ := by
        rw [← Finset.sum_mul, sum_pmfToReal, one_mul]
      exact (h0.trans hconst).ge
    | succ N ih =>
      have hstep_ae : ∀ᵐ τ ∂μ,
          v (τ N).val.1 ≤ bellmanStep G γ v (τ N).val.1 (τ N).val.2 :=
        (ae_tbsg_mem_support G s₀ σ π).mono fun τ hτ ↦ hv _ _ _ (hτ N)
      have hint_v : Integrable (fun τ : ℕ → Discrete (S × A) ↦ v (τ N).val.1) μ :=
        Integrable.of_bound
          ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ v d.val.1)).comp
            (measurable_pi_apply N)).aestronglyMeasurable
          (Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |v s|))
          (Eventually.of_forall fun τ ↦ by
            simpa [Real.norm_eq_abs] using
              Finset.le_sup' (f := fun s ↦ |v s|) (Finset.mem_univ (τ N).val.1))
      have hint_b : Integrable (fun τ : ℕ → Discrete (S × A) ↦
          bellmanStep G γ v (τ N).val.1 (τ N).val.2) μ := by
        let C := Finset.univ.sup'
          ⟨(s₀, (G.avail_nonempty s₀).choose), Finset.mem_univ _⟩
          (fun p : S × A ↦ |bellmanStep G γ v p.1 p.2|)
        exact Integrable.of_bound
          ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
            bellmanStep G γ v d.val.1 d.val.2)).comp
            (measurable_pi_apply N)).aestronglyMeasurable
          C (Eventually.of_forall fun τ ↦ by
            simpa [Real.norm_eq_abs] using
              Finset.le_sup' (f := fun p : S × A ↦ |bellmanStep G γ v p.1 p.2|)
                (Finset.mem_univ (τ N).val))
      have hstep_int :
          ∫ τ, v (τ N).val.1 ∂μ ≤
            (∫ τ, G.reward (τ N).val.1 (τ N).val.2 ∂μ) +
              γ * ∫ τ, v (τ (N + 1)).val.1 ∂μ := by
        have h1 : ∫ τ, v (τ N).val.1 ∂μ ≤
            ∫ τ, bellmanStep G γ v (τ N).val.1 (τ N).val.2 ∂μ :=
          integral_mono_ae hint_v hint_b hstep_ae
        have hint_r : Integrable (fun τ : ℕ → Discrete (S × A) ↦
            G.reward (τ N).val.1 (τ N).val.2) μ :=
          Integrable.of_bound
            ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
              G.reward d.val.1 d.val.2)).comp (measurable_pi_apply N)).aestronglyMeasurable
            (rewardBound (Function.uncurry G.reward))
            (Eventually.of_forall fun τ ↦ by
              simpa [Real.norm_eq_abs, Function.uncurry] using
                abs_le_rewardBound (Function.uncurry G.reward) (τ N).val)
        have hint_pv : Integrable (fun τ : ℕ → Discrete (S × A) ↦
            ∑ s' : S, pmfToReal (G.trans (τ N).val.1 (τ N).val.2) s' * v s') μ := by
          let C := Finset.univ.sup'
            ⟨(s₀, (G.avail_nonempty s₀).choose), Finset.mem_univ _⟩
            (fun p : S × A ↦ |∑ s' : S, pmfToReal (G.trans p.1 p.2) s' * v s'|)
          exact Integrable.of_bound
            ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
              ∑ s' : S, pmfToReal (G.trans d.val.1 d.val.2) s' * v s')).comp
              (measurable_pi_apply N)).aestronglyMeasurable
            C (Eventually.of_forall fun τ ↦ by
              simpa [Real.norm_eq_abs] using
                Finset.le_sup' (f := fun p : S × A ↦
                  |∑ s' : S, pmfToReal (G.trans p.1 p.2) s' * v s'|)
                  (Finset.mem_univ (τ N).val))
        have h2 : ∫ τ, bellmanStep G γ v (τ N).val.1 (τ N).val.2 ∂μ =
            (∫ τ, G.reward (τ N).val.1 (τ N).val.2 ∂μ) +
              γ * ∫ τ, v (τ (N + 1)).val.1 ∂μ := by
          simp only [bellmanStep]
          rw [integral_add hint_r (hint_pv.const_mul γ), integral_const_mul,
            ← integral_tbsg_state_succ G s₀ σ π N v]
        exact h1.trans_eq h2
      have hint_v1 : Integrable (fun τ : ℕ → Discrete (S × A) ↦ v (τ (N + 1)).val.1) μ :=
        Integrable.of_bound
          ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ v d.val.1)).comp
            (measurable_pi_apply (N + 1))).aestronglyMeasurable
          (Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |v s|))
          (Eventually.of_forall fun τ ↦ by
            simpa [Real.norm_eq_abs] using
              Finset.le_sup' (f := fun s ↦ |v s|) (Finset.mem_univ (τ (N + 1)).val.1))
      calc
        v s₀
          ≤ ∫ τ, (∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2) +
              γ ^ N * v (τ N).val.1 ∂μ := ih
        _ = (∫ τ, ∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2 ∂μ) +
              γ ^ N * ∫ τ, v (τ N).val.1 ∂μ := by
              rw [integral_add (hint_sum N) (hint_v.const_mul _), integral_const_mul]
        _ ≤ (∫ τ, ∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2 ∂μ) +
              γ ^ N * ((∫ τ, G.reward (τ N).val.1 (τ N).val.2 ∂μ) +
                γ * ∫ τ, v (τ (N + 1)).val.1 ∂μ) := by
              gcongr
        _ = ∫ τ, (∑ i ∈ Finset.range (N + 1), γ ^ i * G.reward (τ i).val.1 (τ i).val.2) +
              γ ^ (N + 1) * v (τ (N + 1)).val.1 ∂μ := by
              have hsplit :
                  ∫ τ, (∑ i ∈ Finset.range (N + 1), γ ^ i * G.reward (τ i).val.1 (τ i).val.2) +
                      γ ^ (N + 1) * v (τ (N + 1)).val.1 ∂μ =
                    (∫ τ, ∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2 ∂μ) +
                      (∫ τ, γ ^ N * G.reward (τ N).val.1 (τ N).val.2 ∂μ) +
                      (∫ τ, γ ^ (N + 1) * v (τ (N + 1)).val.1 ∂μ) := by
                rw [integral_add (hint_sum (N + 1)) (hint_v1.const_mul _)]
                congr 1
                simp_rw [Finset.sum_range_succ]
                exact integral_add (hint_sum N) (hint_term N)
              rw [hsplit, integral_const_mul, integral_const_mul, pow_succ]
              ring
  have hlim : Tendsto
      (fun N : ℕ ↦ ∫ τ, (∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2) +
        γ ^ N * v (τ N).val.1 ∂μ)
      atTop (𝓝 (tbsgValDiscFrom G γ s₀ σ π)) := by
    rw [tbsgValDiscFrom_eq_integral]
    let V := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |v s|)
    have hV : 0 ≤ V := le_trans (abs_nonneg _) (Finset.le_sup' (f := fun s ↦ |v s|)
      (Finset.mem_univ s₀))
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ rewardBound (Function.uncurry G.reward) / (1 - γ) + V) ?_ (integrable_const _) ?_ ?_
    · intro N
      refine ((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
          G.reward d.val.1 d.val.2)).comp (measurable_pi_apply i))).add
        (measurable_const.mul ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
          v d.val.1)).comp (measurable_pi_apply N)))).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun τ ↦ ?_
      rw [Real.norm_eq_abs]
      calc
        |(∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2) +
            γ ^ N * v (τ N).val.1|
          ≤ |∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2| +
              |γ ^ N * v (τ N).val.1| := abs_add_le _ _
        _ ≤ (∑ i ∈ Finset.range N, γ ^ i * rewardBound (Function.uncurry G.reward)) +
              γ ^ N * V := by
              gcongr
              · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                gcongr with i _
                rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 i)]
                exact mul_le_mul_of_nonneg_left
                  (abs_le_rewardBound (Function.uncurry G.reward) _) (pow_nonneg hγ0 i)
              · rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
                exact mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (f := fun s ↦ |v s|) (Finset.mem_univ _)) (pow_nonneg hγ0 N)
        _ ≤ rewardBound (Function.uncurry G.reward) / (1 - γ) + V := by
              gcongr
              · have hsum := (summable_geometric_of_lt_one hγ0 hγ1).mul_right
                  (rewardBound (Function.uncurry G.reward))
                calc
                  ∑ i ∈ Finset.range N, γ ^ i * rewardBound (Function.uncurry G.reward)
                    ≤ ∑' i : ℕ, γ ^ i * rewardBound (Function.uncurry G.reward) :=
                      hsum.sum_le_tsum _ fun i _ ↦
                        mul_nonneg (pow_nonneg hγ0 i) (rewardBound_nonneg _)
                  _ = rewardBound (Function.uncurry G.reward) / (1 - γ) := by
                      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, mul_comm,
                        div_eq_mul_inv]
              · exact mul_le_of_le_one_left hV (pow_le_one₀ hγ0 hγ1.le)
    · refine Eventually.of_forall fun τ ↦ ?_
      have h1 : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, γ ^ i * G.reward (τ i).val.1 (τ i).val.2)
          atTop (𝓝 (discPayoff (Function.uncurry G.reward) γ τ)) := by
        rw [discPayoff_eq_tsum]
        exact (summable_discPayoff (Function.uncurry G.reward) hγ0 hγ1 τ).hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun N ↦ γ ^ N * v (τ N).val.1) atTop (𝓝 0) := by
        have hzero : Tendsto (fun N : ℕ ↦ γ ^ N * V) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const V
        refine squeeze_zero_norm (fun N ↦ ?_) hzero
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun s ↦ |v s|) (Finset.mem_univ _)) (pow_nonneg hγ0 N)
      simpa using h1.add h2
  exact ge_of_tendsto hlim (Eventually.of_forall hN)

/-- Discounted upper bound (dual of `tbsgValDiscFrom_ge_of_bellman`). -/
theorem tbsgValDiscFrom_le_of_bellman (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) (v : S → ℝ)
    (hv : ∀ (h : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π h s).support → bellmanStep G γ v s a ≤ v s) :
    tbsgValDiscFrom G γ s₀ σ π ≤ v s₀ := by
  let Gneg : TBSG S A := { G with reward := fun s a ↦ -G.reward s a }
  let σ' : MaxPolicy Gneg := ⟨σ.choose, σ.support_subset⟩
  let π' : MinPolicy Gneg := ⟨π.choose, π.support_subset⟩
  have hact_eq : ∀ h s, tbsgActionDist Gneg σ' π' h s = tbsgActionDist G σ π h s := by
    intro h s
    cases hs : G.isMax s with
    | true =>
      rw [tbsgActionDist_of_isMax Gneg σ' π' h s hs, tbsgActionDist_of_isMax G σ π h s hs]
    | false =>
      rw [tbsgActionDist_of_isMin Gneg σ' π' h s hs, tbsgActionDist_of_isMin G σ π h s hs]
  have hge := tbsgValDiscFrom_ge_of_bellman Gneg hγ0 hγ1 s₀ σ' π' (fun s ↦ -v s)
    (fun h s a ha ↦ by
      rw [hact_eq] at ha
      have := hv h s a ha
      simp only [Gneg, bellmanStep, mul_neg, Finset.sum_neg_distrib] at this ⊢
      linarith)
  have hval : tbsgValDiscFrom Gneg γ s₀ σ' π' = -tbsgValDiscFrom G γ s₀ σ π := by
    rw [tbsgValDiscFrom_eq_integral, tbsgValDiscFrom_eq_integral]
    have hμ : tbsgTrajMeasureFrom Gneg s₀ σ' π' = tbsgTrajMeasureFrom G s₀ σ π := by
      rw [tbsgTrajMeasureFrom_eq, tbsgTrajMeasureFrom_eq]
      simp_rw [hact_eq]; rfl
    rw [hμ, ← integral_neg]
    congr 1; ext τ
    exact discPayoff_neg (Function.uncurry G.reward) γ τ
  linarith

/-- Discounted exact equality when `bellmanStep G γ v = v` on all supported actions. -/
theorem tbsgValDiscFrom_eq_of_bellman (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) (v : S → ℝ)
    (hv : ∀ (h : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π h s).support → bellmanStep G γ v s a = v s) :
    tbsgValDiscFrom G γ s₀ σ π = v s₀ :=
  le_antisymm
    (tbsgValDiscFrom_le_of_bellman G hγ0 hγ1 s₀ σ π v fun h s a ha ↦ (hv h s a ha).le)
    (tbsgValDiscFrom_ge_of_bellman G hγ0 hγ1 s₀ σ π v fun h s a ha ↦ (hv h s a ha).ge)

/-- Greedy Max policy achieves at least `tbsgDiscValue` against every Min policy. -/
theorem tbsgValDiscFrom_greedyMax_ge (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (π : MinPolicy G) :
    tbsgDiscValue G hγ0 hγ1 s₀ ≤
      tbsgValDiscFrom G γ s₀ (greedyMaxPolicy G γ (tbsgDiscValue G hγ0 hγ1)).toMaxPolicy π := by
  let v := tbsgDiscValue G hγ0 hγ1
  refine tbsgValDiscFrom_ge_of_bellman G hγ0 hγ1 s₀ _ π v fun h s a ha ↦ ?_
  cases hs : G.isMax s with
  | true =>
    rw [tbsgActionDist_of_isMax G _ π h s hs, PurePosMaxPolicy.toMaxPolicy_choose,
      PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    rw [bellmanStep_greedyMaxPolicy G γ v s hs, shapleyOp_tbsgDiscValue G hγ0 hγ1]
  | false =>
    rw [tbsgActionDist_of_isMin G _ π h s hs] at ha
    have havail : a ∈ G.avail s := π.support_subset h s hs ha
    have hfp : shapleyOp G γ v s = v s := congrFun (shapleyOp_tbsgDiscValue G hγ0 hγ1) s
    rw [← hfp, shapleyOp_of_isMin G γ v s hs]
    exact Finset.inf'_le (bellmanStep G γ v s) havail

/-- Greedy Min policy enforces at most `tbsgDiscValue` against every Max policy. -/
theorem tbsgValDiscFrom_greedyMin_le (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (σ : MaxPolicy G) :
    tbsgValDiscFrom G γ s₀ σ (greedyMinPolicy G γ (tbsgDiscValue G hγ0 hγ1)).toMinPolicy ≤
      tbsgDiscValue G hγ0 hγ1 s₀ := by
  let v := tbsgDiscValue G hγ0 hγ1
  refine tbsgValDiscFrom_le_of_bellman G hγ0 hγ1 s₀ σ _ v fun h s a ha ↦ ?_
  cases hs : G.isMax s with
  | true =>
    rw [tbsgActionDist_of_isMax G σ _ h s hs] at ha
    have havail : a ∈ G.avail s := σ.support_subset h s hs ha
    have hfp : shapleyOp G γ v s = v s := congrFun (shapleyOp_tbsgDiscValue G hγ0 hγ1) s
    rw [← hfp, shapleyOp_of_isMax G γ v s hs]
    exact Finset.le_sup' (bellmanStep G γ v s) havail
  | false =>
    rw [tbsgActionDist_of_isMin G σ _ h s hs, PurePosMinPolicy.toMinPolicy_choose,
      PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    rw [bellmanStep_greedyMinPolicy G γ v s hs, shapleyOp_tbsgDiscValue G hγ0 hγ1]

/-- **Theorem 1 (Discounted-sum pure positional determinacy)** (`arXiv:2312.13912`, lines
243–251): for any finite TBSG `G` and discount factor
`0 ≤ γ < 1`, there exist pure positional policies `(σ*, π*)` achieving the saddle-point value
`tbsgDiscValue G hγ0 hγ1 G.init` against all history-dependent opponents, and all five minimax
expressions coincide. -/
theorem tbsg_disc_pure_positional_determinacy (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G),
      (∀ (s : S) (π : MinPolicy G),
        tbsgDiscValue G hγ0 hγ1 s ≤ tbsgValDiscFrom G γ s σs.toMaxPolicy π) ∧
      (∀ (s : S) (σ : MaxPolicy G),
        tbsgValDiscFrom G γ s σ πs.toMinPolicy ≤ tbsgDiscValue G hγ0 hγ1 s) ∧
      tbsgOptValDisc G γ = tbsgDiscValue G hγ0 hγ1 G.init ∧
      tbsgOptValDisc G γ = (⨅ π : MinPolicy G, ⨆ σ : MaxPolicy G, tbsgValDisc G γ σ π) ∧
      tbsgOptValDisc G γ =
        (⨆ σ : PurePosMaxPolicy G, ⨅ π : PurePosMinPolicy G,
          tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy) ∧
      tbsgOptValDisc G γ =
        (⨅ π : PurePosMinPolicy G, ⨆ σ : PurePosMaxPolicy G,
          tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy) := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  let v := tbsgDiscValue G hγ0 hγ1
  let σs := greedyMaxPolicy G γ v
  let πs := greedyMinPolicy G γ v
  have hσs : ∀ s π, v s ≤ tbsgValDiscFrom G γ s σs.toMaxPolicy π :=
    fun s π ↦ tbsgValDiscFrom_greedyMax_ge G hγ0 hγ1 s π
  have hπs : ∀ s σ, tbsgValDiscFrom G γ s σ πs.toMinPolicy ≤ v s :=
    fun s σ ↦ tbsgValDiscFrom_greedyMin_le G hγ0 hγ1 s σ
  have hσs0 : ∀ π : MinPolicy G, v G.init ≤ tbsgValDisc G γ σs.toMaxPolicy π := fun π ↦ by
    rw [tbsgValDisc_eq_from]; exact hσs G.init π
  have hπs0 : ∀ σ : MaxPolicy G, tbsgValDisc G γ σ πs.toMinPolicy ≤ v G.init := fun σ ↦ by
    rw [tbsgValDisc_eq_from]; exact hπs G.init σ
  let B := rewardBound (Function.uncurry G.reward) / (1 - γ)
  have hbdd_val : ∀ σ π, |tbsgValDisc G γ σ π| ≤ B := fun σ π ↦ by
    rw [tbsgValDisc_eq_from]
    exact abs_tbsgValDiscFrom_le G hγ0 hγ1 G.init σ π
  have hbdd_lo : ∀ σ, BddBelow (Set.range fun π : MinPolicy G ↦ tbsgValDisc G γ σ π) :=
    fun σ ↦ ⟨-B, Set.forall_mem_range.mpr fun π ↦ (abs_le.mp (hbdd_val σ π)).1⟩
  have hbdd_hi : ∀ π, BddAbove (Set.range fun σ : MaxPolicy G ↦ tbsgValDisc G γ σ π) :=
    fun π ↦ ⟨B, Set.forall_mem_range.mpr fun σ ↦ (abs_le.mp (hbdd_val σ π)).2⟩
  have hsup_inf : tbsgOptValDisc G γ = v G.init := by
    rw [tbsgOptValDisc_eq_iSup]
    apply le_antisymm
    · exact ciSup_le fun σ ↦ (ciInf_le (hbdd_lo σ) πs.toMinPolicy).trans (hπs0 σ)
    · have h1 : v G.init ≤ ⨅ π : MinPolicy G, tbsgValDisc G γ σs.toMaxPolicy π :=
        le_ciInf hσs0
      exact h1.trans (le_ciSup ⟨B, Set.forall_mem_range.mpr fun σ ↦
        (ciInf_le (hbdd_lo σ) πs.toMinPolicy).trans (abs_le.mp (hbdd_val σ πs.toMinPolicy)).2⟩
        σs.toMaxPolicy)
  have hinf_sup : (⨅ π : MinPolicy G, ⨆ σ : MaxPolicy G, tbsgValDisc G γ σ π) = v G.init := by
    apply le_antisymm
    · exact (ciInf_le ⟨-B, Set.forall_mem_range.mpr fun π ↦
        (abs_le.mp (hbdd_val σs.toMaxPolicy π)).1.trans (le_ciSup (hbdd_hi π) σs.toMaxPolicy)⟩
        πs.toMinPolicy).trans (ciSup_le hπs0)
    · exact le_ciInf fun π ↦ (hσs0 π).trans (le_ciSup (hbdd_hi π) σs.toMaxPolicy)
  have hmax_min :
      (⨆ σ : PurePosMaxPolicy G, ⨅ π : PurePosMinPolicy G,
        tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy) = v G.init := by
    apply le_antisymm
    · exact ciSup_le fun σ ↦
        (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) πs).trans (hπs0 σ.toMaxPolicy)
    · have h1 : v G.init ≤ ⨅ π : PurePosMinPolicy G,
          tbsgValDisc G γ σs.toMaxPolicy π.toMinPolicy :=
        le_ciInf fun π ↦ hσs0 π.toMinPolicy
      exact h1.trans (le_ciSup (f := fun σ : PurePosMaxPolicy G ↦
        ⨅ π : PurePosMinPolicy G, tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy)
        (Set.Finite.bddAbove (Set.finite_range _)) σs)
  have hmin_max :
      (⨅ π : PurePosMinPolicy G, ⨆ σ : PurePosMaxPolicy G,
        tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy) = v G.init := by
    apply le_antisymm
    · exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) πs).trans
        (ciSup_le fun σ ↦ hπs0 σ.toMaxPolicy)
    · exact le_ciInf fun π ↦
        (hσs0 π.toMinPolicy).trans
          (le_ciSup (f := fun σ : PurePosMaxPolicy G ↦
            tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy)
            (Set.Finite.bddAbove (Set.finite_range _)) σs)
  exact ⟨σs, πs, hσs, hπs, hsup_inf, hsup_inf.trans hinf_sup.symm,
    hsup_inf.trans hmax_min.symm, hsup_inf.trans hmin_max.symm⟩

/-! ### Pure Positional Linear System and Cramer Rationality -/

/-- Transition probability matrix `P_{σ, π}` induced by pure positional policies `(σ, π)`. -/
noncomputable def purePosTransMatrix (G : TBSG S A) (σ : PurePosMaxPolicy G)
    (π : PurePosMinPolicy G) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ pmfToReal (G.trans s (tbsgPureAction G σ π s)) s'

/-- Entry formula for `purePosTransMatrix`. -/
theorem purePosTransMatrix_apply (G : TBSG S A) (σ : PurePosMaxPolicy G)
    (π : PurePosMinPolicy G) (s s' : S) :
    purePosTransMatrix G σ π s s' = pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' := by rfl

/-- Immediate reward vector `r_{σ, π}` induced by pure positional policies `(σ, π)`. -/
def purePosRewardVec (G : TBSG S A) (σ : PurePosMaxPolicy G)
    (π : PurePosMinPolicy G) : S → ℝ :=
  fun s ↦ G.reward s (tbsgPureAction G σ π s)

/-- Entry formula for `purePosRewardVec`. -/
theorem purePosRewardVec_apply (G : TBSG S A) (σ : PurePosMaxPolicy G)
    (π : PurePosMinPolicy G) (s : S) :
    purePosRewardVec G σ π s = G.reward s (tbsgPureAction G σ π s) := by rfl

/-- The discounted value vector `v_γ(σ, π)` of pure positional policies solves
`(1 - γ • P_{σ, π}) *ᵥ v = r_{σ, π}`. -/
theorem purePos_discValue_linear_eq [DecidableEq S] (G : TBSG S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) :
    (1 - γ • purePosTransMatrix G σ π) *ᵥ
      (fun s ↦ tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy) =
      purePosRewardVec G σ π := by
  let P : S → S → ℝ := fun s s' ↦ pmfToReal (G.trans s (tbsgPureAction G σ π s)) s'
  let r := purePosRewardVec G σ π
  let T : (S → ℝ) → (S → ℝ) := fun v s ↦ r s + γ * ∑ s' : S, P s s' * v s'
  have hT : ContractingWith ⟨γ, hγ0⟩ T := by
    refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (T u) (T v) ≤ γ * dist u v
    rw [dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
    intro s
    rw [Real.dist_eq]
    have hdiff : T u s - T v s = γ * ∑ s' : S, P s s' * (u s' - v s') := by
      simp only [T]
      have hsub :
          (∑ s' : S, P s s' * u s') - (∑ s' : S, P s s' * v s') =
            ∑ s' : S, P s s' * (u s' - v s') := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ ↦ (mul_sub _ _ _).symm
      linear_combination γ * hsub
    rw [hdiff, abs_mul, abs_of_nonneg hγ0]
    gcongr
    calc
      |∑ s' : S, P s s' * (u s' - v s')|
        ≤ ∑ s' : S, P s s' * dist u v := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            gcongr with s'
            rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
            gcongr
            · exact pmfToReal_nonneg _ _
            · simpa [Real.dist_eq] using dist_le_pi_dist u v s'
      _ = dist u v := by rw [← Finset.sum_mul, show ∑ s' : S, P s s' = 1 from sum_pmfToReal _,
          one_mul]
  let vStar := hT.fixedPoint T
  have hvStar : ∀ s, vStar s = r s + γ * ∑ s' : S, P s s' * vStar s' :=
    fun s ↦ (congrFun hT.fixedPoint_isFixedPt s).symm
  have hvEq : (fun s ↦ tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy) = vStar := by
    ext s
    refine tbsgValDiscFrom_eq_of_bellman G hγ0 hγ1 s σ.toMaxPolicy π.toMinPolicy vStar ?_
    intro h s' a ha
    rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact (hvStar s').symm
  rw [hvEq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    purePosTransMatrix_apply]
  have h1 := hvStar s
  dsimp only [P, r] at h1
  linarith

/-- Polynomial matrix `I - X • P_{σ, π}` over `ℝ[X]`. -/
noncomputable def purePosPolyMatrix [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) : Matrix S S ℝ[X] :=
  1 - (Polynomial.X : ℝ[X]) • (purePosTransMatrix G σ π).map Polynomial.C

/-- Denominator polynomial `det(I - X • P_{σ, π}) ∈ ℝ[X]`. -/
noncomputable def purePosDenomPoly [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) : ℝ[X] :=
  (purePosPolyMatrix G σ π).det

/-- Numerator polynomial vector `adj(I - X • P_{σ, π}) *ᵥ C(r_{σ, π})`. -/
noncomputable def purePosNumPoly [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) : S → ℝ[X] :=
  (purePosPolyMatrix G σ π).adjugate *ᵥ (fun s ↦ Polynomial.C (purePosRewardVec G σ π s))

private lemma map_eval_purePosPolyMatrix [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (γ : ℝ) :
    (Polynomial.evalRingHom γ).mapMatrix (purePosPolyMatrix G σ π) =
      1 - γ • purePosTransMatrix G σ π := by
  ext s s'
  by_cases h : s = s' <;>
    simp [purePosPolyMatrix, RingHom.mapMatrix_apply, h] <;> ring

/-- For every `0 ≤ γ < 1`, `det(I - γ • P_{σ, π}) ≠ 0`. -/
theorem purePosDenomPoly_eval_ne_zero [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (purePosDenomPoly G σ π).eval γ ≠ 0 := by
  have hdet :
      (purePosDenomPoly G σ π).eval γ = (1 - γ • purePosTransMatrix G σ π).det := by
    rw [purePosDenomPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det,
      map_eval_purePosPolyMatrix]
  rw [hdet]
  intro hzero
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hw0 (Subsingleton.elim _ _)
  let M := Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ |w s|)
  have hMpos : 0 < M := by
    obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := Function.ne_iff.mp hw0
    exact lt_of_lt_of_le (abs_pos.mpr hs)
      (Finset.le_sup' (f := fun s : S ↦ |w s|) (Finset.mem_univ s))
  have hMle : M ≤ γ * M := by
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hw
    have hws := congrFun hw s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
      dotProduct, purePosTransMatrix_apply] at hws
    have hweq : w s = γ * ∑ s' : S,
        pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' * w s' := by linarith
    rw [hweq, abs_mul, abs_of_nonneg hγ0]
    gcongr
    calc
      |∑ s' : S, pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' * w s'|
        ≤ ∑ s' : S, pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            gcongr with s'
            rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
            gcongr
            · exact pmfToReal_nonneg _ _
            · exact Finset.le_sup' (f := fun s : S ↦ |w s|) (Finset.mem_univ s')
      _ = M := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul]
  nlinarith

/-- For every `0 ≤ γ < 1`, `det(I - γ • P_{σ, π}) > 0`. -/
theorem purePosDenomPoly_eval_pos [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < (purePosDenomPoly G σ π).eval γ := by
  have h0 : (purePosDenomPoly G σ π).eval 0 = 1 := by
    rw [purePosDenomPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det,
      map_eval_purePosPolyMatrix]
    simp
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (fun x ↦ (purePosDenomPoly G σ π).eval x) (Set.Icc 0 γ) :=
    (purePosDenomPoly G σ π).continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc ((purePosDenomPoly G σ π).eval γ)
      ((purePosDenomPoly G σ π).eval 0) := ⟨hle, by linarith⟩
  obtain ⟨c, hc, hceval⟩ := intermediate_value_Icc' hγ0 hcont hmem
  exact purePosDenomPoly_eval_ne_zero G σ π hc.1 (lt_of_le_of_lt hc.2 hγ1) hceval

/-- Cramer/adjugate rationality formula: for every pure positional `(σ, π)` and `0 ≤ γ < 1`,
`tbsgValDiscFrom G γ s σ π = (purePosNumPoly G σ π s).eval γ / (purePosDenomPoly G σ π).eval γ`.
-/
theorem tbsgValDiscFrom_eq_poly_div [DecidableEq S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) :
    tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy =
      (purePosNumPoly G σ π s).eval γ / (purePosDenomPoly G σ π).eval γ := by
  let Aγ := 1 - γ • purePosTransMatrix G σ π
  let v := fun s' ↦ tbsgValDiscFrom G γ s' σ.toMaxPolicy π.toMinPolicy
  have hlin : Aγ *ᵥ v = purePosRewardVec G σ π := purePos_discValue_linear_eq G hγ0 hγ1 σ π
  have hmul : Aγ.adjugate *ᵥ (Aγ *ᵥ v) = Aγ.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin] at hmul
  have hadj : (purePosNumPoly G σ π s).eval γ = (Aγ.adjugate *ᵥ purePosRewardVec G σ π) s := by
    unfold purePosNumPoly
    rw [← Polynomial.coe_evalRingHom]
    have h1 : ∀ M : Matrix S S ℝ[X], ∀ b : S → ℝ[X],
        (Polynomial.evalRingHom γ) ((M *ᵥ b) s) =
          (((Polynomial.evalRingHom γ).mapMatrix M) *ᵥ (fun s' ↦ (b s').eval γ)) s := by
      intro M b
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply]
    rw [h1, RingHom.map_adjugate, map_eval_purePosPolyMatrix]
    congr 2; ext s'; simp
  have hdet : (purePosDenomPoly G σ π).eval γ = Aγ.det := by
    rw [purePosDenomPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det,
      map_eval_purePosPolyMatrix]
  have hne : Aγ.det ≠ 0 := hdet ▸ purePosDenomPoly_eval_ne_zero G σ π hγ0 hγ1
  have hs := congrFun hmul s
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hadj, hdet, hs, mul_div_cancel_left₀ _ hne]

end DiscountedShapley

end Papers.arxiv_2312_13912
