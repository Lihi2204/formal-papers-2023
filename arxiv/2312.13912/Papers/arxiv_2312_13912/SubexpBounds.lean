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

public import Papers.arxiv_2312_13912.QuantBlackwell
public import Papers.arxiv_2312_13912.RPPI
public import CslibFrontier.Algorithms.Ellipsoid.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Ellipsoid Min-MDP Solver and Sub-Exponential Recurrence Bounds

This module provides two foundational components for Corollary 3 (`arXiv:2312.13912`, Section 3.3):

1. **Exact-Arithmetic Polynomial-Iteration Discounted Min-MDP Solver (`minMDPSepOracle`,
   `ellipsoid_minMDP_feasible`)**: constructs a strong separation oracle for `fixMaxTBSG G σ` and
   applies `Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset`.
2. **Exact Halman / MSW and Ludwig Recurrence Bounds (`halmanBound`, `ludwigBound`)**: proves
   exact recurrence steps and closed-form sub-exponential bounds `exp(2 * √(k * (1 + log(d + 1))))`
   and `exp(2 * √k)`.
-/

public section

open Finset Matrix Cslib.Algorithms.Ellipsoid
open scoped Nat

namespace Papers.arxiv_2312_13912

section EllipsoidMinMDP

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Feasibility polytope for the discounted Min-MDP `fixMaxTBSG G σ` with Bellman constraints
`v s ≤ bellmanStep G γ v s a`, value-sum threshold `θ ≤ ∑ s, v s`, and box floor `-(Mval + 1)`. -/
def minMDPPolytope (G : TBSG S A) (σ : PurePosMaxPolicy G) (γ Mval θ : ℝ) : Set (S → ℝ) :=
  {v | (∀ s, ∀ a ∈ (fixMaxTBSG G σ).avail s, v s ≤ bellmanStep G γ v s a) ∧
    θ ≤ ∑ s : S, v s ∧ ∀ s, -(Mval + 1) ≤ v s}

/-- Explicit strong separation oracle for `minMDPPolytope G σ γ Mval θ` using only the game
parameters `(G, σ, γ, Mval, θ)` (no oracle access to the unknown value vector `v*`). -/
noncomputable def minMDPSepOracle (G : TBSG S A) (σ : PurePosMaxPolicy G) (γ Mval θ : ℝ)
    (v : S → ℝ) : Option (S → ℝ) := by
  classical
  exact
    if h1 : ∃ s : S, v s < -(Mval + 1) then
      some (-Pi.single h1.choose (1 : ℝ))
    else if h2 : ∑ s : S, v s < θ then
      some (fun _ ↦ (-1 : ℝ))
    else if h3 : ∃ s : S, ∃ a ∈ (fixMaxTBSG G σ).avail s, bellmanStep G γ v s a < v s then
      let s := h3.choose
      let a := h3.choose_spec.choose
      some (fun s' ↦ (if s' = s then (1 : ℝ) else 0) - γ * pmfToReal (G.trans s a) s')
    else
      none

lemma le_tbsgDiscValue_of_bellman_minMDP (G : TBSG S A) (σ : PurePosMaxPolicy G)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : ∀ s, ∀ a ∈ (fixMaxTBSG G σ).avail s, v s ≤ bellmanStep G γ v s a) :
    ∀ s, v s ≤ tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s := by
  have hle_T : ∀ s, v s ≤ shapleyOp (fixMaxTBSG G σ) γ v s := by
    intro s
    by_cases hm : (fixMaxTBSG G σ).isMax s = true
    · rw [shapleyOp_of_isMax (fixMaxTBSG G σ) γ v s hm]
      obtain ⟨a, ha⟩ := (fixMaxTBSG G σ).avail_nonempty s
      have h1 := hv s a ha
      have h2 : bellmanStep (fixMaxTBSG G σ) γ v s a = bellmanStep G γ v s a := by
        rw [bellmanStep_eq, bellmanStep_eq]; rfl
      exact (h2 ▸ h1).trans (Finset.le_sup' (bellmanStep (fixMaxTBSG G σ) γ v s) ha)
    · rw [shapleyOp_of_isMin (fixMaxTBSG G σ) γ v s (Bool.eq_false_iff.mpr hm)]
      refine Finset.le_inf' _ _ fun a ha ↦ ?_
      have h2 : bellmanStep (fixMaxTBSG G σ) γ v s a = bellmanStep G γ v s a := by
        rw [bellmanStep_eq, bellmanStep_eq]; rfl
      rw [h2]; exact hv s a ha
  have hiter : ∀ n : ℕ, ∀ s, v s ≤ (shapleyOp (fixMaxTBSG G σ) γ)^[n] v s := by
    intro n; induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact (hle_T s).trans (shapleyOp_mono (fixMaxTBSG G σ) hγ0 ih s)
  intro s
  have htend := (tendsto_pi_nhds.mp (tendsto_iterate_shapleyOp (fixMaxTBSG G σ) hγ0 hγ1 v)) s
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hiter n s)

/-- `minMDPSepOracle` satisfies `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle`. -/
theorem minMDPSepOracle_isStrong [Nonempty S] (G : TBSG S A) (σ : PurePosMaxPolicy G)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (Mval θ : ℝ) :
    IsStrongSeparationOracle (minMDPPolytope G σ γ Mval θ)
      (minMDPSepOracle G σ γ Mval θ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    unfold minMDPSepOracle at hz
    split_ifs at hz with h1 h2 h3
    · push Not at h1 h2 h3
      exact ⟨h3, h2, h1⟩
  · intro z a ha
    unfold minMDPSepOracle at ha
    split_ifs at ha with h1 h2 h3
    · have ha_eq : a = -Pi.single h1.choose (1 : ℝ) := Option.some.inj ha.symm
      rw [ha_eq]
      intro h0
      have := congrFun h0 h1.choose
      simp at this
    · have ha_eq : a = fun _ ↦ (-1 : ℝ) := Option.some.inj ha.symm
      rw [ha_eq]
      intro h0
      have := congrFun h0 (Classical.arbitrary S)
      norm_num at this
    · have ha_eq : a = fun s' ↦ (if s' = h3.choose then (1 : ℝ) else 0) -
          γ * pmfToReal (G.trans h3.choose h3.choose_spec.choose) s' := Option.some.inj ha.symm
      rw [ha_eq]
      intro h0
      have hval := congrFun h0 h3.choose
      simp only [↓reduceIte, Pi.zero_apply] at hval
      have hle1 : pmfToReal (G.trans h3.choose h3.choose_spec.choose) h3.choose ≤ 1 :=
        pmfToReal_le_one _ _
      nlinarith
  · intro z a ha x hx
    unfold minMDPSepOracle at ha
    split_ifs at ha with h1 h2 h3
    · have ha_eq : a = -Pi.single h1.choose (1 : ℝ) := Option.some.inj ha.symm
      rw [ha_eq]
      simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hlt : z h1.choose < -(Mval + 1) := h1.choose_spec
      have hge : -(Mval + 1) ≤ x h1.choose := hx.2.2 h1.choose
      linarith
    · have ha_eq : a = fun _ ↦ (-1 : ℝ) := Option.some.inj ha.symm
      rw [ha_eq]
      simp only [dotProduct, neg_mul, one_mul, Finset.sum_neg_distrib]
      linarith [hx.2.1]
    · have ha_eq : a = fun s' ↦ (if s' = h3.choose then (1 : ℝ) else 0) -
          γ * pmfToReal (G.trans h3.choose h3.choose_spec.choose) s' := Option.some.inj ha.symm
      rw [ha_eq]
      set s := h3.choose
      set act := h3.choose_spec.choose
      have hact_mem : act ∈ (fixMaxTBSG G σ).avail s := h3.choose_spec.choose_spec.1
      have hviol : bellmanStep G γ z s act < z s := h3.choose_spec.choose_spec.2
      have hsat : x s ≤ bellmanStep G γ x s act := hx.1 s act hact_mem
      rw [bellmanStep_eq] at hviol hsat
      have hdot : ∀ y : S → ℝ,
          (fun s' ↦ (if s' = s then (1 : ℝ) else 0) - γ * pmfToReal (G.trans s act) s') ⬝ᵥ y =
            y s - γ * ∑ s' : S, pmfToReal (G.trans s act) s' * y s' := by
        intro y
        simp only [dotProduct, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, Finset.mul_sum]
      rw [hdot x, hdot z]
      linarith

/-- Soundness of `minMDPPolytope`: every feasible point `v` lies pointwise below `v*` and has
total sum at most `∑ s, v* s`; hence if `θ ≥ ∑ s, v* s - Δ`, then `v` approximates `v*` within
`Δ` at every state. -/
theorem minMDPPolytope_sound (G : TBSG S A) (σ : PurePosMaxPolicy G)
    {γ Mval θ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : v ∈ minMDPPolytope G σ γ Mval θ) :
    (∀ s, v s ≤ tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s) ∧
    (∀ s, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s - v s ≤
      (∑ s' : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s') - θ) := by
  have hle := le_tbsgDiscValue_of_bellman_minMDP G σ hγ0 hγ1 hv.1
  refine ⟨hle, fun s ↦ ?_⟩
  have hsingle : tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s - v s ≤
      ∑ s' : S, (tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s' - v s') :=
    Finset.single_le_sum (fun s' _ ↦ sub_nonneg.mpr (hle s')) (Finset.mem_univ s)
  rw [Finset.sum_sub_distrib] at hsingle
  linarith [hv.2.1]

/-- **Polynomial-Iteration Exact-Arithmetic Ellipsoid Solver for Discounted Min-MDPs**:
using `Cslib.Algorithms.Ellipsoid.run` with strong separation oracle `minMDPSepOracle`, whenever
`θ ≤ ∑ s, v* s - |S| * ε` (`0 < ε ≤ 1`), after any
`N > 2 * |S| * (|S| + 1) * log (R_ball / ((1 - γ) * ε / 4))` iterations, the ellipsoid center lies
in `minMDPPolytope G σ γ Mval θ`. -/
theorem ellipsoid_minMDP_feasible [DecidableEq S] [Nonempty S] (G : TBSG S A)
    (σ : PurePosMaxPolicy G)
    {γ R Mval ε θ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, a ∈ G.avail s → |G.reward s a| ≤ R)
    (hMR : R / (1 - γ) ≤ Mval) (hM0 : 0 ≤ Mval)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : θ ≤ (∑ s : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s) - (Fintype.card S : ℝ) * ε)
    {N : ℕ}
    (hN : 2 * (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1) *
      Real.log ((Real.sqrt (Fintype.card S : ℝ) * (Mval + 1) + 1) / ((1 - γ) * ε / 4)) < N) :
    let Rball : ℝ := Real.sqrt (Fintype.card S : ℝ) * (Mval + 1) + 1
    (Cslib.Algorithms.Ellipsoid.run (minMDPSepOracle G σ γ Mval θ)
      ((Rball ^ 2) • (1 : Matrix S S ℝ)) 0 N).center ∈ minMDPPolytope G σ γ Mval θ := by
  let vStar := tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1
  have hvStar_abs : ∀ s, |vStar s| ≤ Mval := by
    intro s
    have hbd : ∀ t, |vStar t| ≤ Mval := by
      have hclosed : IsClosed {v : S → ℝ | ∀ t, |v t| ≤ Mval} := by
        have : {v : S → ℝ | ∀ t, |v t| ≤ Mval} = ⋂ t : S, {v | |v t| ≤ Mval} := by ext v; simp
        rw [this]
        exact isClosed_iInter fun t ↦
          isClosed_le (continuous_abs.comp (continuous_apply t)) continuous_const
      have hiter : ∀ k : ℕ, (shapleyOp (fixMaxTBSG G σ) γ)^[k] 0 ∈
          {v : S → ℝ | ∀ t, |v t| ≤ Mval} := by
        intro k; induction k with
        | zero => intro t; simpa using hM0
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          intro t
          have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
          have hRM : R + γ * Mval ≤ Mval := by
            have : R ≤ Mval * (1 - γ) := (div_le_iff₀ h1g).mp hMR; linarith
          have hstep : ∀ a ∈ (fixMaxTBSG G σ).avail t,
              |bellmanStep (fixMaxTBSG G σ) γ ((shapleyOp (fixMaxTBSG G σ) γ)^[k] 0) t a| ≤
                Mval := by
            intro a ha
            rw [bellmanStep_eq]
            have haG : a ∈ G.avail t := by
              by_cases hm : G.isMax t = true
              · have h1 : (fixMaxTBSG G σ).avail t = {σ.act t hm} := fixMaxTBSG_avail_max G σ t hm
                rw [h1, Finset.mem_singleton] at ha; rw [ha]; exact σ.mem_avail t hm
              · have h1 : (fixMaxTBSG G σ).avail t = G.avail t :=
                  fixMaxTBSG_avail_min G σ t (Bool.eq_false_iff.mpr hm)
                rwa [h1] at ha
            have hsum : |∑ s', pmfToReal ((fixMaxTBSG G σ).trans t a) s' *
                (shapleyOp (fixMaxTBSG G σ) γ)^[k] 0 s'| ≤ Mval := by
              calc _ ≤ ∑ s', pmfToReal ((fixMaxTBSG G σ).trans t a) s' * Mval := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    refine Finset.sum_le_sum fun s' _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
                    exact mul_le_mul_of_nonneg_left (ihk s') (pmfToReal_nonneg _ _)
                _ = Mval := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul]
            calc |(fixMaxTBSG G σ).reward t a +
                    γ * ∑ s', pmfToReal ((fixMaxTBSG G σ).trans t a) s' *
                      (shapleyOp (fixMaxTBSG G σ) γ)^[k] 0 s'|
                ≤ |(fixMaxTBSG G σ).reward t a| +
                    γ * |∑ s', pmfToReal ((fixMaxTBSG G σ).trans t a) s' *
                      (shapleyOp (fixMaxTBSG G σ) γ)^[k] 0 s'| := by
                  simpa [abs_mul, abs_of_nonneg hγ0] using
                    abs_add_le ((fixMaxTBSG G σ).reward t a)
                      (γ * ∑ s', pmfToReal ((fixMaxTBSG G σ).trans t a) s' *
                        (shapleyOp (fixMaxTBSG G σ) γ)^[k] 0 s')
              _ ≤ R + γ * Mval := add_le_add (hR t a haG) (mul_le_mul_of_nonneg_left hsum hγ0)
              _ ≤ Mval := hRM
          by_cases hm : (fixMaxTBSG G σ).isMax t = true
          · rw [shapleyOp_of_isMax _ γ _ t hm]
            obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' ((fixMaxTBSG G σ).avail_nonempty t)
              (bellmanStep (fixMaxTBSG G σ) γ ((shapleyOp (fixMaxTBSG G σ) γ)^[k] 0) t)
            rw [heq]; exact hstep a ha
          · rw [shapleyOp_of_isMin _ γ _ t (Bool.eq_false_iff.mpr hm)]
            obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' ((fixMaxTBSG G σ).avail_nonempty t)
              (bellmanStep (fixMaxTBSG G σ) γ ((shapleyOp (fixMaxTBSG G σ) γ)^[k] 0) t)
            rw [heq]; exact hstep a ha
      exact hclosed.mem_of_tendsto (tendsto_iterate_shapleyOp (fixMaxTBSG G σ) hγ0 hγ1 0)
        (Filter.Eventually.of_forall hiter)
    exact hbd s
  let r : ℝ := (1 - γ) * ε / 4
  let Rball : ℝ := Real.sqrt (Fintype.card S : ℝ) * (Mval + 1) + 1
  have hr : 0 < r := by dsimp only [r]; have : 0 < 1 - γ := sub_pos.mpr hγ1; positivity
  have hRball : 0 < Rball := by dsimp only [Rball]; positivity
  let z : S → ℝ := fun s ↦ vStar s - ε / 2
  -- Inner ball containment: `B(z, r) ⊆ minMDPPolytope G σ γ Mval θ`
  have hzP : {x : S → ℝ | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ minMDPPolytope G σ γ Mval θ := by
    intro x hx
    have hcoord : ∀ s, |x s - (vStar s - ε / 2)| ≤ r := by
      intro s
      have hsq : (x s - z s) ^ 2 ≤ r ^ 2 := by
        have h1 : (x s - z s) ^ 2 ≤ ∑ s' : S, (x s' - z s') ^ 2 :=
          Finset.single_le_sum (f := fun s' ↦ (x s' - z s') ^ 2)
            (fun s' _ ↦ sq_nonneg _) (Finset.mem_univ s)
        have hdot : (x - z) ⬝ᵥ (x - z) = ∑ s' : S, (x s' - z s') ^ 2 := by
          simp only [dotProduct, Pi.sub_apply, sq]
        exact h1.trans (hdot ▸ hx)
      exact abs_le_of_sq_le_sq hsq hr.le
    have hr_le : r ≤ ε / 4 := by dsimp only [r]; nlinarith
    refine ⟨fun s a ha ↦ ?_, ?_, fun s ↦ ?_⟩
    · have hvStar_le : vStar s ≤ bellmanStep G γ vStar s a := by
        have hfix := congrFun (shapleyOp_tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1) s
        have h2 : bellmanStep (fixMaxTBSG G σ) γ vStar s a = bellmanStep G γ vStar s a := by
          rw [bellmanStep_eq, bellmanStep_eq]; rfl
        rw [← h2]
        change tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s ≤ _
        rw [← hfix]
        by_cases hm : (fixMaxTBSG G σ).isMax s = true
        · rw [shapleyOp_of_isMax _ γ _ s hm]
          have hmG : G.isMax s = true := hm
          have hsing : (fixMaxTBSG G σ).avail s = {σ.act s hmG} := fixMaxTBSG_avail_max G σ s hmG
          rw [hsing, Finset.mem_singleton] at ha
          rw [ha]
          refine Finset.sup'_le _ _ fun b hb ↦ ?_
          rw [hsing, Finset.mem_singleton] at hb; rw [hb]
        · rw [shapleyOp_of_isMin _ γ _ s (Bool.eq_false_iff.mpr hm)]
          exact Finset.inf'_le (bellmanStep (fixMaxTBSG G σ) γ vStar s) ha
      rw [bellmanStep_eq] at hvStar_le ⊢
      have hxs : x s ≤ vStar s - ε / 2 + r := by linarith [(abs_le.mp (hcoord s)).2]
      have hsum_ge : ∑ s' : S, pmfToReal (G.trans s a) s' * (vStar s' - ε / 2 - r) ≤
          ∑ s' : S, pmfToReal (G.trans s a) s' * x s' := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ (pmfToReal_nonneg _ _)
        linarith [(abs_le.mp (hcoord s')).1]
      have hsum_eval : ∑ s' : S, pmfToReal (G.trans s a) s' * (vStar s' - ε / 2 - r) =
          (∑ s' : S, pmfToReal (G.trans s a) s' * vStar s') - (ε / 2 + r) := by
        have h1 : ∀ s', pmfToReal (G.trans s a) s' * (vStar s' - ε / 2 - r) =
            pmfToReal (G.trans s a) s' * vStar s' - pmfToReal (G.trans s a) s' * (ε / 2 + r) :=
          fun _ ↦ by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmfToReal, one_mul]
      have hgap : (1 + γ) * r ≤ (1 - γ) * (ε / 2) := by
        have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
        have hpos : 0 ≤ (1 - γ) * ε / 4 := by positivity
        dsimp only [r]
        nlinarith
      nlinarith
    · have hsum_ge : ∑ s : S, (vStar s - ε) ≤ ∑ s : S, x s := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        linarith [(abs_le.mp (hcoord s)).1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_ge
      linarith
    · have h1 := (abs_le.mp (hvStar_abs s)).1
      linarith [(abs_le.mp (hcoord s)).1]
  -- Outer ball containment: `minMDPPolytope ⊆ B(0, Rball)`
  have hPc : minMDPPolytope G σ γ Mval θ ⊆ {x : S → ℝ | (x - 0) ⬝ᵥ (x - 0) ≤ Rball ^ 2} := by
    intro x hx
    have hle := le_tbsgDiscValue_of_bellman_minMDP G σ hγ0 hγ1 hx.1
    have hdot : (x - 0) ⬝ᵥ (x - 0) = ∑ s : S, (x s) ^ 2 := by
      simp only [sub_zero, dotProduct, sq]
    change (x - 0) ⬝ᵥ (x - 0) ≤ Rball ^ 2
    rw [hdot]
    have hterm : ∀ s : S, (x s) ^ 2 ≤ (Mval + 1) ^ 2 := fun s ↦ by
      have hlo : -(Mval + 1) ≤ x s := hx.2.2 s
      have hhi : x s ≤ Mval + 1 := by linarith [hle s, (abs_le.mp (hvStar_abs s)).2]
      nlinarith
    calc ∑ s : S, (x s) ^ 2
        ≤ ∑ _s : S, (Mval + 1) ^ 2 := Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (Fintype.card S : ℝ) * (Mval + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Real.sqrt (Fintype.card S : ℝ) * (Mval + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ Rball ^ 2 := by
          dsimp only [Rball]
          have h1 : 0 ≤ Real.sqrt (Fintype.card S : ℝ) * (Mval + 1) := by positivity
          nlinarith
  exact center_mem_of_ball_subset (minMDPSepOracle_isStrong G σ hγ0 hγ1 Mval θ)
    hr hRball hzP hPc hN

end EllipsoidMinMDP

section SubexponentialRecurrences

/-- Harmonic number `H_d = ∑_{t=0}^{d-1} 1 / (t + 1)`. -/
noncomputable def harmonicReal (d : ℕ) : ℝ :=
  ∑ t ∈ Finset.range d, (1 : ℝ) / ((t : ℝ) + 1)

lemma harmonicReal_zero : harmonicReal 0 = 0 := by simp [harmonicReal]

lemma harmonicReal_succ (d : ℕ) :
    harmonicReal (d + 1) = harmonicReal d + 1 / ((d : ℝ) + 1) := by
  simp [harmonicReal, Finset.sum_range_succ]

lemma harmonicReal_nonneg (d : ℕ) : 0 ≤ harmonicReal d :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

lemma harmonicReal_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : harmonicReal d₁ ≤ harmonicReal d₂ := by
  unfold harmonicReal
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ ↦ by positivity)

lemma harmonicReal_le_one_add_log (d : ℕ) :
    harmonicReal d ≤ 1 + Real.log ((d : ℝ) + 1) := by
  cases d with
  | zero => simp [harmonicReal_zero]
  | succ m =>
    have hsharp : ∀ n : ℕ, 1 ≤ n → harmonicReal n ≤ 1 + Real.log (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ p ihp =>
        cases p with
        | zero => simp [harmonicReal_succ, harmonicReal_zero]
        | succ r =>
          have h1 := ihp (Nat.succ_pos r)
          rw [harmonicReal_succ]
          have hpos1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
          rw [Real.log_div hpos2.ne' hpos1.ne', inv_div] at h2
          have hid : 1 - ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 / ((r : ℝ) + 2) := by
            field_simp; ring
          have hr2 : (r : ℝ) + 1 + 1 = (r : ℝ) + 2 := by ring
          push_cast at h1 ⊢
          rw [hr2]
          linarith
    have hmain := hsharp (m + 1) (Nat.succ_pos m)
    have hmono : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith

/-- Exact Halman/MSW sub-exponential bound function
`U(d, k) = ∑_{m=0}^k (k choose m) * (H_d)^m / m!`. -/
noncomputable def halmanBound (d k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (harmonicReal d) ^ m / (m ! : ℝ)

lemma halmanBound_zero_left (k : ℕ) : halmanBound 0 k = 1 := by
  unfold halmanBound
  rw [Finset.sum_eq_single 0]
  · simp [harmonicReal_zero]
  · intro m _ hm; simp [harmonicReal_zero, zero_pow hm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h

lemma halmanBound_zero_right (d : ℕ) : halmanBound d 0 = 1 := by
  simp [halmanBound]

lemma halmanBound_mono_left {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (k : ℕ) :
    halmanBound d₁ k ≤ halmanBound d₂ k := by
  unfold halmanBound
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h0 : 0 ≤ harmonicReal d₁ := harmonicReal_nonneg d₁
  gcongr
  exact harmonicReal_mono h

lemma halmanBound_nonneg (d k : ℕ) : 0 ≤ halmanBound d k := by
  unfold halmanBound
  exact Finset.sum_nonneg fun m _ ↦ by
    have := harmonicReal_nonneg d
    positivity

lemma halmanBound_mono_right (d : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    halmanBound d k₁ ≤ halmanBound d k₂ := by
  unfold halmanBound
  have h0 := harmonicReal_nonneg d
  calc ∑ m ∈ Finset.range (k₁ + 1), (k₁.choose m : ℝ) * (harmonicReal d) ^ m / (m ! : ℝ)
      ≤ ∑ m ∈ Finset.range (k₁ + 1), (k₂.choose m : ℝ) * (harmonicReal d) ^ m / (m ! : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        gcongr
    _ ≤ ∑ m ∈ Finset.range (k₂ + 1), (k₂.choose m : ℝ) * (harmonicReal d) ^ m / (m ! : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
          fun m _ _ ↦ by positivity

private lemma pow_add_ge_first_order {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    a ^ (m + 1) + ((m : ℝ) + 1) * b * a ^ m ≤ (a + b) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    have hnonneg : 0 ≤ ((m : ℝ) + 1) * b ^ 2 * a ^ m := by positivity
    have hid : (a + b) * (a ^ (m + 1) + ((m : ℝ) + 1) * b * a ^ m) -
        (a ^ (m + 2) + ((m : ℝ) + 1 + 1) * b * a ^ (m + 1)) =
        ((m : ℝ) + 1) * b ^ 2 * a ^ m := by ring
    push_cast
    calc a ^ (m + 2) + ((m : ℝ) + 1 + 1) * b * a ^ (m + 1)
        ≤ (a + b) * (a ^ (m + 1) + ((m : ℝ) + 1) * b * a ^ m) := by linarith
      _ ≤ (a + b) * (a + b) ^ (m + 1) := hmul
      _ = (a + b) ^ (m + 2) := (pow_succ' (a + b) (m + 1)).symm

private lemma sum_range_choose_eq (k r : ℕ) :
    ∑ j ∈ Finset.range k, j.choose r = k.choose (r + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- **Halman Recurrence Inequality**:
`U(d, k) + (1 / (d + 1)) * ∑_{j < k} U(d, j) ≤ U(d + 1, k)`. -/
theorem halmanBound_step (d k : ℕ) :
    halmanBound d k + (1 / ((d : ℝ) + 1)) * ∑ j ∈ Finset.range k, halmanBound d j ≤
      halmanBound (d + 1) k := by
  -- Swap sum order in `∑_{j < k} U(d, j)` and apply hockey-stick `∑_{j < k} (j choose r) = k choose
  -- (r+1)`.
  have hsum_swap : ∑ j ∈ Finset.range k, halmanBound d j =
      ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) * (harmonicReal d) ^ r / (r ! : ℝ) := by
    have hpad : ∀ j ∈ Finset.range k,
        halmanBound d j = ∑ r ∈ Finset.range k,
          (j.choose r : ℝ) * (harmonicReal d) ^ r / (r ! : ℝ) := by
      intro j hj
      unfold halmanBound
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) ?_
      intro r _ hr
      have hgt : j < r := by
        rw [Finset.mem_range] at hr; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [mul_div_assoc, ← Finset.sum_mul]
    congr 1
    exact_mod_cast sum_range_choose_eq k r
  rw [hsum_swap, Finset.mul_sum]
  unfold halmanBound
  rw [Finset.sum_range_succ' (fun m ↦ (k.choose m : ℝ) * (harmonicReal d) ^ m / (m ! : ℝ)) k,
    Finset.sum_range_succ' (fun m ↦ (k.choose m : ℝ) * (harmonicReal (d + 1)) ^ m / (m ! : ℝ)) k]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero, div_one]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) le_rfl
  have hber := pow_add_ge_first_order (harmonicReal_nonneg d)
    (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1)) r
  rw [← harmonicReal_succ d] at hber
  have hfac : ((r + 1)! : ℝ) = ((r : ℝ) + 1) * (r ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hlhs : (k.choose (r + 1) : ℝ) * (harmonicReal d) ^ (r + 1) / ((r + 1)! : ℝ) +
      1 / ((d : ℝ) + 1) * ((k.choose (r + 1) : ℝ) * (harmonicReal d) ^ r / (r ! : ℝ)) =
      (k.choose (r + 1) : ℝ) / ((r + 1)! : ℝ) *
        ((harmonicReal d) ^ (r + 1) + ((r : ℝ) + 1) * (1 / ((d : ℝ) +
          1)) * (harmonicReal d) ^ r) := by
    rw [hfac]
    have h1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have h3 : ((d : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hlhs, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left hber (by positivity)

private lemma choose_le_pow_div_factorial (k m : ℕ) :
    (k.choose m : ℝ) ≤ (k : ℝ) ^ m / (m ! : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
  have hnat : k.choose m * m ! ≤ k ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k m
  exact_mod_cast hnat

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hst : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have iht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Sub-exponential closed-form bound for `halmanBound`**:
`halmanBound d k ≤ exp(2 * √(k * H_d)) ≤ exp(2 * √(k * (1 + log(d + 1))))`. -/
theorem halmanBound_le_exp (d k : ℕ) :
    halmanBound d k ≤ Real.exp (2 * Real.sqrt ((k : ℝ) * harmonicReal d)) := by
  set x : ℝ := Real.sqrt ((k : ℝ) * harmonicReal d)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = (k : ℝ) * harmonicReal d :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg k) (harmonicReal_nonneg d))
  have h1 : halmanBound d k ≤ ∑ m ∈ Finset.range (k + 1), (x ^ m / (m ! : ℝ)) ^ 2 := by
    unfold halmanBound
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hch := choose_le_pow_div_factorial k m
    have hpow : (x ^ m / (m ! : ℝ)) ^ 2 =
        ((k : ℝ) ^ m / (m ! : ℝ)) * (harmonicReal d) ^ m / (m ! : ℝ) := by
      rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, hxsq, mul_pow, sq ((m ! : ℝ)), ← div_div,
        mul_div_right_comm]
    rw [hpow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hch (pow_nonneg (harmonicReal_nonneg d) m))
      (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ Finset.range (k + 1), (x ^ m / (m ! : ℝ)) ^ 2 ≤
      (∑ m ∈ Finset.range (k + 1), x ^ m / (m ! : ℝ)) ^ 2 :=
    sum_sq_le_sq_sum_nonneg _ fun m _ ↦ by positivity
  have h3 : ∑ m ∈ Finset.range (k + 1), x ^ m / (m ! : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 (k + 1)
  calc halmanBound d k
      ≤ (∑ m ∈ Finset.range (k + 1), x ^ m / (m ! : ℝ)) ^ 2 := h1.trans h2
    _ ≤ (Real.exp x) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ by positivity) h3 2
    _ = Real.exp (2 * x) := by rw [sq, ← Real.exp_add, two_mul]

/-- Exact Ludwig binary-outdegree sub-exponential bound `L(k) = ∑_{m=0}^k (k choose m) / m!`. -/
noncomputable def ludwigBound (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) / (m ! : ℝ)

lemma ludwigBound_zero : ludwigBound 0 = 1 := by simp [ludwigBound]

lemma ludwigBound_nonneg (k : ℕ) : 0 ≤ ludwigBound k := by
  unfold ludwigBound
  exact Finset.sum_nonneg fun m _ ↦ by positivity

lemma one_le_ludwigBound (k : ℕ) : 1 ≤ ludwigBound k := by
  unfold ludwigBound
  have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  simpa using Finset.single_le_sum (f := fun m ↦ (k.choose m : ℝ) / (m ! : ℝ))
    (fun m _ ↦ by positivity) h0

lemma ludwigBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : ludwigBound k₁ ≤ ludwigBound k₂ := by
  unfold ludwigBound
  calc ∑ m ∈ Finset.range (k₁ + 1), (k₁.choose m : ℝ) / (m ! : ℝ)
      ≤ ∑ m ∈ Finset.range (k₁ + 1), (k₂.choose m : ℝ) / (m ! : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        gcongr
    _ ≤ ∑ m ∈ Finset.range (k₂ + 1), (k₂.choose m : ℝ) / (m ! : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
          fun m _ _ ↦ by positivity

/-- Exact Ludwig recurrence identity: `L(k + 1) = L(k) + (1 / (k + 1)) * ∑_{j ≤ k} L(j)`. -/
theorem ludwigBound_step (k : ℕ) :
    ludwigBound k + (1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.range (k + 1), ludwigBound j =
      ludwigBound (k + 1) := by
  have hswap : ∑ j ∈ Finset.range (k + 1), ludwigBound j =
      ∑ r ∈ Finset.range (k + 1), ((k + 1).choose (r + 1) : ℝ) / (r ! : ℝ) := by
    have hpad : ∀ j ∈ Finset.range (k + 1),
        ludwigBound j = ∑ r ∈ Finset.range (k + 1), (j.choose r : ℝ) / (r ! : ℝ) := by
      intro j hj
      unfold ludwigBound
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) ?_
      intro r _ hr
      have hgt : j < r := by rw [Finset.mem_range] at hr; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast sum_range_choose_eq (k + 1) r
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      1 / ((k : ℝ) + 1) * (((k + 1).choose (r + 1) : ℝ) / (r ! : ℝ)) =
        (k.choose r : ℝ) / ((r + 1)! : ℝ) := by
    intro r _
    have habs : (r + 1) * (k + 1).choose (r + 1) = (k + 1) * k.choose r := by
      have := Nat.add_one_mul_choose_eq k r
      linarith
    have habsR : ((r : ℝ) + 1) * ((k + 1).choose (r + 1) : ℝ) =
      ((k : ℝ) + 1) * (k.choose r : ℝ) := by
      exact_mod_cast habs
    have hfac : ((r + 1)! : ℝ) = ((r : ℝ) + 1) * (r ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp
    linarith
  rw [Finset.sum_congr rfl hterm]
  unfold ludwigBound
  rw [Finset.sum_range_succ' (fun m ↦ ((k + 1).choose m : ℝ) / (m ! : ℝ)) (k + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, div_one]
  have hpadk : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) / (m ! : ℝ) =
      (∑ r ∈ Finset.range (k + 1), (k.choose (r + 1) : ℝ) / ((r + 1)! : ℝ)) + 1 := by
    rw [Finset.sum_range_succ' (fun m ↦ (k.choose m : ℝ) / (m ! : ℝ)) k]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, div_one]
    congr 1
    rw [Finset.sum_range_succ]
    simp
  rw [hpadk, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← add_div, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- **Sharp Ludwig bound**: `ludwigBound k ≤ exp(2 * √k)`. -/
theorem ludwigBound_le_exp (k : ℕ) : ludwigBound k ≤ Real.exp (2 * Real.sqrt (k : ℝ)) := by
  set x : ℝ := Real.sqrt (k : ℝ)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  have h1 : ludwigBound k ≤ ∑ m ∈ Finset.range (k + 1), (x ^ m / (m ! : ℝ)) ^ 2 := by
    unfold ludwigBound
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hch := choose_le_pow_div_factorial k m
    have hpow : (x ^ m / (m ! : ℝ)) ^ 2 = (k : ℝ) ^ m / ((m ! : ℝ) ^ 2) := by
      rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, hxsq]
    rw [hpow, sq ((m ! : ℝ)), ← div_div]
    exact div_le_div_of_nonneg_right hch (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ Finset.range (k + 1), (x ^ m / (m ! : ℝ)) ^ 2 ≤
      (∑ m ∈ Finset.range (k + 1), x ^ m / (m ! : ℝ)) ^ 2 :=
    sum_sq_le_sq_sum_nonneg _ fun m _ ↦ by positivity
  have h3 : ∑ m ∈ Finset.range (k + 1), x ^ m / (m ! : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 (k + 1)
  calc ludwigBound k
      ≤ (∑ m ∈ Finset.range (k + 1), x ^ m / (m ! : ℝ)) ^ 2 := h1.trans h2
    _ ≤ (Real.exp x) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ by positivity) h3 2
    _ = Real.exp (2 * x) := by rw [sq, ← Real.exp_add, two_mul]

end SubexponentialRecurrences

end Papers.arxiv_2312_13912
