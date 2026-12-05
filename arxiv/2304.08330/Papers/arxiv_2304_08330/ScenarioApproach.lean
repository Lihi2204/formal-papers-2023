module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Liu, Andrea Turrini, Moritz Hahn, Bai
   Xue, Lijun Zhang, "Scenario Approach for Parametric Markov Models", arXiv:2304.08330,
   https://arxiv.org/abs/2304.08330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2304_08330.ScenarioDefs

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2304_08330.ScenarioMoments
import Papers.arxiv_2304_08330.ScenarioPerturbed

/-!
# The Scenario Approach: Campi–Garatti–Prandini Sample Complexity (Theorem 1)

This module proves Theorem 1 (`thm:PACnumberOfSamples`, `main.tex:485-492`, Campi–Garatti–Prandini
2009) of Ying Liu, Andrea Turrini, Moritz Hahn, Bai Xue, and Lijun Zhang,
*Scenario Approach for Parametric Markov Models* (`arXiv:2304.08330`), strictly under standard
Lean axioms.

Combining the perturbed slack tail bound (`ScenarioPerturbed.lean`) with pointwise convergence
`δ → 0⁺`, automatic measurability of the unique scenario minimizer `θStar` via local-to-global
convexity, Fatou's lemma, `R → ∞`, `ε' ↑ ε`, and the Chernoff sample complexity bound
(`ScenarioMoments.lean`), we obtain the exact sample bound `l ≥ (2 / ε) * (ln (1 / η) + m)`.

## Main results

* `Papers.arxiv_2304_08330.scenario_pac_sample_bound`: Theorem 1 (`thm:PACnumberOfSamples`,
  `main.tex:485-492`), proved unconditionally under standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory Topology

namespace Papers.arxiv_2304_08330

/-! ### Main Theorem: Theorem 1 (`thm:PACnumberOfSamples`, Campi–Garatti–Prandini 2009) -/

/-- **Theorem 1** (`thm:PACnumberOfSamples`, `main.tex:485-492`, Campi–Garatti–Prandini 2009):
If the scenario convex optimization problem (Eq. (2)) with `l` i.i.d. constraints drawn from `P`
is feasible and admits a unique optimal solution `θStar ωs ∈ Θ ⊆ ℝ^m`, and
`l ≥ (2 / ε) * (ln (1 / η) + m)` with `ε, η ∈ (0, 1]`, then with confidence at least `1 - η`
(under the product measure `P^l`), the violation probability `P({ω | f_ω(θStar ωs) > 0})` is
strictly less than `ε`.

Proved unconditionally under standard Lean axioms. -/
theorem scenario_pac_sample_bound {m l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Set (Fin m → ℝ)} (hΘ_conv : Convex ℝ Θ) (hΘ_closed : IsClosed Θ)
    (a : Fin m → ℝ)
    (f : Ω → (Fin m → ℝ) → ℝ)
    (hf_conv : ∀ ω, ConvexOn ℝ Θ (f ω))
    (hf_cont : ∀ ω, ContinuousOn (f ω) Θ)
    (hf_meas : ∀ θ ∈ Θ, Measurable (fun ω => f ω θ))
    (θStar : (Fin l → Ω) → (Fin m → ℝ))
    (hUnique : ∀ ωs : Fin l → Ω, IsUniqueScenarioOpt Θ a f ωs (θStar ωs))
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hl : (2 / ε) * (Real.log (1 / η) + (m : ℝ)) ≤ (l : ℝ)) :
    ENNReal.ofReal (1 - η) ≤
      (Measure.pi fun _ : Fin l => P)
        {ωs : Fin l → Ω | violationProb P f (θStar ωs) < ENNReal.ofReal ε} := by
  -- Trivial case `η = 1`: `1 - η = 0`.
  rcases eq_or_lt_of_le hη1 with rfl | hη_lt1
  · simp
  -- Ensure `m + 1 ≤ l`.
  have hl_ge : m + 1 ≤ l := by
    have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη_lt1)
    have h2e : (2 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have hm1 : (m : ℝ) < (l : ℝ) := by
      have h1 : (2 : ℝ) * (Real.log (1 / η) + (m : ℝ)) ≤ (l : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right h2e (by positivity)) hl
      linarith
    exact_mod_cast (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hm1) : m + 1 ≤ l)
  -- Pick a base point `θ₀ ∈ Θ` (from feasibility of any tuple `ωs₀`).
  have hΩ_ne : Nonempty Ω := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hempty]
    have h1 : P Set.univ = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  let ω₀ : Ω := Classical.arbitrary Ω
  let θ₀ : Fin m → ℝ := θStar (fun _ => ω₀)
  have hθ₀ : θ₀ ∈ Θ := (hUnique (fun _ => ω₀)).1.1.1
  -- Build the perturbed setup for any radius `R ≥ ‖θ₀‖` and parameter `δ > 0`.
  let mkSetup (R : ℝ) (hR : ‖θ₀‖ ≤ R) (δ : ℝ) (hδ : 0 < δ) : PerturbedSetup m Ω :=
    { P := P
      hP := inferInstance
      Θ := Θ
      hΘ_conv := hΘ_conv
      hΘ_closed := hΘ_closed
      a := a
      f := f
      hf_conv := hf_conv
      hf_cont := hf_cont
      hf_meas := hf_meas
      θ₀ := θ₀
      hθ₀ := hθ₀
      R := R
      hR := hR
      δ := δ
      hδ := hδ }
  -- Step 1: Pointwise convergence `(sol_{δ_n} (ωs, us)) → (θStar ωs, 0)` for `‖θStar ωs‖ ≤ R`.
  have hconv_sol : ∀ (R : ℝ) (hR : ‖θ₀‖ ≤ R) (ωs : Fin l → Ω) (us : Fin l → ℝ),
      ‖θStar ωs‖ ≤ R → (∀ i, us i ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun n : ℕ =>
          headVec ((mkSetup R hR (1 / ((n : ℝ) + 1)) (by positivity)).sol (fun i => (ωs i, us i))))
        atTop (nhds (θStar ωs)) ∧
      Tendsto (fun n : ℕ =>
          slackVal ((mkSetup R hR (1 / ((n : ℝ) + 1)) (by positivity)).sol (fun i => (ωs i, us i))))
        atTop (nhds 0) := by
    intro R hR ωs us hnormR hus
    let δseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hδpos : ∀ n : ℕ, 0 < δseq n := fun n => by unfold δseq; positivity
    let Sseq (n : ℕ) : PerturbedSetup m Ω := mkSetup R hR (δseq n) (hδpos n)
    let xseq (n : ℕ) : Fin (m + 1) → ℝ := (Sseq n).sol (fun i => (ωs i, us i))
    -- `(θStar ωs, 0)` is feasible for every `Sseq n`!
    have hstar_feas : ∀ n : ℕ,
        joinVec (θStar ωs) 0 ∈ (Sseq n).feasSet (fun i => (ωs i, us i)) Finset.univ := by
      intro n
      refine ⟨⟨by simpa [headVec_joinVec] using (hUnique ωs).1.1.1,
        by simpa [headVec_joinVec] using hnormR, by simp [slackVal_joinVec]⟩, fun i _ => ?_⟩
      rw [PerturbedSetup.g_eq, headVec_joinVec, slackVal_joinVec, sub_zero]
      have hf0 : f (ωs i) (θStar ωs) ≤ 0 := (hUnique ωs).1.1.2 i
      have hdu : 0 ≤ δseq n * us i := mul_nonneg (hδpos n).le (hus i).1
      linarith
    have hphi_le : ∀ n : ℕ, (Sseq n).phi (xseq n) ≤ (Sseq n).phi (joinVec (θStar ωs) 0) :=
      fun n => (Sseq n).solOn_opt _ Finset.univ _ (hstar_feas n)
    -- Bound the slack `slackVal (xseq n) ≤ C_R * δseq n` and show `xseq n` lies in a compact ball.
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
    have hlin_bound : ∀ θ : Fin m → ℝ, ‖θ‖ ≤ R →
        |linObj a θ| ≤ (∑ j : Fin m, |a j|) * R := fun θ hθ => by
      calc
        |∑ j : Fin m, a j * θ j| ≤ ∑ j : Fin m, |a j * θ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |a j| * |θ j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin m, |a j| * R := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (le_trans (norm_le_pi_norm θ j) hθ) (abs_nonneg _)
        _ = (∑ j : Fin m, |a j|) * R := (Finset.sum_mul _ _ _).symm
    let M0 : ℝ := 2 * (∑ j : Fin m, |a j|) * R + (m + 1 : ℝ) * R ^ 2
    have hM0_nn : 0 ≤ M0 :=
      add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hR0)
        (by positivity)
    have hslack_bound : ∀ n : ℕ, slackVal (xseq n) ≤ M0 * δseq n := by
      intro n
      have hmem := (Sseq n).solOn_mem_C (fun i => (ωs i, us i)) Finset.univ
      have hle := hphi_le n
      simp only [PerturbedSetup.phi_eq, headVec_joinVec, slackVal_joinVec, mul_zero,
        zero_add] at hle
      have hsq_nn : 0 ≤ δseq n * ∑ i : Fin (m + 1), (xseq n i) ^ 2 :=
        mul_nonneg (hδpos n).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hstar_sq : ∑ i : Fin (m + 1), (joinVec (θStar ωs) 0 i) ^ 2 ≤ (m + 1 : ℝ) * R ^ 2 := by
        calc
          ∑ i : Fin (m + 1), (joinVec (θStar ωs) 0 i) ^ 2
            ≤ ∑ _i : Fin (m + 1), R ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp only [joinVec_last, ne_eq, OfNat.ofNat_ne_zero,
                    not_false_eq_true, zero_pow]
                  exact sq_nonneg R
                · simp only [joinVec_castSucc]
                  have habs : |θStar ωs j| ≤ R := le_trans (norm_le_pi_norm (θStar ωs) j) hnormR
                  nlinarith [sq_abs (θStar ωs j), abs_nonneg (θStar ωs j)]
          _ = (m + 1 : ℝ) * R ^ 2 := by simp
      have hδle1 : δseq n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hlin1 := (abs_le.mp (hlin_bound (headVec (xseq n)) hmem.2.1)).1
      have hlin2 := (abs_le.mp (hlin_bound (θStar ωs) hnormR)).2
      have hmul : (1 / δseq n) * slackVal (xseq n) ≤ M0 := by
        have hst :
            δseq n * ∑ i : Fin (m + 1), (joinVec (θStar ωs) 0 i) ^ 2 ≤ (m + 1 : ℝ) * R ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_left hstar_sq (hδpos n).le)
            (by nlinarith [show (0 : ℝ) ≤ (m + 1 : ℝ) * R ^ 2 by positivity])
        linarith
      have hmul' := mul_le_mul_of_nonneg_right hmul (hδpos n).le
      have hcancel : (1 / δseq n) * slackVal (xseq n) * δseq n = slackVal (xseq n) := by
        field_simp [ne_of_gt (hδpos n)]
      linarith
    have hδ_tendsto : Tendsto δseq atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hslack_tendsto : Tendsto (fun n => slackVal (xseq n)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hδ_tendsto.const_mul M0) ?_ hslack_bound
      intro n
      exact ((Sseq n).solOn_mem_C _ _).2.2
    -- Every subsequence of `headVec ∘ xseq` has a sub-subsequence tending to `θStar ωs`.
    have hhead_tendsto : Tendsto (fun n => headVec (xseq n)) atTop (nhds (θStar ωs)) := by
      have hK : IsCompact (Θ ∩ Metric.closedBall (0 : Fin m → ℝ) R) :=
        (isCompact_closedBall (0 : Fin m → ℝ) R).of_isClosed_subset
          (hΘ_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
      have hmemK : ∀ n, headVec (xseq n) ∈ Θ ∩ Metric.closedBall (0 : Fin m → ℝ) R := fun n =>
        ⟨((Sseq n).solOn_mem_C _ _).1, Metric.mem_closedBall.mpr (by
          have h := ((Sseq n).solOn_mem_C (fun i => (ωs i, us i)) Finset.univ).2.1
          simpa [dist_zero_right, xseq, Sseq, mkSetup, PerturbedSetup.sol_eq_solOn_univ] using h)⟩
      rw [Metric.tendsto_atTop]
      by_contra hnot
      push Not at hnot
      obtain ⟨r₀, hr₀, hfreq⟩ := hnot
      have hnext : ∀ N : ℕ, ∃ n, N < n ∧ r₀ ≤ dist (headVec (xseq n)) (θStar ωs) := fun N => by
        obtain ⟨n, hn, hd⟩ := hfreq (N + 1)
        exact ⟨n, by omega, hd⟩
      let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ k => (hnext k).choose)
      have hψ_strict : StrictMono ψ :=
        strictMono_nat_of_lt_succ fun k => (hnext (ψ k)).choose_spec.1
      have hψ_dist : ∀ k, r₀ ≤ dist (headVec (xseq (ψ k))) (θStar ωs) := fun k => by
        cases k with
        | zero => exact (hfreq 0).choose_spec.2
        | succ k => exact (hnext (ψ k)).choose_spec.2
      obtain ⟨θbar, hθbarK, φ₀, hφ₀_strict, hφ₀_lim⟩ :=
        hK.tendsto_subseq (fun k => hmemK (ψ k))
      let φ : ℕ → ℕ := ψ ∘ φ₀
      have hφ_strict : StrictMono φ := hψ_strict.comp hφ₀_strict
      have hφ_lim : Tendsto (fun n => headVec (xseq (φ n))) atTop (nhds θbar) := hφ₀_lim
      have hθbar_mem : θbar ∈ Θ := hθbarK.1
      have hfeas_bar : IsScenarioFeasible Θ f ωs θbar := by
        refine ⟨hθbar_mem, fun i => ?_⟩
        have hf_lim :
            Tendsto (fun n => f (ωs i) (headVec (xseq (φ n)))) atTop (nhds (f (ωs i) θbar)) := by
          have hcont_at : ContinuousWithinAt (f (ωs i)) Θ θbar := hf_cont (ωs i) θbar hθbar_mem
          exact hcont_at.tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
              (Eventually.of_forall fun n => (hmemK (φ n)).1))
        have hrhs_lim :
            Tendsto (fun n => slackVal (xseq (φ n)) + δseq (φ n) * us i) atTop (nhds 0) := by
          have h1 := hslack_tendsto.comp hφ_strict.tendsto_atTop
          have h2 := (hδ_tendsto.comp hφ_strict.tendsto_atTop).mul_const (us i)
          simpa using h1.add h2
        refine le_of_tendsto_of_tendsto hf_lim hrhs_lim (Eventually.of_forall fun n => ?_)
        have hgf : f (ωs i) (headVec (xseq (φ n))) - slackVal (xseq (φ n)) -
            δseq (φ n) * us i ≤ 0 :=
          (Sseq (φ n)).solOn_feas (fun j => (ωs j, us j)) Finset.univ i (Finset.mem_univ i)
        linarith
      have hopt_bar : linObj a θbar ≤ linObj a (θStar ωs) := by
        have hlin_lim :
            Tendsto (fun n => linObj a (headVec (xseq (φ n)))) atTop (nhds (linObj a θbar)) :=
          (continuous_linObj a).continuousAt.tendsto.comp hφ_lim
        have hup_lim : Tendsto (fun n =>
            linObj a (θStar ωs) + δseq (φ n) * ∑ i : Fin (m + 1), (joinVec (θStar ωs) 0 i) ^ 2)
            atTop (nhds (linObj a (θStar ωs))) := by
          have h1 := (hδ_tendsto.comp hφ_strict.tendsto_atTop).mul_const
            (∑ i : Fin (m + 1), (joinVec (θStar ωs) 0 i) ^ 2)
          simpa using tendsto_const_nhds.add h1
        refine le_of_tendsto_of_tendsto hlin_lim hup_lim (Eventually.of_forall fun n => ?_)
        have hle := hphi_le (φ n)
        simp only [PerturbedSetup.phi_eq, headVec_joinVec, slackVal_joinVec, mul_zero,
          zero_add] at hle
        have h1 : 0 ≤ (1 / δseq (φ n)) * slackVal (xseq (φ n)) :=
          mul_nonneg (by positivity) ((Sseq (φ n)).solOn_mem_C _ _).2.2
        have h2 : 0 ≤ δseq (φ n) * ∑ i : Fin (m + 1), (xseq (φ n) i) ^ 2 :=
          mul_nonneg (hδpos (φ n)).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      have hbar_eq : θbar = θStar ωs :=
        (hUnique ωs).2 θbar
          ⟨hfeas_bar, fun θ' hθ' => le_trans hopt_bar ((hUnique ωs).1.2 θ' hθ')⟩
      have hd_lim : Tendsto (fun n => dist (headVec (xseq (φ n))) (θStar ωs)) atTop (nhds 0) := by
        have h : Tendsto (fun n => dist (headVec (xseq (φ n))) (θStar ωs)) atTop
            (nhds (dist θbar (θStar ωs))) :=
          (continuous_id.dist continuous_const).continuousAt.tendsto.comp hφ_lim
        simpa [hbar_eq] using h
      have hle0 : r₀ ≤ 0 :=
        ge_of_tendsto hd_lim (Eventually.of_forall fun n => hψ_dist (φ₀ n))
      linarith
    exact ⟨hhead_tendsto, hslack_tendsto⟩
  -- Step 2: Automatic measurability of `θStar` via the local-to-global convexity argument.
  have hmeas_θStar : Measurable θStar := by
    have hmeas_closedBall : ∀ (c : Fin m → ℝ) (r : ℝ), 0 ≤ r →
        MeasurableSet (θStar ⁻¹' Metric.closedBall c r) := by
      intro c r hr
      let R : ℝ := max ‖θ₀‖ (‖c‖ + r + 1)
      have hR : ‖θ₀‖ ≤ R := le_max_left _ _
      have hR_gt : ‖c‖ + r < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      let Sseq (n : ℕ) : PerturbedSetup m Ω :=
        mkSetup R hR (1 / ((n : ℝ) + 1)) (by positivity)
      let xseq (n : ℕ) (ωs : Fin l → Ω) : Fin (m + 1) → ℝ :=
        (Sseq n).sol (fun i => (ωs i, (1 : ℝ)))
      have hxseq_meas : ∀ n : ℕ, Measurable (xseq n) := fun n =>
        ((Sseq n).measurable_solOn Finset.univ).comp
          (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk measurable_const)
      have heq : θStar ⁻¹' Metric.closedBall c r =
          (⋂ j : ℕ, ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n),
              {ωs : Fin l → Ω | dist (headVec (xseq n ωs)) c < r + 1 / ((j : ℝ) + 1)}) ∩
          (⋂ j : ℕ, ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n),
              {ωs : Fin l → Ω | slackVal (xseq n ωs) < 1 / ((j : ℝ) + 1)}) := by
        ext ωs
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        constructor
        · intro hmem
          have hnorm_le : ‖θStar ωs‖ ≤ R := by
            have hdist : ‖θStar ωs - c‖ ≤ r := by
              simpa [dist_eq_norm] using Metric.mem_closedBall.mp hmem
            have htri : ‖θStar ωs‖ ≤ ‖θStar ωs - c‖ + ‖c‖ := by
              calc
                ‖θStar ωs‖ = ‖(θStar ωs - c) + c‖ := by abel_nf
                _ ≤ ‖θStar ωs - c‖ + ‖c‖ := norm_add_le _ _
            linarith
          have ⟨hhead, hslack⟩ := hconv_sol R hR ωs (fun _ => 1) hnorm_le
            (fun _ => ⟨zero_le_one, le_rfl⟩)
          constructor
          · intro j
            have hdist_lim : Tendsto (fun n => dist (headVec (xseq n ωs)) c) atTop
                (nhds (dist (θStar ωs) c)) :=
              (continuous_id.dist continuous_const).continuousAt.tendsto.comp hhead
            have hlt : dist (θStar ωs) c < r + 1 / ((j : ℝ) + 1) := by
              have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
              linarith [Metric.mem_closedBall.mp hmem]
            exact Filter.eventually_atTop.mp (hdist_lim.eventually (isOpen_Iio.mem_nhds hlt))
          · intro j
            have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
            exact Filter.eventually_atTop.mp (hslack.eventually (isOpen_Iio.mem_nhds hpos))
        · rintro ⟨hdist_all, hslack_all⟩
          have hslack_lim : Tendsto (fun n => slackVal (xseq n ωs)) atTop (nhds 0) := by
            rw [Metric.tendsto_atTop]
            intro ε₀ hε₀
            obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε₀
            obtain ⟨N₀, hN₀⟩ := hslack_all j
            refine ⟨N₀, fun n hn => ?_⟩
            have hs0 : 0 ≤ slackVal (xseq n ωs) :=
              ((Sseq n).solOn_mem_C (fun i => (ωs i, (1 : ℝ))) Finset.univ).2.2
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
            exact lt_trans (hN₀ n hn) hj
          have hK : IsCompact (Θ ∩ Metric.closedBall (0 : Fin m → ℝ) R) :=
            (isCompact_closedBall (0 : Fin m → ℝ) R).of_isClosed_subset
              (hΘ_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
          have hmemK : ∀ n, headVec (xseq n ωs) ∈ Θ ∩ Metric.closedBall (0 : Fin m → ℝ) R :=
            fun n => ⟨((Sseq n).solOn_mem_C _ _).1, Metric.mem_closedBall.mpr (by
              have h := ((Sseq n).solOn_mem_C (fun i => (ωs i, (1 : ℝ))) Finset.univ).2.1
              simpa [dist_zero_right, xseq, Sseq, mkSetup,
                PerturbedSetup.sol_eq_solOn_univ] using h)⟩
          obtain ⟨θbar, hθbarK, φ, hφ_strict, hφ_lim⟩ := hK.tendsto_subseq hmemK
          have hθbar_ball : θbar ∈ Metric.closedBall c r := by
            rw [Metric.mem_closedBall]
            refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
            obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε₀
            obtain ⟨N₀, hN₀⟩ := hdist_all j
            have hdist_lim : Tendsto (fun n => dist (headVec (xseq (φ n) ωs)) c) atTop
                (nhds (dist θbar c)) :=
              (continuous_id.dist continuous_const).continuousAt.tendsto.comp hφ_lim
            have hev : ∀ᶠ n in atTop, dist (headVec (xseq (φ n) ωs)) c ≤ r + 1 / ((j : ℝ) + 1) := by
              filter_upwards [hφ_strict.tendsto_atTop.eventually (Filter.eventually_ge_atTop N₀)]
                with n hn
              exact le_of_lt (hN₀ (φ n) hn)
            have hle := le_of_tendsto hdist_lim hev
            linarith
          have hθbar_norm_lt : ‖θbar‖ < R := by
            have hdist : ‖θbar - c‖ ≤ r := by
              simpa [dist_eq_norm] using Metric.mem_closedBall.mp hθbar_ball
            have htri : ‖θbar‖ ≤ ‖θbar - c‖ + ‖c‖ := by
              calc
                ‖θbar‖ = ‖(θbar - c) + c‖ := by abel_nf
                _ ≤ ‖θbar - c‖ + ‖c‖ := norm_add_le _ _
            linarith
          have hδ_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hfeas_bar : IsScenarioFeasible Θ f ωs θbar := by
            refine ⟨hθbarK.1, fun i => ?_⟩
            have hf_lim : Tendsto (fun n => f (ωs i) (headVec (xseq (φ n) ωs))) atTop
                (nhds (f (ωs i) θbar)) :=
              (hf_cont (ωs i) θbar hθbarK.1).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
                  (Eventually.of_forall fun n => (hmemK (φ n)).1))
            have hrhs_lim : Tendsto
                (fun n => slackVal (xseq (φ n) ωs) + 1 / ((φ n : ℝ) + 1)) atTop (nhds 0) := by
              simpa using (hslack_lim.comp hφ_strict.tendsto_atTop).add
                (hδ_lim.comp hφ_strict.tendsto_atTop)
            refine le_of_tendsto_of_tendsto hf_lim hrhs_lim (Eventually.of_forall fun n => ?_)
            have hgf : f (ωs i) (headVec (xseq (φ n) ωs)) - slackVal (xseq (φ n) ωs) -
                (1 / ((φ n : ℝ) + 1)) * 1 ≤ 0 :=
              (Sseq (φ n)).solOn_feas (fun j => (ωs j, (1 : ℝ))) Finset.univ i (Finset.mem_univ i)
            linarith
          -- Prove `θbar = θStar ωs` using strict interiority `‖θbar‖ < R` and convexity!
          have hbar_eq : θbar = θStar ωs := by
            by_contra hne
            have hlt_obj : linObj a (θStar ωs) < linObj a θbar := by
              refine lt_of_le_of_ne ((hUnique ωs).1.2 θbar hfeas_bar) fun heq => hne ?_
              exact (hUnique ωs).2 θbar
                ⟨hfeas_bar, fun θ' hθ' => heq ▸ (hUnique ωs).1.2 θ' hθ'⟩
            have hseg_cont : Continuous (fun t : ℝ => (1 - t) • θbar + t • θStar ωs) := by
              fun_prop
            have hball_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                ‖(1 - t) • θbar + t • θStar ωs‖ < R ∧ t ∈ Set.Ioo (0 : ℝ) 1 := by
              have h1 : ∀ᶠ t in nhds (0 : ℝ), ‖(1 - t) • θbar + t • θStar ωs‖ < R :=
                (hseg_cont.norm).continuousAt.eventually
                  (isOpen_Iio.mem_nhds (by simpa using hθbar_norm_lt))
              exact (h1.filter_mono nhdsWithin_le_nhds).and
                (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
            obtain ⟨t, ht_norm, ht0, ht1⟩ := hball_ev.exists
            let θt := (1 - t) • θbar + t • θStar ωs
            have hθt_feas : ∀ n : ℕ, joinVec θt 0 ∈
                (Sseq n).feasSet (fun i => (ωs i, (1 : ℝ))) Finset.univ := fun n => by
              refine ⟨⟨by
                simpa [headVec_joinVec] using
                  hΘ_conv hθbarK.1 (hUnique ωs).1.1.1 (by linarith) ht0.le (by ring),
                by simpa [headVec_joinVec] using ht_norm.le, by simp [slackVal_joinVec]⟩,
                fun i _ => ?_⟩
              simp only [PerturbedSetup.g_eq, Sseq, mkSetup, headVec_joinVec, slackVal_joinVec,
                sub_zero, mul_one]
              have hfc : f (ωs i) θt ≤ (1 - t) * f (ωs i) θbar + t * f (ωs i) (θStar ωs) := by
                simpa [θt, smul_eq_mul] using
                  (hf_conv (ωs i)).2 hθbarK.1 (hUnique ωs).1.1.1
                    (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
              have hposδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              nlinarith [hfeas_bar.2 i, (hUnique ωs).1.1.2 i]
            have hlin_lim : Tendsto (fun n => linObj a (headVec (xseq (φ n) ωs))) atTop
                (nhds (linObj a θbar)) :=
              (continuous_linObj a).continuousAt.tendsto.comp hφ_lim
            have hup_lim : Tendsto (fun n => linObj a θt +
                (1 / ((φ n : ℝ) + 1)) * ∑ i : Fin (m + 1), (joinVec θt 0 i) ^ 2) atTop
                (nhds (linObj a θt)) := by
              simpa using tendsto_const_nhds.add
                ((hδ_lim.comp hφ_strict.tendsto_atTop).mul_const _)
            have hbar_le_t : linObj a θbar ≤ linObj a θt := by
              refine le_of_tendsto_of_tendsto hlin_lim hup_lim (Eventually.of_forall fun n => ?_)
              have hopt : (1 / (1 / ((φ n : ℝ) + 1))) * slackVal (xseq (φ n) ωs) +
                  linObj a (headVec (xseq (φ n) ωs)) +
                  (1 / ((φ n : ℝ) + 1)) * ∑ i : Fin (m + 1), (xseq (φ n) ωs i) ^ 2 ≤
                  (1 / (1 / ((φ n : ℝ) + 1))) * 0 + linObj a θt +
                  (1 / ((φ n : ℝ) + 1)) * ∑ i : Fin (m + 1), (joinVec θt 0 i) ^ 2 := by
                have h := (Sseq (φ n)).solOn_opt _ Finset.univ _ (hθt_feas (φ n))
                simpa only [PerturbedSetup.phi_eq, headVec_joinVec, slackVal_joinVec,
                  Sseq, mkSetup, xseq, PerturbedSetup.sol_eq_solOn_univ] using h
              have h1 : 0 ≤ (1 / (1 / ((φ n : ℝ) + 1))) * slackVal (xseq (φ n) ωs) :=
                mul_nonneg (by positivity) ((Sseq (φ n)).solOn_mem_C _ _).2.2
              have h2 : 0 ≤ (1 / ((φ n : ℝ) + 1)) * ∑ i : Fin (m + 1), (xseq (φ n) ωs i) ^ 2 :=
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              linarith
            have hlin_t : linObj a θt = (1 - t) * linObj a θbar + t * linObj a (θStar ωs) :=
              linObj_smul_add a θbar (θStar ωs) (1 - t) t
            nlinarith
          exact hbar_eq ▸ hθbar_ball
      rw [heq]
      refine (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N₀ =>
        MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N₀ =>
          MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
      · have hdist_meas : Measurable (fun x : Fin (m + 1) → ℝ => dist (headVec x) c) :=
          (continuous_id.dist continuous_const).measurable.comp continuous_headVec.measurable
        exact measurableSet_lt (hdist_meas.comp (hxseq_meas n)) measurable_const
      · exact measurableSet_lt (continuous_slackVal.measurable.comp (hxseq_meas n)) measurable_const
    -- Every open set is a countable union of closed balls around a countable dense set.
    obtain ⟨qset, hq_count, hq_dense⟩ := TopologicalSpace.exists_countable_dense (Fin m → ℝ)
    obtain ⟨Q, hQ_range⟩ := hq_count.exists_eq_range hq_dense.nonempty
    refine measurable_of_isOpen fun U hU => ?_
    let idx := {p : ℕ × ℕ // Metric.closedBall (Q p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
    have hU_eq : U = ⋃ p : idx, Metric.closedBall (Q p.1.1) (1 / ((p.1.2 : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · intro hxU
        obtain ⟨δu, hδu_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δu / 3 by positivity)
        have hrad : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨y, hy_ball, ⟨k, rfl⟩⟩ := mem_closure_iff.mp (hQ_range ▸ hq_dense x)
          (Metric.ball x (1 / ((n : ℝ) + 1))) Metric.isOpen_ball (Metric.mem_ball_self hrad)
        have hsub : Metric.closedBall (Q k) (1 / ((n : ℝ) + 1)) ⊆ U := fun w hw => by
          refine hball ?_
          rw [Metric.mem_ball]
          have h1 : dist w (Q k) ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.mp hw
          have h2 : dist (Q k) x < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hy_ball
          linarith [dist_triangle w (Q k) x]
        refine ⟨⟨(k, n), hsub⟩, Metric.mem_closedBall.mpr ?_⟩
        rw [dist_comm]
        exact le_of_lt (Metric.mem_ball.mp hy_ball)
      · rintro ⟨⟨p, hp⟩, hx⟩
        exact hp hx
    rw [hU_eq, Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun p => hmeas_closedBall (Q p.1.1) _ (by positivity)
  have hmeas_viol : Measurable (fun ωs : Fin l → Ω => violationProb P f (θStar ωs)) := by
    have hf_joint : Measurable (fun p : Θ × Ω => f p.2 p.1.1) :=
      MeasureTheory.measurable_uncurry_of_continuous_of_measurable
        (u := fun (θ : Θ) (ω : Ω) => f ω θ.1)
        (fun ω => (hf_cont ω).domRestrict) (fun θ => hf_meas θ.1 θ.2)
    have hset : MeasurableSet {p : Θ × Ω | 0 < f p.2 p.1.1} :=
      measurableSet_lt measurable_const hf_joint
    have hm : Measurable (fun θ : Θ => P (Prod.mk θ ⁻¹' {p : Θ × Ω | 0 < f p.2 p.1.1})) :=
      measurable_measure_prodMk_left (ν := P) hset
    exact fun _ hs => (hmeas_θStar.subtype_mk (h := fun ωs => (hUnique ωs).1.1.1)) (hm hs)
  -- Step 3: Fatou pass from `perturbed_tail_bound` to `{ωs | ‖θStar ωs‖ ≤ R ∧ ε' < V(θStar ωs)}`.
  have hbound_R_eps' : ∀ (R : ℝ) (hR : ‖θ₀‖ ≤ R) {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1),
      (Measure.pi fun _ : Fin l => P)
          {ωs : Fin l → Ω | ‖θStar ωs‖ ≤ R ∧ ENNReal.ofReal ε' < violationProb P f (θStar ωs)} ≤
        ENNReal.ofReal
          (∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * ε' ^ i * (1 - ε') ^ (l - i)) := by
    intro R hR ε' hε'0 hε'1
    let Sseq (n : ℕ) : PerturbedSetup m Ω := mkSetup R hR (1 / ((n : ℝ) + 1)) (by positivity)
    have hvol01 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      PerturbedSetup.isProbabilityMeasure_vol01
    let vol01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P' : Measure (Ω × ℝ) := P.prod vol01
    have hP'prob : IsProbabilityMeasure P' := (Sseq 0).isProbabilityMeasure_P'
    let μl : Measure (Fin l → Ω) := Measure.pi fun _ : Fin l => P
    let μ'l : Measure (Fin l → Ω × ℝ) := Measure.pi fun _ : Fin l => P'
    let E : Set (Fin l → Ω) :=
      {ωs | ‖θStar ωs‖ ≤ R ∧ ENNReal.ofReal ε' < violationProb P f (θStar ωs)}
    have hE_meas : MeasurableSet E :=
      (measurableSet_le hmeas_θStar.norm measurable_const).inter
        (measurableSet_lt measurable_const hmeas_viol)
    -- Show `μl E = μ'l {zs | fst zs ∈ E ∧ ∀ i, snd (zs i) ∈ [0, 1]}`.
    have hlift_eq : μl E = μ'l {zs : Fin l → Ω × ℝ | (fun i => (zs i).1) ∈ E ∧
        ∀ i : Fin l, (zs i).2 ∈ Set.Icc (0 : ℝ) 1} := by
      -- Map `(Fin l → Ω × ℝ)` to `(Fin l → Ω)` via `fun zs i => (zs i).1` (measure-preserving!).
      have hproj_mp : MeasurePreserving (fun zs : Fin l → Ω × ℝ => fun i => (zs i).1) μ'l μl := by
        have hcomp : ∀ i : Fin l, MeasurePreserving (Prod.fst : Ω × ℝ → Ω) P' P := fun _ =>
          MeasureTheory.measurePreserving_fst
        exact MeasureTheory.measurePreserving_pi (fun _ : Fin l => P') (fun _ : Fin l => P) hcomp
      have hpre := hproj_mp.measure_preimage hE_meas.nullMeasurableSet
      have hae_box : ∀ᵐ zs : Fin l → Ω × ℝ ∂μ'l, ∀ i : Fin l, (zs i).2 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_all_iff]
        intro i
        have hcoord : MeasurePreserving (fun zs : Fin l → Ω × ℝ => (zs i).2) μ'l vol01 :=
          MeasureTheory.measurePreserving_snd.comp (MeasureTheory.measurePreserving_eval _ i)
        have hzero : vol01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
          simp [vol01, Measure.restrict_apply measurableSet_Icc.compl]
        exact hcoord.quasiMeasurePreserving.ae (ae_iff.mpr hzero)
      have hae_set :
          (fun zs : Fin l → Ω × ℝ => fun i => (zs i).1) ⁻¹' E =ᵐ[μ'l]
            {zs : Fin l → Ω × ℝ | (fun i => (zs i).1) ∈ E ∧
              ∀ i : Fin l, (zs i).2 ∈ Set.Icc (0 : ℝ) 1} := by
        filter_upwards [hae_box] with zs hzs
        exact ⟨fun h => ⟨h, hzs⟩, fun h => h.1⟩
      rw [← hpre, measure_congr hae_set]
    rw [hlift_eq]
    -- On every `zs` with `fst zs ∈ E` and `snd zs ∈ [0, 1]^l`, eventually `ε' < (Sseq n).violProb`.
    have hev_viol : ∀ zs : Fin l → Ω × ℝ,
        (fun i => (zs i).1) ∈ E → (∀ i, (zs i).2 ∈ Set.Icc (0 : ℝ) 1) →
        ∀ᶠ n in atTop, ε' < (Sseq n).violProb ((Sseq n).sol zs) := by
      intro zs hzsE hzsU
      let ωs : Fin l → Ω := fun i => (zs i).1
      let us : Fin l → ℝ := fun i => (zs i).2
      have hzs_eq : zs = fun i => (ωs i, us i) := by ext i <;> rfl
      have ⟨hhead, hslack⟩ := hconv_sol R hR ωs us hzsE.1 hzsU
      have hδ_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      -- Pointwise Fatou on `P'`: `violationProb ≤ liminf_n P' {z | 0 < g_n z (sol_n zs)}`.
      have hfatou_inner : violationProb P f (θStar ωs) ≤
          liminf (fun n : ℕ => P' {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}) atTop := by
        have hlift_P : violationProb P f (θStar ωs) =
            ∫⁻ z : Ω × ℝ, {z : Ω × ℝ | 0 < f z.1 (θStar ωs) ∧ z.2 ∈ Set.Icc (0 : ℝ) 1}.indicator
              (fun _ => (1 : ℝ≥0∞)) z ∂P' := by
          have hm1 : MeasurableSet {ω : Ω | 0 < f ω (θStar ωs)} :=
            measurableSet_lt measurable_const (hf_meas (θStar ωs) (hUnique ωs).1.1.1)
          have hprod_set : {z : Ω × ℝ | 0 < f z.1 (θStar ωs) ∧ z.2 ∈ Set.Icc (0 : ℝ) 1} =
              {ω : Ω | 0 < f ω (θStar ωs)} ×ˢ Set.Icc (0 : ℝ) 1 := rfl
          rw [lintegral_indicator (hprod_set ▸ hm1.prod measurableSet_Icc), lintegral_one,
            Measure.restrict_apply_univ, hprod_set, Measure.prod_prod,
            show vol01 (Set.Icc (0 : ℝ) 1) = 1 by
              simp [vol01, Real.volume_Icc], mul_one]
          rfl
        have hRHS_eq : ∀ n : ℕ,
            P' {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)} =
              ∫⁻ z : Ω × ℝ, {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}.indicator
                (fun _ => (1 : ℝ≥0∞)) z ∂P' := fun n => by
          have hm : MeasurableSet {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)} :=
            measurableSet_lt measurable_const ((Sseq n).measurable_g _ ((Sseq n).solOn_mem_C _ _))
          rw [lintegral_indicator hm, lintegral_one, Measure.restrict_apply_univ]
        simp_rw [hRHS_eq]
        rw [hlift_P]
        have hpt : ∀ z : Ω × ℝ,
            {z : Ω × ℝ | 0 < f z.1 (θStar ωs) ∧ z.2 ∈ Set.Icc (0 : ℝ) 1}.indicator
                (fun _ => (1 : ℝ≥0∞)) z ≤
              liminf (fun n : ℕ =>
                {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}.indicator
                  (fun _ => (1 : ℝ≥0∞)) z) atTop := by
          intro z
          by_cases hz : 0 < f z.1 (θStar ωs) ∧ z.2 ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hz]
            have hf_lim : Tendsto (fun n => f z.1 (headVec ((Sseq n).sol zs))) atTop
                (nhds (f z.1 (θStar ωs))) :=
              (hf_cont z.1 (θStar ωs) (hUnique ωs).1.1.1).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hzs_eq ▸ hhead)
                  (Eventually.of_forall fun n => ((Sseq n).solOn_mem_C _ _).1))
            have hg_lim : Tendsto (fun n => (Sseq n).g z ((Sseq n).sol zs)) atTop
                (nhds (f z.1 (θStar ωs))) := by
              have hsub : Tendsto
                  (fun n => f z.1 (headVec ((Sseq n).sol zs)) -
                    slackVal ((Sseq n).sol zs) - (1 / ((n : ℝ) + 1)) * z.2)
                  atTop (nhds (f z.1 (θStar ωs) - 0 - 0 * z.2)) :=
                (hf_lim.sub (hzs_eq ▸ hslack)).sub (hδ_lim.mul_const z.2)
              simpa [PerturbedSetup.g_eq, Sseq, mkSetup] using hsub
            have hev : ∀ᶠ n in atTop,
                (1 : ℝ≥0∞) ≤ {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}.indicator
                  (fun _ => (1 : ℝ≥0∞)) z := by
              filter_upwards [hg_lim.eventually (isOpen_Ioi.mem_nhds hz.1)] with n hn
              rw [Set.indicator_of_mem hn]
            exact le_liminf_of_le (by isBoundedDefault) hev
          · rw [Set.indicator_of_notMem hz]; exact zero_le
        calc
          ∫⁻ z : Ω × ℝ, {z : Ω × ℝ | 0 < f z.1 (θStar ωs) ∧ z.2 ∈ Set.Icc (0 : ℝ) 1}.indicator
              (fun _ => (1 : ℝ≥0∞)) z ∂P'
            ≤ ∫⁻ z : Ω × ℝ, liminf (fun n : ℕ =>
                {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}.indicator
                  (fun _ => (1 : ℝ≥0∞)) z) atTop ∂P' := lintegral_mono hpt
          _ ≤ liminf (fun n : ℕ => ∫⁻ z : Ω × ℝ,
                {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}.indicator
                  (fun _ => (1 : ℝ≥0∞)) z ∂P') atTop :=
              lintegral_liminf_le fun n => measurable_const.indicator
                (measurableSet_lt measurable_const
                  ((Sseq n).measurable_g _ ((Sseq n).solOn_mem_C _ _)))
      have hlt_liminf : ENNReal.ofReal ε' <
          liminf (fun n : ℕ => P' {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)}) atTop :=
        lt_of_lt_of_le hzsE.2 hfatou_inner
      have hev_enn : ∀ᶠ n in atTop,
          ENNReal.ofReal ε' < P' {z : Ω × ℝ | 0 < (Sseq n).g z ((Sseq n).sol zs)} :=
        eventually_lt_of_lt_liminf hlt_liminf
      filter_upwards [hev_enn] with n hn
      rw [PerturbedSetup.violProb_eq]
      by_contra hle
      push Not at hle
      have := (Sseq n).isProbabilityMeasure_P'
      have h1 := ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      exact not_lt_of_ge h1 hn
    -- Outer Fatou on `μ'l`:
    have houter :
        μ'l {zs : Fin l → Ω × ℝ | (fun i => (zs i).1) ∈ E ∧
            ∀ i : Fin l, (zs i).2 ∈ Set.Icc (0 : ℝ) 1} ≤
          liminf (fun n : ℕ =>
            μ'l {zs : Fin l → Ω × ℝ | ε' < (Sseq n).violProb ((Sseq n).sol zs)}) atTop := by
      let Aset : Set (Fin l → Ω × ℝ) :=
        {zs | (fun i => (zs i).1) ∈ E ∧ ∀ i : Fin l, (zs i).2 ∈ Set.Icc (0 : ℝ) 1}
      have hAset_eq : Aset =
          ((fun zs : Fin l → Ω × ℝ => fun i => (zs i).1) ⁻¹' E) ∩
            ⋂ i : Fin l, (fun zs : Fin l → Ω × ℝ => (zs i).2) ⁻¹' Set.Icc (0 : ℝ) 1 := by
        ext zs; simp [Aset]
      have hAset_meas : MeasurableSet Aset := by
        rw [hAset_eq]
        have hf1 : Measurable (fun zs : Fin l → Ω × ℝ => fun i => (zs i).1) :=
          measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
        exact (hf1 hE_meas).inter
          (MeasurableSet.iInter fun i =>
            (measurable_snd.comp (measurable_pi_apply i)) measurableSet_Icc)
      have hpt : ∀ zs : Fin l → Ω × ℝ,
          Aset.indicator (fun _ => (1 : ℝ≥0∞)) zs ≤
            liminf (fun n : ℕ =>
              {zs : Fin l → Ω × ℝ | ε' < (Sseq n).violProb ((Sseq n).sol zs)}.indicator
                (fun _ => (1 : ℝ≥0∞)) zs) atTop := fun zs => by
        by_cases hzs : zs ∈ Aset
        · rw [Set.indicator_of_mem hzs]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hev_viol zs hzs.1 hzs.2] with n hn
          rw [Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hzs]; exact zero_le
      have hLHS_eq : μ'l Aset = ∫⁻ zs, Aset.indicator (fun _ => (1 : ℝ≥0∞)) zs ∂μ'l := by
        rw [lintegral_indicator hAset_meas, lintegral_one, Measure.restrict_apply_univ]
      have hRHS_eq : ∀ n : ℕ,
          μ'l {zs : Fin l → Ω × ℝ | ε' < (Sseq n).violProb ((Sseq n).sol zs)} =
            ∫⁻ zs, {zs : Fin l → Ω × ℝ | ε' < (Sseq n).violProb ((Sseq n).sol zs)}.indicator
              (fun _ => (1 : ℝ≥0∞)) zs ∂μ'l := fun n => by
        rw [lintegral_indicator
            (measurableSet_lt measurable_const (Sseq n).measurable_violProb_comp_sol),
          lintegral_one, Measure.restrict_apply_univ]
      rw [hLHS_eq]
      simp_rw [hRHS_eq]
      exact le_trans (lintegral_mono hpt) (lintegral_liminf_le fun n =>
        measurable_const.indicator
          (measurableSet_lt measurable_const (Sseq n).measurable_violProb_comp_sol))
    refine le_trans houter ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
    exact (Sseq n).perturbed_tail_bound hl_ge hε'0.le hε'1
  -- Step 4: Take `R = ‖θ₀‖ + k → ∞` to drop the ball restriction.
  have hbound_eps' : ∀ {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1),
      (Measure.pi fun _ : Fin l => P)
          {ωs : Fin l → Ω | ENNReal.ofReal ε' < violationProb P f (θStar ωs)} ≤
        ENNReal.ofReal
          (∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * ε' ^ i * (1 - ε') ^ (l - i)) := by
    intro ε' hε'0 hε'1
    let B (k : ℕ) : Set (Fin l → Ω) :=
      {ωs | ‖θStar ωs‖ ≤ ‖θ₀‖ + (k : ℝ) ∧ ENNReal.ofReal ε' < violationProb P f (θStar ωs)}
    have hmono : Monotone B := fun k₁ k₂ hle ωs h =>
      ⟨le_trans h.1 (by gcongr), h.2⟩
    have hunion : {ωs : Fin l → Ω | ENNReal.ofReal ε' < violationProb P f (θStar ωs)} =
        ⋃ k : ℕ, B k := by
      ext ωs
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := exists_nat_ge (‖θStar ωs‖ - ‖θ₀‖)
        exact ⟨k, by linarith, h⟩
      · rintro ⟨_, _, h⟩
        exact h
    rw [hunion, hmono.measure_iUnion]
    exact iSup_le fun k => hbound_R_eps' (‖θ₀‖ + (k : ℝ)) (by simp) hε'0 hε'1
  -- Step 5: Take `ε'_k = ε * (1 - 1 / (k + 2)) ↑ ε` and apply the Chernoff sample bound.
  have hbound_ge :
      (Measure.pi fun _ : Fin l => P)
          {ωs : Fin l → Ω | ENNReal.ofReal ε ≤ violationProb P f (θStar ωs)} ≤
        ENNReal.ofReal η := by
    let epsSeq (k : ℕ) : ℝ := ε * (1 - 1 / ((k : ℝ) + 2))
    have heps_pos : ∀ k : ℕ, 0 < epsSeq k := fun k => by
      have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact mul_pos hε0 (sub_pos.mpr h1)
    have heps_lt : ∀ k : ℕ, epsSeq k < ε := fun k => by
      have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      unfold epsSeq; nlinarith
    have heps_le1 : ∀ k : ℕ, epsSeq k ≤ 1 := fun k => le_trans (le_of_lt (heps_lt k)) hε1
    have heps_lim : Tendsto epsSeq atTop (nhds ε) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [epsSeq] using
        (tendsto_const_nhds (x := ε)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have hsub : ∀ k : ℕ,
        {ωs : Fin l → Ω | ENNReal.ofReal ε ≤ violationProb P f (θStar ωs)} ⊆
          {ωs : Fin l → Ω | ENNReal.ofReal (epsSeq k) < violationProb P f (θStar ωs)} :=
      fun k ωs hωs =>
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr (heps_lt k)) hωs
    let polyTail (t : ℝ) : ℝ :=
      ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * t ^ i * (1 - t) ^ (l - i)
    have hpoly_cont : Continuous polyTail := by unfold polyTail; fun_prop
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal (polyTail (epsSeq k))) atTop
        (nhds (ENNReal.ofReal (polyTail ε))) :=
      (ENNReal.continuous_ofReal.comp hpoly_cont).continuousAt.tendsto.comp heps_lim
    have hle_poly :
        (Measure.pi fun _ : Fin l => P)
            {ωs : Fin l → Ω | ENNReal.ofReal ε ≤ violationProb P f (θStar ωs)} ≤
          ENNReal.ofReal (polyTail ε) :=
      ge_of_tendsto hlim_rhs (Eventually.of_forall fun k =>
        le_trans (measure_mono (hsub k)) (hbound_eps' (heps_pos k) (heps_le1 k)))
    exact le_trans hle_poly
      (ENNReal.ofReal_le_ofReal (binomial_tail_le_eta_of_sample_bound hε0 hε1 hη0 hl))
  -- Step 6: Complement to obtain `ENNReal.ofReal (1 - η) ≤ P^l {ωs | V(θStar ωs) < ε}`.
  have hmeas_lt : MeasurableSet
      {ωs : Fin l → Ω | violationProb P f (θStar ωs) < ENNReal.ofReal ε} :=
    measurableSet_lt hmeas_viol measurable_const
  have hcompl_eq :
      {ωs : Fin l → Ω | violationProb P f (θStar ωs) < ENNReal.ofReal ε}ᶜ =
        {ωs : Fin l → Ω | ENNReal.ofReal ε ≤ violationProb P f (θStar ωs)} := by
    ext ωs; simp [not_lt]
  have hadd := measure_add_measure_compl (μ := Measure.pi fun _ : Fin l => P) hmeas_lt
  rw [measure_univ, hcompl_eq] at hadd
  have hsub_eq : ENNReal.ofReal (1 - η) = 1 - ENNReal.ofReal η := by
    rw [ENNReal.ofReal_sub 1 hη0.le, ENNReal.ofReal_one]
  rw [hsub_eq]
  exact tsub_le_iff_right.mpr (hadd ▸ add_le_add le_rfl hbound_ge)

end Papers.arxiv_2304_08330
