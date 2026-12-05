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
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2304_08330.ScenarioDefs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2304_08330.ScenarioMoments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Perturbed Slack Scenario Program and Non-Degenerate Tail Bound

This internal proof module constructs the strictly convex, coercive slack perturbation
`(θ, s) ∈ (Θ ∩ B̄(0, R)) × [0, ∞)` with independent uniform constraint shifts `-δ u_i` used in the
proof of Theorem 1 (`Papers.arxiv_2304_08330.scenario_pac_sample_bound`, `main.tex:485-492`).

It establishes Borel measurability via countable dense subsets and Slater's condition,
almost-sure non-degeneracy, the exact support-set partition moment identity, and the perturbed
Campi–Garatti binomial tail bound `PerturbedSetup.perturbed_tail_bound`.

## Main definitions

* `Papers.arxiv_2304_08330.PerturbedSetup`: bundled parameters for the perturbed slack program.
* `Papers.arxiv_2304_08330.PerturbedSetup.sol`: unique perturbed minimizer.

## Main results

* `Papers.arxiv_2304_08330.PerturbedSetup.measurable_solOn`: Borel measurability of `solOn`.
* `Papers.arxiv_2304_08330.PerturbedSetup.perturbed_tail_bound`: perturbed Campi–Garatti
  binomial tail bound for all `N ≥ m + 1`.
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory Topology

namespace Papers.arxiv_2304_08330

/-- Projection onto the first `m` coordinates of `x : Fin (m + 1) → ℝ`. -/
@[expose] def headVec {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun j => x j.castSucc

/-- Projection onto the slack coordinate `x (Fin.last m)` of `x : Fin (m + 1) → ℝ`. -/
@[expose] def slackVal {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ :=
  x (Fin.last m)

/-- Pack `(θ, s) ∈ ℝ^m × ℝ` into `Fin (m + 1) → ℝ`. -/
@[expose] def joinVec {m : ℕ} (θ : Fin m → ℝ) (s : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc θ s

@[simp]
theorem joinVec_castSucc {m : ℕ} (θ : Fin m → ℝ) (s : ℝ) (j : Fin m) :
    joinVec θ s j.castSucc = θ j := by
  simp [joinVec]

@[simp]
theorem joinVec_last {m : ℕ} (θ : Fin m → ℝ) (s : ℝ) :
    joinVec θ s (Fin.last m) = s := by
  simp [joinVec]

/-- First `m` coordinates of `joinVec θ s` equal `θ`. -/
theorem headVec_joinVec {m : ℕ} (θ : Fin m → ℝ) (s : ℝ) :
    headVec (joinVec θ s) = θ := by
  ext j; simp [headVec, joinVec]

/-- Slack coordinate of `joinVec θ s` equals `s`. -/
theorem slackVal_joinVec {m : ℕ} (θ : Fin m → ℝ) (s : ℝ) :
    slackVal (joinVec θ s) = s := by
  simp [slackVal, joinVec]

private theorem joinVec_headVec_slackVal {m : ℕ} (x : Fin (m + 1) → ℝ) :
    joinVec (headVec x) (slackVal x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [joinVec, slackVal]
  · simp [joinVec, headVec]

private theorem headVec_smul_add {m : ℕ} (a b : ℝ) (x y : Fin (m + 1) → ℝ) :
    headVec (a • x + b • y) = a • headVec x + b • headVec y := by
  ext j; simp [headVec]

private theorem slackVal_smul_add {m : ℕ} (a b : ℝ) (x y : Fin (m + 1) → ℝ) :
    slackVal (a • x + b • y) = a * slackVal x + b * slackVal y := by
  simp [slackVal]

/-- Continuity of `headVec`. -/
theorem continuous_headVec {m : ℕ} : Continuous (@headVec m) := by
  refine continuous_pi fun j => continuous_apply j.castSucc

/-- Continuity of `slackVal`. -/
theorem continuous_slackVal {m : ℕ} : Continuous (@slackVal m) :=
  continuous_apply (Fin.last m)

/-- Internal setup bundling the fixed parameters of the strictly convex slack perturbation. -/
structure PerturbedSetup (m : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Base probability measure on `Ω`. -/
  P : Measure Ω
  /-- Probability measure proof for `P`. -/
  hP : IsProbabilityMeasure P
  /-- Feasible decision domain `Θ ⊆ ℝ^m`. -/
  Θ : Set (Fin m → ℝ)
  /-- Convexity of `Θ`. -/
  hΘ_conv : Convex ℝ Θ
  /-- Closedness of `Θ`. -/
  hΘ_closed : IsClosed Θ
  /-- Linear objective vector `a ∈ ℝ^m`. -/
  a : Fin m → ℝ
  /-- Parameterized convex constraint family `f_ω`. -/
  f : Ω → (Fin m → ℝ) → ℝ
  /-- Convexity of `f_ω` on `Θ`. -/
  hf_conv : ∀ ω, ConvexOn ℝ Θ (f ω)
  /-- Continuity of `f_ω` on `Θ`. -/
  hf_cont : ∀ ω, ContinuousOn (f ω) Θ
  /-- Measurability of `ω ↦ f_ω(θ)` for `θ ∈ Θ`. -/
  hf_meas : ∀ θ ∈ Θ, Measurable (fun ω => f ω θ)
  /-- Base reference point `θ₀ ∈ Θ`. -/
  θ₀ : Fin m → ℝ
  /-- Membership `θ₀ ∈ Θ`. -/
  hθ₀ : θ₀ ∈ Θ
  /-- Norm cutoff radius `R ≥ ‖θ₀‖`. -/
  R : ℝ
  /-- Reference norm bound `‖θ₀‖ ≤ R`. -/
  hR : ‖θ₀‖ ≤ R
  /-- Positive perturbation parameter `δ > 0`. -/
  δ : ℝ
  /-- Positivity of `δ`. -/
  hδ : 0 < δ

namespace PerturbedSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : PerturbedSetup m Ω)

/-- Feasible ambient domain `C = {(θ, s) | θ ∈ Θ, ‖θ‖ ≤ R, 0 ≤ s} ⊆ ℝ^{m+1}`. -/
@[expose] def C : Set (Fin (m + 1) → ℝ) :=
  {x | headVec x ∈ S.Θ ∧ ‖headVec x‖ ≤ S.R ∧ 0 ≤ slackVal x}

private theorem x₀_mem_C : joinVec S.θ₀ 0 ∈ S.C := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [headVec_joinVec] using S.hθ₀
  · simpa [headVec_joinVec] using S.hR
  · simp [slackVal_joinVec]

private theorem convex_C : Convex ℝ S.C := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [headVec_smul_add]
    exact S.hΘ_conv hx.1 hy.1 ha hb hab
  · rw [headVec_smul_add]
    calc
      ‖a • headVec x + b • headVec y‖
        ≤ ‖a • headVec x‖ + ‖b • headVec y‖ := norm_add_le _ _
      _ = a * ‖headVec x‖ + b * ‖headVec y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * S.R + b * S.R := by
          gcongr
          · exact hx.2.1
          · exact hy.2.1
      _ = S.R := by rw [← add_mul, hab, one_mul]
  · rw [slackVal_smul_add]
    exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)

private theorem isClosed_C : IsClosed S.C := by
  have h1 : IsClosed {x : Fin (m + 1) → ℝ | headVec x ∈ S.Θ} :=
    S.hΘ_closed.preimage continuous_headVec
  have h2 : IsClosed {x : Fin (m + 1) → ℝ | ‖headVec x‖ ≤ S.R} :=
    isClosed_le continuous_headVec.norm continuous_const
  have h3 : IsClosed {x : Fin (m + 1) → ℝ | 0 ≤ slackVal x} :=
    isClosed_le continuous_const continuous_slackVal
  exact h1.inter (h2.inter h3)

/-- Strictly convex coercive objective
`φ(θ, s) = (1 / δ) s + aᵀ θ + δ ∑_i x_i²`. -/
@[expose] noncomputable def phi (x : Fin (m + 1) → ℝ) : ℝ :=
  (1 / S.δ) * slackVal x + linObj S.a (headVec x) + S.δ * ∑ i : Fin (m + 1), (x i) ^ 2

/-- Evaluation formula for the perturbed objective `S.phi x`. -/
theorem phi_eq (x : Fin (m + 1) → ℝ) :
    S.phi x =
      (1 / S.δ) * slackVal x + linObj S.a (headVec x) + S.δ * ∑ i : Fin (m + 1), (x i) ^ 2 := rfl

private theorem continuous_phi : Continuous S.phi := by
  unfold phi slackVal headVec
  fun_prop

private theorem strictConvexOn_phi : StrictConvexOn ℝ Set.univ S.phi := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hlin : (1 / S.δ) * slackVal (a • x + b • y) + linObj S.a (headVec (a • x + b • y)) =
      a * ((1 / S.δ) * slackVal x + linObj S.a (headVec x)) +
        b * ((1 / S.δ) * slackVal y + linObj S.a (headVec y)) := by
    rw [slackVal_smul_add, headVec_smul_add, linObj_smul_add]
    ring
  have hne : ∃ i : Fin (m + 1), x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hsq_le : ∀ i : Fin (m + 1),
      (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := fun i => by
    have hdiff : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
        a * b * (x i - y i) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
    linarith
  have hsq_lt : (a * x i₀ + b * y i₀) ^ 2 < a * (x i₀) ^ 2 + b * (y i₀) ^ 2 := by
    have hdiff : a * (x i₀) ^ 2 + b * (y i₀) ^ 2 - (a * x i₀ + b * y i₀) ^ 2 =
        a * b * (x i₀ - y i₀) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hsub_ne : x i₀ - y i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have : 0 < a * b * (x i₀ - y i₀) ^ 2 := by positivity
    linarith
  have hsum_lt : ∑ i : Fin (m + 1), (a * x i + b * y i) ^ 2 <
      ∑ i : Fin (m + 1), (a * (x i) ^ 2 + b * (y i) ^ 2) :=
    Finset.sum_lt_sum (fun i _ => hsq_le i) ⟨i₀, Finset.mem_univ i₀, hsq_lt⟩
  have hsum_rhs : ∑ i : Fin (m + 1), (a * (x i) ^ 2 + b * (y i) ^ 2) =
      a * (∑ i : Fin (m + 1), (x i) ^ 2) + b * (∑ i : Fin (m + 1), (y i) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [phi, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hδlt := mul_lt_mul_of_pos_left (hsum_rhs ▸ hsum_lt) S.hδ
  linarith

private theorem convexOn_phi : ConvexOn ℝ S.C S.phi :=
  S.strictConvexOn_phi.convexOn.subset (Set.subset_univ _) S.convex_C

/-- Perturbed constraint function `g (ω, u) (θ, s) = f_ω(θ) - s - δ u`. -/
@[expose] def g (z : Ω × ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  S.f z.1 (headVec x) - slackVal x - S.δ * z.2

/-- Evaluation formula for the perturbed constraint `S.g z x`. -/
theorem g_eq (z : Ω × ℝ) (x : Fin (m + 1) → ℝ) :
    S.g z x = S.f z.1 (headVec x) - slackVal x - S.δ * z.2 := rfl

private theorem convexOn_g (z : Ω × ℝ) : ConvexOn ℝ S.C (S.g z) := by
  refine ⟨S.convex_C, fun x hx y hy a b ha hb hab => ?_⟩
  have hf := (S.hf_conv z.1).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hf
  simp only [g, headVec_smul_add, slackVal_smul_add, smul_eq_mul]
  have hδz : a * (S.δ * z.2) + b * (S.δ * z.2) = S.δ * z.2 := by
    rw [← add_mul, hab, one_mul]
  linarith

private theorem continuousOn_g (z : Ω × ℝ) : ContinuousOn (S.g z) S.C := by
  unfold g
  have h1 : ContinuousOn (fun x => S.f z.1 (headVec x)) S.C :=
    (S.hf_cont z.1).comp continuous_headVec.continuousOn fun x hx => hx.1
  exact (h1.sub continuous_slackVal.continuousOn).sub continuousOn_const

/-- Measurability of `z ↦ g z x` for `x ∈ C`. -/
theorem measurable_g (x : Fin (m + 1) → ℝ) (hx : x ∈ S.C) :
    Measurable (fun z : Ω × ℝ => S.g z x) := by
  unfold g
  exact (((S.hf_meas (headVec x) hx.1).comp measurable_fst).sub measurable_const).sub
    (measurable_const.mul measurable_snd)

/-- Augmented probability measure `P' = P ⊗ Uniform([0, 1])` on `Ω × ℝ`. -/
@[expose] noncomputable def P' : Measure (Ω × ℝ) :=
  S.P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- `volume.restrict [0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_vol01 :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- The augmented measure `P'` is a probability measure. -/
theorem isProbabilityMeasure_P' : IsProbabilityMeasure S.P' := by
  have := S.hP
  have := isProbabilityMeasure_vol01
  unfold P'
  infer_instance

/-- Feasible set `F(zs, I) = {x ∈ C | ∀ i ∈ I, g (zs i) x ≤ 0}`. -/
@[expose] def feasSet {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    Set (Fin (m + 1) → ℝ) :=
  {x ∈ S.C | ∀ i ∈ I, S.g (zs i) x ≤ 0}

private theorem convex_feasSet {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    Convex ℝ (S.feasSet zs I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨S.convex_C hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  have h := (S.convexOn_g (zs i)).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith [hx.2 i hi, hy.2 i hi]

private theorem isClosed_feasSet {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    IsClosed (S.feasSet zs I) := by
  have heq : S.feasSet zs I = S.C ∩ ⋂ i ∈ I, (S.C ∩ {x | S.g (zs i) x ≤ 0}) := by
    ext x
    simp only [feasSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨hxC, h⟩ => ⟨hxC, fun i hi => ⟨hxC, h i hi⟩⟩,
      fun ⟨hxC, h⟩ => ⟨hxC, fun i hi => (h i hi).2⟩⟩
  rw [heq]
  refine S.isClosed_C.inter (isClosed_biInter fun i _ => ?_)
  exact (S.continuousOn_g (zs i)).preimage_isClosed_of_isClosed S.isClosed_C
    (isClosed_Iic (a := (0 : ℝ)))

/-- Explicit strict Slater point in `S.C` satisfying `g (zs i) y < 0` for all `i ∈ I`. -/
private def slaterPoint {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    Fin (m + 1) → ℝ :=
  joinVec S.θ₀ (1 + ∑ i ∈ I, |S.f (zs i).1 S.θ₀ - S.δ * (zs i).2|)

private theorem slaterPoint_mem_C {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    S.slaterPoint zs I ∈ S.C := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [slaterPoint, headVec_joinVec] using S.hθ₀
  · simpa [slaterPoint, headVec_joinVec] using S.hR
  · simp only [slaterPoint, slackVal_joinVec]
    have hsum : 0 ≤ ∑ i ∈ I, |S.f (zs i).1 S.θ₀ - S.δ * (zs i).2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

private theorem slaterPoint_strict_feas {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    ∀ i ∈ I, S.g (zs i) (S.slaterPoint zs I) < 0 := by
  intro i hi
  simp only [g, slaterPoint, headVec_joinVec, slackVal_joinVec]
  have hle : |S.f (zs i).1 S.θ₀ - S.δ * (zs i).2| ≤
      ∑ j ∈ I, |S.f (zs j).1 S.θ₀ - S.δ * (zs j).2| :=
    Finset.single_le_sum (f := fun j => |S.f (zs j).1 S.θ₀ - S.δ * (zs j).2|)
      (fun _ _ => abs_nonneg _) hi
  have habs := le_abs_self (S.f (zs i).1 S.θ₀ - S.δ * (zs i).2)
  linarith

/-- Sublevel sets `{x ∈ C | φ x ≤ M}` are compact by coercivity. -/
private theorem isCompact_sublevel (M : ℝ) : IsCompact {x ∈ S.C | S.phi x ≤ M} := by
  let B : ℝ := max S.R (max 0 ((M + (∑ j : Fin m, |S.a j|) * S.R) / S.δ) + 1)
  have hsub : {x ∈ S.C | S.phi x ≤ M} ⊆ Metric.closedBall (0 : Fin (m + 1) → ℝ) B := by
    intro x ⟨hxC, hphiM⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hs0 : 0 ≤ slackVal x := hxC.2.2
        have hR0 : 0 ≤ S.R := le_trans (norm_nonneg _) S.hR
        have hlin_ge : -((∑ j : Fin m, |S.a j|) * S.R) ≤ linObj S.a (headVec x) := by
          have habs : |linObj S.a (headVec x)| ≤ (∑ j : Fin m, |S.a j|) * S.R := by
            calc
              |linObj S.a (headVec x)| = |∑ j : Fin m, S.a j * headVec x j| := rfl
              _ ≤ ∑ j : Fin m, |S.a j * headVec x j| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j : Fin m, |S.a j| * |headVec x j| := by simp [abs_mul]
              _ ≤ ∑ j : Fin m, |S.a j| * S.R := by
                  refine Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  exact le_trans (norm_le_pi_norm (headVec x) j) hxC.2.1
              _ = (∑ j : Fin m, |S.a j|) * S.R := (Finset.sum_mul _ _ _).symm
          linarith [(abs_le.mp habs).1]
        have hsq_ge : (slackVal x) ^ 2 ≤ ∑ k : Fin (m + 1), (x k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ (Fin.last m))
        have h1 : 0 ≤ (1 / S.δ) * slackVal x :=
          mul_nonneg (one_div_nonneg.mpr S.hδ.le) hs0
        have h2 : S.δ * (slackVal x) ^ 2 ≤ M + (∑ j : Fin m, |S.a j|) * S.R := by
          have hphi_eq : S.phi x =
              (1 / S.δ) * slackVal x + linObj S.a (headVec x) +
                S.δ * ∑ k : Fin (m + 1), (x k) ^ 2 := rfl
          have h3 : S.δ * (slackVal x) ^ 2 ≤ S.δ * ∑ k : Fin (m + 1), (x k) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge S.hδ.le
          linarith
        have hsq_le : (slackVal x) ^ 2 ≤ (M + (∑ j : Fin m, |S.a j|) * S.R) / S.δ :=
          (le_div_iff₀ S.hδ).mpr (by linarith)
        have hs_le : slackVal x ≤ max 0 ((M + (∑ j : Fin m, |S.a j|) * S.R) / S.δ) + 1 := by
          nlinarith [le_max_left (0 : ℝ) ((M + (∑ j : Fin m, |S.a j|) * S.R) / S.δ),
            le_max_right (0 : ℝ) ((M + (∑ j : Fin m, |S.a j|) * S.R) / S.δ)]
        change ‖slackVal x‖ ≤ B
        rw [Real.norm_of_nonneg hs0]
        exact le_trans hs_le (le_max_right _ _)
      · calc
          ‖x j.castSucc‖ = ‖headVec x j‖ := rfl
          _ ≤ ‖headVec x‖ := norm_le_pi_norm (headVec x) j
          _ ≤ S.R := hxC.2.1
          _ ≤ B := le_max_left _ _
    · exact le_trans (le_trans (norm_nonneg _) S.hR) (le_max_left _ _)
  have hclosed : IsClosed {x ∈ S.C | S.phi x ≤ M} :=
    S.isClosed_C.inter (isClosed_le S.continuous_phi continuous_const)
  exact (isCompact_closedBall (0 : Fin (m + 1) → ℝ) B).of_isClosed_subset hclosed hsub

/-- Existence and uniqueness of the perturbed minimizer on `feasSet zs I`. -/
private theorem existsUnique_minOn_feasSet {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    ∃! xStar : Fin (m + 1) → ℝ,
      xStar ∈ S.feasSet zs I ∧ ∀ x ∈ S.feasSet zs I, S.phi xStar ≤ S.phi x := by
  let y₀ := S.slaterPoint zs I
  have hy₀ : y₀ ∈ S.feasSet zs I :=
    ⟨S.slaterPoint_mem_C zs I, fun i hi => le_of_lt (S.slaterPoint_strict_feas zs I i hi)⟩
  let K := S.feasSet zs I ∩ {x ∈ S.C | S.phi x ≤ S.phi y₀}
  have hK_compact : IsCompact K :=
    (S.isCompact_sublevel (S.phi y₀)).of_isClosed_subset
      ((S.isClosed_feasSet zs I).inter (S.isClosed_C.inter
        (isClosed_le S.continuous_phi continuous_const)))
      Set.inter_subset_right
  have hK_nonempty : K.Nonempty := ⟨y₀, hy₀, hy₀.1, le_rfl⟩
  obtain ⟨xStar, hxK, hxMin⟩ := hK_compact.exists_isMinOn hK_nonempty S.continuous_phi.continuousOn
  refine ⟨xStar, ⟨hxK.1, fun x hx => ?_⟩, ?_⟩
  · by_cases hle : S.phi x ≤ S.phi y₀
    · exact hxMin ⟨hx, hx.1, hle⟩
    · exact le_trans hxK.2.2 (le_of_not_ge hle)
  · rintro x' ⟨hx'feas, hx'opt⟩
    by_contra hne
    have hmid_mem : (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • xStar ∈ S.feasSet zs I :=
      S.convex_feasSet zs I hx'feas hxK.1 (by norm_num) (by norm_num) (by norm_num)
    have hmid_lt := S.strictConvexOn_phi.2 (Set.mem_univ x') (Set.mem_univ xStar) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid_lt
    have heq : S.phi x' = S.phi xStar :=
      le_antisymm (hx'opt xStar hxK.1) (by
        by_cases hle : S.phi x' ≤ S.phi y₀
        · exact hxMin ⟨hx'feas, hx'feas.1, hle⟩
        · exact le_trans hxK.2.2 (le_of_not_ge hle))
    have hopt_mid : S.phi xStar ≤ S.phi ((1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • xStar) := by
      have hle : S.phi ((1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • xStar) ≤ S.phi y₀ := by
        linarith [hxK.2.2]
      exact hxMin ⟨hmid_mem, hmid_mem.1, hle⟩
    linarith

/-- Unique minimizer of `S.phi` over `S.feasSet zs I`. -/
noncomputable def solOn {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    Fin (m + 1) → ℝ :=
  (S.existsUnique_minOn_feasSet zs I).choose

/-- Unique minimizer of `S.phi` over all `N` constraints `zs`. -/
@[expose] noncomputable def sol {N : ℕ} (zs : Fin N → Ω × ℝ) : Fin (m + 1) → ℝ :=
  S.solOn zs Finset.univ

/-- `S.sol zs` equals `S.solOn zs Finset.univ`. -/
theorem sol_eq_solOn_univ {N : ℕ} (zs : Fin N → Ω × ℝ) :
    S.sol zs = S.solOn zs Finset.univ := rfl

private theorem solOn_mem_feasSet {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    S.solOn zs I ∈ S.feasSet zs I :=
  (S.existsUnique_minOn_feasSet zs I).choose_spec.1.1

/-- The subproblem minimizer lies in `C`. -/
theorem solOn_mem_C {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    S.solOn zs I ∈ S.C :=
  (S.solOn_mem_feasSet zs I).1

/-- The subproblem minimizer satisfies all selected constraints. -/
theorem solOn_feas {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    ∀ i ∈ I, S.g (zs i) (S.solOn zs I) ≤ 0 :=
  (S.solOn_mem_feasSet zs I).2

/-- The subproblem minimizer minimizes `phi` over `feasSet`. -/
theorem solOn_opt {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    ∀ x ∈ S.feasSet zs I, S.phi (S.solOn zs I) ≤ S.phi x :=
  (S.existsUnique_minOn_feasSet zs I).choose_spec.1.2

private theorem solOn_unique {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ S.feasSet zs I)
    (hopt : ∀ y ∈ S.feasSet zs I, S.phi x ≤ S.phi y) :
    x = S.solOn zs I :=
  (S.existsUnique_minOn_feasSet zs I).choose_spec.2 x ⟨hx, hopt⟩

private theorem solOn_mono_phi {N : ℕ} (zs : Fin N → Ω × ℝ) {I J : Finset (Fin N)} (hIJ : I ⊆ J) :
    S.phi (S.solOn zs I) ≤ S.phi (S.solOn zs J) :=
  S.solOn_opt zs I (S.solOn zs J) ⟨S.solOn_mem_C zs J, fun i hi => S.solOn_feas zs J i (hIJ hi)⟩

private theorem solOn_strict_lt_of_ne {N : ℕ} (zs : Fin N → Ω × ℝ) {I J : Finset (Fin N)}
    (hIJ : I ⊆ J) (hne : S.solOn zs I ≠ S.solOn zs J) :
    S.phi (S.solOn zs I) < S.phi (S.solOn zs J) := by
  have hle := S.solOn_mono_phi zs hIJ
  refine lt_of_le_of_ne hle fun heq => hne ?_
  symm
  refine S.solOn_unique zs I
    ⟨S.solOn_mem_C zs J, fun i hi => S.solOn_feas zs J i (hIJ hi)⟩
    fun y hy => ?_
  rw [← heq]
  exact S.solOn_opt zs I y hy

private theorem solOn_eq_of_subset_feas {N : ℕ} (zs : Fin N → Ω × ℝ) {I J : Finset (Fin N)}
    (hIJ : I ⊆ J) (hfeas : ∀ j ∈ J, S.g (zs j) (S.solOn zs I) ≤ 0) :
    S.solOn zs J = S.solOn zs I := by
  symm
  refine S.solOn_unique zs J ⟨S.solOn_mem_C zs I, hfeas⟩ fun y hy => ?_
  exact S.solOn_opt zs I y ⟨hy.1, fun i hi => hy.2 i (hIJ hi)⟩

private theorem solOn_eq_sol_comp_emb {N k : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N))
    (e : Fin k ↪ Fin N) (he : Finset.univ.map e = I) :
    S.solOn zs I = S.sol (zs ∘ e) := by
  have hiff : ∀ x, x ∈ S.feasSet zs I ↔ x ∈ S.feasSet (zs ∘ e) Finset.univ := fun x => by
    simp only [feasSet, Set.mem_ofPred_eq, Finset.mem_univ, forall_const, Function.comp_apply]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h r
      exact h (e r) (he ▸ Finset.mem_map_of_mem e (Finset.mem_univ r))
    · intro h i hi
      rw [← he, Finset.mem_map] at hi
      obtain ⟨r, _, rfl⟩ := hi
      exact h r
  symm
  refine S.solOn_unique zs I ((hiff _).mpr (S.solOn_mem_feasSet (zs ∘ e) Finset.univ))
    fun y hy => S.solOn_opt (zs ∘ e) Finset.univ y ((hiff y).mp hy)

/-! #### Measurability of `S.solOn` via Countable Dense Subset and Slater's Condition -/

/-- Borel measurability of the subproblem minimizer `solOn`. -/
theorem measurable_solOn {N : ℕ} (I : Finset (Fin N)) :
    Measurable (fun zs : Fin N → Ω × ℝ => S.solOn zs I) := by
  -- Step 1: Pick a countable dense sequence `D : ℕ → S.C`.
  obtain ⟨t, ht_count, ht_sub, hC_sub⟩ := TopologicalSpace.exists_countable_dense_subset S.C
  have ht_ne : t.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 := hC_sub S.x₀_mem_C
    simp [hempty] at h0
  obtain ⟨D, hD_range⟩ := ht_count.exists_eq_range ht_ne
  have hD_mem : ∀ k : ℕ, D k ∈ S.C := fun k => ht_sub (hD_range ▸ Set.mem_range_self k)
  -- Step 2: Density of strict-Slater points in `feasSet zs I`.
  have hopen_iff : ∀ (zs : Fin N → Ω × ℝ) (U : Set (Fin (m + 1) → ℝ)) (hU : IsOpen U) (c : ℝ),
      (∃ x ∈ S.feasSet zs I ∩ U, S.phi x < c) ↔
        ∃ k : ℕ, D k ∈ U ∧ (∀ i ∈ I, S.g (zs i) (D k) < 0) ∧ S.phi (D k) < c := by
    intro zs U hU c
    constructor
    · rintro ⟨x, ⟨hxF, hxU⟩, hxphi⟩
      let y₀ := S.slaterPoint zs I
      have hy₀C : y₀ ∈ S.C := S.slaterPoint_mem_C zs I
      have hseg_cont : Continuous (fun r : ℝ => (1 - r) • x + r • y₀) := by fun_prop
      have hseg0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • y₀ = x := by simp
      have hU_ev : ∀ᶠ r in nhds (0 : ℝ), (1 - r) • x + r • y₀ ∈ U :=
        hseg_cont.continuousAt.eventually (hU.mem_nhds (by simpa [hseg0] using hxU))
      have hphi_ev : ∀ᶠ r in nhds (0 : ℝ), S.phi ((1 - r) • x + r • y₀) < c :=
        (S.continuous_phi.comp hseg_cont).continuousAt.eventually
          (isOpen_Iio.mem_nhds (by simpa [hseg0] using hxphi))
      have hcomb' : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (((1 - r) • x + r • y₀ ∈ U ∧ S.phi ((1 - r) • x + r • y₀) < c) ∧
            r ∈ Set.Ioo (0 : ℝ) 1) :=
        ((hU_ev.and hphi_ev).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
      obtain ⟨r, ⟨hrU, hrphi⟩, hr0, hr1⟩ := hcomb'.exists
      let xt := (1 - r) • x + r • y₀
      have hxtC : xt ∈ S.C := S.convex_C hxF.1 hy₀C (by linarith) hr0.le (by ring)
      have hxt_strict : ∀ i ∈ I, S.g (zs i) xt < 0 := fun i hi => by
        have hconv : S.g (zs i) xt ≤ (1 - r) * S.g (zs i) x + r * S.g (zs i) y₀ := by
          simpa [xt, smul_eq_mul] using
            (S.convexOn_g (zs i)).2 hxF.1 hy₀C (by linarith : 0 ≤ 1 - r) hr0.le (by ring)
        have h1 : (1 - r) * S.g (zs i) x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (hxF.2 i hi)
        have h2 : r * S.g (zs i) y₀ < 0 :=
          mul_neg_of_pos_of_neg hr0 (S.slaterPoint_strict_feas zs I i hi)
        linarith
      -- Relative openness around `xt`.
      have hrel : {w ∈ S.C | w ∈ U ∧ (∀ i ∈ I, S.g (zs i) w < 0) ∧ S.phi w < c} ∈
          nhdsWithin xt S.C := by
        have h1 : U ∈ nhdsWithin xt S.C := nhdsWithin_le_nhds (hU.mem_nhds hrU)
        have h2 : {w | S.phi w < c} ∈ nhdsWithin xt S.C :=
          nhdsWithin_le_nhds ((isOpen_Iio.preimage S.continuous_phi).mem_nhds hrphi)
        have h3 : (⋂ i ∈ I, {w | S.g (zs i) w < 0}) ∈ nhdsWithin xt S.C := by
          rw [Filter.biInter_finset_mem I]
          intro i hi
          exact (S.continuousOn_g (zs i) xt hxtC).eventually (isOpen_Iio.mem_nhds (hxt_strict i hi))
        filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with w hwC hwU hwphi hwg
        exact ⟨hwC, hwU, by simpa using hwg, hwphi⟩
      rw [mem_nhdsWithin] at hrel
      obtain ⟨V, hVopen, hxtV, hVC⟩ := hrel
      have hclos : xt ∈ closure (Set.range D) := hD_range ▸ hC_sub hxtC
      obtain ⟨w, hwV, ⟨k, rfl⟩⟩ := mem_closure_iff.mp hclos V hVopen hxtV
      have hmem := hVC ⟨hwV, hD_mem k⟩
      exact ⟨k, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
    · rintro ⟨k, hkU, hkg, hkphi⟩
      exact ⟨D k, ⟨⟨hD_mem k, fun i hi => le_of_lt (hkg i hi)⟩, hkU⟩, hkphi⟩
  -- Step 3: Measurability of `minVal zs := S.phi (S.solOn zs I)`.
  have hmeas_minVal : Measurable (fun zs : Fin N → Ω × ℝ => S.phi (S.solOn zs I)) := by
    refine measurable_of_Iio fun c => ?_
    have heq : (fun zs : Fin N → Ω × ℝ => S.phi (S.solOn zs I)) ⁻¹' Set.Iio c =
        ⋃ k : ℕ, (⋂ i ∈ I, {zs : Fin N → Ω × ℝ | S.g (zs i) (D k) < 0}) ∩
          {zs : Fin N → Ω × ℝ | S.phi (D k) < c} := by
      ext zs
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
      have hiff := hopen_iff zs Set.univ isOpen_univ c
      simp only [Set.mem_univ, true_and, Set.inter_univ] at hiff
      rw [← hiff]
      constructor
      · intro hlt
        exact ⟨S.solOn zs I, S.solOn_mem_feasSet zs I, hlt⟩
      · rintro ⟨x, hxF, hxlt⟩
        exact lt_of_le_of_lt (S.solOn_opt zs I x hxF) hxlt
    rw [heq]
    refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.biInter I.countable_toSet fun i _ => ?_
      exact measurableSet_lt ((S.measurable_g (D k) (hD_mem k)).comp (measurable_pi_apply i))
        measurable_const
    · exact measurableSet_lt measurable_const measurable_const
  -- Step 4: Measurability of preimage of any closed ball `Metric.closedBall x₀ r` (`0 ≤ r`).
  have hmeas_closedBall : ∀ (x₀ : Fin (m + 1) → ℝ) (r : ℝ), 0 ≤ r →
      MeasurableSet ((fun zs : Fin N → Ω × ℝ => S.solOn zs I) ⁻¹' Metric.closedBall x₀ r) := by
    intro x₀ r hr
    have heq : (fun zs : Fin N → Ω × ℝ => S.solOn zs I) ⁻¹' Metric.closedBall x₀ r =
        ⋂ n : ℕ, ⋃ k : ℕ,
          {zs : Fin N → Ω × ℝ | D k ∈ Metric.ball x₀ (r + 1 / ((n : ℝ) + 1))} ∩
          (⋂ i ∈ I, {zs : Fin N → Ω × ℝ | S.g (zs i) (D k) < 0}) ∩
          {zs : Fin N → Ω × ℝ | S.phi (D k) < S.phi (S.solOn zs I) + 1 / ((n : ℝ) + 1)} := by
      ext zs
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      have hstep : ∀ n : ℕ,
          (∃ k : ℕ,
              (D k ∈ Metric.ball x₀ (r + 1 / ((n : ℝ) + 1)) ∧ ∀ i ∈ I, S.g (zs i) (D k) < 0) ∧
                S.phi (D k) < S.phi (S.solOn zs I) + 1 / ((n : ℝ) + 1)) ↔
            ∃ x ∈ S.feasSet zs I ∩ Metric.ball x₀ (r + 1 / ((n : ℝ) + 1)),
              S.phi x < S.phi (S.solOn zs I) + 1 / ((n : ℝ) + 1) := fun n => by
        rw [hopen_iff zs _ Metric.isOpen_ball _]
        simp only [and_assoc]
      simp_rw [hstep]
      constructor
      · intro hmem n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨S.solOn zs I, ⟨S.solOn_mem_feasSet zs I, by
          rw [Metric.mem_ball]
          linarith [Metric.mem_closedBall.mp hmem]⟩, by linarith⟩
      · intro hall
        have hall' : ∀ n : ℕ, ∃ x, x ∈ S.feasSet zs I ∧
            x ∈ Metric.ball x₀ (r + 1 / ((n : ℝ) + 1)) ∧
            S.phi x < S.phi (S.solOn zs I) + 1 / ((n : ℝ) + 1) := fun n => by
          obtain ⟨x, ⟨hxF, hxB⟩, hxP⟩ := hall n
          exact ⟨x, hxF, hxB, hxP⟩
        choose seq hseqF hseqBall hseqPhi using hall'
        have hK : IsCompact (S.feasSet zs I ∩ {x ∈ S.C | S.phi x ≤ S.phi (S.solOn zs I) + 1}) :=
          (S.isCompact_sublevel (S.phi (S.solOn zs I) + 1)).of_isClosed_subset
            ((S.isClosed_feasSet zs I).inter (S.isClosed_C.inter
              (isClosed_le S.continuous_phi continuous_const)))
            Set.inter_subset_right
        have hseqK : ∀ n : ℕ, seq n ∈ S.feasSet zs I ∩
            {x ∈ S.C | S.phi x ≤ S.phi (S.solOn zs I) + 1} := fun n => by
          refine ⟨hseqF n, (hseqF n).1, ?_⟩
          have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [hseqPhi n]
        obtain ⟨xbar, hxbarK, φidx, hφstrict, hconv⟩ := hK.tendsto_subseq hseqK
        have hxbar_opt : S.phi xbar ≤ S.phi (S.solOn zs I) := by
          have hphi_lim : Tendsto (fun n => S.phi (seq (φidx n))) atTop (nhds (S.phi xbar)) :=
            S.continuous_phi.continuousAt.tendsto.comp hconv
          have hup_lim : Tendsto (fun n : ℕ => S.phi (S.solOn zs I) + 1 / ((φidx n : ℝ) + 1))
              atTop (nhds (S.phi (S.solOn zs I) + 0)) := by
            refine tendsto_const_nhds.add ?_
            have hinf : Tendsto (fun n : ℕ => (φidx n : ℝ) + 1) atTop atTop :=
              (tendsto_natCast_atTop_atTop.comp hφstrict.tendsto_atTop).atTop_add tendsto_const_nhds
            exact tendsto_const_nhds.div_atTop hinf
          rw [add_zero] at hup_lim
          exact le_of_tendsto_of_tendsto hphi_lim hup_lim
            (Eventually.of_forall fun n => le_of_lt (hseqPhi (φidx n)))
        have hxbar_eq : xbar = S.solOn zs I :=
          S.solOn_unique zs I hxbarK.1 fun y hy => le_trans hxbar_opt (S.solOn_opt zs I y hy)
        subst hxbar_eq
        have hdist_lim :
            Tendsto (fun n => dist (seq (φidx n)) x₀) atTop (nhds (dist (S.solOn zs I) x₀)) :=
          (continuous_id.dist continuous_const).continuousAt.tendsto.comp hconv
        have hrad_lim : Tendsto (fun n : ℕ => r + 1 / ((φidx n : ℝ) + 1)) atTop (nhds (r + 0)) := by
          refine tendsto_const_nhds.add ?_
          have hinf : Tendsto (fun n : ℕ => (φidx n : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hφstrict.tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop hinf
        rw [add_zero] at hrad_lim
        exact Metric.mem_closedBall.mpr
          (le_of_tendsto_of_tendsto hdist_lim hrad_lim
            (Eventually.of_forall fun n => le_of_lt (Metric.mem_ball.mp (hseqBall (φidx n)))))
    rw [heq]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
      (MeasurableSet.inter ?_ ?_).inter ?_
    · exact MeasurableSet.const _
    · refine MeasurableSet.biInter I.countable_toSet fun i _ => ?_
      exact measurableSet_lt ((S.measurable_g (D k) (hD_mem k)).comp (measurable_pi_apply i))
        measurable_const
    · exact measurableSet_lt measurable_const (hmeas_minVal.add measurable_const)
  -- Step 5: Every open set is a countable union of closed balls around a countable dense set.
  obtain ⟨qset, hq_count, hq_dense⟩ := TopologicalSpace.exists_countable_dense (Fin (m + 1) → ℝ)
  have hq_ne : qset.Nonempty := hq_dense.nonempty
  obtain ⟨Q, hQ_range⟩ := hq_count.exists_eq_range hq_ne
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
      have hsub : Metric.closedBall (Q k) (1 / ((n : ℝ) + 1)) ⊆ U := by
        intro w hw
        refine hball ?_
        rw [Metric.mem_ball]
        have h1 : dist w (Q k) ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.mp hw
        have h2 : dist (Q k) x < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hy_ball
        have h3 := dist_triangle w (Q k) x
        linarith
      refine ⟨⟨(k, n), hsub⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_comm]
      exact le_of_lt (Metric.mem_ball.mp hy_ball)
    · rintro ⟨⟨p, hp⟩, hx⟩
      exact hp hx
  rw [hU_eq, Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun p => hmeas_closedBall (Q p.1.1) _ (by positivity)

/-! #### Support Sets, Almost-Sure Non-Degeneracy, and Exact Partition Identity -/

/-- Support constraint index set of `zs : Fin N → Ω × ℝ`. -/
private noncomputable def suppSet {N : ℕ} (zs : Fin N → Ω × ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i : Fin N => S.solOn zs (Finset.univ.erase i) ≠ S.sol zs

/-- A tuple `ys : Fin k → Ω × ℝ` is fully supported if every constraint is a support constraint. -/
private def IsFullSupport {k : ℕ} (ys : Fin k → Ω × ℝ) : Prop :=
  ∀ i : Fin k, S.solOn ys (Finset.univ.erase i) ≠ S.sol ys

private theorem card_suppSet_le {N : ℕ} (zs : Fin N → Ω × ℝ) :
    (S.suppSet zs).card ≤ m + 1 := by
  refine card_strict_support_le S.convexOn_phi (fun i => S.convexOn_g (zs i))
    (S.solOn_mem_C zs Finset.univ)
    (fun i => S.solOn_feas zs Finset.univ i (Finset.mem_univ i))
    (fun x hxC hxfeas => S.solOn_opt zs Finset.univ x ⟨hxC, fun i _ => hxfeas i⟩)
    (S.suppSet zs) ?_
  intro i hi
  classical
  have hne : S.solOn zs (Finset.univ.erase i) ≠ S.sol zs := (Finset.mem_filter.mp hi).2
  refine ⟨S.solOn zs (Finset.univ.erase i), S.solOn_mem_C zs _, fun j hji => ?_, ?_⟩
  · exact S.solOn_feas zs (Finset.univ.erase i) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  · exact S.solOn_strict_lt_of_ne zs (Finset.erase_subset i Finset.univ) hne

/-- Existence of a minimal basis `J ⊆ I` (with `S.solOn zs J = S.solOn zs I` and every `j ∈ J`
essential for `J`). -/
private theorem exists_minimal_basis {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N)) :
    ∃ J ⊆ I, S.solOn zs J = S.solOn zs I ∧
      ∀ j ∈ J, S.solOn zs (J.erase j) ≠ S.solOn zs J := by
  classical
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hmin : ∀ j ∈ I, S.solOn zs (I.erase j) ≠ S.solOn zs I
    · exact ⟨I, Finset.Subset.refl I, rfl, hmin⟩
    · push Not at hmin
      obtain ⟨j, hjI, heq⟩ := hmin
      have hlt : (I.erase j).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hjI
      obtain ⟨J, hJI, hJeq, hJmin⟩ := ih (I.erase j).card hlt (I.erase j) rfl
      exact ⟨J, Finset.Subset.trans hJI (Finset.erase_subset j I), hJeq.trans heq, hJmin⟩

/-- Key strict-convexity non-degeneracy lemma: if `I` is a minimal basis and every `j ∉ I`
satisfies strict inequality `g (zs j) (solOn zs I) < 0`, then `suppSet zs = I`. -/
private theorem suppSet_eq_of_strict_nondeg {N : ℕ} (zs : Fin N → Ω × ℝ) (I : Finset (Fin N))
    (hmin : ∀ i ∈ I, S.solOn zs (I.erase i) ≠ S.solOn zs I)
    (hstrict : ∀ j : Fin N, j ∉ I → S.g (zs j) (S.solOn zs I) < 0) :
    S.suppSet zs = I := by
  classical
  have hsol_eq : S.sol zs = S.solOn zs I := by
    refine S.solOn_eq_of_subset_feas zs (Finset.subset_univ I) fun j _ => ?_
    by_cases hj : j ∈ I
    · exact S.solOn_feas zs I j hj
    · exact le_of_lt (hstrict j hj)
  ext i
  simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hne
    by_contra hiI
    have hsub : I ⊆ Finset.univ.erase i := fun k hk =>
      Finset.mem_erase.mpr ⟨fun hki => hiI (hki ▸ hk), Finset.mem_univ k⟩
    have heq : S.solOn zs (Finset.univ.erase i) = S.solOn zs I := by
      refine S.solOn_eq_of_subset_feas zs hsub fun j _ => ?_
      by_cases hj : j ∈ I
      · exact S.solOn_feas zs I j hj
      · exact le_of_lt (hstrict j hj)
    exact hne (heq.trans hsol_eq.symm)
  · intro hiI heq
    -- Construct a convex combination `z_t = (1 - t) • xI + t • xi` feasible for `univ.erase i`
    -- with strictly smaller objective `phi z_t < phi xI`, contradicting optimality!
    let xI := S.solOn zs I
    let xi := S.solOn zs (I.erase i)
    have hlt_phi : S.phi xi < S.phi xI :=
      S.solOn_strict_lt_of_ne zs (Finset.erase_subset i I) (hmin i hiI)
    have hneg_ev : ∀ j ∈ Finset.univ \ I,
        ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          S.g (zs j) ((1 - t) • xI + t • xi) < 0 := fun j hj => by
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have h0 : S.g (zs j) xI < 0 := hstrict j hjI
      have hline : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          S.g (zs j) ((1 - t) • xI + t • xi) ≤ (1 - t) * S.g (zs j) xI + t * S.g (zs j) xi := by
        intro t ht
        simpa [smul_eq_mul] using
          (S.convexOn_g (zs j)).2 (S.solOn_mem_C zs I) (S.solOn_mem_C zs _)
            (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      have haff_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (1 - t) * S.g (zs j) xI + t * S.g (zs j) xi < 0 := by
        refine nhdsWithin_le_nhds ?_
        have hc : Continuous (fun t : ℝ => (1 - t) * S.g (zs j) xI + t * S.g (zs j) xi) := by
          fun_prop
        exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using h0))
      filter_upwards [haff_ev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht1 ht2
      exact lt_of_le_of_lt (hline t ht2) ht1
    have hall_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ j ∈ Finset.univ \ I, S.g (zs j) ((1 - t) • xI + t • xi) < 0) ∧
          t ∈ Set.Ioo (0 : ℝ) 1 := by
      have hfin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ j ∈ Finset.univ \ I, S.g (zs j) ((1 - t) • xI + t • xi) < 0 :=
        (Filter.eventually_all_finset _).mpr hneg_ev
      exact hfin.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, ht_neg, ht0, ht1⟩ := hall_ev.exists
    let zt := (1 - t) • xI + t • xi
    have hztC : zt ∈ S.C := S.convex_C (S.solOn_mem_C zs I) (S.solOn_mem_C zs _)
      (by linarith) ht0.le (by ring)
    have hzt_feas : zt ∈ S.feasSet zs (Finset.univ.erase i) := by
      refine ⟨hztC, fun j hj => ?_⟩
      by_cases hjI : j ∈ I
      · have hj_er : j ∈ I.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hjI⟩
        have hconv : S.g (zs j) zt ≤ (1 - t) * S.g (zs j) xI + t * S.g (zs j) xi := by
          simpa [zt, smul_eq_mul] using
            (S.convexOn_g (zs j)).2 (S.solOn_mem_C zs I) (S.solOn_mem_C zs _)
              (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
        nlinarith [S.solOn_feas zs I j hjI, S.solOn_feas zs (I.erase i) j hj_er]
      · exact le_of_lt (ht_neg j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩))
    have hzt_phi : S.phi zt < S.phi xI := by
      have hconv : S.phi zt ≤ (1 - t) * S.phi xI + t * S.phi xi := by
        simpa [zt, smul_eq_mul] using
          S.convexOn_phi.2 (S.solOn_mem_C zs I) (S.solOn_mem_C zs _)
            (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      nlinarith
    have hopt_er := S.solOn_opt zs (Finset.univ.erase i) zt hzt_feas
    rw [heq, hsol_eq] at hopt_er
    linarith

/-- Joint measurability of `(x, z) ↦ g z x` on `S.C × (Ω × ℝ)` via Carathéodory's theorem. -/
private theorem measurable_g_uncurry :
    Measurable (fun p : S.C × (Ω × ℝ) => S.g p.2 p.1.1) :=
  MeasureTheory.measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : S.C) (z : Ω × ℝ) => S.g z x.1)
    (fun z => (S.continuousOn_g z).domRestrict)
    (fun x => S.measurable_g x.1 x.2)

/-- Non-degenerate tuples: no unselected constraint hits equality at a subproblem minimizer. -/
private def goodSet (N : ℕ) : Set (Fin N → Ω × ℝ) :=
  {zs | ∀ (I : Finset (Fin N)) (j : Fin N), j ∉ I → S.g (zs j) (S.solOn zs I) ≠ 0}

private theorem measurableSet_goodSet (N : ℕ) : MeasurableSet (S.goodSet N) := by
  have heq : S.goodSet N = ⋂ (I : Finset (Fin N)) (j : Fin N) (_ : j ∉ I),
      {zs : Fin N → Ω × ℝ | S.g (zs j) (S.solOn zs I) ≠ 0} := by
    ext zs; simp [goodSet]
  rw [heq]
  refine MeasurableSet.iInter fun I =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  have hsolC : Measurable (fun zs : Fin N → Ω × ℝ => (⟨S.solOn zs I, S.solOn_mem_C zs I⟩ : S.C)) :=
    (S.measurable_solOn I).subtype_mk
  have hcomp : Measurable (fun zs : Fin N → Ω × ℝ => S.g (zs j) (S.solOn zs I)) :=
    S.measurable_g_uncurry.comp (hsolC.prodMk (measurable_pi_apply j))
  exact (measurableSet_eq_fun hcomp measurable_const).compl

/-- Almost-sure non-degeneracy: `(P')^N (goodSet N)ᶜ = 0`. -/
private theorem measure_goodSet_compl (N : ℕ) :
    (Measure.pi fun _ : Fin N => S.P') (S.goodSet N)ᶜ = 0 := by
  have := S.hP
  have := isProbabilityMeasure_vol01
  have := S.isProbabilityMeasure_P'
  have hsub : (S.goodSet N)ᶜ ⊆
      ⋃ (I : Finset (Fin N)), ⋃ (j : Fin N), ⋃ (_ : j ∉ I),
        {zs : Fin N → Ω × ℝ | S.g (zs j) (S.solOn zs I) = 0} := by
    intro zs hzs
    simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hzs
    obtain ⟨I, j, hjI, heq⟩ := hzs
    exact Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjI, heq⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun I => measure_iUnion_null fun j =>
    measure_iUnion_null fun hjI => ?_)
  -- Fix all coordinates except `j` via `pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm`.
  let E : Set (Fin N → Ω × ℝ) := {zs | S.g (zs j) (S.solOn zs I) = 0}
  have hE_meas : MeasurableSet E := by
    have hsolC : Measurable (fun zs : Fin N → Ω × ℝ =>
        (⟨S.solOn zs I, S.solOn_mem_C zs I⟩ : S.C)) := (S.measurable_solOn I).subtype_mk
    have hcomp : Measurable (fun zs : Fin N → Ω × ℝ => S.g (zs j) (S.solOn zs I)) :=
      S.measurable_g_uncurry.comp (hsolC.prodMk (measurable_pi_apply j))
    exact measurableSet_eq_fun hcomp measurable_const
  classical
  rw [Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm (fun _ : Fin N => S.P')
    (fun i : Fin N => i = j) hE_meas]
  have hpi_eq : @Measure.pi {i : Fin N // i = j} (fun _ => Ω × ℝ)
      (Subtype.fintype fun i : Fin N => i = j) _ (fun _ => S.P') =
      Measure.pi (fun _ : {i : Fin N // i = j} => S.P') := by
    congr 1; exact Subsingleton.elim _ _
  simp_rw [hpi_eq]
  refine (lintegral_eq_zero_iff (by
    have hpre : MeasurableSet
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
          (fun i : Fin N => i = j)).symm ⁻¹' E) :=
      (MeasurableEquiv.measurable _) hE_meas
    exact measurable_measure_prodMk_right
      (μ := Measure.pi fun _ : {i : Fin N // i = j} => S.P') hpre)).mpr ?_
  refine Eventually.of_forall fun rest => ?_
  dsimp only [Pi.zero_apply]
  let mkT (z : Ω × ℝ) : Fin N → Ω × ℝ :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
      (fun i : Fin N => i = j)).symm (fun _ => z, rest)
  have hmkT_eq : ∀ z₁ z₂ : Ω × ℝ, ∀ i ∈ I, mkT z₁ i = mkT z₂ i := fun z₁ z₂ i hi => by
    have hij : i ≠ j := fun h => hjI (h ▸ hi)
    simp [mkT, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hij]
  have hsol_const : ∀ z₁ z₂ : Ω × ℝ, S.solOn (mkT z₁) I = S.solOn (mkT z₂) I := fun z₁ z₂ => by
    have hiff : ∀ x, x ∈ S.feasSet (mkT z₁) I ↔ x ∈ S.feasSet (mkT z₂) I := fun x => by
      simp only [feasSet, Set.mem_ofPred_eq]
      refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [hmkT_eq z₁ z₂ i hi]
    exact S.solOn_unique (mkT z₂) I ((hiff _).mp (S.solOn_mem_feasSet (mkT z₁) I))
      fun y hy => S.solOn_opt (mkT z₁) I y ((hiff y).mpr hy)
  -- Pick a reference point `z₀` (note `S.P` is a probability measure so `Ω` is nonempty!).
  have hΩ_ne : Nonempty Ω := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : S.P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hempty]
    have h1 : S.P Set.univ = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  let xI := S.solOn (mkT (Classical.arbitrary Ω, 0)) I
  have hxI_eq : ∀ z : Ω × ℝ, S.solOn (mkT z) I = xI := fun z => hsol_const z _
  have hsingle : ∀ y : {i : Fin N // i = j} → Ω × ℝ,
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
          (fun i : Fin N => i = j)).symm (y, rest) ∈ E) ↔
        S.g (y ⟨j, rfl⟩) xI = 0 := fun y => by
    have hy_eq : (fun _ : {i : Fin N // i = j} => y ⟨j, rfl⟩) = y := by
      funext ⟨i, hi⟩; subst hi; rfl
    have hmk : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
        (fun i : Fin N => i = j)).symm (y, rest) = mkT (y ⟨j, rfl⟩) := by
      unfold mkT
      rw [hy_eq]
    rw [hmk]
    simp only [E, Set.mem_ofPred_eq, hxI_eq]
    have hj_app : mkT (y ⟨j, rfl⟩) j = y ⟨j, rfl⟩ := by
      simp [mkT, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    rw [hj_app]
  -- Push forward under the measurable equiv `({i // i = j} → Ω × ℝ) ≃ᵐ Ω × ℝ`.
  let e1 : ({i : Fin N // i = j} → Ω × ℝ) ≃ᵐ Ω × ℝ :=
    MeasurableEquiv.funUnique {i : Fin N // i = j} (Ω × ℝ)
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : {i : Fin N // i = j} => S.P') S.P' :=
    MeasureTheory.measurePreserving_funUnique S.P' {i : Fin N // i = j}
  have hset_eq : {y : {i : Fin N // i = j} → Ω × ℝ |
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
        (fun i : Fin N => i = j)).symm (y, rest) ∈ E} =
      e1 ⁻¹' {z : Ω × ℝ | S.g z xI = 0} := by
    ext y
    have hdef : (default : {i : Fin N // i = j}) = ⟨j, rfl⟩ := Subsingleton.elim _ _
    simpa [e1, MeasurableEquiv.funUnique, Equiv.funUnique, hdef] using hsingle y
  have hzero_set : MeasurableSet {z : Ω × ℝ | S.g z xI = 0} :=
    measurableSet_eq_fun (S.measurable_g xI (S.solOn_mem_C _ _)) measurable_const
  rw [hset_eq, hmp1.measure_preimage hzero_set.nullMeasurableSet]
  -- Now evaluate `S.P' {z | S.g z xI = 0} = 0` via Tonelli on `P.prod (volume.restrict (Icc 0 1))`!
  rw [P', Measure.prod_apply hzero_set]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (ν := volume.restrict (Set.Icc (0 : ℝ) 1)) hzero_set)).mpr ?_
  refine Eventually.of_forall fun ω => ?_
  have hpre_eq : Prod.mk ω ⁻¹' {z : Ω × ℝ | S.g z xI = 0} =
      {(S.f ω (headVec xI) - slackVal xI) / S.δ} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, g]
    have hδne : S.δ ≠ 0 := ne_of_gt S.hδ
    constructor <;> intro h
    · field_simp [hδne]; linarith
    · rw [h]; field_simp [hδne]; ring
  dsimp only [Pi.zero_apply]
  rw [hpre_eq, Measure.restrict_apply (MeasurableSet.singleton _)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton _)

/-- Exact characterization of `suppSet zs = I` on `goodSet N`. -/
private theorem suppSet_eq_iff_of_mem_goodSet {N : ℕ} {zs : Fin N → Ω × ℝ}
    (hgood : zs ∈ S.goodSet N) (I : Finset (Fin N)) :
    S.suppSet zs = I ↔
      (∀ i ∈ I, S.solOn zs (I.erase i) ≠ S.solOn zs I) ∧
        (∀ j : Fin N, j ∉ I → S.g (zs j) (S.solOn zs I) ≤ 0) := by
  constructor
  · intro hsupp
    obtain ⟨J, hJI, hJeq, hJmin⟩ := S.exists_minimal_basis zs Finset.univ
    have hJstrict : ∀ j : Fin N, j ∉ J → S.g (zs j) (S.solOn zs J) < 0 := fun j hjJ => by
      have hle : S.g (zs j) (S.solOn zs J) ≤ 0 := by
        rw [hJeq]; exact S.solOn_feas zs Finset.univ j (Finset.mem_univ j)
      exact lt_of_le_of_ne hle (hgood J j hjJ)
    have hJsupp : S.suppSet zs = J := S.suppSet_eq_of_strict_nondeg zs J hJmin hJstrict
    have hIJ : I = J := hsupp.symm.trans hJsupp
    subst hIJ
    exact ⟨hJmin, fun j hj => le_of_lt (hJstrict j hj)⟩
  · rintro ⟨hmin, hfeas⟩
    have hstrict : ∀ j : Fin N, j ∉ I → S.g (zs j) (S.solOn zs I) < 0 := fun j hjI =>
      lt_of_le_of_ne (hfeas j hjI) (hgood I j hjI)
    exact S.suppSet_eq_of_strict_nondeg zs I hmin hstrict

/-- Violation probability `V_δ(x) = P'({z | g z x > 0}).toReal ∈ [0, 1]` of `x ∈ S.C`. -/
@[expose] noncomputable def violProb (x : Fin (m + 1) → ℝ) : ℝ :=
  (S.P' {z : Ω × ℝ | 0 < S.g z x}).toReal

/-- Evaluation formula for `S.violProb x`. -/
theorem violProb_eq (x : Fin (m + 1) → ℝ) :
    S.violProb x = (S.P' {z : Ω × ℝ | 0 < S.g z x}).toReal := rfl

private theorem violProb_mem_Icc (x : Fin (m + 1) → ℝ) : S.violProb x ∈ Set.Icc (0 : ℝ) 1 := by
  have := S.isProbabilityMeasure_P'
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : S.P' {z : Ω × ℝ | 0 < S.g z x} ≤ 1 := by
    calc
      S.P' {z : Ω × ℝ | 0 < S.g z x} ≤ S.P' Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private theorem measure_nonviol_eq (x : Fin (m + 1) → ℝ) (hx : x ∈ S.C) :
    S.P' {z : Ω × ℝ | S.g z x ≤ 0} = ENNReal.ofReal (1 - S.violProb x) := by
  have := S.isProbabilityMeasure_P'
  have hmeas : MeasurableSet {z : Ω × ℝ | 0 < S.g z x} :=
    measurableSet_lt measurable_const (S.measurable_g x hx)
  have hcompl : {z : Ω × ℝ | S.g z x ≤ 0} = {z : Ω × ℝ | 0 < S.g z x}ᶜ := by
    ext z; simp [not_lt]
  have hfin : S.P' {z : Ω × ℝ | 0 < S.g z x} ≠ ⊤ := measure_ne_top _ _
  rw [hcompl, prob_compl_eq_one_sub hmeas, violProb,
    ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hfin]

/-- Measurability of `x ↦ violProb x.1` on `S.C`. -/
private theorem measurable_violProb_on_C :
    Measurable (fun x : S.C => S.violProb x.1) := by
  have := S.isProbabilityMeasure_P'
  have hset : MeasurableSet {p : S.C × (Ω × ℝ) | 0 < S.g p.2 p.1.1} :=
    measurableSet_lt measurable_const S.measurable_g_uncurry
  have hm1 : Measurable (fun x : S.C =>
      S.P' (Prod.mk x ⁻¹' {p : S.C × (Ω × ℝ) | 0 < S.g p.2 p.1.1})) :=
    measurable_measure_prodMk_left (ν := S.P') hset
  exact ENNReal.measurable_toReal.comp hm1

/-- Measurability of `a ↦ violProb (h a)` for any measurable `h` taking values in `S.C`. -/
private theorem measurable_violProb_comp {α : Type*} [MeasurableSpace α]
    {h : α → Fin (m + 1) → ℝ} (hm : Measurable h) (hC : ∀ a, h a ∈ S.C) :
    Measurable (fun a => S.violProb (h a)) :=
  fun _ hs => (hm.subtype_mk (h := hC)) (S.measurable_violProb_on_C hs)

/-- Measurability of `zs ↦ violProb (sol zs)`. -/
theorem measurable_violProb_comp_sol {N : ℕ} :
    Measurable (fun zs : Fin N → Ω × ℝ => S.violProb (S.sol zs)) :=
  S.measurable_violProb_comp (S.measurable_solOn Finset.univ)
    (fun zs => S.solOn_mem_C zs Finset.univ)

/-- Support-size violation pushforward measure `μ_k` on `[0, 1]` for `k : Fin (m + 2)`. -/
private noncomputable def supportMeasure (k : Fin (m + 2)) : Measure ℝ :=
  ((Measure.pi fun _ : Fin k.1 => S.P').restrict {ys : Fin k.1 → Ω × ℝ | S.IsFullSupport ys}).map
    (fun ys => S.violProb (S.sol ys))

private theorem measurableSet_isFullSupport (k : ℕ) :
    MeasurableSet {ys : Fin k → Ω × ℝ | S.IsFullSupport ys} := by
  have heq : {ys : Fin k → Ω × ℝ | S.IsFullSupport ys} =
      ⋂ i : Fin k, {ys : Fin k → Ω × ℝ | S.solOn ys (Finset.univ.erase i) ≠ S.sol ys} := by
    ext ys; simp [IsFullSupport]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun (S.measurable_solOn _) (S.measurable_solOn _)).compl

private theorem isFiniteMeasure_supportMeasure (k : Fin (m + 2)) :
    IsFiniteMeasure (S.supportMeasure k) := by
  have := S.isProbabilityMeasure_P'
  unfold supportMeasure
  have : IsFiniteMeasure
      ((Measure.pi fun _ : Fin k.1 => S.P').restrict
        {ys : Fin k.1 → Ω × ℝ | S.IsFullSupport ys}) :=
    inferInstance
  exact Measure.isFiniteMeasure_map _ _

private theorem supportMeasure_compl_Icc (k : Fin (m + 2)) :
    S.supportMeasure k (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold supportMeasure
  rw [Measure.map_apply S.measurable_violProb_comp_sol measurableSet_Icc.compl]
  have hempty :
      (fun ys : Fin k.1 → Ω × ℝ => S.violProb (S.sol ys)) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext ys
    simp [S.violProb_mem_Icc (S.sol ys)]
  rw [hempty, measure_empty]

/-- Exact support-set decomposition formula: for every `N : ℕ` and measurable `A : Set ℝ`,
`(P')^N({zs | V_δ(sol zs) ∈ A}) = ∑_{k=0}^{m+1} C(N, k) ∫⁻_{v ∈ A} (1 - v)^{N - k} dμ_k(v)`. -/
private theorem measure_violProb_mem {N : ℕ}
    {A : Set ℝ} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin N => S.P') {zs : Fin N → Ω × ℝ | S.violProb (S.sol zs) ∈ A} =
      ∑ k : Fin (m + 2), (N.choose k.1 : ℝ≥0∞) *
        ∫⁻ v in A, ENNReal.ofReal ((1 - v) ^ (N - k.1)) ∂(S.supportMeasure k) := by
  have := S.isProbabilityMeasure_P'
  classical
  let μN : Measure (Fin N → Ω × ℝ) := Measure.pi fun _ : Fin N => S.P'
  let E_A : Set (Fin N → Ω × ℝ) := {zs | S.violProb (S.sol zs) ∈ A}
  have hEA_meas : MeasurableSet E_A := S.measurable_violProb_comp_sol hA
  -- Partition `E_A` by `I = suppSet zs`, where `I.card ≤ m + 1`.
  let piece (I : Finset (Fin N)) : Set (Fin N → Ω × ℝ) := E_A ∩ {zs | S.suppSet zs = I}
  have hpiece_meas : ∀ I : Finset (Fin N), MeasurableSet (piece I) := fun I => by
    refine hEA_meas.inter ?_
    have heq : {zs : Fin N → Ω × ℝ | S.suppSet zs = I} =
        (⋂ i ∈ I, {zs | S.solOn zs (Finset.univ.erase i) ≠ S.sol zs}) ∩
        (⋂ i ∈ Finset.univ \ I, {zs | S.solOn zs (Finset.univ.erase i) = S.sol zs}) := by
      ext zs
      simp only [suppSet, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_sdiff]
      constructor
      · intro h
        exact ⟨fun i hi => (h i).mpr hi, fun i hi => not_not.mp (mt (h i).mp hi)⟩
      · rintro ⟨h1, h2⟩ i
        exact ⟨fun hne => by_contra fun hi => hne (h2 i hi), h1 i⟩
    rw [heq]
    refine (MeasurableSet.biInter I.countable_toSet fun i _ =>
      (measurableSet_eq_fun (S.measurable_solOn _) (S.measurable_solOn _)).compl).inter
      (MeasurableSet.biInter (Finset.univ \ I).countable_toSet fun i _ =>
        measurableSet_eq_fun (S.measurable_solOn _) (S.measurable_solOn _))
  have hcov : E_A = ⋃ k ∈ (Finset.univ : Finset (Fin (m + 2))),
      ⋃ I ∈ Finset.powersetCard k.1 (Finset.univ : Finset (Fin N)), piece I := by
    ext zs
    simp only [Set.mem_iUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, piece, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hz
      have hc : (S.suppSet zs).card < m + 2 := Nat.lt_succ_of_le (S.card_suppSet_le zs)
      exact ⟨⟨(S.suppSet zs).card, hc⟩, S.suppSet zs, rfl, hz, rfl⟩
    · rintro ⟨_, _, _, hz, _⟩
      exact hz
  rw [show μN E_A = ∑ k : Fin (m + 2),
      ∑ I ∈ Finset.powersetCard k.1 (Finset.univ : Finset (Fin N)), μN (piece I) by
    rw [hcov, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [measure_biUnion_finset]
      · intro I₁ _ I₂ _ hne
        exact Set.disjoint_left.mpr fun zs h1 h2 => hne (h1.2.symm.trans h2.2)
      · intro I _; exact hpiece_meas I
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro zs h1 h2
      simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        piece, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      obtain ⟨I₁, hc₁, _, hs₁⟩ := h1
      obtain ⟨I₂, hc₂, _, hs₂⟩ := h2
      apply hne
      ext
      rw [← hc₁, ← hs₁, hs₂, hc₂]
    · intro k _
      exact Finset.measurableSet_biUnion _ fun I _ => hpiece_meas I]
  -- Evaluate `μN (piece I)` for each `I` of cardinality `k.1`!
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpiece_val : ∀ I ∈ Finset.powersetCard k.1 (Finset.univ : Finset (Fin N)),
      μN (piece I) =
        ∫⁻ v in A, ENNReal.ofReal ((1 - v) ^ (N - k.1)) ∂(S.supportMeasure k) := by
    intro I hI
    have hIcard : I.card = k.1 := (Finset.mem_powersetCard.mp hI).2
    let target : Set (Fin N → Ω × ℝ) :=
      {zs | S.violProb (S.solOn zs I) ∈ A ∧
        (∀ i ∈ I, S.solOn zs (I.erase i) ≠ S.solOn zs I) ∧
        (∀ j : Fin N, j ∉ I → S.g (zs j) (S.solOn zs I) ≤ 0)}
    have htarget_meas : MeasurableSet target := by
      have hsolI_C : Measurable (fun zs : Fin N → Ω × ℝ =>
          (⟨S.solOn zs I, S.solOn_mem_C zs I⟩ : S.C)) := (S.measurable_solOn I).subtype_mk
      have hviolI : Measurable (fun zs : Fin N → Ω × ℝ => S.violProb (S.solOn zs I)) :=
        S.measurable_violProb_comp (S.measurable_solOn I) (fun zs => S.solOn_mem_C zs I)
      have htarget_eq : target =
          ((fun zs : Fin N → Ω × ℝ => S.violProb (S.solOn zs I)) ⁻¹' A) ∩
            ((⋂ i ∈ I, {zs | S.solOn zs (I.erase i) ≠ S.solOn zs I}) ∩
              (⋂ (j : Fin N) (_ : j ∉ I), {zs | S.g (zs j) (S.solOn zs I) ≤ 0})) := by
        ext zs; simp [target]
      rw [htarget_eq]
      refine (hviolI hA).inter ?_
      refine (MeasurableSet.biInter I.countable_toSet fun i _ =>
        (measurableSet_eq_fun (S.measurable_solOn _) (S.measurable_solOn _)).compl).inter ?_
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (S.measurable_g_uncurry.comp (hsolI_C.prodMk (measurable_pi_apply j)))
          measurable_const
    have hae_eq : piece I =ᵐ[μN] target := by
      filter_upwards [ae_iff.mpr (S.measure_goodSet_compl N)] with zs hgood
      simp only [piece, E_A, target, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [S.suppSet_eq_iff_of_mem_goodSet hgood I]
      constructor
      · rintro ⟨hv, hmin, hfeas⟩
        have hsol_eq : S.sol zs = S.solOn zs I :=
          S.solOn_eq_of_subset_feas zs (Finset.subset_univ I) fun j _ => by
            by_cases hj : j ∈ I
            · exact S.solOn_feas zs I j hj
            · exact hfeas j hj
        exact ⟨hsol_eq ▸ hv, hmin, hfeas⟩
      · rintro ⟨hv, hmin, hfeas⟩
        have hsol_eq : S.sol zs = S.solOn zs I :=
          S.solOn_eq_of_subset_feas zs (Finset.subset_univ I) fun j _ => by
            by_cases hj : j ∈ I
            · exact S.solOn_feas zs I j hj
            · exact hfeas j hj
        exact ⟨hsol_eq.symm ▸ hv, hmin, hfeas⟩
    rw [measure_congr hae_eq]
    -- Split `Fin N` into `{j // j ∉ I}` and `{i // i ∈ I}` via `TauCeti`'s Pi Fubini lemma!
    rw [Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm (fun _ : Fin N => S.P')
      (fun j : Fin N => j ∉ I) htarget_meas]
    -- Transport `{i // ¬(i ∉ I)} ≃ Fin k.1` via `I.orderEmbOfFin hIcard`.
    let eI : Fin k.1 ≃ {i : Fin N // ¬ i ∉ I} :=
      { toFun := fun r => ⟨I.orderEmbOfFin hIcard r,
          not_not.mpr (Finset.orderEmbOfFin_mem I hIcard r)⟩
        invFun := fun i => (I.orderIsoOfFin hIcard).symm ⟨i.1, not_not.mp i.2⟩
        left_inv := fun r => (I.orderIsoOfFin hIcard).symm_apply_apply r
        right_inv := fun i => by
          apply Subtype.ext
          exact congrArg (fun x : {x // x ∈ I} => x.1)
            ((I.orderIsoOfFin hIcard).apply_symm_apply ⟨i.1, not_not.mp i.2⟩) }
    have hmpI : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ => Ω × ℝ) eI)
        (Measure.pi fun _ : Fin k.1 => S.P')
        (Measure.pi fun _ : {i : Fin N // ¬ i ∉ I} => S.P') :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : {i : Fin N // ¬ i ∉ I} => S.P') eI
    have hcard_compl : Fintype.card {j : Fin N // j ∉ I} = N - k.1 := by
      have h1 : Fintype.card {j : Fin N // j ∉ I} = (Finset.univ \ I).card := by
        rw [Fintype.card_subtype]
        congr 1; ext j; simp
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
    -- Compute the inner measure for each fixed `y_in : {i // ¬ i ∉ I} → Ω × ℝ`.
    have hinner : ∀ ys : Fin k.1 → Ω × ℝ,
        (Measure.pi fun _ : {j : Fin N // j ∉ I} => S.P')
          {yOut | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
              (fun j : Fin N => j ∉ I)).symm
            (yOut, MeasurableEquiv.piCongrLeft (fun _ => Ω × ℝ) eI ys) ∈ target} =
          if S.IsFullSupport ys ∧ S.violProb (S.sol ys) ∈ A then
            ENNReal.ofReal ((1 - S.violProb (S.sol ys)) ^ (N - k.1))
          else 0 := by
      intro ys
      let yIn := MeasurableEquiv.piCongrLeft (fun _ => Ω × ℝ) eI ys
      let mk (yOut : {j : Fin N // j ∉ I} → Ω × ℝ) : Fin N → Ω × ℝ :=
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
          (fun j : Fin N => j ∉ I)).symm (yOut, yIn)
      let emb : Fin k.1 ↪ Fin N := (I.orderEmbOfFin hIcard).toEmbedding
      have hemb_map : Finset.univ.map emb = I := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem I hIcard r,
          fun hi => ⟨(I.orderIsoOfFin hIcard).symm ⟨i, hi⟩,
            congrArg Subtype.val ((I.orderIsoOfFin hIcard).apply_symm_apply ⟨i, hi⟩)⟩⟩
      have hmk_comp : ∀ yOut, mk yOut ∘ emb = ys := fun yOut => by
        funext r
        have hmem : emb r ∈ I := Finset.orderEmbOfFin_mem I hIcard r
        have hnot : ¬ (emb r ∉ I) := not_not.mpr hmem
        simp only [Function.comp_apply, mk, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hnot,
          ↓reduceDIte, yIn, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        have heq_sub : (⟨emb r, hnot⟩ : {i : Fin N // ¬ i ∉ I}) = eI r := rfl
        rw [heq_sub]
        simp
      have hsol_eq : ∀ yOut, S.solOn (mk yOut) I = S.sol ys := fun yOut => by
        rw [S.solOn_eq_sol_comp_emb (mk yOut) I emb hemb_map, hmk_comp yOut]
      have hmin_iff : ∀ yOut,
          (∀ i ∈ I, S.solOn (mk yOut) (I.erase i) ≠ S.solOn (mk yOut) I) ↔
            S.IsFullSupport ys := fun yOut => by
        simp only [IsFullSupport]
        constructor
        · intro h r
          have hmem : emb r ∈ I := Finset.orderEmbOfFin_mem I hIcard r
          have hsub_eq :
              S.solOn (mk yOut) (I.erase (emb r)) = S.solOn ys (Finset.univ.erase r) := by
            have hiff : ∀ x, x ∈ S.feasSet (mk yOut) (I.erase (emb r)) ↔
                x ∈ S.feasSet ys (Finset.univ.erase r) := fun x => by
              simp only [feasSet, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
              refine and_congr_right fun _ => ?_
              constructor
              · intro hf r' hr'
                have := hf (emb r') ⟨fun heq => hr' (emb.injective heq),
                  Finset.orderEmbOfFin_mem I hIcard r'⟩
                simpa [← hmk_comp yOut] using this
              · intro hf i ⟨hne, hiI⟩
                rw [← hemb_map, Finset.mem_map] at hiI
                obtain ⟨r', _, rfl⟩ := hiI
                have hr' : r' ≠ r := fun h => hne (congrArg emb h)
                simpa [← hmk_comp yOut] using hf r' hr'
            exact S.solOn_unique ys (Finset.univ.erase r)
              ((hiff _).mp (S.solOn_mem_feasSet (mk yOut) _))
              fun w hw => S.solOn_opt (mk yOut) _ w ((hiff w).mpr hw)
          rw [← hsub_eq, ← hsol_eq yOut]
          exact h (emb r) hmem
        · intro h i hiI
          rw [← hemb_map, Finset.mem_map] at hiI
          obtain ⟨r, _, rfl⟩ := hiI
          have hsub_eq :
              S.solOn (mk yOut) (I.erase (emb r)) = S.solOn ys (Finset.univ.erase r) := by
            have hiff : ∀ x, x ∈ S.feasSet (mk yOut) (I.erase (emb r)) ↔
                x ∈ S.feasSet ys (Finset.univ.erase r) := fun x => by
              simp only [feasSet, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_univ, and_true]
              refine and_congr_right fun _ => ?_
              constructor
              · intro hf r' hr'
                have := hf (emb r') ⟨fun heq => hr' (emb.injective heq),
                  Finset.orderEmbOfFin_mem I hIcard r'⟩
                simpa [← hmk_comp yOut] using this
              · intro hf j ⟨hne, hjI⟩
                rw [← hemb_map, Finset.mem_map] at hjI
                obtain ⟨r', _, rfl⟩ := hjI
                have hr' : r' ≠ r := fun h => hne (congrArg emb h)
                simpa [← hmk_comp yOut] using hf r' hr'
            exact S.solOn_unique ys (Finset.univ.erase r)
              ((hiff _).mp (S.solOn_mem_feasSet (mk yOut) _))
              fun w hw => S.solOn_opt (mk yOut) _ w ((hiff w).mpr hw)
          rw [hsub_eq, hsol_eq yOut]
          exact h r
      by_cases hcond : S.IsFullSupport ys ∧ S.violProb (S.sol ys) ∈ A
      · simp only [hcond, and_self, ↓reduceIte]
        have hset_pi : {yOut | mk yOut ∈ target} =
            Set.univ.pi (fun _ : {j : Fin N // j ∉ I} => {z : Ω × ℝ | S.g z (S.sol ys) ≤ 0}) := by
          ext yOut
          simp only [Set.mem_ofPred_eq, target, Set.mem_univ_pi]
          rw [hmin_iff yOut, hsol_eq yOut]
          simp only [hcond.1, hcond.2, true_and]
          constructor
          · intro h j
            have hj := h j.1 j.2
            simpa [mk, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, j.2] using hj
          · intro h j hj
            simpa [mk, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hj] using h ⟨j, hj⟩
        rw [hset_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_compl,
          S.measure_nonviol_eq (S.sol ys) (S.solOn_mem_C ys Finset.univ)]
        have h1v : 0 ≤ 1 - S.violProb (S.sol ys) := sub_nonneg.mpr (S.violProb_mem_Icc _).2
        rw [← ENNReal.ofReal_pow h1v]
      · simp only [hcond, ↓reduceIte]
        have hempty : {yOut | mk yOut ∈ target} = ∅ := by
          ext yOut
          simp only [Set.mem_ofPred_eq, target, Set.mem_empty_iff_false, iff_false]
          rw [hmin_iff yOut, hsol_eq yOut]
          rintro ⟨hv, hfs, _⟩
          exact hcond ⟨hfs, hv⟩
        rw [hempty, measure_empty]
    -- Apply `hmpI.lintegral_comp` to rewrite the outer lintegral over `Fin k.1 → Ω × ℝ`.
    have houter_meas : Measurable (fun yIn : {i : Fin N // ¬ i ∉ I} → Ω × ℝ =>
        (Measure.pi fun _ : {j : Fin N // j ∉ I} => S.P')
          {yOut | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
              (fun j : Fin N => j ∉ I)).symm (yOut, yIn) ∈ target}) := by
      have hpre : MeasurableSet
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Ω × ℝ)
            (fun j : Fin N => j ∉ I)).symm ⁻¹' target) :=
        (MeasurableEquiv.measurable _) htarget_meas
      exact measurable_measure_prodMk_right
        (μ := Measure.pi fun _ : {j : Fin N // j ∉ I} => S.P') hpre
    rw [← hmpI.lintegral_comp houter_meas]
    simp_rw [hinner]
    -- Rewrite the RHS `∫⁻ v in A, ... d(supportMeasure k)` via `lintegral_map`.
    unfold supportMeasure
    rw [← lintegral_indicator hA,
      lintegral_map (Measurable.indicator (by fun_prop) hA) S.measurable_violProb_comp_sol,
      ← lintegral_indicator (S.measurableSet_isFullSupport k.1)]
    refine lintegral_congr fun ys => ?_
    by_cases hfs : S.IsFullSupport ys
    · by_cases hv : S.violProb (S.sol ys) ∈ A
      · simp [hfs, hv, Set.indicator_of_mem]
      · simp [hfs, hv, Set.indicator_of_mem, Set.indicator_of_notMem]
    · simp [hfs, Set.indicator_of_notMem]
  rw [Finset.sum_congr rfl hpiece_val, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Perturbed Campi–Garatti binomial tail bound for `N ≥ m + 1` and `ε' ∈ [0, 1]`. -/
theorem perturbed_tail_bound {N : ℕ} (hN : m + 1 ≤ N) {ε' : ℝ}
    (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1) :
    (Measure.pi fun _ : Fin N => S.P') {zs : Fin N → Ω × ℝ | ε' < S.violProb (S.sol zs)} ≤
      ENNReal.ofReal
        (∑ i ∈ Finset.range (m + 1), (N.choose i : ℝ) * ε' ^ i * (1 - ε') ^ (N - i)) := by
  have := fun k : Fin (m + 2) => S.isFiniteMeasure_supportMeasure k
  have hmom : ∀ M : ℕ, m + 1 ≤ M →
      ∑ k : Fin (m + 2), (M.choose k.1 : ℝ≥0∞) *
        ∫⁻ v in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal ((1 - v) ^ (M - k.1)) ∂(S.supportMeasure k) = 1 := by
    intro M _
    have h := S.measure_violProb_mem (N := M) (A := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    have huniv : {zs : Fin M → Ω × ℝ | S.violProb (S.sol zs) ∈ Set.Icc (0 : ℝ) 1} = Set.univ := by
      ext zs; simp [S.violProb_mem_Icc]
    have := S.isProbabilityMeasure_P'
    rw [huniv, measure_univ] at h
    exact h.symm
  have hset_eq : {zs : Fin N → Ω × ℝ | ε' < S.violProb (S.sol zs)} =
      {zs : Fin N → Ω × ℝ | S.violProb (S.sol zs) ∈ Set.Ioc ε' 1} := by
    ext zs
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    exact ⟨fun h => ⟨h, (S.violProb_mem_Icc _).2⟩, fun h => h.1⟩
  rw [hset_eq, S.measure_violProb_mem (N := N) measurableSet_Ioc]
  exact moment_measure_tail_le (d := m + 1) (by omega) S.supportMeasure
    S.supportMeasure_compl_Icc hmom hN hε'0 hε'1

end PerturbedSetup

end Papers.arxiv_2304_08330
