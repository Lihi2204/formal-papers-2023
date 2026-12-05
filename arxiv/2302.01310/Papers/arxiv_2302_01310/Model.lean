module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Statistics.GaussianProcess.ContinuousPaths
public import PaperLib.Statistics.GaussianProcess.SequentialConditioning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Compact

/-!
# Statistical Model, Sequential Filtration, and Multi-Output GP Posterior Recursion

Formalization of linear scalarization, compact suprema, the sequential observation history and
corrected filtration $\mathcal{F}_n$ (omitting unobserved noise terms $\varepsilon_{j, m_j}$),
recursive rank-1 multi-output GP posterior mean and covariance updates (`eq:conditioning-gp`),
and their inductive conditional-Gaussian and Bochner conditional-expectation bridges from
Buckingham, Rojas Gonzalez, and Branke (arXiv:2302.01310v3).

## Main declarations

* Linear scalarization and compact supremum API (`eq:linear-scalarization`):
  `linearScalarize`, `maxScalarized`, `exists_eq_maxScalarized`, `maxScalarized_sub_le`,
  `abs_maxScalarized_sub_lam_le`, `abs_maxScalarized_sub_path_le`.
* Observation history, corrected filtration, and recursive GP posterior (`eq:app-obs-model`,
  `eq:conditioning-gp`, Appendix A.1):
  `Hist`, `histInit`, `histVal`, `obsFiltration`, `postCov`, `postMean`, `postMeanCont`,
  `postCovCont`, `isCondMeanCov_post`, `condDistrib_nextObs_ae_eq`, `condExp_postMean_ae_eq`,
  `condExp_postCov_ae_eq`, `postCov_diag_antitone_step`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. Linear Scalarization and Compact Supremum API (`eq:linear-scalarization`) -/

section Scalarization

variable {X : Type*} {M : ℕ}

/-- Linear scalarization `g_linear(v; λ) = λ · v` (`eq:linear-scalarization`). -/
def linearScalarize (lam v : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ⟪lam, v⟫

theorem linearScalarize_def (lam v : EuclideanSpace ℝ (Fin M)) :
    linearScalarize lam v = ⟪lam, v⟫ := by rfl

@[simp]
theorem linearScalarize_apply (lam v : EuclideanSpace ℝ (Fin M)) :
    linearScalarize lam v = ∑ m : Fin M, lam m * v m := by
  simp [linearScalarize, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem abs_linearScalarize_le_mul_norm (lam v : EuclideanSpace ℝ (Fin M)) :
    |linearScalarize lam v| ≤ ‖lam‖ * ‖v‖ :=
  abs_real_inner_le_norm lam v

theorem norm_le_one_of_mem_stdSimplex {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ Optimization.stdSimplex (Fin M)) : ‖lam‖ ≤ 1 := by
  have hsq : ‖lam‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    calc ∑ m : Fin M, ‖lam m‖ ^ 2
        ≤ ∑ m : Fin M, lam m := Finset.sum_le_sum fun m _ ↦ by
          have h0 : 0 ≤ lam m := hlam.1 m
          have h1 : lam m ≤ 1 := by
            calc lam m ≤ ∑ j : Fin M, lam j := Finset.single_le_sum (fun j _ ↦ hlam.1 j)
                  (Finset.mem_univ m)
              _ = 1 := hlam.2
          rw [Real.norm_of_nonneg h0, sq]
          exact mul_le_of_le_one_right h0 h1
      _ = 1 := hlam.2
  nlinarith [norm_nonneg lam]

theorem abs_linearScalarize_le_sum_abs {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ Optimization.stdSimplex (Fin M)) (v : EuclideanSpace ℝ (Fin M)) :
    |linearScalarize lam v| ≤ ∑ m : Fin M, |v m| := by
  rw [linearScalarize_apply]
  calc |∑ m : Fin M, lam m * v m|
      ≤ ∑ m : Fin M, |lam m * v m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin M, |v m| := Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul, abs_of_nonneg (hlam.1 m)]
        have h1 : lam m ≤ 1 := by
          calc lam m ≤ ∑ j : Fin M, lam j := Finset.single_le_sum (fun j _ ↦ hlam.1 j)
                (Finset.mem_univ m)
            _ = 1 := hlam.2
        exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- Maximum of the linearly scalarized function `x ↦ λ · g(x)` over `X`. -/
def maxScalarized (g : X → EuclideanSpace ℝ (Fin M)) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ⨆ x : X, linearScalarize lam (g x)

theorem maxScalarized_def (g : X → EuclideanSpace ℝ (Fin M)) (lam : EuclideanSpace ℝ (Fin M)) :
    maxScalarized g lam = ⨆ x : X, linearScalarize lam (g x) := by rfl

theorem continuous_linearScalarize_comp [TopologicalSpace X]
    (g : C(X, EuclideanSpace ℝ (Fin M))) (lam : EuclideanSpace ℝ (Fin M)) :
    Continuous fun x : X ↦ linearScalarize lam (g x) :=
  continuous_const.inner g.continuous

theorem bddAbove_range_linearScalarize [TopologicalSpace X] [CompactSpace X]
    (g : C(X, EuclideanSpace ℝ (Fin M))) (lam : EuclideanSpace ℝ (Fin M)) :
    BddAbove (Set.range fun x : X ↦ linearScalarize lam (g x)) :=
  (isCompact_range (continuous_linearScalarize_comp g lam)).bddAbove

theorem le_maxScalarized [TopologicalSpace X] [CompactSpace X]
    (g : C(X, EuclideanSpace ℝ (Fin M))) (lam : EuclideanSpace ℝ (Fin M)) (x : X) :
    linearScalarize lam (g x) ≤ maxScalarized g lam :=
  le_ciSup (bddAbove_range_linearScalarize g lam) x

section CompactMax

variable [TopologicalSpace X] [CompactSpace X] [Nonempty X]

theorem maxScalarized_le_iff (g : C(X, EuclideanSpace ℝ (Fin M)))
    (lam : EuclideanSpace ℝ (Fin M)) (c : ℝ) :
    maxScalarized g lam ≤ c ↔ ∀ x : X, linearScalarize lam (g x) ≤ c :=
  ciSup_le_iff (bddAbove_range_linearScalarize g lam)

theorem exists_eq_maxScalarized (g : C(X, EuclideanSpace ℝ (Fin M)))
    (lam : EuclideanSpace ℝ (Fin M)) :
    ∃ x : X, linearScalarize lam (g x) = maxScalarized g lam := by
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_linearScalarize_comp g lam).continuousOn
  refine ⟨x, le_antisymm (le_maxScalarized g lam x) ?_⟩
  exact (maxScalarized_le_iff g lam _).2 fun y ↦ hx (Set.mem_univ y)

theorem maxScalarized_sub_le (g h : C(X, EuclideanSpace ℝ (Fin M)))
    (lam lam' : EuclideanSpace ℝ (Fin M)) :
    maxScalarized g lam - maxScalarized h lam' ≤
      ⨆ x : X, (linearScalarize lam (g x) - linearScalarize lam' (h x)) := by
  obtain ⟨x, hx⟩ := exists_eq_maxScalarized g lam
  have hbdd : BddAbove (Set.range fun y : X ↦
      linearScalarize lam (g y) - linearScalarize lam' (h y)) :=
    (isCompact_range ((continuous_linearScalarize_comp g lam).sub
      (continuous_linearScalarize_comp h lam'))).bddAbove
  calc maxScalarized g lam - maxScalarized h lam'
      = linearScalarize lam (g x) - maxScalarized h lam' := by rw [hx]
    _ ≤ linearScalarize lam (g x) - linearScalarize lam' (h x) :=
        sub_le_sub_left (le_maxScalarized h lam' x) _
    _ ≤ ⨆ y : X, (linearScalarize lam (g y) - linearScalarize lam' (h y)) :=
        le_ciSup hbdd x

theorem abs_maxScalarized_le_mul_norm (g : C(X, EuclideanSpace ℝ (Fin M)))
    (lam : EuclideanSpace ℝ (Fin M)) :
    |maxScalarized g lam| ≤ ‖lam‖ * ‖g‖ := by
  obtain ⟨x, hx⟩ := exists_eq_maxScalarized g lam
  rw [← hx]
  exact (abs_linearScalarize_le_mul_norm lam (g x)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg lam))

theorem abs_maxScalarized_sub_lam_le (g : C(X, EuclideanSpace ℝ (Fin M)))
    (lam lam' : EuclideanSpace ℝ (Fin M)) :
    |maxScalarized g lam - maxScalarized g lam'| ≤ ‖lam - lam'‖ * ‖g‖ := by
  have h1 : ∀ a b : EuclideanSpace ℝ (Fin M),
      maxScalarized g a - maxScalarized g b ≤ ‖a - b‖ * ‖g‖ := fun a b ↦ by
    refine (maxScalarized_sub_le g g a b).trans (ciSup_le fun x ↦ ?_)
    have heq : linearScalarize a (g x) - linearScalarize b (g x) =
        linearScalarize (a - b) (g x) := by
      simp [linearScalarize, inner_sub_left]
    rw [heq]
    exact (le_abs_self _).trans ((abs_linearScalarize_le_mul_norm (a - b) (g x)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _)))
  refine abs_sub_le_iff.2 ⟨h1 lam lam', ?_⟩
  simpa [norm_sub_rev] using h1 lam' lam

theorem abs_maxScalarized_sub_path_le (g h : C(X, EuclideanSpace ℝ (Fin M)))
    (lam : EuclideanSpace ℝ (Fin M)) :
    |maxScalarized g lam - maxScalarized h lam| ≤ ‖lam‖ * ‖g - h‖ := by
  have h1 : ∀ u v : C(X, EuclideanSpace ℝ (Fin M)),
      maxScalarized u lam - maxScalarized v lam ≤ ‖lam‖ * ‖u - v‖ := fun u v ↦ by
    refine (maxScalarized_sub_le u v lam lam).trans (ciSup_le fun x ↦ ?_)
    have heq : linearScalarize lam (u x) - linearScalarize lam (v x) =
        linearScalarize lam ((u - v) x) := by
      simp [linearScalarize, inner_sub_right]
    rw [heq]
    exact (le_abs_self _).trans ((abs_linearScalarize_le_mul_norm lam ((u - v) x)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) x) (norm_nonneg _)))
  refine abs_sub_le_iff.2 ⟨h1 g h, ?_⟩
  simpa [norm_sub_rev] using h1 h g

theorem continuous_maxScalarized_path (lam : EuclideanSpace ℝ (Fin M)) :
    Continuous fun g : C(X, EuclideanSpace ℝ (Fin M)) ↦ maxScalarized g lam := by
  refine Metric.continuous_iff.2 fun g ε hε ↦ ?_
  refine ⟨ε / (‖lam‖ + 1), div_pos hε (by positivity), fun h hh ↦ ?_⟩
  rw [Real.dist_eq]
  calc |maxScalarized h lam - maxScalarized g lam|
      ≤ ‖lam‖ * ‖h - g‖ := abs_maxScalarized_sub_path_le h g lam
    _ = ‖lam‖ * dist h g := by rw [dist_eq_norm]
    _ ≤ (‖lam‖ + 1) * dist h g := by
        nlinarith [dist_nonneg (x := h) (y := g)]
    _ < (‖lam‖ + 1) * (ε / (‖lam‖ + 1)) :=
        mul_lt_mul_of_pos_left hh (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

theorem continuous_maxScalarized_lam (g : C(X, EuclideanSpace ℝ (Fin M))) :
    Continuous fun lam : EuclideanSpace ℝ (Fin M) ↦ maxScalarized g lam := by
  refine Metric.continuous_iff.2 fun lam ε hε ↦ ?_
  refine ⟨ε / (‖g‖ + 1), div_pos hε (by positivity), fun lam' hh ↦ ?_⟩
  rw [Real.dist_eq]
  calc |maxScalarized g lam' - maxScalarized g lam|
      ≤ ‖lam' - lam‖ * ‖g‖ := abs_maxScalarized_sub_lam_le g lam' lam
    _ = dist lam' lam * ‖g‖ := by rw [dist_eq_norm]
    _ ≤ dist lam' lam * (‖g‖ + 1) := by
        nlinarith [dist_nonneg (x := lam') (y := lam)]
    _ < (ε / (‖g‖ + 1)) * (‖g‖ + 1) :=
        mul_lt_mul_of_pos_right hh (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

end CompactMax

end Scalarization

/-! ### 2. Sequential Observation History, Filtration, and GP Posterior Recursion -/

section SequentialModel

/-- `n`-step observation history for sequential decoupled evaluations:
at stage `0` it holds the full sequence of scalarization weights `(λ_j)_{j=1}^∞`, and each step
appends the scalar noisy observation `y_{k+1} = f_{m_{k+1}}(x_{k+1}) + ε_{k+1, m_{k+1}}`
(omitting the unobserved noise `ε_{k+1, m_{k+1}}`; see `ErrataCounterexamples.lean`). -/
@[expose] def Hist (M : ℕ) : ℕ → Type
  | 0 => ℕ → EuclideanSpace ℝ (Fin M)
  | n + 1 => Hist M n × ℝ

/-- Measurable space structure on `Hist M n`. -/
scoped instance instMeasurableSpaceHist (M : ℕ) : ∀ n, MeasurableSpace (Hist M n)
  | 0 => inferInstanceAs (MeasurableSpace (ℕ → EuclideanSpace ℝ (Fin M)))
  | n + 1 => @Prod.instMeasurableSpace (Hist M n) ℝ (instMeasurableSpaceHist M n) inferInstance

/-- Extract the underlying scalarization-weight sequence from any `n`-step history. -/
def histInit {M : ℕ} : ∀ {n : ℕ}, Hist M n → (ℕ → EuclideanSpace ℝ (Fin M))
  | 0, h => h
  | _ + 1, p => histInit p.1

theorem measurable_histInit {M : ℕ} : ∀ n : ℕ, Measurable (histInit (M := M) (n := n))
  | 0 => measurable_id
  | n + 1 => (measurable_histInit n).comp measurable_fst

/-- Realized `n`-step observation history `histVal n : Ω → Hist M n` under adaptive measurable
query rules `(xRule, mRule)`. -/
def histVal {X Ω : Type*} {M : ℕ} [TopologicalSpace X]
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ n : ℕ, Ω → Hist M n
  | 0 => fun ω k ↦ lamSeq k ω
  | n + 1 => fun ω ↦
      let h := histVal f lamSeq εSeq xRule mRule n ω
      (h, (f ω (xRule n h)).ofLp (mRule n h) + εSeq n ω (mRule n h))

@[simp]
theorem histVal_zero {X Ω : Type*} {M : ℕ} [TopologicalSpace X]
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) (ω : Ω) :
    histVal f lamSeq εSeq xRule mRule 0 ω = fun k ↦ lamSeq k ω := by rfl

@[simp]
theorem histVal_succ {X Ω : Type*} {M : ℕ} [TopologicalSpace X]
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) (n : ℕ) (ω : Ω) :
    histVal f lamSeq εSeq xRule mRule (n + 1) ω =
      (histVal f lamSeq εSeq xRule mRule n ω,
        (f ω (xRule n (histVal f lamSeq εSeq xRule mRule n ω))).ofLp
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) +
        εSeq n ω (mRule n (histVal f lamSeq εSeq xRule mRule n ω))) := by rfl

@[simp]
theorem histInit_histVal {X Ω : Type*} {M : ℕ} [TopologicalSpace X]
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ n ω, histInit (histVal f lamSeq εSeq xRule mRule n ω) = fun k ↦ lamSeq k ω
  | 0, _ => by rfl
  | n + 1, ω => histInit_histVal f lamSeq εSeq xRule mRule n ω

private lemma measurable_eval_idx_paper {X α : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace α] {a : α → C(X, EuclideanSpace ℝ (Fin M))} {x : α → X} {i : α → Fin M}
    (ha : Measurable a) (hx : Measurable x) (hi : Measurable i) :
    Measurable fun u : α ↦ (a u (x u)).ofLp (i u) := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  have heq : (fun u : α ↦ (a u (x u)).ofLp (i u)) =
      fun u ↦ ∑ j : Fin M, if i u = j then (a u (x u)).ofLp j else 0 := by
    ext u; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hmeas_j : Measurable fun u : α ↦ (a u (x u)).ofLp j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin M ↦ ℝ))).measurable.comp
      (continuous_eval.measurable.comp (ha.prodMk hx))
  exact Measurable.ite (hi (MeasurableSet.singleton j)) hmeas_j measurable_const

private lemma measurable_apply_idx_paper {α : Type*} {M : ℕ} [MeasurableSpace α]
    {e : α → Fin M → ℝ} {i : α → Fin M} (he : Measurable e) (hi : Measurable i) :
    Measurable fun u : α ↦ e u (i u) := by
  have heq : (fun u : α ↦ e u (i u)) = fun u ↦ ∑ j : Fin M, if i u = j then e u j else 0 := by
    ext u; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (hi (MeasurableSet.singleton j)) ((measurable_pi_apply j).comp he)
      measurable_const

theorem measurable_histVal {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hlam : ∀ k, Measurable (lamSeq k))
    (hε : ∀ k, Measurable (εSeq k))
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) :
    ∀ n : ℕ, Measurable (histVal f lamSeq εSeq xRule mRule n)
  | 0 => Measurable.of_eval hlam
  | n + 1 => by
      have ih := measurable_histVal hf hlam hε hx hm n
      refine ih.prodMk ?_
      exact (measurable_eval_idx_paper hf ((hx n).comp ih) ((hm n).comp ih)).add
        (measurable_apply_idx_paper (hε n) ((hm n).comp ih))

/-- Sequential observation filtration `ℱ_n = σ(histVal n)` omitting the unobserved noise variables
`ε_{j, m_j}` (corrected from `paper.tex` line 912). -/
def obsFiltration {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {mΩ : MeasurableSpace Ω}
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hlam : ∀ k, Measurable (lamSeq k))
    (hε : ∀ k, Measurable (εSeq k))
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) :
    Filtration ℕ mΩ where
  seq n := (instMeasurableSpaceHist M n).comap (histVal f lamSeq εSeq xRule mRule n)
  mono' := monotone_nat_of_le_succ fun n ↦ by
    let proj : Hist M (n + 1) → Hist M n := Prod.fst
    have hcomp : histVal f lamSeq εSeq xRule mRule n =
        proj ∘ histVal f lamSeq εSeq xRule mRule (n + 1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  le' n := (measurable_histVal hf hlam hε hx hm n).comap_le

@[simp]
theorem obsFiltration_apply {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hlam : ∀ k, Measurable (lamSeq k))
    (hε : ∀ k, Measurable (εSeq k))
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) (n : ℕ) :
    obsFiltration hf hlam hε hx hm n =
      (instMeasurableSpaceHist M n).comap (histVal f lamSeq εSeq xRule mRule n) := by rfl

/-- Recursive GP posterior covariance kernel `K_n : Hist M n → X → X → ℝ^{M × M}`
(`eq:conditioning-gp`). -/
def postCov {X : Type*} {M : ℕ}
    (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ) (σ : Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ n : ℕ, Hist M n → X → X → Matrix (Fin M) (Fin M) ℝ
  | 0 => fun _ ↦ K₀
  | n + 1 => fun p ↦
      gpStepCov (postCov K₀ σ xRule mRule n p.1)
        (xRule n p.1) (mRule n p.1) ((σ (mRule n p.1)) ^ 2)

/-- Recursive GP posterior mean function `μ_n : Hist M n → X → ℝ^M` (`eq:conditioning-gp`). -/
def postMean {X : Type*} {M : ℕ}
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ n : ℕ, Hist M n → X → EuclideanSpace ℝ (Fin M)
  | 0 => fun _ ↦ μ₀
  | n + 1 => fun p ↦
      gpStepMean (postMean μ₀ K₀ σ xRule mRule n p.1)
        (postCov K₀ σ xRule mRule n p.1)
        (xRule n p.1) (mRule n p.1) ((σ (mRule n p.1)) ^ 2) p.2

@[simp]
theorem postCov_zero {X : Type*} {M : ℕ}
    (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ) (σ : Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) (h : Hist M 0) :
    postCov K₀ σ xRule mRule 0 h = K₀ := by rfl

@[simp]
theorem postCov_succ {X : Type*} {M : ℕ}
    (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ) (σ : Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (y : ℝ) :
    postCov K₀ σ xRule mRule (n + 1) (h, y) =
      gpStepCov (postCov K₀ σ xRule mRule n h)
        (xRule n h) (mRule n h) ((σ (mRule n h)) ^ 2) := by rfl

@[simp]
theorem postMean_zero {X : Type*} {M : ℕ}
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) (h : Hist M 0) :
    postMean μ₀ K₀ σ xRule mRule 0 h = μ₀ := by rfl

@[simp]
theorem postMean_succ {X : Type*} {M : ℕ}
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (y : ℝ) :
    postMean μ₀ K₀ σ xRule mRule (n + 1) (h, y) =
      gpStepMean (postMean μ₀ K₀ σ xRule mRule n h) (postCov K₀ σ xRule mRule n h)
        (xRule n h) (mRule n h) ((σ (mRule n h)) ^ 2) y := by rfl

theorem postCov_isMultiCovarianceKernel {X : Type*} {M : ℕ}
    {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ} (hK₀ : IsMultiCovarianceKernel K₀)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ (n : ℕ) (h : Hist M n), IsMultiCovarianceKernel (postCov K₀ σ xRule mRule n h)
  | 0, _ => hK₀
  | n + 1, (h, _) => (postCov_isMultiCovarianceKernel hK₀ σ xRule mRule n h).gpStepCov
      (xRule n h) (mRule n h) (sq_nonneg _)

theorem postCov_diag_antitone_step {X : Type*} {M : ℕ}
    {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ} (hK₀ : IsMultiCovarianceKernel K₀)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (y : ℝ) (x : X) (m : Fin M) :
    postCov K₀ σ xRule mRule (n + 1) (h, y) x x m m ≤
      postCov K₀ σ xRule mRule n h x x m m :=
  (postCov_isMultiCovarianceKernel hK₀ σ xRule mRule n h).gpStepCov_diag_le
    (xRule n h) (mRule n h) (sq_nonneg _) x m

theorem continuous_postCov {X : Type*} {M : ℕ} [TopologicalSpace X]
    {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ} (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ (n : ℕ) (h : Hist M n), Continuous fun p : X × X ↦ postCov K₀ σ xRule mRule n h p.1 p.2
  | 0, _ => hK₀
  | n + 1, (h, _) =>
      (gpStepCovCont ⟨_, continuous_postCov hK₀ σ xRule mRule n h⟩
        (xRule n h) (mRule n h) ((σ (mRule n h)) ^ 2)).continuous

theorem continuous_postMean {X : Type*} {M : ℕ} [TopologicalSpace X]
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M) :
    ∀ (n : ℕ) (h : Hist M n), Continuous (postMean μ₀ K₀ σ xRule mRule n h)
  | 0, _ => hμ₀
  | n + 1, (h, y) =>
      (gpStepMeanCont ⟨_, continuous_postMean hμ₀ hK₀ σ xRule mRule n h⟩
        ⟨_, continuous_postCov hK₀ σ xRule mRule n h⟩
        (xRule n h) (mRule n h) ((σ (mRule n h)) ^ 2) y).continuous

/-- Continuous-path version of `postMean n h` in `C(X, EuclideanSpace ℝ (Fin M))`. -/
def postMeanCont {X : Type*} {M : ℕ} [TopologicalSpace X]
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) : C(X, EuclideanSpace ℝ (Fin M)) :=
  ⟨postMean μ₀ K₀ σ xRule mRule n h, continuous_postMean hμ₀ hK₀ σ xRule mRule n h⟩

@[simp]
theorem postMeanCont_apply {X : Type*} {M : ℕ} [TopologicalSpace X]
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (x : X) :
    postMeanCont hμ₀ hK₀ σ xRule mRule n h x = postMean μ₀ K₀ σ xRule mRule n h x := by rfl

/-- Continuous-path version of `postCov n h` in `C(X × X, Fin M → Fin M → ℝ)`. -/
def postCovCont {X : Type*} {M : ℕ} [TopologicalSpace X]
    {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ} (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) : C(X × X, Fin M → Fin M → ℝ) :=
  ⟨fun p i j ↦ postCov K₀ σ xRule mRule n h p.1 p.2 i j,
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_postCov hK₀ σ xRule mRule n h))⟩

@[simp]
theorem postCovCont_apply {X : Type*} {M : ℕ} [TopologicalSpace X]
    {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ} (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (p : X × X) (i j : Fin M) :
    postCovCont hK₀ σ xRule mRule n h p i j = postCov K₀ σ xRule mRule n h p.1 p.2 i j := by rfl

/-- Inductive sequential Matheron conditioning: at every stage `n`, `f` given `histVal n` is a
conditional mean-covariance multi-output Gaussian process with mean `postMean n` and covariance
`postCov n`. -/
theorem isCondMeanCov_post {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam : ∀ k, Measurable (lamSeq k)) (hε : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P) :
    ∀ n : ℕ, IsCondMeanCovGaussianProcess f (histVal f lamSeq εSeq xRule mRule n)
      (postMean μ₀ K₀ σ xRule mRule n) (postCov K₀ σ xRule mRule n) P
  | 0 => isCondMeanCovGaussianProcess_of_indepFun hf.aemeasurable
      (Measurable.of_eval hlam).aemeasurable hf_indep_lam hgp
  | n + 1 => isCondMeanCovGaussianProcess_step_measurable hf.aemeasurable
      (measurable_histVal hf hlam hε hx hm n).aemeasurable
      (isCondMeanCov_post hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n)
      (hx n) (hm n) (fun m ↦ sq_nonneg (σ m)) (hε n).aemeasurable (hε_law n) (hε_indep n)

/-- Conditional Gaussian predictive law of the `(n+1)`-st noisy observation given `histVal n`. -/
theorem condDistrib_nextObs_ae_eq {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam : ∀ k, Measurable (lamSeq k)) (hε : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (n : ℕ) :
    ∀ᵐ h ∂(P.map (histVal f lamSeq εSeq xRule mRule n)),
      condDistrib
        (fun ω ↦ (f ω (xRule n (histVal f lamSeq εSeq xRule mRule n ω))).ofLp
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) +
          εSeq n ω (mRule n (histVal f lamSeq εSeq xRule mRule n ω)))
        (histVal f lamSeq εSeq xRule mRule n) P h =
        gaussianReal
          ((postMean μ₀ K₀ σ xRule mRule n h (xRule n h)).ofLp (mRule n h))
          (postCov K₀ σ xRule mRule n h (xRule n h) (xRule n h)
              (mRule n h) (mRule n h) + (σ (mRule n h)) ^ 2).toNNReal :=
  condDistrib_obs_step_measurable hf.aemeasurable
    (measurable_histVal hf hlam hε hx hm n).aemeasurable
    (isCondMeanCov_post hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n)
    (hx n) (hm n) (fun m ↦ sq_nonneg (σ m)) (hε n).aemeasurable (hε_law n) (hε_indep n)

/-- Bochner path-space conditional expectation bridge:
`P[f | ℱ_n] =ᵐ[P] postMeanCont n (histVal n)`. -/
theorem condExp_postMean_ae_eq {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam : ∀ k, Measurable (lamSeq k)) (hε : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (n : ℕ) :
    P[f | obsFiltration hf hlam hε hx hm n] =ᵐ[P]
      fun ω ↦ postMeanCont hμ₀ hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω) :=
  (isCondMeanCov_post hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n).condExp_path_ae_eq
    (measurable_histVal hf hlam hε hx hm n) hf.aemeasurable
    (postMeanCont hμ₀ hK₀ σ xRule mRule n) (fun _ _ ↦ rfl)
    hgp.hasGaussianLaw_continuousMap.integrable_continuousMap

/-- Bochner path-space conditional covariance bridge in `C(X × X, Fin M → Fin M → ℝ)`. -/
theorem condExp_postCov_ae_eq {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam : ∀ k, Measurable (lamSeq k)) (hε : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (n : ℕ) :
    (fun ω ↦ P[fun ω' ↦ pathOuterProd (f ω') (f ω') | obsFiltration hf hlam hε hx hm n] ω -
        pathOuterProd (P[f | obsFiltration hf hlam hε hx hm n] ω)
          (P[f | obsFiltration hf hlam hε hx hm n] ω)) =ᵐ[P]
      fun ω ↦ postCovCont hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω) := by
  have hgl : HasGaussianLaw f P := hgp.hasGaussianLaw_continuousMap
  have hint2 : Integrable (fun ω ↦ pathOuterProd (f ω) (f ω)) P := by
    have hnorm : Integrable (fun ω ↦ ‖f ω‖ * ‖f ω‖) P :=
      (hgl.memLp_norm_continuousMap (p := 2) (by simp)).integrable_mul
        (hgl.memLp_norm_continuousMap (p := 2) (by simp))
    have hcont : Continuous (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ pathOuterProd γ γ) :=
      (pathOuterProd (X := X) (ι := Fin M)).isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk continuous_id)
    refine (hnorm.const_mul ‖pathOuterProd (X := X) (ι := Fin M)‖).mono'
      (hcont.measurable.comp hf).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hle := ContinuousLinearMap.le_opNorm₂ (pathOuterProd (X := X) (ι := Fin M)) (f ω) (f ω)
    simpa [mul_assoc] using hle.trans (le_of_eq (by ring))
  exact (isCondMeanCov_post hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n).condExp_cov_ae_eq
    (measurable_histVal hf hlam hε hx hm n) hf.aemeasurable
    (postMeanCont hμ₀ hK₀ σ xRule mRule n) (fun _ _ ↦ rfl)
    (postCovCont hK₀ σ xRule mRule n) (fun _ _ _ _ ↦ rfl)
    hgl.integrable_continuousMap hint2

end SequentialModel

end Papers.arxiv_2302_01310
