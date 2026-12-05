module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.MarkovChain.InhomogeneousMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Dynamic Erdős–Rényi Graphs: Setup, Half-Bound, Concentration Bounds, and Fubini/MGF Engine

Formalization of the dynamic Erdős–Rényi model, uniform target-distribution half-bound, envelope
sequences and events, quantitative degree and connectivity concentration bounds, and coordinate
Fubini / star-edge MGF machinery from Section 5 and Appendix B of Raphael Erb, *"Bounds on Mixing
Time for Time-Inhomogeneous Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 595–660, 674–725, 1165–1198),
under standard Lean axioms.

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 5 intro (lines 595–615): `erEdgeProb`, `dynamicERMeasure`, `lazyGraphWalkMatrix`,
    `dynamicERWalkSeq`, `erTargetDist`, `ae_exists_hasRankOneLimitAt_dynamicER`.
  * Section 5.1, Lemma 5.2: `halfBoundLemma`, `ae_erTargetDist_le_half`.
  * Section 5.1, Eqs. (5.4)–(5.5) and events (lines
    674–710): `erBeta`, `erAlpha1Star`, `erAlpha2Star`, `erEps`, `erC1`, `erC2`, `alpha2Seq`,
    `alpha1Seq`, `eventFu`, `eventFl`, `eventF`, `eventD`, `eventC`, `degreeUpperEvent`.
  * Section 5.1 & Appendix B, Lemma 5.3:
    `binomialRandom_real_degree_ge_le`, `binomialRandom_real_degree_le_le`,
    `degreeUpperEvent_compl_le`, `degreeLemma`.
  * Section 5.1 & Appendix B, Lemma 5.4: `connectedGraphLemma`.
  * Section 5.1, conditional independence & star-edge MGF (lines 820–828, 909–916):
    `dynamicERMeasure_split_coord_integral`, `integral_exp_weighted_star_binomialRandom`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Constants and Clamped Edge Probability -/

section Constants

/-- Polynomial failure-exponent parameter $\beta = 3 / 10$. -/
noncomputable def erBeta : ℝ := 3 / 10
/-- Definitional unfolding of `erBeta`. -/
theorem erBeta_def : erBeta = 3 / 10 := by rfl

/-- Stationary lower-envelope constant $\alpha_1^* = 1 / 500$. -/
noncomputable def erAlpha1Star : ℝ := 1 / 500
/-- Definitional unfolding of `erAlpha1Star`. -/
theorem erAlpha1Star_def : erAlpha1Star = 1 / 500 := by rfl

/-- Stationary upper-envelope constant $\alpha_2^* = 7$. -/
def erAlpha2Star : ℝ := 7
/-- Definitional unfolding of `erAlpha2Star`. -/
theorem erAlpha2Star_def : erAlpha2Star = 7 := by rfl

/-- Step-factor parameter $\varepsilon = 10^{-4}$ for geometric envelope progression. -/
noncomputable def erEps : ℝ := 1 / 10000
/-- Definitional unfolding of `erEps`. -/
theorem erEps_def : erEps = 1 / 10000 := by rfl

/-- Lower degree-concentration factor $c_1(\eta) = (11 / 21) \eta$. -/
noncomputable def erC1 (η : ℝ) : ℝ := (11 / 21 : ℝ) * η
/-- Definitional unfolding of `erC1`. -/
theorem erC1_def (η : ℝ) : erC1 η = (11 / 21 : ℝ) * η := by rfl

/-- Upper degree-concentration factor $c_2(\eta) = 2 \eta$. -/
def erC2 (η : ℝ) : ℝ := 2 * η
/-- Definitional unfolding of `erC2`. -/
theorem erC2_def (η : ℝ) : erC2 η = 2 * η := by rfl

/-- Edge probability $p_n = \eta \log n / (n - 1)$ clamped into $[0, 1]$. -/
noncomputable def erEdgeProb (η : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (η * Real.log (n : ℝ) / ((n : ℝ) - 1))
/-- Definitional unfolding of `erEdgeProb`. -/
theorem erEdgeProb_def (η : ℝ) (n : ℕ) :
    erEdgeProb η n = Set.projIcc (0 : ℝ) 1 zero_le_one (η * Real.log (n : ℝ) / ((n : ℝ) - 1)) := by
  rfl

private lemma tendsto_erEdgeProb_raw_zero (η : ℝ) :
    Tendsto (fun n : ℕ ↦ η * Real.log (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hprod := ((tendsto_const_nhds (x := η)).mul hlog).mul hinv
  rw [mul_zero, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  field_simp [show (n : ℝ) ≠ 0 by linarith, show ((n : ℝ) - 1) ≠ 0 by linarith]

/-- For $\eta > 0$ and all sufficiently large $n$, `(erEdgeProb η n : ℝ) = η * log n / (n - 1)`. -/
theorem erEdgeProb_eq_of_large {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, (erEdgeProb η n : ℝ) = η * Real.log (n : ℝ) / ((n : ℝ) - 1) := by
  filter_upwards [(tendsto_erEdgeProb_raw_zero η).eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (2 : ℕ)] with n h1 hn2
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hpos : 0 < η * Real.log (n : ℝ) / ((n : ℝ) - 1) :=
    div_pos (mul_pos hη (Real.log_pos (by linarith))) (by linarith)
  rw [erEdgeProb_def, Set.projIcc_of_mem zero_le_one ⟨hpos.le, h1.le⟩]

/-- For $\eta > 0$ and all sufficiently large $n$, `erEdgeProb η n` lies strictly in $(0, 1)$. -/
theorem erEdgeProb_pos_lt_one_of_large {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < (erEdgeProb η n : ℝ) ∧ (erEdgeProb η n : ℝ) < 1 := by
  filter_upwards [erEdgeProb_eq_of_large hη,
    (tendsto_erEdgeProb_raw_zero η).eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (2 : ℕ)] with n heq h1 hn2
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  rw [heq]; exact ⟨div_pos (mul_pos hη (Real.log_pos (by linarith))) (by linarith), h1⟩

end Constants

/-! ### 2. Dynamic Erdős–Rényi Measure and Lazy Simple Random Walk Matrix -/

section MeasureAndWalk

/-- Two-sided i.i.d. dynamic Erdős–Rényi law on `ℤ → SimpleGraph (Fin n)` with per-step edge
probability `erEdgeProb η n`. -/
noncomputable def dynamicERMeasure (η : ℝ) (n : ℕ) : Measure (ℤ → SimpleGraph (Fin n)) :=
  Measure.infinitePi (fun _ : ℤ ↦ G(Fin n, erEdgeProb η n))
/-- Definitional unfolding of `dynamicERMeasure`. -/
theorem dynamicERMeasure_def (η : ℝ) (n : ℕ) :
    dynamicERMeasure η n = Measure.infinitePi (fun _ : ℤ ↦ G(Fin n, erEdgeProb η n)) := by rfl

/-- `dynamicERMeasure η n` is a probability measure. -/
instance instIsProbabilityMeasureDynamicERMeasure (η : ℝ) (n : ℕ) :
    IsProbabilityMeasure (dynamicERMeasure η n) := by rw [dynamicERMeasure_def]; infer_instance

/-- Each time-$t$ coordinate of `dynamicERMeasure η n` has marginal `G(Fin n, erEdgeProb η n)`. -/
theorem measurePreserving_eval_dynamicERMeasure (η : ℝ) (n : ℕ) (t : ℤ) :
    MeasurePreserving (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t)
      (dynamicERMeasure η n) G(Fin n, erEdgeProb η n) :=
  measurePreserving_eval_infinitePi (fun _ : ℤ ↦ G(Fin n, erEdgeProb η n)) t

/-- Time translation $\omega \mapsto (s \mapsto \omega(s + r))$ preserves `dynamicERMeasure η n`. -/
theorem measurePreserving_shift_dynamicERMeasure (η : ℝ) (n : ℕ) (r : ℤ) :
    MeasurePreserving (fun (ω : ℤ → SimpleGraph (Fin n)) (s : ℤ) ↦ ω (s + r))
      (dynamicERMeasure η n) (dynamicERMeasure η n) :=
  ⟨measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (s + r),
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective r)⟩

/-- Lazy simple random walk transition matrix on a finite simple graph $G$: stays at $x$ with
probability $1$ if $\deg(x) = 0$ and $1/2$ otherwise, and moves to each neighbor with probability
$1 / (2 \deg(x))$. -/
noncomputable def lazyGraphWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun x y ↦ if x = y then (if G.degree x = 0 then 1 else 1 / 2)
    else if G.Adj x y then 1 / (2 * (G.degree x : ℝ)) else 0

/-- Entrywise evaluation of `lazyGraphWalkMatrix` with respect to any `DecidableRel G.Adj`. -/
theorem lazyGraphWalkMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    lazyGraphWalkMatrix G x y =
      if x = y then (if G.degree x = 0 then 1 else 1 / 2)
      else if G.Adj x y then 1 / (2 * (G.degree x : ℝ)) else 0 := by
  unfold lazyGraphWalkMatrix
  have hdeg : ∀ inst₁ inst₂, @SimpleGraph.degree V G x inst₁ = @SimpleGraph.degree V G x inst₂ :=
    fun inst₁ inst₂ ↦ by unfold SimpleGraph.degree; congr 1; ext z; simp
  by_cases hxy : x = y
  · simp only [ite_eq_left hxy]; rw [hdeg _ _]
  · simp only [ite_eq_right hxy]
    by_cases hadj : G.Adj x y
    · simp only [ite_eq_left hadj]; rw [hdeg _ _]
    · simp only [ite_eq_right hadj]

/-- Diagonal entry of `lazyGraphWalkMatrix G` at a non-isolated vertex equals $1 / 2$. -/
theorem lazyGraphWalkMatrix_apply_self_of_deg_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (hx : 0 < G.degree x) :
    lazyGraphWalkMatrix G x x = 1 / 2 := by
  rw [lazyGraphWalkMatrix_apply, ite_eq_left rfl, ite_eq_right hx.ne']

/-- Diagonal entry of `lazyGraphWalkMatrix G` at an isolated vertex equals $1$. -/
theorem lazyGraphWalkMatrix_apply_self_of_deg_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (hx : G.degree x = 0) :
    lazyGraphWalkMatrix G x x = 1 := by
  rw [lazyGraphWalkMatrix_apply, ite_eq_left rfl, ite_eq_left hx]

/-- Off-diagonal entry of `lazyGraphWalkMatrix G` along an edge equals $1 / (2 \deg(x))$. -/
theorem lazyGraphWalkMatrix_apply_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    lazyGraphWalkMatrix G x y = 1 / (2 * (G.degree x : ℝ)) := by
  rw [lazyGraphWalkMatrix_apply, ite_eq_right (G.ne_of_adj hxy), ite_eq_left hxy]

/-- Off-diagonal entry of `lazyGraphWalkMatrix G` across a non-edge equals $0$. -/
theorem lazyGraphWalkMatrix_apply_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    lazyGraphWalkMatrix G x y = 0 := by
  classical
  rw [lazyGraphWalkMatrix_apply, ite_eq_right hne, ite_eq_right hxy]

/-- Every diagonal entry of `lazyGraphWalkMatrix G` is at least $1 / 2$. -/
theorem lazyGraphWalkMatrix_self_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) : (1 / 2 : ℝ) ≤ lazyGraphWalkMatrix G x x := by
  classical
  rw [lazyGraphWalkMatrix_apply, ite_eq_left rfl]; split_ifs <;> norm_num

private lemma deg_pos_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hxy : G.Adj x y) : 0 < G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩

private lemma lazyGraphWalkMatrix_le_half_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hne : x ≠ y) : lazyGraphWalkMatrix G x y ≤ 1 / 2 := by
  classical
  by_cases hxy : G.Adj x y
  · rw [lazyGraphWalkMatrix_apply_of_adj G hxy]
    have h1 : (1 : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast deg_pos_of_adj G hxy
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  · rw [lazyGraphWalkMatrix_apply_of_not_adj G hne hxy]; norm_num

/-- `lazyGraphWalkMatrix G` is row-stochastic for every finite simple graph $G$. -/
theorem isStochasticMatrix_lazyGraphWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsStochasticMatrix (lazyGraphWalkMatrix G) := by
  classical
  refine ⟨fun x y ↦ by rw [lazyGraphWalkMatrix_apply]; split_ifs <;> positivity, fun x ↦ ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  by_cases hdeg : G.degree x = 0
  · rw [lazyGraphWalkMatrix_apply_self_of_deg_zero G hdeg,
      Finset.sum_eq_zero fun y hy ↦ lazyGraphWalkMatrix_apply_of_not_adj G
        (Finset.mem_erase.mp hy).1.symm fun hadj ↦ (deg_pos_of_adj G hadj).ne' hdeg, add_zero]
  · rw [lazyGraphWalkMatrix_apply_self_of_deg_pos G (Nat.pos_of_ne_zero hdeg)]
    have hfilt : (Finset.univ.erase x).filter (fun y ↦ G.Adj x y) = G.neighborFinset x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
    have hsum : ∑ y ∈ Finset.univ.erase x, lazyGraphWalkMatrix G x y =
        ∑ _y ∈ G.neighborFinset x, (1 / (2 * (G.degree x : ℝ))) := by
      rw [← Finset.sum_filter_of_ne (p := fun y ↦ G.Adj x y), hfilt]
      · exact Finset.sum_congr rfl fun y hy ↦
          lazyGraphWalkMatrix_apply_of_adj G ((G.mem_neighborFinset x y).mp hy)
      · intro y hy hne0; by_contra hna
        exact hne0 (lazyGraphWalkMatrix_apply_of_not_adj G (Finset.mem_erase.mp hy).1.symm hna)
    rw [hsum, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hd : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast hdeg
    field_simp [hd]; norm_num

/-- Dobrushin's ergodic coefficient of the lazy simple random walk on the complete graph `⊤` is at
most $1 / 2$. -/
theorem dobrushinErgodicCoeff_lazyGraphWalkMatrix_top {V : Type*} [Fintype V] [DecidableEq V] :
    (lazyGraphWalkMatrix (⊤ : SimpleGraph V)).dobrushinErgodicCoeff ≤ 1 / 2 := by
  classical
  refine (Matrix.dobrushinErgodicCoeff_le_iff _ (by norm_num)).mpr fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
    have hdeg : ∀ u : V, (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := fun u ↦ by
      rw [← card_neighborFinset_eq_degree,
        show (⊤ : SimpleGraph V).neighborFinset u = Finset.univ.erase u by ext v; simp [ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    let c : ℝ := 1 / (2 * ((Fintype.card V - 1 : ℕ) : ℝ))
    have hc_le : c ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1)
      dsimp only [c]; rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hentry : ∀ u z : V,
        lazyGraphWalkMatrix (⊤ : SimpleGraph V) u z = if u = z then 1 / 2 else c := fun u z ↦ by
      by_cases huz : u = z
      · subst huz; simp [lazyGraphWalkMatrix_apply_self_of_deg_pos _ (by rw [hdeg u]; omega)]
      · simp only [ite_eq_right huz, lazyGraphWalkMatrix_apply_of_adj _ ((top_adj u z).mpr huz),
          hdeg u, c]
    rw [tvDistVec_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      Finset.sum_eq_zero fun z hz ↦ by
        rw [hentry x z, hentry y z,
          ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm,
          ite_eq_right (Finset.mem_erase.mp hz).1.symm, sub_self, abs_zero],
      add_zero, hentry x x, hentry y x, hentry x y, hentry y y,
      ite_eq_left rfl, ite_eq_right (Ne.symm hxy), ite_eq_right hxy, ite_eq_left rfl,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Sequence of lazy random walk transition matrices induced by a two-sided graph trajectory. -/
noncomputable def dynamicERWalkSeq {n : ℕ} (ω : ℤ → SimpleGraph (Fin n)) (t : ℤ) :
    Matrix (Fin n) (Fin n) ℝ := lazyGraphWalkMatrix (ω t)
/-- Definitional unfolding of `dynamicERWalkSeq`. -/
theorem dynamicERWalkSeq_def {n : ℕ} (ω : ℤ → SimpleGraph (Fin n)) (t : ℤ) :
    dynamicERWalkSeq ω t = lazyGraphWalkMatrix (ω t) := by rfl

end MeasureAndWalk

/-! ### 3. Measurable Target Distribution and Almost-Sure Existence -/

section TargetDistribution

/-- Canonical measurable backward limiting target distribution $\pi_t(y)$ of the dynamic
Erdős–Rényi lazy walk at time $t \in \mathbb{Z}$, extracted via `Filter.limUnder` from row $0$. -/
noncomputable def erTargetDist (n : ℕ) (ω : ℤ → SimpleGraph (Fin n)) (t : ℤ) (y : Fin n) : ℝ :=
  if h : 0 < n then
    Filter.limUnder Filter.atTop
      (fun k : ℕ ↦ inhomogTransition (dynamicERWalkSeq ω) (t - k) t ⟨0, h⟩ y)
  else 0

/-- Definitional unfolding of `erTargetDist`. -/
theorem erTargetDist_def (n : ℕ) (ω : ℤ → SimpleGraph (Fin n)) (t : ℤ) (y : Fin n) :
    erTargetDist n ω t y =
      if h : 0 < n then
        Filter.limUnder Filter.atTop
          (fun k : ℕ ↦ inhomogTransition (dynamicERWalkSeq ω) (t - k) t ⟨0, h⟩ y)
      else 0 := by rfl

/-- Whenever `dynamicERWalkSeq ω` admits a rank-1 backward limit `πt` at time `t`,
`erTargetDist n ω t` agrees with `πt`. -/
theorem erTargetDist_eq_of_hasRankOneLimitAt {n : ℕ} {ω : ℤ → SimpleGraph (Fin n)} {t : ℤ}
    {πt : Fin n → ℝ} (hπ : HasRankOneLimitAt (dynamicERWalkSeq ω) t πt) :
    erTargetDist n ω t = πt := by
  ext y; have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) y.isLt
  rw [erTargetDist_def, dite_eq_left hn]; exact (hπ.2 ⟨0, hn⟩ y).limUnder_eq

private lemma inhomogTransition_congr_Ioc {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ P₂ : ℤ → Matrix V V ℝ} {s t : ℤ} (h : ∀ u : ℤ, s < u → u ≤ t → P₁ u = P₂ u) :
    inhomogTransition P₁ s t = inhomogTransition P₂ s t := by
  rw [inhomogTransition_def, inhomogTransition_def]
  split_ifs with hst
  · congr 2; exact funext fun k ↦ h (s + (k : ℤ) + 1) (by omega) (by omega)
  · rfl

private lemma inhomogTransition_shift {V : Type*} [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (s t r : ℤ) :
    inhomogTransition (fun u ↦ P (u + r)) s t = inhomogTransition P (s + r) (t + r) := by
  by_cases hst : s ≤ t
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hst)
    have ht : t = s + (k : ℤ) := by omega
    subst ht; clear hst hk
    induction k with
    | zero => simp [inhomogTransition_self]
    | succ k ih =>
      rw [show s + ((k + 1 : ℕ) : ℤ) = (s + (k : ℤ)) + 1 by omega,
        inhomogTransition_succ_right _ (by omega : s ≤ s + (k : ℤ)), ih,
        show s + (k : ℤ) + 1 + r = (s + (k : ℤ) + r) + 1 by ring,
        inhomogTransition_succ_right _ (by omega : s + r ≤ s + (k : ℤ) + r)]
  · rw [inhomogTransition_def, inhomogTransition_def, ite_eq_right hst,
      ite_eq_right (by omega : ¬ s + r ≤ t + r)]

/-- `erTargetDist n ω t` depends only on the graphs at times $s \le t$. -/
theorem erTargetDist_congr_le {n : ℕ} {ω₁ ω₂ : ℤ → SimpleGraph (Fin n)} {t : ℤ}
    (h : ∀ s ≤ t, ω₁ s = ω₂ s) : erTargetDist n ω₁ t = erTargetDist n ω₂ t := by
  ext y; rw [erTargetDist_def, erTargetDist_def]; split_ifs with hn
  · congr 1; funext k
    rw [inhomogTransition_congr_Ioc (P₁ := dynamicERWalkSeq ω₁) (P₂ := dynamicERWalkSeq ω₂)
      (s := t - (k : ℤ)) (t := t) fun u _ hut ↦ by
        rw [dynamicERWalkSeq_def, dynamicERWalkSeq_def, h u hut]]
  · rfl

/-- Time-shift equivariance of `erTargetDist`. -/
theorem erTargetDist_shift (n : ℕ) (ω : ℤ → SimpleGraph (Fin n)) (t r : ℤ) :
    erTargetDist n (fun s ↦ ω (s + r)) t = erTargetDist n ω (t + r) := by
  ext y; rw [erTargetDist_def, erTargetDist_def]; split_ifs with hn
  · congr 1; funext k
    have h1 := inhomogTransition_shift (dynamicERWalkSeq ω) (t - (k : ℤ)) t r
    rw [show t - (k : ℤ) + r = t + r - (k : ℤ) by ring] at h1
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, hn⟩ y) h1
  · rfl

private lemma measurable_inhomogTransition_dynamicERWalkSeq (n : ℕ) (t : ℤ) (k : ℕ) (x y : Fin n) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦
      inhomogTransition (dynamicERWalkSeq ω) (t - k) t x y) := by
  induction k generalizing x with
  | zero => simp only [Nat.cast_zero, sub_zero, inhomogTransition_self]; exact measurable_const
  | succ k ih =>
    rw [show (fun ω : ℤ → SimpleGraph (Fin n) ↦
          inhomogTransition (dynamicERWalkSeq ω) (t - ((k + 1 : ℕ) : ℤ)) t x y) =
        fun ω ↦ ∑ z : Fin n, lazyGraphWalkMatrix (ω (t - (k : ℤ))) x z *
          inhomogTransition (dynamicERWalkSeq ω) (t - (k : ℤ)) t z y by
      ext ω
      rw [show t - ((k + 1 : ℕ) : ℤ) = (t - (k : ℤ)) - 1 by omega,
        inhomogTransition_succ_left _ (by omega : t - (k : ℤ) ≤ t),
        Matrix.mul_apply, dynamicERWalkSeq_def]]
    exact Finset.measurable_sum Finset.univ fun z _ ↦
      ((measurable_of_fintype_simpleGraph (fun G : SimpleGraph (Fin n) ↦
        lazyGraphWalkMatrix G x z)).comp (measurable_pi_apply (t - (k : ℤ)))).mul (ih z)

/-- For every $n, t, y$, the target-distribution coordinate $\omega \mapsto \pi_t(\omega)(y)$ is
measurable. -/
theorem measurable_erTargetDist (n : ℕ) (t : ℤ) (y : Fin n) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦ erTargetDist n ω t y) := by
  by_cases hn : 0 < n
  · rw [show (fun ω ↦ erTargetDist n ω t y) = fun ω ↦ Filter.limUnder Filter.atTop
      (fun k : ℕ ↦ inhomogTransition (dynamicERWalkSeq ω) (t - k) t ⟨0, hn⟩ y) by
        ext ω; rw [erTargetDist_def, dite_eq_left hn]]
    exact (StronglyMeasurable.limUnder fun k ↦
      (measurable_inhomogTransition_dynamicERWalkSeq n t k ⟨0, hn⟩ y).stronglyMeasurable).measurable
  · rw [show (fun ω ↦ erTargetDist n ω t y) = fun _ ↦ (0 : ℝ) by
      ext ω; rw [erTargetDist_def, dite_eq_right hn]]
    exact measurable_const

private lemma ae_exists_le_eq_top {η : ℝ} {n : ℕ} (hp : 0 < (erEdgeProb η n : ℝ)) (m : ℤ) :
    ∀ᵐ ω ∂dynamicERMeasure η n, ∃ s ≤ m, ω s = ⊤ := by
  set p := erEdgeProb η n; set μ := dynamicERMeasure η n
  rw [ae_iff, show {ω : ℤ → SimpleGraph (Fin n) | ¬ ∃ s ≤ m, ω s = ⊤} =
    {ω | ∀ s ≤ m, ω s ≠ ⊤} by ext ω; simp]
  have htop_pos : 0 < G(Fin n, p) {(⊤ : SimpleGraph (Fin n))} := by
    have hreal : 0 < (G(Fin n, p)).real {(⊤ : SimpleGraph (Fin n))} := by
      rw [binomialRandom_real_singleton,
        show (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = (Fintype.card (Fin n)).choose 2 by
          rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
            Sym2.card_diagSet_compl], Nat.sub_self, pow_zero, mul_one]
      exact pow_pos hp _
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hcompl_lt : G(Fin n, p) ({(⊤ : SimpleGraph (Fin n))}ᶜ) < 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero htop_pos.ne'
  have hle_pow : ∀ N : ℕ,
      μ {ω | ∀ s ≤ m, ω s ≠ ⊤} ≤ (G(Fin n, p) ({(⊤ : SimpleGraph (Fin n))}ᶜ)) ^ N := fun N ↦ by
    let idx : Finset ℤ := (Finset.range N).image fun j : ℕ ↦ m - (j : ℤ)
    have hsub : {ω : ℤ → SimpleGraph (Fin n) | ∀ s ≤ m, ω s ≠ ⊤} ⊆
        Set.pi (idx : Set ℤ) (fun _ ↦ ({(⊤ : SimpleGraph (Fin n))}ᶜ)) := fun ω hω s hs ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      exact hω (m - (j : ℤ)) (by omega)
    calc μ {ω | ∀ s ≤ m, ω s ≠ ⊤}
        ≤ μ (Set.pi (idx : Set ℤ) (fun _ ↦ ({(⊤ : SimpleGraph (Fin n))}ᶜ))) := measure_mono hsub
      _ = (G(Fin n, p) ({(⊤ : SimpleGraph (Fin n))}ᶜ)) ^ N := by
          dsimp only [μ]; rw [dynamicERMeasure_def,
            Measure.infinitePi_pi _ fun _ _ ↦ (measurableSet_singleton _).compl,
            Finset.prod_const, Finset.card_image_of_injective _ (fun a b hab ↦ by omega),
            Finset.card_range]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcompl_lt)
    hle_pow) bot_le

/-- **Almost-sure existence of backward target distributions**: for $\eta > 0$ and all
sufficiently large $n$, almost every dynamic Erdős–Rényi trajectory admits a rank-1 limiting
target distribution `erTargetDist n ω t` at every time $t \in \mathbb{Z}$. -/
theorem ae_exists_hasRankOneLimitAt_dynamicER {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ᵐ ω ∂dynamicERMeasure η n, ∀ t : ℤ,
      HasRankOneLimitAt (dynamicERWalkSeq ω) t (erTargetDist n ω t) := by
  filter_upwards [erEdgeProb_pos_lt_one_of_large hη, eventually_ge_atTop (1 : ℕ)] with n hp hn1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  filter_upwards [ae_all_iff.mpr fun m ↦ ae_exists_le_eq_top hp.1 m] with ω hω t
  have hP : ∀ u, IsStochasticMatrix (dynamicERWalkSeq ω u) := fun u ↦
    isStochasticMatrix_lazyGraphWalkMatrix (ω u)
  choose prev hprev_le hprev_top using hω
  let tSeq : ℕ → ℤ := Nat.rec t (fun _ cur ↦ prev cur - 1)
  have ht_strict : ∀ k, tSeq (k + 1) < tSeq k := fun k ↦ by
    change prev (tSeq k) - 1 < tSeq k; have := hprev_le (tSeq k); omega
  have hblock : ∀ k,
      (inhomogTransition (dynamicERWalkSeq ω) (tSeq (k + 1)) (tSeq k)).dobrushinErgodicCoeff ≤
        1 - (1 / 2 : ℝ) := fun k ↦ by
    change (inhomogTransition (dynamicERWalkSeq ω) (prev (tSeq k) - 1)
        (tSeq k)).dobrushinErgodicCoeff ≤ 1 - (1 / 2 : ℝ)
    rw [inhomogTransition_succ_left (dynamicERWalkSeq ω) (hprev_le (tSeq k))]
    have htop : (dynamicERWalkSeq ω (prev (tSeq k))).dobrushinErgodicCoeff ≤ 1 / 2 := by
      rw [dynamicERWalkSeq_def, hprev_top (tSeq k)]
      exact dobrushinErgodicCoeff_lazyGraphWalkMatrix_top
    have hmul := Matrix.dobrushinErgodicCoeff_mul_le (hP (prev (tSeq k)))
      (inhomogTransition (dynamicERWalkSeq ω) (prev (tSeq k)) (tSeq k))
    have hle1 := Matrix.dobrushinErgodicCoeff_le_one
      (isStochasticMatrix_inhomogTransition hP (prev (tSeq k)) (tSeq k))
    exact hmul.trans ((mul_le_of_le_one_right (Matrix.dobrushinErgodicCoeff_nonneg _) hle1).trans
      (by linarith))
  obtain ⟨_, ⟨πt, hπt, _⟩⟩ := exists_hasRankOneLimitAt_of_block_dobrushin hP t
    (by norm_num : (0 : ℝ) < 1 / 2) tSeq rfl ht_strict hblock
  rwa [erTargetDist_eq_of_hasRankOneLimitAt hπt]

end TargetDistribution

/-! ### 4. Uniform Half Upper Bound for Target Distributions -/

section HalfBound

/-- **Uniform half upper bound for lazy graph walks**: whenever a two-sided sequence of graphs
$G = (G_s)_{s \in \mathbb{Z}}$ on a nontrivial finite vertex set $V$ admits rank-1 limiting target
distributions $(\pi_s)_{s \in \mathbb{Z}}$, every entry satisfies $\pi_t(x) \le 1 / 2$. -/
theorem halfBoundLemma {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : ℤ → SimpleGraph V} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt (fun s ↦ lazyGraphWalkMatrix (G s)) u (π u))
    (t : ℤ) (x : V) : π t x ≤ 1 / 2 := by
  classical
  let P : ℤ → Matrix V V ℝ := fun s ↦ lazyGraphWalkMatrix (G s)
  have hstep : ∀ u : ℤ, π u x = ∑ y : V, π (u - 1) y * P u y x := fun u ↦ by
    have hinv := hasRankOneLimitAt_vecMul_inhomogTransition (by omega : u - 1 ≤ u)
      (hπ (u - 1)) (hπ u)
    rw [show inhomogTransition P (u - 1) u = P u by
      simpa [sub_add_cancel] using inhomogTransition_add_one P (u - 1)] at hinv
    simpa [Matrix.vecMul, dotProduct] using congrFun hinv x
  have hdeg_pos_imp : ∀ u : ℤ, 0 < (G u).degree x → π u x ≤ 1 / 2 := fun u hpos ↦ by
    rw [hstep u]
    calc ∑ y : V, π (u - 1) y * P u y x
        ≤ ∑ y : V, π (u - 1) y * (1 / 2 : ℝ) := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (by
            dsimp only [P]; by_cases hyx : y = x
            · subst hyx; exact (lazyGraphWalkMatrix_apply_self_of_deg_pos (G u) hpos).le
            · exact lazyGraphWalkMatrix_le_half_of_ne (G u) hyx) ((hπ (u - 1)).1.nonneg y)
      _ = (∑ y : V, π (u - 1) y) * (1 / 2 : ℝ) := (Finset.sum_mul ..).symm
      _ = 1 / 2 := by rw [(hπ (u - 1)).1.sum_eq_one, one_mul]
  have hdeg_zero_eq : ∀ u : ℤ, (G u).degree x = 0 → π u x = π (u - 1) x := fun u hzero ↦ by
    rw [hstep u, Finset.sum_eq_single x]
    · dsimp only [P]; rw [lazyGraphWalkMatrix_apply_self_of_deg_zero (G u) hzero, mul_one]
    · intro y _ hyx; dsimp only [P]
      rw [lazyGraphWalkMatrix_apply_of_not_adj (G u) hyx
        (fun hadj ↦ (deg_pos_of_adj (G u) hadj.symm).ne' hzero), mul_zero]
    · simp
  by_contra hgt; push Not at hgt
  have hisol : ∀ k : ℕ, (G (t - k)).degree x = 0 ∧ π (t - k) x = π t x := fun k ↦ by
    induction k with
    | zero =>
      rw [show t - ((0 : ℕ) : ℤ) = t by omega]; refine ⟨?_, rfl⟩
      by_contra hne; exact not_lt.mpr (hdeg_pos_imp t (Nat.pos_of_ne_zero hne)) hgt
    | succ k ih =>
      have heq : π (t - ((k + 1 : ℕ) : ℤ)) x = π t x := by
        rw [show t - ((k + 1 : ℕ) : ℤ) = (t - (k : ℤ)) - 1 by omega,
          ← hdeg_zero_eq (t - (k : ℤ)) ih.1, ih.2]
      refine ⟨?_, heq⟩
      by_contra hne; linarith [hdeg_pos_imp (t - ((k + 1 : ℕ) : ℤ)) (Nat.pos_of_ne_zero hne)]
  have htr : ∀ k : ℕ, inhomogTransition P (t - k) t x x = 1 ∧
      ∀ z : V, z ≠ x → inhomogTransition P (t - k) t z x = 0 := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, inhomogTransition_self]
      exact ⟨by simp, fun z hzx ↦ by simp [Matrix.one_apply_ne hzx]⟩
    | succ k ih =>
      have hmul : inhomogTransition P (t - ((k + 1 : ℕ) : ℤ)) t =
          P (t - (k : ℤ)) * inhomogTransition P (t - (k : ℤ)) t := by
        rw [show t - ((k + 1 : ℕ) : ℤ) = (t - (k : ℤ)) - 1 by omega]
        exact inhomogTransition_succ_left P (by omega : t - (k : ℤ) ≤ t)
      have hna : ∀ w : V, ¬ (G (t - (k : ℤ))).Adj x w := fun w hadj ↦
        (deg_pos_of_adj (G (t - (k : ℤ))) hadj).ne' (hisol k).1
      refine ⟨?_, fun z hzx ↦ ?_⟩
      · rw [hmul, Matrix.mul_apply, Finset.sum_eq_single x]
        · dsimp only [P]
          rw [lazyGraphWalkMatrix_apply_self_of_deg_zero (G (t - (k : ℤ))) (hisol k).1, ih.1,
            mul_one]
        · intro w _ hwx; dsimp only [P]
          rw [lazyGraphWalkMatrix_apply_of_not_adj (G (t - (k : ℤ))) hwx.symm (hna w), zero_mul]
        · simp
      · rw [hmul, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun w _ ↦ by
          by_cases hwx : w = x
          · subst hwx; dsimp only [P]
            rw [lazyGraphWalkMatrix_apply_of_not_adj (G (t - (k : ℤ))) hzx
              (fun h ↦ hna z h.symm), zero_mul]
          · rw [ih.2 w hwx, mul_zero]
  obtain ⟨z, hzx⟩ := exists_ne x
  have h1 := tendsto_nhds_unique ((hπ t).2 x x)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (htr k).1.symm)
  have h0 := tendsto_nhds_unique ((hπ t).2 z x)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ ((htr k).2 z hzx).symm)
  linarith

/-- Almost surely under `dynamicERMeasure η n` (for $\eta > 0$ and large $n$), $\pi_t(x) \le 1 / 2$
for all $t \in \mathbb{Z}$ and $x \in \mathrm{Fin}\,n$. -/
theorem ae_erTargetDist_le_half {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ᵐ ω ∂dynamicERMeasure η n, ∀ t : ℤ, ∀ x : Fin n, erTargetDist n ω t x ≤ 1 / 2 := by
  filter_upwards [ae_exists_hasRankOneLimitAt_dynamicER hη, eventually_ge_atTop (2 : ℕ)]
    with n hae hn2
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  filter_upwards [hae] with ω hω t x; exact halfBoundLemma hω t x

end HalfBound

/-! ### 5. Envelope Sequences and Events -/

section SequencesAndEvents

/-- Antitone upper-envelope sequence $\alpha_2^{(t)}$ descending from $n / 2$ to $\alpha_2^* = 7$
on $(n^{1.1}, n^{1.2}]$. -/
noncomputable def alpha2Seq (n : ℕ) : ℕ → ℝ
  | 0 => (n : ℝ) / 2
  | t + 1 =>
    if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) then (n : ℝ) / 2
    else if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) ∧
        erAlpha2Star ≤ (1 - erEps) * alpha2Seq n t then
      (1 - erEps) * alpha2Seq n t
    else erAlpha2Star
/-- Evaluation of `alpha2Seq` at $t = 0$. -/
theorem alpha2Seq_zero (n : ℕ) : alpha2Seq n 0 = (n : ℝ) / 2 := by rfl
/-- Recursive evaluation of `alpha2Seq` at $t + 1$. -/
theorem alpha2Seq_succ (n t : ℕ) :
    alpha2Seq n (t + 1) =
      if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) then (n : ℝ) / 2
      else if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) ∧
          erAlpha2Star ≤ (1 - erEps) * alpha2Seq n t then
        (1 - erEps) * alpha2Seq n t
      else erAlpha2Star := by rfl

/-- On the initial plateau $t \le n^{1.1}$, $\alpha_2^{(t)} = n / 2$. -/
theorem alpha2Seq_eq_half_of_le (n t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)) :
    alpha2Seq n t = (n : ℝ) / 2 := by
  cases t with | zero => exact alpha2Seq_zero n | succ t => rw [alpha2Seq_succ, ite_eq_left ht]

/-- For $n \ge 14$, $\alpha_2^{(t)} \ge \alpha_2^*$ for all $t \in \mathbb{N}$. -/
theorem alpha2Seq_ge_star {n : ℕ} (hn : 14 ≤ n) (t : ℕ) : erAlpha2Star ≤ alpha2Seq n t := by
  have hn_half : erAlpha2Star ≤ (n : ℝ) / 2 := by
    have h14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [erAlpha2Star_def]; linarith
  cases t with
  | zero => rw [alpha2Seq_zero]; exact hn_half
  | succ t => rw [alpha2Seq_succ]; split_ifs with h1 h2; exacts [hn_half, h2.2, le_rfl]

/-- For $n \ge 14$, `alpha2Seq n` is antitone. -/
theorem alpha2Seq_antitone {n : ℕ} (hn : 14 ≤ n) : Antitone (alpha2Seq n) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [alpha2Seq_succ]; split_ifs with h1 h2
  · rw [alpha2Seq_eq_half_of_le n t
      ((by exact_mod_cast Nat.le_succ t : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ)).trans h1)]
  · have hge := alpha2Seq_ge_star hn t; rw [erAlpha2Star_def] at hge; rw [erEps_def]; linarith
  · exact alpha2Seq_ge_star hn t

private lemma rpow_eleven_twelve_split {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) :
    (n : ℝ) ^ (11 / 10 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) ∧
      (n : ℝ) ^ (12 / 10 : ℝ) = (n : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
  ⟨by rw [← Real.rpow_one_add' hn.le (by norm_num)]; norm_num,
   by rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_one_add' hn.le (by norm_num)]
      norm_num⟩

/-- For all sufficiently large $n$ and every $t > n^{1.2}$, both $\alpha_2^{(t)}$ and
$\alpha_2^{(t - 1)}$ equal $\alpha_2^*$. -/
theorem alpha2Seq_eq_star_of_gt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ) →
      alpha2Seq n t = erAlpha2Star ∧ alpha2Seq n (t - 1) = erAlpha2Star := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp hrpow) 101, eventually_ge_atTop (14 : ℕ)] with n hn101 hn14
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn14r : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn14
  let t₀ : ℕ := ⌊(n : ℝ) ^ (11 / 10 : ℝ)⌋₊; let t₁ : ℕ := ⌊(n : ℝ) ^ (12 / 10 : ℝ)⌋₊
  have ht0_le : (t₀ : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) := Nat.floor_le (by positivity)
  have ht1_gt : (n : ℝ) ^ (12 / 10 : ℝ) - 1 < (t₁ : ℝ) := by
    have hfl : (n : ℝ) ^ (12 / 10 : ℝ) < (t₁ : ℝ) + 1 := Nat.lt_floor_add_one _; linarith
  obtain ⟨hp11, hp12⟩ := rpow_eleven_twelve_split hnpos
  have hgap : (10000 : ℝ) * (n : ℝ) ≤ (t₁ : ℝ) - (t₀ : ℝ) := by
    have hq : (101 : ℝ) * 100 ≤ (n : ℝ) ^ (1 / 10 : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) - 1) :=
      mul_le_mul hn101 (by linarith) (by norm_num) (by linarith)
    have hm := mul_le_mul_of_nonneg_left (by linarith : (10001 : ℝ) ≤
      ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 - (n : ℝ) ^ (1 / 10 : ℝ)) hnpos.le
    rw [hp11] at ht0_le; rw [hp12] at ht1_gt; linarith
  have ht0_le_t1 : t₀ ≤ t₁ := by exact_mod_cast (by linarith : (t₀ : ℝ) ≤ (t₁ : ℝ))
  have hstar_t1 : alpha2Seq n t₁ = erAlpha2Star := by
    refine le_antisymm ?_ (alpha2Seq_ge_star hn14 t₁)
    by_contra hgt; push Not at hgt
    have hgeom : ∀ j ≤ t₁ - t₀, alpha2Seq n (t₀ + j) = (1 - erEps) ^ j * ((n : ℝ) / 2) := by
      intro j hj; induction j with
      | zero => simpa using alpha2Seq_eq_half_of_le n t₀ ht0_le
      | succ j ih =>
        have hcur : erAlpha2Star < alpha2Seq n ((t₀ + j) + 1) :=
          hgt.trans_le (alpha2Seq_antitone hn14 (by omega))
        have hgt11 : (n : ℝ) ^ (11 / 10 : ℝ) < (((t₀ + j) + 1 : ℕ) : ℝ) := by
          have hfl : (n : ℝ) ^ (11 / 10 : ℝ) < (t₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          push_cast; linarith
        rw [← Nat.add_assoc]; rw [alpha2Seq_succ, ite_eq_right (not_le.mpr hgt11)] at hcur ⊢
        split_ifs at hcur ⊢
        · rw [ih (by omega), pow_succ']; ring
        · exact (lt_irrefl _ hcur).elim
    have hval := hgeom (t₁ - t₀) le_rfl; rw [Nat.add_sub_of_le ht0_le_t1] at hval
    have hexp : (1 - erEps) ^ (t₁ - t₀) ≤ (n : ℝ)⁻¹ :=
      calc (1 - erEps) ^ (t₁ - t₀) ≤ (Real.exp (-erEps)) ^ (t₁ - t₀) :=
            pow_le_pow_left₀ (by rw [erEps_def]; norm_num)
              (by linarith [Real.add_one_le_exp (-erEps)]) _
        _ = Real.exp (-erEps * ((t₁ - t₀ : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by
            rw [Nat.cast_sub ht0_le_t1, erEps_def]; linarith)
        _ ≤ (n : ℝ)⁻¹ := by
            rw [Real.exp_neg]; exact inv_anti₀ hnpos (by linarith [Real.add_one_le_exp (n : ℝ)])
    have hsmall : (1 - erEps) ^ (t₁ - t₀) * ((n : ℝ) / 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hexp (by positivity)).trans_eq (by field_simp [hnpos.ne'])
    rw [hval, erAlpha2Star_def] at hgt; linarith
  intro t ht
  have ht_ge : t₁ + 1 ≤ t := by have := (Nat.floor_lt (by positivity)).mpr ht; omega
  exact ⟨le_antisymm ((alpha2Seq_antitone hn14 (by omega : t₁ ≤ t)).trans_eq hstar_t1)
      (alpha2Seq_ge_star hn14 t),
    le_antisymm ((alpha2Seq_antitone hn14 (by omega : t₁ ≤ t - 1)).trans_eq hstar_t1)
      (alpha2Seq_ge_star hn14 (t - 1))⟩

/-- For all sufficiently large $n$ and every $t \ge 1$,
$\alpha_2^{(t - 1)} \le \alpha_2^{(t)} / (1 - \varepsilon)$. -/
theorem alpha2Seq_step_le :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, 1 ≤ t →
      alpha2Seq n (t - 1) ≤ alpha2Seq n t / (1 - erEps) := by
  filter_upwards [alpha2Seq_eq_star_of_gt, eventually_ge_atTop (14 : ℕ)] with n hgt hn14 t ht
  rw [le_div_iff₀ (by rw [erEps_def]; norm_num), mul_comm]
  cases t with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel, alpha2Seq_succ]; split_ifs with h1 h2
    · rw [alpha2Seq_eq_half_of_le n k
        ((by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)).trans h1)]
      have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      rw [erEps_def]; linarith
    · exact le_rfl
    · by_cases h12 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ)
      · exact (lt_of_not_ge fun hc ↦ h2 ⟨h12, hc⟩).le
      · have hprev : alpha2Seq n k = erAlpha2Star := by
          simpa using (hgt (k + 1) (lt_of_not_ge h12)).2
        rw [hprev, erAlpha2Star_def, erEps_def]; norm_num

/-- Monotone lower-envelope sequence $\alpha_1^{(t)}$ starting at $0$ on $[0, n^{1.1}]$, jumping
to $n / (16 \eta \log n)^{n - 1}$ on $(n^{1.1}, n^{1.2}]$, and growing by $1 + \varepsilon$ up
to $\alpha_1^* = 1 / 500$ before $n^2 - n$. -/
noncomputable def alpha1Seq (η : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) then 0
    else if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) then
      (n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1)
    else if t + 1 < n ^ 2 - n ∧ (1 + erEps) * alpha1Seq η n t ≤ erAlpha1Star then
      (1 + erEps) * alpha1Seq η n t
    else erAlpha1Star
/-- Evaluation of `alpha1Seq` at $t = 0$. -/
theorem alpha1Seq_zero (η : ℝ) (n : ℕ) : alpha1Seq η n 0 = 0 := by rfl
/-- Recursive evaluation of `alpha1Seq` at $t + 1$. -/
theorem alpha1Seq_succ (η : ℝ) (n t : ℕ) :
    alpha1Seq η n (t + 1) =
      if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) then 0
      else if ((t + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) then
        (n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1)
      else if t + 1 < n ^ 2 - n ∧ (1 + erEps) * alpha1Seq η n t ≤ erAlpha1Star then
        (1 + erEps) * alpha1Seq η n t
      else erAlpha1Star := by rfl

/-- On the initial plateau $t \le n^{1.1}$, $\alpha_1^{(t)} = 0$. -/
theorem alpha1Seq_eq_zero_of_le (η : ℝ) (n t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)) :
    alpha1Seq η n t = 0 := by
  cases t with | zero => exact alpha1Seq_zero η n | succ t => rw [alpha1Seq_succ, ite_eq_left ht]

/-- On $n^{1.1} < t \le n^{1.2}$, $\alpha_1^{(t)} = n / (16 \eta \log n)^{n - 1}$. -/
theorem alpha1Seq_eq_base_of_mem (η : ℝ) (n t : ℕ) (hlo : (n : ℝ) ^ (11 / 10 : ℝ) < (t : ℝ))
    (hhi : (t : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ)) :
    alpha1Seq η n t = (n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1) := by
  cases t with
  | zero =>
    exfalso; have : (0 : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) := by positivity
    simp only [Nat.cast_zero] at hlo; linarith
  | succ t => rw [alpha1Seq_succ, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

private lemma sq_le_two_pow_of_ge_four : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * k + 1 ≤ k ^ 2 :=
      calc 2 * k + 1 ≤ 4 * k := by omega
        _ ≤ k * k := Nat.mul_le_mul_right k hk
        _ = k ^ 2 := (sq k).symm
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 * k ^ 2 := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma two_pow_le_one_add_inv_pow {m r s : ℕ} (hm : 0 < m) (h : m * r ≤ s) :
    (2 : ℝ) ^ r ≤ (1 + 1 / (m : ℝ)) ^ s := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have h1 : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
    rw [show (2 : ℝ) = 1 + (m : ℝ) * (1 / (m : ℝ)) by field_simp [hm']; ring]
    exact one_add_mul_le_pow (by linarith) m
  calc (2 : ℝ) ^ r ≤ ((1 + 1 / (m : ℝ)) ^ m) ^ r := pow_le_pow_left₀ zero_le_two h1 r
    _ = (1 + 1 / (m : ℝ)) ^ (m * r) := (pow_mul _ _ _).symm
    _ ≤ (1 + 1 / (m : ℝ)) ^ s := pow_le_pow_right₀ (by linarith) h

private lemma alpha1Base_bounds {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ 16 * η * Real.log (n : ℝ) ∧
      0 < (n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1) ∧
      (n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1) ≤ erAlpha1Star := by
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 2 / (16 * η) ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) (2 / (16 * η))
  filter_upwards [hlog_ev, eventually_ge_atTop (1002 : ℕ)] with n hlog hn
  have hbase : 2 ≤ 16 * η * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 16 * η)
    have hsimp : 16 * η * (2 / (16 * η)) = 2 := by field_simp [hη.ne']
    linarith
  have hpow_ge : (2 : ℝ) ^ (n - 1) ≤ (16 * η * Real.log (n : ℝ)) ^ (n - 1) :=
    pow_le_pow_left₀ zero_le_two hbase (n - 1)
  have h500 : (500 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have hsq : 500 * n ≤ (n - 1) ^ 2 :=
      calc 500 * n ≤ 501 * (n - 1) := by omega
        _ ≤ (n - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
        _ = (n - 1) ^ 2 := (sq _).symm
    exact_mod_cast hsq.trans (sq_le_two_pow_of_ge_four (n - 1) (by omega))
  have hden_pos : 0 < (16 * η * Real.log (n : ℝ)) ^ (n - 1) := by positivity
  refine ⟨hbase, div_pos (by exact_mod_cast (by omega : 0 < n)) hden_pos, ?_⟩
  rw [erAlpha1Star_def, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 500)]; linarith

/-- For $\eta > 0$ and all sufficiently large $n$, $\alpha_1^{(t)} \ge 0$ for all $t$. -/
theorem alpha1Seq_nonneg {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, 0 ≤ alpha1Seq η n t := by
  filter_upwards [alpha1Base_bounds hη] with n ⟨_, hb_pos, _⟩ t
  induction t with
  | zero => rw [alpha1Seq_zero]
  | succ t ih =>
    rw [alpha1Seq_succ]; split_ifs
    exacts [le_rfl, hb_pos.le, mul_nonneg (by rw [erEps_def]; norm_num) ih,
      by rw [erAlpha1Star_def]; norm_num]

/-- For $\eta > 0$ and all sufficiently large $n$, $\alpha_1^{(t)} \le \alpha_1^*$ for all $t$. -/
theorem alpha1Seq_le_star {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, alpha1Seq η n t ≤ erAlpha1Star := by
  filter_upwards [alpha1Base_bounds hη] with n ⟨_, _, hb_le⟩ t
  cases t with
  | zero => rw [alpha1Seq_zero, erAlpha1Star_def]; norm_num
  | succ t =>
    rw [alpha1Seq_succ]; split_ifs with h1 h2 h3
    exacts [by rw [erAlpha1Star_def]; norm_num, hb_le, h3.2, le_rfl]

/-- For $\eta > 0$ and all sufficiently large $n$, `alpha1Seq η n` is monotone. -/
theorem alpha1Seq_monotone {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, Monotone (alpha1Seq η n) := by
  filter_upwards [alpha1Base_bounds hη, alpha1Seq_nonneg hη, alpha1Seq_le_star hη]
    with n ⟨_, hb_pos, _⟩ hnn hle
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [alpha1Seq_succ]; split_ifs with h1 h2 h3
  · rw [alpha1Seq_eq_zero_of_le η n t
      ((by exact_mod_cast Nat.le_succ t : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ)).trans h1)]
  · by_cases ht11 : (t : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)
    · rw [alpha1Seq_eq_zero_of_le η n t ht11]; exact hb_pos.le
    · rw [alpha1Seq_eq_base_of_mem η n t (lt_of_not_ge ht11)
        ((by exact_mod_cast Nat.le_succ t : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ)).trans h2)]
  · have := hnn t; rw [erEps_def]; linarith
  · exact hle t

/-- For $\eta > 0$ and all sufficiently large $n$, `alpha1Seq η n` reaches $\alpha_1^*$ before
$n^2 - n$, so $\alpha_1^{(t)} = \alpha_1^{(t - 1)} = \alpha_1^*$ for all $t \ge n^2 - n$. -/
theorem alpha1Seq_eq_star_of_ge {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, n ^ 2 - n ≤ t →
      alpha1Seq η n t = erAlpha1Star ∧ alpha1Seq η n (t - 1) = erAlpha1Star := by
  have hrpow1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hrpow8 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (8 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 10)).comp tendsto_natCast_atTop_atTop
  have hlin_ev : ∀ᶠ n : ℕ in atTop, 16 * η * (n : ℝ) ≤ ((n / 40000 : ℕ) : ℝ) ^ 2 := by
    filter_upwards [(tendsto_atTop.mp tendsto_natCast_atTop_atTop) (16 * η * 6400000000),
      eventually_ge_atTop (80000 : ℕ)] with n hbig hn
    have hdivr : (n : ℝ) ≤ 40000 * ((n / 40000 : ℕ) : ℝ) + 40000 := by
      exact_mod_cast (by omega : n ≤ 40000 * (n / 40000) + 40000)
    have hnr : (80000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq1 : ((n : ℝ) / 80000) ^ 2 ≤ ((n / 40000 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hm := mul_le_mul_of_nonneg_right hbig (by linarith : (0 : ℝ) ≤ (n : ℝ))
    exact (by linarith : 16 * η * (n : ℝ) ≤ ((n : ℝ) / 80000) ^ 2).trans hsq1
  filter_upwards [alpha1Base_bounds hη, alpha1Seq_monotone hη, alpha1Seq_le_star hη,
    (tendsto_atTop.mp hrpow1) 3, (tendsto_atTop.mp hrpow8) 4, hlin_ev,
    eventually_ge_atTop (200000 : ℕ)] with n ⟨hbase, _, _⟩ hmono hle hn3 hn4 hlin hn_big
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnr : (200000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have h12 : (n : ℝ) ^ (12 / 10 : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have hmul : (n : ℝ) ^ (12 / 10 : ℝ) * (n : ℝ) ^ (8 / 10 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnpos, show (12 / 10 : ℝ) + 8 / 10 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    have h4m := mul_le_mul_of_nonneg_left hn4 (by positivity : 0 ≤ (n : ℝ) ^ (12 / 10 : ℝ))
    linarith
  have hn_sq4 : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ (n : ℝ)) hnpos.le; linarith
  let t₁ : ℕ := ⌊(n : ℝ) ^ (12 / 10 : ℝ)⌋₊; let t₂ : ℕ := n ^ 2 - n - 1
  obtain ⟨hp11, hp12⟩ := rpow_eleven_twelve_split hnpos
  have ht1_gt11 : (n : ℝ) ^ (11 / 10 : ℝ) < (t₁ : ℝ) := by
    have hq : (3 : ℝ) * 2 ≤ (n : ℝ) ^ (1 / 10 : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) - 1) :=
      mul_le_mul hn3 (by linarith) (by norm_num) (by linarith)
    have hm := mul_le_mul_of_nonneg_left (by linarith : (6 : ℝ) ≤
      ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 - (n : ℝ) ^ (1 / 10 : ℝ)) hnpos.le
    have hfl : (n : ℝ) ^ (12 / 10 : ℝ) < (t₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hp12] at hfl; rw [hp11]; linarith
  have ht1_le12 : (t₁ : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) := Nat.floor_le (by positivity)
  have ht2r : (t₂ : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) - 1 := by
    have hnsq : n + 1 ≤ n ^ 2 :=
      ((by omega : n + 1 ≤ 2 * n).trans (Nat.mul_le_mul_right n (by omega))).trans_eq (sq n).symm
    dsimp only [t₂]
    rw [Nat.cast_sub (by omega : 1 ≤ n ^ 2 - n), Nat.cast_sub (by omega : n ≤ n ^ 2)]
    push_cast; ring
  have ht1_le_t2 : t₁ ≤ t₂ := by exact_mod_cast (by linarith : (t₁ : ℝ) ≤ (t₂ : ℝ))
  have hstar_t2 : alpha1Seq η n t₂ = erAlpha1Star := by
    refine le_antisymm (hle t₂) ?_
    by_contra hlt; push Not at hlt
    have hgeom : ∀ j ≤ t₂ - t₁, alpha1Seq η n (t₁ + j) =
        (1 + erEps) ^ j * ((n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1)) := by
      intro j hj; induction j with
      | zero => simpa using alpha1Seq_eq_base_of_mem η n t₁ ht1_gt11 ht1_le12
      | succ j ih =>
        have hcur : alpha1Seq η n ((t₁ + j) + 1) < erAlpha1Star :=
          (hmono (by omega : (t₁ + j) + 1 ≤ t₂)).trans_lt hlt
        have hgt12 : (n : ℝ) ^ (12 / 10 : ℝ) < (((t₁ + j) + 1 : ℕ) : ℝ) := by
          have hfl : (n : ℝ) ^ (12 / 10 : ℝ) < (t₁ : ℝ) + 1 := Nat.lt_floor_add_one _
          push_cast; linarith
        rw [← Nat.add_assoc]; rw [alpha1Seq_succ,
          ite_eq_right (not_le.mpr (ht1_gt11.trans (ht1_le12.trans_lt hgt12))),
          ite_eq_right (not_le.mpr hgt12)] at hcur ⊢
        split_ifs at hcur ⊢
        · rw [ih (by omega), pow_succ']; ring
        · exact (lt_irrefl _ hcur).elim
    have hval := hgeom (t₂ - t₁) le_rfl; rw [Nat.add_sub_of_le ht1_le_t2] at hval
    let k : ℕ := n / 40000
    have hsteps : 10000 * (n * k) ≤ t₂ - t₁ := by
      have h4 : (4 : ℝ) * ((10000 * (n * k) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast ((by ring : 4 * (10000 * (n * k)) = n * (4 * (10000 * k))).trans_le
          ((Nat.mul_le_mul_left n (by dsimp only [k]; omega)).trans_eq (by ring : n * n = n ^ 2)))
      exact_mod_cast (by rw [Nat.cast_sub ht1_le_t2]; linarith :
        ((10000 * (n * k) : ℕ) : ℝ) ≤ ((t₂ - t₁ : ℕ) : ℝ))
    have hpow_ge : ((2 : ℝ) ^ k) ^ n ≤ (1 + erEps) ^ (t₂ - t₁) := by
      rw [← pow_mul, mul_comm k n, erEps_def]
      simpa [show ((10000 : ℕ) : ℝ) = (10000 : ℝ) by norm_num] using
        two_pow_le_one_add_inv_pow (m := 10000) (by norm_num) hsteps
    have h2k_ge : 16 * η * (n : ℝ) ≤ (2 : ℝ) ^ k :=
      hlin.trans (by exact_mod_cast sq_le_two_pow_of_ge_four k (by dsimp only [k]; omega))
    have hden_le : (16 * η * Real.log (n : ℝ)) ^ (n - 1) ≤ ((2 : ℝ) ^ k) ^ n := by
      have hprod_le : 16 * η * Real.log (n : ℝ) ≤ 16 * η * (n : ℝ) :=
        mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hnpos).trans (by linarith))
          (by positivity : (0 : ℝ) ≤ 16 * η)
      exact ((pow_le_pow_left₀ (by linarith) hprod_le (n - 1)).trans
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 16 * η * (n : ℝ)) (Nat.sub_le n 1))).trans
        (pow_le_pow_left₀ (by positivity) h2k_ge n)
    have hbig : (n : ℝ) ≤ alpha1Seq η n t₂ := by
      rw [hval, mul_div_assoc', le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hden_le.trans hpow_ge) hnpos.le).trans_eq (mul_comm _ _)
    rw [erAlpha1Star_def] at hlt; linarith
  intro t ht
  exact ⟨le_antisymm (hle t) (hstar_t2 ▸ hmono (by dsimp only [t₂]; omega)),
    le_antisymm (hle (t - 1)) (hstar_t2 ▸ hmono (by dsimp only [t₂]; omega))⟩

/-- For $\eta > 0$, all sufficiently large $n$, and every $t > n^{1.2}$,
$\alpha_1^{(t)} \le (1 + \varepsilon) \alpha_1^{(t - 1)}$. -/
theorem alpha1Seq_step_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ) →
      alpha1Seq η n t ≤ (1 + erEps) * alpha1Seq η n (t - 1) := by
  filter_upwards [alpha1Seq_eq_star_of_ge hη, eventually_ge_atTop (2 : ℕ)] with n hge hn2 t ht
  cases t with
  | zero =>
    exfalso; have : (0 : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) := by positivity
    simp only [Nat.cast_zero] at ht; linarith
  | succ k =>
    rw [Nat.add_sub_cancel]
    have h11 : (n : ℝ) ^ (11 / 10 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by norm_num)).trans_lt ht
    rw [alpha1Seq_succ, ite_eq_right (not_le.mpr h11), ite_eq_right (not_le.mpr ht)]
    split_ifs with hcond
    · exact le_rfl
    · by_cases hlt : k + 1 < n ^ 2 - n
      · exact (lt_of_not_ge fun hc ↦ hcond ⟨hlt, hc⟩).le
      · have hprev : alpha1Seq η n k = erAlpha1Star := by
          simpa using (hge (k + 1) (le_of_not_gt hlt)).2
        rw [hprev, erAlpha1Star_def, erEps_def]; norm_num

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : (G.neighborSet x).ncard = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

/-- Upper target-distribution event $F_{u,t} = \{\forall x, \pi_t(x) \le \alpha_2^{(t)} / n\}$. -/
def eventFu (n t : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  {ω | ∀ x : Fin n, erTargetDist n ω (t : ℤ) x ≤ alpha2Seq n t / (n : ℝ)}
/-- Definitional unfolding of `eventFu`. -/
theorem eventFu_def (n t : ℕ) :
    eventFu n t = {ω | ∀ x : Fin n, erTargetDist n ω (t : ℤ) x ≤ alpha2Seq n t / (n : ℝ)} := by rfl
/-- Membership characterization of `eventFu`. -/
theorem mem_eventFu_iff {n t : ℕ} {ω : ℤ → SimpleGraph (Fin n)} :
    ω ∈ eventFu n t ↔ ∀ x : Fin n, erTargetDist n ω (t : ℤ) x ≤ alpha2Seq n t / (n : ℝ) := by
  exact Iff.rfl

/-- Lower target-distribution event $F_{l,t} = \{\forall x, \alpha_1^{(t)} / n \le \pi_t(x)\}$. -/
def eventFl (η : ℝ) (n t : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  {ω | ∀ x : Fin n, alpha1Seq η n t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x}
/-- Definitional unfolding of `eventFl`. -/
theorem eventFl_def (η : ℝ) (n t : ℕ) :
    eventFl η n t = {ω | ∀ x : Fin n, alpha1Seq η n t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x} := by
  rfl
/-- Membership characterization of `eventFl`. -/
theorem mem_eventFl_iff {η : ℝ} {n t : ℕ} {ω : ℤ → SimpleGraph (Fin n)} :
    ω ∈ eventFl η n t ↔ ∀ x : Fin n, alpha1Seq η n t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x := by
  exact Iff.rfl

/-- Two-sided target-distribution event $F_t = F_{u,t} \cap F_{l,t}$. -/
def eventF (η : ℝ) (n t : ℕ) : Set (ℤ → SimpleGraph (Fin n)) := eventFu n t ∩ eventFl η n t
/-- Definitional unfolding of `eventF`. -/
theorem eventF_def (η : ℝ) (n t : ℕ) : eventF η n t = eventFu n t ∩ eventFl η n t := by rfl
/-- Membership characterization of `eventF`. -/
theorem mem_eventF_iff {η : ℝ} {n t : ℕ} {ω : ℤ → SimpleGraph (Fin n)} :
    ω ∈ eventF η n t ↔ ω ∈ eventFu n t ∧ ω ∈ eventFl η n t := by exact Iff.rfl

/-- Degree-regularity event $D_t = \{ \forall x,\; \deg_t(x) \in [c_1 \log n, c_2 \log n] \}$. -/
def eventD (η : ℝ) (n : ℕ) (t : ℤ) : Set (ℤ → SimpleGraph (Fin n)) :=
  {ω | ∀ x : Fin n, erC1 η * Real.log (n : ℝ) ≤ (((ω t).neighborSet x).ncard : ℝ) ∧
      (((ω t).neighborSet x).ncard : ℝ) ≤ erC2 η * Real.log (n : ℝ)}
/-- Definitional unfolding of `eventD`. -/
theorem eventD_def (η : ℝ) (n : ℕ) (t : ℤ) :
    eventD η n t = {ω | ∀ x : Fin n,
      erC1 η * Real.log (n : ℝ) ≤ (((ω t).neighborSet x).ncard : ℝ) ∧
        (((ω t).neighborSet x).ncard : ℝ) ≤ erC2 η * Real.log (n : ℝ)} := by rfl
/-- Membership characterization of `eventD` in terms of `SimpleGraph.degree`. -/
theorem mem_eventD_iff {η : ℝ} {n : ℕ} {t : ℤ} {ω : ℤ → SimpleGraph (Fin n)}
    [DecidableRel (ω t).Adj] :
    ω ∈ eventD η n t ↔ ∀ x : Fin n, erC1 η * Real.log (n : ℝ) ≤ ((ω t).degree x : ℝ) ∧
        ((ω t).degree x : ℝ) ≤ erC2 η * Real.log (n : ℝ) := by
  simp_rw [eventD_def, Set.mem_ofPred_eq, ncard_neighborSet_eq_degree]

/-- Connectivity event $C_t = \{ \forall 0 \le k < t,\; G_k \text{ is connected} \}$. -/
def eventC (n t : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  {ω | ∀ k : ℕ, k < t → (ω (k : ℤ)).Connected}
/-- Definitional unfolding of `eventC`. -/
theorem eventC_def (n t : ℕ) :
    eventC n t = {ω | ∀ k : ℕ, k < t → (ω (k : ℤ)).Connected} := by rfl
/-- Membership characterization of `eventC`. -/
theorem mem_eventC_iff {n t : ℕ} {ω : ℤ → SimpleGraph (Fin n)} :
    ω ∈ eventC n t ↔ ∀ k : ℕ, k < t → (ω (k : ℤ)).Connected := by exact Iff.rfl

/-- Upper degree-cap event $\{ \forall x,\; \deg_t(x) \le c \log n \}$. -/
def degreeUpperEvent (c : ℝ) (n : ℕ) (t : ℤ) : Set (ℤ → SimpleGraph (Fin n)) :=
  {ω | ∀ x : Fin n, (((ω t).neighborSet x).ncard : ℝ) ≤ c * Real.log (n : ℝ)}
/-- Definitional unfolding of `degreeUpperEvent`. -/
theorem degreeUpperEvent_def (c : ℝ) (n : ℕ) (t : ℤ) :
    degreeUpperEvent c n t =
      {ω | ∀ x : Fin n, (((ω t).neighborSet x).ncard : ℝ) ≤ c * Real.log (n : ℝ)} := by rfl
/-- Membership characterization of `degreeUpperEvent` in terms of `SimpleGraph.degree`. -/
theorem mem_degreeUpperEvent_iff {c : ℝ} {n : ℕ} {t : ℤ} {ω : ℤ → SimpleGraph (Fin n)}
    [DecidableRel (ω t).Adj] :
    ω ∈ degreeUpperEvent c n t ↔ ∀ x : Fin n, ((ω t).degree x : ℝ) ≤ c * Real.log (n : ℝ) := by
  simp_rw [degreeUpperEvent_def, Set.mem_ofPred_eq, ncard_neighborSet_eq_degree]

/-- `eventFu n t` is measurable. -/
theorem measurableSet_eventFu (n t : ℕ) : MeasurableSet (eventFu n t) := by
  rw [show eventFu n t = ⋂ x : Fin n,
    (fun ω ↦ erTargetDist n ω (t : ℤ) x) ⁻¹' Set.Iic (alpha2Seq n t / (n : ℝ)) by
      ext ω; simp [eventFu_def]]
  exact MeasurableSet.iInter fun x ↦ measurableSet_Iic.preimage (measurable_erTargetDist n t x)

/-- `eventFl η n t` is measurable. -/
theorem measurableSet_eventFl (η : ℝ) (n t : ℕ) : MeasurableSet (eventFl η n t) := by
  rw [show eventFl η n t = ⋂ x : Fin n,
    (fun ω ↦ erTargetDist n ω (t : ℤ) x) ⁻¹' Set.Ici (alpha1Seq η n t / (n : ℝ)) by
      ext ω; simp [eventFl_def]]
  exact MeasurableSet.iInter fun x ↦ measurableSet_Ici.preimage (measurable_erTargetDist n t x)

/-- `eventF η n t` is measurable. -/
theorem measurableSet_eventF (η : ℝ) (n t : ℕ) : MeasurableSet (eventF η n t) :=
  (measurableSet_eventFu n t).inter (measurableSet_eventFl η n t)

/-- `eventD η n t` is measurable. -/
theorem measurableSet_eventD (η : ℝ) (n : ℕ) (t : ℤ) : MeasurableSet (eventD η n t) := by
  rw [show eventD η n t = (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) ⁻¹'
    {G : SimpleGraph (Fin n) | ∀ x : Fin n,
      erC1 η * Real.log (n : ℝ) ≤ ((G.neighborSet x).ncard : ℝ) ∧
        ((G.neighborSet x).ncard : ℝ) ≤ erC2 η * Real.log (n : ℝ)} by ext ω; rfl]
  exact (Set.toFinite _).measurableSet.preimage (measurable_pi_apply t)

/-- `eventC n t` is measurable. -/
theorem measurableSet_eventC (n t : ℕ) : MeasurableSet (eventC n t) := by
  rw [show eventC n t = ⋂ k ∈ Finset.range t, (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (k : ℤ)) ⁻¹'
    {G : SimpleGraph (Fin n) | G.Connected} by ext ω; simp [eventC_def]]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    (Set.toFinite _).measurableSet.preimage (measurable_pi_apply (k : ℤ))

/-- `degreeUpperEvent c n t` is measurable. -/
theorem measurableSet_degreeUpperEvent (c : ℝ) (n : ℕ) (t : ℤ) :
    MeasurableSet (degreeUpperEvent c n t) := by
  rw [show degreeUpperEvent c n t = (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) ⁻¹'
    {G : SimpleGraph (Fin n) | ∀ x : Fin n, ((G.neighborSet x).ncard : ℝ) ≤ c * Real.log (n : ℝ)}
    by ext ω; rfl]
  exact (Set.toFinite _).measurableSet.preimage (measurable_pi_apply t)

end SequencesAndEvents

/-! ### 6. Quantitative Degree and Connectivity Concentration Bounds -/

section ConcentrationBounds

private lemma erEdgeProb_mul_card_sub_one {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n ∧
      (erEdgeProb η n : ℝ) * ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) = η * Real.log (n : ℝ) := by
  filter_upwards [erEdgeProb_eq_of_large hη, eventually_ge_atTop (2 : ℕ)] with n hp hn2
  refine ⟨hn2, ?_⟩
  rw [hp, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  field_simp [show ((n : ℝ) - 1) ≠ 0 by linarith]

/-- Bennett-rate upper degree tail bound for `G(Fin n, erEdgeProb η n)`: for $c > \eta > 0$ and all
sufficiently large $n$, every vertex $x$ satisfies
$\mathbf{P}(\deg(x) \ge c \log n) \le n^{-\eta \, \mathrm{bennettRate}(c/\eta - 1)}$. -/
theorem binomialRandom_real_degree_ge_le {η c : ℝ} (hη : 0 < η) (hc : η < c) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x : Fin n,
      (G(Fin n, erEdgeProb η n)).real
        {G : SimpleGraph (Fin n) | c * Real.log (n : ℝ) ≤ ((G.neighborSet x).ncard : ℝ)} ≤
        (n : ℝ) ^ (-η * bennettRate (c / η - 1)) := by
  classical
  filter_upwards [erEdgeProb_mul_card_sub_one hη] with n ⟨hn2, hmean⟩ x
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ : 0 ≤ c / η - 1 := by rw [sub_nonneg, one_le_div hη]; exact hc.le
  have hthresh : (1 + (c / η - 1)) *
      ((erEdgeProb η n : ℝ) * ((Fintype.card (Fin n) - 1 : ℕ) : ℝ)) = c * Real.log (n : ℝ) := by
    rw [hmean]; field_simp [hη.ne']; ring
  have heq : {G : SimpleGraph (Fin n) | c * Real.log (n : ℝ) ≤ ((G.neighborSet x).ncard : ℝ)} =
      (fun G : SimpleGraph (Fin n) ↦ G.degree x) ⁻¹'
        {k : ℕ | (1 + (c / η - 1)) *
          ((erEdgeProb η n : ℝ) * ((Fintype.card (Fin n) - 1 : ℕ) : ℝ)) ≤ (k : ℝ)} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ncard_neighborSet_eq_degree, hthresh]
  rw [heq, ← map_measureReal_apply (measurable_of_fintype_simpleGraph _) MeasurableSet.of_discrete,
    (hasLaw_degree_binomialRandom (V := Fin n) x (erEdgeProb η n)).map_eq]
  refine (binomial_real_ge_one_add_mul_le_exp_bennettRate (Fintype.card (Fin n) - 1)
    (erEdgeProb η n) hδ).trans_eq ?_
  rw [hmean, Real.rpow_def_of_pos hnpos]; congr 1; ring

/-- Bennett-rate lower degree tail bound for `G(Fin n, erEdgeProb η n)`: for $0 < c < \eta$ and all
sufficiently large $n$, every vertex $x$ satisfies
$\mathbf{P}(\deg(x) \le c \log n) \le n^{-\eta \, \mathrm{bennettRate}(-(1 - c/\eta))}$. -/
theorem binomialRandom_real_degree_le_le {η c : ℝ} (hc0 : 0 < c) (hcη : c < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x : Fin n,
      (G(Fin n, erEdgeProb η n)).real
        {G : SimpleGraph (Fin n) | ((G.neighborSet x).ncard : ℝ) ≤ c * Real.log (n : ℝ)} ≤
        (n : ℝ) ^ (-η * bennettRate (-(1 - c / η))) := by
  classical
  have hη : 0 < η := hc0.trans hcη
  filter_upwards [erEdgeProb_mul_card_sub_one hη] with n ⟨hn2, hmean⟩ x
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ0 : 0 ≤ 1 - c / η := by rw [sub_nonneg, div_le_one hη]; exact hcη.le
  have hδ1 : 1 - c / η < 1 := by linarith [div_pos hc0 hη]
  have hthresh : (1 - (1 - c / η)) *
      ((erEdgeProb η n : ℝ) * ((Fintype.card (Fin n) - 1 : ℕ) : ℝ)) = c * Real.log (n : ℝ) := by
    rw [hmean]; field_simp [hη.ne']; ring
  have heq : {G : SimpleGraph (Fin n) | ((G.neighborSet x).ncard : ℝ) ≤ c * Real.log (n : ℝ)} =
      (fun G : SimpleGraph (Fin n) ↦ G.degree x) ⁻¹'
        {k : ℕ | (k : ℝ) ≤ (1 - (1 - c / η)) *
          ((erEdgeProb η n : ℝ) * ((Fintype.card (Fin n) - 1 : ℕ) : ℝ))} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ncard_neighborSet_eq_degree, hthresh]
  rw [heq, ← map_measureReal_apply (measurable_of_fintype_simpleGraph _) MeasurableSet.of_discrete,
    (hasLaw_degree_binomialRandom (V := Fin n) x (erEdgeProb η n)).map_eq]
  refine (binomial_real_le_one_sub_mul_le_exp_bennettRate (Fintype.card (Fin n) - 1)
    (erEdgeProb η n) hδ0 hδ1).trans_eq ?_
  rw [hmean, Real.rpow_def_of_pos hnpos]; congr 1; ring

/-- Union-bound upper degree concentration: for $c > \eta > 0$ and all sufficiently large $n$,
$\mathbf{P}(\exists x,\; \deg_t(x) > c \log n) \le n^{1 - \eta \, \mathrm{bennettRate}(c/\eta - 1)}$
uniformly in $t \in \mathbb{Z}$. -/
theorem degreeUpperEvent_compl_le {η c : ℝ} (hη : 0 < η) (hc : η < c) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℤ,
      (dynamicERMeasure η n).real (degreeUpperEvent c n t)ᶜ ≤
        (n : ℝ) ^ (1 - η * bennettRate (c / η - 1)) := by
  filter_upwards [binomialRandom_real_degree_ge_le hη hc, eventually_ge_atTop (1 : ℕ)]
    with n hdeg hn1 t
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let B : Set (SimpleGraph (Fin n)) := ⋃ x ∈ (Finset.univ : Finset (Fin n)),
    {G : SimpleGraph (Fin n) | c * Real.log (n : ℝ) ≤ ((G.neighborSet x).ncard : ℝ)}
  have hsub : (degreeUpperEvent c n t)ᶜ ⊆ (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) ⁻¹' B := by
    intro ω hω
    simp only [Set.mem_compl_iff, degreeUpperEvent_def, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx⟩ := hω; exact Set.mem_preimage.mpr (Set.mem_biUnion (Finset.mem_univ x) hx.le)
  have hmp := measurePreserving_eval_dynamicERMeasure η n t
  calc (dynamicERMeasure η n).real (degreeUpperEvent c n t)ᶜ
      ≤ (dynamicERMeasure η n).real ((fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) ⁻¹' B) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (G(Fin n, erEdgeProb η n)).real B := by
        rw [measureReal_def, hmp.measure_preimage (Set.toFinite B).measurableSet.nullMeasurableSet,
          ← measureReal_def]
    _ ≤ ∑ x : Fin n, (G(Fin n, erEdgeProb η n)).real
          {G : SimpleGraph (Fin n) | c * Real.log (n : ℝ) ≤ ((G.neighborSet x).ncard : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x : Fin n, (n : ℝ) ^ (-η * bennettRate (c / η - 1)) := Finset.sum_le_sum fun x _ ↦ hdeg x
    _ = (n : ℝ) * (n : ℝ) ^ (-η * bennettRate (c / η - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) ^ (1 - η * bennettRate (c / η - 1)) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hnpos]; congr 1; ring

/-- **Quantitative two-sided degree concentration**: for $\eta > 50$, there exists
$\rho > 2 + \beta$ such that for all sufficiently large $n$ and every $t \in \mathbb{Z}$,
$\mathbf{P}(D_t^c) \le n^{-\rho}$. -/
theorem degreeLemma {η : ℝ} (hη : 50 < η) :
    ∃ ρ > 2 + erBeta, ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℤ,
      (dynamicERMeasure η n).real (eventD η n t)ᶜ ≤ (n : ℝ) ^ (-ρ) := by
  refine ⟨3, by rw [erBeta_def]; norm_num, ?_⟩
  have hη0 : 0 < η := by linarith
  have hc1_pos : 0 < erC1 η := by rw [erC1_def]; positivity
  have hc1_lt : erC1 η < η := by rw [erC1_def]; linarith
  have hc2_gt : η < erC2 η := by rw [erC2_def]; linarith
  filter_upwards [binomialRandom_real_degree_ge_le hη0 hc2_gt,
    binomialRandom_real_degree_le_le hc1_pos hc1_lt, eventually_ge_atTop (2 : ℕ)]
    with n hup hlo hn2 t
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hrate_up : (5 : ℝ) ≤ η * bennettRate (erC2 η / η - 1) := by
    rw [show erC2 η / η - 1 = 1 by rw [erC2_def]; field_simp [hη0.ne']; norm_num]
    have hbr : (3 / 8 : ℝ) ≤ bennettRate 1 := by
      have h := bernstein_rate_le_bennettRate (by norm_num : (0 : ℝ) ≤ 1); linarith
    have hmul := mul_le_mul hη.le hbr (by norm_num) (by linarith); linarith
  have hrate_lo : (5 : ℝ) ≤ η * bennettRate (-(1 - erC1 η / η)) := by
    rw [show 1 - erC1 η / η = 10 / 21 by rw [erC1_def]; field_simp [hη0.ne']; norm_num]
    have hbr : (50 / 441 : ℝ) ≤ bennettRate (-(10 / 21 : ℝ)) := by
      have h := sq_div_two_le_bennettRate_neg (by norm_num : (0 : ℝ) ≤ 10 / 21) (by norm_num)
      linarith
    have hmul := mul_le_mul hη.le hbr (by norm_num) (by linarith); linarith
  let Blo : Set (SimpleGraph (Fin n)) := ⋃ x ∈ (Finset.univ : Finset (Fin n)),
    {G : SimpleGraph (Fin n) | ((G.neighborSet x).ncard : ℝ) ≤ erC1 η * Real.log (n : ℝ)}
  let Bup : Set (SimpleGraph (Fin n)) := ⋃ x ∈ (Finset.univ : Finset (Fin n)),
    {G : SimpleGraph (Fin n) | erC2 η * Real.log (n : ℝ) ≤ ((G.neighborSet x).ncard : ℝ)}
  have hsub : (eventD η n t)ᶜ ⊆ (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) ⁻¹' (Blo ∪ Bup) := by
    intro ω hω
    simp only [Set.mem_compl_iff, eventD_def, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_le] at hω
    obtain ⟨x, hx | hx⟩ := hω
    · exact Set.mem_preimage.mpr (Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_univ x) hx.le))
    · exact Set.mem_preimage.mpr (Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_univ x) hx.le))
  have hmp := measurePreserving_eval_dynamicERMeasure η n t
  have hbound : ∀ (E : Fin n → Set (SimpleGraph (Fin n))) (a : ℝ),
      (∀ x, (G(Fin n, erEdgeProb η n)).real (E x) ≤ (n : ℝ) ^ (-a)) → 5 ≤ a →
      (G(Fin n, erEdgeProb η n)).real (⋃ x ∈ (Finset.univ : Finset (Fin n)), E x) ≤
        (n : ℝ) ^ (-4 : ℝ) := fun E a hE ha ↦
    calc _ ≤ ∑ x : Fin n, (G(Fin n, erEdgeProb η n)).real (E x) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _x : Fin n, (n : ℝ) ^ (-a) := Finset.sum_le_sum fun x _ ↦ hE x
      _ = (n : ℝ) ^ (1 - a) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hnpos, ← sub_eq_add_neg]
      _ ≤ (n : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc (dynamicERMeasure η n).real (eventD η n t)ᶜ
      ≤ (dynamicERMeasure η n).real ((fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) ⁻¹' (Blo ∪ Bup)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (G(Fin n, erEdgeProb η n)).real (Blo ∪ Bup) := by
        rw [measureReal_def, hmp.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet,
          ← measureReal_def]
    _ ≤ (G(Fin n, erEdgeProb η n)).real Blo + (G(Fin n, erEdgeProb η n)).real Bup :=
        measureReal_union_le _ _
    _ ≤ (n : ℝ) ^ (-4 : ℝ) + (n : ℝ) ^ (-4 : ℝ) :=
        add_le_add (hbound _ _ (by simpa [neg_mul] using hlo) hrate_lo)
          (hbound _ _ (by simpa [neg_mul] using hup) hrate_up)
    _ = 2 * (n : ℝ) ^ (-4 : ℝ) := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) :=
        mul_le_mul_of_nonneg_right hn2r (Real.rpow_nonneg hnpos.le _)
    _ = (n : ℝ) ^ (-3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hnpos]; norm_num

/-- **Quantitative connectivity concentration**: for $\eta > 50$, all sufficiently large $n$, and
every $0 < t \le n^2$, $\mathbf{P}(C_t^c) \le \mathbf{P}(C_{n^2}^c) \le n^{-\eta / 2 + 4}$. -/
theorem connectedGraphLemma {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, 0 < t → t ≤ n ^ 2 →
      (dynamicERMeasure η n).real (eventC n t)ᶜ ≤
        (dynamicERMeasure η n).real (eventC n (n ^ 2))ᶜ ∧
      (dynamicERMeasure η n).real (eventC n (n ^ 2))ᶜ ≤ (n : ℝ) ^ (-η / 2 + 4) := by
  filter_upwards [erEdgeProb_mul_card_sub_one (by linarith : 0 < η)] with n ⟨hn2, hmean⟩ t _ ht_le
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨measureReal_mono (Set.compl_subset_compl.mpr fun ω hω k hk ↦
      hω k (lt_of_lt_of_le hk ht_le)) (measure_ne_top _ _), ?_⟩
  have hsingle : (G(Fin n, erEdgeProb η n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
      (n : ℝ) ^ (3 - η) := by
    have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn2
    have hpm : η * Real.log (Fintype.card (Fin n) : ℝ) ≤
        ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * (erEdgeProb η n : ℝ) := by
      rw [mul_comm ((Fintype.card (Fin n) - 1 : ℕ) : ℝ), hmean, Fintype.card_fin]
    simpa [Fintype.card_fin] using
      binomialRandom_real_not_connected_le_rpow hcard (by linarith : 4 ≤ η) hpm
  have hcompl_eq : (eventC n (n ^ 2))ᶜ = ⋃ k ∈ Finset.range (n ^ 2),
      (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (k : ℤ)) ⁻¹'
        {G : SimpleGraph (Fin n) | ¬ G.Connected} := by ext ω; simp [eventC_def]
  calc (dynamicERMeasure η n).real (eventC n (n ^ 2))ᶜ
      ≤ ∑ k ∈ Finset.range (n ^ 2), (dynamicERMeasure η n).real
          ((fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (k : ℤ)) ⁻¹'
            {G : SimpleGraph (Fin n) | ¬ G.Connected}) := by
        rw [hcompl_eq]; exact measureReal_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.range (n ^ 2),
          (G(Fin n, erEdgeProb η n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected} :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hmp := measurePreserving_eval_dynamicERMeasure η n (k : ℤ)
          rw [measureReal_def, hmp.measure_preimage
            (Set.toFinite _).measurableSet.nullMeasurableSet, ← measureReal_def]
    _ ≤ ((n ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (3 - η) :=
        (Finset.sum_le_sum fun _ _ ↦ hsingle).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    _ = (n : ℝ) ^ (5 - η) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos]
        congr 1; norm_num; ring
    _ ≤ (n : ℝ) ^ (-η / 2 + 4) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

end ConcentrationBounds

/-! ### 7. Coordinate-Splitting Fubini Factorization and Star-Edge MGF Identity -/

section FubiniAndStarMGF

private lemma measurable_uncurry_of_fintype_left {V α β : Type*} [Finite V]
    [MeasurableSpace α] [MeasurableSpace β]
    {H : SimpleGraph V → α → β} (hH : ∀ G, Measurable (H G)) :
    Measurable (Function.uncurry H) := by
  classical
  have : Fintype (SimpleGraph V) := Fintype.ofFinite _
  intro s hs
  rw [show Function.uncurry H ⁻¹' s =
    ⋃ G : SimpleGraph V, ({G} : Set (SimpleGraph V)) ×ˢ (H G ⁻¹' s) by ext ⟨G, ω⟩; simp]
  exact MeasurableSet.iUnion fun G ↦ (measurableSet_singleton G).prod (hH G hs)

/-- **Single-coordinate Fubini factorization for `dynamicERMeasure`**: if $H(G, \omega)$ does not
depend on coordinate $t$ in $\omega$ and is measurable and integrable in $\omega$ for each fixed
graph $G$, then $\mathbf{E}[H(\omega_t, \omega)] = \mathbf{E}[\mathbf{E}_{G \sim G(n, p_n)}
[H(G, \omega)]]$. -/
theorem dynamicERMeasure_split_coord_integral {η : ℝ} {n : ℕ} (t : ℤ)
    {H : SimpleGraph (Fin n) → (ℤ → SimpleGraph (Fin n)) → ℝ}
    (hH_indep : ∀ G ω₁ ω₂, (∀ s ≠ t, ω₁ s = ω₂ s) → H G ω₁ = H G ω₂)
    (hH_meas : ∀ G, Measurable (H G))
    (hH_int : ∀ G, Integrable (H G) (dynamicERMeasure η n)) :
    ∫ ω, H (ω t) ω ∂dynamicERMeasure η n =
      ∫ ω, (∫ G, H G ω ∂G(Fin n, erEdgeProb η n)) ∂dynamicERMeasure η n := by
  classical
  set μ := dynamicERMeasure η n; set ν := G(Fin n, erEdgeProb η n)
  let upd : (ℤ → SimpleGraph (Fin n)) → (ℤ → SimpleGraph (Fin n)) :=
    fun ω ↦ Function.update ω t ⊥
  have hm_upd : Measurable upd := measurable_pi_iff.mpr fun s ↦ by
    by_cases hst : s = t
    · subst hst; simp [upd, Function.update_self]
    · simpa [upd, Function.update_of_ne hst] using measurable_pi_apply s
  have hm_eval : Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) := measurable_pi_apply t
  let Φ : (ℤ → SimpleGraph (Fin n)) → SimpleGraph (Fin n) × (ℤ → SimpleGraph (Fin n)) :=
    fun ω ↦ (ω t, upd ω)
  have hind : IndepFun (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t) upd μ := by
    let S : Set ℤ := {t}; let T : Set ℤ := {t}ᶜ
    let φ : (↥S → SimpleGraph (Fin n)) → SimpleGraph (Fin n) := fun z ↦ z ⟨t, rfl⟩
    let ψ : (↥T → SimpleGraph (Fin n)) → (ℤ → SimpleGraph (Fin n)) :=
      fun z s ↦ if h : s = t then ⊥ else z ⟨s, h⟩
    have hm_ψ : Measurable ψ := measurable_pi_iff.mpr fun s ↦ by
      by_cases hst : s = t
      · simp only [ψ, dite_eq_left hst]; exact measurable_const
      · simp only [ψ, dite_eq_right hst]; exact measurable_pi_apply (⟨s, hst⟩ : ↥T)
    have hcomp2 : ψ ∘ T.domRestrict = upd := by
      ext ω s; by_cases hst : s = t
      · subst hst; simp [ψ, upd]
      · simp [ψ, upd, hst]
    have hcmp := (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ ν)
      (disjoint_compl_right : Disjoint S T)).comp (measurable_pi_apply (⟨t, rfl⟩ : ↥S)) hm_ψ
    change IndepFun (φ ∘ S.domRestrict) (ψ ∘ T.domRestrict) μ at hcmp
    rwa [show φ ∘ S.domRestrict = fun ω : ℤ → SimpleGraph (Fin n) ↦ ω t from rfl, hcomp2] at hcmp
  have hmap_Φ : μ.map Φ = ν.prod (μ.map upd) := by
    have hprod := hind.map_prod_eq_prod_map_map hm_eval.aemeasurable hm_upd.aemeasurable
    change μ.map Φ = (μ.map (fun ω ↦ ω t)).prod (μ.map upd) at hprod
    rwa [(measurePreserving_eval_dynamicERMeasure η n t).map_eq] at hprod
  have : IsProbabilityMeasure (μ.map upd) :=
    ⟨by rw [Measure.map_apply hm_upd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hm_unc : Measurable (Function.uncurry H) := measurable_uncurry_of_fintype_left hH_meas
  have hH_upd : ∀ G ω, H G (upd ω) = H G ω := fun G ω ↦
    hH_indep G (upd ω) ω fun s hst ↦ Function.update_of_ne hst ⊥ ω
  have hint_prod : Integrable (Function.uncurry H) (ν.prod (μ.map upd)) := by
    refine ⟨hm_unc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_unc.eNorm.aemeasurable]
    have hinner : ∀ G : SimpleGraph (Fin n),
        ∫⁻ ω', ‖H G ω'‖ₑ ∂(μ.map upd) = ∫⁻ ω, ‖H G ω‖ₑ ∂μ := fun G ↦ by
      rw [lintegral_map (hH_meas G).eNorm hm_upd]; simp_rw [hH_upd G]
    simp_rw [Function.uncurry_apply_pair, hinner]
    let f : SimpleGraph (Fin n) → ℝ≥0∞ := fun G ↦ ∫⁻ ω, ‖H G ω‖ₑ ∂μ
    have hM_lt : (Finset.univ : Finset (SimpleGraph (Fin n))).sup f < ⊤ :=
      (Finset.sup_lt_iff (by simp)).mpr fun G _ ↦ (hH_int G).2
    exact (lintegral_mono fun G ↦ Finset.le_sup (f := f) (Finset.mem_univ G)).trans_lt
      (by rwa [lintegral_const, measure_univ, mul_one])
  have hinner_meas : Measurable (fun ω' ↦ ∫ G, H G ω' ∂ν) := by
    rw [show (fun ω' ↦ ∫ G, H G ω' ∂ν) =
      fun ω' ↦ ∑ G : SimpleGraph (Fin n), ν.real {G} * H G ω' by
        ext ω'; exact integral_binomialRandom_eq_sum (erEdgeProb η n) (fun G ↦ H G ω')]
    exact Finset.measurable_sum Finset.univ fun G _ ↦ measurable_const.mul (hH_meas G)
  calc ∫ ω, H (ω t) ω ∂μ
      = ∫ ω, Function.uncurry H (Φ ω) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ (hH_upd (ω t) ω).symm)
    _ = ∫ p, Function.uncurry H p ∂(μ.map Φ) :=
        (integral_map (hm_eval.prodMk hm_upd).aemeasurable hm_unc.aestronglyMeasurable).symm
    _ = ∫ ω', (∫ G, H G ω' ∂ν) ∂(μ.map upd) := by rw [hmap_Φ]; exact integral_prod_symm _ hint_prod
    _ = ∫ ω, (∫ G, H G (upd ω) ∂ν) ∂μ :=
        integral_map hm_upd.aemeasurable hinner_meas.aestronglyMeasurable
    _ = ∫ ω, (∫ G, H G ω ∂ν) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by simp_rw [hH_upd])

private def starSubgraph {V : Type*} [DecidableEq V] (v : V) (s : Finset V) : SimpleGraph V :=
  fromEdgeSet ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))

private lemma edgeSet_starSubgraph {V : Type*} [DecidableEq V] (v : V) {s : Finset V}
    (hv : v ∉ s) :
    (starSubgraph v s).edgeSet =
      ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have hdisj : Disjoint ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))
      Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact hv ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw)
  rw [starSubgraph, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]

/-- **Weighted star-edge MGF identity under `G(V, p)`**: on any finite vertex type $V$, for any
vertex $x \in V$ and weight vector $w : V \to \mathbb{R}$,
$\mathbf{E}_{G(V, p)}[\exp(\sum_{y \ne x} w_y \mathbf{1}_{x \sim y})] =
\prod_{y \ne x} (1 - p + p e^{w_y})$. -/
theorem integral_exp_weighted_star_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (w : V → ℝ) (p : unitInterval) :
    ∫ G, Real.exp (∑ y ∈ Finset.univ.erase x, (G.neighborSet x).indicator w y) ∂G(V, p) =
      ∏ y ∈ Finset.univ.erase x, (1 - (p : ℝ) + (p : ℝ) * Real.exp (w y)) := by
  classical
  simp only [Set.indicator_apply, mem_neighborSet]
  let U : Finset V := Finset.univ.erase x
  have hncard : ∀ {s : Finset V}, x ∉ s → (starSubgraph x s).edgeSet.ncard = s.card := by
    intro s hx; rw [edgeSet_starSubgraph x hx, Set.ncard_coe_finset]
    exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hprob_nb : ∀ s ∈ U.powerset,
      (G(V, p)).real {G : SimpleGraph V | G.neighborFinset x = s} =
        (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (U \ s).card := fun s hs ↦ by
    have hxs : x ∉ s := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hs hx)).1 rfl
    have hxUs : x ∉ U \ s := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1 rfl
    have heq : {G : SimpleGraph V | G.neighborFinset x = s} =
        {G : SimpleGraph V |
          starSubgraph x s ≤ G ∧ Disjoint (starSubgraph x (U \ s)).edgeSet G.edgeSet} := by
      ext G
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_neighborFinset, ← edgeSet_subset_edgeSet,
        edgeSet_starSubgraph x hxs, edgeSet_starSubgraph x hxUs, Set.subset_def, Set.disjoint_left,
        Finset.mem_coe, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        mem_edgeSet]
      exact ⟨fun hG ↦ ⟨fun y hy ↦ (hG y).mpr hy, fun y hy hadj ↦ (Finset.mem_sdiff.mp hy).2
          ((hG y).mp hadj)⟩,
        fun ⟨hsub, hd⟩ y ↦ ⟨fun hadj ↦ by_contra fun hys ↦ hd y (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ y⟩, hys⟩) hadj,
          fun hys ↦ hsub y hys⟩⟩
    have hdisjH : Disjoint (starSubgraph x s).edgeSet (starSubgraph x (U \ s)).edgeSet := by
      rw [edgeSet_starSubgraph x hxs, edgeSet_starSubgraph x hxUs, Set.disjoint_left]
      rintro e he₁ he₂
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨w₂, hw₂, hsym⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_sdiff.mp hw₂).2 hw₁
      · exact hxs hw₁
    rw [heq, binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _) hdisjH,
      hncard hxs, hncard hxUs]
  have hval_nb : ∀ G : SimpleGraph V,
      Real.exp (∑ y ∈ U, if G.Adj x y then w y else 0) =
        ∏ y ∈ G.neighborFinset x, Real.exp (w y) := fun G ↦ by
    rw [← Finset.sum_filter,
      show U.filter (fun y ↦ G.Adj x y) = G.neighborFinset x by
        ext y; simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩, Real.exp_sum]
  rw [integral_binomialRandom_eq_sum]
  calc ∑ G : SimpleGraph V, (G(V, p)).real {G} * Real.exp (∑ y ∈ U, if G.Adj x y then w y else 0)
      = ∑ s ∈ U.powerset, ∑ G ∈ Finset.univ with G.neighborFinset x = s,
          (G(V, p)).real {G} * Real.exp (∑ y ∈ U, if G.Adj x y then w y else 0) :=
        (Finset.sum_fiberwise_of_maps_to (fun G _ ↦ Finset.mem_powerset.mpr fun y hy ↦
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset x y).mp hy)).symm,
            Finset.mem_univ y⟩) _).symm
    _ = ∑ s ∈ U.powerset,
          (G(V, p)).real {G : SimpleGraph V | G.neighborFinset x = s} *
            ∏ y ∈ s, Real.exp (w y) := Finset.sum_congr rfl fun s _ ↦ by
        rw [show ∑ G ∈ Finset.univ with G.neighborFinset x = s,
              (G(V, p)).real {G} * Real.exp (∑ y ∈ U, if G.Adj x y then w y else 0) =
            (∑ G ∈ Finset.univ with G.neighborFinset x = s, (G(V, p)).real {G}) *
              ∏ y ∈ s, Real.exp (w y) by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun G hG ↦ by rw [hval_nb G, (Finset.mem_filter.mp hG).2]]
        congr 1
        rw [show {G : SimpleGraph V | G.neighborFinset x = s} =
            ((Finset.univ.filter fun G : SimpleGraph V ↦ G.neighborFinset x = s :
              Finset (SimpleGraph V)) : Set (SimpleGraph V)) by ext G; simp,
          measureReal_def, ← sum_measure_singleton, ENNReal.toReal_sum fun G _ ↦ measure_ne_top _ _]
        rfl
    _ = ∑ s ∈ U.powerset,
          (∏ y ∈ s, ((p : ℝ) * Real.exp (w y))) * ∏ _y ∈ U \ s, (1 - (p : ℝ)) :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [hprob_nb s hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]; ring
    _ = ∏ y ∈ U, (1 - (p : ℝ) + (p : ℝ) * Real.exp (w y)) := by
        rw [← Finset.prod_add (fun y ↦ (p : ℝ) * Real.exp (w y)) (fun _ ↦ 1 - (p : ℝ)) U]
        exact Finset.prod_congr rfl fun _ _ ↦ by ring

end FubiniAndStarMGF

end

end Papers.arxiv_2309_14790
