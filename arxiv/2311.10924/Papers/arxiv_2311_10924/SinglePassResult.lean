module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.SinglePassStream
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.SinglePass
import Papers.arxiv_2311_10924.SinglePassCore
import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# Aspect-Ratio Grid Search (Lemma 4.9) and Result 1 (`result:semi-streaming`)

Formalizes Section 4.3 (`main.tex:617-637`) and Result 1 (`result:semi-streaming`,
`main.tex:198-201`) of `arXiv:2311.10924`, removing the assumption that `c_opt = |S*| / |T*|` is
known by running parallel copies of Algorithm 4 over the geometric grid `c_i = δ^i / n` on a
single shared pass over a uniform random edge stream.

## Main definitions

* `Papers.arxiv_2311_10924.cGrid`, `cGridCount`: geometric aspect-ratio grid
  `δ^i / n` for `0 ≤ i ≤ ⌈2 log_δ n⌉`.
* `Papers.arxiv_2311_10924.pmfPi`: independent product of a finite family of `PMF`s.
* `Papers.arxiv_2311_10924.algRandomGridStreamPMF`, `bestGridState`: single-pass parallel
  execution of Algorithm 4 across the entire aspect-ratio grid over one shared uniform random
  stream, plus pure 1-pass `argmax bestEst` selection (zero peeking at unseen edges).

## Main results

* `Papers.arxiv_2311_10924.exists_cGrid_approx`: every valid aspect ratio `a / b` (`1 ≤ a, b ≤ n`)
  lies within a multiplicative factor `δ` of some grid point `cGrid n δ i`.
* `Papers.arxiv_2311_10924.lemma_capprox`: Lemma 4.9 (`theorem:capprox`, `main.tex:624-637`).
* `Papers.arxiv_2311_10924.result_semi_streaming`: Result 1 (`result:semi-streaming`,
  `main.tex:198-201`), achieving a `(2 + ε)`-approximation in 1 pass over a randomized stream with
  total `O(n log³ n / ε⁴) = O(n poly(log(n) / ε))` memory and probability at least
  `1 - log_{1+ε} n / n²`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal

section GeometricGrid

/-- The `i`-th geometric aspect-ratio guess `δ^i / n` (`main.tex:622`). -/
@[expose] noncomputable def cGrid (n : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  δ ^ i / (n : ℝ)

/-- Number of geometric guesses `⌈2 log_δ n⌉ + 1` spanning `[1 / n, n]` (`main.tex:622`). -/
@[expose] noncomputable def cGridCount (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (2 * Real.logb δ (n : ℝ)) + 1

/-- `cGridCount n δ` is always positive. -/
theorem cGridCount_pos (n : ℕ) (δ : ℝ) : 0 < cGridCount n δ :=
  Nat.succ_pos _

/-- Every grid point `cGrid n δ i` is positive when `1 ≤ n` and `1 < δ`. -/
theorem cGrid_pos {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 1 < δ) (i : ℕ) :
    0 < cGrid n δ i := by
  unfold cGrid
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hδ' : 0 < δ := by linarith
  positivity

/-- Every ratio `a / b` with `1 ≤ a ≤ n` and `1 ≤ b ≤ n` lies within a multiplicative factor `δ`
of some grid point `cGrid n δ i` (`i < cGridCount n δ`). -/
theorem exists_cGrid_approx {n a b : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 1 < δ)
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ∃ i < cGridCount n δ,
      ((a : ℝ) / (b : ℝ)) / δ ≤ cGrid n δ i ∧ cGrid n δ i ≤ δ * ((a : ℝ) / (b : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb1
  have hδ_pos : 0 < δ := by linarith
  have hlogδ_pos : 0 < Real.log δ := Real.log_pos hδ
  set r : ℝ := (n : ℝ) * ((a : ℝ) / (b : ℝ))
  have hr_ge1 : 1 ≤ r := by
    dsimp only [r]
    have hbn' : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
    have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    rw [mul_div_assoc', one_le_div hb_pos]
    nlinarith
  have hr_le : r ≤ (n : ℝ) ^ 2 := by
    dsimp only [r]
    have han' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
    have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    rw [mul_div_assoc', div_le_iff₀ hb_pos]
    nlinarith
  have hlogr_nn : 0 ≤ Real.logb δ r := Real.logb_nonneg hδ hr_ge1
  have hlogr_le : Real.logb δ r ≤ 2 * Real.logb δ (n : ℝ) := by
    have h1 : Real.logb δ r ≤ Real.logb δ ((n : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le hδ (by linarith) hr_le
    have h2 : Real.logb δ ((n : ℝ) ^ 2) = 2 * Real.logb δ (n : ℝ) := by
      rw [Real.logb, Real.log_pow, Real.logb]; push_cast; ring
    linarith
  set i := Nat.floor (Real.logb δ r)
  have hi_lt_cnt : i < cGridCount n δ := by
    have hi_le : i ≤ Nat.ceil (2 * Real.logb δ (n : ℝ)) :=
      Nat.floor_le_of_le (hlogr_le.trans (Nat.le_ceil _))
    unfold cGridCount; omega
  have hi_le_log : (i : ℝ) ≤ Real.logb δ r := Nat.floor_le hlogr_nn
  have hlog_lt_i1 : Real.logb δ r < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_le : δ ^ i ≤ r := by
    rw [← Real.rpow_natCast δ i, ← Real.rpow_logb hδ_pos hδ.ne' (by linarith : 0 < r)]
    exact Real.rpow_le_rpow_of_exponent_le hδ.le hi_le_log
  have hr_le_pow1 : r ≤ δ * δ ^ i := by
    have h1 : r ≤ δ ^ ((i : ℝ) + 1) := by
      rw [← Real.rpow_logb hδ_pos hδ.ne' (by linarith : 0 < r)]
      exact Real.rpow_le_rpow_of_exponent_le hδ.le hlog_lt_i1.le
    rw [Real.rpow_add hδ_pos, Real.rpow_natCast, Real.rpow_one, mul_comm] at h1
    exact h1
  refine ⟨i, hi_lt_cnt, ?_, ?_⟩
  · unfold cGrid
    rw [div_le_div_iff₀ hδ_pos hn_pos]
    have h1 : (a : ℝ) / (b : ℝ) * (n : ℝ) = r := by dsimp only [r]; ring
    linarith
  · unfold cGrid
    rw [div_le_iff₀ hn_pos]
    have h1 : (a : ℝ) / (b : ℝ) ≤ δ * ((a : ℝ) / (b : ℝ)) :=
      le_mul_of_one_le_left (by positivity) hδ.le
    have h2 : δ ^ i ≤ (a : ℝ) / (b : ℝ) * (n : ℝ) := by
      have : r = (a : ℝ) / (b : ℝ) * (n : ℝ) := by dsimp only [r]; ring
      linarith
    have h3 : (a : ℝ) / (b : ℝ) * (n : ℝ) ≤ δ * ((a : ℝ) / (b : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hn_pos.le
    linarith

/-- Explicit upper bound `cGridCount n δ ≤ 4 log n / (δ - 1) + 2` for `n ≥ 2` and `1 < δ ≤ 2`. -/
theorem cGridCount_le {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ1 : 1 < δ) (hδ2 : δ ≤ 2) :
    (cGridCount n δ : ℝ) ≤ 4 * Real.log (n : ℝ) / (δ - 1) + 2 := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hd0 : 0 < δ - 1 := by linarith
  have hd1 : δ - 1 ≤ 1 := by linarith
  have hlogδ : (δ - 1) / 2 ≤ Real.log δ := by
    have := half_le_log_one_add hd0.le hd1
    rwa [show 1 + (δ - 1) = δ by ring] at this
  have hlogb : Real.logb δ (n : ℝ) ≤ 2 * Real.log (n : ℝ) / (δ - 1) := by
    rw [Real.logb]
    calc Real.log (n : ℝ) / Real.log δ
        ≤ Real.log (n : ℝ) / ((δ - 1) / 2) :=
          div_le_div_of_nonneg_left hlogn (by positivity) hlogδ
      _ = 2 * Real.log (n : ℝ) / (δ - 1) := by field_simp [hd0.ne']
  unfold cGridCount
  push_cast
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.logb δ (n : ℝ) by
    have := Real.logb_nonneg hδ1 (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))
    linarith)
  have h2mul : 2 * (2 * Real.log (n : ℝ) / (δ - 1)) = 4 * Real.log (n : ℝ) / (δ - 1) := by ring
  linarith

end GeometricGrid

section ParallelGridExecution

/-- Independent product of a finite family of `PMF`s indexed by `Fin M`. -/
@[expose] noncomputable def pmfPi {α : Type*} : ∀ {M : ℕ}, (Fin M → PMF α) → PMF (Fin M → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, μ =>
    (μ 0).bind fun x ↦ (pmfPi (fun i ↦ μ i.succ)).map fun f ↦ Fin.cons x f

/-- Exact coordinate marginal of `pmfPi`: projecting onto coordinate `i` recovers `μ i`. -/
theorem pmfPi_map_eval {α : Type*} :
    ∀ {M : ℕ} (μ : Fin M → PMF α) (i : Fin M), (pmfPi μ).map (fun f ↦ f i) = μ i
  | 0, _, i => Fin.elim0 i
  | M + 1, μ, i => by
    refine Fin.cases ?_ ?_ i
    · unfold pmfPi
      rw [PMF.map_bind]
      have h1 : (μ 0).bind (fun x ↦
          ((pmfPi fun j : Fin M ↦ μ j.succ).map fun f ↦ Fin.cons x f).map
            fun g : Fin (M + 1) → α ↦ g 0) =
          (μ 0).bind fun x ↦ PMF.pure x := by
        congr 1; funext x
        rw [PMF.map_comp]
        ext y
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hy : y = x
        · subst hy; simp only [Function.comp_apply, Fin.cons_zero, ite_true, PMF.tsum_coe]
        · refine (tsum_eq_zero_iff.2 fun a ↦ ?_).trans (by simp [hy])
          simp only [Function.comp_apply, Fin.cons_zero, hy, ↓reduceIte]
      rw [h1, PMF.bind_pure]
    · intro j
      unfold pmfPi
      rw [PMF.map_bind]
      have h1 : (μ 0).bind (fun x ↦
          ((pmfPi fun k : Fin M ↦ μ k.succ).map fun f ↦ Fin.cons x f).map
            fun g : Fin (M + 1) → α ↦ g j.succ) =
          (μ 0).bind fun _ ↦ (pmfPi fun k : Fin M ↦ μ k.succ).map fun f ↦ f j := by
        congr 1; funext x
        rw [PMF.map_comp]
        rfl
      rw [h1, pmfPi_map_eval]
      ext y
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Finite union bound over `Fin M` for `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_exists_toReal_le {Ω : Type*} :
    ∀ {M : ℕ} (ν : PMF Ω) (E : Fin M → Set Ω),
      (ν.toOuterMeasure {ω | ∃ i : Fin M, ω ∈ E i}).toReal ≤
        ∑ i : Fin M, (ν.toOuterMeasure (E i)).toReal
  | 0, ν, E => by
    have hemp : {ω : Ω | ∃ i : Fin 0, ω ∈ E i} = ∅ := by ext ω; simp
    rw [hemp]; simp
  | M + 1, ν, E => by
    have hunion_eq : {ω : Ω | ∃ i : Fin (M + 1), ω ∈ E i} =
        E 0 ∪ {ω | ∃ j : Fin M, ω ∈ E j.succ} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi,
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩)⟩
    rw [hunion_eq, Fin.sum_univ_succ]
    exact (toOuterMeasure_union_toReal_le ν _ _).trans
      (add_le_add le_rfl (toOuterMeasure_exists_toReal_le ν (fun j ↦ E j.succ)))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Running Algorithm 4's single-pass stream transition on a fixed initial edge stream `s` for
`k` steps. -/
noncomputable def algRandomFixedStreamRunPMF (G : Digraph V) [DecidableRel G.Adj]
    (c ε : ℝ) (s : List (V × V)) : ℕ → PMF (SinglePassState V × List (V × V))
  | 0 => PMF.pure (singlePassInit G, s)
  | k + 1 => (algRandomFixedStreamRunPMF G c ε s k).bind (algRandomStreamStepPMF c ε)

private theorem algRandomStreamRunPMF_eq_bind_fixed (G : Digraph V) [DecidableRel G.Adj]
    (c ε : ℝ) (k : ℕ) :
    (uniformStreamPMF (edgeFinset G)).bind (fun s ↦ algRandomFixedStreamRunPMF G c ε s k) =
      algRandomStreamRunPMF G c ε k := by
  induction k with
  | zero =>
    simp only [algRandomFixedStreamRunPMF, algRandomStreamRunPMF_zero, PMF.map]
    rfl
  | succ k ih =>
    rw [algRandomStreamRunPMF_succ, ← ih, PMF.bind_bind]
    rfl

/-- **Single-Pass Shared-Stream Parallel Grid Execution**:
draws ONE uniform random permutation `s ← uniformStreamPMF (edgeFinset G)` and runs all
`M = cGridCount |V| δ` aspect-ratio guesses `cGrid |V| δ i` in parallel in a single forward pass
over `s`. -/
noncomputable def algRandomGridStreamPMF (G : Digraph V) [DecidableRel G.Adj] (δ ε : ℝ) :
    PMF (Fin (cGridCount (Fintype.card V) δ) → SinglePassState V) :=
  (uniformStreamPMF (edgeFinset G)).bind fun s ↦
    pmfPi fun i : Fin (cGridCount (Fintype.card V) δ) ↦
      (algRandomFixedStreamRunPMF G (cGrid (Fintype.card V) δ i.1) ε s
        (maxPeelSteps (Fintype.card V) ε)).map Prod.fst

/-- Each grid coordinate `i` of the shared-stream parallel execution has exact marginal
`algRandomPMF G (cGrid |V| δ i) ε`. -/
theorem algRandomGridStreamPMF_map_eval (G : Digraph V) [DecidableRel G.Adj] (δ ε : ℝ)
    (i : Fin (cGridCount (Fintype.card V) δ)) :
    (algRandomGridStreamPMF G δ ε).map (fun f ↦ f i) =
      algRandomPMF G (cGrid (Fintype.card V) δ i.1) ε := by
  unfold algRandomGridStreamPMF
  rw [PMF.map_bind]
  have h1 : (uniformStreamPMF (edgeFinset G)).bind (fun s ↦
      (pmfPi fun j : Fin (cGridCount (Fintype.card V) δ) ↦
        (algRandomFixedStreamRunPMF G (cGrid (Fintype.card V) δ j.1) ε s
          (maxPeelSteps (Fintype.card V) ε)).map Prod.fst).map fun f ↦ f i) =
      ((uniformStreamPMF (edgeFinset G)).bind fun s ↦
        algRandomFixedStreamRunPMF G (cGrid (Fintype.card V) δ i.1) ε s
          (maxPeelSteps (Fintype.card V) ε)).map Prod.fst := by
    rw [PMF.map_bind]
    congr 1; funext s
    exact pmfPi_map_eval _ i
  rw [h1, algRandomStreamRunPMF_eq_bind_fixed]
  exact algRandomStreamPMF_map_fst G (cGrid (Fintype.card V) δ i.1) ε

/-- Pure 1-pass `argmax bestEst` selector across `M > 0` parallel grid guesses (uses only each
instance's 1-pass lower-bound estimate `bestEst`, never peeking at unseen edges of `G`). -/
noncomputable def bestGridState {M : ℕ} (hM : 0 < M) (f : Fin M → SinglePassState V) :
    SinglePassState V :=
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  f (Finset.exists_max_image Finset.univ (fun i ↦ (f i).bestEst) hne).choose

omit [Fintype V] [DecidableEq V] in
/-- `bestGridState` equals `f i` for some `i` and attains the maximum `bestEst` over all `j`. -/
theorem bestGridState_spec {M : ℕ} (hM : 0 < M) (f : Fin M → SinglePassState V) :
    (∃ i : Fin M, bestGridState hM f = f i) ∧
    ∀ j : Fin M, (f j).bestEst ≤ (bestGridState hM f).bestEst := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let hex := Finset.exists_max_image Finset.univ (fun i ↦ (f i).bestEst) hne
  exact ⟨⟨hex.choose, rfl⟩, fun j ↦ hex.choose_spec.2 j (Finset.mem_univ j)⟩

/-- Helper: whenever `|E_G| ≤ tailThresh |V| ε`, `algRandomPMF G c ε` absorbs the entire graph
on step 0 deterministically, outputting an exact densest subgraph with `peakEdges = |E_G|`. -/
private theorem algRandomPMF_small_exact [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hsmall : (edgeFinset G).card ≤ tailThresh (Fintype.card V) ε) :
    ∀ st ∈ (algRandomPMF G c ε).support,
      0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
      maxDensity G ≤ st.bestEst ∧ st.peakEdges ≤ (edgeFinset G).card := by
  have hstep1 : algRandomStepPMF c ε (singlePassInit G) =
      PMF.pure (algRandomAbsorb (singlePassInit G) 0) := by
    have hnh : ¬ ((singlePassInit G).halted ∨ (singlePassInit G).S = ∅ ∨
        (singlePassInit G).T = ∅) := by
      simp [Finset.univ_nonempty.ne_empty]
    exact algRandomStepPMF_of_le_tailThresh c ε hnh (by simpa using hsmall)
  have hfix : algRandomStepPMF c ε (algRandomAbsorb (singlePassInit G) 0) =
      PMF.pure (algRandomAbsorb (singlePassInit G) 0) := by
    have hh : (algRandomAbsorb (singlePassInit G) 0).halted = true := algRandomAbsorb_halted _ _
    rw [algRandomStepPMF_of_halted_or_empty c ε (Or.inl hh)]
    congr 1
  have hrun : ∀ k, 1 ≤ k →
      algRandomRunPMF G c ε k = PMF.pure (algRandomAbsorb (singlePassInit G) 0) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp only [algRandomRunPMF_succ, algRandomRunPMF_zero, PMF.pure_bind, hstep1]
      | succ m =>
        rw [algRandomRunPMF_succ, ih (by omega), PMF.pure_bind, hfix]
  have hK1 : 1 ≤ maxPeelSteps (Fintype.card V) ε := maxPeelSteps_pos _ _
  intro st hst
  rw [algRandomPMF_eq_run, hrun _ hK1, PMF.mem_support_pure_iff] at hst
  subst hst
  have hEadd : ((edgeFinset G).filter fun e ↦ e.1 ∈ (Finset.univ : Finset V) ∧
      e.2 ∈ (Finset.univ : Finset V)) = edgeFinset G := by ext e; simp
  have hdens : ∀ X Y : Finset V, density (digraphOfEdges (edgeFinset G)) X Y = density G X Y := by
    intro X Y; rw [density_eq_div, density_eq_div]
    have hc : (edgesBetween (digraphOfEdges (edgeFinset G)) X Y).card =
        (edgesBetween G X Y).card := by
      congr 1; ext ⟨u, v⟩; simp [mem_edgesBetween, digraphOfEdges_adj, mem_edgeFinset]
    rw [hc]
  set sol := bestSubgraphWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ
  have hsol := bestSubgraphWithin_spec (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ
  have hmax : maxDensityWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ =
      maxDensity G := by
    have h1 : maxDensityWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ ≤
        maxDensity G := by
      rw [← hsol.2.2, hdens]; exact density_le_maxDensity G sol.1 sol.2
    have h2 : maxDensity G ≤
        maxDensityWithin (digraphOfEdges (edgeFinset G)) Finset.univ Finset.univ := by
      obtain ⟨A, B, hAB⟩ := exists_isDensestSubgraph G
      rw [← hAB.density_eq_maxDensity, ← hdens]
      exact density_le_maxDensityWithin (G := digraphOfEdges (edgeFinset G))
        (Finset.subset_univ A) (Finset.subset_univ B)
    exact le_antisymm h1 h2
  have hd_nn : 0 ≤ density (digraphOfEdges (edgeFinset G)) sol.1 sol.2 := density_nonneg _ _ _
  have hd_eq : density (digraphOfEdges (edgeFinset G)) sol.1 sol.2 = maxDensity G :=
    hsol.2.2.trans hmax
  obtain ⟨hbestS, hbestT, hbestEst⟩ := algRandomAbsorb_best_eq (singlePassInit G) 0
  have hpeak_eq := algRandomAbsorb_peakEdges (singlePassInit G) 0
  simp only [singlePassInit_S, singlePassInit_T, singlePassInit_E', singlePassInit_E_rem,
    singlePassInit_bestS, singlePassInit_bestT, singlePassInit_bestEst, singlePassInit_peakEdges,
    hEadd, Finset.empty_union, Finset.card_empty, zero_add] at hbestS hbestT hbestEst hpeak_eq
  rw [hbestS, hbestT, hbestEst, hpeak_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with hgt <;> dsimp only <;> linarith
  · split_ifs with hgt <;> dsimp only
    · rw [hdens]
    · exact density_nonneg G _ _
  · split_ifs with hgt <;> dsimp only
    · exact hd_eq.ge
    · linarith
  · simp

/-- **Lemma 4.9 (`theorem:capprox`, `main.tex:624-637`)**:
Running Algorithm 4 on all aspect-ratio guesses `c_i = δ^i / n` (`0 ≤ i < cGridCount n δ`) over
a single shared random stream (with internal parameter `ε / 12`), the densest subgraph found
across the grid is a `2 (1 + ε) √δ`-approximation of the directed densest subgraph with
probability at least `1 - log_{1+ε} n / n²` (for all nonempty `G`, `ε ∈ (0, 1)`, `δ > 1`). -/
theorem lemma_capprox [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 1 < δ) :
    let n := Fintype.card V
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algRandomGridStreamPMF G δ (ε / 12)).toOuterMeasure
        {f | ∃ i : Fin (cGridCount n δ),
          IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) (f i).bestS (f i).bestT}).toReal := by
  intro n
  have hn1 : 1 ≤ n := Fintype.card_pos
  obtain ⟨Sopt, Topt, hopt⟩ := exists_isDensestSubgraph G
  have hS1 : 1 ≤ Sopt.card := hopt.1.card_pos
  have hT1 : 1 ≤ Topt.card := hopt.2.1.card_pos
  have hSn : Sopt.card ≤ n := Finset.card_le_univ Sopt
  have hTn : Topt.card ≤ n := Finset.card_le_univ Topt
  obtain ⟨i0, hi0_lt, hc_lo, hc_hi⟩ := exists_cGrid_approx hn1 hδ hS1 hSn hT1 hTn
  let i : Fin (cGridCount n δ) := ⟨i0, hi0_lt⟩
  have hc : 0 < cGrid n δ i.1 := cGrid_pos hn1 hδ i.1
  have hε'0 : 0 < ε / 12 := by linarith
  have hε'1 : ε / 12 < 1 := by linarith
  have hfac := singlePass_rescale_factor_le hε0 hε1
  have hmarg := algRandomGridStreamPMF_map_eval G δ (ε / 12) i
  have hcoord : 1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algRandomPMF G (cGrid n δ i.1) (ε / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT}).toReal := by
    by_cases hn2 : 2 ≤ n
    · have hjoint := singlePass_joint_guarantee G hc hε'0 hε'1 hδ.le hn2
      dsimp only at hjoint
      have hfail_le : ((algRandomPMF G (cGrid n δ i.1) (ε / 12)).toOuterMeasure
          {st | IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT}ᶜ).toReal ≤
          Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
        have hsub_fail : ∀ st ∈ (algRandomPMF G (cGrid n δ i.1) (ε / 12)).support,
            st ∈ {st | IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT}ᶜ →
            st ∈ {st | ¬ (
              (st.peakEdges : ℝ) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((ε / 12) ^ 3 * (1 - ε / 12) ^ 2) ∧
              0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
                cGrid n δ i.1 / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) →
                (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * cGrid n δ i.1 →
                density G St Tt ≤
                  2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * Real.sqrt δ * st.bestEst)} := by
          intro st _ hbad hok
          apply hbad
          change IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT
          rw [isApproxDensest_iff]
          rw [← hopt.density_eq_maxDensity]
          have hδpos : 0 < δ := by linarith
          have hc_lo' : cGrid n δ i.1 / δ ≤ (Sopt.card : ℝ) / (Topt.card : ℝ) :=
            (div_le_iff₀ hδpos).2 (by linarith [hc_hi])
          have hc_hi' : (Sopt.card : ℝ) / (Topt.card : ℝ) ≤ δ * cGrid n δ i.1 := by
            have := (div_le_iff₀ hδpos).1 hc_lo; linarith
          have h1 := hok.2.2.2 hopt.1 hopt.2.1 hc_lo' hc_hi'
          have hle1 : 2 * ((1 + ε / 12) ^ 5 / (1 - ε / 12) ^ 3) * Real.sqrt δ ≤
              2 * (1 + ε) * Real.sqrt δ :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg δ)
          exact h1.trans (mul_le_mul hle1 hok.2.2.1 hok.2.1 (by positivity))
        have hmono := toOuterMeasure_toReal_le_of_support_subset
          (algRandomPMF G (cGrid n δ i.1) (ε / 12)) hsub_fail
        refine (hmono.trans hjoint).trans ?_
        by_cases hn30 : n ≤ 30
        · rw [ite_eq_left hn30]
          have : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
            Real.logb_nonneg (by linarith) (by exact_mod_cast hn1)
          positivity
        · rw [ite_eq_right hn30]
          have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 31 ≤ n)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
          have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
          have hlog1 : Real.log (1 + ε) ≤ ε := by
            have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith
          have hlog12 : ε / 24 ≤ Real.log (1 + ε / 12) := by
            have := half_le_log_one_add hε'0.le hε'1.le; linarith
          have hlogb_cmp : Real.logb (1 + ε / 12) (n : ℝ) ≤ 24 * Real.logb (1 + ε) (n : ℝ) := by
            rw [Real.logb, Real.logb]
            have h1 : Real.log (n : ℝ) / Real.log (1 + ε / 12) ≤ Real.log (n : ℝ) / (ε / 24) :=
              div_le_div_of_nonneg_left hlogn (by positivity) hlog12
            have h2 : Real.log (n : ℝ) / ε ≤ Real.log (n : ℝ) / Real.log (1 + ε) :=
              div_le_div_of_nonneg_left hlogn (Real.log_pos (by linarith)) hlog1
            have heq : Real.log (n : ℝ) / (ε / 24) = 24 * (Real.log (n : ℝ) / ε) := by ring
            linarith
          have h216 : 9 * Real.logb (1 + ε / 12) (n : ℝ) ≤ 216 * Real.logb (1 + ε) (n : ℝ) := by
            linarith
          have h216_le : (216 : ℝ) ≤ (n : ℝ) ^ 4 := by
            have : (900 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            nlinarith
          have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
            Real.logb_nonneg (by linarith) (by linarith)
          rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 2)]
          have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
          rw [hpow]
          dsimp only [n] at h216 h216_le hlogb_nn hn_pos ⊢
          calc 9 * Real.logb (1 + ε / 12) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2
              ≤ 216 * Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right h216 (by positivity)
            _ = Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 * 216 := by ring
            _ ≤ Real.logb (1 + ε) (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 *
                  (Fintype.card V : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_left h216_le (by positivity)
            _ = Real.logb (1 + ε) (Fintype.card V : ℝ) *
                  ((Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 4) := by ring
      exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail_le
    · have hn_eq : n = 1 := by omega
      have hsmall : (edgeFinset G).card ≤ tailThresh n (ε / 12) :=
        (card_edgeFinset_le_sq G).trans
          (sq_le_tailThresh_of_le_thirty hn1 (by omega) hε'0 hε'1)
      have hfail0 : ((algRandomPMF G (cGrid n δ i.1) (ε / 12)).toOuterMeasure
          {st | IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT}ᶜ).toReal ≤
          Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
        have hzero : (algRandomPMF G (cGrid n δ i.1) (ε / 12)).toOuterMeasure
            {st | IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT}ᶜ = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro st hst hnot
          apply hnot
          change IsApproxDensest G (2 * (1 + ε) * Real.sqrt δ) st.bestS st.bestT
          rcases algRandomPMF_small_exact G hsmall st hst with ⟨h0, hle, hmax, _⟩
          rw [isApproxDensest_iff]
          have hsq : 1 ≤ Real.sqrt δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ.le
          have hfac : 1 ≤ 2 * (1 + ε) * Real.sqrt δ := by nlinarith
          have hdn : 0 ≤ density G st.bestS st.bestT := h0.trans hle
          nlinarith
        rw [hzero, ENNReal.toReal_zero, hn_eq]; simp [Real.logb]
      exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h) hfail0
  rw [← hmarg, PMF.toOuterMeasure_map_apply] at hcoord
  refine hcoord.trans (toOuterMeasure_toReal_le_of_support_subset _ fun f _ hf ↦ ?_)
  exact ⟨i, hf⟩

/-- Algebraic parameter bounds for `result_semi_streaming` (`δ = 1 + ε / 8`, `ε' = ε / 36`). -/
private theorem result_semi_streaming_params {n : ℕ} {ε : ℝ} (hn2 : 2 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let δ := 1 + ε / 8
    let ε' := ε / 36
    let M := cGridCount n δ
    (M : ℝ) ≤ 36 * Real.log (n : ℝ) / ε ∧
    (M : ℝ) * (2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2)) ≤
      10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 ∧
    2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ ≤ 2 + ε := by
  intro δ ε' M
  have hδ1 : 1 < δ := by dsimp only [δ]; linarith
  have hδ2 : δ ≤ 2 := by dsimp only [δ]; linarith
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  have hlogn_ge : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hM_le : (M : ℝ) ≤ 36 * Real.log (n : ℝ) / ε := by
    have h1 := cGridCount_le hn2 hδ1 hδ2
    have hd_eq : δ - 1 = ε / 8 := by dsimp only [δ]; ring
    rw [hd_eq] at h1
    have h4 : 4 * Real.log (n : ℝ) / (ε / 8) = 32 * Real.log (n : ℝ) / ε := by ring
    have h2 : (2 : ℝ) ≤ 4 * Real.log (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    have h36 : 32 * Real.log (n : ℝ) / ε + 4 * Real.log (n : ℝ) / ε =
        36 * Real.log (n : ℝ) / ε := by ring
    dsimp only [M] at h1 ⊢
    linarith
  have hper_mem_le : 2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ≤
      27 * 10 ^ 7 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3 := by
    have h1m : (35 : ℝ) / 36 ≤ 1 - ε' := by dsimp only [ε']; linarith
    have hsq : (1 : ℝ) / 2 ≤ (1 - ε') ^ 2 := by nlinarith
    have hden_pos : 0 < ε' ^ 3 * (1 - ε') ^ 2 := by positivity
    rw [div_le_div_iff₀ hden_pos (pow_pos hε0 3)]
    have hε'3 : ε' ^ 3 = ε ^ 3 / 46656 := by dsimp only [ε']; ring
    rw [hε'3]
    have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * ε ^ 3 := by positivity
    nlinarith
  have htot_mem_le : (M : ℝ) *
      (2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2)) ≤
      10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := by
    calc (M : ℝ) * (2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2))
        ≤ (36 * Real.log (n : ℝ) / ε) *
            (27 * 10 ^ 7 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ε ^ 3) :=
          mul_le_mul hM_le hper_mem_le (by positivity) (by positivity)
      _ = 972 * 10 ^ 7 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := by ring
      _ ≤ 10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by positivity
          nlinarith
  have happrox_fac : 2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ ≤ 2 + ε := by
    have h1 := singlePass_rescale_factor_le (ε := ε / 3) (by linarith) (by linarith)
    have hε'eq : ε / 3 / 12 = ε' := by dsimp only [ε']; ring
    rw [hε'eq] at h1
    have hsq : Real.sqrt δ ≤ 1 + ε / 16 := by
      rw [Real.sqrt_le_left (by linarith)]
      dsimp only [δ]; nlinarith
    have hprod : ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ ≤ (1 + ε / 3) * (1 + ε / 16) :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  exact ⟨hM_le, htot_mem_le, happrox_fac⟩

/-- **Result 1 (`result:semi-streaming`, `main.tex:198-201`)**:
For every directed graph `G` on `n ≥ 2` vertices and every `ε ∈ (0, 1)`, running the single-pass
shared-stream grid algorithm `algRandomGridStreamPMF G (1 + ε / 8) (ε / 36)` over a uniform random
edge stream and selecting `st := bestGridState _ f` (pure 1-pass `argmax bestEst`, zero peeking at
unseen edges) outputs, with probability at least `1 - log_{1+ε} n / n²`:
1. a `(2 + ε)`-approximate directed densest subgraph `(st.bestS, st.bestT)`, while
2. storing a total of at most `10¹⁰ · n (log n)³ / ε⁴ = O(n poly(log(n) / ε))` edges across all
   parallel grid instances. -/
theorem result_semi_streaming (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    let δ := 1 + ε / 8
    let ε' := ε / 36
    let M := cGridCount n δ
    1 - Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 ≤
      ((algRandomGridStreamPMF G δ ε').toOuterMeasure
        {f | let st := bestGridState (cGridCount_pos n δ) f
          IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
          ((∑ i : Fin M, (f i).peakEdges : ℕ) : ℝ) ≤
            10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4}).toReal := by
  intro n δ ε' M
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn1 : 1 ≤ n := by omega
  have hδ1 : 1 < δ := by dsimp only [δ]; linarith
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  have hlogn_ge : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  rcases result_semi_streaming_params hn2 hε0 hε1 with ⟨hM_le, htot_mem_le, happrox_fac⟩
  obtain ⟨Sopt, Topt, hopt⟩ := exists_isDensestSubgraph G
  obtain ⟨i0, hi0_lt, hc_lo, hc_hi⟩ :=
    exists_cGrid_approx hn1 hδ1 hopt.1.card_pos (Finset.card_le_univ _)
      hopt.2.1.card_pos (Finset.card_le_univ _)
  let iStar : Fin M := ⟨i0, hi0_lt⟩
  let Bad : Fin M → Set (Fin M → SinglePassState V) := fun i ↦
    {f | ¬ (
      ((f i).peakEdges : ℝ) ≤
        2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ∧
      0 ≤ (f i).bestEst ∧ (f i).bestEst ≤ density G (f i).bestS (f i).bestT ∧
      (i = iStar → density G Sopt Topt ≤
        2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * (f i).bestEst))}
  have hfail_sub : {f : Fin M → SinglePassState V |
      let st := bestGridState (cGridCount_pos n δ) f
      IsApproxDensest G (2 + ε) st.bestS st.bestT ∧
      ((∑ i : Fin M, (f i).peakEdges : ℕ) : ℝ) ≤
        10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4}ᶜ ⊆
      {f | ∃ i : Fin M, f ∈ Bad i} := by
    intro f hbad
    by_contra hnone
    have hnone' : ∀ i : Fin M,
        ((f i).peakEdges : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ∧
        0 ≤ (f i).bestEst ∧ (f i).bestEst ≤ density G (f i).bestS (f i).bestT ∧
        (i = iStar → density G Sopt Topt ≤
          2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * (f i).bestEst) := fun i ↦
      not_not.1 fun hi ↦ hnone ⟨i, hi⟩
    apply hbad
    set st := bestGridState (cGridCount_pos n δ) f
    rcases bestGridState_spec (cGridCount_pos n δ) f with ⟨⟨iMax, hiMax⟩, hmax_est⟩
    have hiMax_ok := hnone' iMax
    have hiStar_ok := hnone' iStar
    refine ⟨?_, ?_⟩
    · rw [isApproxDensest_iff]
      rw [← hopt.density_eq_maxDensity]
      have h1 := hiStar_ok.2.2.2 rfl
      have h2 : (f iStar).bestEst ≤ st.bestEst := hmax_est iStar
      have h3 : st.bestEst ≤ density G st.bestS st.bestT := by
        dsimp only [st]; rw [hiMax]; exact hiMax_ok.2.2.1
      have h4 : 0 ≤ (f iStar).bestEst := hiStar_ok.2.1
      calc density G Sopt Topt
          ≤ 2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * (f iStar).bestEst := h1
        _ ≤ (2 + ε) * density G st.bestS st.bestT :=
            mul_le_mul happrox_fac (h2.trans h3) h4 (by linarith)
    · push_cast
      calc ∑ i : Fin M, ((f i).peakEdges : ℝ)
          ≤ ∑ _i : Fin M,
              (2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ (hnone' i).1
        _ = (M : ℝ) * (2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ε ^ 4 := htot_mem_le
  have hlogb_nn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast hn1)
  have hfail_le : ((algRandomGridStreamPMF G δ ε').toOuterMeasure
      {f | ∃ i : Fin M, f ∈ Bad i}).toReal ≤ Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 2 := by
    by_cases hsmall_regime : n ≤ 38880 ∨ ε ≤ 1 / Real.sqrt (n : ℝ)
    · have hsmall : (edgeFinset G).card ≤ tailThresh n ε' := by
        have hxi_ge : 38880 / ε ^ 2 ≤ threshold n ε' := by
          rw [threshold_eq]
          have hε'2 : ε' ^ 2 = ε ^ 2 / 1296 := by dsimp only [ε']; ring
          rw [hε'2]
          have hnum : 38880 ≤ 60 * Real.log (n : ℝ) * 1296 := by linarith
          calc 38880 / ε ^ 2 ≤ 60 * Real.log (n : ℝ) * 1296 / ε ^ 2 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = 60 * Real.log (n : ℝ) / (ε ^ 2 / 1296) := by ring
        have hsq_le : ((n : ℝ) ^ 2) ≤ (n : ℝ) * threshold n ε' := by
          rcases hsmall_regime with hn_le | hε_le
          · have hn_r : (n : ℝ) ≤ 38880 := by exact_mod_cast hn_le
            have h1 : (n : ℝ) ≤ 38880 / ε ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hε0)]
              have : ε ^ 2 ≤ 1 := by nlinarith
              nlinarith
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
          · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
            have hε2_le : ε ^ 2 ≤ 1 / (n : ℝ) := by
              have hsq := mul_le_mul hε_le hε_le hε0.le (by positivity)
              rw [← sq, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le] at hsq
              exact hsq
            have hinv : (n : ℝ) ≤ 1 / ε ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hε0)]
              have := (mul_le_mul_iff_left₀ hn_pos).2 hε2_le
              rw [one_div_mul_cancel hn_pos.ne'] at this
              linarith
            have h38 : (n : ℝ) ≤ 38880 / ε ^ 2 := by
              calc (n : ℝ) ≤ 1 / ε ^ 2 := hinv
                _ ≤ 38880 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
            nlinarith
        have hnat_le : n ^ 2 ≤ sampleBatchSize n ε' := by
          have h1 : ((n ^ 2 : ℕ) : ℝ) ≤ (sampleBatchSize n ε' : ℝ) := by
            push_cast
            exact hsq_le.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
          exact Nat.cast_le.1 h1
        exact (card_edgeFinset_le_sq G).trans (hnat_le.trans (sampleBatchSize_le_tailThresh n ε'))
      have heach0 : ∀ i : Fin M,
          ((algRandomGridStreamPMF G δ ε').toOuterMeasure (Bad i)).toReal = 0 := by
        intro i
        have hmarg := algRandomGridStreamPMF_map_eval G δ ε' i
        have hpre : Bad i = (fun f : Fin M → SinglePassState V ↦ f i) ⁻¹'
            {st | ¬ (
              (st.peakEdges : ℝ) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ∧
              0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * st.bestEst))} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
        have hzero : (algRandomPMF G (cGrid n δ i.1) ε').toOuterMeasure
            {st | ¬ (
              (st.peakEdges : ℝ) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ∧
              0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * st.bestEst))} = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro st hst hnot
          apply hnot
          rcases algRandomPMF_small_exact G hsmall st hst with ⟨h0, hle, hmax, hpk⟩
          have hpk_le : (st.peakEdges : ℝ) ≤
              2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) := by
            have h1 : (st.peakEdges : ℝ) ≤ (tailThresh n ε' : ℝ) := by
              exact_mod_cast hpk.trans hsmall
            have h2 := tailThresh_le_five_mul hn2 hε'0 hε'1
            have h3 : 5 * ((n : ℝ) * threshold n ε') / (ε' * (1 - ε')) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) := by
              rw [threshold_eq]
              have h1m : 1 - ε' ≤ 1 := by linarith
              have h2log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
              have heq1 : 5 * ((n : ℝ) * (60 * Real.log (n : ℝ) / ε' ^ 2)) / (ε' * (1 - ε')) =
                  300 * (n : ℝ) * Real.log (n : ℝ) / (ε' ^ 3 * (1 - ε')) := by
                have h1m_ne : 1 - ε' ≠ 0 := by linarith only [hε'1]
                field_simp [hε'0.ne', h1m_ne]; ring
              rw [heq1, div_le_div_iff₀ (by positivity) (by positivity)]
              have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) * ε' ^ 3 * (1 - ε') := by positivity
              have hcmp : 300 * (1 - ε') ≤ 2800 * Real.log (n : ℝ) := by linarith
              calc 300 * (n : ℝ) * Real.log (n : ℝ) * (ε' ^ 3 * (1 - ε') ^ 2)
                  = (n : ℝ) * Real.log (n : ℝ) * ε' ^ 3 * (1 - ε') * (300 * (1 - ε')) := by ring
                _ ≤ (n : ℝ) * Real.log (n : ℝ) * ε' ^ 3 * (1 - ε') *
                      (2800 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hcmp hnn
                _ = 2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (ε' ^ 3 * (1 - ε')) := by ring
            exact h1.trans (h2.trans h3)
          refine ⟨hpk_le, h0, hle, fun _ ↦ ?_⟩
          have hfac1 : 1 ≤ 2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ := by
            have h1 : (1 - ε') ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            have h2 : 1 ≤ (1 + ε') ^ 5 := one_le_pow₀ (by linarith)
            have h3 : 1 ≤ (1 + ε') ^ 5 / (1 - ε') ^ 3 :=
              (one_le_div (pow_pos (by linarith) 3)).2 (by linarith)
            have h4 : 1 ≤ Real.sqrt δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1.le
            nlinarith
          have hd_le : density G Sopt Topt ≤ st.bestEst :=
            (density_le_maxDensity G Sopt Topt).trans hmax
          nlinarith
        rw [hzero, ENNReal.toReal_zero]
      have hsum := toOuterMeasure_exists_toReal_le (algRandomGridStreamPMF G δ ε') Bad
      simp_rw [heach0, Finset.sum_const_zero] at hsum
      exact hsum.trans (by positivity)
    · push Not at hsmall_regime
      rcases hsmall_regime with ⟨hn_gt, hε_gt⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hlog1 : Real.log (1 + ε) ≤ ε := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε); linarith
      have hlog36 : ε / 72 ≤ Real.log (1 + ε') := by
        have := half_le_log_one_add hε'0.le hε'1.le; dsimp only [ε'] at *; linarith
      have hlogb_cmp : Real.logb (1 + ε') (n : ℝ) ≤ 72 * Real.logb (1 + ε) (n : ℝ) := by
        rw [Real.logb, Real.logb]
        have h1 : Real.log (n : ℝ) / Real.log (1 + ε') ≤ Real.log (n : ℝ) / (ε / 72) :=
          div_le_div_of_nonneg_left hlogn (by positivity) hlog36
        have h2 : Real.log (n : ℝ) / ε ≤ Real.log (n : ℝ) / Real.log (1 + ε) :=
          div_le_div_of_nonneg_left hlogn (Real.log_pos (by linarith)) hlog1
        have heq : Real.log (n : ℝ) / (ε / 72) = 72 * (Real.log (n : ℝ) / ε) := by ring
        linarith
      have heach : ∀ i : Fin M,
          ((algRandomGridStreamPMF G δ ε').toOuterMeasure (Bad i)).toReal ≤
            648 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6 := by
        intro i
        have hmarg := algRandomGridStreamPMF_map_eval G δ ε' i
        have hpre : Bad i = (fun f : Fin M → SinglePassState V ↦ f i) ⁻¹'
            {st | ¬ (
              (st.peakEdges : ℝ) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ∧
              0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * st.bestEst))} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
        have hc := cGrid_pos hn1 hδ1 i.1
        have hjoint := singlePass_joint_guarantee G hc hε'0 hε'1 hδ1.le hn2
        dsimp only at hjoint
        rw [ite_eq_right (by omega : ¬ Fintype.card V ≤ 30)] at hjoint
        have hsub_fail : ∀ st ∈ (algRandomPMF G (cGrid n δ i.1) ε').support,
            st ∈ {st | ¬ (
              (st.peakEdges : ℝ) ≤
                2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (ε' ^ 3 * (1 - ε') ^ 2) ∧
              0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              (i = iStar → density G Sopt Topt ≤
                2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * st.bestEst))} →
            st ∈ {st | ¬ (
              (st.peakEdges : ℝ) ≤
                2800 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 /
                  (ε' ^ 3 * (1 - ε') ^ 2) ∧
              0 ≤ st.bestEst ∧ st.bestEst ≤ density G st.bestS st.bestT ∧
              ∀ {St Tt : Finset V}, St.Nonempty → Tt.Nonempty →
                cGrid n δ i.1 / δ ≤ (St.card : ℝ) / (Tt.card : ℝ) →
                (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * cGrid n δ i.1 →
                density G St Tt ≤
                  2 * ((1 + ε') ^ 5 / (1 - ε') ^ 3) * Real.sqrt δ * st.bestEst)} := by
          intro st _ hbad hok
          apply hbad
          refine ⟨hok.1, hok.2.1, hok.2.2.1, fun hi_eq ↦ ?_⟩
          subst hi_eq
          have hδpos : 0 < δ := by linarith
          have hc_lo' : cGrid n δ iStar.1 / δ ≤ (Sopt.card : ℝ) / (Topt.card : ℝ) :=
            (div_le_iff₀ hδpos).2 (by linarith [hc_hi])
          have hc_hi' : (Sopt.card : ℝ) / (Topt.card : ℝ) ≤ δ * cGrid n δ iStar.1 := by
            have := (div_le_iff₀ hδpos).1 hc_lo; linarith
          exact hok.2.2.2 hopt.1 hopt.2.1 hc_lo' hc_hi'
        have hmono := toOuterMeasure_toReal_le_of_support_subset
          (algRandomPMF G (cGrid n δ i.1) ε') hsub_fail
        refine (hmono.trans hjoint).trans ?_
        exact div_le_div_of_nonneg_right
          (by dsimp only [n] at hlogb_cmp ⊢; linarith) (by positivity)
      have hM_le_n : (M : ℝ) ≤ 72 * (n : ℝ) := by
        have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn_pos)
          have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
            rw [Real.log_sqrt hn_pos.le]; ring
          linarith
        have hinv_ε : 1 / ε ≤ Real.sqrt (n : ℝ) := by
          rw [div_le_iff₀ hε0]
          have := (div_lt_iff₀ (Real.sqrt_pos.2 hn_pos)).1 hε_gt
          linarith
        calc (M : ℝ) ≤ 36 * Real.log (n : ℝ) / ε := hM_le
          _ = 36 * Real.log (n : ℝ) * (1 / ε) := by ring
          _ ≤ 36 * (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
              mul_le_mul (by linarith) hinv_ε (by positivity) (by positivity)
          _ = 72 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = 72 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hsum := (toOuterMeasure_exists_toReal_le (algRandomGridStreamPMF G δ ε') Bad).trans
        (Finset.sum_le_sum fun i _ ↦ heach i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine hsum.trans ?_
      have hprod_le : (M : ℝ) * (648 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) ≤
          46656 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 5 := by
        calc (M : ℝ) * (648 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6)
            ≤ (72 * (n : ℝ)) * (648 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 6) :=
              mul_le_mul_of_nonneg_right hM_le_n (by positivity)
          _ = 46656 * Real.logb (1 + ε) (n : ℝ) / (n : ℝ) ^ 5 := by
              field_simp [hn_pos.ne']; ring
      refine hprod_le.trans ?_
      rw [div_le_div_iff₀ (pow_pos hn_pos 5) (pow_pos hn_pos 2)]
      have hn_big : (38881 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
      have h46656 : (46656 : ℝ) ≤ (n : ℝ) ^ 3 := by
        have hn100 : (100 : ℝ) ≤ (n : ℝ) := by linarith only [hn_big]
        calc (46656 : ℝ) ≤ 100 ^ 3 := by norm_num
          _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn100 3
      have hpow : (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by ring
      rw [hpow]
      calc 46656 * Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2
          = Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2 * 46656 := by ring
        _ ≤ Real.logb (1 + ε) (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left h46656 (by positivity)
        _ = Real.logb (1 + ε) (n : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ 3) := by ring
  exact one_sub_le_toOuterMeasure_toReal _ (fun _ _ h ↦ h)
    ((toOuterMeasure_toReal_le_of_support_subset _ fun f _ hf ↦ hfail_sub hf).trans hfail_le)

end ParallelGridExecution

end Papers.arxiv_2311_10924

end
