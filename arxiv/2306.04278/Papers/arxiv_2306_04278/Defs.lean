module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Separable
public import PaperLib.Probability.Permuton.BrownianSeparableCographon
public import PaperLib.Probability.Permuton.GraphPushforward
public import PaperLib.Probability.Permuton.SamplingConvergence
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Core Definitions for Random Recursive Separable Permutations

This module defines the shared probability spaces and mathematical objects from Sections 1, 2, 3,
and 4 of Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
permutations* (`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».ΩSeq`, `Papers.«arxiv-2306.04278».recProbMeasure`:
  common product probability space `(ℕ → ℝ) × (ℕ → Bool)` supporting i.i.d. uniform `(U_j)` and
  i.i.d. Bernoulli `(S_j)` sequences.
* `Papers.«arxiv-2306.04278».uVal`, `Papers.«arxiv-2306.04278».uWithEnds`,
  `Papers.«arxiv-2306.04278».uOrderStat`, `Papers.«arxiv-2306.04278».gapMax`,
  `Papers.«arxiv-2306.04278».empMeas`, `Papers.«arxiv-2306.04278».IsUnitIntervalSubset`,
  `Papers.«arxiv-2306.04278».unionIntervals`, `Papers.«arxiv-2306.04278».goodEvent`:
  order statistics `U_{(j,n)}`, maximal gap `Δ_n`, empirical measures `P_n`, interval-union
  collections `𝒜_k`, and the almost-sure Glivenko-Cantelli event `ℰ`.
* `Papers.«arxiv-2306.04278».recInterval`, `Papers.«arxiv-2306.04278».recFirstIdx`,
  `Papers.«arxiv-2306.04278».recRel`, `Papers.«arxiv-2306.04278».recPhiK`,
  `Papers.«arxiv-2306.04278».recPhi`, `Papers.«arxiv-2306.04278».recPermuton`:
  random interval `ℐ_{x,y}`, first-arrival index `i_{x,y}`, random order `≺`, step approximations
  `φ_k`, limit map `φ`, and recursive separable permuton `μ^{rec}_p`.
* `Papers.«arxiv-2306.04278».permOfRel`, `Papers.«arxiv-2306.04278».recLambda`,
  `Papers.«arxiv-2306.04278».ΩMarkov`, `Papers.«arxiv-2306.04278».recMarkovMeasure`,
  `Papers.«arxiv-2306.04278».recSepPermPath`, `Papers.«arxiv-2306.04278».recSepPerm`:
  permutation representation `Perm(E, <, ≺)`, coupled realization `λ_n`, and Markovian recursive
  separable permutation chain `σ^{(n),p}`.
* `Papers.«arxiv-2306.04278».recCographStep`, `Papers.«arxiv-2306.04278».recCographPath`,
  `Papers.«arxiv-2306.04278».recCograph`, `Papers.«arxiv-2306.04278».recGraphon`,
  `Papers.«arxiv-2306.04278».recGraphonClass`, `Papers.«arxiv-2306.04278».betaGlueLaw`,
  `Papers.«arxiv-2306.04278».bottomLeftCornerSet`,
  `Papers.«arxiv-2306.04278».topLeftCornerSet`:
  Markovian cograph process `G^{(n),p}`, recursive cographon `W^{rec}_p`, intensity fixed-point
  operator `Ψ_p`, and corner-mass events `BL_ε` and `TL_ε`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Common Probability Space `(U_j)_{j ≥ 1}` and `(S_j)_{j ≥ 1}` -/

/-- Underlying sample space `(ℕ → ℝ) × (ℕ → Bool)` supporting independent uniform points and
Bernoulli signs. Coordinates `j ≥ 1` represent `U_j` and `S_j` respectively. -/
abbrev ΩSeq : Type := (ℕ → ℝ) × (ℕ → Bool)

/-- Product probability measure on `ΩSeq` making `(U_j)_{j ≥ 1}` i.i.d. uniform on `[0, 1]` and
`(S_j)_{j ≥ 1}` i.i.d. `Bernoulli(p)` on `{false, true}` (`true` represents `⊕` with probability
`p`, `false` represents `⊖` with probability `1 - p`). -/
def recProbMeasure (p : unitInterval) : Measure ΩSeq :=
  (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)

/-- Definitional unfolding of `recProbMeasure`. -/
theorem recProbMeasure_def (p : unitInterval) :
    recProbMeasure p =
      (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).prod
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  rfl

/-- `recProbMeasure p` is a probability measure for every `p ∈ [0, 1]`. -/
instance instIsProbabilityMeasureRecProbMeasure (p : unitInterval) :
    IsProbabilityMeasure (recProbMeasure p) := by
  rw [recProbMeasure_def]
  infer_instance

/-- Marginal of `recProbMeasure p` on the uniform sequence `ω.1`. -/
@[simp]
theorem map_fst_recProbMeasure (p : unitInterval) :
    (recProbMeasure p).map Prod.fst = Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure := by
  rw [recProbMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal of `recProbMeasure p` on the sign sequence `ω.2`. -/
@[simp]
theorem map_snd_recProbMeasure (p : unitInterval) :
    (recProbMeasure p).map Prod.snd =
      Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p := by
  rw [recProbMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `recProbMeasure p`, the uniform sequence `ω.1` and sign sequence `ω.2` are
independent. -/
theorem indepFun_fst_snd_recProbMeasure (p : unitInterval) :
    IndepFun (Prod.fst : ΩSeq → ℕ → ℝ) Prod.snd (recProbMeasure p) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, map_fst_recProbMeasure, map_snd_recProbMeasure,
    ← recProbMeasure_def]
  simp only [Prod.mk.eta]
  exact Measure.map_id

/-! ### 2. Order Statistics, Maximal Gap, Empirical Measures, and Glivenko-Cantelli Event -/

/-- Uniform coordinate with boundary convention `uVal u 0 = 0` and `uVal u j = u j` for
`j ≥ 1`. -/
def uVal (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else u j

@[simp]
theorem uVal_zero (u : ℕ → ℝ) : uVal u 0 = 0 := by
  simp [uVal]

@[simp]
theorem uVal_of_pos (u : ℕ → ℝ) {j : ℕ} (hj : 0 < j) : uVal u j = u j := by
  simp [uVal, hj.ne']

theorem uVal_succ (u : ℕ → ℝ) (j : ℕ) : uVal u (j + 1) = u (j + 1) := by
  simp [uVal]

/-- The `(n + 2)`-tuple `{U_0 = 0, U_1, ..., U_n, U_{-1} = 1}` indexed by `Fin (n + 2)`. -/
def uWithEnds (u : ℕ → ℝ) (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i.val = 0 then 0 else if i.val ≤ n then u i.val else 1

@[simp]
theorem uWithEnds_zero (u : ℕ → ℝ) (n : ℕ) : uWithEnds u n 0 = 0 := by
  simp [uWithEnds]

@[simp]
theorem uWithEnds_last (u : ℕ → ℝ) (n : ℕ) : uWithEnds u n (Fin.last (n + 1)) = 1 := by
  simp [uWithEnds]

theorem uWithEnds_mid (u : ℕ → ℝ) (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    uWithEnds u n ⟨j, by omega⟩ = u j := by
  simp [uWithEnds, Nat.ne_of_gt hj1, hjn]

theorem measurable_uWithEnds (n : ℕ) (i : Fin (n + 2)) :
    Measurable (fun u : ℕ → ℝ ↦ uWithEnds u n i) := by
  unfold uWithEnds
  split_ifs <;> [exact measurable_const; exact measurable_pi_apply _; exact measurable_const]

/-- Order statistics `U_{(0, n)} ≤ U_{(1, n)} ≤ ... ≤ U_{(n+1, n)}` of `{0, U_1, ..., U_n, 1}`.
-/
def uOrderStat (u : ℕ → ℝ) (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  uWithEnds u n (Tuple.sort (uWithEnds u n) j)

theorem uOrderStat_def (u : ℕ → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    uOrderStat u n j = uWithEnds u n (Tuple.sort (uWithEnds u n) j) := by
  rfl

theorem monotone_uOrderStat (u : ℕ → ℝ) (n : ℕ) : Monotone (uOrderStat u n) :=
  fun _ _ hab ↦ Tuple.monotone_sort (uWithEnds u n) hab

/-- Length `Δ_n = max_{1 ≤ j ≤ n + 1} (U_{(j, n)} - U_{(j - 1, n)})` of the largest interval in
`[0, 1] \ {U_1, ..., U_n}`. -/
def gapMax (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1))).sup' ⟨0, Finset.mem_univ _⟩ fun j ↦
    uOrderStat u n j.succ - uOrderStat u n j.castSucc

theorem gapMax_def (u : ℕ → ℝ) (n : ℕ) :
    gapMax u n =
      (Finset.univ : Finset (Fin (n + 1))).sup' ⟨0, Finset.mem_univ _⟩ fun j ↦
        uOrderStat u n j.succ - uOrderStat u n j.castSucc := by
  rfl

theorem gapMax_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ gapMax u n := by
  rw [gapMax_def]
  have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  refine le_trans ?_ (Finset.le_sup' (fun j : Fin (n + 1) ↦
    uOrderStat u n j.succ - uOrderStat u n j.castSucc) h0)
  exact sub_nonneg.mpr (monotone_uOrderStat u n (Fin.castSucc_le_succ 0))

theorem sub_le_gapMax (u : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    uOrderStat u n j.succ - uOrderStat u n j.castSucc ≤ gapMax u n := by
  rw [gapMax_def]
  exact Finset.le_sup' (fun i : Fin (n + 1) ↦
    uOrderStat u n i.succ - uOrderStat u n i.castSucc) (Finset.mem_univ j)

/-- Empirical measure `P_n = (1 / n) ∑_{j = 0}^{n - 1} δ_{U_j}` for `n ≥ 1` (and `0` for
`n = 0`). -/
def empMeas (u : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  if n = 0 then 0 else (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (uVal u j)

theorem empMeas_def (u : ℕ → ℝ) (n : ℕ) :
    empMeas u n =
      if n = 0 then 0 else (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (uVal u j) := by
  rfl

@[simp]
theorem empMeas_zero (u : ℕ → ℝ) : empMeas u 0 = 0 := by
  simp [empMeas]

theorem empMeas_of_pos (u : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    empMeas u n = (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (uVal u j) := by
  simp [empMeas, hn.ne']

instance instIsProbabilityMeasureEmpMeas (u : ℕ → ℝ) (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (empMeas u n) := by
  refine ⟨?_⟩
  rw [empMeas_of_pos u (NeZero.pos n), smul_apply, smul_eq_mul]
  have hsum : (∑ j ∈ Finset.range n, Measure.dirac (uVal u j)) Set.univ = n := by
    suffices h : ∀ s : Finset ℕ,
        (∑ j ∈ s, Measure.dirac (uVal u j)) Set.univ = s.card by
      simp [h (Finset.range n)]
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih,
        Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one, add_comm]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- Predicate characterizing order-interval subsets of `[0, 1]`. -/
def IsUnitIntervalSubset (J : Set ℝ) : Prop :=
  J ⊆ Set.Icc (0 : ℝ) 1 ∧ J.OrdConnected

theorem isUnitIntervalSubset_def (J : Set ℝ) :
    IsUnitIntervalSubset J ↔ J ⊆ Set.Icc (0 : ℝ) 1 ∧ J.OrdConnected := by
  rfl

theorem IsUnitIntervalSubset.subset_Icc {J : Set ℝ} (hJ : IsUnitIntervalSubset J) :
    J ⊆ Set.Icc (0 : ℝ) 1 :=
  hJ.1

theorem IsUnitIntervalSubset.ordConnected {J : Set ℝ} (hJ : IsUnitIntervalSubset J) :
    J.OrdConnected :=
  hJ.2

theorem IsUnitIntervalSubset.measurableSet {J : Set ℝ} (hJ : IsUnitIntervalSubset J) :
    MeasurableSet J :=
  hJ.2.measurableSet

/-- The collection `𝒜_k` of subsets of `[0, 1]` that are a disjoint union of at most `k`
intervals in `[0, 1]`. -/
def unionIntervals (k : ℕ) : Set (Set ℝ) :=
  {S : Set ℝ | ∃ m ≤ k, ∃ J : Fin m → Set ℝ,
    (∀ i, IsUnitIntervalSubset (J i)) ∧ Pairwise (Disjoint on J) ∧ S = ⋃ i, J i}

theorem unionIntervals_def (k : ℕ) (S : Set ℝ) :
    S ∈ unionIntervals k ↔
      ∃ m ≤ k, ∃ J : Fin m → Set ℝ,
        (∀ i, IsUnitIntervalSubset (J i)) ∧ Pairwise (Disjoint on J) ∧ S = ⋃ i, J i := by
  rfl

theorem unionIntervals_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    unionIntervals k₁ ⊆ unionIntervals k₂ := by
  rintro S ⟨m, hm, J, hJ, hdisj, rfl⟩
  exact ⟨m, hm.trans hk, J, hJ, hdisj, rfl⟩

/-- The almost-sure Glivenko-Cantelli event `ℰ` of equation (2): `(U_j)_{j ≥ 1}` lie in `(0, 1)`,
are pairwise distinct, and the empirical CDF of `U_1, ..., U_n` converges uniformly on `[0, 1]` to
`x`. -/
def goodEvent : Set (ℕ → ℝ) :=
  {u : ℕ → ℝ |
    (∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) ∧
    Function.Injective (fun j : ℕ ↦ u (j + 1)) ∧
    Tendsto (fun n : ℕ ↦
      sSup (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦
        |(x : ℝ) - ((n + 1 : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ (x : ℝ) then (1 : ℝ) else 0)|))
      atTop (𝓝 0)}

theorem goodEvent_def (u : ℕ → ℝ) :
    u ∈ goodEvent ↔
      (∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1) ∧
      Function.Injective (fun j : ℕ ↦ u (j + 1)) ∧
      Tendsto (fun n : ℕ ↦
        sSup (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦
          |(x : ℝ) - ((n + 1 : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (n + 1), if u (j + 1) ≤ (x : ℝ) then (1 : ℝ) else 0)|))
        atTop (𝓝 0) := by
  rfl

/-! ### 3. Random Interval, First Arrival Index, Random Order `≺`, `φ_k`, `φ`, and `μ^{rec}_p` -/

/-- Half-open interval `ℐ_{x, y} = (min x y, max x y]`. -/
def recInterval (x y : ℝ) : Set ℝ :=
  Set.Ioc (min x y) (max x y)

@[simp]
theorem recInterval_def (x y : ℝ) : recInterval x y = Set.Ioc (min x y) (max x y) := by
  rfl

theorem recInterval_comm (x y : ℝ) : recInterval x y = recInterval y x := by
  simp [recInterval, min_comm, max_comm]

theorem recInterval_self (x : ℝ) : recInterval x x = ∅ := by
  simp [recInterval]

theorem measurableSet_recInterval (x y : ℝ) : MeasurableSet (recInterval x y) :=
  measurableSet_Ioc

/-- First index `i_{x, y} = inf { j ≥ 1 : U_j ∈ ℐ_{x, y} }` in `ℕ∞` (`⊤` when empty). -/
def recFirstIdx (u : ℕ → ℝ) (x y : ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ u n ∈ recInterval x y ∧ k = n}

theorem recFirstIdx_def (u : ℕ → ℝ) (x y : ℝ) :
    recFirstIdx u x y = sInf {k : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ u n ∈ recInterval x y ∧ k = n} := by
  rfl

theorem recFirstIdx_comm (u : ℕ → ℝ) (x y : ℝ) : recFirstIdx u x y = recFirstIdx u y x := by
  rw [recFirstIdx_def, recFirstIdx_def]
  simp_rw [recInterval_comm x y]

@[simp]
theorem recFirstIdx_self (u : ℕ → ℝ) (x : ℝ) : recFirstIdx u x x = ⊤ := by
  simp [recFirstIdx]

theorem one_le_recFirstIdx (u : ℕ → ℝ) (x y : ℝ) : (1 : ℕ∞) ≤ recFirstIdx u x y := by
  refine le_sInf ?_
  rintro _ ⟨n, hn, _, rfl⟩
  exact Nat.cast_le.mpr hn

theorem recFirstIdx_le_of_mem (u : ℕ → ℝ) {x y : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hu : u n ∈ recInterval x y) : recFirstIdx u x y ≤ n :=
  sInf_le ⟨n, hn, hu, rfl⟩

theorem recFirstIdx_eq_coe_iff (u : ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    recFirstIdx u x y = n ↔
      1 ≤ n ∧ u n ∈ recInterval x y ∧ ∀ k, 1 ≤ k → k < n → u k ∉ recInterval x y := by
  constructor
  · intro h
    let S : Set ℕ∞ := {k : ℕ∞ | ∃ m : ℕ, 1 ≤ m ∧ u m ∈ recInterval x y ∧ k = m}
    have hmem : (n : ℕ∞) ∈ S := by
      by_contra hnot
      have hle_succ : (n + 1 : ℕ∞) ≤ sInf S := by
        refine le_sInf fun k hk ↦ ?_
        have hnk : (n : ℕ∞) ≤ k := h ▸ sInf_le hk
        have hne : (n : ℕ∞) ≠ k := fun heq ↦ hnot (heq ▸ hk)
        have hlt : (n : ℕ∞) < k := lt_of_le_of_ne hnk hne
        cases k with
        | top => simp
        | coe m =>
          have hm : n < m := Nat.cast_lt.mp hlt
          exact_mod_cast Nat.succ_le_of_lt hm
      have hsInf : sInf S = (n : ℕ∞) := h
      rw [hsInf] at hle_succ
      have hcast : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by simpa [Nat.cast_add] using hle_succ
      exact absurd (Nat.cast_le.mp hcast) (by omega)
    rcases hmem with ⟨m, hm1, hm_mem, hm_eq⟩
    have hmn : n = m := ENat.natCast_inj.mp hm_eq
    subst hmn
    refine ⟨hm1, hm_mem, fun k hk1 hkn hku ↦ ?_⟩
    have hle : recFirstIdx u x y ≤ k := recFirstIdx_le_of_mem u hk1 hku
    rw [h] at hle
    exact (Nat.cast_lt.mpr hkn).not_ge hle
  · rintro ⟨hn1, hnu, hprev⟩
    refine le_antisymm (recFirstIdx_le_of_mem u hn1 hnu) (le_sInf ?_)
    rintro _ ⟨k, hk1, hku, rfl⟩
    refine Nat.cast_le.mpr ?_
    by_contra hlt
    exact hprev k hk1 (not_le.mp hlt) hku

theorem recFirstIdx_eq_top_iff (u : ℕ → ℝ) (x y : ℝ) :
    recFirstIdx u x y = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → u n ∉ recInterval x y := by
  rw [recFirstIdx_def, sInf_eq_top]
  constructor
  · intro h n hn hmem
    have := h n ⟨n, hn, hmem, rfl⟩
    exact ENat.natCast_ne_top n this
  · rintro h _ ⟨n, hn, hmem, rfl⟩
    exact absurd hmem (h n hn)

/-- The random relation `x ≺ y` on `[0, 1]`, corresponding to `(y - x) * S_{i_{x, y}} > 0`
(with `S_⊤ = 0`). -/
def recRel (u : ℕ → ℝ) (s : ℕ → Bool) (x y : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ n : ℕ, recFirstIdx u x y = n ∧ ((x < y ∧ s n = true) ∨ (y < x ∧ s n = false))

theorem recRel_def (u : ℕ → ℝ) (s : ℕ → Bool) (x y : ℝ) :
    recRel u s x y ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ n : ℕ, recFirstIdx u x y = n ∧ ((x < y ∧ s n = true) ∨ (y < x ∧ s n = false)) := by
  rfl

theorem recRel_irrefl (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) : ¬ recRel u s x x := by
  rintro ⟨_, _, n, _, ⟨hlt, _⟩ | ⟨hlt, _⟩⟩ <;> exact lt_irrefl x hlt

theorem recRel_asymm (u : ℕ → ℝ) (s : ℕ → Bool) {x y : ℝ} (hxy : recRel u s x y) :
    ¬ recRel u s y x := by
  rcases hxy with ⟨_, _, n, hn, ⟨hlt, hs⟩ | ⟨hlt, hs⟩⟩
  · rintro ⟨_, _, m, hm, ⟨hgt, _⟩ | ⟨_, hsf⟩⟩
    · exact lt_asymm hlt hgt
    · rw [recFirstIdx_comm] at hn
      have hnm : n = m := ENat.natCast_inj.mp (hn.symm.trans hm)
      subst hnm
      rw [hs] at hsf
      exact Bool.noConfusion hsf
  · rintro ⟨_, _, m, hm, ⟨_, hst⟩ | ⟨hgt, _⟩⟩
    · rw [recFirstIdx_comm] at hn
      have hnm : n = m := ENat.natCast_inj.mp (hn.symm.trans hm)
      subst hnm
      rw [hs] at hst
      exact Bool.noConfusion hst
    · exact lt_asymm hlt hgt

/-- Step-function approximation `φ_k(x) = Leb({y ∈ [0, 1] : y ≺ x ∧ i_{x, y} ≤ k})`. -/
def recPhiK (u : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ) (x : ℝ) : ℝ :=
  unitUniformMeasure.real {y : ℝ | recRel u s y x ∧ recFirstIdx u x y ≤ k}

theorem recPhiK_def (u : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ) (x : ℝ) :
    recPhiK u s k x = unitUniformMeasure.real {y : ℝ | recRel u s y x ∧ recFirstIdx u x y ≤ k} := by
  rfl

@[simp]
theorem recPhiK_zero (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) : recPhiK u s 0 x = 0 := by
  rw [recPhiK_def]
  have hemp : {y : ℝ | recRel u s y x ∧ recFirstIdx u x y ≤ (0 : ℕ)} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hle
    have h1 := one_le_recFirstIdx u x y
    have h0 := h1.trans hle
    exact absurd h0 (by decide)
  rw [hemp, measureReal_empty]

theorem recPhiK_nonneg (u : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ) (x : ℝ) : 0 ≤ recPhiK u s k x :=
  measureReal_nonneg

theorem recPhiK_le_one (u : ℕ → ℝ) (s : ℕ → Bool) (k : ℕ) (x : ℝ) : recPhiK u s k x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
    (by simp [measureReal_def])

theorem recPhiK_mono (u : ℕ → ℝ) (s : ℕ → Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ) :
    recPhiK u s k₁ x ≤ recPhiK u s k₂ x :=
  measureReal_mono
    (fun _ hy ↦ ⟨hy.1, hy.2.trans (Nat.cast_le.mpr hk)⟩)
    (measure_ne_top _ _)

/-- Order function `φ(x) = Leb({y ∈ [0, 1] : y ≺ x})` defined via `orderLevelFun`. -/
def recPhi (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) : ℝ :=
  orderLevelFun (recRel u s) x

theorem recPhi_def (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) :
    recPhi u s x = orderLevelFun (recRel u s) x := by
  rfl

theorem recPhi_nonneg (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) : 0 ≤ recPhi u s x :=
  orderLevelFun_nonneg (recRel u s) x

theorem recPhi_le_one (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) : recPhi u s x ≤ 1 :=
  orderLevelFun_le_one (recRel u s) x

theorem recPhi_mem_Icc (u : ℕ → ℝ) (s : ℕ → Bool) (x : ℝ) :
    recPhi u s x ∈ Set.Icc (0 : ℝ) 1 :=
  orderLevelFun_mem_Icc (recRel u s) x

/-- The **recursive separable permuton** `μ^{rec}_p` built from `(u, s)` via `Permuton.ofOrderRel`
on the continuum total-order locus (defaulting to `Permuton.id` off the full-measure locus). -/
def recPermuton (u : ℕ → ℝ) (s : ℕ → Bool) : Permuton := by
  classical
  exact if h : IsAEContinuumTotalOrder (recRel u s) then Permuton.ofOrderRel (recRel u s) h
    else Permuton.id

theorem recPermuton_def (u : ℕ → ℝ) (s : ℕ → Bool) :
    recPermuton u s = by
      classical
      exact if h : IsAEContinuumTotalOrder (recRel u s) then Permuton.ofOrderRel (recRel u s) h
        else Permuton.id := by
  rfl

theorem recPermuton_of_isAEContinuumTotalOrder {u : ℕ → ℝ} {s : ℕ → Bool}
    (h : IsAEContinuumTotalOrder (recRel u s)) :
    recPermuton u s = Permuton.ofOrderRel (recRel u s) h := by
  classical
  simp [recPermuton, h]

theorem toMeasure_recPermuton_of_isAEContinuumTotalOrder {u : ℕ → ℝ} {s : ℕ → Bool}
    (h : IsAEContinuumTotalOrder (recRel u s)) :
    (recPermuton u s).toMeasure = graphMeasure (recPhi u s) := by
  rw [recPermuton_of_isAEContinuumTotalOrder h, Permuton.toMeasure_ofOrderRel]
  rfl

/-! ### 4. Permutations `Perm(E, <, ≺)`, `λ_n`, and Markov Chain `σ^{(n),p}` -/

/-- The permutation `Perm(S, <, R)` associated to a nonempty finite subset `S ⊂ ℝ` and a second
order relation `R` (matching equation (4) whenever `R` is a strict total order on `S`). -/
def permOfRel (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop) : PatternPerm := by
  classical
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let rank : Fin S.card → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin S.card ↦ R (e j) (e i)).card
  exact if h : Function.Injective rank then
    PatternPerm.ofTuple (Finset.card_pos.mpr hS) rank h
  else PatternPerm.increasingPerm S.card (Finset.card_pos.mpr hS)

theorem permOfRel_def (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop) :
    permOfRel S hS R = by
      classical
      let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
      let rank : Fin S.card → ℕ := fun i ↦
        (Finset.univ.filter fun j : Fin S.card ↦ R (e j) (e i)).card
      exact if h : Function.Injective rank then
        PatternPerm.ofTuple (Finset.card_pos.mpr hS) rank h
      else PatternPerm.increasingPerm S.card (Finset.card_pos.mpr hS) := by
  rfl

@[simp]
theorem size_permOfRel (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop) :
    (permOfRel S hS R).size = S.card := by
  classical
  rw [permOfRel_def]
  dsimp only
  split_ifs <;> simp

/-- Coupled permutation `λ_n = Perm({U_0, ..., U_{n-1}}, <, ≺)` for `n ≥ 1` (defaulting to `1`
for `n = 0`). -/
def recLambda (u : ℕ → ℝ) (s : ℕ → Bool) (n : ℕ) : PatternPerm :=
  if _hn : 0 < n then
    let S := (Finset.range n).image (uVal u)
    if hS : S.Nonempty then permOfRel S hS (recRel u s) else PatternPerm.perm1
  else PatternPerm.perm1

theorem recLambda_def (u : ℕ → ℝ) (s : ℕ → Bool) (n : ℕ) :
    recLambda u s n =
      if _hn : 0 < n then
        let S := (Finset.range n).image (uVal u)
        if hS : S.Nonempty then permOfRel S hS (recRel u s) else PatternPerm.perm1
      else PatternPerm.perm1 := by
  rfl

@[simp]
theorem recLambda_zero (u : ℕ → ℝ) (s : ℕ → Bool) :
    recLambda u s 0 = PatternPerm.perm1 := by
  simp [recLambda]

@[simp]
theorem recLambda_one (u : ℕ → ℝ) (s : ℕ → Bool) :
    recLambda u s 1 = PatternPerm.perm1 := by
  rw [recLambda_def]
  simp only [Nat.one_pos, ↓reduceDIte, Finset.range_one, Finset.image_singleton]
  have hS : ({uVal u 0} : Finset ℝ).Nonempty := Finset.singleton_nonempty _
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  have hsz : (permOfRel {uVal u 0} hS (recRel u s)).size = 1 := by simp
  apply PatternPerm.eq_of_size_eq (by simp)
  intro i
  rw [Fin.val_eq_zero ((permOfRel {uVal u 0} hS (recRel u s)).perm i),
    Fin.val_eq_zero (PatternPerm.perm1.perm (i.cast (by simp)))]

/-- Underlying product space for the recursive inflation Markov chains `(σ^{(n),p})` and
`(G^{(n),p})`: at step `n`, choose uniform position `Fin (n + 1)` and `Bernoulli(p)` sign. -/
abbrev ΩMarkov : Type := ∀ n : ℕ, Fin (n + 1) × Bool

/-- Product probability measure on `ΩMarkov` with independent `Uniform(Fin (n + 1))` and
`Bernoulli(p)` steps. -/
def recMarkovMeasure (p : unitInterval) : Measure ΩMarkov :=
  Measure.infinitePi fun n : ℕ ↦
    (uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p)

theorem recMarkovMeasure_def (p : unitInterval) :
    recMarkovMeasure p =
      Measure.infinitePi fun n : ℕ ↦
        (uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p) := by
  rfl

instance instIsProbabilityMeasureRecMarkovMeasure (p : unitInterval) :
    IsProbabilityMeasure (recMarkovMeasure p) := by
  have : ∀ n : ℕ, IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p)) := by
    intro n
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (n + 1)))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    infer_instance
  rw [recMarkovMeasure_def]
  infer_instance

private def recSepPermPathAux (c : ΩMarkov) : (n : ℕ) → {π : PatternPerm // π.size = n + 1}
  | 0 => ⟨PatternPerm.perm1, rfl⟩
  | n + 1 =>
    let prev := recSepPermPathAux c n
    ⟨prev.1.inflate (c n).2 ((c n).1.cast prev.2.symm),
      by rw [PatternPerm.size_inflate, prev.2]⟩

/-- Recursive separable permutation Markov process `σ^{(n + 1), p}` indexed by `n : ℕ` (so
index `n` has size `n + 1`, starting at `1` for `n = 0`). -/
def recSepPermPath (c : ΩMarkov) (n : ℕ) : PatternPerm :=
  (recSepPermPathAux c n).1

@[simp]
theorem size_recSepPermPath (c : ΩMarkov) (n : ℕ) : (recSepPermPath c n).size = n + 1 :=
  (recSepPermPathAux c n).2

@[simp]
theorem recSepPermPath_zero (c : ΩMarkov) : recSepPermPath c 0 = PatternPerm.perm1 := by
  rfl

theorem recSepPermPath_succ (c : ΩMarkov) (n : ℕ) :
    recSepPermPath c (n + 1) =
      (recSepPermPath c n).inflate (c n).2
        ((c n).1.cast (size_recSepPermPath c n).symm) := by
  rfl

/-- Recursive separable permutation `σ^{(n),p}` of size `n ≥ 1` (and `perm1` at `n = 0`). -/
def recSepPerm (c : ΩMarkov) (n : ℕ) : PatternPerm :=
  if n = 0 then PatternPerm.perm1 else recSepPermPath c (n - 1)

@[simp]
theorem recSepPerm_zero (c : ΩMarkov) : recSepPerm c 0 = PatternPerm.perm1 := by
  simp [recSepPerm]

@[simp]
theorem recSepPerm_one (c : ΩMarkov) : recSepPerm c 1 = PatternPerm.perm1 := by
  simp [recSepPerm]

theorem recSepPerm_succ (c : ΩMarkov) (n : ℕ) : recSepPerm c (n + 1) = recSepPermPath c n := by
  simp [recSepPerm]

theorem size_recSepPerm (c : ΩMarkov) {n : ℕ} (hn : 0 < n) : (recSepPerm c n).size = n := by
  cases n with
  | zero => omega
  | succ m => simp [recSepPerm_succ]

/-! ### 5. Markov Cograph Process `G^{(n),p}` and Recursive Cographon `W^{rec}_p` -/

/-- One vertex-duplication step of the recursive cograph chain: add a new vertex `Fin.last n` with
the same neighbors as `v`, adjacent to `v` iff `s = false` (probability `1 - p`). -/
def recCographStep {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (s : Bool) :
    SimpleGraph (Fin (n + 1)) where
  Adj i j :=
    if hi : i.val < n then
      if hj : j.val < n then G.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else (i.val = v.val ∧ s = false) ∨ (i.val ≠ v.val ∧ G.Adj v ⟨i.val, hi⟩)
    else
      if hj : j.val < n then (j.val = v.val ∧ s = false) ∨ (j.val ≠ v.val ∧ G.Adj v ⟨j.val, hj⟩)
      else False
  symm := ⟨fun i j h ↦ by
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp only [hi, hj, ↓reduceDIte] at h ⊢
    · exact h.symm
    all_goals exact h⟩
  loopless := ⟨fun i ↦ by
    by_cases hi : i.val < n <;> simp only [hi, ↓reduceDIte]
    · exact G.loopless.irrefl _
    · exact not_false⟩

theorem recCographStep_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (s : Bool)
    (i j : Fin (n + 1)) :
    (recCographStep G v s).Adj i j ↔
      if hi : i.val < n then
        if hj : j.val < n then G.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else (i.val = v.val ∧ s = false) ∨ (i.val ≠ v.val ∧ G.Adj v ⟨i.val, hi⟩)
      else
        if hj : j.val < n then
          (j.val = v.val ∧ s = false) ∨ (j.val ≠ v.val ∧ G.Adj v ⟨j.val, hj⟩)
        else False := by
  rfl

/-- Recursive cograph Markov process `G^{(n + 1), p}` on `Fin (n + 1)`. -/
def recCographPath (c : ΩMarkov) : (n : ℕ) → SimpleGraph (Fin (n + 1))
  | 0 => ⊥
  | n + 1 => recCographStep (recCographPath c n) (c n).1 (c n).2

@[simp]
theorem recCographPath_zero (c : ΩMarkov) : recCographPath c 0 = ⊥ := by
  rfl

theorem recCographPath_succ (c : ΩMarkov) (n : ℕ) :
    recCographPath c (n + 1) = recCographStep (recCographPath c n) (c n).1 (c n).2 := by
  rfl

/-- Recursive cograph `G^{(n), p}` of size `n ≥ 1` on `Fin n` (and `⊥` at `n = 0`). -/
def recCograph (c : ΩMarkov) (n : ℕ) : SimpleGraph (Fin n) :=
  match n with
  | 0 => ⊥
  | m + 1 => recCographPath c m

@[simp]
theorem recCograph_zero (c : ΩMarkov) : recCograph c 0 = ⊥ := by
  rfl

@[simp]
theorem recCograph_succ (c : ΩMarkov) (n : ℕ) : recCograph c (n + 1) = recCographPath c n := by
  rfl

/-- Joint Borel measurability of `((u, s), (x, y)) ↦ recRel u s x y`. -/
theorem measurableSet_recRel_joint :
    MeasurableSet {q : ΩSeq × ℝ × ℝ | recRel q.1.1 q.1.2 q.2.1 q.2.2} := by
  have hu : ∀ k : ℕ, Measurable (fun q : ΩSeq × ℝ × ℝ ↦ q.1.1 k) := fun k ↦
    (measurable_pi_apply k).comp measurable_fst.fst
  have hs : ∀ k : ℕ, Measurable (fun q : ΩSeq × ℝ × ℝ ↦ q.1.2 k) := fun k ↦
    (measurable_pi_apply k).comp measurable_fst.snd
  have hx : Measurable (fun q : ΩSeq × ℝ × ℝ ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : ΩSeq × ℝ × ℝ ↦ q.2.2) := measurable_snd.comp measurable_snd
  have hmemIoc : ∀ k : ℕ,
      MeasurableSet {q : ΩSeq × ℝ × ℝ | q.1.1 k ∈ recInterval q.2.1 q.2.2} := by
    intro k
    have hset : {q : ΩSeq × ℝ × ℝ | q.1.1 k ∈ recInterval q.2.1 q.2.2} =
        {q | min q.2.1 q.2.2 < q.1.1 k} ∩ {q | q.1.1 k ≤ max q.2.1 q.2.2} := by
      ext q
      simp [recInterval, Set.mem_Ioc]
    rw [hset]
    exact (measurableSet_lt (hx.min hy) (hu k)).inter (measurableSet_le (hu k) (hx.max hy))
  have hidx : ∀ n : ℕ,
      MeasurableSet {q : ΩSeq × ℝ × ℝ | recFirstIdx q.1.1 q.2.1 q.2.2 = n} := by
    intro n
    have hset : {q : ΩSeq × ℝ × ℝ | recFirstIdx q.1.1 q.2.1 q.2.2 = n} =
        ({q | 1 ≤ n} ∩ {q | q.1.1 n ∈ recInterval q.2.1 q.2.2}) ∩
          ⋂ k ∈ Finset.Ico 1 n, {q | q.1.1 k ∈ recInterval q.2.1 q.2.2}ᶜ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
        Set.mem_compl_iff, recFirstIdx_eq_coe_iff]
      tauto
    rw [hset]
    refine ((MeasurableSet.const _).inter (hmemIoc n)).inter ?_
    exact Finset.measurableSet_biInter (Finset.Ico 1 n) fun k _ ↦ (hmemIoc k).compl
  have hfull : {q : ΩSeq × ℝ × ℝ | recRel q.1.1 q.1.2 q.2.1 q.2.2} =
      ({q | q.2.1 ∈ Set.Icc (0 : ℝ) 1} ∩ {q | q.2.2 ∈ Set.Icc (0 : ℝ) 1}) ∩
        ⋃ n : ℕ, {q | recFirstIdx q.1.1 q.2.1 q.2.2 = n} ∩
          (({q | q.2.1 < q.2.2} ∩ {q | q.1.2 n = true}) ∪
            ({q | q.2.2 < q.2.1} ∩ {q | q.1.2 n = false})) := by
    ext q
    simp [recRel, and_assoc]
  rw [hfull]
  refine ((measurableSet_Icc.preimage hx).inter (measurableSet_Icc.preimage hy)).inter ?_
  refine MeasurableSet.iUnion fun n ↦ (hidx n).inter ?_
  exact ((measurableSet_lt hx hy).inter (measurableSet_eq_fun (hs n) measurable_const)).union
    ((measurableSet_lt hy hx).inter (measurableSet_eq_fun (hs n) measurable_const))

theorem measurableSet_recRel (u : ℕ → ℝ) (s : ℕ → Bool) :
    MeasurableSet {p : ℝ × ℝ | recRel u s p.1 p.2} :=
  measurableSet_recRel_joint.preimage (measurable_const (a := (u, s)) |>.prodMk measurable_id)

/-- The **recursive cographon** `W^{rec}(u, s)` as a `{0, 1}`-valued symmetric kernel on
`(I, volume)`. -/
def recGraphon (u : ℕ → ℝ) (s : ℕ → Bool) :
    TauCeti.DenseGraphLimits.Graphon I (volume : Measure I) where
  toFun x y := by
    classical
    exact if (x < y ∧ recRel u s (y : ℝ) (x : ℝ)) ∨
      (y < x ∧ recRel u s (x : ℝ) (y : ℝ)) then 1 else 0
  symm' _ _ := by classical simp only [or_comm]
  meas' := by
    classical
    have hxy : Measurable (fun p : I × I ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
      (continuous_subtype_val.measurable.comp measurable_fst).prodMk
        (continuous_subtype_val.measurable.comp measurable_snd)
    have hyx : Measurable (fun p : I × I ↦ ((p.2 : ℝ), (p.1 : ℝ))) :=
      (continuous_subtype_val.measurable.comp measurable_snd).prodMk
        (continuous_subtype_val.measurable.comp measurable_fst)
    have h1 := (measurableSet_lt measurable_fst measurable_snd).inter
      ((measurableSet_recRel u s).preimage hyx)
    have h2 := (measurableSet_lt measurable_snd measurable_fst).inter
      ((measurableSet_recRel u s).preimage hxy)
    exact Measurable.ite (h1.union h2) measurable_const measurable_const
  bdd' := ⟨1, fun _ _ ↦ by classical split_ifs <;> norm_num⟩
  mem01' _ _ := by
    classical
    split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩]

@[simp]
theorem recGraphon_apply (u : ℕ → ℝ) (s : ℕ → Bool) (x y : I) :
    recGraphon u s x y = by
      classical
      exact if (x < y ∧ recRel u s (y : ℝ) (x : ℝ)) ∨
        (y < x ∧ recRel u s (x : ℝ) (y : ℝ)) then 1 else 0 := by
  rfl

/-- The **recursive cographon** equivalence class `W^{rec}_p` in `GraphonSpaceI`. -/
def recGraphonClass (u : ℕ → ℝ) (s : ℕ → Bool) : TauCeti.DenseGraphLimits.GraphonSpaceI :=
  SeparationQuotient.mk (recGraphon u s)

theorem recGraphonClass_def (u : ℕ → ℝ) (s : ℕ → Bool) :
    recGraphonClass u s = SeparationQuotient.mk (recGraphon u s) := by
  rfl

/-! ### 6. Intensity Fixed-Point Map `Ψ_p` and Corner Events `BL_ε`, `TL_ε` -/

private lemma betaGlue_mem_I (b : Bool) (v x : I) :
    (if b then (v : ℝ) else 0) + (1 - (v : ℝ)) * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- Pointwise coupling map `(b, v, x) ↦ b * v + (1 - v) * x` on `[0, 1]`. -/
def betaGlueFun (b : Bool) (v x : I) : I :=
  ⟨(if b then (v : ℝ) else 0) + (1 - (v : ℝ)) * (x : ℝ), betaGlue_mem_I b v x⟩

@[simp]
theorem coe_betaGlueFun (b : Bool) (v x : I) :
    (betaGlueFun b v x : ℝ) = (if b then (v : ℝ) else 0) + (1 - (v : ℝ)) * (x : ℝ) := by
  rfl

theorem measurable_betaGlueFun :
    Measurable (fun q : (Bool × I) × I ↦ betaGlueFun q.1.1 q.1.2 q.2) := by
  have hb : Measurable (fun q : (Bool × I) × I ↦ if q.1.1 then (q.1.2 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)
      (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst))
      measurable_const
  have hv : Measurable (fun q : (Bool × I) × I ↦ (q.1.2 : ℝ)) :=
    continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun q : (Bool × I) × I ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.measurable.comp measurable_snd
  exact Measurable.subtype_mk (hb.add ((measurable_const.sub hv).mul hx))

/-- Distributional operator `Ψ_p : ℳ_1([0, 1]) → ℳ_1([0, 1])` sending `ν` to the law of
`B * V + (1 - V) * X` for independent `B ~ Bernoulli(p)`, `V ~ Unif([0, 1])`, `X ~ ν`. -/
def betaGlueLaw (p : unitInterval) (ν : TauCeti.WassersteinSpace 1 I) :
    TauCeti.WassersteinSpace 1 I :=
  let η : Measure (Bool × I) := (bernoulliMeasure true false p).prod (volume : Measure I)
  let law : Measure I := (η.prod ((ν : ProbabilityMeasure I) : Measure I)).map
    fun q ↦ betaGlueFun q.1.1 q.1.2 q.2
  have : IsProbabilityMeasure law :=
    (Measure.isProbabilityMeasure_map_iff measurable_betaGlueFun.aemeasurable).mpr inferInstance
  TauCeti.WassersteinSpace.mk law.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : I) isCompact_univ.isBounded
      (Eventually.of_forall fun _ ↦ Set.mem_univ _))

theorem toMeasure_betaGlueLaw (p : unitInterval) (ν : TauCeti.WassersteinSpace 1 I) :
    ((betaGlueLaw p ν : ProbabilityMeasure I) : Measure I) =
      (((bernoulliMeasure true false p).prod (volume : Measure I)).prod
          ((ν : ProbabilityMeasure I) : Measure I)).map
        (fun q ↦ betaGlueFun q.1.1 q.1.2 q.2) := by
  dsimp only [betaGlueLaw]
  rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]

/-- Bottom-left corner positivity event `BL_ε = { μ ∈ 𝒫 : μ([0, ε]^2) > 0 }`. -/
def bottomLeftCornerSet (ε : ℝ) : Set Permuton :=
  {μ : Permuton | 0 < μ.toMeasure (Set.Icc 0 ε ×ˢ Set.Icc 0 ε)}

theorem mem_bottomLeftCornerSet_iff {ε : ℝ} {μ : Permuton} :
    μ ∈ bottomLeftCornerSet ε ↔ 0 < μ.toMeasure (Set.Icc 0 ε ×ˢ Set.Icc 0 ε) := by
  rfl

/-- Top-left corner positivity event `TL_ε = { μ ∈ 𝒫 : μ([0, ε] × [1 - ε, 1]) > 0 }`. -/
def topLeftCornerSet (ε : ℝ) : Set Permuton :=
  {μ : Permuton | 0 < μ.toMeasure (Set.Icc 0 ε ×ˢ Set.Icc (1 - ε) 1)}

theorem mem_topLeftCornerSet_iff {ε : ℝ} {μ : Permuton} :
    μ ∈ topLeftCornerSet ε ↔ 0 < μ.toMeasure (Set.Icc 0 ε ×ˢ Set.Icc (1 - ε) 1) := by
  rfl

end Papers.arxiv_2306_04278
