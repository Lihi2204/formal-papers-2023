module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Discrete-Time Markov Chains and Path Measures

This module formalizes discrete-time Markov chains (Definition 1, `def:dtmc`, `main.tex:582-596`),
their infinite/finite paths, cylinder sets, reachability, the Ionescu–Tulcea path probability
space via `TauCeti.Probability.markovChainLaw`, Bellman recursions for `Next` and `Until`, and
finite DTMC composition (Definition 6, `main.tex:706-708`) for `arXiv:2307.05282`.

## Main definitions

* `Papers.arxiv_2307_05282.pmfPi`: Independent `Fin n`-indexed product of `PMF`s on arbitrary
  (possibly infinite countable) state spaces.
* `Papers.arxiv_2307_05282.pmfOfReal`: Real-valued distribution constructor for `PMF`.
* `Papers.arxiv_2307_05282.DTMC`: Discrete-time Markov chains built directly on
  `Cslib.Probability.MarkovChain`.
* `Papers.arxiv_2307_05282.DTMC.pathMeasure`, `DTMC.pathProb`: The path probability measure
  `Pr_s^D` constructed from `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2307_05282.DTMC.Paths`, `DTMC.FinitePath`, `DTMC.cylinder`, `DTMC.Reachable`,
  `DTMC.untilEvent`, `DTMC.compose`.

## Main results

* `Papers.arxiv_2307_05282.DTMC.pathMeasure_cylinder`, `DTMC.pathProb_finitePath`: Cylinder
  probability equals the product of transition probabilities along a finite path (`main.tex:596`).
* `Papers.arxiv_2307_05282.DTMC.pathMeasure_shift`: One-step Markov expansion for path events.
* `Papers.arxiv_2307_05282.DTMC.pathMeasure_until_step`, `DTMC.pathProb_until_pos_iff`:
  Bellman recursion and reachability characterization for `Until` probabilities.
* `Papers.arxiv_2307_05282.DTMC.pathMeasure_map_comp`: Probabilistic bisimulation / lumping
  transfer for `pathMeasure`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_05282

/-! ### Private measure-theory utilities -/

private theorem measure_inter_eq_of_compl_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E S : Set Ω} (hS : MeasurableSet S) (hcompl : μ Sᶜ = 0) :
    μ (E ∩ S) = μ E := by
  have hdiff : μ (E \ S) = 0 := measure_mono_null (Set.sdiff_subset_iff.2 (by simp)) hcompl
  have hadd := measure_inter_add_sdiff E hS (μ := μ)
  rw [hdiff, add_zero] at hadd
  exact hadd

private theorem lintegral_pmf_toMeasure {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂p.toMeasure = ∑' a, p a * f a := by
  have hsum : p.toMeasure = Measure.sum (fun x : p.support => p x.1 • Measure.dirac x.1) := by
    ext s hs
    rw [PMF.toMeasure_apply _ hs, Measure.sum_apply _ hs]
    have hdir : ∀ x : p.support, (p x.1 • Measure.dirac x.1) s = s.indicator p x.1 := by
      intro x
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases hx : x.1 ∈ s <;> simp [Set.indicator, hx]
    simp_rw [hdir]
    rw [← tsum_subtype_eq_of_support_subset (s := p.support)]
    intro a ha
    by_contra hnot
    have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using hnot
    have hind0 : s.indicator p a = 0 := by
      by_cases hs' : a ∈ s <;> simp [Set.indicator, hs', hp0]
    exact ha hind0
  rw [hsum, lintegral_sum_measure]
  have hterm : ∀ x : p.support,
      (∫⁻ a, f a ∂(p x.1 • Measure.dirac x.1)) = p x.1 * f x.1 := by
    intro x
    rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]
  simp_rw [hterm]
  exact tsum_subtype_eq_of_support_subset (f := fun a => p a * f a) fun a ha => by
    by_contra hnot
    have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using hnot
    exact ha (by simp [hp0])

private theorem measurableSet_top {α : Type*} (s : Set α) :
    @MeasurableSet α ⊤ s := trivial

private theorem measurableSet_prod_countable {α β : Type*} [Countable α] [Countable β]
    (s : Set (α × β)) :
    @MeasurableSet (α × β) (@Prod.instMeasurableSpace α β ⊤ ⊤) s := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact Set.Countable.measurableSet (Set.to_countable s)

/-! ### Auxiliary product PMF for arbitrary countable families -/

/-- Independent product of a finite `Fin n`-indexed family of `PMF`s on arbitrary (possibly
infinite countable) coordinate types. -/
def pmfPi {n : ℕ} {α : Fin n → Type*} (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  match n with
  | 0 => PMF.pure (fun i => i.elim0)
  | n + 1 =>
    (p 0).bind fun x₀ =>
      (pmfPi (fun i : Fin n => p i.succ)).map fun xs => Fin.cons x₀ xs

/-- Coordinatewise mass formula for `pmfPi`. -/
@[simp]
theorem pmfPi_apply {n : ℕ} {α : Fin n → Type*} (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    pmfPi p x = ∏ i : Fin n, p i (x i) := by
  induction n with
  | zero =>
    have hx : x = fun i => i.elim0 := funext fun i => i.elim0
    subst hx
    simp [pmfPi]
  | succ n ih =>
    simp only [pmfPi, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single (x 0)]
    · rw [tsum_eq_single (Fin.tail x)]
      · simp only [Fin.cons_self_tail, ↓reduceIte, ih, Fin.prod_univ_succ]
        rfl
      · intro xs hxs
        split_ifs with heq
        · exfalso
          apply hxs
          have := congrArg Fin.tail heq
          simpa using this.symm
        · rfl
    · intro a ha
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun xs => ?_)
      split_ifs with heq
      · exfalso
        apply ha
        have := congrFun heq 0
        simpa using this.symm
      · rfl

/-- Product of `PMF`s on `Fin n`-indexed types agrees with `Cslib.Probability.PMF.pi` when every
coordinate type is finite. -/
theorem pmfPi_eq_cslib_pi {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) : pmfPi p = Cslib.Probability.PMF.pi p := by
  ext x
  simp [pmfPi_apply, Cslib.Probability.PMF.pi_apply]

/-- Marginal of `pmfPi` on coordinate `i` equals `p i`. -/
@[simp]
theorem pmfPi_map_eval {n : ℕ} {α : Fin n → Type*} (p : ∀ i, PMF (α i)) (i : Fin n) :
    (pmfPi p).map (fun x => x i) = p i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [pmfPi, PMF.map_bind, PMF.map_comp]
      have h : ∀ x₀ : α 0,
          (pmfPi (fun j : Fin n => p j.succ)).map ((fun x : ∀ j, α j => x 0) ∘ Fin.cons x₀) =
            PMF.pure x₀ := by
        intro x₀
        have hc : ((fun x : ∀ j, α j => x 0) ∘ Fin.cons x₀) = Function.const _ x₀ := rfl
        rw [hc, PMF.map_const]
      simp_rw [h]
      exact PMF.bind_pure _
    · intro j
      simp only [pmfPi, PMF.map_bind, PMF.map_comp]
      have hc : ∀ x₀ : α 0,
          ((fun x : ∀ k, α k => x j.succ) ∘ Fin.cons x₀) = fun xs => xs j := by
        intro x₀; funext xs; rfl
      simp_rw [hc, ih]
      exact PMF.bind_const _ _

/-! ### Helper for converting nonnegative real distributions to `PMF` -/

/-- Build a `PMF` on a finite type from nonnegative reals summing to `1`. -/
def pmfOfReal {α : Type*} [Fintype α] (f : α → ℝ) (hnonneg : ∀ a, 0 ≤ f a)
    (hsum : ∑ a, f a = 1) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (f a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hnonneg a), hsum, ENNReal.ofReal_one])

@[simp]
theorem pmfOfReal_apply {α : Type*} [Fintype α] (f : α → ℝ) (hnonneg : ∀ a, 0 ≤ f a)
    (hsum : ∑ a, f a = 1) (a : α) :
    pmfOfReal f hnonneg hsum a = ENNReal.ofReal (f a) := by
  unfold pmfOfReal; rfl

theorem pmfOfReal_toReal {α : Type*} [Fintype α] (f : α → ℝ) (hnonneg : ∀ a, 0 ≤ f a)
    (hsum : ∑ a, f a = 1) (a : α) :
    (pmfOfReal f hnonneg hsum a).toReal = f a := by
  rw [pmfOfReal_apply, ENNReal.toReal_ofReal (hnonneg a)]

/-! ### Definition 1: Discrete-Time Markov Chains (`def:dtmc`) -/

/-- A discrete-time Markov chain (DTMC) `D = (S, AP, L, P)` (Definition 1, `def:dtmc`,
`main.tex:582-585`). The transition structure reuses `Cslib.Probability.MarkovChain S`
(so both finite DTMCs and countable induced DTMCs from Definition 5 share one carrier). -/
@[ext]
structure DTMC (S : Type*) (AP : Type*) where
  /-- The underlying transition probability kernel `S → PMF S`. -/
  chain : Cslib.Probability.MarkovChain S
  /-- The atomic-proposition labeling function `L : S → 2^AP`. -/
  label : S → Set AP

namespace DTMC

variable {S AP : Type*}

/-- Transition probability `P(s, s')` as a real number in `[0, 1]`. -/
def prob (D : DTMC S AP) (s s' : S) : ℝ :=
  (D.chain s s').toReal

theorem prob_eq_toReal (D : DTMC S AP) (s s' : S) :
    D.prob s s' = (D.chain s s').toReal := by
  unfold prob; rfl

/-- Construct a finite-state DTMC directly from a real-valued transition probability function
satisfying Definition 1 (`def:dtmc`). -/
def ofRealProb [Fintype S] (label : S → Set AP) (P : S → S → ℝ)
    (hnonneg : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1) : DTMC S AP where
  chain := ⟨fun s => pmfOfReal (P s) (hnonneg s) (hsum s)⟩
  label := label

@[simp]
theorem ofRealProb_prob [Fintype S] (label : S → Set AP) (P : S → S → ℝ)
    (hnonneg : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1) (s s' : S) :
    (ofRealProb label P hnonneg hsum).prob s s' = P s s' := by
  unfold prob ofRealProb
  exact pmfOfReal_toReal (P s) (hnonneg s) (hsum s) s'

@[simp]
theorem ofRealProb_label [Fintype S] (label : S → Set AP) (P : S → S → ℝ)
    (hnonneg : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1) (s : S) :
    (ofRealProb label P hnonneg hsum).label s = label s := by
  unfold ofRealProb; rfl

theorem prob_nonneg (D : DTMC S AP) (s s' : S) : 0 ≤ D.prob s s' :=
  ENNReal.toReal_nonneg

theorem prob_le_one (D : DTMC S AP) (s s' : S) : D.prob s s' ≤ 1 := by
  unfold prob
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (D.chain s).coe_le_one s')

theorem ofReal_prob (D : DTMC S AP) (s s' : S) :
    ENNReal.ofReal (D.prob s s') = D.chain s s' :=
  ENNReal.ofReal_toReal ((D.chain s).apply_ne_top s')

theorem prob_pos_iff (D : DTMC S AP) (s s' : S) :
    0 < D.prob s s' ↔ D.chain s s' ≠ 0 := by
  unfold prob
  rw [ENNReal.toReal_pos_iff]
  exact ⟨fun h => ne_of_gt h.1, fun h => ⟨pos_iff_ne_zero.mpr h, (D.chain s).apply_lt_top s'⟩⟩

theorem sum_prob_eq_one [Fintype S] (D : DTMC S AP) (s : S) :
    ∑ s' : S, D.prob s s' = 1 := by
  have h1 : ∑ s' : S, D.chain s s' = 1 := by
    simpa only [tsum_fintype] using (D.chain s).tsum_coe
  have htop : ∀ s' ∈ (Finset.univ : Finset S), D.chain s s' ≠ ⊤ :=
    fun s' _ => (D.chain s).apply_ne_top s'
  unfold prob
  rw [← ENNReal.toReal_sum htop, h1, ENNReal.toReal_one]

/-- The product measurable space on path space `ℕ → S` induced by the discrete σ-algebra on `S`. -/
abbrev pathMS (α : Type*) : MeasurableSpace (ℕ → α) :=
  @MeasurableSpace.pi ℕ (fun _ => α) (fun _ => ⊤)

/-- The transition probability kernel `S ⇝ S` of a DTMC with respect to the discrete σ-algebra. -/
def toKernel (D : DTMC S AP) : @Kernel S S ⊤ ⊤ :=
  let _ : MeasurableSpace S := ⊤
  { toFun := fun s => (D.chain s).toMeasure
    measurable' := by
      let _ : MeasurableSpace S := ⊤
      exact Measurable.of_discrete }

instance isMarkovKernel_toKernel (D : DTMC S AP) :
    @IsMarkovKernel S S ⊤ ⊤ D.toKernel := by
  let _ : MeasurableSpace S := ⊤
  exact ⟨fun s => PMF.toMeasure.isProbabilityMeasure (D.chain s)⟩

/-- The probability measure `Pr_s^D` on infinite paths `ℕ → S` starting in state `s`
(`main.tex:588-596`), constructed via `TauCeti.Probability.markovChainLaw`. -/
def pathMeasure (D : DTMC S AP) (s : S) : @Measure (ℕ → S) (pathMS S) :=
  @TauCeti.Probability.markovChainLaw S ⊤ (@Measure.dirac S ⊤ s) D.toKernel
    (isMarkovKernel_toKernel D)

instance isProbabilityMeasure_pathMeasure (D : DTMC S AP) (s : S) :
    @IsProbabilityMeasure (ℕ → S) (pathMS S) (D.pathMeasure s) := by
  let _ : MeasurableSpace S := ⊤
  unfold pathMeasure
  infer_instance

/-- Real-valued path probability `Pr_s^D(E) ∈ [0, 1]`. -/
def pathProb (D : DTMC S AP) (s : S) (E : Set (ℕ → S)) : ℝ :=
  (D.pathMeasure s E).toReal

theorem pathProb_eq_toReal (D : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    D.pathProb s E = (D.pathMeasure s E).toReal := by
  unfold pathProb; rfl

theorem pathProb_nonneg (D : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    0 ≤ D.pathProb s E :=
  ENNReal.toReal_nonneg

theorem pathProb_le_one (D : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    D.pathProb s E ≤ 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure s) := isProbabilityMeasure_pathMeasure D s
  unfold pathProb
  have hle : D.pathMeasure s E ≤ 1 :=
    (measure_mono (Set.subset_univ E)).trans_eq measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- An infinite path starting in `s` with strictly positive transitions at every step
(`Paths_s^D`, `main.tex:586`). -/
def Paths (D : DTMC S AP) (s : S) : Set (ℕ → S) :=
  {π | π 0 = s ∧ ∀ i : ℕ, 0 < D.prob (π i) (π (i + 1))}

theorem mem_paths_iff (D : DTMC S AP) (s : S) (π : ℕ → S) :
    π ∈ D.Paths s ↔ π 0 = s ∧ ∀ i : ℕ, 0 < D.prob (π i) (π (i + 1)) := by
  unfold Paths; rfl

/-- A finite path of length `len` (`|π| = len`) starting in `s` (`fPaths_s^D`, `main.tex:586`). -/
structure FinitePath (D : DTMC S AP) (s : S) where
  /-- The number of transitions `|π| = len` (`main.tex:586`). -/
  len : ℕ
  /-- The sequence of `len + 1` states `s_0, ..., s_len`. -/
  states : Fin (len + 1) → S
  /-- The path starts at `s`. -/
  start_eq : states 0 = s
  /-- Every transition along the finite path has strictly positive probability. -/
  step_pos : ∀ i : Fin len, 0 < D.prob (states i.castSucc) (states i.succ)

/-- The cylinder set `Cyl^D(w)` of all infinite sequences having prefix `w` (`main.tex:587`). -/
def cylinder {k : ℕ} (w : Fin (k + 1) → S) : Set (ℕ → S) :=
  {π | ∀ i : Fin (k + 1), π i.1 = w i}

/-- Cylinder set of a finite path `w : FinitePath D s`. -/
def FinitePath.cyl {D : DTMC S AP} {s : S} (w : FinitePath D s) : Set (ℕ → S) :=
  cylinder w.states

/-- Reachability of state `t` from `s` in `D` (`main.tex:586`). -/
def Reachable (D : DTMC S AP) (s t : S) : Prop :=
  ∃ w : FinitePath D s, w.states (Fin.last w.len) = t

theorem reachable_iff (D : DTMC S AP) (s t : S) :
    D.Reachable s t ↔ ∃ w : FinitePath D s, w.states (Fin.last w.len) = t := by
  unfold Reachable; rfl

theorem reachable_refl (D : DTMC S AP) (s : S) : D.Reachable s s :=
  ⟨⟨0, fun _ => s, rfl, fun i => i.elim0⟩, rfl⟩

theorem reachable_step {D : DTMC S AP} {s t u : S}
    (h : D.Reachable s t) (hstep : 0 < D.prob t u) : D.Reachable s u := by
  rcases h with ⟨⟨k, f, hf0, hfpos⟩, hflast⟩
  change f (Fin.last k) = t at hflast
  refine ⟨⟨k + 1, Fin.snoc f u, ?_, ?_⟩, ?_⟩
  · simpa [Fin.snoc] using hf0
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hflast]
      exact hstep
    · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]
      exact hfpos j
  · simp

theorem reachable_trans {D : DTMC S AP} {s t u : S}
    (h₁ : D.Reachable s t) (h₂ : D.Reachable t u) : D.Reachable s u := by
  rcases h₂ with ⟨⟨k, f, hf0, hfpos⟩, hflast⟩
  change f (Fin.last k) = u at hflast
  suffices ∀ i : Fin (k + 1), D.Reachable s (f i) by
    rw [← hflast]
    exact this (Fin.last k)
  intro i
  induction i using Fin.induction with
  | zero => rw [hf0]; exact h₁
  | succ j ih => exact reachable_step ih (hfpos j)

/-- Cylinder sets are measurable in `pathMS S`. -/
theorem measurableSet_cylinder {k : ℕ} (w : Fin (k + 1) → S) :
    @MeasurableSet (ℕ → S) (pathMS S) (cylinder w) := by
  let _ : MeasurableSpace S := ⊤
  have h : cylinder w = (fun (π : ℕ → S) (i : Fin (k + 1)) => π i.1) ⁻¹' {w} := by
    ext π
    simp [cylinder, funext_iff]
  rw [h]
  exact (measurableSet_singleton w).preimage (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)

/-- Cylinder probability formula (`main.tex:596`): for any prefix `w : Fin (k + 1) → S`,
`Pr_s^D(Cyl(w))` equals `∏ i, P(w i, w (i + 1))` when `w 0 = s`, and `0` otherwise. -/
theorem pathMeasure_cylinder (D : DTMC S AP) (s : S) {k : ℕ} (w : Fin (k + 1) → S) :
    D.pathMeasure s (cylinder w) =
      (by classical exact if w 0 = s then 1 else 0) *
        ∏ i : Fin k, D.chain (w i.castSucc) (w i.succ) := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hpre : Measurable (fun (π : ℕ → S) (i : Fin (k + 1)) => π i.1) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.1
  have hcyl : cylinder w = (fun (π : ℕ → S) (i : Fin (k + 1)) => π i.1) ⁻¹' {w} := by
    ext π; simp [cylinder, funext_iff]
  rw [hcyl, ← Measure.map_apply hpre (measurableSet_singleton w)]
  unfold pathMeasure
  rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hdirac : (Measure.dirac s : Measure S) {w 0} = if w 0 = s then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : w 0 = s
    · subst h; simp
    · simp [Set.indicator, h, Ne.symm h]
  have hker : ∀ i : Fin k,
      D.toKernel (w i.castSucc) {w i.succ} = D.chain (w i.castSucc) (w i.succ) := by
    intro i
    change (D.chain (w i.castSucc)).toMeasure {w i.succ} = _
    exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  simp_rw [hdirac, hker]

/-- Real-valued cylinder probability formula for finite paths `w : FinitePath D s`
(`main.tex:596`): `Pr_s^D(Cyl(w)) = ∏ i, P(w_i, w_{i+1})`. -/
theorem pathProb_finitePath (D : DTMC S AP) {s : S} (w : FinitePath D s) :
    D.pathProb s w.cyl = ∏ i : Fin w.len, D.prob (w.states i.castSucc) (w.states i.succ) := by
  unfold pathProb FinitePath.cyl
  rw [pathMeasure_cylinder]
  simp only [w.start_eq, ↓reduceIte, one_mul, ENNReal.toReal_prod]
  rfl

/-- Every finite path starting at `s` has strictly positive cylinder probability. -/
theorem pathProb_finitePath_pos (D : DTMC S AP) {s : S} (w : FinitePath D s) :
    0 < D.pathProb s w.cyl := by
  rw [pathProb_finitePath]
  exact Finset.prod_pos fun i _ => w.step_pos i

/-- One-step shift map on infinite paths. -/
abbrev pathShift (π : ℕ → S) : ℕ → S := fun n => π (n + 1)

theorem measurable_pathShift :
    @Measurable (ℕ → S) (ℕ → S) (pathMS S) (pathMS S) pathShift := by
  let _ : MeasurableSpace S := ⊤
  exact measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)

/-- Pushforward of `D.pathMeasure s` under one-step shift equals the chain started from
`D.chain s`. -/
theorem pathMeasure_map_shift (D : DTMC S AP) (s : S) :
    let _ : MeasurableSpace S := ⊤
    (D.pathMeasure s).map pathShift =
      @TauCeti.Probability.markovChainLaw S ⊤ (D.chain s).toMeasure D.toKernel
        (isMarkovKernel_toKernel D) := by
  let _ : MeasurableSpace S := ⊤
  have hshift : pathShift = (TauCeti.Probability.shift S)^[1] := rfl
  rw [hshift]
  unfold pathMeasure
  dsimp only
  rw [Measure.markovChainLaw_map_shift_iterate]
  have hk1 : ((D.toKernel ^ 1 : Kernel S S) ∘ₘ Measure.dirac s) = (D.chain s).toMeasure := by
    rw [pow_one, Measure.dirac_bind (Kernel.measurable _)]
    rfl
  rw [hk1]

/-- **One-step Markov expansion** for any measurable event `E` on path space:
`Pr_s(shift ⁻¹' E) = ∑' s', P(s, s') * Pr_{s'}(E)`. -/
theorem pathMeasure_shift (D : DTMC S AP) (s : S) {E : Set (ℕ → S)}
    (hE : @MeasurableSet (ℕ → S) (pathMS S) E) :
    D.pathMeasure s (pathShift ⁻¹' E) =
      ∑' s' : S, D.chain s s' * D.pathMeasure s' E := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  rw [← Measure.map_apply (measurable_pathShift (S := S)) hE, pathMeasure_map_shift,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_pmf_toMeasure]
  refine tsum_congr fun s' => ?_
  rw [Kernel.markovChainKernel_apply]
  unfold pathMeasure
  rfl

/-- Real-valued one-step Markov expansion on a finite state space. -/
theorem pathProb_shift_fintype [Fintype S] (D : DTMC S AP) (s : S) {E : Set (ℕ → S)}
    (hE : @MeasurableSet (ℕ → S) (pathMS S) E) :
    D.pathProb s (pathShift ⁻¹' E) = ∑ s' : S, D.prob s s' * D.pathProb s' E := by
  let _ : MeasurableSpace S := ⊤
  have _ : ∀ s', IsProbabilityMeasure (D.pathMeasure s') := isProbabilityMeasure_pathMeasure D
  unfold pathProb prob
  rw [pathMeasure_shift D s hE, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s' _ => ENNReal.toReal_mul
  · intro s' _
    exact ENNReal.mul_ne_top ((D.chain s).apply_ne_top s') (measure_ne_top _ _)

/-- If every one-step transition has probability `0` of landing in `P`, then at every step `k + 1`
the probability of being in `P` is `0`. -/
theorem pathMeasure_eval_succ_eq_zero_of_step_zero (D : DTMC S AP) (s : S) (P : S → Prop)
    (hstep : ∀ x : S, (D.chain x).support ∩ {y | P y} = ∅) (k : ℕ) :
    D.pathMeasure s {π | P (π (k + 1))} = 0 := by
  let _ : MeasurableSpace S := ⊤
  have hker : ∀ x : S, D.toKernel x {y | P y} = 0 := by
    intro x
    change (D.chain x).toMeasure {y | P y} = 0
    rw [PMF.toMeasure_apply_eq_zero_iff _ (measurableSet_top _), Set.disjoint_iff_inter_eq_empty]
    exact hstep x
  have hfib : {π : ℕ → S | P (π (k + 1))} = Set.univ ∩ (fun π => π (k + 1)) ⁻¹' {y | P y} := by
    ext π; simp
  rw [hfib]
  unfold pathMeasure
  rw [Measure.markovChainLaw_inter_preimage_eval_succ _ _ k MeasurableSet.univ
    (measurableSet_top _)]
  simp [hker]

/-- One-step `Next` probability formula: `Pr_s({π | P (π 1)}) = ∑' s', P(s, s') * [P s']`. -/
theorem pathMeasure_next (D : DTMC S AP) (s : S) (P : S → Prop) [DecidablePred P] :
    D.pathMeasure s {π | P (π 1)} = ∑' s' : S, if P s' then D.chain s s' else 0 := by
  let _ : MeasurableSpace S := ⊤
  have hset : {π : ℕ → S | P (π 1)} = (fun π => π 1) ⁻¹' {s' | P s'} := rfl
  rw [hset, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_top _)]
  unfold pathMeasure
  rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
  change (D.chain s).toMeasure {s' | P s'} = _
  rw [PMF.toMeasure_apply _ (measurableSet_top _)]
  refine tsum_congr fun s' => ?_
  by_cases h : P s' <;> simp [Set.indicator, h]

/-- Real-valued one-step `Next` probability formula on a finite state space. -/
theorem pathProb_next_fintype [Fintype S] (D : DTMC S AP) (s : S) (P : S → Prop)
    [DecidablePred P] :
    D.pathProb s {π | P (π 1)} = ∑ s' : S, if P s' then D.prob s s' else 0 := by
  unfold pathProb prob
  rw [pathMeasure_next, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs <;> simp
  · intro s' _
    split_ifs
    · exact (D.chain s).apply_ne_top s'
    · exact ENNReal.zero_ne_top

/-- Almost every path under `D.pathMeasure s` starts at `s`. -/
theorem pathMeasure_start_eq_one (D : DTMC S AP) (s : S) :
    D.pathMeasure s {π | π 0 = s} = 1 := by
  let _ : MeasurableSpace S := ⊤
  have h : {π : ℕ → S | π 0 = s} = (fun π => π 0) ⁻¹' {s} := rfl
  rw [h, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s)]
  unfold pathMeasure
  rw [TauCeti.Probability.markovChainLaw_map_eval_zero,
    Measure.dirac_apply' _ (measurableSet_singleton s)]
  simp

/-- Intersecting any event with `{π | π 0 = s}` does not change its probability. -/
theorem pathMeasure_inter_start (D : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    D.pathMeasure s (E ∩ {π | π 0 = s}) = D.pathMeasure s E := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure s) := isProbabilityMeasure_pathMeasure D s
  have hS : MeasurableSet {π : ℕ → S | π 0 = s} :=
    (measurableSet_singleton s).preimage (measurable_pi_apply 0)
  have hcompl : D.pathMeasure s ({π | π 0 = s}ᶜ) = 0 := by
    rw [measure_compl hS (measure_ne_top _ _), measure_univ, pathMeasure_start_eq_one, tsub_self]
  exact measure_inter_eq_of_compl_null hS hcompl

theorem measurableSet_paths [Countable S] (D : DTMC S AP) (s : S) :
    @MeasurableSet (ℕ → S) (pathMS S) (D.Paths s) := by
  let _ : MeasurableSpace S := ⊤
  have h1 : MeasurableSet {π : ℕ → S | π 0 = s} :=
    (measurableSet_singleton s).preimage (measurable_pi_apply 0)
  have h2 : MeasurableSet {π : ℕ → S | ∀ i, 0 < D.prob (π i) (π (i + 1))} := by
    have heq : {π : ℕ → S | ∀ i, 0 < D.prob (π i) (π (i + 1))} =
        ⋂ i : ℕ, (fun π => (π i, π (i + 1))) ⁻¹' {p : S × S | 0 < D.prob p.1 p.2} := by
      ext π; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_prod_countable _).preimage
        ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1)))
  exact h1.inter h2

/-- On a countable state space, `D.Paths s` has probability `1` under `D.pathMeasure s`. -/
theorem pathMeasure_paths_eq_one [Countable S] (D : DTMC S AP) (s : S) :
    D.pathMeasure s (D.Paths s) = 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure s) := isProbabilityMeasure_pathMeasure D s
  have hcompl : (D.Paths s)ᶜ =
      {π : ℕ → S | π 0 ≠ s} ∪ ⋃ (i : ℕ), ⋃ (p : S × S),
        if D.chain p.1 p.2 = 0 then {π | π i = p.1 ∧ π (i + 1) = p.2} else ∅ := by
    ext π
    simp only [Paths, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall,
      Set.mem_union, Set.mem_iUnion, prob_pos_iff, Classical.not_not]
    constructor
    · intro h
      by_cases h0 : π 0 = s
      · right
        obtain ⟨i, hi⟩ := h h0
        exact ⟨i, (π i, π (i + 1)), by simp [hi]⟩
      · exact Or.inl h0
    · rintro (h0 | ⟨i, ⟨a, b⟩, hab⟩) h0eq
      · exact (h0 h0eq).elim
      · split_ifs at hab with hzero
        · rcases hab with ⟨ha, hb⟩
          exact ⟨i, by rw [ha, hb, hzero]⟩
        · exact hab.elim
  have hzero0 : D.pathMeasure s {π : ℕ → S | π 0 ≠ s} = 0 := by
    have hS : MeasurableSet {π : ℕ → S | π 0 = s} :=
      (measurableSet_singleton s).preimage (measurable_pi_apply 0)
    have heq : {π : ℕ → S | π 0 ≠ s} = {π : ℕ → S | π 0 = s}ᶜ := rfl
    rw [heq, measure_compl hS (measure_ne_top _ _), measure_univ, pathMeasure_start_eq_one,
      tsub_self]
  have hzeroStep : ∀ (i : ℕ) (p : S × S),
      D.pathMeasure s (if D.chain p.1 p.2 = 0 then {π | π i = p.1 ∧ π (i + 1) = p.2} else ∅) =
        0 := by
    intro i ⟨a, b⟩
    split_ifs with hz
    · have hfib : {π : ℕ → S | π i = a ∧ π (i + 1) = b} =
          (fun π => (π i, π (i + 1))) ⁻¹' {(a, b)} := by
        ext π; simp
      rw [hfib, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1)))
        (measurableSet_singleton _)]
      unfold pathMeasure
      rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
        ← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton a)
          (measurableSet_singleton b)]
      have hker : D.toKernel a {b} = 0 := by
        change (D.chain a).toMeasure {b} = 0
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), hz]
      simp [hker]
    · simp
  have hcompl_zero : D.pathMeasure s (D.Paths s)ᶜ = 0 := by
    rw [hcompl]
    refine measure_mono_null Set.Subset.rfl (measure_union_null hzero0 ?_)
    exact measure_iUnion_null fun i => measure_iUnion_null fun p => hzeroStep i p
  have hsum := measure_add_measure_compl (μ := D.pathMeasure s) (measurableSet_paths D s)
  rw [hcompl_zero, add_zero, measure_univ] at hsum
  exact hsum

/-- **Bisimulation / lumping transfer for `pathMeasure`**: if `f : S → T` preserves transition
distributions (`(D₁.chain s).map f = D₂.chain (f s)`), then `f` pushes `D₁.pathMeasure s`
forward to `D₂.pathMeasure (f s)`. -/
theorem pathMeasure_map_comp {T AP₂ : Type*} (D₁ : DTMC S AP) (D₂ : DTMC T AP₂)
    (f : S → T) (hf : ∀ s, (D₁.chain s).map f = D₂.chain (f s)) (s : S) :
    let _ : MeasurableSpace S := ⊤
    let _ : MeasurableSpace T := ⊤
    (D₁.pathMeasure s).map (fun π n => f (π n)) = D₂.pathMeasure (f s) := by
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace T := ⊤
  unfold pathMeasure
  dsimp only
  have hker : ∀ x : S, (D₁.toKernel x).map f = D₂.toKernel (f x) := by
    intro x
    change (D₁.chain x).toMeasure.map f = (D₂.chain (f x)).toMeasure
    rw [PMF.toMeasure_map f (D₁.chain x) Measurable.of_discrete, hf x]
  rw [Measure.markovChainLaw_map_comp (Measure.dirac s) D₁.toKernel D₂.toKernel
    Measurable.of_discrete hker, Measure.map_dirac' Measurable.of_discrete]

/-- **Deterministic DTMC path measure**: if `D.chain s = PMF.pure (f s)` for all `s`,
then `D.pathMeasure s = Measure.dirac (fun n => f^[n] s)`. -/
theorem pathMeasure_deterministic (D : DTMC S AP) (f : S → S)
    (hf : ∀ s, D.chain s = PMF.pure (f s)) (s : S) :
    let _ : MeasurableSpace S := ⊤
    D.pathMeasure s = Measure.dirac (fun n => f^[n] s) := by
  let _ : MeasurableSpace S := ⊤
  have hker : D.toKernel = Kernel.deterministic f Measurable.of_discrete := by
    ext x A _
    change (D.chain x).toMeasure A = (Measure.dirac (f x)) A
    rw [hf x, PMF.toMeasure_pure]
  have hlaw : ∀ (κ₁ κ₂ : Kernel S S) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂],
      κ₁ = κ₂ → TauCeti.Probability.markovChainLaw (Measure.dirac s) κ₁ =
        TauCeti.Probability.markovChainLaw (Measure.dirac s) κ₂ := by
    intro κ₁ κ₂ _ _ h
    subst h
    rfl
  unfold pathMeasure
  rw [hlaw D.toKernel (Kernel.deterministic f Measurable.of_discrete) hker,
    TauCeti.Probability.markovChainLaw_dirac_deterministic]

/-! #### `Until` events and Bellman / least-fixed-point recursion -/

/-- Path event `P₁ U P₂`: there exists `j ≥ 0` such that `P₂ (π j)` and `∀ i < j, P₁ (π i)`. -/
def untilEvent (P₁ P₂ : S → Prop) : Set (ℕ → S) :=
  {π | ∃ j : ℕ, P₂ (π j) ∧ ∀ i < j, P₁ (π i)}

theorem mem_untilEvent_iff (P₁ P₂ : S → Prop) (π : ℕ → S) :
    π ∈ untilEvent P₁ P₂ ↔ ∃ j : ℕ, P₂ (π j) ∧ ∀ i < j, P₁ (π i) := by
  unfold untilEvent; rfl

/-- Bounded `Until` event within `k` steps. -/
def boundedUntilEvent (P₁ P₂ : S → Prop) (k : ℕ) : Set (ℕ → S) :=
  {π | ∃ j ≤ k, P₂ (π j) ∧ ∀ i < j, P₁ (π i)}

theorem untilEvent_eq_iUnion_bounded (P₁ P₂ : S → Prop) :
    untilEvent P₁ P₂ = ⋃ k : ℕ, boundedUntilEvent P₁ P₂ k := by
  ext π
  simp only [untilEvent, boundedUntilEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j, le_rfl, hj⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩

theorem boundedUntilEvent_mono (P₁ P₂ : S → Prop) :
    Monotone (boundedUntilEvent P₁ P₂) := by
  intro a b hab π ⟨j, hja, h2, h1⟩
  exact ⟨j, hja.trans hab, h2, h1⟩

theorem measurableSet_boundedUntilEvent (P₁ P₂ : S → Prop) (k : ℕ) :
    @MeasurableSet (ℕ → S) (pathMS S) (boundedUntilEvent P₁ P₂ k) := by
  let _ : MeasurableSpace S := ⊤
  have heq : boundedUntilEvent P₁ P₂ k =
      ⋃ j : Fin (k + 1),
        ((fun π : ℕ → S => π j.1) ⁻¹' {s | P₂ s}) ∩
          ⋂ i : Fin j.1, (fun π : ℕ → S => π i.1) ⁻¹' {s | P₁ s} := by
    ext π
    simp only [boundedUntilEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨j, hjk, h2, h1⟩
      exact ⟨⟨j, Nat.lt_succ_of_le hjk⟩, h2, fun i => h1 i.1 i.2⟩
    · rintro ⟨j, h2, h1⟩
      exact ⟨j.1, Nat.le_of_lt_succ j.2, h2, fun i hi => h1 ⟨i, hi⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j =>
    ((measurableSet_top _).preimage (measurable_pi_apply j.1)).inter
      (MeasurableSet.iInter fun i => (measurableSet_top _).preimage (measurable_pi_apply i.1))

theorem measurableSet_untilEvent (P₁ P₂ : S → Prop) :
    @MeasurableSet (ℕ → S) (pathMS S) (untilEvent P₁ P₂) := by
  let _ : MeasurableSpace S := ⊤
  rw [untilEvent_eq_iUnion_bounded]
  exact MeasurableSet.iUnion (measurableSet_boundedUntilEvent P₁ P₂)

/-- One-step decomposition of `untilEvent`. -/
theorem untilEvent_iff_step (P₁ P₂ : S → Prop) (π : ℕ → S) :
    π ∈ untilEvent P₁ P₂ ↔ P₂ (π 0) ∨ (P₁ (π 0) ∧ pathShift π ∈ untilEvent P₁ P₂) := by
  constructor
  · rintro ⟨j, h2, h1⟩
    cases j with
    | zero => exact Or.inl h2
    | succ j =>
      refine Or.inr ⟨h1 0 (Nat.zero_lt_succ j), j, h2, fun i hi => ?_⟩
      exact h1 (i + 1) (Nat.succ_lt_succ hi)
  · rintro (h2 | ⟨h10, j, h2, h1⟩)
    · exact ⟨0, h2, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · refine ⟨j + 1, h2, fun i hi => ?_⟩
      cases i with
      | zero => exact h10
      | succ i => exact h1 i (Nat.lt_of_succ_lt_succ hi)

/-- `Until` probability at a `P₂`-state is `1`. -/
theorem pathMeasure_until_of_pos (D : DTMC S AP) (P₁ P₂ : S → Prop) {s : S} (h : P₂ s) :
    D.pathMeasure s (untilEvent P₁ P₂) = 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure s) := isProbabilityMeasure_pathMeasure D s
  apply le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  rw [← pathMeasure_start_eq_one D s]
  exact measure_mono fun π (h0 : π 0 = s) => ⟨0, h0 ▸ h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

/-- `Until` probability at a `¬P₁ ∧ ¬P₂`-state is `0`. -/
theorem pathMeasure_until_of_neg (D : DTMC S AP) (P₁ P₂ : S → Prop) {s : S}
    (h₁ : ¬ P₁ s) (h₂ : ¬ P₂ s) :
    D.pathMeasure s (untilEvent P₁ P₂) = 0 := by
  let _ : MeasurableSpace S := ⊤
  rw [← pathMeasure_inter_start D s (untilEvent P₁ P₂)]
  have hempty : untilEvent P₁ P₂ ∩ {π | π 0 = s} = ∅ := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu h0
    rw [untilEvent_iff_step, h0] at hu
    rcases hu with h | ⟨h, _⟩
    · exact h₂ h
    · exact h₁ h
  rw [hempty, measure_empty]

/-- Bellman recursion for `Until` probability at a `P₁ ∧ ¬P₂`-state. -/
theorem pathMeasure_until_step (D : DTMC S AP) (P₁ P₂ : S → Prop) {s : S}
    (h₁ : P₁ s) (h₂ : ¬ P₂ s) :
    D.pathMeasure s (untilEvent P₁ P₂) =
      ∑' s' : S, D.chain s s' * D.pathMeasure s' (untilEvent P₁ P₂) := by
  let _ : MeasurableSpace S := ⊤
  rw [← pathMeasure_inter_start D s (untilEvent P₁ P₂)]
  have heq : untilEvent P₁ P₂ ∩ {π | π 0 = s} =
      (pathShift ⁻¹' untilEvent P₁ P₂) ∩ {π | π 0 = s} := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, h0⟩
      rw [untilEvent_iff_step, h0] at hu
      exact ⟨(hu.resolve_left h₂).2, h0⟩
    · rintro ⟨hu, h0⟩
      refine ⟨(untilEvent_iff_step P₁ P₂ π).2 (Or.inr ⟨h0 ▸ h₁, hu⟩), h0⟩
  rw [heq, pathMeasure_inter_start D s (pathShift ⁻¹' untilEvent P₁ P₂),
    pathMeasure_shift D s (measurableSet_untilEvent P₁ P₂)]

/-- Real-valued `Until` Bellman recursion on a finite state space. -/
theorem pathProb_until_step_fintype [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop) {s : S}
    (h₁ : P₁ s) (h₂ : ¬ P₂ s) :
    D.pathProb s (untilEvent P₁ P₂) =
      ∑ s' : S, D.prob s s' * D.pathProb s' (untilEvent P₁ P₂) := by
  let _ : MeasurableSpace S := ⊤
  have _ : ∀ t, IsProbabilityMeasure (D.pathMeasure t) := isProbabilityMeasure_pathMeasure D
  unfold pathProb prob
  rw [pathMeasure_until_step D P₁ P₂ h₁ h₂, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s' _ => ENNReal.toReal_mul
  · intro s' _
    exact ENNReal.mul_ne_top ((D.chain s).apply_ne_top s') (measure_ne_top _ _)

theorem pathProb_until_of_pos (D : DTMC S AP) (P₁ P₂ : S → Prop) {s : S} (h : P₂ s) :
    D.pathProb s (untilEvent P₁ P₂) = 1 := by
  unfold pathProb
  rw [pathMeasure_until_of_pos D P₁ P₂ h, ENNReal.toReal_one]

theorem pathProb_until_of_neg (D : DTMC S AP) (P₁ P₂ : S → Prop) {s : S}
    (h₁ : ¬ P₁ s) (h₂ : ¬ P₂ s) :
    D.pathProb s (untilEvent P₁ P₂) = 0 := by
  unfold pathProb
  rw [pathMeasure_until_of_neg D P₁ P₂ h₁ h₂, ENNReal.toReal_zero]

/-- Positivity of `Until` probability is equivalent to the existence of a finite path staying in
`P₁` until reaching `P₂`. -/
theorem pathMeasure_until_pos_iff [Countable S] (D : DTMC S AP) (P₁ P₂ : S → Prop) (s : S) :
    0 < D.pathMeasure s (untilEvent P₁ P₂) ↔
      ∃ w : FinitePath D s,
        P₂ (w.states (Fin.last w.len)) ∧ ∀ i : Fin w.len, P₁ (w.states i.castSucc) := by
  let _ : MeasurableSpace S := ⊤
  constructor
  · intro hpos
    rw [untilEvent_eq_iUnion_bounded] at hpos
    have hexk : ∃ k, 0 < D.pathMeasure s (boundedUntilEvent P₁ P₂ k) := by
      by_contra hall
      push Not at hall
      have hz : D.pathMeasure s (⋃ k, boundedUntilEvent P₁ P₂ k) = 0 :=
        measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (hall k)
      exact (ne_of_gt hpos) hz
    obtain ⟨k, hk⟩ := hexk
    have hsub : D.pathMeasure s (boundedUntilEvent P₁ P₂ k ∩ D.Paths s) =
        D.pathMeasure s (boundedUntilEvent P₁ P₂ k) := by
      have _ : IsProbabilityMeasure (D.pathMeasure s) := isProbabilityMeasure_pathMeasure D s
      have hmeasP := measurableSet_paths D s
      have hcompl : D.pathMeasure s (D.Paths s)ᶜ = 0 := by
        rw [measure_compl hmeasP (measure_ne_top _ _), measure_univ, pathMeasure_paths_eq_one,
          tsub_self]
      exact measure_inter_eq_of_compl_null hmeasP hcompl
    rw [← hsub] at hk
    have hne : (boundedUntilEvent P₁ P₂ k ∩ D.Paths s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hk
      exact lt_irrefl 0 hk
    obtain ⟨π, ⟨j, _, h2, h1⟩, h0, hstep⟩ := hne
    refine ⟨⟨j, fun i : Fin (j + 1) => π i.1, h0, fun i => hstep i.1⟩, h2, fun i => h1 i.1 i.2⟩
  · rintro ⟨w, h2, h1⟩
    have hsub : w.cyl ⊆ untilEvent P₁ P₂ := by
      intro π hπ
      refine ⟨w.len, ?_, fun i hi => ?_⟩
      · have := hπ (Fin.last w.len)
        simpa [Fin.val_last] using this.symm ▸ h2
      · have := hπ ⟨i, Nat.lt_succ_of_lt hi⟩
        exact this.symm ▸ h1 ⟨i, hi⟩
    have hcyl_pos : 0 < D.pathMeasure s w.cyl := by
      have hp := D.pathProb_finitePath_pos w
      unfold pathProb at hp
      exact (ENNReal.toReal_pos_iff.mp hp).1
    exact lt_of_lt_of_le hcyl_pos (measure_mono hsub)

/-- Real-valued version of `pathMeasure_until_pos_iff`. -/
theorem pathProb_until_pos_iff [Countable S] (D : DTMC S AP) (P₁ P₂ : S → Prop) (s : S) :
    0 < D.pathProb s (untilEvent P₁ P₂) ↔
      ∃ w : FinitePath D s,
        P₂ (w.states (Fin.last w.len)) ∧ ∀ i : Fin w.len, P₁ (w.states i.castSucc) := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure s) := isProbabilityMeasure_pathMeasure D s
  unfold pathProb
  rw [ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _)]
  exact pathMeasure_until_pos_iff D P₁ P₂ s

/-! ### Definition 6: Composition of DTMCs (`main.tex:706-708`) -/

/-- Composition `D₁ × ... × Dₙ` of `n` DTMCs (Definition 6, `main.tex:706-708`).
Atomic propositions are indexed by the component `i : Fin n` (`Σ i, AP i`). -/
def compose {n : ℕ} {Si : Fin n → Type*} {APi : Fin n → Type*}
    (Ds : ∀ i, DTMC (Si i) (APi i)) : DTMC (∀ i, Si i) (Σ i, APi i) where
  chain := ⟨fun ss => pmfPi (fun i => (Ds i).chain (ss i))⟩
  label := fun ss => {p | p.2 ∈ (Ds p.1).label (ss p.1)}

@[simp]
theorem compose_prob {n : ℕ} {Si : Fin n → Type*} {APi : Fin n → Type*}
    (Ds : ∀ i, DTMC (Si i) (APi i)) (ss ss' : ∀ i, Si i) :
    (compose Ds).prob ss ss' = ∏ i : Fin n, (Ds i).prob (ss i) (ss' i) := by
  unfold prob compose
  simp only [pmfPi_apply, ENNReal.toReal_prod]

@[simp]
theorem compose_label_iff {n : ℕ} {Si : Fin n → Type*} {APi : Fin n → Type*}
    (Ds : ∀ i, DTMC (Si i) (APi i)) (ss : ∀ i, Si i) (i : Fin n) (a : APi i) :
    (⟨i, a⟩ : Σ j, APi j) ∈ (compose Ds).label ss ↔ a ∈ (Ds i).label (ss i) :=
  Iff.rfl

/-- Transition kernel of a composed DTMC is the product PMF `pmfPi` of component steps. -/
theorem compose_chain_step {n : ℕ} {Si : Fin n → Type*} {APi : Fin n → Type*}
    (Ds : ∀ i, DTMC (Si i) (APi i)) (ss : ∀ i, Si i) :
    (compose Ds).chain ss = pmfPi (fun i => (Ds i).chain (ss i)) := by
  unfold compose; rfl

/-- Projecting the composed DTMC onto coordinate `i` yields the path measure of `Ds i`. -/
theorem compose_pathMeasure_map_eval {n : ℕ} {Si : Fin n → Type*} {APi : Fin n → Type*}
    (Ds : ∀ i, DTMC (Si i) (APi i)) (ss : ∀ i, Si i) (i : Fin n) :
    let _ : MeasurableSpace (∀ j, Si j) := ⊤
    let _ : MeasurableSpace (Si i) := ⊤
    ((compose Ds).pathMeasure ss).map (fun π t => π t i) = (Ds i).pathMeasure (ss i) :=
  pathMeasure_map_comp (compose Ds) (Ds i) (fun x => x i) (fun _ => pmfPi_map_eval _ i) ss

end DTMC

/-- Componentwise pushforward of a product PMF `pmfPi` equals the product of pushforwards. -/
theorem pmfPi_map_comp {n : ℕ}
    {α β : Fin n → Type*} (ps : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (pmfPi ps).map (fun x i => f i (x i)) = pmfPi (fun i => (ps i).map (f i)) := by
  induction n with
  | zero =>
    ext y
    rw [PMF.map_apply, pmfPi_apply, Finset.univ_eq_empty, Finset.prod_empty,
      tsum_eq_single (fun i : Fin 0 => i.elim0)]
    · have h0 : y = fun i => f i i.elim0 := funext fun i => i.elim0
      simp [h0, pmfPi_apply]
    · intro x hx
      exact (hx (funext fun i => i.elim0)).elim
  | succ n ih =>
    ext y
    rw [PMF.map_apply, pmfPi_apply, Fin.prod_univ_succ]
    let e : α 0 × (∀ i : Fin n, α i.succ) ≃ ∀ i : Fin (n + 1), α i :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨a, r⟩ => by simp
        right_inv := fun x => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
    rw [← Equiv.tsum_eq e, tsum_prod']
    have hsplit : ∀ (a : α 0) (r : ∀ i : Fin n, α i.succ),
        (@ite ℝ≥0∞ (y = fun i => f i (e (a, r) i)) (Classical.propDecidable _)
          (pmfPi ps (e (a, r))) 0) =
        (@ite ℝ≥0∞ (y 0 = f 0 a) (Classical.propDecidable _) (ps 0 a) 0) *
          (@ite ℝ≥0∞ (Fin.tail y = fun i => f i.succ (r i)) (Classical.propDecidable _)
            (pmfPi (fun i => ps i.succ) r) 0) := by
      intro a r
      have hcond : (y = (fun i => f i (Fin.cons a r i))) ↔
          (y 0 = f 0 a ∧ Fin.tail y = (fun i => f i.succ (r i))) := by
        constructor
        · intro h
          refine ⟨by simpa using congrFun h 0, funext fun i => ?_⟩
          simpa [Fin.tail] using congrFun h i.succ
        · rintro ⟨h0, ht⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j; simpa [Fin.tail] using congrFun ht j
      change (@ite ℝ≥0∞ (y = fun i => f i (Fin.cons a r i)) (Classical.propDecidable _)
          (pmfPi ps (Fin.cons a r)) 0) = _
      by_cases h1 : y 0 = f 0 a
      · by_cases h2 : Fin.tail y = fun i => f i.succ (r i)
        · have h12 : y = fun i => f i (Fin.cons a r i) := hcond.2 ⟨h1, h2⟩
          simp only [eq_true h12, eq_true h1, eq_true h2, ↓reduceIte, pmfPi_apply,
            Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        · have h12 : ¬ (y = fun i => f i (Fin.cons a r i)) := fun h => h2 (hcond.1 h).2
          simp only [eq_false h12, eq_false h2, ↓reduceIte, mul_zero]
      · have h12 : ¬ (y = fun i => f i (Fin.cons a r i)) := fun h => h1 (hcond.1 h).1
        simp only [eq_false h12, eq_false h1, ↓reduceIte, zero_mul]
    simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have h0 : (∑' a : α 0, @ite ℝ≥0∞ (y 0 = f 0 a) (Classical.propDecidable _) (ps 0 a) 0) =
        ((ps 0).map (f 0)) (y 0) := by
      rw [PMF.map_apply]
    have ht := congrArg (fun p : PMF (∀ i : Fin n, β i.succ) => p (Fin.tail y))
      (ih (fun i => ps i.succ) (fun i => f i.succ))
    rw [PMF.map_apply, pmfPi_apply] at ht
    rw [h0, ht]
    rfl

end Papers.arxiv_2307_05282

end

end
