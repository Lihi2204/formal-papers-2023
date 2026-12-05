module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Geometric.Measurability
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Population Model with Genetic Markers and Survival Times

This module formalizes the population model with individual genetic markers and geometric survival
times introduced in Section 1, Section 2, and Section 4 of Fontes, Machado, and Schinazi,
*Does genetic diversity help survival?* (`arXiv:2307.09940`).

At each discrete time $k \ge 0$, one individual enters the population with death probability
$c_k \in (0, 1)$ sampled independently from a fixed distribution $\mu$, and survives for a random
number of steps $G_k \in \{1, 2, \dots\}$ whose conditional distribution given $c_k = x$ is
geometric with success probability $x$, i.e., $\mathbb{P}(G_k = m + 1 \mid c_k = x) = (1 - x)^m x$
for $m \ge 0$ and $\mathbb{P}(G_k > k \mid c_k = x) = (1 - x)^k$.

## Main declarations

* `shiftedGeometricKernel`: Markov kernel on `ℝ → ℕ` sending $x$ to the pushforward of
  `geometricMeasure (Set.projIcc 0 1 zero_le_one x)` under `Nat.succ`.
* `aliveSet`: finite set $A_n = \{(k, c_k) : 0 \le k \le n \text{ and } G_k \ge n - k\}$ of
  individuals alive at time $n$, indexed by birth time $k$.
* `reversedAliveSet`: dual finite set $\tilde{A}_n = \{(k, c_k) : 0 \le k \le n \text{ and }
  G_k \ge k\}$.
* `ageAliveSet`: age-indexed finite set $\hat{A}_n = \{(n - k, c_k) : 0 \le k \le n \text{ and }
  G_k \ge n - k\}$ of individuals alive at time $n$, indexed by current age $n - k$.
* `finsetPointMeasure`, `limitPointMeasure`, `limitMarkerSet`: point measure representations of
  finite populations, the limiting point process $\tilde{A}_\infty = \sum_{k=0}^\infty
  \mathbf{1}_{\{G_k \ge k\}} \delta_{(k, c_k)}$, and the limiting set of surviving markers.
* `identDistrib_ageAliveSet_pointMeasure` and `identDistrib_aliveSet_card_reversedAliveSet_card`:
  distributional identities $\hat{A}_n \stackrel{\mathrm{d}}{=} \tilde{A}_n$ as point measures and
  $|A_n| \stackrel{\mathrm{d}}{=} |\tilde{A}_n|$ for population sizes.
* `CanonicalOmega`, `canonicalMeasure`, `canonicalMarker`, `canonicalSurvival`, and
  `exists_intendedDomain_population_model`: canonical infinite-product probability space realization
  and non-vacuity witness for $C \sim \mathrm{Unif}(0, 1/2)$.

## Source correspondence

* Section 1 (`main.tex` lines 55–60): model dynamics, genetic markers $c_j$, and conditional
  geometric survival times $G_i$ (`shiftedGeometricKernel`, `CanonicalOmega`, `canonicalMeasure`).
* Section 2 (`main.tex` lines 61–69): alive population set $A_n$ (`aliveSet`), dual set
  $\tilde{A}_n$ (`reversedAliveSet`), and equality in distribution $|A_n| \stackrel{\mathrm{d}}{=}
  |\tilde{A}_n|$ (`identDistrib_aliveSet_card_reversedAliveSet_card`).
* Section 4 (`main.tex` lines 157–170): point process representation of $\tilde{A}_n$ and
  limiting point measure $\tilde{A}_\infty$ (`finsetPointMeasure`, `limitPointMeasure`,
  `limitMarkerSet`, `identDistrib_ageAliveSet_pointMeasure`).

## Formalization Notes

* In Section 2 (`main.tex` line 67) and Section 4.1 (`main.tex` line 184), the source text writes
  that $A_n$ itself has the same distribution as $\tilde{A}_n$. Because $A_n$ pairs each survivor
  with its birth time $k$ whereas $\tilde{A}_n$ pairs index $k$ with survival event $G_k \ge k$,
  for $n \ge 2$ the point with first coordinate $0$ belongs to $\tilde{A}_n$ almost surely
  ($G_0 \ge 1 > 0$) but belongs to $A_n$ only when $G_0 \ge n$ (which occurs with probability
  $\mathbb{E}[(1 - C)^{n-1}] < 1$). What holds in full point-process generality is equality in
  distribution between $\tilde{A}_n$ and the age-indexed process $\hat{A}_n$ (`ageAliveSet`,
  proved in `identDistrib_ageAliveSet_pointMeasure`), together with equality in distribution of
  total population sizes $|A_n| \stackrel{\mathrm{d}}{=} |\tilde{A}_n|$ (proved in
  `identDistrib_aliveSet_card_reversedAliveSet_card`), which is all that Section 2 uses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2307_09940

/-! ### Shifted geometric survival kernel -/

/-- The conditional distribution of an individual's survival time $G \in \{1, 2, \dots\}$ given
its death probability $x \in \mathbb{R}$, obtained by clamping $x$ to $[0, 1]$ and pushing
Mathlib's failure-count `geometricMeasure` forward by `Nat.succ`. -/
def shiftedGeometricKernel : Kernel ℝ ℕ where
  toFun x := (geometricMeasure (Set.projIcc 0 1 zero_le_one x)).map Nat.succ
  measurable' := by
    have hsucc : Measurable Nat.succ := Measurable.of_discrete
    have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    exact (Measure.measurable_map Nat.succ hsucc).comp
      (TauCeti.Probability.measurable_geometricMeasure.comp hproj.measurable)

/-- Unfolding formula for `shiftedGeometricKernel` at a point `x : ℝ`. -/
theorem shiftedGeometricKernel_apply (x : ℝ) :
    shiftedGeometricKernel x =
      (geometricMeasure (Set.projIcc 0 1 zero_le_one x)).map Nat.succ :=
  rfl

instance isMarkovKernel_shiftedGeometricKernel : IsMarkovKernel shiftedGeometricKernel where
  isProbabilityMeasure x := by
    rw [shiftedGeometricKernel_apply]
    exact ⟨by rw [Measure.map_apply Measurable.of_discrete .univ]; simp⟩

/-- Every individual survives at least one step: `shiftedGeometricKernel x` assigns zero mass
to `{0}`. -/
@[simp]
theorem shiftedGeometricKernel_apply_singleton_zero (x : ℝ) :
    shiftedGeometricKernel x {0} = 0 := by
  rw [shiftedGeometricKernel_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
  rw [hpre, measure_empty]

/-- Point mass of `shiftedGeometricKernel x` at `m + 1` for `0 < x ≤ 1`. -/
theorem shiftedGeometricKernel_apply_singleton_succ {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (m : ℕ) :
    shiftedGeometricKernel x {m + 1} = ENNReal.ofReal ((1 - x) ^ m * x) := by
  rw [shiftedGeometricKernel_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (m + 1))]
  have hpre : Nat.succ ⁻¹' ({m + 1} : Set ℕ) = {m} := by ext n; simp
  rw [hpre]
  let p : unitInterval := Set.projIcc 0 1 zero_le_one x
  have hp_coe : (p : ℝ) = x :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1⟩)
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hp_coe
    have h0x : (0 : ℝ) = x := hp_coe
    linarith
  rw [geometricMeasure_singleton hp0 m, hp_coe]

/-- Real-valued survival tail probability $\mathbb{P}(G \ge k + 1 \mid C = x) = (1 - x)^k$ for
`0 < x ≤ 1`. -/
theorem shiftedGeometricKernel_real_Ici_succ {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    (shiftedGeometricKernel x).real {m | k + 1 ≤ m} = (1 - x) ^ k := by
  rw [shiftedGeometricKernel_apply, measureReal_def,
    Measure.map_apply Measurable.of_discrete
      (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | k + 1 ≤ m})]
  have hpre : Nat.succ ⁻¹' {m : ℕ | k + 1 ≤ m} = {n : ℕ | k ≤ n} := by ext n; simp
  rw [hpre, ← measureReal_def]
  let p : unitInterval := Set.projIcc 0 1 zero_le_one x
  have hp_coe : (p : ℝ) = x :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1⟩)
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hp_coe
    have h0x : (0 : ℝ) = x := hp_coe
    linarith
  rw [TauCeti.Probability.geometricMeasure_real_Ici hp0 k, hp_coe]

/-- Extended non-negative survival tail probability $\mathbb{P}(G \ge k + 1 \mid C = x)$ for
`0 < x ≤ 1`. -/
theorem shiftedGeometricKernel_Ici_succ {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    shiftedGeometricKernel x {m | k + 1 ≤ m} = ENNReal.ofReal ((1 - x) ^ k) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (shiftedGeometricKernel x) {m | k + 1 ≤ m}),
    ← measureReal_def, shiftedGeometricKernel_real_Ici_succ hx0 hx1 k]

/-- Real-valued strict survival tail probability $\mathbb{P}(G > k \mid C = x) = (1 - x)^k$ for
`0 < x ≤ 1`. -/
theorem shiftedGeometricKernel_real_Ioi {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    (shiftedGeometricKernel x).real {m | k < m} = (1 - x) ^ k := by
  have hset : {m : ℕ | k < m} = {m : ℕ | k + 1 ≤ m} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset, shiftedGeometricKernel_real_Ici_succ hx0 hx1 k]

/-- Extended non-negative strict survival tail probability $\mathbb{P}(G > k \mid C = x)$ for
`0 < x ≤ 1`. -/
theorem shiftedGeometricKernel_Ioi {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    shiftedGeometricKernel x {m | k < m} = ENNReal.ofReal ((1 - x) ^ k) := by
  have hset : {m : ℕ | k < m} = {m : ℕ | k + 1 ≤ m} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset, shiftedGeometricKernel_Ici_succ hx0 hx1 k]

/-! ### Population random sets and point measures -/

/-- The finite set $A_n = \{(k, c_k) : 0 \le k \le n \text{ and } G_k \ge n - k\}$ of
individuals alive at time $n$, pairing each surviving individual's birth time $k$ with its
genetic marker $c_k$. -/
def aliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Finset (ℕ × ℝ) :=
  ((Finset.range (n + 1)).filter (fun k ↦ n - k ≤ G k ω)).image (fun k ↦ (k, c k ω))

/-- Unfolding definition of `aliveSet`. -/
theorem aliveSet_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    aliveSet c G n ω =
      ((Finset.range (n + 1)).filter (fun k ↦ n - k ≤ G k ω)).image (fun k ↦ (k, c k ω)) :=
  rfl

/-- Membership criterion for `aliveSet`. -/
@[simp]
theorem mem_aliveSet_iff {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω)
    (k : ℕ) (x : ℝ) :
    (k, x) ∈ aliveSet c G n ω ↔ k ≤ n ∧ n - k ≤ G k ω ∧ c k ω = x := by
  simp only [aliveSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hGj⟩, rfl, rfl⟩
    exact ⟨hj, hGj, rfl⟩
  · rintro ⟨hk, hGk, rfl⟩
    exact ⟨k, ⟨hk, hGk⟩, rfl, rfl⟩

/-- The dual random set $\tilde{A}_n = \{(k, c_k) : 0 \le k \le n \text{ and } G_k \ge k\}$. -/
def reversedAliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Finset (ℕ × ℝ) :=
  ((Finset.range (n + 1)).filter (fun k ↦ k ≤ G k ω)).image (fun k ↦ (k, c k ω))

/-- Unfolding definition of `reversedAliveSet`. -/
theorem reversedAliveSet_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    reversedAliveSet c G n ω =
      ((Finset.range (n + 1)).filter (fun k ↦ k ≤ G k ω)).image (fun k ↦ (k, c k ω)) :=
  rfl

/-- Membership criterion for `reversedAliveSet`. -/
@[simp]
theorem mem_reversedAliveSet_iff {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω)
    (k : ℕ) (x : ℝ) :
    (k, x) ∈ reversedAliveSet c G n ω ↔ k ≤ n ∧ k ≤ G k ω ∧ c k ω = x := by
  simp only [reversedAliveSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hGj⟩, rfl, rfl⟩
    exact ⟨hj, hGj, rfl⟩
  · rintro ⟨hk, hGk, rfl⟩
    exact ⟨k, ⟨hk, hGk⟩, rfl, rfl⟩

/-- The age-indexed random set $\hat{A}_n = \{(n - k, c_k) : 0 \le k \le n \text{ and }
G_k \ge n - k\}$ pairing each surviving individual's age $a = n - k$ at time $n$ with its
genetic marker $c_k$. -/
def ageAliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    Finset (ℕ × ℝ) :=
  ((Finset.range (n + 1)).filter (fun k ↦ n - k ≤ G k ω)).image (fun k ↦ (n - k, c k ω))

/-- Unfolding definition of `ageAliveSet`. -/
theorem ageAliveSet_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    ageAliveSet c G n ω =
      ((Finset.range (n + 1)).filter (fun k ↦ n - k ≤ G k ω)).image (fun k ↦ (n - k, c k ω)) :=
  rfl

/-- Membership criterion for `ageAliveSet`. -/
@[simp]
theorem mem_ageAliveSet_iff {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω)
    (a : ℕ) (x : ℝ) :
    (a, x) ∈ ageAliveSet c G n ω ↔ a ≤ n ∧ a ≤ G (n - a) ω ∧ c (n - a) ω = x := by
  simp only [ageAliveSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨hk, hGk⟩, rfl, rfl⟩
    have han : n - k ≤ n := Nat.sub_le n k
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    rw [hsub]
    exact ⟨han, hGk, rfl⟩
  · rintro ⟨han, hGa, rfl⟩
    refine ⟨n - a, ⟨Nat.sub_le n a, ?_⟩, ?_, rfl⟩
    · rw [Nat.sub_sub_self han]
      exact hGa
    · exact Nat.sub_sub_self han

/-- Pathwise identification of `ageAliveSet` as `reversedAliveSet` evaluated on the time-reversed
sequence $k \mapsto (c_{n - k}, G_{n - k})$. -/
theorem ageAliveSet_eq_reversedAliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    ageAliveSet c G n ω =
      reversedAliveSet (fun k ↦ c (n - k)) (fun k ↦ G (n - k)) n ω := by
  ext ⟨a, x⟩
  simp

/-- Point measure associated to a finite subset of `ℕ × ℝ`. -/
def finsetPointMeasure (s : Finset (ℕ × ℝ)) : Measure (ℕ × ℝ) :=
  ∑ p ∈ s, Measure.dirac p

/-- Unfolding definition of `finsetPointMeasure`. -/
theorem finsetPointMeasure_def (s : Finset (ℕ × ℝ)) :
    finsetPointMeasure s = ∑ p ∈ s, Measure.dirac p :=
  rfl

/-- The point measure of the empty finset is zero. -/
@[simp]
theorem finsetPointMeasure_empty : finsetPointMeasure ∅ = 0 := by
  simp [finsetPointMeasure]

/-- The point measure of a singleton `{p}` is `Measure.dirac p`. -/
@[simp]
theorem finsetPointMeasure_singleton (p : ℕ × ℝ) :
    finsetPointMeasure {p} = Measure.dirac p := by
  simp [finsetPointMeasure]

private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Evaluation of `finsetPointMeasure s` on a measurable set `E : Set (ℕ × ℝ)`. -/
theorem finsetPointMeasure_apply (s : Finset (ℕ × ℝ)) {E : Set (ℕ × ℝ)} (hE : MeasurableSet E) :
    finsetPointMeasure s E = ∑ p ∈ s, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
  rw [finsetPointMeasure_def, measure_finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Measure.dirac_apply' p hE

/-- Representation of `finsetPointMeasure (reversedAliveSet c G n ω)` as a finite sum over
`Finset.range (n + 1)`. -/
theorem finsetPointMeasure_reversedAliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    finsetPointMeasure (reversedAliveSet c G n ω) =
      ∑ k ∈ Finset.range (n + 1), if k ≤ G k ω then Measure.dirac (k, c k ω) else 0 := by
  rw [finsetPointMeasure_def, reversedAliveSet_def]
  have hinj : Function.Injective (fun k ↦ (k, c k ω)) := fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), Finset.sum_filter]

/-- Representation of `finsetPointMeasure (aliveSet c G n ω)` as a finite sum over
`Finset.range (n + 1)`. -/
theorem finsetPointMeasure_aliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    finsetPointMeasure (aliveSet c G n ω) =
      ∑ k ∈ Finset.range (n + 1), if n - k ≤ G k ω then Measure.dirac (k, c k ω) else 0 := by
  rw [finsetPointMeasure_def, aliveSet_def]
  have hinj : Function.Injective (fun k ↦ (k, c k ω)) := fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h), Finset.sum_filter]

/-- Representation of `finsetPointMeasure (ageAliveSet c G n ω)` as a finite sum over
`Finset.range (n + 1)`. -/
theorem finsetPointMeasure_ageAliveSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    finsetPointMeasure (ageAliveSet c G n ω) =
      ∑ k ∈ Finset.range (n + 1),
        if n - k ≤ G k ω then Measure.dirac (n - k, c k ω) else 0 := by
  rw [finsetPointMeasure_def, ageAliveSet_def]
  have hinjOn : Set.InjOn (fun k ↦ (n - k, c k ω))
      ((Finset.range (n + 1)).filter (fun k ↦ n - k ≤ G k ω)) := by
    intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.coe_filter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
      at hk₁ hk₂
    have hsub : n - k₁ = n - k₂ := (Prod.ext_iff.1 h).1
    omega
  rw [Finset.sum_image hinjOn, Finset.sum_filter]

/-- Limiting point measure $\tilde{A}_\infty = \sum_{k=0}^\infty \mathbf{1}_{\{G_k \ge k\}}
\delta_{(k, c_k)}$ on `ℕ × ℝ`. -/
def limitPointMeasure {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω) :
    Measure (ℕ × ℝ) :=
  Measure.sum (fun k : ℕ ↦ if k ≤ G k ω then Measure.dirac (k, c k ω) else 0)

/-- Unfolding definition of `limitPointMeasure`. -/
theorem limitPointMeasure_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω) :
    limitPointMeasure c G ω =
      Measure.sum (fun k : ℕ ↦ if k ≤ G k ω then Measure.dirac (k, c k ω) else 0) :=
  rfl

/-- Evaluation of `limitPointMeasure c G ω` on a measurable set `E : Set (ℕ × ℝ)`. -/
theorem limitPointMeasure_apply {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω)
    {E : Set (ℕ × ℝ)} (hE : MeasurableSet E) :
    limitPointMeasure c G ω E =
      ∑' k : ℕ, if k ≤ G k ω then E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (k, c k ω) else 0 := by
  rw [limitPointMeasure_def, Measure.sum_apply _ hE]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · exact Measure.dirac_apply' (k, c k ω) hE
  · simp

/-- Measurability of `limitPointMeasure c G` into the Giry measurable space `Measure (ℕ × ℝ)`. -/
@[fun_prop]
theorem measurable_limitPointMeasure {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k)) :
    Measurable (limitPointMeasure c G) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heval : (fun ω ↦ limitPointMeasure c G ω E) =
      fun ω ↦ ∑' k : ℕ,
        if k ≤ G k ω then E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (k, c k ω) else 0 := by
    ext ω
    exact limitPointMeasure_apply c G ω hE
  rw [heval]
  refine Measurable.tsum fun k ↦ ?_
  exact Measurable.ite (measurableSet_Ici.preimage (hG k))
    ((measurable_const.indicator hE).comp (measurable_const.prodMk (hc k))) measurable_const

/-- The set $\{c_k : k \ge 0 \text{ and } G_k \ge k\}$ of genetic markers appearing in the
limiting point process $\tilde{A}_\infty$. -/
def limitMarkerSet {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω) : Set ℝ :=
  {x : ℝ | ∃ k : ℕ, k ≤ G k ω ∧ c k ω = x}

/-- Unfolding definition of `limitMarkerSet`. -/
theorem limitMarkerSet_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω) :
    limitMarkerSet c G ω = {x : ℝ | ∃ k : ℕ, k ≤ G k ω ∧ c k ω = x} :=
  rfl

/-- Membership criterion for `limitMarkerSet`. -/
@[simp]
theorem mem_limitMarkerSet_iff {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω) (x : ℝ) :
    x ∈ limitMarkerSet c G ω ↔ ∃ k : ℕ, k ≤ G k ω ∧ c k ω = x :=
  Iff.rfl

/-- Cardinality of `aliveSet c G n ω` written as a sum of survival indicators. -/
theorem aliveSet_card_eq {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (aliveSet c G n ω).card =
      ∑ k ∈ Finset.range (n + 1), if n - k ≤ G k ω then 1 else 0 := by
  rw [aliveSet_def]
  have hinj : Function.Injective (fun k ↦ (k, c k ω)) := fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_filter]

/-- Cardinality of `reversedAliveSet c G n ω` written as
$1 + \sum_{k=1}^n \mathbf{1}_{\{G_k \ge k\}}$, using $0 \le G_0(\omega)$. -/
theorem reversedAliveSet_card_eq {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (reversedAliveSet c G n ω).card =
      1 + ∑ k ∈ Finset.Icc 1 n, if k ≤ G k ω then 1 else 0 := by
  rw [reversedAliveSet_def]
  have hinj : Function.Injective (fun k ↦ (k, c k ω)) := fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_filter]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hrange, Finset.sum_insert h0]
  simp

/-- Pathwise equality of cardinalities `|(ageAliveSet c G n ω)| = |(aliveSet c G n ω)|`. -/
theorem ageAliveSet_card_eq {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (ageAliveSet c G n ω).card = (aliveSet c G n ω).card := by
  rw [ageAliveSet_def, aliveSet_def]
  have hinj : Function.Injective (fun k ↦ (k, c k ω)) := fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
  have hinjOn : Set.InjOn (fun k ↦ (n - k, c k ω))
      ((Finset.range (n + 1)).filter (fun k ↦ n - k ≤ G k ω)) := by
    intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.coe_filter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
      at hk₁ hk₂
    have hsub : n - k₁ = n - k₂ := (Prod.ext_iff.1 h).1
    omega
  rw [Finset.card_image_of_injOn hinjOn, Finset.card_image_of_injective _ hinj]

/-- Monotonicity in $n$ of the dual population size $|\tilde{A}_n(\omega)|$. -/
theorem monotone_reversedAliveSet_card {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω) :
    Monotone (fun n ↦ (reversedAliveSet c G n ω).card) := by
  intro m n hmn
  refine Finset.card_le_card fun ⟨k, x⟩ hk ↦ ?_
  rw [mem_reversedAliveSet_iff] at hk ⊢
  exact ⟨hk.1.trans hmn, hk.2⟩

/-- Measurability of the population size `ω ↦ (aliveSet c G n ω).card`. -/
@[fun_prop]
theorem measurable_aliveSet_card {Ω : Type*} [MeasurableSpace Ω]
    (c : ℕ → Ω → ℝ) {G : ℕ → Ω → ℕ} (hG : ∀ k, Measurable (G k)) (n : ℕ) :
    Measurable (fun ω ↦ (aliveSet c G n ω).card) := by
  simp_rw [aliveSet_card_eq]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  exact Measurable.ite (measurableSet_le measurable_const (hG k))
    measurable_const measurable_const

/-- Measurability of the dual population size `ω ↦ (reversedAliveSet c G n ω).card`. -/
@[fun_prop]
theorem measurable_reversedAliveSet_card {Ω : Type*} [MeasurableSpace Ω]
    (c : ℕ → Ω → ℝ) {G : ℕ → Ω → ℕ} (hG : ∀ k, Measurable (G k)) (n : ℕ) :
    Measurable (fun ω ↦ (reversedAliveSet c G n ω).card) := by
  simp_rw [reversedAliveSet_card_eq]
  refine measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
  exact Measurable.ite (measurableSet_le measurable_const (hG k))
    measurable_const measurable_const

/-! ### Distributional symmetry of the population process -/

/-- Joint law of `(c k, G k)` as the composition-product `μ ⊗ₘ shiftedGeometricKernel`. -/
theorem hasLaw_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) (k : ℕ) :
    HasLaw (fun ω ↦ (c k ω, G k ω)) (μ ⊗ₘ shiftedGeometricKernel) P where
  aemeasurable := (hG_cond k).aemeasurable
  map_eq := by rw [(hG_cond k).map_eq, (hc_law k).map_eq]

private lemma identDistrib_finWindow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    IdentDistrib
      (fun ω (k : Fin (n + 1)) ↦ (c k ω, G k ω))
      (fun ω (k : Fin (n + 1)) ↦ (c (n - k) ω, G (n - k) ω)) P P := by
  have hmeas_fwd : Measurable (fun ω (k : Fin (n + 1)) ↦ (c k ω, G k ω)) :=
    measurable_pi_iff.mpr fun k ↦ (hc_meas k).prodMk (hG_meas k)
  have hmeas_rev : Measurable (fun ω (k : Fin (n + 1)) ↦ (c (n - k) ω, G (n - k) ω)) :=
    measurable_pi_iff.mpr fun k ↦ (hc_meas (n - k)).prodMk (hG_meas (n - k))
  have hind_fwd : iIndepFun (fun (k : Fin (n + 1)) ω ↦ (c k ω, G k ω)) P :=
    hindep.precomp Fin.val_injective
  have hrev_inj : Function.Injective (fun k : Fin (n + 1) ↦ n - (k : ℕ)) := by
    intro k₁ k₂ h
    dsimp only at h
    have hk₁ := k₁.isLt
    have hk₂ := k₂.isLt
    ext
    omega
  have hind_rev : iIndepFun (fun (k : Fin (n + 1)) ω ↦ (c (n - k) ω, G (n - k) ω)) P :=
    hindep.precomp hrev_inj
  have hmap_fwd : P.map (fun ω (k : Fin (n + 1)) ↦ (c k ω, G k ω)) =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ ⊗ₘ shiftedGeometricKernel) := by
    rw [hind_fwd.map_fun_eq_pi_map
      (fun k : Fin (n + 1) ↦ ((hc_meas k).prodMk (hG_meas k)).aemeasurable)]
    congr 1
    ext1 k
    exact (hasLaw_pair hc_law hG_cond k).map_eq
  have hmap_rev : P.map (fun ω (k : Fin (n + 1)) ↦ (c (n - k) ω, G (n - k) ω)) =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ ⊗ₘ shiftedGeometricKernel) := by
    rw [hind_rev.map_fun_eq_pi_map
      (fun k : Fin (n + 1) ↦ ((hc_meas (n - k)).prodMk (hG_meas (n - k))).aemeasurable)]
    congr 1
    ext1 k
    exact (hasLaw_pair hc_law hG_cond (n - k)).map_eq
  exact ⟨hmeas_fwd.aemeasurable, hmeas_rev.aemeasurable, hmap_fwd.trans hmap_rev.symm⟩

private def windowPointMeasure (n : ℕ) (x : Fin (n + 1) → ℝ × ℕ) : Measure (ℕ × ℝ) :=
  ∑ k : Fin (n + 1), if (k : ℕ) ≤ (x k).2 then Measure.dirac ((k : ℕ), (x k).1) else 0

private lemma measurable_windowPointMeasure (n : ℕ) : Measurable (windowPointMeasure n) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heval : (fun x : Fin (n + 1) → ℝ × ℕ ↦ windowPointMeasure n x E) =
      fun x ↦ ∑ k : Fin (n + 1),
        if (k : ℕ) ≤ (x k).2 then E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((k : ℕ), (x k).1) else 0 := by
    ext x
    rw [windowPointMeasure, measure_finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · exact Measure.dirac_apply' _ hE
    · simp
  rw [heval]
  refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
  have hk_meas : Measurable (fun x : Fin (n + 1) → ℝ × ℕ ↦ (x k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  have hp_meas : Measurable (fun x : Fin (n + 1) → ℝ × ℕ ↦ ((k : ℕ), (x k).1)) :=
    measurable_const.prodMk (measurable_fst.comp (measurable_pi_apply k))
  exact Measurable.ite (measurableSet_Ici.preimage hk_meas)
    ((measurable_const.indicator hE).comp hp_meas) measurable_const

private lemma windowPointMeasure_eq_reversedAliveSet {Ω : Type*}
    (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    windowPointMeasure n (fun k : Fin (n + 1) ↦ (c k ω, G k ω)) =
      finsetPointMeasure (reversedAliveSet c G n ω) := by
  rw [windowPointMeasure, finsetPointMeasure_reversedAliveSet]
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ if i ≤ G i ω then Measure.dirac (i, c i ω) else 0) (n + 1)

/-- Equality in distribution $\hat{A}_n \stackrel{\mathrm{d}}{=} \tilde{A}_n$ between the
age-indexed population point measure and the dual point measure at time $n$. -/
theorem identDistrib_ageAliveSet_pointMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    IdentDistrib
      (fun ω ↦ finsetPointMeasure (ageAliveSet c G n ω))
      (fun ω ↦ finsetPointMeasure (reversedAliveSet c G n ω)) P P := by
  have hwin := (identDistrib_finWindow hc_meas hG_meas hindep hc_law hG_cond n).comp
    (measurable_windowPointMeasure n)
  have hfwd : (windowPointMeasure n ∘ fun ω (k : Fin (n + 1)) ↦ (c k ω, G k ω)) =
      fun ω ↦ finsetPointMeasure (reversedAliveSet c G n ω) := by
    ext1 ω
    exact windowPointMeasure_eq_reversedAliveSet c G n ω
  have hrev : (windowPointMeasure n ∘ fun ω (k : Fin (n + 1)) ↦ (c (n - k) ω, G (n - k) ω)) =
      fun ω ↦ finsetPointMeasure (ageAliveSet c G n ω) := by
    ext1 ω
    rw [Function.comp_apply,
      windowPointMeasure_eq_reversedAliveSet (fun k ↦ c (n - k)) (fun k ↦ G (n - k)) n ω,
      ← ageAliveSet_eq_reversedAliveSet]
  rw [hfwd, hrev] at hwin
  exact hwin.symm

/-- Equality in distribution $|A_n| \stackrel{\mathrm{d}}{=} |\tilde{A}_n|$ between the population
size at time $n$ and the cardinality of the dual set $\tilde{A}_n$. -/
theorem identDistrib_aliveSet_card_reversedAliveSet_card
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    (n : ℕ) :
    IdentDistrib
      (fun ω ↦ (aliveSet c G n ω).card)
      (fun ω ↦ (reversedAliveSet c G n ω).card) P P := by
  let countFn : (Fin (n + 1) → ℝ × ℕ) → ℕ :=
    fun x ↦ ∑ k : Fin (n + 1), if (k : ℕ) ≤ (x k).2 then 1 else 0
  have hcount_meas : Measurable countFn := by
    refine Finset.measurable_fun_sum _ fun k _ ↦ ?_
    exact Measurable.ite
      (measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply k)))
      measurable_const measurable_const
  have hwin := (identDistrib_finWindow hc_meas hG_meas hindep hc_law hG_cond n).comp hcount_meas
  have hfwd : (countFn ∘ fun ω (k : Fin (n + 1)) ↦ (c k ω, G k ω)) =
      fun ω ↦ (reversedAliveSet c G n ω).card := by
    ext ω
    simp only [Function.comp_apply, countFn, reversedAliveSet_def]
    have hinj : Function.Injective (fun k ↦ (k, c k ω)) := fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if i ≤ G i ω then 1 else 0) (n + 1)
  have hrev : (countFn ∘ fun ω (k : Fin (n + 1)) ↦ (c (n - k) ω, G (n - k) ω)) =
      fun ω ↦ (aliveSet c G n ω).card := by
    ext ω
    rw [← ageAliveSet_card_eq, ageAliveSet_eq_reversedAliveSet]
    simp only [Function.comp_apply, countFn, reversedAliveSet_def]
    have hinj : Function.Injective (fun k ↦ (k, c (n - k) ω)) :=
      fun k₁ k₂ h ↦ (Prod.ext_iff.1 h).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if i ≤ G (n - i) ω then 1 else 0) (n + 1)
  rw [hfwd, hrev] at hwin
  exact hwin.symm

/-! ### Canonical infinite-product realization and non-vacuity witness -/

/-- Canonical sample space `ℕ → ℝ × ℕ` carrying the sequence of pairs `(c_k, G_k)`. -/
abbrev CanonicalOmega : Type := ℕ → ℝ × ℕ

/-- Canonical infinite-product probability measure on `CanonicalOmega` with i.i.d. coordinate law
`μ ⊗ₘ shiftedGeometricKernel`. -/
def canonicalMeasure (μ : Measure ℝ) : Measure CanonicalOmega :=
  Measure.infinitePi (fun _ ↦ μ ⊗ₘ shiftedGeometricKernel)

instance isProbabilityMeasure_canonicalMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (canonicalMeasure μ) := by
  rw [canonicalMeasure]
  infer_instance

/-- The $k$-th individual's genetic marker on `CanonicalOmega`. -/
def canonicalMarker (k : ℕ) (ω : CanonicalOmega) : ℝ := (ω k).1

/-- The $k$-th individual's survival time on `CanonicalOmega`. -/
def canonicalSurvival (k : ℕ) (ω : CanonicalOmega) : ℕ := (ω k).2

/-- Measurability of `canonicalMarker k`. -/
@[fun_prop]
theorem measurable_canonicalMarker (k : ℕ) : Measurable (canonicalMarker k) :=
  measurable_fst.comp (measurable_pi_apply k)

/-- Measurability of `canonicalSurvival k`. -/
@[fun_prop]
theorem measurable_canonicalSurvival (k : ℕ) : Measurable (canonicalSurvival k) :=
  measurable_snd.comp (measurable_pi_apply k)

/-- Mutual independence of the coordinate pairs `(canonicalMarker k, canonicalSurvival k)` under
`canonicalMeasure μ`. -/
theorem iIndepFun_canonical (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun k ω ↦ (canonicalMarker k ω, canonicalSurvival k ω)) (canonicalMeasure μ) := by
  simpa [canonicalMeasure, canonicalMarker, canonicalSurvival] using
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ ⊗ₘ shiftedGeometricKernel)
      (X := fun (_ : ℕ) (p : ℝ × ℕ) ↦ p) (fun _ ↦ measurable_id)

/-- Marginal distribution of `canonicalMarker k` under `canonicalMeasure μ`. -/
theorem hasLaw_canonicalMarker (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    HasLaw (canonicalMarker k) μ (canonicalMeasure μ) where
  aemeasurable := (measurable_canonicalMarker k).aemeasurable
  map_eq := by
    have hcomp : canonicalMarker k = Prod.fst ∘ (fun ω : CanonicalOmega ↦ ω k) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply k), canonicalMeasure,
      Measure.infinitePi_map_eval]
    exact Measure.fst_compProd μ shiftedGeometricKernel

/-- Conditional distribution of `canonicalSurvival k` given `canonicalMarker k` under
`canonicalMeasure μ`. -/
theorem hasCondDistrib_canonicalSurvival (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    HasCondDistrib (canonicalSurvival k) (canonicalMarker k) shiftedGeometricKernel
      (canonicalMeasure μ) where
  aemeasurable := ((measurable_canonicalMarker k).prodMk
    (measurable_canonicalSurvival k)).aemeasurable
  map_eq := by
    rw [(hasLaw_canonicalMarker μ k).map_eq]
    simpa [canonicalMeasure, canonicalMarker, canonicalSurvival] using
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ ⊗ₘ shiftedGeometricKernel) k

private theorem uniformMeasure_zero_half_Ioo_zero_one :
    TauCeti.Probability.uniformMeasure 0 (1 / 2) (Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc 0 (1 / 2) = Set.Ioc 0 (1 / 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · rintro ⟨hx0, hx1⟩
      exact ⟨⟨hx0, by linarith⟩, ⟨hx0, hx1⟩⟩
  rw [hinter, Real.volume_Ioc]
  refine ENNReal.inv_mul_cancel ?_ ?_
  · simp
  · simp

/-- Intended-domain non-vacuity witness: the uniform law on `(0, 1/2)` together with the canonical
product space `CanonicalOmega` satisfies all hypotheses of the population model, including strict
unit-interval support `μ (Set.Ioo 0 1) = 1`, independence, marginal marker law, and conditional
shifted-geometric survival distribution. -/
theorem exists_intendedDomain_population_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ),
      μ (Set.Ioo (0 : ℝ) 1) = 1 ∧
      (∀ k, Measurable (c k)) ∧
      (∀ k, Measurable (G k)) ∧
      iIndepFun (fun k ω ↦ (c k ω, G k ω)) P ∧
      (∀ k, HasLaw (c k) μ P) ∧
      (∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 2)
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact ⟨CanonicalOmega, inferInstance, canonicalMeasure μ,
    isProbabilityMeasure_canonicalMeasure μ, μ, hμ, canonicalMarker, canonicalSurvival,
    uniformMeasure_zero_half_Ioo_zero_one, measurable_canonicalMarker,
    measurable_canonicalSurvival, iIndepFun_canonical μ, hasLaw_canonicalMarker μ,
    hasCondDistrib_canonicalSurvival μ⟩

end Papers.arxiv_2307_09940
