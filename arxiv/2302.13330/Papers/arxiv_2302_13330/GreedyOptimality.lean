module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.Properties

/-!
# Optimal Greedy Strategy for Minimum Degree

Trajectory hitting times, stochastic domination between adaptive strategies, and optimality of the
minimum-degree greedy strategy $\mathcal{S}_0$ for achieving minimum valency at least $\ell$ under
standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat
and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `hittingTime`, `hittingTime_le_coe_iff`, `measurableSet_hittingTime_le`,
  `trajMeasure_real_hittingTime_le`: trajectory hitting time on `ℕ → StepSample n k` and identity
  with `SemiRandomStrategy.probGraph` for monotone properties.
* `SemiRandomStrategy.Dominates`, `SemiRandomStrategy.dominates_iff_probGraph_le`,
  `SemiRandomStrategy.Dominates.strategyHatTau_le`: hitting-time stochastic domination preorder on
  adaptive strategies and threshold comparison.
* `greedyMinDegChoice`, `greedyMinDegStrategy`, `SemiRandomStrategy.IsMinDegGreedy`,
  `greedyMinDegChoice_fst_degree_le`, `greedyMinDegChoice_snd_degree_eq_of_ne`: canonical
  deterministic minimum-degree greedy strategy $\mathcal{S}_0$, general tie-breaking greedy
  predicate, and one-step valency APIs.
* `SemiRandomStrategy.IsMinDegGreedy.dominates`, `greedyMinDegStrategy_dominates`,
  `hatTau_minDegreeProp_eq_greedyMinDegStrategy`: stochastic optimality of $\mathcal{S}_0$ against
  arbitrary adaptive strategies for `minDegreeProp ℓ`.
* `greedyMinDegStrategy_fin_two_benchmark`: explicit separation on `n = 2, k = 1, ℓ = 1, t = 1`
  between `greedyMinDegStrategy 2 1` (`probGraph = 1`) and the loop strategy (`probGraph = 0`).

## Source correspondence

Source file: `main.tex`:
* Section 3.1 (`\label{sec:min_degree_optimal}`, lines 270--279): `hittingTime`,
  `SemiRandomStrategy.Dominates`, `greedyMinDegChoice`, `greedyMinDegStrategy`,
  `SemiRandomStrategy.IsMinDegGreedy`.
* Section 3.1 (`\label{lem:optimalstrategy}`, lines 280--297):
  `SemiRandomStrategy.IsMinDegGreedy.dominates`, `greedyMinDegStrategy_dominates`,
  `hatTau_minDegreeProp_eq_greedyMinDegStrategy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Asymptotics Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Topology

/-! ### Section 1: Trajectory Hitting Time and Strategy Domination -/

section HittingTimeAndDomination

/-- Trajectory hitting time `inf {m : ℕ | P (trajGraph n ω m)}` valued in `ℕ∞` along an infinite
sample trajectory `ω : ℕ → StepSample n k`. -/
noncomputable def hittingTime (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ}
    (ω : ℕ → StepSample n k) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ m : ℕ, t = m ∧ P (trajGraph n ω m)}

/-- Explicit unfolding equation for `hittingTime`. -/
theorem hittingTime_def (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ}
    (ω : ℕ → StepSample n k) :
    hittingTime P ω = sInf {t : ℕ∞ | ∃ m : ℕ, t = m ∧ P (trajGraph n ω m)} := (rfl)

/-- Satisfaction of `P` at round `t` upper-bounds `hittingTime P ω` by `(t : ℕ∞)`. -/
theorem hittingTime_le_of_trajGraph {P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop} {n k : ℕ}
    {ω : ℕ → StepSample n k} {t : ℕ} (h : P (trajGraph n ω t)) :
    hittingTime P ω ≤ (t : ℕ∞) := sInf_le ⟨t, rfl, h⟩

private lemma hittingTime_le_coe_iff_exists (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ}
    (ω : ℕ → StepSample n k) (t : ℕ) :
    hittingTime P ω ≤ (t : ℕ∞) ↔ ∃ m ≤ t, P (trajGraph n ω m) := by
  refine ⟨fun hle ↦ ?_, fun ⟨m, hmt, hm⟩ ↦
    (hittingTime_le_of_trajGraph hm).trans (Nat.cast_le.mpr hmt)⟩
  by_contra! hnone
  have hgt : ((t + 1 : ℕ) : ℕ∞) ≤ hittingTime P ω := le_sInf fun x ⟨m, hx, hm⟩ ↦ by
    subst hx; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hmt ↦ hnone m hmt hm))
  exact absurd (hgt.trans hle) (by norm_cast; omega)

/-- For a monotone multigraph property `P`, `hittingTime P ω ≤ (t : ℕ∞)` holds if and only if
`P (trajGraph n ω t)` holds at round `t`. -/
theorem hittingTime_le_coe_iff {P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop}
    (hP : IsMonotoneGraphProp P) {n k : ℕ} (ω : ℕ → StepSample n k) (t : ℕ) :
    hittingTime P ω ≤ (t : ℕ∞) ↔ P (trajGraph n ω t) := by
  rw [hittingTime_le_coe_iff_exists]
  refine ⟨fun ⟨m, hmt, hm⟩ ↦ ?_, fun ht ↦ ⟨t, le_rfl, ht⟩⟩
  rw [trajGraph_def] at hm ⊢
  exact (isMonotoneGraphProp_def P).mp hP (semiRandomGraph_isSpanningSubgraph (trajEdges ω) hmt) hm

/-- Measurability of the sublevel event `{ω | hittingTime P ω ≤ x}` on the trajectory space for
every `x : ℕ∞`. -/
theorem measurableSet_hittingTime_le (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ}
    (x : ℕ∞) : MeasurableSet {ω : ℕ → StepSample n k | hittingTime P ω ≤ x} := by
  cases x with
  | top =>
    have huniv : {ω : ℕ → StepSample n k | hittingTime P ω ≤ ⊤} = Set.univ := by ext ω; simp
    exact huniv ▸ MeasurableSet.univ
  | coe t =>
    have heq : {ω : ℕ → StepSample n k | hittingTime P ω ≤ (t : ℕ∞)} =
        ⋃ m ∈ Finset.Iic t, {ω : ℕ → StepSample n k | P (trajGraph n ω m)} := by
      ext ω; simp [hittingTime_le_coe_iff_exists]
    exact heq ▸ Finset.measurableSet_biUnion _ fun m _ ↦
      SemiRandomStrategy.measurableSet_trajGraph P m

/-- For a monotone multigraph property `P`, the real trajectory probability of hitting `P` by round
`t` equals `S.probGraph P t`. -/
theorem trajMeasure_real_hittingTime_le {P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop}
    (hP : IsMonotoneGraphProp P) {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k) (t : ℕ) :
    S.trajMeasure.real {ω | hittingTime P ω ≤ (t : ℕ∞)} = S.probGraph P t := by
  have heq : {ω : ℕ → StepSample n k | hittingTime P ω ≤ (t : ℕ∞)} =
      {ω : ℕ → StepSample n k | P (trajGraph n ω t)} :=
    Set.ext fun ω ↦ hittingTime_le_coe_iff hP ω t
  rw [heq, S.trajMeasure_real_trajGraph_eq_probGraph P t]

namespace SemiRandomStrategy

/-- Strategy `S₁` stochastically dominates `S₂` with respect to hitting `P` if at every finite
round `t : ℕ`, `S₁` achieves `hittingTime P ω ≤ t` with probability at least that of `S₂`. -/
def Dominates (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ} [NeZero n]
    (S₁ S₂ : SemiRandomStrategy n k) : Prop :=
  ∀ t : ℕ, S₂.trajMeasure.real {ω | hittingTime P ω ≤ (t : ℕ∞)} ≤
    S₁.trajMeasure.real {ω | hittingTime P ω ≤ (t : ℕ∞)}

/-- Explicit unfolding characterization of `SemiRandomStrategy.Dominates`. -/
theorem dominates_def (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ} [NeZero n]
    (S₁ S₂ : SemiRandomStrategy n k) :
    S₁.Dominates P S₂ ↔ ∀ t : ℕ, S₂.trajMeasure.real {ω | hittingTime P ω ≤ (t : ℕ∞)} ≤
      S₁.trajMeasure.real {ω | hittingTime P ω ≤ (t : ℕ∞)} := (Iff.rfl)

/-- For a monotone multigraph property `P`, `S₁.Dominates P S₂` holds if and only if
`S₂.probGraph P t ≤ S₁.probGraph P t` for all `t : ℕ`. -/
theorem dominates_iff_probGraph_le {P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop}
    (hP : IsMonotoneGraphProp P) {n k : ℕ} [NeZero n] (S₁ S₂ : SemiRandomStrategy n k) :
    S₁.Dominates P S₂ ↔ ∀ t : ℕ, S₂.probGraph P t ≤ S₁.probGraph P t := by
  simp_rw [dominates_def, trajMeasure_real_hittingTime_le hP]

/-- Reflexivity of strategy domination `SemiRandomStrategy.Dominates`. -/
theorem Dominates.refl (P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop) {n k : ℕ} [NeZero n]
    (S : SemiRandomStrategy n k) : S.Dominates P S := fun _ ↦ le_rfl

/-- Transitivity of strategy domination `SemiRandomStrategy.Dominates`. -/
theorem Dominates.trans {P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop} {n k : ℕ} [NeZero n]
    {S₁ S₂ S₃ : SemiRandomStrategy n k} (h₁₂ : S₁.Dominates P S₂) (h₂₃ : S₂.Dominates P S₃) :
    S₁.Dominates P S₃ := fun t ↦ (h₂₃ t).trans (h₁₂ t)

/-- If `S₁` dominates `S₂` for a monotone property `P`, then `strategyHatTau P S₁ q ≤
strategyHatTau P S₂ q` for every target probability `q : ℝ`. -/
theorem Dominates.strategyHatTau_le {P : ∀ ⦃m : ℕ⦄, Graph (Fin m) ℕ → Prop}
    (hP : IsMonotoneGraphProp P) {n k : ℕ} [NeZero n] {S₁ S₂ : SemiRandomStrategy n k}
    (hdom : S₁.Dominates P S₂) (q : ℝ) :
    strategyHatTau P S₁ q ≤ strategyHatTau P S₂ q := by
  have hprob := (dominates_iff_probGraph_le hP S₁ S₂).mp hdom
  rw [strategyHatTau_def, strategyHatTau_def]
  exact sInf_le_sInf fun _ ⟨t₀, ht₀, hq⟩ ↦ ⟨t₀, ht₀, hq.trans (hprob t₀)⟩

end SemiRandomStrategy

end HittingTimeAndDomination

/-! ### Section 2: Minimum-Degree Greedy Strategy $\mathcal{S}_0$ and Step APIs -/

section GreedyStrategy

private lemma argminSet_nonempty {m : ℕ} [NeZero m] (f : Fin m → ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin m, f i ≤ f j).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

private noncomputable def argminFin {m : ℕ} [NeZero m] (f : Fin m → ℕ) : Fin m :=
  (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin m, f i ≤ f j).min' (argminSet_nonempty f)

private lemma argminFin_le {m : ℕ} [NeZero m] (f : Fin m → ℕ) (j : Fin m) :
    f (argminFin f) ≤ f j :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (argminSet_nonempty f))).2 j

/-- Canonical deterministic minimum-degree greedy choice at round `t`: given prior history `hist`
and offered squares `sq : Fin k → Fin n`, selects the smallest index `i_t : Fin k` minimizing
`(semiRandomGraphOfHist hist).degree (sq i)` and then the smallest vertex `v_t : Fin n` minimizing
the post-square degree `(semiRandomGraphOfHist hist).degree v + (if v = sq i_t then 1 else 0)`. -/
noncomputable def greedyMinDegChoice {n k : ℕ} [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) : Fin k × Fin n :=
  let G := semiRandomGraphOfHist hist
  let i₀ := argminFin fun i : Fin k ↦ G.degree (sq i)
  (i₀, argminFin fun v : Fin n ↦ G.degree v + if v = sq i₀ then 1 else 0)

/-- Canonical deterministic minimum-degree greedy strategy $\mathcal{S}_0$ on `Fin n` for `k`
offered squares. -/
noncomputable def greedyMinDegStrategy (n k : ℕ) [NeZero n] [NeZero k] :
    SemiRandomStrategy n k :=
  SemiRandomStrategy.ofDet greedyMinDegChoice

/-- Explicit unfolding equation for `greedyMinDegStrategy`. -/
theorem greedyMinDegStrategy_def (n k : ℕ) [NeZero n] [NeZero k] :
    greedyMinDegStrategy n k = SemiRandomStrategy.ofDet greedyMinDegChoice := (rfl)

@[simp, grind =]
theorem greedyMinDegStrategy_choose {n k : ℕ} [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    (greedyMinDegStrategy n k).choose t hist sq = PMF.pure (greedyMinDegChoice t hist sq) := by
  rw [greedyMinDegStrategy_def, SemiRandomStrategy.ofDet_choose]

/-- Predicate characterizing all (possibly randomized) tie-breaking minimum-degree greedy
strategies: every pair `iv` in the support of `S.choose t hist sq` selects an offered square of
minimum pre-round degree and places the circle on a vertex of minimum post-square degree. -/
def SemiRandomStrategy.IsMinDegGreedy {n k : ℕ} (S : SemiRandomStrategy n k) : Prop :=
  ∀ (t : ℕ) (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) (iv : Fin k × Fin n),
    iv ∈ (S.choose t hist sq).support →
      (∀ j : Fin k, (semiRandomGraphOfHist hist).degree (sq iv.1) ≤
        (semiRandomGraphOfHist hist).degree (sq j)) ∧
      (∀ w : Fin n,
        (semiRandomGraphOfHist hist).degree iv.2 + (if iv.2 = sq iv.1 then 1 else 0) ≤
          (semiRandomGraphOfHist hist).degree w + (if w = sq iv.1 then 1 else 0))

/-- Explicit unfolding characterization of `SemiRandomStrategy.IsMinDegGreedy`. -/
theorem SemiRandomStrategy.isMinDegGreedy_def {n k : ℕ} (S : SemiRandomStrategy n k) :
    S.IsMinDegGreedy ↔
      ∀ (t : ℕ) (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) (iv : Fin k × Fin n),
        iv ∈ (S.choose t hist sq).support →
          (∀ j : Fin k, (semiRandomGraphOfHist hist).degree (sq iv.1) ≤
            (semiRandomGraphOfHist hist).degree (sq j)) ∧
          (∀ w : Fin n,
            (semiRandomGraphOfHist hist).degree iv.2 + (if iv.2 = sq iv.1 then 1 else 0) ≤
              (semiRandomGraphOfHist hist).degree w + (if w = sq iv.1 then 1 else 0)) := (Iff.rfl)

/-- The square selected by `greedyMinDegChoice` has degree at most every offered square's degree. -/
theorem greedyMinDegChoice_fst_degree_le {n k : ℕ} [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) (j : Fin k) :
    (semiRandomGraphOfHist hist).degree (sq (greedyMinDegChoice t hist sq).1) ≤
      (semiRandomGraphOfHist hist).degree (sq j) :=
  argminFin_le (fun i : Fin k ↦ (semiRandomGraphOfHist hist).degree (sq i)) j

/-- The circle vertex selected by `greedyMinDegChoice` minimizes post-square degree over `Fin n`. -/
theorem greedyMinDegChoice_snd_degree_add_ite_le {n k : ℕ} [NeZero n] [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) (w : Fin n) :
    (semiRandomGraphOfHist hist).degree (greedyMinDegChoice t hist sq).2 +
        (if (greedyMinDegChoice t hist sq).2 = sq (greedyMinDegChoice t hist sq).1 then 1 else 0) ≤
      (semiRandomGraphOfHist hist).degree w +
        (if w = sq (greedyMinDegChoice t hist sq).1 then 1 else 0) := by
  let f : Fin n → ℕ := fun v ↦ (semiRandomGraphOfHist hist).degree v +
    if v = sq (argminFin fun i : Fin k ↦ (semiRandomGraphOfHist hist).degree (sq i)) then 1 else 0
  exact argminFin_le f w

/-- The canonical deterministic strategy `greedyMinDegStrategy n k` satisfies `IsMinDegGreedy`. -/
theorem isMinDegGreedy_greedyMinDegStrategy (n k : ℕ) [NeZero n] [NeZero k] :
    (greedyMinDegStrategy n k).IsMinDegGreedy := by
  intro t hist sq iv hiv
  rw [greedyMinDegStrategy_choose, PMF.support_pure, Set.mem_singleton_iff] at hiv
  subst hiv
  exact ⟨greedyMinDegChoice_fst_degree_le t hist sq,
    greedyMinDegChoice_snd_degree_add_ite_le t hist sq⟩

/-- If `q` lower-bounds all vertex degrees in `semiRandomGraphOfHist hist` and some vertex distinct
from the chosen square `sq (greedyMinDegChoice t hist sq).1` has degree `q`, then the greedy circle
choice lands on a vertex of degree `q` distinct from that square. -/
theorem greedyMinDegChoice_snd_degree_eq_of_ne {n k : ℕ} [NeZero n] [NeZero k] {t : ℕ}
    {hist : Fin t → Fin n × Fin n} {sq : Fin k → Fin n} {q : ℕ}
    (hmin : ∀ w : Fin n, q ≤ (semiRandomGraphOfHist hist).degree w)
    (hex : ∃ w : Fin n, w ≠ sq (greedyMinDegChoice t hist sq).1 ∧
      (semiRandomGraphOfHist hist).degree w = q) :
    (semiRandomGraphOfHist hist).degree (greedyMinDegChoice t hist sq).2 = q ∧
      (greedyMinDegChoice t hist sq).2 ≠ sq (greedyMinDegChoice t hist sq).1 := by
  obtain ⟨w, hw_ne, hw_deg⟩ := hex
  have hle := greedyMinDegChoice_snd_degree_add_ite_le t hist sq w
  simp only [hw_ne, ↓reduceIte, add_zero, hw_deg] at hle
  have hge := hmin (greedyMinDegChoice t hist sq).2
  by_cases heq : (greedyMinDegChoice t hist sq).2 = sq (greedyMinDegChoice t hist sq).1
  · simp only [heq, ↓reduceIte] at hle; rw [heq] at hge; omega
  · simp only [heq, ↓reduceIte, add_zero] at hle; exact ⟨by omega, heq⟩

/-- If `q` is the minimum degree of `semiRandomGraphOfHist hist` and the chosen square lands on a
vertex of degree strictly above `q`, then the greedy circle lands on a vertex of degree `q`
distinct from the chosen square. -/
theorem greedyMinDegChoice_snd_degree_eq_of_lt {n k : ℕ} [NeZero n] [NeZero k] {t : ℕ}
    {hist : Fin t → Fin n × Fin n} {sq : Fin k → Fin n} {q : ℕ}
    (hmin : ∀ w : Fin n, q ≤ (semiRandomGraphOfHist hist).degree w)
    (hex : ∃ w : Fin n, (semiRandomGraphOfHist hist).degree w = q)
    (hlt : q < (semiRandomGraphOfHist hist).degree (sq (greedyMinDegChoice t hist sq).1)) :
    (semiRandomGraphOfHist hist).degree (greedyMinDegChoice t hist sq).2 = q ∧
      (greedyMinDegChoice t hist sq).2 ≠ sq (greedyMinDegChoice t hist sq).1 := by
  obtain ⟨w, hw⟩ := hex
  exact greedyMinDegChoice_snd_degree_eq_of_ne hmin ⟨w, fun h ↦ by subst h; omega, hw⟩

/-- If `q` lower-bounds all degrees in `semiRandomGraphOfHist hist` and at least two vertices have
degree `q`, then the greedy circle lands on a vertex of degree `q` distinct from the chosen
square. -/
theorem greedyMinDegChoice_snd_degree_eq_of_two_le_card {n k : ℕ} [NeZero n] [NeZero k] {t : ℕ}
    {hist : Fin t → Fin n × Fin n} {sq : Fin k → Fin n} {q : ℕ}
    (hmin : ∀ w : Fin n, q ≤ (semiRandomGraphOfHist hist).degree w)
    (hcard : 2 ≤ (Finset.univ.filter
      fun w : Fin n ↦ (semiRandomGraphOfHist hist).degree w = q).card) :
    (semiRandomGraphOfHist hist).degree (greedyMinDegChoice t hist sq).2 = q ∧
      (greedyMinDegChoice t hist sq).2 ≠ sq (greedyMinDegChoice t hist sq).1 := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_mem_ne (Nat.one_lt_two.trans_le hcard)
    (sq (greedyMinDegChoice t hist sq).1)
  exact greedyMinDegChoice_snd_degree_eq_of_ne hmin ⟨w, hw_ne, (Finset.mem_filter.mp hw_mem).2⟩

end GreedyStrategy

/-! ### Section 3: Proof of Greedy Strategy Optimality via Robin Hood Value Induction -/

section OptimalityProof

private lemma sum_pmf_bind_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  have h1 : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma sum_pmf_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (φ : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map φ) b).toReal * g b = ∑ a : α, (p a).toReal * g (φ a) := by
  classical
  have h1 : ∀ b : β, ((p.map φ) b).toReal =
      ∑ a : α, if b = φ a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
      split_ifs <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := congrArg ENNReal.toReal (by simpa [tsum_fintype] using p.tsum_coe)
  rwa [ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), ENNReal.toReal_one] at h

private def addOne {n : ℕ} (d : Fin n → ℕ) (x : Fin n) : Fin n → ℕ :=
  Function.update d x (d x + 1)

private lemma addOne_apply {n : ℕ} (d : Fin n → ℕ) (x y : Fin n) :
    addOne d x y = d y + if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [addOne, h]

private lemma degree_semiRandomGraphOfHist_snoc_eq_addOne {n t : ℕ}
    (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)).degree =
      addOne (addOne (semiRandomGraphOfHist hist).degree uv.1) uv.2 := by
  funext w; rw [degree_semiRandomGraphOfHist_snoc, addOne_apply, addOne_apply]
  by_cases h1 : w = uv.1 <;> by_cases h2 : w = uv.2 <;> simp [h1, h2, eq_comm]

private def robinHoodUpdate {n : ℕ} (d : Fin n → ℕ) (u v : Fin n) : Fin n → ℕ :=
  Function.update (Function.update d u (d u + 1)) v (d v - 1)

private lemma robinHoodUpdate_apply {n : ℕ} (d : Fin n → ℕ) (u v x : Fin n) :
    robinHoodUpdate d u v x = if x = v then d v - 1 else if x = u then d u + 1 else d x := by
  simp [robinHoodUpdate, Function.update_apply]

private structure IsSchurConcaveDeg {n : ℕ} (F : (Fin n → ℕ) → ℝ) : Prop where
  mono : ∀ {d d' : Fin n → ℕ}, (∀ x, d x ≤ d' x) → F d ≤ F d'
  perm : ∀ (d : Fin n → ℕ) (π : Equiv.Perm (Fin n)), F (d ∘ π) = F d
  robinHood : ∀ (d : Fin n → ℕ) (u v : Fin n), d u + 2 ≤ d v → F d ≤ F (robinHoodUpdate d u v)

private lemma IsSchurConcaveDeg.addOne_le_addOne_of_le {n : ℕ} {F : (Fin n → ℕ) → ℝ}
    (hF : IsSchurConcaveDeg F) (d : Fin n → ℕ) {u v : Fin n} (huv : d u ≤ d v) :
    F (addOne d v) ≤ F (addOne d u) := by
  rcases eq_or_ne u v with rfl | hne
  · exact le_rfl
  rcases eq_or_lt_of_le huv with heq | hlt
  · have hswap : addOne d v = addOne d u ∘ Equiv.swap u v := by
      funext x; simp only [Function.comp_apply, addOne_apply, Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> omega
    rw [hswap, hF.perm]
  · have h2 : addOne d v u + 2 ≤ addOne d v v := by
      simp only [addOne_apply, hne, ↓reduceIte]; omega
    have hrh : robinHoodUpdate (addOne d v) u v = addOne d u := by
      funext x; simp only [robinHoodUpdate_apply, addOne_apply]; split_ifs <;> subst_vars <;> omega
    simpa only [hrh] using hF.robinHood (addOne d v) u v h2

private lemma IsSchurConcaveDeg.addOne_eq_addOne_of_eq {n : ℕ} {F : (Fin n → ℕ) → ℝ}
    (hF : IsSchurConcaveDeg F) (d : Fin n → ℕ) {u v : Fin n} (huv : d u = d v) :
    F (addOne d u) = F (addOne d v) :=
  le_antisymm (hF.addOne_le_addOne_of_le d huv.ge) (hF.addOne_le_addOne_of_le d huv.le)

private lemma IsSchurConcaveDeg.addOne_le_addOne_robinHoodUpdate {n : ℕ} {F : (Fin n → ℕ) → ℝ}
    (hF : IsSchurConcaveDeg F) (d : Fin n → ℕ) {u v : Fin n} (huv : d u + 2 ≤ d v) (w : Fin n) :
    F (addOne d w) ≤ F (addOne (robinHoodUpdate d u v) w) := by
  have hne : u ≠ v := fun h ↦ by subst h; omega
  rcases eq_or_ne w u with rfl | hwu
  · by_cases h3 : d w + 3 ≤ d v
    · have h2 : addOne d w w + 2 ≤ addOne d w v := by
        simp only [addOne_apply, hne.symm, ↓reduceIte]; omega
      have hrh : robinHoodUpdate (addOne d w) w v = addOne (robinHoodUpdate d w v) w := by
        funext x; simp only [robinHoodUpdate_apply, addOne_apply]
        split_ifs <;> subst_vars <;> omega
      simpa only [hrh] using hF.robinHood (addOne d w) w v h2
    · have hswap : addOne (robinHoodUpdate d w v) w = addOne d w ∘ Equiv.swap w v := by
        funext x
        simp only [Function.comp_apply, robinHoodUpdate_apply, addOne_apply, Equiv.swap_apply_def]
        split_ifs <;> subst_vars <;> omega
      rw [hswap, hF.perm]
  · rcases eq_or_ne w v with rfl | hwv
    · have hrh : addOne (robinHoodUpdate d u w) w = addOne d u := by
        funext x; simp only [robinHoodUpdate_apply, addOne_apply]
        split_ifs <;> subst_vars <;> omega
      exact hrh ▸ hF.addOne_le_addOne_of_le d (by omega)
    · have h2 : addOne d w u + 2 ≤ addOne d w v := by
        simp only [addOne_apply, hwu.symm, hwv.symm, ↓reduceIte]; omega
      have hrh : robinHoodUpdate (addOne d w) u v = addOne (robinHoodUpdate d u v) w := by
        funext x; simp only [robinHoodUpdate_apply, addOne_apply]
        split_ifs <;> subst_vars <;> omega
      simpa only [hrh] using hF.robinHood (addOne d w) u v h2

private lemma IsSchurConcaveDeg.circle {n : ℕ} [NeZero n] {F : (Fin n → ℕ) → ℝ}
    (hF : IsSchurConcaveDeg F) :
    IsSchurConcaveDeg (fun d₁ : Fin n → ℕ ↦ F (addOne d₁ (argminFin d₁))) where
  mono {d d'} hdd' :=
    (hF.mono fun x ↦ by simp only [addOne_apply]; have := hdd' x; split_ifs <;> omega).trans
      (hF.addOne_le_addOne_of_le d' (argminFin_le d' (argminFin d)))
  perm d π := by
    let u := argminFin (d ∘ π)
    have hcomp : addOne (d ∘ π) u = addOne d (π u) ∘ π := by
      funext x; simp [Function.comp_apply, addOne_apply, π.injective.eq_iff]
    have hmin_pi : d (π u) = d (argminFin d) :=
      le_antisymm (by simpa [u] using argminFin_le (d ∘ π) (π.symm (argminFin d)))
        (argminFin_le d (π u))
    rw [hcomp, hF.perm, hF.addOne_eq_addOne_of_eq d hmin_pi]
  robinHood d u v huv :=
    (hF.addOne_le_addOne_robinHoodUpdate d huv (argminFin d)).trans
      (hF.addOne_le_addOne_of_le _ (argminFin_le _ _))

private lemma IsSchurConcaveDeg.step {n k : ℕ} [NeZero k] {FC : (Fin n → ℕ) → ℝ}
    (hC : IsSchurConcaveDeg FC) :
    IsSchurConcaveDeg (fun d : Fin n → ℕ ↦
      ((n : ℝ) ^ k)⁻¹ * ∑ sq : Fin k → Fin n,
        FC (addOne d (sq (argminFin fun i : Fin k ↦ d (sq i))))) where
  mono {d d'} hdd' := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sq _ ↦ ?_) (by positivity)
    let i₁ := argminFin fun i : Fin k ↦ d (sq i)
    exact (hC.mono fun x ↦ by simp only [addOne_apply]; have := hdd' x; split_ifs <;> omega).trans
      (hC.addOne_le_addOne_of_le d' (argminFin_le (fun i : Fin k ↦ d' (sq i)) i₁))
  perm d π := by
    congr 1
    let Φ : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.piCongrRight fun _ ↦ π.symm
    rw [← Equiv.sum_comp Φ]
    refine Finset.sum_congr rfl fun sq _ ↦ ?_
    have hfun : (fun i : Fin k ↦ (d ∘ π) (Φ sq i)) = fun i : Fin k ↦ d (sq i) := by
      funext i; simp [Φ]
    rw [hfun]
    let i₀ := argminFin fun i : Fin k ↦ d (sq i)
    have hcomp : addOne (d ∘ π) (Φ sq i₀) = addOne d (sq i₀) ∘ π := by
      funext x; simp only [Φ, Equiv.piCongrRight_apply, Function.comp_apply, addOne_apply]
      have hiff : (x = π.symm (sq i₀)) ↔ (π x = sq i₀) :=
        ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply], fun h ↦ by rw [← h, Equiv.symm_apply_apply]⟩
      simp [hiff]
    rw [hcomp, hC.perm]
  robinHood d u v huv := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sq _ ↦ ?_) (by positivity)
    let i₁ := argminFin fun i : Fin k ↦ d (sq i)
    exact (hC.addOne_le_addOne_robinHoodUpdate d huv (sq i₁)).trans
      (hC.addOne_le_addOne_of_le _ (argminFin_le (fun i : Fin k ↦ robinHoodUpdate d u v (sq i)) i₁))

private noncomputable def greedyVal (n k ℓ : ℕ) [NeZero n] [NeZero k] :
    ℕ → (Fin n → ℕ) → ℝ
  | 0, d => if ∀ x : Fin n, ℓ ≤ d x then 1 else 0
  | m + 1, d =>
      ((n : ℝ) ^ k)⁻¹ * ∑ sq : Fin k → Fin n,
        let d₁ := addOne d (sq (argminFin fun i : Fin k ↦ d (sq i)))
        greedyVal n k ℓ m (addOne d₁ (argminFin d₁))

private lemma isSchurConcaveDeg_greedyVal (n k ℓ : ℕ) [NeZero n] [NeZero k] :
    ∀ m : ℕ, IsSchurConcaveDeg (greedyVal n k ℓ m)
  | 0 =>
    { mono := fun {d d'} hdd' ↦ by
        simp only [greedyVal]; split_ifs with h₁ h₂
        exacts [le_rfl, absurd (fun x ↦ (h₁ x).trans (hdd' x)) h₂, by norm_num, le_rfl]
      perm := fun d π ↦ by
        simp only [greedyVal, Function.comp_apply]
        have hiff : (∀ x : Fin n, ℓ ≤ d (π x)) ↔ ∀ y : Fin n, ℓ ≤ d y :=
          ⟨fun h y ↦ by simpa using h (π.symm y), fun h x ↦ h (π x)⟩
        simp [hiff]
      robinHood := fun d u v huv ↦ by
        simp only [greedyVal]; split_ifs with h₁ h₂
        · exact le_rfl
        · refine absurd (fun x ↦ ?_) h₂
          rw [robinHoodUpdate_apply]
          rcases eq_or_ne x v with rfl | hxv
          · simp only [↓reduceIte]; have := h₁ u; omega
          · rcases eq_or_ne x u with rfl | hxu
            · simp only [hxv, ↓reduceIte]; have := h₁ x; omega
            · simp only [hxv, hxu, ↓reduceIte]; exact h₁ x
        · norm_num
        · exact le_rfl }
  | m + 1 => (isSchurConcaveDeg_greedyVal n k ℓ m).circle.step

private noncomputable def expectedGreedyVal {n k : ℕ} [NeZero n] [NeZero k]
    (S : SemiRandomStrategy n k) (ℓ r m : ℕ) : ℝ :=
  ∑ hist : Fin r → Fin n × Fin n,
    (S.historyPMF r hist).toReal * greedyVal n k ℓ m (semiRandomGraphOfHist hist).degree

private lemma expectedGreedyVal_succ_step_eq {n k : ℕ} [NeZero n] [NeZero k]
    (S : SemiRandomStrategy n k) (ℓ r m : ℕ) :
    expectedGreedyVal S ℓ (r + 1) m =
      ∑ hist : Fin r → Fin n × Fin n, (S.historyPMF r hist).toReal *
        (((n : ℝ) ^ k)⁻¹ * ∑ sq : Fin k → Fin n,
          ∑ iv : Fin k × Fin n, (S.choose r hist sq iv).toReal *
            greedyVal n k ℓ m
              (addOne (addOne (semiRandomGraphOfHist hist).degree (sq iv.1)) iv.2)) := by
  rw [expectedGreedyVal, S.historyPMF_succ r, sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun hist _ ↦ ?_
  congr 1; rw [sum_pmf_bind_toReal_mul]
  have hunif : ∀ sq : Fin k → Fin n, (uniformSquaresPMF n k sq).toReal = ((n : ℝ) ^ k)⁻¹ :=
    fun _ ↦ by
      rw [uniformSquaresPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]
  simp_rw [hunif, ← Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun sq _ ↦ ?_
  rw [sum_pmf_map_toReal_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [degree_semiRandomGraphOfHist_snoc_eq_addOne]

private lemma expectedGreedyVal_succ_le {n k : ℕ} [NeZero n] [NeZero k]
    (S : SemiRandomStrategy n k) (ℓ r m : ℕ) :
    expectedGreedyVal S ℓ (r + 1) m ≤ expectedGreedyVal S ℓ r (m + 1) := by
  have hVm := isSchurConcaveDeg_greedyVal n k ℓ m
  rw [expectedGreedyVal_succ_step_eq, expectedGreedyVal]
  refine Finset.sum_le_sum fun hist _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [greedyVal]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sq _ ↦ ?_) (by positivity)
  let d := (semiRandomGraphOfHist hist).degree
  let d₁₀ := addOne d (sq (argminFin fun i : Fin k ↦ d (sq i)))
  let target := greedyVal n k ℓ m (addOne d₁₀ (argminFin d₁₀))
  have hpt : ∀ iv : Fin k × Fin n,
      greedyVal n k ℓ m (addOne (addOne d (sq iv.1)) iv.2) ≤ target := fun iv ↦
    (hVm.addOne_le_addOne_of_le (addOne d (sq iv.1)) (argminFin_le _ iv.2)).trans
      (hVm.circle.addOne_le_addOne_of_le d (argminFin_le (fun i : Fin k ↦ d (sq i)) iv.1))
  calc
    ∑ iv : Fin k × Fin n, (S.choose r hist sq iv).toReal *
        greedyVal n k ℓ m (addOne (addOne d (sq iv.1)) iv.2)
      ≤ ∑ iv : Fin k × Fin n, (S.choose r hist sq iv).toReal * target :=
        Finset.sum_le_sum fun iv _ ↦ mul_le_mul_of_nonneg_left (hpt iv) ENNReal.toReal_nonneg
    _ = target := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

private lemma expectedGreedyVal_succ_eq_of_isMinDegGreedy {n k : ℕ} [NeZero n] [NeZero k]
    {S₀ : SemiRandomStrategy n k} (hS₀ : S₀.IsMinDegGreedy) (ℓ r m : ℕ) :
    expectedGreedyVal S₀ ℓ (r + 1) m = expectedGreedyVal S₀ ℓ r (m + 1) := by
  have hVm := isSchurConcaveDeg_greedyVal n k ℓ m
  rw [expectedGreedyVal_succ_step_eq, expectedGreedyVal]
  refine Finset.sum_congr rfl fun hist _ ↦ ?_
  congr 1; rw [greedyVal]; congr 1
  refine Finset.sum_congr rfl fun sq _ ↦ ?_
  let d := (semiRandomGraphOfHist hist).degree
  let i₀ := argminFin fun i : Fin k ↦ d (sq i)
  let d₁₀ := addOne d (sq i₀)
  let target := greedyVal n k ℓ m (addOne d₁₀ (argminFin d₁₀))
  have hterm : ∀ iv : Fin k × Fin n,
      (S₀.choose r hist sq iv).toReal *
          greedyVal n k ℓ m (addOne (addOne d (sq iv.1)) iv.2) =
        (S₀.choose r hist sq iv).toReal * target := fun iv ↦ by
    by_cases hmem : iv ∈ (S₀.choose r hist sq).support
    · obtain ⟨hsq_min, hcirc_min⟩ :=
        (SemiRandomStrategy.isMinDegGreedy_def S₀).mp hS₀ r hist sq iv hmem
      have hcirc_le : addOne d (sq iv.1) iv.2 ≤
          addOne d (sq iv.1) (argminFin (addOne d (sq iv.1))) := by
        simpa only [d, addOne_apply] using hcirc_min (argminFin (addOne d (sq iv.1)))
      have hcirc_eq := le_antisymm hcirc_le (argminFin_le _ iv.2)
      have hsq_eq : d (sq iv.1) = d (sq i₀) :=
        le_antisymm (hsq_min i₀) (argminFin_le (fun i : Fin k ↦ d (sq i)) iv.1)
      rw [hVm.addOne_eq_addOne_of_eq (addOne d (sq iv.1)) hcirc_eq,
        hVm.circle.addOne_eq_addOne_of_eq d hsq_eq]
    · have hzero : S₀.choose r hist sq iv = 0 := by rwa [PMF.mem_support_iff, not_not] at hmem
      simp [hzero]
  change ∑ iv, (S₀.choose r hist sq iv).toReal *
      greedyVal n k ℓ m (addOne (addOne d (sq iv.1)) iv.2) = target
  rw [Finset.sum_congr rfl fun iv _ ↦ hterm iv, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

private lemma expectedGreedyVal_zero_right {n k : ℕ} [NeZero n] [NeZero k]
    (S : SemiRandomStrategy n k) (ℓ t : ℕ) :
    expectedGreedyVal S ℓ t 0 = S.probGraph (minDegreeProp ℓ) t := by
  classical
  rw [expectedGreedyVal, S.probGraph_eq_sum (minDegreeProp ℓ) t, Finset.sum_filter]
  refine Finset.sum_congr rfl fun hist _ ↦ ?_
  have hiff : (∀ x : Fin n, ℓ ≤ (semiRandomGraphOfHist hist).degree x) ↔
      minDegreeProp ℓ (semiRandomGraphOfHist hist) := by simp [minDegreeProp_def]
  simp only [greedyVal, hiff]; split_ifs <;> ring

private lemma expectedGreedyVal_zero_left {n k : ℕ} [NeZero n] [NeZero k]
    (S : SemiRandomStrategy n k) (ℓ t : ℕ) :
    expectedGreedyVal S ℓ 0 t =
      greedyVal n k ℓ t (semiRandomGraphOfHist (Fin.elim0 : Fin 0 → Fin n × Fin n)).degree := by
  rw [expectedGreedyVal, Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin n × Fin n),
    S.historyPMF_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

private lemma probGraph_le_greedyVal_zero {n k : ℕ} [NeZero n] [NeZero k]
    (S : SemiRandomStrategy n k) (ℓ t : ℕ) :
    S.probGraph (minDegreeProp ℓ) t ≤
      greedyVal n k ℓ t (semiRandomGraphOfHist (Fin.elim0 : Fin 0 → Fin n × Fin n)).degree := by
  have hchain : ∀ r m : ℕ, expectedGreedyVal S ℓ r m ≤ expectedGreedyVal S ℓ 0 (r + m) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro m
      exact (expectedGreedyVal_succ_le S ℓ r m).trans
        (by simpa only [Nat.succ_add, Nat.add_succ] using ih (m + 1))
  rw [← expectedGreedyVal_zero_right, ← expectedGreedyVal_zero_left S ℓ t]
  simpa using hchain t 0

private lemma probGraph_eq_greedyVal_zero_of_isMinDegGreedy {n k : ℕ} [NeZero n] [NeZero k]
    {S₀ : SemiRandomStrategy n k} (hS₀ : S₀.IsMinDegGreedy) (ℓ t : ℕ) :
    S₀.probGraph (minDegreeProp ℓ) t =
      greedyVal n k ℓ t (semiRandomGraphOfHist (Fin.elim0 : Fin 0 → Fin n × Fin n)).degree := by
  have hchain : ∀ r m : ℕ, expectedGreedyVal S₀ ℓ r m = expectedGreedyVal S₀ ℓ 0 (r + m) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro m
      exact (expectedGreedyVal_succ_eq_of_isMinDegGreedy hS₀ ℓ r m).trans
        (by simpa only [Nat.succ_add, Nat.add_succ] using ih (m + 1))
  rw [← expectedGreedyVal_zero_right, ← expectedGreedyVal_zero_left S₀ ℓ t]
  simpa using hchain t 0

/-- Every (possibly randomized) tie-breaking minimum-degree greedy strategy `S₀` stochastically
dominates every adaptive strategy `S` with respect to achieving minimum degree at least `ℓ`. -/
theorem SemiRandomStrategy.IsMinDegGreedy.dominates {n k : ℕ} [NeZero n] [NeZero k]
    {S₀ : SemiRandomStrategy n k} (hS₀ : S₀.IsMinDegGreedy) (ℓ : ℕ)
    (S : SemiRandomStrategy n k) :
    S₀.Dominates (minDegreeProp ℓ) S := by
  rw [SemiRandomStrategy.dominates_iff_probGraph_le (isMonotoneGraphProp_minDegreeProp ℓ)]
  intro t; rw [probGraph_eq_greedyVal_zero_of_isMinDegGreedy hS₀ ℓ t]
  exact probGraph_le_greedyVal_zero S ℓ t

/-- The canonical minimum-degree greedy strategy `greedyMinDegStrategy n k` ($\mathcal{S}_0$)
stochastically dominates every adaptive strategy `S` with respect to `minDegreeProp ℓ`. -/
theorem greedyMinDegStrategy_dominates {n k : ℕ} [NeZero n] [NeZero k] (ℓ : ℕ)
    (S : SemiRandomStrategy n k) :
    (greedyMinDegStrategy n k).Dominates (minDegreeProp ℓ) S :=
  (isMinDegGreedy_greedyMinDegStrategy n k).dominates ℓ S

/-- Every minimum-degree greedy strategy `S₀` attains the optimal finite-horizon threshold
`hatTau (minDegreeProp ℓ) q n k`. -/
theorem SemiRandomStrategy.IsMinDegGreedy.hatTau_minDegreeProp_eq {n k : ℕ} [NeZero n] [NeZero k]
    {S₀ : SemiRandomStrategy n k} (hS₀ : S₀.IsMinDegGreedy) (ℓ : ℕ) (q : ℝ) :
    hatTau (minDegreeProp ℓ) q n k = strategyHatTau (minDegreeProp ℓ) S₀ q := by
  refine le_antisymm (hatTau_le_strategyHatTau S₀) ?_
  rw [hatTau_def]
  exact le_iInf fun S ↦
    (hS₀.dominates ℓ S).strategyHatTau_le (isMonotoneGraphProp_minDegreeProp ℓ) q

/-- The finite-horizon threshold `hatTau (minDegreeProp ℓ) q n k` equals the threshold of the
canonical minimum-degree greedy strategy `greedyMinDegStrategy n k`. -/
theorem hatTau_minDegreeProp_eq_greedyMinDegStrategy (ℓ : ℕ) (q : ℝ) (n k : ℕ)
    [NeZero n] [NeZero k] :
    hatTau (minDegreeProp ℓ) q n k =
      strategyHatTau (minDegreeProp ℓ) (greedyMinDegStrategy n k) q :=
  (isMinDegGreedy_greedyMinDegStrategy n k).hatTau_minDegreeProp_eq ℓ q

end OptimalityProof

/-! ### Section 5: Non-Vacuity Benchmark on `n = 2, k = 1, ℓ = 1, t = 1` -/

section Benchmark

/-- On `n = 2, k = 1, ℓ = 1` after `t = 1` round, `greedyMinDegStrategy 2 1` achieves minimum
degree `1` with probability `1` (placing the circle opposite the offered square), whereas the
deterministic loop strategy placing the circle on `sq 0` achieves minimum degree `1` with
probability `0`. -/
theorem greedyMinDegStrategy_fin_two_benchmark :
    (greedyMinDegStrategy 2 1).probGraph (minDegreeProp 1) 1 = 1 ∧
      (SemiRandomStrategy.ofDet (fun _ _ (sq : Fin 1 → Fin 2) ↦
        ((0 : Fin 1), sq 0))).probGraph (minDegreeProp 1) 1 = 0 := by
  have hdeg0 : ∀ w : Fin 2,
      (semiRandomGraphOfHist (Fin.elim0 : Fin 0 → Fin 2 × Fin 2)).degree w = 0 := fun w ↦ by
    rw [degree_semiRandomGraphOfHist]; simp
  refine ⟨?_, ?_⟩
  · rw [(greedyMinDegStrategy 2 1).probGraph_succ (minDegreeProp 1) 0,
      Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin 2 × Fin 2),
      SemiRandomStrategy.historyPMF_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hsq : ∀ sq : Fin 1 → Fin 2,
        ((greedyMinDegStrategy 2 1).choose 0 Fin.elim0 sq).toMeasure.real
          {iv | minDegreeProp 1 (semiRandomGraphOfHist
            (Fin.snoc (α := fun _ ↦ Fin 2 × Fin 2) Fin.elim0 (sq iv.1, iv.2)))} = 1 := fun sq ↦ by
      rw [greedyMinDegStrategy_choose, Measure.real_def,
        PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
      let iv := greedyMinDegChoice 0 (Fin.elim0 : Fin 0 → Fin 2 × Fin 2) sq
      let other : Fin 2 := if sq iv.1 = 0 then 1 else 0
      have hother_ne : other ≠ sq iv.1 := by
        dsimp only [other]; rcases sq iv.1 with ⟨_ | _ | m, hm⟩
        exacts [by simp, by simp, by omega]
      have hiv_ne : iv.2 ≠ sq iv.1 :=
        (greedyMinDegChoice_snd_degree_eq_of_ne (q := 0) (fun _ ↦ Nat.zero_le _)
          ⟨other, hother_ne, hdeg0 other⟩).2
      have hsat : minDegreeProp 1 (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin 2 × Fin 2) Fin.elim0 (sq iv.1, iv.2))) := by
        rw [minDegreeProp_def]; intro v _
        rw [degree_semiRandomGraphOfHist_snoc, hdeg0 v]
        have hv2 := v.2; have h1 := (sq iv.1).2; have h2 := iv.2.2
        have hne_val : iv.2.1 ≠ (sq iv.1).1 := fun h ↦ hiv_ne (Fin.ext h)
        rcases Classical.em ((sq iv.1).1 = v.1) with heq | hne1
        · have hv_eq : sq iv.1 = v := Fin.ext heq; simp [hv_eq]
        · have hv_eq : iv.2 = v := Fin.ext (by omega); simp [hv_eq]
      simp [iv, hsat]
    simp_rw [hsq]; simp
  · let loopS := SemiRandomStrategy.ofDet (fun _ _ (sq : Fin 1 → Fin 2) ↦ ((0 : Fin 1), sq 0))
    rw [loopS.probGraph_succ (minDegreeProp 1) 0,
      Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin 2 × Fin 2),
      SemiRandomStrategy.historyPMF_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hsq : ∀ sq : Fin 1 → Fin 2,
        (loopS.choose 0 Fin.elim0 sq).toMeasure.real
          {iv | minDegreeProp 1 (semiRandomGraphOfHist
            (Fin.snoc (α := fun _ ↦ Fin 2 × Fin 2) Fin.elim0 (sq iv.1, iv.2)))} = 0 := fun sq ↦ by
      rw [SemiRandomStrategy.ofDet_choose, Measure.real_def,
        PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
      have hnot : ¬ minDegreeProp 1 (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin 2 × Fin 2) Fin.elim0 (sq 0, sq 0))) := by
        rw [minDegreeProp_def]; intro hall
        let other : Fin 2 := if sq 0 = 0 then 1 else 0
        have hne : sq 0 ≠ other := by
          dsimp only [other]; rcases sq 0 with ⟨_ | _ | m, hm⟩
          exacts [by simp, by simp, by omega]
        have hdeg := hall other (by simp)
        rw [degree_semiRandomGraphOfHist_snoc, hdeg0 other] at hdeg; simp [hne] at hdeg
      simp [hnot]
    simp_rw [hsq]; simp

end Benchmark


end Papers.arxiv_2302_13330
