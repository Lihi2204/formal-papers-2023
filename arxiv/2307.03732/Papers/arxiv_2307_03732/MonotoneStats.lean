module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.GrandCoupling
public import Papers.arxiv_2307_03732.KaramataAppendix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Monotone Graph Observables and Universal Logarithmic Diameter Upper Bound

Formalizes Definition 1 (increasing and decreasing graph statistics, vertex-count monotonicity,
and stochastic domination transfer to $G_t(f)$), Proposition 3.2 (monotonicity and trajectory-wide
coupling inequalities for maximum degree and diameter), and Proposition 3.3 (universal
$O(\log t)$ upper bound on the diameter of $G_t(f)$ via root-depth exponential moment recursion
and Markov's inequality on $\mathcal{T}_t$) from `arXiv:2307.03732v1` under standard Lean axioms.

## Source correspondence

Corresponds to `applications.tex` (`arXiv:2307.03732v1`):
`\label{def:graphobs}` (`\label{eq:incrob}`), `\label{p:diammaxdegProp}`, and Proposition 3.3
(`Universal Upper bound for the Diameter`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Graph MeasureTheory ProbabilityTheory Topology

/-! ### 1. Monotone Graph Statistics, Vertex Count, and Stochastic Domination Transfer -/

/-- A graph statistic $\zeta : \mathcal{G} \to \mathbb{R}$ is increasing (Definition 1) if
whenever edge-step functions satisfy $f(s) \le h(s)$ for all $1 \le s \le t$,
$\zeta(f(\mathcal{T}_t)) \le \zeta(h(\mathcal{T}_t))$ almost surely under `paMeasure`. -/
def IsIncreasingGraphStat (ζ : Graph ℕ ℕ → ℝ) : Prop :=
  ∀ ⦃f h : ℝ → ℝ⦄, IsEdgeStepFun f → IsEdgeStepFun h → ∀ t : ℕ,
    (∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) →
      ∀ᵐ ω ∂paMeasure, ζ (collapseGraph f t ω) ≤ ζ (collapseGraph h t ω)

/-- Definitional unfolding of `IsIncreasingGraphStat`. -/
theorem isIncreasingGraphStat_def (ζ : Graph ℕ ℕ → ℝ) : IsIncreasingGraphStat ζ =
    (∀ ⦃f h : ℝ → ℝ⦄, IsEdgeStepFun f → IsEdgeStepFun h → ∀ t : ℕ,
      (∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) →
        ∀ᵐ ω ∂paMeasure, ζ (collapseGraph f t ω) ≤ ζ (collapseGraph h t ω)) := by rfl

/-- Characterization of `IsIncreasingGraphStat`. -/
@[grind =] theorem isIncreasingGraphStat_iff {ζ : Graph ℕ ℕ → ℝ} :
    IsIncreasingGraphStat ζ ↔
      ∀ ⦃f h : ℝ → ℝ⦄, IsEdgeStepFun f → IsEdgeStepFun h → ∀ t : ℕ,
        (∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) →
          ∀ᵐ ω ∂paMeasure, ζ (collapseGraph f t ω) ≤ ζ (collapseGraph h t ω) := Iff.rfl

/-- A graph statistic $\zeta : \mathcal{G} \to \mathbb{R}$ is decreasing (Definition 1) if
whenever edge-step functions satisfy $f(s) \le h(s)$ for all $1 \le s \le t$,
$\zeta(h(\mathcal{T}_t)) \le \zeta(f(\mathcal{T}_t))$ almost surely under `paMeasure`. -/
def IsDecreasingGraphStat (ζ : Graph ℕ ℕ → ℝ) : Prop :=
  ∀ ⦃f h : ℝ → ℝ⦄, IsEdgeStepFun f → IsEdgeStepFun h → ∀ t : ℕ,
    (∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) →
      ∀ᵐ ω ∂paMeasure, ζ (collapseGraph h t ω) ≤ ζ (collapseGraph f t ω)

/-- Definitional unfolding of `IsDecreasingGraphStat`. -/
theorem isDecreasingGraphStat_def (ζ : Graph ℕ ℕ → ℝ) : IsDecreasingGraphStat ζ =
    (∀ ⦃f h : ℝ → ℝ⦄, IsEdgeStepFun f → IsEdgeStepFun h → ∀ t : ℕ,
      (∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) →
        ∀ᵐ ω ∂paMeasure, ζ (collapseGraph h t ω) ≤ ζ (collapseGraph f t ω)) := by rfl

/-- Characterization of `IsDecreasingGraphStat`. -/
@[grind =] theorem isDecreasingGraphStat_iff {ζ : Graph ℕ ℕ → ℝ} :
    IsDecreasingGraphStat ζ ↔
      ∀ ⦃f h : ℝ → ℝ⦄, IsEdgeStepFun f → IsEdgeStepFun h → ∀ t : ℕ,
        (∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) →
          ∀ᵐ ω ∂paMeasure, ζ (collapseGraph h t ω) ≤ ζ (collapseGraph f t ω) := Iff.rfl

private lemma collapseRep_mem_cases (f : ℝ → ℝ) (ω : PASample) {j : ℕ} (hj : 1 ≤ j) :
    collapseRep f ω j = 1 ∨
      (2 ≤ collapseRep f ω j ∧ collapseRep f ω j ≤ j ∧
        coinU (collapseRep f ω j) ω ≤ f (collapseRep f ω j : ℝ)) := by
  revert hj; refine Nat.strong_induction_on j fun j ih hj ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2
  · obtain rfl : j = 1 := by omega
    exact Or.inl (collapseRep_of_le_one f ω le_rfl)
  · rw [collapseRep_of_two_le f ω hj2]; split_ifs with hc
    · exact Or.inr ⟨hj2, le_rfl, hc⟩
    · have hb := treeGhostLabel_bounds (s := j - 1) (by omega) ω
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hb
      rcases ih (treeGhostLabel j ω) (by omega) hb.1 with h1 | ⟨h2, hle, hc'⟩
      exacts [Or.inl h1, Or.inr ⟨h2, by omega, hc'⟩]

private lemma vertexSet_collapseGraph_eq (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    V(collapseGraph f t ω) = {1} ∪ {s : ℕ | 2 ≤ s ∧ s ≤ t ∧ coinU s ω ≤ f (s : ℝ)} := by
  have hV : V(collapseGraph f t ω) = collapseRep f ω '' (Finset.Icc 1 (max 1 t) : Set ℕ) := by
    rw [collapseGraph_def]; simp [vertexSet_doublyLabeledTree]
  rw [hV]; ext y
  simp only [mem_image, Finset.mem_coe, Finset.mem_Icc, mem_union, mem_singleton_iff, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, ⟨hj1, hjt⟩, rfl⟩
    rcases collapseRep_mem_cases f ω hj1 with h1 | ⟨h2, hjle, hcoin⟩
    · exact Or.inl h1
    · rcases t.eq_zero_or_pos with rfl | ht; · omega
      rw [max_eq_right ht] at hjt; exact Or.inr ⟨h2, hjle.trans hjt, hcoin⟩
  · rintro (rfl | ⟨hy2, hyt, hcoin⟩)
    · exact ⟨1, ⟨le_rfl, le_max_left 1 t⟩, collapseRep_of_le_one f ω le_rfl⟩
    · refine ⟨y, ⟨by omega, hyt.trans (le_max_right 1 t)⟩, ?_⟩
      rw [collapseRep_of_two_le f ω hy2, ite_eq_left_iff.mpr fun h ↦ absurd hcoin h]

private lemma finite_vertexSet_collapseGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    V(collapseGraph f t ω).Finite := by
  rw [vertexSet_collapseGraph_eq]
  exact (finite_singleton 1).union ((Set.finite_Icc 1 t).subset fun _ ⟨h2, ht, _⟩ ↦ ⟨by omega, ht⟩)

/-- The vertex-count observable $G \mapsto |V(G)|$ is an increasing graph statistic. -/
theorem isIncreasingGraphStat_vertexCount :
    IsIncreasingGraphStat (fun G ↦ (V(G).ncard : ℝ)) := fun f h _ _ t hfh ↦
  Filter.Eventually.of_forall fun ω ↦ Nat.cast_le.mpr <| by
    refine Set.ncard_le_ncard ?_ (finite_vertexSet_collapseGraph h t ω)
    rw [vertexSet_collapseGraph_eq, vertexSet_collapseGraph_eq]
    rintro x (rfl | ⟨hx2, hxt, hcoin⟩)
    exacts [Or.inl rfl, Or.inr ⟨hx2, hxt, hcoin.trans (hfh x (by omega) hxt)⟩]

private lemma paMeasure_paGraph_event_eq_collapseGraph (f : ℝ → ℝ) (t : ℕ) (S : Set (Graph ℕ ℕ)) :
    paMeasure (paGraph f t ⁻¹' S) = paMeasure (collapseGraph f t ⁻¹' S) := by
  have hmS : MeasurableSet S := .of_discrete
  rw [← Measure.map_apply (measurable_paGraph f t) hmS, ← paGraphLaw_def,
    ← collapseGraphLaw_eq_paGraphLaw f t, collapseGraphLaw_def,
    Measure.map_apply (measurable_collapseGraph f t) hmS]

private lemma paMeasure_real_paGraph_le_of_ae {f h : ℝ → ℝ} {t : ℕ} {ζ : Graph ℕ ℕ → ℝ}
    (hae : ∀ᵐ ω ∂paMeasure, ζ (collapseGraph f t ω) ≤ ζ (collapseGraph h t ω)) (x : ℝ) :
    paMeasure.real {ω | x ≤ ζ (paGraph f t ω)} ≤ paMeasure.real {ω | x ≤ ζ (paGraph h t ω)} ∧
      paMeasure.real {ω | ζ (paGraph h t ω) ≤ x} ≤ paMeasure.real {ω | ζ (paGraph f t ω) ≤ x} := by
  refine ⟨?_, ?_⟩
  · simp only [measureReal_def]
    rw [show {ω | x ≤ ζ (paGraph f t ω)} = paGraph f t ⁻¹' {G | x ≤ ζ G} from rfl,
      show {ω | x ≤ ζ (paGraph h t ω)} = paGraph h t ⁻¹' {G | x ≤ ζ G} from rfl,
      paMeasure_paGraph_event_eq_collapseGraph f t _,
      paMeasure_paGraph_event_eq_collapseGraph h t _]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (hae.mono fun _ hω hx ↦ hx.trans hω))
  · simp only [measureReal_def]
    rw [show {ω | ζ (paGraph h t ω) ≤ x} = paGraph h t ⁻¹' {G | ζ G ≤ x} from rfl,
      show {ω | ζ (paGraph f t ω) ≤ x} = paGraph f t ⁻¹' {G | ζ G ≤ x} from rfl,
      paMeasure_paGraph_event_eq_collapseGraph h t _,
      paMeasure_paGraph_event_eq_collapseGraph f t _]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (hae.mono fun _ hω hx ↦ hω.trans hx))

/-- Upper-tail stochastic domination transfer to `paGraph` for an increasing graph statistic. -/
theorem IsIncreasingGraphStat.paMeasure_real_ge_le {ζ : Graph ℕ ℕ → ℝ}
    (hζ : IsIncreasingGraphStat ζ) {f h : ℝ → ℝ} (hf : IsEdgeStepFun f) (hh : IsEdgeStepFun h)
    {t : ℕ} (hfh : ∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) (x : ℝ) :
    paMeasure.real {ω | x ≤ ζ (paGraph f t ω)} ≤ paMeasure.real {ω | x ≤ ζ (paGraph h t ω)} :=
  (paMeasure_real_paGraph_le_of_ae (hζ hf hh t hfh) x).1
/-- Lower-tail stochastic domination transfer to `paGraph` for an increasing graph statistic. -/
theorem IsIncreasingGraphStat.paMeasure_real_le_le {ζ : Graph ℕ ℕ → ℝ}
    (hζ : IsIncreasingGraphStat ζ) {f h : ℝ → ℝ} (hf : IsEdgeStepFun f) (hh : IsEdgeStepFun h)
    {t : ℕ} (hfh : ∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) (x : ℝ) :
    paMeasure.real {ω | ζ (paGraph h t ω) ≤ x} ≤ paMeasure.real {ω | ζ (paGraph f t ω) ≤ x} :=
  (paMeasure_real_paGraph_le_of_ae (hζ hf hh t hfh) x).2
/-- Upper-tail stochastic domination transfer to `paGraph` for a decreasing graph statistic. -/
theorem IsDecreasingGraphStat.paMeasure_real_ge_le {ζ : Graph ℕ ℕ → ℝ}
    (hζ : IsDecreasingGraphStat ζ) {f h : ℝ → ℝ} (hf : IsEdgeStepFun f) (hh : IsEdgeStepFun h)
    {t : ℕ} (hfh : ∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) (x : ℝ) :
    paMeasure.real {ω | x ≤ ζ (paGraph h t ω)} ≤ paMeasure.real {ω | x ≤ ζ (paGraph f t ω)} :=
  (paMeasure_real_paGraph_le_of_ae (hζ hf hh t hfh) x).1
/-- Lower-tail stochastic domination transfer to `paGraph` for a decreasing graph statistic. -/
theorem IsDecreasingGraphStat.paMeasure_real_le_le {ζ : Graph ℕ ℕ → ℝ}
    (hζ : IsDecreasingGraphStat ζ) {f h : ℝ → ℝ} (hf : IsEdgeStepFun f) (hh : IsEdgeStepFun h)
    {t : ℕ} (hfh : ∀ s : ℕ, 1 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) (x : ℝ) :
    paMeasure.real {ω | ζ (paGraph f t ω) ≤ x} ≤ paMeasure.real {ω | ζ (paGraph h t ω) ≤ x} :=
  (paMeasure_real_paGraph_le_of_ae (hζ hf hh t hfh) x).2

/-! ### 2. Monotonicity of Maximum Degree and Diameter (Proposition 3.2) -/

/-- Pointwise maximum-degree monotonicity on the grand coupling (Proposition 3.2(a)):
if $f(s) \le h(s)$ for all $2 \le s \le t$, then
$D_{\max}(h(\mathcal{T}_t)) \le D_{\max}(f(\mathcal{T}_t))$. -/
theorem multigraphMaxDegree_collapseGraph_le {f h : ℝ → ℝ} {t : ℕ} (ω : PASample)
    (hfh : ∀ s : ℕ, 2 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) :
    multigraphMaxDegree (collapseGraph h t ω) ≤ multigraphMaxDegree (collapseGraph f t ω) := by
  have hE : E(collapseGraph h t ω).Finite := by
    rw [collapseGraph_def]; simp [edgeSet_doublyLabeledTree]
  have hne : V(collapseGraph h t ω).Nonempty :=
    ⟨1, by rw [vertexSet_collapseGraph_eq]; exact Or.inl rfl⟩
  rw [collapseGraph_eq_map_collapseRep ω hfh]
  exact multigraphMaxDegree_le_map (collapseRep f ω) (finite_vertexSet_collapseGraph h t ω) hE hne
/-- Pointwise diameter monotonicity on the grand coupling (Proposition 3.2(b)):
if $f(s) \le h(s)$ for all $2 \le s \le t$, then
$\mathrm{diam}(f(\mathcal{T}_t)) \le \mathrm{diam}(h(\mathcal{T}_t))$. -/
theorem multigraphDiam_collapseGraph_le {f h : ℝ → ℝ} {t : ℕ} (ω : PASample)
    (hfh : ∀ s : ℕ, 2 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) :
    multigraphDiam (collapseGraph f t ω) ≤ multigraphDiam (collapseGraph h t ω) := by
  have hConn : (collapseGraph h t ω).Connected := by
    rw [collapseGraph_def]; exact connected_map (connected_doublyLabeledTree t ω) (collapseRep h ω)
  rw [collapseGraph_eq_map_collapseRep ω hfh]
  exact multigraphDiam_map_le (collapseRep f ω) hConn (finite_vertexSet_collapseGraph h t ω)
/-- Maximum multigraph degree $D_{\max}(G)$ is a decreasing graph statistic. -/
theorem isDecreasingGraphStat_multigraphMaxDegree :
    IsDecreasingGraphStat (fun G ↦ (multigraphMaxDegree G : ℝ)) := fun _ _ _ _ _ hfh ↦
  Filter.Eventually.of_forall fun ω ↦
    Nat.cast_le.mpr (multigraphMaxDegree_collapseGraph_le ω fun s hs2 hst ↦ hfh s (by omega) hst)
/-- Multigraph diameter $\mathrm{diam}(G)$ is an increasing graph statistic. -/
theorem isIncreasingGraphStat_multigraphDiam :
    IsIncreasingGraphStat (fun G ↦ (multigraphDiam G : ℝ)) := fun _ _ _ _ _ hfh ↦
  Filter.Eventually.of_forall fun ω ↦
    Nat.cast_le.mpr (multigraphDiam_collapseGraph_le ω fun s hs2 hst ↦ hfh s (by omega) hst)
/-- Trajectory-wide maximum-degree coupling event has `paMeasure` equal to `1`
(Proposition 3.2(a)). -/
theorem paMeasure_forall_multigraphMaxDegree_collapseGraph_le {f h : ℝ → ℝ}
    (hfh : ∀ s : ℝ, 1 < s → f s ≤ h s) :
    paMeasure {ω : PASample | ∀ t : ℕ,
      multigraphMaxDegree (collapseGraph h t ω) ≤
        multigraphMaxDegree (collapseGraph f t ω)} = 1 := by
  rw [eq_univ_of_forall (s := {ω : PASample | ∀ t : ℕ,
      multigraphMaxDegree (collapseGraph h t ω) ≤ multigraphMaxDegree (collapseGraph f t ω)})
    fun ω t ↦ multigraphMaxDegree_collapseGraph_le ω fun s hs2 _ ↦
      hfh (s : ℝ) (by exact_mod_cast (by omega : 1 < s)), measure_univ]
/-- Real-valued probability version of `paMeasure_forall_multigraphMaxDegree_collapseGraph_le`. -/
theorem paMeasure_real_forall_multigraphMaxDegree_collapseGraph_le {f h : ℝ → ℝ}
    (hfh : ∀ s : ℝ, 1 < s → f s ≤ h s) :
    paMeasure.real {ω : PASample | ∀ t : ℕ,
      multigraphMaxDegree (collapseGraph h t ω) ≤
        multigraphMaxDegree (collapseGraph f t ω)} = 1 := by
  rw [measureReal_def, paMeasure_forall_multigraphMaxDegree_collapseGraph_le hfh,
    ENNReal.toReal_one]
/-- Trajectory-wide diameter coupling event has `paMeasure` equal to `1`
(Proposition 3.2(b)). -/
theorem paMeasure_forall_multigraphDiam_collapseGraph_le {f h : ℝ → ℝ}
    (hfh : ∀ s : ℝ, 1 < s → f s ≤ h s) :
    paMeasure {ω : PASample | ∀ t : ℕ,
      multigraphDiam (collapseGraph f t ω) ≤ multigraphDiam (collapseGraph h t ω)} = 1 := by
  rw [eq_univ_of_forall (s := {ω : PASample | ∀ t : ℕ,
      multigraphDiam (collapseGraph f t ω) ≤ multigraphDiam (collapseGraph h t ω)})
    fun ω t ↦ multigraphDiam_collapseGraph_le ω fun s hs2 _ ↦
      hfh (s : ℝ) (by exact_mod_cast (by omega : 1 < s)), measure_univ]
/-- Real-valued probability version of `paMeasure_forall_multigraphDiam_collapseGraph_le`. -/
theorem paMeasure_real_forall_multigraphDiam_collapseGraph_le {f h : ℝ → ℝ}
    (hfh : ∀ s : ℝ, 1 < s → f s ≤ h s) :
    paMeasure.real {ω : PASample | ∀ t : ℕ,
      multigraphDiam (collapseGraph f t ω) ≤ multigraphDiam (collapseGraph h t ω)} = 1 := by
  rw [measureReal_def, paMeasure_forall_multigraphDiam_collapseGraph_le hfh, ENNReal.toReal_one]

/-! ### 3. Universal Logarithmic Diameter Upper Bound (Proposition 3.3) -/

/-- Root depth of vertex `j` in the doubly-labeled tree $\mathcal{T}_t(\omega)$ (`0` at the
root `1`, and `treeDepth (treeAttachParent j ω) ω + 1` for `j ≥ 2`). -/
noncomputable def treeDepth : ℕ → PASample → ℕ
  | 0, _ | 1, _ => 0
  | s + 2, ω =>
      have : treeAttachParent (s + 2) ω < s + 2 :=
        Nat.lt_succ_of_le (treeAttachParent_bounds (Nat.succ_pos s) ω).2
      treeDepth (treeAttachParent (s + 2) ω) ω + 1

@[simp] theorem treeDepth_zero (ω : PASample) : treeDepth 0 ω = 0 := by rw [treeDepth]
@[simp] theorem treeDepth_one (ω : PASample) : treeDepth 1 ω = 0 := by rw [treeDepth]

/-- One-step recursion for `treeDepth (s + 1) ω` when `1 ≤ s`. -/
theorem treeDepth_succ {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    treeDepth (s + 1) ω = treeDepth (treeAttachParent (s + 1) ω) ω + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; rw [treeDepth]

/-- `treeDepth j ω` is at most `j`. -/
theorem treeDepth_le (j : ℕ) (ω : PASample) : treeDepth j ω ≤ j := by
  refine Nat.strong_induction_on j fun j ih ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j ≤ 1) with rfl | rfl <;>
      simp [treeDepth_zero, treeDepth_one]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj2; have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
    have hb := treeAttachParent_bounds hs1 ω
    rw [show s + 2 = (s + 1) + 1 by omega, treeDepth_succ hs1]
    exact Nat.succ_le_succ ((ih _ (by omega)).trans hb.2)

/-- `treeDepth j ω` depends only on the prefix `(ω 0, ..., ω j)`. -/
theorem treeDepth_eq_of_prefix_eq {j : ℕ} {ω₁ ω₂ : PASample} (h : ∀ i ≤ j, ω₁ i = ω₂ i) :
    treeDepth j ω₁ = treeDepth j ω₂ := by
  revert h; refine Nat.strong_induction_on j fun j ih h ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j ≤ 1) with rfl | rfl <;>
      simp [treeDepth_zero, treeDepth_one]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj2; have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
    have hp := treeAttachParent_eq_of_prefix_eq (t := s + 2) h
    have hb := (treeAttachParent_bounds hs1 ω₁).2
    rw [show s + 2 = (s + 1) + 1 by omega, treeDepth_succ hs1, treeDepth_succ hs1, ← hp]
    exact congrArg Nat.succ (ih _ (by omega) fun i hi ↦ h i (by omega))

private lemma exists_walk_doublyLabeledTree_length_le_treeDepth {t : ℕ} (ht : 1 ≤ t) (ω : PASample)
    {v : ℕ} (hv : v ∈ V(doublyLabeledTree t ω)) :
    ∃ p : (doublyLabeledTree t ω).Walk 1 v, p.length ≤ treeDepth v ω := by
  have hmain : ∀ t' : ℕ, 1 ≤ t' → ∀ w ∈ V(doublyLabeledTree t' ω),
      ∃ p : (doublyLabeledTree t' ω).Walk 1 w, p.length ≤ treeDepth w ω := fun t' ht' ↦ by
    refine Nat.le_induction ?_ ?_ t' ht'
    · intro w hw; rw [vertexSet_doublyLabeledTree, max_self, Finset.coe_Icc, mem_Icc] at hw
      obtain rfl : w = 1 := by omega
      exact ⟨.nil, by simp⟩
    · intro s hs ih w hw
      rw [vertexSet_doublyLabeledTree, max_eq_right (by omega : 1 ≤ s + 1),
        Finset.coe_Icc, mem_Icc] at hw
      have he : s + 1 ∉ E(doublyLabeledTree s ω) := by
        rw [edgeSet_doublyLabeledTree, max_eq_right hs]; simp
      have hle : doublyLabeledTree s ω ≤ doublyLabeledTree (s + 1) ω := by
        rw [doublyLabeledTree_succ hs]; exact le_addLink _ _ _ _
      rcases lt_or_eq_of_le hw.2 with hlt | rfl
      · obtain ⟨p, hp⟩ := ih w (by
          rw [vertexSet_doublyLabeledTree, max_eq_right hs]
          exact Finset.mem_Icc.mpr ⟨hw.1, by omega⟩)
        exact ⟨p.mapLe hle, by simpa using hp⟩
      · set u := treeAttachParent (s + 1) ω; have hu := treeAttachParent_bounds hs ω
        obtain ⟨pu, hpu⟩ := ih u (by
          rw [vertexSet_doublyLabeledTree, max_eq_right hs]; exact Finset.mem_Icc.mpr hu)
        have hlink : (doublyLabeledTree (s + 1) ω).IsLink (s + 1) u (s + 1) := by
          rw [doublyLabeledTree_succ hs]
          exact (isLink_addLink he u (s + 1)).mpr (Or.inl ⟨rfl, rfl⟩)
        refine ⟨(pu.mapLe hle).append hlink.toWalk, ?_⟩
        rw [Graph.Walk.length_append, Graph.Walk.length_mapLe, Graph.IsLink.length_toWalk,
          treeDepth_succ hs]
        exact Nat.succ_le_succ hpu
  exact hmain t ht v hv

/-- Root-depth diameter bound on the doubly-labeled tree:
`multigraphDiam (doublyLabeledTree t ω) ≤ 2 * sSup (treeDepth · ω '' V(doublyLabeledTree t ω))`. -/
theorem multigraphDiam_doublyLabeledTree_le_two_mul_sSup {t : ℕ} (ht : 1 ≤ t) (ω : PASample) :
    multigraphDiam (doublyLabeledTree t ω) ≤
      2 * sSup ((fun v ↦ treeDepth v ω) '' V(doublyLabeledTree t ω)) := by
  have hV : V(doublyLabeledTree t ω).Finite := by
    rw [vertexSet_doublyLabeledTree]; exact Finset.finite_toSet _
  have h1 : 1 ∈ V(doublyLabeledTree t ω) := by rw [vertexSet_doublyLabeledTree]; simp [ht]
  exact (connected_and_multigraphDiam_le_two_mul_sSup hV h1
    fun v hv ↦ exists_walk_doublyLabeledTree_length_le_treeDepth ht ω hv).2

private lemma one_le_degree_doublyLabeledTree {t : ℕ} (ht : 1 ≤ t) (ω : PASample)
    {v : ℕ} (hv : v ∈ Finset.Icc 1 t) : 1 ≤ (doublyLabeledTree t ω).degree v := by
  have hmain : ∀ t' : ℕ, 1 ≤ t' → ∀ w ∈ Finset.Icc 1 t',
      1 ≤ (doublyLabeledTree t' ω).degree w := fun t' ht' ↦ by
    refine Nat.le_induction ?_ ?_ t' ht'
    · intro w hw; simp only [Finset.mem_Icc] at hw; obtain rfl : w = 1 := by omega
      rw [doublyLabeledTree_one, degree_initialPAGraph_one]; decide
    · intro s hs ih w hw; simp only [Finset.mem_Icc] at hw
      have hE : E(doublyLabeledTree s ω).Finite := by
        rw [edgeSet_doublyLabeledTree]; exact Finset.finite_toSet _
      have he : s + 1 ∉ E(doublyLabeledTree s ω) := by
        rw [edgeSet_doublyLabeledTree, max_eq_right hs]; simp
      rw [doublyLabeledTree_succ hs, degree_addLink hE he (treeAttachParent (s + 1) ω) (s + 1) w]
      rcases lt_or_eq_of_le hw.2 with hlt | rfl
      · have := ih w (Finset.mem_Icc.mpr ⟨hw.1, by omega⟩); omega
      · simp
  exact hmain t ht v hv

/-- Pittel exponential root-depth weight at time `s`:
$W_s(\omega) = \sum_{v=1}^s \deg_{\mathcal{T}_s(\omega)}(v) \exp(\mathrm{depth}(v, \omega))$. -/
noncomputable def treeMGFWeight (s : ℕ) (ω : PASample) : ℝ :=
  ∑ v ∈ Finset.Icc 1 s, ((doublyLabeledTree s ω).degree v : ℝ) * Real.exp (treeDepth v ω : ℝ)

/-- Definitional unfolding of `treeMGFWeight`. -/
theorem treeMGFWeight_def (s : ℕ) (ω : PASample) :
    treeMGFWeight s ω =
      ∑ v ∈ Finset.Icc 1 s,
        ((doublyLabeledTree s ω).degree v : ℝ) * Real.exp (treeDepth v ω : ℝ) := by rfl

private lemma treeMGFWeight_nonneg (s : ℕ) (ω : PASample) : 0 ≤ treeMGFWeight s ω :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

private lemma measurable_treeDepth (j : ℕ) : Measurable (treeDepth j) := by
  refine Nat.strong_induction_on j fun j ih ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j ≤ 1) with rfl | rfl
    · simpa only [show treeDepth 0 = fun _ ↦ 0 from funext treeDepth_zero] using measurable_const
    · simpa only [show treeDepth 1 = fun _ ↦ 0 from funext treeDepth_one] using measurable_const
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj2; have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
    have hfun : treeDepth (s + 2) = fun ω ↦
        (∑ u ∈ Finset.range (s + 2),
          if treeAttachParent (s + 2) ω = u then treeDepth u ω else 0) + (1 : ℕ) := by
      funext ω; have hb := Nat.lt_succ_of_le (treeAttachParent_bounds hs1 ω).2
      rw [show s + 2 = (s + 1) + 1 by omega, treeDepth_succ hs1,
        Finset.sum_ite_eq_of_mem (Finset.range (s + 2)) (treeAttachParent (s + 2) ω)
          (fun u ↦ treeDepth u ω) (Finset.mem_range.mpr hb)]
    rw [hfun]
    have hsum_m : Measurable (fun ω ↦ ∑ u ∈ Finset.range (s + 2),
        if treeAttachParent (s + 2) ω = u then treeDepth u ω else 0) :=
      Finset.measurable_sum _ fun u hu ↦
        Measurable.ite ((measurable_treeAttachParent (s + 2)) (measurableSet_singleton u))
          (ih u (Finset.mem_range.mp hu)) measurable_const
    exact hsum_m.add_const (1 : ℕ)

private lemma measurable_treeMGFWeight (s : ℕ) : Measurable (treeMGFWeight s) := by
  rw [funext (treeMGFWeight_def s)]
  refine Finset.measurable_sum _ fun v _ ↦ Measurable.mul ?_
    (Real.measurable_exp.comp (measurable_from_top.comp (measurable_treeDepth v)))
  exact (measurable_from_top (f := fun G : Graph ℕ ℕ ↦ (G.degree v : ℝ))).comp
    (measurable_doublyLabeledTree s)

private lemma integrable_treeMGFWeight (s : ℕ) : Integrable (treeMGFWeight s) paMeasure := by
  refine Integrable.of_bound (measurable_treeMGFWeight s).aestronglyMeasurable
    ((2 * max 1 s : ℝ) * Real.exp (s : ℝ)) <| Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (treeMGFWeight_nonneg s ω), treeMGFWeight_def]
  have hsub : Finset.Icc 1 s ⊆ Finset.Ico 1 (max 1 s + 1) := fun v hv ↦ by
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hv ⊢; omega
  have hsum_deg : ∑ v ∈ Finset.Icc 1 s, ((doublyLabeledTree s ω).degree v : ℝ) ≤
      (2 * max 1 s : ℝ) := by
    calc ∑ v ∈ Finset.Icc 1 s, ((doublyLabeledTree s ω).degree v : ℝ)
        ≤ ∑ v ∈ Finset.Ico 1 (max 1 s + 1), ((doublyLabeledTree s ω).degree v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (cumDegree (doublyLabeledTree s ω) (max 1 s + 1) : ℝ) := by
          rw [cumDegree_def, Nat.cast_sum]
      _ = (2 * max 1 s : ℝ) := by exact_mod_cast cumDegree_doublyLabeledTree s ω
  calc ∑ v ∈ Finset.Icc 1 s, ((doublyLabeledTree s ω).degree v : ℝ) * Real.exp (treeDepth v ω : ℝ)
      ≤ ∑ v ∈ Finset.Icc 1 s, ((doublyLabeledTree s ω).degree v : ℝ) * Real.exp (s : ℝ) :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr <| by
            exact_mod_cast (treeDepth_le v ω).trans (Finset.mem_Icc.mp hv).2) (Nat.cast_nonneg _)
    _ = (∑ v ∈ Finset.Icc 1 s, ((doublyLabeledTree s ω).degree v : ℝ)) * Real.exp (s : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ (2 * max 1 s : ℝ) * Real.exp (s : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_deg (Real.exp_pos _).le

private lemma integrable_exp_treeDepth_parent (s : ℕ) :
    Integrable (fun ω : PASample ↦
      Real.exp (treeDepth (treeAttachParent (s + 1) ω) ω : ℝ)) paMeasure := by
  have hm : Measurable (fun ω : PASample ↦ treeDepth (treeAttachParent (s + 1) ω) ω) := by
    have h : (fun ω : PASample ↦ treeDepth (treeAttachParent (s + 1) ω) ω) = fun ω ↦
        ∑ u ∈ Finset.range (s + 2),
          if treeAttachParent (s + 1) ω = u then treeDepth u ω else 0 := by
      funext ω; rcases s.eq_zero_or_pos with rfl | hs
      · have h1 : treeAttachParent 1 ω = 1 := rfl; simp [h1]
      · have hb : treeAttachParent (s + 1) ω < s + 2 := by
          have := (treeAttachParent_bounds hs ω).2; omega
        exact (Finset.sum_ite_eq_of_mem (Finset.range (s + 2)) (treeAttachParent (s + 1) ω)
          (fun u ↦ treeDepth u ω) (Finset.mem_range.mpr hb)).symm
    rw [h]; exact Finset.measurable_sum _ fun u _ ↦ Measurable.ite
      ((measurable_treeAttachParent (s + 1)) (measurableSet_singleton u))
      (measurable_treeDepth u) measurable_const
  refine Integrable.of_bound
    (Real.measurable_exp.comp (measurable_from_top.comp hm)).aestronglyMeasurable
    (Real.exp ((s + 1 : ℕ) : ℝ)) <| Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
      rcases s.eq_zero_or_pos with rfl | hs
      · have h1 : treeAttachParent 1 ω = 1 := rfl; simp [h1]
      · exact_mod_cast
          (treeDepth_le _ ω).trans ((treeAttachParent_bounds hs ω).2.trans (Nat.le_succ s))

private lemma treeMGFWeight_succ_eq {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    treeMGFWeight (s + 1) ω = treeMGFWeight s ω +
      (1 + Real.exp 1) * Real.exp (treeDepth (treeAttachParent (s + 1) ω) ω : ℝ) := by
  set u := treeAttachParent (s + 1) ω
  have hu_mem : u ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr (treeAttachParent_bounds hs ω)
  have hE : E(doublyLabeledTree s ω).Finite := by
    rw [edgeSet_doublyLabeledTree]; exact Finset.finite_toSet _
  have he : s + 1 ∉ E(doublyLabeledTree s ω) := by
    rw [edgeSet_doublyLabeledTree, max_eq_right hs]; simp
  have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hs1_notV : s + 1 ∉ V(doublyLabeledTree s ω) := by
    rw [vertexSet_doublyLabeledTree, max_eq_right hs]; simp
  have hdeg_s1 : (doublyLabeledTree (s + 1) ω).degree (s + 1) = 1 := by
    rw [doublyLabeledTree_succ hs, degree_addLink hE he u (s + 1) (s + 1),
      (doublyLabeledTree s ω).degree_eq_zero_of_notMem hs1_notV]
    simp [show s + 1 ≠ u by have := (treeAttachParent_bounds hs ω).2; omega]
  have hdepth_s1 : Real.exp (treeDepth (s + 1) ω : ℝ) =
      Real.exp 1 * Real.exp (treeDepth u ω : ℝ) := by
    rw [treeDepth_succ hs, Nat.cast_add, Nat.cast_one, add_comm, Real.exp_add]
  have hsum_Icc : ∑ v ∈ Finset.Icc 1 s,
      ((doublyLabeledTree (s + 1) ω).degree v : ℝ) * Real.exp (treeDepth v ω : ℝ) =
      treeMGFWeight s ω + Real.exp (treeDepth u ω : ℝ) := by
    have hterm : ∀ v ∈ Finset.Icc 1 s,
        ((doublyLabeledTree (s + 1) ω).degree v : ℝ) * Real.exp (treeDepth v ω : ℝ) =
          ((doublyLabeledTree s ω).degree v : ℝ) * Real.exp (treeDepth v ω : ℝ) +
            if v = u then Real.exp (treeDepth u ω : ℝ) else 0 := fun v hv ↦ by
      have hv_ne : v ≠ s + 1 := by simp only [Finset.mem_Icc] at hv; omega
      rw [doublyLabeledTree_succ hs, degree_addLink hE he u (s + 1) v]
      simp only [hv_ne, ↓reduceIte, add_zero, Nat.cast_add]
      split_ifs with hvu; · subst hvu; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← treeMGFWeight_def,
      Finset.sum_ite_eq' (Finset.Icc 1 s) u (fun _ ↦ Real.exp (treeDepth u ω : ℝ)),
      ite_eq_left_iff.mpr fun h ↦ absurd hu_mem h]
  rw [treeMGFWeight_def, hIcc, Finset.sum_insert (by simp), hsum_Icc, hdeg_s1, Nat.cast_one,
    one_mul, hdepth_s1]; ring

private lemma integral_exp_treeDepth_parent_eq {s : ℕ} (hs : 1 ≤ s) :
    ∫ ω : PASample, Real.exp (treeDepth (treeAttachParent (s + 1) ω) ω : ℝ) ∂paMeasure =
      (1 / (2 * (s : ℝ))) * ∫ ω : PASample, treeMGFWeight s ω ∂paMeasure := by
  classical
  let R : Finset (Graph ℕ ℕ) := (finite_range_doublyLabeledTree s).toFinset
  have hmemR (ω : PASample) : doublyLabeledTree s ω ∈ R :=
    (finite_range_doublyLabeledTree s).mem_toFinset.mpr ⟨ω, rfl⟩
  let g (T : Graph ℕ ℕ) (w : ℕ) (ω : PASample) : ℝ :=
    if doublyLabeledTree s ω = T then Real.exp (treeDepth w ω : ℝ) else 0
  let f₁ (T : Graph ℕ ℕ) (w : ℕ) (x : StepSample) : ℝ :=
    if sampleByDegree T s (x 1) = w then 1 else 0
  let c (T : Graph ℕ ℕ) (w : ℕ) (ω : PASample) : ℝ := f₁ T w (ω (s + 1))
  have hdecomp (ω : PASample) :
      Real.exp (treeDepth (treeAttachParent (s + 1) ω) ω : ℝ) =
        ∑ T ∈ R, ∑ w ∈ Finset.Icc 1 s, g T w ω * c T w ω := by
    have hsplit_T : ∀ w ∈ Finset.Icc 1 s,
        Real.exp (treeDepth w ω : ℝ) * c (doublyLabeledTree s ω) w ω =
          ∑ T ∈ R, g T w ω * c T w ω := fun w _ ↦ by
      rw [Finset.sum_eq_single (doublyLabeledTree s ω)]
      · simp [g]
      · intro T _ hne; simp [g, hne.symm]
      · intro hnot; exact absurd (hmemR ω) hnot
    calc Real.exp (treeDepth (treeAttachParent (s + 1) ω) ω : ℝ)
        = ∑ w ∈ Finset.Icc 1 s, Real.exp (treeDepth w ω : ℝ) * c (doublyLabeledTree s ω) w ω := by
          have hpar : treeAttachParent (s + 1) ω =
              sampleByDegree (doublyLabeledTree s ω) s (ω (s + 1) 1) := by
            rw [treeAttachParent_succ hs ω, attachW_def]
          have hmem := Finset.mem_Icc.mpr (treeAttachParent_bounds hs ω)
          simp only [c, f₁, ← hpar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hmem, ↓reduceIte]
      _ = ∑ w ∈ Finset.Icc 1 s, ∑ T ∈ R, g T w ω * c T w ω := Finset.sum_congr rfl hsplit_T
      _ = ∑ T ∈ R, ∑ w ∈ Finset.Icc 1 s, g T w ω * c T w ω := Finset.sum_comm
  have hg_meas : ∀ T w, Measurable (g T w) := fun T w ↦
    Measurable.ite (measurable_doublyLabeledTree s (measurableSet_singleton T))
      (Real.measurable_exp.comp (measurable_from_top.comp (measurable_treeDepth w)))
      measurable_const
  have hg_int : ∀ T w, Integrable (g T w) paMeasure := fun T w ↦
    Integrable.of_bound (hg_meas T w).aestronglyMeasurable (Real.exp (w : ℝ)) <|
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [g]; split_ifs
        · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by exact_mod_cast treeDepth_le w ω)
        · simp [(Real.exp_pos (w : ℝ)).le]
  have hterm_ind : ∀ T ∈ R, ∀ w ∈ Finset.Icc 1 s,
      Integrable (fun ω : PASample ↦ g T w ω * c T w ω) paMeasure ∧
        ∫ ω : PASample, g T w ω * c T w ω ∂paMeasure =
          (∫ ω : PASample, g T w ω ∂paMeasure) * ∫ ω : PASample, c T w ω ∂paMeasure := by
    intro T _ w hw
    have hf₁_meas : Measurable (f₁ T w) := Measurable.ite
      (((measurable_sampleByDegree T s).comp (measurable_pi_apply 1)) (measurableSet_singleton w))
      measurable_const measurable_const
    have hpref : ∀ ω₁ ω₂ : PASample, (∀ i ≤ s, ω₁ i = ω₂ i) → g T w ω₁ = g T w ω₂ :=
      fun ω₁ ω₂ h ↦ by
        have hws := (Finset.mem_Icc.mp hw).2
        simp only [g, doublyLabeledTree_eq_of_prefix_eq h,
          treeDepth_eq_of_prefix_eq fun i hi ↦ h i (hi.trans hws)]
    have hind : (g T w) ⟂ᵢ[paMeasure] (c T w) :=
      indepFun_of_prefix_eq_step_succ (hg_meas T w) hpref hf₁_meas
    have hmul_int : Integrable (fun ω ↦ g T w ω * c T w ω) paMeasure :=
      Integrable.of_bound ((hg_meas T w).mul
        (hf₁_meas.comp (measurable_pi_apply (s + 1)))).aestronglyMeasurable
        (Real.exp (w : ℝ)) <| Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [c, f₁, g]; split_ifs
          · rw [mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (by exact_mod_cast treeDepth_le w ω)
          all_goals simp [(Real.exp_pos (w : ℝ)).le]
    exact ⟨hmul_int, hind.integral_fun_mul_eq_mul_integral (hg_meas T w).aestronglyMeasurable
      (hf₁_meas.comp (measurable_pi_apply (s + 1))).aestronglyMeasurable⟩
  have hsum_int : ∀ T ∈ R,
      Integrable (fun ω : PASample ↦ ∑ w ∈ Finset.Icc 1 s, g T w ω * c T w ω) paMeasure :=
    fun T hT ↦ MeasureTheory.integrable_finsetSum _ fun w hw ↦ (hterm_ind T hT w hw).1
  simp_rw [hdecomp]; rw [integral_finsetSum _ hsum_int]
  have hRHS : (∑ T ∈ R, ∫ ω : PASample, ∑ w ∈ Finset.Icc 1 s, g T w ω * c T w ω ∂paMeasure) =
      ∑ T ∈ R, ∑ w ∈ Finset.Icc 1 s,
        ((T.degree w : ℝ) / (2 * (s : ℝ))) * ∫ ω : PASample, g T w ω ∂paMeasure := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [integral_finsetSum _ fun w hw ↦ (hterm_ind T hT w hw).1]
    refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [(hterm_ind T hT w hw).2, mul_comm]
    rcases (finite_range_doublyLabeledTree s).mem_toFinset.mp hT with ⟨ω₀, rfl⟩
    have hD_eq : cumDegree (doublyLabeledTree s ω₀) (s + 1) = 2 * s := by
      simpa [max_eq_right hs] using cumDegree_doublyLabeledTree s ω₀
    have hD_pos : 0 < cumDegree (doublyLabeledTree s ω₀) (s + 1) := by omega
    have hmS : MeasurableSet {x : ℝ | sampleByDegree (doublyLabeledTree s ω₀) s x = w} :=
      measurable_sampleByDegree (doublyLabeledTree s ω₀) s (measurableSet_singleton w)
    have hind_fn : c (doublyLabeledTree s ω₀) w =
        (attachW (s + 1) ⁻¹'
          {x : ℝ | sampleByDegree (doublyLabeledTree s ω₀) s x = w}).indicator (fun _ ↦ 1) := by
      ext ω; simp only [c, f₁, attachW_def, Set.indicator, mem_preimage, mem_ofPred_eq]
    have hcoin_int : (∫ ω : PASample, c (doublyLabeledTree s ω₀) w ω ∂paMeasure) =
        ((doublyLabeledTree s ω₀).degree w : ℝ) / (2 * (s : ℝ)) := by
      rw [hind_fn, integral_indicator ((measurable_attachW (s + 1)) hmS), setIntegral_const,
        smul_eq_mul, mul_one, ← map_measureReal_apply (measurable_attachW (s + 1)) hmS,
        (hasLaw_attachW (s + 1)).map_eq, unitUniform_real_sampleByDegree_eq hD_pos hw, hD_eq]
      push_cast; rfl
    rw [hcoin_int]
  have hcombine : (∑ T ∈ R, ∑ w ∈ Finset.Icc 1 s,
        ((T.degree w : ℝ) / (2 * (s : ℝ))) * ∫ ω : PASample, g T w ω ∂paMeasure) =
      (1 / (2 * (s : ℝ))) * ∫ ω : PASample, treeMGFWeight s ω ∂paMeasure := by
    have hW_eq (ω : PASample) : treeMGFWeight s ω =
        ∑ T ∈ R, ∑ w ∈ Finset.Icc 1 s, (T.degree w : ℝ) * g T w ω := by
      rw [treeMGFWeight_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single (doublyLabeledTree s ω)]
      · simp [g]
      · intro T _ hne; simp [g, hne.symm]
      · intro hnot; exact absurd (hmemR ω) hnot
    simp_rw [hW_eq]
    rw [integral_finsetSum _ fun T _ ↦ MeasureTheory.integrable_finsetSum _ fun w _ ↦
      (hg_int T w).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_finsetSum _ fun w _ ↦ (hg_int T w).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [integral_const_mul]; ring
  exact hRHS.trans hcombine

/-- Exact one-step expectation recurrence for `treeMGFWeight`: for `1 ≤ s`,
$\mathbb{E}[W_{s+1}] = (1 + (1 + e) / (2s)) \mathbb{E}[W_s]$. -/
theorem integral_treeMGFWeight_succ {s : ℕ} (hs : 1 ≤ s) :
    ∫ ω : PASample, treeMGFWeight (s + 1) ω ∂paMeasure =
      (1 + (1 + Real.exp 1) / (2 * (s : ℝ))) * ∫ ω : PASample, treeMGFWeight s ω ∂paMeasure := by
  have heq : treeMGFWeight (s + 1) = fun ω ↦
      treeMGFWeight s ω +
        (1 + Real.exp 1) * Real.exp (treeDepth (treeAttachParent (s + 1) ω) ω : ℝ) :=
    funext (treeMGFWeight_succ_eq hs)
  rw [heq, integral_add (integrable_treeMGFWeight s)
    ((integrable_exp_treeDepth_parent s).const_mul _),
    integral_const_mul, integral_exp_treeDepth_parent_eq hs]; ring

private lemma harmonic_Ico_le_one_add_log :
    ∀ t : ℕ, 1 ≤ t → ∑ k ∈ Finset.Ico 1 t, (1 / (k : ℝ)) ≤ 1 + Real.log (t : ℝ) := by
  intro t ht
  have hsum : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Ico 1 n, (1 / ((k + 1 : ℕ) : ℝ)) ≤ Real.log (n : ℝ) := by
    intro n hn; refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) n hn
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by
        have h := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
        have hrew : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -(1 / ((k + 1 : ℕ) : ℝ)) + 1 := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      rw [Real.exp_neg] at h1
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
        (by simpa using inv_anti₀ (by positivity) h1)
    rw [Finset.sum_Ico_succ_top hk]
    calc ∑ j ∈ Finset.Ico 1 k, (1 / ((j + 1 : ℕ) : ℝ)) + 1 / ((k + 1 : ℕ) : ℝ)
        ≤ Real.log (k : ℝ) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := add_le_add ih hlog_step
      _ = Real.log (((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_mul hk_pos.ne' (by positivity), mul_div_cancel₀ _ hk_pos.ne']
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp
  · have hshift : ∑ k ∈ Finset.Ico 1 t, (1 / (k : ℝ)) =
        1 + ∑ k ∈ Finset.Ico 1 (t - 1), (1 / ((k + 1 : ℕ) : ℝ)) := by
      have hIco : Finset.Ico 1 t = insert 1 (Finset.Ico 2 t) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2t : Finset.Ico 2 t = (Finset.Ico 1 (t - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image]
        exact ⟨fun ⟨h2, hkt⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨j, ⟨_, _⟩, hj⟩ ↦ by omega⟩
      rw [hIco, Finset.sum_insert (by simp), Nat.cast_one, div_one, h2t,
        Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hlog_mono : Real.log ((t - 1 : ℕ) : ℝ) ≤ Real.log (t : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < t - 1)) (by exact_mod_cast Nat.sub_le t 1)
    linarith [hsum (t - 1) (by omega)]

/-- Quadratic Pittel MGF bound: for every $t \ge 1$,
$\mathbb{E}[W_t] \le 2 e^2 t^2$. -/
theorem integral_treeMGFWeight_le {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω : PASample, treeMGFWeight t ω ∂paMeasure ≤ 2 * Real.exp 2 * (t : ℝ) ^ (2 : ℝ) := by
  have hexp_bound : ∀ s : ℕ, 1 ≤ s →
      ∫ ω : PASample, treeMGFWeight s ω ∂paMeasure ≤
        2 * Real.exp (2 * ∑ k ∈ Finset.Ico 1 s, (1 / (k : ℝ))) := by
    intro s hs; refine Nat.le_induction ?_ ?_ s hs
    · simp [treeMGFWeight_def, doublyLabeledTree_one, degree_initialPAGraph_one]
    · intro k hk ih
      have hstep : 1 + (1 + Real.exp 1) / (2 * (k : ℝ)) ≤ Real.exp (2 / (k : ℝ)) := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hdiv : (1 + Real.exp 1) / (2 * (k : ℝ)) ≤ 4 / (2 * (k : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h4 : (4 : ℝ) / (2 * (k : ℝ)) = 2 / (k : ℝ) := by ring
        exact (by linarith : 1 + (1 + Real.exp 1) / (2 * (k : ℝ)) ≤ 2 / (k : ℝ) + 1).trans
          (Real.add_one_le_exp (2 / (k : ℝ)))
      rw [integral_treeMGFWeight_succ hk]
      calc (1 + (1 + Real.exp 1) / (2 * (k : ℝ))) * ∫ ω : PASample, treeMGFWeight k ω ∂paMeasure
          ≤ Real.exp (2 / (k : ℝ)) * (2 * Real.exp (2 * ∑ j ∈ Finset.Ico 1 k, (1 / (j : ℝ)))) :=
            mul_le_mul hstep ih (integral_nonneg (treeMGFWeight_nonneg k)) (Real.exp_pos _).le
        _ = 2 * Real.exp (2 * ∑ j ∈ Finset.Ico 1 (k + 1), (1 / (j : ℝ))) := by
            rw [← mul_left_comm, ← Real.exp_add, Finset.sum_Ico_succ_top hk]; ring_nf
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  calc ∫ ω : PASample, treeMGFWeight t ω ∂paMeasure
      ≤ 2 * Real.exp (2 * ∑ k ∈ Finset.Ico 1 t, (1 / (k : ℝ))) := hexp_bound t ht
    _ ≤ 2 * Real.exp (2 * (1 + Real.log (t : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (harmonic_Ico_le_one_add_log t ht) (by norm_num)))
          (by norm_num)
    _ = 2 * Real.exp 2 * (t : ℝ) ^ (2 : ℝ) := by
        rw [mul_add, mul_one, Real.exp_add, mul_comm (2 : ℝ) (Real.log (t : ℝ)),
          ← Real.rpow_def_of_pos ht_pos]; ring

/-- Quantitative Markov tail bound for the diameter of `doublyLabeledTree t`: for all $t \ge 2$,
$\mathbb{P}(\mathrm{diam}(\mathcal{T}_t) > 6 \log t) \le 2 e^2 / t$. -/
theorem paMeasure_real_multigraphDiam_doublyLabeledTree_gt_le {t : ℕ} (ht : 2 ≤ t) :
    paMeasure.real
        {ω : PASample | 6 * Real.log (t : ℝ) < (multigraphDiam (doublyLabeledTree t ω) : ℝ)} ≤
      2 * Real.exp 2 / (t : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht3_pos : (0 : ℝ) < (t : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos ht_pos 3
  have hsub : {ω : PASample | 6 * Real.log (t : ℝ) < (multigraphDiam (doublyLabeledTree t ω) : ℝ)} ⊆
      {ω : PASample | (t : ℝ) ^ (3 : ℝ) ≤ treeMGFWeight t ω} := by
    intro ω hω
    have hdiam : (multigraphDiam (doublyLabeledTree t ω) : ℝ) ≤
        2 * ((sSup ((fun v ↦ treeDepth v ω) '' V(doublyLabeledTree t ω)) : ℕ) : ℝ) := by
      exact_mod_cast multigraphDiam_doublyLabeledTree_le_two_mul_sSup ht1 ω
    have hV : V(doublyLabeledTree t ω).Finite := by
      rw [vertexSet_doublyLabeledTree]; exact Finset.finite_toSet _
    have hne : V(doublyLabeledTree t ω).Nonempty :=
      ⟨1, by rw [vertexSet_doublyLabeledTree]; simp [ht1]⟩
    have hsSup_gt : 3 * Real.log (t : ℝ) <
        ((sSup ((fun v ↦ treeDepth v ω) '' V(doublyLabeledTree t ω)) : ℕ) : ℝ) := by
      have hω' : 6 * Real.log (t : ℝ) < (multigraphDiam (doublyLabeledTree t ω) : ℝ) := hω
      linarith
    obtain ⟨v, hv, hvd⟩ :=
      Nat.sSup_mem (hne.image fun v ↦ treeDepth v ω) (hV.image fun v ↦ treeDepth v ω).bddAbove
    have hv_Icc : v ∈ Finset.Icc 1 t := by
      simpa [vertexSet_doublyLabeledTree, max_eq_right ht1] using hv
    have hdeg1 : (1 : ℝ) ≤ ((doublyLabeledTree t ω).degree v : ℝ) := by
      exact_mod_cast one_le_degree_doublyLabeledTree ht1 ω hv_Icc
    have hexp_lt : (t : ℝ) ^ (3 : ℝ) < Real.exp (treeDepth v ω : ℝ) := by
      rw [Real.rpow_def_of_pos ht_pos, mul_comm (Real.log (t : ℝ)) 3]
      exact Real.exp_lt_exp.mpr (by simpa [hvd] using hsSup_gt)
    have hsingle : Real.exp (treeDepth v ω : ℝ) ≤ treeMGFWeight t ω := by
      rw [treeMGFWeight_def]
      exact (le_mul_of_one_le_left (Real.exp_pos _).le hdeg1).trans <|
        Finset.single_le_sum (f := fun w ↦
          ((doublyLabeledTree t ω).degree w : ℝ) * Real.exp (treeDepth w ω : ℝ))
          (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hv_Icc
    exact (hexp_lt.trans_le hsingle).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (treeMGFWeight_nonneg t)) (integrable_treeMGFWeight t)
    ((t : ℝ) ^ (3 : ℝ))
  have hdiv : paMeasure.real {ω : PASample | (t : ℝ) ^ (3 : ℝ) ≤ treeMGFWeight t ω} ≤
      (2 * Real.exp 2 * (t : ℝ) ^ (2 : ℝ)) / (t : ℝ) ^ (3 : ℝ) := by
    rw [le_div_iff₀ ht3_pos, mul_comm]; exact hmarkov.trans (integral_treeMGFWeight_le ht1)
  have hrat :
      (2 * Real.exp 2 * (t : ℝ) ^ (2 : ℝ)) / (t : ℝ) ^ (3 : ℝ) = 2 * Real.exp 2 / (t : ℝ) := by
    rw [show (t : ℝ) ^ (2 : ℝ) = (t : ℝ) ^ (2 : ℕ) from Real.rpow_natCast _ 2,
      show (t : ℝ) ^ (3 : ℝ) = (t : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3]
    field_simp [ht_pos.ne']
  exact (measureReal_mono hsub).trans (hdiv.trans_eq hrat)

/-- Quantitative tail bound for the diameter of `paGraph f t` uniform over all `f : ℝ → ℝ`:
for all $t \ge 2$, $\mathbb{P}(\mathrm{diam}(G_t(f)) > 6 \log t) \le 2 e^2 / t$. -/
theorem paMeasure_real_multigraphDiam_paGraph_gt_le (f : ℝ → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    paMeasure.real {ω : PASample | 6 * Real.log (t : ℝ) < (multigraphDiam (paGraph f t ω) : ℝ)} ≤
      2 * Real.exp 2 / (t : ℝ) := by
  have hev : paMeasure {ω | 6 * Real.log (t : ℝ) < (multigraphDiam (paGraph f t ω) : ℝ)} =
      paMeasure {ω | 6 * Real.log (t : ℝ) < (multigraphDiam (collapseGraph f t ω) : ℝ)} :=
    paMeasure_paGraph_event_eq_collapseGraph f t {G | 6 * Real.log (t : ℝ) < (multigraphDiam G : ℝ)}
  have hcol_le :
      paMeasure.real {ω | 6 * Real.log (t : ℝ) < (multigraphDiam (collapseGraph f t ω) : ℝ)} ≤
        paMeasure.real
          {ω | 6 * Real.log (t : ℝ) < (multigraphDiam (doublyLabeledTree t ω) : ℝ)} := by
    refine measureReal_mono fun ω hω ↦ hω.out.trans_le (Nat.cast_le.mpr ?_)
    rw [collapseGraph_def]
    exact multigraphDiam_map_le (collapseRep f ω) (connected_doublyLabeledTree t ω)
      (by rw [vertexSet_doublyLabeledTree]; exact Finset.finite_toSet _)
  rw [measureReal_def, hev, ← measureReal_def]
  exact hcol_le.trans (paMeasure_real_multigraphDiam_doublyLabeledTree_gt_le ht)

/-- **Proposition 3.3 (Universal Upper Bound for the Diameter, quantitative form)**:
there exist universal constants $c > 0$ and $C > 0$ (explicitly $c = 6$ and $C = 2e^2$) such that
for every $f : \mathbb{R} \to \mathbb{R}$ and every $t \ge 2$,
$\mathbb{P}(\mathrm{diam}(G_t(f)) \le c \log t) \ge 1 - C / t$. -/
theorem exists_c_C_multigraphDiam_paGraph_le :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (f : ℝ → ℝ) (t : ℕ), 2 ≤ t → 1 - C / (t : ℝ) ≤
      paMeasure.real
        {ω : PASample | (multigraphDiam (paGraph f t ω) : ℝ) ≤ c * Real.log (t : ℝ)} := by
  refine ⟨6, by norm_num, 2 * Real.exp 2, by positivity, fun f t ht ↦ ?_⟩
  let A : Set PASample := {ω | (multigraphDiam (paGraph f t ω) : ℝ) ≤ 6 * Real.log (t : ℝ)}
  have hAm : MeasurableSet A := measurable_paGraph f t (by exact .of_discrete :
    MeasurableSet {G : Graph ℕ ℕ | (multigraphDiam G : ℝ) ≤ 6 * Real.log (t : ℝ)})
  have hcomp : Aᶜ = {ω | 6 * Real.log (t : ℝ) < (multigraphDiam (paGraph f t ω) : ℝ)} := by
    ext ω; simp [A, not_le]
  have hsum := measureReal_add_measureReal_compl (μ := paMeasure) hAm
  rw [probReal_univ, hcomp] at hsum; linarith [paMeasure_real_multigraphDiam_paGraph_gt_le f ht]

/-- **Proposition 3.3 (Universal Upper Bound for the Diameter, limit form)**:
there exists a universal constant $c > 0$ such that for every edge-step function $f$,
$\mathbb{P}(\mathrm{diam}(G_t(f)) \le c \log t) \to 1$ as $t \to \infty$. -/
theorem tendsto_paMeasure_real_multigraphDiam_paGraph_le :
    ∃ c > (0 : ℝ), ∀ f : ℝ → ℝ, IsEdgeStepFun f →
      Tendsto (fun t : ℕ ↦ paMeasure.real
        {ω : PASample | (multigraphDiam (paGraph f t ω) : ℝ) ≤ c * Real.log (t : ℝ)})
        atTop (𝓝 1) := by
  obtain ⟨c, hc, C, _, hbound⟩ := exists_c_C_multigraphDiam_paGraph_le
  refine ⟨c, hc, fun f _ ↦ ?_⟩
  have hlim : Tendsto (fun t : ℕ ↦ 1 - C / (t : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    ((eventually_ge_atTop 2).mono fun t ht ↦ hbound f t ht)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)

end Papers.arxiv_2307_03732
