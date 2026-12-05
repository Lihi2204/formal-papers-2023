module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19314.Defs

import PaperLib.Optimization.GameTheory.ZeroSum
import TauCeti.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

/-!
# Sufficient Conditions for the Minimax Property in Countable Win-Lose Games

This module formalizes the main theorems and corollaries of Section 2 of Ron Holzman, *"The minimax
property in infinite two-person win-lose games"* (`arXiv:2310.19314v1`).

## Main declarations

- `WinLoseGame.Arxiv231019314.exists_finset_saddle_right` /
  `WinLoseGame.Arxiv231019314.exists_finset_saddle_left`: von Neumann finite-support saddle
  strategies on finite column or row restrictions of an arbitrary win-lose game.
- `WinLoseGame.Arxiv231019314.exists_prokhorov_mixed_strategy`: Prokhorov weak-compactness and
  `disjointed` measurable selection over closed subsets of $\{0, 1\}^T$ for countable $T$.
- `WinLoseGame.Arxiv231019314.minimax_of_ascendingUnionClosed_rowWinDown` and
  `WinLoseGame.Arxiv231019314.minimax_attainment_of_ascendingUnionClosed_rowWinDown`:
  minimax theorem and attainment of $\max_{\mathbf{p}} \inf_{\mathbf{q}}$ and
  $\max_{\mathbf{p}} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ when
  $\mathcal{B}^1_{\mathrm{down}}(G)$ is ascending-union closed.
- `WinLoseGame.Arxiv231019314.minimax_of_ascendingUnionClosed_colLoseDown` and
  `WinLoseGame.Arxiv231019314.minimax_attainment_of_ascendingUnionClosed_colLoseDown`:
  dual minimax theorem and attainment when $\mathcal{B}^2_{\mathrm{down}}(G)$ is
  ascending-union closed.
- `WinLoseGame.Arxiv231019314.ascendingUnionClosed_rowWinDown_tfae`: equivalence of
  ascending-union closure of $\mathcal{B}^1_{\mathrm{down}}(G)$, absence of infinite ascending
  chains in $\mathcal{B}^1_{\mathrm{down}}(G)$, and LNG-freeness when every $B_s$ is finite.
- `WinLoseGame.Arxiv231019314.minimax_eq_zero_of_finite_rowWinSet` and
  `WinLoseGame.Arxiv231019314.minimax_eq_one_of_finite_colLoseSet`: exact values $0$ and $1$
  for countable LNG-free games with finite row-win or column-loss sets.

## Source correspondence

- `\label{thm:22}`:
  `WinLoseGame.Arxiv231019314.minimax_of_ascendingUnionClosed_rowWinDown`,
  `WinLoseGame.Arxiv231019314.minimax_attainment_of_ascendingUnionClosed_rowWinDown`.
- `\label{pro:29}`: `WinLoseGame.Arxiv231019314.ascendingUnionClosed_rowWinDown_tfae`.
- `\label{cor:210}`: `WinLoseGame.Arxiv231019314.minimax_eq_zero_of_finite_rowWinSet`.
- `\label{thm:211}`: `WinLoseGame.Arxiv231019314.minimax_of_ascendingUnionClosed_colLoseDown`,
  `WinLoseGame.Arxiv231019314.minimax_attainment_of_ascendingUnionClosed_colLoseDown`.
- `\label{cor:212}`: `WinLoseGame.Arxiv231019314.minimax_eq_one_of_finite_colLoseSet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal Topology
open Filter MeasureTheory Set TopologicalSpace

namespace WinLoseGame.Arxiv231019314

/-! ### 1. Finite-restriction saddle points and Prokhorov weak limits -/

section Helpers

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private noncomputable def stdSimplexToPMF {α : Type*} [Fintype α]
    (w : Convexity.StdSimplex ℝ α) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w.weights a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ w.weights_nonneg a),
      w.total_of_fintype, ENNReal.ofReal_one])

private lemma stdSimplexToPMF_toReal {α : Type*} [Fintype α]
    (w : Convexity.StdSimplex ℝ α) (a : α) :
    (stdSimplexToPMF w a).toReal = w.weights a := by
  simp [stdSimplexToPMF, ENNReal.toReal_ofReal (w.weights_nonneg a)]

private lemma mixedPayoff_eq_sum_of_finset_right {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) (F : Finset T) (hq : ∀ t ∉ F, q t = 0) :
    G.mixedPayoff p q = ∑ t ∈ F, (q t).toReal * G.mixedPayoff p (pure t) := by
  rw [G.mixedPayoff_eq_tsum_right]
  refine tsum_eq_sum (s := F) fun t ht ↦ ?_
  simp [hq t ht]

private lemma mixedPayoff_ge_of_forall_pure_right {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ t : T, c ≤ G.mixedPayoff p (pure t)) :
    c ≤ G.mixedPayoff p q := by
  rw [G.mixedPayoff_eq_tsum_right]
  have hsum1 : Summable fun t : T ↦ (q t).toReal * c :=
    (pmf_summable_toReal q).mul_right c
  have hsum2 : Summable fun t : T ↦ (q t).toReal * G.mixedPayoff p (pure t) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg p (pure t)))
      (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one p (pure t)))
      (pmf_summable_toReal q)
  calc c = 1 * c := (one_mul c).symm
    _ = (∑' t : T, (q t).toReal) * c := by rw [pmf_tsum_toReal]
    _ = ∑' t : T, (q t).toReal * c := tsum_mul_right.symm
    _ ≤ ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) :=
        hsum1.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hc t) ENNReal.toReal_nonneg) hsum2

private lemma mixedPayoff_le_of_forall_pure_left {S T : Type*} (G : Game S T) (p : PMF S)
    (q : PMF T) {c : ℝ} (hc : ∀ s : S, G.mixedPayoff (pure s) q ≤ c) :
    G.mixedPayoff p q ≤ c := by
  rw [G.mixedPayoff_eq_tsum_left]
  have hsum1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (pure s) q))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (pure s) q))
      (pmf_summable_toReal p)
  have hsum2 : Summable fun s : S ↦ (p s).toReal * c :=
    (pmf_summable_toReal p).mul_right c
  calc ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q
      ≤ ∑' s : S, (p s).toReal * c :=
        hsum1.tsum_le_tsum (fun s ↦ mul_le_mul_of_nonneg_left (hc s) ENNReal.toReal_nonneg) hsum2
    _ = (∑' s : S, (p s).toReal) * c := tsum_mul_right
    _ = 1 * c := by rw [pmf_tsum_toReal]
    _ = c := one_mul c

/-- Every win-lose game restricted to a nonempty finite set of columns $F \subseteq T$ admits a
value $v \in [0, 1]$ and mixed strategies $\mathbf{p} \in \Delta(S)$ (finitely supported) and
$\mathbf{q} \in \Delta(T)$ (supported on $F$) witnessing the saddle inequalities. -/
theorem exists_finset_saddle_right {S T : Type*} [Nonempty S] (G : Game S T)
    (F : Finset T) (hF : F.Nonempty) :
    ∃ (v : ℝ) (p : PMF S) (q : PMF T),
      0 ≤ v ∧ v ≤ 1 ∧
      (∃ A : Finset S, ∀ s ∉ A, p s = 0) ∧
      (∀ t ∉ F, q t = 0) ∧
      (∀ t ∈ F, v ≤ G.mixedPayoff p (pure t)) ∧
      (∀ s : S, G.mixedPayoff (pure s) q ≤ v) := by
  classical
  let pat : S → (F → Fin 2) := fun s t ↦ G.payoff s t.1
  let R : Finset (F → Fin 2) := Finset.univ.filter fun u ↦ ∃ s : S, pat s = u
  have hR_ne : R.Nonempty := by
    refine ⟨pat (Classical.arbitrary S), ?_⟩
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Classical.arbitrary S, rfl⟩
  let rep : R → S := fun u ↦ Classical.choose (Finset.mem_filter.mp u.2).2
  have hrep : ∀ u : R, pat (rep u) = u.1 :=
    fun u ↦ Classical.choose_spec (Finset.mem_filter.mp u.2).2
  have hF_type : Nonempty F := hF.to_subtype
  have hR_type : Nonempty R := hR_ne.to_subtype
  let A : F → R → ℝ := fun t u ↦ ((u.1 t).val : ℝ)
  obtain ⟨qF, pR, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff A
  let v : ℝ := GameTheory.matrixBilinearPayoff A qF pR
  let p : PMF S := (stdSimplexToPMF pR).map (fun u : R ↦ rep u)
  let q : PMF T := (stdSimplexToPMF qF).map (fun t : F ↦ t.1)
  have hp_pure : ∀ t : T,
      G.mixedPayoff p (pure t) = ∑ u : R, pR.weights u * ((G.payoff (rep u) t).val : ℝ) := by
    intro t
    rw [G.mixedPayoff_map_left, tsum_fintype]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [stdSimplexToPMF_toReal, G.mixedPayoff_pure_pure]
  have hq_pure : ∀ s : S,
      G.mixedPayoff (pure s) q = ∑ t : F, qF.weights t * ((G.payoff s t.1).val : ℝ) := by
    intro s
    rw [G.mixedPayoff_map_right, tsum_fintype]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stdSimplexToPMF_toReal, G.mixedPayoff_pure_pure]
  have hv_col : ∀ t ∈ F, v ≤ G.mixedPayoff p (pure t) := by
    intro t ht
    have h1 := hsaddle (Convexity.StdSimplex.single ⟨t, ht⟩) (Set.mem_univ _) pR (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_single_left] at h1
    refine h1.trans_eq ?_
    rw [hp_pure t]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpat := congrFun (hrep u) ⟨t, ht⟩
    simp only [pat] at hpat
    simp only [A, hpat, mul_comm]
  have hv_row : ∀ s : S, G.mixedPayoff (pure s) q ≤ v := by
    intro s
    have hsR : pat s ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, rfl⟩
    have h1 :=
      hsaddle qF (Set.mem_univ _) (Convexity.StdSimplex.single ⟨pat s, hsR⟩) (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_single_right] at h1
    refine (hq_pure s).le.trans h1
  have hv0 : 0 ≤ v :=
    (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans (hv_row (Classical.arbitrary S))
  have hv1 : v ≤ 1 := by
    obtain ⟨t₀, ht₀⟩ := hF
    exact (hv_col t₀ ht₀).trans (G.mixedPayoff_le_one p (pure t₀))
  refine ⟨v, p, q, hv0, hv1, ⟨Finset.univ.image rep, ?_⟩, ?_, hv_col, hv_row⟩
  · intro s hs
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
    intro u
    rw [ite_eq_right_iff]
    intro hsu
    exact False.elim (hs (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hsu.symm⟩))
  · intro t ht
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
    intro x
    rw [ite_eq_right_iff]
    intro htx
    exact False.elim (ht (htx ▸ x.2))

/-- Every win-lose game restricted to a nonempty finite set of rows $E \subseteq S$ admits a
value $v \in [0, 1]$ and mixed strategies $\mathbf{p} \in \Delta(S)$ (supported on $E$) and
$\mathbf{q} \in \Delta(T)$ (finitely supported) witnessing the saddle inequalities. -/
theorem exists_finset_saddle_left {S T : Type*} [Nonempty T] (G : Game S T)
    (E : Finset S) (hE : E.Nonempty) :
    ∃ (v : ℝ) (p : PMF S) (q : PMF T),
      0 ≤ v ∧ v ≤ 1 ∧
      (∀ s ∉ E, p s = 0) ∧
      (∃ B : Finset T, ∀ t ∉ B, q t = 0) ∧
      (∀ t : T, v ≤ G.mixedPayoff p (pure t)) ∧
      (∀ s ∈ E, G.mixedPayoff (pure s) q ≤ v) := by
  obtain ⟨v', q, p, hv0, hv1, ⟨B, hB⟩, hpE, hq_col, hq_row⟩ :=
    exists_finset_saddle_right G.dual E hE
  refine ⟨1 - v', p, q, by linarith, by linarith, hpE, ⟨B, hB⟩, ?_, ?_⟩
  · intro t
    have h := hq_row t
    rw [G.dual_mixedPayoff] at h
    linarith
  · intro s hs
    have h := hq_col s hs
    rw [G.dual_mixedPayoff] at h
    linarith

private lemma dist_indicator_le_one {Ω : Type*} (s : Set Ω) (z y : Ω) :
    dist (s.indicator (fun _ : Ω ↦ (1 : ℝ)) z) (s.indicator (fun _ : Ω ↦ (1 : ℝ)) y) ≤ 1 := by
  rw [Real.dist_eq]
  have h1 : 0 ≤ s.indicator (fun _ : Ω ↦ (1 : ℝ)) z :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have h2 : s.indicator (fun _ : Ω ↦ (1 : ℝ)) z ≤ 1 := by
    by_cases hz : z ∈ s <;> simp [hz]
  have h3 : 0 ≤ s.indicator (fun _ : Ω ↦ (1 : ℝ)) y :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have h4 : s.indicator (fun _ : Ω ↦ (1 : ℝ)) y ≤ 1 := by
    by_cases hy : y ∈ s <;> simp [hy]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Prokhorov weak-compactness and measurable-selection step: given a closed nonempty subset
$K \subseteq \{0, 1\}^T$ (with $T$ countable), a sequence of mixed strategies $\mathbf{p}_n \in
\Delta(S)$ whose pure-strategy supports map into $K$, a threshold $v \in \mathbb{R}$ asymptotically
achieved against every $t \in T$, and a countable family $(\mathbf{f}_i)_{i \in \mathbb{N}}$ of
mixed strategies in $\Delta(S)$ covering $K$ up to $\varepsilon \in [0, 1]$, there exists a single
mixed strategy $\mathbf{p} \in \Delta(S)$ achieving at least $v(1 - \varepsilon)$ against every
pure strategy $t \in T$. -/
theorem exists_prokhorov_mixed_strategy {S T : Type*} [Countable T] (G : Game S T)
    {K : Set (T → Fin 2)} (hK_closed : IsClosed K)
    (p : ℕ → PMF S) (hpK : ∀ n : ℕ, ∀ s : S, p n s ≠ 0 → (fun t ↦ G.payoff s t) ∈ K)
    {v : ℝ} (hv : ∀ t : T, ∃ N : ℕ, ∀ n ≥ N, v ≤ G.mixedPayoff (p n) (pure t))
    {ε : ℝ} (hε1 : ε ≤ 1)
    (f : ℕ → PMF S)
    (hcover : ∀ z ∈ K, ∃ i : ℕ, ∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)) :
    ∃ p_lim : PMF S, ∀ t : T, v * (1 - ε) ≤ G.mixedPayoff p_lim (pure t) := by
  classical
  let rowVec : S → (T → Fin 2) := fun s t ↦ G.payoff s t
  let μ_seq : ℕ → Measure (T → Fin 2) := fun n ↦ ((p n).map rowVec).toMeasure
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (μ_seq n) := fun _ ↦ inferInstance
  have hTight : IsTightMeasureSet (Set.range μ_seq) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro r _
    exact ⟨Set.univ, isCompact_univ, fun μ _ ↦ by simp⟩
  obtain ⟨μ₀, φ, hμ₀_fin, hφ, _, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit μ_seq 1 (fun n ↦ by simp) hTight
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    let oneBCF : BoundedContinuousFunction (T → Fin 2) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun _ ↦ 1, continuous_const⟩ 1 (fun _ _ ↦ by simp)
    have h1 := hweak oneBCF
    have hconst : ∀ k : ℕ, ∫ z, oneBCF z ∂μ_seq (φ k) = 1 := by
      intro k
      simp [oneBCF, measureReal_def]
    simp_rw [hconst] at h1
    have hlim1 : ∫ z, oneBCF z ∂μ₀ = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have hreal : μ₀.real Set.univ = 1 := by
      simpa [oneBCF, measureReal_def] using hlim1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ)]
    change ENNReal.ofReal (μ₀.real Set.univ) = 1
    rw [hreal, ENNReal.ofReal_one]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have hμ_seq_K : ∀ n : ℕ, μ_seq n Kᶜ = 0 := by
    intro n
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hK_closed.measurableSet.compl,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
      tsum_eq_zero_iff.mpr]
    intro s
    by_cases hps : p n s = 0
    · simp [hps]
    · have hsK : rowVec s ∈ K := hpK n s hps
      simp [Set.indicator, hsK]
  have hμ₀_K : μ₀ Kᶜ = 0 := by
    let cyl : Finset (T × Fin 2) → Set (T → Fin 2) :=
      fun s ↦ {z : T → Fin 2 | ∀ q ∈ s, z q.1 = q.2}
    have hcyl_clopen : ∀ s : Finset (T × Fin 2), IsClopen (cyl s) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have huniv : cyl ∅ = Set.univ := by ext z; simp [cyl]
        rw [huniv]
        exact isClopen_univ
      | insert a s _ ih =>
        have hinter : cyl (insert a s) = ((fun z : T → Fin 2 ↦ z a.1) ⁻¹' {a.2}) ∩ cyl s := by
          ext z
          simp only [cyl, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
            Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hinter]
        exact (IsClopen.preimage (isClopen_discrete {a.2}) (continuous_apply a.1)).inter ih
    have hcyl_null : ∀ s : Finset (T × Fin 2), cyl s ⊆ Kᶜ → μ₀ (cyl s) = 0 := by
      intro s hsK
      let gs : BoundedContinuousFunction (T → Fin 2) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨(cyl s).indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)),
            (hcyl_clopen s).continuous_indicator continuous_const⟩
          1 (dist_indicator_le_one (cyl s))
      have hint_eq : ∀ (μ : Measure (T → Fin 2)), ∫ z, gs z ∂μ = (μ (cyl s)).toReal := by
        intro μ
        change ∫ z, (cyl s).indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)) z ∂μ = _
        rw [integral_indicator_const 1 (hcyl_clopen s).isOpen.measurableSet,
          smul_eq_mul, mul_one, measureReal_def]
      have hseq0 : ∀ k : ℕ, ∫ z, gs z ∂μ_seq (φ k) = 0 := by
        intro k
        rw [hint_eq]
        have hle : μ_seq (φ k) (cyl s) ≤ μ_seq (φ k) Kᶜ := measure_mono hsK
        rw [hμ_seq_K (φ k)] at hle
        rw [nonpos_iff_eq_zero.mp hle]
        simp
      have hlim := hweak gs
      simp_rw [hseq0, hint_eq μ₀] at hlim
      have h0 : (μ₀ (cyl s)).toReal = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
      rcases eq_or_ne (μ₀ (cyl s)) 0 with h | h
      · exact h
      · exfalso
        have hpos : 0 < (μ₀ (cyl s)).toReal := ENNReal.toReal_pos h (measure_ne_top μ₀ (cyl s))
        linarith
    have hKc_union : Kᶜ = ⋃ s : {s : Finset (T × Fin 2) // cyl s ⊆ Kᶜ}, cyl s.1 := by
      ext z
      simp only [Set.mem_iUnion, Subtype.exists]
      refine ⟨fun hz ↦ ?_, fun ⟨s, hsK, hzs⟩ ↦ hsK hzs⟩
      obtain ⟨F, u, hu_nhds, hpi⟩ := isOpen_pi_iff.mp hK_closed.isOpen_compl z hz
      let s : Finset (T × Fin 2) := F.image fun t ↦ (t, z t)
      refine ⟨s, fun y hy ↦ hpi fun t ht ↦ ?_, fun q hq ↦ ?_⟩
      · have hyt : y t = z t := hy (t, z t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
        rw [hyt]
        exact (hu_nhds t ht).2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
        rfl
    rw [hKc_union]
    exact measure_iUnion_null fun s ↦ hcyl_null s.1 s.2
  have hv_meas : ∀ t : T, v ≤ (μ₀ {z : T → Fin 2 | z t = 1}).toReal := by
    intro t
    let St : Set (T → Fin 2) := {z : T → Fin 2 | z t = 1}
    have hSt_clopen : IsClopen St :=
      IsClopen.preimage (isClopen_discrete {1}) (continuous_apply t)
    have hSt_meas : MeasurableSet St := hSt_clopen.isOpen.measurableSet
    let gt : BoundedContinuousFunction (T → Fin 2) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨St.indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)),
          hSt_clopen.continuous_indicator continuous_const⟩
        1 (dist_indicator_le_one St)
    have hint_eq : ∀ (μ : Measure (T → Fin 2)),
        ∫ z, gt z ∂μ = (μ St).toReal := by
      intro μ
      change ∫ z, St.indicator (fun _ : T → Fin 2 ↦ (1 : ℝ)) z ∂μ = _
      rw [integral_indicator_const 1 hSt_meas, smul_eq_mul, mul_one, measureReal_def]
    have hseq_eq : ∀ n : ℕ, ∫ z, gt z ∂μ_seq n = G.mixedPayoff (p n) (pure t) := by
      intro n
      rw [hint_eq (μ_seq n)]
      have hmeas : μ_seq n St = (p n).toOuterMeasure (rowVec ⁻¹' St) := by
        rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hSt_meas, PMF.toOuterMeasure_map_apply]
      rw [hmeas, PMF.toOuterMeasure_apply, G.mixedPayoff_pure_right]
      rw [ENNReal.tsum_toReal_eq (fun s ↦ by
        by_cases hs : s ∈ rowVec ⁻¹' St
        · simp [hs, (p n).apply_ne_top s]
        · simp [hs])]
      refine tsum_congr fun s ↦ ?_
      by_cases hs : G.payoff s t = 1
      · have hs' : s ∈ rowVec ⁻¹' St := hs
        simp [hs', hs]
      · have hs' : s ∉ rowVec ⁻¹' St := hs
        have hval : (G.payoff s t).val = 0 := by
          rcases h : G.payoff s t with ⟨val, hlt⟩
          interval_cases val
          · rfl
          · exact absurd h hs
        simp [hs', hval]
    have hlim_g := hweak gt
    simp_rw [hseq_eq, hint_eq μ₀] at hlim_g
    obtain ⟨N, hN⟩ := hv t
    refine ge_of_tendsto hlim_g (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    exact hN (φ k) (hk.trans (hφ.id_le k))
  let E : ℕ → Set (T → Fin 2) := fun i ↦
    K ∩ {z : T → Fin 2 | ∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)}
  have hE_meas : ∀ i : ℕ, MeasurableSet (E i) := by
    intro i
    refine hK_closed.measurableSet.inter ?_
    have heq :
        {z : T → Fin 2 | ∀ t : T, z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} =
          ⋂ t : T, {z : T → Fin 2 | z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} := by
      ext z
      simp
    rw [heq]
    refine MeasurableSet.iInter fun t ↦ ?_
    by_cases ht : 1 - ε ≤ G.mixedPayoff (f i) (pure t)
    · have huniv :
          {z : T → Fin 2 | z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} = Set.univ := by
        ext z
        simp [ht]
      rw [huniv]
      exact MeasurableSet.univ
    · have hcompl :
          {z : T → Fin 2 | z t = 1 → 1 - ε ≤ G.mixedPayoff (f i) (pure t)} =
            {z : T → Fin 2 | z t = 1}ᶜ := by
        ext z
        simp [ht]
      rw [hcompl]
      exact ((measurable_pi_apply t) (measurableSet_singleton 1)).compl
  have hE_union : (⋃ i : ℕ, E i) = K := by
    ext z
    simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hzK, _⟩ ↦ hzK, fun hzK ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcover z hzK
    exact ⟨i, hzK, hi⟩
  let D : ℕ → Set (T → Fin 2) := disjointed E
  have hD_meas : ∀ i : ℕ, MeasurableSet (D i) := MeasurableSet.disjointed hE_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed E
  have hD_union : (⋃ i : ℕ, D i) = K := iUnion_disjointed.trans hE_union
  have hμ₀_K_eq : μ₀ K = 1 :=
    (prob_compl_eq_zero_iff hK_closed.measurableSet).mp hμ₀_K
  have hD_sum : ∑' i : ℕ, μ₀ (D i) = 1 := by
    rw [← measure_iUnion hD_disj hD_meas, hD_union, hμ₀_K_eq]
  let qNat : PMF ℕ := ⟨fun i ↦ μ₀ (D i), CompleteLattice.summable.hasSum_iff.mpr hD_sum⟩
  let p_lim : PMF S := qNat.bind f
  refine ⟨p_lim, fun t ↦ ?_⟩
  let St : Set (T → Fin 2) := {z : T → Fin 2 | z t = 1}
  have hSt_meas : MeasurableSet St :=
    (measurable_pi_apply t) (measurableSet_singleton 1)
  have hterm : ∀ i : ℕ,
      (μ₀ (D i ∩ St)).toReal * (1 - ε) ≤
        (qNat i).toReal * G.mixedPayoff (f i) (pure t) := by
    intro i
    change (μ₀ (D i ∩ St)).toReal * (1 - ε) ≤ (μ₀ (D i)).toReal * G.mixedPayoff (f i) (pure t)
    by_cases hgood : 1 - ε ≤ G.mixedPayoff (f i) (pure t)
    · have hmono : (μ₀ (D i ∩ St)).toReal ≤ (μ₀ (D i)).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ₀ (D i)) (measure_mono Set.inter_subset_left)
      calc (μ₀ (D i ∩ St)).toReal * (1 - ε)
          ≤ (μ₀ (D i)).toReal * (1 - ε) :=
            mul_le_mul_of_nonneg_right hmono (by linarith)
        _ ≤ (μ₀ (D i)).toReal * G.mixedPayoff (f i) (pure t) :=
            mul_le_mul_of_nonneg_left hgood ENNReal.toReal_nonneg
    · have hemp : D i ∩ St = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hzD, hzSt⟩
        have hzE : z ∈ E i := disjointed_subset E i hzD
        exact hgood (hzE.2 t hzSt)
      simp only [hemp, measure_empty, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (f i) (pure t))
  have hdisj_St : Pairwise (Function.onFun Disjoint fun i : ℕ ↦ D i ∩ St) :=
    hD_disj.mono fun _ _ h ↦ h.mono Set.inter_subset_left Set.inter_subset_left
  have hunion_St : (⋃ i : ℕ, D i ∩ St) = K ∩ St := by
    rw [← Set.iUnion_inter, hD_union]
  have hsum_St : ∑' i : ℕ, (μ₀ (D i ∩ St)).toReal = (μ₀ (K ∩ St)).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ₀ (D i ∩ St)),
      ← measure_iUnion hdisj_St (fun i ↦ (hD_meas i).inter hSt_meas), hunion_St]
  have hK_St : μ₀ (K ∩ St) = μ₀ St := by
    have hunion : (K ∩ St) ∪ (Kᶜ ∩ St) = St := by
      ext z
      by_cases hz : z ∈ K <;> simp [hz]
    have hdisj_c : Disjoint (K ∩ St) (Kᶜ ∩ St) :=
      disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
    have hzero : μ₀ (Kᶜ ∩ St) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans hμ₀_K.le)
    calc μ₀ (K ∩ St) = μ₀ (K ∩ St) + μ₀ (Kᶜ ∩ St) := by rw [hzero, add_zero]
      _ = μ₀ ((K ∩ St) ∪ (Kᶜ ∩ St)) :=
          (measure_union hdisj_c (hK_closed.measurableSet.compl.inter hSt_meas)).symm
      _ = μ₀ St := by rw [hunion]
  have hsum1 : Summable fun i : ℕ ↦ (μ₀ (D i ∩ St)).toReal * (1 - ε) := by
    have h0 : Summable fun i : ℕ ↦ (μ₀ (D i ∩ St)).toReal :=
      ENNReal.summable_toReal (by
        rw [← measure_iUnion hdisj_St (fun i ↦ (hD_meas i).inter hSt_meas)]
        exact measure_ne_top μ₀ _)
    exact h0.mul_right (1 - ε)
  have hsum2 : Summable fun i : ℕ ↦ (qNat i).toReal * G.mixedPayoff (f i) (pure t) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (f i) (pure t)))
      (fun i ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (f i) (pure t)))
      (pmf_summable_toReal qNat)
  have hle_St : (μ₀ St).toReal * (1 - ε) ≤ G.mixedPayoff p_lim (pure t) := by
    rw [G.mixedPayoff_bind_left]
    calc (μ₀ St).toReal * (1 - ε)
        = (μ₀ (K ∩ St)).toReal * (1 - ε) := by rw [hK_St]
      _ = (∑' i : ℕ, (μ₀ (D i ∩ St)).toReal) * (1 - ε) := by rw [hsum_St]
      _ = ∑' i : ℕ, (μ₀ (D i ∩ St)).toReal * (1 - ε) := tsum_mul_right.symm
      _ ≤ ∑' i : ℕ, (qNat i).toReal * G.mixedPayoff (f i) (pure t) :=
          hsum1.tsum_le_tsum hterm hsum2
  exact (mul_le_mul_of_nonneg_right (hv_meas t) (by linarith)).trans hle_St

end Helpers

/-! ### 2. Main theorem for countable games (Theorem 2.2) -/

section Theorem22

private lemma isClosed_rowWinDown_set {S T : Type*} [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.rowWinDownFamily) :
    IsClosed {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily} := by
  classical
  refine IsSeqClosed.isClosed fun f z hf hlim ↦ ?_
  have hpt : ∀ t : T, ∀ᶠ n in atTop, f n t = z t := by
    intro t
    have ht := (tendsto_pi_nhds.mp hlim) t
    rwa [nhds_discrete, tendsto_pure] at ht
  let A : Set T := {t : T | z t = 1}
  have hfin_sub : ∀ B : Set T, B.Finite → B ⊆ A → B ∈ G.rowWinDownFamily := by
    intro B hB hBA
    have hev : ∀ᶠ n in atTop, ∀ t ∈ hB.toFinset, f n t = z t :=
      (Finset.eventually_all (hB.toFinset)).mpr fun t _ ↦ hpt t
    obtain ⟨N, hN⟩ := hev.exists
    refine G.mem_rowWinDownFamily_of_subset (fun t htB ↦ ?_) (hf N)
    have htA : z t = 1 := hBA htB
    have hft : f N t = z t := hN t (hB.mem_toFinset.mpr htB)
    simp [hft, htA]
  by_cases hA : A.Finite
  · exact hfin_sub A hA Set.Subset.rfl
  · have hA_inf : A.Infinite := hA
    have hSub_cnt : Countable A := inferInstance
    have hSub_inf : Infinite A := hA_inf.to_subtype
    obtain ⟨dA⟩ := nonempty_denumerable_iff.mpr ⟨hSub_cnt, hSub_inf⟩
    let eA : A ≃ ℕ := @Denumerable.eqv A dA
    let Aseq : ℕ → Set T := fun n ↦ {t : T | ∃ ht : t ∈ A, eA ⟨t, ht⟩ ≤ n}
    have hAseq_sub : ∀ n : ℕ, Aseq n ⊆ A := fun n t ⟨ht, _⟩ ↦ ht
    have hAseq_fin : ∀ n : ℕ, (Aseq n).Finite := by
      intro n
      refine ((Finset.range (n + 1)).finite_toSet.image
        (fun k : ℕ ↦ (eA.symm k).1)).subset ?_
      rintro t ⟨ht, hle⟩
      refine ⟨eA ⟨t, ht⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), ?_⟩
      simp
    have hAseq_mem : ∀ n : ℕ, Aseq n ∈ G.rowWinDownFamily :=
      fun n ↦ hfin_sub (Aseq n) (hAseq_fin n) (hAseq_sub n)
    have hAseq_strict : ∀ n : ℕ, Aseq n ⊂ Aseq (n + 1) := by
      intro n
      refine ⟨fun t ⟨ht, hle⟩ ↦ ⟨ht, hle.trans (Nat.le_succ n)⟩, ?_⟩
      intro hrev
      let x := eA.symm (n + 1)
      have hx1 : x.1 ∈ Aseq (n + 1) := ⟨x.2, by simp [x]⟩
      obtain ⟨hxA, hle⟩ := hrev hx1
      have heq : (⟨x.1, hxA⟩ : A) = x := Subtype.ext rfl
      rw [heq] at hle
      simp only [x, Equiv.apply_symm_apply] at hle
      omega
    have hAseq_union : (⋃ n : ℕ, Aseq n) = A := by
      ext t
      simp only [Set.mem_iUnion, Aseq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ⟨eA ⟨t, ht⟩, ht, le_rfl⟩⟩
    change A ∈ G.rowWinDownFamily
    rw [← hAseq_union]
    exact hclosed Aseq hAseq_mem hAseq_strict

private lemma exists_best_response_pure_left_of_closed {S T : Type*} [Nonempty S] (G : Game S T)
    (hK_closed : IsClosed {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily})
    (q : PMF T) :
    ∃ s₀ : S, ∀ p : PMF S, G.mixedPayoff p q ≤ G.mixedPayoff (pure s₀) q := by
  let K : Set (T → Fin 2) := {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily}
  have hK_comp : IsCompact K := hK_closed.isCompact
  have hK_ne : K.Nonempty := by
    refine ⟨fun t ↦ G.payoff (Classical.arbitrary S) t, ?_⟩
    change {t : T | G.payoff (Classical.arbitrary S) t = 1} ∈ G.rowWinDownFamily
    rw [G.mem_rowWinDownFamily_iff]
    exact ⟨Classical.arbitrary S, Set.Subset.rfl⟩
  let g : (T → Fin 2) → ℝ := fun z ↦ ∑' t : T, (q t).toReal * ((z t).val : ℝ)
  have hg_cont : Continuous g := by
    refine continuous_tsum
      (fun t ↦ continuous_const.mul
        ((continuous_of_discreteTopology (f := fun x : Fin 2 ↦ (x.val : ℝ))).comp
          (continuous_apply t)))
      (pmf_summable_toReal q)
      (fun t z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))]
    have hval : ((z t).val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (z t).2
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hval
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont.continuousOn
  have hz₀_mem : {t : T | z₀ t = 1} ∈ G.rowWinDownFamily := hz₀K
  rw [G.mem_rowWinDownFamily_iff] at hz₀_mem
  obtain ⟨s₀, hs₀⟩ := hz₀_mem
  have hrow_mem : ∀ s : S, (fun t : T ↦ G.payoff s t) ∈ K := by
    intro s
    change {t : T | G.payoff s t = 1} ∈ G.rowWinDownFamily
    rw [G.mem_rowWinDownFamily_iff]
    exact ⟨s, Set.Subset.rfl⟩
  have hsum_le : ∀ z₁ z₂ : T → Fin 2, (∀ t : T, (z₁ t).val ≤ (z₂ t).val) → g z₁ ≤ g z₂ := by
    intro z₁ z₂ hle
    have hsum1 : Summable fun t : T ↦ (q t).toReal * ((z₁ t).val : ℝ) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by exact_mod_cast Nat.lt_succ_iff.mp (z₁ t).2))
        (pmf_summable_toReal q)
    have hsum2 : Summable fun t : T ↦ (q t).toReal * ((z₂ t).val : ℝ) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by exact_mod_cast Nat.lt_succ_iff.mp (z₂ t).2))
        (pmf_summable_toReal q)
    exact hsum1.tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle t)) ENNReal.toReal_nonneg) hsum2
  have hz₀_le_s₀ : g z₀ ≤ G.mixedPayoff (pure s₀) q := by
    rw [G.mixedPayoff_pure_left]
    refine hsum_le z₀ (fun t ↦ G.payoff s₀ t) fun t ↦ ?_
    by_cases hzt : z₀ t = 1
    · have ht_win : G.payoff s₀ t = 1 := hs₀ hzt
      simp [hzt, ht_win]
    · have hval : (z₀ t).val = 0 := by
        rcases h : z₀ t with ⟨val, hlt⟩
        interval_cases val
        · rfl
        · exact absurd h hzt
      simp [hval]
  refine ⟨s₀, fun p ↦ mixedPayoff_le_of_forall_pure_left G p q fun s ↦ ?_⟩
  have hs_le : G.mixedPayoff (pure s) q ≤ g z₀ := by
    rw [G.mixedPayoff_pure_left]
    exact hz₀_max (hrow_mem s)
  exact hs_le.trans hz₀_le_s₀

/-- **Main theorem for countable games (attainment form)**: if $S$ and $T$ are nonempty and
countable and $\mathcal{B}^1_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ has a
value $v \in [0, 1]$ achieved by an optimal mixed strategy $\mathbf{p}^* \in \Delta(S)$ and by
pure best responses for player 1 against every $\mathbf{q} \in \Delta(T)$. -/
theorem minimax_attainment_of_ascendingUnionClosed_rowWinDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.rowWinDownFamily) :
    ∃ (v : ℝ) (p_opt : PMF S),
      G.lowerValue = v ∧
      G.upperValue = v ∧
      (∀ q : PMF T, v ≤ G.mixedPayoff p_opt q) ∧
      (∀ q : PMF T, ∃ s : S, sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) =
        G.mixedPayoff (pure s) q) := by
  classical
  have hK_closed : IsClosed {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily} :=
    isClosed_rowWinDown_set G hclosed
  let K : Set (T → Fin 2) := {z : T → Fin 2 | {t : T | z t = 1} ∈ G.rowWinDownFamily}
  have hK_ne : K.Nonempty := by
    refine ⟨fun t ↦ G.payoff (Classical.arbitrary S) t, ?_⟩
    change {t : T | G.payoff (Classical.arbitrary S) t = 1} ∈ G.rowWinDownFamily
    rw [G.mem_rowWinDownFamily_iff]
    exact ⟨Classical.arbitrary S, Set.Subset.rfl⟩
  obtain ⟨enumT, henumT⟩ := exists_surjective_nat T
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image enumT
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := fun n ↦
    ⟨enumT 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have hF_sub : ∀ n : ℕ, F n ⊆ F (n + 1) := fun n ↦
    Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1)))
  have hstep : ∀ n : ℕ,
      ∃ (vn : ℝ) (pn : PMF S) (qn : PMF T),
        0 ≤ vn ∧ vn ≤ 1 ∧
        (∀ t ∉ F n, qn t = 0) ∧
        (∀ t ∈ F n, vn ≤ G.mixedPayoff pn (pure t)) ∧
        (∀ s : S, G.mixedPayoff (pure s) qn ≤ vn) := by
    intro n
    obtain ⟨vn, pn, qn, hv0, hv1, _, hqF, hcol, hrow⟩ :=
      exists_finset_saddle_right G (F n) (hF_ne n)
    exact ⟨vn, pn, qn, hv0, hv1, hqF, hcol, hrow⟩
  choose vn pn qn hvn0 hvn1 hqnF hpn_col hqn_row using hstep
  have hanti : Antitone vn := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 : vn (n + 1) ≤ G.mixedPayoff (pn (n + 1)) (qn n) := by
      rw [mixedPayoff_eq_sum_of_finset_right G (pn (n + 1)) (qn n) (F n) (hqnF n)]
      calc vn (n + 1)
          = (∑ t ∈ F n, (qn n t).toReal) * vn (n + 1) := by
            have htot_eq : (∑' t : T, (qn n t).toReal) = ∑ t ∈ F n, (qn n t).toReal :=
              tsum_eq_sum fun t ht ↦ by simp [hqnF n t ht]
            have htot : ∑ t ∈ F n, (qn n t).toReal = 1 := by
              rw [← htot_eq, pmf_tsum_toReal]
            rw [htot, one_mul]
        _ = ∑ t ∈ F n, (qn n t).toReal * vn (n + 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ F n, (qn n t).toReal * G.mixedPayoff (pn (n + 1)) (pure t) :=
            Finset.sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left (hpn_col (n + 1) t (hF_sub n ht)) ENNReal.toReal_nonneg
    have h2 : G.mixedPayoff (pn (n + 1)) (qn n) ≤ vn n :=
      mixedPayoff_le_of_forall_pure_left G (pn (n + 1)) (qn n) (hqn_row n)
    exact h1.trans h2
  let v : ℝ := ⨅ n : ℕ, vn n
  have hbdd : BddBelow (Set.range vn) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hvn0 n⟩
  have hv_le : ∀ n : ℕ, v ≤ vn n := fun n ↦ ciInf_le hbdd n
  have hbdd_sup : ∀ q : PMF T, BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
    fun q ↦ ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩
  have hbdd_inf : BddBelow (Set.range fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q).trans
      (le_csSup (hbdd_sup q) ⟨pure (Classical.arbitrary S), rfl⟩)
  have hupper_le : G.upperValue ≤ v := by
    refine le_ciInf fun n ↦ ?_
    rw [G.upperValue_def]
    refine (csInf_le hbdd_inf ⟨qn n, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact mixedPayoff_le_of_forall_pure_left G p (qn n) (hqn_row n)
  obtain ⟨enumS, henumS⟩ := exists_surjective_nat S
  obtain ⟨p_opt, hp_opt⟩ := exists_prokhorov_mixed_strategy G hK_closed pn
    (fun _ s _ ↦ by
      change {t : T | G.payoff s t = 1} ∈ G.rowWinDownFamily
      rw [G.mem_rowWinDownFamily_iff]
      exact ⟨s, Set.Subset.rfl⟩)
    (fun t ↦ by
      obtain ⟨k, hk⟩ := henumT t
      refine ⟨k, fun n hn ↦ (hv_le n).trans (hpn_col n t ?_)⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hk⟩)
    zero_le_one
    (fun i ↦ pure (enumS i))
    (fun z hzK ↦ by
      have hz_mem : {t : T | z t = 1} ∈ G.rowWinDownFamily := hzK
      rw [G.mem_rowWinDownFamily_iff] at hz_mem
      obtain ⟨s, hs⟩ := hz_mem
      obtain ⟨i, hi⟩ := henumS s
      refine ⟨i, fun t hzt ↦ ?_⟩
      have hpay : G.payoff (enumS i) t = 1 := hi.symm ▸ hs hzt
      simp [hpay])
  have hp_opt_all : ∀ q : PMF T, v ≤ G.mixedPayoff p_opt q := by
    intro q
    refine mixedPayoff_ge_of_forall_pure_right G p_opt q fun t ↦ ?_
    simpa using hp_opt t
  have hbdd_p : ∀ p : PMF S, BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
    fun p ↦ ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩
  have hbdd_low : BddAbove (Set.range fun p : PMF S ↦
      sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (csInf_le (hbdd_p p) ⟨pure (Classical.arbitrary T), rfl⟩).trans
      (G.mixedPayoff_le_one _ _)
  have hv_le_lower : v ≤ G.lowerValue := by
    rw [G.lowerValue_def]
    refine le_trans ?_ (le_csSup hbdd_low ⟨p_opt, rfl⟩)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact hp_opt_all q
  have hlower_eq : G.lowerValue = v :=
    le_antisymm (G.lowerValue_le_upperValue.trans hupper_le) hv_le_lower
  have hupper_eq : G.upperValue = v :=
    le_antisymm hupper_le (hv_le_lower.trans G.lowerValue_le_upperValue)
  refine ⟨v, p_opt, hlower_eq, hupper_eq, hp_opt_all, fun q ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := exists_best_response_pure_left_of_closed G hK_closed q
  refine ⟨s₀, le_antisymm ?_ ?_⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact hs₀ p
  · exact le_csSup (hbdd_sup q) ⟨pure s₀, rfl⟩

/-- **Main theorem for countable games**: if $S$ and $T$ are nonempty and countable and
$\mathcal{B}^1_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ satisfies the minimax
property. -/
theorem minimax_of_ascendingUnionClosed_rowWinDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.rowWinDownFamily) :
    G.HasMinimaxProperty := by
  obtain ⟨v, _, hl, hu, _, _⟩ := minimax_attainment_of_ascendingUnionClosed_rowWinDown G hclosed
  rw [Game.hasMinimaxProperty_def, hl, hu]

/-! ### 3. Dual theorem for countable games (Theorem 2.11) -/

/-- **Dual theorem for countable games (attainment form)**: if $S$ and $T$ are nonempty and
countable and $\mathcal{B}^2_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ has a
value $v \in [0, 1]$ achieved by an optimal mixed strategy $\mathbf{q}^* \in \Delta(T)$ and by
pure best responses for player 2 against every $\mathbf{p} \in \Delta(S)$. -/
theorem minimax_attainment_of_ascendingUnionClosed_colLoseDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.colLoseDownFamily) :
    ∃ (v : ℝ) (q_opt : PMF T),
      G.lowerValue = v ∧
      G.upperValue = v ∧
      (∀ p : PMF S, G.mixedPayoff p q_opt ≤ v) ∧
      (∀ p : PMF S, ∃ t : T, sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) =
        G.mixedPayoff p (pure t)) := by
  have hclosed_dual : IsAscendingUnionClosed G.dual.rowWinDownFamily := by
    rwa [G.dual_rowWinDownFamily]
  obtain ⟨v', q_opt, hl', hu', hq_opt, hbr⟩ :=
    minimax_attainment_of_ascendingUnionClosed_rowWinDown G.dual hclosed_dual
  have hl : G.lowerValue = 1 - v' := by
    have h := G.dual_upperValue
    rw [hu'] at h
    linarith
  have hu : G.upperValue = 1 - v' := by
    have h := G.dual_lowerValue
    rw [hl'] at h
    linarith
  refine ⟨1 - v', q_opt, hl, hu, ?_, ?_⟩
  · intro p
    have h := hq_opt p
    rw [G.dual_mixedPayoff] at h
    linarith
  · intro p
    obtain ⟨t, ht⟩ := hbr p
    refine ⟨t, le_antisymm ?_ ?_⟩
    · exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩ ⟨pure t, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      dsimp only
      have hle :
          G.dual.mixedPayoff q p ≤ sSup (Set.range fun q' : PMF T ↦ G.dual.mixedPayoff q' p) :=
        le_csSup ⟨1, by rintro _ ⟨q', rfl⟩; exact G.dual.mixedPayoff_le_one q' p⟩ ⟨q, rfl⟩
      rw [ht, G.dual_mixedPayoff, G.dual_mixedPayoff] at hle
      linarith

/-- **Dual theorem for countable games**: if $S$ and $T$ are nonempty and countable and
$\mathcal{B}^2_{\mathrm{down}}(G)$ is ascending-union closed, then $G$ satisfies the minimax
property. -/
theorem minimax_of_ascendingUnionClosed_colLoseDown {S T : Type*}
    [Nonempty S] [Nonempty T] [Countable S] [Countable T] (G : Game S T)
    (hclosed : IsAscendingUnionClosed G.colLoseDownFamily) :
    G.HasMinimaxProperty := by
  have hclosed_dual : IsAscendingUnionClosed G.dual.rowWinDownFamily := by
    rwa [G.dual_rowWinDownFamily]
  exact G.hasMinimaxProperty_dual_iff.mp
    (minimax_of_ascendingUnionClosed_rowWinDown G.dual hclosed_dual)

end Theorem22

/-! ### 4. Equivalence with LNG-freeness for finite row-win sets (Prop. 2.9, Cor. 2.10 & 2.12) -/

section Proposition29

private lemma infinite_of_strictMono_chain {T : Type*} (A : ℕ → Set T)
    (hstrict : ∀ n : ℕ, A n ⊂ A (n + 1)) : (⋃ n : ℕ, A n).Infinite := by
  intro hfin
  have hcard : ∀ n : ℕ, n ≤ (A n).ncard := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt := Set.ncard_lt_ncard (hstrict n) (hfin.subset (Set.subset_iUnion A (n + 1)))
      omega
  have hle := Set.ncard_le_ncard (Set.subset_iUnion A (hfin.toFinset.card + 1)) hfin
  have hcard_u : (⋃ n : ℕ, A n).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have := hcard (hfin.toFinset.card + 1)
  omega

/-- When all row-win sets $B_s$ ($s \in S$) are finite, ascending-union closure of
$\mathcal{B}^1_{\mathrm{down}}(G)$, absence of countable strictly ascending chains in
$\mathcal{B}^1_{\mathrm{down}}(G)$, and LNG-freeness of $G$ are equivalent. -/
theorem ascendingUnionClosed_rowWinDown_tfae {S T : Type*} (G : Game S T)
    (hfin : ∀ s : S, (G.rowWinSet s).Finite) :
    List.TFAE [
      IsAscendingUnionClosed G.rowWinDownFamily,
      ¬ ∃ A : ℕ → Set T, (∀ n : ℕ, A n ∈ G.rowWinDownFamily) ∧ (∀ n : ℕ, A n ⊂ A (n + 1)),
      G.IsLNGFree
    ] := by
  classical
  tfae_have 1 → 2 := by
    rintro hclosed ⟨A, hmem, hstrict⟩
    have hunion : (⋃ n : ℕ, A n) ∈ G.rowWinDownFamily := hclosed A hmem hstrict
    rw [G.mem_rowWinDownFamily_iff] at hunion
    obtain ⟨s, hs⟩ := hunion
    exact infinite_of_strictMono_chain A hstrict ((hfin s).subset hs)
  tfae_have 2 → 3 := by
    intro hno
    rw [G.isLNGFree_iff_not_exists_seq]
    rintro ⟨s, t, hst⟩
    refine hno ⟨fun n ↦ {x : T | ∃ k ≤ n, t k = x}, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [G.mem_rowWinDownFamily_iff]
      refine ⟨s n, ?_⟩
      rintro x ⟨k, hk, rfl⟩
      rw [G.mem_rowWinSet_iff, hst n k, ite_eq_left_iff]
      exact fun hnk ↦ False.elim (hnk hk)
    · refine ⟨fun x ⟨k, hk, hkx⟩ ↦ ⟨k, hk.trans (Nat.le_succ n), hkx⟩, fun hrev ↦ ?_⟩
      obtain ⟨k, hk, hkt⟩ := hrev ⟨n + 1, le_rfl, rfl⟩
      have h1 := hst k (n + 1)
      have h2 := hst k k
      rw [← hkt, h2] at h1
      simp only [le_refl, ↓reduceIte, not_le.mpr (Nat.lt_succ_of_le hk)] at h1
      exact absurd h1 (by decide)
  tfae_have 3 → 1 := by
    intro hLNG A hmem hstrict
    by_contra _
    have hinf : (⋃ n : ℕ, A n).Infinite := infinite_of_strictMono_chain A hstrict
    have hmono : ∀ {m n : ℕ}, m ≤ n → A m ⊆ A n := by
      intro m n hmn
      induction hmn with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact ih.trans (hstrict _).1
    let Step : ℕ → Type _ := fun k ↦
      { p : (Fin (k + 1) → T) × (Fin (k + 1) → S) //
        (∀ i : Fin (k + 1), p.1 i ∈ ⋃ n : ℕ, A n) ∧
        (∀ i j : Fin (k + 1), j ≤ i → G.payoff (p.2 i) (p.1 j) = 1) ∧
        (∀ i j : Fin (k + 1), i < j → G.payoff (p.2 i) (p.1 j) = 0) }
    have h0_ex : ∃ t₀ ∈ A 1, t₀ ∉ A 0 := Set.exists_of_ssubset (hstrict 0)
    let t₀ : T := Classical.choose h0_ex
    have ht₀A1 : t₀ ∈ A 1 := (Classical.choose_spec h0_ex).1
    have hs₀_ex : ∃ s₀ : S, A 1 ⊆ G.rowWinSet s₀ := (G.mem_rowWinDownFamily_iff _).mp (hmem 1)
    let s₀ : S := Classical.choose hs₀_ex
    have hs₀ : A 1 ⊆ G.rowWinSet s₀ := Classical.choose_spec hs₀_ex
    let step0 : Step 0 :=
      ⟨(fun _ ↦ t₀, fun _ ↦ s₀),
        fun _ ↦ Set.mem_iUnion.mpr ⟨1, ht₀A1⟩,
        fun i j _ ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hi0 hj0
          exact hs₀ ht₀A1,
        fun i j hij ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hi0 hj0
          exact False.elim (lt_irrefl 0 hij)⟩
    have hsucc : ∀ k : ℕ, ∀ st : Step k,
        { st' : Step (k + 1) // ∀ i : Fin (k + 1),
          st'.1.1 i.castSucc = st.1.1 i ∧ st'.1.2 i.castSucc = st.1.2 i } := by
      intro k ⟨⟨ts, ss⟩, hU, hwin, hlose⟩
      let U : Set T := ⋃ i : Fin (k + 1), G.rowWinSet (ss i)
      have hU_fin : U.Finite := Set.finite_iUnion fun i ↦ hfin (ss i)
      have hdiff_ne : ((⋃ n : ℕ, A n) \ U).Nonempty := (hinf.sdiff hU_fin).nonempty
      let t_new : T := Classical.choose hdiff_ne
      have ht_new_union : t_new ∈ ⋃ n : ℕ, A n := (Classical.choose_spec hdiff_ne).1
      have ht_new_notU : t_new ∉ U := (Classical.choose_spec hdiff_ne).2
      let ts' : Fin (k + 2) → T := Fin.snoc ts t_new
      have hts'_U : ∀ j : Fin (k + 2), ts' j ∈ ⋃ n : ℕ, A n := by
        intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simpa [ts'] using ht_new_union
        · simpa [ts'] using hU j₀
      let idx : Fin (k + 2) → ℕ := fun j ↦ Classical.choose (Set.mem_iUnion.mp (hts'_U j))
      have hidx : ∀ j : Fin (k + 2), ts' j ∈ A (idx j) :=
        fun j ↦ Classical.choose_spec (Set.mem_iUnion.mp (hts'_U j))
      let N : ℕ := Finset.univ.sup idx
      have hts'_AN : ∀ j : Fin (k + 2), ts' j ∈ A N :=
        fun j ↦ hmono (Finset.le_sup (Finset.mem_univ j)) (hidx j)
      have hs_new_ex : ∃ s_new : S, A N ⊆ G.rowWinSet s_new :=
        (G.mem_rowWinDownFamily_iff _).mp (hmem N)
      let s_new : S := Classical.choose hs_new_ex
      have hs_new : A N ⊆ G.rowWinSet s_new := Classical.choose_spec hs_new_ex
      let ss' : Fin (k + 2) → S := Fin.snoc ss s_new
      refine ⟨⟨(ts', ss'), hts'_U, ?_, ?_⟩, fun i ↦ ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · intro _
          simp only [ss', Fin.snoc_last]
          exact hs_new (hts'_AN j)
        · refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
          · intro hij
            exfalso
            exact not_lt_of_ge hij (Fin.castSucc_lt_last i₀)
          · simp only [ss', ts', Fin.snoc_castSucc]
            exact hwin i₀ j₀ (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · intro hij
          exfalso
          exact not_lt_of_ge (Fin.le_last j) hij
        · refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
          · intro _
            simp only [ss', ts', Fin.snoc_castSucc, Fin.snoc_last]
            have hnotMem : t_new ∉ G.rowWinSet (ss i₀) :=
              fun hm ↦ ht_new_notU (Set.mem_iUnion.mpr ⟨i₀, hm⟩)
            rw [G.mem_rowWinSet_iff] at hnotMem
            rcases h : G.payoff (ss i₀) t_new with ⟨val, hlt⟩
            interval_cases val
            · rfl
            · exact absurd h hnotMem
          · simp only [ss', ts', Fin.snoc_castSucc]
            exact hlose i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)
      · simp only [ts', ss', Fin.snoc_castSucc, and_self]
    let seq : ∀ k : ℕ, Step k := Nat.rec step0 (fun k st ↦ (hsucc k st).1)
    have hagree : ∀ (k m : ℕ) (hm : m ≤ k),
        (seq k).1.1 ⟨m, Nat.lt_succ_of_le hm⟩ = (seq m).1.1 (Fin.last m) ∧
        (seq k).1.2 ⟨m, Nat.lt_succ_of_le hm⟩ = (seq m).1.2 (Fin.last m) := by
      intro k
      induction k with
      | zero =>
        intro m hm
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro m hm
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact ⟨rfl, rfl⟩
        · have hm_le : m ≤ k := Nat.lt_succ_iff.mp hlt
          let mFin : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
          have hcast : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (k + 2)) = Fin.castSucc mFin := rfl
          rw [hcast]
          have hstep_eq := (hsucc k (seq k)).2 mFin
          exact ⟨hstep_eq.1.trans (ih m hm_le).1, hstep_eq.2.trans (ih m hm_le).2⟩
    rw [G.isLNGFree_iff_not_exists_seq] at hLNG
    refine hLNG ⟨fun i ↦ (seq i).1.2 (Fin.last i), fun j ↦ (seq j).1.1 (Fin.last j), ?_⟩
    intro i j
    dsimp only
    let k := max i j
    have hi : i ≤ k := le_max_left i j
    have hj : j ≤ k := le_max_right i j
    rw [← (hagree k i hi).2, ← (hagree k j hj).1]
    split_ifs with hji
    · exact (seq k).2.2.1 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ hji
    · exact (seq k).2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ (not_le.mp hji)
  tfae_finish

private lemma sInf_mixedPayoff_eq_zero_of_finite_rowWinSet {S T : Type*}
    [Infinite T] (G : Game S T) (hfin : ∀ s : S, (G.rowWinSet s).Finite) (p : PMF S) :
    sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = 0 := by
  classical
  have hbdd : BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩
  refine le_antisymm ?_
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hsum : HasSum (fun s : S ↦ (p s).toReal) 1 := by
    rw [← pmf_tsum_toReal p]
    exact (pmf_summable_toReal p).hasSum
  have hev : ∀ᶠ A : Finset S in atTop, ∑ s ∈ A, (p s).toReal ∈ Set.Ioo (1 - ε / 2) 2 :=
    hsum.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨A, hA_mem⟩ := hev.exists
  have hA_gt : 1 - ε / 2 < ∑ s ∈ A, (p s).toReal := hA_mem.1
  let U : Finset T := A.biUnion fun s ↦ (hfin s).toFinset
  have hU_inf : ((U : Set T)ᶜ).Infinite := U.finite_toSet.infinite_compl
  obtain ⟨t₀, ht₀U⟩ := hU_inf.nonempty
  have ht₀_not : ∀ s ∈ A, G.payoff s t₀ ≠ 1 := by
    intro s hs hpay
    apply ht₀U
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨s, hs, (hfin s).mem_toFinset.mpr hpay⟩
  have hsum_compl :
      (∑' s : S, if s ∈ A then 0 else (p s).toReal) = 1 - ∑ s ∈ A, (p s).toReal := by
    have hsplit :
        (∑' s : S, if s ∈ A then (p s).toReal else 0) +
          (∑' s : S, if s ∈ A then 0 else (p s).toReal) = ∑' s : S, (p s).toReal := by
      rw [← Summable.tsum_add]
      · refine tsum_congr fun s ↦ ?_
        split_ifs <;> ring
      · exact (pmf_summable_toReal p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
      · exact (pmf_summable_toReal p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
    have hfin_eq : (∑' s : S, if s ∈ A then (p s).toReal else 0) = ∑ s ∈ A, (p s).toReal := by
      rw [tsum_eq_sum (s := A)]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ite_eq_left_iff]
        exact fun hns ↦ False.elim (hns hs)
      · intro s hs
        rw [ite_eq_right_iff]
        exact fun hys ↦ False.elim (hs hys)
    rw [hfin_eq, pmf_tsum_toReal] at hsplit
    linarith
  have hle_t₀ : G.mixedPayoff p (pure t₀) ≤ 1 - ∑ s ∈ A, (p s).toReal := by
    rw [G.mixedPayoff_pure_right, ← hsum_compl]
    have hpay_le : ∀ s : S, ((G.payoff s t₀).val : ℝ) ≤ 1 := fun s ↦ by
      exact_mod_cast Nat.lt_succ_iff.mp (G.payoff s t₀).2
    refine ((pmf_summable_toReal p).of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hpay_le s))).tsum_le_tsum
      (fun s ↦ ?_)
      ((pmf_summable_toReal p).of_nonneg_of_le
        (fun s ↦ by split_ifs <;> positivity)
        (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]))
    by_cases hs : s ∈ A
    · have h0 : (G.payoff s t₀).val = 0 := by
        rcases h : G.payoff s t₀ with ⟨val, hlt⟩
        interval_cases val
        · rfl
        · exact absurd h (ht₀_not s hs)
      simp [hs, h0]
    · simp only [hs, ↓reduceIte]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hpay_le s)
  exact (csInf_le hbdd ⟨pure t₀, rfl⟩).trans (hle_t₀.trans (by linarith))

/-- Whenever all row-win sets $B_s$ ($s \in S$) are finite and player 2 has infinitely many
pure strategies, the lower value $\underline{v}(G)$ equals $0$. -/
theorem lowerValue_eq_zero_of_finite_rowWinSet {S T : Type*}
    [Nonempty S] [Infinite T] (G : Game S T) (hfin : ∀ s : S, (G.rowWinSet s).Finite) :
    G.lowerValue = 0 := by
  rw [Game.lowerValue_def]
  simp_rw [sInf_mixedPayoff_eq_zero_of_finite_rowWinSet G hfin]
  have hrange : (Set.range fun _ : PMF S ↦ (0 : ℝ)) = {0} := by
    ext x
    simp only [Set.mem_range, exists_const, Set.mem_singleton_iff]
    exact eq_comm
  rw [hrange, csSup_singleton]

/-- Let $G = (S, T, \pi)$ be a win-lose game with $S$ nonempty countable and $T$ countably
infinite such that all row-win sets $B_s$ ($s \in S$) are finite and $G$ is LNG-free. Then $G$
satisfies the minimax property with value $0$, every $\mathbf{p} \in \Delta(S)$ satisfies
$\inf_{\mathbf{q} \in \Delta(T)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) = 0$, and every
$\mathbf{q} \in \Delta(T)$ admits a pure best response $s \in S$ achieving
$\sup_{\mathbf{p} \in \Delta(S)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$. -/
theorem minimax_eq_zero_of_finite_rowWinSet {S T : Type*}
    [Nonempty S] [Countable S] [Countable T] [Infinite T] (G : Game S T)
    (hfin : ∀ s : S, (G.rowWinSet s).Finite) (hLNG : G.IsLNGFree) :
    G.lowerValue = 0 ∧ G.upperValue = 0 ∧ G.HasMinimaxProperty ∧
      (∀ p : PMF S, sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = 0) ∧
      (∀ q : PMF T, ∃ s : S,
        sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) = G.mixedPayoff (pure s) q) := by
  have hclosed : IsAscendingUnionClosed G.rowWinDownFamily := by
    have htfae := ascendingUnionClosed_rowWinDown_tfae G hfin
    exact (htfae.out 1 3).mpr hLNG
  obtain ⟨_, _, hl, hu, _, hbest⟩ :=
    minimax_attainment_of_ascendingUnionClosed_rowWinDown G hclosed
  have hinf0 : ∀ p : PMF S, sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = 0 :=
    sInf_mixedPayoff_eq_zero_of_finite_rowWinSet G hfin
  have hl0 : G.lowerValue = 0 := lowerValue_eq_zero_of_finite_rowWinSet G hfin
  have hu0 : G.upperValue = 0 := by
    rw [hu, ← hl, hl0]
  have hmin : G.HasMinimaxProperty := by
    rw [Game.hasMinimaxProperty_def, hl0, hu0]
  exact ⟨hl0, hu0, hmin, hinf0, hbest⟩

/-- Let $G = (S, T, \pi)$ be a win-lose game with $S$ countably infinite and $T$ nonempty
countable such that all column-loss sets $B_t$ ($t \in T$) are finite and $G$ is LNG-free. Then
$G$ satisfies the minimax property with value $1$, every $\mathbf{q} \in \Delta(T)$ satisfies
$\sup_{\mathbf{p} \in \Delta(S)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) = 1$, and every
$\mathbf{p} \in \Delta(S)$ admits a pure best response $t \in T$ achieving
$\inf_{\mathbf{q} \in \Delta(T)} \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$. -/
theorem minimax_eq_one_of_finite_colLoseSet {S T : Type*}
    [Countable S] [Infinite S] [Nonempty T] [Countable T] (G : Game S T)
    (hfin : ∀ t : T, (G.colLoseSet t).Finite) (hLNG : G.IsLNGFree) :
    G.lowerValue = 1 ∧ G.upperValue = 1 ∧ G.HasMinimaxProperty ∧
      (∀ q : PMF T, sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) = 1) ∧
      (∀ p : PMF S, ∃ t : T,
        sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) = G.mixedPayoff p (pure t)) := by
  have hfin_dual : ∀ t : T, (G.dual.rowWinSet t).Finite := by
    intro t
    rw [G.dual_rowWinSet]
    exact hfin t
  obtain ⟨hl_d, hu_d, hmin_d, hinf_d, hbest_d⟩ :=
    minimax_eq_zero_of_finite_rowWinSet G.dual hfin_dual (G.isLNGFree_dual_iff.mpr hLNG)
  have hl1 : G.lowerValue = 1 := by
    have h := G.dual_upperValue
    rw [hu_d] at h
    linarith
  have hu1 : G.upperValue = 1 := by
    have h := G.dual_lowerValue
    rw [hl_d] at h
    linarith
  have hmin : G.HasMinimaxProperty := G.hasMinimaxProperty_dual_iff.mp hmin_d
  refine ⟨hl1, hu1, hmin, fun q ↦ ?_, fun p ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      exact G.mixedPayoff_le_one p q
    · have hq0 := hinf_d q
      by_contra hlt
      push Not at hlt
      set m := sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)
      have hle : 1 - m ≤ sInf (Set.range fun p : PMF S ↦ G.dual.mixedPayoff q p) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨p, rfl⟩
        dsimp only
        rw [G.dual_mixedPayoff]
        have hp_le : G.mixedPayoff p q ≤ m :=
          le_csSup ⟨1, by rintro _ ⟨p', rfl⟩; exact G.mixedPayoff_le_one p' q⟩ ⟨p, rfl⟩
        linarith
      rw [hq0] at hle
      linarith
  · obtain ⟨t, ht⟩ := hbest_d p
    refine ⟨t, le_antisymm ?_ ?_⟩
    · exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩ ⟨pure t, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q, rfl⟩
      dsimp only
      have hle :
          G.dual.mixedPayoff q p ≤ sSup (Set.range fun q' : PMF T ↦ G.dual.mixedPayoff q' p) :=
        le_csSup ⟨1, by rintro _ ⟨q', rfl⟩; exact G.dual.mixedPayoff_le_one q' p⟩ ⟨q, rfl⟩
      rw [ht, G.dual_mixedPayoff, G.dual_mixedPayoff] at hle
      linarith

end Proposition29

end WinLoseGame.Arxiv231019314
