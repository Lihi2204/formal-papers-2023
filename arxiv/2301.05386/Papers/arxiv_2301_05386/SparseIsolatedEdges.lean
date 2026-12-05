module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05386.Appendix
public import Papers.arxiv_2301_05386.Foundations
public import Papers.arxiv_2301_05386.GeneralBounds

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeProcess
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Isolated-Edge Moments and Sparse-Regime Helpers for Robust Domination

This module formalizes the probabilistic, analytic, graph-theoretic, and isolated-edge moment
estimates supporting Section 3 (, Theorem 2) of Ghurumuruhan Ganesan,
*Robust Domination in Random Graphs* (`arXiv:2301.05386`):

1. **Basic analytic, Chebyshev, and binomial edge-count helpers**:
   - Non-diagonal unordered pair finset `nonDiagSym2Finset n` with membership and cardinality
     `n.choose 2`.
   - Probability complement identity `measureReal_compl_of_prob`, `L²` Chebyshev inequality
     `measureReal_abs_sub_integral_ge_le_variance_div_sq`, and binomial law
     `hasLaw_edgeSet_ncard_binomialRandom` for `G.edgeSet.ncard` under `G(V, p)`.
   - Exponential lower bound `one_sub_pow_ge_exp_sub`, logarithmic decay `tendsto_log_sq_div_self`,
     edge-count divergence `tendsto_mul_choose_two_atTop`, isomorphism invariance
     `dominationNumber_congr`, and induced-subgraph bound `sdiff_dominationNumber_le_comap_add`.
2. **Isolated-edge first and second moment bounds on `G \ H`** (–
   ):
   - First-moment lower bound `prob_mem_isolatedEdgeFinset_sdiff_ge`:
     `p * (1 - p) ^ (2 * n - 4) ≤ ℙ(e ∈ isolatedEdgeFinset (G \ H))`.
   - Off-diagonal second-moment upper bound `prob_mem_isolatedEdgeFinset_sdiff_inter_le`:
     `ℙ(e₁, e₂ ∈ isolatedEdgeFinset (G \ H)) ≤ p ^ 2 * (1 - p) ^ (4 * (n - H.maxDegree - 3))`.
   - Second-moment lower-tail bound `isolatedEdgeFinset_sdiff_second_moment_lower`.

## Main declarations

- `Papers.arxiv_2301_05386.nonDiagSym2Finset`,
  `Papers.arxiv_2301_05386.nonDiagSym2Finset_def`,
  `Papers.arxiv_2301_05386.mem_nonDiagSym2Finset_iff`,
  `Papers.arxiv_2301_05386.card_nonDiagSym2Finset`
- `Papers.arxiv_2301_05386.measureReal_compl_of_prob`
- `Papers.arxiv_2301_05386.measureReal_abs_sub_integral_ge_le_variance_div_sq`
- `Papers.arxiv_2301_05386.hasLaw_edgeSet_ncard_binomialRandom`
- `Papers.arxiv_2301_05386.one_sub_pow_ge_exp_sub`
- `Papers.arxiv_2301_05386.tendsto_log_sq_div_self`
- `Papers.arxiv_2301_05386.tendsto_mul_choose_two_atTop`
- `Papers.arxiv_2301_05386.dominationNumber_congr`
- `Papers.arxiv_2301_05386.sdiff_dominationNumber_le_comap_add`
- `Papers.arxiv_2301_05386.prob_mem_isolatedEdgeFinset_sdiff_ge`
- `Papers.arxiv_2301_05386.prob_mem_isolatedEdgeFinset_sdiff_inter_le`
- `Papers.arxiv_2301_05386.isolatedEdgeFinset_sdiff_second_moment_lower`

## Source correspondence

- `rob_dom_rev2.tex` (`arXiv:2301.05386`), Section 3
  (, lines 596–726):
  - Eq.: `prob_mem_isolatedEdgeFinset_sdiff_ge`.
  - Eqs.,,,:
    `prob_mem_isolatedEdgeFinset_sdiff_inter_le`, `isolatedEdgeFinset_sdiff_second_moment_lower`.

## Formalization Notes

See `README.md#formalization-notes` for the missing `1 / ε^2` factor in Eq.
incorporated into `isolatedEdgeFinset_sdiff_second_moment_lower`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 1. Basic analytic, Chebyshev, and binomial edge-count helpers -/

section Helpers

/-- The finset of all non-diagonal unordered pairs `{u, v}` (`u ≠ v`) in `Sym2 (Fin n)`. -/
def nonDiagSym2Finset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e ↦ ¬ e.IsDiag

/-- Definitional unfolding of `nonDiagSym2Finset`. -/
theorem nonDiagSym2Finset_def (n : ℕ) :
    nonDiagSym2Finset n = Finset.univ.filter fun e ↦ ¬ e.IsDiag := rfl

/-- Membership characterization for `nonDiagSym2Finset n`. -/
@[simp]
theorem mem_nonDiagSym2Finset_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ nonDiagSym2Finset n ↔ ¬ e.IsDiag := by
  classical
  simp [nonDiagSym2Finset_def]

/-- The cardinality of `nonDiagSym2Finset n` equals `n.choose 2`. -/
@[simp]
theorem card_nonDiagSym2Finset (n : ℕ) : (nonDiagSym2Finset n).card = n.choose 2 := by
  classical
  rw [nonDiagSym2Finset_def,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 (Fin n))).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun _ ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- For a probability measure `μ` and a measurable event `s`, the real probability of the
complement `sᶜ` equals `1 - μ.real s`. -/
theorem measureReal_compl_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  have hsum := measureReal_add_measureReal_compl (μ := μ) hs
  rw [probReal_univ] at hsum
  linarith

/-- **Chebyshev's inequality** in `Measure.real` form for an `L²` random variable `Z` under a
probability measure `P` and deviation threshold `t > 0`. -/
theorem measureReal_abs_sub_integral_ge_le_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |Z ω - ∫ x, Z x ∂P|} ≤ ProbabilityTheory.variance Z P / t ^ 2 := by
  set m : ℝ := ∫ x, Z x ∂P
  let Y : Ω → ℝ := fun ω ↦ (Z ω - m) ^ 2
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) P := hZ.integrable_sq
  have heq : Y = fun ω ↦ Z ω ^ 2 - (2 * m) * Z ω + m ^ 2 := funext fun ω ↦ by dsimp [Y]; ring
  have hY_int : Integrable Y P := by
    rw [heq]; exact (hZ_sq.sub (hZ_int.const_mul (2 * m))).add (integrable_const _)
  have hint_Y : ∫ ω, Y ω ∂P = ProbabilityTheory.variance Z P := by
    have hsub_int : Integrable (fun ω ↦ Z ω ^ 2 - (2 * m) * Z ω) P :=
      hZ_sq.sub (hZ_int.const_mul (2 * m))
    calc ∫ ω, Y ω ∂P
        = ∫ ω, (Z ω ^ 2 - (2 * m) * Z ω) + m ^ 2 ∂P := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp [Y]; ring
      _ = (∫ ω, (Z ω ^ 2 - (2 * m) * Z ω) ∂P) + ∫ _ω : Ω, m ^ 2 ∂P :=
          integral_add hsub_int (integrable_const _)
      _ = ((∫ ω, Z ω ^ 2 ∂P) - ∫ ω, (2 * m) * Z ω ∂P) + m ^ 2 := by
          rw [integral_sub hZ_sq (hZ_int.const_mul (2 * m)), integral_const,
            probReal_univ, one_smul]
      _ = (∫ ω, Z ω ^ 2 ∂P) - m ^ 2 := by
          rw [integral_const_mul]; dsimp only [m]; ring
      _ = ProbabilityTheory.variance Z P := (ProbabilityTheory.variance_eq_sub hZ).symm
  have hsub : {ω | t ≤ |Z ω - m|} ⊆ {ω | t ^ 2 ≤ Y ω} := fun ω (hω : t ≤ |Z ω - m|) ↦ by
    dsimp only [Set.mem_ofPred_eq, Y]
    calc t ^ 2 ≤ |Z ω - m| ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ht, abs_abs])
      _ = (Z ω - m) ^ 2 := sq_abs _
  have hm :=
    mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun _ ↦ sq_nonneg _) hY_int (t ^ 2)
  rw [hint_Y] at hm
  calc P.real {ω | t ≤ |Z ω - m|}
      ≤ P.real {ω | t ^ 2 ≤ Y ω} := measureReal_mono hsub
    _ ≤ ProbabilityTheory.variance Z P / t ^ 2 := (le_div_iff₀' (sq_pos_of_pos ht)).mpr hm

/-- Under `G(V, p)` on a finite vertex type `V`, the edge count `G.edgeSet.ncard` has binomial law
`Bin((Fintype.card V).choose 2, p)`. -/
theorem hasLaw_edgeSet_ncard_binomialRandom (V : Type*) [Fintype V] (p : unitInterval) :
    ProbabilityTheory.HasLaw (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
      Bin((Fintype.card V).choose 2, p) G(V, p) := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_singleton fun m ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.map _ G(V, p)) {m}),
    ← ENNReal.ofReal_toReal (measure_ne_top (Bin((Fintype.card V).choose 2, p)) {m})]
  congr 1
  change (Measure.map (fun G : SimpleGraph V ↦ G.edgeSet.ncard) G(V, p)).real {m} =
    (Bin((Fintype.card V).choose 2, p)).real {m}
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m),
    ProbabilityTheory.binomial_real_singleton]
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet.ncard) ⁻¹' {m} =
      {G : SimpleGraph V | G.edgeSet.ncard = m} := rfl
  rw [hpre, SimpleGraph.binomialRandom_real_edgeSet_ncard_eq p m]
  split_ifs with hm
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]

/-- Elementary lower bound `exp (-m * p / (1 - p)) ≤ (1 - p) ^ m` for `0 ≤ p < 1` and `m : ℕ`. -/
theorem one_sub_pow_ge_exp_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    Real.exp (-(m : ℝ) * p / (1 - p)) ≤ (1 - p) ^ m := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p]
  refine Real.exp_le_exp.mpr ?_
  have hlog : -(p / (1 - p)) ≤ Real.log (1 - p) := by linarith [neg_log_one_sub_le_div hp0 hp1]
  calc -(m : ℝ) * p / (1 - p)
      = (m : ℝ) * (-(p / (1 - p))) := by ring
    _ ≤ (m : ℝ) * Real.log (1 - p) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
    _ = Real.log (1 - p) * (m : ℝ) := mul_comm _ _

/-- Asymptotic decay `(Real.log n) ^ 2 / n → 0` as `n → ∞`. -/
theorem tendsto_log_sq_div_self :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  exact h1.comp tendsto_natCast_atTop_atTop

/-- If `n ^ 2 * p(n) → ∞`, then the expected edge count `p(n) * n.choose 2` also tends to `∞`. -/
theorem tendsto_mul_choose_two_atTop {p : ℕ → unitInterval}
    (hn2p : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose 2 : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ (hn2p.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
  have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) two_ne_zero,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num; nlinarith
  calc (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (p n : ℝ))
      = (p n : ℝ) * ((n : ℝ) ^ 2 / 4) := by ring
    _ ≤ (p n : ℝ) * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hchoose_ge (p n).2.1

/-- Graph isomorphisms preserve `SimpleGraph.dominationNumber`. -/
theorem dominationNumber_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) :
    G₁.dominationNumber = G₂.dominationNumber := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G₂.exists_isDominatingSet_card_eq_dominationNumber
    have hdom : G₁.IsDominatingSet
        ((S.map φ.symm.toRelEmbedding.toEmbedding : Finset V) : Set V) := by
      intro v hv
      have hφv : φ v ∉ S := fun h ↦ hv (Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨φ v, h, by simp⟩))
      obtain ⟨w, hwS, hadj⟩ := hS (φ v) hφv
      exact ⟨φ.symm w, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w, hwS, rfl⟩),
        φ.map_rel_iff.mp (by simpa using hadj)⟩
    exact (G₁.dominationNumber_le_of_isDominatingSet hdom).trans (by simp [hcard])
  · obtain ⟨S, hS, hcard⟩ := G₁.exists_isDominatingSet_card_eq_dominationNumber
    have hdom : G₂.IsDominatingSet
        ((S.map φ.toRelEmbedding.toEmbedding : Finset W) : Set W) := by
      intro w hw
      have hφw : φ.symm w ∉ S := fun h ↦ hw (Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨φ.symm w, h, by simp⟩))
      obtain ⟨v, hvS, hadj⟩ := hS (φ.symm w) hφw
      exact ⟨φ v, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hvS, rfl⟩),
        φ.symm.map_rel_iff.mp (by simpa using hadj)⟩
    exact (G₂.dominationNumber_le_of_isDominatingSet hdom).trans (by simp [hcard])

/-- Restricting `G \ H` to a vertex subset `Q` indexed by `e : Fin Q.card ≃ Q` bounds
`γ(G \ H)` by `γ((G \ H)|_Q) + |V \ Q|`. -/
theorem sdiff_dominationNumber_le_comap_add {n : ℕ}
    (G H : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (e : Fin Q.card ≃ Q) :
    (G \ H).dominationNumber ≤
      (G.comap (Subtype.val ∘ e) \ H.comap (Subtype.val ∘ e)).dominationNumber +
        (Finset.univ \ Q).card := by
  classical
  let φ : (G.comap (Subtype.val ∘ e) \ H.comap (Subtype.val ∘ e)) ≃g
      ((G \ H).induce (Q : Set (Fin n))) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have h1 := dominationNumber_le_dominationNumber_induce_add (G \ H) Q
  rwa [dominationNumber_congr φ.symm] at h1

end Helpers

/-! ### 2. Isolated-edge first and second moment bounds on `G \ H` -/

section IsolatedEdgeMoments

private def edgeIsoNbr {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (a b : Fin n) :
    Finset (Sym2 (Fin n)) :=
  (((Finset.univ \ ({a, b} : Finset (Fin n))).image fun w ↦ s(a, w)) ∪
    ((Finset.univ \ ({a, b} : Finset (Fin n))).image fun w ↦ s(b, w))).filter
    fun f ↦ f ∉ H.edgeSet

private lemma edgeIsoNbr_not_diag {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (a b : Fin n) {f : Sym2 (Fin n)} (hf : f ∈ edgeIsoNbr H a b) : ¬ f.IsDiag := by
  have hf' := (Finset.mem_filter.mp hf).1
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf'
  rcases hf' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])
  · exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])

private lemma self_notMem_edgeIsoNbr {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (a b : Fin n) : s(a, b) ∉ edgeIsoNbr H a b := by
  intro hm
  have hm' := (Finset.mem_filter.mp hm).1
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hm'
  rcases hm' with ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩
  · have hwU := (Finset.mem_sdiff.mp hw).2
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hwU (by simp [h])
  · have hwU := (Finset.mem_sdiff.mp hw).2
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hwU (by simp [h])

private lemma card_edgeIsoNbr_le {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {a b : Fin n} (hab : a ≠ b) :
    (edgeIsoNbr H a b).card ≤ 2 * n - 4 := by
  let Nu := Finset.univ \ ({a, b} : Finset (Fin n))
  have hNu : Nu.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hab]
  have hn2 : 2 ≤ n := by
    have hlt : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    rw [Fintype.card_fin] at hlt; omega
  calc (edgeIsoNbr H a b).card
      ≤ ((Nu.image fun w ↦ s(a, w)) ∪ (Nu.image fun w ↦ s(b, w))).card :=
        Finset.card_filter_le _ _
    _ ≤ (Nu.image fun w ↦ s(a, w)).card + (Nu.image fun w ↦ s(b, w)).card :=
        Finset.card_union_le _ _
    _ ≤ Nu.card + Nu.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * n - 4 := by omega

private lemma not_H_adj_card_ge {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (x : Fin n) (S : Finset (Fin n)) :
    S.card - H.maxDegree ≤ (S.filter fun w ↦ ¬ H.Adj x w).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun w ↦ H.Adj x w)
  have hsub : S.filter (fun w ↦ H.Adj x w) ⊆ H.neighborFinset x := fun w hw ↦
    (H.mem_neighborFinset x w).mpr (Finset.mem_filter.mp hw).2
  have hdeg : (S.filter fun w ↦ H.Adj x w).card ≤ H.maxDegree :=
    (Finset.card_le_card hsub).trans ((H.card_neighborFinset_eq_degree x).le.trans
      (H.degree_le_maxDegree x))
  omega

private lemma card_edgeIsoNbr_ge {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {a b : Fin n} (hab : a ≠ b) :
    2 * (n - 2 - H.maxDegree) ≤ (edgeIsoNbr H a b).card := by
  classical
  let Nu := Finset.univ \ ({a, b} : Finset (Fin n))
  let Ea := (Nu.filter fun w ↦ ¬ H.Adj a w).image fun w ↦ s(a, w)
  let Eb := (Nu.filter fun w ↦ ¬ H.Adj b w).image fun w ↦ s(b, w)
  have hsub : Ea ∪ Eb ⊆ edgeIsoNbr H a b := by
    intro f hf
    rcases Finset.mem_union.mp hf with hfa | hfb
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hfa
      obtain ⟨hwNu, hnot⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwNu, rfl⟩), hnot⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hfb
      obtain ⟨hwNu, hnot⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwNu, rfl⟩), hnot⟩
  have hdisj : Disjoint Ea Eb := Finset.disjoint_left.mpr fun f hfa hfb ↦ by
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hfa
    obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp hfb
    have hw₁U : w₁ ∉ ({a, b} : Finset (Fin n)) :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁).1).2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hab h.symm
    · exact hw₁U (by simp [h.symm])
  have hstar : ∀ (x : Fin n) (S : Finset (Fin n)), (S.image fun w ↦ s(x, w)).card = S.card :=
    fun x S ↦ Finset.card_image_of_injOn fun _ _ _ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hNu : Nu.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hab]
  have ha : n - 2 - H.maxDegree ≤ Ea.card := by
    rw [hstar]; exact hNu ▸ not_H_adj_card_ge H a Nu
  have hb : n - 2 - H.maxDegree ≤ Eb.card := by
    rw [hstar]; exact hNu ▸ not_H_adj_card_ge H b Nu
  have hun : (Ea ∪ Eb).card = Ea.card + Eb.card := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  omega

private lemma mem_isolatedEdgeFinset_sdiff_iff_cylinder {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {a b : Fin n} (hab : a ≠ b) (habH : s(a, b) ∉ H.edgeSet)
    (G : SimpleGraph (Fin n)) [DecidableRel (G \ H).Adj] :
    s(a, b) ∈ isolatedEdgeFinset (G \ H) ↔
      SimpleGraph.fromEdgeSet {s(a, b)} ≤ G ∧
        Disjoint (SimpleGraph.fromEdgeSet (edgeIsoNbr H a b : Set (Sym2 (Fin n)))).edgeSet
          G.edgeSet := by
  have hH₁ : (SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = {s(a, b)} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun f hf ↦ by
      rw [Set.mem_singleton_iff.mp hf]; exact Sym2.mk_isDiag_iff.not.mpr hab).sdiff_eq_left
  have hH₂ : (SimpleGraph.fromEdgeSet (edgeIsoNbr H a b : Set (Sym2 (Fin n)))).edgeSet =
      (edgeIsoNbr H a b : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun f hf ↦
      edgeIsoNbr_not_diag H a b (Finset.mem_coe.mp hf)).sdiff_eq_left
  simp only [mk_mem_isolatedEdgeFinset, SimpleGraph.sdiff_adj, SimpleGraph.mem_edgeSet,
    ← SimpleGraph.edgeSet_subset_edgeSet, hH₁, hH₂, Set.singleton_subset_iff,
    Set.disjoint_left, Finset.mem_coe]
  refine ⟨fun ⟨⟨habG, _⟩, hda, hdb⟩ ↦ ⟨habG, fun f hf hfG ↦ ?_⟩,
    fun ⟨habG, hdisj⟩ ↦ ⟨⟨habG, habH⟩, ?_, ?_⟩⟩
  · obtain ⟨hfU, hfH⟩ := Finset.mem_filter.mp hf
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hfU
    rcases hfU with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hwb : w ≠ b := fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])
      exact hwb (Finset.card_le_one.mp
        (by rw [(G \ H).card_neighborFinset_eq_degree a, hda]) w
        ((G \ H).mem_neighborFinset a w |>.mpr ((SimpleGraph.sdiff_adj G H a w).mpr ⟨hfG, hfH⟩))
        b ((G \ H).mem_neighborFinset a b |>.mpr
          ((SimpleGraph.sdiff_adj G H a b).mpr ⟨habG, habH⟩)))
    · have hwa : w ≠ a := fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])
      exact hwa (Finset.card_le_one.mp
        (by rw [(G \ H).card_neighborFinset_eq_degree b, hdb]) w
        ((G \ H).mem_neighborFinset b w |>.mpr ((SimpleGraph.sdiff_adj G H b w).mpr ⟨hfG, hfH⟩))
        a ((G \ H).mem_neighborFinset b a |>.mpr
          ((SimpleGraph.sdiff_adj G H b a).mpr ⟨habG.symm, fun h ↦ habH h.symm⟩)))
  · have hnb : (G \ H).neighborFinset a = {b} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.sdiff_adj]
      refine ⟨fun ⟨hawG, hawH⟩ ↦ ?_, fun h ↦ h ▸ ⟨habG, habH⟩⟩
      by_contra hwb
      have hwU : w ∉ ({a, b} : Finset (Fin n)) := by simp [(G.ne_of_adj hawG).symm, hwb]
      exact hdisj (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩, rfl⟩), hawH⟩)
        hawG
    rw [← (G \ H).card_neighborFinset_eq_degree a, hnb, Finset.card_singleton]
  · have hnb : (G \ H).neighborFinset b = {a} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, SimpleGraph.sdiff_adj]
      refine ⟨fun ⟨hbwG, hbwH⟩ ↦ ?_, fun h ↦ h ▸ ⟨habG.symm, fun h' ↦ habH h'.symm⟩⟩
      by_contra hwa
      have hwU : w ∉ ({a, b} : Finset (Fin n)) := by simp [hwa, (G.ne_of_adj hbwG).symm]
      exact hdisj (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩, rfl⟩), hbwH⟩)
        hbwG
    rw [← (G \ H).card_neighborFinset_eq_degree b, hnb, Finset.card_singleton]

/-- Number of isolated edges of a simple graph `G` on `Fin n`. -/
noncomputable def isolatedEdgeCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ ∀ w ∈ e, ∀ z : Fin n, G.Adj w z → z ∈ e}.ncard

/-- `isolatedEdgeCard G` equals `(isolatedEdgeFinset G).card` for any decidable adjacency. -/
lemma isolatedEdgeCard_eq_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    isolatedEdgeCard G = (isolatedEdgeFinset G).card := by
  classical
  have hset :
      {e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ ∀ w ∈ e, ∀ z : Fin n, G.Adj w z → z ∈ e} =
      (isolatedEdgeFinset G : Set (Sym2 (Fin n))) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_isolatedEdgeFinset]
    refine and_congr_right fun he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    have hdeg_iff : ∀ a b : Fin n, G.Adj a b →
        ((∀ z, G.Adj a z → z = a ∨ z = b) ↔ G.degree a = 1) := fun a b hab ↦ by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
      refine ⟨fun hall ↦ ⟨b, ?_⟩, fun ⟨z₀, hz₀⟩ z haz ↦ ?_⟩
      · ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun haz ↦ (hall z haz).resolve_left (G.ne_of_adj haz).symm, fun h ↦ h ▸ hab⟩
      · have hb_mem : b ∈ ({z₀} : Finset (Fin n)) := hz₀ ▸ (G.mem_neighborFinset a b).mpr hab
        have hz_mem : z ∈ ({z₀} : Finset (Fin n)) := hz₀ ▸ (G.mem_neighborFinset a z).mpr haz
        rw [Finset.mem_singleton] at hb_mem hz_mem
        exact Or.inr (hz_mem.trans hb_mem.symm)
    exact ⟨fun ⟨hu, hv⟩ ↦
        ⟨(hdeg_iff u v he).mp hu, (hdeg_iff v u he.symm).mp (fun z haz ↦ (hv z haz).symm)⟩,
      fun ⟨hu, hv⟩ ↦
        ⟨(hdeg_iff u v he).mpr hu, fun z haz ↦ ((hdeg_iff v u he.symm).mpr hv z haz).symm⟩⟩
  rw [isolatedEdgeCard, hset, Set.ncard_coe_finset]

private def isIsoEdgeSdiff {n : ℕ} (G H : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  e ∈ (G \ H).edgeSet ∧ ∀ w ∈ e, ∀ z : Fin n, (G \ H).Adj w z → z ∈ e

private lemma isIsoEdgeSdiff_iff_mem_isolatedEdgeFinset {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel (G \ H).Adj] (e : Sym2 (Fin n)) :
    isIsoEdgeSdiff G H e ↔ e ∈ isolatedEdgeFinset (G \ H) := by
  rw [mem_isolatedEdgeFinset]
  refine and_congr_right fun he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  have hdeg_iff : ∀ a b : Fin n, (G \ H).Adj a b →
      ((∀ z, (G \ H).Adj a z → z = a ∨ z = b) ↔ (G \ H).degree a = 1) := fun a b hab ↦ by
    rw [← (G \ H).card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨fun hall ↦ ⟨b, ?_⟩, fun ⟨z₀, hz₀⟩ z haz ↦ ?_⟩
    · ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun haz ↦ (hall z haz).resolve_left ((G \ H).ne_of_adj haz).symm, fun h ↦ h ▸ hab⟩
    · have hb_mem : b ∈ ({z₀} : Finset (Fin n)) := hz₀ ▸ ((G \ H).mem_neighborFinset a b).mpr hab
      have hz_mem : z ∈ ({z₀} : Finset (Fin n)) := hz₀ ▸ ((G \ H).mem_neighborFinset a z).mpr haz
      rw [Finset.mem_singleton] at hb_mem hz_mem
      exact Or.inr (hz_mem.trans hb_mem.symm)
  exact ⟨fun ⟨hu, hv⟩ ↦
      ⟨(hdeg_iff u v he).mp hu, (hdeg_iff v u he.symm).mp (fun z haz ↦ (hv z haz).symm)⟩,
    fun ⟨hu, hv⟩ ↦
      ⟨(hdeg_iff u v he).mpr hu, fun z haz ↦ ((hdeg_iff v u he.symm).mpr hv z haz).symm⟩⟩

private lemma prob_mk_isIsoEdgeSdiff {n : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {a b : Fin n} (hab : a ≠ b)
    (habH : s(a, b) ∉ H.edgeSet) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H s(a, b)} =
      (p : ℝ) * (1 - (p : ℝ)) ^ (edgeIsoNbr H a b).card := by
  classical
  have hset :
      {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H s(a, b)} =
      {G : SimpleGraph (Fin n) | SimpleGraph.fromEdgeSet {s(a, b)} ≤ G ∧
        Disjoint (SimpleGraph.fromEdgeSet (edgeIsoNbr H a b : Set (Sym2 (Fin n)))).edgeSet
          G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, isIsoEdgeSdiff_iff_mem_isolatedEdgeFinset]
    exact mem_isolatedEdgeFinset_sdiff_iff_cylinder H hab habH G
  have hH₁ : (SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = {s(a, b)} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun f hf ↦ by
      rw [Set.mem_singleton_iff.mp hf]; exact Sym2.mk_isDiag_iff.not.mpr hab).sdiff_eq_left
  have hH₂ : (SimpleGraph.fromEdgeSet (edgeIsoNbr H a b : Set (Sym2 (Fin n)))).edgeSet =
      (edgeIsoNbr H a b : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun f hf ↦
      edgeIsoNbr_not_diag H a b (Finset.mem_coe.mp hf)).sdiff_eq_left
  rw [hset, SimpleGraph.binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
    (by rw [hH₁, hH₂, Set.disjoint_singleton_left]; exact self_notMem_edgeIsoNbr H a b),
    hH₁, Set.ncard_singleton, hH₂, Set.ncard_coe_finset, pow_one]

private lemma setOf_isolatedEdgeFinset_sdiff_inter_eq_empty {n : ℕ} (H : SimpleGraph (Fin n))
    {u₁ v₁ u₂ v₂ : Fin n} (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hshare : u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂) :
    {G : SimpleGraph (Fin n) |
      isIsoEdgeSdiff G H s(u₁, v₁) ∧ isIsoEdgeSdiff G H s(u₂, v₂)} = ∅ := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h₁ h₂
  have hcase : ∀ a b c : Fin n, s(a, b) ≠ s(a, c) →
      isIsoEdgeSdiff G H s(a, b) → isIsoEdgeSdiff G H s(a, c) → False := by
    intro a b c hne' ⟨_, ha₁⟩ ⟨hac, _⟩
    have hc_mem : c ∈ s(a, b) := ha₁ a (Sym2.mem_mk_left a b) c hac
    rcases Sym2.mem_iff.mp hc_mem with rfl | rfl
    · exact (G \ H).ne_of_adj hac rfl
    · exact hne' rfl
  rcases hshare with rfl | rfl | rfl | rfl
  · exact hcase u₁ v₁ v₂ hne h₁ h₂
  · exact hcase u₁ v₁ u₂ (by simpa [Sym2.eq_swap] using hne) h₁ (by simpa [Sym2.eq_swap] using h₂)
  · exact hcase v₁ u₁ v₂ (by simpa [Sym2.eq_swap] using hne) (by simpa [Sym2.eq_swap] using h₁) h₂
  · exact hcase v₁ u₁ u₂ (by simpa [Sym2.eq_swap] using hne)
      (by simpa [Sym2.eq_swap] using h₁) (by simpa [Sym2.eq_swap] using h₂)

private lemma prob_isIsoEdgeSdiff_inter_le_union {n : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {u₁ v₁ u₂ v₂ : Fin n}
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hu₁u₂ : u₁ ≠ u₂) (hu₁v₂ : u₁ ≠ v₂) (hv₁u₂ : v₁ ≠ u₂) (hv₁v₂ : v₁ ≠ v₂)
    (he₁H : s(u₁, v₁) ∉ H.edgeSet) (he₂H : s(u₂, v₂) ∉ H.edgeSet) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H s(u₁, v₁) ∧ isIsoEdgeSdiff G H s(u₂, v₂)} ≤
      (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card := by
  classical
  let H₁ : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(u₁, v₁), s(u₂, v₂)}
  let H₂ : SimpleGraph (Fin n) :=
    SimpleGraph.fromEdgeSet
      (((edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂ : Finset _) : Set (Sym2 (Fin n))))
  have hH₁ : H₁.edgeSet = {s(u₁, v₁), s(u₂, v₂)} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun f hf ↦ by
      rcases hf with rfl | rfl
      · exact Sym2.mk_isDiag_iff.not.mpr huv₁
      · exact Sym2.mk_isDiag_iff.not.mpr huv₂).sdiff_eq_left
  have hH₂ : H₂.edgeSet =
      ((edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂ : Finset _) : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun f hf ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hf) with hf₁ | hf₂
      · exact edgeIsoNbr_not_diag H u₁ v₁ hf₁
      · exact edgeIsoNbr_not_diag H u₂ v₂ hf₂).sdiff_eq_left
  have hnot12 : ∀ f ∈ edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂,
      f ≠ s(u₁, v₁) ∧ f ≠ s(u₂, v₂) := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf₁ | hf₂
    · have hf' := (Finset.mem_filter.mp hf₁).1
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf'
      rcases hf' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hwU := (Finset.mem_sdiff.mp hw).2
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hwU
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
      · have hwU := (Finset.mem_sdiff.mp hw).2
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hwU
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
    · have hf' := (Finset.mem_filter.mp hf₂).1
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf'
      rcases hf' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hwU := (Finset.mem_sdiff.mp hw).2
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hwU
      · have hwU := (Finset.mem_sdiff.mp hw).2
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hwU
  have hdisj : Disjoint H₁.edgeSet H₂.edgeSet := by
    rw [hH₁, hH₂, Set.disjoint_left]
    intro f hf₁ hf₂
    have h12 := hnot12 f (Finset.mem_coe.mp hf₂)
    rcases hf₁ with rfl | rfl
    · exact h12.1 rfl
    · exact h12.2 rfl
  have hsub :
      {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H s(u₁, v₁) ∧ isIsoEdgeSdiff G H s(u₂, v₂)} ⊆
      {G : SimpleGraph (Fin n) | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} := by
    intro G hG
    rw [Set.mem_ofPred_eq] at hG ⊢
    have h1' := (isIsoEdgeSdiff_iff_mem_isolatedEdgeFinset G H _).mp hG.1
    have h2' := (isIsoEdgeSdiff_iff_mem_isolatedEdgeFinset G H _).mp hG.2
    have hc₁ := (mem_isolatedEdgeFinset_sdiff_iff_cylinder H huv₁ he₁H G).mp h1'
    have hc₂ := (mem_isolatedEdgeFinset_sdiff_iff_cylinder H huv₂ he₂H G).mp h2'
    refine ⟨?_, ?_⟩
    · rw [← SimpleGraph.edgeSet_subset_edgeSet, hH₁]
      intro f hf
      rcases hf with rfl | rfl
      · exact (SimpleGraph.edgeSet_mono hc₁.1) (by simp [SimpleGraph.edgeSet_fromEdgeSet, huv₁])
      · exact (SimpleGraph.edgeSet_mono hc₂.1) (by simp [SimpleGraph.edgeSet_fromEdgeSet, huv₂])
    · rw [hH₂, Set.disjoint_left]
      intro f hf hfG
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hf) with hf₁ | hf₂
      · exact Set.disjoint_left.mp hc₁.2
          (by simp [SimpleGraph.edgeSet_fromEdgeSet, edgeIsoNbr_not_diag H u₁ v₁ hf₁, hf₁]) hfG
      · exact Set.disjoint_left.mp hc₂.2
          (by simp [SimpleGraph.edgeSet_fromEdgeSet, edgeIsoNbr_not_diag H u₂ v₂ hf₂, hf₂]) hfG
  calc (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H s(u₁, v₁) ∧ isIsoEdgeSdiff G H s(u₂, v₂)}
      ≤ (G(Fin n, p)).real {G : SimpleGraph (Fin n) | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} :=
        measureReal_mono hsub
    _ = (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card := by
        rw [SimpleGraph.binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _)
          hdisj, hH₁, Set.ncard_pair hne, hH₂, Set.ncard_coe_finset]

private lemma prob_isIsoEdgeSdiff_ge {n : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) {e : Sym2 (Fin n)}
    (he_diag : ¬ e.IsDiag) (heH : e ∉ H.edgeSet) :
    (p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4) ≤
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H e} := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he_diag
  rw [prob_mk_isIsoEdgeSdiff p H huv heH]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1) (card_edgeIsoNbr_le H huv))
    p.2.1

private lemma card_edgeIsoNbr_inter_le {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {u₁ v₁ u₂ v₂ : Fin n} (hu₁u₂ : u₁ ≠ u₂) (hu₁v₂ : u₁ ≠ v₂) (hv₁u₂ : v₁ ≠ u₂) (hv₁v₂ : v₁ ≠ v₂) :
    (edgeIsoNbr H u₁ v₁ ∩ edgeIsoNbr H u₂ v₂).card ≤ 4 := by
  let Cross : Finset (Sym2 (Fin n)) := {s(u₁, u₂), s(u₁, v₂), s(v₁, u₂), s(v₁, v₂)}
  have hsubC : edgeIsoNbr H u₁ v₁ ∩ edgeIsoNbr H u₂ v₂ ⊆ Cross := by
    intro f hf
    obtain ⟨hf₁, hf₂⟩ := Finset.mem_inter.mp hf
    have hf₁' := (Finset.mem_filter.mp hf₁).1
    have hf₂' := (Finset.mem_filter.mp hf₂).1
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf₁' hf₂'
    rcases hf₁' with ⟨w₁, _, rfl⟩ | ⟨w₁, _, rfl⟩
    · rcases hf₂' with ⟨w₂, _, heq⟩ | ⟨w₂, _, heq⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hu₁u₂
        · simp [Cross]
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hu₁v₂
        · simp [Cross]
    · rcases hf₂' with ⟨w₂, _, heq⟩ | ⟨w₂, _, heq⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hv₁u₂
        · simp [Cross]
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hv₁v₂
        · simp [Cross]
  have h1 := Finset.card_insert_le s(u₁, u₂) {s(u₁, v₂), s(v₁, u₂), s(v₁, v₂)}
  have h2 := Finset.card_insert_le s(u₁, v₂) {s(v₁, u₂), s(v₁, v₂)}
  have h3 := Finset.card_insert_le s(v₁, u₂) {s(v₁, v₂)}
  have h4 : ({s(v₁, v₂)} : Finset (Sym2 (Fin n))).card = 1 := Finset.card_singleton _
  have hle := Finset.card_le_card hsubC
  dsimp only [Cross] at hle; omega

private lemma prob_mem_isIsoEdgeSdiff_inter_le_mul_exp {n : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) {e₁ e₂ : Sym2 (Fin n)} (hne : e₁ ≠ e₂)
    (he₁_diag : ¬ e₁.IsDiag) (he₂_diag : ¬ e₂.IsDiag)
    (he₁H : e₁ ∉ H.edgeSet) (he₂H : e₂ ∉ H.edgeSet) (hp1 : (p : ℝ) < 1) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H e₁ ∧ isIsoEdgeSdiff G H e₂} ≤
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H e₁} *
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H e₂} *
        Real.exp (4 * (p : ℝ) / (1 - (p : ℝ))) := by
  classical
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have huv₁ : u₁ ≠ v₁ := Sym2.mk_isDiag_iff.not.mp he₁_diag
  have huv₂ : u₂ ≠ v₂ := Sym2.mk_isDiag_iff.not.mp he₂_diag
  by_cases hshare : u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂
  · rw [setOf_isolatedEdgeFinset_sdiff_inter_eq_empty H hne hshare, measureReal_empty]
    exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (Real.exp_pos _).le
  · push Not at hshare
    rcases hshare with ⟨hu₁u₂, hu₁v₂, hv₁u₂, hv₁v₂⟩
    have hinter_card := card_edgeIsoNbr_inter_le H hu₁u₂ hu₁v₂ hv₁u₂ hv₁v₂
    have hsum_card : (edgeIsoNbr H u₁ v₁).card + (edgeIsoNbr H u₂ v₂).card ≤
        (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card + 4 := by
      have := Finset.card_union_add_card_inter (edgeIsoNbr H u₁ v₁) (edgeIsoNbr H u₂ v₂)
      omega
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hpow_le : (1 - (p : ℝ)) ^ (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card ≤
        (1 - (p : ℝ)) ^ ((edgeIsoNbr H u₁ v₁).card + (edgeIsoNbr H u₂ v₂).card) *
          Real.exp (4 * (p : ℝ) / (1 - (p : ℝ))) := by
      have h1 : (1 - (p : ℝ)) ^ (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card * (1 - (p : ℝ)) ^ 4 ≤
          (1 - (p : ℝ)) ^ ((edgeIsoNbr H u₁ v₁).card + (edgeIsoNbr H u₂ v₂).card) := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one h1p_pos.le (sub_le_self _ p.2.1) hsum_card
      have h2 : Real.exp (-((4 : ℕ) : ℝ) * (p : ℝ) / (1 - (p : ℝ))) ≤ (1 - (p : ℝ)) ^ 4 :=
        one_sub_pow_ge_exp_sub p.2.1 hp1 4
      have h3 := mul_le_mul_of_nonneg_left h2
        (pow_nonneg h1p_pos.le (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card)
      have h4 := mul_le_mul_of_nonneg_right (h3.trans h1)
        (Real.exp_pos (4 * (p : ℝ) / (1 - (p : ℝ)))).le
      push_cast at h4
      rwa [mul_assoc, ← Real.exp_add, show -(4 : ℝ) * (p : ℝ) / (1 - (p : ℝ)) +
        4 * (p : ℝ) / (1 - (p : ℝ)) = 0 by ring, Real.exp_zero, mul_one] at h4
    rw [prob_mk_isIsoEdgeSdiff p H huv₁ he₁H, prob_mk_isIsoEdgeSdiff p H huv₂ he₂H]
    calc (G(Fin n, p)).real
          {G : SimpleGraph (Fin n) |
            isIsoEdgeSdiff G H s(u₁, v₁) ∧ isIsoEdgeSdiff G H s(u₂, v₂)}
        ≤ (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (edgeIsoNbr H u₁ v₁ ∪ edgeIsoNbr H u₂ v₂).card :=
          prob_isIsoEdgeSdiff_inter_le_union p H hne huv₁ huv₂ hu₁u₂ hu₁v₂ hv₁u₂ hv₁v₂
            he₁H he₂H
      _ ≤ (p : ℝ) ^ 2 *
            ((1 - (p : ℝ)) ^ ((edgeIsoNbr H u₁ v₁).card + (edgeIsoNbr H u₂ v₂).card) *
              Real.exp (4 * (p : ℝ) / (1 - (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
      _ = ((p : ℝ) * (1 - (p : ℝ)) ^ (edgeIsoNbr H u₁ v₁).card) *
            ((p : ℝ) * (1 - (p : ℝ)) ^ (edgeIsoNbr H u₂ v₂).card) *
            Real.exp (4 * (p : ℝ) / (1 - (p : ℝ))) := by rw [pow_add]; ring

private lemma isolatedEdgeCard_sdiff_eq_sum_indicator {n : ℕ}
    (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin n)) :
    (isolatedEdgeCard (G \ H) : ℝ) =
      ∑ e ∈ nonDiagSym2Finset n,
        {G' : SimpleGraph (Fin n) | e ∉ H.edgeSet ∧ isIsoEdgeSdiff G' H e}.indicator 1 G := by
  classical
  rw [isolatedEdgeCard_eq_card]
  have hfilt : isolatedEdgeFinset (G \ H) =
      (nonDiagSym2Finset n).filter fun e ↦ e ∉ H.edgeSet ∧ isIsoEdgeSdiff G H e := by
    ext e
    simp only [← isIsoEdgeSdiff_iff_mem_isolatedEdgeFinset, Finset.mem_filter,
      mem_nonDiagSym2Finset_iff]
    refine ⟨fun h ↦ ⟨(G \ H).not_isDiag_of_mem_edgeSet h.1, ?_, h⟩, fun h ↦ h.2.2⟩
    have he := h.1
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj] at he ⊢
    exact he.2
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [Set.indicator_apply, Set.mem_ofPred_eq]

private lemma integral_isolatedEdgeCard_sdiff_ge {r₀ lam ε : ℝ}
    (hr₀0 : 0 < r₀) (hlam : 0 ≤ lam) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ δ ≤ ε / 4 ∧ ∀ (n : ℕ) (p : unitInterval)
      (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      N₀ ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
      |(n : ℝ) * (p : ℝ) - lam| ≤ δ →
      ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - ε) ≤
        ∫ G : SimpleGraph (Fin n), (isolatedEdgeCard (G \ H) : ℝ) ∂G(Fin n, p) := by
  classical
  let δ : ℝ := min (ε / 4) (1 / 32)
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ :=
    exists_nat_gt (max (max (2 * (lam + 1)) 8) (4 * (lam + 1) ^ 2 / δ))
  refine ⟨δ, max N₁ 4, hδ0, hδ_le, fun n p H _ hn hΔ hnp ↦ ?_⟩
  have hn_ge_N₁ : N₁ ≤ n := (le_max_left N₁ 4).trans hn
  have hn_ge4 : 4 ≤ n := (le_max_right N₁ 4).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (2 * (lam + 1) : ℝ) < (n : ℝ) :=
    (le_max_left _ _).trans_lt
      ((le_max_left _ _).trans_lt (hN₁.trans_le (Nat.cast_le.mpr hn_ge_N₁)))
  have hn_gt3 : 4 * (lam + 1) ^ 2 / δ < (n : ℝ) :=
    (le_max_right _ _).trans_lt (hN₁.trans_le (Nat.cast_le.mpr hn_ge_N₁))
  have hnp_ub : (n : ℝ) * (p : ℝ) ≤ lam + δ := by linarith [(abs_le.mp hnp).2]
  have hp_le_half : (p : ℝ) ≤ 1 / 2 :=
    le_of_mul_le_mul_left (by nlinarith : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) * (1 / 2)) hn_pos
  have h1p_ge_half : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  let E_H : Finset (Sym2 (Fin n)) := (nonDiagSym2Finset n).filter fun e ↦ e ∉ H.edgeSet
  have hsum_fn : (fun G : SimpleGraph (Fin n) ↦ (isolatedEdgeCard (G \ H) : ℝ)) =
      fun G ↦ ∑ e ∈ E_H, {G' : SimpleGraph (Fin n) | isIsoEdgeSdiff G' H e}.indicator 1 G := by
    ext G
    rw [isolatedEdgeCard_sdiff_eq_sum_indicator H G]
    dsimp only [E_H]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∉ H.edgeSet <;> simp [he, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hsum_fn, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ e ∈ E_H,
      (p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4) ≤
        ∫ G, {G' : SimpleGraph (Fin n) | isIsoEdgeSdiff G' H e}.indicator 1 G
          ∂G(Fin n, p) := fun e he ↦ by
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    have he' := Finset.mem_filter.mp he
    exact prob_isIsoEdgeSdiff_ge p H (mem_nonDiagSym2Finset_iff.mp he'.1) he'.2
  have hEH_card : ((n : ℝ) ^ 2 / 2) * (1 - r₀) ≤ (E_H.card : ℝ) := by
    have hsubH : H.edgeFinset ⊆ nonDiagSym2Finset n := fun e he ↦
      mem_nonDiagSym2Finset_iff.mpr (H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    have hdiff : E_H = nonDiagSym2Finset n \ H.edgeFinset := by
      ext e; simp [E_H, SimpleGraph.mem_edgeFinset]
    have hcard_eq : E_H.card = n.choose 2 - H.edgeFinset.card := by
      rw [hdiff, Finset.card_sdiff_of_subset hsubH, card_nonDiagSym2Finset]
    have hH_edges : 2 * H.edgeFinset.card ≤ n * H.maxDegree := by
      have hhs := H.sum_degrees_eq_twice_card_edges
      have hsum_le : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, H.maxDegree :=
        Finset.sum_le_sum fun v _ ↦ H.degree_le_maxDegree v
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
      omega
    have hH_cast : (H.edgeFinset.card : ℝ) ≤ (n : ℝ) * (H.maxDegree : ℝ) / 2 := by
      have : (2 : ℝ) * (H.edgeFinset.card : ℝ) ≤ (n : ℝ) * (H.maxDegree : ℝ) := by
        exact_mod_cast hH_edges
      linarith
    have hchoose_le : H.edgeFinset.card ≤ n.choose 2 :=
      (Finset.card_le_card hsubH).trans_eq (card_nonDiagSym2Finset n)
    have hchoose_cast : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) two_ne_zero,
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hcard_eq, Nat.cast_sub hchoose_le, hchoose_cast]
    nlinarith
  have hpow_ge : Real.exp (-2 * lam) * (1 - 3 * ε / 4) ≤ (1 - (p : ℝ)) ^ (2 * n - 4) := by
    have h1 : (1 - (p : ℝ)) ^ (2 * n) ≤ (1 - (p : ℝ)) ^ (2 * n - 4) :=
      pow_le_pow_of_le_one h1p_pos.le (sub_le_self _ p.2.1) (by omega : 2 * n - 4 ≤ 2 * n)
    have h2 : Real.exp (-((2 * n : ℕ) : ℝ) * (p : ℝ) / (1 - (p : ℝ))) ≤ (1 - (p : ℝ)) ^ (2 * n) :=
      one_sub_pow_ge_exp_sub p.2.1 (by linarith) (2 * n)
    have hquot : 2 * (n : ℝ) * (p : ℝ) / (1 - (p : ℝ)) ≤ (2 * lam + 2 * δ) / (1 - (p : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) h1p_pos.le
    have hgap : (2 * lam + 2 * δ) / (1 - (p : ℝ)) - (2 * lam + 2 * δ) ≤ δ := by
      have hdiv : (2 * lam + 2 * δ) / (1 - (p : ℝ)) - (2 * lam + 2 * δ) =
          (2 * lam + 2 * δ) * (p : ℝ) / (1 - (p : ℝ)) := by field_simp [h1p_pos.ne']; ring
      rw [hdiv]
      have hp_le_d : (p : ℝ) ≤ δ / (4 * (lam + 1)) := by
        have h1 : (p : ℝ) * (n : ℝ) ≤ lam + 1 := by linarith
        have h2 : 4 * (lam + 1) ^ 2 ≤ δ * (n : ℝ) := by linarith [(div_lt_iff₀ hδ0).mp hn_gt3]
        rw [le_div_iff₀ (by positivity)]
        have hmul : (n : ℝ) * ((p : ℝ) * (4 * (lam + 1))) ≤ (n : ℝ) * δ := by
          calc (n : ℝ) * ((p : ℝ) * (4 * (lam + 1)))
              = ((p : ℝ) * (n : ℝ)) * (4 * (lam + 1)) := by ring
            _ ≤ (lam + 1) * (4 * (lam + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (n : ℝ) * δ := by nlinarith
        exact le_of_mul_le_mul_left hmul hn_pos
      have hnum2 : (2 * lam + 2 * δ) * (p : ℝ) ≤ δ / 2 := by
        calc (2 * lam + 2 * δ) * (p : ℝ)
            ≤ (2 * (lam + 1)) * (δ / (4 * (lam + 1))) :=
              mul_le_mul (by linarith) hp_le_d p.2.1 (by positivity)
          _ = δ / 2 := by field_simp [(by linarith : (lam + 1 : ℝ) ≠ 0)]; ring
      calc (2 * lam + 2 * δ) * (p : ℝ) / (1 - (p : ℝ))
          ≤ (δ / 2) / (1 / 2) := div_le_div₀ (by positivity) hnum2 (by norm_num) h1p_ge_half
        _ = δ := by ring
    have hexp_diff : -2 * lam - 3 * ε / 4 ≤ -((2 * n : ℕ) : ℝ) * (p : ℝ) / (1 - (p : ℝ)) := by
      push_cast
      have hneg1 : -(2 * (n : ℝ)) * (p : ℝ) / (1 - (p : ℝ)) =
          -(2 * (n : ℝ) * (p : ℝ) / (1 - (p : ℝ))) := by ring
      linarith
    have hexp_prod : Real.exp (-2 * lam) * (1 - 3 * ε / 4) ≤
        Real.exp (-((2 * n : ℕ) : ℝ) * (p : ℝ) / (1 - (p : ℝ))) := by
      calc Real.exp (-2 * lam) * (1 - 3 * ε / 4)
          ≤ Real.exp (-2 * lam) * Real.exp (-3 * ε / 4) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-3 * ε / 4)])
              (Real.exp_pos _).le
        _ = Real.exp (-2 * lam + (-3 * ε / 4)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-((2 * n : ℕ) : ℝ) * (p : ℝ) / (1 - (p : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
    exact hexp_prod.trans (h2.trans h1)
  have hsum_ge :
      (E_H.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4)) ≤
        ∑ e ∈ E_H, ∫ G, {G' : SimpleGraph (Fin n) | isIsoEdgeSdiff G' H e}.indicator 1 G
          ∂G(Fin n, p) := by
    calc (E_H.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4))
        = ∑ _e ∈ E_H, (p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ E_H,
            ∫ G, {G' : SimpleGraph (Fin n) | isIsoEdgeSdiff G' H e}.indicator 1 G
              ∂G(Fin n, p) := Finset.sum_le_sum hterm
  have hprod_ge :
      ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - ε) ≤
        (E_H.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4)) := by
    have h1 : ((n : ℝ) ^ 2 / 2 * (1 - r₀)) * ((p : ℝ) * (Real.exp (-2 * lam) * (1 - 3 * ε / 4))) ≤
        (E_H.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4)) :=
      mul_le_mul hEH_card (mul_le_mul_of_nonneg_left hpow_ge p.2.1)
        (mul_nonneg p.2.1 (mul_nonneg (Real.exp_pos _).le (by linarith)))
        (Nat.cast_nonneg _)
    have hcoeff : (1 : ℝ) - r₀ - ε ≤ (1 - r₀) * (1 - 3 * ε / 4) := by
      linarith [mul_pos hr₀0 hε0]
    have hpre_nonneg : 0 ≤ ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) p.2.1) (by norm_num)) (Real.exp_pos _).le
    calc ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - ε)
        ≤ ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * ((1 - r₀) * (1 - 3 * ε / 4)) :=
          mul_le_mul_of_nonneg_left hcoeff hpre_nonneg
      _ = ((n : ℝ) ^ 2 / 2 * (1 - r₀)) * ((p : ℝ) * (Real.exp (-2 * lam) * (1 - 3 * ε / 4))) := by
          ring
      _ ≤ (E_H.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ (2 * n - 4)) := h1
  exact hprod_ge.trans hsum_ge

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hneg : 1 - u ≤ (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := le_inv_of_le_inv₀ (by linarith) hneg
  have hlin : (1 - u)⁻¹ ≤ 1 + 2 * u :=
    (inv_le_iff_one_le_mul₀ (by linarith)).mpr
      (by nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 1 - 2 * u)])
  exact hinv.trans hlin

private lemma isolatedEdge_variance_ratio_bound {r₀ lam ε δ₁ δ₂ : ℝ} {n : ℕ} {p : unitInterval}
    {v μY : ℝ} (hr₀0 : 0 < r₀) (hr₀_add : r₀ + 2 * ε < 1) (hlam : 0 ≤ lam) (hε0 : 0 < ε)
    (hδ₁0 : 0 < δ₁) (hδ₂_def : δ₂ = if lam = 0 then min δ₁ (1 / 32) else min δ₁ (min (1 / 32)
      ((Real.exp (4 * lam * r₀) - 1) / (32 * Real.exp (4 * lam * r₀)))))
    (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hn2p : 0 < (n : ℝ) ^ 2 * (p : ℝ))
    (hnp_ub : (n : ℝ) * (p : ℝ) ≤ lam + δ₂) (hn_gt2 : 8 * (lam + 1) ^ 2 / δ₂ < (n : ℝ))
    (h1p_pos : 0 < 1 - (p : ℝ)) (h1p_ge : (3 / 4 : ℝ) ≤ 1 - (p : ℝ))
    (hμY_ge : (Real.exp (-2 * lam) * (1 - r₀ - ε) / 2) * ((n : ℝ) ^ 2 * (p : ℝ)) ≤ μY)
    (hvar_le : v ≤ μY + μY ^ 2 * (Real.exp (4 * (p : ℝ) / (1 - (p : ℝ))) - 1)) :
    let c₀ : ℝ := Real.exp (-2 * lam) * (1 - r₀ - ε) / 2
    let C : ℝ := 4 / (ε ^ 2 * c₀) + 64 * (r₀ + 1) / (ε ^ 2 * c₀ ^ 2) + 1
    v / ((ε / 2) * μY) ^ 2 ≤
      C / ((n : ℝ) ^ 2 * (p : ℝ)) + (8 / ε ^ 2) * (Real.exp (4 * lam * r₀) - 1) := by
  intro c₀ C
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by norm_num)
  have hc₀_le1 : c₀ ≤ 1 := by
    dsimp only [c₀]
    have hexp1 : Real.exp (-2 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-2 * lam)]
  have hc₀_sq : c₀ ^ 2 ≤ 1 := by nlinarith
  have hμY_pos : 0 < μY := lt_of_lt_of_le (mul_pos hc₀_pos hn2p) hμY_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hδ₂0 : 0 < δ₂ := by
    rw [hδ₂_def]; split_ifs with h0
    · exact lt_min hδ₁0 (by norm_num)
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
      have hexp_gt1 : 1 < Real.exp (4 * lam * r₀) := Real.one_lt_exp_iff.mpr (by positivity)
      exact lt_min hδ₁0 (lt_min (by norm_num) (div_pos (sub_pos.mpr hexp_gt1) (by positivity)))
  have hδ₂_32 : δ₂ ≤ 1 / 32 := by
    rw [hδ₂_def]; split_ifs
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
  set u : ℝ := 4 * (p : ℝ) / (1 - (p : ℝ))
  set E_fac : ℝ := Real.exp u
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) p.2.1) h1p_pos.le
  have hu_le_8p : u ≤ 8 * (p : ℝ) := by
    calc 4 * (p : ℝ) / (1 - (p : ℝ))
        ≤ (4 * (p : ℝ)) / (3 / 4) :=
          div_le_div₀ (mul_nonneg (by norm_num) p.2.1) le_rfl (by norm_num) h1p_ge
      _ ≤ 8 * (p : ℝ) := by linarith [p.2.1]
  have hsplit : (μY + μY ^ 2 * (E_fac - 1)) / ((ε / 2) * μY) ^ 2 =
      4 / (ε ^ 2 * μY) + (4 / ε ^ 2) * (E_fac - 1) := by field_simp [hε0.ne', hμY_pos.ne']; ring
  have h1 : v / ((ε / 2) * μY) ^ 2 ≤ 4 / (ε ^ 2 * μY) + (4 / ε ^ 2) * (E_fac - 1) := by
    calc v / ((ε / 2) * μY) ^ 2
        ≤ (μY + μY ^ 2 * (E_fac - 1)) / ((ε / 2) * μY) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (by positivity)
      _ = 4 / (ε ^ 2 * μY) + (4 / ε ^ 2) * (E_fac - 1) := hsplit
  have hterm1 : 4 / (ε ^ 2 * μY) ≤ (4 / (ε ^ 2 * c₀)) / ((n : ℝ) ^ 2 * (p : ℝ)) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hμY_ge (sq_nonneg ε)
    dsimp only [c₀]
    linarith
  rcases hlam.eq_or_lt with hlam0 | hlam_pos
  · subst hlam0
    have hp_32 : (p : ℝ) ≤ 1 / 32 := by nlinarith [p.2.1]
    have hE_le : E_fac - 1 ≤ 16 * (p : ℝ) := by
      linarith [exp_le_one_add_two_mul hu_nn (by linarith : u ≤ 1 / 2)]
    have hp_inv : (p : ℝ) ≤ 1 / ((n : ℝ) ^ 2 * (p : ℝ)) := by
      rw [le_div_iff₀ hn2p]
      have hsq : (p : ℝ) * ((n : ℝ) ^ 2 * (p : ℝ)) = ((n : ℝ) * (p : ℝ)) ^ 2 := by ring
      nlinarith [mul_nonneg hn_pos.le p.2.1]
    have hterm2 : (4 / ε ^ 2) * (E_fac - 1) ≤
        (64 * (r₀ + 1) / (ε ^ 2 * c₀ ^ 2)) / ((n : ℝ) ^ 2 * (p : ℝ)) := by
      have hden : ε ^ 2 * c₀ ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
      calc (4 / ε ^ 2) * (E_fac - 1)
          ≤ (4 / ε ^ 2) * (16 * (1 / ((n : ℝ) ^ 2 * (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (hE_le.trans (mul_le_mul_of_nonneg_left hp_inv (by norm_num))) (by positivity)
        _ = (64 / ε ^ 2) / ((n : ℝ) ^ 2 * (p : ℝ)) := by ring
        _ ≤ (64 * (r₀ + 1) / (ε ^ 2 * c₀ ^ 2)) / ((n : ℝ) ^ 2 * (p : ℝ)) :=
            div_le_div_of_nonneg_right
              ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans
                (div_le_div_of_nonneg_right (by linarith) (by positivity))) hn2p.le
    simp only [mul_zero, zero_mul, Real.exp_zero, sub_self, add_zero]
    dsimp only [C]
    have hpos : 0 ≤ 1 / ((n : ℝ) ^ 2 * (p : ℝ)) := by positivity
    rw [add_div, add_div]
    linarith
  · have hexp_gt1 : 1 < Real.exp (4 * lam * r₀) := Real.one_lt_exp_iff.mpr (by positivity)
    have hδ₂_b2 : δ₂ ≤ (Real.exp (4 * lam * r₀) - 1) / (32 * Real.exp (4 * lam * r₀)) := by
      rw [hδ₂_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlam_pos.ne']
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hp_small : (p : ℝ) ≤ δ₂ / (2 * (lam + 1)) := by
      have h2 : 8 * (lam + 1) ^ 2 ≤ δ₂ * (n : ℝ) := by linarith [(div_lt_iff₀ hδ₂0).mp hn_gt2]
      rw [le_div_iff₀ (by positivity)]
      have hmul : (n : ℝ) * ((p : ℝ) * (2 * (lam + 1))) ≤ (n : ℝ) * δ₂ := by
        calc (n : ℝ) * ((p : ℝ) * (2 * (lam + 1)))
            = ((n : ℝ) * (p : ℝ)) * (2 * (lam + 1)) := by ring
          _ ≤ (lam + 1) * (2 * (lam + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (n : ℝ) * δ₂ := by nlinarith
      exact le_of_mul_le_mul_left hmul hn_pos
    have hp_half : (p : ℝ) ≤ δ₂ / 2 :=
      hp_small.trans (div_le_div_of_nonneg_left hδ₂0.le (by norm_num) (by linarith))
    have hE_le : E_fac - 1 ≤ 2 * (Real.exp (4 * lam * r₀) - 1) := by
      have hmul := (le_div_iff₀' (by positivity)).mp hδ₂_b2
      have h1' : E_fac - 1 ≤ 8 * δ₂ := by
        linarith [exp_le_one_add_two_mul hu_nn (by linarith : u ≤ 1 / 2)]
      calc E_fac - 1 ≤ 8 * δ₂ := h1'
        _ ≤ 8 * (Real.exp (4 * lam * r₀) * δ₂) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ₂0.le hexp_gt1.le) (by norm_num)
        _ ≤ 2 * (Real.exp (4 * lam * r₀) - 1) := by linarith
    have hterm2 : (4 / ε ^ 2) * (E_fac - 1) ≤ (8 / ε ^ 2) * (Real.exp (4 * lam * r₀) - 1) := by
      calc (4 / ε ^ 2) * (E_fac - 1)
          ≤ (4 / ε ^ 2) * (2 * (Real.exp (4 * lam * r₀) - 1)) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
        _ = (8 / ε ^ 2) * (Real.exp (4 * lam * r₀) - 1) := by ring
    dsimp only [C]
    have hpos : 0 ≤ (64 * (r₀ + 1) / (ε ^ 2 * c₀ ^ 2) + 1) / ((n : ℝ) ^ 2 * (p : ℝ)) := by
      positivity
    rw [add_div] at hpos
    rw [add_div, add_div]
    linarith

/-- Second-moment lower-tail bound for isolated edges of `G \ H`. -/
theorem isolatedEdgeFinset_sdiff_second_moment_lower {r₀ lam ε : ℝ}
    (hr₀0 : 0 < r₀) (hr₀_add : r₀ + 2 * ε < 1) (hlam : 0 ≤ lam) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (C δ : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < δ ∧ ∀ (n : ℕ) (p : unitInterval)
      (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      N₀ ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
      |(n : ℝ) * (p : ℝ) - lam| ≤ δ → 0 < (n : ℝ) ^ 2 * (p : ℝ) →
      1 - C / ((n : ℝ) ^ 2 * (p : ℝ)) - (8 / ε ^ 2) * (Real.exp (4 * lam * r₀) - 1) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε) ≤
            (isolatedEdgeCard (G \ H) : ℝ)} := by
  classical
  obtain ⟨δ₁, N₁, hδ₁0, hδ₁_le, hint_ge⟩ :=
    integral_isolatedEdgeCard_sdiff_ge hr₀0 hlam hε0 hε1
  let δ₂ : ℝ := if lam = 0 then min δ₁ (1 / 32) else min δ₁ (min (1 / 32)
    ((Real.exp (4 * lam * r₀) - 1) / (32 * Real.exp (4 * lam * r₀))))
  have hδ₂0 : 0 < δ₂ := by
    dsimp only [δ₂]
    split_ifs with h0
    · exact lt_min hδ₁0 (by norm_num)
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
      have hexp_gt1 : 1 < Real.exp (4 * lam * r₀) := Real.one_lt_exp_iff.mpr (by positivity)
      exact lt_min hδ₁0 (lt_min (by norm_num) (div_pos (sub_pos.mpr hexp_gt1) (by positivity)))
  have hδ₂_le : δ₂ ≤ δ₁ := by
    dsimp only [δ₂]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_left _ _
  obtain ⟨N₂, hN₂⟩ :=
    exists_nat_gt (max (max (8 * (lam + 1)) 16) (8 * (lam + 1) ^ 2 / δ₂))
  let c₀ : ℝ := Real.exp (-2 * lam) * (1 - r₀ - ε) / 2
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by norm_num)
  let C : ℝ := 4 / (ε ^ 2 * c₀) + 64 * (r₀ + 1) / (ε ^ 2 * c₀ ^ 2) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, δ₂, max N₁ (max N₂ 8), hC_pos, hδ₂0, fun n p H _ hn hΔ hnp hn2p ↦ ?_⟩
  have hn_ge_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_ge_N₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_ge8 : 8 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnp_le_δ₁ : |(n : ℝ) * (p : ℝ) - lam| ≤ δ₁ := hnp.trans hδ₂_le
  have hnp_ub : (n : ℝ) * (p : ℝ) ≤ lam + δ₂ := by linarith [(abs_le.mp hnp).2]
  have hn_gt1 : 8 * (lam + 1) < (n : ℝ) :=
    (le_max_left _ _).trans_lt
      ((le_max_left _ _).trans_lt (hN₂.trans_le (Nat.cast_le.mpr hn_ge_N₂)))
  have hn_gt2 : 8 * (lam + 1) ^ 2 / δ₂ < (n : ℝ) :=
    (le_max_right _ _).trans_lt (hN₂.trans_le (Nat.cast_le.mpr hn_ge_N₂))
  have hp_le_quarter : (p : ℝ) ≤ 1 / 4 :=
    le_of_mul_le_mul_left (by nlinarith : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) * (1 / 4)) hn_pos
  have h1p_ge : (3 / 4 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  let Y : SimpleGraph (Fin n) → ℝ := fun G ↦ (isolatedEdgeCard (G \ H) : ℝ)
  let μY : ℝ := ∫ G, Y G ∂G(Fin n, p)
  have hμY_ge : c₀ * ((n : ℝ) ^ 2 * (p : ℝ)) ≤ μY := by
    have h := hint_ge n p H hn_ge_N₁ hΔ hnp_le_δ₁
    dsimp only [c₀, μY, Y]
    linarith [show ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - ε) =
      (Real.exp (-2 * lam) * (1 - r₀ - ε) / 2) * ((n : ℝ) ^ 2 * (p : ℝ)) by ring]
  have hμY_pos : 0 < μY := lt_of_lt_of_le (mul_pos hc₀_pos hn2p) hμY_ge
  let E_H : Finset (Sym2 (Fin n)) := (nonDiagSym2Finset n).filter fun e ↦ e ∉ H.edgeSet
  let A : Sym2 (Fin n) → Set (SimpleGraph (Fin n)) := fun e ↦
    {G : SimpleGraph (Fin n) | isIsoEdgeSdiff G H e}
  have hY_sum : Y = fun G ↦ ∑ e ∈ E_H, (A e).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    dsimp only [E_H, A, Y]
    rw [isolatedEdgeCard_sdiff_eq_sum_indicator H G, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∉ H.edgeSet <;> simp [he, Set.indicator_apply, Set.mem_ofPred_eq]
  have hvar_eq : ProbabilityTheory.variance Y G(Fin n, p) =
      (∑ e ∈ E_H, (G(Fin n, p)).real (A e) * (1 - (G(Fin n, p)).real (A e))) +
        ∑ e₁ ∈ E_H, ∑ e₂ ∈ E_H with e₂ ≠ e₁,
          ((G(Fin n, p)).real (A e₁ ∩ A e₂) -
            (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂)) := by
    rw [hY_sum]
    convert ProbabilityTheory.variance_sum_indicator_one_eq (P := G(Fin n, p)) (A := A) E_H
      fun _ _ ↦ (Set.toFinite _).measurableSet
  have hμY_sum : μY = ∑ e ∈ E_H, (G(Fin n, p)).real (A e) := by
    dsimp only [μY]
    rw [hY_sum, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun e _ ↦ integral_indicator_one (Set.toFinite _).measurableSet
  have hdiag_le : (∑ e ∈ E_H, (G(Fin n, p)).real (A e) * (1 - (G(Fin n, p)).real (A e))) ≤ μY := by
    rw [hμY_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hle1 : (G(Fin n, p)).real (A e) ≤ 1 := measureReal_le_one
    nlinarith [measureReal_nonneg (μ := G(Fin n, p)) (s := A e)]
  set E_fac : ℝ := Real.exp (4 * (p : ℝ) / (1 - (p : ℝ)))
  have hE_ge1 : 1 ≤ E_fac :=
    Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) p.2.1) h1p_pos.le)
  have hcov_ratio : ∀ e₁ ∈ E_H, ∀ e₂ ∈ E_H, e₂ ≠ e₁ →
      (G(Fin n, p)).real (A e₁ ∩ A e₂) - (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂) ≤
        (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂) * (E_fac - 1) := by
    intro e₁ he₁ e₂ he₂ hne
    have he₁' := Finset.mem_filter.mp he₁
    have he₂' := Finset.mem_filter.mp he₂
    have hinter_mul := prob_mem_isIsoEdgeSdiff_inter_le_mul_exp p H hne.symm
      (mem_nonDiagSym2Finset_iff.mp he₁'.1) (mem_nonDiagSym2Finset_iff.mp he₂'.1)
      he₁'.2 he₂'.2 (by linarith)
    change (G(Fin n, p)).real (A e₁ ∩ A e₂) ≤
      (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂) * E_fac at hinter_mul
    linarith
  have hoff_le :
      (∑ e₁ ∈ E_H, ∑ e₂ ∈ E_H with e₂ ≠ e₁,
        ((G(Fin n, p)).real (A e₁ ∩ A e₂) -
          (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂))) ≤
        μY ^ 2 * (E_fac - 1) := by
    calc (∑ e₁ ∈ E_H, ∑ e₂ ∈ E_H with e₂ ≠ e₁,
          ((G(Fin n, p)).real (A e₁ ∩ A e₂) -
            (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂)))
        ≤ ∑ e₁ ∈ E_H, ∑ e₂ ∈ E_H with e₂ ≠ e₁,
            (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂) * (E_fac - 1) :=
          Finset.sum_le_sum fun e₁ he₁ ↦ Finset.sum_le_sum fun e₂ he₂ ↦
            hcov_ratio e₁ he₁ e₂ (Finset.mem_filter.mp he₂).1 (Finset.mem_filter.mp he₂).2
      _ ≤ ∑ e₁ ∈ E_H, ∑ e₂ ∈ E_H,
            (G(Fin n, p)).real (A e₁) * (G(Fin n, p)).real (A e₂) * (E_fac - 1) :=
          Finset.sum_le_sum fun e₁ _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sub_nonneg.mpr hE_ge1)
      _ = μY ^ 2 * (E_fac - 1) := by
          rw [hμY_sum, sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hvar_le : ProbabilityTheory.variance Y G(Fin n, p) ≤ μY + μY ^ 2 * (E_fac - 1) := by
    linarith
  have hthresh_gap : (ε / 2) * μY ≤
      μY - ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε) := by
    have h1 := hint_ge n p H hn_ge_N₁ hΔ hnp_le_δ₁
    have hfac : (1 : ℝ) - r₀ - 2 * ε ≤ (1 - ε / 2) * (1 - r₀ - ε) := by nlinarith
    have h2 : ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε) ≤
        (1 - ε / 2) * μY := by
      calc ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε)
          ≤ ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * ((1 - ε / 2) * (1 - r₀ - ε)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (1 - ε / 2) * (((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - ε)) := by
            ring
        _ ≤ (1 - ε / 2) * μY := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hbad_sub :
      {G : SimpleGraph (Fin n) |
        Y G < ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε)} ⊆
      {G : SimpleGraph (Fin n) | (ε / 2) * μY ≤ |Y G - μY|} := fun G hG ↦ by
    rw [Set.mem_ofPred_eq] at hG ⊢
    exact le_trans (by linarith) (neg_le_abs _)
  have hY_memLp : MemLp Y 2 G(Fin n, p) := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ((n.choose 2 : ℝ))
      (.of_forall fun G ↦ ?_)
    have hsub : isolatedEdgeFinset (G \ H) ⊆ nonDiagSym2Finset n := fun e he ↦
      mem_nonDiagSym2Finset_iff.mpr
        ((G \ H).not_isDiag_of_mem_edgeSet ((mem_isolatedEdgeFinset (G \ H) e).mp he).1)
    have hcard_le : (isolatedEdgeFinset (G \ H)).card ≤ n.choose 2 :=
      (Finset.card_le_card hsub).trans_eq (card_nonDiagSym2Finset n)
    dsimp only [Y]
    rw [isolatedEdgeCard_eq_card, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hcard_le
  have hcheb :
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | (ε / 2) * μY ≤ |Y G - μY|} ≤
        ProbabilityTheory.variance Y G(Fin n, p) / ((ε / 2) * μY) ^ 2 :=
    measureReal_abs_sub_integral_ge_le_variance_div_sq hY_memLp (mul_pos (half_pos hε0) hμY_pos)
  have hratio_le := isolatedEdge_variance_ratio_bound hr₀0 hr₀_add hlam hε0 hδ₁0 rfl hn1 hn2p hnp_ub
    hn_gt2 h1p_pos h1p_ge hμY_ge hvar_le
  have hcompl :
      {G : SimpleGraph (Fin n) |
        ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε) ≤ Y G} =
      {G : SimpleGraph (Fin n) |
        Y G < ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε)}ᶜ := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hcompl, measureReal_compl_of_prob _ (Set.toFinite _).measurableSet]
  have hbad_le :
      (G(Fin n, p)).real
          {G : SimpleGraph (Fin n) |
            Y G < ((n : ℝ) ^ 2 * (p : ℝ) / 2) * Real.exp (-2 * lam) * (1 - r₀ - 2 * ε)} ≤
        C / ((n : ℝ) ^ 2 * (p : ℝ)) + (8 / ε ^ 2) * (Real.exp (4 * lam * r₀) - 1) :=
    (measureReal_mono hbad_sub).trans (hcheb.trans hratio_le)
  linarith

end IsolatedEdgeMoments

end Papers.arxiv_2301_05386
