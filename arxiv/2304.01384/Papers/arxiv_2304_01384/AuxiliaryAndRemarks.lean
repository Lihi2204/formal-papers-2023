module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_2304_01384.Defs
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.MarkovChain.Occupation

import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Self-Interacting Markov Chains: Ergodic Thresholds, Auxiliary Lemmas, Remarks, and QSDs

This module formalizes irreducible matrix power and stationary distribution bounds, finite-state
Markov chain ergodic thresholds, Appendix Lemmas A.1 and A.2, Remark 2.3 items (2) and (3), and
Example 2.5 (quasi-stationary distributions and the Aldous–Flannery–Palacios self-interacting
Markov chain) from Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations
for empirical measures of self-interacting Markov chains* (`arXiv:2304.01384`), under standard Lean
axioms.

## Main declarations and source correspondence

- Section 6.1 ergodic thresholds (`main.tex`, `\eqref{eq:k0defn}`,
  `\eqref{eq:236n}`, `\eqref{eq:236nb}`, lines 1680–1741): `sum_pow_pos_of_isIrreducible`,
  `stochasticMatrixToKernel`, `existsUnique_stationary_of_isIrreducible`,
  `ae_tendsto_empiricalMeasure_markov`, `exists_ergodic_tail_threshold_dirac`,
  `exists_ergodic_tail_threshold_hasLaw`, `exists_ergodic_family_thresholds`,
  `exists_ergodic_family_thresholds_hasLaw`.
- Appendix Lemmas A.1–A.2 (`\label{lem:posit}`, `\eqref{eq:1059nn}`, lines
  1649–1655, 2852–2884): `exists_empirical_positivity_stopping_bound`,
  `l1Dist_empiricalMeasure_add_le`, `hasEmpiricalNondegeneracy_of_uniform_pow_pos`,
  `hasEmpiricalNondegeneracy_of_uniform_product_pos`.
- Section 2.2, Remark `\ref{rem:conditions1}`(2)–(3) (lines 285–297):
  `hasPositiveFixedPoint_of_ae_tendsto_empiricalMeasure`, `exists_fixedPoint_of_continuous`,
  `hasPositiveFixedPoint_of_forall_isIrreducible`,
  `remark_brouwer_positiveFixedPoint_and_nondegeneracy`.
- Section 2.3, Example `\ref{ex:operatorexamples}` (`\eqref{eq:qsdG}`, lines 411–433):
  `IsQuasiStationaryDist`, `existsUnique_quasiStationaryDist`, `qsdSimcKernel`, `qsdAdjacency`,
  `isRegularSelfInteractingModel_qsdSimcKernel`.
-/

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix
namespace Papers.arxiv_2304_01384

/-! ### 1. Irreducible Matrix Powers and Monotonicity of Irreducibility -/
section IrreduciblePowers
private theorem exists_short_quiver_path {S : Type*} [Fintype S] [Quiver S] {x y : S} (p :
    Quiver.Path x y) (hp : 0 < p.length) : ∃ q : Quiver.Path x y, 1 ≤ q.length ∧ q.length ≤
    Fintype.card S := by
  classical
  suffices ∀ n : ℕ, ∀ (r : Quiver.Path x y), r.length = n → 0 < n → ∃ q : Quiver.Path x y, 1 ≤
    q.length ∧ q.length ≤ Fintype.card S from this p.length p rfl hp
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr_len hn_pos
    by_cases hle : n ≤ Fintype.card S
    · exact ⟨r, hr_len ▸ Nat.succ_le_of_lt hn_pos, hr_len ▸ hle⟩
    · push Not at hle
      cases r with
      | nil => simp at hr_len; omega
      | @cons z _ r' e =>
        have hr'_len : r'.length + 1 = n := by simpa using hr_len
        have hcard_lt : Fintype.card S < Fintype.card (Fin r'.vertices.length) := by
          simpa [Quiver.Path.vertices_length, hr'_len] using hle
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin
          r'.vertices.length ↦ r'.vertices[k.1]) hcard_lt
        wlog hij : i.1 < j.1 generalizing i j
        · exact this j i hij_ne.symm hij_eq.symm
            (lt_of_le_of_ne (not_lt.mp hij) (Fin.val_ne_of_ne hij_ne.symm))
        obtain ⟨v, p_j, s_j, hpj_eq, hpj_len, hv_eq⟩ :=
          r'.exists_eq_comp_and_length_eq_of_lt_length j.1 j.2
        have hlen_pj : p_j.vertices.length = j.1 + 1 := by
          rw [Quiver.Path.vertices_length, hpj_len]
        have hi_lt_pj : i.1 < p_j.vertices.length := by omega
        obtain ⟨w, p_i, _, _, hpi_len, hw_eq⟩ := p_j.exists_eq_comp_and_length_eq_of_lt_length i.1
          hi_lt_pj
        have hlen_comp : (p_j.comp s_j).vertices.length = r'.vertices.length := by rw [← hpj_eq]
        have hw_vert : p_j.vertices[i.1] = r'.vertices[i.1] := by
          have hget : (p_j.comp s_j).vertices[i.1]'(hlen_comp.symm ▸ i.2) = p_j.vertices[i.1] := by
            simp only [Quiver.Path.vertices_comp]
            rw [List.getElem_append_left (by rw [List.length_dropLast]; omega)]
            exact List.getElem_dropLast (by rw [List.length_dropLast]; omega)
          have hopt := congrArg (fun l : List S ↦ l[i.1]?) (congrArg Quiver.Path.vertices
            hpj_eq.symm)
          rw [List.getElem?_eq_getElem (hlen_comp.symm ▸ i.2), List.getElem?_eq_getElem i.2]
            at hopt
          exact hget.symm.trans (Option.some.inj hopt)
        have hwv : w = v := by rw [hw_eq, hw_vert, hij_eq, ← hv_eq]
        subst hwv
        let r_short : Quiver.Path x y := (p_i.comp s_j).cons e
        have hr'_decomp : r'.length = j.1 + s_j.length := by
          simpa [Quiver.Path.length_comp, hpj_len] using congrArg Quiver.Path.length hpj_eq
        have hshort_len : r_short.length = i.1 + s_j.length + 1 := by
          simp [r_short, Quiver.Path.length_comp, hpi_len]
        exact ih r_short.length (by omega) r_short rfl (by simp [r_short])
/-- Irreducibility is preserved whenever every positive entry of `A` stays positive in `B ≥ 0`. -/
theorem isIrreducible_of_pos_imp_pos {S : Type*} {A B : Matrix S S ℝ} (hA : A.IsIrreducible)
    (hB_nn : ∀ x y, 0 ≤ B x y) (himp : ∀ x y, 0 < A x y → 0 < B x y) : B.IsIrreducible := by
  refine ⟨hB_nn, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected x y
  suffices ∀ {u v : S} (q : @Quiver.Path S A.toQuiver u v), ∃ q' : @Quiver.Path S B.toQuiver u v,
    @Quiver.Path.length S B.toQuiver u v q' = @Quiver.Path.length S A.toQuiver u v q by
    obtain ⟨q', hlen⟩ := this p; exact ⟨q', hlen.symm ▸ hp⟩
  intro u v q; induction q with
  | nil => exact ⟨@Quiver.Path.nil S B.toQuiver u, rfl⟩
  | @cons b c _ e ih =>
    obtain ⟨q'', hlen⟩ := ih
    exact ⟨@Quiver.Path.cons S B.toQuiver u b c q'' (PLift.up (himp b c e.down)), by simpa
      [Quiver.Path.length_cons] using hlen⟩
/-- Every column of an irreducible real matrix contains a strictly positive entry. -/
theorem exists_col_pos_of_isIrreducible {S : Type*} {A : Matrix S S ℝ} (hA : A.IsIrreducible) (y :
    S) : ∃ z : S, 0 < A z y := by
  let _ : Quiver S := A.toQuiver; obtain ⟨p, hp⟩ := hA.connected y y
  cases p with
  | nil => simp at hp
  | @cons z _ _ e => exact ⟨z, e.down⟩
/-- Every row of an irreducible real matrix contains a strictly positive entry. -/
theorem exists_row_pos_of_isIrreducible {S : Type*} {A : Matrix S S ℝ} (hA : A.IsIrreducible) (x :
    S) : ∃ z : S, 0 < A x z := by
  obtain ⟨z, hz⟩ := exists_col_pos_of_isIrreducible hA.transpose x
  exact ⟨z, by simpa [Matrix.transpose_apply] using hz⟩
/-- Every column sum of an irreducible real matrix on a finite state space is strictly positive.
-/
theorem col_sum_pos_of_isIrreducible {S : Type*} [Fintype S] {A : Matrix S S ℝ} (hA :
    A.IsIrreducible) (y : S) : 0 < ∑ z : S, A z y :=
  let ⟨z, hz⟩ := exists_col_pos_of_isIrreducible hA y
  Finset.sum_pos' (fun w _ ↦ hA.nonneg w y) ⟨z, Finset.mem_univ z, hz⟩
/-- For any irreducible real matrix `A` on finite `S`, $\sum_{j=1}^{|S|} A^j > 0$. -/
theorem sum_pow_pos_of_isIrreducible {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}
    (hA : A.IsIrreducible) (x y : S) : 0 < (∑ j ∈ Finset.Icc 1 (Fintype.card S), A ^ j) x y := by
  let _ : Quiver S := A.toQuiver; obtain ⟨p, hp⟩ := hA.connected x y
  obtain ⟨q, hq1, hqd⟩ := exists_short_quiver_path p hp; rw [Matrix.sum_apply]
  exact Finset.sum_pos' (fun j _ ↦ Matrix.pow_apply_nonneg hA.nonneg j x y) ⟨q.length,
    Finset.mem_Icc.mpr ⟨hq1, hqd⟩, (Matrix.pow_apply_pos_iff_nonempty_path hA.nonneg q.length x
    y).mpr ⟨⟨q, rfl⟩⟩⟩
end IrreduciblePowers

/-! ### 2. Finite Markov Kernel Bridge, Stationary Distributions, and Ergodic Thresholds -/
section MarkovErgodicBounds
section MatrixKernel
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
/-- Markov kernel on a finite measurable-singleton state space induced by stochastic `Q`. -/
noncomputable def stochasticMatrixToKernel (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) :
    Kernel S S := Kernel.ofPMF fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (Q x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hQ.nonneg x y), hQ.row_sum x, ENNReal.ofReal_one])
instance instIsMarkovKernelStochasticMatrixToKernel (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q) : IsMarkovKernel (stochasticMatrixToKernel Q hQ) := by
  dsimp [stochasticMatrixToKernel]; infer_instance
@[simp] theorem stochasticMatrixToKernel_apply_singleton (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q) (x y : S) :
    stochasticMatrixToKernel Q hQ x {y} = ENNReal.ofReal (Q x y) := by
  simp [stochasticMatrixToKernel, PMF.ofFintype_apply]
@[simp] theorem stochasticMatrixToKernel_real_singleton (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q) (x y : S) :
    (stochasticMatrixToKernel Q hQ x).real {y} = Q x y := by
  rw [Measure.real, stochasticMatrixToKernel_apply_singleton, ENNReal.toReal_ofReal (hQ.nonneg x y)]
theorem toMatrix_stochasticMatrixToKernel_apply (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q) (x y : S) :
    ((stochasticMatrixToKernel Q hQ).toMatrix x y : ℝ) = Q x y := by
  rw [Kernel.toMatrix_apply, stochasticMatrixToKernel_apply_singleton]
  simpa [ENNReal.toReal] using ENNReal.toReal_ofReal (hQ.nonneg x y)
/-- Singleton transition probabilities of $n$-step powers match matrix powers $Q^n$. -/
theorem stochasticMatrixToKernel_pow_apply_singleton [DecidableEq S] (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q) (n : ℕ) (x y : S) :
    ((stochasticMatrixToKernel Q hQ) ^ n) x {y} = ENNReal.ofReal ((Q ^ n) x y) := by
  have hmat : ((stochasticMatrixToKernel Q hQ).toMatrix).map NNReal.toRealHom = Q := Matrix.ext
    fun a b ↦ toMatrix_stochasticMatrixToKernel_apply Q hQ a b
  have hpow : (((stochasticMatrixToKernel Q hQ).toMatrix ^ n) x y : ℝ) = (Q ^ n) x y := by
    have hmp := Matrix.map_pow ((stochasticMatrixToKernel Q hQ).toMatrix) NNReal.toRealHom n
    rw [hmat] at hmp; exact congrFun (congrFun hmp x) y
  rw [← Kernel.coe_toMatrix_apply, Kernel.toMatrix_pow, ← hpow, ENNReal.ofReal_coe_nnreal]
/-- Irreducibility of `Q` transfers to counting-measure irreducibility of its Markov kernel. -/
theorem isIrreducible_stochasticMatrixToKernel {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (hirr : Q.IsIrreducible) : Kernel.IsIrreducible Measure.count (stochasticMatrixToKernel Q hQ) :=
  by
  classical
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  obtain ⟨n, _, hn_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hQ.nonneg).mp hirr x y
  exact (Kernel.reaches_def x y).mpr ⟨n, by
    rw [stochasticMatrixToKernel_pow_apply_singleton Q hQ n x y]
    exact ENNReal.ofReal_pos.mpr hn_pos⟩
/-- Invariance of `q` for `stochasticMatrixToKernel Q hQ` is equivalent to $q Q = q$. -/
theorem invariant_stochasticMatrixToKernel_iff (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q)
    (q : ProbabilityMeasure S) : (stochasticMatrixToKernel Q hQ).Invariant (q : Measure S) ↔
      ∀ y : S, ∑ x : S, probMass q x * Q x y = probMass q y := by
  rw [Kernel.invariant_iff_vecMul]
  have hconv : ∀ y : S, (((fun x ↦ ((q : Measure S) {x}).toNNReal) ᵥ* (stochasticMatrixToKernel Q
    hQ).toMatrix) y : ℝ) = ∑ x : S, probMass q x * Q x y := fun y ↦ by
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul,
      toMatrix_stochasticMatrixToKernel_apply]; rfl
  refine ⟨fun h y ↦ ?_, fun h ↦ funext fun y ↦ NNReal.coe_injective ?_⟩
  · have hy := congrArg (fun v : S → ℝ≥0 ↦ (v y : ℝ)) h; rwa [hconv y] at hy
  · rw [hconv y]; exact h y
/-- Stationary probability measures of an irreducible stochastic matrix are strictly positive. -/
theorem isStrictlyPositiveProb_of_stationary_of_isIrreducible {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (hirr : Q.IsIrreducible) {q : ProbabilityMeasure S}
    (hq : ∀ y : S, ∑ x : S, probMass q x * Q x y = probMass q y) : IsStrictlyPositiveProb q := by
  have : Kernel.IsIrreducible Measure.count (stochasticMatrixToKernel Q hQ) :=
    isIrreducible_stochasticMatrixToKernel hQ hirr
  have hinv := (invariant_stochasticMatrixToKernel_iff Q hQ q).mpr hq
  exact fun x ↦ (probMass_pos_iff q x).mpr (hinv.apply_singleton_pos_of_isIrreducible x).ne'
/-- Every irreducible stochastic matrix on nonempty finite `S` has a unique stationary measure. -/
theorem existsUnique_stationary_of_isIrreducible [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (hirr : Q.IsIrreducible) :
    ∃! q : ProbabilityMeasure S, ∀ y : S, ∑ x : S, probMass q x * Q x y = probMass q y := by
  let κ := stochasticMatrixToKernel Q hQ
  have : Kernel.IsIrreducible Measure.count κ := isIrreducible_stochasticMatrixToKernel hQ hirr
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ := Kernel.existsUnique_invariant_probabilityMeasure κ
  exact ⟨⟨π, hπ_prob⟩, (invariant_stochasticMatrixToKernel_iff Q hQ ⟨π, hπ_prob⟩).mp hπ_inv, fun q
    hq ↦ ProbabilityMeasure.toMeasure_injective (hπ_uniq (q : Measure S) ⟨q.2,
    (invariant_stochasticMatrixToKernel_iff Q hQ q).mpr hq⟩)⟩
end MatrixKernel
private theorem probMass_empiricalMeasure_eq_visitCount_succ {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (m : ℕ) (y : S) : probMass (empiricalMeasure ω m) y =
    ((m + 1 : ℕ) : ℝ)⁻¹ * (({y} : Set S).indicator 1 (ω 0) + (visitCount (fun k ↦ ω (k + 1)) y m :
    ℝ)) := by
  classical
  rw [probMass_empiricalMeasure, Finset.sum_range_succ']; congr 1
  rw [add_comm, visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  exact add_left_cancel_iff.mpr (Finset.sum_congr rfl fun k _ ↦ by
    by_cases hk : ω (k + 1) = y <;> simp [hk])
private theorem measurable_l1Dist_empiricalMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (q : ProbabilityMeasure S) (m : ℕ) : Measurable (fun ω : ℕ → S ↦
    l1Dist (empiricalMeasure ω m) q) := by
  simp_rw [l1Dist_eq_sum]
  exact Finset.measurable_sum _ fun x _ ↦ continuous_abs.measurable.comp
    (((measurable_iff_forall_probMass.mp (measurable_empiricalMeasure m fun i _ ↦
    measurable_pi_apply i)) x).sub measurable_const)
private theorem measurableSet_exists_ge_l1Dist {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (q : ProbabilityMeasure S) (f : ℕ → ℕ) (N : ℕ) (ε₀ : ℝ) :
    MeasurableSet {ω : ℕ → S | ∃ m ≥ N, ε₀ ≤ l1Dist (empiricalMeasure ω (f m)) q} := by
  have heq : {ω : ℕ → S | ∃ m ≥ N, ε₀ ≤ l1Dist (empiricalMeasure ω (f m)) q} = ⋃ m : ℕ, ⋃ (_ : N ≤
    m), (fun ω ↦ l1Dist (empiricalMeasure ω (f m)) q) ⁻¹' Set.Ici ε₀ := by
    ext ω; simp
  exact heq ▸ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
    (measurable_l1Dist_empiricalMeasure q (f m)) measurableSet_Ici
section ErgodicDiscrete
variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
/-- From any initial measure $\nu$, the empirical measures of a finite irreducible Markov chain
converge almost surely to its unique stationary distribution $q$. -/
theorem ae_tendsto_empiricalMeasure_markov {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (hirr : Q.IsIrreducible) {q : ProbabilityMeasure S}
    (hq : ∀ y : S, ∑ x : S, probMass q x * Q x y = probMass q y) (ν : Measure S) :
    ∀ᵐ ω ∂markovChainLaw ν (stochasticMatrixToKernel Q hQ),
      Tendsto (fun m : ℕ ↦ empiricalMeasure ω m) atTop (𝓝 q) := by
  let κ := stochasticMatrixToKernel Q hQ
  have : Kernel.IsIrreducible Measure.count κ := isIrreducible_stochasticMatrixToKernel hQ hirr
  have hinv : κ.Invariant (q : Measure S) := (invariant_stochasticMatrixToKernel_iff Q hQ q).mpr hq
  suffices ∀ y : S, ∀ᵐ ω ∂markovChainLaw ν κ, Tendsto (fun m : ℕ ↦ probMass (empiricalMeasure ω m)
    y) atTop (𝓝 (probMass q y)) by
    filter_upwards [eventually_all.mpr this] with ω hω using tendsto_iff_forall_probMass.mpr hω
  intro y
  have hhit := (Kernel.isRecurrent_of_finite (κ := κ) y).ae_hittingAfter_ne_top_of_isIrreducible ν
    y
  have hvc := Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y
  have hkac : (κ.meanReturnTime y)⁻¹.toReal = probMass q y := by
    rw [← hinv.apply_singleton_eq_inv_meanReturnTime y]; rfl
  filter_upwards [hhit, hvc] with ω hω_hit hω_vc
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hω_hit h), hkac] at hω_vc
  have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ({y} : Set S).indicator 1 (ω 0)) atTop (𝓝
    0) := ((tendsto_const_div_atTop_nhds_zero_nat (({y} : Set S).indicator (1 : S → ℝ) (ω
    0))).comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp [div_eq_inv_mul]
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1))
    exact hsub.congr fun m ↦ by
      have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      push_cast; field_simp [hpos]; ring
  have hsum : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ({y} : Set S).indicator 1 (ω 0) + ((m :
    ℝ) / ((m + 1 : ℕ) : ℝ)) * ((visitCount (fun k ↦ ω (k + 1)) y m : ℝ) / m)) atTop (𝓝 (probMass q
    y)) := by simpa using h0.add (hratio.mul hω_vc)
  refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  rw [probMass_empiricalMeasure_eq_visitCount_succ, mul_add]; congr 1; field_simp [hm0]
private theorem tendsto_tail_prob_l1Dist_zero {P : Measure (ℕ → S)} [IsProbabilityMeasure P]
    {q : ProbabilityMeasure S} (hae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ empiricalMeasure ω m) atTop
    (𝓝 q)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) : Tendsto (fun N : ℕ ↦ P.real {ω | ∃ m ≥ N, ε₀ ≤ l1Dist
    (empiricalMeasure ω m) q}) atTop (𝓝 0) := by
  let B : ℕ → Set (ℕ → S) := fun N ↦ {ω | ∃ m ≥ N, ε₀ ≤ l1Dist (empiricalMeasure ω m) q}
  have hInter_null : P (⋂ N : ℕ, B N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae] with ω hω hmem
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_iff_l1Dist_tendsto_zero.mp hω) ε₀ hε₀
    obtain ⟨m, hm, hge⟩ := Set.mem_iInter.mp hmem N; have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Dist_nonneg _ _)] at hlt; exact hlt.not_ge hge
  have htend_enn : Tendsto (fun N : ℕ ↦ P (B N)) atTop (𝓝 (P (⋂ N : ℕ, B N))) :=
    tendsto_measure_iInter_atTop (fun N ↦ (measurableSet_exists_ge_l1Dist q id N
    ε₀).nullMeasurableSet) (fun _ _ h12 _ ⟨m, hm, hd⟩ ↦ ⟨m, h12.trans hm, hd⟩) ⟨0, measure_ne_top
    P _⟩
  rw [hInter_null] at htend_enn
  exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn).congr fun _ ↦ rfl
/-- Uniform initial-state ergodic tail threshold for an irreducible stochastic matrix $Q$. -/
theorem exists_ergodic_tail_threshold_dirac [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (hirr : Q.IsIrreducible) {q : ProbabilityMeasure S}
    (hq : ∀ y : S, ∑ x : S, probMass q x * Q x y = probMass q y) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀)
    (hε₁ : 0 < ε₁) : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 4 / ε₀ < (k₀ : ℝ) ∧ ∀ y : S, (markovChainLaw
      (Measure.dirac y) (stochasticMatrixToKernel Q hQ)).real {ω | ∃ m ≥ k₀, ε₀ ≤ l1Dist
      (empiricalMeasure ω (m - 1)) q} ≤ ε₁ / (Fintype.card S : ℝ) := by
  have hδ : 0 < ε₁ / (Fintype.card S : ℝ) := div_pos hε₁ (Nat.cast_pos.mpr Fintype.card_pos)
  have hall : ∀ y : S, ∀ᶠ k₀ : ℕ in atTop, (markovChainLaw (Measure.dirac y)
    (stochasticMatrixToKernel Q hQ)).real {ω | ∃ m ≥ k₀, ε₀ ≤ l1Dist (empiricalMeasure ω (m - 1))
    q} ≤ ε₁ / (Fintype.card S : ℝ) := fun y ↦ by
    have hcomp := (tendsto_tail_prob_l1Dist_zero (ae_tendsto_empiricalMeasure_markov hQ hirr hq
      (Measure.dirac y)) hε₀).comp (tendsto_sub_atTop_nat 1)
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hcomp).2 _ hδ] with k₀ hk₀ hlt
    have heq : {ω : ℕ → S | ∃ m ≥ k₀, ε₀ ≤ l1Dist (empiricalMeasure ω (m - 1)) q} = {ω : ℕ → S | ∃
      n ≥ k₀ - 1, ε₀ ≤ l1Dist (empiricalMeasure ω n) q} := by
      ext ω; exact ⟨fun ⟨m, hm, hd⟩ ↦ ⟨m - 1, Nat.sub_le_sub_right hm 1, hd⟩, fun ⟨n, hn, hd⟩ ↦ ⟨n
        + 1, by omega, by simpa using hd⟩⟩
    rw [heq]; exact hlt.le
  exact ((eventually_ge_atTop 1).and (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (4 / ε₀)).and (eventually_all.mpr hall))).exists
/-- Union-bound ergodic tail threshold for a state-indexed family of Markov chains on $(\Omega, P)$.
-/
theorem exists_ergodic_tail_threshold_hasLaw {Ω : Type*} [Nonempty S] [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q)
    (hirr : Q.IsIrreducible) {q : ProbabilityMeasure S}
    (hq : ∀ y : S, ∑ x : S, probMass q x * Q x y = probMass q y) {Y : S → ℕ → Ω → S}
    (hY_meas : ∀ y n, Measurable (Y y n)) (hY_law : ∀ y : S, HasLaw (fun ω n ↦ Y y n ω)
      (markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel Q hQ)) P) {ε₀ ε₁ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 4 / ε₀ < (k₀ : ℝ) ∧ P.real {ω | ∃ y : S,
      ∃ m ≥ k₀, ε₀ ≤ l1Dist (empiricalMeasure (fun i ↦ Y y i ω) (m - 1)) q} ≤ ε₁ := by
  obtain ⟨k₀, hk₀_1, hk₀_gt, hk₀_dirac⟩ := exists_ergodic_tail_threshold_dirac hQ hirr hq hε₀ hε₁
  refine ⟨k₀, hk₀_1, hk₀_gt, ?_⟩
  let E : Set (ℕ → S) := {ω | ∃ m ≥ k₀, ε₀ ≤ l1Dist (empiricalMeasure ω (m - 1)) q}
  have hunion : {ω : Ω | ∃ y : S, ∃ m ≥ k₀, ε₀ ≤ l1Dist (empiricalMeasure (fun i ↦ Y y i ω) (m -
    1)) q} = ⋃ y ∈ (Finset.univ : Finset S), (fun ω n ↦ Y y n ω) ⁻¹' E := by ext ω; simp [E]
  rw [hunion]
  calc P.real (⋃ y ∈ (Finset.univ : Finset S), (fun ω n ↦ Y y n ω) ⁻¹' E)
      ≤ ∑ y ∈ (Finset.univ : Finset S), P.real ((fun ω n ↦ Y y n ω) ⁻¹' E) :=
        measureReal_biUnion_finset_le Finset.univ _
    _ = ∑ y : S, (markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel Q hQ)).real E :=
      Finset.sum_congr rfl fun y _ ↦ by
          rw [← map_measureReal_apply (measurable_pi_iff.mpr fun n ↦ hY_meas y n)
            (measurableSet_exists_ge_l1Dist q (fun m ↦ m - 1) k₀ ε₀), (hY_law y).map_eq]
    _ ≤ ∑ _y : S, ε₁ / (Fintype.card S : ℝ) := Finset.sum_le_sum fun y _ ↦ hk₀_dirac y
    _ = ε₁ := by
        have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [mul_div_cancel₀ _ hcard]
/-- Simultaneous stationary-tail and initial-expectation ergodic threshold for $(Q_j)_{j \le l_0}$.
-/
theorem exists_ergodic_family_thresholds {l₀ : ℕ} (Q : Fin (l₀ + 1) → Matrix S S ℝ)
    (hQ : ∀ j, IsStochasticMatrix (Q j)) (hirr : ∀ j, (Q j).IsIrreducible)
    (q : Fin (l₀ + 1) → ProbabilityMeasure S)
    (hq : ∀ j y, ∑ x : S, probMass (q j) x * Q j x y = probMass (q j) y) {ε₀ ε₁ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) : ∃ kStar : ℕ, 1 ≤ kStar ∧ (∀ j : Fin (l₀ + 1),
      (markovChainLaw (q j : Measure S) (stochasticMatrixToKernel (Q j) (hQ j))).real {ω | ∃ m ≥
        kStar, ε₀ ≤ l1Dist (empiricalMeasure ω m) (q j)} ≤ ε₁ / ((l₀ + 1 : ℕ) : ℝ)) ∧
      ∀ (j : Fin (l₀ + 1)) (x : S), ∫ ω, l1Dist (empiricalMeasure ω kStar) (q j) ∂markovChainLaw
        (Measure.dirac x) (stochasticMatrixToKernel (Q j) (hQ j)) ≤ ε₀ := by
  have hδ : 0 < ε₁ / ((l₀ + 1 : ℕ) : ℝ) := div_pos hε₁ (Nat.cast_pos.mpr (Nat.succ_pos l₀))
  have htail : ∀ j : Fin (l₀ + 1), ∀ᶠ k : ℕ in atTop, (markovChainLaw (q j : Measure S)
    (stochasticMatrixToKernel (Q j) (hQ j))).real {ω | ∃ m ≥ k, ε₀ ≤ l1Dist (empiricalMeasure ω m)
    (q j)} ≤ ε₁ / ((l₀ + 1 : ℕ) : ℝ) := fun j ↦ by
    have htend := tendsto_tail_prob_l1Dist_zero (ae_tendsto_empiricalMeasure_markov (hQ j) (hirr
      j) (hq j) (q j : Measure S)) hε₀
    filter_upwards [(tendsto_order.mp htend).2 _ hδ] with k hk using hk.le
  have hexp : ∀ j : Fin (l₀ + 1), ∀ x : S, ∀ᶠ k : ℕ in atTop, ∫ ω, l1Dist (empiricalMeasure ω k)
    (q j) ∂markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (Q j) (hQ j)) ≤ ε₀ := fun j
    x ↦ by
      let Pjx := markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (Q j) (hQ j))
      have hae : ∀ᵐ ω ∂Pjx, Tendsto (fun k : ℕ ↦ l1Dist (empiricalMeasure ω k) (q j)) atTop (𝓝 0)
        := (ae_tendsto_empiricalMeasure_markov (hQ j) (hirr j) (hq j) (Measure.dirac x)).mono fun
        _ hω ↦ tendsto_iff_l1Dist_tendsto_zero.mp hω
      have hint_tend : Tendsto (fun k : ℕ ↦ ∫ ω, l1Dist (empiricalMeasure ω k) (q j) ∂Pjx) atTop
        (𝓝 0) := by
        simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) (fun k ↦
          (measurable_l1Dist_empiricalMeasure (q j) k).aestronglyMeasurable) (integrable_const 2)
          (fun k ↦ Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (l1Dist_nonneg _ _)]; exact l1Dist_le_two _ _) hae
      filter_upwards [(tendsto_order.mp hint_tend).2 _ hε₀] with k hk using hk.le
  exact ((eventually_ge_atTop 1).and ((eventually_all.mpr htail).and (eventually_all.mpr fun j ↦
    eventually_all.mpr (hexp j)))).exists
/-- Process-realization union-bound form of the family ergodic threshold on $(\Omega, P)$. -/
theorem exists_ergodic_family_thresholds_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l₀ : ℕ} (Q : Fin (l₀ + 1) → Matrix S S ℝ) (hQ : ∀ j, IsStochasticMatrix (Q j))
    (hirr : ∀ j, (Q j).IsIrreducible) (q : Fin (l₀ + 1) → ProbabilityMeasure S)
    (hq : ∀ j y, ∑ x : S, probMass (q j) x * Q j x y = probMass (q j) y)
    {U : Fin (l₀ + 1) → ℕ → Ω → S} (hU_meas : ∀ j n, Measurable (U j n))
    (hU_law : ∀ j : Fin (l₀ + 1), HasLaw (fun ω n ↦ U j n ω)
      (markovChainLaw (q j : Measure S) (stochasticMatrixToKernel (Q j) (hQ j))) P)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) : ∃ kStar : ℕ, 1 ≤ kStar ∧ P.real {ω |
      ∃ j : Fin (l₀ + 1), ∃ m ≥ kStar, ε₀ ≤ l1Dist (empiricalMeasure (fun i ↦ U j i ω) m) (q j)} ≤
      ε₁ ∧ ∀ (j : Fin (l₀ + 1)) (x : S), ∫ ω, l1Dist (empiricalMeasure ω kStar) (q j)
        ∂markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (Q j) (hQ j)) ≤ ε₀ := by
  obtain ⟨kStar, hk1, htail, hexp⟩ := exists_ergodic_family_thresholds Q hQ hirr q hq hε₀ hε₁
  refine ⟨kStar, hk1, ?_, hexp⟩
  let Ej : Fin (l₀ + 1) → Set (ℕ → S) := fun j ↦ {ω | ∃ m ≥ kStar, ε₀ ≤ l1Dist (empiricalMeasure ω
    m) (q j)}
  have hunion : {ω : Ω | ∃ j : Fin (l₀ + 1), ∃ m ≥ kStar, ε₀ ≤ l1Dist (empiricalMeasure (fun i ↦ U
    j i ω) m) (q j)} = ⋃ j ∈ (Finset.univ : Finset (Fin (l₀ + 1))), (fun ω n ↦ U j n ω) ⁻¹' Ej j
    := by
    ext ω; simp [Ej]
  rw [hunion]
  calc P.real (⋃ j ∈ (Finset.univ : Finset (Fin (l₀ + 1))), (fun ω n ↦ U j n ω) ⁻¹' Ej j)
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin (l₀ + 1))), P.real ((fun ω n ↦ U j n ω) ⁻¹' Ej j) :=
        measureReal_biUnion_finset_le Finset.univ _
    _ = ∑ j : Fin (l₀ + 1), (markovChainLaw (q j : Measure S) (stochasticMatrixToKernel (Q j) (hQ
      j))).real (Ej j) := Finset.sum_congr rfl fun j _ ↦ by
          have hEj_meas : MeasurableSet (Ej j) := measurableSet_exists_ge_l1Dist (q j) id kStar ε₀
          rw [← map_measureReal_apply (measurable_pi_iff.mpr fun n ↦ hU_meas j n) hEj_meas,
            (hU_law j).map_eq]
    _ ≤ ∑ _j : Fin (l₀ + 1), ε₁ / ((l₀ + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun j _ ↦ htail j
    _ = ε₁ := by
        have hpos : ((l₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l₀)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _
          hpos]
end ErgodicDiscrete
end MarkovErgodicBounds

/-! ### 3. Uniform Empirical Positivity Stopping Bound -/
section LemmaA1
private theorem measurableSet_exists_probMass_empiricalMeasure_pos {S Ω : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] {Z : ℕ → Ω → S}
    (hZ : ∀ n : ℕ, Measurable (Z n)) (x : S) :
    MeasurableSet {ω : Ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ Z i ω) n) x} := by
  have heq : {ω : Ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ Z i ω) n) x} =
      ⋃ n : ℕ, (fun ω ↦ probMass (empiricalMeasure (fun i ↦ Z i ω) n) x) ⁻¹' Set.Ioi 0 := by
    ext ω; simp
  exact heq ▸ MeasurableSet.iUnion fun n ↦ ((measurable_iff_forall_probMass.mp
    (measurable_empiricalMeasure n fun i _ ↦ hZ i)) x) measurableSet_Ioi
/-- Under `HasEmpiricalNondegeneracy P Z`, for every $\varepsilon_1 > 0$ there exist $a^* > 0$ and
$r_1 \ge 1$ such that the probability that every empirical measure up to time $r_1$ assigns mass
at most $a^*$ to at least one state is bounded by $\varepsilon_1$. -/
theorem exists_empirical_positivity_stopping_bound {S Ω : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → S} (hZ_meas : ∀ n : ℕ, Measurable (Z n)) (hnd :
    HasEmpiricalNondegeneracy P Z) {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ (aStar : ℝ) (r₁ : ℕ), 0 < aStar ∧ 1
    ≤ r₁ ∧ P.real {ω | ∀ k ∈ Finset.Icc 1 r₁, ∃ x : S, probMass (empiricalMeasure (fun i ↦ Z i ω)
    (k - 1)) x ≤ aStar} ≤ ε₁ := by
  classical
  cases nonempty_fintype S
  have hmeas_min : ∀ n : ℕ, Measurable (fun ω ↦ minProbMass (empiricalMeasure (fun i ↦ Z i ω) n))
    := fun n ↦ by
    have hm : ∀ x : S, Measurable (fun ω ↦ probMass (empiricalMeasure (fun i ↦ Z i ω) n) x) := fun
      x ↦ (measurable_iff_forall_probMass.mp (measurable_empiricalMeasure n fun i _ ↦ hZ_meas i))
      x
    have hind : ∀ s : Finset S, ∀ hs : s.Nonempty, Measurable (fun ω ↦ s.inf' hs (probMass
      (empiricalMeasure (fun i ↦ Z i ω) n))) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro hs; simp at hs
      | insert a t _ ih =>
        intro _; rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hm a
        · simp_rw [Finset.inf'_insert (H := ht)]; exact (hm a).min (ih ht)
    exact hind Finset.univ Finset.univ_nonempty
  let E_fin : Set Ω := {ω | ∃ n : ℕ, 0 < minProbMass (empiricalMeasure (fun i ↦ Z i ω) n)}
  have hE_fin_ae : ∀ᵐ ω ∂P, ω ∈ E_fin := by
    have hall : ∀ᵐ ω ∂P, ∀ x : S, ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ Z i ω) n) x :=
      eventually_all.mpr fun x ↦ ae_iff.mpr ((prob_compl_eq_zero_iff
        (measurableSet_exists_probMass_empiricalMeasure_pos hZ_meas x)).mpr (hnd x))
    filter_upwards [hall] with ω hω
    choose nx hnx using hω; let N : ℕ := Finset.univ.sup nx
    refine ⟨N, minProbMass_pos_iff.mpr fun x ↦ ?_⟩
    have hx_pos := hnx x; rw [probMass_empiricalMeasure] at hx_pos ⊢
    obtain ⟨i, hi_mem, hi_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ zero_le_one) _).mp ((mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr
      (Nat.succ_pos _)))).mp hx_pos)
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))) (Finset.sum_pos' (fun j _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le
      (Finset.mem_range.mp hi_mem) (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ x)) 1)),
      hi_pos⟩)
  let Ma : ℕ → Set Ω := fun m ↦ {ω | ∃ n : ℕ, 1 / ((m : ℝ) + 1) < minProbMass (empiricalMeasure
    (fun i ↦ Z i ω) n)}
  have hMa_union : (⋃ m : ℕ, Ma m) = E_fin := by
    ext ω; simp only [Set.mem_iUnion, Ma, E_fin, Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, n, hn⟩ ↦ ⟨n, lt_trans (by positivity) hn⟩,
      fun ⟨n, hn⟩ ↦ let ⟨m, hm⟩ := exists_nat_one_div_lt hn; ⟨m, n, hm⟩⟩
  have htend1 : Tendsto (fun m : ℕ ↦ P.real (Ma m)) atTop (𝓝 1) := by
    have henn := tendsto_measure_iUnion_atTop (μ := P) (s := Ma) fun m₁ m₂ h12 ω ⟨n, hn⟩ ↦
      ⟨n, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr h12) 1)) hn⟩
    have hPE : P E_fin = 1 := (measure_congr ((ae_eq_univ (s := E_fin)).mpr hE_fin_ae)).trans
      measure_univ
    rw [hMa_union, hPE] at henn
    have hc := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp henn
    rw [ENNReal.toReal_one] at hc; exact hc.congr fun _ ↦ rfl
  obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp htend1).1 (1 - ε₁ / 2) (by linarith)).exists
  let aStar : ℝ := 1 / ((m₀ : ℝ) + 1)
  let Hr : ℕ → Set Ω := fun r ↦ {ω | ∃ k ∈ Finset.Icc 1 (r + 1), aStar < minProbMass
    (empiricalMeasure (fun i ↦ Z i ω) (k - 1))}
  have hHr_meas : ∀ r, MeasurableSet (Hr r) := fun r ↦ by
    have heq : Hr r = ⋃ k ∈ Finset.Icc 1 (r + 1), (fun ω ↦ minProbMass (empiricalMeasure (fun i ↦
      Z i ω) (k - 1))) ⁻¹' Set.Ioi aStar := by
      ext ω; simp [Hr]
    exact heq ▸ Finset.measurableSet_biUnion _ fun k _ ↦ (hmeas_min (k - 1)) measurableSet_Ioi
  have hHr_union : (⋃ r : ℕ, Hr r) = Ma m₀ := by
    ext ω; simp only [Set.mem_iUnion, Hr, Ma, Set.mem_ofPred_eq, Finset.mem_Icc]
    exact ⟨fun ⟨_, k, _, hgt⟩ ↦ ⟨k - 1, hgt⟩, fun ⟨n, hn⟩ ↦ ⟨n, n + 1, ⟨Nat.succ_pos n, le_rfl⟩,
      by simpa [aStar] using hn⟩⟩
  have htend2 : Tendsto (fun r : ℕ ↦ P.real (Hr r)) atTop (𝓝 (P.real (Ma m₀))) := by
    have henn := tendsto_measure_iUnion_atTop (μ := P) (s := Hr) fun r₁ r₂ h12 ω ⟨k, hk, hgt⟩ ↦
      ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans
      (Nat.add_le_add_right h12 1)⟩, hgt⟩
    rw [hHr_union] at henn
    exact ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp henn).congr fun _ ↦ rfl
  obtain ⟨r₀, hr₀⟩ := ((tendsto_order.mp htend2).1 (1 - ε₁) (by linarith)).exists
  refine ⟨aStar, r₀ + 1, by positivity, Nat.succ_pos r₀, ?_⟩
  have hcompl_eq : {ω : Ω | ∀ k ∈ Finset.Icc 1 (r₀ + 1), ∃ x : S, probMass (empiricalMeasure (fun
    i ↦ Z i ω) (k - 1)) x ≤ aStar} = (Hr r₀)ᶜ := by
    ext ω; simp only [Hr, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
      minProbMass_def, Finset.inf'_le_iff, Finset.mem_univ, true_and]
  rw [hcompl_eq, probReal_compl_eq_one_sub (hHr_meas r₀)]; linarith
end LemmaA1

/-! ### 4. Uniform Multi-Step Positivity Implies Empirical Nondegeneracy -/
section LemmaA2
/-- Drift bound on empirical measures over $i$ steps: $\|L^{t + i + 1}(\omega) - L^{t +
1}(\omega)\| \le 2 i / (t + 1)$. -/
theorem l1Dist_empiricalMeasure_add_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (t i : ℕ) : l1Dist (empiricalMeasure ω (t + i))
    (empiricalMeasure ω t) ≤ 2 * (i : ℝ) / ((t : ℝ) + 1) := by
  classical
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hti1 : (0 : ℝ) < (t : ℝ) + (i : ℝ) + 1 := by positivity
  let St : S → ℝ := fun x ↦ ∑ r ∈ Finset.range (t + 1), ({x} : Set S).indicator 1 (ω r)
  let D : S → ℝ := fun x ↦ ∑ r ∈ Finset.Ico (t + 1) (t + i + 1), ({x} : Set S).indicator 1 (ω r)
  have hSt_nn : ∀ x, 0 ≤ St x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _
    ↦ zero_le_one) _
  have hD_nn : ∀ x, 0 ≤ D x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦
    zero_le_one) _
  have hSt_sum : ∑ x : S, St x = (t : ℝ) + 1 := by dsimp [St]; rw [Finset.sum_comm]; simp
  have hD_sum : ∑ x : S, D x = (i : ℝ) := by dsimp [D]; rw [Finset.sum_comm]; simp
  have hdiff : ∀ x : S,
      |probMass (empiricalMeasure ω (t + i)) x - probMass (empiricalMeasure ω t) x| ≤
        D x / ((t : ℝ) + (i : ℝ) + 1) + (i : ℝ) * St x / (((t : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 1))
          := fun x ↦ by
    rw [probMass_empiricalMeasure, probMass_empiricalMeasure, ← Finset.sum_range_add_sum_Ico _ (by
      omega : t + 1 ≤ t + i + 1)]
    have halg : (((t + i + 1 : ℕ) : ℝ))⁻¹ * (St x + D x) - (((t + 1 : ℕ) : ℝ))⁻¹ * St x = D x /
      ((t : ℝ) + (i : ℝ) + 1) - (i : ℝ) * St x / (((t : ℝ) + 1) * ((t : ℝ) + (i : ℝ) + 1)) := by
      push_cast; field_simp [ht1.ne', hti1.ne']; ring
    rw [halg]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (div_nonneg (hD_nn x) hti1.le), abs_of_nonneg (div_nonneg (mul_nonneg
        (Nat.cast_nonneg i) (hSt_nn x)) (mul_pos ht1 hti1).le)])
  calc l1Dist (empiricalMeasure ω (t + i)) (empiricalMeasure ω t)
      ≤ ∑ x : S, (D x / ((t : ℝ) + (i : ℝ) + 1) + (i : ℝ) * St x / (((t : ℝ) + 1) * ((t : ℝ) + (i
        : ℝ) + 1))) := Finset.sum_le_sum fun x _ ↦ hdiff x
    _ = (∑ x : S, D x) / ((t : ℝ) + (i : ℝ) + 1) + (i : ℝ) * (∑ x : S, St x) / (((t : ℝ) + 1) *
      ((t : ℝ) + (i : ℝ) + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
    _ = 2 * (i : ℝ) / ((t : ℝ) + (i : ℝ) + 1) := by
        rw [hD_sum, hSt_sum]; field_simp [ht1.ne', hti1.ne']; ring
    _ ≤ 2 * (i : ℝ) / ((t : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) ht1 (by linarith [Nat.cast_nonneg (α := ℝ) i])
private theorem integrable_simcKernel_step {S Ω : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {G :
    ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) (k : ℕ) (y : S) :
    Integrable (fun ω ↦ G (empiricalMeasure (fun i ↦ X i ω) k) (X k ω) y) P := by
  let fG : (Fin (k + 1) → S) → ℝ := fun w ↦ G (empiricalMeasureOfFintype w) (w (Fin.last k)) y
  have hfin : (fun ω ↦ G (empiricalMeasure (fun i ↦ X i ω) k) (X k ω) y) = fG ∘ fun ω (i : Fin (k
    + 1)) ↦ X i ω := funext fun ω ↦ by
    change G (empiricalMeasure _ k) _ y = G (empiricalMeasureOfFintype _) _ y
    rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]; rfl
  refine ⟨(hfin ▸ (Measurable.of_discrete (f := fG)).comp (measurable_pi_iff.mpr fun i : Fin (k +
    1) ↦ hX i.1)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
    (Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg ((hG _).nonneg _ _)]
  exact (Finset.single_le_sum (f := fun z ↦ G _ (X k ω) z) (fun z _ ↦ (hG _).nonneg _ z)
    (Finset.mem_univ y)).trans_eq ((hG _).row_sum _)
private theorem integrable_fixedKernel_step {S Ω : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : ∀
    n, Measurable (X n)) (k : ℕ) (y : S) : Integrable (fun ω ↦ K (X k ω) y) P :=
    ⟨((Measurable.of_discrete (f := fun s : S ↦ K s y)).comp (hX k)).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _ _)]
      exact (Finset.single_le_sum (f := fun z ↦ K (X k ω) z) (fun z _ ↦ hK.nonneg _ z)
        (Finset.mem_univ y)).trans_eq (hK.row_sum _))⟩
private theorem sum_abs_cylinder_prob_sub_pow_le {S Ω : Type*} [Fintype S] [DecidableEq S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace
    Ω] {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {L_G : ℝ}
    (hLip : HasKernelLipschitz G L_G) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω
    → S} (hX : IsSelfInteractingChain G x₀ P X) {t : ℕ} (u : Fin (t + 1) → S) (j : ℕ) :
    let Bu : Set Ω := {ω | (fun i : Fin (t + 1) ↦ X i ω) = u}
    let μ := empiricalMeasureOfFintype u; let x := u (Fin.last t)
    ∑ y : S, |P.real (Bu ∩ {ω | X (t + j) ω = y}) - P.real Bu * ((G μ) ^ j) x y| ≤ P.real Bu *
      (L_G * ((j : ℝ) ^ 2) * (2 / ((t : ℝ) + 1))) := by
  intro Bu μ x
  have hBu_meas : MeasurableSet Bu := (measurable_pi_iff.mpr fun i : Fin (t + 1) ↦
    hX.measurable_step i.1) (measurableSet_singleton u)
  have hBu_comap : ∀ k : ℕ, MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (t + k + 1)) ↦ X i
    ω) inferInstance] Bu := fun k ↦ ⟨{w : Fin (t + k + 1) → S | (fun i : Fin (t + 1) ↦ w ⟨i.1, by
    omega⟩) = u}, MeasurableSet.of_discrete, rfl⟩
  induction j with
  | zero =>
    have h0 : ∀ y : S, P.real (Bu ∩ {ω | X t ω = y}) = P.real Bu * ((G μ) ^ 0) x y := fun y ↦ by
      by_cases hxy : x = y
      · subst hxy
        have hsub : Bu ∩ {ω | X t ω = x} = Bu := Set.inter_eq_left.mpr fun ω hω ↦ congrFun hω
          (Fin.last t)
        simp [hsub]
      · have hempty : Bu ∩ {ω | X t ω = y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
          hxy ((congrFun hω.1 (Fin.last t)).symm.trans hω.2)
        simp [hempty, hxy]
    simp [h0]
  | succ k ih =>
    let p : ℕ → S → ℝ := fun m y ↦ P.real (Bu ∩ {ω | X (t + m) ω = y})
    let mid : S → ℝ := fun y ↦ ∑ w : S, p k w * G μ w y
    have hmid_int : ∀ y : S, mid y = ∫ ω in Bu, G μ (X (t + k) ω) y ∂P := fun y ↦ by
      let Bw : S → Set Ω := fun w ↦ Bu ∩ {ω | X (t + k) ω = w}
      have hpart : Bu = ⋃ w ∈ (Finset.univ : Finset S), Bw w := by ext ω; simp [Bw]
      have hBw_meas : ∀ w : S, MeasurableSet (Bw w) := fun w ↦ hBu_meas.inter ((hX.measurable_step
        (t + k)) (measurableSet_singleton w))
      have hint_eq := integral_biUnion_finset Finset.univ (μ := P) (s := Bw) (fun w _ ↦ hBw_meas
        w) (fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)) (f
        := fun ω ↦ G μ (X (t + k) ω) y) (fun _ _ ↦ (integrable_fixedKernel_step (hG μ)
        hX.measurable_step (t + k) y).integrableOn)
      exact (Finset.sum_congr rfl fun w _ ↦ by
        rw [setIntegral_congr_fun (hBw_meas w) (fun ω hω ↦ by rw [hω.2]), setIntegral_const,
          smul_eq_mul]).symm.trans (hpart ▸ hint_eq.symm)
    have hterm1 : ∑ y : S, |p (k + 1) y - mid y| ≤ P.real Bu * (L_G * (2 * (k : ℝ) / ((t : ℝ) +
      1))) := by
      have hint_abs : ∀ y : S, IntegrableOn (fun ω ↦
          |G (empiricalMeasure (fun i ↦ X i ω) (t + k)) (X (t + k) ω) y - G μ (X (t + k) ω) y|)
          Bu P := fun y ↦
        ((integrable_simcKernel_step hG hX.measurable_step (t + k) y).sub
          (integrable_fixedKernel_step (hG μ) hX.measurable_step (t + k) y)).abs.integrableOn
      calc ∑ y : S, |p (k + 1) y - mid y|
          ≤ ∑ y : S, ∫ ω in Bu,
              |G (empiricalMeasure (fun i ↦ X i ω) (t + k)) (X (t + k) ω) y -
                G μ (X (t + k) ω) y| ∂P := Finset.sum_le_sum fun y _ ↦ by
            have hsub := integral_sub (μ := P.restrict Bu) (integrable_simcKernel_step (P := P) hG
              hX.measurable_step (t + k) y).integrableOn (integrable_fixedKernel_step (P := P) (hG
              μ) hX.measurable_step (t + k) y).integrableOn
            have hp1 : p (k + 1) y = ∫ ω in Bu, G (empiricalMeasure (fun i ↦ X i ω) (t + k)) (X (t
              + k) ω) y ∂P := by
              dsimp [p]; rw [← Nat.add_assoc]; exact hX.condProb_step (t + k) y Bu (hBu_comap k)
            exact (congrArg abs ((congrArg₂ (· - ·) hp1 (hmid_int y)).trans hsub.symm)).trans_le
              abs_integral_le_integral_abs
        _ = ∫ ω in Bu, ∑ y : S,
              |G (empiricalMeasure (fun i ↦ X i ω) (t + k)) (X (t + k) ω) y -
                G μ (X (t + k) ω) y| ∂P := (integral_finsetSum Finset.univ fun y _ ↦ hint_abs
                  y).symm
        _ ≤ ∫ _ω in Bu, L_G * (2 * (k : ℝ) / ((t : ℝ) + 1)) ∂P := by
            refine setIntegral_mono_on (integrable_finsetSum _ fun y _ ↦ hint_abs y)
              (integrableOn_const (measure_ne_top P _)) hBu_meas fun ω hω ↦ ?_
            have hemp_u : empiricalMeasure (fun i ↦ X i ω) t = μ := by
              rw [empiricalMeasure_eq_empiricalMeasureOfFintype]; exact congrArg _ hω
            exact ((Finset.single_le_sum (f := fun w ↦ ∑ y : S, |G (empiricalMeasure (fun i ↦ X i
              ω) (t + k)) w y - G μ w y|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ _)).trans (hLip.2 _ _)).trans (mul_le_mul_of_nonneg_left (hemp_u ▸
              l1Dist_empiricalMeasure_add_le (fun i ↦ X i ω) t k) hLip.1.le)
        _ = P.real Bu * (L_G * (2 * (k : ℝ) / ((t : ℝ) + 1))) := by
            rw [setIntegral_const, smul_eq_mul]
    have hterm2 : ∑ y : S, |mid y - P.real Bu * ((G μ) ^ (k + 1)) x y| ≤ ∑ w : S, |p k w - P.real
      Bu * ((G μ) ^ k) x w| := by
      calc ∑ y : S, |mid y - P.real Bu * ((G μ) ^ (k + 1)) x y|
          = ∑ y : S, |∑ w : S, (p k w - P.real Bu * ((G μ) ^ k) x w) * G μ w y| :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ y : S, ∑ w : S, |p k w - P.real Bu * ((G μ) ^ k) x w| * G μ w y := Finset.sum_le_sum
          fun y _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ by rw
          [abs_mul, abs_of_nonneg ((hG μ).nonneg w y)])
        _ = ∑ w : S, |p k w - P.real Bu * ((G μ) ^ k) x w| * ∑ y : S, G μ w y := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ w : S, |p k w - P.real Bu * ((G μ) ^ k) x w| := by simp [(hG μ).row_sum]
    have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hnn : 0 ≤ P.real Bu * (L_G * (2 / ((t : ℝ) + 1))) := mul_nonneg measureReal_nonneg
      (mul_nonneg hLip.1.le (div_nonneg zero_le_two ht_pos.le))
    calc ∑ y : S, |p (k + 1) y - P.real Bu * ((G μ) ^ (k + 1)) x y|
        ≤ (∑ y : S, |p (k + 1) y - mid y|) + ∑ y : S, |mid y - P.real Bu * ((G μ) ^ (k + 1)) x y|
          := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun y _ ↦ by
            simpa using abs_add_le (p (k + 1) y - mid y) (mid y - P.real Bu * ((G μ) ^ (k + 1)) x
              y)
      _ ≤ P.real Bu * (L_G * (2 * (k : ℝ) / ((t : ℝ) + 1))) + P.real Bu * (L_G * ((k : ℝ) ^ 2) *
        (2 / ((t : ℝ) + 1))) := add_le_add hterm1 (hterm2.trans ih)
      _ = ((k : ℝ) ^ 2 + (k : ℝ)) * (P.real Bu * (L_G * (2 / ((t : ℝ) + 1)))) := by ring
      _ ≤ ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 1) * (P.real Bu * (L_G * (2 / ((t : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hnn
      _ = P.real Bu * (L_G * (((k + 1 : ℕ) : ℝ) ^ 2) * (2 / ((t : ℝ) + 1))) := by push_cast; ring
/-- If $G$ is Lipschitz and $\sum_{j=1}^K G(\mu)^j$ has strictly positive entries for every $\mu
\in \mathcal{P}(S)$, then any self-interacting Markov chain driven by $G$ satisfies
`HasEmpiricalNondegeneracy`. -/
theorem hasEmpiricalNondegeneracy_of_uniform_pow_pos {S Ω : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G
    m)) (hLip : IsKernelLipschitz G) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω
    → S} (hX : IsSelfInteractingChain G x₀ P X) {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ (μ :
    ProbabilityMeasure S) (x y : S), 0 < (∑ j ∈ Finset.Icc 1 K, (G μ) ^ j) x y) :
    HasEmpiricalNondegeneracy P X := by
  classical
  obtain ⟨L_G, hLG⟩ := hLip
  have hprob_ne : (Set.univ : Set (ProbabilityMeasure S)).Nonempty := ⟨diracProba
    (Classical.arbitrary S), Set.mem_univ _⟩
  have hex_min : ∀ p : S × S, ∃ c > 0, ∀ μ : ProbabilityMeasure S, c ≤ (∑ j ∈ Finset.Icc 1 K, (G
    μ) ^ j) p.1 p.2 := fun ⟨x, y⟩ ↦ by
    have hpow_cont : ∀ j : ℕ, ∀ a b : S, Continuous (fun μ ↦ ((G μ) ^ j) a b) := by
      intro j; induction j with
      | zero => intro a b; simp only [pow_zero]; exact continuous_const
      | succ m ihm =>
        intro a b; simp_rw [pow_succ, Matrix.mul_apply]
        exact continuous_finsetSum _ fun w _ ↦ (ihm a w).mul (hLG.continuous_apply w b)
    have hf_cont : Continuous (fun μ : ProbabilityMeasure S ↦ (∑ j ∈ Finset.Icc 1 K, (G μ) ^ j) x
      y) := by
      simp_rw [Matrix.sum_apply]; exact continuous_finsetSum _ fun j _ ↦ hpow_cont j x y
    obtain ⟨μ₀, _, hmin⟩ := (isCompact_univ_probabilityMeasure S).exists_isMinOn hprob_ne
      hf_cont.continuousOn
    exact ⟨_, hpos μ₀ x y, fun μ ↦ hmin (Set.mem_univ μ)⟩
  choose cpair hcpair_pos hcpair_le using hex_min
  let γ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty cpair
  have hγ₀_pos : 0 < γ₀ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hcpair_pos p
  have hγ₀_le : ∀ (μ : ProbabilityMeasure S) (x y : S), γ₀ ≤ (∑ j ∈ Finset.Icc 1 K, (G μ) ^ j) x y
    := fun μ x y ↦ (Finset.inf'_le cpair (Finset.mem_univ (x, y))).trans (hcpair_le (x, y) μ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let c : ℝ := γ₀ / (2 * (K : ℝ))
  have hc_pos : 0 < c := div_pos hγ₀_pos (mul_pos zero_lt_two hK_pos)
  have hex_j : ∀ (μ : ProbabilityMeasure S) (x y : S), ∃ j ∈ Finset.Icc 1 K, γ₀ / (K : ℝ) ≤ ((G μ)
    ^ j) x y := fun μ x y ↦ by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hK) hall
    have hcard : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by simp [Nat.card_Icc]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ hK_pos.ne', ← Matrix.sum_apply]
      at hlt
    exact hlt.not_ge (hγ₀_le μ x y)
  have hc_le_half : c ≤ 1 / 2 := by
    let x₁ := Classical.arbitrary S; obtain ⟨j, _, hj⟩ := hex_j (diracProba x₁) x₁ x₁
    have hpow_le_one : ∀ m : ℕ, ∀ a b : S, ((G (diracProba x₁)) ^ m) a b ≤ 1 := by
      intro m; induction m with
      | zero => intro a b; by_cases h : a = b <;> simp [h]
      | succ r ihr =>
        intro a b; rw [pow_succ', Matrix.mul_apply]
        exact (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ihr w b) ((hG _).nonneg a
          w)).trans_eq (by simp [(hG _).row_sum])
    calc c = (γ₀ / (K : ℝ)) / 2 := by dsimp [c]; ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right (hj.trans (hpow_le_one j x₁ x₁)) zero_le_two
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ t ≥ N₀, L_G * ((K : ℝ) ^ 2) * (2 / ((t : ℝ) + 1)) ≤ c := by
    have htend : Tendsto (fun t : ℕ ↦ L_G * ((K : ℝ) ^ 2) * (2 / ((t : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat
        1)).const_mul (L_G * ((K : ℝ) ^ 2))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 c hc_pos)
    exact ⟨N₀, fun t ht ↦ (hN₀ t ht).le⟩
  intro z; let E : ℕ → Set Ω := fun k ↦ {ω | ∀ i ≤ k, X i ω ≠ z}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    have heq : E k = ⋂ i ∈ Finset.range (k + 1), X i ⁻¹' ({z} : Set S)ᶜ := by ext ω; simp [E]
    exact heq ▸ Finset.measurableSet_biInter _ fun i _ ↦ (hX.measurable_step i)
      MeasurableSet.of_discrete
  have hE_block : ∀ t ≥ N₀, P.real (E (t + K)) ≤ (1 - c) * P.real (E t) := fun t ht ↦ by
    let F : Finset (Fin (t + 1) → S) := Finset.univ.filter fun u ↦ ∀ i, u i ≠ z
    let Bu : (Fin (t + 1) → S) → Set Ω := fun u ↦ {ω | (fun i : Fin (t + 1) ↦ X i ω) = u}
    have hBu_meas : ∀ u, MeasurableSet (Bu u) := fun u ↦ (measurable_pi_iff.mpr fun i : Fin (t +
      1) ↦ hX.measurable_step i.1) (measurableSet_singleton u)
    have hBu_disj : Set.PairwiseDisjoint (F : Set (Fin (t + 1) → S)) Bu := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hEt_eq : E t = ⋃ u ∈ F, Bu u := by
      ext ω; simp only [E, F, Bu, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun h ↦ ⟨fun i ↦ X i ω, fun i ↦ h i.1 (Nat.le_of_lt_succ i.2), rfl⟩, fun ⟨u, hu, hEq⟩
        i hi ↦ congrFun hEq ⟨i, Nat.lt_succ_of_le hi⟩ ▸ hu _⟩
    have hEtK_eq : E (t + K) = ⋃ u ∈ F, Bu u ∩ E (t + K) := by
      have hsub : E (t + K) ⊆ E t := fun _ h i hi ↦ h i (hi.trans (Nat.le_add_right t K))
      conv_lhs => rw [← Set.inter_eq_right.mpr hsub, hEt_eq, Set.iUnion₂_inter]
    have hcyl : ∀ u ∈ F, P.real (Bu u ∩ E (t + K)) ≤ (1 - c) * P.real (Bu u) := fun u _ ↦ by
      obtain ⟨j, hj_mem, hj_ge⟩ := hex_j (empiricalMeasureOfFintype u) (u (Fin.last t)) z
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj_mem).2
      have herr : |P.real (Bu u ∩ {ω | X (t + j) ω = z}) - P.real (Bu u) * ((G
        (empiricalMeasureOfFintype u)) ^ j) (u (Fin.last t)) z| ≤ c * P.real (Bu u) := by
        have h1 := (Finset.single_le_sum (f := fun y ↦
          |P.real (Bu u ∩ {ω | X (t + j) ω = y}) -
            P.real (Bu u) * ((G (empiricalMeasureOfFintype u)) ^ j) (u (Fin.last t)) y|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)).trans
          (sum_abs_cylinder_prob_sub_pow_le hG hLG hX u j)
        have h2 : L_G * ((j : ℝ) ^ 2) * (2 / ((t : ℝ) + 1)) ≤ c := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le.mpr hjK)
          2) hLG.1.le) (by positivity)).trans (hN₀ t ht)
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 measureReal_nonneg).trans_eq (mul_comm _ _))
      have hhit : c * P.real (Bu u) ≤ P.real (Bu u ∩ {ω | X (t + j) ω = z}) := by
        have habs := (abs_le.mp herr).1
        have h2c : 2 * c = γ₀ / (K : ℝ) := by dsimp [c]; field_simp [hK_pos.ne']
        have hmul := mul_le_mul_of_nonneg_left hj_ge (measureReal_nonneg (μ := P) (s := Bu u))
        rw [← h2c] at hmul; linarith
      have hdisj : Disjoint (Bu u ∩ E (t + K)) (Bu u ∩ {ω | X (t + j) ω = z}) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 (t + j) (Nat.add_le_add_left hjK t) h2.2
      have hsum_le : P.real (Bu u ∩ E (t + K)) + P.real (Bu u ∩ {ω | X (t + j) ω = z}) ≤ P.real
        (Bu u) := by
        rw [← measureReal_union hdisj ((hBu_meas u).inter ((hX.measurable_step (t + j))
          (measurableSet_singleton z)))]
        exact measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
          (measure_ne_top P _)
      linarith
    rw [hEtK_eq, measureReal_biUnion_finset (fun _ hu₁ _ hu₂ hne ↦ (hBu_disj hu₁ hu₂ hne).mono
      Set.inter_subset_left Set.inter_subset_left) (fun u _ ↦ (hBu_meas u).inter (hE_meas (t +
      K))), hEt_eq, measureReal_biUnion_finset hBu_disj (fun u _ ↦ hBu_meas u), Finset.mul_sum]
    exact Finset.sum_le_sum hcyl
  have hE_decay : ∀ m : ℕ, P.real (E (N₀ + m * K)) ≤ (1 - c) ^ m := fun m ↦ by
    induction m with
    | zero =>
      simp only [Nat.zero_mul, add_zero, pow_zero]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
    | succ m ihm =>
      calc P.real (E (N₀ + (m + 1) * K))
          = P.real (E ((N₀ + m * K) + K)) := by ring_nf
        _ ≤ (1 - c) * P.real (E (N₀ + m * K)) := hE_block (N₀ + m * K) (Nat.le_add_right N₀ _)
        _ ≤ (1 - c) * (1 - c) ^ m := mul_le_mul_of_nonneg_left ihm (by linarith)
        _ = (1 - c) ^ (m + 1) := (pow_succ' (1 - c) m).symm
  let Good : Set Ω := {ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ X i ω) n) z}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_exists_probMass_empiricalMeasure_pos hX.measurable_step z
  have hcompl_sub : ∀ k : ℕ, Goodᶜ ⊆ E k := fun k ω hω i hi hXi ↦ hω ⟨k, by
    rw [probMass_empiricalMeasure]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) (Finset.sum_pos' (fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le
      hi), by simp [hXi]⟩)⟩
  have hcompl_real : P.real Goodᶜ = 0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)) fun m ↦ (measureReal_mono
    (hcompl_sub (N₀ + m * K)) (measure_ne_top P _)).trans (hE_decay m)) measureReal_nonneg
  simpa [Good] using (prob_compl_eq_one_iff hGood_meas.compl).mpr (((ENNReal.toReal_eq_zero_iff
    _).mp hcompl_real).resolve_right (measure_ne_top P _))
/-- If $G$ is Lipschitz and there exists $K \ge 1$ such that $\sum_{j=1}^K G(m_1)\cdots G(m_j) >
0$ entrywise for all $m_1, \ldots, m_K \in \mathcal{P}(S)$, then any self-interacting Markov chain
driven by $G$ satisfies `HasEmpiricalNondegeneracy`. -/
theorem hasEmpiricalNondegeneracy_of_uniform_product_pos {S Ω : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G
    m)) (hLip : IsKernelLipschitz G) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω
    → S} (hX : IsSelfInteractingChain G x₀ P X) {K : ℕ} (hK : 1 ≤ K) (hprod : ∀ (m : Fin K →
    ProbabilityMeasure S) (x y : S), 0 < (∑ j ∈ Finset.Icc 1 K, ((List.ofFn (fun i : Fin K ↦ G (m
    i))).take j).prod) x y) : HasEmpiricalNondegeneracy P X := by
  refine hasEmpiricalNondegeneracy_of_uniform_pow_pos hG hLip hX hK fun μ x y ↦ ?_
  have hdiag := hprod (fun _ ↦ μ) x y
  have heq : (∑ j ∈ Finset.Icc 1 K, ((List.ofFn (fun _ : Fin K ↦ G μ)).take j).prod) = ∑ j ∈
    Finset.Icc 1 K, (G μ) ^ j := Finset.sum_congr rfl fun j hj ↦ by
      rw [List.ofFn_const, List.take_replicate, min_eq_left (Finset.mem_Icc.mp hj).2,
        List.prod_replicate]
  rwa [heq] at hdiag
end LemmaA2

/-! ### 5. Strong Law Fixed Points and Brouwer Fixed-Point Existence -/
section Remark23
private theorem tendsto_cesaro_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun N : ℕ
    ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢; intro ε hε; obtain ⟨N₀, hN₀⟩ := ha (ε / 2) (half_pos hε)
  let C : ℝ := ∑ n ∈ Finset.range N₀, |a n|; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN_ge_N₁ : N₁ ≤ N := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ 1).trans hN))
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  have hsplit := (Finset.sum_range_add_sum_Ico (fun n ↦ |a n|) hN_ge_N₀).symm
  have htail : ∑ n ∈ Finset.Ico N₀ N, |a n| ≤ (N : ℝ) * (ε / 2) := (Finset.sum_le_sum fun n hn ↦
    by
      have := hN₀ n (Finset.mem_Ico.mp hn).1; rw [Real.dist_eq, sub_zero] at this; exact this.le
    ).trans ((by simp : ∑ _n ∈ Finset.Ico N₀ N, (ε / 2) = ((N - N₀ : ℕ) : ℝ) * (ε / 2)).trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N N₀)) (half_pos hε).le))
  have hhead : (N : ℝ)⁻¹ * C < ε / 2 := (inv_mul_lt_iff₀ hN_pos).mpr (by
    have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN_ge_N₁)); linarith)
  calc (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N, a n|
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |a n| := mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hN_pos).le
    _ = (N : ℝ)⁻¹ * C + (N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico N₀ N, |a n| := by rw [hsplit, mul_add]
    _ < ε / 2 + (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 2)) := add_lt_add_of_lt_of_le hhead
      (mul_le_mul_of_nonneg_left htail (inv_pos.mpr hN_pos).le)
    _ = ε := by field_simp [hN_pos.ne']; ring
/-- Almost-sure convergence of empirical measures to a strictly positive limit $\pi^*$ implies
`HasEmpiricalNondegeneracy`. -/
theorem hasEmpiricalNondegeneracy_of_ae_tendsto_empiricalMeasure {S Ω : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace
    Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX_meas : ∀ n : ℕ, Measurable (X
    n)) {πstar : ProbabilityMeasure S} (hpos : IsStrictlyPositiveProb πstar) (hlln : ∀ᵐ ω ∂P,
    Tendsto (fun n ↦ empiricalMeasure (fun i ↦ X i ω) n) atTop (𝓝 πstar)) :
    HasEmpiricalNondegeneracy P X := fun x ↦ by
  rw [← prob_compl_eq_zero_iff (measurableSet_exists_probMass_empiricalMeasure_pos hX_meas x)]
  exact ae_iff.mp (hlln.mono fun _ hω ↦ ((tendsto_order.mp ((tendsto_iff_forall_probMass.mp hω)
    x)).1 0 (hpos x)).exists)
private theorem tendsto_integral_of_ae_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {c C : ℝ}
    (hm : ∀ N, AEStronglyMeasurable (F N) P) (hb : ∀ N ω, |F N ω| ≤ C)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 c)) :
    Tendsto (fun N ↦ ∫ ω, F N ω ∂P) atTop (𝓝 c) := by
  simpa [probReal_univ] using tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (f := fun _ ↦ c) hm (integrable_const C)
    (fun N ↦ Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb N ω) ht
private theorem integral_empirical_step_ident {S Ω : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {G :
    ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X)
    (πstar : ProbabilityMeasure S) (y : S) {N : ℕ} (hN : 1 ≤ N) : (∫ ω, (((N + 1 : ℕ) : ℝ) / (N :
    ℝ)) * probMass (empiricalMeasure (fun i ↦ X i ω) N) y ∂P) = (N : ℝ)⁻¹ * (∫ ω, ({y} : Set
    S).indicator (1 : S → ℝ) (X 0 ω) ∂P) + (∫ ω, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (G
    (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y - G πstar (X n ω) y) ∂P) + (∫ ω, ∑ x : S,
    probMass (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x * G πstar x y ∂P) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hN1_0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hint_ind : ∀ n : ℕ, Integrable (fun ω ↦ ({y} : Set S).indicator (1 : S → ℝ) (X n ω)) P :=
    fun n ↦ (integrable_const 1).indicator ((hX.measurable_step n) (measurableSet_singleton y))
  have hstep_eq : ∀ n : ℕ, (∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X (n + 1) ω) ∂P) = ∫ ω, G
      (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y ∂P := fun n ↦ by
    have hind : (fun ω ↦ ({y} : Set S).indicator (1 : S → ℝ) (X (n + 1) ω)) =
        (X (n + 1) ⁻¹' {y}).indicator 1 :=
      funext fun ω ↦ by by_cases h : X (n + 1) ω = y <;> simp [h]
    rw [hind, integral_indicator_one ((hX.measurable_step (n + 1)) (measurableSet_singleton y))]
    have hcp := hX.condProb_step n y Set.univ ⟨Set.univ, MeasurableSet.univ, rfl⟩
    rw [Set.univ_inter, setIntegral_univ] at hcp; exact hcp
  let g : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y
  let g₁ : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    (G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y - G πstar (X n ω) y)
  let g₂ : Ω → ℝ := fun ω ↦
    ∑ x : S, probMass (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x * G πstar x y
  have hlhs : (∫ ω, (((N + 1 : ℕ) : ℝ) / (N : ℝ)) * probMass (empiricalMeasure (fun i ↦ X i ω) N)
      y ∂P) = (N : ℝ)⁻¹ * (∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X 0 ω) ∂P) + ∫ ω, g ω ∂P := by
    have hpt : (fun ω : Ω ↦ (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
        probMass (empiricalMeasure (fun i ↦ X i ω) N) y) =
        fun ω ↦ (N : ℝ)⁻¹ * ({y} : Set S).indicator (1 : S → ℝ) (X 0 ω) +
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ({y} : Set S).indicator (1 : S → ℝ) (X (n + 1) ω) :=
      funext fun ω ↦ by rw [probMass_empiricalMeasure, Finset.sum_range_succ']; field_simp; ring
    rw [hpt, integral_add ((hint_ind 0).const_mul _)
      ((integrable_finsetSum _ fun n _ ↦ hint_ind (n + 1)).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun n _ ↦ hint_ind (n + 1)]
    congr 1
    have hsum_eq :
        (∑ n ∈ Finset.range N, ∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X (n + 1) ω) ∂P) =
        ∑ n ∈ Finset.range N, ∫ ω, G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y ∂P :=
      Finset.sum_congr rfl fun n _ ↦ hstep_eq n
    exact (congrArg ((N : ℝ)⁻¹ * ·) (hsum_eq.trans
      (integral_finsetSum _ fun n _ ↦ integrable_simcKernel_step hG hX.measurable_step n y).symm)
      ).trans (integral_const_mul (N : ℝ)⁻¹ _).symm
  have hg_eq : g = g₁ + g₂ := funext fun ω ↦ by
    change g ω = g₁ ω + g₂ ω; dsimp [g, g₁, g₂]
    have hexp_state : ∀ n : ℕ, G πstar (X n ω) y =
        ∑ x : S, ({x} : Set S).indicator (1 : S → ℝ) (X n ω) * G πstar x y := fun n ↦ by
      have heq : ∀ x : S, ({x} : Set S).indicator (1 : S → ℝ) (X n ω) * G πstar x y =
          if X n ω = x then G πstar x y else 0 := fun x ↦ by by_cases h : X n ω = x <;> simp [h]
      simp_rw [heq]; simp
    have hsum_emp : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, G πstar (X n ω) y =
        ∑ x : S, probMass (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x * G πstar x y := by
      simp_rw [hexp_state]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [probMass_empiricalMeasure, Nat.sub_add_cancel hN, ← Finset.sum_mul, ← mul_assoc]
    have hsum_add : ∑ n ∈ Finset.range N, G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y =
        (∑ n ∈ Finset.range N,
          (G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y - G πstar (X n ω) y)) +
        ∑ n ∈ Finset.range N, G πstar (X n ω) y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_add, mul_add, hsum_emp]
  have hG_le : ∀ x : S, G πstar x y ≤ 1 := fun x ↦ (Finset.single_le_sum (f := fun z ↦ G πstar x
    z) (fun z _ ↦ (hG πstar).nonneg x z) (Finset.mem_univ y)).trans_eq ((hG πstar).row_sum x)
  have hg₁_int : Integrable g₁ P := (integrable_finsetSum _ fun n _ ↦ (integrable_simcKernel_step
    hG hX.measurable_step n y).sub (integrable_fixedKernel_step (hG πstar) hX.measurable_step n
    y)).const_mul _
  have hg₂_int : Integrable g₂ P := integrable_finsetSum _ fun x _ ↦
    ⟨(((measurable_iff_forall_probMass.mp (measurable_empiricalMeasure (N - 1) fun i _ ↦
      hX.measurable_step i)) x).mul_const _).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probMass_nonneg _ _),
          abs_of_nonneg ((hG πstar).nonneg _ _)]
        exact (mul_le_mul_of_nonneg_left (hG_le x) (probMass_nonneg _ _)).trans
          (by linarith [probMass_le_one (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x]))⟩
  rw [hlhs, show (∫ ω, g ω ∂P) = (∫ ω, g₁ ω ∂P) + ∫ ω, g₂ ω ∂P by
    rw [hg_eq]; exact integral_add hg₁_int hg₂_int, ← add_assoc]
/-- If the empirical measures of a self-interacting Markov chain converge almost surely to $\pi^*$
and $G$ is continuous at $\pi^*$, then $\pi^* G(\pi^*) = \pi^*$. -/
theorem stationary_of_ae_tendsto_empiricalMeasure {S Ω : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {G :
    ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X)
    {πstar : ProbabilityMeasure S} (hcont : ∀ x y : S, ContinuousAt (fun m ↦ G m x y) πstar) (hlln
    : ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeasure (fun i ↦ X i ω) n) atTop (𝓝 πstar)) : ∀ y : S, ∑
    x : S, probMass πstar x * G πstar x y = probMass πstar y := fun y ↦ by
  have hG_le : ∀ m x z, G m x z ≤ 1 := fun m x z ↦ (Finset.single_le_sum (f := fun w ↦ G m x w)
    (fun w _ ↦ (hG m).nonneg x w) (Finset.mem_univ z)).trans_eq ((hG m).row_sum x)
  have hratio : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h1add : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1add.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    push_cast; field_simp [hN0]
  have hlhs_tend := tendsto_integral_of_ae_bounded (P := P) (C := 2)
    (F := fun N ω ↦ (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
      probMass (empiricalMeasure (fun i ↦ X i ω) N) y)
    (fun N ↦ (((measurable_iff_forall_probMass.mp (measurable_empiricalMeasure N fun i _ ↦
      hX.measurable_step i)) y).const_mul _).aestronglyMeasurable)
    (fun N ω ↦ by
      by_cases hN : N = 0
      · simp [hN]
      · have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN)
        have hN1 : ((N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hpos]; push_cast; linarith
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (probMass_nonneg _ _)]
        exact (mul_le_mul_of_nonneg_left (probMass_le_one _ _) (by positivity)).trans (by linarith))
    (hlln.mono fun _ hω ↦ by simpa using hratio.mul ((tendsto_iff_forall_probMass.mp hω) y))
  have hrhs1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X 0 ω)
      ∂P) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul] using tendsto_const_div_atTop_nhds_zero_nat
      (∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X 0 ω) ∂P)
  have hrhs2 := tendsto_integral_of_ae_bounded (P := P) (C := 1) (c := 0)
    (F := fun N ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      (G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y - G πstar (X n ω) y))
    (fun N ↦ ((integrable_finsetSum _ fun n _ ↦ (integrable_simcKernel_step hG hX.measurable_step n
      y).sub (integrable_fixedKernel_step (hG πstar) hX.measurable_step n y)).const_mul _
      ).aestronglyMeasurable)
    (fun N ω ↦ by
      by_cases hN : N = 0
      · simp [hN]
      · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        refine (inv_mul_le_iff₀ hN_pos).mpr ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun n _ ↦ abs_sub_le_iff.mpr
          ⟨by linarith [hG_le (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y,
              (hG πstar).nonneg (X n ω) y],
           by linarith [(hG (empiricalMeasure (fun i ↦ X i ω) n)).nonneg (X n ω) y,
              hG_le πstar (X n ω) y]⟩).trans_eq (by simp))
    (hlln.mono fun ω hω ↦ by
      have ht := tendsto_finsetSum (Finset.univ : Finset S) fun x _ ↦ by
        simpa using ((hcont x y).tendsto.comp hω |>.sub_const (G πstar x y)).abs
      rw [Finset.sum_const_zero] at ht
      exact tendsto_cesaro_zero (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
        (fun _ ↦ by positivity) (fun n ↦ by
          rw [sub_zero, Real.norm_eq_abs]
          exact Finset.single_le_sum
            (f := fun x ↦ |G (empiricalMeasure (fun i ↦ X i ω) n) x y - G πstar x y|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (X n ω))) ht)))
  have hrhs3 := tendsto_integral_of_ae_bounded (P := P) (C := 1)
    (F := fun N ω ↦ ∑ x : S, probMass (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x * G πstar x y)
    (fun N ↦ (Finset.measurable_sum _ fun x _ ↦ (((measurable_iff_forall_probMass.mp
      (measurable_empiricalMeasure (N - 1) fun i _ ↦ hX.measurable_step i)) x).mul_const _)
      ).aestronglyMeasurable)
    (fun N ω ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (probMass_nonneg _ _) ((hG πstar).nonneg _ _))]
      exact (Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hG_le πstar x y) (probMass_nonneg _ _)).trans_eq (by simp))
    (hlln.mono fun _ hω ↦ tendsto_finsetSum _ fun x _ ↦
      (((tendsto_iff_forall_probMass.mp hω) x).comp (tendsto_sub_atTop_nat 1)).mul_const _)
  have hident : (fun N : ℕ ↦ ∫ ω, (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
      probMass (empiricalMeasure (fun i ↦ X i ω) N) y ∂P) =ᶠ[atTop]
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * (∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X 0 ω) ∂P) +
      (∫ ω, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y - G πstar (X n ω) y) ∂P) +
      (∫ ω, ∑ x : S, probMass (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x * G πstar x y ∂P)) :=
    (eventually_ge_atTop 1).mono fun _ hN ↦ integral_empirical_step_ident hG hX πstar y hN
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * (∫ ω, ({y} : Set S).indicator (1 : S → ℝ) (X 0 ω) ∂P) +
      (∫ ω, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (G (empiricalMeasure (fun i ↦ X i ω) n) (X n ω) y - G πstar (X n ω) y) ∂P) +
      (∫ ω, ∑ x : S, probMass (empiricalMeasure (fun i ↦ X i ω) (N - 1)) x * G πstar x y ∂P))
      atTop (𝓝 (∑ x : S, probMass πstar x * G πstar x y)) := by
    simpa using (hrhs1.add hrhs2).add hrhs3
  exact tendsto_nhds_unique (hrhs_tend.congr' hident.symm) hlhs_tend
/-- Nonlinear one-step evolution operator $T(m) = m G(m) \in \mathcal{P}(S)$. -/
noncomputable def simcFixedPointMap {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (m : ProbabilityMeasure S) : ProbabilityMeasure S :=
  sndProb (semiDirectProb m (G m) (hG m))
@[simp] theorem probMass_simcFixedPointMap {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (m : ProbabilityMeasure S) (y : S) :
    probMass (simcFixedPointMap G hG m) y = ∑ x : S, probMass m x * G m x y :=
  probMass_sndProb_semiDirectProb m (G m) (hG m) y
section DiscreteBorel
variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
/-- Almost-sure convergence of empirical measures to a strictly positive $\pi^*$ for a Lipschitz
kernel map $G$ yields both `HasPositiveFixedPoint G` and `HasEmpiricalNondegeneracy P X`. -/
theorem hasPositiveFixedPoint_of_ae_tendsto_empiricalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) {πstar : ProbabilityMeasure S}
    (hpos : IsStrictlyPositiveProb πstar)
    (hlln : ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeasure (fun i ↦ X i ω) n) atTop (𝓝 πstar)) :
    (∀ y : S, ∑ x : S, probMass πstar x * G πstar x y = probMass πstar y) ∧
      HasPositiveFixedPoint G ∧ HasEmpiricalNondegeneracy P X := by
  obtain ⟨_, hLG⟩ := hLip
  have hfix := stationary_of_ae_tendsto_empiricalMeasure hG hX
    (fun x y ↦ (hLG.continuous_apply x y).continuousAt) hlln
  exact ⟨hfix, ⟨πstar, hpos, hfix⟩,
    hasEmpiricalNondegeneracy_of_ae_tendsto_empiricalMeasure hX.measurable_step hpos hlln⟩
/-- Continuity of $T(m) = m G(m)$ on $\mathcal{P}(S)$ whenever all entries of $G$ are continuous. -/
theorem continuous_simcFixedPointMap {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (hcont : ∀ x y : S, Continuous (fun m ↦ G m x y)) :
    Continuous (simcFixedPointMap G hG) := by
  rw [continuous_iff_continuousAt]; intro m₀; rw [ContinuousAt, tendsto_iff_forall_probMass]
  intro y; simp_rw [probMass_simcFixedPointMap]
  exact tendsto_finsetSum _ fun x _ ↦
    ((continuous_probMass x).continuousAt.tendsto).mul ((hcont x y).continuousAt.tendsto)
/-- Brouwer fixed-point existence of $\pi^*$ solving $\pi^* G(\pi^*) = \pi^*$ for continuous $G$. -/
theorem exists_fixedPoint_of_continuous [Nonempty S] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (hcont : ∀ x y : S, Continuous (fun m ↦ G m x y)) :
    ∃ πstar : ProbabilityMeasure S, ∀ y : S, ∑ x : S, probMass πstar x * G πstar x y =
      probMass πstar y := by
  let e := probSimplexHomeomorph S
  let f : C(probSimplex S, probSimplex S) := ⟨fun w ↦ e (simcFixedPointMap G hG (e.symm w)),
    e.continuous.comp ((continuous_simcFixedPointMap hG hcont).comp e.symm.continuous)⟩
  have hne : (probSimplex S).Nonempty :=
    let ⟨x₀⟩ := ‹Nonempty S›; ⟨probVec (diracProba x₀), probVec_mem_probSimplex (diracProba x₀)⟩
  obtain ⟨w, hw⟩ := TauCeti.brouwerFixedPoint_compactConvex (isCompact_probSimplex S)
    (convex_probSimplex S) hne f
  refine ⟨e.symm w, fun y ↦ ?_⟩
  have hT : simcFixedPointMap G hG (e.symm w) = e.symm w := by simpa [f] using congrArg e.symm hw
  rw [← probMass_simcFixedPointMap G hG, hT]
/-- Fixed-point existence $\pi^* G(\pi^*) = \pi^*$ for any Lipschitz stochastic kernel map $G$. -/
theorem exists_fixedPoint_of_isKernelLipschitz [Nonempty S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) : ∃ πstar : ProbabilityMeasure S, ∀ y : S,
      ∑ x : S, probMass πstar x * G πstar x y = probMass πstar y :=
  let ⟨_, hLG⟩ := hLip; exists_fixedPoint_of_continuous hG hLG.continuous_apply
/-- Strictly positive fixed-point existence for Lipschitz pointwise-irreducible $G$. -/
theorem hasPositiveFixedPoint_of_forall_isIrreducible [Nonempty S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (hirr : ∀ m : ProbabilityMeasure S, (G m).IsIrreducible) :
    HasPositiveFixedPoint G := by
  obtain ⟨πstar, hfix⟩ := exists_fixedPoint_of_isKernelLipschitz hG hLip
  exact ⟨πstar, isStrictlyPositiveProb_of_stationary_of_isIrreducible (hG πstar) (hirr πstar)
    hfix, hfix⟩
/-- Combined Brouwer positive fixed-point and uniform multi-step empirical nondegeneracy criterion.
-/
theorem remark_brouwer_positiveFixedPoint_and_nondegeneracy {Ω : Type*} [Nonempty S]
    [DecidableEq S] [MeasurableSpace Ω] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) (hLip : IsKernelLipschitz G)
    (hirr : ∀ m : ProbabilityMeasure S, (G m).IsIrreducible) {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X) {K : ℕ}
    (hK : 1 ≤ K) (hprod : ∀ (m : Fin K → ProbabilityMeasure S) (x y : S), 0 < (∑ j ∈ Finset.Icc 1
      K, ((List.ofFn (fun i : Fin K ↦ G (m i))).take j).prod) x y) :
    HasPositiveFixedPoint G ∧ HasEmpiricalNondegeneracy P X :=
  ⟨hasPositiveFixedPoint_of_forall_isIrreducible hG hLip hirr,
    hasEmpiricalNondegeneracy_of_uniform_product_pos hG hLip hX hK hprod⟩
end DiscreteBorel
end Remark23

/-! ### 6. Quasi-Stationary Distributions and the Aldous–Flannery–Palacios SIMC -/
section QuasiStationaryDistributions
private theorem probVec_ne_zero {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : ProbabilityMeasure S) : probVec π ≠ 0 := fun h0 ↦ by
  cases nonempty_fintype S
  have h1 := sum_probMass π
  have hzero : ∑ x : S, probMass π x = 0 := Finset.sum_eq_zero fun x _ ↦ congrFun h0 x; linarith
private theorem exists_probMass_pos {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : ProbabilityMeasure S) : ∃ x : S, 0 < probMass π x := by
  by_contra! h
  exact probVec_ne_zero π (funext fun x ↦ le_antisymm (h x) (probMass_nonneg π x))
/-- Measurable-singleton instance on `Option S` induced by `Option.measurableEquivSum`. -/
scoped instance instMeasurableSingletonClassOption {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] : MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
        rw [← Set.image_singleton (f := Option.some)]
        exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
/-- Restriction $P^o \in \mathbb{R}^{S \times S}$ of a transition matrix $P$ on `Option S` to the
non-absorbing state space $S$. -/
def subKernel {S : Type*} (P : Matrix (Option S) (Option S) ℝ) : Matrix S S ℝ := Matrix.of fun x y
    ↦ P (some x) (some y)
@[simp] theorem subKernel_apply {S : Type*} (P : Matrix (Option S) (Option S) ℝ) (x y : S) :
    subKernel P x y = P (some x) (some y) := rfl
/-- Pushforward of $\pi \in \mathcal{P}(S)$ to `Option S` supported on `some`. -/
noncomputable def liftProbOption {S : Type*} [MeasurableSpace S] (π : ProbabilityMeasure S) :
    ProbabilityMeasure (Option S) := ⟨(π : Measure S).map Option.some,
    (Measure.isProbabilityMeasure_map_iff Option.measurable_some.aemeasurable).mpr inferInstance⟩
@[simp] theorem probMass_liftProbOption_none {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : ProbabilityMeasure S) : probMass (liftProbOption π) none = 0
    := by
  rw [congrFun (probMass_def _) _, liftProbOption, ProbabilityMeasure.coe_mk,
    map_measureReal_apply Option.measurable_some (measurableSet_singleton none)]
  have hpre : Option.some ⁻¹' ({none} : Set (Option S)) = ∅ := by ext z; simp
  rw [hpre, measureReal_empty]
@[simp] theorem probMass_liftProbOption_some {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (π : ProbabilityMeasure S) (x : S) : probMass (liftProbOption π)
    (some x) = probMass π x := by
  rw [congrFun (probMass_def _) _, liftProbOption, ProbabilityMeasure.coe_mk,
    map_measureReal_apply Option.measurable_some (measurableSet_singleton (some x))]
  have hpre : Option.some ⁻¹' ({some x} : Set (Option S)) = {x} := by ext z; simp
  rw [hpre, ← congrFun (probMass_def π) x]
/-- A probability measure $\pi^* \in \mathcal{P}(S)$ is a quasi-stationary distribution for a
Markov transition matrix $P$ on `Option S` if at every time $n \ge 0$, conditional on
non-absorption $Y_n \ne \mathrm{none}$, the law of $Y_n$ starting from $\pi^*$ equals $\pi^*$. -/
def IsQuasiStationaryDist {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Matrix (Option S) (Option S) ℝ) (hP : IsStochasticMatrix P) (πstar : ProbabilityMeasure
    S) : Prop :=
  let law := markovChainLaw (liftProbOption πstar : Measure (Option S)) (stochasticMatrixToKernel
    P hP)
  ∀ (n : ℕ) (x : S), law.real {ω | ω n = some x} / law.real {ω | ω n ≠ none} = probMass πstar x
private theorem absorbing_none_apply_some {S : Type*} [Fintype S] {P : Matrix (Option S) (Option
    S) ℝ} (hP : IsStochasticMatrix P) (habs : P none none = 1) (y : S) : P none (some y) = 0 := by
  have hsum := hP.row_sum none; rw [Fintype.sum_option, habs] at hsum
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hP.nonneg none (some z)).mp (by linarith) y
    (Finset.mem_univ y)
private theorem pow_some_some_eq_subKernel_pow {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix
    (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P) (habs : P none none = 1) : ∀ n : ℕ, (∀ y
    : S, (P ^ n) none (some y) = 0) ∧ ∀ x y : S, (P ^ n) (some x) (some y) = ((subKernel P) ^ n) x
    y
  | 0 => ⟨fun _ ↦ by simp, fun x y ↦ by by_cases h : x = y <;> simp [h]⟩
  | n + 1 => by
    obtain ⟨ih_none, ih_some⟩ := pow_some_some_eq_subKernel_pow hP habs n
    refine ⟨fun y ↦ ?_, fun x y ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_option, absorbing_none_apply_some hP habs y,
        mul_zero, zero_add]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [ih_none z, zero_mul]
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_option, absorbing_none_apply_some hP habs y,
        mul_zero, zero_add, pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ih_some x z, subKernel_apply]
private theorem markovChainLaw_liftProbOption_real_some {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP :
    IsStochasticMatrix P) (habs : P none none = 1) (π : ProbabilityMeasure S) (n : ℕ) (y : S) :
    (markovChainLaw (liftProbOption π : Measure (Option S)) (stochasticMatrixToKernel P hP)).real
    {ω | ω n = some y} = ∑ x : S, probMass π x * ((subKernel P) ^ n) x y := by
  let κ := stochasticMatrixToKernel P hP; let ν := (liftProbOption π : Measure (Option S))
  let f : S → ℝ := fun x ↦ probMass π x * ((subKernel P) ^ n) x y
  have hf_nn : ∀ x : S, 0 ≤ f x := fun x ↦ mul_nonneg (probMass_nonneg π x)
    (Matrix.pow_apply_nonneg (fun a b ↦ hP.nonneg (some a) (some b)) n x y)
  rw [Measure.real, Measure.markovChainLaw_setOf_apply_eq_comp, Measure.bind_apply
    (measurableSet_singleton (some y)) (κ ^ n).aemeasurable, lintegral_fintype,
    Fintype.sum_option]
  have hnone : ν {none} = 0 := (probMass_eq_zero_iff (liftProbOption π) none).mp
    (probMass_liftProbOption_none π)
  have hterm0 : (κ ^ n) none {some y} * ν {none} = 0 := by rw [hnone, mul_zero]
  have hterm : ∀ x : S, (κ ^ n) (some x) {some y} * ν {some x} = ENNReal.ofReal (f x) := fun x ↦ by
    rw [stochasticMatrixToKernel_pow_apply_singleton, (pow_some_some_eq_subKernel_pow hP habs n).2
      x y, ← ofReal_probMass (liftProbOption π), probMass_liftProbOption_some, mul_comm,
      ENNReal.ofReal_mul (probMass_nonneg π x)]
  rw [hterm0, zero_add, Finset.sum_congr rfl fun x _ ↦ hterm x]
  exact (congrArg ENNReal.toReal (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := f) fun x _
    ↦ hf_nn x).symm).trans (ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hf_nn x))
private theorem markovChainLaw_liftProbOption_real_ne_none {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP :
    IsStochasticMatrix P) (habs : P none none = 1) (π : ProbabilityMeasure S) (n : ℕ) :
    (markovChainLaw (liftProbOption π : Measure (Option S)) (stochasticMatrixToKernel P hP)).real
    {ω | ω n ≠ none} = ∑ y : S, ∑ x : S, probMass π x * ((subKernel P) ^ n) x y := by
  let A : S → Set (ℕ → Option S) := fun y ↦ {ω | ω n = some y}
  have hunion : {ω : ℕ → Option S | ω n ≠ none} = ⋃ y ∈ (Finset.univ : Finset S), A y := by
    ext ω; cases h : ω n <;> simp [A, h]
  have hA_meas : ∀ y : S, MeasurableSet (A y) := fun y ↦ (measurable_pi_apply n : Measurable fun ω
    : ℕ → Option S ↦ ω n) (measurableSet_singleton _)
  rw [hunion, measureReal_biUnion_finset (f := A) (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _
    h1 h2 ↦ hne (Option.some.inj (h1.symm.trans h2))) (fun y _ ↦ hA_meas y)]
  exact Finset.sum_congr rfl fun y _ ↦ markovChainLaw_liftProbOption_real_some hP habs π n y
/-- Left Perron–Frobenius eigenvector characterization of quasi-stationary distributions: $\pi^*$
is a QSD of $P$ if and only if $\pi^* P^o = r \pi^*$ for some $r > 0$. -/
theorem isQuasiStationaryDist_iff_left_eigenvector {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP :
    IsStochasticMatrix P) (habs : P none none = 1) (hirr : (subKernel P).IsIrreducible) (πstar :
    ProbabilityMeasure S) : IsQuasiStationaryDist P hP πstar ↔ ∃ r > 0, ∀ y : S, ∑ x : S, probMass
    πstar x * subKernel P x y = r * probMass πstar y := by
  classical
  constructor
  · intro hqsd
    rw [IsQuasiStationaryDist] at hqsd
    let law := markovChainLaw (liftProbOption πstar : Measure (Option S))
      (stochasticMatrixToKernel P hP)
    let r : ℝ := law.real {ω | ω 1 ≠ none}
    have hr_eq : r = ∑ y : S, ∑ x : S, probMass πstar x * subKernel P x y := by
      simpa [r, pow_one] using markovChainLaw_liftProbOption_real_ne_none hP habs πstar 1
    obtain ⟨x₀, hx₀⟩ := exists_probMass_pos πstar
    obtain ⟨y₀, hy₀⟩ := exists_row_pos_of_isIrreducible hirr x₀
    have hr_pos : 0 < r := hr_eq ▸ Finset.sum_pos' (fun y _ ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (probMass_nonneg πstar x) (hirr.nonneg x y)) ⟨y₀, Finset.mem_univ y₀,
      Finset.sum_pos' (fun x _ ↦ mul_nonneg (probMass_nonneg πstar x) (hirr.nonneg x y₀)) ⟨x₀,
      Finset.mem_univ x₀, mul_pos hx₀ hy₀⟩⟩
    refine ⟨r, hr_pos, fun y ↦ ?_⟩
    have hy : law.real {ω | ω 1 = some y} / r = probMass πstar y := hqsd 1 y
    have hnum : law.real {ω | ω 1 = some y} = ∑ x : S, probMass πstar x * subKernel P x y := by
      simpa [law, pow_one] using markovChainLaw_liftProbOption_real_some hP habs πstar 1 y
    rw [hnum, div_eq_iff hr_pos.ne'] at hy; linarith
  · rintro ⟨r, hr_pos, heig⟩; rw [IsQuasiStationaryDist]; intro n y
    have hpow_eig : ∀ m : ℕ, ∀ z : S, ∑ x : S, probMass πstar x * ((subKernel P) ^ m) x z = r ^ m
      * probMass πstar z := by
      intro m; induction m with
      | zero =>
        intro z; simp only [pow_zero, one_mul, Matrix.one_apply]
        have heq : ∀ x : S, probMass πstar x * (if x = z then (1 : ℝ) else 0) = if x = z then
          probMass πstar x else 0 := fun x ↦ by split_ifs <;> ring
        simp_rw [heq]; simp
      | succ k ih =>
        intro z; simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul, ih, mul_assoc, ← Finset.mul_sum, heig]
    rw [markovChainLaw_liftProbOption_real_some hP habs πstar n y,
      markovChainLaw_liftProbOption_real_ne_none hP habs πstar n]
    simp_rw [hpow_eig n]
    rw [← Finset.mul_sum, sum_probMass πstar, mul_one, mul_div_cancel_left₀ _ (pow_ne_zero n
      hr_pos.ne')]
/-- Every quasi-stationary distribution of an irreducible substochastic block $P^o$ is strictly
positive on $S$. -/
theorem isStrictlyPositiveProb_of_isQuasiStationaryDist {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP :
    IsStochasticMatrix P) (habs : P none none = 1) (hirr : (subKernel P).IsIrreducible) {πstar :
    ProbabilityMeasure S} (hqsd : IsQuasiStationaryDist P hP πstar) : IsStrictlyPositiveProb πstar
    := by
  obtain ⟨r, _, heig⟩ := (isQuasiStationaryDist_iff_left_eigenvector hP habs hirr πstar).mp hqsd
  have hmulVec : (subKernel P)ᵀ *ᵥ probVec πstar = r • probVec πstar := by
    ext y; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using heig y
  exact fun x ↦ hirr.transpose.pos_of_mulVec_eq_smul (probMass_nonneg πstar) (probVec_ne_zero
    πstar) hmulVec x
/-- Existence and uniqueness of the quasi-stationary distribution for any Markov chain on `Option
S` with absorbing state `none` and irreducible restriction `subKernel P`. -/
theorem existsUnique_quasiStationaryDist {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P)
    (habs : P none none = 1) (hirr : (subKernel P).IsIrreducible) : ∃! πstar : ProbabilityMeasure
    S, IsQuasiStationaryDist P hP πstar := by
  obtain ⟨r, hr_pos, v, hv_pos, hv_eig⟩ := hirr.transpose.exists_mulVec_eq_smul
  let s : ℝ := ∑ x : S, v x
  have hs_pos : 0 < s := Finset.sum_pos (fun x _ ↦ hv_pos x) Finset.univ_nonempty
  let πstar : ProbabilityMeasure S := probOfWeights (fun x ↦ v x / s) (fun x ↦ div_nonneg (hv_pos
    x).le hs_pos.le) (by rw [← Finset.sum_div, div_self hs_pos.ne'])
  have hπ_eig : ∀ y : S, ∑ x : S, probMass πstar x * subKernel P x y = r * probMass πstar y := fun
    y ↦ by
      have hterm : ∀ x : S, probMass πstar x * subKernel P x y = (subKernel P x y * v x) / s :=
        fun x ↦ by dsimp [πstar]; rw [probMass_probOfWeights]; ring
      have hy : ∑ x : S, subKernel P x y * v x = r * v y := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hv_eig y
      simp_rw [hterm, ← Finset.sum_div, hy]; dsimp [πstar]; rw [probMass_probOfWeights]; ring
  refine ⟨πstar, (isQuasiStationaryDist_iff_left_eigenvector hP habs hirr πstar).mpr ⟨r, hr_pos,
    hπ_eig⟩, fun π' hπ' ↦ ?_⟩
  obtain ⟨r', _, heig'⟩ := (isQuasiStationaryDist_iff_left_eigenvector hP habs hirr π').mp hπ'
  have hmulVec' : (subKernel P)ᵀ *ᵥ probVec π' = r' • probVec π' := by
    ext y; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using heig' y
  obtain ⟨c, _, hc_eq⟩ := hirr.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hv_pos hv_eig
    (probMass_nonneg π') (probVec_ne_zero π') hmulVec'
  have hc_sum : c * s = 1 := by
    have h1 := sum_probMass π'
    have hmul : ∑ x : S, probMass π' x = c * ∑ x : S, v x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ congrFun hc_eq x
    linarith
  refine ext_probMass fun x ↦ ?_
  dsimp [πstar]
  rw [probMass_probOfWeights, show probMass π' x = c * v x from congrFun hc_eq x, eq_div_iff
    hs_pos.ne']
  calc c * v x * s = (c * s) * v x := by ring
    _ = v x := by rw [hc_sum, one_mul]
/-- Aldous–Flannery–Palacios self-interacting QSD approximation kernel $G(m)_{x, y} = P_{x, y} +
P_{x, 0} m(y)$. -/
noncomputable def qsdSimcKernel {S : Type*} [MeasurableSpace S] (P : Matrix (Option S) (Option S)
    ℝ) (m : ProbabilityMeasure S) : Matrix S S ℝ := Matrix.of fun x y ↦ P (some x) (some y) + P
    (some x) none * probMass m y
@[simp] theorem qsdSimcKernel_apply {S : Type*} [MeasurableSpace S] (P : Matrix (Option S) (Option
    S) ℝ) (m : ProbabilityMeasure S) (x y : S) : qsdSimcKernel P m x y = P (some x) (some y) + P
    (some x) none * probMass m y := rfl
/-- Compatible communication adjacency matrix for `qsdSimcKernel P`, equal to $1$ on pairs $(x,
y)$ where $P_{x, y} + P_{x, 0} > 0$. -/
noncomputable def qsdAdjacency {S : Type*} (P : Matrix (Option S) (Option S) ℝ) : Matrix S S ℝ :=
    Matrix.of fun x y ↦ if 0 < P (some x) (some y) + P (some x) none then 1 else 0
@[simp] theorem qsdAdjacency_apply {S : Type*} (P : Matrix (Option S) (Option S) ℝ) (x y : S) :
    qsdAdjacency P x y = if 0 < P (some x) (some y) + P (some x) none then 1 else 0 := rfl
/-- Every evaluation of `qsdSimcKernel P` is a stochastic matrix on $S$. -/
theorem isStochasticMatrix_qsdSimcKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P)
    (m : ProbabilityMeasure S) : IsStochasticMatrix (qsdSimcKernel P m) := by
  refine ⟨fun x y ↦ add_nonneg (hP.nonneg (some x) (some y)) (mul_nonneg (hP.nonneg (some x) none)
    (probMass_nonneg m y)), fun x ↦ ?_⟩
  simp_rw [qsdSimcKernel_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_probMass m, mul_one, add_comm]
  simpa [Fintype.sum_option] using hP.row_sum (some x)
/-- $\pi^* \in \mathcal{P}(S)$ is a quasi-stationary distribution of $P$ if and only if $\pi^*
G(\pi^*) = \pi^*$ for $G = \mathrm{qsdSimcKernel}\,P$. -/
theorem isQuasiStationaryDist_iff_qsdSimcKernel_fixedPoint {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP :
    IsStochasticMatrix P) (habs : P none none = 1) (hirr : (subKernel P).IsIrreducible) (πstar :
    ProbabilityMeasure S) : IsQuasiStationaryDist P hP πstar ↔ ∀ y : S, ∑ x : S, probMass πstar x
    * qsdSimcKernel P πstar x y = probMass πstar y := by
  rw [isQuasiStationaryDist_iff_left_eigenvector hP habs hirr πstar]
  have hnone_eq : ∀ x : S, P (some x) none = 1 - ∑ z : S, subKernel P x z := fun x ↦ by
    have hrow := hP.row_sum (some x)
    rw [Fintype.sum_option] at hrow; simp_rw [subKernel_apply]; linarith
  constructor
  · rintro ⟨r, _, heig⟩ y
    have hkill : ∑ x : S, probMass πstar x * P (some x) none = 1 - r := by
      simp_rw [hnone_eq, mul_sub, Finset.sum_sub_distrib, mul_one, sum_probMass πstar,
        Finset.mul_sum]
      rw [Finset.sum_comm]; simp_rw [heig, ← Finset.mul_sum, sum_probMass πstar, mul_one]
    simp_rw [qsdSimcKernel_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ x : S, probMass πstar x * P (some x) (some y) = r * probMass πstar y from heig y,
      hkill]; ring
  · intro hfix
    let r : ℝ := 1 - ∑ x : S, probMass πstar x * P (some x) none
    have heig : ∀ y : S, ∑ x : S, probMass πstar x * subKernel P x y = r * probMass πstar y := fun
      y ↦ by
        have hy := hfix y
        have hsum_eq : ∑ x : S, probMass πstar x * qsdSimcKernel P πstar x y = (∑ x : S, probMass
          πstar x * subKernel P x y) + (∑ x : S, probMass πstar x * P (some x) none) * probMass
          πstar y := by
          simp_rw [qsdSimcKernel_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc, ←
            Finset.sum_mul]; rfl
        rw [hsum_eq] at hy; dsimp only [r]; linarith
    obtain ⟨x₀, hx₀⟩ := exists_probMass_pos πstar
    obtain ⟨y₀, hy₀⟩ := exists_row_pos_of_isIrreducible hirr x₀
    have hr_mul : 0 < r * probMass πstar y₀ := (heig y₀) ▸ Finset.sum_pos' (fun x _ ↦ mul_nonneg
      (probMass_nonneg πstar x) (hirr.nonneg x y₀)) ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ hy₀⟩
    have hy₀_pos : 0 < probMass πstar y₀ := lt_of_le_of_ne (probMass_nonneg πstar y₀) fun h0 ↦ by
      rw [← h0, mul_zero] at hr_mul; exact lt_irrefl 0 hr_mul
    exact ⟨r, (mul_pos_iff_of_pos_right hy₀_pos).mp hr_mul, heig⟩
/-- Every SIMC driven by `qsdSimcKernel P` with irreducible `subKernel P` is regular. -/
theorem isRegularSelfInteractingModel_qsdSimcKernel {S Ω : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace
    Ω] {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P) (hirr : (subKernel
    P).IsIrreducible) {x₀ : S} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S} (hX :
    IsSelfInteractingChain (qsdSimcKernel P) x₀ μ X) : IsRegularSelfInteractingModel
    (qsdSimcKernel P) (qsdAdjacency P) x₀ μ X := by
  classical
  have hstoch : ∀ m, IsStochasticMatrix (qsdSimcKernel P m) := isStochasticMatrix_qsdSimcKernel hP
  have hAff : IsKernelAffine (qsdSimcKernel P) := fun κ _ _ m₁ m₂ ↦ by
    ext x y; simp only [qsdSimcKernel_apply, probMass_convexCombProb, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hLip : IsKernelLipschitz (qsdSimcKernel P) := hAff.isKernelLipschitz hstoch
  have hA_adj : IsAdjacencyMatrix (qsdAdjacency P) := fun x y ↦ by
    simp only [qsdAdjacency_apply]; split_ifs <;> simp
  have hA_irr : (qsdAdjacency P).IsIrreducible := isIrreducible_of_pos_imp_pos hirr hA_adj.nonneg
    fun x y hpos ↦ by
      have hsum_pos : 0 < P (some x) (some y) + P (some x) none := add_pos_of_pos_of_nonneg hpos
        (hP.nonneg (some x) none)
      rw [qsdAdjacency_apply, ite_eq_left_iff.mpr fun h ↦ absurd hsum_pos h]; exact zero_lt_one
  have hA_comp : IsCompatibleAdjacency (qsdSimcKernel P) (qsdAdjacency P) := ⟨hA_adj, fun x y h0 m
    ↦ by
      simp only [qsdAdjacency_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_lt] at h0
      have hxy : P (some x) (some y) = 0 := le_antisymm (by linarith [hP.nonneg (some x) none])
        (hP.nonneg (some x) (some y))
      have hx0 : P (some x) none = 0 := le_antisymm (by linarith [hP.nonneg (some x) (some y)])
        (hP.nonneg (some x) none)
      simp [qsdSimcKernel_apply, hxy, hx0]⟩
  have hcomm : HasCommunicationStructure (qsdSimcKernel P) (qsdAdjacency P) := by
    let suppFin := (posSupport (qsdAdjacency P)).toFinite.toFinset
    have hsupp_ne : suppFin.Nonempty := by
      let x₁ := Classical.arbitrary S
      obtain ⟨y₁, hy₁⟩ := exists_row_pos_of_isIrreducible hA_irr x₁
      exact ⟨(x₁, y₁), (Set.Finite.mem_toFinset _).mpr ((hA_adj x₁ y₁).resolve_left fun h0 ↦ by
        linarith)⟩
    let δ₀ : ℝ := suppFin.inf' hsupp_ne (fun p ↦ P (some p.1) (some p.2) + P (some p.1) none)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p hp ↦ by
      have hmem : qsdAdjacency P p.1 p.2 = 1 := (Set.Finite.mem_toFinset _).mp hp
      simpa only [qsdAdjacency_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] using hmem
    refine ⟨hA_adj, hA_irr, hA_comp, δ₀, hδ₀_pos, fun x y hxy m ↦ ?_⟩
    calc δ₀ * minProbMass m
        ≤ (P (some x) (some y) + P (some x) none) * minProbMass m := mul_le_mul_of_nonneg_right
          (Finset.inf'_le _ ((Set.Finite.mem_toFinset _).mpr hxy)) (minProbMass_nonneg m)
      _ = P (some x) (some y) * minProbMass m + P (some x) none * minProbMass m := add_mul _ _ _
      _ ≤ P (some x) (some y) * 1 + P (some x) none * probMass m y := add_le_add
        (mul_le_mul_of_nonneg_left (minProbMass_le_one m) (hP.nonneg (some x) (some y)))
        (mul_le_mul_of_nonneg_left (minProbMass_le m y) (hP.nonneg (some x) none))
      _ = qsdSimcKernel P m x y := by simp
  have hG_irr : ∀ m : ProbabilityMeasure S, (qsdSimcKernel P m).IsIrreducible := fun m ↦
    isIrreducible_of_pos_imp_pos hirr (hstoch m).nonneg fun x y hpos ↦ add_pos_of_pos_of_nonneg
    hpos (mul_nonneg (hP.nonneg (some x) none) (probMass_nonneg m y))
  have hpow_dom : ∀ (m : ProbabilityMeasure S) (j : ℕ) (x y : S), ((subKernel P) ^ j) x y ≤
    ((qsdSimcKernel P m) ^ j) x y := by
    intro m j; induction j with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x y; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun z _ ↦ mul_le_mul (ih x z) ?_ (hirr.nonneg z y)
        (Matrix.pow_apply_nonneg (hstoch m).nonneg k x z)
      simp only [subKernel_apply, qsdSimcKernel_apply]
      linarith [mul_nonneg (hP.nonneg (some z) none) (probMass_nonneg m y)]
  exact ⟨hstoch, hX, hAff, hcomm, hasPositiveFixedPoint_of_forall_isIrreducible hstoch hLip
    hG_irr, hasEmpiricalNondegeneracy_of_uniform_pow_pos hstoch hLip hX Fintype.card_pos fun m x y
    ↦ lt_of_lt_of_le (sum_pow_pos_of_isIrreducible hirr x y) (by
        simp_rw [Matrix.sum_apply]; exact Finset.sum_le_sum fun j _ ↦ hpow_dom m j x y)⟩
/-- Canonical path-space instantiation of `IsRegularSelfInteractingModel` for `qsdSimcKernel P`.
-/
theorem isRegularSelfInteractingModel_qsdSimcKernel_canonical {S : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {P : Matrix
    (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P) (hirr : (subKernel P).IsIrreducible) (x₀
    : S) : IsRegularSelfInteractingModel (qsdSimcKernel P) (qsdAdjacency P) x₀ (simcCanonicalLaw
    (qsdSimcKernel P) (isStochasticMatrix_qsdSimcKernel hP) x₀) (fun n ω ↦ ω n) :=
    isRegularSelfInteractingModel_qsdSimcKernel hP hirr (isSelfInteractingChain_canonical
    (qsdSimcKernel P) (isStochasticMatrix_qsdSimcKernel hP) x₀)
end QuasiStationaryDistributions
end Papers.arxiv_2304_01384
