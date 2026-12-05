module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Papers.arxiv_2305_07013.BivariatePID

import TauCeti.Geometry.Convex.ConvexSpace.NNReal

/-!
# Multinomial Observation Channels, Broadcast Measures, and Thinned Simplex

This module formalizes the multinomial observation channel $n \mapsto \mathrm{Multinomial}(n,
\mathbf{p})$, the conditionally independent multinomial broadcast measure on
$\mathbb{N} \times (\mathrm{Fin}\, s_Y \to \mathbb{N}) \times (\mathrm{Fin}\, s_Z \to \mathbb{N})$,
simplex construction `mkStdSimplex`, the last class index `lastClassIdx`, the $(k_2 - 1)$-prefix
projection `prefixProj`, and the thinned probability simplex vector $\mathbf{q}^*$
(`thinnedSimplex`) with its complementary-mass identity from Section II-A (eq. (8)) and Section IV
of Chaitanya Goswami, Amanda Merkley, and Pulkit Grover, *Computing Unique Information for
Poisson and Multinomial Systems* (`arXiv:2305.07013v1`). Sub-vector thinning and Theorem 2 are
formalized in `Papers.arxiv_2305_07013.MultinomialThinning` and
`Papers.arxiv_2305_07013.MultinomialSystem`.

## Main declarations

* `Papers.arxiv_2305_07013.mkStdSimplex`: constructor for `StdSimplex ℝ≥0 ι` from nonnegative
  weights summing to `1`.
* `Papers.arxiv_2305_07013.multinomialChannelKernel`,
  `Papers.arxiv_2305_07013.multinomialChannelKernel_real_singleton`,
  `Papers.arxiv_2305_07013.multinomialBroadcastMeasure`:
  the multinomial observation channel $n \mapsto \mathrm{Multinomial}(n, \mathbf{p})$ and the
  conditionally independent multinomial broadcast measure.
* `Papers.arxiv_2305_07013.lastClassIdx`, `Papers.arxiv_2305_07013.prefixProj`,
  `Papers.arxiv_2305_07013.thinnedSimplex`,
  `Papers.arxiv_2305_07013.thinnedSimplex_weights_last_eq_compl_add`,
  `Papers.arxiv_2305_07013.coe_thinnedSimplex_weights_last`:
  the $k_2$-th class index, the $(k_2 - 1)$-prefix projection, the thinned probability vector
  $\mathbf{q}^*$, and its complementary-mass identity.

## Source correspondence

* Section II-A, eq. (8) (`\label{eq:poisson:multinomial_defn}`, lines 361–370):
  `Papers.arxiv_2305_07013.multinomialChannelKernel`,
  `Papers.arxiv_2305_07013.multinomialChannelKernel_real_singleton`.
* Section IV (`\label{sec:multinomial}`, lines 620–634):
  `Papers.arxiv_2305_07013.multinomialBroadcastMeasure`,
  `Papers.arxiv_2305_07013.lastClassIdx`, `Papers.arxiv_2305_07013.prefixProj`,
  `Papers.arxiv_2305_07013.thinnedSimplex`,
  `Papers.arxiv_2305_07013.thinnedSimplex_weights_last_eq_compl_add`.

## Formalization Notes

None.
-/

public section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_07013

/-! ### Multinomial observation channel and broadcast measure -/

section MultinomialChannel

/-- Construct an element of `StdSimplex ℝ≥0 ι` from nonnegative weights summing to `1`. -/
noncomputable def mkStdSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) : StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg _ := zero_le
  total := by simpa [Finsupp.sum_fintype] using hw

@[simp]
theorem mkStdSimplex_weights_apply {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) (i : ι) : (mkStdSimplex w hw).weights i = w i := by
  simp [mkStdSimplex]

/-- The **multinomial observation channel kernel** $n \mapsto \mathrm{Multinomial}(n, \mathbf{p})$
mapping a non-negative integer count $n \in \mathbb{N}$ to a categorical count vector in
$\iota \to \mathbb{N}$. -/
noncomputable def multinomialChannelKernel {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) : Kernel ℕ (ι → ℕ) where
  toFun n := TauCeti.Probability.multinomialMeasure n p
  measurable' := Measurable.of_discrete

@[simp, grind =]
theorem multinomialChannelKernel_apply {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (n : ℕ) :
    multinomialChannelKernel p n = TauCeti.Probability.multinomialMeasure n p := by
  rfl

/-- Every multinomial observation channel `multinomialChannelKernel p` is a Markov kernel. -/
instance isMarkovKernel_multinomialChannelKernel {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) : IsMarkovKernel (multinomialChannelKernel p) :=
  ⟨fun n ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n p⟩

/-- Factorial probability mass function of `multinomialChannelKernel p n` at singleton `{k}`. -/
theorem multinomialChannelKernel_real_singleton {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (n : ℕ) (k : ι → ℕ) :
    (multinomialChannelKernel p n).real {k} =
      if ∑ i, k i = n then
        ((n.factorial : ℝ) / (∏ i, ((k i).factorial : ℝ))) * (∏ i, (p.weights i : ℝ) ^ k i)
      else 0 := by
  rw [multinomialChannelKernel_apply, TauCeti.Probability.multinomialMeasure_real_singleton]

/-- The canonical **multinomial broadcast measure** on
$\mathbb{N} \times (\mathrm{Fin}\, s_Y \to \mathbb{N}) \times (\mathrm{Fin}\, s_Z \to \mathbb{N})$
with message prior $\mu_M$ and conditionally independent channels
$\mathrm{Multinomial}(m, \mathbf{p}_Y)$ and $\mathrm{Multinomial}(m, \mathbf{p}_Z)$. -/
noncomputable def multinomialBroadcastMeasure (μM : Measure ℕ) {sY sZ : ℕ}
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    Measure (ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ)) :=
  μM.compProd ((multinomialChannelKernel pY).prod (multinomialChannelKernel pZ))

/-- Definitional unfolding of `multinomialBroadcastMeasure`. -/
theorem multinomialBroadcastMeasure_def (μM : Measure ℕ) {sY sZ : ℕ}
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    multinomialBroadcastMeasure μM pY pZ =
      μM.compProd ((multinomialChannelKernel pY).prod (multinomialChannelKernel pZ)) := by
  rfl

/-- When $\mu_M$ is a probability measure on $\mathbb{N}$, `multinomialBroadcastMeasure μM pY pZ`
is a joint probability measure. -/
instance isProbabilityMeasure_multinomialBroadcastMeasure (μM : Measure ℕ)
    [IsProbabilityMeasure μM] {sY sZ : ℕ} (pY : StdSimplex ℝ≥0 (Fin sY))
    (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    IsProbabilityMeasure (multinomialBroadcastMeasure μM pY pZ) := by
  rw [multinomialBroadcastMeasure_def]; infer_instance

@[simp]
theorem marginalMY_multinomialBroadcastMeasure (μM : Measure ℕ) [SFinite μM] {sY sZ : ℕ}
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    marginalMY (multinomialBroadcastMeasure μM pY pZ) =
      μM.compProd (multinomialChannelKernel pY) := by
  ext s hs
  rw [marginalMY_def, multinomialBroadcastMeasure_def, Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs]
  refine lintegral_congr fun m ↦ ?_
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure m pZ) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure m pZ
  have hpre :
      Prod.mk m ⁻¹' ((fun w : ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ) ↦ (w.1, w.2.1)) ⁻¹' s) =
        (Prod.mk m ⁻¹' s) ×ˢ Set.univ := by ext ⟨y, z⟩; simp
  rw [hpre, Kernel.prod_apply, Measure.prod_prod]; simp

@[simp]
theorem marginalMZ_multinomialBroadcastMeasure (μM : Measure ℕ) [SFinite μM] {sY sZ : ℕ}
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    marginalMZ (multinomialBroadcastMeasure μM pY pZ) =
      μM.compProd (multinomialChannelKernel pZ) := by
  ext s hs
  rw [marginalMZ_def, multinomialBroadcastMeasure_def, Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs]
  refine lintegral_congr fun m ↦ ?_
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure m pY) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure m pY
  have hpre :
      Prod.mk m ⁻¹' ((fun w : ℕ × (Fin sY → ℕ) × (Fin sZ → ℕ) ↦ (w.1, w.2.2)) ⁻¹' s) =
        Set.univ ×ˢ (Prod.mk m ⁻¹' s) := by ext ⟨y, z⟩; simp
  rw [hpre, Kernel.prod_apply, Measure.prod_prod]; simp

@[simp]
theorem marginalM_multinomialBroadcastMeasure (μM : Measure ℕ) [SFinite μM] {sY sZ : ℕ}
    (pY : StdSimplex ℝ≥0 (Fin sY)) (pZ : StdSimplex ℝ≥0 (Fin sZ)) :
    marginalM (multinomialBroadcastMeasure μM pY pZ) = μM := by
  rw [← marginalMY_fst, marginalMY_multinomialBroadcastMeasure, Measure.fst_compProd]

end MultinomialChannel

/-! ### Last class index, $(k_2 - 1)$-prefix projection, and thinned simplex $\mathbf{q}^*$ -/

section ThinnedSimplex

/-- The last class index $\langle k_2 - 1, \dots \rangle \in \mathrm{Fin}\, k_2$ (`1 ≤ k₂`),
corresponding to 1-indexed class $k_2$ in `\label{eq:multinomial_distribution}`. -/
def lastClassIdx {k₂ : ℕ} (hk₂ : 1 ≤ k₂) : Fin k₂ := ⟨k₂ - 1, Nat.sub_lt hk₂ zero_lt_one⟩

/-- Definitional unfolding of `lastClassIdx`. -/
theorem lastClassIdx_def {k₂ : ℕ} (hk₂ : 1 ≤ k₂) :
    lastClassIdx hk₂ = ⟨k₂ - 1, Nat.sub_lt hk₂ zero_lt_one⟩ := by
  rfl

@[simp]
theorem val_lastClassIdx {k₂ : ℕ} (hk₂ : 1 ≤ k₂) : (lastClassIdx hk₂).1 = k₂ - 1 := by
  rfl

theorem ne_lastClassIdx_iff_val_lt {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (i : Fin k₂) :
    i ≠ lastClassIdx hk₂ ↔ i.1 < k₂ - 1 := by
  rw [ne_eq, Fin.ext_iff, val_lastClassIdx]; omega

/-- Projection of a $k_2$-class vector onto its first $k_2 - 1$ coordinates (`1 ≤ k₂`). -/
def prefixProj {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (z : Fin k₂ → ℕ) : Fin (k₂ - 1) → ℕ :=
  fun i ↦ z ⟨i.1, i.2.trans (Nat.sub_lt hk₂ zero_lt_one)⟩

/-- Definitional unfolding of `prefixProj`. -/
theorem prefixProj_def {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (z : Fin k₂ → ℕ) :
    prefixProj hk₂ z = fun i ↦ z ⟨i.1, i.2.trans (Nat.sub_lt hk₂ zero_lt_one)⟩ := by
  rfl

@[simp]
theorem prefixProj_apply {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (z : Fin k₂ → ℕ) (i : Fin (k₂ - 1)) :
    prefixProj hk₂ z i = z ⟨i.1, i.2.trans (Nat.sub_lt hk₂ zero_lt_one)⟩ := by
  rfl

private lemma sum_sub_le_one {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) (s : Finset (Fin n)) :
    ∑ i ∈ s, p.weights i ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le).trans_eq p.total_of_fintype

private lemma thinnedWeights_sum_eq_one {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (p : StdSimplex ℝ≥0 (Fin k₁)) (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    (∑ i : Fin k₂,
        if i = lastClassIdx hk₂ then
          1 - (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l)
        else (∑ j ∈ I, p.weights j) * q.weights i) = 1 := by
  have hprod_le :
      (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l) ≤ 1 :=
    (mul_le_mul (sum_sub_le_one p I) (sum_sub_le_one q _) zero_le zero_le_one).trans_eq (mul_one 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastClassIdx hk₂))]
  simp only [↓reduceIte]
  have herase :
      (∑ i ∈ Finset.univ.erase (lastClassIdx hk₂),
          if i = lastClassIdx hk₂ then
            1 - (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l)
          else (∑ j ∈ I, p.weights j) * q.weights i) =
        (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [herase, tsub_add_cancel_of_le hprod_le]

/-- The **thinned probability simplex vector** $\mathbf{q}^* \in \Delta_{k_2 - 1}$: for $i \ne k_2$,
$q_i^* = (\sum_{j \in \mathcal{I}} p_j) q_i$, and for $i = k_2$,
$q_{k_2}^* = 1 - (\sum_{j \in \mathcal{I}} p_j) \sum_{l \ne k_2} q_l$. -/
noncomputable def thinnedSimplex {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (p : StdSimplex ℝ≥0 (Fin k₁))
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) : StdSimplex ℝ≥0 (Fin k₂) :=
  mkStdSimplex
    (fun i ↦
      if i = lastClassIdx hk₂ then
        1 - (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l)
      else (∑ j ∈ I, p.weights j) * q.weights i)
    (thinnedWeights_sum_eq_one hk₂ p I q)

theorem thinnedSimplex_weights_apply {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (p : StdSimplex ℝ≥0 (Fin k₁))
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) (i : Fin k₂) :
    (thinnedSimplex hk₂ p I q).weights i =
      if i = lastClassIdx hk₂ then
        1 - (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l)
      else (∑ j ∈ I, p.weights j) * q.weights i := by
  simp [thinnedSimplex]

theorem thinnedSimplex_weights_of_ne {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (p : StdSimplex ℝ≥0 (Fin k₁))
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) {i : Fin k₂}
    (hi : i ≠ lastClassIdx hk₂) :
    (thinnedSimplex hk₂ p I q).weights i = (∑ j ∈ I, p.weights j) * q.weights i := by
  simp [thinnedSimplex_weights_apply, hi]

@[simp]
theorem thinnedSimplex_weights_last {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (p : StdSimplex ℝ≥0 (Fin k₁))
    (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    (thinnedSimplex hk₂ p I q).weights (lastClassIdx hk₂) =
      1 - (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l) := by
  simp [thinnedSimplex_weights_apply]

/-- Subtraction-free complementary-mass decomposition of the last thinned class probability:
$q_{k_2}^* = \sum_{j \in \mathcal{I}^c} p_j + (\sum_{j \in \mathcal{I}} p_j) q_{k_2}$ in `ℝ≥0`. -/
theorem thinnedSimplex_weights_last_eq_compl_add {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (p : StdSimplex ℝ≥0 (Fin k₁)) (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    (thinnedSimplex hk₂ p I q).weights (lastClassIdx hk₂) =
      (∑ j ∈ Iᶜ, p.weights j) + (∑ j ∈ I, p.weights j) * q.weights (lastClassIdx hk₂) := by
  rw [thinnedSimplex_weights_last]
  refine tsub_eq_of_eq_add ?_
  calc
    1 = (∑ j ∈ Iᶜ, p.weights j) + ∑ j ∈ I, p.weights j :=
      p.total_of_fintype.symm.trans (Finset.sum_compl_add_sum I p.weights).symm
    _ = (∑ j ∈ Iᶜ, p.weights j) +
        (∑ j ∈ I, p.weights j) *
          (q.weights (lastClassIdx hk₂) +
            ∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l) := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ (lastClassIdx hk₂)), q.total_of_fintype,
        mul_one]
    _ = ((∑ j ∈ Iᶜ, p.weights j) + (∑ j ∈ I, p.weights j) * q.weights (lastClassIdx hk₂)) +
        (∑ j ∈ I, p.weights j) * (∑ l ∈ Finset.univ.erase (lastClassIdx hk₂), q.weights l) := by
      rw [mul_add, add_assoc]

/-- Real-valued complementary-mass identity for the last thinned class probability:
$q_{k_2}^* = \sum_{j \in \mathcal{I}^c} p_j + (\sum_{j \in \mathcal{I}} p_j) q_{k_2}$. -/
theorem coe_thinnedSimplex_weights_last {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (p : StdSimplex ℝ≥0 (Fin k₁)) (I : Finset (Fin k₁)) (q : StdSimplex ℝ≥0 (Fin k₂)) :
    ((thinnedSimplex hk₂ p I q).weights (lastClassIdx hk₂) : ℝ) =
      (∑ j ∈ Iᶜ, (p.weights j : ℝ)) +
        (∑ j ∈ I, (p.weights j : ℝ)) * (q.weights (lastClassIdx hk₂) : ℝ) := by
  exact_mod_cast thinnedSimplex_weights_last_eq_compl_add hk₂ p I q

end ThinnedSimplex

end Papers.arxiv_2305_07013
