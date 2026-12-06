module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Probabilistic Bounds
   for Data Storage with Feature Selection and Undersampling", arXiv:2309.13653 (v1),
   https://arxiv.org/abs/2309.13653. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13653.Defs
public import PaperLib.Combinatorics.Domination.MultiDomination
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Neighbourhood Domination, Concentration, and Lovász Local Lemma Bounds

This module formalizes the deterministic and probabilistic graph-domination bounds of Section 3
(`msast_prob_bds_str.tex:347-451`) of Ghurumuruhan Ganesan,
*"Probabilistic Bounds for Data Storage with Feature Selection and Undersampling"*
(`arXiv:2309.13653v1`), building on `Papers.«arxiv-2309.13653».Defs` under standard Lean axioms:

1. **Neighbourhood domination API and minimum size $M_n(\theta)$**:
   monotonicity, antitone dependence on $\theta$, connection to ordinary graph domination
   `SimpleGraph.IsDominatingSet`, and attainment/characterization of $M_n(\theta)$
   (`minNeighborhoodDominatingSize H θ`).
2. **Deviation bounds for independent Bernoulli sums and the Lovász Local Lemma**:
   one-sided and two-sided $\exp(-(\gamma^2 / 4)\theta_r)$ multiplicative Chernoff bounds for
   independent Bernoulli / $[0, 1]$-valued random variables (`0 < \mathbb{E}[S_r]`, Lemma 1(a),
   `msast_prob_bds_str.tex:378-382`) and the asymmetric Lovász Local Lemma product avoidance
   lower bound (Lemma 1(b), `msast_prob_bds_str.tex:383-385`).
3. **Deterministic and probabilistic bounds on $M_n(\theta)$**:
   the $3$-far neighborhood-disjointness lower bounds, the division-free and `0 < H.maxDegree`
   guarded deterministic degree lower bounds $\theta \delta n / \Delta^2 \le |T|$ (and sharper
   $\theta \delta n / \Delta \le |T|$), and the probabilistic upper bound establishing a
   $\theta$-neighbourhood dominating set of size at most $(\theta + 2\eta)n$ under
   $4\Delta^2 e^{-z\delta} \le 1$ and $e^{-z} + 2e^{-z\delta} < 1$ with
   $z = \eta^2(\theta + \eta)/4$ (Theorem 2(a), `msast_prob_bds_str.tex:362-367`).

## Main declarations

- `Papers.«arxiv-2309.13653».isNeighborhoodDominatingSet_iff_degree`,
  `Papers.«arxiv-2309.13653».isNeighborhoodDominatingSet_univ`,
  `Papers.«arxiv-2309.13653».IsNeighborhoodDominatingSet.mono`,
  `Papers.«arxiv-2309.13653».IsNeighborhoodDominatingSet.anti_theta`,
  `Papers.«arxiv-2309.13653».IsNeighborhoodDominatingSet.isDominatingSet`,
  `Papers.«arxiv-2309.13653».exists_isNeighborhoodDominatingSet_card_eq_min`,
  `Papers.«arxiv-2309.13653».minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet`,
  `Papers.«arxiv-2309.13653».le_minNeighborhoodDominatingSize_iff`:
  $\theta$-neighbourhood dominating set API and minimum size $M_n(\theta)$.
- `Papers.«arxiv-2309.13653».measureReal_sum_ge_one_add_mul_le_exp_div_four`,
  `Papers.«arxiv-2309.13653».measureReal_sum_le_one_sub_mul_le_exp_div_four`,
  `Papers.«arxiv-2309.13653».measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four`,
  `Papers.«arxiv-2309.13653».bernoulli_sum_concentration_bound`,
  `Papers.«arxiv-2309.13653».asymmetric_lovasz_local_lemma_avoidance`:
  Lemma 1(a) and Lemma 1(b) (`msast_prob_bds_str.tex:378-385`).
- `Papers.«arxiv-2309.13653».sum_mul_relDegree_le_card_of_pairwiseDisjoint_neighborSet`,
  `Papers.«arxiv-2309.13653».card_ge_theta_mul_minDegree_of_pairwiseDisjoint_neighborSet`,
  `Papers.«arxiv-2309.13653».card_mul_maxDegree_ge_theta_mul_minDegree_mul_card`,
  `Papers.«arxiv-2309.13653».card_mul_maxDegree_sq_ge_theta_mul_minDegree_mul_card`,
  `Papers.arxiv_2309_13653.card_ge_theta_mul_minDegree_div_maxDegree`,
  `Papers.arxiv_2309_13653.card_ge_theta_mul_minDegree_div_maxDegree_sq`,
  `minNeighborhoodDominatingSize_mul_maxDegree_ge_theta_mul_minDegree_mul_card`,
  `minNeighborhoodDominatingSize_mul_maxDegree_sq_ge_theta_mul_minDegree_mul_card`,
  `Papers.arxiv_2309_13653.minNeighborhoodDominatingSize_ge_theta_mul_minDegree_div_maxDegree_sq`,
  `Papers.arxiv_2309_13653.exists_isNeighborhoodDominatingSet_card_le`,
  `Papers.arxiv_2309_13653.minNeighborhoodDominatingSize_le_add_two_mul_eta`:
  Theorem 2(a) (`msast_prob_bds_str.tex:362-367`).
-/

public section

namespace Papers.arxiv_2309_13653

open Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Neighbourhood Domination API and Minimum Size $M_n(\theta)$ -/

section NeighborhoodDomination

variable {V : Type*} [Fintype V]

/-- Under decidable equality and adjacency, `H.relDegree v T` equals `#(H.neighborFinset v ∩ T)`. -/
theorem relDegree_eq_card_neighborFinset_inter [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) (T : Finset V) :
    H.relDegree v T = #(H.neighborFinset v ∩ T) := by
  rw [H.relDegree_eq_card_filter v T]
  congr 1; ext u; simp [mem_neighborFinset, and_comm]

/-- Under decidable equality and adjacency, `T` is a $\theta$-neighbourhood dominating set of `H`
if and only if `θ * (H.degree v : ℝ) ≤ (#(H.neighborFinset v ∩ T) : ℝ)` for every `v : V`. -/
theorem isNeighborhoodDominatingSet_iff_degree [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (θ : ℝ) (T : Finset V) :
    IsNeighborhoodDominatingSet H θ T ↔
      ∀ v : V, θ * (H.degree v : ℝ) ≤ (#(H.neighborFinset v ∩ T) : ℝ) := by
  rw [isNeighborhoodDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [H.relDegree_univ v, relDegree_eq_card_neighborFinset_inter H v T]

/-- For `θ ≤ 0`, every vertex subset `T` is a $\theta$-neighbourhood dominating set. -/
theorem isNeighborhoodDominatingSet_of_nonpos (H : SimpleGraph V) {θ : ℝ} (hθ : θ ≤ 0)
    (T : Finset V) : IsNeighborhoodDominatingSet H θ T :=
  isNeighborhoodDominatingSet_iff.mpr fun _ ↦
    (mul_nonpos_of_nonpos_of_nonneg hθ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

/-- For `θ ≤ 1`, the full vertex set `Finset.univ` is a $\theta$-neighbourhood dominating set. -/
theorem isNeighborhoodDominatingSet_univ (H : SimpleGraph V) {θ : ℝ} (hθ : θ ≤ 1) :
    IsNeighborhoodDominatingSet H θ Finset.univ :=
  isNeighborhoodDominatingSet_iff.mpr fun v ↦ by
    simpa using mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (H.relDegree v Finset.univ))

/-- Neighbourhood domination is upward closed under subset inclusion `T₁ ⊆ T₂`. -/
theorem IsNeighborhoodDominatingSet.mono {H : SimpleGraph V} {θ : ℝ} {T₁ T₂ : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T₁) (hsub : T₁ ⊆ T₂) :
    IsNeighborhoodDominatingSet H θ T₂ :=
  isNeighborhoodDominatingSet_iff.mpr fun v ↦
    (isNeighborhoodDominatingSet_iff.mp hT v).trans (Nat.cast_le.mpr (H.relDegree_mono v hsub))

/-- Neighbourhood domination is antitone in the fraction parameter `θ`. -/
theorem IsNeighborhoodDominatingSet.anti_theta {H : SimpleGraph V} {θ₁ θ₂ : ℝ} {T : Finset V}
    (hθ : θ₁ ≤ θ₂) (hT : IsNeighborhoodDominatingSet H θ₂ T) :
    IsNeighborhoodDominatingSet H θ₁ T :=
  isNeighborhoodDominatingSet_iff.mpr fun v ↦
    (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)).trans
      (isNeighborhoodDominatingSet_iff.mp hT v)

/-- If `T` is a $\theta$-neighbourhood dominating set with `0 < θ`, then every vertex `v` having
at least one neighbor in `H` has at least one neighbor in `T`. -/
theorem IsNeighborhoodDominatingSet.one_le_relDegree {H : SimpleGraph V} {θ : ℝ} {T : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T) (hθ : 0 < θ) {v : V}
    (hv : 0 < H.relDegree v Finset.univ) : 1 ≤ H.relDegree v T := by
  have hpos : (0 : ℝ) < (H.relDegree v T : ℝ) :=
    (mul_pos hθ (Nat.cast_pos.mpr hv)).trans_le (isNeighborhoodDominatingSet_iff.mp hT v)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp hpos).ne'

/-- When `0 < θ` and every vertex outside `T` has positive degree in `H`, any
$\theta$-neighbourhood dominating set `T` is an ordinary dominating set of `H`. -/
theorem IsNeighborhoodDominatingSet.isDominatingSet {H : SimpleGraph V} {θ : ℝ} {T : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T) (hθ : 0 < θ)
    (hdeg : ∀ v, v ∉ T → 0 < H.relDegree v Finset.univ) :
    H.IsDominatingSet (T : Set V) := by
  rw [← H.isMultiDominatingSet_one_iff (T : Set V), H.isMultiDominatingSet_coe_iff_relDegree]
  exact fun v hv ↦ hT.one_le_relDegree hθ (hdeg v hv)

/-- For `θ ≤ 1`, there exists a $\theta$-neighbourhood dominating set of `H` whose cardinality
achieves `minNeighborhoodDominatingSize H θ`. -/
theorem exists_isNeighborhoodDominatingSet_card_eq_min (H : SimpleGraph V) {θ : ℝ}
    (hθ : θ ≤ 1) :
    ∃ T : Finset V,
      IsNeighborhoodDominatingSet H θ T ∧ T.card = minNeighborhoodDominatingSize H θ := by
  rw [minNeighborhoodDominatingSize_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ T : Finset V, IsNeighborhoodDominatingSet H θ T ∧ T.card = k})
    ⟨Fintype.card V, Finset.univ, isNeighborhoodDominatingSet_univ H hθ, Finset.card_univ⟩

/-- The minimum size `minNeighborhoodDominatingSize H θ` is at most the cardinality of any
$\theta$-neighbourhood dominating set `T`. -/
theorem minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet {H : SimpleGraph V}
    {θ : ℝ} {T : Finset V} (hT : IsNeighborhoodDominatingSet H θ T) :
    minNeighborhoodDominatingSize H θ ≤ T.card := by
  rw [minNeighborhoodDominatingSize_def]
  exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- For `θ ≤ 1`, `minNeighborhoodDominatingSize H θ ≤ Fintype.card V`. -/
theorem minNeighborhoodDominatingSize_le_card_univ (H : SimpleGraph V) {θ : ℝ} (hθ : θ ≤ 1) :
    minNeighborhoodDominatingSize H θ ≤ Fintype.card V :=
  (minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet
    (isNeighborhoodDominatingSet_univ H hθ)).trans_eq Finset.card_univ

/-- For `θ ≤ 1`, a natural number `m` is a lower bound on `minNeighborhoodDominatingSize H θ` if
and only if `m ≤ T.card` for every $\theta$-neighbourhood dominating set `T`. -/
theorem le_minNeighborhoodDominatingSize_iff {H : SimpleGraph V} {θ : ℝ} (hθ : θ ≤ 1) {m : ℕ} :
    m ≤ minNeighborhoodDominatingSize H θ ↔
      ∀ T : Finset V, IsNeighborhoodDominatingSet H θ T → m ≤ T.card := by
  refine ⟨fun hm T hT ↦
      hm.trans (minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet hT),
    fun h ↦ ?_⟩
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_eq_min H hθ
  exact hcard ▸ h T hT

/-- For `θ₁ ≤ θ₂ ≤ 1`, `minNeighborhoodDominatingSize H θ₁ ≤ minNeighborhoodDominatingSize H θ₂`. -/
theorem minNeighborhoodDominatingSize_mono_theta (H : SimpleGraph V) {θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 1) :
    minNeighborhoodDominatingSize H θ₁ ≤ minNeighborhoodDominatingSize H θ₂ := by
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_eq_min H hθ₂
  exact hcard ▸ minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet (hT.anti_theta hθ)

end NeighborhoodDomination

/-! ### 2. Concentration of Independent Bernoulli Sums and the Lovász Local Lemma -/

section ConcentrationAndLLL

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ι → Ω → ℝ}

/-- **Upper-tail $\exp(-(\gamma^2 / 4)\theta_r)$ deviation bound**: for mutually independent
`[0, 1]`-valued random variables `(W j)_{j ∈ s}` with total expectation
`θ_r = ∑ j ∈ s, P[W j]` and `γ ∈ [0, 1]`,
`P.real {ω | (1 + γ) * θ_r ≤ ∑ j ∈ s, W j ω} ≤ exp (-(γ ^ 2 / 4) * θ_r)`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_div_four (h_indep : iIndepFun W P)
    {s : Finset ι} {γ : ℝ} (hW : ∀ j ∈ s, AEMeasurable (W j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, W j ω ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | (1 + γ) * (∑ j ∈ s, P[W j]) ≤ ∑ j ∈ s, W j ω} ≤
      Real.exp (-(γ ^ 2 / 4) * (∑ j ∈ s, P[W j])) := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hW h01 hγ0 hγ1).trans ?_
  have hm : 0 ≤ ∑ j ∈ s, P[W j] :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg γ])

/-- **Lower-tail $\exp(-(\gamma^2 / 4)\theta_r)$ deviation bound**: for mutually independent
`[0, 1]`-valued random variables `(W j)_{j ∈ s}` with total expectation
`θ_r = ∑ j ∈ s, P[W j]` and every `γ ≥ 0`,
`P.real {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * θ_r} ≤ exp (-(γ ^ 2 / 4) * θ_r)`. -/
theorem measureReal_sum_le_one_sub_mul_le_exp_div_four (h_indep : iIndepFun W P)
    {s : Finset ι} {γ : ℝ} (hW : ∀ j ∈ s, AEMeasurable (W j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, W j ω ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) :
    P.real {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * (∑ j ∈ s, P[W j])} ≤
      Real.exp (-(γ ^ 2 / 4) * (∑ j ∈ s, P[W j])) := by
  refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hW h01 hγ0).trans ?_
  have hm : 0 ≤ ∑ j ∈ s, P[W j] :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg γ])

/-- **Two-sided $2\exp(-(\gamma^2 / 4)\theta_r)$ deviation bound**: for mutually independent
`[0, 1]`-valued random variables `(W j)_{j ∈ s}` with total expectation
`θ_r = ∑ j ∈ s, P[W j]` and `γ ∈ [0, 1]`,
`P.real {ω | θ_r * γ ≤ |(∑ j ∈ s, W j ω) - θ_r|} ≤ 2 * exp (-(γ ^ 2 / 4) * θ_r)`. -/
theorem measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four (h_indep : iIndepFun W P)
    {s : Finset ι} {γ : ℝ} (hW : ∀ j ∈ s, AEMeasurable (W j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, W j ω ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | (∑ j ∈ s, P[W j]) * γ ≤ |(∑ j ∈ s, W j ω) - (∑ j ∈ s, P[W j])|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * (∑ j ∈ s, P[W j])) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ j ∈ s, P[W j]
  have hsub : {ω | m * γ ≤ |(∑ j ∈ s, W j ω) - m|} ⊆
      {ω | (1 + γ) * m ≤ ∑ j ∈ s, W j ω} ∪ {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc
    P.real {ω | m * γ ≤ |(∑ j ∈ s, W j ω) - m|}
      ≤ P.real ({ω | (1 + γ) * m ≤ ∑ j ∈ s, W j ω} ∪ {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * m}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (1 + γ) * m ≤ ∑ j ∈ s, W j ω} +
          P.real {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * m} := measureReal_union_le _ _
    _ ≤ Real.exp (-(γ ^ 2 / 4) * m) + Real.exp (-(γ ^ 2 / 4) * m) :=
        add_le_add (measureReal_sum_ge_one_add_mul_le_exp_div_four h_indep hW h01 hγ0 hγ1)
          (measureReal_sum_le_one_sub_mul_le_exp_div_four h_indep hW h01 hγ0)
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * m) := by ring

private lemma integral_finset_sum_eq {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ j ∈ s, Integrable (f j) P) :
    ∫ ω, (∑ j ∈ s, f j ω) ∂P = ∑ j ∈ s, P[f j] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ j ∈ s, Integrable (f j) P :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P := by
      clear ha_int hf ih ha
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have hb_int := hs_int b (Finset.mem_insert_self b t)
        have ht_int : ∀ j ∈ t, Integrable (f j) P :=
          fun j hj ↦ hs_int j (Finset.mem_insert_of_mem hj)
        convert hb_int.add (iht ht_int) using 1
        ext ω
        exact Finset.sum_insert hb
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- **Concentration estimate for sums of independent Bernoulli random variables**: if
`W : Fin r → Ω → ℝ` (`1 ≤ r`) are independent `{0, 1}`-valued random variables with
`0 < P[W j]` for all `j`, `S_r = fun ω ↦ ∑ j : Fin r, W j ω`, `θ_r = P[S_r]`, and
`0 < γ ≤ 1 / 2`, then `0 < θ_r` and
`P.real {ω | θ_r * γ ≤ |S_r ω - θ_r|} ≤ 2 * exp (-(γ ^ 2 / 4) * θ_r)`. -/
theorem bernoulli_sum_concentration_bound {r : ℕ} (hr : 1 ≤ r) {W : Fin r → Ω → ℝ}
    (h_indep : iIndepFun W P) (hW : ∀ j : Fin r, AEMeasurable (W j) P)
    (h01 : ∀ j : Fin r, ∀ᵐ ω ∂P, W j ω = 0 ∨ W j ω = 1)
    (hpos : ∀ j : Fin r, 0 < P[W j]) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    0 < ∫ ω', (∑ j : Fin r, W j ω') ∂P ∧
      P.real {ω | (∫ ω', (∑ j : Fin r, W j ω') ∂P) * γ ≤
          |(∑ j : Fin r, W j ω) - (∫ ω', (∑ j : Fin r, W j ω') ∂P)|} ≤
        2 * Real.exp (-(γ ^ 2 / 4) * (∫ ω', (∑ j : Fin r, W j ω') ∂P)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hIcc : ∀ j ∈ (Finset.univ : Finset (Fin r)), ∀ᵐ ω ∂P, W j ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ (h01 j).mono fun _ hω ↦ by
      rcases hω with h_zero | h_one
      · rw [h_zero]; exact ⟨le_rfl, zero_le_one⟩
      · rw [h_one]; exact ⟨zero_le_one, le_rfl⟩
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin r)), Integrable (W j) P :=
    fun j hj ↦ Integrable.of_mem_Icc 0 1 (hW j) (hIcc j hj)
  have hmean_pos : 0 < ∑ j : Fin r, P[W j] :=
    Finset.sum_pos (fun j _ ↦ hpos j) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
  rw [integral_finset_sum_eq Finset.univ hint]
  exact ⟨hmean_pos, measureReal_abs_sum_sub_ge_le_two_mul_exp_div_four h_indep
    (fun j _ ↦ hW j) hIcc hγ0.le (hγ1.trans (by norm_num))⟩

/-- **Asymmetric Lovász Local Lemma product avoidance bound**: for a finite family of events
`(A i)_{i ∈ J}` on a probability space `(Ω, P)` with event dependency digraph `Γ : Digraph ι`
and weights `y : ι → ℝ` satisfying `0 ≤ y i < 1` and
`P.real (A i) ≤ y i * ∏ j ∈ Γ.outNeighborFinsetIn J i, (1 - y j)` for all `i ∈ J`, the joint
avoidance probability satisfies `0 < ∏ i ∈ J, (1 - y i)` and
`∏ i ∈ J, (1 - y i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem asymmetric_lovasz_local_lemma_avoidance [IsProbabilityMeasure P]
    {Γ : Digraph ι} {A : ι → Set Ω} (hΓ : IsEventDependencyDigraph Γ A P)
    {J : Finset ι} {y : ι → ℝ} (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ y i * ∏ j ∈ Γ.outNeighborFinsetIn J i, (1 - y j)) :
    0 < ∏ i ∈ J, (1 - y i) ∧ ∏ i ∈ J, (1 - y i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ) :=
  ⟨Finset.prod_pos fun i hi ↦ sub_pos.mpr (hy i hi).2,
    asymmetric_lovasz_local_lemma_le hΓ hy hA⟩

end ConcentrationAndLLL

/-! ### 3. Deterministic and Probabilistic Bounds on $M_n(\theta)$ -/

section DeterministicAndProbabilisticBounds

variable {V : Type*}

/-- When `0 ≤ θ` and `0 < η`, `0 < neighborhoodDominationRate θ η`. -/
theorem neighborhoodDominationRate_pos {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 < η) :
    0 < neighborhoodDominationRate θ η := by
  rw [neighborhoodDominationRate_def]; positivity

/-- **$3$-far neighborhood-disjointness lower bound**: if `T_far : Finset V` has pairwise disjoint
open neighborhoods in `H` (as holds for any $3$-far vertex set), then every
$\theta$-neighbourhood dominating set `T` of `H` satisfies
`∑ v ∈ T_far, θ * (H.relDegree v Finset.univ : ℝ) ≤ (T.card : ℝ)`. -/
theorem sum_mul_relDegree_le_card_of_pairwiseDisjoint_neighborSet [Fintype V]
    {H : SimpleGraph V} {θ : ℝ} {T T_far : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T)
    (hdisj : ∀ u ∈ T_far, ∀ v ∈ T_far, u ≠ v → Disjoint (H.neighborSet u) (H.neighborSet v)) :
    ∑ v ∈ T_far, θ * (H.relDegree v Finset.univ : ℝ) ≤ (T.card : ℝ) := by
  classical
  let N : V → Finset V := fun v ↦ T.filter (H.Adj v)
  have hdisjN : (T_far : Set V).PairwiseDisjoint N := fun u hu v hv huv ↦
    Finset.disjoint_left.mpr fun w hwu hwv ↦
      Set.disjoint_left.mp (hdisj u hu v hv huv)
        (Finset.mem_filter.mp hwu).2 (Finset.mem_filter.mp hwv).2
  have hsub : T_far.biUnion N ⊆ T :=
    Finset.biUnion_subset.mpr fun v _ ↦ Finset.filter_subset _ T
  have hsum_nat : ∑ v ∈ T_far, H.relDegree v T ≤ T.card := by
    have heq : ∑ v ∈ T_far, H.relDegree v T = #(T_far.biUnion N) := by
      rw [Finset.card_biUnion hdisjN]
      exact Finset.sum_congr rfl fun v _ ↦ H.relDegree_eq_card_filter v T
    exact heq.trans_le (Finset.card_le_card hsub)
  exact (Finset.sum_le_sum fun v _ ↦ isNeighborhoodDominatingSet_iff.mp hT v).trans
    (by exact_mod_cast hsum_nat)

/-- If `T_far : Finset V` has pairwise disjoint open neighborhoods in `H`, then every
$\theta$-neighbourhood dominating set `T` of `H` (`0 ≤ θ`) has cardinality at least
`θ * (H.minDegree : ℝ) * (T_far.card : ℝ)`. -/
theorem card_ge_theta_mul_minDegree_of_pairwiseDisjoint_neighborSet [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {θ : ℝ} (hθ : 0 ≤ θ) {T T_far : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T)
    (hdisj : ∀ u ∈ T_far, ∀ v ∈ T_far, u ≠ v → Disjoint (H.neighborSet u) (H.neighborSet v)) :
    θ * (H.minDegree : ℝ) * (T_far.card : ℝ) ≤ (T.card : ℝ) := by
  calc
    θ * (H.minDegree : ℝ) * (T_far.card : ℝ)
      = ∑ _v ∈ T_far, θ * (H.minDegree : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ T_far, θ * (H.relDegree v Finset.univ : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
          (by rw [H.relDegree_univ]; exact_mod_cast H.minDegree_le_degree v) hθ
    _ ≤ (T.card : ℝ) := sum_mul_relDegree_le_card_of_pairwiseDisjoint_neighborSet hT hdisj

/-- Double-counting identity for relative degrees:
`∑ v : V, H.relDegree v T = ∑ u ∈ T, H.degree u`. -/
theorem sum_relDegree_eq_sum_degree [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (T : Finset V) :
    ∑ v : V, H.relDegree v T = ∑ u ∈ T, H.degree u := by
  classical
  calc
    ∑ v : V, H.relDegree v T
      = ∑ v : V, ∑ u ∈ T, if H.Adj v u then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by
          rw [H.relDegree_eq_card_filter v T, Finset.card_filter]
    _ = ∑ u ∈ T, ∑ v : V, if H.Adj u v then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [H.adj_comm]
    _ = ∑ u ∈ T, H.degree u :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.card_filter, ← H.relDegree_eq_card_filter u Finset.univ, H.relDegree_univ]

/-- **Division-free deterministic degree lower bound**: unconditionally for any finite graph `H`,
`0 ≤ θ`, and any $\theta$-neighbourhood dominating set `T`,
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) * (H.maxDegree : ℝ)`. -/
theorem card_mul_maxDegree_ge_theta_mul_minDegree_mul_card [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {θ : ℝ} (hθ : 0 ≤ θ) {T : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) * (H.maxDegree : ℝ) := by
  have hT' := isNeighborhoodDominatingSet_iff.mp hT
  have hlow : θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
      ∑ v : V, (H.relDegree v T : ℝ) := by
    have h1 : ∀ v : V, θ * (H.minDegree : ℝ) ≤ (H.relDegree v T : ℝ) := fun v ↦ by
      have hmin : (H.minDegree : ℝ) ≤ (H.relDegree v Finset.univ : ℝ) := by
        rw [H.relDegree_univ]
        exact_mod_cast H.minDegree_le_degree v
      exact (mul_le_mul_of_nonneg_left hmin hθ).trans (hT' v)
    calc
      θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ)
        = ∑ _v : V, θ * (H.minDegree : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, (H.relDegree v T : ℝ) := Finset.sum_le_sum fun v _ ↦ h1 v
  have hhigh : ∑ v : V, (H.relDegree v T : ℝ) ≤ (T.card : ℝ) * (H.maxDegree : ℝ) := by
    have hsum_nat : ∑ v : V, H.relDegree v T ≤ T.card * H.maxDegree := by
      rw [sum_relDegree_eq_sum_degree H T]
      calc
        ∑ u ∈ T, H.degree u ≤ ∑ _u ∈ T, H.maxDegree :=
          Finset.sum_le_sum fun u _ ↦ H.degree_le_maxDegree u
        _ = T.card * H.maxDegree := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hsum_nat
  exact hlow.trans hhigh

/-- **Division-free quadratic deterministic degree lower bound**:
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) * ((H.maxDegree : ℝ) ^ 2)`. -/
theorem card_mul_maxDegree_sq_ge_theta_mul_minDegree_mul_card [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {θ : ℝ} (hθ : 0 ≤ θ) {T : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) * ((H.maxDegree : ℝ) ^ 2) := by
  refine (card_mul_maxDegree_ge_theta_mul_minDegree_mul_card H hθ hT).trans ?_
  have hpow : (H.maxDegree : ℝ) ≤ (H.maxDegree : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero H.maxDegree
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg T.card)

/-- **Sharp deterministic degree lower bound** (for `0 < H.maxDegree`):
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) / (H.maxDegree : ℝ) ≤ (T.card : ℝ)`. -/
theorem card_ge_theta_mul_minDegree_div_maxDegree [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hmax : 0 < H.maxDegree) {θ : ℝ} (hθ : 0 ≤ θ) {T : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) / (H.maxDegree : ℝ) ≤ (T.card : ℝ) := by
  have hmax_pos : (0 : ℝ) < (H.maxDegree : ℝ) := Nat.cast_pos.mpr hmax
  rw [div_le_iff₀ hmax_pos]
  exact card_mul_maxDegree_ge_theta_mul_minDegree_mul_card H hθ hT

/-- **Deterministic degree lower bound on $\theta$-neighbourhood dominating sets**: for
`0 < H.maxDegree`, `0 ≤ θ`, and any $\theta$-neighbourhood dominating set `T` of `H`,
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) / ((H.maxDegree : ℝ) ^ 2) ≤ (T.card : ℝ)`. -/
theorem card_ge_theta_mul_minDegree_div_maxDegree_sq [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hmax : 0 < H.maxDegree) {θ : ℝ} (hθ : 0 ≤ θ) {T : Finset V}
    (hT : IsNeighborhoodDominatingSet H θ T) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) / ((H.maxDegree : ℝ) ^ 2) ≤ (T.card : ℝ) := by
  have hmax_sq_pos : (0 : ℝ) < (H.maxDegree : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hmax_sq_pos]
  exact card_mul_maxDegree_sq_ge_theta_mul_minDegree_mul_card H hθ hT

/-- **Unconditional division-free deterministic lower bound on $M_n(\theta)$**: for `0 ≤ θ ≤ 1`,
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
  (minNeighborhoodDominatingSize H θ : ℝ) * (H.maxDegree : ℝ)`. -/
theorem minNeighborhoodDominatingSize_mul_maxDegree_ge_theta_mul_minDegree_mul_card [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
      (minNeighborhoodDominatingSize H θ : ℝ) * (H.maxDegree : ℝ) := by
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_eq_min H hθ1
  rw [← hcard]
  exact card_mul_maxDegree_ge_theta_mul_minDegree_mul_card H hθ0 hT

/-- **Unconditional division-free quadratic lower bound on $M_n(\theta)$**: for `0 ≤ θ ≤ 1`,
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
  (minNeighborhoodDominatingSize H θ : ℝ) * ((H.maxDegree : ℝ) ^ 2)`. -/
theorem minNeighborhoodDominatingSize_mul_maxDegree_sq_ge_theta_mul_minDegree_mul_card [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
      (minNeighborhoodDominatingSize H θ : ℝ) * ((H.maxDegree : ℝ) ^ 2) := by
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_eq_min H hθ1
  rw [← hcard]
  exact card_mul_maxDegree_sq_ge_theta_mul_minDegree_mul_card H hθ0 hT

/-- **Deterministic degree lower bound on $M_n(\theta)$**: for `0 < H.maxDegree` and
`0 ≤ θ ≤ 1`,
`θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) / ((H.maxDegree : ℝ) ^ 2) ≤
  (minNeighborhoodDominatingSize H θ : ℝ)`. -/
theorem minNeighborhoodDominatingSize_ge_theta_mul_minDegree_div_maxDegree_sq [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hmax : 0 < H.maxDegree)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * (H.minDegree : ℝ) * (Fintype.card V : ℝ) / ((H.maxDegree : ℝ) ^ 2) ≤
      (minNeighborhoodDominatingSize H θ : ℝ) := by
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_eq_min H hθ1
  rw [← hcard]
  exact card_ge_theta_mul_minDegree_div_maxDegree_sq H hmax hθ0 hT

private noncomputable abbrev vertexBernMeasure (V : Type*) [Fintype V] (p : unitInterval) :
    Measure (V → ℕ) :=
  Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)

private def bernInd (v : V) (ω : V → ℕ) : ℝ :=
  if ω v = 1 then 1 else 0

private def bernComplInd (v : V) (ω : V → ℕ) : ℝ :=
  if ω v = 1 then 0 else 1

private def sampledVertices [Fintype V] (ω : V → ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ ω v = 1

private lemma iIndepFun_bernInd [Fintype V] (p : unitInterval) :
    iIndepFun (bernInd (V := V)) (vertexBernMeasure V p) := by
  change iIndepFun (fun v ↦ (fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ (fun ω : V → ℕ ↦ ω v))
    (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p))
  exact (iIndepFun_eval_pi_bernoulliMeasure V p).comp
    (fun _ (k : ℕ) ↦ if k = 1 then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)

private lemma iIndepFun_bernComplInd [Fintype V] (p : unitInterval) :
    iIndepFun (bernComplInd (V := V)) (vertexBernMeasure V p) := by
  change iIndepFun (fun v ↦ (fun k : ℕ ↦ if k = 1 then (0 : ℝ) else 1) ∘ (fun ω : V → ℕ ↦ ω v))
    (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p))
  exact (iIndepFun_eval_pi_bernoulliMeasure V p).comp
    (fun _ (k : ℕ) ↦ if k = 1 then (0 : ℝ) else 1) (fun _ ↦ Measurable.of_discrete)

private lemma measurable_bernInd (v : V) : Measurable (bernInd v) := by
  change Measurable ((fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ (fun ω : V → ℕ ↦ ω v))
  exact Measurable.of_discrete.comp (measurable_pi_apply v)

private lemma measurable_bernComplInd (v : V) : Measurable (bernComplInd v) := by
  change Measurable ((fun k : ℕ ↦ if k = 1 then (0 : ℝ) else 1) ∘ (fun ω : V → ℕ ↦ ω v))
  exact Measurable.of_discrete.comp (measurable_pi_apply v)

private lemma bernInd_mem_Icc (v : V) (ω : V → ℕ) :
    bernInd v ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [bernInd]; split_ifs <;> simp

private lemma bernComplInd_mem_Icc (v : V) (ω : V → ℕ) :
    bernComplInd v ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [bernComplInd]; split_ifs <;> simp

private lemma integral_bernInd [Fintype V] (p : unitInterval) (v : V) :
    ∫ ω, bernInd v ω ∂(vertexBernMeasure V p) = (p : ℝ) := by
  have heq : bernInd v = ({ω : V → ℕ | ω v = 1}).indicator (1 : (V → ℕ) → ℝ) := by
    ext ω; dsimp [bernInd]; by_cases h : ω v = 1 <;> simp [h]
  have hm : MeasurableSet {ω : V → ℕ | ω v = 1} :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply v)
  rw [heq, integral_indicator_one hm,
    measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p v)]

private lemma integral_bernComplInd [Fintype V] (p : unitInterval) (v : V) :
    ∫ ω, bernComplInd v ω ∂(vertexBernMeasure V p) = 1 - (p : ℝ) := by
  have heq : bernComplInd v = ({ω : V → ℕ | ω v = 1}ᶜ).indicator (1 : (V → ℕ) → ℝ) := by
    ext ω; dsimp [bernComplInd]; by_cases h : ω v = 1 <;> simp [h]
  have hm : MeasurableSet {ω : V → ℕ | ω v = 1} :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply v)
  rw [heq, integral_indicator_one hm.compl, probReal_compl_eq_one_sub hm,
    measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p v)]

private lemma sum_bernInd_eq_card_filter (A : Finset V) (ω : V → ℕ) :
    ∑ u ∈ A, bernInd u ω = (#(A.filter fun u ↦ ω u = 1) : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by dsimp [bernInd]; split_ifs <;> simp

private lemma sum_bernComplInd_univ [Fintype V] (ω : V → ℕ) :
    ∑ v : V, bernComplInd v ω = (Fintype.card V : ℝ) - ((sampledVertices ω).card : ℝ) := by
  have h1 : ∀ v : V, bernComplInd v ω = 1 - bernInd v ω := fun v ↦ by
    dsimp [bernComplInd, bernInd]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_bernInd_eq_card_filter, sampledVertices]

private lemma sum_bernInd_neighborFinset [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) (ω : V → ℕ) :
    ∑ u ∈ H.neighborFinset v, bernInd u ω = (H.relDegree v (sampledVertices ω) : ℝ) := by
  rw [sum_bernInd_eq_card_filter, H.relDegree_eq_card_filter v (sampledVertices ω)]
  congr 2; ext u; simp [sampledVertices, mem_neighborFinset, and_comm]

private lemma measureReal_sampledVertices_card_gt_le [Fintype V] (p : unitInterval) {η : ℝ}
    (hp1 : (p : ℝ) < 1) (hη : 0 < η) :
    (vertexBernMeasure V p).real
        {ω : V → ℕ | ((p : ℝ) + η) * (Fintype.card V : ℝ) < ((sampledVertices ω).card : ℝ)} ≤
      Real.exp (-(η ^ 2 * (p : ℝ) / 4) * (Fintype.card V : ℝ)) := by
  let P := vertexBernMeasure V p
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let δ : ℝ := η / (1 - (p : ℝ))
  have hδ : 0 ≤ δ := div_nonneg hη.le h1p.le
  have hmean : ∑ v : V, P[bernComplInd v] = (1 - (p : ℝ)) * (Fintype.card V : ℝ) := by
    simp_rw [P, integral_bernComplInd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsub : {ω : V → ℕ | ((p : ℝ) + η) * (Fintype.card V : ℝ) < ((sampledVertices ω).card : ℝ)} ⊆
      {ω : V → ℕ | ∑ v : V, bernComplInd v ω ≤ (1 - δ) * (∑ v : V, P[bernComplInd v])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_bernComplInd_univ, hmean]
    have halg : (1 - δ) * ((1 - (p : ℝ)) * (Fintype.card V : ℝ)) =
        (Fintype.card V : ℝ) - ((p : ℝ) + η) * (Fintype.card V : ℝ) := by
      dsimp [δ]; field_simp [h1p.ne']; ring
    linarith
  refine (measureReal_mono hsub).trans ?_
  refine ((iIndepFun_bernComplInd p).measureReal_sum_le_one_sub_mul_le_exp
    (fun v _ ↦ (measurable_bernComplInd v).aemeasurable)
    (fun v _ ↦ Filter.Eventually.of_forall (bernComplInd_mem_Icc v)) hδ).trans ?_
  rw [hmean]
  refine Real.exp_le_exp.mpr ?_
  have hexp_eq : -((1 - (p : ℝ)) * (Fintype.card V : ℝ)) * δ ^ 2 / 2 =
      -(η ^ 2 / (2 * (1 - (p : ℝ)))) * (Fintype.card V : ℝ) := by
    dsimp [δ]; field_simp [h1p.ne']
  rw [hexp_eq]
  have hrate : η ^ 2 * (p : ℝ) / 4 ≤ η ^ 2 / (2 * (1 - (p : ℝ))) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hp_prod : (p : ℝ) * (2 * (1 - (p : ℝ))) ≤ 4 := by nlinarith [p.2.1, p.2.2]
    nlinarith [mul_le_mul_of_nonneg_left hp_prod (sq_nonneg η)]
  have hmul := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (Fintype.card V))
  linarith

private lemma measureReal_relDegree_sampledVertices_lt_le [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : unitInterval) {θ η : ℝ}
    (hp : (p : ℝ) = θ + η) (hθ : 0 < θ) (hη : 0 < η) (hp1 : (p : ℝ) < 1) (v : V) :
    (vertexBernMeasure V p).real
        {ω : V → ℕ | (H.relDegree v (sampledVertices ω) : ℝ) < θ * (H.degree v : ℝ)} ≤
      Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) := by
  let P := vertexBernMeasure V p
  have hp0 : 0 < (p : ℝ) := by linarith
  let δ : ℝ := η / (p : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hη.le hp0.le
  have hmean : ∑ u ∈ H.neighborFinset v, P[bernInd u] = (p : ℝ) * (H.degree v : ℝ) := by
    simp_rw [P, integral_bernInd, Finset.sum_const, H.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_comm]
  have hsub : {ω : V → ℕ | (H.relDegree v (sampledVertices ω) : ℝ) < θ * (H.degree v : ℝ)} ⊆
      {ω : V → ℕ | ∑ u ∈ H.neighborFinset v, bernInd u ω ≤
        (1 - δ) * (∑ u ∈ H.neighborFinset v, P[bernInd u])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_bernInd_neighborFinset, hmean]
    have halg : (1 - δ) * ((p : ℝ) * (H.degree v : ℝ)) = θ * (H.degree v : ℝ) := by
      have h1 : (1 - δ) * (p : ℝ) = θ := by
        dsimp [δ]; rw [sub_mul, div_mul_cancel₀ _ hp0.ne']; linarith
      rw [← mul_assoc, h1]
    linarith
  refine (measureReal_mono hsub).trans ?_
  refine ((iIndepFun_bernInd p).measureReal_sum_le_one_sub_mul_le_exp
    (fun u _ ↦ (measurable_bernInd u).aemeasurable)
    (fun u _ ↦ Filter.Eventually.of_forall (bernInd_mem_Icc u)) hδ).trans ?_
  rw [hmean]
  refine Real.exp_le_exp.mpr ?_
  have hexp_eq : -((p : ℝ) * (H.degree v : ℝ)) * δ ^ 2 / 2 =
      -(η ^ 2 / (2 * (p : ℝ))) * (H.degree v : ℝ) := by
    dsimp [δ]; field_simp [hp0.ne']
  rw [hexp_eq, neighborhoodDominationRate_def, ← hp]
  have hdeg : (H.minDegree : ℝ) ≤ (H.degree v : ℝ) := by
    exact_mod_cast H.minDegree_le_degree v
  have hrate : η ^ 2 * (p : ℝ) / 4 ≤ η ^ 2 / (2 * (p : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hp_sq : (p : ℝ) * (2 * (p : ℝ)) ≤ 4 := by nlinarith [hp0, hp1]
    nlinarith [mul_le_mul_of_nonneg_left hp_sq (sq_nonneg η)]
  have hmul := mul_le_mul hrate hdeg (Nat.cast_nonneg _) (by positivity)
  linarith

/-- **Probabilistic upper bound on $\theta$-neighbourhood dominating sets**: for `0 < θ < 1`,
`0 < η`, and `z = neighborhoodDominationRate θ η = η ^ 2 * (θ + η) / 4`, if
`4 * (H.maxDegree : ℝ) ^ 2 * exp (-z * (H.minDegree : ℝ)) ≤ 1` and
`exp (-z) + 2 * exp (-z * (H.minDegree : ℝ)) < 1`, then `H` admits a
$\theta$-neighbourhood dominating set `T` of cardinality at most `(θ + 2 * η) * Fintype.card V`. -/
theorem exists_isNeighborhoodDominatingSet_card_le [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((H.maxDegree : ℝ) ^ 2) *
      Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) < 1) :
    ∃ T : Finset V,
      IsNeighborhoodDominatingSet H θ T ∧ (T.card : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  classical
  by_cases hempty : IsEmpty V
  · refine ⟨∅, isNeighborhoodDominatingSet_iff.mpr fun v ↦ isEmptyElim v, ?_⟩
    rw [Finset.card_empty, @Fintype.card_eq_zero V _ hempty]; simp
  · rw [not_isEmpty_iff] at hempty
    rcases Nat.eq_zero_or_pos H.maxDegree with hmax0 | hmax_pos
    · refine ⟨∅, isNeighborhoodDominatingSet_iff.mpr fun v ↦ ?_, ?_⟩
      · have hdeg0 : H.degree v = 0 :=
          Nat.eq_zero_of_le_zero ((H.degree_le_maxDegree v).trans_eq hmax0)
        rw [H.relDegree_univ, hdeg0]; simp
      · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · by_cases hθη : 1 ≤ θ + η
      · refine ⟨Finset.univ, isNeighborhoodDominatingSet_univ H hθ1.le, ?_⟩
        rw [Finset.card_univ]
        have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg (Fintype.card V)
        nlinarith
      · push Not at hθη
        let x : ℝ := θ + η
        have hx0 : 0 < x := by dsimp [x]; linarith
        let p : unitInterval := ⟨x, hx0.le, hθη.le⟩
        let P : Measure (V → ℕ) := vertexBernMeasure V p
        let z : ℝ := neighborhoodDominationRate θ η
        let α : ℝ := Real.exp (-z * (H.minDegree : ℝ))
        have hα_pos : 0 < α := Real.exp_pos _
        let B : V → Set (V → ℕ) :=
          fun v ↦ {ω | (H.relDegree v (sampledVertices ω) : ℝ) < θ * (H.degree v : ℝ)}
        let D : Digraph V :=
          ⟨fun v u ↦ u ≠ v ∧ ¬ Disjoint (H.neighborSet v) (H.neighborSet u)⟩
        have hD_dep : IsEventDependencyDigraph D B P := by
          let Ξ : V → (V → ℕ) → ℕ := fun u ω ↦ ω u
          refine isEventDependencyDigraph_of_blockSigma (Ξ := Ξ)
            (fun u ↦ measurable_pi_apply u) (iIndepFun_eval_pi_bernoulliMeasure V p)
            (fun v ↦ H.neighborSet v) (fun v ↦ ?_) (fun v u hne hnd ↦ ⟨hne, hnd⟩)
          have hB_eq : B v =
              (fun ω : V → ℕ ↦ ∑ u ∈ H.neighborFinset v, bernInd u ω) ⁻¹'
                Set.Iio (θ * (H.degree v : ℝ)) := by
            ext ω; simp [B, sum_bernInd_neighborFinset]
          rw [hB_eq]
          refine measurableSet_Iio.preimage ?_
          refine Finset.measurable_sum (H.neighborFinset v) fun u hu ↦ ?_
          have hu_mem : u ∈ H.neighborSet v := (H.mem_neighborFinset v u).mp hu
          change Measurable[TauCeti.Probability.blockSigma Ξ (H.neighborSet v)]
            ((fun k : ℕ ↦ if k = 1 then (1 : ℝ) else 0) ∘ Ξ u)
          exact Measurable.of_discrete.comp
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) hu_mem)
        have hD_deg : ∀ v : V, #(D.outNeighborFinsetIn Finset.univ v) ≤ H.maxDegree ^ 2 := by
          intro v
          have hsub : D.outNeighborFinsetIn Finset.univ v ⊆
              (H.neighborFinset v).biUnion (fun w ↦ H.neighborFinset w) := by
            intro u hu
            obtain ⟨_, _, _, hnd⟩ := Digraph.mem_outNeighborFinsetIn.mp hu
            obtain ⟨w, hvw, huw⟩ := Set.not_disjoint_iff.mp hnd
            exact Finset.mem_biUnion.mpr ⟨w, (H.mem_neighborFinset v w).mpr hvw,
              (H.mem_neighborFinset w u).mpr huw.symm⟩
          calc
            #(D.outNeighborFinsetIn Finset.univ v)
              ≤ #((H.neighborFinset v).biUnion (fun w ↦ H.neighborFinset w)) :=
                Finset.card_le_card hsub
            _ ≤ ∑ w ∈ H.neighborFinset v, #(H.neighborFinset w) := Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ H.neighborFinset v, H.maxDegree :=
                Finset.sum_le_sum fun w _ ↦ H.degree_le_maxDegree w
            _ = H.degree v * H.maxDegree := by
                rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree]
            _ ≤ H.maxDegree * H.maxDegree :=
                Nat.mul_le_mul_right H.maxDegree (H.degree_le_maxDegree v)
            _ = H.maxDegree ^ 2 := (sq H.maxDegree).symm
        have hmax_sq_ge_one : (1 : ℝ) ≤ (H.maxDegree : ℝ) ^ 2 := by
          have : 1 ≤ H.maxDegree ^ 2 := Nat.one_le_pow 2 H.maxDegree hmax_pos
          exact_mod_cast this
        have h2α_le_half : 2 * α ≤ 1 / 2 := by nlinarith
        have hlll_cond : ∀ v ∈ (Finset.univ : Finset V),
            P.real (B v) ≤ (2 * α) *
              ∏ u ∈ D.outNeighborFinsetIn Finset.univ v, (1 - 2 * α) := by
          intro v _
          have hBv : P.real (B v) ≤ α :=
            measureReal_relDegree_sampledVertices_lt_le H p rfl hθ0 hη hθη v
          rw [Finset.prod_const]
          have hpow : (1 - 2 * α) ^ (H.maxDegree ^ 2) ≤
              (1 - 2 * α) ^ #(D.outNeighborFinsetIn Finset.univ v) :=
            pow_le_pow_of_le_one (by linarith) (by linarith) (hD_deg v)
          have hbern : 1 / 2 ≤ (1 - 2 * α) ^ (H.maxDegree ^ 2) := by
            have hb := one_add_mul_le_pow (a := -(2 * α)) (by linarith) (H.maxDegree ^ 2)
            rw [Nat.cast_pow, ← sub_eq_add_neg] at hb
            linarith
          calc
            P.real (B v) ≤ α := hBv
            _ = (2 * α) * (1 / 2) := by ring
            _ ≤ (2 * α) * (1 - 2 * α) ^ #(D.outNeighborFinsetIn Finset.univ v) :=
                mul_le_mul_of_nonneg_left (hbern.trans hpow) (by positivity)
        have hlll := asymmetric_lovasz_local_lemma_le hD_dep (J := Finset.univ)
          (x := fun _ ↦ 2 * α) (fun _ _ ↦ ⟨by positivity, by linarith⟩) hlll_cond
        rw [Finset.prod_const, Finset.card_univ] at hlll
        let BadSize : Set (V → ℕ) :=
          {ω | (x + η) * (Fintype.card V : ℝ) < ((sampledVertices ω).card : ℝ)}
        have hBad : P.real BadSize ≤ (Real.exp (-z)) ^ (Fintype.card V) := by
          have hb := measureReal_sampledVertices_card_gt_le (V := V) p hθη hη
          have hexp : Real.exp (-(η ^ 2 * (p : ℝ) / 4) * (Fintype.card V : ℝ)) =
              (Real.exp (-z)) ^ (Fintype.card V) := by
            rw [← Real.exp_nat_mul]
            congr 1; dsimp [z, p, x]; rw [neighborhoodDominationRate_def]; ring
          exact hb.trans_eq hexp
        have hpow_lt : (Real.exp (-z)) ^ (Fintype.card V) < (1 - 2 * α) ^ (Fintype.card V) :=
          pow_lt_pow_left₀ (by linarith) (Real.exp_pos _).le Fintype.card_pos.ne'
        have hlt_prob : P.real BadSize < P.real (⋂ v ∈ (Finset.univ : Finset V), (B v)ᶜ) :=
          hBad.trans_lt (hpow_lt.trans_le hlll)
        have hne : ((⋂ v ∈ (Finset.univ : Finset V), (B v)ᶜ) \ BadSize).Nonempty := by
          by_contra hempty_diff
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty_diff
          exact hlt_prob.not_ge (measureReal_mono hempty_diff)
        obtain ⟨ω, hω_dom, hω_size⟩ := hne
        refine ⟨sampledVertices ω, isNeighborhoodDominatingSet_iff.mpr fun v ↦ ?_, ?_⟩
        · have hv := Set.mem_iInter₂.mp hω_dom v (Finset.mem_univ v)
          simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hv
          rwa [H.relDegree_univ]
        · simp only [BadSize, Set.mem_ofPred_eq, not_lt] at hω_size
          have hxeq : x + η = θ + 2 * η := by dsimp [x]; ring
          rwa [← hxeq]

/-- **Probabilistic upper bound on $M_n(\theta)$**: under the sufficient conditions
`4 * (H.maxDegree : ℝ) ^ 2 * exp (-z * (H.minDegree : ℝ)) ≤ 1` and
`exp (-z) + 2 * exp (-z * (H.minDegree : ℝ)) < 1` (`0 < θ < 1`, `0 < η`,
`z = neighborhoodDominationRate θ η`),
`(minNeighborhoodDominatingSize H θ : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ)`. -/
theorem minNeighborhoodDominatingSize_le_add_two_mul_eta [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h1 : 4 * ((H.maxDegree : ℝ) ^ 2) *
      Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) ≤ 1)
    (h2 : Real.exp (-neighborhoodDominationRate θ η) +
      2 * Real.exp (-neighborhoodDominationRate θ η * (H.minDegree : ℝ)) < 1) :
    (minNeighborhoodDominatingSize H θ : ℝ) ≤ (θ + 2 * η) * (Fintype.card V : ℝ) := by
  obtain ⟨T, hT, hcard⟩ := exists_isNeighborhoodDominatingSet_card_le H hθ0 hθ1 hη h1 h2
  exact (Nat.cast_le.mpr (minNeighborhoodDominatingSize_le_of_isNeighborhoodDominatingSet hT)).trans
    hcard

end DeterministicAndProbabilisticBounds

end Papers.arxiv_2309_13653
