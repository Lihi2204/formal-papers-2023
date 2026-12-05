module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Arvydas Karbonskis, Jonas
   Šiaulys, "Ruin probability for renewal risk models with neutral net profit condition",
   arXiv:2306.01502, https://arxiv.org/abs/2306.01502, DOI:
   https://doi.org/10.15388/namc.2023.28.33507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.01502/README.md.
-/

public import Papers.arxiv_2306_01502.DiscreteCoupling
public import Papers.arxiv_2306_01502.DiscreteRecurrence
public import PaperLib.Probability.LevyProcess.BallotSpitzer

import PaperLib.Probability.RandomWalk.MeanZeroRecurrence
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi

/-!
# General $N$-Seasonal Discrete-Time Risk Model under Neutral Net Profit Condition

This module completes Section 3 and Theorem 1 (`\label{thm:discrete}`) of Grigutis, Karbonskis,
and Šiaulys (*arXiv:2306.01502*) for the discrete-time $N$-seasonal risk model with integer
premium rate $c \in \mathbb{N}$ ($c \ge 1$) and period $N \in \mathbb{N}$ ($N \ge 1$):

1. The $N$-seasonal survival recurrence (`discreteSurvivalProb_seasonal_recurrence`).
2. The $N$-block random-walk reduction (`discreteRuinProb_block_le`) and unconditional proof of
   Theorem 1 (`thm_discrete`, `\label{thm:discrete}`).
3. Counterexamples (`erratum_seasonal_min_counterexample`,
   `erratum_seasonal_nondegenerate_counterexample`) and sharp repairs
   (`exists_coord_lt_premium_of_seasonal_net_profit`,
   `exists_nondegenerate_coord_pair_of_seasonal_net_profit`) for the seasonal support claims in
   Section 3, lines 314–318.

## Main declarations

* `Papers.«arxiv-2306.01502».discreteSurvivalProb_seasonal_recurrence`: $N$-seasonal survival
  recurrence formula (`sample.tex`, lines 361–368).
* `Papers.«arxiv-2306.01502».discreteRuinProb_block_le`: $N$-block random-walk lower bound on
  `discreteRuinProb P u c X`.
* `Papers.«arxiv-2306.01502».thm_discrete`: Theorem 1 (`\label{thm:discrete}`), proving
  `discreteRuinProb P u c X = 1` and `discreteSurvivalProb P u c X = 0` for all `u : ℕ`.
* `Papers.«arxiv-2306.01502».erratum_seasonal_min_counterexample`,
  `Papers.«arxiv-2306.01502».erratum_seasonal_nondegenerate_counterexample`,
  `Papers.«arxiv-2306.01502».exists_coord_lt_premium_of_seasonal_net_profit`,
  `Papers.«arxiv-2306.01502».exists_nondegenerate_coord_pair_of_seasonal_net_profit`: Section 3
  lines 314–318 counterexamples and repairs.

## Source correspondence

* `sample.tex` (`arXiv:2306.01502`), Section 1 (`\label{thm:discrete}`) and Section 3
  (lines 314–368).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.Probability ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2306_01502

/-! ### 1. $N$-seasonal survival recurrence -/

section SeasonalRecurrence

private lemma sum_range_splitNat_prefix (N : ℕ) (v : Fin N → ℕ) (w : ℕ → ℕ) (c : ℕ)
    (k : Fin N) :
    ∑ i ∈ Finset.range (k.1 + 1), ((splitNat N v w i : ℤ) - (c : ℤ)) =
      (∑ r ∈ Finset.Iic k, (v r : ℤ)) - (((k.1 + 1 : ℕ) : ℤ) * (c : ℤ)) := by
  have hsub : Finset.range (k.1 + 1) = (Finset.Iic k).image (fun r : Fin N ↦ r.1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Iic]
    constructor
    · intro hi
      exact ⟨⟨i, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hi) k.isLt⟩,
        Nat.lt_succ_iff.mp hi, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact Nat.lt_succ_of_le hr
  have h1 : ∑ i ∈ Finset.range (k.1 + 1), ((splitNat N v w i : ℤ) - (c : ℤ)) =
      ∑ r ∈ Finset.Iic k, ((v r : ℤ) - (c : ℤ)) := by
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext hab)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [splitNat_apply, r.isLt]
  have hcard : (Finset.Iic k).card = k.1 + 1 := by
    have hinj : Function.Injective (fun r : Fin N ↦ r.1) := fun a b h ↦ Fin.ext h
    rw [← Finset.card_image_of_injective (Finset.Iic k) hinj, ← hsub, Finset.card_range]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma sum_range_splitNat_full (N : ℕ) (v : Fin N → ℕ) (w : ℕ → ℕ) (c : ℕ) :
    ∑ i ∈ Finset.range N, ((splitNat N v w i : ℤ) - (c : ℤ)) =
      (∑ j : Fin N, (v j : ℤ)) - ((c * N : ℕ) : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h1 : ∑ j : Fin N, ((splitNat N v w j.1 : ℤ) - (c : ℤ)) =
      ∑ j : Fin N, ((v j : ℤ) - (c : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [splitNat_apply, j.isLt]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma sum_range_splitNat_add (N : ℕ) (v : Fin N → ℕ) (w : ℕ → ℕ) (c m : ℕ) :
    ∑ i ∈ Finset.range (N + m), ((splitNat N v w i : ℤ) - (c : ℤ)) =
      ((∑ j : Fin N, (v j : ℤ)) - ((c * N : ℕ) : ℤ)) +
        ∑ t ∈ Finset.range m, ((w t : ℤ) - (c : ℤ)) := by
  rw [Finset.sum_range_add, sum_range_splitNat_full]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hnot : ¬ (N + t < N) := by omega
  simp [splitNat_apply, hnot]

/-- **$N$-seasonal survival recurrence** (`sample.tex`, Section 3, lines 361–368):
for $N$-periodic independent `ℕ`-valued claims `X_i`, conditioning on the first `N`-season block
`(X_0, …, X_{N-1})` expresses `φ(u)` as a finite weighted sum of `φ(u + cN - ∑_{j < N} i_j)` over
all admissible prefixes `i : Fin N → ℕ` satisfying `∑_{r ≤ k} i_r ≤ u + (k + 1) * c` for all
`k : Fin N`. -/
theorem discreteSurvivalProb_seasonal_recurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c N : ℕ} (hN : 0 < N) {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hper : ∀ i, IdentDistrib (X (i + N)) (X i) P P) (u : ℕ) :
    let admissible := (Fintype.piFinset fun _ : Fin N ↦ Finset.range (u + N * c + 1)).filter
      fun i : Fin N → ℕ ↦ ∀ k : Fin N, ∑ r ∈ Finset.Iic k, i r ≤ u + ((k : ℕ) + 1) * c
    discreteSurvivalProb P u c X =
      ∑ i ∈ admissible,
        (∏ j : Fin N, discretePMF P (X j.1) (i j)) *
          discreteSurvivalProb P ((u + c * N : ℤ) - ∑ j : Fin N, (i j : ℤ)) c X := by
  intro admissible
  let X' : ℕ → Ω → ℕ := fun i ↦ (hper i).aemeasurable_snd.mk (X i)
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hper i).aemeasurable_snd.measurable_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hper i).aemeasurable_snd.ae_eq_mk
  have hindep' : iIndepFun X' P := hindep.congr hX_ae
  have hper' : ∀ i, IdentDistrib (X' (i + N)) (X' i) P P := fun i ↦
    ((hper (i + N)).aemeasurable_snd.identDistrib_mk.symm.trans (hper i)).trans
      (hper i).aemeasurable_snd.identDistrib_mk
  have hsurv_eq :
      ∀ v : ℤ, discreteSurvivalProb P v c X = discreteSurvivalProb P v c X' := fun v ↦ by
    rw [discreteSurvivalProb_def, discreteSurvivalProb_def]
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    simp only [supDiscreteGain_le_int_iff]
    exact forall₂_congr fun k _ ↦ by
      have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - (c : ℤ)) =
          ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - (c : ℤ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
      rw [hs]
  have hpmf_eq : ∀ (j : ℕ) (k : ℕ), discretePMF P (X j) k = discretePMF P (X' j) k :=
    fun j k ↦ by
      rw [discretePMF_apply, discretePMF_apply]
      refine measureReal_congr ?_
      filter_upwards [hX_ae j] with ω hω
      simp [hω]
  simp_rw [hsurv_eq, hpmf_eq]
  let μ : ℕ → Measure ℕ := fun i ↦ P.map (X' i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas i).aemeasurable).mpr inferInstance
  have hμ_per : (fun j : ℕ ↦ μ (j + N)) = μ := funext fun j ↦ (hper' j).map_eq
  let Q : Measure (ℕ → ℕ) := Measure.infinitePi μ
  let Q_fin : Measure (Fin N → ℕ) := Measure.pi fun j : Fin N ↦ μ j.1
  have hQ_eq : ∀ v : ℤ, discreteSurvivalProb P v c X' =
      discreteSurvivalProb Q v c (fun i w ↦ w i) := fun v ↦
    discreteSurvivalProb_map_infinitePi v c hindep' hX_meas
  have hpmf_μ : ∀ (j : Fin N) (k : ℕ), discretePMF P (X' j.1) k = (μ j.1).real {k} :=
    fun j k ↦ by
      rw [discretePMF_apply, measureReal_def, measureReal_def,
        Measure.map_apply (hX_meas j.1) (measurableSet_singleton k)]
      rfl
  rw [hQ_eq u]
  simp_rw [hQ_eq, hpmf_μ]
  let S (v : ℤ) : Set (ℕ → ℕ) :=
    {w | supDiscreteGain c (fun i (z : ℕ → ℕ) ↦ z i) w ≤ ((v : ℝ) : EReal)}
  have hS_meas : ∀ v : ℤ, MeasurableSet (S v) := fun _ ↦ measurableSet_supDiscreteGain_le
  have hsplit : Q = (Q_fin.prod Q).map (fun p ↦ splitNat N p.1 p.2) := by
    have hs := infinitePi_eq_map_splitNat μ N
    rwa [hμ_per] at hs
  have hdecomp : ∀ (v : Fin N → ℕ) (w : ℕ → ℕ),
      splitNat N v w ∈ S (u : ℤ) ↔
        v ∈ admissible ∧ w ∈ S ((u + c * N : ℤ) - ∑ j : Fin N, (v j : ℤ)) := by
    intro v w
    simp only [S, admissible, Set.mem_ofPred_eq, supDiscreteGain_le_int_iff, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · intro h
      have hprefix : ∀ k : Fin N, ∑ r ∈ Finset.Iic k, v r ≤ u + ((k : ℕ) + 1) * c := fun k ↦ by
        have hk := h (k.1 + 1) (Nat.succ_pos k.1)
        rw [sum_range_splitNat_prefix N v w c k] at hk
        have hcast : ((∑ r ∈ Finset.Iic k, v r : ℕ) : ℤ) ≤
            ((u + ((k : ℕ) + 1) * c : ℕ) : ℤ) := by
          push_cast at hk ⊢
          linarith
        exact_mod_cast hcast
      have hv_bound : ∀ j : Fin N, v j < u + N * c + 1 := fun j ↦ by
        have hsum_bd := hprefix j
        have hj_le : v j ≤ ∑ r ∈ Finset.Iic j, v r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
        have hk_le : (j : ℕ) + 1 ≤ N := j.isLt
        have hmul_le : ((j : ℕ) + 1) * c ≤ N * c := Nat.mul_le_mul_right c hk_le
        omega
      refine ⟨⟨hv_bound, hprefix⟩, fun n hn ↦ ?_⟩
      have hmn := h (N + n) (by omega)
      rw [sum_range_splitNat_add N v w c n] at hmn
      push_cast at hmn
      linarith
    · rintro ⟨⟨_, hprefix⟩, htail⟩ m hm
      by_cases hmN : m ≤ N
      · let k : Fin N := ⟨m - 1, by omega⟩
        have hk_eq : k.1 + 1 = m := by dsimp only [k]; omega
        rw [← hk_eq, sum_range_splitNat_prefix N v w c k]
        push_cast
        have hk_le : ((∑ r ∈ Finset.Iic k, v r : ℕ) : ℤ) ≤
            ((u + ((k : ℕ) + 1) * c : ℕ) : ℤ) := by
          exact_mod_cast hprefix k
        push_cast at hk_le
        linarith
      · have hm_gt : N < m := Nat.lt_of_not_ge hmN
        have hdecomp_m : N + (m - N) = m := Nat.add_sub_cancel' hm_gt.le
        rw [← hdecomp_m, sum_range_splitNat_add N v w c (m - N)]
        push_cast
        have htail_m := htail (m - N) (by omega)
        linarith
  have hpre_eq : (fun p : (Fin N → ℕ) × (ℕ → ℕ) ↦ splitNat N p.1 p.2) ⁻¹' S (u : ℤ) =
      ⋃ i ∈ admissible, ({i} : Set (Fin N → ℕ)) ×ˢ
        S ((u + c * N : ℤ) - ∑ j : Fin N, (i j : ℤ)) := by
    ext ⟨v, w⟩
    simp only [Set.mem_preimage, hdecomp, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · rintro ⟨hv, hw⟩
      exact ⟨v, hv, rfl, hw⟩
    · rintro ⟨i, hi, rfl, hw⟩
      exact ⟨hi, hw⟩
  have hdisj : Pairwise fun i₁ i₂ : Fin N → ℕ ↦ Disjoint
      (({i₁} : Set (Fin N → ℕ)) ×ˢ S ((u + c * N : ℤ) - ∑ j : Fin N, (i₁ j : ℤ)))
      (({i₂} : Set (Fin N → ℕ)) ×ˢ S ((u + c * N : ℤ) - ∑ j : Fin N, (i₂ j : ℤ))) :=
    fun i₁ i₂ hij ↦ Set.disjoint_left.mpr fun p h1 h2 ↦
      hij ((Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1))
  have hmset : ∀ i ∈ admissible, MeasurableSet
      (({i} : Set (Fin N → ℕ)) ×ˢ S ((u + c * N : ℤ) - ∑ j : Fin N, (i j : ℤ))) :=
    fun i _ ↦ (measurableSet_singleton i).prod (hS_meas _)
  rw [discreteSurvivalProb_def, measureReal_def]
  change (Q (S (u : ℤ))).toReal = _
  conv_lhs => rw [hsplit, Measure.map_apply (measurable_splitNat N) (hS_meas (u : ℤ)), hpre_eq]
  rw [measure_biUnion_finset (fun i₁ _ i₂ _ hij ↦ hdisj hij) hmset,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_prod, ENNReal.toReal_mul, discreteSurvivalProb_def, measureReal_def]
  congr 1
  have hfin_sing : Q_fin {i} = ∏ j : Fin N, μ j.1 {i j} := by
    have hset : ({i} : Set (Fin N → ℕ)) = Set.univ.pi (fun j : Fin N ↦ {i j}) := by
      ext v
      simp [funext_iff]
    rw [hset, Measure.pi_pi]
  rw [hfin_sing, ENNReal.toReal_prod]
  rfl

end SeasonalRecurrence

/-! ### 2. $N$-block random-walk reduction and Theorem 1 (`thm_discrete`) -/

section SeasonalTheorem

private lemma identDistrib_periodic_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {N : ℕ} (hper : ∀ i, IdentDistrib (X (i + N)) (X i) P P)
    (k j : ℕ) : IdentDistrib (X (k * N + j)) (X j) P P := by
  induction k with
  | zero =>
    rw [zero_mul, zero_add]
    exact (hper j).symm.trans (hper j)
  | succ k ih =>
    rw [Nat.succ_mul, add_right_comm]
    exact (hper (k * N + j)).trans ih

/-- **$N$-block random-walk lower bound**: if the cumulative $N$-block increments
`Y_k = ∑_{j < N} (X_{kN + j} - c)` exceed `u` at some block index `m ≥ 1`, then discrete-time
ruin occurs at time `m * N ≥ 1`. Consequently, the block-walk crossing probability bounds
`discreteRuinProb P u c X` from below. -/
theorem discreteRuinProb_block_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c N : ℕ} (hN : 0 < N) {X : ℕ → Ω → ℕ} (u : ℕ) :
    P.real {ω | ∃ m : ℕ, 1 ≤ m ∧
        (u : ℝ) < walkSum (fun k ω' ↦ ∑ j ∈ Finset.range N, ((X (k * N + j) ω' : ℝ) - (c : ℝ)))
          m ω} ≤
      discreteRuinProb P u c X := by
  rw [discreteRuinProb_eq_prob_supDiscreteGain_gt]
  refine measureReal_mono fun ω hω ↦ ?_
  have hsum_eq : ∀ m' : ℕ,
      walkSum (fun k ω' ↦ ∑ j ∈ Finset.range N, ((X (k * N + j) ω' : ℝ) - (c : ℝ))) m' ω =
        ((∑ i ∈ Finset.range (m' * N), ((X i ω : ℤ) - (c : ℤ)) : ℤ) : ℝ) := fun m' ↦ by
    rw [walkSum_def]
    induction m' with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
      push_cast
      congr 1
  rcases hω with ⟨m, hm1, hm_gt⟩
  rw [Set.mem_ofPred_eq, int_lt_supDiscreteGain_iff]
  refine ⟨m * N, Nat.mul_pos hm1 hN, ?_⟩
  rw [hsum_eq m] at hm_gt
  exact_mod_cast hm_gt

private lemma iIndepFun_fin_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) :
    iIndepFun (fun (k : ℕ) (ω : Ω) (j : Fin N) ↦ X (k * N + j.1) ω) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let e : ℕ × Fin N → ℕ := fun p ↦ p.1 * N + p.2.1
  have he_inj : Function.Injective e := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
    dsimp only [e] at h
    have hj₁ : j₁.1 < N := j₁.isLt
    have hj₂ : j₂.1 < N := j₂.isLt
    have hdiv : (k₁ * N + j₁.1) / N = (k₂ * N + j₂.1) / N := congrArg (· / N) h
    have hmod : (k₁ * N + j₁.1) % N = (k₂ * N + j₂.1) % N := congrArg (· % N) h
    simp_rw [mul_comm _ N] at hdiv hmod
    have hk : k₁ = k₂ := by
      have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hj₁
      rwa [Nat.mul_add_div hN, Nat.mul_add_div hN, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂,
        add_zero, add_zero] at hdiv
    have hj : j₁ = j₂ := Fin.ext <| by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using hmod
    exact Prod.ext hk hj
  have hind_prod : iIndepFun (fun (p : ℕ × Fin N) ω ↦ X (e p) ω) P :=
    hindep.precomp he_inj
  have hmap_flat : P.map (fun ω (p : ℕ × Fin N) ↦ X (e p) ω) =
      Measure.infinitePi fun p : ℕ × Fin N ↦ P.map (X (e p)) :=
    hind_prod.map_fun_eq_infinitePi_map fun p ↦ hmeas (e p)
  have hblock_inj : ∀ k : ℕ, Function.Injective (fun j : Fin N ↦ k * N + j.1) := fun k j₁ j₂ hj ↦
    Fin.ext (by dsimp at hj; omega)
  have hblock_indep : ∀ k : ℕ, iIndepFun (fun (j : Fin N) ω ↦ X (k * N + j.1) ω) P := fun k ↦
    hindep.precomp (hblock_inj k)
  have hmap_block : ∀ k : ℕ,
      Measure.infinitePi (fun j : Fin N ↦ P.map (X (e (k, j)))) =
        P.map (fun ω (j : Fin N) ↦ X (k * N + j.1) ω) := fun k ↦ by
    rw [Measure.infinitePi_eq_pi]
    exact ((hblock_indep k).map_fun_eq_pi_map fun j : Fin N ↦
      (hmeas (k * N + j.1)).aemeasurable).symm
  let Z : ℕ → Ω → (Fin N → ℕ) := fun k ω j ↦ X (k * N + j.1) ω
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ measurable_pi_iff.mpr fun j ↦ hmeas _
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas).mpr ?_
  have hcurry_comp : (MeasurableEquiv.curry ℕ (Fin N) ℕ) ∘
      (fun ω (p : ℕ × Fin N) ↦ X (e p) ω) = fun ω k ↦ Z k ω := by
    ext ω k j
    rfl
  have hflat_eq : (fun p : ℕ × Fin N ↦ P.map (X (e p))) =
      fun p : ℕ × Fin N ↦ P.map (X (e (p.1, p.2))) := rfl
  rw [← hcurry_comp, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin N) ℕ).measurable
      (measurable_pi_iff.mpr fun p ↦ hmeas (e p)),
    hmap_flat, hflat_eq, Measure.infinitePi_map_curry (fun i j ↦ P.map (X (e (i, j))))]
  congr 1
  funext k
  exact hmap_block k

/-- **Theorem 1** (`\label{thm:discrete}`): suppose the discrete-time risk model has integer premium
`c ≥ 1`, period `N ≥ 1`, independent `ℕ`-valued claims `X_i` satisfying the `N`-seasonal
periodicity `X_{i + N} =^d X_i`, neutral net profit condition `cN - 𝔼[∑_{j < N} X_j] = 0`, and
nondegeneracy `P(∑_{j < N} X_j = cN) < 1`. Then `ψ(u) = 1` and `φ(u) = 0` for all `u : ℕ`. -/
theorem thm_discrete {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c N : ℕ} (hc : 0 < c) (hN : 0 < N) {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hper : ∀ i, IdentDistrib (X (i + N)) (X i) P P)
    (h_net : (c : ℝ) * (N : ℝ) - ∫ ω, ∑ j ∈ Finset.range N, (X j ω : ℝ) ∂P = 0)
    (h_nondeg : P {ω | ∑ j ∈ Finset.range N, X j ω = c * N} < 1) (u : ℕ) :
    discreteRuinProb P u c X = 1 ∧ discreteSurvivalProb P u c X = 0 := by
  let X' : ℕ → Ω → ℕ := fun i ↦ (hper i).aemeasurable_snd.mk (X i)
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hper i).aemeasurable_snd.measurable_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hper i).aemeasurable_snd.ae_eq_mk
  have hindep' : iIndepFun X' P := hindep.congr hX_ae
  have hper' : ∀ i, IdentDistrib (X' (i + N)) (X' i) P P := fun i ↦
    ((hper (i + N)).aemeasurable_snd.identDistrib_mk.symm.trans (hper i)).trans
      (hper i).aemeasurable_snd.identDistrib_mk
  have hruin_eq : discreteRuinProb P u c X = discreteRuinProb P u c X' := by
    rw [discreteRuinProb_eq_prob_supDiscreteGain_gt, discreteRuinProb_eq_prob_supDiscreteGain_gt]
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    simp only [int_lt_supDiscreteGain_iff]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
      have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - (c : ℤ)) =
          ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - (c : ℤ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
      rw [hs]
  have hsurv_eq : discreteSurvivalProb P u c X = discreteSurvivalProb P u c X' := by
    rw [discreteSurvivalProb_def, discreteSurvivalProb_def]
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    simp only [supDiscreteGain_le_int_iff]
    exact forall₂_congr fun k _ ↦ by
      have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - (c : ℤ)) =
          ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - (c : ℤ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
      rw [hs]
  let Z : ℕ → Ω → (Fin N → ℕ) := fun k ω j ↦ X' (k * N + j.1) ω
  have hZ_indep : iIndepFun Z P := iIndepFun_fin_blocks hX_meas hindep'
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ measurable_pi_iff.mpr fun j ↦ hX_meas _
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P := fun k ↦ by
    have hblock_inj : ∀ m : ℕ, Function.Injective (fun j : Fin N ↦ m * N + j.1) :=
      fun m j₁ j₂ hj ↦ Fin.ext (by dsimp at hj; omega)
    have hblock_indep : ∀ m : ℕ, iIndepFun (fun (j : Fin N) ω ↦ X' (m * N + j.1) ω) P := fun m ↦
      hindep'.precomp (hblock_inj m)
    refine IdentDistrib.pi (fun j ↦ ?_) (hblock_indep k) (hblock_indep 0)
    simpa using identDistrib_periodic_shift hper' k j.1
  let g : (Fin N → ℕ) → ℝ := fun v ↦ ∑ j : Fin N, ((v j : ℝ) - (c : ℝ))
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range N, ((X' (k * N + j) ω : ℝ) - (c : ℝ))
  have hY_eq : ∀ k, Y k = g ∘ Z k := fun k ↦ by
    ext ω
    simp only [Y, Z, g, Function.comp_apply]
    rw [← Fin.sum_univ_eq_sum_range]
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hX_meas (k * N + j))).sub
        measurable_const
  have hY_indep : iIndepFun Y P := by
    have heq : Y = fun k ↦ g ∘ Z k := funext hY_eq
    rw [heq]
    exact hZ_indep.comp (fun _ ↦ g) (fun _ ↦ measurable_of_countable g)
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦ by
    rw [hY_eq k, hY_eq 0]
    exact (hZ_ident k).comp (measurable_of_countable g)
  let S_N : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, (X' j ω : ℝ)
  have hS_ae : (fun ω ↦ ∑ j ∈ Finset.range N, (X j ω : ℝ)) =ᵐ[P] S_N := by
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  have hS_int_eq : ∫ ω, S_N ω ∂P = (c : ℝ) * (N : ℝ) := by
    rw [← integral_congr_ae hS_ae]
    linarith [h_net]
  have hS_int : Integrable S_N P := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hS_int_eq]
    positivity
  have hY0_eq : Y 0 = fun ω ↦ S_N ω - (c : ℝ) * (N : ℝ) := by
    ext ω
    simp only [Y, S_N, zero_mul, zero_add, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hY0_int : Integrable (Y 0) P := by
    rw [hY0_eq]
    exact hS_int.sub (integrable_const _)
  have hY0_zero : ∫ ω, Y 0 ω ∂P = 0 := by
    rw [hY0_eq, integral_sub hS_int (integrable_const _), integral_const, probReal_univ, one_smul,
      hS_int_eq, sub_self]
  have hY0_nondeg : P.real {ω | Y 0 ω = 0} < 1 := by
    have hset_eq : ({ω | Y 0 ω = 0} : Set Ω) =ᵐ[P] {ω | ∑ j ∈ Finset.range N, X j ω = c * N} := by
      filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
      simp only [Y, zero_mul, zero_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, sub_eq_zero]
      have hsum_eq : ∑ j ∈ Finset.range N, (X' j ω : ℝ) =
          ((∑ j ∈ Finset.range N, X j ω : ℕ) : ℝ) := by
        push_cast
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
      rw [hsum_eq, mul_comm (N : ℝ) (c : ℝ)]
      exact_mod_cast Iff.rfl
    rw [measureReal_congr hset_eq, measureReal_def]
    exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top h_nondeg).trans_eq ENNReal.toReal_one
  have hprob_one := meanZero_walk_prob_exists_gt hY_meas hY_indep hY_ident hY0_int hY0_zero
    hY0_nondeg (u : ℝ)
  have hblock := discreteRuinProb_block_le (P := P) (c := c) hN (X := X') u
  have hruin'_one : discreteRuinProb P u c X' = 1 :=
    le_antisymm (by rw [discreteRuinProb_def]; exact measureReal_le_one) (hprob_one ▸ hblock)
  have hruin_one : discreteRuinProb P u c X = 1 := hruin_eq.trans hruin'_one
  have hsurv_zero : discreteSurvivalProb P u c X = 0 := by
    rw [hsurv_eq, discreteSurvivalProb_eq_one_sub_discreteRuinProb u c hX_meas, hruin'_one,
      sub_self]
  exact ⟨hruin_one, hsurv_zero⟩

end SeasonalTheorem

/-! ### 3. Section 3 compiled-text errata witnesses and sharp repairs -/

section SeasonalErrata

private lemma infinitePi_eval_iIndep {ι : Type*} (μ : ι → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun (i : ι) (ω : ι → ℕ) ↦ ω i) (Measure.infinitePi μ) :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma infinitePi_eval_identDistrib_of_eq (μ : ℕ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] {N : ℕ} (hper : ∀ i, μ (i + N) = μ i) (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℕ ↦ ω (i + N)) (fun ω : ℕ → ℕ ↦ ω i)
      (Measure.infinitePi μ) (Measure.infinitePi μ) := by
  refine ⟨(measurable_pi_apply (i + N)).aemeasurable, (measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval, hper i]

private lemma integrable_natCast_infinitePi_of_two_dirac (μ : ℕ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] (j : ℕ) {a b : ℕ} {p q : ℝ≥0∞}
    (hmap : μ j = p • Measure.dirac a + q • Measure.dirac b) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    Integrable (fun ω : ℕ → ℕ ↦ (ω j : ℝ)) (Measure.infinitePi μ) ∧
      ∫ ω : ℕ → ℕ, (ω j : ℝ) ∂(Measure.infinitePi μ) =
        p.toReal * (a : ℝ) + q.toReal * (b : ℝ) := by
  have hm : Measurable (fun ω : ℕ → ℕ ↦ ω j) := measurable_pi_apply j
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hf_m : Measurable f := measurable_of_countable f
  have hlaw :
      (Measure.infinitePi μ).map (fun ω ↦ ω j) = p • Measure.dirac a + q • Measure.dirac b :=
    (Measure.infinitePi_map_eval μ j).trans hmap
  have hint_dirac : ∀ n : ℕ, Integrable f (Measure.dirac n) := fun n ↦
    ⟨hf_m.aestronglyMeasurable, by simp [HasFiniteIntegral]⟩
  have hint_nu : Integrable f (p • Measure.dirac a + q • Measure.dirac b) :=
    ((hint_dirac a).smul_measure hp).add_measure ((hint_dirac b).smul_measure hq)
  have hint_P : Integrable (fun ω : ℕ → ℕ ↦ (ω j : ℝ)) (Measure.infinitePi μ) := by
    refine (integrable_map_measure hf_m.aestronglyMeasurable hm.aemeasurable).mp ?_
    rwa [hlaw]
  have hint_eq : ∫ ω : ℕ → ℕ, (ω j : ℝ) ∂(Measure.infinitePi μ) =
      p.toReal * (a : ℝ) + q.toReal * (b : ℝ) := by
    calc ∫ ω : ℕ → ℕ, (ω j : ℝ) ∂(Measure.infinitePi μ)
        = ∫ x : ℕ, f x ∂((Measure.infinitePi μ).map fun ω ↦ ω j) :=
          (integral_map hm.aemeasurable hf_m.aestronglyMeasurable).symm
      _ = ∫ x : ℕ, f x ∂(p • Measure.dirac a + q • Measure.dirac b) := by rw [hlaw]
      _ = ∫ x : ℕ, f x ∂(p • Measure.dirac a) + ∫ x : ℕ, f x ∂(q • Measure.dirac b) :=
          integral_add_measure ((hint_dirac a).smul_measure hp) ((hint_dirac b).smul_measure hq)
      _ = p.toReal * (a : ℝ) + q.toReal * (b : ℝ) := by
          rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
            smul_eq_mul, smul_eq_mul]
  exact ⟨hint_P, hint_eq⟩

private lemma isProbabilityMeasure_half_dirac (a b : ℕ) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- **Section 3 erratum counterexample 1** (`sample.tex`, lines 314–318):
with `c = 2`, `N = 2`, `X_0 ≡ 3`, and `X_1 ~ ½ δ_0 + ½ δ_2`, all hypotheses of Theorem 1 hold
(`cN - 𝔼[S_N] = 0` and `P(S_N = cN) = 0 < 1`), yet `P(X_0 ≥ c) = 1` and `P(X_0 < c) = 0`.
Thus `P(X_j ≥ c) = 1` and `P(S_N = cN) < 1` do not imply `cN - 𝔼[S_N] < 0` for an arbitrary fixed
coordinate `j ∈ {0, …, N - 1}` when `N ≥ 2`. -/
theorem erratum_seasonal_min_counterexample :
    ∃ (P : Measure (ℕ → ℕ)) (X : ℕ → (ℕ → ℕ) → ℕ),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X (i + 2)) (X i) P P) ∧
      (2 : ℝ) * (2 : ℝ) - ∫ ω, ∑ j ∈ Finset.range 2, (X j ω : ℝ) ∂P = 0 ∧
      P {ω | ∑ j ∈ Finset.range 2, X j ω = 2 * 2} < 1 ∧
      P {ω | 2 ≤ X 0 ω} = 1 ∧
      P {ω | X 0 ω < 2} = 0 := by
  let ν₀ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 3 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3
  let ν₁ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_half_dirac 3 3
  let _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_half_dirac 0 2
  let μ : ℕ → Measure ℕ := fun i ↦ if i % 2 = 0 then ν₀ else ν₁
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp only [μ]
    split_ifs <;> infer_instance
  let P : Measure (ℕ → ℕ) := Measure.infinitePi μ
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hind : iIndepFun X P := infinitePi_eval_iIndep μ
  have hper_μ : ∀ i, μ (i + 2) = μ i := fun i ↦ by simp [μ]
  have hper : ∀ i, IdentDistrib (X (i + 2)) (X i) P P :=
    infinitePi_eval_identDistrib_of_eq μ hper_μ
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨hX0_int, hX0_mean⟩ := integrable_natCast_infinitePi_of_two_dirac μ 0
    (show μ 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac 3 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3 by simp [μ, ν₀])
    hhalf_ne hhalf_ne
  obtain ⟨hX1_int, hX1_mean⟩ := integrable_natCast_infinitePi_of_two_dirac μ 1
    (show μ 1 = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 by simp [μ, ν₁])
    hhalf_ne hhalf_ne
  have h_net : (2 : ℝ) * (2 : ℝ) - ∫ ω, ∑ j ∈ Finset.range 2, (X j ω : ℝ) ∂P = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [integral_add hX0_int hX1_int, hX0_mean, hX1_mean, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  have hX0_eq3 : P {ω | X 0 ω = 3} = 1 := by
    rw [show {ω : ℕ → ℕ | X 0 ω = 3} = (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' {3} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 3),
      Measure.infinitePi_map_eval]
    simp only [μ, Nat.zero_mod, ↓reduceIte, ν₀, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton 3), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hm1_e1 : MeasurableSet {ω : ℕ → ℕ | X 1 ω = 0 ∨ X 1 ω = 2} := by
    rw [show {ω : ℕ → ℕ | X 1 ω = 0 ∨ X 1 ω = 2} = (fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {0, 2} from rfl]
    exact (measurable_pi_apply 1) ((Set.to_countable _).measurableSet)
  have hX1_ev : P {ω | X 1 ω = 0 ∨ X 1 ω = 2} = 1 := by
    rw [show {ω : ℕ → ℕ | X 1 ω = 0 ∨ X 1 ω = 2} = (fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {0, 2} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) ((Set.to_countable _).measurableSet),
      Measure.infinitePi_map_eval]
    simp only [μ, Nat.one_mod, one_ne_zero, ↓reduceIte, ν₁, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ((Set.to_countable _).measurableSet)]
    rw [Set.indicator_of_mem (Or.inl rfl), Set.indicator_of_mem (Or.inr rfl)]
    simp only [Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hS_lt : P {ω | ∑ j ∈ Finset.range 2, X j ω = 2 * 2} < 1 := by
    have hnull : P {ω | ∑ j ∈ Finset.range 2, X j ω = 2 * 2} = 0 := by
      have h0c : P ({ω | X 0 ω = 3}ᶜ) = 0 :=
        (prob_compl_eq_zero_iff ((measurable_pi_apply 0) (measurableSet_singleton 3))).mpr hX0_eq3
      have h1c : P ({ω | X 1 ω = 0 ∨ X 1 ω = 2}ᶜ) = 0 :=
        (prob_compl_eq_zero_iff hm1_e1).mpr hX1_ev
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null h0c h1c)
      rw [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.sum_range_one] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1 | h1⟩ <;> dsimp only [X] at hω h0 h1 <;> omega
    rw [hnull]
    exact zero_lt_one
  have hX0_ge : P {ω | 2 ≤ X 0 ω} = 1 :=
    le_antisymm prob_le_one (hX0_eq3 ▸ measure_mono fun ω (hω : X 0 ω = 3) ↦ by
      simp only [Set.mem_ofPred_eq]
      dsimp only [X] at hω ⊢
      omega)
  have hX0_lt : P {ω | X 0 ω < 2} = 0 := by
    have hm : MeasurableSet {ω : ℕ → ℕ | 2 ≤ X 0 ω} :=
      (measurable_pi_apply 0) measurableSet_Ici
    have hcomp : {ω : ℕ → ℕ | X 0 ω < 2} = ({ω : ℕ → ℕ | 2 ≤ X 0 ω})ᶜ := by
      ext ω
      simp
    rw [hcomp, (prob_compl_eq_zero_iff hm).mpr hX0_ge]
  exact ⟨P, X, inferInstance, hind, hper, h_net, hS_lt, hX0_ge, hX0_lt⟩

/-- **Section 3 erratum counterexample 2** (`sample.tex`, lines 314–318):
with `c = 2`, `N = 2`, `X_0 ≡ 1`, and `X_1 ~ ½ δ_2 + ½ δ_4`, all hypotheses of Theorem 1 hold,
yet **neither** coordinate `j ∈ {0, 1}` simultaneously satisfies `P(X_j < c) > 0` and takes at least
two distinct values with positive probability (`X_0` is degenerate at `1 < 2`, while `X_1 ≥ 2`
a.s.).
Thus the perturbation pair `(X^*_j, X_j)` cannot in general require both a value in `{0, …, c - 1}`
and a strictly larger support value in the same coordinate `j`. -/
theorem erratum_seasonal_nondegenerate_counterexample :
    ∃ (P : Measure (ℕ → ℕ)) (X : ℕ → (ℕ → ℕ) → ℕ),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X (i + 2)) (X i) P P) ∧
      (2 : ℝ) * (2 : ℝ) - ∫ ω, ∑ j ∈ Finset.range 2, (X j ω : ℝ) ∂P = 0 ∧
      P {ω | ∑ j ∈ Finset.range 2, X j ω = 2 * 2} < 1 ∧
      ∀ j : Fin 2, ¬ (0 < P {ω | X j.1 ω < 2} ∧
        ∃ k l : ℕ, k < l ∧ 0 < discretePMF P (X j.1) k ∧ 0 < discretePMF P (X j.1) l) := by
  let ν₀ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let ν₁ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 2 + (1 / 2 : ℝ≥0∞) • Measure.dirac 4
  let _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_half_dirac 1 1
  let _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_half_dirac 2 4
  let μ : ℕ → Measure ℕ := fun i ↦ if i % 2 = 0 then ν₀ else ν₁
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp only [μ]
    split_ifs <;> infer_instance
  let P : Measure (ℕ → ℕ) := Measure.infinitePi μ
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hind : iIndepFun X P := infinitePi_eval_iIndep μ
  have hper_μ : ∀ i, μ (i + 2) = μ i := fun i ↦ by simp [μ]
  have hper : ∀ i, IdentDistrib (X (i + 2)) (X i) P P :=
    infinitePi_eval_identDistrib_of_eq μ hper_μ
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨hX0_int, hX0_mean⟩ := integrable_natCast_infinitePi_of_two_dirac μ 0
    (show μ 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 by simp [μ, ν₀])
    hhalf_ne hhalf_ne
  obtain ⟨hX1_int, hX1_mean⟩ := integrable_natCast_infinitePi_of_two_dirac μ 1
    (show μ 1 = (1 / 2 : ℝ≥0∞) • Measure.dirac 2 + (1 / 2 : ℝ≥0∞) • Measure.dirac 4 by simp [μ, ν₁])
    hhalf_ne hhalf_ne
  have h_net : (2 : ℝ) * (2 : ℝ) - ∫ ω, ∑ j ∈ Finset.range 2, (X j ω : ℝ) ∂P = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [integral_add hX0_int hX1_int, hX0_mean, hX1_mean, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  have hX0_eq1 : P {ω | X 0 ω = 1} = 1 := by
    rw [show {ω : ℕ → ℕ | X 0 ω = 1} = (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' {1} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 1),
      Measure.infinitePi_map_eval]
    simp only [μ, Nat.zero_mod, ↓reduceIte, ν₀, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton 1), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hm1_e2 : MeasurableSet {ω : ℕ → ℕ | X 1 ω = 2 ∨ X 1 ω = 4} := by
    rw [show {ω : ℕ → ℕ | X 1 ω = 2 ∨ X 1 ω = 4} = (fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {2, 4} from rfl]
    exact (measurable_pi_apply 1) ((Set.to_countable _).measurableSet)
  have hX1_ev : P {ω | X 1 ω = 2 ∨ X 1 ω = 4} = 1 := by
    rw [show {ω : ℕ → ℕ | X 1 ω = 2 ∨ X 1 ω = 4} = (fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {2, 4} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) ((Set.to_countable _).measurableSet),
      Measure.infinitePi_map_eval]
    simp only [μ, Nat.one_mod, one_ne_zero, ↓reduceIte, ν₁, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ((Set.to_countable _).measurableSet)]
    rw [Set.indicator_of_mem (Or.inl rfl), Set.indicator_of_mem (Or.inr rfl)]
    simp only [Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have h1c : P ({ω | X 1 ω = 2 ∨ X 1 ω = 4}ᶜ) = 0 :=
    (prob_compl_eq_zero_iff hm1_e2).mpr hX1_ev
  have hS_lt : P {ω | ∑ j ∈ Finset.range 2, X j ω = 2 * 2} < 1 := by
    have hnull : P {ω | ∑ j ∈ Finset.range 2, X j ω = 2 * 2} = 0 := by
      have h0c : P ({ω | X 0 ω = 1}ᶜ) = 0 :=
        (prob_compl_eq_zero_iff ((measurable_pi_apply 0) (measurableSet_singleton 1))).mpr hX0_eq1
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null h0c h1c)
      rw [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.sum_range_one] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1 | h1⟩ <;> dsimp only [X] at hω h0 h1 <;> omega
    rw [hnull]
    exact zero_lt_one
  refine ⟨P, X, inferInstance, hind, hper, h_net, hS_lt, fun j ↦ ?_⟩
  fin_cases j
  · rintro ⟨_, k, l, hkl, hk, hl⟩
    have h0c : P ({ω | X 0 ω = 1}ᶜ) = 0 :=
      (prob_compl_eq_zero_iff ((measurable_pi_apply 0) (measurableSet_singleton 1))).mpr hX0_eq1
    have hne_one : ∀ m : ℕ, m ≠ 1 → discretePMF P (X 0) m = 0 := fun m hm ↦ by
      have hm_null : P {ω | X 0 ω = m} = 0 :=
        measure_mono_null (fun ω (hω : X 0 ω = m) ↦ fun (h1 : X 0 ω = 1) ↦
          hm (hω.symm.trans h1)) h0c
      rw [discretePMF_apply, measureReal_def, hm_null, ENNReal.toReal_zero]
    by_cases hk1 : k = 1
    · rw [hne_one l (by omega)] at hl
      exact lt_irrefl 0 hl
    · rw [hne_one k hk1] at hk
      exact lt_irrefl 0 hk
  · rintro ⟨hlt2, _⟩
    have hnull : P {ω | X 1 ω < 2} = 0 :=
      measure_mono_null (fun ω (hω : X 1 ω < 2) ↦ by
        rintro (h | h) <;> dsimp only [X] at hω h <;> omega) h1c
    rw [hnull] at hlt2
    exact lt_irrefl 0 hlt2

/-- **Sharp repair 1** for Section 3 lines 314–318: under the neutral net profit condition
`cN - 𝔼[∑_{j < N} X_j] = 0` and nondegeneracy `P(∑_{j < N} X_j = cN) < 1` (with `c > 0`, `N > 0`),
there exists *some* seasonal coordinate `j < N` and value `k < c` with `0 < discretePMF P (X j) k`
(and `0 < P {ω | X j ω < c}`). -/
theorem exists_coord_lt_premium_of_seasonal_net_profit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (h_net : (c : ℝ) * (N : ℝ) - ∫ ω, ∑ j ∈ Finset.range N, (X j ω : ℝ) ∂P = 0)
    (h_nondeg : P {ω | ∑ j ∈ Finset.range N, X j ω = c * N} < 1) :
    ∃ j ∈ Finset.range N, ∃ k : ℕ, k < c ∧ 0 < discretePMF P (X j) k ∧
      0 < P {ω | X j ω < c} := by
  let S_N : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range N, (X j ω : ℝ)
  have hS_int_eq : ∫ ω, S_N ω ∂P = (c : ℝ) * (N : ℝ) := by
    dsimp only [S_N]
    linarith [h_net]
  have hS_int : Integrable S_N P := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hS_int_eq]
    positivity
  have hex_j : ∃ j ∈ Finset.range N, 0 < P {ω | X j ω < c} := by
    by_contra! hall
    have hge_ae : ∀ j ∈ Finset.range N, ∀ᵐ ω ∂P, c ≤ X j ω := fun j hj ↦ by
      have h0 : P {ω | X j ω < c} = 0 := le_antisymm (hall j hj) bot_le
      rw [ae_iff]
      convert h0 using 2
      ext ω
      simp
    have hS_ge : ∀ᵐ ω ∂P, (c : ℝ) * (N : ℝ) ≤ S_N ω := by
      have hfin : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range N, c ≤ X j ω :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr hge_ae
      filter_upwards [hfin] with ω hω
      have hsum_nat : c * N ≤ ∑ j ∈ Finset.range N, X j ω := by
        calc c * N = ∑ j ∈ Finset.range N, c := by simp [mul_comm]
          _ ≤ ∑ j ∈ Finset.range N, X j ω := Finset.sum_le_sum hω
      simpa only [S_N, Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hsum_nat
    have hS_ae_eq : S_N =ᵐ[P] fun _ ↦ (c : ℝ) * (N : ℝ) := by
      have hsub_int : Integrable (fun ω ↦ S_N ω - (c : ℝ) * (N : ℝ)) P :=
        hS_int.sub (integrable_const _)
      have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ S_N ω - (c : ℝ) * (N : ℝ) :=
        hS_ge.mono fun _ h ↦ sub_nonneg.mpr h
      have hsub_zero : ∫ ω, (S_N ω - (c : ℝ) * (N : ℝ)) ∂P = 0 := by
        rw [integral_sub hS_int (integrable_const _), integral_const, probReal_univ, one_smul,
          hS_int_eq, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub_zero
      filter_upwards [hae0] with ω hω
      exact sub_eq_zero.mp hω
    have hfull : P {ω | ∑ j ∈ Finset.range N, X j ω = c * N} = 1 := by
      have hae_nat : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range N, X j ω = c * N := by
        filter_upwards [hS_ae_eq] with ω hω
        dsimp only [S_N] at hω
        have hcast : ((∑ j ∈ Finset.range N, X j ω : ℕ) : ℝ) = ((c * N : ℕ) : ℝ) := by
          push_cast
          exact hω
        exact Nat.cast_injective hcast
      have hS_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range N, X j ω) P :=
        Finset.aemeasurable_fun_sum _ fun j _ ↦ hX j
      obtain ⟨g, hg_m, hg_ae⟩ := hS_aem
      have hset_ae : ({ω | ∑ j ∈ Finset.range N, X j ω = c * N} : Set Ω) =ᵐ[P]
          {ω | g ω = c * N} := by
        filter_upwards [hg_ae] with ω hω
        simp [hω]
      have hg1 : P {ω | g ω = c * N} = 1 := by
        refine (prob_compl_eq_zero_iff (hg_m (measurableSet_singleton (c * N)))).mp ?_
        rw [ae_iff] at hae_nat
        refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hae_nat (ae_iff.mp hg_ae))
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        exact hω (hnot.2.symm.trans hnot.1)
      calc P {ω | ∑ j ∈ Finset.range N, X j ω = c * N}
          = P {ω | g ω = c * N} := measure_congr hset_ae
        _ = 1 := hg1
    exact h_nondeg.ne hfull
  obtain ⟨j, hj, hlt_pos⟩ := hex_j
  have hlt_eq : {ω : Ω | X j ω < c} = ⋃ k ∈ Finset.range c, {ω : Ω | X j ω = k} := by
    ext ω
    simp [Finset.mem_range]
  have hlt_u : 0 < P (⋃ k ∈ Finset.range c, {ω : Ω | X j ω = k}) := hlt_eq ▸ hlt_pos
  have hex_k : ∃ k ∈ Finset.range c, P {ω | X j ω = k} ≠ 0 := by
    by_contra! hall
    have hzero : P (⋃ k ∈ Finset.range c, {ω : Ω | X j ω = k}) = 0 :=
      le_antisymm ((measure_biUnion_finset_le (Finset.range c) _).trans
        (Finset.sum_eq_zero hall).le) bot_le
    exact hlt_u.ne' hzero
  obtain ⟨k, hk, hk_ne⟩ := hex_k
  refine ⟨j, hj, k, Finset.mem_range.mp hk, ?_, hlt_pos⟩
  rw [discretePMF_apply, measureReal_def]
  exact ENNReal.toReal_pos hk_ne (measure_ne_top P _)

/-- **Sharp repair 2** for Section 3 lines 314–318: under `cN - 𝔼[S_N] = 0` and
`P(S_N = cN) < 1`, there exists *some* seasonal coordinate `j < N` taking at least two distinct
values `k < l` with `0 < discretePMF P (X j) k` and `0 < discretePMF P (X j) l` (sufficient to
form a coupled downward perturbation `(X^*_j, X_j)` without needing `k < c` on the same
coordinate). -/
theorem exists_nondegenerate_coord_pair_of_seasonal_net_profit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c N : ℕ}
    {X : ℕ → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) P)
    (h_net : (c : ℝ) * (N : ℝ) - ∫ ω, ∑ j ∈ Finset.range N, (X j ω : ℝ) ∂P = 0)
    (h_nondeg : P {ω | ∑ j ∈ Finset.range N, X j ω = c * N} < 1) :
    ∃ j ∈ Finset.range N, ∃ k l : ℕ, k < l ∧
      0 < discretePMF P (X j) k ∧ 0 < discretePMF P (X j) l := by
  by_contra! hall
  have hcoord_const : ∀ j ∈ Finset.range N, ∃ m : ℕ, discretePMF P (X j) m = 1 := fun j hj ↦ by
    obtain ⟨hh_sum, hh_one⟩ := discretePMF_tsum (hX j)
    have hh_nn : ∀ m : ℕ, 0 ≤ discretePMF P (X j) m := fun m ↦ by
      rw [discretePMF_apply]
      exact measureReal_nonneg
    have hex_m : ∃ m : ℕ, 0 < discretePMF P (X j) m := by
      by_contra! hle0
      have hzero : ∀ m : ℕ, discretePMF P (X j) m = 0 := fun m ↦
        le_antisymm (hle0 m) (hh_nn m)
      simp_rw [hzero, tsum_zero] at hh_one
      exact zero_ne_one hh_one
    obtain ⟨m, hm_pos⟩ := hex_m
    refine ⟨m, ?_⟩
    have huniq : ∀ k : ℕ, k ≠ m → discretePMF P (X j) k = 0 := fun k hkm ↦ by
      by_contra hne0
      have hk_pos : 0 < discretePMF P (X j) k :=
        lt_of_le_of_ne (hh_nn k) (Ne.symm hne0)
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · exact (hall j hj k m hlt hk_pos).not_gt hm_pos
      · exact (hall j hj m k hgt hm_pos).not_gt hk_pos
    rw [← hh_one, tsum_eq_single m huniq]
  choose m hm_one using fun j : Fin N ↦ hcoord_const j.1 (Finset.mem_range.mpr j.2)
  have hm_ae : ∀ j : Fin N, ∀ᵐ ω ∂P, X j.1 ω = m j := fun j ↦ by
    obtain ⟨g, hg_m, hg_ae⟩ := hX j.1
    have hgm : P {ω | g ω = m j} = 1 := by
      have hset : ({ω | X j.1 ω = m j} : Set Ω) =ᵐ[P] {ω | g ω = m j} := by
        filter_upwards [hg_ae] with ω hω
        simp [hω]
      have hm_real := hm_one j
      rw [discretePMF_apply] at hm_real
      have hm_eq : P.real {ω | g ω = m j} = 1 := by
        rw [← measureReal_congr hset]
        exact hm_real
      rw [measureReal_def] at hm_eq
      exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans
        (by rw [hm_eq, ENNReal.ofReal_one])
    have hgc : P {ω | g ω ≠ m j} = 0 :=
      (prob_compl_eq_zero_iff (hg_m (measurableSet_singleton (m j)))).mpr hgm
    rw [ae_iff]
    refine measure_mono_null (fun ω (hω : X j.1 ω ≠ m j) ↦ ?_) (measure_union_null hgc
      (ae_iff.mp hg_ae))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hω (hnot.2.trans hnot.1)
  have hS_ae : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range N, X j ω = ∑ j : Fin N, m j := by
    have hfin : ∀ᵐ ω ∂P, ∀ j : Fin N, X j.1 ω = m j := ae_all_iff.mpr hm_ae
    filter_upwards [hfin] with ω hω
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  have hS_int : ∫ ω, ∑ j ∈ Finset.range N, (X j ω : ℝ) ∂P = ((∑ j : Fin N, m j : ℕ) : ℝ) := by
    have hae_r : (fun ω ↦ ∑ j ∈ Finset.range N, (X j ω : ℝ)) =ᵐ[P]
        fun _ ↦ ((∑ j : Fin N, m j : ℕ) : ℝ) := by
      filter_upwards [hS_ae] with ω hω
      exact_mod_cast hω
    rw [integral_congr_ae hae_r, integral_const, probReal_univ, one_smul]
  have hm_sum_eq : ∑ j : Fin N, m j = c * N := by
    rw [Nat.cast_sum] at hS_int
    have hr : ((∑ j : Fin N, m j : ℕ) : ℝ) = ((c * N : ℕ) : ℝ) := by
      push_cast
      linarith [h_net, hS_int]
    exact_mod_cast hr
  have hS_eq_cN : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range N, X j ω = c * N :=
    hS_ae.mono fun _ h ↦ h.trans hm_sum_eq
  have hS_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range N, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hX j
  obtain ⟨g, hg_m, hg_ae⟩ := hS_aem
  have hset_ae : ({ω | ∑ j ∈ Finset.range N, X j ω = c * N} : Set Ω) =ᵐ[P] {ω | g ω = c * N} :=
    hg_ae.mono fun ω hω ↦ by simp [hω]
  have hg1 : P {ω | g ω = c * N} = 1 := by
    refine (prob_compl_eq_zero_iff (hg_m (measurableSet_singleton (c * N)))).mp ?_
    refine measure_mono_null (fun ω (hω : g ω ≠ c * N) ↦ ?_)
      (measure_union_null (ae_iff.mp hS_eq_cN) (ae_iff.mp hg_ae))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hω (hnot.2.symm.trans hnot.1)
  have hfull : P {ω | ∑ j ∈ Finset.range N, X j ω = c * N} = 1 :=
    (measure_congr hset_ae).trans hg1
  exact h_nondeg.ne hfull

end SeasonalErrata

end Papers.arxiv_2306_01502

end
