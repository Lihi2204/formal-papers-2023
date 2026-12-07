module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.Model

import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Population and Subject-Specific Estimators and Measurability

Hierarchical Bayes posterior-mean estimators, projection/double-thresholding estimators, and
Lepskii data-driven adaptive estimators for the population function $g^*$ and subject-specific
function $f^{(1)}$ in `arXiv:2310.02968v3`, together with strong measurability, Parseval norm
identities, and algebraic posterior-mean equivalences under standard Lean axioms.

## Source correspondence
From `bodytext.tex` and `proofs_v5.tex`:
- Population thresholding and adaptive Lepskii estimators: `\eqref{eq:estg}`,
  `\eqref{eq:thresholdadaptg}`.
- Population posterior mean coordinate shrinkage: `\eqref{eq:gwnpostmeang}`.
- Subject-specific posterior mean, double-thresholding, and adaptive estimators:
  `\eqref{eq:estf}`, `\eqref{eq:thresholdadaptf}`, and Section S.1 (`\ref{sec:posteriorf}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Subject-1 projections and empirical coordinate means -/

namespace TwoLevelFreqSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- First-subject random function $f^{(1)}$ in the frequentist two-level model, defaulting to `0`
when `m = 0`. -/
def subjOneFunc (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (ω : Ω) : L2Unit :=
  if hm : 0 < m then M.subjFunc gStar ⟨0, hm⟩ ω else 0

/-- Definitional unfolding of `subjOneFunc`. -/
theorem subjOneFunc_def (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (ω : Ω) :
    M.subjOneFunc gStar ω = if hm : 0 < m then M.subjFunc gStar ⟨0, hm⟩ ω else 0 := by
  rfl

/-- Evaluation of `subjOneFunc` when `0 < m`. -/
@[simp]
theorem subjOneFunc_eq_of_pos (M : TwoLevelFreqSetup m Ω P) (hm : 0 < m) (gStar : L2Unit)
    (ω : Ω) :
    M.subjOneFunc gStar ω = M.subjFunc gStar ⟨0, hm⟩ ω := by
  simp [subjOneFunc, hm]

/-- Almost-everywhere strong measurability of `subjOneFunc`. -/
theorem aestronglyMeasurable_subjOneFunc (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) :
    AEStronglyMeasurable (M.subjOneFunc gStar) P := by
  by_cases hm : 0 < m
  · have heq : M.subjOneFunc gStar = karhunenLoeve M.ψ gStar M.tlam (M.ξ ⟨0, hm⟩) := by
      funext ω
      rw [M.subjOneFunc_eq_of_pos hm gStar ω, M.subjFunc_def]
    rw [heq]
    exact aestronglyMeasurable_karhunenLoeve M.ψ gStar M.tlam
      fun k ↦ (M.hξ_law ⟨0, hm⟩ k).aemeasurable
  · have heq : M.subjOneFunc gStar = fun _ ↦ (0 : L2Unit) := by
      funext ω
      simp [subjOneFunc, hm]
    rw [heq]
    exact aestronglyMeasurable_const

end TwoLevelFreqSetup

namespace TwoLevelBayesSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- First-subject random function $f^{(1)}$ in the hierarchical Bayesian model, defaulting to `0`
when `m = 0`. -/
def bayesSubjOneFunc (B : TwoLevelBayesSetup m Ω P) (ω : Ω) : L2Unit :=
  if hm : 0 < m then B.bayesSubjFunc ⟨0, hm⟩ ω else 0

/-- Definitional unfolding of `bayesSubjOneFunc`. -/
theorem bayesSubjOneFunc_def (B : TwoLevelBayesSetup m Ω P) (ω : Ω) :
    B.bayesSubjOneFunc ω = if hm : 0 < m then B.bayesSubjFunc ⟨0, hm⟩ ω else 0 := by
  rfl

/-- Evaluation of `bayesSubjOneFunc` when `0 < m`. -/
@[simp]
theorem bayesSubjOneFunc_eq_of_pos (B : TwoLevelBayesSetup m Ω P) (hm : 0 < m) (ω : Ω) :
    B.bayesSubjOneFunc ω = B.bayesSubjFunc ⟨0, hm⟩ ω := by
  simp [bayesSubjOneFunc, hm]

/-- Almost-everywhere strong measurability of `bayesSubjOneFunc`. -/
theorem aestronglyMeasurable_bayesSubjOneFunc (B : TwoLevelBayesSetup m Ω P) :
    AEStronglyMeasurable B.bayesSubjOneFunc P := by
  by_cases hm : 0 < m
  · have hpop : AEStronglyMeasurable B.popFunc P := by
      rw [funext B.popFunc_def]
      exact aestronglyMeasurable_karhunenLoeve B.ψ 0 B.lam fun k ↦ (B.hζ_law k).aemeasurable
    have hdev : AEStronglyMeasurable (karhunenLoeve B.ψ 0 B.tlam (B.ξ ⟨0, hm⟩)) P :=
      aestronglyMeasurable_karhunenLoeve B.ψ 0 B.tlam fun k ↦ (B.hξ_law ⟨0, hm⟩ k).aemeasurable
    have heq : B.bayesSubjOneFunc =
        fun ω ↦ B.popFunc ω + karhunenLoeve B.ψ 0 B.tlam (B.ξ ⟨0, hm⟩) ω := by
      funext ω
      rw [B.bayesSubjOneFunc_eq_of_pos hm ω, bayesSubjFunc_def, karhunenLoeve_def,
        karhunenLoeve_def, zero_add]
    rw [heq]
    exact hpop.add hdev
  · have heq : B.bayesSubjOneFunc = fun _ ↦ (0 : L2Unit) := by
      funext ω
      simp [bayesSubjOneFunc, hm]
    rw [heq]
    exact aestronglyMeasurable_const

end TwoLevelBayesSetup

/-- Coordinate `k` of the first subject's observation sequence $Y^{(1)}_k$, defaulting to `0`
when `m = 0`. -/
def subjOneObs {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) : ℝ :=
  if hm : 0 < m then Y ⟨0, hm⟩ k else 0

/-- Definitional unfolding of `subjOneObs`. -/
theorem subjOneObs_def {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    subjOneObs Y k = if hm : 0 < m then Y ⟨0, hm⟩ k else 0 := by
  rfl

/-- Evaluation of `subjOneObs` when `0 < m`. -/
@[simp]
theorem subjOneObs_apply_of_pos {m : ℕ} (hm : 0 < m) (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    subjOneObs Y k = Y ⟨0, hm⟩ k := by
  simp [subjOneObs, hm]

/-- Measurability of `subjOneObs` in the observation matrix `Y`. -/
theorem measurable_subjOneObs {m : ℕ} (k : ℕ) :
    Measurable (fun Y : Fin m → ℕ → ℝ ↦ subjOneObs Y k) := by
  by_cases hm : 0 < m
  · have h : Measurable (fun Y : Fin m → ℕ → ℝ ↦ Y ⟨0, hm⟩ k) :=
      (measurable_pi_apply k).comp (measurable_pi_apply (⟨0, hm⟩ : Fin m))
    simpa only [subjOneObs, hm, ↓reduceDIte] using h
  · simp only [subjOneObs, hm, ↓reduceDIte]
    exact measurable_const

/-- Empirical mean $m^{-1} \sum_{j=1}^m Y^{(j)}_k$ across all `m` subjects at coordinate `k`. -/
def allSubjMean {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, Y j k

/-- Definitional unfolding of `allSubjMean`. -/
theorem allSubjMean_def {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    allSubjMean Y k = (m : ℝ)⁻¹ * ∑ j : Fin m, Y j k := by
  rfl

/-- Measurability of `allSubjMean` in the observation matrix `Y`. -/
theorem measurable_allSubjMean {m : ℕ} (k : ℕ) :
    Measurable (fun Y : Fin m → ℕ → ℝ ↦ allSubjMean Y k) :=
  measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply k).comp (measurable_pi_apply j)

/-- Leave-one-out empirical mean $(m - 1)^{-1} \sum_{j=2}^m Y^{(j)}_k$ across subjects `j ≠ 0` at
coordinate `k`. -/
def otherSubjMean {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0 else Y j k

/-- Definitional unfolding of `otherSubjMean`. -/
theorem otherSubjMean_def {m : ℕ} (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    otherSubjMean Y k = ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0 else Y j k := by
  rfl

/-- Measurability of `otherSubjMean` in the observation matrix `Y`. -/
theorem measurable_otherSubjMean {m : ℕ} (k : ℕ) :
    Measurable (fun Y : Fin m → ℕ → ℝ ↦ otherSubjMean Y k) := by
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  by_cases hj : j.1 = 0
  · simp [hj]
  · have h : Measurable (fun Y : Fin m → ℕ → ℝ ↦ Y j k) :=
      (measurable_pi_apply k).comp (measurable_pi_apply j)
    simpa only [hj, ↓reduceIte] using h

private lemma sum_fin_split_zero {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ j : Fin m, f j) = f ⟨0, hm⟩ + ∑ j : Fin m, if j.1 = 0 then 0 else f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hm⟩)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ if j.1 = 0 then 0 else f j)
    (Finset.mem_univ ⟨0, hm⟩)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp [hj0]

/-! ### 2. General measurability and finite-sum Parseval helpers -/

/-- Strong measurability of `y ↦ hilbertSeries ψ (fun k ↦ c k y)` whenever all coordinate maps
`c k` are measurable. -/
theorem stronglyMeasurable_hilbertSeries_comp {α : Type*} [MeasurableSpace α]
    (ψ : HilbertBasis ℕ ℝ L2Unit) {c : ℕ → α → ℝ} (hc : ∀ k, Measurable (c k)) :
    StronglyMeasurable (fun y ↦ hilbertSeries ψ (fun k ↦ c k y)) := by
  classical
  let S : Set α := {y | Summable (fun k ↦ c k y ^ 2)}
  have hS_eq : S = ⋃ N : ℕ, ⋂ n : ℕ, {y | ∑ k ∈ Finset.range n, c k y ^ 2 ≤ (N : ℝ)} := by
    ext y
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hs
      obtain ⟨N, hN⟩ := exists_nat_ge (∑' k, c k y ^ 2)
      exact ⟨N, fun n ↦ (hs.sum_le_tsum (Finset.range n) fun k _ ↦ sq_nonneg _).trans hN⟩
    · rintro ⟨N, hN⟩
      exact summable_of_sum_range_le (fun k ↦ sq_nonneg _) hN
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ ?_
    refine measurableSet_le (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_) measurable_const
    exact (hc k).pow_const 2
  let g : ℕ → α → L2Unit :=
    fun K y ↦ if y ∈ S then ∑ k ∈ Finset.range K, c k y • ψ k else 0
  have hg_meas : ∀ K : ℕ, StronglyMeasurable (g K) := fun K ↦ by
    refine StronglyMeasurable.ite hS_meas ?_ stronglyMeasurable_const
    induction K with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact stronglyMeasurable_const
    | succ K ih =>
        have hstep : (fun y ↦ ∑ k ∈ Finset.range (K + 1), c k y • ψ k) =
            fun y ↦ (∑ k ∈ Finset.range K, c k y • ψ k) + c K y • ψ K := by
          funext y
          exact Finset.sum_range_succ _ K
        rw [hstep]
        exact ih.add ((hc K).stronglyMeasurable.smul stronglyMeasurable_const)
  refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr fun y ↦ ?_)
  by_cases hy : y ∈ S
  · have hg_eq : (fun K ↦ g K y) = fun K ↦ ∑ k ∈ Finset.range K, c k y • ψ k := by
      funext K
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    rw [hg_eq]
    exact (hasSum_hilbertSeries ψ hy).tendsto_sum_nat
  · have hg_eq : (fun K ↦ g K y) = fun _ ↦ 0 := by
      funext K
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
    rw [hg_eq, hilbertSeries_of_not_summable ψ hy]
    exact tendsto_const_nhds

private lemma norm_finset_sum_smul_sq (ψ : HilbertBasis ℕ ℝ L2Unit) (s : Finset ℕ)
    (c : ℕ → ℝ) :
    ‖∑ k ∈ s, c k • ψ k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 := by
  classical
  have hsum : ∑ k ∈ s, c k • ψ k = hilbertSeries ψ (fun k ↦ if k ∈ s then c k else 0) :=
    (hilbertSeries_finset_sum ψ s c).symm
  have hsumm : Summable (fun k : ℕ ↦ (if k ∈ s then c k else 0) ^ 2) := by
    refine summable_of_ne_finset_zero (s := s) fun k hk ↦ ?_
    simp [hk]
  rw [hsum, norm_sq_hilbertSeries ψ hsumm, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  · intro k hk
    simp [hk]

private lemma inner_finset_sum_smul_basis (ψ : HilbertBasis ℕ ℝ L2Unit) (s : Finset ℕ)
    (c : ℕ → ℝ) (k : ℕ) :
    ⟪∑ i ∈ s, c i • ψ i, ψ k⟫_ℝ = if k ∈ s then c k else 0 := by
  classical
  rw [sum_inner]
  have hterm : ∀ i ∈ s, ⟪c i • ψ i, ψ k⟫_ℝ = if i = k then c i else 0 := by
    intro i _
    rw [real_inner_smul_left, orthonormal_iff_ite.mp ψ.orthonormal i k, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma measurable_natFind {α : Type*} [MeasurableSpace α] {P : ℕ → α → Prop}
    [∀ k y, Decidable (P k y)] (hP : ∀ k, MeasurableSet {y | P k y})
    (hex : ∀ y, ∃ k, P k y) :
    Measurable (fun y ↦ Nat.find (hex y)) := by
  refine measurable_to_countable' fun r ↦ ?_
  have hset : (fun y ↦ Nat.find (hex y)) ⁻¹' {r} =
      {y | P r y} ∩ ⋂ j : Fin r, {y | P j.1 y}ᶜ := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, Nat.find_eq_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · exact fun h j ↦ h j.1 j.2
    · exact fun h m hm ↦ h ⟨m, hm⟩
  rw [hset]
  exact (hP r).inter (MeasurableSet.iInter fun j ↦ (hP j.1).compl)

private lemma stronglyMeasurable_uncurry_nat {α : Type*} [MeasurableSpace α]
    {F : ℕ → α → L2Unit} (hF : ∀ k, StronglyMeasurable (F k))
    {κ : α → ℕ} (hκ : Measurable κ) :
    StronglyMeasurable (fun y ↦ F (κ y) y) := by
  let G : ℕ → α → L2Unit :=
    fun N y ↦ ∑ k ∈ Finset.range N, if κ y = k then F k y else 0
  have hG : ∀ N, StronglyMeasurable (G N) := fun N ↦ by
    induction N with
    | zero =>
        simp only [G, Finset.range_zero, Finset.sum_empty]
        exact stronglyMeasurable_const
    | succ N ih =>
        have hstep : G (N + 1) = fun y ↦ G N y + if κ y = N then F N y else 0 := by
          funext y
          exact Finset.sum_range_succ _ N
        rw [hstep]
        exact ih.add (StronglyMeasurable.ite (hκ (measurableSet_singleton N))
          (hF N) stronglyMeasurable_const)
  refine stronglyMeasurable_of_tendsto atTop hG (tendsto_pi_nhds.mpr fun y ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := κ y + 1) fun N hN ↦ ?_
  dsimp only [G]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hN) h

/-! ### 3. Population and subject-specific estimators -/

/-- Coordinate `k` of the hierarchical posterior mean estimator for the population function $g$. -/
def postMeanGCoord (zeta tlam : ℕ → ℝ≥0) (m n k : ℕ) (Y : Fin m → ℕ → ℝ) : ℝ :=
  ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
    ((n : ℝ) * (tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) * allSubjMean Y k

/-- Definitional unfolding of `postMeanGCoord`. -/
theorem postMeanGCoord_def (zeta tlam : ℕ → ℝ≥0) (m n k : ℕ) (Y : Fin m → ℕ → ℝ) :
    postMeanGCoord zeta tlam m n k Y =
      ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
        ((n : ℝ) * (tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) * allSubjMean Y k := by
  rfl

/-- Hierarchical posterior mean estimator for the population function $g$ in `L²((0, 1])`. -/
def postMeanG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (zeta tlam : ℕ → ℝ≥0) (n : ℕ)
    (Y : Fin m → ℕ → ℝ) : L2Unit :=
  hilbertSeries ψ (fun k ↦ postMeanGCoord zeta tlam m n k Y)

/-- Definitional unfolding of `postMeanG`. -/
theorem postMeanG_def {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (zeta tlam : ℕ → ℝ≥0) (n : ℕ)
    (Y : Fin m → ℕ → ℝ) :
    postMeanG ψ zeta tlam n Y = hilbertSeries ψ (fun k ↦ postMeanGCoord zeta tlam m n k Y) := by
  rfl

/-- Strong measurability of `postMeanG` in the observation matrix `Y`. -/
theorem stronglyMeasurable_postMeanG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (zeta tlam : ℕ → ℝ≥0)
    (n : ℕ) :
    StronglyMeasurable (postMeanG (m := m) ψ zeta tlam n) :=
  stronglyMeasurable_hilbertSeries_comp ψ fun k ↦ measurable_const.mul (measurable_allSubjMean k)

/-- Equivalence of `postMeanGCoord` with the inverse-precision shrinkage formula when `1 ≤ m`,
`1 ≤ n`, and `0 < zeta k`. -/
theorem postMeanGCoord_eq_inv_form {zeta tlam : ℕ → ℝ≥0} {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hz : 0 < zeta k) (Y : Fin m → ℕ → ℝ) :
    postMeanGCoord zeta tlam m n k Y =
      (((zeta k : ℝ)⁻¹ * (m : ℝ)⁻¹ * ((tlam k : ℝ) + (n : ℝ)⁻¹) + 1)⁻¹) * allSubjMean Y k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz_pos : (0 : ℝ) < zeta k := NNReal.coe_pos.mpr hz
  have hden1 :
      (n : ℝ) * (tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by positivity
  have hden2 : (zeta k : ℝ)⁻¹ * (m : ℝ)⁻¹ * ((tlam k : ℝ) + (n : ℝ)⁻¹) + 1 ≠ 0 := by positivity
  rw [postMeanGCoord_def]
  congr 1
  field_simp [hm_pos.ne', hn_pos.ne', hz_pos.ne', hden1, hden2]

/-- Projection thresholding estimator $\tilde g^K = \sum_{k < K} \hat g_k \psi_k$ for the
population function $g$. -/
def threshEstG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (K : ℕ) (Y : Fin m → ℕ → ℝ) : L2Unit :=
  ∑ k ∈ Finset.range K, allSubjMean Y k • ψ k

/-- Definitional unfolding of `threshEstG`. -/
theorem threshEstG_def {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (K : ℕ) (Y : Fin m → ℕ → ℝ) :
    threshEstG ψ K Y = ∑ k ∈ Finset.range K, allSubjMean Y k • ψ k := by
  rfl

/-- Strong measurability of `threshEstG` in the observation matrix `Y`. -/
theorem stronglyMeasurable_threshEstG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (K : ℕ) :
    StronglyMeasurable (threshEstG (m := m) ψ K) := by
  induction K with
  | zero =>
      have hz : threshEstG (m := m) ψ 0 = fun _ ↦ 0 := by funext Y; simp [threshEstG]
      rw [hz]
      exact stronglyMeasurable_const
  | succ K ih =>
      have hstep : threshEstG (m := m) ψ (K + 1) =
          fun Y ↦ threshEstG ψ K Y + allSubjMean Y K • ψ K := by
        funext Y
        exact Finset.sum_range_succ _ K
      rw [hstep]
      exact ih.add ((measurable_allSubjMean K).stronglyMeasurable.smul stronglyMeasurable_const)

/-- Basis coordinate projection of `threshEstG`. -/
@[simp]
theorem inner_threshEstG_basis {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (K : ℕ)
    (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    ⟪threshEstG ψ K Y, ψ k⟫_ℝ = if k < K then allSubjMean Y k else 0 := by
  rw [threshEstG_def, inner_finset_sum_smul_basis]
  simp

/-- Exact Parseval squared norm difference between two population threshold estimators. -/
theorem norm_threshEstG_sub_sq {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) {K L : ℕ} (hKL : K ≤ L)
    (Y : Fin m → ℕ → ℝ) :
    ‖threshEstG ψ L Y - threshEstG ψ K Y‖ ^ 2 = ∑ k ∈ Finset.Ico K L, (allSubjMean Y k) ^ 2 := by
  have hsub : threshEstG ψ L Y - threshEstG ψ K Y =
      ∑ k ∈ Finset.Ico K L, allSubjMean Y k • ψ k := by
    rw [threshEstG_def, threshEstG_def, ← Finset.sum_range_add_sum_Ico _ hKL, add_sub_cancel_left]
  rw [hsub, norm_finset_sum_smul_sq]

/-- Lower integer square root bound `(Nat.sqrt N : ℝ) ≤ √N`. -/
theorem nat_sqrt_le_real_sqrt (N : ℕ) : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast Nat.sqrt_le' N

/-- Upper integer square root bound `√N < (Nat.sqrt N : ℝ) + 1`. -/
theorem real_sqrt_lt_nat_sqrt_succ (N : ℕ) : √(N : ℝ) < (Nat.sqrt N : ℝ) + 1 := by
  rw [Real.sqrt_lt' (by positivity)]
  have hlt : N < (Nat.sqrt N + 1) ^ 2 := by
    have h := Nat.sqrt_le_add N
    nlinarith
  exact_mod_cast hlt

/-- Lepskii data-driven threshold $\hat k \in [1, \lfloor \sqrt{nm} \rfloor]$ for estimating the
population function $g$. -/
def adaptThreshG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ : ℝ)
    (Y : Fin m → ℕ → ℝ) : ℕ := by
  classical
  exact if h : 1 ≤ Nat.sqrt (n * m) then
    Nat.find (⟨Nat.sqrt (n * m), h, le_rfl, fun _ hlt hle ↦
      absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩ :
      ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
        ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
          ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))
  else 0

/-- Lepskii adaptive estimator $\tilde g^{\hat k}$ for the population function $g$. -/
def adaptEstG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ : ℝ)
    (Y : Fin m → ℕ → ℝ) : L2Unit :=
  threshEstG ψ (adaptThreshG ψ n τ Y) Y

/-- Definitional unfolding of `adaptEstG`. -/
theorem adaptEstG_def {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ : ℝ)
    (Y : Fin m → ℕ → ℝ) :
    adaptEstG ψ n τ Y = threshEstG ψ (adaptThreshG ψ n τ Y) Y := by
  rfl

/-- Minimality and comparison properties of `adaptThreshG` when `1 ≤ m` and `1 ≤ n`. -/
theorem adaptThreshG_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ψ : HilbertBasis ℕ ℝ L2Unit) (τ : ℝ) (Y : Fin m → ℕ → ℝ) :
    1 ≤ adaptThreshG ψ n τ Y ∧
    adaptThreshG ψ n τ Y ≤ Nat.sqrt (n * m) ∧
    (∀ ℓ, adaptThreshG ψ n τ Y < ℓ → ℓ ≤ Nat.sqrt (n * m) →
      ‖threshEstG ψ ℓ Y - threshEstG ψ (adaptThreshG ψ n τ Y) Y‖ ^ 2 ≤
        τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) ∧
    (∀ k, 1 ≤ k → k ≤ Nat.sqrt (n * m) →
      (∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
        ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤
          τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) →
      adaptThreshG ψ n τ Y ≤ k) := by
  classical
  have h1 : 1 ≤ Nat.sqrt (n * m) := by
    simpa using Nat.sqrt_le_sqrt (Nat.mul_le_mul hn hm)
  let hex : ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
      ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
        ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) :=
    ⟨Nat.sqrt (n * m), h1, le_rfl, fun _ hlt hle ↦ absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩
  have heq : adaptThreshG ψ n τ Y = Nat.find hex := by
    simp [adaptThreshG, h1]
  rw [heq]
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  exact ⟨hk1, hk2, hk3, fun k h1k hkM hprop ↦ Nat.find_min' hex ⟨h1k, hkM, hprop⟩⟩

/-- Measurability of `adaptThreshG` in the observation matrix `Y`. -/
theorem measurable_adaptThreshG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ : ℝ) :
    Measurable (adaptThreshG (m := m) ψ n τ) := by
  classical
  by_cases h1 : 1 ≤ Nat.sqrt (n * m)
  · have heq : adaptThreshG (m := m) ψ n τ = fun Y ↦
        Nat.find (⟨Nat.sqrt (n * m), h1, le_rfl, fun _ hlt hle ↦
          absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩ :
          ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
            ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
              ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) := by
      funext Y
      simp [adaptThreshG, h1]
    rw [heq]
    refine measurable_natFind (fun k ↦ ?_) _
    by_cases hk : 1 ≤ k ∧ k ≤ Nat.sqrt (n * m)
    · have hstrip : {Y : Fin m → ℕ → ℝ | 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
          ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
            ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} =
          ⋂ ℓ : ℕ, {Y | k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
            ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} := by
        ext Y
        simp [hk.1, hk.2]
      rw [hstrip]
      refine MeasurableSet.iInter fun ℓ ↦ ?_
      by_cases hℓ : k < ℓ ∧ ℓ ≤ Nat.sqrt (n * m)
      · have hcond : {Y : Fin m → ℕ → ℝ |
            k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
              ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} =
            {Y | ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤
              τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} := by
          ext Y
          simp [hℓ.1, hℓ.2]
        rw [hcond]
        have hnorm : Measurable (fun Y : Fin m → ℕ → ℝ ↦
            ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2) :=
          (((stronglyMeasurable_threshEstG ψ ℓ).sub
            (stronglyMeasurable_threshEstG ψ k)).norm.pow 2).measurable
        exact measurableSet_le hnorm measurable_const
      · have huniv : {Y : Fin m → ℕ → ℝ |
            k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
              ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} =
            Set.univ := by
          ext Y
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hkℓ hℓM
          exact absurd ⟨hkℓ, hℓM⟩ hℓ
        rw [huniv]
        exact MeasurableSet.univ
    · have hemp : {Y : Fin m → ℕ → ℝ | 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
          ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
            ‖threshEstG ψ ℓ Y - threshEstG ψ k Y‖ ^ 2 ≤ τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} =
          ∅ := by
        ext Y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1k, hkM, _⟩
        exact hk ⟨h1k, hkM⟩
      rw [hemp]
      exact MeasurableSet.empty
  · have heq : adaptThreshG (m := m) ψ n τ = fun _ ↦ 0 := by
      funext Y
      simp [adaptThreshG, h1]
    rw [heq]
    exact measurable_const

/-- Strong measurability of `adaptEstG` in the observation matrix `Y`. -/
theorem stronglyMeasurable_adaptEstG {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ : ℝ) :
    StronglyMeasurable (adaptEstG (m := m) ψ n τ) :=
  stronglyMeasurable_uncurry_nat (stronglyMeasurable_threshEstG ψ)
    (measurable_adaptThreshG ψ n τ)

/-- Coordinate `k` of the hierarchical posterior mean estimator for the subject-specific function
$f^{(1)}$ under eigenvalues `zeta` and `tzeta`. -/
def postMeanFCoord (zeta tzeta : ℕ → ℝ≥0) (m n k : ℕ) (Y : Fin m → ℕ → ℝ) : ℝ :=
  ((n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)) * subjOneObs Y k +
    (1 / ((n : ℝ) * (tzeta k : ℝ) + 1)) * postMeanGCoord zeta tzeta m n k Y

/-- Definitional unfolding of `postMeanFCoord`. -/
theorem postMeanFCoord_def (zeta tzeta : ℕ → ℝ≥0) (m n k : ℕ) (Y : Fin m → ℕ → ℝ) :
    postMeanFCoord zeta tzeta m n k Y =
      ((n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)) * subjOneObs Y k +
        (1 / ((n : ℝ) * (tzeta k : ℝ) + 1)) * postMeanGCoord zeta tzeta m n k Y := by
  rfl

/-- Hierarchical posterior mean estimator for the subject-specific function $f^{(1)}$ in
`L²((0, 1])`. -/
def postMeanF {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (zeta tzeta : ℕ → ℝ≥0) (n : ℕ)
    (Y : Fin m → ℕ → ℝ) : L2Unit :=
  hilbertSeries ψ (fun k ↦ postMeanFCoord zeta tzeta m n k Y)

/-- Definitional unfolding of `postMeanF`. -/
theorem postMeanF_def {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (zeta tzeta : ℕ → ℝ≥0) (n : ℕ)
    (Y : Fin m → ℕ → ℝ) :
    postMeanF ψ zeta tzeta n Y = hilbertSeries ψ (fun k ↦ postMeanFCoord zeta tzeta m n k Y) := by
  rfl

/-- Strong measurability of `postMeanF` in the observation matrix `Y`. -/
theorem stronglyMeasurable_postMeanF {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit)
    (zeta tzeta : ℕ → ℝ≥0) (n : ℕ) :
    StronglyMeasurable (postMeanF (m := m) ψ zeta tzeta n) :=
  stronglyMeasurable_hilbertSeries_comp ψ fun k ↦
    (measurable_const.mul (measurable_subjOneObs k)).add
      (measurable_const.mul (measurable_const.mul (measurable_allSubjMean k)))

/-- Algebraic equivalence between the hierarchical shrinkage form of `postMeanFCoord` and the
marginalized Gaussian posterior mean formula combining `subjOneObs` and `otherSubjMean`. -/
theorem postMeanFCoord_eq_section_S1 {zeta tzeta : ℕ → ℝ≥0} {m n k : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hz : 0 < zeta k) (htz : 0 < tzeta k) (Y : Fin m → ℕ → ℝ) :
    let m' : ℝ := ((m - 1 : ℕ) : ℝ)
    let c_k : ℝ := (zeta k : ℝ)⁻¹ + (tzeta k : ℝ)⁻¹ + m' * ((tzeta k : ℝ) + (n : ℝ)⁻¹)⁻¹
    let a_k : ℝ := (tzeta k : ℝ)⁻¹ * m' * ((tzeta k : ℝ) + (n : ℝ)⁻¹)⁻¹ * c_k⁻¹
    let b_k : ℝ := ((zeta k : ℝ)⁻¹ + m' * ((tzeta k : ℝ) + (n : ℝ)⁻¹)⁻¹) * c_k⁻¹
    postMeanFCoord zeta tzeta m n k Y =
      (subjOneObs Y k * (n : ℝ) + otherSubjMean Y k * a_k) /
        ((n : ℝ) + (tzeta k : ℝ)⁻¹ * b_k) := by
  dsimp only
  have hm0 : 0 < m := by omega
  have hm1 : 0 < m - 1 := by omega
  have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have h1 : 1 ≤ m := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hm'_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz_pos : (0 : ℝ) < zeta k := NNReal.coe_pos.mpr hz
  have htz_pos : (0 : ℝ) < tzeta k := NNReal.coe_pos.mpr htz
  have hall : (m : ℝ) * allSubjMean Y k =
      subjOneObs Y k + ((m - 1 : ℕ) : ℝ) * otherSubjMean Y k := by
    rw [allSubjMean_def, mul_inv_cancel_left₀ hm_pos.ne', sum_fin_split_zero hm0,
      subjOneObs_apply_of_pos hm0, otherSubjMean_def, mul_inv_cancel_left₀ hm'_pos.ne']
  set m' : ℝ := ((m - 1 : ℕ) : ℝ)
  set z : ℝ := (zeta k : ℝ)
  set tz : ℝ := (tzeta k : ℝ)
  have hu_pos : 0 < tz + (n : ℝ)⁻¹ := by positivity
  set c_k : ℝ := z⁻¹ + tz⁻¹ + m' * (tz + (n : ℝ)⁻¹)⁻¹
  have hc_pos : 0 < c_k := by positivity
  set a_k : ℝ := tz⁻¹ * m' * (tz + (n : ℝ)⁻¹)⁻¹ * c_k⁻¹
  set b_k : ℝ := (z⁻¹ + m' * (tz + (n : ℝ)⁻¹)⁻¹) * c_k⁻¹
  have hb_nonneg : 0 ≤ b_k := by positivity
  have hden_rhs : (n : ℝ) + tz⁻¹ * b_k ≠ 0 := by positivity
  have hden1 : (n : ℝ) * tz + 1 ≠ 0 := by positivity
  have hden2 : (n : ℝ) * tz + 1 + (n : ℝ) * (m : ℝ) * z ≠ 0 := by positivity
  rw [postMeanFCoord_def, postMeanGCoord_def]
  have hall' : (n : ℝ) * (m : ℝ) * z / ((n : ℝ) * tz + 1 + (n : ℝ) * (m : ℝ) * z) *
      allSubjMean Y k =
      (n : ℝ) * z * ((m : ℝ) * allSubjMean Y k) /
        ((n : ℝ) * tz + 1 + (n : ℝ) * (m : ℝ) * z) := by
    ring
  rw [hall', hall, hm_cast]
  dsimp only [a_k, b_k, c_k]
  field_simp [hz_pos.ne', htz_pos.ne', hn_pos.ne', hu_pos.ne', hc_pos.ne', hden1, hden2,
    hden_rhs]
  ring

/-- Double-thresholding estimator
$\hat f^{(1)}_{k_1, k_2} = \sum_{k < k_1} Y^{(1)}_k \psi_k +
\sum_{k_1 \le k < k_2} \hat g_k \psi_k$
for the subject-specific function $f^{(1)}$. -/
def doubleThreshEstF {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (k₁ k₂ : ℕ)
    (Y : Fin m → ℕ → ℝ) : L2Unit :=
  (∑ k ∈ Finset.range k₁, subjOneObs Y k • ψ k) +
    (∑ k ∈ Finset.Ico k₁ k₂, otherSubjMean Y k • ψ k)

/-- Definitional unfolding of `doubleThreshEstF`. -/
theorem doubleThreshEstF_def {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (k₁ k₂ : ℕ)
    (Y : Fin m → ℕ → ℝ) :
    doubleThreshEstF ψ k₁ k₂ Y =
      (∑ k ∈ Finset.range k₁, subjOneObs Y k • ψ k) +
        (∑ k ∈ Finset.Ico k₁ k₂, otherSubjMean Y k • ψ k) := by
  rfl

private lemma stronglyMeasurable_finset_sum_smul {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit)
    (s : Finset ℕ) {c : ℕ → (Fin m → ℕ → ℝ) → ℝ} (hc : ∀ k, Measurable (c k)) :
    StronglyMeasurable (fun Y : Fin m → ℕ → ℝ ↦ ∑ k ∈ s, c k Y • ψ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact stronglyMeasurable_const
  | insert i s' hi ih =>
      have hstep : (fun Y : Fin m → ℕ → ℝ ↦ ∑ k ∈ insert i s', c k Y • ψ k) =
          fun Y ↦ c i Y • ψ i + ∑ k ∈ s', c k Y • ψ k := by
        funext Y
        exact Finset.sum_insert hi
      rw [hstep]
      exact ((hc i).stronglyMeasurable.smul stronglyMeasurable_const).add ih

/-- Strong measurability of `doubleThreshEstF` in the observation matrix `Y`. -/
theorem stronglyMeasurable_doubleThreshEstF {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (k₁ k₂ : ℕ) :
    StronglyMeasurable (doubleThreshEstF (m := m) ψ k₁ k₂) :=
  (stronglyMeasurable_finset_sum_smul ψ (Finset.range k₁) measurable_subjOneObs).add
    (stronglyMeasurable_finset_sum_smul ψ (Finset.Ico k₁ k₂) measurable_otherSubjMean)

/-- Basis coordinate projection of `doubleThreshEstF`. -/
theorem inner_doubleThreshEstF_basis {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (k₁ k₂ : ℕ)
    (Y : Fin m → ℕ → ℝ) (k : ℕ) :
    ⟪doubleThreshEstF ψ k₁ k₂ Y, ψ k⟫_ℝ =
      if k < k₁ then subjOneObs Y k else if k < k₂ then otherSubjMean Y k else 0 := by
  rw [doubleThreshEstF_def, inner_add_left, inner_finset_sum_smul_basis,
    inner_finset_sum_smul_basis]
  simp only [Finset.mem_range, Finset.mem_Ico]
  by_cases h1 : k < k₁
  · have hnot : ¬ (k₁ ≤ k ∧ k < k₂) := fun h ↦ absurd (lt_of_lt_of_le h1 h.1) (lt_irrefl _)
    simp [h1, hnot]
  · by_cases h2 : k < k₂
    · have hboth : k₁ ≤ k ∧ k < k₂ := ⟨Nat.le_of_not_lt h1, h2⟩
      simp [h1, h2, hboth]
    · simp [h1, h2]

/-- Parseval squared norm difference between `doubleThreshEstF ψ 1 k Y` and
`doubleThreshEstF ψ 1 ℓ Y` when `1 ≤ k ≤ ℓ`. -/
theorem norm_doubleThreshEstF_one_sub_sq {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) {k ℓ : ℕ}
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (Y : Fin m → ℕ → ℝ) :
    ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 =
      ∑ i ∈ Finset.Ico k ℓ, (otherSubjMean Y i) ^ 2 := by
  have hsub : doubleThreshEstF ψ 1 ℓ Y - doubleThreshEstF ψ 1 k Y =
      ∑ i ∈ Finset.Ico k ℓ, otherSubjMean Y i • ψ i := by
    rw [doubleThreshEstF_def, doubleThreshEstF_def,
      ← Finset.sum_Ico_consecutive (fun i ↦ otherSubjMean Y i • ψ i) hk hkℓ]
    abel
  rw [norm_sub_rev, hsub, norm_finset_sum_smul_sq]

/-- Parseval squared norm difference between `doubleThreshEstF ψ k L Y` and
`doubleThreshEstF ψ ℓ L Y` when `k ≤ ℓ ≤ L`. -/
theorem norm_doubleThreshEstF_left_sub_sq {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) {k ℓ L : ℕ}
    (hkℓ : k ≤ ℓ) (hℓL : ℓ ≤ L) (Y : Fin m → ℕ → ℝ) :
    ‖doubleThreshEstF ψ k L Y - doubleThreshEstF ψ ℓ L Y‖ ^ 2 =
      ∑ i ∈ Finset.Ico k ℓ, (subjOneObs Y i - otherSubjMean Y i) ^ 2 := by
  have hsub : doubleThreshEstF ψ ℓ L Y - doubleThreshEstF ψ k L Y =
      ∑ i ∈ Finset.Ico k ℓ, (subjOneObs Y i - otherSubjMean Y i) • ψ i := by
    rw [doubleThreshEstF_def, doubleThreshEstF_def,
      ← Finset.sum_range_add_sum_Ico (fun i ↦ subjOneObs Y i • ψ i) hkℓ,
      ← Finset.sum_Ico_consecutive (fun i ↦ otherSubjMean Y i • ψ i) hkℓ hℓL]
    have hdiff : (∑ i ∈ Finset.Ico k ℓ, subjOneObs Y i • ψ i) -
        (∑ i ∈ Finset.Ico k ℓ, otherSubjMean Y i • ψ i) =
        ∑ i ∈ Finset.Ico k ℓ, (subjOneObs Y i - otherSubjMean Y i) • ψ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul]
    rw [← hdiff]
    abel
  rw [norm_sub_rev, hsub, norm_finset_sum_smul_sq]

/-- Lepskii data-driven upper threshold $\hat k_2 \in [1, \lfloor \sqrt{nm} \rfloor]$ for
subject-specific function estimation. -/
def adaptThreshF2 {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ₂ : ℝ)
    (Y : Fin m → ℕ → ℝ) : ℕ := by
  classical
  exact if h : 1 ≤ Nat.sqrt (n * m) then
    Nat.find (⟨Nat.sqrt (n * m), h, le_rfl, fun _ hlt hle ↦
      absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩ :
      ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
        ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
          ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
            τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))
  else 0

/-- Lepskii data-driven lower threshold $\hat k_1^{(1)} \in [1, \lfloor \sqrt{n} \rfloor]$ for
subject-specific function estimation. -/
def adaptThreshF1 {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ₁ : ℝ)
    (Y : Fin m → ℕ → ℝ) : ℕ := by
  classical
  exact if h : 1 ≤ Nat.sqrt n then
    Nat.find (⟨Nat.sqrt n, h, le_rfl, fun _ hlt hle ↦
      absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩ :
      ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt n ∧
        ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt n →
          ‖doubleThreshEstF ψ k (Nat.sqrt n) Y - doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
            τ₁ * (ℓ : ℝ) / (n : ℝ))
  else 0

/-- Adaptive two-threshold estimator $\hat f^{(1)}(\hat k_1^{(1)}, \hat k_1^{(1)} \vee \hat k_2)$
for the subject-specific function $f^{(1)}$. -/
def adaptEstF {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ₁ τ₂ : ℝ)
    (Y : Fin m → ℕ → ℝ) : L2Unit :=
  doubleThreshEstF ψ (adaptThreshF1 ψ n τ₁ Y)
    (max (adaptThreshF1 ψ n τ₁ Y) (adaptThreshF2 ψ n τ₂ Y)) Y

/-- Definitional unfolding of `adaptEstF`. -/
theorem adaptEstF_def {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ₁ τ₂ : ℝ)
    (Y : Fin m → ℕ → ℝ) :
    adaptEstF ψ n τ₁ τ₂ Y =
      doubleThreshEstF ψ (adaptThreshF1 ψ n τ₁ Y)
        (max (adaptThreshF1 ψ n τ₁ Y) (adaptThreshF2 ψ n τ₂ Y)) Y := by
  rfl

/-- Minimality and comparison properties of `adaptThreshF2` when `1 ≤ m` and `1 ≤ n`. -/
theorem adaptThreshF2_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ψ : HilbertBasis ℕ ℝ L2Unit) (τ₂ : ℝ) (Y : Fin m → ℕ → ℝ) :
    1 ≤ adaptThreshF2 ψ n τ₂ Y ∧
    adaptThreshF2 ψ n τ₂ Y ≤ Nat.sqrt (n * m) ∧
    (∀ ℓ, adaptThreshF2 ψ n τ₂ Y < ℓ → ℓ ≤ Nat.sqrt (n * m) →
      ‖doubleThreshEstF ψ 1 (adaptThreshF2 ψ n τ₂ Y) Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
        τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) ∧
    (∀ k, 1 ≤ k → k ≤ Nat.sqrt (n * m) →
      (∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
        ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
          τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) →
      adaptThreshF2 ψ n τ₂ Y ≤ k) := by
  classical
  have h1 : 1 ≤ Nat.sqrt (n * m) := by
    simpa using Nat.sqrt_le_sqrt (Nat.mul_le_mul hn hm)
  let hex : ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
      ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
        ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
          τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) :=
    ⟨Nat.sqrt (n * m), h1, le_rfl, fun _ hlt hle ↦ absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩
  have heq : adaptThreshF2 ψ n τ₂ Y = Nat.find hex := by
    simp [adaptThreshF2, h1]
  rw [heq]
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  exact ⟨hk1, hk2, hk3, fun k h1k hkM hprop ↦ Nat.find_min' hex ⟨h1k, hkM, hprop⟩⟩

/-- Minimality and comparison properties of `adaptThreshF1` when `1 ≤ n`. -/
theorem adaptThreshF1_spec {m n : ℕ} (hn : 1 ≤ n)
    (ψ : HilbertBasis ℕ ℝ L2Unit) (τ₁ : ℝ) (Y : Fin m → ℕ → ℝ) :
    1 ≤ adaptThreshF1 ψ n τ₁ Y ∧
    adaptThreshF1 ψ n τ₁ Y ≤ Nat.sqrt n ∧
    (∀ ℓ, adaptThreshF1 ψ n τ₁ Y < ℓ → ℓ ≤ Nat.sqrt n →
      ‖doubleThreshEstF ψ (adaptThreshF1 ψ n τ₁ Y) (Nat.sqrt n) Y -
          doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
        τ₁ * (ℓ : ℝ) / (n : ℝ)) ∧
    (∀ k, 1 ≤ k → k ≤ Nat.sqrt n →
      (∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt n →
        ‖doubleThreshEstF ψ k (Nat.sqrt n) Y - doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
          τ₁ * (ℓ : ℝ) / (n : ℝ)) →
      adaptThreshF1 ψ n τ₁ Y ≤ k) := by
  classical
  have h1 : 1 ≤ Nat.sqrt n := by
    simpa using Nat.sqrt_le_sqrt hn
  let hex : ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt n ∧
      ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt n →
        ‖doubleThreshEstF ψ k (Nat.sqrt n) Y - doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
          τ₁ * (ℓ : ℝ) / (n : ℝ) :=
    ⟨Nat.sqrt n, h1, le_rfl, fun _ hlt hle ↦ absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩
  have heq : adaptThreshF1 ψ n τ₁ Y = Nat.find hex := by
    simp [adaptThreshF1, h1]
  rw [heq]
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
  exact ⟨hk1, hk2, hk3, fun k h1k hkM hprop ↦ Nat.find_min' hex ⟨h1k, hkM, hprop⟩⟩

/-- Measurability of `adaptThreshF2` in the observation matrix `Y`. -/
theorem measurable_adaptThreshF2 {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ₂ : ℝ) :
    Measurable (adaptThreshF2 (m := m) ψ n τ₂) := by
  classical
  by_cases h1 : 1 ≤ Nat.sqrt (n * m)
  · have heq : adaptThreshF2 (m := m) ψ n τ₂ = fun Y ↦
        Nat.find (⟨Nat.sqrt (n * m), h1, le_rfl, fun _ hlt hle ↦
          absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩ :
          ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
            ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
              ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
                τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) := by
      funext Y
      simp [adaptThreshF2, h1]
    rw [heq]
    refine measurable_natFind (fun k ↦ ?_) _
    by_cases hk : 1 ≤ k ∧ k ≤ Nat.sqrt (n * m)
    · have hstrip : {Y : Fin m → ℕ → ℝ | 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
          ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
            ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
              τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} =
          ⋂ ℓ : ℕ, {Y | k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
            ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
              τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} := by
        ext Y
        simp [hk.1, hk.2]
      rw [hstrip]
      refine MeasurableSet.iInter fun ℓ ↦ ?_
      by_cases hℓ : k < ℓ ∧ ℓ ≤ Nat.sqrt (n * m)
      · have hcond : {Y : Fin m → ℕ → ℝ |
            k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
              ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
                τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} =
            {Y | ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
              τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} := by
          ext Y
          simp [hℓ.1, hℓ.2]
        rw [hcond]
        have hnorm : Measurable (fun Y : Fin m → ℕ → ℝ ↦
            ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2) :=
          (((stronglyMeasurable_doubleThreshEstF ψ 1 k).sub
            (stronglyMeasurable_doubleThreshEstF ψ 1 ℓ)).norm.pow 2).measurable
        exact measurableSet_le hnorm measurable_const
      · have huniv : {Y : Fin m → ℕ → ℝ |
            k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
              ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
                τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} = Set.univ := by
          ext Y
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hkℓ hℓM
          exact absurd ⟨hkℓ, hℓM⟩ hℓ
        rw [huniv]
        exact MeasurableSet.univ
    · have hemp : {Y : Fin m → ℕ → ℝ | 1 ≤ k ∧ k ≤ Nat.sqrt (n * m) ∧
          ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt (n * m) →
            ‖doubleThreshEstF ψ 1 k Y - doubleThreshEstF ψ 1 ℓ Y‖ ^ 2 ≤
              τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ))} = ∅ := by
        ext Y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1k, hkM, _⟩
        exact hk ⟨h1k, hkM⟩
      rw [hemp]
      exact MeasurableSet.empty
  · have heq : adaptThreshF2 (m := m) ψ n τ₂ = fun _ ↦ 0 := by
      funext Y
      simp [adaptThreshF2, h1]
    rw [heq]
    exact measurable_const

/-- Measurability of `adaptThreshF1` in the observation matrix `Y`. -/
theorem measurable_adaptThreshF1 {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ) (τ₁ : ℝ) :
    Measurable (adaptThreshF1 (m := m) ψ n τ₁) := by
  classical
  by_cases h1 : 1 ≤ Nat.sqrt n
  · have heq : adaptThreshF1 (m := m) ψ n τ₁ = fun Y ↦
        Nat.find (⟨Nat.sqrt n, h1, le_rfl, fun _ hlt hle ↦
          absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩ :
          ∃ k, 1 ≤ k ∧ k ≤ Nat.sqrt n ∧
            ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt n →
              ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                  doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
                τ₁ * (ℓ : ℝ) / (n : ℝ)) := by
      funext Y
      simp [adaptThreshF1, h1]
    rw [heq]
    refine measurable_natFind (fun k ↦ ?_) _
    by_cases hk : 1 ≤ k ∧ k ≤ Nat.sqrt n
    · have hstrip : {Y : Fin m → ℕ → ℝ | 1 ≤ k ∧ k ≤ Nat.sqrt n ∧
          ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt n →
            ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
              τ₁ * (ℓ : ℝ) / (n : ℝ)} =
          ⋂ ℓ : ℕ, {Y | k < ℓ → ℓ ≤ Nat.sqrt n →
            ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
              τ₁ * (ℓ : ℝ) / (n : ℝ)} := by
        ext Y
        simp [hk.1, hk.2]
      rw [hstrip]
      refine MeasurableSet.iInter fun ℓ ↦ ?_
      by_cases hℓ : k < ℓ ∧ ℓ ≤ Nat.sqrt n
      · have hcond : {Y : Fin m → ℕ → ℝ |
            k < ℓ → ℓ ≤ Nat.sqrt n →
              ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                  doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
                τ₁ * (ℓ : ℝ) / (n : ℝ)} =
            {Y | ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
              τ₁ * (ℓ : ℝ) / (n : ℝ)} := by
          ext Y
          simp [hℓ.1, hℓ.2]
        rw [hcond]
        have hnorm : Measurable (fun Y : Fin m → ℕ → ℝ ↦
            ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
              doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2) :=
          (((stronglyMeasurable_doubleThreshEstF ψ k (Nat.sqrt n)).sub
            (stronglyMeasurable_doubleThreshEstF ψ ℓ (Nat.sqrt n))).norm.pow 2).measurable
        exact measurableSet_le hnorm measurable_const
      · have huniv : {Y : Fin m → ℕ → ℝ |
            k < ℓ → ℓ ≤ Nat.sqrt n →
              ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                  doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
                τ₁ * (ℓ : ℝ) / (n : ℝ)} = Set.univ := by
          ext Y
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hkℓ hℓM
          exact absurd ⟨hkℓ, hℓM⟩ hℓ
        rw [huniv]
        exact MeasurableSet.univ
    · have hemp : {Y : Fin m → ℕ → ℝ | 1 ≤ k ∧ k ≤ Nat.sqrt n ∧
          ∀ ℓ, k < ℓ → ℓ ≤ Nat.sqrt n →
            ‖doubleThreshEstF ψ k (Nat.sqrt n) Y -
                doubleThreshEstF ψ ℓ (Nat.sqrt n) Y‖ ^ 2 ≤
              τ₁ * (ℓ : ℝ) / (n : ℝ)} = ∅ := by
        ext Y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1k, hkM, _⟩
        exact hk ⟨h1k, hkM⟩
      rw [hemp]
      exact MeasurableSet.empty
  · have heq : adaptThreshF1 (m := m) ψ n τ₁ = fun _ ↦ 0 := by
      funext Y
      simp [adaptThreshF1, h1]
    rw [heq]
    exact measurable_const

/-- Strong measurability of `adaptEstF` in the observation matrix `Y`. -/
theorem stronglyMeasurable_adaptEstF {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit) (n : ℕ)
    (τ₁ τ₂ : ℝ) :
    StronglyMeasurable (adaptEstF (m := m) ψ n τ₁ τ₂) := by
  have hk₁ : Measurable (adaptThreshF1 (m := m) ψ n τ₁) := measurable_adaptThreshF1 ψ n τ₁
  have hk₂ : Measurable (fun Y : Fin m → ℕ → ℝ ↦
      max (adaptThreshF1 ψ n τ₁ Y) (adaptThreshF2 ψ n τ₂ Y)) :=
    hk₁.max (measurable_adaptThreshF2 ψ n τ₂)
  exact stronglyMeasurable_uncurry_nat
    (fun k₁ ↦ stronglyMeasurable_uncurry_nat (fun k₂ ↦ stronglyMeasurable_doubleThreshEstF ψ k₁ k₂)
      hk₂)
    hk₁

end Papers.arxiv_2310_02968
