module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09499.Defs
public import Papers.arxiv_2312_09499.PointProcessCoupling

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Point-Process and Normalized-Sum Joint Convergence Bridge

General weak-convergence bridge connecting finite-dimensional avoidance probabilities, truncated
first moments on subintervals of `(0, 1]`, and marginal normal convergence to joint weak
convergence in `ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)` with limit
`(poissonIntervalLaw lam).prod (gaussianReal 0 1).toProbabilityMeasure`, used in the proofs of
Theorems 2.1, 2.3, 2.4, and 2.5 of Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».tendsto_probReal_forall_apply_eq_of_tendsto_poissonIntervalLaw`:
  convergence of joint cylinder counts `P(∀ r, ξ_n(B_r) = l_r)` on pairwise disjoint
  null-frontier Borel subsets of `(0, 1]` from weak convergence `ξ_n → poissonIntervalLaw lam`.
- `Papers.«arxiv-2312.09499».tendsto_prod_poissonIntervalLaw_gaussianReal`: joint weak convergence
  of `(ξ_n, U_n)` in `ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)` to
  `(poissonIntervalLaw lam).prod (gaussianReal 0 1).toProbabilityMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2, lines 379–429):
  joint weak convergence and finite-dimensional Poisson-Gaussian product factorization.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Nat Function CompactlySupported

namespace Papers.arxiv_2312_09499

private lemma poissonIntervalMeasure_frontier_eq_zero {lam : ℝ} {B : Set ℝ}
    (hB_fr : volume (frontier B) = 0) :
    poissonIntervalMeasure lam (frontier B) = 0 := by
  rw [poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_frontier]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left hB_fr)

private lemma measurableSet_forall_apply_eq
    {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → LocallyFiniteMeasure ℝ} (hξ : Measurable ξ)
    {m : ℕ} {B : Fin m → Set ℝ} (hB_meas : ∀ r : Fin m, MeasurableSet (B r))
    (c : Fin m → ℝ≥0∞) :
    MeasurableSet {ω | ∀ r : Fin m, (ξ ω : Measure ℝ) (B r) = c r} := by
  rw [show {ω | ∀ r : Fin m, (ξ ω : Measure ℝ) (B r) = c r} =
      ⋂ r : Fin m, {ω | (ξ ω : Measure ℝ) (B r) = c r} by ext; simp]
  exact MeasurableSet.iInter fun r ↦
    ((Measure.measurable_coe (hB_meas r)).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp hξ)) (measurableSet_singleton _)

private lemma ae_apply_eq_zero_of_poissonLocallyFiniteLaw_eq_zero
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ S = 0) :
    ∀ᵐ ν : LocallyFiniteMeasure ℝ ∂((Measure.poissonLocallyFiniteLaw μ :
      ProbabilityMeasure (LocallyFiniteMeasure ℝ)) : Measure (LocallyFiniteMeasure ℝ)),
      (ν : Measure ℝ) S = 0 := by
  let μ₀ : Measure (LocallyFiniteMeasure ℝ) :=
    (Measure.poissonLocallyFiniteLaw μ : ProbabilityMeasure (LocallyFiniteMeasure ℝ))
  have hpois : IsPoissonRandomMeasure μ₀
      (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure ℝ → Measure ℝ) μ :=
    Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw μ
  have hfin : μ S < ∞ := by rw [hμS]; exact ENNReal.zero_lt_top
  have hae0 := hpois.ae_natCast_natFloor_eq hS hfin
  have hlaw0 := hpois.hasLaw_natFloor hS hfin
  have h0_nn : (μ S).toNNReal = 0 := by rw [hμS, ENNReal.toNNReal_zero]
  rw [h0_nn, poissonMeasure_zero] at hlaw0
  let cnt : LocallyFiniteMeasure ℝ → ℕ := fun ν ↦ ⌊((ν : Measure ℝ) S).toNNReal⌋₊
  have hcnt_meas : Measurable cnt :=
    ((Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
      ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe hS).comp LocallyFiniteMeasure.measurable_toMeasure)
  have h0 : ∀ᵐ ν ∂μ₀, cnt ν = 0 := by
    rw [ae_iff,
      show {ν : LocallyFiniteMeasure ℝ | ¬ cnt ν = 0} = cnt ⁻¹' ({0} : Set ℕ)ᶜ by ext; simp,
      ← Measure.map_apply hcnt_meas (measurableSet_singleton 0).compl, hlaw0.map_eq]
    simp
  filter_upwards [hae0, h0] with ν h1 h2; rw [← h1]; dsimp only [cnt] at h2; rw [h2, Nat.cast_zero]

private lemma poissonIntervalLaw_real_forall_natFloor_eq
    {lam : ℝ} (hlam : 0 ≤ lam)
    {m : ℕ} {B : Fin m → Set ℝ} (hB_meas : ∀ r : Fin m, MeasurableSet (B r))
    (hB_sub : ∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1)
    (hB_disj : Pairwise (Disjoint on B)) (l : Fin m → ℕ) :
    ((poissonIntervalLaw lam : ProbabilityMeasure (LocallyFiniteMeasure ℝ)) :
      Measure (LocallyFiniteMeasure ℝ)).real
        {ν : LocallyFiniteMeasure ℝ |
          ∀ r : Fin m, ⌊((ν : Measure ℝ) (B r)).toNNReal⌋₊ = l r} =
      ∏ r : Fin m,
        Real.exp (-((volume.real (B r)) * lam)) *
          ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ) := by
  let μ₀ : Measure (LocallyFiniteMeasure ℝ) :=
    (poissonIntervalLaw lam : ProbabilityMeasure (LocallyFiniteMeasure ℝ))
  have hpois : IsPoissonRandomMeasure μ₀
      (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure ℝ → Measure ℝ)
      (poissonIntervalMeasure lam) :=
    Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (poissonIntervalMeasure lam)
  have hB_fin : ∀ r : Fin m, poissonIntervalMeasure lam (B r) < ∞ := fun r ↦
    lt_of_le_of_lt (measure_mono (hB_sub r)) (measure_lt_top _ _)
  let Z : Fin m → LocallyFiniteMeasure ℝ → ℕ := fun r ν ↦ ⌊((ν : Measure ℝ) (B r)).toNNReal⌋₊
  have hZ_meas : ∀ r : Fin m, Measurable (Z r) := fun r ↦
    ((Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
      ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe (hB_meas r)).comp LocallyFiniteMeasure.measurable_toMeasure)
  have hZ_indep : iIndepFun Z μ₀ :=
    (hpois.iIndepFun hB_meas hB_fin hB_disj).comp (fun _ (c : ℝ≥0∞) ↦ ⌊c.toNNReal⌋₊)
      (fun _ ↦ (Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
        ENNReal.measurable_toNNReal)
  have hZ_law : ∀ r : Fin m,
      HasLaw (Z r) (poissonMeasure (poissonIntervalMeasure lam (B r)).toNNReal) μ₀ := fun r ↦
    hpois.hasLaw_natFloor (hB_meas r) (hB_fin r)
  let ind : Fin m → ℕ → ℝ := fun r k ↦ ({l r} : Set ℕ).indicator (fun _ ↦ 1) k
  have hset_meas : MeasurableSet {ν : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z r ν = l r} := by
    rw [show {ν : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z r ν = l r} =
        ⋂ r : Fin m, (Z r) ⁻¹' {l r} by ext ν; simp]
    exact MeasurableSet.iInter fun r ↦ (hZ_meas r) (measurableSet_singleton (l r))
  rw [← mul_one (μ₀.real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hset_meas]
  have hind_prod : ∀ ν : LocallyFiniteMeasure ℝ,
      {ν' : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z r ν' = l r}.indicator (fun _ ↦ (1 : ℝ)) ν =
        ∏ r : Fin m, (ind r ∘ Z r) ν := by
    intro ν; by_cases hν : ν ∈ {ν' : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z r ν' = l r}
    · rw [Set.indicator_of_mem hν]; dsimp only [ind, Function.comp_apply]
      exact (Finset.prod_eq_one fun r _ ↦
        Set.indicator_of_mem (show Z r ν ∈ ({l r} : Set ℕ) from hν r) _).symm
    · rw [Set.indicator_of_notMem hν]; simp only [Set.mem_ofPred_eq, not_forall] at hν
      obtain ⟨r, hr⟩ := hν; dsimp only [ind, Function.comp_apply]
      exact (Finset.prod_eq_zero (Finset.mem_univ r)
        (Set.indicator_of_notMem (show Z r ν ∉ ({l r} : Set ℕ) from hr) _)).symm
  simp_rw [hind_prod]
  rw [integral_finset_prod_of_iIndepFun
    (hZ_indep.comp ind (fun r ↦ measurable_const.indicator (measurableSet_singleton (l r))))
    (fun r ↦ (measurable_const.indicator (measurableSet_singleton (l r))).comp (hZ_meas r))
    Finset.univ]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hlam_Br : ((poissonIntervalMeasure lam (B r)).toNNReal : ℝ) =
      (volume.real (B r)) * lam := by
    rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (hB_fin r).ne,
      poissonIntervalMeasure_def, smul_apply,
      Measure.restrict_apply (hB_meas r), Set.inter_eq_left.mpr (hB_sub r), smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam, mul_comm, Measure.real_def]
  rw [show (ind r ∘ Z r) = ((Z r) ⁻¹' {l r}).indicator (fun _ ↦ (1 : ℝ)) from rfl,
    integral_indicator_const (1 : ℝ) ((hZ_meas r) (measurableSet_singleton (l r))),
    smul_eq_mul, mul_one, Measure.real_def,
    ← Measure.map_apply (hZ_meas r) (measurableSet_singleton (l r)),
    (hZ_law r).map_eq, ← Measure.real_def, poissonMeasure_real_singleton, hlam_Br]

private lemma tendsto_probReal_forall_apply_eq_seq
    {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ℕ → Ω → LocallyFiniteMeasure ℝ} (hξ : ∀ n : ℕ, Measurable (ξ n))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hξ_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n))
      atTop (𝓝 (poissonIntervalLaw lam)))
    {m : ℕ} {B : Fin m → Set ℝ} (hB_meas : ∀ r : Fin m, MeasurableSet (B r))
    (hB_sub : ∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1)
    (hB_fr : ∀ r : Fin m, volume (frontier (B r)) = 0)
    (hB_disj : Pairwise (Disjoint on B))
    (hB_nat : ∀ (n : ℕ) (ω : Ω) (r : Fin m), ∃ c : ℕ, (ξ n ω : Measure ℝ) (B r) = (c : ℝ≥0∞))
    (l : Fin m → ℕ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ∀ r : Fin m, (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)})
      atTop
      (𝓝 (∏ r : Fin m,
        Real.exp (-((volume.real (B r)) * lam)) *
          ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ))) := by
  let P₀ : ProbabilityMeasure (LocallyFiniteMeasure ℝ) := poissonIntervalLaw lam
  let μ₀ : Measure (LocallyFiniteMeasure ℝ) := (P₀ : Measure (LocallyFiniteMeasure ℝ))
  have hpois : IsPoissonRandomMeasure μ₀
      (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure ℝ → Measure ℝ)
      (poissonIntervalMeasure lam) :=
    Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (poissonIntervalMeasure lam)
  have h_eval_cont : ∀ r : Fin m,
      ∀ᵐ ν ∂μ₀, ContinuousAt (fun μ : LocallyFiniteMeasure ℝ ↦ (μ : Measure ℝ).real (B r)) ν := by
    intro r
    have hcomp : IsCompact (closure (B r)) :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
        (isClosed_Icc.closure_subset_iff.mpr ((hB_sub r).trans Set.Ioc_subset_Icc_self))
    have hae_fr : ∀ᵐ ν : LocallyFiniteMeasure ℝ ∂μ₀, (ν : Measure ℝ) (frontier (B r)) = 0 :=
      ae_apply_eq_zero_of_poissonLocallyFiniteLaw_eq_zero measurableSet_frontier
        (poissonIntervalMeasure_frontier_eq_zero (hB_fr r))
    filter_upwards [hae_fr] with ν hν_fr
    exact LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier tendsto_id
      (hB_meas r) hcomp hν_fr
  let Φ : LocallyFiniteMeasure ℝ → (Fin m → ℝ) := fun ν r ↦ (ν : Measure ℝ).real (B r)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun r ↦
    ((Measure.measurable_coe (hB_meas r)).comp
      LocallyFiniteMeasure.measurable_toMeasure).ennreal_toReal
  have hΦ_cont : ∀ᵐ ν ∂μ₀, ContinuousAt Φ ν := by
    have hall := ae_all_iff.mpr h_eval_cont
    filter_upwards [hall] with ν hν
    exact continuousAt_pi.mpr hν
  have hmap_lim : Tendsto (fun n : ℕ ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n)).map Φ)
      atTop (𝓝 (P₀.map Φ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
      hξ_lim hΦ_meas hΦ_cont
  let Box : Set (Fin m → ℝ) :=
    Set.pi Set.univ fun r ↦ Set.Icc ((l r : ℝ) - 1 / 2) ((l r : ℝ) + 1 / 2)
  have hBox_meas : MeasurableSet Box :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let Z : Fin m → LocallyFiniteMeasure ℝ → ℕ := fun r ν ↦ ⌊((ν : Measure ℝ) (B r)).toNNReal⌋₊
  have hB_fin : ∀ r : Fin m, poissonIntervalMeasure lam (B r) < ∞ := fun r ↦
    lt_of_le_of_lt (measure_mono (hB_sub r)) (measure_lt_top _ _)
  have hae_Z : ∀ᵐ ν ∂μ₀, ∀ r : Fin m, Φ ν r = (Z r ν : ℝ) := by
    have hall := ae_all_iff.mpr fun r ↦ hpois.ae_natCast_natFloor_eq (hB_meas r) (hB_fin r)
    filter_upwards [hall] with ν hν
    intro r; dsimp only [Φ]; rw [Measure.real_def, ← hν r, ENNReal.toReal_natCast]
  have hBox_fr : (P₀.map Φ) (frontier Box) = 0 := by
    have hfr_sub : frontier Box ⊆
        ⋃ r : Fin m, {v : Fin m → ℝ | v r = (l r : ℝ) - 1 / 2 ∨ v r = (l r : ℝ) + 1 / 2} := by
      intro v hv
      rw [(isClosed_set_pi fun _ _ ↦ isClosed_Icc : IsClosed Box).frontier_eq] at hv
      have hsub_int : (Set.pi Set.univ fun r : Fin m ↦
          Set.Ioo ((l r : ℝ) - 1 / 2) ((l r : ℝ) + 1 / 2)) ⊆ interior Box :=
        interior_maximal (fun w hw r hr ↦ Ioo_subset_Icc_self (hw r hr))
          (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
      have hnot_ioo : ¬ v ∈ Set.pi Set.univ fun r : Fin m ↦
          Set.Ioo ((l r : ℝ) - 1 / 2) ((l r : ℝ) + 1 / 2) := fun h ↦ hv.2 (hsub_int h)
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo, not_forall,
        not_and_or, not_lt] at hnot_ioo
      obtain ⟨r, hr⟩ := hnot_ioo
      have hv_r := hv.1 r (Set.mem_univ r); simp only [Set.mem_Icc] at hv_r
      exact Set.mem_iUnion.mpr ⟨r, hr.elim
        (fun hle ↦ Or.inl (le_antisymm hle hv_r.1)) (fun hge ↦ Or.inr (le_antisymm hv_r.2 hge))⟩
    rw [← ENNReal.coe_inj, ENNReal.coe_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.toMeasure_map P₀, Measure.map_apply hΦ_meas measurableSet_frontier]
    refine measure_mono_null (Set.preimage_mono hfr_sub) ?_
    rw [Set.preimage_iUnion]
    refine measure_iUnion_null fun r ↦ measure_mono_null (fun ν hν ↦ ?_) (ae_iff.mp hae_Z)
    intro hall; specialize hall r; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hν
    rcases hν with h1 | h2
    · have h_nat_gt : 2 * Z r ν < 2 * l r :=
        Nat.cast_lt.mp (by push_cast; linarith : ((2 * Z r ν : ℕ) : ℝ) < ((2 * l r : ℕ) : ℝ))
      have h1_nat : 2 * l r - 2 * Z r ν = 1 :=
        Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sub h_nat_gt.le]; push_cast; linarith)
      omega
    · have h1_nat : 2 * Z r ν = 2 * l r + 1 :=
        Nat.cast_injective (R := ℝ)
          (by push_cast; linarith : ((2 * Z r ν : ℕ) : ℝ) = ((2 * l r + 1 : ℕ) : ℝ))
      omega
  have hreal_lim : Tendsto (fun n ↦
      ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n)).map Φ : Measure (Fin m → ℝ)).real Box)
      atTop (𝓝 ((P₀.map Φ : Measure (Fin m → ℝ)).real Box)) :=
    (NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hmap_lim hBox_fr)).congr
      fun _ ↦ rfl
  have h_nat_in_Icc : ∀ (a b : ℕ),
      (a : ℝ) ∈ Set.Icc ((b : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) ↔ a = b := fun a b ↦ by
    simp only [Set.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; constructor <;> linarith⟩
    have hlt1 : b < a + 1 := Nat.cast_lt.mp (by push_cast; linarith : (b : ℝ) < ((a + 1 : ℕ) : ℝ))
    have hlt2 : a < b + 1 := Nat.cast_lt.mp (by push_cast; linarith : (a : ℝ) < ((b + 1 : ℕ) : ℝ))
    omega
  have h_lhs_eq : ∀ n : ℕ,
      ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n)).map Φ : Measure (Fin m → ℝ)).real Box =
        (P n).real {ω | ∀ r : Fin m, (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)} := fun n ↦ by
    have hmap_eq :
        ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n)).map Φ : Measure (Fin m → ℝ)) =
          (P n).map (Φ ∘ ξ n) := by
      rw [ProbabilityMeasure.toMeasure_map ((ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n))),
        ProbabilityMeasure.toMeasure_map (⟨P n, inferInstance⟩ : ProbabilityMeasure Ω),
        Measure.map_map hΦ_meas (hξ n)]; rfl
    rw [hmap_eq, Measure.real_def, Measure.map_apply (hΦ_meas.comp (hξ n)) hBox_meas,
      ← Measure.real_def]
    congr 1; ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Box, Set.mem_pi, Set.mem_univ,
      forall_true_left, Φ, Set.mem_ofPred_eq]
    refine forall_congr' fun r ↦ ?_
    obtain ⟨c, hc⟩ := hB_nat n ω r
    rw [Measure.real_def, hc, ENNReal.toReal_natCast, h_nat_in_Icc, Nat.cast_inj]
  have h_rhs_eq : (P₀.map Φ : Measure (Fin m → ℝ)).real Box =
      ∏ r : Fin m,
        Real.exp (-((volume.real (B r)) * lam)) *
          ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ) := by
    have hae_set : Φ ⁻¹' Box =ᵐ[μ₀] {ν : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z r ν = l r} := by
      filter_upwards [hae_Z] with ν hν
      simp only [Set.mem_preimage, Box, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact forall_congr' fun r ↦ by rw [hν r, h_nat_in_Icc]
    rw [ProbabilityMeasure.toMeasure_map P₀, Measure.real_def,
      Measure.map_apply hΦ_meas hBox_meas, ← Measure.real_def, measureReal_congr hae_set]
    exact poissonIntervalLaw_real_forall_natFloor_eq hlam hB_meas hB_sub hB_disj l
  exact (h_rhs_eq ▸ hreal_lim).congr h_lhs_eq

/-- If `ξ_n → poissonIntervalLaw lam` weakly in `ProbabilityMeasure (LocallyFiniteMeasure ℝ)`
and `B 0, ..., B (m - 1)` are pairwise disjoint Borel subsets of `(0, 1]` with
`volume (frontier (B r)) = 0` on which `ξ n ω` takes natural-number counts, then
`P(∀ r, ξ_n(B r) = l r)` converges to the product of independent
`Poisson((volume.real (B r)) * lam)` probabilities. -/
theorem tendsto_probReal_forall_apply_eq_of_tendsto_poissonIntervalLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → LocallyFiniteMeasure ℝ} (hξ : ∀ n : ℕ, Measurable (ξ n))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hξ_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, inferInstance⟩ (ξ n))
      atTop (𝓝 (poissonIntervalLaw lam)))
    {m : ℕ} {B : Fin m → Set ℝ} (hB_meas : ∀ r : Fin m, MeasurableSet (B r))
    (hB_sub : ∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1)
    (hB_fr : ∀ r : Fin m, volume (frontier (B r)) = 0)
    (hB_disj : Pairwise (Disjoint on B))
    (hB_nat : ∀ (n : ℕ) (ω : Ω) (r : Fin m), ∃ c : ℕ, (ξ n ω : Measure ℝ) (B r) = (c : ℝ≥0∞))
    (l : Fin m → ℕ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ r : Fin m, (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)})
      atTop
      (𝓝 (∏ r : Fin m,
        Real.exp (-((volume.real (B r)) * lam)) *
          ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ))) :=
  tendsto_probReal_forall_apply_eq_seq (P := fun _ ↦ P) hξ hlam hξ_lim
    hB_meas hB_sub hB_fr hB_disj hB_nat l

/-- Product tightness on `LocallyFiniteMeasure ℝ × ℝ` from marginal tightness. -/
private lemma isTightMeasureSet_prod_locallyFinite_real
    {μs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)}
    (h1 : IsTightMeasureSet (Set.range fun n : ℕ ↦ ((μs n).map Prod.fst :
      Measure (LocallyFiniteMeasure ℝ))))
    (h2 : IsTightMeasureSet (Set.range fun n : ℕ ↦ ((μs n).map Prod.snd : Measure ℝ))) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ (μs n : Measure (LocallyFiniteMeasure ℝ × ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h1 h2 ⊢
  intro ε hε
  obtain ⟨K₁, hK₁, hK₁_le⟩ := h1 (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K₂, hK₂, hK₂_le⟩ := h2 (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro - ⟨n, rfl⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ (Prod.fst ⁻¹' K₁ᶜ) ∪ (Prod.snd ⁻¹' K₂ᶜ) := by
    intro p hp; simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    exact hp.elim Or.inl Or.inr
  have hm1 : (μs n : Measure (LocallyFiniteMeasure ℝ × ℝ)) (Prod.fst ⁻¹' K₁ᶜ) ≤ ε / 2 := by
    rw [← Measure.map_apply measurable_fst hK₁.isClosed.isOpen_compl.measurableSet,
      ← ProbabilityMeasure.toMeasure_map (μs n)]
    exact hK₁_le _ ⟨n, rfl⟩
  have hm2 : (μs n : Measure (LocallyFiniteMeasure ℝ × ℝ)) (Prod.snd ⁻¹' K₂ᶜ) ≤ ε / 2 := by
    rw [← Measure.map_apply measurable_snd hK₂.isClosed.isOpen_compl.measurableSet,
      ← ProbabilityMeasure.toMeasure_map (μs n)]
    exact hK₂_le _ ⟨n, rfl⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hm1 hm2).trans_eq (ENNReal.add_halves ε)))

private lemma isTightMeasureSet_range_of_supp_of_tendsto_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → LocallyFiniteMeasure ℝ} (hξ : ∀ n : ℕ, Measurable (ξ n))
    (h_supp : ∀ (n : ℕ) (ω : Ω), ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0)
    (h_int : ∀ n : ℕ, Integrable (fun ω ↦ ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal) P)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (h_exp : Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P)
      atTop (𝓝 lam)) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map (ξ n)) := by
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_nhds.mp h_exp 1 zero_lt_one).exists_forall_of_atTop
  let I_n : ℕ → ℝ := fun n ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P
  let C : ℝ := (Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one I_n + lam + 1
  have hsup_nn : 0 ≤ (Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one I_n :=
    le_trans (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (Finset.le_sup' I_n (Finset.mem_range.mpr (Nat.zero_lt_succ N₀)))
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have h_bound : ∀ n : ℕ, I_n n ≤ C := fun n ↦ by
    dsimp only [C]; by_cases hn : n ≤ N₀
    · linarith [Finset.le_sup' I_n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
    · have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hN₀ n (by omega)); linarith [h1.2]
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_top_or_lt_top ε with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ C / (M : ℝ) < ε.toReal := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C / ε.toReal)
    refine ⟨M₀ + 1, by omega, ?_⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
    rw [div_lt_iff₀ (by positivity)]
    have h1 : C < ε.toReal * (M₀ : ℝ) := by
      linarith [(div_lt_iff₀ hε_pos).mp hM₀,
        show (M₀ : ℝ) * ε.toReal = ε.toReal * (M₀ : ℝ) from mul_comm _ _]
    nlinarith [show (M₀ : ℝ) < ((M₀ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self M₀]
  let Kex : CompactExhaustion ℝ := CompactExhaustion.choice ℝ
  let S : Set (LocallyFiniteMeasure ℝ) :=
    {μ : LocallyFiniteMeasure ℝ | ∀ m : ℕ, (μ : Measure ℝ) (Kex m) ≤ (M : ℝ≥0)}
  refine ⟨closure S,
    LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le Kex (fun _ ↦ (M : ℝ≥0)), ?_⟩
  rintro - ⟨n, rfl⟩
  rw [Measure.map_apply (hξ n) isClosed_closure.isOpen_compl.measurableSet]
  have hsub : (ξ n) ⁻¹' (closure S)ᶜ ⊆
      {ω : Ω | (M : ℝ) ≤ ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal} := by
    intro ω hω
    have hnotS : ξ n ω ∉ S := fun hS ↦ hω (subset_closure hS)
    simp only [S, Set.mem_ofPred_eq, not_forall, not_le] at hnotS
    obtain ⟨m₀, hm₀⟩ := hnotS
    have hle_ioc : (ξ n ω : Measure ℝ) (Kex m₀) ≤ (ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) := by
      calc (ξ n ω : Measure ℝ) (Kex m₀) ≤ (ξ n ω : Measure ℝ) Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = (ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) + (ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ :=
            (measure_add_measure_compl measurableSet_Ioc).symm
        _ = (ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) := by rw [h_supp n ω, add_zero]
    have hfin : (ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ∞ :=
      ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    simpa using ENNReal.toReal_mono hfin (lt_of_lt_of_le hm₀ hle_ioc).le
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) (h_int n) (M : ℝ)
  have hreal_le : P.real ((ξ n) ⁻¹' (closure S)ᶜ) ≤ ε.toReal := by
    have h1 : (M : ℝ) * P.real ((ξ n) ⁻¹' (closure S)ᶜ) ≤ C :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Nat.cast_nonneg M)).trans
        (hmk.trans (h_bound n))
    exact ((le_div_iff₀' (by positivity)).mpr h1).trans hM.le
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def,
    ← ENNReal.ofReal_toReal hε_top.ne]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun a ↦ ∑ i ∈ t, f i a) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert i t hi ih =>
      intro ht; simp only [Finset.sum_insert hi]
      exact (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (hint_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_laplace_indicator_le_of_tendsto_poissonIntervalLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → LocallyFiniteMeasure ℝ} {U : ℕ → Ω → ℝ}
    (hξ : ∀ n : ℕ, Measurable (ξ n)) (hU : ∀ n : ℕ, Measurable (U n))
    (h_supp : ∀ (n : ℕ) (ω : Ω), ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0)
    (h_nat : ∀ (n : ℕ) (ω : Ω) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      ∃ m : ℕ, (ξ n ω : Measure ℝ) (Set.Ioc u v) = (m : ℝ≥0∞))
    (h_int : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Integrable (fun ω ↦ ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal) P)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (h_exp : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal ∂P)
        atTop (𝓝 ((v - u) * lam)))
    (h_fidi : ∀ {m : ℕ} {B : Fin m → Set ℝ}, (∀ r : Fin m, MeasurableSet (B r)) →
      (∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1) → (∀ r : Fin m, volume (frontier (B r)) = 0) →
      Pairwise (Disjoint on B) →
      (∀ (n : ℕ) (ω : Ω) (r : Fin m), ∃ c : ℕ, (ξ n ω : Measure ℝ) (B r) = (c : ℝ≥0∞)) →
      ∀ (l : Fin m → ℕ) (y : ℝ),
      Tendsto (fun n : ℕ ↦
        P.real {ω | (∀ r : Fin m, (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y})
        atTop
        (𝓝 ((∏ r : Fin m,
          Real.exp (-((volume.real (B r)) * lam)) *
            ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ)) *
          cdf (gaussianReal 0 1) y)))
    (f : C_c(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P)
      atTop
      (𝓝 ((∫ μ : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(μ : Measure ℝ))
        ∂(poissonIntervalLaw lam : Measure (LocallyFiniteMeasure ℝ))) *
        cdf (gaussianReal 0 1) y)) := by
  let P₀ : ProbabilityMeasure (LocallyFiniteMeasure ℝ) := poissonIntervalLaw lam
  let μ₀ : Measure (LocallyFiniteMeasure ℝ) := (P₀ : Measure (LocallyFiniteMeasure ℝ))
  let Φy : ℝ := cdf (gaussianReal 0 1) y
  have hΦy_nn : 0 ≤ Φy := cdf_nonneg _ y
  have hΦy_le1 : Φy ≤ 1 := cdf_le_one _ y
  rw [Metric.tendsto_nhds]; intro δ hδ
  let C_mass : ℝ := lam + 2
  have hC_pos : 0 < C_mass := by dsimp only [C_mass]; linarith
  let ε₀ : ℝ := δ / (4 * C_mass)
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) ε₀ hε₀_pos
  obtain ⟨m, hm_pos, hm_inv⟩ : ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / (m : ℝ) < η := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / η)
    refine ⟨m₀ + 1, by omega, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < η * (m₀ : ℝ) := by
      linarith [(div_lt_iff₀ hη_pos).mp hm₀, show (m₀ : ℝ) * η = η * (m₀ : ℝ) from mul_comm _ _]
    nlinarith [show (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self m₀]
  let B : Fin m → Set ℝ := fun r ↦ Set.Ioc ((r.1 : ℝ) / (m : ℝ)) (((r.1 : ℝ) + 1) / (m : ℝ))
  let c : Fin m → ℝ := fun r ↦ f (((r.1 : ℝ) + 1) / (m : ℝ))
  have hc_nn : ∀ r : Fin m, 0 ≤ c r := fun r ↦ hf _
  have hB_meas : ∀ r : Fin m, MeasurableSet (B r) := fun _ ↦ measurableSet_Ioc
  have hB_sub : ∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1 := fun r z hz ↦ by
    refine ⟨lt_of_le_of_lt (by positivity) hz.1, hz.2.trans ?_⟩
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt r.2
  have hB_fr : ∀ r : Fin m, volume (frontier (B r)) = 0 := fun r ↦ by
    rw [frontier_Ioc (by
      rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m)]; linarith)]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hB_disj : Pairwise (Disjoint on B) := by
    intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz1 hz2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (((r₁.1 : ℝ) + 1) / (m : ℝ)) ≤ (r₂.1 : ℝ) / (m : ℝ) := by
        rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < m)]
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hz1.2, hz2.1]
    · have hle : (((r₂.1 : ℝ) + 1) / (m : ℝ)) ≤ (r₁.1 : ℝ) / (m : ℝ) := by
        rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < m)]
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hz2.2, hz1.1]
  have hB_iUnion : (⋃ r : Fin m, B r) = Set.Ioc (0 : ℝ) 1 := by
    ext z; simp only [Set.mem_iUnion, B, Set.mem_Ioc]
    constructor
    · rintro ⟨r, hz1, hz2⟩
      refine ⟨lt_of_le_of_lt (by positivity) hz1, hz2.trans ?_⟩
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt r.2
    · rintro ⟨hz0, hz1⟩
      let k₀ := ⌈z * (m : ℝ)⌉₊ - 1
      have hzm_pos : 0 < z * (m : ℝ) := mul_pos hz0 (by positivity)
      have hzm_le : z * (m : ℝ) ≤ (m : ℝ) := by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have hceil_pos : 1 ≤ ⌈z * (m : ℝ)⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hzm_pos).ne'
      have hceil_le : ⌈z * (m : ℝ)⌉₊ ≤ m := Nat.ceil_le.mpr hzm_le
      refine ⟨⟨k₀, by omega⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have hk₀_cast : (k₀ : ℝ) = (⌈z * (m : ℝ)⌉₊ : ℝ) - 1 := by
          dsimp only [k₀]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        rw [hk₀_cast]; by_contra! hle
        have hcl : ⌈z * (m : ℝ)⌉₊ ≤ k₀ :=
          Nat.ceil_le.mpr (by rw [hk₀_cast]; linarith : z * (m : ℝ) ≤ (k₀ : ℝ))
        omega
      · rw [le_div_iff₀ (by positivity)]
        have hk₀_succ : ((k₀ : ℝ) + 1) = (⌈z * (m : ℝ)⌉₊ : ℝ) := by
          dsimp only [k₀]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
        rw [hk₀_succ]; exact Nat.le_ceil _
  have h_step_err : ∀ (ν : Measure ℝ) [IsLocallyFiniteMeasure ν],
      ν (Set.Ioc (0 : ℝ) 1)ᶜ = 0 →
      |∫ z, f z ∂ν - ∑ r : Fin m, c r * ν.real (B r)| ≤ ε₀ * ν.real (Set.Ioc (0 : ℝ) 1) := by
    intro ν _ hν_supp
    have : IsFiniteMeasure ν := ⟨by
      have h_ioc_lt : ν (Set.Ioc (0 : ℝ) 1) < ∞ :=
        (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
      rw [← measure_add_measure_compl measurableSet_Ioc, hν_supp, add_zero]; exact h_ioc_lt⟩
    have h_f_restrict : ∫ z, f z ∂ν = ∑ r : Fin m, ∫ z in B r, f z ∂ν := by
      have h_eq_ioc : ∫ z, f z ∂ν = ∫ z in Set.Ioc (0 : ℝ) 1, f z ∂ν := by
        refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm; rw [ae_iff]
        exact measure_mono_null
          (fun z (hz : ¬ (z ∉ Set.Ioc (0 : ℝ) 1 → f z = 0)) ↦ by
            by_contra hzc; exact hz (fun hnot ↦ absurd hnot hzc)) hν_supp
      rw [h_eq_ioc, ← hB_iUnion,
        show (⋃ r : Fin m, B r) = ⋃ r ∈ (Finset.univ : Finset (Fin m)), B r by simp,
        integral_biUnion_finset Finset.univ (fun r _ ↦ hB_meas r)
          (fun r₁ _ r₂ _ hne ↦ hB_disj hne) (fun r _ ↦ f.integrable.integrableOn)]
    have h_sum_eq : ∑ r : Fin m, c r * ν.real (B r) = ∑ r : Fin m, ∫ _ in B r, c r ∂ν := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h_f_restrict, h_sum_eq, ← Finset.sum_sub_distrib]
    have h_ioc_sum : ν.real (Set.Ioc (0 : ℝ) 1) = ∑ r : Fin m, ν.real (B r) := by
      rw [← hB_iUnion,
        show (⋃ r : Fin m, B r) = ⋃ r ∈ (Finset.univ : Finset (Fin m)), B r by simp,
        measureReal_biUnion_finset (fun r₁ _ r₂ _ hne ↦ hB_disj hne) (fun r _ ↦ hB_meas r)]
    rw [h_ioc_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [← integral_sub f.integrable.integrableOn (integrableOn_const (hs := measure_ne_top ν _))]
    calc |∫ z in B r, (f z - c r) ∂ν|
        ≤ ∫ z in B r, |f z - c r| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ in B r, ε₀ ∂ν := by
          refine setIntegral_mono_on (f.integrable.sub (integrable_const _)).norm.integrableOn
            (integrableOn_const (hs := measure_ne_top ν _)) (hB_meas r) fun z hz ↦ ?_
          have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (hB_sub r hz)
          have htop_icc : (((r.1 : ℝ) + 1) / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt r.2
          have hdist : dist z (((r.1 : ℝ) + 1) / (m : ℝ)) < η := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub]
            have h1 : (((r.1 : ℝ) + 1) / (m : ℝ)) - z < (1 : ℝ) / (m : ℝ) := by
              have hlo := hz.1
              have hdiff : (((r.1 : ℝ) + 1) / (m : ℝ)) - (r.1 : ℝ) / (m : ℝ) =
                  (1 : ℝ) / (m : ℝ) := by ring
              linarith
            exact lt_trans h1 hm_inv
          exact (hη z hz_icc _ htop_icc hdist).le
      _ = ε₀ * ν.real (B r) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have habs_exp :
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hb
    have h1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u :=
      fun u v hu huv ↦ by
        have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
        have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
        have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
        have hfac : Real.exp (-u) - Real.exp (-v) =
            Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
          rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]
        rw [hfac]
        have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
        nlinarith
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      exact h1 a b ha hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h1 b a hb hba
  obtain ⟨M, hM_pos, hM_tail⟩ : ∃ M : ℕ, 1 ≤ M ∧ (lam + 1) / (M : ℝ) < δ / 8 := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (8 * (lam + 1) / δ)
    refine ⟨M₀ + 1, by omega, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 8 * (lam + 1) < δ * (M₀ : ℝ) := by
      linarith [(div_lt_iff₀ hδ).mp hM₀, show (M₀ : ℝ) * δ = δ * (M₀ : ℝ) from mul_comm _ _]
    nlinarith [show (M₀ : ℝ) < ((M₀ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self M₀]
  let L_fin : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.range M
  let w : (Fin m → ℕ) → ℝ := fun l ↦ ∏ r : Fin m, Real.exp (-(c r * (l r : ℝ)))
  have hw_nn : ∀ l, 0 ≤ w l := fun l ↦ Finset.prod_nonneg fun r _ ↦ (Real.exp_pos _).le
  have hw_le1 : ∀ l, w l ≤ 1 := fun l ↦ by
    dsimp only [w]
    rw [← Real.exp_sum, Real.exp_le_one_iff]
    exact Finset.sum_nonpos fun r _ ↦ neg_nonpos.mpr (mul_nonneg (hc_nn r) (Nat.cast_nonneg _))
  let p₀ : (Fin m → ℕ) → ℝ := fun l ↦
    ∏ r : Fin m, Real.exp (-((volume.real (B r)) * lam)) *
      ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ)
  have hp₀_nn : ∀ l, 0 ≤ p₀ l := fun l ↦
    Finset.prod_nonneg fun r _ ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_nonneg measureReal_nonneg hlam) _)) (Nat.cast_nonneg _)
  have hpois : IsPoissonRandomMeasure μ₀
      (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure ℝ → Measure ℝ)
      (poissonIntervalMeasure lam) :=
    Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw (poissonIntervalMeasure lam)
  have h_μ₀_supp : ∀ᵐ ν : LocallyFiniteMeasure ℝ ∂μ₀,
      (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ = 0 :=
    ae_apply_eq_zero_of_poissonLocallyFiniteLaw_eq_zero measurableSet_Ioc.compl (by
      rw [poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, smul_eq_mul, mul_zero])
  have h_μ₀_ioc_law : HasLaw (fun ν : LocallyFiniteMeasure ℝ ↦
      ⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊)
      (poissonMeasure (poissonIntervalMeasure lam (Set.Ioc (0 : ℝ) 1)).toNNReal) μ₀ :=
    hpois.hasLaw_natFloor measurableSet_Ioc (measure_lt_top _ _)
  have h_μ₀_ioc_ae : ∀ᵐ ν : LocallyFiniteMeasure ℝ ∂μ₀,
      (⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊ : ℝ≥0∞) =
        (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) :=
    hpois.ae_natCast_natFloor_eq measurableSet_Ioc (measure_lt_top _ _)
  have h_μ₀_exp_ioc : ∫ ν : LocallyFiniteMeasure ℝ, (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∂μ₀ =
      lam := by
    have hlam_eq : ((poissonIntervalMeasure lam (Set.Ioc (0 : ℝ) 1)).toNNReal : ℝ) = lam := by
      rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ _),
        poissonIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_self, Real.volume_Ioc, sub_zero, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlam, ENNReal.toReal_ofReal zero_le_one, mul_one]
    have hae_r : (fun ν : LocallyFiniteMeasure ℝ ↦ (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)) =ᵐ[μ₀]
        fun ν ↦ (⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊ : ℝ) := by
      filter_upwards [h_μ₀_ioc_ae] with ν hν
      conv_lhs => rw [Measure.real_def, ← hν, ENNReal.toReal_natCast]
    rw [integral_congr_ae hae_r]
    change ∫ ν, (Nat.cast : ℕ → ℝ) (⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊) ∂μ₀ = lam
    rw [← integral_map h_μ₀_ioc_law.aemeasurable measurable_from_top.aestronglyMeasurable,
      h_μ₀_ioc_law.map_eq, integral_natCast_poissonMeasure, hlam_eq]
  have hint_ioc : Integrable (fun ν : LocallyFiniteMeasure ℝ ↦
      (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)) μ₀ := by
    have hae_r : (fun ν : LocallyFiniteMeasure ℝ ↦
        (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)) =ᵐ[μ₀]
        fun ν ↦ (⌊((ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toNNReal⌋₊ : ℝ) := by
      filter_upwards [h_μ₀_ioc_ae] with ν hν
      conv_lhs => rw [Measure.real_def, ← hν, ENNReal.toReal_natCast]
    rw [integrable_congr hae_r]
    refine (integrable_map_measure measurable_from_top.aestronglyMeasurable
      h_μ₀_ioc_law.aemeasurable).mp ?_
    rw [h_μ₀_ioc_law.map_eq]
    exact (integrable_natCast_rpow_poissonMeasure _ zero_le_one).congr
      (ae_of_all _ fun k ↦ Real.rpow_one (k : ℝ))
  have h_μ₀_step_err :
      |∫ ν : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(ν : Measure ℝ)) ∂μ₀ -
        ∫ ν : LocallyFiniteMeasure ℝ,
          Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r)) ∂μ₀| ≤ ε₀ * lam := by
    have hint1 : Integrable (fun ν : LocallyFiniteMeasure ℝ ↦
        Real.exp (- ∫ x, f x ∂(ν : Measure ℝ))) μ₀ :=
      Integrable.of_bound
        (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.aestronglyMeasurable 1
        (ae_of_all _ fun ν ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
    have hmeas2 : Measurable (fun ν : LocallyFiniteMeasure ℝ ↦
        Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r))) :=
      Real.continuous_exp.measurable.comp
        ((Finset.measurable_fun_sum Finset.univ fun r _ ↦
          measurable_const.mul (((Measure.measurable_coe (hB_meas r)).comp
            LocallyFiniteMeasure.measurable_toMeasure).ennreal_toReal)).neg)
    have hint2 : Integrable (fun ν : LocallyFiniteMeasure ℝ ↦
        Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r))) μ₀ :=
      Integrable.of_bound hmeas2.aestronglyMeasurable 1
        (ae_of_all _ fun ν ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hc_nn r) measureReal_nonneg)))
    rw [← integral_sub hint1 hint2]
    calc |∫ ν, (Real.exp (- ∫ x, f x ∂(ν : Measure ℝ)) -
            Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r))) ∂μ₀|
        ≤ ∫ ν, |Real.exp (- ∫ x, f x ∂(ν : Measure ℝ)) -
            Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r))| ∂μ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ν, ε₀ * (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) ∂μ₀ := by
          refine integral_mono_ae (hint1.sub hint2).norm (hint_ioc.const_mul ε₀) ?_
          filter_upwards [h_μ₀_supp] with ν hν_supp
          calc |Real.exp (- ∫ x, f x ∂(ν : Measure ℝ)) -
                  Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r))|
              ≤ |∫ x, f x ∂(ν : Measure ℝ) - ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r)| :=
                habs_exp _ _ (integral_nonneg hf)
                  (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hc_nn r) measureReal_nonneg)
            _ ≤ ε₀ * (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) := h_step_err ν hν_supp
      _ = ε₀ * lam := by rw [integral_const_mul, h_μ₀_exp_ioc]
  let Z₀ : Fin m → LocallyFiniteMeasure ℝ → ℕ := fun r ν ↦ ⌊((ν : Measure ℝ) (B r)).toNNReal⌋₊
  have hZ₀_meas : ∀ r : Fin m, Measurable (Z₀ r) := fun r ↦
    ((Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
      ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe (hB_meas r)).comp LocallyFiniteMeasure.measurable_toMeasure)
  have h_μ₀_trunc :
      |∫ ν : LocallyFiniteMeasure ℝ,
        Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r)) ∂μ₀ -
        ∑ l ∈ L_fin, w l * p₀ l| ≤ lam / (M : ℝ) := by
    have hae_Z₀ : (fun ν : LocallyFiniteMeasure ℝ ↦
        Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r))) =ᵐ[μ₀]
        fun ν ↦ w (fun r ↦ Z₀ r ν) := by
      have hall := ae_all_iff.mpr fun r ↦
        hpois.ae_natCast_natFloor_eq (hB_meas r) (measure_lt_top _ _)
      filter_upwards [hall] with ν hν
      dsimp only [w, Z₀]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 1; conv_lhs => rw [Measure.real_def, ← hν r, ENNReal.toReal_natCast]
    rw [integral_congr_ae hae_Z₀]
    let E₀ : Set (LocallyFiniteMeasure ℝ) := {ν | ∀ r : Fin m, Z₀ r ν < M}
    have hE₀_meas : MeasurableSet E₀ := by
      rw [show E₀ = ⋂ r : Fin m, {ν | Z₀ r ν < M} by ext; simp [E₀]]
      exact MeasurableSet.iInter fun r ↦ (hZ₀_meas r) measurableSet_Iio
    have h_part : (fun ν : LocallyFiniteMeasure ℝ ↦ w (fun r ↦ Z₀ r ν)) =
        fun ν ↦ E₀.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν +
          E₀ᶜ.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν := by
      ext ν; by_cases hν : ν ∈ E₀ <;> simp [hν]
    have hwZ_meas : Measurable (fun ν : LocallyFiniteMeasure ℝ ↦ w (fun r ↦ Z₀ r ν)) :=
      Finset.measurable_fun_prod Finset.univ fun r _ ↦
        Real.continuous_exp.measurable.comp ((measurable_const.mul
          (measurable_from_top.comp (hZ₀_meas r))).neg)
    have hwZ_int : Integrable (fun ν : LocallyFiniteMeasure ℝ ↦ w (fun r ↦ Z₀ r ν)) μ₀ :=
      Integrable.of_bound hwZ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ν ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn _)]; exact hw_le1 _)
    rw [h_part, integral_add (hwZ_int.indicator hE₀_meas) (hwZ_int.indicator hE₀_meas.compl)]
    have h_E₀_eq : ∫ ν, E₀.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν ∂μ₀ =
        ∑ l ∈ L_fin, w l * p₀ l := by
      have hsm_Z₀ : ∀ l : Fin m → ℕ,
          MeasurableSet {ν' : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z₀ r ν' = l r} := fun l ↦ by
        rw [show {ν' : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z₀ r ν' = l r} =
            ⋂ r : Fin m, (Z₀ r) ⁻¹' {l r} by ext; simp]
        exact MeasurableSet.iInter fun r ↦ (hZ₀_meas r) (measurableSet_singleton _)
      have h_decomp : ∀ ν : LocallyFiniteMeasure ℝ,
          E₀.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν =
            ∑ l ∈ L_fin, {ν' : LocallyFiniteMeasure ℝ | ∀ r : Fin m, Z₀ r ν' = l r}.indicator
              (fun _ ↦ w l) ν := by
        intro ν; by_cases hν : ν ∈ E₀
        · rw [Set.indicator_of_mem hν]
          let l₀ : Fin m → ℕ := fun r ↦ Z₀ r ν
          have hl₀_mem : l₀ ∈ L_fin := Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_range.mpr (hν r)
          rw [Finset.sum_eq_single l₀]
          · rw [Set.indicator_of_mem (fun _ ↦ rfl)]
          · intro l _ hne; rw [Set.indicator_of_notMem]; intro heq
            exact hne (funext fun r ↦ (heq r).symm)
          · intro hnot; exact absurd hl₀_mem hnot
        · rw [Set.indicator_of_notMem hν]
          refine (Finset.sum_eq_zero fun l hl ↦ Set.indicator_of_notMem ?_ _).symm
          intro heq; apply hν; intro r; rw [heq r]
          exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hl r)
      simp_rw [h_decomp]
      rw [integral_finset_sum' L_fin fun l _ ↦ (integrable_const (w l)).indicator (hsm_Z₀ l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_indicator_const _ (hsm_Z₀ l), smul_eq_mul, mul_comm]
      exact congrArg (w l * ·)
        (poissonIntervalLaw_real_forall_natFloor_eq hlam hB_meas hB_sub hB_disj l)
    rw [h_E₀_eq, add_sub_cancel_left]
    have h_compl_bound :
        |∫ ν, E₀ᶜ.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν ∂μ₀| ≤ μ₀.real E₀ᶜ := by
      calc |∫ ν, E₀ᶜ.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν ∂μ₀|
          ≤ ∫ ν, |E₀ᶜ.indicator (fun ν' ↦ w (fun r ↦ Z₀ r ν')) ν| ∂μ₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ν, E₀ᶜ.indicator (fun _ ↦ (1 : ℝ)) ν ∂μ₀ := by
            refine integral_mono (hwZ_int.indicator hE₀_meas.compl).norm
              ((integrable_const (1 : ℝ)).indicator hE₀_meas.compl) fun ν ↦ ?_
            by_cases hν : ν ∈ E₀ᶜ
            · simp only [hν, Set.indicator_of_mem, abs_of_nonneg (hw_nn _)]
              exact hw_le1 _
            · simp [hν]
        _ = μ₀.real E₀ᶜ := by rw [integral_indicator_const _ hE₀_meas.compl, smul_eq_mul, mul_one]
    have h_markov_μ₀ : μ₀.real E₀ᶜ ≤ lam / (M : ℝ) := by
      have hsub_E₀ : E₀ᶜ ⊆ {ν : LocallyFiniteMeasure ℝ |
          (M : ℝ) ≤ (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)} := by
        intro ν hν
        simp only [Set.mem_compl_iff, E₀, Set.mem_ofPred_eq, not_forall, not_lt] at hν
        obtain ⟨r, hr⟩ := hν
        have h1 : (M : ℝ) ≤ (Z₀ r ν : ℝ) := Nat.cast_le.mpr hr
        have hIoc_lt : (ν : Measure ℝ) (Set.Ioc (0 : ℝ) 1) < ∞ :=
          (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
        have h2 : (Z₀ r ν : ℝ) ≤ (ν : Measure ℝ).real (B r) := by
          dsimp only [Z₀]
          have hle_nn : (⌊((ν : Measure ℝ) (B r)).toNNReal⌋₊ : ℝ≥0) ≤
              ((ν : Measure ℝ) (B r)).toNNReal := Nat.floor_le zero_le
          have hle_r : (⌊((ν : Measure ℝ) (B r)).toNNReal⌋₊ : ℝ) ≤
              (((ν : Measure ℝ) (B r)).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hle_nn
          have hBr_ne : (ν : Measure ℝ) (B r) ≠ ∞ :=
            ((measure_mono (hB_sub r)).trans_lt hIoc_lt).ne
          rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hBr_ne, ← Measure.real_def] at hle_r
          exact hle_r
        have h3 : (ν : Measure ℝ).real (B r) ≤ (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) :=
          measureReal_mono (hB_sub r) hIoc_lt.ne
        exact h1.trans (h2.trans h3)
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
        hint_ioc (M : ℝ)
      rw [h_μ₀_exp_ioc] at hmk
      have hle1 : (M : ℝ) * μ₀.real E₀ᶜ ≤ (M : ℝ) * μ₀.real
          {ν : LocallyFiniteMeasure ℝ | (M : ℝ) ≤ (ν : Measure ℝ).real (Set.Ioc (0 : ℝ) 1)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub_E₀) (Nat.cast_nonneg M)
      rw [le_div_iff₀ (by positivity), mul_comm]; linarith
    exact h_compl_bound.trans h_markov_μ₀
  have h_exp_ioc := Metric.tendsto_nhds.mp (h_exp (u := (0 : ℝ)) (v := 1) le_rfl zero_lt_one le_rfl)
    1 zero_lt_one
  let ε₁ : ℝ := δ / (4 * ((L_fin.card : ℝ) + 1))
  have hε₁_pos : 0 < ε₁ := by
    have hcard_nn : (0 : ℝ) ≤ (L_fin.card : ℝ) := Nat.cast_nonneg _
    exact div_pos hδ (by linarith)
  have h_fidi_all : ∀ᶠ n in atTop, ∀ l ∈ L_fin,
      |P.real {ω | (∀ r : Fin m, (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} -
        p₀ l * Φy| < ε₁ := by
    rw [eventually_all_finset]
    intro l _
    exact Metric.tendsto_nhds.mp
      (h_fidi hB_meas hB_sub hB_fr hB_disj
        (fun n ω r ↦ h_nat n ω (by positivity)
          (by rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m)]; linarith)
          (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt r.2))
        l y)
      ε₁ hε₁_pos
  filter_upwards [h_exp_ioc, h_fidi_all] with n hn_exp hn_fidi
  rw [Real.dist_eq] at hn_exp ⊢
  have hn_ioc_le : ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P ≤ lam + 1 := by
    linarith [(abs_lt.mp hn_exp).2]
  have h_ind_abs : ∀ ω : Ω,
      |{z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)| ≤ 1 := fun ω ↦ by
    by_cases hω : U n ω ≤ y <;> simp [hω]
  have h_bdd_ind : ∀ {g₀ : Ω → ℝ}, Measurable g₀ → (∀ ω, 0 ≤ g₀ ω ∧ g₀ ω ≤ 1) →
      Integrable (fun ω ↦ g₀ ω * ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))) P :=
    fun hg₀ hb ↦ Integrable.of_bound
      (hg₀.mul ((measurable_const.indicator measurableSet_Iic).comp (hU n))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb ω).1]
        nlinarith [(hb ω).1, (hb ω).2, h_ind_abs ω,
          abs_nonneg ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))])
  have hint1 : Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) *
      ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))) P :=
    h_bdd_ind ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp (hξ n))
      fun _ ↦ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))⟩
  have hmeas_step : Measurable (fun ω ↦
      Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r))) :=
    Real.continuous_exp.measurable.comp
      ((Finset.measurable_fun_sum Finset.univ fun r _ ↦
        measurable_const.mul (((Measure.measurable_coe (hB_meas r)).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal)).neg)
  have hint2 : Integrable (fun ω ↦
      Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))) P :=
    h_bdd_ind hmeas_step fun _ ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hc_nn r) measureReal_nonneg))⟩
  have hn_step_err :
      |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) *
          ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P -
        ∫ ω, Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) *
          ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P| ≤
        ε₀ * (lam + 1) := by
    rw [← integral_sub hint1 hint2]
    calc |∫ ω, (Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) *
            ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) -
            Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) *
            ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))) ∂P|
        ≤ ∫ ω, |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) *
            ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) -
            Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) *
            ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, ε₀ * ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P := by
          refine integral_mono (hint1.sub hint2).norm
            ((h_int n (u := (0 : ℝ)) (v := 1) le_rfl zero_lt_one le_rfl).const_mul ε₀)
            fun ω ↦ ?_
          rw [← sub_mul, abs_mul]
          have hind_le1 := h_ind_abs ω
          have h1 : |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) -
              Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r))| ≤
              ε₀ * ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal := by
            calc |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) -
                    Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r))|
                ≤ |∫ x, f x ∂(ξ n ω : Measure ℝ) -
                    ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)| :=
                  habs_exp _ _ (integral_nonneg hf)
                    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hc_nn r) measureReal_nonneg)
              _ ≤ ε₀ * (ξ n ω : Measure ℝ).real (Set.Ioc (0 : ℝ) 1) :=
                  h_step_err (ξ n ω : Measure ℝ) (h_supp n ω)
              _ = ε₀ * ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal := rfl
          nlinarith [abs_nonneg (Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) -
              Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)))]
      _ = ε₀ * ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P := integral_const_mul _ _
      _ ≤ ε₀ * (lam + 1) := mul_le_mul_of_nonneg_left hn_ioc_le hε₀_pos.le
  let Zn : Fin m → Ω → ℕ := fun r ω ↦ ⌊((ξ n ω : Measure ℝ) (B r)).toNNReal⌋₊
  let En : Set Ω := {ω | ∀ r : Fin m, Zn r ω < M}
  have hZn_eq : ∀ (r : Fin m) (ω : Ω), ((Zn r ω : ℕ) : ℝ≥0∞) = (ξ n ω : Measure ℝ) (B r) := by
    intro r ω
    have hr_lt : (r.1 : ℝ) / (m : ℝ) < ((r.1 : ℝ) + 1) / (m : ℝ) := by
      rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m)]; linarith
    have hr_le : ((r.1 : ℝ) + 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt r.2
    obtain ⟨mr, hmr⟩ := h_nat n ω (by positivity) hr_lt hr_le
    dsimp only [Zn]; rw [hmr, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hZn_meas : ∀ r : Fin m, Measurable (Zn r) := fun r ↦
    ((Monotone.measurable (Nat.floor_mono : Monotone (Nat.floor : ℝ≥0 → ℕ))).comp
      ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe (hB_meas r)).comp
        (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n)))
  have hEn_meas : MeasurableSet En := by
    rw [show En = ⋂ r : Fin m, {ω | Zn r ω < M} by ext; simp [En]]
    exact MeasurableSet.iInter fun r ↦ (hZn_meas r) measurableSet_Iio
  have hn_trunc :
      |∫ ω, Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) *
          ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P -
        ∑ l ∈ L_fin, w l * P.real {ω | (∀ r : Fin m,
          (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y}| ≤
        (lam + 1) / (M : ℝ) := by
    have h_pt_w : ∀ ω : Ω,
        Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) = w (fun r ↦ Zn r ω) := by
      intro ω; dsimp only [w]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 1; conv_lhs => rw [Measure.real_def, ← hZn_eq r ω, ENNReal.toReal_natCast]
    simp_rw [h_pt_w]
    let g_n : Ω → ℝ := fun ω ↦
      w (fun r ↦ Zn r ω) * ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))
    have hg_n_meas : Measurable (fun ω ↦ w (fun r ↦ Zn r ω)) :=
      Finset.measurable_fun_prod Finset.univ fun r _ ↦
        Real.continuous_exp.measurable.comp ((measurable_const.mul
          (measurable_from_top.comp (hZn_meas r))).neg)
    have hg_n_int : Integrable g_n P :=
      h_bdd_ind hg_n_meas fun ω ↦ ⟨hw_nn _, hw_le1 _⟩
    have h_split : g_n = fun ω ↦ En.indicator g_n ω + Enᶜ.indicator g_n ω := by
      ext ω; exact (congrFun (Set.indicator_self_add_compl En g_n) ω).symm
    rw [show (fun ω ↦ w (fun r ↦ Zn r ω) *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))) = g_n from rfl,
      h_split, integral_add (hg_n_int.indicator hEn_meas) (hg_n_int.indicator hEn_meas.compl)]
    have h_En_eq : ∫ ω, En.indicator g_n ω ∂P =
        ∑ l ∈ L_fin, w l * P.real {ω | (∀ r : Fin m,
          (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} := by
      have hsm_cyl : ∀ l : Fin m → ℕ, MeasurableSet {ω' : Ω | (∀ r : Fin m,
          (ξ n ω' : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω' ≤ y} := fun l ↦ by
        rw [show {ω' : Ω | (∀ r : Fin m,
            (ξ n ω' : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω' ≤ y} =
            {ω' : Ω | ∀ r : Fin m, (ξ n ω' : Measure ℝ) (B r) = (l r : ℝ≥0∞)} ∩
            {ω' | U n ω' ≤ y} by ext; simp]
        exact (measurableSet_forall_apply_eq (hξ n) hB_meas (fun r ↦ (l r : ℝ≥0∞))).inter
          ((hU n) measurableSet_Iic)
      have h_decomp : ∀ ω : Ω, En.indicator g_n ω =
          ∑ l ∈ L_fin, {ω' : Ω | (∀ r : Fin m, (ξ n ω' : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧
            U n ω' ≤ y}.indicator (fun _ ↦ w l) ω := by
        intro ω
        by_cases hω : ω ∈ En ∧ U n ω ≤ y
        · rw [Set.indicator_of_mem hω.1]; dsimp only [g_n]
          rw [Set.indicator_of_mem hω.2, mul_one]
          let l₀ : Fin m → ℕ := fun r ↦ Zn r ω
          have hl₀_mem : l₀ ∈ L_fin :=
            Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_range.mpr (hω.1 r)
          rw [Finset.sum_eq_single l₀]
          · rw [Set.indicator_of_mem]
            exact ⟨fun r ↦ (hZn_eq r ω).symm, hω.2⟩
          · intro l _ hne; rw [Set.indicator_of_notMem]; rintro ⟨heq, _⟩
            apply hne; funext r; have h1 : (Zn r ω : ℝ≥0∞) = (l r : ℝ≥0∞) :=
              (hZn_eq r ω).trans (heq r)
            exact ((Nat.cast_inj (R := ℝ≥0∞)).mp h1).symm
          · intro hnot; exact absurd hl₀_mem hnot
        · have h_zero_lhs : En.indicator g_n ω = 0 := by
            by_cases hEn_ω : ω ∈ En
            · have hnotU : ¬ U n ω ≤ y := fun hU_ω ↦ hω ⟨hEn_ω, hU_ω⟩
              rw [Set.indicator_of_mem hEn_ω]; dsimp only [g_n]
              rw [Set.indicator_of_notMem hnotU, mul_zero]
            · exact Set.indicator_of_notMem hEn_ω _
          rw [h_zero_lhs]
          refine (Finset.sum_eq_zero fun l hl ↦ Set.indicator_of_notMem ?_ _).symm
          rintro ⟨heq, hU_ω⟩; apply hω; refine ⟨fun r ↦ ?_, hU_ω⟩
          have h1 : (Zn r ω : ℝ≥0∞) = (l r : ℝ≥0∞) := (hZn_eq r ω).trans (heq r)
          rw [(Nat.cast_inj (R := ℝ≥0∞)).mp h1]
          exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hl r)
      simp_rw [h_decomp]
      rw [integral_finset_sum' L_fin fun l _ ↦ (integrable_const (w l)).indicator (hsm_cyl l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_indicator_const _ (hsm_cyl l), smul_eq_mul, mul_comm]
    rw [h_En_eq, add_sub_cancel_left]
    have h_compl_bound : |∫ ω, Enᶜ.indicator g_n ω ∂P| ≤ P.real Enᶜ := by
      calc |∫ ω, Enᶜ.indicator g_n ω ∂P|
          ≤ ∫ ω, |Enᶜ.indicator g_n ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, Enᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            refine integral_mono (hg_n_int.indicator hEn_meas.compl).norm
              ((integrable_const (1 : ℝ)).indicator hEn_meas.compl) fun ω ↦ ?_
            by_cases hω : ω ∈ Enᶜ
            · simp only [hω, Set.indicator_of_mem, g_n, abs_mul,
                abs_of_nonneg (hw_nn _)]
              have h1 := hw_le1 (fun r ↦ Zn r ω); have h2 := h_ind_abs ω
              nlinarith [hw_nn (fun r ↦ Zn r ω),
                abs_nonneg ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω))]
            · simp [hω]
        _ = P.real Enᶜ := by rw [integral_indicator_const _ hEn_meas.compl, smul_eq_mul, mul_one]
    have h_markov_n : P.real Enᶜ ≤ (lam + 1) / (M : ℝ) := by
      have hsub_En : Enᶜ ⊆ {ω : Ω |
          (M : ℝ) ≤ ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal} := by
        intro ω hω
        simp only [Set.mem_compl_iff, En, Set.mem_ofPred_eq, not_forall, not_lt] at hω
        obtain ⟨r, hr⟩ := hω
        have h1 : (M : ℝ) ≤ (Zn r ω : ℝ) := Nat.cast_le.mpr hr
        have h2 : (Zn r ω : ℝ) = ((ξ n ω : Measure ℝ) (B r)).toReal := by
          rw [← ENNReal.toReal_natCast, hZn_eq r ω]
        have h3 : ((ξ n ω : Measure ℝ) (B r)).toReal ≤
            ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal :=
          measureReal_mono (hB_sub r)
            ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
        exact h1.trans (h2.trans_le h3)
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        (h_int n (u := (0 : ℝ)) (v := 1) le_rfl zero_lt_one le_rfl) (M : ℝ)
      have hle1 : (M : ℝ) * P.real Enᶜ ≤ (M : ℝ) * P.real
          {ω : Ω | (M : ℝ) ≤ ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub_En) (Nat.cast_nonneg M)
      rw [le_div_iff₀ (by positivity), mul_comm]; linarith
    exact h_compl_bound.trans h_markov_n
  have hn_fidi_sum :
      |∑ l ∈ L_fin, w l * P.real {ω | (∀ r : Fin m,
          (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} -
        (∑ l ∈ L_fin, w l * p₀ l) * Φy| ≤ δ / 4 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ l ∈ L_fin, (w l * P.real {ω | (∀ r : Fin m,
            (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} - w l * p₀ l * Φy)|
        ≤ ∑ l ∈ L_fin, |w l * P.real {ω | (∀ r : Fin m,
            (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} - w l * p₀ l * Φy| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ L_fin, δ / (4 * ((L_fin.card : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [show w l * P.real {ω | (∀ r : Fin m,
              (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} - w l * p₀ l * Φy =
              w l * (P.real {ω | (∀ r : Fin m,
                (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} - p₀ l * Φy) by ring,
            abs_mul, abs_of_nonneg (hw_nn l)]
          have h1 := (hn_fidi l hl).le
          nlinarith [hw_nn l, hw_le1 l,
            abs_nonneg (P.real {ω | (∀ r : Fin m,
              (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y} - p₀ l * Φy)]
      _ = (L_fin.card : ℝ) * (δ / (4 * ((L_fin.card : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ / 4 := by
          have hcard_nn : (0 : ℝ) ≤ (L_fin.card : ℝ) := Nat.cast_nonneg _
          have hden_pos : 0 < 4 * ((L_fin.card : ℝ) + 1) := by linarith
          rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith [hδ]
  have h_e1 : ε₀ * (lam + 1) ≤ δ / 4 := by
    dsimp only [ε₀, C_mass]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hδ, hlam]
  have h_e2 : (ε₀ * lam) * Φy ≤ δ / 4 := by
    have h_e2' : ε₀ * lam ≤ δ / 4 := by
      dsimp only [ε₀, C_mass]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hδ, hlam]
    nlinarith [mul_nonneg hε₀_pos.le hlam]
  have h_e3 : (lam / (M : ℝ)) * Φy < δ / 8 := by
    have h1 : lam / (M : ℝ) ≤ (lam + 1) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
    nlinarith [div_nonneg hlam (Nat.cast_nonneg (α := ℝ) M)]
  let I_n := ∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure ℝ)) *
    ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P
  let I_n_step := ∫ ω, Real.exp (- ∑ r : Fin m, c r * (ξ n ω : Measure ℝ).real (B r)) *
    ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P
  let S_n := ∑ l ∈ L_fin, w l * P.real {ω | (∀ r : Fin m,
    (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y}
  let S_0 := ∑ l ∈ L_fin, w l * p₀ l
  let I_0_step := ∫ ν : LocallyFiniteMeasure ℝ,
    Real.exp (- ∑ r : Fin m, c r * (ν : Measure ℝ).real (B r)) ∂μ₀
  let I_0 := ∫ ν : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(ν : Measure ℝ)) ∂μ₀
  have htri : |I_n - I_0 * Φy| ≤
      |I_n - I_n_step| + |I_n_step - S_n| + |S_n - S_0 * Φy| +
      |S_0 - I_0_step| * Φy + |I_0_step - I_0| * Φy := by
    have h4 : |S_0 * Φy - I_0 * Φy| ≤ (|S_0 - I_0_step| + |I_0_step - I_0|) * Φy := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hΦy_nn]
      exact mul_le_mul_of_nonneg_right (abs_sub_le S_0 I_0_step I_0) hΦy_nn
    linarith [abs_sub_le I_n I_n_step (I_0 * Φy), abs_sub_le I_n_step S_n (I_0 * Φy),
      abs_sub_le S_n (S_0 * Φy) (I_0 * Φy)]
  have hS0_diff : |S_0 - I_0_step| ≤ lam / (M : ℝ) := by rw [abs_sub_comm]; exact h_μ₀_trunc
  have hI0_diff : |I_0_step - I_0| ≤ ε₀ * lam := by
    rw [abs_sub_comm]; exact h_μ₀_step_err
  have hS0_mul : |S_0 - I_0_step| * Φy ≤ (lam / (M : ℝ)) * Φy :=
    mul_le_mul_of_nonneg_right hS0_diff hΦy_nn
  have hI0_mul : |I_0_step - I_0| * Φy ≤ (ε₀ * lam) * Φy :=
    mul_le_mul_of_nonneg_right hI0_diff hΦy_nn
  change |I_n - I_0 * Φy| < δ
  linarith [hn_step_err, hn_trunc, hn_fidi_sum, hM_tail, h_e1, h_e2, h_e3, htri, hS0_mul, hI0_mul]

/-- Joint weak convergence of `(ξ_n, U_n)` in `ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ)` to
`(poissonIntervalLaw lam).prod (gaussianReal 0 1).toProbabilityMeasure`. -/
theorem tendsto_prod_poissonIntervalLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → LocallyFiniteMeasure ℝ} {U : ℕ → Ω → ℝ}
    (hξ : ∀ n : ℕ, Measurable (ξ n)) (hU : ∀ n : ℕ, Measurable (U n))
    (h_supp : ∀ (n : ℕ) (ω : Ω), ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0)
    (h_nat : ∀ (n : ℕ) (ω : Ω) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      ∃ m : ℕ, (ξ n ω : Measure ℝ) (Set.Ioc u v) = (m : ℝ≥0∞))
    (h_int : ∀ (n : ℕ) {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Integrable (fun ω ↦ ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal) P)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (h_exp : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal ∂P)
        atTop (𝓝 ((v - u) * lam)))
    (h_exp_sum : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 → ∀ y : ℝ,
      Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P)
        atTop (𝓝 ((v - u) * lam * cdf (gaussianReal 0 1) y)))
    (h_avoid_sum : ∀ {k : ℕ} (_ : 1 ≤ k) {a_int b_int : Fin k → ℝ},
      0 ≤ a_int ⟨0, by omega⟩ → (∀ r : Fin k, a_int r < b_int r) →
      (∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩) →
      b_int ⟨k - 1, by omega⟩ ≤ 1 → ∀ y : ℝ,
      Tendsto (fun n : ℕ ↦
        P.real {ω | (∀ r : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_int r) (b_int r)) = 0) ∧
          U n ω ≤ y})
        atTop
        (𝓝 (Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam) * cdf (gaussianReal 0 1) y)))
    (hU_clt : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ P.real {ω | U n ω ≤ y})
      atTop (𝓝 (cdf (gaussianReal 0 1) y))) :
    Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, inferInstance⟩ (fun ω ↦ (ξ n ω, U n ω)))
      atTop (𝓝 ((poissonIntervalLaw lam).prod (gaussianReal 0 1).toProbabilityMeasure)) := by
  let P₀ : ProbabilityMeasure (LocallyFiniteMeasure ℝ) := poissonIntervalLaw lam
  let Φ₀ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  let μ_joint : ℕ → ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ) :=
    fun n ↦ ProbabilityMeasure.map ⟨P, inferInstance⟩ (fun ω ↦ (ξ n ω, U n ω))
  have h_avoid : ∀ {k : ℕ} (_ : 1 ≤ k) {a_int b_int : Fin k → ℝ},
      0 ≤ a_int ⟨0, by omega⟩ → (∀ r : Fin k, a_int r < b_int r) →
      (∀ (r : Fin k) (hr : r.1 + 1 < k), b_int r ≤ a_int ⟨r.1 + 1, hr⟩) →
      b_int ⟨k - 1, by omega⟩ ≤ 1 →
      Tendsto (fun n : ℕ ↦
        P.real {ω | ∀ r : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_int r) (b_int r)) = 0})
        atTop (𝓝 (Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam))) := by
    intro k hk a_int b_int ha0 hab hdisj hb1
    rw [Metric.tendsto_nhds]; intro ε hε
    let c₀ : ℝ := Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam)
    have hc₀_pos : 0 < c₀ := Real.exp_pos _
    have hc₀_le1 : c₀ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hab r).le) hlam))
    have hΦ_top : Tendsto (fun m : ℕ ↦ cdf (gaussianReal 0 1) (m : ℝ)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop (gaussianReal 0 1)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨M, hM⟩ := (hΦ_top.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 4 < 1))).exists
    filter_upwards [Metric.tendsto_nhds.mp (h_avoid_sum hk ha0 hab hdisj hb1 (M : ℝ))
      (ε / 4) (by positivity),
      Metric.tendsto_nhds.mp (hU_clt (M : ℝ)) (ε / 4) (by positivity)] with n hn1 hn2
    rw [Real.dist_eq] at hn1 hn2 ⊢
    let E_av : Set Ω := {ω | ∀ r : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_int r) (b_int r)) = 0}
    let E_le : Set Ω := {ω | U n ω ≤ (M : ℝ)}
    have hEav_meas : MeasurableSet E_av :=
      measurableSet_forall_apply_eq (hξ n) (fun _ ↦ measurableSet_Ioc) (fun _ ↦ 0)
    have hEle_meas : MeasurableSet E_le := (hU n) measurableSet_Iic
    have hsplit : P.real E_av = P.real (E_av ∩ E_le) + P.real (E_av ∩ E_leᶜ) := by
      rw [← measureReal_union
        (Set.disjoint_left.mpr fun _ (ha : _ ∈ E_av ∩ E_le) (hb : _ ∈ E_av ∩ E_leᶜ) ↦ hb.2 ha.2)
        (hEav_meas.inter hEle_meas.compl) (measure_ne_top P _) (measure_ne_top P _),
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hcompl_le : P.real (E_av ∩ E_leᶜ) ≤ 1 - P.real E_le := by
      rw [← probReal_compl_eq_one_sub hEle_meas]; exact measureReal_mono Set.inter_subset_right
    have h_abs1 := abs_lt.mp hn1
    have h_abs2 := abs_lt.mp hn2
    change -(ε / 4) < P.real (E_av ∩ E_le) - c₀ * cdf (gaussianReal 0 1) (M : ℝ) ∧
      P.real (E_av ∩ E_le) - c₀ * cdf (gaussianReal 0 1) (M : ℝ) < ε / 4 at h_abs1
    change -(ε / 4) < P.real E_le - cdf (gaussianReal 0 1) (M : ℝ) ∧
      P.real E_le - cdf (gaussianReal 0 1) (M : ℝ) < ε / 4 at h_abs2
    have h1' : c₀ - c₀ * (ε / 4) ≤ c₀ * cdf (gaussianReal 0 1) (M : ℝ) := by nlinarith [hc₀_pos]
    have h3' : c₀ * (ε / 4) ≤ ε / 4 := by nlinarith [hc₀_le1]
    have h4' : c₀ * cdf (gaussianReal 0 1) (M : ℝ) ≤ c₀ := by
      nlinarith [cdf_le_one (gaussianReal 0 1) (M : ℝ), hc₀_pos]
    have h5 : 1 - cdf (gaussianReal 0 1) (M : ℝ) < ε / 4 := by linarith
    have h6 : 0 ≤ P.real (E_av ∩ E_leᶜ) := measureReal_nonneg
    rw [abs_lt]; exact ⟨by linarith [h_abs1.1], by linarith [h_abs1.2, h_abs2.1]⟩
  have hξ_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, inferInstance⟩ (ξ n))
      atTop (𝓝 P₀) :=
    tendsto_poissonIntervalLaw_of_interval_avoidance hξ h_supp h_nat h_int hlam h_exp h_avoid
  have hU_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, inferInstance⟩ (U n))
      atTop (𝓝 Φ₀) := by
    have : NullSingletonClass (Φ₀ : Measure ℝ) := nullSingletonClass_gaussianReal one_ne_zero
    refine (ProbabilityMeasure.tendsto_iff_tendsto_kolmogorovCdfDist (l := atTop)).mpr ?_
    have h_pt : ∀ y : ℝ, Tendsto
        (fun n ↦ cdf ((ProbabilityMeasure.map ⟨P, inferInstance⟩ (U n) :
          ProbabilityMeasure ℝ) : Measure ℝ) y)
        atTop (𝓝 (cdf (Φ₀ : Measure ℝ) y)) := fun y ↦ by
      have h_lhs : ∀ n : ℕ, cdf ((ProbabilityMeasure.map ⟨P, inferInstance⟩ (U n) :
          ProbabilityMeasure ℝ) : Measure ℝ) y = P.real {ω | U n ω ≤ y} := fun n ↦ by
        rw [cdf_eq_real,
          ProbabilityMeasure.toMeasure_map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω),
          Measure.real_def, Measure.map_apply (hU n) measurableSet_Iic, ← Measure.real_def]; rfl
      simp_rw [h_lhs]; exact hU_clt y
    exact tendsto_kolmogorovCdfDist_of_pointwise
      (Eventually.of_forall fun n ↦ monotone_cdf _)
      (Eventually.of_forall fun n y ↦ (isCdf_cdf _).mem_Icc y)
      (monotone_cdf _) (Measure.continuous_cdf_of_noAtoms _)
      (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) h_pt
  have h_fst_n : ∀ n : ℕ, (μ_joint n).map Prod.fst =
      ProbabilityMeasure.map ⟨P, inferInstance⟩ (ξ n) := fun n ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map (μ_joint n),
      ProbabilityMeasure.toMeasure_map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω),
      ProbabilityMeasure.toMeasure_map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω),
      Measure.map_map measurable_fst ((hξ n).prodMk (hU n))]; rfl
  have h_snd_n : ∀ n : ℕ, (μ_joint n).map Prod.snd =
      ProbabilityMeasure.map ⟨P, inferInstance⟩ (U n) := fun n ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map (μ_joint n),
      ProbabilityMeasure.toMeasure_map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω),
      ProbabilityMeasure.toMeasure_map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω),
      Measure.map_map measurable_snd ((hξ n).prodMk (hU n))]; rfl
  have hTight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (μ_joint n : Measure (LocallyFiniteMeasure ℝ × ℝ))) := by
    refine isTightMeasureSet_prod_locallyFinite_real ?_ ?_
    · have h_exp_ioc :
          Tendsto (fun n : ℕ ↦ ∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P)
            atTop (𝓝 lam) := by
        simpa only [sub_zero, one_mul] using h_exp (u := (0 : ℝ)) (v := 1) le_rfl zero_lt_one le_rfl
      refine (isTightMeasureSet_range_of_supp_of_tendsto_exp hξ h_supp
        (fun n ↦ h_int n (u := (0 : ℝ)) (v := 1) le_rfl zero_lt_one le_rfl) hlam
        h_exp_ioc).subset ?_
      rintro _ ⟨n, rfl⟩; exact ⟨n, (congrArg ProbabilityMeasure.toMeasure (h_fst_n n)).symm⟩
    · refine (isTightMeasureSet_range_of_tendsto hU_lim).subset ?_
      rintro _ ⟨n, rfl⟩; exact ⟨n, (congrArg ProbabilityMeasure.toMeasure (h_snd_n n)).symm⟩
  have h_fidi_Ioc : ∀ {m : ℕ} {B : Fin m → Set ℝ} (hB_meas : ∀ r : Fin m, MeasurableSet (B r))
      (hB_sub : ∀ r : Fin m, B r ⊆ Set.Ioc (0 : ℝ) 1)
      (hB_fr : ∀ r : Fin m, volume (frontier (B r)) = 0)
      (hB_disj : Pairwise (Disjoint on B))
      (hB_nat : ∀ (n : ℕ) (ω : Ω) (r : Fin m), ∃ c : ℕ, (ξ n ω : Measure ℝ) (B r) = (c : ℝ≥0∞))
      (l : Fin m → ℕ) (y : ℝ),
      Tendsto (fun n : ℕ ↦
        P.real {ω | (∀ r : Fin m, (ξ n ω : Measure ℝ) (B r) = (l r : ℝ≥0∞)) ∧ U n ω ≤ y})
        atTop
        (𝓝 ((∏ r : Fin m,
          Real.exp (-((volume.real (B r)) * lam)) *
            ((volume.real (B r)) * lam) ^ (l r) / ((l r)! : ℝ)) *
          cdf (gaussianReal 0 1) y)) := by
    intro m B hB_meas hB_sub hB_fr hB_disj hB_nat l y
    have hΦ_pos : 0 < cdf (gaussianReal 0 1) y := cdf_gaussianReal_pos 0 (hv := one_ne_zero) y
    obtain ⟨N₀, hN₀⟩ := ((hU_clt y).eventually (Ioi_mem_nhds hΦ_pos)).exists_forall_of_atTop
    let Q : ℕ → Measure Ω := fun n ↦
      if hn : N₀ ≤ n then
        (ENNReal.ofReal (P.real {ω | U n ω ≤ y}))⁻¹ • P.restrict {ω | U n ω ≤ y}
      else P
    have hQ_prob : ∀ n : ℕ, IsProbabilityMeasure (Q n) := fun n ↦ by
      dsimp only [Q]; split_ifs with hn
      · constructor; have hp_pos : 0 < P.real {ω | U n ω ≤ y} := hN₀ n hn
        rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top P _),
          ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hp_pos).1.ne' (measure_ne_top P _)]
      · infer_instance
    have hQ_real : ∀ (n : ℕ) (hn : N₀ ≤ n) {E : Set Ω} (hE : MeasurableSet E),
        (Q n).real E = P.real (E ∩ {ω | U n ω ≤ y}) / P.real {ω | U n ω ≤ y} := fun n hn E hE ↦ by
      simp only [Q, hn, ↓reduceDIte, Measure.real_def, smul_apply,
        Measure.restrict_apply hE, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        div_eq_inv_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have hQ_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨Q n, hQ_prob n⟩ (ξ n))
        atTop (𝓝 (poissonIntervalLaw lam)) := by
      refine tendsto_poissonIntervalLaw_of_interval_avoidance hξ h_supp h_nat ?_ hlam ?_ ?_
      · intro n u v hu huv hv1; dsimp only [Q]; split_ifs with hn
        · refine ((h_int n (u := (0 : ℝ)) (v := 1) le_rfl zero_lt_one le_rfl).mono'
            (((Measure.measurable_coe measurableSet_Ioc).comp
              (LocallyFiniteMeasure.measurable_toMeasure.comp
                (hξ n))).ennreal_toReal.aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ ?_)).restrict.smul_measure
              (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hN₀ n hn)).ne')
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          have hIoc_lt : (ξ n ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1) < ∞ :=
            (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
          exact measureReal_mono (Set.Ioc_subset_Ioc hu hv1) hIoc_lt.ne
        · exact h_int n hu huv hv1
      · intro u v hu huv hv1
        have h_lim_div : Tendsto (fun n : ℕ ↦
            (∫ ω, ((ξ n ω : Measure ℝ) (Set.Ioc u v)).toReal *
              ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) (U n ω)) ∂P) /
              P.real {ω | U n ω ≤ y}) atTop (𝓝 ((v - u) * lam)) := by
          have h1 := (h_exp_sum hu huv hv1 y).div (hU_clt y) hΦ_pos.ne'
          rwa [mul_div_cancel_right₀ _ hΦ_pos.ne'] at h1
        refine h_lim_div.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with n hn
        simp only [Q, hn, ↓reduceDIte, integral_smul_measure, ENNReal.toReal_inv, div_eq_inv_mul,
          ENNReal.toReal_ofReal (hN₀ n hn).le]; congr 1
        have hUy_meas : MeasurableSet {ω | U n ω ≤ y} := (hU n) measurableSet_Iic
        rw [← integral_indicator hUy_meas]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); by_cases hω : U n ω ≤ y <;> simp [hω]
      · intro k hk a_int b_int ha0 hab hdisj hb1
        have h_lim_div : Tendsto (fun n : ℕ ↦
            P.real {ω | (∀ r : Fin k, (ξ n ω : Measure ℝ) (Set.Ioc (a_int r) (b_int r)) = 0) ∧
              U n ω ≤ y} / P.real {ω | U n ω ≤ y})
            atTop (𝓝 (Real.exp (-∑ r : Fin k, (b_int r - a_int r) * lam))) := by
          have h1 := (h_avoid_sum hk ha0 hab hdisj hb1 y).div (hU_clt y) hΦ_pos.ne'
          rwa [mul_div_cancel_right₀ _ hΦ_pos.ne'] at h1
        refine h_lim_div.congr' ?_; filter_upwards [eventually_ge_atTop N₀] with n hn
        rw [hQ_real n hn (measurableSet_forall_apply_eq (hξ n) (fun _ ↦ measurableSet_Ioc)
          (fun _ ↦ 0))]; rfl
    have hQ_fidi := tendsto_probReal_forall_apply_eq_seq (P := Q)
      hξ hlam hQ_lim hB_meas hB_sub hB_fr hB_disj hB_nat l
    refine (hQ_fidi.mul (hU_clt y)).congr' ?_; filter_upwards [eventually_ge_atTop N₀] with n hn
    rw [hQ_real n hn (measurableSet_forall_apply_eq (hξ n) hB_meas (fun r ↦ (l r : ℝ≥0∞))),
      div_mul_cancel₀ _ (hN₀ n hn).ne']; rfl
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight ?_
  intro ψ ν hψ_mono hψ_lim
  have hν_snd : ν.map Prod.snd = Φ₀ := by
    refine tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
        hψ_lim measurable_snd (ae_of_all _ fun _ ↦ continuous_snd.continuousAt)) ?_
    exact (hU_lim.comp hψ_mono.tendsto_atTop).congr fun k ↦ (h_snd_n (ψ k)).symm
  have h_lap_Iic : ∀ (f : C_c(ℝ, ℝ)) (_ : ∀ x, 0 ≤ f x) (y : ℝ),
      ∫ p : LocallyFiniteMeasure ℝ × ℝ, Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)) *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) p.2)
        ∂(ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) =
      (∫ μ : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(μ : Measure ℝ))
        ∂(P₀ : Measure (LocallyFiniteMeasure ℝ))) * (Φ₀ : Measure ℝ).real (Set.Iic y) := by
    intro f hf y
    let g : LocallyFiniteMeasure ℝ × ℝ → ℝ := fun p ↦
      Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)) *
        ({z : ℝ | z ≤ y}.indicator (fun _ ↦ (1 : ℝ)) p.2)
    have hg_meas : Measurable g :=
      ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Iic).comp measurable_snd)
    have hg_cont : ∀ᵐ p ∂(ν : Measure (LocallyFiniteMeasure ℝ × ℝ)), ContinuousAt g p := by
      have hsub : {p : LocallyFiniteMeasure ℝ × ℝ | ¬ ContinuousAt g p} ⊆ Prod.snd ⁻¹' {y} :=
        Set.ofPred_subset.mpr fun p (hp : ¬ ContinuousAt g p) ↦ by
          by_contra hpy; apply hp; change p.2 ≠ y at hpy
          rcases lt_or_gt_of_ne hpy with hlt | hgt
          · refine ((LocallyFiniteMeasure.continuous_exp_neg_integral f).comp
                continuous_fst).continuousAt.congr ?_
            filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
              ⟨Set.mem_univ p.1, hlt⟩] with q hq
            dsimp only [g]; rw [Set.indicator_of_mem (le_of_lt hq.2), mul_one]; rfl
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
              ⟨Set.mem_univ p.1, hgt⟩] with q hq
            dsimp only [g]; rw [Set.indicator_of_notMem (not_le.mpr hq.2), mul_zero]
      have hnull_y : (ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) (Prod.snd ⁻¹' {y}) = 0 := by
        have : NullSingletonClass (Φ₀ : Measure ℝ) := nullSingletonClass_gaussianReal one_ne_zero
        rw [← Measure.map_apply measurable_snd (measurableSet_singleton y),
          ← ProbabilityMeasure.toMeasure_map ν, hν_snd]
        exact measure_singleton y
      rw [ae_iff]; exact measure_mono_null hsub hnull_y
    have hmap_g : Tendsto (fun k ↦ (μ_joint (ψ k)).map g) atTop (𝓝 (ν.map g)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
        hψ_lim hg_meas hg_cont
    let χ : BoundedContinuousFunction ℝ ℝ := ⟨⟨fun t ↦ max (-1) (min 1 t),
      continuous_const.max (continuous_const.min continuous_id)⟩, 2, fun s t ↦ by
        dsimp only [ContinuousMap.coe_mk]
        exact abs_le.mpr
          ⟨by linarith [le_max_left (-1 : ℝ) (min 1 s),
            max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 t)],
           by linarith [le_max_left (-1 : ℝ) (min 1 t),
            max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 s)]⟩⟩
    have hχ_eq : ∀ p : LocallyFiniteMeasure ℝ × ℝ, χ (g p) = g p := fun p ↦ by
      have h2 : Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
      have h3 : -1 ≤ g p ∧ g p ≤ 1 := by
        dsimp only [g]; by_cases hp2 : p.2 ≤ y
        · rw [Set.indicator_of_mem hp2, mul_one]
          exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (Real.exp_nonneg _), h2⟩
        · rw [Set.indicator_of_notMem hp2, mul_zero]; exact ⟨by norm_num, by norm_num⟩
      change max (-1) (min 1 (g p)) = g p; rw [min_eq_right h3.2, max_eq_right h3.1]
    have hlim1 : Tendsto (fun k ↦ ∫ p, g p ∂(μ_joint (ψ k) : Measure _))
        atTop (𝓝 (∫ p, g p ∂(ν : Measure _))) := by
      have hint_χ : ∀ γ : ProbabilityMeasure (LocallyFiniteMeasure ℝ × ℝ),
          ∫ t, χ t ∂(γ.map g : Measure ℝ) = ∫ p, g p ∂(γ : Measure _) := fun γ ↦ by
        rw [ProbabilityMeasure.toMeasure_map γ,
          integral_map hg_meas.aemeasurable χ.continuous.aestronglyMeasurable]; simp_rw [hχ_eq]
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap_g) χ
      rw [hint_χ ν] at h; exact h.congr fun k ↦ hint_χ (μ_joint (ψ k))
    have hlim2 : Tendsto (fun k ↦ ∫ p, g p ∂(μ_joint (ψ k) : Measure _)) atTop
        (𝓝 ((∫ μ : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(μ : Measure ℝ))
          ∂(P₀ : Measure (LocallyFiniteMeasure ℝ))) * (Φ₀ : Measure ℝ).real (Set.Iic y))) := by
      have h_br := (tendsto_laplace_indicator_le_of_tendsto_poissonIntervalLaw
        hξ hU h_supp h_nat h_int hlam h_exp h_fidi_Ioc f hf y).comp hψ_mono.tendsto_atTop
      rw [cdf_eq_real] at h_br; refine h_br.congr fun k ↦ ?_
      dsimp only [μ_joint, Function.comp_apply]
      rw [ProbabilityMeasure.toMeasure_map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω),
        integral_map ((hξ (ψ k)).prodMk (hU (ψ k))).aemeasurable hg_meas.aestronglyMeasurable]; rfl
    exact tendsto_nhds_unique hlim1 hlim2
  have h_lap_meas : ∀ (f : C_c(ℝ, ℝ)) (_ : ∀ x, 0 ≤ f x) {B : Set ℝ} (_ : MeasurableSet B),
      ∫ p : LocallyFiniteMeasure ℝ × ℝ, Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)) *
        (B.indicator (fun _ ↦ (1 : ℝ)) p.2)
        ∂(ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) =
      (∫ μ : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(μ : Measure ℝ))
        ∂(P₀ : Measure (LocallyFiniteMeasure ℝ))) * (Φ₀ : Measure ℝ).real B := by
    intro f hf B hB
    let w_f : LocallyFiniteMeasure ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)))
    let m₁ : Measure ℝ := ((ν : Measure (LocallyFiniteMeasure ℝ × ℝ)).withDensity w_f).map Prod.snd
    let c_f : ℝ := ∫ μ : LocallyFiniteMeasure ℝ, Real.exp (- ∫ x, f x ∂(μ : Measure ℝ))
      ∂(P₀ : Measure (LocallyFiniteMeasure ℝ))
    have hcf_nn : 0 ≤ c_f := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    let m₂ : Measure ℝ := (ENNReal.ofReal c_f) • (Φ₀ : Measure ℝ)
    have hm₁_fin : IsFiniteMeasure m₁ :=
      let _ : IsFiniteMeasure ((ν : Measure (LocallyFiniteMeasure ℝ × ℝ)).withDensity w_f) :=
        ⟨by
          rw [withDensity_apply w_f MeasurableSet.univ, setLIntegral_univ]
          exact (lintegral_mono fun p ↦ ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (integral_nonneg hf)))).trans_lt (by simp)⟩
      Measure.isFiniteMeasure_map _ Prod.snd
    have hm₂_fin : IsFiniteMeasure m₂ := ⟨by simp [m₂]⟩
    have hm₁_real : ∀ {S : Set ℝ}, MeasurableSet S →
        m₁.real S = ∫ p : LocallyFiniteMeasure ℝ × ℝ, Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)) *
          (S.indicator (fun _ ↦ (1 : ℝ)) p.2)
          ∂(ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) := by
      intro S hS
      rw [Measure.real_def, Measure.map_apply measurable_snd hS,
        withDensity_apply w_f (measurable_snd hS),
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun p ↦ mul_nonneg (Real.exp_pos _).le
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp measurable_fst).mul
            ((measurable_const.indicator hS).comp measurable_snd)).aestronglyMeasurable,
        ← lintegral_indicator (measurable_snd hS)]
      congr 1; refine lintegral_congr fun p ↦ ?_; by_cases hp : p.2 ∈ S <;> simp [w_f, hp]
    have hm₂_real : ∀ {S : Set ℝ}, m₂.real S = c_f * (Φ₀ : Measure ℝ).real S := fun {S} ↦ by
      rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hcf_nn, ← Measure.real_def]
    have hm_eq : m₁ = m₂ := by
      refine Measure.ext_of_Iic m₁ m₂ fun y ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top m₁ (Set.Iic y)),
        ← ENNReal.ofReal_toReal (measure_ne_top m₂ (Set.Iic y)),
        ← Measure.real_def, ← Measure.real_def, hm₁_real measurableSet_Iic, hm₂_real]
      exact congrArg ENNReal.ofReal (h_lap_Iic f hf y)
    rw [← hm₁_real hB, hm_eq, hm₂_real]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_prod]; symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := (Φ₀ : Measure ℝ)) (s := B)) with hB0 | hBpos
  · have hΦB : (Φ₀ : Measure ℝ) B = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Φ₀ : Measure ℝ) B), ← Measure.real_def,
        ← hB0, ENNReal.ofReal_zero]
    have hνB : (ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) (Prod.snd ⁻¹' B) = 0 := by
      rw [← Measure.map_apply measurable_snd hB, ← ProbabilityMeasure.toMeasure_map ν, hν_snd, hΦB]
    rw [measure_mono_null (Set.prod_subset_preimage_snd A B) hνB, hΦB, mul_zero]
  · let cB : ℝ := (Φ₀ : Measure ℝ).real B
    have hΦB : (Φ₀ : Measure ℝ) B = ENNReal.ofReal cB := by
      dsimp only [cB]; rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hcB_ne : ENNReal.ofReal cB ≠ 0 := (ENNReal.ofReal_pos.mpr hBpos).ne'
    let ν_B : Measure (LocallyFiniteMeasure ℝ × ℝ) :=
      (ENNReal.ofReal cB)⁻¹ • (ν : Measure (LocallyFiniteMeasure ℝ × ℝ)).restrict (Prod.snd ⁻¹' B)
    have hνB_prob : IsProbabilityMeasure ν_B := ⟨by
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ← Measure.map_apply measurable_snd hB, ← ProbabilityMeasure.toMeasure_map ν, hν_snd,
        hΦB, ENNReal.inv_mul_cancel hcB_ne ENNReal.ofReal_ne_top]⟩
    have hlap_eq :
        (ProbabilityMeasure.map ⟨ν_B, hνB_prob⟩ Prod.fst :
          ProbabilityMeasure (LocallyFiniteMeasure ℝ)) =
        ProbabilityMeasure.map ⟨(P₀ : Measure (LocallyFiniteMeasure ℝ)), inferInstance⟩ id := by
      refine (ProbabilityTheory.probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
        measurable_fst measurable_id).mpr fun f hf ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hBpos.le,
        ← integral_indicator (measurable_snd hB)]
      have h_ind_eq : ∀ p : LocallyFiniteMeasure ℝ × ℝ, (Prod.snd ⁻¹' B).indicator
            (fun q : LocallyFiniteMeasure ℝ × ℝ ↦ Real.exp (- ∫ x, f x ∂(q.1 : Measure ℝ))) p =
          Real.exp (- ∫ x, f x ∂(p.1 : Measure ℝ)) * (B.indicator (fun _ ↦ (1 : ℝ)) p.2) :=
        fun p ↦ by by_cases hp : p.2 ∈ B <;> simp [hp]
      simp_rw [h_ind_eq]
      rw [h_lap_meas f hf hB, smul_eq_mul, mul_comm _ cB, inv_mul_cancel_left₀ hBpos.ne']; rfl
    have hmap_eq : ν_B.map Prod.fst = (P₀ : Measure (LocallyFiniteMeasure ℝ)) := by
      have h1 := congrArg ProbabilityMeasure.toMeasure hlap_eq
      rwa [ProbabilityMeasure.toMeasure_map
          (⟨(P₀ : Measure (LocallyFiniteMeasure ℝ)), inferInstance⟩ :
            ProbabilityMeasure (LocallyFiniteMeasure ℝ)), Measure.map_id] at h1
    have hA_eq := congrFun (congrArg (⇑) hmap_eq) A
    rw [Measure.map_apply measurable_fst hA, smul_apply,
      Measure.restrict_apply (measurable_fst hA), smul_eq_mul,
      show (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) = A ×ˢ B by ext p; simp] at hA_eq
    rw [← one_mul ((ν : Measure (LocallyFiniteMeasure ℝ × ℝ)) (A ×ˢ B)),
      ← ENNReal.mul_inv_cancel hcB_ne ENNReal.ofReal_ne_top, mul_assoc, hA_eq, hΦB, mul_comm]

end Papers.arxiv_2312_09499
