module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.ModelAssumptions

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral Tail Limits and Conditional Extremal Functional for Fixed `m`

Formalizes the weighted finite-maximum spectral limit (`lem_fixedy`, Appendix B, Lemma 10),
the conditional extremal index functional `η_{R^m}((y_v))` (`etaField`), and the fixed-neighborhood
conditional cluster exceedance limit (`tendsto_sum_fieldMaxGt_cube` and
`lem_extremalIndexGivenYFixedM`, Appendix B, Lemma 11) of Stehr & Rønn-Nielsen
(`arXiv:2301.10113v1`).
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Nonnegative Finset Maximum and Spectral Sphere Extension -/

section SpectralTerms

/-- Positive-part maximum `(max_{v ∈ S} f v)_+`, equal to `0` when `S = ∅`. -/
def nonnegFinsetMax {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  if hS : S.Nonempty then max (S.sup' hS f) 0 else 0

lemma nonnegFinsetMax_def {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    nonnegFinsetMax S f = if hS : S.Nonempty then max (S.sup' hS f) 0 else 0 := by rfl

@[simp] lemma nonnegFinsetMax_empty {ι : Type*} (f : ι → ℝ) : nonnegFinsetMax ∅ f = 0 := by
  simp [nonnegFinsetMax_def]

lemma nonnegFinsetMax_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    0 ≤ nonnegFinsetMax S f := by
  dsimp [nonnegFinsetMax]; split_ifs; exacts [le_max_right _ _, le_rfl]

lemma nonnegFinsetMax_le_iff {ι : Type*} {S : Finset ι} {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    nonnegFinsetMax S f ≤ c ↔ ∀ v ∈ S, f v ≤ c := by
  dsimp [nonnegFinsetMax]; split_ifs with hS
  · simp [Finset.sup'_le_iff, hc]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, hc]

lemma nonnegFinsetMax_mono {ι : Type*} {S T : Finset ι} (hST : S ⊆ T) (f : ι → ℝ) :
    nonnegFinsetMax S f ≤ nonnegFinsetMax T f :=
  (nonnegFinsetMax_le_iff (nonnegFinsetMax_nonneg T f)).mpr fun v hv ↦ by
    dsimp [nonnegFinsetMax]; rw [dite_eq_left ⟨v, hST hv⟩]
    exact (Finset.le_sup' f (hST hv)).trans (le_max_left _ _)

lemma nonnegFinsetMax_insert {ι : Type*} [DecidableEq ι] (v₀ : ι) (S : Finset ι) (f : ι → ℝ) :
    nonnegFinsetMax (insert v₀ S) f = max (max (f v₀) 0) (nonnegFinsetMax S f) := by
  dsimp [nonnegFinsetMax]; rw [dite_eq_left (Finset.insert_nonempty v₀ S)]
  by_cases hS : S.Nonempty
  · rw [dite_eq_left hS, Finset.sup'_insert (H := hS)]; ac_rfl
  · rw [dite_eq_right hS, Finset.not_nonempty_iff_eq_empty.mp hS]; simp

lemma abs_nonnegFinsetMax_sub_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    |nonnegFinsetMax S f - nonnegFinsetMax S g| ≤ ∑ v ∈ S, |f v - g v| := by
  have hhalf (u w : ι → ℝ) :
      nonnegFinsetMax S u ≤ nonnegFinsetMax S w + ∑ v ∈ S, |u v - w v| :=
    (nonnegFinsetMax_le_iff (add_nonneg (nonnegFinsetMax_nonneg S w)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).mpr fun v hv ↦ by
      have hw : w v ≤ nonnegFinsetMax S w := by
        dsimp [nonnegFinsetMax]; rw [dite_eq_left ⟨v, hv⟩]
        exact (Finset.le_sup' w hv).trans (le_max_left _ _)
      have hsingle : |u v - w v| ≤ ∑ i ∈ S, |u i - w i| :=
        Finset.single_le_sum (f := fun i ↦ |u i - w i|) (fun _ _ ↦ abs_nonneg _) hv
      linarith [le_abs_self (u v - w v)]
  rw [abs_sub_le_iff]
  have h1 := hhalf f g
  have h2 := hhalf g f
  have hsym : ∑ v ∈ S, |g v - f v| = ∑ v ∈ S, |f v - g v| :=
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  exact ⟨by linarith, by linarith⟩

/-- Extension of a point on the unit sphere of `latticeCube 0 m` by `0` outside the cube. -/
def sphereExtend {d m : ℕ} (θ : CubeSphere d m) (v : Fin d → ℤ) : ℝ :=
  if hv : v ∈ latticeCube (0 : Fin d → ℤ) m then θ.1 ⟨v, hv⟩ else 0

lemma sphereExtend_def {d m : ℕ} (θ : CubeSphere d m) (v : Fin d → ℤ) :
    sphereExtend θ v = if hv : v ∈ latticeCube (0 : Fin d → ℤ) m then θ.1 ⟨v, hv⟩ else 0 := by rfl

@[simp] lemma sphereExtend_of_mem {d m : ℕ} (θ : CubeSphere d m) {v : Fin d → ℤ}
    (hv : v ∈ latticeCube (0 : Fin d → ℤ) m) : sphereExtend θ v = θ.1 ⟨v, hv⟩ :=
  dite_eq_left hv

@[simp] lemma sphereExtend_of_not_mem {d m : ℕ} (θ : CubeSphere d m) {v : Fin d → ℤ}
    (hv : v ∉ latticeCube (0 : Fin d → ℤ) m) : sphereExtend θ v = 0 :=
  dite_eq_right hv

lemma abs_sphereExtend_le_one {d m : ℕ} (θ : CubeSphere d m) (v : Fin d → ℤ) :
    |sphereExtend θ v| ≤ 1 := by
  dsimp [sphereExtend]; split_ifs with hv
  · exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm θ.1 ⟨v, hv⟩)).trans_eq
      (mem_sphere_zero_iff_norm.mp θ.2)
  · simp

lemma continuous_sphereExtend_apply {d m : ℕ} (v : Fin d → ℤ) :
    Continuous fun θ : CubeSphere d m ↦ sphereExtend θ v := by
  dsimp [sphereExtend]; split_ifs with hv
  · exact (continuous_apply (⟨v, hv⟩ : {u : Fin d → ℤ // u ∈ latticeCube (0 : Fin d → ℤ) m})).comp
      continuous_subtype_val
  · exact continuous_const

/-- Weighted nonnegative spectral maximum `(max_{v ∈ S} y_v Θ_v^m)_+`. -/
def weightedSpectralTerm {d m : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ)
    (θ : CubeSphere d m) : ℝ :=
  nonnegFinsetMax S fun v ↦ y v * sphereExtend θ v

lemma weightedSpectralTerm_def {d m : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ)
    (θ : CubeSphere d m) :
    weightedSpectralTerm S y θ = nonnegFinsetMax S fun v ↦ y v * sphereExtend θ v := by rfl

lemma weightedSpectralTerm_nonneg {d m : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ)
    (θ : CubeSphere d m) : 0 ≤ weightedSpectralTerm S y θ :=
  nonnegFinsetMax_nonneg S _

lemma weightedSpectralTerm_le_sum_abs {d m : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ)
    (θ : CubeSphere d m) : weightedSpectralTerm S y θ ≤ ∑ v ∈ S, |y v| :=
  (nonnegFinsetMax_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun v hv ↦
    ((le_abs_self _).trans_eq (abs_mul _ _)).trans <|
      ((mul_le_mul_of_nonneg_left (abs_sphereExtend_le_one θ v) (abs_nonneg _)).trans_eq
        (mul_one _)).trans (Finset.single_le_sum (f := fun i ↦ |y i|) (fun _ _ ↦ abs_nonneg _) hv)

lemma continuous_weightedSpectralTerm {d m : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) :
    Continuous (weightedSpectralTerm (m := m) S y) := by
  change Continuous fun θ : CubeSphere d m ↦
    if hS : S.Nonempty then max (S.sup' hS fun v ↦ y v * sphereExtend θ v) 0 else 0
  split_ifs with hS
  · refine Continuous.max ?_ continuous_const
    classical
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a =>
      have hc : Continuous fun θ : CubeSphere d m ↦ y a * sphereExtend θ a :=
        continuous_const.mul (continuous_sphereExtend_apply (m := m) a)
      simpa using hc
    | cons a t ha ht ih =>
      have heq : (fun θ : CubeSphere d m ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
          fun v ↦ y v * sphereExtend θ v) = fun θ ↦ max (y a * sphereExtend θ a)
          (t.sup' ht fun v ↦ y v * sphereExtend θ v) :=
        funext fun θ ↦ Finset.sup'_cons ht (fun v ↦ y v * sphereExtend θ v)
      rw [heq]; exact (continuous_const.mul (continuous_sphereExtend_apply (m := m) a)).max ih
  · exact continuous_const

lemma measurable_weightedSpectralTerm {d m : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) :
    Measurable (weightedSpectralTerm (m := m) S y) :=
  (continuous_weightedSpectralTerm (m := m) S y).measurable

lemma integrable_weightedSpectralTerm_rpow {d m : ℕ} {Θm : Measure (CubeSphere d m)}
    [IsFiniteMeasure Θm] (S : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun θ ↦ (weightedSpectralTerm S y θ) ^ α) Θm :=
  Integrable.of_bound
    ((continuous_weightedSpectralTerm (m := m) S y).rpow_const fun _ ↦
      Or.inr hα.le).aestronglyMeasurable
    ((∑ v ∈ S, |y v|) ^ α) (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (weightedSpectralTerm_nonneg S y θ) α)]
      exact Real.rpow_le_rpow (weightedSpectralTerm_nonneg S y θ)
        (weightedSpectralTerm_le_sum_abs S y θ) hα.le)

end SpectralTerms

/-! ### 2. Fixed-`y` Weighted Finite-Maximum Spectral Limit (Appendix B, Lemma 10) -/

section FixedYLimit
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}

/-- Fixed-`y` weighted finite-maximum exceedance limit for any subset `S ⊆ B^{(m)}`
(Appendix B, Lemma 10 `\label{lem:fixedy}`). -/
theorem lem_fixedy [IsProbabilityMeasure P] {R : (Fin d → ℤ) → Ω → ℝ} {α : ℝ}
    {Θ : ∀ m : ℕ, Measure (CubeSphere d m)} (hR_rv : IsRegularlyVaryingField P R α Θ)
    {D : ℕ → Finset (Fin d → ℤ)} {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < R 0 ω}) atTop (𝓝 1))
    (m : ℕ) (hΘ0 : 0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))
    {S : Finset (Fin d → ℤ)} (hS : S ⊆ latticeCube (0 : Fin d → ℤ) m)
    (y : (Fin d → ℤ) → ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ ((D n).card : ℝ) *
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) S (a n * x))) atTop
      (𝓝 (x ^ (-α) * (∫ θ, (weightedSpectralTerm S y θ) ^ α ∂(Θ m)) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))) := by
  let S_sub : Finset {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m} :=
    S.attach.map ⟨fun v ↦ ⟨v.1, hS v.2⟩, fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
  have hlim := (isRegularlyVaryingField_iff.mp hR_rv m).tendsto_mul_prob_finset_max_mul_gt
    ⟨0, zero_mem_latticeCube m⟩ S_sub (fun z ↦ y z.1) hx ha_top ha hΘ0
  have hset_eq (n : ℕ) :
      {ω | ∃ i ∈ S_sub, a n * x < y i.1 * R i.1 ω} =
        fieldMaxGt (fun v ω ↦ y v * R v ω) S (a n * x) := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_fieldMaxGt_iff, S_sub, Finset.mem_map,
      Finset.mem_attach, true_and]
    exact ⟨fun ⟨_, ⟨⟨v, hv⟩, rfl⟩, hlt⟩ ↦ ⟨v, hv, hlt⟩,
      fun ⟨v, hv, hlt⟩ ↦ ⟨⟨v, hS hv⟩, ⟨⟨v, hv⟩, rfl⟩, hlt⟩⟩
  have hspec_eq : (∫ θ : CubeSphere d m,
        (max (if hs : S_sub.Nonempty then S_sub.sup' hs (fun i ↦ y i.1 * θ.1 i) else 0) 0) ^ α
          ∂(Θ m)) = ∫ θ, (weightedSpectralTerm S y θ) ^ α ∂(Θ m) :=
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp [weightedSpectralTerm, nonnegFinsetMax]
      by_cases hSne : S.Nonempty
      · have hSsub_ne : S_sub.Nonempty := let ⟨v, hv⟩ := hSne
          ⟨⟨v, hS hv⟩, Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
        rw [dite_eq_left hSsub_ne, dite_eq_left hSne]
        have hsup : S_sub.sup' hSsub_ne (fun i ↦ y i.1 * θ.1 i) =
            S.sup' hSne (fun v ↦ y v * sphereExtend θ v) := by
          refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun v hv ↦ ?_)
          · rcases Finset.mem_map.mp hi with ⟨⟨v, hv⟩, _, rfl⟩
            change y v * θ.1 ⟨v, hS hv⟩ ≤ S.sup' hSne (fun u ↦ y u * sphereExtend θ u)
            rw [← sphereExtend_of_mem θ (hS hv)]
            exact Finset.le_sup' (fun u ↦ y u * sphereExtend θ u) hv
          · rw [sphereExtend_of_mem θ (hS hv)]
            have hmem : (⟨v, hS hv⟩ : {u : Fin d → ℤ // u ∈ latticeCube (0 : Fin d → ℤ) m}) ∈
                S_sub := Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
            exact Finset.le_sup' (fun i ↦ y i.1 * θ.1 i) hmem
        rw [hsup]
      · have hSsub_empty : ¬S_sub.Nonempty := fun ⟨_, hi⟩ ↦
          let ⟨⟨v, hv⟩, _, _⟩ := Finset.mem_map.mp hi; hSne ⟨v, hv⟩
        rw [dite_eq_right hSsub_empty, dite_eq_right hSne, max_self])
  simpa only [hset_eq, hspec_eq] using hlim
end FixedYLimit

/-! ### 3. Conditional Extremal Index Functional `η_{R^m}((y_v))` -/

section EtaFunctional
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Spectral cluster integrand `((y_0 Θ_0^m)_+^α - (max_{v ∈ A_0^{(m)}} y_v Θ_v^m)_+^α)_+`. -/
noncomputable def spectralClusterIntegrand (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ)
    (y : (Fin d → ℤ) → ℝ) (θ : CubeSphere d m) : ℝ :=
  max ((max (y 0 * θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α -
    (weightedSpectralTerm (futureLocalBox lo m 0) y θ) ^ α) 0

lemma spectralClusterIntegrand_def (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ)
    (y : (Fin d → ℤ) → ℝ) (θ : CubeSphere d m) :
    spectralClusterIntegrand lo m α y θ =
      max ((max (y 0 * θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α -
        (weightedSpectralTerm (futureLocalBox lo m 0) y θ) ^ α) 0 := by rfl

lemma spectralClusterIntegrand_nonneg (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ)
    (y : (Fin d → ℤ) → ℝ) (θ : CubeSphere d m) : 0 ≤ spectralClusterIntegrand lo m α y θ :=
  le_max_right _ _

lemma continuous_spectralClusterIntegrand (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) {α : ℝ}
    (hα : 0 < α) (y : (Fin d → ℤ) → ℝ) : Continuous (spectralClusterIntegrand lo m α y) :=
  ((((continuous_const.mul ((continuous_apply
      (⟨0, zero_mem_latticeCube m⟩ : {u : Fin d → ℤ // u ∈ latticeCube (0 : Fin d → ℤ) m})).comp
      continuous_subtype_val)).max continuous_const).rpow_const fun _ ↦ Or.inr hα.le).sub
    ((continuous_weightedSpectralTerm (m := m) (futureLocalBox lo m 0) y).rpow_const
      fun _ ↦ Or.inr hα.le)).max continuous_const

lemma weightedSpectralTerm_insert_zero_rpow_sub (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) {α : ℝ}
    (hα : 0 < α) (y : (Fin d → ℤ) → ℝ) (θ : CubeSphere d m) :
    (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y θ) ^ α -
      (weightedSpectralTerm (futureLocalBox lo m 0) y θ) ^ α =
    spectralClusterIntegrand lo m α y θ := by
  dsimp [weightedSpectralTerm, spectralClusterIntegrand]
  rw [nonnegFinsetMax_insert, sphereExtend_of_mem θ (zero_mem_latticeCube m)]
  set a : ℝ := max (y 0 * θ.1 ⟨0, zero_mem_latticeCube m⟩) 0
  set b : ℝ := nonnegFinsetMax (futureLocalBox lo m 0) fun v ↦ y v * sphereExtend θ v
  rcases le_or_gt a b with hab | hba
  · rw [max_eq_right hab, sub_self,
      max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow (le_max_right _ _) hab hα.le))]
  · rw [max_eq_left hba.le,
      max_eq_left (sub_nonneg.mpr (Real.rpow_le_rpow (nonnegFinsetMax_nonneg _ _) hba.le hα.le))]

/-- Expected spectral cluster contribution
`𝔼[((y_0 Θ_0^m)_+^α - (max_{v ∈ A_0^{(m)}} y_v Θ_v^m)_+^α)_+]` for a fixed realization `y`. -/
noncomputable def spectralClusterMoment (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ)
    (Θm : Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) : ℝ :=
  ∫ θ, spectralClusterIntegrand lo m α y θ ∂Θm

lemma spectralClusterMoment_def (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ)
    (Θm : Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    spectralClusterMoment lo m α Θm y = ∫ θ, spectralClusterIntegrand lo m α y θ ∂Θm := by rfl

lemma spectralClusterMoment_nonneg (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ)
    (Θm : Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    0 ≤ spectralClusterMoment lo m α Θm y :=
  integral_nonneg fun θ ↦ spectralClusterIntegrand_nonneg lo m α y θ

lemma measurable_weightedSpectralTerm_integral {m : ℕ} (α : ℝ)
    (Θm : Measure (CubeSphere d m)) [SFinite Θm] (S : Finset (Fin d → ℤ)) :
    Measurable fun y : (Fin d → ℤ) → ℝ ↦ ∫ θ, (weightedSpectralTerm S y θ) ^ α ∂Θm := by
  have hmeas : Measurable (Function.uncurry fun (y : (Fin d → ℤ) → ℝ) (θ : CubeSphere d m) ↦
      (weightedSpectralTerm S y θ) ^ α) := by
    refine Measurable.pow_const ?_ α
    dsimp [weightedSpectralTerm, nonnegFinsetMax]; split_ifs with hS
    · refine Measurable.max ?_ measurable_const
      classical
      induction hS using Finset.Nonempty.cons_induction with
      | singleton a =>
        exact ((measurable_pi_apply a).comp measurable_fst).mul
          ((continuous_sphereExtend_apply (m := m) a).measurable.comp measurable_snd)
      | cons a t ha ht ih =>
        have heq : (fun p : ((Fin d → ℤ) → ℝ) × CubeSphere d m ↦
            (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
              fun v ↦ p.1 v * sphereExtend p.2 v) = fun p ↦ max (p.1 a * sphereExtend p.2 a)
              (t.sup' ht fun v ↦ p.1 v * sphereExtend p.2 v) :=
          funext fun p ↦ Finset.sup'_cons ht (fun v ↦ p.1 v * sphereExtend p.2 v)
        rw [heq]; exact (((measurable_pi_apply a).comp measurable_fst).mul
          ((continuous_sphereExtend_apply (m := m) a).measurable.comp measurable_snd)).max ih
    · exact measurable_const
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

lemma integrable_weightedSpectralTerm_integral_of_stationarity {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y)
    {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {m : ℕ} {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm] (S : Finset (Fin d → ℤ)) :
    Integrable (fun y ↦ ∫ θ, (weightedSpectralTerm S y θ) ^ α ∂Θm) (fieldLaw P Y) := by
  let _ := hY.isProbabilityMeasure_fieldLaw
  have hm := measurable_weightedSpectralTerm_integral α Θm S
  rw [fieldLaw_def]
  refine (integrable_map_measure hm.aestronglyMeasurable hY.aemeasurable_fieldMap).mpr ?_
  have h0α : Integrable (fun ω ↦ |Y 0 ω| ^ α) P :=
    ProbabilityTheory.integrable_abs_rpow_of_integrable_rpow (hY.aemeasurable 0) hα hαγ hYγ
  have hdom : Integrable (fun ω ↦ ((S.card : ℝ) ^ α) * ∑ v ∈ S, |Y v ω| ^ α) P :=
    (integrable_finsetSum S fun v _ ↦ by
      have hid := ((hY.identDistrib_zero v).comp
        (continuous_abs.measurable.pow_const α)).integrable_iff.mpr h0α
      exact hid).const_mul _
  refine hdom.mono' (hm.comp_aemeasurable hY.aemeasurable_fieldMap).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (weightedSpectralTerm_nonneg _ _ _) _)]
  have h_int_le : (∫ θ, (weightedSpectralTerm S (fieldMap Y ω) θ) ^ α ∂Θm) ≤
      (∑ v ∈ S, |Y v ω|) ^ α :=
    (integral_mono (integrable_weightedSpectralTerm_rpow S _ hα) (integrable_const _)
      fun θ ↦ Real.rpow_le_rpow (weightedSpectralTerm_nonneg S _ θ)
        (weightedSpectralTerm_le_sum_abs S (fieldMap Y ω) θ) hα.le).trans_eq (by
          simp [fieldMap_apply])
  refine h_int_le.trans ?_
  by_cases hSne : S.Nonempty
  · have hle_max : ∑ v ∈ S, |Y v ω| ≤ (S.card : ℝ) * S.sup' hSne fun v ↦ |Y v ω| := by
      have h := Finset.sum_le_sum (s := S) (f := fun v ↦ |Y v ω|)
        (g := fun _ ↦ S.sup' hSne fun u ↦ |Y u ω|) fun v hv ↦
        Finset.le_sup' (f := fun u ↦ |Y u ω|) hv
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hsup_nn : 0 ≤ S.sup' hSne fun v ↦ |Y v ω| :=
      let ⟨v, hv⟩ := hSne; (abs_nonneg (Y v ω)).trans (Finset.le_sup' (f := fun u ↦ |Y u ω|) hv)
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := Finset.exists_mem_eq_sup' hSne fun v ↦ |Y v ω|
    have hsup_le_sum : (S.sup' hSne fun v ↦ |Y v ω|) ^ α ≤ ∑ v ∈ S, |Y v ω| ^ α :=
      hv₀_eq ▸ Finset.single_le_sum (f := fun v ↦ |Y v ω| ^ α)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hv₀
    exact ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hle_max hα.le).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) hsup_nn)).trans
      (mul_le_mul_of_nonneg_left hsup_le_sum (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp [Real.zero_rpow hα.ne']

lemma spectralClusterMoment_eq_sub {lo : LinearOrder (Fin d → ℤ)} {m : ℕ} {α : ℝ} (hα : 0 < α)
    {Θm : Measure (CubeSphere d m)} [IsFiniteMeasure Θm] (y : (Fin d → ℤ) → ℝ) :
    spectralClusterMoment lo m α Θm y =
      (∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y θ) ^ α ∂Θm) -
      (∫ θ, (weightedSpectralTerm (futureLocalBox lo m 0) y θ) ^ α ∂Θm) := by
  rw [spectralClusterMoment_def, ← integral_sub
    (integrable_weightedSpectralTerm_rpow _ y hα) (integrable_weightedSpectralTerm_rpow _ y hα)]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦
    (weightedSpectralTerm_insert_zero_rpow_sub lo m hα y θ).symm)

lemma integrable_spectralClusterMoment {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y) (lo : LinearOrder (Fin d → ℤ))
    {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {m : ℕ} {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm] :
    Integrable (spectralClusterMoment lo m α Θm) (fieldLaw P Y) :=
  (show spectralClusterMoment lo m α Θm =
      (fun y ↦ ∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y θ) ^ α ∂Θm) -
      (fun y ↦ ∫ θ, (weightedSpectralTerm (futureLocalBox lo m 0) y θ) ^ α ∂Θm) from
    funext fun y ↦ spectralClusterMoment_eq_sub hα y) ▸
    (integrable_weightedSpectralTerm_integral_of_stationarity hY hα hαγ hYγ _).sub
      (integrable_weightedSpectralTerm_integral_of_stationarity hY hα hαγ hYγ _)

/-- Conditional extremal index functional `η_{R^m}((y_v))` of Appendix B. -/
noncomputable def etaField (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ)
    (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  ((fieldLaw P Y)[spectralClusterMoment lo m α Θm | strictFieldInvariantSigma d] y) /
    ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm

lemma etaField_def (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ) (lo : LinearOrder (Fin d → ℤ))
    (m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    etaField P Y lo m α Θm y =
      ((fieldLaw P Y)[spectralClusterMoment lo m α Θm | strictFieldInvariantSigma d] y) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm := by rfl

lemma etaField_nonneg_ae {P : Measure Ω} [IsProbabilityMeasure P] {Y : (Fin d → ℤ) → Ω → ℝ}
    (hY : IsStationaryField P Y) (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) {α : ℝ}
    {Θm : Measure (CubeSphere d m)}
    (hΘ0 : 0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm) :
    0 ≤ᵐ[fieldLaw P Y] etaField P Y lo m α Θm :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  (condExp_nonneg (μ := fieldLaw P Y) (m := strictFieldInvariantSigma d)
    (Eventually.of_forall fun y ↦ spectralClusterMoment_nonneg lo m α Θm y)).mono
      fun _ hy ↦ div_nonneg hy hΘ0.le

lemma etaField_ergodic_ae_eq {P : Measure Ω} [IsProbabilityMeasure P] {Y : (Fin d → ℤ) → Ω → ℝ}
    (hY : IsStationaryField P Y) (herg : IsErgodicField P Y) (lo : LinearOrder (Fin d → ℤ))
    (m : ℕ) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm] :
    etaField P Y lo m α Θm =ᵐ[fieldLaw P Y] fun _ ↦
      (∫ y, spectralClusterMoment lo m α Θm y ∂(fieldLaw P Y)) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  (condExp_strictFieldInvariantSigma_ae_eq_integral (fieldLaw P Y) (isErgodicField_iff.mp herg)
    (integrable_spectralClusterMoment hY lo hα hαγ hYγ (Θm := Θm))).mono
      fun _ hy ↦ by simp [etaField_def, hy]
end EtaFunctional

/-! ### 4. Fixed-Neighborhood Conditional Cluster Limit (Appendix B, Lemma 11) -/

section FixedMClusterLimit
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
private abbrev CubeIdx (d m : ℕ) := {z : Fin d → ℤ // z ∈ latticeCube (0 : Fin d → ℤ) m}

private def inCubeGridCell {m : ℕ} (K p : ℕ) (k : CubeIdx d m → ℤ) (w : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ z : CubeIdx d m, (k z : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) ≤ w z.1 ∧
    w z.1 < ((k z : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1))

private noncomputable def cubeGridCorner {m : ℕ} (K p : ℕ) (k : CubeIdx d m → ℤ)
    (v : Fin d → ℤ) : ℝ :=
  if hv : v ∈ latticeCube (0 : Fin d → ℤ) m then (k ⟨v, hv⟩ : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) else 0

private noncomputable def cubeNorm {d : ℕ} (m : ℕ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  ‖fun z : CubeIdx d m ↦ w z.1‖

private lemma measurable_cubeNorm (d m : ℕ) : Measurable (cubeNorm (d := d) m) :=
  continuous_norm.measurable.comp (measurable_pi_iff.mpr fun z ↦ measurable_pi_apply z.1)

private noncomputable def cubeTailTrunc {d : ℕ} (m : ℕ) (γ : ℝ) (K : ℕ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  if (K : ℝ) ≤ cubeNorm m w then (cubeNorm m w) ^ γ else 0

private def cubeGridSet (d m p : ℕ) : Finset (CubeIdx d m → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (-((p : ℤ) + 1)) ((p : ℤ) + 1)

private noncomputable def cubeCellInd {d m : ℕ} (K p : ℕ) (k : CubeIdx d m → ℤ)
    (w : (Fin d → ℤ) → ℝ) : ℝ := by
  classical
  exact if inCubeGridCell K p k w then 1 else 0

private lemma measurable_cubeCellInd {d m : ℕ} (K p : ℕ) (k : CubeIdx d m → ℤ) :
    Measurable (cubeCellInd K p k) := by
  classical
  refine Measurable.ite ((show {w : (Fin d → ℤ) → ℝ | inCubeGridCell K p k w} = ⋂ z : CubeIdx d m,
      ({w : (Fin d → ℤ) → ℝ | (k z : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) ≤ w z.1} ∩
        {w : (Fin d → ℤ) → ℝ | w z.1 < ((k z : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1))}) by
      ext; simp [inCubeGridCell]) ▸ MeasurableSet.iInter fun z : CubeIdx d m ↦
      (measurableSet_Ici.preimage (measurable_pi_apply z.1)).inter
        (measurableSet_Iio.preimage (measurable_pi_apply z.1)))
    measurable_const measurable_const

private noncomputable def cubeGridApprox {d m : ℕ} (α : ℝ) (Θm : Measure (CubeSphere d m))
    (S : Finset (Fin d → ℤ)) (K p : ℕ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ k ∈ cubeGridSet d m p,
    cubeCellInd K p k w * ∫ θ, (weightedSpectralTerm S (cubeGridCorner K p k) θ) ^ α ∂Θm

private def inCubeHalfOpenBox {d m : ℕ} (K : ℕ) (w : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ z : CubeIdx d m, -(K : ℝ) ≤ w z.1 ∧ w z.1 < (K : ℝ)

private lemma measurableSet_inCubeHalfOpenBox (d m K : ℕ) :
    MeasurableSet {w : (Fin d → ℤ) → ℝ | inCubeHalfOpenBox (d := d) (m := m) K w} :=
  (show {w : (Fin d → ℤ) → ℝ | inCubeHalfOpenBox (d := d) (m := m) K w} = ⋂ z : CubeIdx d m,
      ({w : (Fin d → ℤ) → ℝ | -(K : ℝ) ≤ w z.1} ∩ {w : (Fin d → ℤ) → ℝ | w z.1 < (K : ℝ)}) by
    ext; simp [inCubeHalfOpenBox]) ▸ MeasurableSet.iInter fun z : CubeIdx d m ↦
    (measurableSet_Ici.preimage (measurable_pi_apply z.1)).inter
      (measurableSet_Iio.preimage (measurable_pi_apply z.1))

private noncomputable def cubeTruncSpectral {d m : ℕ} (α : ℝ) (Θm : Measure (CubeSphere d m))
    (S : Finset (Fin d → ℤ)) (K : ℕ) (w : (Fin d → ℤ) → ℝ) : ℝ := by
  classical
  exact if inCubeHalfOpenBox (d := d) (m := m) K w then
    ∫ θ, (weightedSpectralTerm S w θ) ^ α ∂Θm else 0

private lemma cubeGrid_partition {d m : ℕ} (K p : ℕ) (hK1 : 1 ≤ K) (w : (Fin d → ℤ) → ℝ) :
    (inCubeHalfOpenBox (d := d) (m := m) K w ↔
      ∃ k ∈ cubeGridSet d m p, inCubeGridCell K p k w) ∧
    ∀ k₁ k₂ : CubeIdx d m → ℤ, inCubeGridCell K p k₁ w → inCubeGridCell K p k₂ w → k₁ = k₂ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hδpos : (0 : ℝ) < (K : ℝ) / ((p : ℝ) + 1) := by positivity
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hmulK : ((p : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) = (K : ℝ) := by field_simp [hp1]
  refine ⟨⟨fun hwK ↦ ?_, ?_⟩, fun k₁ k₂ h1 h2 ↦ funext fun z ↦ ?_⟩
  · let k : CubeIdx d m → ℤ := fun z ↦ ⌊w z.1 / ((K : ℝ) / ((p : ℝ) + 1))⌋
    refine ⟨k, by
      rw [cubeGridSet, Fintype.mem_piFinset]; intro z; rw [Finset.mem_Ico]
      obtain ⟨hlo, hhi⟩ := hwK z
      refine ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩
      · push_cast; rw [le_div_iff₀ hδpos]; linarith
      · push_cast; rw [div_lt_iff₀ hδpos]; linarith,
      fun z ↦ ⟨(le_div_iff₀ hδpos).mp (Int.floor_le _), by
        have hlt :=
          (div_lt_iff₀ hδpos).mp (Int.lt_floor_add_one (w z.1 / ((K : ℝ) / ((p : ℝ) + 1))))
        dsimp [k]; linarith⟩⟩
  · rintro ⟨k, hk, hcell⟩ z
    rw [cubeGridSet, Fintype.mem_piFinset] at hk
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp (hk z)
    obtain ⟨hw_lo, hw_hi⟩ := hcell z
    have hlo : -((p : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) ≤
        (k z : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lo) hδpos.le
    have hhi : ((k z : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) ≤
        ((p : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk_hi) hδpos.le
    exact ⟨by linarith, by linarith⟩
  · exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδpos).mpr (h1 z).1,
        (div_lt_iff₀ hδpos).mpr (h1 z).2⟩).symm.trans
      (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδpos).mpr (h2 z).1, (div_lt_iff₀ hδpos).mpr (h2 z).2⟩)

private lemma sum_cubeCellInd_eq_single {d m : ℕ} {K p : ℕ} (hK1 : 1 ≤ K) {w : (Fin d → ℤ) → ℝ}
    {k₀ : CubeIdx d m → ℤ} (hk₀ : k₀ ∈ cubeGridSet d m p) (hcell₀ : inCubeGridCell K p k₀ w)
    (f : (CubeIdx d m → ℤ) → ℝ) :
    (∑ k ∈ cubeGridSet d m p, cubeCellInd K p k w * f k) = f k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp [cubeCellInd, hcell₀]
  · intro k _ hne
    have hnot : ¬inCubeGridCell K p k w := fun hc ↦
      hne ((cubeGrid_partition K p hK1 w).2 k k₀ hc hcell₀)
    simp [cubeCellInd, hnot]
  · intro hnot; exact (hnot hk₀).elim

private lemma sum_cubeCellInd_eq_zero {d m : ℕ} {K p : ℕ} (hK1 : 1 ≤ K) {w : (Fin d → ℤ) → ℝ}
    (hwK : ¬inCubeHalfOpenBox (d := d) (m := m) K w) (f : (CubeIdx d m → ℤ) → ℝ) :
    (∑ k ∈ cubeGridSet d m p, cubeCellInd K p k w * f k) = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by
    have hnot : ¬inCubeGridCell K p k w := fun hc ↦
      hwK ((cubeGrid_partition K p hK1 w).1.mpr ⟨k, hk, hc⟩)
    simp [cubeCellInd, hnot]

private lemma cubeNorm_ge_of_not_inCubeHalfOpenBox {d m : ℕ} {K : ℕ} {w : (Fin d → ℤ) → ℝ}
    (hwK : ¬inCubeHalfOpenBox (d := d) (m := m) K w) : (K : ℝ) ≤ cubeNorm m w := by
  by_contra hlt
  have hlt' : cubeNorm m w < (K : ℝ) := not_le.mp hlt
  have hKpos : (0 : ℝ) < K := (norm_nonneg _).trans_lt hlt'
  apply hwK; intro z
  have hz := (pi_norm_lt_iff hKpos).mp hlt' z
  rw [Real.norm_eq_abs, abs_lt] at hz
  exact ⟨hz.1.le, hz.2⟩

private lemma cubeGridCorner_abs_le {d m : ℕ} {K p : ℕ} {k : CubeIdx d m → ℤ}
    (hk : k ∈ cubeGridSet d m p) {S : Finset (Fin d → ℤ)} (hS : S ⊆ latticeCube 0 m)
    {v : Fin d → ℤ} (hv : v ∈ S) : |cubeGridCorner K p k v| ≤ (K : ℝ) := by
  dsimp [cubeGridCorner]; rw [dite_eq_left (hS hv)]
  rw [cubeGridSet, Fintype.mem_piFinset] at hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hk ⟨v, hS hv⟩)
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hδnn : (0 : ℝ) ≤ (K : ℝ) / ((p : ℝ) + 1) := by positivity
  have hmulK : ((p : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) = (K : ℝ) := by field_simp [hp1]
  have h1 : -((p : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) ≤
      (k ⟨v, hS hv⟩ : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hδnn
  have h2 : (k ⟨v, hS hv⟩ : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) ≤
      ((p : ℝ) + 1) * ((K : ℝ) / ((p : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hhi.le) hδnn
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma ae_tendsto_condExp_cubeGridApprox [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY_stat : IsStationaryField P Y) {α : ℝ} (hα : 0 < α)
    {m : ℕ} {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm]
    {S : Finset (Fin d → ℤ)} (hS : S ⊆ latticeCube 0 m) (K : ℕ) (hK1 : 1 ≤ K) :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun p : ℕ ↦
        (fieldLaw P Y)[fun w ↦ |cubeGridApprox α Θm S K p w - cubeTruncSpectral α Θm S K w| |
          strictFieldInvariantSigma d] y) atTop (𝓝 0) := by
  classical
  let _ := hY_stat.isProbabilityMeasure_fieldLaw
  let M : ℝ := ((S.card : ℝ) * (K : ℝ)) ^ α
  let diff p w := |cubeGridApprox α Θm S K p w - cubeTruncSpectral α Θm S K w|
  have hdiff_meas p : Measurable (diff p) :=
    ((Finset.measurable_sum (cubeGridSet d m p) fun k _ ↦
      (measurable_cubeCellInd K p k).mul_const _).sub
      (Measurable.ite (measurableSet_inCubeHalfOpenBox d m K)
        (measurable_weightedSpectralTerm_integral α Θm S) measurable_const)).norm
  have hdiff_bdd p w : diff p w ≤ if inCubeHalfOpenBox (d := d) (m := m) K w then M else 0 := by
    dsimp [diff, cubeGridApprox, cubeTruncSpectral]
    by_cases hwK : inCubeHalfOpenBox (d := d) (m := m) K w
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hwK).elim, ite_eq_left_iff.mpr fun h' ↦ (h' hwK).elim]
      obtain ⟨k₀, hk₀, hcell₀⟩ := (cubeGrid_partition K p hK1 w).1.mp hwK
      rw [sum_cubeCellInd_eq_single hK1 hk₀ hcell₀]
      have hbd (u : (Fin d → ℤ) → ℝ) (hu : ∀ v ∈ S, |u v| ≤ (K : ℝ)) :
          0 ≤ ∫ θ, (weightedSpectralTerm S u θ) ^ α ∂Θm ∧
          ∫ θ, (weightedSpectralTerm S u θ) ^ α ∂Θm ≤ M :=
        ⟨integral_nonneg fun _ ↦ Real.rpow_nonneg (weightedSpectralTerm_nonneg _ _ _) _,
         (integral_mono (integrable_weightedSpectralTerm_rpow S u hα) (integrable_const M)
            fun θ ↦ Real.rpow_le_rpow (weightedSpectralTerm_nonneg S u θ)
              ((weightedSpectralTerm_le_sum_abs S u θ).trans
                (by simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hu))
              hα.le).trans_eq (by simp)⟩
      have h1 := hbd (cubeGridCorner K p k₀) fun v hv ↦ cubeGridCorner_abs_le hk₀ hS hv
      have h2 := hbd w fun v hv ↦ abs_le.mpr ⟨(hwK ⟨v, hS hv⟩).1, (hwK ⟨v, hS hv⟩).2.le⟩
      rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right_iff.mpr fun h' ↦ (hwK h').elim, ite_eq_right_iff.mpr fun h' ↦ (hwK h').elim,
        sum_cubeCellInd_eq_zero hK1 hwK]; simp
  have hdiff_le q w : diff q w ≤ M := (hdiff_bdd q w).trans (by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  have hdiff_int p : Integrable (diff p) (fieldLaw P Y) :=
    (integrable_const M).mono' (hdiff_meas p).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdiff_le p w)
  have hdiff_ptwise w : Tendsto (fun p ↦ diff p w) atTop (𝓝 0) := by
    by_cases hwK : inCubeHalfOpenBox (d := d) (m := m) K w
    · choose k_of hk_mem hk_cell using fun p ↦ (cubeGrid_partition K p hK1 w).1.mp hwK
      have h_int_lim : Tendsto (fun p : ℕ ↦
          ∫ θ, (weightedSpectralTerm S (cubeGridCorner K p (k_of p)) θ) ^ α ∂Θm)
          atTop (𝓝 (∫ θ, (weightedSpectralTerm S w θ) ^ α ∂Θm)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ M)
          (fun p ↦ (integrable_weightedSpectralTerm_rpow S _ hα).aestronglyMeasurable)
          (integrable_const M) (fun p ↦ Eventually.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (weightedSpectralTerm_nonneg S _ θ) _)]
            have hsum_le : ∑ v ∈ S, |cubeGridCorner K p (k_of p) v| ≤ (S.card : ℝ) * (K : ℝ) := by
              have h := Finset.sum_le_sum fun v (hv : v ∈ S) ↦
                cubeGridCorner_abs_le (K := K) (hk_mem p) hS hv
              simpa [Finset.sum_const, nsmul_eq_mul] using h
            exact Real.rpow_le_rpow (weightedSpectralTerm_nonneg S _ θ)
              ((weightedSpectralTerm_le_sum_abs S _ θ).trans hsum_le) hα.le)
          (Eventually.of_forall fun θ ↦
            ((Real.continuous_rpow_const hα.le).continuousAt.tendsto).comp <|
            Metric.tendsto_nhds.mpr fun ε hε ↦ by
              have hδ_lim : Tendsto (fun p : ℕ ↦ (S.card : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)))
                  atTop (𝓝 0) := by
                simpa using (tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (S.card : ℝ)
              refine (hδ_lim.eventually (Iio_mem_nhds hε)).mono fun p hp ↦ ?_
              rw [Real.dist_eq]
              have hterm : ∑ v ∈ S, |cubeGridCorner K p (k_of p) v * sphereExtend θ v -
                  w v * sphereExtend θ v| ≤ (S.card : ℝ) * ((K : ℝ) / ((p : ℝ) + 1)) := by
                have h := Finset.sum_le_sum (s := S)
                  (f := fun v ↦ |cubeGridCorner K p (k_of p) v * sphereExtend θ v -
                    w v * sphereExtend θ v|)
                  (g := fun _ ↦ (K : ℝ) / ((p : ℝ) + 1)) fun v hv ↦ by
                  rw [← sub_mul, abs_mul, cubeGridCorner, dite_eq_left (hS hv)]
                  obtain ⟨hlo, hhi⟩ := hk_cell p ⟨v, hS hv⟩
                  exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
                    (abs_sphereExtend_le_one θ v) (abs_nonneg _) (by positivity)).trans_eq
                    (mul_one _)
                simpa [Finset.sum_const, nsmul_eq_mul] using h
              exact ((abs_nonnegFinsetMax_sub_le S _ _).trans hterm).trans_lt hp)
      have habs_lim : Tendsto (fun p : ℕ ↦
          |(∫ θ, (weightedSpectralTerm S (cubeGridCorner K p (k_of p)) θ) ^ α ∂Θm) -
            ∫ θ, (weightedSpectralTerm S w θ) ^ α ∂Θm|) atTop (𝓝 0) := by
        simpa [sub_self, abs_zero] using
          (h_int_lim.sub (tendsto_const_nhds (x := ∫ θ, (weightedSpectralTerm S w θ) ^ α ∂Θm))).abs
      refine habs_lim.congr fun p ↦ ?_
      dsimp [diff, cubeGridApprox, cubeTruncSpectral]
      rw [ite_eq_left_iff.mpr fun h' ↦ (h' hwK).elim,
        sum_cubeCellInd_eq_single hK1 (hk_mem p) (hk_cell p)]
    · exact tendsto_const_nhds.congr fun p ↦
        (show diff p w = 0 from
          le_antisymm (by simpa [hwK] using hdiff_bdd p w) (abs_nonneg _)).symm
  let env p w := ⨆ q : ℕ, diff (p + q) w
  have hb_sup p w : BddAbove (range fun q : ℕ ↦ diff (p + q) w) :=
    ⟨M, by rintro _ ⟨q, rfl⟩; exact hdiff_le (p + q) w⟩
  have henv_nn p w : 0 ≤ env p w := (abs_nonneg _).trans (le_ciSup (hb_sup p w) 0)
  have henv_int p : Integrable (env p) (fieldLaw P Y) :=
    (integrable_const M).mono' (Measurable.iSup fun q ↦ hdiff_meas (p + q)).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (henv_nn p w)]; exact ciSup_le fun q ↦ hdiff_le (p + q) w)
  have hce_env := ae_tendsto_condExp_zero_of_antitone (strictFieldInvariantSigma_le d) henv_int
    (fun p ↦ Eventually.of_forall (henv_nn p))
    (fun p ↦ Eventually.of_forall fun w ↦ ciSup_le fun q ↦ by
      rw [show p + 1 + q = p + (q + 1) by omega]; exact le_ciSup (hb_sup p w) (q + 1))
    (Eventually.of_forall fun w ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
      obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp
        ((hdiff_ptwise w).eventually (Iio_mem_nhds (half_pos hε)))
      refine eventually_atTop.mpr ⟨P₀, fun p hp ↦ ?_⟩
      have hle : env p w ≤ ε / 2 := ciSup_le fun q ↦ (hP₀ (p + q) (by omega)).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (henv_nn p w)]; linarith)
  have hce_le : ∀ᵐ y ∂(fieldLaw P Y), ∀ p : ℕ,
      0 ≤ (fieldLaw P Y)[diff p | strictFieldInvariantSigma d] y ∧
      (fieldLaw P Y)[diff p | strictFieldInvariantSigma d] y ≤
        (fieldLaw P Y)[env p | strictFieldInvariantSigma d] y :=
    ae_all_iff.mpr fun p ↦ (condExp_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)).and
      (condExp_mono (hdiff_int p) (henv_int p)
        (Eventually.of_forall fun w ↦ le_ciSup (hb_sup p w) 0))
  filter_upwards [hce_env, hce_le] with y hy_env hy_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy_env
    (Eventually.of_forall fun p ↦ (hy_le p).1) (Eventually.of_forall fun p ↦ (hy_le p).2)

private lemma abs_condExp_sub_le_condExp_abs {α_sp : Type*} {m₀ m_sp : MeasurableSpace α_sp}
    {μ : @Measure α_sp m_sp} {f g : α_sp → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∀ᵐ y ∂μ, |μ[f | m₀] y - μ[g | m₀] y| ≤ μ[fun w ↦ |f w - g w| | m₀] y := by
  have habs_int : Integrable (fun w ↦ |f w - g w|) μ := (hf.sub hg).abs
  filter_upwards [condExp_sub hf hg m₀, condExp_neg (f - g) m₀,
    condExp_mono (hf.sub hg) habs_int (Eventually.of_forall fun w ↦ le_abs_self (f w - g w)),
    condExp_mono (hf.sub hg).neg habs_int (Eventually.of_forall fun w ↦ neg_le_abs (f w - g w))]
    with y hy hneg hy1 hy2
  change μ[f - g | m₀] y = μ[f | m₀] y - μ[g | m₀] y at hy
  change μ[-(f - g) | m₀] y = -μ[f - g | m₀] y at hneg
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma tendsto_norm_cube_tail [IsProbabilityMeasure P] {D : ℕ → Finset (Fin d → ℤ)}
    {R : (Fin d → ℤ) → Ω → ℝ} {α : ℝ} {Θ : ∀ m : ℕ, Measure (CubeSphere d m)}
    (hR_rv : IsRegularlyVaryingField P R α Θ) {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < R 0 ω}) atTop (𝓝 1))
    (m : ℕ) (hΘ0 : 0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < ‖fun z : CubeIdx d m ↦ R z.1 ω‖})
      atTop (𝓝 (x ^ (-α) / ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))) := by
  have hrv_m := isRegularlyVaryingField_iff.mp hR_rv m
  have h1 := (hrv_m.isRegularlyVarying_norm.tendsto_div hx).comp ha_top
  have h0 := (hrv_m.tendsto_prob_coord_gt_div_norm ⟨0, zero_mem_latticeCube m⟩ one_pos).comp ha_top
  simp only [Function.comp_def, one_mul, Real.one_rpow] at h0
  have hq : Tendsto (fun n ↦
      (((D n).card : ℝ) * P.real {ω | a n < R 0 ω}) *
        (P.real {ω | x * a n < ‖fun z : CubeIdx d m ↦ R z.1 ω‖} /
          P.real {ω | a n < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}) /
        (P.real {ω | a n < R 0 ω} /
          P.real {ω | a n < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}))
      atTop (𝓝 (x ^ (-α) / ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))) := by
    have hmul := (ha.mul h1).div h0 hΘ0.ne'
    rw [one_mul] at hmul
    exact hmul
  refine hq.congr' ?_
  filter_upwards [ha_top.eventually hrv_m.eventually_pos_norm,
    h0.eventually (lt_mem_nhds hΘ0)] with n hn_norm h0_pos
  have hn_R0 : P.real {ω | a n < R 0 ω} ≠ 0 := fun hz ↦ by
    rw [hz, zero_div] at h0_pos; exact lt_irrefl 0 h0_pos
  rw [show {ω | x * a n < ‖fun z : CubeIdx d m ↦ R z.1 ω‖} =
      {ω | a n * x < ‖fun z : CubeIdx d m ↦ R z.1 ω‖} by ext; simp [mul_comm]]
  field_simp [hn_R0, hn_norm.ne']

/-- Spatial average exceedance limit for any fixed finite pattern `S ⊆ B^{(m)}` shifted across
`D_n`, proved by truncation at `K` and countable grid discretization at mesh `K / (p + 1)`. -/
theorem tendsto_sum_fieldMaxGt_cube [NeZero d] [IsProbabilityMeasure P]
    {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    {R : (Fin d → ℤ) → Ω → ℝ} {α : ℝ} {Θ : ∀ m : ℕ, Measure (CubeSphere d m)}
    (hR_stat : IsStationaryField P R) (hR_rv : IsRegularlyVaryingField P R α Θ)
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY_stat : IsStationaryField P Y)
    (hY_mom : ∃ γ > α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < R 0 ω}) atTop (𝓝 1))
    (m : ℕ) (hΘ0 : 0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))
    {S : Finset (Fin d → ℤ)} (hS : S ⊆ latticeCube (0 : Fin d → ℤ) m) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n : ℕ ↦
        ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (S.image (· + v)) (a n * x)))
        atTop (𝓝 (x ^ (-α) *
          ((fieldLaw P Y)[fun y' ↦ ∫ θ, (weightedSpectralTerm S y' θ) ^ α ∂(Θ m) |
            strictFieldInvariantSigma d] y) /
          ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m))) := by
  classical
  let _ := hY_stat.isProbabilityMeasure_fieldLaw
  have hrv_m := isRegularlyVaryingField_iff.mp hR_rv m
  let _ := hrv_m.isProbabilityMeasure
  have hα : 0 < α := hrv_m.pos; obtain ⟨γ, hαγ, hYγ⟩ := hY_mom; have hγ_pos : 0 < γ := hα.trans hαγ
  let c₀ : ℝ := ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m)
  have hlaw_int {f : ((Fin d → ℤ) → ℝ) → ℝ} (hm : Measurable f)
      (hi : Integrable (fun ω ↦ f (fieldMap Y ω)) P) : Integrable f (fieldLaw P Y) := by
    rw [fieldLaw_def]
    exact (integrable_map_measure hm.aestronglyMeasurable hY_stat.aemeasurable_fieldMap).mpr hi
  have hnormCube_rpow_int : Integrable (fun ω ↦ (cubeNorm m (fieldMap Y ω)) ^ γ) P :=
    (integrable_finsetSum Finset.univ fun z : CubeIdx d m ↦ fun _ ↦ by
      have hid := ((hY_stat.identDistrib_zero z.1).comp
        (continuous_abs.measurable.pow_const γ)).integrable_iff.mpr hYγ
      exact hid).mono'
      (((measurable_cubeNorm d m).pow_const γ).comp_aemeasurable
        hY_stat.aemeasurable_fieldMap).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      have hcn_nn : 0 ≤ cubeNorm m (fieldMap Y ω) := norm_nonneg _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hcn_nn _)]
      obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun z : CubeIdx d m ↦ |Y z.1 ω|
      have hnorm_le : cubeNorm m (fieldMap Y ω) ≤ |Y z₀.1 ω| := by
        rw [cubeNorm, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro z; rw [← hz₀]; simpa [Real.norm_eq_abs, fieldMap_apply] using
          Finset.le_sup' (f := fun u : CubeIdx d m ↦ |Y u.1 ω|) (Finset.mem_univ z)
      exact (Real.rpow_le_rpow hcn_nn hnorm_le hγ_pos.le).trans
        (Finset.single_le_sum (f := fun z : CubeIdx d m ↦ |Y z.1 ω| ^ γ)
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ z₀)))
  obtain ⟨c_pot, hc_pot_pos, r₀_pot, _, hpot⟩ :=
    ProbabilityTheory.exists_nonneg_mul_tail_div_le_of_one_le
      (fun ω ↦ ‖fun z : CubeIdx d m ↦ R z.1 ω‖) hα hαγ hrv_m.isRegularlyVarying_norm
  have hg_tail_meas K : Measurable (cubeTailTrunc (d := d) m γ K) := Measurable.ite
    (measurableSet_Ici.preimage (measurable_cubeNorm d m))
    ((measurable_cubeNorm d m).pow_const γ) measurable_const
  have hg_tail_int K : Integrable (fun ω ↦ cubeTailTrunc m γ K (fieldMap Y ω)) P :=
    hnormCube_rpow_int.mono'
      ((hg_tail_meas K).comp_aemeasurable hY_stat.aemeasurable_fieldMap).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hcn_nn : 0 ≤ cubeNorm m (fieldMap Y ω) := norm_nonneg _
        dsimp [cubeTailTrunc]; split_ifs
        · exact (Real.norm_of_nonneg (Real.rpow_nonneg hcn_nn _)).le
        · rw [abs_zero]; exact Real.rpow_nonneg hcn_nn _)
  have hindCell_int K p (k : CubeIdx d m → ℤ) :
      Integrable (fun ω ↦ cubeCellInd K p k (fieldMap Y ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_cubeCellInd K p k).comp_aemeasurable
        hY_stat.aemeasurable_fieldMap).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by dsimp [cubeCellInd]; split_ifs <;> simp)
  have hcell_law_int K p (k : CubeIdx d m → ℤ) :=
    hlaw_int (measurable_cubeCellInd K p k) (hindCell_int K p k)
  let F (w : (Fin d → ℤ) → ℝ) := ∫ θ, (weightedSpectralTerm S w θ) ^ α ∂(Θ m)
  have hF_nn w : 0 ≤ F w :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (weightedSpectralTerm_nonneg _ _ _) _
  have hF_int : Integrable F (fieldLaw P Y) :=
    integrable_weightedSpectralTerm_integral_of_stationarity hY_stat hα hαγ hYγ (Θm := Θ m) S
  have hF_trunc_int K : Integrable (cubeTruncSpectral α (Θ m) S K) (fieldLaw P Y) :=
    hF_int.mono' (Measurable.ite (measurableSet_inCubeHalfOpenBox d m K)
      (measurable_weightedSpectralTerm_integral α (Θ m) S) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        dsimp [cubeTruncSpectral]; split_ifs
        · exact (Real.norm_of_nonneg (hF_nn w)).le
        · simp [hF_nn w])
  have hF_approx_int K p : Integrable (cubeGridApprox α (Θ m) S K p) (fieldLaw P Y) :=
    integrable_finsetSum _ fun k _ ↦ (hcell_law_int K p k).mul_const _
  let F_rem K w := F w - cubeTruncSpectral α (Θ m) S K w
  have h_ce_tail := ae_tendsto_condExp_zero_of_antitone (strictFieldInvariantSigma_le d)
    (fun K ↦ hlaw_int (hg_tail_meas K) (hg_tail_int K))
    (fun K ↦ Eventually.of_forall fun w ↦ by
      dsimp [cubeTailTrunc]; split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl)
    (fun K ↦ Eventually.of_forall fun _ ↦ by
      dsimp [cubeTailTrunc]; split_ifs with h1 h2 h2
      exacts [le_rfl, (h2 (by push_cast at h1; linarith)).elim, Real.rpow_nonneg (norm_nonneg _) _,
        le_rfl])
    (Eventually.of_forall fun w ↦ let ⟨B, hB⟩ := exists_nat_gt (cubeNorm m w)
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B, fun K hK ↦ by
        simp [cubeTailTrunc, not_le.mpr (hB.trans_le (Nat.cast_le.mpr hK))]⟩))
  have hF_rem_nn (K : ℕ) (w : (Fin d → ℤ) → ℝ) : 0 ≤ F_rem K w := by
    dsimp [F_rem, F, cubeTruncSpectral]; split_ifs
    · exact sub_self _ |>.ge
    · simpa using hF_nn w
  have h_ce_rem := ae_tendsto_condExp_zero_of_antitone (f := F_rem) (strictFieldInvariantSigma_le d)
    (fun K ↦ hF_int.sub (hF_trunc_int K))
    (fun K ↦ Eventually.of_forall (hF_rem_nn K))
    (fun K ↦ Eventually.of_forall fun w ↦ by
      dsimp [F_rem, cubeTruncSpectral]; split_ifs with h1 h2 h2
      · exact le_rfl
      · rw [sub_self, sub_zero]; exact hF_nn w
      · exact (h1 fun z ↦ ⟨by have := (h2 z).1; push_cast; linarith,
          by have := (h2 z).2; push_cast; linarith⟩).elim
      · exact le_rfl)
    (Eventually.of_forall fun w ↦ let ⟨B, hB⟩ := exists_nat_gt (cubeNorm m w)
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B, fun K hK ↦ by
        have hbox : inCubeHalfOpenBox (d := d) (m := m) K w := by
          intro z
          have hz := (pi_norm_lt_iff ((norm_nonneg _).trans_lt
            (hB.trans_le (Nat.cast_le.mpr hK)))).mp (hB.trans_le (Nat.cast_le.mpr hK)) z
          rw [Real.norm_eq_abs, abs_lt] at hz; exact ⟨hz.1.le, hz.2⟩
        simp [F_rem, F, cubeTruncSpectral, hbox]⟩))
  have h_ce_approx_eq : ∀ᵐ y ∂(fieldLaw P Y), ∀ K p : ℕ,
      (fieldLaw P Y)[cubeGridApprox α (Θ m) S K p | strictFieldInvariantSigma d] y =
        ∑ k ∈ cubeGridSet d m p,
          ((fieldLaw P Y)[cubeCellInd K p k | strictFieldInvariantSigma d] y) *
            F (cubeGridCorner K p k) := ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun p ↦ by
    have hsum_fn : cubeGridApprox α (Θ m) S K p =
        ∑ k ∈ cubeGridSet d m p, (F (cubeGridCorner K p k) • cubeCellInd K p k) := by
      ext w; simp [cubeGridApprox, F, Finset.sum_apply, smul_eq_mul, mul_comm]
    have h1 := condExp_finsetSum (μ := fieldLaw P Y) (s := cubeGridSet d m p)
      (f := fun k ↦ F (cubeGridCorner K p k) • cubeCellInd K p k)
      (fun k _ ↦ (hcell_law_int K p k).smul (F (cubeGridCorner K p k)))
      (strictFieldInvariantSigma d)
    have h2 : ∀ᵐ y ∂(fieldLaw P Y), ∀ k ∈ cubeGridSet d m p,
        (fieldLaw P Y)[F (cubeGridCorner K p k) • cubeCellInd K p k |
          strictFieldInvariantSigma d] y =
        ((fieldLaw P Y)[cubeCellInd K p k | strictFieldInvariantSigma d] y) *
          F (cubeGridCorner K p k) :=
      (ae_ball_iff (cubeGridSet d m p).countable_toSet).mpr fun k _ ↦
        (condExp_smul (μ := fieldLaw P Y) (F (cubeGridCorner K p k)) (cubeCellInd K p k)
          (strictFieldInvariantSigma d)).mono fun y hy ↦ by
          simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hy
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hsum_fn, hy1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ hy2 k hk
  have h_ce_cell_bounds : ∀ᵐ y ∂(fieldLaw P Y), ∀ K p : ℕ, 1 ≤ K →
      (∀ k, 0 ≤ (fieldLaw P Y)[cubeCellInd K p k | strictFieldInvariantSigma d] y) ∧
      ∑ k ∈ cubeGridSet d m p,
        (fieldLaw P Y)[cubeCellInd K p k | strictFieldInvariantSigma d] y ≤ 1 :=
    ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun p ↦ by
      by_cases hK1 : 1 ≤ K
      · have hce_le1 : (fieldLaw P Y)[∑ k ∈ cubeGridSet d m p, cubeCellInd K p k |
            strictFieldInvariantSigma d] ≤ᵐ[fieldLaw P Y] fun _ ↦ (1 : ℝ) :=
          (condExp_mono (integrable_finsetSum' _ fun k _ ↦ hcell_law_int K p k)
            (integrable_const 1) (Eventually.of_forall fun w ↦ by
              rw [Finset.sum_apply]; by_cases hwK : inCubeHalfOpenBox (d := d) (m := m) K w
              · obtain ⟨k₀, hk₀, hcell₀⟩ := (cubeGrid_partition K p hK1 w).1.mp hwK
                simpa using (sum_cubeCellInd_eq_single hK1 hk₀ hcell₀ fun _ ↦ (1 : ℝ)).le
              · simpa using
                  (sum_cubeCellInd_eq_zero hK1 hwK fun _ ↦ (1 : ℝ)).trans_le zero_le_one)).trans_eq
            (EventuallyEq.of_eq (condExp_const (strictFieldInvariantSigma_le d) (1 : ℝ)))
        have hnn_all : ∀ᵐ y ∂(fieldLaw P Y), ∀ k : CubeIdx d m → ℤ,
            0 ≤ (fieldLaw P Y)[cubeCellInd K p k | strictFieldInvariantSigma d] y :=
          ae_all_iff.mpr fun k ↦ condExp_nonneg (μ := fieldLaw P Y)
            (m := strictFieldInvariantSigma d)
            (Eventually.of_forall fun _ ↦ by dsimp [cubeCellInd]; split_ifs <;> positivity)
        have hsum_ce := condExp_finsetSum (μ := fieldLaw P Y) (s := cubeGridSet d m p)
          (f := fun k ↦ cubeCellInd K p k) (fun k _ ↦ hcell_law_int K p k)
          (strictFieldInvariantSigma d)
        filter_upwards [hnn_all, hsum_ce, hce_le1] with y hy_nn h1 h2 _
        exact ⟨hy_nn, by rw [← Finset.sum_apply, ← h1]; exact h2⟩
      · exact Eventually.of_forall fun _ hK1' ↦ (hK1 hK1').elim
  have h_ce_trunc_eq : ∀ᵐ y ∂(fieldLaw P Y), ∀ K : ℕ,
      (fieldLaw P Y)[cubeTruncSpectral α (Θ m) S K | strictFieldInvariantSigma d] y =
        (fieldLaw P Y)[F | strictFieldInvariantSigma d] y -
          (fieldLaw P Y)[F_rem K | strictFieldInvariantSigma d] y := ae_all_iff.mpr fun K ↦ by
    filter_upwards [condExp_sub hF_int (hF_trunc_int K) (strictFieldInvariantSigma d)] with y hy
    change (fieldLaw P Y)[F_rem K | strictFieldInvariantSigma d] y =
      (fieldLaw P Y)[F | strictFieldInvariantSigma d] y -
        (fieldLaw P Y)[cubeTruncSpectral α (Θ m) S K | strictFieldInvariantSigma d] y at hy
    linarith
  filter_upwards [ae_all_iff.mpr fun K ↦ lem_ergodicTheorem hgeom hY_stat (hg_tail_meas K)
      (hg_tail_int K), h_ce_tail,
    ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun k ↦
      lem_ergodicTheorem hgeom hY_stat (measurable_cubeCellInd K p k) (hindCell_int K p k),
    ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun hK1 : 1 ≤ K ↦
      ae_tendsto_condExp_cubeGridApprox (Θm := Θ m) hY_stat hα hS K hK1,
    ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun p ↦ abs_condExp_sub_le_condExp_abs
      (m₀ := strictFieldInvariantSigma d) (hF_approx_int K p) (hF_trunc_int K),
    h_ce_rem, h_ce_approx_eq, h_ce_cell_bounds, h_ce_trunc_eq,
    ae_all_iff.mpr fun K : ℕ ↦ condExp_nonneg (μ := fieldLaw P Y) (m := strictFieldInvariantSigma d)
      (f := F_rem K) (Eventually.of_forall (hF_rem_nn K))] with
    y hy_erg_tail hy_ce_tail hy_erg_cell hy_ce_approx hy_ce_abs_le hy_ce_rem hy_ce_approx_eq
    hy_ce_cell_bounds hy_ce_trunc_eq hy_ce_rem_nn x hx
  let CE (g : ((Fin d → ℤ) → ℝ) → ℝ) : ℝ := (fieldLaw P Y)[g | strictFieldInvariantSigma d] y
  let L_target : ℝ := x ^ (-α) * CE F / c₀
  let sum_n n := ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (S.image (· + v)) (a n * x))
  have hsum_rewrite {n : ℕ} (hD_pos : 0 < ((D n).card : ℝ)) : sum_n n = ((D n).card : ℝ)⁻¹ *
      ∑ v ∈ D n, ((D n).card : ℝ) *
        P.real (fieldMaxGt (fun u ω ↦ (fieldShift d v y) u * R u ω) S (a n * x)) := by
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hD_pos.ne']
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hset1 : fieldMaxGt (fun u ω ↦ y u * R u ω) (S.image (· + v)) (a n * x) =
        {ω | ∃ u ∈ S, a n * x < y (u + v) * R (u + v) ω} := by
      ext ω; simp only [mem_fieldMaxGt_iff, Finset.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hgt⟩ ↦ ⟨u, hu, hgt⟩,
        fun ⟨u, hu, hgt⟩ ↦ ⟨u + v, ⟨u, hu, rfl⟩, hgt⟩⟩
    have hset2 : {ω | ∃ u ∈ S, a n * x < y (u + v) * R u ω} =
        fieldMaxGt (fun u ω ↦ (fieldShift d v y) u * R u ω) S (a n * x) := by
      ext ω; simp [mem_fieldMaxGt_iff, fieldShift_apply, add_comm]
    rw [hset1, hR_stat.measureReal_finset_mul_gt_shift_eq S (fun u ↦ y (u + v)) v (a n * x), hset2]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hK_tail_lim : Tendsto (fun K ↦ c_pot * (x ^ (-α) / c₀) * CE (cubeTailTrunc m γ K))
      atTop (𝓝 0) := by
    simpa [mul_zero] using hy_ce_tail.const_mul (c_pot * (x ^ (-α) / c₀))
  have hK_rem_lim : Tendsto (fun K ↦ (x ^ (-α) / c₀) * CE (F_rem K)) atTop (𝓝 0) := by
    simpa [mul_zero] using hy_ce_rem.const_mul (x ^ (-α) / c₀)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (hK_tail_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and
    (hK_rem_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4)))
  let K : ℕ := max K₀ 1; have hK1 : 1 ≤ K := le_max_right K₀ 1
  obtain ⟨hK_tail_lt, hK_rem_lt⟩ := hK₀ K (le_max_left K₀ 1)
  let δ (p : ℕ) : ℝ := (K : ℝ) / ((p : ℝ) + 1); let ε₀ (p : ℕ) : ℝ := Real.sqrt (δ p)
  have hδ_pos p : 0 < δ p := by dsimp [δ]; positivity
  have hε₀_pos p : 0 < ε₀ p := Real.sqrt_pos.mpr (hδ_pos p)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε₀_lim : Tendsto ε₀ atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hδ_lim
    rw [Real.sqrt_zero] at h
    exact h
  have hratio_rpow : Tendsto (fun p : ℕ ↦ (ε₀ p / δ p) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp <|
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hε₀_lim (Eventually.of_forall hε₀_pos))).congr fun p ↦ by
        dsimp [ε₀]; rw [Real.sqrt_div_self]
  have hx_sub_lim : Tendsto (fun p : ℕ ↦ (x - ε₀ p) ^ (-α)) atTop (𝓝 (x ^ (-α))) :=
    ((Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).tendsto).comp
      (by simpa using tendsto_const_nhds.sub hε₀_lim)
  have hx_add_lim : Tendsto (fun p : ℕ ↦ (x + ε₀ p) ^ (-α)) atTop (𝓝 (x ^ (-α))) :=
    ((Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).tendsto).comp
      (by simpa using tendsto_const_nhds.add hε₀_lim)
  have h_approx_diff_lim : Tendsto (fun p : ℕ ↦
      |CE (cubeGridApprox α (Θ m) S K p) - CE (cubeTruncSpectral α (Θ m) S K)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy_ce_approx K hK1)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (hy_ce_abs_le K))
  have he1_lim : Tendsto (fun p ↦ ((x - ε₀ p) ^ (-α) - x ^ (-α)) *
      (CE (cubeTruncSpectral α (Θ m) S K) / c₀)) atTop (𝓝 0) := by
    simpa [sub_self, zero_mul] using
      (hx_sub_lim.sub (tendsto_const_nhds (x := x ^ (-α)))).mul_const
        (CE (cubeTruncSpectral α (Θ m) S K) / c₀)
  have he2_lim : Tendsto (fun p ↦ (x ^ (-α) - (x + ε₀ p) ^ (-α)) *
      (CE (cubeTruncSpectral α (Θ m) S K) / c₀)) atTop (𝓝 0) := by
    simpa [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := x ^ (-α))).sub hx_add_lim).mul_const
        (CE (cubeTruncSpectral α (Θ m) S K) / c₀)
  have he3_lim : Tendsto (fun p ↦ (x - ε₀ p) ^ (-α) * |CE (cubeGridApprox α (Θ m) S K p) -
      CE (cubeTruncSpectral α (Θ m) S K)| / c₀) atTop (𝓝 0) := by
    simpa using (hx_sub_lim.mul h_approx_diff_lim).div_const c₀
  have he4_lim : Tendsto (fun p ↦ (x + ε₀ p) ^ (-α) * |CE (cubeGridApprox α (Θ m) S K p) -
      CE (cubeTruncSpectral α (Θ m) S K)| / c₀) atTop (𝓝 0) := by
    simpa using (hx_add_lim.mul h_approx_diff_lim).div_const c₀
  have he5_lim : Tendsto (fun p ↦ (ε₀ p / δ p) ^ (-α) / c₀) atTop (𝓝 0) := by
    simpa using hratio_rpow.div_const c₀
  obtain ⟨p, hp⟩ := eventually_atTop.mp <|
    (hε₀_lim.eventually (Iio_mem_nhds (half_pos hx))).and <|
    (he1_lim.eventually (Iio_mem_nhds (by linarith : ε / 8 > 0))).and <|
    (he2_lim.eventually (Iio_mem_nhds (by linarith : ε / 8 > 0))).and <|
    (he3_lim.eventually (Iio_mem_nhds (by linarith : ε / 8 > 0))).and <|
    (he4_lim.eventually (Iio_mem_nhds (by linarith : ε / 8 > 0))).and <|
    he5_lim.eventually (Iio_mem_nhds (by linarith : ε / 8 > 0))
  obtain ⟨hε₀_half, he1_lt, he2_lt, he3_lt, he4_lt, he5_lt⟩ := hp p le_rfl
  have hx_sub_pos : 0 < x - ε₀ p := by linarith
  have hx_add_pos : 0 < x + ε₀ p := add_pos hx (hε₀_pos p)
  let U_p : ℝ := (x - ε₀ p) ^ (-α) * CE (cubeGridApprox α (Θ m) S K p) / c₀ +
    ((ε₀ p / δ p) ^ (-α) / c₀) + c_pot * (x ^ (-α) / c₀) * CE (cubeTailTrunc m γ K)
  let L_p : ℝ := (x + ε₀ p) ^ (-α) * CE (cubeGridApprox α (Θ m) S K p) / c₀ -
    ((ε₀ p / δ p) ^ (-α) / c₀)
  have hU_sub_L : U_p - L_target < 3 * ε / 4 := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_abs_self (CE (cubeGridApprox α (Θ m) S K p) - CE (cubeTruncSpectral α (Θ m) S K)))
      (Real.rpow_nonneg hx_sub_pos.le (-α))) hΘ0.le
    have h2 : 0 ≤ (x ^ (-α) / c₀) * CE (F_rem K) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg hx.le _) hΘ0.le) (hy_ce_rem_nn K)
    have hid : U_p - L_target =
        (x - ε₀ p) ^ (-α) *
          (CE (cubeGridApprox α (Θ m) S K p) - CE (cubeTruncSpectral α (Θ m) S K)) / c₀ +
        ((x - ε₀ p) ^ (-α) - x ^ (-α)) * (CE (cubeTruncSpectral α (Θ m) S K) / c₀) -
        (x ^ (-α) / c₀) * CE (F_rem K) + ((ε₀ p / δ p) ^ (-α) / c₀) +
        c_pot * (x ^ (-α) / c₀) * CE (cubeTailTrunc m γ K) := by
      dsimp [U_p, L_target, CE]; rw [hy_ce_trunc_eq K]; ring
    linarith
  have hL_sub_L : L_target - L_p < 3 * ε / 4 := by
    have h1 : (x + ε₀ p) ^ (-α) *
        (CE (cubeTruncSpectral α (Θ m) S K) - CE (cubeGridApprox α (Θ m) S K p)) / c₀ ≤
        (x + ε₀ p) ^ (-α) * |CE (cubeGridApprox α (Θ m) S K p) -
          CE (cubeTruncSpectral α (Θ m) S K)| / c₀ := by
      rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_abs_self _) (Real.rpow_nonneg hx_add_pos.le _)) hΘ0.le
    have hid : L_target - L_p =
        (x ^ (-α) - (x + ε₀ p) ^ (-α)) * (CE (cubeTruncSpectral α (Θ m) S K) / c₀) +
        (x ^ (-α) / c₀) * CE (F_rem K) + (x + ε₀ p) ^ (-α) *
        (CE (cubeTruncSpectral α (Θ m) S K) - CE (cubeGridApprox α (Θ m) S K p)) / c₀ +
        ((ε₀ p / δ p) ^ (-α) / c₀) := by
      dsimp [L_p, L_target, CE]; rw [hy_ce_trunc_eq K]; ring
    linarith
  let q_hi (k : CubeIdx d m → ℤ) (n : ℕ) : ℝ :=
    ((D n).card : ℝ) *
      P.real (fieldMaxGt (fun u ω ↦ cubeGridCorner K p k u * R u ω) S (a n * (x - ε₀ p))) +
    ((D n).card : ℝ) * P.real {ω | a n * (ε₀ p / δ p) < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}
  let q_lo (k : CubeIdx d m → ℤ) (n : ℕ) : ℝ :=
    ((D n).card : ℝ) *
      P.real (fieldMaxGt (fun u ω ↦ cubeGridCorner K p k u * R u ω) S (a n * (x + ε₀ p))) -
    ((D n).card : ℝ) * P.real {ω | a n * (ε₀ p / δ p) < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}
  let avg_cell (k : CubeIdx d m → ℤ) (n : ℕ) : ℝ :=
    ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, cubeCellInd K p k (fieldShift d v y)
  let avg_tail (n : ℕ) : ℝ :=
    ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, cubeTailTrunc m γ K (fieldShift d v y)
  let U_n (n : ℕ) : ℝ := (∑ k ∈ cubeGridSet d m p, avg_cell k n * q_hi k n) +
    c_pot * (((D n).card : ℝ) * P.real {ω | a n * x < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}) * avg_tail n
  let L_n (n : ℕ) : ℝ := ∑ k ∈ cubeGridSet d m p, avg_cell k n * q_lo k n
  have hcoeff_nn : 0 ≤ (ε₀ p / δ p) ^ (-α) / c₀ :=
    div_nonneg (Real.rpow_nonneg (div_nonneg (hε₀_pos p).le (hδ_pos p).le) _) hΘ0.le
  obtain ⟨hcell_nn, hcell_sum_le⟩ := hy_ce_cell_bounds K p hK1
  have hcell_sum_nn : 0 ≤ ∑ k ∈ cubeGridSet d m p, CE (cubeCellInd K p k) :=
    Finset.sum_nonneg fun k _ ↦ hcell_nn k
  let U_p' : ℝ := (x - ε₀ p) ^ (-α) * CE (cubeGridApprox α (Θ m) S K p) / c₀ +
    ((ε₀ p / δ p) ^ (-α) / c₀) * (∑ k ∈ cubeGridSet d m p, CE (cubeCellInd K p k)) +
    c_pot * (x ^ (-α) / c₀) * CE (cubeTailTrunc m γ K)
  let L_p' : ℝ := (x + ε₀ p) ^ (-α) * CE (cubeGridApprox α (Θ m) S K p) / c₀ -
    ((ε₀ p / δ p) ^ (-α) / c₀) * (∑ k ∈ cubeGridSet d m p, CE (cubeCellInd K p k))
  have hU_p'_le : U_p' ≤ U_p := by dsimp [U_p', U_p]; nlinarith
  have hL_p_le : L_p ≤ L_p' := by dsimp [L_p', L_p]; nlinarith
  have hsum_F_eq (r : ℝ) : (∑ k ∈ cubeGridSet d m p, CE (cubeCellInd K p k) *
      (r * F (cubeGridCorner K p k) / c₀)) = r * CE (cubeGridApprox α (Θ m) S K p) / c₀ := by
    dsimp [CE]; rw [hy_ce_approx_eq K p, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_tendsto (s : Finset (CubeIdx d m → ℤ))
      (f : (CubeIdx d m → ℤ) → ℕ → ℝ) (g : (CubeIdx d m → ℤ) → ℝ)
      (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
      Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hUn_lim : Tendsto U_n atTop (𝓝 U_p') := by
    have hsum_lim := (hsum_tendsto (cubeGridSet d m p) (fun k n ↦ avg_cell k n * q_hi k n)
      (fun k ↦ CE (cubeCellInd K p k) * ((x - ε₀ p) ^ (-α) * F (cubeGridCorner K p k) / c₀ +
        (ε₀ p / δ p) ^ (-α) / c₀)) fun k _ ↦ (hy_erg_cell K p k).mul <|
      (lem_fixedy hR_rv ha_top ha m hΘ0 hS (cubeGridCorner K p k) hx_sub_pos).add
        (tendsto_norm_cube_tail hR_rv ha_top ha m hΘ0 (div_pos (hε₀_pos p) (hδ_pos p)))).add <|
      (tendsto_const_nhds (x := c_pot).mul
        (tendsto_norm_cube_tail hR_rv ha_top ha m hΘ0 hx)).mul (hy_erg_tail K)
    refine hsum_lim.trans (by
      rw [show (∑ k ∈ cubeGridSet d m p, CE (cubeCellInd K p k) * ((x - ε₀ p) ^ (-α) *
          F (cubeGridCorner K p k) / c₀ + (ε₀ p / δ p) ^ (-α) / c₀)) +
          c_pot * (x ^ (-α) / c₀) * CE (cubeTailTrunc m γ K) = U_p' by
        dsimp [U_p']
        simp_rw [mul_add, Finset.sum_add_distrib, hsum_F_eq, ← Finset.sum_mul]
        ring])
  have hLn_lim : Tendsto L_n atTop (𝓝 L_p') := by
    have hsum_lim := hsum_tendsto (cubeGridSet d m p) (fun k n ↦ avg_cell k n * q_lo k n)
      (fun k ↦ CE (cubeCellInd K p k) * ((x + ε₀ p) ^ (-α) * F (cubeGridCorner K p k) / c₀ -
        (ε₀ p / δ p) ^ (-α) / c₀)) fun k _ ↦ (hy_erg_cell K p k).mul <|
      (lem_fixedy hR_rv ha_top ha m hΘ0 hS (cubeGridCorner K p k) hx_add_pos).sub
        (tendsto_norm_cube_tail hR_rv ha_top ha m hΘ0 (div_pos (hε₀_pos p) (hδ_pos p)))
    refine hsum_lim.trans (by
      rw [show (∑ k ∈ cubeGridSet d m p, CE (cubeCellInd K p k) * ((x + ε₀ p) ^ (-α) *
          F (cubeGridCorner K p k) / c₀ - (ε₀ p / δ p) ^ (-α) / c₀)) = L_p' by
        dsimp [L_p']
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_F_eq, ← Finset.sum_mul]
        ring])
  have hanx_top := ha_top.atTop_mul_const hx
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0,
    hanx_top.eventually_ge_atTop r₀_pot, hanx_top.eventually hrv_m.eventually_pos_norm,
    hUn_lim.eventually (Metric.ball_mem_nhds _ (by linarith : ε / 4 > 0)),
    hLn_lim.eventually (Metric.ball_mem_nhds _ (by linarith : ε / 4 > 0))]
    with n hD_pos hge_r0 hnorm_pos hUn_ball hLn_ball
  have hpoint (w : (Fin d → ℤ) → ℝ) :
      (∑ k ∈ cubeGridSet d m p, cubeCellInd K p k w * q_lo k n) ≤
        ((D n).card : ℝ) * P.real (fieldMaxGt (fun u ω ↦ w u * R u ω) S (a n * x)) ∧
      ((D n).card : ℝ) * P.real (fieldMaxGt (fun u ω ↦ w u * R u ω) S (a n * x)) ≤
        (∑ k ∈ cubeGridSet d m p, cubeCellInd K p k w * q_hi k n) +
          c_pot * (((D n).card : ℝ) * P.real {ω | a n * x < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}) *
            cubeTailTrunc m γ K w := by
    by_cases hwK : inCubeHalfOpenBox (d := d) (m := m) K w
    · obtain ⟨k₀, hk₀, hcell₀⟩ := (cubeGrid_partition K p hK1 w).1.mp hwK
      rw [sum_cubeCellInd_eq_single hK1 hk₀ hcell₀, sum_cubeCellInd_eq_single hK1 hk₀ hcell₀]
      have h_pert (u : Fin d → ℤ) (hu : u ∈ S) (ω : Ω)
          (hR_le : ‖fun z : CubeIdx d m ↦ R z.1 ω‖ ≤ a n * (ε₀ p / δ p)) :
          |w u * R u ω - cubeGridCorner K p k₀ u * R u ω| ≤ a n * ε₀ p := by
        rw [← sub_mul, abs_mul, cubeGridCorner, dite_eq_left (hS hu)]
        obtain ⟨hlo, hhi⟩ := hcell₀ ⟨u, hS hu⟩
        have hRu_le : |R u ω| ≤ a n * (ε₀ p / δ p) := by
          have hpi : |R u ω| ≤ ‖fun z : CubeIdx d m ↦ R z.1 ω‖ := by
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (fun z : CubeIdx d m ↦ R z.1 ω) ⟨u, hS hu⟩
          exact hpi.trans hR_le
        exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hRu_le (abs_nonneg _)
          (hδ_pos p).le).trans_eq (by have := (hδ_pos p).ne'; dsimp [δ]; field_simp [this])
      have hsub_pert (f₁ f₂ : (Fin d → ℤ) → ℝ) (r₁ r₂ : ℝ)
          (hstep : ∀ u ∈ S, ∀ ω, ‖fun z : CubeIdx d m ↦ R z.1 ω‖ ≤ a n * (ε₀ p / δ p) →
            r₁ < f₁ u * R u ω → r₂ < f₂ u * R u ω) :
          P.real (fieldMaxGt (fun u ω ↦ f₁ u * R u ω) S r₁) ≤
            P.real (fieldMaxGt (fun u ω ↦ f₂ u * R u ω) S r₂) +
            P.real {ω | a n * (ε₀ p / δ p) < ‖fun z : CubeIdx d m ↦ R z.1 ω‖} :=
        (measureReal_mono (fun ω hω ↦ by
          obtain ⟨u, hu, hgt⟩ := mem_fieldMaxGt_iff.mp hω
          exact (lt_or_ge (a n * (ε₀ p / δ p)) _).elim Or.inr
            fun hle ↦ Or.inl (mem_fieldMaxGt_iff.mpr ⟨u, hu, hstep u hu ω hle hgt⟩))
          (measure_ne_top P _)).trans (measureReal_union_le _ _)
      have hm_hi := hsub_pert w (cubeGridCorner K p k₀) (a n * x) (a n * (x - ε₀ p))
        fun u hu ω hle hgt ↦ by
          have := (abs_le.mp (h_pert u hu ω hle)).2; linarith [mul_sub (a n) x (ε₀ p)]
      have hm_lo := hsub_pert (cubeGridCorner K p k₀) w (a n * (x + ε₀ p)) (a n * x)
        fun u hu ω hle hgt ↦ by
          have := (abs_le.mp (h_pert u hu ω hle)).1; linarith [mul_add (a n) x (ε₀ p)]
      have htail_nn : 0 ≤ c_pot * (((D n).card : ℝ) *
          P.real {ω | a n * x < ‖fun z : CubeIdx d m ↦ R z.1 ω‖}) * cubeTailTrunc m γ K w := by
        have ht : 0 ≤ cubeTailTrunc m γ K w := by
          dsimp [cubeTailTrunc]; split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
        exact mul_nonneg (mul_nonneg hc_pot_pos.le (mul_nonneg hD_pos.le measureReal_nonneg)) ht
      dsimp [q_lo, q_hi]; exact ⟨by nlinarith, by nlinarith⟩
    · have hw_ge_K : (K : ℝ) ≤ cubeNorm m w := cubeNorm_ge_of_not_inCubeHalfOpenBox hwK
      have hw_ge1 : (1 : ℝ) ≤ cubeNorm m w := (Nat.one_le_cast.mpr hK1).trans hw_ge_K
      rw [sum_cubeCellInd_eq_zero hK1 hwK, sum_cubeCellInd_eq_zero hK1 hwK, zero_add,
        show cubeTailTrunc m γ K w = (cubeNorm m w) ^ γ by simp [cubeTailTrunc, hw_ge_K]]
      have hsub_norm : fieldMaxGt (fun u ω ↦ w u * R u ω) S (a n * x) ⊆
          {ω | a n * x < cubeNorm m w * ‖fun z : CubeIdx d m ↦ R z.1 ω‖} := fun ω hω ↦ by
        obtain ⟨u, hu, hgt⟩ := mem_fieldMaxGt_iff.mp hω
        exact hgt.trans_le <|
          ((le_abs_self _).trans_eq (abs_mul _ _)).trans <| mul_le_mul
            (by simpa [cubeNorm, Real.norm_eq_abs] using
              norm_le_pi_norm (fun z : CubeIdx d m ↦ w z.1) ⟨u, hS hu⟩)
            (by simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (fun z : CubeIdx d m ↦ R z.1 ω) ⟨u, hS hu⟩)
            (abs_nonneg _) (zero_le_one.trans hw_ge1)
      have hpot_mul := (div_le_iff₀ hnorm_pos).mp (hpot (a n * x) hge_r0 (cubeNorm m w) hw_ge1)
      exact ⟨mul_nonneg hD_pos.le measureReal_nonneg,
        (mul_le_mul_of_nonneg_left
          ((measureReal_mono hsub_norm (measure_ne_top P _)).trans hpot_mul)
          hD_pos.le).trans_eq (by ring)⟩
  have hsum_comm_eq (f : (CubeIdx d m → ℤ) → ℝ) :
      (∑ k ∈ cubeGridSet d m p, avg_cell k n * f k) = ((D n).card : ℝ)⁻¹ *
        ∑ v ∈ D n, ∑ k ∈ cubeGridSet d m p, cubeCellInd K p k (fieldShift d v y) * f k := by
    dsimp [avg_cell]; simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hsum_lo_le : L_n n ≤ sum_n n := by
    rw [hsum_rewrite hD_pos]; dsimp [L_n]; rw [hsum_comm_eq]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ ↦ (hpoint (fieldShift d v y)).1) (inv_nonneg.mpr hD_pos.le)
  have hsum_le_hi : sum_n n ≤ U_n n := by
    rw [hsum_rewrite hD_pos]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ (hpoint (fieldShift d v y)).2)
      (inv_nonneg.mpr hD_pos.le)).trans_eq ?_
    dsimp [U_n, avg_tail]; rw [Finset.sum_add_distrib, mul_add, hsum_comm_eq]
    congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  rw [Real.dist_eq, abs_lt] at hUn_ball hLn_ball
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Fixed-neighborhood conditional extremal index limit (Appendix B, Lemma 11
`\label{lem:extremalindexgivenyfixedm}`). -/
theorem lem_extremalIndexGivenYFixedM [NeZero d] [IsProbabilityMeasure P]
    {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (lo : LinearOrder (Fin d → ℤ)) (hlo : IsTranslationInvariantLinearOrder lo)
    {R : (Fin d → ℤ) → Ω → ℝ} {α : ℝ} {Θ : ∀ m : ℕ, Measure (CubeSphere d m)}
    (hR_stat : IsStationaryField P R) (hR_rv : IsRegularlyVaryingField P R α Θ)
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY_stat : IsStationaryField P Y)
    (hY_mom : ∃ γ > α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < R 0 ω}) atTop (𝓝 1))
    (m : ℕ) (hΘ0 : 0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        (P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (insert v (futureLocalBox lo m v)) (a n * x)) -
         P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (futureLocalBox lo m v) (a n * x))))
        atTop (𝓝 (x ^ (-α) * etaField P Y lo m α (Θ m) y)) := by
  have hrv_m := isRegularlyVaryingField_iff.mp hR_rv m
  let _ := hrv_m.isProbabilityMeasure
  have hα := hrv_m.pos
  have hsub_flb : futureLocalBox lo m 0 ⊆ latticeCube (0 : Fin d → ℤ) m :=
    fun _ hz ↦ (mem_futureLocalBox_iff.mp hz).1
  filter_upwards [tendsto_sum_fieldMaxGt_cube hgeom hR_stat hR_rv hY_stat hY_mom ha_top ha m hΘ0
      (Finset.insert_subset (zero_mem_latticeCube m) hsub_flb),
    tendsto_sum_fieldMaxGt_cube hgeom hR_stat hR_rv hY_stat hY_mom ha_top ha m hΘ0 hsub_flb,
    condExp_sub (integrable_weightedSpectralTerm_integral_of_stationarity hY_stat hα
        hY_mom.choose_spec.1 hY_mom.choose_spec.2 (Θm := Θ m) (insert 0 (futureLocalBox lo m 0)))
      (integrable_weightedSpectralTerm_integral_of_stationarity hY_stat hα
        hY_mom.choose_spec.1 hY_mom.choose_spec.2 (Θm := Θ m) (futureLocalBox lo m 0))
      (strictFieldInvariantSigma d)] with y hy1 hy0 hce x hx
  have h_eq_lhs : (fun n : ℕ ↦ ∑ v ∈ D n,
      (P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (insert v (futureLocalBox lo m v)) (a n * x)) -
       P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (futureLocalBox lo m v) (a n * x)))) =
      (fun n : ℕ ↦ (∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ y u * R u ω)
          ((insert 0 (futureLocalBox lo m 0)).image (· + v)) (a n * x))) -
        (∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ y u * R u ω)
          ((futureLocalBox lo m 0).image (· + v)) (a n * x)))) :=
    funext fun _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.image_insert, zero_add, ← futureLocalBox_eq_image_zero hlo m v]
  have hscm : spectralClusterMoment lo m α (Θ m) = fun y' ↦
      (∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y' θ) ^ α ∂(Θ m)) -
      (∫ θ, (weightedSpectralTerm (futureLocalBox lo m 0) y' θ) ^ α ∂(Θ m)) :=
    funext fun y' ↦ spectralClusterMoment_eq_sub hα y'
  rw [h_eq_lhs, show x ^ (-α) * etaField P Y lo m α (Θ m) y =
      x ^ (-α) * ((fieldLaw P Y)[fun y' ↦
        ∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y' θ) ^ α ∂(Θ m) |
          strictFieldInvariantSigma d] y) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m) -
      x ^ (-α) * ((fieldLaw P Y)[fun y' ↦
        ∫ θ, (weightedSpectralTerm (futureLocalBox lo m 0) y' θ) ^ α ∂(Θ m) |
          strictFieldInvariantSigma d] y) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θ m) by
    rw [etaField_def, hscm]
    change x ^ (-α) * ((fieldLaw P Y)[(fun y' ↦
        ∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y' θ) ^ α ∂(Θ m)) -
      (fun y' ↦ ∫ θ, (weightedSpectralTerm (futureLocalBox lo m 0) y' θ) ^ α ∂(Θ m)) |
        strictFieldInvariantSigma d] y / _) = _
    rw [hce, Pi.sub_apply]; ring]
  exact (hy1 x hx).sub (hy0 x hx)
end FixedMClusterLimit
end Papers.arxiv_2301_10113
