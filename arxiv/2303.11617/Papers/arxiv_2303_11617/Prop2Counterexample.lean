module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.NetworkApproximation
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.CantorSet

/-!
# Counterexample to Proposition 2 Without Lipschitz Continuity of `σ`

Formalization of the Cantor-inverse counterexample showing that Proposition 2
of Magueresse and Badia (`arXiv:2303.11617v3`) requires Lipschitz continuity (local absolute
continuity) of the activation `σ`, rather than only continuity, almost-everywhere
differentiability, and bounded `σ'`.

## Main declarations

- `cantorPlusId`, `cantorPlusIdInv`, `cantorPlusIdCantorImage`: the strictly increasing
  homeomorphism `t ↦ t + C(t)`, its `1`-Lipschitz inverse on `[0, 2]`, and the fat Cantor-type
  image `φ(cantorSet)` of Lebesgue measure `1`.
- `not_differentiableAt_cantorFunction_of_mem_cantorSet`: non-differentiability of
  `cantorFunction` at every point of `cantorSet`.
- `cantorInverseSigma`: explicit activation `σ = σ_L + σ_R` satisfying continuity, `0 ≤ σ ≤ 2`,
  almost-everywhere differentiability, and `|deriv σ x| ≤ 2` everywhere on `ℝ`.
- `cantorCounterexampleANN`, `not_bdd_fderiv_twoLayer_cantorInverseSigma`,
  `prop2_counterexample_without_lipschitz`: explicit depth-3 two-hidden-layer `NeuralNetwork.ANN`
  (`dims = [1, 1, 1, 1]`) whose gradient `L^∞((0, 1))` norm is `⊤`.

## Source correspondence

- Section 5.3 (`5.decomposition.tex`) and Section 9.6 (`9.proofs.tex`): counterexample to step
  *(iii)* when `σ` is not Lipschitz.

## Formalization Notes

In `arXiv:2303.11617v3` (`5.decomposition.tex` L98–106), `\label{prop:nns}` omits Lipschitz
continuity of `σ`. Theorem `prop2_counterexample_without_lipschitz` exhibits a continuous,
bounded, almost-everywhere differentiable `σ` with `‖σ'‖_{L^∞(ℝ)} ≤ 2` for which a depth-3
`[1, 1, 1, 1]` network has `‖∇u_σ‖_{L^∞((0, 1))} = ⊤`; see `NetworkApproximation.lean` for the
repaired statement under `LipschitzWith K_σ σ`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

/-! ### Canonical Cantor-Plus-Identity Bijection and its `1`-Lipschitz Inverse -/

section CantorPlusId

private lemma dist_eq_sub_of_le {a b : ℝ} (h : a ≤ b) : dist a b = b - a := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Strictly increasing homeomorphism `φ(t) = t + C(t)` built from the Cantor–Lebesgue
function `TauCeti.cantorFunction`. -/
def cantorPlusId (t : ℝ) : ℝ := t + TauCeti.cantorFunction t

theorem cantorPlusId_def (t : ℝ) : cantorPlusId t = t + TauCeti.cantorFunction t := rfl

theorem strictMono_cantorPlusId : StrictMono cantorPlusId := fun _ _ h ↦
  add_lt_add_of_lt_of_le h (TauCeti.monotone_cantorFunction h.le)

theorem continuous_cantorPlusId : Continuous cantorPlusId :=
  continuous_id.add TauCeti.continuous_cantorFunction

@[simp] theorem cantorPlusId_zero : cantorPlusId 0 = 0 := by simp [cantorPlusId_def]

@[simp] theorem cantorPlusId_one : cantorPlusId 1 = 2 := by simp [cantorPlusId_def]; norm_num

theorem sub_le_cantorPlusId_sub {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    t₂ - t₁ ≤ cantorPlusId t₂ - cantorPlusId t₁ := by
  have hc := TauCeti.monotone_cantorFunction h; simp only [cantorPlusId_def]; linarith

theorem cantorPlusId_surjective : Function.Surjective cantorPlusId := fun y ↦ by
  let a : ℝ := min 0 (y - 1); let b : ℝ := max 1 y
  have hab : a ≤ b := (min_le_left 0 (y - 1)).trans (zero_le_one.trans (le_max_left 1 y))
  have ha : cantorPlusId a ≤ y := by
    rw [cantorPlusId_def, TauCeti.cantorFunction_of_nonpos (min_le_left 0 (y - 1)), add_zero]
    exact (min_le_right 0 (y - 1)).trans (by linarith)
  have hb : y ≤ cantorPlusId b := by
    rw [cantorPlusId_def, TauCeti.cantorFunction_of_one_le (le_max_left 1 y)]
    linarith [le_max_right 1 y]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab continuous_cantorPlusId.continuousOn ⟨ha, hb⟩
  exact ⟨t, ht⟩

/-- Order-preserving bijection `ℝ ≃ ℝ` induced by `cantorPlusId`. -/
def cantorPlusIdEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective cantorPlusId ⟨strictMono_cantorPlusId.injective, cantorPlusId_surjective⟩

private lemma cantorPlusId_equiv_symm (y : ℝ) : cantorPlusId (cantorPlusIdEquiv.symm y) = y :=
  cantorPlusIdEquiv.apply_symm_apply y

private lemma equiv_symm_cantorPlusId (t : ℝ) : cantorPlusIdEquiv.symm (cantorPlusId t) = t :=
  cantorPlusIdEquiv.symm_apply_apply t

private lemma equiv_symm_mono : Monotone cantorPlusIdEquiv.symm := fun y₁ y₂ h ↦ by
  by_contra hlt
  have h1 := strictMono_cantorPlusId (not_le.mp hlt)
  rw [cantorPlusId_equiv_symm, cantorPlusId_equiv_symm] at h1
  exact h.not_gt h1

/-- Clamped `1`-Lipschitz inverse `ψ : ℝ → [0, 1]` of `cantorPlusId` on `[0, 2]`, equal to `0` on
`(-∞, 0]` and `1` on `[2, ∞)`. -/
def cantorPlusIdInv (y : ℝ) : ℝ := min 1 (max 0 (cantorPlusIdEquiv.symm y))

theorem cantorPlusIdInv_of_nonpos {y : ℝ} (hy : y ≤ 0) : cantorPlusIdInv y = 0 := by
  have hle : cantorPlusIdEquiv.symm y ≤ 0 := by
    rw [← equiv_symm_cantorPlusId 0, cantorPlusId_zero]; exact equiv_symm_mono hy
  simp [cantorPlusIdInv, max_eq_left hle]

theorem cantorPlusIdInv_of_two_le {y : ℝ} (hy : 2 ≤ y) : cantorPlusIdInv y = 1 := by
  have hle : 1 ≤ cantorPlusIdEquiv.symm y := by
    rw [← equiv_symm_cantorPlusId 1, cantorPlusId_one]; exact equiv_symm_mono hy
  simp [cantorPlusIdInv, max_eq_right (zero_le_one.trans hle), min_eq_left hle]

theorem cantorPlusIdInv_mem_Icc (y : ℝ) : cantorPlusIdInv y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

theorem cantorPlusIdInv_cantorPlusId {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cantorPlusIdInv (cantorPlusId t) = t := by
  simp [cantorPlusIdInv, equiv_symm_cantorPlusId, max_eq_right ht.1, min_eq_right ht.2]

theorem cantorPlusId_cantorPlusIdInv {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    cantorPlusId (cantorPlusIdInv y) = y := by
  have h0 : 0 ≤ cantorPlusIdEquiv.symm y := by
    rw [← equiv_symm_cantorPlusId 0, cantorPlusId_zero]; exact equiv_symm_mono hy.1
  have h1 : cantorPlusIdEquiv.symm y ≤ 1 := by
    rw [← equiv_symm_cantorPlusId 1, cantorPlusId_one]; exact equiv_symm_mono hy.2
  simp [cantorPlusIdInv, max_eq_right h0, min_eq_right h1, cantorPlusId_equiv_symm]

theorem monotone_cantorPlusIdInv : Monotone cantorPlusIdInv := fun _ _ h ↦
  min_le_min le_rfl (max_le_max le_rfl (equiv_symm_mono h))

theorem lipschitzWith_cantorPlusIdInv : LipschitzWith 1 cantorPlusIdInv := by
  have hstep : ∀ a b : ℝ, a ≤ b → dist (cantorPlusIdInv a) (cantorPlusIdInv b) ≤ 1 * dist a b :=
    fun a b h ↦ by
      have huv := equiv_symm_mono h
      have hraw : cantorPlusIdEquiv.symm b - cantorPlusIdEquiv.symm a ≤ b - a := by
        have := sub_le_cantorPlusId_sub huv
        rwa [cantorPlusId_equiv_symm, cantorPlusId_equiv_symm] at this
      have hclamp : cantorPlusIdInv b - cantorPlusIdInv a ≤
          cantorPlusIdEquiv.symm b - cantorPlusIdEquiv.symm a := by
        dsimp only [cantorPlusIdInv]; simp only [min_def, max_def]; split_ifs <;> linarith [huv]
      rw [dist_eq_sub_of_le (monotone_cantorPlusIdInv h), dist_eq_sub_of_le h, one_mul]
      exact hclamp.trans hraw
  refine lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one]
  rcases le_total y₁ y₂ with h | h
  · exact hstep y₁ y₂ h
  · rw [dist_comm, dist_comm y₁ y₂]; exact hstep y₂ y₁ h

theorem continuous_cantorPlusIdInv : Continuous cantorPlusIdInv :=
  lipschitzWith_cantorPlusIdInv.continuous

/-- The image `φ(cantorSet) ⊆ [0, 2]` of the Cantor set under `cantorPlusId`. -/
def cantorPlusIdCantorImage : Set ℝ := cantorPlusId '' cantorSet

theorem cantorPlusIdCantorImage_subset : cantorPlusIdCantorImage ⊆ Set.Icc 0 2 := by
  rintro _ ⟨t, ht, rfl⟩; have hIcc := cantorSet_subset_unitInterval ht
  exact ⟨cantorPlusId_zero ▸ strictMono_cantorPlusId.monotone hIcc.1,
    cantorPlusId_one ▸ strictMono_cantorPlusId.monotone hIcc.2⟩

theorem isClosed_cantorPlusIdCantorImage : IsClosed cantorPlusIdCantorImage :=
  (isCompact_cantorSet.image continuous_cantorPlusId).isClosed

theorem measurableSet_cantorPlusIdCantorImage : MeasurableSet cantorPlusIdCantorImage :=
  isClosed_cantorPlusIdCantorImage.measurableSet

theorem hasDerivAt_cantorPlusIdInv_of_notMem {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 2 \ cantorPlusIdCantorImage) :
    HasDerivAt cantorPlusIdInv 1 y := by
  let t : ℝ := cantorPlusIdInv y
  have hy_eq : cantorPlusId t = y := cantorPlusId_cantorPlusIdInv (Set.Ioo_subset_Icc_self hy.1)
  have ht_not : t ∉ cantorSet := fun htC ↦ hy.2 ⟨t, htC, hy_eq⟩
  have hev : cantorPlusIdInv =ᶠ[𝓝 y] fun z ↦ z - TauCeti.cantorFunction t := by
    filter_upwards [isOpen_Ioo.mem_nhds hy.1,
      continuous_cantorPlusIdInv.continuousAt.tendsto.eventually
        (TauCeti.cantorFunction_eventuallyEq_of_notMem ht_not)] with z hzIoo hcz
    have hphi := cantorPlusId_cantorPlusIdInv (Set.Ioo_subset_Icc_self hzIoo)
    rw [cantorPlusId_def, show TauCeti.cantorFunction (cantorPlusIdInv z) =
      TauCeti.cantorFunction t from hcz] at hphi
    linarith
  exact ((hasDerivAt_id' y).sub_const (TauCeti.cantorFunction t)).congr_of_eventuallyEq hev

theorem ae_hasDerivAt_cantorPlusIdInv_image :
    ∀ᵐ y ∂(volume.restrict cantorPlusIdCantorImage), HasDerivAt cantorPlusIdInv 0 y := by
  rw [ae_restrict_iff' measurableSet_cantorPlusIdCantorImage]
  filter_upwards [lipschitzWith_cantorPlusIdInv.ae_differentiableAt,
    ae_deriv_eq_zero_of_preimage_null TauCeti.volume_cantorSet] with y hdiff hst hyim
  obtain ⟨t, htC, rfl⟩ := hyim
  have hyC : cantorPlusIdInv (cantorPlusId t) ∈ cantorSet := by
    rwa [cantorPlusIdInv_cantorPlusId (cantorSet_subset_unitInterval htC)]
  exact (hst hdiff hyC) ▸ hdiff.hasDerivAt

theorem intervalIntegral_deriv_cantorPlusIdInv :
    (∫ y in (0 : ℝ)..2, deriv cantorPlusIdInv y) = 1 := by
  have hac : AbsolutelyContinuousOnInterval cantorPlusIdInv 0 2 :=
    lipschitzWith_cantorPlusIdInv.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [hac.integral_deriv_eq_sub, cantorPlusIdInv_of_two_le le_rfl,
    cantorPlusIdInv_of_nonpos le_rfl, sub_zero]

theorem volume_Ioo_sdiff_cantorPlusIdCantorImage :
    volume (Set.Ioo (0 : ℝ) 2 \ cantorPlusIdCantorImage) = 1 := by
  let G : Set ℝ := Set.Ioo (0 : ℝ) 2 \ cantorPlusIdCantorImage
  have hae_im : ∀ᵐ y ∂volume, y ∈ cantorPlusIdCantorImage → deriv cantorPlusIdInv y = 0 := by
    have h := ae_hasDerivAt_cantorPlusIdInv_image
    rw [ae_restrict_iff' measurableSet_cantorPlusIdCantorImage] at h
    exact h.mono fun y hy him ↦ (hy him).deriv
  have hae_eq : deriv cantorPlusIdInv =ᵐ[volume.restrict (Set.Ioc 0 2)]
      G.indicator (fun _ ↦ (1 : ℝ)) := by
    change ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 2)),
      deriv cantorPlusIdInv y = G.indicator (fun _ ↦ (1 : ℝ)) y
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_im, compl_mem_ae_iff.mpr Real.volume_singleton] with y hym hne hyIoc
    have hyIoo : y ∈ Set.Ioo (0 : ℝ) 2 := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
    by_cases him : y ∈ cantorPlusIdCantorImage
    · rw [Set.indicator_of_notMem fun hG : y ∈ G ↦ hG.2 him, hym him]
    · have hmem : y ∈ G := ⟨hyIoo, him⟩
      rw [Set.indicator_of_mem hmem, (hasDerivAt_cantorPlusIdInv_of_notMem hmem).deriv]
  have hG_meas : MeasurableSet G := measurableSet_Ioo.diff measurableSet_cantorPlusIdCantorImage
  have hint : volume.real G = 1 := by
    calc volume.real G
        = ∫ y in G, (1 : ℝ) ∂volume := by simp
      _ = ∫ y in Set.Ioc 0 2, G.indicator (fun _ ↦ (1 : ℝ)) y ∂volume := by
          rw [setIntegral_indicator hG_meas,
            Set.inter_eq_right.mpr (Set.sdiff_subset.trans Set.Ioo_subset_Ioc_self)]
      _ = ∫ y in Set.Ioc 0 2, deriv cantorPlusIdInv y ∂volume := integral_congr_ae hae_eq.symm
      _ = ∫ y in (0 : ℝ)..2, deriv cantorPlusIdInv y :=
          (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)).symm
      _ = 1 := intervalIntegral_deriv_cantorPlusIdInv
  have hfin : volume G ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt (by simp)).ne
  rw [← ENNReal.ofReal_toReal hfin]; exact congrArg ENNReal.ofReal hint |>.trans ENNReal.ofReal_one

private lemma volume_cantorPlusIdCantorImage_inter_Ioo :
    volume (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) = 1 := by
  have hIoo := (measure_sdiff_add_inter (μ := volume) (Set.Ioo (0 : ℝ) 2)
    measurableSet_cantorPlusIdCantorImage).symm
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_ofNat, volume_Ioo_sdiff_cantorPlusIdCantorImage,
    show (2 : ℝ≥0∞) = 1 + 1 by norm_num] at hIoo
  rw [Set.inter_comm]
  exact ((ENNReal.add_right_inj ENNReal.one_ne_top).mp hIoo).symm

theorem volume_cantorPlusIdCantorImage : volume cantorPlusIdCantorImage = 1 := by
  have hinter := volume_cantorPlusIdCantorImage_inter_Ioo
  have hcov : cantorPlusIdCantorImage ⊆
      (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) ∪ ({0, 2} : Set ℝ) := fun y hy ↦ by
    have hIcc := cantorPlusIdCantorImage_subset hy
    rcases eq_or_lt_of_le hIcc.1 with rfl | h0; · exact Or.inr (Set.mem_insert 0 _)
    rcases eq_or_lt_of_le hIcc.2 with rfl | h2; · exact Or.inr (Set.mem_insert_of_mem 0 rfl)
    exact Or.inl ⟨hy, h0, h2⟩
  have hnull : volume ({0, 2} : Set ℝ) = 0 :=
    (Set.finite_insert.mpr (Set.finite_singleton _)).measure_zero volume
  refine le_antisymm ?_ (hinter ▸ measure_mono Set.inter_subset_left)
  calc volume cantorPlusIdCantorImage
      ≤ volume ((cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) ∪ ({0, 2} : Set ℝ)) :=
        measure_mono hcov
    _ ≤ volume (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) + volume ({0, 2} : Set ℝ) :=
        measure_union_le _ _
    _ = 1 := by rw [hinter, hnull, add_zero]

end CantorPlusId

/-! ### Non-Differentiability of `cantorFunction` on `cantorSet` and `cantorInverseSigma` -/

section CounterexampleActivation

/-- The Cantor–Lebesgue function is nowhere differentiable on the Cantor set. -/
theorem not_differentiableAt_cantorFunction_of_mem_cantorSet {t : ℝ} (ht : t ∈ cantorSet) :
    ¬ DifferentiableAt ℝ TauCeti.cantorFunction t := by
  intro hdiff
  let L : ℝ := deriv TauCeti.cantorFunction t
  have hbound : ∀ᶠ y in 𝓝 t,
      |TauCeti.cantorFunction y - TauCeti.cantorFunction t| ≤ (|L| + 1) * |y - t| := by
    filter_upwards [(hdiff.hasDerivAt.isLittleO).bound zero_lt_one] with y hy
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hy
    calc |TauCeti.cantorFunction y - TauCeti.cantorFunction t|
        ≤ |TauCeti.cantorFunction y - TauCeti.cantorFunction t - (y - t) * L| + |(y - t) * L| := by
          simpa using abs_sub_le (TauCeti.cantorFunction y - TauCeti.cantorFunction t)
            ((y - t) * L) 0
      _ ≤ |y - t| + |y - t| * |L| := by rw [abs_mul]; linarith
      _ = (|L| + 1) * |y - t| := by ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hbound
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨t, ht⟩
  have ht_eq : (cantorSetEquivNatToBool.symm s : ℝ) = t := by simp [s]
  have hpow3 : Tendsto (fun m : ℕ ↦ (3⁻¹ : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow32 : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m, hm1, hm2⟩ := ((hpow3.eventually (gt_mem_nhds hδ)).and
    (hpow32.eventually (eventually_gt_atTop (2 * (|L| + 1))))).exists
  let s' : ℕ → Bool := fun i ↦ if i = m then !(s i) else s i
  let t' : ℝ := (cantorSetEquivNatToBool.symm s' : ℝ)
  let a : ℕ → Fin 3 := fun i ↦ cond (s i) 2 0
  let a' : ℕ → Fin 3 := fun i ↦ cond (s' i) 2 0
  have hdist_x : |t' - t| ≤ (3⁻¹ : ℝ) ^ m := by
    have ht_of : t = Real.ofDigits a := by rw [← ht_eq]; rfl
    have ht'_of : t' = Real.ofDigits a' := rfl
    rw [ht_of, ht'_of]
    refine (Real.abs_ofDigits_sub_ofDigits_le fun i hi ↦ ?_).trans_eq (inv_pow (3 : ℝ) m).symm
    simp only [a, a', s', hi.ne, ↓reduceIte]
  let b : ℕ → Fin 2 := fun i ↦ cond (s i) 1 0
  let b' : ℕ → Fin 2 := fun i ↦ cond (s' i) 1 0
  have hdist_y : |TauCeti.cantorFunction t' - TauCeti.cantorFunction t| = (2⁻¹ : ℝ) ^ (m + 1) := by
    have hct : TauCeti.cantorFunction t = Real.ofDigits b :=
      TauCeti.cantorFunction_of_mem_cantorSet ht
    have hct' : TauCeti.cantorFunction t' = Real.ofDigits b' :=
      TauCeti.cantorFunction_cantorSetEquivNatToBool_symm s'
    rw [hct', hct, Real.ofDigits, Real.ofDigits,
      ← (Real.summable_ofDigitsTerm (digits := b')).tsum_sub Real.summable_ofDigitsTerm,
      tsum_eq_single m (fun i hi ↦ by simp [b, b', s', hi, Real.ofDigitsTerm]),
      Real.ofDigitsTerm, Real.ofDigitsTerm]
    cases hsm : s m <;> simp [b, b', s', hsm, inv_pow, abs_of_nonneg]
  have hball_t' : |TauCeti.cantorFunction t' - TauCeti.cantorFunction t| ≤ (|L| + 1) * |t' - t| :=
    hball t' (by rw [Metric.mem_ball, Real.dist_eq]; exact hdist_x.trans_lt hm1)
  have hstrict : (|L| + 1) * (3⁻¹ : ℝ) ^ m < (2⁻¹ : ℝ) ^ (m + 1) := by
    have hprod : (3 / 2 : ℝ) ^ m * (3⁻¹ : ℝ) ^ m = (2⁻¹ : ℝ) ^ m := by rw [← mul_pow]; norm_num
    have hmul' := mul_lt_mul_of_pos_right hm2 (by positivity : (0 : ℝ) < (3⁻¹ : ℝ) ^ m)
    rw [hprod] at hmul'; rw [pow_succ]; linarith
  have hmul := mul_le_mul_of_nonneg_left hdist_x (by positivity : 0 ≤ |L| + 1)
  linarith

/-- Left endpoint `2^{-(n+1)}` of the `n`-th Cantor-inverse block in `(0, 3/4]`. -/
def blockLeft (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n + 1)

/-- Right endpoint `2^{-(n+1)} + 2 * 8^{-(n+1)}` of the `n`-th Cantor-inverse block. -/
def blockRight (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n + 1) + 2 * (8⁻¹ : ℝ) ^ (n + 1)

/-- Output value `2^{-(n+1)} + 8^{-(n+1)}` at `blockRight n`. -/
def blockValRight (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n + 1) + (8⁻¹ : ℝ) ^ (n + 1)

lemma blockLeft_pos (n : ℕ) : 0 < blockLeft n := by unfold blockLeft; positivity

lemma blockLeft_lt_blockRight (n : ℕ) : blockLeft n < blockRight n := by
  unfold blockLeft blockRight; linarith [show (0 : ℝ) < 2 * (8⁻¹ : ℝ) ^ (n + 1) by positivity]

private lemma eight_inv_pow_le (n : ℕ) : (8⁻¹ : ℝ) ^ (n + 2) ≤ (2⁻¹ : ℝ) ^ (n + 2) / 16 := by
  have h8 : (8⁻¹ : ℝ) ^ (n + 2) = (2⁻¹ : ℝ) ^ (n + 2) * (4⁻¹ : ℝ) ^ (n + 2) := by
    rw [← mul_pow]; norm_num
  have h4 : (4⁻¹ : ℝ) ^ (n + 2) ≤ (4⁻¹ : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  rw [h8]; nlinarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity,
    show (4⁻¹ : ℝ) ^ 2 = 1 / 16 by norm_num]

lemma blockRight_succ_lt_blockLeft (n : ℕ) : blockRight (n + 1) < blockLeft n := by
  unfold blockRight blockLeft
  have h2 : (2⁻¹ : ℝ) ^ (n + 1) = 2 * (2⁻¹ : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
  linarith [eight_inv_pow_le n, show (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 2) by positivity]

lemma blockRight_zero : blockRight 0 = 3 / 4 := by unfold blockRight; norm_num

lemma blockRight_le_three_fourths (n : ℕ) : blockRight n ≤ 3 / 4 := by
  induction n with
  | zero => exact blockRight_zero.le
  | succ n ih =>
    exact ((blockRight_succ_lt_blockLeft n).le.trans (blockLeft_lt_blockRight n).le).trans ih

lemma blockLeft_antitone : Antitone blockLeft := fun _ _ h ↦
  pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ h)

lemma exists_blockLeft_le {x : ℝ} (hx : 0 < x) : ∃ n : ℕ, blockLeft n ≤ x := by
  have ht : Tendsto blockLeft atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hx)).exists
  exact ⟨n, hn.le⟩

/-- Left `2`-Lipschitz piece of the counterexample activation `cantorInverseSigma`. -/
noncomputable def cantorInverseSigmaLeft (x : ℝ) : ℝ :=
  if hx0 : x ≤ 0 then 0
  else if (3 / 4 : ℝ) ≤ x then
    if x ≤ 10 then 5 / 8 + (3 / 74 : ℝ) * (x - 3 / 4) else 1
  else
    let n := Nat.find (exists_blockLeft_le (lt_of_not_ge hx0))
    if x < blockRight n then
      blockLeft n + (8⁻¹ : ℝ) ^ (n + 1) *
        cantorPlusIdInv ((8 : ℝ) ^ (n + 1) * (x - blockLeft n))
    else
      blockValRight n +
        ((blockLeft (n - 1) - blockValRight n) / (blockLeft (n - 1) - blockRight n)) *
          (x - blockRight n)

theorem cantorInverseSigmaLeft_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    cantorInverseSigmaLeft x = 0 := by rw [cantorInverseSigmaLeft]; split_ifs; rfl

theorem cantorInverseSigmaLeft_of_ten_le {x : ℝ} (hx : 10 ≤ x) :
    cantorInverseSigmaLeft x = 1 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  have h34 : (3 / 4 : ℝ) ≤ x := by linarith
  simp only [cantorInverseSigmaLeft, hx0, ↓reduceDIte, h34, ↓reduceIte]
  split_ifs with h10
  · have : x = 10 := le_antisymm h10 hx; subst this; norm_num
  · rfl

theorem cantorInverseSigmaLeft_on_tail {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 10) :
    cantorInverseSigmaLeft x = 5 / 8 + (3 / 74 : ℝ) * (x - 3 / 4) := by
  have hx0 : ¬ x ≤ 0 := by linarith
  simp only [cantorInverseSigmaLeft, hx0, ↓reduceDIte, h1, h2, ↓reduceIte]

private lemma nat_find_block_eq {n : ℕ} {x : ℝ} (h1 : blockLeft n ≤ x)
    (h2 : n = 0 ∨ x < blockLeft (n - 1)) :
    Nat.find (exists_blockLeft_le (lt_of_lt_of_le (blockLeft_pos n) h1)) = n := by
  refine (Nat.find_eq_iff _).mpr ⟨h1, fun k hk hle ↦ ?_⟩
  rcases h2 with rfl | hlt
  · omega
  · exact absurd (hlt.trans_le (blockLeft_antitone (Nat.le_sub_one_of_lt hk))) hle.not_gt

theorem cantorInverseSigmaLeft_on_block (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (blockLeft n) (blockRight n)) :
    cantorInverseSigmaLeft x =
      blockLeft n + (8⁻¹ : ℝ) ^ (n + 1) *
        cantorPlusIdInv ((8 : ℝ) ^ (n + 1) * (x - blockLeft n)) := by
  by_cases h34 : (3 / 4 : ℝ) ≤ x
  · have hn0 : n = 0 := by
      by_contra hne; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have := (blockRight_succ_lt_blockLeft k).trans_le
        ((blockLeft_lt_blockRight 0).le.trans' (blockLeft_antitone (Nat.zero_le k)))
      rw [blockRight_zero] at this; linarith [hx.2]
    subst hn0; have hxeq : x = 3 / 4 := le_antisymm (blockRight_zero ▸ hx.2) h34; subst hxeq
    rw [cantorInverseSigmaLeft_on_tail le_rfl (by norm_num)]
    have h2 : (8 : ℝ) ^ (0 + 1) * (3 / 4 - blockLeft 0) = 2 := by unfold blockLeft; norm_num
    rw [h2, cantorPlusIdInv_of_two_le le_rfl]; unfold blockLeft; norm_num
  · have hprev : n = 0 ∨ x < blockLeft (n - 1) := by
      rcases eq_or_ne n 0 with rfl | hne; · exact Or.inl rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact Or.inr (hx.2.trans_lt (blockRight_succ_lt_blockLeft k))
    have hx0 : ¬ x ≤ 0 := not_le.mpr ((blockLeft_pos n).trans_le hx.1)
    have hfind : Nat.find (exists_blockLeft_le (lt_of_not_ge hx0)) = n :=
      nat_find_block_eq hx.1 hprev
    simp only [cantorInverseSigmaLeft, hx0, ↓reduceDIte, h34, ↓reduceIte, hfind]
    split_ifs with hlt
    · rfl
    · have hxr : x = blockRight n := le_antisymm hx.2 (not_lt.mp hlt)
      have hne0 : n ≠ 0 := by rintro rfl; rw [blockRight_zero] at hxr; exact h34 hxr.ge
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      rw [hxr, sub_self, mul_zero, add_zero]
      have h8 : (8 : ℝ) ^ (k + 2) * (blockRight (k + 1) - blockLeft (k + 1)) = 2 := by
        unfold blockRight blockLeft; rw [add_sub_cancel_left, mul_left_comm, ← mul_pow]; norm_num
      rw [h8, cantorPlusIdInv_of_two_le le_rfl, mul_one]; rfl

theorem cantorInverseSigmaLeft_on_gap (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (blockRight (n + 1)) (blockLeft n)) :
    cantorInverseSigmaLeft x =
      blockValRight (n + 1) +
        ((blockLeft n - blockValRight (n + 1)) / (blockLeft n - blockRight (n + 1))) *
          (x - blockRight (n + 1)) := by
  rcases hx.2.eq_or_lt with rfl | hxl
  · rw [cantorInverseSigmaLeft_on_block n ⟨le_rfl, (blockLeft_lt_blockRight n).le⟩,
      sub_self, mul_zero, cantorPlusIdInv_of_nonpos le_rfl, mul_zero, add_zero,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (blockRight_succ_lt_blockLeft n).ne')]; ring
  · have hx0 : ¬ x ≤ 0 := not_le.mpr ((blockLeft_pos (n + 1)).trans_le
      ((blockLeft_lt_blockRight (n + 1)).le.trans hx.1))
    have hfind : Nat.find (exists_blockLeft_le (lt_of_not_ge hx0)) = n + 1 :=
      nat_find_block_eq ((blockLeft_lt_blockRight (n + 1)).le.trans hx.1) (Or.inr hxl)
    have h34 : ¬ (3 / 4 : ℝ) ≤ x := (hxl.trans ((blockLeft_lt_blockRight n).trans_le
      (blockRight_le_three_fourths n))).not_ge
    have hlt : ¬ x < blockRight (n + 1) := hx.1.not_gt
    simp only [cantorInverseSigmaLeft, hx0, ↓reduceDIte, h34, ↓reduceIte, hfind, hlt]
    rfl

private lemma lip_mono_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : MonotoneOn f (Set.Icc a b) ∧ LipschitzOnWith 2 f (Set.Icc a b))
    (h2 : MonotoneOn f (Set.Icc b c) ∧ LipschitzOnWith 2 f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) ∧ LipschitzOnWith 2 f (Set.Icc a c) := by
  have hmono : MonotoneOn f (Set.Icc a c) := fun x hx y hy hxy ↦ by
    rcases le_or_gt x b with hxb | hbx <;> rcases le_or_gt y b with hyb | hby
    · exact h1.1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact (h1.1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb).trans (h2.1 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby.le)
    · exact absurd (hxy.trans hyb) hbx.not_ge
    · exact h2.1 ⟨hbx.le, hx.2⟩ ⟨hby.le, hy.2⟩ hxy
  have hstep : ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c, x ≤ y → dist (f x) (f y) ≤ 2 * dist x y :=
    fun x hx y hy hxy ↦ by
      rcases le_or_gt x b with hxb | hbx <;> rcases le_or_gt y b with hyb | hby
      · simpa [NNReal.coe_ofNat] using h1.2.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
      · have d1 := h1.2.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
        have d2 := h2.2.dist_le_mul b ⟨le_rfl, hbc⟩ y ⟨hby.le, hy.2⟩
        rw [dist_eq_sub_of_le (hmono hx hy hxy), dist_eq_sub_of_le hxy]
        rw [dist_eq_sub_of_le (h1.1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb), dist_eq_sub_of_le hxb,
          NNReal.coe_ofNat] at d1
        rw [dist_eq_sub_of_le (h2.1 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby.le),
          dist_eq_sub_of_le hby.le, NNReal.coe_ofNat] at d2
        linarith
      · exact absurd (hxy.trans hyb) hbx.not_ge
      · simpa [NNReal.coe_ofNat] using h2.2.dist_le_mul x ⟨hbx.le, hx.2⟩ y ⟨hby.le, hy.2⟩
  refine ⟨hmono, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [NNReal.coe_ofNat]
  rcases le_total x y with hxy | hyx
  · exact hstep x hx y hy hxy
  · rw [dist_comm, dist_comm x y]; exact hstep y hy x hx hyx

private lemma block_lip_mono (n : ℕ) :
    MonotoneOn cantorInverseSigmaLeft (Set.Icc (blockLeft n) (blockRight n)) ∧
      LipschitzOnWith 2 cantorInverseSigmaLeft (Set.Icc (blockLeft n) (blockRight n)) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  · rw [cantorInverseSigmaLeft_on_block n hx, cantorInverseSigmaLeft_on_block n hy]
    gcongr; exact monotone_cantorPlusIdInv (by gcongr)
  · rw [cantorInverseSigmaLeft_on_block n hx, cantorInverseSigmaLeft_on_block n hy,
      Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 8⁻¹) (n + 1)), NNReal.coe_ofNat]
    have hψ := lipschitzWith_cantorPlusIdInv.dist_le_mul
      ((8 : ℝ) ^ (n + 1) * (x - blockLeft n)) ((8 : ℝ) ^ (n + 1) * (y - blockLeft n))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub,
      show x - blockLeft n - (y - blockLeft n) = x - y by ring, abs_mul,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 8) (n + 1))] at hψ
    have hcancel : (8⁻¹ : ℝ) ^ (n + 1) * ((8 : ℝ) ^ (n + 1) * |x - y|) = |x - y| := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hψ (by positivity : (0 : ℝ) ≤ (8⁻¹ : ℝ) ^ (n + 1))
    linarith [h1, hcancel, abs_nonneg (x - y)]

private lemma gap_lip_mono (n : ℕ) :
    MonotoneOn cantorInverseSigmaLeft (Set.Icc (blockRight (n + 1)) (blockLeft n)) ∧
      LipschitzOnWith 2 cantorInverseSigmaLeft (Set.Icc (blockRight (n + 1)) (blockLeft n)) := by
  let dx := blockLeft n - blockRight (n + 1)
  let dy := blockLeft n - blockValRight (n + 1)
  have hdx : 0 < dx := sub_pos.mpr (blockRight_succ_lt_blockLeft n)
  have hvr_le : blockValRight (n + 1) ≤ blockRight (n + 1) := by
    unfold blockValRight blockRight
    linarith [show (0 : ℝ) ≤ (8⁻¹ : ℝ) ^ (n + 2) by positivity]
  have hdy0 : 0 ≤ dy := sub_nonneg.mpr (hvr_le.trans (blockRight_succ_lt_blockLeft n).le)
  have hdy2 : dy ≤ 2 * dx := by
    have hpow := eight_inv_pow_le n
    dsimp only [dx, dy, blockLeft, blockRight, blockValRight]
    rw [show (2⁻¹ : ℝ) ^ (n + 1) = 2 * (2⁻¹ : ℝ) ^ (n + 2) by rw [pow_succ]; ring]
    linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity]
  have hsl0 : 0 ≤ dy / dx := div_nonneg hdy0 hdx.le
  have hsl2 : dy / dx ≤ 2 := (div_le_iff₀ hdx).mpr hdy2
  refine ⟨fun x hx y hy hxy ↦ ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  · rw [cantorInverseSigmaLeft_on_gap n hx, cantorInverseSigmaLeft_on_gap n hy]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hsl0) _
  · rw [cantorInverseSigmaLeft_on_gap n hx, cantorInverseSigmaLeft_on_gap n hy, Real.dist_eq,
      Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, show x - blockRight (n + 1) -
      (y - blockRight (n + 1)) = x - y by ring, abs_mul, abs_of_nonneg hsl0, NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right hsl2 (abs_nonneg _)

private lemma left_lip_mono_from (n : ℕ) {M : ℝ} (hM : 10 ≤ M) :
    MonotoneOn cantorInverseSigmaLeft (Set.Icc (blockLeft n) M) ∧
      LipschitzOnWith 2 cantorInverseSigmaLeft (Set.Icc (blockLeft n) M) := by
  induction n with
  | zero =>
    have hm10 : MonotoneOn cantorInverseSigmaLeft (Set.Icc (3 / 4 : ℝ) 10) ∧
        LipschitzOnWith 2 cantorInverseSigmaLeft (Set.Icc (3 / 4 : ℝ) 10) := by
      refine ⟨fun x hx y hy hxy ↦ ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
      · rw [cantorInverseSigmaLeft_on_tail hx.1 hx.2, cantorInverseSigmaLeft_on_tail hy.1 hy.2]
        linarith
      · rw [cantorInverseSigmaLeft_on_tail hx.1 hx.2, cantorInverseSigmaLeft_on_tail hy.1 hy.2,
          Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat,
          show 5 / 8 + 3 / 74 * (x - 3 / 4) - (5 / 8 + 3 / 74 * (y - 3 / 4)) =
            3 / 74 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h10M : MonotoneOn cantorInverseSigmaLeft (Set.Icc 10 M) ∧
        LipschitzOnWith 2 cantorInverseSigmaLeft (Set.Icc 10 M) := by
      refine ⟨fun x hx y hy _ ↦ ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
      · rw [cantorInverseSigmaLeft_of_ten_le hx.1, cantorInverseSigmaLeft_of_ten_le hy.1]
      · rw [cantorInverseSigmaLeft_of_ten_le hx.1, cantorInverseSigmaLeft_of_ten_le hy.1, dist_self]
        positivity
    have hb0 := block_lip_mono 0; rw [blockRight_zero] at hb0
    exact lip_mono_glue (by unfold blockLeft; norm_num) (by linarith) hb0
      (lip_mono_glue (by norm_num) hM hm10 h10M)
  | succ n ih =>
    have h1 := lip_mono_glue (blockRight_succ_lt_blockLeft n).le
      ((blockLeft_lt_blockRight n).le.trans ((blockRight_le_three_fourths n).trans (by linarith)))
      (gap_lip_mono n) ih
    exact lip_mono_glue (blockLeft_lt_blockRight (n + 1)).le
      ((blockRight_le_three_fourths (n + 1)).trans (by linarith)) (block_lip_mono (n + 1)) h1

theorem lipschitzWith_cantorInverseSigmaLeft : LipschitzWith 2 cantorInverseSigmaLeft := by
  have hstep : ∀ x y : ℝ, x ≤ y →
      dist (cantorInverseSigmaLeft x) (cantorInverseSigmaLeft y) ≤ 2 * dist x y :=
    fun x y hxy ↦ by
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [cantorInverseSigmaLeft_of_nonpos (hxy.trans hy0), cantorInverseSigmaLeft_of_nonpos hy0,
          dist_self]; positivity
      · rcases le_or_gt x 0 with hx0 | hx0
        · obtain ⟨n, hn⟩ := exists_blockLeft_le hy0
          have hlm := left_lip_mono_from n (le_max_left 10 y)
          have ha : cantorInverseSigmaLeft (blockLeft n) = blockLeft n := by
            rw [cantorInverseSigmaLeft_on_block n ⟨le_rfl, (blockLeft_lt_blockRight n).le⟩,
              sub_self, mul_zero, cantorPlusIdInv_of_nonpos le_rfl, mul_zero, add_zero]
          have hmono := hlm.1 ⟨le_rfl, hn.trans (le_max_right 10 y)⟩ ⟨hn, le_max_right 10 y⟩ hn
          have hdist := hlm.2.dist_le_mul (blockLeft n) ⟨le_rfl, hn.trans (le_max_right 10 y)⟩
            y ⟨hn, le_max_right 10 y⟩
          rw [dist_eq_sub_of_le hmono, dist_eq_sub_of_le hn, NNReal.coe_ofNat, ha] at hdist
          have h0y : 0 ≤ cantorInverseSigmaLeft y := (blockLeft_pos n).le.trans (ha ▸ hmono)
          rw [cantorInverseSigmaLeft_of_nonpos hx0, dist_eq_sub_of_le h0y, dist_eq_sub_of_le hxy,
            sub_zero]
          linarith [blockLeft_pos n]
        · obtain ⟨n, hn⟩ := exists_blockLeft_le hx0
          have hlm := left_lip_mono_from n (le_max_left 10 y)
          simpa [NNReal.coe_ofNat] using hlm.2.dist_le_mul x
            ⟨hn, hxy.trans (le_max_right 10 y)⟩ y ⟨hn.trans hxy, le_max_right 10 y⟩
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [NNReal.coe_ofNat]
  rcases le_total x y with hxy | hyx
  · exact hstep x y hxy
  · rw [dist_comm, dist_comm x y]; exact hstep y x hyx

theorem cantorInverseSigmaLeft_bounds (x : ℝ) :
    0 ≤ cantorInverseSigmaLeft x ∧ cantorInverseSigmaLeft x ≤ 1 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [cantorInverseSigmaLeft_of_nonpos hx0]; norm_num
  · obtain ⟨n, hn⟩ := exists_blockLeft_le hx0
    have hlm := left_lip_mono_from n (le_max_left 10 x)
    have ha : cantorInverseSigmaLeft (blockLeft n) = blockLeft n := by
      rw [cantorInverseSigmaLeft_on_block n ⟨le_rfl, (blockLeft_lt_blockRight n).le⟩,
        sub_self, mul_zero, cantorPlusIdInv_of_nonpos le_rfl, mul_zero, add_zero]
    have hM := cantorInverseSigmaLeft_of_ten_le (le_max_left 10 x)
    exact ⟨(blockLeft_pos n).le.trans (ha ▸ hlm.1 ⟨le_rfl, hn.trans (le_max_right 10 x)⟩
        ⟨hn, le_max_right 10 x⟩ hn),
      (hlm.1 ⟨hn, le_max_right 10 x⟩ ⟨hn.trans (le_max_right 10 x), le_rfl⟩
        (le_max_right 10 x)).trans hM.le⟩

/-- Right singular piece `σ_R(y) = ∑' n, 2^{-(n+1)} * C(8^{n+1}(y - 10 - 2^{-(n+1)}))`. -/
noncomputable def cantorInverseSigmaRight (y : ℝ) : ℝ :=
  ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) *
    TauCeti.cantorFunction ((8 : ℝ) ^ (n + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (n + 1)))

private lemma summable_two_inv_succ : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective Nat.succ_injective

private lemma tsum_two_inv_add (k : ℕ) :
    (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + k + 1)) = (2⁻¹ : ℝ) ^ k := by
  rw [show (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + k + 1)) =
    fun j ↦ (2⁻¹ : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ j from
      funext fun j ↦ by rw [show j + k + 1 = k + 1 + j by omega, pow_add],
    tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ]
  norm_num; ring

private lemma summable_cantorRight (y : ℝ) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) *
      TauCeti.cantorFunction ((8 : ℝ) ^ (n + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (n + 1))) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (TauCeti.cantorFunction_nonneg _))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (TauCeti.cantorFunction_le_one _))
    summable_two_inv_succ

theorem continuous_cantorInverseSigmaRight : Continuous cantorInverseSigmaRight :=
  continuous_tsum (fun _ ↦ continuous_const.mul (TauCeti.continuous_cantorFunction.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const))))
    summable_two_inv_succ fun _ _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (TauCeti.cantorFunction_nonneg _))]
      exact mul_le_of_le_one_right (by positivity) (TauCeti.cantorFunction_le_one _)

theorem cantorInverseSigmaRight_of_le_ten {y : ℝ} (hy : y ≤ 10) :
    cantorInverseSigmaRight y = 0 := by
  simp only [cantorInverseSigmaRight]
  have h0 : ∀ n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) *
      TauCeti.cantorFunction ((8 : ℝ) ^ (n + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (n + 1))) = 0 := fun n ↦ by
    rw [TauCeti.cantorFunction_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 1) by positivity])), mul_zero]
  simp only [h0, tsum_zero]

theorem cantorInverseSigmaRight_bounds (y : ℝ) :
    0 ≤ cantorInverseSigmaRight y ∧ cantorInverseSigmaRight y ≤ 1 := by
  refine ⟨tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (TauCeti.cantorFunction_nonneg _), ?_⟩
  calc cantorInverseSigmaRight y
      ≤ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) := (summable_cantorRight y).tsum_le_tsum
          (fun _ ↦ mul_le_of_le_one_right (by positivity) (TauCeti.cantorFunction_le_one _))
          summable_two_inv_succ
    _ = 1 := by simpa using tsum_two_inv_add 0

private def rightLeft (n : ℕ) : ℝ := 10 + (2⁻¹ : ℝ) ^ (n + 1)
private def rightRight (n : ℕ) : ℝ := 10 + (2⁻¹ : ℝ) ^ (n + 1) + (8⁻¹ : ℝ) ^ (n + 1)

private lemma rightRight_succ_lt_rightLeft (n : ℕ) : rightRight (n + 1) < rightLeft n := by
  unfold rightRight rightLeft; have h1 := blockRight_succ_lt_blockLeft n
  unfold blockRight blockLeft at h1; linarith [show (0 : ℝ) < (8⁻¹ : ℝ) ^ (n + 2) by positivity]

private lemma rightRight_antitone : Antitone rightRight := fun m n h ↦ by
  induction h with
  | refl => exact le_rfl
  | step =>
    rename_i k _ ih
    have hk : rightLeft k ≤ rightRight k := by
      unfold rightLeft rightRight
      linarith [show (0 : ℝ) < (8⁻¹ : ℝ) ^ (k + 1) by positivity]
    exact ((rightRight_succ_lt_rightLeft k).le.trans hk).trans ih

private lemma rightRight_lt_rightLeft_of_lt {j k : ℕ} (h : j < k) :
    rightRight k < rightLeft j :=
  (rightRight_antitone h).trans_lt (rightRight_succ_lt_rightLeft j)

private lemma exists_rightRight_lt {y : ℝ} (hy : 10 < y) : ∃ N : ℕ, rightRight N < y := by
  have ht1 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n : ℕ ↦ (8⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have ht : Tendsto rightRight atTop (𝓝 10) := by
    unfold rightRight
    simpa using ((tendsto_const_nhds (x := (10 : ℝ))).add ht1).add ht2
  exact (ht.eventually (gt_mem_nhds hy)).exists

private lemma cantorRight_term_of_ge {k : ℕ} {y : ℝ} (hy : rightRight k ≤ y) :
    (2⁻¹ : ℝ) ^ (k + 1) *
      TauCeti.cantorFunction ((8 : ℝ) ^ (k + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (k + 1))) =
        (2⁻¹ : ℝ) ^ (k + 1) := by
  have h1 : 1 ≤ (8 : ℝ) ^ (k + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (k + 1)) := by
    calc (1 : ℝ) = (8 : ℝ) ^ (k + 1) * (8⁻¹ : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
      _ ≤ (8 : ℝ) ^ (k + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (k + 1)) := by
          gcongr; unfold rightRight at hy; linarith
  rw [TauCeti.cantorFunction_of_one_le h1, mul_one]

private lemma cantorRight_term_of_le {k : ℕ} {y : ℝ} (hy : y ≤ rightLeft k) :
    (2⁻¹ : ℝ) ^ (k + 1) *
      TauCeti.cantorFunction ((8 : ℝ) ^ (k + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (k + 1))) = 0 := by
  rw [TauCeti.cantorFunction_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by unfold rightLeft at hy; linarith)), mul_zero]

private lemma cantorInverseSigmaRight_eq_sum_add {N : ℕ} {y : ℝ} (hy : rightRight N ≤ y) :
    cantorInverseSigmaRight y =
      (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) *
        TauCeti.cantorFunction ((8 : ℝ) ^ (k + 1) * (y - 10 - (2⁻¹ : ℝ) ^ (k + 1)))) +
        (2⁻¹ : ℝ) ^ N := by
  rw [cantorInverseSigmaRight, ← (summable_cantorRight y).sum_add_tsum_nat_add N]
  congr 1
  simp_rw [fun j : ℕ ↦
    cantorRight_term_of_ge ((rightRight_antitone (by omega : N ≤ j + N)).trans hy)]
  exact tsum_two_inv_add N

/-- Counterexample activation `σ(x) = σ_L(x) + σ_R(x)`: continuous, bounded in `[0, 2]`,
differentiable almost everywhere with `|deriv σ x| ≤ 2` everywhere, yet non-Lipschitz. -/
noncomputable def cantorInverseSigma (x : ℝ) : ℝ :=
  cantorInverseSigmaLeft x + cantorInverseSigmaRight x

theorem cantorInverseSigma_def (x : ℝ) :
    cantorInverseSigma x = cantorInverseSigmaLeft x + cantorInverseSigmaRight x := rfl

theorem continuous_cantorInverseSigma : Continuous cantorInverseSigma :=
  lipschitzWith_cantorInverseSigmaLeft.continuous.add continuous_cantorInverseSigmaRight

theorem range_cantorInverseSigma_subset (x : ℝ) :
    0 ≤ cantorInverseSigma x ∧ cantorInverseSigma x ≤ 2 := by
  have hL := cantorInverseSigmaLeft_bounds x; have hR := cantorInverseSigmaRight_bounds x
  rw [cantorInverseSigma_def]; constructor <;> linarith

theorem eLpNorm_tanh_sub_cantorInverseSigma_le :
    eLpNorm (fun x : ℝ ↦ Real.tanh x - cantorInverseSigma x) ⊤ volume ≤ 3 := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.tanh x - cantorInverseSigma x) volume :=
    (lipschitzWith_tanh.continuous.sub continuous_cantorInverseSigma).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  refine (eLpNormEssSup_le_of_ae_bound (C := 3) (ae_of_all volume fun x ↦ ?_)).trans_eq (by simp)
  have hσ := range_cantorInverseSigma_subset x; have ht := Real.abs_tanh_lt_one x
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(abs_le.mp ht.le).1, (abs_le.mp ht.le).2]

private def rightArg (k : ℕ) (z : ℝ) : ℝ := (8 : ℝ) ^ (k + 1) * (z - rightLeft k)

private lemma right_mem_Icc_of_rightArg {k : ℕ} {y : ℝ} (h : rightArg k y ∈ cantorSet) :
    y ∈ Set.Icc (rightLeft k) (rightRight k) := by
  have hI := cantorSet_subset_unitInterval h
  have h8 : (8 : ℝ) ^ (k + 1) * (8⁻¹ : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  dsimp only [rightArg] at hI; rw [Set.mem_Icc] at hI ⊢
  unfold rightLeft at hI ⊢; unfold rightRight
  constructor <;> nlinarith [hI.1, hI.2, h8, show (0 : ℝ) < (8 : ℝ) ^ (k + 1) by positivity,
    show (0 : ℝ) ≤ (8⁻¹ : ℝ) ^ (k + 1) by positivity]

private lemma not_differentiableAt_cantorInverseSigma_ten :
    ¬ DifferentiableAt ℝ cantorInverseSigma 10 := by
  intro hdiff
  let L : ℝ := deriv cantorInverseSigma 10
  have hslo : Tendsto (fun t : ℝ ↦
      (cantorInverseSigma (10 + t) - cantorInverseSigma 10) / t) (𝓝[≠] 0) (𝓝 L) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using hdiff.hasDerivAt.tendsto_slope_zero
  have hf10 : cantorInverseSigma 10 = 1 := by
    rw [cantorInverseSigma_def, cantorInverseSigmaLeft_of_ten_le le_rfl,
      cantorInverseSigmaRight_of_le_ten le_rfl, add_zero]
  have hL_val : L = 3 / 74 := by
    have hev : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.trans
        (by simp), .of_forall fun k ↦ neg_ne_zero.mpr (by positivity)⟩
    have hconst : ∀ᶠ k : ℕ in atTop,
        3 / 74 = (cantorInverseSigma (10 + -(1 / ((k : ℝ) + 1))) - cantorInverseSigma 10) /
          -(1 / ((k : ℝ) + 1)) := by
      refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hx_le : 10 + -(1 / ((k : ℝ) + 1)) ≤ 10 := by linarith
      have hx_34 : 3 / 4 ≤ 10 + -(1 / ((k : ℝ) + 1)) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast Nat.succ_le_succ hk : (2 : ℝ) ≤ (k : ℝ) + 1)
        linarith
      rw [cantorInverseSigma_def, cantorInverseSigmaLeft_on_tail hx_34 hx_le,
        cantorInverseSigmaRight_of_le_ten hx_le, add_zero, hf10]
      set d := -(1 / ((k : ℝ) + 1))
      have hd : d ≠ 0 := by dsimp [d]; linarith
      rw [show 5 / 8 + (3 / 74 : ℝ) * (10 + d - 3 / 4) - 1 = (3 / 74) * d by ring,
        mul_div_cancel_right₀ _ hd]
    exact tendsto_nhds_unique (hslo.comp hev) (tendsto_const_nhds.congr' hconst)
  have ht1 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n : ℕ ↦ (8⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hsub_pos : ∀ n : ℕ, 0 < rightRight n - 10 := fun n ↦ by
    unfold rightRight
    linarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 1) by positivity,
      show (0 : ℝ) < (8⁻¹ : ℝ) ^ (n + 1) by positivity]
  have hevR : Tendsto (fun n : ℕ ↦ rightRight n - 10) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [show (fun n : ℕ ↦ rightRight n - 10) = fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) +
        (8⁻¹ : ℝ) ^ (n + 1) from funext fun n ↦ by unfold rightRight; ring]
      simpa using ht1.add ht2, .of_forall fun n ↦ (hsub_pos n).ne'⟩
  have hright : Tendsto (fun n : ℕ ↦
      (cantorInverseSigma (rightRight n) - cantorInverseSigma 10) / (rightRight n - 10))
      atTop (𝓝 L) := by
    simpa [Function.comp_def, add_sub_cancel] using hslo.comp hevR
  have hge : ∀ n : ℕ, 1 ≤ (cantorInverseSigma (rightRight n) - cantorInverseSigma 10) /
      (rightRight n - 10) := fun n ↦ by
    have h10_le : 10 ≤ rightRight n := by linarith [hsub_pos n]
    have hfn : cantorInverseSigma (rightRight n) = 1 + (2⁻¹ : ℝ) ^ n := by
      rw [cantorInverseSigma_def, cantorInverseSigmaLeft_of_ten_le h10_le,
        cantorInverseSigmaRight_eq_sum_add le_rfl, Finset.sum_eq_zero fun k hk ↦
          cantorRight_term_of_le (rightRight_lt_rightLeft_of_lt (Finset.mem_range.mp hk)).le,
        zero_add]
    rw [hfn, hf10, add_sub_cancel_left, one_le_div (hsub_pos n)]
    have h8 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 8⁻¹)
      (by norm_num : (8⁻¹ : ℝ) ≤ 2⁻¹) (n + 1)
    have h2 : (2⁻¹ : ℝ) ^ n = 2 * (2⁻¹ : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    unfold rightRight; linarith
  linarith [ge_of_tendsto hright (.of_forall hge)]

private lemma rightTerm_eventuallyEq {k : ℕ} {y : ℝ} (hnot : rightArg k y ∉ cantorSet) :
    (fun z ↦ (2⁻¹ : ℝ) ^ (k + 1) * TauCeti.cantorFunction (rightArg k z)) =ᶠ[𝓝 y]
      fun _ ↦ (2⁻¹ : ℝ) ^ (k + 1) * TauCeti.cantorFunction (rightArg k y) :=
  ((TauCeti.cantorFunction_eventuallyEq_of_notMem hnot).comp_tendsto
    ((by unfold rightArg; fun_prop : Continuous (rightArg k)).continuousAt (x := y)).tendsto).mono
      fun z hz ↦ by dsimp only [Function.comp_apply] at hz ⊢; rw [hz]

private lemma hasDerivAt_zero_of_gt_ten_notMem {y : ℝ} (hy : 10 < y)
    (hnot : ∀ k : ℕ, rightArg k y ∉ cantorSet) : HasDerivAt cantorInverseSigma 0 y := by
  obtain ⟨N, hN⟩ := exists_rightRight_lt hy
  have hev : cantorInverseSigma =ᶠ[𝓝 y] fun _ ↦
      1 + ((∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) *
        TauCeti.cantorFunction (rightArg k y)) + (2⁻¹ : ℝ) ^ N) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy, isOpen_Ioi.mem_nhds hN,
      (Finset.finite_toSet (Finset.range N)).eventually_all.mpr
        fun k _ ↦ rightTerm_eventuallyEq (hnot k)] with z hz10 hzN hzk
    rw [cantorInverseSigma_def, cantorInverseSigmaLeft_of_ten_le hz10.le,
      cantorInverseSigmaRight_eq_sum_add hzN.le]
    have hs : ∀ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) *
        TauCeti.cantorFunction ((8 : ℝ) ^ (k + 1) * (z - 10 - (2⁻¹ : ℝ) ^ (k + 1))) =
          (2⁻¹ : ℝ) ^ (k + 1) * TauCeti.cantorFunction (rightArg k y) := fun k hk ↦ by
      simpa only [rightArg, rightLeft, sub_sub] using hzk k hk
    rw [Finset.sum_congr rfl hs]
  exact (hasDerivAt_const y _).congr_of_eventuallyEq hev

private lemma deriv_cantorInverseSigma_of_gt_ten {y : ℝ} (hy : 10 < y) :
    deriv cantorInverseSigma y = 0 := by
  by_cases hmem : ∃ k : ℕ, rightArg k y ∈ cantorSet
  · obtain ⟨k, hkC⟩ := hmem
    obtain ⟨N, hN⟩ := exists_rightRight_lt hy
    have hk_lt : k < N := by
      by_contra hge
      linarith [(right_mem_Icc_of_rightArg hkC).2, hN, rightRight_antitone (Nat.le_of_not_lt hge)]
    have hother : ∀ j ∈ (Finset.range N).erase k,
        (fun z ↦ (2⁻¹ : ℝ) ^ (j + 1) * TauCeti.cantorFunction (rightArg j z)) =ᶠ[𝓝 y]
          fun _ ↦ (2⁻¹ : ℝ) ^ (j + 1) * TauCeti.cantorFunction (rightArg j y) := fun j hj ↦ by
      refine rightTerm_eventuallyEq fun hC ↦ ?_
      have hyk := right_mem_Icc_of_rightArg hkC
      have hyj := right_mem_Icc_of_rightArg hC
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
      · linarith [hyk.2, hyj.1, rightRight_lt_rightLeft_of_lt hlt]
      · linarith [hyj.2, hyk.1, rightRight_lt_rightLeft_of_lt hgt]
    have hndiff : ¬ DifferentiableAt ℝ cantorInverseSigma y := fun hdiff ↦ by
      let C : ℝ := 1 + (2⁻¹ : ℝ) ^ N + ∑ j ∈ (Finset.range N).erase k,
        (2⁻¹ : ℝ) ^ (j + 1) * TauCeti.cantorFunction (rightArg j y)
      let invMap (t : ℝ) : ℝ := rightLeft k + (8⁻¹ : ℝ) ^ (k + 1) * t
      have h8 : (8 : ℝ) ^ (k + 1) * (8⁻¹ : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      have hinv : invMap (rightArg k y) = y := by
        dsimp only [invMap, rightArg]
        rw [← mul_assoc, mul_comm ((8⁻¹ : ℝ) ^ (k + 1)), h8, one_mul]; ring
      have hev_all : ∀ᶠ z in 𝓝 y, cantorInverseSigma z =
          C + (2⁻¹ : ℝ) ^ (k + 1) * TauCeti.cantorFunction (rightArg k z) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy, isOpen_Ioi.mem_nhds hN,
          (Finset.finite_toSet _).eventually_all.mpr hother] with z hz10 hzN hzj
        rw [cantorInverseSigma_def, cantorInverseSigmaLeft_of_ten_le hz10.le,
          cantorInverseSigmaRight_eq_sum_add hzN.le]
        have hs : ∀ j ∈ Finset.range N, (2⁻¹ : ℝ) ^ (j + 1) *
            TauCeti.cantorFunction ((8 : ℝ) ^ (j + 1) * (z - 10 - (2⁻¹ : ℝ) ^ (j + 1))) =
              (2⁻¹ : ℝ) ^ (j + 1) * TauCeti.cantorFunction (rightArg j z) := fun j _ ↦ by
          simp only [rightArg, rightLeft, sub_sub]
        rw [Finset.sum_congr rfl hs, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk_lt),
          Finset.sum_congr rfl hzj]
        dsimp only [C]; ring
      have hcont : Tendsto invMap (𝓝 (rightArg k y)) (𝓝 y) := by
        simpa [hinv] using ((by unfold invMap; fun_prop : Continuous invMap).continuousAt
          (x := rightArg k y)).tendsto
      have hcomp_eq : (fun t ↦ (2 : ℝ) ^ (k + 1) * (cantorInverseSigma (invMap t) - C)) =ᶠ[𝓝
          (rightArg k y)] TauCeti.cantorFunction := by
        filter_upwards [hcont.eventually hev_all] with t ht
        have harg_inv : rightArg k (invMap t) = t := by
          calc rightArg k (invMap t) = (8 : ℝ) ^ (k + 1) * (8⁻¹ : ℝ) ^ (k + 1) * t := by
                dsimp only [rightArg, invMap]; ring
            _ = t := by rw [h8, one_mul]
        rw [ht, harg_inv, add_sub_cancel_left, ← mul_assoc, ← mul_pow]; norm_num
      exact not_differentiableAt_cantorFunction_of_mem_cantorSet hkC
        ((((hinv ▸ hdiff).comp (rightArg k y) (by unfold invMap; fun_prop)).sub_const C).const_mul _
          |>.congr_of_eventuallyEq hcomp_eq.symm)
    exact deriv_zero_of_not_differentiableAt hndiff
  · push Not at hmem; exact (hasDerivAt_zero_of_gt_ten_notMem hy hmem).deriv

theorem ae_differentiableAt_cantorInverseSigma :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ cantorInverseSigma x := by
  have hnull : ∀ k : ℕ, volume {y : ℝ | rightArg k y ∈ cantorSet} = 0 := fun k ↦ by
    have hpre : {y : ℝ | rightArg k y ∈ cantorSet} =
        (fun z : ℝ ↦ z + (-rightLeft k)) ⁻¹' (((8 : ℝ) ^ (k + 1) * ·) ⁻¹' cantorSet) := by
      ext y; simp [rightArg, sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right, Real.volume_preimage_mul_left (by positivity),
      TauCeti.volume_cantorSet, mul_zero]
  have hae_not : ∀ᵐ y ∂volume, ∀ k : ℕ, rightArg k y ∉ cantorSet :=
    ae_all_iff.mpr fun k ↦ (measure_eq_zero_iff_ae_notMem.mp (hnull k))
  have hae_ne10 : ∀ᵐ x ∂volume, x ≠ (10 : ℝ) := compl_mem_ae_iff.mpr Real.volume_singleton
  filter_upwards [lipschitzWith_cantorInverseSigmaLeft.ae_differentiableAt, hae_not, hae_ne10]
    with x hxL hnot hxne
  rcases lt_or_gt_of_ne hxne with hx10 | hx10
  · have hev : cantorInverseSigma =ᶠ[𝓝 x] cantorInverseSigmaLeft := by
      filter_upwards [isOpen_Iio.mem_nhds hx10] with z hz
      rw [cantorInverseSigma_def, cantorInverseSigmaRight_of_le_ten hz.le, add_zero]
    exact hxL.congr_of_eventuallyEq hev
  · exact (hasDerivAt_zero_of_gt_ten_notMem hx10 hnot).differentiableAt

theorem abs_deriv_cantorInverseSigma_le (x : ℝ) : |deriv cantorInverseSigma x| ≤ 2 := by
  rcases lt_trichotomy x 10 with hx | rfl | hx
  · have hev : cantorInverseSigma =ᶠ[𝓝 x] cantorInverseSigmaLeft := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
      rw [cantorInverseSigma_def, cantorInverseSigmaRight_of_le_ten hz.le, add_zero]
    rw [hev.deriv_eq]
    by_cases hd : DifferentiableAt ℝ cantorInverseSigmaLeft x
    · have hslo : Tendsto (fun t ↦ t⁻¹ * (cantorInverseSigmaLeft (x + t) -
          cantorInverseSigmaLeft x)) (𝓝[≠] 0) (𝓝 (deriv cantorInverseSigmaLeft x)) := by
        simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero
      have hle : ∀ t : ℝ, |t⁻¹ * (cantorInverseSigmaLeft (x + t) -
          cantorInverseSigmaLeft x)| ≤ 2 := fun t ↦ by
        rcases eq_or_ne t 0 with rfl | ht; · simp
        have hdl := lipschitzWith_cantorInverseSigmaLeft.dist_le_mul (x + t) x
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, NNReal.coe_ofNat] at hdl
        rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht)]; linarith
      exact le_of_tendsto hslo.abs (.of_forall hle)
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; norm_num
  · rw [deriv_zero_of_not_differentiableAt not_differentiableAt_cantorInverseSigma_ten, abs_zero]
    norm_num
  · rw [deriv_cantorInverseSigma_of_gt_ten hx, abs_zero]; norm_num

theorem eLpNorm_deriv_cantorInverseSigma_le :
    eLpNorm (deriv cantorInverseSigma) ⊤ volume ≤ 2 := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_deriv cantorInverseSigma volume)]
  refine (eLpNormEssSup_le_of_ae_bound (C := 2) (ae_of_all volume fun x ↦ ?_)).trans_eq (by simp)
  simpa [Real.norm_eq_abs] using abs_deriv_cantorInverseSigma_le x

end CounterexampleActivation

/-! ### Depth-3 Two-Hidden-Layer ANN Counterexample (`‖∇u_σ‖_{L^∞(Ω)} = ⊤`) -/

section CounterexampleANN

open NeuralNetwork (ANN ANNChain AffineLayer castVec)

/-- Explicit depth-3 two-hidden-layer ANN (`dims = [1, 1, 1, 1]`) computing
`p ↦ σ (10 + σ (p 0))`. -/
def cantorCounterexampleANN : ANN :=
  ⟨1, 1, ANNChain.cons (⟨1, 0⟩ : AffineLayer 1 1)
    (ANNChain.cons (⟨1, fun _ ↦ 10⟩ : AffineLayer 1 1)
      (ANNChain.single (⟨1, 0⟩ : AffineLayer 1 1)))⟩

theorem cantorCounterexampleANN_spec :
    cantorCounterexampleANN.dims = [1, 1, 1, 1] ∧ cantorCounterexampleANN.length = 3 ∧
      cantorCounterexampleANN.hiddenLength = 2 ∧ cantorCounterexampleANN.HasPosDims := by
  simp [cantorCounterexampleANN]

theorem nnRealize_cantorCounterexampleANN (σ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    nnRealize (d := 1) cantorCounterexampleANN rfl rfl σ p = σ (10 + σ (p 0)) := by
  unfold cantorCounterexampleANN
  rw [nnRealize_cons, nnRealize_cons]
  change nnRealize (ANN.single (⟨1, 0⟩ : AffineLayer 1 1)) rfl rfl σ _ = _
  rw [nnRealize_single]
  simp [NeuralNetwork.multidimAct_apply, AffineLayer.eval_apply, add_comm]

private lemma cantorInverseSigma_on_rightBlock (n : ℕ) {y : ℝ}
    (hy : y ∈ Set.Ioo (rightLeft n) (rightRight n)) :
    cantorInverseSigma y = 1 + (2⁻¹ : ℝ) ^ (n + 1) +
      (2⁻¹ : ℝ) ^ (n + 1) * TauCeti.cantorFunction ((8 : ℝ) ^ (n + 1) * (y - rightLeft n)) := by
  have h10 : 10 ≤ y := by unfold rightLeft at hy; linarith
    [show (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 1) by positivity, hy.1]
  have hn1 : rightRight (n + 1) ≤ y := (rightRight_succ_lt_rightLeft n).le.trans hy.1.le
  rw [cantorInverseSigma_def, cantorInverseSigmaLeft_of_ten_le h10,
    cantorInverseSigmaRight_eq_sum_add hn1, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk ↦ cantorRight_term_of_le
      (hy.2.le.trans (rightRight_lt_rightLeft_of_lt (Finset.mem_range.mp hk)).le), zero_add,
    show y - 10 - (2⁻¹ : ℝ) ^ (n + 1) = y - rightLeft n by unfold rightLeft; ring]
  ring

theorem cantorInverseSigma_comp_on_block (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (blockLeft n) (blockRight n)) :
    cantorInverseSigma (10 + cantorInverseSigma x) =
      1 + (2⁻¹ : ℝ) ^ (n + 1) + (4 : ℝ) ^ (n + 1) * (x - blockLeft n) -
        (2⁻¹ : ℝ) ^ (n + 1) * cantorPlusIdInv ((8 : ℝ) ^ (n + 1) * (x - blockLeft n)) := by
  have hx_lt10 : x ≤ 10 := (hx.2.le.trans (blockRight_le_three_fourths n)).trans (by norm_num)
  let u : ℝ := (8 : ℝ) ^ (n + 1) * (x - blockLeft n)
  let t : ℝ := cantorPlusIdInv u
  have hσx : cantorInverseSigma x = blockLeft n + (8⁻¹ : ℝ) ^ (n + 1) * t := by
    rw [cantorInverseSigma_def, cantorInverseSigmaLeft_on_block n (Set.Ioo_subset_Icc_self hx),
      cantorInverseSigmaRight_of_le_ten hx_lt10, add_zero]
  have hu_pos : 0 < u := mul_pos (by positivity) (sub_pos.mpr hx.1)
  have hu_lt2 : u < 2 := by
    calc u < (8 : ℝ) ^ (n + 1) * (blockRight n - blockLeft n) := by
          dsimp only [u]; gcongr; exact hx.2
      _ = 2 := by
          unfold blockRight blockLeft
          rw [add_sub_cancel_left, mul_left_comm, ← mul_pow]; norm_num
  have ht_pos : 0 < t := by
    by_contra hle; have := cantorPlusId_cantorPlusIdInv ⟨hu_pos.le, hu_lt2.le⟩
    have := cantorPlusId_zero ▸ strictMono_cantorPlusId.monotone (not_lt.mp hle); linarith
  have ht_lt1 : t < 1 := by
    by_contra hle; have := cantorPlusId_cantorPlusIdInv ⟨hu_pos.le, hu_lt2.le⟩
    have := cantorPlusId_one ▸ strictMono_cantorPlusId.monotone (not_lt.mp hle); linarith
  have hy_mem : 10 + cantorInverseSigma x ∈ Set.Ioo (rightLeft n) (rightRight n) := by
    rw [hσx]; unfold rightLeft rightRight blockLeft
    constructor <;> nlinarith [show (0 : ℝ) < (8⁻¹ : ℝ) ^ (n + 1) by positivity]
  have harg : (8 : ℝ) ^ (n + 1) * (10 + cantorInverseSigma x - rightLeft n) = t := by
    rw [hσx]; unfold rightLeft blockLeft
    rw [show 10 + ((2⁻¹ : ℝ) ^ (n + 1) + (8⁻¹ : ℝ) ^ (n + 1) * t) - (10 + (2⁻¹ : ℝ) ^ (n + 1)) =
      (8⁻¹ : ℝ) ^ (n + 1) * t by ring, ← mul_assoc, ← mul_pow]; norm_num
  have hC : TauCeti.cantorFunction t = u - t := by
    have hphi := cantorPlusId_cantorPlusIdInv ⟨hu_pos.le, hu_lt2.le⟩
    rw [cantorPlusId_def] at hphi; linarith
  rw [cantorInverseSigma_on_rightBlock n hy_mem, harg, hC]
  have h4 : (2⁻¹ : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]; norm_num
  calc 1 + (2⁻¹ : ℝ) ^ (n + 1) + (2⁻¹ : ℝ) ^ (n + 1) * (u - t)
      = 1 + (2⁻¹ : ℝ) ^ (n + 1) +
          ((2⁻¹ : ℝ) ^ (n + 1) * (8 : ℝ) ^ (n + 1)) * (x - blockLeft n) -
          (2⁻¹ : ℝ) ^ (n + 1) * t := by dsimp only [u]; ring
    _ = 1 + (2⁻¹ : ℝ) ^ (n + 1) + (4 : ℝ) ^ (n + 1) * (x - blockLeft n) -
          (2⁻¹ : ℝ) ^ (n + 1) * t := by rw [h4]

theorem exists_pos_measure_hasDerivAt_comp (n : ℕ) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioo (blockLeft n) (blockRight n) ∧
      S ⊆ Set.Ioo (0 : ℝ) 1 ∧ volume S = ENNReal.ofReal ((8⁻¹ : ℝ) ^ (n + 1)) ∧ 0 < volume S ∧
      ∀ x ∈ S, HasDerivAt (fun t ↦ cantorInverseSigma (10 + cantorInverseSigma t))
        ((4 : ℝ) ^ (n + 1)) x := by
  let D₀ : Set ℝ := {u : ℝ | HasDerivAt cantorPlusIdInv 0 u}
  have hD₀_eq : D₀ = {u : ℝ | DifferentiableAt ℝ cantorPlusIdInv u ∧
      fderiv ℝ cantorPlusIdInv u ∈ ({0} : Set (ℝ →L[ℝ] ℝ))} := by
    ext u; simp only [D₀, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h.differentiableAt, by simpa using h.hasFDerivAt.fderiv⟩, fun ⟨hd, hf⟩ ↦ ?_⟩
    have h0 : deriv cantorPlusIdInv u = 0 := by rw [← fderiv_apply_one_eq_deriv, hf]; simp
    exact h0 ▸ hd.hasDerivAt
  have hD₀_meas : MeasurableSet D₀ :=
    hD₀_eq ▸ measurableSet_of_differentiableAt_of_isComplete _ _ isClosed_singleton.isComplete
  let U : Set ℝ := (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) ∩ D₀
  have hU_meas : MeasurableSet U :=
    (measurableSet_cantorPlusIdCantorImage.inter measurableSet_Ioo).inter hD₀_meas
  have hU_vol : volume U = 1 := by
    have hae := ae_hasDerivAt_cantorPlusIdInv_image
    rw [ae_restrict_iff' measurableSet_cantorPlusIdCantorImage] at hae
    have hdiff0 : volume ((cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) \ U) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with u hu hmem
      exact hmem.2 ⟨hmem.1, hu hmem.1.1⟩
    have hsplit := (measure_sdiff_add_inter (μ := volume)
      (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) hD₀_meas).symm
    have hsdiff : (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) \ D₀ =
        (cantorPlusIdCantorImage ∩ Set.Ioo (0 : ℝ) 2) \ U := by ext u; simp [U]
    rw [hsdiff, hdiff0, zero_add] at hsplit
    rw [← hsplit]; exact volume_cantorPlusIdCantorImage_inter_Ioo
  let S : Set ℝ := {x : ℝ | (8 : ℝ) ^ (n + 1) * (x - blockLeft n) ∈ U}
  have hS_meas : MeasurableSet S := hU_meas.preimage (by fun_prop)
  have hS_sub : S ⊆ Set.Ioo (blockLeft n) (blockRight n) := fun x hx ↦ by
    have hIoo := hx.1.2
    have h8 : (8 : ℝ) ^ (n + 1) * (8⁻¹ : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [Set.mem_Ioo] at hIoo ⊢; unfold blockLeft at hIoo ⊢; unfold blockRight; constructor
    · nlinarith [hIoo.1, show (0 : ℝ) < (8 : ℝ) ^ (n + 1) by positivity]
    · nlinarith [hIoo.2, h8, show (0 : ℝ) < (8⁻¹ : ℝ) ^ (n + 1) by positivity]
  have hS_01 : S ⊆ Set.Ioo (0 : ℝ) 1 := hS_sub.trans fun x hx ↦
    ⟨(blockLeft_pos n).trans hx.1,
      hx.2.trans_le ((blockRight_le_three_fourths n).trans (by norm_num))⟩
  have hS_vol : volume S = ENNReal.ofReal ((8⁻¹ : ℝ) ^ (n + 1)) := by
    have hpre : S = (fun z : ℝ ↦ z + (-blockLeft n)) ⁻¹'
        (((8 : ℝ) ^ (n + 1) * ·) ⁻¹' U) := by ext x; simp [S, sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right, Real.volume_preimage_mul_left (by positivity),
      hU_vol, mul_one, abs_of_pos (by positivity), ← inv_pow]
  refine ⟨S, hS_meas, hS_sub, hS_01, hS_vol, hS_vol ▸ ENNReal.ofReal_pos.mpr (by positivity),
    fun x hxS ↦ ?_⟩
  have hev : (fun t ↦ cantorInverseSigma (10 + cantorInverseSigma t)) =ᶠ[𝓝 x]
      fun t ↦ 1 + (2⁻¹ : ℝ) ^ (n + 1) + (4 : ℝ) ^ (n + 1) * (t - blockLeft n) -
        (2⁻¹ : ℝ) ^ (n + 1) * cantorPlusIdInv ((8 : ℝ) ^ (n + 1) * (t - blockLeft n)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (hS_sub hxS)] with t ht
    exact cantorInverseSigma_comp_on_block n ht
  have hd_aff : HasDerivAt
      (fun t ↦ 1 + (2⁻¹ : ℝ) ^ (n + 1) + (4 : ℝ) ^ (n + 1) * (t - blockLeft n))
      ((4 : ℝ) ^ (n + 1)) x := by
    simpa using (((hasDerivAt_id' x).sub_const (blockLeft n)).const_mul
      ((4 : ℝ) ^ (n + 1))).const_add (1 + (2⁻¹ : ℝ) ^ (n + 1))
  have hd_psi : HasDerivAt (fun t ↦ (2⁻¹ : ℝ) ^ (n + 1) *
      cantorPlusIdInv ((8 : ℝ) ^ (n + 1) * (t - blockLeft n))) 0 x := by
    have hd_in : HasDerivAt (fun t ↦ (8 : ℝ) ^ (n + 1) * (t - blockLeft n))
        ((8 : ℝ) ^ (n + 1)) x := by
      simpa using ((hasDerivAt_id' x).sub_const (blockLeft n)).const_mul ((8 : ℝ) ^ (n + 1))
    simpa using (hxS.2.comp x hd_in).const_mul ((2⁻¹ : ℝ) ^ (n + 1))
  simpa using (hd_aff.sub hd_psi).congr_of_eventuallyEq hev

/-- Open unit interval `Ω₀₁ = (0, 1)` inside `EuclideanSpace ℝ (Fin 1)`. -/
def Ω₀₁ : Set (EuclideanSpace ℝ (Fin 1)) := {p | p 0 ∈ Set.Ioo (0 : ℝ) 1}

private noncomputable def euclid1DEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euclid1DEquiv_mp : MeasurePreserving euclid1DEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

theorem eLpNorm_top_fderiv_cantorCounterexampleANN :
    eLpNorm (fun p : EuclideanSpace ℝ (Fin 1) ↦
      ‖fderiv ℝ (nnRealize (d := 1) cantorCounterexampleANN rfl rfl cantorInverseSigma) p‖) ⊤
        (volume.restrict Ω₀₁) = ⊤ := by
  let u := nnRealize (d := 1) cantorCounterexampleANN rfl rfl cantorInverseSigma
  have hu_ae : AEStronglyMeasurable (fun p ↦ ‖fderiv ℝ u p‖) (volume.restrict Ω₀₁) :=
    (continuous_norm.measurable.comp (measurable_fderiv ℝ u)).aestronglyMeasurable
  have hge : ∀ n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) ≤
      eLpNorm (fun p ↦ ‖fderiv ℝ u p‖) ⊤ (volume.restrict Ω₀₁) := fun n ↦ by
    obtain ⟨S, hS_meas, _, hS_01, _, hS_pos, hS_deriv⟩ := exists_pos_measure_hasDerivAt_comp n
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {p | p 0 ∈ S}
    have hU_eq : U = euclid1DEquiv ⁻¹' S := rfl
    have hU_meas : MeasurableSet U := hU_eq ▸ hS_meas.preimage euclid1DEquiv.measurable
    have hU_pos : 0 < volume U := by
      rwa [hU_eq, euclid1DEquiv_mp.measure_preimage hS_meas.nullMeasurableSet]
    by_contra! hlt
    rw [eLpNorm_exponent_top hu_ae] at hlt
    have hbad : ∀ᵐ p ∂(volume.restrict U), False := by
      filter_upwards [ae_restrict_mem hU_meas, ae_restrict_of_ae_restrict_of_subset
        (show U ⊆ Ω₀₁ from fun p hp ↦ hS_01 hp)
        (ae_le_eLpNormEssSup (f := fun p ↦ ‖fderiv ℝ u p‖))] with p hpU hle
      have hcomp := ((hS_deriv (p 0) hpU).comp_hasFDerivAt p
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun q ↦ (nnRealize_cantorCounterexampleANN cantorInverseSigma q))
      have hnorm : (4 : ℝ) ^ (n + 1) ≤ ‖fderiv ℝ u p‖ := by
        let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
        have hle' := (fderiv ℝ u p).le_opNorm e₀
        have heval : fderiv ℝ u p e₀ = (4 : ℝ) ^ (n + 1) := by
          change fderiv ℝ (nnRealize (d := 1) cantorCounterexampleANN rfl rfl cantorInverseSigma)
            p e₀ = _
          rw [hcomp.fderiv]
          simp [e₀]
        rw [heval, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_of_nonneg (by positivity)] at hle'
        exact hle'
      exact ((ENNReal.ofReal_le_ofReal hnorm).trans_eq
        (Real.eNorm_eq_ofReal_abs _ |>.trans (by simp [abs_of_nonneg (norm_nonneg _)])).symm
        |>.trans hle).not_gt hlt
    have h0 : volume.restrict U Set.univ = 0 := by simpa using ae_iff.mp hbad
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h0
    exact hU_pos.ne' h0
  by_contra hne_top
  let M := (eLpNorm (fun p ↦ ‖fderiv ℝ u p‖) ⊤ (volume.restrict Ω₀₁)).toReal
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
    (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop M)).exists
  have hlt : eLpNorm (fun p ↦ ‖fderiv ℝ u p‖) ⊤ (volume.restrict Ω₀₁) <
      ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) := by
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hn
  exact (hge n).not_gt hlt

theorem not_bdd_fderiv_twoLayer_cantorInverseSigma :
    ¬ ∃ C : ℝ, ∀ᵐ p ∂(volume.restrict Ω₀₁),
      ‖fderiv ℝ (nnRealize (d := 1) cantorCounterexampleANN rfl rfl cantorInverseSigma) p‖ ≤ C := by
  rintro ⟨C, hC⟩
  let u := nnRealize (d := 1) cantorCounterexampleANN rfl rfl cantorInverseSigma
  have hu_ae : AEStronglyMeasurable (fun p ↦ ‖fderiv ℝ u p‖) (volume.restrict Ω₀₁) :=
    (continuous_norm.measurable.comp (measurable_fderiv ℝ u)).aestronglyMeasurable
  have hle : eLpNorm (fun p : EuclideanSpace ℝ (Fin 1) ↦ ‖fderiv ℝ u p‖) ⊤
        (volume.restrict Ω₀₁) ≤ ENNReal.ofReal (max C 0) := by
    rw [eLpNorm_exponent_top hu_ae]
    exact eLpNormEssSup_le_of_ae_bound (hC.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hp.trans (le_max_left C 0))
  rw [eLpNorm_top_fderiv_cantorCounterexampleANN] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- Full Proposition 2 counterexample summary: `cantorInverseSigma` satisfies continuity, global
bounds `0 ≤ σ ≤ 2`, `‖tanh - σ‖_{L^∞(ℝ)} ≤ 3`, almost-everywhere differentiability, and
`‖σ'‖_{L^∞(ℝ)} ≤ 2` (`|deriv σ x| ≤ 2` everywhere), yet the depth-3 `[1, 1, 1, 1]` network
`cantorCounterexampleANN` has unbounded gradient `‖∇u_σ‖_{L^∞((0, 1))} = ⊤`. -/
theorem prop2_counterexample_without_lipschitz :
    Continuous cantorInverseSigma ∧
      (∀ x : ℝ, 0 ≤ cantorInverseSigma x ∧ cantorInverseSigma x ≤ 2) ∧
      eLpNorm (fun x : ℝ ↦ Real.tanh x - cantorInverseSigma x) ⊤ volume ≤ 3 ∧
      (∀ᵐ x ∂volume, DifferentiableAt ℝ cantorInverseSigma x) ∧
      (∀ x : ℝ, |deriv cantorInverseSigma x| ≤ 2) ∧
      eLpNorm (deriv cantorInverseSigma) ⊤ volume ≤ 2 ∧
      cantorCounterexampleANN.dims = [1, 1, 1, 1] ∧
      cantorCounterexampleANN.HasPosDims ∧
      eLpNorm (fun p : EuclideanSpace ℝ (Fin 1) ↦
        ‖fderiv ℝ (nnRealize (d := 1) cantorCounterexampleANN rfl rfl cantorInverseSigma) p‖) ⊤
          (volume.restrict Ω₀₁) = ⊤ :=
  ⟨continuous_cantorInverseSigma, range_cantorInverseSigma_subset,
    eLpNorm_tanh_sub_cantorInverseSigma_le, ae_differentiableAt_cantorInverseSigma,
    abs_deriv_cantorInverseSigma_le, eLpNorm_deriv_cantorInverseSigma_le,
    cantorCounterexampleANN_spec.1, cantorCounterexampleANN_spec.2.2.2,
    eLpNorm_top_fderiv_cantorCounterexampleANN⟩

end CounterexampleANN

end Papers.arxiv_2303_11617
