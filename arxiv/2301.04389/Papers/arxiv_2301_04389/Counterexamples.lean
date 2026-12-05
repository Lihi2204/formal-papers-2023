module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Chmara, "Generalized version of
   the Lions-type lemma", arXiv:2301.04389, https://arxiv.org/abs/2301.04389. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04389.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexamples to the Unamended Generalized Lions-Type Lemma

Explicit counterexamples on `EuclideanSpace ℝ (Fin 1)` showing that Theorem `thm:lions` in
`GenVerLioLe.tex` (lines 243–260) fails without both
non-dispersion (`IsMidLevelTight` or `HasLocalBallInterpolation`) and positive lower bounds on
compact annuli (`HasAnnulusBounds`):

1. `counterexample_non_dispersion`: `k + 1` disjoint unit-height blocks of width `1 / (k + 1)`
   centered at `0, 1, …, k` satisfy all hypotheses for `\Phi_1(v) = \|v\|^2`, `\Phi_2(v) = \|v\|^6`,
   and `\Psi(v) = \|v\|^4`, yet `\int \Psi(u_k) = 1` for every `k`.
2. `counterexample_measurability_annulus`: Borel-measurable functions where `\Phi_1` vanishes near
   `\|v\| = 2` (except at `\|v\| = 2`) and `u_k` concentrates at norm `2 + 1 / (k + 1)` on `[0, 1)`
   satisfy all standing hypotheses as well as `IsMidLevelTight`, yet `\int \Psi(u_k) = 1` for
   every `k`.

## Source correspondence

- `GenVerLioLe.tex`, Theorem `thm:lions` (lines 243–260).
- See `README.md#formalization-notes` for mathematical analysis of both discrepancies.
-/

public section

namespace Papers.arxiv_2301_04389

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

section Helpers

private noncomputable def coord0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x.ofLp 0

private lemma continuous_coord0 : Continuous coord0 := by
  unfold coord0
  fun_prop

private lemma measurable_coord0 : Measurable coord0 :=
  continuous_coord0.measurable

private lemma volume_preserving_coord0 : MeasurePreserving coord0 volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma volume_preimage_coord0 {S : Set ℝ} (hS : MeasurableSet S) :
    volume (coord0 ⁻¹' S) = volume S :=
  volume_preserving_coord0.measure_preimage hS.nullMeasurableSet

private lemma volumeReal_preimage_coord0 {S : Set ℝ} (hS : MeasurableSet S) :
    volume.real (coord0 ⁻¹' S) = volume.real S := by
  simp [Measure.real, volume_preimage_coord0 hS]

private lemma norm_eq_abs_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |coord0 x| := by
  rw [EuclideanSpace.norm_eq]
  simp [coord0, Real.sqrt_sq_eq_abs]

private lemma integral_ite_coord0 {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (c : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), (if coord0 x ∈ S then c else 0) = volume.real S * c := by
  have hpre : MeasurableSet (coord0 ⁻¹' S) := hS.preimage measurable_coord0
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ if coord0 x ∈ S then c else 0) =
      (coord0 ⁻¹' S).indicator (fun _ ↦ c) := by
    ext x
    by_cases hx : coord0 x ∈ S
    · simp [hx]
    · simp [hx]
  rw [heq, integral_indicator_const c hpre, volumeReal_preimage_coord0 hS, smul_eq_mul]

private lemma isVanishingOnlyAtZero_norm_pow {p : ℕ} (hp : p ≠ 0) :
    IsVanishingOnlyAtZero (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ p) := by
  rw [isVanishingOnlyAtZero_def]
  refine ⟨by simp [hp], fun v hv ↦ ?_⟩
  have : 0 < ‖v‖ := norm_pos_iff.mpr hv
  positivity

private noncomputable def nonDispPhi1 (v : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖v‖ ^ 2

private noncomputable def nonDispPhi2 (v : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖v‖ ^ 6

private noncomputable def nonDispPsi (v : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖v‖ ^ 4

private noncomputable def nonDispInterval (k j : ℕ) : Set ℝ :=
  Set.Ico (j : ℝ) ((j : ℝ) + 1 / ((k + 1 : ℕ) : ℝ))

private noncomputable def nonDispSet (k : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.range (k + 1), nonDispInterval k j

private noncomputable def nonDispSeq (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := by
  classical
  exact if coord0 x ∈ nonDispSet k then EuclideanSpace.single (0 : Fin 1) 1 else 0

private lemma measurableSet_nonDispSet (k : ℕ) : MeasurableSet (nonDispSet k) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico

private lemma pairwiseDisjoint_nonDispInterval (k : ℕ) :
    (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (nonDispInterval k) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (nonDispInterval k j₁) (nonDispInterval k j₂)
  rw [Set.disjoint_left]
  intro t ht1 ht2
  simp only [nonDispInterval, mem_Ico] at ht1 ht2
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    linarith [ht1.2, ht2.1]
  · have hj : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    linarith [ht2.2, ht1.1]

private lemma volume_nonDispSet (k : ℕ) : volume (nonDispSet k) = 1 := by
  unfold nonDispSet
  rw [measure_biUnion_finset (pairwiseDisjoint_nonDispInterval k) (fun _ _ ↦ measurableSet_Ico)]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      volume (nonDispInterval k j) = ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro j _
    simp [nonDispInterval, Real.volume_Ico]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel hk0, ENNReal.ofReal_one]

private lemma volumeReal_nonDispSet (k : ℕ) : volume.real (nonDispSet k) = 1 := by
  simp [Measure.real, volume_nonDispSet k]

private lemma integral_norm_pow_nonDispSeq (k p : ℕ) (hp : p ≠ 0) :
    ∫ x, ‖nonDispSeq k x‖ ^ p = 1 := by
  classical
  have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖nonDispSeq k x‖ ^ p) =
      fun x ↦ if coord0 x ∈ nonDispSet k then (1 : ℝ) else 0 := by
    ext x
    unfold nonDispSeq
    split_ifs
    · simp [h1]
    · simp [hp]
  rw [heq, integral_ite_coord0 (measurableSet_nonDispSet k) 1, volumeReal_nonDispSet k, one_mul]

private lemma nonDispSet_inter_Ioo_subset (k : ℕ) (a b : ℝ) :
    nonDispSet k ∩ Set.Ioo a b ⊆
      ⋃ j ∈ (Finset.Icc ⌊a⌋ ⌊b⌋).image Int.toNat, nonDispInterval k j := by
  intro t ⟨htS, hta, htb⟩
  simp only [nonDispSet, mem_iUnion] at htS
  obtain ⟨j, _, htj⟩ := htS
  simp only [nonDispInterval, mem_Ico] at htj
  simp only [mem_iUnion]
  refine ⟨j, Finset.mem_image.mpr ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨?_, ?_⟩, Int.toNat_natCast j⟩, htj⟩
  · by_contra hlt
    push Not at hlt
    have hle : (j : ℤ) + 1 ≤ ⌊a⌋ := hlt
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    have hcast : ((j : ℤ) : ℝ) + 1 ≤ (⌊a⌋ : ℝ) := by exact_mod_cast hle
    rw [Int.cast_natCast] at hcast
    have hfloor : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    linarith [htj.2]
  · exact Int.le_floor.mpr (htj.1.trans htb.le)

private lemma setIntegral_ball_nonDispPhi1_le (r : ℝ) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    ∫ x in Metric.ball y r, nonDispPhi1 (nonDispSeq k x) ≤
      ((Nat.ceil (2 * r) + 3 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  classical
  have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hpre : MeasurableSet (coord0 ⁻¹' nonDispSet k) :=
    (measurableSet_nonDispSet k).preimage measurable_coord0
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ nonDispPhi1 (nonDispSeq k x)) =
      (coord0 ⁻¹' nonDispSet k).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    unfold nonDispPhi1 nonDispSeq
    by_cases hx : coord0 x ∈ nonDispSet k
    · simp [hx, h1]
    · simp [hx]
  rw [heq, setIntegral_indicator hpre, setIntegral_const, smul_eq_mul, mul_one]
  let a : ℝ := coord0 y - r
  let b : ℝ := coord0 y + r
  have hsub : Metric.ball y r ∩ coord0 ⁻¹' nonDispSet k ⊆
      coord0 ⁻¹' (nonDispSet k ∩ Set.Ioo a b) := by
    intro x ⟨hxb, hxS⟩
    have hdist : |coord0 x - coord0 y| < r := by
      have hdiff : coord0 (x - y) = coord0 x - coord0 y := rfl
      rw [← hdiff, ← norm_eq_abs_coord0, ← dist_eq_norm]
      exact Metric.mem_ball.mp hxb
    exact ⟨hxS, by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
  let F : Finset ℕ := (Finset.Icc ⌊a⌋ ⌊b⌋).image Int.toNat
  have hvol_le : volume (Metric.ball y r ∩ coord0 ⁻¹' nonDispSet k) ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
    calc
      volume (Metric.ball y r ∩ coord0 ⁻¹' nonDispSet k)
          ≤ volume (coord0 ⁻¹' (nonDispSet k ∩ Set.Ioo a b)) := measure_mono hsub
      _ = volume (nonDispSet k ∩ Set.Ioo a b) :=
          volume_preimage_coord0 ((measurableSet_nonDispSet k).inter measurableSet_Ioo)
      _ ≤ volume (⋃ j ∈ F, nonDispInterval k j) :=
          measure_mono (nonDispSet_inter_Ioo_subset k a b)
      _ ≤ ∑ j ∈ F, volume (nonDispInterval k j) := measure_biUnion_finset_le F _
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
          have hterm : ∀ j ∈ F,
              volume (nonDispInterval k j) = ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
            intro j _
            simp [nonDispInterval, Real.volume_Ico]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : F.card ≤ Nat.ceil (2 * r) + 3 := by
    have hcard1 : F.card ≤ (Finset.Icc ⌊a⌋ ⌊b⌋).card := Finset.card_image_le
    rw [Int.card_Icc] at hcard1
    have hdiff_lt : ((⌊b⌋ + 1 - ⌊a⌋ : ℤ) : ℝ) < ((Nat.ceil (2 * r) + 3 : ℕ) : ℝ) := by
      have hb : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
      have ha : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
      have hceil : 2 * r ≤ (Nat.ceil (2 * r) : ℝ) := Nat.le_ceil (2 * r)
      have hab : b - a = 2 * r := by dsimp [a, b]; ring
      push_cast
      linarith
    have hdiff_int : ⌊b⌋ + 1 - ⌊a⌋ ≤ ((Nat.ceil (2 * r) + 3 : ℕ) : ℤ) := by
      exact_mod_cast hdiff_lt.le
    omega
  have hfin : (F.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top F.card) ENNReal.ofReal_ne_top
  have hreal_le : volume.real (Metric.ball y r ∩ coord0 ⁻¹' nonDispSet k) ≤
      ((F.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ))).toReal :=
    ENNReal.toReal_mono hfin hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hreal_le
  have hcard_real : (F.card : ℝ) ≤ ((Nat.ceil (2 * r) + 3 : ℕ) : ℝ) := by exact_mod_cast hcard
  calc
    volume.real (Metric.ball y r ∩ coord0 ⁻¹' nonDispSet k)
        ≤ (F.card : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := hreal_le
    _ ≤ ((Nat.ceil (2 * r) + 3 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_real (by positivity)
    _ = ((Nat.ceil (2 * r) + 3 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := mul_one_div _ _

private lemma tendsto_ciSup_nonneg_le {f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ} {g : ℕ → ℝ}
    (hf : ∀ k y, 0 ≤ f k y) (hfg : ∀ k y, f k y ≤ g k) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k ↦ ⨆ y, f k y) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun k ↦ (hf k 0).trans (le_ciSup ⟨g k, by rintro _ ⟨y, rfl⟩; exact hfg k y⟩ 0))
    (fun k ↦ ciSup_le (hfg k))

private lemma isLocallyVanishing_nonDispSeq (r : ℝ) :
    IsLocallyVanishing nonDispPhi1 nonDispSeq r := by
  rw [isLocallyVanishing_def]
  exact tendsto_ciSup_nonneg_le
    (fun k y ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
    (fun k y ↦ setIntegral_ball_nonDispPhi1_le r k y)
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

private noncomputable def annulusPhi1 (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if v = 0 then 0
  else if ‖v‖ ≤ 1 then ‖v‖
  else if ‖v‖ = 2 then 1
  else |‖v‖ - 2|

private noncomputable def annulusPhi2 (v : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖v‖

private noncomputable def annulusPsi (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if ‖v‖ ≤ 1 then ‖v‖ ^ 2 else 1

private noncomputable def annulusSeq (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  if coord0 x ∈ Set.Ico (0 : ℝ) 1 then
    EuclideanSpace.single (0 : Fin 1) (2 + 1 / ((k + 1 : ℕ) : ℝ))
  else 0

private lemma measurable_annulusPhi1 : Measurable annulusPhi1 := by
  unfold annulusPhi1
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    continuous_norm.measurable ?_
  refine Measurable.ite (measurableSet_eq_fun continuous_norm.measurable measurable_const)
    measurable_const ?_
  fun_prop

private lemma measurable_annulusPhi2 : Measurable annulusPhi2 :=
  continuous_norm.measurable

private lemma measurable_annulusPsi : Measurable annulusPsi := by
  unfold annulusPsi
  refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) ?_
    measurable_const
  fun_prop

private lemma measurable_annulusSeq (k : ℕ) : Measurable (annulusSeq k) := by
  unfold annulusSeq
  exact Measurable.ite (measurableSet_Ico.preimage measurable_coord0)
    measurable_const measurable_const

private lemma isVanishingOnlyAtZero_annulusPhi1 : IsVanishingOnlyAtZero annulusPhi1 := by
  rw [isVanishingOnlyAtZero_def]
  refine ⟨by simp [annulusPhi1], fun v hv ↦ ?_⟩
  unfold annulusPhi1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
  split_ifs with h1 h2
  · exact norm_pos_iff.mpr hv
  · exact zero_lt_one
  · exact abs_pos.mpr (sub_ne_zero.mpr h2)

private lemma isVanishingOnlyAtZero_annulusPhi2 : IsVanishingOnlyAtZero annulusPhi2 := by
  rw [isVanishingOnlyAtZero_def]
  exact ⟨by simp [annulusPhi2], fun _ hv ↦ norm_pos_iff.mpr hv⟩

private lemma isVanishingOnlyAtZero_annulusPsi : IsVanishingOnlyAtZero annulusPsi := by
  rw [isVanishingOnlyAtZero_def]
  refine ⟨by simp [annulusPsi], fun v hv ↦ ?_⟩
  unfold annulusPsi
  split_ifs
  · have : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  · exact zero_lt_one

private lemma isSubcriticalAtZero_annulus : IsSubcriticalAtZero annulusPhi1 annulusPsi := by
  rw [isSubcriticalAtZero_def]
  have hev : (fun v : EuclideanSpace ℝ (Fin 1) ↦ annulusPsi v / annulusPhi1 v) =ᶠ[𝓝[≠] 0]
      fun v ↦ ‖v‖ := by
    have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0} ∈ 𝓝[≠] 0 := by
      rw [sdiff_eq, inter_comm]
      exact inter_mem_nhdsWithin ({0}ᶜ)
        (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one)
    filter_upwards [hmem] with v hv
    have hv0 : v ≠ 0 := hv.2
    have hle1 : ‖v‖ ≤ 1 := by
      have : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv.1
      exact this.le
    have hnorm0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    simp [annulusPsi, annulusPhi1, hv0, hle1, sq, mul_div_cancel_right₀ _ hnorm0]
  have hlim : Tendsto (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 1)))
  exact hlim.congr' hev.symm

private lemma isSubcriticalAtInfty_annulus : IsSubcriticalAtInfty annulusPhi2 annulusPsi := by
  rw [isSubcriticalAtInfty_def]
  have hev : (fun v : EuclideanSpace ℝ (Fin 1) ↦ annulusPsi v / annulusPhi2 v)
      =ᶠ[Bornology.cobounded (EuclideanSpace ℝ (Fin 1))] fun v ↦ ‖v‖⁻¹ := by
    have hmem : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ ∈
        Bornology.cobounded (EuclideanSpace ℝ (Fin 1)) :=
      Bornology.isCobounded_def.mp
        (Bornology.isCobounded_compl_iff.mpr Metric.isBounded_closedBall)
    filter_upwards [hmem] with v hv
    have hgt1 : 1 < ‖v‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hnot1 : ¬ (‖v‖ ≤ 1) := not_le.mpr hgt1
    simp [annulusPsi, annulusPhi2, hnot1, one_div]
  have hlim : Tendsto (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖⁻¹)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  exact hlim.congr' hev.symm

private lemma norm_annulus_val (k : ℕ) :
    ‖EuclideanSpace.single (0 : Fin 1) (2 + 1 / ((k + 1 : ℕ) : ℝ))‖ =
      2 + 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [PiLp.norm_single, Real.norm_eq_abs]
  exact abs_of_pos (by positivity)

private lemma annulusPhi1_single_val (k : ℕ) :
    annulusPhi1 (EuclideanSpace.single (0 : Fin 1) (2 + 1 / ((k + 1 : ℕ) : ℝ))) =
      1 / ((k + 1 : ℕ) : ℝ) := by
  let a : ℝ := 2 + 1 / ((k + 1 : ℕ) : ℝ)
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) a
  have hw_norm : ‖w‖ = a := norm_annulus_val k
  have ha_gt2 : 2 < a := by
    have : 0 < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hw0 : w ≠ 0 := by
    intro h0
    have : ‖w‖ = 0 := by simp [h0]
    linarith
  have hnot1 : ¬ (‖w‖ ≤ 1) := by linarith
  have hne2 : ‖w‖ ≠ 2 := by linarith
  change annulusPhi1 w = 1 / ((k + 1 : ℕ) : ℝ)
  unfold annulusPhi1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), hw_norm]
  have hsub : a - 2 = 1 / ((k + 1 : ℕ) : ℝ) := by dsimp [a]; ring
  rw [hsub, abs_of_pos (by positivity)]

private lemma integral_annulusPhi1_eq (k : ℕ) :
    ∫ x, annulusPhi1 (annulusSeq k x) = 1 / ((k + 1 : ℕ) : ℝ) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ annulusPhi1 (annulusSeq k x)) =
      fun x ↦ if coord0 x ∈ Set.Ico (0 : ℝ) 1 then 1 / ((k + 1 : ℕ) : ℝ) else 0 := by
    ext x
    unfold annulusSeq
    split_ifs
    · exact annulusPhi1_single_val k
    · simp [annulusPhi1]
  rw [heq, integral_ite_coord0 measurableSet_Ico _]
  simp [Measure.real, Real.volume_Ico]

private lemma integral_annulusPhi2_eq (k : ℕ) :
    ∫ x, annulusPhi2 (annulusSeq k x) = 2 + 1 / ((k + 1 : ℕ) : ℝ) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ annulusPhi2 (annulusSeq k x)) =
      fun x ↦ if coord0 x ∈ Set.Ico (0 : ℝ) 1 then 2 + 1 / ((k + 1 : ℕ) : ℝ) else 0 := by
    ext x
    unfold annulusPhi2 annulusSeq
    split_ifs
    · exact norm_annulus_val k
    · simp
  rw [heq, integral_ite_coord0 measurableSet_Ico _]
  simp [Measure.real, Real.volume_Ico]

private lemma integral_annulusPsi_eq (k : ℕ) :
    ∫ x, annulusPsi (annulusSeq k x) = 1 := by
  have hnot1 : ¬ (‖EuclideanSpace.single (0 : Fin 1) (2 + 1 / ((k + 1 : ℕ) : ℝ))‖ ≤ 1) := by
    rw [norm_annulus_val k]
    have : 0 < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hval : annulusPsi (EuclideanSpace.single (0 : Fin 1) (2 + 1 / ((k + 1 : ℕ) : ℝ))) = 1 := by
    unfold annulusPsi
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ annulusPsi (annulusSeq k x)) =
      fun x ↦ if coord0 x ∈ Set.Ico (0 : ℝ) 1 then (1 : ℝ) else 0 := by
    ext x
    unfold annulusSeq
    split_ifs
    · exact hval
    · simp [annulusPsi]
  rw [heq, integral_ite_coord0 measurableSet_Ico 1]
  simp [Measure.real, Real.volume_Ico]

private lemma integrable_annulusPhi1_seq (k : ℕ) :
    Integrable (fun x ↦ annulusPhi1 (annulusSeq k x)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ annulusPhi1 (annulusSeq k x)) =
      (coord0 ⁻¹' Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ 1 / ((k + 1 : ℕ) : ℝ)) := by
    ext x
    unfold annulusSeq
    by_cases hx : coord0 x ∈ Set.Ico (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        Set.indicator_of_mem (mem_preimage.mpr hx), annulusPhi1_single_val k]
    · simp [hx, annulusPhi1]
  rw [heq]
  exact (integrableOn_const (hs := by
    rw [volume_preimage_coord0 measurableSet_Ico, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_Ico.preimage measurable_coord0)

private lemma isLocallyVanishing_annulusSeq (r : ℝ) :
    IsLocallyVanishing annulusPhi1 annulusSeq r := by
  rw [isLocallyVanishing_def]
  exact tendsto_ciSup_nonneg_le
    (fun k y ↦ setIntegral_nonneg measurableSet_ball fun x _ ↦
      isVanishingOnlyAtZero_annulusPhi1.nonneg _)
    (fun k y ↦ (setIntegral_le_integral (integrable_annulusPhi1_seq k)
      (Eventually.of_forall fun x ↦ isVanishingOnlyAtZero_annulusPhi1.nonneg _)).trans_eq
      (integral_annulusPhi1_eq k))
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

private lemma isMidLevelTight_annulusSeq : IsMidLevelTight annulusSeq := by
  rw [isMidLevelTight_def]
  intro δ T hδ _ η hη
  refine ⟨2, by norm_num, fun k ↦ ?_⟩
  have hempty : midLevelSet (annulusSeq k) δ T \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2 = ∅ := by
    ext x
    simp only [Set.mem_sdiff, mem_midLevelSet, Metric.mem_ball, dist_zero_right,
      mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hx_mid
    have hx_mem : coord0 x ∈ Set.Ico (0 : ℝ) 1 := by
      by_contra hnot
      have hx0 : annulusSeq k x = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      have : ‖annulusSeq k x‖ = 0 := by simp [hx0]
      linarith [hx_mid.1]
    rw [norm_eq_abs_coord0, abs_of_nonneg hx_mem.1]
    linarith [hx_mem.2]
  rw [hempty]
  simpa using hη

end Helpers

section Counterexamples

/-- Counterexample 1 (`GenVerLioLe.tex`, Theorem `thm:lions`, lines 243–260):
`k + 1` disjoint unit-height blocks of width `1 / (k + 1)` on `[j, j + 1/(k+1))` (`0 ≤ j ≤ k`)
satisfy all standing hypotheses for `\Phi_1(v) = \|v\|^2`, `\Phi_2(v) = \|v\|^6`, and
`\Psi(v) = \|v\|^4`, yet `\int \Psi(u_k) = 1` for every `k` and does not converge to `0`. -/
theorem counterexample_non_dispersion :
    ∃ (Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Measurable Φ₁ ∧ Measurable Φ₂ ∧ Measurable Ψ ∧ (∀ k, Measurable (u k)) ∧
      IsVanishingOnlyAtZero Φ₁ ∧ IsVanishingOnlyAtZero Φ₂ ∧ IsVanishingOnlyAtZero Ψ ∧
      IsSubcriticalAtZero Φ₁ Ψ ∧ IsSubcriticalAtInfty Φ₂ Ψ ∧
      (∀ k, ∫ x, Φ₁ (u k x) = 1) ∧ (∀ k, ∫ x, Φ₂ (u k x) = 1) ∧
      (∀ r > 0, IsLocallyVanishing Φ₁ u r) ∧
      (∀ k, ∫ x, Ψ (u k x) = 1) ∧
      ¬ Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  refine ⟨nonDispPhi1, nonDispPhi2, nonDispPsi, nonDispSeq,
    by unfold nonDispPhi1; fun_prop,
    by unfold nonDispPhi2; fun_prop,
    by unfold nonDispPsi; fun_prop,
    fun k ↦ by
      classical
      exact Measurable.ite ((measurableSet_nonDispSet k).preimage measurable_coord0)
        measurable_const measurable_const,
    isVanishingOnlyAtZero_norm_pow (by norm_num),
    isVanishingOnlyAtZero_norm_pow (by norm_num),
    isVanishingOnlyAtZero_norm_pow (by norm_num),
    ?_, ?_,
    fun k ↦ integral_norm_pow_nonDispSeq k 2 (by norm_num),
    fun k ↦ integral_norm_pow_nonDispSeq k 6 (by norm_num),
    fun r _ ↦ isLocallyVanishing_nonDispSeq r,
    fun k ↦ integral_norm_pow_nonDispSeq k 4 (by norm_num),
    ?_⟩
  · rw [isSubcriticalAtZero_def]
    have hev : (fun v : EuclideanSpace ℝ (Fin 1) ↦ nonDispPsi v / nonDispPhi1 v) =ᶠ[𝓝[≠] 0]
        fun v ↦ ‖v‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hnorm0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      unfold nonDispPsi nonDispPhi1
      have hpow : ‖v‖ ^ 4 = ‖v‖ ^ 2 * ‖v‖ ^ 2 := by ring
      rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hnorm0)]
    have hlim : Tendsto (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) := by fun_prop
        simpa using hcont.tendsto 0)
    exact hlim.congr' hev.symm
  · rw [isSubcriticalAtInfty_def]
    have hev : (fun v : EuclideanSpace ℝ (Fin 1) ↦ nonDispPsi v / nonDispPhi2 v)
        =ᶠ[Bornology.cobounded (EuclideanSpace ℝ (Fin 1))] fun v ↦ (‖v‖ ^ 2)⁻¹ := by
      filter_upwards [Bornology.eventually_ne_cobounded (0 : EuclideanSpace ℝ (Fin 1))] with v hv
      have hnorm0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      unfold nonDispPsi nonDispPhi2
      have hpow : ‖v‖ ^ 6 = ‖v‖ ^ 4 * ‖v‖ ^ 2 := by ring
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero 4 hnorm0), one_div]
    have hlim : Tendsto (fun v : EuclideanSpace ℝ (Fin 1) ↦ (‖v‖ ^ 2)⁻¹)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop)
    exact hlim.congr' hev.symm
  · intro hlim
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hcongr : (fun k : ℕ ↦ ∫ x, nonDispPsi (nonDispSeq k x)) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ integral_norm_pow_nonDispSeq k 4 (by norm_num)
    rw [hcongr] at hlim
    exact one_ne_zero (tendsto_nhds_unique hconst hlim)

/-- Counterexample 2 (`GenVerLioLe.tex`, Theorem `thm:lions`, lines 243–260):
Borel-measurable functions `\Phi_1, \Phi_2, \Psi` where `\Phi_1` vanishes only at `0` yet approaches
`0` as `\|v\| \to 2`, paired with `u_k(x) = (2 + 1 / (k + 1)) e_1 \mathbf{1}_{[0, 1)}(x_0)`,
satisfy all standing hypotheses as well as `IsMidLevelTight`, yet `\int \Psi(u_k) = 1` for every
`k` and does not converge to `0`. -/
theorem counterexample_measurability_annulus :
    ∃ (Φ₁ Φ₂ Ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Measurable Φ₁ ∧ Measurable Φ₂ ∧ Measurable Ψ ∧ (∀ k, Measurable (u k)) ∧
      IsVanishingOnlyAtZero Φ₁ ∧ IsVanishingOnlyAtZero Φ₂ ∧ IsVanishingOnlyAtZero Ψ ∧
      IsSubcriticalAtZero Φ₁ Ψ ∧ IsSubcriticalAtInfty Φ₂ Ψ ∧
      (∀ k, ∫ x, Φ₁ (u k x) ≤ 1) ∧ (∀ k, ∫ x, Φ₂ (u k x) ≤ 3) ∧
      (∀ r > 0, IsLocallyVanishing Φ₁ u r) ∧
      IsMidLevelTight u ∧
      (∀ k, ∫ x, Ψ (u k x) = 1) ∧
      ¬ Tendsto (fun k ↦ ∫ x, Ψ (u k x)) atTop (𝓝 0) := by
  refine ⟨annulusPhi1, annulusPhi2, annulusPsi, annulusSeq,
    measurable_annulusPhi1, measurable_annulusPhi2, measurable_annulusPsi, measurable_annulusSeq,
    isVanishingOnlyAtZero_annulusPhi1, isVanishingOnlyAtZero_annulusPhi2,
    isVanishingOnlyAtZero_annulusPsi,
    isSubcriticalAtZero_annulus, isSubcriticalAtInfty_annulus,
    fun k ↦ ?_, fun k ↦ ?_,
    fun r _ ↦ isLocallyVanishing_annulusSeq r,
    isMidLevelTight_annulusSeq,
    integral_annulusPsi_eq,
    ?_⟩
  · rw [integral_annulusPhi1_eq k]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact div_le_one_of_le₀ hk1 (by positivity)
  · rw [integral_annulusPhi2_eq k]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    linarith
  · intro hlim
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hcongr : (fun k : ℕ ↦ ∫ x, annulusPsi (annulusSeq k x)) = fun _ ↦ (1 : ℝ) :=
      funext integral_annulusPsi_eq
    rw [hcongr] at hlim
    exact one_ne_zero (tendsto_nhds_unique hconst hlim)

end Counterexamples

end Papers.arxiv_2301_04389
