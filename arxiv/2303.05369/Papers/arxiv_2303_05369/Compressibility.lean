module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.Defs

import PaperLib.Probability.LargeDeviations.TypeCovering
import PaperLib.Probability.Moments.SquaredSubgaussianMGF
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Moments.Basic

/-!
# Variable-Size Compressibility and Type-Covering Generalization Bounds

Formalization of Section 2 (`def:compressOld`, `distortion-measure`, `def:varComp`,
`th:compressibility`, repaired `th:covering`, and the prior-KL remark on l. 188) and
Appendices C.1 and C.2 of *Data-dependent Generalization Bounds via Variable-Size Compressibility*
(`main.tex`).

## Main declarations

* `Papers.«arxiv-2303.05369».avgDistortion`, `avgDistortion_def`, `avgDistortion_zero`,
  `oldDistortion`, `oldDistortion_def`, `oldDistortion_self`,
  `sqGenDistortion`, `sqGenDistortion_def`, `sqGenDistortion_self`.
* `Papers.«arxiv-2303.05369».IsFixedSizeCompressible`, `isFixedSizeCompressible_def`,
  `isFixedSizeCompressible_iff`.
* `Papers.«arxiv-2303.05369».IsVarCompressible`, `isVarCompressible_def`,
  `isVarCompressible_iff`, `isVarCompressible_const_iff_isFixedSizeCompressible`.
* `Papers.«arxiv-2303.05369».prob_genError_le_of_isVarCompressible`.
* `Papers.«arxiv-2303.05369».isVarCompressible_of_covering`.
* `Papers.«arxiv-2303.05369».prior_kl_condition_eq`.

## Source correspondence

* `\label{def:compressOld}` & `\label{eq:oldComp}` (`main.tex`, ll. 129–136):
  `avgDistortion`, `oldDistortion`, `IsFixedSizeCompressible`, `isFixedSizeCompressible_def`,
  `isFixedSizeCompressible_iff`.
* `\label{distortion-measure}` (`main.tex`, eq. `(5)`, ll. 156–160):
  `sqGenDistortion`, `sqGenDistortion_def`, `avgDistortion`.
* `\label{def:varComp}` & `\label{eq:condComp}` (`main.tex`, eq. `(6)`, ll. 162–167):
  `IsVarCompressible`, `isVarCompressible_def`, `isVarCompressible_iff`,
  `isVarCompressible_const_iff_isFixedSizeCompressible`.
* `\label{th:compressibility}` & Appendix C.1 (`\label{pr:compressibility}`, ll. 169–170, 730–771):
  `prob_genError_le_of_isVarCompressible`.
* `\label{th:covering}` & Appendix C.2 (`\label{pr:covering}`, ll. 176–185, 777–861):
  `isVarCompressible_of_covering`.
* Prior-KL remark (`main.tex`, l. 188): `prior_kl_condition_eq`.
-/

public section

namespace Papers.arxiv_2303_05369

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

section GenDistortions

variable {Z W : Type*}

/-- Linear generalization-error distortion
$\tilde{d}(s, w, \hat{w}) = \mathrm{gen}(s, w) - \mathrm{gen}(s, \hat{w})$. -/
noncomputable def oldDistortion [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w wh : W) : ℝ :=
  genError μ ℓ s w - genError μ ℓ s wh

/-- Definitional unfolding of `oldDistortion`. -/
theorem oldDistortion_def [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w wh : W) :
    oldDistortion μ ℓ s w wh = genError μ ℓ s w - genError μ ℓ s wh := (rfl)

@[simp, grind =]
theorem oldDistortion_self [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    oldDistortion μ ℓ s w w = 0 := sub_self _

/-- Squared generalization-error distortion
$d(s, w, \hat{w}) = \mathrm{gen}(s, w)^2 - \mathrm{gen}(s, \hat{w})^2$. -/
noncomputable def sqGenDistortion [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w wh : W) : ℝ :=
  genError μ ℓ s w ^ 2 - genError μ ℓ s wh ^ 2

/-- Definitional unfolding of `sqGenDistortion`. -/
theorem sqGenDistortion_def [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w wh : W) :
    sqGenDistortion μ ℓ s w wh = genError μ ℓ s w ^ 2 - genError μ ℓ s wh ^ 2 := (rfl)

@[simp, grind =]
theorem sqGenDistortion_self [MeasurableSpace Z] {n : ℕ}
    (μ : Measure Z) (ℓ : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    sqGenDistortion μ ℓ s w w = 0 := sub_self _

end GenDistortions

section DistortionAndCompressibility

variable {S W Wh : Type*}

/-- Block-averaged distortion
$d_m(s^m, w^m, \hat{w}^m) = \frac{1}{m} \sum_{i=1}^m d(s_i, w_i, \hat{w}_i)$. -/
noncomputable def avgDistortion (d : S → W → Wh → ℝ) (m : ℕ)
    (s : Fin m → S) (w : Fin m → W) (wh : Fin m → Wh) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, d (s i) (w i) (wh i)

/-- Definitional unfolding of `avgDistortion`. -/
theorem avgDistortion_def (d : S → W → Wh → ℝ) (m : ℕ)
    (s : Fin m → S) (w : Fin m → W) (wh : Fin m → Wh) :
    avgDistortion d m s w wh = (m : ℝ)⁻¹ * ∑ i : Fin m, d (s i) (w i) (wh i) := (rfl)

@[simp, grind =]
theorem avgDistortion_zero (d : S → W → Wh → ℝ)
    (s : Fin 0 → S) (w : Fin 0 → W) (wh : Fin 0 → Wh) :
    avgDistortion d 0 s w wh = 0 := by
  simp [avgDistortion_def]

/-- Fixed-size `(R, ε, δ; d_m)`-compressibility via `EReal`-valued `ENNReal.log` and
`Filter.liminf`, avoiding `Real.log 0 = 0` truncation. -/
def IsFixedSizeCompressible [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (d : S → W → Wh → ℝ) (R ε δ : ℝ) : Prop :=
  0 ≤ R ∧ 0 < δ ∧ ∃ (l : ℕ → ℕ) (book : ∀ m : ℕ, Fin (l m) → Fin m → Wh),
    (∀ m : ℕ, (l m : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
    (Real.log (1 / δ) : EReal) ≤ Filter.liminf (fun m : ℕ ↦
      -((m : ℝ) : EReal)⁻¹ * ENNReal.log (Measure.pi (fun _ : Fin m ↦ P)
        {x : Fin m → S × W | ∀ j : Fin (l m),
          ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)}))
      Filter.atTop

/-- Definitional unfolding of `IsFixedSizeCompressible`. -/
theorem isFixedSizeCompressible_def [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (d : S → W → Wh → ℝ) (R ε δ : ℝ) :
    IsFixedSizeCompressible P d R ε δ =
      (0 ≤ R ∧ 0 < δ ∧ ∃ (l : ℕ → ℕ) (book : ∀ m : ℕ, Fin (l m) → Fin m → Wh),
        (∀ m : ℕ, (l m : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
        (Real.log (1 / δ) : EReal) ≤ Filter.liminf (fun m : ℕ ↦
          -((m : ℝ) : EReal)⁻¹ * ENNReal.log (Measure.pi (fun _ : Fin m ↦ P)
            {x : Fin m → S × W | ∀ j : Fin (l m),
              ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)}))
          Filter.atTop) := (rfl)

/-- Variable-size `(R_{S,W}, ε, δ; d_m)`-compressibility with `1`-indexed hypothesis books and
`EReal`-valued `ENNReal.log` exponent, avoiding `Real.log 0 = 0` and `1 / 0 = 0` artifacts. -/
def IsVarCompressible [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (d : S → W → Wh → ℝ) (R : S → W → ℝ) (Rmax ε δ : ℝ) : Prop :=
  0 < δ ∧ (∀ s w, 0 ≤ R s w) ∧ (∀ s w, R s w ≤ Rmax) ∧
    ∃ book : ∀ m : ℕ, ℕ → Fin m → Wh,
      (Real.log (1 / δ) : EReal) ≤ Filter.liminf (fun m : ℕ ↦
        -((m : ℝ) : EReal)⁻¹ * ENNReal.log (Measure.pi (fun _ : Fin m ↦ P)
          {x : Fin m → S × W | ∀ j : ℕ, 1 ≤ j →
            (j : ℝ) ≤ Real.exp (∑ i : Fin m, R (x i).1 (x i).2) →
            (j : ℝ) ≤ Real.exp ((m : ℝ) * Rmax) →
            ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)}))
        Filter.atTop

/-- Definitional unfolding of `IsVarCompressible`. -/
theorem isVarCompressible_def [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) (d : S → W → Wh → ℝ) (R : S → W → ℝ) (Rmax ε δ : ℝ) :
    IsVarCompressible P d R Rmax ε δ =
      (0 < δ ∧ (∀ s w, 0 ≤ R s w) ∧ (∀ s w, R s w ≤ Rmax) ∧
        ∃ book : ∀ m : ℕ, ℕ → Fin m → Wh,
          (Real.log (1 / δ) : EReal) ≤ Filter.liminf (fun m : ℕ ↦
            -((m : ℝ) : EReal)⁻¹ * ENNReal.log (Measure.pi (fun _ : Fin m ↦ P)
              {x : Fin m → S × W | ∀ j : ℕ, 1 ≤ j →
                (j : ℝ) ≤ Real.exp (∑ i : Fin m, R (x i).1 (x i).2) →
                (j : ℝ) ≤ Real.exp ((m : ℝ) * Rmax) →
                ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)}))
            Filter.atTop) := (rfl)

private lemma coe_le_liminf_neg_inv_mul_log_iff (a : ℕ → ℝ≥0∞) (L : ℝ) :
    (L : EReal) ≤ Filter.liminf (fun m : ℕ ↦ -((m : ℝ) : EReal)⁻¹ * ENNReal.log (a m))
        Filter.atTop ↔
      ∀ ν : ℝ, 0 < ν → ∀ᶠ m : ℕ in Filter.atTop,
        a m ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * (L - ν)))) := by
  let f : ℕ → EReal := fun m ↦ -((m : ℝ) : EReal)⁻¹ * ENNReal.log (a m)
  have hmul_cancel : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) : EReal) * ((m : ℝ) : EReal)⁻¹ = 1 := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [← EReal.coe_inv, ← EReal.coe_mul, mul_inv_cancel₀ hm_pos.ne', EReal.coe_one]
  have hinv_neg_mul : ∀ (m : ℕ) (r : ℝ), 1 ≤ m →
      -((m : ℝ) : EReal)⁻¹ * (-((m : ℝ) * r) : EReal) = (r : EReal) := fun m r hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [← EReal.coe_inv, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_mul]
    congr 1
    field_simp [hm_pos.ne']
  constructor
  · intro hlim ν hν
    have hlt : ((L - ν : ℝ) : EReal) < Filter.liminf f Filter.atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hlim
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt, Filter.eventually_ge_atTop 1] with
        m hm h1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr h1
    have hm_nonneg : (0 : EReal) ≤ ((m : ℝ) : EReal) := EReal.coe_nonneg.mpr hm_pos.le
    have h1' : -f m ≤ -((L - ν : ℝ) : EReal) := EReal.neg_le_neg_iff.mpr hm.le
    have hneg_eq : -f m = ((m : ℝ) : EReal)⁻¹ * ENNReal.log (a m) := by
      dsimp [f]
      rw [neg_mul, neg_neg]
    rw [hneg_eq, ← EReal.coe_neg (L - ν)] at h1'
    have h2 : ((m : ℝ) : EReal) * (((m : ℝ) : EReal)⁻¹ * ENNReal.log (a m)) ≤
        ((m : ℝ) : EReal) * ((-(L - ν) : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left h1' hm_nonneg
    rw [← mul_assoc, hmul_cancel m h1, one_mul, ← EReal.coe_mul] at h2
    have hexp := EReal.exp_monotone h2
    rw [ENNReal.exp_log, EReal.exp_coe, show (m : ℝ) * -(L - ν) = -((m : ℝ) * (L - ν)) by ring]
      at hexp
    exact hexp
  · intro hev
    by_contra! hlt
    have hr_ex : ∃ r : ℝ, Filter.liminf f Filter.atTop < (r : EReal) ∧ r < L := by
      cases hlim : Filter.liminf f Filter.atTop using EReal.rec with
      | bot => exact ⟨L - 1, hlim.symm ▸ EReal.bot_lt_coe (L - 1), by linarith⟩
      | top => exact absurd (hlim ▸ hlt) (not_lt_of_ge le_top)
      | coe c =>
        have hcL : c < L := EReal.coe_lt_coe_iff.mp (hlim ▸ hlt)
        exact ⟨(c + L) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    obtain ⟨r, hlim_lt, hrL⟩ := hr_ex
    have hev' : ∀ᶠ m : ℕ in Filter.atTop, (r : EReal) ≤ f m := by
      filter_upwards [hev (L - r) (sub_pos.mpr hrL), Filter.eventually_ge_atTop 1] with m hm h1
      have hlog := ENNReal.log_monotone hm
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
      have hneg_le : -((m : ℝ) : EReal)⁻¹ ≤ 0 := by
        rw [← EReal.coe_inv, ← EReal.coe_neg]
        exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg m)))
      have hmul := EReal.mul_le_mul_of_nonpos_right hlog hneg_le
      rw [mul_comm (ENNReal.log (a m)), mul_comm _ (-((m : ℝ) : EReal)⁻¹)] at hmul
      refine le_trans ?_ hmul
      rw [show L - (L - r) = r by ring]
      exact (hinv_neg_mul m r h1).ge
    exact hlim_lt.not_ge (Filter.le_liminf_of_le (by isBoundedDefault) hev')

/-- Tail-decay characterization of `IsFixedSizeCompressible`: the `EReal` `liminf` exponent bound
is equivalent to eventual exponential excess-distortion decay `≤ exp (-m * (log (1 / δ) - ν))` for
every `ν > 0`. -/
theorem isFixedSizeCompressible_iff [MeasurableSpace S] [MeasurableSpace W]
    {P : Measure (S × W)} {d : S → W → Wh → ℝ} {R ε δ : ℝ} :
    IsFixedSizeCompressible P d R ε δ ↔
      0 ≤ R ∧ 0 < δ ∧ ∃ (l : ℕ → ℕ) (book : ∀ m : ℕ, Fin (l m) → Fin m → Wh),
        (∀ m : ℕ, (l m : ℝ) ≤ Real.exp ((m : ℝ) * R)) ∧
        ∀ ν : ℝ, 0 < ν → ∀ᶠ m : ℕ in Filter.atTop,
          Measure.pi (fun _ : Fin m ↦ P)
            {x : Fin m → S × W | ∀ j : Fin (l m),
              ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)} ≤
            ENNReal.ofReal (Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν)))) := by
  rw [isFixedSizeCompressible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists₂_congr fun l book ↦ and_congr_right fun _ ↦ ?_
  exact coe_le_liminf_neg_inv_mul_log_iff _ _

/-- Tail-decay characterization of `IsVarCompressible`: the `EReal` `liminf` exponent bound is
equivalent to eventual exponential excess-distortion decay `≤ exp (-m * (log (1 / δ) - ν))` for
every `ν > 0`. -/
theorem isVarCompressible_iff [MeasurableSpace S] [MeasurableSpace W]
    {P : Measure (S × W)} {d : S → W → Wh → ℝ} {R : S → W → ℝ} {Rmax ε δ : ℝ} :
    IsVarCompressible P d R Rmax ε δ ↔
      0 < δ ∧ (∀ s w, 0 ≤ R s w) ∧ (∀ s w, R s w ≤ Rmax) ∧
        ∃ book : ∀ m : ℕ, ℕ → Fin m → Wh,
          ∀ ν : ℝ, 0 < ν → ∀ᶠ m : ℕ in Filter.atTop,
            Measure.pi (fun _ : Fin m ↦ P)
              {x : Fin m → S × W | ∀ j : ℕ, 1 ≤ j →
                (j : ℝ) ≤ Real.exp (∑ i : Fin m, R (x i).1 (x i).2) →
                (j : ℝ) ≤ Real.exp ((m : ℝ) * Rmax) →
                ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)} ≤
              ENNReal.ofReal (Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν)))) := by
  rw [isVarCompressible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun book ↦ ?_
  exact coe_le_liminf_neg_inv_mul_log_iff _ _

/-- Constant-rate specialization: variable-size compressibility with constant rate `R s w = r` and
`Rmax = r` agrees with fixed-size compressibility at rate `r` when `Wh` is nonempty. -/
theorem isVarCompressible_const_iff_isFixedSizeCompressible
    [MeasurableSpace S] [MeasurableSpace W] [Nonempty S] [Nonempty W] [Nonempty Wh]
    {P : Measure (S × W)} {d : S → W → Wh → ℝ} {r ε δ : ℝ} :
    IsVarCompressible P d (fun _ _ ↦ r) r ε δ ↔ IsFixedSizeCompressible P d r ε δ := by
  rw [isVarCompressible_iff, isFixedSizeCompressible_iff]
  constructor
  · rintro ⟨hδ, hr, -, book, hbook⟩
    have hr0 : 0 ≤ r := hr (Classical.arbitrary S) (Classical.arbitrary W)
    refine ⟨hr0, hδ, fun m ↦ ⌊Real.exp ((m : ℝ) * r)⌋₊, fun m j ↦ book m (j.val + 1),
      fun m ↦ Nat.floor_le (Real.exp_nonneg _), fun ν hν ↦ ?_⟩
    filter_upwards [hbook ν hν] with m hm
    refine (measure_mono fun x hx ↦ ?_).trans hm
    intro j hj1 hje1 _
    have hj_le : j ≤ ⌊Real.exp ((m : ℝ) * r)⌋₊ := by
      refine Nat.le_floor ?_
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hje1
    have hj_lt : j - 1 < ⌊Real.exp ((m : ℝ) * r)⌋₊ := by omega
    exact (hx ⟨j - 1, hj_lt⟩).trans_eq (by congr 2; exact Nat.sub_add_cancel hj1)
  · rintro ⟨hr0, hδ, l, book, hl, hbook⟩
    refine ⟨hδ, fun _ _ ↦ hr0, fun _ _ ↦ le_rfl,
      fun m j ↦ if hj : 1 ≤ j ∧ j ≤ l m then book m ⟨j - 1, by omega⟩
        else fun _ ↦ Classical.arbitrary Wh,
      fun ν hν ↦ ?_⟩
    filter_upwards [hbook ν hν] with m hm
    refine (measure_mono fun x hx ↦ ?_).trans hm
    intro j
    have hj1 : 1 ≤ j.val + 1 := by omega
    have hjl : j.val + 1 ≤ l m := by omega
    have hje : ((j.val + 1 : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * r) :=
      (Nat.cast_le.mpr hjl).trans (hl m)
    have h := hx (j.val + 1) hj1
      (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hje)
      hje
    simpa [hj1, hjl] using h

end DistortionAndCompressibility

section CompressibilityTailBound

private lemma sqrt_lt_imp_lt_sq {a b : ℝ} (h : Real.sqrt a < b) : a < b ^ 2 := by
  have hb : 0 < b := (Real.sqrt_nonneg a).trans_lt h
  by_cases ha : a < 0
  · exact ha.trans (sq_pos_of_pos hb)
  · rw [not_lt] at ha
    have hsq : Real.sqrt a ^ 2 < b ^ 2 :=
      pow_lt_pow_left₀ h (Real.sqrt_nonneg a) (by norm_num)
    rwa [Real.sq_sqrt ha] at hsq

private lemma sum_Icc_inv_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N → ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := sum_Icc_inv_le_one_add_log (N + 1) (by omega)
    have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hN2_pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
    have hsplit : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hlog_step : ((N + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log ((N + 2 : ℕ) : ℝ) -
        Real.log ((N + 1 : ℕ) : ℝ) := by
      have hratio_pos : 0 < ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by positivity
      have h1 : Real.log (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) ≤
          ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div hN1_pos.ne' hN2_pos.ne'] at h1
      have hdiff : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1 = -(((N + 2 : ℕ) : ℝ)⁻¹) := by
        push_cast; field_simp [hN2_pos.ne']; ring
      linarith
    linarith

private lemma harmonic_sum_exp_le (m : ℕ) (Rmax : ℝ) :
    ∑ j ∈ Finset.Icc 1 ⌊Real.exp ((m : ℝ) * Rmax)⌋₊, (j : ℝ)⁻¹ ≤
      1 + (m : ℝ) * max Rmax 0 := by
  set J : ℕ := ⌊Real.exp ((m : ℝ) * Rmax)⌋₊
  by_cases hJ : J = 0
  · rw [hJ, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ
    have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
    have hJ_le : (J : ℝ) ≤ Real.exp ((m : ℝ) * Rmax) := Nat.floor_le (Real.exp_nonneg _)
    have hlog : Real.log (J : ℝ) ≤ (m : ℝ) * Rmax := by
      calc Real.log (J : ℝ) ≤ Real.log (Real.exp ((m : ℝ) * Rmax)) := Real.log_le_log hJ_pos hJ_le
        _ = (m : ℝ) * Rmax := Real.log_exp _
    have hmax : (m : ℝ) * Rmax ≤ (m : ℝ) * max Rmax 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    linarith [sum_Icc_inv_le_one_add_log J hJ1]

private lemma eventually_one_add_mul_le_exp {C ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ m : ℕ in Filter.atTop, 1 + (m : ℝ) * C ≤ Real.exp ((m : ℝ) * ν) := by
  have hrate : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * ν) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hν
  have ht1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * ν * Real.exp (-((m : ℝ) * ν)))
      Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hrate
  have ht2 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.exp (-((m : ℝ) * ν)))
      Filter.atTop (𝓝 0) := by
    have h0 := tendsto_const_nhds.mul ht1 (a := 1 / ν)
    rw [mul_zero] at h0
    exact h0.congr fun m ↦ by field_simp [hν.ne']
  have hall : Filter.Tendsto
      (fun m : ℕ ↦ (1 + (m : ℝ) * C) * Real.exp (-((m : ℝ) * ν))) Filter.atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrate).add
      (tendsto_const_nhds.mul ht2 (a := C))
    simpa only [Function.comp_def, add_mul, mul_assoc, one_mul, add_zero, mul_zero,
      mul_left_comm C] using h0
  filter_upwards [(tendsto_order.mp hall).2 1 one_pos] with m hm
  calc 1 + (m : ℝ) * C
      = ((1 + (m : ℝ) * C) * Real.exp (-((m : ℝ) * ν))) * Real.exp ((m : ℝ) * ν) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((m : ℝ) * ν) := mul_le_mul_of_nonneg_right hm.le (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * ν) := one_mul _

private lemma single_codeword_sq_genError_tail {Z W : Type*} [MeasurableSpace Z]
    {n m : ℕ} (hn : 1 ≤ n) {μ : Measure Z} [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} {σ : ℝ≥0} (hℓ : ∀ w, Measurable (fun z ↦ ℓ z w))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (w : Fin m → W) {δ : ℝ} (hδ : 0 < δ) {j : ℕ} (hj : 1 ≤ j) :
    Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ μ))
        {s : Fin m → Fin n → Z |
          4 * (σ : ℝ) ^ 2 * (Real.log (j : ℝ) + (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
            (2 * (n : ℝ) - 1) <
            ∑ i : Fin m, genError μ ℓ (s i) (w i) ^ 2} ≤
      ENNReal.ofReal ((j : ℝ)⁻¹ * δ ^ m) := by
  let μn : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ μ)
  let μmn : Measure (Fin m → Fin n → Z) := Measure.pi (fun _ : Fin m ↦ μn)
  have hgen_sub : ∀ i : Fin m, HasSubgaussianMGF
      (fun s : Fin n → Z ↦ genError μ ℓ s (w i)) (σ ^ 2 / n) μn :=
    fun i ↦ genError_hasSubgaussianMGF hn (hsubG (w i))
  have hgen_meas : ∀ i : Fin m, Measurable (fun s : Fin n → Z ↦ genError μ ℓ s (w i)) :=
    fun i ↦ measurable_genError μ (hℓ (w i))
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  by_cases hσ : σ = 0
  · subst hσ
    have hae : ∀ i : Fin m, (fun s : Fin n → Z ↦ genError μ ℓ s (w i)) =ᵐ[μn] 0 := fun i ↦ by
      have h0 := hgen_sub i
      rw [zero_pow two_ne_zero, zero_div] at h0
      exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_prod : ∀ i : Fin m,
        (fun s : Fin m → Fin n → Z ↦ genError μ ℓ (s i) (w i)) =ᵐ[μmn] 0 := fun i ↦
      (measurePreserving_eval (fun _ : Fin m ↦ μn) i).quasiMeasurePreserving.ae_eq_comp (hae i)
    have hae_sum : (fun s : Fin m → Fin n → Z ↦ ∑ i : Fin m, genError μ ℓ (s i) (w i) ^ 2) =ᵐ[
        μmn] 0 := by
      filter_upwards [ae_all_iff.mpr hae_prod] with s hs
      simp [hs]
    have hzero : μmn {s : Fin m → Fin n → Z | 0 < ∑ i : Fin m, genError μ ℓ (s i) (w i) ^ 2} =
        0 := by
      refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae_sum)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hs ⊢
      exact hs.ne'
    rw [show Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ μ)) = μmn from rfl]
    rw [show (4 * ((0 : ℝ≥0) : ℝ) ^ 2 * (Real.log (j : ℝ) +
        (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1)) = 0 by simp]
    rw [hzero]
    exact bot_le
  · have hσ_pos : 0 < σ := pos_iff_ne_zero.mpr hσ
    have hc_pos : 0 < σ ^ 2 / n := div_pos (pow_pos hσ_pos 2) (Nat.cast_pos.mpr hn)
    let X : Fin m → (Fin m → Fin n → Z) → ℝ := fun i s ↦ genError μ ℓ (s i) (w i)
    have hindep : iIndepFun X μmn := iIndepFun_pi (fun i ↦ (hgen_meas i).aemeasurable)
    have hX : ∀ i : Fin m, HasSubgaussianMGF (X i) (σ ^ 2 / n) μmn := fun i ↦ by
      have hsub := hgen_sub i
      rw [← (measurePreserving_eval (fun _ : Fin m ↦ μn) i).map_eq] at hsub
      exact HasSubgaussianMGF.of_map (Y := fun s : Fin m → Fin n → Z ↦ s i)
        (measurable_pi_apply i).aemeasurable hsub
    let u : ℝ := (2 * (n : ℝ) - 1) / (4 * (σ : ℝ) ^ 2)
    have hu_pos : 0 < u := div_pos h2n1_pos (mul_pos (by norm_num) (pow_pos hσ_pos 2))
    have hcu : 2 * ((σ ^ 2 / n : ℝ≥0) : ℝ) * u < 1 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
      calc 2 * ((σ : ℝ) ^ 2 / n) * ((2 * (n : ℝ) - 1) / (4 * (σ : ℝ) ^ 2))
          = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp [hσ_pos.ne', hn_pos.ne']; ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hmgf_i : ∀ i : Fin m, mgf (fun s ↦ X i s ^ 2) μmn u ≤ Real.sqrt (2 * (n : ℝ)) :=
      fun i ↦ by
        have hbd := (hX i).integral_exp_two_mul_sub_one_sq_div_le hc_pos hn
        refine le_trans (le_of_eq ?_) hbd
        rw [mgf]
        refine integral_congr_ae (.of_forall fun s ↦ congrArg Real.exp ?_)
        rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
        dsimp [u]
        field_simp [hσ_pos.ne', hn_pos.ne']
    have hint_sum : Integrable (fun s ↦ Real.exp (u * ∑ i : Fin m, X i s ^ 2)) μmn :=
      hindep.integrable_exp_mul_sum_sq (s := Finset.univ) (fun i _ ↦ hX i) hu_pos.le
        (fun _ _ ↦ hcu)
    let t : ℝ := 4 * (σ : ℝ) ^ 2 *
      (Real.log (j : ℝ) + (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1)
    have hsub_t : {s : Fin m → Fin n → Z | t < ∑ i : Fin m, X i s ^ 2} ⊆
        {s : Fin m → Fin n → Z | t ≤ ∑ i : Fin m, X i s ^ 2} := fun _ (h : t < _) ↦ h.le
    have hchernoff := (measureReal_mono hsub_t (measure_ne_top _ _)).trans
      (measure_ge_le_exp_mul_mgf t hu_pos.le hint_sum)
    have hY_indep : iIndepFun (fun i s ↦ X i s ^ 2) μmn :=
      hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
    have hmgf_prod : mgf (fun s ↦ ∑ i : Fin m, X i s ^ 2) μmn u =
        ∏ i : Fin m, mgf (fun s ↦ X i s ^ 2) μmn u := by
      simpa using ProbabilityTheory.iIndepFun.mgf_sum_of_aemeasurable hY_indep (s := Finset.univ)
        (fun i _ ↦ (hX i).aemeasurable.pow_const 2) (t := u)
    have htail : μmn.real {s : Fin m → Fin n → Z | t < ∑ i : Fin m, X i s ^ 2} ≤
        Real.exp (-u * t) * ∏ _i : Fin m, Real.sqrt (2 * (n : ℝ)) := by
      refine hchernoff.trans ?_
      rw [hmgf_prod]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ hmgf_i i) (Real.exp_pos _).le
    have hut : u * t = Real.log (j : ℝ) + (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ) := by
      dsimp [u, t]
      field_simp [hσ_pos.ne', h2n1_pos.ne']
    have hexp_eq : Real.exp (-u * t) * ∏ _i : Fin m, Real.sqrt (2 * (n : ℝ)) =
        (j : ℝ)⁻¹ * δ ^ m := by
      rw [show -u * t = -(u * t) by ring, hut, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log hj_pos, Real.exp_neg]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpos_sd : 0 < Real.sqrt (2 * (n : ℝ)) / δ :=
        div_pos (Real.sqrt_pos.mpr (by positivity)) hδ
      rw [Real.exp_nat_mul, Real.exp_log hpos_sd, div_pow, inv_div]
      have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) ^ m :=
        pow_pos (Real.sqrt_pos.mpr (by positivity)) m
      field_simp [hsq_pos.ne']
    rw [hexp_eq] at htail
    have hfin : μmn {s : Fin m → Fin n → Z | t < ∑ i : Fin m, X i s ^ 2} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal htail

/-- **Variable-size compressibility generalization tail bound** (`\label{th:compressibility}`):
if `P.fst = μ^{⊗ n}`, each `ℓ(·, w) - \mathcal{L}(w)` has `σ^2`-sub-Gaussian MGF under `μ`, and
`P` is `(R, ε, δ; d_m)`-variable-size compressible with respect to `sqGenDistortion`, then with
`P`-probability at least `1 - δ`,
`gen(S, W) ≤ √(4 σ^2 (R(S, W) + log (√(2 n) / δ)) / (2 n - 1) + ε)`. -/
theorem prob_genError_le_of_isVarCompressible {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {P : Measure ((Fin n → Z) × W)} {μ : Measure Z} [IsProbabilityMeasure μ]
    (hfst : P.fst = Measure.pi (fun _ : Fin n ↦ μ))
    {ℓ : Z → W → ℝ} {σ : ℝ≥0} {Wh : Set W}
    (hℓ : ∀ w, Measurable (fun z ↦ ℓ z w))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    {R : (Fin n → Z) → W → ℝ} {Rmax ε δ : ℝ}
    (hcomp : IsVarCompressible P (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : W))
      R Rmax ε δ) :
    P {p | Real.sqrt (4 * (σ : ℝ) ^ 2 *
        (R p.1 p.2 + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε) <
        genError μ ℓ p.1 p.2} ≤ ENNReal.ofReal δ ∧
      1 - δ ≤ P.real {p | genError μ ℓ p.1 p.2 ≤
        Real.sqrt (4 * (σ : ℝ) ^ 2 *
          (R p.1 p.2 + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε)} := by
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      ← Measure.fst, hfst, measure_univ]⟩
  obtain ⟨hδ, _, hRmax, book, hbook⟩ := (isVarCompressible_iff).mp hcomp
  let Δ : (Fin n → Z) → W → ℝ := fun s w ↦
    4 * (σ : ℝ) ^ 2 * (R s w + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) + ε
  let A : Set ((Fin n → Z) × W) := {p | Real.sqrt (Δ p.1 p.2) < genError μ ℓ p.1 p.2}
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hPA_le : P A ≤ ENNReal.ofReal δ := by
    have hp_le : ∀ ν : ℝ, 0 < ν → (P A).toReal ≤ δ * Real.exp ν := by
      intro ν hν
      have hpow_le : ∀ᶠ m : ℕ in Filter.atTop,
          (P A).toReal ^ m ≤ 2 * (δ * Real.exp ν) ^ m := by
        filter_upwards [hbook ν hν, eventually_one_add_mul_le_exp (C := max Rmax 0) hν,
            Filter.eventually_ge_atTop 1] with m hEm hexp_poly hm1
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
        let Pm : Measure (Fin m → (Fin n → Z) × W) := Measure.pi fun _ : Fin m ↦ P
        let μn : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
        let μmn : Measure (Fin m → Fin n → Z) := Measure.pi fun _ : Fin m ↦ μn
        let d : (Fin n → Z) → W → ↥Wh → ℝ :=
          fun s w wh ↦ sqGenDistortion μ ℓ s w (wh : W)
        let Em : Set (Fin m → (Fin n → Z) × W) :=
          {x | ∀ j : ℕ, 1 ≤ j →
            (j : ℝ) ≤ Real.exp (∑ i : Fin m, R (x i).1 (x i).2) →
            (j : ℝ) ≤ Real.exp ((m : ℝ) * Rmax) →
            ε < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (book m j)}
        let Jmax : ℕ := ⌊Real.exp ((m : ℝ) * Rmax)⌋₊
        let Gm : Set (Fin m → Fin n → Z) := ⋃ j ∈ Finset.Icc 1 Jmax,
          {s | 4 * (σ : ℝ) ^ 2 *
              (Real.log (j : ℝ) + (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
              (2 * (n : ℝ) - 1) <
              ∑ i : Fin m, genError μ ℓ (s i) ((book m j i : ↥Wh) : W) ^ 2}
        let π₁ : (Fin m → (Fin n → Z) × W) → (Fin m → Fin n → Z) := fun x i ↦ (x i).1
        have hπ₁_map : Pm.map π₁ = μmn := by
          dsimp [Pm, μmn, μn, π₁]
          rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable),
            show (fun (_ : Fin m) ↦ P.map Prod.fst) = (fun _ ↦ μn) from funext fun _ ↦ hfst]
        have hsub : (Set.univ.pi fun _ : Fin m ↦ A) ⊆ (π₁ ⁻¹' Gm) ∪ Em := by
          intro x hx
          by_cases hxE : x ∈ Em
          · exact Or.inr hxE
          · left
            simp only [Em, Set.mem_ofPred_eq, not_forall, not_lt] at hxE
            obtain ⟨j, hj1, hje_sum, hje_max, hdist⟩ := hxE
            have hj_le_Jmax : j ≤ Jmax := Nat.le_floor hje_max
            simp only [Set.mem_preimage, Gm, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
            refine ⟨j, ⟨hj1, hj_le_Jmax⟩, ?_⟩
            have hΔ_sum : ∑ i : Fin m, Δ (x i).1 (x i).2 <
                ∑ i : Fin m, genError μ ℓ (x i).1 (x i).2 ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin m)) fun i _ ↦ ?_
              have hxi : x i ∈ A := hx i (Set.mem_univ i)
              exact sqrt_lt_imp_lt_sq hxi
            rw [avgDistortion_def] at hdist
            have hdist_sum : ∑ i : Fin m, d (x i).1 (x i).2 (book m j i) ≤ (m : ℝ) * ε := by
              have hmul := mul_le_mul_of_nonneg_left hdist hm_pos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
            simp only [d, sqGenDistortion_def, Finset.sum_sub_distrib] at hdist_sum
            have hΔ_def_sum : ∑ i : Fin m, Δ (x i).1 (x i).2 =
                4 * (σ : ℝ) ^ 2 *
                  ((∑ i : Fin m, R (x i).1 (x i).2) +
                    (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
                  (2 * (n : ℝ) - 1) + (m : ℝ) * ε := by
              simp only [Δ, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hlogj : Real.log (j : ℝ) ≤ ∑ i : Fin m, R (x i).1 (x i).2 := by
              have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
              exact (Real.log_le_log hj_pos hje_sum).trans_eq (Real.log_exp _)
            have hmon : 4 * (σ : ℝ) ^ 2 *
                (Real.log (j : ℝ) + (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
                (2 * (n : ℝ) - 1) ≤
                4 * (σ : ℝ) ^ 2 *
                  ((∑ i : Fin m, R (x i).1 (x i).2) +
                    (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
                  (2 * (n : ℝ) - 1) := by gcongr
            dsimp [π₁]
            linarith
        have hGm_meas : MeasurableSet Gm := by
          refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ ?_
          exact measurableSet_lt measurable_const <| Finset.measurable_sum _ fun i _ ↦
            ((measurable_genError μ (hℓ (book m j i : W))).comp (measurable_pi_apply i)).pow_const 2
        have hGm_le : Pm (π₁ ⁻¹' Gm) ≤ ENNReal.ofReal (δ ^ m * (1 + (m : ℝ) * max Rmax 0)) := by
          have hπ₁_meas : Measurable π₁ :=
            Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
          rw [← Measure.map_apply hπ₁_meas hGm_meas, hπ₁_map]
          calc μmn Gm
              ≤ ∑ j ∈ Finset.Icc 1 Jmax, μmn
                  {s | 4 * (σ : ℝ) ^ 2 *
                      (Real.log (j : ℝ) + (m : ℝ) * Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
                      (2 * (n : ℝ) - 1) <
                      ∑ i : Fin m, genError μ ℓ (s i) ((book m j i : ↥Wh) : W) ^ 2} :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ j ∈ Finset.Icc 1 Jmax, ENNReal.ofReal ((j : ℝ)⁻¹ * δ ^ m) :=
                Finset.sum_le_sum fun j hj ↦ single_codeword_sq_genError_tail hn hℓ hsubG
                  (fun i ↦ (book m j i : W)) hδ (Finset.mem_Icc.mp hj).1
            _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 Jmax, (j : ℝ)⁻¹ * δ ^ m) :=
                (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
            _ = ENNReal.ofReal (δ ^ m * ∑ j ∈ Finset.Icc 1 Jmax, (j : ℝ)⁻¹) := by
                rw [← Finset.sum_mul, mul_comm]
            _ ≤ ENNReal.ofReal (δ ^ m * (1 + (m : ℝ) * max Rmax 0)) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (harmonic_sum_exp_le m Rmax) (pow_nonneg hδ.le _))
        have hpow_enn : (P A) ^ m ≤ Pm (π₁ ⁻¹' Gm) + Pm Em := by
          have hpi : Pm (Set.univ.pi fun _ : Fin m ↦ A) = (P A) ^ m := by
            rw [Measure.pi_pi]
            simp
          rw [← hpi]
          exact (measure_mono hsub).trans (measure_union_le _ _)
        have hδm_eq : δ ^ m * (1 + (m : ℝ) * max Rmax 0) ≤
            Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν))) := by
          have hδ_pow : δ ^ m = Real.exp (-((m : ℝ) * Real.log (1 / δ))) := by
            rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hδ]
          rw [hδ_pow, mul_sub, neg_sub, sub_eq_neg_add, Real.exp_add]
          exact mul_le_mul_of_nonneg_left hexp_poly (Real.exp_pos _).le
        have hsum_enn : (P A) ^ m ≤
            ENNReal.ofReal (Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν)))) +
              ENNReal.ofReal (Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν)))) :=
          hpow_enn.trans (add_le_add (hGm_le.trans (ENNReal.ofReal_le_ofReal hδm_eq)) hEm)
        have hsum_real : (P A).toReal ^ m ≤
            2 * Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν))) := by
          have h_toReal := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hsum_enn
          rw [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (Real.exp_pos _).le] at h_toReal
          linarith
        have hexp_split :
            Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν))) = (δ * Real.exp ν) ^ m := by
          have hδ_pow : δ ^ m = Real.exp ((m : ℝ) * Real.log δ) := by
            conv_lhs => rw [← Real.exp_log hδ]
            rw [← Real.exp_nat_mul]
          rw [mul_pow, hδ_pow, ← Real.exp_nat_mul, ← Real.exp_add, one_div, Real.log_inv]
          congr 1; ring
        rwa [hexp_split] at hsum_real
      by_contra! hgt
      have hratio_gt : 1 < (P A).toReal / (δ * Real.exp ν) :=
        (one_lt_div (mul_pos hδ (Real.exp_pos ν))).mpr hgt
      have htend : Filter.Tendsto (fun m : ℕ ↦ ((P A).toReal / (δ * Real.exp ν)) ^ m)
          Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hratio_gt
      have hgt2 : ∀ᶠ m : ℕ in Filter.atTop,
          (2 : ℝ) < ((P A).toReal / (δ * Real.exp ν)) ^ m :=
        (Filter.tendsto_atTop.mp htend 3).mono fun m hm ↦ by linarith
      obtain ⟨m₀, hm₀⟩ := (hgt2.and hpow_le).exists_forall_of_atTop
      obtain ⟨hm1, hm2⟩ := hm₀ m₀ le_rfl
      have hpow_pos : 0 < (δ * Real.exp ν) ^ m₀ := pow_pos (mul_pos hδ (Real.exp_pos ν)) m₀
      have hcontra : 2 * (δ * Real.exp ν) ^ m₀ < (P A).toReal ^ m₀ := by
        rw [div_pow, lt_div_iff₀ hpow_pos] at hm1
        exact hm1
      linarith
    have hp_le_δ : (P A).toReal ≤ δ := by
      have htend : Filter.Tendsto (fun ν : ℝ ↦ δ * Real.exp ν) (𝓝[>] 0) (𝓝 (δ * 1)) := by
        simpa using (tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0)).mono_left
          nhdsWithin_le_nhds
      rw [mul_one] at htend
      exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun ν hν ↦ hp_le ν hν))
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
    exact ENNReal.ofReal_le_ofReal hp_le_δ
  refine ⟨hPA_le, ?_⟩
  have hcompl_eq : {p : (Fin n → Z) × W | genError μ ℓ p.1 p.2 ≤ Real.sqrt (Δ p.1 p.2)} = Aᶜ := by
    ext p; simp [A]
  rw [hcompl_eq]
  have h1 : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    have hu : (1 : ℝ≥0∞) ≤ P A + P Aᶜ := by
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ ≤ P (A ∪ Aᶜ) := measure_mono (by simp)
        _ ≤ P A + P Aᶜ := measure_union_le _ _
    have hto :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hu
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
  have hPA_real : P.real A ≤ δ := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPA_le
    rwa [ENNReal.toReal_ofReal hδ.le] at hto
  linarith

end CompressibilityTailBound

section CoveringTheorem

private lemma eventually_poly_le_exp {k : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in Filter.atTop, ((m + 1 : ℝ) ^ k : ℝ) ≤ Real.exp ((m : ℝ) * η) := by
  have hrate : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * η) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hη
  have hlim_pow : Filter.Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hlim_m : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) * η) ^ k * Real.exp (-((m : ℝ) * η)))
      Filter.atTop (𝓝 0) := hlim_pow.comp hrate
  have hlim_ratio : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ)) ^ k)
      Filter.atTop (𝓝 ((1 + 0) ^ k)) := by
    refine ((tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr'
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)).pow k
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply]; field_simp
  have hprod : Filter.Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ k * Real.exp (-((m : ℝ) * η)))
      Filter.atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := (1 / η) ^ k)).mul (hlim_m.mul hlim_ratio)
    simp only [add_zero, one_pow, mul_one, mul_zero] at h0
    refine h0.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    simp_rw [div_pow, one_pow, mul_pow]
    field_simp [hη.ne', hm_ne]
  filter_upwards [(tendsto_order.mp hprod).2 1 one_pos] with m hm
  calc (m + 1 : ℝ) ^ k
      = ((m + 1 : ℝ) ^ k * Real.exp (-((m : ℝ) * η))) * Real.exp ((m : ℝ) * η) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((m : ℝ) * η) := mul_le_mul_of_nonneg_right hm.le (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * η) := one_mul _

/-- **Repaired variable-size covering theorem** (`\label{th:covering}`, Appendix C.2 eq. `(780)`):
on a finite space `(Fin n → Z) × W`, if for every `ν ∈ gDeltaSet P δ` the infimum of conditional
KL divergence `klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q)` over Markov kernels `p` with expected squared
generalization distortion `≤ ε` is at most `∫ R dν`, then `P` is variable-size compressible with
rate `R + ν₁`, maximum rate `sup R + ν₁`, distortion `ε + ν₂`, and error rate `δ`. -/
theorem isVarCompressible_of_covering {Z W : Type*}
    [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype W] [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {n : ℕ} (hn : 1 ≤ n) {P : Measure ((Fin n → Z) × W)} [IsProbabilityMeasure P]
    (μ : Measure Z) (ℓ : Z → W → ℝ) (Wh : Set W) (hWh : Wh.Nonempty)
    {R : (Fin n → Z) → W → ℝ} (hR : ∀ s w, 0 ≤ R s w)
    {ε δ ν₁ ν₂ : ℝ} (hδ : 0 < δ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hcov : ∀ ν ∈ gDeltaSet P δ,
      ⨅ (p : Kernel (Fin n → Z) ↥Wh) (_ : IsMarkovKernel p)
        (_ : ∫ z, sqGenDistortion μ ℓ z.1.1 z.1.2 (z.2 : W)
          ∂(ν ⊗ₘ (p.comap Prod.fst measurable_fst)) ≤ ε)
        (q : Measure ↥Wh) (_ : IsProbabilityMeasure q),
        klDiv (ν.fst ⊗ₘ p) (ν.fst.prod q) ≤ ENNReal.ofReal (∫ x, R x.1 x.2 ∂ν)) :
    IsVarCompressible P (fun s w (wh : ↥Wh) ↦ sqGenDistortion μ ℓ s w (wh : W))
      (fun s w ↦ R s w + ν₁)
      (Finset.univ.sup' Finset.univ_nonempty (fun p : (Fin n → Z) × W ↦ R p.1 p.2) + ν₁)
      (ε + ν₂) δ := by
  classical
  have : NeZero n := ⟨by omega⟩
  let S := Fin n → Z
  let Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × W ↦ R p.1 p.2)
  let d : S → W → ↥Wh → ℝ := fun s w wh ↦ sqGenDistortion μ ℓ s w (wh : W)
  have : Fintype ↥Wh := Fintype.ofFinite ↥Wh
  have : Nonempty ↥Wh := hWh.to_subtype
  let wh₀ : ↥Wh := Classical.arbitrary ↥Wh
  obtain ⟨m₀, hm₀_ge, hm₀⟩ :=
    ProbabilityTheory.exists_conditionalTypeCover d (ν₁ := ν₁ / 3) (ν₂ := ν₂)
      (by positivity) hν₂
  obtain ⟨m₁, hm₁⟩ := (eventually_poly_le_exp (k := Fintype.card (S × W))
    (η := ν₁ / 3) (by positivity)).exists_forall_of_atTop
  let M : ℕ := max m₀ m₁
  have hcover_Q : ∀ (m : ℕ), M ≤ m → ∀ Q ∈ TauCeti.Probability.empiricalTypes (S × W) (m - 1),
      (Q : Measure (S × W)) ∈ gDeltaSet P δ →
      ∃ (lQ : ℕ) (codeQ : Fin lQ → (Fin m → ↥Wh)),
        (lQ : ℝ) ≤ Real.exp ((m : ℝ) * (∫ x, R x.1 x.2 ∂(Q : Measure (S × W)) + 2 * ν₁ / 3)) ∧
        ∀ x : Fin m → S × W,
          (∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ TauCeti.Probability.typeClass (m - 1) Q) →
          ∃ j : Fin lQ, avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (codeQ j) ≤
            ε + ν₂ := by
    intro m hm Q hQ hQ_g
    have hm0 : m₀ ≤ m := (le_max_left m₀ m₁).trans hm
    let RQ : ℝ := ∫ x, R x.1 x.2 ∂(Q : Measure (S × W))
    have hRQ_nn : 0 ≤ RQ := integral_nonneg fun x ↦ hR x.1 x.2
    have hinf_lt :
        (⨅ (p : Kernel S ↥Wh) (_ : IsMarkovKernel p)
          (_ : ∫ z, d z.1.1 z.1.2 z.2 ∂((Q : Measure (S × W)) ⊗ₘ
            (p.comap Prod.fst measurable_fst)) ≤ ε)
          (q : Measure ↥Wh) (_ : IsProbabilityMeasure q),
          klDiv ((Q : Measure (S × W)).fst ⊗ₘ p) ((Q : Measure (S × W)).fst.prod q)) <
          ENNReal.ofReal (RQ + ν₁ / 3) := by
      refine (hcov (Q : Measure (S × W)) hQ_g).trans_lt ?_
      exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
    simp only [iInf_lt_iff] at hinf_lt
    obtain ⟨p, hp, hdist, q, hq, hkl⟩ := hinf_lt
    let κ : S → PMF ↥Wh := p.toPMF
    let q_pmf : PMF ↥Wh := q.toPMF
    have hκ_eq : ProbabilityTheory.pmfKernel κ = p :=
      (ProbabilityTheory.pmfKernel_def κ).trans (Kernel.ofPMF_toPMF p)
    have hq_eq : q_pmf.toMeasure = q := Measure.toPMF_toMeasure q
    have hdist_sum : (∑ a : S × W, (Q : Measure (S × W)).real {a} *
        ∑ c : ↥Wh, (κ a.1 c).toReal * d a.1 a.2 c) ≤ ε := by
      refine le_trans (le_of_eq ?_) hdist
      rw [Measure.integral_compProd Integrable.of_finite,
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul, Kernel.comap_apply, integral_fintype Integrable.of_finite]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [κ]
      simp [Kernel.toPMF_apply, smul_eq_mul, measureReal_def]
    have hkl' : klDiv (((Q : Measure (S × W)).map Prod.fst) ⊗ₘ ProbabilityTheory.pmfKernel κ)
        (((Q : Measure (S × W)).map Prod.fst).prod q_pmf.toMeasure) ≤
        ENNReal.ofReal (RQ + ν₁ / 3) := by
      rw [hκ_eq, hq_eq]
      exact hkl.le
    obtain ⟨lQ, hlQ, codeQ, hcodeQ⟩ :=
      hm₀ m hm0 Q hQ κ q_pmf ε (RQ + ν₁ / 3) (by linarith) hdist_sum hkl'
    refine ⟨lQ, codeQ, ?_, fun x hx ↦ ?_⟩
    · refine hlQ.trans_eq ?_
      congr 1; ring
    · obtain ⟨j, hj⟩ := hcodeQ x hx
      refine ⟨j, ?_⟩
      simpa [avgDistortion_def, one_div] using hj
  let QsOf : ℕ → Finset (ProbabilityMeasure (S × W)) := fun m ↦
    (TauCeti.Probability.finite_empiricalTypes (m - 1)).toFinset.filter
      fun Q ↦ (Q : Measure (S × W)) ∈ gDeltaSet P δ
  let lQOf : ∀ (m : ℕ), M ≤ m → QsOf m → ℕ := fun m hm Q ↦ (hcover_Q m hm Q.1
    ((TauCeti.Probability.finite_empiricalTypes (m - 1)).mem_toFinset.mp
      (Finset.mem_filter.mp Q.2).1)
    (Finset.mem_filter.mp Q.2).2).choose
  let codeQOf : ∀ (m : ℕ) (hm : M ≤ m) (Q : QsOf m), Fin (lQOf m hm Q) → (Fin m → ↥Wh) :=
    fun m hm Q ↦ (hcover_Q m hm Q.1
      ((TauCeti.Probability.finite_empiricalTypes (m - 1)).mem_toFinset.mp
        (Finset.mem_filter.mp Q.2).1)
      (Finset.mem_filter.mp Q.2).2).choose_spec.choose
  have hlQOf_le : ∀ (m : ℕ) (hm : M ≤ m) (Q : QsOf m),
      (lQOf m hm Q : ℝ) ≤
        Real.exp ((m : ℝ) * (∫ a, R a.1 a.2 ∂(Q.1 : Measure (S × W)) + 2 * ν₁ / 3)) :=
    fun m hm Q ↦ (hcover_Q m hm Q.1
      ((TauCeti.Probability.finite_empiricalTypes (m - 1)).mem_toFinset.mp
        (Finset.mem_filter.mp Q.2).1)
      (Finset.mem_filter.mp Q.2).2).choose_spec.choose_spec.1
  have hcodeQOf_cov : ∀ (m : ℕ) (hm : M ≤ m) (Q : QsOf m) (x : Fin m → S × W),
      (∃ h : m - 1 + 1 = m, x ∘ Fin.cast h ∈ TauCeti.Probability.typeClass (m - 1) Q.1) →
      ∃ j : Fin (lQOf m hm Q),
        avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (codeQOf m hm Q j) ≤ ε + ν₂ :=
    fun m hm Q ↦ (hcover_Q m hm Q.1
      ((TauCeti.Probability.finite_empiricalTypes (m - 1)).mem_toFinset.mp
        (Finset.mem_filter.mp Q.2).1)
      (Finset.mem_filter.mp Q.2).2).choose_spec.choose_spec.2
  let bookForM : ∀ m : ℕ, ℕ → Fin m → ↥Wh := fun m ↦
    if hm : M ≤ m then
      if hQs : (QsOf m).Nonempty then
        let r : ℕ := (QsOf m).card
        let e : QsOf m ≃ Fin r := (QsOf m).equivFin
        fun j ↦
          if hj0 : j = 0 then fun _ ↦ wh₀
          else
            let j₁ : ℕ := (j - 1) / r
            let j₂ : Fin r := ⟨(j - 1) % r, Nat.mod_lt _ hQs.card_pos⟩
            let Q := e.symm j₂
            if hj₁ : j₁ < lQOf m hm Q then codeQOf m hm Q ⟨j₁, hj₁⟩ else fun _ ↦ wh₀
      else fun _ _ ↦ wh₀
    else fun _ _ ↦ wh₀
  rw [isVarCompressible_iff]
  refine ⟨hδ, fun s w ↦ by linarith [hR s w],
    fun s w ↦ ?_, bookForM, fun ν hν ↦ ?_⟩
  · gcongr
    exact Finset.le_sup' (fun p : S × W ↦ R p.1 p.2) (Finset.mem_univ (s, w))
  let Pprob : ProbabilityMeasure (S × W) := ⟨P, inferInstance⟩
  have hev_sanov := ProbabilityTheory.eventually_pi_empiricalMeasure_klDiv_gt_le Pprob hδ hν
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_sanov
  rw [Filter.eventually_atTop]
  refine ⟨max M (K + 1), fun m hm ↦ ?_⟩
  have hmM : M ≤ m := (le_max_left M (K + 1)).trans hm
  have hmK : K ≤ m - 1 := by
    have h1 : K + 1 ≤ m := (le_max_right M (K + 1)).trans hm
    omega
  have hm1 : 1 ≤ m := (hm₀_ge.trans (le_max_left m₀ m₁)).trans hmM
  have hm_cast : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  let Em : Set (Fin m → S × W) :=
    {x | ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ Real.exp (∑ i : Fin m, (R (x i).1 (x i).2 + ν₁)) →
      (j : ℝ) ≤ Real.exp ((m : ℝ) * (Rmax + ν₁)) →
      ε + ν₂ < avgDistortion d m (fun i ↦ (x i).1) (fun i ↦ (x i).2) (bookForM m j)}
  let Bad : Set (Fin m → S × W) :=
    {x | (Real.log (1 / δ) : EReal) <
      (TauCeti.Probability.sanovRate Pprob
        (TauCeti.Probability.empiricalMeasureOfFintype (x ∘ Fin.cast hm_cast)) : EReal)}
  have hEm_sub : Em ⊆ Bad := by
    intro x hxEm
    by_contra hxBad
    simp only [Bad, Set.mem_ofPred_eq, not_lt, TauCeti.Probability.sanovRate_def] at hxBad
    let Q : ProbabilityMeasure (S × W) :=
      TauCeti.Probability.empiricalMeasureOfFintype (x ∘ Fin.cast hm_cast)
    have hQ_emp : Q ∈ TauCeti.Probability.empiricalTypes (S × W) (m - 1) :=
      TauCeti.Probability.empiricalMeasureOfFintype_mem_empiricalTypes _ _
    have hQ_g : (Q : Measure (S × W)) ∈ gDeltaSet P δ :=
      mem_gDeltaSet_iff.mpr ⟨inferInstance, hxBad⟩
    have hQ_mem : Q ∈ QsOf m := Finset.mem_filter.mpr
      ⟨(TauCeti.Probability.finite_empiricalTypes (m - 1)).mem_toFinset.mpr hQ_emp, hQ_g⟩
    have hQs_ne : (QsOf m).Nonempty := ⟨Q, hQ_mem⟩
    let r : ℕ := (QsOf m).card
    let e : QsOf m ≃ Fin r := (QsOf m).equivFin
    have hlQ_le := hlQOf_le m hmM ⟨Q, hQ_mem⟩
    have hcode_cov := hcodeQOf_cov m hmM ⟨Q, hQ_mem⟩
    obtain ⟨j₀, hj₀⟩ := hcode_cov x ⟨hm_cast, TauCeti.Probability.mem_typeClass_iff.mpr rfl⟩
    let j₂ : Fin r := e ⟨Q, hQ_mem⟩
    let j : ℕ := r * j₀.val + j₂.val + 1
    have hj1 : 1 ≤ j := by omega
    have hr_pos : 0 < r := hQs_ne.card_pos
    have hj_sub1 : j - 1 = r * j₀.val + j₂.val := by omega
    have hdiv : (j - 1) / r = j₀.val := by
      rw [hj_sub1, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt j₂.isLt, add_zero]
    have hmod : (j - 1) % r = j₂.val := by
      rw [hj_sub1, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
    have hbook_eq : bookForM m j = codeQOf m hmM ⟨Q, hQ_mem⟩ j₀ := by
      dsimp only [bookForM]
      have hj_ne0 : j ≠ 0 := by omega
      have hj₂_eq : (⟨(j - 1) % r, Nat.mod_lt _ hQs_ne.card_pos⟩ : Fin r) = j₂ := Fin.ext hmod
      have he_symm : e.symm ⟨(j - 1) % r, Nat.mod_lt _ hQs_ne.card_pos⟩ = ⟨Q, hQ_mem⟩ := by
        rw [hj₂_eq]; exact e.symm_apply_apply ⟨Q, hQ_mem⟩
      have hj₀_lt : (j - 1) / r < lQOf m hmM ⟨Q, hQ_mem⟩ := by rw [hdiv]; exact j₀.isLt
      rw [dite_eq_left_of_eq_true (eq_true hmM), dite_eq_left_of_eq_true (eq_true hQs_ne),
        dite_eq_right_of_eq_false (eq_false hj_ne0)]
      change (if hj₁ : (j - 1) / r < lQOf m hmM (e.symm ⟨(j - 1) % r, Nat.mod_lt _ hr_pos⟩)
        then codeQOf m hmM (e.symm ⟨(j - 1) % r, Nat.mod_lt _ hr_pos⟩) ⟨(j - 1) / r, hj₁⟩
        else fun _ ↦ wh₀) = codeQOf m hmM ⟨Q, hQ_mem⟩ j₀
      rw [he_symm, dite_eq_left_of_eq_true (eq_true hj₀_lt)]
      congr 1; exact Fin.ext hdiv
    have hr_le : (r : ℝ) ≤ (m + 1 : ℝ) ^ Fintype.card (S × W) := by
      have hcard_le : (QsOf m).card ≤
          (TauCeti.Probability.finite_empiricalTypes (α := S × W) (m - 1)).toFinset.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [← Set.ncard_eq_toFinset_card _ (TauCeti.Probability.finite_empiricalTypes (m - 1))]
        at hcard_le
      have hncard := (TauCeti.Probability.ncard_empiricalTypes_bounds (α := S × W) (m - 1)).2
      have hle' : r ≤ (m + 1) ^ Fintype.card (S × W) := by
        refine hcard_le.trans (hncard.trans_eq ?_)
        congr 1; omega
      exact_mod_cast hle'
    have hRQ_eq : ∫ a, R a.1 a.2 ∂(Q : Measure (S × W)) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, R (x i).1 (x i).2 := by
      dsimp [Q]
      rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x ∘ Fin.cast hm_cast)
        StronglyMeasurable.of_discrete, Fintype.card_fin, smul_eq_mul]
      have hcast_r : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_cast
      rw [hcast_r]
      congr 1
      exact (finCongr hm_cast).sum_comp fun i : Fin m ↦ R (x i).1 (x i).2
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hj_le_rl : j ≤ r * lQOf m hmM ⟨Q, hQ_mem⟩ := by
      have h1 : j₀.val + 1 ≤ lQOf m hmM ⟨Q, hQ_mem⟩ := j₀.isLt
      have h2 : j₂.val + 1 ≤ r := j₂.isLt
      calc j = r * j₀.val + j₂.val + 1 := rfl
        _ ≤ r * j₀.val + r := by omega
        _ = r * (j₀.val + 1) := by ring
        _ ≤ r * lQOf m hmM ⟨Q, hQ_mem⟩ := Nat.mul_le_mul_left r h1
    have hm_poly : ((m + 1 : ℝ) ^ Fintype.card (S × W)) ≤ Real.exp ((m : ℝ) * (ν₁ / 3)) :=
      hm₁ m ((le_max_right m₀ m₁).trans hmM)
    have hje_sum : (j : ℝ) ≤ Real.exp (∑ i : Fin m, (R (x i).1 (x i).2 + ν₁)) := by
      calc (j : ℝ)
          ≤ (r : ℝ) * (lQOf m hmM ⟨Q, hQ_mem⟩ : ℝ) := by exact_mod_cast hj_le_rl
        _ ≤ Real.exp ((m : ℝ) * (ν₁ / 3)) *
              Real.exp ((m : ℝ) * (∫ a, R a.1 a.2 ∂(Q : Measure (S × W)) + 2 * ν₁ / 3)) :=
            mul_le_mul (hr_le.trans hm_poly) hlQ_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp ((m : ℝ) * (ν₁ / 3) +
              (m : ℝ) * (((m : ℝ)⁻¹ * ∑ i : Fin m, R (x i).1 (x i).2) + 2 * ν₁ / 3)) := by
            rw [← Real.exp_add, hRQ_eq]
        _ = Real.exp (∑ i : Fin m, (R (x i).1 (x i).2 + ν₁)) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hm_pos.ne']
            ring
    have hje_max : (j : ℝ) ≤ Real.exp ((m : ℝ) * (Rmax + ν₁)) := by
      refine hje_sum.trans (Real.exp_le_exp.mpr ?_)
      calc ∑ i : Fin m, (R (x i).1 (x i).2 + ν₁)
          ≤ ∑ _i : Fin m, (Rmax + ν₁) := Finset.sum_le_sum fun i _ ↦ by
            gcongr
            exact Finset.le_sup' (fun p : S × W ↦ R p.1 p.2) (Finset.mem_univ (x i))
        _ = (m : ℝ) * (Rmax + ν₁) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt := hxEm j hj1 hje_sum hje_max
    rw [hbook_eq] at hlt
    exact (not_lt_of_ge hj₀) hlt
  have hBad_meas : Measure.pi (fun _ : Fin m ↦ P) Bad =
      Measure.pi (fun _ : Fin (m - 1 + 1) ↦ (Pprob : Measure (S × W)))
        {y | (Real.log (1 / δ) : EReal) <
          (TauCeti.Probability.sanovRate Pprob
            (TauCeti.Probability.empiricalMeasureOfFintype y) : EReal)} := by
    let e : (Fin (m - 1 + 1) → S × W) ≃ᵐ (Fin m → S × W) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ S × W) (finCongr hm_cast)
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m - 1 + 1) ↦ P)
        (Measure.pi fun _ : Fin m ↦ P) :=
      measurePreserving_piCongrLeft (fun _ : Fin m ↦ P) (finCongr hm_cast)
    have hpre : e ⁻¹' Bad = {y | (Real.log (1 / δ) : EReal) <
        (TauCeti.Probability.sanovRate Pprob
          (TauCeti.Probability.empiricalMeasureOfFintype y) : EReal)} := by
      ext y
      have he_eq : (e y ∘ Fin.cast hm_cast) = y := by
        funext i
        simp only [Function.comp_apply, e, MeasurableEquiv.coe_piCongrLeft,
          Equiv.piCongrLeft_apply]
        congr 1
      simp only [Set.mem_preimage, Bad, Set.mem_ofPred_eq, he_eq]
    rw [← hmp.map_eq, Measure.map_apply e.measurable .of_discrete, hpre]
    rfl
  calc Measure.pi (fun _ : Fin m ↦ P) Em
      ≤ Measure.pi (fun _ : Fin m ↦ P) Bad := measure_mono hEm_sub
    _ = Measure.pi (fun _ : Fin (m - 1 + 1) ↦ (Pprob : Measure (S × W)))
          {y | (Real.log (1 / δ) : EReal) <
            (TauCeti.Probability.sanovRate Pprob
              (TauCeti.Probability.empiricalMeasureOfFintype y) : EReal)} := hBad_meas
    _ ≤ ENNReal.ofReal (Real.exp (-((m - 1 : ℕ) + 1 : ℝ) * (Real.log (1 / δ) - ν))) := by
        simpa [neg_mul] using hK (m - 1) hmK
    _ = ENNReal.ofReal (Real.exp (-((m : ℝ) * (Real.log (1 / δ) - ν)))) := by
        congr 2; rw [show (((m - 1 : ℕ) + 1 : ℝ)) = (m : ℝ) by exact_mod_cast hm_cast]; ring

end CoveringTheorem

section PriorKLRemark

/-- **Prior-KL identity** (remark at `main.tex`, l. 188): for a prior `qPrior` on finite `W` such
that `∀ s, P.condKernel s ≪ qPrior` and any `ν ∈ gDeltaSet P δ`, the choice
`R s w = log ((P.condKernel s).rnDeriv qPrior w).toReal` satisfies
`D_{KL}(ν_{W|S} ν_S ‖ qPrior ν_S) - D_{KL}(ν_{S,W} ‖ P_{W|S} ν_S) = 𝔼_ν[R(S, W)]`. -/
theorem prior_kl_condition_eq {S W : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite W] [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {P ν : Measure (S × W)} [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    {qPrior : Measure W} [IsProbabilityMeasure qPrior] {δ : ℝ}
    (h_ac : ∀ s, P.condKernel s ≪ qPrior) (hν : ν ∈ gDeltaSet P δ) :
    (klDiv (ν.fst ⊗ₘ ν.condKernel) (ν.fst.prod qPrior)).toReal -
      (klDiv ν (ν.fst ⊗ₘ P.condKernel)).toReal =
      ∫ p, Real.log ((P.condKernel p.1).rnDeriv qPrior p.2).toReal ∂ν := by
  cases nonempty_fintype S; cases nonempty_fintype W
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_mem_gDeltaSet hν
  have hνP_ac : ν ≪ P := ac_of_mem_gDeltaSet hν
  have hdis_P : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  have hdis_ν : ν.fst ⊗ₘ ν.condKernel = ν := ν.disintegrate ν.condKernel
  have hcomp_sing : ∀ (μ : Measure S) (κ : Kernel S W) [IsFiniteMeasure μ] [IsFiniteKernel κ]
      (s : S) (w : W), (μ ⊗ₘ κ) {(s, w)} = μ {s} * κ s {w} := fun μ κ _ _ s w ↦ by
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton s) (measurableSet_singleton w)]
    simp
  have hcond_ac : ∀ s : S, ν.fst {s} ≠ 0 → ν.condKernel s ≪ P.condKernel s := fun s hs ↦
    Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      rw [← Set.Finite.coe_toFinset (Set.toFinite A), ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw0 : P.condKernel s {w} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite A).mem_toFinset.mp hw)) hA
      have hP0 : P {(s, w)} = 0 := by rw [← hdis_P, hcomp_sing, hw0, mul_zero]
      have hν0 : ν {(s, w)} = 0 := hνP_ac hP0
      rw [← hdis_ν, hcomp_sing] at hν0
      exact (mul_eq_zero.mp hν0).resolve_left hs
  have hcond_q : ∀ s : S, ν.fst {s} ≠ 0 → ν.condKernel s ≪ qPrior :=
    fun s hs ↦ (hcond_ac s hs).trans (h_ac s)
  have hkl1_eq : klDiv (ν.fst ⊗ₘ ν.condKernel) (ν.fst.prod qPrior) =
      ∑ s : S, ν.fst {s} * klDiv (ν.condKernel s) qPrior := by
    rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right, lintegral_fintype]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Kernel.const_apply, mul_comm]
  have hkl2_eq : klDiv ν (ν.fst ⊗ₘ P.condKernel) =
      ∑ s : S, ν.fst {s} * klDiv (ν.condKernel s) (P.condKernel s) := by
    nth_rw 1 [← hdis_ν]
    rw [TauCeti.klDiv_compProd_right, lintegral_fintype]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hterm1_ne_top : ∀ s ∈ (Finset.univ : Finset S),
      ν.fst {s} * klDiv (ν.condKernel s) qPrior ≠ ⊤ := fun s _ ↦ by
    by_cases hs : ν.fst {s} = 0
    · simp [hs]
    · exact ENNReal.mul_ne_top (measure_ne_top _ _)
        (klDiv_ne_top (hcond_q s hs) Integrable.of_finite)
  have hterm2_ne_top : ∀ s ∈ (Finset.univ : Finset S),
      ν.fst {s} * klDiv (ν.condKernel s) (P.condKernel s) ≠ ⊤ := fun s _ ↦ by
    by_cases hs : ν.fst {s} = 0
    · simp [hs]
    · exact ENNReal.mul_ne_top (measure_ne_top _ _)
        (klDiv_ne_top (hcond_ac s hs) Integrable.of_finite)
  rw [hkl1_eq, hkl2_eq, ENNReal.toReal_sum hterm1_ne_top, ENNReal.toReal_sum hterm2_ne_top,
    ← Finset.sum_sub_distrib]
  have hdiff_eq : ∑ s : S,
      ((ν.fst {s} * klDiv (ν.condKernel s) qPrior).toReal -
        (ν.fst {s} * klDiv (ν.condKernel s) (P.condKernel s)).toReal) =
      ∑ s : S, ν.fst.real {s} * ∫ w, llr (P.condKernel s) qPrior w ∂(ν.condKernel s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : ν.fst {s} = 0
    · simp [measureReal_def, hs]
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← mul_sub]
      congr 1
      have h1 := klDiv_of_ac_of_integrable (hcond_q s hs)
        (Integrable.of_finite (μ := ν.condKernel s))
      have h2 := klDiv_of_ac_of_integrable (hcond_ac s hs)
        (Integrable.of_finite (μ := ν.condKernel s))
      have h1_nn : 0 ≤ ∫ w, llr (ν.condKernel s) qPrior w ∂(ν.condKernel s) := by
        simpa using integral_llr_add_sub_measure_univ_nonneg (hcond_q s hs)
          (Integrable.of_finite (μ := ν.condKernel s))
      have h2_nn : 0 ≤ ∫ w, llr (ν.condKernel s) (P.condKernel s) w ∂(ν.condKernel s) := by
        simpa using integral_llr_add_sub_measure_univ_nonneg (hcond_ac s hs)
          (Integrable.of_finite (μ := ν.condKernel s))
      simp only [probReal_univ, add_sub_cancel_right] at h1 h2
      rw [h1, h2, ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal h2_nn]
      have hchain := TauCeti.llr_add_llr (hcond_ac s hs) (hcond_q s hs)
      have hint := integral_congr_ae hchain
      rw [Pi.add_def, integral_add Integrable.of_finite Integrable.of_finite] at hint
      linarith
  rw [hdiff_eq]
  conv_rhs => rw [← hdis_ν, Measure.integral_compProd Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [smul_eq_mul, llr_def]

end PriorKLRemark


end Papers.arxiv_2303_05369
