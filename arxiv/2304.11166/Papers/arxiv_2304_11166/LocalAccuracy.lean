module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Molinari, "A global accuracy
   characterisation of trust", arXiv:2304.11166 (v1), https://arxiv.org/abs/2304.11166. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11166.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Accuracy Characterisation of Deference

This module formalizes Section 2 of `globalAccTrust.tex`
(`arXiv:2304.11166v1`):

1. **Zero-threshold equivalence for global Total Trust**: `totallyTrusts_iff_zero`, proving
   that global Total Trust `TotallyTrusts π P` is equivalent to nonnegativity of
   `π(X | [P(X) ≥ 0])` for every gamble `X : W → ℝ`.
2. **Locally strictly proper inaccuracy scores**: `IsXExtensional`, `brierLocalScore`, and
   `thresholdBrierScore`, together with proofs that both scores are `X`-extensional and locally
   strictly proper.
3. **Theorem 1 (`local_accuracy_characterisation`)**: Dorst et al.'s local accuracy
   characterisation of Total Trust with respect to a fixed gamble `X`, proved via finite-world
   subgradient separation and telescoping over the sorted grid of realized previsions.

## Main declarations

* `Papers.arxiv_2304_11166.totallyTrusts_iff_zero`: reduction of global Total Trust to the
  zero-threshold condition `π(X | [P(X) ≥ 0]) ≥ 0`.
* `Papers.arxiv_2304_11166.IsXExtensional`: dependence of a local inaccuracy score `I_X` on `p`
  solely through `p X`.
* `Papers.arxiv_2304_11166.brierLocalScore`,
  `Papers.arxiv_2304_11166.isLocallyStrictlyProper_brierLocalScore`: local quadratic (Brier)
  inaccuracy score and its strict propriety.
* `Papers.arxiv_2304_11166.thresholdBrierScore`,
  `Papers.arxiv_2304_11166.isLocallyStrictlyProper_thresholdBrierScore`: threshold indicator
  plus quadratic perturbation score and its strict propriety.
* `Papers.arxiv_2304_11166.local_accuracy_characterisation`: Theorem 1 of Section 2.

## Source correspondence

* Section 2 (`globalAccTrust.tex:174-184`): `totallyTrusts_iff_zero`.
* Section 2 (`globalAccTrust.tex:190-202`): `IsXExtensional`, `brierLocalScore`,
  `thresholdBrierScore`, `isLocallyStrictlyProper_brierLocalScore`,
  `isLocallyStrictlyProper_thresholdBrierScore`.
* Section 2 (`globalAccTrust.tex:206-212`, Theorem 1): `local_accuracy_characterisation`.

## Formalization Notes

* In `globalAccTrust.tex:162-164` and `190-191`, the local statement of Theorem 1 omits the
  symmetric lower-threshold clause `π(X | [P(X) ≤ t]) ≤ t` and `X`-extensionality of `I_X` from
  Dorst et al. (2021). Both are included here; see `Papers/arxiv-2304.11166/Errata.lean` for
  finite-world counterexamples showing both conditions are necessary.
-/

public section

namespace Papers.arxiv_2304_11166

/-! ### 1. Zero-threshold characterization of global Total Trust -/

section ZeroThreshold

variable {W : Type*} [Fintype W]

/-- Global Total Trust `TotallyTrusts π P` holds if and only if `π(X | [P(X) ≥ 0]) ≥ 0` for
every gamble `X : W → ℝ` where `π([P(X) ≥ 0]) ≠ 0`. -/
theorem totallyTrusts_iff_zero {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    TotallyTrusts π P ↔
      ∀ X : W → ℝ, π ((expertGeEvent P X 0).indicator 1) ≠ 0 →
        0 ≤ condPrevision π (expertGeEvent P X 0) X := by
  refine ⟨fun hTT X h0 ↦ (hTT X).1 0 h0, fun h0 X ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · let Y : W → ℝ := X - fun _ ↦ t
    have hEv : expertGeEvent P Y 0 = expertGeEvent P X t := by
      ext w
      simp only [mem_expertGeEvent, Y, (hP w).map_sub, (hP w).apply_const]
      exact sub_nonneg
    have hY0 : π ((expertGeEvent P Y 0).indicator 1) ≠ 0 := by rwa [hEv]
    have hge := h0 Y hY0
    rw [hEv] at hge
    have hY_add : Y = X + fun _ ↦ -t := by ext w; simp [Y, sub_eq_add_neg]
    have hlin : condPrevision π (expertGeEvent P X t) Y =
        condPrevision π (expertGeEvent P X t) X - t := by
      rw [hY_add, condPrevision_add hπ, condPrevision_const hπ ht (-t), ← sub_eq_add_neg]
    linarith
  · let Z : W → ℝ := (fun _ ↦ t) - X
    have hEv : expertGeEvent P Z 0 = expertLeEvent P X t := by
      ext w
      simp only [mem_expertGeEvent, mem_expertLeEvent, Z, (hP w).map_sub, (hP w).apply_const]
      exact sub_nonneg
    have hZ0 : π ((expertGeEvent P Z 0).indicator 1) ≠ 0 := by rwa [hEv]
    have hge := h0 Z hZ0
    rw [hEv] at hge
    have hZ_add : Z = (fun _ ↦ t) + (-1 : ℝ) • X := by ext w; simp [Z, sub_eq_add_neg]
    have hlin : condPrevision π (expertLeEvent P X t) Z =
        t - condPrevision π (expertLeEvent P X t) X := by
      rw [hZ_add, condPrevision_add hπ, condPrevision_const hπ ht t, condPrevision_smul hπ]
      ring
    linarith

end ZeroThreshold

/-! ### 2. Locally strictly proper inaccuracy scores -/

section LocalProperScores

variable {W : Type*}

/-- A local inaccuracy measure `I_X : Prevision W → W → ℝ` is `X`-extensional iff `I_X p w`
depends on `p` solely through the expectation `p X`. -/
@[expose] def IsXExtensional (X : W → ℝ) (I_X : Prevision W → W → ℝ) : Prop :=
  ∀ (p q : Prevision W) (w : W), p X = q X → I_X p w = I_X q w

/-- Unapplied definition of `IsXExtensional`. -/
theorem isXExtensional_def (X : W → ℝ) (I_X : Prevision W → W → ℝ) :
    IsXExtensional X I_X =
      ∀ (p q : Prevision W) (w : W), p X = q X → I_X p w = I_X q w := rfl

/-- Unfolding characterization of `IsXExtensional`. -/
@[simp] theorem isXExtensional_iff {X : W → ℝ} {I_X : Prevision W → W → ℝ} :
    IsXExtensional X I_X ↔
      ∀ (p q : Prevision W) (w : W), p X = q X → I_X p w = I_X q w := Iff.rfl

/-- Local quadratic (Brier) inaccuracy score `(q X - X w) ^ 2` relative to gamble `X`. -/
@[expose] def brierLocalScore (X : W → ℝ) (q : Prevision W) (w : W) : ℝ :=
  (q X - X w) ^ 2

/-- Unapplied definition of `brierLocalScore`. -/
theorem brierLocalScore_def (X : W → ℝ) :
    brierLocalScore X = fun (q : Prevision W) (w : W) ↦ (q X - X w) ^ 2 := rfl

/-- Pointwise evaluation of `brierLocalScore`. -/
@[simp] theorem brierLocalScore_apply (X : W → ℝ) (q : Prevision W) (w : W) :
    brierLocalScore X q w = (q X - X w) ^ 2 := rfl

/-- `brierLocalScore X` is `X`-extensional. -/
theorem isXExtensional_brierLocalScore (X : W → ℝ) :
    IsXExtensional X (brierLocalScore X) := by
  intro p q w hpq
  simp [hpq]

private theorem coherent_brierLocalScore_diff [Fintype W] (X : W → ℝ)
    {p : Prevision W} (hp : IsCoherentPrevision p) (q : Prevision W) :
    p (fun w ↦ brierLocalScore X q w) - p (fun w ↦ brierLocalScore X p w) =
      (q X - p X) ^ 2 := by
  have hpt : (fun w ↦ brierLocalScore X q w) =
      (fun w ↦ brierLocalScore X p w) +
        ((fun _ : W ↦ (q X - p X) ^ 2) +
          (2 * (q X - p X)) • (fun w ↦ p X - X w)) := by
    ext w
    simp only [brierLocalScore_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsm := hp.map_smul (2 * (q X - p X)) (fun w ↦ p X - X w)
  have hsub : p (fun w ↦ p X - X w) = 0 := by
    have h := hp.map_sub (fun _ ↦ p X) X
    rw [hp.apply_const] at h
    change p (fun w ↦ p X - X w) = p X - p X at h
    linarith
  rw [hpt, hp.map_add, hp.map_add, hp.apply_const, hsm, hsub]
  ring

/-- The local quadratic (Brier) score is strictly proper. -/
theorem isLocallyStrictlyProper_brierLocalScore [Fintype W] (X : W → ℝ) :
    IsLocallyStrictlyProper X (brierLocalScore X) := by
  intro p q hp
  have hdiff := coherent_brierLocalScore_diff X hp q
  refine ⟨by linarith [sq_nonneg (q X - p X)], ⟨fun heq ↦ ?_, fun hpq ↦ ?_⟩⟩
  · have hsq : (q X - p X) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · rw [show (fun w ↦ brierLocalScore X p w) = (fun w ↦ brierLocalScore X q w) by
      ext w; simp [hpq]]

/-- Upper-threshold indicator score `-(X w - t) * 1_{t ≤ q X} + ε * (q X - X w) ^ 2`. -/
@[expose] noncomputable def thresholdBrierScore (X : W → ℝ) (t ε : ℝ) (q : Prevision W) (w : W) :
    ℝ :=
  -(X w - t) * (if t ≤ q X then 1 else 0) + ε * (q X - X w) ^ 2

/-- Unapplied definition of `thresholdBrierScore`. -/
theorem thresholdBrierScore_def (X : W → ℝ) (t ε : ℝ) :
    thresholdBrierScore X t ε = fun (q : Prevision W) (w : W) ↦
      -(X w - t) * (if t ≤ q X then 1 else 0) + ε * (q X - X w) ^ 2 := rfl

/-- Pointwise evaluation of `thresholdBrierScore`. -/
@[simp] theorem thresholdBrierScore_apply (X : W → ℝ) (t ε : ℝ) (q : Prevision W) (w : W) :
    thresholdBrierScore X t ε q w =
      -(X w - t) * (if t ≤ q X then 1 else 0) + ε * (q X - X w) ^ 2 := rfl

/-- `thresholdBrierScore X t ε` is `X`-extensional. -/
theorem isXExtensional_thresholdBrierScore (X : W → ℝ) (t ε : ℝ) :
    IsXExtensional X (thresholdBrierScore X t ε) := by
  intro p q w hpq
  simp [hpq]

/-- For every `ε > 0`, `thresholdBrierScore X t ε` is locally strictly proper. -/
theorem isLocallyStrictlyProper_thresholdBrierScore [Fintype W] (X : W → ℝ) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsLocallyStrictlyProper X (thresholdBrierScore X t ε) := by
  intro p q hp
  have heval : ∀ r : Prevision W,
      p (fun w ↦ thresholdBrierScore X t ε r w) =
        -(if t ≤ r X then 1 else 0) * (p X - t) + ε * p (fun w ↦ brierLocalScore X r w) := by
    intro r
    let c : ℝ := -(if t ≤ r X then 1 else 0)
    have hpt : (fun w ↦ thresholdBrierScore X t ε r w) =
        c • (X - fun _ ↦ t) + ε • (fun w ↦ brierLocalScore X r w) := by
      ext w
      dsimp [c]
      by_cases hr : t ≤ r X <;>
        simp [hr]
    have hsub1 : p (X - fun _ ↦ t) = p X - t := by
      rw [hp.map_sub, hp.apply_const]
    rw [hpt, hp.map_add, hp.map_smul, hp.map_smul, hsub1]
  have hdiff :
      p (fun w ↦ thresholdBrierScore X t ε q w) - p (fun w ↦ thresholdBrierScore X t ε p w) =
        (p X - t) * ((if t ≤ p X then 1 else 0) - (if t ≤ q X then 1 else 0)) +
          ε * (q X - p X) ^ 2 := by
    rw [heval q, heval p]
    have hb := coherent_brierLocalScore_diff X hp q
    have hlin :
        (-(if t ≤ q X then 1 else 0) * (p X - t) + ε * p (fun w ↦ brierLocalScore X q w)) -
          (-(if t ≤ p X then 1 else 0) * (p X - t) + ε * p (fun w ↦ brierLocalScore X p w)) =
        (p X - t) * ((if t ≤ p X then 1 else 0) - (if t ≤ q X then 1 else 0)) +
          ε * (p (fun w ↦ brierLocalScore X q w) - p (fun w ↦ brierLocalScore X p w)) := by
      ring
    rw [hlin, hb]
  have hterm1 :
      0 ≤ (p X - t) * ((if t ≤ p X then 1 else 0) - (if t ≤ q X then 1 else 0)) := by
    by_cases hpt : t ≤ p X <;> by_cases hqt : t ≤ q X
    · simp [hpt, hqt]
    · simp only [hpt, ↓reduceIte, hqt, sub_zero, mul_one]; linarith
    · simp only [hpt, ↓reduceIte, hqt, zero_sub, mul_neg, mul_one]; linarith
    · simp [hpt, hqt]
  have hterm2 : 0 ≤ ε * (q X - p X) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hpq ↦ ?_⟩⟩
  · have h2 : ε * (q X - p X) ^ 2 ≤ 0 := by linarith
    have hsq : (q X - p X) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h2 hε
    linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
  · rw [show (fun w ↦ thresholdBrierScore X t ε p w) = (fun w ↦ thresholdBrierScore X t ε q w) by
      ext w; simp [hpq]]

end LocalProperScores

/-! ### 3. Local accuracy characterisation of Total Trust (Theorem 1) -/

section Theorem1

private theorem apply_indicator_eq_zero {W : Type*} [Fintype W] {p : Prevision W}
    (hp : IsCoherentPrevision p) {A : Set W} (hA : p (A.indicator 1) = 0) (g : W → ℝ) :
    p (A.indicator g) = 0 := by
  classical
  rcases hp with ⟨μ, hμ⟩
  rw [hμ, expOfPMF_apply] at hA ⊢
  have hnonneg : ∀ w ∈ (Finset.univ : Finset W),
      0 ≤ (μ w).toReal * A.indicator (1 : W → ℝ) w := fun w _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hA
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  by_cases hwA : w ∈ A
  · have h0 := hall w hw
    simp only [Set.indicator_of_mem hwA, Pi.one_apply, mul_one] at h0
    simp [Set.indicator_of_mem hwA, h0]
  · simp [Set.indicator_of_notMem hwA]

private theorem IsCoherentPrevision.map_sum {W ι : Type*} [Fintype W]
    {p : Prevision W} (hp : IsCoherentPrevision p) (s : Finset ι) (f : ι → W → ℝ) :
    p (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change p 0 = 0
    exact hp.map_zero
  | @insert a s ha ih =>
    have hpt : (fun w ↦ ∑ i ∈ insert a s, f i w) = f a + fun w ↦ ∑ i ∈ s, f i w := by
      ext w
      simp [Finset.sum_insert ha]
    rw [hpt, hp.map_add, Finset.sum_insert ha, ih]

private def reflectScore {W : Type*} (I_neg : Prevision W → W → ℝ)
    (q : Prevision W) (w : W) : ℝ :=
  I_neg (fun Y ↦ -q (-Y)) w

private theorem reflectScore_isXExtensional {W : Type*} {X : W → ℝ}
    {I_neg : Prevision W → W → ℝ} (hExt : IsXExtensional (-X) I_neg) :
    IsXExtensional X (reflectScore I_neg) := by
  intro p q w hpq
  exact hExt _ _ w (by simp [hpq])

private theorem reflectScore_isLocallyStrictlyProper {W : Type*} [Fintype W] {X : W → ℝ}
    {I_neg : Prevision W → W → ℝ} (hI : IsLocallyStrictlyProper (-X) I_neg) :
    IsLocallyStrictlyProper X (reflectScore I_neg) := by
  intro p q hp
  have hp_neg : (fun Y : W → ℝ ↦ -p (-Y)) = p := by
    ext Y
    simp [hp.map_neg]
  obtain ⟨hle, heq⟩ := hI p (fun Y ↦ -q (-Y)) hp
  refine ⟨by simpa [reflectScore, hp_neg] using hle, ?_⟩
  have heq' :
      (p fun w ↦ reflectScore I_neg p w) = (p fun w ↦ reflectScore I_neg q w) ↔
        p (-X) = -q (-(-X)) := by
    simpa [reflectScore, hp_neg] using heq
  rw [heq', hp.map_neg, neg_neg]
  exact neg_inj

private theorem not_totallyTrustsWRT_implies_exists_violation {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) (X : W → ℝ)
    (hnot : ¬ TotallyTrustsWRT π P X) :
    ∃ I_X : Prevision W → W → ℝ,
      IsXExtensional X I_X ∧ IsLocallyStrictlyProper X I_X ∧
        π (fun w ↦ I_X π w) < π (fun w ↦ I_X (P w) w) := by
  have hupper : ∀ (Y : W → ℝ) (t : ℝ),
      π ((expertGeEvent P Y t).indicator 1) ≠ 0 →
      condPrevision π (expertGeEvent P Y t) Y < t →
      ∃ I_Y : Prevision W → W → ℝ,
        IsXExtensional Y I_Y ∧ IsLocallyStrictlyProper Y I_Y ∧
          π (fun w ↦ I_Y π w) < π (fun w ↦ I_Y (P w) w) := by
    intro Y t ht hlt
    let A := expertGeEvent P Y t
    have hpos : 0 < π (A.indicator 1) :=
      lt_of_le_of_ne (hπ.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) ht.symm
    have hnum : π (A.indicator Y) < t * π (A.indicator 1) := (div_lt_iff₀ hpos).mp hlt
    have hind : A.indicator (fun w ↦ Y w - t) = A.indicator Y - t • A.indicator 1 := by
      ext w; by_cases hw : w ∈ A <;> simp [hw]
    have hneg_ind : π (A.indicator (fun w ↦ Y w - t)) < 0 := by
      rw [hind, hπ.map_sub, hπ.map_smul]; linarith
    let c : ℝ := if t ≤ π Y then 1 else 0
    have hc_nonneg : 0 ≤ c * (π Y - t) := by
      by_cases hπt : t ≤ π Y
      · simp only [c, hπt, ↓reduceIte, one_mul]; linarith
      · simp [c, hπt]
    let δ : ℝ := -π (A.indicator (fun w ↦ Y w - t)) + c * (π Y - t)
    have hδ : 0 < δ := by linarith
    let B : ℝ := π (fun w ↦ brierLocalScore Y (P w) w - brierLocalScore Y π w)
    let ε : ℝ := δ / (|B| + 1)
    have hε : 0 < ε := div_pos hδ (by linarith [abs_nonneg B])
    refine ⟨thresholdBrierScore Y t ε, isXExtensional_thresholdBrierScore Y t ε,
      isLocallyStrictlyProper_thresholdBrierScore Y t hε, ?_⟩
    have hsub : (fun w ↦ thresholdBrierScore Y t ε (P w) w) -
        (fun w ↦ thresholdBrierScore Y t ε π w) =
        (-A.indicator (fun w ↦ Y w - t) + c • (Y - fun _ ↦ t)) +
          ε • (fun w ↦ brierLocalScore Y (P w) w - brierLocalScore Y π w) := by
      ext w
      simp only [thresholdBrierScore_apply, brierLocalScore_apply, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, c]
      by_cases hw : w ∈ A
      · have htw : t ≤ P w Y := hw
        simp only [Set.indicator_of_mem hw, htw, ↓reduceIte]; ring
      · have htw : ¬ t ≤ P w Y := hw
        simp only [Set.indicator_of_notMem hw, htw, ↓reduceIte]; ring
    have hdiff : π (fun w ↦ thresholdBrierScore Y t ε (P w) w) -
        π (fun w ↦ thresholdBrierScore Y t ε π w) = δ + ε * B := by
      rw [← hπ.map_sub, hsub, hπ.map_add, hπ.map_add, hπ.map_neg, hπ.map_smul, hπ.map_smul,
        hπ.map_sub, hπ.apply_const]
    have hlt_abs : ε * |B| < δ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [abs_nonneg B])]
      nlinarith
    have hεB : -δ < ε * B := by
      have habs : |ε * B| = ε * |B| := by rw [abs_mul, abs_of_pos hε]
      linarith [neg_abs_le (ε * B)]
    linarith
  rw [totallyTrustsWRT_iff, not_and_or] at hnot
  rcases hnot with h1 | h2
  · push Not at h1
    rcases h1 with ⟨t, ht, hlt⟩
    exact hupper X t ht hlt
  · push Not at h2
    rcases h2 with ⟨t, ht, hgt⟩
    have hEv : expertGeEvent P (-X) (-t) = expertLeEvent P X t := by
      ext w
      simp only [mem_expertGeEvent, mem_expertLeEvent, (hP w).map_neg]
      exact neg_le_neg_iff
    have ht' : π ((expertGeEvent P (-X) (-t)).indicator 1) ≠ 0 := by rwa [hEv]
    have hlt' : condPrevision π (expertGeEvent P (-X) (-t)) (-X) < -t := by
      rw [hEv]
      have hsm := condPrevision_smul hπ (expertLeEvent P X t) (-1) X
      have hneg : condPrevision π (expertLeEvent P X t) (-X) =
          -condPrevision π (expertLeEvent P X t) X := by simpa using hsm
      linarith
    obtain ⟨I_neg, hExt_neg, hI_neg, hstrict⟩ := hupper (-X) (-t) ht' hlt'
    refine ⟨reflectScore I_neg, reflectScore_isXExtensional hExt_neg,
      reflectScore_isLocallyStrictlyProper hI_neg, ?_⟩
    have hπ_neg : (fun Y : W → ℝ ↦ -π (-Y)) = π := by ext Y; simp [hπ.map_neg]
    have hP_neg : ∀ w, (fun Y : W → ℝ ↦ -(P w) (-Y)) = P w := fun w ↦ by
      ext Y; simp [(hP w).map_neg]
    simpa [reflectScore, hπ_neg, hP_neg] using hstrict

private noncomputable def repPrevision {W : Type*} [Fintype W] [Nonempty W]
    (X : W → ℝ) (y : ℝ) : Prevision W :=
  let m := Finset.univ.inf' Finset.univ_nonempty X
  let M := Finset.univ.sup' Finset.univ_nonempty X
  let w_min := Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty X)
  let w_max := Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty X)
  let α := if m = M then 0 else (y - m) / (M - m)
  fun Y ↦ (1 - α) * Y w_min + α * Y w_max

private theorem isCoherentPrevision_repPrevision {W : Type*} [Fintype W] [Nonempty W]
    (X : W → ℝ) {y : ℝ}
    (hym : Finset.univ.inf' Finset.univ_nonempty X ≤ y)
    (hyM : y ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    IsCoherentPrevision (repPrevision X y) := by
  dsimp [repPrevision]
  set m := Finset.univ.inf' Finset.univ_nonempty X
  set M := Finset.univ.sup' Finset.univ_nonempty X
  set w_min := Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty X)
  set w_max := Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty X)
  by_cases hmM : m = M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmM h]
    exact (isCoherentPrevision_eval w_min).convex_combo (isCoherentPrevision_eval w_max)
      le_rfl zero_le_one
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmM]
    have hpos : 0 < M - m := sub_pos.mpr (lt_of_le_of_ne (hym.trans hyM) hmM)
    exact (isCoherentPrevision_eval w_min).convex_combo (isCoherentPrevision_eval w_max)
      (div_nonneg (sub_nonneg.mpr hym) hpos.le)
      ((div_le_one hpos).mpr (sub_le_sub_right hyM m))

private theorem repPrevision_apply_self {W : Type*} [Fintype W] [Nonempty W]
    (X : W → ℝ) {y : ℝ}
    (hym : Finset.univ.inf' Finset.univ_nonempty X ≤ y)
    (hyM : y ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    repPrevision X y X = y := by
  dsimp [repPrevision]
  set m := Finset.univ.inf' Finset.univ_nonempty X
  set M := Finset.univ.sup' Finset.univ_nonempty X
  have hw_min : X (Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty X)) = m :=
    (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty X)).2.symm
  have hw_max : X (Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty X)) = M :=
    (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty X)).2.symm
  change (1 - if m = M then 0 else (y - m) / (M - m)) *
      X (Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty X)) +
    (if m = M then 0 else (y - m) / (M - m)) *
      X (Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty X)) = y
  rw [hw_min, hw_max]
  clear_value m M
  by_cases hmM : m = M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmM h]; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmM]
    have hne : M - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmM)
    field_simp [hne]; ring

private theorem exists_subgradient_slope {W : Type*} [Fintype W] [Nonempty W]
    (X Δ : W → ℝ) {y : ℝ}
    (hym : Finset.univ.inf' Finset.univ_nonempty X ≤ y)
    (hyM : y ≤ Finset.univ.sup' Finset.univ_nonempty X)
    (hΔ : ∀ p : Prevision W, IsCoherentPrevision p → p X = y → 0 ≤ p Δ) :
    ∃ b : ℝ, ∀ w : W, b * (X w - y) ≤ Δ w := by
  set m := Finset.univ.inf' Finset.univ_nonempty X
  set M := Finset.univ.sup' Finset.univ_nonempty X
  have hm_le : ∀ w : W, m ≤ X w := fun w ↦ Finset.inf'_le X (Finset.mem_univ w)
  have hle_M : ∀ w : W, X w ≤ M := fun w ↦ Finset.le_sup' X (Finset.mem_univ w)
  have heval_eq : ∀ w : W, X w = y → 0 ≤ Δ w := fun w hw ↦
    hΔ (fun Y ↦ Y w) (isCoherentPrevision_eval w) hw
  by_cases hym_eq : y = m
  · subst hym_eq
    let f : W → ℝ := fun w ↦ if X w = m then 0 else Δ w / (X w - m)
    refine ⟨min 0 (Finset.univ.inf' Finset.univ_nonempty f), fun w ↦ ?_⟩
    by_cases hw : X w = m
    · simp [hw, heval_eq w hw]
    · have hpos : 0 < X w - m := sub_pos.mpr (lt_of_le_of_ne (hm_le w) (Ne.symm hw))
      have hle := Finset.inf'_le f (Finset.mem_univ w)
      dsimp [f] at hle; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw] at hle
      exact (le_div_iff₀ hpos).mp ((min_le_right (0 : ℝ) _).trans hle)
  · by_cases hyM_eq : y = M
    · subst hyM_eq
      let f : W → ℝ := fun w ↦ if X w = M then 0 else Δ w / (X w - M)
      refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty f), fun w ↦ ?_⟩
      by_cases hw : X w = M
      · simp [hw, heval_eq w hw]
      · have hneg : X w - M < 0 := sub_neg.mpr (lt_of_le_of_ne (hle_M w) hw)
        have hle := Finset.le_sup' f (Finset.mem_univ w)
        dsimp [f] at hle; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw] at hle
        have hmul := mul_le_mul_of_nonpos_right (hle.trans (le_max_right (0 : ℝ) _)) hneg.le
        rwa [div_mul_cancel₀ _ hneg.ne] at hmul
    · have hm_lt : m < y := lt_of_le_of_ne hym (Ne.symm hym_eq)
      have hy_lt : y < M := lt_of_le_of_ne hyM hyM_eq
      let S_low : Finset W := Finset.univ.filter (fun w ↦ X w < y)
      let S_high : Finset W := Finset.univ.filter (fun w ↦ y < X w)
      have hS_low : S_low.Nonempty := by
        obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty X
        exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀ ▸ hm_lt⟩⟩
      have hS_high : S_high.Nonempty := by
        obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
        exact ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁ ▸ hy_lt⟩⟩
      have hpair : ∀ w₁ ∈ S_low, ∀ w₂ ∈ S_high,
          Δ w₁ / (X w₁ - y) ≤ Δ w₂ / (X w₂ - y) := by
        intro w₁ hw₁ w₂ hw₂
        have h1 : X w₁ < y := (Finset.mem_filter.mp hw₁).2
        have h2 : y < X w₂ := (Finset.mem_filter.mp hw₂).2
        have h12 : 0 < X w₂ - X w₁ := sub_pos.mpr (h1.trans h2)
        let α := (y - X w₁) / (X w₂ - X w₁)
        let p : Prevision W := fun Y ↦ (1 - α) * Y w₁ + α * Y w₂
        have hp_coh : IsCoherentPrevision p :=
          (isCoherentPrevision_eval w₁).convex_combo (isCoherentPrevision_eval w₂)
            (div_nonneg (sub_nonneg.mpr h1.le) h12.le)
            ((div_le_one h12).mpr (sub_le_sub_right h2.le _))
        have hpX : p X = y := by dsimp [p, α]; field_simp [h12.ne']; ring
        have hpΔ : 0 ≤ p Δ := hΔ p hp_coh hpX
        have hcomb : 0 ≤ (X w₂ - y) * Δ w₁ + (y - X w₁) * Δ w₂ := by
          have hmul := mul_nonneg h12.le hpΔ
          have heq : (X w₂ - X w₁) * p Δ = (X w₂ - y) * Δ w₁ + (y - X w₁) * Δ w₂ := by
            dsimp [p, α]; field_simp [h12.ne']; ring
          linarith
        have hpos1 : 0 < y - X w₁ := sub_pos.mpr h1
        have hpos2 : 0 < X w₂ - y := sub_pos.mpr h2
        have hdiv : Δ w₁ / (X w₁ - y) = -(Δ w₁ / (y - X w₁)) := by
          have heq : X w₁ - y = -(y - X w₁) := by ring
          rw [heq, div_neg]
        rw [hdiv, neg_le_iff_add_nonneg]
        have hsum_div : 0 ≤ (Δ w₂ * (y - X w₁) + Δ w₁ * (X w₂ - y)) / ((X w₂ - y) * (y - X w₁)) :=
          div_nonneg (by linarith) (mul_pos hpos2 hpos1).le
        have hrewrite :
            Δ w₂ / (X w₂ - y) + Δ w₁ / (y - X w₁) =
              (Δ w₂ * (y - X w₁) + Δ w₁ * (X w₂ - y)) / ((X w₂ - y) * (y - X w₁)) := by
          field_simp [hpos1.ne', hpos2.ne']
        linarith
      let L := S_low.sup' hS_low (fun w ↦ Δ w / (X w - y))
      refine ⟨L, fun w ↦ ?_⟩
      rcases lt_trichotomy (X w) y with hlt | heq | hgt
      · have hw_low : w ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩
        have hle : Δ w / (X w - y) ≤ L := Finset.le_sup' (fun w' ↦ Δ w' / (X w' - y)) hw_low
        have hneg : X w - y < 0 := sub_neg.mpr hlt
        have hmul := mul_le_mul_of_nonpos_right hle hneg.le
        rwa [div_mul_cancel₀ _ hneg.ne] at hmul
      · simp [heq, heval_eq w heq]
      · have hw_high : w ∈ S_high := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgt⟩
        have hle : L ≤ Δ w / (X w - y) :=
          Finset.sup'_le hS_low _ fun w₁ hw₁ ↦ hpair w₁ hw₁ w hw_high
        exact (le_div_iff₀ (sub_pos.mpr hgt)).mp hle

private theorem exists_proper_step_slope {W : Type*} [Fintype W] [Nonempty W]
    {X : W → ℝ} {I_X : Prevision W → W → ℝ} (hI : IsLocallyStrictlyProper X I_X)
    {y z : ℝ}
    (hym : Finset.univ.inf' Finset.univ_nonempty X ≤ y)
    (hyM : y ≤ Finset.univ.sup' Finset.univ_nonempty X)
    (hzm : Finset.univ.inf' Finset.univ_nonempty X ≤ z)
    (hzM : z ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    ∃ b : ℝ, b * (z - y) ≤ 0 ∧
      ∀ w : W, b * (X w - y) ≤ I_X (repPrevision X z) w - I_X (repPrevision X y) w := by
  let py := repPrevision X y
  let pz := repPrevision X z
  have hpy_coh : IsCoherentPrevision py := isCoherentPrevision_repPrevision X hym hyM
  have hpz_coh : IsCoherentPrevision pz := isCoherentPrevision_repPrevision X hzm hzM
  have hpy_X : py X = y := repPrevision_apply_self X hym hyM
  have hpz_X : pz X = z := repPrevision_apply_self X hzm hzM
  let Δ : W → ℝ := fun w ↦ I_X pz w - I_X py w
  have hΔ : ∀ p : Prevision W, IsCoherentPrevision p → p X = y → 0 ≤ p Δ := by
    intro p hp hpX
    have heq : p (fun w ↦ I_X p w) = p (fun w ↦ I_X py w) :=
      (hI p py hp).2.mpr (hpX.trans hpy_X.symm)
    have hsub : p Δ = p (fun w ↦ I_X pz w) - p (fun w ↦ I_X py w) := hp.map_sub _ _
    linarith [(hI p pz hp).1]
  obtain ⟨b, hb⟩ := exists_subgradient_slope X Δ hym hyM hΔ
  refine ⟨b, ?_, hb⟩
  have hmono : pz (fun w ↦ b * (X w - y)) ≤ pz Δ := hpz_coh.monotone hb
  have hlhs : pz (fun w ↦ b * (X w - y)) = b * (z - y) := by
    have hpt : (fun w ↦ b * (X w - y)) = b • (X - fun _ ↦ y) := by ext w; simp
    rw [hpt, hpz_coh.map_smul, hpz_coh.map_sub, hpz_coh.apply_const, hpz_X]
  have hrhs : pz Δ ≤ 0 := by
    have hsub : pz Δ = pz (fun w ↦ I_X pz w) - pz (fun w ↦ I_X py w) := hpz_coh.map_sub _ _
    linarith [(hI pz py hpz_coh).1]
  linarith

private theorem sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih => rw [Finset.sum_Ico_succ_top ham, ih]; ring

private theorem sum_Ico_sub_rev_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih => rw [Finset.sum_Ico_succ_top ham, ih]; ring

private theorem totallyTrustsWRT_implies_le {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) (X : W → ℝ)
    (hTT : TotallyTrustsWRT π P X)
    {I_X : Prevision W → W → ℝ}
    (hExt : IsXExtensional X I_X) (hI : IsLocallyStrictlyProper X I_X) :
    π (fun w ↦ I_X (P w) w) ≤ π (fun w ↦ I_X π w) := by
  classical
  have : Nonempty W := hπ.nonempty
  set m := Finset.univ.inf' Finset.univ_nonempty X
  set M := Finset.univ.sup' Finset.univ_nonempty X
  have hm_le : ∀ w : W, m ≤ X w := fun w ↦ Finset.inf'_le X (Finset.mem_univ w)
  have hle_M : ∀ w : W, X w ≤ M := fun w ↦ Finset.le_sup' X (Finset.mem_univ w)
  let V : Finset ℝ := insert (π X) (Finset.univ.image (fun w ↦ P w X))
  let k := V.card
  let v : Fin k → ℝ := V.orderEmbOfFin rfl
  have hv_strict : StrictMono v := (V.orderEmbOfFin rfl).strictMono
  have hv_range : Set.range v = (V : Set ℝ) := Finset.range_orderEmbOfFin V rfl
  have hv_bounds : ∀ r : Fin k, m ≤ v r ∧ v r ≤ M := by
    intro r
    have hrV : v r ∈ V := by rw [← Finset.mem_coe, ← hv_range]; exact Set.mem_range_self r
    simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hrV
    rcases hrV with hπ_eq | ⟨w, hw_eq⟩
    · rw [hπ_eq]; exact ⟨hπ.le_of_forall_le hm_le, hπ.of_forall_le hle_M⟩
    · rw [← hw_eq]; exact ⟨(hP w).le_of_forall_le hm_le, (hP w).of_forall_le hle_M⟩
  have hex_j₀ : ∃ j₀ : Fin k, v j₀ = π X := by
    have hmem : π X ∈ (V : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    rwa [← hv_range, Set.mem_range] at hmem
  rcases hex_j₀ with ⟨j₀, hj₀⟩
  have hex_j : ∀ w : W, ∃ j : Fin k, v j = P w X := fun w ↦ by
    have hmem : P w X ∈ (V : Set ℝ) := by
      rw [Finset.mem_coe]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    rwa [← hv_range, Set.mem_range] at hmem
  let j : W → Fin k := fun w ↦ Classical.choose (hex_j w)
  have hj : ∀ w : W, v (j w) = P w X := fun w ↦ Classical.choose_spec (hex_j w)
  let pGrid : Fin k → Prevision W := fun r ↦ repPrevision X (v r)
  have hpGrid_X : ∀ r : Fin k, pGrid r X = v r := fun r ↦
    repPrevision_apply_self X (hv_bounds r).1 (hv_bounds r).2
  have hup_step : ∀ (i : ℕ) (hi : i + 1 < k),
      ∃ b : ℝ, 0 ≤ b ∧
        ∀ w : W, b * (X w - v ⟨i + 1, hi⟩) ≤
          I_X (pGrid ⟨i, Nat.lt_of_succ_lt hi⟩) w - I_X (pGrid ⟨i + 1, hi⟩) w := by
    intro i hi
    obtain ⟨b, hb_neg, hb⟩ := exists_proper_step_slope hI
      (hv_bounds ⟨i + 1, hi⟩).1 (hv_bounds ⟨i + 1, hi⟩).2
      (hv_bounds ⟨i, Nat.lt_of_succ_lt hi⟩).1 (hv_bounds ⟨i, Nat.lt_of_succ_lt hi⟩).2
    have hlt : v ⟨i, Nat.lt_of_succ_lt hi⟩ < v ⟨i + 1, hi⟩ :=
      hv_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    exact ⟨b, nonneg_of_mul_nonpos_left hb_neg (sub_neg.mpr hlt), hb⟩
  have hdn_step : ∀ (i : ℕ) (hi : i + 1 < k),
      ∃ b : ℝ, b ≤ 0 ∧
        ∀ w : W, b * (X w - v ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
          I_X (pGrid ⟨i + 1, hi⟩) w - I_X (pGrid ⟨i, Nat.lt_of_succ_lt hi⟩) w := by
    intro i hi
    obtain ⟨b, hb_neg, hb⟩ := exists_proper_step_slope hI
      (hv_bounds ⟨i, Nat.lt_of_succ_lt hi⟩).1 (hv_bounds ⟨i, Nat.lt_of_succ_lt hi⟩).2
      (hv_bounds ⟨i + 1, hi⟩).1 (hv_bounds ⟨i + 1, hi⟩).2
    have hlt : v ⟨i, Nat.lt_of_succ_lt hi⟩ < v ⟨i + 1, hi⟩ :=
      hv_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    exact ⟨b, nonpos_of_mul_nonpos_left hb_neg (sub_pos.mpr hlt), hb⟩
  let bUp : ℕ → ℝ := fun i ↦ if hi : i + 1 < k then Classical.choose (hup_step i hi) else 0
  let bDn : ℕ → ℝ := fun i ↦ if hi : i + 1 < k then Classical.choose (hdn_step i hi) else 0
  have hbUp_spec : ∀ (i : ℕ) (hi : i + 1 < k),
      0 ≤ bUp i ∧
        ∀ w : W, bUp i * (X w - v ⟨i + 1, hi⟩) ≤
          I_X (pGrid ⟨i, Nat.lt_of_succ_lt hi⟩) w - I_X (pGrid ⟨i + 1, hi⟩) w := fun i hi ↦ by
    simpa [bUp, hi] using Classical.choose_spec (hup_step i hi)
  have hbDn_spec : ∀ (i : ℕ) (hi : i + 1 < k),
      bDn i ≤ 0 ∧
        ∀ w : W, bDn i * (X w - v ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
          I_X (pGrid ⟨i + 1, hi⟩) w - I_X (pGrid ⟨i, Nat.lt_of_succ_lt hi⟩) w := fun i hi ↦ by
    simpa [bDn, hi] using Classical.choose_spec (hdn_step i hi)
  let upTerm : ℕ → W → ℝ := fun i w ↦
    if hi : i + 1 < k then
      (expertGeEvent P X (v ⟨i + 1, hi⟩)).indicator
        (fun w' ↦ bUp i * (X w' - v ⟨i + 1, hi⟩)) w
    else 0
  let dnTerm : ℕ → W → ℝ := fun i w ↦
    if hi : i + 1 < k then
      (expertLeEvent P X (v ⟨i, Nat.lt_of_succ_lt hi⟩)).indicator
        (fun w' ↦ bDn i * (X w' - v ⟨i, Nat.lt_of_succ_lt hi⟩)) w
    else 0
  let gridVal : W → ℕ → ℝ := fun w i ↦
    if hi : i < k then I_X (pGrid ⟨i, hi⟩) w else 0
  have hpt_bound : ∀ w : W,
      (∑ i ∈ Finset.Ico j₀.1 (k - 1), upTerm i w) +
        (∑ i ∈ Finset.Ico 0 j₀.1, dnTerm i w) ≤
          I_X π w - I_X (P w) w := by
    intro w
    set jw := (j w).1
    have hjw_lt : jw < k := (j w).2
    have hI_eq : I_X π w - I_X (P w) w = gridVal w j₀.1 - gridVal w jw := by
      rw [hExt π (pGrid j₀) w ((hpGrid_X j₀).trans hj₀).symm,
        hExt (P w) (pGrid (j w)) w ((hpGrid_X (j w)).trans (hj w)).symm]
      simp [gridVal, j₀.2, jw, hjw_lt]
    rw [hI_eq]
    rcases le_or_gt j₀.1 jw with hle | hgt
    · have hdn_zero : ∑ i ∈ Finset.Ico 0 j₀.1, dnTerm i w = 0 := by
        refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
        have hi_lt : i < j₀.1 := (Finset.mem_Ico.mp hi_mem).2
        have hi_k : i + 1 < k := Nat.lt_of_le_of_lt hi_lt j₀.2
        have hv_lt : v ⟨i, Nat.lt_of_succ_lt hi_k⟩ < P w X := by
          rw [← hj w]; exact hv_strict (Fin.mk_lt_mk.mpr (hi_lt.trans_le hle))
        have hnot_mem : w ∉ expertLeEvent P X (v ⟨i, Nat.lt_of_succ_lt hi_k⟩) :=
          not_le.mpr hv_lt
        simp [dnTerm, hi_k, Set.indicator_of_notMem hnot_mem]
      have hsub : Finset.Ico j₀.1 jw ⊆ Finset.Ico j₀.1 (k - 1) :=
        Finset.Ico_subset_Ico_right (Nat.le_sub_one_of_lt hjw_lt)
      have hup_eq : ∑ i ∈ Finset.Ico j₀.1 (k - 1), upTerm i w =
          ∑ i ∈ Finset.Ico j₀.1 jw, upTerm i w := by
        refine (Finset.sum_subset hsub fun i hi_mem hi_not ↦ ?_).symm
        have hi_k : i + 1 < k := by have hi_lt := (Finset.mem_Ico.mp hi_mem).2; omega
        have hi_ge : jw ≤ i := by
          have h1 := (Finset.mem_Ico.mp hi_mem).1; rw [Finset.mem_Ico] at hi_not; omega
        have hv_lt : P w X < v ⟨i + 1, hi_k⟩ := by
          rw [← hj w]; exact hv_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hi_ge))
        have hnot_mem : w ∉ expertGeEvent P X (v ⟨i + 1, hi_k⟩) := not_le.mpr hv_lt
        simp [upTerm, hi_k, Set.indicator_of_notMem hnot_mem]
      have hup_le : ∑ i ∈ Finset.Ico j₀.1 jw, upTerm i w ≤
          ∑ i ∈ Finset.Ico j₀.1 jw, (gridVal w i - gridVal w (i + 1)) := by
        refine Finset.sum_le_sum fun i hi_mem ↦ ?_
        have hi_lt : i < jw := (Finset.mem_Ico.mp hi_mem).2
        have hi_k : i + 1 < k := Nat.lt_of_le_of_lt hi_lt hjw_lt
        have hmem : w ∈ expertGeEvent P X (v ⟨i + 1, hi_k⟩) := by
          change v ⟨i + 1, hi_k⟩ ≤ P w X
          rw [← hj w]; exact hv_strict.monotone (Fin.mk_le_mk.mpr hi_lt)
        simp only [upTerm, hi_k, ↓reduceDIte, Set.indicator_of_mem hmem, gridVal,
          Nat.lt_of_succ_lt hi_k]
        exact (hbUp_spec i hi_k).2 w
      rw [hdn_zero, add_zero, hup_eq, ← sum_Ico_sub_rev_eq (gridVal w) hle]
      exact hup_le
    · have hup_zero : ∑ i ∈ Finset.Ico j₀.1 (k - 1), upTerm i w = 0 := by
        refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
        have hi_ge := (Finset.mem_Ico.mp hi_mem).1
        have hi_k : i + 1 < k := by have hi_lt := (Finset.mem_Ico.mp hi_mem).2; omega
        have hi_lt_succ : jw < i + 1 := Nat.lt_succ_of_lt (hgt.trans_le hi_ge)
        have hv_lt : P w X < v ⟨i + 1, hi_k⟩ := by
          rw [← hj w]; exact hv_strict (Fin.mk_lt_mk.mpr hi_lt_succ)
        have hnot_mem : w ∉ expertGeEvent P X (v ⟨i + 1, hi_k⟩) := not_le.mpr hv_lt
        simp [upTerm, hi_k, Set.indicator_of_notMem hnot_mem]
      have hsub : Finset.Ico jw j₀.1 ⊆ Finset.Ico 0 j₀.1 :=
        Finset.Ico_subset_Ico_left (Nat.zero_le _)
      have hdn_eq : ∑ i ∈ Finset.Ico 0 j₀.1, dnTerm i w =
          ∑ i ∈ Finset.Ico jw j₀.1, dnTerm i w := by
        refine (Finset.sum_subset hsub fun i hi_mem hi_not ↦ ?_).symm
        have hi_lt := (Finset.mem_Ico.mp hi_mem).2
        have hi_k : i + 1 < k := Nat.lt_of_le_of_lt hi_lt j₀.2
        have hi_lt_j : i < jw := by rw [Finset.mem_Ico] at hi_not; omega
        have hv_lt : v ⟨i, Nat.lt_of_succ_lt hi_k⟩ < P w X := by
          rw [← hj w]; exact hv_strict (Fin.mk_lt_mk.mpr hi_lt_j)
        have hnot_mem : w ∉ expertLeEvent P X (v ⟨i, Nat.lt_of_succ_lt hi_k⟩) :=
          not_le.mpr hv_lt
        simp [dnTerm, hi_k, Set.indicator_of_notMem hnot_mem]
      have hdn_le : ∑ i ∈ Finset.Ico jw j₀.1, dnTerm i w ≤
          ∑ i ∈ Finset.Ico jw j₀.1, (gridVal w (i + 1) - gridVal w i) := by
        refine Finset.sum_le_sum fun i hi_mem ↦ ?_
        have hi_ge := (Finset.mem_Ico.mp hi_mem).1
        have hi_lt := (Finset.mem_Ico.mp hi_mem).2
        have hi_k : i + 1 < k := Nat.lt_of_le_of_lt hi_lt j₀.2
        have hmem : w ∈ expertLeEvent P X (v ⟨i, Nat.lt_of_succ_lt hi_k⟩) := by
          change P w X ≤ v ⟨i, Nat.lt_of_succ_lt hi_k⟩
          rw [← hj w]; exact hv_strict.monotone (Fin.mk_le_mk.mpr hi_ge)
        simp only [dnTerm, hi_k, ↓reduceDIte, Set.indicator_of_mem hmem, gridVal,
          Nat.lt_of_succ_lt hi_k]
        exact (hbDn_spec i hi_k).2 w
      rw [hup_zero, zero_add, hdn_eq, ← sum_Ico_sub_eq (gridVal w) hgt.le]
      exact hdn_le
  have hup_exp_nonneg : ∀ i ∈ Finset.Ico j₀.1 (k - 1), 0 ≤ π (upTerm i) := by
    intro i hi_mem
    have hi_k : i + 1 < k := by have hi_lt := (Finset.mem_Ico.mp hi_mem).2; omega
    let t₁ := v ⟨i + 1, hi_k⟩
    let A := expertGeEvent P X t₁
    have hup_fn : upTerm i = A.indicator (fun w ↦ bUp i * (X w - t₁)) := by
      ext w; simp [upTerm, hi_k, A, t₁]
    rw [hup_fn]
    by_cases hA0 : π (A.indicator 1) = 0
    · exact (apply_indicator_eq_zero hπ hA0 _).ge
    · have hpos : 0 < π (A.indicator 1) :=
        lt_of_le_of_ne
          (hπ.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) (Ne.symm hA0)
      have hnum : t₁ * π (A.indicator 1) ≤ π (A.indicator X) :=
        (le_div_iff₀ hpos).mp (hTT.1 t₁ hA0)
      have hind : A.indicator (fun w ↦ bUp i * (X w - t₁)) =
          bUp i • (A.indicator X - t₁ • A.indicator 1) := by
        ext w; by_cases hw : w ∈ A <;> simp [hw]
      rw [hind, hπ.map_smul, hπ.map_sub, hπ.map_smul]
      exact mul_nonneg (hbUp_spec i hi_k).1 (by linarith)
  have hdn_exp_nonneg : ∀ i ∈ Finset.Ico 0 j₀.1, 0 ≤ π (dnTerm i) := by
    intro i hi_mem
    have hi_lt := (Finset.mem_Ico.mp hi_mem).2
    have hi_k : i + 1 < k := Nat.lt_of_le_of_lt hi_lt j₀.2
    let t₀ := v ⟨i, Nat.lt_of_succ_lt hi_k⟩
    let B := expertLeEvent P X t₀
    have hdn_fn : dnTerm i = B.indicator (fun w ↦ bDn i * (X w - t₀)) := by
      ext w; simp [dnTerm, hi_k, B, t₀]
    rw [hdn_fn]
    by_cases hB0 : π (B.indicator 1) = 0
    · exact (apply_indicator_eq_zero hπ hB0 _).ge
    · have hpos : 0 < π (B.indicator 1) :=
        lt_of_le_of_ne
          (hπ.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) (Ne.symm hB0)
      have hnum : π (B.indicator X) ≤ t₀ * π (B.indicator 1) :=
        (div_le_iff₀ hpos).mp (hTT.2 t₀ hB0)
      have hind : B.indicator (fun w ↦ bDn i * (X w - t₀)) =
          bDn i • (B.indicator X - t₀ • B.indicator 1) := by
        ext w; by_cases hw : w ∈ B <;> simp [hw]
      rw [hind, hπ.map_smul, hπ.map_sub, hπ.map_smul]
      exact mul_nonneg_of_nonpos_of_nonpos (hbDn_spec i hi_k).1 (by linarith)
  have hmono := hπ.monotone hpt_bound
  have hlhs_eq :
      π (fun w ↦ (∑ i ∈ Finset.Ico j₀.1 (k - 1), upTerm i w) +
        (∑ i ∈ Finset.Ico 0 j₀.1, dnTerm i w)) =
      (∑ i ∈ Finset.Ico j₀.1 (k - 1), π (upTerm i)) +
        (∑ i ∈ Finset.Ico 0 j₀.1, π (dnTerm i)) := by
    have hadd_fn :
        (fun w ↦ (∑ i ∈ Finset.Ico j₀.1 (k - 1), upTerm i w) +
          (∑ i ∈ Finset.Ico 0 j₀.1, dnTerm i w)) =
        (fun w ↦ ∑ i ∈ Finset.Ico j₀.1 (k - 1), upTerm i w) +
          (fun w ↦ ∑ i ∈ Finset.Ico 0 j₀.1, dnTerm i w) := rfl
    rw [hadd_fn, hπ.map_add, hπ.map_sum, hπ.map_sum]
  have hrhs_eq :
      π (fun w ↦ I_X π w - I_X (P w) w) =
        π (fun w ↦ I_X π w) - π (fun w ↦ I_X (P w) w) := hπ.map_sub _ _
  have hsum_nonneg :
      0 ≤ (∑ i ∈ Finset.Ico j₀.1 (k - 1), π (upTerm i)) +
        (∑ i ∈ Finset.Ico 0 j₀.1, π (dnTerm i)) :=
    add_nonneg (Finset.sum_nonneg hup_exp_nonneg) (Finset.sum_nonneg hdn_exp_nonneg)
  linarith

/-- **Theorem 1 (`local_accuracy_characterisation`)**: For any gamble `X : W → ℝ`, agent `π`
totally trusts expert `P` with respect to `X` if and only if `π` expects `P` to have no greater
inaccuracy than `π` under every `X`-extensional locally strictly proper inaccuracy score `I_X`. -/
theorem local_accuracy_characterisation {W : Type*} [Fintype W]
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) (X : W → ℝ) :
    TotallyTrustsWRT π P X ↔
      ∀ I_X : Prevision W → W → ℝ,
        IsXExtensional X I_X → IsLocallyStrictlyProper X I_X →
          π (fun w ↦ I_X (P w) w) ≤ π (fun w ↦ I_X π w) := by
  refine ⟨fun hTT I_X hExt hI ↦ totallyTrustsWRT_implies_le hπ hP X hTT hExt hI, fun hle ↦ ?_⟩
  by_contra hnot
  obtain ⟨I_X, hExt, hI, hstrict⟩ := not_totallyTrustsWRT_implies_exists_violation hπ hP X hnot
  linarith [hle I_X hExt hI]

end Theorem1

end Papers.arxiv_2304_11166
