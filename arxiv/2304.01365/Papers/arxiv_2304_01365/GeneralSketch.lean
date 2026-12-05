module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2304_01365.RecursiveSketch
import Mathlib.Tactic

/-!
# General Sketch Scheme for Fixed-Length Bursts (Theorem 2)

This module formalizes the window-dot distinguishability proof of Section IV-A1 and Theorem 2 of
Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan Shomorony, and Olgica
Milenkovic, *"Finding a Burst of Positives via Nonadaptive Semiquantitative Group Testing"*
(`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* `distinguishesBurstsGt_generalSketchMatrix_of_le_pow`: for any height $h$ with
  $n - \ell \le (s + 1)^h \ell$, `generalSketchMatrix n ℓ T h` distinguishes all fixed-length
  bursts of length $\ell$ at head distance strictly greater than $\ell + 1$.
* `theorem_General_Sketch`: Theorem 2 establishing `DistinguishesBurstsGt (ℓ + 1) n ℓ T` for
  `generalSketchMatrix n ℓ T (Nat.clog (s + 1) ((n - 1) / ℓ))`.
* `theorem_General_Sketch_ceil`: Theorem 2 with the explicit ceiling height
  $\lceil \log_{s + 1} \lceil \frac{n - \ell + 1}{\ell} \rceil \rceil$
  (`Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01365

/-! ### Window-Dot Distinguishability for $\mathbf{M}'[i]$ and Theorem 2 -/

private def sketchWindowDot (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i b : ℕ)
    (Z : Fin i → ℕ → ℕ) (r : Fin i) (j : ℕ) : ℕ :=
  ∑ k : Fin ℓ,
    if h : j + k.1 < 2 * sketchHalfWidth s ℓ i - b then
      recSketchMod s ℓ T i r ⟨j + k.1, by omega⟩
    else Z r (j + k.1 - (2 * sketchHalfWidth s ℓ i - b))

private def ValidRightPad (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (i b : ℕ) (Z : Fin i → ℕ → ℕ) : Prop :=
  (∀ r u, u < ℓ → Z r u ≤ 1) ∧
  (∀ r : Fin i, r.1 + 1 < i → ∀ u < ℓ, Z r u = 0) ∧
  (∀ (hi : 0 < i) (u : ℕ), u < ℓ →
    u < 2 * ℓ + 1 - T.η ⟨0, hs⟩ - b → Z ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ u = 0)

private def nextRightPad (s ℓ : ℕ) {n : ℕ} (T : Thresholds s n) (i : ℕ)
    (Z : Fin (i + 1) → ℕ → ℕ) (m : ℕ) (r : Fin i) (u : ℕ) : ℕ :=
  if m < s then
    let r_rem := (sketchHalfWidth s ℓ i - 1) % ℓ
    if h : r_rem + u < 2 * sketchHalfWidth s ℓ i then
      recSketchMod s ℓ T i r ⟨r_rem + u, h⟩
    else 0
  else Z ⟨r.1 + 1, by omega⟩ u

private theorem validRightPad_nextRightPad {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {i b m : ℕ} (hi : 1 ≤ i) {Z : Fin (i + 1) → ℕ → ℕ}
    (hZ : ValidRightPad s ℓ T hs (i + 1) b Z) :
    ValidRightPad s ℓ T hs i (if m < s then (sketchHalfWidth s ℓ i - 1) % ℓ else b)
      (nextRightPad s ℓ T i Z m) := by
  have hH_ge := sketchHalfWidth_ge_one hs hℓ hi
  have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
  have hr_lt : (sketchHalfWidth s ℓ i - 1) % ℓ < ℓ := Nat.mod_lt _ hℓ
  refine ⟨fun r u hu ↦ ?_, fun r hr u hu ↦ ?_, fun hi0 u hu hlt ↦ ?_⟩
  · unfold nextRightPad; dsimp
    split_ifs with hms hlt
    · rcases isBinaryMatrix_recSketchMod s ℓ T i r ⟨_, hlt⟩ with h0 | h1 <;> omega
    · omega
    · exact hZ.1 ⟨r.1 + 1, by omega⟩ u hu
  · unfold nextRightPad; dsimp
    split_ifs with hms hlt
    · exact recSketchMod_top_left_zero T hs hℓ i r hr _ hlt (by omega)
    · rfl
    · exact hZ.2.1 ⟨r.1 + 1, by omega⟩ (by dsimp; omega) u hu
  · unfold nextRightPad; dsimp
    split_ifs with hms hlt2
    · simp only [hms, ↓reduceIte] at hlt
      exact recSketchMod_bot_left_zero T hs hℓ hη i hi0 _ hlt2 (by omega)
    · rfl
    · simp only [hms, ↓reduceIte] at hlt
      rw [show (⟨i - 1 + 1, by omega⟩ : Fin (i + 1)) = ⟨i, Nat.lt_succ_self i⟩ by
        ext; dsimp; omega]
      exact hZ.2.2 (Nat.succ_pos i) u hu hlt

private theorem sketchWindowDot_succ_copy {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) {i b m j' : ℕ} (hi : 1 ≤ i) (hb : b < ℓ) (hm : m ≤ s)
    (Z : Fin (i + 1) → ℕ → ℕ) (r : Fin i)
    (hleft : m = 0 ∨ (sketchHalfWidth s ℓ i - 1) % ℓ ≤ j')
    (hj' : j' < 2 * sketchHalfWidth s ℓ i -
      (if m < s then (sketchHalfWidth s ℓ i - 1) % ℓ else b)) :
    sketchWindowDot s ℓ T (i + 1) b Z ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
      (2 * m * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) + j') =
    sketchWindowDot s ℓ T i (if m < s then (sketchHalfWidth s ℓ i - 1) % ℓ else b)
      (nextRightPad s ℓ T i Z m) r j' := by
  unfold sketchWindowDot; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hH_ge := sketchHalfWidth_ge_one hs hℓ hi
  have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
  have hr_lt : (sketchHalfWidth s ℓ i - 1) % ℓ < ℓ := Nat.mod_lt _ hℓ
  have hEq := sketchHalfWidth_succ_eq s ℓ i; have hk := k.2
  have hleft' : m = 0 ∨ (sketchHalfWidth s ℓ i - 1) % ℓ ≤ j' + k.1 :=
    hleft.imp id fun h ↦ by omega
  have hmul_lt : m < s →
      2 * (m + 1) * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) ≤
        2 * s * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) :=
    fun _ ↦ Nat.mul_le_mul_right _ (by omega)
  have h2m1 :
      2 * (m + 1) * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) =
        2 * m * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) +
          2 * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) := by ring
  have h2s :
      2 * s * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) =
        2 * (s * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ)) := by ring
  unfold nextRightPad; dsimp
  by_cases hms : m < s
  · simp only [hms, ↓reduceIte] at hj' ⊢
    have := hmul_lt hms
    split_ifs with h1 h2 h3
    · have hval := stepBottomIdxVal_copy hm (by omega) hleft' (Or.inr h2)
      congr 1; apply Fin.ext; dsimp; rw [Nat.add_assoc]; exact hval
    · set u := j' + k.1 - (2 * sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ)
      have hval := stepBottomIdxVal_copy (s := s) (ℓ := ℓ) (i := i) (m := m + 1)
        (w := (sketchHalfWidth s ℓ i - 1) % ℓ + u) (by omega) h3 (Or.inr (by omega))
        (Or.inr (by dsimp [u]; omega))
      congr 1; apply Fin.ext; dsimp
      rw [show 2 * m * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) + j' + k.1 =
        2 * (m + 1) * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) +
          ((sketchHalfWidth s ℓ i - 1) % ℓ + u) by dsimp [u]; omega]
      exact hval
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have hm_eq : m = s := by omega
    simp only [hms, ↓reduceIte] at hj' ⊢
    have h2m_eq :
        2 * m * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ) =
          2 * (s * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ)) := by
      rw [hm_eq, h2s]
    split_ifs with h1 h2
    · have hval := stepBottomIdxVal_copy hm (by omega) hleft' (Or.inl hm_eq)
      congr 1; apply Fin.ext; dsimp; rw [Nat.add_assoc]; exact hval
    · exfalso; omega
    · exfalso; omega
    · congr 1; omega

private theorem quantize_sketchWindowDot_top_mid {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {i b j : ℕ} (Z : Fin (i + 1) → ℕ → ℕ)
    (hj1 : (sketchHalfWidth s ℓ i - 1) % ℓ ≤ j)
    (hj2 : j + ℓ ≤ (sketchHalfWidth s ℓ i - 1) % ℓ +
      2 * (s + 1) * (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ))
    (hj_win : j + ℓ ≤ 2 * sketchHalfWidth s ℓ (i + 1) - b) :
    T.quantize (sketchWindowDot s ℓ T (i + 1) b Z ⟨0, Nat.succ_pos i⟩ j) =
      pairedGrayDigit (s + 1)
        ((j - (sketchHalfWidth s ℓ i - 1) % ℓ) /
          (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ)) := by
  set H := sketchHalfWidth s ℓ i; set r_rem := (H - 1) % ℓ
  set q_i := (H - 1) / ℓ; set L := H - r_rem
  have hq_pos : 0 < q_i := sketchQuot_pos hs hℓ i
  have hqL : q_i * ℓ + 1 = L := sketchQuot_mul_add_one hs hℓ i
  have hL_pos : 0 < L := by omega
  set u := j - r_rem; set q := u / L; set t := u % L
  have hu_lt : u < 2 * (s + 1) * L := by omega
  have hq_lt2 : q < 2 * (s + 1) := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu_lt)
  have ht_lt : t < q_i * ℓ + 1 := by rw [hqL]; exact Nat.mod_lt u hL_pos
  have hu_eq : q * (q_i * ℓ + 1) + t = u := by rw [hqL, Nat.mul_comm, Nat.div_add_mod]
  have hsum_eq :
      sketchWindowDot s ℓ T (i + 1) b Z ⟨0, Nat.succ_pos i⟩ j =
        ∑ k : Fin ℓ,
          repeatMeasPeriod q_i ℓ T 0
            ⟨(q * (q_i * ℓ + 1) + t + k.1) % (2 * (s + 1) * (q_i * ℓ + 1)),
              Nat.mod_lt _ (by positivity)⟩ := by
    unfold sketchWindowDot; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.2
    have h1 : j + k.1 < 2 * sketchHalfWidth s ℓ (i + 1) - b := by omega
    have h2 : ¬ (j + k.1 < r_rem) := by omega
    have h3 : j + k.1 - r_rem < 2 * (s + 1) * (q_i * ℓ + 1) := by rw [hqL]; omega
    simp only [h1, ↓reduceDIte, Fin.zero_eta, recSketchMod_succ_zero, sketchTopRow_apply]
    change (if j + k.1 < r_rem then 0 else if hlt : j + k.1 - r_rem < 2 * (s + 1) * (q_i * ℓ + 1)
      then repeatMeasPeriod q_i ℓ T 0 ⟨j + k.1 - r_rem, hlt⟩ else 0) = _
    simp only [h2, h3, ↓reduceIte, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_eq_of_lt (by rw [hu_eq]; omega), hu_eq]; omega
  rw [hsum_eq, quantize_sum_repeatMeasPeriod T hq_pos hs hℓ hη hq_lt2 ht_lt]

private theorem quantize_sketchWindowDot_top {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {i b j : ℕ} (hi : 1 ≤ i) (hb : b < ℓ) {Z : Fin (i + 1) → ℕ → ℕ}
    (hZ : ValidRightPad s ℓ T hs (i + 1) b Z)
    (hj : j < 2 * sketchHalfWidth s ℓ (i + 1) - b) :
    T.quantize (sketchWindowDot s ℓ T (i + 1) b Z ⟨0, Nat.succ_pos i⟩ j) =
      pairedGrayDigit (s + 1)
        (min ((j - (sketchHalfWidth s ℓ i - 1) % ℓ) /
          (sketchHalfWidth s ℓ i - (sketchHalfWidth s ℓ i - 1) % ℓ)) (2 * s + 1)) := by
  have hmid := quantize_sketchWindowDot_top_mid T hs hℓ hη (i := i) (b := b) (j := j) Z
  set H := sketchHalfWidth s ℓ i; set r_rem := (H - 1) % ℓ
  set q_i := (H - 1) / ℓ; set L := H - r_rem
  have hH_ge : (s + 1) * (ℓ + 1) ≤ H := sketchHalfWidth_ge_one hs hℓ hi
  have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
  have hr_lt : r_rem < ℓ := Nat.mod_lt _ hℓ
  have hqL : q_i * ℓ + 1 = L := sketchQuot_mul_add_one hs hℓ i
  have hL_pos : 0 < L := by omega
  have hEq : sketchHalfWidth s ℓ (i + 1) = H + s * L := sketchHalfWidth_succ_eq s ℓ i
  have h2H1 : 2 * sketchHalfWidth s ℓ (i + 1) = 2 * r_rem + 2 * (s + 1) * L := by
    have : 2 * (s + 1) * L = 2 * L + 2 * (s * L) := by ring
    dsimp [L] at *; omega
  have hη0_le : T.η ⟨0, hs⟩ ≤ ℓ := (T.monotone (by change (0 : ℕ) ≤ s - 1; omega)).trans hη
  have hη0_pos : 0 < T.η ⟨0, hs⟩ := T.pos ⟨0, hs⟩
  by_cases hj1 : j < r_rem
  · rw [show j - r_rem = 0 by omega, Nat.zero_div, Nat.zero_min, pairedGrayDigit_zero,
      T.quantize_eq_zero_iff hs]
    have hsum0 : sketchWindowDot s ℓ T (i + 1) b Z ⟨0, Nat.succ_pos i⟩ j = 0 := by
      unfold sketchWindowDot; refine Finset.sum_eq_zero fun k _ ↦ ?_; have hk := k.2
      split_ifs with hlt
      · exact recSketchMod_top_left_zero T hs hℓ (i + 1) ⟨0, Nat.succ_pos i⟩
          (by dsimp; omega) (j + k.1) (by omega) (by omega)
      · omega
    rw [hsum0]; exact hη0_pos
  · by_cases hj2 : j < r_rem + (2 * s + 1) * L
    · have hq_lt : (j - r_rem) / L < 2 * s + 1 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have h2s1 : (2 * s + 1) * L + L = 2 * (s + 1) * L := by ring
      rw [Nat.min_eq_left (by omega)]
      exact hmid (by omega) (by dsimp [L] at *; omega) (by dsimp [L] at *; omega)
    · rw [Nat.min_eq_right ((Nat.le_div_iff_mul_le hL_pos).mpr (by omega))]
      have hpg0 : pairedGrayDigit (s + 1) (2 * s + 1) = 0 := by
        rw [pairedGrayDigit_def, Nat.mod_eq_of_lt (by omega : 2 * s + 1 < 2 * (s + 1))]
        split_ifs <;> omega
      rw [hpg0, T.quantize_eq_zero_iff hs]
      set t := j - (r_rem + (2 * s + 1) * L)
      have hle :
          sketchWindowDot s ℓ T (i + 1) b Z ⟨0, Nat.succ_pos i⟩ j ≤
            ∑ k : Fin ℓ,
              leftOnesBlock ℓ (T.η ⟨0, hs⟩ - 1) 0 ⟨(t + k.1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
        unfold sketchWindowDot; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := k.2; have h2s1 : (2 * s + 1) * L + L = 2 * (s + 1) * L := by ring
        by_cases h1 : j + k.1 < 2 * sketchHalfWidth s ℓ (i + 1) - b
        · simp only [h1, ↓reduceDIte, Fin.zero_eta, recSketchMod_succ_zero, sketchTopRow_apply]
          change (if j + k.1 < r_rem then 0 else
            if hlt : j + k.1 - r_rem < 2 * (s + 1) * (q_i * ℓ + 1)
            then repeatMeasPeriod q_i ℓ T 0 ⟨j + k.1 - r_rem, hlt⟩ else 0) ≤ _
          have h2 : ¬ (j + k.1 < r_rem) := by omega
          simp only [h2, ↓reduceIte]
          by_cases h3 : j + k.1 - r_rem < 2 * (s + 1) * (q_i * ℓ + 1)
          · simp only [h3, ↓reduceDIte]
            have htk_lt : t + k.1 < q_i * ℓ + 1 := by
              have h3' : j + k.1 - r_rem < 2 * (s + 1) * L := by rwa [hqL] at h3
              rw [hqL]; omega
            have h2s1_lt : 2 * s + 1 < 2 * (s + 1) := by omega
            have hidx :
                (⟨j + k.1 - r_rem, h3⟩ : Fin (2 * (s + 1) * (q_i * ℓ + 1))) =
                  ⟨(2 * s + 1) * (q_i * ℓ + 1) + (t + k.1),
                    lt_period_of_block h2s1_lt htk_lt⟩ := by
              apply Fin.ext; dsimp [t]; rw [hqL]; omega
            rw [hidx, repeatMeasPeriod_block_apply T hℓ h2s1_lt htk_lt]
            split_ifs with hlt_qℓ
            · rw [repeatBlockBase_high ℓ T (by omega) le_rfl,
                show (⟨2 * s + 1 - (2 * s + 1), by omega⟩ : Fin s) = ⟨0, hs⟩ by ext; simp]
            · simp only [repeatBlockSep_def]; split_ifs <;> omega
          · simp only [h3, ↓reduceDIte]; exact Nat.zero_le _
        · simp only [h1, ↓reduceDIte]
          rw [hZ.2.1 ⟨0, Nat.succ_pos i⟩ (by dsimp; omega) _ (by omega)]; exact Nat.zero_le _
      rw [sum_fin_add_mod hℓ t, sum_leftOnesBlock (by omega)] at hle
      omega

private theorem quantize_sketchWindowDot_one_of_le {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {b j : ℕ} (_hb : b < ℓ) (Z : Fin 1 → ℕ → ℕ)
    (hj : j + ℓ ≤ 2 * sketchHalfWidth s ℓ 1 - b) :
    T.quantize (sketchWindowDot s ℓ T 1 b Z 0 j) = pairedGrayDigit (s + 1) (j / (ℓ + 1)) := by
  have hH1 : sketchHalfWidth s ℓ 1 = (s + 1) * (ℓ + 1) := sketchHalfWidth_one s ℓ hℓ
  have hr0 : (sketchHalfWidth s ℓ 0 - 1) % ℓ = 0 := by change ℓ % ℓ = 0; exact Nat.mod_self ℓ
  have h2 : j + ℓ ≤ (sketchHalfWidth s ℓ 0 - 1) % ℓ +
      2 * (s + 1) * (sketchHalfWidth s ℓ 0 - (sketchHalfWidth s ℓ 0 - 1) % ℓ) := by
    rw [hr0, sketchHalfWidth_zero, Nat.sub_zero]; rw [hH1] at hj
    have : 2 * (s + 1) * (ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
    omega
  simpa [hr0] using quantize_sketchWindowDot_top_mid T hs hℓ hη (i := 0) (b := b) (j := j) Z
    (by omega) h2 hj

private theorem sketchWindowDot_one_term_ge {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) {b j : ℕ} {Z : Fin 1 → ℕ → ℕ} (hZ : ValidRightPad s ℓ T hs 1 b Z)
    (hj : j < 2 * sketchHalfWidth s ℓ 1 - b) (k : Fin ℓ) (hge : (2 * s + 1) * (ℓ + 1) ≤ j + k.1) :
    (if h : j + k.1 < 2 * sketchHalfWidth s ℓ 1 - b then
      recSketchMod s ℓ T 1 0 ⟨j + k.1, by omega⟩
    else Z 0 (j + k.1 - (2 * sketchHalfWidth s ℓ 1 - b))) ≤
    (if j + k.1 - (2 * s + 1) * (ℓ + 1) < min (T.η ⟨0, hs⟩ - 1) (ℓ + 1 - b) then 1 else 0) +
    (if 3 * ℓ + 2 - T.η ⟨0, hs⟩ - 2 * b ≤ j + k.1 - (2 * s + 1) * (ℓ + 1) then 1 else 0) := by
  have hH1 : sketchHalfWidth s ℓ 1 = (s + 1) * (ℓ + 1) := sketchHalfWidth_one s ℓ hℓ
  have h2s1 : (2 * s + 1) * (ℓ + 1) + (ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
  have hW1 : 2 * (s + 1) * (1 * ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
  have h2s1' : (2 * s + 1) * (1 * ℓ + 1) = (2 * s + 1) * (ℓ + 1) := by ring
  have hk := k.2
  by_cases h1 : j + k.1 < 2 * sketchHalfWidth s ℓ 1 - b
  · simp only [h1, ↓reduceDIte, recSketchMod_one_apply T hℓ]
    set v := j + k.1 - (2 * s + 1) * (ℓ + 1)
    have hv_lt : v < 1 * ℓ + 1 := by omega
    have h2s1_lt : 2 * s + 1 < 2 * (s + 1) := by omega
    have h3' : j + k.1 < 2 * (s + 1) * (1 * ℓ + 1) := by omega
    rw [show (⟨j + k.1, h3'⟩ : Fin (2 * (s + 1) * (1 * ℓ + 1))) =
      ⟨(2 * s + 1) * (1 * ℓ + 1) + v, lt_period_of_block h2s1_lt hv_lt⟩ by ext; dsimp [v]; omega,
      repeatMeasPeriod_block_apply T hℓ h2s1_lt hv_lt]
    by_cases hlt_qℓ : v < 1 * ℓ
    · simp only [hlt_qℓ, ↓reduceIte]
      rw [repeatBlockBase_high ℓ T (by omega) le_rfl,
        show (⟨2 * s + 1 - (2 * s + 1), by omega⟩ : Fin s) = ⟨0, hs⟩ by ext; simp]
      change (if v % ℓ < T.η ⟨0, hs⟩ - 1 then 1 else 0) ≤ _
      rw [Nat.mod_eq_of_lt (show v < ℓ by omega)]; split_ifs <;> omega
    · simp only [hlt_qℓ, ↓reduceIte, repeatBlockSep_def]; split_ifs <;> omega
  · simp only [h1, ↓reduceDIte]; set u := j + k.1 - (2 * sketchHalfWidth s ℓ 1 - b)
    by_cases hu0 : u < 2 * ℓ + 1 - T.η ⟨0, hs⟩ - b
    · rw [show (0 : Fin 1) = ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ from rfl,
        hZ.2.2 Nat.one_pos u (by omega) hu0]; exact Nat.zero_le _
    · have := hZ.1 0 u (by omega); split_ifs <;> omega

private theorem quantize_sketchWindowDot_one_le {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {b j : ℕ} (hb : b < ℓ) {Z : Fin 1 → ℕ → ℕ} (hZ : ValidRightPad s ℓ T hs 1 b Z)
    (hj : j < 2 * sketchHalfWidth s ℓ 1 - b) :
    T.quantize (sketchWindowDot s ℓ T 1 b Z 0 j) ≤ pairedGrayDigit (s + 1) (j / (ℓ + 1)) := by
  have hH1 : sketchHalfWidth s ℓ 1 = (s + 1) * (ℓ + 1) := sketchHalfWidth_one s ℓ hℓ
  have h2s1 : (2 * s + 1) * (ℓ + 1) + (ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
  have hW1 : 2 * (s + 1) * (1 * ℓ + 1) = 2 * ((s + 1) * (ℓ + 1)) := by ring
  have h2s1' : (2 * s + 1) * (1 * ℓ + 1) = (2 * s + 1) * (ℓ + 1) := by ring
  have hη0_le : T.η ⟨0, hs⟩ ≤ ℓ := (T.monotone (by change (0 : ℕ) ≤ s - 1; omega)).trans hη
  have hη0_pos : 0 < T.η ⟨0, hs⟩ := T.pos ⟨0, hs⟩
  by_cases hj_le : j + ℓ ≤ 2 * sketchHalfWidth s ℓ 1 - b
  · exact le_of_eq (quantize_sketchWindowDot_one_of_le T hs hℓ hη hb Z hj_le)
  · by_cases hj_last : (2 * s + 1) * (ℓ + 1) ≤ j
    · suffices hlt0 : sketchWindowDot s ℓ T 1 b Z 0 j < T.η ⟨0, hs⟩ by
        rw [(T.quantize_eq_zero_iff hs _).mpr hlt0]; exact Nat.zero_le _
      set t := j - (2 * s + 1) * (ℓ + 1)
      have hle : sketchWindowDot s ℓ T 1 b Z 0 j ≤
          (∑ k : Fin ℓ, if k.1 < min (T.η ⟨0, hs⟩ - 1) (ℓ + 1 - b) - t then 1 else 0) +
          (∑ k : Fin ℓ, if 3 * ℓ + 2 - T.η ⟨0, hs⟩ - 2 * b - t ≤ k.1 then 1 else 0) := by
        unfold sketchWindowDot; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
        refine (sketchWindowDot_one_term_ge T hs hℓ hZ hj k (by omega)).trans ?_
        split_ifs <;> omega
      rw [sum_fin_ite_lt, sum_fin_ite_ge] at hle; omega
    · set q := j / (ℓ + 1); set t := j % (ℓ + 1)
      have hq_lt : q < 2 * (s + 1) := Nat.div_lt_of_lt_mul (by
        have : (ℓ + 1) * (2 * (s + 1)) = 2 * ((s + 1) * (ℓ + 1)) := by ring
        omega)
      have ht_lt : t < 1 * ℓ + 1 := by simpa using Nat.mod_lt j (Nat.succ_pos ℓ)
      have hj_eq : q * (1 * ℓ + 1) + t = j := by
        simpa [Nat.mul_comm] using Nat.div_add_mod j (ℓ + 1)
      rw [← quantize_sum_repeatMeasPeriod T Nat.one_pos hs hℓ hη hq_lt ht_lt]
      refine T.quantize_mono ?_; set d := (2 * s + 1) * (ℓ + 1) - j
      let f : Fin ℓ → ℕ := fun k ↦
        if h : j + k.1 < 2 * sketchHalfWidth s ℓ 1 - b then
          recSketchMod s ℓ T 1 0 ⟨j + k.1, by omega⟩
        else Z 0 (j + k.1 - (2 * sketchHalfWidth s ℓ 1 - b))
      let g : Fin ℓ → ℕ := fun k ↦
        repeatMeasPeriod 1 ℓ T 0
          ⟨(q * (1 * ℓ + 1) + t + k.1) % (2 * (s + 1) * (1 * ℓ + 1)),
            Nat.mod_lt _ (by positivity)⟩
      change (∑ k : Fin ℓ, f k) ≤ ∑ k : Fin ℓ, g k
      have hsplit : ∀ h : Fin ℓ → ℕ, (∑ k : Fin ℓ, h k) =
          (∑ k : Fin ℓ, if k.1 < d then h k else 0) +
          (∑ k : Fin ℓ, if d ≤ k.1 then h k else 0) := fun h ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> omega
      rw [hsplit f, hsplit g]
      have hleft_eq : (∑ k : Fin ℓ, if k.1 < d then f k else 0) =
          ∑ k : Fin ℓ, if k.1 < d then g k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.1 < d
        · simp only [hk, ↓reduceIte, f, g]
          have h1 : j + k.1 < 2 * sketchHalfWidth s ℓ 1 - b := by omega
          simp only [h1, ↓reduceDIte, recSketchMod_one_apply T hℓ]; congr 1; apply Fin.ext; dsimp
          rw [hj_eq, Nat.mod_eq_of_lt (show j + k.1 < 2 * (s + 1) * (1 * ℓ + 1) by omega)]
        · simp [hk]
      rw [hleft_eq]; refine Nat.add_le_add_left ?_ _
      have hf_le : (∑ k : Fin ℓ, if d ≤ k.1 then f k else 0) ≤
          (∑ k : Fin ℓ,
            if d ≤ k.1 ∧ k.1 < d + min (T.η ⟨0, hs⟩ - 1) (ℓ + 1 - b) then 1 else 0) +
          (∑ k : Fin ℓ,
            if d + (3 * ℓ + 2 - T.η ⟨0, hs⟩ - 2 * b) ≤ k.1 ∧ k.1 < ℓ then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_; have hk := k.2
        by_cases hdk : d ≤ k.1
        · simp only [hdk, ↓reduceIte, f]
          have hterm := sketchWindowDot_one_term_ge T hs hℓ hZ hj k (by dsimp [d] at hdk; omega)
          have hiff1 : (j + k.1 - (2 * s + 1) * (ℓ + 1) < min (T.η ⟨0, hs⟩ - 1) (ℓ + 1 - b)) ↔
              (k.1 < d + min (T.η ⟨0, hs⟩ - 1) (ℓ + 1 - b)) := by dsimp [d] at hdk ⊢; omega
          have hiff2 : (3 * ℓ + 2 - T.η ⟨0, hs⟩ - 2 * b ≤ j + k.1 - (2 * s + 1) * (ℓ + 1)) ↔
              (d + (3 * ℓ + 2 - T.η ⟨0, hs⟩ - 2 * b) ≤ k.1 ∧ k.1 < ℓ) := by
            dsimp [d] at hdk ⊢; omega
          simpa only [hiff1, hiff2, true_and] using hterm
        · split_ifs <;> omega
      have hg_eq : (∑ k : Fin ℓ, if d ≤ k.1 then g k else 0) =
          ∑ k : Fin ℓ, if d ≤ k.1 ∧ k.1 < d + (T.η ⟨0, hs⟩ - 1) then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; have hk := k.2
        by_cases hdk : d ≤ k.1
        · simp only [hdk, ↓reduceIte, true_and, g]; set v := k.1 - d
          have hv_lt : v < 1 * ℓ := by dsimp [v, d] at *; omega
          have hv_lt1 : v < 1 * ℓ + 1 := by omega
          have h2s1_lt : 2 * s + 1 < 2 * (s + 1) := by omega
          have hidx : (⟨(q * (1 * ℓ + 1) + t + k.1) % (2 * (s + 1) * (1 * ℓ + 1)),
              Nat.mod_lt _ (by positivity)⟩ : Fin (2 * (s + 1) * (1 * ℓ + 1))) =
            ⟨(2 * s + 1) * (1 * ℓ + 1) + v, lt_period_of_block h2s1_lt hv_lt1⟩ := by
            ext; dsimp [v, d] at *; rw [hj_eq, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hidx, repeatMeasPeriod_block_apply T hℓ h2s1_lt hv_lt1]
          simp only [hv_lt, ↓reduceIte, repeatBlockBase_high ℓ T (by omega) le_rfl,
            show (⟨2 * s + 1 - (2 * s + 1), by omega⟩ : Fin s) = ⟨0, hs⟩ by ext; simp]
          change (if v % ℓ < T.η ⟨0, hs⟩ - 1 then 1 else 0) = _
          rw [Nat.mod_eq_of_lt (show v < ℓ by omega)]; split_ifs <;> omega
        · simp [hdk]
      rw [hg_eq, sum_fin_ite_Ico]; rw [sum_fin_ite_Ico, sum_fin_ite_Ico] at hf_le
      dsimp [d] at hf_le ⊢; omega

private theorem sketchWindowDot_one_sep {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {b j₁ j₂ : ℕ} (hb : b < ℓ) {Z : Fin 1 → ℕ → ℕ} (hZ : ValidRightPad s ℓ T hs 1 b Z)
    (hj₂ : j₂ < 2 * sketchHalfWidth s ℓ 1 - b) (hdist : j₁ + (ℓ + 1) < j₂)
    (hhalf : j₂ < sketchHalfWidth s ℓ 1 ∨ sketchHalfWidth s ℓ 1 ≤ j₁) :
    T.quantize (sketchWindowDot s ℓ T 1 b Z 0 j₁) ≠
      T.quantize (sketchWindowDot s ℓ T 1 b Z 0 j₂) := by
  have hH1 : sketchHalfWidth s ℓ 1 = (s + 1) * (ℓ + 1) := sketchHalfWidth_one s ℓ hℓ
  have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
  have hj₁_eq := quantize_sketchWindowDot_one_of_le T hs hℓ hη hb Z (j := j₁) (by omega)
  have hq_lt : j₁ / (ℓ + 1) < j₂ / (ℓ + 1) := by
    have : j₁ / (ℓ + 1) + 1 = (j₁ + (ℓ + 1)) / (ℓ + 1) :=
      (Nat.add_div_right j₁ (Nat.succ_pos ℓ)).symm
    have : (j₁ + (ℓ + 1)) / (ℓ + 1) ≤ j₂ / (ℓ + 1) := Nat.div_le_div_right (by omega)
    omega
  rcases hhalf with hleft | hright
  · have hj₂_eq := quantize_sketchWindowDot_one_of_le T hs hℓ hη hb Z (j := j₂) (by omega)
    rw [hj₁_eq, hj₂_eq]
    have : j₂ / (ℓ + 1) < s + 1 := Nat.div_lt_of_lt_mul (by
      have : (ℓ + 1) * (s + 1) = (s + 1) * (ℓ + 1) := Nat.mul_comm _ _; omega)
    rw [pairedGrayDigit_def, pairedGrayDigit_def,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
  · have hj₂_le := quantize_sketchWindowDot_one_le T hs hℓ hη hb hZ hj₂; rw [hj₁_eq]
    have : s + 1 ≤ j₁ / (ℓ + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos ℓ)).mpr (by rw [← hH1]; exact hright)
    have : j₂ / (ℓ + 1) < 2 * (s + 1) := Nat.div_lt_of_lt_mul (by
      have : (ℓ + 1) * (2 * (s + 1)) = 2 * ((s + 1) * (ℓ + 1)) := by ring
      omega)
    rw [pairedGrayDigit_def] at hj₂_le ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at hj₂_le; rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs at hj₂_le ⊢ <;> omega

private theorem sketchWindowDot_sep {s ℓ n : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ) :
    ∀ (i : ℕ) (_hi : 1 ≤ i) (b j₁ j₂ : ℕ) (_hb : b < ℓ) (Z : Fin i → ℕ → ℕ)
      (_hZ : ValidRightPad s ℓ T hs i b Z)
      (_hj₂ : j₂ < 2 * sketchHalfWidth s ℓ i - b) (_hdist : j₁ + (ℓ + 1) < j₂)
      (_hhalf : j₂ < sketchHalfWidth s ℓ i ∨ sketchHalfWidth s ℓ i ≤ j₁),
      ∃ r : Fin i,
        T.quantize (sketchWindowDot s ℓ T i b Z r j₁) ≠
          T.quantize (sketchWindowDot s ℓ T i b Z r j₂)
  | 0, hi => by omega
  | 1, _ => fun b j₁ j₂ hb Z hZ hj₂ hdist hhalf ↦
    ⟨0, sketchWindowDot_one_sep T hs hℓ hη hb hZ hj₂ hdist hhalf⟩
  | i + 2, _ => by
    intro b j₁ j₂ hb Z hZ hj₂ hdist hhalf; have hi' : 1 ≤ i + 1 := Nat.succ_pos i
    by_cases htop :
        T.quantize (sketchWindowDot s ℓ T (i + 2) b Z ⟨0, Nat.succ_pos (i + 1)⟩ j₁) ≠
          T.quantize (sketchWindowDot s ℓ T (i + 2) b Z ⟨0, Nat.succ_pos (i + 1)⟩ j₂)
    · exact ⟨⟨0, Nat.succ_pos (i + 1)⟩, htop⟩
    · push Not at htop
      rw [quantize_sketchWindowDot_top T hs hℓ hη hi' hb hZ
        (by change j₁ < 2 * sketchHalfWidth s ℓ (i + 2) - b; omega),
        quantize_sketchWindowDot_top T hs hℓ hη hi' hb hZ hj₂] at htop
      set H := sketchHalfWidth s ℓ (i + 1); set r_rem := (H - 1) % ℓ; set L := H - r_rem
      have hH_ge : (s + 1) * (ℓ + 1) ≤ H := sketchHalfWidth_ge_one hs hℓ hi'
      have h1_le : 2 * (ℓ + 1) ≤ (s + 1) * (ℓ + 1) := Nat.mul_le_mul_right (ℓ + 1) (by omega)
      have hr_lt : r_rem < ℓ := Nat.mod_lt _ hℓ; have hL_pos : 0 < L := by omega
      have hEq : sketchHalfWidth s ℓ (i + 2) = H + s * L := sketchHalfWidth_succ_eq s ℓ (i + 1)
      set q₁ := (j₁ - r_rem) / L; set q₂ := (j₂ - r_rem) / L
      set c₁ := min q₁ (2 * s + 1); set c₂ := min q₂ (2 * s + 1)
      have hdiv1 : q₁ * L + (j₁ - r_rem) % L = j₁ - r_rem := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hdiv2 : q₂ * L + (j₂ - r_rem) % L = j₂ - r_rem := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hmod1 : (j₁ - r_rem) % L < L := Nat.mod_lt _ hL_pos
      have hmod2 : (j₂ - r_rem) % L < L := Nat.mod_lt _ hL_pos
      have hq_le : q₁ ≤ q₂ := Nat.div_le_div_right (by omega)
      have hc_half : c₂ ≤ s ∨ s + 1 ≤ c₁ := by
        rcases hhalf with hleft | hright
        · have : q₂ < s + 1 := Nat.div_lt_of_lt_mul (by
            rw [Nat.mul_comm]; have : (s + 1) * L = L + s * L := by ring
            dsimp [L] at *; omega)
          exact Or.inl (by omega)
        · have : s + 1 ≤ q₁ := (Nat.le_div_iff_mul_le hL_pos).mpr (by
            have : (s + 1) * L = L + s * L := by ring
            dsimp [L] at *; omega)
          exact Or.inr (by omega)
      have hc_eq : c₁ = c₂ := by
        rw [pairedGrayDigit_def, pairedGrayDigit_def] at htop
        rw [Nat.mod_eq_of_lt (by omega : c₁ < 2 * (s + 1)),
          Nat.mod_eq_of_lt (by omega : c₂ < 2 * (s + 1))] at htop
        split_ifs at htop <;> omega
      set m := c₁ / 2; have hm_le : m ≤ s := by omega
      have hq1_ge : 2 * m * L ≤ q₁ * L := by
        rw [show 2 * m * L = (2 * m) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hq1_odd : c₁ = 2 * m + 1 → 2 * m * L + L ≤ q₁ * L := fun _ ↦ by
        have := Nat.mul_le_mul_right L (show 2 * m + 1 ≤ q₁ by omega)
        have : (2 * m + 1) * L = 2 * m * L + L := by ring
        omega
      have hq2_even : c₂ = 2 * m → q₂ * L = 2 * m * L := fun _ ↦ by
        rw [show q₂ = 2 * m by omega, Nat.mul_assoc]
      have hq2_odd : c₂ = 2 * m + 1 → m < s → q₂ * L = 2 * m * L + L := fun _ _ ↦ by
        rw [show q₂ = 2 * m + 1 by omega]; ring
      have h2m_s : m = s → 2 * m * L = 2 * (s * L) := fun hms ↦ by rw [hms]; ring
      set j'₁ := j₁ - 2 * m * L; set j'₂ := j₂ - 2 * m * L
      have hj₁_decomp : 2 * m * L + j'₁ = j₁ := by omega
      have hj₂_decomp : 2 * m * L + j'₂ = j₂ := by omega
      have hleft₁ : m = 0 ∨ r_rem ≤ j'₁ := by
        by_cases hm0 : m = 0
        · exact Or.inl hm0
        · have : 1 * L ≤ (2 * m) * L := Nat.mul_le_mul_right L (by omega)
          have : (2 * m) * L = 2 * m * L := by ring
          exact Or.inr (by omega)
      have hleft₂ : m = 0 ∨ r_rem ≤ j'₂ := hleft₁.imp id fun _ ↦ by omega
      have hj'₂ : j'₂ < 2 * H - (if m < s then r_rem else b) := by
        split_ifs with hms
        · by_cases hev : c₂ = 2 * m
          · have := hq2_even hev; dsimp [L] at *; omega
          · have := hq2_odd (by omega) hms; dsimp [L] at *; omega
        · have := h2m_s (by omega); dsimp [L] at *; omega
      have hhalf' : j'₂ < H ∨ H ≤ j'₁ := by
        by_cases hev : c₂ = 2 * m
        · have := hq2_even hev; exact Or.inl (by dsimp [L] at *; omega)
        · have := hq1_odd (by omega); exact Or.inr (by dsimp [L] at *; omega)
      have hb' : (if m < s then r_rem else b) < ℓ := by split_ifs <;> omega
      have hZ' := validRightPad_nextRightPad T hs hℓ hη (m := m) hi' hZ
      rcases sketchWindowDot_sep T hs hℓ hη (i + 1) hi' _ j'₁ j'₂ hb' _ hZ'
        (by dsimp [r_rem, H] at hj'₂ ⊢; exact hj'₂) (by omega) hhalf' with ⟨r, hr⟩
      refine ⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, ?_⟩
      have hj'₁_lt : j'₁ < 2 * H - (if m < s then r_rem else b) := by omega
      have hcopy₁ := sketchWindowDot_succ_copy T hs hℓ hi' hb hm_le Z r hleft₁
        (by dsimp [r_rem, H] at hj'₁_lt ⊢; exact hj'₁_lt)
      have hcopy₂ := sketchWindowDot_succ_copy T hs hℓ hi' hb hm_le Z r hleft₂
        (by dsimp [r_rem, H] at hj'₂ ⊢; exact hj'₂)
      change T.quantize (sketchWindowDot s ℓ T (i + 2) b Z ⟨r.1 + 1, _⟩ j₁) ≠
        T.quantize (sketchWindowDot s ℓ T (i + 2) b Z ⟨r.1 + 1, _⟩ j₂)
      rw [← hj₁_decomp, ← hj₂_decomp]; dsimp [L, r_rem, H] at hcopy₁ hcopy₂ ⊢
      rw [hcopy₁, hcopy₂]; exact hr

/-- For any height $h$ satisfying $n - \ell \le (s + 1)^h \ell$, the General Sketch matrix
`generalSketchMatrix n ℓ T h` distinguishes all fixed-length bursts of length $\ell$ at head
distance strictly greater than $\ell + 1$. -/
theorem distinguishesBurstsGt_generalSketchMatrix_of_le_pow {n ℓ s h : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    (hh : n - ℓ ≤ (s + 1) ^ h * ℓ) :
    DistinguishesBurstsGt (ℓ + 1) n ℓ T (generalSketchMatrix n ℓ T h) := by
  have hlt_H := pow_mul_lt_sketchHalfWidth hs hℓ h
  have hℓ_le : 1 * ℓ ≤ (s + 1) ^ h * ℓ :=
    Nat.mul_le_mul_right ℓ (Nat.one_le_pow h (s + 1) (by omega))
  have hW_pos : 0 < 2 * sketchHalfWidth s ℓ h := by omega
  have hdot : ∀ (r : Fin h) {j : ℕ} (hj : j + ℓ ≤ n),
      measDot (generalSketchMatrix n ℓ T h r) (fixedBurstVec n ℓ j) =
        sketchWindowDot s ℓ T h 0 (fun _ _ ↦ 0) r j := by
    intro r j hj; rw [measDot_fixedBurstVec hj]; unfold sketchWindowDot
    refine Finset.sum_congr rfl fun k _ ↦ ?_; have hk := k.2
    have hlt : j + k.1 < 2 * sketchHalfWidth s ℓ h - 0 := by omega
    simp only [hlt, ↓reduceDIte, generalSketchMatrix_apply, periodicCols_apply_of_pos _ _ hW_pos]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hZ0 : ValidRightPad s ℓ T hs h 0 (fun _ _ ↦ 0) :=
    ⟨fun _ _ _ ↦ Nat.zero_le 1, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hsep : ∀ {j₁ j₂ : ℕ}, j₁ + ℓ ≤ n → j₂ + ℓ ≤ n → j₁ + (ℓ + 1) < j₂ →
      measOutcome T (generalSketchMatrix n ℓ T h) (fixedBurstVec n ℓ j₁) ≠
        measOutcome T (generalSketchMatrix n ℓ T h) (fixedBurstVec n ℓ j₂) := by
    intro j₁ j₂ hj₁ hj₂ hdist hEq
    have hh1 : 1 ≤ h := by
      by_contra hh0; rw [show h = 0 by omega, pow_zero, one_mul] at hh; omega
    rcases sketchWindowDot_sep T hs hℓ hη h hh1 0 j₁ j₂ hℓ _ hZ0
      (by omega) hdist (Or.inl (by omega)) with ⟨r, hr⟩
    have hr_eq := congrFun hEq r
    simp only [measOutcome_apply, measApply_apply, hdot r hj₁, hdot r hj₂] at hr_eq
    exact hr hr_eq
  refine ⟨isBinaryMatrix_generalSketchMatrix n ℓ T h, fun i j hi hj hdist ↦ ?_⟩
  rw [burstDist_def] at hdist
  by_cases hij : i ≤ j
  · exact hsep hi hj (by omega)
  · exact Ne.symm (hsep hj hi (by omega))

/-- **Theorem 2 (General Sketch Theorem)**: For $s \ge 1$,
$\ell \ge 1$, and thresholds $\underline{\eta} = (\eta_1, \dots, \eta_s)$ with $\eta_s \le \ell$,
the General Sketch measurement matrix `generalSketchMatrix` of height
$\lceil \log_{s + 1} \lfloor \frac{n - 1}{\ell} \rfloor \rceil \le
\lceil \log_{s + 1} \lceil \frac{n - \ell + 1}{\ell} \rceil \rceil$ distinguishes any two
fixed-length bursts of length $\ell$ whose heads are at distance strictly greater than
$\ell + 1$. -/
theorem theorem_General_Sketch {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ) :
    DistinguishesBurstsGt (ℓ + 1) n ℓ T
      (generalSketchMatrix n ℓ T (Nat.clog (s + 1) ((n - 1) / ℓ))) := by
  refine distinguishesBurstsGt_generalSketchMatrix_of_le_pow T hs hℓ hη ?_
  have h1 : n - ℓ ≤ ((n - 1) / ℓ) * ℓ := by
    have := Nat.div_add_mod (n - 1) ℓ; have := Nat.mod_lt (n - 1) hℓ
    have : ((n - 1) / ℓ) * ℓ = ℓ * ((n - 1) / ℓ) := Nat.mul_comm _ _
    omega
  exact h1.trans (Nat.mul_le_mul_right ℓ (Nat.le_pow_clog (by omega : 1 < s + 1) ((n - 1) / ℓ)))

/-- **Theorem 2 (Exact Ceiling Height Form)**: Using height
$\lceil \log_{s + 1} \lceil \frac{n - \ell + 1}{\ell} \rceil \rceil$ matching the paper's
formula, `generalSketchMatrix` distinguishes all fixed-length bursts of length $\ell$ at head
distance strictly greater than $\ell + 1$. -/
theorem theorem_General_Sketch_ceil {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ) :
    DistinguishesBurstsGt (ℓ + 1) n ℓ T
      (generalSketchMatrix n ℓ T (Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ))) := by
  refine distinguishesBurstsGt_generalSketchMatrix_of_le_pow T hs hℓ hη ?_
  have hdiv := Nat.div_add_mod ((n - ℓ + 1) + ℓ - 1) ℓ
  have hmod := Nat.mod_lt ((n - ℓ + 1) + ℓ - 1) hℓ
  have hmul : (((n - ℓ + 1) + ℓ - 1) / ℓ) * ℓ = ℓ * (((n - ℓ + 1) + ℓ - 1) / ℓ) :=
    Nat.mul_comm _ _
  have h1 : n - ℓ ≤ (((n - ℓ + 1) + ℓ - 1) / ℓ) * ℓ := by omega
  exact h1.trans
    (Nat.mul_le_mul_right ℓ (Nat.le_pow_clog (by omega : 1 < s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)))

end Papers.arxiv_2304_01365
