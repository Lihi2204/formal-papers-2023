module

public import PaperLib.Statistics.Nonparametric.BracketedMLE
public import Papers.arxiv_2305_14816.Defs
public import Papers.arxiv_2305_14816.KnownTransition
public import Papers.arxiv_2305_14816.UnknownTransitionSystem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unknown-Transition Trajectory-Based Offline Preference-Based RL

Formalizes `lem:performance` (`lem_performance_repaired`), `transConc` density-ratio bounds
(`transConc_le_sqrt_densityRatio`, `transConc_le_densityRatio`), `thm:unknown`
(`thm_unknown_repaired`, `thm_unknown_repaired_ennreal`, `thm_unknown_of_le_half`), and a joint
non-vacuity witness for `arXiv:2305.14816v2` (*Provable Offline Preference-Based Reinforcement
Learning*, `CC0-1.0`). System-dynamics MLE consistency, dataset pushforwards, and `lem:system`
live in `UnknownTransitionSystem.lean`. Corresponds to
`unknown.tex` and `proof_unknown.tex`. All theorems use standard
Lean axioms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2305_14816

universe u v

private lemma one_sub_compl_le_sys {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
    (hc : P Eᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E := by
  have hPE : 1 - ENNReal.ofReal δ ≤ P E := tsub_le_iff_left.mpr (tsub_le_iff_right.mp
    (by rwa [measure_compl hE (measure_ne_top P E), measure_univ] at hc))
  have hrc :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hrs : P.real E + (P Eᶜ).toReal = 1 := by
    rw [Measure.real, ← ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  exact ⟨by linarith, hPE⟩

private lemma compl_le_of_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {ε : ℝ}
    (hP : 1 - ENNReal.ofReal ε ≤ P E) : P Eᶜ ≤ ENNReal.ofReal ε := by
  rw [measure_compl hE (measure_ne_top P E), measure_univ]
  exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp hP)

private lemma toNat_cbn_pos {X Y : Type*} [Fintype Y] {𝒢 : Set (X → PMF Y)} {ε : ℝ}
    (hfin : condBracketingNumber 𝒢 ε ≠ ⊤) (hne : 𝒢.Nonempty) :
    0 < (condBracketingNumber 𝒢 ε).toNat :=
  ENat.toNat_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (one_le_condBracketingNumber_of_nonempty hne))) hfin

private lemma log_const_mul_le_mul_log (c : ℝ) (k : ℕ) (hc0 : 0 < c) (hc : c < (2 : ℝ) ^ k)
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    Real.log (c * (M : ℝ) / δ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((M : ℝ) / δ) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hl2 : Real.log 2 ≤ Real.log ((M : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; nlinarith)
  have hlt : Real.log c < k * Real.log 2 := by
    have h := Real.log_lt_log hc0 hc; rwa [Real.log_pow] at h
  have hk := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg k)
  rw [show c * (M : ℝ) / δ = c * ((M : ℝ) / δ) by ring, Real.log_mul hc0.ne' (by positivity),
    Nat.cast_add, Nat.cast_one]; linarith

/-! ### 4. Simulation Performance Lemma and Transition Concentrability Bounds -/

private lemma sqrt_mul_le_four {c κ ζ n : ℝ} (hc : c ≤ 16) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hn : 0 < n) : Real.sqrt (c * κ ^ 2 * ζ / n) ≤ 4 * κ * Real.sqrt (ζ / n) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hζ hn.le)]
  have hle := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg κ) (div_nonneg hζ hn.le))
  linarith [show c * κ ^ 2 * ζ / n = c * (κ ^ 2 * (ζ / n)) by ring,
    show (4 : ℝ) ^ 2 * κ ^ 2 * (ζ / n) = 16 * (κ ^ 2 * (ζ / n)) by ring]

private lemma sqrt_twelve_div_le_four {ζ n : ℝ} (hζ : 0 ≤ ζ) (hn : 0 < n) :
    Real.sqrt (12 * ζ / n) ≤ 4 * Real.sqrt (ζ / n) := by
  simpa only [one_pow, one_mul, mul_one] using
    sqrt_mul_le_four (c := 12) (κ := 1) (by norm_num) zero_le_one hζ hn

private lemma real_le_toReal_mul_sqrt_of_ennreal_div_le {num denSq B : ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hdiv : ENNReal.ofReal num / ENNReal.ofReal (Real.sqrt denSq) ≤ C)
    (hsq : denSq ≤ B) : num ≤ C.toReal * Real.sqrt B := by
  refine (?_ : num ≤ C.toReal * Real.sqrt denSq).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) ENNReal.toReal_nonneg)
  exact if hnum : num ≤ 0 then hnum.trans (by positivity) else by
    have hnp := lt_of_not_ge hnum
    have hdp : 0 < Real.sqrt denSq := by
      by_contra h0
      rw [le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _), ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnp).ne'] at hdiv
      exact hC (top_le_iff.mp hdiv)
    have hto := ENNReal.toReal_mono hC (show ENNReal.ofReal (num / Real.sqrt denSq) ≤ C by
      rwa [ENNReal.ofReal_div_of_pos hdp])
    rw [ENNReal.toReal_ofReal (div_pos hnp hdp).le] at hto; exact (div_le_iff₀ hdp).mp hto

/-- **Repaired simulation performance lemma (`proof_unknown.tex`, `lem:performance`)**:
for any `r ∈ [0, rMax]` and `P ∈ transitionConfSet`, bounds
`fhTrajValue H r PStar πTar - fhTrajValue H r P πTar` by both
`H * rMax * C_P * √(12 * ζ_P / N)` and `4 * H * rMax * C_P * √(ζ_P / N)`. -/
theorem lem_performance_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (hH : 0 < H) (hN : 0 < N)
    (hCP : transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≠ ⊤) {r : Traj S A H → ℝ} {rMax : ℝ}
    (hr : ∀ τ, 0 ≤ r τ ∧ r τ ≤ rMax) {D : TrajDataset S A H N} {ρHat : PMF S}
    {PhHat : Fin (H - 1) → S → A → PMF S} {ζ₀ : ℝ} {ζ_step : Fin (H - 1) → ℝ} {ζ_P : ℝ}
    (hζ₀ : ζ₀ ≤ ζ_P) (hζ_step : ∀ k : Fin (H - 1), ζ_step k ≤ ζ_P) {P : FhTransition S A}
    (hP : P ∈ transitionConfSet H (initConfSet hH 𝒢P₀ D ρHat ζ₀)
      (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k)))
    (hinit_bd : ∀ ρ ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀,
      2 * (∑ s : S, |(ρ s).toReal - (PStar.init s).toReal|) ^ 2 ≤ (24 / (N : ℝ)) * ζ₀)
    (hstep_bd : ∀ k : Fin (H - 1), ∀ Ph ∈ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k),
      stepL1SqErr μ₀ μ₁ PStar k Ph ≤ (24 / (N : ℝ)) * ζ_step k) :
    fhTrajValue H r PStar πTar - fhTrajValue H r P πTar ≤
        (H : ℝ) * rMax * (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
          Real.sqrt (12 * ζ_P / (N : ℝ)) ∧
      fhTrajValue H r PStar πTar - fhTrajValue H r P πTar ≤
        4 * (H : ℝ) * rMax * (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
          Real.sqrt (ζ_P / (N : ℝ)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨τ₀, _⟩ := (fhTrajPMF H PStar πTar).support_nonempty
  have hrMax : 0 ≤ rMax := (hr τ₀).1.trans (hr τ₀).2
  have hP' := mem_transitionConfSet_iff.mp hP
  have htc := transConc_def H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hH h] at htc
  have hinit_sq : (∑ s : S, |(P.init s).toReal - (PStar.init s).toReal|) ^ 2 ≤
      12 * ζ_P / (N : ℝ) := by
    have h12 : (12 / (N : ℝ)) * ζ₀ ≤ 12 * ζ_P / (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hζ₀ (by positivity)).trans_eq (by ring)
    linarith [hinit_bd P.init hP'.1, show (24 / (N : ℝ)) * ζ₀ = 2 * ((12 / (N : ℝ)) * ζ₀) by ring]
  have hζP_nn : 0 ≤ ζ_P := by
    nlinarith [mul_nonneg ((sq_nonneg _).trans hinit_sq) hNp.le, div_mul_cancel₀ (12 * ζ_P) hNp.ne']
  have hinit_l1 : ∑ s : S, |(PStar.init s).toReal - (P.init s).toReal| ≤
      (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal * Real.sqrt (12 * ζ_P / (N : ℝ)) := by
    simp_rw [abs_sub_comm (PStar.init _).toReal]
    refine real_le_toReal_mul_sqrt_of_ennreal_div_le hCP (htc ▸ le_max_of_le_left
      (le_iSup_of_le ⟨P.init, (mem_initConfSet_iff.mp hP'.1).1⟩ le_rfl)) hinit_sq
  have hstep_l1 : ∀ k : Fin (H - 1),
      ∑ sa : S × A, (fhVisitationPMF H PStar πTar ⟨k.1, by omega⟩ sa).toReal *
        ∑ s' : S, |(PStar.step k.1 sa.1 sa.2 s').toReal - (P.step k.1 sa.1 sa.2 s').toReal| ≤
      (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal * Real.sqrt (12 * ζ_P / (N : ℝ)) := fun k ↦ by
    have hsq : (1 / 2 : ℝ) * ∑ sa : S × A, (((μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal +
        ((μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal) * (∑ s' : S,
          |(P.step k.1 sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2 ≤
        12 * ζ_P / (N : ℝ) := by
      have h12 : (12 / (N : ℝ)) * ζ_step k ≤ 12 * ζ_P / (N : ℝ) :=
        (mul_le_mul_of_nonneg_left (hζ_step k) (by positivity)).trans_eq (by ring)
      have hbd := hstep_bd k (P.step k.1) (hP'.2 k)
      rw [stepL1SqErr_apply] at hbd
      linarith [hbd,
        show (24 / (N : ℝ)) * ζ_step k = 2 * ((12 / (N : ℝ)) * ζ_step k) by ring]
    simp_rw [abs_sub_comm (PStar.step k.1 _ _ _).toReal]
    refine real_le_toReal_mul_sqrt_of_ennreal_div_le hCP (htc ▸ le_max_of_le_right
      (le_iSup₂_of_le k ⟨P.step k.1, (mem_stepConfSet_iff.mp (hP'.2 k)).1⟩ le_rfl)) hsq
  have hsim := fhTrajValue_sub_le_sum_l1_of_nonneg H PStar P πTar r rMax hr
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hH h] at hsim
  have hH_eq : (1 : ℝ) + ((H - 1 : ℕ) : ℝ) = (H : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hH]
  have hsum : ∑ s : S, |(PStar.init s).toReal - (P.init s).toReal| +
      ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H PStar πTar ⟨k.1, by omega⟩ sa).toReal *
        ∑ s' : S, |(PStar.step k.1 sa.1 sa.2 s').toReal - (P.step k.1 sa.1 sa.2 s').toReal| ≤
      (H : ℝ) * ((transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
        Real.sqrt (12 * ζ_P / (N : ℝ))) := by
    refine (add_le_add hinit_l1 (Finset.sum_le_sum fun k _ ↦ hstep_l1 k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← one_add_mul, hH_eq]
  have h12 : fhTrajValue H r PStar πTar - fhTrajValue H r P πTar ≤ (H : ℝ) * rMax *
      (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal * Real.sqrt (12 * ζ_P / (N : ℝ)) :=
    hsim.trans ((mul_le_mul_of_nonneg_left hsum hrMax).trans_eq (by ring))
  exact ⟨h12, h12.trans ((mul_le_mul_of_nonneg_left (sqrt_twelve_div_le_four hζP_nn hNp)
    (by positivity)).trans_eq (by ring))⟩

private lemma densityRatio_mul_le {S : Type u} {A : Type v} {H : ℕ} (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hdiv : ∀ h : Fin H, ∀ sa : S × A, fhVisitationPMF H PStar πTar h sa /
      ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2) ≤ R)
    (h : Fin H) (sa : S × A) : (fhVisitationPMF H PStar πTar h sa).toReal ≤
      R.toReal * (((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)).toReal := by
  set denom := (μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2
  have hden_ne : denom ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.div_ne_top (PMF.apply_ne_top _ _) two_ne_zero,
      ENNReal.div_ne_top (PMF.apply_ne_top _ _) two_ne_zero⟩
  have hmul : fhVisitationPMF H PStar πTar h sa ≤ R * denom := by
    by_cases hd : denom = 0
    · by_cases hn : fhVisitationPMF H PStar πTar h sa = 0
      · simp [hn]
      · have h0 := hdiv h sa; change _ / denom ≤ R at h0
        rw [hd, ENNReal.div_zero hn] at h0; exact absurd (top_le_iff.mp h0) hR
    · exact (ENNReal.div_le_iff hd hden_ne).mp (hdiv h sa)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hR hden_ne) hmul).trans_eq ENNReal.toReal_mul

private lemma mix_toReal_eq {S : Type u} {A : Type v} {H : ℕ} (μ₀ μ₁ : PMF (Traj S A H))
    (h : Fin H) (sa : S × A) :
    (((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)).toReal =
      ((μ₀.map fun τ ↦ τ h) sa).toReal / 2 + ((μ₁.map fun τ ↦ τ h) sa).toReal / 2 := by
  rw [ENNReal.toReal_add (ENNReal.div_ne_top (PMF.apply_ne_top _ _) two_ne_zero)
    (ENNReal.div_ne_top (PMF.apply_ne_top _ _) two_ne_zero),
    ENNReal.toReal_div, ENNReal.toReal_div]; norm_num

private lemma one_le_densityRatio {S : Type u} {A : Type v} {H : ℕ} [Finite S] [Finite A]
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H))
    (hH : 0 < H) : (1 : ℝ≥0∞) ≤ ⨆ (h : Fin H) (sa : S × A), fhVisitationPMF H PStar πTar h sa /
      ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2) := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite A
  set R := ⨆ (h : Fin H) (sa : S × A), fhVisitationPMF H PStar πTar h sa /
    ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)
  by_contra hlt; rw [not_le] at hlt
  have hR_lt : R.toReal < 1 := (ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.one_ne_top).mpr hlt
  have hle := densityRatio_mul_le PStar πTar μ₀ μ₁ hlt.ne_top
    (fun h sa ↦ le_iSup₂ (f := fun (h : Fin H) (sa : S × A) ↦ fhVisitationPMF H PStar πTar h sa /
      ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)) h sa) ⟨0, hH⟩
  have hsum_d : ∑ sa : S × A, (fhVisitationPMF H PStar πTar ⟨0, hH⟩ sa).toReal = 1 :=
    PMF.sum_toReal_eq_one _
  have hsum_m : ∑ sa : S × A, (((μ₀.map fun τ ↦ τ ⟨0, hH⟩) sa / 2 +
      (μ₁.map fun τ ↦ τ ⟨0, hH⟩) sa / 2)).toReal = 1 := by
    simp_rw [mix_toReal_eq, Finset.sum_add_distrib, ← Finset.sum_div, PMF.sum_toReal_eq_one]
    norm_num
  linarith [(Finset.sum_le_sum fun sa _ ↦ hle sa).trans_eq
    (by rw [← Finset.mul_sum, hsum_m, mul_one])]

private lemma transConc_sq_le_densityRatio {S : Type u} {A : Type v} {H : ℕ}
    [Fintype S] [Fintype A] (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S))
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) :
    (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁) ^ 2 ≤ ⨆ (h : Fin H) (sa : S × A),
      fhVisitationPMF H PStar πTar h sa /
        ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2) := by
  set R := ⨆ (h : Fin H) (sa : S × A), fhVisitationPMF H PStar πTar h sa /
    ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)
  by_cases hH : 0 < H
  · by_cases hR : R = ⊤
    · rw [hR]; exact le_top
    · have h1R := one_le_densityRatio PStar πTar μ₀ μ₁ hH
      have hRt : 0 ≤ R.toReal := ENNReal.toReal_nonneg
      have hbd : transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≤ ENNReal.ofReal (Real.sqrt R.toReal) := by
        rw [transConc_def, ite_eq_left_iff.mpr fun h ↦ absurd hH h]
        refine max_le (iSup_le fun ρ ↦ ?_) (iSup₂_le fun k Ph ↦ ?_)
        · set x := ∑ s : S, |(ρ.1 s).toReal - (PStar.init s).toReal|
          exact if hx : x ≤ 0 then by
            rw [ENNReal.ofReal_eq_zero.mpr hx, ENNReal.zero_div]; exact bot_le
          else by
            have hxp := lt_of_not_ge hx
            rw [Real.sqrt_sq hxp.le, ENNReal.div_self (ENNReal.ofReal_pos.mpr hxp).ne'
              ENNReal.ofReal_ne_top]
            exact ENNReal.one_le_ofReal.mpr (Real.one_le_sqrt.mpr
              (by simpa using ENNReal.toReal_mono hR h1R))
        · let d := fun sa : S × A ↦ (fhVisitationPMF H PStar πTar ⟨k.1, by omega⟩ sa).toReal
          let Δ := fun sa : S × A ↦
            ∑ s' : S, |(Ph.1 sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|
          have hd_le := densityRatio_mul_le PStar πTar μ₀ μ₁ hR
            (fun h sa ↦ le_iSup₂ (f := fun (h : Fin H) (sa : S × A) ↦
              fhVisitationPMF H PStar πTar h sa /
                ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)) h sa) ⟨k.1, by omega⟩
          set num := ∑ sa : S × A, d sa * Δ sa
          set denSq := (1 / 2 : ℝ) * ∑ sa : S × A,
            (((μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal +
              ((μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal) * (Δ sa) ^ 2
          have hcs : num ^ 2 ≤ R.toReal * denSq := by
            have h1 : ∑ sa : S × A, (√(d sa)) ^ 2 = 1 := by
              rw [Finset.sum_congr rfl fun sa _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg]
              exact PMF.sum_toReal_eq_one _
            have hcs1 : num ^ 2 ≤ ∑ sa : S × A, (√(d sa) * Δ sa) ^ 2 := by
              rw [show num = ∑ sa : S × A, √(d sa) * (√(d sa) * Δ sa) from Finset.sum_congr rfl
                fun sa _ ↦ by rw [← mul_assoc, ← sq, Real.sq_sqrt ENNReal.toReal_nonneg]]
              exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq (by rw [h1, one_mul])
            have hden_eq : R.toReal * denSq = ∑ sa : S × A, R.toReal *
                (((μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩) sa / 2 +
                  (μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩) sa / 2)).toReal * (Δ sa) ^ 2 := by
              dsimp only [denSq]; rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun sa _ ↦ by rw [mix_toReal_eq]; ring
            refine hcs1.trans (hden_eq ▸ Finset.sum_le_sum fun sa _ ↦ ?_)
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
            exact (mul_le_mul_of_nonneg_right (hd_le sa) (sq_nonneg _)).trans_eq (by ring)
          exact if hnum : num ≤ 0 then by
            rw [ENNReal.ofReal_eq_zero.mpr hnum, ENNReal.zero_div]; exact bot_le
          else by
            have hnp := lt_of_not_ge hnum
            have hdenSq_pos : 0 < denSq := by
              by_contra h0; have hd0 := le_antisymm (not_lt.mp h0)
                (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
              rw [hd0, mul_zero] at hcs; nlinarith [sq_pos_of_pos hnp]
            have hdp := Real.sqrt_pos.mpr hdenSq_pos; rw [← ENNReal.ofReal_div_of_pos hdp]
            exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hdp).mpr
              (by rw [← Real.sqrt_mul hRt]; exact Real.le_sqrt_of_sq_le hcs))
      exact (pow_le_pow_left' hbd 2).trans_eq (by
        rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hRt,
          ENNReal.ofReal_toReal hR])
  · rw [transConc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH]; simp

/-- When the density-ratio concentrability bound is finite, `transConc` is bounded by its square
root (`unknown.tex`, line 61). -/
theorem transConc_le_sqrt_densityRatio {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H))
    (hbd : (⨆ (h : Fin H) (sa : S × A), fhVisitationPMF H PStar πTar h sa /
      ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)) ≠ ⊤) :
    transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≤ ENNReal.ofReal (Real.sqrt (⨆ (h : Fin H) (sa : S × A),
      fhVisitationPMF H PStar πTar h sa /
        ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)).toReal) := by
  have hsq := transConc_sq_le_densityRatio 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁
  have hne : transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≠ ⊤ := fun htop ↦
    hbd (top_le_iff.mp (by rwa [htop, sq, ENNReal.top_mul ENNReal.top_ne_zero] at hsq))
  have hreal := ENNReal.toReal_mono hbd hsq; rw [ENNReal.toReal_pow] at hreal
  rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hreal)

/-- `transConc` is bounded above by the density-ratio concentrability coefficient
(`unknown.tex`, line 61). -/
theorem transConc_le_densityRatio {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) :
    transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≤ ⨆ (h : Fin H) (sa : S × A),
      fhVisitationPMF H PStar πTar h sa /
        ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2) := by
  set R := ⨆ (h : Fin H) (sa : S × A), fhVisitationPMF H PStar πTar h sa /
    ((μ₀.map fun τ ↦ τ h) sa / 2 + (μ₁.map fun τ ↦ τ h) sa / 2)
  by_cases hH : 0 < H
  · by_cases hR : R = ⊤
    · rw [hR]; exact le_top
    · have h1R : 1 ≤ R.toReal := by
        simpa using ENNReal.toReal_mono hR (one_le_densityRatio PStar πTar μ₀ μ₁ hH)
      refine (transConc_le_sqrt_densityRatio 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ hR).trans ?_
      rw [← ENNReal.ofReal_toReal hR]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  · rw [transConc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH]; exact bot_le

/-! ### 5. Unknown-Transition Suboptimality Theorem and Non-Vacuity Witness -/

private lemma bddBelow_unknownObj {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (R : Set (Traj S A H → ℝ)) (PSet : Set (FhTransition S A)) {rMax : ℝ}
    (hbound : ∀ r ∈ R, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (μRef : PMF (Traj S A H))
    (π : FhHistoryPolicy S A) : BddBelow (Set.range fun rp : R ×ˢ PSet ↦
      fhTrajValue H rp.1.1 rp.1.2 π - expReward μRef rp.1.1) := ⟨-rMax, by
  rintro _ ⟨rp, rfl⟩
  have h1 := fhTrajValue_nonneg H (fun τ ↦ (hbound rp.1.1 rp.2.1 τ).1) rp.1.2 π
  have h2 : expReward μRef rp.1.1 ≤ rMax := (expReward_def μRef rp.1.1 ▸ Finset.sum_le_sum
    fun τ _ ↦ mul_le_mul_of_nonneg_left (hbound rp.1.1 rp.2.1 τ).2 ENNReal.toReal_nonneg)
    |>.trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
  linarith⟩

private lemma log_mul_div_pos (a : ℝ) (ha : 1 < a) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : 0 < Real.log (a * (M : ℝ) / δ) :=
  Real.log_pos (lt_of_lt_of_le ha ((le_div_iff₀ hδ).mpr (by
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; nlinarith)))

private lemma thm_unknown_of_zeta_ge {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (𝒢P₀ : Set (PMF S))
    (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) {rMax cMin δ ζ ζ₀ : ℝ}
    {ζ_step : Fin (H - 1) → ℝ} {ζ_P : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hP₀ : PStar.init ∈ 𝒢P₀) (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k)
    (hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤)
    (hCP : transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≠ ⊤) (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ)
    (hfin_r : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤)
    (hζ : Real.log (3 * Real.exp 1 *
      ((condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ)
    (hζ₀ : Real.log (6 * Real.exp 2 * (H : ℝ) *
      ((condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ₀)
    (hζ_step : ∀ k : Fin (H - 1), Real.log (6 * Real.exp 2 * (H : ℝ) *
      ((condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ_step k)
    (hζ₀P : ζ₀ ≤ ζ_P) (hζ_stepP : ∀ k : Fin (H - 1), ζ_step k ≤ ζ_P) :
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ (rHat : Traj S A H → ℝ) (ρHat : PMF S)
          (PhHat : Fin (H - 1) → S → A → PMF S) (hpi : FhHistoryPolicy S A),
        IsRewardMLE Φ hΦ 𝒢r D rHat → IsInitMLE hH 𝒢P₀ D ρHat →
        (∀ k : Fin (H - 1), IsStepMLE k (𝒢Ph k) D (PhHat k)) →
        IsFreehandUnknownPolicy μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ)
          (transitionConfSet H (initConfSet hH 𝒢P₀ D ρHat ζ₀)
            (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k))) hpi →
        fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
          Real.sqrt (6 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
            (1 / cMin) ^ 2 * ζ / (N : ℝ)) + (H : ℝ) * rMax *
            (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal * Real.sqrt (12 * ζ_P / (N : ℝ)) := by
  have hδ' : 0 < 2 * δ / 3 := by positivity
  have h46 : ∀ x : ℝ, 4 * Real.exp 2 * (H : ℝ) * x / (2 * δ / 3) =
      6 * Real.exp 2 * (H : ℝ) * x / δ := fun _ ↦ by ring
  obtain ⟨E₁, hE₁, _, hPE₁, hω₁⟩ := lem_mle_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ' hfin_r
  obtain ⟨E₂, hE₂, _, hPE₂, hω₂⟩ := lem_tv_repaired μ₀ μ₁ Φ hΦ 𝒢r rStar hN hδ' hfin_r
  obtain ⟨E₃, hE₃, _, hPE₃, hω₃⟩ := lem_system_of_zeta_ge μ₀ μ₁ PStar hμ₀ hμ₁ Φ hΦ rStar
    𝒢P₀ 𝒢Ph hP₀ hPh hH hN hδ' hfin₀ hfin_step (ζ₀ := ζ₀) (ζ_step := ζ_step)
    (by simpa only [h46] using hζ₀) (fun k ↦ by simpa only [h46] using hζ_step k)
  rw [show (2 * δ / 3) / 2 = δ / 3 by ring] at hPE₁ hPE₂ hPE₃
  have hE_meas : MeasurableSet (E₁ ∩ E₂ ∩ E₃) := (hE₁.inter hE₂).inter hE₃
  have hcompl : trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N (E₁ ∩ E₂ ∩ E₃)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_inter, Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
      (compl_le_of_one_sub hE₁ hPE₁) (compl_le_of_one_sub hE₂ hPE₂)))
      (compl_le_of_one_sub hE₃ hPE₃)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine ⟨E₁ ∩ E₂ ∩ E₃, hE_meas, (one_sub_compl_le_sys hE_meas hδ hcompl).1,
    fun D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh ↦ ?_⟩
  obtain ⟨hposStar, hlog, _⟩ := hω₁ D hD.1.1; obtain ⟨_, htv⟩ := hω₂ D hD.1.2
  obtain ⟨hinit_ω, hstep_ω⟩ := hω₃ D hD.2
  have hζ_r : Real.log (2 * Real.exp 1 * ((condBracketingNumber (prefClass Φ hΦ 𝒢r)
      (1 / (N : ℝ))).toNat : ℝ) / (2 * δ / 3)) ≤ ζ := by
    rwa [show ∀ x : ℝ, 2 * Real.exp 1 * x / (2 * δ / 3) = 3 * Real.exp 1 * x / δ from
      fun _ ↦ by ring]
  let R := rewardConfSet Φ hΦ 𝒢r D rHat ζ
  let PSet := transitionConfSet H (initConfSet hH 𝒢P₀ D ρHat ζ₀)
    (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k))
  have hrStar_R : rStar ∈ R := mem_rewardConfSet_of_mle_logLik hrStar hmle_r hposStar
    fun r hr hposr ↦ (hlog r hr hposr).trans hζ_r
  have hPStar_P : PStar ∈ PSet := mem_transitionConfSet_iff.mpr
    ⟨(hinit_ω ρHat hmle₀).1, fun k ↦ (hstep_ω k (PhHat k) (hmle_s k)).1⟩
  have : Nonempty ↑(R ×ˢ PSet) := ⟨⟨(rStar, PStar), Set.mk_mem_prod hrStar_R hPStar_P⟩⟩
  have h_le := ciInf_le (bddBelow_unknownObj R PSet
    (fun r hr τ ↦ hbound r (mem_rewardConfSet_iff.mp hr).1 τ) μRef hpi)
    ⟨(rStar, PStar), Set.mk_mem_prod hrStar_R hPStar_P⟩
  have h_fh := (isFreehandUnknownPolicy_iff μRef R PSet hpi).mp hfh πTar
  have h_inf : (fhTrajValue H rStar PStar πTar - expReward μRef rStar) -
      (Real.sqrt (6 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
        (1 / cMin) ^ 2 * ζ / (N : ℝ)) + (H : ℝ) * rMax *
        (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal * Real.sqrt (12 * ζ_P / (N : ℝ))) ≤
      ⨅ rp : R ×ˢ PSet, fhTrajValue H rp.1.1 rp.1.2 πTar - expReward μRef rp.1.1 :=
    le_ciInf fun rp ↦ by
      have hr_𝒢 : rp.1.1 ∈ 𝒢r := (mem_rewardConfSet_iff.mp rp.2.1).1
      obtain ⟨hposr, hlik⟩ := pos_and_logLik_of_mem_rewardConfSet rp.2.1 hrStar hmle_r hposStar
      have htv_bd : ∑ τ₀, ∑ τ₁, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal * (∑ b : Bool,
          |(prefPMF Φ hΦ rp.1.1 τ₀ τ₁ b).toReal - (prefPMF Φ hΦ rStar τ₀ τ₁ b).toReal|) ^ 2 ≤
          (24 / (N : ℝ)) * ζ := by
        linarith [htv rp.1.1 hr_𝒢 hposr,
          mul_le_mul_of_nonneg_left hlik (by positivity : 0 ≤ (8 : ℝ) / (N : ℝ)),
          mul_le_mul_of_nonneg_left hζ_r (by positivity : 0 ≤ (16 : ℝ) / (N : ℝ)),
          show (8 / (N : ℝ)) * ζ + (16 / (N : ℝ)) * ζ = (24 / (N : ℝ)) * ζ by ring]
      have hsq : ∑ τ₀, ∑ τ₁, (μ₀ τ₀).toReal * (μ₁ τ₁).toReal *
          (rStar τ₀ - rStar τ₁ - rp.1.1 τ₀ + rp.1.1 τ₁) ^ 2 ≤ 6 * (1 / cMin) ^ 2 * ζ / (N : ℝ) :=
        ((sq_diff_reward_le_of_tv μ₀ μ₁ Φ hΦ hcMin (hbound rStar hrStar) (hbound rp.1.1 hr_𝒢)
          hdiff hderiv).trans (mul_le_mul_of_nonneg_left htv_bd (by positivity))).trans_eq
          (by ring)
      have hdiff_eq : (fhTrajValue H rStar PStar πTar - expReward μRef rStar) -
          (fhTrajValue H rp.1.1 PStar πTar - expReward μRef rp.1.1) = ∑ τ₀, ∑ τ₁,
          ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
            (rStar τ₀ - rStar τ₁ - rp.1.1 τ₀ + rp.1.1 τ₁) := by
        have h1 : fhTrajValue H rStar PStar πTar - fhTrajValue H rp.1.1 PStar πTar =
            ∑ τ₀, (fhTrajPMF H PStar πTar τ₀).toReal * (rStar τ₀ - rp.1.1 τ₀) := by
          rw [fhTrajValue_sub, fhTrajValue_def]
        have h2 : expReward μRef rStar - expReward μRef rp.1.1 =
            ∑ τ₁, (μRef τ₁).toReal * (rStar τ₁ - rp.1.1 τ₁) := by
          simp_rw [expReward_def, ← Finset.sum_sub_distrib, ← mul_sub]
        simp_rw [show ∀ τ₀ τ₁, ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
          (rStar τ₀ - rStar τ₁ - rp.1.1 τ₀ + rp.1.1 τ₁) = ((fhTrajPMF H PStar πTar τ₀).toReal *
          (rStar τ₀ - rp.1.1 τ₀)) * (μRef τ₁).toReal - (fhTrajPMF H PStar πTar τ₀).toReal *
          ((μRef τ₁).toReal * (rStar τ₁ - rp.1.1 τ₁)) from fun _ _ ↦ by ring,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, mul_one, one_mul, ← h1, ← h2]; ring
      have hr_bd : (fhTrajValue H rStar PStar πTar - expReward μRef rStar) -
          (fhTrajValue H rp.1.1 PStar πTar - expReward μRef rp.1.1) ≤
          Real.sqrt (6 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
            (1 / cMin) ^ 2 * ζ / (N : ℝ)) := by
        rw [hdiff_eq]; refine (real_le_toReal_mul_sqrt_of_ennreal_div_le hCr
          (by rw [rewardConc_def]; exact le_iSup_of_le ⟨rp.1.1, hr_𝒢⟩ le_rfl) hsq).trans_eq ?_
        conv_lhs => rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← Real.sqrt_mul (sq_nonneg _)]
        congr 1; ring
      have hp_bd := (lem_performance_repaired μ₀ μ₁ PStar πTar 𝒢P₀ 𝒢Ph hH hN hCP
        (hbound rp.1.1 hr_𝒢) hζ₀P hζ_stepP rp.2.2
        (hinit_ω ρHat hmle₀).2 (fun k ↦ (hstep_ω k (PhHat k) (hmle_s k)).2)).1
      linarith
  dsimp only at h_le h_fh; linarith

private lemma unknown_toNat_pos {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {𝒢r : Set (Traj S A H → ℝ)} {rStar : Traj S A H → ℝ}
    {𝒢P₀ : Set (PMF S)} {P₀ : PMF S} {𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)}
    {Pstep : ℕ → S → A → PMF S} (hrStar : rStar ∈ 𝒢r) (hP₀ : P₀ ∈ 𝒢P₀)
    (hPh : ∀ k : Fin (H - 1), Pstep k.1 ∈ 𝒢Ph k)
    (hfin_r : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤) :
    0 < (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat ∧
      0 < (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat ∧
      ∀ k : Fin (H - 1),
        0 < (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat :=
  ⟨toNat_cbn_pos hfin_r ⟨_, (mem_prefClass_iff Φ hΦ 𝒢r _).mpr ⟨rStar, hrStar, rfl⟩⟩,
   toNat_cbn_pos hfin₀ ⟨_, (mem_initClass_iff 𝒢P₀ _).mpr ⟨_, hP₀, rfl⟩⟩,
   fun k ↦ toNat_cbn_pos (hfin_step k) ⟨_, (mem_transClass_iff (𝒢Ph k) _).mpr ⟨_, hPh k, rfl⟩⟩⟩

private lemma unknown_slacks_pos {H N_G N_P₀ N_P : ℕ} (hH : 0 < H) (hNG : 0 < N_G)
    (hNP₀ : 0 < N_P₀) (hNP_le : N_P₀ ≤ N_P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < Real.log (3 * Real.exp 1 * (N_G : ℝ) / δ) ∧
      0 < Real.log (6 * Real.exp 2 * (H : ℝ) * (N_P : ℝ) / δ) := by
  refine ⟨log_mul_div_pos (3 * Real.exp 1)
      (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]) hNG hδ hδ1, ?_⟩
  simpa [Nat.cast_mul, mul_assoc] using log_mul_div_pos (6 * Real.exp 2)
    (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)])
    (Nat.mul_pos hH (lt_of_lt_of_le hNP₀ hNP_le)) hδ hδ1

/-- Maximum transition bracketing number `N_P = max (N_{P_0}, max_k N_{P_{k+1}})` at scale
`1 / N`. -/
def unknownMaxTransCover {S : Type u} {A : Type v} {H : ℕ} [Fintype S] (N : ℕ)
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) : ℕ :=
  max (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
    (Finset.univ.sup fun k : Fin (H - 1) ↦
      (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat)

/-- Definitional unfolding of `unknownMaxTransCover`. -/
lemma unknownMaxTransCover_def {S : Type u} {A : Type v} {H : ℕ} [Fintype S] (N : ℕ)
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) :
    unknownMaxTransCover N 𝒢P₀ 𝒢Ph =
      max (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
        (Finset.univ.sup fun k : Fin (H - 1) ↦
          (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat) := by
  rw [unknownMaxTransCover]

/-- **Theorem `thm:unknown` (`unknown.tex`, lines 83–92, repaired log offsets)**:
with probability at least `1 - δ`, the `FREEHAND-transition` policy `hpi` satisfies the combined
reward and transition suboptimality bound with slacks `ζ = log (3 * exp 1 * N_G / δ)` and
`ζ_{P_h} = log (6 * exp 2 * H * N_{P_h} / δ)`. Uses standard Lean axioms only. -/
theorem thm_unknown_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (𝒢P₀ : Set (PMF S))
    (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hP₀ : PStar.init ∈ 𝒢P₀) (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k)
    (hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤)
    (hCP : transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≠ ⊤) (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hfin_r : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (3 * Real.exp 1 * (N_G : ℝ) / δ)
    let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
    let ζ₀ := Real.log (6 * Real.exp 2 * (H : ℝ) * (N_P₀ : ℝ) / δ)
    let N_step := fun k : Fin (H - 1) ↦
      (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat
    let ζ_step := fun k : Fin (H - 1) ↦ Real.log (6 * Real.exp 2 * (H : ℝ) * (N_step k : ℝ) / δ)
    let N_P := unknownMaxTransCover N 𝒢P₀ 𝒢Ph
    let ζ_P := Real.log (6 * Real.exp 2 * (H : ℝ) * (N_P : ℝ) / δ)
    let κ := 1 / cMin
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ (rHat : Traj S A H → ℝ) (ρHat : PMF S)
          (PhHat : Fin (H - 1) → S → A → PMF S) (hpi : FhHistoryPolicy S A),
        IsRewardMLE Φ hΦ 𝒢r D rHat → IsInitMLE hH 𝒢P₀ D ρHat →
        (∀ k : Fin (H - 1), IsStepMLE k (𝒢Ph k) D (PhHat k)) →
        IsFreehandUnknownPolicy μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ)
          (transitionConfSet H (initConfSet hH 𝒢P₀ D ρHat ζ₀)
            (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k))) hpi →
        fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
          4 * κ * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal * Real.sqrt (ζ / (N : ℝ)) +
          4 * (H : ℝ) * rMax * (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
            Real.sqrt (ζ_P / (N : ℝ)) := by
  intro N_G ζ N_P₀ ζ₀ N_step ζ_step N_P ζ_P κ
  obtain ⟨hNG_pos, hNP₀_pos, hNs_pos⟩ :=
    unknown_toNat_pos Φ hΦ hrStar hP₀ hPh hfin_r hfin₀ hfin_step
  have hNP₀ : N_P₀ ≤ N_P := by dsimp [N_P]; rw [unknownMaxTransCover_def]; exact le_max_left _ _
  have hζ₀P : ζ₀ ≤ ζ_P := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNP₀) (by positivity)) hδ.le)
  have hζ_stepP : ∀ k, ζ_step k ≤ ζ_P := fun k ↦ Real.log_le_log (by have := hNs_pos k; positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((Finset.le_sup (Finset.mem_univ k)).trans
        (by dsimp [N_P]; rw [unknownMaxTransCover_def]; exact le_max_right _ _)))
      (by positivity)) hδ.le)
  obtain ⟨E, hE, hP, hω⟩ := thm_unknown_of_zeta_ge μ₀ μ₁ μRef PStar hμ₀ hμ₁ πTar Φ hΦ 𝒢r rStar
    𝒢P₀ 𝒢Ph hrStar hbound hdiff hcMin hderiv hP₀ hPh hCr hCP hH hN hδ hfin_r hfin₀ hfin_step
    le_rfl le_rfl (fun _ ↦ le_rfl) hζ₀P hζ_stepP
  obtain ⟨hζp, hζPp⟩ := unknown_slacks_pos hH hNG_pos hNP₀_pos hNP₀ hδ hδ1
  obtain ⟨τ₀, _⟩ := (fhTrajPMF H PStar πTar).support_nonempty
  have hrMax : 0 ≤ rMax := (hbound rStar hrStar τ₀).1.trans (hbound rStar hrStar τ₀).2
  refine ⟨E, hE, hP, fun D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh ↦ ?_⟩
  have hbd1 : Real.sqrt (6 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
      (1 / cMin) ^ 2 * ζ / (N : ℝ)) ≤
      4 * κ * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal * Real.sqrt (ζ / (N : ℝ)) :=
    (le_of_eq (congrArg Real.sqrt (by ring))).trans ((sqrt_mul_le_four (c := 6) (by norm_num)
      (mul_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hcMin.le)) hζp.le
      (Nat.cast_pos.mpr hN)).trans_eq (by dsimp [κ]; ring))
  have hbd2 : (H : ℝ) * rMax * (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
      Real.sqrt (12 * ζ_P / (N : ℝ)) ≤ 4 * (H : ℝ) * rMax *
      (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal * Real.sqrt (ζ_P / (N : ℝ)) :=
    (mul_le_mul_of_nonneg_left (sqrt_twelve_div_le_four hζPp.le (Nat.cast_pos.mpr hN))
      (by positivity)).trans_eq (by ring)
  linarith [hω D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh]

/-- **`ℝ≥0∞` form of `thm:unknown` (`unknown.tex`, lines 83–92)** without assuming
`rewardConc ≠ ⊤` or `transConc ≠ ⊤`. Uses standard Lean axioms only. -/
theorem thm_unknown_repaired_ennreal {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (𝒢P₀ : Set (PMF S))
    (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hP₀ : PStar.init ∈ 𝒢P₀) (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k) (hH : 0 < H)
    (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfin_r : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := Real.log (3 * Real.exp 1 * (N_G : ℝ) / δ)
    let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
    let ζ₀ := Real.log (6 * Real.exp 2 * (H : ℝ) * (N_P₀ : ℝ) / δ)
    let N_step := fun k : Fin (H - 1) ↦
      (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat
    let ζ_step := fun k : Fin (H - 1) ↦ Real.log (6 * Real.exp 2 * (H : ℝ) * (N_step k : ℝ) / δ)
    let N_P := unknownMaxTransCover N 𝒢P₀ 𝒢Ph
    let ζ_P := Real.log (6 * Real.exp 2 * (H : ℝ) * (N_P : ℝ) / δ)
    let κ := 1 / cMin
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ rHat ρHat (PhHat : Fin (H - 1) → S → A → PMF S) hpi,
        IsRewardMLE Φ hΦ 𝒢r D rHat → IsInitMLE hH 𝒢P₀ D ρHat →
        (∀ k : Fin (H - 1), IsStepMLE k (𝒢Ph k) D (PhHat k)) →
        IsFreehandUnknownPolicy μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ) (transitionConfSet H
          (initConfSet hH 𝒢P₀ D ρHat ζ₀) (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k)))
          hpi →
        ENNReal.ofReal (fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi) ≤
          ENNReal.ofReal (4 * κ) * rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ *
            ENNReal.ofReal (Real.sqrt (ζ / (N : ℝ))) +
          ENNReal.ofReal (4 * (H : ℝ) * rMax) * transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ *
            ENNReal.ofReal (Real.sqrt (ζ_P / (N : ℝ))) := by
  intro N_G ζ N_P₀ ζ₀ N_step ζ_step N_P ζ_P κ
  by_cases hrMax : rMax ≤ 0
  · refine ⟨Set.univ, MeasurableSet.univ,
      by rw [Measure.real, measure_univ, ENNReal.toReal_one]; linarith,
      fun _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    have hr0 : ∀ τ, rStar τ = 0 :=
      fun τ ↦ le_antisymm ((hbound rStar hrStar τ).2.trans hrMax) (hbound rStar hrStar τ).1
    simp [fhTrajValue_def, hr0]
  · have hrMax_p : 0 < rMax := lt_of_not_ge hrMax
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    obtain ⟨hNG_pos, hNP₀_pos, _⟩ :=
      unknown_toNat_pos Φ hΦ hrStar hP₀ hPh hfin_r hfin₀ hfin_step
    obtain ⟨hζp, hζPp⟩ := unknown_slacks_pos (N_P := N_P) hH hNG_pos hNP₀_pos
      (by dsimp [N_P]; rw [unknownMaxTransCover_def]; exact le_max_left _ _) hδ hδ1
    by_cases htop : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ = ⊤ ∨
        transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ = ⊤
    · refine ⟨Set.univ, MeasurableSet.univ,
        by rw [Measure.real, measure_univ, ENNReal.toReal_one]; linarith,
        fun _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
      rcases htop with hCr | hCP
      · rw [hCr, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (div_pos hζp hNp))).ne',
          top_add]; exact le_top
      · rw [hCP, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (div_pos hζPp hNp))).ne',
          add_top]; exact le_top
    · push Not at htop
      obtain ⟨E, hE, hP, hω⟩ := thm_unknown_repaired μ₀ μ₁ μRef PStar hμ₀ hμ₁ πTar Φ hΦ 𝒢r rStar
        𝒢P₀ 𝒢Ph hrStar hbound hdiff hcMin hderiv hP₀ hPh htop.1 htop.2 hH hN hδ hδ1 hfin_r hfin₀
        hfin_step
      refine ⟨E, hE, hP, fun D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh ↦ ?_⟩
      refine (ENNReal.ofReal_le_ofReal
        (hω D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1 <;> rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (by tauto)]

/-- **Verbatim `unknown.tex:83–92` specialization for `δ ∈ (0, 1 / 2]`**:
using slacks `ζ = 6 * log (N_G / δ)` and `ζ_{P_h} = 7 * log (H * N_{P_h} / δ)`, recovers
`√(84 * C_r^2 * κ^2 * log (N_G / δ) / N) + H * rMax * √(84 * C_P^2 * log (H * N_P / δ) / N)`.
Uses standard Lean axioms only. -/
theorem thm_unknown_of_le_half {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ μRef : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (πTar : FhHistoryPolicy S A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ) (𝒢P₀ : Set (PMF S))
    (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) {rMax cMin δ : ℝ} (hrStar : rStar ∈ 𝒢r)
    (hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) rMax) (hdiff : Differentiable ℝ Φ)
    (hcMin : 0 < cMin) (hderiv : ∀ x ∈ Set.Icc (-rMax) rMax, cMin ≤ deriv Φ x)
    (hP₀ : PStar.init ∈ 𝒢P₀) (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k)
    (hCr : rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤)
    (hCP : transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≠ ⊤) (hH : 0 < H) (hN : 0 < N) (hδ : 0 < δ)
    (hδ_half : δ ≤ 1 / 2) (hfin_r : condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ)) ≠ ⊤)
    (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_G := (condBracketingNumber (prefClass Φ hΦ 𝒢r) (1 / (N : ℝ))).toNat
    let ζ := 6 * Real.log ((N_G : ℝ) / δ)
    let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
    let ζ₀ := 7 * Real.log ((H : ℝ) * (N_P₀ : ℝ) / δ)
    let N_step := fun k : Fin (H - 1) ↦
      (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat
    let ζ_step := fun k : Fin (H - 1) ↦ 7 * Real.log ((H : ℝ) * (N_step k : ℝ) / δ)
    let N_P := unknownMaxTransCover N 𝒢P₀ 𝒢Ph
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      1 - δ ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E ∧
      ∀ D ∈ E, ∀ (rHat : Traj S A H → ℝ) (ρHat : PMF S)
          (PhHat : Fin (H - 1) → S → A → PMF S) (hpi : FhHistoryPolicy S A),
        IsRewardMLE Φ hΦ 𝒢r D rHat → IsInitMLE hH 𝒢P₀ D ρHat →
        (∀ k : Fin (H - 1), IsStepMLE k (𝒢Ph k) D (PhHat k)) →
        IsFreehandUnknownPolicy μRef (rewardConfSet Φ hΦ 𝒢r D rHat ζ)
          (transitionConfSet H (initConfSet hH 𝒢P₀ D ρHat ζ₀)
            (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k))) hpi →
        fhTrajValue H rStar PStar πTar - fhTrajValue H rStar PStar hpi ≤
          Real.sqrt (84 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
            (1 / cMin) ^ 2 * Real.log ((N_G : ℝ) / δ) / (N : ℝ)) +
          (H : ℝ) * rMax * Real.sqrt (84 * (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal ^ 2 *
            Real.log ((H : ℝ) * (N_P : ℝ) / δ) / (N : ℝ)) := by
  intro N_G ζ N_P₀ ζ₀ N_step ζ_step N_P
  let ζ_P := 7 * Real.log ((H : ℝ) * (N_P : ℝ) / δ)
  obtain ⟨hNG_pos, hNP₀_pos, hNs_pos⟩ :=
    unknown_toNat_pos Φ hΦ hrStar hP₀ hPh hfin_r hfin₀ hfin_step
  have h3exp : 3 * Real.exp 1 < (2 : ℝ) ^ (5 : ℕ) := by linarith [Real.exp_one_lt_d9]
  have h6exp : 6 * Real.exp 2 < (2 : ℝ) ^ (6 : ℕ) := by
    have he := Real.exp_one_lt_d9
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hζ : Real.log (3 * Real.exp 1 * ((condBracketingNumber (prefClass Φ hΦ 𝒢r)
      (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ := by
    simpa [ζ, N_G, Nat.cast_add, Nat.cast_one, show (5 : ℝ) + 1 = 6 by norm_num] using
      log_const_mul_le_mul_log (3 * Real.exp 1) 5 (by positivity) h3exp hNG_pos hδ hδ_half
  have hζ₀ : Real.log (6 * Real.exp 2 * (H : ℝ) * (N_P₀ : ℝ) / δ) ≤ ζ₀ := by
    simpa [ζ₀, N_P₀, Nat.cast_mul, mul_assoc] using log_const_mul_le_mul_log (6 * Real.exp 2) 6
      (by positivity) h6exp (Nat.mul_pos hH hNP₀_pos) hδ hδ_half
  have hζ_s : ∀ k, Real.log (6 * Real.exp 2 * (H : ℝ) * (N_step k : ℝ) / δ) ≤ ζ_step k := by
    intro k; simpa [ζ_step, N_step, Nat.cast_mul, mul_assoc] using log_const_mul_le_mul_log
      (6 * Real.exp 2) 6 (by positivity) h6exp (Nat.mul_pos hH (hNs_pos k)) hδ hδ_half
  have hζ₀P : ζ₀ ≤ ζ_P := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (by dsimp [N_P]; rw [unknownMaxTransCover_def]; exact le_max_left _ _))
      (by positivity)) hδ.le)) (by norm_num)
  have hζ_sP : ∀ k, ζ_step k ≤ ζ_P := fun k ↦ mul_le_mul_of_nonneg_left (Real.log_le_log
    (by have := hNs_pos k; positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Finset.le_sup (Finset.mem_univ k)).trans
        (by dsimp [N_P]; rw [unknownMaxTransCover_def]; exact le_max_right _ _)))
      (by positivity)) hδ.le)) (by norm_num)
  obtain ⟨E, hE, hP, hω⟩ := thm_unknown_of_zeta_ge μ₀ μ₁ μRef PStar hμ₀ hμ₁ πTar Φ hΦ 𝒢r rStar
    𝒢P₀ 𝒢Ph hrStar hbound hdiff hcMin hderiv hP₀ hPh hCr hCP hH hN hδ hfin_r hfin₀ hfin_step
    hζ hζ₀ hζ_s hζ₀P hζ_sP
  obtain ⟨τ₀, _⟩ := (fhTrajPMF H PStar πTar).support_nonempty
  have hrMax : 0 ≤ rMax := (hbound rStar hrStar τ₀).1.trans (hbound rStar hrStar τ₀).2
  refine ⟨E, hE, hP, fun D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh ↦ ?_⟩
  have hNG1 : (1 : ℝ) ≤ N_G := Nat.one_le_cast.mpr hNG_pos
  have hl_nn : 0 ≤ Real.log ((N_G : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (hδ_half.trans (by linarith)))
  have ht1 : Real.sqrt (6 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 *
      (1 / cMin) ^ 2 * ζ / (N : ℝ)) ≤ Real.sqrt (84 * (rewardConc 𝒢r rStar PStar πTar μRef μ₀
        μ₁).toReal ^ 2 * (1 / cMin) ^ 2 * Real.log ((N_G : ℝ) / δ) / (N : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hnn : 0 ≤ (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ^ 2 * (1 / cMin) ^ 2 *
        Real.log ((N_G : ℝ) / δ) / (N : ℝ) := by positivity
    have hle := mul_le_mul_of_nonneg_right (by norm_num : (36 : ℝ) ≤ 84) hnn
    exact (le_of_eq (by dsimp [ζ]; ring)).trans (hle.trans_eq (by ring))
  have ht2 : (H : ℝ) * rMax * (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
      Real.sqrt (12 * ζ_P / (N : ℝ)) = (H : ℝ) * rMax * Real.sqrt (84 *
      (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal ^ 2 *
      Real.log ((H : ℝ) * (N_P : ℝ) / δ) / (N : ℝ)) := by
    rw [mul_assoc ((H : ℝ) * rMax)]; congr 1
    conv_lhs => rw [← Real.sqrt_sq (ENNReal.toReal_nonneg :
      0 ≤ (transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal), ← Real.sqrt_mul (sq_nonneg _)]
    exact congrArg Real.sqrt (by dsimp [ζ_P]; ring)
  linarith [hω D hD rHat ρHat PhHat hpi hmle_r hmle₀ hmle_s hfh]

private lemma condBracketingNumber_pair_ne_top {X : Type u} {Y : Type v} [Fintype Y]
    (p₁ p₂ : X → PMF Y) {ε : ℝ} (hε : 0 ≤ ε) :
    condBracketingNumber ({p₁, p₂} : Set (X → PMF Y)) ε ≠ ⊤ := by
  classical
  let mk : (X → PMF Y) → (X → Y → ℝ) × (X → Y → ℝ) :=
    fun p ↦ (fun x y ↦ (p x y).toReal, fun x y ↦ (p x y).toReal)
  have hcov : IsCondBracketingCover ({p₁, p₂} : Set (X → PMF Y)) ε {mk p₁, mk p₂} := by
    rw [isCondBracketingCover_iff]; refine ⟨fun b hb ↦ ?_, fun p hp ↦ ?_⟩
    · have hbr : ∀ q : X → PMF Y, IsL1CondBracket ε (mk q).1 (mk q).2 := fun _ ↦
        (isL1CondBracket_iff _ _ _).mpr ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simpa [mk]⟩
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact hbr p₁
      · rw [Finset.mem_singleton.mp h]; exact hbr p₂
    · rcases hp with rfl | h
      · exact ⟨mk p, by simp, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
      · rw [Set.mem_singleton_iff.mp h]; exact ⟨mk p₂, by simp, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  exact ne_top_of_le_ne_top (by simp) (condBracketingNumber_le_card hcov)

private lemma sigmoid_deriv_ge_quarter (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    (1 / 16 : ℝ) ≤ deriv Real.sigmoid x := by
  have hexp := (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_lt Real.exp_one_lt_d9
  have hlo : (1 / 4 : ℝ) < Real.sigmoid (-(1 / 4 : ℝ)) := by
    rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith
  have hhi : Real.sigmoid (1 / 4 : ℝ) < 3 / 4 := by linarith [hlo, Real.sigmoid_neg (1 / 4 : ℝ)]
  rw [Real.deriv_sigmoid]
  nlinarith [hlo.le.trans (Real.sigmoid_monotone hx.1), (Real.sigmoid_monotone hx.2).trans hhi.le]

private lemma sum_pmf_pure_mul {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x : α, (PMF.pure a x).toReal * f x = f a := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private lemma withBot_le_add_coe (x : WithBot ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    x ≤ x + (ζ : WithBot ℝ) := by
  cases x with | bot => simp | coe a => exact WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hζ)

/-- Joint non-vacuity witness showing that all standing hypotheses of `thm_unknown_repaired`
hold simultaneously on a nontrivial horizon-2 MDP (`S = Bool, A = Bool, H = 2, N = 1, δ = 1/2`)
with `0 < rewardConc.toReal` and `0 < transConc.toReal`. Uses standard Lean axioms only. -/
theorem exists_freehand_unknown_nonvacuous_witness :
    ∃ (μ₀ μ₁ μRef : PMF (Traj Bool Bool 2)) (PStar : FhTransition Bool Bool)
      (πTar hpi : FhHistoryPolicy Bool Bool) (𝒢r : Set (Traj Bool Bool 2 → ℝ))
      (𝒢P₀ : Set (PMF Bool)) (𝒢Ph : Fin (2 - 1) → Set (Bool → Bool → PMF Bool))
      (rStar rHat : Traj Bool Bool 2 → ℝ) (ρHat : PMF Bool)
      (PhHat : Fin (2 - 1) → Bool → Bool → PMF Bool) (D : TrajDataset Bool Bool 2 1)
      (E : Set (TrajDataset Bool Bool 2 1)),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      let N_G := (condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ))).toNat
      let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ))).toNat
      let N_step := fun k : Fin (2 - 1) ↦
        (condBracketingNumber (transClass (𝒢Ph k)) (1 / (1 : ℝ))).toNat
      let N_P := max N_P₀ (Finset.univ.sup N_step)
      let ζ := Real.log (3 * Real.exp 1 * (N_G : ℝ) / (1 / 2))
      let ζ₀ := Real.log (6 * Real.exp 2 * (2 : ℝ) * (N_P₀ : ℝ) / (1 / 2))
      let ζ_step := fun k : Fin (2 - 1) ↦
        Real.log (6 * Real.exp 2 * (2 : ℝ) * (N_step k : ℝ) / (1 / 2))
      let ζ_P := Real.log (6 * Real.exp 2 * (2 : ℝ) * (N_P : ℝ) / (1 / 2))
      IsTransitionConsistent 2 PStar μ₀ ∧ IsTransitionConsistent 2 PStar μ₁ ∧
      rStar ∈ 𝒢r ∧ (∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
      PStar.init ∈ 𝒢P₀ ∧ (∀ k : Fin (2 - 1), PStar.step k.1 ∈ 𝒢Ph k) ∧
      condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ)) ≠ ⊤ ∧
      condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ)) ≠ ⊤ ∧
      (∀ k : Fin (2 - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (1 : ℝ)) ≠ ⊤) ∧
      rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ ≠ ⊤ ∧
      0 < (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal ∧
      transConc 2 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ ≠ ⊤ ∧
      0 < (transConc 2 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal ∧ MeasurableSet E ∧
      (1 - (1 / 2 : ℝ)) ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧ D ∈ E ∧
      IsRewardMLE Real.sigmoid hΦ 𝒢r D rHat ∧ IsInitMLE (by decide : 0 < 2) 𝒢P₀ D ρHat ∧
      (∀ k : Fin (2 - 1), IsStepMLE k (𝒢Ph k) D (PhHat k)) ∧
      IsFreehandUnknownPolicy μRef (rewardConfSet Real.sigmoid hΦ 𝒢r D rHat ζ)
        (transitionConfSet 2 (initConfSet (by decide : 0 < 2) 𝒢P₀ D ρHat ζ₀)
          (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k))) hpi ∧
      fhTrajValue 2 rStar PStar πTar - fhTrajValue 2 rStar PStar hpi ≤
        4 * (1 / (1 / 16 : ℝ)) * (rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁).toReal *
          Real.sqrt (ζ / 1) +
        4 * (2 : ℝ) * (1 / 4) * (transConc 2 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁).toReal *
          Real.sqrt (ζ_P / 1) := by
  classical
  let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  let PStar : FhTransition Bool Bool := ⟨PMF.pure false, fun _ _ a ↦ PMF.pure a⟩
  let π₀ : FhHistoryPolicy Bool Bool := fun _ _ ↦ PMF.pure false
  let π₁ : FhHistoryPolicy Bool Bool := fun _ _ ↦ PMF.pure true
  let τ₀ : Traj Bool Bool 2 := fun _ ↦ (false, false)
  let τ₁ : Traj Bool Bool 2 := fun i ↦ if i = 0 then (false, true) else (true, true)
  let μ₀ := fhTrajPMF 2 PStar π₀; let μ₁ := fhTrajPMF 2 PStar π₁
  have hcon₀ := fhTrajPMF_isTransitionConsistent 2 PStar π₀
  have hcon₁ := fhTrajPMF_isTransitionConsistent 2 PStar π₁
  have hμ₀_eq : μ₀ = PMF.pure τ₀ := by
    simp only [μ₀, fhTrajPMF_succ, fhPrefixPMF_succ, fhPrefixPMF_zero, PStar, π₀, PMF.pure_bind,
      PMF.pure_map]; exact congrArg PMF.pure (funext fun i ↦ by fin_cases i <;> rfl)
  have hμ₁_eq : μ₁ = PMF.pure τ₁ := by
    simp only [μ₁, fhTrajPMF_succ, fhPrefixPMF_succ, fhPrefixPMF_zero, PStar, π₁, PMF.pure_bind,
      PMF.pure_map]; exact congrArg PMF.pure (funext fun i ↦ by fin_cases i <;> rfl)
  let rZero : Traj Bool Bool 2 → ℝ := fun _ ↦ 0
  let rStar : Traj Bool Bool 2 → ℝ := fun τ ↦ if (τ 1).1 then 1 / 4 else 0
  let 𝒢r : Set (Traj Bool Bool 2 → ℝ) := {rZero, rStar}
  let 𝒢P₀ : Set (PMF Bool) := {PStar.init, PMF.pure true}
  let altStep : Bool → Bool → PMF Bool := fun _ _ ↦ PMF.pure false
  let 𝒢Ph : Fin 1 → Set (Bool → Bool → PMF Bool) := fun _ ↦ {PStar.step 0, altStep}
  have hrStar_mem : rStar ∈ 𝒢r := Or.inr rfl
  have hbound : ∀ r ∈ 𝒢r, ∀ τ, r τ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    rintro r (rfl | h) τ
    · exact ⟨le_rfl, by norm_num⟩
    · rw [Set.mem_singleton_iff.mp h]; dsimp [rStar]; split_ifs <;> norm_num
  have hfin_r : condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ)) ≠ ⊤ := by
    rw [prefClass_def, Set.image_pair]; exact condBracketingNumber_pair_ne_top _ _ (by norm_num)
  have hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ)) ≠ ⊤ := by
    rw [initClass_def, Set.image_pair]; exact condBracketingNumber_pair_ne_top _ _ (by norm_num)
  have hfin_s : ∀ k : Fin 1, condBracketingNumber (transClass (𝒢Ph k)) (1 / (1 : ℝ)) ≠ ⊤ :=
    fun k ↦ by rw [transClass_def, show 𝒢Ph k = {PStar.step 0, altStep} from rfl,
      Set.image_pair]; exact condBracketingNumber_pair_ne_top _ _ (by norm_num)
  have hCr_eq : rewardConc 𝒢r rStar PStar π₁ μ₀ μ₀ μ₁ = 1 := by
    rw [rewardConc_def, hμ₀_eq, hμ₁_eq, show fhTrajPMF 2 PStar π₁ = PMF.pure τ₁ from hμ₁_eq]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_pmf_pure_mul, Real.sqrt_sq_eq_abs]
    refine le_antisymm (iSup_le fun r ↦ ?_) (le_iSup_of_le ⟨rZero, Or.inl rfl⟩ ?_)
    · rcases r.2 with h | h <;> [rw [h]; rw [Set.mem_singleton_iff.mp h]] <;>
        simp [rStar, rZero, τ₀, τ₁]
    · simp only [rStar, rZero, τ₀, τ₁]; norm_num
      rw [ENNReal.div_self (by norm_num) ENNReal.ofReal_ne_top]
  have hCr_ne : rewardConc 𝒢r rStar PStar π₁ μ₀ μ₀ μ₁ ≠ ⊤ := by rw [hCr_eq]; simp
  have h1_CP : (1 : ℝ≥0∞) ≤ transConc 2 𝒢P₀ 𝒢Ph PStar π₁ μ₀ μ₁ := by
    rw [transConc_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    refine le_max_of_le_left (le_iSup_of_le ⟨PMF.pure true, Or.inr rfl⟩ ?_)
    have hs2 : ∑ s : Bool, |(PMF.pure true s).toReal - (PStar.init s).toReal| = 2 := by
      rw [Fintype.sum_bool]; norm_num [PStar, PMF.pure_apply]
    rw [hs2, Real.sqrt_sq (by norm_num), ENNReal.div_self (by norm_num) ENNReal.ofReal_ne_top]
  have hCP_le2 : transConc 2 𝒢P₀ 𝒢Ph PStar π₁ μ₀ μ₁ ≤ 2 := by
    refine (transConc_le_densityRatio 𝒢P₀ 𝒢Ph PStar π₁ μ₀ μ₁).trans (iSup₂_le fun h sa ↦ ?_)
    rw [fhVisitationPMF_def, show fhTrajPMF 2 PStar π₁ = μ₁ from rfl]
    by_cases hp : (μ₁.map fun τ ↦ τ h) sa = 0
    · simp [hp]
    · rw [ENNReal.div_le_iff (ne_of_gt (lt_of_lt_of_le (ENNReal.div_pos hp (by norm_num))
          le_add_self)) (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (PMF.apply_ne_top _ _)
          two_ne_zero, ENNReal.div_ne_top (PMF.apply_ne_top _ _) two_ne_zero⟩)]
      exact (ENNReal.mul_div_cancel' (by simp) (by norm_num)).symm.le.trans
        (mul_le_mul_of_nonneg_left le_add_self (by norm_num))
  have hCP_ne : transConc 2 𝒢P₀ 𝒢Ph PStar π₁ μ₀ μ₁ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hCP_le2
  have hCP_pos : 0 < (transConc 2 𝒢P₀ 𝒢Ph PStar π₁ μ₀ μ₁).toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.zero_ne_top hCP_ne).mpr
      (lt_of_lt_of_le zero_lt_one h1_CP)
  have hPh_mem : ∀ k : Fin 1, PStar.step k.1 ∈ 𝒢Ph k :=
    fun k ↦ by rw [Fin.eq_zero k]; exact Or.inl rfl
  obtain ⟨E, hE_meas, hE_prob, hω⟩ := thm_unknown_repaired (N := 1) μ₀ μ₁ μ₀ PStar hcon₀ hcon₁ π₁
    Real.sigmoid hΦ 𝒢r rStar 𝒢P₀ 𝒢Ph hrStar_mem hbound
    (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt) (by norm_num : (0 : ℝ) < 1 / 16)
    sigmoid_deriv_ge_quarter (Or.inl rfl) hPh_mem hCr_ne hCP_ne (by decide) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by simpa using hfin_r)
    (by simpa using hfin₀) (fun k ↦ by simpa using hfin_s k)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hω
  let Apair : Set (TrajDataset Bool Bool 2 1) := {D | (D 0).1 = (τ₀, τ₁)}
  have hAc0 : trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1 Apairᶜ = 0 := by
    let S₀ : Set ((Traj Bool Bool 2 × Traj Bool Bool 2) × Bool) := {z | z.1 ≠ (τ₀, τ₁)}
    rw [show Apairᶜ = (Function.eval (0 : Fin 1)) ⁻¹' S₀ from by ext D; simp [Apair, S₀],
      ← Measure.map_apply (measurable_pi_apply 0) (Set.to_countable S₀).measurableSet,
      trajDatasetMeasure_def, (measurePreserving_eval _ 0).map_eq, trajSamplePMF_def, hμ₀_eq,
      hμ₁_eq, PMF.pure_bind, PMF.pure_map, PMF.pure_bind, PMF.toMeasure_map_apply _ _ _
        (measurable_of_countable _) (Set.to_countable S₀).measurableSet,
      show (fun o : Bool ↦ ((τ₀, τ₁), o)) ⁻¹' S₀ = ∅ from by ext o; simp [S₀], measure_empty]
  obtain ⟨D, hDE, hDA⟩ : (E ∩ Apair).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by
    have hE0 : trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1 E = 0 := le_antisymm
      ((measure_mono fun D hD ↦ by
        by_contra hA; exact Set.notMem_empty D (he ▸ ⟨hD, not_not.mp hA⟩)).trans_eq hAc0) bot_le
    simp only [Measure.real, hE0, ENNReal.toReal_zero] at hE_prob; linarith
  let ρHat := PStar.init; let PhHat : Fin 1 → Bool → Bool → PMF Bool := fun _ ↦ PStar.step 0
  have hinit_D : ∀ p : Fin 1 × Fin 2,
      (if p.2 = 0 then (D p.1).1.1 ⟨0, by decide⟩ else (D p.1).1.2 ⟨0, by decide⟩).1 = false :=
    fun ⟨n, i⟩ ↦ by rw [Fin.eq_zero n]; fin_cases i <;> simp [Prod.ext_iff.mp hDA, τ₀, τ₁]
  have hinit_bot : initLogLik (by decide : 0 < 2) (PMF.pure true) D = ⊥ :=
    initLogLik_eq_bot fun h ↦ by have h0 := h (0, 0); rw [hinit_D (0, 0)] at h0; simp at h0
  have hmle₀ : IsInitMLE (by decide : 0 < 2) 𝒢P₀ D ρHat := (isInitMLE_iff _ _ _ _).mpr
    ⟨Or.inl rfl, fun ρ hρ ↦ hρ.elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ by rw [Set.mem_singleton_iff.mp h, hinit_bot]; exact bot_le⟩
  have hstep_pos : ∀ (k : Fin 1) (p : Fin 1 × Fin 2), let τ := if p.2 = 0 then (D p.1).1.1
      else (D p.1).1.2; 0 < (PStar.step 0 (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2
      (τ ⟨k.1 + 1, by omega⟩).1).toReal := fun k ⟨n, i⟩ ↦ by
    rw [Fin.eq_zero k, Fin.eq_zero n]; fin_cases i <;> simp [Prod.ext_iff.mp hDA, τ₀, τ₁, PStar]
  have hstep_bot : ∀ k : Fin 1, stepLogLik k altStep D = ⊥ := fun k ↦
    stepLogLik_eq_bot fun h ↦ by
      have h1 := h (0, 1); rw [Fin.eq_zero k] at h1
      dsimp only at h1; simp [Prod.ext_iff.mp hDA, τ₁, altStep] at h1
  have hmle_s : ∀ k : Fin 1, IsStepMLE k (𝒢Ph k) D (PhHat k) := fun k ↦
    (isStepMLE_iff _ _ _ _).mpr ⟨Or.inl rfl, fun Ph hPh ↦ hPh.elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ by rw [Set.mem_singleton_iff.mp h, hstep_bot k]; exact bot_le⟩
  obtain ⟨rHat, hrHat, hmax⟩ := ({rZero, rStar} : Finset (Traj Bool Bool 2 → ℝ))
    |>.exists_max_image (fun r ↦ rewardLogLik Real.sigmoid hΦ r D) ⟨rZero, by simp⟩
  have hmle_r : IsRewardMLE Real.sigmoid hΦ 𝒢r D rHat := (isRewardMLE_iff _ _ _ _ _).mpr
    ⟨by simpa [𝒢r] using hrHat, fun r hr ↦ hmax r (by simpa [𝒢r] using hr)⟩
  let N_G := (condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) (1 / (1 : ℝ))).toNat
  let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ))).toNat
  let N_step := fun k : Fin 1 ↦ (condBracketingNumber (transClass (𝒢Ph k)) (1 / (1 : ℝ))).toNat
  let ζ := Real.log (3 * Real.exp 1 * (N_G : ℝ) / (1 / 2))
  let ζ₀ := Real.log (6 * Real.exp 2 * (2 : ℝ) * (N_P₀ : ℝ) / (1 / 2))
  let ζ_step := fun k : Fin 1 ↦ Real.log (6 * Real.exp 2 * (2 : ℝ) * (N_step k : ℝ) / (1 / 2))
  let R := rewardConfSet Real.sigmoid hΦ 𝒢r D rHat ζ
  let PSet := transitionConfSet 2 (initConfSet (by decide : 0 < 2) 𝒢P₀ D ρHat ζ₀)
    (fun k ↦ stepConfSet k (𝒢Ph k) D (PhHat k) (ζ_step k))
  have hPSet_eq : ∀ P ∈ PSet, ∀ π, fhTrajPMF 2 P π = fhTrajPMF 2 PStar π := fun P hP π ↦ by
    obtain ⟨hPi, hPs⟩ := mem_transitionConfSet_iff.mp hP
    have hi : P.init = PStar.init := (mem_initConfSet_iff.mp hPi).1.elim id fun h ↦ by
      have hle := (mem_initConfSet_iff.mp hPi).2
      rw [Set.mem_singleton_iff.mp h, hinit_bot, WithBot.bot_add,
        initLogLik_eq_coe fun p ↦ by rw [hinit_D p]; simp [ρHat, PStar]] at hle
      exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
    have hs : P.step 0 = PStar.step 0 := (mem_stepConfSet_iff.mp (hPs 0)).1.elim id fun h ↦ by
      have hle := (mem_stepConfSet_iff.mp (hPs 0)).2
      rw [Set.mem_singleton_iff.mp h, hstep_bot 0, WithBot.bot_add,
        stepLogLik_eq_coe (hstep_pos 0)] at hle
      exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
    simp only [fhTrajPMF_succ, fhPrefixPMF_succ, fhPrefixPMF_zero, hi, hs]
  have he1 : 1 < 3 * Real.exp 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have he2 : 1 < 6 * Real.exp 2 * (2 : ℝ) := by
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
  have hNG_pos : 0 < N_G :=
    toNat_cbn_pos hfin_r ⟨_, (mem_prefClass_iff Real.sigmoid hΦ 𝒢r _).mpr ⟨rStar, hrStar_mem, rfl⟩⟩
  have hNP₀_pos : 0 < N_P₀ :=
    toNat_cbn_pos hfin₀ ⟨_, (mem_initClass_iff 𝒢P₀ _).mpr ⟨_, Or.inl rfl, rfl⟩⟩
  have hNs_pos : ∀ k, 0 < N_step k :=
    fun k ↦ toNat_cbn_pos (hfin_s k) ⟨_, (mem_transClass_iff (𝒢Ph k) _).mpr ⟨_, hPh_mem k, rfl⟩⟩
  have hrHat_mem : rHat ∈ R := mem_rewardConfSet_iff.mpr ⟨by simpa [𝒢r] using hrHat,
    withBot_le_add_coe _ (log_mul_div_pos _ he1 hNG_pos (by norm_num) (by norm_num)).le⟩
  have hPStar_mem : PStar ∈ PSet := mem_transitionConfSet_iff.mpr
    ⟨mem_initConfSet_iff.mpr ⟨Or.inl rfl, withBot_le_add_coe _
      (log_mul_div_pos _ he2 hNP₀_pos (by norm_num) (by norm_num)).le⟩,
    fun k ↦ mem_stepConfSet_iff.mpr ⟨hPh_mem k, by
      rw [show PhHat k = PStar.step k.1 by rw [Fin.eq_zero k]]
      exact withBot_le_add_coe _
        (log_mul_div_pos _ he2 (hNs_pos k) (by norm_num) (by norm_num)).le⟩⟩
  have hobj_r0 : ∀ π P, P ∈ PSet → fhTrajValue 2 rZero P π - expReward μ₀ rZero = 0 :=
    fun _ _ _ ↦ by simp [fhTrajValue_def, expReward_def, rZero]
  have hobj_rS_tar : ∀ P ∈ PSet, fhTrajValue 2 rStar P π₁ - expReward μ₀ rStar = 1 / 4 :=
    fun P hP ↦ by
      rw [fhTrajValue_def, hPSet_eq P hP π₁, show fhTrajPMF 2 PStar π₁ = PMF.pure τ₁ from hμ₁_eq,
        expReward_def, hμ₀_eq, sum_pmf_pure_mul, sum_pmf_pure_mul]; simp [rStar, τ₀, τ₁]
  have hobj_rS_le : ∀ π, fhTrajValue 2 rStar PStar π - expReward μ₀ rStar ≤ 1 / 4 := fun π ↦ by
    have he : expReward μ₀ rStar = 0 := by
      rw [expReward_def, hμ₀_eq, sum_pmf_pure_mul]; simp [rStar, τ₀]
    rw [he, sub_zero, fhTrajValue_def]
    exact (Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hbound rStar hrStar_mem τ).2
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
  have hfh : IsFreehandUnknownPolicy μ₀ R PSet π₁ := by
    rw [isFreehandUnknownPolicy_iff]; intro π
    have hbdd := bddBelow_unknownObj R PSet
      (fun r hr τ ↦ hbound r (mem_rewardConfSet_iff.mp hr).1 τ) μ₀ π
    by_cases hr0 : rZero ∈ R
    · have : Nonempty ↑(R ×ˢ PSet) := ⟨⟨(rZero, PStar), Set.mk_mem_prod hr0 hPStar_mem⟩⟩
      refine ((ciInf_le hbdd ⟨(rZero, PStar), Set.mk_mem_prod hr0 hPStar_mem⟩).trans_eq
        (hobj_r0 π PStar hPStar_mem)).trans (le_ciInf fun rp ↦ ?_)
      exact (mem_rewardConfSet_iff.mp rp.2.1).1.elim
        (fun h ↦ by rw [h, hobj_r0 π₁ rp.1.2 rp.2.2])
        fun h ↦ by rw [Set.mem_singleton_iff.mp h, hobj_rS_tar rp.1.2 rp.2.2]; norm_num
    · have hR_eq : ∀ r ∈ R, r = rStar := fun r hr ↦ (mem_rewardConfSet_iff.mp hr).1.elim
        (fun h ↦ absurd (h ▸ hr) hr0) Set.mem_singleton_iff.mp
      have : Nonempty ↑(R ×ˢ PSet) :=
        ⟨⟨(rStar, PStar), Set.mk_mem_prod (hR_eq rHat hrHat_mem ▸ hrHat_mem) hPStar_mem⟩⟩
      exact ((ciInf_le hbdd ⟨(rStar, PStar), Set.mk_mem_prod
        (hR_eq rHat hrHat_mem ▸ hrHat_mem) hPStar_mem⟩).trans (hobj_rS_le π)).trans
        (le_ciInf fun rp ↦ by rw [hR_eq rp.1.1 rp.2.1, hobj_rS_tar rp.1.2 rp.2.2])
  have hres := hω D hDE rHat ρHat PhHat π₁ hmle_r hmle₀ hmle_s hfh
  rw [unknownMaxTransCover_def] at hres; simp only [Nat.cast_one] at hres
  exact ⟨μ₀, μ₁, μ₀, PStar, π₁, π₁, 𝒢r, 𝒢P₀, 𝒢Ph, rStar, rHat, ρHat, PhHat, D, E,
    hcon₀, hcon₁, hrStar_mem, hbound, Or.inl rfl, hPh_mem, hfin_r, hfin₀, hfin_s, hCr_ne,
    by simp [hCr_eq], hCP_ne, hCP_pos, hE_meas, hE_prob, hDE, hmle_r, hmle₀, hmle_s, hfh, hres⟩

end Papers.arxiv_2305_14816

end
end
