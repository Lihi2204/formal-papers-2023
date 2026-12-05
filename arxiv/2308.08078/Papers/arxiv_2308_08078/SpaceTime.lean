module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08078.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Space-Time Banach Spaces for Kuramoto-Sivashinsky

This module constructs the zero-mean space-time Banach spaces
- `SpaceTimeYX n T m₁ m₂` ($\mathcal{Y}^{m_1} \cap \mathcal{X}^{m_2}$ on `[0, T]`)
- `SpaceTimePMX n T m₁ m₂` ($\mathcal{PM}^{m_1} \cap \mathcal{X}^{m_2}$ on `[0, T]`)
over `Fourier.PeriodicDist n ℂ`, valid uniformly for both finite horizon `T < ⊤` (Case B) and
infinite horizon `T = ⊤` (Case A), together with their `ofModeTraj` synthesis constructors.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Component Seminorms (`modeSup`, `normY`, `normPM`, `normX`) -/

/-- Supremum in time of `‖fourierCoeffDist (f t) k‖` over `t : NNReal`. -/
def modeSup {n : ℕ} (f : NNReal → PeriodicDist n ℂ) (k : Fin n → ℤ) : ℝ :=
  sSup (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖)

theorem modeSup_def {n : ℕ} (f : NNReal → PeriodicDist n ℂ) (k : Fin n → ℤ) :
    modeSup f k = sSup (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖) := by rfl

theorem modeSup_nonneg {n : ℕ} (f : NNReal → PeriodicDist n ℂ) (k : Fin n → ℤ) :
    0 ≤ modeSup f k :=
  Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _

theorem norm_fourierCoeff_le_modeSup {n : ℕ} {f : NNReal → PeriodicDist n ℂ} {k : Fin n → ℤ}
    (hbdd : BddAbove (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖)) (t : NNReal) :
    ‖fourierCoeffDist (f t) k‖ ≤ modeSup f k :=
  le_csSup hbdd ⟨t, rfl⟩

theorem modeSup_le {n : ℕ} {f : NNReal → PeriodicDist n ℂ} {k : Fin n → ℤ}
    {M : ℝ} (h : ∀ t : NNReal, ‖fourierCoeffDist (f t) k‖ ≤ M) :
    modeSup f k ≤ M :=
  csSup_le (range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ h t

theorem modeSup_le_iff {n : ℕ} {f : NNReal → PeriodicDist n ℂ} {k : Fin n → ℤ}
    (hbdd : BddAbove (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖)) {M : ℝ} :
    modeSup f k ≤ M ↔ ∀ t : NNReal, ‖fourierCoeffDist (f t) k‖ ≤ M :=
  ⟨fun h t ↦ (norm_fourierCoeff_le_modeSup hbdd t).trans h, modeSup_le⟩

theorem modeSup_zero {n : ℕ} (k : Fin n → ℤ) :
    modeSup (0 : NNReal → PeriodicDist n ℂ) k = 0 :=
  le_antisymm (modeSup_le fun _ ↦ by simp) (modeSup_nonneg _ _)

theorem modeSup_neg {n : ℕ} (f : NNReal → PeriodicDist n ℂ) (k : Fin n → ℤ) :
    modeSup (-f) k = modeSup f k := by
  simp [modeSup_def]

private theorem mul_sSup_range {ι : Type*} [Nonempty ι] {a : ℝ} (ha : 0 ≤ a) (g : ι → ℝ) :
    sSup (range fun i ↦ a * g i) = a * sSup (range g) := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : (fun i : ι ↦ (0 : ℝ) * g i) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
    rw [h0, zero_mul, range_const, csSup_singleton]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hbdd : BddAbove (range g)
    · have hbdd' : BddAbove (range fun i ↦ a * g i) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨a * M, by rintro _ ⟨i, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) ha⟩
      apply le_antisymm
      · exact csSup_le (range_nonempty _) fun _ ⟨i, hi⟩ ↦
          hi ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨i, rfl⟩) ha
      · rw [← le_div_iff₀' hapos]
        refine csSup_le (range_nonempty _) fun _ ⟨i, hi⟩ ↦ ?_
        rw [← hi, le_div_iff₀' hapos]
        exact le_csSup hbdd' ⟨i, rfl⟩
    · have hnbdd' : ¬ BddAbove (range fun i ↦ a * g i) := by
        intro ⟨M, hM⟩
        refine hbdd ⟨M / a, ?_⟩
        rintro _ ⟨i, rfl⟩
        rw [le_div_iff₀' hapos]
        exact hM ⟨i, rfl⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd', mul_zero]

theorem modeSup_smul {n : ℕ} (c : ℂ) (f : NNReal → PeriodicDist n ℂ) (k : Fin n → ℤ) :
    modeSup (c • f) k = ‖c‖ * modeSup f k := by
  rw [modeSup_def, modeSup_def]
  have h : (fun t : NNReal ↦ ‖fourierCoeffDist ((c • f) t) k‖) =
      fun t : NNReal ↦ ‖c‖ * ‖fourierCoeffDist (f t) k‖ := by
    ext t; simp [fourierCoeffDist_smul]
  rw [h]
  exact mul_sSup_range (norm_nonneg c) (fun t ↦ ‖fourierCoeffDist (f t) k‖)

theorem modeSup_add_le {n : ℕ} {f g : NNReal → PeriodicDist n ℂ} {k : Fin n → ℤ}
    (hf : BddAbove (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖))
    (hg : BddAbove (range fun t : NNReal ↦ ‖fourierCoeffDist (g t) k‖)) :
    modeSup (f + g) k ≤ modeSup f k + modeSup g k := by
  refine modeSup_le fun t ↦ ?_
  simp only [Pi.add_apply, fourierCoeffDist_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_fourierCoeff_le_modeSup hf t) (norm_fourierCoeff_le_modeSup hg t))

/-- The $\mathcal{Y}^m$ norm `∑'_k freqWeight m k * sup_t ‖f̂(t, k)‖`. -/
def normY {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : ℝ :=
  ∑' k : Fin n → ℤ, freqWeight m k * modeSup f k

theorem normY_def {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    normY m f = ∑' k : Fin n → ℤ, freqWeight m k * modeSup f k := by rfl

theorem normY_nonneg {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : 0 ≤ normY m f :=
  tsum_nonneg fun k ↦ mul_nonneg (freqWeight_nonneg m k) (modeSup_nonneg f k)

/-- The $\mathcal{PM}^m$ norm `sup_{t, k ≠ 0} |k|^m ‖f̂(t, k)‖`. -/
def normPM {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : ℝ :=
  sSup (range fun p : (Fin n → ℤ) × NNReal ↦
    if p.1 = 0 then 0 else ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖)

theorem normPM_def {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    normPM m f = sSup (range fun p : (Fin n → ℤ) × NNReal ↦
      if p.1 = 0 then 0 else ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖) := by rfl

theorem normPM_nonneg {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : 0 ≤ normPM m f :=
  Real.sSup_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp only; split_ifs <;> positivity

/-- The $\mathcal{X}^m$ seminorm `∑'_k freqWeight m k * ∫_{t ∈ (0, T)} ‖f̂(t, k)‖ dt`. -/
def normX {n : ℕ} (T : ℝ≥0∞) (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : ℝ :=
  ∑' k : Fin n → ℤ, freqWeight m k * ∫ t in timeIoo T, ‖fourierCoeffDist (f t.toNNReal) k‖

theorem normX_def {n : ℕ} (T : ℝ≥0∞) (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    normX T m f = ∑' k : Fin n → ℤ, freqWeight m k *
      ∫ t in timeIoo T, ‖fourierCoeffDist (f t.toNNReal) k‖ := by rfl

theorem normX_nonneg {n : ℕ} (T : ℝ≥0∞) (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    0 ≤ normX T m f :=
  tsum_nonneg fun k ↦ mul_nonneg (freqWeight_nonneg m k) (integral_nonneg fun _ ↦ norm_nonneg _)

/-! ### 2. Shared Membership Predicates -/

/-- Membership in $\mathcal{Y}^m$ on `[0, T]`. -/
def MemY {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : Prop :=
  (∀ k : Fin n → ℤ, BddAbove (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖)) ∧
    Summable fun k : Fin n → ℤ ↦ freqWeight m k * modeSup f k

/-- Membership in $\mathcal{PM}^m$ on `[0, T]`. -/
def MemPM {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : Prop :=
  BddAbove (range fun p : (Fin n → ℤ) × NNReal ↦
    if p.1 = 0 then 0 else ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖)

/-- Membership in $\mathcal{X}^m$ on `[0, T]`. -/
def MemX {n : ℕ} (T : ℝ≥0∞) (m : ℝ) (f : NNReal → PeriodicDist n ℂ) : Prop :=
  (∀ k : Fin n → ℤ,
      IntegrableOn (fun t : ℝ ↦ ‖fourierCoeffDist (f t.toNNReal) k‖) (timeIoo T) volume) ∧
    Summable fun k : Fin n → ℤ ↦
      freqWeight m k * ∫ t in timeIoo T, ‖fourierCoeffDist (f t.toNNReal) k‖

theorem memY_def {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    MemY m f ↔
      (∀ k : Fin n → ℤ, BddAbove (range fun t : NNReal ↦ ‖fourierCoeffDist (f t) k‖)) ∧
        Summable fun k : Fin n → ℤ ↦ freqWeight m k * modeSup f k := by rfl

theorem memPM_def {n : ℕ} (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    MemPM m f ↔
      BddAbove (range fun p : (Fin n → ℤ) × NNReal ↦
        if p.1 = 0 then 0 else ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖) := by rfl

theorem memX_def {n : ℕ} (T : ℝ≥0∞) (m : ℝ) (f : NNReal → PeriodicDist n ℂ) :
    MemX T m f ↔
      (∀ k : Fin n → ℤ,
          IntegrableOn (fun t : ℝ ↦ ‖fourierCoeffDist (f t.toNNReal) k‖) (timeIoo T) volume) ∧
        Summable fun k : Fin n → ℤ ↦
          freqWeight m k * ∫ t in timeIoo T, ‖fourierCoeffDist (f t.toNNReal) k‖ := by rfl

theorem MemY.zero {n : ℕ} (m : ℝ) : MemY m (0 : NNReal → PeriodicDist n ℂ) :=
  ⟨fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, by simp [modeSup_zero]⟩

theorem MemY.neg {n : ℕ} {m : ℝ} {f : NNReal → PeriodicDist n ℂ} (hf : MemY m f) :
    MemY m (-f) :=
  ⟨fun k ↦ by simpa using hf.1 k, by simpa [modeSup_neg] using hf.2⟩

theorem MemY.add {n : ℕ} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hf : MemY m f) (hg : MemY m g) : MemY m (f + g) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · refine ⟨modeSup f k + modeSup g k, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [Pi.add_apply, fourierCoeffDist_add]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_fourierCoeff_le_modeSup (hf.1 k) t)
        (norm_fourierCoeff_le_modeSup (hg.1 k) t))
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m k) (modeSup_nonneg _ k))
      (fun k ↦ ?_) (Summable.add hf.2 hg.2)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (modeSup_add_le (hf.1 k) (hg.1 k)) (freqWeight_nonneg m k)

theorem MemY.sub {n : ℕ} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hf : MemY m f) (hg : MemY m g) : MemY m (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem MemY.smul {n : ℕ} {m : ℝ} (c : ℂ) {f : NNReal → PeriodicDist n ℂ} (hf : MemY m f) :
    MemY m (c • f) := by
  refine ⟨fun k ↦ ⟨‖c‖ * modeSup f k, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    simp only [Pi.smul_apply, fourierCoeffDist_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le_modeSup (hf.1 k) t) (norm_nonneg c)
  · have h := Summable.mul_left ‖c‖ hf.2
    refine h.congr fun k ↦ ?_
    rw [modeSup_smul]; ring

theorem MemPM.zero {n : ℕ} (m : ℝ) : MemPM m (0 : NNReal → PeriodicDist n ℂ) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; dsimp only; split_ifs <;> simp⟩

theorem MemPM.neg {n : ℕ} {m : ℝ} {f : NNReal → PeriodicDist n ℂ} (hf : MemPM m f) :
    MemPM m (-f) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, by rintro _ ⟨p, rfl⟩; simpa using hM ⟨p, rfl⟩⟩

theorem MemPM.add {n : ℕ} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hf : MemPM m f) (hg : MemPM m g) : MemPM m (f + g) := by
  obtain ⟨M₁, hM₁⟩ := hf; obtain ⟨M₂, hM₂⟩ := hg
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p.1 = 0
  · simp only [hp, ↓reduceIte]
    have h1 : 0 ≤ M₁ := by simpa [hp] using hM₁ ⟨p, rfl⟩
    have h2 : 0 ≤ M₂ := by simpa [hp] using hM₂ ⟨p, rfl⟩
    linarith
  · simp only [hp, ↓reduceIte, Pi.add_apply, fourierCoeffDist_add]
    have h1 : ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖ ≤ M₁ := by
      simpa [hp] using hM₁ ⟨p, rfl⟩
    have h2 : ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (g p.2) p.1‖ ≤ M₂ := by
      simpa [hp] using hM₂ ⟨p, rfl⟩
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (fourierCoeffDist (f p.2) p.1)
      (fourierCoeffDist (g p.2) p.1)) (Real.rpow_nonneg (norm_nonneg (intVec p.1)) m)
    rw [mul_add] at htri
    exact htri.trans (add_le_add h1 h2)

theorem MemPM.sub {n : ℕ} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hf : MemPM m f) (hg : MemPM m g) : MemPM m (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem MemPM.smul {n : ℕ} {m : ℝ} (c : ℂ) {f : NNReal → PeriodicDist n ℂ} (hf : MemPM m f) :
    MemPM m (c • f) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨‖c‖ * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p.1 = 0
  · simp only [hp, ↓reduceIte]
    have h1 : 0 ≤ M := by simpa [hp] using hM ⟨p, rfl⟩
    exact mul_nonneg (norm_nonneg c) h1
  · simp only [hp, ↓reduceIte, Pi.smul_apply, fourierCoeffDist_smul, norm_smul]
    have h1 : ‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖ ≤ M := by
      simpa [hp] using hM ⟨p, rfl⟩
    calc
      ‖intVec p.1‖ ^ m * (‖c‖ * ‖fourierCoeffDist (f p.2) p.1‖)
        = ‖c‖ * (‖intVec p.1‖ ^ m * ‖fourierCoeffDist (f p.2) p.1‖) := by ring
      _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

theorem MemX.zero {n : ℕ} (T : ℝ≥0∞) (m : ℝ) : MemX T m (0 : NNReal → PeriodicDist n ℂ) :=
  ⟨fun _ ↦ by simp [IntegrableOn], by simp⟩

theorem MemX.neg {n : ℕ} {T : ℝ≥0∞} {m : ℝ} {f : NNReal → PeriodicDist n ℂ} (hf : MemX T m f) :
    MemX T m (-f) :=
  ⟨fun k ↦ by simpa using hf.1 k, by simpa using hf.2⟩

theorem MemX.add {n : ℕ} {T : ℝ≥0∞} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hfm : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (f t.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hgm : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (g t.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hf : MemX T m f) (hg : MemX T m g) : MemX T m (f + g) := by
  have hint : ∀ k, IntegrableOn (fun t : ℝ ↦ ‖fourierCoeffDist ((f + g) t.toNNReal) k‖)
      (timeIoo T) volume := by
    intro k
    refine ((hf.1 k).add (hg.1 k)).mono' (((hfm k).add (hgm k)).norm.congr
      (Eventually.of_forall fun t ↦ by simp [fourierCoeffDist_add]))
      (Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_norm, Pi.add_apply, fourierCoeffDist_add]
    exact norm_add_le _ _
  refine ⟨hint, Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (freqWeight_nonneg m k) (integral_nonneg fun _ ↦ norm_nonneg _))
    (fun k ↦ ?_) (Summable.add hf.2 hg.2)⟩
  rw [← mul_add, ← integral_add (hf.1 k) (hg.1 k)]
  refine mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m k)
  refine integral_mono (hint k) ((hf.1 k).add (hg.1 k)) fun t ↦ ?_
  simp only [Pi.add_apply, fourierCoeffDist_add]
  exact norm_add_le _ _

theorem MemX.sub {n : ℕ} {T : ℝ≥0∞} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hfm : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (f t.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hgm : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (g t.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hf : MemX T m f) (hg : MemX T m g) : MemX T m (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hfm (fun k ↦ (hgm k).neg.congr (Eventually.of_forall fun t ↦ by
    simp [fourierCoeffDist_neg])) hg.neg

theorem MemX.smul {n : ℕ} {T : ℝ≥0∞} {m : ℝ} (c : ℂ) {f : NNReal → PeriodicDist n ℂ}
    (hf : MemX T m f) : MemX T m (c • f) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have h : Integrable (fun t : ℝ ↦ ‖c‖ * ‖fourierCoeffDist (f t.toNNReal) k‖)
        (volume.restrict (timeIoo T)) := (hf.1 k).const_mul ‖c‖
    exact h.congr (Eventually.of_forall fun t ↦ by simp [fourierCoeffDist_smul])
  · have h := Summable.mul_left ‖c‖ hf.2
    refine h.congr fun k ↦ ?_
    simp only [Pi.smul_apply, fourierCoeffDist_smul, norm_smul, integral_const_mul]; ring

theorem normX_add_le {n : ℕ} {T : ℝ≥0∞} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hfm : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (f t.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hgm : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ fourierCoeffDist (g t.toNNReal) k)
      (volume.restrict (timeIoo T)))
    (hf : MemX T m f) (hg : MemX T m g) :
    normX T m (f + g) ≤ normX T m f + normX T m g := by
  have hfg := hf.add hfm hgm hg
  rw [normX_def, normX_def, normX_def, ← hf.2.tsum_add hg.2]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hfg.2 (hf.2.add hg.2)
  rw [← mul_add, ← integral_add (hf.1 k) (hg.1 k)]
  refine mul_le_mul_of_nonneg_left ?_ (freqWeight_nonneg m k)
  refine integral_mono (hfg.1 k) ((hf.1 k).add (hg.1 k)) fun t ↦ ?_
  simp only [Pi.add_apply, fourierCoeffDist_add]
  exact norm_add_le _ _

theorem normX_smul {n : ℕ} (T : ℝ≥0∞) (m : ℝ) (c : ℂ) (f : NNReal → PeriodicDist n ℂ) :
    normX T m (c • f) = ‖c‖ * normX T m f := by
  rw [normX_def, normX_def, ← tsum_mul_left]
  congr 1; ext k
  simp only [Pi.smul_apply, fourierCoeffDist_smul, norm_smul, integral_const_mul]; ring

theorem normY_add_le {n : ℕ} {m : ℝ} {f g : NNReal → PeriodicDist n ℂ}
    (hf : MemY m f) (hg : MemY m g) : normY m (f + g) ≤ normY m f + normY m g := by
  have hfg := hf.add hg
  rw [normY_def, normY_def, normY_def, ← hf.2.tsum_add hg.2]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hfg.2 (hf.2.add hg.2)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (modeSup_add_le (hf.1 k) (hg.1 k)) (freqWeight_nonneg m k)

theorem normY_smul {n : ℕ} (m : ℝ) (c : ℂ) (f : NNReal → PeriodicDist n ℂ) :
    normY m (c • f) = ‖c‖ * normY m f := by
  rw [normY_def, normY_def, ← tsum_mul_left]
  congr 1; ext k; rw [modeSup_smul]; ring

theorem normPM_le {n : ℕ} {m M : ℝ} {f : NNReal → PeriodicDist n ℂ} (hM : 0 ≤ M)
    (h : ∀ t : NNReal, ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖intVec k‖ ^ m * ‖fourierCoeffDist (f t) k‖ ≤ M) : normPM m f ≤ M := by
  rw [normPM_def]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨⟨k, t⟩, rfl⟩
  by_cases hk : k = 0
  · simpa [hk] using hM
  · simpa [hk] using h t k hk

theorem normPM_le_iff {n : ℕ} {m M : ℝ} {f : NNReal → PeriodicDist n ℂ}
    (hbdd : MemPM m f) (hM : 0 ≤ M) :
    normPM m f ≤ M ↔ ∀ t : NNReal, ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖intVec k‖ ^ m * ‖fourierCoeffDist (f t) k‖ ≤ M :=
  ⟨fun h t k hk ↦ by
    have hle : (if k = 0 then 0 else ‖intVec k‖ ^ m * ‖fourierCoeffDist (f t) k‖) ≤
        normPM m f := le_csSup hbdd ⟨(k, t), rfl⟩
    simpa [hk] using hle.trans h, normPM_le hM⟩

/-! ### 3. Shared Fatou and Finite-Sum Completeness Helpers -/

private theorem tendsto_finset_sum_real' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun j ↦ ∑ i ∈ s, f i j) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    rw [lintegral_add_left' (hf x (Finset.mem_insert_self x s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_norm_limit_le {T : ℝ≥0∞} {u : ℕ → ℝ → ℂ} {c : ℝ → ℂ} {B : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (timeIoo T)))
    (hc : ∀ t, Tendsto (fun j ↦ u j t) atTop (𝓝 (c t)))
    (hint : ∀ j, IntegrableOn (fun t ↦ ‖u j t‖) (timeIoo T) volume)
    (hB : ∀ j, (∫ t in timeIoo T, ‖u j t‖) ≤ B)
    (hB0 : 0 ≤ B) :
    AEStronglyMeasurable c (volume.restrict (timeIoo T)) ∧
      IntegrableOn (fun t ↦ ‖c t‖) (timeIoo T) volume ∧
      (∫ t in timeIoo T, ‖c t‖) ≤ B := by
  have hmc : AEStronglyMeasurable c (volume.restrict (timeIoo T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hm (Eventually.of_forall hc)
  have hlint : ∫⁻ t in timeIoo T, ‖c t‖ₑ ≤ ENNReal.ofReal B := by
    have hfatou : ∫⁻ t in timeIoo T, liminf (fun j ↦ ‖u j t‖ₑ) atTop ≤
        liminf (fun j ↦ ∫⁻ t in timeIoo T, ‖u j t‖ₑ) atTop :=
      lintegral_liminf_le' fun j ↦ (hm j).eNorm
    have heq : (fun t ↦ ‖c t‖ₑ) = fun t ↦ liminf (fun j ↦ ‖u j t‖ₑ) atTop := by
      ext t; exact ((hc t).eNorm.liminf_eq).symm
    rw [heq]
    refine hfatou.trans (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ ?_)
    intro b hb
    obtain ⟨j, hj⟩ := hb.exists
    refine hj.trans ?_
    have hjeq : (∫⁻ t in timeIoo T, ‖u j t‖ₑ) = ENNReal.ofReal (∫ t in timeIoo T, ‖u j t‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint j) (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      congr 1; ext t; rw [ofReal_norm]
    rw [hjeq]
    exact ENNReal.ofReal_le_ofReal (hB j)
  have hfin : (∫⁻ t in timeIoo T, ‖c t‖ₑ) < ⊤ := hlint.trans_lt ENNReal.ofReal_lt_top
  have hint_c : IntegrableOn (fun t ↦ ‖c t‖) (timeIoo T) volume :=
    Integrable.norm ⟨hmc, hfin⟩
  refine ⟨hmc, hint_c, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB0,
    ofReal_integral_eq_lintegral_ofReal hint_c (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simpa [ofReal_norm] using hlint

private theorem sum_weighted_integral_limit_le {n : ℕ} {T : ℝ≥0∞} {m₂ B : ℝ} (hB0 : 0 ≤ B)
    (s : Finset (Fin n → ℤ))
    {u : ℕ → (Fin n → ℤ) → ℝ → ℂ} {c : (Fin n → ℤ) → ℝ → ℂ}
    (hm_u : ∀ j k, AEStronglyMeasurable (u j k) (volume.restrict (timeIoo T)))
    (hm_c : ∀ k, AEStronglyMeasurable (c k) (volume.restrict (timeIoo T)))
    (hint_u : ∀ j k, IntegrableOn (fun t ↦ ‖u j k t‖) (timeIoo T) volume)
    (hint_c : ∀ k, IntegrableOn (fun t ↦ ‖c k t‖) (timeIoo T) volume)
    (htend : ∀ k t, Tendsto (fun j ↦ u j k t) atTop (𝓝 (c k t)))
    (hbound : ∀ᶠ j in atTop,
      (∑ k ∈ s, freqWeight m₂ k * ∫ t in timeIoo T, ‖u j k t‖) ≤ B) :
    (∑ k ∈ s, freqWeight m₂ k * ∫ t in timeIoo T, ‖c k t‖) ≤ B := by
  have hlint : ∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k * ∫ t in timeIoo T, ‖c k t‖) ≤
      ENNReal.ofReal B := by
    have h1 : ∀ k ∈ s, ENNReal.ofReal (freqWeight m₂ k * ∫ t in timeIoo T, ‖c k t‖) =
        ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight m₂ k) * ‖c k t‖ₑ := by
      intro k _
      rw [ENNReal.ofReal_mul (freqWeight_nonneg m₂ k),
        ofReal_integral_eq_lintegral_ofReal (hint_c k) (Eventually.of_forall fun _ ↦ norm_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext t; rw [ofReal_norm]
    rw [Finset.sum_congr rfl h1, ← lintegral_finset_sum_ae s _ fun k _ ↦
      (hm_c k).eNorm.const_mul _]
    have hfatou : ∫⁻ t in timeIoo T, liminf (fun j : ℕ ↦
          ∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k) * ‖u j k t‖ₑ) atTop ≤
        liminf (fun j : ℕ ↦ ∫⁻ t in timeIoo T,
          ∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k) * ‖u j k t‖ₑ) atTop :=
      lintegral_liminf_le' fun j ↦
        Finset.aemeasurable_fun_sum s fun k _ ↦ (hm_u j k).eNorm.const_mul _
    have heq : (fun t : ℝ ↦ ∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k) * ‖c k t‖ₑ) =
        fun t ↦ liminf (fun j ↦ ∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k) * ‖u j k t‖ₑ) atTop := by
      ext t
      have hts : Tendsto (fun j ↦ ∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k) * ‖u j k t‖ₑ) atTop
          (𝓝 (∑ k ∈ s, ENNReal.ofReal (freqWeight m₂ k) * ‖c k t‖ₑ)) := by
        have hgen : ∀ (s' : Finset (Fin n → ℤ)),
            Tendsto (fun j ↦ ∑ k ∈ s', ENNReal.ofReal (freqWeight m₂ k) * ‖u j k t‖ₑ) atTop
              (𝓝 (∑ k ∈ s', ENNReal.ofReal (freqWeight m₂ k) * ‖c k t‖ₑ)) := by
          intro s'; classical
          induction s' using Finset.induction_on with
          | empty => simp
          | @insert x s'' hxs ih =>
            simp_rw [Finset.sum_insert hxs]
            exact (ENNReal.Tendsto.const_mul (htend x t).eNorm
              (Or.inr ENNReal.ofReal_ne_top)).add ih
        exact hgen s
      exact hts.liminf_eq.symm
    rw [heq]
    refine hfatou.trans (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ ?_)
    intro r hr
    obtain ⟨j, hjB, hjr⟩ := (hbound.and hr).exists
    refine hjr.trans ?_
    rw [lintegral_finset_sum_ae s _ fun k _ ↦ (hm_u j k).eNorm.const_mul _]
    have hjeq : ∀ k ∈ s,
        (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight m₂ k) * ‖u j k t‖ₑ) =
        ENNReal.ofReal (freqWeight m₂ k * ∫ t in timeIoo T, ‖u j k t‖) := by
      intro k _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (freqWeight_nonneg m₂ k),
        ofReal_integral_eq_lintegral_ofReal (hint_u j k)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      congr 1; congr 1; ext t; rw [ofReal_norm]
    rw [Finset.sum_congr rfl hjeq, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hjB
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 hlint

private theorem sum_weighted_sup_limit_le {n : ℕ} {m₁ B : ℝ}
    (s : Finset (Fin n → ℤ))
    {u : ℕ → NNReal → (Fin n → ℤ) → ℂ} {c : NNReal → (Fin n → ℤ) → ℂ}
    (hbdd_c : ∀ k, BddAbove (range fun t : NNReal ↦ ‖c t k‖))
    (htend : ∀ t k, Tendsto (fun j ↦ u j t k) atTop (𝓝 (c t k)))
    (hbound : ∀ᶠ j in atTop, ∀ (tOf : (Fin n → ℤ) → NNReal),
      (∑ k ∈ s, freqWeight m₁ k * ‖u j (tOf k) k‖) ≤ B) :
    (∑ k ∈ s, freqWeight m₁ k * sSup (range fun t : NNReal ↦ ‖c t k‖)) ≤ B := by
  by_contra hgt
  have hgt' : B < ∑ k ∈ s, freqWeight m₁ k * sSup (range fun t : NNReal ↦ ‖c t k‖) := not_le.1 hgt
  set δ : ℝ := (∑ k ∈ s, freqWeight m₁ k * sSup (range fun t : NNReal ↦ ‖c t k‖)) - B
  have hδ : 0 < δ := sub_pos.2 hgt'
  have hcard : 0 < (s.card : ℝ) + 1 := by positivity
  have hchoose : ∀ k ∈ s, ∃ t : NNReal,
      sSup (range fun τ : NNReal ↦ ‖c τ k‖) - δ / (2 * ((s.card : ℝ) + 1) * freqWeight m₁ k) <
        ‖c t k‖ := by
    intro k _
    have hpos : 0 < δ / (2 * ((s.card : ℝ) + 1) * freqWeight m₁ k) :=
      div_pos hδ (mul_pos (mul_pos two_pos hcard) (freqWeight_pos m₁ k))
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
      (lt_csSup_iff (hbdd_c k) (range_nonempty _)).1 (sub_lt_self _ hpos)
    exact ⟨t, ht⟩
  choose tmap htmap using fun k : {k // k ∈ s} ↦ hchoose k.1 k.2
  let tOf (k : Fin n → ℤ) : NNReal := if hk : k ∈ s then tmap ⟨k, hk⟩ else 0
  have hstep : ∑ k ∈ s, (freqWeight m₁ k * sSup (range fun τ : NNReal ↦ ‖c τ k‖) -
      δ / (2 * ((s.card : ℝ) + 1))) ≤ ∑ k ∈ s, freqWeight m₁ k * ‖c (tOf k) k‖ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hlt := htmap ⟨k, hk⟩
    have hmul := mul_lt_mul_of_pos_left hlt (freqWeight_pos m₁ k)
    have hfw : freqWeight m₁ k ≠ 0 := (freqWeight_pos m₁ k).ne'
    have hsimp : freqWeight m₁ k * (sSup (range fun τ : NNReal ↦ ‖c τ k‖) -
        δ / (2 * ((s.card : ℝ) + 1) * freqWeight m₁ k)) =
        freqWeight m₁ k * sSup (range fun τ : NNReal ↦ ‖c τ k‖) -
        δ / (2 * ((s.card : ℝ) + 1)) := by field_simp
    simp only [tOf, hk, ↓reduceDIte]
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hstep
  have hfrac : (s.card : ℝ) * (δ / (2 * ((s.card : ℝ) + 1))) < δ / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hsum_gt : B + δ / 2 < ∑ k ∈ s, freqWeight m₁ k * ‖c (tOf k) k‖ := by
    have hδeq : ∑ k ∈ s, freqWeight m₁ k * sSup (range fun τ : NNReal ↦ ‖c τ k‖) = B + δ := by
      simp [δ]
    linarith
  have hts : Tendsto (fun j ↦ ∑ k ∈ s, freqWeight m₁ k * ‖u j (tOf k) k‖)
      atTop (𝓝 (∑ k ∈ s, freqWeight m₁ k * ‖c (tOf k) k‖)) :=
    tendsto_finset_sum_real' s fun k _ ↦ ((htend (tOf k) k).norm.const_mul (freqWeight m₁ k))
  have hleB : ∑ k ∈ s, freqWeight m₁ k * ‖c (tOf k) k‖ ≤ B :=
    le_of_tendsto hts (hbound.mono fun _ h ↦ h tOf)
  linarith

/-! ### 4. Banach Space `SpaceTimeYX n T m₁ m₂` ($\mathcal{Y}^{m_1} \cap \mathcal{X}^{m_2}$) -/

/-- The zero-mean space-time Banach space $\mathcal{Y}^{m_1} \cap \mathcal{X}^{m_2}$ on `[0, T]`
with norm `‖F‖ = ‖F‖_{\mathcal{Y}^{m_1}} + ‖F‖_{\mathcal{X}^{m_2}}`. -/
@[ext]
structure SpaceTimeYX (n : ℕ) (T : ℝ≥0∞) (m₁ m₂ : ℝ) where
  /-- The underlying periodic distribution trajectory. -/
  toFun : NNReal → PeriodicDist n ℂ
  /-- Zero spatial mean at every time. -/
  mean_zero : ∀ t : NNReal, fourierCoeffDist (toFun t) 0 = 0
  /-- Vanishing beyond the time horizon `T`. -/
  support_le : ∀ t : NNReal, T < (t : ℝ≥0∞) → toFun t = 0
  /-- Modewise strong measurability on `(0, T)`. -/
  meas : ∀ k : Fin n → ℤ, AEStronglyMeasurable
    (fun t : ℝ ↦ fourierCoeffDist (toFun t.toNNReal) k) (volume.restrict (timeIoo T))
  /-- Membership in $\mathcal{Y}^{m_1}$. -/
  mem_Y : MemY m₁ toFun
  /-- Membership in $\mathcal{X}^{m_2}$. -/
  mem_X : MemX T m₂ toFun

namespace SpaceTimeYX

variable {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}

/-- Function-like coercion evaluating `F : SpaceTimeYX n T m₁ m₂` at `t : NNReal`. -/
instance instFunLike : FunLike (SpaceTimeYX n T m₁ m₂) NNReal (PeriodicDist n ℂ) where
  coe F := F.toFun
  coe_injective _ _ h := by ext1; exact h

theorem toFun_eq_coe (F : SpaceTimeYX n T m₁ m₂) : F.toFun = F := by rfl

/-- Zero element of `SpaceTimeYX n T m₁ m₂`. -/
instance instZero : Zero (SpaceTimeYX n T m₁ m₂) :=
  ⟨⟨0, fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ ↦ by simpa using aestronglyMeasurable_const,
    .zero m₁, .zero T m₂⟩⟩
/-- Addition on `SpaceTimeYX n T m₁ m₂`. -/
instance instAdd : Add (SpaceTimeYX n T m₁ m₂) :=
  ⟨fun F G ↦ ⟨F.toFun + G.toFun,
    fun t ↦ by rw [Pi.add_apply, fourierCoeffDist_add, F.mean_zero t, G.mean_zero t, add_zero],
    fun t ht ↦ by rw [Pi.add_apply, F.support_le t ht, G.support_le t ht, add_zero],
    fun k ↦ ((F.meas k).add (G.meas k)).congr (Eventually.of_forall fun t ↦ by
      simp [fourierCoeffDist_add]),
    F.mem_Y.add G.mem_Y, F.mem_X.add F.meas G.meas G.mem_X⟩⟩
/-- Negation on `SpaceTimeYX n T m₁ m₂`. -/
instance instNeg : Neg (SpaceTimeYX n T m₁ m₂) :=
  ⟨fun F ↦ ⟨-F.toFun,
    fun t ↦ by rw [Pi.neg_apply, fourierCoeffDist_neg, F.mean_zero t, neg_zero],
    fun t ht ↦ by rw [Pi.neg_apply, F.support_le t ht, neg_zero],
    fun k ↦ (F.meas k).neg.congr (Eventually.of_forall fun t ↦ by simp [fourierCoeffDist_neg]),
    F.mem_Y.neg, F.mem_X.neg⟩⟩
/-- Subtraction on `SpaceTimeYX n T m₁ m₂`. -/
instance instSub : Sub (SpaceTimeYX n T m₁ m₂) :=
  ⟨fun F G ↦ ⟨F.toFun - G.toFun,
    fun t ↦ by rw [Pi.sub_apply, fourierCoeffDist_sub, F.mean_zero t, G.mean_zero t, sub_self],
    fun t ht ↦ by rw [Pi.sub_apply, F.support_le t ht, G.support_le t ht, sub_self],
    fun k ↦ ((F.meas k).sub (G.meas k)).congr (Eventually.of_forall fun t ↦ by
      simp [fourierCoeffDist_sub]),
    F.mem_Y.sub G.mem_Y, F.mem_X.sub F.meas G.meas G.mem_X⟩⟩
/-- Complex scalar multiplication on `SpaceTimeYX n T m₁ m₂`. -/
instance instSMulComplex : SMul ℂ (SpaceTimeYX n T m₁ m₂) :=
  ⟨fun c F ↦ ⟨c • F.toFun,
    fun t ↦ by rw [Pi.smul_apply, fourierCoeffDist_smul, F.mean_zero t, smul_zero],
    fun t ht ↦ by rw [Pi.smul_apply, F.support_le t ht, smul_zero],
    fun k ↦ ((F.meas k).const_smul c).congr (Eventually.of_forall fun t ↦ by
      simp [fourierCoeffDist_smul]),
    F.mem_Y.smul c, F.mem_X.smul c⟩⟩

@[simp] theorem zero_apply (t : NNReal) : (0 : SpaceTimeYX n T m₁ m₂) t = 0 := by rfl
@[simp] theorem add_apply (F G : SpaceTimeYX n T m₁ m₂) (t : NNReal) :
    (F + G) t = F t + G t := by rfl
@[simp] theorem neg_apply (F : SpaceTimeYX n T m₁ m₂) (t : NNReal) : (-F) t = -F t := by rfl
@[simp] theorem sub_apply (F G : SpaceTimeYX n T m₁ m₂) (t : NNReal) :
    (F - G) t = F t - G t := by rfl
@[simp] theorem smul_apply (c : ℂ) (F : SpaceTimeYX n T m₁ m₂) (t : NNReal) :
    (c • F) t = c • F t := by rfl

/-- Additive commutative group structure on `SpaceTimeYX n T m₁ m₂`. -/
instance instAddCommGroup : AddCommGroup (SpaceTimeYX n T m₁ m₂) where
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex module structure on `SpaceTimeYX n T m₁ m₂`. -/
instance instModuleComplex : Module ℂ (SpaceTimeYX n T m₁ m₂) where
  one_smul F := by ext1; exact one_smul ℂ F.toFun
  mul_smul c₁ c₂ F := by ext1; exact mul_smul c₁ c₂ F.toFun
  smul_zero c := by ext1; exact smul_zero c
  smul_add c F G := by ext1; exact smul_add c F.toFun G.toFun
  add_smul c₁ c₂ F := by ext1; exact add_smul c₁ c₂ F.toFun
  zero_smul F := by ext1; exact zero_smul ℂ F.toFun

/-- Norm on `SpaceTimeYX n T m₁ m₂`: `‖F‖ = ‖F‖_{\mathcal{Y}^{m₁}} + ‖F‖_{\mathcal{X}^{m₂}}`. -/
instance instNorm : Norm (SpaceTimeYX n T m₁ m₂) where
  norm F := normY m₁ F.toFun + normX T m₂ F.toFun

theorem norm_def (F : SpaceTimeYX n T m₁ m₂) :
    ‖F‖ = normY m₁ F.toFun + normX T m₂ F.toFun := by rfl

theorem normY_le_norm (F : SpaceTimeYX n T m₁ m₂) : normY m₁ F.toFun ≤ ‖F‖ :=
  le_add_of_nonneg_right (normX_nonneg T m₂ F.toFun)

theorem normX_le_norm (F : SpaceTimeYX n T m₁ m₂) : normX T m₂ F.toFun ≤ ‖F‖ :=
  le_add_of_nonneg_left (normY_nonneg m₁ F.toFun)

theorem freqWeight_mul_modeSup_le_normY (F : SpaceTimeYX n T m₁ m₂) (k : Fin n → ℤ) :
    freqWeight m₁ k * modeSup F.toFun k ≤ normY m₁ F.toFun :=
  F.mem_Y.2.le_tsum k fun j _ ↦ mul_nonneg (freqWeight_nonneg m₁ j) (modeSup_nonneg F.toFun j)

theorem freqWeight_mul_norm_le_normY (F : SpaceTimeYX n T m₁ m₂) (t : NNReal) (k : Fin n → ℤ) :
    freqWeight m₁ k * ‖fourierCoeffDist (F t) k‖ ≤ normY m₁ F.toFun :=
  (mul_le_mul_of_nonneg_left (norm_fourierCoeff_le_modeSup (F.mem_Y.1 k) t)
    (freqWeight_nonneg m₁ k)).trans (freqWeight_mul_modeSup_le_normY F k)

protected theorem normedSpaceCore : NormedSpace.Core ℂ (SpaceTimeYX n T m₁ m₂) where
  norm_nonneg F := add_nonneg (normY_nonneg m₁ F.toFun) (normX_nonneg T m₂ F.toFun)
  norm_eq_zero_iff F := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      subst h
      change normY m₁ (0 : NNReal → PeriodicDist n ℂ) +
        normX T m₂ (0 : NNReal → PeriodicDist n ℂ) = 0
      simp [normY_def, normX_def, modeSup_zero]⟩
    have hY : normY m₁ F.toFun = 0 := by
      have h1 := normY_nonneg m₁ F.toFun
      have h2 := normX_nonneg T m₂ F.toFun
      rw [norm_def] at h; linarith
    ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
    have hle := freqWeight_mul_norm_le_normY F t k
    rw [hY] at hle
    have hpos := freqWeight_pos m₁ k
    have h0 : ‖fourierCoeffDist (F t) k‖ = 0 := by
      nlinarith [norm_nonneg (fourierCoeffDist (F t) k)]
    change fourierCoeffDist (F t) k = fourierCoeffDist (0 : PeriodicDist n ℂ) k
    rw [fourierCoeffDist_zero]; exact norm_eq_zero.1 h0
  norm_smul c F := by
    rw [norm_def, norm_def]
    change normY m₁ (c • F.toFun) + normX T m₂ (c • F.toFun) = _
    rw [normY_smul, normX_smul, mul_add]
  norm_triangle F G := by
    rw [norm_def, norm_def, norm_def]
    change normY m₁ (F.toFun + G.toFun) + normX T m₂ (F.toFun + G.toFun) ≤ _
    linarith [normY_add_le F.mem_Y G.mem_Y, normX_add_le F.meas G.meas F.mem_X G.mem_X]

/-- Normed additive commutative group structure on `SpaceTimeYX n T m₁ m₂`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SpaceTimeYX n T m₁ m₂) :=
  .ofCore SpaceTimeYX.normedSpaceCore

/-- Complex normed space structure on `SpaceTimeYX n T m₁ m₂`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (SpaceTimeYX n T m₁ m₂) :=
  .ofCore SpaceTimeYX.normedSpaceCore

/-- Fourier synthesis into `SpaceTimeYX n T m₁ m₂` from mode trajectories `c t k`. -/
def ofModeTraj (c : NNReal → (Fin n → ℤ) → ℂ)
    (hc0 : ∀ t, c t 0 = 0)
    (hsupp : ∀ t : NNReal, T < (t : ℝ≥0∞) → ∀ k, c t k = 0)
    (hmeas : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ c t.toNNReal k) (volume.restrict (timeIoo T)))
    (hbdd : ∀ k, BddAbove (range fun t : NNReal ↦ ‖c t k‖))
    (hsumY : Summable fun k ↦ freqWeight m₁ k * sSup (range fun t : NNReal ↦ ‖c t k‖))
    (hintX : ∀ k, IntegrableOn (fun t : ℝ ↦ ‖c t.toNNReal k‖) (timeIoo T) volume)
    (hsumX : Summable fun k ↦ freqWeight m₂ k * ∫ t in timeIoo T, ‖c t.toNNReal k‖) :
    SpaceTimeYX n T m₁ m₂ where
  toFun t := PeriodicDist.ofFourierCoeffs (c t) (isTemperateFourier_of_rpow_norm_le
    (a := m₁) (M := ∑' k, freqWeight m₁ k * sSup (range fun τ : NNReal ↦ ‖c τ k‖)) fun k hk ↦ by
      have h1 : ‖c t k‖ ≤ sSup (range fun τ : NNReal ↦ ‖c τ k‖) := le_csSup (hbdd k) ⟨t, rfl⟩
      have h2 := mul_le_mul_of_nonneg_left h1 (freqWeight_nonneg m₁ k)
      have h3 := hsumY.le_tsum k fun j _ ↦
        mul_nonneg (freqWeight_nonneg m₁ j) (Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _)
      simpa [freqWeight_of_ne_zero m₁ hk] using h2.trans h3)
  mean_zero t := by simp [hc0 t]
  support_le t ht := by
    apply PeriodicDist.ext_fourierCoeff; intro k; simp [hsupp t ht k]
  meas k := by simpa using hmeas k
  mem_Y := ⟨fun k ↦ by simpa using hbdd k, by simpa [modeSup_def] using hsumY⟩
  mem_X := ⟨fun k ↦ by simpa using hintX k, by simpa using hsumX⟩

@[simp] theorem fourierCoeffDist_ofModeTraj (c : NNReal → (Fin n → ℤ) → ℂ)
    (hc0 : ∀ t, c t 0 = 0) (hsupp : ∀ t : NNReal, T < (t : ℝ≥0∞) → ∀ k, c t k = 0)
    (hmeas : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ c t.toNNReal k) (volume.restrict (timeIoo T)))
    (hbdd : ∀ k, BddAbove (range fun t : NNReal ↦ ‖c t k‖))
    (hsumY : Summable fun k ↦ freqWeight m₁ k * sSup (range fun t : NNReal ↦ ‖c t k‖))
    (hintX : ∀ k, IntegrableOn (fun t : ℝ ↦ ‖c t.toNNReal k‖) (timeIoo T) volume)
    (hsumX : Summable fun k ↦ freqWeight m₂ k * ∫ t in timeIoo T, ‖c t.toNNReal k‖)
    (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ofModeTraj c hc0 hsupp hmeas hbdd hsumY hintX hsumX t) k = c t k := by
  simp only [← toFun_eq_coe, ofModeTraj, fourierCoeffDist_ofFourierCoeffs]

/-- Banach completeness of `SpaceTimeYX n T m₁ m₂`. -/
instance instCompleteSpace : CompleteSpace (SpaceTimeYX n T m₁ m₂) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_tk : ∀ (t : NNReal) (k : Fin n → ℤ),
      CauchySeq fun j ↦ fourierCoeffDist (u j t) k := by
    intro t k
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (freqWeight m₁ k * ε) (mul_pos (freqWeight_pos m₁ k) hε)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have h1 := (freqWeight_mul_norm_le_normY (u a - u b) t k).trans (normY_le_norm _)
    have h2 : ‖u a - u b‖ < freqWeight m₁ k * ε := by simpa [dist_eq_norm] using hN a ha b hb
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (by simpa [fourierCoeffDist_sub] using h1.trans_lt h2)
      (freqWeight_nonneg m₁ k)
  choose c hc using fun t k ↦ cauchySeq_tendsto_of_complete (hcauchy_tk t k)
  have hc0 : ∀ t, c t 0 = 0 := fun t ↦
    tendsto_nhds_unique (hc t 0) (by
      have h0 : (fun j ↦ fourierCoeffDist (u j t) 0) = fun _ ↦ 0 := funext fun j ↦ (u j).mean_zero t
      rw [h0]; exact tendsto_const_nhds)
  have hsupp : ∀ t : NNReal, T < (t : ℝ≥0∞) → ∀ k, c t k = 0 := fun t ht k ↦
    tendsto_nhds_unique (hc t k) (by
      have h0 : (fun j ↦ fourierCoeffDist (u j t) k) = fun _ ↦ 0 :=
        funext fun j ↦ by rw [← toFun_eq_coe, (u j).support_le t ht]; simp
      rw [h0]; exact tendsto_const_nhds)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ‖u j‖ ≤ M := by
    obtain ⟨M, hM⟩ := hu.isBounded_range.subset_closedBall (0 : SpaceTimeYX n T m₁ m₂)
    exact ⟨max M 0, le_max_right _ _, fun j ↦
      (by simpa [dist_eq_norm, sub_zero] using hM ⟨j, rfl⟩ : ‖u j‖ ≤ M).trans (le_max_left _ _)⟩
  have hbdd_c : ∀ k, BddAbove (range fun t : NNReal ↦ ‖c t k‖) := by
    intro k
    refine ⟨M / freqWeight m₁ k, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine le_of_tendsto (hc t k).norm (Eventually.of_forall fun j ↦ ?_)
    rw [le_div_iff₀ (freqWeight_pos m₁ k), mul_comm]
    exact (freqWeight_mul_norm_le_normY (u j) t k).trans ((normY_le_norm _).trans (hM.2 j))
  have hsumY_c : Summable fun k ↦ freqWeight m₁ k * sSup (range fun t : NNReal ↦ ‖c t k‖) :=
    summable_of_sum_le (fun k ↦ mul_nonneg (freqWeight_nonneg m₁ k)
      (Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _)) fun s ↦
      sum_weighted_sup_limit_le s hbdd_c hc (Eventually.of_forall fun j tOf ↦ by
        have h1 : ∑ k ∈ s, freqWeight m₁ k * ‖fourierCoeffDist (u j (tOf k)) k‖ ≤
            ∑ k ∈ s, freqWeight m₁ k * modeSup (u j).toFun k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (norm_fourierCoeff_le_modeSup ((u j).mem_Y.1 k) (tOf k)) (freqWeight_nonneg m₁ k)
        have h2 := (u j).mem_Y.2.sum_le_tsum s fun k _ ↦
          mul_nonneg (freqWeight_nonneg m₁ k) (modeSup_nonneg (u j).toFun k)
        exact h1.trans (h2.trans ((normY_le_norm (u j)).trans (hM.2 j))))
  have hX_mode : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ c t.toNNReal k)
        (volume.restrict (timeIoo T)) ∧
      IntegrableOn (fun t : ℝ ↦ ‖c t.toNNReal k‖) (timeIoo T) volume ∧
      (∫ t in timeIoo T, ‖c t.toNNReal k‖) ≤ M / freqWeight m₂ k := by
    intro k
    refine integral_norm_limit_le (fun j ↦ (u j).meas k) (fun t ↦ hc t.toNNReal k)
      (fun j ↦ (u j).mem_X.1 k) (fun j ↦ ?_) (div_nonneg hM.1 (freqWeight_nonneg m₂ k))
    rw [le_div_iff₀ (freqWeight_pos m₂ k), mul_comm]
    have h1 := (u j).mem_X.2.le_tsum k fun i _ ↦
      mul_nonneg (freqWeight_nonneg m₂ i) (integral_nonneg fun _ ↦ norm_nonneg _)
    exact h1.trans ((normX_le_norm (u j)).trans (hM.2 j))
  have hsumX_c : Summable fun k ↦ freqWeight m₂ k * ∫ t in timeIoo T, ‖c t.toNNReal k‖ :=
    summable_of_sum_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      fun s ↦ sum_weighted_integral_limit_le hM.1 s
        (fun j k ↦ (u j).meas k) (fun k ↦ (hX_mode k).1)
        (fun j k ↦ (u j).mem_X.1 k) (fun k ↦ (hX_mode k).2.1)
        (fun k t ↦ hc t.toNNReal k)
        (Eventually.of_forall fun j ↦
          ((u j).mem_X.2.sum_le_tsum s fun k _ ↦
            mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)).trans
            ((normX_le_norm (u j)).trans (hM.2 j)))
  set Llim : SpaceTimeYX n T m₁ m₂ :=
    ofModeTraj c hc0 hsupp (fun k ↦ (hX_mode k).1) hbdd_c hsumY_c (fun k ↦ (hX_mode k).2.1) hsumX_c
  refine ⟨Llim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 4) (by linarith)
  refine ⟨N, fun a ha ↦ ?_⟩
  have hY_tot : normY m₁ (u a - Llim).toFun ≤ ε / 4 := by
    refine Real.tsum_le_of_sum_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₁ k) (modeSup_nonneg _ k)) fun s ↦ ?_
    refine sum_weighted_sup_limit_le (u := fun b t k ↦ fourierCoeffDist ((u a - u b) t) k)
      (c := fun t k ↦ fourierCoeffDist ((u a - Llim) t) k) s
      (fun k ↦ (u a - Llim).mem_Y.1 k)
      (fun t k ↦ by
        have hsub : fourierCoeffDist ((u a - Llim) t) k =
            fourierCoeffDist (u a t) k - c t k := by simp [Llim, fourierCoeffDist_sub]
        rw [hsub]
        simpa [fourierCoeffDist_sub] using tendsto_const_nhds.sub (hc t k))
      (eventually_atTop.2 ⟨N, fun b hb tOf ↦ ?_⟩)
    have h1 : ∑ k ∈ s, freqWeight m₁ k * ‖fourierCoeffDist ((u a - u b) (tOf k)) k‖ ≤
        ∑ k ∈ s, freqWeight m₁ k * modeSup (u a - u b).toFun k :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (norm_fourierCoeff_le_modeSup ((u a - u b).mem_Y.1 k) (tOf k)) (freqWeight_nonneg m₁ k)
    have h2 := (u a - u b).mem_Y.2.sum_le_tsum s fun k _ ↦
      mul_nonneg (freqWeight_nonneg m₁ k) (modeSup_nonneg (u a - u b).toFun k)
    have h3 : ‖u a - u b‖ ≤ ε / 4 := (dist_eq_norm (u a) (u b) ▸ hN a ha b hb).le
    exact h1.trans (h2.trans ((normY_le_norm (u a - u b)).trans h3))
  have hX_tot : normX T m₂ (u a - Llim).toFun ≤ ε / 4 := by
    refine Real.tsum_le_of_sum_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      fun s ↦ ?_
    refine sum_weighted_integral_limit_le (by linarith) s
      (u := fun b k t ↦ fourierCoeffDist ((u a - u b) t.toNNReal) k)
      (c := fun k t ↦ fourierCoeffDist ((u a - Llim) t.toNNReal) k)
      (fun b k ↦ (u a - u b).meas k) (fun k ↦ (u a - Llim).meas k)
      (fun b k ↦ (u a - u b).mem_X.1 k) (fun k ↦ (u a - Llim).mem_X.1 k)
      (fun k t ↦ by
        have hsub : fourierCoeffDist ((u a - Llim) t.toNNReal) k =
            fourierCoeffDist (u a t.toNNReal) k - c t.toNNReal k := by
          simp [Llim, fourierCoeffDist_sub]
        rw [hsub]
        simpa [fourierCoeffDist_sub] using tendsto_const_nhds.sub (hc t.toNNReal k))
      (eventually_atTop.2 ⟨N, fun b hb ↦ ?_⟩)
    have h3 : ‖u a - u b‖ ≤ ε / 4 := (dist_eq_norm (u a) (u b) ▸ hN a ha b hb).le
    exact ((u a - u b).mem_X.2.sum_le_tsum s fun k _ ↦
      mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)).trans
      ((normX_le_norm (u a - u b)).trans h3)
  rw [dist_eq_norm, norm_def]; linarith

end SpaceTimeYX

/-! ### 5. Banach Space `SpaceTimePMX n T m₁ m₂` ($\mathcal{PM}^{m_1} \cap \mathcal{X}^{m_2}$) -/

/-- The zero-mean space-time Banach space $\mathcal{PM}^{m_1} \cap \mathcal{X}^{m_2}$ on `[0, T]`
with norm `‖F‖ = ‖F‖_{\mathcal{PM}^{m_1}} + ‖F‖_{\mathcal{X}^{m_2}}`. -/
@[ext]
structure SpaceTimePMX (n : ℕ) (T : ℝ≥0∞) (m₁ m₂ : ℝ) where
  /-- The underlying periodic distribution trajectory. -/
  toFun : NNReal → PeriodicDist n ℂ
  /-- Zero spatial mean at every time. -/
  mean_zero : ∀ t : NNReal, fourierCoeffDist (toFun t) 0 = 0
  /-- Vanishing beyond the time horizon `T`. -/
  support_le : ∀ t : NNReal, T < (t : ℝ≥0∞) → toFun t = 0
  /-- Modewise strong measurability on `(0, T)`. -/
  meas : ∀ k : Fin n → ℤ, AEStronglyMeasurable
    (fun t : ℝ ↦ fourierCoeffDist (toFun t.toNNReal) k) (volume.restrict (timeIoo T))
  /-- Membership in $\mathcal{PM}^{m_1}$. -/
  mem_PM : MemPM m₁ toFun
  /-- Membership in $\mathcal{X}^{m_2}$. -/
  mem_X : MemX T m₂ toFun

namespace SpaceTimePMX

variable {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}

/-- Function-like coercion evaluating `F : SpaceTimePMX n T m₁ m₂` at `t : NNReal`. -/
instance instFunLike : FunLike (SpaceTimePMX n T m₁ m₂) NNReal (PeriodicDist n ℂ) where
  coe F := F.toFun
  coe_injective _ _ h := by ext1; exact h

theorem toFun_eq_coe (F : SpaceTimePMX n T m₁ m₂) : F.toFun = F := by rfl

/-- Zero element of `SpaceTimePMX n T m₁ m₂`. -/
instance instZero : Zero (SpaceTimePMX n T m₁ m₂) :=
  ⟨⟨0, fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ ↦ by simpa using aestronglyMeasurable_const,
    .zero m₁, .zero T m₂⟩⟩
/-- Addition on `SpaceTimePMX n T m₁ m₂`. -/
instance instAdd : Add (SpaceTimePMX n T m₁ m₂) :=
  ⟨fun F G ↦ ⟨F.toFun + G.toFun,
    fun t ↦ by rw [Pi.add_apply, fourierCoeffDist_add, F.mean_zero t, G.mean_zero t, add_zero],
    fun t ht ↦ by rw [Pi.add_apply, F.support_le t ht, G.support_le t ht, add_zero],
    fun k ↦ ((F.meas k).add (G.meas k)).congr (Eventually.of_forall fun t ↦ by
      simp [fourierCoeffDist_add]),
    F.mem_PM.add G.mem_PM, F.mem_X.add F.meas G.meas G.mem_X⟩⟩
/-- Negation on `SpaceTimePMX n T m₁ m₂`. -/
instance instNeg : Neg (SpaceTimePMX n T m₁ m₂) :=
  ⟨fun F ↦ ⟨-F.toFun,
    fun t ↦ by rw [Pi.neg_apply, fourierCoeffDist_neg, F.mean_zero t, neg_zero],
    fun t ht ↦ by rw [Pi.neg_apply, F.support_le t ht, neg_zero],
    fun k ↦ (F.meas k).neg.congr (Eventually.of_forall fun t ↦ by simp [fourierCoeffDist_neg]),
    F.mem_PM.neg, F.mem_X.neg⟩⟩
/-- Subtraction on `SpaceTimePMX n T m₁ m₂`. -/
instance instSub : Sub (SpaceTimePMX n T m₁ m₂) :=
  ⟨fun F G ↦ ⟨F.toFun - G.toFun,
    fun t ↦ by rw [Pi.sub_apply, fourierCoeffDist_sub, F.mean_zero t, G.mean_zero t, sub_self],
    fun t ht ↦ by rw [Pi.sub_apply, F.support_le t ht, G.support_le t ht, sub_self],
    fun k ↦ ((F.meas k).sub (G.meas k)).congr (Eventually.of_forall fun t ↦ by
      simp [fourierCoeffDist_sub]),
    F.mem_PM.sub G.mem_PM, F.mem_X.sub F.meas G.meas G.mem_X⟩⟩
/-- Complex scalar multiplication on `SpaceTimePMX n T m₁ m₂`. -/
instance instSMulComplex : SMul ℂ (SpaceTimePMX n T m₁ m₂) :=
  ⟨fun c F ↦ ⟨c • F.toFun,
    fun t ↦ by rw [Pi.smul_apply, fourierCoeffDist_smul, F.mean_zero t, smul_zero],
    fun t ht ↦ by rw [Pi.smul_apply, F.support_le t ht, smul_zero],
    fun k ↦ ((F.meas k).const_smul c).congr (Eventually.of_forall fun t ↦ by
      simp [fourierCoeffDist_smul]),
    F.mem_PM.smul c, F.mem_X.smul c⟩⟩

@[simp] theorem zero_apply (t : NNReal) : (0 : SpaceTimePMX n T m₁ m₂) t = 0 := by rfl
@[simp] theorem add_apply (F G : SpaceTimePMX n T m₁ m₂) (t : NNReal) :
    (F + G) t = F t + G t := by rfl
@[simp] theorem neg_apply (F : SpaceTimePMX n T m₁ m₂) (t : NNReal) : (-F) t = -F t := by rfl
@[simp] theorem sub_apply (F G : SpaceTimePMX n T m₁ m₂) (t : NNReal) :
    (F - G) t = F t - G t := by rfl
@[simp] theorem smul_apply (c : ℂ) (F : SpaceTimePMX n T m₁ m₂) (t : NNReal) :
    (c • F) t = c • F t := by rfl

/-- Additive commutative group structure on `SpaceTimePMX n T m₁ m₂`. -/
instance instAddCommGroup : AddCommGroup (SpaceTimePMX n T m₁ m₂) where
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex module structure on `SpaceTimePMX n T m₁ m₂`. -/
instance instModuleComplex : Module ℂ (SpaceTimePMX n T m₁ m₂) where
  one_smul F := by ext1; exact one_smul ℂ F.toFun
  mul_smul c₁ c₂ F := by ext1; exact mul_smul c₁ c₂ F.toFun
  smul_zero c := by ext1; exact smul_zero c
  smul_add c F G := by ext1; exact smul_add c F.toFun G.toFun
  add_smul c₁ c₂ F := by ext1; exact add_smul c₁ c₂ F.toFun
  zero_smul F := by ext1; exact zero_smul ℂ F.toFun

/-- Norm on `SpaceTimePMX n T m₁ m₂`: `‖F‖ = ‖F‖_{\mathcal{PM}^{m₁}} + ‖F‖_{\mathcal{X}^{m₂}}`. -/
instance instNorm : Norm (SpaceTimePMX n T m₁ m₂) where
  norm F := normPM m₁ F.toFun + normX T m₂ F.toFun

theorem norm_def (F : SpaceTimePMX n T m₁ m₂) :
    ‖F‖ = normPM m₁ F.toFun + normX T m₂ F.toFun := by rfl

theorem normPM_le_norm (F : SpaceTimePMX n T m₁ m₂) : normPM m₁ F.toFun ≤ ‖F‖ :=
  le_add_of_nonneg_right (normX_nonneg T m₂ F.toFun)

theorem normX_le_norm (F : SpaceTimePMX n T m₁ m₂) : normX T m₂ F.toFun ≤ ‖F‖ :=
  le_add_of_nonneg_left (normPM_nonneg m₁ F.toFun)

theorem rpow_mul_norm_le_normPM (F : SpaceTimePMX n T m₁ m₂) (t : NNReal) {k : Fin n → ℤ}
    (hk : k ≠ 0) : ‖intVec k‖ ^ m₁ * ‖fourierCoeffDist (F t) k‖ ≤ normPM m₁ F.toFun := by
  have hle : (if k = 0 then 0 else ‖intVec k‖ ^ m₁ * ‖fourierCoeffDist (F t) k‖) ≤
      normPM m₁ F.toFun := le_csSup F.mem_PM ⟨(k, t), rfl⟩
  simpa [hk] using hle

private theorem normPM_add_le' (F G : SpaceTimePMX n T m₁ m₂) :
    normPM m₁ (F.toFun + G.toFun) ≤ normPM m₁ F.toFun + normPM m₁ G.toFun := by
  refine normPM_le (add_nonneg (normPM_nonneg _ _) (normPM_nonneg _ _)) fun t k hk ↦ ?_
  simp only [Pi.add_apply, fourierCoeffDist_add]
  have htri := mul_le_mul_of_nonneg_left
    (norm_add_le (fourierCoeffDist (F t) k) (fourierCoeffDist (G t) k))
    (Real.rpow_nonneg (norm_nonneg (intVec k)) m₁)
  rw [mul_add] at htri
  exact htri.trans (add_le_add (rpow_mul_norm_le_normPM F t hk) (rpow_mul_norm_le_normPM G t hk))

private theorem normPM_smul' (c : ℂ) (F : SpaceTimePMX n T m₁ m₂) :
    normPM m₁ (c • F.toFun) = ‖c‖ * normPM m₁ F.toFun := by
  rw [normPM_def, normPM_def]
  have h : (fun p : (Fin n → ℤ) × NNReal ↦
      if p.1 = 0 then 0 else ‖intVec p.1‖ ^ m₁ * ‖fourierCoeffDist ((c • F.toFun) p.2) p.1‖) =
      fun p : (Fin n → ℤ) × NNReal ↦ ‖c‖ *
        (if p.1 = 0 then 0 else ‖intVec p.1‖ ^ m₁ * ‖fourierCoeffDist (F.toFun p.2) p.1‖) := by
    ext p; by_cases hp : p.1 = 0 <;> simp [hp, fourierCoeffDist_smul]; ring
  rw [h]
  exact mul_sSup_range (norm_nonneg c) _

protected theorem normedSpaceCore : NormedSpace.Core ℂ (SpaceTimePMX n T m₁ m₂) where
  norm_nonneg F := add_nonneg (normPM_nonneg m₁ F.toFun) (normX_nonneg T m₂ F.toFun)
  norm_eq_zero_iff F := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      subst h
      have h0 : normPM m₁ (0 : NNReal → PeriodicDist n ℂ) = 0 :=
        le_antisymm (normPM_le le_rfl fun _ _ _ ↦ by simp) (normPM_nonneg _ _)
      change normPM m₁ (0 : NNReal → PeriodicDist n ℂ) +
        normX T m₂ (0 : NNReal → PeriodicDist n ℂ) = 0
      simp [h0, normX_def]⟩
    have hPM : normPM m₁ F.toFun = 0 := by
      have h1 := normPM_nonneg m₁ F.toFun
      have h2 := normX_nonneg T m₂ F.toFun
      rw [norm_def] at h; linarith
    ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
    change fourierCoeffDist (F t) k = fourierCoeffDist (0 : PeriodicDist n ℂ) k
    rw [fourierCoeffDist_zero]
    by_cases hk : k = 0
    · subst hk; exact F.mean_zero t
    · have hle := rpow_mul_norm_le_normPM F t hk
      rw [hPM] at hle
      have hpos : 0 < ‖intVec k‖ ^ m₁ := Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) m₁
      have h0 : ‖fourierCoeffDist (F t) k‖ = 0 := by
        nlinarith [norm_nonneg (fourierCoeffDist (F t) k)]
      exact norm_eq_zero.1 h0
  norm_smul c F := by
    rw [norm_def, norm_def]
    change normPM m₁ (c • F.toFun) + normX T m₂ (c • F.toFun) = _
    rw [normPM_smul', normX_smul, mul_add]
  norm_triangle F G := by
    rw [norm_def, norm_def, norm_def]
    change normPM m₁ (F.toFun + G.toFun) + normX T m₂ (F.toFun + G.toFun) ≤ _
    linarith [normPM_add_le' F G, normX_add_le F.meas G.meas F.mem_X G.mem_X]

/-- Normed additive commutative group structure on `SpaceTimePMX n T m₁ m₂`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SpaceTimePMX n T m₁ m₂) :=
  .ofCore SpaceTimePMX.normedSpaceCore

/-- Complex normed space structure on `SpaceTimePMX n T m₁ m₂`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (SpaceTimePMX n T m₁ m₂) :=
  .ofCore SpaceTimePMX.normedSpaceCore

/-- Fourier synthesis into `SpaceTimePMX n T m₁ m₂` from mode trajectories `c t k`. -/
def ofModeTraj (c : NNReal → (Fin n → ℤ) → ℂ)
    (hc0 : ∀ t, c t 0 = 0)
    (hsupp : ∀ t : NNReal, T < (t : ℝ≥0∞) → ∀ k, c t k = 0)
    (hmeas : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ c t.toNNReal k) (volume.restrict (timeIoo T)))
    {M : ℝ} (hPM : ∀ t : NNReal, ∀ k : Fin n → ℤ, k ≠ 0 → ‖intVec k‖ ^ m₁ * ‖c t k‖ ≤ M)
    (hintX : ∀ k, IntegrableOn (fun t : ℝ ↦ ‖c t.toNNReal k‖) (timeIoo T) volume)
    (hsumX : Summable fun k ↦ freqWeight m₂ k * ∫ t in timeIoo T, ‖c t.toNNReal k‖) :
    SpaceTimePMX n T m₁ m₂ where
  toFun t := PeriodicDist.ofFourierCoeffs (c t)
    (isTemperateFourier_of_rpow_norm_le (a := m₁) (M := M) (hPM t))
  mean_zero t := by simp [hc0 t]
  support_le t ht := by
    apply PeriodicDist.ext_fourierCoeff; intro k; simp [hsupp t ht k]
  meas k := by simpa using hmeas k
  mem_PM := ⟨max M 0, by
    rintro _ ⟨⟨k, t⟩, rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · simpa [hk] using (hPM t k hk).trans (le_max_left M 0)⟩
  mem_X := ⟨fun k ↦ by simpa using hintX k, by simpa using hsumX⟩

@[simp] theorem fourierCoeffDist_ofModeTraj (c : NNReal → (Fin n → ℤ) → ℂ)
    (hc0 : ∀ t, c t 0 = 0) (hsupp : ∀ t : NNReal, T < (t : ℝ≥0∞) → ∀ k, c t k = 0)
    (hmeas : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ c t.toNNReal k) (volume.restrict (timeIoo T)))
    {M : ℝ} (hPM : ∀ t : NNReal, ∀ k : Fin n → ℤ, k ≠ 0 → ‖intVec k‖ ^ m₁ * ‖c t k‖ ≤ M)
    (hintX : ∀ k, IntegrableOn (fun t : ℝ ↦ ‖c t.toNNReal k‖) (timeIoo T) volume)
    (hsumX : Summable fun k ↦ freqWeight m₂ k * ∫ t in timeIoo T, ‖c t.toNNReal k‖)
    (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ofModeTraj c hc0 hsupp hmeas hPM hintX hsumX t) k = c t k := by
  simp only [← toFun_eq_coe, ofModeTraj, fourierCoeffDist_ofFourierCoeffs]

/-- Banach completeness of `SpaceTimePMX n T m₁ m₂`. -/
instance instCompleteSpace : CompleteSpace (SpaceTimePMX n T m₁ m₂) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_tk : ∀ (t : NNReal) (k : Fin n → ℤ),
      CauchySeq fun j ↦ fourierCoeffDist (u j t) k := by
    intro t k
    by_cases hk : k = 0
    · subst hk
      have h0 : (fun j ↦ fourierCoeffDist (u j t) 0) = fun _ ↦ 0 := funext fun j ↦ (u j).mean_zero t
      rw [h0]; exact cauchySeq_const 0
    · rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      have hpos : 0 < ‖intVec k‖ ^ m₁ := Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) m₁
      obtain ⟨N, hN⟩ := hu (‖intVec k‖ ^ m₁ * ε) (mul_pos hpos hε)
      refine ⟨N, fun a ha b hb ↦ ?_⟩
      have h1 := (rpow_mul_norm_le_normPM (u a - u b) t hk).trans (normPM_le_norm _)
      have h2 : ‖u a - u b‖ < ‖intVec k‖ ^ m₁ * ε := by simpa [dist_eq_norm] using hN a ha b hb
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left (by simpa [fourierCoeffDist_sub] using h1.trans_lt h2) hpos.le
  choose c hc using fun t k ↦ cauchySeq_tendsto_of_complete (hcauchy_tk t k)
  have hc0 : ∀ t, c t 0 = 0 := fun t ↦
    tendsto_nhds_unique (hc t 0) (by
      have h0 : (fun j ↦ fourierCoeffDist (u j t) 0) = fun _ ↦ 0 := funext fun j ↦ (u j).mean_zero t
      rw [h0]; exact tendsto_const_nhds)
  have hsupp : ∀ t : NNReal, T < (t : ℝ≥0∞) → ∀ k, c t k = 0 := fun t ht k ↦
    tendsto_nhds_unique (hc t k) (by
      have h0 : (fun j ↦ fourierCoeffDist (u j t) k) = fun _ ↦ 0 :=
        funext fun j ↦ by rw [← toFun_eq_coe, (u j).support_le t ht]; simp
      rw [h0]; exact tendsto_const_nhds)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ‖u j‖ ≤ M := by
    obtain ⟨M, hM⟩ := hu.isBounded_range.subset_closedBall (0 : SpaceTimePMX n T m₁ m₂)
    exact ⟨max M 0, le_max_right _ _, fun j ↦
      (by simpa [dist_eq_norm, sub_zero] using hM ⟨j, rfl⟩ : ‖u j‖ ≤ M).trans (le_max_left _ _)⟩
  have hPM_c : ∀ t : NNReal, ∀ k : Fin n → ℤ, k ≠ 0 → ‖intVec k‖ ^ m₁ * ‖c t k‖ ≤ M := by
    intro t k hk
    refine le_of_tendsto ((hc t k).norm.const_mul (‖intVec k‖ ^ m₁))
      (Eventually.of_forall fun j ↦ ?_)
    exact (rpow_mul_norm_le_normPM (u j) t hk).trans ((normPM_le_norm _).trans (hM.2 j))
  have hX_mode : ∀ k, AEStronglyMeasurable (fun t : ℝ ↦ c t.toNNReal k)
        (volume.restrict (timeIoo T)) ∧
      IntegrableOn (fun t : ℝ ↦ ‖c t.toNNReal k‖) (timeIoo T) volume ∧
      (∫ t in timeIoo T, ‖c t.toNNReal k‖) ≤ M / freqWeight m₂ k := by
    intro k
    refine integral_norm_limit_le (fun j ↦ (u j).meas k) (fun t ↦ hc t.toNNReal k)
      (fun j ↦ (u j).mem_X.1 k) (fun j ↦ ?_) (div_nonneg hM.1 (freqWeight_nonneg m₂ k))
    rw [le_div_iff₀ (freqWeight_pos m₂ k), mul_comm]
    have h1 := (u j).mem_X.2.le_tsum k fun i _ ↦
      mul_nonneg (freqWeight_nonneg m₂ i) (integral_nonneg fun _ ↦ norm_nonneg _)
    exact h1.trans ((normX_le_norm (u j)).trans (hM.2 j))
  have hsumX_c : Summable fun k ↦ freqWeight m₂ k * ∫ t in timeIoo T, ‖c t.toNNReal k‖ :=
    summable_of_sum_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      fun s ↦ sum_weighted_integral_limit_le hM.1 s
        (fun j k ↦ (u j).meas k) (fun k ↦ (hX_mode k).1)
        (fun j k ↦ (u j).mem_X.1 k) (fun k ↦ (hX_mode k).2.1)
        (fun k t ↦ hc t.toNNReal k)
        (Eventually.of_forall fun j ↦
          ((u j).mem_X.2.sum_le_tsum s fun k _ ↦
            mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)).trans
            ((normX_le_norm (u j)).trans (hM.2 j)))
  set Llim : SpaceTimePMX n T m₁ m₂ :=
    ofModeTraj c hc0 hsupp (fun k ↦ (hX_mode k).1) hPM_c (fun k ↦ (hX_mode k).2.1) hsumX_c
  refine ⟨Llim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 4) (by linarith)
  refine ⟨N, fun a ha ↦ ?_⟩
  have hPM_part : normPM m₁ (u a - Llim).toFun ≤ ε / 4 := by
    refine normPM_le (by linarith) fun t k hk ↦ ?_
    have hsub : fourierCoeffDist ((u a - Llim) t) k =
        fourierCoeffDist (u a t) k - c t k := by simp [Llim, fourierCoeffDist_sub]
    rw [toFun_eq_coe, hsub]
    refine le_of_tendsto (((tendsto_const_nhds.sub (hc t k)).norm).const_mul (‖intVec k‖ ^ m₁))
      (eventually_atTop.2 ⟨N, fun b hb ↦ ?_⟩)
    have h3 : ‖u a - u b‖ ≤ ε / 4 := (dist_eq_norm (u a) (u b) ▸ hN a ha b hb).le
    simpa [fourierCoeffDist_sub] using
      (rpow_mul_norm_le_normPM (u a - u b) t hk).trans ((normPM_le_norm _).trans h3)
  have hX_part : normX T m₂ (u a - Llim).toFun ≤ ε / 4 := by
    refine Real.tsum_le_of_sum_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      fun s ↦ ?_
    refine sum_weighted_integral_limit_le (by linarith) s
      (u := fun b k t ↦ fourierCoeffDist ((u a - u b) t.toNNReal) k)
      (c := fun k t ↦ fourierCoeffDist ((u a - Llim) t.toNNReal) k)
      (fun b k ↦ (u a - u b).meas k) (fun k ↦ (u a - Llim).meas k)
      (fun b k ↦ (u a - u b).mem_X.1 k) (fun k ↦ (u a - Llim).mem_X.1 k)
      (fun k t ↦ by
        have hsub : fourierCoeffDist ((u a - Llim) t.toNNReal) k =
            fourierCoeffDist (u a t.toNNReal) k - c t.toNNReal k := by
          simp [Llim, fourierCoeffDist_sub]
        rw [hsub]
        simpa [fourierCoeffDist_sub] using tendsto_const_nhds.sub (hc t.toNNReal k))
      (eventually_atTop.2 ⟨N, fun b hb ↦ ?_⟩)
    have h3 : ‖u a - u b‖ ≤ ε / 4 := (dist_eq_norm (u a) (u b) ▸ hN a ha b hb).le
    exact ((u a - u b).mem_X.2.sum_le_tsum s fun k _ ↦
      mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _)).trans
      ((normX_le_norm (u a - u b)).trans h3)
  rw [dist_eq_norm, norm_def]; linarith

end SpaceTimePMX

end Papers.arxiv_2308_08078
