module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16678.WalshProperties
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Operational Matrices of Integration and Stochastic Integration

This module formalizes Section 3 of Paikaray, Beuria, and Parida (`arXiv:2305.16678`):

* **Lemma 3.3 counterexample (`walshIntMatrixPaper_counterexample`)**: the literal prefactor
  `1 / h = m` printed in Lemma 3.3 (`main.tex:204-206`) for `P` produces
  `(Λ_paper W(η₀))₀ = 2` whereas `∫₀^{1/4} w₀(s) ds = 1/4`.
* **Lemma 3.3 exact deterministic midpoint identity and Walsh operational integration**:
  with the repaired `P = (h / 2) M` (`bpfIntMatrix`),
  `∫₀^{η_j} Φ(s) ds = P Φ(η_j)` (`integral_bpfVec_dyadicMidpoint`),
  `∫₀^{η_j} W(s) ds = Λ W(η_j)` (`integral_walshVec_dyadicMidpoint`), and
  for any `f ∈ L²([0, 1))`, the Walsh projection satisfies
  `∫₀^{η_j} f_m(s) ds = m · Fᵀ P Φ(η_j)` (`integral_walshApprox_dyadicMidpoint`; `main.tex:160`
  writes `Fᵀ P Φ(t)` using the BPF cell-average vector `m F`).
* **Lemma 3.4 stochastic operational integration (`main.tex:216-222`)**:
  using the genuine Brownian Itô integral `hB.itoIntegral` on a filtered Brownian motion
  `hB : IsFilteredPreBrownianReal ℱ B P`, we prove `∫₀^{η_j} Φ(s) dB(s) = P_S Φ(η_j)` `P`-a.s.
  (`itoIntegral_blockPulse_dyadicMidpoint`) and
  `∫₀^{η_j} W(s) dB(s) = Λ_S W(η_j)` `P`-a.s. (`itoIntegral_walshVec_dyadicMidpoint`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2305_16678

private lemma integrable_finset_sum_restrict {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have aux : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      ∫ x, ∑ i ∈ t, f i x ∂μ = ∑ i ∈ t, ∫ x, f i x ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a u ha ih =>
      intro hfu
      simp only [Finset.sum_insert ha]
      have ha_int : Integrable (f a) μ := hfu a (Finset.mem_insert_self a u)
      have hu_int : Integrable (fun x ↦ ∑ i ∈ u, f i x) μ := by
        clear ih ha_int
        have aux2 : ∀ v : Finset ι, (∀ i ∈ v, Integrable (f i) μ) →
            Integrable (fun x ↦ ∑ i ∈ v, f i x) μ := by
          intro v
          induction v using Finset.induction_on with
          | empty => intro _; simp
          | @insert b w hb ihw =>
            intro hfv
            simp only [Finset.sum_insert hb]
            exact (hfv b (Finset.mem_insert_self b w)).add
              (ihw fun i hi ↦ hfv i (Finset.mem_insert_of_mem hi))
        exact aux2 u fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi)
      rw [integral_add ha_int hu_int, ih fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi)]
  exact aux s hf

/-! ### Lemma 3.3: Counterexample to `P = (1/h) M` and Repaired Integration Matrix `P = (h/2) M` -/

/-- **Counterexample to Lemma 3.3 printed prefactor (`main.tex:204-206`,
`README.md#formalization-notes`)**:
Using the printed formula `P = (1/h) M = m M` (with `m = 2`, `k = 1`), evaluating
`(Λ_paper W(η₀))₀` at the midpoint `η₀ = 1/4` gives `2` whereas the exact integral
`∫₀^{1/4} w₀(s) ds` is `1/4`. -/
theorem walshIntMatrixPaper_counterexample :
    (walshIntMatrixPaper 1 *ᵥ walshVec 2 (dyadicMidpoint 2 0)) 0 = 2 ∧
      (∫ s in (0 : ℝ)..dyadicMidpoint 2 0, walsh 0 s) = 1 / 4 := by
  constructor
  · have hW0_0 : walsh 0 (dyadicMidpoint (2 ^ 1) 0) = 1 := walsh_zero _
    have hW0_1 : walsh 0 (dyadicMidpoint (2 ^ 1) 1) = 1 := walsh_zero _
    have h1a : dyadicMidpoint (2 ^ 1) 0 = 1 / 4 := by norm_num [dyadicMidpoint_def]
    have h1b : dyadicMidpoint (2 ^ 1) 1 = 3 / 4 := by norm_num [dyadicMidpoint_def]
    have hW1_0 : walsh 1 (dyadicMidpoint (2 ^ 1) 0) = 1 := by
      have hmem : dyadicMidpoint (2 ^ 1) 0 ∈ Ioo (((0 : ℕ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ))
          (((0 + 1 : ℕ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) := by
        rw [h1a]; norm_num
      rw [walsh_on_dyadicIoo (n := 1) (k := 1) (j := 0) (by norm_num) hmem]
      simp
    have hW1_1 : walsh 1 (dyadicMidpoint (2 ^ 1) 1) = -1 := by
      have hmem : dyadicMidpoint (2 ^ 1) 1 ∈ Ioo (((1 : ℕ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ))
          (((1 + 1 : ℕ) : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) := by
        rw [h1b]; norm_num
      rw [walsh_on_dyadicIoo (n := 1) (k := 1) (j := 1) (by norm_num) hmem]
      simp
    have h20 : dyadicMidpoint 2 0 = dyadicMidpoint (2 ^ 1) 0 := by norm_num [dyadicMidpoint_def]
    have hsum2 : ∀ g : Fin (2 ^ 1) → ℝ,
        (∑ x : Fin (2 ^ 1), g x) = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := fun g ↦ by
      rw [← (finCongr (by decide : 2 = 2 ^ 1)).sum_comp g, Fin.sum_univ_two]; rfl
    simp only [Matrix.mulVec, dotProduct, walshIntMatrixPaper_def,
      Matrix.smul_apply, Matrix.mul_apply, walshMatrix_apply, bpfIntMatrixPaper_apply,
      walshVec_apply, smul_eq_mul, Fin.val_zero]
    rw [hsum2]
    simp_rw [hsum2]
    rw [h20, hW0_0, hW0_1, hW1_0, hW1_1]
    norm_num
  · simp [walsh_zero, dyadicMidpoint_def]
    norm_num

/-- Exact midpoint integral of a Block Pulse Function `φ_i` up to `η_j = (2j + 1) / (2m)`:
`∫₀^{η_j} φ_i(s) ds = P_{ij}` (with the repaired `P = (h / 2) M`). -/
theorem integral_blockPulse_dyadicMidpoint {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    ∫ s in (0 : ℝ)..dyadicMidpoint m j.1, blockPulse m i.1 s = bpfIntMatrix m i j := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set a : ℝ := (i.1 : ℝ) / (m : ℝ)
  set b : ℝ := ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ)
  set η : ℝ := dyadicMidpoint m j.1
  have hη_nonneg : 0 ≤ η := dyadicMidpoint_nonneg m j.1
  have ha_nonneg : 0 ≤ a := by positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hm'.le
  have hη_mem := dyadicMidpoint_mem_Ioo (j := j.1) hm
  have hcongr_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 η)),
      blockPulse m i.1 s = (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) s := by
    have hnot : ∀ᵐ s : ℝ, s ≠ a ∧ s ≠ b := by
      have ha_ae : ∀ᵐ s : ℝ, s ≠ a := by rw [ae_iff]; simp
      have hb_ae : ∀ᵐ s : ℝ, s ≠ b := by rw [ae_iff]; simp
      exact ha_ae.and hb_ae
    filter_upwards [ae_restrict_of_ae hnot] with s ⟨hsa, hsb⟩
    simp only [blockPulse_def, Set.indicator_apply, Set.mem_Ioc]
    change (if a ≤ s ∧ s < b then (1 : ℝ) else 0) = if a < s ∧ s ≤ b then 1 else 0
    by_cases h1 : a ≤ s <;> by_cases h2 : s < b
    · have hlt : a < s := lt_of_le_of_ne h1 (Ne.symm hsa)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlt, h2.le⟩ h)]
    · have hnb : ¬(s ≤ b) := fun h ↦ h2 (lt_of_le_of_ne h hsb)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnb)]
    · have hna : ¬(a < s) := fun h ↦ h1 h.le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hna)]
    · have hna : ¬(a < s) := fun h ↦ h1 h.le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hna)]
  have hcongr_mem : ∀ᵐ s, s ∈ Ioc 0 η →
      blockPulse m i.1 s = (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) s :=
    (ae_restrict_iff' measurableSet_Ioc).mp hcongr_ae
  rw [intervalIntegral.integral_of_le hη_nonneg, setIntegral_congr_ae measurableSet_Ioc hcongr_mem,
    setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Ioc,
    max_eq_left ha_nonneg]
  simp only [bpfIntMatrix_apply]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have hbη : b ≤ η := by
      have h1 : b ≤ (j.1 : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij) hm'.le
      exact le_trans h1 hη_mem.1.le
    rw [min_eq_left hbη, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hne : i.1 ≠ j.1 := hij.ne
    simp only [hne, hij, ↓reduceIte]
    dsimp only [a, b]
    push_cast
    field_simp
    ring
  · have hη_eq : η = dyadicMidpoint m i.1 := by rw [hij]
    have hη_mem_i := dyadicMidpoint_mem_Ioo (j := i.1) hm
    rw [← hη_eq] at hη_mem_i
    rw [min_eq_right hη_mem_i.2.le, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hη_mem_i.1.le)]
    simp only [hij, ↓reduceIte, mul_one]
    dsimp only [a, η]
    rw [dyadicMidpoint_def]
    push_cast
    field_simp
    ring
  · have hηa : η ≤ a := by
      have h1 : ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ) ≤ a :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij) hm'.le
      exact le_trans hη_mem.2.le h1
    have hempty : Ioc a (min b η) = ∅ := Set.Ioc_eq_empty (not_lt.mpr (min_le_of_right_le hηa))
    rw [hempty, setIntegral_empty]
    have hne : i.1 ≠ j.1 := hij.ne'
    have hlt : ¬(i.1 < j.1) := not_lt.mpr hij.le
    simp [hne, hlt]

lemma intervalIntegrable_blockPulse (m i : ℕ) (a b : ℝ) :
    IntervalIntegrable (blockPulse m i) volume a b := by
  have hm : Measurable (blockPulse m i) := by
    have h : blockPulse m i =
        (Ico ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t; rw [blockPulse_def, Set.indicator_apply]; rfl
    rw [h]
    exact measurable_const.indicator measurableSet_Ico
  have hbdd : ∀ t, ‖blockPulse m i t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [blockPulse_def]; split_ifs <;> norm_num
  exact ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall hbdd),
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)⟩

/-- Equation (4) (`main.tex:152-155`) at every dyadic midpoint `η_j`:
`∫₀^{η_j} Φ(s) ds = P Φ(η_j)` (componentwise). -/
theorem integral_bpfVec_dyadicMidpoint {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (fun i : Fin m ↦ ∫ s in (0 : ℝ)..dyadicMidpoint m j.1, bpfVec m s i) =
      bpfIntMatrix m *ᵥ bpfVec m (dyadicMidpoint m j.1) := by
  ext i
  simp only [bpfVec_apply, Matrix.mulVec, dotProduct]
  rw [integral_blockPulse_dyadicMidpoint hm i j, Finset.sum_eq_single j]
  · have hmem := dyadicMidpoint_mem_Ioo (j := j.1) hm
    rw [blockPulse_eq_one_of_mem ⟨hmem.1.le, hmem.2⟩, mul_one]
  · intro l _ hlj
    have hmem := dyadicMidpoint_mem_Ioo (j := j.1) hm
    rw [blockPulse_eq_zero_of_ne hm (fun h ↦ hlj (Fin.ext h)) ⟨hmem.1.le, hmem.2⟩, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Repaired Lemma 3.3** (`main.tex:202-207`):
For `m = 2^k`, at every dyadic midpoint `η_j` (`j < 2^k`), the integral of the Walsh vector
equals `∫₀^{η_j} W(s) ds = Λ W(η_j)`, where `Λ = (1/m) T_W P T_W` (`walshIntMatrix k`). -/
theorem integral_walshVec_dyadicMidpoint (k : ℕ) (j : Fin (2 ^ k)) :
    (fun i : Fin (2 ^ k) ↦ ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, walshVec (2 ^ k) s i) =
      walshIntMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) := by
  ext i
  have hm : 0 < 2 ^ k := by positivity
  have hη := dyadicMidpoint_mem_Ioo (j := j.1) hm
  have hη_nonneg : 0 ≤ dyadicMidpoint (2 ^ k) j.1 := dyadicMidpoint_nonneg (2 ^ k) j.1
  have hη_lt1 : dyadicMidpoint (2 ^ k) j.1 < 1 := lt_of_lt_of_le hη.2 (by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt j.2)
  have hae : ∀ᵐ s, s ∈ Ioc 0 (dyadicMidpoint (2 ^ k) j.1) →
      walsh i.1 s = (walshMatrix k *ᵥ bpfVec (2 ^ k) s) i := by
    have hfin : ∀ᵐ s : ℝ, ∀ r : ℕ, s ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [ae_all_iff]
      intro r
      rw [ae_iff]; simp
    filter_upwards [hfin] with s hs_ne hs
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_lt hs.2 hη_lt1⟩
    have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    set r : ℕ := ⌊s * ((2 ^ k : ℕ) : ℝ)⌋₊
    have hr_lt : r < 2 ^ k := (Nat.floor_lt (mul_nonneg hs01.1.le hpow.le)).mpr (by
      nlinarith [hs01.2])
    have hs_Ioo : s ∈ Ioo ((r : ℝ) / ((2 ^ k : ℕ) : ℝ))
        (((r + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
      constructor
      · have hle : (r : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ s :=
          (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hs01.1.le hpow.le))
        exact lt_of_le_of_ne hle (hs_ne r).symm
      · rw [lt_div_iff₀ hpow, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (s * ((2 ^ k : ℕ) : ℝ))
    have hW := walshVec_eq_walshMatrix_mulVec_bpfVec k hr_lt hs_Ioo
    simpa only [walshVec_apply] using congrFun hW i
  have hint_sum : ∀ l : Fin (2 ^ k),
      Integrable (fun s ↦ walshMatrix k i l * bpfVec (2 ^ k) s l)
        (volume.restrict (Ioc 0 (dyadicMidpoint (2 ^ k) j.1))) := fun l ↦ by
    simpa only [bpfVec_apply] using
      ((intervalIntegrable_blockPulse (2 ^ k) l.1 0 (dyadicMidpoint (2 ^ k) j.1)).1).const_mul _
  calc ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, walshVec (2 ^ k) s i
      = ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1), walsh i.1 s := by
        simp only [walshVec_apply]
        exact intervalIntegral.integral_of_le hη_nonneg
    _ = ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1),
          ∑ l : Fin (2 ^ k), walshMatrix k i l * bpfVec (2 ^ k) s l := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hae] with s hs hs_mem
        simpa [Matrix.mulVec, dotProduct] using hs hs_mem
    _ = ∑ l : Fin (2 ^ k),
          ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1), walshMatrix k i l * bpfVec (2 ^ k) s l :=
        integrable_finset_sum_restrict Finset.univ _ _ fun l _ ↦ hint_sum l
    _ = ∑ l : Fin (2 ^ k), walshMatrix k i l *
          ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, bpfVec (2 ^ k) s l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← intervalIntegral.integral_of_le hη_nonneg, intervalIntegral.integral_const_mul]
    _ = (walshMatrix k *ᵥ (bpfIntMatrix (2 ^ k) *ᵥ
          bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))) i := by
        have hvec := integral_bpfVec_dyadicMidpoint hm j
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl := congrFun hvec l
        simp only [Matrix.mulVec, dotProduct] at hl
        rw [hl]
    _ = (walshIntMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) i := by
        rw [walshIntMatrix_def, Matrix.smul_mulVec, walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hsq : walshMatrix k * bpfIntMatrix (2 ^ k) * (walshMatrix k * walshMatrix k) =
            ((2 ^ k : ℕ) : ℝ) • (walshMatrix k * bpfIntMatrix (2 ^ k)) := by
          rw [walshMatrix_mul_self, Matrix.mul_smul, Matrix.mul_one]
        have hassoc : walshMatrix k * bpfIntMatrix (2 ^ k) * walshMatrix k * walshMatrix k =
            walshMatrix k * bpfIntMatrix (2 ^ k) * (walshMatrix k * walshMatrix k) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hsq, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec]
        have hinv : ((2 ^ k : ℝ)⁻¹) * ((2 ^ k : ℕ) : ℝ) = 1 := by
          push_cast; exact inv_mul_cancel₀ (by positivity)
        rw [hinv, one_smul]

/-- Midpoint integration of the `m`-term Walsh approximation `f_m(t)` (`m = 2^k`, `main.tex:160`):
`∫₀^{η_j} f_m(s) ds = m · Fᵀ P Φ(η_j)`. (`main.tex:160` writes `Fᵀ P Φ(t)` using the BPF
cell-average vector `F_BPF = m F`, whereas `main.tex:114` defines `F_i = ∫_{ih}^{(i+1)h} f(s) ds`.)
-/
theorem integral_walshApprox_dyadicMidpoint {k : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (j : Fin (2 ^ k)) :
    ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, walshApprox (2 ^ k) f s =
      ((2 ^ k : ℕ) : ℝ) * dotProduct (bpfSubintVec (2 ^ k) f)
        (bpfIntMatrix (2 ^ k) *ᵥ bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
  have hm : 0 < 2 ^ k := by positivity
  have hη := dyadicMidpoint_mem_Ioo (j := j.1) hm
  have hη_nonneg : 0 ≤ dyadicMidpoint (2 ^ k) j.1 := dyadicMidpoint_nonneg (2 ^ k) j.1
  have hcongr : (fun s ↦ walshApprox (2 ^ k) f s) =
      fun s ↦ ∑ i : Fin (2 ^ k), walshCoeff f i.1 * walsh i.1 s := funext fun s ↦ by
    rw [walshApprox_def, ← Fin.sum_univ_eq_sum_range]
  have hint_term : ∀ i : Fin (2 ^ k),
      Integrable (fun s ↦ walshCoeff f i.1 * walsh i.1 s)
        (volume.restrict (Ioc 0 (dyadicMidpoint (2 ^ k) j.1))) := fun i ↦
    ((intervalIntegrable_walsh i.1 0 (dyadicMidpoint (2 ^ k) j.1)).1).const_mul _
  calc ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, walshApprox (2 ^ k) f s
      = ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1),
          ∑ i : Fin (2 ^ k), walshCoeff f i.1 * walsh i.1 s := by
        rw [hcongr, intervalIntegral.integral_of_le hη_nonneg]
    _ = ∑ i : Fin (2 ^ k),
          ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1), walshCoeff f i.1 * walsh i.1 s :=
        integrable_finset_sum_restrict Finset.univ _ _ fun i _ ↦ hint_term i
    _ = ∑ i : Fin (2 ^ k), walshCoeff f i.1 *
          ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, walshVec (2 ^ k) s i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [walshVec_apply]
        rw [← intervalIntegral.integral_of_le hη_nonneg, intervalIntegral.integral_const_mul]
    _ = dotProduct (fun i : Fin (2 ^ k) ↦ walshCoeff f i.1)
          (walshIntMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
        have hvec := integral_walshVec_dyadicMidpoint k j
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [congrFun hvec i]
    _ = dotProduct (walshMatrix k *ᵥ bpfSubintVec (2 ^ k) f)
          (walshIntMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
        congr 1
        ext i
        exact walshCoeff_eq_walshMatrix_mulVec hf i
    _ = ((2 ^ k : ℕ) : ℝ) * dotProduct (bpfSubintVec (2 ^ k) f)
          (bpfIntMatrix (2 ^ k) *ᵥ bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
        rw [walshIntMatrix_def, Matrix.smul_mulVec, walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη,
          Matrix.mulVec_mulVec]
        have hassoc : walshMatrix k * bpfIntMatrix (2 ^ k) * walshMatrix k * walshMatrix k =
            walshMatrix k * bpfIntMatrix (2 ^ k) * (walshMatrix k * walshMatrix k) := by
          simp only [Matrix.mul_assoc]
        have hsq : walshMatrix k * bpfIntMatrix (2 ^ k) * (walshMatrix k * walshMatrix k) =
            ((2 ^ k : ℕ) : ℝ) • (walshMatrix k * bpfIntMatrix (2 ^ k)) := by
          rw [walshMatrix_mul_self, Matrix.mul_smul, Matrix.mul_one]
        rw [hassoc, hsq, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec,
          show ((2 ^ k : ℝ)⁻¹) * ((2 ^ k : ℕ) : ℝ) = 1 by
            push_cast; exact inv_mul_cancel₀ (by positivity),
          one_smul, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
          ← Matrix.mulVec_transpose, walshMatrix_transpose, Matrix.mulVec_mulVec,
          walshMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul]

/-! ### Lemma 3.4: Stochastic Operational Matrix of Integration via Genuine Itô Integrals -/

private lemma measurable_blockPulse (m i : ℕ) : Measurable (blockPulse m i) := by
  have h : blockPulse m i =
      (Ico ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; rw [blockPulse_def, Set.indicator_apply]; rfl
  rw [h]
  exact measurable_const.indicator measurableSet_Ico

private lemma timeMeasure_singleton_eq_zero (T x : ℝ≥0) :
    timeMeasure T ({x} : Set ℝ≥0) = 0 := by
  have hpre : NNReal.toReal ⁻¹' ({(x : ℝ)} : Set ℝ) = ({x} : Set ℝ≥0) := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, NNReal.coe_inj]
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ {(x : ℝ)}) (map_coe_timeMeasure T)
  rw [Measure.map_apply NNReal.continuous_coe.measurable (MeasurableSet.singleton _), hpre] at hmap
  rw [hmap, Measure.restrict_apply (MeasurableSet.singleton _)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

lemma isStronglyPredictable_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ → ℝ} (hg : Measurable g) :
    IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) :=
  (hg.comp continuous_subtype_val.measurable).stronglyMeasurable.comp_measurable
    ℱ.measurable_fst_predictable

lemma brownianIntegrable_of_bound_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ t : ℝ, |g t| ≤ C) :
    BrownianIntegrable ℱ P (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) := by
  have hsp := isStronglyPredictable_det ℱ hg
  refine ⟨hsp, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hfinite : IsFiniteMeasure ((timeMeasure T).prod P) := by
    constructor
    rw [Measure.prod_apply MeasurableSet.univ]
    simp only [Set.preimage_univ, lintegral_const]
    rw [timeMeasure_univ]
    exact ENNReal.mul_lt_top (measure_lt_top P _) ENNReal.coe_lt_top
  refine MemLp.of_bound
    ((hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hp : |Function.uncurry (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) p| ≤ C := hC (p.1 : ℝ)
  simpa only [Real.norm_eq_abs] using hp

private lemma ae_prod_fst_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure ℝ≥0} {P : Measure Ω} [IsFiniteMeasure P]
    {S : Set ℝ≥0} (_hS_meas : MeasurableSet S) (hS_ae : ∀ᵐ s ∂μ, s ∈ S) :
    ∀ᵐ p ∂(μ.prod P), p.1 ∈ S := by
  rw [ae_iff]
  have hset : {p : ℝ≥0 × Ω | p.1 ∉ S} = Sᶜ ×ˢ Set.univ := by
    ext ⟨s, ω⟩; simp
  rw [hset, Measure.prod_prod]
  have h0 : μ Sᶜ = 0 := by
    rw [ae_iff] at hS_ae
    exact hS_ae
  rw [h0, zero_mul]

lemma brownianIntegrable_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩
  | @insert a t ha ih =>
    have ha' := hH a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using ha'.add ht'

/-- **Equation (5) (`main.tex:162-171`) at every dyadic midpoint `η_j`**:
For a genuine filtered Brownian motion `hB : IsFilteredPreBrownianReal ℱ B P` with `P`-a.s.
continuous paths, the Brownian Itô integral of the `i`-th Block Pulse Function `φ_i` up to `η_j`
equals `(P_S)_{ij} = (P_S Φ(η_j))_i` `P`-almost surely. -/
theorem itoIntegral_blockPulse_dyadicMidpoint {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    (fun ω ↦ hB.itoIntegral (fun (s : ℝ≥0) _ ↦ blockPulse m i.1 (s : ℝ))
      (dyadicMidpointNN m j.1) ω) =ᵐ[P] fun ω ↦ bpfStochIntMatrix B m ω i j := by
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  set a : ℝ≥0 := dyadicGridNN m i.1
  set b : ℝ≥0 := dyadicGridNN m (i.1 + 1)
  set τ : ℕ → ℝ≥0 := fun r ↦ if r = 0 then a else b
  have hτ0 : τ 0 = a := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hτ1 : τ 1 = b := ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero
  have hτ : MonotoneOn τ (Set.Iic 1) := by
    intro r₁ _ r₂ _ hr
    dsimp only [τ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rw [← NNReal.coe_le_coe]
      dsimp only [a, b]
      rw [coe_dyadicGridNN, coe_dyadicGridNN]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) (by positivity)
    · omega
    · exact le_rfl
  set coeff : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hcoeff_sm : ∀ r < 1, StronglyMeasurable[ℱ (τ r)] (coeff r) := fun _ _ ↦
    stronglyMeasurable_const
  have hcoeff_lp : ∀ r < 1, MemLp (coeff r) 2 P := fun _ _ ↦ memLp_const 1
  have hhold_bi : BrownianIntegrable ℱ P (simpleHolding τ 1 coeff) :=
    brownianIntegrable_simpleHolding hcoeff_sm hcoeff_lp
  have hbp_sp : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse m i.1 (s : ℝ)) :=
    isStronglyPredictable_det ℱ (measurable_blockPulse m i.1)
  have heq_tm : ∀ T : ℝ≥0,
      Function.uncurry (simpleHolding τ 1 coeff) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse m i.1 (s : ℝ)) := by
    intro T
    have ha_null : (timeMeasure T) ({a} : Set ℝ≥0) = 0 := timeMeasure_singleton_eq_zero T a
    have hb_null : (timeMeasure T) ({b} : Set ℝ≥0) = 0 := timeMeasure_singleton_eq_zero T b
    have ha' : ∀ᵐ s ∂(timeMeasure T), s ≠ a := by
      rw [ae_iff]
      convert ha_null using 2
      ext s; simp
    have hb' : ∀ᵐ s ∂(timeMeasure T), s ≠ b := by
      rw [ae_iff]
      convert hb_null using 2
      ext s; simp
    have htime_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ {x : ℝ≥0 | x ≠ a ∧ x ≠ b} :=
      ha'.and hb'
    have hmeas_set : MeasurableSet {x : ℝ≥0 | x ≠ a ∧ x ≠ b} :=
      ((measurableSet_singleton a).compl).inter ((measurableSet_singleton b).compl)
    have hprod_ae := ae_prod_fst_mem (P := P) hmeas_set htime_ae
    filter_upwards [hprod_ae] with ⟨s, ω⟩ ⟨hsa, hsb⟩
    simp only [Function.uncurry_apply_pair, simpleHolding_def, Finset.sum_range_one,
      Set.indicator_apply, Set.mem_Ioc, blockPulse_def, coeff]
    rw [show (0 + 1 : ℕ) = 1 from rfl, hτ0, hτ1]
    change (if a < s ∧ s ≤ b then (1 : ℝ) else 0) =
      if (i.1 : ℝ) / (m : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) then 1 else 0
    have ha_coe : (a : ℝ) = (i.1 : ℝ) / (m : ℝ) := coe_dyadicGridNN m i.1
    have hb_coe : (b : ℝ) = ((i.1 + 1 : ℕ) : ℝ) / (m : ℝ) := coe_dyadicGridNN m (i.1 + 1)
    have hne_a : (s : ℝ) ≠ (a : ℝ) := fun h ↦ hsa (Subtype.ext h)
    have hne_b : (s : ℝ) ≠ (b : ℝ) := fun h ↦ hsb (Subtype.ext h)
    rw [← ha_coe, ← hb_coe]
    have hiff : (a < s ∧ s ≤ b) ↔ ((a : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < (b : ℝ)) := by
      simp only [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.le, lt_of_le_of_ne h2 hne_b⟩
      · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 hne_a.symm, h2.le⟩
    by_cases hp : a < s ∧ s ≤ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hp) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hp)]
  have hind1 : hB.itoIntegral (simpleHolding τ 1 coeff) ≡ᵐ[P] simpleGains τ 1 coeff B :=
    hB.itoIntegral_simpleHolding_indist hc hτ hcoeff_sm hcoeff_lp
  have hind2 : hB.itoIntegral (simpleHolding τ 1 coeff) ≡ᵐ[P]
      hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse m i.1 (s : ℝ)) :=
    hB.itoIntegral_congr_indist hc hhold_bi hbp_sp heq_tm
  have hind : hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse m i.1 (s : ℝ)) ≡ᵐ[P]
      simpleGains τ 1 coeff B := hind2.symm.trans hind1
  filter_upwards [hind] with ω hω
  rw [hω (dyadicMidpointNN m j.1)]
  simp only [simpleGains_def, Finset.sum_range_one, coeff, one_mul, bpfStochIntMatrix_apply]
  rw [show (0 + 1 : ℕ) = 1 from rfl, hτ0, hτ1]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hη_mem := dyadicMidpoint_mem_Ioo (j := j.1) hm
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have hb_le : b ≤ dyadicMidpointNN m j.1 := by
      rw [← NNReal.coe_le_coe]
      dsimp only [b]
      rw [coe_dyadicGridNN, coe_dyadicMidpointNN]
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hij) hm'.le) hη_mem.1.le
    have ha_le : a ≤ dyadicMidpointNN m j.1 := le_trans (by
      rw [← NNReal.coe_le_coe]
      dsimp only [a, b]
      rw [coe_dyadicGridNN, coe_dyadicGridNN]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hm'.le) hb_le
    rw [min_eq_left hb_le, min_eq_left ha_le]
    have h1 : ¬(j.1 < i.1) := by omega
    have h2 : i.1 ≠ j.1 := hij.ne
    simp [h1, h2, a, b]
  · have hη_mem_i := dyadicMidpoint_mem_Ioo (j := i.1) hm
    have hη_mem_j : dyadicMidpoint m j.1 ∈
        Ioo ((i.1 : ℝ) / (m : ℝ)) (((i.1 + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      simpa only [hij] using hη_mem_i
    have ha_le : a ≤ dyadicMidpointNN m j.1 := by
      rw [← NNReal.coe_le_coe]
      dsimp only [a]
      rw [coe_dyadicGridNN, coe_dyadicMidpointNN]
      exact hη_mem_j.1.le
    have hη_le : dyadicMidpointNN m j.1 ≤ b := by
      rw [← NNReal.coe_le_coe]
      dsimp only [b]
      rw [coe_dyadicGridNN, coe_dyadicMidpointNN]
      exact hη_mem_j.2.le
    rw [min_eq_right hη_le, min_eq_left ha_le]
    simp [hij, a]
  · have hη_le_a : dyadicMidpointNN m j.1 ≤ a := by
      rw [← NNReal.coe_le_coe]
      dsimp only [a]
      rw [coe_dyadicGridNN, coe_dyadicMidpointNN]
      exact le_trans hη_mem.2.le
        (div_le_div_of_nonneg_right (by exact_mod_cast hij) hm'.le)
    have hη_le_b : dyadicMidpointNN m j.1 ≤ b := le_trans hη_le_a (by
      rw [← NNReal.coe_le_coe]
      dsimp only [a, b]
      rw [coe_dyadicGridNN, coe_dyadicGridNN]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hm'.le)
    rw [min_eq_right hη_le_b, min_eq_right hη_le_a, sub_self]
    simp [hij]

lemma itoIntegral_finset_sum_indist {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    hB.itoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hB.itoIntegral (H i) t ω := by
  classical
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simpa [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 from rfl] using
      hB.itoIntegral_zero_indist hc
  | @insert a s ha ih =>
    have hHa : BrownianIntegrable ℱ P (H a) := hH a (Finset.mem_insert_self a s)
    have hHs : ∀ i ∈ s, BrownianIntegrable ℱ P (H i) :=
      fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hsum_bi := brownianIntegrable_finset_sum s H hHs
    have hadd := hB.itoIntegral_add_indist hc hHa hsum_bi
    have hsplit : (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) =
        H a + fun t ω ↦ ∑ i ∈ s, H i t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hsplit]
    have hind : (fun t ω ↦ hB.itoIntegral (H a) t ω +
          hB.itoIntegral (fun t' ω' ↦ ∑ i ∈ s, H i t' ω') t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ i ∈ insert a s, hB.itoIntegral (H i) t ω := by
      filter_upwards [ih hHs] with ω hω
      intro t
      simp only [Finset.sum_insert ha]
      rw [hω t]
    exact hadd.trans hind

/-- **Lemma 3.4** (`main.tex:216-222`):
For a genuine filtered Brownian motion `hB : IsFilteredPreBrownianReal ℱ B P` with `P`-a.s.
continuous paths and `m = 2^k`, at every dyadic midpoint `η_j` (`j < 2^k`), the Brownian Itô
integral of the Walsh vector satisfies `∫₀^{η_j} W(s) dB(s) = Λ_S W(η_j)` `P`-almost surely,
where `Λ_S = (1 / m) T_W P_S T_W`. -/
theorem itoIntegral_walshVec_dyadicMidpoint {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (k : ℕ) (i j : Fin (2 ^ k)) :
    (fun ω ↦ hB.itoIntegral (fun (s : ℝ≥0) _ ↦ walshVec (2 ^ k) (s : ℝ) i)
      (dyadicMidpointNN (2 ^ k) j.1) ω) =ᵐ[P]
      fun ω ↦ (walshStochIntMatrix B k ω *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) i := by
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm : 0 < 2 ^ k := by positivity
  set S : ℝ≥0 := dyadicMidpointNN (2 ^ k) j.1
  have hη := dyadicMidpoint_mem_Ioo (j := j.1) hm
  have hj_le : ((j.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt j.2
  have hS_lt1 : (S : ℝ) < 1 := by
    dsimp only [S]
    rw [coe_dyadicMidpointNN]
    exact lt_of_lt_of_le hη.2 hj_le
  have hW_bi : BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ walshVec (2 ^ k) (s : ℝ) i) := by
    simpa only [walshVec_apply] using
      brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P) (measurable_walsh i.1) 1
        fun s ↦ abs_walsh_le_one i.1 s
  set W_cut : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ S then walshVec (2 ^ k) (s : ℝ) i else 0
  have hW_cut_bi : BrownianIntegrable ℱ P W_cut := hW_bi.ite_le_const S
  set H_bp : Fin (2 ^ k) → ℝ≥0 → Ω → ℝ :=
    fun l s _ ↦ walshMatrix k i l * blockPulse (2 ^ k) l.1 (s : ℝ)
  have hH_bi : ∀ l : Fin (2 ^ k), BrownianIntegrable ℱ P (H_bp l) := fun l ↦ by
    refine brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P)
      ((measurable_blockPulse (2 ^ k) l.1).const_mul _) 1 fun s ↦ ?_
    rw [abs_mul]
    have hw : |walshMatrix k i l| ≤ 1 := by
      simpa only [walshMatrix_apply] using abs_walsh_le_one i.1 _
    have hbp : |blockPulse (2 ^ k) l.1 s| ≤ 1 := by
      rw [blockPulse_def]; split_ifs <;> norm_num
    nlinarith [abs_nonneg (walshMatrix k i l), abs_nonneg (blockPulse (2 ^ k) l.1 s)]
  set H_bp_cut : Fin (2 ^ k) → ℝ≥0 → Ω → ℝ :=
    fun l s ω ↦ if s ≤ S then H_bp l s ω else 0
  have hH_cut_bi : ∀ l : Fin (2 ^ k), BrownianIntegrable ℱ P (H_bp_cut l) :=
    fun l ↦ (hH_bi l).ite_le_const S
  have hsum_cut_sp : IsStronglyPredictable ℱ (fun s ω ↦ ∑ l : Fin (2 ^ k), H_bp_cut l s ω) :=
    (brownianIntegrable_finset_sum Finset.univ H_bp_cut fun l _ ↦ hH_cut_bi l).isStronglyPredictable
  have heq_tm : ∀ T : ℝ≥0,
      Function.uncurry W_cut =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω ↦ ∑ l : Fin (2 ^ k), H_bp_cut l s ω) := by
    intro T
    have hfin : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T),
        ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [ae_all_iff]
      intro r
      by_cases hr_nonneg : 0 ≤ (r : ℝ) / ((2 ^ k : ℕ) : ℝ)
      · set x : ℝ≥0 := ⟨(r : ℝ) / ((2 ^ k : ℕ) : ℝ), hr_nonneg⟩
        have hx := timeMeasure_singleton_eq_zero T x
        rw [ae_iff]
        convert hx using 2
        ext s
        simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      · refine Filter.Eventually.of_forall fun s h ↦ hr_nonneg (h ▸ s.2)
    have hgt0 : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), 0 < (s : ℝ) := by
      have h0 := timeMeasure_singleton_eq_zero T 0
      rw [ae_iff]
      convert h0 using 2
      ext s
      simp only [Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext (le_antisymm h s.2), fun h ↦ h ▸ le_rfl⟩
    set goodSet : Set ℝ≥0 :=
      {s : ℝ≥0 | 0 < (s : ℝ) ∧ ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ)}
    have hgood_meas : MeasurableSet goodSet := by
      have h1 : MeasurableSet {s : ℝ≥0 | 0 < (s : ℝ)} :=
        measurableSet_lt measurable_const NNReal.continuous_coe.measurable
      have h2 : MeasurableSet {s : ℝ≥0 | ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ)} := by
        rw [show {s : ℝ≥0 | ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ)} =
            ⋂ r : ℕ, ((↑) : ℝ≥0 → ℝ) ⁻¹' ({(r : ℝ) / ((2 ^ k : ℕ) : ℝ)}ᶜ) by ext; simp]
        exact MeasurableSet.iInter fun r ↦
          ((measurableSet_singleton _).compl).preimage NNReal.continuous_coe.measurable
      exact h1.inter h2
    have hgood_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ goodSet := hgt0.and hfin
    have hprod_ae := ae_prod_fst_mem (P := P) hgood_meas hgood_ae
    filter_upwards [hprod_ae] with ⟨s, ω⟩ ⟨hs_pos, hs_ne⟩
    simp only [Function.uncurry_apply_pair, W_cut, H_bp_cut, H_bp, walshVec_apply]
    by_cases hsS : s ≤ S
    · simp only [hsS, ↓reduceIte]
      have hs_lt1 : (s : ℝ) < 1 := lt_of_le_of_lt hsS hS_lt1
      have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      set r : ℕ := ⌊(s : ℝ) * ((2 ^ k : ℕ) : ℝ)⌋₊
      have hr_lt : r < 2 ^ k := (Nat.floor_lt (mul_nonneg hs_pos.le hpow.le)).mpr (by
        nlinarith [hs_lt1])
      have hs_Ioo : (s : ℝ) ∈ Ioo ((r : ℝ) / ((2 ^ k : ℕ) : ℝ))
          (((r + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
        constructor
        · have hle : (r : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (s : ℝ) :=
            (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hs_pos.le hpow.le))
          exact lt_of_le_of_ne hle (hs_ne r).symm
        · rw [lt_div_iff₀ hpow, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one ((s : ℝ) * ((2 ^ k : ℕ) : ℝ))
      have hW := walshVec_eq_walshMatrix_mulVec_bpfVec k hr_lt hs_Ioo
      simpa [Matrix.mulVec, dotProduct, bpfVec_apply] using congrFun hW i
    · simp [hsS]
  have hcut_W : hB.itoIntegral W_cut ≡ᵐ[P]
      fun t ω ↦ hB.itoIntegral (fun (s : ℝ≥0) _ ↦ walshVec (2 ^ k) (s : ℝ) i) (min t S) ω :=
    hB.itoIntegral_indicator_Iic_indist hc hW_bi S
  have hcongr := hB.itoIntegral_congr_indist hc hW_cut_bi hsum_cut_sp heq_tm
  have hsum := itoIntegral_finset_sum_indist hB hc Finset.univ H_bp_cut
    fun l _ ↦ hH_cut_bi l
  have hterm_ind : ∀ l : Fin (2 ^ k), hB.itoIntegral (H_bp_cut l) ≡ᵐ[P]
      fun t ω ↦ walshMatrix k i l *
        hB.itoIntegral (fun (s : ℝ≥0) _ ↦ blockPulse (2 ^ k) l.1 (s : ℝ)) (min t S) ω := by
    intro l
    have h1 := hB.itoIntegral_indicator_Iic_indist hc (hH_bi l) S
    have hbp_bi : BrownianIntegrable ℱ P
        (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse (2 ^ k) l.1 (s : ℝ)) :=
      brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P) (measurable_blockPulse (2 ^ k) l.1) 1
        fun s ↦ by rw [blockPulse_def]; split_ifs <;> norm_num
    have h2 := hB.itoIntegral_const_mul_indist hc hbp_bi (walshMatrix k i l)
    filter_upwards [h1, h2] with ω hω1 hω2
    intro t
    have h1' : hB.itoIntegral (fun s ω ↦ if s ≤ S then H_bp l s ω else 0) t ω =
        hB.itoIntegral (H_bp l) (min t S) ω := hω1 t
    have h2' : hB.itoIntegral (H_bp l) (min t S) ω =
        walshMatrix k i l *
          hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse (2 ^ k) l.1 (s : ℝ))
            (min t S) ω := hω2 (min t S)
    exact h1'.trans h2'
  have hterm_ae : ∀ l : Fin (2 ^ k),
      (fun ω ↦ hB.itoIntegral (H_bp_cut l) S ω) =ᵐ[P]
        fun ω ↦ walshMatrix k i l * bpfStochIntMatrix B (2 ^ k) ω l j := by
    intro l
    have h1 := hterm_ind l
    have h2 := itoIntegral_blockPulse_dyadicMidpoint hB hc hm l j
    filter_upwards [h1, h2] with ω hω1 hω2
    have h1' := hω1 S
    simp only [min_self] at h1'
    rw [h1', hω2]
  have hall_ae : ∀ᵐ ω ∂P, ∀ l : Fin (2 ^ k),
      hB.itoIntegral (H_bp_cut l) S ω =
        walshMatrix k i l * bpfStochIntMatrix B (2 ^ k) ω l j :=
    ae_all_iff.mpr hterm_ae
  filter_upwards [hcut_W, hcongr, hsum, hall_ae] with ω h1 h2 h3 h4
  have h1S := h1 S
  have h2S := h2 S
  have h3S := h3 S
  simp only [min_self] at h1S
  rw [← h1S, h2S, h3S]
  have hsum_eq :
      ∑ l : Fin (2 ^ k), hB.itoIntegral (H_bp_cut l) S ω =
      ∑ l : Fin (2 ^ k), walshMatrix k i l * bpfStochIntMatrix B (2 ^ k) ω l j :=
    Finset.sum_congr rfl fun l _ ↦ h4 l
  rw [hsum_eq]
  have h_mat :
      ∑ l : Fin (2 ^ k), walshMatrix k i l * bpfStochIntMatrix B (2 ^ k) ω l j =
      (walshMatrix k *ᵥ (bpfStochIntMatrix B (2 ^ k) ω *ᵥ
        bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    symm
    rw [Finset.sum_eq_single j]
    · simp only [bpfVec_apply]
      rw [blockPulse_eq_one_of_mem ⟨hη.1.le, hη.2⟩, mul_one]
    · intro r _ hrj
      simp only [bpfVec_apply]
      rw [blockPulse_eq_zero_of_ne hm (fun h ↦ hrj (Fin.ext h)) ⟨hη.1.le, hη.2⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h_mat, walshStochIntMatrix_def, Matrix.smul_mulVec,
    walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hassoc : walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * walshMatrix k * walshMatrix k =
      walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * (walshMatrix k * walshMatrix k) := by
    simp only [Matrix.mul_assoc]
  have hsq : walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * (walshMatrix k * walshMatrix k) =
      ((2 ^ k : ℕ) : ℝ) • (walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω) := by
    rw [walshMatrix_mul_self, Matrix.mul_smul, Matrix.mul_one]
  rw [hassoc, hsq, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec]
  have hinv : ((2 ^ k : ℝ)⁻¹) * ((2 ^ k : ℕ) : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (by positivity)
  rw [hinv, one_smul]

end Papers.arxiv_2305_16678

end
