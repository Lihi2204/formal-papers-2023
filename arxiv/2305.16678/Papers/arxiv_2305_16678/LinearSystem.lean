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

public import Papers.arxiv_2305_16678.OperationalMatrix

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: LSVFIE Discretization and Algebraic System Reduction

This module formalizes Section 4 of Paikaray, Beuria, and Parida (`arXiv:2305.16678`):

* Midpoint stochastic operational integration of `f_m(t)`
  (`itoIntegral_walshApprox_dyadicMidpoint`, `main.tex:171`).
* Fredholm Walsh outer-product orthogonality (`integral_walshVec_outer_T_mulVec`,
  `main.tex:241, 265`): `∫₀¹ W(s) W(s)ᵀ (T_W X) ds = T_W X`.
* Deterministic and stochastic Walsh outer-product midpoint operational identities
  (`integral_walshVec_outer_T_mulVec_dyadicMidpoint`, `main.tex:257`, and
  `itoIntegral_walshVec_outer_T_mulVec_dyadicMidpoint`, `main.tex:261`).
* Equivalence of the discretized LSVFIE integral formulation (`\label{Laxman}`, `main.tex:237-243`)
  and the algebraic system `(I - m Kᵀ) X - F - m Ĥ₁ - m Ĥ₂ = 0` (`\label{Krishna}`,
  `main.tex:281`) via `lsvfie_discretized_equiv_linearSystem` and
  `lsvfie_discretized_integral_equiv_linearSystem`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix Set TauCeti TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2305_16678

private lemma timeMeasure_singleton_eq_zero' (T x : ℝ≥0) :
    timeMeasure T ({x} : Set ℝ≥0) = 0 := by
  have hpre : NNReal.toReal ⁻¹' ({(x : ℝ)} : Set ℝ) = ({x} : Set ℝ≥0) := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, NNReal.coe_inj]
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ {(x : ℝ)}) (map_coe_timeMeasure T)
  rw [Measure.map_apply NNReal.continuous_coe.measurable (MeasurableSet.singleton _), hpre] at hmap
  rw [hmap, Measure.restrict_apply (MeasurableSet.singleton _)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma ae_prod_fst_mem' {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

private lemma measurable_blockPulse' (m i : ℕ) : Measurable (blockPulse m i) := by
  have h : blockPulse m i =
      (Ico ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; rw [blockPulse_def, Set.indicator_apply]; rfl
  rw [h]
  exact measurable_const.indicator measurableSet_Ico

/-- Midpoint Brownian Itô integration of the `m`-term Walsh approximation `f_m(t)`
(`m = 2^k`, `main.tex:171`): `∫₀^{η_j} f_m(s) dB(s) = m · Fᵀ P_S Φ(η_j)` `P`-almost surely.
(`main.tex:171` writes `Fᵀ P_S Φ(t)` using the BPF cell-average vector `F_BPF = m F`.) -/
theorem itoIntegral_walshApprox_dyadicMidpoint {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {k : ℕ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (j : Fin (2 ^ k)) :
    (fun ω ↦ hB.itoIntegral (fun (s : ℝ≥0) _ ↦ walshApprox (2 ^ k) f (s : ℝ))
      (dyadicMidpointNN (2 ^ k) j.1) ω) =ᵐ[P]
      fun ω ↦ ((2 ^ k : ℕ) : ℝ) * dotProduct (bpfSubintVec (2 ^ k) f)
        (bpfStochIntMatrix B (2 ^ k) ω *ᵥ bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm : 0 < 2 ^ k := by positivity
  have hη := dyadicMidpoint_mem_Ioo (j := j.1) hm
  set H : Fin (2 ^ k) → ℝ≥0 → Ω → ℝ :=
    fun i s _ ↦ walshCoeff f i.1 * walshVec (2 ^ k) (s : ℝ) i
  have hW_bi : ∀ i : Fin (2 ^ k),
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ walshVec (2 ^ k) (s : ℝ) i) := fun i ↦ by
    simpa only [walshVec_apply] using
      brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P) (measurable_walsh i.1) 1
        fun s ↦ abs_walsh_le_one i.1 s
  have hH_bi : ∀ i : Fin (2 ^ k), BrownianIntegrable ℱ P (H i) := fun i ↦ by
    simpa only [H] using (hW_bi i).const_mul (walshCoeff f i.1)
  have hcongr_fun : (fun (s : ℝ≥0) (_ : Ω) ↦ walshApprox (2 ^ k) f (s : ℝ)) =
      fun s ω ↦ ∑ i : Fin (2 ^ k), H i s ω := by
    ext s ω
    simp only [H, walshApprox_def, walshVec_apply, ← Fin.sum_univ_eq_sum_range]
  have hsum := itoIntegral_finset_sum_indist hB hc Finset.univ H fun i _ ↦ hH_bi i
  have hterm_ae : ∀ i : Fin (2 ^ k),
      (fun ω ↦ hB.itoIntegral (H i) (dyadicMidpointNN (2 ^ k) j.1) ω) =ᵐ[P]
        fun ω ↦ walshCoeff f i.1 *
          (walshStochIntMatrix B k ω *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) i := by
    intro i
    have h1 := (hB.itoIntegral_const_mul_indist hc (hW_bi i) (walshCoeff f i.1)).ae_eq_eval
      (dyadicMidpointNN (2 ^ k) j.1)
    have h2 := itoIntegral_walshVec_dyadicMidpoint hB hc k i j
    filter_upwards [h1, h2] with ω hω1 hω2
    have h1' : hB.itoIntegral (H i) (dyadicMidpointNN (2 ^ k) j.1) ω =
        walshCoeff f i.1 * hB.itoIntegral (fun (s : ℝ≥0) _ ↦ walshVec (2 ^ k) (s : ℝ) i)
          (dyadicMidpointNN (2 ^ k) j.1) ω := hω1
    rw [h1', hω2]
  have hall_ae : ∀ᵐ ω ∂P, ∀ i : Fin (2 ^ k),
      hB.itoIntegral (H i) (dyadicMidpointNN (2 ^ k) j.1) ω =
        walshCoeff f i.1 *
          (walshStochIntMatrix B k ω *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) i :=
    ae_all_iff.mpr hterm_ae
  filter_upwards [hsum.ae_eq_eval (dyadicMidpointNN (2 ^ k) j.1), hall_ae] with ω hsum_ω hall_ω
  rw [hcongr_fun, hsum_ω]
  have hdot :
      ∑ i : Fin (2 ^ k), hB.itoIntegral (H i) (dyadicMidpointNN (2 ^ k) j.1) ω =
      dotProduct (walshMatrix k *ᵥ bpfSubintVec (2 ^ k) f)
        (walshStochIntMatrix B k ω *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hall_ω i, walshCoeff_eq_walshMatrix_mulVec hf i]
  rw [hdot, walshStochIntMatrix_def, Matrix.smul_mulVec,
    walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη, Matrix.mulVec_mulVec]
  have hassoc : walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * walshMatrix k * walshMatrix k =
      walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * (walshMatrix k * walshMatrix k) := by
    simp only [Matrix.mul_assoc]
  have hsq : walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * (walshMatrix k * walshMatrix k) =
      ((2 ^ k : ℕ) : ℝ) • (walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω) := by
    rw [walshMatrix_mul_self, Matrix.mul_smul, Matrix.mul_one]
  rw [hassoc, hsq, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec,
    show ((2 ^ k : ℝ)⁻¹) * ((2 ^ k : ℕ) : ℝ) = 1 by
      push_cast; exact inv_mul_cancel₀ (by positivity),
    one_smul, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, walshMatrix_transpose, Matrix.mulVec_mulVec,
    walshMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### Walsh Outer-Product Identities in Section 4 -/

private lemma walshVec_outer_T_mulVec_on_dyadicIoo {k r : ℕ} (hr : r < 2 ^ k)
    (X : Fin (2 ^ k) → ℝ) {s : ℝ}
    (hs : s ∈ Ioo ((r : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((r + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    (Matrix.of fun u v ↦ walshVec (2 ^ k) s u * walshVec (2 ^ k) s v) *ᵥ (walshMatrix k *ᵥ X) =
      ((2 ^ k : ℕ) : ℝ) • (walshMatrix k *ᵥ (Matrix.diagonal X *ᵥ bpfVec (2 ^ k) s)) := by
  have hW := walshVec_eq_walshMatrix_mulVec_bpfVec k hr hs
  ext u
  have hdot : dotProduct (walshVec (2 ^ k) s) (walshMatrix k *ᵥ X) =
      ((2 ^ k : ℕ) : ℝ) * dotProduct (bpfVec (2 ^ k) s) X := by
    rw [hW, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, walshMatrix_transpose,
      Matrix.mulVec_mulVec, walshMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_dotProduct, smul_eq_mul]
  have hu_eq :
      ((Matrix.of fun a b ↦ walshVec (2 ^ k) s a * walshVec (2 ^ k) s b) *ᵥ
        (walshMatrix k *ᵥ X)) u =
      walshVec (2 ^ k) s u * dotProduct (walshVec (2 ^ k) s) (walshMatrix k *ᵥ X) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hu_eq, hdot, hW]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_left_comm]
  congr 1
  rw [← bpfVec_outer_mulVec (2 ^ k) X s]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Fredholm Walsh outer-product identity (`main.tex:241, 265`):
`∫₀¹ W(s) W(s)ᵀ (T_W X) ds = T_W X` (componentwise). -/
theorem integral_walshVec_outer_T_mulVec {k : ℕ} (X : Fin (2 ^ k) → ℝ) :
    (fun a : Fin (2 ^ k) ↦
      ∫ s in (0 : ℝ)..1,
        ((Matrix.of fun u v ↦ walshVec (2 ^ k) s u * walshVec (2 ^ k) s v) *ᵥ
          (walshMatrix k *ᵥ X)) a) =
      walshMatrix k *ᵥ X := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, walshVec_apply]
  have hint : ∀ b : Fin (2 ^ k),
      Integrable (fun s ↦
        walsh a.1 s * walsh b.1 s * ∑ l : Fin (2 ^ k), walshMatrix k b l * X l)
        (volume.restrict (Ioc 0 1)) := fun b ↦
    ((intervalIntegrable_walsh_mul a.1 b.1 0 1).1).mul_const _
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_finsetSum Finset.univ fun b _ ↦ hint b]
  simp_rw [integral_mul_const, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_walsh_mul_walsh]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hne : a.1 ≠ b.1 := fun h ↦ hba (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Equation (`\label{int}`, `main.tex:257`)** at every dyadic midpoint `η_j`:
`∫₀^{η_j} W(s) W(s)ᵀ (T_W X) ds = T_W diag(X) P T_W W(η_j)` (componentwise). -/
theorem integral_walshVec_outer_T_mulVec_dyadicMidpoint {k : ℕ} (X : Fin (2 ^ k) → ℝ)
    (j : Fin (2 ^ k)) :
    (fun a : Fin (2 ^ k) ↦
      ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1,
        ((Matrix.of fun u v ↦ walshVec (2 ^ k) s u * walshVec (2 ^ k) s v) *ᵥ
          (walshMatrix k *ᵥ X)) a) =
      walshMatrix k *ᵥ (Matrix.diagonal X *ᵥ (bpfIntMatrix (2 ^ k) *ᵥ
        (walshMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)))) := by
  have hm : 0 < 2 ^ k := by positivity
  have hη := dyadicMidpoint_mem_Ioo (j := j.1) hm
  have hη_nonneg : 0 ≤ dyadicMidpoint (2 ^ k) j.1 := dyadicMidpoint_nonneg (2 ^ k) j.1
  have hη_lt1 : dyadicMidpoint (2 ^ k) j.1 < 1 := lt_of_lt_of_le hη.2 (by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt j.2)
  have hae : ∀ᵐ s, s ∈ Ioc 0 (dyadicMidpoint (2 ^ k) j.1) →
      (Matrix.of fun u v ↦ walshVec (2 ^ k) s u * walshVec (2 ^ k) s v) *ᵥ
        (walshMatrix k *ᵥ X) =
      ((2 ^ k : ℕ) : ℝ) • (walshMatrix k *ᵥ (Matrix.diagonal X *ᵥ bpfVec (2 ^ k) s)) := by
    have hfin : ∀ᵐ s : ℝ, ∀ r : ℕ, s ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [ae_all_iff]; intro r; rw [ae_iff]; simp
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
    exact walshVec_outer_T_mulVec_on_dyadicIoo hr_lt X hs_Ioo
  ext a
  have hcongr :
      ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1,
        ((Matrix.of fun u v ↦ walshVec (2 ^ k) s u * walshVec (2 ^ k) s v) *ᵥ
          (walshMatrix k *ᵥ X)) a =
      ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1),
        ((2 ^ k : ℕ) : ℝ) * ∑ l : Fin (2 ^ k),
          (walshMatrix k * Matrix.diagonal X) a l * bpfVec (2 ^ k) s l := by
    rw [intervalIntegral.integral_of_le hη_nonneg]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae] with s hs hs_mem
    have hs_a := congrFun (hs hs_mem) a
    rw [hs_a]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
    rfl
  have hint_l : ∀ l : Fin (2 ^ k),
      Integrable (fun s ↦ (walshMatrix k * Matrix.diagonal X) a l * bpfVec (2 ^ k) s l)
        (volume.restrict (Ioc 0 (dyadicMidpoint (2 ^ k) j.1))) := fun l ↦ by
    simpa only [bpfVec_apply] using
      ((intervalIntegrable_blockPulse (2 ^ k) l.1 0 (dyadicMidpoint (2 ^ k) j.1)).1).const_mul _
  rw [hcongr, integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
  have hsum_eq :
      ∑ l : Fin (2 ^ k), ∫ s in Ioc 0 (dyadicMidpoint (2 ^ k) j.1),
        (walshMatrix k * Matrix.diagonal X) a l * bpfVec (2 ^ k) s l =
      ((walshMatrix k * Matrix.diagonal X) *ᵥ
        (bpfIntMatrix (2 ^ k) *ᵥ bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))) a := by
    have hvec := integral_bpfVec_dyadicMidpoint hm j
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hη_nonneg, congrFun hvec l]
    rfl
  have hTW_W : walshMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) =
      ((2 ^ k : ℕ) : ℝ) • bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) := by
    rw [walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη, Matrix.mulVec_mulVec,
      walshMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hsum_eq, hTW_W, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec (M := walshMatrix k) (N := Matrix.diagonal X)]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- **Equation (`\label{intS}`, `main.tex:261`)** at every dyadic midpoint `η_j`:
`∫₀^{η_j} W(s) W(s)ᵀ (T_W X) dB(s) = T_W diag(X) P_S T_W W(η_j)` `P`-almost surely. -/
theorem itoIntegral_walshVec_outer_T_mulVec_dyadicMidpoint {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {k : ℕ} (X : Fin (2 ^ k) → ℝ) (a j : Fin (2 ^ k)) :
    (fun ω ↦ hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦
      ((Matrix.of fun u v ↦ walshVec (2 ^ k) (s : ℝ) u * walshVec (2 ^ k) (s : ℝ) v) *ᵥ
        (walshMatrix k *ᵥ X)) a) (dyadicMidpointNN (2 ^ k) j.1) ω) =ᵐ[P]
      fun ω ↦ (walshMatrix k *ᵥ (Matrix.diagonal X *ᵥ (bpfStochIntMatrix B (2 ^ k) ω *ᵥ
        (walshMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))) a := by
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm : 0 < 2 ^ k := by positivity
  set S : ℝ≥0 := dyadicMidpointNN (2 ^ k) j.1
  have hη := dyadicMidpoint_mem_Ioo (j := j.1) hm
  have hj_le : ((j.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt j.2
  have hS_lt1 : (S : ℝ) < 1 := by
    dsimp only [S]; rw [coe_dyadicMidpointNN]; exact lt_of_lt_of_le hη.2 hj_le
  set G : ℝ≥0 → Ω → ℝ := fun s _ ↦
    ((Matrix.of fun u v ↦ walshVec (2 ^ k) (s : ℝ) u * walshVec (2 ^ k) (s : ℝ) v) *ᵥ
      (walshMatrix k *ᵥ X)) a
  set C_G : ℝ := ∑ b : Fin (2 ^ k), |(walshMatrix k *ᵥ X) b|
  have hG_meas : Measurable (fun t : ℝ ↦
      ((Matrix.of fun u v ↦ walshVec (2 ^ k) t u * walshVec (2 ^ k) t v) *ᵥ
        (walshMatrix k *ᵥ X)) a) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, walshVec_apply]
    exact Finset.measurable_sum _ fun b _ ↦
      (((measurable_walsh a.1).mul (measurable_walsh b.1)).mul measurable_const)
  have hG_bi : BrownianIntegrable ℱ P G := by
    refine brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P) hG_meas C_G fun t ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, walshVec_apply]
    calc |∑ b : Fin (2 ^ k), walsh a.1 t * walsh b.1 t * (walshMatrix k *ᵥ X) b|
        ≤ ∑ b : Fin (2 ^ k), |walsh a.1 t * walsh b.1 t * (walshMatrix k *ᵥ X) b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin (2 ^ k), |(walshMatrix k *ᵥ X) b| := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h1 : |walsh a.1 t| * |walsh b.1 t| ≤ 1 := by
            calc |walsh a.1 t| * |walsh b.1 t| ≤ 1 * 1 :=
                  mul_le_mul (abs_walsh_le_one _ _) (abs_walsh_le_one _ _)
                    (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_of_le_one_left (abs_nonneg _) h1
  set G_cut : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ S then G s ω else 0
  have hG_cut_bi : BrownianIntegrable ℱ P G_cut := hG_bi.ite_le_const S
  set c_l : Fin (2 ^ k) → ℝ := fun l ↦ ((2 ^ k : ℕ) : ℝ) * (walshMatrix k * Matrix.diagonal X) a l
  set H_bp : Fin (2 ^ k) → ℝ≥0 → Ω → ℝ :=
    fun l s _ ↦ c_l l * blockPulse (2 ^ k) l.1 (s : ℝ)
  have hH_bi : ∀ l : Fin (2 ^ k), BrownianIntegrable ℱ P (H_bp l) := fun l ↦ by
    refine brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P)
      ((measurable_blockPulse' (2 ^ k) l.1).const_mul _) |c_l l| fun s ↦ ?_
    rw [abs_mul]
    have hbp : |blockPulse (2 ^ k) l.1 s| ≤ 1 := by
      rw [blockPulse_def]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (abs_nonneg _) hbp
  set H_bp_cut : Fin (2 ^ k) → ℝ≥0 → Ω → ℝ :=
    fun l s ω ↦ if s ≤ S then H_bp l s ω else 0
  have hH_cut_bi : ∀ l : Fin (2 ^ k), BrownianIntegrable ℱ P (H_bp_cut l) :=
    fun l ↦ (hH_bi l).ite_le_const S
  have hsum_cut_sp : IsStronglyPredictable ℱ (fun s ω ↦ ∑ l : Fin (2 ^ k), H_bp_cut l s ω) :=
    (brownianIntegrable_finset_sum Finset.univ H_bp_cut fun l _ ↦ hH_cut_bi l).isStronglyPredictable
  have heq_tm : ∀ T : ℝ≥0,
      Function.uncurry G_cut =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω ↦ ∑ l : Fin (2 ^ k), H_bp_cut l s ω) := by
    intro T
    have hfin : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T),
        ∀ r : ℕ, (s : ℝ) ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [ae_all_iff]; intro r
      by_cases hr_nonneg : 0 ≤ (r : ℝ) / ((2 ^ k : ℕ) : ℝ)
      · set x : ℝ≥0 := ⟨(r : ℝ) / ((2 ^ k : ℕ) : ℝ), hr_nonneg⟩
        have hx := timeMeasure_singleton_eq_zero' T x
        rw [ae_iff]; convert hx using 2; ext s
        simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      · refine Filter.Eventually.of_forall fun s h ↦ hr_nonneg (h ▸ s.2)
    have hgt0 : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure T), 0 < (s : ℝ) := by
      have h0 := timeMeasure_singleton_eq_zero' T 0
      rw [ae_iff]; convert h0 using 2; ext s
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
    have hprod_ae := ae_prod_fst_mem' (P := P) hgood_meas (hgt0.and hfin)
    filter_upwards [hprod_ae] with ⟨s, ω⟩ ⟨hs_pos, hs_ne⟩
    simp only [Function.uncurry_apply_pair, G_cut, H_bp_cut]
    by_cases hsS : s ≤ S
    · simp only [hsS, ↓reduceIte, G, H_bp, c_l]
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
      have hout := congrFun (walshVec_outer_T_mulVec_on_dyadicIoo hr_lt X hs_Ioo) a
      rw [hout]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
        bpfVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · simp [hsS]
  have hcut_G := hB.itoIntegral_indicator_Iic_indist hc hG_bi S
  have hcongr := hB.itoIntegral_congr_indist hc hG_cut_bi hsum_cut_sp heq_tm
  have hsum := itoIntegral_finset_sum_indist hB hc Finset.univ H_bp_cut fun l _ ↦ hH_cut_bi l
  have hterm_ae : ∀ l : Fin (2 ^ k),
      (fun ω ↦ hB.itoIntegral (H_bp_cut l) S ω) =ᵐ[P]
        fun ω ↦ c_l l * bpfStochIntMatrix B (2 ^ k) ω l j := by
    intro l
    have h1 := hB.itoIntegral_indicator_Iic_indist hc (hH_bi l) S
    have hbp_bi : BrownianIntegrable ℱ P
        (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse (2 ^ k) l.1 (s : ℝ)) :=
      brownianIntegrable_of_bound_det (ℱ := ℱ) (P := P) (measurable_blockPulse' (2 ^ k) l.1) 1
        fun s ↦ by rw [blockPulse_def]; split_ifs <;> norm_num
    have h2 := hB.itoIntegral_const_mul_indist hc hbp_bi (c_l l)
    have h3 := itoIntegral_blockPulse_dyadicMidpoint hB hc hm l j
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    have h1' : hB.itoIntegral (H_bp_cut l) S ω = hB.itoIntegral (H_bp l) (min S S) ω := hω1 S
    have h2' : hB.itoIntegral (H_bp l) S ω =
        c_l l * hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ blockPulse (2 ^ k) l.1 (s : ℝ)) S ω :=
      hω2 S
    simp only [min_self] at h1'
    rw [h1', h2', hω3]
  have hall_ae : ∀ᵐ ω ∂P, ∀ l : Fin (2 ^ k),
      hB.itoIntegral (H_bp_cut l) S ω = c_l l * bpfStochIntMatrix B (2 ^ k) ω l j :=
    ae_all_iff.mpr hterm_ae
  filter_upwards [hcut_G, hcongr, hsum, hall_ae] with ω h1 h2 h3 h4
  have h1S := h1 S
  have h2S := h2 S
  have h3S := h3 S
  simp only [min_self] at h1S
  rw [← h1S, h2S, h3S]
  have hsum_eq : ∑ l : Fin (2 ^ k), hB.itoIntegral (H_bp_cut l) S ω =
      ∑ l : Fin (2 ^ k), c_l l * bpfStochIntMatrix B (2 ^ k) ω l j :=
    Finset.sum_congr rfl fun l _ ↦ h4 l
  have hTW_W : walshMatrix k *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) =
      ((2 ^ k : ℕ) : ℝ) • bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) := by
    rw [walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη, Matrix.mulVec_mulVec,
      walshMatrix_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hsum_eq, hTW_W, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec (M := walshMatrix k) (N := Matrix.diagonal X)]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, c_l]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hbp : ∑ r : Fin (2 ^ k), bpfStochIntMatrix B (2 ^ k) ω l r *
      bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) r = bpfStochIntMatrix B (2 ^ k) ω l j := by
    rw [Finset.sum_eq_single j]
    · simp only [bpfVec_apply]
      rw [blockPulse_eq_one_of_mem ⟨hη.1.le, hη.2⟩, mul_one]
    · intro r _ hrj
      simp only [bpfVec_apply]
      rw [blockPulse_eq_zero_of_ne hm (fun h ↦ hrj (Fin.ext h)) ⟨hη.1.le, hη.2⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hbp]
  ring

/-! ### Section 4: LSVFIE Algebraic System Equivalence (`\label{Laxman}`–`\label{Krishna}`) -/

/-- Exact matrix-vector equivalence for Equations–
(`main.tex:236-282`):
For `m = 2^k`, let `T_W = walshMatrix k`, `X` be the Walsh-BPF coefficient vector, `F` the data
vector, `K, K₁, K₂` the kernel subinterval matrices, `P` the deterministic integration matrix,
and `P_S` the stochastic integration matrix. Define `H₁ = m K₁ᵀ diag(X) P`,
`H₂ = m K₂ᵀ diag(X) P_S`, and `Ĥᵢ = diag(Hᵢ)`.
Then the discretized LSVFIE equation at `W(t)` holds for all `j : Fin (2 ^ k)` at `t = η_j`
if and only if the algebraic linear system (`\label{Krishna}`, `main.tex:281`) holds:
`((1 - m • Kᵀ) *ᵥ X - F - m • Ĥ₁ - m • Ĥ₂) = 0`. -/
theorem lsvfie_discretized_equiv_linearSystem {k : ℕ}
    (X F : Fin (2 ^ k) → ℝ)
    (K K₁ K₂ P P_S : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :
    let m : ℝ := (2 ^ k : ℕ)
    let T_W := walshMatrix k
    let H₁ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ := m • (K₁ᵀ * Matrix.diagonal X * P)
    let H₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ := m • (K₂ᵀ * Matrix.diagonal X * P_S)
    let H₁_hat : Fin (2 ^ k) → ℝ := Matrix.diag H₁
    let H₂_hat : Fin (2 ^ k) → ℝ := Matrix.diag H₂
    (∀ j : Fin (2 ^ k),
      dotProduct X (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) =
        dotProduct F (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
          + m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
              (T_W *ᵥ (Kᵀ *ᵥ X))
          + m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
              (T_W *ᵥ (K₁ᵀ *ᵥ (Matrix.diagonal X *ᵥ (P *ᵥ (T_W *ᵥ
                walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))))
          + m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
              (T_W *ᵥ (K₂ᵀ *ᵥ (Matrix.diagonal X *ᵥ (P_S *ᵥ (T_W *ᵥ
                walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))))) ↔
      ((1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) - m • Kᵀ) *ᵥ X - F -
        m • H₁_hat - m • H₂_hat = 0 := by
  intro m T_W H₁ H₂ H₁_hat H₂_hat
  have hm_ne : m ≠ 0 := by positivity
  have hTW_sym : T_Wᵀ = T_W := walshMatrix_transpose k
  have hTW_sq : T_W * T_W = m • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :=
    walshMatrix_mul_self k
  have hW_eval : ∀ j : Fin (2 ^ k),
      T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) =
        m • bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1) := fun j ↦ by
    have hη := dyadicMidpoint_mem_Ioo (j := j.1) (m := 2 ^ k) (by positivity)
    rw [walshVec_eq_walshMatrix_mulVec_bpfVec k j.2 hη, Matrix.mulVec_mulVec, hTW_sq,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hterm1 : ∀ j : Fin (2 ^ k),
      m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
          (T_W *ᵥ (Kᵀ *ᵥ X)) =
        dotProduct (m • (Kᵀ *ᵥ X)) (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
    intro j
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hTW_sym,
      smul_dotProduct, smul_eq_mul]
  have hterm_quad : ∀ (j : Fin (2 ^ k)) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ),
      m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
          (T_W *ᵥ (A *ᵥ (Matrix.diagonal X *ᵥ (B *ᵥ (T_W *ᵥ
            walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)))))) =
        dotProduct (m • Matrix.diag (m • (A * Matrix.diagonal X * B)))
          (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
    intro j A B
    have hleft :
        dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
          (T_W *ᵥ (A *ᵥ (Matrix.diagonal X *ᵥ (B *ᵥ (T_W *ᵥ
            walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)))))) =
        dotProduct (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
          (A *ᵥ (Matrix.diagonal X *ᵥ (B *ᵥ (T_W *ᵥ
            walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hTW_sym]
    rw [hleft, hW_eval j, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, bpfVec_quadForm,
      dotProduct_smul, smul_eq_mul]
    have hdiag : Matrix.diag (m • (A * Matrix.diagonal X * B)) =
        m • Matrix.diag (A * Matrix.diagonal X * B) := by
      ext l; simp [Matrix.diag_apply]
    rw [hdiag, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  set lhs_vec : Fin (2 ^ k) → ℝ :=
    ((1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) - m • Kᵀ) *ᵥ X - F - m • H₁_hat - m • H₂_hat
  have hlhs_eq : ∀ j : Fin (2 ^ k),
      dotProduct X (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) -
        (dotProduct F (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
          + m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) (T_W *ᵥ (Kᵀ *ᵥ X))
          + m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
              (T_W *ᵥ (K₁ᵀ *ᵥ (Matrix.diagonal X *ᵥ (P *ᵥ (T_W *ᵥ
                walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))))
          + m * dotProduct (walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))
              (T_W *ᵥ (K₂ᵀ *ᵥ (Matrix.diagonal X *ᵥ (P_S *ᵥ (T_W *ᵥ
                walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))))) =
      dotProduct lhs_vec (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) := by
    intro j
    rw [hterm1 j, hterm_quad j K₁ᵀ P, hterm_quad j K₂ᵀ P_S]
    simp only [lhs_vec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_dotProduct]
    ring
  constructor
  · intro h
    ext j
    have hj := h j
    have hzero : dotProduct lhs_vec (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) = 0 := by
      rw [← hlhs_eq j, hj, sub_self]
    rw [hW_eval j, dotProduct_smul, smul_eq_mul] at hzero
    have hdot0 : dotProduct lhs_vec (bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hm_ne
    have hη := dyadicMidpoint_mem_Ioo (j := j.1) (m := 2 ^ k) (by positivity)
    have hdot_eq :
        dotProduct lhs_vec (bpfVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) = lhs_vec j := by
      simp only [dotProduct, bpfVec_apply]
      rw [Finset.sum_eq_single j]
      · rw [blockPulse_eq_one_of_mem ⟨hη.1.le, hη.2⟩, mul_one]
      · intro l _ hlj
        rw [blockPulse_eq_zero_of_ne (by positivity) (fun h' ↦ hlj (Fin.ext h')) ⟨hη.1.le, hη.2⟩,
          mul_zero]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    rw [hdot_eq] at hdot0
    exact hdot0
  · intro h j
    have hzero : dotProduct lhs_vec (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)) = 0 := by
      rw [h, zero_dotProduct]
    have hj := hlhs_eq j
    rw [hzero] at hj
    linarith

/-- Full integral-to-algebraic equivalence for Section 4 (`\label{Laxman}` to `\label{Krishna}`,
`main.tex:236-282`): `P`-almost surely, the discretized integral equation `\label{Laxman}` using
exact Lebesgue integrals and genuine Brownian Itô integrals `hB.itoIntegral` at all midpoints `η_j`
holds if and only if the linear system `((1 - m • Kᵀ) *ᵥ X - F - m • Ĥ₁ - m • Ĥ₂) = 0` holds
with `P = bpfIntMatrix (2 ^ k)` and `P_S = bpfStochIntMatrix B (2 ^ k) ω`. -/
theorem lsvfie_discretized_integral_equiv_linearSystem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {k : ℕ} (X F : Fin (2 ^ k) → ℝ)
    (K K₁ K₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :
    let m : ℝ := (2 ^ k : ℕ)
    let T_W := walshMatrix k
    let W_outer : ℝ → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
      fun s ↦ Matrix.of fun u v ↦ walshVec (2 ^ k) s u * walshVec (2 ^ k) s v
    let P_det := bpfIntMatrix (2 ^ k)
    let H₁_hat : Fin (2 ^ k) → ℝ := Matrix.diag (m • (K₁ᵀ * Matrix.diagonal X * P_det))
    ∀ᵐ ω ∂P,
      (∀ j : Fin (2 ^ k),
        let η_j := dyadicMidpoint (2 ^ k) j.1
        dotProduct X (T_W *ᵥ walshVec (2 ^ k) η_j) =
          dotProduct F (T_W *ᵥ walshVec (2 ^ k) η_j)
            + dotProduct (walshVec (2 ^ k) η_j) (T_W *ᵥ (Kᵀ *ᵥ (T_W *ᵥ
                (fun a : Fin (2 ^ k) ↦ ∫ s in (0 : ℝ)..1, (W_outer s *ᵥ (T_W *ᵥ X)) a))))
            + dotProduct (walshVec (2 ^ k) η_j) (T_W *ᵥ (K₁ᵀ *ᵥ (T_W *ᵥ
                (fun a : Fin (2 ^ k) ↦ ∫ s in (0 : ℝ)..η_j, (W_outer s *ᵥ (T_W *ᵥ X)) a))))
            + dotProduct (walshVec (2 ^ k) η_j) (T_W *ᵥ (K₂ᵀ *ᵥ (T_W *ᵥ
                (fun a : Fin (2 ^ k) ↦ hB.itoIntegral
                  (fun (s : ℝ≥0) (_ : Ω) ↦ (W_outer (s : ℝ) *ᵥ (T_W *ᵥ X)) a)
                  (dyadicMidpointNN (2 ^ k) j.1) ω))))) ↔
        ((1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) - m • Kᵀ) *ᵥ X - F -
          m • H₁_hat -
          m • Matrix.diag (m • (K₂ᵀ * Matrix.diagonal X * bpfStochIntMatrix B (2 ^ k) ω)) = 0 := by
  intro m T_W W_outer P_det H₁_hat
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hTW_sq : T_W * T_W = m • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :=
    walshMatrix_mul_self k
  have hfred : (fun a : Fin (2 ^ k) ↦ ∫ s in (0 : ℝ)..1, (W_outer s *ᵥ (T_W *ᵥ X)) a) =
      T_W *ᵥ X := integral_walshVec_outer_T_mulVec X
  have hvolt : ∀ j : Fin (2 ^ k),
      (fun a : Fin (2 ^ k) ↦
        ∫ s in (0 : ℝ)..dyadicMidpoint (2 ^ k) j.1, (W_outer s *ᵥ (T_W *ᵥ X)) a) =
        T_W *ᵥ (Matrix.diagonal X *ᵥ (P_det *ᵥ
          (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)))) :=
    fun j ↦ integral_walshVec_outer_T_mulVec_dyadicMidpoint X j
  have hstoch_ae : ∀ a j : Fin (2 ^ k), ∀ᵐ ω ∂P,
      hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ (W_outer (s : ℝ) *ᵥ (T_W *ᵥ X)) a)
        (dyadicMidpointNN (2 ^ k) j.1) ω =
      (T_W *ᵥ (Matrix.diagonal X *ᵥ (bpfStochIntMatrix B (2 ^ k) ω *ᵥ
        (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))) a :=
    fun a j ↦ itoIntegral_walshVec_outer_T_mulVec_dyadicMidpoint hB hc X a j
  have hall : ∀ᵐ ω ∂P, ∀ j a : Fin (2 ^ k),
      hB.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ (W_outer (s : ℝ) *ᵥ (T_W *ᵥ X)) a)
        (dyadicMidpointNN (2 ^ k) j.1) ω =
      (T_W *ᵥ (Matrix.diagonal X *ᵥ (bpfStochIntMatrix B (2 ^ k) ω *ᵥ
        (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1))))) a :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun a ↦ hstoch_ae a j
  filter_upwards [hall] with ω hω
  have hvec_ω : ∀ j : Fin (2 ^ k),
      (fun a : Fin (2 ^ k) ↦ hB.itoIntegral
        (fun (s : ℝ≥0) (_ : Ω) ↦ (W_outer (s : ℝ) *ᵥ (T_W *ᵥ X)) a)
        (dyadicMidpointNN (2 ^ k) j.1) ω) =
      T_W *ᵥ (Matrix.diagonal X *ᵥ (bpfStochIntMatrix B (2 ^ k) ω *ᵥ
        (T_W *ᵥ walshVec (2 ^ k) (dyadicMidpoint (2 ^ k) j.1)))) :=
    fun j ↦ funext (hω j)
  have hequiv := lsvfie_discretized_equiv_linearSystem X F K K₁ K₂ P_det
    (bpfStochIntMatrix B (2 ^ k) ω)
  have hTW_T (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) (v : Fin (2 ^ k) → ℝ) :
      T_W *ᵥ (M *ᵥ (T_W *ᵥ (T_W *ᵥ v))) = m • (T_W *ᵥ (M *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec (M := T_W) (N := T_W), hTW_sq, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
  refine Iff.trans (forall_congr' fun j ↦ ?_) hequiv
  dsimp only
  rw [hfred, hvolt j, hvec_ω j, hTW_T Kᵀ X, hTW_T K₁ᵀ _, hTW_T K₂ᵀ _]
  simp_rw [dotProduct_smul, smul_eq_mul]
  dsimp only [m, T_W]
  rfl

end Papers.arxiv_2305_16678

end
