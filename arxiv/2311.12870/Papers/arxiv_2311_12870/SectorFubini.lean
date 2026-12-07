module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.AnnihilationIntegrability

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Uncutoff Sector Pairing Integrability and Fubini Adjointness on $V$

This module proves that for any two states $\phi, \psi \in V$, every individual sector pairing
between $\hat A^+_n \phi_n$ and $\psi_{n+1}$ (respectively $\phi_n$ and $\hat A^-_{n+1}
\psi_{n+1}$) is jointly Lebesgue integrable and satisfies the exact uncutoff Fubini-Tonelli
identity
$\int \overline{\hat A^+_n \phi_n}\, \psi_{n+1} = \int \overline{\phi_n}\, \hat A^-_{n+1}
\psi_{n+1}$ without UV/IR regularization, supporting Section 7 of Mads J. Damgaard,
*Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`), under standard Lean axioms.

## Main declarations and source correspondence

* Section 7 uncutoff sector Fubini pairing on $V$:
  `integrable_conj_aPlusTerm_mul_of_inDomainV`, `integrable_conj_aPlusSector_mul_of_inDomainV`,
  `integrable_conj_mul_aMinusSector_of_inDomainV`, `integrable_conj_mul_aPlusSector_of_inDomainV`,
  `integrable_conj_aMinusSector_mul_of_inDomainV`,
  `integral_conj_aPlusSector_mul_eq_mul_aMinusSector`,
  `integral_conj_mul_aPlusSector_eq_aMinusSector_mul`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem lintegral_mul_sq_le_sf {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ q, u q * v q ∂μ) ^ 2 ≤ (∫⁻ q, u q ^ 2 ∂μ) * ∫⁻ q, v q ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h2 := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hu hv)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h2
  simp only [Pi.mul_apply, one_div] at h2
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at h2
  simp only [ENNReal.rpow_two] at h2
  exact h2

private theorem enorm_sq_eq_ofReal_sf (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]

private theorem lintegral_enorm_sq_shellBox_aPlusTerm_le {n : ℕ} (l : Fin (n + 1))
    (j : Fin (n + 1) → ℕ) (f : SectorHilbert n) :
    (∫⁻ y : ConfigSpace (n + 1),
        ‖(shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator
          (aPlusTerm n l f) y‖ₑ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) /
        ((n + 1 : ℕ) : ℝ) * ‖f‖ ^ 2) := by
  have hm := memLp_shellBox_aPlusTerm n l j f
  have h1 : (∫⁻ y : ConfigSpace (n + 1),
      ‖(shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l f) y‖ₑ ^ 2) =
      ENNReal.ofReal ((eLpNorm ((shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm n l f)) 2 volume).toReal ^ 2) := by
    calc (∫⁻ y : ConfigSpace (n + 1),
          ‖(shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l f) y‖ₑ ^ 2)
        = ∫⁻ y : ConfigSpace (n + 1), ENNReal.ofReal
            (‖(shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusTerm n l f) y‖ ^ 2) := lintegral_congr fun y ↦ enorm_sq_eq_ofReal_sf _
      _ = eLpNorm ((shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l f))
            2 volume ^ 2 := lintegral_ofReal_norm_sq_eq_eLpNorm_sq hm.1.aestronglyMeasurable
      _ = ENNReal.ofReal ((eLpNorm ((shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator
            (aPlusTerm n l f)) 2 volume).toReal ^ 2) := by
          rw [← ENNReal.toReal_pow,
            ENNReal.ofReal_toReal (ENNReal.pow_ne_top hm.1.eLpNorm_lt_top.ne)]
  rw [h1]
  refine ENNReal.ofReal_le_ofReal (hm.2.trans ?_)
  have hjl : (j l : ℝ) ≤ ((Finset.univ.sup j : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup (Finset.mem_univ l)
  gcongr

/-- For every $\phi, \psi \in V$, $n \in \mathbb{N}$, and $l \in \mathrm{Fin}\,(n + 1)$, the
pairwise sector integrand $\overline{\hat A^+_{n, l} \phi_n}\, \psi_{n+1}$ is Lebesgue
integrable on $\mathrm{ConfigSpace}\,(n + 1)$. -/
theorem integrable_conj_aPlusTerm_mul_of_inDomainV {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) (l : Fin (n + 1)) :
    Integrable (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y) volume := by
  have haesm : AEStronglyMeasurable (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y) volume :=
    (continuous_star.comp_aestronglyMeasurable
      (AEStronglyMeasurable.aPlusTerm l (Lp.aestronglyMeasurable (φ n)))).mul
        (Lp.aestronglyMeasurable (ψ (n + 1)))
  refine ⟨haesm, ?_⟩
  let S : Set (ConfigSpace (n + 1)) := setF (n + 1) ×ˢ (Set.univ : Set Vec3)
  have hS : MeasurableSet S := (MeasurableSet.setF (n + 1)).prod MeasurableSet.univ
  have heq : (fun y : ConfigSpace (n + 1) ↦
        ‖starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y‖ₑ) =
      fun y ↦ ‖aPlusTerm n l (φ n) y‖ₑ * ‖ψ (n + 1) y‖ₑ := by
    ext y
    rw [eNorm_mul]
    congr 1
    simp [eNorm_eq_nnNorm]
  rw [HasFiniteIntegral, heq, ← lintegral_add_compl _ hS]
  have hS_lt : (∫⁻ y in S, ‖aPlusTerm n l (φ n) y‖ₑ * ‖ψ (n + 1) y‖ₑ) < ⊤ := by
    have hmul := (memLp_indicatorT_aPlusTerm_of_inDomainV hφ n l).integrable_mul
      (Lp.memLp (ψ (n + 1)))
    have hfin : (∫⁻ y : ConfigSpace (n + 1),
        ‖indicatorT (n + 1) (aPlusTerm n l (φ n)) y * ψ (n + 1) y‖ₑ) < ⊤ := hmul.hasFiniteIntegral
    rw [← lintegral_indicator hS]
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfin
    by_cases hy : y ∈ S
    · dsimp only [S] at hy ⊢
      rw [Set.indicator_of_mem hy, indicatorT_apply, Set.indicator_of_mem hy, eNorm_mul]
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  have hSc_lt : (∫⁻ y in Sᶜ, ‖aPlusTerm n l (φ n) y‖ₑ * ‖ψ (n + 1) y‖ₑ) < ⊤ := by
    let T'ψ := projTComplSector (n + 1) (ψ (n + 1))
    have hae_T' : (T'ψ : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] Sᶜ.indicator (ψ (n + 1)) := by
      filter_upwards [coeFn_projTComplSector (n + 1) (ψ (n + 1))] with y hy
      rw [hy, indicatorTCompl_apply]
      have hset : (setF (n + 1))ᶜ ×ˢ (Set.univ : Set Vec3) = Sᶜ := by
        ext ⟨k, p⟩; simp [S]
      rw [hset]
    have hind_eq : Sᶜ.indicator (fun y : ConfigSpace (n + 1) ↦
          ‖aPlusTerm n l (φ n) y‖ₑ * ‖ψ (n + 1) y‖ₑ) =ᵐ[volume]
        Sᶜ.indicator (fun y ↦ ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ) := by
      filter_upwards [hae_T'] with y hy
      by_cases hyS : y ∈ Sᶜ
      · rw [Set.indicator_of_mem hyS, Set.indicator_of_mem hyS, hy, Set.indicator_of_mem hyS]
      · simp [Set.indicator_of_notMem hyS]
    have hred : (∫⁻ y in Sᶜ, ‖aPlusTerm n l (φ n) y‖ₑ * ‖ψ (n + 1) y‖ₑ) ≤
        ∫⁻ y : ConfigSpace (n + 1), ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ := by
      rw [← lintegral_indicator hS.compl, lintegral_congr_ae hind_eq]
      exact lintegral_mono fun y ↦ Set.indicator_le_self _ _ y
    have hm_sh : ∀ j : Fin (n + 1) → ℕ,
        MeasurableSet (shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)) := fun j ↦
      (measurableSet_shellBox (n + 1) j).prod MeasurableSet.univ
    have hdisj : Pairwise (fun j₁ j₂ : Fin (n + 1) → ℕ ↦
        Disjoint (shellBox (n + 1) j₁ ×ˢ (Set.univ : Set Vec3))
          (shellBox (n + 1) j₂ ×ˢ (Set.univ : Set Vec3))) :=
      fun _ _ hj ↦ (disjoint_shellBox_of_ne hj).set_prod_left _ _
    have huniv : (⋃ j : Fin (n + 1) → ℕ,
        shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)) = Set.univ := by
      ext y; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
      exact ⟨_, mem_shellBox_floor (n + 1) y.1⟩
    have hsplit : (∫⁻ y : ConfigSpace (n + 1), ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ) =
        ∑' j : Fin (n + 1) → ℕ, ∫⁻ y in shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3),
          ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ := by
      have hi := lintegral_iUnion (μ := (volume : Measure (ConfigSpace (n + 1)))) hm_sh hdisj
        (fun y : ConfigSpace (n + 1) ↦ ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ)
      rwa [huniv, Measure.restrict_univ] at hi
    obtain ⟨C, hC_nn, hC⟩ := exists_shellPiece_decay_of_inDomainV (Nat.succ_pos n) hψ
    have hterm : ∀ j : Fin (n + 1) → ℕ,
        (∫⁻ y in shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3),
          ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ) ≤
        ENNReal.ofReal (Real.sqrt (2 * Real.pi * C) * ‖φ n‖ *
          (Real.sqrt (((n + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
            Real.exp (-pWeightNat (n + 1) j / 2))) := fun j ↦ by
      let B_j := shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)
      have hBj : MeasurableSet B_j := hm_sh j
      let u_j : ConfigSpace (n + 1) → ℝ≥0∞ :=
        fun y ↦ ‖B_j.indicator (aPlusTerm n l (φ n)) y‖ₑ
      let v_j : ConfigSpace (n + 1) → ℝ≥0∞ := fun y ↦ ‖B_j.indicator T'ψ y‖ₑ
      have hmu : AEMeasurable u_j volume :=
        ((AEStronglyMeasurable.aPlusTerm l (Lp.aestronglyMeasurable (φ n))).indicator hBj).eNorm
      have hmv : AEMeasurable v_j volume :=
        ((Lp.aestronglyMeasurable T'ψ).indicator hBj).eNorm
      have hind_eq' : (∫⁻ y in B_j, ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ) =
          ∫⁻ y : ConfigSpace (n + 1), u_j y * v_j y := by
        rw [← lintegral_indicator hBj]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ B_j <;> simp [u_j, v_j, hy]
      have hv_eq : (∫⁻ y : ConfigSpace (n + 1), v_j y ^ 2) =
          ENNReal.ofReal (‖shellPiece (n + 1) j T'ψ‖ ^ 2) := by
        rw [← lp_lintegral_ofReal_norm_sq (shellPiece (n + 1) j T'ψ)]
        refine lintegral_congr_ae ?_
        filter_upwards [coeFn_shellPiece (n + 1) j T'ψ] with y hy
        rw [hy]; dsimp only [v_j]; rw [enorm_sq_eq_ofReal_sf]
      have hsq : (∫⁻ y in B_j, ‖aPlusTerm n l (φ n) y‖ₑ * ‖T'ψ y‖ₑ) ^ 2 ≤
          ENNReal.ofReal (2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) /
            ((n + 1 : ℕ) : ℝ) * ‖φ n‖ ^ 2) *
          ENNReal.ofReal (C * Real.exp (-pWeightNat (n + 1) j)) := by
        rw [hind_eq']
        refine (lintegral_mul_sq_le_sf hmu hmv).trans (mul_le_mul ?_ ?_ zero_le zero_le)
        · exact lintegral_enorm_sq_shellBox_aPlusTerm_le l j (φ n)
        · rw [hv_eq]; exact ENNReal.ofReal_le_ofReal (hC j)
      have hrp := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity)] at hrp
      refine hrp.trans (ENNReal.ofReal_le_ofReal ?_)
      have hinv_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        exact (inv_le_one_of_one_le₀ h1).trans h1
      have hmul_sq :
          Real.sqrt (2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) /
            ((n + 1 : ℕ) : ℝ) * ‖φ n‖ ^ 2) * Real.sqrt (C * Real.exp (-pWeightNat (n + 1) j)) ≤
          Real.sqrt (2 * Real.pi * C) * ‖φ n‖ *
            (Real.sqrt (((n + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
              Real.exp (-pWeightNat (n + 1) j / 2)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsq_in : 2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) /
            ((n + 1 : ℕ) : ℝ) * ‖φ n‖ ^ 2 * (C * Real.exp (-pWeightNat (n + 1) j)) ≤
            (Real.sqrt (2 * Real.pi * C) * ‖φ n‖ *
              (Real.sqrt (((n + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
                Real.exp (-pWeightNat (n + 1) j / 2))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat]
          have heq_exp : (2 : ℝ) * (-pWeightNat (n + 1) j / 2) = -pWeightNat (n + 1) j := by ring
          rw [heq_exp, div_eq_mul_inv]
          calc (2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ)⁻¹ *
                ‖φ n‖ ^ 2) * (C * Real.exp (-pWeightNat (n + 1) j))
              = (2 * Real.pi * C) * ‖φ n‖ ^ 2 * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
                  Real.exp (-pWeightNat (n + 1) j) * ((n + 1 : ℕ) : ℝ)⁻¹ := by ring
            _ ≤ (2 * Real.pi * C) * ‖φ n‖ ^ 2 * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
                  Real.exp (-pWeightNat (n + 1) j) * ((n + 1 : ℕ) : ℝ) := by gcongr
            _ = _ := by ring
        exact (Real.sqrt_le_sqrt hsq_in).trans_eq (Real.sqrt_sq (by positivity))
      exact hmul_sq
    have hsumm := ((summable_shell_sqrt_exp_neg_pWeightNat (n + 1)).mul_left
      (Real.sqrt (2 * Real.pi * C) * ‖φ n‖))
    have hsum_top : (∑' j : Fin (n + 1) → ℕ, ENNReal.ofReal (Real.sqrt (2 * Real.pi * C) * ‖φ n‖ *
        (Real.sqrt (((n + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
          Real.exp (-pWeightNat (n + 1) j / 2)))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    exact (hred.trans (hsplit ▸ tsum_le_tsum hterm)).trans_lt hsum_top
  exact ENNReal.add_lt_top.mpr ⟨hS_lt, hSc_lt⟩

/-- Uncutoff Fubini integrability for `(k, p, q) ↦ conj(φ_n(k, p)) / √((n+1)|q|) *
ψ_{n+1}(insertCoord l q k, p - q)` on `ConfigSpace n × Vec3` when `φ, ψ ∈ V`. -/
private theorem integrable_shear_conj_mul_of_inDomainV {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) (l : Fin (n + 1)) :
    Integrable (fun xq : ConfigSpace n × Vec3 ↦ starRingEnd ℂ (φ n xq.1) *
        ((((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ) *
          ψ (n + 1) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)))
      (volume.prod volume) := by
  have hint := integrable_conj_aPlusTerm_mul_of_inDomainV hφ hψ n l
  have hcomp : Integrable (fun xq : ConfigSpace n × Vec3 ↦
      starRingEnd ℂ (aPlusTerm n l (φ n) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) *
        ψ (n + 1) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_insertCoord_sub l).integrable_comp_of_integrable hint
  refine hcomp.congr (Eventually.of_forall fun ⟨x, q⟩ ↦ ?_)
  dsimp only
  rw [aPlusTerm_apply]
  dsimp only
  rw [insertCoord_apply_self, removeCoord_insertCoord_self, sub_add_cancel, map_mul,
    Complex.conj_ofReal]
  ring

/-- For every $\phi, \psi \in V$ and $n \in \mathbb{N}$, the sector pairing
$\overline{\hat A^+_n \phi_n}\, \psi_{n+1}$ is Lebesgue integrable on
$\mathrm{ConfigSpace}\,(n + 1)$. -/
theorem integrable_conj_aPlusSector_mul_of_inDomainV {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) :
    Integrable (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ (aPlusSector n (φ n) y) * ψ (n + 1) y) volume := by
  have hsum := integrable_finsetSum Finset.univ fun l _ ↦
    integrable_conj_aPlusTerm_mul_of_inDomainV hφ hψ n l
  refine hsum.congr (Eventually.of_forall fun y ↦ ?_)
  simp [aPlusSector_apply, Finset.sum_mul]

/-- For every $\phi, \psi \in V$, $n \in \mathbb{N}$, and $l \in \mathrm{Fin}\,(n + 1)$, the
sector pairing $\overline{\phi_n}\, \hat A^-_{n+1, l} \psi_{n+1}$ is Lebesgue integrable on
$\mathrm{ConfigSpace}\, n$ and equals $\int \overline{\hat A^+_{n, l}\phi_n}\, \psi_{n+1}$. -/
theorem integrable_conj_mul_aMinusTerm_and_integral_eq {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) (l : Fin (n + 1)) :
    Integrable (fun x : ConfigSpace n ↦
      starRingEnd ℂ (φ n x) * aMinusTerm n l (ψ (n + 1)) x) volume ∧
    (∫ y : ConfigSpace (n + 1), starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y) =
      ∫ x : ConfigSpace n, starRingEnd ℂ (φ n x) * aMinusTerm n l (ψ (n + 1)) x := by
  have hF := integrable_shear_conj_mul_of_inDomainV hφ hψ n l
  have hrew : ∀ (x : ConfigSpace n) (q : Vec3),
      starRingEnd ℂ (φ n x) * ((((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        ψ (n + 1) (insertCoord l q x.1, x.2 - q)) =
      (starRingEnd ℂ (φ n x) * (((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord l q x.1, x.2 - q)) := fun x q ↦ by
    rw [mul_inv]; push_cast; ring
  have hleft_eq : (fun x : ConfigSpace n ↦ ∫ q : Vec3, starRingEnd ℂ (φ n x) *
        ((((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          ψ (n + 1) (insertCoord l q x.1, x.2 - q))) =
      fun x : ConfigSpace n ↦ starRingEnd ℂ (φ n x) * aMinusTerm n l (ψ (n + 1)) x := by
    ext x; simp_rw [hrew x, integral_const_mul, aMinusTerm_apply, mul_assoc]
  have hint_left : Integrable (fun x : ConfigSpace n ↦
      starRingEnd ℂ (φ n x) * aMinusTerm n l (ψ (n + 1)) x) volume := by
    rw [← hleft_eq]; exact hF.integral_prod_left
  refine ⟨hint_left, ?_⟩
  have hmp := measurePreserving_insertCoord_sub (n := n) l
  have haesm_L : AEStronglyMeasurable (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y) volume :=
    (integrable_conj_aPlusTerm_mul_of_inDomainV hφ hψ n l).aestronglyMeasurable
  have hmp_int : (∫ xq : ConfigSpace n × Vec3,
        starRingEnd ℂ (aPlusTerm n l (φ n) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) *
          ψ (n + 1) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) =
      ∫ y : ConfigSpace (n + 1), starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y := by
    have h := integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
    rw [hmp.map_eq] at h
    exact h.symm
  have hcongr_in : (fun xq : ConfigSpace n × Vec3 ↦
        starRingEnd ℂ (aPlusTerm n l (φ n) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) *
          ψ (n + 1) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) =
      fun xq : ConfigSpace n × Vec3 ↦ starRingEnd ℂ (φ n xq.1) *
        ((((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ) *
          ψ (n + 1) (insertCoord l xq.2 xq.1.1, xq.1.2 - xq.2)) := by
    ext ⟨x, q⟩; dsimp only
    rw [aPlusTerm_apply]
    dsimp only
    rw [insertCoord_apply_self, removeCoord_insertCoord_self, sub_add_cancel,
      map_mul, Complex.conj_ofReal]
    ring
  rw [← hmp_int, hcongr_in, Measure.volume_eq_prod, integral_prod _ hF, hleft_eq]

/-- For every $\phi, \psi \in V$ and $n \in \mathbb{N}$, the pairing
$\overline{\phi_n}\, \hat A^-_{n+1} \psi_{n+1}$ is Lebesgue integrable on
$\mathrm{ConfigSpace}\, n$. -/
theorem integrable_conj_mul_aMinusSector_of_inDomainV {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) :
    Integrable (fun x : ConfigSpace n ↦
      starRingEnd ℂ (φ n x) * aMinusSector n (ψ (n + 1)) x) volume := by
  have hsum := integrable_finsetSum Finset.univ fun l _ ↦
    (integrable_conj_mul_aMinusTerm_and_integral_eq hφ hψ n l).1
  refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
  simp [aMinusSector_apply, Finset.mul_sum]

/-- Exact uncutoff Fubini pairing identity on $V$:
$\int \overline{\hat A^+_n \phi_n}\, \psi_{n+1} =
\int \overline{\phi_n}\, \hat A^-_{n+1} \psi_{n+1}$. -/
theorem integral_conj_aPlusSector_mul_eq_mul_aMinusSector {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) :
    (∫ y : ConfigSpace (n + 1), starRingEnd ℂ (aPlusSector n (φ n) y) * ψ (n + 1) y) =
      ∫ x : ConfigSpace n, starRingEnd ℂ (φ n x) * aMinusSector n (ψ (n + 1)) x := by
  have hL : (fun y : ConfigSpace (n + 1) ↦
        starRingEnd ℂ (aPlusSector n (φ n) y) * ψ (n + 1) y) =
      fun y ↦ ∑ l : Fin (n + 1), starRingEnd ℂ (aPlusTerm n l (φ n) y) * ψ (n + 1) y := by
    ext y; simp [aPlusSector_apply, Finset.sum_mul]
  have hR : (fun x : ConfigSpace n ↦ starRingEnd ℂ (φ n x) * aMinusSector n (ψ (n + 1)) x) =
      fun x ↦ ∑ l : Fin (n + 1), starRingEnd ℂ (φ n x) * aMinusTerm n l (ψ (n + 1)) x := by
    ext x; simp [aMinusSector_apply, Finset.mul_sum]
  rw [hL, hR,
    integral_finsetSum _ fun l _ ↦ integrable_conj_aPlusTerm_mul_of_inDomainV hφ hψ n l,
    integral_finsetSum _ fun l _ ↦ (integrable_conj_mul_aMinusTerm_and_integral_eq hφ hψ n l).1]
  exact Finset.sum_congr rfl fun l _ ↦
    (integrable_conj_mul_aMinusTerm_and_integral_eq hφ hψ n l).2

/-- For every $\phi, \psi \in V$ and $n \in \mathbb{N}$, the pairing
$\overline{\phi_{n+1}}\, \hat A^+_n \psi_n$ is Lebesgue integrable on
$\mathrm{ConfigSpace}\,(n + 1)$. -/
theorem integrable_conj_mul_aPlusSector_of_inDomainV {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) :
    Integrable (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ (φ (n + 1) y) * aPlusSector n (ψ n) y) volume := by
  have h0 := integrable_conj_aPlusSector_mul_of_inDomainV hψ hφ n
  refine ⟨(continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (φ (n + 1)))).mul
    (AEStronglyMeasurable.aPlusSector (Lp.aestronglyMeasurable (ψ n))), ?_⟩
  have hfin := h0.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin ⊢
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y ↦ ?_)) hfin
  rw [eNorm_mul, eNorm_mul, mul_comm]; congr 1 <;> simp [eNorm_eq_nnNorm]

/-- For every $\phi, \psi \in V$ and $n \in \mathbb{N}$, the pairing
$\overline{\hat A^-_{n+1} \phi_{n+1}}\, \psi_n$ is Lebesgue integrable on
$\mathrm{ConfigSpace}\, n$. -/
theorem integrable_conj_aMinusSector_mul_of_inDomainV {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) :
    Integrable (fun x : ConfigSpace n ↦
      starRingEnd ℂ (aMinusSector n (φ (n + 1)) x) * ψ n x) volume := by
  have h0 := integrable_conj_mul_aMinusSector_of_inDomainV hψ hφ n
  refine ⟨(continuous_star.comp_aestronglyMeasurable
      (AEStronglyMeasurable.aMinusSector (Lp.aestronglyMeasurable (φ (n + 1))))).mul
    (Lp.aestronglyMeasurable (ψ n)), ?_⟩
  have hfin := h0.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin ⊢
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hfin
  rw [eNorm_mul, eNorm_mul, mul_comm]; congr 1 <;> simp [eNorm_eq_nnNorm]

/-- Conjugate uncutoff Fubini pairing identity on $V$:
$\int \overline{\phi_{n+1}}\, \hat A^+_n \psi_n =
\int \overline{\hat A^-_{n+1} \phi_{n+1}}\, \psi_n$. -/
theorem integral_conj_mul_aPlusSector_eq_aMinusSector_mul {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) (n : ℕ) :
    (∫ y : ConfigSpace (n + 1), starRingEnd ℂ (φ (n + 1) y) * aPlusSector n (ψ n) y) =
      ∫ x : ConfigSpace n, starRingEnd ℂ (aMinusSector n (φ (n + 1)) x) * ψ n x := by
  have h := congrArg (starRingEnd ℂ) (integral_conj_aPlusSector_mul_eq_mul_aMinusSector hψ hφ n)
  rw [← integral_conj, ← integral_conj] at h
  have hL : (fun y : ConfigSpace (n + 1) ↦
        star (starRingEnd ℂ (aPlusSector n (ψ n) y) * φ (n + 1) y)) =
      fun y ↦ starRingEnd ℂ (φ (n + 1) y) * aPlusSector n (ψ n) y := by
    ext y; simp [mul_comm]
  have hR : (fun x : ConfigSpace n ↦
        star (starRingEnd ℂ (ψ n x) * aMinusSector n (φ (n + 1)) x)) =
      fun x ↦ starRingEnd ℂ (aMinusSector n (φ (n + 1)) x) * ψ n x := by
    ext x; simp [mul_comm]
  change (∫ y : ConfigSpace (n + 1), star (starRingEnd ℂ (aPlusSector n (ψ n) y) *
      φ (n + 1) y)) =
      ∫ x : ConfigSpace n, star (starRingEnd ℂ (ψ n x) * aMinusSector n (φ (n + 1)) x) at h
  rwa [hL, hR] at h

end Papers.arxiv_2311_12870
end
end
