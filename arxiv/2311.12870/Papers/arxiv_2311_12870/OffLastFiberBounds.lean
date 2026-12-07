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

public import Papers.arxiv_2311_12870.CandidateSetW
public import Papers.arxiv_2311_12870.SupportBoxes

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Off-Last Fiber Integrability and $L^2$ Lintegral Bounds

This module formalizes the Section 5 diagonal ($l = j$) and off-diagonal ($l \ne j$) off-last
annihilation fiber integrability and squared-$L^2$ lintegral bounds for recursive candidate steps
$\chi_{n+2, j} g$ from Mads J. Damgaard, *Self-adjointness of a simplified Dirac interaction
operator without any cutoffs* (`arXiv:2311.12870v4`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 5 diagonal and off-diagonal fiber bounds: `diag_aMinus_chiStepTerm_lintegral_sq_le`,
  `offDiag_aMinus_chiStepTerm_lintegral_sq_le`, `integrable_diag_fiber_chiStepTerm`,
  `integrable_offDiag_fiber_chiStepTerm`, `lintegral_le_chiStepSplit`,
  `lintegral_weight_inv_norm_eq`, `measurable_chiWeightF`, `chiWeightF_le_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_12870

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

private theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]

theorem lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_natCast, Nat.cast_ofNat, one_div,
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  exact lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

theorem lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [lintegral_enorm_sq_eq_eLpNorm_sq (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

theorem memLp_two_and_norm_sq_le_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal B) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ^ 2 ≤ B := by
  have heq := lintegral_enorm_sq_eq_eLpNorm_sq hf
  have hsq_lt : eLpNorm f 2 μ ^ 2 < ∞ := heq ▸ hle.trans_lt ENNReal.ofReal_lt_top
  have hlt : eLpNorm f 2 μ < ∞ := by
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat] at hsq_lt
    have h1 := ENNReal.rpow_lt_top_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by positivity) hsq_lt.ne
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
  exact ⟨hlt, by rw [← ENNReal.toReal_pow, ← heq]; exact ENNReal.toReal_le_of_le_ofReal hB hle⟩

private theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

theorem one_le_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    nlinarith [hf a (Finset.mem_cons_self a s), ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem lintegral_compl_ball3_inv_norm_fifth {R : ℝ} (hR : 0 < R) :
    (∫⁻ q : Vec3, ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q)) =
      ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * Real.log R)) := by
  have hint := (integrableOn_inv_norm_fifth_compl_ball3 hR).integrable_indicator
    (measurableSet_ball3 R).compl
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q),
    MeasureTheory.integral_indicator (measurableSet_ball3 R).compl,
    integral_compl_ball3_inv_norm_fifth hR]
  congr 2; rw [neg_mul, Real.exp_neg, mul_comm (2 : ℝ) (Real.log R), Real.exp_mul,
    Real.exp_log hR, Real.rpow_two]

theorem lintegral_weight_inv_norm_eq :
    (∫⁻ q : Vec3, ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 4 * ‖q‖)⁻¹)) =
      ENNReal.ofReal (2 * Real.pi / 3) :=
  (ofReal_integral_eq_lintegral_ofReal integrable_weight_inv_norm
    (ae_of_all _ fun _ ↦ by positivity)).symm.trans
      (congrArg ENNReal.ofReal integral_weight_inv_norm)

private theorem hasDerivAt_neg_inv_two_mul_sq_add_one (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(2 * (t ^ 2 + 1))⁻¹) (r * ((r ^ 2 + 1) ^ 2)⁻¹) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  convert ((((hasDerivAt_pow 2 r).add_const 1).const_mul 2).inv (by positivity)).neg using 1
  have hne : r ^ 2 + 1 ≠ 0 := hpos.ne'; field_simp; ring

private theorem tendsto_neg_inv_two_mul_sq_add_one_atTop :
    Tendsto (fun t : ℝ ↦ -(2 * (t ^ 2 + 1))⁻¹) atTop (𝓝 0) :=
  (neg_zero : -(0 : ℝ) = 0) ▸ (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_add tendsto_const_nhds))).neg

private theorem integrable_sq_add_one_sq_inv_norm :
    Integrable (fun q : Vec3 ↦ ((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹) volume := by
  rw [integrable_radial_vec3_iff (f := fun r : ℝ ↦ ((r ^ 2 + 1) ^ 2 * r)⁻¹)]
  refine (integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_neg_inv_two_mul_sq_add_one r)
    (fun r hr ↦ by have : 0 < r := hr; positivity)
    tendsto_neg_inv_two_mul_sq_add_one_atTop).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'; field_simp

private theorem integral_sq_add_one_sq_inv_norm :
    (∫ q : Vec3, ((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹) = 2 * Real.pi := by
  rw [integral_radial_vec3 (fun r : ℝ ↦ ((r ^ 2 + 1) ^ 2 * r)⁻¹)]
  have hc : EqOn (fun r : ℝ ↦ r ^ 2 * ((r ^ 2 + 1) ^ 2 * r)⁻¹)
      (fun r : ℝ ↦ r * ((r ^ 2 + 1) ^ 2)⁻¹) (Ioi 0) := fun r hr ↦ by
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hc,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hasDerivAt_neg_inv_two_mul_sq_add_one r)
      (fun r hr ↦ by have : 0 < r := hr; positivity) tendsto_neg_inv_two_mul_sq_add_one_atTop]
  ring

private theorem succAbove_castSucc_last {n : ℕ} (l : Fin (n + 1)) :
    l.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
  ext; simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ,
    Fin.val_last]; split_ifs <;> omega

private theorem insertCoord_castSucc_last {n : ℕ} (l : Fin (n + 1)) (q : Vec3)
    (k : PhotonMomenta (n + 1)) :
    insertCoord l.castSucc q k (Fin.last (n + 1)) = k (Fin.last n) := by
  rw [← succAbove_castSucc_last l, insertCoord_apply_succAbove]

private theorem succAbove_castSucc_comm {n : ℕ} (l : Fin (n + 1)) (m : Fin n) :
    (l.succAbove m).castSucc = l.castSucc.succAbove m.castSucc := by
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ]

private theorem init_insertCoord_castSucc {n : ℕ} (l : Fin (n + 1)) (q : Vec3)
    (k : PhotonMomenta (n + 1)) :
    Fin.init (insertCoord l.castSucc q k) = insertCoord l q (Fin.init k) := by
  funext i; by_cases hil : i = l
  · subst hil; change insertCoord i.castSucc q k i.castSucc = insertCoord i q (Fin.init k) i
    rw [insertCoord_apply_self, insertCoord_apply_self]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hil
    change insertCoord l.castSucc q k (l.succAbove m).castSucc =
      insertCoord l q (Fin.init k) (l.succAbove m)
    rw [succAbove_castSucc_comm, insertCoord_apply_succAbove, insertCoord_apply_succAbove]; rfl

private theorem succAbove_succAbove_comm {m' : ℕ} {l j : Fin (m' + 2)}
    {l' j' : Fin (m' + 1)} (hl' : j.succAbove l' = l) (hj' : l.succAbove j' = j) (s : Fin m') :
    j.succAbove (l'.succAbove s) = l.succAbove (j'.succAbove s) := by
  ext; have hl'_val := congr_arg Fin.val hl'; have hj'_val := congr_arg Fin.val hj'
  simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc,
    Fin.val_succ] at hl'_val hj'_val ⊢; split_ifs at hl'_val hj'_val ⊢ <;> omega

private theorem removeCoord_insertCoord_of_ne {m' : ℕ} {l j : Fin (m' + 2)}
    {l' j' : Fin (m' + 1)} (hl' : j.succAbove l' = l) (hj' : l.succAbove j' = j)
    (q : Vec3) (k0 : PhotonMomenta (m' + 1)) :
    removeCoord j (insertCoord l q k0) = insertCoord l' q (removeCoord j' k0) := by
  funext r; by_cases hrl : r = l'
  · subst hrl; rw [removeCoord_apply, hl', insertCoord_apply_self, insertCoord_apply_self]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hrl
    rw [removeCoord_apply, insertCoord_apply_succAbove, removeCoord_apply,
      succAbove_succAbove_comm hl' hj', insertCoord_apply_succAbove]

private theorem measurePreserving_chiStepSplit (n : ℕ) (j : Fin (n + 1)) :
    MeasurePreserving
      (fun x : ConfigSpace (n + 2) ↦
        (((removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))),
          x.1 j.castSucc), x.1 (Fin.last (n + 1))))
      volume volume := by
  have h1 := measurePreserving_removeCoord_add_prod (Fin.last (n + 1))
  have h2 := (measurePreserving_removeCoord_add_prod j).prod
    (MeasurePreserving.id (volume : Measure Vec3))
  convert h2.comp h1 using 1
  funext x; simp only [Function.comp_apply, removeCoord_last]; ext <;> simp [Fin.init]; abel

private theorem lintegral_le_removeCoord_last {n : ℕ} {f : ConfigSpace (n + 1) → ℝ≥0∞}
    (c0 : ℝ≥0∞) {w : Vec3 → ℝ≥0∞} (hw : AEMeasurable w volume)
    {H : ConfigSpace n → ℝ≥0∞} (hH : AEMeasurable H volume)
    (hf : ∀ x, f x ≤ c0 * (w (x.1 (Fin.last n)) * H (Fin.init x.1, x.2 + x.1 (Fin.last n)))) :
    (∫⁻ x, f x) ≤ c0 * (∫⁻ kn : Vec3, w kn) * ∫⁻ z : ConfigSpace n, H z := by
  let F : ConfigSpace n × Vec3 → ℝ≥0∞ := fun p ↦ c0 * (w p.2 * H p.1)
  have hmF : AEMeasurable F volume := aemeasurable_const.mul
    ((hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hH.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hmp := measurePreserving_removeCoord_add_prod (Fin.last n)
  calc (∫⁻ x : ConfigSpace (n + 1), f x)
    _ ≤ ∫⁻ p : ConfigSpace n × Vec3, F p :=
        (lintegral_mono (g := fun x ↦
            F ((removeCoord (Fin.last n) x.1, x.2 + x.1 (Fin.last n)), x.1 (Fin.last n)))
          fun x ↦ by dsimp only [F]; rw [removeCoord_last]; exact hf x).trans_eq
          (by rw [← hmp.map_eq, lintegral_map' (hmp.map_eq ▸ hmF) hmp.aemeasurable])
    _ = c0 * (∫⁻ kn : Vec3, w kn) * ∫⁻ z : ConfigSpace n, H z := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmF]
        simp_rw [fun z : ConfigSpace n ↦ show (∫⁻ kn : Vec3, F (z, kn)) =
            (c0 * ∫⁻ kn : Vec3, w kn) * H z by
          dsimp only [F]
          rw [lintegral_const_mul'' _ (hw.mul_const _), lintegral_mul_const'' _ hw, mul_assoc]]
        exact lintegral_const_mul'' _ hH

theorem lintegral_le_chiStepSplit {n : ℕ} (j : Fin (n + 1))
    {f : ConfigSpace (n + 2) → ℝ≥0∞} (c0 : ℝ≥0∞) {wKn wKj : Vec3 → ℝ≥0∞}
    (hmKn : AEMeasurable wKn volume) (hmKj : AEMeasurable wKj volume)
    {H : ConfigSpace n → ℝ≥0∞} (hmH : AEMeasurable H volume)
    (hf : ∀ x, f x ≤ c0 * (wKn (x.1 (Fin.last (n + 1))) * (wKj (x.1 j.castSucc) *
      H (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1)))))) :
    (∫⁻ x, f x) ≤
      c0 * (∫⁻ kn : Vec3, wKn kn) * ((∫⁻ kj : Vec3, wKj kj) * ∫⁻ z : ConfigSpace n, H z) := by
  let F1 : ConfigSpace n × Vec3 → ℝ≥0∞ := fun zq ↦ wKj zq.2 * H zq.1
  have hmF1 : AEMeasurable F1 volume :=
    (hmKj.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hmH.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  let F : (ConfigSpace n × Vec3) × Vec3 → ℝ≥0∞ := fun p ↦ c0 * (wKn p.2 * F1 p.1)
  have hmF : AEMeasurable F volume := aemeasurable_const.mul
    ((hmKn.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hmF1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hmp := measurePreserving_chiStepSplit n j
  calc (∫⁻ x : ConfigSpace (n + 2), f x)
    _ ≤ ∫⁻ p : (ConfigSpace n × Vec3) × Vec3, F p :=
        (lintegral_mono (g := fun x ↦
            F (((removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))),
              x.1 j.castSucc), x.1 (Fin.last (n + 1)))) hf).trans_eq
          (by rw [← hmp.map_eq, lintegral_map' (hmp.map_eq ▸ hmF) hmp.aemeasurable])
    _ = c0 * (∫⁻ kn : Vec3, wKn kn) * ∫⁻ zq : ConfigSpace n × Vec3, F1 zq := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmF]
        simp_rw [fun zq : ConfigSpace n × Vec3 ↦ show (∫⁻ kn : Vec3, F (zq, kn)) =
            (c0 * ∫⁻ kn : Vec3, wKn kn) * F1 zq by
          dsimp only [F]
          rw [lintegral_const_mul'' _ (hmKn.mul_const _), lintegral_mul_const'' _ hmKn, mul_assoc]]
        rw [lintegral_const_mul'' _ hmF1, mul_assoc]
    _ = c0 * (∫⁻ kn : Vec3, wKn kn) * ((∫⁻ kj : Vec3, wKj kj) * ∫⁻ z : ConfigSpace n, H z) := by
        congr 1; rw [Measure.volume_eq_prod, lintegral_prod _ hmF1]
        simp_rw [fun z : ConfigSpace n ↦ show (∫⁻ kj : Vec3, F1 (z, kj)) =
            (∫⁻ kj : Vec3, wKj kj) * H z by
          dsimp only [F1]; rw [lintegral_mul_const'' _ hmKj]]
        exact lintegral_const_mul'' _ hmH

private theorem measurable_chiWeightF {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) : Measurable (chiWeightF n D) := by
  have heq : chiWeightF n D = (shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
      (fun _ ↦ Real.sqrt ((n + 2 : ℕ) : ℝ) /
        (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ))) := funext (chiWeightF_apply n D)
  rw [heq]; exact measurable_const.indicator
    ((MeasurableSet.shellE (n + 1)).inter (MeasurableSet.extendPhotonSet hD.compl))

private theorem chiWeightF_le_const (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (k : PhotonMomenta (n + 2)) :
    chiWeightF n D k ≤
      Real.sqrt ((n + 2 : ℕ) : ℝ) / (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  rw [chiWeightF_apply]; by_cases hk : k ∈ shellE (n + 1) ∩ extendPhotonSet Dᶜ
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk]; positivity

private theorem measurable_insertCoord_right {n : ℕ} (i : Fin (n + 1)) (k : PhotonMomenta n) :
    Measurable (fun q : Vec3 ↦ insertCoord i q k) :=
  (measurePreserving_insertCoord i).measurable.comp (measurable_id.prodMk measurable_const)

/-! #### 1. Diagonal Off-Last Case ($l = j$) -/

private theorem erase_prod_insertCoord_indep {n : ℕ} (j : Fin (n + 1)) (q : Vec3)
    (k0 : PhotonMomenta n) :
    (∏ i ∈ Finset.univ.erase j, (‖insertCoord j q k0 i‖ ^ 2 + 1) ^ 2) =
      ∏ m : Fin n, (‖k0 m‖ ^ 2 + 1) ^ 2 := by
  have hpos : 0 < (‖insertCoord j q k0 j‖ ^ 2 + 1) ^ 2 := by positivity
  refine mul_left_cancel₀ hpos.ne' ?_
  rw [Finset.mul_prod_erase Finset.univ
      (fun i : Fin (n + 1) ↦ (‖insertCoord j q k0 i‖ ^ 2 + 1) ^ 2) (Finset.mem_univ j),
    j.prod_univ_succAbove (fun i : Fin (n + 1) ↦ (‖insertCoord j q k0 i‖ ^ 2 + 1) ^ 2)]
  exact congrArg _ (Finset.prod_congr rfl fun m _ ↦ by rw [insertCoord_apply_succAbove])

private theorem diag_fiber_chiStepTerm_eq (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (j : Fin (n + 1)) (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) (q : Vec3) :
    (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm n D j g (insertCoord j.castSucc q x.1, x.2 - q) =
      (((chiWeightF n D (insertCoord j.castSucc q x.1) * (((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹)) : ℝ) : ℂ) *
        ((((-Real.exp (-((n + 2 : ℕ) : ℝ)) *
            (ball3 1)ᶜ.indicator (fun v ↦ (Real.sqrt (‖v‖ ^ 5))⁻¹) (x.1 (Fin.last n)) *
            (∏ m : Fin n, (‖Fin.init x.1 m‖ ^ 2 + 1) ^ 2)⁻¹) : ℝ) : ℂ) *
          g (Fin.init x.1, x.2 + x.1 (Fin.last n))) := by
  let k' : PhotonMomenta (n + 2) := insertCoord j.castSucc q x.1
  have hk'_init := init_insertCoord_castSucc j q x.1
  have hk'_last : k' (Fin.last (n + 1)) = x.1 (Fin.last n) := insertCoord_castSucc_last j q x.1
  have hk'_j : k' j.castSucc = q := insertCoord_apply_self j.castSucc q x.1
  have hk'_rem : removeCoord j (Fin.init k') = Fin.init x.1 := by
    rw [hk'_init, removeCoord_insertCoord_self]
  have hrecoil : x.2 - q + k' j.castSucc + k' (Fin.last (n + 1)) = x.2 + x.1 (Fin.last n) := by
    rw [hk'_j, hk'_last]; abel
  have hprod : (∏ i ∈ Finset.univ.erase j, (‖k' i.castSucc‖ ^ 2 + 1) ^ 2) =
      ∏ m : Fin n, (‖Fin.init x.1 m‖ ^ 2 + 1) ^ 2 := by
    rw [← erase_prod_insertCoord_indep j q (Fin.init x.1)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      change (‖(Fin.init k') i‖ ^ 2 + 1) ^ 2 = _; rw [hk'_init]
  change (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * chiStepTerm n D j g (k', x.2 - q) = _
  rw [chiStepTerm_eq_factored]; dsimp only
  rw [hrecoil, hk'_last, hk'_j, hk'_rem, hprod, ← mul_assoc, ← mul_assoc]; congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have hinv_sq : (Real.sqrt ‖q‖)⁻¹ * (Real.sqrt ‖q‖)⁻¹ = ‖q‖⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (norm_nonneg q)]
  dsimp [k']; simp only [div_eq_mul_inv, mul_inv]
  linear_combination -Real.exp (-((n + 2 : ℕ) : ℝ)) *
    (ball3 1)ᶜ.indicator (fun v ↦ (Real.sqrt (‖v‖ ^ 5))⁻¹) (x.1 (Fin.last n)) *
    chiWeightF n D (insertCoord j.castSucc q x.1) * ((‖q‖ ^ 2 + 1) ^ 2)⁻¹ *
    (∏ m : Fin n, (‖Fin.init x.1 m‖ ^ 2 + 1) ^ 2)⁻¹ * hinv_sq

theorem integrable_diag_fiber_chiStepTerm {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) (j : Fin (n + 1)) (g : ConfigSpace n → ℂ)
    (x : ConfigSpace (n + 1)) :
    Integrable (fun q : Vec3 ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      chiStepTerm n D j g (insertCoord j.castSucc q x.1, x.2 - q)) volume := by
  rw [funext (diag_fiber_chiStepTerm_eq n D j g x)]
  have hm_w : Measurable (fun q : Vec3 ↦
      chiWeightF n D (insertCoord j.castSucc q x.1) * (((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹)) :=
    ((measurable_chiWeightF hD).comp (measurable_insertCoord_right j.castSucc x.1)).mul
      ((((continuous_norm.pow 2).add continuous_const).pow 2).mul continuous_norm).measurable.inv
  refine (integrable_sq_add_one_sq_inv_norm.mono' hm_w.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)).ofReal.mul_const _
  have hinv : 0 ≤ ((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (chiWeightF_nonneg n D _) hinv)]
  exact mul_le_of_le_one_left hinv (chiWeightF_le_one n D _)

theorem diag_aMinus_chiStepTerm_lintegral_sq_le {n : ℕ}
    {D : Set (PhotonMomenta (n + 1))} (hD : MeasurableSet D) (j : Fin (n + 1))
    {g : ConfigSpace n → ℂ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x : ConfigSpace (n + 1),
        ‖aMinusTerm (n + 1) j.castSucc (chiStepTerm n D j g) x‖ₑ ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi / ((n + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ))) *
        ∫⁻ z : ConfigSpace n, ‖g z‖ₑ ^ 2 := by
  let R : ℝ := Real.exp (Real.exp ((n + 2 : ℕ) : ℝ) / 2)
  have hpt : ∀ x : ConfigSpace (n + 1),
      ‖aMinusTerm (n + 1) j.castSucc (chiStepTerm n D j g) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-2 * ((n + 2 : ℕ) : ℝ))) *
          (ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) (x.1 (Fin.last n))) *
            ‖g (Fin.init x.1, x.2 + x.1 (Fin.last n))‖ₑ ^ 2) := fun x ↦ by
    by_cases hkn : x.1 (Fin.last n) ∈ (ball3 R)ᶜ
    · have h1mem : x.1 (Fin.last n) ∈ (ball3 1)ᶜ := by
        rw [mem_compl_iff, mem_ball3_iff, not_lt] at hkn ⊢
        exact (Real.one_le_exp (by positivity)).trans hkn
      let C_x : ℝ := Real.exp (-((n + 2 : ℕ) : ℝ)) *
        (Real.sqrt (‖x.1 (Fin.last n)‖ ^ 5))⁻¹ * ‖g (Fin.init x.1, x.2 + x.1 (Fin.last n))‖
      let K_n : ℝ := Real.sqrt ((n + 2 : ℕ) : ℝ) / (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ))
      have hdom : ∀ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          chiStepTerm n D j g (insertCoord j.castSucc q x.1, x.2 - q)‖ ≤
          (K_n * C_x) * (((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹) := fun q ↦ by
        rw [diag_fiber_chiStepTerm_eq, Set.indicator_of_mem h1mem, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real]
        have hq_inv : 0 ≤ ((‖q‖ ^ 2 + 1) ^ 2 * ‖q‖)⁻¹ := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (chiWeightF_nonneg n D _) hq_inv), Real.norm_eq_abs]
        have hprod_inv : (∏ m : Fin n, (‖Fin.init x.1 m‖ ^ 2 + 1) ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_prod_finset _ _ fun m _ ↦
            by nlinarith [sq_nonneg ‖Fin.init x.1 m‖])
        have habs : |-Real.exp (-((n + 2 : ℕ) : ℝ)) * (Real.sqrt (‖x.1 (Fin.last n)‖ ^ 5))⁻¹ *
            (∏ m : Fin n, (‖Fin.init x.1 m‖ ^ 2 + 1) ^ 2)⁻¹| ≤
            Real.exp (-((n + 2 : ℕ) : ℝ)) * (Real.sqrt (‖x.1 (Fin.last n)‖ ^ 5))⁻¹ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hprod_inv
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (chiWeightF_le_const n D _) hq_inv)
          (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) (by positivity)
          (by positivity)).trans_eq (by dsimp [C_x]; ring)
      have hint_le : ‖∫ q : Vec3, (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          chiStepTerm n D j g (insertCoord j.castSucc q x.1, x.2 - q)‖ ≤
          (Real.sqrt ((n + 2 : ℕ) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * C_x := by
        refine ((norm_integral_le_integral_norm _).trans
          (integral_mono (integrable_diag_fiber_chiStepTerm hD j g x).norm
            (integrable_sq_add_one_sq_inv_norm.const_mul (K_n * C_x)) hdom)).trans_eq ?_
        rw [integral_const_mul, integral_sq_add_one_sq_inv_norm]; dsimp [K_n]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hn1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hnorm_le : ‖aMinusTerm (n + 1) j.castSucc (chiStepTerm n D j g) x‖ ≤
          (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * Real.exp (-((n + 2 : ℕ) : ℝ)) *
            (Real.sqrt (‖x.1 (Fin.last n)‖ ^ 5))⁻¹ *
            ‖g (Fin.init x.1, x.2 + x.1 (Fin.last n))‖ := by
        rw [aMinusTerm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          show ((n + 1 : ℕ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
        refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
        dsimp [C_x]; have hn2 : Real.sqrt ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hsq : ‖aMinusTerm (n + 1) j.castSucc (chiStepTerm n D j g) x‖ ^ 2 ≤
          (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-2 * ((n + 2 : ℕ) : ℝ))) *
            ((‖x.1 (Fin.last n)‖ ^ 5)⁻¹ * ‖g (Fin.init x.1, x.2 + x.1 (Fin.last n))‖ ^ 2) := by
        refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_le).trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
          inv_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]; ring_nf
      rw [Set.indicator_of_mem hkn, enorm_sq_eq, enorm_sq_eq,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq
    · have hq0 : ∀ q : Vec3,
          chiStepTerm n D j g (insertCoord j.castSucc q x.1, x.2 - q) = 0 := fun q ↦ by
        rw [chiStepTerm_apply, Set.indicator_of_notMem fun hm ↦ hkn <| by
          rw [mem_compl_iff, mem_ball3_iff, not_lt]
          have hlt := exp_exp_div_two_lt_norm_last_of_mem_shellE n hm.1
          dsimp only at hlt; rw [insertCoord_castSucc_last] at hlt; exact hlt.le]; simp
      simp [aMinusTerm_apply, hq0]
  let c0 : ℝ≥0∞ := ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)))
  let wKn : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q)
  have hmKn : Measurable wKn := ENNReal.measurable_ofReal.comp
    (((continuous_norm.pow 5).measurable.inv).indicator (measurableSet_ball3 R).compl)
  have hKn_val : ∫⁻ kn : Vec3, wKn kn =
      ENNReal.ofReal (2 * Real.pi * Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ))) := by
    dsimp [wKn, R]
    rw [lintegral_compl_ball3_inv_norm_fifth (Real.exp_pos _), Real.log_exp]; ring_nf
  refine (lintegral_le_removeCoord_last c0 hmKn.aemeasurable (hg.eNorm.pow_const 2) hpt).trans_eq
    ?_
  rw [hKn_val]; dsimp [c0]; rw [← ENNReal.ofReal_mul (by positivity)]
  congr 2; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-! #### 2. Off-Diagonal Off-Last Case ($l \ne j$) -/

private def offDiagG {m' : ℕ} (l' : Fin (m' + 1)) (g0 : ConfigSpace (m' + 1) → ℂ)
    (z : ConfigSpace m') : ℝ≥0∞ :=
  ∫⁻ q : Vec3, ‖g0 (insertCoord l' q z.1, z.2 - q)‖ₑ ^ 2

private theorem measurable_offDiagG {m' : ℕ} (l' : Fin (m' + 1))
    {g0 : ConfigSpace (m' + 1) → ℂ} (hg0 : Measurable g0) : Measurable (offDiagG l' g0) :=
  (((hg0.comp (measurePreserving_insertCoord_sub l').measurable).eNorm).pow_const 2
    |>.lintegral_prod_right')

private theorem lintegral_offDiagG {m' : ℕ} (l' : Fin (m' + 1))
    {g0 : ConfigSpace (m' + 1) → ℂ} (hg0 : Measurable g0) :
    (∫⁻ z : ConfigSpace m', offDiagG l' g0 z) = ∫⁻ w : ConfigSpace (m' + 1), ‖g0 w‖ₑ ^ 2 := by
  have hm_comp : Measurable (fun zq : ConfigSpace m' × Vec3 ↦
      ‖g0 (insertCoord l' zq.2 zq.1.1, zq.1.2 - zq.2)‖ₑ ^ 2) :=
    ((hg0.comp (measurePreserving_insertCoord_sub l').measurable).eNorm).pow_const 2
  dsimp [offDiagG]; rw [← lintegral_prod _ hm_comp.aemeasurable, ← Measure.volume_eq_prod]
  have hmp_sub := measurePreserving_insertCoord_sub (n := m') l'
  rw [← hmp_sub.map_eq, lintegral_map (hg0.eNorm.pow_const 2) hmp_sub.measurable]

private theorem offDiag_enorm_le {m' : ℕ} (D : Set (PhotonMomenta (m' + 2)))
    {l j : Fin (m' + 2)} (hlj : l ≠ j) {l' j' : Fin (m' + 1)}
    (hl' : j.succAbove l' = l) (hj' : l.succAbove j' = j)
    (g0 : ConfigSpace (m' + 1) → ℂ) (x : ConfigSpace (m' + 2)) (q : Vec3) :
    ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ ≤
      (ENNReal.ofReal (Real.exp (-((m' + 3 : ℕ) : ℝ)) *
          (Real.sqrt ((m' + 3 : ℕ) : ℝ) / (2 * Real.pi * Real.sqrt ((m' + 2 : ℕ) : ℝ)))) *
        ENNReal.ofReal ((ball3 (Real.exp (Real.exp ((m' + 3 : ℕ) : ℝ) / 2)))ᶜ.indicator
          (fun v ↦ (Real.sqrt (‖v‖ ^ 5))⁻¹) (x.1 (Fin.last (m' + 1)))) *
        ENNReal.ofReal (((‖x.1 j'.castSucc‖ ^ 2 + 1) ^ 2 * Real.sqrt ‖x.1 j'.castSucc‖)⁻¹)) *
      (ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 2 * Real.sqrt ‖q‖)⁻¹) *
        ‖g0 (insertCoord l' q (removeCoord j' (Fin.init x.1)),
          x.2 + x.1 j'.castSucc + x.1 (Fin.last (m' + 1)) - q)‖ₑ) := by
  let R : ℝ := Real.exp (Real.exp ((m' + 3 : ℕ) : ℝ) / 2)
  let k' : PhotonMomenta (m' + 3) := insertCoord l.castSucc q x.1
  by_cases hmem : k' ∈ shellE (m' + 2) ∩ extendPhotonSet Dᶜ
  · have hRmem : x.1 (Fin.last (m' + 1)) ∈ (ball3 R)ᶜ := by
      rw [mem_compl_iff, mem_ball3_iff, not_lt]
      have hlt := exp_exp_div_two_lt_norm_last_of_mem_shellE (m' + 1) hmem.1
      dsimp only [k'] at hlt; rw [insertCoord_castSucc_last] at hlt; exact hlt.le
    have h1mem : k' (Fin.last (m' + 2)) ∈ (ball3 1)ᶜ := by
      rw [mem_compl_iff, mem_ball3_iff, not_lt]; exact (one_lt_norm_last_of_mem_shellE hmem.1).le
    have hk'_init := init_insertCoord_castSucc l q x.1
    have hk'_last : k' (Fin.last (m' + 2)) = x.1 (Fin.last (m' + 1)) :=
      insertCoord_castSucc_last l q x.1
    have hk'_j : k' j.castSucc = x.1 j'.castSucc := by
      change (Fin.init k') j = _; rw [hk'_init, ← hj', insertCoord_apply_succAbove]; rfl
    have hk'_l : k' l.castSucc = q := insertCoord_apply_self l.castSucc q x.1
    have hk'_rem : removeCoord j (Fin.init k') =
        insertCoord l' q (removeCoord j' (Fin.init x.1)) := by
      rw [hk'_init, removeCoord_insertCoord_of_ne hl' hj']
    have hrecoil : x.2 - q + k' j.castSucc + k' (Fin.last (m' + 2)) =
        x.2 + x.1 j'.castSucc + x.1 (Fin.last (m' + 1)) - q := by rw [hk'_j, hk'_last]; abel
    have hprod_inv : (∏ i ∈ Finset.univ.erase j, (‖k' i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹ ≤
        ((‖q‖ ^ 2 + 1) ^ 2)⁻¹ := by
      have hl_mem : l ∈ (Finset.univ : Finset (Fin (m' + 2))).erase j :=
        Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase j)
        (fun i : Fin (m' + 2) ↦ (‖k' i.castSucc‖ ^ 2 + 1) ^ 2) hl_mem, hk'_l]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity)
        (one_le_prod_finset _ _ fun i _ ↦ by nlinarith [sq_nonneg ‖k' i.castSucc‖]))
    change ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * chiStepTerm (m' + 1) D j g0 (k', x.2 - q)‖ₑ ≤ _
    rw [chiStepTerm_eq_factored]; dsimp only
    rw [hrecoil, Set.indicator_of_mem h1mem, Set.indicator_of_mem hRmem, hk'_last, hk'_j, hk'_rem,
      ← mul_assoc, eNorm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    let a_kn : ℝ := (Real.sqrt (‖x.1 (Fin.last (m' + 1))‖ ^ 5))⁻¹
    let a_kj : ℝ := ((‖x.1 j'.castSucc‖ ^ 2 + 1) ^ 2 * Real.sqrt ‖x.1 j'.castSucc‖)⁻¹
    have hreal : ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          (((-Real.exp (-((m' + 3 : ℕ) : ℝ)) * a_kn * (chiWeightF (m' + 1) D k' * a_kj) *
            (∏ i ∈ Finset.univ.erase j, (‖k' i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) : ℝ) : ℂ)‖ ≤
          (Real.exp (-((m' + 3 : ℕ) : ℝ)) * (Real.sqrt ((m' + 3 : ℕ) : ℝ) /
            (2 * Real.pi * Real.sqrt ((m' + 2 : ℕ) : ℝ)))) * a_kn * a_kj *
            (((‖q‖ ^ 2 + 1) ^ 2 * Real.sqrt ‖q‖)⁻¹) := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity),
        abs_of_nonneg (mul_nonneg (chiWeightF_nonneg _ _ _) (by positivity)),
        abs_of_nonneg (by positivity)]
      have hmul := mul_le_mul (chiWeightF_le_const (m' + 1) D k') hprod_inv
        (by positivity) (by positivity)
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hmul
        (show 0 ≤ Real.exp (-((m' + 3 : ℕ) : ℝ)) * a_kn * a_kj * (Real.sqrt ‖q‖)⁻¹ by
          positivity)).trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring))
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  · change ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * chiStepTerm (m' + 1) D j g0 (k', x.2 - q)‖ₑ ≤ _
    rw [chiStepTerm_apply]; dsimp only; rw [Set.indicator_of_notMem hmem]; simp

private theorem offDiag_fiber_lintegral_sq_le {m' : ℕ} (D : Set (PhotonMomenta (m' + 2)))
    {l j : Fin (m' + 2)} (hlj : l ≠ j) {l' j' : Fin (m' + 1)}
    (hl' : j.succAbove l' = l) (hj' : l.succAbove j' = j)
    {g0 : ConfigSpace (m' + 1) → ℂ} (hg0 : Measurable g0) (x : ConfigSpace (m' + 2)) :
    (∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ) ^ 2 ≤
      ENNReal.ofReal ((Real.exp (-2 * ((m' + 3 : ℕ) : ℝ)) * ((m' + 3 : ℕ) : ℝ)) /
          (6 * Real.pi * ((m' + 2 : ℕ) : ℝ))) *
        ENNReal.ofReal ((ball3 (Real.exp (Real.exp ((m' + 3 : ℕ) : ℝ) / 2)))ᶜ.indicator
          (fun v ↦ (‖v‖ ^ 5)⁻¹) (x.1 (Fin.last (m' + 1)))) *
        ENNReal.ofReal (((‖x.1 j'.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j'.castSucc‖)⁻¹) *
        offDiagG l' g0
          (removeCoord j' (Fin.init x.1), x.2 + x.1 j'.castSucc + x.1 (Fin.last (m' + 1))) := by
  let R : ℝ := Real.exp (Real.exp ((m' + 3 : ℕ) : ℝ) / 2)
  let c1 := ENNReal.ofReal (Real.exp (-((m' + 3 : ℕ) : ℝ)) *
    (Real.sqrt ((m' + 3 : ℕ) : ℝ) / (2 * Real.pi * Real.sqrt ((m' + 2 : ℕ) : ℝ))))
  let c2 := ENNReal.ofReal ((ball3 R)ᶜ.indicator
    (fun v ↦ (Real.sqrt (‖v‖ ^ 5))⁻¹) (x.1 (Fin.last (m' + 1))))
  let c3 := ENNReal.ofReal (((‖x.1 j'.castSucc‖ ^ 2 + 1) ^ 2 * Real.sqrt ‖x.1 j'.castSucc‖)⁻¹)
  let A_x : ℝ≥0∞ := c1 * c2 * c3
  let wKl : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 2 * Real.sqrt ‖q‖)⁻¹)
  let B_x : Vec3 → ℝ≥0∞ := fun q ↦ ‖g0 (insertCoord l' q (removeCoord j' (Fin.init x.1)),
    x.2 + x.1 j'.castSucc + x.1 (Fin.last (m' + 1)) - q)‖ₑ
  have hmKl : Measurable wKl := ENNReal.measurable_ofReal.comp
    ((((continuous_norm.pow 2).add continuous_const).pow 2).mul
      (Real.continuous_sqrt.comp continuous_norm)).measurable.inv
  have hmBx : Measurable B_x := (hg0.comp
    ((measurable_insertCoord_right l' _).prodMk (measurable_const.sub measurable_id))).eNorm
  have hmono : (∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ) ≤
      A_x * ∫⁻ q : Vec3, wKl q * B_x q :=
    (lintegral_mono fun q ↦ offDiag_enorm_le D hlj hl' hj' g0 x q).trans_eq
      (lintegral_const_mul'' A_x (hmKl.aemeasurable.mul hmBx.aemeasurable))
  have hwKl_sq : (∫⁻ q : Vec3, wKl q ^ 2) = ENNReal.ofReal (2 * Real.pi / 3) := by
    simp_rw [fun q : Vec3 ↦ show wKl q ^ 2 = ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 4 * ‖q‖)⁻¹) by
      dsimp [wKl]; rw [← ENNReal.ofReal_pow (by positivity), inv_pow, mul_pow,
        Real.sq_sqrt (norm_nonneg q)]; ring_nf]
    exact lintegral_weight_inv_norm_eq
  have hsq1 : (∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ) ^ 2 ≤
      A_x ^ 2 * (ENNReal.ofReal (2 * Real.pi / 3) * ∫⁻ q : Vec3, B_x q ^ 2) := by
    rw [← hwKl_sq]
    exact ((pow_le_pow_left' hmono 2).trans_eq (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left
      (lintegral_mul_sq_le hmKl.aemeasurable hmBx.aemeasurable) (by positivity))
  refine hsq1.trans_eq ?_
  have hc1_sq : c1 ^ 2 * ENNReal.ofReal (2 * Real.pi / 3) =
      ENNReal.ofReal ((Real.exp (-2 * ((m' + 3 : ℕ) : ℝ)) * ((m' + 3 : ℕ) : ℝ)) /
        (6 * Real.pi * ((m' + 2 : ℕ) : ℝ))) := by
    dsimp [c1]; rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hm2 : ((m' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring_nf
  have hc2_sq : c2 ^ 2 =
      ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) (x.1 (Fin.last (m' + 1)))) := by
    dsimp [c2]; rw [← ENNReal.ofReal_pow (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
    congr 1; by_cases hkn : x.1 (Fin.last (m' + 1)) ∈ (ball3 R)ᶜ
    · rw [Set.indicator_of_mem hkn, Set.indicator_of_mem hkn, inv_pow, Real.sq_sqrt (by positivity)]
    · simp [Set.indicator_of_notMem hkn]
  have hc3_sq : c3 ^ 2 =
      ENNReal.ofReal (((‖x.1 j'.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j'.castSucc‖)⁻¹) := by
    dsimp [c3]; rw [← ENNReal.ofReal_pow (by positivity), inv_pow, mul_pow,
      Real.sq_sqrt (norm_nonneg _)]; ring_nf
  rw [show A_x ^ 2 * (ENNReal.ofReal (2 * Real.pi / 3) * ∫⁻ q : Vec3, B_x q ^ 2) =
      (c1 ^ 2 * ENNReal.ofReal (2 * Real.pi / 3)) * c2 ^ 2 * c3 ^ 2 *
        ∫⁻ q : Vec3, B_x q ^ 2 by dsimp [A_x]; ring, hc1_sq, hc2_sq, hc3_sq]; rfl

theorem offDiag_aMinus_chiStepTerm_lintegral_sq_le {n : ℕ}
    {D : Set (PhotonMomenta (n + 1))} (l j : Fin (n + 1)) (hlj : l ≠ j)
    {g : ConfigSpace n → ℂ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x : ConfigSpace (n + 1),
        ‖aMinusTerm (n + 1) l.castSucc (chiStepTerm n D j g) x‖ₑ ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ))) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ))) *
        ∫⁻ z : ConfigSpace n, ‖g z‖ₑ ^ 2 := by
  cases n with
  | zero => exact False.elim (hlj (Fin.ext (by omega)))
  | succ m' =>
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hlj
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hlj.symm
    let g0 : ConfigSpace (m' + 1) → ℂ := hg.mk g
    have hg0_meas : Measurable g0 := hg.stronglyMeasurable_mk.measurable
    have hae_g : g =ᵐ[volume] g0 := hg.ae_eq_mk
    rw [lintegral_congr_ae ((aMinusTerm_congr_ae l.castSucc
        (chiStepTerm_congr_ae D j hae_g)).mono fun _ hx ↦ congrArg (fun c ↦ ‖c‖ₑ ^ 2) hx),
      ← lintegral_congr_ae (hae_g.symm.mono fun _ hz ↦ congrArg (fun c ↦ ‖c‖ₑ ^ 2) hz)]
    let R : ℝ := Real.exp (Real.exp ((m' + 3 : ℕ) : ℝ) / 2)
    let c0 : ℝ≥0∞ :=
      ENNReal.ofReal (Real.exp (-2 * ((m' + 3 : ℕ) : ℝ)) / (6 * Real.pi * ((m' + 2 : ℕ) : ℝ)))
    let wKn : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q)
    let wKj : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 4 * ‖q‖)⁻¹)
    have hmKn : Measurable wKn := ENNReal.measurable_ofReal.comp
      (((continuous_norm.pow 5).measurable.inv).indicator (measurableSet_ball3 R).compl)
    have hmKj : Measurable wKj := ENNReal.measurable_ofReal.comp
      ((((continuous_norm.pow 2).add continuous_const).pow 4).mul continuous_norm).measurable.inv
    have hmG := measurable_offDiagG l' hg0_meas
    have hpt : ∀ x : ConfigSpace (m' + 2),
        ‖aMinusTerm (m' + 2) l.castSucc (chiStepTerm (m' + 1) D j g0) x‖ₑ ^ 2 ≤
          c0 * (wKn (x.1 (Fin.last (m' + 1))) * (wKj (x.1 j'.castSucc) * offDiagG l' g0
            (removeCoord j' (Fin.init x.1), x.2 + x.1 j'.castSucc + x.1 (Fin.last (m' + 1))))) :=
      fun x ↦ by
      have hcast : ((m' + 2 : ℕ) + 1 : ℝ) = ((m' + 3 : ℕ) : ℝ) := by push_cast; ring
      have h1 : ‖aMinusTerm (m' + 2) l.castSucc (chiStepTerm (m' + 1) D j g0) x‖ₑ ≤
          ENNReal.ofReal ((Real.sqrt ((m' + 3 : ℕ) : ℝ))⁻¹) * ∫⁻ q : Vec3,
            ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
              chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ := by
        rw [aMinusTerm_apply, hcast, eNorm_mul, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
          coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) (by positivity)
      have hc : (ENNReal.ofReal ((Real.sqrt ((m' + 3 : ℕ) : ℝ))⁻¹)) ^ 2 *
          ENNReal.ofReal ((Real.exp (-2 * ((m' + 3 : ℕ) : ℝ)) * ((m' + 3 : ℕ) : ℝ)) /
            (6 * Real.pi * ((m' + 2 : ℕ) : ℝ))) = c0 := by
        dsimp [c0]; rw [← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; have hm3 : ((m' + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      refine (((pow_le_pow_left' h1 2).trans_eq (mul_pow _ _ 2)).trans
        (mul_le_mul_of_nonneg_left (offDiag_fiber_lintegral_sq_le D hlj hl' hj' hg0_meas x)
          (by positivity))).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc, mul_assoc, mul_assoc]
    have hKn_val : ∫⁻ kn : Vec3, wKn kn =
        ENNReal.ofReal (2 * Real.pi * Real.exp (-Real.exp ((m' + 3 : ℕ) : ℝ))) := by
      dsimp [wKn, R]; rw [lintegral_compl_ball3_inv_norm_fifth (Real.exp_pos _), Real.log_exp]
      ring_nf
    refine (lintegral_le_chiStepSplit j' c0 hmKn.aemeasurable hmKj.aemeasurable
      hmG.aemeasurable hpt).trans_eq ?_
    rw [hKn_val, lintegral_weight_inv_norm_eq, lintegral_offDiagG l' hg0_meas]
    dsimp [c0]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm2 : ((m' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring

theorem integrable_offDiag_fiber_chiStepTerm {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) {l j : Fin (n + 1)} (hlj : l ≠ j)
    {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    ∀ᵐ x : ConfigSpace (n + 1) ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm n D j g (insertCoord l.castSucc q x.1, x.2 - q)) volume := by
  cases n with
  | zero => exact False.elim (hlj (Fin.ext (by omega)))
  | succ m' =>
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hlj
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hlj.symm
    let g0 : ConfigSpace (m' + 1) → ℂ := hg.aestronglyMeasurable.mk g
    have hg0_meas : Measurable g0 := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hae_g : g =ᵐ[volume] g0 := hg.aestronglyMeasurable.ae_eq_mk
    have hmG := measurable_offDiagG l' hg0_meas
    have hG_lt_top : (∫⁻ z : ConfigSpace m', offDiagG l' g0 z) < ∞ := by
      rw [lintegral_offDiagG l' hg0_meas,
        lintegral_congr_ae (hae_g.symm.mono fun _ hw ↦ congrArg (fun c ↦ ‖c‖ₑ ^ 2) hw),
        lintegral_enorm_sq_eq_eLpNorm_sq hg.aestronglyMeasurable,
        ← ENNReal.rpow_natCast, Nat.cast_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hg.ne
    have hqmp := (measurePreserving_chiStepSplit m' j').quasiMeasurePreserving.fst.fst
    have hae_asm : ∀ᵐ x : ConfigSpace (m' + 2) ∂volume, AEStronglyMeasurable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          chiStepTerm (m' + 1) D j g (insertCoord l.castSucc q x.1, x.2 - q)) volume :=
      ((by fun_prop : Measurable (fun xq : ConfigSpace (m' + 2) × Vec3 ↦
          (((Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ))).aestronglyMeasurable.mul
        ((AEStronglyMeasurable.chiStepTerm hD j hg.aestronglyMeasurable).comp_measurePreserving
          (measurePreserving_insertCoord_sub l.castSucc))).prodMk_left
    have hae_fib_eq : ∀ᵐ x : ConfigSpace (m' + 2) ∂volume,
        (fun q : Vec3 ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          chiStepTerm (m' + 1) D j g (insertCoord l.castSucc q x.1, x.2 - q)) =ᵐ[volume]
        (fun q : Vec3 ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
          chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)) := by
      filter_upwards [ae_ae_of_ae_prod
        ((measurePreserving_insertCoord_sub l.castSucc).quasiMeasurePreserving.ae_eq_comp
          (chiStepTerm_congr_ae D j hae_g))] with x hx
      filter_upwards [hx] with q hq; simpa only [Function.comp_apply] using congrArg _ hq
    filter_upwards [hqmp.ae (ae_lt_top hmG hG_lt_top.ne), hae_asm, hae_fib_eq] with x hxG hasm hxeq
    refine ⟨hasm, ?_⟩
    change (∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      chiStepTerm (m' + 1) D j g (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ) < ∞
    rw [lintegral_congr_ae (hxeq.mono fun _ hq ↦ congrArg (fun c ↦ ‖c‖ₑ) hq)]
    have hsq_lt : (∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm (m' + 1) D j g0 (insertCoord l.castSucc q x.1, x.2 - q)‖ₑ) ^ 2 < ∞ :=
      (offDiag_fiber_lintegral_sq_le D hlj hl' hj' hg0_meas x).trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top) hxG)
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat] at hsq_lt
    have h1 := ENNReal.rpow_lt_top_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by positivity) hsq_lt.ne
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1

end Papers.arxiv_2311_12870
end
end
