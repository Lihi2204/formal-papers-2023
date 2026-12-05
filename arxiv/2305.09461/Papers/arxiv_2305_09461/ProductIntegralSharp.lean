module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09461.ProductIntegralOp

/-!
# Sharpness and optimal `L^p → L^p` constants for product-space integral operators

This module completes the proof of Theorem 1 (`thm:main_2`, eq. `(90)`) and Lemma 1 (`lem:main_1`,
eqs. `(65)` and `(69)`) of Xiang Li, Zunwei Fu, and Zhongci Hang (*Sharp constants for a class of
linear integral operators on higher-dimensional product spaces*, `arXiv:2305.09461`) by constructing
the radial extremizing family and proving exact sharpness of the multi-factor Stein–Weiss constant.

## Main declarations

* `radialTestFunc`: the radial extremizing family
  `f(y) = (∏ᵢ ω_{nᵢ - 1}^{-1/p} ‖y_i‖^{-n_i / p}) h(‖y_1‖, …, ‖y_m‖)` (eq. `(343)`).
* `eLpNorm_radialTestFunc` and `eLpNorm_productIntegralOp_radialTestFunc`: isometric radial
  embedding and radial intertwining identity `‖T_m f‖_{L^p} = ‖\widetilde{T}_H h‖_{L^p}`
  (eqs. `(17)` and `(main_29)`).
* `productIntegralOp_sharp_norm_of_orthogonalGroup` and
  `productIntegralOp_sharp_norm_of_specialOrthogonalGroup` (Theorem 1, `thm:main_2`, eq. `(90)`):
  equality `‖T_m‖_{L^p → L^p} = C` under `O(nᵢ)` invariance for all `nᵢ ≥ 1` and under `SO(nᵢ)`
  invariance for all `nᵢ ≥ 2`.
* `steinWeiss_sharp_norm_of_orthogonalGroup` and `steinWeiss_sharp_norm_of_specialOrthogonalGroup`
  (Lemma 1, `lem:main_1`, eqs. `(65)` and `(69)`): the one-factor (`m = 1`) Stein–Weiss/Beckner
  sharp constant theorem with the corrected radial weight `|y|^{-n/p}`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2305_09461

section SharpnessAndMainTheorem

/-- Radial test function `f(y) = (∏ᵢ ω_{nᵢ - 1}^{-1/p} ‖y_i‖^{-n_i / p}) h(‖y_1‖, …, ‖y_m‖)`
(eq. `(343)` of `arXiv:2305.09461`), transferring radial functions `h` on `(0, ∞)^m` isometrically
into `L^p(∏ᵢ ℝ^{nᵢ})`. -/
def radialTestFunc {m : ℕ} (n : Fin m → ℕ) (p : ℝ)
    (h : (Fin m → PosReal) → ℝ) (y : ProdSpace n) : ℝ :=
  if hy : ∀ i : Fin m, y i ≠ 0 then
    (∏ i : Fin m,
      ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
        ‖y i‖ ^ (-(n i : ℝ) / p)) *
      h (fun i => ⟨‖y i‖, norm_pos_iff.mpr (hy i)⟩)
  else 0

theorem radialTestFunc_radialSphereScale {m : ℕ} (n : Fin m → ℕ) (p : ℝ)
    (h : (Fin m → PosReal) → ℝ) (t : Fin m → PosReal) (u : ProdSphere n) :
    radialTestFunc n p h (radialSphereScale t u) =
      (∏ i : Fin m,
        ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
          (t i : ℝ) ^ (-(n i : ℝ) / p)) * h t := by
  have hy : ∀ i : Fin m, (radialSphereScale t u) i ≠ 0 := by
    intro i h0
    have hnorm : ‖(radialSphereScale t u) i‖ = (t i : ℝ) := by
      simp [radialSphereScale_apply, norm_smul, norm_eq_of_mem_sphere,
        Real.norm_of_nonneg (t i).2.le]
    rw [h0, norm_zero] at hnorm
    exact (t i).2.ne hnorm
  have hnorm_eq : ∀ i : Fin m, ‖(radialSphereScale t u) i‖ = (t i : ℝ) := fun i => by
    simp [radialSphereScale_apply, norm_smul, norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (t i).2.le]
  dsimp only [radialTestFunc]
  split_ifs
  simp only [hnorm_eq]

theorem radialTestFunc_nonneg {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    {h : (Fin m → PosReal) → ℝ} (hh_nonneg : ∀ t, 0 ≤ h t) (y : ProdSpace n) :
    0 ≤ radialTestFunc n p h y := by
  dsimp only [radialTestFunc]
  split_ifs with hy
  · refine mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg ?_ ?_) (hh_nonneg _)
    · exact Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _
    · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

private lemma measurable_radialTestFunc {m : ℕ} (n : Fin m → ℕ) (p : ℝ)
    {h : (Fin m → PosReal) → ℝ} (hh : Measurable h) :
    Measurable (radialTestFunc n p h) := by
  classical
  have hset : MeasurableSet {y : ProdSpace n | ∀ i : Fin m, y i ≠ 0} := by
    have heq : {y : ProdSpace n | ∀ i : Fin m, y i ≠ 0} =
        ⋂ i : Fin m, {y : ProdSpace n | y i ≠ 0} := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (isOpen_ne.preimage (continuous_apply i)).measurableSet
  have hpref : Measurable fun y : ProdSpace n =>
      ∏ i : Fin m,
        ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
          ‖y i‖ ^ (-(n i : ℝ) / p) :=
    Finset.measurable_prod _ fun i _ =>
      measurable_const.mul ((continuous_norm.measurable.comp (measurable_pi_apply i)).pow_const _)
  let radPos : ProdSpace n → Fin m → PosReal := fun y i =>
    ⟨if y i = 0 then 1 else ‖y i‖, by
      split_ifs with h0
      · exact zero_lt_one
      · exact norm_pos_iff.mpr h0⟩
  have hradPos : Measurable radPos := by
    refine measurable_pi_iff.mpr fun i => Measurable.subtype_mk ?_
    have hset_i : MeasurableSet {y : ProdSpace n | y i = 0} :=
      (isClosed_singleton.preimage (continuous_apply i)).measurableSet
    exact Measurable.ite hset_i measurable_const
      (continuous_norm.measurable.comp (measurable_pi_apply i))
  have heq_ind : radialTestFunc n p h =
      {y : ProdSpace n | ∀ i : Fin m, y i ≠ 0}.indicator
        (fun y => (∏ i : Fin m,
          ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
            ‖y i‖ ^ (-(n i : ℝ) / p)) * h (radPos y)) := by
    ext y
    dsimp only [radialTestFunc]
    by_cases hy : ∀ i : Fin m, y i ≠ 0
    · have hy_mem : y ∈ {y : ProdSpace n | ∀ i : Fin m, y i ≠ 0} := hy
      split_ifs
      rw [indicator_of_mem hy_mem]
      congr 2
      funext i
      refine Subtype.ext ?_
      dsimp only [radPos]
      split_ifs with h0
      · exact absurd h0 (hy i)
      · rfl
    · have hy_nmem : y ∉ {y : ProdSpace n | ∀ i : Fin m, y i ≠ 0} := hy
      split_ifs
      rw [indicator_of_notMem hy_nmem]
  rw [heq_ind]
  exact (hpref.mul (hh.comp hradPos)).indicator hset

private lemma prodSphereMeasure_univ_eq {m : ℕ} {n : Fin m → ℕ} :
    prodSphereMeasure n univ =
      ∏ i : Fin m, ENNReal.ofReal
        ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) := by
  rw [prodSphereMeasure_def, Measure.pi_univ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ univ)]

private lemma radial_prefactor_rpow_eq_one {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp0 : 0 < p) (t : Fin m → PosReal) :
    ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
      ENNReal.ofReal ((∏ i : Fin m,
        ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
          (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) *
      (∏ i : Fin m, ENNReal.ofReal
        ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ)) = 1 := by
  have hprod_rpow : ∀ (s : Finset (Fin m)) (g : Fin m → ℝ), (∀ i ∈ s, 0 ≤ g i) →
      (∏ i ∈ s, g i) ^ p = ∏ i ∈ s, g i ^ p := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hg a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (toSphere_univ_euclidean_pos (hn i)).le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (t i).2.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (t i).2.le _)
      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg
        (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
        (Real.rpow_nonneg (t i).2.le _)) p)),
    ENNReal.ofReal_eq_one, hprod_rpow _ _ (fun i _ => mul_nonneg
      (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
      (Real.rpow_nonneg (t i).2.le _)),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hω_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ :=
    toSphere_univ_euclidean_pos (hn i)
  have ht_pos : 0 < (t i : ℝ) := (t i).2
  rw [Real.mul_rpow (Real.rpow_nonneg hω_pos.le _) (Real.rpow_nonneg ht_pos.le _),
    ← Real.rpow_mul hω_pos.le, ← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast (t i : ℝ)]
  have hexp1 : -(1 / p) * p = -1 := by field_simp [hp0.ne']
  have hexp2 : (-(n i : ℝ) / p) * p = -(n i : ℝ) := by field_simp [hp0.ne']
  rw [hexp1, hexp2, Real.rpow_neg_one, Real.rpow_neg ht_pos.le]
  have h1 : (t i : ℝ) ^ (n i : ℝ) *
      (((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ)⁻¹ *
        ((t i : ℝ) ^ (n i : ℝ))⁻¹) *
      ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) =
      ((t i : ℝ) ^ (n i : ℝ) * ((t i : ℝ) ^ (n i : ℝ))⁻¹) *
        (((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ)⁻¹ *
          (volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) := by ring
  rw [h1, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht_pos _).ne', inv_mul_cancel₀ hω_pos.ne',
    mul_one]

/-- **Isometric radial embedding (eq. `(17)` / `(343)`)**: for `1 < p < ∞` and any nonnegative
`h ∈ L^p((0, ∞)^m, multHaarPi m)`,
`‖radialTestFunc p h‖_{L^p(∏ᵢ ℝ^{nᵢ})} = ‖h‖_{L^p((0, ∞)^m)}`. -/
theorem eLpNorm_radialTestFunc {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    {p : ℝ} (hp1 : 1 < p) {h : (Fin m → PosReal) → ℝ}
    (hh_meas : AEStronglyMeasurable h (multHaarPi m)) (hh_nn : ∀ t, 0 ≤ h t) :
    eLpNorm (radialTestFunc n p h) (ENNReal.ofReal p) (prodVolume n) =
      eLpNorm h (ENNReal.ofReal p) (multHaarPi m) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let h0 : (Fin m → PosReal) → ℝ := fun t => max 0 (hh_meas.aemeasurable.mk h t)
  have hh0_meas : Measurable h0 := measurable_const.max hh_meas.aemeasurable.measurable_mk
  have hh0_nn : ∀ t, 0 ≤ h0 t := fun t => le_max_left 0 _
  have hh0_ae : h =ᵐ[multHaarPi m] h0 := by
    filter_upwards [hh_meas.aemeasurable.ae_eq_mk] with t ht
    dsimp only [h0]
    rw [← ht, max_eq_right (hh_nn t)]
  have hf_meas : Measurable (radialTestFunc n p h0) := measurable_radialTestFunc n p hh0_meas
  have hf_ae : radialTestFunc n p h =ᵐ[prodVolume n] radialTestFunc n p h0 := by
    rw [Filter.EventuallyEq, ae_iff]
    let S : Set (ProdSpace n) := {y | radialTestFunc n p h y ≠ radialTestFunc n p h0 y}
    have hS_sub : S ⊆ {y | radialTestFunc n p (fun t => |h t - h0 t|) y ≠ 0} := by
      intro y hy
      simp only [S, mem_ofPred_eq, ne_eq] at hy ⊢
      intro h0y
      apply hy
      dsimp only [radialTestFunc] at h0y ⊢
      split_ifs at h0y ⊢ with hpos
      · rcases mul_eq_zero.mp h0y with hpref0 | hdiff0
        · rw [hpref0, zero_mul, zero_mul]
        · have heq_t : h (fun i => ⟨‖y i‖, norm_pos_iff.mpr (hpos i)⟩) =
              h0 (fun i => ⟨‖y i‖, norm_pos_iff.mpr (hpos i)⟩) :=
            sub_eq_zero.mp (abs_eq_zero.mp hdiff0)
          rw [heq_t]
      · rfl
    let E : Set (Fin m → PosReal) := toMeasurable (multHaarPi m) {t | h t ≠ h0 t}
    have hE_meas : MeasurableSet E := measurableSet_toMeasurable _ _
    have hE_null : multHaarPi m E = 0 :=
      (measure_toMeasurable _).trans (ae_iff.mp hh0_ae)
    let ind : (Fin m → PosReal) → ℝ := E.indicator fun _ => 1
    have hind_meas : Measurable ind := measurable_const.indicator hE_meas
    have h_sup_sub : S ⊆ {y | radialTestFunc n p ind y ≠ 0} := by
      intro y hy
      simp only [S, mem_ofPred_eq, ne_eq] at hy ⊢
      intro h0y
      apply hy
      dsimp only [radialTestFunc] at h0y ⊢
      split_ifs at h0y ⊢ with hpos
      · rcases mul_eq_zero.mp h0y with hpref0 | hind0
        · rw [hpref0, zero_mul, zero_mul]
        · by_cases htE : (fun i => (⟨‖y i‖, norm_pos_iff.mpr (hpos i)⟩ : PosReal)) ∈ E
          · simp [ind, indicator_of_mem htE] at hind0
          · have ht_not : (fun i => (⟨‖y i‖, norm_pos_iff.mpr (hpos i)⟩ : PosReal)) ∉
                {t | h t ≠ h0 t} :=
              fun hm => htE (subset_toMeasurable _ _ hm)
            simp only [mem_ofPred_eq, not_not] at ht_not
            rw [ht_not]
      · rfl
    have hl_zero :
        (∫⁻ y : ProdSpace n, ENNReal.ofReal (radialTestFunc n p ind y) ∂prodVolume n) = 0 := by
      rw [lintegral_prodVolume_eq_multHaarPi_prodSphere hn
        (measurable_radialTestFunc n p hind_meas).ennreal_ofReal]
      have h_inner : ∀ t : Fin m → PosReal,
          ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
              ∫⁻ u : ProdSphere n, ENNReal.ofReal (radialTestFunc n p ind (radialSphereScale t u))
                ∂prodSphereMeasure n =
            ENNReal.ofReal (ind t) *
              ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i *
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p)) *
              prodSphereMeasure n univ := by
        intro t
        simp_rw [radialTestFunc_radialSphereScale]
        rw [lintegral_const]
        have h_eq_prod :
            ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
              ENNReal.ofReal ((∏ i : Fin m,
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p)) * ind t) =
            ENNReal.ofReal (ind t) *
              ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i *
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p)) := by
          rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (t i).2.le _),
            ← ENNReal.ofReal_mul (indicator_nonneg (fun _ _ => zero_le_one) t)]
          congr 1
          calc (∏ i : Fin m, (t i : ℝ) ^ n i) *
                ((∏ i : Fin m,
                  ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                    (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p)) * ind t)
              = ind t * ((∏ i : Fin m, (t i : ℝ) ^ n i) *
                  (∏ i : Fin m,
                    ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                      (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p))) := by ring
            _ = ind t * ∏ i : Fin m, (t i : ℝ) ^ n i *
                  ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                    (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p) := by
                rw [← Finset.prod_mul_distrib]
                congr 1
                refine Finset.prod_congr rfl fun i _ => by ring
        rw [← mul_assoc, h_eq_prod]
      simp_rw [h_inner]
      have hae_zero : ∀ᵐ t : Fin m → PosReal ∂multHaarPi m,
          ENNReal.ofReal (ind t) *
              ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i *
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p)) *
              prodSphereMeasure n univ = 0 := by
        rw [ae_iff]
        have hsub0 : {t : Fin m → PosReal |
            ENNReal.ofReal (ind t) *
              ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i *
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (t i : ℝ) ^ (-(n i : ℝ) / p)) *
              prodSphereMeasure n univ ≠ 0} ⊆ E := by
          intro t ht
          by_contra htE
          simp [ind, indicator_of_notMem htE] at ht
        exact measure_mono_null hsub0 hE_null
      rw [lintegral_congr_ae hae_zero, lintegral_zero]
    have hae_rad0 :=
      (lintegral_eq_zero_iff (measurable_radialTestFunc n p hind_meas).ennreal_ofReal).mp hl_zero
    have hsub_rad0 : {y : ProdSpace n | radialTestFunc n p ind y ≠ 0} ⊆
        {y : ProdSpace n | ENNReal.ofReal (radialTestFunc n p ind y) ≠ 0} := by
      intro y hy
      simp only [mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy ⊢
      exact lt_of_le_of_ne
        (radialTestFunc_nonneg hn p (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) y)
        (Ne.symm hy)
    exact measure_mono_null (h_sup_sub.trans hsub_rad0) (ae_iff.mp hae_rad0)
  have hf_aestrongly : AEStronglyMeasurable (radialTestFunc n p h) (prodVolume n) :=
    hf_meas.aestronglyMeasurable.congr hf_ae.symm
  rw [eLpNorm_congr_ae hf_ae, eLpNorm_congr_ae hh0_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hf_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh0_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  congr 1
  rw [lintegral_prodVolume_eq_multHaarPi_prodSphere hn ((hf_meas.eNorm).pow_const p)]
  refine lintegral_congr fun t => ?_
  have h_const_u : ∀ u : ProdSphere n,
      ‖radialTestFunc n p h0 (radialSphereScale t u)‖ₑ ^ p =
        ENNReal.ofReal ((∏ i : Fin m,
          ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
            (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) * ‖h0 t‖ₑ ^ p := by
    intro u
    rw [radialTestFunc_radialSphereScale, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ => mul_nonneg
        (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
        (Real.rpow_nonneg (t i).2.le _)),
      ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg
        (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
        (Real.rpow_nonneg (t i).2.le _)) hp0.le]
  simp_rw [h_const_u]
  rw [lintegral_const, prodSphereMeasure_univ_eq]
  calc ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
        (ENNReal.ofReal ((∏ i : Fin m,
          ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
            (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) * ‖h0 t‖ₑ ^ p *
          ∏ i : Fin m, ENNReal.ofReal
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ))
      = (ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
          ENNReal.ofReal ((∏ i : Fin m,
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
              (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) *
          (∏ i : Fin m, ENNReal.ofReal
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ))) *
          ‖h0 t‖ₑ ^ p := by ring
    _ = 1 * ‖h0 t‖ₑ ^ p := by rw [radial_prefactor_rpow_eq_one hn hp0 t]
    _ = ‖h0 t‖ₑ ^ p := one_mul _

/-- **Radial operator intertwining identity (eq. `(main_29)`)**: for `1 < p < ∞` and any
nonnegative `h ∈ L^p((0, ∞)^m, multHaarPi m)`, `T_m (radialTestFunc n p h)` on spheres of
radii `t` equals the radial scaling factor times `mulConvOp m H h t` almost everywhere, and
consequently `‖T_m (radialTestFunc n p h)‖_{L^p(∏ᵢ ℝ^{nᵢ})} = ‖mulConvOp m H h‖_{L^p((0, ∞)^m)}`. -/
theorem eLpNorm_productIntegralOp_radialTestFunc {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_homog : ∀ (i : Fin m) {δ : ℝ}, 0 < δ → ∀ x y,
      K i (δ • x) (δ • y) = δ ^ (-(n i : ℝ)) * K i x y)
    (hK_symm : ∀ i, SphericalSliceSymmetric (hn i) (K i))
    (hC_int : Integrable (fun y : ProdSpace n =>
      (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
        (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n))
    {h : (Fin m → PosReal) → ℝ}
    (hh_meas : AEStronglyMeasurable h (multHaarPi m)) (hh_nn : ∀ t, 0 ≤ h t)
    (hh_top : eLpNorm h (ENNReal.ofReal p) (multHaarPi m) ≠ ∞) :
    eLpNorm (productIntegralOp K (radialTestFunc n p h)) (ENNReal.ofReal p) (prodVolume n) =
      eLpNorm (mulConvOp m (reducedRadialKernel hn p K) h) (ENNReal.ofReal p) (multHaarPi m) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_enn1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  let H := reducedRadialKernel hn p K
  have hH_meas : Measurable H := measurable_reducedRadialKernel hn p hK_meas
  have hH_nn : ∀ r, 0 ≤ H r := reducedRadialKernel_nonneg hn p hK_nonneg
  obtain ⟨hH_int, _⟩ :=
    integrable_reducedRadialKernel_and_integral_eq hn hp1 hK_nonneg hK_cont hC_int
  let h0 : (Fin m → PosReal) → ℝ := fun t => max 0 (hh_meas.aemeasurable.mk h t)
  have hh0_meas : Measurable h0 := measurable_const.max hh_meas.aemeasurable.measurable_mk
  have hh0_nn : ∀ t, 0 ≤ h0 t := fun t => le_max_left 0 _
  have hh0_ae : h =ᵐ[multHaarPi m] h0 := by
    filter_upwards [hh_meas.aemeasurable.ae_eq_mk] with t ht
    dsimp only [h0]
    rw [← ht, max_eq_right (hh_nn t)]
  have hf_meas : Measurable (radialTestFunc n p h0) := measurable_radialTestFunc n p hh0_meas
  have hf_nn : ∀ y, 0 ≤ radialTestFunc n p h0 y := radialTestFunc_nonneg hn p hh0_nn
  have hf_ae : radialTestFunc n p h =ᵐ[prodVolume n] radialTestFunc n p h0 := by
    have hdiff_meas :
        AEStronglyMeasurable (fun t : Fin m → PosReal => ‖h t - h0 t‖) (multHaarPi m) :=
      (hh_meas.sub hh0_meas.aestronglyMeasurable).norm
    have hdiff_norm : eLpNorm (radialTestFunc n p (fun t => ‖h t - h0 t‖))
        (ENNReal.ofReal p) (prodVolume n) = 0 := by
      rw [eLpNorm_radialTestFunc hn hp1 hdiff_meas (fun _ => norm_nonneg _),
        eLpNorm_congr_ae (hh0_ae.mono fun t ht => by rw [ht, sub_self, norm_zero])]
      exact eLpNorm_zero
    have hae_diff : radialTestFunc n p (fun t => ‖h t - h0 t‖) =ᵐ[prodVolume n] 0 :=
      (eLpNorm_eq_zero_iff hp_ne0).mp hdiff_norm
    filter_upwards [hae_diff] with y hy
    dsimp only [radialTestFunc] at hy ⊢
    split_ifs at hy ⊢ with hpos
    · rcases mul_eq_zero.mp hy with hpref0 | hdiff0
      · rw [hpref0, zero_mul, zero_mul]
      · have heq_t := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
        rw [heq_t]
    · rfl
  have hTf_congr : productIntegralOp K (radialTestFunc n p h) =
      productIntegralOp K (radialTestFunc n p h0) := by
    ext x
    simp only [productIntegralOp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with y hy
    rw [hy]
  have hTh_congr : mulConvOp m H h = mulConvOp m H h0 := by
    ext t
    simp only [mulConvOp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hh0_ae] with s hs
    rw [hs]
  -- Compute `productIntegralOpENNReal K (ENNReal.ofReal ∘ radialTestFunc n p h0)`
  -- at `radialSphereScale t u`.
  have h_enn_point : ∀ (t : Fin m → PosReal) (u : ProdSphere n),
      (∫⁻ y : ProdSpace n,
        ENNReal.ofReal ((∏ i : Fin m, K i ((radialSphereScale t u) i) (y i)) *
          radialTestFunc n p h0 y) ∂prodVolume n) =
      ENNReal.ofReal (∏ i : Fin m,
        ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
          (t i : ℝ) ^ (-(n i : ℝ) / p)) *
        (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (H (s * t⁻¹) * h0 s) ∂multHaarPi m) := by
    intro t u
    have hm_int : Measurable fun y : ProdSpace n =>
        (∏ i : Fin m, K i ((radialSphereScale t u) i) (y i)) * radialTestFunc n p h0 y := by
      refine (Finset.measurable_prod _ fun i _ => ?_).mul hf_meas
      exact (hK_meas i).comp (f := fun y : ProdSpace n => ((radialSphereScale t u) i, y i))
        (measurable_const.prodMk (measurable_pi_apply i))
    rw [lintegral_prodVolume_eq_multHaarPi_prodSphere hn hm_int.ennreal_ofReal]
    have h_inner_s : ∀ s : Fin m → PosReal,
        ENNReal.ofReal (∏ i : Fin m, (s i : ℝ) ^ n i) *
            ∫⁻ v : ProdSphere n,
              ENNReal.ofReal ((∏ i : Fin m, K i ((radialSphereScale t u) i)
                ((radialSphereScale s v) i)) *
                radialTestFunc n p h0 (radialSphereScale s v)) ∂prodSphereMeasure n =
          ENNReal.ofReal (∏ i : Fin m,
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
              (t i : ℝ) ^ (-(n i : ℝ) / p)) *
            ENNReal.ofReal (H (s * t⁻¹) * h0 s) := by
      intro s
      simp_rw [radialTestFunc_radialSphereScale]
      have hhom_prod : ∀ v : ProdSphere n,
          (∏ i : Fin m, K i ((radialSphereScale t u) i) ((radialSphereScale s v) i)) =
            (∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) := by
        intro v
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hsmul : (s i : ℝ) • (v i).1 = (t i : ℝ) • (((s * t⁻¹) i : ℝ) • (v i).1) := by
          rw [smul_smul]
          congr 1
          change (s i : ℝ) = (t i : ℝ) * ((s i : ℝ) * (t i : ℝ)⁻¹)
          have ht_ne : (t i : ℝ) ≠ 0 := (t i).2.ne'
          field_simp [ht_ne]
        simp only [radialSphereScale_apply]
        rw [hsmul, hK_homog i (t i).2]
      simp_rw [hhom_prod]
      have h_pull : ∀ v : ProdSphere n,
          ENNReal.ofReal ((∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) *
              ((∏ i : Fin m,
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (s i : ℝ) ^ (-(n i : ℝ) / p)) * h0 s)) =
            ENNReal.ofReal ((∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              ((∏ i : Fin m,
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (s i : ℝ) ^ (-(n i : ℝ) / p)) * h0 s)) *
              ∏ i : Fin m, ENNReal.ofReal (K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) := by
        intro v
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hK_nonneg i _ _),
          ← ENNReal.ofReal_mul (mul_nonneg
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (t i).2.le _)
            (mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg
              (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
              (Real.rpow_nonneg (s i).2.le _)) (hh0_nn s)))]
        congr 1
        ring
      simp_rw [h_pull]
      have h_pull_int :
          (∫⁻ v : ProdSphere n,
            ENNReal.ofReal ((∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              ((∏ i : Fin m,
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (s i : ℝ) ^ (-(n i : ℝ) / p)) * h0 s)) *
              ∏ i : Fin m, ENNReal.ofReal (K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1))
            ∂prodSphereMeasure n) =
          ENNReal.ofReal ((∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
            ((∏ i : Fin m,
              ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
                (s i : ℝ) ^ (-(n i : ℝ) / p)) * h0 s)) *
            ∫⁻ v : ProdSphere n,
              ∏ i : Fin m, ENNReal.ofReal (K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1))
            ∂prodSphereMeasure n := by
        convert lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
          ((hK_meas i).comp (f := fun v : ProdSphere n =>
            ((u i).1, ((s * t⁻¹) i : ℝ) • (v i).1))
            (measurable_const.prodMk ((measurable_const_smul ((s * t⁻¹) i : ℝ)).comp
              (measurable_subtype_coe.comp (measurable_pi_apply i))))).ennreal_ofReal)
        all_goals rfl
      rw [h_pull_int,
        lintegral_prodSphereMeasure_prod
          (f := fun i (v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) =>
            ENNReal.ofReal (K i (u i).1 (((s * t⁻¹) i : ℝ) • v.1)))
          (fun i => ((hK_meas i).comp (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
            ((u i).1, ((s * t⁻¹) i : ℝ) • v.1))
            (measurable_const.prodMk ((measurable_const_smul ((s * t⁻¹) i : ℝ)).comp
              measurable_subtype_coe))).ennreal_ofReal)]
      have h_symm_prod :
          (∏ i : Fin m, ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
            ENNReal.ofReal (K i (u i).1 (((s * t⁻¹) i : ℝ) • v.1)) ∂volume.toSphere) =
          ∏ i : Fin m, ENNReal.ofReal (∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
            K i (unitBasisZero (hn i)).1 (((s * t⁻¹) i : ℝ) • v.1) ∂volume.toSphere) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hslice_u : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
            K i (u i).1 (((s * t⁻¹) i : ℝ) • v.1)) volume.toSphere := by
          simpa only [one_smul] using
            integrable_sphere_slice_right (hK_cont i) (Or.inl one_ne_zero) (u i)
        have hsymm := (hK_symm i 1 (((s * t⁻¹) i : ℝ)) (u i) (u i)).1
        simp only [one_smul] at hsymm
        rw [← hsymm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => hK_nonneg i _ _)
          hslice_u.aestronglyMeasurable, ENNReal.ofReal_toReal]
        exact (lintegral_ofReal_ne_top_iff_integrable hslice_u.aestronglyMeasurable
          (ae_of_all _ fun v => hK_nonneg i _ _)).mpr hslice_u
      rw [h_symm_prod,
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun v => hK_nonneg i _ _),
        ← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (s i).2.le _),
        ← ENNReal.ofReal_mul (mul_nonneg
          (Finset.prod_nonneg fun i _ => pow_nonneg (s i).2.le _)
          (mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (t i).2.le _)
            (mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg
              (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
              (Real.rpow_nonneg (s i).2.le _)) (hh0_nn s)))),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => mul_nonneg
          (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
          (Real.rpow_nonneg (t i).2.le _))]
      congr 1
      dsimp only [H]; rw [reducedRadialKernel_apply]
      have hrad_alg :
          (∏ i : Fin m, (s i : ℝ) ^ n i) *
            ((∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              ((∏ i : Fin m,
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p)) * (s i : ℝ) ^ (-(n i : ℝ) / p)) * h0 s)) *
            (∏ i : Fin m, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
              K i (unitBasisZero (hn i)).1 (((s * t⁻¹) i : ℝ) • v.1) ∂volume.toSphere) =
          (∏ i : Fin m,
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
              (t i : ℝ) ^ (-(n i : ℝ) / p)) *
            ((∏ i : Fin m, ((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
              ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
                K i (unitBasisZero (hn i)).1 (((s * t⁻¹) i : ℝ) • v.1) ∂volume.toSphere) *
              h0 s) := by
        rw [Finset.prod_mul_distrib]
        have h_pow_id :
            (∏ i : Fin m, (s i : ℝ) ^ n i) * (∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              (∏ i : Fin m, (s i : ℝ) ^ (-(n i : ℝ) / p)) =
            (∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ) / p)) *
              (∏ i : Fin m, ((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hp_conj : p.HolderConjugate (Real.conjExponent p) :=
            Real.HolderConjugate.conjExponent hp1
          have hconj_sub : 1 - 1 / p = 1 / Real.conjExponent p := by
            have hinv := hp_conj.inv_add_inv_eq_one
            rw [one_div, one_div]
            linarith
          have hs_pos : 0 < (s i : ℝ) := (s i).2
          have ht_pos : 0 < (t i : ℝ) := (t i).2
          have hr_eq : ((s * t⁻¹ : Fin m → PosReal) i : ℝ) = (s i : ℝ) * (t i : ℝ)⁻¹ := rfl
          have h1 : (n i : ℝ) + -(n i : ℝ) / p = (n i : ℝ) / Real.conjExponent p := by
            calc (n i : ℝ) + -(n i : ℝ) / p = (n i : ℝ) * (1 - 1 / p) := by ring
              _ = (n i : ℝ) * (1 / Real.conjExponent p) := by rw [hconj_sub]
              _ = (n i : ℝ) / Real.conjExponent p := by ring
          have h2 : -(n i : ℝ) = -(n i : ℝ) / p + -((n i : ℝ) / Real.conjExponent p) := by
            calc -(n i : ℝ) = -(n i : ℝ) * (1 / p + (1 - 1 / p)) := by ring
              _ = -(n i : ℝ) / p + -((n i : ℝ) / Real.conjExponent p) := by
                rw [hconj_sub]; ring
          calc (s i : ℝ) ^ n i * (t i : ℝ) ^ (-(n i : ℝ)) * (s i : ℝ) ^ (-(n i : ℝ) / p)
              = ((s i : ℝ) ^ (n i : ℝ) * (s i : ℝ) ^ (-(n i : ℝ) / p)) *
                  (t i : ℝ) ^ (-(n i : ℝ) / p + -((n i : ℝ) / Real.conjExponent p)) := by
                rw [Real.rpow_natCast, ← h2]; ring
            _ = (s i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
                  ((t i : ℝ) ^ (-(n i : ℝ) / p) *
                    ((t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p))⁻¹) := by
                rw [← Real.rpow_add hs_pos, h1, Real.rpow_add ht_pos,
                  Real.rpow_neg ht_pos.le ((n i : ℝ) / Real.conjExponent p)]
            _ = (t i : ℝ) ^ (-(n i : ℝ) / p) *
                  ((s * t⁻¹ : Fin m → PosReal) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) := by
                rw [hr_eq, Real.mul_rpow hs_pos.le (inv_nonneg.mpr ht_pos.le),
                  Real.inv_rpow ht_pos.le]; ring
        have hring1 :
            (∏ i : Fin m, (s i : ℝ) ^ n i) *
              ((∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
                ((∏ i : Fin m,
                  ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                    (-(1 / p))) *
                  (∏ i : Fin m, (s i : ℝ) ^ (-(n i : ℝ) / p)) * h0 s)) *
              (∏ i : Fin m, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
                K i (unitBasisZero (hn i)).1 (((s * t⁻¹) i : ℝ) • v.1) ∂volume.toSphere) =
            ((∏ i : Fin m, (s i : ℝ) ^ n i) * (∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
              (∏ i : Fin m, (s i : ℝ) ^ (-(n i : ℝ) / p))) *
              ((∏ i : Fin m,
                ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^
                  (-(1 / p))) *
                (∏ i : Fin m, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
                  K i (unitBasisZero (hn i)).1 (((s * t⁻¹) i : ℝ) • v.1) ∂volume.toSphere) *
                h0 s) := by ring
        rw [hring1, h_pow_id]
        simp only [← Finset.prod_mul_distrib, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        ring
      exact hrad_alg
    simp_rw [h_inner_s]
    exact lintegral_const_mul _
      ((hH_meas.comp (measurable_mul_const t⁻¹)).mul hh0_meas).ennreal_ofReal
  obtain ⟨_, hH_eq_C⟩ :=
    integrable_reducedRadialKernel_and_integral_eq hn hp1 hK_nonneg hK_cont hC_int
  have hH_lint : (∫⁻ r : Fin m → PosReal, ENNReal.ofReal (H r) ∂multHaarPi m) =
      ENNReal.ofReal (productSteinWeissConst hn p K) := by
    rw [← hH_eq_C,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH_nn) hH_meas.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hH_meas.aestronglyMeasurable
      (ae_of_all _ hH_nn)).mpr hH_int
  let K_mul : (Fin m → PosReal) → (Fin m → PosReal) → ℝ≥0∞ := fun t s =>
    ENNReal.ofReal (H (s * t⁻¹))
  have hK_mul_meas : Measurable (Function.uncurry K_mul) :=
    (hH_meas.comp (measurable_snd.mul measurable_fst.inv)).ennreal_ofReal
  have hrow_mul : ∀ t : Fin m → PosReal,
      (∫⁻ s : Fin m → PosReal, K_mul t s ∂multHaarPi m) ≤
        ENNReal.ofReal (productSteinWeissConst hn p K) := by
    intro t
    refine le_of_eq ?_
    have hcomm : (fun s : Fin m → PosReal => ENNReal.ofReal (H (s * t⁻¹))) =
        fun s : Fin m → PosReal => ENNReal.ofReal (H (t⁻¹ * s)) := by
      ext s; rw [mul_comm]
    simp only [K_mul, hcomm]
    rw [← lintegral_map hH_meas.ennreal_ofReal (measurable_const_mul t⁻¹),
      multHaarPi_map_mul_left, hH_lint]
  have hcol_mul : ∀ s : Fin m → PosReal,
      (∫⁻ t : Fin m → PosReal, K_mul t s ∂multHaarPi m) ≤
        ENNReal.ofReal (productSteinWeissConst hn p K) := by
    intro s
    refine le_of_eq ?_
    have hinv_eq : (fun t : Fin m → PosReal => ENNReal.ofReal (H (s * t⁻¹))) =
        fun t : Fin m → PosReal => ENNReal.ofReal (H ((s⁻¹ * t)⁻¹)) := by
      ext t
      congr 2
      rw [mul_inv, inv_inv, mul_comm]
    simp only [K_mul, hinv_eq]
    rw [← lintegral_map (f := fun x : Fin m → PosReal => ENNReal.ofReal (H x⁻¹))
        (hH_meas.ennreal_ofReal.comp measurable_inv) (measurable_const_mul s⁻¹),
      multHaarPi_map_mul_left,
      ← lintegral_map (f := fun x : Fin m → PosReal => ENNReal.ofReal (H x))
        hH_meas.ennreal_ofReal measurable_inv,
      multHaarPi_map_inv m, hH_lint]
  have hschur :
      (∫⁻ t : Fin m → PosReal,
        (∫⁻ s : Fin m → PosReal, K_mul t s * ENNReal.ofReal (h0 s) ∂multHaarPi m) ^ p
          ∂multHaarPi m) ^ (1 / p) ≤
        ENNReal.ofReal (productSteinWeissConst hn p K) *
          (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (h0 s) ^ p ∂multHaarPi m) ^ (1 / p) := by
    simpa [lpNormENNReal_of_ne_top, hp_ne_top, ENNReal.toReal_ofReal hp0.le] using
      schur_test_nnreal_kernel hK_mul_meas hrow_mul hcol_mul hp_enn1 hh0_meas.ennreal_ofReal
  have hh0_enn_norm : (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (h0 s) ^ p ∂multHaarPi m) ^ (1 / p) =
      eLpNorm h (ENNReal.ofReal p) (multHaarPi m) := by
    rw [eLpNorm_congr_ae hh0_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh0_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [Real.eNorm_eq_ofReal (hh0_nn s)]
  have hconv_lt_top :
      (∫⁻ t : Fin m → PosReal,
        (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (H (s * t⁻¹) * h0 s) ∂multHaarPi m) ^ p
          ∂multHaarPi m) < ∞ := by
    have h_rewrite_prod :
        (fun t : Fin m → PosReal =>
          (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (H (s * t⁻¹) * h0 s) ∂multHaarPi m) ^ p) =
        fun t : Fin m → PosReal =>
          (∫⁻ s : Fin m → PosReal, K_mul t s * ENNReal.ofReal (h0 s) ∂multHaarPi m) ^ p := by
      ext t
      congr 1
      refine lintegral_congr fun s => ?_
      exact ENNReal.ofReal_mul (hH_nn _)
    rw [h_rewrite_prod]
    have hpow := ENNReal.rpow_le_rpow hschur hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hh0_enn_norm] at hpow
    exact lt_of_le_of_lt hpow
      (ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.coe_ne_top hh_top))
  have hae_fin : ∀ᵐ t : Fin m → PosReal ∂multHaarPi m,
      (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (H (s * t⁻¹) * h0 s) ∂multHaarPi m) ≠ ∞ := by
    have hm_conv : Measurable fun t : Fin m → PosReal =>
        (∫⁻ s : Fin m → PosReal, ENNReal.ofReal (H (s * t⁻¹) * h0 s) ∂multHaarPi m) ^ p :=
      (Measurable.lintegral_prod_right'
        (f := fun q : (Fin m → PosReal) × (Fin m → PosReal) =>
          ENNReal.ofReal (H (q.2 * q.1⁻¹) * h0 q.2))
        ((hH_meas.comp (measurable_snd.mul measurable_fst.inv)).mul
          (hh0_meas.comp measurable_snd)).ennreal_ofReal).pow_const p
    have hae_pow := ae_lt_top hm_conv hconv_lt_top.ne
    filter_upwards [hae_pow] with t ht htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at ht
    exact lt_irrefl ∞ ht
  have hTf0_meas : AEStronglyMeasurable (productIntegralOp K (radialTestFunc n p h0))
      (prodVolume n) :=
    aestronglyMeasurable_productIntegralOp hK_cont hf_meas.aestronglyMeasurable
  have hTh0_meas : AEStronglyMeasurable (mulConvOp m H h0) (multHaarPi m) :=
    (((hH_meas.comp (measurable_snd.mul measurable_fst.inv)).mul
      (hh0_meas.comp measurable_snd)).aestronglyMeasurable.integral_prod_right')
  rw [hTf_congr, hTh_congr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hTf0_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hTh0_meas,
    ENNReal.toReal_ofReal hp0.le]
  congr 1
  let T_enn : ProdSpace n → ℝ≥0∞ := fun x =>
    ∫⁻ y : ProdSpace n,
      ENNReal.ofReal ((∏ i : Fin m, K i (x i) (y i)) * radialTestFunc n p h0 y) ∂prodVolume n
  have hm_Tenn : Measurable T_enn := by
    refine Measurable.lintegral_prod_right'
      (f := fun q : ProdSpace n × ProdSpace n =>
        ENNReal.ofReal ((∏ i : Fin m, K i (q.1 i) (q.2 i)) * radialTestFunc n p h0 q.2)) ?_
    refine ((Finset.measurable_prod _ fun i _ => ?_).mul
      (hf_meas.comp measurable_snd)).ennreal_ofReal
    exact (hK_meas i).comp (f := fun q : ProdSpace n × ProdSpace n => (q.1 i, q.2 i))
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hTenn_ae_fin : ∀ᵐ x : ProdSpace n ∂prodVolume n, T_enn x ≠ ∞ := by
    rw [ae_iff]
    let ind_inf : ProdSpace n → ℝ≥0∞ := {x : ProdSpace n | T_enn x = ∞}.indicator fun _ => 1
    have hind_meas : Measurable ind_inf :=
      measurable_const.indicator (measurableSet_eq_fun hm_Tenn measurable_const)
    have hl0 : (∫⁻ x : ProdSpace n, ind_inf x ∂prodVolume n) = 0 := by
      rw [lintegral_prodVolume_eq_multHaarPi_prodSphere hn hind_meas]
      have hae_t : ∀ᵐ t : Fin m → PosReal ∂multHaarPi m,
          ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
            ∫⁻ u : ProdSphere n, ind_inf (radialSphereScale t u) ∂prodSphereMeasure n = 0 := by
        filter_upwards [hae_fin] with t ht
        have hzero_u : ∀ u : ProdSphere n, ind_inf (radialSphereScale t u) = 0 := by
          intro u
          have hfin_u : radialSphereScale t u ∉ {x : ProdSpace n | T_enn x = ∞} := by
            simp only [mem_ofPred_eq, T_enn]
            rw [h_enn_point t u]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht
          exact indicator_of_notMem hfin_u _
        simp [hzero_u]
      rw [lintegral_congr_ae hae_t, lintegral_zero]
    have hae0 := (lintegral_eq_zero_iff hind_meas).mp hl0
    have hsub : {x : ProdSpace n | ¬T_enn x ≠ ∞} ⊆ {x : ProdSpace n | ¬ind_inf x = 0} := by
      intro x hx
      simp only [mem_ofPred_eq, not_not] at hx
      simp [ind_inf, hx]
    exact measure_mono_null hsub (ae_iff.mp hae0)
  have hTf_eq_Tenn_ae :
      (fun x : ProdSpace n => ‖productIntegralOp K (radialTestFunc n p h0) x‖ₑ) =ᵐ[prodVolume n]
        T_enn := by
    filter_upwards [hTenn_ae_fin] with x hx
    dsimp only [T_enn] at hx ⊢
    rw [Real.eNorm_eq_ofReal (productIntegralOp_nonneg hK_nonneg hf_nn x), productIntegralOp_apply,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun y => mul_nonneg (Finset.prod_nonneg fun i _ => hK_nonneg i _ _) (hf_nn y))
        ((Finset.measurable_prod _ fun i _ =>
          (hK_meas i).comp (f := fun y : ProdSpace n => (x i, y i))
            (measurable_const.prodMk (measurable_pi_apply i))).mul hf_meas).aestronglyMeasurable,
      ENNReal.ofReal_toReal hx]
  have hTf_pow_ae :
      (fun x : ProdSpace n => ‖productIntegralOp K (radialTestFunc n p h0) x‖ₑ ^ p) =ᵐ[prodVolume n]
        fun x : ProdSpace n => T_enn x ^ p :=
    hTf_eq_Tenn_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
  rw [lintegral_congr_ae hTf_pow_ae,
    lintegral_prodVolume_eq_multHaarPi_prodSphere hn (hm_Tenn.pow_const p)]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_fin] with t ht
  have h_u_eq : ∀ u : ProdSphere n,
      T_enn (radialSphereScale t u) ^ p =
        ENNReal.ofReal ((∏ i : Fin m,
          ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
            (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) * ‖mulConvOp m H h0 t‖ₑ ^ p := by
    intro u
    dsimp only [T_enn]
    rw [h_enn_point t u, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg
        (Real.rpow_nonneg (toSphere_univ_euclidean_pos (hn i)).le _)
        (Real.rpow_nonneg (t i).2.le _)) hp0.le]
    congr 2
    rw [mulConvOp_apply,
      Real.eNorm_eq_ofReal (integral_nonneg fun s => mul_nonneg (hH_nn _) (hh0_nn s)),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => mul_nonneg (hH_nn _) (hh0_nn s))
        ((hH_meas.comp (measurable_mul_const t⁻¹)).mul hh0_meas).aestronglyMeasurable,
      ENNReal.ofReal_toReal ht]
  simp_rw [h_u_eq]
  rw [lintegral_const, prodSphereMeasure_univ_eq]
  calc ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
        (ENNReal.ofReal ((∏ i : Fin m,
          ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
            (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) * ‖mulConvOp m H h0 t‖ₑ ^ p *
          ∏ i : Fin m, ENNReal.ofReal
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ))
      = (ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
          ENNReal.ofReal ((∏ i : Fin m,
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ) ^ (-(1 / p)) *
              (t i : ℝ) ^ (-(n i : ℝ) / p)) ^ p) *
          (∏ i : Fin m, ENNReal.ofReal
            ((volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere.real univ))) *
          ‖mulConvOp m H h0 t‖ₑ ^ p := by ring
    _ = 1 * ‖mulConvOp m H h0 t‖ₑ ^ p := by rw [radial_prefactor_rpow_eq_one hn hp0 t]
    _ = ‖mulConvOp m H h0 t‖ₑ ^ p := one_mul _

private theorem productIntegralOp_sharp_norm_of_symm {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_homog : ∀ (i : Fin m) {δ : ℝ}, 0 < δ → ∀ x y,
      K i (δ • x) (δ • y) = δ ^ (-(n i : ℝ)) * K i x y)
    (hK_symm : ∀ i, SphericalSliceSymmetric (hn i) (K i))
    (hC_int : Integrable (fun y : ProdSpace n =>
      (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
        (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n)) :
    (⨆ (f : ProdSpace n → ℝ) (_ : AEStronglyMeasurable f (prodVolume n))
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ ∞),
      eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n) /
        eLpNorm f (ENNReal.ofReal p) (prodVolume n)) =
    ENNReal.ofReal (productSteinWeissConst hn p K) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_enn1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  let H := reducedRadialKernel hn p K
  have hH_meas : Measurable H := measurable_reducedRadialKernel hn p hK_meas
  have hH_nn : ∀ r, 0 ≤ H r := reducedRadialKernel_nonneg hn p hK_nonneg
  obtain ⟨hH_int, hH_eq_C⟩ :=
    integrable_reducedRadialKernel_and_integral_eq hn hp1 hK_nonneg hK_cont hC_int
  have hH_norm : eLpNorm H 1 (multHaarPi m) = ENNReal.ofReal (productSteinWeissConst hn p K) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hH_meas.aestronglyMeasurable, ← hH_eq_C,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH_nn) hH_meas.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    · refine lintegral_congr fun r => ?_
      rw [Real.eNorm_eq_ofReal (hH_nn r)]
    · exact (lintegral_ofReal_ne_top_iff_integrable hH_meas.aestronglyMeasurable
        (ae_of_all _ hH_nn)).mpr hH_int
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    rw [ENNReal.div_le_iff hf_ne0 hf_top]
    exact eLpNorm_productIntegralOp_le hn hp1 hK_nonneg hK_cont hK_homog hK_symm hC_int hf_meas
  · rw [← hH_norm, ← mulConvOp_sharp_norm_nonneg hH_nn hH_int hp_enn1]
    refine iSup_le fun h => iSup_le fun hh_meas => iSup_le fun hh_nn =>
      iSup_le fun hh_ne0 => iSup_le fun hh_top => ?_
    let f := radialTestFunc n p h
    have hf_meas : AEStronglyMeasurable f (prodVolume n) := by
      let h0 : (Fin m → PosReal) → ℝ := fun t => max 0 (hh_meas.aemeasurable.mk h t)
      have hh0_meas : Measurable h0 := measurable_const.max hh_meas.aemeasurable.measurable_mk
      have hh0_ae : h =ᵐ[multHaarPi m] h0 := by
        filter_upwards [hh_meas.aemeasurable.ae_eq_mk] with t ht
        dsimp only [h0]; rw [← ht, max_eq_right (hh_nn t)]
      have hdiff_meas :
          AEStronglyMeasurable (fun t : Fin m → PosReal => ‖h t - h0 t‖) (multHaarPi m) :=
        (hh_meas.sub hh0_meas.aestronglyMeasurable).norm
      have hdiff_norm : eLpNorm (radialTestFunc n p (fun t => ‖h t - h0 t‖))
          (ENNReal.ofReal p) (prodVolume n) = 0 := by
        rw [eLpNorm_radialTestFunc hn hp1 hdiff_meas (fun _ => norm_nonneg _),
          eLpNorm_congr_ae (hh0_ae.mono fun t ht => by rw [ht, sub_self, norm_zero])]
        exact eLpNorm_zero
      have hae_diff : radialTestFunc n p (fun t => ‖h t - h0 t‖) =ᵐ[prodVolume n] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp hdiff_norm
      refine (measurable_radialTestFunc n p hh0_meas).aestronglyMeasurable.congr ?_
      filter_upwards [hae_diff] with y hy
      dsimp only [f, radialTestFunc] at hy ⊢
      split_ifs at hy ⊢ with hpos
      · rcases mul_eq_zero.mp hy with hpref0 | hdiff0
        · rw [hpref0, zero_mul, zero_mul]
        · have heq_t := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
          rw [heq_t]
      · rfl
    have hf_norm : eLpNorm f (ENNReal.ofReal p) (prodVolume n) =
        eLpNorm h (ENNReal.ofReal p) (multHaarPi m) :=
      eLpNorm_radialTestFunc hn hp1 hh_meas hh_nn
    have hTf_norm : eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n) =
        eLpNorm (mulConvOp m H h) (ENNReal.ofReal p) (multHaarPi m) :=
      eLpNorm_productIntegralOp_radialTestFunc hn hp1 hK_nonneg hK_cont hK_homog hK_symm
        hC_int hh_meas hh_nn hh_top
    rw [← hTf_norm, ← hf_norm]
    exact le_iSup_of_le f (le_iSup_of_le hf_meas (le_iSup_of_le (hf_norm ▸ hh_ne0)
      (le_iSup (fun _ => _) (hf_norm ▸ hh_top))))

/-- **Theorem 1 (`thm:main_2`, eq. `(90)`) under full orthogonal invariance `O(nᵢ)` for all
`nᵢ ≥ 1`**: for `1 < p < ∞` and nonnegative kernels `K_i` on `ℝ^{nᵢ} × ℝ^{nᵢ}` continuous away
from `(0, 0)`, homogeneous of degree `-n_i`, and invariant under `O(n_i)`, the `L^p → L^p`
operator norm of `T_m = productIntegralOp K` equals `productSteinWeissConst hn p K`. -/
theorem productIntegralOp_sharp_norm_of_orthogonalGroup {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_homog : ∀ (i : Fin m) {δ : ℝ}, 0 < δ → ∀ x y,
      K i (δ • x) (δ • y) = δ ^ (-(n i : ℝ)) * K i x y)
    (hK_orth : ∀ (i : Fin m) (R : Matrix.orthogonalGroup (Fin (n i)) ℝ)
      (x y : EuclideanSpace ℝ (Fin (n i))),
      K i (orthLinearIsometryEquiv R x) (orthLinearIsometryEquiv R y) = K i x y)
    (hC_int : Integrable (fun y : ProdSpace n =>
      (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
        (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n)) :
    (⨆ (f : ProdSpace n → ℝ) (_ : AEStronglyMeasurable f (prodVolume n))
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ ∞),
      eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n) /
        eLpNorm f (ENNReal.ofReal p) (prodVolume n)) =
    ENNReal.ofReal (productSteinWeissConst hn p K) :=
  productIntegralOp_sharp_norm_of_symm hn hp1 hK_nonneg hK_cont hK_homog
    (fun i => sphericalSliceSymmetric_of_orthogonalGroup (hn i) (hK_nonneg i)
      (measurable_of_continuousOn_compl_zero (hK_cont i)) (hK_orth i))
    hC_int

/-- **Theorem 1 (`thm:main_2`, eq. `(90)`) under special orthogonal invariance `SO(nᵢ)` for all
`nᵢ ≥ 2`**: for `1 < p < ∞` and nonnegative kernels `K_i` on `ℝ^{nᵢ} × ℝ^{nᵢ}` (`n_i ≥ 2`)
continuous away from `(0, 0)`, homogeneous of degree `-n_i`, and invariant under `SO(n_i)`, the
`L^p → L^p` operator norm of `T_m = productIntegralOp K` equals `productSteinWeissConst hn p K`. -/
theorem productIntegralOp_sharp_norm_of_specialOrthogonalGroup {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_homog : ∀ (i : Fin m) {δ : ℝ}, 0 < δ → ∀ x y,
      K i (δ • x) (δ • y) = δ ^ (-(n i : ℝ)) * K i x y)
    (hK_so : ∀ (i : Fin m) (R : Matrix.specialOrthogonalGroup (Fin (n i)) ℝ)
      (x y : EuclideanSpace ℝ (Fin (n i))),
      K i (specialOrthLinearIsometryEquiv R x) (specialOrthLinearIsometryEquiv R y) = K i x y)
    (hC_int : Integrable (fun y : ProdSpace n =>
      (∏ i : Fin m, K i (unitBasisZero (le_trans (by norm_num) (hn i))).1 (y i)) *
        (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n)) :
    (⨆ (f : ProdSpace n → ℝ) (_ : AEStronglyMeasurable f (prodVolume n))
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ ∞),
      eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n) /
        eLpNorm f (ENNReal.ofReal p) (prodVolume n)) =
    ENNReal.ofReal (productSteinWeissConst (fun i => le_trans (by norm_num) (hn i)) p K) :=
  productIntegralOp_sharp_norm_of_symm (fun i => le_trans (by norm_num) (hn i))
    hp1 hK_nonneg hK_cont hK_homog
    (fun i => sphericalSliceSymmetric_of_specialOrthogonalGroup (hn i) (hK_nonneg i)
      (measurable_of_continuousOn_compl_zero (hK_cont i)) (hK_so i))
    hC_int

/-- **Lemma 1 (`lem:main_1`, Stein–Weiss / Beckner sharp constant) under `O(d)` for `d ≥ 1`**:
one-factor specialization (`m = 1`) of `productIntegralOp_sharp_norm_of_orthogonalGroup` with the
corrected radial weight `‖y‖^{-d / p}`. -/
theorem steinWeiss_sharp_norm_of_orthogonalGroup {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K₀ x y)
    (hK_cont : ContinuousOn (Function.uncurry K₀) {q | q ≠ 0})
    (hK_homog : ∀ {δ : ℝ}, 0 < δ → ∀ x y, K₀ (δ • x) (δ • y) = δ ^ (-(d : ℝ)) * K₀ x y)
    (hK_orth : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      K₀ (orthLinearIsometryEquiv R x) (orthLinearIsometryEquiv R y) = K₀ x y)
    (hC_int : Integrable (fun y : ProdSpace (fun _ : Fin 1 => d) =>
      K₀ (unitBasisZero hd).1 (y 0) * ‖y 0‖ ^ (-(d : ℝ) / p))
      (prodVolume (fun _ : Fin 1 => d))) :
    (⨆ (f : ProdSpace (fun _ : Fin 1 => d) → ℝ)
      (_ : AEStronglyMeasurable f (prodVolume (fun _ : Fin 1 => d)))
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume (fun _ : Fin 1 => d)) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume (fun _ : Fin 1 => d)) ≠ ∞),
      eLpNorm (productIntegralOp (fun _ : Fin 1 => K₀) f) (ENNReal.ofReal p)
        (prodVolume (fun _ : Fin 1 => d)) /
        eLpNorm f (ENNReal.ofReal p) (prodVolume (fun _ : Fin 1 => d))) =
    ENNReal.ofReal (productSteinWeissConst (fun _ : Fin 1 => hd) p (fun _ : Fin 1 => K₀)) :=
  productIntegralOp_sharp_norm_of_orthogonalGroup (fun _ : Fin 1 => hd) hp1
    (fun _ => hK_nonneg) (fun _ => hK_cont) (fun _ _ hδ => hK_homog hδ) (fun _ => hK_orth)
    (by simpa [Fin.prod_univ_one] using hC_int)

/-- **Lemma 1 (`lem:main_1`, Stein–Weiss / Beckner sharp constant) under `SO(d)` for `d ≥ 2`**:
one-factor specialization (`m = 1`) of `productIntegralOp_sharp_norm_of_specialOrthogonalGroup`
with the corrected radial weight `‖y‖^{-d / p}`. -/
theorem steinWeiss_sharp_norm_of_specialOrthogonalGroup {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K₀ x y)
    (hK_cont : ContinuousOn (Function.uncurry K₀) {q | q ≠ 0})
    (hK_homog : ∀ {δ : ℝ}, 0 < δ → ∀ x y, K₀ (δ • x) (δ • y) = δ ^ (-(d : ℝ)) * K₀ x y)
    (hK_so : ∀ (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      K₀ (specialOrthLinearIsometryEquiv R x) (specialOrthLinearIsometryEquiv R y) = K₀ x y)
    (hC_int : Integrable (fun y : ProdSpace (fun _ : Fin 1 => d) =>
      K₀ (unitBasisZero (le_trans (by norm_num) hd)).1 (y 0) * ‖y 0‖ ^ (-(d : ℝ) / p))
      (prodVolume (fun _ : Fin 1 => d))) :
    (⨆ (f : ProdSpace (fun _ : Fin 1 => d) → ℝ)
      (_ : AEStronglyMeasurable f (prodVolume (fun _ : Fin 1 => d)))
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume (fun _ : Fin 1 => d)) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume (fun _ : Fin 1 => d)) ≠ ∞),
      eLpNorm (productIntegralOp (fun _ : Fin 1 => K₀) f) (ENNReal.ofReal p)
        (prodVolume (fun _ : Fin 1 => d)) /
        eLpNorm f (ENNReal.ofReal p) (prodVolume (fun _ : Fin 1 => d))) =
    ENNReal.ofReal (productSteinWeissConst (fun _ : Fin 1 => le_trans (by norm_num) hd) p
      (fun _ : Fin 1 => K₀)) :=
  productIntegralOp_sharp_norm_of_specialOrthogonalGroup (fun _ : Fin 1 => hd) hp1
    (fun _ => hK_nonneg) (fun _ => hK_cont) (fun _ _ hδ => hK_homog hδ) (fun _ => hK_so)
    (by simpa [Fin.prod_univ_one] using hC_int)

end SharpnessAndMainTheorem

end Papers.arxiv_2305_09461
