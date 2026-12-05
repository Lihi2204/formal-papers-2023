module

public import Papers.arxiv_2303_17134.Foundations
public import Papers.arxiv_2303_17134.MinkowskiHyperplanes

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Diophantine Linear-Forms Setup, Unit-Cube Geometry, and Limsup Sets

This module formalizes the simultaneous Diophantine approximation corollaries of Minkowski's
theorem, the affine hyperplane scaling property on Euclidean spaces and on the unit-cube subtype,
and the linear-forms, simultaneous-approximation, and Khintchine–Groshev limsup sets from
Dmitry Kleinbock and Baowei Wang, *Measure theoretic laws for limsup sets defined by rectangles*
(`arXiv:2303.17134`).

## Main declarations

- Section 1 Minkowski simultaneous Diophantine approximation:
  `Papers.arxiv_2303_17134.exists_pos_int_le_distToInt_lt_rpow`,
  `Papers.arxiv_2303_17134.infinite_rat_approx_rpow`.
- Section 2.1 affine hyperplane scaling and unit-cube subtype geometry:
  `Papers.arxiv_2303_17134.hasKappaScaling_affineHyperplane_univ`,
  `Papers.arxiv_2303_17134.UnitCube`, `Papers.arxiv_2303_17134.unitCubeSubtypeMeasure`,
  `Papers.arxiv_2303_17134.isProbabilityMeasure_unitCubeSubtypeMeasure`,
  `Papers.arxiv_2303_17134.unitCubeInterior`,
  `Papers.arxiv_2303_17134.unitCubeSubtypeMeasure_compl_interior_eq_zero`,
  `Papers.arxiv_2303_17134.local_ahlfors_unitCubeSubtypeMeasure`,
  `Papers.arxiv_2303_17134.local_kappaScaling_unitCubeHyperplane`,
  `Papers.arxiv_2303_17134.local_kappaScaling_unitCubeHyperplane_of_two_mul`.
- Generalized inverse and Diophantine limsup sets:
  `Papers.arxiv_2303_17134.posIntAbs`, `Papers.arxiv_2303_17134.phiGenInv`,
  `Papers.arxiv_2303_17134.phiGenInv_le_iff`,
  `Papers.arxiv_2303_17134.linearFormsLimsupSet`,
  `Papers.arxiv_2303_17134.measurableSet_linearFormsLimsupSet`,
  `Papers.arxiv_2303_17134.linearFormsLimsupSet_eq_qLimsup`,
  `Papers.arxiv_2303_17134.simApproxLimsupSet`,
  `Papers.arxiv_2303_17134.volume_simApproxLimsupSet_eq_linearFormsLimsupSet`,
  `Papers.arxiv_2303_17134.khintchineGroshevLimsupSet`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 1, lines 208, 231–236: `khintchineGroshevLimsupSet`,
    `exists_pos_int_le_distToInt_lt_rpow`, `infinite_rat_approx_rpow`.
  - Section 2.1, Example 2, line 347: `hasKappaScaling_affineHyperplane_univ`,
    `local_ahlfors_unitCubeSubtypeMeasure`, `local_kappaScaling_unitCubeHyperplane`.
  - Section 2.2, lines 441–470 & Section 6, lines 1023–1026:
    `posIntAbs`, `phiGenInv`, `linearFormsLimsupSet`, `linearFormsLimsupSet_eq_qLimsup`,
    `simApproxLimsupSet`, `volume_simApproxLimsupSet_eq_linearFormsLimsupSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 1: Minkowski Simultaneous Diophantine Approximation -/

section MinkowskiSimultaneous

/-- Minkowski simultaneous Diophantine approximation bound: for `1 ≤ d`, `x : Fin d → ℝ`,
nonnegative exponents `a_hat : Fin d → ℝ` summing to `1`, and `1 ≤ Q`, there exists an integer `q`
with `1 ≤ q ≤ Q` and `distToInt (q * x i) < Q ^ (-a_hat i)` for all `i`. -/
theorem exists_pos_int_le_distToInt_lt_rpow {d : ℕ} (hd : 1 ≤ d) (x a_hat : Fin d → ℝ)
    (ha_nn : ∀ i, 0 ≤ a_hat i) (ha_sum : ∑ i, a_hat i = 1) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∀ i, distToInt ((q : ℝ) * x i) < (Q : ℝ) ^ (-a_hat i) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hprod : 1 ≤ (∏ i : Fin d, (Q : ℝ) ^ (-a_hat i)) * ∏ _k : Fin 1, (Q : ℝ) := by
    rw [← Real.rpow_sum_of_pos hQ_pos, Finset.sum_neg_distrib, ha_sum, Fin.prod_univ_one,
      ← Real.rpow_add_one hQ_pos.ne', neg_add_cancel, Real.rpow_zero]
  obtain ⟨q_vec, p, hq_ne, hlin, hq_le⟩ := exists_ne_zero_int_linear_forms_lt
    (Nat.pos_of_ne_zero (by omega)) Nat.one_pos (fun i _ ↦ x i)
    (fun i ↦ (Q : ℝ) ^ (-a_hat i)) (fun _ ↦ (Q : ℝ)) (fun _ ↦ Real.rpow_pos_of_pos hQ_pos _)
    (fun i ↦ Real.rpow_le_one_of_one_le_of_nonpos hQ_ge1 (neg_nonpos.mpr (ha_nn i)))
    (fun _ ↦ hQ_pos) hprod
  let q : ℕ := (q_vec 0).natAbs
  have hq0_ne : q_vec 0 ≠ 0 := fun h0 ↦ hq_ne (funext fun k ↦ by fin_cases k; exact h0)
  have hqQ : q ≤ Q := by
    have h := hq_le 0; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  refine ⟨q, Int.natAbs_pos.mpr hq0_ne, hqQ, fun i ↦ ?_⟩
  have hi := hlin i; rw [Fin.sum_univ_one] at hi
  rcases Int.natAbs_eq (q_vec 0) with hpos | hneg
  · have hcast : (q_vec 0 : ℝ) = (q : ℝ) := by rw [hpos, Int.cast_natCast]
    rw [hcast, mul_comm] at hi; exact distToInt_lt_iff.mpr ⟨p i, hi⟩
  · have hcast : (q_vec 0 : ℝ) = -(q : ℝ) := by rw [hneg, Int.cast_neg, Int.cast_natCast]
    refine distToInt_lt_iff.mpr ⟨-p i, ?_⟩
    rw [Int.cast_neg, sub_neg_eq_add,
      show (q : ℝ) * x i + (p i : ℝ) = -(x i * -(q : ℝ) - (p i : ℝ)) by ring, abs_neg, ← hcast]
    exact hi

private lemma infinite_q_distToInt_lt_rpow_of_not_rat {d : ℕ} (hd : 1 ≤ d) (x a_hat : Fin d → ℝ)
    (ha_nn : ∀ i, 0 ≤ a_hat i) (ha_sum : ∑ i, a_hat i = 1) {i₀ : Fin d}
    (hi₀_pos : 0 < a_hat i₀) (hi₀_nrat : ∀ r : ℚ, (r : ℝ) ≠ x i₀) :
    {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < (q : ℝ) ^ (-a_hat i)}.Infinite := by
  intro hfin
  have h_dist_pos : ∀ q : ℕ, 1 ≤ q → 0 < distToInt ((q : ℝ) * x i₀) := fun q hq ↦ by
    refine lt_of_le_of_ne (distToInt_nonneg _) fun h0 ↦ ?_
    have heq : (q : ℝ) * x i₀ = (round ((q : ℝ) * x i₀) : ℝ) :=
      sub_eq_zero.mp (abs_eq_zero.mp ((distToInt_def _).symm.trans h0.symm))
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine hi₀_nrat (round ((q : ℝ) * x i₀) / (q : ℤ)) ?_
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast, div_eq_iff hq_ne,
      mul_comm (x i₀)]
    exact heq.symm
  obtain ⟨M, hM⟩ := hfin.bddAbove
  let T : Finset ℕ := Finset.Icc 1 (max 1 M)
  have hT_ne : T.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 M⟩⟩
  let ε : ℝ := T.inf' hT_ne fun q ↦ distToInt ((q : ℝ) * x i₀)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hT_ne).mpr fun q hq ↦
    h_dist_pos q (Finset.mem_Icc.mp hq).1
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_neg_atTop hi₀_pos).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hε_pos))
  let Q : ℕ := max 1 Q₀
  obtain ⟨q, hq1, hqQ, hq_lt⟩ :=
    exists_pos_int_le_distToInt_lt_rpow hd x a_hat ha_nn ha_sum (le_max_left 1 Q₀)
  have hq_S : q ∈ {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < (q : ℝ) ^ (-a_hat i)} := by
    refine ⟨hq1, fun i ↦ (hq_lt i).trans_le ?_⟩
    rw [Real.rpow_neg (Nat.cast_nonneg Q), Real.rpow_neg (Nat.cast_nonneg q)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hq1) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg q) (by exact_mod_cast hqQ) (ha_nn i))
  have hq_T : q ∈ T := Finset.mem_Icc.mpr ⟨hq1, (hM hq_S).trans (le_max_right 1 M)⟩
  have hε_le : ε ≤ distToInt ((q : ℝ) * x i₀) :=
    Finset.inf'_le (f := fun q : ℕ ↦ distToInt ((q : ℝ) * x i₀)) hq_T
  exact not_lt.mpr hε_le ((hq_lt i₀).trans (hQ₀ Q (le_max_right 1 Q₀)))

/-- Infinitely many simultaneous rational approximations from Minkowski's theorem: for `1 ≤ d`,
`x : Fin d → ℝ`, and nonnegative `a_hat : Fin d → ℝ` with `∑ i, a_hat i = 1`, setting
`a i = 1 + a_hat i`, infinitely many `(q, p) : ℕ × (Fin d → ℤ)` satisfy `1 ≤ q` and
`|x i - p i / q| < q ^ (-a i)` for all `i`. -/
theorem infinite_rat_approx_rpow {d : ℕ} (hd : 1 ≤ d) (x a_hat : Fin d → ℝ)
    (ha_nn : ∀ i, 0 ≤ a_hat i) (ha_sum : ∑ i, a_hat i = 1) :
    let a : Fin d → ℝ := fun i ↦ 1 + a_hat i
    {qp : ℕ × (Fin d → ℤ) |
      1 ≤ qp.1 ∧ ∀ i, |x i - (qp.2 i : ℝ) / (qp.1 : ℝ)| < (qp.1 : ℝ) ^ (-a i)}.Infinite := by
  classical
  intro a
  let S : Set (ℕ × (Fin d → ℤ)) :=
    {qp | 1 ≤ qp.1 ∧ ∀ i, |x i - (qp.2 i : ℝ) / (qp.1 : ℝ)| < (qp.1 : ℝ) ^ (-a i)}
  have hmem_of_mul : ∀ (q : ℕ) (p : Fin d → ℤ), 1 ≤ q →
      (∀ i, |(q : ℝ) * x i - (p i : ℝ)| < (q : ℝ) ^ (-a_hat i)) → (q, p) ∈ S := by
    intro q p hq hlt
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    refine ⟨hq, fun i ↦ ?_⟩
    have h1 : x i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * x i - (p i : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    have h2 : (q : ℝ) ^ (-a_hat i) / (q : ℝ) = (q : ℝ) ^ (-a i) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hq_pos]
      congr 1; dsimp only [a]; ring
    rw [h1, abs_div, abs_of_pos hq_pos, ← h2]
    exact div_lt_div_of_pos_right (hlt i) hq_pos
  by_cases hrat : ∀ i : Fin d, 0 < a_hat i → ∃ r : ℚ, (r : ℝ) = x i
  · let den_i : Fin d → ℕ := fun i ↦
      if h : 0 < a_hat i then (Classical.choose (hrat i h)).den else 1
    let q₀ : ℕ := ∏ i : Fin d, den_i i
    have hq₀_pos : 1 ≤ q₀ := Finset.one_le_prod fun i _ ↦ by
      dsimp only [den_i]; split_ifs with h
      · exact Nat.succ_le_of_lt (Classical.choose (hrat i h)).pos
      · exact le_rfl
    let f : ℕ → ℕ × (Fin d → ℤ) := fun m ↦
      ((m + 1) * q₀, fun i ↦ round ((((m + 1) * q₀ : ℕ) : ℝ) * x i))
    have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦ by
      have h2 := Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Prod.fst heq); omega
    refine (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr fun m ↦ ?_)
    let q : ℕ := (m + 1) * q₀
    have hq : 1 ≤ q := Nat.mul_pos (Nat.succ_pos m) hq₀_pos
    refine hmem_of_mul q (fun i ↦ round ((q : ℝ) * x i)) hq fun i ↦ ?_
    by_cases hi : 0 < a_hat i
    · let r : ℚ := Classical.choose (hrat i hi)
      have hr_eq : (r : ℝ) = x i := Classical.choose_spec (hrat i hi)
      obtain ⟨k, hk⟩ : r.den ∣ q := dvd_mul_of_dvd_right
        (by simpa [den_i, hi, r] using Finset.dvd_prod_of_mem den_i (Finset.mem_univ i)) (m + 1)
      have hint : (q : ℝ) * x i = (((k : ℤ) * r.num : ℤ) : ℝ) := by
        have hr_den_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
        rw [← hr_eq, Rat.cast_def, hk]; push_cast; field_simp [hr_den_ne]
      rw [hint, round_intCast, sub_self, abs_zero]
      exact Real.rpow_pos_of_pos (by exact_mod_cast hq) _
    · rw [le_antisymm (not_lt.mp hi) (ha_nn i), neg_zero, Real.rpow_zero]
      exact (abs_sub_round _).trans_lt (by norm_num)
  · push Not at hrat
    obtain ⟨i₀, hi₀_pos, hi₀_nrat⟩ := hrat
    have hinf_q := infinite_q_distToInt_lt_rpow_of_not_rat hd x a_hat ha_nn ha_sum hi₀_pos hi₀_nrat
    let g : ℕ → ℕ × (Fin d → ℤ) := fun q ↦ (q, fun i ↦ round ((q : ℝ) * x i))
    have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
    exact (hinf_q.image hg_inj.injOn).mono <| by
      rintro _ ⟨q, ⟨hq1, hq_lt⟩, rfl⟩
      exact hmem_of_mul q _ hq1 fun i ↦ by simpa [distToInt_def] using hq_lt i

end MinkowskiSimultaneous

/-! ### Section 2.1 Example 2: Affine Hyperplane Scaling and Unit-Cube Subtype Geometry -/

section HyperplaneScalingAndUnitCube

/-- Global `(h - 1) / h`-scaling property on `ℝ^h` for any family of affine hyperplanes with
nonzero integer normal vectors (`1 ≤ h`). -/
theorem hasKappaScaling_affineHyperplane_univ {h : ℕ} {J : Type*} (hh : 1 ≤ h)
    (q : J → Fin h → ℤ) (hq : ∀ α, q α ≠ 0) (p : J → ℤ) :
    HasKappaScaling (volume : Measure (Fin h → ℝ)) (h : ℝ) (((h : ℝ) - 1) / (h : ℝ))
      (fun α ↦ affineHyperplane (q α) (p α)) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  let κ : ℝ := ((h : ℝ) - 1) / (h : ℝ)
  have hexp1 : (h : ℝ) * κ = ((h - 1 : ℕ) : ℝ) := by
    dsimp only [κ]; rw [mul_div_cancel₀ _ hh_pos.ne', Nat.cast_sub hh, Nat.cast_one]
  have hexp2 : (h : ℝ) * (1 - κ) = 1 := by dsimp only [κ]; field_simp [hh_pos.ne']; ring
  let c : ℝ := max ((h : ℝ) ^ (h - 1)) ((2 : ℝ) ^ (h - 1) * (2 * (h : ℝ)))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one ((one_le_pow₀ hh_ge1).trans (le_max_left _ _))
  refine hasKappaScaling_iff.mpr ⟨div_nonneg (sub_nonneg.mpr hh_ge1) hh_pos.le,
    (div_lt_one hh_pos).mpr (by linarith), c, hc_pos, 1, zero_lt_one,
    fun α x hx r ε hε hεr _ ↦ ?_⟩
  have hr : 0 < r := hε.trans hεr
  rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_one]
  refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans
      (le_volume_ball_inter_thickening_affineHyperplane hh (hq α) hx hε hεr),
    (volume_ball_inter_thickening_affineHyperplane_le hh (hq α) (p α) x hr hε).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [div_pow, div_eq_inv_mul]; gcongr; exact le_max_left _ _
  · rw [mul_pow, show (2 : ℝ) ^ (h - 1) * r ^ (h - 1) * (2 * (h : ℝ) * ε) =
      ((2 : ℝ) ^ (h - 1) * (2 * (h : ℝ))) * r ^ (h - 1) * ε by ring]
    gcongr; exact le_max_right _ _

/-- The `h`-dimensional unit-cube subtype `[0, 1]^h` inside `Fin h → ℝ`. -/
abbrev UnitCube (h : ℕ) : Type := ↥(Set.Icc (0 : Fin h → ℝ) 1)

/-- Restricted Lebesgue Borel probability measure on `UnitCube h`. -/
noncomputable def unitCubeSubtypeMeasure (h : ℕ) : Measure (UnitCube h) :=
  Measure.comap Subtype.val ((volume : Measure (Fin h → ℝ)).restrict (Set.Icc 0 1))
/-- Definitional unfolding of `unitCubeSubtypeMeasure`. -/
theorem unitCubeSubtypeMeasure_def (h : ℕ) : unitCubeSubtypeMeasure h =
    Measure.comap Subtype.val ((volume : Measure (Fin h → ℝ)).restrict (Set.Icc 0 1)) := rfl

/-- Evaluation of `unitCubeSubtypeMeasure h` as ambient Lebesgue volume of `Subtype.val '' s`. -/
theorem unitCubeSubtypeMeasure_apply (h : ℕ) (s : Set (UnitCube h)) :
    unitCubeSubtypeMeasure h s = volume (Subtype.val '' s) := by
  rw [unitCubeSubtypeMeasure_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr]
  rintro _ ⟨a, -, rfl⟩; exact a.2

/-- `unitCubeSubtypeMeasure h` is a Borel probability measure on `UnitCube h`. -/
instance instIsProbabilityMeasureUnitCubeSubtypeMeasure (h : ℕ) :
    IsProbabilityMeasure (unitCubeSubtypeMeasure h) where
  measure_univ := by
    rw [unitCubeSubtypeMeasure_apply, Subtype.coe_image_univ, Real.volume_Icc_pi]; simp

/-- Explicit theorem form of `IsProbabilityMeasure (unitCubeSubtypeMeasure h)`. -/
theorem isProbabilityMeasure_unitCubeSubtypeMeasure (h : ℕ) :
    IsProbabilityMeasure (unitCubeSubtypeMeasure h) := inferInstance

/-- Pushforward of the product measure on `Fin d → UnitCube h` to `Fin d → Fin h → ℝ` recovers
ambient Lebesgue volume on measurable subsets of `[0, 1]^{d × h}`. -/
theorem measure_pi_unitCubeSubtypeMeasure_preimage {d h : ℕ} {S : Set (Fin d → Fin h → ℝ)}
    (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin d ↦ unitCubeSubtypeMeasure h)
      {A : Fin d → UnitCube h | (fun i ↦ (A i).1) ∈ S} =
      volume (S ∩ Set.Icc (0 : Fin d → Fin h → ℝ) 1) := by
  have hemb : MeasurableEmbedding (Subtype.val : UnitCube h → Fin h → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap_c : Measure.map Subtype.val (unitCubeSubtypeMeasure h) =
      (volume : Measure (Fin h → ℝ)).restrict (Set.Icc 0 1) := by
    rw [unitCubeSubtypeMeasure_def, hemb.map_comap, Subtype.range_coe,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  let f : (Fin d → UnitCube h) → (Fin d → Fin h → ℝ) := fun A i ↦ (A i).1
  have hf_meas : Measurable f := (by fun_prop : Continuous f).measurable
  have h1 := Measure.pi_map_pi (fun _ : Fin d ↦ hemb.measurable.aemeasurable)
    (μ := fun _ : Fin d ↦ unitCubeSubtypeMeasure h)
  rw [show (fun x (i : Fin d) ↦ (x i).1) = f from rfl] at h1
  calc Measure.pi (fun _ : Fin d ↦ unitCubeSubtypeMeasure h) (f ⁻¹' S)
      = Measure.map f (Measure.pi fun _ : Fin d ↦ unitCubeSubtypeMeasure h) S :=
        (Measure.map_apply hf_meas hS).symm
    _ = volume (S ∩ Set.Icc 0 1) := by
        rw [h1]; simp_rw [hmap_c]
        rw [(Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure (Fin h → ℝ)))
          (fun _ ↦ Set.Icc (0 : Fin h → ℝ) 1)).symm]
        have hIcc : (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : Fin h → ℝ) 1) =
            Set.Icc (0 : Fin d → Fin h → ℝ) 1 := by ext A; simp [Set.mem_Icc, Pi.le_def]
        rw [hIcc, Measure.restrict_apply hS]; rfl

/-- The open coordinatewise interior `(0, 1)^h` viewed as a subset of `UnitCube h`. -/
def unitCubeInterior (h : ℕ) : Set (UnitCube h) :=
  {a : UnitCube h | ∀ k, a.1 k ∈ Set.Ioo (0 : ℝ) 1}
/-- Definitional unfolding of `unitCubeInterior`. -/
theorem unitCubeInterior_def (h : ℕ) :
    unitCubeInterior h = {a : UnitCube h | ∀ k, a.1 k ∈ Set.Ioo (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_unitCubeInterior_iff {h : ℕ} {a : UnitCube h} :
    a ∈ unitCubeInterior h ↔ ∀ k, a.1 k ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- `unitCubeInterior h` is open in `UnitCube h`. -/
theorem isOpen_unitCubeInterior (h : ℕ) : IsOpen (unitCubeInterior h) := by
  have heq : unitCubeInterior h =
      Subtype.val ⁻¹' (Set.univ.pi fun _ : Fin h ↦ Set.Ioo (0 : ℝ) 1) := by
    ext a; simp [unitCubeInterior]
  exact heq ▸ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage continuous_subtype_val

/-- The boundary `(unitCubeInterior h)ᶜ` has measure zero under `unitCubeSubtypeMeasure h`. -/
@[simp, grind =] theorem unitCubeSubtypeMeasure_compl_interior_eq_zero (h : ℕ) :
    unitCubeSubtypeMeasure h (unitCubeInterior h)ᶜ = 0 := by
  rw [unitCubeSubtypeMeasure_apply]
  let U_open : Set (Fin h → ℝ) := Set.univ.pi fun _ : Fin h ↦ Set.Ioo (0 : ℝ) 1
  have himg : Subtype.val '' ((unitCubeInterior h)ᶜ : Set (UnitCube h)) =
      Set.Icc (0 : Fin h → ℝ) 1 \ U_open := by
    ext x; exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, fun h ↦ ha fun k ↦ h k (Set.mem_univ k)⟩,
      fun hx ↦ ⟨⟨x, hx.1⟩, fun h ↦ hx.2 fun k _ ↦ h k, rfl⟩⟩
  have hsub_u : U_open ⊆ Set.Icc (0 : Fin h → ℝ) 1 := fun x hx ↦
    ⟨fun k ↦ (hx k (Set.mem_univ k)).1.le, fun k ↦ (hx k (Set.mem_univ k)).2.le⟩
  rw [himg, measure_sdiff hsub_u (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
    (by dsimp only [U_open]; rw [Real.volume_pi_Ioo]; simp), Real.volume_Icc_pi]
  dsimp only [U_open]; rw [Real.volume_pi_Ioo]; simp

/-- Any ambient ball `Metric.ball y.1 r` lies in `(0, 1)^h` whenever the subtype ball
`Metric.ball y r` lies in `unitCubeInterior h`. -/
theorem ball_val_subset_Ioo_of_subset_unitCubeInterior {h : ℕ} {y : UnitCube h} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball y r ⊆ unitCubeInterior h) :
    Metric.ball y.1 r ⊆ Set.univ.pi fun _ : Fin h ↦ Set.Ioo (0 : ℝ) 1 := by
  classical
  intro w hw k _
  have hy_int : y ∈ unitCubeInterior h := hsub (Metric.mem_ball_self hr)
  have hwk : |w k - y.1 k| < r := by
    simpa [Real.dist_eq] using (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hw) k
  have hupd : ∀ b ∈ Set.Icc (0 : ℝ) 1, |b - y.1 k| < r → b ∈ Set.Ioo (0 : ℝ) 1 := by
    intro b hb hby
    let z : Fin h → ℝ := Function.update y.1 k b
    have hz_mem : z ∈ Set.Icc (0 : Fin h → ℝ) 1 := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j = k
      · subst hj; simp [z, hb.1]
      · simp only [z, ne_eq, hj, not_false_eq_true, Function.update_of_ne]; exact y.2.1 j
      · subst hj; simp [z, hb.2]
      · simp only [z, ne_eq, hj, not_false_eq_true, Function.update_of_ne]; exact y.2.2 j
    have hz_ball : (⟨z, hz_mem⟩ : UnitCube h) ∈ Metric.ball y r := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hr]; intro j
      by_cases hj : j = k
      · subst hj; simpa [z, Real.dist_eq] using hby
      · simp [z, hj, hr]
    simpa [z] using hsub hz_ball k
  refine ⟨by_contra fun hle ↦ (lt_irrefl (0 : ℝ)) (hupd 0 ⟨le_rfl, zero_le_one⟩ ?_).1,
    by_contra fun hge ↦ (lt_irrefl (1 : ℝ)) (hupd 1 ⟨zero_le_one, le_rfl⟩ ?_).2⟩
  · rw [zero_sub, abs_neg, abs_of_pos (hy_int k).1]; linarith [(abs_lt.mp hwk).1, not_lt.mp hle]
  · rw [abs_of_pos (sub_pos.mpr (hy_int k).2)]; linarith [(abs_lt.mp hwk).2, not_lt.mp hge]

/-- Exact open-ball measure on `UnitCube h` for balls contained in `unitCubeInterior h`. -/
theorem unitCubeSubtypeMeasure_ball_eq {h : ℕ} {y : UnitCube h} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball y r ⊆ unitCubeInterior h) :
    unitCubeSubtypeMeasure h (Metric.ball y r) = ENNReal.ofReal ((2 * r) ^ h) := by
  have hval_sub := ball_val_subset_Ioo_of_subset_unitCubeInterior hr hsub
  rw [unitCubeSubtypeMeasure_apply]
  have himg : Subtype.val '' (Metric.ball y r : Set (UnitCube h)) = Metric.ball y.1 r := by
    ext w; simp only [Set.mem_image, Metric.mem_ball, Subtype.exists, Subtype.dist_eq]
    refine ⟨by rintro ⟨_, _, hw, rfl⟩; exact hw, fun hw ↦ ?_⟩
    have hw_ioo := hval_sub hw
    exact ⟨w, ⟨fun k ↦ (hw_ioo k (Set.mem_univ k)).1.le,
      fun k ↦ (hw_ioo k (Set.mem_univ k)).2.le⟩, hw, rfl⟩
  rw [himg, Real.volume_pi_ball y.1 hr, Fintype.card_fin]

/-- Local `h`-Ahlfors regularity of `unitCubeSubtypeMeasure h` on open balls contained in
`unitCubeInterior h`. -/
theorem local_ahlfors_unitCubeSubtypeMeasure (h : ℕ) :
    let C : ℝ := (2 : ℝ) ^ h
    1 ≤ C ∧ ∀ y ∈ unitCubeInterior h, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ unitCubeInterior h →
      ENNReal.ofReal (C⁻¹ * r ^ (h : ℝ)) ≤ unitCubeSubtypeMeasure h (Metric.ball y r) ∧
        unitCubeSubtypeMeasure h (Metric.ball y r) ≤ ENNReal.ofReal (C * r ^ (h : ℝ)) := by
  intro C
  have hC1 : 1 ≤ C := one_le_pow₀ (by norm_num)
  refine ⟨hC1, fun y _ r hr hsub ↦ ?_⟩
  rw [unitCubeSubtypeMeasure_ball_eq hr hsub, mul_pow, Real.rpow_natCast]
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((inv_le_one_of_one_le₀ hC1).trans hC1) (pow_nonneg hr.le h)),
    ENNReal.ofReal_le_ofReal le_rfl⟩

/-- Local `(h - 1) / h`-scaling of `{a : UnitCube h | a.1 ∈ affineHyperplane q p}` on any open ball
`Metric.ball y r ⊆ unitCubeInterior h` (`1 ≤ h`, `q ≠ 0`, `0 < ε < r`). -/
theorem local_kappaScaling_unitCubeHyperplane {h : ℕ} (hh : 1 ≤ h) :
    let κ : ℝ := ((h : ℝ) - 1) / (h : ℝ)
    let c : ℝ := max ((2 * (h : ℝ)) ^ (h - 1) * 2) ((2 : ℝ) ^ (h - 1) * (2 * (h : ℝ)))
    0 ≤ κ ∧ κ < 1 ∧ 0 < c ∧
      ∀ {q : Fin h → ℤ}, q ≠ 0 → ∀ (p : ℤ),
        let R_cube : Set (UnitCube h) := {a : UnitCube h | a.1 ∈ affineHyperplane q p}
        ∀ y ∈ R_cube ∩ unitCubeInterior h, ∀ r ε : ℝ,
          0 < ε → ε < r → Metric.ball y r ⊆ unitCubeInterior h →
            ENNReal.ofReal (c⁻¹ * r ^ ((h : ℝ) * κ) * ε ^ ((h : ℝ) * (1 - κ))) ≤
              unitCubeSubtypeMeasure h (Metric.ball y r ∩ Metric.thickening ε R_cube) ∧
            unitCubeSubtypeMeasure h (Metric.ball y r ∩ Metric.thickening ε R_cube) ≤
              ENNReal.ofReal (c * r ^ ((h : ℝ) * κ) * ε ^ ((h : ℝ) * (1 - κ))) := by
  intro κ c
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hexp1 : (h : ℝ) * κ = ((h - 1 : ℕ) : ℝ) := by
    dsimp only [κ]; rw [mul_div_cancel₀ _ hh_pos.ne', Nat.cast_sub hh, Nat.cast_one]
  have hexp2 : (h : ℝ) * (1 - κ) = 1 := by dsimp only [κ]; field_simp [hh_pos.ne']; ring
  refine ⟨div_nonneg (sub_nonneg.mpr hh_ge1) hh_pos.le, (div_lt_one hh_pos).mpr (by linarith),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {q} hq p y hy r ε hε hεr hsub ↦ ?_⟩
  let R_cube : Set (UnitCube h) := {a : UnitCube h | a.1 ∈ affineHyperplane q p}
  have hr : 0 < r := hε.trans hεr
  have hball_Icc : Metric.ball y.1 r ⊆ Set.Icc (0 : Fin h → ℝ) 1 := fun w hw ↦ by
    have hw_ioo := ball_val_subset_Ioo_of_subset_unitCubeInterior hr hsub hw
    exact ⟨fun k ↦ (hw_ioo k (Set.mem_univ k)).1.le, fun k ↦ (hw_ioo k (Set.mem_univ k)).2.le⟩
  rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_one, unitCubeSubtypeMeasure_apply]
  refine ⟨?_, ?_⟩
  · have hsub_low : Metric.ball y.1 (r / 2) ∩
        Metric.thickening (ε / 2) (affineHyperplane q p) ⊆
          Subtype.val '' (Metric.ball y r ∩ Metric.thickening ε R_cube) := by
      rintro a ⟨ha_ball, ha_th⟩
      obtain ⟨b, hb_hyp, hab⟩ := Metric.mem_thickening_iff.mp ha_th
      have ha_r : a ∈ Metric.ball y.1 r := Metric.ball_subset_ball (by linarith) ha_ball
      have hb_r : b ∈ Metric.ball y.1 r := by
        rw [Metric.mem_ball] at ha_ball ⊢; linarith [dist_triangle b a y.1, dist_comm b a]
      exact ⟨⟨a, hball_Icc ha_r⟩, ⟨ha_r, Metric.mem_thickening_iff.mpr
        ⟨⟨b, hball_Icc hb_r⟩, hb_hyp, by rw [Subtype.dist_eq]; linarith⟩⟩, rfl⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((le_volume_ball_inter_thickening_affineHyperplane hh hq hy.1 (half_pos hε)
        (by linarith)).trans (measure_mono hsub_low))
    have hc_le : c⁻¹ ≤ ((2 * (h : ℝ)) ^ (h - 1) * 2)⁻¹ :=
      inv_anti₀ (by positivity) (le_max_left _ _)
    calc c⁻¹ * r ^ (h - 1) * ε
        ≤ ((2 * (h : ℝ)) ^ (h - 1) * 2)⁻¹ * r ^ (h - 1) * ε := by gcongr
      _ = (r / 2 / (h : ℝ)) ^ (h - 1) * (ε / 2) := by
          rw [div_div, div_pow]; field_simp [hh_pos.ne']
  · have hsub_up : Subtype.val '' (Metric.ball y r ∩ Metric.thickening ε R_cube) ⊆
        Metric.ball y.1 r ∩ Metric.thickening ε (affineHyperplane q p) := by
      rintro _ ⟨a, ⟨ha_ball, ha_th⟩, rfl⟩
      obtain ⟨b, hb_hyp, hab⟩ := Metric.mem_thickening_iff.mp ha_th
      exact ⟨ha_ball, Metric.mem_thickening_iff.mpr ⟨b.1, hb_hyp, hab⟩⟩
    refine (measure_mono hsub_up).trans
      ((volume_ball_inter_thickening_affineHyperplane_le hh hq p y.1 hr hε).trans
        (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_pow, show (2 : ℝ) ^ (h - 1) * r ^ (h - 1) * (2 * (h : ℝ) * ε) =
      ((2 : ℝ) ^ (h - 1) * (2 * (h : ℝ))) * r ^ (h - 1) * ε by ring]
    gcongr; exact le_max_right _ _

/-- Specialization of `local_kappaScaling_unitCubeHyperplane` to balls satisfying
`Metric.ball y (2 * r) ⊆ unitCubeInterior h`. -/
theorem local_kappaScaling_unitCubeHyperplane_of_two_mul {h : ℕ} (hh : 1 ≤ h) :
    let κ : ℝ := ((h : ℝ) - 1) / (h : ℝ)
    let c : ℝ := max ((2 * (h : ℝ)) ^ (h - 1) * 2) ((2 : ℝ) ^ (h - 1) * (2 * (h : ℝ)))
    0 ≤ κ ∧ κ < 1 ∧ 0 < c ∧
      ∀ {q : Fin h → ℤ}, q ≠ 0 → ∀ (p : ℤ),
        let R_cube : Set (UnitCube h) := {a : UnitCube h | a.1 ∈ affineHyperplane q p}
        ∀ y ∈ R_cube ∩ unitCubeInterior h, ∀ r ε : ℝ,
          0 < ε → ε < r → Metric.ball y (2 * r) ⊆ unitCubeInterior h →
            ENNReal.ofReal (c⁻¹ * r ^ ((h : ℝ) * κ) * ε ^ ((h : ℝ) * (1 - κ))) ≤
              unitCubeSubtypeMeasure h (Metric.ball y r ∩ Metric.thickening ε R_cube) ∧
            unitCubeSubtypeMeasure h (Metric.ball y r ∩ Metric.thickening ε R_cube) ≤
              ENNReal.ofReal (c * r ^ ((h : ℝ) * κ) * ε ^ ((h : ℝ) * (1 - κ))) := by
  obtain ⟨hκ0, hκ1, hc, hsc⟩ := local_kappaScaling_unitCubeHyperplane hh
  exact ⟨hκ0, hκ1, hc, fun hq p y hy r ε hε hεr hsub2 ↦
    hsc hq p y hy r ε hε hεr ((Metric.ball_subset_ball (by linarith)).trans hsub2)⟩

end HyperplaneScalingAndUnitCube

/-! ### Section 2.2, 5, and 6: Generalized Inverse and Diophantine Limsup Sets -/

section LimsupSets

/-- Positive integer magnitude `|q|⁺ = max 1 |q|` of an integer `q : ℤ`. -/
def posIntAbs (q : ℤ) : ℕ := max 1 q.natAbs
/-- Definitional unfolding of `posIntAbs`. -/
theorem posIntAbs_def (q : ℤ) : posIntAbs q = max 1 q.natAbs := rfl
@[simp] theorem one_le_posIntAbs (q : ℤ) : 1 ≤ posIntAbs q := le_max_left 1 q.natAbs
@[simp] theorem posIntAbs_pos (q : ℤ) : 0 < posIntAbs q := Nat.succ_le_iff.mp (one_le_posIntAbs q)
@[simp, grind =] theorem posIntAbs_zero : posIntAbs 0 = 1 := rfl
@[simp, grind =] theorem posIntAbs_neg (q : ℤ) : posIntAbs (-q) = posIntAbs q := by
  simp [posIntAbs_def]
/-- `q.natAbs` never exceeds `posIntAbs q`. -/
theorem natAbs_le_posIntAbs (q : ℤ) : q.natAbs ≤ posIntAbs q := le_max_right 1 q.natAbs
@[simp, grind =] theorem posIntAbs_eq_natAbs {q : ℤ} (hq : q ≠ 0) : posIntAbs q = q.natAbs :=
  max_eq_right (Int.natAbs_pos.mpr hq)

/-- Generalized inverse `Φ⁻¹(m) = inf {u ≥ 1 | m ≤ Φ u}` of a growth function `Φ : ℕ → ℕ`. -/
noncomputable def phiGenInv (Φ : ℕ → ℕ) (m : ℕ) : ℕ := sInf {u : ℕ | 1 ≤ u ∧ m ≤ Φ u}
/-- Definitional unfolding of `phiGenInv`. -/
theorem phiGenInv_def (Φ : ℕ → ℕ) (m : ℕ) : phiGenInv Φ m = sInf {u : ℕ | 1 ≤ u ∧ m ≤ Φ u} := rfl

private lemma nonempty_phiGenInv_set {Φ : ℕ → ℕ} (hΦ_top : Tendsto Φ atTop atTop) (m : ℕ) :
    {u : ℕ | 1 ≤ u ∧ m ≤ Φ u}.Nonempty := by
  obtain ⟨u, hu1, hum⟩ := ((eventually_ge_atTop 1).and (hΦ_top.eventually_ge_atTop m)).exists
  exact ⟨u, hu1, hum⟩

/-- Whenever `Φ` tends to `∞`, `1 ≤ phiGenInv Φ m` for all `m`. -/
theorem one_le_phiGenInv {Φ : ℕ → ℕ} (hΦ_top : Tendsto Φ atTop atTop) (m : ℕ) :
    1 ≤ phiGenInv Φ m := (Nat.sInf_mem (nonempty_phiGenInv_set hΦ_top m)).1

/-- Whenever `Φ` tends to `∞`, `m ≤ Φ (phiGenInv Φ m)` for all `m`. -/
theorem le_apply_phiGenInv {Φ : ℕ → ℕ} (hΦ_top : Tendsto Φ atTop atTop) (m : ℕ) :
    m ≤ Φ (phiGenInv Φ m) := (Nat.sInf_mem (nonempty_phiGenInv_set hΦ_top m)).2

/-- Galois equivalence for `phiGenInv`: when `Φ` is monotone on `[1, ∞)` and tends to `∞`,
`phiGenInv Φ m ≤ u ↔ m ≤ Φ u` for every `u ≥ 1`. -/
theorem phiGenInv_le_iff {Φ : ℕ → ℕ} (hΦ_mono : MonotoneOn Φ (Set.Ici 1))
    (hΦ_top : Tendsto Φ atTop atTop) {m u : ℕ} (hu : 1 ≤ u) :
    phiGenInv Φ m ≤ u ↔ m ≤ Φ u :=
  ⟨fun hle ↦ (le_apply_phiGenInv hΦ_top m).trans (hΦ_mono (one_le_phiGenInv hΦ_top m) hu hle),
    fun hm ↦ Nat.sInf_le ⟨hu, hm⟩⟩

/-- Characterization of infinite subsets of `ℕ` via arbitrarily large elements. -/
theorem nat_set_infinite_iff {S : Set ℕ} : S.Infinite ↔ ∀ N : ℕ, ∃ u ≥ N, u ∈ S := by
  refine ⟨fun hinf N ↦ ?_, fun hall hfin ↦ ?_⟩
  · obtain ⟨u, huS, huN⟩ := (hinf.sdiff (Set.finite_lt_nat N)).nonempty
    exact ⟨u, not_lt.mp huN, huS⟩
  · obtain ⟨M, hM⟩ := hfin.bddAbove; obtain ⟨u, huM, huS⟩ := hall (M + 1)
    exact absurd (hM huS) (by omega)

/-- The weighted linear-forms limsup set `W(φ, Φ)` of matrices `A ∈ [0, 1]^{d × h}` for which
the system `distToInt (∑ k, A i k * q k) < φ i u` (`∀ i`) and `|q k| ≤ Φ k u` (`∀ k`) admits a
nonzero integer solution `q : Fin h → ℤ` for infinitely many `u ≥ 1`. -/
def linearFormsLimsupSet {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ) :
    Set (Fin d → Fin h → ℝ) :=
  {A ∈ Set.Icc 0 1 | {u : ℕ | 1 ≤ u ∧ ∃ q : Fin h → ℤ, q ≠ 0 ∧
    (∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u) ∧
    (∀ k, (q k).natAbs ≤ Φ k u)}.Infinite}
/-- Definitional unfolding of `linearFormsLimsupSet`. -/
theorem linearFormsLimsupSet_def {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ) :
    linearFormsLimsupSet φ Φ = {A ∈ Set.Icc 0 1 | {u : ℕ | 1 ≤ u ∧ ∃ q : Fin h → ℤ, q ≠ 0 ∧
      (∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u) ∧
      (∀ k, (q k).natAbs ≤ Φ k u)}.Infinite} := rfl
@[simp, grind =] theorem mem_linearFormsLimsupSet_iff {d h : ℕ} {φ : Fin d → ℕ → ℝ}
    {Φ : Fin h → ℕ → ℕ} {A : Fin d → Fin h → ℝ} :
    A ∈ linearFormsLimsupSet φ Φ ↔ A ∈ Set.Icc 0 1 ∧
      {u : ℕ | 1 ≤ u ∧ ∃ q : Fin h → ℤ, q ≠ 0 ∧
        (∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u) ∧
        (∀ k, (q k).natAbs ≤ Φ k u)}.Infinite := Iff.rfl

/-- `linearFormsLimsupSet φ Φ` is Borel measurable for all `φ` and `Φ`. -/
theorem measurableSet_linearFormsLimsupSet {d h : ℕ} (φ : Fin d → ℕ → ℝ) (Φ : Fin h → ℕ → ℕ) :
    MeasurableSet (linearFormsLimsupSet φ Φ) := by
  have heq : linearFormsLimsupSet φ Φ = Set.Icc 0 1 ∩
      ⋂ N : ℕ, ⋃ (u : ℕ) (_ : max 1 N ≤ u), ⋃ (q : Fin h → ℤ)
        (_ : q ≠ 0 ∧ ∀ k, (q k).natAbs ≤ Φ k u),
        ⋂ i : Fin d, {A : Fin d → Fin h → ℝ | distToInt (∑ k, A i k * (q k : ℝ)) < φ i u} := by
    ext A; simp only [mem_linearFormsLimsupSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, nat_set_infinite_iff]
    refine and_congr_right fun _ ↦ ⟨fun hinf N ↦ ?_, fun hall N ↦ ?_⟩
    · obtain ⟨u, huN, _, q, hq0, hdist, hbound⟩ := hinf (max 1 N)
      exact ⟨u, huN, q, ⟨hq0, hbound⟩, hdist⟩
    · obtain ⟨u, hu, q, ⟨hq0, hbound⟩, hdist⟩ := hall N
      exact ⟨u, (le_max_right 1 N).trans hu, (le_max_left 1 N).trans hu, q, hq0, hdist, hbound⟩
  rw [heq]
  refine measurableSet_Icc.inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun _ ↦ ?_)
  exact (isOpen_Iio.preimage (continuous_distToInt.comp (by fun_prop))).measurableSet

/-- Equivalence between the `u`-indexed definition of `linearFormsLimsupSet φ Φ` and the
`q`-indexed limsup characterization via `max_k Φ_k⁻¹(|q_k|⁺)`. -/
theorem linearFormsLimsupSet_eq_qLimsup {d h : ℕ} (hh : 1 ≤ h)
    {φ : Fin d → ℕ → ℝ} {Φ : Fin h → ℕ → ℕ}
    (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hΦ_pos : ∀ k, ∀ u ≥ 1, 1 ≤ Φ k u) (hΦ_mono : ∀ k, MonotoneOn (Φ k) (Set.Ici 1))
    (hΦ_top : ∀ k, Tendsto (Φ k) atTop atTop) :
    linearFormsLimsupSet φ Φ = {A ∈ Set.Icc 0 1 |
      {q : Fin h → ℤ | q ≠ 0 ∧ ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
        φ i (Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (q k)))}.Infinite} := by
  classical
  let k₀ : Fin h := ⟨0, hh⟩
  let uq : (Fin h → ℤ) → ℕ := fun q ↦ Finset.univ.sup fun k ↦ phiGenInv (Φ k) (posIntAbs (q k))
  have huq_ge1 : ∀ q, 1 ≤ uq q := fun q ↦ (one_le_phiGenInv (hΦ_top k₀) _).trans
    (Finset.le_sup (f := fun k ↦ phiGenInv (Φ k) (posIntAbs (q k))) (Finset.mem_univ k₀))
  have huq_le_iff : ∀ (q : Fin h → ℤ) {u : ℕ}, 1 ≤ u →
      (uq q ≤ u ↔ ∀ k, (q k).natAbs ≤ Φ k u) := fun q {u} hu ↦ by
    simp only [uq, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
      phiGenInv_le_iff (hΦ_mono _) (hΦ_top _) hu, posIntAbs_def, max_le_iff]
    exact forall_congr' fun k ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hΦ_pos k u hu, h⟩⟩
  have hfin_uq : ∀ U : ℕ, {q : Fin h → ℤ | uq q ≤ U}.Finite := fun U ↦ by
    let U' := max 1 U
    refine (Set.Finite.pi' fun k : Fin h ↦ Set.finite_Icc (-(Φ k U' : ℤ)) (Φ k U')).subset
      fun q hq k ↦ abs_le.mp ?_
    have hk := (huq_le_iff q (le_max_left 1 U)).mp (hq.trans (le_max_right 1 U)) k
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hk
  ext A; simp only [mem_linearFormsLimsupSet_iff, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ⟨fun hinf_u ↦ ?_, fun hinf_q hfin_u ↦ ?_⟩
  · by_cases hzero : ∃ q₀ : Fin h → ℤ, q₀ ≠ 0 ∧ ∀ i, distToInt (∑ k, A i k * (q₀ k : ℝ)) = 0
    · obtain ⟨q₀, hq₀_ne, hq₀_zero⟩ := hzero
      obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Fin h, q₀ k₁ ≠ 0 := Function.ne_iff.mp hq₀_ne
      let scale : ℕ → Fin h → ℤ := fun m k ↦ ((m + 1 : ℕ) : ℤ) * q₀ k
      have hscale_inj : Function.Injective scale := fun m₁ m₂ heq ↦ by
        have h2 := mul_right_cancel₀ hk₁ (congrFun heq k₁); omega
      refine (Set.infinite_range_of_injective hscale_inj).mono (Set.range_subset_iff.mpr fun m ↦ ?_)
      have hne : scale m ≠ 0 := fun h0 ↦ by
        rcases mul_eq_zero.mp (congrFun h0 k₁) with hm0 | hqk0 <;> [omega; exact hk₁ hqk0]
      refine ⟨hne, fun i ↦ ?_⟩
      let p₀ : ℤ := round (∑ k, A i k * (q₀ k : ℝ))
      have hp₀ : ∑ k, A i k * (q₀ k : ℝ) = (p₀ : ℝ) :=
        sub_eq_zero.mp (abs_eq_zero.mp ((distToInt_def _).symm.trans (hq₀_zero i)))
      have hsum : ∑ k, A i k * (scale m k : ℝ) = ((((m + 1 : ℕ) : ℤ) * p₀ : ℤ) : ℝ) := by
        have hmul : ∑ k, A i k * (scale m k : ℝ) =
            ((m + 1 : ℕ) : ℝ) * ∑ k, A i k * (q₀ k : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [scale, Int.cast_mul, Int.cast_natCast]; ring
        rw [hmul, hp₀]; push_cast; ring
      rw [hsum, distToInt_def, round_intCast, sub_self, abs_zero]; exact hφ_pos i _
    · push Not at hzero; intro hfin_q
      have hsub_u : {u : ℕ | 1 ≤ u ∧ ∃ q : Fin h → ℤ, q ≠ 0 ∧
          (∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u) ∧
          (∀ k, (q k).natAbs ≤ Φ k u)} ⊆
          ⋃ q ∈ hfin_q.toFinset, {u : ℕ | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u} := by
        rintro u ⟨hu1, q, hq0, hdist, hbound⟩
        exact Set.mem_biUnion (hfin_q.mem_toFinset.mpr
          ⟨hq0, fun i ↦ (hdist i).trans_le (hφ_anti i ((huq_le_iff q hu1).mpr hbound))⟩) hdist
      have hunion_fin : (⋃ q ∈ hfin_q.toFinset,
          {u : ℕ | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u}).Finite := by
        refine (Finset.finite_toSet _).biUnion fun q hq ↦ ?_
        obtain ⟨i₀, hi₀_ne⟩ := hzero q (hfin_q.mem_toFinset.mp hq).1
        obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
          ((hφ_zero i₀).eventually (gt_mem_nhds (lt_of_le_of_ne (distToInt_nonneg _) hi₀_ne.symm)))
        exact (Set.finite_lt_nat U₀).subset fun u hu ↦
          not_le.mp fun hge ↦ ((hu i₀).trans (hU₀ u hge)).false
      exact hinf_u (hunion_fin.subset hsub_u)
  · obtain ⟨U, hU⟩ := hfin_u.bddAbove
    exact hinf_q <| (hfin_uq U).subset fun q ⟨hq0, hdist⟩ ↦
      hU ⟨huq_ge1 q, q, hq0, hdist, (huq_le_iff q (huq_ge1 q)).mp le_rfl⟩

/-- The simultaneous Diophantine approximation limsup set `W(φ)` of vectors `x ∈ [0, 1]^d` such
that `distToInt (q * x i) < φ i q` for all `i` and infinitely many positive integers `q ≥ 1`. -/
def simApproxLimsupSet {d : ℕ} (φ : Fin d → ℕ → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ Set.Icc 0 1 | {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < φ i q}.Infinite}
/-- Definitional unfolding of `simApproxLimsupSet`. -/
theorem simApproxLimsupSet_def {d : ℕ} (φ : Fin d → ℕ → ℝ) : simApproxLimsupSet φ =
    {x ∈ Set.Icc 0 1 | {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < φ i q}.Infinite} := rfl
@[simp, grind =] theorem mem_simApproxLimsupSet_iff {d : ℕ} {φ : Fin d → ℕ → ℝ} {x : Fin d → ℝ} :
    x ∈ simApproxLimsupSet φ ↔ x ∈ Set.Icc 0 1 ∧
      {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < φ i q}.Infinite := Iff.rfl

private lemma volume_exists_rat_coord_eq_zero (d : ℕ) :
    volume {x : Fin d → ℝ | ∃ (i : Fin d) (r : ℚ), x i = (r : ℝ)} = 0 := by
  have heq : {x : Fin d → ℝ | ∃ (i : Fin d) (r : ℚ), x i = (r : ℝ)} =
      ⋃ (i : Fin d) (r : ℚ), {x : Fin d → ℝ | x i = (r : ℝ)} := by ext x; simp
  rw [heq]; refine measure_iUnion_null fun i ↦ measure_iUnion_null fun r ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let e' : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hpre : {x : Fin (m + 1) → ℝ | x i = (r : ℝ)} = e' ⁻¹' ({(r : ℝ)} ×ˢ Set.univ) := by
    ext x; simp [e']
  rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).measure_preimage
    ((measurableSet_singleton (r : ℝ)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- Identification of the Lebesgue volume of `simApproxLimsupSet φ` (`W(φ)`) with that of the
`h = 1` specialization `linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id)`. -/
theorem volume_simApproxLimsupSet_eq_linearFormsLimsupSet {d : ℕ} (hd : 1 ≤ d)
    (φ : Fin d → ℕ → ℝ) (hφ_pos : ∀ i u, 0 < φ i u) (hφ_anti : ∀ i, Antitone (φ i)) :
    volume (simApproxLimsupSet φ) = volume (linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id)) := by
  let e : (Fin d → Fin 1 → ℝ) ≃ᵐ (Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin d ↦ MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_pi fun _ : Fin d ↦
      measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
  have hmeas_sim : MeasurableSet (simApproxLimsupSet φ) := by
    have heq : simApproxLimsupSet φ = Set.Icc 0 1 ∩
        ⋂ N : ℕ, ⋃ (q : ℕ) (_ : max 1 N ≤ q),
          ⋂ i : Fin d, {x : Fin d → ℝ | distToInt ((q : ℝ) * x i) < φ i q} := by
      ext x; simp only [mem_simApproxLimsupSet_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, nat_set_infinite_iff]
      refine and_congr_right fun _ ↦ ⟨fun hinf N ↦ ?_, fun hall N ↦ ?_⟩
      · obtain ⟨q, hqN, -, hdist⟩ := hinf (max 1 N); exact ⟨q, hqN, hdist⟩
      · obtain ⟨q, hq, hdist⟩ := hall N
        exact ⟨q, (le_max_right 1 N).trans hq, (le_max_left 1 N).trans hq, hdist⟩
    rw [heq]; refine measurableSet_Icc.inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion
      fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_)
    exact (isOpen_Iio.preimage (continuous_distToInt.comp (by fun_prop))).measurableSet
  rw [← he.measure_preimage hmeas_sim.nullMeasurableSet]
  have hsub1 : e ⁻¹' simApproxLimsupSet φ ⊆ linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id) := by
    rintro A ⟨hA_icc, hinf⟩
    refine ⟨⟨fun i k ↦ by fin_cases k; exact hA_icc.1 i,
        fun i k ↦ by fin_cases k; exact hA_icc.2 i⟩, hinf.mono ?_⟩
    rintro u ⟨hu1, hdist⟩
    refine ⟨hu1, fun _ ↦ (u : ℤ), fun h0 ↦ by have : (u : ℤ) = 0 := congrFun h0 0; omega,
      fun i ↦ ?_, fun _ ↦ by simp⟩
    rw [Fin.sum_univ_one, Int.cast_natCast, mul_comm]; exact hdist i
  refine le_antisymm (measure_mono hsub1) ?_
  let R_rat : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∃ (i : Fin d) (r : ℚ), x i = (r : ℝ)}
  have hrat_null : volume (e ⁻¹' R_rat) = 0 := by
    have hmeas_rat : MeasurableSet R_rat := by
      have heq : R_rat = ⋃ (i : Fin d) (r : ℚ), {x : Fin d → ℝ | x i = (r : ℝ)} := by
        ext x; simp [R_rat]
      exact heq ▸ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
        (isClosed_singleton.preimage (continuous_apply i)).measurableSet
    rw [he.measure_preimage hmeas_rat.nullMeasurableSet]; exact volume_exists_rat_coord_eq_zero d
  have hdiff_sub : linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id) \ e ⁻¹' simApproxLimsupSet φ ⊆
      e ⁻¹' R_rat := by
    rintro A ⟨⟨hA_icc, hinf_u⟩, hnot_sim⟩; by_contra h_irrat
    have hx_icc : e A ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨fun i ↦ hA_icc.1 i 0, fun i ↦ hA_icc.2 i 0⟩
    have hfin_q : {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * (e A) i) < φ i q}.Finite :=
      Set.not_infinite.mp fun hinf_q ↦ hnot_sim ⟨hx_icc, hinf_q⟩
    by_cases hzero : ∃ i₀ : Fin d, Tendsto (φ i₀) atTop (𝓝 0)
    · obtain ⟨i₀, hi₀_zero⟩ := hzero
      have hsub_u : {u : ℕ | 1 ≤ u ∧ ∃ q : Fin 1 → ℤ, q ≠ 0 ∧
          (∀ i, distToInt (∑ k, A i k * (q k : ℝ)) < φ i u) ∧
          (∀ k, (q k).natAbs ≤ u)} ⊆
          ⋃ m ∈ hfin_q.toFinset, {u : ℕ | distToInt ((m : ℝ) * A i₀ 0) < φ i₀ u} := by
        rintro u ⟨-, q, hq0, hdist, hbound⟩
        let m : ℕ := (q 0).natAbs
        have hm1 : 1 ≤ m :=
          Int.natAbs_pos.mpr fun h0 ↦ hq0 (funext fun k ↦ by fin_cases k; exact h0)
        have hdist_m : ∀ i : Fin d, distToInt ((m : ℝ) * A i 0) < φ i u := fun i ↦ by
          have hi := hdist i; rw [Fin.sum_univ_one] at hi
          rcases Int.natAbs_eq (q 0) with hp | hn
          · have hc : (q 0 : ℝ) = (m : ℝ) := by rw [hp, Int.cast_natCast]
            rwa [hc, mul_comm] at hi
          · have hc : (q 0 : ℝ) = -(m : ℝ) := by rw [hn, Int.cast_neg, Int.cast_natCast]
            rw [hc, mul_neg, distToInt_neg, mul_comm] at hi; exact hi
        exact Set.mem_biUnion (hfin_q.mem_toFinset.mpr
          ⟨hm1, fun i ↦ (hdist_m i).trans_le (hφ_anti i (hbound 0))⟩) (hdist_m i₀)
      have hunion_fin : (⋃ m ∈ hfin_q.toFinset,
          {u : ℕ | distToInt ((m : ℝ) * A i₀ 0) < φ i₀ u}).Finite := by
        refine (Finset.finite_toSet _).biUnion fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (hfin_q.mem_toFinset.mp hm).1
        have hpos_m : 0 < distToInt ((m : ℝ) * A i₀ 0) := by
          refine lt_of_le_of_ne (distToInt_nonneg _) fun h0 ↦ h_irrat ⟨i₀, ?_⟩
          have heq := sub_eq_zero.mp (abs_eq_zero.mp ((distToInt_def _).symm.trans h0.symm))
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          refine ⟨round ((m : ℝ) * A i₀ 0) / (m : ℤ), ?_⟩
          change A i₀ 0 = _
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast,
            eq_div_iff hm_ne, mul_comm]; exact heq
        obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp (hi₀_zero.eventually (gt_mem_nhds hpos_m))
        exact (Set.finite_lt_nat U₀).subset fun u hu ↦
          not_le.mp fun hge ↦ (hu.trans (hU₀ u hge)).false
      exact hinf_u (hunion_fin.subset hsub_u)
    · push Not at hzero
      have h_lb : ∀ i : Fin d, ∃ ε > 0, ∀ u : ℕ, ε ≤ φ i u := fun i ↦ by
        by_contra hno; push Not at hno
        refine hzero i (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
        obtain ⟨u₀, hu₀⟩ := hno (ε / 2) (half_pos hε)
        refine ⟨u₀, fun u hu ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (hφ_pos i u)]
        exact ((hφ_anti i hu).trans_lt hu₀).trans (half_lt_self hε)
      choose ε hε_pos hε_le using h_lb
      let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
      have h_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      have hε_min_pos : 0 < Finset.univ.inf' h_ne ε :=
        (Finset.lt_inf'_iff h_ne).mpr fun i _ ↦ hε_pos i
      have hd_inv_pos : 0 < 1 / (d : ℝ) := by positivity
      have ha_sum : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        simp [hd_pos.ne']
      have hinf_rpow := infinite_q_distToInt_lt_rpow_of_not_rat hd (e A) (fun _ ↦ 1 / (d : ℝ))
        (fun _ ↦ hd_inv_pos.le) ha_sum (i₀ := i₀) hd_inv_pos (fun r hr ↦ h_irrat ⟨i₀, r, hr.symm⟩)
      obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
        (((tendsto_rpow_neg_atTop hd_inv_pos).comp tendsto_natCast_atTop_atTop).eventually
          (gt_mem_nhds hε_min_pos))
      refine hfin_q.not_infinite ((hinf_rpow.sdiff (Set.finite_lt_nat Q₀)).mono fun q hq ↦ ?_)
      exact ⟨hq.1.1, fun i ↦ (hq.1.2 i).trans_le ((hQ₀ q (not_lt.mp hq.2)).le.trans
        ((Finset.inf'_le ε (Finset.mem_univ i)).trans (hε_le i q)))⟩
  have hcov : linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id) ⊆
      e ⁻¹' simApproxLimsupSet φ ∪ e ⁻¹' R_rat := fun A hA ↦
    (em (A ∈ e ⁻¹' simApproxLimsupSet φ)).elim Or.inl fun hn ↦ Or.inr (hdiff_sub ⟨hA, hn⟩)
  calc volume (linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id))
      ≤ volume (e ⁻¹' simApproxLimsupSet φ) + volume (e ⁻¹' R_rat) :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ = volume (e ⁻¹' simApproxLimsupSet φ) := by rw [hrat_null, add_zero]

/-- The classical Khintchine–Groshev limsup set of matrices `A ∈ [0, 1]^{d × h}` satisfying
`distToInt (∑ k, A i k * q k) < ψ (max_k |q k|)` for all `i` and infinitely many `q : Fin h → ℤ`. -/
def khintchineGroshevLimsupSet (d h : ℕ) (ψ : ℕ → ℝ) : Set (Fin d → Fin h → ℝ) :=
  {A ∈ Set.Icc 0 1 | {q : Fin h → ℤ | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
    ψ (Finset.univ.sup fun k ↦ (q k).natAbs)}.Infinite}
/-- Definitional unfolding of `khintchineGroshevLimsupSet`. -/
theorem khintchineGroshevLimsupSet_def (d h : ℕ) (ψ : ℕ → ℝ) :
    khintchineGroshevLimsupSet d h ψ = {A ∈ Set.Icc 0 1 |
      {q : Fin h → ℤ | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
        ψ (Finset.univ.sup fun k ↦ (q k).natAbs)}.Infinite} := rfl
@[simp, grind =] theorem mem_khintchineGroshevLimsupSet_iff {d h : ℕ} {ψ : ℕ → ℝ}
    {A : Fin d → Fin h → ℝ} : A ∈ khintchineGroshevLimsupSet d h ψ ↔ A ∈ Set.Icc 0 1 ∧
      {q : Fin h → ℤ | ∀ i, distToInt (∑ k, A i k * (q k : ℝ)) <
        ψ (Finset.univ.sup fun k ↦ (q k).natAbs)}.Infinite := Iff.rfl

end LimsupSets

end Papers.arxiv_2303_17134
