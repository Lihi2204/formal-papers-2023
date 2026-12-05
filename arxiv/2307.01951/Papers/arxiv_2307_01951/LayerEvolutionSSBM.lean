module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, Joan Bruna,
   "A Neural Collapse Perspective on Feature Evolution in Graph Neural Networks",
   arXiv:2307.01951 (v2), https://arxiv.org/abs/2307.01951. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01951.Defs
public import Papers.arxiv_2307_01951.RareEventSSBM
public import Papers.arxiv_2307_01951.LayerEvolution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Random-SSBM Disproof and Non-Vacuity Witness for Theorem 4 (`thm:feat_transform_across_layers_F`)

Formalizes the exact conditioned-SSBM (`N = 4`, `p = 9/10`, `q = 1/100`) disproof of
`thm:feat_transform_across_layers_F` (`thm_feat_transform_random_ssbm_disproof`) using
independent Rademacher node features, together with the joint non-vacuity witness
`layer_evolution_standing_hypotheses_nonempty` for `sound_meanFieldLayer_evolution`.

All declarations live strictly inside `namespace Papers.«arxiv-2307.01951»`.
-/

public section

namespace Papers.arxiv_2307_01951

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Finset InnerProductSpace Matrix

/-! ### 1. Local Parameters, Rademacher, and Eigenvalue Helpers -/

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num⟩
private noncomputable def p9_10 : unitInterval := ⟨9 / 10, by norm_num⟩
private noncomputable def q1_100 : unitInterval := ⟨1 / 100, by norm_num⟩

private lemma exactRecovery_nineTenths_oneHundredth :
    let a : ℝ := 4 * (9 / 10 : ℝ) / Real.log 4
    let b : ℝ := 4 * (1 / 100 : ℝ) / Real.log 4
    ExactRecoveryRegime 2 a b ∧
      (p9_10 : ℝ) = a * Real.log 4 / 4 ∧ (q1_100 : ℝ) = b * Real.log 4 / 4 := by
  intro a b
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have ha_gt : (161 / 100 : ℝ) ^ 2 < a := by
    rw [show a = 9 / (5 * Real.log 2) by dsimp [a]; rw [hlog4]; ring, lt_div_iff₀ (by positivity)]
    nlinarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 694 / 1000)]
  have hb_lt : b < (17 / 100 : ℝ) ^ 2 := by
    rw [show b = 1 / (50 * Real.log 2) by dsimp [b]; rw [hlog4]; ring, div_lt_iff₀ (by positivity)]
    nlinarith [lt_trans (by norm_num : (693 / 1000 : ℝ) < 0.6931471803) Real.log_two_gt_d9]
  refine ⟨?_, by dsimp [a]; norm_num [p9_10], by dsimp [b]; norm_num [q1_100]⟩
  rw [exactRecoveryRegime_def]; refine ⟨by dsimp [a]; positivity, by dsimp [b]; positivity, ?_⟩
  have hsq2 : Real.sqrt ((2 : ℕ) : ℝ) < 144 / 100 := by
    simpa using (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact lt_of_lt_of_le (lt_trans hsq2 (by
    calc (144 / 100 : ℝ) = 161 / 100 - 17 / 100 := by norm_num
      _ < Real.sqrt a - Real.sqrt b :=
        sub_lt_sub (Real.lt_sqrt_of_sq_lt ha_gt) ((Real.sqrt_lt' (by norm_num)).mpr hb_lt)))
    (le_abs_self _)

private lemma sigmaW_trace_d1_eq (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (sigmaW H).trace =
      (8 : ℝ)⁻¹ * ((H 0 (0, 0) - H 0 (0, 1)) ^ 2 + (H 0 (1, 0) - H 0 (1, 1)) ^ 2) := by
  rw [sigmaW_def]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.add_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.sub_apply, hCol_apply,
    classMean_apply, smul_eq_mul]; norm_num; ring

private lemma sigmaB_trace_d1_eq (H : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ) :
    (sigmaB H).trace =
      (16 : ℝ)⁻¹ * ((H 0 (0, 0) + H 0 (0, 1)) - (H 0 (1, 0) + H 0 (1, 1))) ^ 2 := by
  rw [sigmaB_def]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.add_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.sub_apply, globalMean_apply,
    classMean_apply, smul_eq_mul]; norm_num; ring

private lemma fin_one_eigenvalues_eq (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin 1))) :
    hA.eigenvalues₀ i = A 0 0 ∧ hA.eigenvaluesInc i = A 0 0 := by
  have hAdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) := by
    ext r s; fin_cases r; fin_cases s; simp
  have hD := Matrix.isHermitian_diagonal (fun _ : Fin 1 ↦ A 0 0)
  have hinc j : hD.eigenvaluesInc j = A 0 0 :=
    Matrix.IsHermitian.eigenvaluesInc_diagonal (fun _ _ _ ↦ le_rfl) hD j
  have hc := Matrix.IsHermitian.eigenvaluesInc_congr hAdiag hA hD
  exact ⟨(hA.eigenvaluesInc_rev_eq_eigenvalues₀ i).symm.trans (by rw [hc, hinc]), by rw [hc, hinc]⟩

private lemma ruhe_bounds_d1 {A B : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA0 : A 0 0 ≠ 0) :
    (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvaluesInc i * hB.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvalues₀ i) = B 0 0 ∧
      (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvalues₀ i * hB.eigenvalues₀ i) /
        (∑ i : Fin (Fintype.card (Fin 1)), hA.eigenvalues₀ i) = B 0 0 := by
  let z : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  obtain ⟨hA0', hAi0'⟩ := fin_one_eigenvalues_eq A hA z
  obtain ⟨hB0', _⟩ := fin_one_eigenvalues_eq B hB z
  have hs (f : Fin (Fintype.card (Fin 1)) → ℝ) : (∑ i, f i) = f z :=
    Fintype.sum_eq_single z fun i hi ↦
      absurd (Fin.ext (by have h := i.isLt; simp [z] at h ⊢; omega)) hi
  rw [hs, hs, hs, hA0', hAi0', hB0']; exact ⟨by field_simp [hA0], by field_simp [hA0]⟩

private noncomputable def rad (s : Fin 2 × Fin 2 → Bool) (v : Fin 2 × Fin 2) : ℝ :=
  if s v then 1 else -1

private lemma integral_snd_half {Ω₁ : Type*} [MeasurableSpace Ω₁] (ν : Measure Ω₁)
    [IsProbabilityMeasure ν] (f : (Fin 2 × Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω.2 ∂(ν.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) =
      ∫ s, f s ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) := by
  rw [integral_fun_snd, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma rad_integral_eq_zero (v : Fin 2 × Fin 2) :
    ∫ s, rad s v ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) = 0 := by
  have hS : MeasurableSet {s : Fin 2 × Fin 2 → Bool | s v = true} := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [show (fun s ↦ rad s v) = fun s ↦
      2 * ({s : Fin 2 × Fin 2 → Bool | s v = true}.indicator (fun _ ↦ (1 : ℝ)) s) - 1 from
      funext fun s ↦ by cases hs : s v <;> simp [rad, hs]; norm_num,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_indicator_const (1 : ℝ) hS, integral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [bernoulliHomMeasure_def, ← measureReal_def, bernoulliProdMeasure_real_eval_true]
  norm_num [halfUnit]

private lemma rad_mul_integral_eq (u v : Fin 2 × Fin 2) :
    ∫ s, rad s u * rad s v ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) =
      if u = v then 1 else 0 := by
  let μH := bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit
  by_cases huv : u = v
  · subst huv; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show (fun s ↦ rad s u * rad s u) =
      fun _ ↦ (1 : ℝ) from funext fun s ↦ by cases hs : s u <;> simp [rad, hs],
      integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    have hm w : Measurable (fun s ↦ rad s w) := by
      rw [measurableSpace_pi_bool_eq_top]; exact measurable_from_top
    let f : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hind : IndepFun (fun s ↦ rad s u) (fun s ↦ rad s v) μH := by
      rw [show μH = bernoulliProdMeasure (fun _ ↦ halfUnit) from bernoulliHomMeasure_def _ _]
      exact ((iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ halfUnit)).indepFun huv).comp
        (measurable_of_countable f) (measurable_of_countable f)
    have hmul := hind.integral_mul_eq_mul_integral (hm u).aestronglyMeasurable
      (hm v).aestronglyMeasurable
    change ∫ s, rad s u * rad s v ∂μH = (∫ s, rad s u ∂μH) * (∫ s, rad s v ∂μH) at hmul
    rw [hmul, rad_integral_eq_zero u, zero_mul]

private lemma integral_rad_sum_zero (a : Fin 2 × Fin 2 → ℝ) :
    ∫ s, ∑ v, a v * rad s v ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) = 0 := by
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_eq_zero fun v _ ↦ by rw [integral_const_mul, rad_integral_eq_zero v, mul_zero]

private lemma integral_mul_affine_rad (c₁ c₂ : ℝ) (a₁ a₂ : Fin 2 × Fin 2 → ℝ) :
    ∫ s, (c₁ + ∑ v, a₁ v * rad s v) * (c₂ + ∑ v, a₂ v * rad s v)
        ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) =
      c₁ * c₂ + ∑ v, a₁ v * a₂ v := by
  have hexp s : (c₁ + ∑ v, a₁ v * rad s v) * (c₂ + ∑ v, a₂ v * rad s v) =
      c₁ * c₂ + c₁ * (∑ v, a₂ v * rad s v) + c₂ * (∑ v, a₁ v * rad s v) +
        ∑ u, ∑ v, (a₁ u * a₂ v) * (rad s u * rad s v) := by
    have h : (∑ x, a₁ x * rad s x) * (∑ v, a₂ v * rad s v) =
        ∑ u, ∑ v, (a₁ u * a₂ v) * (rad s u * rad s v) := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [add_mul, mul_add, mul_add, h]; ring
  simp_rw [hexp]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, integral_rad_sum_zero, integral_rad_sum_zero,
    mul_zero, mul_zero, add_zero, add_zero, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single u]
  · rw [integral_const_mul, rad_mul_integral_eq u u, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      mul_one]
  · intro v _ huv; rw [integral_const_mul, rad_mul_integral_eq u v,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv.symm, mul_zero]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma integral_affine_rad (c : ℝ) (a : Fin 2 × Fin 2 → ℝ) :
    ∫ s, (c + ∑ v, a v * rad s v) ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) = c := by
  simpa using integral_mul_affine_rad c 1 a 0

private lemma prod_snd_iIndepFun {Ω₁ : Type*} [MeasurableSpace Ω₁] (ν : Measure Ω₁)
    [IsProbabilityMeasure ν] {d : ℕ} (g : Fin 2 × Fin 2 → Bool → Fin d → ℝ) :
    iIndepFun (fun (v : Fin 2 × Fin 2) (ω : Ω₁ × (Fin 2 × Fin 2 → Bool)) ↦ g v (ω.2 v))
      (ν.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) := by
  let μH := bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit
  have hcoord : iIndepFun (fun (v : Fin 2 × Fin 2) (ω : Ω₁ × (Fin 2 × Fin 2 → Bool)) ↦ ω.2 v)
      (ν.prod μH) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [show (⋂ v ∈ S, (fun ω : Ω₁ × (Fin 2 × Fin 2 → Bool) ↦ ω.2 v) ⁻¹' sets v) =
        Set.univ ×ˢ (⋂ v ∈ S, (fun s : Fin 2 × Fin 2 → Bool ↦ s v) ⁻¹' sets v) from
          by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ, one_mul]
    simp_rw [show ∀ v, (ν.prod μH) ((fun ω : Ω₁ × (Fin 2 × Fin 2 → Bool) ↦ ω.2 v) ⁻¹' sets v) =
        μH ((fun s : Fin 2 × Fin 2 → Bool ↦ s v) ⁻¹' sets v) from fun v ↦ by
      rw [show (fun ω : Ω₁ × (Fin 2 × Fin 2 → Bool) ↦ ω.2 v) ⁻¹' sets v =
        Set.univ ×ˢ ((fun s : Fin 2 × Fin 2 → Bool ↦ s v) ⁻¹' sets v) from by ext ⟨_, _⟩; simp,
        Measure.prod_prod, measure_univ, one_mul]]
    rw [show μH = bernoulliProdMeasure (fun _ ↦ halfUnit) from bernoulliHomMeasure_def _ _]
    exact (iIndepFun_eval_bernoulliProdMeasure _).measure_inter_preimage_eq_mul S hsets
  exact hcoord.comp g fun _ ↦ measurable_of_countable _

/-! ### 2. Random SSBM Disproof (`thm:feat_transform_across_layers_F`) -/

private def edgePair : Fin 6 → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  ![((0, 0), (0, 1)), ((1, 0), (1, 1)), ((0, 0), (1, 0)),
    ((0, 0), (1, 1)), ((0, 1), (1, 0)), ((0, 1), (1, 1))]

private def fin6ToNonDiag (k : Fin 6) : {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag} :=
  ⟨s((edgePair k).1, (edgePair k).2), by fin_cases k <;> decide⟩

private def nonDiagToFin6 (e : {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag}) : Fin 6 :=
  if e = fin6ToNonDiag 0 then 0 else if e = fin6ToNonDiag 1 then 1
  else if e = fin6ToNonDiag 2 then 2 else if e = fin6ToNonDiag 3 then 3
  else if e = fin6ToNonDiag 4 then 4 else 5

private def fin6EquivNonDiag : Fin 6 ≃ {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag} where
  toFun := fin6ToNonDiag; invFun := nonDiagToFin6
  left_inv := by decide
  right_inv := by decide

private def bitOf (m : Fin 64) (k : Fin 6) : Bool := (m.1 / 2 ^ k.1) % 2 == 1

private def bitsToMask (f : Fin 6 → Bool) : Fin 64 :=
  ⟨(if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) + 4 * (if f 2 then 1 else 0) +
    8 * (if f 3 then 1 else 0) + 16 * (if f 4 then 1 else 0) + 32 * (if f 5 then 1 else 0),
    by split_ifs <;> omega⟩

private lemma bitOf_bitsToMask_aux : ∀ (a0 a1 a2 a3 a4 a5 : Bool) (k : Fin 6),
    bitOf ⟨(if a0 then 1 else 0) + 2 * (if a1 then 1 else 0) + 4 * (if a2 then 1 else 0) +
      8 * (if a3 then 1 else 0) + 16 * (if a4 then 1 else 0) + 32 * (if a5 then 1 else 0),
      by split_ifs <;> omega⟩ k =
    match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 := by decide

private def pairFin6 (u v : Fin 2 × Fin 2) : Fin 6 :=
  match u.1.1, u.2.1, v.1.1, v.2.1 with
  | 0, 0, 0, 1 | 0, 1, 0, 0 => 0 | 1, 0, 1, 1 | 1, 1, 1, 0 => 1
  | 0, 0, 1, 0 | 1, 0, 0, 0 => 2 | 0, 0, 1, 1 | 1, 1, 0, 0 => 3
  | 0, 1, 1, 0 | 1, 0, 0, 1 => 4 | 0, 1, 1, 1 | 1, 1, 0, 1 => 5 | _, _, _, _ => 0

private def bAdj (m : Fin 64) (u v : Fin 2 × Fin 2) : Bool := (u != v) && bitOf m (pairFin6 u v)

private def maskGraph (m : Fin 64) : SimpleGraph (Fin 2 × Fin 2) where
  Adj u v := bAdj m u v = true
  symm := ⟨fun {u v} h ↦
    ((by decide : ∀ m' : Fin 64, ∀ x y, bAdj m' x y = bAdj m' y x) m u v).symm.trans h⟩
  loopless := ⟨fun {u} h ↦ Bool.false_ne_true
    (((by decide : ∀ m' : Fin 64, ∀ x, bAdj m' x x = false) m u).symm.trans h)⟩

private lemma fin6_symm_eq : ∀ (u v : Fin 2 × Fin 2) (h : ¬ s(u, v).IsDiag),
    fin6EquivNonDiag.symm ⟨s(u, v), h⟩ = pairFin6 u v := by decide

private def maskOmega (m : Fin 64) : {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag} → Bool :=
  fun e ↦ bitOf m (fin6EquivNonDiag.symm e)

private lemma edgeBoolEquiv_maskOmega (m : Fin 64) :
    edgeBoolEquiv (Fin 2 × Fin 2) (maskOmega m) = maskGraph m := by
  ext u v; rw [edgeBoolEquiv_adj]; constructor
  · rintro ⟨h, hω⟩; rw [maskOmega, fin6_symm_eq] at hω; simpa [maskGraph, bAdj, h] using hω
  · intro hadj; have huv : u ≠ v := (maskGraph m).ne_of_adj hadj
    refine ⟨huv, ?_⟩; rw [maskOmega, fin6_symm_eq]; simpa [maskGraph, bAdj, huv] using hadj

private lemma maskGraph_bijective : Function.Bijective maskGraph := by
  have hinj : Function.Injective maskGraph := fun m₁ m₂ h ↦ by
    have hω : maskOmega m₁ = maskOmega m₂ :=
      (edgeBoolEquiv _).injective (by rw [edgeBoolEquiv_maskOmega, edgeBoolEquiv_maskOmega, h])
    have hbm : ∀ m : Fin 64, bitsToMask (bitOf m) = m := by decide
    rw [← hbm m₁, ← hbm m₂]; congr 1; ext k
    simpa [maskOmega] using congrFun hω (fin6EquivNonDiag k)
  refine ⟨hinj, fun G ↦ ?_⟩
  let ω := (edgeBoolEquiv (Fin 2 × Fin 2)).symm G
  let m := bitsToMask fun k ↦ ω (fin6ToNonDiag k)
  refine ⟨m, ?_⟩
  have hω : maskOmega m = ω := by
    ext e; obtain ⟨k, rfl⟩ := fin6EquivNonDiag.surjective e
    simp only [maskOmega, Equiv.symm_apply_apply]
    have hk := bitOf_bitsToMask_aux (ω (fin6ToNonDiag 0)) (ω (fin6ToNonDiag 1))
      (ω (fin6ToNonDiag 2)) (ω (fin6ToNonDiag 3)) (ω (fin6ToNonDiag 4)) (ω (fin6ToNonDiag 5)) k
    fin_cases k <;> exact hk
  rw [← edgeBoolEquiv_maskOmega, hω, Equiv.apply_symm_apply]

private def v4Sum (f : Fin 2 × Fin 2 → ℤ) : ℤ := f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)

private lemma sum_v4 (f : Fin 2 × Fin 2 → ℤ) : (∑ v : Fin 2 × Fin 2, f v) = v4Sum f := by
  simp [v4Sum, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

private def sum8 (f : Fin 8 → ℤ) : ℤ := (f 0 + f 1) + (f 2 + f 3) + ((f 4 + f 5) + (f 6 + f 7))

private def sum64 (f : Fin 64 → ℤ) : ℤ :=
  sum8 fun i : Fin 8 ↦ sum8 fun j : Fin 8 ↦ f ⟨8 * i.1 + j.1, by omega⟩

private def fin8ProdEquiv64 : Fin 8 × Fin 8 ≃ Fin 64 where
  toFun p := ⟨8 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 8, by omega⟩, ⟨m.1 % 8, by omega⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
    Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv _ := by ext; simp; omega

private lemma sum_fin64 (f : Fin 64 → ℤ) : (∑ m : Fin 64, f m) = sum64 f := by
  rw [← Fintype.sum_equiv fin8ProdEquiv64 (fun p ↦ f (fin8ProdEquiv64 p)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [fun g : Fin 8 → ℤ ↦
    show (∑ i : Fin 8, g i) = sum8 g by rw [Fin.sum_univ_eight, sum8]; ring,
    sum64, fin8ProdEquiv64]; rfl

private def bDeg (m : Fin 64) (v : Fin 2 × Fin 2) : ℤ :=
  v4Sum fun u ↦ if bAdj m u v then 1 else 0

private def bGood (m : Fin 64) : Bool :=
  decide (0 < bDeg m (0, 0)) && decide (0 < bDeg m (0, 1)) &&
    decide (0 < bDeg m (1, 0)) && decide (0 < bDeg m (1, 1))

private lemma bGood_iff (m : Fin 64) :
    bGood m = true ↔ ∀ v : Fin 2 × Fin 2, ∃ u : Fin 2 × Fin 2, bAdj m u v = true := by
  have h1 : ∀ v : Fin 2 × Fin 2, (0 < bDeg m v) ↔
      (bAdj m (0, 0) v || bAdj m (0, 1) v || bAdj m (1, 0) v || bAdj m (1, 1) v) = true := by
    intro ⟨c, i⟩; revert m; fin_cases c <;> fin_cases i <;> decide
  have h2 (v : Fin 2 × Fin 2) : (∃ u : Fin 2 × Fin 2, bAdj m u v = true) ↔
      (bAdj m (0, 0) v || bAdj m (0, 1) v || bAdj m (1, 0) v || bAdj m (1, 1) v) = true := by
    simp only [Bool.or_eq_true, Prod.exists, Fin.exists_fin_two]; tauto
  simp only [bGood, Bool.and_eq_true, decide_eq_true_eq, h1, ← h2]
  exact ⟨fun ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ ⟨c, i⟩ ↦ by fin_cases c <;> fin_cases i <;> assumption,
    fun h ↦ ⟨⟨⟨h (0, 0), h (0, 1)⟩, h (1, 0)⟩, h (1, 1)⟩⟩

private def bWeight (m : Fin 64) : ℤ :=
  (if bitOf m 0 then 9 else 1) * (if bitOf m 1 then 9 else 1) *
  (if bitOf m 2 then 1 else 99) * (if bitOf m 3 then 1 else 99) *
  (if bitOf m 4 then 1 else 99) * (if bitOf m 5 then 1 else 99)

private def zSum : ℤ := sum64 fun m : Fin 64 ↦ if bGood m then bWeight m else 0
private lemma zSum_val : zSum = 8100732817 := by decide

private def bDeg6 (m : Fin 64) (v : Fin 2 × Fin 2) : ℤ :=
  match bDeg m v with | 1 => 6 | 2 => 3 | 3 => 2 | _ => 0

private lemma bDeg_mul_bDeg6 :
    ∀ m : Fin 64, bGood m = true → ∀ v : Fin 2 × Fin 2, bDeg m v * bDeg6 m v = 6 := by decide

private def bK6 (w1 w2 : ℤ) (m : Fin 64) (v u : Fin 2 × Fin 2) : ℤ :=
  (if u = v then 6 * w1 else 0) + (if bAdj m u v then w2 * bDeg6 m v else 0)

private def bC6 (w1 w2 : ℤ) (m : Fin 64) (v : Fin 2 × Fin 2) : ℤ :=
  v4Sum fun u ↦ bK6 w1 w2 m v u * (if u.1 = 0 then 1 else -1)

private def popS (w1 w2 : ℤ) (v : Fin 2 × Fin 2) : ℤ :=
  sum64 fun m : Fin 64 ↦ if bGood m then bWeight m * bC6 w1 w2 m v else 0

private def popS2 (w1 w2 : ℤ) (v : Fin 2 × Fin 2) : ℤ :=
  sum64 fun m : Fin 64 ↦
    if bGood m then bWeight m * (bC6 w1 w2 m v ^ 2 + v4Sum fun u ↦ bK6 w1 w2 m v u ^ 2) else 0

private def popBNum (w1 w2 : ℤ) : ℤ :=
  (popS w1 w2 (0, 0) + popS w1 w2 (0, 1) - (popS w1 w2 (1, 0) + popS w1 w2 (1, 1))) ^ 2

private def popWNum (w1 w2 : ℤ) : ℤ := v4Sum fun v ↦ (zSum * popS2 w1 w2 v - popS w1 w2 v ^ 2)

private def empBNum (w1 w2 : ℤ) : ℤ :=
  sum64 fun m : Fin 64 ↦ if bGood m then bWeight m *
    ((bC6 w1 w2 m (0, 0) + bC6 w1 w2 m (0, 1) - (bC6 w1 w2 m (1, 0) + bC6 w1 w2 m (1, 1))) ^ 2 +
      v4Sum fun u ↦ (bK6 w1 w2 m (0, 0) u + bK6 w1 w2 m (0, 1) u -
        (bK6 w1 w2 m (1, 0) u + bK6 w1 w2 m (1, 1) u)) ^ 2) else 0

private def empWNum (w1 w2 : ℤ) : ℤ :=
  sum64 fun m : Fin 64 ↦ if bGood m then bWeight m *
    ((bC6 w1 w2 m (0, 0) - bC6 w1 w2 m (0, 1)) ^ 2 +
      v4Sum (fun u ↦ (bK6 w1 w2 m (0, 0) u - bK6 w1 w2 m (0, 1) u) ^ 2) +
      (bC6 w1 w2 m (1, 0) - bC6 w1 w2 m (1, 1)) ^ 2 +
      v4Sum (fun u ↦ (bK6 w1 w2 m (1, 0) u - bK6 w1 w2 m (1, 1) u) ^ 2)) else 0

private lemma ssbm_nums_01 :
    popBNum 0 1 = 36296850448438089754176 ∧ popWNum 0 1 = 9542314263906604852128 ∧
    empBNum 0 1 = 5658973720776 ∧ empWNum 0 1 = 1177636319496 :=
  ⟨by decide, by decide, by decide, by decide⟩

private lemma ssbm_nums_1neg1 :
    popBNum 1 (-1) = 15212062265098899456 ∧ popWNum 1 (-1) = 18991863856735193642544 ∧
    empWNum 1 (-1) = 4653751310136 :=
  ⟨by decide, by decide, by decide⟩

private lemma simpleGraph_measurableSet (S : Set (SimpleGraph (Fin 2 × Fin 2))) :
    MeasurableSet S := by
  rw [show MeasurableSet S = @MeasurableSet _ ⊤ S from
    congrArg (fun m ↦ @MeasurableSet _ m S) (measurableSpace_simpleGraph_eq_top _)]; trivial

private lemma ssbmSimple_singleton_mask (m : Fin 64) :
    (ssbmSimpleMeasure 2 2 p9_10 q1_100).real {maskGraph m} = (bWeight m : ℝ) / (10 : ℝ) ^ 10 := by
  rw [ssbmSimpleMeasure_real_apply]
  have hpre : edgeBoolEquiv (Fin 2 × Fin 2) ⁻¹' {maskGraph m} = {maskOmega m} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (edgeBoolEquiv _).injective (h.trans (edgeBoolEquiv_maskOmega m).symm),
      fun h ↦ h ▸ edgeBoolEquiv_maskOmega m⟩
  rw [hpre, bernoulliProdMeasure_real_singleton, ← Fintype.prod_equiv fin6EquivNonDiag
    (fun k ↦ if bitOf m k then (ssbmEdgeProb 2 2 p9_10 q1_100 (fin6ToNonDiag k) : ℝ)
      else 1 - (ssbmEdgeProb 2 2 p9_10 q1_100 (fin6ToNonDiag k) : ℝ)) _
    fun k ↦ by rw [maskOmega, Equiv.symm_apply_apply]; rfl, Fin.prod_univ_six, bWeight]
  have h01 (k : Fin 6) (hk : k = 0 ∨ k = 1) :
      (if bitOf m k then (ssbmEdgeProb 2 2 p9_10 q1_100 (fin6ToNonDiag k) : ℝ)
        else 1 - (ssbmEdgeProb 2 2 p9_10 q1_100 (fin6ToNonDiag k) : ℝ)) =
      (if bitOf m k then (9 : ℝ) else 1) / 10 := by
    rcases hk with rfl | rfl <;> simp [fin6ToNonDiag, edgePair] <;>
      cases bitOf m _ <;> norm_num [p9_10, q1_100]
  have h25 (k : Fin 6) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) :
      (if bitOf m k then (ssbmEdgeProb 2 2 p9_10 q1_100 (fin6ToNonDiag k) : ℝ)
        else 1 - (ssbmEdgeProb 2 2 p9_10 q1_100 (fin6ToNonDiag k) : ℝ)) =
      (if bitOf m k then (1 : ℝ) else 99) / 100 := by
    rcases hk with rfl | rfl | rfl | rfl <;> simp [fin6ToNonDiag, edgePair] <;>
      cases bitOf m _ <;> norm_num [p9_10, q1_100]
  rw [h01 0 (Or.inl rfl), h01 1 (Or.inr rfl), h25 2 (Or.inl rfl),
    h25 3 (Or.inr (Or.inl rfl)), h25 4 (Or.inr (Or.inr (Or.inl rfl))),
    h25 5 (Or.inr (Or.inr (Or.inr rfl)))]; push_cast; ring

private lemma cond_ssbm_real_singleton :
    let D : Set (SimpleGraph (Fin 2 × Fin 2)) := {G | by classical exact ∀ v, 0 < G.degree v}
    let μG := (ssbmSimpleMeasure 2 2 p9_10 q1_100)[|D]
    ssbmSimpleMeasure 2 2 p9_10 q1_100 D ≠ 0 ∧
      ∀ m : Fin 64, μG.real {maskGraph m} =
        (if bGood m then (bWeight m : ℝ) else 0) / (zSum : ℝ) := by
  classical
  intro D μG
  let μ₀ := ssbmSimpleMeasure 2 2 p9_10 q1_100
  have hmD := simpleGraph_measurableSet D
  have hmem m : maskGraph m ∈ D ↔ bGood m = true := by
    simp only [D, Set.mem_ofPred_eq, bGood_iff]
    exact forall_congr' fun v ↦ (SimpleGraph.degree_pos_iff_exists_adj (maskGraph m) v).trans
      (exists_congr fun u ↦ (maskGraph m).adj_comm v u)
  have hD_eq : D = ⋃ m ∈ Finset.univ.filter (fun m ↦ bGood m = true), {maskGraph m} := by
    ext G; obtain ⟨m, rfl⟩ := maskGraph_bijective.2 G
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
      exists_prop]
    exact (hmem m).trans ⟨fun h ↦ ⟨m, h, rfl⟩, fun ⟨_, hm', heq⟩ ↦
      maskGraph_bijective.1 heq ▸ hm'⟩
  have hμD : μ₀.real D = (zSum : ℝ) / (10 : ℝ) ^ 10 := by
    rw [hD_eq, measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr
      (mt (maskGraph_bijective.1 ·) hab)) (fun _ _ ↦ simpleGraph_measurableSet _)]
    dsimp only [μ₀]; simp_rw [ssbmSimple_singleton_mask, ← Finset.sum_div, Finset.sum_filter]
    rw [zSum, ← sum_fin64]; push_cast; rfl
  have hμD_ne : μ₀ D ≠ 0 := fun h0 ↦ by
    have h1 : μ₀.real D = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [hμD, zSum_val] at h1; norm_num at h1
  refine ⟨hμD_ne, fun m ↦ ?_⟩
  rw [show μG = μ₀[|D] from rfl, measureReal_def, cond_apply hmD, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  by_cases hm : bGood m = true
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ((hmem m).mpr hm)), hμD,
      ssbmSimple_singleton_mask, hm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have h10 : ((10 : ℝ) ^ 10) ≠ 0 := by positivity
    have hz0 : (zSum : ℝ) ≠ 0 := by rw [zSum_val]; norm_num
    field_simp [h10, hz0]
  · have hinter : D ∩ {maskGraph m} = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦
      hm ((hmem m).mp (Set.mem_singleton_iff.mp h2 ▸ h1))
    simp [Bool.eq_false_iff.mpr hm, hinter]

private noncomputable def h4bFun (s : Fin 2 × Fin 2 → Bool) (v : Fin 2 × Fin 2) : ℝ :=
  (if v.1 = 0 then 1 else -1) + rad s v

private noncomputable def H4b (s : Fin 2 × Fin 2 → Bool) : Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun _ v ↦ h4bFun s v

private noncomputable def X4b (w1 w2 : ℤ)
    (ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool)) :
    Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
  @gnnPreActF (Fin 2 × Fin 2) _ 1 1 (Matrix.of fun _ _ ↦ (w1 : ℝ))
    (Matrix.of fun _ _ ↦ (w2 : ℝ)) (H4b ω.2) (@graphNormAdj _ _ ω.1 (Classical.decRel _))

private lemma X4b_entry_good (w1 w2 : ℤ) {m : Fin 64} (hm : bGood m = true)
    (s : Fin 2 × Fin 2 → Bool) (v : Fin 2 × Fin 2) :
    X4b w1 w2 (maskGraph m, s) 0 v =
      (bC6 w1 w2 m v : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m v u : ℝ) / 6) * rad s u := by
  classical
  have hcol : colDeg ((maskGraph m).adjMatrix ℝ) v = (bDeg m v : ℝ) := by
    rw [colDeg_def]
    have hsum : (∑ u : Fin 2 × Fin 2, (maskGraph m).adjMatrix ℝ u v) =
        ∑ u : Fin 2 × Fin 2, if bAdj m u v = true then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [SimpleGraph.adjMatrix_apply]; by_cases ha : bAdj m u v = true
        · have hmAdj : (maskGraph m).Adj u v := ha; simp [hmAdj, ha]
        · have hmAdj : ¬ (maskGraph m).Adj u v := ha; simp [hmAdj, ha]
    rw [hsum, bDeg, ← sum_v4]; push_cast; rfl
  have hdeg_inv : (colDeg ((maskGraph m).adjMatrix ℝ) v)⁻¹ = (bDeg6 m v : ℝ) / 6 := by
    rw [hcol]
    have h6 : (bDeg m v : ℝ) * (bDeg6 m v : ℝ) = 6 := by exact_mod_cast bDeg_mul_bDeg6 m hm v
    have hd0 : (bDeg m v : ℝ) ≠ 0 := fun h ↦ by rw [h, zero_mul] at h6; norm_num at h6
    field_simp [hd0]; linarith
  have hX : X4b w1 w2 (maskGraph m, s) 0 v =
      ∑ u : Fin 2 × Fin 2, ((bK6 w1 w2 m v u : ℝ) / 6) * h4bFun s u := by
    dsimp only [X4b]; rw [Subsingleton.elim (Classical.decRel _) inferInstance]
    simp only [gnnPreActF_def, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_one, Fin.isValue, graphNormAdj_apply, div_eq_mul_inv, hdeg_inv, bK6, H4b]
    push_cast; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single v]; · simp only [↓reduceIte]; ring
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ v) h
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [SimpleGraph.adjMatrix_apply]; by_cases hadj : bAdj m u v = true
      · have hmAdj : (maskGraph m).Adj u v := hadj; simp [hmAdj, hadj]; ring
      · have hmAdj : ¬ (maskGraph m).Adj u v := hadj; simp [hmAdj, hadj]
  have hC : (bC6 w1 w2 m v : ℝ) / 6 =
      ∑ u : Fin 2 × Fin 2, ((bK6 w1 w2 m v u : ℝ) / 6) * (if u.1 = 0 then (1 : ℝ) else -1) := by
    rw [bC6, ← sum_v4]; push_cast; simp_rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hc : u.1 = 0 <;> simp [hc, neg_div]
  rw [hX]; simp_rw [h4bFun, mul_add, Finset.sum_add_distrib, ← hC]

private lemma integral_prod_ssbm (μG : Measure (SimpleGraph (Fin 2 × Fin 2)))
    [IsProbabilityMeasure μG]
    (hμ : ∀ m : Fin 64, μG.real {maskGraph m} =
      (if bGood m then (bWeight m : ℝ) else 0) / (zSum : ℝ))
    (F : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) → ℝ) :
    Integrable F (μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) ∧
      ∫ ω, F ω ∂(μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) =
        (∑ m : Fin 64, (if bGood m then (bWeight m : ℝ) else 0) *
          ∫ s, F (maskGraph m, s) ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) /
            (zSum : ℝ) := by
  let μH := bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit
  have hdec : F = fun ω ↦ ∑ m : Fin 64,
      (({maskGraph m} : Set (SimpleGraph (Fin 2 × Fin 2))).indicator (fun _ ↦ (1 : ℝ)) ω.1) *
        F (maskGraph m, ω.2) := by
    ext ⟨G, s⟩; obtain ⟨m₀, rfl⟩ := maskGraph_bijective.2 G
    rw [Finset.sum_eq_single m₀]; · simp
    · intro m _ hm
      rw [Set.indicator_of_notMem (mt (fun h ↦ (maskGraph_bijective.1 h).symm) hm)]; ring
    · intro hm; exact absurd (Finset.mem_univ m₀) hm
  have hint m : Integrable (fun ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) ↦
        (({maskGraph m} : Set (SimpleGraph (Fin 2 × Fin 2))).indicator (fun _ ↦ (1 : ℝ)) ω.1) *
          F (maskGraph m, ω.2)) (μG.prod μH) := by
    simpa [smul_eq_mul] using ((integrable_const (1 : ℝ) (μ := μG)).indicator
      (simpleGraph_measurableSet {maskGraph m})).smul_prod
      (Integrable.of_finite (μ := μH) (f := fun s ↦ F (maskGraph m, s)))
  refine ⟨(integrable_finsetSum _ fun m _ ↦ hint m).congr
    (Filter.Eventually.of_forall fun ω ↦ (congrFun hdec ω).symm), ?_⟩
  conv_lhs => rw [hdec]
  rw [integral_finsetSum _ fun m _ ↦ hint m]; dsimp only [μH]
  have hmul m : ∫ ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool),
      (({maskGraph m} : Set (SimpleGraph (Fin 2 × Fin 2))).indicator (fun _ ↦ (1 : ℝ)) ω.1) *
        F (maskGraph m, ω.2) ∂(μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) =
      (∫ G, ({maskGraph m} : Set (SimpleGraph (Fin 2 × Fin 2))).indicator (fun _ ↦ (1 : ℝ)) G ∂μG) *
        ∫ s, F (maskGraph m, s) ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) :=
    integral_prod_mul
      (fun G ↦ ({maskGraph m} : Set (SimpleGraph (Fin 2 × Fin 2))).indicator (fun _ ↦ (1 : ℝ)) G)
      (fun s ↦ F (maskGraph m, s))
  simp_rw [hmul, integral_indicator_const (1 : ℝ) (simpleGraph_measurableSet _), smul_eq_mul,
    mul_one, hμ, div_mul_eq_mul_div, ← Finset.sum_div]

private lemma integral_rad_div6_sq (a : ℤ) (b : Fin 2 × Fin 2 → ℤ) :
    ∫ s, ((a : ℝ) / 6 + ∑ u, ((b u : ℝ) / 6) * rad s u) ^ 2
        ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) =
      ((a ^ 2 + ∑ u, b u ^ 2 : ℤ) : ℝ) / 36 := by
  conv_lhs => tactic => simp_rw [sq, integral_mul_affine_rad]
  rw [show (∑ u, ((b u : ℝ) / 6) * ((b u : ℝ) / 6)) = (∑ u, (b u : ℝ) ^ 2) / 36 by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  push_cast; ring

private lemma ssbm_int_good (μG : Measure (SimpleGraph (Fin 2 × Fin 2)))
    [IsProbabilityMeasure μG]
    (hμ : ∀ m : Fin 64, μG.real {maskGraph m} =
      (if bGood m then (bWeight m : ℝ) else 0) / (zSum : ℝ))
    (F : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) → ℝ)
    (g : Fin 64 → ℤ) (c : ℝ)
    (hg : ∀ m, bGood m = true →
      ∫ s, F (maskGraph m, s) ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) = (g m : ℝ) / c) :
    ∫ ω, F ω ∂(μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) =
      ((sum64 fun m ↦ if bGood m then bWeight m * g m else 0 : ℤ) : ℝ) / (c * (zSum : ℝ)) := by
  rw [(integral_prod_ssbm μG hμ F).2, ← sum_fin64]
  have hs (m : Fin 64) : (if bGood m then (bWeight m : ℝ) else 0) *
      ∫ s, F (maskGraph m, s) ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) =
      ((if bGood m then bWeight m * g m else 0 : ℤ) : ℝ) / c := by
    by_cases hm : bGood m = true
    · simp only [hm, ↓reduceIte, hg m hm, Int.cast_mul]; ring
    · simp [Bool.eq_false_iff.mpr hm]
  simp_rw [hs, ← Finset.sum_div, div_div]; push_cast; rfl

private lemma ssbm_X4b_stats (μG : Measure (SimpleGraph (Fin 2 × Fin 2)))
    [IsProbabilityMeasure μG]
    (hμ : ∀ m : Fin 64, μG.real {maskGraph m} =
      (if bGood m then (bWeight m : ℝ) else 0) / (zSum : ℝ)) (w1 w2 : ℤ) :
    let P := μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)
    (popSigmaB P (X4b w1 w2)).trace = (popBNum w1 w2 : ℝ) / (576 * (zSum : ℝ) ^ 2) ∧
    (popSigmaW P (X4b w1 w2)).trace = (popWNum w1 w2 : ℝ) / (144 * (zSum : ℝ) ^ 2) ∧
    ∫ ω, (sigmaB (X4b w1 w2 ω)).trace ∂P = (empBNum w1 w2 : ℝ) / (576 * (zSum : ℝ)) ∧
    ∫ ω, (sigmaW (X4b w1 w2 ω)).trace ∂P = (empWNum w1 w2 : ℝ) / (288 * (zSum : ℝ)) := by
  intro P; have hz0 : (zSum : ℝ) ≠ 0 := by rw [zSum_val]; norm_num
  have hEX (v : Fin 2 × Fin 2) : ∫ ω, X4b w1 w2 ω 0 v ∂P = (popS w1 w2 v : ℝ) / (6 * (zSum : ℝ)) :=
    (ssbm_int_good μG hμ _ (fun m ↦ bC6 w1 w2 m v) 6 fun m hm ↦ by
      simp only [X4b_entry_good w1 w2 hm, integral_affine_rad]).trans (by rw [popS])
  have hEX2 (v : Fin 2 × Fin 2) : ∫ ω, X4b w1 w2 ω 0 v ^ 2 ∂P =
      (popS2 w1 w2 v : ℝ) / (36 * (zSum : ℝ)) :=
    (ssbm_int_good μG hμ _ (fun m ↦ bC6 w1 w2 m v ^ 2 + v4Sum fun u ↦ bK6 w1 w2 m v u ^ 2) 36
      fun m hm ↦ by
        simp only [X4b_entry_good w1 w2 hm, integral_rad_div6_sq, sum_v4]).trans (by rw [popS2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [popSigmaB_eq_vecMulVec]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, popClassMean_apply, Fin.sum_univ_two, smul_eq_mul,
      hEX, popBNum]
    push_cast; field_simp [hz0]; ring
  · have hcov c i : popCovMat P (fun ω ↦ hCol (X4b w1 w2 ω) c i) 0 0 =
        (∫ ω, X4b w1 w2 ω 0 (c, i) ^ 2 ∂P) - (∫ ω, X4b w1 w2 ω 0 (c, i) ∂P) ^ 2 := by
      rw [popCovMat_apply]
      have h1 := (integral_prod_ssbm μG hμ (fun ω ↦ X4b w1 w2 ω 0 (c, i))).1
      have h2 := (integral_prod_ssbm μG hμ (fun ω ↦ X4b w1 w2 ω 0 (c, i) ^ 2)).1
      have hexp : (fun ω ↦ (hCol (X4b w1 w2 ω) c i 0 -
            popMeanVec P (fun ω' ↦ hCol (X4b w1 w2 ω') c i) 0) *
            (hCol (X4b w1 w2 ω) c i 0 - popMeanVec P (fun ω' ↦ hCol (X4b w1 w2 ω') c i) 0)) =
          fun ω ↦ (X4b w1 w2 ω 0 (c, i) ^ 2 -
            (2 * ∫ ω', X4b w1 w2 ω' 0 (c, i) ∂P) * X4b w1 w2 ω 0 (c, i)) +
            (∫ ω', X4b w1 w2 ω' 0 (c, i) ∂P) ^ 2 :=
        funext fun ω ↦ by simp only [hCol_apply, popMeanVec_apply]; ring
      have hint_sub : Integrable (fun ω ↦ X4b w1 w2 ω 0 (c, i) ^ 2 -
          (2 * ∫ ω', X4b w1 w2 ω' 0 (c, i) ∂P) * X4b w1 w2 ω 0 (c, i)) P := h2.sub (h1.const_mul _)
      rw [hexp, integral_add hint_sub (integrable_const _), integral_sub h2 (h1.const_mul _),
        integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]; ring
    rw [popSigmaW_def]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hcov, hEX, hEX2]
    rw [← Fintype.sum_prod_type (f := fun v : Fin 2 × Fin 2 ↦
      (popS2 w1 w2 v : ℝ) / (36 * (zSum : ℝ)) - ((popS w1 w2 v : ℝ) / (6 * (zSum : ℝ))) ^ 2)]
    have hterm v : (popS2 w1 w2 v : ℝ) / (36 * (zSum : ℝ)) -
        ((popS w1 w2 v : ℝ) / (6 * (zSum : ℝ))) ^ 2 =
        ((zSum : ℝ) * (popS2 w1 w2 v : ℝ) - (popS w1 w2 v : ℝ) ^ 2) / (36 * (zSum : ℝ) ^ 2) := by
      field_simp [hz0]; ring
    simp_rw [hterm, ← Finset.sum_div]; rw [popWNum, ← sum_v4]; push_cast; ring
  · refine (ssbm_int_good μG hμ _ (fun m ↦
      (bC6 w1 w2 m (0, 0) + bC6 w1 w2 m (0, 1) - (bC6 w1 w2 m (1, 0) + bC6 w1 w2 m (1, 1))) ^ 2 +
        v4Sum fun u ↦ (bK6 w1 w2 m (0, 0) u + bK6 w1 w2 m (0, 1) u -
          (bK6 w1 w2 m (1, 0) u + bK6 w1 w2 m (1, 1) u)) ^ 2) 576 fun m hm ↦ ?_).trans
      (by rw [empBNum])
    simp only [sigmaB_trace_d1_eq, X4b_entry_good w1 w2 hm, integral_const_mul]
    have hlin s : ((((bC6 w1 w2 m (0, 0) : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m (0, 0) u : ℝ) / 6) *
          rad s u) + ((bC6 w1 w2 m (0, 1) : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m (0, 1) u : ℝ) / 6) *
          rad s u)) - (((bC6 w1 w2 m (1, 0) : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m (1, 0) u : ℝ) / 6) *
          rad s u) + ((bC6 w1 w2 m (1, 1) : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m (1, 1) u : ℝ) / 6) *
          rad s u))) =
        ((bC6 w1 w2 m (0, 0) + bC6 w1 w2 m (0, 1) -
          (bC6 w1 w2 m (1, 0) + bC6 w1 w2 m (1, 1)) : ℤ) : ℝ) / 6 +
        ∑ u, (((bK6 w1 w2 m (0, 0) u + bK6 w1 w2 m (0, 1) u -
          (bK6 w1 w2 m (1, 0) u + bK6 w1 w2 m (1, 1) u) : ℤ) : ℝ) / 6) * rad s u := by
      rw [show ∀ a b c d x y z w : ℝ, ((a + x) + (b + y)) - ((c + z) + (d + w)) =
        (a + b - (c + d)) + (x + y - (z + w)) from fun _ _ _ _ _ _ _ _ ↦ by ring]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_mul, ← sub_mul]
      push_cast; simp_rw [sub_div, add_div]
    simp_rw [hlin, integral_rad_div6_sq, sum_v4]; push_cast; ring
  · refine (ssbm_int_good μG hμ _ (fun m ↦
      (bC6 w1 w2 m (0, 0) - bC6 w1 w2 m (0, 1)) ^ 2 +
        v4Sum (fun u ↦ (bK6 w1 w2 m (0, 0) u - bK6 w1 w2 m (0, 1) u) ^ 2) +
        (bC6 w1 w2 m (1, 0) - bC6 w1 w2 m (1, 1)) ^ 2 +
        v4Sum (fun u ↦ (bK6 w1 w2 m (1, 0) u - bK6 w1 w2 m (1, 1) u) ^ 2)) 288 fun m hm ↦ ?_).trans
      (by rw [empWNum])
    simp only [sigmaW_trace_d1_eq, X4b_entry_good w1 w2 hm, integral_const_mul]
    have hd c s : (((bC6 w1 w2 m (c, 0) : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m (c, 0) u : ℝ) / 6) *
          rad s u) - ((bC6 w1 w2 m (c, 1) : ℝ) / 6 + ∑ u, ((bK6 w1 w2 m (c, 1) u : ℝ) / 6) *
          rad s u)) =
        ((bC6 w1 w2 m (c, 0) - bC6 w1 w2 m (c, 1) : ℤ) : ℝ) / 6 +
        ∑ u, (((bK6 w1 w2 m (c, 0) u - bK6 w1 w2 m (c, 1) u : ℤ) : ℝ) / 6) * rad s u := by
      rw [show ∀ a b x y : ℝ, (a + x) - (b + y) = (a - b) + (x - y) from fun _ _ _ _ ↦ by ring,
        ← Finset.sum_sub_distrib]; push_cast; simp_rw [← sub_mul, sub_div]
    simp_rw [hd]; rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_rad_div6_sq, integral_rad_div6_sq]; simp_rw [sum_v4]; push_cast; ring

private lemma H4b_moments (μG : Measure (SimpleGraph (Fin 2 × Fin 2))) [IsProbabilityMeasure μG] :
    let P := μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)
    let H := fun ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) ↦ H4b ω.2
    popClassMean P H 0 = (fun _ ↦ 1) ∧ popClassMean P H 1 = (fun _ ↦ -1) ∧
    (∀ c i, popCovMat P (fun ω ↦ hCol (H ω) c i) = 1) ∧
    popSigmaB P H = 1 ∧ popSigmaW P H = 1 ∧
    ∫ ω, (sigmaB (H ω)).trace ∂P = 5 / 4 ∧ ∫ ω, (sigmaW (H ω)).trace ∂P = 1 / 2 := by
  intro P H
  have hmean c i : ∫ ω, H ω 0 (c, i) ∂P = if c = 0 then 1 else -1 := by
    change ∫ ω, h4bFun ω.2 (c, i) ∂P = _
    rw [integral_snd_half μG (fun s ↦ h4bFun s (c, i))]
    simp [h4bFun, integral_add Integrable.of_finite Integrable.of_finite, rad_integral_eq_zero]
  have hc0 : popClassMean P H 0 = (fun _ ↦ 1) := by
    ext r; fin_cases r; simp [popClassMean_apply, hmean]
  have hc1 : popClassMean P H 1 = (fun _ ↦ -1) := by
    ext r; fin_cases r; simp [popClassMean_apply, hmean]
  have hcov c i : popCovMat P (fun ω ↦ hCol (H ω) c i) = 1 := by
    ext r s; fin_cases r; fin_cases s
    simp only [popCovMat_apply, hCol_apply, popMeanVec_apply, Matrix.one_apply_eq]
    rw [show (∫ ω, (H ω ⟨0, Nat.zero_lt_one⟩ (c, i) - ∫ ω', H ω' ⟨0, Nat.zero_lt_one⟩ (c, i) ∂P) *
        (H ω ⟨0, Nat.zero_lt_one⟩ (c, i) - ∫ ω', H ω' ⟨0, Nat.zero_lt_one⟩ (c, i) ∂P) ∂P) =
      ∫ ω, (h4bFun ω.2 (c, i) - (if c = 0 then (1 : ℝ) else -1)) *
        (h4bFun ω.2 (c, i) - (if c = 0 then (1 : ℝ) else -1)) ∂P from
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        have hm := hmean c i
        change (H ω 0 (c, i) - ∫ ω', H ω' 0 (c, i) ∂P) *
          (H ω 0 (c, i) - ∫ ω', H ω' 0 (c, i) ∂P) = _; rw [hm]; rfl),
      integral_snd_half μG (f := fun st ↦ (h4bFun st (c, i) - (if c = 0 then (1 : ℝ) else -1)) *
        (h4bFun st (c, i) - (if c = 0 then (1 : ℝ) else -1)))]
    simp [h4bFun, rad_mul_integral_eq]
  have hSB : popSigmaB P H = 1 := by
    rw [popSigmaB_eq_vecMulVec, hc0, hc1]; ext r s; fin_cases r; fin_cases s
    simp [Matrix.vecMulVec_apply]; norm_num
  have hSW : popSigmaW P H = 1 := by
    rw [popSigmaW_def]; simp_rw [hcov]; ext r s; fin_cases r; fin_cases s
    simp only [Matrix.smul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
      smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; norm_num
  have hEB : ∫ ω, (sigmaB (H ω)).trace ∂P = 5 / 4 := by
    rw [show P = μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) from rfl,
      integral_snd_half μG (f := fun s ↦ (sigmaB (H4b s)).trace)]
    simp_rw [sigmaB_trace_d1_eq, integral_const_mul]
    have hs s : ((H4b s 0 (0, 0) + H4b s 0 (0, 1)) - (H4b s 0 (1, 0) + H4b s 0 (1, 1))) =
        4 + ∑ v : Fin 2 × Fin 2, (if v.1 = 0 then 1 else -1) * rad s v := by
      simp [H4b, h4bFun, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    simp_rw [hs, sq, integral_mul_affine_rad]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hEW : ∫ ω, (sigmaW (H ω)).trace ∂P = 1 / 2 := by
    rw [show P = μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) from rfl,
      integral_snd_half μG (f := fun s ↦ (sigmaW (H4b s)).trace)]
    simp_rw [sigmaW_trace_d1_eq, integral_const_mul]
    have hd c s : (H4b s 0 (c, 0) - H4b s 0 (c, 1)) =
        0 + ∑ v : Fin 2 × Fin 2,
          (if v = (c, 0) then 1 else if v = (c, 1) then -1 else 0) * rad s v := by
      fin_cases c <;> simp [H4b, h4bFun, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
    simp_rw [hd]; rw [integral_add Integrable.of_finite Integrable.of_finite]
    simp_rw [sq, integral_mul_affine_rad]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  exact ⟨hc0, hc1, hcov, hSB, hSW, hEB, hEW⟩

/-- Standard-Lean-axioms random-SSBM disproof of `thm:feat_transform_across_layers_F` at
`N = 4` (`p = 9/10, q = 1/100`, `ExactRecoveryRegime 2 a b`, conditioned on positive degrees
`∀ v, 0 < G.degree v`, independent Rademacher node features independent of `G`), refuting both
population and expected-empirical trace-ratio upper bounds at `(W₁, W₂) = (0, 1)` and both the
between-class lower bound and within-class upper bounds at `(W₁, W₂) = (1, -1)`. -/
theorem thm_feat_transform_random_ssbm_disproof :
    ∃ (p q : unitInterval) (a b : ℝ) (hpq : 0 < (p : ℝ) + (q : ℝ)),
      ExactRecoveryRegime 2 a b ∧
      (p : ℝ) = a * Real.log 4 / 4 ∧
      (q : ℝ) = b * Real.log 4 / 4 ∧
      (let D : Set (SimpleGraph (Fin 2 × Fin 2)) := {G | by classical exact ∀ v, 0 < G.degree v}
       let μG := (ssbmSimpleMeasure 2 2 p q)[|D]
       let μH := bernoulliHomMeasure (Fin 2 × Fin 2) ⟨1 / 2, by norm_num⟩
       let P := μG.prod μH
       let H : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) →
           Matrix (Fin 1) (Fin 2 × Fin 2) ℝ :=
         fun ω ↦ Matrix.of fun _ v ↦ (if v.1 = 0 then 1 else -1) + (if ω.2 v then 1 else -1)
       ssbmSimpleMeasure 2 2 p q D ≠ 0 ∧
       IndepFun Prod.fst Prod.snd P ∧
       iIndepFun (fun (v : Fin 2 × Fin 2) ω ↦ hCol (H ω) v.1 v.2) P ∧
       popClassMean P H 0 = (fun _ ↦ 1) ∧
       popClassMean P H 1 = (fun _ ↦ -1) ∧
       (∀ c i, popCovMat P (fun ω ↦ hCol (H ω) c i) = 1) ∧
       popSigmaB P H ≠ 0 ∧ popSigmaW P H ≠ 0 ∧
       (∫ ω, (sigmaB (H ω)).trace ∂P) ≠ 0 ∧ (∫ ω, (sigmaW (H ω)).trace ∂P) ≠ 0 ∧
       (let W1 : Matrix (Fin 1) (Fin 1) ℝ := 0
        let W2 : Matrix (Fin 1) (Fin 1) ℝ := 1
        let X : _ → Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := fun ω ↦ by
          classical exact gnnPreActF W1 W2 (H ω) (graphNormAdj ω.1)
        let hB := popSigmaB_isHermitian P H; let hW := popSigmaW_isHermitian P H
        let hTB := (layerTB_posSemidef (p : ℝ) (q : ℝ) W1 W2).isHermitian
        let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
        (∑ i, hB.eigenvalues₀ i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i) <
          (popSigmaB P X).trace / (popSigmaB P H).trace ∧
        (∑ i, hW.eigenvalues₀ i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) <
          (popSigmaW P X).trace / (popSigmaW P H).trace ∧
        (∑ i, hB.eigenvalues₀ i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i) <
          (∫ ω, (sigmaB (X ω)).trace ∂P) / (∫ ω, (sigmaB (H ω)).trace ∂P) ∧
        (∑ i, hW.eigenvalues₀ i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) <
          (∫ ω, (sigmaW (X ω)).trace ∂P) / (∫ ω, (sigmaW (H ω)).trace ∂P)) ∧
       (let W1 : Matrix (Fin 1) (Fin 1) ℝ := 1
        let W2 : Matrix (Fin 1) (Fin 1) ℝ := -1
        let X : _ → Matrix (Fin 1) (Fin 2 × Fin 2) ℝ := fun ω ↦ by
          classical exact gnnPreActF W1 W2 (H ω) (graphNormAdj ω.1)
        let hB := popSigmaB_isHermitian P H; let hW := popSigmaW_isHermitian P H
        let hTB := (layerTB_posSemidef (p : ℝ) (q : ℝ) W1 W2).isHermitian
        let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
        (popSigmaB P X).trace / (popSigmaB P H).trace <
          (∑ i, hB.eigenvaluesInc i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i) ∧
        (∑ i, hW.eigenvalues₀ i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) <
          (popSigmaW P X).trace / (popSigmaW P H).trace ∧
        (∑ i, hW.eigenvalues₀ i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) <
          (∫ ω, (sigmaW (X ω)).trace ∂P) / (∫ ω, (sigmaW (H ω)).trace ∂P))) := by
  classical
  rcases exactRecovery_nineTenths_oneHundredth with ⟨hreg, hpa, hqb⟩
  have hpq : 0 < (p9_10 : ℝ) + (q1_100 : ℝ) := by norm_num [p9_10, q1_100]
  obtain ⟨hD_ne, hμG⟩ := cond_ssbm_real_singleton
  let μG := (ssbmSimpleMeasure 2 2 p9_10 q1_100)[|{G | by classical exact ∀ v, 0 < G.degree v}]
  have hprobG : IsProbabilityMeasure μG := cond_isProbabilityMeasure hD_ne
  let P := μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)
  have hIndepGS : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    rw [show (Prod.fst : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) → _) ⁻¹' s ∩
        Prod.snd ⁻¹' t = s ×ˢ t from by ext ⟨_, _⟩; simp,
      show (Prod.fst : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) → _) ⁻¹' s =
        s ×ˢ Set.univ from by ext ⟨_, _⟩; simp,
      show (Prod.snd : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) → _) ⁻¹' t =
        Set.univ ×ˢ t from by ext ⟨_, _⟩; simp,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, one_mul]
  have hIndepH : iIndepFun (fun (v : Fin 2 × Fin 2) ω ↦ hCol (H4b ω.2) v.1 v.2) P := by
    let g : Fin 2 × Fin 2 → Bool → Fin 1 → ℝ :=
      fun v b _ ↦ (if v.1 = 0 then 1 else -1) + (if b then 1 else -1)
    rw [show (fun (v : Fin 2 × Fin 2)
        (ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool)) ↦ hCol (H4b ω.2) v.1 v.2) =
        fun v ω ↦ g v (ω.2 v) from by
      funext v ω r; simp [g, hCol_apply, H4b, h4bFun, rad]]
    exact prod_snd_iIndepFun μG g
  obtain ⟨hc0, hc1, hcov, hSB, hSW, hEB, hEW⟩ := H4b_moments μG
  have hSB_ne : popSigmaB P (fun ω ↦ H4b ω.2) ≠ 0 := by rw [hSB]; exact one_ne_zero
  have hSW_ne : popSigmaW P (fun ω ↦ H4b ω.2) ≠ 0 := by rw [hSW]; exact one_ne_zero
  have hB1 : popSigmaB P (fun ω ↦ H4b ω.2) 0 0 ≠ 0 := by rw [hSB]; simp
  have hW1 : popSigmaW P (fun ω ↦ H4b ω.2) 0 0 ≠ 0 := by rw [hSW]; simp
  obtain ⟨nB01, nW01, neB01, neW01⟩ := ssbm_nums_01
  obtain ⟨nB1n1, nW1n1, neW1n1⟩ := ssbm_nums_1neg1
  obtain ⟨sB01, sW01, seB01, seW01⟩ := ssbm_X4b_stats μG hμG 0 1
  obtain ⟨sB1n1, sW1n1, _, seW1n1⟩ := ssbm_X4b_stats μG hμG 1 (-1)
  have h0m : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ ((0 : ℤ) : ℝ) := by
    ext i j; simp
  have h1m : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ ((1 : ℤ) : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hn1m : (-1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ ((-1 : ℤ) : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hX_pt (w1 w2 : ℤ) (W1 W2 : Matrix (Fin 1) (Fin 1) ℝ)
      (hW1 : W1 = Matrix.of fun _ _ ↦ (w1 : ℝ)) (hW2 : W2 = Matrix.of fun _ _ ↦ (w2 : ℝ))
      (d : ∀ G : SimpleGraph (Fin 2 × Fin 2), DecidableRel G.Adj) ω :
      @gnnPreActF (Fin 2 × Fin 2) _ 1 1 W1 W2 (H4b ω.2) (@graphNormAdj _ _ ω.1 (d ω.1)) =
        X4b w1 w2 ω := by
    subst hW1 hW2; dsimp only [X4b]; rw [Subsingleton.elim (d ω.1) (Classical.decRel _)]
  have hhalf : ∀ h : (1 / 2 : ℝ) ∈ unitInterval, (⟨1 / 2, h⟩ : unitInterval) = halfUnit :=
    fun _ ↦ Subtype.ext rfl
  have hH (ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool)) :
      (Matrix.of fun (_ : Fin 1) v ↦
        (if v.1 = 0 then 1 else -1) + (if ω.2 v then (1 : ℝ) else -1)) =
      H4b ω.2 := by ext _ v; simp [H4b, h4bFun, rad]
  refine ⟨p9_10, q1_100, _, _, hpq, hreg, hpa, hqb, ?_⟩; dsimp only; simp only [hhalf, hH]
  refine ⟨hD_ne, hIndepGS, hIndepH, hc0, hc1, hcov, hSB_ne, hSW_ne,
    by rw [hEB]; norm_num, by rw [hEW]; norm_num, ?_, ?_⟩
  · have hb := ruhe_bounds_d1 (popSigmaB_isHermitian P _)
      (layerTB_posSemidef (p9_10 : ℝ) (q1_100 : ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1).isHermitian hB1
    have hw := ruhe_bounds_d1 (popSigmaW_isHermitian P _)
      (layerTW_posSemidef (n := 2) (by decide) hpq (0 : Matrix (Fin 1) (Fin 1) ℝ) 1).isHermitian hW1
    simp only [hX_pt 0 1 0 1 h0m h1m _]
    rw [hb.2, hw.2, sB01, sW01, seB01, seW01, nB01, nW01, neB01, neW01, zSum_val, hSB, hSW,
      hEB, hEW, layerTB_def, layerTW_def, layerBeta1_def, layerBeta2_def, layerBeta3_def]
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_one, zero_add, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, div_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [p9_10, q1_100]
  · have hb := ruhe_bounds_d1 (popSigmaB_isHermitian P _)
      (layerTB_posSemidef (p9_10 : ℝ) (q1_100 : ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1)).isHermitian hB1
    have hw := ruhe_bounds_d1 (popSigmaW_isHermitian P _)
      (layerTW_posSemidef (n := 2) (by decide) hpq
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1)).isHermitian hW1
    simp only [hX_pt 1 (-1) 1 (-1) h1m hn1m _]
    rw [hb.1, hw.2, sB1n1, sW1n1, seW1n1, nB1n1, nW1n1, neW1n1, zSum_val, hSB, hSW, hEW,
      layerTB_def, layerTW_def, layerBeta1_def, layerBeta2_def, layerBeta3_def]
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_one, Matrix.mul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      smul_eq_mul, div_one]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [p9_10, q1_100]

/-! ### 3. Joint Non-Vacuity Witness for Sound Layer-Evolution Hypotheses -/

private noncomputable def h5Fun (s : Fin 2 × Fin 2 → Bool) (r : Fin 2) (v : Fin 2 × Fin 2) : ℝ :=
  if r = 0 then (if v.1 = 0 then 2 + 2 * rad s (0, v.2) else -2)
  else (if v.1 = 0 then 0 else rad s (1, v.2))

private noncomputable def H5 (s : Fin 2 × Fin 2 → Bool) : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun r v ↦ h5Fun s r v

/-- Joint non-vacuity witness for `sound_meanFieldLayer_evolution`, `ExactRecoveryRegime 2 a b`,
connected positive-degree SSBM support (`0 < ssbmSimpleMeasure.real {⊤}`), independent
class-distributed node features, non-degenerate `popSigmaB`/`popSigmaW`, and non-trivial
two-sided Ruhe trace-ratio sandwiches. -/
theorem layer_evolution_standing_hypotheses_nonempty :
    ∃ (p q : unitInterval) (a b : ℝ) (hpq : 0 < (p : ℝ) + (q : ℝ))
      (G : SimpleGraph (Fin 2 × Fin 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W1 W2 : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Ω → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ)
      (_ : iIndepFun (fun (v : Fin 2 × Fin 2) ω ↦ hCol (H ω) v.1 v.2) P)
      (_ : ∀ c i, Measurable (fun ω ↦ hCol (H ω) c i))
      (_ : ∀ c i r, Integrable (fun ω ↦ H ω r (c, i)) P)
      (_ : ∀ c i r s, Integrable (fun ω ↦ H ω r (c, i) * H ω s (c, i)) P),
      ExactRecoveryRegime 2 a b ∧
      (p : ℝ) = a * Real.log 4 / 4 ∧
      (q : ℝ) = b * Real.log 4 / 4 ∧
      0 < (ssbmSimpleMeasure 2 2 p q).real {G} ∧
      G.Connected ∧
      (by classical exact ∀ v, 0 < G.degree v) ∧
      popSigmaB P H ≠ 0 ∧ popSigmaW P H ≠ 0 ∧
      popSigmaB P (fun ω ↦ meanFieldLayerFeature (p : ℝ) (q : ℝ) W1 W2 (H ω)) ≠ 0 ∧
      popSigmaW P (fun ω ↦ meanFieldLayerFeature (p : ℝ) (q : ℝ) W1 W2 (H ω)) ≠ 0 ∧
      (let X := fun ω ↦ meanFieldLayerFeature (p : ℝ) (q : ℝ) W1 W2 (H ω)
       let hB := popSigmaB_isHermitian P H; let hW := popSigmaW_isHermitian P H
       let hTB := (layerTB_posSemidef (p : ℝ) (q : ℝ) W1 W2).isHermitian
       let hTW := (layerTW_posSemidef (n := 2) (by decide) hpq W1 W2).isHermitian
       ((∑ i, hB.eigenvaluesInc i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i) ≤
         (popSigmaB P X).trace / (popSigmaB P H).trace ∧
        (popSigmaB P X).trace / (popSigmaB P H).trace ≤
         (∑ i, hB.eigenvalues₀ i * hTB.eigenvalues₀ i) / (∑ i, hB.eigenvalues₀ i)) ∧
       ((∑ i, hW.eigenvaluesInc i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i) ≤
         (popSigmaW P X).trace / (popSigmaW P H).trace ∧
        (popSigmaW P X).trace / (popSigmaW P H).trace ≤
         (∑ i, hW.eigenvalues₀ i * hTW.eigenvalues₀ i) / (∑ i, hW.eigenvalues₀ i))) := by
  classical
  rcases exactRecovery_nineTenths_oneHundredth with ⟨hreg, hpa, hqb⟩
  have hpq : 0 < (p9_10 : ℝ) + (q1_100 : ℝ) := by norm_num [p9_10, q1_100]
  let μG := ssbmSimpleMeasure 2 2 p9_10 q1_100
  let P := μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)
  let W1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  let W2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let H := fun ω : SimpleGraph (Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Bool) ↦ H5 ω.2
  have hIndep : iIndepFun (fun (v : Fin 2 × Fin 2) ω ↦ hCol (H ω) v.1 v.2) P := by
    let g : Fin 2 × Fin 2 → Bool → Fin 2 → ℝ := fun v b r ↦
      if r = 0 then (if v.1 = 0 then 2 + 2 * (if b then 1 else -1) else -2)
      else (if v.1 = 0 then 0 else if b then 1 else -1)
    rw [show (fun (v : Fin 2 × Fin 2) ω ↦ hCol (H ω) v.1 v.2) = fun v ω ↦ g v (ω.2 v) from by
      funext ⟨c, i⟩ ω r; fin_cases c <;> fin_cases r <;> simp [H, H5, h5Fun, g, hCol_apply, rad]]
    exact prod_snd_iIndepFun μG g
  have hMeas c i : Measurable (fun ω ↦ hCol (H ω) c i) :=
    (measurable_of_countable (fun s : Fin 2 × Fin 2 → Bool ↦ hCol (H5 s) c i)).comp measurable_snd
  have hint_snd (g : (Fin 2 × Fin 2 → Bool) → ℝ) : Integrable (fun ω ↦ g ω.2) P := by
    simpa using (integrable_const (1 : ℝ) (μ := μG)).smul_prod
      (Integrable.of_finite (μ := bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) (f := g))
  have hInt1 c i r : Integrable (fun ω ↦ H ω r (c, i)) P := hint_snd (fun s ↦ h5Fun s r (c, i))
  have hInt2 c i r s : Integrable (fun ω ↦ H ω r (c, i) * H ω s (c, i)) P :=
    hint_snd (fun st ↦ h5Fun st r (c, i) * h5Fun st s (c, i))
  have htop_pos : 0 < μG.real {(⊤ : SimpleGraph (Fin 2 × Fin 2))} := by
    rw [show (⊤ : SimpleGraph (Fin 2 × Fin 2)) = maskGraph 63 from
        by ext u v; exact (by decide : ∀ x y : Fin 2 × Fin 2, x ≠ y ↔ bAdj 63 x y = true) u v,
      ssbmSimple_singleton_mask, show bWeight 63 = 81 by decide]; norm_num
  have hconn : (⊤ : SimpleGraph (Fin 2 × Fin 2)).Connected :=
    ⟨fun u v ↦ if huv : u = v then huv ▸ Reachable.refl _ else Adj.reachable huv⟩
  have hmean c i r : ∫ ω, H ω r (c, i) ∂P = if r = 0 then (if c = 0 then 2 else -2) else 0 := by
    change ∫ ω, h5Fun ω.2 r (c, i) ∂P = _
    rw [show P = μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) from rfl,
      integral_snd_half μG (f := fun s ↦ h5Fun s r (c, i))]
    fin_cases r <;> fin_cases c <;>
      simp [h5Fun, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        rad_integral_eq_zero]
  have hSB : popSigmaB P H = Matrix.diagonal ![4, 0] := by
    rw [popSigmaB_eq_vecMulVec]; ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, popClassMean_apply, hmean]
    norm_num
  have hSW : popSigmaW P H = Matrix.diagonal ![2, 1 / 2] := by
    have hmul4 u : ∫ st, (2 * rad st u) * (2 * rad st u)
        ∂(bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) = 4 := by
      simp_rw [show ∀ st, (2 * rad st u) * (2 * rad st u) = 4 * (rad st u * rad st u)
        from fun _ ↦ by ring, integral_const_mul, rad_mul_integral_eq]; norm_num
    have hcov c i r s : popCovMat P (fun ω ↦ hCol (H ω) c i) r s =
        if r = s then (if r = 0 then (if c = 0 then 4 else 0) else (if c = 0 then 0 else 1))
        else 0 := by
      rw [popCovMat_apply]; simp only [hCol_apply, popMeanVec_apply, hmean]
      rw [show P = μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit) from rfl,
        show (∫ ω, (H ω r (c, i) - (if r = 0 then (if c = 0 then 2 else -2) else 0)) *
          (H ω s (c, i) - (if s = 0 then (if c = 0 then 2 else -2) else 0))
            ∂(μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit))) =
          ∫ ω, (h5Fun ω.2 r (c, i) - (if r = 0 then (if c = 0 then 2 else -2) else 0)) *
            (h5Fun ω.2 s (c, i) - (if s = 0 then (if c = 0 then 2 else -2) else 0))
              ∂(μG.prod (bernoulliHomMeasure (Fin 2 × Fin 2) halfUnit)) from rfl,
        integral_snd_half μG (f := fun st ↦
          (h5Fun st r (c, i) - (if r = 0 then (if c = 0 then 2 else -2) else 0)) *
            (h5Fun st s (c, i) - (if s = 0 then (if c = 0 then 2 else -2) else 0)))]
      fin_cases r <;> fin_cases s <;> fin_cases c <;>
        simp [h5Fun, rad_mul_integral_eq, hmul4]
    rw [popSigmaW_def]; ext r s; fin_cases r <;> fin_cases s <;>
      simp only [Matrix.smul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.diagonal_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul, hcov, Nat.cast_mul, Nat.cast_ofNat] <;>
      norm_num
  have hSB_ne : popSigmaB P H ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; rw [hSB] at this; norm_num at this
  have hSW_ne : popSigmaW P H ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; rw [hSW] at this; norm_num at this
  have hXSB_ne :
      popSigmaB P (fun ω ↦ meanFieldLayerFeature (p9_10 : ℝ) (q1_100 : ℝ) W1 W2 (H ω)) ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    rw [meanFieldLayer_sigmaB_eq P (by decide) hpq.ne' W1 W2 hInt1, hSB] at h00
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      smul_eq_mul, layerBeta1_def, Matrix.zero_apply] at h00
    norm_num [p9_10, q1_100, W1, W2] at h00
  have hXSW_ne :
      popSigmaW P (fun ω ↦ meanFieldLayerFeature (p9_10 : ℝ) (q1_100 : ℝ) W1 W2 (H ω)) ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    rw [meanFieldLayer_sigmaW_eq P (by decide) hpq.ne' W1 W2 hIndep hMeas hInt1 hInt2, hSW] at h00
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      smul_eq_mul, layerBeta2_def, layerBeta3_def, Matrix.zero_apply] at h00
    norm_num [p9_10, q1_100, W1, W2] at h00
  refine ⟨p9_10, q1_100, _, _, hpq, ⊤, _, _, P, inferInstance, W1, W2, H, hIndep, hMeas, hInt1,
    hInt2, hreg, hpa, hqb, htop_pos, hconn, ?_, hSB_ne, hSW_ne, hXSB_ne, hXSW_ne,
    sound_meanFieldLayer_evolution P (by decide) hpq W1 W2 hIndep hMeas hInt1 hInt2⟩
  intro v; rw [SimpleGraph.degree_pos_iff_exists_adj]
  exact ⟨(v.1 + 1, v.2), by simp [Prod.ext_iff]⟩

end Papers.arxiv_2307_01951
