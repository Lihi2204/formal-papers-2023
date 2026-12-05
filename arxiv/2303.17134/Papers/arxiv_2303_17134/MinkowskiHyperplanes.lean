module

public import PaperLib.Analysis.Convex.TakagiFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Minkowski's Linear Forms Theorem and Hyperplane Thickening Estimates

This module develops the Diophantine geometry and Lebesgue measure prerequisites for simultaneous
Diophantine approximation and systems of linear forms: helper characterizations for
`Real.distToInt`, Minkowski's theorem for systems of linear forms (with a sharpness
counterexample when a target radius exceeds `1`), affine hyperplanes and their `L^∞`-thickenings,
Fubini volume upper and lower bounds for ball-strip and ball-thickening intersections, integer
strip counting estimates, and the unit-cube measure bound for linear forms close to integers.

## Main declarations

- `Papers.arxiv_2303_17134.distToInt_le_abs_sub_int`,
  `Papers.arxiv_2303_17134.distToInt_lt_iff`,
  `Papers.arxiv_2303_17134.distToInt_le_iff`: integer-approximation characterizations for
  `Real.distToInt`.
- `Papers.arxiv_2303_17134.exists_ne_zero_int_linear_forms_lt`: Minkowski's theorem for systems
  of linear forms, proved via
  `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`.
- `Papers.arxiv_2303_17134.exists_counterexample_minkowski_of_gt_one`: sharpness counterexample
  showing that dropping `ρ i ≤ 1` allows systems with no nonzero integer solution `q`.
- `Papers.arxiv_2303_17134.affineHyperplane`: the affine hyperplane
  `{a | ∑ k, a k * (q k : ℝ) = (p : ℝ)}` with `affineHyperplane_def` and
  `mem_affineHyperplane_iff`.
- `Papers.arxiv_2303_17134.intVecNorm`: the `L^∞` norm of an integer vector `q : Fin h → ℤ`,
  with `intVecNorm_def`, `intVecNorm_nonneg`, `intVecNorm_pos_iff`, and `exists_abs_eq_intVecNorm`.
- `Papers.arxiv_2303_17134.abs_dot_sub_lt_of_mem_thickening_affineHyperplane` and
  `Papers.arxiv_2303_17134.mem_thickening_affineHyperplane_of_abs_dot_sub_lt`: two-sided
  inclusions between metric thickenings of affine hyperplanes and linear-form strips.
- `Papers.arxiv_2303_17134.volume_ball_inter_strip_le`,
  `Papers.arxiv_2303_17134.volume_ball_inter_thickening_affineHyperplane_le`, and
  `Papers.arxiv_2303_17134.le_volume_ball_inter_thickening_affineHyperplane`: Fubini volume
  upper and lower bounds for intersections of `L^∞` balls with hyperplane strips and thickenings.
- `Papers.arxiv_2303_17134.exists_finset_int_covering_ball_strip`: counting bound for integers
  `p` whose linear-form strip intersects a given ball.
- `Papers.arxiv_2303_17134.volume_unitCube_inter_distToInt_dot_le`: Lebesgue measure bound
  `2 * δ` on the subset of `[0, 1]^h` where `Real.distToInt (∑ k, a k * q k) < δ`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Minkowski's linear forms theorem used in Sections 1, 5, and 6.
  - Affine hyperplane `(h - 1) / h`-scaling property (Section 2, Example 2) and ball-strip volume
    and counting estimates (Lemma 6.2 ).
  - Unit-cube strip measure estimate for Borel–Cantelli convergence parts of Sections 5 and 6.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Module Real Set
open scoped Topology

/-! ### Distance to the nearest integer -/

section DistToInt

/-- `Real.distToInt x` is bounded above by the distance from `x` to any integer `p`. -/
theorem distToInt_le_abs_sub_int (x : ℝ) (p : ℤ) : distToInt x ≤ |x - p| := by
  rw [distToInt_def]
  exact round_le x p

/-- `Real.distToInt x < ε` iff some integer `p` lies within strict distance `ε` of `x`. -/
theorem distToInt_lt_iff {x ε : ℝ} : distToInt x < ε ↔ ∃ p : ℤ, |x - p| < ε := by
  refine ⟨fun h ↦ ⟨round x, by rwa [← distToInt_def]⟩, ?_⟩
  rintro ⟨p, hp⟩
  exact (distToInt_le_abs_sub_int x p).trans_lt hp

/-- `Real.distToInt x ≤ ε` iff some integer `p` lies within distance `ε` of `x`. -/
theorem distToInt_le_iff {x ε : ℝ} : distToInt x ≤ ε ↔ ∃ p : ℤ, |x - p| ≤ ε := by
  refine ⟨fun h ↦ ⟨round x, by rwa [← distToInt_def]⟩, ?_⟩
  rintro ⟨p, hp⟩
  exact (distToInt_le_abs_sub_int x p).trans hp

end DistToInt

/-! ### Minkowski's theorem for systems of linear forms -/

section MinkowskiLinearForms

/-- Volume preservation of the shear `(x, y) ↦ (x, y - A x)` on `(Fin h ⊕ Fin d) → ℝ`. -/
private theorem volume_preimage_shear {d h : ℕ} (A : Fin d → Fin h → ℝ)
    (s : Set ((Fin h ⊕ Fin d) → ℝ)) (hs : MeasurableSet s) :
    volume {v : (Fin h ⊕ Fin d) → ℝ |
      (fun j ↦ match j with
        | Sum.inl k => v (Sum.inl k)
        | Sum.inr i => v (Sum.inr i) - ∑ k, A i k * v (Sum.inl k)) ∈ s} = volume s := by
  let e : ((Fin h ⊕ Fin d) → ℝ) ≃ᵐ (Fin h → ℝ) × (Fin d → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin h ⊕ Fin d ↦ ℝ)
  let s' : Set ((Fin h → ℝ) × (Fin d → ℝ)) := e.symm ⁻¹' s
  have hs' : MeasurableSet s' := e.symm.measurable hs
  let φ : (Fin h → ℝ) × (Fin d → ℝ) → (Fin h → ℝ) × (Fin d → ℝ) :=
    fun p ↦ (p.1, fun i ↦ p.2 i - ∑ k, A i k * p.1 k)
  have hφ_meas : Measurable φ := by
    have hcont : Continuous φ := by fun_prop
    exact hcont.measurable
  have hpre : {v : (Fin h ⊕ Fin d) → ℝ |
      (fun j ↦ match j with
        | Sum.inl k => v (Sum.inl k)
        | Sum.inr i => v (Sum.inr i) - ∑ k, A i k * v (Sum.inl k)) ∈ s} =
      e ⁻¹' (φ ⁻¹' s') := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, s', φ, e]
    refine iff_of_eq (congrArg (· ∈ s) ?_)
    ext j
    cases j <;> rfl
  rw [hpre, he.measure_preimage (hφ_meas hs').nullMeasurableSet]
  have hvol_s' : volume s' = volume s := by
    simpa [s'] using he.symm.measure_preimage hs.nullMeasurableSet
  rw [← hvol_s']
  change (volume.prod volume) (φ ⁻¹' s') = (volume.prod volume) s'
  rw [Measure.prod_apply (hφ_meas hs'), Measure.prod_apply hs']
  refine lintegral_congr fun x ↦ ?_
  let shift : Fin d → ℝ := fun i ↦ -(∑ k, A i k * x k)
  have hslice : Prod.mk x ⁻¹' (φ ⁻¹' s') =
      (fun y : Fin d → ℝ ↦ y + shift) ⁻¹' (Prod.mk x ⁻¹' s') := by
    ext y
    have hfun : (fun i ↦ y i - ∑ k, A i k * x k) = y + shift := funext fun i ↦ sub_eq_add_neg _ _
    simp only [Set.mem_preimage, φ, hfun]
  rw [hslice, measure_preimage_add_right]

/-- **Minkowski's Theorem for Systems of Linear Forms.**
Given `d, h ≥ 1`, a `d × h` real matrix `A`, target radii `0 < ρ i ≤ 1`, and integer bounds
`0 < Q k` with `1 ≤ (∏ i, ρ i) * (∏ k, Q k)`, there exist integer vectors `q : Fin h → ℤ`
(`q ≠ 0`) and `p : Fin d → ℤ` such that `|∑ k, A i k * q k - p i| < ρ i` for all `i` and
`|q k| ≤ Q k` for all `k`. -/
theorem exists_ne_zero_int_linear_forms_lt {d h : ℕ} (hd : 0 < d) (hh : 0 < h)
    (A : Fin d → Fin h → ℝ) (ρ : Fin d → ℝ) (Q : Fin h → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    (hQ_pos : ∀ k, 0 < Q k)
    (hprod : 1 ≤ (∏ i, ρ i) * (∏ k, Q k)) :
    ∃ (q : Fin h → ℤ) (p : Fin d → ℤ),
      q ≠ 0 ∧
      (∀ i, |∑ k, A i k * (q k : ℝ) - (p i : ℝ)| < ρ i) ∧
      (∀ k, |(q k : ℝ)| ≤ Q k) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let _ : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let M : Fin h → ℝ := fun k ↦ (⌊Q k⌋₊ + 1 : ℝ)
  have hM_gt : ∀ k, Q k < M k := fun k ↦ Nat.lt_floor_add_one (Q k)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ (hQ_pos k).trans (hM_gt k)
  let bound : Fin h ⊕ Fin d → ℝ := Sum.elim M ρ
  have hbound_pos : ∀ j, 0 < bound j := fun j ↦ by
    cases j with
    | inl k => exact hM_pos k
    | inr i => exact hρ_pos i
  let B : Set ((Fin h ⊕ Fin d) → ℝ) :=
    Set.univ.pi fun j ↦ Set.Ioo (-bound j) (bound j)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let shear : ((Fin h ⊕ Fin d) → ℝ) → ((Fin h ⊕ Fin d) → ℝ) := fun v j ↦
    match j with
    | Sum.inl k => v (Sum.inl k)
    | Sum.inr i => v (Sum.inr i) - ∑ k, A i k * v (Sum.inl k)
  let S : Set ((Fin h ⊕ Fin d) → ℝ) := shear ⁻¹' B
  have hS_symm : ∀ v ∈ S, -v ∈ S := fun v hv j _ ↦ by
    have hvj := hv j (Set.mem_univ j)
    cases j with
    | inl k =>
      simp only [shear, Pi.neg_apply, Set.mem_Ioo] at hvj ⊢; exact ⟨by linarith, by linarith⟩
    | inr i =>
      simp only [shear, Pi.neg_apply, Set.mem_Ioo, mul_neg, Finset.sum_neg_distrib] at hvj ⊢
      exact ⟨by linarith, by linarith⟩
  have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab j _ ↦ by
    have huj := hu j (Set.mem_univ j)
    have hvj := hv j (Set.mem_univ j)
    cases j with
    | inl k =>
      simp only [shear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at huj hvj ⊢
      rcases eq_or_lt_of_le ha with rfl | _
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hvj
      · exact ⟨by nlinarith, by nlinarith⟩
    | inr i =>
      simp only [shear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at huj hvj ⊢
      have hlin : (a * u (Sum.inr i) + b * v (Sum.inr i)) -
            ∑ k, A i k * (a * u (Sum.inl k) + b * v (Sum.inl k)) =
          a * (u (Sum.inr i) - ∑ k, A i k * u (Sum.inl k)) +
            b * (v (Sum.inr i) - ∑ k, A i k * v (Sum.inl k)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (A i _) a,
          mul_comm (A i _) b, mul_assoc, ← Finset.mul_sum]; ring
      rw [hlin]
      rcases eq_or_lt_of_le ha with rfl | _
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hvj
      · exact ⟨by nlinarith, by nlinarith⟩
  have hvol_S : volume S = volume B := volume_preimage_shear A B hB_meas
  have hvol_B : volume B =
      ENNReal.ofReal ((2 : ℝ) ^ (h + d) * ((∏ k, M k) * (∏ i, ρ i))) := by
    rw [Real.volume_pi_Ioo]
    have hprod_eq : (∏ j : Fin h ⊕ Fin d, ENNReal.ofReal (bound j - -bound j)) =
        ENNReal.ofReal (∏ j : Fin h ⊕ Fin d, (2 * bound j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by linarith [hbound_pos j])]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring_nf
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.prod_sum_type]
    rfl
  have hprod_lt : (1 : ℝ) < (∏ k, M k) * (∏ i, ρ i) := by
    have hMQ : (∏ k, Q k) < ∏ k, M k := by
      let k₀ : Fin h := ⟨0, hh⟩
      have h0 : ∏ k ∈ Finset.univ.erase k₀, Q k ≤ ∏ k ∈ Finset.univ.erase k₀, M k :=
        Finset.prod_le_prod₀ (fun k _ ↦ (hQ_pos k).le) (fun k _ ↦ (hM_gt k).le)
      have hprod_pos : 0 < ∏ k ∈ Finset.univ.erase k₀, M k :=
        Finset.prod_pos fun k _ ↦ hM_pos k
      rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ k₀)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hM_gt k₀) h0 (hQ_pos k₀).le hprod_pos
    have hρprod_pos : 0 < ∏ i, ρ i := Finset.prod_pos fun i _ ↦ hρ_pos i
    have hmul := mul_lt_mul_of_pos_right hMQ hρprod_pos
    linarith [mul_comm (∏ i, ρ i) (∏ k, Q k)]
  set b := Pi.basisFun ℝ (Fin h ⊕ Fin d)
  have _ : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hmeas_lt : volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ ((Fin h ⊕ Fin d) → ℝ) < volume S := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hfund_one : (∏ _ : Fin h ⊕ Fin d, ENNReal.ofReal ((1 : ℝ) - 0)) = 1 := by simp
    rw [hfund_one, one_mul, hvol_S, hvol_B]
    have h2pow : (2 : ENNReal) ^ (h + d) = ENNReal.ofReal ((2 : ℝ) ^ (h + d)) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2pow]
    refine ENNReal.ofReal_lt_ofReal_iff (mul_pos (pow_pos zero_lt_two _) ?_) |>.mpr ?_
    · exact mul_pos (Finset.prod_pos fun k _ ↦ hM_pos k) (Finset.prod_pos fun i _ ↦ hρ_pos i)
    · nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) (h + d)]
  obtain ⟨⟨v, hv⟩, hv0, hvS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hS_symm hS_conv hmeas_lt
  choose z hz using fun j ↦ by simpa [b] using (b.mem_span_iff_repr_mem ℤ v).1 hv j
  have hvz : v = fun j ↦ (z j : ℝ) := funext fun j ↦ (hz j).symm
  have hvS' : (fun j ↦ (z j : ℝ)) ∈ S := hvz ▸ hvS
  let q : Fin h → ℤ := fun k ↦ z (Sum.inl k)
  let p : Fin d → ℤ := fun i ↦ z (Sum.inr i)
  have hq_le : ∀ k, |(q k : ℝ)| ≤ Q k := by
    intro k
    have hvk := hvS' (Sum.inl k) (Set.mem_univ _)
    simp only [shear, bound, Sum.elim_inl, Set.mem_Ioo] at hvk
    have habs : |(q k : ℝ)| < (⌊Q k⌋₊ + 1 : ℝ) := abs_lt.mpr hvk
    have habs_int : |q k| < (⌊Q k⌋₊ : ℤ) + 1 := by exact_mod_cast habs
    have hle_real : |(q k : ℝ)| ≤ (⌊Q k⌋₊ : ℝ) := by
      exact_mod_cast Int.lt_add_one_iff.mp habs_int
    exact hle_real.trans (Nat.floor_le (hQ_pos k).le)
  have hlin_lt : ∀ i, |∑ k, A i k * (q k : ℝ) - (p i : ℝ)| < ρ i := by
    intro i
    have hvi := hvS' (Sum.inr i) (Set.mem_univ _)
    simp only [shear, bound, Sum.elim_inr, Set.mem_Ioo] at hvi
    rw [abs_sub_comm]
    exact abs_lt.mpr hvi
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hp0 : p = 0 := by
      ext i
      have hi := hlin_lt i
      simp only [hq0, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
        zero_sub, abs_neg] at hi
      have hp_int : |p i| < 1 := by exact_mod_cast hi.trans_le (hρ_le i)
      have hge0 : 0 ≤ |p i| := abs_nonneg (p i)
      exact abs_eq_zero.mp (by omega)
    apply hv0
    refine Subtype.ext (funext fun j ↦ ?_)
    change v j = 0
    rw [hvz]
    cases j with
    | inl k =>
      change ((z (Sum.inl k) : ℤ) : ℝ) = 0
      simp [show z (Sum.inl k) = 0 from congrFun hq0 k]
    | inr i =>
      change ((z (Sum.inr i) : ℤ) : ℝ) = 0
      simp [show z (Sum.inr i) = 0 from congrFun hp0 i]
  exact ⟨q, p, hq_ne, hlin_lt, hq_le⟩

/-- Sharpness counterexample for `exists_ne_zero_int_linear_forms_lt`: without the assumption
`ρ i ≤ 1`, there exist `A : Fin 2 → Fin 1 → ℝ`, `ρ = ![100, 1 / 100]`, and `Q = ![1]`
satisfying `0 < ρ i`, `0 < Q k`, and `1 ≤ (∏ i, ρ i) * (∏ k, Q k)`, yet having no nonzero
integer `q : Fin 1 → ℤ` with `|q 0| ≤ Q 0` and `distToInt (A i 0 * q 0) < ρ i`. -/
theorem exists_counterexample_minkowski_of_gt_one :
    ∃ (A : Fin 2 → Fin 1 → ℝ) (ρ : Fin 2 → ℝ) (Q : Fin 1 → ℝ),
      (∀ i, 0 < ρ i) ∧ (∀ k, 0 < Q k) ∧ (1 ≤ (∏ i, ρ i) * (∏ k, Q k)) ∧
      ¬ ∃ (q : Fin 1 → ℤ) (p : Fin 2 → ℤ),
        q ≠ 0 ∧
        (∀ i, |∑ k, A i k * (q k : ℝ) - (p i : ℝ)| < ρ i) ∧
        (∀ k, |(q k : ℝ)| ≤ Q k) := by
  let A : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else (1 : ℝ) / 2
  let ρ : Fin 2 → ℝ := ![100, 1 / 100]
  let Q : Fin 1 → ℝ := ![1]
  refine ⟨A, ρ, Q, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [ρ]
  · intro k; fin_cases k; norm_num [Q]
  · norm_num [Fin.prod_univ_two, Fin.prod_univ_one, ρ, Q]
  · rintro ⟨q, p, hq0, hlin, hQ⟩
    have hq_le : |(q 0 : ℝ)| ≤ 1 := by simpa [Q] using hQ 0
    have hq_int : |q 0| ≤ 1 := by exact_mod_cast hq_le
    have hq_bounds := abs_le.mp hq_int
    have hq_ne : q 0 ≠ 0 := by
      intro h0
      exact hq0 (funext fun k ↦ by fin_cases k; exact h0)
    have hq_pm : q 0 = 1 ∨ q 0 = -1 := by omega
    have h1 := hlin 1
    simp only [Fin.sum_univ_one, A, ρ, Fin.isValue, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rcases hq_pm with hq1 | hq1
    · rw [hq1, Int.cast_one, mul_one] at h1
      have hdist : distToInt ((1 : ℝ) / 2) < 1 / 100 := distToInt_lt_iff.mpr ⟨p 1, h1⟩
      have hhalf : distToInt ((1 : ℝ) / 2) = 1 / 2 := by
        rw [distToInt_def, one_div, round_two_inv]; norm_num
      linarith
    · rw [hq1, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h1
      have hdist : distToInt (-(1 : ℝ) / 2) < 1 / 100 := by
        rw [neg_div]; exact distToInt_lt_iff.mpr ⟨p 1, h1⟩
      have hhalf : distToInt (-(1 : ℝ) / 2) = 1 / 2 := by
        rw [neg_div, distToInt_neg, distToInt_def, one_div, round_two_inv]; norm_num
      linarith

end MinkowskiLinearForms

/-! ### Affine hyperplanes, norms, and `L^∞` thickenings -/

section AffineHyperplanes

/-- The affine hyperplane `{a : Fin h → ℝ | ∑ k, a k * (q k : ℝ) = (p : ℝ)}`. -/
def affineHyperplane {h : ℕ} (q : Fin h → ℤ) (p : ℤ) : Set (Fin h → ℝ) :=
  {a | ∑ k, a k * (q k : ℝ) = (p : ℝ)}

/-- Unfolding lemma for `affineHyperplane`. -/
theorem affineHyperplane_def {h : ℕ} (q : Fin h → ℤ) (p : ℤ) :
    affineHyperplane q p = {a | ∑ k, a k * (q k : ℝ) = (p : ℝ)} := rfl

/-- Membership characterization for `affineHyperplane`. -/
@[simp, grind =]
theorem mem_affineHyperplane_iff {h : ℕ} {q : Fin h → ℤ} {p : ℤ} {a : Fin h → ℝ} :
    a ∈ affineHyperplane q p ↔ ∑ k, a k * (q k : ℝ) = (p : ℝ) := Iff.rfl

/-- The `L^∞` norm of an integer vector `q : Fin h → ℤ`, defined as `‖fun k ↦ (q k : ℝ)‖`. -/
noncomputable def intVecNorm {h : ℕ} (q : Fin h → ℤ) : ℝ :=
  ‖(fun k ↦ (q k : ℝ))‖

/-- Unfolding lemma for `intVecNorm`. -/
theorem intVecNorm_def {h : ℕ} (q : Fin h → ℤ) :
    intVecNorm q = ‖(fun k ↦ (q k : ℝ))‖ := rfl

/-- `intVecNorm q` is always nonnegative. -/
theorem intVecNorm_nonneg {h : ℕ} (q : Fin h → ℤ) : 0 ≤ intVecNorm q :=
  norm_nonneg _

/-- Each coordinate of `q` has absolute value at most `intVecNorm q`. -/
theorem abs_coord_le_intVecNorm {h : ℕ} (q : Fin h → ℤ) (k : Fin h) :
    |(q k : ℝ)| ≤ intVecNorm q :=
  norm_le_pi_norm (fun j ↦ (q j : ℝ)) k

/-- `intVecNorm q` is strictly positive if and only if `q ≠ 0`. -/
@[simp, grind =]
theorem intVecNorm_pos_iff {h : ℕ} {q : Fin h → ℤ} :
    0 < intVecNorm q ↔ q ≠ 0 := by
  rw [intVecNorm_def, norm_pos_iff, ne_eq, ne_eq]
  refine not_congr ⟨fun h0 ↦ funext fun k ↦ ?_, fun h0 ↦ funext fun k ↦ ?_⟩
  · have hk : (q k : ℝ) = 0 := congrFun h0 k
    exact_mod_cast hk
  · simp [h0]

/-- Every nonzero integer vector `q : Fin h → ℤ` attains its `L^∞` norm at some coordinate `k₀`. -/
theorem exists_abs_eq_intVecNorm {h : ℕ} {q : Fin h → ℤ} (hq : q ≠ 0) :
    ∃ k₀ : Fin h, |(q k₀ : ℝ)| = intVecNorm q := by
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    apply hq
    ext k
    exact (Finset.notMem_empty k (h_empty ▸ Finset.mem_univ k)).elim
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun k : Fin h ↦ ‖(q k : ℝ)‖₊)
  refine ⟨k₀, ?_⟩
  rw [intVecNorm_def, Pi.norm_def, hk₀]
  exact rfl

/-- Any point in the `r`-thickening of `affineHyperplane q p` satisfies the linear-form bound
`|∑ k, a k * q k - p| < h * intVecNorm q * r`. -/
theorem abs_dot_sub_lt_of_mem_thickening_affineHyperplane {h : ℕ} {q : Fin h → ℤ} {p : ℤ}
    {a : Fin h → ℝ} {r : ℝ} (hr : 0 < r) (hq : q ≠ 0)
    (ha : a ∈ Metric.thickening r (affineHyperplane q p)) :
    |∑ k, a k * (q k : ℝ) - (p : ℝ)| < (h : ℝ) * intVecNorm q * r := by
  obtain ⟨b, hb, hab⟩ := Metric.mem_thickening_iff.mp ha
  rw [mem_affineHyperplane_iff] at hb
  have hdiff : ∑ k, a k * (q k : ℝ) - (p : ℝ) = ∑ k, (a k - b k) * (q k : ℝ) := by
    rw [← hb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  have hdist_le : ∀ k, |a k - b k| < r := fun k ↦
    (Real.dist_eq (a k) (b k) ▸ dist_le_pi_dist a b k).trans_lt hab
  calc |∑ k, (a k - b k) * (q k : ℝ)|
      ≤ ∑ k, |(a k - b k) * (q k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |a k - b k| * |(q k : ℝ)| := by simp_rw [abs_mul]
    _ < ∑ _k : Fin h, r * intVecNorm q := by
        obtain ⟨k₀, hk₀⟩ := exists_abs_eq_intVecNorm hq
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
        · exact mul_le_mul (hdist_le k).le (abs_coord_le_intVecNorm q k)
            (abs_nonneg _) hr.le
        · rw [hk₀]
          exact mul_lt_mul_of_pos_right (hdist_le k₀) (intVecNorm_pos_iff.mpr hq)
    _ = (h : ℝ) * intVecNorm q * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Any point satisfying `|∑ k, a k * q k - p| < intVecNorm q * r` belongs to the `r`-thickening
of `affineHyperplane q p`. -/
theorem mem_thickening_affineHyperplane_of_abs_dot_sub_lt {h : ℕ} {q : Fin h → ℤ} {p : ℤ}
    {a : Fin h → ℝ} {r : ℝ} (hr : 0 < r) (hq : q ≠ 0)
    (ha : |∑ k, a k * (q k : ℝ) - (p : ℝ)| < intVecNorm q * r) :
    a ∈ Metric.thickening r (affineHyperplane q p) := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_abs_eq_intVecNorm hq
  have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq
  have hqk₀_ne : (q k₀ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hk₀
    linarith
  let t : ℝ := (∑ k, a k * (q k : ℝ) - (p : ℝ)) / (q k₀ : ℝ)
  let b : Fin h → ℝ := Function.update a k₀ (a k₀ - t)
  rw [Metric.mem_thickening_iff]
  refine ⟨b, ?_, ?_⟩
  · rw [mem_affineHyperplane_iff]
    have hsum : ∑ k, b k * (q k : ℝ) = (∑ k, a k * (q k : ℝ)) - t * (q k₀ : ℝ) := by
      have hterm : ∀ k, b k * (q k : ℝ) =
          a k * (q k : ℝ) - if k = k₀ then t * (q k₀ : ℝ) else 0 := fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [b, sub_mul]
        · simp [b, hk]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k₀]
      simp
    rw [hsum, div_mul_cancel₀ _ hqk₀_ne]
    ring
  · rw [dist_pi_lt_iff hr]
    intro k
    by_cases hk : k = k₀
    · subst hk
      rw [Real.dist_eq]
      simp only [b, Function.update_self, sub_sub_cancel, t, abs_div, hk₀]
      exact (div_lt_iff₀ hnorm_pos).mpr (by linarith)
    · simp [b, hk, hr]

end AffineHyperplanes

/-! ### Fubini volume bounds and strip counting -/

section HyperplaneVolume

/-- Upper bound on the Lebesgue measure of the intersection of an `L^∞` ball with a linear-form
strip `{a | |∑ k, a k * q k - p| < δ}`. -/
theorem volume_ball_inter_strip_le {h : ℕ} (hh : 0 < h) {q : Fin h → ℤ} (hq : q ≠ 0)
    (p : ℤ) (x : Fin h → ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    volume (Metric.ball x r ∩ {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p : ℝ)| < δ}) ≤
      ENNReal.ofReal ((2 * r) ^ (h - 1) * (2 * δ / intVecNorm q)) := by
  cases h with
  | zero => exact (lt_irrefl 0 hh).elim
  | succ m =>
    obtain ⟨k₀, hk₀⟩ := exists_abs_eq_intVecNorm hq
    have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq
    have hqk₀_ne : (q k₀ : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hk₀; linarith
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
    let E : Set (Fin (m + 1) → ℝ) :=
      Metric.ball x r ∩ {a | |∑ k, a k * (q k : ℝ) - (p : ℝ)| < δ}
    have hE_meas : MeasurableSet E := Metric.isOpen_ball.measurableSet.inter <|
      (isOpen_Iio.preimage (by fun_prop : Continuous fun a : Fin (m + 1) → ℝ ↦
        |∑ k, a k * (q k : ℝ) - (p : ℝ)|)).measurableSet
    have hvol_E : volume E = (volume.prod volume) (e.symm ⁻¹' E) :=
      (he.symm.measure_preimage hE_meas.nullMeasurableSet).symm
    rw [hvol_E, Measure.prod_apply_symm (e.symm.measurable hE_meas)]
    let x' : Fin m → ℝ := fun j ↦ x (k₀.succAbove j)
    let box' : Set (Fin m → ℝ) := Metric.ball x' r
    have hslice_le : ∀ y : Fin m → ℝ,
        volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' E} ≤
          Set.indicator box' (fun _ ↦ ENNReal.ofReal (2 * δ / intVecNorm q)) y := by
      intro y
      by_cases hy : y ∈ box'
      · rw [Set.indicator_of_mem hy]
        let c : ℝ := (∑ j : Fin m, y j * (q (k₀.succAbove j) : ℝ)) - (p : ℝ)
        let center : ℝ := -c / (q k₀ : ℝ)
        have hsub : {t : ℝ | (t, y) ∈ e.symm ⁻¹' E} ⊆ Metric.ball center (δ / intVecNorm q) := by
          intro t ht
          have hstrip : |∑ k, e.symm (t, y) k * (q k : ℝ) - (p : ℝ)| < δ := ht.2
          have hsum_split : ∑ k, e.symm (t, y) k * (q k : ℝ) =
              t * (q k₀ : ℝ) + ∑ j : Fin m, y j * (q (k₀.succAbove j) : ℝ) := by
            rw [Fin.sum_univ_succAbove _ k₀]
            congr 1; · simp [e]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [e]
          rw [hsum_split] at hstrip
          rw [Metric.mem_ball, Real.dist_eq,
            show t - center = (t * (q k₀ : ℝ) + c) / (q k₀ : ℝ) by
              simp only [center]; field_simp [hqk₀_ne]; ring,
            abs_div, hk₀]
          refine (div_lt_div_iff_of_pos_right hnorm_pos).mpr ?_
          simpa [c, add_sub_assoc] using hstrip
        calc volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' E}
            ≤ volume (Metric.ball center (δ / intVecNorm q)) := measure_mono hsub
          _ = ENNReal.ofReal (2 * δ / intVecNorm q) := by
              rw [Real.volume_ball, mul_div_assoc]
      · rw [Set.indicator_of_notMem hy]
        have hempty : {t : ℝ | (t, y) ∈ e.symm ⁻¹' E} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro ht; apply hy; rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro j
          simpa [e, x'] using (dist_pi_lt_iff hr).mp ht.1 (k₀.succAbove j)
        rw [hempty, measure_empty]
    calc ∫⁻ y, volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' E}
        ≤ ∫⁻ y, Set.indicator box' (fun _ ↦ ENNReal.ofReal (2 * δ / intVecNorm q)) y :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal (2 * δ / intVecNorm q) * volume box' := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
      _ = ENNReal.ofReal ((2 * r) ^ (m + 1 - 1) * (2 * δ / intVecNorm q)) := by
          rw [Real.volume_pi_ball x' hr, Fintype.card_fin,
            ← ENNReal.ofReal_mul (by positivity), mul_comm]; simp

/-- Upper bound on the Lebesgue measure of
`Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p)`, scaling like `r ^ (h - 1) * ε`. -/
theorem volume_ball_inter_thickening_affineHyperplane_le {h : ℕ} (hh : 0 < h)
    {q : Fin h → ℤ} (hq : q ≠ 0) (p : ℤ) (x : Fin h → ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    volume (Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p)) ≤
      ENNReal.ofReal ((2 * r) ^ (h - 1) * (2 * (h : ℝ) * ε)) := by
  have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let δ : ℝ := (h : ℝ) * intVecNorm q * ε
  have hδ : 0 < δ := mul_pos (mul_pos hh_pos hnorm_pos) hε
  have hsub : Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p) ⊆
      Metric.ball x r ∩ {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p : ℝ)| < δ} :=
    Set.inter_subset_inter_right _ fun _ ha ↦
      abs_dot_sub_lt_of_mem_thickening_affineHyperplane hε hq ha
  calc volume (Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p))
      ≤ volume (Metric.ball x r ∩ {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p : ℝ)| < δ}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal ((2 * r) ^ (h - 1) * (2 * δ / intVecNorm q)) :=
        volume_ball_inter_strip_le hh hq p x hr hδ
    _ = ENNReal.ofReal ((2 * r) ^ (h - 1) * (2 * (h : ℝ) * ε)) := by
        congr 2
        simp only [δ]
        field_simp [hnorm_pos.ne']

/-- Lower bound on the Lebesgue measure of
`Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p)` when `x ∈ affineHyperplane q p`
and `0 < ε < r`, yielding the `(h - 1) / h`-scaling property for affine hyperplanes in `ℝ^h`. -/
theorem le_volume_ball_inter_thickening_affineHyperplane {h : ℕ} (hh : 0 < h)
    {q : Fin h → ℤ} (hq : q ≠ 0) {p : ℤ} {x : Fin h → ℝ} (hx : x ∈ affineHyperplane q p)
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    ENNReal.ofReal ((r / (h : ℝ)) ^ (h - 1) * ε) ≤
      volume (Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p)) := by
  cases h with
  | zero => exact (lt_irrefl 0 hh).elim
  | succ m =>
    obtain ⟨k₀, hk₀⟩ := exists_abs_eq_intVecNorm hq
    have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq
    have hqk₀_ne : (q k₀ : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hk₀; linarith
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hr : 0 < r := hε.trans hεr
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
    have he_same : ∀ (t : ℝ) (y : Fin m → ℝ), e.symm (t, y) k₀ = t := fun t y ↦ by simp [e]
    have he_succ : ∀ (t : ℝ) (y : Fin m → ℝ) (j : Fin m),
        e.symm (t, y) (k₀.succAbove j) = y j := fun t y j ↦ by simp [e]
    let x' : Fin m → ℝ := fun j ↦ x (k₀.succAbove j)
    let r' : ℝ := r / (2 * (m + 1 : ℝ))
    have hr'_pos : 0 < r' := div_pos hr (by positivity)
    let t₀ : (Fin m → ℝ) → ℝ := fun y ↦
      x k₀ - (∑ j : Fin m, (y j - x (k₀.succAbove j)) * (q (k₀.succAbove j) : ℝ)) / (q k₀ : ℝ)
    let B₀ : Set (Fin m → ℝ) := Metric.ball x' r'
    let D : Set (ℝ × (Fin m → ℝ)) := {w | w.2 ∈ B₀ ∧ |w.1 - t₀ w.2| < ε / 2}
    have ht₀_cont : Continuous t₀ := by fun_prop
    have hD_meas : MeasurableSet D :=
      (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
        ((isOpen_Iio.preimage (by fun_prop : Continuous fun w : ℝ × (Fin m → ℝ) ↦
          |w.1 - t₀ w.2|)).measurableSet)
    have hD_sub : e.symm '' D ⊆ Metric.ball x r ∩ Metric.thickening ε (affineHyperplane q p) := by
      rintro _ ⟨⟨t, y⟩, ⟨hyB₀, ht_close⟩, rfl⟩
      have h_on_hyp : e.symm (t₀ y, y) ∈ affineHyperplane q p := by
        rw [mem_affineHyperplane_iff]
        have hx_sum : ∑ k, x k * (q k : ℝ) = (p : ℝ) := hx
        rw [Fin.sum_univ_succAbove _ k₀] at hx_sum ⊢
        simp_rw [he_same, he_succ]
        have hsum_diff : ∑ j : Fin m, (y j - x (k₀.succAbove j)) * (q (k₀.succAbove j) : ℝ) =
            (∑ j : Fin m, y j * (q (k₀.succAbove j) : ℝ)) -
              ∑ j : Fin m, x (k₀.succAbove j) * (q (k₀.succAbove j) : ℝ) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hsub : t₀ y * (q k₀ : ℝ) + ∑ j : Fin m, y j * (q (k₀.succAbove j) : ℝ) =
            x k₀ * (q k₀ : ℝ) + ∑ j : Fin m, x (k₀.succAbove j) * (q (k₀.succAbove j) : ℝ) := by
          simp only [t₀]; rw [sub_mul, div_mul_cancel₀ _ hqk₀_ne, hsum_diff]; ring
        linarith
      have hy_dist : ∀ j : Fin m, |y j - x (k₀.succAbove j)| < r' := fun j ↦ by
        simpa [x', Real.dist_eq] using (dist_pi_lt_iff hr'_pos).mp hyB₀ j
      have ht₀_dist : |t₀ y - x k₀| ≤ (m : ℝ) * r' := by
        have hdiff : t₀ y - x k₀ =
            -(∑ j : Fin m, (y j - x (k₀.succAbove j)) * (q (k₀.succAbove j) : ℝ)) /
              (q k₀ : ℝ) := by simp only [t₀]; ring
        rw [hdiff, abs_div, abs_neg, hk₀, div_le_iff₀ hnorm_pos]
        calc |∑ j : Fin m, (y j - x (k₀.succAbove j)) * (q (k₀.succAbove j) : ℝ)|
            ≤ ∑ j : Fin m, |y j - x (k₀.succAbove j)| * |(q (k₀.succAbove j) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs
                  (fun j ↦ (y j - x (k₀.succAbove j)) * (q (k₀.succAbove j) : ℝ)) Finset.univ
          _ ≤ ∑ _j : Fin m, r' * intVecNorm q := Finset.sum_le_sum fun j _ ↦
              mul_le_mul (hy_dist j).le (abs_coord_le_intVecNorm q _) (abs_nonneg _) hr'_pos.le
          _ = (m : ℝ) * r' * intVecNorm q := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hmr'_lt : (m : ℝ) * r' < r / 2 := by
        simp only [r']; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
      refine ⟨Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun k ↦ ?_),
          Metric.mem_thickening_iff.mpr
            ⟨e.symm (t₀ y, y), h_on_hyp, (dist_pi_lt_iff hε).mpr fun k ↦ ?_⟩⟩
      · refine Fin.succAboveCases k₀ ?_ (fun j ↦ ?_) k
        · rw [Real.dist_eq, he_same]
          have htri : |t - x k₀| ≤ |t - t₀ y| + |t₀ y - x k₀| := by
            simpa [sub_add_sub_cancel] using abs_add_le (t - t₀ y) (t₀ y - x k₀)
          linarith
        · rw [Real.dist_eq, he_succ]
          exact (hy_dist j).trans_le (div_le_self hr.le (by linarith))
      · refine Fin.succAboveCases k₀ ?_ (fun j ↦ ?_) k
        · rw [Real.dist_eq, he_same, he_same]; linarith
        · rw [Real.dist_eq, he_succ, he_succ, sub_self, abs_zero]; exact hε
    have hvol_D : (volume.prod volume) D = ENNReal.ofReal ((r / (m + 1 : ℝ)) ^ m * ε) := by
      rw [Measure.prod_apply_symm hD_meas]
      have hslice : ∀ y : Fin m → ℝ,
          volume ((fun t : ℝ ↦ (t, y)) ⁻¹' D) = Set.indicator B₀ (fun _ ↦ ENNReal.ofReal ε) y := by
        intro y
        by_cases hy : y ∈ B₀
        · rw [Set.indicator_of_mem hy]
          have hset : (fun t : ℝ ↦ (t, y)) ⁻¹' D = Metric.ball (t₀ y) (ε / 2) := by
            ext t; simp [D, hy, Metric.mem_ball, Real.dist_eq]
          rw [hset, Real.volume_ball]; congr 1; ring
        · rw [Set.indicator_of_notMem hy]
          have hempty : (fun t : ℝ ↦ (t, y)) ⁻¹' D = ∅ := by
            ext t; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            exact fun h ↦ hy h.1
          rw [hempty, measure_empty]
      have hint : ∫⁻ y, volume ((fun t : ℝ ↦ (t, y)) ⁻¹' D) =
          ∫⁻ y, Set.indicator B₀ (fun _ ↦ ENNReal.ofReal ε) y := lintegral_congr hslice
      rw [hint, lintegral_indicator (Metric.isOpen_ball (x := x') (ε := r')).measurableSet,
        setLIntegral_const, Real.volume_pi_ball x' hr'_pos, Fintype.card_fin,
        ← ENNReal.ofReal_mul hε.le, mul_comm]
      congr 2
      have h2r' : 2 * r' = r / (m + 1 : ℝ) := by simp only [r']; field_simp [hm1_pos.ne']
      rw [h2r']
    have hvol_img : volume (e.symm '' D) = (volume.prod volume) D := by
      have himg : e.symm '' D = e ⁻¹' D := e.symm.toEquiv.image_eq_preimage_symm D
      rw [himg]; exact he.measure_preimage hD_meas.nullMeasurableSet
    have hexp : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by norm_cast
    rw [hexp, Nat.add_sub_cancel, ← hvol_D, ← hvol_img]; exact measure_mono hD_sub

/-- Counting lemma: the integers `p : ℤ` for which the strip `{a | |∑ k, a k * q k - p| < δ}`
meets `Metric.ball x r` lie in a finite set of cardinality at most
`2 * (h * r * intVecNorm q + δ) + 3`. -/
theorem exists_finset_int_covering_ball_strip {h : ℕ} (x : Fin h → ℝ) {r : ℝ} (hr : 0 < r)
    {q : Fin h → ℤ} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset ℤ,
      (∀ p : ℤ,
        (Metric.ball x r ∩ {a : Fin h → ℝ | |∑ k, a k * (q k : ℝ) - (p : ℝ)| < δ}).Nonempty →
          p ∈ P) ∧
      (P.card : ℝ) ≤ 2 * ((h : ℝ) * r * intVecNorm q + δ) + 3 := by
  let c : ℝ := ∑ k, x k * (q k : ℝ)
  let R : ℝ := (h : ℝ) * r * intVecNorm q + δ
  have hR_pos : 0 < R := by
    have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq
    positivity
  let lo : ℤ := ⌊c - R⌋
  let hi : ℤ := ⌈c + R⌉
  refine ⟨Finset.Icc lo hi, ?_, ?_⟩
  · rintro p ⟨a, ha_ball, ha_strip⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at ha_ball
    have hdiff : |(∑ k, a k * (q k : ℝ)) - c| ≤ (h : ℝ) * r * intVecNorm q := by
      have hrew : (∑ k, a k * (q k : ℝ)) - c = ∑ k, (a k - x k) * (q k : ℝ) := by
        simp only [c, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew]
      calc |∑ k, (a k - x k) * (q k : ℝ)|
          ≤ ∑ k, |(a k - x k) * (q k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, |a k - x k| * |(q k : ℝ)| := by simp_rw [abs_mul]
        _ ≤ ∑ _k : Fin h, r * intVecNorm q := Finset.sum_le_sum fun k _ ↦ mul_le_mul
            (Real.dist_eq (a k) (x k) ▸ (ha_ball k)).le (abs_coord_le_intVecNorm q k)
            (abs_nonneg _) hr.le
        _ = (h : ℝ) * r * intVecNorm q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hp_dist : |(p : ℝ) - c| < R := by
      have hstrip : |∑ k, a k * (q k : ℝ) - (p : ℝ)| < δ := ha_strip
      have h1 : |(p : ℝ) - c| ≤
          |(p : ℝ) - ∑ k, a k * (q k : ℝ)| + |(∑ k, a k * (q k : ℝ)) - c| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le ((p : ℝ) - ∑ k, a k * (q k : ℝ)) ((∑ k, a k * (q k : ℝ)) - c)
      have h2 : |(p : ℝ) - ∑ k, a k * (q k : ℝ)| = |∑ k, a k * (q k : ℝ) - (p : ℝ)| :=
        abs_sub_comm _ _
      linarith
    have hlo_real : (lo : ℝ) ≤ (p : ℝ) :=
      (Int.floor_le (c - R)).trans (by linarith [(abs_lt.mp hp_dist).1])
    have hhi_real : (p : ℝ) ≤ (hi : ℝ) :=
      (by linarith [(abs_lt.mp hp_dist).2] : (p : ℝ) ≤ c + R).trans (Int.le_ceil (c + R))
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo_real, by exact_mod_cast hhi_real⟩
  · have hlo_le_hi : lo ≤ hi := by
      exact_mod_cast (Int.floor_le (c - R)).trans
        ((by linarith : c - R ≤ c + R).trans (Int.le_ceil (c + R)))
    have hcard : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      have hcard_int : ((Finset.Icc lo hi).card : ℤ) = hi + 1 - lo := by
        rw [Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
      have hcast : (((Finset.Icc lo hi).card : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast hcard_int
      push_cast at hcast; linarith
    rw [hcard]
    linarith [Int.ceil_lt_add_one (c + R), Int.sub_one_lt_floor (c - R)]

/-- One-dimensional measure estimate: on any unit interval `[u, u + 1]`, the set of reals with
`distToInt x < δ` has Lebesgue measure at most `2 * δ`. -/
private theorem volume_Icc_unit_inter_distToInt_le (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (Set.Icc u (u + 1) ∩ {x : ℝ | distToInt x < δ}) ≤ ENNReal.ofReal (2 * δ) := by
  by_cases hhalf : 1 / 2 ≤ δ
  · calc volume (Set.Icc u (u + 1) ∩ {x : ℝ | distToInt x < δ})
        ≤ volume (Set.Icc u (u + 1)) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal 1 := by rw [Real.volume_Icc]; ring_nf
      _ ≤ ENNReal.ofReal (2 * δ) := ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hhalf
    let m : ℤ := ⌊u⌋
    have hml : (m : ℝ) ≤ u := Int.floor_le u
    have hmu : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
    let S₀ : Set ℝ := Set.Icc (m : ℝ) ((m : ℝ) + δ) ∪ Set.Icc ((m : ℝ) + 1 - δ) ((m : ℝ) + 1)
    have hS₀_mem : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), distToInt x < δ → x ∈ S₀ := by
      rintro x ⟨hmx, hxm1⟩ hxδ
      obtain ⟨p, hp⟩ := distToInt_lt_iff.mp hxδ
      have hp_lo : m - 1 < p := by
        exact_mod_cast (by linarith [(abs_lt.mp hp).2] : (m : ℝ) - 1 < (p : ℝ))
      have hp_hi : p < m + 2 := by
        exact_mod_cast (by linarith [(abs_lt.mp hp).1] : (p : ℝ) < (m : ℝ) + 2)
      have hp_cases : p = m ∨ p = m + 1 := by omega
      rcases hp_cases with rfl | rfl
      · exact Or.inl ⟨hmx, by linarith [(abs_lt.mp hp).2]⟩
      · push_cast at hp; exact Or.inr ⟨by linarith [(abs_lt.mp hp).1], hxm1⟩
    let A : Set ℝ := Set.Icc u ((m : ℝ) + 1) ∩ {x | distToInt x < δ}
    let B : Set ℝ := Set.Icc ((m : ℝ) + 1) (u + 1) ∩ {x | distToInt x < δ}
    let B' : Set ℝ := (fun x ↦ x + 1) ⁻¹' B
    have hsplit : Set.Icc u (u + 1) ∩ {x | distToInt x < δ} ⊆ A ∪ B := by
      rintro x ⟨⟨hux, hxu1⟩, hxδ⟩
      rcases le_or_gt x ((m : ℝ) + 1) with hle | hgt
      · exact Or.inl ⟨⟨hux, hle⟩, hxδ⟩
      · exact Or.inr ⟨⟨hgt.le, hxu1⟩, hxδ⟩
    have hA_in : A ⊆ Set.Ioo u ((m : ℝ) + 1) ∩ S₀ ∪ {u, (m : ℝ) + 1} := by
      rintro x ⟨⟨hux, hxm1⟩, hxδ⟩
      rcases eq_or_lt_of_le hux with rfl | hux'; · exact Or.inr (Or.inl rfl)
      rcases eq_or_lt_of_le hxm1 with rfl | hxm1'; · exact Or.inr (Or.inr rfl)
      exact Or.inl ⟨⟨hux', hxm1'⟩, hS₀_mem x ⟨hml.trans hux, hxm1⟩ hxδ⟩
    have hB'_in : B' ⊆ Set.Ioo (m : ℝ) u ∩ S₀ ∪ {(m : ℝ), u} := by
      rintro x ⟨⟨hm1, hxu1⟩, hxδ⟩
      have hmx : (m : ℝ) ≤ x := by linarith
      have hxu : x ≤ u := by linarith
      have hxδ' : distToInt x < δ := by
        have hper := distToInt_add_intCast x 1; rw [Int.cast_one] at hper; rwa [← hper]
      rcases eq_or_lt_of_le hmx with rfl | hmx'; · exact Or.inr (Or.inl rfl)
      rcases eq_or_lt_of_le hxu with rfl | hxu'; · exact Or.inr (Or.inr rfl)
      exact Or.inl ⟨⟨hmx', hxu'⟩, hS₀_mem x ⟨hmx, hxu.trans hmu.le⟩ hxδ'⟩
    have hS₀_meas : MeasurableSet S₀ := measurableSet_Icc.union measurableSet_Icc
    have hvol_S₀ : volume S₀ ≤ ENNReal.ofReal (2 * δ) := by
      calc volume S₀
          ≤ volume (Set.Icc (m : ℝ) ((m : ℝ) + δ)) +
              volume (Set.Icc ((m : ℝ) + 1 - δ) ((m : ℝ) + 1)) := measure_union_le _ _
        _ = ENNReal.ofReal δ + ENNReal.ofReal δ := by
            rw [Real.volume_Icc, Real.volume_Icc]; congr 2 <;> ring
        _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ hδ, two_mul]
    have hpair_null : ∀ a b : ℝ, volume ({a, b} : Set ℝ) = 0 := fun a b ↦
      le_antisymm ((measure_union_le {a} {b}).trans (by simp)) zero_le
    have hvol_A : volume A ≤ volume (Set.Ioo u ((m : ℝ) + 1) ∩ S₀) :=
      (measure_mono hA_in).trans ((measure_union_le _ _).trans (by rw [hpair_null, add_zero]))
    have hvol_B' : volume B' ≤ volume (Set.Ioo (m : ℝ) u ∩ S₀) :=
      (measure_mono hB'_in).trans ((measure_union_le _ _).trans (by rw [hpair_null, add_zero]))
    have hdisj : Disjoint (Set.Ioo u ((m : ℝ) + 1) ∩ S₀) (Set.Ioo (m : ℝ) u ∩ S₀) := by
      rw [Set.disjoint_left]; rintro x ⟨⟨hux, _⟩, _⟩ ⟨⟨_, hxu⟩, _⟩; linarith
    calc volume (Set.Icc u (u + 1) ∩ {x : ℝ | distToInt x < δ})
        ≤ volume (A ∪ B) := measure_mono hsplit
      _ ≤ volume A + volume B := measure_union_le A B
      _ = volume A + volume B' := by simp [B']
      _ ≤ volume (Set.Ioo u ((m : ℝ) + 1) ∩ S₀) + volume (Set.Ioo (m : ℝ) u ∩ S₀) :=
          add_le_add hvol_A hvol_B'
      _ = volume ((Set.Ioo u ((m : ℝ) + 1) ∩ S₀) ∪ (Set.Ioo (m : ℝ) u ∩ S₀)) :=
          (measure_union hdisj (measurableSet_Ioo.inter hS₀_meas)).symm
      _ ≤ volume S₀ :=
          measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      _ ≤ ENNReal.ofReal (2 * δ) := hvol_S₀

/-- One-dimensional measure estimate for an affine map `t ↦ t * n + c` with nonzero integer `n`:
the set of `t ∈ [0, 1]` with `distToInt (t * n + c) < δ` has Lebesgue measure at most `2 * δ`. -/
private theorem volume_Icc01_inter_distToInt_affine_le {n : ℤ} (hn : n ≠ 0) (c : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    volume ({t ∈ Set.Icc (0 : ℝ) 1 | distToInt (t * (n : ℝ) + c) < δ}) ≤
      ENNReal.ofReal (2 * δ) := by
  let N : ℕ := n.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hn
  have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hN_abs : |(n : ℝ)| = (N : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let f : ℝ → ℝ := fun t ↦ t * (n : ℝ) + c
  let T : Set ℝ := {u : ℝ | distToInt u < δ}
  let L : ℝ := min c (c + (n : ℝ))
  have hlen : max c (c + (n : ℝ)) = L + (N : ℝ) := by
    simp only [L]
    rcases le_or_gt 0 (n : ℝ) with hpos | hneg
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), ← hN_abs, abs_of_nonneg hpos]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), ← hN_abs, abs_of_neg hneg]; ring
  have hsub : {t ∈ Set.Icc (0 : ℝ) 1 | distToInt (t * (n : ℝ) + c) < δ} ⊆
      f ⁻¹' (Set.Icc L (L + (N : ℝ)) ∩ T) := by
    rintro t ⟨⟨ht0, ht1⟩, htd⟩
    refine ⟨⟨?_, ?_⟩, htd⟩
    · simp only [f, L]
      rcases le_or_gt 0 (n : ℝ) with hpos | hneg
      · rw [min_eq_left (by linarith)]; nlinarith
      · rw [min_eq_right (by linarith)]; nlinarith
    · rw [← hlen]; simp only [f]
      rcases le_or_gt 0 (n : ℝ) with hpos | hneg
      · rw [max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_left (by linarith)]; nlinarith
  have hpre_vol : ∀ s : Set ℝ,
      volume (f ⁻¹' s) = ENNReal.ofReal |(n : ℝ)|⁻¹ * volume s := fun s ↦ by
    have hf : f ⁻¹' s = (fun t ↦ t * (n : ℝ)) ⁻¹' ((fun u ↦ u + c) ⁻¹' s) := rfl
    rw [hf, Real.volume_preimage_mul_right hn_real, measure_preimage_add_right, abs_inv]
  have hcover : Set.Icc L (L + (N : ℝ)) ∩ T ⊆
      ⋃ j : Fin N, (Set.Icc (L + (j : ℝ)) (L + (j : ℝ) + 1) ∩ T) := by
    rintro u ⟨⟨hLu, huLN⟩, huT⟩
    rw [Set.mem_iUnion]
    by_cases htop : u = L + (N : ℝ)
    · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hN_pos), Nat.cast_one]
      exact ⟨⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩, ⟨by simp [hcast]; linarith,
        by simp [hcast]; linarith⟩, huT⟩
    · have hu_lt : u < L + (N : ℝ) := lt_of_le_of_ne huLN htop
      let k : ℕ := ⌊u - L⌋₊
      have hk_le : (k : ℝ) ≤ u - L := Nat.floor_le (by linarith)
      have hk_lt : k < N := by exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ))
      exact ⟨⟨k, hk_lt⟩, ⟨by linarith, by have := Nat.lt_floor_add_one (u - L); linarith⟩, huT⟩
  have hunion_le : volume (Set.Icc L (L + (N : ℝ)) ∩ T) ≤
      (N : ENNReal) * ENNReal.ofReal (2 * δ) := by
    calc volume (Set.Icc L (L + (N : ℝ)) ∩ T)
        ≤ volume (⋃ j : Fin N, (Set.Icc (L + (j : ℝ)) (L + (j : ℝ) + 1) ∩ T)) :=
          measure_mono hcover
      _ ≤ ∑ j : Fin N, volume (Set.Icc (L + (j : ℝ)) (L + (j : ℝ) + 1) ∩ T) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin N, ENNReal.ofReal (2 * δ) :=
          Finset.sum_le_sum fun j _ ↦ volume_Icc_unit_inter_distToInt_le (L + (j : ℝ)) hδ
      _ = (N : ENNReal) * ENNReal.ofReal (2 * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc volume ({t ∈ Set.Icc (0 : ℝ) 1 | distToInt (t * (n : ℝ) + c) < δ})
      ≤ volume (f ⁻¹' (Set.Icc L (L + (N : ℝ)) ∩ T)) := measure_mono hsub
    _ = ENNReal.ofReal |(n : ℝ)|⁻¹ * volume (Set.Icc L (L + (N : ℝ)) ∩ T) := hpre_vol _
    _ ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ((N : ENNReal) * ENNReal.ofReal (2 * δ)) := by
        rw [hN_abs]; exact mul_le_mul_right hunion_le _
    _ = ENNReal.ofReal (2 * δ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast N,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hN_real_pos.le),
          inv_mul_cancel₀ hN_real_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Unit-cube measure bound for linear forms close to integers: for `0 < h`, `q ≠ 0`, and
`0 ≤ δ`, the subset of `[0, 1]^h` where `distToInt (∑ k, a k * q k) < δ` has Lebesgue measure
at most `2 * δ`. -/
theorem volume_unitCube_inter_distToInt_dot_le {h : ℕ} (hh : 0 < h) {q : Fin h → ℤ} (hq : q ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    volume ({a ∈ Set.Icc (0 : Fin h → ℝ) 1 | distToInt (∑ k, a k * (q k : ℝ)) < δ}) ≤
      ENNReal.ofReal (2 * δ) := by
  cases h with
  | zero => exact (lt_irrefl 0 hh).elim
  | succ m =>
    obtain ⟨k₀, hk₀⟩ := exists_abs_eq_intVecNorm hq
    have hnorm_pos : 0 < intVecNorm q := intVecNorm_pos_iff.mpr hq
    have hqk₀_ne : q k₀ ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero] at hk₀
      linarith
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
    have he_same : ∀ (t : ℝ) (y : Fin m → ℝ), e.symm (t, y) k₀ = t := fun t y ↦ by simp [e]
    have he_succ : ∀ (t : ℝ) (y : Fin m → ℝ) (j : Fin m),
        e.symm (t, y) (k₀.succAbove j) = y j := fun t y j ↦ by simp [e]
    let E : Set (Fin (m + 1) → ℝ) :=
      Set.Icc (0 : Fin (m + 1) → ℝ) 1 ∩ {a | distToInt (∑ k, a k * (q k : ℝ)) < δ}
    have hE_meas : MeasurableSet E := by
      refine (measurableSet_Icc (a := (0 : Fin (m + 1) → ℝ)) (b := 1)).inter ?_
      have hcont : Continuous (fun a : Fin (m + 1) → ℝ ↦
          distToInt (∑ k, a k * (q k : ℝ))) :=
        continuous_distToInt.comp (by fun_prop)
      exact (isOpen_Iio.preimage hcont).measurableSet
    have hvol_E : volume E = (volume.prod volume) (e.symm ⁻¹' E) :=
      (he.symm.measure_preimage hE_meas.nullMeasurableSet).symm
    change volume E ≤ ENNReal.ofReal (2 * δ)
    rw [hvol_E, Measure.prod_apply_symm (e.symm.measurable hE_meas)]
    let cube' : Set (Fin m → ℝ) := Set.Icc (0 : Fin m → ℝ) 1
    have hslice_le : ∀ y : Fin m → ℝ,
        volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' E} ≤
          Set.indicator cube' (fun _ ↦ ENNReal.ofReal (2 * δ)) y := by
      intro y
      by_cases hy : y ∈ cube'
      · rw [Set.indicator_of_mem hy]
        let c : ℝ := ∑ j : Fin m, y j * (q (k₀.succAbove j) : ℝ)
        have hsub : {t : ℝ | (t, y) ∈ e.symm ⁻¹' E} ⊆
            {t ∈ Set.Icc (0 : ℝ) 1 | distToInt (t * (q k₀ : ℝ) + c) < δ} := by
          intro t ht
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
            have h0 := ht.1.1 k₀; have h1 := ht.1.2 k₀
            rw [he_same] at h0 h1; exact ⟨h0, h1⟩
          have hdot : ∑ k, e.symm (t, y) k * (q k : ℝ) = t * (q k₀ : ℝ) + c := by
            rw [Fin.sum_univ_succAbove _ k₀, he_same]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [he_succ]
          exact ⟨ht01, hdot ▸ ht.2⟩
        exact (measure_mono hsub).trans (volume_Icc01_inter_distToInt_affine_le hqk₀_ne c hδ)
      · rw [Set.indicator_of_notMem hy]
        have hempty : {t : ℝ | (t, y) ∈ e.symm ⁻¹' E} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro ht; apply hy
          refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
          · have h0 := ht.1.1 (k₀.succAbove j); rwa [he_succ] at h0
          · have h1 := ht.1.2 (k₀.succAbove j); rwa [he_succ] at h1
        rw [hempty, measure_empty]
    calc ∫⁻ y, volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' E}
        ≤ ∫⁻ y, Set.indicator cube' (fun _ ↦ ENNReal.ofReal (2 * δ)) y :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal (2 * δ) * volume cube' := by
          rw [lintegral_indicator (measurableSet_Icc (a := (0 : Fin m → ℝ)) (b := 1)),
            setLIntegral_const]
      _ = ENNReal.ofReal (2 * δ) := by
          have hcube : volume cube' = 1 := by simp [cube', Real.volume_Icc_pi]
          rw [hcube, mul_one]

end HyperplaneVolume

end Papers.arxiv_2303_17134
