module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02988.HaarMoments

import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Haar Product Trace Moments and Lemma 6 (`main.tex:300-322`)

This module establishes Haar product trace moment identities and **Lemma 6** (`main.tex:300-322`,
Eq. (19)) of `arXiv:2301.02988`:

- `lemma_6_case_p1_r2`: exact `(p = 1, r = 2)` bound
  `E[‖Λ(φ) - 𝟙_d / d‖_1] ≤ √(d / m)` (which is sharper than `(d / m + 2 / d)^(1 / 2)`).
- `lemma_6_case_p2_r3`: exact `(p = 2, r = 3)` bound
  `E[‖Λ(φ) - 𝟙_d / d‖_2] ≤ (√d / m² + 3 / (m √d))^(1 / 3)` (`main.tex:319`, Eq. (22)).
- `lemma_6_counterexample`: concrete disproof of the general `∀ r > p ≥ 1` claim in Eq. (19)
  at `d = 2`, `p = 10`, `r = 11`, `m = 256`, `φ = |0⟩` (since `r = p + 1`, the `(r - p)/p`, `r - 1`,
  `r - 2` exponents coincide with `1/p`, `p`, `p - 1` of `main.tex:304`).
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators Matrix Real NNReal ENNReal ComplexOrder
open Cslib.Quantum Matrix Matrix.OrderedSVD MeasureTheory ProbabilityTheory

/-! ### Haar Product Trace Moments -/

/-- For any unit vector `φ` and `U ∈ U(d)`, `(U φ Uᴴ)^2 = U φ Uᴴ`. -/
private theorem conj_pureState_sq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) :
    ((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
      ((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
    (U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have hφ_sq : pureState φ * pureState φ = pureState φ := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply]
    have hnorm : ∑ k : Fin d, star (φ.ofLp k) * φ.ofLp k = 1 := by
      have h1 : ∑ k : Fin d, ((‖φ.ofLp k‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq φ, hφ, one_pow, Complex.ofReal_one]
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ∑ k : Fin d, (φ.ofLp i * star (φ.ofLp k)) * (φ.ofLp k * star (φ.ofLp j))
        = φ.ofLp i * (∑ k : Fin d, star (φ.ofLp k) * φ.ofLp k) * star (φ.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = φ.ofLp i * star (φ.ofLp j) := by rw [hnorm, mul_one]
  have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  calc ((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
      = (U : Matrix (Fin d) (Fin d) ℂ) * pureState φ *
          ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) *
          pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) * (pureState φ * pureState φ) *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by rw [hU', Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          rw [hφ_sq]

/-- Entrywise integral of Haar-twirled pure state equals `(1 / d) δ_{a,b}`. -/
private theorem integral_conj_pureState_apply {d : ℕ} (hd : 0 < d)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) (a b : Fin d) :
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b
        ∂(unitaryHaarMeasure d) =
      if a = b then ((d : ℂ)⁻¹) else 0 := by
  have h := congrFun (congrFun (haar_twirl_eq_maximallyMixed hd (isDensityMatrix_pureState hφ)) a) b
  simpa [Matrix.of_apply, maximallyMixedState_apply] using h

/-- For distinct `i ≠ j`, the expected trace of `(U_i φ U_iᴴ) * (U_j φ U_jᴴ)` is `1 / d`. -/
private theorem integral_trace_mul_distinct {d m : ℕ} (hd : 0 < d)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) {i j : Fin m} (hij : i ≠ j) :
    ∫ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        (((U i : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U i : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
         ((U j : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ)).trace
        ∂(Measure.pi fun _ : Fin m => unitaryHaarMeasure d) =
      ((d : ℂ)⁻¹) := by
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryGroup_pi_borelSpace d m
  let μProd := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure μProd := inferInstance
  let P : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
    fun u => (u : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ
  have hP_cont : Continuous P :=
    (continuous_subtype_val.mul continuous_const).mul (continuous_star.comp continuous_subtype_val)
  have hexp : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      (P (U i) * P (U j)).trace = ∑ a : Fin d, ∑ b : Fin d, P (U i) a b * P (U j) b a := fun U => by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  change ∫ U, (P (U i) * P (U j)).trace ∂μProd = _
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
    (f := fun (a : Fin d) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) =>
      ∑ b : Fin d, P (U i) a b * P (U j) b a) fun a _ =>
    (continuous_finsetSum _ fun b _ =>
      (((hP_cont.comp (continuous_apply i)).matrix_elem a b).mul
        ((hP_cont.comp (continuous_apply j)).matrix_elem b a))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have hterm : ∀ a : Fin d,
      ∫ U, ∑ b : Fin d, P (U i) a b * P (U j) b a ∂μProd = ((d : ℂ)⁻¹) ^ 2 := by
    intro a
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (f := fun (b : Fin d) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) =>
        P (U i) a b * P (U j) b a) fun b _ =>
      (((hP_cont.comp (continuous_apply i)).matrix_elem a b).mul
        ((hP_cont.comp (continuous_apply j)).matrix_elem b a)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hab : ∀ b : Fin d,
        ∫ U, P (U i) a b * P (U j) b a ∂μProd =
          (if a = b then ((d : ℂ)⁻¹) else 0) * (if b = a then ((d : ℂ)⁻¹) else 0) := by
      intro b
      let f : Fin m → Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun k u =>
        if k = i then P u a b else if k = j then P u b a else 1
      have hprod_eq : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
          P (U i) a b * P (U j) b a = ∏ k : Fin m, f k (U k) := fun U => by
        rw [Finset.prod_eq_mul i j hij (by
          rintro k _ ⟨hki, hkj⟩; simp [f, hki, hkj])
          (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
        simp [f, hij.symm]
      simp_rw [hprod_eq]
      rw [MeasureTheory.integral_fintype_prod_eq_prod f]
      rw [Finset.prod_eq_mul i j hij (by
        rintro k _ ⟨hki, hkj⟩
        simp only [f, hki, hkj, ↓reduceIte, integral_const, Measure.real, μ, measure_univ,
          ENNReal.toReal_one, one_smul])
        (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
      simp only [f, ↓reduceIte, hij.symm]
      rw [integral_conj_pureState_apply hd hφ a b, integral_conj_pureState_apply hd hφ b a]
    simp_rw [hab]
    rw [Finset.sum_eq_single a]
    · simp [sq]
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

/-- For pairwise distinct `i, j, k`, `E[Tr(P_i P_j P_k)] = 1 / d^2`. -/
private theorem integral_trace_mul_three_distinct {d m : ℕ} (hd : 0 < d)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        (((U i : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U i : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
         ((U j : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
         ((U k : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U k : Matrix (Fin d) (Fin d) ℂ)ᴴ)).trace
        ∂(Measure.pi fun _ : Fin m => unitaryHaarMeasure d) =
      ((d : ℂ)⁻¹) ^ 2 := by
  let μ := unitaryHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryGroup_pi_borelSpace d m
  let μProd := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure μProd := inferInstance
  let P : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
    fun u => (u : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ
  have hP_cont : Continuous P :=
    (continuous_subtype_val.mul continuous_const).mul (continuous_star.comp continuous_subtype_val)
  have hexp : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      (P (U i) * P (U j) * P (U k)).trace =
        ∑ p : Fin d × Fin d × Fin d,
          P (U i) p.1 p.2.1 * P (U j) p.2.1 p.2.2 * P (U k) p.2.2 p.1 := by
    intro U
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  change ∫ U, (P (U i) * P (U j) * P (U k)).trace ∂μProd = _
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ fun p _ =>
    ((((hP_cont.comp (continuous_apply i)).matrix_elem p.1 p.2.1).mul
      ((hP_cont.comp (continuous_apply j)).matrix_elem p.2.1 p.2.2)).mul
      ((hP_cont.comp (continuous_apply k)).matrix_elem p.2.2 p.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have hterm : ∀ p : Fin d × Fin d × Fin d,
      ∫ U, P (U i) p.1 p.2.1 * P (U j) p.2.1 p.2.2 * P (U k) p.2.2 p.1 ∂μProd =
        (if p.1 = p.2.1 then ((d : ℂ)⁻¹) else 0) *
        (if p.2.1 = p.2.2 then ((d : ℂ)⁻¹) else 0) *
        (if p.2.2 = p.1 then ((d : ℂ)⁻¹) else 0) := by
    rintro ⟨a, b, c⟩
    let f : Fin m → Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun l u =>
      if l = i then P u a b else if l = j then P u b c else if l = k then P u c a else 1
    let S : Finset (Fin m) := {i, j, k}
    have hprod_S : ∀ (g : Fin m → ℂ), (∀ l ∉ S, g l = 1) →
        ∏ l : Fin m, g l = g i * g j * g k := by
      intro g hg
      have h1 : ∏ l : Fin m, g l = ∏ l ∈ S, g l :=
        (Finset.prod_subset (Finset.subset_univ S) fun l _ hl => hg l hl).symm
      rw [h1]
      dsimp only [S]
      rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
        Finset.prod_singleton, mul_assoc]
    have hprod_eq : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
        P (U i) a b * P (U j) b c * P (U k) c a = ∏ l : Fin m, f l (U l) := fun U => by
      rw [hprod_S (fun l => f l (U l)) (fun l hl => by
        have hli : l ≠ i := fun h => hl (by simp [S, h])
        have hlj : l ≠ j := fun h => hl (by simp [S, h])
        have hlk : l ≠ k := fun h => hl (by simp [S, h])
        simp [f, hli, hlj, hlk])]
      simp [f, hij.symm, hik.symm, hjk.symm]
    simp_rw [hprod_eq]
    rw [MeasureTheory.integral_fintype_prod_eq_prod f]
    rw [hprod_S (fun l => ∫ u, f l u ∂μ) (fun l hl => by
      have hli : l ≠ i := fun h => hl (by simp [S, h])
      have hlj : l ≠ j := fun h => hl (by simp [S, h])
      have hlk : l ≠ k := fun h => hl (by simp [S, h])
      simp only [f, hli, hlj, hlk, ↓reduceIte, integral_const, Measure.real, μ, measure_univ,
        ENNReal.toReal_one, one_smul])]
    simp only [f, ↓reduceIte, hij.symm, hik.symm, hjk.symm]
    rw [integral_conj_pureState_apply hd hφ a b, integral_conj_pureState_apply hd hφ b c,
      integral_conj_pureState_apply hd hφ c a]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin d,
      ∑ q : Fin d × Fin d,
          (if a = q.1 then ((d : ℂ)⁻¹) else 0) *
          (if q.1 = q.2 then ((d : ℂ)⁻¹) else 0) *
          (if q.2 = a then ((d : ℂ)⁻¹) else 0) = ((d : ℂ)⁻¹) ^ 3 := by
    intro a
    rw [Finset.sum_eq_single (a, a)]
    · simp [pow_succ]
    · rintro ⟨b, c⟩ _ hne
      by_cases hab : a = b
      · subst hab
        by_cases hbc : a = c
        · subst hbc; exact absurd rfl hne
        · simp [hbc]
      · simp [hab]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

/-! ### Lemma 6 (`main.tex:300-322`): Verified Cases `(p = 1, r = 2)` and `(p = 2, r = 3)` -/

/-- **Lemma 6, case `(p = 1, r = 2)` (`main.tex:300-316`)**:
For all `d ≥ 1`, `m ≥ 1`, and any pure state `φ` (`‖φ‖ = 1`),
`E[‖Λ(φ) - 𝟙_d / d‖_1] ≤ √(d / m)`. -/
theorem lemma_6_case_p1_r2 {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) :
    ∫ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ, randomizingDeviation 1 φ U
        ∂(Measure.pi fun _ : Fin m => unitaryHaarMeasure d) ≤
      Real.sqrt ((d : ℝ) / (m : ℝ)) := by
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryGroup_pi_borelSpace d m
  let μProd := Measure.pi fun _ : Fin m => unitaryHaarMeasure d
  have : IsProbabilityMeasure μProd := inferInstance
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let P : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
    fun u => (u : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ
  have hP_cont : Continuous P :=
    (continuous_subtype_val.mul continuous_const).mul (continuous_star.comp continuous_subtype_val)
  have hchan_cont : Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
      randomUnitaryChannel U (pureState φ)) := by
    have hrew : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
        randomUnitaryChannel U (pureState φ)) =
        fun U => ((m : ℂ)⁻¹) • ∑ j : Fin m, P (U j) := by
      funext U; rw [randomUnitaryChannel_eq]
    rw [hrew]
    exact (continuous_const (y := ((m : ℂ)⁻¹))).smul
      (continuous_finsetSum _ fun j _ => hP_cont.comp (continuous_apply j))
  have hdev_cont : Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
      randomizingDeviation 1 φ U) := by
    have hrew : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
        randomizingDeviation 1 φ U) =
        fun U => schattenNorm 1 (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) :=
      funext fun U => randomizingDeviation_eq 1 φ U
    rw [hrew]
    exact (continuous_schattenNorm (d := d) le_rfl).comp (hchan_cont.sub continuous_const)
  have hdev_int : Integrable (fun U => randomizingDeviation 1 φ U) μProd :=
    hdev_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdev2_int : Integrable (fun U => randomizingDeviation 1 φ U ^ 2) μProd :=
    (hdev_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Step 1: Pointwise Lemma 5 `(p = 1, r = 2)`: `Y^2 ≤ d * Re(Tr(Λ(φ)^2)) - 1`.
  have hpt : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      randomizingDeviation 1 φ U ^ 2 ≤
        (d : ℝ) * ((randomUnitaryChannel U (pureState φ) *
          randomUnitaryChannel U (pureState φ)).trace).re - 1 := by
    intro U
    have hρ := isDensityMatrix_randomUnitaryChannel hm U (isDensityMatrix_pureState hφ)
    have h5 := lemma_5_eq_paper_when_r_eq_p_add_one hd le_rfl hρ
    have h2 : schattenNorm 2 (randomUnitaryChannel U (pureState φ)) ^ (2 : ℝ) =
        ((randomUnitaryChannel U (pureState φ) *
          randomUnitaryChannel U (pureState φ)).trace).re := by
      have hH := hρ.posSemidef.isHermitian
      rw [Real.rpow_two, schattenNorm_two_sq, sum_sq_singVal_eq_re_trace_conjTranspose_mul, hH.eq]
      rfl
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1] at h5
    have hexp1 : ((2 : ℝ) - 1) / 1 = 1 := by norm_num
    rw [hexp1, Real.rpow_one, div_self hd_pos.ne', h2] at h5
    rw [show randomizingDeviation 1 φ U ^ (2 : ℕ) =
      schattenNorm 1 (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) ^ (2 : ℝ) by
      rw [randomizingDeviation_eq, Real.rpow_two]]
    exact h5
  -- Step 2: Exact expectation of `Tr(Λ(φ)^2)` is `(1 / m) + (m - 1) / (m * d)`.
  have htr_exp :
      ∫ U, ((randomUnitaryChannel U (pureState φ) *
          randomUnitaryChannel U (pureState φ)).trace).re ∂μProd =
        (1 : ℝ) / m + ((m : ℝ) - 1) / ((m : ℝ) * (d : ℝ)) := by
    have hcomplex :
        ∫ U, (randomUnitaryChannel U (pureState φ) *
            randomUnitaryChannel U (pureState φ)).trace ∂μProd =
          ((1 : ℝ) / m + ((m : ℝ) - 1) / ((m : ℝ) * (d : ℝ)) : ℂ) := by
      have hexp : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
          (randomUnitaryChannel U (pureState φ) * randomUnitaryChannel U (pureState φ)).trace =
            (((m : ℂ)⁻¹) ^ 2) * ∑ p : Fin m × Fin m, (P (U p.1) * P (U p.2)).trace := by
        intro U
        rw [randomUnitaryChannel_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
        congr 1
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum]
        rw [Fintype.sum_prod_type]
      simp_rw [hexp]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum (s := Finset.univ)
        (f := fun (p : Fin m × Fin m) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) =>
          (P (U p.1) * P (U p.2)).trace) fun p _ =>
        ((hP_cont.comp (continuous_apply p.1)).mul
          (hP_cont.comp (continuous_apply p.2))).matrix_trace.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hpair : ∀ p : Fin m × Fin m,
          ∫ U, (P (U p.1) * P (U p.2)).trace ∂μProd =
            if p.1 = p.2 then (1 : ℂ) else ((d : ℂ)⁻¹) := by
        rintro ⟨i, j⟩
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have h1 : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
              (P (U i) * P (U i)).trace = 1 := by
            intro U
            have hU' :
                (U i : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U i : Matrix (Fin d) (Fin d) ℂ) = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using
                Matrix.mem_unitaryGroup_iff'.mp (U i).property
            rw [conj_pureState_sq (U i) hφ, Matrix.trace_mul_cycle, hU', Matrix.one_mul,
              (isDensityMatrix_pureState hφ).trace_eq_one]
          simp_rw [h1]
          simp [integral_const, Measure.real, μProd, measure_univ]
        · simp only [hij, ↓reduceIte]
          exact integral_trace_mul_distinct hd hφ hij
      simp_rw [hpair]
      have hsum_val :
          ∑ p : Fin m × Fin m, (if p.1 = p.2 then (1 : ℂ) else ((d : ℂ)⁻¹)) =
            (m : ℂ) + (m : ℂ) * ((m : ℂ) - 1) * ((d : ℂ)⁻¹) := by
        rw [Fintype.sum_prod_type]
        have hrow : ∀ i : Fin m,
            ∑ j : Fin m, (if i = j then (1 : ℂ) else ((d : ℂ)⁻¹)) =
              1 + ((m : ℂ) - 1) * ((d : ℂ)⁻¹) := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
          have herase : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℂ) else ((d : ℂ)⁻¹)) =
              ((m - 1 : ℕ) : ℂ) * ((d : ℂ)⁻¹) := by
            rw [Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm,
              Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          rw [herase, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
        simp_rw [hrow]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_val]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      push_cast
      field_simp
    have hre := congrArg Complex.re hcomplex
    have hcomm := Complex.reCLM.integral_comp_comm
      ((hchan_cont.mul hchan_cont).matrix_trace.integrable_of_hasCompactSupport (μ := μProd)
        (HasCompactSupport.of_compactSpace _))
    have hre_rhs : (((1 : ℝ) / m + ((m : ℝ) - 1) / ((m : ℝ) * (d : ℝ)) : ℂ)).re =
        (1 : ℝ) / m + ((m : ℝ) - 1) / ((m : ℝ) * (d : ℝ)) := by
      rw [← Complex.ofReal_re ((1 : ℝ) / m + ((m : ℝ) - 1) / ((m : ℝ) * (d : ℝ)))]
      congr 1; push_cast; ring
    simpa [Complex.reCLM_apply] using hcomm.trans (hre.trans hre_rhs)
  -- Step 3: Jensen (`(E Y)^2 ≤ E[Y^2] ≤ d / m`).
  have hE2 : ∫ U, randomizingDeviation 1 φ U ^ 2 ∂μProd ≤ (d : ℝ) / (m : ℝ) := by
    have hint_tr : Integrable (fun U =>
        ((randomUnitaryChannel U (pureState φ) *
          randomUnitaryChannel U (pureState φ)).trace).re) μProd :=
      (Complex.continuous_re.comp
        ((hchan_cont.mul hchan_cont).matrix_trace)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ U, randomizingDeviation 1 φ U ^ 2 ∂μProd
        ≤ ∫ U, ((d : ℝ) * ((randomUnitaryChannel U (pureState φ) *
            randomUnitaryChannel U (pureState φ)).trace).re - 1) ∂μProd :=
          integral_mono hdev2_int ((hint_tr.const_mul _).sub (integrable_const 1)) hpt
      _ = (d : ℝ) * ((1 : ℝ) / m + ((m : ℝ) - 1) / ((m : ℝ) * (d : ℝ))) - 1 := by
          rw [integral_sub (hint_tr.const_mul _) (integrable_const 1),
            integral_const_mul, htr_exp, integral_const]
          simp [Measure.real, μProd, measure_univ]
      _ = ((d : ℝ) - 1) / (m : ℝ) := by
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          field_simp; ring
      _ ≤ (d : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hjensen : (∫ U, randomizingDeviation 1 φ U ∂μProd) ^ 2 ≤
      ∫ U, randomizingDeviation 1 φ U ^ 2 ∂μProd :=
    (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun U => by
        rw [Set.mem_Ici, randomizingDeviation_eq]; exact schattenNorm_nonneg 1 _)
      hdev_int hdev2_int
  have hsq_le : (∫ U, randomizingDeviation 1 φ U ∂μProd) ^ 2 ≤ (d : ℝ) / (m : ℝ) :=
    le_trans hjensen hE2
  have hE_nn : 0 ≤ ∫ U, randomizingDeviation 1 φ U ∂μProd :=
    integral_nonneg fun U => by rw [randomizingDeviation_eq]; exact schattenNorm_nonneg 1 _
  rw [← Real.sqrt_sq hE_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Lemma 6, case `(p = 2, r = 3)` (`main.tex:319`)**:
For all `d ≥ 1`, `m ≥ 1`, and any pure state `φ` (`‖φ‖ = 1`),
`E[‖Λ(φ) - 𝟙_d / d‖_2] ≤ (√d / m² + 3 / (m √d))^(1 / 3)`. -/
theorem lemma_6_case_p2_r3 {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) :
    ∫ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ, randomizingDeviation 2 φ U
        ∂(Measure.pi fun _ : Fin m => unitaryHaarMeasure d) ≤
      (Real.sqrt d / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * Real.sqrt d)) ^ (1 / 3 : ℝ) := by
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have := unitaryGroup_pi_borelSpace d m
  let μProd := Measure.pi fun _ : Fin m => unitaryHaarMeasure d
  have : IsProbabilityMeasure μProd := inferInstance
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let P : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
    fun u => (u : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ
  have hP_cont : Continuous P :=
    (continuous_subtype_val.mul continuous_const).mul (continuous_star.comp continuous_subtype_val)
  have hchan_cont : Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
      randomUnitaryChannel U (pureState φ)) := by
    have hrew : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
        randomUnitaryChannel U (pureState φ)) =
        fun U => ((m : ℂ)⁻¹) • ∑ j : Fin m, P (U j) := by
      funext U; rw [randomUnitaryChannel_eq]
    rw [hrew]
    exact (continuous_const (y := ((m : ℂ)⁻¹))).smul
      (continuous_finsetSum _ fun j _ => hP_cont.comp (continuous_apply j))
  have hdev_cont : Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
      randomizingDeviation 2 φ U) := by
    have hrew : (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ =>
        randomizingDeviation 2 φ U) =
        fun U => schattenNorm 2 (randomUnitaryChannel U (pureState φ) - maximallyMixedState d) :=
      funext fun U => randomizingDeviation_eq 2 φ U
    rw [hrew]
    exact (continuous_schattenNorm (d := d) (by norm_num)).comp (hchan_cont.sub continuous_const)
  have hdev_int : Integrable (fun U => randomizingDeviation 2 φ U) μProd :=
    hdev_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdev3_int : Integrable (fun U => randomizingDeviation 2 φ U ^ 3) μProd :=
    (hdev_cont.pow 3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Step 1: Pointwise Lemma 5 `(p = 2, r = 3)`: `Y^3 ≤ √d * Re(Tr(Λ(φ)^3)) - 1 / (d √d)`.
  have hpt : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
      randomizingDeviation 2 φ U ^ 3 ≤
        Real.sqrt d * ((randomUnitaryChannel U (pureState φ) ^ 3).trace).re -
          Real.sqrt d / (d : ℝ) ^ 2 := by
    intro U
    have hρ := isDensityMatrix_randomUnitaryChannel hm U (isDensityMatrix_pureState hφ)
    have h5 := lemma_5_eq_paper_when_r_eq_p_add_one hd (by norm_num : (1 : ℝ) ≤ 2) hρ
    have h3norm := schattenNorm_three_cube_of_posSemidef hρ.posSemidef
    have h21 : (2 : ℝ) + 1 = 3 := by norm_num
    have hexp : ((3 : ℝ) - 2) / 2 = 1 / 2 := by norm_num
    have hsqrt : (d : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt d := (Real.sqrt_eq_rpow d).symm
    have hpow3 : ∀ x : ℝ, 0 ≤ x → x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x _ => by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow2 : (d : ℝ) ^ (2 : ℝ) = (d : ℝ) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h21, hexp, hsqrt, hpow2,
      hpow3 _ (schattenNorm_nonneg 2 _), hpow3 _ (schattenNorm_nonneg 3 _), h3norm] at h5
    rwa [randomizingDeviation_eq]
  -- Step 2: Expected `Tr(Λ(φ)^3)` ≤ `1 / m^2 + 3 / (m d) + 1 / d^2`.
  have htr3_le :
      ∫ U, ((randomUnitaryChannel U (pureState φ) ^ 3).trace).re ∂μProd ≤
        1 / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * (d : ℝ)) + 1 / (d : ℝ) ^ 2 := by
    have hcomplex :
        ∫ U, (randomUnitaryChannel U (pureState φ) ^ 3).trace ∂μProd =
          (((m : ℂ) + 3 * (m : ℂ) * ((m : ℂ) - 1) * ((d : ℂ)⁻¹) +
            (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * ((d : ℂ)⁻¹) ^ 2) / (m : ℂ) ^ 3) := by
      have hexp : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
          (randomUnitaryChannel U (pureState φ) ^ 3).trace =
            (((m : ℂ)⁻¹) ^ 3) * ∑ p : Fin m × Fin m × Fin m,
              (P (U p.1) * P (U p.2.1) * P (U p.2.2)).trace := by
        intro U
        rw [pow_three, randomUnitaryChannel_eq]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        · ring
        · rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          dsimp only [P]
          simp only [Matrix.mul_assoc]
      simp_rw [hexp]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum (s := Finset.univ)
        (f := fun (p : Fin m × Fin m × Fin m) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) =>
          (P (U p.1) * P (U p.2.1) * P (U p.2.2)).trace) fun p _ =>
        (((hP_cont.comp (continuous_apply p.1)).mul
          (hP_cont.comp (continuous_apply p.2.1))).mul
          (hP_cont.comp (continuous_apply p.2.2))).matrix_trace.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have htriple : ∀ p : Fin m × Fin m × Fin m,
          ∫ U, (P (U p.1) * P (U p.2.1) * P (U p.2.2)).trace ∂μProd =
            if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then (1 : ℂ)
            else if p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2 then ((d : ℂ)⁻¹)
            else ((d : ℂ)⁻¹) ^ 2 := by
        rintro ⟨i, j, k⟩
        by_cases hij : i = j
        · subst hij
          by_cases hik : i = k
          · subst hik
            simp only [true_and, ↓reduceIte]
            have h1 : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
                (P (U i) * P (U i) * P (U i)).trace = 1 := fun U => by
              have hU' : (U i : Matrix (Fin d) (Fin d) ℂ)ᴴ *
                  (U i : Matrix (Fin d) (Fin d) ℂ) = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp (U i).property
              rw [conj_pureState_sq (U i) hφ, conj_pureState_sq (U i) hφ, Matrix.trace_mul_cycle,
                hU', Matrix.one_mul, (isDensityMatrix_pureState hφ).trace_eq_one]
            simp_rw [h1]
            simp [integral_const, Measure.real, μProd, measure_univ]
          · simp only [hik, and_false, ↓reduceIte, true_or]
            have h1 : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
                (P (U i) * P (U i) * P (U k)).trace = (P (U i) * P (U k)).trace := fun U => by
              rw [conj_pureState_sq (U i) hφ]
            simp_rw [h1]
            exact integral_trace_mul_distinct hd hφ hik
        · by_cases hik : i = k
          · subst hik
            simp only [hij, false_and, ↓reduceIte, true_or, or_true]
            have h1 : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
                (P (U i) * P (U j) * P (U i)).trace = (P (U i) * P (U j)).trace := fun U => by
              rw [Matrix.trace_mul_cycle, conj_pureState_sq (U i) hφ]
            simp_rw [h1]
            exact integral_trace_mul_distinct hd hφ hij
          · by_cases hjk : j = k
            · subst hjk
              simp only [hij, false_and, ↓reduceIte, or_true]
              have h1 : ∀ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ,
                  (P (U i) * P (U j) * P (U j)).trace = (P (U i) * P (U j)).trace := fun U => by
                rw [Matrix.mul_assoc, conj_pureState_sq (U j) hφ]
              simp_rw [h1]
              exact integral_trace_mul_distinct hd hφ hij
            · simp only [hij, hik, hjk, false_and, or_self, ↓reduceIte]
              exact integral_trace_mul_three_distinct hd hφ hij hik hjk
      simp_rw [htriple]
      -- Count the 3 partition classes in `(Fin m)^3`.
      have hcount :
          ∑ p : Fin m × Fin m × Fin m,
              (if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then (1 : ℂ)
               else if p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2 then ((d : ℂ)⁻¹)
               else ((d : ℂ)⁻¹) ^ 2) =
            (m : ℂ) + 3 * (m : ℂ) * ((m : ℂ) - 1) * ((d : ℂ)⁻¹) +
              (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * ((d : ℂ)⁻¹) ^ 2 := by
        rw [Fintype.sum_prod_type]
        have hfix_i : ∀ i : Fin m,
            ∑ q : Fin m × Fin m,
                (if i = q.1 ∧ q.1 = q.2 then (1 : ℂ)
                 else if i = q.1 ∨ i = q.2 ∨ q.1 = q.2 then ((d : ℂ)⁻¹)
                 else ((d : ℂ)⁻¹) ^ 2) =
              1 + 3 * ((m : ℂ) - 1) * ((d : ℂ)⁻¹) +
                ((m : ℂ) - 1) * ((m : ℂ) - 2) * ((d : ℂ)⁻¹) ^ 2 := by
          intro i
          rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hj_eq : ∑ k : Fin m,
              (if i = i ∧ i = k then (1 : ℂ)
               else if i = i ∨ i = k ∨ i = k then ((d : ℂ)⁻¹)
               else ((d : ℂ)⁻¹) ^ 2) =
              1 + ((m : ℂ) - 1) * ((d : ℂ)⁻¹) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [and_self, ↓reduceIte]
            congr 1
            rw [Finset.sum_congr rfl (g := fun _ => ((d : ℂ)⁻¹)) fun k hk => by
              simp [(Finset.ne_of_mem_erase hk).symm]]
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
          have hj_ne : ∀ j ∈ Finset.univ.erase i,
              ∑ k : Fin m,
                (if i = j ∧ j = k then (1 : ℂ)
                 else if i = j ∨ i = k ∨ j = k then ((d : ℂ)⁻¹)
                 else ((d : ℂ)⁻¹) ^ 2) =
                2 * ((d : ℂ)⁻¹) + ((m : ℂ) - 2) * ((d : ℂ)⁻¹) ^ 2 := by
            intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            have hij : i ≠ j := hji.symm
            have h2m : 2 ≤ m := by
              have hle : ({i, j} : Finset (Fin m)).card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card (Finset.subset_univ _)
              rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hle
              exact hle
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
            simp only [hij, false_and, ↓reduceIte, true_or, or_true, false_or]
            rw [Finset.sum_congr rfl (g := fun _ => ((d : ℂ)⁻¹) ^ 2) fun k hk => by
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [hki.symm, hkj.symm]]
            rw [Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, show m - 1 - 1 = m - 2 by omega, Nat.cast_sub h2m, Nat.cast_ofNat]
            ring
          rw [hj_eq, Finset.sum_congr rfl hj_ne, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
          ring
        simp_rw [hfix_i]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hcount]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp
    have hre := congrArg Complex.re hcomplex
    have hcomm := Complex.reCLM.integral_comp_comm
      ((hchan_cont.pow 3).matrix_trace.integrable_of_hasCompactSupport (μ := μProd)
        (HasCompactSupport.of_compactSpace _))
    have hval : ∫ U, ((randomUnitaryChannel U (pureState φ) ^ 3).trace).re ∂μProd =
        ((m : ℝ) + 3 * (m : ℝ) * ((m : ℝ) - 1) * ((d : ℝ)⁻¹) +
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((d : ℝ)⁻¹) ^ 2) / (m : ℝ) ^ 3 := by
      have hre_rhs :
          (((m : ℂ) + 3 * (m : ℂ) * ((m : ℂ) - 1) * ((d : ℂ)⁻¹) +
            (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * ((d : ℂ)⁻¹) ^ 2) /
              (m : ℂ) ^ 3).re =
          ((m : ℝ) + 3 * (m : ℝ) * ((m : ℝ) - 1) * ((d : ℝ)⁻¹) +
            (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((d : ℝ)⁻¹) ^ 2) / (m : ℝ) ^ 3 := by
        rw [← Complex.ofReal_re (((m : ℝ) + 3 * (m : ℝ) * ((m : ℝ) - 1) * ((d : ℝ)⁻¹) +
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((d : ℝ)⁻¹) ^ 2) / (m : ℝ) ^ 3)]
        congr 1
        push_cast
        ring
      simpa [Complex.reCLM_apply] using hcomm.trans (hre.trans hre_rhs)
    rw [hval]
    have h1 : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h2 : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ (m : ℝ) ^ 3 := by
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith
    have hnum_le :
        (m : ℝ) + 3 * (m : ℝ) * ((m : ℝ) - 1) * ((d : ℝ)⁻¹) +
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((d : ℝ)⁻¹) ^ 2 ≤
        (m : ℝ) + 3 * (m : ℝ) ^ 2 * ((d : ℝ)⁻¹) + (m : ℝ) ^ 3 * ((d : ℝ)⁻¹) ^ 2 := by
      have hd_inv : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hd_pos.le
      nlinarith [sq_nonneg ((d : ℝ)⁻¹)]
    have hrew : ((m : ℝ) + 3 * (m : ℝ) ^ 2 * ((d : ℝ)⁻¹) + (m : ℝ) ^ 3 * ((d : ℝ)⁻¹) ^ 2) /
        (m : ℝ) ^ 3 = 1 / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * (d : ℝ)) + 1 / (d : ℝ) ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp
    rw [← hrew]
    exact div_le_div_of_nonneg_right hnum_le (by positivity)
  -- Step 3: Combine via Jensen (`(E Y)^3 ≤ E[Y^3]`).
  have hE3 : ∫ U, randomizingDeviation 2 φ U ^ 3 ∂μProd ≤
      Real.sqrt d / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * Real.sqrt d) := by
    have hint_tr : Integrable (fun U =>
        ((randomUnitaryChannel U (pureState φ) ^ 3).trace).re) μProd :=
      (Complex.continuous_re.comp
        ((hchan_cont.pow 3).matrix_trace)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hstep : ∫ U, randomizingDeviation 2 φ U ^ 3 ∂μProd ≤
        Real.sqrt d * (1 / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * (d : ℝ)) + 1 / (d : ℝ) ^ 2) -
          Real.sqrt d / (d : ℝ) ^ 2 := by
      calc ∫ U, randomizingDeviation 2 φ U ^ 3 ∂μProd
          ≤ ∫ U, (Real.sqrt d * ((randomUnitaryChannel U (pureState φ) ^ 3).trace).re -
              Real.sqrt d / (d : ℝ) ^ 2) ∂μProd :=
            integral_mono hdev3_int
              ((hint_tr.const_mul _).sub (integrable_const _)) hpt
        _ = Real.sqrt d * (∫ U, ((randomUnitaryChannel U (pureState φ) ^ 3).trace).re ∂μProd) -
              Real.sqrt d / (d : ℝ) ^ 2 := by
            rw [integral_sub (hint_tr.const_mul _) (integrable_const _), integral_const_mul,
              integral_const]
            simp [Measure.real, μProd, measure_univ]
        _ ≤ Real.sqrt d * (1 / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * (d : ℝ)) + 1 / (d : ℝ) ^ 2) -
              Real.sqrt d / (d : ℝ) ^ 2 := by
            gcongr
    have hsimp : Real.sqrt d * (1 / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * (d : ℝ)) + 1 / (d : ℝ) ^ 2) -
        Real.sqrt d / (d : ℝ) ^ 2 =
        Real.sqrt d / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * Real.sqrt d) := by
      have hsr_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
      rw [Real.sq_sqrt hd_pos.le]
      ring
    linarith
  have hjensen : (∫ U, randomizingDeviation 2 φ U ∂μProd) ^ 3 ≤
      ∫ U, randomizingDeviation 2 φ U ^ 3 ∂μProd :=
    (convexOn_pow 3).map_integral_le (continuous_pow 3).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun U => by
        rw [Set.mem_Ici, randomizingDeviation_eq]; exact schattenNorm_nonneg 2 _)
      hdev_int hdev3_int
  have hE_nn : 0 ≤ ∫ U, randomizingDeviation 2 φ U ∂μProd :=
    integral_nonneg fun U => by rw [randomizingDeviation_eq]; exact schattenNorm_nonneg 2 _
  have hle3 : (∫ U, randomizingDeviation 2 φ U ∂μProd) ^ (3 : ℝ) ≤
      Real.sqrt d / (m : ℝ) ^ 2 + 3 / ((m : ℝ) * Real.sqrt d) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans hjensen hE3
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hE_nn 3) hle3
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul hE_nn, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  exact hrpow

/-! ### Counterexample to literal Lemma 6 for general `r > p ≥ 1` (`main.tex:300-303`) -/

/-- Entrywise integral of centered `A(u) = u φ uᴴ - 𝟙_d / d` vanishes. -/
private theorem integral_centered_pureState_apply {d : ℕ} (hd : 0 < d)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) (a b : Fin d) :
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) -
          maximallyMixedState d) a b ∂(unitaryHaarMeasure d) = 0 := by
  have := unitaryHaarMeasure_isProbabilityMeasure d
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b)) :=
    ((continuous_subtype_val.mul continuous_const).mul
      (continuous_star.comp continuous_subtype_val)).matrix_elem a b
  have hsub : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) -
        maximallyMixedState d) a b) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ => (((U : Matrix (Fin d) (Fin d) ℂ) * pureState φ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b) - maximallyMixedState d a b := rfl
  rw [hsub, integral_sub
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), integral_conj_pureState_apply hd hφ a b, integral_const]
  simp [Measure.real, measure_univ, maximallyMixedState_apply]

/-- For `d = 2` and a unit vector `φ`, the centered matrix `A = U φ Uᴴ - 𝟙₂ / 2` satisfies
`A * A = (1/4) • 1`. -/
private theorem centered_pureState_dim2_sq (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {φ : EuclideanSpace ℂ (Fin 2)} (hφ : ‖φ‖ = 1) :
    let A := (U : Matrix (Fin 2) (Fin 2) ℂ) * pureState φ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ -
      maximallyMixedState 2
    A * A = ((1 / 4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro A
  have hmax : maximallyMixedState 2 = ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [maximallyMixedState_eq_smul_one]; norm_num
  let P := (U : Matrix (Fin 2) (Fin 2) ℂ) * pureState φ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
  have hP2 : P * P = P := conj_pureState_sq U hφ
  have hA : A = P - ((1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [A, P]; rw [hmax]
  simp only [hA, Matrix.sub_mul, Matrix.mul_sub, hP2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Counterexample to literal Lemma 6 (`main.tex:300-305`, Eq. (19)) for general `r > p ≥ 1`**:
At `d = 2`, `p = 10`, `r = 11`, `m = 256`, and `φ = |0⟩` (where `r = p + 1`, so the literal
`main.tex:304` RHS `(d^(1/p) / m^p + r / (m^(p-1) d^(1/p)))^(1/r)` coincides identically with
`(d^((r-p)/p) / m^(r-1) + r / (m^(r-2) d^((r-p)/p)))^(1/r)`), the expected Schatten `10`-norm
strictly exceeds the RHS. -/
theorem lemma_6_counterexample :
    let d : ℕ := 2
    let m : ℕ := 256
    let p : ℝ := 10
    let r : ℝ := 11
    let φ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    ¬ (∫ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ, randomizingDeviation p φ U
          ∂(Measure.pi fun _ : Fin m => unitaryHaarMeasure d) ≤
        ((d : ℝ) ^ ((r - p) / p) / (m : ℝ) ^ (r - 1) +
          r / ((m : ℝ) ^ (r - 2) * (d : ℝ) ^ ((r - p) / p))) ^ (1 / r)) := by
  intro d m p r φ
  have hφ : ‖φ‖ = 1 := by simp [φ]
  let μ := unitaryHaarMeasure 2
  have := unitaryHaarMeasure_isProbabilityMeasure 2
  have := unitaryGroup_pi_borelSpace 2 256
  let μProd : Measure (Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) := Measure.pi fun _ => μ
  have : IsProbabilityMeasure μProd := inferInstance
  let A1 : Matrix.unitaryGroup (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun u => (u : Matrix (Fin 2) (Fin 2) ℂ) * pureState φ * (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ -
      maximallyMixedState 2
  let A : (Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun U => randomUnitaryChannel U (pureState φ) - maximallyMixedState 2
  have hA1_cont : Continuous A1 :=
    ((continuous_subtype_val.mul continuous_const).mul
      (continuous_star.comp continuous_subtype_val)).sub continuous_const
  have hA_eq : ∀ U, A U = ((256 : ℂ)⁻¹) • ∑ j : Fin 256, A1 (U j) := fun U => by
    dsimp only [A, A1]
    rw [randomUnitaryChannel_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hA_cont : Continuous A := by
    have hrew : A = fun U => ((256 : ℂ)⁻¹) • ∑ j : Fin 256, A1 (U j) := funext hA_eq
    rw [hrew]
    exact (continuous_const (y := ((256 : ℂ)⁻¹))).smul (continuous_finsetSum _ fun j _ =>
      hA1_cont.comp (continuous_apply j))
  have hA_herm : ∀ U, (A U).IsHermitian := fun U =>
    (isDensityMatrix_randomUnitaryChannel (by norm_num) U
      (isDensityMatrix_pureState hφ)).posSemidef.isHermitian.sub
      (isDensityMatrix_maximallyMixedState (by norm_num : 0 < 2)).posSemidef.isHermitian
  have hA_tr0 : ∀ U, (A U).trace = 0 := fun U => by
    dsimp only [A]
    rw [Matrix.trace_sub,
      (isDensityMatrix_randomUnitaryChannel (by norm_num) U
        (isDensityMatrix_pureState hφ)).trace_eq_one,
      (isDensityMatrix_maximallyMixedState (by norm_num : 0 < 2)).trace_eq_one, sub_self]
  let Z : (Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) → ℝ := fun U => schattenNorm 2 (A U)
  have hZ_cont : Continuous Z := (continuous_schattenNorm (d := 2) (by norm_num)).comp hA_cont
  have hZ_sq : ∀ U, Z U ^ 2 = ((A U * A U).trace).re := fun U => by
    dsimp only [Z]
    rw [schattenNorm_two_sq, sum_sq_singVal_eq_re_trace_conjTranspose_mul, (hA_herm U).eq]
    rfl
  -- Helper: expectation of a product of entries of `A1` vanishes if some index occurs only once.
  have hvanish_single : ∀ (i0 : Fin 256) (a b : Fin 2)
      (g : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ → ℂ),
      g i0 = (fun u => A1 u a b) →
      ∫ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ, ∏ k : Fin 256, g k (U k) ∂μProd = 0 := by
    intro i0 a b g hg
    rw [MeasureTheory.integral_fintype_prod_eq_prod g]
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rw [hg]
    exact integral_centered_pureState_apply (by norm_num : 0 < 2) hφ a b
  -- Step 1: Exact second moment `E[Z^2] = 1 / 512`.
  have hEZ2 : ∫ U, Z U ^ 2 ∂μProd = 1 / 512 := by
    have hcomplex : ∫ U, (A U * A U).trace ∂μProd = ((1 / 512 : ℝ) : ℂ) := by
      have hexp : ∀ U, (A U * A U).trace =
          ((256 : ℂ)⁻¹) ^ 2 * ∑ q : Fin 256 × Fin 256, (A1 (U q.1) * A1 (U q.2)).trace := by
        intro U
        rw [hA_eq U, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
        refine congrArg (((256 : ℂ)⁻¹) ^ 2 * ·) ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum]
        rw [Fintype.sum_prod_type]
      simp_rw [hexp]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum (s := Finset.univ)
        (f := fun (q : Fin 256 × Fin 256) (U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) =>
          (A1 (U q.1) * A1 (U q.2)).trace) fun q _ =>
        ((hA1_cont.comp (continuous_apply q.1)).mul
          (hA1_cont.comp (continuous_apply q.2))).matrix_trace.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hpair : ∀ q : Fin 256 × Fin 256,
          ∫ U, (A1 (U q.1) * A1 (U q.2)).trace ∂μProd = if q.1 = q.2 then (1 / 2 : ℂ) else 0 := by
        rintro ⟨i, j⟩
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have h1 : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
              (A1 (U i) * A1 (U i)).trace = (1 / 2 : ℂ) := fun U => by
            rw [centered_pureState_dim2_sq (U i) hφ, Matrix.trace_smul, Matrix.trace_one,
              Fintype.card_fin, smul_eq_mul]
            norm_num
          simp_rw [h1]
          simp [integral_const, Measure.real, μProd, measure_univ]
        · simp only [hij, ↓reduceIte]
          have hexp2 : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
              (A1 (U i) * A1 (U j)).trace =
              ∑ ab : Fin 2 × Fin 2, A1 (U i) ab.1 ab.2 * A1 (U j) ab.2 ab.1 := fun U => by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
          simp_rw [hexp2]
          rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
            (f := fun (ab : Fin 2 × Fin 2) (U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) =>
              A1 (U i) ab.1 ab.2 * A1 (U j) ab.2 ab.1) fun ab _ =>
            ((((hA1_cont.comp (continuous_apply i)).matrix_elem ab.1 ab.2).mul
              ((hA1_cont.comp (continuous_apply j)).matrix_elem
                ab.2 ab.1))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)]
          refine Finset.sum_eq_zero fun ab _ => ?_
          let g : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ → ℂ := fun k u =>
            if k = i then A1 u ab.1 ab.2 else if k = j then A1 u ab.2 ab.1 else 1
          have hprod : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
              A1 (U i) ab.1 ab.2 * A1 (U j) ab.2 ab.1 = ∏ k : Fin 256, g k (U k) :=
            fun U => by
              rw [Finset.prod_eq_mul i j hij (by rintro k _ ⟨hki, hkj⟩; simp [g, hki, hkj])
                (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
              simp [g, Ne.symm hij]
          simp_rw [hprod]
          exact hvanish_single i ab.1 ab.2 g (by funext u; simp [g])
      simp_rw [hpair]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hre := congrArg Complex.re hcomplex
    have hcomm := Complex.reCLM.integral_comp_comm
      ((hA_cont.mul hA_cont).matrix_trace.integrable_of_hasCompactSupport (μ := μProd)
        (HasCompactSupport.of_compactSpace _))
    simp_rw [hZ_sq]
    simpa [Complex.reCLM_apply] using hcomm.trans (hre.trans (Complex.ofReal_re _))
  -- Step 2: Upper bound on fourth moment `E[Z^4] ≤ 3 / (4 * 256^2)`.
  have hH1 : ∀ w : Matrix.unitaryGroup (Fin 2) ℂ, (A1 w).IsHermitian := fun w => by
    have hdm := isDensityMatrix_randomUnitaryChannel (m := 1) zero_lt_one (fun _ => w)
      (isDensityMatrix_pureState hφ)
    have hEq : randomUnitaryChannel (fun _ : Fin 1 => w) (pureState φ) =
        (w : Matrix (Fin 2) (Fin 2) ℂ) * pureState φ * (w : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      simp [randomUnitaryChannel_eq]
    rw [hEq] at hdm
    exact hdm.posSemidef.isHermitian.sub
      (isDensityMatrix_maximallyMixedState (by norm_num : 0 < 2)).posSemidef.isHermitian
  have htr_pair_real : ∀ u v : Matrix.unitaryGroup (Fin 2) ℂ,
      (A1 u * A1 v).trace = (((A1 u * A1 v).trace.re : ℝ) : ℂ) := by
    intro u v
    have hconj : star (A1 u * A1 v).trace = (A1 u * A1 v).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hH1 u).eq, (hH1 v).eq,
        Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have htr_pair_le : ∀ u v : Matrix.unitaryGroup (Fin 2) ℂ,
      |(A1 u * A1 v).trace.re| ≤ 1 / 2 := by
    intro u v
    have hcs : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian → Y.IsHermitian →
        ‖(X * Y).trace‖ ^ 2 ≤ ((X * X).trace).re * ((Y * Y).trace).re := by
      intro X Y hX hY
      let x : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 fun q => X q.1 q.2
      let y : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 fun q => Y q.1 q.2
      have hxy : inner ℂ x y = (X * Y).trace := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, x, y, Matrix.trace,
          Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hXba : star (X b a) = X a b := by
          have := congrFun (congrFun hX.eq a) b
          simpa [Matrix.conjTranspose_apply] using this
        rw [hXba, mul_comm]
      have hxx : ‖x‖ ^ 2 = ((X * X).trace).re := by
        have h1 : inner ℂ x x = (X * X).trace := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, Pi.star_apply, x, Matrix.trace,
            Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hXba : star (X b a) = X a b := by
            have := congrFun (congrFun hX.eq a) b
            simpa [Matrix.conjTranspose_apply] using this
          rw [hXba, mul_comm]
        have hre := congrArg Complex.re h1
        simpa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re] using hre
      have hyy : ‖y‖ ^ 2 = ((Y * Y).trace).re := by
        have h1 : inner ℂ y y = (Y * Y).trace := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, Pi.star_apply, y, Matrix.trace,
            Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hYba : star (Y b a) = Y a b := by
            have := congrFun (congrFun hY.eq a) b
            simpa [Matrix.conjTranspose_apply] using this
          rw [hYba, mul_comm]
        have hre := congrArg Complex.re h1
        simpa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re] using hre
      rw [← hxy, ← hxx, ← hyy, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2
    have hsq := hcs (A1 u) (A1 v) (hH1 u) (hH1 v)
    have htr1 : ∀ w : Matrix.unitaryGroup (Fin 2) ℂ, ((A1 w * A1 w).trace).re = 1 / 2 := fun w => by
      rw [centered_pureState_dim2_sq w hφ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      norm_num
    rw [htr1 u, htr1 v] at hsq
    have habs_le : |(A1 u * A1 v).trace.re| ≤ ‖(A1 u * A1 v).trace‖ := Complex.abs_re_le_norm _
    have hsq2 : |(A1 u * A1 v).trace.re| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      le_trans (pow_le_pow_left₀ (abs_nonneg _) habs_le 2) (by linarith)
    nlinarith [abs_nonneg (A1 u * A1 v).trace.re]
  have hEZ4 : ∫ U, Z U ^ 4 ∂μProd ≤ 3 / (4 * (256 : ℝ) ^ 2) := by
    have hZ4_eq : ∀ U, Z U ^ 4 =
        ((256 : ℝ)⁻¹) ^ 4 * ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
          (A1 (U q.1.1) * A1 (U q.1.2)).trace.re * (A1 (U q.2.1) * A1 (U q.2.2)).trace.re := by
      intro U
      have hsq2 : Z U ^ 4 = (Z U ^ 2) ^ 2 := by ring
      rw [hsq2, hZ_sq U]
      have htr_re : (A U * A U).trace.re =
          ((256 : ℝ)⁻¹) ^ 2 * ∑ q : Fin 256 × Fin 256, (A1 (U q.1) * A1 (U q.2)).trace.re := by
        have h1 : (A U * A U).trace =
            (((256 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * ∑ q : Fin 256 × Fin 256,
              (A1 (U q.1) * A1 (U q.2)).trace := by
          rw [hA_eq U, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
          push_cast
          refine congrArg (((256 : ℂ)⁻¹) ^ 2 * ·) ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, Matrix.trace_sum]
          rw [Fintype.sum_prod_type]
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
      rw [htr_re, mul_pow, ← pow_mul, sq (∑ q : Fin 256 × Fin 256, _), Finset.sum_mul_sum]
      conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [hZ4_eq]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum (s := Finset.univ)
      (f := fun (q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256))
        (U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) =>
        (A1 (U q.1.1) * A1 (U q.1.2)).trace.re * (A1 (U q.2.1) * A1 (U q.2.2)).trace.re)
      fun q _ =>
      ((Complex.continuous_re.comp ((hA1_cont.comp (continuous_apply q.1.1)).mul
        (hA1_cont.comp (continuous_apply q.1.2))).matrix_trace).mul
      (Complex.continuous_re.comp ((hA1_cont.comp (continuous_apply q.2.1)).mul
        (hA1_cont.comp (continuous_apply q.2.2))).matrix_trace)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    -- Any quadruple with a singleton index has expectation `0`; all others are bounded by `1/4`.
    have hvanish_quad : ∀ (i j k l : Fin 256),
        (i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨ (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨
        (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨ (l ≠ i ∧ l ≠ j ∧ l ≠ k) →
        ∫ U, (A1 (U i) * A1 (U j)).trace.re * (A1 (U k) * A1 (U l)).trace.re ∂μProd = 0 := by
      intro i j k l huniq
      have hre_eq : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
          (((A1 (U i) * A1 (U j)).trace.re *
          (A1 (U k) * A1 (U l)).trace.re : ℝ) : ℂ) =
          (A1 (U i) * A1 (U j)).trace * (A1 (U k) * A1 (U l)).trace := fun U => by
        rw [Complex.ofReal_mul, ← htr_pair_real (U i) (U j), ← htr_pair_real (U k) (U l)]
      have hcz : ∫ U, (A1 (U i) * A1 (U j)).trace * (A1 (U k) * A1 (U l)).trace ∂μProd = 0 := by
        have hexp : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
            (A1 (U i) * A1 (U j)).trace * (A1 (U k) * A1 (U l)).trace =
            ∑ abcd : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
              A1 (U i) abcd.1.1 abcd.1.2 * A1 (U j) abcd.1.2 abcd.1.1 *
              A1 (U k) abcd.2.1 abcd.2.2 * A1 (U l) abcd.2.2 abcd.2.1 := fun U => by
          conv_lhs => simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        simp_rw [hexp]
        rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
          (f := fun (abcd : (Fin 2 × Fin 2) × (Fin 2 × Fin 2))
            (U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ) =>
            A1 (U i) abcd.1.1 abcd.1.2 * A1 (U j) abcd.1.2 abcd.1.1 *
            A1 (U k) abcd.2.1 abcd.2.2 * A1 (U l) abcd.2.2 abcd.2.1) fun abcd _ =>
          ((((((hA1_cont.comp (continuous_apply i)).matrix_elem abcd.1.1 abcd.1.2).mul
            ((hA1_cont.comp (continuous_apply j)).matrix_elem abcd.1.2 abcd.1.1)).mul
            ((hA1_cont.comp (continuous_apply k)).matrix_elem abcd.2.1 abcd.2.2)).mul
            ((hA1_cont.comp (continuous_apply l)).matrix_elem
              abcd.2.2 abcd.2.1))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)]
        refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, ⟨c, e⟩⟩ _ => ?_
        let g : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ → ℂ := fun t u =>
          (if t = i then A1 u a b else 1) * (if t = j then A1 u b a else 1) *
          (if t = k then A1 u c e else 1) * (if t = l then A1 u e c else 1)
        have hprod : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
            A1 (U i) a b * A1 (U j) b a * A1 (U k) c e * A1 (U l) e c =
            ∏ t : Fin 256, g t (U t) := fun U => by
          dsimp only [g]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_ite_eq', Finset.prod_ite_eq', Finset.prod_ite_eq', Finset.prod_ite_eq']
          simp
        simp_rw [hprod]
        rcases huniq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact hvanish_single i a b g (by funext u; simp [g, h1, h2, h3])
        · exact hvanish_single j b a g (by funext u; simp [g, h1, h2, h3])
        · exact hvanish_single k c e g (by funext u; simp [g, h1, h2, h3])
        · exact hvanish_single l e c g (by funext u; simp [g, h1, h2, h3])
      have hcont_ijkl : Continuous (fun U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ =>
          (A1 (U i) * A1 (U j)).trace * (A1 (U k) * A1 (U l)).trace) :=
        (((hA1_cont.comp (continuous_apply i)).mul
          (hA1_cont.comp (continuous_apply j))).matrix_trace).mul
        (((hA1_cont.comp (continuous_apply k)).mul
          (hA1_cont.comp (continuous_apply l))).matrix_trace)
      have hcomm := Complex.reCLM.integral_comp_comm
        (hcont_ijkl.integrable_of_hasCompactSupport (μ := μProd)
          (HasCompactSupport.of_compactSpace _))
      have hre_pt : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
          ((A1 (U i) * A1 (U j)).trace * (A1 (U k) * A1 (U l)).trace).re =
          (A1 (U i) * A1 (U j)).trace.re * (A1 (U k) * A1 (U l)).trace.re := fun U => by
        rw [← hre_eq U, Complex.ofReal_re]
      simp_rw [← hre_pt]
      simpa [Complex.reCLM_apply, hcz] using hcomm
    have hterm_le : ∀ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
        ∫ U, (A1 (U q.1.1) * A1 (U q.1.2)).trace.re *
          (A1 (U q.2.1) * A1 (U q.2.2)).trace.re ∂μProd ≤
          (if q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 then (1 / 4 : ℝ) else 0) +
          (if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then (1 / 4 : ℝ) else 0) +
          (if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then (1 / 4 : ℝ) else 0) := by
      rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩
      by_cases hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      · have hint_q : Integrable (fun U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ =>
            (A1 (U i) * A1 (U j)).trace.re * (A1 (U k) * A1 (U l)).trace.re) μProd :=
          ((Complex.continuous_re.comp ((hA1_cont.comp (continuous_apply i)).mul
            (hA1_cont.comp (continuous_apply j))).matrix_trace).mul
          (Complex.continuous_re.comp ((hA1_cont.comp (continuous_apply k)).mul
            (hA1_cont.comp (continuous_apply l))).matrix_trace)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hle4 : ∫ U, (A1 (U i) * A1 (U j)).trace.re *
            (A1 (U k) * A1 (U l)).trace.re ∂μProd ≤ 1 / 4 := by
          have hpt_le : ∀ U : Fin 256 → Matrix.unitaryGroup (Fin 2) ℂ,
              (A1 (U i) * A1 (U j)).trace.re * (A1 (U k) * A1 (U l)).trace.re ≤ 1 / 4 := fun U => by
            have h1 := abs_le.mp (htr_pair_le (U i) (U j))
            have h2 := abs_le.mp (htr_pair_le (U k) (U l))
            have habs : |(A1 (U i) * A1 (U j)).trace.re * (A1 (U k) * A1 (U l)).trace.re| ≤
                1 / 4 := by
              rw [abs_mul]
              have := mul_le_mul (htr_pair_le (U i) (U j)) (htr_pair_le (U k) (U l))
                (abs_nonneg _) (by norm_num)
              linarith
            exact le_trans (le_abs_self _) habs
          calc ∫ U, (A1 (U i) * A1 (U j)).trace.re * (A1 (U k) * A1 (U l)).trace.re ∂μProd
              ≤ ∫ _U, (1 / 4 : ℝ) ∂μProd := integral_mono hint_q (integrable_const _) hpt_le
            _ = 1 / 4 := by simp [Measure.real, μProd, measure_univ]
        have hrhs_ge : (1 / 4 : ℝ) ≤
            (if i = j ∧ k = l then (1 / 4 : ℝ) else 0) +
            (if i = k ∧ j = l then (1 / 4 : ℝ) else 0) +
            (if i = l ∧ j = k then (1 / 4 : ℝ) else 0) := by
          rcases hpair with h | h | h
          · rw [ite_eq_left h]; split_ifs <;> norm_num
          · rw [ite_eq_left h]; split_ifs <;> norm_num
          · rw [ite_eq_left h]; split_ifs <;> norm_num
        exact le_trans hle4 hrhs_ge
      · have huniq : (i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨ (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨
            (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨ (l ≠ i ∧ l ≠ j ∧ l ≠ k) := by
          by_contra hno
          push Not at hno hpair
          obtain ⟨h1, h2, h3, h4⟩ := hno
          obtain ⟨hp1, hp2, hp3⟩ := hpair
          by_cases hij : i = j
          · have hkl : k ≠ l := hp1 hij
            by_cases hik : i = k
            · have hli : l ≠ i := fun h => hkl (by rw [← hik, h])
              have hlj : l ≠ j := fun h => hli (by rw [h, ← hij])
              exact hkl (h4 hli hlj).symm
            · exact hkl (h3 (Ne.symm hik) (fun h => hik (by rw [hij, h])))
          · by_cases hik : i = k
            · have hjl : j ≠ l := hp2 hik
              exact hjl (h2 (Ne.symm hij) (fun h => hij (by rw [hik, h])))
            · have hil : i = l := h1 hij hik
              have hjk : j ≠ k := hp3 hil
              exact hij (hil.trans (h2 (Ne.symm hij) hjk).symm)
        rw [hvanish_quad i j k l huniq]
        split_ifs <;> norm_num
    have hsum_le :
        ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
          ∫ U, (A1 (U q.1.1) * A1 (U q.1.2)).trace.re *
            (A1 (U q.2.1) * A1 (U q.2.2)).trace.re ∂μProd ≤
        3 * (256 : ℝ) ^ 2 * (1 / 4) := by
      calc ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
              ∫ U, (A1 (U q.1.1) * A1 (U q.1.2)).trace.re *
                (A1 (U q.2.1) * A1 (U q.2.2)).trace.re ∂μProd
          ≤ ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
              ((if q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 then (1 / 4 : ℝ) else 0) +
               (if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then (1 / 4 : ℝ) else 0) +
               (if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then (1 / 4 : ℝ) else 0)) :=
            Finset.sum_le_sum fun q _ => hterm_le q
        _ = 3 * (256 : ℝ) ^ 2 * (1 / 4) := by
            simp only [Finset.sum_add_distrib]
            have hc1 : ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
                (if q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 then (1 / 4 : ℝ) else 0) =
                (256 : ℝ) ^ 2 * (1 / 4) := by
              rw [Fintype.sum_prod_type]
              simp only [Fintype.sum_prod_type, ite_and]
              have h1 : ∀ i : Fin 256, ∑ j : Fin 256, ∑ k : Fin 256, ∑ l : Fin 256,
                  (if i = j then if k = l then (1 / 4 : ℝ) else 0 else 0) =
                  (256 : ℝ) * (1 / 4) := fun i => by
                rw [Finset.sum_eq_single i]
                · simp [Finset.sum_ite_eq]
                · intro j _ hji; simp [Ne.symm hji]
                · intro h; exact absurd (Finset.mem_univ i) h
              simp_rw [h1]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
            have hc2 : ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
                (if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then (1 / 4 : ℝ) else 0) =
                (256 : ℝ) ^ 2 * (1 / 4) := by
              rw [Fintype.sum_prod_type]
              have h1 : ∀ a : Fin 256 × Fin 256,
                  ∑ b : Fin 256 × Fin 256,
                    (if a.1 = b.1 ∧ a.2 = b.2 then (1 / 4 : ℝ) else 0) = (1 / 4 : ℝ) := by
                rintro ⟨i, j⟩
                rw [Finset.sum_eq_single (i, j)]
                · simp
                · rintro ⟨k, l⟩ _ hne
                  have : ¬ (i = k ∧ j = l) := fun ⟨h1, h2⟩ => hne (by subst h1 h2; rfl)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [h1]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]
              norm_num
            have hc3 : ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
                (if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then (1 / 4 : ℝ) else 0) =
                (256 : ℝ) ^ 2 * (1 / 4) := by
              rw [Fintype.sum_prod_type]
              have h1 : ∀ a : Fin 256 × Fin 256,
                  ∑ b : Fin 256 × Fin 256,
                    (if a.1 = b.2 ∧ a.2 = b.1 then (1 / 4 : ℝ) else 0) = (1 / 4 : ℝ) := by
                rintro ⟨i, j⟩
                rw [Finset.sum_eq_single (j, i)]
                · simp
                · rintro ⟨k, l⟩ _ hne
                  have : ¬ (i = l ∧ j = k) := fun ⟨h1, h2⟩ => hne (by subst h1 h2; rfl)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [h1]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]
              norm_num
            rw [hc1, hc2, hc3]; ring
    calc ((256 : ℝ)⁻¹) ^ 4 * ∑ q : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
            ∫ U, (A1 (U q.1.1) * A1 (U q.1.2)).trace.re *
              (A1 (U q.2.1) * A1 (U q.2.2)).trace.re ∂μProd
        ≤ ((256 : ℝ)⁻¹) ^ 4 * (3 * (256 : ℝ) ^ 2 * (1 / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 3 / (4 * (256 : ℝ) ^ 2) := by norm_num
  -- Step 3: Elementary polynomial lower bound `3 * (1/16)^2 * Z^2 ≤ 2 * (1/16)^3 * Z + Z^4`
  -- gives `E[Z] ≥ 3 / 128`.
  have hEZ_ge : (3 : ℝ) / 128 ≤ ∫ U, Z U ∂μProd := by
    have hpoly : ∀ U, 3 * (1 / 16 : ℝ) ^ 2 * Z U ^ 2 ≤
        2 * (1 / 16 : ℝ) ^ 3 * Z U + Z U ^ 4 := fun U => by
      have hZnn : 0 ≤ Z U := schattenNorm_nonneg 2 _
      have hnn : 0 ≤ (Z U - 1 / 16) ^ 2 * (Z U ^ 2 + 2 * (1 / 16) * Z U) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hZ_int : Integrable Z μProd :=
      hZ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ2_int : Integrable (fun U => Z U ^ 2) μProd :=
      (hZ_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ4_int : Integrable (fun U => Z U ^ 4) μProd :=
      (hZ_cont.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le := integral_mono (hZ2_int.const_mul _) ((hZ_int.const_mul _).add hZ4_int) hpoly
    dsimp only [Pi.add_apply] at hint_le
    rw [integral_const_mul, integral_add (hZ_int.const_mul _) hZ4_int, integral_const_mul,
      hEZ2] at hint_le
    linarith
  -- Step 4: Translate to `p = 10`, `r = 11`: `E[Y] = 2^(-2/5) E[Z] ≥ 1/64`, so `E[Y]^11 ≥ 2^(-66)`
  -- while `RHS^11 < 2^(-66)`.
  have hEY_eq : ∫ U, randomizingDeviation p φ U ∂μProd =
      (2 : ℝ) ^ (1 / p - 1 / 2) * ∫ U, Z U ∂μProd := by
    have hpt : ∀ U, randomizingDeviation p φ U = (2 : ℝ) ^ (1 / p - 1 / 2) * Z U := fun U => by
      rw [randomizingDeviation_eq]
      exact schattenNorm_two_by_two_traceless (by norm_num : (0 : ℝ) < p) (hA_herm U) (hA_tr0 U)
    simp_rw [hpt]
    exact integral_const_mul _ _
  have h2pow : (2 : ℝ) / 3 ≤ (2 : ℝ) ^ (1 / p - 1 / 2) := by
    have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / p - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [p]; norm_num)
    have h2 : (2 : ℝ) / 3 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
        show ((2 : ℝ) / 3)⁻¹ = 3 / 2 by norm_num]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans h2 h1
  have hEY_ge : (1 : ℝ) / 64 ≤ ∫ U, randomizingDeviation p φ U ∂μProd := by
    rw [hEY_eq]
    have hmul := mul_le_mul h2pow hEZ_ge (by norm_num) (by positivity)
    linarith
  intro hle
  have hpow11 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 64) (le_trans hEY_ge hle)
    (by norm_num : (0 : ℝ) ≤ 11)
  have hrhs_nn : 0 ≤ (d : ℝ) ^ ((r - p) / p) / (m : ℝ) ^ (r - 1) +
      r / ((m : ℝ) ^ (r - 2) * (d : ℝ) ^ ((r - p) / p)) := by positivity
  rw [← Real.rpow_mul hrhs_nn, show (1 / r) * 11 = 1 by dsimp only [r]; norm_num,
    Real.rpow_one] at hpow11
  have hL : ((1 : ℝ) / 64) ^ (11 : ℝ) = (2 : ℝ) ^ (-(66 : ℤ)) := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hd_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hd_le2 : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hR_lt : (d : ℝ) ^ ((r - p) / p) / (m : ℝ) ^ (r - 1) +
      r / ((m : ℝ) ^ (r - 2) * (d : ℝ) ^ ((r - p) / p)) < (2 : ℝ) ^ (-(66 : ℤ)) := by
    have hexp1 : (r - p) / p = (1 : ℝ) / 10 := by dsimp only [r, p]; norm_num
    have hexp2 : r - 1 = ((10 : ℕ) : ℝ) := by dsimp only [r]; norm_num
    have hexp3 : r - 2 = ((9 : ℕ) : ℝ) := by dsimp only [r]; norm_num
    rw [hexp1, hexp2, hexp3, Real.rpow_natCast, Real.rpow_natCast]
    have hterm1 : (2 : ℝ) ^ ((1 : ℝ) / 10) / (256 : ℝ) ^ 10 ≤ 2 / (256 : ℝ) ^ 10 :=
      div_le_div_of_nonneg_right hd_le2 (by positivity)
    have hterm2 : (11 : ℝ) / ((256 : ℝ) ^ 9 * (2 : ℝ) ^ ((1 : ℝ) / 10)) ≤
        11 / (256 : ℝ) ^ 9 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hd_ge1 (by positivity : (0 : ℝ) ≤ (256 : ℝ) ^ 9)
      linarith
    dsimp only [d, m, r]
    norm_num at hterm1 hterm2 ⊢
    linarith
  linarith

/-- Same concrete counterexample written directly with the literal `main.tex:303` Eq. (19)
exponents `1 / p`, `p`, and `p - 1` (at `d = 2, p = 10, r = 11, m = 256, φ = |0⟩`). -/
theorem lemma_6_counterexample_literal :
    let d : ℕ := 2
    let m : ℕ := 256
    let p : ℝ := 10
    let r : ℝ := 11
    let φ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    ¬ (∫ U : Fin m → Matrix.unitaryGroup (Fin d) ℂ, randomizingDeviation p φ U
          ∂(Measure.pi fun _ : Fin m => unitaryHaarMeasure d) ≤
        ((d : ℝ) ^ (1 / p) / (m : ℝ) ^ p +
          r / ((m : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 / p))) ^ (1 / r)) := by
  have h := lemma_6_counterexample
  norm_num at h ⊢
  exact h

end Papers.arxiv_2301_02988
