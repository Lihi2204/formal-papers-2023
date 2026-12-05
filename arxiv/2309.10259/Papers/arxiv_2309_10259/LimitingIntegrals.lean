

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Jiangtao Li (https://arxiv.org/abs/2309.10259); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2309.10259/README.md.
-/

public import Papers.arxiv_2309_10259.AnalyticBounds
public import Papers.arxiv_2309_10259.BinaryEncoding
public import Papers.arxiv_2309_10259.MultipleCubeIntegrals
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
/-!
# Limiting Integrals for Rational Deformations of Multiple Zeta-Star Values
Formalizes the global power series of $e_n$, iterated integrals $f_n, g_n$ (Lemmas `\label{111}`,
`\label{two}`), tail-limit integral formulas of $\eta_n$, suffix bounds on
$\widehat{\mathcal{T}}_2$, and coordinate-wise antitonicity (`\label{sleq}`) for `arXiv:2309.10259`.

## Main declarations (`MultipleZeta.RationalDeformation`)

- Global series: `summable_eCoeff_mul_pow_all`, `hasSum_eCoeff_mul_pow_all`.
- $f_n$ (`\label{111}`): `fIntegral`, `fPolyCoeff`, `tendsto_fPolyCoeff_eCoeff`, `fIntegral_eq_sum`,
  `fFn`, `tendsto_fIntegral_eFn`, `fFn_eq_eFn`, `integral_one_add_geomTailSum_mul_eFn`.
- $g_n$ (`\label{two}`): `gIntegral`, `gIntegral_eq_sum`, `gFn`, `tendsto_gIntegral`, `gFn_eq_tsum`,
  `gFn_eq_split`, `one_add_geomTailSum_mul_gFn`, `integral_one_add_geomTailSum_mul_gFn`,
  `continuousOn_gFn`, `one_le_gFn_of_mem_Icc`, `gFn_le_eFn`,
  `integral_one_add_geomTailSum_mul_gFn_lt`, `integral_one_add_geomTailSum_mul_gFn_lower_gap`.
- Tail limits & monotonicity (`\label{sleq}`): `eta_tailConstSeq_one`, `eta_constOneSeq`,
  `eta_dyadicFinRep`, `eta_dyadicFinRep_sub_rationalDeform`, `eta_tailConstSeq_two`,
  `rationalDeform_sub_eta_tailConstSeq_succ_constTwo_ge`,
  `eta_tailConstSeq_succ_constTwo_lt_rationalDeform`,
  `eta_tailConstSeq_constTwo_sub_rationalDeform_le`, `eta_antitone_pointwise`,
  `eta_strictAnti_of_le_ne`, `eta_lt_eFn_one_of_ne`, `rationalDeformIntegrand_le_prod_linear`.

## Source correspondence & errata

Corresponds to `main.tex` (`lines 218–562`, `906–969`). Errata: none.
-/

@[expose] public section

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Private Algebraic and Cube-Integral Helpers -/

private lemma eCoeff_nonneg (n m : ℕ) : 0 ≤ eCoeff n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn <;> [cases m <;> simp; exact (eCoeff_pos hn m).le]

private lemma gCoeff_nonneg (n m : ℕ) : 0 ≤ gCoeff n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn <;> [cases m <;> simp; exact (gCoeff_pos hn m).le]

private lemma bCoeff_pos (m : ℕ) : 0 < bCoeff m := by rw [bCoeff_def]; positivity

private lemma summable_bCoeff : Summable bCoeff := by
  have h1 : Summable (fun m : ℕ ↦ (2 : ℝ) / (m + 1 : ℝ) ^ 2) := by
    have hs := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 : ℝ)
    rw [← summable_nat_add_iff 1] at hs; exact hs.congr fun m ↦ by push_cast; ring
  refine Summable.of_nonneg_of_le (fun m ↦ (bCoeff_pos m).le) (fun m ↦ ?_) h1
  rw [bCoeff_def]; refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  nlinarith [show (0 : ℝ) < m + 1 by positivity]

private lemma tsum_bCoeff_succ : ∑' m : ℕ, bCoeff (m + 1) = 1 := by
  have htel : ∀ m : ℕ, bCoeff m = 2 * ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) := fun m ↦ by
    rw [bCoeff_def]; field_simp [show (m + 1 : ℝ) ≠ 0 by positivity,
      show (m + 2 : ℝ) ≠ 0 by positivity]; ring
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, bCoeff (m + 1) = 1 - 2 / (N + 2 : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, htel (N + 1)]; push_cast
      field_simp [show (N + 2 : ℝ) ≠ 0 by positivity,
        show (N + 3 : ℝ) ≠ 0 by positivity]; ring
  refine tendsto_nhds_unique ((summable_nat_add_iff 1).mpr summable_bCoeff).tendsto_sum_tsum_nat ?_
  rw [show (fun N : ℕ ↦ ∑ m ∈ Finset.range N, bCoeff (m + 1)) =
    fun N : ℕ ↦ 1 - 2 / (N + 2 : ℝ) from funext hpart]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma subProd_cast {M N : ℕ} (h : M = N) (x : Fin N → ℝ) (m : ℕ) :
    subProd (fun i ↦ x (Fin.cast h i)) m = subProd x m := by subst h; rfl

private lemma subProd_castLE {M N : ℕ} (h : M ≤ N) (z : Fin N → ℝ) {m : ℕ} (hm : m ≤ M) :
    subProd (fun i ↦ z (Fin.castLE h i)) m = subProd z m := by
  rw [subProd_def, subProd_def]
  have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin N ↦ i.1 < M) (fun i ↦ if i.1 < m then z i else 1)).symm
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < M),
      if i.1 < m then z i else 1) = 1 := Finset.prod_eq_one fun i hi ↦ by
    simp [show ¬ i.1 < m by have := (Finset.mem_filter.mp hi).2; omega]
  rw [hpart, h1, mul_one]
  exact Finset.prod_bij (fun i _ ↦ Fin.castLE h i)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ hi ↦ Fin.ext (by simpa [Fin.ext_iff] using hi))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma openBox_ae_eq_box (N : ℕ) :
    (Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume] box N := by
  rw [box_def, Set.pi_univ_Icc]; exact Measure.univ_pi_Ioo_ae_eq_Icc

private lemma boxIntegral_mono_on_openBox {N : ℕ} {φ ψ : (Fin N → ℝ) → ℝ}
    (hφ : IntegrableOn φ (box N)) (hψ : IntegrableOn ψ (box N))
    (hle : ∀ x ∈ Set.univ.pi (fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1), φ x ≤ ψ x) :
    boxIntegral N φ ≤ boxIntegral N ψ := by
  have hae : ∀ᵐ x ∂(volume.restrict (box N)),
      x ∈ Set.univ.pi (fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_congr_set (openBox_ae_eq_box N)]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  exact setIntegral_mono_ae_restrict hφ hψ (hae.mono fun x hx ↦ hle x hx)

private lemma subProd_lt_one_of_mem_openBox {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) : subProd x N < 1 := by
  rw [subProd_eq_prod_of_le x le_rfl]
  let i0 : Fin N := ⟨0, hN⟩
  rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i0)]
  have hx0 := hx i0 (Set.mem_univ i0)
  nlinarith [hx0.1, hx0.2, Finset.prod_nonneg (s := Finset.univ.erase i0)
      fun i _ ↦ (hx i (Set.mem_univ i)).1.le,
    show ∏ i ∈ Finset.univ.erase i0, x i ≤ 1 by
      simpa using Finset.prod_le_prod₀ (fun i _ ↦ (hx i (Set.mem_univ i)).1.le)
        (fun i _ ↦ (hx i (Set.mem_univ i)).2.le)]

private lemma sum_range_min_sub_eq_sum_Icc (f : ℕ → ℝ) (n m : ℕ) :
    ∑ j ∈ Finset.range (min (n + 1) (m + 1)), f (m - j) = ∑ l ∈ Finset.Icc (m - n) m, f l := by
  refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_range, lt_min_iff] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range, lt_min_iff] at hj₁ hj₂; omega
  · intro l hl; rw [Finset.mem_Icc] at hl
    exact ⟨m - l, Finset.mem_range.mpr (lt_min_iff.mpr ⟨by omega, by omega⟩), by omega⟩

private lemma sum_range_pow_mul_sum_range (n N : ℕ) (a : ℕ → ℝ) (ha : ∀ l, N < l → a l = 0)
    (v : ℝ) :
    (∑ j ∈ Finset.range (n + 1), v ^ j) * (∑ l ∈ Finset.range (N + 1), a l * v ^ l) =
      ∑ m ∈ Finset.range (n + N + 1),
        (∑ j ∈ Finset.range (min (n + 1) (m + 1)), a (m - j)) * v ^ m := by
  have hrhs : (∑ m ∈ Finset.range (n + N + 1),
      (∑ j ∈ Finset.range (min (n + 1) (m + 1)), a (m - j)) * v ^ m) =
      ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + N + 1),
        if j ≤ m then a (m - j) * v ^ m else 0 := by
    simp_rw [fun m ↦ show (∑ j ∈ Finset.range (min (n + 1) (m + 1)), a (m - j)) * v ^ m =
        ∑ j ∈ Finset.range (n + 1), if j ≤ m then a (m - j) * v ^ m else 0 by
      rw [Finset.sum_mul, ← Finset.sum_filter, show (Finset.range (n + 1)).filter (· ≤ m) =
        Finset.range (min (n + 1) (m + 1)) from by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega]]
    exact Finset.sum_comm
  rw [hrhs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : (Finset.range (N + 1)).image (j + ·) ⊆ Finset.range (n + N + 1) := by
    intro m hm; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm; rw [Finset.mem_range] at hl ⊢; omega
  have hzero : ∀ m ∈ Finset.range (n + N + 1), m ∉ (Finset.range (N + 1)).image (j + ·) →
      (if j ≤ m then a (m - j) * v ^ m else 0) = 0 := fun m _ hnm ↦ by
    by_cases hjm : j ≤ m
    · rw [ite_eq_left hjm, ha (m - j) (by by_contra hle; exact hnm (Finset.mem_image.mpr
        ⟨m - j, Finset.mem_range.mpr (by omega), Nat.add_sub_cancel' hjm⟩)), zero_mul]
    · exact ite_eq_right hjm
  rw [Finset.mul_sum, ← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring

private lemma rationalDeform_append_replicate (n r c : ℕ) (u : List ℕ) :
    rationalDeform n (u ++ List.replicate r c) =
      boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x *
        boxIntegral (c * r) (fun y ↦ ∏ i : Fin r,
          (1 + geomTailSum n (subProd x u.sum * subProd y (c * (i.1 + 1)))))) := by
  have hsum : (u ++ List.replicate r c).sum = u.sum + c * r := by simp [mul_comm]
  have hlen : (u ++ List.replicate r c).length = u.length + r := by simp
  rw [rationalDeform_def, boxIntegral_cast hsum]
  have hcont : ContinuousOn (fun z : Fin (u.sum + c * r) → ℝ ↦
      rationalDeformIntegrand n (u ++ List.replicate r c) (fun i ↦ z (Fin.cast hsum i)))
      (box (u.sum + c * r)) :=
    ((continuous_rationalDeformIntegrand n _).comp
      (continuous_pi fun i ↦ continuous_apply _)).continuousOn
  rw [boxIntegral_add_of_continuousOn hcont]
  refine boxIntegral_congr_box fun x _ ↦ ?_; rw [← boxIntegral_const_mul]
  refine boxIntegral_congr_box fun y _ ↦ ?_
  rw [rationalDeformIntegrand_def, ← (finCongr hlen).symm.prod_comp, Fin.prod_univ_add]
  congr 1
  · rw [rationalDeformIntegrand_def]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show prefixSum (u ++ List.replicate r c)
        (((finCongr hlen).symm (Fin.castAdd r m)).1 + 1) = prefixSum u (m.1 + 1) by
      simp [finCongr, prefixSum_def, List.take_append_of_le_length m.isLt],
      subProd_cast hsum, subProd_append_le x y (prefixSum_le_sum u (m.1 + 1))]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show prefixSum (u ++ List.replicate r c)
        (((finCongr hlen).symm (Fin.natAdd u.length i)).1 + 1) = u.sum + c * (i.1 + 1) by
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, prefixSum_def]
      rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,
        List.take_replicate, List.sum_replicate,
        show u.length + i.1 + 1 - u.length = i.1 + 1 by omega,
        min_eq_left (by omega), smul_eq_mul, mul_comm], subProd_cast hsum, subProd_append_add]

private lemma rationalDeformIntegrand_append_singleton (n : ℕ) (v : List ℕ) (b : ℕ)
    (z : Fin (v.sum + b) → ℝ) :
    rationalDeformIntegrand n (v ++ [b])
        (fun i ↦ z (Fin.cast (by simp : (v ++ [b]).sum = v.sum + b) i)) =
      rationalDeformIntegrand n v (fun i ↦ z (Fin.castAdd b i)) *
        (1 + geomTailSum n (subProd z (v.sum + b))) := by
  have hsum : (v ++ [b]).sum = v.sum + b := by simp
  have hlen : (v ++ [b]).length = v.length + 1 := by simp
  rw [rationalDeformIntegrand_def, ← (finCongr hlen).symm.prod_comp, Fin.prod_univ_castSucc]
  congr 1
  · rw [rationalDeformIntegrand_def]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show prefixSum (v ++ [b]) (((finCongr hlen).symm m.castSucc).1 + 1) =
        prefixSum v (m.1 + 1) by
      simp [finCongr, prefixSum_def, List.take_append_of_le_length m.isLt], subProd_cast hsum,
      ← subProd_castLE (Nat.le_add_right v.sum b) z (prefixSum_le_sum v (m.1 + 1))]; rfl
  · rw [show prefixSum (v ++ [b]) (((finCongr hlen).symm (Fin.last v.length)).1 + 1) = v.sum + b by
      rw [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, ← hlen,
        prefixSum_eq_sum_of_le _ le_rfl, hsum], subProd_cast hsum]

private lemma boxIntegral_append_succ_mul (n : ℕ) (v : List ℕ) (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    boxIntegral (v ++ [k + 1]).sum (fun z ↦
      rationalDeformIntegrand n (v ++ [k + 1]) z * φ (subProd z (v ++ [k + 1]).sum)) =
      boxIntegral (v.sum + k) (fun x ↦
        rationalDeformIntegrand n v (fun i ↦ x (Fin.castAdd k i)) *
          ∫ t in (0 : ℝ)..1,
            (1 + geomTailSum n (subProd x (v.sum + k) * t)) * φ (subProd x (v.sum + k) * t)) := by
  have hsum : (v ++ [k + 1]).sum = (v.sum + k) + 1 := by simp; omega
  have hcast_sum : (v ++ [k + 1]).sum = v.sum + (k + 1) := by simp
  rw [boxIntegral_cast hsum]
  have hcont : ContinuousOn (fun z : Fin ((v.sum + k) + 1) → ℝ ↦
      rationalDeformIntegrand n (v ++ [k + 1]) (fun i ↦ z (Fin.cast hsum i)) *
        φ (subProd (fun i ↦ z (Fin.cast hsum i)) (v ++ [k + 1]).sum)) (box ((v.sum + k) + 1)) :=
    ((continuous_rationalDeformIntegrand n _).comp
      (continuous_pi fun i ↦ continuous_apply _)).continuousOn.mul (hφ.comp (continuous_subProd _ _
        |>.comp (continuous_pi fun i ↦ continuous_apply _)).continuousOn fun z hz ↦
        ⟨subProd_nonneg_of_mem_box (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz _) _,
          subProd_le_one_of_mem_box (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz _) _⟩)
  rw [boxIntegral_add_of_continuousOn hcont]
  refine boxIntegral_congr_box fun x _ ↦ ?_
  have hint : ∀ y : Fin 1 → ℝ,
      rationalDeformIntegrand n (v ++ [k + 1]) (fun i ↦ Fin.append x y (Fin.cast hsum i)) *
        φ (subProd (fun i ↦ Fin.append x y (Fin.cast hsum i)) (v ++ [k + 1]).sum) =
      rationalDeformIntegrand n v (fun i ↦ x (Fin.castAdd k i)) *
        ((1 + geomTailSum n (subProd x (v.sum + k) * y 0)) *
          φ (subProd x (v.sum + k) * y 0)) := fun y ↦ by
    let z' : Fin (v.sum + (k + 1)) → ℝ :=
      fun j ↦ Fin.append x y (Fin.cast (by omega : v.sum + (k + 1) = (v.sum + k) + 1) j)
    have hsub_full : subProd (fun i ↦ Fin.append x y (Fin.cast hsum i)) (v ++ [k + 1]).sum =
        subProd x (v.sum + k) * y 0 := by
      rw [subProd_cast hsum, hsum, subProd_append_add, subProd_eq_prod_of_le y le_rfl,
        Fin.prod_univ_one]
    change rationalDeformIntegrand n (v ++ [k + 1]) (fun i ↦ z' (Fin.cast hcast_sum i)) * _ = _
    rw [rationalDeformIntegrand_append_singleton n v (k + 1) z', show subProd z' (v.sum + (k + 1)) =
        subProd x (v.sum + k) * y 0 from by
      dsimp only [z']; rw [subProd_cast (by omega : v.sum + (k + 1) = (v.sum + k) + 1),
        show v.sum + (k + 1) = (v.sum + k) + 1 by omega, subProd_append_add,
        subProd_eq_prod_of_le y le_rfl, Fin.prod_univ_one],
      hsub_full, show (fun i : Fin v.sum ↦ z' (Fin.castAdd (k + 1) i)) =
        fun i ↦ x (Fin.castAdd k i) from by ext i; exact (congrArg (Fin.append x y)
        (Fin.ext rfl : Fin.cast (by omega) (Fin.castAdd (k + 1) i) =
          Fin.castAdd 1 (Fin.castAdd k i))).trans (Fin.append_left _ _ _), mul_assoc]
  simp_rw [hint]; rw [boxIntegral_const_mul, boxIntegral_one]

/-! ### Global Power Series for $e_n(u)$ -/

section GlobalPowerSeries

private lemma exists_eCoeff_pow_bound (n : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, eCoeff n m * (2 * R) ^ m ≤ C := by
  let S : ℝ := ∑ j ∈ Finset.range n, (2 * R) ^ (j + 1)
  let M : ℕ := ⌈S⌉₊
  let C : ℝ := Finset.sup' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun m ↦ eCoeff n m * (2 * R) ^ m)
  have hC1 : 1 ≤ C := by
    simpa using Finset.le_sup' (fun m ↦ eCoeff n m * (2 * R) ^ m)
      (Finset.mem_range.mpr (Nat.succ_pos M))
  refine ⟨C, zero_lt_one.trans_le hC1, fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ M
    · exact Finset.le_sup' (fun k ↦ eCoeff n k * (2 * R) ^ k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hS_le : S ≤ (k + 1 : ℝ) :=
        (Nat.le_ceil S).trans (by exact_mod_cast (by omega : M ≤ k + 1))
      rw [eCoeff_succ, mul_assoc]
      have hsum : (∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j)) * (2 * R) ^ (k + 1) ≤
          C * (k + 1 : ℝ) := by
        rw [Finset.sum_mul]
        calc ∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j) * (2 * R) ^ (k + 1)
            = ∑ j ∈ Finset.range (min n (k + 1)),
                (eCoeff n (k - j) * (2 * R) ^ (k - j)) * (2 * R) ^ (j + 1) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Finset.mem_range, lt_min_iff] at hj
                rw [mul_assoc, ← pow_add, show (k - j) + (j + 1) = k + 1 by omega]
          _ ≤ ∑ j ∈ Finset.range (min n (k + 1)), C * (2 * R) ^ (j + 1) :=
              Finset.sum_le_sum fun j hj ↦ by
                rw [Finset.mem_range, lt_min_iff] at hj
                exact mul_le_mul_of_nonneg_right (ih (k - j) (by omega)) (by positivity)
          _ ≤ C * S := by
              rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (min_le_left n (k + 1))) (fun _ _ _ ↦ by positivity)
          _ ≤ C * (k + 1 : ℝ) := mul_le_mul_of_nonneg_left hS_le (by linarith)
      calc ((k + 1 : ℝ))⁻¹ *
            ((∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j)) * (2 * R) ^ (k + 1))
          ≤ ((k + 1 : ℝ))⁻¹ * (C * (k + 1 : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Summability of $\sum_{m=0}^\infty \mathrm{eCoeff}\,n\,m \cdot u^m$ for $u \in \mathbb{R}$. -/
theorem summable_eCoeff_mul_pow_all (n : ℕ) (u : ℝ) :
    Summable (fun m ↦ eCoeff n m * u ^ m) := by
  let R : ℝ := max 1 (|u| + 1)
  obtain ⟨C, hCpos, hC⟩ := exists_eCoeff_pow_bound n R (le_max_left _ _)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (eCoeff_nonneg n m)]
  have h2R : (2 * R) ^ m ≠ 0 := by have : 1 ≤ R := le_max_left _ _; positivity
  have hdiv : |u| / (2 * R) ≤ 1 / 2 := by
    have hR1 : 1 ≤ R := le_max_left _ _
    have huR : |u| ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  calc eCoeff n m * |u| ^ m
      = (eCoeff n m * (2 * R) ^ m) * (|u| / (2 * R)) ^ m := by rw [div_pow]; field_simp [h2R]
    _ ≤ C * (1 / 2 : ℝ) ^ m := mul_le_mul (hC m) (pow_le_pow_left₀ (by positivity) hdiv m)
          (by positivity) hCpos.le

private lemma tsum_succ_mul_eCoeff (n : ℕ) (y : ℝ) :
    ∑' k : ℕ, (k + 1 : ℝ) * eCoeff n (k + 1) * y ^ k =
      (∑ j ∈ Finset.range n, y ^ j) * ∑' m : ℕ, eCoeff n m * y ^ m := by
  have hpiece : ∀ j ∈ Finset.range n,
      HasSum (fun m ↦ if j ≤ m then eCoeff n (m - j) * y ^ m else 0)
        (y ^ j * ∑' m, eCoeff n m * y ^ m) := fun j _ ↦ by
    rw [← hasSum_nat_add_iff' j, Finset.sum_eq_zero fun i hi ↦ by
      simp [Nat.not_le_of_lt (Finset.mem_range.mp hi)], sub_zero]
    exact ((summable_eCoeff_mul_pow_all n y).hasSum.mul_left (y ^ j)).congr_fun fun m ↦ by
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
  have hsum := hasSum_sum hpiece
  rw [← Finset.sum_mul] at hsum; rw [← hsum.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [eCoeff_succ, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Finset.sum_mul,
    ← Finset.sum_filter, show (Finset.range n).filter (· ≤ m) = Finset.range (min n (m + 1)) from
      by ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega]

/-- Global power series identity $\sum_{m=0}^\infty \mathrm{eCoeff}\,n\,m \cdot u^m = e_n(u)$. -/
theorem hasSum_eCoeff_mul_pow_all (n : ℕ) (u : ℝ) :
    HasSum (fun m ↦ eCoeff n m * u ^ m) (eFn n u) := by
  let R : ℝ := max 1 (|u| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have huR : |u| < R := lt_of_lt_of_le (lt_add_one |u|) (le_max_right _ _)
  obtain ⟨C, _, hC⟩ := exists_eCoeff_pow_bound n R hR1
  let F : ℝ → ℝ := fun y ↦ ∑' m : ℕ, eCoeff n m * y ^ m
  let g' : ℕ → ℝ → ℝ := fun m y ↦ match m with
    | 0 => 0 | k + 1 => (k + 1 : ℝ) * eCoeff n (k + 1) * y ^ k
  let bnd : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0 | k + 1 => (k + 1 : ℝ) * C * (1 / 2 : ℝ) ^ k
  have hbnd_summ : Summable bnd := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).add
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).mul_left
      C).congr fun k ↦ by simp [bnd]; ring
  have hball : ∀ m z, z ∈ Metric.ball (0 : ℝ) R →
      HasDerivAt (fun t ↦ eCoeff n m * t ^ m) (g' m z) z := fun m z _ ↦ by
    cases m with
    | zero => simpa [g'] using hasDerivAt_const z (eCoeff n 0)
    | succ k => refine ((hasDerivAt_pow (k + 1) z).const_mul _).congr_deriv (by
        simp only [g', Nat.add_sub_cancel]; push_cast; ring)
  have hbound : ∀ m z, z ∈ Metric.ball (0 : ℝ) R → ‖g' m z‖ ≤ bnd m := fun m z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
    cases m with
    | zero => simp [g', bnd]
    | succ k =>
      simp only [g', bnd, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1), abs_of_nonneg (eCoeff_nonneg n (k + 1))]
      have h2R : (2 * R) ^ (k + 1) ≠ 0 := by positivity
      have hdiv : |z| / (2 * R) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc (k + 1 : ℝ) * eCoeff n (k + 1) * |z| ^ k
          = ((k + 1 : ℝ) / (2 * R)) * (eCoeff n (k + 1) * (2 * R) ^ (k + 1)) *
              (|z| / (2 * R)) ^ k := by rw [div_pow, pow_succ (2 * R) k]; field_simp [h2R]
        _ ≤ (k + 1 : ℝ) * C * (1 / 2 : ℝ) ^ k :=
            mul_le_mul (mul_le_mul (div_le_self (by positivity) (by linarith)) (hC (k + 1))
                (mul_nonneg (eCoeff_nonneg n (k + 1)) (by positivity)) (by positivity))
              (pow_le_pow_left₀ (by positivity) hdiv k) (by positivity) (by positivity)
  have hderiv_F : ∀ y ∈ Metric.ball (0 : ℝ) R,
      HasDerivAt F ((∑ j ∈ Finset.range n, y ^ j) * F y) y := fun y hy ↦ by
    have hdF := hasDerivAt_tsum_of_isPreconnected hbnd_summ Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected hball hbound
      (Metric.mem_ball_self hRpos) (summable_eCoeff_mul_pow_all n 0) hy
    rwa [(hbnd_summ.of_norm_bounded fun m ↦ hbound m y hy).tsum_eq_zero_add,
      show g' 0 y = 0 from rfl, zero_add, tsum_succ_mul_eCoeff] at hdF
  let H : ℝ → ℝ := fun y ↦ F y * Real.exp (-(∑ j ∈ Finset.Icc 1 n, y ^ j / (j : ℝ)))
  have hderiv_H : ∀ y ∈ Metric.ball (0 : ℝ) R, HasDerivAt H 0 y := fun y hy ↦ by
    have hpoly : HasDerivAt (fun z ↦ -(∑ j ∈ Finset.Icc 1 n, z ^ j / (j : ℝ)))
        (-(∑ j ∈ Finset.range n, y ^ j)) y := by
      refine (HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j y).div_const (j : ℝ)).neg.congr_deriv
        ?_
      congr 1
      have hsimp : ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) * y ^ (j - 1)) / (j : ℝ) =
          ∑ j ∈ Finset.Icc 1 n, y ^ (j - 1) := Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hjpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hjpos]
      rw [hsimp]
      exact Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ by rw [Finset.mem_range] at hk
                       exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    exact ((hderiv_F y hy).mul hpoly.exp).congr_deriv (by ring)
  have hconst : H u = H 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun y hy ↦ (hderiv_H y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hderiv_H y hy).deriv)
    (Metric.mem_ball.mpr (by simpa [dist_zero_right, Real.norm_eq_abs] using huR))
    (Metric.mem_ball_self hRpos)
  have hH0 : H 0 = 1 := by
    have hF0 : F 0 = 1 := by
      change ∑' m, eCoeff n m * (0 : ℝ) ^ m = 1
      rw [(summable_eCoeff_mul_pow_all n 0).tsum_eq_zero_add]; simp [eCoeff_zero]
    have hsum0 : ∑ j ∈ Finset.Icc 1 n, (0 : ℝ) ^ j / (j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show j ≠ 0 by omega]
    simp [H, hF0, hsum0]
  have hFu : F u = eFn n u := by
    rw [hH0] at hconst; simp only [H, Real.exp_neg, eFn_def] at hconst ⊢
    exact eq_of_mul_inv_eq_one hconst
  rw [← hFu]; exact (summable_eCoeff_mul_pow_all n u).hasSum

end GlobalPowerSeries

/-! ### Iterated Integral $f_n$, Polynomial Coefficients, and Lemma `\label{111}` -/

section IteratedIntegralF

/-- $r$-fold iterated cube integral
$f_{n,r}(u) = \int_{[0, 1]^r} \prod_{i=1}^r (1 + t_n(u x_1 \cdots x_i))\,dx$. -/
noncomputable def fIntegral (n r : ℕ) (u : ℝ) : ℝ :=
  boxIntegral r (fun x ↦ ∏ i : Fin r, (1 + geomTailSum n (u * subProd x (i.1 + 1))))

/-- Definitional formula for `fIntegral`. -/
theorem fIntegral_def (n r : ℕ) (u : ℝ) : fIntegral n r u =
    boxIntegral r (fun x ↦ ∏ i : Fin r, (1 + geomTailSum n (u * subProd x (i.1 + 1)))) := rfl

/-- Base case `fIntegral n 0 u = 1`. -/
@[simp, grind =]
theorem fIntegral_zero (n : ℕ) (u : ℝ) : fIntegral n 0 u = 1 := by simp [fIntegral_def]

/-- Inductive recurrence for `fIntegral n (r + 1) u`. -/
theorem fIntegral_succ (n r : ℕ) (u : ℝ) :
    fIntegral n (r + 1) u =
      ∫ x in (0 : ℝ)..1, (1 + geomTailSum n (u * x)) * fIntegral n r (u * x) := by
  have hcast : r + 1 = 1 + r := by omega
  rw [fIntegral_def, boxIntegral_cast hcast,
    boxIntegral_add_of_continuousOn (Continuous.continuousOn (by fun_prop)), boxIntegral_one]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsplit : (fun y : Fin r → ℝ ↦ ∏ i : Fin (r + 1),
      (1 + geomTailSum n (u * subProd (fun j ↦ Fin.append (fun _ ↦ x) y (Fin.cast hcast j))
        (i.1 + 1)))) = fun y ↦ (1 + geomTailSum n (u * x)) *
        ∏ j : Fin r, (1 + geomTailSum n ((u * x) * subProd y (j.1 + 1))) := by
    ext y; rw [← (finCongr hcast).symm.prod_comp, Fin.prod_univ_add, Fin.prod_univ_one]
    congr 1
    · rw [subProd_cast hcast, show (((finCongr hcast).symm (Fin.castAdd r 0)).1 + 1) = 1 by
          simp [finCongr], subProd_append_le (fun _ : Fin 1 ↦ x) y le_rfl,
        subProd_eq_prod_of_le (fun _ : Fin 1 ↦ x) le_rfl, Fin.prod_univ_one]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [subProd_cast hcast, show ((finCongr hcast).symm (Fin.natAdd 1 j)).1 + 1 = 1 + (j.1 + 1) by
          simp [finCongr]; omega, subProd_append_add,
        subProd_eq_prod_of_le (fun _ : Fin 1 ↦ x) le_rfl, Fin.prod_univ_one, mul_assoc]
  rw [hsplit, boxIntegral_const_mul, fIntegral_def]

/-- Polynomial coefficients of $f_{n,r}(u)$ defined by the iterated-integral recurrence. -/
noncomputable def fPolyCoeff (n : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, m => ((m + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (min (n + 1) (m + 1)), fPolyCoeff n r (m - j)

/-- Base case `fPolyCoeff n 0 0 = 1`. -/
theorem fPolyCoeff_zero_zero (n : ℕ) : fPolyCoeff n 0 0 = 1 := rfl

/-- Base case `fPolyCoeff n 0 (m + 1) = 0`. -/
@[simp, grind =]
theorem fPolyCoeff_zero_succ (n m : ℕ) : fPolyCoeff n 0 (m + 1) = 0 := rfl

/-- Step recurrence for `fPolyCoeff n (r + 1) m`. -/
theorem fPolyCoeff_succ (n r m : ℕ) : fPolyCoeff n (r + 1) m =
    ((m + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (min (n + 1) (m + 1)), fPolyCoeff n r (m - j) := rfl

/-- Constant term `fPolyCoeff n r 0 = 1`. -/
@[simp, grind =]
theorem fPolyCoeff_apply_zero (n r : ℕ) : fPolyCoeff n r 0 = 1 := by
  induction r with | zero => rfl | succ r ih => simp [fPolyCoeff_succ, ih]

/-- All polynomial coefficients `fPolyCoeff n r m` are nonnegative. -/
theorem fPolyCoeff_nonneg (n r m : ℕ) : 0 ≤ fPolyCoeff n r m := by
  induction r generalizing m with
  | zero => cases m <;> simp
  | succ r ih =>
    rw [fPolyCoeff_succ]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun j _ ↦ ih (m - j))

/-- For $m > n r$, `fPolyCoeff n r m = 0`. -/
theorem fPolyCoeff_eq_zero_of_lt {n r m : ℕ} (hm : n * r < m) : fPolyCoeff n r m = 0 := by
  induction r generalizing m with
  | zero => cases m with | zero => simp at hm | succ k => simp
  | succ r ih =>
    rw [fPolyCoeff_succ, Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range, lt_min_iff] at hj; rw [Nat.mul_succ] at hm; exact ih (by omega),
      mul_zero]

/-- $r \mapsto \mathrm{fPolyCoeff}\,n\,r\,m$ is monotone increasing. -/
theorem fPolyCoeff_mono (n m : ℕ) : Monotone (fun r ↦ fPolyCoeff n r m) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  induction r generalizing m with
  | zero => cases m with | zero => simp | succ k => simp [fPolyCoeff_nonneg]
  | succ r ih =>
    rw [fPolyCoeff_succ, fPolyCoeff_succ]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ih (m - j))
      (inv_nonneg.mpr (by positivity))

private lemma fPolyCoeff_succ_split (n r k : ℕ) :
    fPolyCoeff n (r + 1) (k + 1) = ((k + 2 : ℝ))⁻¹ * (fPolyCoeff n r (k + 1) +
        ∑ j ∈ Finset.range (min n (k + 1)), fPolyCoeff n r (k - j)) := by
  rw [fPolyCoeff_succ, show min (n + 1) (k + 1 + 1) = min n (k + 1) + 1 by omega,
    Finset.sum_range_succ', Nat.sub_zero, add_comm]
  push_cast; refine congrArg₂ (· * ·) (by ring) ?_; rw [add_comm]

/-- For all $n, r, m$, $\mathrm{fPolyCoeff}\,n\,r\,m \le \mathrm{eCoeff}\,n\,m$. -/
theorem fPolyCoeff_le_eCoeff (n r m : ℕ) : fPolyCoeff n r m ≤ eCoeff n m := by
  induction r generalizing m with
  | zero => cases m with | zero => simp | succ k => simp [eCoeff_nonneg]
  | succ r ih => cases m with
    | zero => simp
    | succ k =>
      rw [fPolyCoeff_succ_split]
      have hrec : ∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j) =
          (k + 1 : ℝ) * eCoeff n (k + 1) := by
        rw [eCoeff_succ, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      have hsum : fPolyCoeff n r (k + 1) +
          ∑ j ∈ Finset.range (min n (k + 1)), fPolyCoeff n r (k - j) ≤
          (k + 2 : ℝ) * eCoeff n (k + 1) := by
        have hle := add_le_add (ih (k + 1))
          (Finset.sum_le_sum (s := Finset.range (min n (k + 1))) fun j _ ↦ ih (k - j))
        linarith [hrec]
      calc ((k + 2 : ℝ))⁻¹ * (fPolyCoeff n r (k + 1) +
            ∑ j ∈ Finset.range (min n (k + 1)), fPolyCoeff n r (k - j))
          ≤ ((k + 2 : ℝ))⁻¹ * ((k + 2 : ℝ) * eCoeff n (k + 1)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = eCoeff n (k + 1) := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Limit $\lim_{r \to \infty} \mathrm{fPolyCoeff}\,n\,r\,m = \mathrm{eCoeff}\,n\,m$. -/
theorem tendsto_fPolyCoeff_eCoeff (n m : ℕ) :
    Tendsto (fun r ↦ fPolyCoeff n r m) atTop (𝓝 (eCoeff n m)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih => cases m with
    | zero => simp only [fPolyCoeff_apply_zero, eCoeff_zero]; exact tendsto_const_nhds
    | succ k =>
      let L : ℝ := ⨆ r, fPolyCoeff n r (k + 1)
      have hL : Tendsto (fun r ↦ fPolyCoeff n r (k + 1)) atTop (𝓝 L) :=
        tendsto_atTop_ciSup (fPolyCoeff_mono n (k + 1))
          ⟨eCoeff n (k + 1), by rintro _ ⟨r, rfl⟩; exact fPolyCoeff_le_eCoeff n r (k + 1)⟩
      have hL_succ : Tendsto (fun r ↦ fPolyCoeff n (r + 1) (k + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_add_atTop_nat 1)
      rw [show (fun r ↦ fPolyCoeff n (r + 1) (k + 1)) = fun r ↦ ((k + 2 : ℝ))⁻¹ *
          (fPolyCoeff n r (k + 1) + ∑ j ∈ Finset.range (min n (k + 1)), fPolyCoeff n r (k - j))
        from funext fun r ↦ fPolyCoeff_succ_split n r k] at hL_succ
      have hLeq := tendsto_nhds_unique hL_succ (tendsto_const_nhds.mul (hL.add (tendsto_finsetSum _
        fun j hj ↦ by rw [Finset.mem_range, lt_min_iff] at hj; exact ih (k - j) (by omega))))
      have hLe : L = eCoeff n (k + 1) := by
        rw [eCoeff_succ]; have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
        have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
        have hmul : (k + 2 : ℝ) * L = L + ∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j) := by
          nth_rw 1 [hLeq]; rw [← mul_assoc, mul_inv_cancel₀ hk2, one_mul]
        field_simp [hk1]; linarith
      rwa [hLe] at hL

/-- Polynomial expansion $f_{n,r}(u) = \sum_{m=0}^{nr} \mathrm{fPolyCoeff}\,n\,r\,m \cdot u^m$. -/
theorem fIntegral_eq_sum (n r : ℕ) (u : ℝ) :
    fIntegral n r u = ∑ m ∈ Finset.range (n * r + 1), fPolyCoeff n r m * u ^ m := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [fIntegral_succ]
    have hexpand : ∀ x : ℝ, (1 + geomTailSum n (u * x)) * fIntegral n r (u * x) =
        ∑ m ∈ Finset.range (n * (r + 1) + 1),
          ((∑ j ∈ Finset.range (min (n + 1) (m + 1)), fPolyCoeff n r (m - j)) * u ^ m) *
            x ^ m := fun x ↦ by
      rw [one_add_geomTailSum_eq, ih (u * x), sum_range_pow_mul_sum_range n (n * r)
          (fPolyCoeff n r) (fun _ hl ↦ fPolyCoeff_eq_zero_of_lt hl) (u * x),
        show n + n * r + 1 = n * (r + 1) + 1 by ring]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_pow]; ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_finsetSum
      (Finset.range (n * (r + 1) + 1)) fun m _ ↦ Continuous.integrableOn_Ioc (by fun_prop)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, fPolyCoeff_succ]; ring

/-- The limit function $f_n(u) = \lim_{r \to \infty} f_{n,r}(u)$. -/
noncomputable def fFn (n : ℕ) (u : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun r ↦ fIntegral n r u)

/-- Definitional formula for `fFn`. -/
theorem fFn_def (n : ℕ) (u : ℝ) :
    fFn n u = Filter.limUnder Filter.atTop (fun r ↦ fIntegral n r u) := rfl

/-- **Lemma `\label{111}`**: $f_{n,r}(u) \to e_n(u)$ as $r \to \infty$. -/
theorem tendsto_fIntegral_eFn (n : ℕ) (u : ℝ) :
    Tendsto (fun r ↦ fIntegral n r u) atTop (𝓝 (eFn n u)) := by
  let F : ℕ → ℕ → ℝ := fun r m ↦ if m < n * r + 1 then fPolyCoeff n r m * u ^ m else 0
  have hsum_F : ∀ r : ℕ, ∑' m : ℕ, F r m = fIntegral n r u := fun r ↦ by
    rw [fIntegral_eq_sum, tsum_eq_sum (s := Finset.range (n * r + 1))]
    · exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)
    · intro m hm; exact ite_eq_right (Finset.mem_range.not.mp hm)
  have hbound : ∀ r m : ℕ, ‖F r m‖ ≤ eCoeff n m * |u| ^ m := fun r m ↦ by
    by_cases hm : m < n * r + 1
    · simp only [F, hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (fPolyCoeff_nonneg n r m)]
      exact mul_le_mul_of_nonneg_right (fPolyCoeff_le_eCoeff n r m) (by positivity)
    · simp only [F, hm, ↓reduceIte, norm_zero]; exact mul_nonneg (eCoeff_nonneg n m) (by positivity)
  have hpt : ∀ m : ℕ, Tendsto (fun r ↦ F r m) atTop (𝓝 (eCoeff n m * u ^ m)) := fun m ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases m <;> simp [F]
    · exact ((tendsto_fPolyCoeff_eCoeff n m).mul_const (u ^ m)).congr'
        ((eventually_ge_atTop m).mono fun r hr ↦ (ite_eq_left
          (Nat.lt_succ_of_le (le_trans hr (Nat.le_mul_of_pos_left r hn)))).symm)
  rw [← (hasSum_eCoeff_mul_pow_all n u).tsum_eq]
  exact (tendsto_tsum_of_dominated_convergence (summable_eCoeff_mul_pow_all n |u|) hpt
    (Eventually.of_forall hbound)).congr hsum_F

/-- **Lemma `\label{111}`**: $f_n(u) = e_n(u)$ for all $n \in \mathbb{N}$ and $u \in \mathbb{R}$. -/
theorem fFn_eq_eFn (n : ℕ) (u : ℝ) : fFn n u = eFn n u := by
  rw [fFn_def]; exact (tendsto_fIntegral_eFn n u).limUnder_eq

/-- Integral fixed-point identity $\int_0^1 (1 + t_n(ux))\,e_n(ux)\,dx = e_n(u)$. -/
theorem integral_one_add_geomTailSum_mul_eFn (n : ℕ) (u : ℝ) :
    ∫ x in (0 : ℝ)..1, (1 + geomTailSum n (u * x)) * eFn n (u * x) = eFn n u := by
  let Φ : ℝ → ℝ := fun x ↦ x * eFn n (u * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt Φ ((1 + geomTailSum n (u * x)) * eFn n (u * x)) x := fun x _ ↦ by
    have hP : HasDerivAt (fun t ↦ ∑ j ∈ Finset.Icc 1 n, (u * t) ^ j / (j : ℝ))
        (∑ j ∈ Finset.Icc 1 n, (u * x) ^ (j - 1) * u) x := HasDerivAt.fun_sum fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hjpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine (((hasDerivAt_pow j (u * x)).comp x ((hasDerivAt_id x).const_mul u)).div_const
        (j : ℝ)).congr_deriv ?_; field_simp [hjpos]
    refine ((hasDerivAt_id x).mul (by simpa [eFn_def] using hP.exp :
      HasDerivAt (fun t ↦ eFn n (u * t))
        (eFn n (u * x) * ∑ j ∈ Finset.Icc 1 n, (u * x) ^ (j - 1) * u) x)).congr_deriv ?_
    have hsum_eq : x * ∑ j ∈ Finset.Icc 1 n, (u * x) ^ (j - 1) * u = geomTailSum n (u * x) := by
      rw [Finset.mul_sum, geomTailSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      rw [show x * ((u * x) ^ (j - 1) * u) = (u * x) ^ j by
        rw [show x * ((u * x) ^ (j - 1) * u) = (u * x) ^ (j - 1) * (u * x) by ring,
          ← pow_succ, show j - 1 + 1 = j by omega]]
    simp only [id_eq, one_mul]; linear_combination eFn n (u * x) * hsum_eq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((show Continuous (fun x : ℝ ↦ (1 + geomTailSum n (u * x)) * eFn n (u * x)) by
      simp only [eFn_def]; fun_prop).intervalIntegrable 0 1)]
  simp [Φ]

end IteratedIntegralF

/-! ### Even Iterated Integral $g_n$ and Lemma `\label{two}` -/

section IteratedIntegralG

/-- $2r$-fold even iterated cube integral
$g_{n,r}(u) = \int_{[0, 1]^{2r}} \prod_{i=1}^r (1 + t_n(u x_1 \cdots x_{2i}))\,dx$. -/
noncomputable def gIntegral (n r : ℕ) (u : ℝ) : ℝ :=
  boxIntegral (2 * r) (fun x ↦ ∏ i : Fin r, (1 + geomTailSum n (u * subProd x (2 * (i.1 + 1)))))

/-- Definitional formula for `gIntegral`. -/
theorem gIntegral_def (n r : ℕ) (u : ℝ) : gIntegral n r u =
    boxIntegral (2 * r)
      (fun x ↦ ∏ i : Fin r, (1 + geomTailSum n (u * subProd x (2 * (i.1 + 1))))) := rfl

/-- Base case `gIntegral n 0 u = 1`. -/
@[simp, grind =]
theorem gIntegral_zero (n : ℕ) (u : ℝ) : gIntegral n 0 u = 1 := by simp [gIntegral_def]

/-- Two-dimensional cube step recurrence for `gIntegral n (r + 1) u`. -/
theorem gIntegral_succ_box (n r : ℕ) (u : ℝ) :
    gIntegral n (r + 1) u = boxIntegral 2 (fun x ↦
      (1 + geomTailSum n (u * subProd x 2)) * gIntegral n r (u * subProd x 2)) := by
  have hcast : 2 * (r + 1) = 2 + 2 * r := by omega
  rw [gIntegral_def, boxIntegral_cast hcast,
    boxIntegral_add_of_continuousOn (Continuous.continuousOn (by fun_prop))]
  refine boxIntegral_congr_box fun x _ ↦ ?_
  have hsplit : (fun y : Fin (2 * r) → ℝ ↦ ∏ i : Fin (r + 1),
      (1 + geomTailSum n (u * subProd (fun j ↦ Fin.append x y (Fin.cast hcast j))
        (2 * (i.1 + 1))))) = fun y ↦ (1 + geomTailSum n (u * subProd x 2)) *
        ∏ j : Fin r, (1 + geomTailSum n ((u * subProd x 2) * subProd y (2 * (j.1 + 1)))) := by
    ext y; rw [← (finCongr (by omega : r + 1 = 1 + r)).symm.prod_comp, Fin.prod_univ_add,
      Fin.prod_univ_one]
    congr 1
    · rw [subProd_cast hcast, show 2 * (((finCongr (by omega : r + 1 = 1 + r)).symm
          (Fin.castAdd r 0)).1 + 1) = 2 by simp [finCongr], subProd_append_le x y le_rfl]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [subProd_cast hcast, show 2 * (((finCongr (by omega : r + 1 = 1 + r)).symm
          (Fin.natAdd 1 j)).1 + 1) = 2 + 2 * (j.1 + 1) by simp [finCongr]; omega,
        subProd_append_add, mul_assoc]
  rw [hsplit, boxIntegral_const_mul, gIntegral_def]

/-- Polynomial expansion $g_{n,r}(u) = \sum_{m=0}^{nr} \mathrm{cPolyCoeff}\,n\,r\,m \cdot u^m$. -/
theorem gIntegral_eq_sum (n r : ℕ) (u : ℝ) :
    gIntegral n r u = ∑ m ∈ Finset.range (n * r + 1), cPolyCoeff n r m * u ^ m := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [gIntegral_succ_box]
    have hexpand : ∀ x : Fin 2 → ℝ,
        (1 + geomTailSum n (u * subProd x 2)) * gIntegral n r (u * subProd x 2) =
          ∑ m ∈ Finset.range (n * (r + 1) + 1),
            ((∑ j ∈ Finset.range (min (n + 1) (m + 1)), cPolyCoeff n r (m - j)) * u ^ m) *
              (subProd x 2) ^ m := fun x ↦ by
      rw [one_add_geomTailSum_eq, ih (u * subProd x 2), sum_range_pow_mul_sum_range n (n * r)
          (cPolyCoeff n r) (fun _ hl ↦ cPolyCoeff_eq_zero_of_lt hl) (u * subProd x 2),
        show n + n * r + 1 = n * (r + 1) + 1 by ring]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_pow]; ring
    rw [funext hexpand, boxIntegral_def, integral_finsetSum _ fun m _ ↦
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box 2)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change boxIntegral 2 (fun x ↦ ((∑ j ∈ Finset.range (min (n + 1) (m + 1)),
      cPolyCoeff n r (m - j)) * u ^ m) * (subProd x 2) ^ m) = _
    rw [boxIntegral_const_mul, boxIntegral_subProd_pow 2 2 m,
      sum_range_min_sub_eq_sum_Icc (cPolyCoeff n r) n m, cPolyCoeff_succ]
    simp only [min_self, one_div]; ring

/-- Iterated interval-integral recurrence for `gIntegral n (r + 1) u`. -/
theorem gIntegral_succ (n r : ℕ) (u : ℝ) :
    gIntegral n (r + 1) u = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (1 + geomTailSum n (u * (x * y))) * gIntegral n r (u * (x * y)) := by
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦
      (1 + geomTailSum n (u * subProd x 2)) * gIntegral n r (u * subProd x 2)) := by
    simp_rw [gIntegral_eq_sum]; fun_prop
  rw [gIntegral_succ_box, boxIntegral_add_of_continuousOn (a := 1) (b := 1) hcont.continuousOn,
    boxIntegral_one]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_; rw [boxIntegral_one]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show subProd (Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y)) 2 = x * y by
    rw [show (2 : ℕ) = 1 + 1 from rfl, subProd_append_add,
      subProd_eq_prod_of_le (fun _ : Fin 1 ↦ x) le_rfl,
      subProd_eq_prod_of_le (fun _ : Fin 1 ↦ y) le_rfl, Fin.prod_univ_one, Fin.prod_univ_one]]

/-- The limit function $g_n(u) = \lim_{r \to \infty} g_{n,r}(u)$. -/
noncomputable def gFn (n : ℕ) (u : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun r ↦ gIntegral n r u)

/-- Definitional formula for `gFn`. -/
theorem gFn_def (n : ℕ) (u : ℝ) :
    gFn n u = Filter.limUnder Filter.atTop (fun r ↦ gIntegral n r u) := rfl

/-- **Lemma `\label{two}`** (convergence): for $|u| \le 1$,
$g_{n,r}(u) \to \sum_{m=0}^\infty \mathrm{gCoeff}\,n\,m \cdot u^m$ as $r \to \infty$. -/
theorem tendsto_gIntegral (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    Tendsto (fun r ↦ gIntegral n r u) atTop (𝓝 (∑' m : ℕ, gCoeff n m * u ^ m)) := by
  let F : ℕ → ℕ → ℝ := fun r m ↦ if m < n * r + 1 then cPolyCoeff n r m * u ^ m else 0
  have hsum_F : ∀ r : ℕ, ∑' m : ℕ, F r m = gIntegral n r u := fun r ↦ by
    rw [gIntegral_eq_sum, tsum_eq_sum (s := Finset.range (n * r + 1))]
    · exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)
    · intro m hm; exact ite_eq_right (Finset.mem_range.not.mp hm)
  have hbound : ∀ r m : ℕ, ‖F r m‖ ≤ bCoeff m := fun r m ↦ by
    by_cases hm : m < n * r + 1
    · simp only [F, hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (cPolyCoeff_nonneg n r m)]
      exact (mul_le_of_le_one_right (cPolyCoeff_nonneg n r m)
        (pow_le_one₀ (abs_nonneg u) hu)).trans ((cPolyCoeff_le_gCoeff n r m).trans
        (gCoeff_le_bCoeff n m))
    · simp only [F, hm, ↓reduceIte, norm_zero]; exact (bCoeff_pos m).le
  have hpt : ∀ m : ℕ, Tendsto (fun r ↦ F r m) atTop (𝓝 (gCoeff n m * u ^ m)) := fun m ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases m <;> simp [F]
    · exact ((tendsto_cPolyCoeff_gCoeff hn m).mul_const (u ^ m)).congr'
        ((eventually_ge_atTop m).mono fun r hr ↦ (ite_eq_left
          (Nat.lt_succ_of_le (le_trans hr (Nat.le_mul_of_pos_left r hn)))).symm)
  exact (tendsto_tsum_of_dominated_convergence summable_bCoeff hpt
    (Eventually.of_forall hbound)).congr hsum_F

/-- **Lemma `\label{two}`** (power series): for $|u| \le 1$,
$g_n(u) = \sum_{m=0}^\infty \mathrm{gCoeff}\,n\,m \cdot u^m$. -/
theorem gFn_eq_tsum (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    gFn n u = ∑' m : ℕ, gCoeff n m * u ^ m := by
  rw [gFn_def]; exact (tendsto_gIntegral n hu).limUnder_eq

/-- **Lemma `\label{two}`** (split form) for $n \ge 1$ and $u \in (0, 1)$. -/
theorem gFn_eq_split {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gFn n u = 1 + ∑ m ∈ Finset.Icc 1 n, (2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) * u ^ m +
        ∑' m : ℕ, gCoeff n (n + 1 + m) * u ^ (n + 1 + m) := by
  have hu_abs : |u| ≤ 1 := (abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩).le
  rw [gFn_eq_tsum n hu_abs, ← (summable_gCoeff_mul_pow n hu_abs).sum_add_tsum_nat_add (n + 1),
    Finset.sum_range_eq_add_Ico _ (Nat.le_succ_of_le hn), Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc]
  simp only [gCoeff_zero, pow_zero, mul_one]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm; rw [gCoeff_eq_bCoeff hm.2, bCoeff_def]
  · exact tsum_congr fun m ↦ by rw [add_comm m (n + 1)]

/-- **Lemma `\label{two}`** (ODE power series) for $|u| < 1$. -/
theorem one_add_geomTailSum_mul_gFn (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    (1 + geomTailSum n u) * gFn n u =
      1 + ∑' m : ℕ, ((m + 2 : ℝ) ^ 2 * gCoeff n (m + 1)) * u ^ (m + 1) := by
  rw [geomTailSum_def, gFn_eq_tsum n hu.le, one_add_geomTail_mul_gSeries n hu]

private lemma eqOn_geomTail_gFn_series (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Set.EqOn (fun x ↦ (1 + geomTailSum n (u * x)) * gFn n (u * x))
      (fun x ↦ (1 + ∑ j ∈ Finset.Icc 1 n, (u * x) ^ j) * ∑' m : ℕ, gCoeff n m * (u * x) ^ m)
      (Set.uIcc 0 1) := fun x hx ↦ by
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hux : |u * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hu.1, abs_of_nonneg hx.1]
    exact (mul_le_mul hu.2.le hx.2 hx.1 zero_le_one).trans_eq (mul_one 1)
  dsimp only; rw [geomTailSum_def, gFn_eq_tsum n hux]

/-- **Lemma `\label{two}`** (integral expansion) for $u \in (0, 1)$. -/
theorem integral_one_add_geomTailSum_mul_gFn (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, (1 + geomTailSum n (u * x)) * gFn n (u * x) =
      1 + ∑ m ∈ Finset.Icc 1 n, (2 / ((m : ℝ) + 2)) * u ^ m +
        ∑' k : ℕ, ((n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + k + 1) := by
  rw [intervalIntegral.integral_congr (eqOn_geomTail_gFn_series n hu),
    integral_one_add_geomTail_mul_gSeries n hu]

/-- Continuity of $g_n$ on $[0, 1]$. -/
theorem continuousOn_gFn (n : ℕ) : ContinuousOn (gFn n) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ ∑' m : ℕ, gCoeff n m * u ^ m) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
      summable_bCoeff fun m u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gCoeff_nonneg n m), abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (gCoeff_nonneg n m) (pow_le_one₀ hu.1 hu.2)).trans
      (gCoeff_le_bCoeff n m)
  exact hcont.congr fun u hu ↦ gFn_eq_tsum n (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)

/-- For $u \in [0, 1]$, $1 \le g_n(u)$. -/
theorem one_le_gFn_of_mem_Icc (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 1 ≤ gFn n u := by
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  rw [gFn_eq_tsum n hu_abs]
  simpa using (summable_gCoeff_mul_pow n hu_abs).le_tsum 0 fun m _ ↦
    mul_nonneg (gCoeff_nonneg n m) (pow_nonneg hu.1 m)

private lemma gIntegral_le_fIntegral_two_mul (n r : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    gIntegral n r u ≤ fIntegral n (2 * r) u := by
  rw [gIntegral_def, fIntegral_def]
  refine boxIntegral_mono_on
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box (2 * r)))
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box (2 * r)))
    fun x hx ↦ ?_
  let φ : Fin r → Fin (2 * r) := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  have hφ : Function.Injective φ := fun i₁ i₂ h ↦ by
    have := congrArg Fin.val h; dsimp only [φ] at this; exact Fin.ext (by omega)
  rw [show (∏ i : Fin r, (1 + geomTailSum n (u * subProd x (2 * (i.1 + 1))))) =
      ∏ j ∈ Finset.univ.image φ, (1 + geomTailSum n (u * subProd x (j.1 + 1))) by
    rw [Finset.prod_image fun a _ b _ h ↦ hφ h]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [φ]; ring_nf]
  have hnn : ∀ j : Fin (2 * r), 0 ≤ geomTailSum n (u * subProd x (j.1 + 1)) := fun j ↦
    geomTailSum_nonneg (mul_nonneg hu (subProd_nonneg_of_mem_box hx (j.1 + 1)))
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun j _ ↦ by linarith [hnn j]) (fun j _ _ ↦ by linarith [hnn j])

/-- For $u \in [0, 1]$, $g_n(u) \le e_n(u)$. -/
theorem gFn_le_eFn (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : gFn n u ≤ eFn n u := by
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  exact le_of_tendsto_of_tendsto' (by rw [gFn_eq_tsum n hu_abs]; exact tendsto_gIntegral n hu_abs)
    ((tendsto_fIntegral_eFn n u).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩))
    fun r ↦ gIntegral_le_fIntegral_two_mul n r hu.1

/-- Strict integral upper bound for $g_n$ on $(0, 1)$. -/
theorem integral_one_add_geomTailSum_mul_gFn_lt {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, (1 + geomTailSum n (u * x)) * gFn n (u * x) < 1 + geomTailSum n u := by
  rw [intervalIntegral.integral_congr (eqOn_geomTail_gFn_series n hu), geomTailSum_def]
  exact gSeries_integral_lt hn hu

/-- Lower gap estimate $c_1 u \le (1 + t_n(u)) - \int_0^1 (1 + t_n(ux))\,g_n(ux)\,dx$. -/
theorem integral_one_add_geomTailSum_mul_gFn_lower_gap {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    bilipC1 * u ≤ (1 + geomTailSum n u) -
      ∫ x in (0 : ℝ)..1, (1 + geomTailSum n (u * x)) * gFn n (u * x) := by
  rw [intervalIntegral.integral_congr (eqOn_geomTail_gFn_series n hu), geomTailSum_def]
  exact gSeries_integral_lower_gap hn hu

end IteratedIntegralG

/-! ### Tail-Limit Integral Formulas & Coordinate/Suffix Inequalities -/

section TailLimitsAndMonotonicity

private noncomputable def gFnClamped (n : ℕ) (u : ℝ) : ℝ :=
  ∑' m : ℕ, gCoeff n m * (max 0 (min 1 u)) ^ m

private lemma continuous_gFnClamped (n : ℕ) : Continuous (gFnClamped n) := by
  rw [← continuousOn_univ]
  refine continuousOn_tsum (fun m ↦ by fun_prop) summable_bCoeff fun m u _ ↦ ?_
  have h01 : max 0 (min 1 u) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gCoeff_nonneg n m), abs_of_nonneg h01.1]
  exact (mul_le_of_le_one_right (gCoeff_nonneg n m) (pow_le_one₀ h01.1 h01.2)).trans
    (gCoeff_le_bCoeff n m)

private lemma gFnClamped_eq_gFn (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    gFnClamped n t = gFn n t := by
  simp only [gFnClamped, min_eq_right ht.2, max_eq_right ht.1]
  exact (gFn_eq_tsum n (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).symm

private lemma tendsto_eta_tailConstSeq (n c : ℕ) {u : List ℕ} (hu : ∀ a ∈ u, 1 ≤ a) (hc : 1 ≤ c) :
    Tendsto (fun r ↦ rationalDeform n (u ++ List.replicate r c)) atTop
      (𝓝 (eta n (tailConstSeq u c))) := by
  have hbase := (tendsto_rationalDeform_eta n (tailConstSeq_mem_infIndexSet hu hc)).comp
    (tendsto_add_atTop_nat u.length)
  refine hbase.congr fun r ↦ ?_; dsimp only [Function.comp_apply]; congr 1
  refine List.ext_getElem (by simp [add_comm]) fun i hi₁ _ ↦ ?_
  rw [List.getElem_ofFn]; by_cases hiu : i < u.length
  · rw [tailConstSeq_of_lt hiu, List.getElem_append_left hiu]
  · have hle : u.length ≤ i := Nat.le_of_not_lt hiu
    rw [tailConstSeq_of_le hle, List.getElem_append_right hle, List.getElem_replicate]

private lemma fIntegral_le_eFn_one {n r : ℕ} {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    fIntegral n r v ≤ eFn n 1 := by
  rw [fIntegral_eq_sum]
  calc ∑ m ∈ Finset.range (n * r + 1), fPolyCoeff n r m * v ^ m
      ≤ ∑ m ∈ Finset.range (n * r + 1), eCoeff n m * (1 : ℝ) ^ m :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul (fPolyCoeff_le_eCoeff n r m)
          (pow_le_pow_left₀ hv.1 hv.2 m) (pow_nonneg hv.1 m) (eCoeff_nonneg n m)
    _ ≤ eFn n 1 := by
        rw [← (hasSum_eCoeff_mul_pow_all n 1).tsum_eq]
        exact (summable_eCoeff_mul_pow_all n 1).sum_le_tsum _ fun m _ ↦ by
          simpa using eCoeff_nonneg n m

private lemma tendsto_boxIntegral_tail {n : ℕ} {u : List ℕ} (Φ : ℕ → ℝ → ℝ) (Ψ : ℝ → ℝ)
    (hΦ_cont : ∀ r, Continuous (fun x : Fin u.sum → ℝ ↦
      rationalDeformIntegrand n u x * Φ r (subProd x u.sum)))
    (hΦ_bnd : ∀ r v, v ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Φ r v ∧ Φ r v ≤ eFn n 1)
    (hΦ_tend : ∀ v, v ∈ Set.Icc (0 : ℝ) 1 → Tendsto (fun r ↦ Φ r v) atTop (𝓝 (Ψ v))) :
    Tendsto (fun r ↦ boxIntegral u.sum (fun x ↦
      rationalDeformIntegrand n u x * Φ r (subProd x u.sum))) atTop
      (𝓝 (boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * Ψ (subProd x u.sum)))) := by
  let bound : (Fin u.sum → ℝ) → ℝ := fun x ↦ rationalDeformIntegrand n u x * eFn n 1
  have hbound_cont : Continuous bound := by dsimp only [bound]; simp only [eFn_def]; fun_prop
  refine tendsto_integral_of_dominated_convergence bound
    (fun r ↦ ((hΦ_cont r).continuousOn.integrableOn_compact
      (isCompact_box u.sum)).aestronglyMeasurable)
    (hbound_cont.continuousOn.integrableOn_compact (isCompact_box u.sum))
    (fun r ↦ (ae_restrict_iff' (measurableSet_box u.sum)).mpr (ae_of_all _ fun x hx ↦ ?_))
    ((ae_restrict_iff' (measurableSet_box u.sum)).mpr (ae_of_all _ fun x hx ↦ ?_))
  · have hb := hΦ_bnd r _ ⟨subProd_nonneg_of_mem_box hx u.sum, subProd_le_one_of_mem_box hx u.sum⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rationalDeformIntegrand_nonneg_of_mem_box hx),
      abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_left hb.2 (rationalDeformIntegrand_nonneg_of_mem_box hx)
  · exact tendsto_const_nhds.mul (hΦ_tend _
      ⟨subProd_nonneg_of_mem_box hx u.sum, subProd_le_one_of_mem_box hx u.sum⟩)

/-- Tail-limit integral formula for constant-$1$ tails. -/
theorem eta_tailConstSeq_one (n : ℕ) {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    eta n (tailConstSeq u 1) =
      boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * eFn n (subProd x u.sum)) := by
  have htend_eta := tendsto_eta_tailConstSeq n 1 hu le_rfl
  have hrew : (fun r ↦ rationalDeform n (u ++ List.replicate r 1)) = fun r ↦ boxIntegral u.sum
      (fun x ↦ rationalDeformIntegrand n u x * fIntegral n r (subProd x u.sum)) := funext fun r ↦ by
    rw [rationalDeform_append_replicate]; refine boxIntegral_congr_box fun x _ ↦ congrArg _ ?_
    rw [boxIntegral_cast (one_mul r), fIntegral_def]
    refine boxIntegral_congr_box fun y _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [subProd_cast (one_mul r), one_mul]
  rw [hrew] at htend_eta
  have hbnd : ∀ r v, v ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ fIntegral n r v ∧ fIntegral n r v ≤ eFn n 1 := by
    intro r v hv; refine ⟨?_, fIntegral_le_eFn_one hv⟩
    rw [fIntegral_eq_sum]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (fPolyCoeff_nonneg n r m) (pow_nonneg hv.1 m)
  exact tendsto_nhds_unique htend_eta (tendsto_boxIntegral_tail (fIntegral n) (eFn n)
    (fun r ↦ by simp_rw [fIntegral_eq_sum]; fun_prop) hbnd fun v _ ↦ tendsto_fIntegral_eFn n v)

/-- Evaluation $\eta_n(1, 1, 1, \dots) = e_n(1)$. -/
theorem eta_constOneSeq (n : ℕ) : eta n constOneSeq = eFn n 1 := by
  have hrdi : ∀ x : Fin [].sum → ℝ, rationalDeformIntegrand n [] x = 1 := fun x ↦ by
    rw [rationalDeformIntegrand_def]; simp
  rw [show constOneSeq = tailConstSeq [] 1 by rw [tailConstSeq_nil, constOneSeq_def],
    eta_tailConstSeq_one n (by simp)]
  simp_rw [hrdi]; simp

private lemma dyadicFinRep_eq_tailConstSeq {u : List ℕ} (hu : u ≠ []) :
    dyadicFinRep u = tailConstSeq (u.dropLast ++ [u.getLast hu + 1]) 1 := by
  have hsplit := List.dropLast_append_getLast hu
  have hlen : (u.dropLast ++ [u.getLast hu + 1]).length = u.length := by
    have := congrArg List.length hsplit; simpa using this
  have hpos := List.length_pos_of_ne_nil hu
  ext i; rcases lt_trichotomy i (u.length - 1) with hi | rfl | hi
  · have hi_drop : i < u.dropLast.length := by simp [List.length_dropLast]; omega
    rw [dyadicFinRep_of_lt_pred (by omega), tailConstSeq_of_lt (by rw [hlen]; omega),
      List.getElem_append_left hi_drop]
    have hget : (u.dropLast ++ [u.getLast hu])[i]'(by rw [hsplit]; omega) = u[i] := by simp [hsplit]
    rw [← hget, List.getElem_append_left hi_drop]
  · have hlen_drop : u.dropLast.length = u.length - 1 := by simp [List.length_dropLast]
    rw [dyadicFinRep_last hu, tailConstSeq_of_lt (by rw [hlen]; omega),
      List.getElem_append_right (by omega), List.getElem_singleton (by rw [hlen_drop]; omega),
      ← List.getLast_eq_getElem]
  · have hle : u.length ≤ i := by omega
    rw [dyadicFinRep_of_le hle, tailConstSeq_of_le (by rw [hlen]; exact hle)]

private lemma rationalDeformIntegrand_snoc (n : ℕ) (v : List ℕ) (a : ℕ)
    (x : Fin (v ++ [a]).sum → ℝ) :
    rationalDeformIntegrand n (v ++ [a]) x =
      rationalDeformIntegrand n v
        (fun i ↦ x (Fin.castLE (by simp) i)) * (1 + geomTailSum n (subProd x (v ++ [a]).sum)) := by
  have hsum : (v ++ [a]).sum = v.sum + a := by simp
  let x' : Fin (v.sum + a) → ℝ := fun i ↦ x (Fin.cast hsum.symm i)
  have h := rationalDeformIntegrand_append_singleton n v a x'
  have h1 : (fun i : Fin (v ++ [a]).sum ↦ x' (Fin.cast hsum i)) = x := by ext i; simp [x']
  have h2 : (fun i : Fin v.sum ↦ x' (Fin.castAdd a i)) =
      fun i ↦ x (Fin.castLE (by simp) i) := by ext i; rfl
  have h3 : subProd x' (v.sum + a) = subProd x (v ++ [a]).sum :=
    (subProd_cast hsum.symm x (v.sum + a)).trans (congrArg (subProd x) hsum.symm)
  rwa [h1, h2, h3] at h

private lemma boxIntegral_rdi_eq_of_list_eq {n : ℕ} {l₁ l₂ : List ℕ} (h : l₁ = l₂) (ψ : ℝ → ℝ) :
    boxIntegral l₁.sum (fun x ↦ rationalDeformIntegrand n l₁ x * ψ (subProd x l₁.sum)) =
      boxIntegral l₂.sum (fun x ↦ rationalDeformIntegrand n l₂ x * ψ (subProd x l₂.sum)) := by
  subst h; rfl

private lemma rationalDeformIntegrand_dropLast_snoc (n : ℕ) (v : List ℕ) (a : ℕ)
    (h : (v ++ [a]).dropLast.sum ≤ (v ++ [a]).sum) (x : Fin (v ++ [a]).sum → ℝ) :
    rationalDeformIntegrand n (v ++ [a]).dropLast (fun i ↦ x (Fin.castLE h i)) =
      rationalDeformIntegrand n v (fun i ↦ x (Fin.castLE (by simp) i)) := by
  have hdrop : (v ++ [a]).dropLast = v := List.dropLast_concat; revert h; rw [hdrop]; intro _; rfl

/-- Tail-limit integral formula at a dyadic representative `dyadicFinRep u`. -/
theorem eta_dyadicFinRep (n : ℕ) {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    eta n (dyadicFinRep u) =
      boxIntegral u.sum (fun x ↦
        rationalDeformIntegrand n u.dropLast
          (fun i ↦ x (Fin.castLE (by
            have h := congrArg List.sum (List.dropLast_append_getLast hu)
            rw [List.sum_append] at h; exact h ▸ Nat.le_add_right _ _) i)) *
          eFn n (subProd x u.sum)) := by
  induction u using List.reverseRecOn with
  | nil => exact absurd rfl hu
  | append_singleton v a _ =>
    have hu' : ∀ c ∈ (v ++ [a]).dropLast ++ [(v ++ [a]).getLast hu + 1], 1 ≤ c := fun c hc ↦ by
      simp only [List.dropLast_concat, List.getLast_concat, List.mem_append,
        List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hu1 c (List.mem_append_left _ hc)
      · exact Nat.le_add_left 1 _
    have hsum_eq : v.sum + a = (v ++ [a]).sum := by simp
    rw [dyadicFinRep_eq_tailConstSeq hu, eta_tailConstSeq_one n hu',
      boxIntegral_rdi_eq_of_list_eq (by simp :
        (v ++ [a]).dropLast ++ [(v ++ [a]).getLast hu + 1] = v ++ [a + 1]) (eFn n),
      boxIntegral_append_succ_mul n v a (by simp only [eFn_def]; fun_prop :
        ContinuousOn (fun t ↦ eFn n t) (Set.Icc 0 1)), boxIntegral_cast hsum_eq]
    refine boxIntegral_congr_box fun x _ ↦ ?_
    rw [(subProd_cast hsum_eq x (v.sum + a)).trans (congrArg (subProd x) hsum_eq),
      integral_one_add_geomTailSum_mul_eFn n (subProd x (v ++ [a]).sum),
      rationalDeformIntegrand_dropLast_snoc]; rfl

/-- Integral formula for the jump $\eta_n(\mathrm{dyadicFinRep}(u)) - T_n(u)$. -/
theorem eta_dyadicFinRep_sub_rationalDeform (n : ℕ) {u : List ℕ} (hu : u ≠ [])
    (hu1 : ∀ c ∈ u, 1 ≤ c) :
    eta n (dyadicFinRep u) - rationalDeform n u =
      boxIntegral u.sum (fun x ↦
        rationalDeformIntegrand n u.dropLast
          (fun i ↦ x (Fin.castLE (by
            have h := congrArg List.sum (List.dropLast_append_getLast hu)
            rw [List.sum_append] at h; exact h ▸ Nat.le_add_right _ _) i)) *
          deltaFn n (subProd x u.sum)) := by
  induction u using List.reverseRecOn with
  | nil => exact absurd rfl hu
  | append_singleton v a _ =>
    rw [eta_dyadicFinRep n hu hu1, rationalDeform_def]
    have hcont1 : Continuous (fun x : Fin (v ++ [a]).sum → ℝ ↦
        rationalDeformIntegrand n (v ++ [a]).dropLast (fun i ↦ x (Fin.castLE (by
          have h := congrArg List.sum (List.dropLast_append_getLast hu)
          rw [List.sum_append] at h; exact h ▸ Nat.le_add_right _ _) i)) *
          eFn n (subProd x (v ++ [a]).sum)) := by simp only [eFn_def]; fun_prop
    rw [← boxIntegral_sub_fun (hcont1.continuousOn.integrableOn_compact (isCompact_box _))
      ((continuous_rationalDeformIntegrand n _).continuousOn.integrableOn_compact
        (isCompact_box _))]
    refine boxIntegral_congr_box fun x _ ↦ ?_
    rw [rationalDeformIntegrand_dropLast_snoc, rationalDeformIntegrand_snoc, deltaFn_def,
      geomTailSum_def]; ring

/-- Tail-limit integral formula for constant-$2$ tails. -/
theorem eta_tailConstSeq_two (n : ℕ) {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    eta n (tailConstSeq u 2) =
      boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * gFn n (subProd x u.sum)) := by
  have htend_eta := tendsto_eta_tailConstSeq n 2 hu (by omega)
  have hrew : (fun r ↦ rationalDeform n (u ++ List.replicate r 2)) = fun r ↦
      boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * gIntegral n r (subProd x u.sum)) :=
    funext fun r ↦ by rw [rationalDeform_append_replicate]; rfl
  rw [hrew] at htend_eta
  have hbnd : ∀ r v, v ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ gIntegral n r v ∧ gIntegral n r v ≤ eFn n 1 := by
    intro r v hv
    refine ⟨?_, (gIntegral_le_fIntegral_two_mul n r hv.1).trans (fIntegral_le_eFn_one hv)⟩
    rw [gIntegral_eq_sum]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (cPolyCoeff_nonneg n r m) (pow_nonneg hv.1 m)
  refine tendsto_nhds_unique htend_eta (tendsto_boxIntegral_tail (gIntegral n) (gFn n)
    (fun r ↦ by simp_rw [gIntegral_eq_sum]; fun_prop) hbnd fun v hv ↦ ?_)
  have hv_abs : |v| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
  rw [gFn_eq_tsum n hv_abs]; exact tendsto_gIntegral n hv_abs

/-- Lower bi-Lipschitz suffix difference bound on $\widehat{\mathcal{T}}_2$. -/
theorem rationalDeform_sub_eta_tailConstSeq_succ_constTwo_ge {n : ℕ} (hn : 1 ≤ n)
    {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) {a : ℕ} (ha : 1 ≤ a) :
    bilipC1 * (2 : ℝ)⁻¹ ^ (u.sum + a) ≤
      rationalDeform n (u ++ [a]) - eta n (tailConstSeq (u ++ [a + 1]) 2) := by
  have hu' : ∀ c ∈ u ++ [a + 1], 1 ≤ c := fun c hc ↦ by
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl <;> [exact hu c hc; omega]
  let Φ₁ : (Fin (u.sum + a) → ℝ) → ℝ := fun x ↦
    rationalDeformIntegrand n u (fun i ↦ x (Fin.castAdd a i)) *
      (1 + geomTailSum n (subProd x (u.sum + a)))
  let Φ₂ : (Fin (u.sum + a) → ℝ) → ℝ := fun x ↦
    rationalDeformIntegrand n u (fun i ↦ x (Fin.castAdd a i)) *
      ∫ t in (0 : ℝ)..1,
        (1 + geomTailSum n (subProd x (u.sum + a) * t)) * gFn n (subProd x (u.sum + a) * t)
  have hcont_int : ContinuousOn (fun x : Fin (u.sum + a) → ℝ ↦
      ∫ t in (0 : ℝ)..1, (1 + geomTailSum n (subProd x (u.sum + a) * t)) *
        gFn n (subProd x (u.sum + a) * t)) (box (u.sum + a)) := by
    let g_c : (Fin (u.sum + a) → ℝ) → ℝ → ℝ := fun x t ↦
      (1 + geomTailSum n (subProd x (u.sum + a) * t)) * gFnClamped n (subProd x (u.sum + a) * t)
    have hcont_c : Continuous g_c.uncurry :=
      Continuous.mul (by fun_prop) ((continuous_gFnClamped n).comp (by fun_prop))
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_c 0 1).continuousOn.congr fun x hx ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [show g_c x t = (1 + geomTailSum n (subProd x (u.sum + a) * t)) *
        gFnClamped n (subProd x (u.sum + a) * t) from rfl,
      gFnClamped_eq_gFn n ⟨mul_nonneg (subProd_nonneg_of_mem_box hx _) ht.1,
        (mul_le_mul (subProd_le_one_of_mem_box hx _) ht.2 ht.1 zero_le_one).trans_eq (mul_one 1)⟩]
  have hphi1 : IntegrableOn Φ₁ (box (u.sum + a)) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box _)
  have hphi2 : IntegrableOn Φ₂ (box (u.sum + a)) :=
    ((Continuous.continuousOn (by fun_prop)).mul hcont_int).integrableOn_compact (isCompact_box _)
  have hpow_int : bilipC1 * (2 : ℝ)⁻¹ ^ (u.sum + a) =
      boxIntegral (u.sum + a) (fun x ↦ bilipC1 * subProd x (u.sum + a)) := by
    rw [boxIntegral_const_mul]
    have h1pow := boxIntegral_subProd_pow (u.sum + a) (u.sum + a) 1
    rw [min_self, show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num, one_div, ← inv_pow] at h1pow
    simpa only [pow_one] using congrArg (bilipC1 * ·) h1pow.symm
  rw [show rationalDeform n (u ++ [a]) = boxIntegral (u.sum + a) Φ₁ by
      rw [rationalDeform_def, boxIntegral_cast (by simp : (u ++ [a]).sum = u.sum + a)]
      exact boxIntegral_congr_box fun x _ ↦ rationalDeformIntegrand_append_singleton n u a x,
    show eta n (tailConstSeq (u ++ [a + 1]) 2) = boxIntegral (u.sum + a) Φ₂ from
      (eta_tailConstSeq_two n hu').trans (boxIntegral_append_succ_mul n u a (continuousOn_gFn n)),
    ← boxIntegral_sub_fun hphi1 hphi2, hpow_int]
  refine boxIntegral_mono_on_openBox
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box _))
    (hphi1.sub hphi2) fun x hx ↦ ?_
  have hx_box : x ∈ box (u.sum + a) := fun i _ ↦ Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))
  have hsub_pos : 0 < subProd x (u.sum + a) := by
    rw [subProd_eq_prod_of_le x le_rfl]; exact Finset.prod_pos fun i _ ↦ (hx i (Set.mem_univ i)).1
  have hgap := integral_one_add_geomTailSum_mul_gFn_lower_gap hn
    ⟨hsub_pos, subProd_lt_one_of_mem_openBox (by omega) hx⟩
  have hrdi : 1 ≤ rationalDeformIntegrand n u (fun i ↦ x (Fin.castAdd a i)) :=
    one_le_rationalDeformIntegrand_of_mem_box
      (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hx_box (Fin.castAdd a i))
  dsimp only [Φ₁, Φ₂]; rw [← mul_sub]
  exact (show bilipC1 * subProd x (u.sum + a) ≤ 1 * _ by linarith).trans (mul_le_mul_of_nonneg_right
    hrdi ((mul_nonneg bilipC1_pos.le hsub_pos.le).trans hgap))

/-- Strict separation $\eta_n(\mathrm{tailConstSeq}\,(u \mathbin{+\!\!+} [a + 1])\,2)
< T_n(u \mathbin{+\!\!+} [a])$ for $n \ge 1$ and $a \ge 1$. -/
theorem eta_tailConstSeq_succ_constTwo_lt_rationalDeform {n : ℕ} (hn : 1 ≤ n)
    {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) {a : ℕ} (ha : 1 ≤ a) :
    eta n (tailConstSeq (u ++ [a + 1]) 2) < rationalDeform n (u ++ [a]) := by
  have hge := rationalDeform_sub_eta_tailConstSeq_succ_constTwo_ge hn hu ha
  have hpos : 0 < bilipC1 * (2 : ℝ)⁻¹ ^ (u.sum + a) := mul_pos bilipC1_pos (by positivity)
  linarith

/-- Linear-factor bound on `rationalDeformIntegrand` over $[0, 1]^{\mathrm{sum}\,u}$. -/
theorem rationalDeformIntegrand_le_prod_linear (n : ℕ) {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c)
    {x : Fin u.sum → ℝ} (hx : x ∈ box u.sum) :
    rationalDeformIntegrand n u x ≤ ∏ i : Fin u.sum, (1 + (n : ℝ) * subProd x (i.1 + 1)) := by
  have hpre_pos : ∀ m : Fin u.length, 1 ≤ prefixSum u (m.1 + 1) := fun m ↦ by
    cases u with
    | nil => exact absurd m.isLt (by simp)
    | cons a _ => rw [prefixSum_cons_succ]; have ha : 1 ≤ a := hu a List.mem_cons_self; omega
  have hpre_strict : ∀ (v : List ℕ), (∀ c ∈ v, 1 ≤ c) →
      ∀ {i j : ℕ}, i < j → j ≤ v.length → prefixSum v i < prefixSum v j := fun v hv ↦ by
    induction v with
    | nil => intro i j hij hj; simp at hj; omega
    | cons a vs ih =>
      intro i j hij hj; have ha : 1 ≤ a := hv a List.mem_cons_self
      have hvs : ∀ c ∈ vs, 1 ≤ c := fun c hc ↦ hv c (List.mem_cons_of_mem a hc)
      cases i with
      | zero => cases j with
        | zero => omega | succ _ => rw [prefixSum_zero, prefixSum_cons_succ]; omega
      | succ i' => cases j with
        | zero => omega | succ j' =>
          rw [prefixSum_cons_succ, prefixSum_cons_succ]
          have := ih hvs (by omega : i' < j') (by simpa using hj); omega
  let φ : Fin u.length → Fin u.sum := fun m ↦ ⟨prefixSum u (m.1 + 1) - 1,
    by have := hpre_pos m; have := prefixSum_le_sum u (m.1 + 1); omega⟩
  have hφ : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hval : prefixSum u (m₁.1 + 1) = prefixSum u (m₂.1 + 1) := by
      have := congrArg Fin.val hm; dsimp only [φ] at this
      have := hpre_pos m₁; have := hpre_pos m₂; omega
    rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
    · exact absurd hval (hpre_strict u hu (Nat.add_lt_add_right hlt 1) m₂.isLt).ne
    · exact Fin.ext heq
    · exact absurd hval.symm (hpre_strict u hu (Nat.add_lt_add_right hgt 1) m₁.isLt).ne
  rw [rationalDeformIntegrand_def]
  refine (Finset.prod_le_prod₀ (fun m _ ↦ by
      linarith [geomTailSum_nonneg (n := n)
        (subProd_nonneg_of_mem_box hx (prefixSum u (m.1 + 1)))]) fun m _ ↦
      add_le_add le_rfl (geomTailSum_le_mul_of_mem_Icc n
        ⟨subProd_nonneg_of_mem_box hx _, subProd_le_one_of_mem_box hx _⟩)).trans ?_
  rw [show (∏ m : Fin u.length, (1 + (n : ℝ) * subProd x (prefixSum u (m.1 + 1)))) =
      ∏ i ∈ Finset.univ.image φ, (1 + (n : ℝ) * subProd x (i.1 + 1)) by
    rw [Finset.prod_image fun a _ b _ h ↦ hφ h]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [show (φ m).1 + 1 = prefixSum u (m.1 + 1) by dsimp only [φ]; have := hpre_pos m; omega]]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _ ↦ by
      linarith [mul_nonneg (Nat.cast_nonneg n) (subProd_nonneg_of_mem_box hx (i.1 + 1))])
    fun i _ _ ↦ by
      linarith [mul_nonneg (Nat.cast_nonneg n) (subProd_nonneg_of_mem_box hx (i.1 + 1))]

private lemma boxIntegral_gFn_sub_one_le (n a : ℕ) (ha : 2 ≤ a)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    boxIntegral a (fun y ↦ (1 + geomTailSum n (v * subProd y a)) * gFn n (v * subProd y a) - 1) ≤
      (4 * (2 : ℝ)⁻¹ ^ a) * v := by
  have hv0 : 0 ≤ v := hv.1
  let openA : Set (Fin a → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
  let μ : Measure (Fin a → ℝ) := volume.restrict openA
  let term : ℕ → ℝ := fun m ↦
    ((m + 2 : ℝ) ^ 2 * gCoeff n (m + 1) * v ^ (m + 1)) / (m + 2 : ℝ) ^ a
  let F : ℕ → (Fin a → ℝ) → ℝ := fun m y ↦
    ((m + 2 : ℝ) ^ 2 * gCoeff n (m + 1) * v ^ (m + 1)) * (subProd y a) ^ (m + 1)
  have haeA : openA =ᵐ[volume] box a := openBox_ae_eq_box a
  have hF_eq : Set.EqOn
      (fun y ↦ (1 + geomTailSum n (v * subProd y a)) * gFn n (v * subProd y a) - 1)
      (fun y ↦ ∑' m : ℕ, F m y) openA := fun y hy ↦ by
    have hw_nn : 0 ≤ subProd y a := subProd_nonneg_of_mem_box
      (fun i _ ↦ Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))) a
    have hvw_abs : |v * subProd y a| < 1 := by
      rw [abs_mul, abs_of_nonneg hv0, abs_of_nonneg hw_nn]
      exact (mul_le_of_le_one_left hw_nn hv.2).trans_lt
        (subProd_lt_one_of_mem_openBox (by omega) hy)
    dsimp only; rw [one_add_geomTailSum_mul_gFn n hvw_abs, add_sub_cancel_left]
    exact tsum_congr fun m ↦ by simp only [F, mul_pow]; ring
  have hF_val : ∀ m : ℕ, ∫ y, F m y ∂μ = term m := fun m ↦ by
    change ∫ y in openA, F m y = _; rw [setIntegral_congr_set haeA]
    change boxIntegral a (fun y ↦
      ((m + 2 : ℝ) ^ 2 * gCoeff n (m + 1) * v ^ (m + 1)) * (subProd y a) ^ (m + 1)) = _
    rw [boxIntegral_const_mul, boxIntegral_subProd_pow a a (m + 1), min_self]; dsimp only [term]
    push_cast; ring
  have hF_norm : ∀ m : ℕ, ∫ y, ‖F m y‖ ∂μ = term m := fun m ↦ by
    have hnn : Set.EqOn (fun y ↦ ‖F m y‖) (F m) openA := fun y hy ↦ Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (gCoeff_nonneg n (m + 1)))
        (pow_nonneg hv0 _)) (pow_nonneg (subProd_nonneg_of_mem_box
          (fun i _ ↦ Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))) a) _))
    change ∫ y in openA, ‖F m y‖ = _
    rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hnn]; exact hF_val m
  have hF_bound : ∀ m : ℕ, term m ≤ (4 * (2 : ℝ)⁻¹ ^ a * v) * bCoeff (m + 1) := fun m ↦ by
    have hdiv_pow : (m + 2 : ℝ) ^ 2 / (m + 2 : ℝ) ^ a ≤ 4 * (2 : ℝ)⁻¹ ^ a := by
      rw [show (m + 2 : ℝ) ^ a = (m + 2 : ℝ) ^ 2 * (m + 2 : ℝ) ^ (a - 2) by
        rw [← pow_add, show 2 + (a - 2) = a by omega], div_mul_eq_div_div,
        div_self (by positivity : (m + 2 : ℝ) ^ 2 ≠ 0)]
      exact (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ m + 2) (a - 2))).trans_eq (by
        rw [inv_pow, show (2 : ℝ) ^ a = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (a - 2) by
          rw [← pow_add, show 2 + (a - 2) = a by omega]]; field_simp; norm_num)
    rw [show term m = ((m + 2 : ℝ) ^ 2 / (m + 2 : ℝ) ^ a) * gCoeff n (m + 1) * v ^ (m + 1) by
        dsimp only [term]; ring,
      show (4 * (2 : ℝ)⁻¹ ^ a * v) * bCoeff (m + 1) = (4 * (2 : ℝ)⁻¹ ^ a) * bCoeff (m + 1) * v by
        ring]
    exact mul_le_mul (mul_le_mul hdiv_pow (gCoeff_le_bCoeff n (m + 1)) (gCoeff_nonneg n (m + 1))
      (by positivity)) (by simpa using pow_le_pow_of_le_one hv0 hv.2 (Nat.succ_pos m))
      (pow_nonneg hv0 _) (mul_nonneg (by positivity) (bCoeff_pos (m + 1)).le)
  have hb_summ : Summable (fun m : ℕ ↦ (4 * (2 : ℝ)⁻¹ ^ a * v) * bCoeff (m + 1)) :=
    ((summable_nat_add_iff 1).mpr summable_bCoeff).mul_left _
  have hsumm_norm : Summable (fun m : ℕ ↦ ∫ y, ‖F m y‖ ∂μ) := by
    simp_rw [hF_norm]; exact Summable.of_nonneg_of_le (fun m ↦ by
      dsimp only [term]; exact div_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (gCoeff_nonneg n (m + 1))) (pow_nonneg hv0 _)) (by positivity)) hF_bound hb_summ
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun m ↦ ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_box a)).mono_set (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)) hsumm_norm
  rw [boxIntegral_def, ← setIntegral_congr_set haeA]
  change ∫ y, (1 + geomTailSum n (v * subProd y a)) * gFn n (v * subProd y a) - 1 ∂μ ≤ _
  rw [integral_congr_ae ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mpr
    (ae_of_all _ hF_eq)), ← htsum_int, tsum_congr hF_val]
  have hsumm_val : Summable term := by simpa only [hF_norm] using hsumm_norm
  exact (hsumm_val.tsum_le_tsum hF_bound hb_summ).trans_eq (by
    rw [tsum_mul_left, tsum_bCoeff_succ, mul_one])

/-- Upper suffix difference bound
$\eta_n(\mathrm{tailConstSeq}\,(u \mathbin{+\!\!+} [a])\,2) - T_n(u)
\le 8 e^{2n} \cdot 2^{-(\mathrm{sum}\,u + a)}$. -/
theorem eta_tailConstSeq_constTwo_sub_rationalDeform_le {n : ℕ} (hn : 1 ≤ n)
    {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) {a : ℕ} (ha : 2 ≤ a) :
    eta n (tailConstSeq (u ++ [a]) 2) - rationalDeform n u ≤
      (8 * Real.exp (2 * (n : ℝ))) * (2 : ℝ)⁻¹ ^ (u.sum + a) := by
  have hu' : ∀ c ∈ u ++ [a], 1 ≤ c := fun c hc ↦ by
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl <;> [exact hu c hc; omega]
  have hsum : (u ++ [a]).sum = u.sum + a := by simp
  let ψ : ℝ → ℝ := fun t ↦ (1 + geomTailSum n t) * gFn n t - 1
  let I : ℝ := boxIntegral u.sum (fun x ↦
    rationalDeformIntegrand n u x * boxIntegral a (fun y ↦ ψ (subProd x u.sum * subProd y a)))
  have hsub_eq : eta n (tailConstSeq (u ++ [a]) 2) - rationalDeform n u = I := by
    rw [eta_tailConstSeq_two n hu', boxIntegral_cast hsum]
    have hcont_g : ContinuousOn (fun z : Fin (u.sum + a) → ℝ ↦
        rationalDeformIntegrand n (u ++ [a]) (fun i ↦ z (Fin.cast hsum i)) *
          gFn n (subProd (fun i ↦ z (Fin.cast hsum i)) (u ++ [a]).sum)) (box (u.sum + a)) :=
      ((continuous_rationalDeformIntegrand n _).comp
        (continuous_pi fun i ↦ continuous_apply _)).continuousOn.mul ((continuousOn_gFn n).comp
        (continuous_subProd _ _ |>.comp (continuous_pi fun i ↦ continuous_apply _)).continuousOn
        fun z hz ↦ ⟨subProd_nonneg_of_mem_box (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz _) _,
          subProd_le_one_of_mem_box (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz _) _⟩)
    have hdiff_cont : ContinuousOn (fun z : Fin (u.sum + a) → ℝ ↦
        rationalDeformIntegrand n (u ++ [a]) (fun i ↦ z (Fin.cast hsum i)) *
          gFn n (subProd (fun i ↦ z (Fin.cast hsum i)) (u ++ [a]).sum) -
        rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd a i))) (box (u.sum + a)) :=
      hcont_g.sub (Continuous.continuousOn (by fun_prop))
    rw [show rationalDeform n u = boxIntegral (u.sum + a)
        (fun z ↦ rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd a i))) from by
      rw [rationalDeform_def,
        boxIntegral_castAdd (continuous_rationalDeformIntegrand n u).continuousOn],
      ← boxIntegral_sub_fun (hcont_g.integrableOn_compact (isCompact_box _))
        ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box _)),
      boxIntegral_add_of_continuousOn hdiff_cont]
    refine boxIntegral_congr_box fun x _ ↦ ?_; rw [← boxIntegral_const_mul]
    refine boxIntegral_congr_box fun y _ ↦ ?_
    rw [rationalDeformIntegrand_append_singleton, show (fun i : Fin u.sum ↦
        Fin.append x y (Fin.castAdd a i)) = x from by ext i; simp [Fin.append_left],
      show subProd (fun i ↦ Fin.append x y (Fin.cast hsum i)) (u ++ [a]).sum =
        subProd x u.sum * subProd y a from by rw [subProd_cast hsum, hsum, subProd_append_add],
      subProd_append_add]
    dsimp only [ψ]; ring
  have houter_int : IntegrableOn (fun x : Fin u.sum → ℝ ↦
      rationalDeformIntegrand n u x * boxIntegral a (fun y ↦ ψ (subProd x u.sum * subProd y a)))
      (box u.sum) := by
    let F_c : (Fin u.sum → ℝ) × (Fin a → ℝ) → ℝ := fun p ↦ rationalDeformIntegrand n u p.1 *
      ((1 + geomTailSum n (subProd p.1 u.sum * subProd p.2 a)) *
        gFnClamped n (subProd p.1 u.sum * subProd p.2 a) - 1)
    have hcont_c : Continuous F_c := Continuous.mul (by fun_prop)
      ((Continuous.mul (by fun_prop) ((continuous_gFnClamped n).comp (by fun_prop))).sub
        continuous_const)
    have hint_prod : Integrable F_c
        ((volume.restrict (box u.sum)).prod (volume.restrict (box a))) := by
      rw [Measure.prod_restrict]
      exact hcont_c.continuousOn.integrableOn_compact ((isCompact_box u.sum).prod (isCompact_box a))
    refine hint_prod.integral_prod_left.congr
      ((ae_restrict_iff' (measurableSet_box u.sum)).mpr (ae_of_all _ fun x hx ↦ ?_))
    dsimp only; rw [← boxIntegral_def, ← boxIntegral_const_mul]
    refine boxIntegral_congr_box fun y hy ↦ ?_
    simp only [F_c, ψ, gFnClamped_eq_gFn n
      ⟨mul_nonneg (subProd_nonneg_of_mem_box hx _) (subProd_nonneg_of_mem_box hy _),
        (mul_le_mul (subProd_le_one_of_mem_box hx _) (subProd_le_one_of_mem_box hy _)
          (subProd_nonneg_of_mem_box hy _) zero_le_one).trans_eq (mul_one 1)⟩]
  have hle1 : I ≤ (4 * (2 : ℝ)⁻¹ ^ a) *
      boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) := by
    dsimp only [I]; rw [← boxIntegral_const_mul]
    refine boxIntegral_mono_on houter_int
      ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box u.sum))
      fun x hx ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (boxIntegral_gFn_sub_one_le n a ha
      ⟨subProd_nonneg_of_mem_box hx u.sum, subProd_le_one_of_mem_box hx u.sum⟩)
      (rationalDeformIntegrand_nonneg_of_mem_box (n := n) hx)
    dsimp only [ψ]; linarith
  have hle2 : boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) ≤
      Real.exp (2 * (n : ℝ)) * (2 : ℝ)⁻¹ ^ u.sum := by
    rcases Nat.eq_zero_or_pos u.sum with hu0 | hu_pos
    · obtain rfl : u = [] := by
        cases u with | nil => rfl | cons c _ => have := hu c List.mem_cons_self; simp at hu0; omega
      simp_rw [show ∀ x : Fin [].sum → ℝ, rationalDeformIntegrand n [] x = 1 from fun x ↦ by
        rw [rationalDeformIntegrand_def]; simp]
      simp only [List.sum_nil, pow_zero, mul_one, boxIntegral_zero, subProd_zero]
      exact Real.one_le_exp (by positivity)
    · have hmono : boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) ≤
          boxIntegral u.sum (fun x ↦
            (∏ i : Fin u.sum, (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x u.sum) ^ 1) := by
        refine boxIntegral_mono_on
          ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box _))
          ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box _))
          fun x hx ↦ ?_
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right (rationalDeformIntegrand_le_prod_linear n hu hx)
          (subProd_nonneg_of_mem_box hx _)
      have hlt := boxIntegral_subProd_prod_lt (r := u.sum + 1) (by omega) 1 (u := (n : ℝ))
        (by exact_mod_cast hn)
      simp only [Nat.add_sub_cancel] at hlt
      exact (hmono.trans hlt.le).trans_eq (by
        rw [show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num, div_eq_mul_inv, ← inv_pow])
  rw [hsub_eq]
  exact (hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))).trans (by
    rw [show (4 * (2 : ℝ)⁻¹ ^ a) * (Real.exp (2 * (n : ℝ)) * (2 : ℝ)⁻¹ ^ u.sum) =
      (4 * Real.exp (2 * (n : ℝ))) * (2 : ℝ)⁻¹ ^ (u.sum + a) by rw [pow_add]; ring]
    gcongr; norm_num)

private lemma rationalDeform_ofFn_eq_sum (n r : ℕ) (f : ℕ → ℕ) :
    rationalDeform n (List.ofFn fun i : Fin r ↦ f i) =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.range (n + 1)),
        ∏ s : Fin r, 1 / (((suffixSumEquiv r e).1 s + 1 : ℝ) ^ f s.1) := by
  let u := List.ofFn fun i : Fin r ↦ f i
  let eLen : Fin u.length ≃ Fin r := finCongr (by simp [u])
  rw [rationalDeform_eq_sum]
  refine Finset.sum_bij (fun e _ i ↦ e (eLen.symm i))
    (fun e he ↦ by rw [Fintype.mem_piFinset] at he ⊢; intro i; exact he (eLen.symm i))
    (fun _ _ _ _ h ↦ by ext j; simpa using congr_fun h (eLen j))
    (fun e' he' ↦ by rw [Fintype.mem_piFinset] at he'; exact ⟨fun j ↦ e' (eLen j),
      Fintype.mem_piFinset.mpr fun j ↦ he' (eLen j), by ext i; simp⟩) fun e _ ↦ ?_
  rw [← eLen.symm.prod_comp]; refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hs_val : (eLen.symm s).1 = s.1 := by simp [eLen]
  rw [show (suffixSumEquiv u.length e).1 (eLen.symm s) =
      (suffixSumEquiv r (fun i ↦ e (eLen.symm i))).1 s by
    simp only [suffixSumEquiv_apply]
    exact Finset.sum_bij (fun m _ ↦ eLen m)
      (fun m hm ↦ by rw [Finset.mem_Ici] at hm ⊢
                     exact show s.1 ≤ (eLen m).1 by simpa [eLen, hs_val] using Fin.val_le_of_le hm)
      (fun _ _ _ _ h ↦ eLen.injective h)
      (fun j hj ↦ by rw [Finset.mem_Ici] at hj
                     exact ⟨eLen.symm j, Finset.mem_Ici.mpr (Fin.le_def.mpr
                       (by simpa [eLen, hs_val] using Fin.val_le_of_le hj)),
                       eLen.apply_symm_apply j⟩)
      fun m _ ↦ by simp,
    show u[(eLen.symm s).1] = f s.1 by simp [u, hs_val]]

/-- Coordinate-wise antitonicity of $\eta_n$ on $\widehat{\mathcal{T}}$. -/
theorem eta_antitone_pointwise (n : ℕ) {k l : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (hl : l ∈ infIndexSet) (hle : ∀ i, k i ≤ l i) : eta n l ≤ eta n k := by
  refine le_of_tendsto_of_tendsto' (tendsto_rationalDeform_eta n hl)
    (tendsto_rationalDeform_eta n hk) fun r ↦ ?_
  rw [rationalDeform_ofFn_eq_sum, rationalDeform_ofFn_eq_sum]
  refine Finset.sum_le_sum fun e _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦ ?_
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by
    linarith [Nat.cast_nonneg (α := ℝ) ((suffixSumEquiv r e).1 s)]) (hle s.1))

/-- Strict coordinate-wise antitonicity of $\eta_n$ on $\widehat{\mathcal{T}}$ for $n \ge 1$. -/
theorem eta_strictAnti_of_le_ne {n : ℕ} (hn : 1 ≤ n) {k l : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (hl : l ∈ infIndexSet) (hle : ∀ i, k i ≤ l i) (hne : k ≠ l) : eta n l < eta n k := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, k s₀ ≠ l s₀ := by by_contra h; push Not at h; exact hne (funext h)
  have hpre_lt : prefixSumSeq k (s₀ + 1) < prefixSumSeq l (s₀ + 1) := by
    rw [prefixSumSeq_succ, prefixSumSeq_succ]
    have hs₀_lt : k s₀ < l s₀ := lt_of_le_of_ne (hle s₀) hs₀
    have hsum_le : prefixSumSeq k s₀ ≤ prefixSumSeq l s₀ := Finset.sum_le_sum fun i _ ↦ hle i
    omega
  let c : ℝ := (2 : ℝ)⁻¹ ^ prefixSumSeq k (s₀ + 1) - (2 : ℝ)⁻¹ ^ prefixSumSeq l (s₀ + 1)
  have hgap : ∀ r : ℕ, s₀ + 1 ≤ r →
      c ≤ rationalDeform n (List.ofFn fun i : Fin r ↦ k i) -
        rationalDeform n (List.ofFn fun i : Fin r ↦ l i) := fun r hr ↦ by
    rw [rationalDeform_ofFn_eq_sum, rationalDeform_ofFn_eq_sum, ← Finset.sum_sub_distrib]
    let s₀' : Fin r := ⟨s₀, hr⟩
    let e₀ : Fin r → ℕ := fun j ↦ if j = s₀' then 1 else 0
    have he₀_mem : e₀ ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.range (n + 1)) := by
      rw [Fintype.mem_piFinset]; intro j; dsimp only [e₀]
      split_ifs <;> exact Finset.mem_range.mpr (by omega)
    have heval : ∀ f : ℕ → ℕ,
        (∏ s : Fin r, 1 / (((suffixSumEquiv r e₀).1 s + 1 : ℝ) ^ f s.1)) =
          (2 : ℝ)⁻¹ ^ prefixSumSeq f (s₀ + 1) := fun f ↦ by
      have hterm : ∀ s : Fin r, (1 / (((suffixSumEquiv r e₀).1 s + 1 : ℝ) ^ f s.1)) =
          if s.1 < s₀ + 1 then (2 : ℝ)⁻¹ ^ f s.1 else 1 := fun s ↦ by
        rw [show (suffixSumEquiv r e₀).1 s = if s ≤ s₀' then 1 else 0 by
          rw [suffixSumEquiv_apply]; by_cases hss₀ : s ≤ s₀'
          · rw [ite_eq_left hss₀, Finset.sum_eq_single s₀' (fun _ _ hm ↦ by simp [e₀, hm])
              (fun hns ↦ absurd (Finset.mem_Ici.mpr hss₀) hns)]; simp [e₀]
          · rw [ite_eq_right hss₀]; exact Finset.sum_eq_zero fun m hm ↦ by
              simp [e₀, show m ≠ s₀' from fun heq ↦ hss₀ (heq ▸ Finset.mem_Ici.mp hm)]]
        by_cases hs : s.1 < s₀ + 1
        · rw [ite_eq_left (show s ≤ s₀' from show s.1 ≤ s₀ by omega), ite_eq_left hs,
            one_div, inv_pow]; norm_num
        · rw [ite_eq_right (show ¬ s ≤ s₀' from show ¬ s.1 ≤ s₀ by omega), ite_eq_right hs]
          norm_num
      simp_rw [hterm, ← Finset.prod_filter]; rw [Finset.prod_pow_eq_pow_sum, prefixSumSeq_def]
      congr 1; exact Finset.sum_bij (fun s _ ↦ s.1)
        (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    refine (Finset.single_le_sum (f := fun e : Fin r → ℕ ↦
        (∏ s : Fin r, 1 / (((suffixSumEquiv r e).1 s + 1 : ℝ) ^ k s.1)) -
        (∏ s : Fin r, 1 / (((suffixSumEquiv r e).1 s + 1 : ℝ) ^ l s.1))) (fun e _ ↦ by
      rw [sub_nonneg]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦ ?_
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) ((suffixSumEquiv r e).1 s)]) (hle s.1)))
      he₀_mem).trans_eq' (by rw [heval k, heval l])
  have hc_le : c ≤ eta n k - eta n l := ge_of_tendsto
    (((tendsto_rationalDeform_eta n hk).sub (tendsto_rationalDeform_eta n hl)).comp
      (tendsto_add_atTop_nat (s₀ + 1)))
    (Eventually.of_forall fun r ↦ hgap (r + (s₀ + 1)) (Nat.le_add_left _ _))
  linarith [show (0 : ℝ) < c from
    sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hpre_lt)]

/-- **Remark `\label{sleq}`**: for $n \ge 1$ and $k \ne (1, 1, \dots)$, $\eta_n(k) < e_n(1)$. -/
theorem eta_lt_eFn_one_of_ne {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (hne : k ≠ constOneSeq) : eta n k < eFn n 1 := by
  rw [← eta_constOneSeq n]
  exact eta_strictAnti_of_le_ne hn constOneSeq_mem_infIndexSet hk (fun i ↦ hk i) hne.symm

end TailLimitsAndMonotonicity

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
