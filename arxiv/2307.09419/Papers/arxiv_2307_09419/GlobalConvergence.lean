module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2307_09419.Defs
public import Papers.arxiv_2307_09419.Scheme
public import Papers.arxiv_2307_09419.LocalConsistency
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Papers.arxiv_2307_09419.LogIntegrals
import Papers.arxiv_2307_09419.LobattoMoments
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Global Convergence Analysis for Logarithmic Volterra Equations (`arXiv:2307.09419`)

Formalizes uniform `s`-derivative bounds on `[0, X]`, near-diagonal / far-field logarithmic kernel
splitting on history subintervals, and global existence, uniqueness, and order-`O(hMax ^ ν)` /
`O(N ^ (-ν))` nodal convergence on general, uniform, quasi-uniform, and graded mesh families from
Section 3 of M. R. A. Sakran, *On the Approximate Solution of Integral Equations with Logarithmic
Kernels Using the Third Kind of Chebyshev Polynomials* (`arXiv:2307.09419v1`). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Uniform `s`-derivative bound: `Papers.«arxiv-2307.09419».exists_uniform_sDeriv_bound_mul`.
* Global unique solvability and `O(hMax ^ ν)` / `O(N ^ (-ν))` convergence:
  `Papers.«arxiv-2307.09419».existsUnique_and_convergence_hMax_pow`,
  `Papers.«arxiv-2307.09419».convergence_hMax_pow`,
  `Papers.«arxiv-2307.09419».convergence_of_hMax_le_const_div_N`,
  `Papers.«arxiv-2307.09419».convergence_uniformMesh`,
  `Papers.«arxiv-2307.09419».convergence_isQuasiUniformMesh`,
  `Papers.«arxiv-2307.09419».convergence_gradedMesh`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`, Section 3):
  - Theorem 3.1 and Eqs. (38)–(39) (lines 335–359): `exists_uniform_sDeriv_bound_mul`,
    `existsUnique_and_convergence_hMax_pow`, `convergence_hMax_pow`,
    `convergence_of_hMax_le_const_div_N`, `convergence_uniformMesh`,
    `convergence_isQuasiUniformMesh`, `convergence_gradedMesh`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_09419

/-! ### Section 1: Uniform `s`-Derivative Bounds and History Integral Estimates -/

section GlobalConvergence

/-- Uniform `s`-derivative bound for `t ↦ K x t * y t` across all `x ∈ [0, X]` and all
nontrivial subintervals `[a, b] ⊆ [0, X]` when `Function.uncurry K` and `y` are `C^ν`. -/
theorem exists_uniform_sDeriv_bound_mul {X : ℝ} (hX : 0 < X) (ν : ℕ) {K : ℝ → ℝ → ℝ}
    {y : ℝ → ℝ}
    (hK : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X))
    (hy : ContDiffOn ℝ ν y (Set.Icc 0 X)) :
    ∃ M > 0, ∀ {x a b : ℝ}, x ∈ Set.Icc 0 X → 0 ≤ a → a < b → b ≤ X →
      ∀ s ∈ Set.Icc a b,
        |iteratedDerivWithin ν (fun t ↦ K x t * y t) (Set.Icc a b) s| ≤ M := by
  let I : Set ℝ := Set.Icc 0 X
  let Q : Set (ℝ × ℝ) := I ×ˢ I
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hX
  have huQ : UniqueDiffOn ℝ Q := huI.prod huI
  have hK_bnd : ∀ k ≤ ν, ∃ B ≥ 0, ∀ p ∈ Q,
      ‖iteratedFDerivWithin ℝ k (Function.uncurry K) Q p‖ ≤ B := fun k hk ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (hK.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hk) huQ).norm
    exact ⟨max B 0, le_max_right B 0, fun p hp ↦ (hB ⟨p, hp, rfl⟩).trans (le_max_left B 0)⟩
  have hy_bnd : ∀ k ≤ ν, ∃ B ≥ 0, ∀ s ∈ I, ‖iteratedFDerivWithin ℝ k y I s‖ ≤ B := fun k hk ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (hy.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hk) huI).norm
    exact ⟨max B 0, le_max_right B 0, fun s hs ↦ (hB ⟨s, hs, rfl⟩).trans (le_max_left B 0)⟩
  classical
  choose BK hBK_nn hBK using fun k : Fin (ν + 1) ↦ hK_bnd k (Nat.lt_succ_iff.mp k.isLt)
  choose By hBy_nn hBy using fun k : Fin (ν + 1) ↦ hy_bnd k (Nat.lt_succ_iff.mp k.isLt)
  let CK : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ BK
  let Cy : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ By
  have hCK_nn : 0 ≤ CK := (hBK_nn 0).trans (Finset.le_sup' BK (Finset.mem_univ 0))
  have hCy_nn : 0 ≤ Cy := (hBy_nn 0).trans (Finset.le_sup' By (Finset.mem_univ 0))
  let M : ℝ := (∑ i ∈ Finset.range (ν + 1),
    (Nat.choose ν i : ℝ) * ((Nat.factorial i : ℝ) * CK) * Cy) + 1
  refine ⟨M, by dsimp only [M]; positivity, fun {x a b} hx ha hab hb s hs ↦ ?_⟩
  have hsub : Set.Icc a b ⊆ I := Set.Icc_subset_Icc ha hb
  let φ : ℝ → ℝ × ℝ := fun t ↦ (x, t)
  have hφ_cd : ContDiffOn ℝ ν φ I := contDiffOn_const.prodMk contDiffOn_id
  have hφ_maps : Set.MapsTo φ I Q := fun t ht ↦ ⟨hx, ht⟩
  have hKx_cd : ContDiffOn ℝ ν (fun t ↦ K x t) I := hK.comp hφ_cd hφ_maps
  have hsI : s ∈ I := hsub hs
  have hφ_deriv_le : ∀ k, 1 ≤ k → k ≤ ν → ‖iteratedFDerivWithin ℝ k φ I s‖ ≤ (1 : ℝ) ^ k := by
    intro k hk1 hkν
    have hprod_eq := iteratedFDerivWithin_prodMk (𝕜 := ℝ) (s := I) (x := s) (n := ν)
      (f := fun _ : ℝ ↦ x) (g := id) contDiffWithinAt_const contDiffWithinAt_id
      huI hsI (Nat.cast_le.mpr hkν)
    have hconst0 : iteratedFDerivWithin ℝ k (fun _ : ℝ ↦ x) I s = 0 := by
      rw [iteratedFDerivWithin_const_of_ne (by omega : k ≠ 0) x I]; rfl
    have hid_le : ‖iteratedFDerivWithin ℝ k (id : ℝ → ℝ) I s‖ ≤ 1 := by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        iteratedDerivWithin_id hsI huI, ite_eq_right (by omega : k ≠ 0)]
      split_ifs <;> simp
    change ‖iteratedFDerivWithin ℝ k (fun t ↦ (x, id t)) I s‖ ≤ (1 : ℝ) ^ k
    rw [hprod_eq, ContinuousMultilinearMap.opNorm_prod, hconst0, norm_zero, one_pow]
    exact max_le zero_le_one hid_le
  have hKx_le : ∀ i ≤ ν, ‖iteratedFDerivWithin ℝ i (fun t ↦ K x t) I s‖ ≤
      (Nat.factorial i : ℝ) * CK := fun i hi ↦ by
    have hcomp := norm_iteratedFDerivWithin_comp_le (C := CK) (D := 1) hK hφ_cd
      (Nat.cast_le.mpr hi) huQ huI hφ_maps hsI (fun j hj ↦ by
        let jf : Fin (ν + 1) := ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩
        exact (hBK jf (φ s) (hφ_maps hsI)).trans (Finset.le_sup' BK (Finset.mem_univ jf)))
      (fun j hj1 hji ↦ hφ_deriv_le j hj1 (hji.trans hi))
    simpa only [one_pow, mul_one, Function.comp_def, Function.uncurry] using hcomp
  have hleib := norm_iteratedFDerivWithin_mul_le hKx_cd hy huI hsI (n := ν) le_rfl
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) huI (hKx_cd.mul hy) hs]
  have hsum_le : ∑ i ∈ Finset.range (ν + 1),
      (Nat.choose ν i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun t ↦ K x t) I s‖ *
        ‖iteratedFDerivWithin ℝ (ν - i) y I s‖ ≤
      ∑ i ∈ Finset.range (ν + 1),
        (Nat.choose ν i : ℝ) * ((Nat.factorial i : ℝ) * CK) * Cy := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let kf : Fin (ν + 1) := ⟨ν - i, Nat.lt_succ_of_le (Nat.sub_le ν i)⟩
    have h1 := mul_le_mul_of_nonneg_left (hKx_le i hi_le) (Nat.cast_nonneg (Nat.choose ν i))
    have h2 : ‖iteratedFDerivWithin ℝ (ν - i) y I s‖ ≤ Cy :=
      (hBy kf s hsI).trans (Finset.le_sup' By (Finset.mem_univ kf))
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  exact (hleib.trans hsum_le).trans (by dsimp only [M]; linarith)

private lemma sum_fin_lt_eq_sum_range {N n : ℕ} (hn : n ≤ N) (g : Fin N → ℝ) :
    (∑ l : Fin N, if (l : ℕ) < n then g l else 0) =
      ∑ l ∈ Finset.range n, if hl : l < n then g ⟨l, hl.trans_le hn⟩ else 0 := by
  have h1 : (∑ l : Fin N, if (l : ℕ) < n then g l else 0) =
      ∑ l ∈ Finset.range N, if hl : l < n then g ⟨l, hl.trans_le hn⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hln : (l : ℕ) < n
    · rw [ite_eq_left hln, dite_eq_left hln]
    · rw [ite_eq_right hln, dite_eq_right hln]
  rw [h1]; symm
  exact Finset.sum_subset (Finset.range_mono hn) fun l _ hln ↦
    dite_eq_right (Finset.mem_range.not.mp hln)

private lemma continuousOn_log_sub_history {X : ℝ} (P : MeshPartition X) {ν : ℕ}
    {i l : Fin P.N} (hl : (l : ℕ) < (i : ℕ)) {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    ContinuousOn (fun s ↦ Real.log (P.collocPoint ν i j - s))
      (Set.Icc (P.x l.castSucc) (P.x l.succ)) := by
  have hle_xi : P.x l.succ ≤ P.x i.castSucc :=
    P.strictMono.monotone (by rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega)
  have hxij_gt : P.x i.castSucc < P.collocPoint ν i j := by
    rw [MeshPartition.collocPoint_def]
    linarith [mul_pos (chebLobattoBeta_pos (hj1.trans hjν) hj1 hjν) (P.step_pos i)]
  exact (continuousOn_const.sub continuousOn_id).log fun s hs ↦ by
    change P.collocPoint ν i j - s ≠ 0; linarith [hs.2]

private lemma abs_log_le_near_add_far {δ₀ X t : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (ht_pos : 0 < t) (ht_le : t ≤ X) :
    |Real.log t| ≤ max (0 : ℝ) (-Real.log (t / δ₀)) +
      (max (|Real.log δ₀|) (|Real.log (max X 1)|) + |Real.log δ₀|) := by
  by_cases ht_near : t < δ₀
  · have hdiv_pos : 0 < t / δ₀ := div_pos ht_pos hδ₀_pos
    have hlog_np : Real.log (t / δ₀) ≤ 0 :=
      Real.log_nonpos hdiv_pos.le ((div_le_one hδ₀_pos).mpr ht_near.le)
    have hsplit : Real.log t = Real.log (t / δ₀) + Real.log δ₀ := by
      rw [← Real.log_mul hdiv_pos.ne' hδ₀_pos.ne', div_mul_cancel₀ t hδ₀_pos.ne']
    rw [max_eq_right (neg_nonneg.mpr hlog_np), hsplit]
    have htri := abs_add_le (Real.log (t / δ₀)) (Real.log δ₀)
    rw [abs_of_nonpos hlog_np] at htri
    linarith [(abs_nonneg (Real.log δ₀)).trans (le_max_left _ (|Real.log (max X 1)|))]
  · push Not at ht_near
    have hnn_near : 0 ≤ max (0 : ℝ) (-Real.log (t / δ₀)) := le_max_left 0 _
    by_cases ht1 : t ≤ 1
    · have habs_le : |Real.log t| ≤ |Real.log δ₀| := by
        rw [abs_of_nonpos (Real.log_nonpos ht_pos.le ht1),
          abs_of_nonpos (Real.log_nonpos hδ₀_pos.le hδ₀_le1)]
        linarith [Real.log_le_log hδ₀_pos ht_near]
      linarith [le_max_left (|Real.log δ₀|) (|Real.log (max X 1)|), abs_nonneg (Real.log δ₀)]
    · push Not at ht1
      have habs_le : |Real.log t| ≤ |Real.log (max X 1)| := by
        rw [abs_of_nonneg (Real.log_nonneg ht1.le),
          abs_of_nonneg (Real.log_nonneg (le_max_right X 1))]
        exact Real.log_le_log ht_pos (ht_le.trans (le_max_left X 1))
      linarith [le_max_right (|Real.log δ₀|) (|Real.log (max X 1)|), abs_nonneg (Real.log δ₀)]

private lemma intervalIntegrable_near_log {δ₀ : ℝ} (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ max (0 : ℝ) (-Real.log (t / δ₀)))
      MeasureTheory.volume a b := by
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.log ((1 / δ₀) * t) * (1 : Polynomial ℝ).eval t)
      MeasureTheory.volume a b := intervalIntegrable_log_mul_poly (1 / δ₀) a b 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ -Real.log (t / δ₀)) MeasureTheory.volume a b :=
    h1.neg.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ by simp [div_eq_inv_mul])
  refine ((h2.add h2.norm).div_const 2).congr_ae (MeasureTheory.ae_of_all _ fun t ↦ ?_)
  dsimp only [Real.norm_eq_abs]
  rcases le_total 0 (-Real.log (t / δ₀)) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

private lemma intervalIntegrable_near_log_sub {δ₀ : ℝ} (c a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ max (0 : ℝ) (-Real.log ((c - s) / δ₀)))
      MeasureTheory.volume a b := by
  simpa only [sub_sub_cancel] using
    ((intervalIntegrable_near_log (δ₀ := δ₀) (c - b) (c - a)).comp_sub_left c).symm

private lemma integral_near_log_le {δ₀ b : ℝ} (hδ₀ : 0 < δ₀) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, max (0 : ℝ) (-Real.log (t / δ₀)) ≤ δ₀ := by
  let L : ℝ → ℝ := fun t ↦ max (0 : ℝ) (-Real.log (t / δ₀))
  have hcalc_δ : ∫ t in (0 : ℝ)..δ₀, L t = δ₀ := by
    have heq : ∫ t in (0 : ℝ)..δ₀, L t =
        -(∫ t in (0 : ℝ)..δ₀, Real.log ((1 / δ₀) * t) * t ^ 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(by rw [MeasureTheory.ae_iff]; simp :
        ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ))] with t _ ht_mem
      rw [Set.uIoc_of_le hδ₀.le] at ht_mem
      dsimp only [L]
      rw [max_eq_right (neg_nonneg.mpr (Real.log_nonpos (div_pos ht_mem.1 hδ₀).le
        ((div_le_one hδ₀).mpr ht_mem.2))), one_div, ← div_eq_inv_mul, pow_zero, mul_one]
    rw [heq, integral_log_mul_pow (1 / δ₀) δ₀ (one_div_pos.mpr hδ₀) hδ₀ 0,
      one_div_mul_cancel hδ₀.ne', Real.log_one]; simp
  by_cases hb_le : b ≤ δ₀
  · exact (intervalIntegral.integral_mono_interval le_rfl hb hb_le
      (MeasureTheory.ae_of_all _ fun _ ↦ le_max_left 0 _)
      (intervalIntegrable_near_log (δ₀ := δ₀) 0 δ₀)).trans_eq hcalc_δ
  · push Not at hb_le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_near_log (δ₀ := δ₀) 0 δ₀)
      (intervalIntegrable_near_log (δ₀ := δ₀) δ₀ b), hcalc_δ]
    have hzero : Set.EqOn L (fun _ ↦ 0) (Set.uIcc δ₀ b) := by
      rw [Set.uIcc_of_le hb_le.le]
      exact fun t ht ↦ max_eq_left (neg_nonpos.mpr (Real.log_nonneg ((one_le_div hδ₀).mpr ht.1)))
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, add_zero]

private lemma integral_abs_log_zero_le {d : ℝ} (hd : 0 ≤ d) :
    ∫ t in (0 : ℝ)..d, |Real.log t| ≤ d * (1 + |Real.log d|) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · by_cases hd1 : d ≤ 1
    · have heq_neg : ∫ t in (0 : ℝ)..d, |Real.log t| =
          -(∫ t in (0 : ℝ)..d, Real.log (1 * t) * t ^ 0) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(by rw [MeasureTheory.ae_iff]; simp :
          ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ))] with t _ ht_mem
        rw [Set.uIoc_of_le hd_pos.le] at ht_mem
        rw [abs_of_nonpos (Real.log_nonpos ht_mem.1.le (ht_mem.2.trans hd1)),
          one_mul, pow_zero, mul_one]
      rw [heq_neg, integral_log_mul_pow 1 d zero_lt_one hd_pos 0]
      simp only [Nat.cast_zero, zero_add, pow_one, div_one, one_mul]
      rw [abs_of_nonpos (Real.log_nonpos hd_pos.le hd1)]; linarith
    · push Not at hd1
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_log'.norm
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|) MeasureTheory.volume 1 d :=
        intervalIntegral.intervalIntegrable_log'.norm
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hpart1 : ∫ t in (0 : ℝ)..1, |Real.log t| = 1 := by
        have heq_neg : ∫ t in (0 : ℝ)..1, |Real.log t| =
            -(∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 0) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(by rw [MeasureTheory.ae_iff]; simp :
            ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ))] with t _ ht_mem
          rw [Set.uIoc_of_le zero_le_one] at ht_mem
          rw [abs_of_nonpos (Real.log_nonpos ht_mem.1.le ht_mem.2), one_mul, pow_zero, mul_one]
        rw [heq_neg, integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 0]; simp
      have hpart2 : ∫ t in (1 : ℝ)..d, |Real.log t| ≤ (d - 1) * Real.log d := by
        simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hd1.le hint2
          intervalIntegrable_const fun t ht ↦ by
            rw [abs_of_nonneg (Real.log_nonneg ht.1)]
            exact Real.log_le_log (zero_lt_one.trans_le ht.1) ht.2
      rw [hpart1, abs_of_nonneg (Real.log_nonneg hd1.le)]; nlinarith [Real.log_nonneg hd1.le]

private lemma integral_abs_log_sub_le_step {a c h : ℝ} (hac : a ≤ c) (hh : 0 < h)
    (hca : c - a ≤ h) :
    ∫ s in a..c, |Real.log (c - s)| ≤ h * (1 + |Real.log h|) := by
  have hcomp : ∫ s in a..c, |Real.log (c - s)| = ∫ t in (0 : ℝ)..(c - a), |Real.log t| := by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |Real.log t|) c
      (a := a) (b := c)
  rw [hcomp]
  exact (intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr hac) hca
    (MeasureTheory.ae_of_all _ fun _ ↦ abs_nonneg _)
    intervalIntegral.intervalIntegrable_log'.norm).trans (integral_abs_log_zero_le hh.le)

private lemma sum_subinterval_integral_le {X : ℝ} (P : MeshPartition X) {g : ℝ → ℝ}
    {x : ℝ} (hx : 0 ≤ x) (hg_int : IntervalIntegrable g MeasureTheory.volume 0 x)
    (hg_nn : ∀ s : ℝ, 0 ≤ g s) (i : Fin P.N) (hxi : P.x i.castSucc ≤ x) :
    (∑ l ∈ Finset.range (i : ℕ),
      if hl : l < (i : ℕ) then
        ∫ s in (P.x (⟨l, hl.trans i.isLt⟩ : Fin P.N).castSucc)..
          (P.x (⟨l, hl.trans i.isLt⟩ : Fin P.N).succ), g s
      else 0) ≤ ∫ s in (0 : ℝ)..x, g s := by
  have hcast : P.x i.castSucc = P.x ⟨(i : ℕ), Nat.lt_succ_of_le i.isLt.le⟩ := rfl
  have htele := P.integral_zero_to_node_eq_sum hx hg_int (i : ℕ) i.isLt.le (hcast ▸ hxi)
  have hsum_eq := sum_fin_lt_eq_sum_range i.isLt.le
    (fun l : Fin P.N ↦ ∫ s in (P.x l.castSucc)..(P.x l.succ), g s)
  rw [← hsum_eq, ← htele, ← hcast]
  exact intervalIntegral.integral_mono_interval le_rfl (P.x_castSucc_mem_Icc i).1 hxi
    (MeasureTheory.ae_of_all _ hg_nn) hg_int

private lemma history_interp_integral_le {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X))
    {M_d : ℝ} (hMd_pos : 0 < M_d)
    (hMd : ∀ {x a b : ℝ}, x ∈ Set.Icc 0 X → 0 ≤ a → a < b → b ≤ X →
      ∀ s ∈ Set.Icc a b, |iteratedDerivWithin ν (fun t ↦ K x t * y t) (Set.Icc a b) s| ≤ M_d)
    {i l : Fin P.N} (hl : (l : ℕ) < (i : ℕ)) {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    let xij : ℝ := P.collocPoint ν i j
    |∫ s in (P.x l.castSucc)..(P.x l.succ),
      Real.log (xij - s) *
        (K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
          (fun m ↦ K xij (P.collocPoint ν l m) * y (P.collocPoint ν l m)) s)| ≤
      ((1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
        (Nat.factorial (ν - 1) : ℝ)) * M_d * P.hMax ^ ν *
        ∫ s in (P.x l.castSucc)..(P.x l.succ), |Real.log (xij - s)| := by
  intro xij
  have hxij_mem : xij ∈ Set.Icc 0 X := P.collocPoint_mem_Icc ν i j
  have hab_l : P.x l.castSucc < P.x l.succ := by
    have hp := P.step_pos l; rw [MeshPartition.step_def] at hp; linarith
  have hlog_cont := continuousOn_log_sub_history P hl hj1 hjν
  have hsub_l : Set.Icc (P.x l.castSucc) (P.x l.succ) ⊆ Set.Icc 0 X :=
    Set.Icc_subset_Icc (P.x_castSucc_mem_Icc l).1 (P.x_succ_mem_Icc l).2
  have hKy_cd : ContDiffOn ℝ ν (fun s ↦ K xij s * y s)
      (Set.Icc (P.x l.castSucc) (P.x l.succ)) :=
    (hK_reg.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦
      ⟨hxij_mem, hsub_l hs⟩).mul (hy_reg.mono hsub_l)
  have ha_add : P.x l.castSucc + P.step l = P.x l.succ := by rw [MeshPartition.step_def]; ring
  let K_nu : ℝ := (1 + 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2) /
    (Nat.factorial (ν - 1) : ℝ)
  have hKnu_nn : 0 ≤ K_nu := by dsimp only [K_nu]; positivity
  let vy : ℕ → ℝ := fun m ↦ K xij (P.collocPoint ν l m) * y (P.collocPoint ν l m)
  have hinterp : ∀ s ∈ Set.Icc (P.x l.castSucc) (P.x l.succ),
      |K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy s| ≤
      K_nu * M_d * P.hMax ^ ν := fun s hs ↦ by
    have hcd' : ContDiffOn ℝ ν (fun t ↦ K xij t * y t)
        (Set.Icc (P.x l.castSucc) (P.x l.castSucc + P.step l)) := by rwa [ha_add]
    have hder' : ∀ t ∈ Set.Icc (P.x l.castSucc) (P.x l.castSucc + P.step l),
        |iteratedDerivWithin ν (fun z ↦ K xij z * y z)
          (Set.Icc (P.x l.castSucc) (P.x l.castSucc + P.step l)) t| ≤ M_d := by
      rw [ha_add]; exact hMd hxij_mem (P.x_castSucc_mem_Icc l).1 hab_l (P.x_succ_mem_Icc l).2
    have hbnd := abs_sub_chebThirdApproxCorr_le_of_contDiffOn hν (P.x l.castSucc) (P.step_pos l)
      hcd' hder' (by rwa [ha_add])
    have hbnd' : |K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy s| ≤
        K_nu * M_d * (P.step l) ^ ν := by
      simpa only [MeshPartition.collocPoint_def, K_nu, vy] using hbnd
    exact hbnd'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (P.step_pos l).le (P.step_le_hMax l) ν) (mul_nonneg hKnu_nn hMd_pos.le))
  have hint_A : IntervalIntegrable
      (fun s ↦ |Real.log (xij - s) *
        (K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy s)|)
      MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
    ((hlog_cont.mul (hKy_cd.continuousOn.sub
      (continuous_chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy).continuousOn)).abs
      ).intervalIntegrable_of_Icc hab_l.le
  have hint_B : IntervalIntegrable
      (fun s ↦ |Real.log (xij - s)| * (K_nu * M_d * P.hMax ^ ν))
      MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
    (hlog_cont.abs.mul (continuousOn_const (c := K_nu * M_d * P.hMax ^ ν))
      ).intervalIntegrable_of_Icc hab_l.le
  calc _ ≤ ∫ s in (P.x l.castSucc)..(P.x l.succ),
            |Real.log (xij - s) *
              (K xij s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) vy s)| :=
          intervalIntegral.abs_integral_le_integral_abs hab_l.le
    _ ≤ ∫ s in (P.x l.castSucc)..(P.x l.succ), |Real.log (xij - s)| * (K_nu * M_d * P.hMax ^ ν) :=
        intervalIntegral.integral_mono_on hab_l.le hint_A hint_B fun s hs ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinterp s hs) (abs_nonneg _)
    _ = K_nu * M_d * P.hMax ^ ν * ∫ s in (P.x l.castSucc)..(P.x l.succ), |Real.log (xij - s)| := by
        rw [intervalIntegral.integral_mul_const, mul_comm]

private lemma history_error_integral_le {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {u : Fin P.N → ℕ → ℝ} {k₀ δ₀ E : ℝ}
    (hk₀_pos : 0 < k₀) (hK_le : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1) (hE_nn : 0 ≤ E)
    {i l : Fin P.N} (hl : (l : ℕ) < (i : ℕ)) {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν)
    (hE_colloc : ∀ m, 1 ≤ m → m ≤ ν → |collocError P ν y u l m| ≤ E) :
    let xij : ℝ := P.collocPoint ν i j
    let Λ : ℝ := 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2
    let M_far : ℝ := max (|Real.log δ₀|) (|Real.log (max X 1)|) + |Real.log δ₀|
    |∫ s in (P.x l.castSucc)..(P.x l.succ),
      Real.log (xij - s) *
        chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
          (fun m ↦ K xij (P.collocPoint ν l m) * collocError P ν y u l m) s| ≤
      (k₀ * Λ * ∫ s in (P.x l.castSucc)..(P.x l.succ),
          max (0 : ℝ) (-Real.log ((xij - s) / δ₀))) * E +
        P.step l * (k₀ * Λ * M_far) * E := by
  intro xij Λ M_far
  have hxij_mem : xij ∈ Set.Icc 0 X := P.collocPoint_mem_Icc ν i j
  have hab_l : P.x l.castSucc < P.x l.succ := by
    have hp := P.step_pos l; rw [MeshPartition.step_def] at hp; linarith
  have hle_xi : P.x l.succ ≤ P.x i.castSucc :=
    P.strictMono.monotone (by rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega)
  have hxij_gt : P.x i.castSucc < xij := by
    dsimp only [xij]; rw [MeshPartition.collocPoint_def]
    linarith [mul_pos (chebLobattoBeta_pos hν hj1 hjν) (P.step_pos i)]
  have hlog_cont := continuousOn_log_sub_history P hl hj1 hjν
  have ha_add : P.x l.castSucc + P.step l = P.x l.succ := by rw [MeshPartition.step_def]; ring
  let ve : ℕ → ℝ := fun m ↦ K xij (P.collocPoint ν l m) * collocError P ν y u l m
  have hIe_le : ∀ s ∈ Set.Icc (P.x l.castSucc) (P.x l.succ),
      |chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) ve s| ≤
      Λ * (k₀ * E) := fun s hs ↦
    abs_chebThirdApproxCorr_le hν (P.x l.castSucc) (P.step_pos l) ve
      (mul_nonneg hk₀_pos.le hE_nn)
      (fun m hm1 hmν ↦ by
        rw [abs_mul]
        exact mul_le_mul (hK_le xij hxij_mem _ (P.collocPoint_mem_Icc ν l m))
          (hE_colloc m hm1 hmν) (abs_nonneg _) hk₀_pos.le)
      (by rwa [ha_add])
  have hint_B : IntervalIntegrable
      (fun s ↦ |Real.log (xij - s) * chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) ve s|)
      MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
    ((hlog_cont.mul (continuous_chebThirdApproxCorr ν (P.x l.castSucc)
      (P.step l) ve).continuousOn).abs).intervalIntegrable_of_Icc hab_l.le
  have hint_near := intervalIntegrable_near_log_sub (δ₀ := δ₀) xij (P.x l.castSucc) (P.x l.succ)
  have hint_split : IntervalIntegrable
      (fun s ↦ (max (0 : ℝ) (-Real.log ((xij - s) / δ₀)) + M_far) * (Λ * (k₀ * E)))
      MeasureTheory.volume (P.x l.castSucc) (P.x l.succ) :=
    (hint_near.add intervalIntegrable_const).mul_const _
  have hMfar_nn : 0 ≤ M_far := by
    dsimp only [M_far]
    linarith [abs_nonneg (Real.log δ₀), le_max_left (|Real.log δ₀|) (|Real.log (max X 1)|)]
  calc _ ≤ ∫ s in (P.x l.castSucc)..(P.x l.succ),
            |Real.log (xij - s) * chebThirdApproxCorr ν (P.x l.castSucc) (P.step l) ve s| :=
          intervalIntegral.abs_integral_le_integral_abs hab_l.le
    _ ≤ ∫ s in (P.x l.castSucc)..(P.x l.succ),
          (max (0 : ℝ) (-Real.log ((xij - s) / δ₀)) + M_far) * (Λ * (k₀ * E)) := by
        refine intervalIntegral.integral_mono_on hab_l.le hint_B hint_split fun s hs ↦ ?_
        rw [abs_mul]
        exact mul_le_mul
          (abs_log_le_near_add_far hδ₀_pos hδ₀_le1 (by linarith [hs.2])
            (by linarith [hxij_mem.2, (P.x_castSucc_mem_Icc l).1, hs.1]))
          (hIe_le s hs) (abs_nonneg _) (add_nonneg (le_max_left 0 _) hMfar_nn)
    _ = (k₀ * Λ * ∫ s in (P.x l.castSucc)..(P.x l.succ),
          max (0 : ℝ) (-Real.log ((xij - s) / δ₀))) * E + P.step l * (k₀ * Λ * M_far) * E := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_add hint_near intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, ← MeshPartition.step_def]; ring

private lemma exists_step_quarter_bound (ν : ℕ) {k₀ : ℝ} (hk₀_pos : 0 < k₀) :
    ∃ δ₁ > 0, ∀ {X : ℝ} (P : MeshPartition X), P.hMax ≤ δ₁ →
      ∀ (i : Fin P.N) (j : ℕ), j ≤ ν →
        P.step i * k₀ *
          (∑ m ∈ Finset.range (ν + 1), |cMatrixEntryCorr ν (P.step i) j m|) < 1 / 4 := by
  obtain ⟨C_mat, hCmat_pos, hCmat⟩ := exists_bound_sum_abs_cMatrixEntryCorr ν
  have htend : Filter.Tendsto (fun h : ℝ ↦ h * (1 - Real.log h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto (fun h : ℝ ↦ h) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
      (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlog : Filter.Tendsto (fun h : ℝ ↦ h * Real.log h)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have heq : (fun h : ℝ ↦ h * (1 - Real.log h)) = fun h : ℝ ↦ h - h * Real.log h := by
      ext h; ring
    rw [heq]; simpa only [sub_zero] using hid.sub hlog
  obtain ⟨b_step, hb_pos, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (htend.eventually (gt_mem_nhds (by positivity : 0 < 1 / (4 * k₀ * C_mat))))
  refine ⟨min b_step 1, lt_min hb_pos zero_lt_one, fun P hP_δ₁ i j hj ↦ ?_⟩
  have hi_pos := P.step_pos i
  have hi_le_b : P.step i ≤ b_step := (P.step_le_hMax i).trans (hP_δ₁.trans (min_le_left _ _))
  have hi_le_1 : P.step i ≤ 1 := (P.step_le_hMax i).trans (hP_δ₁.trans (min_le_right _ _))
  have hsmall : P.step i * (1 + |Real.log (P.step i)|) < 1 / (4 * k₀ * C_mat) := by
    rw [abs_of_nonpos (Real.log_nonpos hi_pos.le hi_le_1),
      show 1 + -Real.log (P.step i) = 1 - Real.log (P.step i) by ring]
    exact hb_sub ⟨hi_pos, hi_le_b⟩
  calc P.step i * k₀ * (∑ m ∈ Finset.range (ν + 1), |cMatrixEntryCorr ν (P.step i) j m|)
      ≤ P.step i * k₀ * (C_mat * (1 + |Real.log (P.step i)|)) :=
        mul_le_mul_of_nonneg_left (hCmat hi_pos j hj) (mul_nonneg hi_pos.le hk₀_pos.le)
    _ = k₀ * C_mat * (P.step i * (1 + |Real.log (P.step i)|)) := by ring
    _ < k₀ * C_mat * (1 / (4 * k₀ * C_mat)) :=
        mul_lt_mul_of_pos_left hsmall (mul_pos hk₀_pos hCmat_pos)
    _ = 1 / 4 := by field_simp [(mul_pos hk₀_pos hCmat_pos).ne']

/-! ### Section 2: Main Global Convergence Theorems -/

private def posSubintervalError {X : ℝ} (P : MeshPartition X) (ν : ℕ) (hν : 1 ≤ ν)
    (y : ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : n < P.N then
    (Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
      (fun j ↦ |collocError P ν y u ⟨n, hn⟩ j|)
  else 0

private lemma posSubintervalError_nonneg {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    (y : ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) (n : ℕ) :
    0 ≤ posSubintervalError P ν hν y u n := by
  unfold posSubintervalError
  split_ifs with hn
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |collocError P ν y u ⟨n, hn⟩ j|)
      (Finset.mem_Icc.mpr ⟨le_rfl, hν⟩))
  · exact le_rfl

private lemma abs_collocError_le_posSubintervalError {X : ℝ} (P : MeshPartition X) {ν : ℕ}
    (hν : 1 ≤ ν) (y : ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) (l : Fin P.N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmν : m ≤ ν) :
    |collocError P ν y u l m| ≤ posSubintervalError P ν hν y u (l : ℕ) := by
  unfold posSubintervalError
  rw [dite_eq_left l.isLt]
  exact Finset.le_sup' (fun j ↦ |collocError P ν y u l j|) (Finset.mem_Icc.mpr ⟨hm1, hmν⟩)

private def meshStepNat {X : ℝ} (P : MeshPartition X) (l : ℕ) : ℝ :=
  if hl : l < P.N then P.step ⟨l, hl⟩ else 0

private def nearLogHistoryWeight {X : ℝ} (P : MeshPartition X) (ν : ℕ)
    (k₀ Λ δ₀ : ℝ) (n l : ℕ) : ℝ :=
  if hn : n < P.N then
    if hl : l < n then
      ∑ j ∈ Finset.Icc 1 ν, (4 / 3 : ℝ) * k₀ * Λ *
        ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
          (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ),
          max (0 : ℝ) (-Real.log ((P.collocPoint ν ⟨n, hn⟩ j - s) / δ₀))
    else 0
  else 0

private lemma nearLogHistoryWeight_nonneg {X : ℝ} (P : MeshPartition X) (ν : ℕ)
    {k₀ Λ : ℝ} (hk₀ : 0 ≤ k₀) (hΛ : 0 ≤ Λ) (δ₀ : ℝ) (n l : ℕ) :
    0 ≤ nearLogHistoryWeight P ν k₀ Λ δ₀ n l := by
  unfold nearLogHistoryWeight
  split_ifs with hn hl
  · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) ?_
    have hle_l : P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc ≤
        P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ := by
      have hp := P.step_pos ⟨l, hl.trans hn⟩; rw [MeshPartition.step_def] at hp; linarith
    exact intervalIntegral.integral_nonneg hle_l fun _ _ ↦ le_max_left 0 _
  · exact le_rfl
  · exact le_rfl

private lemma sum_nearLogHistoryWeight_le {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    {k₀ Λ δ₀ : ℝ} (hk₀_pos : 0 < k₀) (hΛ_nn : 0 ≤ Λ) (hδ₀_pos : 0 < δ₀)
    (hδ₀_bound : δ₀ ≤ 3 / (8 * (ν : ℝ) * k₀ * (Λ + 1))) (n : ℕ) :
    ∑ l ∈ Finset.range n, nearLogHistoryWeight P ν k₀ Λ δ₀ n l ≤ 1 / 2 := by
  by_cases hn : n < P.N
  · let i : Fin P.N := ⟨n, hn⟩
    let L_near : ℝ → ℝ := fun t ↦ max (0 : ℝ) (-Real.log (t / δ₀))
    have hrewrite : ∑ l ∈ Finset.range n, nearLogHistoryWeight P ν k₀ Λ δ₀ n l =
        ∑ j ∈ Finset.Icc 1 ν, (4 / 3 : ℝ) * k₀ * Λ *
          ∑ l ∈ Finset.range n,
            if hl : l < n then
              ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
                (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ),
                L_near (P.collocPoint ν i j - s)
            else 0 := by
      have h1 : ∑ l ∈ Finset.range n, nearLogHistoryWeight P ν k₀ Λ δ₀ n l =
          ∑ l ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 ν,
            if hl : l < n then
              (4 / 3 : ℝ) * k₀ * Λ *
                ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
                  (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ),
                  L_near (P.collocPoint ν i j - s)
            else 0 :=
        Finset.sum_congr rfl fun l hl_mem ↦ by
          have hl : l < n := Finset.mem_range.mp hl_mem
          unfold nearLogHistoryWeight
          rw [dite_eq_left hn, dite_eq_left hl]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [dite_eq_left hl]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl_mem ↦ by
        have hl : l < n := Finset.mem_range.mp hl_mem
        rw [dite_eq_left hl, dite_eq_left hl]
    rw [hrewrite]
    have hj_le : ∀ j ∈ Finset.Icc 1 ν,
        (4 / 3 : ℝ) * k₀ * Λ *
          (∑ l ∈ Finset.range n,
            if hl : l < n then
              ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
                (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ),
                L_near (P.collocPoint ν i j - s)
            else 0) ≤ (4 / 3 : ℝ) * k₀ * Λ * δ₀ := fun j _ ↦ by
      have hsum_le := sum_subinterval_integral_le P (P.collocPoint_mem_Icc ν i j).1
        (intervalIntegrable_near_log_sub (δ₀ := δ₀) (P.collocPoint ν i j) 0 (P.collocPoint ν i j))
        (fun _ ↦ le_max_left 0 _) i (P.collocPoint_mem_subinterval ν i j).1
      have hint_le_δ : ∫ s in (0 : ℝ)..(P.collocPoint ν i j),
          L_near (P.collocPoint ν i j - s) ≤ δ₀ := by
        have hsub_eq := intervalIntegral.integral_comp_sub_left L_near (P.collocPoint ν i j)
          (a := (0 : ℝ)) (b := P.collocPoint ν i j)
        rw [sub_self, sub_zero] at hsub_eq
        rw [hsub_eq]; exact integral_near_log_le hδ₀_pos (P.collocPoint_mem_Icc ν i j).1
      exact mul_le_mul_of_nonneg_left (hsum_le.trans hint_le_δ) (by positivity)
    have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
    have hΛ_le : Λ * δ₀ ≤ (Λ + 1) * (3 / (8 * (ν : ℝ) * k₀ * (Λ + 1))) :=
      mul_le_mul (by linarith) hδ₀_bound hδ₀_pos.le (by positivity)
    calc ∑ j ∈ Finset.Icc 1 ν, _
        ≤ ∑ _j ∈ Finset.Icc 1 ν, (4 / 3 : ℝ) * k₀ * Λ * δ₀ := Finset.sum_le_sum hj_le
      _ = (4 / 3 : ℝ) * (ν : ℝ) * k₀ * (Λ * δ₀) := by
          rw [Finset.sum_const, show (Finset.Icc 1 ν).card = ν by simp, nsmul_eq_mul]; ring
      _ ≤ (4 / 3 : ℝ) * (ν : ℝ) * k₀ *
            ((Λ + 1) * (3 / (8 * (ν : ℝ) * k₀ * (Λ + 1)))) :=
          mul_le_mul_of_nonneg_left hΛ_le (by positivity)
      _ = 1 / 2 := by
          have hne : (ν : ℝ) * k₀ * (Λ + 1) ≠ 0 := by positivity
          field_simp [hne]; norm_num
  · refine (Finset.sum_eq_zero fun l _ ↦ ?_).trans_le (by norm_num)
    unfold nearLogHistoryWeight
    rw [dite_eq_right hn]

private lemma single_collocError_step_le {X : ℝ} (hX : 0 < X) (P : MeshPartition X)
    {ν : ℕ} (hν : 1 ≤ ν) {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {u : Fin P.N → ℕ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X))
    (hK_cont : ∀ x ∈ Set.Icc 0 X, ContinuousOn (K x) (Set.Icc 0 X))
    (hu : IsProductIntLinearChebyshevVIESol P ν f K u)
    {k₀ M_d Λ K_nu δ₀ M_gron R_const : ℝ}
    (hk₀_pos : 0 < k₀) (hK_le : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (hMd_pos : 0 < M_d)
    (hMd : ∀ {x a b : ℝ}, x ∈ Set.Icc 0 X → 0 ≤ a → a < b → b ≤ X →
      ∀ s ∈ Set.Icc a b, |iteratedDerivWithin ν (fun t ↦ K x t * y t) (Set.Icc a b) s| ≤ M_d)
    (hΛ_def : Λ = 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2)
    (hKnu_def : K_nu = (1 + Λ) / (Nat.factorial (ν - 1) : ℝ))
    (hKnu_pos : 0 < K_nu)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hMgron_ge : k₀ * Λ * (max (|Real.log δ₀|) (|Real.log (max X 1)|) + |Real.log δ₀|) ≤
      (3 / 4 : ℝ) * M_gron)
    (hR_ge : K_nu * M_d * (X * (1 + |Real.log X|)) + K_nu * (2 + X ^ 2) * M_d ≤
      (3 / 4 : ℝ) * R_const)
    (hstep_quarter : ∀ (i : Fin P.N) (j : ℕ), j ≤ ν →
      P.step i * k₀ * (∑ m ∈ Finset.range (ν + 1), |cMatrixEntryCorr ν (P.step i) j m|) < 1 / 4)
    {n : ℕ} (hn : n < P.N) {j : ℕ} (hj_mem : j ∈ Finset.Icc 1 ν) :
    |collocError P ν y u ⟨n, hn⟩ j| ≤
      (1 / 4 : ℝ) * posSubintervalError P ν hν y u n +
        (3 / 4 : ℝ) *
          ((∑ l ∈ Finset.range n,
              (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                posSubintervalError P ν hν y u l) +
            R_const * P.hMax ^ ν) := by
  obtain ⟨hj1, hjν⟩ := Finset.mem_Icc.mp hj_mem
  let i : Fin P.N := ⟨n, hn⟩
  have hxij_mem : P.collocPoint ν i j ∈ Set.Icc 0 X := P.collocPoint_mem_Icc ν i j
  have hpow_nn : 0 ≤ P.hMax ^ ν := pow_nonneg P.hMax_pos.le ν
  have hcolloc_eq := collocError_eq_of_isProductInt P ν hy_sol hK_cont hu i hj1 hjν
  dsimp only at hcolloc_eq
  have hdiag_le : |P.step i * ∑ m ∈ Finset.range (ν + 1),
        cMatrixEntryCorr ν (P.step i) j m *
          (K (P.collocPoint ν i j) (P.collocPoint ν i m) * collocError P ν y u i m)| ≤
      (1 / 4 : ℝ) * posSubintervalError P ν hν y u n := by
    rw [abs_mul, abs_of_pos (P.step_pos i)]
    have hsum_m : |∑ m ∈ Finset.range (ν + 1),
          cMatrixEntryCorr ν (P.step i) j m *
            (K (P.collocPoint ν i j) (P.collocPoint ν i m) * collocError P ν y u i m)| ≤
        ∑ m ∈ Finset.range (ν + 1),
          |cMatrixEntryCorr ν (P.step i) j m| * (k₀ * posSubintervalError P ν hν y u n) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp [cMatrixEntryCorr_zero_col]
      · rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hK_le _ hxij_mem _ (P.collocPoint_mem_Icc ν i m))
            (abs_collocError_le_posSubintervalError P hν y u i hm1
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
            (abs_nonneg _) hk₀_pos.le) (abs_nonneg _)
    calc P.step i * |∑ m ∈ Finset.range (ν + 1), _|
        ≤ P.step i * ∑ m ∈ Finset.range (ν + 1),
            |cMatrixEntryCorr ν (P.step i) j m| * (k₀ * posSubintervalError P ν hν y u n) :=
          mul_le_mul_of_nonneg_left hsum_m (P.step_pos i).le
      _ = (P.step i * k₀ *
            ∑ m ∈ Finset.range (ν + 1), |cMatrixEntryCorr ν (P.step i) j m|) *
              posSubintervalError P ν hν y u n := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 4 : ℝ) * posSubintervalError P ν hν y u n :=
          mul_le_mul_of_nonneg_right (hstep_quarter i j hjν).le
            (posSubintervalError_nonneg P hν y u n)
  have hab_i : P.x i.castSucc < P.x i.succ := by
    have hp := P.step_pos i; rw [MeshPartition.step_def] at hp; linarith
  have hsub_i : Set.Icc (P.x i.castSucc) (P.x i.succ) ⊆ Set.Icc 0 X :=
    Set.Icc_subset_Icc (P.x_castSucc_mem_Icc i).1 (P.x_succ_mem_Icc i).2
  have hKy_cd_i : ContDiffOn ℝ ν (fun s ↦ K (P.collocPoint ν i j) s * y s)
      (Set.Icc (P.x i.castSucc) (P.x i.succ)) :=
    (hK_reg.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦
      ⟨hxij_mem, hsub_i hs⟩).mul (hy_reg.mono hsub_i)
  have hloc_res : |localLogResidualCorr P ν (fun s ↦ K (P.collocPoint ν i j) s * y s) i j| ≤
      K_nu * (2 + X ^ 2) * M_d * P.hMax ^ ν := by
    have hb := localLogResidualCorr_bound_of_deriv_bound P hν i hKy_cd_i
      (hMd hxij_mem (P.x_castSucc_mem_Icc i).1 hab_i (P.x_succ_mem_Icc i).2) hjν
    rwa [← hΛ_def, ← hKnu_def] at hb
  have hhist_split : |∑ l : Fin P.N,
        if (l : ℕ) < (i : ℕ) then
          (∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (P.collocPoint ν i j - s) *
              (K (P.collocPoint ν i j) s * y s - chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) *
                  y (P.collocPoint ν l m)) s)) +
          ∫ s in (P.x l.castSucc)..(P.x l.succ),
            Real.log (P.collocPoint ν i j - s) *
              chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) *
                  collocError P ν y u l m) s
        else 0| ≤
      K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν +
        (3 / 4 : ℝ) * ∑ l ∈ Finset.range n,
          (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
            posSubintervalError P ν hν y u l := by
    rw [sum_fin_lt_eq_sum_range hn.le]
    have hterm_hist : ∀ l ∈ Finset.range n,
        |if hl : l < n then
          let lf : Fin P.N := ⟨l, hl.trans hn⟩
          (∫ s in (P.x lf.castSucc)..(P.x lf.succ),
            Real.log (P.collocPoint ν i j - s) *
              (K (P.collocPoint ν i j) s * y s -
                chebThirdApproxCorr ν (P.x lf.castSucc) (P.step lf)
                  (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν lf m) *
                    y (P.collocPoint ν lf m)) s)) +
          ∫ s in (P.x lf.castSucc)..(P.x lf.succ),
            Real.log (P.collocPoint ν i j - s) *
              chebThirdApproxCorr ν (P.x lf.castSucc) (P.step lf)
                (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν lf m) *
                  collocError P ν y u lf m) s
        else 0| ≤
        K_nu * M_d * P.hMax ^ ν *
          (if hl : l < n then
            ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
              (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ), |Real.log (P.collocPoint ν i j - s)|
          else 0) +
        (3 / 4 : ℝ) * ((nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
          posSubintervalError P ν hν y u l) := by
      intro l hl_mem
      have hl : l < n := Finset.mem_range.mp hl_mem
      rw [dite_eq_left hl, dite_eq_left hl]
      let lf : Fin P.N := ⟨l, hl.trans hn⟩
      have hA_raw := history_interp_integral_le P hν hy_reg hK_reg hMd_pos hMd
        (show (lf : ℕ) < (i : ℕ) from hl) hj1 hjν
      dsimp only at hA_raw
      rw [← hΛ_def, ← hKnu_def] at hA_raw
      have hB_raw := history_error_integral_le P hν hk₀_pos hK_le hδ₀_pos hδ₀_le1
        (posSubintervalError_nonneg P hν y u l) (show (lf : ℕ) < (i : ℕ) from hl) hj1 hjν
        (fun m hm1 hmν ↦ abs_collocError_le_posSubintervalError P hν y u lf hm1 hmν)
      dsimp only at hB_raw
      rw [← hΛ_def] at hB_raw
      have hstep_lf : meshStepNat P l = P.step lf := by
        unfold meshStepNat; rw [dite_eq_left (hl.trans hn)]
      have hab_l : P.x lf.castSucc ≤ P.x lf.succ := by
        have hp := P.step_pos lf; rw [MeshPartition.step_def] at hp; linarith
      have hΛ_nn : 0 ≤ Λ := by rw [hΛ_def]; positivity
      have hw1_ge : k₀ * Λ *
          (∫ s in (P.x lf.castSucc)..(P.x lf.succ),
            max (0 : ℝ) (-Real.log ((P.collocPoint ν i j - s) / δ₀))) ≤
          (3 / 4 : ℝ) * nearLogHistoryWeight P ν k₀ Λ δ₀ n l := by
        unfold nearLogHistoryWeight
        rw [dite_eq_left hn, dite_eq_left hl]
        have hsingle : (4 / 3 : ℝ) * k₀ * Λ *
            (∫ s in (P.x lf.castSucc)..(P.x lf.succ),
              max (0 : ℝ) (-Real.log ((P.collocPoint ν i j - s) / δ₀))) ≤
            ∑ j' ∈ Finset.Icc 1 ν, (4 / 3 : ℝ) * k₀ * Λ *
              ∫ s in (P.x lf.castSucc)..(P.x lf.succ),
                max (0 : ℝ) (-Real.log ((P.collocPoint ν i j' - s) / δ₀)) :=
          Finset.single_le_sum (f := fun j' ↦ (4 / 3 : ℝ) * k₀ * Λ *
            ∫ s in (P.x lf.castSucc)..(P.x lf.succ),
              max (0 : ℝ) (-Real.log ((P.collocPoint ν i j' - s) / δ₀)))
            (fun _ _ ↦ mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg hab_l fun _ _ ↦ le_max_left 0 _)) hj_mem
        linarith
      have hB : |∫ s in (P.x lf.castSucc)..(P.x lf.succ),
            Real.log (P.collocPoint ν i j - s) *
              chebThirdApproxCorr ν (P.x lf.castSucc) (P.step lf)
                (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν lf m) *
                  collocError P ν y u lf m) s| ≤
          (3 / 4 : ℝ) * ((nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
            posSubintervalError P ν hν y u l) := by
        have hEnn := posSubintervalError_nonneg P hν y u l
        calc _ ≤ (k₀ * Λ * ∫ s in (P.x lf.castSucc)..(P.x lf.succ),
                    max (0 : ℝ) (-Real.log ((P.collocPoint ν i j - s) / δ₀))) *
                  posSubintervalError P ν hν y u l +
                P.step lf * (k₀ * Λ *
                  (max (|Real.log δ₀|) (|Real.log (max X 1)|) + |Real.log δ₀|)) *
                  posSubintervalError P ν hν y u l := hB_raw
          _ ≤ ((3 / 4 : ℝ) * nearLogHistoryWeight P ν k₀ Λ δ₀ n l) *
                posSubintervalError P ν hν y u l +
              meshStepNat P l * ((3 / 4 : ℝ) * M_gron) *
                posSubintervalError P ν hν y u l := by
              rw [hstep_lf]
              exact add_le_add (mul_le_mul_of_nonneg_right hw1_ge hEnn)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hMgron_ge (P.step_pos lf).le) hEnn)
          _ = (3 / 4 : ℝ) * ((nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                posSubintervalError P ν hν y u l) := by ring
      exact (abs_add_le _ _).trans (add_le_add hA_raw hB)
    have hlog_int : IntervalIntegrable (fun s ↦ |Real.log (P.collocPoint ν i j - s)|)
        MeasureTheory.volume 0 (P.collocPoint ν i j) := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|)
          MeasureTheory.volume 0 (P.collocPoint ν i j) :=
        intervalIntegral.intervalIntegrable_log'.norm
      simpa [sub_self] using (h0.comp_sub_left (P.collocPoint ν i j)).symm
    have hlog_sum : (∑ l ∈ Finset.range n,
        if hl : l < n then
          ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
            (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ), |Real.log (P.collocPoint ν i j - s)|
        else 0) ≤ X * (1 + |Real.log X|) :=
      (sum_subinterval_integral_le P hxij_mem.1 hlog_int (fun _ ↦ abs_nonneg _) i
        (P.collocPoint_mem_subinterval ν i j).1).trans
        (integral_abs_log_sub_le_step hxij_mem.1 hX (by linarith [hxij_mem.2]))
    have hconst_nn : 0 ≤ K_nu * M_d * P.hMax ^ ν :=
      mul_nonneg (mul_nonneg hKnu_pos.le hMd_pos.le) hpow_nn
    calc |∑ l ∈ Finset.range n, _|
        ≤ ∑ l ∈ Finset.range n, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range n,
            (K_nu * M_d * P.hMax ^ ν *
              (if hl : l < n then
                ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
                  (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ), |Real.log (P.collocPoint ν i j - s)|
              else 0) +
            (3 / 4 : ℝ) * ((nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
              posSubintervalError P ν hν y u l)) :=
          Finset.sum_le_sum hterm_hist
      _ = K_nu * M_d * P.hMax ^ ν *
            (∑ l ∈ Finset.range n,
              if hl : l < n then
                ∫ s in (P.x (⟨l, hl.trans hn⟩ : Fin P.N).castSucc)..
                  (P.x (⟨l, hl.trans hn⟩ : Fin P.N).succ), |Real.log (P.collocPoint ν i j - s)|
              else 0) +
            (3 / 4 : ℝ) * ∑ l ∈ Finset.range n,
              (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                posSubintervalError P ν hν y u l := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν +
            (3 / 4 : ℝ) * ∑ l ∈ Finset.range n,
              (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                posSubintervalError P ν hν y u l := by
          have h1 : K_nu * M_d * P.hMax ^ ν * _ ≤
              K_nu * M_d * P.hMax ^ ν * (X * (1 + |Real.log X|)) :=
            mul_le_mul_of_nonneg_left hlog_sum hconst_nn
          have h2 : K_nu * M_d * P.hMax ^ ν * (X * (1 + |Real.log X|)) =
              K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν := by ring
          exact add_le_add (h1.trans_eq h2) le_rfl
  have hR_pow : K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν +
      K_nu * (2 + X ^ 2) * M_d * P.hMax ^ ν ≤ (3 / 4 : ℝ) * (R_const * P.hMax ^ ν) := by
    calc K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν +
          K_nu * (2 + X ^ 2) * M_d * P.hMax ^ ν
        = (K_nu * M_d * (X * (1 + |Real.log X|)) + K_nu * (2 + X ^ 2) * M_d) * P.hMax ^ ν := by
            ring
      _ ≤ ((3 / 4 : ℝ) * R_const) * P.hMax ^ ν := mul_le_mul_of_nonneg_right hR_ge hpow_nn
      _ = (3 / 4 : ℝ) * (R_const * P.hMax ^ ν) := by ring
  rw [hcolloc_eq]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add hhist_split hloc_res) hdiag_le).trans ?_
  calc (K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν +
          (3 / 4 : ℝ) * ∑ l ∈ Finset.range n,
            (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
              posSubintervalError P ν hν y u l +
          K_nu * (2 + X ^ 2) * M_d * P.hMax ^ ν) +
          (1 / 4 : ℝ) * posSubintervalError P ν hν y u n
      = (1 / 4 : ℝ) * posSubintervalError P ν hν y u n +
          ((3 / 4 : ℝ) * ∑ l ∈ Finset.range n,
            (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
              posSubintervalError P ν hν y u l +
          (K_nu * M_d * (X * (1 + |Real.log X|)) * P.hMax ^ ν +
            K_nu * (2 + X ^ 2) * M_d * P.hMax ^ ν)) := by ring
    _ ≤ (1 / 4 : ℝ) * posSubintervalError P ν hν y u n +
          ((3 / 4 : ℝ) * ∑ l ∈ Finset.range n,
            (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
              posSubintervalError P ν hν y u l +
          (3 / 4 : ℝ) * (R_const * P.hMax ^ ν)) :=
        add_le_add le_rfl (add_le_add le_rfl hR_pow)
    _ = (1 / 4 : ℝ) * posSubintervalError P ν hν y u n +
          (3 / 4 : ℝ) *
            ((∑ l ∈ Finset.range n,
                (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                  posSubintervalError P ν hν y u l) +
              R_const * P.hMax ^ ν) := by ring

/-- Existence, uniqueness (among zero-extended grid functions), and uniform `O(hMax ^ ν)` nodal
convergence for `IsProductIntLinearChebyshevVIESol` whenever `P.hMax ≤ δ`, assuming `1 ≤ ν`,
`0 < X`, `y` is `C^ν` on `[0, X]` solving the linear logarithmic Volterra equation, and
`Function.uncurry K` is `C^ν` on `[0, X] × [0, X]`. -/
theorem existsUnique_and_convergence_hMax_pow {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X)) :
    ∃ δ > 0, ∃ C > 0, ∀ (P : MeshPartition X), P.hMax ≤ δ →
      (∃! u : Fin P.N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin P.N → ℕ → ℝ, IsProductIntLinearChebyshevVIESol P ν f K u →
        maxCollocError P ν y u ≤ C * P.hMax ^ ν := by
  obtain ⟨k₀_raw, hk₀_raw⟩ :=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image hK_reg.continuousOn.abs
  let k₀ : ℝ := max k₀_raw 0 + 1
  have hk₀_pos : 0 < k₀ := by linarith [le_max_right k₀_raw 0]
  have hK_le : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀ := fun x hx s hs ↦ by
    have h1 : |Function.uncurry K (x, s)| ≤ k₀_raw := hk₀_raw ⟨(x, s), ⟨hx, hs⟩, rfl⟩
    dsimp only [Function.uncurry] at h1; linarith [le_max_left k₀_raw 0]
  have hK_cont : ∀ x ∈ Set.Icc 0 X, ContinuousOn (K x) (Set.Icc 0 X) := fun x hx ↦
    hK_reg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx, hs⟩
  obtain ⟨M_d, hMd_pos, hMd⟩ := exists_uniform_sDeriv_bound_mul hX ν hK_reg hy_reg
  obtain ⟨δ₁, hδ₁_pos, hδ₁_quarter⟩ := exists_step_quarter_bound ν hk₀_pos
  let Λ : ℝ := 2 * ∑ r ∈ Finset.range ν, (2 * (r : ℝ) + 1) ^ 2
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let K_nu : ℝ := (1 + Λ) / (Nat.factorial (ν - 1) : ℝ)
  have hKnu_pos : 0 < K_nu := by dsimp only [K_nu]; positivity
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  let δ₀ : ℝ := min 1 (3 / (8 * (ν : ℝ) * k₀ * (Λ + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left 1 _
  let M_far : ℝ := max (|Real.log δ₀|) (|Real.log (max X 1)|) + |Real.log δ₀|
  have hMfar_nn : 0 ≤ M_far := by
    dsimp only [M_far]
    linarith [abs_nonneg (Real.log δ₀), le_max_left (|Real.log δ₀|) (|Real.log (max X 1)|)]
  let M_gron : ℝ := (4 / 3 : ℝ) * k₀ * Λ * M_far + 1
  have hMgron_pos : 0 < M_gron := by dsimp only [M_gron]; positivity
  have hMgron_ge : k₀ * Λ * M_far ≤ (3 / 4 : ℝ) * M_gron := by
    have h1 : (3 / 4 : ℝ) * M_gron = k₀ * Λ * M_far + 3 / 4 := by dsimp only [M_gron]; ring
    linarith
  let δ₂ : ℝ := (1 / 2 : ℝ) * Real.log 2 / (4 * M_gron)
  have hδ₂_pos : 0 < δ₂ := by have := Real.log_pos one_lt_two; dsimp only [δ₂]; positivity
  let I_X : ℝ := X * (1 + |Real.log X|)
  have hIX_nn : 0 ≤ I_X := by dsimp only [I_X]; positivity
  let R_const : ℝ := (4 / 3 : ℝ) * (K_nu * M_d * I_X + K_nu * (2 + X ^ 2) * M_d) + 1
  have hR_pos : 0 < R_const := by dsimp only [R_const]; positivity
  have hR_ge : K_nu * M_d * I_X + K_nu * (2 + X ^ 2) * M_d ≤ (3 / 4 : ℝ) * R_const := by
    have h1 : (3 / 4 : ℝ) * R_const = K_nu * M_d * I_X + K_nu * (2 + X ^ 2) * M_d + 3 / 4 := by
      dsimp only [R_const]; ring
    linarith
  let C_total : ℝ := 4 * Real.exp (8 * M_gron * X) * R_const
  have hC_pos : 0 < C_total := by dsimp only [C_total]; positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, C_total, hC_pos, fun P hP_δ ↦ ?_⟩
  have hstep_quarter := hδ₁_quarter P (hP_δ.trans (min_le_left δ₁ δ₂))
  have hP_δ₂ : P.hMax ≤ δ₂ := hP_δ.trans (min_le_right δ₁ δ₂)
  have hexists_u : ∃! u : Fin P.N → ℕ → ℝ,
      IsProductIntLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0 := by
    refine existsUnique_isProductIntLinearChebyshevVIESol_of_step_bound P hν f K hk₀_pos.le
      hK_le fun i ↦ ?_
    have hsup_le : (Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
        (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntryCorr ν (P.step i) j m|) ≤
        (1 / 4 : ℝ) / (P.step i * k₀) := by
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [le_div_iff₀ (mul_pos (P.step_pos i) hk₀_pos), mul_comm]
      have hsub : ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntryCorr ν (P.step i) j m| ≤
          ∑ m ∈ Finset.range (ν + 1), |cMatrixEntryCorr ν (P.step i) j m| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
          (fun _ _ _ ↦ abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg (P.step_pos i).le hk₀_pos.le)).trans
        (hstep_quarter i j (Finset.mem_Icc.mp hj).2).le
    have hlt := (mul_le_mul_of_nonneg_left hsup_le
      (mul_nonneg (P.step_pos i).le hk₀_pos.le)).trans_eq
      (mul_div_cancel₀ _ (mul_pos (P.step_pos i) hk₀_pos).ne')
    exact hlt.trans_lt (by norm_num)
  refine ⟨hexists_u, fun u hu ↦ ?_⟩
  have hh_nn : ∀ l : ℕ, 0 ≤ meshStepNat P l := fun l ↦ by
    unfold meshStepNat; split_ifs with hl
    · exact (P.step_pos ⟨l, hl⟩).le
    · exact le_rfl
  have hh_le : ∀ l < P.N, meshStepNat P l ≤ P.hMax := fun l hl ↦ by
    unfold meshStepNat; rw [dite_eq_left hl]; exact P.step_le_hMax ⟨l, hl⟩
  have hsum_step : ∑ l ∈ Finset.range P.N, meshStepNat P l ≤ X := by
    have heq : ∑ l ∈ Finset.range P.N, meshStepNat P l = ∑ l : Fin P.N, P.step l := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ by unfold meshStepNat; rw [dite_eq_left l.isLt]
    rw [heq, P.sum_step_eq]
  have hw1_nn : ∀ n l : ℕ, 0 ≤ nearLogHistoryWeight P ν k₀ Λ δ₀ n l := fun n l ↦
    nearLogHistoryWeight_nonneg P ν hk₀_pos.le hΛ_nn δ₀ n l
  have hw1_sum : ∀ n ≤ P.N, ∑ l ∈ Finset.range n, nearLogHistoryWeight P ν k₀ Λ δ₀ n l ≤ 1 / 2 :=
    fun n _ ↦ sum_nearLogHistoryWeight_le P hν hk₀_pos hΛ_nn hδ₀_pos (min_le_right 1 _) n
  have hEpos_nn : ∀ n ≤ P.N, 0 ≤ posSubintervalError P ν hν y u n :=
    fun n _ ↦ posSubintervalError_nonneg P hν y u n
  have hrec : ∀ n ≤ P.N, posSubintervalError P ν hν y u n ≤
      (∑ l ∈ Finset.range n,
        (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
          posSubintervalError P ν hν y u l) +
        R_const * P.hMax ^ ν := by
    intro n hn_le
    have hpow_nn : 0 ≤ P.hMax ^ ν := pow_nonneg P.hMax_pos.le ν
    by_cases hn : n < P.N
    · have hsup_raw : (Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ |collocError P ν y u ⟨n, hn⟩ j|) ≤
          (1 / 4 : ℝ) * posSubintervalError P ν hν y u n +
            (3 / 4 : ℝ) *
              ((∑ l ∈ Finset.range n,
                  (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                    posSubintervalError P ν hν y u l) +
                R_const * P.hMax ^ ν) :=
        Finset.sup'_le _ _ fun j hj_mem ↦
          single_collocError_step_le hX P hν hy_sol hy_reg hK_reg hK_cont hu
            hk₀_pos hK_le hMd_pos hMd rfl rfl hKnu_pos hδ₀_pos hδ₀_le1
            hMgron_ge hR_ge hstep_quarter hn hj_mem
      have hE_eq : posSubintervalError P ν hν y u n =
          (Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
            (fun j ↦ |collocError P ν y u ⟨n, hn⟩ j|) := by
        unfold posSubintervalError; rw [dite_eq_left hn]
      rw [← hE_eq] at hsup_raw
      have hsub : (3 / 4 : ℝ) * posSubintervalError P ν hν y u n ≤
          (3 / 4 : ℝ) *
            ((∑ l ∈ Finset.range n,
                (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                  posSubintervalError P ν hν y u l) +
              R_const * P.hMax ^ ν) := by
        calc (3 / 4 : ℝ) * posSubintervalError P ν hν y u n
            = posSubintervalError P ν hν y u n -
                (1 / 4 : ℝ) * posSubintervalError P ν hν y u n := by ring
          _ ≤ (3 / 4 : ℝ) *
                ((∑ l ∈ Finset.range n,
                    (nearLogHistoryWeight P ν k₀ Λ δ₀ n l + meshStepNat P l * M_gron) *
                      posSubintervalError P ν hν y u l) +
                  R_const * P.hMax ^ ν) := sub_le_iff_le_add'.mpr hsup_raw
      exact le_of_mul_le_mul_left hsub (by norm_num : (0 : ℝ) < 3 / 4)
    · unfold posSubintervalError
      rw [dite_eq_right hn]
      exact add_nonneg
        (Finset.sum_nonneg fun l _ ↦
          mul_nonneg (add_nonneg (hw1_nn n l) (mul_nonneg (hh_nn l) hMgron_pos.le))
            (posSubintervalError_nonneg P hν y u l))
        (mul_nonneg hR_pos.le hpow_nn)
  have hsmall_gron : 4 * M_gron * P.hMax ≤ (1 - (1 / 2 : ℝ)) * Real.log 2 := by
    calc 4 * M_gron * P.hMax
        ≤ 4 * M_gron * δ₂ := mul_le_mul_of_nonneg_left hP_δ₂ (by positivity)
      _ = (1 - (1 / 2 : ℝ)) * Real.log 2 := by
          dsimp only [δ₂]; field_simp [hMgron_pos.ne']; ring
  have hgron := weakly_singular_log_discrete_gronwall
    (θ := 1 / 2) (M := M_gron) (δ := R_const * P.hMax ^ ν)
    (by norm_num) (by norm_num) hMgron_pos.le
    (mul_nonneg hR_pos.le (pow_nonneg P.hMax_pos.le ν)) hX.le
    hh_nn hh_le hsum_step hsmall_gron hw1_nn hw1_sum hEpos_nn hrec
  rw [maxCollocError_le_iff]
  intro i j hj
  have hE_bound_le : ∀ m ≤ P.N, posSubintervalError P ν hν y u m ≤ C_total * P.hMax ^ ν :=
    fun m hm ↦ (hgron m hm).trans_eq (by
      dsimp only [C_total]
      have h1 : (2 : ℝ) / (1 - (1 / 2 : ℝ)) = 4 := by norm_num
      have h2 : 4 * M_gron / (1 - (1 / 2 : ℝ)) * X = 8 * M_gron * X := by ring
      rw [h1, h2]; ring)
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · by_cases hi0 : (i : ℕ) = 0
    · rw [show i = ⟨0, P.one_le_N⟩ from Fin.ext hi0, collocError_zero_zero P ν hy_sol hu, abs_zero]
      exact mul_nonneg hC_pos.le (pow_nonneg P.hMax_pos.le ν)
    · let iprev : Fin P.N := ⟨(i : ℕ) - 1, by omega⟩
      have hsucc : (iprev : ℕ) + 1 < P.N := by simp [iprev]; omega
      rw [show i = ⟨(iprev : ℕ) + 1, hsucc⟩ by ext; simp [iprev]; omega,
        collocError_succ_zero P hν y hu iprev hsucc]
      exact (abs_collocError_le_posSubintervalError P hν y u iprev hν le_rfl).trans
        (hE_bound_le (iprev : ℕ) iprev.isLt.le)
  · exact (abs_collocError_le_posSubintervalError P hν y u i hj1 hj).trans
      (hE_bound_le (i : ℕ) i.isLt.le)

/-- Uniform `O(hMax ^ ν)` nodal convergence theorem for `IsProductIntLinearChebyshevVIESol`
when `P.hMax ≤ δ`. -/
theorem convergence_hMax_pow {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X)) :
    ∃ δ > 0, ∃ C > 0, ∀ (P : MeshPartition X), P.hMax ≤ δ →
      ∀ u : Fin P.N → ℕ → ℝ, IsProductIntLinearChebyshevVIESol P ν f K u →
        maxCollocError P ν y u ≤ C * P.hMax ^ ν := by
  obtain ⟨δ, hδ, C, hC, hmain⟩ :=
    existsUnique_and_convergence_hMax_pow hX hν hy_sol hy_reg hK_reg
  exact ⟨δ, hδ, C, hC, fun P hP u hu ↦ (hmain P hP).2 u hu⟩

/-- Global `O(N ^ (-ν))` nodal convergence and unique solvability across any mesh family
satisfying `P.hMax ≤ c * X / P.N` (`c > 0`) once `P.N ≥ N₀`. -/
theorem convergence_of_hMax_le_const_div_N {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X))
    {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ (P : MeshPartition X),
      N₀ ≤ P.N → P.hMax ≤ c * X / (P.N : ℝ) →
      (∃! u : Fin P.N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin P.N → ℕ → ℝ, IsProductIntLinearChebyshevVIESol P ν f K u →
        maxCollocError P ν y u ≤ C * ((P.N : ℝ) ^ ν)⁻¹ := by
  obtain ⟨δ, hδ, C₀, hC₀, hmain⟩ :=
    existsUnique_and_convergence_hMax_pow hX hν hy_sol hy_reg hK_reg
  let N₀ : ℕ := Nat.ceil (c * X / δ) + 1
  let C : ℝ := C₀ * (c * X) ^ ν
  refine ⟨N₀, by dsimp only [N₀]; omega, C, by dsimp only [C]; positivity, fun P hPN hPh ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (P.N : ℝ) := Nat.cast_pos.mpr P.one_le_N
  have hceil_le : c * X / δ ≤ (P.N : ℝ) :=
    (Nat.le_ceil _).trans ((by dsimp only [N₀]; push_cast; linarith :
      (Nat.ceil (c * X / δ) : ℝ) ≤ (N₀ : ℝ)).trans (Nat.cast_le.mpr hPN))
  have hdiv_le_δ : c * X / (P.N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN_pos]; linarith [(div_le_iff₀ hδ).mp hceil_le]
  obtain ⟨hex, herr⟩ := hmain P (hPh.trans hdiv_le_δ)
  refine ⟨hex, fun u hu ↦ ?_⟩
  calc maxCollocError P ν y u
      ≤ C₀ * P.hMax ^ ν := herr u hu
    _ ≤ C₀ * (c * X / (P.N : ℝ)) ^ ν :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.hMax_pos.le hPh ν) hC₀.le
    _ = C * ((P.N : ℝ) ^ ν)⁻¹ := by
        dsimp only [C]; rw [div_eq_mul_inv, mul_pow, inv_pow]; ring

/-- Global `O(N ^ (-ν))` nodal convergence on the uniform mesh family `uniformMesh hX N hN`. -/
theorem convergence_uniformMesh {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N), N₀ ≤ N →
      (∃! u : Fin (uniformMesh hX N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (uniformMesh hX N hN) ν f K u ∧
          ∀ i : Fin (uniformMesh hX N hN).N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin (uniformMesh hX N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (uniformMesh hX N hN) ν f K u →
          maxCollocError (uniformMesh hX N hN) ν y u ≤ C * ((N : ℝ) ^ ν)⁻¹ := by
  obtain ⟨N₀, hN₀, C, hC, hconv⟩ :=
    convergence_of_hMax_le_const_div_N hX hν hy_sol hy_reg hK_reg one_pos
  refine ⟨N₀, hN₀, C, hC, fun N hN hNN₀ ↦ ?_⟩
  have hstep : (uniformMesh hX N hN).hMax ≤ 1 * X / ((uniformMesh hX N hN).N : ℝ) := by
    rw [uniformMesh_hMax, uniformMesh_N, one_mul]
  simpa only [uniformMesh_N] using hconv (uniformMesh hX N hN) hNN₀ hstep

/-- Global `O(N ^ (-ν))` nodal convergence across `c`-quasi-uniform partitions
(`IsQuasiUniformMesh c P`). -/
theorem convergence_isQuasiUniformMesh {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X))
    {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ (P : MeshPartition X),
      IsQuasiUniformMesh c P → N₀ ≤ P.N →
      (∃! u : Fin P.N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin P.N → ℕ → ℝ, IsProductIntLinearChebyshevVIESol P ν f K u →
        maxCollocError P ν y u ≤ C * ((P.N : ℝ) ^ ν)⁻¹ := by
  obtain ⟨N₀, hN₀, C, hC, hconv⟩ :=
    convergence_of_hMax_le_const_div_N hX hν hy_sol hy_reg hK_reg hc
  exact ⟨N₀, hN₀, C, hC, fun P hqu hNN₀ ↦ hconv P hNN₀ (hMax_le_of_isQuasiUniformMesh hqu)⟩

/-- Global `O(N ^ (-ν))` nodal convergence on the graded mesh family `gradedMesh hX r hr N hN`
with grading exponent `1 ≤ r`. -/
theorem convergence_gradedMesh {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy_sol : IsLinearLogVolterraSol X f K y)
    (hy_reg : ContDiffOn ℝ ν y (Set.Icc 0 X))
    (hK_reg : ContDiffOn ℝ ν (Function.uncurry K) (Set.Icc 0 X ×ˢ Set.Icc 0 X))
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N), N₀ ≤ N →
      (∃! u : Fin (gradedMesh hX r hr N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (gradedMesh hX r hr N hN) ν f K u ∧
          ∀ i : Fin (gradedMesh hX r hr N hN).N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin (gradedMesh hX r hr N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (gradedMesh hX r hr N hN) ν f K u →
          maxCollocError (gradedMesh hX r hr N hN) ν y u ≤ C * ((N : ℝ) ^ ν)⁻¹ := by
  obtain ⟨N₀, hN₀, C, hC, hconv⟩ :=
    convergence_of_hMax_le_const_div_N hX hν hy_sol hy_reg hK_reg (zero_lt_one.trans_le hr)
  refine ⟨N₀, hN₀, C, hC, fun N hN hNN₀ ↦ ?_⟩
  have hstep : (gradedMesh hX r hr N hN).hMax ≤ r * X / ((gradedMesh hX r hr N hN).N : ℝ) := by
    rw [gradedMesh_N]; exact gradedMesh_hMax_le hX r hr N hN
  simpa only [gradedMesh_N] using hconv (gradedMesh hX r hr N hN) hNN₀ hstep

end GlobalConvergence

end Papers.arxiv_2307_09419
