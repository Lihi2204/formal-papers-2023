module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.AmoebaTentacles
public import Papers.arxiv_2301_13485.TropicalCharacterization
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Complex Amoeba Closedness and Contour-Integral Disk Root Counting

This module proves that the complex amoeba of any finite-dimensional complex polynomial zero locus
is closed, establishes the argument-principle contour integral formula for `countRootsInDisk`,
and derives continuity/homotopy invariance and polynomial Rouché's theorem on circles.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Topology Interval
open Complex MeasureTheory

/-! ### Closedness of polynomial amoebas -/

private theorem continuous_mvPolynomial_eval {ι : Type*} (p : MvPolynomial ι ℂ) :
    Continuous (fun v : ι → ℂ ↦ MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

/-- The complex amoeba of the zero locus of any finite-variable complex polynomial is closed in
`ι → ℝ`. -/
theorem isClosed_amoeba_polyZeroLocus {ι : Type*} [Finite ι] (p : MvPolynomial ι ℂ) :
    IsClosed (Complex.amoeba p.polyZeroLocus) := by
  let := Fintype.ofFinite ι
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  choose z hzmem hz using fun n ↦ (Complex.mem_amoeba_iff).mp (hu n)
  have hnorm : ∀ n i, ‖z n i‖ = Real.exp (u n i) := fun n i ↦ by
    rw [← (hz n).2, Complex.torusLog_apply, Real.exp_log (norm_pos_iff.mpr ((hz n).1 i))]
  have hbound_i : ∀ i : ι, ∃ R_i : ℝ, ∀ n : ℕ, ‖z n i‖ ≤ R_i := by
    intro i
    have hlim_i : Filter.Tendsto (fun m ↦ Real.exp (u m i)) Filter.atTop (𝓝 (Real.exp (x i))) :=
      (Real.continuous_exp.tendsto _).comp ((continuous_apply i).tendsto _ |>.comp hlim)
    rcases Filter.eventually_atTop.mp
        (hlim_i.eventually (gt_mem_nhds (lt_add_one (Real.exp (x i))))) with ⟨N, hN⟩
    let M₀ : ℝ := (Finset.range (N + 1)).sup' (by simp) fun m ↦ ‖z m i‖
    refine ⟨max M₀ (Real.exp (x i) + 1), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact le_trans (by rw [hnorm n i]; exact (hN n hn).le) (le_max_right _ _)
    · exact le_trans (Finset.le_sup' (fun m ↦ ‖z m i‖) (Finset.mem_range.mpr (by omega)))
        (le_max_left _ _)
  choose R_i hR_i using hbound_i
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h_emp | h_ne
  · have : IsEmpty ι := Finset.univ_eq_empty_iff.mp h_emp
    refine Complex.mem_amoeba_iff.mpr ⟨0, ?_, fun i ↦ (IsEmpty.false i).elim,
      by ext i; exact (IsEmpty.false i).elim⟩
    have h0 : z 0 = 0 := by ext i; exact (IsEmpty.false i).elim
    rw [← h0]; exact hzmem 0
  · let R₀ : ℝ := Finset.univ.sup' h_ne R_i
    have hz_ball : ∀ n, z n ∈ Metric.closedBall (0 : ι → ℂ) R₀ := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
      · intro i; exact (hR_i i n).trans (Finset.le_sup' R_i (Finset.mem_univ i))
      · obtain ⟨i₀⟩ := h_ne
        exact le_trans (norm_nonneg (z 0 i₀))
          ((hR_i i₀ 0).trans (Finset.le_sup' R_i (Finset.mem_univ i₀)))
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ι → ℂ) R₀).tendsto_subseq hz_ball
    have hw_locus : w ∈ p.polyZeroLocus := by
      rw [MvPolynomial.mem_polyZeroLocus_iff]
      have hcont : Continuous (fun v : ι → ℂ ↦ MvPolynomial.eval v p) :=
        continuous_mvPolynomial_eval p
      have h0 : Filter.Tendsto (fun n ↦ MvPolynomial.eval (z (φ n)) p) Filter.atTop
          (𝓝 (MvPolynomial.eval w p)) := (hcont.tendsto w).comp hφ_lim
      have hconst : (fun n ↦ MvPolynomial.eval (z (φ n)) p) = fun _ ↦ 0 := by
        ext n; exact (MvPolynomial.mem_polyZeroLocus_iff).mp (hzmem (φ n))
      rw [hconst] at h0
      exact tendsto_nhds_unique h0 tendsto_const_nhds
    have hw_torus : w ∈ Complex.algebraicTorus ι := by
      intro i
      have h1 : Filter.Tendsto (fun n ↦ ‖z (φ n) i‖) Filter.atTop (𝓝 ‖w i‖) :=
        ((continuous_norm.comp
          (continuous_apply i : Continuous fun v : ι → ℂ ↦ v i)).tendsto w).comp hφ_lim
      have h2 : Filter.Tendsto (fun n ↦ Real.exp (u (φ n) i)) Filter.atTop (𝓝 (Real.exp (x i))) :=
        (Real.continuous_exp.tendsto _).comp
          (((continuous_apply i).tendsto x).comp (hlim.comp hφ_mono.tendsto_atTop))
      have heq_seq : (fun n ↦ ‖z (φ n) i‖) = (fun n ↦ Real.exp (u (φ n) i)) := by
        ext n; exact hnorm (φ n) i
      rw [heq_seq] at h1
      have hwnorm : ‖w i‖ = Real.exp (x i) := tendsto_nhds_unique h1 h2
      rw [← norm_ne_zero_iff, hwnorm]
      exact Real.exp_ne_zero _
    refine Complex.mem_amoeba_iff.mpr ⟨w, hw_locus, hw_torus, ?_⟩
    ext i
    have h1 : Filter.Tendsto (fun n ↦ ‖z (φ n) i‖) Filter.atTop (𝓝 ‖w i‖) :=
      ((continuous_norm.comp
        (continuous_apply i : Continuous fun v : ι → ℂ ↦ v i)).tendsto w).comp hφ_lim
    have h2 : Filter.Tendsto (fun n ↦ Real.exp (u (φ n) i)) Filter.atTop (𝓝 (Real.exp (x i))) :=
      (Real.continuous_exp.tendsto _).comp
        (((continuous_apply i).tendsto x).comp (hlim.comp hφ_mono.tendsto_atTop))
    have heq_seq : (fun n ↦ ‖z (φ n) i‖) = (fun n ↦ Real.exp (u (φ n) i)) := by
      ext n; exact hnorm (φ n) i
    rw [heq_seq] at h1
    have hwnorm : ‖w i‖ = Real.exp (x i) := tendsto_nhds_unique h1 h2
    rw [Complex.torusLog_apply, hwnorm, Real.log_exp]

/-! ### Contour-integral root counting in open disks -/

/-- Number of roots (counted with multiplicity) of `P : ℂ[X]` in the open disk `‖z‖ < R`. -/
noncomputable def countRootsInDisk (P : ℂ[X]) (R : ℝ) : ℕ :=
  Multiset.countP (fun z : ℂ ↦ ‖z‖ < R) P.roots

private theorem countP_singleton (p : ℂ → Prop) [DecidablePred p] (r : ℂ) :
    Multiset.countP p {r} = if p r then 1 else 0 := by
  change Multiset.countP p (r ::ₘ 0) = if p r then 1 else 0
  rw [Multiset.countP_cons, Multiset.countP_zero]
  simp

/-- Constant polynomials have zero roots in any disk. -/
theorem countRootsInDisk_C (c : ℂ) (R : ℝ) : countRootsInDisk (Polynomial.C c) R = 0 := by
  rw [countRootsInDisk, Polynomial.roots_C]; rfl

/-- `C c * X` (`c ≠ 0`) has `1` root in `‖z‖ < R` iff `0 < R`. -/
theorem countRootsInDisk_C_mul_X {c : ℂ} (hc : c ≠ 0) (R : ℝ) :
    countRootsInDisk (Polynomial.C c * Polynomial.X) R = if 0 < R then 1 else 0 := by
  rw [countRootsInDisk,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) Polynomial.X_ne_zero),
    Polynomial.roots_C, zero_add, Polynomial.roots_X, countP_singleton, norm_zero]

/-- `C c * X ^ n` (`c ≠ 0`) has `n` roots in `‖z‖ < R` iff `0 < R`. -/
theorem countRootsInDisk_C_mul_X_pow {c : ℂ} (hc : c ≠ 0) (n : ℕ) (R : ℝ) :
    countRootsInDisk (Polynomial.C c * Polynomial.X ^ n) R = if 0 < R then n else 0 := by
  rw [countRootsInDisk, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero n Polynomial.X_ne_zero)),
    Polynomial.roots_C, zero_add, Polynomial.roots_X_pow, Multiset.countP_nsmul,
    countP_singleton, norm_zero]
  split_ifs <;> simp

/-- `C a * (X - C r)` (`a ≠ 0`) has `1` root in `‖z‖ < R` iff `‖r‖ < R`. -/
theorem countRootsInDisk_C_mul_sub {a : ℂ} (ha : a ≠ 0) (r : ℂ) (R : ℝ) :
    countRootsInDisk (Polynomial.C a * (Polynomial.X - Polynomial.C r)) R =
      if ‖r‖ < R then 1 else 0 := by
  rw [countRootsInDisk, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (Polynomial.X_sub_C_ne_zero r)),
    Polynomial.roots_C, zero_add, Polynomial.roots_X_sub_C, countP_singleton]

/-- `C a * (X - C r₁) * (X - C r₂)` (`a ≠ 0`) counts each factor's root in `‖z‖ < R`. -/
theorem countRootsInDisk_C_mul_sub_sub {a : ℂ} (ha : a ≠ 0) (r₁ r₂ : ℂ) (R : ℝ) :
    countRootsInDisk
        (Polynomial.C a * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) R =
      (if ‖r₁‖ < R then 1 else 0) + (if ‖r₂‖ < R then 1 else 0) := by
  have h1 : Polynomial.C a ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have h2 : Polynomial.X - Polynomial.C r₁ ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
  have h3 : Polynomial.X - Polynomial.C r₂ ≠ 0 := Polynomial.X_sub_C_ne_zero r₂
  rw [countRootsInDisk, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_C, zero_add,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.countP_add,
    countP_singleton, countP_singleton]

/-- `X * (X - C r₁) * (X - C r₂)` counts `0`, `r₁`, and `r₂` in `‖z‖ < R`. -/
theorem countRootsInDisk_X_mul_sub_sub (r₁ r₂ : ℂ) (R : ℝ) :
    countRootsInDisk (Polynomial.X * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂)) R =
      (if 0 < R then 1 else 0) + (if ‖r₁‖ < R then 1 else 0) + (if ‖r₂‖ < R then 1 else 0) := by
  have h1 : Polynomial.X - Polynomial.C r₁ ≠ 0 := Polynomial.X_sub_C_ne_zero r₁
  have h2 : Polynomial.X - Polynomial.C r₂ ≠ 0 := Polynomial.X_sub_C_ne_zero r₂
  rw [countRootsInDisk, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h1) h2),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero h1), Polynomial.roots_X,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.countP_add,
    Multiset.countP_add, countP_singleton, countP_singleton, countP_singleton, norm_zero]

private theorem logDeriv_eval_eq_sum_roots {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ} (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = (P.roots.map fun a ↦ (z - a)⁻¹).sum := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hev := hsp.eval_eq_prod_roots z
  have hder := hsp.eval_derivative z
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hprod_ne : (P.roots.map (z - ·)).prod ≠ 0 := by
    intro h0; apply hz; rw [hev, h0, mul_zero]
  rw [hder, hev, mul_div_mul_left _ _ hlc, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  have hprod_eq : (P.roots.map (z - ·)).prod = (z - a) * ((P.roots.erase a).map (z - ·)).prod := by
    have hcons : a ::ₘ (P.roots.erase a) = P.roots := Multiset.cons_erase ha
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
  have hB_ne : ((P.roots.erase a).map (z - ·)).prod ≠ 0 := fun h0 ↦
    hprod_ne (by rw [hprod_eq, h0, mul_zero])
  rw [hprod_eq, mul_comm (z - a), ← div_eq_mul_inv, div_mul_eq_div_div, div_self hB_ne, one_div]

private theorem circleIntegral_sub_inv_of_outside {a : ℂ} {R : ℝ} (hR : 0 ≤ R) (ha : R < ‖a‖) :
    (∮ z in C(0, R), (z - a)⁻¹) = 0 := by
  refine DiffContOnCl.circleIntegral_eq_zero hR ?_
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, z - a ≠ 0 := fun z hz h0 ↦ by
    have hza : z = a := sub_eq_zero.mp h0
    rw [hza] at hz
    have hle : ‖a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  refine ⟨fun z hz ↦ ((differentiableAt_id.sub_const a).inv
    (hne z (Metric.ball_subset_closedBall hz))).differentiableWithinAt,
    fun z hz ↦ ((continuousAt_id.sub continuousAt_const).inv₀
      (hne z (Metric.closure_ball_subset_closedBall hz))).continuousWithinAt⟩

private theorem circleIntegrable_multiset_sum {c : ℂ} {R : ℝ}
    (m : Multiset (ℂ → ℂ)) (hm : ∀ f ∈ m, CircleIntegrable f c R) :
    CircleIntegrable (fun z ↦ (m.map (· z)).sum) c R := by
  induction m using Multiset.induction_on with
  | empty => simp [circleIntegrable_const]
  | @cons g t iht =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hm g (Multiset.mem_cons_self g t)).add
      (iht fun u hu ↦ hm u (Multiset.mem_cons_of_mem hu))

private theorem circleIntegral_multiset_sum {c : ℂ} {R : ℝ}
    (m : Multiset (ℂ → ℂ)) (hm : ∀ f ∈ m, CircleIntegrable f c R) :
    (∮ z in C(c, R), (m.map (· z)).sum) = (m.map fun f ↦ ∮ z in C(c, R), f z).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | @cons f s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hf : CircleIntegrable f c R := hm f (Multiset.mem_cons_self f s)
    have hs : ∀ g ∈ s, CircleIntegrable g c R := fun g hg ↦ hm g (Multiset.mem_cons_of_mem hg)
    have hsum_int : CircleIntegrable (fun z ↦ (s.map (· z)).sum) c R :=
      circleIntegrable_multiset_sum s hs
    change (∮ z in C(c, R), f z + (s.map (· z)).sum) = _
    rw [circleIntegral.integral_add hf hsum_int, ih hs]

/-- **Argument Principle for Polynomials on Circles**: if `P ≠ 0` has no roots on `‖z‖ = R`,
then `countRootsInDisk P R` equals `(2 * π * I)⁻¹ * ∮ z in C(0, R), P'(z) / P(z)`. -/
theorem countRootsInDisk_eq_circleIntegral {P : ℂ[X]} (hP : P ≠ 0) {R : ℝ} (hR : 0 < R)
    (hne : ∀ z : ℂ, ‖z‖ = R → P.eval z ≠ 0) :
    ((countRootsInDisk P R : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), P.derivative.eval z / P.eval z := by
  have hcongr : (∮ z in C(0, R), P.derivative.eval z / P.eval z) =
      ∮ z in C(0, R), ((P.roots.map fun a (z : ℂ) ↦ (z - a)⁻¹).map (· z)).sum := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [logDeriv_eval_eq_sum_roots hP (hne z hz_norm), Multiset.map_map]
    rfl
  rw [hcongr, circleIntegral_multiset_sum]
  · simp only [Multiset.map_map, Function.comp_apply]
    have hterm : ∀ a ∈ P.roots,
        (∮ z in C(0, R), (z - a)⁻¹) = if ‖a‖ < R then (2 * Real.pi * Complex.I : ℂ) else 0 := by
      intro a ha
      split_ifs with hlt
      · exact circleIntegral.integral_sub_inv_of_mem_ball
          (by simpa [Metric.mem_ball, dist_zero_right])
      · have hgt : R < ‖a‖ := by
          rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
          · exfalso; exact hne a heq.symm ((Polynomial.mem_roots hP).mp ha)
          · exact hgt
        exact circleIntegral_sub_inv_of_outside hR.le hgt
    have hmap : (P.roots.map fun a ↦ ∮ z in C(0, R), (z - a)⁻¹) =
        P.roots.map (fun a ↦ if ‖a‖ < R then (2 * Real.pi * Complex.I : ℂ) else 0) :=
      Multiset.map_congr rfl hterm
    have hsum_ite : ∀ m : Multiset ℂ,
        (m.map fun a ↦ if ‖a‖ < R then (2 * Real.pi * Complex.I : ℂ) else 0).sum =
          (Multiset.countP (fun z : ℂ ↦ ‖z‖ < R) m : ℂ) * (2 * Real.pi * Complex.I) := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a t iht =>
        by_cases hlt : ‖a‖ < R
        · simp [hlt, iht, add_mul, add_comm]
        · simp [hlt, iht]
    rw [hmap, hsum_ite P.roots, ← countRootsInDisk]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [← mul_assoc]
    field_simp [h2piI]
    rfl
  · intro f hf
    rw [Multiset.mem_map] at hf
    rcases hf with ⟨a, ha, rfl⟩
    refine ContinuousOn.circleIntegrable hR.le fun z hz ↦ ?_
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hza : z - a ≠ 0 := by
      intro h0
      have hza' : z = a := sub_eq_zero.mp h0
      rw [hza'] at hz_norm
      exact hne a hz_norm ((Polynomial.mem_roots hP).mp ha)
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hza).continuousWithinAt

private theorem eval_continuousWithinAt_of_coeff {X : Type*} [TopologicalSpace X]
    {s : Set X} {P : X → ℂ[X]} {D : ℕ} (hdeg : ∀ x ∈ s, (P x).natDegree ≤ D)
    (hcontP : ∀ k, ContinuousOn (fun x ↦ (P x).coeff k) s)
    {x₀ : X} (hx₀ : x₀ ∈ s) {z₀ : ℂ} :
    ContinuousWithinAt (fun p : X × ℂ ↦ (P p.1).eval p.2) (s ×ˢ Set.univ) (x₀, z₀) := by
  have heq : Set.EqOn (fun p : X × ℂ ↦ (P p.1).eval p.2)
      (fun p : X × ℂ ↦ ∑ k ∈ Finset.range (D + 1), (P p.1).coeff k * p.2 ^ k) (s ×ˢ Set.univ) := by
    intro p hp
    dsimp only
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg p.1 hp.1))]
  refine ContinuousWithinAt.congr ?_ heq (heq ⟨hx₀, Set.mem_univ z₀⟩)
  induction (Finset.range (D + 1)) using Finset.induction with
  | empty => simpa using continuousWithinAt_const
  | @insert k s' hks ih =>
    simp only [Finset.sum_insert hks]
    let Fk : X → ℂ := fun x ↦ (P x).coeff k
    have hc : ContinuousWithinAt (fun p : X × ℂ ↦ (P p.1).coeff k) (s ×ˢ Set.univ) (x₀, z₀) := by
      change ContinuousWithinAt (Fk ∘ Prod.fst) (s ×ˢ Set.univ) (x₀, z₀)
      exact (hcontP k x₀ hx₀).comp (continuous_fst.continuousWithinAt (s := s ×ˢ Set.univ))
        fun p hp ↦ hp.1
    have hz : ContinuousWithinAt (fun p : X × ℂ ↦ p.2 ^ k) (s ×ˢ Set.univ) (x₀, z₀) :=
      (continuous_pow k).continuousAt.comp_continuousWithinAt continuousWithinAt_snd
    exact (hc.mul hz).add ih

private theorem derivative_eval_continuousWithinAt_of_coeff {X : Type*} [TopologicalSpace X]
    {s : Set X} {P : X → ℂ[X]} {D : ℕ} (hdeg : ∀ x ∈ s, (P x).natDegree ≤ D)
    (hcontP : ∀ k, ContinuousOn (fun x ↦ (P x).coeff k) s)
    {x₀ : X} (hx₀ : x₀ ∈ s) {z₀ : ℂ} :
    ContinuousWithinAt (fun p : X × ℂ ↦ (P p.1).derivative.eval p.2) (s ×ˢ Set.univ) (x₀, z₀) := by
  have hdeg' : ∀ x ∈ s, (P x).derivative.natDegree ≤ D := fun x hx ↦
    (Polynomial.natDegree_derivative_le (P x)).trans ((Nat.sub_le _ _).trans (hdeg x hx))
  have hcontP' : ∀ k, ContinuousOn (fun x ↦ (P x).derivative.coeff k) s := fun k ↦ by
    simp only [Polynomial.coeff_derivative]
    exact (hcontP (k + 1)).mul continuousOn_const
  exact eval_continuousWithinAt_of_coeff hdeg' hcontP' hx₀

/-- **Continuity / Homotopy Invariance of Disk Root Counts**: on any connected subset `s` of a
first-countable topological space `X`, if `P x` is nonzero of bounded degree with continuous
coefficients on `s`, `R x > 0` is continuous on `s`, and `P x` has no roots on `‖z‖ = R x` for
all `x ∈ s`, then `countRootsInDisk (P x) (R x)` is constant on `s`. -/
theorem countRootsInDisk_const_of_continuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X} (hs : IsConnected s)
    {P : X → ℂ[X]} {D : ℕ} (hPne : ∀ x ∈ s, P x ≠ 0) (hdeg : ∀ x ∈ s, (P x).natDegree ≤ D)
    (hcontP : ∀ k, ContinuousOn (fun x ↦ (P x).coeff k) s)
    {R : X → ℝ} (hRpos : ∀ x ∈ s, 0 < R x) (hcontR : ContinuousOn R s)
    (hne : ∀ x ∈ s, ∀ z : ℂ, ‖z‖ = R x → (P x).eval z ≠ 0) :
    ∀ x ∈ s, ∀ y ∈ s, countRootsInDisk (P x) (R x) = countRootsInDisk (P y) (R y) := by
  let g : s → ℝ → ℝ := fun x θ ↦
    ((2 * Real.pi * Complex.I)⁻¹ *
      (deriv (circleMap 0 (R x.1)) θ *
        ((P x.1).derivative.eval (circleMap 0 (R x.1) θ) /
          (P x.1).eval (circleMap 0 (R x.1) θ)))).re
  let F : s → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g x θ
  have hF_eq : ∀ x : s, F x = (countRootsInDisk (P x.1) (R x.1) : ℝ) := fun x ↦ by
    have hci := countRootsInDisk_eq_circleIntegral (hPne x.1 x.2) (hRpos x.1 x.2) (hne x.1 x.2)
    have hre := congrArg Complex.re hci
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    unfold F g circleIntegral
    have hint : IntegrableOn (fun θ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        (deriv (circleMap 0 (R x.1)) θ *
          ((P x.1).derivative.eval (circleMap 0 (R x.1) θ) /
            (P x.1).eval (circleMap 0 (R x.1) θ)))) (Set.Ioc 0 (2 * Real.pi)) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      have hderiv_eq : ∀ φ : ℝ, deriv (circleMap 0 (R x.1)) φ =
          (R x.1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.I := fun φ ↦ by
        simp [deriv_circleMap, circleMap]
      simp_rw [hderiv_eq]
      have hcm_d : Continuous (fun φ : ℝ ↦
          (R x.1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.I) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
      refine continuousOn_const.mul (hcm_d.continuousOn.mul ?_)
      have hpoly_cont : ∀ Q : ℂ[X], Continuous (fun z : ℂ ↦ Q.eval z) := fun Q ↦ by
        simp_rw [Polynomial.eval_eq_sum_range]
        induction (Finset.range (Q.natDegree + 1)) using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert k s' hks ih =>
          simp only [Finset.sum_insert hks]
          exact (continuous_const.mul (continuous_pow k)).add ih
      refine ((hpoly_cont _).comp (continuous_circleMap 0 (R x.1))).continuousOn.div
        ((hpoly_cont _).comp (continuous_circleMap 0 (R x.1))).continuousOn ?_
      intro φ _
      have hφ_norm : ‖circleMap 0 (R x.1) φ‖ = R x.1 := by
        simp [circleMap, abs_of_pos (hRpos x.1 x.2)]
      exact hne x.1 x.2 _ hφ_norm
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp only [← Complex.reCLM_apply]
    exact Complex.reCLM.integral_comp_comm hint
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x₀
    have hR' : Continuous (fun y : s ↦ R y.1) := continuousOn_iff_continuous_domRestrict.mp hcontR
    have hcm : Continuous (fun p : s × ℝ ↦ circleMap 0 (R p.1.1) p.2) := by
      have hcm' : Continuous (fun p : s × ℝ ↦
          (R p.1.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp (hR'.comp continuous_fst)).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const))
      simpa [circleMap] using hcm'
    let φpair : s × ℝ → X × ℂ := fun p ↦ (p.1.1, circleMap 0 (R p.1.1) p.2)
    let Feval : X × ℂ → ℂ := fun q ↦ (P q.1).eval q.2
    let Fder : X × ℂ → ℂ := fun q ↦ (P q.1).derivative.eval q.2
    have hφ_cont : Continuous φpair := (continuous_subtype_val.comp continuous_fst).prodMk hcm
    have hmaps : Set.MapsTo φpair Set.univ (s ×ˢ Set.univ) := fun q _ ↦ ⟨q.1.2, Set.mem_univ _⟩
    have hmap_cont : Continuous (fun p : s × ℝ ↦ (P p.1.1).eval (circleMap 0 (R p.1.1) p.2)) := by
      change Continuous (Feval ∘ φpair)
      rw [continuous_iff_continuousAt]
      intro p
      have h2 : ContinuousWithinAt Feval (s ×ˢ Set.univ) (φpair p) :=
        eval_continuousWithinAt_of_coeff hdeg hcontP p.1.2 (z₀ := circleMap 0 (R p.1.1) p.2)
      exact (h2.comp (hφ_cont.continuousWithinAt (x := p)) hmaps).continuousAt Filter.univ_mem
    have hder_cont : Continuous (fun p : s × ℝ ↦
        (P p.1.1).derivative.eval (circleMap 0 (R p.1.1) p.2)) := by
      change Continuous (Fder ∘ φpair)
      rw [continuous_iff_continuousAt]
      intro p
      have h2 : ContinuousWithinAt Fder (s ×ˢ Set.univ) (φpair p) :=
        derivative_eval_continuousWithinAt_of_coeff hdeg hcontP p.1.2
          (z₀ := circleMap 0 (R p.1.1) p.2)
      exact (h2.comp (hφ_cont.continuousWithinAt (x := p)) hmaps).continuousAt Filter.univ_mem
    have hK_pos : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        0 < ‖(P x₀.1).eval (circleMap 0 (R x₀.1) θ)‖ := fun θ _ ↦
      norm_pos_iff.mpr (hne x₀.1 x₀.2 _ (by simp [circleMap, abs_of_pos (hRpos x₀.1 x₀.2)]))
    obtain ⟨θ_min, hθ_min_mem, hθ_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), Set.left_mem_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)⟩
      ((continuous_norm.comp hmap_cont).comp (continuous_const.prodMk continuous_id)).continuousOn
    let m₀ : ℝ := ‖(P x₀.1).eval (circleMap 0 (R x₀.1) θ_min)‖
    have hm₀ : 0 < m₀ := hK_pos θ_min hθ_min_mem
    have hU_lower : ∀ᶠ x : s in 𝓝 x₀, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        m₀ / 2 < ‖(P x.1).eval (circleMap 0 (R x.1) θ)‖ := by
      have htube : ∀ θ : ℝ, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 θ, ∀ x ∈ U, ∀ φ ∈ V,
          θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
            m₀ / 2 < ‖(P x.1).eval (circleMap 0 (R x.1) φ)‖ := by
        intro θ
        by_cases hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
        · have hlt : m₀ / 2 < ‖(P x₀.1).eval (circleMap 0 (R x₀.1) θ)‖ :=
            lt_of_lt_of_le (half_lt_self hm₀) (hθ_min hθ)
          have hnhds := ((continuous_norm.comp hmap_cont).continuousAt (x := (x₀, θ))).eventually
            (lt_mem_nhds hlt)
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
          rcases hnhds with ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩
          exact ⟨{x | p₁ x}, hp₁, {φ | p₂ φ}, hp₂, fun x hx φ hφ _ ↦ hp₁₂ hx hφ⟩
        · exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem,
            fun _ _ _ _ h ↦ absurd h hθ⟩
      choose U hU V hV hUV using htube
      obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover V fun θ _ ↦ hV θ
      refine Filter.Eventually.mono
        ((Filter.biInter_finset_mem t).mpr fun θ _ ↦ hU θ) ?_
      intro x hx φ hφ
      have hmem := ht_cov hφ
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨θ, hθt, hφV⟩
      exact hUV θ x (Set.mem_iInter₂.mp hx θ hθt) φ hφV (ht_sub θ hθt)
    have hR_bound : ∀ᶠ x : s in 𝓝 x₀, R x.1 ≤ R x₀.1 + 1 :=
      (hR'.continuousAt.eventually (gt_mem_nhds (lt_add_one (R x₀.1)))).mono fun _ hx ↦ hx.le
    have hder_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x : s in 𝓝 x₀, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖(P x.1).derivative.eval (circleMap 0 (R x.1) θ)‖ ≤ M := by
      have hcont_dnorm : Continuous (fun p : s × ℝ ↦
          ‖(P p.1.1).derivative.eval (circleMap 0 (R p.1.1) p.2)‖) := continuous_norm.comp hder_cont
      obtain ⟨θ_max, _, hθ_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨(0 : ℝ), Set.left_mem_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)⟩
        (hcont_dnorm.comp (continuous_const.prodMk continuous_id)).continuousOn
      let M₀ : ℝ := ‖(P x₀.1).derivative.eval (circleMap 0 (R x₀.1) θ_max)‖
      refine ⟨M₀ + 1, by positivity, ?_⟩
      have htube : ∀ θ : ℝ, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 θ, ∀ x ∈ U, ∀ φ ∈ V,
          θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
            ‖(P x.1).derivative.eval (circleMap 0 (R x.1) φ)‖ < M₀ + 1 := by
        intro θ
        by_cases hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
        · have hle : ‖(P x₀.1).derivative.eval (circleMap 0 (R x₀.1) θ)‖ ≤ M₀ := by
            simpa using hθ_max hθ
          have hlt : ‖(P x₀.1).derivative.eval (circleMap 0 (R x₀.1) θ)‖ < M₀ + 1 := by linarith
          have hnhds := (hcont_dnorm.continuousAt (x := (x₀, θ))).eventually (gt_mem_nhds hlt)
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
          rcases hnhds with ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩
          exact ⟨{x | p₁ x}, hp₁, {φ | p₂ φ}, hp₂, fun x hx φ hφ _ ↦ hp₁₂ hx hφ⟩
        · exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem,
            fun _ _ _ _ h ↦ absurd h hθ⟩
      choose U hU V hV hUV using htube
      obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover V fun θ _ ↦ hV θ
      refine Filter.Eventually.mono
        ((Filter.biInter_finset_mem t).mpr fun θ _ ↦ hU θ) ?_
      intro x hx φ hφ
      have hmem := ht_cov hφ
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨θ, hθt, hφV⟩
      exact (hUV θ x (Set.mem_iInter₂.mp hx θ hθt) φ hφV (ht_sub θ hθt)).le
    rcases hder_bound with ⟨M, hM, hU_der⟩
    let B : ℝ := (2 * Real.pi)⁻¹ * ((R x₀.1 + 1) * (M / (m₀ / 2)))
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hU_lower] with x hx
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro θ hθ
      have hθ' := Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hθ
      have hθ_icc : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ'.1.le, hθ'.2⟩
      have hne_z : (P x.1).eval (circleMap 0 (R x.1) θ) ≠ 0 := by
        rw [← norm_ne_zero_iff]; linarith [hx θ hθ_icc]
      have hderiv_eq : (fun φ : ℝ ↦ deriv (circleMap 0 (R x.1)) φ) =
          (fun φ : ℝ ↦ (R x.1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.I) := by
        ext φ; simp [deriv_circleMap, circleMap]
      have hg_eq : g x = fun φ : ℝ ↦ ((2 * Real.pi * Complex.I)⁻¹ *
          ((R x.1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.I *
            ((P x.1).derivative.eval (circleMap 0 (R x.1) φ) /
              (P x.1).eval (circleMap 0 (R x.1) φ)))).re := by
        ext φ; simp only [g, hderiv_eq]
      rw [hg_eq]
      have h1 : Continuous (fun φ : ℝ ↦
          ((R x.1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * Complex.I)) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
      have h2 : Continuous (fun φ : ℝ ↦ (P x.1).derivative.eval (circleMap 0 (R x.1) φ)) :=
        hder_cont.comp (continuous_const.prodMk continuous_id)
      have h3 : Continuous (fun φ : ℝ ↦ (P x.1).eval (circleMap 0 (R x.1) φ)) :=
        hmap_cont.comp (continuous_const.prodMk continuous_id)
      exact (Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (h1.continuousAt.mul
          (h2.continuousAt.div h3.continuousAt hne_z)))).continuousWithinAt
    · filter_upwards [hU_lower, hR_bound, hU_der] with x hx_low hx_R hx_der
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      have hθ' := Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hθ
      have hθ_icc : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ'.1.le, hθ'.2⟩
      have hnorm_re : ‖g x θ‖ ≤ ‖(2 * Real.pi * Complex.I)⁻¹ *
          (deriv (circleMap 0 (R x.1)) θ *
            ((P x.1).derivative.eval (circleMap 0 (R x.1) θ) /
              (P x.1).eval (circleMap 0 (R x.1) θ)))‖ := Complex.abs_re_le_norm _
      refine hnorm_re.trans ?_
      have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one]
      have hd_norm : ‖deriv (circleMap 0 (R x.1)) θ‖ = R x.1 := by
        rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
          abs_of_pos (hRpos x.1 x.2)]
      rw [norm_mul, norm_mul, norm_div, h2pi_norm, hd_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul hx_R ?_ (div_nonneg (norm_nonneg _) (norm_nonneg _))
        (by linarith [hRpos x₀.1 x₀.2] : 0 ≤ R x₀.1 + 1)
      exact div_le_div₀ hM (hx_der θ hθ_icc) (half_pos hm₀) (hx_low θ hθ_icc).le
    · refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      have hθ' := Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hθ
      have hθ_icc : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ'.1.le, hθ'.2⟩
      have hne_z : (P x₀.1).eval (circleMap 0 (R x₀.1) θ) ≠ 0 :=
        norm_pos_iff.mp (hK_pos θ hθ_icc)
      have hg_eq : (fun x : s ↦ g x θ) = fun x : s ↦ ((2 * Real.pi * Complex.I)⁻¹ *
          ((R x.1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            ((P x.1).derivative.eval (circleMap 0 (R x.1) θ) /
              (P x.1).eval (circleMap 0 (R x.1) θ)))).re := by
        ext x; simp only [g, deriv_circleMap, circleMap, zero_add]
      rw [hg_eq]
      have h1 : Continuous (fun x : s ↦
          ((R x.1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) :=
        ((Complex.continuous_ofReal.comp hR').mul continuous_const).mul continuous_const
      have h2 : Continuous (fun x : s ↦ (P x.1).derivative.eval (circleMap 0 (R x.1) θ)) :=
        hder_cont.comp (continuous_id.prodMk continuous_const)
      have h3 : Continuous (fun x : s ↦ (P x.1).eval (circleMap 0 (R x.1) θ)) :=
        hmap_cont.comp (continuous_id.prodMk continuous_const)
      exact Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (h1.continuousAt.mul
          (h2.continuousAt.div h3.continuousAt hne_z)))
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs.isPreconnected
  intro x hx y hy
  let x' : s := ⟨x, hx⟩
  let y' : s := ⟨y, hy⟩
  have hconst : F x' = F y' := by
    have hclopen : IsClopen {z : s | F z = F x'} := by
      refine ⟨isClosed_singleton.preimage hF_cont, ?_⟩
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hev := (hF_cont.continuousAt (x := z)).eventually
        (Metric.ball_mem_nhds (F z) (by norm_num : (0 : ℝ) < 1 / 2))
      refine Filter.Eventually.mono hev fun w hw ↦ ?_
      have h1 : |F w - F z| < 1 / 2 := by simpa [Real.dist_eq] using hw
      have hzx : F z = F x' := hz
      rw [hzx] at h1
      rw [hF_eq x', hF_eq w] at h1 ⊢
      have hnat : (countRootsInDisk (P w.1) (R w.1) : ℤ) =
          (countRootsInDisk (P x'.1) (R x'.1) : ℤ) := by
        by_contra hne_int
        have hge1 : (1 : ℝ) ≤ |(countRootsInDisk (P w.1) (R w.1) : ℝ) -
            (countRootsInDisk (P x'.1) (R x'.1) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_int)
        linarith
      exact_mod_cast congrArg ((↑) : ℤ → ℝ) hnat
    have heq_univ := hclopen.eq_univ (⟨x', rfl⟩ : Set.Nonempty {z : s | F z = F x'})
    have hy_mem : y' ∈ {z : s | F z = F x'} := by rw [heq_univ]; trivial
    exact hy_mem.symm
  rw [hF_eq x', hF_eq y'] at hconst
  exact_mod_cast hconst

/-- **Polynomial Rouché / Linear Homotopy Theorem on a Circle**: if `P₀, P₁ : ℂ[X]` are linked by
a linear homotopy `t ↦ C (1 - t : ℂ) * P₀ + C (t : ℂ) * P₁` that is nonzero on `‖z‖ = R` for all
`t ∈ [0, 1]`, then `P₀` and `P₁` have the same number of roots in `‖z‖ < R`. -/
theorem countRootsInDisk_homotopy {P₀ P₁ : ℂ[X]} {D : ℕ} (hD₀ : P₀.natDegree ≤ D)
    (hD₁ : P₁.natDegree ≤ D) {R : ℝ} (hR : 0 < R)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = R →
      (Polynomial.C ((1 - t : ℝ) : ℂ) * P₀ + Polynomial.C (t : ℂ) * P₁).eval z ≠ 0) :
    countRootsInDisk P₀ R = countRootsInDisk P₁ R := by
  let P : ℝ → ℂ[X] := fun t ↦ Polynomial.C ((1 - t : ℝ) : ℂ) * P₀ + Polynomial.C (t : ℂ) * P₁
  have hPne : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ 0 := fun t ht h0 ↦ by
    apply hne t ht (R : ℂ) (by simp [abs_of_pos hR])
    have hpt := congrArg (Polynomial.eval (R : ℂ)) h0
    simpa [P] using hpt
  have hdeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).natDegree ≤ D := fun t _ ↦ by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hD₀
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hD₁
  have hcontP : ∀ k, ContinuousOn (fun t : ℝ ↦ (P t).coeff k) (Set.Icc 0 1) := fun k ↦ by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    exact Continuous.continuousOn (by fun_prop)
  have hres := countRootsInDisk_const_of_continuous (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
    hPne hdeg hcontP (fun _ _ ↦ hR) continuousOn_const hne 0 (by simp) 1 (by simp)
  simpa [P] using hres

/-- **Polynomial Rouché Inequality on a Circle**: if `‖(P₁ - P₀).eval z‖ < ‖P₀.eval z‖` on
`‖z‖ = R`, then `countRootsInDisk P₀ R = countRootsInDisk P₁ R`. -/
theorem countRootsInDisk_eq_of_norm_sub_lt {P₀ P₁ : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hlt : ∀ z : ℂ, ‖z‖ = R → ‖(P₁ - P₀).eval z‖ < ‖P₀.eval z‖) :
    countRootsInDisk P₀ R = countRootsInDisk P₁ R := by
  refine countRootsInDisk_homotopy (D := max P₀.natDegree P₁.natDegree) (le_max_left _ _)
    (le_max_right _ _) hR fun t ht z hz ↦ ?_
  have heq : (Polynomial.C ((1 - t : ℝ) : ℂ) * P₀ + Polynomial.C (t : ℂ) * P₁).eval z =
      P₀.eval z + (t : ℂ) * (P₁ - P₀).eval z := by
    simp [Polynomial.eval_sub]; ring
  rw [heq]
  intro h0
  have h1 : ‖P₀.eval z‖ = ‖(t : ℂ) * (P₁ - P₀).eval z‖ := by
    have := eq_neg_of_add_eq_zero_left h0
    rw [this, norm_neg]
  have h2 : ‖(t : ℂ) * (P₁ - P₀).eval z‖ ≤ ‖(P₁ - P₀).eval z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  linarith [hlt z hz]

end Papers.arxiv_2301_13485
