module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Benítez-Babilonia, R. Felipe, L. Rubio,
   "Some results of fixed point of non-expansive mappings on asymmetric spaces",
   arXiv:2305.08856v1, https://arxiv.org/abs/2305.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_08856.AsymmetricNormedSpaces
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 5 (Part 1): Metric Contraction and Shrinkage Fixed Point Theorems

This module formalizes the first part of Section 5 of L. Benítez-Babilonia,
R. Felipe, and L. Rubio, *Some results of fixed point of non-expansive mappings on asymmetric
spaces* (`arXiv:2305.08856v1`), under standard Lean axioms.

## Main results

- `existsUnique_fixedPoint_of_isForwardContraction`: Asymmetric Banach contraction principle for
  $f$-contractions on an $f$-complete asymmetric space where $f$-convergence implies
  $b$-convergence (**Theorem 2**, `main.tex:500–502`).
- `existsUnique_fixedPoint_on_of_isForwardContraction`: Subset-localized version of Theorem 2
  for a self-mapping on a nonempty $f$-complete subset $K \subseteq X$, proved via
  `Metric.restrictQuasiMetric`.
- `existsUnique_fixedPoint_of_iterate_isForwardContraction`: Fixed point theorem for mappings
  whose $k$-th iterate ($k > 0$) is an $f$-contraction (**Corollary 1**, `main.tex:507–516`).
- `existsUnique_fixedPoint_of_isBackwardContraction`: Banach-type fixed point theorem for
  $b$-contractions on a sequentially $f$-compact asymmetric space where $f$-convergence implies
  $b$-convergence (**Theorem 3**, `main.tex:520–559`).
- `existsUnique_fixedPoint_of_isForwardShrinkage`: Edelstein-type fixed point theorem for
  $f$-shrinkage mappings on an $f$-compact asymmetric space where $f$-convergence implies
  $b$-convergence (**Theorem 4**, `main.tex:563–582`).
-/

public section

noncomputable section

open Filter Function Set Topology PaperLib

namespace Papers.arxiv_2305_08856

variable {X : Type*}

/-! ### Private analytic helpers -/

private theorem sum_pow_shift_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (m j : ℕ) :
    (∑ i ∈ Finset.range j, k ^ (m + i)) ≤ k ^ m / (1 - k) := by
  have hsub : 0 < 1 - k := sub_pos.mpr hk1
  have hgeom : ∑ i ∈ Finset.range j, k ^ i = (1 - k ^ j) / (1 - k) := by
    rw [geom_sum_eq (ne_of_lt hk1) j]
    have h1 : k - 1 = -(1 - k) := by ring
    have h2 : k ^ j - 1 = -(1 - k ^ j) := by ring
    rw [h1, h2, neg_div_neg_eq]
  calc ∑ i ∈ Finset.range j, k ^ (m + i)
      = ∑ i ∈ Finset.range j, k ^ m * k ^ i :=
        Finset.sum_congr rfl fun i _ ↦ pow_add k m i
    _ = k ^ m * ∑ i ∈ Finset.range j, k ^ i := (Finset.mul_sum ..).symm
    _ = k ^ m * ((1 - k ^ j) / (1 - k)) := by rw [hgeom]
    _ ≤ k ^ m * (1 / (1 - k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk0 m)
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hk0 j]) hsub.le
    _ = k ^ m / (1 - k) := by rw [mul_one_div]

private theorem tendsto_mul_pow_div_sub {k c : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Tendsto (fun m : ℕ ↦ c * (k ^ m / (1 - k))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ k ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1
  have h1 : Tendsto (fun m : ℕ ↦ c * (k ^ m / (1 - k))) atTop (𝓝 (c * (0 / (1 - k)))) :=
    (h0.div_const (1 - k)).const_mul c
  simpa using h1

private theorem eq_zero_of_le_tendsto_zero {a : ℝ} (ha : 0 ≤ a) {f : ℕ → ℝ}
    (hbound : ∀ n : ℕ, a ≤ f n) (hf : Tendsto f atTop (𝓝 0)) : a = 0 :=
  le_antisymm (ge_of_tendsto hf (Eventually.of_forall hbound)) ha

/-! ### Theorem 2 and Corollary 1 -/

/-- **Theorem 2** (`main.tex:500–502`, asymmetric Banach contraction principle for
$f$-contractions): on a nonempty $f$-complete asymmetric space $(X, d)$ in which $f$-convergence
implies $b$-convergence, every $f$-contraction $T : X \to X$ has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_isForwardContraction [Nonempty X]
    {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] {T : X → X}
    (hcomp : IsForwardComplete d) (hT : IsForwardContraction d T)
    (hfb : ForwardImpBackwardConvergence d) :
    ∃! x : X, T x = x := by
  obtain ⟨k, hk0, hk1, hk⟩ := isForwardContraction_iff.mp hT
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hstep : ∀ m : ℕ, d (x m) (x (m + 1)) ≤ k ^ m * d (x 0) (x 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc d (x (m + 1)) (x (m + 2))
          = d (T (x m)) (T (x (m + 1))) := by
            simp only [x, Function.iterate_succ_apply']
        _ ≤ k * d (x m) (x (m + 1)) := hk (x m) (x (m + 1))
        _ ≤ k * (k ^ m * d (x 0) (x 1)) := mul_le_mul_of_nonneg_left ih hk0
        _ = k ^ (m + 1) * d (x 0) (x 1) := by rw [pow_succ', mul_assoc]
  have hdist : ∀ m j : ℕ, d (x m) (x (m + j)) ≤ d (x 0) (x 1) * (k ^ m / (1 - k)) := by
    intro m j
    have hsum : d (x m) (x (m + j)) ≤ d (x 0) (x 1) * ∑ i ∈ Finset.range j, k ^ (m + i) := by
      induction j with
      | zero =>
        simp [Metric.IsT0QuasiMetric.self d]
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add]
        have htri : d (x m) (x (m + (j + 1))) ≤
            d (x m) (x (m + j)) + d (x (m + j)) (x (m + j + 1)) :=
          Metric.IsT0QuasiMetric.triangle d (x m) (x (m + j)) (x (m + (j + 1)))
        have hlast : d (x (m + j)) (x (m + j + 1)) ≤ d (x 0) (x 1) * k ^ (m + j) := by
          simpa [mul_comm] using hstep (m + j)
        linarith
    exact hsum.trans
      (mul_le_mul_of_nonneg_left (sum_pow_shift_le hk0 hk1 m j)
        (Metric.IsT0QuasiMetric.nonneg d (x 0) (x 1)))
  have hfc : IsForwardCauchy d x := by
    rw [isForwardCauchy_iff]
    intro ε hε
    have htend := tendsto_mul_pow_div_sub (c := d (x 0) (x 1)) hk0 hk1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m n hNm hmn ↦ ?_⟩
    have hlt : d (x 0) (x 1) * (k ^ m / (1 - k)) < ε := by
      have hdist0 := hN m hNm
      rw [Real.dist_eq, sub_zero] at hdist0
      exact (le_abs_self _).trans_lt hdist0
    have hle : d (x m) (x n) ≤ d (x 0) (x 1) * (k ^ m / (1 - k)) := by
      have hnm : m + (n - m) = n := Nat.add_sub_of_le hmn
      simpa only [hnm] using hdist m (n - m)
    exact hle.trans_lt hlt
  obtain ⟨xStar, hxf⟩ := isForwardComplete_iff.mp hcomp x hfc
  have hxb : BackwardConvergesTo d x xStar :=
    forwardImpBackwardConvergence_iff.mp hfb x xStar hxf
  have hxf_tend : Tendsto (fun n ↦ d xStar (x n)) atTop (𝓝 0) :=
    forwardConvergesTo_iff.mp hxf
  have hxb_tend : Tendsto (fun n ↦ d (x n) xStar) atTop (𝓝 0) :=
    backwardConvergesTo_iff.mp hxb
  have hd1 : d xStar (T xStar) = 0 := by
    refine eq_zero_of_le_tendsto_zero (Metric.IsT0QuasiMetric.nonneg d xStar (T xStar))
      (f := fun n ↦ d xStar (x (n + 1)) + k * d (x n) xStar) (fun n ↦ ?_) ?_
    · calc d xStar (T xStar)
          ≤ d xStar (x (n + 1)) + d (x (n + 1)) (T xStar) :=
            Metric.IsT0QuasiMetric.triangle d xStar (x (n + 1)) (T xStar)
        _ = d xStar (x (n + 1)) + d (T (x n)) (T xStar) := by
            simp only [x, Function.iterate_succ_apply']
        _ ≤ d xStar (x (n + 1)) + k * d (x n) xStar :=
            add_le_add_right (hk (x n) xStar) _
    · have hshift : Tendsto (fun n ↦ d xStar (x (n + 1))) atTop (𝓝 0) :=
        hxf_tend.comp (tendsto_add_atTop_nat 1)
      have hmul : Tendsto (fun n ↦ k * d (x n) xStar) atTop (𝓝 (k * 0)) :=
        hxb_tend.const_mul k
      simpa using hshift.add hmul
  have hd2 : d (T xStar) xStar = 0 := by
    refine eq_zero_of_le_tendsto_zero (Metric.IsT0QuasiMetric.nonneg d (T xStar) xStar)
      (f := fun n ↦ k * d xStar (x n) + d (x (n + 1)) xStar) (fun n ↦ ?_) ?_
    · calc d (T xStar) xStar
          ≤ d (T xStar) (x (n + 1)) + d (x (n + 1)) xStar :=
            Metric.IsT0QuasiMetric.triangle d (T xStar) (x (n + 1)) xStar
        _ = d (T xStar) (T (x n)) + d (x (n + 1)) xStar := by
            simp only [x, Function.iterate_succ_apply']
        _ ≤ k * d xStar (x n) + d (x (n + 1)) xStar :=
            add_le_add_left (hk xStar (x n)) _
    · have hmul : Tendsto (fun n ↦ k * d xStar (x n)) atTop (𝓝 (k * 0)) :=
        hxf_tend.const_mul k
      have hshift : Tendsto (fun n ↦ d (x (n + 1)) xStar) atTop (𝓝 0) :=
        hxb_tend.comp (tendsto_add_atTop_nat 1)
      simpa using hmul.add hshift
  have hfix : T xStar = xStar := (Metric.IsT0QuasiMetric.eq_of_eq_zero hd1 hd2).symm
  refine ⟨xStar, hfix, fun y hy ↦ ?_⟩
  have hdyx : d y xStar = 0 := by
    have hle : d y xStar ≤ k * d y xStar := by
      simpa only [hy, hfix] using hk y xStar
    have hnn : 0 ≤ d y xStar := Metric.IsT0QuasiMetric.nonneg d y xStar
    nlinarith
  have hdxy : d xStar y = 0 := by
    have hle : d xStar y ≤ k * d xStar y := by
      simpa only [hy, hfix] using hk xStar y
    have hnn : 0 ≤ d xStar y := Metric.IsT0QuasiMetric.nonneg d xStar y
    nlinarith
  exact Metric.IsT0QuasiMetric.eq_of_eq_zero hdyx hdxy

/-- Subset-localized form of the asymmetric Banach contraction principle: a self-mapping
$T : K \to K$ that is an $f$-contraction on a nonempty $f$-complete subset $K$ of an asymmetric
space $(X, d)$ where $f$-convergence implies $b$-convergence has a unique fixed point in $K$. -/
theorem existsUnique_fixedPoint_on_of_isForwardContraction
    {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] {K : Set X} {T : X → X}
    (hKne : K.Nonempty) (hKcomp : IsForwardCompleteSet d K) (hTK : Set.MapsTo T K K)
    (hT : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, d (T x) (T y) ≤ k * d x y)
    (hfb : ForwardImpBackwardConvergence d) :
    ∃! x : X, x ∈ K ∧ T x = x := by
  have : Nonempty K := hKne.to_subtype
  let T' : K → K := fun x ↦ ⟨T x.1, hTK x.2⟩
  have hcompK : IsForwardComplete (Metric.restrictQuasiMetric d K) :=
    isForwardCompleteSet_iff_restrict.mp hKcomp
  have hTK' : IsForwardContraction (Metric.restrictQuasiMetric d K) T' := by
    obtain ⟨k, hk0, hk1, hk⟩ := hT
    refine isForwardContraction_iff.mpr ⟨k, hk0, hk1, fun x y ↦ ?_⟩
    simpa only [Metric.restrictQuasiMetric_apply, T'] using hk x.1 x.2 y.1 y.2
  have hfbK : ForwardImpBackwardConvergence (Metric.restrictQuasiMetric d K) := by
    rw [forwardImpBackwardConvergence_iff]
    intro u x₀ hu
    have hu' : ForwardConvergesTo d (fun n ↦ (u n).1) x₀.1 := by
      rw [forwardConvergesTo_iff] at hu ⊢
      simpa only [Metric.restrictQuasiMetric_apply] using hu
    have hbu' : BackwardConvergesTo d (fun n ↦ (u n).1) x₀.1 :=
      forwardImpBackwardConvergence_iff.mp hfb (fun n ↦ (u n).1) x₀.1 hu'
    rw [backwardConvergesTo_iff] at hbu' ⊢
    simpa only [Metric.restrictQuasiMetric_apply] using hbu'
  obtain ⟨⟨x, hxK⟩, hxfix, huniq⟩ :=
    existsUnique_fixedPoint_of_isForwardContraction hcompK hTK' hfbK
  refine ⟨x, ⟨hxK, congrArg Subtype.val hxfix⟩, fun y ⟨hyK, hyfix⟩ ↦ ?_⟩
  have hy' : T' ⟨y, hyK⟩ = ⟨y, hyK⟩ := Subtype.ext hyfix
  exact congrArg Subtype.val (huniq ⟨y, hyK⟩ hy')

/-- Iterate $f$-contraction fixed point theorem: on a nonempty $f$-complete asymmetric space
$(X, d)$ in which $f$-convergence implies $b$-convergence, if $T^k$ is an $f$-contraction for
some $k > 0$, then $T$ has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_iterate_isForwardContraction [Nonempty X]
    {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] {T : X → X} {k : ℕ} (hk : 0 < k)
    (hcomp : IsForwardComplete d) (hT : IsForwardContraction d (T^[k]))
    (hfb : ForwardImpBackwardConvergence d) :
    ∃! x : X, T x = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_fixedPoint_of_isForwardContraction hcomp hT hfb
  have hTx₀ : T^[m + 1] (T x₀) = T x₀ := by
    calc T^[m + 1] (T x₀) = T^[m + 2] x₀ := (Function.iterate_succ_apply T (m + 1) x₀).symm
      _ = T (T^[m + 1] x₀) := Function.iterate_succ_apply' T (m + 1) x₀
      _ = T x₀ := by rw [hx₀]
  have hfix : T x₀ = x₀ := huniq (T x₀) hTx₀
  refine ⟨x₀, hfix, fun y hy ↦ ?_⟩
  have hyk : T^[m + 1] y = y := Function.IsFixedPt.iterate hy (m + 1)
  exact huniq y hyk

/-! ### Theorem 3: Banach-type theorem for $b$-contractions -/

/-- **Theorem 3** (`main.tex:520–559`, Banach-type fixed point theorem for $b$-contractions):
on a nonempty sequentially $f$-compact asymmetric space $(X, d)$ in which $f$-convergence implies
$b$-convergence, every $b$-contraction $T : X \to X$ has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_isBackwardContraction [Nonempty X]
    {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] {T : X → X}
    (hcomp : IsSeqForwardCompact d (Set.univ : Set X))
    (hT : IsBackwardContraction d T)
    (hfb : ForwardImpBackwardConvergence d) :
    ∃! x : X, T x = x := by
  obtain ⟨k, hk0, hk1, hk⟩ := isBackwardContraction_iff.mp hT
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := fun n ↦ T^[n] x₀
  let lam : ℝ := max (d (x 1) (x 0)) (d (x 0) (x 1))
  have hlam : 0 ≤ lam :=
    (Metric.IsT0QuasiMetric.nonneg d (x 1) (x 0)).trans (le_max_left _ _)
  have hstep : ∀ m : ℕ, d (x (m + 1)) (x m) ≤ lam * k ^ m ∧
      d (x m) (x (m + 1)) ≤ lam * k ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_one]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    | succ m ih =>
      constructor
      · calc d (x (m + 2)) (x (m + 1))
            = d (T (x (m + 1))) (T (x m)) := by
              simp only [x, Function.iterate_succ_apply']
          _ ≤ k * d (x m) (x (m + 1)) := hk (x (m + 1)) (x m)
          _ ≤ k * (lam * k ^ m) := mul_le_mul_of_nonneg_left ih.2 hk0
          _ = lam * k ^ (m + 1) := by rw [pow_succ']; ring
      · calc d (x (m + 1)) (x (m + 2))
            = d (T (x m)) (T (x (m + 1))) := by
              simp only [x, Function.iterate_succ_apply']
          _ ≤ k * d (x (m + 1)) (x m) := hk (x m) (x (m + 1))
          _ ≤ k * (lam * k ^ m) := mul_le_mul_of_nonneg_left ih.1 hk0
          _ = lam * k ^ (m + 1) := by rw [pow_succ']; ring
  have hdist : ∀ m j : ℕ, d (x (m + j)) (x m) ≤ lam * (k ^ m / (1 - k)) := by
    intro m j
    have hsum : d (x (m + j)) (x m) ≤ lam * ∑ i ∈ Finset.range j, k ^ (m + i) := by
      induction j with
      | zero =>
        simp [Metric.IsT0QuasiMetric.self d]
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add]
        have htri : d (x (m + (j + 1))) (x m) ≤
            d (x (m + j + 1)) (x (m + j)) + d (x (m + j)) (x m) :=
          Metric.IsT0QuasiMetric.triangle d (x (m + (j + 1))) (x (m + j)) (x m)
        have hlast : d (x (m + j + 1)) (x (m + j)) ≤ lam * k ^ (m + j) := (hstep (m + j)).1
        linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left (sum_pow_shift_le hk0 hk1 m j) hlam)
  have hbc : IsBackwardCauchy d x := by
    rw [isBackwardCauchy_iff]
    intro ε hε
    have htend := tendsto_mul_pow_div_sub (c := lam) hk0 hk1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m n hNm hmn ↦ ?_⟩
    have hlt : lam * (k ^ m / (1 - k)) < ε := by
      have hdist0 := hN m hNm
      rw [Real.dist_eq, sub_zero] at hdist0
      exact (le_abs_self _).trans_lt hdist0
    have hle : d (x n) (x m) ≤ lam * (k ^ m / (1 - k)) := by
      have hnm : m + (n - m) = n := Nat.add_sub_of_le hmn
      simpa only [hnm] using hdist m (n - m)
    exact hle.trans_lt hlt
  rw [isSeqForwardCompact_def] at hcomp
  obtain ⟨xStar, _, φ, hφ, hsub⟩ := hcomp x (fun _ ↦ Set.mem_univ _)
  have hxf : ForwardConvergesTo d x xStar :=
    forwardConvergesTo_of_isBackwardCauchy_of_subseq hbc hφ hsub
  have hxb : BackwardConvergesTo d x xStar :=
    forwardImpBackwardConvergence_iff.mp hfb x xStar hxf
  have hxf_tend : Tendsto (fun n ↦ d xStar (x n)) atTop (𝓝 0) :=
    forwardConvergesTo_iff.mp hxf
  have hxb_tend : Tendsto (fun n ↦ d (x n) xStar) atTop (𝓝 0) :=
    backwardConvergesTo_iff.mp hxb
  have hd1 : d xStar (T xStar) = 0 := by
    refine eq_zero_of_le_tendsto_zero (Metric.IsT0QuasiMetric.nonneg d xStar (T xStar))
      (f := fun n ↦ d xStar (x (n + 1)) + k * d xStar (x n)) (fun n ↦ ?_) ?_
    · calc d xStar (T xStar)
          ≤ d xStar (x (n + 1)) + d (x (n + 1)) (T xStar) :=
            Metric.IsT0QuasiMetric.triangle d xStar (x (n + 1)) (T xStar)
        _ = d xStar (x (n + 1)) + d (T (x n)) (T xStar) := by
            simp only [x, Function.iterate_succ_apply']
        _ ≤ d xStar (x (n + 1)) + k * d xStar (x n) :=
            add_le_add_right (hk (x n) xStar) _
    · have hshift : Tendsto (fun n ↦ d xStar (x (n + 1))) atTop (𝓝 0) :=
        hxf_tend.comp (tendsto_add_atTop_nat 1)
      have hmul : Tendsto (fun n ↦ k * d xStar (x n)) atTop (𝓝 (k * 0)) :=
        hxf_tend.const_mul k
      simpa using hshift.add hmul
  have hd2 : d (T xStar) xStar = 0 := by
    refine eq_zero_of_le_tendsto_zero (Metric.IsT0QuasiMetric.nonneg d (T xStar) xStar)
      (f := fun n ↦ k * d (x n) xStar + d (x (n + 1)) xStar) (fun n ↦ ?_) ?_
    · calc d (T xStar) xStar
          ≤ d (T xStar) (x (n + 1)) + d (x (n + 1)) xStar :=
            Metric.IsT0QuasiMetric.triangle d (T xStar) (x (n + 1)) xStar
        _ = d (T xStar) (T (x n)) + d (x (n + 1)) xStar := by
            simp only [x, Function.iterate_succ_apply']
        _ ≤ k * d (x n) xStar + d (x (n + 1)) xStar :=
            add_le_add_left (hk xStar (x n)) _
    · have hmul : Tendsto (fun n ↦ k * d (x n) xStar) atTop (𝓝 (k * 0)) :=
        hxb_tend.const_mul k
      have hshift : Tendsto (fun n ↦ d (x (n + 1)) xStar) atTop (𝓝 0) :=
        hxb_tend.comp (tendsto_add_atTop_nat 1)
      simpa using hmul.add hshift
  have hfix : T xStar = xStar := (Metric.IsT0QuasiMetric.eq_of_eq_zero hd1 hd2).symm
  refine ⟨xStar, hfix, fun y hy ↦ ?_⟩
  have h1 : d y xStar ≤ k * d xStar y := by
    simpa only [hy, hfix] using hk y xStar
  have h2 : d xStar y ≤ k * d y xStar := by
    simpa only [hy, hfix] using hk xStar y
  have hdyx_nn : 0 ≤ d y xStar := Metric.IsT0QuasiMetric.nonneg d y xStar
  have hdxy_nn : 0 ≤ d xStar y := Metric.IsT0QuasiMetric.nonneg d xStar y
  have hdyx : d y xStar = 0 := by
    have hsq : d y xStar ≤ k * (k * d y xStar) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hk0)
    nlinarith
  have hdxy : d xStar y = 0 := by
    have hsq : d xStar y ≤ k * (k * d xStar y) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 hk0)
    nlinarith
  exact Metric.IsT0QuasiMetric.eq_of_eq_zero hdyx hdxy

/-! ### Theorem 4: Edelstein-type theorem for $f$-shrinkage mappings -/

/-- **Theorem 4** (`main.tex:563–582`, Edelstein-type fixed point theorem for $f$-shrinkage
mappings): on a nonempty $f$-compact asymmetric space $(X, d)$ in which $f$-convergence implies
$b$-convergence, every $f$-shrinkage mapping $T : X \to X$ has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_isForwardShrinkage [Nonempty X]
    {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] {T : X → X}
    (hcomp : IsForwardCompact d (Set.univ : Set X))
    (hT : IsForwardShrinkage d T)
    (hfb : ForwardImpBackwardConvergence d) :
    ∃! x : X, T x = x := by
  let g : X → ℝ := fun z ↦ d z (T z)
  have hnonexp : IsForwardNonexpansive d T := hT.isForwardNonexpansive
  have hg : IsForwardContinuous d g := by
    rw [isForwardContinuous_iff_seq]
    intro x x₀ hx
    have hTx : ForwardConvergesTo d (T ∘ x) (T x₀) := by
      rw [forwardConvergesTo_iff_forall_pos] at hx ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hx ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      exact (isForwardNonexpansive_iff.mp hnonexp x₀ (x n)).trans_lt (hN n hn)
    have hxb : BackwardConvergesTo d x x₀ :=
      forwardImpBackwardConvergence_iff.mp hfb x x₀ hx
    have hTxb : BackwardConvergesTo d (T ∘ x) (T x₀) :=
      forwardImpBackwardConvergence_iff.mp hfb (T ∘ x) (T x₀) hTx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := forwardConvergesTo_iff_forall_pos.mp hx (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := forwardConvergesTo_iff_forall_pos.mp hTx (ε / 2) (half_pos hε)
    obtain ⟨N₃, hN₃⟩ := backwardConvergesTo_iff_forall_pos.mp hxb (ε / 2) (half_pos hε)
    obtain ⟨N₄, hN₄⟩ := backwardConvergesTo_iff_forall_pos.mp hTxb (ε / 2) (half_pos hε)
    refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn
    have hn3 : N₃ ≤ n := ((le_max_left N₃ N₄).trans (le_max_right _ _)).trans hn
    have hn4 : N₄ ≤ n := ((le_max_right N₃ N₄).trans (le_max_right _ _)).trans hn
    have h1 : d x₀ (x n) < ε / 2 := hN₁ n hn1
    have h2 : d (T x₀) (T (x n)) < ε / 2 := hN₂ n hn2
    have h3 : d (x n) x₀ < ε / 2 := hN₃ n hn3
    have h4 : d (T (x n)) (T x₀) < ε / 2 := hN₄ n hn4
    have htri1 : d x₀ (T x₀) ≤ d x₀ (x n) + d (x n) (T (x n)) + d (T (x n)) (T x₀) := by
      have ha := Metric.IsT0QuasiMetric.triangle d x₀ (x n) (T x₀)
      have hb := Metric.IsT0QuasiMetric.triangle d (x n) (T (x n)) (T x₀)
      linarith
    have htri2 : d (x n) (T (x n)) ≤ d (x n) x₀ + d x₀ (T x₀) + d (T x₀) (T (x n)) := by
      have ha := Metric.IsT0QuasiMetric.triangle d (x n) x₀ (T (x n))
      have hb := Metric.IsT0QuasiMetric.triangle d x₀ (T x₀) (T (x n))
      linarith
    rw [Function.comp_apply, Real.dist_eq, abs_lt]
    constructor <;> dsimp only [g] <;> linarith
  obtain ⟨_, ⟨x₀, hx₀⟩, hbounds⟩ := exists_eq_sSup_and_sInf_of_isForwardCompact hcomp hg
  have hmin : ∀ z : X, g x₀ ≤ g z := fun z ↦ hx₀.symm ▸ (hbounds z).1
  have hfix : T x₀ = x₀ := by
    by_contra hne
    have hlt : g (T x₀) < g x₀ :=
      isForwardShrinkage_iff.mp hT x₀ (T x₀) (Ne.symm hne)
    exact (hmin (T x₀)).not_gt hlt
  refine ⟨x₀, hfix, fun y hy ↦ ?_⟩
  by_contra hne
  have hlt : d (T y) (T x₀) < d y x₀ := isForwardShrinkage_iff.mp hT y x₀ hne
  rw [hy, hfix] at hlt
  exact lt_irrefl _ hlt

end Papers.arxiv_2305_08856

end
