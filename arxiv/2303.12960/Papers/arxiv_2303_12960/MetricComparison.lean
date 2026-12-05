module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hajłasz, Armin Schikorra, "On the
   Gromov non-embedding theorem", arXiv:2303.12960, https://arxiv.org/abs/2303.12960, DOI:
   https://doi.org/10.1090/proc/17688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12960.Defs

/-!
# Korányi–Euclidean Comparison (eq. (3)) and Radial Retraction

This module formalizes two metric ingredients from Hajłasz–Schikorra (`arXiv:2303.12960`):
* **Equation (3)** (`main.tex:368-375`): on any compact subset `K ⊆ ℍ^n`,
  `C⁻¹ |p - q| ≤ d_K(p, q) ≤ C |p - q|^{1/2}`, so `CRHeisenberg.euclidCoords n` is locally
  Lipschitz and preserves Hölder and little Hölder regularity on compact domains;
* **Radial retraction** (`main.tex:541`): the map `x ↦ x` for `‖x‖ ≤ 1`, `x ↦ x / ‖x‖` for
  `‖x‖ > 1` is `1`-Lipschitz from `ℝ^m` onto `closedBall 0 1`, hence preserves Hölder and little
  Hölder regularity when extending maps from the closed unit ball to all of `ℝ^m`.
-/

public section

noncomputable section

open Metric Set Topology Filter
open scoped NNReal

namespace Papers.arxiv_2303_12960

/-! ### Local Korányi–Euclidean Comparison (eq. (3)) -/

section MetricComparison

/-- Norm identity relating `CRHeisenberg.euclidCoords` to horizontal and vertical components. -/
private theorem euclidCoords_dist_sq {n : ℕ} (p q : CRHeisenberg n) :
    dist (CRHeisenberg.euclidCoords n p) (CRHeisenberg.euclidCoords n q) ^ 2 =
      ‖p.horiz - q.horiz‖ ^ 2 + (p.vert - q.vert) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  rw [← (CRHeisenberg.coordIdxEquiv n).sum_comp]
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type]
  have hunit :
      (∑ x : Unit,
        ‖(CRHeisenberg.euclidCoords n p - CRHeisenberg.euclidCoords n q)
          (CRHeisenberg.coordIdxEquiv n (Sum.inr x))‖ ^ 2) = (p.vert - q.vert) ^ 2 := by
    rw [Fintype.sum_unique]
    simp [CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_vert]
  rw [hunit]
  congr 1
  simp only [PiLp.sub_apply, CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re,
    CRHeisenberg.coords_im, Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.sub_apply, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Identity relating `heisPhase p q` and `p.vert - q.vert` via the complex inner product. -/
private theorem heisPhase_eq_sub_add_inner_im {n : ℕ} (p q : CRHeisenberg n) :
    heisPhase p q =
      (p.vert - q.vert) - 2 * (inner ℂ (p.horiz - q.horiz) q.horiz).im := by
  rw [heisPhase_def, CRHeisenberg.mul_vert, CRHeisenberg.inv_vert, CRHeisenberg.inv_horiz]
  have hself : (inner ℂ q.horiz q.horiz).im = 0 := by
    simpa using inner_self_im (𝕜 := ℂ) q.horiz
  have h1 : (inner ℂ p.horiz (-q.horiz)).im =
      -(inner ℂ (p.horiz - q.horiz) q.horiz).im := by
    rw [inner_neg_right, Complex.neg_im, inner_sub_left, Complex.sub_im, hself, sub_zero]
  rw [h1]; ring

/-- **Equation (3)** (`main.tex:368-375`): on any compact subset `K ⊆ ℍ^n`, there exists `C ≥ 1`
such that `C⁻¹ |p - q| ≤ d_K(p, q) ≤ C |p - q|^{1/2}` for all `p, q ∈ K`. -/
theorem exists_koranyi_euclid_comparison {n : ℕ} {K : Set (CRHeisenberg n)} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, ∀ q ∈ K,
      C⁻¹ * dist (CRHeisenberg.euclidCoords n p) (CRHeisenberg.euclidCoords n q) ≤ dist p q ∧
      dist p q ≤ C * dist (CRHeisenberg.euclidCoords n p) (CRHeisenberg.euclidCoords n q) ^
        (1 / 2 : ℝ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (1 : CRHeisenberg n)
  set M : ℝ := max R 1 with hM_def
  have hM1 : 1 ≤ M := le_max_right R 1
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hhoriz_le (p : CRHeisenberg n) (hp : p ∈ K) : ‖p.horiz‖ ≤ M := by
    have h1 : CRHeisenberg.koranyiNorm p ≤ R := by
      simpa [mem_closedBall, CRHeisenberg.dist_one_right] using hR hp
    exact (CRHeisenberg.norm_horiz_le_koranyiNorm p).trans (h1.trans (le_max_left R 1))
  have hdist_le_2M (p q : CRHeisenberg n) (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ 2 * M := by
    have hp1 : dist p 1 ≤ M := (hR hp).trans (le_max_left R 1)
    have hq1 : dist q 1 ≤ M := (hR hq).trans (le_max_left R 1)
    calc dist p q ≤ dist p 1 + dist 1 q := dist_triangle p 1 q
      _ = dist p 1 + dist q 1 := by rw [dist_comm 1 q]
      _ ≤ M + M := add_le_add hp1 hq1
      _ = 2 * M := by ring
  set C : ℝ := 1 + 4 * M + 4 * M ^ 2 with hC_def
  have hC1 : 1 ≤ C := by rw [hC_def]; nlinarith
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC1, fun p hp q hq ↦ ⟨?_, ?_⟩⟩
  · -- Lower bound: `dist_euclid p q ≤ C * dist p q`.
    rw [inv_mul_le_iff₀ hCpos]
    have hdh : ‖p.horiz - q.horiz‖ ≤ dist p q := by
      rw [CRHeisenberg.dist_def]
      have h := CRHeisenberg.norm_horiz_le_koranyiNorm (p⁻¹ * q)
      rw [CRHeisenberg.mul_horiz, CRHeisenberg.inv_horiz, ← sub_eq_neg_add, norm_sub_rev] at h
      exact h
    have hph : |heisPhase p q| ≤ dist p q ^ 2 := abs_heisPhase_le_dist_sq p q
    have hdiff_vert : |p.vert - q.vert| ≤ dist p q ^ 2 + 2 * M * dist p q := by
      have hphase_eq : p.vert - q.vert =
          heisPhase p q + 2 * (inner ℂ (p.horiz - q.horiz) q.horiz).im := by
        linarith [heisPhase_eq_sub_add_inner_im p q]
      rw [hphase_eq]
      have him : |(inner ℂ (p.horiz - q.horiz) q.horiz).im| ≤ M * dist p q := by
        calc |(inner ℂ (p.horiz - q.horiz) q.horiz).im|
            ≤ ‖inner ℂ (p.horiz - q.horiz) q.horiz‖ := Complex.abs_im_le_norm _
          _ ≤ ‖p.horiz - q.horiz‖ * ‖q.horiz‖ := norm_inner_le_norm _ _
          _ ≤ dist p q * M := mul_le_mul hdh (hhoriz_le q hq) (norm_nonneg _) dist_nonneg
          _ = M * dist p q := mul_comm _ _
      calc |heisPhase p q + 2 * (inner ℂ (p.horiz - q.horiz) q.horiz).im|
          ≤ |heisPhase p q| + |2 * (inner ℂ (p.horiz - q.horiz) q.horiz).im| := abs_add_le _ _
        _ = |heisPhase p q| + 2 * |(inner ℂ (p.horiz - q.horiz) q.horiz).im| := by
            rw [abs_mul, abs_two]
        _ ≤ dist p q ^ 2 + 2 * (M * dist p q) := by gcongr
        _ = dist p q ^ 2 + 2 * M * dist p q := by ring
    have hdv_lin : |p.vert - q.vert| ≤ 4 * M * dist p q := by
      have hd2 := hdist_le_2M p q hp hq
      have hsq : dist p q ^ 2 ≤ 2 * M * dist p q := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hd2 dist_nonneg
      linarith
    have hsq_bound :
        dist (CRHeisenberg.euclidCoords n p) (CRHeisenberg.euclidCoords n q) ^ 2 ≤
          (C * dist p q) ^ 2 := by
      rw [euclidCoords_dist_sq]
      have h1 : ‖p.horiz - q.horiz‖ ^ 2 ≤ dist p q ^ 2 := by gcongr
      have h2 : (p.vert - q.vert) ^ 2 ≤ (4 * M * dist p q) ^ 2 := by
        rw [← sq_abs (p.vert - q.vert)]; gcongr
      have hC_ge : 1 + (4 * M) ^ 2 ≤ C ^ 2 := by rw [hC_def]; nlinarith
      calc ‖p.horiz - q.horiz‖ ^ 2 + (p.vert - q.vert) ^ 2
          ≤ dist p q ^ 2 + (4 * M * dist p q) ^ 2 := add_le_add h1 h2
        _ = (1 + (4 * M) ^ 2) * dist p q ^ 2 := by ring
        _ ≤ C ^ 2 * dist p q ^ 2 := by gcongr
        _ = (C * dist p q) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_bound (mul_nonneg hCpos.le dist_nonneg)
  · -- Upper bound: `dist p q ≤ C * dist_euclid p q ^ (1/2)`.
    set D : ℝ := dist (CRHeisenberg.euclidCoords n p) (CRHeisenberg.euclidCoords n q)
    have hD0 : 0 ≤ D := dist_nonneg
    have hdh_le_D : ‖p.horiz - q.horiz‖ ≤ D := by
      have hsq : ‖p.horiz - q.horiz‖ ^ 2 ≤ D ^ 2 := by
        rw [euclidCoords_dist_sq]; linarith [sq_nonneg (p.vert - q.vert)]
      exact le_of_sq_le_sq hsq hD0
    have hdv_le_D : |p.vert - q.vert| ≤ D := by
      have hsq : |p.vert - q.vert| ^ 2 ≤ D ^ 2 := by
        rw [sq_abs, euclidCoords_dist_sq]; linarith [sq_nonneg ‖p.horiz - q.horiz‖]
      exact le_of_sq_le_sq hsq hD0
    have hD_le_bound : D ≤ 4 * M + 4 * M ^ 2 := by
      have h1 : ‖p.horiz - q.horiz‖ ≤ 2 * M := by
        calc ‖p.horiz - q.horiz‖ ≤ ‖p.horiz‖ + ‖q.horiz‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hhoriz_le p hp) (hhoriz_le q hq)
          _ = 2 * M := by ring
      have hvp : |p.vert| ≤ M ^ 2 := by
        have h1' : CRHeisenberg.koranyiNorm p ≤ M := by
          have : CRHeisenberg.koranyiNorm p ≤ R := by
            simpa [mem_closedBall, CRHeisenberg.dist_one_right] using hR hp
          exact this.trans (le_max_left R 1)
        exact (CRHeisenberg.abs_vert_le_sq_koranyiNorm p).trans
          (pow_le_pow_left₀ (CRHeisenberg.koranyiNorm_nonneg p) h1' 2)
      have hvq : |q.vert| ≤ M ^ 2 := by
        have h1' : CRHeisenberg.koranyiNorm q ≤ M := by
          have : CRHeisenberg.koranyiNorm q ≤ R := by
            simpa [mem_closedBall, CRHeisenberg.dist_one_right] using hR hq
          exact this.trans (le_max_left R 1)
        exact (CRHeisenberg.abs_vert_le_sq_koranyiNorm q).trans
          (pow_le_pow_left₀ (CRHeisenberg.koranyiNorm_nonneg q) h1' 2)
      have h2 : |p.vert - q.vert| ≤ 2 * M ^ 2 := by
        calc |p.vert - q.vert| ≤ |p.vert| + |q.vert| := abs_sub _ _
          _ ≤ M ^ 2 + M ^ 2 := add_le_add hvp hvq
          _ = 2 * M ^ 2 := by ring
      have hsq : D ^ 2 ≤ (4 * M + 4 * M ^ 2) ^ 2 := by
        rw [euclidCoords_dist_sq]
        have h1' : ‖p.horiz - q.horiz‖ ^ 2 ≤ (2 * M) ^ 2 := by gcongr
        have h2' : (p.vert - q.vert) ^ 2 ≤ (2 * M ^ 2) ^ 2 := by
          rw [← sq_abs (p.vert - q.vert)]; gcongr
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hphase_le : |heisPhase p q| ≤ (1 + 2 * M) * D := by
      rw [heisPhase_eq_sub_add_inner_im]
      have him : |(inner ℂ (p.horiz - q.horiz) q.horiz).im| ≤ M * D := by
        calc |(inner ℂ (p.horiz - q.horiz) q.horiz).im|
            ≤ ‖inner ℂ (p.horiz - q.horiz) q.horiz‖ := Complex.abs_im_le_norm _
          _ ≤ ‖p.horiz - q.horiz‖ * ‖q.horiz‖ := norm_inner_le_norm _ _
          _ ≤ D * M := mul_le_mul hdh_le_D (hhoriz_le q hq) (norm_nonneg _) hD0
          _ = M * D := mul_comm _ _
      calc |(p.vert - q.vert) - 2 * (inner ℂ (p.horiz - q.horiz) q.horiz).im|
          ≤ |p.vert - q.vert| + |2 * (inner ℂ (p.horiz - q.horiz) q.horiz).im| := abs_sub _ _
        _ = |p.vert - q.vert| + 2 * |(inner ℂ (p.horiz - q.horiz) q.horiz).im| := by
            rw [abs_mul, abs_two]
        _ ≤ D + 2 * (M * D) := by gcongr
        _ = (1 + 2 * M) * D := by ring
    have hpow4 : dist p q ^ 4 ≤ (C * Real.sqrt D) ^ 4 := by
      rw [dist_comm, CRHeisenberg.dist_def, CRHeisenberg.koranyiNorm_def]
      have harg_nonneg : 0 ≤ ‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2 := by positivity
      have hsq1 : (√(√(‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2))) ^ 4 =
          ‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2 := by
        calc (√(√(‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2))) ^ 4
            = ((√(√(‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2))) ^ 2) ^ 2 := by ring
          _ = (√(‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2)) ^ 2 := by
              rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = ‖(q⁻¹ * p).horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2 := Real.sq_sqrt harg_nonneg
      rw [hsq1, CRHeisenberg.mul_horiz, CRHeisenberg.inv_horiz, ← sub_eq_neg_add]
      have hrhs : (C * Real.sqrt D) ^ 4 = C ^ 4 * D ^ 2 := by
        calc (C * Real.sqrt D) ^ 4 = C ^ 4 * ((Real.sqrt D) ^ 2) ^ 2 := by ring
          _ = C ^ 4 * D ^ 2 := by rw [Real.sq_sqrt hD0]
      rw [hrhs]
      have h1 : ‖p.horiz - q.horiz‖ ^ 4 ≤ D ^ 4 := by gcongr
      have hD4 : D ^ 4 ≤ (4 * M + 4 * M ^ 2) ^ 2 * D ^ 2 := by
        have hDsq : D ^ 2 ≤ (4 * M + 4 * M ^ 2) ^ 2 := by gcongr
        calc D ^ 4 = D ^ 2 * D ^ 2 := by ring
          _ ≤ (4 * M + 4 * M ^ 2) ^ 2 * D ^ 2 := by gcongr
      have h2 : (q⁻¹ * p).vert ^ 2 ≤ (1 + 2 * M) ^ 2 * D ^ 2 := by
        rw [← sq_abs, ← heisPhase_def, ← mul_pow]; gcongr
      have hC4 : (4 * M + 4 * M ^ 2) ^ 2 + (1 + 2 * M) ^ 2 ≤ C ^ 4 := by
        have hC_ge : 4 * M + 4 * M ^ 2 ≤ C := by rw [hC_def]; linarith
        have hC_ge2 : 1 + 2 * M ≤ C := by rw [hC_def]; nlinarith
        have hC2_ge : 2 ≤ C ^ 2 := by rw [hC_def]; nlinarith
        nlinarith [sq_nonneg C]
      calc ‖p.horiz - q.horiz‖ ^ 4 + (q⁻¹ * p).vert ^ 2
          ≤ (4 * M + 4 * M ^ 2) ^ 2 * D ^ 2 + (1 + 2 * M) ^ 2 * D ^ 2 :=
            add_le_add (h1.trans hD4) h2
        _ = ((4 * M + 4 * M ^ 2) ^ 2 + (1 + 2 * M) ^ 2) * D ^ 2 := by ring
        _ ≤ C ^ 4 * D ^ 2 := by gcongr
    have hsqrt : dist p q ≤ C * Real.sqrt D := by
      have hsq : (dist p q ^ 2) ^ 2 ≤ ((C * Real.sqrt D) ^ 2) ^ 2 := by
        have h1 : (dist p q ^ 2) ^ 2 = dist p q ^ 4 := by ring
        have h2 : ((C * Real.sqrt D) ^ 2) ^ 2 = (C * Real.sqrt D) ^ 4 := by ring
        rw [h1, h2]; exact hpow4
      have h2 : dist p q ^ 2 ≤ (C * Real.sqrt D) ^ 2 :=
        le_of_sq_le_sq hsq (sq_nonneg _)
      exact le_of_sq_le_sq h2 (mul_nonneg hCpos.le (Real.sqrt_nonneg D))
    rwa [← Real.sqrt_eq_rpow]

/-- On any compact set `K ⊆ ℍ^n`, `CRHeisenberg.euclidCoords n` is Lipschitz. -/
theorem exists_lipschitzOnWith_euclidCoords {n : ℕ} {K : Set (CRHeisenberg n)}
    (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (CRHeisenberg.euclidCoords n) K := by
  obtain ⟨C, hC1, hC⟩ := exists_koranyi_euclid_comparison hK
  let L : ℝ≥0 := ⟨C, by linarith⟩
  refine ⟨L, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  exact (inv_mul_le_iff₀ (by linarith : (0 : ℝ) < C)).1 (hC p hp q hq).1

/-- If `f : X → ℍ^n` is continuous and `γ`-Hölder on a compact space `X`, then
`euclidCoords n ∘ f` is also `γ`-Hölder. -/
theorem holderWith_euclidCoords_comp_of_compact {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {C γ : ℝ≥0} {f : X → CRHeisenberg n}
    (hf_cont : Continuous f) (hf : HolderWith C γ f) :
    ∃ C' : ℝ≥0, HolderWith C' γ (CRHeisenberg.euclidCoords n ∘ f) := by
  have hK : IsCompact (Set.range f) := isCompact_range hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_euclidCoords hK
  refine ⟨L * C, ?_⟩
  intro x y
  calc edist (CRHeisenberg.euclidCoords n (f x)) (CRHeisenberg.euclidCoords n (f y))
      ≤ L * edist (f x) (f y) := hL (mem_range_self x) (mem_range_self y)
    _ ≤ L * (C * edist x y ^ (γ : ℝ)) := by gcongr; exact hf x y
    _ = ↑(L * C) * edist x y ^ (γ : ℝ) := by push_cast; ring

/-- If `f : X → ℍ^n` is continuous and little `γ`-Hölder on a compact space `X`, then
`euclidCoords n ∘ f` is also little `γ`-Hölder. -/
theorem memLittleHolder_euclidCoords_comp_of_compact {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {γ : ℝ≥0} {f : X → CRHeisenberg n}
    (hf_cont : Continuous f) (hf : TauCeti.MemLittleHolder γ f) :
    TauCeti.MemLittleHolder γ (CRHeisenberg.euclidCoords n ∘ f) := by
  have hK : IsCompact (Set.range f) := isCompact_range hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_euclidCoords hK
  rw [TauCeti.memLittleHolder_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf (ε / ((L : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hlip : dist (CRHeisenberg.euclidCoords n (f x)) (CRHeisenberg.euclidCoords n (f y)) ≤
      (L : ℝ) * dist (f x) (f y) :=
    hL.dist_le_mul _ (mem_range_self x) _ (mem_range_self y)
  have hLratio : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  calc dist (CRHeisenberg.euclidCoords n (f x)) (CRHeisenberg.euclidCoords n (f y))
      ≤ (L : ℝ) * dist (f x) (f y) := hlip
    _ ≤ (L : ℝ) * (ε / ((L : ℝ) + 1) * dist x y ^ (γ : ℝ)) := by
        gcongr; exact hδf x y hxy
    _ = (L : ℝ) / ((L : ℝ) + 1) * (ε * dist x y ^ (γ : ℝ)) := by ring
    _ ≤ ε * dist x y ^ (γ : ℝ) := mul_le_of_le_one_left (by positivity) hLratio

end MetricComparison

/-! ### Radial Retraction onto the Closed Unit Ball (`main.tex:541`) -/

section RadialRetraction

/-- Radial retraction `ℝ^m → closedBall 0 1` sending `x` to `x` if `‖x‖ ≤ 1` and `x / ‖x‖`
if `‖x‖ > 1`. -/
def radialRetract (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  if h : ‖x‖ ≤ 1 then
    ⟨x, by simpa only [mem_closedBall_zero_iff] using h⟩
  else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (by linarith [not_le.1 h])]⟩

/-- `radialRetract m` fixes every point of `closedBall 0 1`. -/
@[simp]
theorem radialRetract_of_mem_closedBall (m : ℕ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialRetract m x.1 = x := by
  have hx : ‖x.1‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using x.2
  simp [radialRetract, hx]

/-- Helper inequality: for `‖x‖ ≤ 1 < ‖y‖`, `‖x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖`. -/
private theorem norm_sub_normalize_le_of_le_one_lt {m : ℕ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 1) (hy : 1 < ‖y‖) :
    ‖x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hy0 : 0 < ‖y‖ := lt_trans zero_lt_one hy
  have hyne : ‖y‖ ≠ 0 := hy0.ne'
  have hsq : ‖x - ‖y‖⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hy0, inv_mul_cancel₀ hyne, one_pow, inner_smul_right]
    have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have h1 : 0 < 1 - ‖y‖⁻¹ := by
      have : ‖y‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy
      linarith
    have h2 : 2 * inner ℝ x y ≤ ‖y‖ * (1 + ‖y‖) := by nlinarith
    have hdiff : 1 - ‖y‖ ^ 2 + 2 * (1 - ‖y‖⁻¹) * inner ℝ x y =
        (1 - ‖y‖⁻¹) * (2 * inner ℝ x y - ‖y‖ * (1 + ‖y‖)) := by
      field_simp [hyne]; ring
    nlinarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Helper inequality: for `1 < ‖x‖` and `1 < ‖y‖`, `‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖`. -/
private theorem norm_normalize_sub_normalize_le {m : ℕ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one hx
  have hy0 : 0 < ‖y‖ := lt_trans zero_lt_one hy
  have hxne : ‖x‖ ≠ 0 := hx0.ne'
  have hyne : ‖y‖ ≠ 0 := hy0.ne'
  have hsq : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hx0, abs_of_pos hy0,
      inv_mul_cancel₀ hxne, inv_mul_cancel₀ hyne, one_pow, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hprod : 1 ≤ ‖x‖ * ‖y‖ := by nlinarith
    have hquot : 2 - 2 * (‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y)) ≥ 0 := by
      have : ‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y) ≤ 1 := by
        rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (mul_pos hx0 hy0), mul_one]
        exact hcs
      linarith
    have hmul : ‖x‖ * ‖y‖ * (2 - 2 * (‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y))) =
        2 * ‖x‖ * ‖y‖ - 2 * inner ℝ x y := by
      field_simp [hxne, hyne]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- The radial retraction `ℝ^m → closedBall 0 1` is `1`-Lipschitz. -/
theorem lipschitzWith_radialRetract (m : ℕ) : LipschitzWith 1 (radialRetract m) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, radialRetract]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact norm_sub_normalize_le_of_le_one_lt hx (not_le.1 hy)
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_sub_normalize_le_of_le_one_lt hy (not_le.1 hx)
  · exact norm_normalize_sub_normalize_le (not_le.1 hx) (not_le.1 hy)

/-- Extending a continuous map on `closedBall 0 1` via `radialRetract` gives a continuous map
on `ℝ^m`. -/
theorem continuous_comp_radialRetract {m : ℕ} {X : Type*} [TopologicalSpace X]
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → X} (hf : Continuous f) :
    Continuous (f ∘ radialRetract m) :=
  hf.comp (lipschitzWith_radialRetract m).continuous

/-- Extending a `γ`-Hölder map on `closedBall 0 1` via `radialRetract` preserves `HolderWith`. -/
theorem holderWith_comp_radialRetract {m : ℕ} {X : Type*} [PseudoMetricSpace X] {C γ : ℝ≥0}
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → X} (hf : HolderWith C γ f) :
    HolderWith C γ (f ∘ radialRetract m) := by
  intro x y
  calc edist (f (radialRetract m x)) (f (radialRetract m y))
      ≤ C * edist (radialRetract m x) (radialRetract m y) ^ (γ : ℝ) := hf _ _
    _ ≤ C * (edist x y) ^ (γ : ℝ) := by
        gcongr
        simpa using (lipschitzWith_radialRetract m) x y

/-- Extending a little `γ`-Hölder map on `closedBall 0 1` via `radialRetract` preserves
`TauCeti.MemLittleHolder`. -/
theorem memLittleHolder_comp_radialRetract {m : ℕ} {X : Type*} [PseudoMetricSpace X] {γ : ℝ≥0}
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → X}
    (hf : TauCeti.MemLittleHolder γ f) :
    TauCeti.MemLittleHolder γ (f ∘ radialRetract m) := by
  rw [TauCeti.memLittleHolder_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hlip : dist (radialRetract m x) (radialRetract m y) ≤ dist x y := by
    simpa using (lipschitzWith_radialRetract m).dist_le_mul x y
  calc dist (f (radialRetract m x)) (f (radialRetract m y))
      ≤ ε * dist (radialRetract m x) (radialRetract m y) ^ (γ : ℝ) :=
        hδf _ _ (hlip.trans_lt hxy)
    _ ≤ ε * dist x y ^ (γ : ℝ) := by gcongr

end RadialRetraction

end Papers.arxiv_2303_12960
