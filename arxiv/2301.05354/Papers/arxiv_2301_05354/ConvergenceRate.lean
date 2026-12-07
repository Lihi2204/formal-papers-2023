module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Yue Liu, Jiaquan Lu, "Maximum
   Likelihood Estimation for Maximal Distribution under Sublinear Expectation",
   arXiv:2301.05354v1, https://arxiv.org/abs/2301.05354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05354.Defs
public import Papers.arxiv_2301_05354.LawOfLargeNumbers

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Remark 2.11 Convergence Rate for Unbounded Sequences with Finite Second Moment

This module removes the boundedness specialization of `lln_convergence_rate_of_bdd` for Remark 2.11
(Eq. (8), `main.tex:272-278`) of Xinpeng Li, Yue Liu, and Jiaquan Lu, *Maximum Likelihood Estimation
for Maximal Distribution under Sublinear Expectation* (`arXiv:2301.05354v1`), establishing the
$O(1/n)$ mean-square convergence rate under the finite second-moment assumption `X 0 ^ 2 ∈ 𝓗` via
truncated quadratic observables, the Section 2 upper-expectation representation (Eq. (2)), credal
representation, and uniform integrability.

## Main results

* `Papers.arxiv_2301_05354.isUniformlyIntegrable_of_sq_mem`: finite second moment `X^2 ∈ 𝓗` implies
  uniform integrability of `X` under `E`.
* `Papers.arxiv_2301_05354.lln_convergence_rate_clamped`: truncated $O(1/n)$ rate for every
  truncation radius `r ≥ 0` without any boundedness assumption on `X`.
* `Papers.arxiv_2301_05354.lln_convergence_rate_upperExp`: `P`-integrability, pointwise $O(1/n)$
  integral bound for every `P ∈ Pset`, and the $O(1/n)$ bound for `upperExpectation` under Eq. (2)
  (without topology, compactness, or boundedness).
* `Papers.arxiv_2301_05354.lln_convergence_rate`: full Remark 2.11 Eq. (8) bound under Eq. (2) and
  `X 0 ^ 2 ∈ 𝓗` (without boundedness).
* `Papers.arxiv_2301_05354.lln_convergence_rate_of_credal`: Eq. (8) corollary under
  `CredalRepresented 𝓗 E ℳ`.
* `Papers.arxiv_2301_05354.lln_convergence_rate_of_ui`: Eq. (8) without measure representation when
  the squared distance observable is uniformly integrable under `E`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_05354

section UnboundedConvergenceRate

private def clampedSqR (R t : ℝ) : ℝ :=
  Max.max (-R) (Min.min R t) ^ 2

private theorem clampedSqR_nonneg (R t : ℝ) : 0 ≤ clampedSqR R t :=
  sq_nonneg _

private theorem clampedSqR_eq_sq {R t : ℝ} (ht : |t| ≤ R) : clampedSqR R t = t ^ 2 := by
  dsimp only [clampedSqR]; have h := abs_le.mp ht; rw [min_eq_right h.2, max_eq_right h.1]

private theorem clampedSqR_eq_min_abs_sq {R t : ℝ} (hR : 0 ≤ R) :
    clampedSqR R t = Min.min R |t| ^ 2 := by
  dsimp only [clampedSqR]
  by_cases h1 : t ≤ -R
  · have hmin : Min.min R t = t := min_eq_right (by linarith)
    have hmax : Max.max (-R) t = -R := max_eq_left h1
    have habs : |t| = -t := abs_of_nonpos (by linarith)
    rw [hmin, hmax, habs, min_eq_left (by linarith)]; ring
  · push Not at h1
    by_cases h2 : R ≤ t
    · have hmin : Min.min R t = R := min_eq_left h2
      have hmax : Max.max (-R) R = R := max_eq_right (by linarith)
      have habs : |t| = t := abs_of_nonneg (hR.trans h2)
      rw [hmin, hmax, habs, min_eq_left h2]
    · push Not at h2
      have hmin : Min.min R t = t := min_eq_right h2.le
      have hmax : Max.max (-R) t = t := max_eq_right h1.le
      have habs : |t| ≤ R := abs_le.mpr ⟨h1.le, h2.le⟩
      rw [hmin, hmax, min_eq_right habs, sq_abs]

private theorem clampedSqR_le_sq {R t : ℝ} (hR : 0 ≤ R) : clampedSqR R t ≤ t ^ 2 := by
  rw [clampedSqR_eq_min_abs_sq hR, ← sq_abs t]
  exact pow_le_pow_left₀ (le_min hR (abs_nonneg t)) (min_le_right R |t|) 2

private theorem clampedSqR_le_sq_radius {R t : ℝ} (hR : 0 ≤ R) : clampedSqR R t ≤ R ^ 2 := by
  rw [clampedSqR_eq_min_abs_sq hR]
  exact pow_le_pow_left₀ (le_min hR (abs_nonneg t)) (min_le_left R |t|) 2

private theorem clampedSqR_mono_radius {R₁ R₂ t : ℝ} (hR₁ : 0 ≤ R₁) (h : R₁ ≤ R₂) :
    clampedSqR R₁ t ≤ clampedSqR R₂ t := by
  rw [clampedSqR_eq_min_abs_sq hR₁, clampedSqR_eq_min_abs_sq (hR₁.trans h)]
  exact pow_le_pow_left₀ (le_min hR₁ (abs_nonneg t)) (min_le_min_right |t| h) 2

private theorem clampedSqR_scale {R t c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) :
    clampedSqR (c * R) (c * t) = c ^ 2 * clampedSqR R t := by
  rw [clampedSqR_eq_min_abs_sq (mul_nonneg hc hR), clampedSqR_eq_min_abs_sq hR,
    abs_mul, abs_of_nonneg hc, ← mul_min_of_nonneg _ _ hc]
  ring

private theorem isBoundedLipFun_clampedSqR {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedLipFun (clampedSqR R) := by
  have hcl : IsBoundedLipFun (fun t : ℝ ↦ Max.max (-R) (Min.min R t)) :=
    isBoundedLipFun_iff.mpr ⟨isLipFun_iff.mpr ⟨1, lipschitzWith_clamp (-R) R⟩, R, fun t ↦
      abs_le.mpr ⟨le_max_left (-R) _, max_le (by linarith) (min_le_left R t)⟩⟩
  have hsq : clampedSqR R = fun t ↦ Max.max (-R) (Min.min R t) * Max.max (-R) (Min.min R t) := by
    ext t; simp [clampedSqR, sq]
  rw [hsq]; exact hcl.mul hcl

private theorem intervalDist_le_abs_sub' {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    intervalDist a b x ≤ |x - y| := by
  rw [intervalDist_apply]
  exact max_le (by linarith [hy.2, le_abs_self (x - y)])
    (max_le (by linarith [hy.1, neg_le_abs (x - y)]) (abs_nonneg (x - y)))

private theorem abs_sub_clamp_eq_intervalDist' {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |x - Max.max a (Min.min b x)| = intervalDist a b x := by
  rw [intervalDist_apply]
  by_cases h1 : x < a
  · rw [min_eq_right (h1.le.trans hab), max_eq_left h1.le, abs_of_neg (by linarith),
      max_eq_left (by linarith : 0 ≤ a - x), max_eq_right (by linarith : x - b ≤ a - x)]; ring
  · push Not at h1
    by_cases h2 : b < x
    · rw [min_eq_left h2.le, max_eq_right hab, abs_of_pos (by linarith),
        max_eq_right (by linarith : a - x ≤ 0), max_eq_left (by linarith : 0 ≤ x - b)]
    · push Not at h2
      rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero,
        max_eq_right (by linarith : a - x ≤ 0), max_eq_right (by linarith : x - b ≤ 0)]

private theorem sum_range_avg_mem' {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗) (n : ℕ) :
    (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ∈ 𝓗 := by
  have heq : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) =
      (n : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Finset.range n, X i ω := by
    ext ω; simp [div_eq_inv_mul]
  rw [heq]; exact 𝓗.smul_mem _ (IsLipClosed.sum_mem _ fun i _ ↦ hX i)

private theorem isLipFun_comp_lip' {E : Type*} [PseudoMetricSpace E]
    {φ : ℝ → ℝ} (hφ : IsLipFun φ) {g : E → ℝ} (hg : IsLipFun g) :
    IsLipFun (fun x ↦ φ (g x)) := by
  obtain ⟨_, hK⟩ := isLipFun_iff.mp hg; exact hφ.comp hK

private theorem one_step_clampedSqR_intervalDist_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X₀ : Ω → ℝ} (hX₀ : X₀ ∈ 𝓗)
    (hX₀_sq : (fun ω ↦ X₀ ω ^ 2) ∈ 𝓗) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (s : ℝ) :
    E (fun ω ↦ clampedSqR r (intervalDist (((k + 1 : ℕ) : ℝ) * lowerExpectation E X₀)
        (((k + 1 : ℕ) : ℝ) * E X₀) (s + X₀ ω))) ≤
      clampedSqR r (intervalDist ((k : ℝ) * lowerExpectation E X₀) ((k : ℝ) * E X₀) s) +
        E (fun ω ↦ X₀ ω ^ 2) := by
  set a : ℝ := lowerExpectation E X₀
  set b : ℝ := E X₀
  have hab : a ≤ b := hE.lowerExpectation_le hX₀
  let f : Ω → ℝ := fun ω ↦
    clampedSqR r (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + X₀ ω))
  have hf_mem : f ∈ 𝓗 :=
    hE.isLipClosed.comp_one hX₀
      (isLipFun_comp_lip' (isBoundedLipFun_clampedSqR hr).isLipFun
        (isLipFun_comp_lip' (intervalDist_isLipFun _ _) ((isLipFun_const s).add isLipFun_id)))
  have hsq_nonneg : 0 ≤ E (fun ω ↦ X₀ ω ^ 2) :=
    hE.nonneg_of_nonneg hX₀_sq fun _ ↦ sq_nonneg _
  have hle_rad : E f ≤ r ^ 2 := hE.le_const hf_mem fun _ ↦ clampedSqR_le_sq_radius hr
  have hle_unclamped : E f ≤ intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 +
      E (fun ω ↦ X₀ ω ^ 2) := by
    obtain ⟨L, hL_mem, hL_eq⟩ :=
      hE.isSublinearExpectation.exists_mem_dominatingExpectations_apply_eq ⟨f, hf_mem⟩
    rw [mem_dominatingExpectations_iff] at hL_mem
    set μ_L : ℝ := L ⟨X₀, hX₀⟩
    have hμ_le : μ_L ≤ b := hL_mem.2 ⟨X₀, hX₀⟩
    have ha_le_μ : a ≤ μ_L := by
      have hneg : L (-⟨X₀, hX₀⟩) ≤ E (-X₀) := hL_mem.2 (-⟨X₀, hX₀⟩)
      rw [map_neg] at hneg
      dsimp only [a]; rw [lowerExpectation_apply]; linarith
    let u : ℝ := Max.max ((k : ℝ) * a) (Min.min ((k : ℝ) * b) s)
    have hkab : (k : ℝ) * a ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)
    have hu_mem : u ∈ Set.Icc ((k : ℝ) * a) ((k : ℝ) * b) :=
      ⟨le_max_left _ _, max_le hkab (min_le_left _ _)⟩
    have hsu : (s - u) ^ 2 = intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 := by
      rw [← sq_abs (s - u), abs_sub_clamp_eq_intervalDist' hkab s]
    have huμ_mem : u + μ_L ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) := by
      push_cast; exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
    let c0 : ℝ := intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 - 2 * (s - u) * μ_L + μ_L ^ 2
    let c1 : ℝ := 2 * (s - u) - 2 * μ_L
    let oneH : 𝓗 := ⟨(1 : Ω → ℝ), hE.isLipClosed.one_mem⟩
    let gH : 𝓗 := c0 • oneH + c1 • ⟨X₀, hX₀⟩ + ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq⟩
    have hle : (⟨f, hf_mem⟩ : 𝓗) ≤ gH := fun ω ↦ by
      have hd_le := intervalDist_le_abs_sub' (x := s + X₀ ω) huμ_mem
      have hsq_le : f ω ≤ ((s + X₀ ω) - (u + μ_L)) ^ 2 := by
        dsimp only [f]
        have h1 := pow_le_pow_left₀ (intervalDist_nonneg _ _ _) hd_le 2
        rw [sq_abs] at h1
        exact (clampedSqR_le_sq hr).trans h1
      have hexp : ((s + X₀ ω) - (u + μ_L)) ^ 2 =
          (s - u) ^ 2 - 2 * (s - u) * μ_L + μ_L ^ 2 + (2 * (s - u) - 2 * μ_L) * X₀ ω +
            X₀ ω ^ 2 := by ring
      rw [hexp, hsu] at hsq_le
      simpa [gH, oneH, c0, c1] using hsq_le
    have hL_le : L ⟨f, hf_mem⟩ ≤ L gH := OrderHomClass.mono L hle
    have hL_gH : L gH = intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 +
        L ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq⟩ - μ_L ^ 2 := by
      simp only [gH, oneH, map_add, map_smul, smul_eq_mul, hL_mem.1, mul_one]
      change c0 + c1 * μ_L + L ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq⟩ = _
      dsimp only [c0, c1]; ring
    have hL_sq : L ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq⟩ ≤ E (fun ω ↦ X₀ ω ^ 2) :=
      hL_mem.2 ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq⟩
    change E f ≤ _
    rw [← hL_eq]
    linarith [sq_nonneg μ_L]
  set d : ℝ := intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s
  have hd_nn : 0 ≤ d := intervalDist_nonneg _ _ _
  rw [clampedSqR_eq_min_abs_sq hr, abs_of_nonneg hd_nn]
  by_cases hdr : d ≤ r
  · rw [min_eq_right hdr]; exact hle_unclamped
  · push Not at hdr
    rw [min_eq_left hdr.le]
    exact hle_rad.trans (le_add_of_nonneg_right hsq_nonneg)

private theorem sum_clampedSqR_intervalDist_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hX0_sq : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗)
    (hiid : IsIIDSeq E X) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    E (fun ω ↦ clampedSqR r (intervalDist ((k : ℝ) * lowerExpectation E (X 0)) ((k : ℝ) * E (X 0))
        (∑ i ∈ Finset.range k, X i ω))) ≤ (k : ℝ) * E (fun ω ↦ X 0 ω ^ 2) := by
  set a : ℝ := lowerExpectation E (X 0)
  set b : ℝ := E (X 0)
  obtain ⟨hind_seq, hid_seq⟩ := isIIDSeq_iff.mp hiid
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty]
    have h0 : clampedSqR r (intervalDist 0 0 0) = 0 := by
      simp [intervalDist_apply, clampedSqR, hr]
    simp only [h0, hE.map_const 0, le_refl]
  | succ m ih =>
    cases m with
    | zero =>
      have h1 := one_step_clampedSqR_intervalDist_le hE (hX 0) hX0_sq hr 0 0
      change E (fun ω ↦ clampedSqR r (intervalDist ((1 : ℕ) * a) ((1 : ℕ) * b) (0 + X 0 ω))) ≤
        clampedSqR r (intervalDist ((0 : ℕ) * a) ((0 : ℕ) * b) 0) +
          E (fun ω ↦ X 0 ω ^ 2) at h1
      have h0 : clampedSqR r (intervalDist ((0 : ℕ) * a) ((0 : ℕ) * b) 0) = 0 := by
        simp [intervalDist_apply, clampedSqR, hr]
      simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul, zero_add,
        h0] using h1
    | succ j =>
      set k : ℕ := j + 1
      have hk : 1 ≤ k := Nat.succ_pos j
      have hfst : LipschitzWith 1 (Prod.fst : (Fin k → ℝ) × (Fin 1 → ℝ) → Fin k → ℝ) :=
        LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]
      have hsnd : LipschitzWith 1 (Prod.snd : (Fin k → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ) :=
        LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]
      let ψ : (Fin k → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦
        clampedSqR r (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b)
          ((∑ i : Fin k, p.1 i) + p.2 0))
      have hψ_lip : IsLipFun ψ :=
        isLipFun_comp_lip' (isBoundedLipFun_clampedSqR hr).isLipFun
          (isLipFun_comp_lip' (intervalDist_isLipFun _ _)
            ((isLipFun_sum Finset.univ fun i _ ↦
              isLipFun_iff.mpr ⟨_, (LipschitzWith.eval i).comp hfst⟩).add
              (isLipFun_iff.mpr ⟨_, (LipschitzWith.eval 0).comp hsnd⟩)))
      have hLHS_eq : (fun ω ↦ clampedSqR r (intervalDist (((k + 1 : ℕ) : ℝ) * a)
            (((k + 1 : ℕ) : ℝ) * b) (∑ i ∈ Finset.range (k + 1), X i ω))) =
          fun ω ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω) := by
        ext ω
        have hsum : ∑ i ∈ Finset.range (k + 1), X i ω = (∑ i : Fin k, X i.1 ω) + X k ω := by
          rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
        dsimp only [ψ]; rw [← hsum]
      rw [hLHS_eq, isIndependentVec_iff.mp (isIndependentSeq_iff.mp hind_seq k hk) ψ hψ_lip]
      have hinner_mem : (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω'))) ∈ 𝓗 :=
        isLipClosed_iff.mp hE.isLipClosed k (fun i : Fin k ↦ X i.1)
          (fun x ↦ E (fun ω' ↦ ψ (x, fun _ ↦ X k ω')))
          (fun i ↦ hX i.1) (isLipFun_inner_slice hE (fun _ ↦ hX k) hψ_lip)
      have hprev_mem : (fun ω ↦ clampedSqR r (intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
            (∑ i ∈ Finset.range k, X i ω))) ∈ 𝓗 :=
        hE.isLipClosed.comp_one (IsLipClosed.sum_mem _ fun i _ ↦ hX i)
          (isLipFun_comp_lip' (isBoundedLipFun_clampedSqR hr).isLipFun (intervalDist_isLipFun _ _))
      have hpt : ∀ ω, E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')) ≤
          clampedSqR r (intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
            (∑ i ∈ Finset.range k, X i ω)) + E (fun ω' ↦ X 0 ω' ^ 2) := fun ω ↦ by
        set s : ℝ := ∑ i ∈ Finset.range k, X i ω
        have hs_eq : (∑ i : Fin k, X i.1 ω) = s := Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) k
        have hslice_lip : IsLipFun (fun y : ℝ ↦
            clampedSqR r (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + y))) :=
          isLipFun_comp_lip' (isBoundedLipFun_clampedSqR hr).isLipFun
            (isLipFun_comp_lip' (intervalDist_isLipFun _ _) ((isLipFun_const s).add isLipFun_id))
        have hrew1 : (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')) =
            fun ω' ↦ clampedSqR r
              (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + X k ω')) := by
          ext ω'; dsimp only [ψ]; rw [hs_eq]
        rw [hrew1, identicallyDistributed_iff.mp (hid_seq k) _ hslice_lip]
        exact one_step_clampedSqR_intervalDist_le hE (hX 0) hX0_sq hr k s
      have hmono := hE.mono hinner_mem
        (𝓗.add_mem hprev_mem (hE.isLipClosed.const_mem (E (fun ω' ↦ X 0 ω' ^ 2)))) hpt
      change _ ≤ E (fun ω ↦ clampedSqR r (intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
          (∑ i ∈ Finset.range k, X i ω)) + E (fun ω' ↦ X 0 ω' ^ 2)) at hmono
      rw [hE.map_add_const hprev_mem] at hmono
      calc E (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')))
          ≤ E (fun ω ↦ clampedSqR r (intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
              (∑ i ∈ Finset.range k, X i ω))) + E (fun ω' ↦ X 0 ω' ^ 2) := hmono
        _ ≤ (k : ℝ) * E (fun ω ↦ X 0 ω ^ 2) + E (fun ω ↦ X 0 ω ^ 2) := add_le_add ih le_rfl
        _ = ((k + 1 : ℕ) : ℝ) * E (fun ω ↦ X 0 ω ^ 2) := by push_cast; ring

/-- Finite second moment `X^2 ∈ 𝓗` implies uniform integrability of `X` under `E`
(connecting Remark 2.11's `E[X_1^2] < ∞` directly to Theorem 2.10's hypothesis
`lim_{λ → ∞} E[(|X_1| - λ)^+] = 0`, `main.tex:272-274`). -/
theorem isUniformlyIntegrable_of_sq_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ}
    (hX : X ∈ 𝓗) (hX_sq : (fun ω ↦ X ω ^ 2) ∈ 𝓗) :
    IsUniformlyIntegrable E X := by
  rw [isUniformlyIntegrable_iff]
  have hlim_hi : Tendsto (fun lam : ℝ ↦ lam⁻¹ * E (fun ω ↦ X ω ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (E (fun ω ↦ X ω ^ 2))
  refine squeeze_zero' ?_ ?_ hlim_hi
  · filter_upwards with lam
    have htail_mem : (fun ω ↦ Max.max (|X ω| - lam) 0) ∈ 𝓗 :=
      hE.isLipClosed.posPart_mem
        (𝓗.sub_mem (hE.isLipClosed.abs_mem hX) (hE.isLipClosed.const_mem lam))
    exact hE.nonneg_of_nonneg htail_mem fun ω ↦ le_max_right _ _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have htail_mem : (fun ω ↦ Max.max (|X ω| - lam) 0) ∈ 𝓗 :=
      hE.isLipClosed.posPart_mem
        (𝓗.sub_mem (hE.isLipClosed.abs_mem hX) (hE.isLipClosed.const_mem lam))
    have hpt : ∀ ω, Max.max (|X ω| - lam) 0 ≤ lam⁻¹ * X ω ^ 2 := fun ω ↦ by
      refine max_le ?_ (mul_nonneg (inv_nonneg.mpr hlam.le) (sq_nonneg _))
      by_cases h : |X ω| ≤ lam
      · exact (sub_nonpos.mpr h).trans (mul_nonneg (inv_nonneg.mpr hlam.le) (sq_nonneg _))
      · push Not at h
        have h1 : lam * (|X ω| - lam) ≤ X ω ^ 2 := by
          rw [← sq_abs (X ω)]
          nlinarith [abs_nonneg (X ω)]
        calc |X ω| - lam = lam⁻¹ * (lam * (|X ω| - lam)) := by field_simp [hlam.ne']
          _ ≤ lam⁻¹ * X ω ^ 2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    have hmono := hE.mono htail_mem (𝓗.smul_mem lam⁻¹ hX_sq) hpt
    have hsmul : E (lam⁻¹ • fun ω ↦ X ω ^ 2) = lam⁻¹ * E (fun ω ↦ X ω ^ 2) :=
      hE.map_smul_of_nonneg (inv_nonneg.mpr hlam.le) hX_sq
    exact hmono.trans_eq hsmul

/-- Truncated $O(1/n)$ convergence rate for Remark 2.11: for any i.i.d. sequence `X` with
`X 0 ^ 2 ∈ 𝓗` (without boundedness) and every truncation radius `r ≥ 0`,
`|E[min(d_{[μ_lo, μ_hi]}((∑_{i < n} X_i) / n), r)^2]| ≤ E[X_0^2] / n`. -/
theorem lln_convergence_rate_clamped {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hX0_sq : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗)
    (hiid : IsIIDSeq E X) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    |E (fun ω ↦ Max.max (-r) (Min.min r (intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)))) ^ 2)| ≤
      E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
  set a : ℝ := lowerExpectation E (X 0)
  set b : ℝ := E (X 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcl_mem : (fun ω ↦ clampedSqR r
        (intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)))) ∈ 𝓗 :=
    hE.isLipClosed.comp_one (sum_range_avg_mem' hX n)
      (isLipFun_comp_lip' (isBoundedLipFun_clampedSqR hr).isLipFun (intervalDist_isLipFun a b))
  have hcl_nn : 0 ≤ E (fun ω ↦ clampedSqR r
        (intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)))) :=
    hE.nonneg_of_nonneg hcl_mem fun _ ↦ clampedSqR_nonneg _ _
  have hscale :
      (fun ω ↦ clampedSqR r (intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)))) =
      fun ω ↦ (1 / ((n : ℝ) ^ 2)) * clampedSqR ((n : ℝ) * r)
        (intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω)) := by
    ext ω
    have h1 : intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω) =
        (n : ℝ) * intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) := by
      rw [← intervalDist_scale hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    rw [h1, clampedSqR_scale hr hn_pos.le]; field_simp [hn_pos.ne']
  have hsum_mem : (fun ω ↦ clampedSqR ((n : ℝ) * r)
        (intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω))) ∈ 𝓗 :=
    hE.isLipClosed.comp_one (IsLipClosed.sum_mem _ fun i _ ↦ hX i)
      (isLipFun_comp_lip' (isBoundedLipFun_clampedSqR (mul_nonneg hn_pos.le hr)).isLipFun
        (intervalDist_isLipFun _ _))
  change |E (fun ω ↦ clampedSqR r
      (intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))))| ≤ _
  rw [abs_of_nonneg hcl_nn, hscale, hE.map_smul_of_nonneg (by positivity) hsum_mem]
  have hbound := sum_clampedSqR_intervalDist_le hE hX hX0_sq hiid (mul_nonneg hn_pos.le hr) n
  calc (1 / (n : ℝ) ^ 2) * E (fun ω ↦ clampedSqR ((n : ℝ) * r)
          (intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω)))
      ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) * E (fun ω ↦ X 0 ω ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne']

/-- **Remark 2.11 (Eq. (8), upper-expectation form without boundedness)**: for any i.i.d.
sequence `X` on a sublinear expectation space `(Ω, 𝓗, E)` admitting an upper-expectation
representation `E[f] = sup_{P ∈ Pset} E_P[f]` (Eq. (2), `main.tex:180-183`) with `X 0 ^ 2 ∈ 𝓗`
(without any boundedness, topology, or compactness hypothesis), the squared distance
`d_{[μ_lo, μ_hi]}((∑_{i < n} X_i) / n)^2` is `P`-integrable with integral `≤ E[X_0^2] / n` for
every `P ∈ Pset`, and its upper expectation satisfies the sharp $O(1/n)$ bound
`|upperExpectation Pset (d_{[μ_lo, μ_hi]}(S_n / n)^2)| ≤ E[X_0^2] / n`. -/
theorem lln_convergence_rate_upperExp {Ω : Type*} [MeasurableSpace Ω]
    {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ} {Pset : Set (Measure Ω)}
    (hE : SublinearExpSpace 𝓗 E) (hPset_ne : Pset.Nonempty)
    (hPset_prob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hrep : ∀ f ∈ 𝓗, (∀ P ∈ Pset, Integrable f P) ∧ E f = upperExpectation Pset f)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗) (hX0_sq : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗)
    (hiid : IsIIDSeq E X) {n : ℕ} (hn : 1 ≤ n) :
    (∀ P ∈ Pset,
      Integrable (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) P ∧
      ∫ ω, intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2 ∂P ≤
        E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ)) ∧
    |upperExpectation Pset
        (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
          ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2)| ≤
      E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
  set a : ℝ := lowerExpectation E (X 0)
  set b : ℝ := E (X 0)
  set d : Ω → ℝ := fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
  let f : ℕ → Ω → ℝ := fun k ω ↦ clampedSqR (k : ℝ) (d ω)
  have hf_mem : ∀ k : ℕ, f k ∈ 𝓗 := fun k ↦
    hE.isLipClosed.comp_one (sum_range_avg_mem' hX n)
      (isLipFun_comp_lip' (isBoundedLipFun_clampedSqR (Nat.cast_nonneg k)).isLipFun
        (intervalDist_isLipFun a b))
  have hf_le : ∀ k : ℕ, E (f k) ≤ E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := fun k ↦
    (le_abs_self _).trans (lln_convergence_rate_clamped hE hX hX0_sq hiid hn (Nat.cast_nonneg k))
  have hf_lim : ∀ ω : Ω, Tendsto (fun k : ℕ ↦ f k ω) atTop (𝓝 (d ω ^ 2)) := fun ω ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|d ω|⌉₊) fun k hk ↦ ?_
    exact clampedSqR_eq_sq (Nat.le_of_ceil_le hk)
  have hP_int : ∀ P ∈ Pset, Integrable (fun ω ↦ d ω ^ 2) P ∧
      ∫ ω, d ω ^ 2 ∂P ≤ E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
    intro P hP
    have : IsProbabilityMeasure P := hPset_prob P hP
    have hf_int : ∀ k : ℕ, Integrable (f k) P := fun k ↦ (hrep (f k) (hf_mem k)).1 P hP
    have hd2_aesm : AEStronglyMeasurable (fun ω ↦ d ω ^ 2) P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hf_int k).aestronglyMeasurable)
        (ae_of_all _ hf_lim)
    have hmono : ∀ᵐ ω ∂P, Monotone (fun k : ℕ ↦ ENNReal.ofReal (f k ω)) :=
      ae_of_all _ fun ω k₁ k₂ hk ↦
        ENNReal.ofReal_le_ofReal (clampedSqR_mono_radius (Nat.cast_nonneg k₁) (Nat.cast_le.mpr hk))
    have hlim_enn : Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (d ω ^ 2) ∂P)) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun k ↦ ((hf_int k).aestronglyMeasurable.aemeasurable).ennreal_ofReal)
        hmono
        (ae_of_all _ fun ω ↦ ENNReal.tendsto_ofReal (hf_lim ω))
    have hbound_k : ∀ k : ℕ,
        ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≤
          ENNReal.ofReal (E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ)) := fun k ↦ by
      have hint_eq : ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P = ENNReal.ofReal (∫ ω, f k ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hf_int k)
          (ae_of_all _ fun ω ↦ clampedSqR_nonneg _ _)).symm
      rw [hint_eq]
      have hbdd' : BddAbove ((fun μ : Measure Ω ↦ ∫ ω, f k ω ∂μ) '' Pset) := by
        refine ⟨(k : ℝ) ^ 2, ?_⟩
        rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := hPset_prob Q hQ
        have h1 : ∫ ω, f k ω ∂Q ≤ ∫ _ω, (k : ℝ) ^ 2 ∂Q :=
          integral_mono ((hrep (f k) (hf_mem k)).1 Q hQ) (integrable_const _) fun ω ↦
            clampedSqR_le_sq_radius (Nat.cast_nonneg k)
        simpa using h1
      have hP_le_E : ∫ ω, f k ω ∂P ≤ E (f k) := by
        rw [(hrep (f k) (hf_mem k)).2, upperExpectation_apply]
        exact le_csSup hbdd' ⟨P, hP, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hP_le_E.trans (hf_le k))
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (d ω ^ 2) ∂P ≤
        ENNReal.ofReal (E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ)) :=
      le_of_tendsto hlim_enn (Eventually.of_forall hbound_k)
    have hfin : HasFiniteIntegral (fun ω ↦ d ω ^ 2) P := by
      rw [hasFiniteIntegral_iff_norm]
      have hnorm : (fun ω ↦ ENNReal.ofReal ‖d ω ^ 2‖) = fun ω ↦ ENNReal.ofReal (d ω ^ 2) := by
        ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnorm]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hd2_int : Integrable (fun ω ↦ d ω ^ 2) P := ⟨hd2_aesm, hfin⟩
    refine ⟨hd2_int, ?_⟩
    have hint_eq : ENNReal.ofReal (∫ ω, d ω ^ 2 ∂P) = ∫⁻ ω, ENNReal.ofReal (d ω ^ 2) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hd2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hsq_nn : 0 ≤ E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) :=
      div_nonneg (hE.nonneg_of_nonneg hX0_sq fun _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
    rw [← ENNReal.ofReal_le_ofReal_iff hsq_nn, hint_eq]
    exact hlint_le
  refine ⟨hP_int, ?_⟩
  rw [upperExpectation_apply]
  obtain ⟨P₀, hP₀⟩ := hPset_ne
  have hne : ((fun μ : Measure Ω ↦ ∫ ω, d ω ^ 2 ∂μ) '' Pset).Nonempty := ⟨_, ⟨P₀, hP₀, rfl⟩⟩
  have hbdd : BddAbove ((fun μ : Measure Ω ↦ ∫ ω, d ω ^ 2 ∂μ) '' Pset) := by
    refine ⟨E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (hP_int P hP).2
  have hnonneg : 0 ≤ sSup ((fun μ : Measure Ω ↦ ∫ ω, d ω ^ 2 ∂μ) '' Pset) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_csSup hbdd ⟨P₀, hP₀, rfl⟩)
  rw [abs_of_nonneg hnonneg]
  refine csSup_le hne ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (hP_int P hP).2

/-- **Remark 2.11 (Eq. (8))**: for any i.i.d. sequence `X` on a sublinear expectation space
`(Ω, 𝓗, E)` admitting an upper-expectation representation `E[f] = sup_{P ∈ Pset} E_P[f]` (Eq. (2),
`main.tex:180-183`) with `X 0 ^ 2 ∈ 𝓗` and `d_{[μ_lo, μ_hi]}(S_n / n)^2 ∈ 𝓗` (without any
boundedness, topology, or compactness hypothesis),
`|E[d_{[μ_lo, μ_hi]}((∑_{i < n} X_i) / n)^2]| ≤ E[X_0^2] / n` for all `n ≥ 1`. -/
theorem lln_convergence_rate {Ω : Type*} [MeasurableSpace Ω]
    {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ} {Pset : Set (Measure Ω)}
    (hE : SublinearExpSpace 𝓗 E) (hPset_ne : Pset.Nonempty)
    (hPset_prob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hrep : ∀ f ∈ 𝓗, (∀ P ∈ Pset, Integrable f P) ∧ E f = upperExpectation Pset f)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗) (hX0_sq : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗)
    (hiid : IsIIDSeq E X) {n : ℕ} (hn : 1 ≤ n)
    (hd_mem : (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) ∈ 𝓗) :
    |E (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2)| ≤
      E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
  rw [(hrep _ hd_mem).2]
  exact (lln_convergence_rate_upperExp hE hPset_ne hPset_prob hrep hX hX0_sq hiid hn).2

/-- **Remark 2.11 (Eq. (8), credal-representation corollary)**: specialization of
`lln_convergence_rate` to a `CredalRepresented` sublinear expectation space `(Ω, 𝓗, E)` with
`X 0 ^ 2 ∈ 𝓗` and `d_{[μ_lo, μ_hi]}(S_n / n)^2 ∈ 𝓗` (without boundedness). -/
theorem lln_convergence_rate_of_credal {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} (hE : SublinearExpSpace 𝓗 E)
    (hrep : CredalRepresented 𝓗 E ℳ) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hX0_sq : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗)
    (hiid : IsIIDSeq E X) {n : ℕ} (hn : 1 ≤ n)
    (hd_mem : (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) ∈ 𝓗) :
    |E (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2)| ≤
      E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
  rw [credalRepresented_def] at hrep
  obtain ⟨hℳ_ne, _, hrep_eq⟩ := hrep
  refine lln_convergence_rate (Pset := ProbabilityMeasure.toMeasure '' ℳ)
    hE (hℳ_ne.image _) ?_ ?_ hX hX0_sq hiid hn hd_mem
  · rintro _ ⟨P, _, rfl⟩; exact P.prop
  · intro f hf
    refine ⟨?_, (hrep_eq f hf).2.2⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (hrep_eq f hf).1 P hP

/-- **Remark 2.11 (Eq. (8), uniform-integrability form)**: without measure representation or
boundedness, if `X 0 ^ 2 ∈ 𝓗` and `d_{[μ_lo, μ_hi]}(S_n / n)^2 ∈ 𝓗` is uniformly integrable under
`E`, then `|E[d_{[μ_lo, μ_hi]}(S_n / n)^2]| ≤ E[X_0^2] / n` for all `n ≥ 1`. -/
theorem lln_convergence_rate_of_ui {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hX0_sq : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗)
    (hiid : IsIIDSeq E X) {n : ℕ} (hn : 1 ≤ n)
    (hd_mem : (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) ∈ 𝓗)
    (hui_sq : IsUniformlyIntegrable E (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2)) :
    |E (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2)| ≤
      E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
  set a : ℝ := lowerExpectation E (X 0)
  set b : ℝ := E (X 0)
  set d : Ω → ℝ := fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
  set f : Ω → ℝ := fun ω ↦ d ω ^ 2
  have hnonneg : 0 ≤ E f := hE.nonneg_of_nonneg hd_mem fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg hnonneg]
  have hsq_atTop : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hlim_rhs : Tendsto (fun r : ℝ ↦ E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) +
      E (fun ω ↦ Max.max (|f ω| - r ^ 2) 0)) atTop (𝓝 (E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ))) := by
    have h := (tendsto_const_nhds (x := E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ))).add
      ((isUniformlyIntegrable_iff.mp hui_sq).comp hsq_atTop)
    rwa [add_zero] at h
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hcl_mem : (fun ω ↦ clampedSqR r (d ω)) ∈ 𝓗 :=
    hE.isLipClosed.comp_one (sum_range_avg_mem' hX n)
      (isLipFun_comp_lip' (isBoundedLipFun_clampedSqR hr).isLipFun (intervalDist_isLipFun a b))
  have htail_mem : (fun ω ↦ Max.max (|f ω| - r ^ 2) 0) ∈ 𝓗 :=
    hE.isLipClosed.posPart_mem
      (𝓗.sub_mem (hE.isLipClosed.abs_mem hd_mem) (hE.isLipClosed.const_mem (r ^ 2)))
  have hpt : ∀ ω, f ω ≤ clampedSqR r (d ω) + Max.max (|f ω| - r ^ 2) 0 := fun ω ↦ by
    have hd_nn : 0 ≤ d ω := intervalDist_nonneg _ _ _
    rw [clampedSqR_eq_min_abs_sq hr, abs_of_nonneg hd_nn]
    by_cases hdr : d ω ≤ r
    · rw [min_eq_right hdr]
      linarith [le_max_right (|f ω| - r ^ 2) 0]
    · push Not at hdr
      rw [min_eq_left hdr.le]
      have h1 : f ω - r ^ 2 ≤ Max.max (|f ω| - r ^ 2) 0 :=
        (sub_le_sub_right (le_abs_self (f ω)) _).trans (le_max_left _ _)
      linarith
  have hmono : E f ≤ E (fun ω ↦ clampedSqR r (d ω) + Max.max (|f ω| - r ^ 2) 0) :=
    hE.mono hd_mem (𝓗.add_mem hcl_mem htail_mem) hpt
  have hadd := hE.map_add_le hcl_mem htail_mem
  have hcl_le : E (fun ω ↦ clampedSqR r (d ω)) ≤ E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) :=
    (le_abs_self _).trans (lln_convergence_rate_clamped hE hX hX0_sq hiid hn hr)
  linarith

/-- Non-vacuity witness showing that `lln_convergence_rate` and `lln_convergence_rate_upperExp`
genuinely apply to unbounded $L^2$ i.i.d. sequences (specifically i.i.d. standard Gaussian
coordinates on `ℕ → ℝ`, satisfying `∀ M, ∃ ω, M < |X 0 ω|` and `E[X 0 ^ 2] = 1 > 0`). -/
private theorem lln_convergence_rate_unbounded_witness :
    ∃ (𝓗 : Submodule ℝ ((ℕ → ℝ) → ℝ)) (E : ((ℕ → ℝ) → ℝ) → ℝ)
      (Pset : Set (Measure (ℕ → ℝ))) (X : ℕ → (ℕ → ℝ) → ℝ),
      SublinearExpSpace 𝓗 E ∧ Pset.Nonempty ∧ (∀ P ∈ Pset, IsProbabilityMeasure P) ∧
      (∀ f ∈ 𝓗, (∀ P ∈ Pset, Integrable f P) ∧ E f = upperExpectation Pset f) ∧
      (∀ i, X i ∈ 𝓗) ∧ ((fun ω ↦ X 0 ω ^ 2) ∈ 𝓗) ∧ IsIIDSeq E X ∧
      (∀ M : ℝ, ∃ ω, M < |X 0 ω|) ∧ 0 < E (fun ω ↦ X 0 ω ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
          ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) ∈ 𝓗) := by
  let P₀ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P₀)
  let 𝓗 : Submodule ℝ ((ℕ → ℝ) → ℝ) :=
    { carrier := {f | Integrable f P}
      add_mem' := fun hf hg ↦ hf.add hg
      zero_mem' := integrable_zero _ _ P
      smul_mem' := fun c _ hf ↦ hf.smul c }
  let E : ((ℕ → ℝ) → ℝ) → ℝ := fun f ↦ ∫ ω, f ω ∂P
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hlip_closed : IsLipClosed 𝓗 := by
    rw [isLipClosed_iff]
    intro m Y φ hY hφ
    obtain ⟨K, hK⟩ := isLipFun_iff.mp hφ
    have hmeas : AEStronglyMeasurable (fun ω ↦ φ (fun i ↦ Y i ω)) P :=
      hK.continuous.comp_aestronglyMeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ (hY i).aemeasurable).aestronglyMeasurable
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin m, |Y i ω|) P := by
      classical
      have hgen : ∀ s : Finset (Fin m), Integrable (fun ω ↦ ∑ i ∈ s, |Y i ω|) P := by
        intro s
        refine Finset.induction_on s (by simp) ?_
        intro a s ha ih
        have heq : (fun ω ↦ ∑ i ∈ insert a s, |Y i ω|) =
            fun ω ↦ |Y a ω| + ∑ i ∈ s, |Y i ω| := by
          ext ω; exact Finset.sum_insert ha
        rw [heq]
        exact (hY a).abs.add ih
      exact hgen Finset.univ
    have hdom_int : Integrable (fun ω ↦ |φ 0| + (K : ℝ) * ∑ i : Fin m, |Y i ω|) P :=
      (integrable_const _).add (hsum_int.const_mul (K : ℝ))
    refine hdom_int.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hdist : dist (fun i ↦ Y i ω) (0 : Fin m → ℝ) ≤ ∑ i : Fin m, |Y i ω| := by
      rw [dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
      intro i
      simpa [Real.dist_eq] using
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (Y j ω)) (Finset.mem_univ i)
    have hlip_bd := hK.dist_le_mul (fun i ↦ Y i ω) 0
    rw [Real.dist_eq] at hlip_bd
    have htri : |φ (fun i ↦ Y i ω)| ≤ |φ 0| + |φ (fun i ↦ Y i ω) - φ 0| := by
      simpa [add_sub_cancel] using abs_add_le (φ 0) (φ (fun i ↦ Y i ω) - φ 0)
    have hmul : (K : ℝ) * dist (fun i ↦ Y i ω) 0 ≤ (K : ℝ) * ∑ i : Fin m, |Y i ω| :=
      mul_le_mul_of_nonneg_left hdist K.coe_nonneg
    linarith
  have hE : SublinearExpSpace 𝓗 E := by
    refine SublinearExpSpace.mk hlip_closed ?_ ?_ ?_ ?_
    · intro f g hf hg hle
      exact integral_mono hf hg hle
    · intro c; simp [E]
    · intro f g hf hg
      exact le_of_eq (integral_add hf hg)
    · intro c f _ _
      exact integral_const_mul c f
  have hrep : ∀ f ∈ 𝓗, (∀ Q ∈ ({P} : Set (Measure (ℕ → ℝ))), Integrable f Q) ∧
      E f = upperExpectation {P} f := by
    intro f hf
    refine ⟨fun Q hQ ↦ by rwa [Set.mem_singleton_iff.mp hQ], ?_⟩
    simp [E, upperExpectation_apply]
  have hP₀_memLp2 : MemLp (id : ℝ → ℝ) 2 P₀ := memLp_id_gaussianReal 2
  have hP₀_int : Integrable (id : ℝ → ℝ) P₀ := hP₀_memLp2.integrable one_le_two
  have hP₀_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) P₀ := hP₀_memLp2.integrable_sq
  have hX_mem : ∀ i, X i ∈ 𝓗 := fun i ↦ by
    change Integrable (fun ω ↦ id (Function.eval i ω)) P
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) i).integrable_comp_of_integrable
      hP₀_int
  have hX0_sq_mem : (fun ω ↦ X 0 ω ^ 2) ∈ 𝓗 := by
    change Integrable (fun ω ↦ (fun x : ℝ ↦ x ^ 2) (Function.eval 0 ω)) P
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) 0).integrable_comp_of_integrable
      hP₀_sq_int
  have hsq_val : E (fun ω ↦ X 0 ω ^ 2) = 1 := by
    have hmap : ∫ ω, X 0 ω ^ 2 ∂P = ∫ x, x ^ 2 ∂P₀ := by
      have hmp : P.map (fun ω ↦ ω 0) = P₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) 0
      rw [← hmp]
      exact (integral_map (μ := P) (φ := fun ω ↦ ω 0) (f := fun x : ℝ ↦ x ^ 2)
        (measurable_pi_apply 0).aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    have hvar : variance (id : ℝ → ℝ) P₀ = (∫ x, x ^ 2 ∂P₀) - (∫ x, x ∂P₀) ^ 2 := by
      simpa [Pi.pow_apply] using variance_eq_sub hP₀_memLp2
    have hvar1 : variance (id : ℝ → ℝ) P₀ = 1 := by simp [P₀]
    have hmean0 : ∫ x, x ∂P₀ = 0 := by simp [P₀]
    rw [hmean0] at hvar
    norm_num at hvar
    change ∫ ω, X 0 ω ^ 2 ∂P = 1
    linarith
  have hiid : IsIIDSeq E X := by
    rw [isIIDSeq_iff]
    refine ⟨?_, ?_⟩
    · rw [isIndependentSeq_iff]
      intro k _
      rw [isIndependentVec_iff]
      intro ψ hψ
      let μk : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ P₀)
      let μk1 : Measure (Fin (k + 1) → ℝ) := Measure.pi (fun _ : Fin (k + 1) ↦ P₀)
      have hmap_k : P.map (fun ω (i : Fin k) ↦ ω i.1) = μk := by
        rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
      have hmap_k1 : P.map (fun ω (i : Fin (k + 1)) ↦ ω i.1) = μk1 := by
        rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
      have hmap_last : P.map (fun ω ↦ ω k) = P₀ := Measure.infinitePi_map_eval _ k
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
      have he_mp : MeasurePreserving e μk1 (P₀.prod μk) := by
        simpa [e, μk1, μk] using
          measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ P₀) (Fin.last k)
      let ψ' : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ ψ (p.2, fun _ ↦ p.1)
      have hψ'_cont : Continuous ψ' :=
        hψ.continuous.comp (continuous_snd.prodMk (continuous_pi fun _ ↦ continuous_fst))
      have hproj_k : Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin k ↦ ω i.1) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hproj_k1 : Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin (k + 1) ↦ ω i.1) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hψ_comp_eq : (fun ω ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω)) =
          fun ω ↦ ψ' (e (fun i : Fin (k + 1) ↦ ω i.1)) := by
        ext ω
        exact congrArg ψ (Prod.ext (funext fun i ↦ by simp [e, X, Fin.init])
          (funext fun _ ↦ by simp [e, X]))
      have hψ'_int : Integrable ψ' (P₀.prod μk) := by
        have hcomp_int : Integrable (fun ω ↦ ψ' (e (fun i : Fin (k + 1) ↦ ω i.1))) P := by
          rw [← hψ_comp_eq]
          let Y : Fin (k + 1) → (ℕ → ℝ) → ℝ := fun i ↦ X i.1
          let ψ_pi : (Fin (k + 1) → ℝ) → ℝ := fun z ↦
            ψ (fun i : Fin k ↦ z i.castSucc, fun _ ↦ z (Fin.last k))
          obtain ⟨K, hK⟩ := isLipFun_iff.mp hψ
          have hψ_pi_lip : IsLipFun ψ_pi := by
            refine isLipFun_iff.mpr ⟨K, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
            refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
            rw [Prod.dist_eq]
            refine max_le ?_ ?_
            · rw [dist_pi_le_iff dist_nonneg]
              intro i; exact dist_le_pi_dist z₁ z₂ i.castSucc
            · rw [dist_pi_le_iff dist_nonneg]
              intro _; exact dist_le_pi_dist z₁ z₂ (Fin.last k)
          exact isLipClosed_iff.mp hlip_closed (k + 1) Y ψ_pi (fun i ↦ hX_mem i.1) hψ_pi_lip
        have hcomp_k1 : Integrable (fun z ↦ ψ' (e z)) μk1 := by
          rw [← hmap_k1]
          exact (integrable_map_measure (hψ'_cont.measurable.comp e.measurable).aestronglyMeasurable
            hproj_k1.aemeasurable).mpr hcomp_int
        exact (he_mp.integrable_comp_emb e.measurableEmbedding).mp hcomp_k1
      have hstep1 : ∫ ω, ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω) ∂P =
          ∫ p, ψ' p ∂(P₀.prod μk) := by
        rw [hψ_comp_eq]
        have h1 : ∫ ω, ψ' (e (fun i : Fin (k + 1) ↦ ω i.1)) ∂P = ∫ z, ψ' (e z) ∂μk1 := by
          rw [← hmap_k1]
          exact (integral_map (μ := P) (f := fun z ↦ ψ' (e z)) hproj_k1.aemeasurable
            (hψ'_cont.measurable.comp e.measurable).aestronglyMeasurable).symm
        rw [h1, he_mp.integral_comp' ψ']
      have hstep2 : ∫ p, ψ' p ∂(P₀.prod μk) = ∫ x, (∫ y, ψ (x, fun _ ↦ y) ∂P₀) ∂μk :=
        integral_prod_symm ψ' hψ'_int
      have hinner_eq : ∀ x : Fin k → ℝ,
          ∫ y, ψ (x, fun _ ↦ y) ∂P₀ = E (fun ω' ↦ ψ (x, fun _ ↦ X k ω')) := fun x ↦ by
        have hcont : Continuous (fun y : ℝ ↦ ψ (x, fun _ ↦ y)) :=
          hψ.continuous.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))
        change ∫ y, ψ (x, fun _ ↦ y) ∂P₀ = ∫ ω', ψ (x, fun _ ↦ ω' k) ∂P
        rw [← hmap_last, integral_map (measurable_pi_apply k).aemeasurable
          hcont.aestronglyMeasurable]
      have houter_lip : IsLipFun (fun x : Fin k → ℝ ↦ E (fun ω' ↦ ψ (x, fun _ ↦ X k ω'))) :=
        isLipFun_inner_slice hE (fun _ ↦ hX_mem k) hψ
      change ∫ ω, ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω) ∂P =
        ∫ ω, E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')) ∂P
      rw [hstep1, hstep2]
      simp_rw [hinner_eq]
      rw [← hmap_k, integral_map hproj_k.aemeasurable houter_lip.continuous.aestronglyMeasurable]
    · intro i
      rw [identicallyDistributed_iff]
      intro φ hφ
      have h1 : ∫ ω, φ (ω i) ∂P = ∫ x, φ x ∂P₀ := by
        rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) i,
          integral_map (measurable_pi_apply i).aemeasurable hφ.continuous.aestronglyMeasurable]
      have h0 : ∫ ω, φ (ω 0) ∂P = ∫ x, φ x ∂P₀ := by
        rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ P₀) 0,
          integral_map (measurable_pi_apply 0).aemeasurable hφ.continuous.aestronglyMeasurable]
      exact h1.trans h0.symm
  refine ⟨𝓗, E, {P}, X, hE, Set.singleton_nonempty P, ?_, hrep, hX_mem, hX0_sq_mem, hiid, ?_,
    by linarith [hsq_val], ?_⟩
  · rintro Q hQ; rw [Set.mem_singleton_iff.mp hQ]; infer_instance
  · intro M
    refine ⟨fun _ ↦ |M| + 1, ?_⟩
    dsimp only [X]
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self M]
  · intro n hn
    exact ((lln_convergence_rate_upperExp hE (Set.singleton_nonempty P)
      (fun Q hQ ↦ by rw [Set.mem_singleton_iff.mp hQ]; infer_instance)
      hrep hX_mem hX0_sq_mem hiid hn).1 P (Set.mem_singleton P)).1

end UnboundedConvergenceRate

end Papers.arxiv_2301_05354
