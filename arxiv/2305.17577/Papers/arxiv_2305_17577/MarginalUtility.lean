module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Deride, A. Jofré, R. T. Rockafellar,
   "Reaching an equilibrium of prices and holdings of goods through direct buying and selling",
   arXiv:2305.17577, https://arxiv.org/abs/2305.17577v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17577.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Marginal Utility, Ray Compactness, and Seller/Buyer Optimization (Section 2)

Formalizes all results of Section 2 of J. Deride, A. Jofré, and R. T. Rockafellar,
*"Reaching an equilibrium of prices and holdings of goods through direct buying and selling"*
(`arXiv:2305.17577v1`):

- Convexity of `essentialOrthant` `(2.3)` and `positiveOrthant` `(4.1)`, positivity and scale
  invariance of `priceThreshold` `(2.8)`.
- Strict coordinate monotonicity `(2.6)` (`strictMono_of_isAdmissibleUtility`).
- Compactness of ray upper-level sets `(2.7)` (`ray_upper_level_compact`).
- Seller and buyer marginal utility derivatives `(2.11)–(2.12)` and `(2.17)–(2.18)`,
  attractiveness equivalences `(2.13)` and `(2.19)`, existence and uniqueness of `sellerOptimalQty`
  `(2.14)` and `buyerOptimalQty` `(2.20)`, and first-order threshold characterizations `(2.15)`
  and `(2.21)`.
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff

namespace Papers.arxiv_2305_17577

/-! ### 1. Geometry of Admissible Holdings and Price Thresholds -/

/-- When all goods `Set.univ` are essential, `essentialOrthant Set.univ` equals
`positiveOrthant n` in Eq. `(4.1)`. -/
theorem essentialOrthant_univ (n : ℕ) :
    essentialOrthant (Set.univ : Set (Fin (n + 1))) = positiveOrthant n := by
  ext x
  simp only [mem_essentialOrthant_iff, Set.mem_univ, forall_true_left, mem_positiveOrthant_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ (h j).le, h⟩⟩

/-- The admissible holdings set `essentialOrthant J` in Eq. `(2.3)` is convex. -/
theorem convex_essentialOrthant {n : ℕ} (J : Set (Fin (n + 1))) :
    Convex ℝ (essentialOrthant J) := by
  intro x hx y hy a b ha hb hab
  rw [mem_essentialOrthant_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab]; simp [hy.2 j hj]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.2 j hj)) (mul_nonneg hb (hy.1 j))

/-- The strictly positive orthant `positiveOrthant n` is convex. -/
theorem convex_positiveOrthant (n : ℕ) : Convex ℝ (positiveOrthant n) := by
  rw [← essentialOrthant_univ]
  exact convex_essentialOrthant Set.univ

/-- The strictly positive orthant `positiveOrthant n` is open in `EuclideanSpace ℝ (Fin (n + 1))`.
-/
theorem isOpen_positiveOrthant (n : ℕ) : IsOpen (positiveOrthant n) := by
  have heq : positiveOrthant n = ⋂ j : Fin (n + 1), {x : EuclideanSpace ℝ (Fin (n + 1)) |
      0 < x.ofLp j} := by
    ext x; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ?_
  exact PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j

/-- Price thresholds `p_{ij}(x)` in Eq. `(2.8)` are strictly positive on `essentialOrthant J`. -/
theorem priceThreshold_pos {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J) (j : Fin (n + 1)) :
    0 < priceThreshold u x j := by
  rw [isAdmissibleUtility_iff] at hu
  rw [priceThreshold_def]
  exact div_pos (hu.2.2.2.1 x hx j) (hu.2.2.2.1 x hx 0)

/-- The price threshold of money (`j = 0`) is `1`. -/
theorem priceThreshold_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J) :
    priceThreshold u x 0 = 1 := by
  rw [isAdmissibleUtility_iff] at hu
  rw [priceThreshold_def]
  exact div_self (hu.2.2.2.1 x hx 0).ne'

/-- Price thresholds `p_{ij}(x)` are invariant under positive affine rescaling `c * u`
(`Trading.tex:530-534`). -/
theorem priceThreshold_const_mul {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hd : DifferentiableAt ℝ u x)
    {c : ℝ} (hc : c ≠ 0) (j : Fin (n + 1)) :
    priceThreshold (fun y ↦ c * u y) x j = priceThreshold u x j := by
  simp only [priceThreshold_def, partialDeriv_def]
  have hf : fderiv ℝ (fun y ↦ c * u y) x = c • fderiv ℝ u x :=
    (hd.hasFDerivAt.const_mul c).fderiv
  rw [hf, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc]

/-! ### 2. Directional Calculus Helpers along Rays -/

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ j : Fin (n + 1), v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext k
  simp [Pi.single_apply]

/-- Expansion of `fderiv ℝ u x v` in coordinate partial derivatives. -/
theorem fderiv_eq_sum_partialDeriv {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ u x v = ∑ j : Fin (n + 1), v.ofLp j * partialDeriv u x j := by
  conv_lhs => rw [← sum_ofLp_smul_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialDeriv_def]

private lemma line_hasDerivAt {n : ℕ} (x v : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

private lemma ray_hasDerivAt {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (ht : x + t • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ u (x + s • v)) (fderiv ℝ u (x + t • v) v) t := by
  have hcd : ContDiffAt ℝ 2 u (x + t • v) := hu.contDiffAt (hU.mem_nhds ht)
  exact (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x v t)

private lemma ray_second_hasDerivAt {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (ht : x + t • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + s • v) v)
      (fderiv ℝ (fderiv ℝ u) (x + t • v) v v) t := by
  have hcd : ContDiffAt ℝ 2 u (x + t • v) := hu.contDiffAt (hU.mem_nhds ht)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) (x + t • v) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp := hdiff2.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x v t)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp

/-! ### 3. Strict Monotonicity (2.6) and Ray Upper-Level Compactness (2.7) -/

/-- Strict monotonicity of admissible utility functions in Eq. `(2.6)`: if `x' ≥ x` componentwise
and `x' ≠ x` in `essentialOrthant J`, then `u x < u x'`. -/
theorem strictMono_of_isAdmissibleUtility {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x x' : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ essentialOrthant J) (hx' : x' ∈ essentialOrthant J)
    (hle : ∀ j : Fin (n + 1), x.ofLp j ≤ x'.ofLp j) (hne : x' ≠ x) :
    u x < u x' := by
  rw [isAdmissibleUtility_iff] at hu
  obtain ⟨_, hconc, ⟨U, hU, hJU, hC2⟩, hpos, _, _⟩ := hu
  set v : EuclideanSpace ℝ (Fin (n + 1)) := x' - x
  have hv_nn : ∀ j, 0 ≤ v.ofLp j := fun j ↦ sub_nonneg.2 (hle j)
  have hv_pos : ∃ j₀, 0 < v.ofLp j₀ := by
    by_contra hno
    push Not at hno
    apply hne
    ext j
    exact le_antisymm (sub_nonpos.1 (hno j)) (hle j)
  obtain ⟨j₀, hj₀⟩ := hv_pos
  let φ : ℝ → ℝ := fun t ↦ u (x + t • v)
  have hline_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ essentialOrthant J := by
    intro t ht
    have hcomb : x + t • v = (1 - t) • x + t • x' := by
      simp only [v]; module
    rw [hcomb]
    exact convex_essentialOrthant J hx hx' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hd_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ u (x + t • v) v) t :=
    fun t ht ↦ ray_hasDerivAt hU hC2 (hJU (hline_mem t ht))
  have hmono : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hd_all t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht_icc := interior_subset ht
        rw [(hd_all t ht_icc).deriv, fderiv_eq_sum_partialDeriv]
        refine Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hv_nn j) (hpos _ (hline_mem t ht_icc) j).le) ?_
        exact ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hpos _ (hline_mem t ht_icc) j₀)⟩)
  have hlt := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  dsimp only [φ] at hlt
  have hx1 : x + (1 : ℝ) • v = x' := by simp only [v, one_smul, add_sub_cancel]
  simpa only [zero_smul, add_zero, hx1] using hlt

/-- Compactness of ray upper-level sets in Eq. `(2.7)`: for `x ∈ essentialOrthant J` and any
vector `v` with a strictly negative coordinate `v.ofLp j₂ < 0`, the set
`{τ ≥ 0 | x + τ • v ∈ essentialOrthant J ∧ u x ≤ u (x + τ • v)}` is compact in `ℝ`. -/
theorem ray_upper_level_compact {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j₂ : Fin (n + 1)} (hj₂ : v.ofLp j₂ < 0) :
    IsCompact {τ : ℝ | 0 ≤ τ ∧ x + τ • v ∈ essentialOrthant J ∧ u x ≤ u (x + τ • v)} := by
  rw [isAdmissibleUtility_iff] at hu
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : {τ : ℝ | 0 ≤ τ ∧ x + τ • v ∈ essentialOrthant J ∧ u x ≤ u (x + τ • v)} =
        Set.Ici (0 : ℝ) ∩ (fun τ : ℝ ↦ x + τ • v) ⁻¹'
          {x' ∈ essentialOrthant J | u x ≤ u x'} := by
      ext τ; simp [and_assoc]
    rw [heq]
    refine isClosed_Ici.inter ((hu.2.2.2.2.2 x hx).preimage ?_)
    exact continuous_const.add (continuous_id.smul continuous_const)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨max 0 (x.ofLp j₂ / (-v.ofLp j₂)), fun τ hτ ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hτ.1]
    have hnn : 0 ≤ (x + τ • v).ofLp j₂ := (mem_essentialOrthant_iff.1 hτ.2.1).1 j₂
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hnn
    have hneg_pos : 0 < -v.ofLp j₂ := neg_pos.2 hj₂
    have hle : τ ≤ x.ofLp j₂ / (-v.ofLp j₂) := (le_div_iff₀ hneg_pos).2 (by linarith)
    exact hle.trans (le_max_right _ _)

/-! ### 4. Seller and Buyer Marginal Utilities `(2.11)–(2.12)` and `(2.17)–(2.18)` -/

/-- First derivative of the seller's ray utility `θ_+(ξ) = u(x + ξ [π, -1])` in Eq. `(2.11)`. -/
theorem sellUtility_hasDerivAt {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {j : Fin (n + 1)} (hj : j ≠ 0) {π ξ : ℝ}
    (hmem : x + ξ • tradeStep j π ∈ U) :
    HasDerivAt (sellUtility u x j π)
      (partialDeriv u (x + ξ • tradeStep j π) 0 * π -
        partialDeriv u (x + ξ • tradeStep j π) j) ξ := by
  have heq : sellUtility u x j π = fun s ↦ u (x + s • tradeStep j π) := by
    ext s; exact sellUtility_def u x j π s
  rw [heq]
  have hd := ray_hasDerivAt hU hu hmem
  convert hd using 1
  rw [fderiv_eq_sum_partialDeriv]
  have hsum : ∑ k : Fin (n + 1), (tradeStep j π).ofLp k *
      partialDeriv u (x + ξ • tradeStep j π) k =
      (tradeStep j π).ofLp 0 * partialDeriv u (x + ξ • tradeStep j π) 0 +
      (tradeStep j π).ofLp j * partialDeriv u (x + ξ • tradeStep j π) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    congr 1
    have hj_mem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hzero : ∑ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j,
        (tradeStep j π).ofLp k * partialDeriv u (x + ξ • tradeStep j π) k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := Finset.mem_erase.1 hk
      have hk2 := Finset.mem_erase.1 hk1.2
      rw [tradeStep_apply_of_ne hk2.1 hk1.1, zero_mul]
    rw [hzero, add_zero]
  rw [hsum, tradeStep_apply_zero hj, tradeStep_apply_self hj]
  ring

/-- Seller's initial marginal utility `θ'_+(0)` in Eq. `(2.12)`. -/
theorem sellUtility_hasDerivAt_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ U) {j : Fin (n + 1)} (hj : j ≠ 0)
    (hp0 : partialDeriv u x 0 ≠ 0) (π : ℝ) :
    HasDerivAt (sellUtility u x j π)
      (partialDeriv u x 0 * (π - priceThreshold u x j)) 0 := by
  have h0 : x + (0 : ℝ) • tradeStep j π = x := by simp
  have hmem0 : x + (0 : ℝ) • tradeStep j π ∈ U := by rwa [h0]
  have hd := sellUtility_hasDerivAt hU hu hj hmem0
  rw [h0] at hd
  convert hd using 1
  rw [priceThreshold_def]
  field_simp [hp0]

/-- First derivative of the buyer's ray utility `θ_-(ξ) = u(x - ξ [π, -1])` in Eq. `(2.17)`. -/
theorem buyUtility_hasDerivAt {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {j : Fin (n + 1)} (hj : j ≠ 0) {π ξ : ℝ}
    (hmem : x - ξ • tradeStep j π ∈ U) :
    HasDerivAt (buyUtility u x j π)
      (-partialDeriv u (x - ξ • tradeStep j π) 0 * π +
        partialDeriv u (x - ξ • tradeStep j π) j) ξ := by
  have heq : buyUtility u x j π = fun s ↦ u (x + s • (-tradeStep j π)) := by
    ext s
    rw [buyUtility_def, smul_neg, sub_eq_add_neg]
  rw [heq]
  have hmem' : x + ξ • (-tradeStep j π) ∈ U := by rwa [smul_neg, ← sub_eq_add_neg]
  have hd := ray_hasDerivAt hU hu hmem'
  have hpt : x + ξ • (-tradeStep j π) = x - ξ • tradeStep j π := by
    rw [smul_neg, ← sub_eq_add_neg]
  rw [hpt] at hd
  convert hd using 1
  rw [fderiv_eq_sum_partialDeriv]
  have hsum : ∑ k : Fin (n + 1), (-tradeStep j π).ofLp k *
      partialDeriv u (x - ξ • tradeStep j π) k =
      (-tradeStep j π).ofLp 0 * partialDeriv u (x - ξ • tradeStep j π) 0 +
      (-tradeStep j π).ofLp j * partialDeriv u (x - ξ • tradeStep j π) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    congr 1
    have hj_mem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hzero : ∑ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j,
        (-tradeStep j π).ofLp k * partialDeriv u (x - ξ • tradeStep j π) k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := Finset.mem_erase.1 hk
      have hk2 := Finset.mem_erase.1 hk1.2
      simp [tradeStep_apply_of_ne hk2.1 hk1.1]
    rw [hzero, add_zero]
  rw [hsum]
  simp [tradeStep_apply_zero hj, tradeStep_apply_self hj]
  ring

/-- Buyer's initial marginal utility `θ'_-(0)` in Eq. `(2.18)`. -/
theorem buyUtility_hasDerivAt_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ U) {j : Fin (n + 1)} (hj : j ≠ 0)
    (hp0 : partialDeriv u x 0 ≠ 0) (π : ℝ) :
    HasDerivAt (buyUtility u x j π)
      (partialDeriv u x 0 * (priceThreshold u x j - π)) 0 := by
  have h0 : x - (0 : ℝ) • tradeStep j π = x := by simp
  have hmem0 : x - (0 : ℝ) • tradeStep j π ∈ U := by rwa [h0]
  have hd := buyUtility_hasDerivAt hU hu hj hmem0
  rw [h0] at hd
  convert hd using 1
  rw [priceThreshold_def]
  field_simp [hp0]; ring

/-! ### 5. Existence, Uniqueness, Attractiveness, and First-Order Conditions `(2.13)–(2.21)` -/

private lemma tradeStep_ne_zero {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0) (π : ℝ) :
    tradeStep j π ≠ 0 := by
  intro h0
  have := congr_arg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp j) h0
  simp [tradeStep_apply_self hj] at this

private lemma line_ray_convex {n : ℕ} {J : Set (Fin (n + 1))}
    {x v : EuclideanSpace ℝ (Fin (n + 1))} :
    Convex ℝ {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • v ∈ essentialOrthant J} := by
  intro a ha b hb s t hs ht hst
  refine ⟨add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1), ?_⟩
  have hcomb : x + (s • a + t • b) • v = s • (x + a • v) + t • (x + b • v) := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc x.ofLp k + (s * a + t * b) * v.ofLp k
        = (s + t) * x.ofLp k + (s * a + t * b) * v.ofLp k := by rw [hst, one_mul]
      _ = s * (x.ofLp k + a * v.ofLp k) + t * (x.ofLp k + b * v.ofLp k) := by ring
  rw [hcomb]
  exact convex_essentialOrthant J ha.2 hb.2 hs ht hst

private lemma ray_concaveOn {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hconc : ConcaveOn ℝ (essentialOrthant J) u)
    (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    ConcaveOn ℝ {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • v ∈ essentialOrthant J}
      (fun ξ : ℝ ↦ u (x + ξ • v)) := by
  refine ⟨line_ray_convex, fun a ha b hb s t hs ht hst ↦ ?_⟩
  dsimp only
  have hcomb : x + (s • a + t • b) • v = s • (x + a • v) + t • (x + b • v) := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc x.ofLp k + (s * a + t * b) * v.ofLp k
        = (s + t) * x.ofLp k + (s * a + t * b) * v.ofLp k := by rw [hst, one_mul]
      _ = s * (x.ofLp k + a * v.ofLp k) + t * (x.ofLp k + b * v.ofLp k) := by ring
  rw [hcomb]
  exact hconc.2 ha.2 hb.2 hs ht hst

private lemma ray_maximizer_unique {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    {ξ₁ ξ₂ : ℝ}
    (h1 : 0 ≤ ξ₁ ∧ x + ξ₁ • v ∈ essentialOrthant J ∧
      ∀ ξ' : ℝ, 0 ≤ ξ' → x + ξ' • v ∈ essentialOrthant J → u (x + ξ' • v) ≤ u (x + ξ₁ • v))
    (h2 : 0 ≤ ξ₂ ∧ x + ξ₂ • v ∈ essentialOrthant J ∧
      ∀ ξ' : ℝ, 0 ≤ ξ' → x + ξ' • v ∈ essentialOrthant J → u (x + ξ' • v) ≤ u (x + ξ₂ • v)) :
    ξ₁ = ξ₂ := by
  by_contra hne
  wlog hlt : ξ₁ < ξ₂ with H
  · exact H hu hv h2 h1 (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  rw [isAdmissibleUtility_iff] at hu
  obtain ⟨_, hconc, ⟨U, hU, hJU, hC2⟩, _, hnegdef, _⟩ := hu
  have heq_val : u (x + ξ₁ • v) = u (x + ξ₂ • v) :=
    le_antisymm (h2.2.2 ξ₁ h1.1 h1.2.1) (h1.2.2 ξ₂ h2.1 h2.2.1)
  have hconst : ∀ ξ ∈ Set.Icc ξ₁ ξ₂, u (x + ξ • v) = u (x + ξ₁ • v) := by
    intro ξ hξ
    have hξ_mem : 0 ≤ ξ ∧ x + ξ • v ∈ essentialOrthant J := by
      have hlen : 0 < ξ₂ - ξ₁ := sub_pos.2 hlt
      let s := (ξ₂ - ξ) / (ξ₂ - ξ₁)
      let t := (ξ - ξ₁) / (ξ₂ - ξ₁)
      have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hξ.2) hlen.le
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hξ.1) hlen.le
      have hst : s + t = 1 := by
        simp only [s, t]; field_simp [hlen.ne']; ring
      have hξ_eq : ξ = s * ξ₁ + t * ξ₂ := by
        simp only [s, t]; field_simp [hlen.ne']; ring
      rw [hξ_eq]
      exact line_ray_convex ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hs ht hst
    refine le_antisymm (h1.2.2 ξ hξ_mem.1 hξ_mem.2) ?_
    have hlen : 0 < ξ₂ - ξ₁ := sub_pos.2 hlt
    let s := (ξ₂ - ξ) / (ξ₂ - ξ₁)
    let t := (ξ - ξ₁) / (ξ₂ - ξ₁)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hξ.2) hlen.le
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hξ.1) hlen.le
    have hst : s + t = 1 := by
      simp only [s, t]; field_simp [hlen.ne']; ring
    have hξ_eq : ξ = s * ξ₁ + t * ξ₂ := by
      simp only [s, t]; field_simp [hlen.ne']; ring
    have hc := (ray_concaveOn hconc x v).2 ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hs ht hst
    simp only [smul_eq_mul] at hc
    rw [← hξ_eq, heq_val, ← add_mul, hst, one_mul] at hc
    nlinarith
  let ξm : ℝ := (ξ₁ + ξ₂) / 2
  have hξm_ioo : ξm ∈ Set.Ioo ξ₁ ξ₂ :=
    ⟨by simp only [ξm]; linarith, by simp only [ξm]; linarith⟩
  have hξm_mem : x + ξm • v ∈ essentialOrthant J := by
    have h_eq : ξm = (1 / 2 : ℝ) * ξ₁ + (1 / 2 : ℝ) * ξ₂ := by simp [ξm]; ring
    rw [h_eq]
    exact (line_ray_convex ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩
      (by norm_num) (by norm_num) (by norm_num)).2
  have hev_const : (fun ξ : ℝ ↦ u (x + ξ • v)) =ᶠ[𝓝 ξm] fun _ ↦ u (x + ξ₁ • v) := by
    filter_upwards [Ioo_mem_nhds hξm_ioo.1 hξm_ioo.2] with ξ hξ
    exact hconst ξ (Ioo_subset_Icc_self hξ)
  have hd1 := ray_hasDerivAt hU hC2 (hJU hξm_mem)
  have hd1_zero : fderiv ℝ u (x + ξm • v) v = 0 := by
    have hd_c : HasDerivAt (fun _ : ℝ ↦ u (x + ξ₁ • v)) 0 ξm := hasDerivAt_const ξm _
    exact (hd1.congr_of_eventuallyEq hev_const.symm).unique hd_c
  have hev_d1 : (fun ξ : ℝ ↦ fderiv ℝ u (x + ξ • v) v) =ᶠ[𝓝 ξm] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hξm_ioo.1 hξm_ioo.2] with ξ hξ
    have hξ_mem : x + ξ • v ∈ essentialOrthant J := by
      have hlen : 0 < ξ₂ - ξ₁ := sub_pos.2 hlt
      let s := (ξ₂ - ξ) / (ξ₂ - ξ₁)
      let t := (ξ - ξ₁) / (ξ₂ - ξ₁)
      have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hξ.2.le) hlen.le
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hξ.1.le) hlen.le
      have hst : s + t = 1 := by simp only [s, t]; field_simp [hlen.ne']; ring
      have hξ_eq : ξ = s * ξ₁ + t * ξ₂ := by simp only [s, t]; field_simp [hlen.ne']; ring
      rw [hξ_eq]
      exact (line_ray_convex ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hs ht hst).2
    have hlocal_const : (fun s : ℝ ↦ u (x + s • v)) =ᶠ[𝓝 ξ] fun _ ↦ u (x + ξ₁ • v) := by
      filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with s hs
      exact hconst s (Ioo_subset_Icc_self hs)
    exact ((ray_hasDerivAt hU hC2 (hJU hξ_mem)).congr_of_eventuallyEq hlocal_const.symm).unique
      (hasDerivAt_const ξ _)
  have hd2 := ray_second_hasDerivAt hU hC2 (hJU hξm_mem)
  have hd2_zero : fderiv ℝ (fderiv ℝ u) (x + ξm • v) v v = 0 :=
    (hd2.congr_of_eventuallyEq hev_d1.symm).unique (hasDerivAt_const ξm 0)
  exact lt_irrefl _ (hd2_zero ▸ hnegdef (x + ξm • v) hξm_mem v hv hd1_zero)

/-- Existence and uniqueness of the seller optimal quantity `ξ_j^+(x_i, π_j)` in Eq. `(2.14)`
for any admissible utility `u`, `x ∈ essentialOrthant J`, `j ≠ 0`, and `π : ℝ`. -/
theorem exists_unique_sellerOptimalQty {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) (π : ℝ) :
    ∃! ξ : ℝ, IsSellerOptimalQty u J x j π ξ := by
  let S : Set ℝ :=
    {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • tradeStep j π ∈ essentialOrthant J ∧ u x ≤ sellUtility u x j π ξ}
  have hS_comp : IsCompact S := by
    have hneg : (tradeStep j π).ofLp j < 0 := by simp [tradeStep_apply_self hj]
    have heq : S = {τ : ℝ | 0 ≤ τ ∧ x + τ • tradeStep j π ∈ essentialOrthant J ∧
        u x ≤ u (x + τ • tradeStep j π)} := by
      ext τ; simp [S]
    rw [heq]
    exact ray_upper_level_compact hu hx hneg
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx, by simp⟩
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨_, _, ⟨U, hU, hJU, hC2⟩, _, _, _⟩ := hu'
  have hcont : ContinuousOn (sellUtility u x j π) S := by
    intro ξ hξ
    have hmemU : x + ξ • tradeStep j π ∈ U := hJU hξ.2.1
    have heq : sellUtility u x j π = fun s ↦ u (x + s • tradeStep j π) := by
      ext s; exact sellUtility_def u x j π s
    rw [heq]
    exact (ray_hasDerivAt hU hC2 hmemU).continuousAt.continuousWithinAt
  obtain ⟨ξ_star, hξ_mem, hξ_max⟩ := hS_comp.exists_isMaxOn ⟨0, h0_mem⟩ hcont
  refine ⟨ξ_star, ?_, fun ξ' hξ' ↦ ?_⟩
  · dsimp only
    rw [isSellerOptimalQty_iff]
    refine ⟨hξ_mem.1, hξ_mem.2.1, fun ξ' hξ'0 hξ'X ↦ ?_⟩
    by_cases hge : u x ≤ sellUtility u x j π ξ'
    · exact hξ_max ⟨hξ'0, hξ'X, hge⟩
    · push Not at hge
      exact hge.le.trans hξ_mem.2.2
  · have h1' : 0 ≤ ξ' ∧ x + ξ' • tradeStep j π ∈ essentialOrthant J ∧
        ∀ ξ'' : ℝ, 0 ≤ ξ'' → x + ξ'' • tradeStep j π ∈ essentialOrthant J →
          u (x + ξ'' • tradeStep j π) ≤ u (x + ξ' • tradeStep j π) := by
      simpa [isSellerOptimalQty_iff, sellUtility_def] using hξ'
    have h2' : 0 ≤ ξ_star ∧ x + ξ_star • tradeStep j π ∈ essentialOrthant J ∧
        ∀ ξ'' : ℝ, 0 ≤ ξ'' → x + ξ'' • tradeStep j π ∈ essentialOrthant J →
          u (x + ξ'' • tradeStep j π) ≤ u (x + ξ_star • tradeStep j π) := by
      refine ⟨hξ_mem.1, hξ_mem.2.1, fun ξ'' h0 hX ↦ ?_⟩
      by_cases hge : u x ≤ sellUtility u x j π ξ''
      · simpa [sellUtility_def] using hξ_max ⟨h0, hX, hge⟩
      · push Not at hge
        simpa [sellUtility_def] using hge.le.trans hξ_mem.2.2
    exact ray_maximizer_unique hu (tradeStep_ne_zero hj π) h1' h2'

/-- `sellerOptimalQty u J x j π` satisfies `IsSellerOptimalQty u J x j π`. -/
theorem sellerOptimalQty_spec {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) (π : ℝ) :
    IsSellerOptimalQty u J x j π (sellerOptimalQty u J x j π) := by
  classical
  obtain ⟨ξ, hξ, _⟩ := exists_unique_sellerOptimalQty hu hx hj π
  have hex : ∃ ξ', IsSellerOptimalQty u J x j π ξ' := ⟨ξ, hξ⟩
  simp only [sellerOptimalQty_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness characterization: any `ξ` satisfying `IsSellerOptimalQty` equals
`sellerOptimalQty`. -/
theorem sellerOptimalQty_eq_of_spec {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π ξ : ℝ}
    (hξ : IsSellerOptimalQty u J x j π ξ) :
    sellerOptimalQty u J x j π = ξ := by
  obtain ⟨_, _, huniq⟩ := exists_unique_sellerOptimalQty hu hx hj π
  exact (huniq _ (sellerOptimalQty_spec hu hx hj π)).trans (huniq _ hξ).symm

/-- Existence and uniqueness of the buyer optimal quantity `ξ_j^-(x_i, π_j)` in Eq. `(2.20)`
for any admissible utility `u`, `x ∈ essentialOrthant J`, `j ≠ 0`, and `π > 0`. -/
theorem exists_unique_buyerOptimalQty {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π : ℝ} (hπ : 0 < π) :
    ∃! ξ : ℝ, IsBuyerOptimalQty u J x j π ξ := by
  let S : Set ℝ :=
    {ξ : ℝ | 0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J ∧ u x ≤ buyUtility u x j π ξ}
  have hS_comp : IsCompact S := by
    have heq : S = {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • (-tradeStep j π) ∈ essentialOrthant J ∧
        u x ≤ u (x + ξ • (-tradeStep j π))} := by
      ext ξ; simp [S, smul_neg, sub_eq_add_neg]
    rw [heq]
    have hneg : (-tradeStep j π).ofLp 0 < 0 := by simp [tradeStep_apply_zero hj, hπ]
    exact ray_upper_level_compact hu hx hneg
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using hx, by simp⟩
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨_, _, ⟨U, hU, hJU, hC2⟩, _, _, _⟩ := hu'
  have hcont : ContinuousOn (buyUtility u x j π) S := by
    intro ξ hξ
    have hmemU : x - ξ • tradeStep j π ∈ U := hJU hξ.2.1
    exact (buyUtility_hasDerivAt hU hC2 hj hmemU).continuousAt.continuousWithinAt
  obtain ⟨ξ_star, hξ_mem, hξ_max⟩ := hS_comp.exists_isMaxOn ⟨0, h0_mem⟩ hcont
  refine ⟨ξ_star, ?_, fun ξ' hξ' ↦ ?_⟩
  · dsimp only
    rw [isBuyerOptimalQty_iff]
    refine ⟨hξ_mem.1, hξ_mem.2.1, fun ξ' hξ'0 hξ'X ↦ ?_⟩
    by_cases hge : u x ≤ buyUtility u x j π ξ'
    · exact hξ_max ⟨hξ'0, hξ'X, hge⟩
    · push Not at hge
      exact hge.le.trans hξ_mem.2.2
  · have h1' : 0 ≤ ξ' ∧ x + ξ' • (-tradeStep j π) ∈ essentialOrthant J ∧
        ∀ ξ'' : ℝ, 0 ≤ ξ'' → x + ξ'' • (-tradeStep j π) ∈ essentialOrthant J →
          u (x + ξ'' • (-tradeStep j π)) ≤ u (x + ξ' • (-tradeStep j π)) := by
      simpa [isBuyerOptimalQty_iff, smul_neg, sub_eq_add_neg, buyUtility_def] using hξ'
    have h2' : 0 ≤ ξ_star ∧ x + ξ_star • (-tradeStep j π) ∈ essentialOrthant J ∧
        ∀ ξ'' : ℝ, 0 ≤ ξ'' → x + ξ'' • (-tradeStep j π) ∈ essentialOrthant J →
          u (x + ξ'' • (-tradeStep j π)) ≤ u (x + ξ_star • (-tradeStep j π)) := by
      refine ⟨hξ_mem.1, by simpa [smul_neg, sub_eq_add_neg] using hξ_mem.2.1, fun ξ'' h0 hX ↦ ?_⟩
      have hX' : x - ξ'' • tradeStep j π ∈ essentialOrthant J := by
        simpa [smul_neg, sub_eq_add_neg] using hX
      by_cases hge : u x ≤ buyUtility u x j π ξ''
      · simpa [smul_neg, sub_eq_add_neg, buyUtility_def] using hξ_max ⟨h0, hX', hge⟩
      · push Not at hge
        simpa [smul_neg, sub_eq_add_neg, buyUtility_def] using hge.le.trans hξ_mem.2.2
    exact ray_maximizer_unique hu (neg_ne_zero.2 (tradeStep_ne_zero hj π)) h1' h2'

/-- `buyerOptimalQty u J x j π` satisfies `IsBuyerOptimalQty u J x j π`. -/
theorem buyerOptimalQty_spec {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π : ℝ} (hπ : 0 < π) :
    IsBuyerOptimalQty u J x j π (buyerOptimalQty u J x j π) := by
  classical
  obtain ⟨ξ, hξ, _⟩ := exists_unique_buyerOptimalQty hu hx hj hπ
  have hex : ∃ ξ', IsBuyerOptimalQty u J x j π ξ' := ⟨ξ, hξ⟩
  simp only [buyerOptimalQty_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness characterization: any `ξ` satisfying `IsBuyerOptimalQty` equals
`buyerOptimalQty`. -/
theorem buyerOptimalQty_eq_of_spec {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π : ℝ} (hπ : 0 < π) {ξ : ℝ}
    (hξ : IsBuyerOptimalQty u J x j π ξ) :
    buyerOptimalQty u J x j π = ξ := by
  obtain ⟨_, _, huniq⟩ := exists_unique_buyerOptimalQty hu hx hj hπ
  exact (huniq _ (buyerOptimalQty_spec hu hx hj hπ)).trans (huniq _ hξ).symm

/-- Seller attractiveness criterion in Eq. `(2.13)`: selling good `j ≠ 0` at price `π : ℝ`
yields a strictly positive optimal sale quantity (and strictly higher utility) if and only if
`x.ofLp j > 0` and `priceThreshold u x j < π`. -/
theorem seller_attractive_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) (π : ℝ) :
    0 < sellerOptimalQty u J x j π ↔ 0 < x.ofLp j ∧ priceThreshold u x j < π := by
  have hspec := sellerOptimalQty_spec hu hx hj π
  rw [isSellerOptimalQty_iff] at hspec
  rw [mem_essentialOrthant_iff] at hx
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨h0J, hconc, ⟨U, hU, hJU, hC2⟩, hpos, _, _⟩ := hu'
  have hx_mem : x ∈ essentialOrthant J := mem_essentialOrthant_iff.2 hx
  refine ⟨fun hξ_pos ↦ ?_, fun ⟨hxj_pos, hlt_π⟩ ↦ ?_⟩
  · have hxj_pos : 0 < x.ofLp j := by
      have hnn := (mem_essentialOrthant_iff.1 hspec.2.1).1 j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj] at hnn
      linarith
    refine ⟨hxj_pos, ?_⟩
    by_contra hle_π
    push Not at hle_π
    have hd0 := sellUtility_hasDerivAt_zero hU hC2 (hJU hx_mem) hj (hpos x hx_mem 0).ne' π
    have hlim : Tendsto (fun t : ℝ ↦ (sellUtility u x j π t - sellUtility u x j π 0) / t)
        (𝓝[≠] 0) (𝓝 (partialDeriv u x 0 * (π - priceThreshold u x j))) :=
      hd0.tendsto_slope.congr fun t ↦ by simp only [slope_def_field, sub_zero]
    have hgt_u : u x < sellUtility u x j π (sellerOptimalQty u J x j π) := by
      by_contra hle_u
      push Not at hle_u
      have h0s : IsSellerOptimalQty u J x j π 0 := by
        rw [isSellerOptimalQty_iff]
        refine ⟨le_rfl, by simpa using hx_mem, fun ξ' h0 hX ↦ ?_⟩
        simpa using (hspec.2.2 ξ' h0 hX).trans hle_u
      have heq0 := sellerOptimalQty_eq_of_spec hu hx_mem hj h0s
      linarith
    have hconc_r := ray_concaveOn hconc x (tradeStep j π)
    have h0_ray : (0 : ℝ) ∈ {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • tradeStep j π ∈ essentialOrthant J} :=
      ⟨le_rfl, by simpa using hx_mem⟩
    have hξ_ray : sellerOptimalQty u J x j π ∈
        {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • tradeStep j π ∈ essentialOrthant J} :=
      ⟨hspec.1, hspec.2.1⟩
    have hslope_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (sellerOptimalQty u J x j π),
        0 < (sellUtility u x j π t - sellUtility u x j π 0) / t := by
      intro t ht
      have hlen : 0 < sellerOptimalQty u J x j π := hξ_pos
      let s := (sellerOptimalQty u J x j π - t) / sellerOptimalQty u J x j π
      let r := t / sellerOptimalQty u J x j π
      have hc := hconc_r.2 h0_ray hξ_ray
        (div_nonneg (sub_nonneg.2 ht.2.le) hlen.le)
        (div_nonneg ht.1.le hlen.le)
        (by field_simp [hlen.ne']; ring)
      have ht_eq : t = s • (0 : ℝ) + r • sellerOptimalQty u J x j π := by
        simp only [s, r, smul_eq_mul, mul_zero, zero_add]; field_simp [hlen.ne']
      rw [← ht_eq] at hc
      have h0u : sellUtility u x j π 0 = u x := by simp
      have hdiff : 0 < sellUtility u x j π t - sellUtility u x j π 0 := by
        rw [h0u]
        have hmul := mul_le_mul_of_nonneg_right hc hlen.le
        simp only [smul_eq_mul] at hmul
        have h1 : ((sellerOptimalQty u J x j π - t) / sellerOptimalQty u J x j π *
            u (x + (0 : ℝ) • tradeStep j π) +
            t / sellerOptimalQty u J x j π *
              u (x + sellerOptimalQty u J x j π • tradeStep j π)) *
            sellerOptimalQty u J x j π =
            (sellerOptimalQty u J x j π - t) * u x +
              t * sellUtility u x j π (sellerOptimalQty u J x j π) := by
          simp only [zero_smul, add_zero, sellUtility_apply]; field_simp [hlen.ne']
        rw [h1, ← sellUtility_apply u x j π t] at hmul
        nlinarith [ht.1]
      exact div_pos hdiff ht.1
    have hlim_nn : 0 ≤ partialDeriv u x 0 * (π - priceThreshold u x j) := by
      refine ge_of_tendsto (hlim.mono_left (nhdsGT_le_nhdsNE 0)) ?_
      filter_upwards [Ioo_mem_nhdsGT hξ_pos] with t ht
      exact (hslope_pos t ht).le
    have heq_p : π = priceThreshold u x j := by
      have : 0 ≤ π - priceThreshold u x j :=
        nonneg_of_mul_nonneg_right hlim_nn (hpos x hx_mem 0)
      linarith
    have h0_opt : IsSellerOptimalQty u J x j π 0 := by
      rw [isSellerOptimalQty_iff]
      refine ⟨le_rfl, by simpa using hx_mem, fun ξ' hξ'0 hξ'X ↦ ?_⟩
      rcases eq_or_lt_of_le hξ'0 with rfl | hξ'pos
      · exact le_rfl
      · by_contra hgt'
        push Not at hgt'
        have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) ξ',
            (sellUtility u x j π ξ' - sellUtility u x j π 0) / ξ' ≤
              (sellUtility u x j π t - sellUtility u x j π 0) / t := by
          intro t ht
          let s := (ξ' - t) / ξ'
          let r := t / ξ'
          have hc := hconc_r.2 h0_ray ⟨hξ'0, hξ'X⟩
            (div_nonneg (sub_nonneg.2 ht.2.le) hξ'pos.le)
            (div_nonneg ht.1.le hξ'pos.le)
            (by field_simp [hξ'pos.ne']; ring)
          have ht_eq : t = s • (0 : ℝ) + r • ξ' := by
            simp only [s, r, smul_eq_mul, mul_zero, zero_add]; field_simp [hξ'pos.ne']
          rw [← ht_eq] at hc
          rw [div_le_div_iff₀ hξ'pos ht.1]
          have hmul := mul_le_mul_of_nonneg_right hc hξ'pos.le
          simp only [smul_eq_mul] at hmul
          have h1 : ((ξ' - t) / ξ' * u (x + (0 : ℝ) • tradeStep j π) +
              t / ξ' * u (x + ξ' • tradeStep j π)) * ξ' =
              (ξ' - t) * sellUtility u x j π 0 + t * sellUtility u x j π ξ' := by
            simp only [sellUtility_apply]; field_simp [hξ'pos.ne']
          rw [h1, ← sellUtility_apply u x j π t] at hmul
          nlinarith [ht.1]
        have hc_pos : 0 < (sellUtility u x j π ξ' - sellUtility u x j π 0) / ξ' :=
          div_pos (sub_pos.2 hgt') hξ'pos
        have hlim_ge : (sellUtility u x j π ξ' - sellUtility u x j π 0) / ξ' ≤
            partialDeriv u x 0 * (π - priceThreshold u x j) := by
          refine ge_of_tendsto (hlim.mono_left (nhdsGT_le_nhdsNE 0)) ?_
          filter_upwards [Ioo_mem_nhdsGT hξ'pos] with t ht
          exact hslope_le t ht
        rw [← heq_p, sub_self, mul_zero] at hlim_ge
        linarith
    have heq0 := sellerOptimalQty_eq_of_spec hu hx_mem hj h0_opt
    linarith
  · have hπ : 0 < π := (priceThreshold_pos hu hx_mem j).trans hlt_π
    have hd0 := sellUtility_hasDerivAt_zero hU hC2 (hJU hx_mem) hj (hpos x hx_mem 0).ne' π
    have hdir_pos : 0 < partialDeriv u x 0 * (π - priceThreshold u x j) :=
      mul_pos (hpos x hx_mem 0) (sub_pos.2 hlt_π)
    have hlim : Tendsto (fun t : ℝ ↦ (sellUtility u x j π t - sellUtility u x j π 0) / t)
        (𝓝[≠] 0) (𝓝 (partialDeriv u x 0 * (π - priceThreshold u x j))) :=
      hd0.tendsto_slope.congr fun t ↦ by simp only [slope_def_field, sub_zero]
    have h_ball : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
        0 < (sellUtility u x j π t - sellUtility u x j π 0) / t := by
      have h1 := eventually_nhdsWithin_iff.1 (hlim.eventually (Ioi_mem_nhds hdir_pos))
      filter_upwards [h1] with t ht1 ht_pos
      exact ht1 ht_pos.ne'
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1 h_ball
    let t₀ := min (r / 2) (x.ofLp j / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) (half_pos hxj_pos)
    have ht₀_dist : dist t₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have ht₀_mem : x + t₀ • tradeStep j π ∈ essentialOrthant J := by
      rw [mem_essentialOrthant_iff]
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
          exact add_nonneg (hx.1 0) (mul_nonneg ht₀_pos.le hπ.le)
        · by_cases hkj : k = j
          · subst hkj
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
            have : t₀ < x.ofLp k := (min_le_right _ _).trans_lt (half_lt_self hxj_pos)
            linarith
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
            exact hx.1 k
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
          exact add_pos_of_pos_of_nonneg (hx.2 0 h0J) (mul_nonneg ht₀_pos.le hπ.le)
        · by_cases hkj : k = j
          · subst hkj
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
            have : t₀ < x.ofLp k := (min_le_right _ _).trans_lt (half_lt_self hxj_pos)
            linarith
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
            exact hx.2 k hk
    have hgt_t₀ : sellUtility u x j π 0 < sellUtility u x j π t₀ :=
      sub_pos.1 ((div_pos_iff_of_pos_right ht₀_pos).1 (hr_ball ht₀_dist ht₀_pos))
    by_contra hle0
    push Not at hle0
    have heq0 : sellerOptimalQty u J x j π = 0 := le_antisymm hle0 hspec.1
    have hmax0 := hspec.2.2 t₀ ht₀_pos.le ht₀_mem
    rw [heq0] at hmax0
    linarith

/-- Buyer attractiveness criterion in Eq. `(2.19)`: buying good `j ≠ 0` at price `π > 0` yields a
strictly positive optimal purchase quantity (and strictly higher utility) if and only if
`π < priceThreshold u x j`. -/
theorem buyer_attractive_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π : ℝ} (hπ : 0 < π) :
    0 < buyerOptimalQty u J x j π ↔ π < priceThreshold u x j := by
  have hspec := buyerOptimalQty_spec hu hx hj hπ
  rw [isBuyerOptimalQty_iff] at hspec
  rw [mem_essentialOrthant_iff] at hx
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨h0J, hconc, ⟨U, hU, hJU, hC2⟩, hpos, _, _⟩ := hu'
  have hx_mem : x ∈ essentialOrthant J := mem_essentialOrthant_iff.2 hx
  refine ⟨fun hξ_pos ↦ ?_, fun hlt_π ↦ ?_⟩
  · by_contra hge_π
    push Not at hge_π
    have hd0 := buyUtility_hasDerivAt_zero hU hC2 (hJU hx_mem) hj (hpos x hx_mem 0).ne' π
    have hlim : Tendsto (fun t : ℝ ↦ (buyUtility u x j π t - buyUtility u x j π 0) / t)
        (𝓝[≠] 0) (𝓝 (partialDeriv u x 0 * (priceThreshold u x j - π))) :=
      hd0.tendsto_slope.congr fun t ↦ by simp only [slope_def_field, sub_zero]
    have hgt_u : u x < buyUtility u x j π (buyerOptimalQty u J x j π) := by
      by_contra hle_u
      push Not at hle_u
      have h0b : IsBuyerOptimalQty u J x j π 0 := by
        rw [isBuyerOptimalQty_iff]
        refine ⟨le_rfl, by simpa using hx_mem, fun ξ' h0 hX ↦ ?_⟩
        simpa using (hspec.2.2 ξ' h0 hX).trans hle_u
      have heq0 := buyerOptimalQty_eq_of_spec hu hx_mem hj hπ h0b
      linarith
    have hconc_r : ConcaveOn ℝ {ξ : ℝ | 0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J}
        (buyUtility u x j π) := by
      have hconv_s : Convex ℝ {ξ : ℝ | 0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J} := by
        have heq : {ξ : ℝ | 0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J} =
            {ξ : ℝ | 0 ≤ ξ ∧ x + ξ • (-tradeStep j π) ∈ essentialOrthant J} := by
          ext ξ; simp [smul_neg, sub_eq_add_neg]
        rw [heq]
        exact (ray_concaveOn hconc x (-tradeStep j π)).1
      refine ⟨hconv_s, fun a ha b hb s t hs ht hst ↦ ?_⟩
      have h1 := (ray_concaveOn hconc x (-tradeStep j π)).2
        (by simpa [smul_neg, sub_eq_add_neg] using ha)
        (by simpa [smul_neg, sub_eq_add_neg] using hb) hs ht hst
      simpa [smul_neg, sub_eq_add_neg, buyUtility_apply] using h1
    have h0_ray : (0 : ℝ) ∈ {ξ : ℝ | 0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J} :=
      ⟨le_rfl, by simpa using hx_mem⟩
    have hξ_ray : buyerOptimalQty u J x j π ∈
        {ξ : ℝ | 0 ≤ ξ ∧ x - ξ • tradeStep j π ∈ essentialOrthant J} :=
      ⟨hspec.1, hspec.2.1⟩
    have hslope_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (buyerOptimalQty u J x j π),
        0 < (buyUtility u x j π t - buyUtility u x j π 0) / t := by
      intro t ht
      have hlen : 0 < buyerOptimalQty u J x j π := hξ_pos
      let s := (buyerOptimalQty u J x j π - t) / buyerOptimalQty u J x j π
      let r := t / buyerOptimalQty u J x j π
      have hc := hconc_r.2 h0_ray hξ_ray
        (div_nonneg (sub_nonneg.2 ht.2.le) hlen.le)
        (div_nonneg ht.1.le hlen.le)
        (by field_simp [hlen.ne']; ring)
      have ht_eq : t = s • (0 : ℝ) + r • buyerOptimalQty u J x j π := by
        simp only [s, r, smul_eq_mul, mul_zero, zero_add]; field_simp [hlen.ne']
      rw [← ht_eq] at hc
      have h0u : buyUtility u x j π 0 = u x := by simp
      have hdiff : 0 < buyUtility u x j π t - buyUtility u x j π 0 := by
        rw [h0u]
        have hmul := mul_le_mul_of_nonneg_right hc hlen.le
        simp only [smul_eq_mul] at hmul
        rw [h0u] at hmul
        have h1 : ((buyerOptimalQty u J x j π - t) / buyerOptimalQty u J x j π * u x +
            t / buyerOptimalQty u J x j π *
              buyUtility u x j π (buyerOptimalQty u J x j π)) *
            buyerOptimalQty u J x j π =
            (buyerOptimalQty u J x j π - t) * u x +
              t * buyUtility u x j π (buyerOptimalQty u J x j π) := by
          field_simp [hlen.ne']
        rw [h1] at hmul
        nlinarith [ht.1]
      exact div_pos hdiff ht.1
    have hlim_nn : 0 ≤ partialDeriv u x 0 * (priceThreshold u x j - π) := by
      refine ge_of_tendsto (hlim.mono_left (nhdsGT_le_nhdsNE 0)) ?_
      filter_upwards [Ioo_mem_nhdsGT hξ_pos] with t ht
      exact (hslope_pos t ht).le
    have heq_p : priceThreshold u x j = π := by
      have : 0 ≤ priceThreshold u x j - π :=
        nonneg_of_mul_nonneg_right hlim_nn (hpos x hx_mem 0)
      linarith
    have h0_opt : IsBuyerOptimalQty u J x j π 0 := by
      rw [isBuyerOptimalQty_iff]
      refine ⟨le_rfl, by simpa using hx_mem, fun ξ' hξ'0 hξ'X ↦ ?_⟩
      rcases eq_or_lt_of_le hξ'0 with rfl | hξ'pos
      · exact le_rfl
      · by_contra hgt'
        push Not at hgt'
        have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) ξ',
            (buyUtility u x j π ξ' - buyUtility u x j π 0) / ξ' ≤
              (buyUtility u x j π t - buyUtility u x j π 0) / t := by
          intro t ht
          let s := (ξ' - t) / ξ'
          let r := t / ξ'
          have hc := hconc_r.2 h0_ray ⟨hξ'0, hξ'X⟩
            (div_nonneg (sub_nonneg.2 ht.2.le) hξ'pos.le)
            (div_nonneg ht.1.le hξ'pos.le)
            (by field_simp [hξ'pos.ne']; ring)
          have ht_eq : t = s • (0 : ℝ) + r • ξ' := by
            simp only [s, r, smul_eq_mul, mul_zero, zero_add]; field_simp [hξ'pos.ne']
          rw [← ht_eq] at hc
          rw [div_le_div_iff₀ hξ'pos ht.1]
          have hmul := mul_le_mul_of_nonneg_right hc hξ'pos.le
          simp only [smul_eq_mul] at hmul
          have h1 : ((ξ' - t) / ξ' * buyUtility u x j π 0 +
              t / ξ' * buyUtility u x j π ξ') * ξ' =
              (ξ' - t) * buyUtility u x j π 0 + t * buyUtility u x j π ξ' := by
            field_simp [hξ'pos.ne']
          rw [h1] at hmul
          nlinarith [ht.1]
        have hc_pos : 0 < (buyUtility u x j π ξ' - buyUtility u x j π 0) / ξ' :=
          div_pos (sub_pos.2 hgt') hξ'pos
        have hlim_ge : (buyUtility u x j π ξ' - buyUtility u x j π 0) / ξ' ≤
            partialDeriv u x 0 * (priceThreshold u x j - π) := by
          refine ge_of_tendsto (hlim.mono_left (nhdsGT_le_nhdsNE 0)) ?_
          filter_upwards [Ioo_mem_nhdsGT hξ'pos] with t ht
          exact hslope_le t ht
        rw [heq_p, sub_self, mul_zero] at hlim_ge
        linarith
    have heq0 := buyerOptimalQty_eq_of_spec hu hx_mem hj hπ h0_opt
    linarith
  · have hd0 := buyUtility_hasDerivAt_zero hU hC2 (hJU hx_mem) hj (hpos x hx_mem 0).ne' π
    have hdir_pos : 0 < partialDeriv u x 0 * (priceThreshold u x j - π) :=
      mul_pos (hpos x hx_mem 0) (sub_pos.2 hlt_π)
    have hlim : Tendsto (fun t : ℝ ↦ (buyUtility u x j π t - buyUtility u x j π 0) / t)
        (𝓝[≠] 0) (𝓝 (partialDeriv u x 0 * (priceThreshold u x j - π))) :=
      hd0.tendsto_slope.congr fun t ↦ by simp only [slope_def_field, sub_zero]
    have h_ball : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
        0 < (buyUtility u x j π t - buyUtility u x j π 0) / t := by
      have h1 := eventually_nhdsWithin_iff.1 (hlim.eventually (Ioi_mem_nhds hdir_pos))
      filter_upwards [h1] with t ht1 ht_pos
      exact ht1 ht_pos.ne'
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1 h_ball
    have hx0_pos : 0 < x.ofLp 0 := hx.2 0 h0J
    let t₀ := min (r / 2) (x.ofLp 0 / (2 * π))
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr_pos) (div_pos hx0_pos (by linarith))
    have ht₀_dist : dist t₀ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have ht₀_mem : x - t₀ • tradeStep j π ∈ essentialOrthant J := by
      rw [mem_essentialOrthant_iff]
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
          have hlt0 : t₀ * π < x.ofLp 0 := by
            have : t₀ ≤ x.ofLp 0 / (2 * π) := min_le_right _ _
            have hmul := (le_div_iff₀ (by linarith : 0 < 2 * π)).1 this
            nlinarith
          linarith
        · by_cases hkj : k = j
          · subst hkj
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
            linarith [hx.1 k, ht₀_pos]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_of_ne hk0 hkj, mul_zero, sub_zero]
            exact hx.1 k
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
          have hlt0 : t₀ * π < x.ofLp 0 := by
            have : t₀ ≤ x.ofLp 0 / (2 * π) := min_le_right _ _
            have hmul := (le_div_iff₀ (by linarith : 0 < 2 * π)).1 this
            nlinarith
          linarith
        · by_cases hkj : k = j
          · subst hkj
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
            linarith [hx.1 k, ht₀_pos]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_of_ne hk0 hkj, mul_zero, sub_zero]
            exact hx.2 k hk
    have hgt_t₀ : buyUtility u x j π 0 < buyUtility u x j π t₀ :=
      sub_pos.1 ((div_pos_iff_of_pos_right ht₀_pos).1 (hr_ball ht₀_dist ht₀_pos))
    by_contra hle0
    push Not at hle0
    have heq0 : buyerOptimalQty u J x j π = 0 := le_antisymm hle0 hspec.1
    have hmax0 := hspec.2.2 t₀ ht₀_pos.le ht₀_mem
    rw [heq0] at hmax0
    linarith

/-- First-order threshold characterization at the seller's optimum in Eq. `(2.15)`: for
`x' = x + ξ_j^+(x, π) [π, -1]` when `priceThreshold u x j < π`, we have `p_{ij}(x') = π` if
`x'.ofLp j > 0` and `p_{ij}(x') ≤ π` if `x'.ofLp j = 0`; moreover `x'.ofLp j > 0` whenever
`j ∈ J`. -/
theorem sellerOptimalQty_threshold_spec {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π : ℝ}
    (hatt : priceThreshold u x j < π) :
    let ξ := sellerOptimalQty u J x j π
    let x' := x + ξ • tradeStep j π
    (0 < x'.ofLp j → priceThreshold u x' j = π) ∧
      (x'.ofLp j = 0 → priceThreshold u x' j ≤ π) ∧
      (j ∈ J → 0 < x'.ofLp j) := by
  intro ξ x'
  have hπ : 0 < π := (priceThreshold_pos hu hx j).trans hatt
  have hspec := sellerOptimalQty_spec hu hx hj π
  rw [isSellerOptimalQty_iff] at hspec
  have hx'_mem : x' ∈ essentialOrthant J := hspec.2.1
  have hx' := hx'_mem
  rw [mem_essentialOrthant_iff] at hx'
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨h0J, _, ⟨U, hU, hJU, hC2⟩, hpos, _, _⟩ := hu'
  refine ⟨fun hx'j_pos ↦ ?_, fun hx'j_zero ↦ ?_, fun hjJ ↦ hx'.2 j hjJ⟩
  · have hxj_pos : 0 < x.ofLp j := by
      have hx'j_eq : x'.ofLp j = x.ofLp j - ξ := by
        simp only [x', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
        ring
      linarith [hspec.1]
    have hξ_pos : 0 < ξ := (seller_attractive_iff hu hx hj π).2 ⟨hxj_pos, hatt⟩
    have hx'0_pos : 0 < x'.ofLp 0 := hx'.2 0 h0J
    let r := min (ξ / 2) (min (x'.ofLp 0 / (2 * π)) (x'.ofLp j / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hξ_pos) (lt_min (div_pos hx'0_pos (by linarith)) (half_pos hx'j_pos))
    have hloc : IsLocalMax (sellUtility u x j π) ξ := by
      rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
      refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
      rw [Real.dist_eq] at ht
      have ht_nn : 0 ≤ t := by
        have : |t - ξ| < ξ / 2 := ht.trans_le (min_le_left _ _)
        linarith [(abs_lt.1 this).1]
      have ht_mem : x + t • tradeStep j π ∈ essentialOrthant J := by
        have hstep : x + t • tradeStep j π = x' + (t - ξ) • tradeStep j π := by
          simp only [x']; module
        rw [hstep, mem_essentialOrthant_iff]
        refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
        · by_cases hk0 : k = 0
          · subst hk0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
            have h1 : |t - ξ| < x'.ofLp 0 / (2 * π) :=
              ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
            have h2 : -(x'.ofLp 0 / (2 * π)) * π < (t - ξ) * π :=
              mul_lt_mul_of_pos_right (abs_lt.1 h1).1 hπ
            have h3 : (x'.ofLp 0 / (2 * π)) * π = x'.ofLp 0 / 2 := by field_simp [hπ.ne']
            linarith
          · by_cases hkj : k = j
            · subst hkj
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
              have h1 : |t - ξ| < x'.ofLp k / 2 :=
                ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
              linarith [(abs_lt.1 h1).2]
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
              exact hx'.1 k
        · by_cases hk0 : k = 0
          · subst hk0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
            have h1 : |t - ξ| < x'.ofLp 0 / (2 * π) :=
              ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
            have h2 : -(x'.ofLp 0 / (2 * π)) * π < (t - ξ) * π :=
              mul_lt_mul_of_pos_right (abs_lt.1 h1).1 hπ
            have h3 : (x'.ofLp 0 / (2 * π)) * π = x'.ofLp 0 / 2 := by field_simp [hπ.ne']
            linarith
          · by_cases hkj : k = j
            · subst hkj
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
              have h1 : |t - ξ| < x'.ofLp k / 2 :=
                ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
              linarith [(abs_lt.1 h1).2]
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
              exact hx'.2 k hk
      exact hspec.2.2 t ht_nn ht_mem
    have hd := sellUtility_hasDerivAt hU hC2 hj (hJU hx'_mem)
    have hd0 : partialDeriv u x' 0 * π - partialDeriv u x' j = 0 :=
      hd.deriv ▸ hloc.deriv_eq_zero
    rw [priceThreshold_def, div_eq_iff (hpos x' hx'_mem 0).ne']
    linarith
  · rcases eq_or_lt_of_le hspec.1 with hξ0 | hξ_pos
    · have hx'eq : x' = x := by
        simpa [x'] using congr_arg (fun s : ℝ ↦ x + s • tradeStep j π) hξ0.symm
      rw [hx'eq]; exact hatt.le
    · have hx'0_pos : 0 < x'.ofLp 0 := hx'.2 0 h0J
      let r := min (ξ / 2) (x'.ofLp 0 / (2 * π))
      have hr_pos : 0 < r := lt_min (half_pos hξ_pos) (div_pos hx'0_pos (by linarith))
      have hd := sellUtility_hasDerivAt hU hC2 hj (hJU hx'_mem)
      have hlim : Tendsto (fun t : ℝ ↦ (sellUtility u x j π t - sellUtility u x j π ξ) / (t - ξ))
          (𝓝[≠] ξ) (𝓝 (partialDeriv u x' 0 * π - partialDeriv u x' j)) :=
        hd.tendsto_slope.congr fun t ↦ by simp only [slope_def_field]
      have h_nonneg : 0 ≤ partialDeriv u x' 0 * π - partialDeriv u x' j := by
        refine ge_of_tendsto (hlim.mono_left (nhdsLT_le_nhdsNE ξ)) ?_
        filter_upwards [Ioo_mem_nhdsLT (sub_lt_self ξ hr_pos)] with t ht
        have ht_nn : 0 ≤ t := by
          have : r ≤ ξ / 2 := min_le_left _ _
          linarith [ht.1]
        have ht_mem : x + t • tradeStep j π ∈ essentialOrthant J := by
          have hstep : x + t • tradeStep j π = x' + (t - ξ) • tradeStep j π := by
            simp only [x']; module
          rw [hstep, mem_essentialOrthant_iff]
          refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
          · by_cases hk0 : k = 0
            · subst hk0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
              have h1 : -(x'.ofLp 0 / (2 * π)) < t - ξ := by
                have : r ≤ x'.ofLp 0 / (2 * π) := min_le_right _ _
                linarith [ht.1]
              have h2 : -(x'.ofLp 0 / (2 * π)) * π < (t - ξ) * π :=
                mul_lt_mul_of_pos_right h1 hπ
              have h3 : (x'.ofLp 0 / (2 * π)) * π = x'.ofLp 0 / 2 := by field_simp [hπ.ne']
              linarith
            · by_cases hkj : k = j
              · subst hkj
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj,
                  hx'j_zero]
                linarith [ht.2]
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
                exact hx'.1 k
          · by_cases hk0 : k = 0
            · subst hk0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
              have h1 : -(x'.ofLp 0 / (2 * π)) < t - ξ := by
                have : r ≤ x'.ofLp 0 / (2 * π) := min_le_right _ _
                linarith [ht.1]
              have h2 : -(x'.ofLp 0 / (2 * π)) * π < (t - ξ) * π :=
                mul_lt_mul_of_pos_right h1 hπ
              have h3 : (x'.ofLp 0 / (2 * π)) * π = x'.ofLp 0 / 2 := by field_simp [hπ.ne']
              linarith
            · by_cases hkj : k = j
              · subst hkj
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj,
                  hx'j_zero]
                linarith [ht.2]
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  tradeStep_apply_of_ne hk0 hkj, mul_zero, add_zero]
                exact hx'.2 k hk
        exact div_nonneg_of_nonpos (sub_nonpos.2 (hspec.2.2 t ht_nn ht_mem)) (sub_nonpos.2 ht.2.le)
      rw [priceThreshold_def, div_le_iff₀ (hpos x' hx'_mem 0)]
      linarith

/-- First-order threshold characterization at the buyer's optimum in Eq. `(2.21)`: for
`x' = x - ξ_j^-(x, π) [π, -1]` when `π < priceThreshold u x j`, we have `p_{ij}(x') = π`. -/
theorem buyerOptimalQty_threshold_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Set (Fin (n + 1))} (hu : IsAdmissibleUtility u J)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ essentialOrthant J)
    {j : Fin (n + 1)} (hj : j ≠ 0) {π : ℝ} (hπ : 0 < π)
    (hatt : π < priceThreshold u x j) :
    let ξ := buyerOptimalQty u J x j π
    priceThreshold u (x - ξ • tradeStep j π) j = π := by
  intro ξ
  set x' := x - ξ • tradeStep j π
  have hspec := buyerOptimalQty_spec hu hx hj hπ
  rw [isBuyerOptimalQty_iff] at hspec
  have hx'_mem : x' ∈ essentialOrthant J := hspec.2.1
  have hx' := hx'_mem
  rw [mem_essentialOrthant_iff] at hx'
  have hu' := hu
  rw [isAdmissibleUtility_iff] at hu'
  obtain ⟨h0J, _, ⟨U, hU, hJU, hC2⟩, hpos, _, _⟩ := hu'
  have hξ_pos : 0 < ξ := (buyer_attractive_iff hu hx hj hπ).2 hatt
  have hx'0_pos : 0 < x'.ofLp 0 := hx'.2 0 h0J
  have hx'j_pos : 0 < x'.ofLp j := by
    have : x'.ofLp j = x.ofLp j + ξ := by
      simp only [x', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
      ring
    linarith [(mem_essentialOrthant_iff.1 hx).1 j]
  let r := min (ξ / 2) (min (x'.ofLp 0 / (2 * π)) (x'.ofLp j / 2))
  have hr_pos : 0 < r :=
    lt_min (half_pos hξ_pos) (lt_min (div_pos hx'0_pos (by linarith)) (half_pos hx'j_pos))
  have hloc : IsLocalMax (buyUtility u x j π) ξ := by
    rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht
    have ht_nn : 0 ≤ t := by
      have : |t - ξ| < ξ / 2 := ht.trans_le (min_le_left _ _)
      linarith [(abs_lt.1 this).1]
    have ht_mem : x - t • tradeStep j π ∈ essentialOrthant J := by
      have hstep : x - t • tradeStep j π = x' - (t - ξ) • tradeStep j π := by
        simp only [x']; module
      rw [hstep, mem_essentialOrthant_iff]
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
          have h1 : |t - ξ| < x'.ofLp 0 / (2 * π) :=
            ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have h2 : (t - ξ) * π < (x'.ofLp 0 / (2 * π)) * π :=
            mul_lt_mul_of_pos_right (abs_lt.1 h1).2 hπ
          have h3 : (x'.ofLp 0 / (2 * π)) * π = x'.ofLp 0 / 2 := by field_simp [hπ.ne']
          linarith
        · by_cases hkj : k = j
          · subst hkj
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
            have h1 : |t - ξ| < x'.ofLp k / 2 :=
              ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
            linarith [(abs_lt.1 h1).1]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_of_ne hk0 hkj, mul_zero, sub_zero]
            exact hx'.1 k
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_zero hj]
          have h1 : |t - ξ| < x'.ofLp 0 / (2 * π) :=
            ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have h2 : (t - ξ) * π < (x'.ofLp 0 / (2 * π)) * π :=
            mul_lt_mul_of_pos_right (abs_lt.1 h1).2 hπ
          have h3 : (x'.ofLp 0 / (2 * π)) * π = x'.ofLp 0 / 2 := by field_simp [hπ.ne']
          linarith
        · by_cases hkj : k = j
          · subst hkj
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tradeStep_apply_self hj]
            have h1 : |t - ξ| < x'.ofLp k / 2 :=
              ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
            linarith [(abs_lt.1 h1).1]
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              tradeStep_apply_of_ne hk0 hkj, mul_zero, sub_zero]
            exact hx'.2 k hk
    exact hspec.2.2 t ht_nn ht_mem
  have hd := buyUtility_hasDerivAt hU hC2 hj (hJU hx'_mem)
  have hd0 : -partialDeriv u x' 0 * π + partialDeriv u x' j = 0 :=
    hd.deriv ▸ hloc.deriv_eq_zero
  rw [priceThreshold_def, div_eq_iff (hpos x' hx'_mem 0).ne']
  linarith

end Papers.arxiv_2305_17577
