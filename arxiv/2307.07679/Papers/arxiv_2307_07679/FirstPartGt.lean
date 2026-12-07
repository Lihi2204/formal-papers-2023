module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.BarAlpha

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Inner Product Bound for `k > n`

Formalizes the `k > n` inner product bound in Section 3.4 of Klusowski and Siegel
(`arXiv:2307.07679v3`):
1. `pVec` and `pVec_def`: auxiliary difference vector `p_k = h_k - (γ_k / γ_{k-1}) h_{k-1}`.
2. `integral_deriv_eq_derivWithin_Icc`: equivalence on `[0, a] ⊆ [0, 1]` between the
   `deriv φ` and `derivWithin φ (Icc 0 1)` integrals appearing in the hypothesis.
3. `inner_rSeq_dSeq_gt`: for sufficiently large `N ≥ K`, `|⟪r_{n-1}, d_k⟫| < q_n` for all
   `k > n ≥ N`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `pVec`, `pVec_def`
* `integral_deriv_eq_derivWithin_Icc`
* `inner_rSeq_dSeq_gt`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* Proposition for `k > n` in Section 3.4 (lines 882–936).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Topology
open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Auxiliary Difference Vector `pVec` and Integral Equivalence -/

/-- Auxiliary difference vector `p_k = h_k - (γ_k / γ_{k-1}) h_{k-1}` in `ℓ²(ℕ)`. -/
def pVec (β : ℝ) (φ : ℝ → ℝ) (K k : ℕ) : SeqL2 :=
  hVec φ (alphaSeq β φ K k) k -
    (gammaParam β k / gammaParam β (k - 1)) • hVec φ (alphaSeq β φ K (k - 1)) (k - 1)

/-- Definitional equation for `pVec`. -/
theorem pVec_def (β : ℝ) (φ : ℝ → ℝ) (K k : ℕ) :
    pVec β φ K k =
      hVec φ (alphaSeq β φ K k) k -
        (gammaParam β k / gammaParam β (k - 1)) • hVec φ (alphaSeq β φ K (k - 1)) (k - 1) := by
  simp only [pVec]

/-- Equivalence on `[0, a] ⊆ [0, 1]` between the `deriv φ` integral and the
`derivWithin φ (Icc 0 1)` integral. -/
theorem integral_deriv_eq_derivWithin_Icc {β : ℝ} {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1)) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..a,
      (deriv φ x * x - (β - 1) * φ x) * (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)) =
    (∫ x in (0 : ℝ)..a,
      (derivWithin φ (Icc 0 1) x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ a := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxa hx
  rw [uIoc_of_le ha.1] at hx
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_lt_of_le (lt_of_le_of_ne hx.2 hxa) ha.2⟩
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    mem_nhds_iff.mpr ⟨Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, hx_Ioo⟩
  have hdw : HasDerivWithinAt φ (derivWithin φ (Icc 0 1) x) (Icc 0 1) x :=
    (hφ_smooth.differentiableOn (by simp) x (Ioo_subset_Icc_self hx_Ioo)).hasDerivWithinAt
  rw [(hdw.hasDerivAt hnhds).deriv]

private lemma derivWithin_eq_zero_of_eqOn_Icc {φ : ℝ → ℝ} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) {x : ℝ} (hx : x ∈ Ioo 0 δ) :
    derivWithin φ (Icc 0 1) x = 0 := by
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hδ.2.le⟩
  have hev : φ =ᶠ[𝓝[Icc 0 1] x] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx))
      fun y hy ↦ hφ_zero y ⟨hy.1.le, hy.2.le⟩
  have hd : HasDerivWithinAt φ 0 (Icc 0 1) x :=
    (hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)).congr_of_eventuallyEq hev
      (hφ_zero x ⟨hx.1.le, hx.2.le⟩)
  exact hd.derivWithin (uniqueDiffOn_Icc_zero_one x hx_mem)

private lemma div_nat_mem_Icc {k n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (k : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by exact_mod_cast hk)⟩

private lemma inner_rSeq_hVec_eq_sum (β : ℝ) (φ : ℝ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    {n j : ℕ} (hn : K ≤ n) (hnj : n ≤ j) (α : ℝ) :
    ⟪rSeq β φ K (n - 1), hVec φ α j⟫_ℝ =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        ⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ * ⟪hVec φ α j, stdBasis m⟫_ℝ := by
  nth_rw 1 [hVec_def]
  rw [inner_sum]
  have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.Icc 1 (j - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inner_smul_right, inner_hVec_stdBasis,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (hsub hm) hnot, mul_comm]
  · intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    have hm_gt : n - 1 < m := by omega
    rw [inner_smul_right, components_of_r_gt β φ (by omega) (by omega) hm_gt, mul_zero]

private lemma inner_rSeq_pVec_eq_sum (β : ℝ) (φ : ℝ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    {n k : ℕ} (hn : K ≤ n) (hkn : n < k) :
    ⟪rSeq β φ K (n - 1), pVec β φ K k⟫_ℝ =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        ⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ * ⟪pVec β φ K k, stdBasis m⟫_ℝ := by
  nth_rw 1 [pVec_def]
  rw [inner_sub_right, inner_smul_right,
    inner_rSeq_hVec_eq_sum β φ K hK hn (by omega : n ≤ k),
    inner_rSeq_hVec_eq_sum β φ K hK hn (by omega : n ≤ k - 1),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pVec_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma inner_pVec_stdBasis (β : ℝ) (φ : ℝ → ℝ) (K : ℕ)
    {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 2) :
    ⟪pVec β φ K k, stdBasis m⟫_ℝ =
      (alphaSeq β φ K k / (k : ℝ)) * φ ((m : ℝ) / (k : ℝ)) -
        (gammaParam β k / gammaParam β (k - 1)) *
          ((alphaSeq β φ K (k - 1) / ((k - 1 : ℕ) : ℝ)) *
            φ ((m : ℝ) / ((k - 1 : ℕ) : ℝ))) := by
  rw [pVec_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    inner_hVec_stdBasis, inner_hVec_stdBasis,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) hnot,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) hnot]

/-! ### 2. Uniform Supremum Bound from `hφ_ineq1` -/

private lemma exists_sup_bound_of_ineq1 {β : ℝ} {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_ineq1 : sSup ((fun a : ℝ ↦
      |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)|) '' Icc 0 1) < 1) :
    ∃ θ₁ ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1,
      |∫ x in (0 : ℝ)..a,
        (derivWithin φ (Icc 0 1) x * x - (β - 1) * φ x) *
          (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)| ≤ θ₁ := by
  obtain ⟨M₀, hM₀, M₁, hM₁, hb₀, hb₁, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨Mψ, hMψ, hJ_nn, hJ_ub, _, _⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  let S : Set ℝ := (fun a : ℝ ↦
    |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
      (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)|) '' Icc 0 1
  set C_bd : ℝ := (M₁ + |β - 1| * M₀) * (1 + Mψ)
  have hC_nn : 0 ≤ C_bd := by positivity
  have hbdd : BddAbove S := by
    refine ⟨C_bd, ?_⟩
    rintro y ⟨a, ha, rfl⟩
    dsimp only
    rw [integral_deriv_eq_derivWithin_Icc hφ_smooth a ha]
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · simpa [intervalIntegral.integral_same] using hC_nn
    · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := a) (C := C_bd)
        (f := fun x ↦ (derivWithin φ (Icc 0 1) x * x - (β - 1) * φ x) *
          (1 + ∫ z in (a⁻¹ * x)..1, φ z / z))
        fun x hx ↦ by
          rw [uIoc_of_le ha.1] at hx
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans ha.2⟩
          have hax_mem : a⁻¹ * x ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg (inv_nonneg.mpr ha_pos.le) hx.1.le, by
              calc a⁻¹ * x ≤ a⁻¹ * a := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr ha_pos.le)
                _ = 1 := inv_mul_cancel₀ ha_pos.ne'⟩
          have ht1 : |derivWithin φ (Icc 0 1) x * x - (β - 1) * φ x| ≤ M₁ + |β - 1| * M₀ := by
            have htri := abs_sub (derivWithin φ (Icc 0 1) x * x) ((β - 1) * φ x)
            rw [abs_mul, abs_mul, abs_of_pos hx.1] at htri
            have hx1 : |derivWithin φ (Icc 0 1) x| * x ≤ M₁ * 1 :=
              mul_le_mul (hb₁ x hx_mem) hx_mem.2 hx.1.le hM₁
            have hx2 : |β - 1| * |φ x| ≤ |β - 1| * M₀ :=
              mul_le_mul_of_nonneg_left (hb₀ x hx_mem) (abs_nonneg _)
            linarith
          have ht2 : |1 + ∫ z in (a⁻¹ * x)..1, φ z / z| ≤ 1 + Mψ := by
            rw [abs_of_nonneg (by linarith [hJ_nn _ hax_mem])]
            linarith [hJ_ub _ hax_mem]
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ht1 ht2 (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha_pos] at hnorm
      exact hnorm.trans (mul_le_of_le_one_right hC_nn ha.2)
  set θ₁ : ℝ := max (1 / 2) (sSup S)
  refine ⟨θ₁, ⟨by linarith [le_max_left (1 / 2) (sSup S)],
    max_lt (by norm_num) hφ_ineq1⟩, fun a ha ↦ ?_⟩
  rw [← integral_deriv_eq_derivWithin_Icc hφ_smooth a ha]
  exact (le_csSup hbdd ⟨a, ha, rfl⟩).trans (le_max_right _ _)

/-! ### 3. Coordinate Approximation for `pVec` -/

private lemma isLittleO_shift_back {f : ℕ → ℝ}
    (hf : (fun n : ℕ ↦ f (n + 1) / f n - 1) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))) :
    (fun k : ℕ ↦ f k / f (k - 1) - 1) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ)) := by
  rw [isLittleO_iff] at hf ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hf (half_pos hε))
  filter_upwards [eventually_ge_atTop (max (N₀ + 1) 2)] with k hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rw [cast_sub_one_real (by omega)]
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
  have hm := hN₀ (k - 1) (by have := (le_max_left _ _).trans hk; omega)
  rw [show k - 1 + 1 = k by omega, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one,
    abs_inv, abs_of_pos hkm1_pos] at hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hk_pos]
  have hinv : ((k - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (k : ℝ)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hkm1_pos hk_pos,
      cast_sub_one_real (by omega)]
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
  calc |f k / f (k - 1) - 1| ≤ (ε / 2) * ((k - 1 : ℕ) : ℝ)⁻¹ := hm
    _ ≤ (ε / 2) * (2 * (k : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = ε * (k : ℝ)⁻¹ := by ring

private lemma phi_sub_linear_bound_right {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1)) :
    ∃ M₂ ≥ 0, ∀ ⦃m k : ℕ⦄, 3 ≤ k → m ∈ Finset.Icc 1 (k - 2) →
      |φ ((m : ℝ) / (k : ℝ)) - φ ((m : ℝ) / ((k - 1 : ℕ) : ℝ)) -
          derivWithin φ (Icc 0 1) ((m : ℝ) / (k : ℝ)) *
            ((m : ℝ) / (k : ℝ) - (m : ℝ) / ((k - 1 : ℕ) : ℝ))| ≤
        M₂ / ((k - 1 : ℕ) : ℝ) ^ 2 := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc 0 1)
  have hφ₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ₁ (Icc 0 1) :=
    hφ_smooth.derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  have hφ_diff : DifferentiableOn ℝ φ (Icc 0 1) := hφ_smooth.differentiableOn (by simp)
  obtain ⟨_, _, M₂, hM₂, _, _, hlip₁⟩ := phi_bounds_and_lipschitz hφ₁_smooth
  refine ⟨M₂, hM₂, fun m k hk3 hm ↦ ?_⟩
  rw [Finset.mem_Icc] at hm
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rw [cast_sub_one_real (by omega)]
    linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3]
  set a : ℝ := (m : ℝ) / (k : ℝ)
  set b : ℝ := (m : ℝ) / ((k - 1 : ℕ) : ℝ)
  have ha_mem := div_nat_mem_Icc (by omega : 1 ≤ k) (by omega : m ≤ k)
  have hb_mem := div_nat_mem_Icc (by omega : 1 ≤ k - 1) (by omega : m ≤ k - 1)
  have hab : a ≤ b :=
    div_le_div_of_nonneg_left (by positivity) hkm1_pos (by exact_mod_cast Nat.sub_le k 1)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha_mem.1 hb_mem.2
  have hba_eq : b - a = (m : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
    dsimp [a, b]
    rw [cast_sub_one_real (by omega)]
    have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3]
    field_simp [hk_pos.ne', hkm1_ne]
    ring
  have hba_le : b - a ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
    rw [hba_eq, div_le_div_iff₀ (mul_pos hk_pos hkm1_pos) hkm1_pos]
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
    have hmul : (m : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hmk hkm1_pos.le
    linarith
  let g : ℝ → ℝ := fun t ↦ φ t - φ₁ a * t
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt g (φ₁ t - φ₁ a) (Icc a b) t := fun t ht ↦ by
    have hdφ : HasDerivWithinAt φ (φ₁ t) (Icc a b) t :=
      (hφ_diff t (hsub ht)).hasDerivWithinAt.mono hsub
    have hdlin : HasDerivWithinAt (fun u ↦ φ₁ a * u) (φ₁ a) (Icc a b) t := by
      simpa using ((hasDerivWithinAt_id t (Icc a b)).const_mul (φ₁ a))
    exact hdφ.sub hdlin
  have hbound : ∀ t ∈ Icc a b, ‖φ₁ t - φ₁ a‖ ≤ M₂ / ((k - 1 : ℕ) : ℝ) := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have hta : |t - a| ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    calc |φ₁ t - φ₁ a| ≤ M₂ * |t - a| := hlip₁ a ha_mem t (hsub ht)
      _ ≤ M₂ * (1 / ((k - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hta hM₂
      _ = M₂ / ((k - 1 : ℕ) : ℝ) := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b)
    ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show g a - g b = φ a - φ b - φ₁ a * (a - b) by dsimp [g]; ring,
    ← abs_neg (a - b), neg_sub, abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
  calc |φ a - φ b - φ₁ a * (a - b)| ≤ (M₂ / ((k - 1 : ℕ) : ℝ)) * (b - a) := hmv
    _ ≤ (M₂ / ((k - 1 : ℕ) : ℝ)) * (1 / ((k - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hba_le (by positivity)
    _ = M₂ / ((k - 1 : ℕ) : ℝ) ^ 2 := by ring

private lemma pVec_coord_approx_algebra {β η M₀ M₁ M₂ M_F k x φk φkm1 φ1k αk αkm1 qγ : ℝ}
    (hk4 : 4 ≤ k) (hx_mem : x ∈ Icc (0 : ℝ) 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hM_F_eq : M_F = M₁ + |β - 1| * M₀) (hM_F : 0 ≤ M_F) (hη : 0 < η)
    (hφk : |φk| ≤ M₀) (hφ1k : |φ1k| ≤ M₁)
    (hα_ub : |αkm1| ≤ 2) (hα_ne : αkm1 ≠ 0) (hα_err : |αkm1 - 1| ≤ η / (8 * (M_F + 1)))
    (hr_α : |αk / αkm1 - 1| ≤ (η / (16 * (M₀ + 1))) * k⁻¹)
    (hr_γ : |qγ - (1 - β / k)| ≤ (η / (128 * (M₀ + M₁ + 1))) * k⁻¹)
    (hq_ub : |qγ| ≤ 2 + |β|)
    (hR_T : |φk - φkm1 - φ1k * (-x / (k - 1))| ≤ M₂ / (k - 1) ^ 2)
    (hb₁ : 32 * |β - 1| * M₀ ≤ η * k) (hb₂ : 128 * M₁ ≤ η * k)
    (hb₃ : 128 * |β| * M₁ ≤ η * k) (hb₄ : 128 * (2 + |β|) * M₂ ≤ η * k) :
    |αk / k * φk - qγ * (αkm1 / (k - 1) * φkm1) -
        (-1 / k ^ 2) * (x * φ1k - (β - 1) * φk)| ≤
      η / k ^ 2 := by
  have hk_pos : 0 < k := by linarith
  have hkm1_pos : 0 < k - 1 := by linarith
  have hk_ge1 : 1 ≤ k := by linarith
  have hk_le_2km1 : k ≤ 2 * (k - 1) := by linarith
  set r_α : ℝ := αk / αkm1 - 1
  set r_γ : ℝ := qγ - (1 - β / k)
  set s_γ : ℝ := qγ - 1
  set R_T : ℝ := φk - φkm1 - φ1k * (-x / (k - 1))
  set F_k : ℝ := x * φ1k - (β - 1) * φk
  have hs_γ_eq : s_γ = r_γ - β / k := by dsimp [s_γ, r_γ]; ring
  have hphi_diff : φk - φkm1 = -(x * φ1k) / (k - 1) + R_T := by dsimp [R_T]; ring
  have hF_ub : |F_k| ≤ M_F := by
    have htri := abs_sub (x * φ1k) ((β - 1) * φk)
    rw [abs_mul, abs_mul, abs_of_nonneg hx_mem.1] at htri
    have h1 : x * |φ1k| ≤ 1 * M₁ := mul_le_mul hx_mem.2 hφ1k (by positivity) zero_le_one
    have h2 : |β - 1| * |φk| ≤ |β - 1| * M₀ := mul_le_mul_of_nonneg_left hφk (abs_nonneg _)
    dsimp [F_k]; linarith
  have hsplit :
      αk / k * φk - qγ * (αkm1 / (k - 1) * φkm1) - (-1 / k ^ 2) * F_k =
        (αkm1 - 1) * ((-1 / k ^ 2) * F_k) +
        αkm1 * (r_α / k * φk) +
        αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk) +
        αkm1 * ((-r_γ / (k - 1)) * φk) +
        αkm1 * ((1 / k ^ 2 - 1 / (k - 1) ^ 2) * (x * φ1k)) +
        αkm1 * ((-s_γ / (k - 1) ^ 2) * (x * φ1k)) +
        αkm1 * ((qγ / (k - 1)) * R_T) := by
    have hα_eq : αk = αkm1 * (1 + r_α) := by dsimp [r_α]; field_simp [hα_ne]; ring
    have hq_eq : qγ = 1 - β / k + r_γ := by dsimp [r_γ]; ring
    have hs_eq : s_γ = qγ - 1 := rfl
    rw [hα_eq, show φkm1 = φk - (φk - φkm1) by ring, hphi_diff]
    dsimp [F_k]
    rw [hs_eq, hq_eq]
    field_simp [hk_pos.ne', hkm1_pos.ne']
    ring
  have hinv_km1 : (k - 1)⁻¹ ≤ 2 * k⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hkm1_pos hk_pos]
    linarith
  have ht1 : |(αkm1 - 1) * ((-1 / k ^ 2) * F_k)| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_pos hk_pos)]
    calc |αkm1 - 1| * (1 / k ^ 2 * |F_k|)
        ≤ (η / (8 * (M_F + 1))) * (1 / k ^ 2 * M_F) :=
          mul_le_mul hα_err (mul_le_mul_of_nonneg_left hF_ub (by positivity))
            (by positivity) (by positivity)
      _ ≤ (η / (8 * (M_F + 1))) * (1 / k ^ 2 * (M_F + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = (η / 8) / k ^ 2 := by field_simp [(show M_F + 1 ≠ 0 by linarith)]
  have ht2 : |αkm1 * (r_α / k * φk)| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hk_pos]
    calc |αkm1| * (|r_α| / k * |φk|)
        ≤ 2 * (((η / (16 * (M₀ + 1))) * k⁻¹) / k * M₀) :=
          mul_le_mul hα_ub (mul_le_mul (div_le_div_of_nonneg_right hr_α hk_pos.le)
            hφk (abs_nonneg _) (by positivity)) (by positivity) zero_le_two
      _ ≤ 2 * (((η / (16 * (M₀ + 1))) * k⁻¹) / k * (M₀ + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) zero_le_two
      _ = (η / 8) / k ^ 2 := by
          rw [inv_eq_one_div]; field_simp [(show M₀ + 1 ≠ 0 by linarith)]; ring
  have ht3 : |αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk)| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hk_pos) hkm1_pos)]
    calc |αkm1| * (|β - 1| / (k ^ 2 * (k - 1)) * |φk|)
        ≤ 2 * (|β - 1| / (k ^ 2 * (k / 2)) * M₀) := by
          refine mul_le_mul hα_ub (mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _)
            (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
            hφk (abs_nonneg _) (by positivity)) (by positivity) zero_le_two
      _ = (4 * |β - 1| * M₀ / k) / k ^ 2 := by ring
      _ ≤ (η / 8) / k ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ hk_pos (by norm_num)]
          linarith
  have ht4 : |αkm1 * ((-r_γ / (k - 1)) * φk)| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hkm1_pos]
    have hdiv : |r_γ| / (k - 1) ≤ (η / (64 * (M₀ + M₁ + 1))) / k ^ 2 := by
      rw [div_eq_mul_inv]
      calc |r_γ| * (k - 1)⁻¹
          ≤ ((η / (128 * (M₀ + M₁ + 1))) * k⁻¹) * (2 * k⁻¹) :=
            mul_le_mul hr_γ hinv_km1 (by positivity) (by positivity)
        _ = (η / (64 * (M₀ + M₁ + 1))) / k ^ 2 := by
            rw [inv_eq_one_div]; field_simp [(show M₀ + M₁ + 1 ≠ 0 by linarith)]; ring
    calc |αkm1| * (|r_γ| / (k - 1) * |φk|)
        ≤ 2 * ((η / (64 * (M₀ + M₁ + 1))) / k ^ 2 * M₀) :=
          mul_le_mul hα_ub (mul_le_mul hdiv hφk (abs_nonneg _) (by positivity))
            (by positivity) zero_le_two
      _ ≤ 2 * ((η / (64 * (M₀ + M₁ + 1))) / k ^ 2 * (M₀ + M₁ + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) zero_le_two
      _ = (η / 32) / k ^ 2 := by field_simp [(show M₀ + M₁ + 1 ≠ 0 by linarith)]; ring
      _ ≤ (η / 8) / k ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hxk_phi1 : |x * φ1k| ≤ M₁ := by
    rw [abs_mul, abs_of_nonneg hx_mem.1]
    calc x * |φ1k| ≤ 1 * M₁ := mul_le_mul hx_mem.2 hφ1k (by positivity) zero_le_one
      _ = M₁ := one_mul M₁
  have hkm1_sq : k ^ 2 ≤ 4 * (k - 1) ^ 2 := by
    calc k ^ 2 ≤ (2 * (k - 1)) ^ 2 := sq_le_sq' (by linarith) hk_le_2km1
      _ = 4 * (k - 1) ^ 2 := by ring
  have ht5 : |αkm1 * ((1 / k ^ 2 - 1 / (k - 1) ^ 2) * (x * φ1k))| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul]
    have hdiff_eq : 1 / k ^ 2 - 1 / (k - 1) ^ 2 = -((2 * k - 1) / (k ^ 2 * (k - 1) ^ 2)) := by
      field_simp [hk_pos.ne', hkm1_pos.ne']; ring
    have hdiff_le : |1 / k ^ 2 - 1 / (k - 1) ^ 2| ≤ 8 / k ^ 3 := by
      have hnum_nn : 0 ≤ (2 * k - 1) / (k ^ 2 * (k - 1) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      rw [hdiff_eq, abs_neg, abs_of_nonneg hnum_nn,
        div_le_div_iff₀ (mul_pos (sq_pos_of_pos hk_pos) (sq_pos_of_pos hkm1_pos)) (by positivity)]
      calc (2 * k - 1) * k ^ 3 ≤ (2 * k) * k ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hk_pos.le 3)
        _ = 2 * k ^ 2 * k ^ 2 := by ring
        _ ≤ 2 * k ^ 2 * (4 * (k - 1) ^ 2) := mul_le_mul_of_nonneg_left hkm1_sq (by positivity)
        _ = 8 * (k ^ 2 * (k - 1) ^ 2) := by ring
    calc |αkm1| * (|1 / k ^ 2 - 1 / (k - 1) ^ 2| * |x * φ1k|)
        ≤ 2 * (8 / k ^ 3 * M₁) :=
          mul_le_mul hα_ub (mul_le_mul hdiff_le hxk_phi1 (abs_nonneg _) (by positivity))
            (by positivity) zero_le_two
      _ = (16 * M₁ / k) / k ^ 2 := by ring
      _ ≤ (η / 8) / k ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ hk_pos (by norm_num)]
          linarith
  have ht6 : |αkm1 * ((-s_γ / (k - 1) ^ 2) * (x * φ1k))| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hkm1_pos)]
    have hrγ_M1 : |r_γ| * M₁ ≤ η / 128 := by
      have h1 : |r_γ| ≤ η / (128 * (M₀ + M₁ + 1)) := by
        calc |r_γ| ≤ (η / (128 * (M₀ + M₁ + 1))) * k⁻¹ := hr_γ
          _ ≤ (η / (128 * (M₀ + M₁ + 1))) * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hk_ge1) (by positivity)
          _ = η / (128 * (M₀ + M₁ + 1)) := mul_one _
      calc |r_γ| * M₁ ≤ (η / (128 * (M₀ + M₁ + 1))) * M₁ := mul_le_mul_of_nonneg_right h1 hM₁
        _ ≤ (η / (128 * (M₀ + M₁ + 1))) * (M₀ + M₁ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = η / 128 := by field_simp [(show M₀ + M₁ + 1 ≠ 0 by linarith)]
    have hβ_M1 : (|β| / k) * M₁ ≤ η / 128 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]; linarith
    have hs_M1 : |s_γ| * M₁ ≤ η / 64 := by
      have hs_le : |s_γ| ≤ |r_γ| + |β| / k := by
        calc |s_γ| = |r_γ - β / k| := by rw [hs_γ_eq]
          _ ≤ |r_γ| + |β / k| := abs_sub _ _
          _ = |r_γ| + |β| / k := by rw [abs_div, abs_of_pos hk_pos]
      calc |s_γ| * M₁ ≤ (|r_γ| + |β| / k) * M₁ := mul_le_mul_of_nonneg_right hs_le hM₁
        _ = |r_γ| * M₁ + (|β| / k) * M₁ := add_mul _ _ _
        _ ≤ η / 128 + η / 128 := add_le_add hrγ_M1 hβ_M1
        _ = η / 64 := by ring
    have hkm1_sq_inv : ((k - 1) ^ 2)⁻¹ ≤ 4 / k ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hkm1_pos) (sq_pos_of_pos hk_pos)]
      linarith
    calc |αkm1| * (|s_γ| / (k - 1) ^ 2 * |x * φ1k|)
        ≤ 2 * (|s_γ| * ((k - 1) ^ 2)⁻¹ * M₁) := by
          refine mul_le_mul hα_ub ?_ (by positivity) zero_le_two
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hxk_phi1 (by positivity)
      _ ≤ 2 * (|s_γ| * (4 / k ^ 2) * M₁) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hkm1_sq_inv (abs_nonneg _)) hM₁
      _ = 8 * (|s_γ| * M₁) / k ^ 2 := by ring
      _ ≤ 8 * (η / 64) / k ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_M1 (by norm_num)) (by positivity)
      _ = (η / 8) / k ^ 2 := by ring
  have ht7 : |αkm1 * ((qγ / (k - 1)) * R_T)| ≤ (η / 8) / k ^ 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hkm1_pos]
    have hkm1_cube_inv : ((k - 1) ^ 3)⁻¹ ≤ 8 / k ^ 3 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hkm1_pos 3) (pow_pos hk_pos 3)]
      have hcube : k ^ 3 ≤ 8 * (k - 1) ^ 3 := by
        calc k ^ 3 ≤ (2 * (k - 1)) ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le_2km1 3
          _ = 8 * (k - 1) ^ 3 := by ring
      linarith
    calc |αkm1| * (|qγ| / (k - 1) * |R_T|)
        ≤ 2 * (((2 + |β|) / (k - 1)) * (M₂ / (k - 1) ^ 2)) :=
          mul_le_mul hα_ub (mul_le_mul (div_le_div_of_nonneg_right hq_ub hkm1_pos.le)
            hR_T (abs_nonneg _) (by positivity)) (by positivity) zero_le_two
      _ = 2 * (2 + |β|) * M₂ * ((k - 1) ^ 3)⁻¹ := by field_simp [hkm1_pos.ne']
      _ ≤ 2 * (2 + |β|) * M₂ * (8 / k ^ 3) :=
        mul_le_mul_of_nonneg_left hkm1_cube_inv (by positivity)
      _ = (16 * (2 + |β|) * M₂ / k) / k ^ 2 := by ring
      _ ≤ (η / 8) / k ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ hk_pos (by norm_num)]
          linarith
  rw [hsplit]
  have htri1 := abs_add_le
    ((αkm1 - 1) * ((-1 / k ^ 2) * F_k) + αkm1 * (r_α / k * φk) +
      αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk) + αkm1 * ((-r_γ / (k - 1)) * φk) +
      αkm1 * ((1 / k ^ 2 - 1 / (k - 1) ^ 2) * (x * φ1k)) +
      αkm1 * ((-s_γ / (k - 1) ^ 2) * (x * φ1k)))
    (αkm1 * ((qγ / (k - 1)) * R_T))
  have htri2 := abs_add_le
    ((αkm1 - 1) * ((-1 / k ^ 2) * F_k) + αkm1 * (r_α / k * φk) +
      αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk) + αkm1 * ((-r_γ / (k - 1)) * φk) +
      αkm1 * ((1 / k ^ 2 - 1 / (k - 1) ^ 2) * (x * φ1k)))
    (αkm1 * ((-s_γ / (k - 1) ^ 2) * (x * φ1k)))
  have htri3 := abs_add_le
    ((αkm1 - 1) * ((-1 / k ^ 2) * F_k) + αkm1 * (r_α / k * φk) +
      αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk) + αkm1 * ((-r_γ / (k - 1)) * φk))
    (αkm1 * ((1 / k ^ 2 - 1 / (k - 1) ^ 2) * (x * φ1k)))
  have htri4 := abs_add_le
    ((αkm1 - 1) * ((-1 / k ^ 2) * F_k) + αkm1 * (r_α / k * φk) +
      αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk))
    (αkm1 * ((-r_γ / (k - 1)) * φk))
  have htri5 := abs_add_le
    ((αkm1 - 1) * ((-1 / k ^ 2) * F_k) + αkm1 * (r_α / k * φk))
    (αkm1 * (((β - 1) / (k ^ 2 * (k - 1))) * φk))
  have htri6 := abs_add_le ((αkm1 - 1) * ((-1 / k ^ 2) * F_k)) (αkm1 * (r_α / k * φk))
  have h7sum : 7 * ((η / 8) / k ^ 2) ≤ η / k ^ 2 := by
    rw [show 7 * ((η / 8) / k ^ 2) = (7 / 8) * (η / k ^ 2) by ring]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  linarith

private lemma pVec_coord_approx {β : ℝ} (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1)) {K : ℕ}
    (hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1))
    (hα_rat : (fun n : ℕ ↦ alphaSeq β φ K (n + 1) / alphaSeq β φ K n - 1) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))) :
    ∀ η > 0, ∃ K_p ≥ 3, ∀ k ≥ K_p, ∀ m ∈ Finset.Icc 1 (k - 2),
      |⟪pVec β φ K k, stdBasis m⟫_ℝ -
        (-1 / (k : ℝ) ^ 2) *
          ((m : ℝ) / (k : ℝ) * derivWithin φ (Icc 0 1) ((m : ℝ) / (k : ℝ)) -
            (β - 1) * φ ((m : ℝ) / (k : ℝ)))| ≤
        η / (k : ℝ) ^ 2 := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc 0 1)
  obtain ⟨M₀, hM₀, M₁, hM₁, hb₀, hb₁, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨M₂, hM₂, htail⟩ := phi_sub_linear_bound_right hφ_smooth
  have hα_back := isLittleO_shift_back hα_rat
  have hγ_rat := (quotient_asymptotics hβ₁).1
  set M_F : ℝ := M₁ + |β - 1| * M₀
  have hM_F : 0 ≤ M_F := by dsimp [M_F]; positivity
  intro η hη
  obtain ⟨Nα, hNα⟩ :=
    Metric.tendsto_atTop.mp hα (min (1 / 2) (η / (8 * (M_F + 1)))) (by positivity)
  obtain ⟨Nαr, hNαr⟩ := eventually_atTop.mp
    (isLittleO_iff.mp hα_back (by positivity : 0 < η / (16 * (M₀ + 1))))
  obtain ⟨Nγ, hNγ⟩ := eventually_atTop.mp
    (isLittleO_iff.mp hγ_rat (by positivity : 0 < min (1 / 2) (η / (128 * (M₀ + M₁ + 1)))))
  set K_bnd : ℕ :=
    max (Nat.ceil (32 * |β - 1| * M₀ / η) + 2)
      (max (Nat.ceil (128 * M₁ / η) + 2)
        (max (Nat.ceil (128 * |β| * M₁ / η) + 2)
          (Nat.ceil (128 * (2 + |β|) * M₂ / η) + 2)))
  refine ⟨max (max 4 (Nα + 1)) (max Nαr (max Nγ K_bnd)),
    le_trans (by omega : 3 ≤ 4) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun k hk m hm ↦ ?_⟩
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) ((le_max_left _ _).trans hk)
  have hk_real4 : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_mem := Finset.mem_Icc.mp hm
  have hxk_mem := div_nat_mem_Icc (by omega : 1 ≤ k) (by omega : m ≤ k)
  have hα_dist := hNα (k - 1) (by
    have := (le_max_right 4 (Nα + 1)).trans ((le_max_left _ _).trans hk)
    omega)
  rw [Real.dist_eq] at hα_dist
  have hα_km1_nn : 1 / 2 ≤ alphaSeq β φ K (k - 1) := by
    have := (abs_lt.mp hα_dist).1
    linarith [min_le_left (1 / 2) (η / (8 * (M_F + 1)))]
  have hα_km1_ub : |alphaSeq β φ K (k - 1)| ≤ 2 := by
    have := abs_lt.mp hα_dist
    rw [abs_of_pos (by linarith)]
    linarith [min_le_left (1 / 2) (η / (8 * (M_F + 1)))]
  have hα_km1_ne : alphaSeq β φ K (k - 1) ≠ 0 := by linarith
  have hα_km1_err : |alphaSeq β φ K (k - 1) - 1| ≤ η / (8 * (M_F + 1)) :=
    hα_dist.le.trans (min_le_right _ _)
  have hr_α : |alphaSeq β φ K k / alphaSeq β φ K (k - 1) - 1| ≤
      (η / (16 * (M₀ + 1))) * (k : ℝ)⁻¹ := by
    have h := hNαr k (le_trans (le_max_left _ _) ((le_max_right _ _).trans hk))
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hk_pos] at h
  have hr_γ : |gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))| ≤
      min (1 / 2) (η / (128 * (M₀ + M₁ + 1))) * (k : ℝ)⁻¹ := by
    have h := hNγ k (le_trans (le_max_left _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hk)))
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hk_pos] at h
  have hr_γ_half : |gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))| ≤
      1 / 2 * (k : ℝ)⁻¹ :=
    hr_γ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hr_γ_eta : |gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))| ≤
      (η / (128 * (M₀ + M₁ + 1))) * (k : ℝ)⁻¹ :=
    hr_γ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hq_γ_ub : |gammaParam β k / gammaParam β (k - 1)| ≤ 2 + |β| := by
    have hk_ge1 : (1 : ℝ) ≤ k := by linarith
    have hinv1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
    have h1 : |gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))| ≤ 1 :=
      hr_γ_half.trans (by
        calc 1 / 2 * (k : ℝ)⁻¹ ≤ 1 / 2 * 1 := mul_le_mul_of_nonneg_left hinv1 (by norm_num)
          _ ≤ 1 := by norm_num)
    have h2 : |β / (k : ℝ)| ≤ |β| := by
      rw [abs_div, abs_of_pos hk_pos]
      exact div_le_self (abs_nonneg _) hk_ge1
    have hq_eq : gammaParam β k / gammaParam β (k - 1) =
        1 + (gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))) - β / (k : ℝ) := by ring
    rw [hq_eq]
    linarith [abs_sub (1 + (gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))))
      (β / (k : ℝ)), abs_add_le (1 : ℝ)
      (gammaParam β k / gammaParam β (k - 1) - (1 - β / (k : ℝ))), (abs_one : |(1 : ℝ)| = 1)]
  have hdx :
      (m : ℝ) / (k : ℝ) - (m : ℝ) / ((k : ℝ) - 1) = -((m : ℝ) / (k : ℝ)) / ((k : ℝ) - 1) := by
    field_simp [hk_pos.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]
    ring
  have hR_T : |φ ((m : ℝ) / (k : ℝ)) - φ ((m : ℝ) / ((k : ℝ) - 1)) -
      φ₁ ((m : ℝ) / (k : ℝ)) * (-((m : ℝ) / (k : ℝ)) / ((k : ℝ) - 1))| ≤
      M₂ / ((k : ℝ) - 1) ^ 2 := by
    have h := htail (by omega) hm
    rwa [cast_sub_one_real (by omega), hdx] at h
  have hK_bnd : K_bnd ≤ k :=
    le_trans (le_max_right _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hb_1 : 32 * |β - 1| * M₀ ≤ η * (k : ℝ) := by
    rw [mul_comm η (k : ℝ)]
    exact ((div_lt_iff₀ hη).mp (lt_of_ceil_add_two_le (le_trans (le_max_left _ _) hK_bnd))).le
  have hb_2 : 128 * M₁ ≤ η * (k : ℝ) := by
    rw [mul_comm η (k : ℝ)]
    exact ((div_lt_iff₀ hη).mp (lt_of_ceil_add_two_le
      (le_trans (le_max_left _ _) ((le_max_right _ _).trans hK_bnd)))).le
  have hb_3 : 128 * |β| * M₁ ≤ η * (k : ℝ) := by
    rw [mul_comm η (k : ℝ)]
    exact ((div_lt_iff₀ hη).mp (lt_of_ceil_add_two_le (le_trans (le_max_left _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hK_bnd))))).le
  have hb_4 : 128 * (2 + |β|) * M₂ ≤ η * (k : ℝ) := by
    rw [mul_comm η (k : ℝ)]
    exact ((div_lt_iff₀ hη).mp (lt_of_ceil_add_two_le (le_trans (le_max_right _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hK_bnd))))).le
  rw [inner_pVec_stdBasis β φ K hm_mem.1 hm_mem.2, cast_sub_one_real (by omega)]
  exact pVec_coord_approx_algebra hk_real4 hxk_mem hM₀ hM₁ hM₂ rfl hM_F hη
    (hb₀ _ hxk_mem) (hb₁ _ hxk_mem) hα_km1_ub hα_km1_ne hα_km1_err hr_α hr_γ_eta
    hq_γ_ub hR_T hb_1 hb_2 hb_3 hb_4

/-! ### 4. Residual–Difference Inner Product Estimate `⟪r_{n-1}, p_k⟫` -/

private lemma abs_min_sub_min_le (u v c : ℝ) : |min u c - min v c| ≤ |u - v| := by
  rcases le_total u c with hu | hu <;> rcases le_total v c with hv | hv
  · simp [min_eq_left hu, min_eq_left hv]
  · rw [min_eq_left hu, min_eq_right hv, abs_of_nonpos (sub_nonpos.mpr hu),
      abs_of_nonpos (sub_nonpos.mpr (hu.trans hv))]
    linarith
  · rw [min_eq_right hu, min_eq_left hv, abs_of_nonneg (sub_nonneg.mpr hv),
      abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
    linarith
  · simp [min_eq_right hu, min_eq_right hv]

private lemma inner_rSeq_pVec_bound {β : ℝ} (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1)
    (hθ₁_bd : ∀ a ∈ Icc (0 : ℝ) 1,
      |∫ x in (0 : ℝ)..a,
        (derivWithin φ (Icc 0 1) x * x - (β - 1) * φ x) *
          (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)| ≤ θ₁)
    {K : ℕ} (hK2 : 2 ≤ K)
    (hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1))
    (hα_rat : (fun n : ℕ ↦ alphaSeq β φ K (n + 1) / alphaSeq β φ K n - 1) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)))
    (hr_coeff : ∀ ε > 0, ∃ K₁ ≥ K, ∀ k ≥ K₁, ∀ n ≥ k,
      |⟪rSeq β φ K n, stdBasis k⟫_ℝ -
        (-qParam β n) * (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)| ≤
          ε * qParam β n) :
    ∃ N₁ ≥ max K 4, ∀ n ≥ N₁, ∀ k > n,
      |⟪rSeq β φ K (n - 1), pVec β φ K k⟫_ℝ| ≤
        (1 - (1 - θ₁) / 2) * qParam β n / (k : ℝ) := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc 0 1)
  have hφ₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ₁ (Icc 0 1) :=
    hφ_smooth.derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  obtain ⟨M₀, hM₀, M₁, hM₁, hb₀, hb₁, hlip₀⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨_, _, M₂, hM₂, _, _, hlip₁⟩ := phi_bounds_and_lipschitz hφ₁_smooth
  obtain ⟨Mψ, hMψ, hJ_nn, hJ_ub, hlipJ, hJ_cont⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hδ_pos : 0 < δ := hδ.1
  set δ₁ : ℝ := (1 - θ₁) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [hθ₁.2]
  set M_F : ℝ := M₁ + |β - 1| * M₀
  set L_F : ℝ := M₁ + M₂ + |β - 1| * M₁
  set L_g : ℝ := L_F * (1 + Mψ) + M_F * (2 * Mψ / δ)
  have hM_F : 0 ≤ M_F := by dsimp [M_F]; positivity
  have hL_F : 0 ≤ L_F := by dsimp [L_F]; positivity
  have hL_g : 0 ≤ L_g := by dsimp [L_g]; positivity
  set ε_r : ℝ := min 1 ((δ₁ / 6) / (M_F + 1))
  have hε_r_pos : 0 < ε_r := by dsimp [ε_r]; positivity
  set η : ℝ := (δ₁ / 6) / (Mψ + 2)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨K₁, _, hK₁⟩ := hr_coeff ε_r hε_r_pos
  obtain ⟨K_p, _, hK_p⟩ := pVec_coord_approx hβ₁ hφ_smooth hα hα_rat η hη_pos
  have hq_lim : Tendsto (fun n : ℕ ↦ qParam β (n - 1) / qParam β n) atTop (𝓝 1) := by
    simpa using ((qParam_prev_div_sub_one_isBigO hβ₁).trans_tendsto
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨N_q, hN_q⟩ := Metric.tendsto_atTop.mp hq_lim (δ₁ / 2) (by positivity)
  set N₁ : ℕ :=
    max (max K 4) (max K_p (max N_q
      (max (Nat.ceil ((K₁ : ℝ) / δ) + 2) (Nat.ceil (6 * L_g / δ₁) + 2))))
  refine ⟨N₁, le_max_left _ _, fun n hn k hkn ↦ ?_⟩
  have hnK : K ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn4 : 4 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hk_gt_4 : 4 < k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hq_pos : 0 < qParam β n := qParam_pos hβ₁ (by omega)
  have hqm1_pos : 0 < qParam β (n - 1) := qParam_pos hβ₁ (by omega)
  have hq_ratio : qParam β (n - 1) ≤ (1 + δ₁ / 2) * qParam β n := by
    have h := hN_q n
      (le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [Real.dist_eq, abs_lt] at h
    exact (div_le_iff₀ hq_pos).mp (by linarith)
  have hcore :
      |⟪rSeq β φ K (n - 1), pVec β φ K k⟫_ℝ| ≤ (θ₁ + δ₁ / 2) * qParam β (n - 1) / (k : ℝ) := by
    rcases le_or_gt ((n - 1 : ℕ) : ℝ) ((δ / 2) * (k : ℝ)) with hsmall | hlarge
    · have hzero : ⟪rSeq β φ K (n - 1), pVec β φ K k⟫_ℝ = 0 := by
        rw [inner_rSeq_pVec_eq_sum β φ K hK2 hnK hkn]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [inner_pVec_stdBasis β φ K hm.1 (by omega)]
        have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          rw [cast_sub_one_real (by omega)]; linarith [show (4 : ℝ) < k by exact_mod_cast hk_gt_4]
        have hk_le_2km1 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
          rw [cast_sub_one_real (by omega)]; linarith [show (4 : ℝ) < k by exact_mod_cast hk_gt_4]
        have hm_le_δ : (m : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ δ := by
          have hm' : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm.2
          have h1 : (m : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ ((δ / 2) * (k : ℝ)) / ((k - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hm'.trans hsmall) hkm1_pos.le
          have h2 : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hkm1_pos).mpr hk_le_2km1
          calc (m : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ (δ / 2) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
                linarith [show ((δ / 2) * (k : ℝ)) / ((k - 1 : ℕ) : ℝ) =
                  (δ / 2) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) by ring]
            _ ≤ (δ / 2) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = δ := by ring
        have hmk_le_δ : (m : ℝ) / (k : ℝ) ≤ δ :=
          (div_le_div_of_nonneg_left (by positivity) hkm1_pos
            (by exact_mod_cast Nat.sub_le k 1)).trans hm_le_δ
        rw [hφ_zero _ ⟨by positivity, hmk_le_δ⟩, hφ_zero _ ⟨by positivity, hm_le_δ⟩]
        simp
      rw [hzero, abs_zero]
      have hθ_nn : 0 ≤ θ₁ + δ₁ / 2 := by linarith [hθ₁.1, hδ₁_pos]
      positivity
    · set a : ℝ := ((n - 1 : ℕ) : ℝ) / (k : ℝ)
      have ha_gt : δ / 2 < a := (lt_div_iff₀ hk_pos).mpr hlarge
      have ha_lt : a < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : n - 1 < k))
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ha_gt.le, ha_lt.le⟩
      have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
      have hainv_le : a⁻¹ ≤ 2 / δ := by
        rw [inv_eq_one_div, div_le_div_iff₀ ha_pos hδ_pos]
        linarith
      let F : ℝ → ℝ := fun x ↦ x * φ₁ x - (β - 1) * φ x
      let J : ℝ → ℝ := fun y ↦ ∫ z in y..1, φ z / z
      let g_ext : ℝ → ℝ := fun x ↦ F x * (1 + J (min (a⁻¹ * x) 1))
      have hF_bd : ∀ x ∈ Icc 0 1, |F x| ≤ M_F := fun x hx ↦ by
        have htri := abs_sub (x * φ₁ x) ((β - 1) * φ x)
        rw [abs_mul, abs_mul, abs_of_nonneg hx.1] at htri
        have h1 : x * |φ₁ x| ≤ 1 * M₁ :=
          mul_le_mul hx.2 (hb₁ x hx) (by positivity) zero_le_one
        have h2 : |β - 1| * |φ x| ≤ |β - 1| * M₀ :=
          mul_le_mul_of_nonneg_left (hb₀ x hx) (abs_nonneg _)
        dsimp [F, M_F]; linarith
      have hF_lip :
          ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |F y - F x| ≤ L_F * |y - x| := fun x hx y hy ↦ by
        rw [show F y - F x = φ₁ y * (y - x) + (φ₁ y - φ₁ x) * x - (β - 1) * (φ y - φ x) by
          dsimp [F]; ring]
        have htri1 := abs_sub (φ₁ y * (y - x) + (φ₁ y - φ₁ x) * x) ((β - 1) * (φ y - φ x))
        have htri2 := abs_add_le (φ₁ y * (y - x)) ((φ₁ y - φ₁ x) * x)
        rw [abs_mul] at htri1
        rw [abs_mul, abs_mul, abs_of_nonneg hx.1] at htri2
        have h1 : |φ₁ y| * |y - x| ≤ M₁ * |y - x| :=
          mul_le_mul_of_nonneg_right (hb₁ y hy) (abs_nonneg _)
        have h2 : |φ₁ y - φ₁ x| * x ≤ M₂ * |y - x| * 1 :=
          mul_le_mul (hlip₁ x hx y hy) hx.2 hx.1 (by positivity)
        have h3 : |β - 1| * |φ y - φ x| ≤ |β - 1| * (M₁ * |y - x|) :=
          mul_le_mul_of_nonneg_left (hlip₀ x hx y hy) (abs_nonneg _)
        dsimp [L_F]; linarith
      have hg_cont : ContinuousOn g_ext (Icc 0 1) := by
        have hF_cont : ContinuousOn F (Icc 0 1) :=
          (continuousOn_id.mul hφ₁_smooth.continuousOn).sub
            (continuousOn_const.mul hφ_smooth.continuousOn)
        have hmin_mem : ∀ x ∈ Icc (0 : ℝ) 1, min (a⁻¹ * x) 1 ∈ Icc (0 : ℝ) 1 := fun x hx ↦
          ⟨le_min (mul_nonneg (by positivity) hx.1) zero_le_one, min_le_right _ _⟩
        have hmin_cont : ContinuousOn (fun x ↦ min (a⁻¹ * x) 1) (Icc (0 : ℝ) 1) :=
          (continuousOn_const.mul continuousOn_id).inf continuousOn_const
        have hJ_comp : ContinuousOn (fun x ↦ J (min (a⁻¹ * x) 1)) (Icc 0 1) :=
          hJ_cont.comp hmin_cont hmin_mem
        exact hF_cont.mul (continuousOn_const.add hJ_comp)
      have hg_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |g_ext y - g_ext x| ≤ L_g * |y - x| := by
        intro x hx y hy
        have hmx : min (a⁻¹ * x) 1 ∈ Icc (0 : ℝ) 1 :=
          ⟨le_min (mul_nonneg (by positivity) hx.1) zero_le_one, min_le_right _ _⟩
        have hmy : min (a⁻¹ * y) 1 ∈ Icc (0 : ℝ) 1 :=
          ⟨le_min (mul_nonneg (by positivity) hy.1) zero_le_one, min_le_right _ _⟩
        have h1Jx : |1 + J (min (a⁻¹ * x) 1)| ≤ 1 + Mψ := by
          rw [abs_of_nonneg (by linarith [hJ_nn _ hmx])]
          linarith [hJ_ub _ hmx]
        have h1Jy : |1 + J (min (a⁻¹ * y) 1)| ≤ 1 + Mψ := by
          rw [abs_of_nonneg (by linarith [hJ_nn _ hmy])]
          linarith [hJ_ub _ hmy]
        have hJdiff : |(1 + J (min (a⁻¹ * y) 1)) - (1 + J (min (a⁻¹ * x) 1))| ≤
            (2 * Mψ / δ) * |y - x| := by
          rw [show (1 + J (min (a⁻¹ * y) 1)) - (1 + J (min (a⁻¹ * x) 1)) =
              J (min (a⁻¹ * y) 1) - J (min (a⁻¹ * x) 1) by ring, abs_sub_comm]
          calc |J (min (a⁻¹ * x) 1) - J (min (a⁻¹ * y) 1)|
              ≤ Mψ * |min (a⁻¹ * y) 1 - min (a⁻¹ * x) 1| := hlipJ _ hmx _ hmy
            _ ≤ Mψ * |a⁻¹ * y - a⁻¹ * x| :=
                mul_le_mul_of_nonneg_left (abs_min_sub_min_le _ _ _) hMψ
            _ = Mψ * a⁻¹ * |y - x| := by
                rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]; ring
            _ ≤ Mψ * (2 / δ) * |y - x| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hainv_le hMψ) (abs_nonneg _)
            _ = (2 * Mψ / δ) * |y - x| := by ring
        rw [show g_ext y - g_ext x =
            (F y - F x) * (1 + J (min (a⁻¹ * y) 1)) +
              F x * ((1 + J (min (a⁻¹ * y) 1)) - (1 + J (min (a⁻¹ * x) 1))) by
            dsimp [g_ext]; ring]
        have htri := abs_add_le
          ((F y - F x) * (1 + J (min (a⁻¹ * y) 1)))
          (F x * ((1 + J (min (a⁻¹ * y) 1)) - (1 + J (min (a⁻¹ * x) 1))))
        rw [abs_mul, abs_mul] at htri
        have h1 : |F y - F x| * |1 + J (min (a⁻¹ * y) 1)| ≤ L_F * |y - x| * (1 + Mψ) :=
          mul_le_mul (hF_lip x hx y hy) h1Jy (abs_nonneg _) (by positivity)
        have h2 : |F x| * |(1 + J (min (a⁻¹ * y) 1)) - (1 + J (min (a⁻¹ * x) 1))| ≤
            M_F * ((2 * Mψ / δ) * |y - x|) :=
          mul_le_mul (hF_bd x hx) hJdiff (abs_nonneg _) hM_F
        dsimp [L_g]; linarith
      have hriem := riemann_sum_Icc_sub_integral_le hg_cont (by omega : 1 ≤ k)
        (by omega : n - 1 ≤ k) (by positivity : 0 ≤ L_g / (k : ℝ)) fun x hx y hy hxy ↦ by
          calc |g_ext x - g_ext y| = |g_ext y - g_ext x| := abs_sub_comm _ _
            _ ≤ L_g * |y - x| := hg_lip x hx y hy
            _ ≤ L_g * (1 / (k : ℝ)) := by
                rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hxy hL_g
            _ = L_g / (k : ℝ) := by ring
      have hint_eq : ∫ x in (0 : ℝ)..a, g_ext x =
          ∫ x in (0 : ℝ)..a,
            (φ₁ x * x - (β - 1) * φ x) * (1 + ∫ z in (a⁻¹ * x)..1, φ z / z) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le ha_mem.1] at hx
        have hle1 : a⁻¹ * x ≤ 1 := by
          calc a⁻¹ * x ≤ a⁻¹ * a := mul_le_mul_of_nonneg_left hx.2 (by positivity)
            _ = 1 := inv_mul_cancel₀ ha_pos.ne'
        dsimp [g_ext, F, J]
        rw [min_eq_left hle1, mul_comm x (φ₁ x)]
      have hint_bd : |∫ x in (0 : ℝ)..a, g_ext x| ≤ θ₁ := by
        rw [hint_eq]; exact hθ₁_bd a ha_mem
      have hL_lt : L_g / (k : ℝ) < δ₁ / 6 := by
        have hgt := lt_of_ceil_add_two_le (by
          have := (le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
          omega : Nat.ceil (6 * L_g / δ₁) + 2 ≤ k)
        have hmul : 6 * L_g < (k : ℝ) * δ₁ := (div_lt_iff₀ hδ₁_pos).mp hgt
        rw [div_lt_iff₀ hk_pos]; linarith
      have hsum_cmp :
          |(1 / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1),
              (⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))) *
                (-(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ) -
            (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), g_ext ((m : ℝ) / (k : ℝ))| ≤
          δ₁ / 3 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hk_pos)]
        have hterm : ∀ m ∈ Finset.Icc 1 (n - 1),
            |(⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))) *
                (-(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ) -
              g_ext ((m : ℝ) / (k : ℝ))| ≤ δ₁ / 3 := fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          rcases lt_or_ge m K₁ with hmK₁ | hmK₁
          · have hgt : (K₁ : ℝ) / δ < (k - 1 : ℕ) := by
              have hceil := le_trans (le_max_left _ _)
                ((le_max_right _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans hn)))
              exact lt_of_ceil_add_two_le (by omega)
            have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
              rw [cast_sub_one_real (by omega)]
              linarith [show (4 : ℝ) < k by exact_mod_cast hk_gt_4]
            have hm_lt_δ : (m : ℝ) / ((k - 1 : ℕ) : ℝ) < δ := by
              have h1 := (div_lt_iff₀ hδ.1).mp hgt
              rw [div_lt_iff₀ hkm1_pos]
              have hm' : (m : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hmK₁.le
              linarith [mul_comm δ ((k - 1 : ℕ) : ℝ)]
            have hmk_lt_δ : (m : ℝ) / (k : ℝ) < δ :=
              (div_le_div_of_nonneg_left (by positivity) hkm1_pos
                (by exact_mod_cast Nat.sub_le k 1)).trans_lt hm_lt_δ
            have hmk_pos : 0 < (m : ℝ) / (k : ℝ) :=
              div_pos (by exact_mod_cast (by omega : 0 < m)) hk_pos
            have hp_z : ⟪pVec β φ K k, stdBasis m⟫_ℝ = 0 := by
              rw [inner_pVec_stdBasis β φ K hm.1 (by omega),
                hφ_zero _ ⟨by positivity, hmk_lt_δ.le⟩,
                hφ_zero _ ⟨by positivity, hm_lt_δ.le⟩]
              simp
            have hF_z : F ((m : ℝ) / (k : ℝ)) = 0 := by
              dsimp [F, φ₁]
              rw [derivWithin_eq_zero_of_eqOn_Icc hδ hφ_zero ⟨hmk_pos, hmk_lt_δ⟩,
                hφ_zero _ ⟨by positivity, hmk_lt_δ.le⟩]
              ring
            dsimp [g_ext]
            rw [hp_z, hF_z]
            simp only [mul_zero, zero_mul, sub_zero, abs_zero]
            positivity
          · have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
              rw [cast_sub_one_real (by omega)]; linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]
            have hm_mem : (m : ℝ) / ((n - 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
              div_nat_mem_Icc (by omega : 1 ≤ n - 1) hm.2
            have ha_inv_eq : a⁻¹ * ((m : ℝ) / (k : ℝ)) = (m : ℝ) / ((n - 1 : ℕ) : ℝ) := by
              dsimp [a]
              field_simp [hk_pos.ne', hnm1_pos.ne']
            have hg_eq : g_ext ((m : ℝ) / (k : ℝ)) =
                F ((m : ℝ) / (k : ℝ)) * (1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
              dsimp [g_ext]
              rw [ha_inv_eq, min_eq_left hm_mem.2]
            have hr_est : |⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1)) -
                (1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ)))| ≤ ε_r := by
              have h := hK₁ m hmK₁ (n - 1) hm.2
              rw [show ⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1)) -
                    (1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ))) =
                  (⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ -
                    (-qParam β (n - 1)) * (1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ)))) /
                    (-qParam β (n - 1)) by field_simp [hqm1_pos.ne']; ring,
                abs_div, abs_neg, abs_of_pos hqm1_pos]
              exact (div_le_iff₀ hqm1_pos).mpr h
            have hr_ub : |⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))| ≤
                Mψ + 2 := by
              have h1J : |1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ))| ≤ Mψ + 1 := by
                rw [abs_of_nonneg (by linarith [hJ_nn _ hm_mem])]
                linarith [hJ_ub _ hm_mem]
              calc |⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))|
                  = |(⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1)) -
                        (1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ)))) +
                      (1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ)))| := by congr 1; ring
                _ ≤ ε_r + (Mψ + 1) := (abs_add_le _ _).trans (add_le_add hr_est h1J)
                _ ≤ 1 + (Mψ + 1) := add_le_add (min_le_left _ _) le_rfl
                _ = Mψ + 2 := by ring
            have hp_est : |-(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ -
                F ((m : ℝ) / (k : ℝ))| ≤ η := by
              have hk_ge_Kp : K_p ≤ k := by
                have := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
                omega
              have hp := hK_p k hk_ge_Kp m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
              rw [show -(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ - F ((m : ℝ) / (k : ℝ)) =
                  -(k : ℝ) ^ 2 *
                    (⟪pVec β φ K k, stdBasis m⟫_ℝ - (-1 / (k : ℝ) ^ 2) * F ((m : ℝ) / (k : ℝ))) by
                    field_simp [hk_pos.ne']; ring,
                abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hk_pos)]
              calc (k : ℝ) ^ 2 *
                      |⟪pVec β φ K k, stdBasis m⟫_ℝ -
                        (-1 / (k : ℝ) ^ 2) * F ((m : ℝ) / (k : ℝ))|
                  ≤ (k : ℝ) ^ 2 * (η / (k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hp (by positivity)
                _ = η := by field_simp [hk_pos.ne']
            have hF_m : |F ((m : ℝ) / (k : ℝ))| ≤ M_F :=
              hF_bd _ (div_nat_mem_Icc (by omega : 1 ≤ k) (by omega : m ≤ k))
            set r_m : ℝ := ⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))
            set p_m : ℝ := -(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ
            set J_m : ℝ := 1 + J ((m : ℝ) / ((n - 1 : ℕ) : ℝ))
            set F_m : ℝ := F ((m : ℝ) / (k : ℝ))
            rw [hg_eq, show r_m * p_m - F_m * J_m = r_m * (p_m - F_m) + (r_m - J_m) * F_m by ring]
            have ht1 : |r_m * (p_m - F_m)| ≤ δ₁ / 6 := by
              rw [abs_mul]
              calc |r_m| * |p_m - F_m| ≤ (Mψ + 2) * η :=
                    mul_le_mul hr_ub hp_est (abs_nonneg _) (by positivity)
                _ = δ₁ / 6 := by dsimp [η]; field_simp [(show Mψ + 2 ≠ 0 by positivity)]
            have ht2 : |(r_m - J_m) * F_m| ≤ δ₁ / 6 := by
              rw [abs_mul]
              calc |r_m - J_m| * |F_m| ≤ ε_r * M_F :=
                    mul_le_mul hr_est hF_m (abs_nonneg _) hε_r_pos.le
                _ ≤ ((δ₁ / 6) / (M_F + 1)) * M_F :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) hM_F
                _ ≤ ((δ₁ / 6) / (M_F + 1)) * (M_F + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = δ₁ / 6 := by field_simp [(show M_F + 1 ≠ 0 by linarith)]
            linarith [abs_add_le (r_m * (p_m - F_m)) ((r_m - J_m) * F_m)]
        have hsum_le :
            |∑ m ∈ Finset.Icc 1 (n - 1),
              ((⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))) *
                (-(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ) -
              g_ext ((m : ℝ) / (k : ℝ)))| ≤ (k : ℝ) * (δ₁ / 3) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : n - 1 + 1 - 1 ≤ k)) (by positivity)
        calc (1 / (k : ℝ)) * |∑ m ∈ Finset.Icc 1 (n - 1), _|
            ≤ (1 / (k : ℝ)) * ((k : ℝ) * (δ₁ / 3)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = δ₁ / 3 := by field_simp [hk_pos.ne']
      have hfactor :
          ⟪rSeq β φ K (n - 1), pVec β φ K k⟫_ℝ =
            (qParam β (n - 1) / (k : ℝ)) *
              ((1 / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1),
                (⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))) *
                  (-(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ)) := by
        rw [inner_rSeq_pVec_eq_sum β φ K hK2 hnK hkn, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        field_simp [hqm1_pos.ne', hk_pos.ne']
      set S_act : ℝ := (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1),
        (⟪rSeq β φ K (n - 1), stdBasis m⟫_ℝ / (-qParam β (n - 1))) *
          (-(k : ℝ) ^ 2 * ⟪pVec β φ K k, stdBasis m⟫_ℝ)
      set S_g : ℝ := (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 (n - 1), g_ext ((m : ℝ) / (k : ℝ))
      set I_g : ℝ := ∫ x in (0 : ℝ)..a, g_ext x
      have hS_act_bd : |S_act| ≤ θ₁ + δ₁ / 2 := by
        have htri1 := abs_add_le (S_act - S_g) (S_g - I_g + I_g)
        have htri2 := abs_add_le (S_g - I_g) I_g
        rw [show S_act = (S_act - S_g) + ((S_g - I_g) + I_g) by ring]
        linarith [hriem]
      rw [hfactor, abs_mul, abs_of_pos (div_pos hqm1_pos hk_pos), div_mul_eq_mul_div,
        mul_comm (qParam β (n - 1))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hS_act_bd hqm1_pos.le) hk_pos.le
  calc |⟪rSeq β φ K (n - 1), pVec β φ K k⟫_ℝ|
      ≤ (θ₁ + δ₁ / 2) * qParam β (n - 1) / (k : ℝ) := hcore
    _ ≤ (θ₁ + δ₁ / 2) * ((1 + δ₁ / 2) * qParam β n) / (k : ℝ) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq_ratio (by linarith [hθ₁.1, hδ₁_pos])) hk_pos.le
    _ = ((1 - δ₁ - 3 * δ₁ ^ 2 / 4) * qParam β n) / (k : ℝ) := by
        have hθ_eq : θ₁ = 1 - 2 * δ₁ := by dsimp [δ₁]; ring
        rw [hθ_eq]; ring
    _ ≤ (1 - δ₁) * qParam β n / (k : ℝ) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ₁]) hq_pos.le) hk_pos.le

/-! ### 5. Main Proposition for `k > n` -/

/-- For `k > n` sufficiently large, `|⟪r_{n-1}, d_k⟫| < q_n`. -/
theorem inner_rSeq_dSeq_gt {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β))
    (hφ_ineq1 : sSup ((fun a : ℝ ↦
      |∫ x in (0 : ℝ)..a, (deriv φ x * x - (β - 1) * φ x) *
        (1 + ∫ z in (a⁻¹ * x)..1, φ z / z)|) '' Icc 0 1) < 1)
    {K : ℕ} (hK2 : 2 ≤ K) (hcond : ∀ n ≥ K, stepConditions β φ K n)
    (hα_nonneg : ∀ n ≥ K, 0 ≤ alphaSeq β φ K n)
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1)) :
    ∃ N ≥ K, ∀ n ≥ N, ∀ k > n, |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n := by
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨hα, hα_rat, hr_coeff⟩ :=
    bar_alpha_lemma hβ₀ hβ₁ hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ hφ_eq1 hK2 hcond hα_nonneg hξ
  obtain ⟨θ₁, hθ₁, hθ₁_bd⟩ := exists_sup_bound_of_ineq1 hφ_smooth hφ_nonneg hδ hφ_zero hφ_ineq1
  obtain ⟨N₁, hN₁, hp_bd⟩ :=
    inner_rSeq_pVec_bound hβ₁ hφ_smooth hφ_nonneg hδ hφ_zero hθ₁ hθ₁_bd hK2 hα hα_rat hr_coeff
  set δ₁ : ℝ := (1 - θ₁) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [hθ₁.2]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (isLittleO_iff.mp (inductive_factor_asymptotics hβ₁) (half_pos hδ₁_pos))
  set N : ℕ := max N₁ (max N₂ 3)
  have hNK : K ≤ N := le_trans (le_max_left K 4) (hN₁.trans (le_max_left _ _))
  refine ⟨N, hNK, fun n hn k hkn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hstep : ∀ d : ℕ, |⟪rSeq β φ K (n - 1), dSeq β φ K (n + d)⟫_ℝ| ≤ qParam β n →
      |⟪rSeq β φ K (n - 1), dSeq β φ K (n + d + 1)⟫_ℝ| < qParam β n := by
    intro d ih
    set m : ℕ := n + d + 1
    have hm_gt : n < m := by omega
    have hm3 : 3 ≤ m := by
      have := (le_max_right N₂ 3).trans ((le_max_right N₁ _).trans hn)
      omega
    have hm_pos : (0 : ℝ) < m := by positivity
    have hq_pos : 0 < qParam β n := qParam_pos hβ₁ (by omega : 1 ≤ n)
    set c_m : ℝ := ((gammaParam β (m - 1))⁻¹ - qParam β (m - 1)) * gammaParam β m
    have hc_nn : 0 ≤ c_m := by
      dsimp [c_m]
      rw [inductive_factor_eq_quotient_mul hβ₁ hm3]
      exact mul_nonneg
        (div_nonneg (gammaParam_pos hβ₁ (by omega)).le (gammaParam_pos hβ₁ (by omega)).le)
        (div_nonneg (qParam_pos hβ₁ (by omega)).le (qParam_pos hβ₁ (by omega)).le)
    have hc_ub : c_m ≤ 1 - (1 - δ₁ / 2) / (m : ℝ) := by
      have h := hN₂ m (by
        have := (le_max_left N₂ 3).trans ((le_max_right N₁ _).trans hn)
        omega)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hm_pos] at h
      have h1 := (abs_le.mp h).2
      have hinv : (m : ℝ)⁻¹ = 1 / (m : ℝ) := inv_eq_one_div _
      dsimp [c_m] at h1 ⊢
      linarith [show (1 - (m : ℝ)⁻¹) + (δ₁ / 2) * (m : ℝ)⁻¹ = 1 - (1 - δ₁ / 2) / (m : ℝ) by
        rw [hinv]; ring]
    have hind := inner_rSeq_dSeq_inductive_gt hβ₁ φ hK2 (by omega : K ≤ n) hm_gt
    rw [← pVec_def] at hind
    have hc_eq : ((gammaParam β (n + d))⁻¹ - qParam β (n + d)) * gammaParam β m = c_m := by
      dsimp [c_m]
      rw [show m - 1 = n + d by omega]
    rw [show m - 1 = n + d by omega, hc_eq] at hind
    have hpm := hp_bd n hn1 m hm_gt
    have htri := abs_add_le
      (c_m * ⟪rSeq β φ K (n - 1), dSeq β φ K (n + d)⟫_ℝ)
      ⟪rSeq β φ K (n - 1), pVec β φ K m⟫_ℝ
    rw [← hind, abs_mul, abs_of_nonneg hc_nn] at htri
    have h1 : c_m * |⟪rSeq β φ K (n - 1), dSeq β φ K (n + d)⟫_ℝ| ≤
        (1 - (1 - δ₁ / 2) / (m : ℝ)) * qParam β n :=
      mul_le_mul hc_ub ih (abs_nonneg _) (hc_nn.trans hc_ub)
    have hdrop : 0 < (δ₁ / 2) * (qParam β n / (m : ℝ)) := by positivity
    linarith [show (1 - (1 - δ₁ / 2) / (m : ℝ)) * qParam β n + (1 - δ₁) * qParam β n / (m : ℝ) =
      qParam β n - (δ₁ / 2) * (qParam β n / (m : ℝ)) by ring]
  have hstrong : ∀ d : ℕ, |⟪rSeq β φ K (n - 1), dSeq β φ K (n + d)⟫_ℝ| ≤ qParam β n := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, (stepConditions_iff.mp (hcond n (by omega))).2.1,
        abs_of_pos (qParam_pos hβ₁ (by omega : 1 ≤ n))]
    | succ d ih => exact (hstep d ih).le
  obtain ⟨d, rfl⟩ : ∃ d, k = n + d + 1 := ⟨k - n - 1, by omega⟩
  exact hstep d (hstrong d)

end Papers.arxiv_2307_07679

end
