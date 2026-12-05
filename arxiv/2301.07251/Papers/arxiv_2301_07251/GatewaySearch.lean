module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichen Xie, Christino Tamon, "No Infinite
   Tail Beats Optimal Spatial Search", arXiv:2301.07251, https://arxiv.org/abs/2301.07251, DOI:
   https://doi.org/10.1103/PhysRevA.107.032416. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07251.LollipopSearch

import Mathlib.Topology.Order.IntermediateValue

/-!
# Oracle at the Edge of Infinity and Oblivious Spatial Search (Section 4)

Formalization of Section 4 (, `main.tex:479-556`) of Weichen Xie and
Christino Tamon, *No Infinite Tail Beats Optimal Spatial Search* (`arXiv:2301.07251`): when the
oracle is placed at the attachment (gateway) vertex `n - 1` of the infinite lollipop `ℒ_n(γ)`, the
invariant subspace reduces `H` to a rank-2 Jacobi operator whose cubic Jost polynomial yields the
same asymptotic optimal search time `t = π / (2 √n)` and fidelity `1 + o(1)`. Combining Section 3
(via clique automorphisms) and Section 4 establishes oblivious optimal spatial search for every
target vertex `w < n`.

## Main definitions

* `Papers.arxiv_2301_07251.gatewayJacobi`: the reduced rank-2 eventually-free Jacobi operator `Ĥ`
  for `ℒ_n(γ)` with oracle at the gateway vertex `n - 1` (`main.tex:509-527`).
* `Papers.arxiv_2301_07251.gatewaySubspaceIso`: the linear isometry `ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℕ)` onto
  the invariant subspace `𝒮 = span{ẽ_{n-1}, ẽ_n, ...}` (`main.tex:503-508`).
* `Papers.arxiv_2301_07251.gatewayJostScaledPoly`: the rescaled cubic Jost polynomial
  `√(n - 1) · y_0(x)` (`main.tex:530-531`).
* `Papers.arxiv_2301_07251.lollipopSwapIso`: graph automorphism of `infiniteLollipop n` swapping
  vertex `0` and any non-gateway clique vertex `w < n - 1`.

## Main results

* `Papers.arxiv_2301_07251.lollipopHamiltonian_gateway_subspaceIso`: exact intertwining
  `H (Ψ f) = Ψ (Ĥ f)` for the gateway oracle.
* `Papers.arxiv_2301_07251.gatewayJacobi_jostPolys`: explicit formulas for `y_k, y_1, y_0`
  (`main.tex:530-534`).
* `Papers.arxiv_2301_07251.gateway_jost_root_exists`: sharp root localization
  `x_± = 1/n ± 1/n^{3/2} + O(1/n²)` (`main.tex:535-538`).
* `Papers.arxiv_2301_07251.thm_gateway_lollipop_tendsto_one`: `|⟨e_{n-1}, e^{-itH} z_1⟩| → 1` at
  `t = π / (2 √n)` when `γ = n + O(1)` (`main.tex:549`).
* `Papers.arxiv_2301_07251.thm_lollipop_oblivious_tendsto_one`: oblivious optimal spatial search
  with fidelity `→ 1` at `t = π / (2 √n)` for any sequence of target vertices `w n < n`
  (`main.tex:485-488`).
* `Papers.arxiv_2301_07251.hasOptimalSpatialSearch_completeGraph_withTail`: `K_n(P_∞)` satisfies
  `HasOptimalSpatialSearch` (`main.tex:255-265`).
-/

public section
noncomputable section

open Complex Filter Polynomial Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2301_07251

/-! ### 1. Rank-2 Jacobi Reduction for the Gateway Oracle (`main.tex:490-527`) -/

/-- The reduced rank-2 eventually-free Jacobi operator `Ĥ` for `ℒ_n(γ)` when the oracle sits at
the attachment vertex `n - 1` (`main.tex:509-527`). -/
def gatewayJacobi (n : ℕ) (γ : ℝ) (hn : 2 ≤ n) : EventuallyFreeJacobi where
  a
    | 0 => Real.sqrt ((n : ℝ) - 1)
    | _ + 1 => 1
  b
    | 0 => (n : ℝ) - 2
    | 1 => γ
    | _ + 2 => 0
  a_pos k := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    match k with
    | 0 => exact Real.sqrt_pos.mpr hn1
    | _ + 1 => exact zero_lt_one
  eventually_free := ⟨2, fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    exact ⟨rfl, rfl⟩⟩

/-- Leading entries of `gatewayJacobi n γ hn`. -/
theorem gatewayJacobi_entries {n : ℕ} {γ : ℝ} (hn : 2 ≤ n) :
    (gatewayJacobi n γ hn).a 0 = Real.sqrt ((n : ℝ) - 1) ∧
    (gatewayJacobi n γ hn).b 0 = (n : ℝ) - 2 ∧
    (gatewayJacobi n γ hn).b 1 = γ :=
  ⟨rfl, rfl, rfl⟩

/-- Coordinate formula for the invariant-subspace isometry `Ψ : ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℕ)` onto
`𝒮 = span{ẽ_{n-1}, ẽ_n, ...}` (`main.tex:503-508`). -/
def gatewaySubspaceFun (n : ℕ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j < n - 1 then
    ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * f 0
  else
    f (j - (n - 1) + 1)

/-- Linear isometry `Ψ : ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℕ)` onto `𝒮 = span{ẽ_{n-1}, ẽ_n, ...}`
(`main.tex:503-508`). -/
def gatewaySubspaceIso (n : ℕ) (hn : 2 ≤ n) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨gatewaySubspaceFun n (f : ℕ → ℂ), by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (gatewaySubspaceFun n (f : ℕ → ℂ)) 2
    rw [memℓp_gen_iff h2]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable (fun k : ℕ ↦ ‖(f : ℕ → ℂ) k‖ ^ (2 : ℕ)) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
    rw [← summable_nat_add_iff (n - 1)]
    refine ((summable_nat_add_iff 1).mpr hf).congr fun m ↦ ?_
    have hlt : ¬ m + (n - 1) < n - 1 := by omega
    have hidx : m + (n - 1) - (n - 1) + 1 = m + 1 := by omega
    simp only [gatewaySubspaceFun, hlt, hidx, ↓reduceIte]⟩
  map_add' f g := by
    ext j
    simp only [lp.coeFn_add, Pi.add_apply, gatewaySubspaceFun]
    split_ifs <;> ring
  map_smul' c f := by
    ext j
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, gatewaySubspaceFun]
    split_ifs <;> ring
  norm_map' f := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable (fun k : ℕ ↦ ‖(f : ℕ → ℂ) k‖ ^ (2 : ℕ)) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
    have hg : Summable (fun j : ℕ ↦ ‖gatewaySubspaceFun n (f : ℕ → ℂ) j‖ ^ (2 : ℕ)) := by
      rw [← summable_nat_add_iff (n - 1)]
      refine ((summable_nat_add_iff 1).mpr hf).congr fun m ↦ ?_
      have hlt : ¬ m + (n - 1) < n - 1 := by omega
      have hidx : m + (n - 1) - (n - 1) + 1 = m + 1 := by omega
      simp only [gatewaySubspaceFun, hlt, hidx, ↓reduceIte]
    change ∑' j : ℕ, ‖gatewaySubspaceFun n (f : ℕ → ℂ) j‖ ^ (2 : ℕ) =
      ∑' k : ℕ, ‖(f : ℕ → ℂ) k‖ ^ (2 : ℕ)
    rw [← hg.sum_add_tsum_nat_add (n - 1), ← hf.sum_add_tsum_nat_add 1]
    have hhead : ∑ j ∈ Finset.range (n - 1), ‖gatewaySubspaceFun n (f : ℕ → ℂ) j‖ ^ (2 : ℕ) =
        ‖(f : ℕ → ℂ) 0‖ ^ (2 : ℕ) := by
      have hcongr : ∀ j ∈ Finset.range (n - 1),
          ‖gatewaySubspaceFun n (f : ℕ → ℂ) j‖ ^ (2 : ℕ) =
            ((n : ℝ) - 1)⁻¹ * ‖(f : ℕ → ℂ) 0‖ ^ (2 : ℕ) := by
        intro j hj
        have hlt : j < n - 1 := Finset.mem_range.mp hj
        simp only [gatewaySubspaceFun, hlt, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hn1), mul_pow, inv_pow,
          Real.sq_sqrt (le_of_lt hn1)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn1), one_mul]
    have htail : ∑' m : ℕ, ‖gatewaySubspaceFun n (f : ℕ → ℂ) (m + (n - 1))‖ ^ (2 : ℕ) =
        ∑' m : ℕ, ‖(f : ℕ → ℂ) (m + 1)‖ ^ (2 : ℕ) := by
      refine tsum_congr fun m ↦ ?_
      have hlt : ¬ m + (n - 1) < n - 1 := by omega
      have hidx : m + (n - 1) - (n - 1) + 1 = m + 1 := by omega
      simp only [gatewaySubspaceFun, hlt, hidx, ↓reduceIte]
    rw [hhead, htail, Finset.sum_range_one]

/-- Coordinatewise formula for `gatewaySubspaceIso`. -/
theorem gatewaySubspaceIso_apply {n : ℕ} (hn : 2 ≤ n) (f : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (gatewaySubspaceIso n hn f : ℕ → ℂ) j = gatewaySubspaceFun n (f : ℕ → ℂ) j := by
  rfl

/-- Exact inner product of the gateway target state `e_{n-1}` with `Ψ v`. -/
theorem inner_basisVec_gatewaySubspaceIso {n : ℕ} (hn : 2 ≤ n)
    (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪basisVec (n - 1), gatewaySubspaceIso n hn v⟫_ℂ = (v : ℕ → ℂ) 1 := by
  rw [inner_basisVec_left, gatewaySubspaceIso_apply]
  simp [gatewaySubspaceFun]

/-- Exact representation of `z_1` inside `range (gatewaySubspaceIso n hn)` (`main.tex:504`). -/
theorem lollipopInitVec_eq_gatewaySubspaceIso {n : ℕ} (hn : 2 ≤ n) :
    lollipopInitVec n = gatewaySubspaceIso n hn
      ((Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ) • basisVec 0 +
        ((Real.sqrt (n : ℝ))⁻¹ : ℂ) • basisVec 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcancel : ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) *
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ) = ((Real.sqrt (n : ℝ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Real.sqrt_div (le_of_lt hn1)]
    congr 1
    have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
    field_simp [hs1]
  ext j
  rw [lollipopInitVec_apply, gatewaySubspaceIso_apply]
  simp only [gatewaySubspaceFun, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, basisVec_apply]
  by_cases hjn1 : j < n - 1
  · have hjn : j < n := by omega
    simp only [hjn1, hjn, ↓reduceIte, zero_ne_one, mul_zero, add_zero, mul_one]
    exact hcancel.symm
  · by_cases hjeq : j = n - 1
    · subst hjeq
      have hjn : n - 1 < n := by omega
      simp only [hjn1, hjn, ↓reduceIte, Nat.sub_self, zero_add, one_ne_zero, mul_zero, mul_one]
    · have hnot : ¬ j < n := by omega
      have hne0 : j - (n - 1) + 1 ≠ 0 := by omega
      have hne1 : j - (n - 1) + 1 ≠ 1 := by omega
      simp only [hjn1, hnot, hne0, hne1, ↓reduceIte, mul_zero, add_zero]

/-- Exact inner product of `Ψ v` with the initial state `z_1`. -/
theorem inner_gatewaySubspaceIso_initVec {n : ℕ} (hn : 2 ≤ n)
    (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪gatewaySubspaceIso n hn v, lollipopInitVec n⟫_ℂ =
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ) * (starRingEnd ℂ) ((v : ℕ → ℂ) 0) +
        ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (starRingEnd ℂ) ((v : ℕ → ℂ) 1) := by
  rw [lollipopInitVec_eq_gatewaySubspaceIso hn, LinearIsometry.inner_map_map]
  simp only [inner_add_right, inner_smul_right, inner_basisVec_right, Complex.star_def]

/-- **Exact intertwining identity (`main.tex:508-527`)**: for the gateway oracle at vertex `n - 1`,
the subspace `𝒮 = range (Ψ)` is `H`-invariant and `H ∘ Ψ = Ψ ∘ Ĥ`, where
`Ĥ = (gatewayJacobi n γ hn).toOp`. -/
theorem lollipopHamiltonian_gateway_subspaceIso {n : ℕ} {γ : ℝ} (hn : 2 ≤ n)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lollipopHamiltonian n γ (n - 1) (gatewaySubspaceIso n hn f) =
      gatewaySubspaceIso n hn ((gatewayJacobi n γ hn).toOp f) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
  have hsq1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (le_of_lt hn1)
  have hsum_n1 : ∑ k ∈ Finset.range (n - 1), (gatewaySubspaceIso n hn f : ℕ → ℂ) k =
      (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 0 := by
    have hcongr : ∀ k ∈ Finset.range (n - 1),
        (gatewaySubspaceIso n hn f : ℕ → ℂ) k = ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * (f : ℕ → ℂ) 0 :=
      fun k hk ↦ by simp [gatewaySubspaceIso_apply, gatewaySubspaceFun, Finset.mem_range.mp hk]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcast : ((n - 1 : ℕ) : ℂ) = (((n : ℝ) - 1 : ℝ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rfl
    rw [hcast, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp [hs1]
    exact hsq1.symm
  have hsum_n : ∑ k ∈ Finset.range n, (gatewaySubspaceIso n hn f : ℕ → ℂ) k =
      (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 0 + (f : ℕ → ℂ) 1 := by
    have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      rw [← Finset.range_add_one, show n - 1 + 1 = n by omega]
    rw [hrange, Finset.sum_insert (by simp [Finset.mem_range]), add_comm, hsum_n1]
    congr 1
    simp [gatewaySubspaceIso_apply, gatewaySubspaceFun]
  ext j
  rw [lollipopHamiltonian_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lollipopAdjOp_apply hn, rankOneProj_apply_coord, gatewaySubspaceIso_apply]
  by_cases hj1 : j < n - 1
  · have hne : j ≠ n - 1 := by omega
    simp only [hj1, hne, ↓reduceIte, mul_zero, add_zero]
    rw [hsum_n]
    simp only [gatewaySubspaceIso_apply, gatewaySubspaceFun, hj1, ↓reduceIte,
      EventuallyFreeJacobi.toOp_apply_zero, gatewayJacobi]
    have hc0 : Real.sqrt ((n : ℝ) - 1) - (Real.sqrt ((n : ℝ) - 1))⁻¹ =
        (Real.sqrt ((n : ℝ) - 1))⁻¹ * ((n : ℝ) - 2) := by
      field_simp [hs1]; linarith [hsq1]
    have hc1 : (1 : ℝ) = (Real.sqrt ((n : ℝ) - 1))⁻¹ * Real.sqrt ((n : ℝ) - 1) :=
      (inv_mul_cancel₀ hs1).symm
    have hc0_c : (Real.sqrt ((n : ℝ) - 1) : ℂ) - ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) =
        ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * (((n : ℝ) - 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv]; exact_mod_cast hc0
    have hc1_c : (1 : ℂ) = ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * (Real.sqrt ((n : ℝ) - 1) : ℂ) := by
      rw [← Complex.ofReal_inv]; exact_mod_cast hc1
    linear_combination (f : ℕ → ℂ) 0 * hc0_c + (f : ℕ → ℂ) 1 * hc1_c
  · by_cases hj2 : j = n - 1
    · subst hj2
      have hidx : n - (n - 1) + 1 = 2 := by omega
      have hn_nlt : ¬ n < n - 1 := by omega
      simp only [hj1, ↓reduceIte]
      rw [hsum_n1]
      simp only [gatewaySubspaceIso_apply, gatewaySubspaceFun, hj1, hn_nlt, ↓reduceIte,
        Nat.sub_self, zero_add, hidx, EventuallyFreeJacobi.toOp_apply_succ, gatewayJacobi,
        Complex.ofReal_one, one_mul]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = n + m := ⟨j - n, by omega⟩
      have hjm1_nlt : ¬ n + m - 1 < n - 1 := by omega
      have hjp1_nlt : ¬ n + m + 1 < n - 1 := by omega
      have hidx0 : n + m - (n - 1) + 1 = m + 2 := by omega
      have hidx1 : n + m - 1 - (n - 1) + 1 = m + 1 := by omega
      have hidx2 : n + m + 1 - (n - 1) + 1 = m + 3 := by omega
      simp only [hj1, hj2, hjm1_nlt, hjp1_nlt, ↓reduceIte, mul_zero, add_zero,
        gatewaySubspaceIso_apply, gatewaySubspaceFun, hidx0, hidx1, hidx2]
      rw [EventuallyFreeJacobi.toOp_apply_succ]
      simp only [gatewayJacobi, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero]

/-! ### 2. Explicit Jost Polynomials and Root Localization (`main.tex:528-542`) -/

/-- The rescaled cubic Jost polynomial `√(n - 1) · y_0(x)` (`main.tex:530-531`). -/
def gatewayJostScaledPoly (n : ℕ) (γ : ℝ) : Polynomial ℝ :=
  Polynomial.C (-γ) * Polynomial.X ^ 3 +
  Polynomial.C (((n : ℝ) - 2) * (γ - 1)) * Polynomial.X ^ 2 +
  Polynomial.C (2 - (n : ℝ) - γ) * Polynomial.X + 1

/-- Explicit evaluation of `gatewayJostScaledPoly n γ` at `x : ℝ`. -/
theorem gatewayJostScaledPoly_eval (n : ℕ) (γ x : ℝ) :
    (gatewayJostScaledPoly n γ).eval x =
      -γ * x ^ 3 + ((n : ℝ) - 2) * (γ - 1) * x ^ 2 + (2 - (n : ℝ) - γ) * x + 1 := by
  simp [gatewayJostScaledPoly]

/-- Explicit Jost polynomials `y_k(x)` (`k ≥ 2`), `y_1(x)`, and `y_0(x)` for `gatewayJacobi`
(`main.tex:530-534`). -/
theorem gatewayJacobi_jostPolys {n : ℕ} {γ : ℝ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 2 ≤ k → (gatewayJacobi n γ hn).jostPoly k = Polynomial.X ^ k) ∧
    (gatewayJacobi n γ hn).jostPoly 1 =
      Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) *
        (Polynomial.X - Polynomial.C γ * Polynomial.X ^ 2) ∧
    (gatewayJacobi n γ hn).jostFunction =
      Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * gatewayJostScaledPoly n γ := by
  let J := gatewayJacobi n γ hn
  have hcut : ∀ m, 2 ≤ m → J.a m = 1 ∧ J.b m = 0 := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm]
    exact ⟨rfl, rfl⟩
  have hdivX_pow : ∀ k : ℕ, (Polynomial.X ^ (k + 1) : Polynomial ℝ).divX = Polynomial.X ^ k := by
    intro k; ext i; simp [Polynomial.coeff_divX, Polynomial.coeff_X_pow]
  have hy3 : ∀ k : ℕ, 3 ≤ k → J.jostPoly k = Polynomial.X ^ k := fun k hk ↦
    J.jostPoly_eq_X_pow_of_cutoff hcut (by omega)
  have hy2 : J.jostPoly 2 = Polynomial.X ^ 2 := by
    rw [J.jostPoly_recurrence 2, hy3 3 (by omega), hy3 4 (by omega), hdivX_pow 2,
      EventuallyFreeJacobi.aExt_succ]
    change Polynomial.C (1 : ℝ)⁻¹ *
        (Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C 0) * Polynomial.X ^ 3 -
          Polynomial.C 1 * Polynomial.X ^ 4) = Polynomial.X ^ 2
    simp only [inv_one, map_one, one_mul, map_zero, sub_zero]
    ring
  have hyk : ∀ k : ℕ, 2 ≤ k → J.jostPoly k = Polynomial.X ^ k := fun k hk ↦ by
    by_cases h2 : k = 2
    · subst h2; exact hy2
    · exact hy3 k (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
  have hsq1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (le_of_lt hn1)
  have hy1 : J.jostPoly 1 =
      Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) *
        (Polynomial.X - Polynomial.C γ * Polynomial.X ^ 2) := by
    rw [J.jostPoly_recurrence 1, hyk 2 (by omega), hyk 3 (by omega), hdivX_pow 1,
      EventuallyFreeJacobi.aExt_succ]
    change Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) *
        (Polynomial.X ^ 1 + (Polynomial.X - Polynomial.C γ) * Polynomial.X ^ 2 -
          Polynomial.C 1 * Polynomial.X ^ 3) = _
    simp only [pow_one, map_one, one_mul]
    ring
  have hy0 : J.jostFunction =
      Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * gatewayJostScaledPoly n γ := by
    rw [EventuallyFreeJacobi.jostFunction_eq_jostPoly_zero, J.jostPoly_recurrence 0, hy1,
      hyk 2 (by omega), EventuallyFreeJacobi.aExt_zero, inv_one, map_one, one_mul]
    let p : ℝ := (Real.sqrt ((n : ℝ) - 1))⁻¹
    have hdiv1 : (Polynomial.C p * (Polynomial.X - Polynomial.C γ * Polynomial.X ^ 2)).divX =
        Polynomial.C p * (1 - Polynomial.C γ * Polynomial.X) := by
      ext i
      simp only [Polynomial.coeff_divX, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      rcases i with _ | _ | i <;> simp
    rw [hdiv1]
    have ha0 : J.a 0 = p * ((n : ℝ) - 1) := by
      change Real.sqrt ((n : ℝ) - 1) = (Real.sqrt ((n : ℝ) - 1))⁻¹ * ((n : ℝ) - 1)
      field_simp [hs1]; exact hsq1
    have hJb0 : J.b 0 = (n : ℝ) - 2 := rfl
    rw [ha0, hJb0]
    unfold gatewayJostScaledPoly
    change Polynomial.C p * (1 - Polynomial.C γ * Polynomial.X) +
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) *
          (Polynomial.C p * (Polynomial.X - Polynomial.C γ * Polynomial.X ^ 2)) -
        Polynomial.C (p * ((n : ℝ) - 1)) * Polynomial.X ^ 2 =
      Polynomial.C p *
        (Polynomial.C (-γ) * Polynomial.X ^ 3 +
          Polynomial.C (((n : ℝ) - 2) * (γ - 1)) * Polynomial.X ^ 2 +
          Polynomial.C (2 - (n : ℝ) - γ) * Polynomial.X + 1)
    simp only [map_mul, map_sub, map_neg, map_one, map_ofNat]
    ring
  exact ⟨hyk, hy1, hy0⟩

private theorem gateway_scaled_poly_shift_bound {s c β K C : ℝ} (hC : 0 ≤ C) (hc : |c| ≤ C)
    (hβ : β = 1 ∨ β = -1) (hK : |K| ≤ C + 5) (hs : 1 ≤ s) :
    |s ^ 12 * (-(s ^ 2 + c) * ((s ^ 2 + β * s + K) / s ^ 4) ^ 3 +
        (s ^ 2 - 2) * (s ^ 2 + c - 1) * ((s ^ 2 + β * s + K) / s ^ 4) ^ 2 +
        (2 - s ^ 2 - (s ^ 2 + c)) * ((s ^ 2 + β * s + K) / s ^ 4) + 1) -
      β * (2 * K + c - 4) * s ^ 9| ≤ 120 * (C + 6) ^ 4 * s ^ 8 := by
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  let u : ℝ := s ^ 2 + β * s + K
  have hclear :
      s ^ 12 * (-(s ^ 2 + c) * (u / s ^ 4) ^ 3 +
        (s ^ 2 - 2) * (s ^ 2 + c - 1) * (u / s ^ 4) ^ 2 +
        (2 - s ^ 2 - (s ^ 2 + c)) * (u / s ^ 4) + 1) =
      -(s ^ 2 + c) * u ^ 3 +
      (s ^ 2 - 2) * (s ^ 2 + c - 1) * s ^ 4 * u ^ 2 +
      (2 - s ^ 2 - (s ^ 2 + c)) * s ^ 8 * u + s ^ 12 := by
    field_simp [hs0]
  let r8 := (-2 - 4 * K + K ^ 2 - c + c * K) * s ^ 8
  let r7 := (β - 6 * β * K - 4 * β * c + 2 * β * c * K) * s ^ 7
  let r6 := (-1 + K - 3 * K ^ 2 - 3 * c - 4 * c * K + c * K ^ 2) * s ^ 6
  let r5 := (-β - 2 * β * K - 3 * β * c - 4 * β * c * K) * s ^ 5
  let r4 := (-3 * K - K ^ 2 - 3 * c - 3 * c * K - 2 * c * K ^ 2) * s ^ 4
  let r3 := (-3 * β * K ^ 2 - β * c - 6 * β * c * K) * s ^ 3
  let r2 := (-K ^ 3 - 3 * c * K - 3 * c * K ^ 2) * s ^ 2
  let r1 := (-3 * β * c * K ^ 2) * s
  let r0 := -c * K ^ 3
  have hpoly :
      -(s ^ 2 + c) * u ^ 3 +
      (s ^ 2 - 2) * (s ^ 2 + c - 1) * s ^ 4 * u ^ 2 +
      (2 - s ^ 2 - (s ^ 2 + c)) * s ^ 8 * u + s ^ 12 -
      β * (2 * K + c - 4) * s ^ 9 =
      r8 + r7 + r6 + r5 + r4 + r3 + r2 + r1 + r0 := by
    dsimp only [u, r8, r7, r6, r5, r4, r3, r2, r1, r0]
    rcases hβ with rfl | rfl <;> ring
  change |s ^ 12 * (-(s ^ 2 + c) * (u / s ^ 4) ^ 3 +
        (s ^ 2 - 2) * (s ^ 2 + c - 1) * (u / s ^ 4) ^ 2 +
        (2 - s ^ 2 - (s ^ 2 + c)) * (u / s ^ 4) + 1) -
      β * (2 * K + c - 4) * s ^ 9| ≤ 120 * (C + 6) ^ 4 * s ^ 8
  rw [hclear, hpoly]
  clear hclear hpoly u
  let B : ℝ := C + 6
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [hC]
  have hB0 : 0 ≤ B := by linarith only [hB1]
  have hcB : |c| ≤ B := by dsimp only [B]; linarith only [hc]
  have hKB : |K| ≤ B := by dsimp only [B]; linarith only [hK]
  have hB2 : B ≤ B ^ 2 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 hB0
    linarith only [this, sq B]
  have hB3 : B ^ 2 ≤ B ^ 3 := by
    have : B ^ 2 * 1 ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg B)
    have hpow : B ^ 3 = B ^ 2 * B := by ring
    linarith only [this, hpow]
  have hB4 : B ^ 3 ≤ B ^ 4 := by
    have : B ^ 3 * 1 ≤ B ^ 3 * B := mul_le_mul_of_nonneg_left hB1 (pow_nonneg hB0 3)
    have hpow : B ^ 4 = B ^ 3 * B := by ring
    linarith only [this, hpow]
  have h1B4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
  have hB_B4 : B ≤ B ^ 4 := le_trans hB2 (le_trans hB3 hB4)
  have hcB4 : |c| ≤ B ^ 4 := le_trans hcB hB_B4
  have hKB4 : |K| ≤ B ^ 4 := le_trans hKB hB_B4
  have hK2 : |K ^ 2| ≤ B ^ 4 := by
    rw [abs_pow]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg K) hKB 2) (le_trans hB3 hB4)
  have hK3 : |K ^ 3| ≤ B ^ 4 := by
    rw [abs_pow]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg K) hKB 3) hB4
  have hcK : |c * K| ≤ B ^ 4 := by
    rw [abs_mul]
    have h1 : |c| * |K| ≤ B * B := mul_le_mul hcB hKB (abs_nonneg K) hB0
    rw [← sq] at h1
    exact le_trans h1 (le_trans hB3 hB4)
  have hcK2 : |c * K ^ 2| ≤ B ^ 4 := by
    rw [abs_mul, abs_pow]
    have h1 : |c| * |K| ^ 2 ≤ B * B ^ 2 :=
      mul_le_mul hcB (pow_le_pow_left₀ (abs_nonneg K) hKB 2) (sq_nonneg _) hB0
    have hpow : B * B ^ 2 = B ^ 3 := by ring
    exact le_trans h1 (by linarith only [hpow, hB4])
  have hcK3 : |c * K ^ 3| ≤ B ^ 4 := by
    rw [abs_mul, abs_pow]
    have h1 : |c| * |K| ^ 3 ≤ B * B ^ 3 :=
      mul_le_mul hcB (pow_le_pow_left₀ (abs_nonneg K) hKB 3) (pow_nonneg (abs_nonneg K) 3) hB0
    have hpow : B * B ^ 3 = B ^ 4 := by ring
    linarith only [h1, hpow]
  have hsp : ∀ k : ℕ, k ≤ 8 → 0 ≤ s ^ k ∧ s ^ k ≤ s ^ 8 := fun k hk ↦
    ⟨pow_nonneg (by linarith only [hs]) k, pow_le_pow_right₀ hs hk⟩
  have hle : ∀ {a b r : ℝ}, |a| ≤ r → 0 ≤ b → b ≤ s ^ 8 → |a * b| ≤ r * s ^ 8 :=
    fun ha hb1 hb2 ↦ by
      rw [abs_mul, abs_of_nonneg hb1]
      exact mul_le_mul ha hb2 hb1 (le_trans (abs_nonneg _) ha)
  have hca := abs_le.mp hcB4
  have hKa := abs_le.mp hKB4
  have hK2a := abs_le.mp hK2
  have hK3a := abs_le.mp hK3
  have hcKa := abs_le.mp hcK
  have hcK2a := abs_le.mp hcK2
  have hcK3a := abs_le.mp hcK3
  have h8 : |r8| ≤ 10 * B ^ 4 * s ^ 8 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2,
      hcKa.1, hcKa.2]) (hsp 8 le_rfl).1 (hsp 8 le_rfl).2
  have h7 : |r7| ≤ 15 * B ^ 4 * s ^ 8 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hcKa.1, hcKa.2]))
    (hsp 7 (by omega)).1 (hsp 7 (by omega)).2
  have h6 : |r6| ≤ 15 * B ^ 4 * s ^ 8 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2,
      hcKa.1, hcKa.2, hcK2a.1, hcK2a.2]) (hsp 6 (by omega)).1 (hsp 6 (by omega)).2
  have h5 : |r5| ≤ 15 * B ^ 4 * s ^ 8 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hcKa.1, hcKa.2]))
    (hsp 5 (by omega)).1 (hsp 5 (by omega)).2
  have h4 : |r4| ≤ 15 * B ^ 4 * s ^ 8 := hle (by
    rw [abs_le]; constructor <;> linarith only [h1B4, hca.1, hca.2, hKa.1, hKa.2, hK2a.1, hK2a.2,
      hcKa.1, hcKa.2, hcK2a.1, hcK2a.2]) (hsp 4 (by omega)).1 (hsp 4 (by omega)).2
  have h3 : |r3| ≤ 15 * B ^ 4 * s ^ 8 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;>
      linarith only [hca.1, hca.2, hK2a.1, hK2a.2, hcKa.1, hcKa.2]))
    (hsp 3 (by omega)).1 (hsp 3 (by omega)).2
  have h2 : |r2| ≤ 10 * B ^ 4 * s ^ 8 := hle (by
    rw [abs_le]; constructor <;> linarith only [hK3a.1, hK3a.2, hcKa.1, hcKa.2, hcK2a.1, hcK2a.2])
    (hsp 2 (by omega)).1 (hsp 2 (by omega)).2
  have h1 : |r1| ≤ 5 * B ^ 4 * s ^ 8 := hle (by
    rcases hβ with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith only [hcK2a.1, hcK2a.2]))
    (by linarith only [hs]) (le_self_pow₀ hs (by omega : 8 ≠ 0))
  have h0 : |r0| ≤ 5 * B ^ 4 * s ^ 8 := by
    have hs8 : 1 ≤ s ^ 8 := one_le_pow₀ hs
    have hr0 : |r0| ≤ 5 * B ^ 4 := by
      dsimp only [r0]; rw [abs_le]; constructor <;> linarith only [hcK3a.1, hcK3a.2]
    have hmul : 5 * B ^ 4 * 1 ≤ 5 * B ^ 4 * s ^ 8 :=
      mul_le_mul_of_nonneg_left hs8 (by positivity)
    linarith only [hr0, hmul]
  have hB4_pos : 0 ≤ B ^ 4 * s ^ 8 := by positivity
  have hsum_tri : |r8 + r7 + r6 + r5 + r4 + r3 + r2 + r1 + r0| ≤
      |r8| + |r7| + |r6| + |r5| + |r4| + |r3| + |r2| + |r1| + |r0| := by
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
    exact abs_add_le r8 r7
  change _ ≤ 120 * B ^ 4 * s ^ 8
  linarith only [hsum_tri, h8, h7, h6, h5, h4, h3, h2, h1, h0, hB4_pos]

/-- Sharp localization of the two unit-disk roots `x_± = 1/n ± 1/n^{3/2} + O(1/n²)` of the
gateway Jost polynomial (`main.tex:535-538`). -/
theorem gateway_jost_root_exists {γ : ℕ → ℝ} {C : ℝ} (hγ : ∀ n, |γ n - n| ≤ C)
    (β : ℝ) (hβ : β = 1 ∨ β = -1) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ,
      0 < x ∧ x < 1 ∧
      |x - (1 / (n : ℝ) + β / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
      (gatewayJostScaledPoly n (γ n)).eval x = 0 := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hγ 0)
  let K : ℝ := C + 5
  let S₀ : ℝ := 120 * (C + 6) ^ 4 + 2 * K + 10
  filter_upwards [eventually_ge_atTop (Nat.ceil (S₀ ^ 2) + 10)] with n hn
  have hn_real : S₀ ^ 2 + 10 ≤ (n : ℝ) := by
    have := Nat.le_ceil (S₀ ^ 2)
    have : (Nat.ceil (S₀ ^ 2) + 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let s : ℝ := Real.sqrt n
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs_ge : S₀ ≤ s := by
    have hS0 : 0 ≤ S₀ := by positivity
    rw [← Real.sqrt_sq hS0]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    have hpos : 0 ≤ 120 * (C + 6) ^ 4 + 2 * K := by dsimp only [K]; positivity
    have : 10 ≤ S₀ := by dsimp only [S₀]; linarith
    linarith
  have hs_pos : 0 < s := by linarith
  let c : ℝ := γ n - n
  have hc : |c| ≤ C := hγ n
  have hγ_eq : γ n = s ^ 2 + c := by dsimp only [c]; linarith [hs_sq]
  let a : ℝ := (s ^ 2 + β * s + (-K)) / s ^ 4
  let b : ℝ := (s ^ 2 + β * s + K) / s ^ 4
  have hab : a ≤ b := by
    dsimp only [a, b]
    have hK0 : 0 ≤ K := by dsimp only [K]; linarith
    exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hs_pos) 4)
  have hbound_lo := gateway_scaled_poly_shift_bound (s := s) (c := c) (β := β) (K := -K)
    hC hc hβ (by rw [abs_neg, abs_of_nonneg (by dsimp only [K]; linarith)]) hs1
  have hbound_hi := gateway_scaled_poly_shift_bound (s := s) (c := c) (β := β) (K := K)
    hC hc hβ (by rw [abs_of_nonneg (by dsimp only [K]; linarith)]) hs1
  have heval_a : (gatewayJostScaledPoly n (γ n)).eval a =
      -(s ^ 2 + c) * a ^ 3 + (s ^ 2 - 2) * (s ^ 2 + c - 1) * a ^ 2 +
      (2 - s ^ 2 - (s ^ 2 + c)) * a + 1 := by
    rw [gatewayJostScaledPoly_eval, ← hs_sq, hγ_eq]
  have heval_b : (gatewayJostScaledPoly n (γ n)).eval b =
      -(s ^ 2 + c) * b ^ 3 + (s ^ 2 - 2) * (s ^ 2 + c - 1) * b ^ 2 +
      (2 - s ^ 2 - (s ^ 2 + c)) * b + 1 := by
    rw [gatewayJostScaledPoly_eval, ← hs_sq, hγ_eq]
  have hK_lo_val : 2 * (-K) + c - 4 ≤ -1 := by
    have := (abs_le.mp hc).2; dsimp only [K]; linarith
  have hK_hi_val : 1 ≤ 2 * K + c - 4 := by
    have := (abs_le.mp hc).1; dsimp only [K]; linarith
  have hdom : 120 * (C + 6) ^ 4 * s ^ 8 < s ^ 9 := by
    have h1 : 120 * (C + 6) ^ 4 < s := by
      have : 120 * (C + 6) ^ 4 < S₀ := by dsimp only [S₀, K]; linarith
      linarith
    have hs8 : 0 < s ^ 8 := pow_pos hs_pos 8
    have : s ^ 9 = s * s ^ 8 := by ring
    rw [this]; exact mul_lt_mul_of_pos_right h1 hs8
  have hcont : ContinuousOn (fun x ↦ (gatewayJostScaledPoly n (γ n)).eval x) (Set.Icc a b) := by
    simp_rw [gatewayJostScaledPoly_eval]
    fun_prop
  have hex : ∃ x ∈ Set.Icc a b, (gatewayJostScaledPoly n (γ n)).eval x = 0 := by
    have hs9_pos : 0 < s ^ 9 := pow_pos hs_pos 9
    have hs12_pos : 0 < s ^ 12 := pow_pos hs_pos 12
    have hlo_mul : (2 * (-K) + c - 4) * s ^ 9 ≤ -s ^ 9 := by
      have := mul_le_mul_of_nonneg_right hK_lo_val (le_of_lt hs9_pos); linarith
    have hhi_mul : s ^ 9 ≤ (2 * K + c - 4) * s ^ 9 := by
      have := mul_le_mul_of_nonneg_right hK_hi_val (le_of_lt hs9_pos); linarith
    rcases hβ with rfl | rfl
    · have ha_neg : (gatewayJostScaledPoly n (γ n)).eval a < 0 := by
        have h1 : s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval a -
            1 * (2 * (-K) + c - 4) * s ^ 9 ≤ 120 * (C + 6) ^ 4 * s ^ 8 := by
          rw [heval_a]; exact (abs_le.mp hbound_lo).2
        have hprod : s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval a < 0 := by linarith
        exact neg_of_mul_neg_right hprod (le_of_lt hs12_pos)
      have hb_pos : 0 < (gatewayJostScaledPoly n (γ n)).eval b := by
        have h1 : -(120 * (C + 6) ^ 4 * s ^ 8) ≤
            s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval b -
            1 * (2 * K + c - 4) * s ^ 9 := by
          rw [heval_b]; exact (abs_le.mp hbound_hi).1
        have hprod : 0 < s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval b := by linarith
        exact pos_of_mul_pos_right hprod (le_of_lt hs12_pos)
      have h0mem : (0 : ℝ) ∈ Set.Icc ((gatewayJostScaledPoly n (γ n)).eval a)
          ((gatewayJostScaledPoly n (γ n)).eval b) := ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
      exact intermediate_value_Icc hab hcont h0mem
    · have ha_pos : 0 < (gatewayJostScaledPoly n (γ n)).eval a := by
        have h1 : -(120 * (C + 6) ^ 4 * s ^ 8) ≤
            s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval a -
            (-1) * (2 * (-K) + c - 4) * s ^ 9 := by
          rw [heval_a]; exact (abs_le.mp hbound_lo).1
        have hprod : 0 < s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval a := by linarith
        exact pos_of_mul_pos_right hprod (le_of_lt hs12_pos)
      have hb_neg : (gatewayJostScaledPoly n (γ n)).eval b < 0 := by
        have h1 : s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval b -
            (-1) * (2 * K + c - 4) * s ^ 9 ≤ 120 * (C + 6) ^ 4 * s ^ 8 := by
          rw [heval_b]; exact (abs_le.mp hbound_hi).2
        have hprod : s ^ 12 * (gatewayJostScaledPoly n (γ n)).eval b < 0 := by linarith
        exact neg_of_mul_neg_right hprod (le_of_lt hs12_pos)
      have h0mem : (0 : ℝ) ∈ Set.Icc ((gatewayJostScaledPoly n (γ n)).eval b)
          ((gatewayJostScaledPoly n (γ n)).eval a) := ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
      exact intermediate_value_Icc' hab hcont h0mem
  obtain ⟨x, ⟨hax, hxb⟩, hroot⟩ := hex
  have ha_eq : a = 1 / (n : ℝ) + β / s ^ 3 - K / (n : ℝ) ^ 2 := by
    dsimp only [a]; rw [← hs_sq]; field_simp [ne_of_gt hs_pos]; ring
  have hb_eq : b = 1 / (n : ℝ) + β / s ^ 3 + K / (n : ℝ) ^ 2 := by
    dsimp only [b]; rw [← hs_sq]; field_simp [ne_of_gt hs_pos]
  have hdist : |x - (1 / (n : ℝ) + β / s ^ 3)| ≤ K / (n : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hs_big : K + 3 ≤ s := by
    have hpos : 0 ≤ 120 * (C + 6) ^ 4 := by positivity
    have hK0 : 0 ≤ K := by dsimp only [K]; linarith
    dsimp only [S₀] at hs_ge
    linarith
  have hs_ge4 : 4 ≤ s := by
    have hK0 : 0 ≤ K := by dsimp only [K]; linarith
    linarith
  have ha_pos : 0 < a := by
    dsimp only [a]
    apply div_pos _ (pow_pos hs_pos 4)
    have hβ_ge : -s ≤ β * s := by rcases hβ with rfl | rfl <;> linarith
    have hs2 : 4 * s ≤ s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hs_ge4 (le_of_lt hs_pos)
      linarith [sq s]
    linarith
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    rw [div_lt_one (pow_pos hs_pos 4)]
    have hβ_le : β * s ≤ s := by rcases hβ with rfl | rfl <;> linarith
    have hs2 : 4 * s ≤ s ^ 2 := by
      have := mul_le_mul_of_nonneg_right hs_ge4 (le_of_lt hs_pos)
      linarith [sq s]
    have hs4 : 4 * s ^ 2 ≤ s ^ 4 := by
      have h1 : 4 ≤ s ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      have hpow : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      linarith
    linarith
  exact ⟨x, lt_of_lt_of_le ha_pos hax, lt_of_le_of_lt hxb hb_lt1, hdist, hroot⟩

/-! ### 3. Bound-State Overlap Limits and Section 4 Main Result (`main.tex:543-549`) -/

private theorem gateway_bound_state_limits {γ : ℕ → ℝ} {C : ℝ} (hγ : ∀ n, |γ n - n| ≤ C)
    (β : ℝ) (hβ : β = 1 ∨ β = -1)
    {x : ℕ → ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n) (hx_lt1 : ∀ᶠ n : ℕ in atTop, x n < 1)
    (hx_approx : ∀ᶠ n : ℕ in atTop,
      |x n - (1 / (n : ℝ) + β / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2) :
    (Tendsto (fun n : ℕ ↦
      if h : 2 ≤ n ∧ |x n| < 1 then
        let J := gatewayJacobi n (γ n) h.1
        let hx_c : ‖(x n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2
        let v := J.jostVec hx_c
        let vhat := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        ⟪basisVec (n - 1), gatewaySubspaceIso n h.1 vhat⟫_ℂ
      else 0) atTop (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ)))) ∧
    (Tendsto (fun n : ℕ ↦
      if h : 2 ≤ n ∧ |x n| < 1 then
        let J := gatewayJacobi n (γ n) h.1
        let hx_c : ‖(x n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2
        let v := J.jostVec hx_c
        let vhat := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        ⟪gatewaySubspaceIso n h.1 vhat, lollipopInitVec n⟫_ℂ
      else 0) atTop (𝓝 (((-β / Real.sqrt 2 : ℝ) : ℂ)))) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hγ 0)
  have hs_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) := tendsto_sqrt_inv
  have h_s2x : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) * x n) - 1|) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ (1 + (C + 5)) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
        simpa using hs_inv.const_mul (1 + (C + 5))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
      filter_upwards [hx_approx, eventually_ge_atTop 1] with n hxa hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hβ1 : |β| = 1 := by rcases hβ with rfl | rfl <;> norm_num
      have hdiff : (n : ℝ) * x n - 1 =
          (n : ℝ) * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)) + β * (Real.sqrt n)⁻¹ := by
        set s := Real.sqrt n
        rw [← hs_sq]; field_simp [ne_of_gt hs_pos]; ring
      rw [hdiff]
      calc |(n : ℝ) * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)) + β * (Real.sqrt n)⁻¹|
          ≤ |(n : ℝ) * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3))| + |β * (Real.sqrt n)⁻¹| :=
            abs_add_le _ _
        _ = (n : ℝ) * |x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)| + (Real.sqrt n)⁻¹ := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n), abs_mul, hβ1, one_mul,
              abs_of_pos (inv_pos.mpr hs_pos)]
        _ ≤ (n : ℝ) * ((C + 5) / (n : ℝ) ^ 2) + (Real.sqrt n)⁻¹ := by gcongr
        _ = (C + 5) / (n : ℝ) + (Real.sqrt n)⁻¹ := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn0]
        _ ≤ (C + 5) * (Real.sqrt n)⁻¹ + (Real.sqrt n)⁻¹ := by
            gcongr
            rw [div_eq_mul_inv]
            gcongr
            have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
            nlinarith [hs_sq]
        _ = (1 + (C + 5)) * (Real.sqrt n)⁻¹ := by ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  have h_s3d : Tendsto (fun n : ℕ ↦ Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ))) atTop (𝓝 β) := by
    have hlim : Tendsto (fun n : ℕ ↦ |Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ)) - β|) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ (C + 5) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
        simpa using hs_inv.const_mul (C + 5)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
      filter_upwards [hx_approx, eventually_ge_atTop 1] with n hxa hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have heq : Real.sqrt n ^ 3 * (x n - 1 / (n : ℝ)) - β =
          Real.sqrt n ^ 3 * (x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)) := by
        field_simp [ne_of_gt hs_pos]; ring
      rw [heq, abs_mul, abs_of_pos (pow_pos hs_pos 3)]
      calc Real.sqrt n ^ 3 * |x n - (1 / (n : ℝ) + β / Real.sqrt n ^ 3)|
          ≤ Real.sqrt n ^ 3 * ((C + 5) / (n : ℝ) ^ 2) := by gcongr
        _ = (C + 5) * (Real.sqrt n)⁻¹ := by
            set s := Real.sqrt n
            rw [← hs_sq]; field_simp [ne_of_gt hs_pos]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  let g₁ : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ 2 * ((Real.sqrt ((n : ℝ) - 1))⁻¹ * (x n - γ n * x n ^ 2))
  let g₂ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * x n ^ 2
  let g₃ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * x n ^ 3
  have hg₂ : Tendsto g₂ atTop (𝓝 1) := by
    have h := h_s2x.pow 2
    rw [one_pow] at h
    exact h.congr fun n ↦ by dsimp only [g₂]; ring
  have hg₃ : Tendsto g₃ atTop (𝓝 0) := by
    have h := (h_s2x.pow 3).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [g₃]
    simp only [Function.comp_apply]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  have hg₁ : Tendsto g₁ atTop (𝓝 (-β)) := by
    have hratio :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv := tendsto_sqrt_div_self.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [Real.sqrt_div hn1, inv_div]
    have hrem : Tendsto (fun n : ℕ ↦ (γ n - n) * ((n : ℝ) * x n) * (Real.sqrt n)⁻¹)
        atTop (𝓝 0) := by
      have habs : Tendsto (fun n : ℕ ↦ |(γ n - n) * ((n : ℝ) * x n) * (Real.sqrt n)⁻¹|)
          atTop (𝓝 0) := by
        have hup : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * x n) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
          simpa using (h_s2x.const_mul C).mul hs_inv
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
        filter_upwards [hx_pos, eventually_ge_atTop 1] with n hxp hn
        have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
        have hnx_pos : 0 < (n : ℝ) * x n := by positivity
        rw [abs_mul, abs_mul, abs_of_pos hnx_pos, abs_of_pos (inv_pos.mpr hs_pos)]
        gcongr
        exact hγ n
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (habs.congr fun _ ↦ (Real.norm_eq_abs _).symm)
    have hbrack : Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - γ n * x n)) atTop (𝓝 (-β)) := by
      have hcomb := h_s3d.neg.sub hrem
      rw [sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      set s := Real.sqrt n
      rw [← hs_sq]; field_simp [ne_of_gt hs_pos]; ring
    have hprod := (hratio.mul h_s2x).mul hbrack
    rw [one_mul, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [g₁]
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h2 : (n : ℝ) ^ 2 = Real.sqrt n * (n : ℝ) * Real.sqrt n := by
      calc (n : ℝ) ^ 2 = (n : ℝ) * Real.sqrt n ^ 2 := by rw [hs_sq]; ring
        _ = Real.sqrt n * (n : ℝ) * Real.sqrt n := by ring
    rw [h2, div_eq_mul_inv]
    ring
  have hnorm_scaled : Tendsto (fun n : ℕ ↦
      Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2))) atTop (𝓝 (Real.sqrt 2)) := by
    have hx_t : Tendsto x atTop (𝓝 0) := by
      have h := h_s2x.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have hden : Tendsto (fun n : ℕ ↦ 1 - x n ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hx_t.pow 2)
    have htail : Tendsto (fun n : ℕ ↦ g₃ n ^ 2 / (1 - x n ^ 2)) atTop (𝓝 0) := by
      have h := (hg₃.pow 2).div hden one_ne_zero
      rw [zero_pow two_ne_zero, zero_div] at h
      exact h.congr fun _ ↦ rfl
    have hsum : Tendsto (fun n : ℕ ↦ g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2))
        atTop (𝓝 ((-β) ^ 2 + 1 ^ 2 + 0)) :=
      ((hg₁.pow 2).add (hg₂.pow 2)).add htail
    have hβ_sq : (-β) ^ 2 + 1 ^ 2 + 0 = 2 := by rcases hβ with rfl | rfl <;> norm_num
    rw [hβ_sq] at hsum
    exact ((Real.continuous_sqrt.tendsto 2).comp hsum).congr fun _ ↦ rfl
  have hnorm_eq : ∀ n : ℕ, ∀ (h : 2 ≤ n ∧ |x n| < 1),
      (n : ℝ) ^ 2 *
        ‖(gatewayJacobi n (γ n) h.1).jostVec
          (x := (x n : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2)‖ =
        Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2)) := by
    intro n h
    let J := gatewayJacobi n (γ n) h.1
    have hcut : ∀ m, 2 ≤ m → J.a m = 1 ∧ J.b m = 0 := fun m hm ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [add_comm]; exact ⟨rfl, rfl⟩
    have hsq := norm_sq_jostVec_real J hcut h.2
    have hpolys := gatewayJacobi_jostPolys (γ := γ n) h.1
    have hy1_eval : (J.jostPoly 1).eval (x n) =
        (Real.sqrt ((n : ℝ) - 1))⁻¹ * (x n - γ n * x n ^ 2) := by
      rw [hpolys.2.1]; simp
    have hy2_eval : (J.jostPoly 2).eval (x n) = x n ^ 2 := by
      rw [hpolys.1 2 le_rfl]; simp
    have hlhs_nonneg : 0 ≤ (n : ℝ) ^ 2 *
        ‖J.jostVec (x := (x n : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2)‖ :=
      mul_nonneg (sq_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_sq hlhs_nonneg, mul_pow, hsq]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, hy1_eval, hy2_eval]
    dsimp only [g₁, g₂, g₃]
    ring
  constructor
  · have hlim_r : Tendsto (fun n : ℕ ↦
        g₂ n / Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2)))
        atTop (𝓝 (1 / Real.sqrt 2)) :=
      hg₂.div hnorm_scaled (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two))
    have hlim_c := (Complex.continuous_ofReal.tendsto (1 / Real.sqrt 2)).comp hlim_r
    refine hlim_c.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hx_pos, hx_lt1] with n hn hxp hxl
    have hxa : |x n| < 1 := abs_lt.mpr ⟨by linarith, hxl⟩
    have hall : 2 ≤ n ∧ |x n| < 1 := ⟨hn, hxa⟩
    dsimp only [Function.comp_apply]
    simp only [hall, and_self, ↓reduceDIte]
    rw [inner_basisVec_gatewaySubspaceIso hn]
    have hpolys := gatewayJacobi_jostPolys (γ := γ n) hn
    have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hv1 : (((gatewayJacobi n (γ n) hn).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 1) =
        (((g₂ n / (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.1 2 le_rfl]; dsimp only [g₂]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hn2]
    have hn_eq : Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2)) =
        (n : ℝ) ^ 2 * ‖(gatewayJacobi n (γ n) hn).jostVec
          (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])‖ := (hnorm_eq n hall).symm
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv1, hn_eq]
    push_cast
    field_simp [hn2]
  · have hlim_r : Tendsto (fun n : ℕ ↦
        Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) *
          (g₁ n / Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2))) +
        (Real.sqrt (n : ℝ))⁻¹ *
          (g₂ n / Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2))))
        atTop (𝓝 (-β / Real.sqrt 2)) := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      have h1 := tendsto_sqrt_div_self.mul (hg₁.div hnorm_scaled hs2_ne)
      have h2 := tendsto_sqrt_inv.mul (hg₂.div hnorm_scaled hs2_ne)
      simpa using h1.add h2
    have hlim_c := (Complex.continuous_ofReal.tendsto (-β / Real.sqrt 2)).comp hlim_r
    refine hlim_c.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hx_pos, hx_lt1] with n hn hxp hxl
    have hxa : |x n| < 1 := abs_lt.mpr ⟨by linarith, hxl⟩
    have hall : 2 ≤ n ∧ |x n| < 1 := ⟨hn, hxa⟩
    dsimp only [Function.comp_apply]
    simp only [hall, and_self, ↓reduceDIte]
    rw [inner_gatewaySubspaceIso_initVec hn]
    have hpolys := gatewayJacobi_jostPolys (γ := γ n) hn
    have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hv0 : (((gatewayJacobi n (γ n) hn).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 0) =
        (((g₁ n / (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.2.1]; dsimp only [g₁]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hn2]
    have hv1 : (((gatewayJacobi n (γ n) hn).jostVec
        (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs]) : ℕ → ℂ) 1) =
        (((g₂ n / (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
      rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal]
      congr 1
      rw [hpolys.1 2 le_rfl]; dsimp only [g₂]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hn2]
    have hn_eq : Real.sqrt (g₁ n ^ 2 + g₂ n ^ 2 + g₃ n ^ 2 / (1 - x n ^ 2)) =
        (n : ℝ) ^ 2 * ‖(gatewayJacobi n (γ n) hn).jostVec
          (x := (x n : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])‖ := (hnorm_eq n hall).symm
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      hv0, hv1, hn_eq]
    push_cast
    field_simp [hn2]

/-- **Section 4 main result (`main.tex:481-483, 549`)**: when the oracle is placed at the attachment
(gateway) vertex `n - 1` of the infinite lollipop `ℒ_n(γ)` with `γ = n + O(1)`, at time
`t = π / (2 √n)` the transition fidelity satisfies `|⟨e_{n-1}, e^{-itH} z_1⟩| → 1`. -/
theorem thm_gateway_lollipop_tendsto_one {γ : ℕ → ℝ} (hγ : ∃ C : ℝ, ∀ n, |γ n - n| ≤ C) :
    Tendsto (fun n : ℕ ↦ ‖⟪basisVec (n - 1),
      quantumWalk (lollipopHamiltonian n (γ n) (n - 1)) (Real.pi / (2 * Real.sqrt n))
        (lollipopInitVec n)⟫_ℂ‖) atTop (𝓝 1) := by
  classical
  obtain ⟨C, hC⟩ := hγ
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hex_m := gateway_jost_root_exists hC (-1) (Or.inr rfl)
  have hex_p := gateway_jost_root_exists hC 1 (Or.inl rfl)
  let x_m : ℕ → ℝ := fun n ↦
    if h : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
        |x - (1 / (n : ℝ) + (-1) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
        (gatewayJostScaledPoly n (γ n)).eval x = 0
    then Classical.choose h else 0
  let x_p : ℕ → ℝ := fun n ↦
    if h : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
        |x - (1 / (n : ℝ) + (1 : ℝ) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
        (gatewayJostScaledPoly n (γ n)).eval x = 0
    then Classical.choose h else 0
  have hxm_spec : ∀ᶠ n : ℕ in atTop, 0 < x_m n ∧ x_m n < 1 ∧
      |x_m n - (1 / (n : ℝ) + (-1) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
      (gatewayJostScaledPoly n (γ n)).eval (x_m n) = 0 := by
    filter_upwards [hex_m] with n hn
    dsimp only [x_m]
    simp only [hn, ↓reduceDIte]
    exact Classical.choose_spec hn
  have hxp_spec : ∀ᶠ n : ℕ in atTop, 0 < x_p n ∧ x_p n < 1 ∧
      |x_p n - (1 / (n : ℝ) + (1 : ℝ) / (Real.sqrt n) ^ 3)| ≤ (C + 5) / (n : ℝ) ^ 2 ∧
      (gatewayJostScaledPoly n (γ n)).eval (x_p n) = 0 := by
    filter_upwards [hex_p] with n hn
    dsimp only [x_p]
    simp only [hn, ↓reduceDIte]
    exact Classical.choose_spec hn
  let v₁ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦
    if h : 2 ≤ n ∧ |x_m n| < 1 then
      let J := gatewayJacobi n (γ n) h.1
      let hx_c : ‖(x_m n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2
      let v := J.jostVec hx_c
      gatewaySubspaceIso n h.1 (((‖v‖⁻¹ : ℝ) : ℂ) • v)
    else 0
  let v₂ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦
    if h : 2 ≤ n ∧ |x_p n| < 1 then
      let J := gatewayJacobi n (γ n) h.1
      let hx_c : ‖(x_p n : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h.2
      let v := J.jostVec hx_c
      gatewaySubspaceIso n h.1 (((‖v‖⁻¹ : ℝ) : ℂ) • v)
    else 0
  let lam₁ : ℕ → ℝ := fun n ↦ x_m n + (x_m n)⁻¹
  let lam₂ : ℕ → ℝ := fun n ↦ x_p n + (x_p n)⁻¹
  have hlim_m := gateway_bound_state_limits hC (-1) (Or.inr rfl)
    (hxm_spec.mono fun _ h ↦ h.1) (hxm_spec.mono fun _ h ↦ h.2.1)
    (hxm_spec.mono fun _ h ↦ h.2.2.1)
  have hlim_p := gateway_bound_state_limits hC 1 (Or.inl rfl)
    (hxp_spec.mono fun _ h ↦ h.1) (hxp_spec.mono fun _ h ↦ h.2.1)
    (hxp_spec.mono fun _ h ↦ h.2.2.1)
  have hv₁_eig : ∀ᶠ n : ℕ in atTop,
      lollipopHamiltonian n (γ n) (n - 1) (v₁ n) = (lam₁ n : ℂ) • v₁ n ∧ ‖v₁ n‖ = 1 := by
    filter_upwards [eventually_ge_atTop 2, hxm_spec] with n hn ⟨hpos, hlt1, _, hroot⟩
    have hxa : |x_m n| < 1 := abs_lt.mpr ⟨by linarith, hlt1⟩
    have hall : 2 ≤ n ∧ |x_m n| < 1 := ⟨hn, hxa⟩
    dsimp only [v₁]
    simp only [hall, and_self, ↓reduceDIte]
    let J := gatewayJacobi n (γ n) hn
    let hx_c : ‖(x_m n : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    let v := J.jostVec hx_c
    have hv_ne : v ≠ 0 := J.jostVec_ne_zero hx_c (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))
    have hrootJ : Polynomial.aeval (x_m n : ℂ) J.jostFunction = 0 := by
      rw [aeval_ofReal, (gatewayJacobi_jostPolys (γ := γ n) hn).2.2, Polynomial.eval_mul, hroot,
        mul_zero, Complex.ofReal_zero]
    have hJv : J.toOp v = (lam₁ n : ℂ) • v := by
      simpa [lam₁] using J.toOp_jostVec_of_root hx_c hrootJ
    constructor
    · rw [lollipopHamiltonian_gateway_subspaceIso hn, map_smul, hJv, smul_comm, map_smul]
    · rw [LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hv₂_eig : ∀ᶠ n : ℕ in atTop,
      lollipopHamiltonian n (γ n) (n - 1) (v₂ n) = (lam₂ n : ℂ) • v₂ n ∧ ‖v₂ n‖ = 1 := by
    filter_upwards [eventually_ge_atTop 2, hxp_spec] with n hn ⟨hpos, hlt1, _, hroot⟩
    have hxa : |x_p n| < 1 := abs_lt.mpr ⟨by linarith, hlt1⟩
    have hall : 2 ≤ n ∧ |x_p n| < 1 := ⟨hn, hxa⟩
    dsimp only [v₂]
    simp only [hall, and_self, ↓reduceDIte]
    let J := gatewayJacobi n (γ n) hn
    let hx_c : ‖(x_p n : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    let v := J.jostVec hx_c
    have hv_ne : v ≠ 0 := J.jostVec_ne_zero hx_c (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))
    have hrootJ : Polynomial.aeval (x_p n : ℂ) J.jostFunction = 0 := by
      rw [aeval_ofReal, (gatewayJacobi_jostPolys (γ := γ n) hn).2.2, Polynomial.eval_mul, hroot,
        mul_zero, Complex.ofReal_zero]
    have hJv : J.toOp v = (lam₂ n : ℂ) • v := by
      simpa [lam₂] using J.toOp_jostVec_of_root hx_c hrootJ
    constructor
    · rw [lollipopHamiltonian_gateway_subspaceIso hn, map_smul, hJv, smul_comm, map_smul]
    · rw [LinearIsometry.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hsep : ∀ᶠ n : ℕ in atTop, |(lam₁ n - lam₂ n) - 2 * Real.sqrt n| ≤ 8 * (C + 7) := by
    let S₁ : ℝ := 2 * (C + 7)
    filter_upwards [hxm_spec, hxp_spec, eventually_ge_atTop (Nat.ceil (S₁ ^ 2) + 1)] with
      n ⟨_, _, hmx, _⟩ ⟨_, _, hpx, _⟩ hn
    have hn_r : S₁ ^ 2 ≤ (n : ℝ) := by
      have := Nat.le_ceil (S₁ ^ 2)
      have : (Nat.ceil (S₁ ^ 2) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hs_ge : 2 * ((C + 5) + 2) ≤ Real.sqrt n := by
      have hS1 : 0 ≤ S₁ := by dsimp only [S₁]; linarith
      rw [show 2 * ((C + 5) + 2) = S₁ by dsimp only [S₁]; ring, ← Real.sqrt_sq hS1]
      exact Real.sqrt_le_sqrt hn_r
    have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hs4 : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
      calc Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [hs_sq]
    have h1 := eigenvalue_approx_of_root_approx hs_ge (by linarith) (Or.inr rfl)
      (by rw [hs_sq, hs4]; exact hmx)
    have h2 := eigenvalue_approx_of_root_approx hs_ge (by linarith) (Or.inl rfl)
      (by rw [hs_sq, hs4]; exact hpx)
    have heq : (lam₁ n - lam₂ n) - 2 * Real.sqrt n =
        ((x_m n + (x_m n)⁻¹) - (Real.sqrt n ^ 2 - (-1) * Real.sqrt n)) -
        ((x_p n + (x_p n)⁻¹) - (Real.sqrt n ^ 2 - 1 * Real.sqrt n)) := by
      dsimp only [lam₁, lam₂]; ring
    rw [heq]
    calc _ ≤ _ + _ := abs_sub _ _
      _ ≤ 4 * (C + 5 + 2) + 4 * (C + 5 + 2) := add_le_add h1 h2
      _ = 8 * (C + 7) := by ring
  have horth : ∀ᶠ n : ℕ in atTop, ⟪v₁ n, v₂ n⟫_ℂ = 0 := by
    filter_upwards [hv₁_eig, hv₂_eig, hsep,
      eventually_ge_atTop (Nat.ceil ((8 * (C + 7) + 1) ^ 2) + 1)] with n ⟨he1, _⟩ ⟨he2, _⟩ hs hn
    have hlam_ne : lam₁ n ≠ lam₂ n := by
      have hsr : 8 * (C + 7) + 1 ≤ Real.sqrt n := by
        have hpos : 0 ≤ 8 * (C + 7) + 1 := by linarith
        rw [← Real.sqrt_sq hpos]
        apply Real.sqrt_le_sqrt
        have := Nat.le_ceil ((8 * (C + 7) + 1) ^ 2)
        have : (Nat.ceil ((8 * (C + 7) + 1) ^ 2) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 := (abs_le.mp hs).1
      linarith
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_lollipopHamiltonian n (γ n) (n - 1))) (v₁ n) (v₂ n)
    change ⟪lollipopHamiltonian n (γ n) (n - 1) (v₁ n), v₂ n⟫_ℂ =
      ⟪v₁ n, lollipopHamiltonian n (γ n) (n - 1) (v₂ n)⟫_ℂ at hsym
    rw [he1, he2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
    have hdiff : ((lam₁ n - lam₂ n : ℝ) : ℂ) * ⟪v₁ n, v₂ n⟫_ℂ = 0 := by
      push_cast; linear_combination hsym
    exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam_ne))
  have hphase : Tendsto (fun n : ℕ ↦ (Real.pi / (2 * Real.sqrt n)) * (lam₁ n - lam₂ n))
      atTop (𝓝 Real.pi) := by
    have hlim : Tendsto (fun n : ℕ ↦
        |(Real.pi / (2 * Real.sqrt n)) * (lam₁ n - lam₂ n) - Real.pi|) atTop (𝓝 0) := by
      have hup : Tendsto (fun n : ℕ ↦ (Real.pi * (4 * (C + 7))) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_sqrt_inv.const_mul (Real.pi * (4 * (C + 7)))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hup
      filter_upwards [hsep, eventually_ge_atTop 1] with n hs hn
      have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      have heq : Real.pi / (2 * Real.sqrt n) * (lam₁ n - lam₂ n) - Real.pi =
          Real.pi / (2 * Real.sqrt n) * ((lam₁ n - lam₂ n) - 2 * Real.sqrt n) := by
        field_simp [ne_of_gt hs_pos]
      rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos (by positivity))]
      calc Real.pi / (2 * Real.sqrt n) * |(lam₁ n - lam₂ n) - 2 * Real.sqrt n|
          ≤ Real.pi / (2 * Real.sqrt n) * (8 * (C + 7)) := by gcongr
        _ = Real.pi * (4 * (C + 7)) * (Real.sqrt n)⁻¹ := by
            field_simp [ne_of_gt hs_pos]; ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim)
  have ha₁ : Tendsto (fun n ↦ ⟪basisVec (n - 1), v₁ n⟫_ℂ) atTop
      (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ))) :=
    hlim_m.1.congr fun n ↦ by dsimp only [v₁]; split_ifs <;> simp
  have ha₂ : Tendsto (fun n ↦ ⟪basisVec (n - 1), v₂ n⟫_ℂ) atTop
      (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ))) :=
    hlim_p.1.congr fun n ↦ by dsimp only [v₂]; split_ifs <;> simp
  have hb₁ : Tendsto (fun n ↦ ⟪v₁ n, lollipopInitVec n⟫_ℂ) atTop
      (𝓝 (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
    have h := hlim_m.2
    rw [show ((-(-1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by norm_num] at h
    exact h.congr fun n ↦ by dsimp only [v₁]; split_ifs <;> simp
  have hb₂ : Tendsto (fun n ↦ ⟪v₂ n, lollipopInitVec n⟫_ℂ) atTop
      (𝓝 (((-1 / Real.sqrt 2 : ℝ) : ℂ))) :=
    hlim_p.2.congr fun n ↦ by dsimp only [v₂]; split_ifs <;> simp
  have hcap : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 + ‖((-1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
      show (-1 / Real.sqrt 2 : ℝ) = -(1 / Real.sqrt 2) by ring, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hamp : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((-1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 := by
    have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((-1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) - (1 / Real.sqrt 2) * (-1 / Real.sqrt 2) =
          1 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
        field_simp [hs2ne]; linarith
      exact_mod_cast hr
    rw [hval, norm_one]
  exact tendsto_fidelity_one_of_two_eigenstates
    (fun n ↦ lollipopHamiltonian n (γ n) (n - 1))
    (Eventually.of_forall fun n ↦ isSelfAdjoint_lollipopHamiltonian n (γ n) (n - 1))
    (fun n ↦ basisVec (n - 1)) lollipopInitVec v₁ v₂ lam₁ lam₂
    (fun n ↦ Real.pi / (2 * Real.sqrt n))
    (Eventually.of_forall fun n ↦ norm_basisVec (n - 1))
    ((eventually_ge_atTop 1).mono fun _ hn ↦ norm_lollipopInitVec hn)
    hv₁_eig hv₂_eig horth ha₁ ha₂ hb₁ hb₂ hphase hcap hamp

/-! ### 4. Clique Symmetry and Oblivious Optimal Spatial Search (`main.tex:485-488`) -/

/-- Graph automorphism of `infiniteLollipop n` swapping vertex `0` with any non-gateway clique
vertex `w < n - 1`, fixing the gateway vertex `n - 1` and the entire infinite tail. -/
def lollipopSwapIso (n w : ℕ) (hw : w < n - 1) :
    infiniteLollipop n ≃g infiniteLollipop n where
  toEquiv := Equiv.swap 0 w
  map_rel_iff' := by
    intro a b
    have hlt : ∀ u : ℕ, Equiv.swap 0 w u < n ↔ u < n := fun u ↦ by
      by_cases hu0 : u = 0
      · subst hu0; simp only [Equiv.swap_apply_left]; omega
      · by_cases huw : u = w
        · subst huw; simp only [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hu0 huw]
    have hge : ∀ u : ℕ, n - 1 ≤ u → Equiv.swap 0 w u = u := fun u hu ↦
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have heq_n1 : ∀ u : ℕ, Equiv.swap 0 w u = n - 1 ↔ u = n - 1 := fun u ↦ by
      constructor
      · intro h
        have h1 : (Equiv.swap 0 w) ((Equiv.swap 0 w) u) = (Equiv.swap 0 w) (n - 1) := by rw [h]
        rw [Equiv.swap_apply_self, hge (n - 1) le_rfl] at h1
        exact h1
      · rintro rfl; exact hge (n - 1) le_rfl
    have heq_n : ∀ u : ℕ, Equiv.swap 0 w u = n ↔ u = n := fun u ↦ by
      constructor
      · intro h
        have h1 : (Equiv.swap 0 w) ((Equiv.swap 0 w) u) = (Equiv.swap 0 w) n := by rw [h]
        rw [Equiv.swap_apply_self, hge n (by omega)] at h1
        exact h1
      · intro hu; rw [hu]; exact hge n (by omega)
    have htail : ∀ u : ℕ, n ≤ Equiv.swap 0 w u ↔ n ≤ u := fun u ↦ by
      rw [← not_lt, ← not_lt, hlt]
    simp only [infiniteLollipop_adj_iff, hlt, heq_n1, heq_n, htail,
      (Equiv.swap 0 w).injective.ne_iff]
    constructor
    · rintro (h1 | h2 | ⟨ha, hb, h3⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [hge a (by omega), hge b (by omega)] at h3
        exact Or.inr (Or.inr ⟨ha, hb, h3⟩)
    · rintro (h1 | h2 | ⟨ha, hb, h3⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [hge a (by omega), hge b (by omega)]
        exact Or.inr (Or.inr ⟨ha, hb, h3⟩)

/-- For any non-gateway clique vertex `w < n - 1`, spatial search fidelity on `ℒ_n(γ)` equals the
vertex-`0` spatial search fidelity. -/
theorem lollipop_fidelity_eq_zero {n w : ℕ} (hw : w < n - 1) (γ t : ℝ) :
    ‖⟪basisVec w, quantumWalk (lollipopHamiltonian n γ w) t (lollipopInitVec n)⟫_ℂ‖ =
      ‖⟪basisVec 0, quantumWalk (lollipopHamiltonian n γ 0) t (lollipopInitVec n)⟫_ℂ‖ := by
  let φ := lollipopSwapIso n w hw
  let U := equivUnitary φ.toEquiv
  have hU_adj : ∀ f, lollipopAdjOp n (U f) = U (lollipopAdjOp n f) := fun f ↦ by
    rw [lollipopAdjOp_eq]
    exact equivUnitary_adjOpOfBddDegree φ (isLocallyFinite_infiniteLollipop n)
      (isLocallyFinite_infiniteLollipop n) (card_neighborSet_infiniteLollipop_le n)
      (card_neighborSet_infiniteLollipop_le n) f
  have hφ0 : φ.toEquiv 0 = w := Equiv.swap_apply_left 0 w
  have hU_ham : ∀ f, lollipopHamiltonian n γ w (U f) = U (lollipopHamiltonian n γ 0 f) := fun f ↦ by
    rw [lollipopHamiltonian_apply, lollipopHamiltonian_apply, map_add, map_smul, hU_adj, ← hφ0,
      equivUnitary_rankOneProj]
  have hU_init : U (lollipopInitVec n) = lollipopInitVec n := by
    ext j
    rw [equivUnitary_apply, lollipopInitVec_apply, lollipopInitVec_apply]
    have hsymm : φ.toEquiv.symm j = Equiv.swap 0 w j := rfl
    rw [hsymm]
    have hlt : Equiv.swap 0 w j < n ↔ j < n := by
      by_cases hj0 : j = 0
      · subst hj0; simp only [Equiv.swap_apply_left]; omega
      · by_cases hjw : j = w
        · subst hjw; simp only [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjw]
    simp [hlt]
  have hU_walk : quantumWalk (lollipopHamiltonian n γ w) t (lollipopInitVec n) =
      U (quantumWalk (lollipopHamiltonian n γ 0) t (lollipopInitVec n)) := by
    conv_lhs => rw [← hU_init]
    exact linearIsometryEquiv_quantumWalk_apply U hU_ham t (lollipopInitVec n)
  have hU_basis : U (basisVec 0) = basisVec w := by
    rw [← hφ0]; exact equivUnitary_basisVec φ.toEquiv 0
  rw [hU_walk, ← hU_basis, LinearIsometryEquiv.inner_map_map]

/-- **Oblivious Optimal Spatial Search on `ℒ_n(γ)` (`main.tex:485-488`)**: for `γ = n + O(1)` and
*any* sequence of target clique vertices `w n < n` (whether interior or gateway), the same fixed
evolution time `t = π / (2 √n)` achieves transition fidelity `|⟨e_{w n}, e^{-itH} z_1⟩| → 1`. -/
theorem thm_lollipop_oblivious_tendsto_one {γ : ℕ → ℝ} (hγ : ∃ C : ℝ, ∀ n, |γ n - n| ≤ C)
    (w : ℕ → ℕ) (hw : ∀ᶠ n : ℕ in atTop, w n < n) :
    Tendsto (fun n : ℕ ↦ ‖⟪basisVec (w n),
      quantumWalk (lollipopHamiltonian n (γ n) (w n)) (Real.pi / (2 * Real.sqrt n))
        (lollipopInitVec n)⟫_ℂ‖) atTop (𝓝 1) := by
  have h0 := Metric.tendsto_atTop.mp (thm_lollipop_tendsto_one hγ)
  have hg := Metric.tendsto_atTop.mp (thm_gateway_lollipop_tendsto_one hγ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h0 ε hε
  obtain ⟨N₁, hN₁⟩ := hg ε hε
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hw
  refine ⟨max (max N₀ N₁) N₂, fun n hn ↦ ?_⟩
  have hwn : w n < n := hN₂ n (le_trans (le_max_right _ _) hn)
  by_cases hlt : w n < n - 1
  · rw [lollipop_fidelity_eq_zero hlt]
    exact hN₀ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  · have hweq : w n = n - 1 := by omega
    rw [hweq]
    exact hN₁ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)

/-- **Optimal spatial search (`main.tex:255-265, 485-488`)**: the complete graph with an attached
infinite path `K_{n+1}(P_∞)` satisfies `HasOptimalSpatialSearch` with `γ(n) = n + 1` and
`t(n) = π / (2 √(n + 1))`. -/
theorem hasOptimalSpatialSearch_completeGraph_withTail :
    HasOptimalSpatialSearch
      (V := fun n ↦ Fin (n + 1))
      (fun n ↦ (⊤ : SimpleGraph (Fin (n + 1))))
      (fun n ↦ ⟨n, Nat.lt_succ_self n⟩)
      (fun n ↦ equivUnitary (infiniteLollipopIsoGraphWithTail (n + 1) (Nat.succ_pos n)).toEquiv
        (lollipopInitVec (n + 1))) := by
  rw [hasOptimalSpatialSearch_iff]
  refine ⟨fun n ↦ (n + 1 : ℝ), fun n ↦ Real.pi / (2 * Real.sqrt (n + 1 : ℝ)), Real.pi / 2, 1 / 2,
    by positivity, by norm_num, Eventually.of_forall fun n ↦ by positivity, fun w ↦ ?_⟩
  have hshift : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    Filter.tendsto_add_atTop_nat 1
  constructor
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let φ := infiniteLollipopIsoGraphWithTail (n + 1) (Nat.succ_pos n)
    have hbasis : equivUnitary φ.toEquiv (basisVec (w n).val) =
        basisVec (Sum.inl (w n) : Fin (n + 1) ⊕ ℕ) := by
      have hφw : φ.toEquiv (w n).val = Sum.inl (w n) :=
        infiniteLollipopIsoGraphWithTail_apply_lt (Nat.succ_pos n) (w n).isLt
      rw [← hφw]
      exact equivUnitary_basisVec φ.toEquiv (w n).val
    have hinner : ‖⟪basisVec (Sum.inl (w n) : Fin (n + 1) ⊕ ℕ),
        equivUnitary φ.toEquiv (lollipopInitVec (n + 1))⟫_ℂ‖ =
        (Real.sqrt (n + 1 : ℝ))⁻¹ := by
      rw [← hbasis, LinearIsometryEquiv.inner_map_map, inner_basisVec_left, lollipopInitVec_apply]
      simp only [(w n).isLt, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      norm_cast
    rw [hinner]
    refine ⟨by positivity, ?_⟩
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have hs_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (n + 1 : ℝ) ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt (by positivity)
    calc Real.pi / (2 * Real.sqrt (n + 1 : ℝ)) * (Real.sqrt (n + 1 : ℝ))⁻¹
        = Real.pi / (2 * (n + 1 : ℝ)) := by field_simp [ne_of_gt hs_pos]; linarith [hsq]
      _ ≤ Real.pi / 2 := by
          have : (2 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
          exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) this
  · let w_nat : ℕ → ℕ := fun m ↦ if h : 1 ≤ m then (w (m - 1)).val else 0
    have hwn : ∀ᶠ m : ℕ in atTop, w_nat m < m := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp only [w_nat, hm, ↓reduceDIte]
      have := (w (m - 1)).isLt
      omega
    have htend := (thm_lollipop_oblivious_tendsto_one
      (γ := fun m ↦ (m : ℝ)) ⟨0, fun m ↦ by simp⟩ w_nat hwn).comp hshift
    have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
    filter_upwards [htend.eventually hmem] with n hn
    have htrans :
        ‖⟪basisVec (Sum.inl (w n) : Fin (n + 1) ⊕ ℕ),
          quantumWalk (searchHamiltonian
            (graphWithTailAdjOp (⊤ : SimpleGraph (Fin (n + 1))) ⟨n, Nat.lt_succ_self n⟩)
            (n + 1 : ℝ) (Sum.inl (w n)))
            (Real.pi / (2 * Real.sqrt (n + 1 : ℝ)))
            (equivUnitary (infiniteLollipopIsoGraphWithTail (n + 1) (Nat.succ_pos n)).toEquiv
              (lollipopInitVec (n + 1)))⟫_ℂ‖ =
        ‖⟪basisVec (w n).val,
          quantumWalk (lollipopHamiltonian (n + 1) ((n + 1 : ℕ) : ℝ) (w n).val)
            (Real.pi / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)))
            (lollipopInitVec (n + 1))⟫_ℂ‖ := by
      let φ := infiniteLollipopIsoGraphWithTail (n + 1) (Nat.succ_pos n)
      let U := equivUnitary φ.toEquiv
      have hφw : φ.toEquiv (w n).val = Sum.inl (w n) :=
        infiniteLollipopIsoGraphWithTail_apply_lt (Nat.succ_pos n) (w n).isLt
      have hU_adj : ∀ f, graphWithTailAdjOp (⊤ : SimpleGraph (Fin (n + 1)))
          ⟨n, Nat.lt_succ_self n⟩ (U f) = U (lollipopAdjOp (n + 1) f) := fun f ↦ by
        rw [graphWithTailAdjOp_eq, lollipopAdjOp_eq]
        exact equivUnitary_adjOpOfBddDegree φ (isLocallyFinite_infiniteLollipop (n + 1))
          (isLocallyFinite_graphWithTail _ _) (card_neighborSet_infiniteLollipop_le (n + 1))
          (card_neighborSet_graphWithTail_le _ _) f
      have hU_ham : ∀ f,
          searchHamiltonian
            (graphWithTailAdjOp (⊤ : SimpleGraph (Fin (n + 1))) ⟨n, Nat.lt_succ_self n⟩)
            (n + 1 : ℝ) (Sum.inl (w n)) (U f) =
          U (lollipopHamiltonian (n + 1) ((n + 1 : ℕ) : ℝ) (w n).val f) := fun f ↦ by
        rw [lollipopHamiltonian_apply, searchHamiltonian_apply, map_add, map_smul, hU_adj, ← hφw,
          equivUnitary_rankOneProj]
        push_cast; rfl
      have hU_walk := linearIsometryEquiv_quantumWalk_apply U hU_ham
        (Real.pi / (2 * Real.sqrt (n + 1 : ℝ))) (lollipopInitVec (n + 1))
      have hU_basis : U (basisVec (w n).val) = basisVec (Sum.inl (w n) : Fin (n + 1) ⊕ ℕ) := by
        rw [← hφw]; exact equivUnitary_basisVec φ.toEquiv (w n).val
      rw [hU_walk, ← hU_basis, LinearIsometryEquiv.inner_map_map]
      push_cast; rfl
    rw [htrans]
    have hw_eq : w_nat (n + 1) = (w n).val := by simp [w_nat]
    have hgt : 1 / 2 < ‖⟪basisVec (w_nat (n + 1)),
        quantumWalk (lollipopHamiltonian (n + 1) ((n + 1 : ℕ) : ℝ) (w_nat (n + 1)))
          (Real.pi / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)))
          (lollipopInitVec (n + 1))⟫_ℂ‖ := hn
    rw [hw_eq] at hgt
    exact le_of_lt hgt

end Papers.arxiv_2301_07251
