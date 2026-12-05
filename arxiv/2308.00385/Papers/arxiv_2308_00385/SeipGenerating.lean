module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Papers.arxiv_2308_00385.SquareWeierstrass
public import PaperLib.Analysis.SeipSamplingInterpolation.PerturbedLatticeSigma

import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenSufficiency
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Seip–Wallstén Generating Function and Node Derivative Lower Bound

This module constructs the minimal-length minimal-argument reindexing `reindexedSeq` and the
Seip–Wallstén generating function `seipGeneratingFun` (`g_Γ`) for separated sequences `Δ`-uniformly
close to `Λ_β`, proving locally uniform convergence, exact simple zeros along `Γ`, evaluation
`‖g_Γ(0)‖ = dist(Γ, 0)` at the origin, two-sided master growth bounds, and the node derivative
lower bound (`g_property`) for Philipp Grohs, Lukas Liehr, and Martin Rathmair's *"Phase retrieval
in Fock space and perturbation of Liouville sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`),
under standard Lean axioms.

## Main declarations

- Minimal-norm minimal-argument reindexing: `minNormArgIndex`, `reindexedSeq`,
  `reindexedSeq_injective`, `range_reindexedSeq`, `norm_reindexedSeq_zero_le`,
  `reindexedSeq_ne_zero_of_ne`, `reindexedSeq_isDeltaUniformlyClose`.
- Seip–Wallstén generating function: `gProdN`, `seipGeneratingFun`,
  `tendstoLocallyUniformly_gProdN`, `differentiable_seipGeneratingFun`,
  `seipGeneratingFun_eq_zero_iff`, `deriv_seipGeneratingFun_ne_zero`,
  `norm_seipGeneratingFun_zero`.
- Master growth bounds and node derivative lower bound: `seipGeneratingFun_master_bounds`,
  `exists_deriv_lowerBound_seipGeneratingFun`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 4.1 (`main.tex:492-507`, `\label{g_property}`): `minNormArgIndex`, `reindexedSeq`,
  `seipGeneratingFun`, `norm_seipGeneratingFun_zero`,
  `exists_deriv_lowerBound_seipGeneratingFun`.

## Formalization notes

In `main.tex:494-498`, the literal formula places the `argmin` point `γ_{00}` in the leading factor
`(z - γ_{00})` while indexing the product over `(m, n) ≠ (0, 0)` without reindexing `γ` when the
minimal-length element occurs at `(m₀, n₀) ≠ (0, 0)`. `seipGeneratingFun` repairs this by applying
`reindexedSeq` (`Equiv.swap (0, 0) (minNormArgIndex hsep)`), and `LagrangeInterpolation.lean`
contains the explicit counterexample refuting the un-reindexed product.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2308_00385

/-! ### 2. Minimal-Length Minimal-Argument Reindexing and Generating Function `g_Γ` -/

private lemma exists_minNormArgIndex {γ : ℤ × ℤ → ℂ}
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) :
    ∃ p_star : ℤ × ℤ, (∀ p : ℤ × ℤ, ‖γ p_star‖ ≤ ‖γ p‖) ∧
      (∀ p : ℤ × ℤ, ‖γ p‖ = ‖γ p_star‖ → Complex.arg (γ p_star) ≤ Complex.arg (γ p)) := by
  classical
  obtain ⟨δ, hδ⟩ := hsep
  have hfin := hδ.finite_inter_closedBall 0 ‖γ (0, 0)‖; let S₀ := hfin.toFinset
  have h0_mem : γ (0, 0) ∈ S₀ :=
    hfin.mem_toFinset.mpr ⟨⟨(0, 0), rfl⟩, mem_closedBall_zero_iff.mpr le_rfl⟩
  obtain ⟨z₁, hz₁, hmin₁⟩ := S₀.exists_min_image norm ⟨γ (0, 0), h0_mem⟩
  let S₁ := S₀.filter (fun z ↦ ‖z‖ = ‖z₁‖)
  obtain ⟨z₂, hz₂, hmin₂⟩ := S₁.exists_min_image Complex.arg ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, rfl⟩⟩
  have hz₂_norm : ‖z₂‖ = ‖z₁‖ := (Finset.mem_filter.mp hz₂).2
  obtain ⟨p_star, hp_star⟩ := (hfin.mem_toFinset.mp (Finset.mem_filter.mp hz₂).1).1
  refine ⟨p_star, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hp_star, hz₂_norm]; by_cases hle : ‖γ p‖ ≤ ‖γ (0, 0)‖
    · exact hmin₁ (γ p) (hfin.mem_toFinset.mpr ⟨⟨p, rfl⟩, mem_closedBall_zero_iff.mpr hle⟩)
    · push Not at hle; exact (hmin₁ (γ (0, 0)) h0_mem).trans hle.le
  · rw [hp_star]; exact hmin₂ (γ p) (Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨⟨p, rfl⟩, mem_closedBall_zero_iff.mpr (by
        rw [hp, hp_star, hz₂_norm]; exact hmin₁ (γ (0, 0)) h0_mem)⟩, hp.trans (hp_star ▸ hz₂_norm)⟩)

/-- Index `p_* ∈ ℤ × ℤ` minimizing `‖γ p‖` and breaking ties by minimal `Complex.arg (γ p)`. -/
def minNormArgIndex {γ : ℤ × ℤ → ℂ} (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) : ℤ × ℤ :=
  Classical.choose (exists_minNormArgIndex hsep)

/-- Minimal-norm property of `minNormArgIndex`. -/
theorem norm_minNormArgIndex_le {γ : ℤ × ℤ → ℂ}
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (p : ℤ × ℤ) :
    ‖γ (minNormArgIndex hsep)‖ ≤ ‖γ p‖ :=
  (Classical.choose_spec (exists_minNormArgIndex hsep)).1 p

/-- Minimal-argument tie-breaking property of `minNormArgIndex`. -/
theorem arg_minNormArgIndex_le {γ : ℤ × ℤ → ℂ}
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) {p : ℤ × ℤ}
    (hp : ‖γ p‖ = ‖γ (minNormArgIndex hsep)‖) :
    Complex.arg (γ (minNormArgIndex hsep)) ≤ Complex.arg (γ p) :=
  (Classical.choose_spec (exists_minNormArgIndex hsep)).2 p hp

/-- Repaired minimal-length minimal-argument reindexing swapping `(0, 0)` with
`minNormArgIndex hsep`. -/
def reindexedSeq (γ : ℤ × ℤ → ℂ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) :
    ℤ × ℤ → ℂ := γ ∘ Equiv.swap (0, 0) (minNormArgIndex hsep)

/-- Definitional equation for `reindexedSeq`. -/
theorem reindexedSeq_def (γ : ℤ × ℤ → ℂ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) :
    reindexedSeq γ hsep = γ ∘ Equiv.swap (0, 0) (minNormArgIndex hsep) := by rfl

/-- Evaluation of `reindexedSeq`. -/
@[simp, grind =]
theorem reindexedSeq_apply (γ : ℤ × ℤ → ℂ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (p : ℤ × ℤ) : reindexedSeq γ hsep p = γ (Equiv.swap (0, 0) (minNormArgIndex hsep) p) := by rfl

/-- `reindexedSeq γ hsep` preserves injectivity of `γ`. -/
theorem reindexedSeq_injective {γ : ℤ × ℤ → ℂ} (hγ : Function.Injective γ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) :
    Function.Injective (reindexedSeq γ hsep) := hγ.comp (Equiv.injective _)

/-- `reindexedSeq γ hsep` has the same image as `γ`. -/
@[simp, grind =]
theorem range_reindexedSeq (γ : ℤ × ℤ → ℂ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) :
    Set.range (reindexedSeq γ hsep) = Set.range γ := by
  rw [reindexedSeq_def, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

/-- The `(0, 0)`-term of `reindexedSeq γ hsep` has minimal norm among all terms. -/
theorem norm_reindexedSeq_zero_le {γ : ℤ × ℤ → ℂ}
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (p : ℤ × ℤ) :
    ‖reindexedSeq γ hsep (0, 0)‖ ≤ ‖reindexedSeq γ hsep p‖ := by
  simp only [reindexedSeq_apply, Equiv.swap_apply_left]; exact norm_minNormArgIndex_le hsep _

/-- For injective `γ`, every nonzero index `p ≠ (0, 0)` has `reindexedSeq γ hsep p ≠ 0`. -/
theorem reindexedSeq_ne_zero_of_ne {γ : ℤ × ℤ → ℂ} (hγ : Function.Injective γ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    reindexedSeq γ hsep p ≠ 0 := by
  intro h0; have hle : ‖reindexedSeq γ hsep (0, 0)‖ ≤ 0 := by
    have h := norm_reindexedSeq_zero_le hsep p; rw [h0, norm_zero] at h; exact h
  exact hp ((reindexedSeq_injective hγ hsep) (h0.trans (norm_le_zero_iff.mp hle).symm))

/-- Swapping `(0, 0)` with `minNormArgIndex hsep` preserves `O(Δ)` uniform closeness to
`squareLatticeSeq β` with constant `3 * Δ`. -/
theorem reindexedSeq_isDeltaUniformlyClose {β Δ : ℝ} {γ : ℤ × ℤ → ℂ}
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    IsDeltaUniformlyClose (3 * Δ) (reindexedSeq γ hsep) (squareLatticeSeq β) := by
  rw [isDeltaUniformlyClose_iff] at huc ⊢; rcases huc with ⟨hΔ, huc⟩
  have hlam0 : squareLatticeSeq β (0, 0) = 0 := by simp
  have hγ0_le : ‖γ (0, 0)‖ ≤ Δ := by simpa [hlam0] using huc (0, 0)
  set p_star := minNormArgIndex hsep
  have hγstar_le : ‖γ p_star‖ ≤ Δ := (norm_minNormArgIndex_le hsep (0, 0)).trans hγ0_le
  refine ⟨by linarith, fun p ↦ ?_⟩; simp only [reindexedSeq_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simpa [hlam0] using hγstar_le.trans (by linarith)
  · subst h2
    have hlam_star : ‖squareLatticeSeq β p_star‖ ≤ 2 * Δ := by
      have := norm_sub_norm_le (squareLatticeSeq β p_star) (γ p_star)
      rw [norm_sub_rev] at this; linarith [huc p_star]
    calc ‖γ (0, 0) - squareLatticeSeq β p_star‖ ≤ ‖γ (0, 0)‖ + ‖squareLatticeSeq β p_star‖ :=
          norm_sub_le _ _
      _ ≤ 3 * Δ := by linarith
  · exact (huc p).trans (by linarith)

/-- Finite symmetric product approximating the Seip–Wallstén generating function `g_Γ`. -/
def gProdN (β : ℝ) (γ : ℤ × ℤ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  (z - γ (0, 0)) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
    (1 - z / γ p) * Complex.exp (z / γ p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2))

/-- Definitional equation for `gProdN`. -/
theorem gProdN_def (β : ℝ) (γ : ℤ × ℤ → ℂ) (N : ℕ) (z : ℂ) :
    gProdN β γ N z = (z - γ (0, 0)) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
      (1 - z / γ p) * Complex.exp (z / γ p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) := by rfl

/-- Evaluation of `gProdN`. -/
@[simp, grind =]
theorem gProdN_apply (β : ℝ) (γ : ℤ × ℤ → ℂ) (N : ℕ) (z : ℂ) :
    gProdN β γ N z = (z - γ (0, 0)) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
      (1 - z / γ p) * Complex.exp (z / γ p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) := by rfl

/-- Seip–Wallstén generating function `g_Γ` associated with a uniformly discrete sequence `γ`,
defined via the repaired minimal-length minimal-argument reindexing `reindexedSeq γ hsep`. -/
def seipGeneratingFun (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (z : ℂ) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ gProdN β (reindexedSeq γ hsep) N z)

/-- Definitional equation for `seipGeneratingFun`. -/
theorem seipGeneratingFun_def (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (z : ℂ) :
    seipGeneratingFun β γ hsep z =
      limUnder atTop (fun N : ℕ ↦ gProdN β (reindexedSeq γ hsep) N z) := by rfl

/-- Evaluation of `seipGeneratingFun`. -/
@[simp, grind =]
theorem seipGeneratingFun_apply (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (z : ℂ) :
    seipGeneratingFun β γ hsep z =
      limUnder atTop (fun N : ℕ ↦ gProdN β (reindexedSeq γ hsep) N z) := by rfl

private lemma norm_log_one_sub_add_add_sq_div_two_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 - u) + u + u ^ 2 / 2‖ ≤ 2 * ‖u‖ ^ 3 := by
  let ψ : ℂ → ℂ := fun t ↦ Complex.log (1 - t) + t + t ^ 2 / 2
  have hd : ∀ t ∈ closedBall (0 : ℂ) ‖u‖, HasDerivAt ψ (-(t ^ 2) / (1 - t)) t := fun t ht ↦ by
    have ht_le : ‖t‖ ≤ 1 / 2 := (mem_closedBall_zero_iff.mp ht).trans hu
    have hre : 0 < (1 - t).re := by
      have := (Complex.abs_re_le_norm t).trans ht_le
      rw [sub_re, one_re]; linarith [le_abs_self t.re]
    have h1t : (1 - t : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; linarith
    refine (((((hasDerivAt_id t).const_sub 1).clog (Or.inl hre)).add
      (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [h1t]; ring
  have hb : ∀ t ∈ closedBall (0 : ℂ) ‖u‖, ‖deriv ψ t‖ ≤ 2 * ‖u‖ ^ 2 := fun t ht ↦ by
    rw [(hd t ht).deriv, norm_div, norm_neg, norm_pow]
    have ht_le : ‖t‖ ≤ ‖u‖ := mem_closedBall_zero_iff.mp ht
    have h1t : 1 / 2 ≤ ‖1 - t‖ := by
      have := norm_sub_norm_le (1 : ℂ) t; simp only [norm_one] at this; linarith [ht_le.trans hu]
    calc ‖t‖ ^ 2 / ‖1 - t‖ ≤ ‖u‖ ^ 2 / (1 / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) ht_le 2) (by norm_num) h1t
      _ = 2 * ‖u‖ ^ 2 := by ring
  simpa [ψ, Complex.log_one, show (2 * ‖u‖ ^ 2) * ‖u‖ = 2 * ‖u‖ ^ 3 by ring] using
    (convex_closedBall (0 : ℂ) ‖u‖).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hd t ht).differentiableAt) hb
      (mem_closedBall_self (norm_nonneg u)) (mem_closedBall_zero_iff.mpr le_rfl)

private lemma sum_latticeBox_sdiff_inv_cube {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ p ∈ Complex.latticeBox M \ Complex.latticeBox N, (((Complex.latticeLInf p : ℝ)) ^ 3)⁻¹ ≤
      8 / (N : ℝ) := by
  refine sum_shell_inv_pow_le (fun h _ hp ↦ Complex.mem_latticeBox_iff.mpr
    ((Complex.mem_latticeBox_iff.mp hp).trans h)) 3 (by norm_num) (fun j hj ↦ ?_) hN hNM
  have hcard : (Complex.latticeBox (j + 1) \ Complex.latticeBox j).card = 8 * (j + 1) := by
    rw [Finset.card_sdiff_of_subset (fun _ hp ↦ Complex.mem_latticeBox_iff.mpr
        ((Complex.mem_latticeBox_iff.mp hp).trans (Nat.le_succ _))),
      Complex.card_latticeBox, Complex.card_latticeBox]
    zify [show (2 * j + 1) ^ 2 ≤ (2 * (j + 1) + 1) ^ 2 by nlinarith]; ring
  rw [Finset.sum_congr rfl (fun p hp ↦ by
      simp only [Finset.mem_sdiff, Complex.mem_latticeBox_iff] at hp
      rw [show Complex.latticeLInf p = j + 1 by omega]), Finset.sum_const, hcard, nsmul_eq_mul]
  exact (by push_cast; ring : ((8 * (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 3)⁻¹ =
      8 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 3)⁻¹)).le.trans
    (mul_le_mul_of_nonneg_left (inv_pow_le_inv_sub (k := 3) (by omega) hj) (by norm_num))

private lemma gProdN_eq_inner_mul_outer {β : ℝ} (hβ : 0 < β) {γ' : ℤ × ℤ → ℂ}
    (hγ'_ne : ∀ p : ℤ × ℤ, p ≠ (0, 0) → γ' p ≠ 0) {N₀ N : ℕ} (hN : N₀ ≤ N) (z : ℂ) :
    let C₀ : ℂ := ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (-γ' p)⁻¹
    let K₁ : ℂ := ∑ p ∈ (Complex.latticeBox N₀).erase (0, 0), (γ' p)⁻¹
    C₀ ≠ 0 ∧ gProdN β γ' N z =
      (C₀ * Complex.exp (K₁ * z) * ∏ p ∈ Complex.latticeBox N₀, (z - γ' p)) *
        ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - z / γ' p) * Complex.exp (z / γ' p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) := by
  intro C₀ K₁; have ha : 0 < Real.sqrt (Real.pi / β) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦
    inv_ne_zero (neg_ne_zero.mpr (hγ'_ne p (Finset.mem_erase.mp hp).1)), ?_⟩
  have hsub : (Complex.latticeBox N₀).erase (0, 0) ⊆ (Complex.latticeBox N).erase (0, 0) :=
    fun _ hp ↦ by
      simp only [Finset.mem_erase, Complex.mem_latticeBox_iff] at hp ⊢; exact ⟨hp.1, hp.2.trans hN⟩
  have hsdiff : (Complex.latticeBox N).erase (0, 0) \ (Complex.latticeBox N₀).erase (0, 0) =
      Complex.latticeBox N \ Complex.latticeBox N₀ := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_erase, Complex.mem_latticeBox_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, fun h ↦ h2 ⟨h1.1, h⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨fun h0 ↦ h2 (by simp [h0, Complex.latticeLInf_def]), h1⟩, fun h ↦ h2 h.2⟩⟩
  rw [gProdN_apply, ← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff,
    hsdiff, ← mul_assoc]; congr 1
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_add_distrib,
    show ∑ p ∈ (Complex.latticeBox N₀).erase (0, 0), z / γ' p = K₁ * z by
      dsimp only [K₁]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, mul_comm],
    show ∑ p ∈ (Complex.latticeBox N₀).erase (0, 0), z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2) = 0 by
      rw [show (∑ p ∈ (Complex.latticeBox N₀).erase (0, 0),
          z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) =
          (z ^ 2 / 2) * ∑ p ∈ (Complex.latticeBox N₀).erase (0, 0),
            ((Complex.squareLatticePoint (Real.sqrt (Real.pi / β)) p)⁻¹) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [inv_pow, squareLatticeSeq_def]; ring,
        sum_latticeBox_erase_inv_pow ha.ne' N₀ (Or.inr rfl), mul_zero], add_zero]
  have hprod : ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (1 - z / γ' p) =
      C₀ * ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (z - γ' p) := by
    dsimp only [C₀]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hw := hγ'_ne p (Finset.mem_erase.mp hp).1; field_simp [hw]; ring
  rw [hprod, ← Finset.mul_prod_erase (Complex.latticeBox N₀) (fun p ↦ z - γ' p)
    (Complex.mem_latticeBox_iff.mpr (by simp [Complex.latticeLInf_def])) (a := (0, 0))]; ring

private lemma gProdN_ball_data {β Δ R : ℝ} (hβ : 0 < β) (hR : 1 ≤ R)
    {γ : ℤ × ℤ → ℂ} (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    let a : ℝ := Real.sqrt (Real.pi / β); let M : ℝ := 3 * Δ
    let N₀ : ℕ := max (Complex.perturbedCutoff a M) (Nat.ceil (32 * R / a) + 2)
    TendstoUniformlyOn (gProdN β (reindexedSeq γ hsep)) (seipGeneratingFun β γ hsep) atTop
      (ball 0 R) ∧ ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, seipGeneratingFun β γ hsep z =
        gProdN β (reindexedSeq γ hsep) N₀ z * Complex.exp (S z) := by
  intro a M N₀; have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  have huc' := reindexedSeq_isDeltaUniformlyClose hsep huc
  rw [isDeltaUniformlyClose_iff] at huc'; rcases huc' with ⟨hM, huc'⟩
  have hN₀_ge1 : 1 ≤ N₀ := le_trans (by rw [Complex.perturbedCutoff_def]; omega) (le_max_left _ _)
  have hN₀_cut : Complex.perturbedCutoff a M ≤ N₀ := le_max_left _ _
  have hN₀_mul : 32 * R + 2 * a ≤ a * (N₀ : ℝ) := by
    have h1 := (div_le_iff₀' ha).mp (Nat.le_ceil (32 * R / a))
    have h2 : (Nat.ceil (32 * R / a) : ℝ) + 2 ≤ (N₀ : ℝ) := by
      exact_mod_cast le_max_right (Complex.perturbedCutoff a M) (Nat.ceil (32 * R / a) + 2)
    nlinarith
  set γ' := reindexedSeq γ hsep
  let base : ℂ → ℂ := fun z ↦ (∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (-γ' p)⁻¹) *
    Complex.exp ((∑ p ∈ (Complex.latticeBox N₀).erase (0, 0), (γ' p)⁻¹) * z) *
    ∏ p ∈ Complex.latticeBox N₀, (z - γ' p)
  let box : ℕ → Finset (ℤ × ℤ) := fun k ↦ Complex.latticeBox k \ Complex.latticeBox N₀
  let fac : ℤ × ℤ → ℂ → ℂ := fun p z ↦
    (1 - z / γ' p) * Complex.exp (z / γ' p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2))
  have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have houtside : ∀ {m : ℕ} (_ : N₀ ≤ m) {z : ℂ}, z ∈ ball (0 : ℂ) R →
      ∀ p ∈ Complex.latticeBox m \ Complex.latticeBox N₀,
        ‖z / γ' p‖ ≤ 1 / 24 ∧ ‖z / squareLatticeSeq β p‖ ≤ 1 / 32 ∧
        ‖Complex.log (fac p z)‖ ≤
          (16 * (R + M) ^ 3 / a ^ 3) * (((Complex.latticeLInf p : ℝ)) ^ 3)⁻¹ := by
    intro m _ z hz p hp
    have hlt_n : N₀ < Complex.latticeLInf p :=
      Nat.lt_of_not_le (mt Complex.mem_latticeBox_iff.mpr (Finset.mem_sdiff.mp hp).2)
    have hlt : (N₀ : ℝ) + 1 ≤ (Complex.latticeLInf p : ℝ) := by exact_mod_cast hlt_n
    have hlam_gt : 4 * M + 2 * a < ‖squareLatticeSeq β p‖ := by
      rw [squareLatticeSeq_def]; change 4 * M + 2 * a < ‖Complex.squareLatticePoint a p‖
      have h1 := Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p
      have h2 := (div_le_iff₀' ha).mp (Nat.le_ceil (4 * M / a))
      have hN0c : (Complex.perturbedCutoff a M : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_cut
      rw [Complex.perturbedCutoff_def] at hN0c; push_cast at hN0c
      linarith [mul_le_mul_of_nonneg_left hlt ha.le, mul_le_mul_of_nonneg_left hN0c ha.le,
        show a * ((N₀ : ℝ) + 1) = a * (N₀ : ℝ) + a by ring,
        show a * ((Nat.ceil (4 * M / a) : ℝ) + 2) = a * (Nat.ceil (4 * M / a) : ℝ) + 2 * a by ring]
    have hlam_ge : 32 * R ≤ ‖squareLatticeSeq β p‖ := by
      rw [squareLatticeSeq_def]; have h1 := Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith : (N₀ : ℝ) ≤ (Complex.latticeLInf p : ℝ)) ha.le
      dsimp only [a] at h1; linarith
    have hγ_lo : (3 / 4 : ℝ) * ‖squareLatticeSeq β p‖ ≤ ‖γ' p‖ := by
      have := norm_sub_norm_le (squareLatticeSeq β p) (γ' p); rw [norm_sub_rev] at this
      linarith [huc' p]
    have hlam_pos : 0 < ‖squareLatticeSeq β p‖ := by linarith
    have hγ_pos : 0 < ‖γ' p‖ := by linarith
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hv : ‖z / squareLatticeSeq β p‖ ≤ 1 / 32 := by
      rw [norm_div, div_le_iff₀ hlam_pos]; linarith
    have hu : ‖z / γ' p‖ ≤ 1 / 24 := by rw [norm_div, div_le_iff₀ hγ_pos]; linarith
    refine ⟨hu, hv, ?_⟩; set u := z / γ' p; set v := z / squareLatticeSeq β p
    have hu_half : ‖u‖ ≤ 1 / 2 := hu.trans (by norm_num)
    have hlog_eq : Complex.log (fac p z) = Complex.log (1 - u) + u + v ^ 2 / 2 := by
      have h1u : 1 - u ≠ 0 := fun h0 ↦ by
        have h1 : ‖u‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        linarith
      have harg_lt : ‖Complex.log (1 - u) + u + v ^ 2 / 2‖ ≤ 1 := by
        have h2 : ‖v ^ 2 / 2‖ ≤ 1 / 32 := by
          rw [norm_div, norm_pow, h2_norm]; nlinarith [norm_nonneg v]
        linarith [norm_log_one_sub_le hu_half,
          norm_add_le (Complex.log (1 - u) + u) (v ^ 2 / 2), norm_add_le (Complex.log (1 - u)) u]
      have hexp : Complex.exp (Complex.log (1 - u) + u + v ^ 2 / 2) = fac p z := by
        dsimp only [fac]; rw [add_assoc, Complex.exp_add, Complex.exp_log h1u]; dsimp only [u, v]
        ring_nf
      have h_im := (Complex.abs_im_le_norm _).trans harg_lt
      rw [← hexp, Complex.log_exp] <;>
        linarith [(abs_le.mp h_im).1, (abs_le.mp h_im).2, Real.two_le_pi]
    rw [hlog_eq, show Complex.log (1 - u) + u + v ^ 2 / 2 =
      (Complex.log (1 - u) + u + u ^ 2 / 2) + (v - u) * (v + u) / 2 by ring]
    have hdiff : ‖v - u‖ ≤ (4 / 3 : ℝ) * M * R / ‖squareLatticeSeq β p‖ ^ 2 := by
      have hlam_ne : squareLatticeSeq β p ≠ 0 := norm_pos_iff.mp hlam_pos
      have hγ_ne : γ' p ≠ 0 := norm_pos_iff.mp hγ_pos
      dsimp only [v, u]; rw [show z / squareLatticeSeq β p - z / γ' p =
        z * (γ' p - squareLatticeSeq β p) / (squareLatticeSeq β p * γ' p) by
          field_simp [hlam_ne, hγ_ne], norm_div, norm_mul, norm_mul]
      exact (div_le_div₀ (by positivity) (mul_le_mul hzR (huc' p) (norm_nonneg _) (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hγ_lo hlam_pos.le)).trans_eq (by ring)
    have hu_le : ‖u‖ ≤ (4 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖ :=
      ((by dsimp only [u]; rw [norm_div] : ‖u‖ = ‖z‖ / ‖γ' p‖).trans_le
        ((div_le_div_of_nonneg_right hzR hγ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hγ_lo))).trans_eq (by ring)
    have hsum_vu : ‖v + u‖ ≤ (7 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖ := by
      have hv_le : ‖v‖ ≤ R / ‖squareLatticeSeq β p‖ := by
        dsimp only [v]; rw [norm_div]; exact div_le_div_of_nonneg_right hzR hlam_pos.le
      linarith [norm_add_le v u, show R / ‖squareLatticeSeq β p‖ +
        (4 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖ = (7 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖ by ring]
    have hlinf_pos : 0 < (Complex.latticeLInf p : ℝ) := by
      exact_mod_cast (by omega : 0 < Complex.latticeLInf p)
    have hinv : (‖squareLatticeSeq β p‖ ^ 3)⁻¹ ≤
        (a ^ 3)⁻¹ * (((Complex.latticeLInf p : ℝ)) ^ 3)⁻¹ := by
      rw [squareLatticeSeq_def, ← mul_inv, ← mul_pow]
      exact inv_anti₀ (pow_pos (mul_pos ha hlinf_pos) 3) (pow_le_pow_left₀ (by positivity)
        (Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p) 3)
    calc ‖(Complex.log (1 - u) + u + u ^ 2 / 2) + (v - u) * (v + u) / 2‖
        ≤ ‖Complex.log (1 - u) + u + u ^ 2 / 2‖ + ‖v - u‖ * ‖v + u‖ / 2 :=
          (norm_add_le _ _).trans (by rw [norm_div, norm_mul, h2_norm])
      _ ≤ 2 * ((4 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖) ^ 3 +
            ((4 / 3 : ℝ) * M * R / ‖squareLatticeSeq β p‖ ^ 2) *
              ((7 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖) / 2 :=
          add_le_add ((norm_log_one_sub_add_add_sq_div_two_le hu_half).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le 3) (by norm_num)))
            (div_le_div_of_nonneg_right (mul_le_mul hdiff hsum_vu (norm_nonneg _) (by positivity))
              (by norm_num))
      _ ≤ 16 * (R + M) ^ 3 * (‖squareLatticeSeq β p‖ ^ 3)⁻¹ := by
          rw [show 2 * ((4 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖) ^ 3 +
              ((4 / 3 : ℝ) * M * R / ‖squareLatticeSeq β p‖ ^ 2) *
                ((7 / 3 : ℝ) * R / ‖squareLatticeSeq β p‖) / 2 =
              ((128 / 27 : ℝ) * R ^ 3 + (14 / 9 : ℝ) * M * R ^ 2) *
                (‖squareLatticeSeq β p‖ ^ 3)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg R, sq_nonneg M]) (by positivity)
      _ ≤ (16 * (R + M) ^ 3 / a ^ 3) * (((Complex.latticeLInf p : ℝ)) ^ 3)⁻¹ :=
          (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)
  let C_R : ℝ := (16 * (R + M) ^ 3 / a ^ 3) * 8
  have htail : Tendsto (fun m : ℕ ↦ C_R / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbox_mono : ∀ {m n : ℕ}, m ≤ n → box m ⊆ box n := fun hmn _ hp ↦ by
    simp only [box, Finset.mem_sdiff, Complex.mem_latticeBox_iff] at hp ⊢
    exact ⟨hp.1.trans hmn, hp.2⟩
  have hbox_sdiff : ∀ {m n : ℕ}, N₀ ≤ m → m ≤ n → box n \ box m =
      Complex.latticeBox n \ Complex.latticeBox m := fun hm hmn ↦ by
    ext p; simp only [box, Finset.mem_sdiff, Complex.mem_latticeBox_iff]; omega
  have hbase_cont : Continuous base := by
    change Continuous fun z ↦ _ * Complex.exp _ * _; fun_prop
  obtain ⟨hunif, S, hS_an, hS_eq⟩ := tendstoUniformlyOn_ball_of_log_cauchy hbox_mono
    hbase_cont (fac := fac) (fun p ↦ by dsimp only [fac]; fun_prop)
    (R := R) (show 0 < R by linarith) N₀ (fun m ↦ C_R / (m : ℝ)) htail
    (fun {m n} hm hmn {z} hz p hp ↦ by
      rw [hbox_sdiff hm hmn] at hp
      obtain ⟨hu, hv, _⟩ := houtside (hm.trans hmn) hz p (by
        simp only [Finset.mem_sdiff, Complex.mem_latticeBox_iff] at hp ⊢; omega)
      set u := z / γ' p; set v := z / squareLatticeSeq β p
      have hv2 : ‖v ^ 2 / 2‖ ≤ 1 / 16 := by
        rw [norm_div, norm_pow, h2_norm]; nlinarith [norm_nonneg v]
      have hw : ‖u + v ^ 2 / 2‖ ≤ 1 / 8 := (norm_add_le _ _).trans (by linarith)
      have hexp1 : Real.exp 1 ≤ 3 := by
        have hb := Real.exp_bound (x := 1) (by norm_num) (n := 4) (by norm_num)
        rw [abs_le] at hb; norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith [hb.2]
      have hexp_sub : ‖Complex.exp (u + v ^ 2 / 2) - 1‖ ≤ 3 * ‖u + v ^ 2 / 2‖ := by
        have h1 := norm_exp_sub_exp_le (B := 1) (hw.trans (by norm_num))
          (by rw [norm_zero]; exact zero_le_one)
        rw [Complex.exp_zero, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _))
      have hexp_le : ‖Complex.exp (u + v ^ 2 / 2)‖ ≤ 3 := by
        rw [Complex.norm_exp]
        exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hw.trans (by norm_num)))).trans
          hexp1
      rw [show fac p z - 1 = (Complex.exp (u + v ^ 2 / 2) - 1) - u * Complex.exp (u + v ^ 2 / 2) by
        dsimp only [fac, u, v]; ring_nf]
      calc ‖(Complex.exp (u + v ^ 2 / 2) - 1) - u * Complex.exp (u + v ^ 2 / 2)‖
          ≤ ‖Complex.exp (u + v ^ 2 / 2) - 1‖ + ‖u‖ * ‖Complex.exp (u + v ^ 2 / 2)‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ 3 * (1 / 8) + (1 / 24) * 3 := by nlinarith [norm_nonneg u]
        _ = 1 / 2 := by norm_num)
    (fun {m n} hm hmn {z} hz ↦ (norm_sum_le _ _).trans (by
      rw [hbox_sdiff hm hmn]
      calc ∑ p ∈ Complex.latticeBox n \ Complex.latticeBox m, ‖Complex.log (fac p z)‖
          ≤ ∑ p ∈ Complex.latticeBox n \ Complex.latticeBox m,
              (16 * (R + M) ^ 3 / a ^ 3) * (((Complex.latticeLInf p : ℝ)) ^ 3)⁻¹ :=
            Finset.sum_le_sum fun p hp ↦ (houtside (hm.trans hmn) hz p (by
              simp only [Finset.mem_sdiff, Complex.mem_latticeBox_iff] at hp ⊢; omega)).2.2
        _ ≤ C_R / (m : ℝ) := by
            rw [← Finset.mul_sum]; dsimp only [C_R]
            rw [mul_div_assoc (16 * (R + M) ^ 3 / a ^ 3) 8 (m : ℝ)]
            exact mul_le_mul_of_nonneg_left
              (sum_latticeBox_sdiff_inv_cube (hN₀_ge1.trans hm) hmn)
              (show 0 ≤ 16 * (R + M) ^ 3 / a ^ 3 by positivity)))
  have hmatch : ∀ {k : ℕ}, N₀ ≤ k → ∀ z : ℂ, base z * ∏ p ∈ box k, fac p z = gProdN β γ' k z :=
    fun hk z ↦
      (gProdN_eq_inner_mul_outer hβ (fun _ hp ↦ reindexedSeq_ne_zero_of_ne hγ hsep hp) hk z).2.symm
  have hunif_g : TendstoUniformlyOn (gProdN β γ')
      (fun z ↦ limUnder atTop (fun k ↦ base z * ∏ p ∈ box k, fac p z)) atTop (ball 0 R) :=
    hunif.congr (eventually_atTop.mpr ⟨N₀, fun _ hk z _ ↦ hmatch hk z⟩)
  have hlim_g : ∀ z ∈ ball (0 : ℂ) R, seipGeneratingFun β γ hsep z =
      limUnder atTop (fun k ↦ base z * ∏ p ∈ box k, fac p z) :=
    fun z hz ↦ (hunif_g.tendsto_at hz).limUnder_eq
  refine ⟨hunif_g.congr_right fun z hz ↦ (hlim_g z hz).symm, S, hS_an, fun z hz ↦ ?_⟩
  rw [hlim_g z hz]; exact (hS_eq z hz).trans (by dsimp only; rw [hmatch le_rfl z])

/-- Locally uniform convergence on `ℂ` of `gProdN β (reindexedSeq γ hsep) N z` to
`seipGeneratingFun β γ hsep z`. -/
theorem tendstoLocallyUniformly_gProdN {β Δ : ℝ} (hβ : 0 < β) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    TendstoLocallyUniformly (gProdN β (reindexedSeq γ hsep))
      (seipGeneratingFun β γ hsep) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  exact (gProdN_ball_data hβ (R := max r 1 + 1) (by linarith [le_max_right r 1]) hγ hsep huc).1.mono
    (hr.trans fun z hz ↦ by
      rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hz, le_max_left r 1])

/-- The generating function `seipGeneratingFun β γ hsep` is entire (`Differentiable ℂ`). -/
theorem differentiable_seipGeneratingFun {β Δ : ℝ} (hβ : 0 < β) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    Differentiable ℂ (seipGeneratingFun β γ hsep) := by
  rw [← differentiableOn_univ]
  exact ((tendstoLocallyUniformly_gProdN hβ hγ hsep huc).tendstoLocallyUniformlyOn
    (s := univ)).differentiableOn (Eventually.of_forall fun N ↦ by
      change DifferentiableOn ℂ (fun z : ℂ ↦ (z - _) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0), _)
        univ; fun_prop) isOpen_univ

/-- The zero set of `seipGeneratingFun β γ hsep` is precisely `Set.range γ`. -/
theorem seipGeneratingFun_eq_zero_iff {β Δ : ℝ} (hβ : 0 < β) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) (z : ℂ) :
    seipGeneratingFun β γ hsep z = 0 ↔ z ∈ Set.range γ := by
  set γ' := reindexedSeq γ hsep; rw [← range_reindexedSeq γ hsep]
  refine ⟨fun hz ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨_, S, _, heq⟩ :=
      gProdN_ball_data hβ (R := ‖z‖ + 2) (by linarith [norm_nonneg z]) hγ hsep huc
    rw [heq z (mem_ball_zero_iff.mpr (by linarith)), mul_eq_zero] at hz
    have hprod := hz.resolve_right (Complex.exp_ne_zero _)
    rw [gProdN_apply, mul_eq_zero, Finset.prod_eq_zero_iff] at hprod
    rcases hprod with h0 | ⟨p, hp, hfac⟩
    · exact ⟨(0, 0), (sub_eq_zero.mp h0).symm⟩
    · rw [mul_eq_zero] at hfac
      have h1z := hfac.resolve_right (Complex.exp_ne_zero _)
      have hp_ne := reindexedSeq_ne_zero_of_ne hγ hsep (Finset.mem_erase.mp hp).1
      exact ⟨p, ((div_eq_one_iff_eq hp_ne).mp (sub_eq_zero.mp h1z).symm).symm⟩
  · subst hq
    have h1 := ((tendstoLocallyUniformly_gProdN hβ hγ hsep huc).tendstoLocallyUniformlyOn
      (s := univ)).tendsto_at (mem_univ (γ' q))
    have hev : ∀ᶠ N in atTop, gProdN β γ' N (γ' q) = 0 :=
      eventually_atTop.mpr ⟨Complex.latticeLInf q, fun N hN ↦ by
        rw [gProdN_apply, mul_eq_zero]; by_cases hq0 : q = (0, 0)
        · left; simp [hq0]
        · right; refine Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨hq0, Complex.mem_latticeBox_iff.mpr hN⟩) ?_
          rw [div_self (reindexedSeq_ne_zero_of_ne hγ hsep hq0), sub_self, zero_mul]⟩
    exact tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds

/-- Every node `γ q` is a simple zero of `seipGeneratingFun β γ hsep`:
`deriv (seipGeneratingFun β γ hsep) (γ q) ≠ 0`. -/
theorem deriv_seipGeneratingFun_ne_zero {β Δ : ℝ} (hβ : 0 < β) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) (q : ℤ × ℤ) :
    deriv (seipGeneratingFun β γ hsep) (γ q) ≠ 0 := by
  set γ' := reindexedSeq γ hsep; set q' := Equiv.swap (0, 0) (minNormArgIndex hsep) q
  have hq'_eq : γ' q' = γ q := by simp only [γ', q', reindexedSeq_apply, Equiv.swap_apply_self]
  let z₀ := γ q
  obtain ⟨_, S, hS_an, heq⟩ :=
    gProdN_ball_data hβ (R := ‖z₀‖ + 2) (by linarith [norm_nonneg z₀]) hγ hsep huc
  set a := Real.sqrt (Real.pi / β); set M := 3 * Δ
  set N₀ := max (Complex.perturbedCutoff a M) (Nat.ceil (32 * (‖z₀‖ + 2) / a) + 2)
  have hzm : z₀ ∈ ball (0 : ℂ) (‖z₀‖ + 2) := mem_ball_zero_iff.mpr (by linarith)
  have hN₀_cut : Complex.perturbedCutoff a M ≤ N₀ := le_max_left _ _
  have hq'_box : q' ∈ Complex.latticeBox N₀ := Complex.mem_latticeBox_iff.mpr (by
    have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
    have huc' := reindexedSeq_isDeltaUniformlyClose hsep huc
    rw [isDeltaUniformlyClose_iff] at huc'; rcases huc' with ⟨hM, huc'⟩
    have h1 := Complex.mul_latticeLInf_le_norm_squareLatticePoint ha q'
    have h2 : ‖Complex.squareLatticePoint a q'‖ ≤ ‖z₀‖ + M := by
      have hsub := norm_sub_norm_le (squareLatticeSeq β q') (γ' q')
      rw [norm_sub_rev, hq'_eq, squareLatticeSeq_def] at hsub
      have hd : ‖γ q - Complex.squareLatticePoint a q'‖ ≤ 3 * Δ := by
        have := huc' q'; change ‖γ' q' - squareLatticeSeq β q'‖ ≤ 3 * Δ at this
        rw [hq'_eq, squareLatticeSeq_def] at this; exact this
      dsimp only [M]; linarith
    have h3 : (Complex.latticeLInf q' : ℝ) ≤ (‖z₀‖ + M) / a := (le_div_iff₀' ha).mpr (by linarith)
    have hMc : 4 * M ≤ a * (N₀ : ℝ) := by
      have h1' := (div_le_iff₀' ha).mp (Nat.le_ceil (4 * M / a))
      have h2' : (Complex.perturbedCutoff a M : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_cut
      rw [Complex.perturbedCutoff_def] at h2'; push_cast at h2'; nlinarith
    have hN₀_r : (Nat.ceil (32 * (‖z₀‖ + 2) / a) : ℝ) + 2 ≤ (N₀ : ℝ) := by
      exact_mod_cast le_max_right (Complex.perturbedCutoff a M) (Nat.ceil (32 * (‖z₀‖ + 2) / a) + 2)
    have h2' : 32 * (‖z₀‖ + 2) / a ≤ (N₀ : ℝ) := by linarith [Nat.le_ceil (32 * (‖z₀‖ + 2) / a)]
    have hdiv_z : ‖z₀‖ / a ≤ (N₀ : ℝ) / 32 := by
      have h32 : 32 * (‖z₀‖ / a) ≤ 32 * (‖z₀‖ + 2) / a := by
        rw [← mul_div_assoc]; gcongr; linarith [norm_nonneg z₀]
      linarith
    have hdiv_M : M / a ≤ (N₀ : ℝ) / 4 := by
      rw [div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 4)]; linarith
    have h4 : (‖z₀‖ + M) / a ≤ (N₀ : ℝ) := by
      have : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      linarith [show (‖z₀‖ + M) / a = ‖z₀‖ / a + M / a by ring]
    exact_mod_cast h3.trans h4)
  have hγ'_ne : ∀ p : ℤ × ℤ, p ≠ (0, 0) → γ' p ≠ 0 :=
    fun _ hp ↦ reindexedSeq_ne_zero_of_ne hγ hsep hp
  obtain ⟨hC₀_ne, _⟩ := gProdN_eq_inner_mul_outer hβ hγ'_ne (le_rfl : N₀ ≤ N₀) z₀
  let C₀ := ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (-γ' p)⁻¹
  let K₁ := ∑ p ∈ (Complex.latticeBox N₀).erase (0, 0), (γ' p)⁻¹
  let Q : ℂ → ℂ := fun w ↦ C₀ * Complex.exp (K₁ * w) *
    (∏ p ∈ (Complex.latticeBox N₀).erase q', (w - γ' p)) * Complex.exp (S w)
  have hQ_diff : DifferentiableAt ℂ Q z₀ := by
    have hS_diff : DifferentiableAt ℂ S z₀ := (hS_an z₀ hzm).differentiableAt
    change DifferentiableAt ℂ (fun w ↦ C₀ * Complex.exp (K₁ * w) *
      (∏ p ∈ (Complex.latticeBox N₀).erase q', (w - γ' p)) * Complex.exp (S w)) z₀; fun_prop
  have hQ_ne : Q z₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hC₀_ne (Complex.exp_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr fun heq_p ↦
      Finset.ne_of_mem_erase hp (reindexedSeq_injective hγ hsep (heq_p.symm.trans hq'_eq.symm))))
    (Complex.exp_ne_zero _)
  have hev_eq : seipGeneratingFun β γ hsep =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) * Q w := by
    filter_upwards [isOpen_ball.mem_nhds hzm] with w hw
    rw [heq w hw, (gProdN_eq_inner_mul_outer hβ hγ'_ne (le_rfl : N₀ ≤ N₀) w).2,
      Finset.sdiff_self, Finset.prod_empty, mul_one,
      ← Finset.mul_prod_erase (Complex.latticeBox N₀) (fun p ↦ w - γ' p) hq'_box, hq'_eq]
    dsimp only [Q, C₀, K₁]; ring
  have hd : HasDerivAt (fun w ↦ (w - z₀) * Q w) (1 * Q z₀ + (z₀ - z₀) * deriv Q z₀) z₀ :=
    ((hasDerivAt_id z₀).sub_const z₀).mul hQ_diff.hasDerivAt
  rw [hev_eq.deriv_eq, hd.deriv]; simpa using hQ_ne

/-- At the origin, `‖seipGeneratingFun β γ hsep 0‖` equals the minimal node norm
`‖reindexedSeq γ hsep (0, 0)‖`. -/
theorem norm_seipGeneratingFun_zero {β Δ : ℝ} (hβ : 0 < β) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    ‖seipGeneratingFun β γ hsep 0‖ = ‖reindexedSeq γ hsep (0, 0)‖ := by
  have h1 := ((tendstoLocallyUniformly_gProdN hβ hγ hsep huc).tendstoLocallyUniformlyOn
    (s := univ)).tendsto_at (mem_univ (0 : ℂ))
  have h0 : ∀ N : ℕ, gProdN β (reindexedSeq γ hsep) N 0 = -reindexedSeq γ hsep (0, 0) := fun N ↦ by
    simp only [gProdN_apply, zero_sub, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Complex.exp_zero, mul_one, sub_zero, Finset.prod_const_one]
  simp_rw [h0] at h1; rw [tendsto_nhds_unique h1 tendsto_const_nhds, norm_neg]

/-! ### 3. Derivative Lower Bound Along Nodes (`g_property`) -/

/-- Uniform two-sided Gaussian-times-near-factor bounds for `seipGeneratingFun` off `Λ_β`,
with constants depending only on `β`, `Δ`, and `δ`. -/
theorem seipGeneratingFun_master_bounds {β Δ δ : ℝ} (hβ : 0 < β) (hΔ : 0 ≤ Δ)
    (hδ : 0 < δ) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∃ C_star > 0,
      ∀ {γ : ℤ × ℤ → ℂ}, Function.Injective γ →
        ∀ (hsep : Metric.IsUniformlyDiscreteWith δ (Set.range γ)),
        IsDeltaUniformlyClose Δ γ (squareLatticeSeq β) →
        ∀ ζ : ℂ, (∀ p : ℤ × ℤ, ζ ≠ squareLatticeSeq β p) →
          c_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
            (∏ p ∈ Complex.perturbedNearFinset (Real.sqrt (Real.pi / β)) (3 * Δ) δ ζ,
              ‖ζ - reindexedSeq γ hsep.isUniformlyDiscrete p‖) ≤
            ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ ∧
          ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ ≤
            c_hi * Real.exp ((β / 2) * ‖ζ‖ ^ 2 + C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
              (∏ p ∈ Complex.perturbedNearFinset (Real.sqrt (Real.pi / β)) (3 * Δ) δ ζ,
                ‖ζ - reindexedSeq γ hsep.isUniformlyDiscrete p‖) := by
  let a : ℝ := Real.sqrt (Real.pi / β); let M : ℝ := 3 * Δ
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  have ha_pi : Real.pi / (2 * a ^ 2) = β / 2 := by
    dsimp only [a]; rw [Real.sq_sqrt (div_pos Real.pi_pos hβ).le]
    field_simp [Real.pi_ne_zero, hβ.ne']
  obtain ⟨c_lo₀, hc_lo₀, c_hi₀, hc_hi₀, C_star₀, hC_star₀, hmaster⟩ :=
    Complex.exists_master_bounds_perturbedSigmaN ha hM hδ
  let N₀ : ℕ := Complex.perturbedCutoff a M
  obtain ⟨c_lat, hc_lat_ne, hc_lat_eq⟩ := weierstrassSquareProdN_eq_mul_latticeBox ha.ne' N₀
  let dσ : ℂ := deriv (Complex.squareLatticeSigma a) 0
  have hdσ_ne : dσ ≠ 0 := deriv_squareLatticeSigma_zero_ne_zero ha
  let K₀ : ℕ := (2 * N₀ + 1) ^ 2
  let B_lo : ℝ := (M + 2 * a * (N₀ : ℝ) + 1)⁻¹ ^ K₀ / (‖c_lat‖ * ‖dσ‖)
  let B_hi : ℝ := max 1 (2 / δ) ^ K₀ / (‖c_lat‖ * ‖dσ‖)
  let C_K : ℝ := (K₀ : ℝ) * (2 / δ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c_lo₀ * B_lo, by dsimp only [B_lo]; positivity,
    c_hi₀ * B_hi, by dsimp only [B_hi]; positivity,
    C_star₀ + C_K / Real.log 2 + 1, by positivity, ?_⟩
  intro γ hγ hsep huc ζ hζ
  set γ' := reindexedSeq γ hsep.isUniformlyDiscrete
  have huc' := reindexedSeq_isDeltaUniformlyClose hsep.isUniformlyDiscrete huc
  rw [isDeltaUniformlyClose_iff] at huc'; rcases huc' with ⟨_, huc'⟩
  have hγ'_ne : ∀ p : ℤ × ℤ, p ≠ (0, 0) → γ' p ≠ 0 :=
    fun _ hp ↦ reindexedSeq_ne_zero_of_ne hγ hsep.isUniformlyDiscrete hp
  have hbox_bds : ∀ p ∈ (Complex.latticeBox N₀).erase (0, 0),
      δ / 2 ≤ ‖γ' p‖ ∧ ‖γ' p‖ ≤ M + 2 * a * (N₀ : ℝ) := fun p hp ↦ by
    have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
    have hsep_p : δ ≤ ‖γ' p - γ' (0, 0)‖ := by
      rw [← dist_eq_norm]
      exact hsep.le_dist (by rw [← range_reindexedSeq γ hsep.isUniformlyDiscrete]; exact ⟨p, rfl⟩)
        (by rw [← range_reindexedSeq γ hsep.isUniformlyDiscrete]; exact ⟨(0, 0), rfl⟩)
        (fun h ↦ hp0 (reindexedSeq_injective hγ hsep.isUniformlyDiscrete h))
    have h0_le := norm_reindexedSeq_zero_le hsep.isUniformlyDiscrete p
    have htri0 := norm_sub_le (γ' p) (γ' (0, 0))
    have hp_box := Complex.mem_latticeBox_iff.mp (Finset.mem_erase.mp hp).2
    rw [Complex.latticeLInf_def, max_le_iff] at hp_box
    have hlam_le : ‖squareLatticeSeq β p‖ ≤ 2 * a * (N₀ : ℝ) := by
      rw [squareLatticeSeq_apply]; dsimp only [a]
      have h1 : |(p.1 : ℝ)| ≤ (N₀ : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hp_box.1
      have h2 : |(p.2 : ℝ)| ≤ (N₀ : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hp_box.2
      have hre : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ 2 * (N₀ : ℝ) := by
        calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
            ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |(p.1 : ℝ)| + |(p.2 : ℝ)| := by simp
          _ ≤ 2 * (N₀ : ℝ) := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      nlinarith
    have htri_lam : ‖γ' p‖ ≤ ‖γ' p - squareLatticeSeq β p‖ + ‖squareLatticeSeq β p‖ := by
      have hsub_add : γ' p = (γ' p - squareLatticeSeq β p) + squareLatticeSeq β p := by ring
      simpa only [← hsub_add] using norm_add_le (γ' p - squareLatticeSeq β p) (squareLatticeSeq β p)
    exact ⟨by linarith, by linarith [huc' p]⟩
  let C₀ : ℂ := ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (-γ' p)⁻¹
  let K₁ : ℂ := ∑ p ∈ (Complex.latticeBox N₀).erase (0, 0), (γ' p)⁻¹
  have hcard_le : ((Complex.latticeBox N₀).erase (0, 0)).card ≤ K₀ :=
    (Finset.card_erase_le).trans (by rw [Complex.card_latticeBox])
  have hK₁_le : ‖K₁‖ ≤ C_K := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2 / δ) fun p hp ↦ ?_).trans ?_)
    · rw [norm_inv]
      exact (inv_anti₀ (by positivity) (hbox_bds p hp).1).trans_eq (by field_simp [hδ.ne'])
    · rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [C_K]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hC₀_hi : ‖C₀‖ ≤ max 1 (2 / δ) ^ K₀ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_).trans
      (by rw [Finset.prod_const]
          exact pow_le_pow_right₀ (le_max_left 1 _) hcard_le)
    rw [norm_inv, norm_neg]
    exact ((inv_anti₀ (by positivity) (hbox_bds p hp).1).trans_eq
      (by field_simp [hδ.ne'])).trans (le_max_right 1 _)
  have hC₀_lo : (M + 2 * a * (N₀ : ℝ) + 1)⁻¹ ^ K₀ ≤ ‖C₀‖ := by
    rw [norm_prod]
    have hge1 : 1 ≤ M + 2 * a * (N₀ : ℝ) + 1 := by
      have : 0 ≤ M + 2 * a * (N₀ : ℝ) := by positivity
      linarith
    refine (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hge1) hcard_le).trans ?_
    rw [← Finset.prod_const (s := (Complex.latticeBox N₀).erase (0, 0))]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    rw [norm_inv, norm_neg]
    exact inv_anti₀ (by linarith [(hbox_bds p hp).1]) (by linarith [(hbox_bds p hp).2])
  have hσ_ne : Complex.squareLatticeSigma a ζ ≠ 0 :=
    mt (Complex.squareLatticeSigma_eq_zero_iff ha ζ).mp (by
      push Not; intro p; simpa only [squareLatticeSeq_def] using hζ p)
  have hW_ne : ∀ p : ℤ × ℤ, ζ - Complex.squareLatticePoint a p ≠ 0 := fun p ↦
    sub_ne_zero.mpr (by simpa only [squareLatticeSeq_def] using hζ p)
  have hrel : ∀ N : ℕ, N₀ ≤ N →
      c_lat * gProdN β γ' N ζ * Complex.squareLatticeSigma a ζ =
        C₀ * Complex.exp (K₁ * ζ) * Complex.perturbedSigmaN a M γ' N ζ *
          weierstrassSquareProdN a N ζ := fun N hN ↦ by
    rw [(gProdN_eq_inner_mul_outer hβ hγ'_ne hN ζ).2, Complex.perturbedSigmaN_def,
      weierstrassSquareProdN_eq_latticeBox ha.ne' N ζ]
    change c_lat * ((C₀ * Complex.exp (K₁ * ζ) * ∏ p ∈ Complex.latticeBox N₀, (ζ - γ' p)) *
        ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / γ' p) * Complex.exp (ζ / γ' p + ζ ^ 2 / (2 * (squareLatticeSeq β p) ^ 2))) *
      Complex.squareLatticeSigma a ζ =
      C₀ * Complex.exp (K₁ * ζ) * ((Complex.squareLatticeSigma a ζ *
        ∏ p ∈ Complex.latticeBox N₀, (ζ - γ' p) / (ζ - Complex.squareLatticePoint a p)) *
        ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / γ' p) / (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ * ((γ' p)⁻¹ - (Complex.squareLatticePoint a p)⁻¹))) *
      (ζ * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
        (1 - ζ / Complex.squareLatticePoint a p) *
          Complex.exp (ζ / Complex.squareLatticePoint a p +
            ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)))
    have hinner : ∏ p ∈ Complex.latticeBox N₀, (ζ - γ' p) =
        (∏ p ∈ Complex.latticeBox N₀, (ζ - γ' p) / (ζ - Complex.squareLatticePoint a p)) *
          ∏ p ∈ Complex.latticeBox N₀, (ζ - Complex.squareLatticePoint a p) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ (div_mul_cancel₀ _ (hW_ne p)).symm
    have houter : ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / γ' p) * Complex.exp (ζ / γ' p + ζ ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) =
        (∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / γ' p) / (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ * ((γ' p)⁻¹ - (Complex.squareLatticePoint a p)⁻¹))) *
        ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp0 : p ≠ (0, 0) := fun h0 ↦ (Finset.mem_sdiff.mp hp).2
        (Complex.mem_latticeBox_iff.mpr (by simp [h0, Complex.latticeLInf_def]))
      have hw0 : Complex.squareLatticePoint a p ≠ 0 := squareLatticePoint_ne_zero ha.ne' hp0
      have h1w : 1 - ζ / Complex.squareLatticePoint a p ≠ 0 := fun h0 ↦ hW_ne p (by
        have h1 : ζ / Complex.squareLatticePoint a p = 1 := (sub_eq_zero.mp h0).symm
        rw [(div_eq_one_iff_eq hw0).mp h1, sub_self])
      have hexp_eq : Complex.exp (ζ / γ' p + ζ ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) =
          Complex.exp (ζ * ((γ' p)⁻¹ - (Complex.squareLatticePoint a p)⁻¹)) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) := by
        rw [← Complex.exp_add]; congr 1; rw [squareLatticeSeq_def]; dsimp only [a]; ring
      rw [hexp_eq, show (1 - ζ / γ' p) / (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ * ((γ' p)⁻¹ - (Complex.squareLatticePoint a p)⁻¹)) *
            ((1 - ζ / Complex.squareLatticePoint a p) *
              Complex.exp (ζ / Complex.squareLatticePoint a p +
                ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) =
          ((1 - ζ / γ' p) / (1 - ζ / Complex.squareLatticePoint a p) *
            (1 - ζ / Complex.squareLatticePoint a p)) *
            (Complex.exp (ζ * ((γ' p)⁻¹ - (Complex.squareLatticePoint a p)⁻¹)) *
              Complex.exp (ζ / Complex.squareLatticePoint a p +
                ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) by ring,
        div_mul_cancel₀ _ h1w]
    have hsplit_W : ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) =
        (∏ p ∈ (Complex.latticeBox N₀).erase (0, 0),
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) *
        (∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) := by
      have hsub : (Complex.latticeBox N₀).erase (0, 0) ⊆ (Complex.latticeBox N).erase (0, 0) :=
        fun _ hp ↦ by
          simp only [Finset.mem_erase, Complex.mem_latticeBox_iff] at hp ⊢
          exact ⟨hp.1, hp.2.trans hN⟩
      have hsdiff : (Complex.latticeBox N).erase (0, 0) \ (Complex.latticeBox N₀).erase (0, 0) =
          Complex.latticeBox N \ Complex.latticeBox N₀ := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_erase, Complex.mem_latticeBox_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, fun h ↦ h2 ⟨h1.1, h⟩⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨fun h0 ↦ h2 (by simp [h0, Complex.latticeLInf_def]), h1⟩,
            fun h ↦ h2 h.2⟩⟩
      rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff, hsdiff]
    have hW_N₀ : c_lat * ∏ p ∈ Complex.latticeBox N₀, (ζ - Complex.squareLatticePoint a p) =
        ζ * ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0),
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) := by
      rw [← hc_lat_eq ζ, weierstrassSquareProdN_eq_latticeBox ha.ne' N₀ ζ]
    rw [hsplit_W, show ζ * ((∏ p ∈ (Complex.latticeBox N₀).erase (0, 0),
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) *
        ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) =
      (ζ * ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0),
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2))) *
        ∏ p ∈ Complex.latticeBox N \ Complex.latticeBox N₀,
          (1 - ζ / Complex.squareLatticePoint a p) *
            Complex.exp (ζ / Complex.squareLatticePoint a p +
              ζ ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) by ring, ← hW_N₀, hinner, houter]
    ring
  let N_ζ := max N₀ (Nat.ceil (4 * (‖ζ‖ + Complex.perturbedNearRadius a M δ) / a) + 2)
  have hdisp' : ∀ p, ‖γ' p - Complex.squareLatticePoint a p‖ ≤ M := fun p ↦ by
    simpa only [squareLatticeSeq_def] using huc' p
  have hζ_lat : ∀ p, ζ ≠ Complex.squareLatticePoint a p := fun p ↦ by
    simpa only [squareLatticeSeq_def] using hζ p
  let P_near := ∏ p ∈ Complex.perturbedNearFinset a M δ ζ, ‖ζ - γ' p‖
  have h_abs_K : |(K₁ * ζ).re| ≤ (C_K / Real.log 2) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖) := by
    have h1 : |(K₁ * ζ).re| ≤ C_K * ‖ζ‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_mul K₁ ζ).trans_le
        (mul_le_mul_of_nonneg_right hK₁_le (norm_nonneg ζ)))
    have hlog_ge : Real.log 2 ≤ Real.log (2 + ‖ζ‖) :=
      Real.log_le_log (by norm_num) (by linarith [norm_nonneg ζ])
    have h2 : ‖ζ‖ ≤ (1 + ‖ζ‖) * (Real.log (2 + ‖ζ‖) / Real.log 2) := by
      have hdiv : 1 ≤ Real.log (2 + ‖ζ‖) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
      nlinarith [norm_nonneg ζ]
    calc |(K₁ * ζ).re| ≤ C_K * ‖ζ‖ := h1
      _ ≤ C_K * ((1 + ‖ζ‖) * (Real.log (2 + ‖ζ‖) / Real.log 2)) :=
          mul_le_mul_of_nonneg_left h2 (by dsimp only [C_K]; positivity)
      _ = (C_K / Real.log 2) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖) := by ring
  have ht_g := ((tendstoLocallyUniformly_gProdN hβ hγ hsep.isUniformlyDiscrete
    huc).tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ ζ)
  have ht_W := ((tendstoLocallyUniformly_weierstrassSquareProdN ha).tendstoLocallyUniformlyOn
    (s := univ)).tendsto_at (mem_univ ζ)
  have ht_lhs : Tendsto (fun N : ℕ ↦ ‖c_lat * gProdN β γ' N ζ * Complex.squareLatticeSigma a ζ‖)
      atTop (𝓝 (‖c_lat‖ * ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ *
        ‖Complex.squareLatticeSigma a ζ‖)) := by
    simpa only [norm_mul] using ((tendsto_const_nhds.mul ht_g).mul tendsto_const_nhds).norm
  let L_lo : ℝ := c_lo₀ * Real.exp ((β / 2) * ‖ζ‖ ^ 2 -
    C_star₀ * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * P_near
  let L_hi : ℝ := c_hi₀ * Real.exp ((β / 2) * ‖ζ‖ ^ 2 +
    C_star₀ * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * P_near
  have ht_rhs_lo : Tendsto (fun N : ℕ ↦ ‖C₀ * Complex.exp (K₁ * ζ)‖ * L_lo *
      ‖weierstrassSquareProdN a N ζ‖) atTop
      (𝓝 (‖C₀‖ * Real.exp ((K₁ * ζ).re) * L_lo *
        (‖Complex.squareLatticeSigma a ζ‖ / ‖dσ‖))) := by
    simpa only [norm_mul, Complex.norm_exp, norm_div] using
      (tendsto_const_nhds.mul ht_W.norm : Tendsto (fun N : ℕ ↦
        ‖C₀ * Complex.exp (K₁ * ζ)‖ * L_lo * ‖weierstrassSquareProdN a N ζ‖) atTop _)
  have ht_rhs_hi : Tendsto (fun N : ℕ ↦ ‖C₀ * Complex.exp (K₁ * ζ)‖ * L_hi *
      ‖weierstrassSquareProdN a N ζ‖) atTop
      (𝓝 (‖C₀‖ * Real.exp ((K₁ * ζ).re) * L_hi *
        (‖Complex.squareLatticeSigma a ζ‖ / ‖dσ‖))) := by
    simpa only [norm_mul, Complex.norm_exp, norm_div] using
      (tendsto_const_nhds.mul ht_W.norm : Tendsto (fun N : ℕ ↦
        ‖C₀ * Complex.exp (K₁ * ζ)‖ * L_hi * ‖weierstrassSquareProdN a N ζ‖) atTop _)
  have hlim_lo : ‖C₀‖ * Real.exp ((K₁ * ζ).re) * L_lo *
      (‖Complex.squareLatticeSigma a ζ‖ / ‖dσ‖) ≤
      ‖c_lat‖ * ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ *
        ‖Complex.squareLatticeSigma a ζ‖ :=
    le_of_tendsto_of_tendsto ht_rhs_lo ht_lhs (eventually_atTop.mpr ⟨N_ζ, fun N hN ↦ by
      dsimp only
      rw [hrel N ((le_max_left _ _).trans hN)]
      simp only [norm_mul]
      have hm := (hmaster γ' hdisp' N ζ hN hζ_lat).1
      rw [ha_pi] at hm
      calc ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ * L_lo * ‖weierstrassSquareProdN a N ζ‖
          = ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ * (L_lo * ‖weierstrassSquareProdN a N ζ‖) := by ring
        _ ≤ ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ *
              (‖Complex.perturbedSigmaN a M γ' N ζ‖ * ‖weierstrassSquareProdN a N ζ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (by positivity)
        _ = ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ * ‖Complex.perturbedSigmaN a M γ' N ζ‖ *
              ‖weierstrassSquareProdN a N ζ‖ := by ring⟩)
  have hlim_hi : ‖c_lat‖ * ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ *
      ‖Complex.squareLatticeSigma a ζ‖ ≤
      ‖C₀‖ * Real.exp ((K₁ * ζ).re) * L_hi *
        (‖Complex.squareLatticeSigma a ζ‖ / ‖dσ‖) :=
    le_of_tendsto_of_tendsto ht_lhs ht_rhs_hi (eventually_atTop.mpr ⟨N_ζ, fun N hN ↦ by
      dsimp only
      rw [hrel N ((le_max_left _ _).trans hN)]
      simp only [norm_mul]
      have hm := (hmaster γ' hdisp' N ζ hN hζ_lat).2
      rw [ha_pi] at hm
      calc ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ * ‖Complex.perturbedSigmaN a M γ' N ζ‖ *
              ‖weierstrassSquareProdN a N ζ‖
          = ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ *
              (‖Complex.perturbedSigmaN a M γ' N ζ‖ * ‖weierstrassSquareProdN a N ζ‖) := by ring
        _ ≤ ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ * (L_hi * ‖weierstrassSquareProdN a N ζ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (by positivity)
        _ = ‖C₀‖ * ‖Complex.exp (K₁ * ζ)‖ * L_hi * ‖weierstrassSquareProdN a N ζ‖ := by ring⟩)
  have hσ_pos : 0 < ‖Complex.squareLatticeSigma a ζ‖ := norm_pos_iff.mpr hσ_ne
  have hclat_pos : 0 < ‖c_lat‖ := norm_pos_iff.mpr hc_lat_ne
  have hdσ_pos : 0 < ‖dσ‖ := norm_pos_iff.mpr hdσ_ne
  have hdiv_lo : (‖C₀‖ / (‖c_lat‖ * ‖dσ‖)) * Real.exp ((K₁ * ζ).re) * L_lo ≤
      ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ := by
    have h1 := (div_le_div_iff_of_pos_right (mul_pos hclat_pos hσ_pos)).mpr hlim_lo
    exact (by field_simp [hclat_pos.ne', hσ_pos.ne', hdσ_pos.ne'] :
      (‖C₀‖ / (‖c_lat‖ * ‖dσ‖)) * Real.exp ((K₁ * ζ).re) * L_lo =
        ‖C₀‖ * Real.exp ((K₁ * ζ).re) * L_lo * (‖Complex.squareLatticeSigma a ζ‖ / ‖dσ‖) /
          (‖c_lat‖ * ‖Complex.squareLatticeSigma a ζ‖)).le.trans
      (h1.trans_eq (by field_simp [hclat_pos.ne', hσ_pos.ne']))
  have hdiv_hi : ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ ≤
      (‖C₀‖ / (‖c_lat‖ * ‖dσ‖)) * Real.exp ((K₁ * ζ).re) * L_hi := by
    have h1 := (div_le_div_iff_of_pos_right (mul_pos hclat_pos hσ_pos)).mpr hlim_hi
    exact ((by field_simp [hclat_pos.ne', hσ_pos.ne'] :
      ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ =
        ‖c_lat‖ * ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ *
          ‖Complex.squareLatticeSigma a ζ‖ /
          (‖c_lat‖ * ‖Complex.squareLatticeSigma a ζ‖)).le.trans h1).trans_eq
      (by field_simp [hclat_pos.ne', hσ_pos.ne', hdσ_pos.ne'])
  have hB_lo_le : B_lo ≤ ‖C₀‖ / (‖c_lat‖ * ‖dσ‖) :=
    div_le_div_of_nonneg_right hC₀_lo (by positivity)
  have hB_hi_le : ‖C₀‖ / (‖c_lat‖ * ‖dσ‖) ≤ B_hi :=
    div_le_div_of_nonneg_right hC₀_hi (by positivity)
  have hK_lo : Real.exp (-(C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) ≤
      Real.exp ((K₁ * ζ).re) := Real.exp_le_exp.mpr (by
    have hpos : 0 ≤ (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [norm_nonneg ζ]))
    linarith [(abs_le.mp h_abs_K).1])
  have hK_hi : Real.exp ((K₁ * ζ).re) ≤
      Real.exp ((C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) :=
    Real.exp_le_exp.mpr (by
      have hpos : 0 ≤ (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [norm_nonneg ζ]))
      linarith [(abs_le.mp h_abs_K).2])
  refine ⟨?_, ?_⟩
  · calc c_lo₀ * B_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 -
            (C_star₀ + C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * P_near
        = B_lo * Real.exp (-(C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * L_lo := by
          dsimp only [L_lo]
          have hexp : Real.exp ((β / 2) * ‖ζ‖ ^ 2 -
                (C_star₀ + C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) =
              Real.exp (-(C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
                Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star₀ * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      _ ≤ (‖C₀‖ / (‖c_lat‖ * ‖dσ‖)) * Real.exp ((K₁ * ζ).re) * L_lo := by
          gcongr
      _ ≤ ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖ := hdiv_lo
  · calc ‖seipGeneratingFun β γ hsep.isUniformlyDiscrete ζ‖
        ≤ (‖C₀‖ / (‖c_lat‖ * ‖dσ‖)) * Real.exp ((K₁ * ζ).re) * L_hi := hdiv_hi
      _ ≤ B_hi * Real.exp ((C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * L_hi := by
          gcongr
      _ = c_hi₀ * B_hi * Real.exp ((β / 2) * ‖ζ‖ ^ 2 +
            (C_star₀ + C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * P_near := by
          dsimp only [L_hi]
          have hexp : Real.exp ((β / 2) * ‖ζ‖ ^ 2 +
                (C_star₀ + C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) =
              Real.exp ((C_K / Real.log 2 + 1) * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
                Real.exp ((β / 2) * ‖ζ‖ ^ 2 + C_star₀ * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring

/-- Derivative lower bound along nodes for `seipGeneratingFun`: for `β > 0`, `Δ ≥ 0`, and `δ > 0`,
there exist uniform constants `C, c > 0` depending only on `β, Δ, δ` such
that `C * exp (-c * ‖γ p‖ * log ‖γ p‖) * exp ((β / 2) * ‖γ p‖ ^ 2) ≤ ‖deriv g (γ p)‖`. -/
theorem exists_deriv_lowerBound_seipGeneratingFun {β Δ δ : ℝ} (hβ : 0 < β) (hΔ : 0 ≤ Δ)
    (hδ : 0 < δ) :
    ∃ C > 0, ∃ c > 0,
      ∀ {γ : ℤ × ℤ → ℂ}, Function.Injective γ →
        ∀ (hsep : Metric.IsUniformlyDiscreteWith δ (Set.range γ)),
        IsDeltaUniformlyClose Δ γ (squareLatticeSeq β) →
        ∀ p : ℤ × ℤ,
          C * Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) * Real.exp ((β / 2) * ‖γ p‖ ^ 2) ≤
            ‖deriv (seipGeneratingFun β γ hsep.isUniformlyDiscrete) (γ p)‖ := by
  let a : ℝ := Real.sqrt (Real.pi / β); let M : ℝ := 3 * Δ
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  obtain ⟨c_lo, hc_lo, _, _, C_star, hC_star, hmaster⟩ := seipGeneratingFun_master_bounds hβ hΔ hδ
  let c : ℝ := 4 * C_star + 1
  have hc : 0 < c := by dsimp only [c]; linarith
  let D₀ : ℝ := C_star * 3 * Real.log 4 + c * Real.exp (-1) + 1
  have habs : ∀ r : ℝ, 0 ≤ r → C_star * (1 + r) * Real.log (2 + r) ≤ c * r * Real.log r + D₀ := by
    intro r hr
    have hrlog : -(r * Real.log r) ≤ Real.exp (-1) := by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [(Real.exp_pos _).le]
      · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hr_pos (Real.exp_pos 1)))
        rw [Real.log_inv, Real.log_mul hr_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, mul_inv,
          ← Real.exp_neg] at h1
        have h2 : -(Real.log r) ≤ r⁻¹ * Real.exp (-1) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hr_pos.le
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at h3; exact h3
    by_cases hr2 : 2 ≤ r
    · have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
      have hlog2r_nn : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 + r) ≤ 2 * Real.log r := by
        calc Real.log (2 + r) ≤ Real.log (r ^ 2) :=
              Real.log_le_log (by linarith) (by nlinarith)
          _ = 2 * Real.log r := by rw [Real.log_pow]; norm_num
      have h1 : C_star * (1 + r) * Real.log (2 + r) ≤ (4 * C_star) * r * Real.log r := by
        calc C_star * (1 + r) * Real.log (2 + r)
            ≤ C_star * (2 * r) * (2 * Real.log r) := by gcongr; linarith
          _ = (4 * C_star) * r * Real.log r := by ring
      have h2 : (4 * C_star) * r * Real.log r ≤ c * r * Real.log r := by
        dsimp only [c]; nlinarith [mul_nonneg hr hlog_nn]
      have hD₀ : 0 ≤ D₀ := by
        dsimp only [D₀]; positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      linarith
    · push Not at hr2
      have hlog2r_nn : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
      have hlog_4 : Real.log (2 + r) ≤ Real.log 4 :=
        Real.log_le_log (by linarith) (by linarith)
      have h1 : C_star * (1 + r) * Real.log (2 + r) ≤ C_star * 3 * Real.log 4 := by
        gcongr; linarith
      have h2 : 0 ≤ c * r * Real.log r + c * Real.exp (-1) := by nlinarith
      dsimp only [D₀]; linarith
  let K_near : ℕ := (2 * (Nat.ceil (Complex.perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  let C : ℝ := c_lo * Real.exp (-D₀) * min 1 (δ / 2) ^ K_near
  refine ⟨C, by dsimp only [C]; positivity, c, hc, fun {γ} hγ hsep huc p ↦ ?_⟩
  let g := seipGeneratingFun β γ hsep.isUniformlyDiscrete
  set γ' := reindexedSeq γ hsep.isUniformlyDiscrete
  set q' := Equiv.swap (0, 0) (minNormArgIndex hsep.isUniformlyDiscrete) p
  have hq'_eq : γ' q' = γ p := by simp only [γ', q', reindexedSeq_apply, Equiv.swap_apply_self]
  have huc' := reindexedSeq_isDeltaUniformlyClose hsep.isUniformlyDiscrete huc
  rw [isDeltaUniformlyClose_iff] at huc'; rcases huc' with ⟨_, huc'⟩
  have hg_diff : Differentiable ℂ g :=
    differentiable_seipGeneratingFun hβ hγ hsep.isUniformlyDiscrete huc
  have hg_zero : g (γ' q') = 0 := by
    rw [hq'_eq, seipGeneratingFun_eq_zero_iff hβ hγ hsep.isUniformlyDiscrete huc]; exact ⟨p, rfl⟩
  have ht_slope : Tendsto (fun ζ ↦ ‖g ζ‖ / ‖ζ - γ' q'‖) (𝓝[≠] (γ' q')) (𝓝 ‖deriv g (γ' q')‖) := by
    have ht := (hg_diff (γ' q')).hasDerivAt.tendsto_slope.norm
    refine ht.congr' (eventually_nhdsWithin_of_forall fun ζ hζ ↦ ?_)
    rw [slope_def_field, hg_zero, sub_zero, norm_div]
  have hev : ∀ᶠ ζ in 𝓝[≠] (γ' q'),
      c_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
        min 1 (δ / 2) ^ K_near ≤ ‖g ζ‖ / ‖ζ - γ' q'‖ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
      (mem_ball_self (by positivity : 0 < min (a / 2) (δ / 2)))),
      Complex.eventually_ne_squareLatticePoint ha (γ' q'),
      self_mem_nhdsWithin] with ζ hζb hζ_lat hζ_ne
    have hζ_norm : ‖ζ - γ' q'‖ < min (a / 2) (δ / 2) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hζb
    have hq'_near : q' ∈ Complex.perturbedNearFinset a M δ ζ :=
      (Complex.mem_perturbedNearFinset_iff ha).mpr (by
        have htri : ‖ζ - Complex.squareLatticePoint a q'‖ ≤
            ‖ζ - γ' q'‖ + ‖γ' q' - Complex.squareLatticePoint a q'‖ := by
          rw [show ζ - Complex.squareLatticePoint a q' =
            (ζ - γ' q') + (γ' q' - Complex.squareLatticePoint a q') by ring]
          exact norm_add_le _ _
        have hdisp_q' : ‖γ' q' - Complex.squareLatticePoint a q'‖ ≤ M := by
          simpa only [squareLatticeSeq_def] using huc' q'
        rw [Complex.perturbedNearRadius_def]
        linarith [hζ_norm.trans_le (min_le_left _ _)])
    have hprod_ge : min 1 (δ / 2) ^ K_near * ‖ζ - γ' q'‖ ≤
        ∏ s ∈ Complex.perturbedNearFinset a M δ ζ, ‖ζ - γ' s‖ := by
      rw [← Finset.mul_prod_erase _ _ hq'_near, mul_comm ‖ζ - γ' q'‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (pow_le_pow_of_le_one (by positivity) (min_le_left 1 _)
        ((Finset.card_erase_le (a := q')).trans
          (Complex.card_perturbedNearFinset_le a M δ ζ))).trans ?_
      rw [← Finset.prod_const (s := (Complex.perturbedNearFinset a M δ ζ).erase q')]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s hs ↦ ?_
      have hsq' : s ≠ q' := (Finset.mem_erase.mp hs).1
      have hsep_s : δ ≤ ‖γ' q' - γ' s‖ := by
        rw [← dist_eq_norm]
        exact hsep.le_dist
          (by rw [← range_reindexedSeq γ hsep.isUniformlyDiscrete]; exact ⟨q', rfl⟩)
          (by rw [← range_reindexedSeq γ hsep.isUniformlyDiscrete]; exact ⟨s, rfl⟩)
          (fun h ↦ hsq' (reindexedSeq_injective hγ hsep.isUniformlyDiscrete h.symm))
      have htri : ‖γ' q' - γ' s‖ ≤ ‖ζ - γ' q'‖ + ‖ζ - γ' s‖ := by
        rw [show γ' q' - γ' s = (ζ - γ' s) - (ζ - γ' q') by ring]
        linarith [norm_sub_le (ζ - γ' s) (ζ - γ' q')]
      exact (min_le_right 1 _).trans (by linarith [hζ_norm.trans_le (min_le_right _ _)])
    have hlo := (hmaster hγ hsep huc ζ fun s hs ↦
      hζ_lat s (by simpa [squareLatticeSeq_def] using hs)).1
    have hpos_d : 0 < ‖ζ - γ' q'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
    rw [le_div_iff₀ hpos_d]
    calc c_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
            min 1 (δ / 2) ^ K_near * ‖ζ - γ' q'‖
        = c_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
            (min 1 (δ / 2) ^ K_near * ‖ζ - γ' q'‖) := by ring
      _ ≤ c_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
            ∏ s ∈ Complex.perturbedNearFinset a M δ ζ, ‖ζ - γ' s‖ :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ ≤ ‖g ζ‖ := hlo
  have hcont_lhs : Continuous (fun ζ : ℂ ↦
      c_lo * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
        min 1 (δ / 2) ^ K_near) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_norm.pow 2)).sub
        ((continuous_const.mul (continuous_const.add continuous_norm)).mul
          ((continuous_const.add continuous_norm).log fun ζ ↦
            ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) + ‖ζ‖)))))).mul
      continuous_const)
  have hlim_le := le_of_tendsto_of_tendsto
    ((hcont_lhs.continuousAt (x := γ' q')).tendsto.mono_left nhdsWithin_le_nhds) ht_slope hev
  rw [hq'_eq] at hlim_le
  have habs_p := habs ‖γ p‖ (norm_nonneg _)
  calc C * Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) * Real.exp ((β / 2) * ‖γ p‖ ^ 2)
      = c_lo * Real.exp ((β / 2) * ‖γ p‖ ^ 2 - (c * ‖γ p‖ * Real.log ‖γ p‖ + D₀)) *
          min 1 (δ / 2) ^ K_near := by
        dsimp only [C]
        have hexp : Real.exp ((β / 2) * ‖γ p‖ ^ 2 - (c * ‖γ p‖ * Real.log ‖γ p‖ + D₀)) =
            Real.exp (-D₀) * Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) *
              Real.exp ((β / 2) * ‖γ p‖ ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ ≤ c_lo * Real.exp ((β / 2) * ‖γ p‖ ^ 2 - C_star * (1 + ‖γ p‖) * Real.log (2 + ‖γ p‖)) *
          min 1 (δ / 2) ^ K_near := by gcongr
    _ ≤ ‖deriv g (γ p)‖ := hlim_le


end Papers.arxiv_2308_00385
