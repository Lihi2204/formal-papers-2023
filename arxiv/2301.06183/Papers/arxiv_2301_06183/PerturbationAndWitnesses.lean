module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar, Ayyaneh Dallaki, Javad
   Baradaran, "On abstract results of operator representation of frames in Hilbert spaces",
   arXiv:2301.06183 (v1), https://arxiv.org/abs/2301.06183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2301_06183.Defs
import Papers.arxiv_2301_06183.Preliminaries
public import Papers.arxiv_2301_06183.OperatorCharacterization
import Papers.arxiv_2301_06183.SpectralRepresentation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Operator Representation of Frames in Hilbert Spaces: Perturbation and Witnesses

Formalization and proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Proposition 2.8 (`main.tex:713–765`) of Cheshmavar, Dallaki, and Baradaran (*On abstract
results of operator representation of frames in Hilbert spaces*, `arXiv:2301.06183v1`), without
any infinite-dimensionality assumption, together with comprehensive joint intended-domain
non-vacuity witnesses for Propositions 2.1–2.8 and Corollary 2.7.

## Main declarations

- `Papers.arxiv_2301_06183.isHilbertFrame_of_inner_perturbation`:
  frame stability part of Proposition 2.8 (`main.tex:713–727`) for arbitrary complex inner product
  spaces.
- `Papers.arxiv_2301_06183.isHilbertFrame_and_linear_operator_rep_of_inner_perturbation`:
  full Proposition 2.8 (`main.tex:713–765`) producing a linear forward-shift operator on `span g`
  for arbitrary complex inner product spaces (finite- or infinite-dimensional).
- `Papers.arxiv_2301_06183.isHilbertFrame_and_operator_rep_of_inner_perturbation`:
  bounded-operator version of Proposition 2.8 (`main.tex:713–765`) on complete complex Hilbert
  spaces, extending the similarity conjugation to a bounded operator `V : H →L[ℂ] H`.
- `Papers.arxiv_2301_06183.linearIndependent_of_inner_perturbation_of_infiniteDimensional`:
  infinite-dimensional linear-independence corollary of Proposition 2.8 (`main.tex:713–765`).
- `Papers.arxiv_2301_06183.exists_selfAdjoint_dynamicalFrame_witness_fin2`:
  non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` for Proposition 2.1 (`main.tex:246–254`).
- `Papers.arxiv_2301_06183.exists_intended_domain_witness_l2`:
  joint non-vacuity witness on `ℓ²(ℕ, ℂ)` for Proposition 2.2 (repaired), Proposition 2.3,
  Proposition 2.4, Lemma 2.5, and Proposition 2.8.
- `Papers.arxiv_2301_06183.bilateralShift` and
  `Papers.arxiv_2301_06183.exists_bilateral_tightFrame_witness_l2Z`:
  bilateral shift on `ℓ²(ℤ, ℂ)` witnessing Proposition 2.6 and Corollary 2.7.

## Source correspondence

From `main.tex` (`arXiv:2301.06183v1`, Section 2):

- Proposition 2.8 (`main.tex:713–765`): `isHilbertFrame_of_inner_perturbation`,
  `isHilbertFrame_and_linear_operator_rep_of_inner_perturbation`,
  `isHilbertFrame_and_operator_rep_of_inner_perturbation`,
  `linearIndependent_of_inner_perturbation_of_infiniteDimensional`.
- Joint intended-domain witnesses: `exists_selfAdjoint_dynamicalFrame_witness_fin2`,
  `exists_intended_domain_witness_l2`, `exists_bilateral_tightFrame_witness_l2Z`.

## Formalization notes

- **Proposition 2.8 (`main.tex:713–765`)**: the display `{T^k f_k}_{k=0}^∞` at `main.tex:714`
  (and `{V^n g_k}_{n=0}^∞` at `main.tex:763`) is read as the intended orbit `{T^k f₁}_{k=0}^∞`
  (and `{V^n g₁}_{n=0}^∞`). The frame and linear-operator representation theorems hold for
  arbitrary complex inner product spaces without infinite-dimensionality.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2301_06183

section Prop28

private lemma norm_sum_smul_inner_left_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (c : ℕ → ℂ) (x : H) (u : ℕ → H) :
    ‖∑ k ∈ Finset.range n, c k • ⟪u k, x⟫_ℂ‖ =
      ‖∑ k ∈ Finset.range n, (starRingEnd ℂ (c k)) • ⟪x, u k⟫_ℂ‖ := by
  have heq : (∑ k ∈ Finset.range n, c k • ⟪u k, x⟫_ℂ) =
      starRingEnd ℂ (∑ k ∈ Finset.range n, (starRingEnd ℂ (c k)) • ⟪x, u k⟫_ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_eq_mul, inner_conj_symm]
  rw [heq, RCLike.norm_conj]

private lemma norm_sum_smul_inner_sub_left_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (c : ℕ → ℂ) (x : H) (f g : ℕ → H) :
    ‖∑ k ∈ Finset.range n, c k • (⟪f k, x⟫_ℂ - ⟪g k, x⟫_ℂ)‖ =
      ‖∑ k ∈ Finset.range n, (starRingEnd ℂ (c k)) • ⟪x, f k - g k⟫_ℂ‖ := by
  have heq : (∑ k ∈ Finset.range n, c k • (⟪f k, x⟫_ℂ - ⟪g k, x⟫_ℂ)) =
      starRingEnd ℂ (∑ k ∈ Finset.range n, (starRingEnd ℂ (c k)) • ⟪x, f k - g k⟫_ℂ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_eq_mul, inner_sub_right, inner_conj_symm]
  rw [heq, RCLike.norm_conj]

/-- **Proposition 2.8 (`main.tex:713–727`, frame stability part)**: if `{f_k}_{k=0}^∞` is a Hilbert
frame for `H` and `{g_k}_{k=0}^∞` satisfies the weak inner-product perturbation bound with
`0 < λ₁, λ₂ < 1`, then `{g_k}_{k=0}^∞` is a Hilbert frame for `H`. -/
theorem isHilbertFrame_of_inner_perturbation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ → H} {A B lam1 lam2 : ℝ}
    (hf : IsHilbertFrame ℂ f A B)
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖) :
    ∃ A' B' : ℝ, IsHilbertFrame ℂ g A' B' := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB : 0 < B := hA.trans_le hAB
  let A' : ℝ := A * (1 - (lam1 + lam2) / (1 + lam2)) ^ 2
  let B' : ℝ := B * (1 + (lam1 + lam2) / (1 - lam2)) ^ 2
  have h1lam2 : 0 < 1 - lam2 := sub_pos.mpr hlam2_lt
  have h1plam2 : 0 < 1 + lam2 := by linarith
  have hlow_eq : 1 - (lam1 + lam2) / (1 + lam2) = (1 - lam1) / (1 + lam2) := by
    field_simp; ring
  have hlow_pos : 0 < 1 - (lam1 + lam2) / (1 + lam2) := by
    rw [hlow_eq]; exact div_pos (sub_pos.mpr hlam1_lt) h1plam2
  have hlow_le1 : 1 - (lam1 + lam2) / (1 + lam2) ≤ 1 := by
    have : 0 ≤ (lam1 + lam2) / (1 + lam2) := by positivity
    linarith
  have hhigh_ge1 : 1 ≤ 1 + (lam1 + lam2) / (1 - lam2) := by
    have : 0 ≤ (lam1 + lam2) / (1 - lam2) := by positivity
    linarith
  have hA' : 0 < A' := mul_pos hA (sq_pos_of_pos hlow_pos)
  have hA'B' : A' ≤ B' := by
    have h1 : A' ≤ A := by
      calc A' = A * (1 - (lam1 + lam2) / (1 + lam2)) ^ 2 := rfl
        _ ≤ A * 1 ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlow_pos.le hlow_le1 2) hA.le
        _ = A := by ring
    have h2 : B ≤ B' := by
      calc B = B * 1 ^ 2 := by ring
        _ ≤ B * (1 + (lam1 + lam2) / (1 - lam2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hhigh_ge1 2) hB.le
        _ = B' := rfl
    exact h1.trans (hAB.trans h2)
  refine ⟨A', B', isHilbertFrame_of_forall_inner_isHilbertFrame hA' hA'B' fun x hx ↦ ?_⟩
  have hfx := isHilbertFrame_inner_of_isHilbertFrame hf hx
  have hpert_x : ∀ (n : ℕ) (c : ℕ → ℂ),
      ‖∑ k ∈ Finset.range n, c k • (⟪f k, x⟫_ℂ - ⟪g k, x⟫_ℂ)‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪f k, x⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪g k, x⟫_ℂ‖ +
        0 * Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := fun n c ↦ by
    rw [zero_mul, add_zero, norm_sum_smul_inner_sub_left_eq, norm_sum_smul_inner_left_eq,
      norm_sum_smul_inner_left_eq]
    exact hpert n (fun k ↦ starRingEnd ℂ (c k)) x
  have hgx := isHilbertFrame_of_casazzaChristensen_perturbation hfx
    hlam1_pos.le hlam2_pos.le le_rfl (by simpa using max_lt hlam1_lt hlam2_lt) hpert_x
  convert hgx using 1
  · simp only [A', zero_div, add_zero]; ring
  · simp only [B', zero_div, add_zero]; ring

private lemma pert_norm_bounds_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ → H} {lam1 lam2 : ℝ}
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖)
    (n : ℕ) (c : ℕ → ℂ) :
    (1 - lam2) * ‖∑ k ∈ Finset.range n, c k • g k‖ ≤
      (1 + lam1) * ‖∑ k ∈ Finset.range n, c k • f k‖ ∧
    (1 - lam1) * ‖∑ k ∈ Finset.range n, c k • f k‖ ≤
      (1 + lam2) * ‖∑ k ∈ Finset.range n, c k • g k‖ := by
  let u : H := ∑ k ∈ Finset.range n, c k • f k
  let v : H := ∑ k ∈ Finset.range n, c k • g k
  have hinner_u : ∀ x : H, ⟪x, u⟫_ℂ = ∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ := fun x ↦ by
    simp [u, inner_sum, inner_smul_right, smul_eq_mul]
  have hinner_v : ∀ x : H, ⟪x, v⟫_ℂ = ∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ := fun x ↦ by
    simp [v, inner_sum, inner_smul_right, smul_eq_mul]
  have hinner_sub : ∀ x : H, ⟪x, u - v⟫_ℂ = ∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ :=
    fun x ↦ by
      have hsub : u - v = ∑ k ∈ Finset.range n, c k • (f k - g k) := by
        simp only [u, v, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      rw [hsub, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, smul_eq_mul]
  have hpert_uv : ∀ x : H, ‖⟪x, u - v⟫_ℂ‖ ≤ lam1 * ‖⟪x, u⟫_ℂ‖ + lam2 * ‖⟪x, v⟫_ℂ‖ := fun x ↦ by
    rw [hinner_sub, hinner_u, hinner_v]
    exact hpert n c x
  have hstep : ∀ (a b : H) (la lb : ℝ), 0 ≤ la → la < 1 → 0 ≤ lb →
      (‖⟪b, a - b⟫_ℂ‖ ≤ la * ‖⟪b, a⟫_ℂ‖ + lb * ‖⟪b, b⟫_ℂ‖) →
      (1 - lb) * ‖b‖ ≤ (1 + la) * ‖a‖ := by
    intro a b la lb hla_nn _ hlb_nn h
    rcases eq_or_ne b 0 with rfl | hb_ne
    · simp only [norm_zero, mul_zero]; positivity
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    have hlow : ‖b‖ ^ 2 - ‖b‖ * ‖a‖ ≤ ‖⟪b, a - b⟫_ℂ‖ := by
      have h1 : ‖b‖ ^ 2 - ‖⟪b, a⟫_ℂ‖ ≤ ‖⟪b, a - b⟫_ℂ‖ := by
        have hbb : ‖⟪b, b⟫_ℂ‖ = ‖b‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          simp
        rw [inner_sub_right, ← hbb]
        calc ‖⟪b, b⟫_ℂ‖ - ‖⟪b, a⟫_ℂ‖ ≤ ‖⟪b, b⟫_ℂ - ⟪b, a⟫_ℂ‖ := norm_sub_norm_le _ _
          _ = ‖⟪b, a⟫_ℂ - ⟪b, b⟫_ℂ‖ := norm_sub_rev _ _
      have hcs : ‖⟪b, a⟫_ℂ‖ ≤ ‖b‖ * ‖a‖ := norm_inner_le_norm b a
      linarith
    have hhigh : la * ‖⟪b, a⟫_ℂ‖ + lb * ‖⟪b, b⟫_ℂ‖ ≤ la * (‖b‖ * ‖a‖) + lb * ‖b‖ ^ 2 := by
      have hbb : ‖⟪b, b⟫_ℂ‖ = ‖b‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [hbb]
      gcongr
      exact norm_inner_le_norm b a
    have hsq : ‖b‖ * ((1 - lb) * ‖b‖) ≤ ‖b‖ * ((1 + la) * ‖a‖) := by linarith
    exact le_of_mul_le_mul_left hsq hb_pos
  refine ⟨hstep u v lam1 lam2 hlam1_pos.le hlam1_lt hlam2_pos.le (hpert_uv v), ?_⟩
  have hpert_vu : ‖⟪u, v - u⟫_ℂ‖ ≤ lam2 * ‖⟪u, v⟫_ℂ‖ + lam1 * ‖⟪u, u⟫_ℂ‖ := by
    rw [← neg_sub u v, inner_neg_right, norm_neg]
    simpa [add_comm] using hpert_uv u
  exact hstep v u lam2 lam1 hlam2_pos.le hlam2_lt hlam1_pos.le hpert_vu

private lemma linearCombination_eq_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f g : ℕ → H} {lam1 lam2 : ℝ}
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖)
    (c : ℕ →₀ ℂ) :
    Finsupp.linearCombination ℂ f c = 0 ↔ Finsupp.linearCombination ℂ g c = 0 := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range c.support
  have hsum_f : Finsupp.linearCombination ℂ f c = ∑ k ∈ Finset.range n, c k • f k := by
    rw [Finsupp.linearCombination_apply]
    exact Finset.sum_subset hn fun k _ hkc ↦ by simp [Finsupp.notMem_support_iff.mp hkc]
  have hsum_g : Finsupp.linearCombination ℂ g c = ∑ k ∈ Finset.range n, c k • g k := by
    rw [Finsupp.linearCombination_apply]
    exact Finset.sum_subset hn fun k _ hkc ↦ by simp [Finsupp.notMem_support_iff.mp hkc]
  obtain ⟨hb1, hb2⟩ := pert_norm_bounds_finset hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert n c
  rw [hsum_f, hsum_g]
  refine ⟨fun hf0 ↦ ?_, fun hg0 ↦ ?_⟩
  · rw [hf0, norm_zero, mul_zero] at hb1
    have hnonpos : (1 - lam2) * ‖∑ k ∈ Finset.range n, c k • g k‖ ≤ 0 := hb1
    have hnorm0 : ‖∑ k ∈ Finset.range n, c k • g k‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right hnonpos (sub_pos.mpr hlam2_lt)
    exact norm_le_zero_iff.mp hnorm0
  · rw [hg0, norm_zero, mul_zero] at hb2
    have hnonpos : (1 - lam1) * ‖∑ k ∈ Finset.range n, c k • f k‖ ≤ 0 := hb2
    have hnorm0 : ‖∑ k ∈ Finset.range n, c k • f k‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right hnonpos (sub_pos.mpr hlam1_lt)
    exact norm_le_zero_iff.mp hnorm0

private def spanLift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ℕ → H) :
    (ℕ →₀ ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range v) :=
  (Finsupp.linearCombination ℂ v).codRestrict _ (fun c ↦ by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

private lemma surjective_spanLift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → H) : Function.Surjective (spanLift v) := by
  rintro ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  exact ⟨c, rfl⟩

private def spanEquivOfPerturbation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ → H} {lam1 lam2 : ℝ}
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖) :
    Submodule.span ℂ (Set.range f) ≃ₗ[ℂ] Submodule.span ℂ (Set.range g) :=
  have hker : LinearMap.ker (spanLift f) = LinearMap.ker (spanLift g) := by
    ext c
    simp only [LinearMap.mem_ker, spanLift, LinearMap.codRestrict_apply, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    exact linearCombination_eq_zero_iff hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert c
  (LinearMap.quotKerEquivOfSurjective (spanLift f) (surjective_spanLift f)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (LinearMap.quotKerEquivOfSurjective (spanLift g) (surjective_spanLift g)))

private lemma spanEquivOfPerturbation_apply_gen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f g : ℕ → H} {lam1 lam2 : ℝ}
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖)
    (k : ℕ) :
    spanEquivOfPerturbation hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert
        ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ =
      ⟨g k, Submodule.subset_span ⟨k, rfl⟩⟩ := by
  dsimp only [spanEquivOfPerturbation]
  have hsingle : spanLift f (Finsupp.single k 1) = ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ := by
    ext; simp [spanLift]
  rw [← hsingle, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h1 : (LinearMap.quotKerEquivOfSurjective (spanLift f) (surjective_spanLift f)).symm
      (spanLift f (Finsupp.single k 1)) = Submodule.Quotient.mk (Finsupp.single k 1) := by
    apply (LinearMap.quotKerEquivOfSurjective (spanLift f) (surjective_spanLift f)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [h1, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  ext; simp [spanLift]

private lemma span_mem_eq_finsuppSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → H) (c : ℕ →₀ ℂ) (hx : (c.sum fun i a ↦ a • v i) ∈ Submodule.span ℂ (Set.range v)) :
    (⟨c.sum fun i a ↦ a • v i, hx⟩ : Submodule.span ℂ (Set.range v)) =
      c.sum fun k a ↦ a • ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ := by
  ext
  simp [Finsupp.sum]

/-- **Proposition 2.8 (`main.tex:713–765`, full linear-operator representation without
`¬ FiniteDimensional`)**: if `{f_k}_{k=0}^∞` is a Hilbert frame for an arbitrary complex inner
product space `H` with a linear shift `T₀ : span f →ₗ[ℂ] H`, and `{g_k}_{k=0}^∞` satisfies the
weak inner-product perturbation bound with `0 < λ₁, λ₂ < 1`, then `{g_k}_{k=0}^∞` is a Hilbert
frame for `H` and admits a `ℂ`-linear shift operator `V : span g →ₗ[ℂ] H` with
`g (k + 1) = V ⟨g k, _⟩`. -/
theorem isHilbertFrame_and_linear_operator_rep_of_inner_perturbation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ → H} {A B lam1 lam2 : ℝ}
    (hf_rep : ∃ T₀ : Submodule.span ℂ (Set.range f) →ₗ[ℂ] H,
      ∀ k : ℕ, f (k + 1) = T₀ ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩)
    (hf : IsHilbertFrame ℂ f A B)
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖) :
    (∃ A' B' : ℝ, IsHilbertFrame ℂ g A' B') ∧
      ∃ V : Submodule.span ℂ (Set.range g) →ₗ[ℂ] H,
        ∀ k : ℕ, g (k + 1) = V ⟨g k, Submodule.subset_span ⟨k, rfl⟩⟩ := by
  refine ⟨isHilbertFrame_of_inner_perturbation hf hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert, ?_⟩
  obtain ⟨T₀, hT₀⟩ := hf_rep
  have hT₀_mem : ∀ x : Submodule.span ℂ (Set.range f),
      T₀ x ∈ Submodule.span ℂ (Set.range f) := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    rw [span_mem_eq_finsuppSum f c hx, map_finsuppSum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    dsimp only
    rw [map_smul, ← hT₀ k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + 1, rfl⟩)
  let T₀' : Submodule.span ℂ (Set.range f) →ₗ[ℂ] Submodule.span ℂ (Set.range f) :=
    T₀.codRestrict _ hT₀_mem
  let Q := spanEquivOfPerturbation hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert
  let V : Submodule.span ℂ (Set.range g) →ₗ[ℂ] H :=
    (Submodule.span ℂ (Set.range g)).subtype.comp
      (Q.toLinearMap.comp (T₀'.comp Q.symm.toLinearMap))
  refine ⟨V, fun k ↦ ?_⟩
  have hQ_symm : Q.symm ⟨g k, Submodule.subset_span ⟨k, rfl⟩⟩ =
      ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ := by
    rw [← spanEquivOfPerturbation_apply_gen hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert k]
    exact Q.symm_apply_apply _
  have hT₀'_fk : T₀' ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ =
      ⟨f (k + 1), Submodule.subset_span ⟨k + 1, rfl⟩⟩ := by
    ext; exact (hT₀ k).symm
  simp only [V, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
  rw [hQ_symm, hT₀'_fk,
    spanEquivOfPerturbation_apply_gen hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert (k + 1)]

private lemma denseRange_subtypeL_span_of_isHilbertFrame {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ℕ → H} {A B : ℝ}
    (hv : IsHilbertFrame ℂ v A B) :
    DenseRange (Submodule.span ℂ (Set.range v)).subtypeL := by
  have hdense : Dense (Submodule.span ℂ (Set.range v) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    exact hv.eq_zero_of_forall_inner_eq_zero fun k ↦ hy (v k) (Submodule.subset_span ⟨k, rfl⟩)
  simpa [DenseRange, Submodule.subtypeL] using hdense

/-- **Proposition 2.8 (`main.tex:713–765`, bounded-operator representation on complete Hilbert
spaces)**: if `{f_k}_{k=0}^∞ = {T^k f₁}_{k=0}^∞` is a Hilbert frame for a complete complex
Hilbert space `H` with `T : H →L[ℂ] H`, and `{g_k}_{k=0}^∞` satisfies the weak inner-product
perturbation bound with `0 < λ₁, λ₂ < 1`, then `{g_k}_{k=0}^∞` is a Hilbert frame for `H` and
there exists a bounded linear operator `V : H →L[ℂ] H` such that `g k = (V ^ k) (g 0)` for all
`k : ℕ`. -/
theorem isHilbertFrame_and_operator_rep_of_inner_perturbation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {f₁ : H} {f g : ℕ → H} {A B lam1 lam2 : ℝ}
    (hf_eq : ∀ k : ℕ, f k = (T ^ k) f₁)
    (hf : IsHilbertFrame ℂ f A B)
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖) :
    (∃ A' B' : ℝ, IsHilbertFrame ℂ g A' B') ∧
      ∃ V : H →L[ℂ] H, ∀ k : ℕ, g k = (V ^ k) (g 0) := by
  obtain ⟨A', B', hg⟩ :=
    isHilbertFrame_of_inner_perturbation hf hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert
  refine ⟨⟨A', B', hg⟩, ?_⟩
  let Sf := Submodule.span ℂ (Set.range f)
  let Sg := Submodule.span ℂ (Set.range g)
  let Q := spanEquivOfPerturbation hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert
  have hQ_apply_comb : ∀ (c : ℕ →₀ ℂ) (hx : (c.sum fun i a ↦ a • f i) ∈ Sf) (n : ℕ),
      c.support ⊆ Finset.range n →
      (Q ⟨c.sum fun i a ↦ a • f i, hx⟩ : H) =
        ∑ k ∈ Finset.range n, c k • g k := by
    intro c hx n hn
    rw [span_mem_eq_finsuppSum f c hx, map_finsuppSum]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_smul, Finsupp.sum]
    have hcongr : ∑ x ∈ c.support, c x •
        ((Q ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩ : Sg) : H) =
        ∑ x ∈ c.support, c x • g x := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [spanEquivOfPerturbation_apply_gen]
    rw [hcongr]
    exact Finset.sum_subset hn fun k _ hkc ↦ by simp [Finsupp.notMem_support_iff.mp hkc]
  have hQ_norm : ∀ x : Sf, ‖(Q x : H)‖ ≤ ((1 + lam1) / (1 - lam2)) * ‖(x : H)‖ := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range c.support
    have hx_sum : (c.sum fun i a ↦ a • f i) = ∑ k ∈ Finset.range n, c k • f k := by
      rw [Finsupp.sum]
      exact Finset.sum_subset hn fun k _ hkc ↦ by simp [Finsupp.notMem_support_iff.mp hkc]
    rw [hQ_apply_comb c hx n hn]
    change ‖∑ k ∈ Finset.range n, c k • g k‖ ≤
      ((1 + lam1) / (1 - lam2)) * ‖c.sum fun i a ↦ a • f i‖
    rw [hx_sum]
    have hb1 := (pert_norm_bounds_finset hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert n c).1
    rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hlam2_lt)]
    exact hb1
  have hQ_symm_norm : ∀ y : Sg, ‖(Q.symm y : H)‖ ≤ ((1 + lam2) / (1 - lam1)) * ‖(y : H)‖ := by
    intro y
    obtain ⟨⟨u, hu⟩, rfl⟩ := Q.surjective y
    rw [Q.symm_apply_apply]
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range c.support
    have hu_sum : (c.sum fun i a ↦ a • f i) = ∑ k ∈ Finset.range n, c k • f k := by
      rw [Finsupp.sum]
      exact Finset.sum_subset hn fun k _ hkc ↦ by simp [Finsupp.notMem_support_iff.mp hkc]
    change ‖c.sum fun i a ↦ a • f i‖ ≤
      ((1 + lam2) / (1 - lam1)) * ‖(Q ⟨c.sum fun i a ↦ a • f i, hu⟩ : H)‖
    rw [hQ_apply_comb c hu n hn, hu_sum]
    have hb := (pert_norm_bounds_finset hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert n c).2
    rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hlam1_lt)]
    exact hb
  let Q_clm : Sf →L[ℂ] H := (Sg.subtype.comp Q.toLinearMap).mkContinuous _ hQ_norm
  let Q_symm_clm : Sg →L[ℂ] H := (Sf.subtype.comp Q.symm.toLinearMap).mkContinuous _ hQ_symm_norm
  let Q_ext : H →L[ℂ] H := Q_clm.extend Sf.subtypeL
  let Q_inv : H →L[ℂ] H := Q_symm_clm.extend Sg.subtypeL
  have hdense_f : DenseRange Sf.subtypeL := denseRange_subtypeL_span_of_isHilbertFrame hf
  have hdense_g : DenseRange Sg.subtypeL := denseRange_subtypeL_span_of_isHilbertFrame hg
  have huni_f : IsUniformInducing Sf.subtypeL := isometry_subtype_coe.isUniformInducing
  have huni_g : IsUniformInducing Sg.subtypeL := isometry_subtype_coe.isUniformInducing
  have hQ_ext_sub : ∀ x : Sf, Q_ext (x : H) = (Q x : H) := fun x ↦
    ContinuousLinearMap.extend_eq Q_clm hdense_f huni_f x
  have hQ_inv_sub : ∀ y : Sg, Q_inv (y : H) = (Q.symm y : H) := fun y ↦
    ContinuousLinearMap.extend_eq Q_symm_clm hdense_g huni_g y
  have hcomp_fg : Q_ext.comp Q_inv = ContinuousLinearMap.id ℂ H := by
    refine DFunLike.ext' (hdense_g.equalizer (Q_ext.comp Q_inv).continuous continuous_id ?_)
    funext y
    change Q_ext (Q_inv (y : H)) = (y : H)
    rw [hQ_inv_sub y, hQ_ext_sub (Q.symm y)]
    exact congrArg Subtype.val (Q.apply_symm_apply y)
  have hcomp_gf : Q_inv.comp Q_ext = ContinuousLinearMap.id ℂ H := by
    refine DFunLike.ext' (hdense_f.equalizer (Q_inv.comp Q_ext).continuous continuous_id ?_)
    funext x
    change Q_inv (Q_ext (x : H)) = (x : H)
    rw [hQ_ext_sub x, hQ_inv_sub (Q x)]
    exact congrArg Subtype.val (Q.symm_apply_apply x)
  let V : H →L[ℂ] H := Q_ext.comp (T.comp Q_inv)
  have hV_pow : ∀ k : ℕ, V ^ k = Q_ext.comp ((T ^ k).comp Q_inv) := by
    intro k
    induction k with
    | zero =>
      ext x
      change x = Q_ext (Q_inv x)
      exact (DFunLike.congr_fun hcomp_fg x).symm
    | succ m ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih]
      ext x
      have h1 : Q_inv (Q_ext (T (Q_inv x))) = T (Q_inv x) :=
        DFunLike.congr_fun hcomp_gf (T (Q_inv x))
      simp only [ContinuousLinearMap.comp_apply, V, h1]
  refine ⟨V, fun k ↦ ?_⟩
  rw [hV_pow k, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hg0 : Q_inv (g 0) = f₁ := by
    have h0 := hQ_inv_sub ⟨g 0, Submodule.subset_span ⟨0, rfl⟩⟩
    have hQ0 : Q.symm ⟨g 0, Submodule.subset_span ⟨0, rfl⟩⟩ =
        ⟨f 0, Submodule.subset_span ⟨0, rfl⟩⟩ := by
      rw [← spanEquivOfPerturbation_apply_gen hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert 0]
      exact Q.symm_apply_apply _
    change Q_inv (g 0) = f₁
    rw [h0, hQ0]
    exact hf_eq 0
  rw [hg0, ← hf_eq k]
  have hk := hQ_ext_sub ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩
  change g k = Q_ext (f k)
  rw [hk, spanEquivOfPerturbation_apply_gen hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert k]

/-- **Proposition 2.8 (`main.tex:713–765`, infinite-dimensional linear independence corollary)**:
under the hypotheses of `isHilbertFrame_and_linear_operator_rep_of_inner_perturbation`, if `H` is
infinite-dimensional (`¬ FiniteDimensional ℂ H`), then `g` is `ℂ`-linearly independent. -/
theorem linearIndependent_of_inner_perturbation_of_infiniteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hinfH : ¬ FiniteDimensional ℂ H)
    {f g : ℕ → H} {A B lam1 lam2 : ℝ}
    (hf_rep : ∃ T₀ : Submodule.span ℂ (Set.range f) →ₗ[ℂ] H,
      ∀ k : ℕ, f (k + 1) = T₀ ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩)
    (hf : IsHilbertFrame ℂ f A B)
    (hlam1_pos : 0 < lam1) (hlam1_lt : lam1 < 1)
    (hlam2_pos : 0 < lam2) (hlam2_lt : lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, f k - g k⟫_ℂ‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • ⟪x, f k⟫_ℂ‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖) :
    LinearIndependent ℂ g := by
  obtain ⟨⟨A', B', hg⟩, V, hV⟩ := isHilbertFrame_and_linear_operator_rep_of_inner_perturbation
    hf_rep hf hlam1_pos hlam1_lt hlam2_pos hlam2_lt hpert
  have hinf_span : ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) := by
    intro hfin
    let M : Submodule ℂ H := Submodule.span ℂ (Set.range g)
    have : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
    have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
    have htop : M = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ M ⊔ Mᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      have hw0 : w = 0 :=
        hg.eq_zero_of_forall_inner_eq_zero fun k ↦
          (Submodule.mem_orthogonal M w).mp hw (g k) (Submodule.subset_span ⟨k, rfl⟩)
      simpa [hw0] using hu
    have hfinH : FiniteDimensional ℂ H := by
      have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hfin
      exact (Submodule.topEquiv : (⊤ : Submodule ℂ H) ≃ₗ[ℂ] H).finiteDimensional
    exact hinfH hfinH
  exact (linearIndependent_iff_exists_linearMap_iterate hinf_span).mpr ⟨V, hV⟩

end Prop28

section Witnesses

private def diagHalfLM : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 ![(1 / 2 : ℂ) * x 0, (-1 / 2 : ℂ) * x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

private def diagHalfCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagHalfLM.toContinuousLinearMap

private lemma diagHalfCLM_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    diagHalfCLM x 0 = (1 / 2 : ℂ) * x 0 := by
  rfl

private lemma diagHalfCLM_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    diagHalfCLM x 1 = (-1 / 2 : ℂ) * x 1 := by
  rfl

private lemma diagHalfCLM_pow_phi (k : ℕ) :
    let φ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ((diagHalfCLM ^ k) φ) 0 = (1 / 2 : ℂ) ^ k ∧
      ((diagHalfCLM ^ k) φ) 1 = (-1 / 2 : ℂ) ^ k := by
  intro φ
  induction k with
  | zero => simp [φ]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨?_, ?_⟩
    · rw [diagHalfCLM_apply_zero, ih.1]; ring
    · rw [diagHalfCLM_apply_one, ih.2]; ring

/-- **Proposition 2.1 (`main.tex:246–254`) non-vacuity witness**: on `EuclideanSpace ℂ (Fin 2)`,
the diagonal self-adjoint operator `T : (x₀, x₁) ↦ (x₀ / 2, -x₁ / 2)` and `φ = (1, 1)` generate
an `(8/15, 32/15)`-Hilbert frame, and `exists_unitary_multiplicationOperator_of_isSelfAdjoint`
exhibits the spectral measure `μ` on `spectrum ℂ T` and unitary equivalence `V : H ≃ₗᵢ[ℂ] L²(μ)`. -/
theorem exists_selfAdjoint_dynamicalFrame_witness_fin2 :
    let H := EuclideanSpace ℂ (Fin 2)
    ∃ (T : H →L[ℂ] H) (φ : H) (hT : IsSelfAdjoint T),
      IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) (8 / 15) (32 / 15) ∧
      ∃ (μ : Measure (spectrum ℂ T)) (_ : IsFiniteMeasure μ) (V : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
        μ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) ∧
          (∀ g : C(spectrum ℂ T, ℂ), ∫ x, g x ∂μ = ⟪φ, cfcHom hT.isStarNormal g φ⟫_ℂ) ∧
          ∀ f : Lp ℂ 2 μ,
            V (T (V.symm f)) =
              MeasureTheory.Lp.multiplicationOperator
                (ContinuousMap.toLp ∞ μ ℂ
                  ⟨fun x : spectrum ℂ T ↦ (x : ℂ), continuous_subtype_val⟩)
                f := by
  let φ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hT : IsSelfAdjoint diagHalfCLM := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ContinuousLinearMap.coe_coe,
      diagHalfCLM_apply_zero, diagHalfCLM_apply_one, map_mul, map_div₀, map_neg, map_one, map_ofNat]
    ring
  have hframe : IsHilbertFrame ℂ (fun k : ℕ ↦ (diagHalfCLM ^ k) φ) (8 / 15) (32 / 15) := by
    refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    set a : ℂ := x 0
    set b : ℂ := x 1
    have hx_norm : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hinner : ∀ k : ℕ, ⟪(diagHalfCLM ^ k) φ, x⟫_ℂ =
        (1 / 2 : ℂ) ^ k * a + (-1 / 2 : ℂ) ^ k * b := fun k ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
        (diagHalfCLM_pow_phi k).1, (diagHalfCLM_pow_phi k).2]
      have h1 : starRingEnd ℂ ((1 / 2 : ℂ) ^ k) = (1 / 2 : ℂ) ^ k := by
        rw [map_pow, map_div₀, map_one, map_ofNat]
      have h2 : starRingEnd ℂ ((-1 / 2 : ℂ) ^ k) = (-1 / 2 : ℂ) ^ k := by
        rw [map_pow, map_div₀, map_neg, map_one, map_ofNat]
      rw [h1, h2]
      ring
    have heven : ∀ m : ℕ, ‖⟪(diagHalfCLM ^ (2 * m)) φ, x⟫_ℂ‖ ^ 2 =
        (1 / 16 : ℝ) ^ m * ‖a + b‖ ^ 2 := fun m ↦ by
      rw [hinner (2 * m)]
      have hpow1 : (1 / 2 : ℂ) ^ (2 * m) = (((1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_mul]; push_cast; norm_num
      have hpow2 : (-1 / 2 : ℂ) ^ (2 * m) = (((1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_mul]; push_cast; norm_num
      have heq : (1 / 2 : ℂ) ^ (2 * m) * a + (-1 / 2 : ℂ) ^ (2 * m) * b =
          (((1 / 4 : ℝ) ^ m : ℝ) : ℂ) * (a + b) := by
        rw [hpow1, hpow2]; ring
      rw [heq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have hodd : ∀ m : ℕ, ‖⟪(diagHalfCLM ^ (2 * m + 1)) φ, x⟫_ℂ‖ ^ 2 =
        (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ m * ‖a - b‖ ^ 2 := fun m ↦ by
      rw [hinner (2 * m + 1)]
      have hpow1 : (1 / 2 : ℂ) ^ (2 * m + 1) = (1 / 2 : ℂ) * (((1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_succ', pow_mul]; push_cast; norm_num
      have hpow2 : (-1 / 2 : ℂ) ^ (2 * m + 1) = -(1 / 2 : ℂ) * (((1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_succ', pow_mul]; push_cast; norm_num
      have heq : (1 / 2 : ℂ) ^ (2 * m + 1) * a + (-1 / 2 : ℂ) ^ (2 * m + 1) * b =
          (((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m : ℝ) : ℂ) * (a - b) := by
        rw [hpow1, hpow2]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have hsum_even : Summable (fun m : ℕ ↦ ‖⟪(diagHalfCLM ^ (2 * m)) φ, x⟫_ℂ‖ ^ 2) := by
      simp_rw [heven]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hsum_odd : Summable (fun m : ℕ ↦ ‖⟪(diagHalfCLM ^ (2 * m + 1)) φ, x⟫_ℂ‖ ^ 2) := by
      simp_rw [hodd]
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_right _
    have hsum : Summable (fun k : ℕ ↦ ‖⟪(diagHalfCLM ^ k) φ, x⟫_ℂ‖ ^ 2) :=
      hsum_even.even_add_odd hsum_odd
    have htsum : (∑' k : ℕ, ‖⟪(diagHalfCLM ^ k) φ, x⟫_ℂ‖ ^ 2) =
        (16 / 15 : ℝ) * ‖a + b‖ ^ 2 + (4 / 15 : ℝ) * ‖a - b‖ ^ 2 := by
      rw [(hsum_even.hasSum.even_add_odd hsum_odd.hasSum).tsum_eq]
      simp_rw [heven, hodd, tsum_mul_right]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)]
      norm_num
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
      parallelogram_law_with_norm ℝ a b
    refine ⟨hsum, ?_, ?_⟩
    · rw [htsum, hx_norm]
      nlinarith [sq_nonneg ‖a + b‖, sq_nonneg ‖a - b‖]
    · rw [htsum, hx_norm]
      nlinarith [sq_nonneg ‖a + b‖, sq_nonneg ‖a - b‖]
  exact ⟨diagHalfCLM, φ, hT, hframe,
    exists_unitary_multiplicationOperator_of_isSelfAdjoint hT hframe⟩

/-- **Comprehensive joint intended-domain witness on `ℓ²(ℕ, ℂ)`**: simultaneously witnesses
`isHilbertFrame_unilateralRightShift_orbit` (Section 1), Proposition 2.2 (repaired),
Proposition 2.3, Proposition 2.4, Lemma 2.5, and Proposition 2.8 (`main.tex:713–765`) on
`ℓ²(ℕ, ℂ)` with the unilateral right shift `T`, generator `f₁ = e₀`, and perturbation
`g_k = (5/4) T^k f₁`. -/
theorem exists_intended_domain_witness_l2 :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let T : H →L[ℂ] H := unilateralRightShift
    let f₁ : H := lp.single 2 0 (1 : ℂ)
    let g : ℕ → H := fun k ↦ ((5 / 4 : ℝ) : ℂ) • (T ^ k) f₁
    IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) f₁) 1 1 ∧
      DenseRange (T - (2 : ℂ) • ContinuousLinearMap.id ℂ H) ∧
      IsFrameSequence (fun k : ℕ ↦ (T ^ k) f₁) ∧
      ((∀ φ : H, Tendsto (fun n : ℕ ↦ (T.adjoint ^ n) φ) atTop (𝓝 0)) ∧
        ∃ S : H ≃L[ℂ] H,
          T.comp ((S : H →L[ℂ] H).comp T.adjoint) =
            (S : H →L[ℂ] H) - ‖f₁‖ • operatorResponse ((‖f₁‖ : ℂ)⁻¹ • f₁) f₁) ∧
      IsHilbertFrame ℂ (fun k : ℕ ↦ ⟪(T ^ k) f₁, f₁⟫_ℂ) (1 * ‖f₁‖ ^ 2) (1 * ‖f₁‖ ^ 2) ∧
      ((∃ A' B' : ℝ, IsHilbertFrame ℂ g A' B') ∧
        ∃ V : H →L[ℂ] H, ∀ k : ℕ, g k = (V ^ k) (g 0)) := by
  intro H T f₁ g
  have hf : IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) f₁) 1 1 :=
    isHilbertFrame_unilateralRightShift_orbit
  have hf₁ : f₁ ≠ 0 := by
    intro h0
    have h1 : (lp.single 2 0 (1 : ℂ) : ℕ → ℂ) 0 = 1 := by simp [lp.single_apply]
    rw [show lp.single 2 0 (1 : ℂ) = f₁ from rfl, h0] at h1
    simp at h1
  have hdense : DenseRange (T - (2 : ℂ) • ContinuousLinearMap.id ℂ H) :=
    denseRange_sub_smul_id_of_isHilbertFrame_iterate hf (by norm_num : (1 : ℝ) ≤ ‖(2 : ℂ)‖)
  have hfs : IsFrameSequence (fun k : ℕ ↦ (T ^ k) f₁) :=
    hf.isFrameSequenceWithBounds.isFrameSequence
  have hlyap := (isHilbertFrame_iterate_iff_tendsto_and_lyapunov hf₁ hf.isBesselFamily).mp
    ⟨1, 1, hf⟩
  have hinner := isHilbertFrame_inner_of_isHilbertFrame hf hf₁
  have hpert : ∀ (n : ℕ) (c : ℕ → ℂ) (x : H),
      ‖∑ k ∈ Finset.range n, c k • ⟪x, (T ^ k) f₁ - g k⟫_ℂ‖ ≤
        (1 / 2 : ℝ) * ‖∑ k ∈ Finset.range n, c k • ⟪x, (T ^ k) f₁⟫_ℂ‖ +
        (1 / 2 : ℝ) * ‖∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ‖ := by
    intro n c x
    have hdiff : ∀ k : ℕ, (T ^ k) f₁ - g k = ((-1 / 4 : ℝ) : ℂ) • (T ^ k) f₁ := fun k ↦ by
      dsimp [g]
      calc (T ^ k) f₁ - ((5 / 4 : ℝ) : ℂ) • (T ^ k) f₁
          = (1 : ℂ) • (T ^ k) f₁ - ((5 / 4 : ℝ) : ℂ) • (T ^ k) f₁ := by rw [one_smul]
        _ = ((1 : ℂ) - ((5 / 4 : ℝ) : ℂ)) • (T ^ k) f₁ := (sub_smul _ _ _).symm
        _ = ((-1 / 4 : ℝ) : ℂ) • (T ^ k) f₁ := by push_cast; norm_num
    have hsum : (∑ k ∈ Finset.range n, c k • ⟪x, (T ^ k) f₁ - g k⟫_ℂ) =
        ((-1 / 4 : ℝ) : ℂ) • ∑ k ∈ Finset.range n, c k • ⟪x, (T ^ k) f₁⟫_ℂ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdiff k, inner_smul_right, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [hsum, norm_smul, Complex.norm_real]
    have hnorm4 : ‖(-1 / 4 : ℝ)‖ = 1 / 4 := by norm_num
    rw [hnorm4]
    nlinarith [norm_nonneg (∑ k ∈ Finset.range n, c k • ⟪x, (T ^ k) f₁⟫_ℂ),
      norm_nonneg (∑ k ∈ Finset.range n, c k • ⟪x, g k⟫_ℂ)]
  have hprop8 := isHilbertFrame_and_operator_rep_of_inner_perturbation
    (fun _ ↦ rfl) hf (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hpert
  exact ⟨hf, hdense, hfs, hlyap, hinner, hprop8⟩

private lemma memℓp_bilateralShiftFun {x : lp (fun _ : ℤ ↦ ℂ) 2} (d : ℤ) :
    Memℓp (fun n : ℤ ↦ x (n + d)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]; simp_rw [Real.rpow_two]
  have hx : Summable (fun n : ℤ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  exact (Equiv.addRight d).summable_iff.mpr hx

private def bilateralShiftLM : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ x (n - 1),
    show Memℓp (fun n : ℤ ↦ x (n - 1)) 2 by
      simpa [sub_eq_add_neg] using memℓp_bilateralShiftFun (x := x) (-1)⟩
  map_add' x y := by
    ext n
    change x (n - 1) + y (n - 1) = (x + y) (n - 1)
    rfl
  map_smul' c x := by
    ext n
    change c * x (n - 1) = (c • x) (n - 1)
    rfl

private def bilateralInvLM : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ x (n + 1), memℓp_bilateralShiftFun (x := x) 1⟩
  map_add' x y := by
    ext n
    change x (n + 1) + y (n + 1) = (x + y) (n + 1)
    rfl
  map_smul' c x := by
    ext n
    change c * x (n + 1) = (c • x) (n + 1)
    rfl

private lemma norm_bilateralShiftLM_le (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖bilateralShiftLM x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
  rw [h2]; simp_rw [Real.rpow_two]
  have htsum : (∑' n : ℤ, ‖(bilateralShiftLM x : ℤ → ℂ) n‖ ^ 2) = ∑' n : ℤ, ‖x n‖ ^ 2 :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦ ‖x n‖ ^ 2)
  have hxnorm : (∑' n : ℤ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  exact (htsum.trans hxnorm).le

private lemma norm_bilateralInvLM_le (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖bilateralInvLM x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
  rw [h2]; simp_rw [Real.rpow_two]
  have htsum : (∑' n : ℤ, ‖(bilateralInvLM x : ℤ → ℂ) n‖ ^ 2) = ∑' n : ℤ, ‖x n‖ ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ ‖x n‖ ^ 2)
  have hxnorm : (∑' n : ℤ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  exact (htsum.trans hxnorm).le

/-- The bilateral right shift equivalence on `ℓ²(ℤ, ℂ)`, mapping `(x_n)` to `(x_{n-1})` with
inverse `(x_{n+1})`. -/
def bilateralShift : lp (fun _ : ℤ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toLinearEquiv :=
    { toLinearMap := bilateralShiftLM
      invFun := bilateralInvLM
      left_inv := fun x ↦ by
        ext n
        change bilateralInvLM (bilateralShiftLM x) n = x n
        simp [bilateralShiftLM, bilateralInvLM]
      right_inv := fun x ↦ by
        ext n
        change bilateralShiftLM (bilateralInvLM x) n = x n
        simp [bilateralShiftLM, bilateralInvLM] }
  continuous_toFun := (bilateralShiftLM.mkContinuous 1 norm_bilateralShiftLM_le).continuous
  continuous_invFun := (bilateralInvLM.mkContinuous 1 norm_bilateralInvLM_le).continuous

/-- Pointwise evaluation of `bilateralShift`: `(bilateralShift x) n = x (n - 1)`. -/
@[simp] theorem bilateralShift_apply (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShift x n = x (n - 1) := by
  change bilateralShiftLM x n = x (n - 1)
  rfl

/-- Pointwise evaluation of `bilateralShift.symm`: `(bilateralShift.symm x) n = x (n + 1)`. -/
@[simp] theorem bilateralShift_symm_apply (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShift.symm x n = x (n + 1) := by
  change bilateralInvLM x n = x (n + 1)
  rfl

private lemma bilateralShift_zpow_single_zero (k : ℤ) :
    (bilateralShift ^ k) (lp.single 2 (0 : ℤ) (1 : ℂ)) = lp.single 2 k (1 : ℂ) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_one_add]
    change bilateralShift ((bilateralShift ^ (m : ℤ)) (lp.single 2 (0 : ℤ) (1 : ℂ))) =
      lp.single 2 (1 + (m : ℤ)) (1 : ℂ)
    rw [ih]
    ext n
    rw [bilateralShift_apply]
    simp only [lp.single_apply, Pi.single_apply]
    congr 1
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one]
    change bilateralShift.symm ((bilateralShift ^ (-(m : ℤ))) (lp.single 2 (0 : ℤ) (1 : ℂ))) =
      lp.single 2 (-1 + -(m : ℤ)) (1 : ℂ)
    rw [ih]
    ext n
    rw [bilateralShift_symm_apply]
    simp only [lp.single_apply, Pi.single_apply]
    congr 1
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Proposition 2.6 and Corollary 2.7 non-vacuity witness**: on `ℓ²(ℤ, ℂ)`, the bilateral shift
`bilateralShift` with `f₀ = e₀` generates a `1`-tight two-sided frame, is self-dual and unitary,
and uniquely determines any invertible operator `eU` generating a dual two-sided frame orbit. -/
theorem exists_bilateral_tightFrame_witness_l2Z :
    let H := lp (fun _ : ℤ ↦ ℂ) 2
    let f₀ : H := lp.single 2 (0 : ℤ) (1 : ℂ)
    IsTightFrame ℂ (fun k : ℤ ↦ (bilateralShift ^ k) f₀) 1 ∧
      IsDualFrame (fun k : ℤ ↦ (bilateralShift ^ k) f₀)
        (fun k : ℤ ↦ (bilateralShift ^ k) f₀) ∧
      (bilateralShift : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) ∧
      ∀ eU : H ≃L[ℂ] H, ∀ g₀ : H,
        IsDualFrame (fun k : ℤ ↦ (bilateralShift ^ k) f₀) (fun k : ℤ ↦ (eU ^ k) g₀) →
        eU = bilateralShift := by
  intro H f₀
  have htight : IsTightFrame ℂ (fun k : ℤ ↦ (bilateralShift ^ k) f₀) 1 := by
    have hfun : (fun k : ℤ ↦ (bilateralShift ^ k) f₀) = fun k : ℤ ↦ lp.single 2 k (1 : ℂ) :=
      funext bilateralShift_zpow_single_zero
    rw [hfun]
    refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
    have hinner : ∀ k : ℤ, ⟪lp.single 2 k (1 : ℂ), x⟫_ℂ = x k := fun k ↦ by
      simp [lp.inner_single_left]
    simp_rw [hinner]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun k : ℤ ↦ ‖x k‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have htsum : (∑' k : ℤ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    exact ⟨hsum, by simp [htsum], by simp [htsum]⟩
  have hframe : IsHilbertFrame ℂ (fun k : ℤ ↦ (bilateralShift ^ k) f₀) 1 1 :=
    isTightFrame_iff.mp htight
  have hframeCLM_eq : hframe.isBesselFamily.frameCLM = ContinuousLinearMap.id ℂ H := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    have hpol : ∀ A : H →L[ℂ] H, (4 : ℂ) * ⟪A x, y⟫_ℂ =
        ⟪A (x + y), x + y⟫_ℂ - ⟪A (x - y), x - y⟫_ℂ -
        Complex.I * ⟪A (x + Complex.I • y), x + Complex.I • y⟫_ℂ +
        Complex.I * ⟪A (x - Complex.I • y), x - Complex.I • y⟫_ℂ := fun A ↦ by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf; simp only [Complex.I_sq]; ring
    have hself : ∀ z : H, ⟪hframe.isBesselFamily.frameCLM z, z⟫_ℂ =
        ⟪ContinuousLinearMap.id ℂ H z, z⟫_ℂ := fun z ↦ by
      rw [hframe.isBesselFamily.inner_frameCLM_self z]
      have hz := le_antisymm ((isHilbertFrame_iff.mp hframe).2.2 z).2.2
        ((isHilbertFrame_iff.mp hframe).2.2 z).2.1
      rw [hz, one_mul, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have h4 := (hpol hframe.isBesselFamily.frameCLM).trans
      (by rw [hself, hself, hself, hself, ← hpol (ContinuousLinearMap.id ℂ H)])
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  have hdual_eq : hframe.dualFamily = fun k : ℤ ↦ (bilateralShift ^ k) f₀ := by
    funext k
    rw [IsHilbertFrame.dualFamily_apply]
    have h1 : hframe.frameEquiv (hframe.frameEquiv.symm ((bilateralShift ^ k) f₀)) =
        hframe.frameEquiv ((bilateralShift ^ k) f₀) := by
      rw [hframe.frameEquiv.apply_symm_apply, hframe.frameEquiv_apply, hframeCLM_eq,
        ContinuousLinearMap.id_apply]
    exact hframe.frameEquiv.injective h1
  have hdual : IsDualFrame (fun k : ℤ ↦ (bilateralShift ^ k) f₀)
      (fun k : ℤ ↦ (bilateralShift ^ k) f₀) := by
    simpa only [hdual_eq] using hframe.isDualFrame_dualFamily
  exact ⟨htight, hdual, mem_unitary_of_isTightFrame_zpow bilateralShift htight,
    fun eU g₀ hd ↦ eq_of_isDualFrame_zpow_of_isTightFrame_zpow bilateralShift eU htight hd⟩

end Witnesses

end Papers.arxiv_2301_06183
