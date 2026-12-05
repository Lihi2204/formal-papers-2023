module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v1), https://arxiv.org/abs/2310.05351v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2310_05351.GeneralizedNC
public import Papers.arxiv_2310_05351.OptimalFeatures
public import Papers.arxiv_2310_05351.PlanarSoftmaxCodes
public import Papers.arxiv_2310_05351.Setup

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Simplex ETF Softmax Codes, Matrix Factorizations, and Self-Duality (`arXiv:2310.05351v1`)

Characterization of Softmax Codes and Tammes Codes in the Simplex Equiangular Tight Frame (ETF)
regime `2 ≤ K ≤ d + 1` and unconditional self-duality (`arXiv:2310.05351v1`, Section 3.2,
Appendix C.4, and Appendix C.7):

1. **Simplex ETF characterization (`IsSimplexETF`)**: existence for all `2 ≤ K ≤ d + 1`
   (`exists_simplexETF`), sharp upper bounds `rhoOneVsRest W ≤ K / (K - 1)` and
   `rhoOneVsOne W ≤ √(2 * K / (K - 1))`, and equivalence `IsSoftmaxCode W ↔ IsSimplexETF W` and
   `IsTammesCode W ↔ IsSimplexETF W`.
2. **Matrix factorizations (`simplexETF_matrix_factorization`)**: partial-isometry factorization
   `WMat = √(K / (K - 1)) • P * J` (`Pᵀ * P = J`) for all `2 ≤ K ≤ d + 1`, orthonormal-column
   factorization (`Pᵀ * P = 1`) for `K ≤ d`, orthonormal-row factorization (`P * Pᵀ = 1`) for
   `K = d + 1`, and rank counterexample `simplexETF_orthonormal_cols_counterexample` for
   `d = 2, K = 3`.
3. **Rattler absence, Tammes equivalence, and self-duality**: rattler-free property and
   `IsSoftmaxCode W ↔ IsTammesCode W` for `d = 2` or `K ≤ d + 1`, yielding unconditional
   self-duality (`nc3_self_duality_of_two_or_le_succ`, `nc3_gnc3Metric_eq_zero_of_two_or_le_succ`).

## Main declarations

* `Papers.arxiv_2310_05351.IsSimplexETF`,
  `Papers.arxiv_2310_05351.isSimplexETF_iff_inner`,
  `Papers.arxiv_2310_05351.exists_simplexETF`.
* `Papers.arxiv_2310_05351.sum_oneVsRestDist_sq_le`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_le_div`,
  `Papers.arxiv_2310_05351.oneVsRestDist_eq_div_of_isSimplexETF`,
  `Papers.arxiv_2310_05351.rhoOneVsRest_eq_div_iff_isSimplexETF`,
  `Papers.arxiv_2310_05351.rhoOneVsOne_le_sqrt_div`,
  `Papers.arxiv_2310_05351.rhoOneVsOne_eq_sqrt_div_iff_isSimplexETF`.
* `Papers.arxiv_2310_05351.softmaxCode_iff_isSimplexETF`,
  `Papers.arxiv_2310_05351.tammesCode_iff_isSimplexETF`.
* `Papers.arxiv_2310_05351.simplexETF_matrix_factorization`,
  `Papers.arxiv_2310_05351.simplexETF_orthonormal_cols_counterexample`.
* `Papers.arxiv_2310_05351.no_softmaxRattler_of_two_or_le_succ`,
  `Papers.arxiv_2310_05351.tammes_iff_softmax_of_two_or_le_succ`,
  `Papers.arxiv_2310_05351.no_tammesRattler_of_two_or_le_succ`,
  `Papers.arxiv_2310_05351.nc3_self_duality_of_two_or_le_succ`,
  `Papers.arxiv_2310_05351.nc3_gnc3Metric_eq_zero_of_two_or_le_succ`.

## Source correspondence

* Section 3.2 & Appendix C.4 (, bullet 2): `IsSimplexETF`,
  `exists_simplexETF`, `softmaxCode_iff_isSimplexETF`, `simplexETF_matrix_factorization`.
* Section 3.2 & Appendix C.7:
  `no_softmaxRattler_of_two_or_le_succ`, `tammes_iff_softmax_of_two_or_le_succ`,
  `nc3_self_duality_of_two_or_le_succ`, `nc3_gnc3Metric_eq_zero_of_two_or_le_succ`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2310_05351

/-- Predicate asserting that `W : OB d K` forms a Simplex Equiangular Tight Frame (ETF):
zero-sum unit vectors with constant pairwise inner product `-((K - 1 : ℕ) : ℝ)⁻¹`. -/
def IsSimplexETF {d K : ℕ} (W : OB d K) : Prop :=
  (∑ k : Fin K, (W k : EuclideanSpace ℝ (Fin d)) = 0) ∧ (∀ k j : Fin K, k ≠ j →
    ⟪(W k : EuclideanSpace ℝ (Fin d)), (W j : EuclideanSpace ℝ (Fin d))⟫ = -((K - 1 : ℕ) : ℝ)⁻¹)

/-- Definitional unfolding of `IsSimplexETF`. -/
theorem isSimplexETF_def {d K : ℕ} (W : OB d K) :
    IsSimplexETF W ↔ (∑ k : Fin K, (W k : EuclideanSpace ℝ (Fin d)) = 0) ∧
      (∀ k j : Fin K, k ≠ j → ⟪(W k : EuclideanSpace ℝ (Fin d)),
        (W j : EuclideanSpace ℝ (Fin d))⟫ = -((K - 1 : ℕ) : ℝ)⁻¹) := Iff.rfl

/-- Characterization of `IsSimplexETF`. -/
@[simp, grind =]
theorem isSimplexETF_iff {d K : ℕ} {W : OB d K} :
    IsSimplexETF W ↔ (∑ k : Fin K, (W k : EuclideanSpace ℝ (Fin d)) = 0) ∧
      (∀ k j : Fin K, k ≠ j → ⟪(W k : EuclideanSpace ℝ (Fin d)),
        (W j : EuclideanSpace ℝ (Fin d))⟫ = -((K - 1 : ℕ) : ℝ)⁻¹) := Iff.rfl
private abbrev obV {d K : ℕ} (W : OB d K) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (W k : EuclideanSpace ℝ (Fin d))
private lemma sum_erase_const {K : ℕ} (k : Fin K) (c : ℝ) :
    ∑ _j ∈ Finset.univ.erase k, c = ((K - 1 : ℕ) : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- When `2 ≤ K`, equal off-diagonal inner products `-((K - 1 : ℕ) : ℝ)⁻¹` automatically imply
zero column sum, so they characterize `IsSimplexETF W`. -/
theorem isSimplexETF_iff_inner {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    IsSimplexETF W ↔ ∀ k j : Fin K, k ≠ j →
      ⟪(W k : EuclideanSpace ℝ (Fin d)), (W j : EuclideanSpace ℝ (Fin d))⟫ =
        -((K - 1 : ℕ) : ℝ)⁻¹ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hKm1 : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ‖∑ k : Fin K, obV W k‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hrow : ∀ k : Fin K, ⟪obV W k, ∑ j : Fin K, obV W j⟫ = 0 := fun k ↦ by
      rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪obV W k, obV W j⟫)
        (Finset.mem_univ k), ob_inner_self_eq_one W k]
      have hoff : ∑ j ∈ Finset.univ.erase k, ⟪obV W k, obV W j⟫ = -1 := by
        rw [Finset.sum_congr rfl fun j hj ↦ h k j (Finset.mem_erase.1 hj).1.symm,
          sum_erase_const, mul_neg, mul_inv_cancel₀ hKm1]
      linarith
    simp [hrow]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- Every Simplex ETF configuration with `2 ≤ K` has pairwise distinct columns. -/
theorem injective_of_isSimplexETF {d K : ℕ} (_hK : 2 ≤ K) {W : OB d K}
    (hETF : IsSimplexETF W) : Function.Injective W := fun k j hkj ↦ by_contra fun hne ↦ by
  have h1 : ⟪obV W k, obV W j⟫ = 1 := (by rw [obV, hkj, ob_inner_self_eq_one])
  linarith [hETF.2 k j hne,
    (inv_nonneg.2 (Nat.cast_nonneg (K - 1)) : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ)⁻¹)]

private lemma coe_sub_one_pos {K : ℕ} (hK : 2 ≤ K) : (0 : ℝ) < (K : ℝ) - 1 :=
  (by have h2K : (2 : ℝ) ≤ K := (by exact_mod_cast hK); linarith)
private lemma natCast_sub_one {K : ℕ} (hK : 1 ≤ K) : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 :=
  (by rw [Nat.cast_sub hK, Nat.cast_one])
private lemma inner_self_sub_le_norm {d K : ℕ} (W : OB d K) (k : Fin K)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪obV W k, obV W k - v⟫ ≤ ‖obV W k - v‖ :=
  (by simpa [ob_norm_eq_one W k, one_mul] using real_inner_le_norm (obV W k) (obV W k - v))
private lemma one_sub_cos_two_mul_sq (θ : ℝ) : 1 - Real.cos (2 * θ) = 2 * |Real.sin θ| ^ 2 :=
  (by have h1 := Real.cos_two_mul' θ; have h2 := Real.cos_sq_add_sin_sq θ; rw [sq_abs]; linarith)
private lemma erase_sum_neg_of_sum_zero {d K : ℕ} {W : OB d K}
    (hsum : ∑ j : Fin K, obV W j = 0) (k : Fin K) : ∑ j ∈ Finset.univ.erase k, obV W j = -obV W k :=
  eq_neg_of_add_eq_zero_right
    (hsum ▸ Finset.add_sum_erase Finset.univ (fun j ↦ obV W j) (Finset.mem_univ k))
private lemma erase_sum_eq_one {K : ℕ} (w : Fin K → ℝ) (k : Fin K)
    (hwk : w k = 0) (hw_sum : ∑ j : Fin K, w j = 1) : ∑ j ∈ Finset.univ.erase k, w j = 1 :=
  (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_add] at hw_sum; exact hw_sum)
private lemma inf'_eq_const_of_forall {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x = c) : s.inf' hs f = c :=
  le_antisymm (by obtain ⟨x₀, hx₀⟩ := hs; exact (Finset.inf'_le f hx₀).trans_eq (h x₀ hx₀))
    (Finset.le_inf' hs _ fun x hx ↦ (h x hx).ge)
private lemma sub_sum_otherWeights_eq {d K : ℕ} (W : OB d K) (k : Fin K)
    (w : Fin K → ℝ) (hwk : w k = 0) (hw_sum : ∑ j : Fin K, w j = 1) :
    obV W k - ∑ j : Fin K, w j • obV W j =
      ∑ j ∈ Finset.univ.erase k, w j • (obV W k - obV W j) := by
  have hvec : ∑ j : Fin K, w j • obV W j = ∑ j ∈ Finset.univ.erase k, w j • obV W j :=
    (by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_smul, zero_add])
  have hwk_eq : obV W k = ∑ j ∈ Finset.univ.erase k, w j • obV W k :=
    (by rw [← Finset.sum_smul, erase_sum_eq_one w k hwk hw_sum, one_smul])
  rw [hvec]; conv_lhs => lhs; rw [hwk_eq]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
/-! ### 3. Simplex ETF Regime `2 ≤ K ≤ d + 1` & Matrix Factorizations -/
private noncomputable def padEuclidean {m d : ℕ} (_hmd : m ≤ d)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if h : i.1 < m then x ⟨i.1, h⟩ else 0
private lemma padEuclidean_sum {ι : Type*} (s : Finset ι) {m d : ℕ} (hmd : m ≤ d)
    (f : ι → EuclideanSpace ℝ (Fin m)) :
    padEuclidean hmd (∑ k ∈ s, f k) = ∑ k ∈ s, padEuclidean hmd (f k) := by
  ext i; simp only [padEuclidean, WithLp.ofLp_sum, Finset.sum_apply]; split_ifs <;> simp
private lemma inner_padEuclidean {m d : ℕ} (hmd : m ≤ d) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪padEuclidean hmd x, padEuclidean hmd y⟫ = ⟪x, y⟫ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = m + k := ⟨d - m, by omega⟩
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  simp only [padEuclidean, RCLike.inner_apply, conj_trivial]
  have h1 : ∑ i : Fin m, (if h : (i.castAdd k).1 < m then y ⟨(i.castAdd k).1, h⟩ else 0) *
      (if h : (i.castAdd k).1 < m then x ⟨(i.castAdd k).1, h⟩ else 0) =
      ∑ i : Fin m, y i * x i := Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have h2 : ∑ i : Fin k, (if h : (i.natAdd m).1 < m then y ⟨(i.natAdd m).1, h⟩ else 0) *
      (if h : (i.natAdd m).1 < m then x ⟨(i.natAdd m).1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ ((i.natAdd m).1 < m) := (by simp)
      dsimp only; rw [dite_eq_right hnot, zero_mul]
  rw [h1, h2, add_zero]
private lemma norm_padEuclidean {m d : ℕ} (hmd : m ≤ d) (x : EuclideanSpace ℝ (Fin m)) :
    ‖padEuclidean hmd x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_padEuclidean])

/-- Existence of a Simplex ETF in `OB d K` whenever `2 ≤ K` and `K ≤ d + 1`. -/
theorem exists_simplexETF {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d + 1) :
    ∃ W : OB d K, IsSimplexETF W := by
  let E_K := EuclideanSpace ℝ (Fin K)
  let ones : E_K := ∑ j : Fin K, EuclideanSpace.single j (1 : ℝ)
  have hones_coord : ∀ j : Fin K, ones j = 1 := fun j ↦
    (by dsimp only [ones]; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp)
  have hones_ne : ones ≠ 0 := fun h ↦
    (by simpa [hones_coord ⟨0, by omega⟩] using congrArg (fun x : E_K ↦ x ⟨0, by omega⟩) h)
  let V : Submodule ℝ E_K := (ℝ ∙ ones)ᗮ
  obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩; have hmd : m ≤ d := (by omega)
  have hfin_fact : Fact (Module.finrank ℝ E_K = m + 1) := ⟨by rw [finrank_euclideanSpace_fin, hm]⟩
  have hfin_V : Module.finrank ℝ V = m := Submodule.finrank_orthogonal_span_singleton hones_ne
  let b : OrthonormalBasis (Fin m) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hfin_V)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega); have hKm1_pos := coe_sub_one_pos hK
  have hones_inner_single : ∀ j : Fin K, ⟪ones, EuclideanSpace.single j (1 : ℝ)⟫ = 1 := fun j ↦
    (by rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul, hones_coord j])
  have hones_inner_self : ⟪ones, ones⟫ = (K : ℝ) := (by rw [PiLp.inner_apply]; simp [hones_coord])
  let v : Fin K → E_K := fun j ↦ EuclideanSpace.single j (1 : ℝ) - ((K : ℝ)⁻¹) • ones
  have hv_mem : ∀ j : Fin K, v j ∈ V := fun j ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; dsimp only [v]
    rw [inner_sub_right, real_inner_smul_right, hones_inner_single j, hones_inner_self,
      inv_mul_cancel₀ hK_pos.ne', sub_self]
  have hv_inner : ∀ k j : Fin K, ⟪v k, v j⟫ = (if k = j then 1 else 0) - (K : ℝ)⁻¹ := fun k j ↦ by
    dsimp only [v]; rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      show ⟪EuclideanSpace.single k (1 : ℝ), ones⟫ = 1 by
        rw [real_inner_comm]; exact hones_inner_single k,
      hones_inner_single j, hones_inner_self,
      show ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if k = j then (1 : ℝ) else 0 by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]]
    by_cases hkj : k = j <;> simp [hkj] <;> field_simp [hK_pos.ne'] <;> ring
  have hv_sum : ∑ k : Fin K, v k = 0 := (by
    dsimp only [v]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne',
      one_smul, sub_self])
  let scale : ℝ := Real.sqrt ((K : ℝ) / ((K : ℝ) - 1))
  have hscale_sq : scale ^ 2 = (K : ℝ) / ((K : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg hK_pos.le hKm1_pos.le)
  let u : Fin K → V := fun k ↦ scale • ⟨v k, hv_mem k⟩
  have hu_inner : ∀ k j : Fin K, ⟪u k, u j⟫ = if k = j then 1 else -((K - 1 : ℕ) : ℝ)⁻¹ :=
    fun k j ↦ by
      dsimp only [u]; rw [real_inner_smul_left, real_inner_smul_right]
      change scale * (scale * ⟪v k, v j⟫) = _; rw [hv_inner k j]; split_ifs
      · rw [show scale * (scale * (1 - (K : ℝ)⁻¹)) = scale ^ 2 * (1 - (K : ℝ)⁻¹) by ring, hscale_sq]
        field_simp [hK_pos.ne', hKm1_pos.ne']
      · rw [natCast_sub_one (by omega),
          show scale * (scale * (0 - (K : ℝ)⁻¹)) = -(scale ^ 2 * (K : ℝ)⁻¹) by ring, hscale_sq]
        field_simp [hK_pos.ne', hKm1_pos.ne']
  have hu_sum : ∑ k : Fin K, u k = 0 :=
    (by dsimp only [u]; rw [← Finset.smul_sum]; ext; simp [hv_sum])
  let wVec : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦ padEuclidean hmd (b.repr (u k))
  have hw_norm : ∀ k : Fin K, wVec k ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_padEuclidean, b.repr.norm_map]; have hsq : ‖u k‖ ^ 2 = 1 :=
      (by rw [← real_inner_self_eq_norm_sq, hu_inner k k, ite_eq_left rfl])
    nlinarith [norm_nonneg (u k)]
  refine ⟨fun k ↦ ⟨wVec k, hw_norm k⟩, ⟨?_, ?_⟩⟩
  · change ∑ k : Fin K, wVec k = 0
    dsimp only [wVec]; rw [← padEuclidean_sum, ← map_sum, hu_sum, map_zero]
    ext i; simp [padEuclidean]
  · intro k j hkj; change ⟪wVec k, wVec j⟫ = -((K - 1 : ℕ) : ℝ)⁻¹
    dsimp only [wVec]; rw [inner_padEuclidean, b.repr.inner_map_map, hu_inner k j, ite_eq_right hkj]
private lemma uniformOtherWeights_mem {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    ((K : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase k, obV W j ∈ otherWeightsHull W k := by
  have hKm1_pos := coe_sub_one_pos hK; rw [mem_otherWeightsHull_iff]
  refine ⟨fun j ↦ if j = k then 0 else ((K : ℝ) - 1)⁻¹, fun j ↦ ?_, by simp, ?_, ?_⟩
  · dsimp only; split_ifs <;> [exact le_rfl; exact inv_nonneg.2 hKm1_pos.le]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl, zero_add,
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.1 hj).1,
      sum_erase_const, natCast_sub_one (by omega), mul_inv_cancel₀ hKm1_pos.ne']
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [ite_true, zero_smul, zero_add, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.1 hj).1]
private lemma isSimplexETF_of_inner_le_of_sum_zero {d K : ℕ} (hK : 2 ≤ K) {W : OB d K}
    (hS : ∑ k : Fin K, obV W k = 0)
    (hle : ∀ k : Fin K, ∀ m ∈ Finset.univ.erase k, ⟪obV W k, obV W m⟫ ≤ -((K - 1 : ℕ) : ℝ)⁻¹) :
    IsSimplexETF W := by
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  refine ⟨hS, fun k j hkj ↦ ?_⟩
  have hsum_eq_er : ∀ m ∈ Finset.univ.erase k, ⟪obV W k, obV W m⟫ = -((K - 1 : ℕ) : ℝ)⁻¹ := by
    rw [← Finset.sum_eq_sum_iff_of_le (hle k), ← inner_sum, erase_sum_neg_of_sum_zero hS k,
      inner_neg_right, ob_inner_self_eq_one W k, sum_erase_const, mul_neg, hKm1_eq,
      mul_inv_cancel₀ hKm1_pos.ne']
  exact hsum_eq_er j (Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩)

/-- Sum-of-squares upper bound for `oneVsRestDist W k` (`2 ≤ K`):
`∑ k, oneVsRestDist W k ^ 2 ≤ K * (K / (K - 1))^2 - K * ‖∑ k, W k‖^2 / (K - 1)^2`. -/
theorem sum_oneVsRestDist_sq_le {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    ∑ k : Fin K, oneVsRestDist W k ^ 2 ≤ K * ((K : ℝ) / (K - 1 : ℝ)) ^ 2 -
        K * ‖∑ k : Fin K, (W k : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (K - 1 : ℝ) ^ 2 := by
  let S : EuclideanSpace ℝ (Fin d) := ∑ k : Fin K, obV W k; have hKm1_pos := coe_sub_one_pos hK
  let y : Fin K → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ ((K : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase k, obV W j
  have hdiff_eq : ∀ k : Fin K, obV W k - y k =
      ((K : ℝ) / ((K : ℝ) - 1)) • obV W k - ((K : ℝ) - 1)⁻¹ • S := fun k ↦ by
    have hsum_er : ∑ j ∈ Finset.univ.erase k, obV W j = S - obV W k :=
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j ↦ obV W j) (Finset.mem_univ k))
    dsimp only [y]; rw [hsum_er, smul_sub]
    have hcoeff : (1 : ℝ) + ((K : ℝ) - 1)⁻¹ = (K : ℝ) / ((K : ℝ) - 1) :=
      (by field_simp [hKm1_pos.ne']; ring)
    rw [← hcoeff, add_smul, one_smul]; abel
  have hnorm_sq : ∀ k : Fin K, ‖obV W k - y k‖ ^ 2 = ((K : ℝ) / ((K : ℝ) - 1)) ^ 2 -
      2 * K / ((K : ℝ) - 1) ^ 2 * ⟪obV W k, S⟫ + ‖S‖ ^ 2 / ((K : ℝ) - 1) ^ 2 := fun k ↦ by
    rw [hdiff_eq k, norm_sub_sq_real, norm_smul, norm_smul, ob_norm_eq_one W k,
      real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg K) hKm1_pos.le),
      Real.norm_of_nonneg (inv_nonneg.2 hKm1_pos.le)]
    field_simp [hKm1_pos.ne']
  have hle_sum : ∑ k : Fin K, oneVsRestDist W k ^ 2 ≤ ∑ k : Fin K, ‖obV W k - y k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (oneVsRestDist_nonneg W k)
      (oneVsRestDist_le_norm_sub (uniformOtherWeights_mem hK W k)) 2
  have heq_sum : ∑ k : Fin K, ‖obV W k - y k‖ ^ 2 =
      K * ((K : ℝ) / (K - 1 : ℝ)) ^ 2 - K * ‖S‖ ^ 2 / (K - 1 : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hnorm_sq k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      (by rw [← sum_inner, ← real_inner_self_eq_norm_sq] : ∑ k : Fin K, ⟪obV W k, S⟫ = ‖S‖ ^ 2)]
    ring
  exact hle_sum.trans_eq heq_sum

/-- Global one-vs-rest margin upper bound for any `W : OB d K` (`2 ≤ K`):
`rhoOneVsRest W ≤ K / (K - 1)`. -/
theorem rhoOneVsRest_le_div {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W ≤ (K : ℝ) / (K - 1 : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega); have hKm1_pos := coe_sub_one_pos hK
  have hrho_sq : (K : ℝ) * rhoOneVsRest W ^ 2 ≤ K * ((K : ℝ) / (K - 1 : ℝ)) ^ 2 := by
    have h1 : (K : ℝ) * rhoOneVsRest W ^ 2 ≤ ∑ k : Fin K, oneVsRestDist W k ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀
        (rhoOneVsRest_nonneg W) (rhoOneVsRest_le W k) 2).trans_eq' (by simp)
    linarith [sum_oneVsRestDist_sq_le hK W,
      (by positivity : 0 ≤ (K : ℝ) * ‖∑ k : Fin K, obV W k‖ ^ 2 / (K - 1 : ℝ) ^ 2)]
  exact (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left hrho_sq hK_pos)
    (div_nonneg hK_pos.le hKm1_pos.le)).2

/-- Every vertex of a Simplex ETF (`2 ≤ K`) has one-vs-rest distance `K / (K - 1)`. -/
theorem oneVsRestDist_eq_div_of_isSimplexETF {d K : ℕ} (hK : 2 ≤ K) {W : OB d K}
    (hETF : IsSimplexETF W) (k : Fin K) :
    oneVsRestDist W k = (K : ℝ) / (K - 1 : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  have hupper : oneVsRestDist W k ≤ (K : ℝ) / (K - 1 : ℝ) := by
    have hsub : obV W k - ((K : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase k, obV W j =
        ((K : ℝ) / (K - 1 : ℝ)) • obV W k := by
      rw [erase_sum_neg_of_sum_zero hETF.1 k, smul_neg, sub_neg_eq_add]
      conv_lhs => lhs; rw [← one_smul ℝ (obV W k)]
      rw [← add_smul]; congr 1; field_simp [hKm1_pos.ne']; ring
    exact (oneVsRestDist_le_norm_sub (uniformOtherWeights_mem hK W k)).trans_eq (by
      rw [hsub, norm_smul, ob_norm_eq_one W k, mul_one,
        Real.norm_of_nonneg (div_nonneg hK_pos.le hKm1_pos.le)])
  have hlower : (K : ℝ) / (K - 1 : ℝ) ≤ oneVsRestDist W k := by
    rw [le_oneVsRestDist_iff hK]; intro y hy
    obtain ⟨w, _, hwk, hw_sum, rfl⟩ := (mem_otherWeightsHull_iff W k).1 hy
    have hinner_eq : ⟪obV W k, obV W k - ∑ j : Fin K, w j • obV W j⟫ = (K : ℝ) / (K - 1 : ℝ) := by
      rw [sub_sum_otherWeights_eq W k w hwk hw_sum, inner_sum]
      have hterm : ∀ j ∈ Finset.univ.erase k,
          ⟪obV W k, w j • (obV W k - obV W j)⟫ = w j * ((K : ℝ) / (K - 1 : ℝ)) := fun j hj ↦ by
        rw [real_inner_smul_right, inner_sub_right, ob_inner_self_eq_one W k,
          hETF.2 k j (Finset.mem_erase.1 hj).1.symm, hKm1_eq]
        congr 1; field_simp [hKm1_pos.ne']; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, erase_sum_eq_one w k hwk hw_sum, one_mul]
    exact hinner_eq ▸ inner_self_sub_le_norm W k _
  exact le_antisymm hupper hlower

/-- Characterization of `rhoOneVsRest W = K / (K - 1)` for `2 ≤ K`: equality holds if and only
if `W` is a Simplex ETF. -/
theorem rhoOneVsRest_eq_div_iff_isSimplexETF {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W = (K : ℝ) / (K - 1 : ℝ) ↔ IsSimplexETF W := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  refine ⟨fun hrho ↦ ?_, fun hETF ↦ by
    rw [rhoOneVsRest_eq_inf' hK]
    exact inf'_eq_const_of_forall ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦
      oneVsRestDist_eq_div_of_isSimplexETF hK hETF k⟩
  have hsum_sq := sum_oneVsRestDist_sq_le hK W
  have hdist_ge : ∀ k : Fin K, ((K : ℝ) / (K - 1 : ℝ)) ^ 2 ≤ oneVsRestDist W k ^ 2 := fun k ↦
    pow_le_pow_left₀ (div_nonneg hK_pos.le hKm1_pos.le) (hrho ▸ rhoOneVsRest_le W k) 2
  have hsum_ge : K * ((K : ℝ) / (K - 1 : ℝ)) ^ 2 ≤ ∑ k : Fin K, oneVsRestDist W k ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ hdist_ge k).trans_eq' (by simp)
  have hS_norm : ‖∑ k : Fin K, obV W k‖ = 0 := by
    have hdiv : (K : ℝ) * ‖∑ k : Fin K, obV W k‖ ^ 2 / (K - 1 : ℝ) ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff] at hdiv
    exact (hdiv.resolve_right hKm1_pos.ne').resolve_left hK_pos.ne'
  have hS_zero : ∑ k : Fin K, obV W k = 0 := norm_eq_zero.1 hS_norm
  refine isSimplexETF_of_inner_le_of_sum_zero hK hS_zero fun k m hm ↦ ?_
  have hdist_eq : oneVsRestDist W k = (K : ℝ) / (K - 1 : ℝ) := by
    have h2 : oneVsRestDist W k ^ 2 ≤ ((K : ℝ) / (K - 1 : ℝ)) ^ 2 := by
      by_contra hlt; push Not at hlt
      have hstrict := Finset.sum_lt_sum (fun n _ ↦ hdist_ge n) ⟨k, Finset.mem_univ k, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
      rw [hS_norm] at hsum_sq; norm_num at hsum_sq; linarith
    exact le_antisymm ((abs_le_of_sq_le_sq' h2 (div_nonneg hK_pos.le hKm1_pos.le)).2)
      (hrho ▸ rhoOneVsRest_le W k)
  let c : ℝ := ((K - 1 : ℕ) : ℝ)⁻¹; let y : EuclideanSpace ℝ (Fin d) := -c • obV W k
  have hy_mem : y ∈ otherWeightsHull W k := by
    have hy_eq : ((K : ℝ) - 1)⁻¹ • ∑ n ∈ Finset.univ.erase k, obV W n = y := by
      rw [erase_sum_neg_of_sum_zero hS_zero k, smul_neg]; dsimp only [y, c]; rw [hKm1_eq, neg_smul]
    exact hy_eq ▸ uniformOtherWeights_mem hK W k
  have hsub1 : obV W k - y = ((K : ℝ) / (K - 1 : ℝ)) • obV W k := by
    dsimp only [y, c]; rw [neg_smul, sub_neg_eq_add, hKm1_eq]
    conv_lhs => lhs; rw [← one_smul ℝ (obV W k)]
    rw [← add_smul]; congr 1; field_simp [hKm1_pos.ne']; ring
  have hnorm_y : ‖obV W k - y‖ = oneVsRestDist W k := (by
    rw [hsub1, norm_smul, ob_norm_eq_one W k, mul_one,
      Real.norm_of_nonneg (div_nonneg hK_pos.le hKm1_pos.le), hdist_eq])
  have hvar := inner_sub_projOtherWeights_nonpos hK W k (W m) (subset_convexHull ℝ _ ⟨m, hm, rfl⟩)
  rw [← eq_projOtherWeights_of_mem_of_norm_eq hK W k hy_mem hnorm_y, hsub1,
    show obV W m - y = obV W m + c • obV W k by dsimp only [y]; rw [neg_smul, sub_neg_eq_add],
    real_inner_smul_left, inner_add_right, real_inner_smul_right,
    ob_inner_self_eq_one W k, mul_one] at hvar
  linarith [nonpos_of_mul_nonpos_right hvar (div_pos hK_pos hKm1_pos)]

/-- Global one-vs-one margin upper bound for any `W : OB d K` (`2 ≤ K`):
`rhoOneVsOne W ≤ √(2 * K / (K - 1))`. -/
theorem rhoOneVsOne_le_sqrt_div {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsOne W ≤ Real.sqrt (2 * K / (K - 1 : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega); have hKm1_pos := coe_sub_one_pos hK
  have hpair : ∀ k : Fin K, ∀ j ∈ Finset.univ.erase k,
      ⟪obV W k, obV W j⟫ ≤ 1 - rhoOneVsOne W ^ 2 / 2 := fun k j hj ↦ by
    have hsq : rhoOneVsOne W ^ 2 ≤ ‖obV W k - obV W j‖ ^ 2 := pow_le_pow_left₀
      (rhoOneVsOne_nonneg hK W) (rhoOneVsOne_le hK W (Finset.mem_erase.1 hj).1.symm) 2
    rw [norm_sub_sq_real, ob_norm_eq_one W k, ob_norm_eq_one W j] at hsq; linarith
  have hS_sq : 0 ≤ ‖∑ k : Fin K, obV W k‖ ^ 2 := sq_nonneg _
  have hS_upper : ‖∑ k : Fin K, obV W k‖ ^ 2 ≤
      K + (K : ℝ) * ((K : ℝ) - 1) * (1 - rhoOneVsOne W ^ 2 / 2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; have hrow : ∀ k : Fin K,
        ⟪obV W k, ∑ j : Fin K, obV W j⟫ ≤ 1 + ((K : ℝ) - 1) * (1 - rhoOneVsOne W ^ 2 / 2) :=
      fun k ↦ by
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪obV W k, obV W j⟫)
          (Finset.mem_univ k), ob_inner_self_eq_one W k]
        linarith [(Finset.sum_le_sum (hpair k)).trans_eq
          (by rw [sum_erase_const, natCast_sub_one (by omega)])]
    exact (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrow k).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hrho_sq : rhoOneVsOne W ^ 2 ≤ 2 * K / (K - 1 : ℝ) := by
    have h1 : (K : ℝ) * ((K : ℝ) - 1) * (rhoOneVsOne W ^ 2 / 2) ≤ (K : ℝ) ^ 2 := (by linarith)
    have hrhs : (K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) / ((K : ℝ) - 1)) = (K : ℝ) ^ 2 :=
      (by field_simp [hKm1_pos.ne'])
    have h3 : rhoOneVsOne W ^ 2 / 2 ≤ (K : ℝ) / ((K : ℝ) - 1) :=
      le_of_mul_le_mul_left (by linarith) (mul_pos hK_pos hKm1_pos)
    rw [show 2 * (K : ℝ) / ((K : ℝ) - 1) = 2 * ((K : ℝ) / ((K : ℝ) - 1)) by ring]; linarith
  exact Real.le_sqrt_of_sq_le hrho_sq

/-- Characterization of `rhoOneVsOne W = √(2 * K / (K - 1))` for `2 ≤ K`: equality holds if
and only if `W` is a Simplex ETF. -/
theorem rhoOneVsOne_eq_sqrt_div_iff_isSimplexETF {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsOne W = Real.sqrt (2 * K / (K - 1 : ℝ)) ↔ IsSimplexETF W := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  refine ⟨fun hrho ↦ ?_, fun hETF ↦ ?_⟩
  · have hrho_sq : rhoOneVsOne W ^ 2 = 2 * K / (K - 1 : ℝ) :=
      (by rw [hrho, Real.sq_sqrt (div_nonneg (by positivity) hKm1_pos.le)])
    have hpair_le : ∀ k : Fin K, ∀ j ∈ Finset.univ.erase k,
        ⟪obV W k, obV W j⟫ ≤ -((K - 1 : ℕ) : ℝ)⁻¹ := fun k j hj ↦ by
      have hsq : rhoOneVsOne W ^ 2 ≤ ‖obV W k - obV W j‖ ^ 2 := pow_le_pow_left₀
        (rhoOneVsOne_nonneg hK W) (rhoOneVsOne_le hK W (Finset.mem_erase.1 hj).1.symm) 2
      rw [norm_sub_sq_real, ob_norm_eq_one W k, ob_norm_eq_one W j, hrho_sq] at hsq; rw [hKm1_eq]
      have hval : 1 - (2 * (K : ℝ) / ((K : ℝ) - 1)) / 2 = -((K : ℝ) - 1)⁻¹ :=
        (by field_simp [hKm1_pos.ne']; ring)
      linarith
    have hS_sq_eq : ‖∑ k : Fin K, obV W k‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _); rw [← real_inner_self_eq_norm_sq, sum_inner]
      have h1 : ∑ k : Fin K, ⟪obV W k, ∑ j : Fin K, obV W j⟫ =
          ∑ k : Fin K, (1 + ∑ j ∈ Finset.univ.erase k, ⟪obV W k, obV W j⟫) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [inner_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ ⟪obV W k, obV W j⟫)
            (Finset.mem_univ k), ob_inner_self_eq_one W k]
      have h2 : ∑ k : Fin K, (1 + ∑ j ∈ Finset.univ.erase k, ⟪obV W k, obV W j⟫) ≤
          ∑ _k : Fin K, (1 + ((K : ℝ) - 1) * (-((K - 1 : ℕ) : ℝ)⁻¹)) :=
        Finset.sum_le_sum fun k _ ↦ by
          have hoff : ∑ j ∈ Finset.univ.erase k, ⟪obV W k, obV W j⟫ ≤
              ((K : ℝ) - 1) * (-((K - 1 : ℕ) : ℝ)⁻¹) :=
            (Finset.sum_le_sum (hpair_le k)).trans_eq (by rw [sum_erase_const, hKm1_eq])
          linarith
      have h3 : ∑ _k : Fin K, (1 + ((K : ℝ) - 1) * (-((K - 1 : ℕ) : ℝ)⁻¹)) = 0 := (by
        rw [hKm1_eq, mul_neg, mul_inv_cancel₀ hKm1_pos.ne', add_neg_cancel,
          Finset.sum_const, smul_zero])
      exact h1.trans_le (h2.trans_eq h3)
    exact isSimplexETF_of_inner_le_of_sum_zero hK
      (norm_eq_zero.1 (sq_eq_zero_iff.1 hS_sq_eq)) hpair_le
  · have hpair_dist : ∀ k j : Fin K, k ≠ j →
        ‖obV W k - obV W j‖ = Real.sqrt (2 * K / (K - 1 : ℝ)) := fun k j hkj ↦ by
      have hsq : ‖obV W k - obV W j‖ ^ 2 = 2 * K / (K - 1 : ℝ) := by
        rw [norm_sub_sq_real, ob_norm_eq_one W k, ob_norm_eq_one W j, hETF.2 k j hkj, hKm1_eq]
        field_simp [hKm1_pos.ne']; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
        (hsq.trans (Real.sq_sqrt (div_nonneg (by positivity) hKm1_pos.le)).symm)
    rw [rhoOneVsOne_eq_inf' hK]
    refine inf'_eq_const_of_forall ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k _ ↦ ?_
    rw [oneVsOneDist_eq_inf' hK]; exact inf'_eq_const_of_forall (erase_fin_nonempty hK k) fun j hj ↦
      hpair_dist k j (Finset.mem_erase.1 hj).1.symm

/-- Characterization of Softmax Codes when `2 ≤ K ≤ d + 1`: `W : OB d K` is a Softmax Code if
and only if `W` forms a Simplex ETF. -/
theorem softmaxCode_iff_isSimplexETF {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d + 1) (W : OB d K) :
    IsSoftmaxCode W ↔ IsSimplexETF W := by
  obtain ⟨W₀, hW₀⟩ := exists_simplexETF hK hKd
  have hrho₀ := (rhoOneVsRest_eq_div_iff_isSimplexETF hK W₀).2 hW₀
  rw [← rhoOneVsRest_eq_div_iff_isSimplexETF hK W]
  exact ⟨fun hSC ↦ le_antisymm (rhoOneVsRest_le_div hK W) (hrho₀ ▸ hSC W₀),
    fun hrho W' ↦ (rhoOneVsRest_le_div hK W').trans_eq hrho.symm⟩

/-- Characterization of Tammes Codes when `2 ≤ K ≤ d + 1`: `W : OB d K` is a Tammes Code if and
only if `W` forms a Simplex ETF. -/
theorem tammesCode_iff_isSimplexETF {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d + 1) (W : OB d K) :
    IsTammesCode W ↔ IsSimplexETF W := by
  obtain ⟨W₀, hW₀⟩ := exists_simplexETF hK hKd
  have hrho₀ := (rhoOneVsOne_eq_sqrt_div_iff_isSimplexETF hK W₀).2 hW₀
  rw [← rhoOneVsOne_eq_sqrt_div_iff_isSimplexETF hK W]
  exact ⟨fun hTC ↦ le_antisymm (rhoOneVsOne_le_sqrt_div hK W) (hrho₀ ▸ hTC W₀),
    fun hrho W' ↦ (rhoOneVsOne_le_sqrt_div hK W').trans_eq hrho.symm⟩
private lemma sqrt_div_mul_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le),
    show (a / b) * (b / a) = 1 by field_simp [ha.ne', hb.ne'], Real.sqrt_one]
private lemma mul_center_proj_eq {d K : ℕ} (Kpos : (0 : ℝ) < K)
    (M : Matrix (Fin d) (Fin K) ℝ) (r : Fin d → ℝ)
    (hsum : ∀ i, ∑ j : Fin K, M i j = (K : ℝ) * r i) :
    M * (1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))) = Matrix.of fun i k ↦ M i k - r i := by
  ext i k; rw [Matrix.mul_apply]; have h1 : ∑ j : Fin K, M i j *
      ((1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) : Matrix (Fin K) (Fin K) ℝ) j k) =
      ∑ j : Fin K, (M i j * (if j = k then (1 : ℝ) else 0) - M i j * (K : ℝ)⁻¹) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one]; ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum i]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.of_apply]
  field_simp [Kpos.ne']
private lemma simplexETF_partial_aux {d K : ℕ} (hK : 2 ≤ K) {W : OB d K} (hETF : IsSimplexETF W) :
    let WMat : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun i k ↦ obV W k i
    let J : Matrix (Fin K) (Fin K) ℝ := 1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    let P : Matrix (Fin d) (Fin K) ℝ := Real.sqrt (((K : ℝ) - 1) / K) • WMat
    Pᵀ * P = J ∧ WMat = Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J := by
  intro WMat J P; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  have hgram : WMatᵀ * WMat = ((K : ℝ) / (K - 1 : ℝ)) • J := by
    ext k j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      show ∑ i : Fin d, WMatᵀ k i * WMat i j = ⟪obV W k, obV W j⟫ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [WMat, mul_comm]]
    by_cases hkj : k = j
    · subst hkj; rw [ob_inner_self_eq_one W k]; simp [J]; field_simp [hK_pos.ne', hKm1_pos.ne']
    · rw [hETF.2 k j hkj, hKm1_eq]; simp [J, Matrix.one_apply_ne hkj]
      field_simp [hK_pos.ne', hKm1_pos.ne']
  have hWJ : WMat * J = WMat := by
    rw [mul_center_proj_eq hK_pos WMat (fun _ ↦ 0) fun i ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hETF.1; simpa [WMat] using h0]
    ext i k; simp [WMat]
  have hc_sq : Real.sqrt (((K : ℝ) - 1) / K) ^ 2 = ((K : ℝ) - 1) / K :=
    Real.sq_sqrt (div_nonneg hKm1_pos.le hK_pos.le)
  refine ⟨?_, ?_⟩
  · dsimp only [P]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgram, smul_smul,
      show Real.sqrt (((K : ℝ) - 1) / K) * Real.sqrt (((K : ℝ) - 1) / K) *
        ((K : ℝ) / ((K : ℝ) - 1)) = 1 by rw [← sq, hc_sq]; field_simp [hK_pos.ne', hKm1_pos.ne'],
      one_smul]
  · dsimp only [P]; rw [smul_smul, sqrt_div_mul_inv hK_pos hKm1_pos, one_smul, hWJ]

/-- Partial-isometry matrix factorization of a Simplex ETF (`2 ≤ K`):
`WMat = √(K / (K - 1)) • P * J` with `Pᵀ * P = J`, where `J = I_K - K⁻¹ 1_K 1_Kᵀ`. -/
theorem simplexETF_matrix_factorization_partial {d K : ℕ} (hK : 2 ≤ K) {W : OB d K}
    (hETF : IsSimplexETF W) :
    let J : Matrix (Fin K) (Fin K) ℝ := 1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    ∃ P : Matrix (Fin d) (Fin K) ℝ, Pᵀ * P = J ∧
      Matrix.of (fun i k ↦ (W k : EuclideanSpace ℝ (Fin d)) i) =
        Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J :=
  ⟨_, simplexETF_partial_aux hK hETF⟩

/-- Orthonormal-column matrix factorization of a Simplex ETF when `2 ≤ K ≤ d`:
`WMat = √(K / (K - 1)) • P * J` with `Pᵀ * P = 1`. -/
theorem simplexETF_matrix_factorization_orthonormal_cols {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d)
    {W : OB d K} (hETF : IsSimplexETF W) :
    let J : Matrix (Fin K) (Fin K) ℝ := 1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    ∃ P : Matrix (Fin d) (Fin K) ℝ, Pᵀ * P = 1 ∧
      Matrix.of (fun i k ↦ (W k : EuclideanSpace ℝ (Fin d)) i) =
        Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J := by
  intro J; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  let c : ℝ := Real.sqrt (((K : ℝ) - 1) / K)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hKm1_pos hK_pos)
  have hc_sq : c ^ 2 = ((K : ℝ) - 1) / K := Real.sq_sqrt (div_nonneg hKm1_pos.le hK_pos.le)
  let u : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦ c • obV W k
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun k : Fin (K - 1) ↦ u ⟨k.1, by omega⟩)
  have hfin_U : Module.finrank ℝ U ≤ K - 1 :=
    (finrank_range_le_card (fun k : Fin (K - 1) ↦ u ⟨k.1, by omega⟩)).trans (by simp)
  have hfin_sum := Submodule.finrank_add_finrank_orthogonal U
  rw [finrank_euclideanSpace_fin] at hfin_sum
  have hfin_orth : 0 < Module.finrank ℝ Uᗮ := (by omega)
  have hnt : Nontrivial Uᗮ := Module.nontrivial_of_finrank_pos hfin_orth
  obtain ⟨⟨z₀, hz₀_mem⟩, hz₀_ne⟩ := exists_ne (0 : Uᗮ)
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.2 fun h ↦ hz₀_ne (Subtype.ext h)
  have hu_sum : ∑ k : Fin K, u k = 0 :=
    (by dsimp only [u]; rw [← Finset.smul_sum, hETF.1, smul_zero])
  have hu_mem : ∀ k : Fin K, u k ∈ U := fun k ↦ by
    rcases lt_or_ge k.1 (K - 1) with hk_lt | hk_ge
    · exact Submodule.subset_span ⟨⟨k.1, hk_lt⟩, rfl⟩
    · have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)
      rw [hu_sum] at hsplit; rw [eq_neg_of_add_eq_zero_left hsplit]
      exact U.neg_mem (U.sum_mem fun j hj ↦ Submodule.subset_span
        ⟨⟨j.1, by have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.1 hj).1; omega⟩, rfl⟩)
  have hWz₀ : ∀ k : Fin K, ⟪obV W k, z₀⟫ = 0 := fun k ↦ by
    have hz₀_orth : ⟪u k, z₀⟫ = 0 := (Submodule.mem_orthogonal U z₀).1 hz₀_mem (u k) (hu_mem k)
    dsimp only [u] at hz₀_orth; rw [real_inner_smul_left] at hz₀_orth
    exact (mul_eq_zero.1 hz₀_orth).resolve_left hc_pos.ne'
  let z : EuclideanSpace ℝ (Fin d) := (‖z₀‖⁻¹) • z₀; have hz_inner_self : ⟪z, z⟫ = 1 := (by
    rw [real_inner_self_eq_norm_sq]; dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz₀_pos.le),
      inv_mul_cancel₀ hz₀_pos.ne', one_pow])
  let a : ℝ := Real.sqrt ((K : ℝ)⁻¹); have ha_sq : a ^ 2 = (K : ℝ)⁻¹ :=
    Real.sq_sqrt (inv_nonneg.2 hK_pos.le)
  let p : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦ u k + a • z
  have hp_inner : ∀ k j : Fin K, ⟪p k, p j⟫ = if k = j then 1 else 0 := fun k j ↦ by
    change ⟪c • obV W k + a • z, c • obV W j + a • z⟫ = _
    rw [inner_add_left, inner_add_right, inner_add_right, show ⟪a • z, a • z⟫ = a ^ 2 by
        rw [real_inner_smul_left, real_inner_smul_right, hz_inner_self, mul_one, sq]]
    dsimp only [z]; simp_rw [real_inner_smul_left, real_inner_smul_right,
      hWz₀ k, (real_inner_comm (obV W j) z₀).trans (hWz₀ j), mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← sq, hc_sq, ha_sq]; split_ifs with hkj
    · subst hkj; rw [ob_inner_self_eq_one W k]; field_simp [hK_pos.ne', hKm1_pos.ne']; ring
    · rw [hETF.2 k j hkj, hKm1_eq]; field_simp [hK_pos.ne', hKm1_pos.ne']; ring
  let P : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun i k ↦ p k i; refine ⟨P, ?_, ?_⟩
  · ext k j; rw [Matrix.mul_apply, show ∑ i : Fin d, Pᵀ k i * P i j = ⟪p k, p j⟫ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [P, mul_comm],
      hp_inner k j, Matrix.one_apply]
  · have hsum_P : ∀ i, ∑ j : Fin K, P i j = (K : ℝ) * (a * z i) := fun i ↦ by
      have hu_i : ∑ j : Fin K, u j i = 0 := (by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hu_sum; simpa using h0)
      have h1 : ∑ j : Fin K, P i j = ∑ j : Fin K, (u j i + a * z i) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [P, p]
      rw [h1, Finset.sum_add_distrib, hu_i, zero_add, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [Matrix.smul_mul, mul_center_proj_eq hK_pos P (fun i ↦ a * z i) hsum_P]
    ext i k; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [show P i k - a * z i = c * obV W k i by simp [P, p, u],
      ← mul_assoc, sqrt_div_mul_inv hK_pos hKm1_pos, one_mul]

/-- Orthonormal-row matrix factorization of a Simplex ETF when `K = d + 1` (`2 ≤ K`):
`WMat = √(K / (K - 1)) • P * J` with `P * Pᵀ = 1`. -/
theorem simplexETF_matrix_factorization_orthonormal_rows {d K : ℕ} (hK : 2 ≤ K)
    (hKd : K = d + 1) {W : OB d K} (hETF : IsSimplexETF W) :
    let J : Matrix (Fin K) (Fin K) ℝ := 1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    ∃ P : Matrix (Fin d) (Fin K) ℝ, P * Pᵀ = 1 ∧
      Matrix.of (fun i k ↦ (W k : EuclideanSpace ℝ (Fin d)) i) =
        Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J := by
  subst hKd; intro J; have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let WMat : Matrix (Fin d) (Fin (d + 1)) ℝ := Matrix.of fun i k ↦ obV W k i
  let P : Matrix (Fin d) (Fin (d + 1)) ℝ :=
    Real.sqrt ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) • WMat
  obtain ⟨hPTP, hfac⟩ := simplexETF_partial_aux hK hETF
  let a : ℝ := Real.sqrt (((d + 1 : ℕ) : ℝ)⁻¹)
  have ha_sq : a ^ 2 = ((d + 1 : ℕ) : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hd1_pos.le)
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun r k : Fin (d + 1) ↦ if h : r.1 < d then P ⟨r.1, h⟩ k else a
  have hQTQ : Qᵀ * Q = 1 := by
    ext k j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin d, Qᵀ k i.castSucc * Q i.castSucc j = Pᵀ k i * P i j :=
      fun i ↦ by simp [Q, i.isLt]
    have hlast : Qᵀ k (Fin.last d) * Q (Fin.last d) j = ((d + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [Q, Matrix.transpose_apply, Matrix.of_apply,
        dite_eq_right (by simp : ¬ ((Fin.last d).1 < d))]
      rw [← sq, ha_sq]
    rw [Finset.sum_congr rfl (fun i _ ↦ hcast i), ← Matrix.mul_apply, hlast, hPTP]
    simp [Matrix.one_apply]
  have hQQT : Q * Qᵀ = 1 := _root_.mul_eq_one_comm.1 hQTQ; refine ⟨P, ?_, hfac⟩; ext i₁ i₂
  have hentry := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ ↦
    M i₁.castSucc i₂.castSucc) hQQT
  rw [Matrix.mul_apply] at hentry
  have hcongr : ∑ k : Fin (d + 1), Q i₁.castSucc k * Qᵀ k i₂.castSucc =
      ∑ k : Fin (d + 1), P i₁ k * Pᵀ k i₂ :=
    Finset.sum_congr rfl fun k _ ↦ by simp [Q, i₁.isLt, i₂.isLt]
  rw [hcongr] at hentry; rw [Matrix.mul_apply]; simpa [Matrix.one_apply] using hentry

/-- Complete matrix factorization theorem for a Simplex ETF (`2 ≤ K ≤ d + 1`):
1. For all `2 ≤ K ≤ d + 1`, there is a partial isometry `P : Matrix (Fin d) (Fin K) ℝ` with
   `Pᵀ * P = J` (`J = 1 - K⁻¹ • 1_K 1_Kᵀ`) and `WMat = √(K / (K - 1)) • P * J`.
2. When `K ≤ d`, `P` can be chosen with orthonormal columns (`Pᵀ * P = 1`).
3. When `K = d + 1`, `P` can be chosen with orthonormal rows (`P * Pᵀ = 1`). -/
theorem simplexETF_matrix_factorization {d K : ℕ} (hK : 2 ≤ K) (_hKd : K ≤ d + 1)
    {W : OB d K} (hETF : IsSimplexETF W) :
    let WMat : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun i k ↦ (W k : EuclideanSpace ℝ (Fin d)) i
    let J : Matrix (Fin K) (Fin K) ℝ := 1 - ((K : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    (∃ P : Matrix (Fin d) (Fin K) ℝ,
      Pᵀ * P = J ∧ WMat = Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J) ∧
    (K ≤ d → ∃ P : Matrix (Fin d) (Fin K) ℝ,
      Pᵀ * P = 1 ∧ WMat = Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J) ∧
    (K = d + 1 → ∃ P : Matrix (Fin d) (Fin K) ℝ,
      P * Pᵀ = 1 ∧ WMat = Real.sqrt ((K : ℝ) / (K - 1 : ℝ)) • P * J) :=
  ⟨simplexETF_matrix_factorization_partial hK hETF,
    fun hle ↦ simplexETF_matrix_factorization_orthonormal_cols hK hle hETF,
    fun heq ↦ simplexETF_matrix_factorization_orthonormal_rows hK heq hETF⟩

/-- Explicit `(d = 2, K = 3)` rank obstruction for `K = d + 1`:
no `2 × 3` real matrix `P` can have orthonormal columns (`Pᵀ * P = 1`). -/
theorem simplexETF_orthonormal_cols_counterexample :
    ¬ ∃ P : Matrix (Fin 2) (Fin 3) ℝ, Pᵀ * P = 1 := by
  rintro ⟨P, hP⟩
  have hinj : Function.Injective P.mulVecLin := fun x y hxy ↦ sub_eq_zero.1 (by
    have hsub : P.mulVec (x - y) = 0 :=
      (by change P.mulVecLin (x - y) = 0; rw [map_sub, hxy, sub_self])
    rw [← Matrix.one_mulVec (x - y), ← hP, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero])
  have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle

/-- Absence of rattlers for Softmax Codes when `2 ≤ K ≤ d + 1`. -/
theorem no_softmaxRattler_of_le_succ {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d + 1)
    {WStar : OB d K} (hSC : IsSoftmaxCode WStar) (k : Fin K) : ¬ IsSoftmaxRattler WStar k := by
  have hETF := (softmaxCode_iff_isSimplexETF hK hKd WStar).1 hSC
  rw [isSoftmaxRattler_iff, (rhoOneVsRest_eq_div_iff_isSimplexETF hK WStar).2 hETF,
    oneVsRestDist_eq_div_of_isSimplexETF hK hETF k]
  exact not_not.mpr rfl

/-- Equivalence between Softmax Codes and Tammes Codes when `2 ≤ K ≤ d + 1`. -/
theorem tammes_iff_softmax_of_le_succ {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d + 1)
    (W : OB d K) : IsSoftmaxCode W ↔ IsTammesCode W :=
  (softmaxCode_iff_isSimplexETF hK hKd W).trans (tammesCode_iff_isSimplexETF hK hKd W).symm

/-- Absence of rattlers for Tammes Codes when `2 ≤ K ≤ d + 1`. -/
theorem no_tammesRattler_of_le_succ {d K : ℕ} (hK : 2 ≤ K) (hKd : K ≤ d + 1)
    {W : OB d K} (hTC : IsTammesCode W) (k : Fin K) : ¬ IsTammesRattler W k := by
  have hETF := (tammesCode_iff_isSimplexETF hK hKd W).1 hTC
  have hKm1_pos := coe_sub_one_pos hK; have hKm1_eq := natCast_sub_one (by omega : 1 ≤ K)
  have hdist : oneVsOneDist W k = Real.sqrt (2 * K / (K - 1 : ℝ)) := by
    rw [oneVsOneDist_eq_inf' hK]
    refine inf'_eq_const_of_forall (erase_fin_nonempty hK k) fun j hj ↦ ?_
    have hsq : ‖obV W k - obV W j‖ ^ 2 = 2 * K / (K - 1 : ℝ) := by
      rw [norm_sub_sq_real, ob_norm_eq_one W k, ob_norm_eq_one W j,
        hETF.2 k j (Finset.mem_erase.1 hj).1.symm, hKm1_eq]
      field_simp [hKm1_pos.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      (hsq.trans (Real.sq_sqrt (div_nonneg (by positivity) hKm1_pos.le)).symm)
  rw [isTammesRattler_iff, (rhoOneVsOne_eq_sqrt_div_iff_isSimplexETF hK W).2 hETF, hdist]
  exact not_not.mpr rfl

/-- Absence of rattlers for Softmax Codes when `d = 2` or `K ≤ d + 1` (`2 ≤ K`). -/
theorem no_softmaxRattler_of_two_or_le_succ {d K : ℕ} (hK : 2 ≤ K)
    (hcase : d = 2 ∨ K ≤ d + 1) {WStar : OB d K} (hSC : IsSoftmaxCode WStar) (k : Fin K) :
    ¬ IsSoftmaxRattler WStar k := by
  rcases hcase with rfl | hKd
  · exact no_softmaxRattler_of_d_eq_two hK hSC k
  · exact no_softmaxRattler_of_le_succ hK hKd hSC k

/-- Equivalence between Softmax Codes and Tammes Codes when `d = 2` or `K ≤ d + 1` (`2 ≤ K`). -/
theorem tammes_iff_softmax_of_two_or_le_succ {d K : ℕ} (hK : 2 ≤ K)
    (hcase : d = 2 ∨ K ≤ d + 1) (W : OB d K) : IsSoftmaxCode W ↔ IsTammesCode W := by
  rcases hcase with rfl | hKd
  · exact tammes_iff_softmax_of_d_eq_two hK W
  · exact tammes_iff_softmax_of_le_succ hK hKd W


/-- Absence of rattlers for Tammes Codes when `d = 2` or `K ≤ d + 1` (`2 ≤ K`). -/
theorem no_tammesRattler_of_two_or_le_succ {d K : ℕ} (hK : 2 ≤ K)
    (hcase : d = 2 ∨ K ≤ d + 1) {W : OB d K} (hTC : IsTammesCode W) (k : Fin K) :
    ¬ IsTammesRattler W k := by
  rcases hcase with rfl | hKd
  · exact no_tammesRattler_of_d_eq_two hK hTC k
  · exact no_tammesRattler_of_le_succ hK hKd hTC k

/-- Unconditional self-duality ($\mathcal{GNC}_3$) for global HardMax minimizers when `d = 2`
or `K ≤ d + 1` (`1 ≤ n`, `2 ≤ K`): every global minimizer `(WStar, HStar)` satisfies
`HStar k i = WStar k` for all `k` and `i`. -/
theorem nc3_self_duality_of_two_or_le_succ {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (hcase : d = 2 ∨ K ≤ d + 1)
    (WStar : OB d K) (HStar : FeatureOB d K n) (hmin : IsHardMaxMinimizer WStar HStar) :
    ∀ (k : Fin K) (i : Fin n), HStar k i = WStar k := by
  have hd : 1 ≤ d := by
    rcases hcase with rfl | hKd <;> omega
  exact (nc3_self_duality_iff_softmax_equiv_tammes hd hn hK
    (fun W hSC k ↦ no_softmaxRattler_of_two_or_le_succ hK hcase hSC k)
    (fun W hTC k ↦ no_tammesRattler_of_two_or_le_succ hK hcase hTC k)).2
    (tammes_iff_softmax_of_two_or_le_succ hK hcase) WStar HStar hmin

/-- Vanishing of `gnc3Metric WStar HStar = 0` for any global HardMax minimizer `(WStar, HStar)`
when `d = 2` or `K ≤ d + 1` (`1 ≤ n`, `2 ≤ K`). -/
theorem nc3_gnc3Metric_eq_zero_of_two_or_le_succ {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (hcase : d = 2 ∨ K ≤ d + 1)
    (WStar : OB d K) (HStar : FeatureOB d K n) (hmin : IsHardMaxMinimizer WStar HStar) :
    gnc3Metric WStar HStar = 0 :=
  gnc3Metric_eq_zero_of_selfDual_ob hn WStar HStar
    (nc3_self_duality_of_two_or_le_succ hn hK hcase WStar HStar hmin)

end Papers.arxiv_2310_05351
