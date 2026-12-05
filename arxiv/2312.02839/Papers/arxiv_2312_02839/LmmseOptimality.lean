module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-complexity Linear Multicast Beamforming for Cache-aided MIMO
   Communications", arXiv:2312.02839 (v1), https://arxiv.org/abs/2312.02839v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_02839.Beamforming
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LMMSE Receiver Optimality, MMSE–SINR Duality, and SCA Monotonicity (`arXiv:2312.02839v1`)

Formalization of LMMSE receive beamforming optimality, quadratic MSE completion of squares,
the exact MMSE–SINR identity, convexity-based tangent majorization of `t ↦ 2^{-t}`, and
single-step objective monotonicity of the alternating LMMSE–SCA iteration in Section III
(Eqs. `(6)`–`(9)` and Algorithm 1) of Mohammad NaseriTehrani, MohammadJavad Salehi, and
Antti Tölli, *Low-complexity Linear Multicast Beamforming for Cache-aided MIMO
Communications* (`arXiv:2312.02839v1`), under standard Lean axioms.

## Main declarations

- **Receive Covariance Positive Definiteness & LMMSE Normal Equations (`Eq. 7`)**:
  `Papers.arxiv_2312_02839.rxCovMatrix_isHermitian`,
  `Papers.arxiv_2312_02839.inner_rxCovMatrix_eq`,
  `Papers.arxiv_2312_02839.rxCovMatrix_posDef`,
  `Papers.arxiv_2312_02839.isUnit_rxCovMatrix`,
  `Papers.arxiv_2312_02839.rxCovMatrix_mulVec_lmmseCombiner`.
- **Quadratic MSE Completion of Squares & Unique LMMSE Optimality (`Eqs. 7–8`)**:
  `Papers.arxiv_2312_02839.mse_eq_quadForm`,
  `Papers.arxiv_2312_02839.mse_eq_mmse_add_quadForm`,
  `Papers.arxiv_2312_02839.mmse_le_mse`,
  `Papers.arxiv_2312_02839.mse_eq_mmse_iff`.
- **Closed-Form MMSE, Bounds & MMSE–SINR Identity (`Eqs. 8–9`)**:
  `Papers.arxiv_2312_02839.mmse_eq_one_sub_inner`,
  `Papers.arxiv_2312_02839.mmse_pos`,
  `Papers.arxiv_2312_02839.mmse_le_one`,
  `Papers.arxiv_2312_02839.mmse_eq_inv_one_add_sinr`,
  `Papers.arxiv_2312_02839.sinr_lmmseCombiner_eq_inv_mmse_sub_one`,
  `Papers.arxiv_2312_02839.sinr_le_sinr_lmmseCombiner`.
- **SCA Tangent Convexity Bound, Majorization & Algorithm 1 Monotonicity (`Eq. 9`, Algorithm 1)**:
  `Papers.arxiv_2312_02839.scaSlope_neg`,
  `Papers.arxiv_2312_02839.inv_two_pow_ge_scaTangent`,
  `Papers.arxiv_2312_02839.inv_two_pow_eq_scaTangent_iff`,
  `Papers.arxiv_2312_02839.isMajorizerOn_inv_two_pow`,
  `Papers.arxiv_2312_02839.isEpigraphFeasible_of_isScaEpigraphFeasible`,
  `Papers.arxiv_2312_02839.isScaEpigraphFeasible_self`,
  `Papers.arxiv_2312_02839.worstCaseSumRate_le_lmmse`,
  `Papers.arxiv_2312_02839.r_c_le_worstCaseSumRate_of_isScaEpigraphFeasible`,
  `Papers.arxiv_2312_02839.algorithm1_step_monotone`.

## Source correspondence

- `Multi-Group_Multicast_Communication_in_Coded_caching.tex`
  (`arXiv:2312.02839v1`, Section III):
  - Eq. `(7)`: `rxCovMatrix_isHermitian`,
    `inner_rxCovMatrix_eq`, `rxCovMatrix_posDef`, `isUnit_rxCovMatrix`,
    `rxCovMatrix_mulVec_lmmseCombiner`.
  - Eq. `(8)`: `mse_eq_quadForm`, `mse_eq_mmse_add_quadForm`,
    `mmse_le_mse`, `mse_eq_mmse_iff`, `mmse_eq_one_sub_inner`, `mmse_pos`, `mmse_le_one`,
    `mmse_eq_inv_one_add_sinr`, `sinr_lmmseCombiner_eq_inv_mmse_sub_one`,
    `sinr_le_sinr_lmmseCombiner`.
  - Eq. `(9)`: `scaSlope_neg`, `inv_two_pow_ge_scaTangent`,
    `inv_two_pow_eq_scaTangent_iff`, `isMajorizerOn_inv_two_pow`,
    `isEpigraphFeasible_of_isScaEpigraphFeasible`, `isScaEpigraphFeasible_self`.
  - Algorithm 1: `worstCaseSumRate_le_lmmse`,
    `r_c_le_worstCaseSumRate_of_isScaEpigraphFeasible`, `algorithm1_step_monotone`.
-/

public section

namespace Papers.arxiv_2312_02839

open PaperLib
open scoped InnerProductSpace Matrix ComplexOrder

/-! ### 1. Receive Covariance Positive Definiteness and LMMSE Normal Equations (`Eq. 7`) -/

private lemma outerSelf_isHermitian {G : ℕ} (v : EuclideanSpace ℂ (Fin G)) :
    (outerSelf v).IsHermitian := by
  ext r c
  simp [Matrix.conjTranspose_apply, outerSelf_apply, mul_comm]

private lemma sum_finset_isHermitian {α G : Type*}
    {s : Finset α} {f : α → Matrix G G ℂ} (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The received signal covariance matrix `R_{y,k}` in Eq. `(7)` is Hermitian. -/
theorem rxCovMatrix_isHermitian {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q) :
    (rxCovMatrix H_k S t N0 w).IsHermitian := by
  rw [rxCovMatrix_def]
  refine (sum_finset_isHermitian fun T _ ↦ sum_finset_isHermitian fun i _ ↦
    outerSelf_isHermitian _).add ?_
  have h1 : (1 : Matrix (Fin G) (Fin G) ℂ).IsHermitian := Matrix.isHermitian_one
  have hN : IsSelfAdjoint (N0 : ℂ) := by
    rw [IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal]
  exact h1.smul hN

private lemma toEuclideanLin_add_apply {G : ℕ} (A B : Matrix (Fin G) (Fin G) ℂ)
    (u : EuclideanSpace ℂ (Fin G)) :
    (A + B).toEuclideanLin u = A.toEuclideanLin u + B.toEuclideanLin u := by
  rw [map_add, LinearMap.add_apply]

private lemma toEuclideanLin_sum_apply {α : Type*} {G : ℕ} (s : Finset α)
    (f : α → Matrix (Fin G) (Fin G) ℂ) (u : EuclideanSpace ℂ (Fin G)) :
    (∑ a ∈ s, f a).toEuclideanLin u = ∑ a ∈ s, (f a).toEuclideanLin u := by
  rw [map_sum, LinearMap.sum_apply]

private lemma toEuclideanLin_smul_one_apply {G : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin G)) :
    (c • (1 : Matrix (Fin G) (Fin G) ℂ)).toEuclideanLin u = c • u := by
  ext g
  simp [Matrix.toEuclideanLin]

/-- Quadratic form expansion
`\mathrm{Re}⟪u, R_{y,k} u⟫_ℂ = ∑_{T, i} ‖⟪u, H_k w_T^i⟫_ℂ‖^2 + N0 ‖u‖^2` for `rxCovMatrix`. -/
theorem inner_rxCovMatrix_eq {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (u : EuclideanSpace ℂ (Fin G)) :
    RCLike.re (inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u)) =
      (∑ T ∈ multicastGroups S t, ∑ i : Fin q, ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2) +
        N0 * ‖u‖ ^ 2 := by
  rw [rxCovMatrix_def, toEuclideanLin_add_apply, toEuclideanLin_sum_apply,
    toEuclideanLin_smul_one_apply, inner_add_right, map_add, inner_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [toEuclideanLin_sum_apply, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_outerSelf_toEuclideanLin, ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.re_mul_ofReal]
    exact congrArg (· * ‖u‖ ^ 2) (Complex.ofReal_re N0)

private lemma inner_hermitian_symm {G : ℕ} {A : Matrix (Fin G) (Fin G) ℂ}
    (hA : A.IsHermitian) (x y : EuclideanSpace ℂ (Fin G)) :
    inner ℂ x (A.toEuclideanLin y) = inner ℂ (A.toEuclideanLin x) y := by
  have hadj : A.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  conv_lhs => rw [hadj]
  exact LinearMap.adjoint_inner_right A.toEuclideanLin x y

private lemma inner_hermitian_self_im {G : ℕ} {A : Matrix (Fin G) (Fin G) ℂ}
    (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin G)) :
    (inner ℂ u (A.toEuclideanLin u)).im = 0 := by
  have hconj : starRingEnd ℂ (inner ℂ u (A.toEuclideanLin u)) = inner ℂ u (A.toEuclideanLin u) := by
    rw [inner_conj_symm, ← inner_hermitian_symm hA]
  have him : -(inner ℂ u (A.toEuclideanLin u)).im = (inner ℂ u (A.toEuclideanLin u)).im := by
    simpa only [Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- Whenever `0 < N0`, the received signal covariance matrix `R_{y,k}` in Eq. `(7)` is Hermitian
positive definite. -/
theorem rxCovMatrix_posDef {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q) :
    (rxCovMatrix H_k S t N0 w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (rxCovMatrix_isHermitian H_k S t N0 w) ?_
  intro x hx
  let u : EuclideanSpace ℂ (Fin G) := WithLp.toLp 2 x
  have hu : u ≠ 0 := by
    intro h0
    apply hx
    exact congrArg WithLp.ofLp h0
  have hinner : star x ⬝ᵥ (rxCovMatrix H_k S t N0 w).mulVec x =
      inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u) := by
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    rw [dotProduct_comm]
  rw [hinner, Complex.lt_def]
  refine ⟨?_, (inner_hermitian_self_im (rxCovMatrix_isHermitian H_k S t N0 w) u).symm⟩
  change 0 < RCLike.re (inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u))
  rw [inner_rxCovMatrix_eq]
  have hsum : 0 ≤ ∑ T ∈ multicastGroups S t, ∑ i : Fin q,
      ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hunorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hnoise : 0 < N0 * ‖u‖ ^ 2 := mul_pos hN0 hunorm
  linarith

/-- Whenever `0 < N0`, the received signal covariance matrix `R_{y,k}` in Eq. `(7)` is invertible
(`IsUnit`). -/
theorem isUnit_rxCovMatrix {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q) :
    IsUnit (rxCovMatrix H_k S t N0 w) :=
  (rxCovMatrix_posDef H_k S t hN0 w).isUnit

/-- LMMSE normal equation `R_{y,k} u_{k,T}^i = H_k w_T^i` satisfied by `lmmseCombiner` in
Eq. `(7)` when `0 < N0`. -/
theorem rxCovMatrix_mulVec_lmmseCombiner {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) :
    (rxCovMatrix H_k S t N0 w).toEuclideanLin (lmmseCombiner H_k S t N0 w T i) =
      H_k.toEuclideanLin (w T i) := by
  rw [lmmseCombiner_def]
  have hunit : IsUnit (rxCovMatrix H_k S t N0 w) := isUnit_rxCovMatrix H_k S t hN0 w
  have hdet : IsUnit (rxCovMatrix H_k S t N0 w).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : rxCovMatrix H_k S t N0 w * (rxCovMatrix H_k S t N0 w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  ext g
  have hmv : (rxCovMatrix H_k S t N0 w).mulVec
      ((rxCovMatrix H_k S t N0 w)⁻¹.mulVec (H_k.mulVec (w T i).ofLp)) =
      H_k.mulVec (w T i).ofLp := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmv g

/-! ### 2. Quadratic MSE Completion of Squares and Unique LMMSE Optimality (`Eqs. 7–8`) -/

private lemma norm_sub_one_sq_complex (z : ℂ) :
    ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * RCLike.re z + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  simp only [map_one, mul_one, RCLike.re_eq_complex_re]
  ring

private lemma add_sum_erase_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β → ℝ) {a : α} {b : β} (ha : a ∈ s) (hb : b ∈ t) :
    f a b + ∑ p ∈ (s ×ˢ t).erase (a, b), f p.1 p.2 = ∑ x ∈ s, ∑ y ∈ t, f x y := by
  have hmem : (a, b) ∈ s ×ˢ t := Finset.mem_product.mpr ⟨ha, hb⟩
  have h1 : f a b + ∑ p ∈ (s ×ˢ t).erase (a, b), f p.1 p.2 =
      ∑ p ∈ s ×ˢ t, f p.1 p.2 :=
    Finset.add_sum_erase (s ×ˢ t) (fun p : α × β ↦ f p.1 p.2) hmem
  exact h1.trans (Finset.sum_product (s := s) (t := t) (f := fun p : α × β ↦ f p.1 p.2))

/-- Quadratic form representation
`ε_{k,T}^i(w, u) = \mathrm{Re}⟪u, R_{y,k} u⟫_ℂ - 2 \mathrm{Re}⟪u, H_k w_T^i⟫_ℂ + 1`
of post-combining MSE for every active multicast group `T ∈ multicastGroups S t`. -/
theorem mse_eq_quadForm {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    (u : EuclideanSpace ℂ (Fin G)) :
    mse H_k S t N0 w T i u =
      RCLike.re (inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u)) -
        2 * RCLike.re (inner ℂ u (H_k.toEuclideanLin (w T i))) + 1 := by
  rw [mse_def, interferenceNoisePower_def, inner_rxCovMatrix_eq, norm_sub_one_sq_complex]
  have herase := add_sum_erase_product (multicastGroups S t) (Finset.univ : Finset (Fin q))
    (fun T' j ↦ ‖inner ℂ u (H_k.toEuclideanLin (w T' j))‖ ^ 2) hT (Finset.mem_univ i)
  linarith

/-- Exact completion-of-squares identity
`ε_{k,T}^i(w, u) = ε_{k,T}^{i,MMSE} + \mathrm{Re}⟪u - u_{k,T}^i, R_{y,k}(u - u_{k,T}^i)⟫_ℂ`
around the LMMSE combiner `u_{k,T}^i = lmmseCombiner H_k S t N0 w T i`. -/
theorem mse_eq_mmse_add_quadForm {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    (u : EuclideanSpace ℂ (Fin G)) :
    mse H_k S t N0 w T i u =
      mmse H_k S t N0 w T i +
        RCLike.re (inner ℂ (u - lmmseCombiner H_k S t N0 w T i)
          ((rxCovMatrix H_k S t N0 w).toEuclideanLin (u - lmmseCombiner H_k S t N0 w T i))) := by
  let R := rxCovMatrix H_k S t N0 w
  let u₀ := lmmseCombiner H_k S t N0 w T i
  let b := H_k.toEuclideanLin (w T i)
  have hRu₀ : R.toEuclideanLin u₀ = b := rxCovMatrix_mulVec_lmmseCombiner H_k S t hN0 w T i
  have hHerm : R.IsHermitian := rxCovMatrix_isHermitian H_k S t N0 w
  have hsymm : RCLike.re (inner ℂ u₀ (R.toEuclideanLin u)) = RCLike.re (inner ℂ u b) := by
    rw [inner_hermitian_symm hHerm u₀ u, hRu₀, ← inner_conj_symm, RCLike.conj_re]
  have hquad : RCLike.re (inner ℂ (u - u₀) (R.toEuclideanLin (u - u₀))) =
      RCLike.re (inner ℂ u (R.toEuclideanLin u)) - 2 * RCLike.re (inner ℂ u b) +
        RCLike.re (inner ℂ u₀ b) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hRu₀,
      map_sub, map_sub, map_sub, hsymm]
    ring
  rw [mse_eq_quadForm H_k S t N0 w hT i u, mmse_def, mse_eq_quadForm H_k S t N0 w hT i u₀]
  change RCLike.re (inner ℂ u (R.toEuclideanLin u)) - 2 * RCLike.re (inner ℂ u b) + 1 =
    (RCLike.re (inner ℂ u₀ (R.toEuclideanLin u₀)) - 2 * RCLike.re (inner ℂ u₀ b) + 1) +
      RCLike.re (inner ℂ (u - u₀) (R.toEuclideanLin (u - u₀)))
  rw [hRu₀, hquad]
  ring

/-- Global optimality of the LMMSE combiner: `mmse H_k S t N0 w T i ≤ mse H_k S t N0 w T i u`
for every receive combiner `u`. -/
theorem mmse_le_mse {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    (u : EuclideanSpace ℂ (Fin G)) :
    mmse H_k S t N0 w T i ≤ mse H_k S t N0 w T i u := by
  rw [mse_eq_mmse_add_quadForm H_k S t hN0 w hT i u, inner_rxCovMatrix_eq]
  have hsum : 0 ≤ ∑ T' ∈ multicastGroups S t, ∑ j : Fin q,
      ‖inner ℂ (u - lmmseCombiner H_k S t N0 w T i) (H_k.toEuclideanLin (w T' j))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnoise : 0 ≤ N0 * ‖u - lmmseCombiner H_k S t N0 w T i‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the LMMSE combiner when `0 < N0`: `mse H_k S t N0 w T i u = mmse H_k S t N0 w T i`
if and only if `u = lmmseCombiner H_k S t N0 w T i`. -/
theorem mse_eq_mmse_iff {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    (u : EuclideanSpace ℂ (Fin G)) :
    mse H_k S t N0 w T i u = mmse H_k S t N0 w T i ↔ u = lmmseCombiner H_k S t N0 w T i := by
  rw [mse_eq_mmse_add_quadForm H_k S t hN0 w hT i u, add_eq_left, inner_rxCovMatrix_eq]
  have hsum : 0 ≤ ∑ T' ∈ multicastGroups S t, ∑ j : Fin q,
      ‖inner ℂ (u - lmmseCombiner H_k S t N0 w T i) (H_k.toEuclideanLin (w T' j))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnoise : 0 ≤ N0 * ‖u - lmmseCombiner H_k S t N0 w T i‖ ^ 2 := by positivity
  constructor
  · intro heq
    have hnoise0 : N0 * ‖u - lmmseCombiner H_k S t N0 w T i‖ ^ 2 = 0 := by linarith
    have hsq0 : ‖u - lmmseCombiner H_k S t N0 w T i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hnoise0).resolve_left hN0.ne'
    have hnorm0 : ‖u - lmmseCombiner H_k S t N0 w T i‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    simp

/-! ### 3. Closed-Form MMSE, Bounds, and MMSE–SINR Identity (`Eqs. 8–9`) -/

/-- Closed-form minimum mean-square error
`ε_{k,T}^{i,MMSE} = 1 - \mathrm{Re}⟪H_k w_T^i, u_{k,T}^i⟫_ℂ` from Eqs. `(7)`–`(8)`. -/
theorem mmse_eq_one_sub_inner {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q) :
    mmse H_k S t N0 w T i =
      1 - RCLike.re (inner ℂ (H_k.toEuclideanLin (w T i)) (lmmseCombiner H_k S t N0 w T i)) := by
  rw [mmse_def, mse_eq_quadForm H_k S t N0 w hT i,
    rxCovMatrix_mulVec_lmmseCombiner H_k S t hN0 w T i]
  have hconj : RCLike.re (inner ℂ (lmmseCombiner H_k S t N0 w T i) (H_k.toEuclideanLin (w T i))) =
      RCLike.re (inner ℂ (H_k.toEuclideanLin (w T i)) (lmmseCombiner H_k S t N0 w T i)) := by
    rw [← inner_conj_symm, RCLike.conj_re]
  linarith

/-- The minimum mean-square error `mmse H_k S t N0 w T i` is strictly positive whenever
`0 < N0`. -/
theorem mmse_pos {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) :
    0 < mmse H_k S t N0 w T i := by
  rw [mmse_def, mse_def, interferenceNoisePower_def]
  set u₀ := lmmseCombiner H_k S t N0 w T i
  have hsum : 0 ≤ ∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
      ‖inner ℂ u₀ (H_k.toEuclideanLin (w p.1 p.2))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hu₀ : u₀ = 0
  · rw [hu₀]
    simp only [inner_zero_left, zero_sub, norm_neg, norm_one, one_pow, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Finset.sum_const_zero]
    norm_num
  · have hunorm : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
    have hnoise : 0 < N0 * ‖u₀‖ ^ 2 := mul_pos hN0 hunorm
    have hfirst : 0 ≤ ‖inner ℂ u₀ (H_k.toEuclideanLin (w T i)) - 1‖ ^ 2 := sq_nonneg _
    linarith

/-- The minimum mean-square error `mmse H_k S t N0 w T i` satisfies `mmse ≤ 1`. -/
theorem mmse_le_one {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q) :
    mmse H_k S t N0 w T i ≤ 1 := by
  have h0 : mse H_k S t N0 w T i 0 = 1 := by
    simp [mse_def, interferenceNoisePower_def]
  exact (mmse_le_mse H_k S t hN0 w hT i 0).trans_eq h0

/-- Exact MMSE–SINR reciprocal identity
`ε_{k,T}^{i,MMSE} = (1 + γ_{k,T}^i(u_{k,T}^i))^{-1}` from Eq. `(9)`. -/
theorem mmse_eq_inv_one_add_sinr {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q) :
    mmse H_k S t N0 w T i =
      (1 + sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i))⁻¹ := by
  let u₀ := lmmseCombiner H_k S t N0 w T i
  let b := H_k.toEuclideanLin (w T i)
  let c₀ : ℂ := inner ℂ u₀ b
  let I₀ : ℝ := interferenceNoisePower H_k S t N0 w T i u₀
  let m : ℝ := mmse H_k S t N0 w T i
  have hm_pos : 0 < m := mmse_pos H_k S t hN0 w T i
  have hm_le : m ≤ 1 := mmse_le_one H_k S t hN0 w hT i
  have hRu₀ : (rxCovMatrix H_k S t N0 w).toEuclideanLin u₀ = b :=
    rxCovMatrix_mulVec_lmmseCombiner H_k S t hN0 w T i
  have hc₀_im : c₀.im = 0 := by
    dsimp only [c₀]
    rw [← hRu₀]
    exact inner_hermitian_self_im (rxCovMatrix_isHermitian H_k S t N0 w) u₀
  have hc₀_re : RCLike.re c₀ = 1 - m := by
    have h1 := mmse_eq_one_sub_inner H_k S t hN0 w hT i
    have hconj : RCLike.re (inner ℂ b u₀) = RCLike.re c₀ := by
      dsimp only [c₀]
      rw [← inner_conj_symm, RCLike.conj_re]
    change m = 1 - RCLike.re (inner ℂ b u₀) at h1
    linarith
  have hc₀_normSq : ‖c₀‖ ^ 2 = (1 - m) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc₀_im, mul_zero, add_zero]
    have hre : c₀.re = 1 - m := by simpa [RCLike.re_eq_complex_re] using hc₀_re
    rw [hre, sq]
  have hm_eq : m = ‖c₀‖ ^ 2 - 2 * RCLike.re c₀ + 1 + I₀ := by
    change mse H_k S t N0 w T i u₀ = _
    rw [mse_def, norm_sub_one_sq_complex]
  have hI₀ : I₀ = m * (1 - m) := by
    rw [hc₀_normSq, hc₀_re] at hm_eq
    linarith
  by_cases hm1 : m = 1
  · have hc0 : ‖c₀‖ ^ 2 = 0 := by rw [hc₀_normSq, hm1]; ring
    have hI0 : I₀ = 0 := by rw [hI₀, hm1]; ring
    have hsinr0 : sinr H_k S t N0 w T i u₀ = 0 := by
      change ‖c₀‖ ^ 2 / I₀ = 0
      rw [hc0, hI0, zero_div]
    change m = (1 + sinr H_k S t N0 w T i u₀)⁻¹
    rw [hm1, hsinr0]
    norm_num
  · have h1m_pos : 0 < 1 - m := sub_pos.mpr (lt_of_le_of_ne hm_le hm1)
    have hI₀_pos : 0 < I₀ := by rw [hI₀]; exact mul_pos hm_pos h1m_pos
    change m = (1 + ‖c₀‖ ^ 2 / I₀)⁻¹
    rw [hc₀_normSq, hI₀]
    field_simp
    ring

/-- Equivalent SINR expression `γ_{k,T}^i(u_{k,T}^i) = (ε_{k,T}^{i,MMSE})^{-1} - 1` at the
LMMSE combiner. -/
theorem sinr_lmmseCombiner_eq_inv_mmse_sub_one {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q) :
    sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i) =
      (mmse H_k S t N0 w T i)⁻¹ - 1 := by
  rw [mmse_eq_inv_one_add_sinr H_k S t hN0 w hT i, inv_inv]
  ring

private lemma interferenceNoisePower_smul {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (β : ℂ) (u : EuclideanSpace ℂ (Fin G)) :
    interferenceNoisePower H_k S t N0 w T i (β • u) =
      interferenceNoisePower H_k S t N0 w T i u * ‖β‖ ^ 2 := by
  rw [interferenceNoisePower_def, interferenceNoisePower_def, add_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]
  · rw [norm_smul, mul_pow]
    ring

private lemma mse_smul_eq_mmseAffine {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (α : ℂ) (u : EuclideanSpace ℂ (Fin G)) :
    mse H_k S t N0 w T i (star α • u) =
      Optimization.mmseAffine
        (‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2 + interferenceNoisePower H_k S t N0 w T i u)
        (inner ℂ u (H_k.toEuclideanLin (w T i))) α := by
  rw [mse_def, interferenceNoisePower_smul, inner_smul_left, ← RCLike.star_def, star_star,
    norm_star, ← Optimization.mmseAffine_add_normSq_eq]

/-- SINR optimality of the LMMSE combiner among all nonzero receive beamformers `u ≠ 0`:
`sinr H_k S t N0 w T i u ≤ sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i)`. -/
theorem sinr_le_sinr_lmmseCombiner {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    {u : EuclideanSpace ℂ (Fin G)} (hu : u ≠ 0) :
    sinr H_k S t N0 w T i u ≤ sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i) := by
  let c : ℂ := inner ℂ u (H_k.toEuclideanLin (w T i))
  let I : ℝ := interferenceNoisePower H_k S t N0 w T i u
  have hI_pos : 0 < I := by
    dsimp only [I]
    rw [interferenceNoisePower_def]
    have hsum : 0 ≤ ∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
        ‖inner ℂ u (H_k.toEuclideanLin (w p.1 p.2))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hunorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hnoise : 0 < N0 * ‖u‖ ^ 2 := mul_pos hN0 hunorm
    linarith
  have hD_pos : 0 < ‖c‖ ^ 2 + I := by positivity
  let α : ℂ := Optimization.mmseOptEqualizer (‖c‖ ^ 2 + I) c
  have hle_min : mmse H_k S t N0 w T i ≤ Optimization.mmseMin (‖c‖ ^ 2 + I) c := by
    calc
      mmse H_k S t N0 w T i ≤ mse H_k S t N0 w T i (star α • u) :=
        mmse_le_mse H_k S t hN0 w hT i (star α • u)
      _ = Optimization.mmseAffine (‖c‖ ^ 2 + I) c α :=
        mse_smul_eq_mmseAffine H_k S t N0 w T i α u
      _ = Optimization.mmseMin (‖c‖ ^ 2 + I) c :=
        Optimization.mmseAffine_mmseOptEqualizer hD_pos.ne' c
  rw [mmse_eq_inv_one_add_sinr H_k S t hN0 w hT i,
    Optimization.mmseMin_eq_inv_one_add_sinr c hI_pos] at hle_min
  change (1 + sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i))⁻¹ ≤
    (1 + sinr H_k S t N0 w T i u)⁻¹ at hle_min
  have hsinr_nonneg : 0 ≤ sinr H_k S t N0 w T i u := by
    change 0 ≤ ‖c‖ ^ 2 / I
    positivity
  have hden_pos : 0 < 1 + sinr H_k S t N0 w T i u := by linarith
  have hsinr0_nonneg : 0 ≤ sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i) := by
    rw [sinr_def, interferenceNoisePower_def]
    refine div_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact mul_nonneg hN0.le (sq_nonneg _)
  have hden0_pos : 0 < 1 + sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i) := by
    linarith
  have hden_le : 1 + sinr H_k S t N0 w T i u ≤
      1 + sinr H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i) :=
    (inv_le_inv₀ hden0_pos hden_pos).mp hle_min
  linarith

/-! ### 4. SCA Tangent Convexity Bound, Majorization, and Algorithm 1 Monotonicity (`Eq. 9`) -/

/-- The repaired SCA linearization slope `ᾱ_{k,T}^i = -(ln 2) 2^{-t̄}` is strictly negative. -/
theorem scaSlope_neg (tBar : ℝ) : scaSlope tBar < 0 := by
  rw [scaSlope_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < (2 : ℝ) ^ (-tBar) := Real.rpow_pos_of_pos (by norm_num) _
  linarith [mul_pos hlog hpow]

private lemma scaTangent_eq_mul_add_one (tBar tRate : ℝ) :
    scaTangent tBar tRate =
      (2 : ℝ) ^ (-tBar) * (Real.log 2 * -(tRate - tBar) + 1) := by
  rw [scaTangent_def, scaSlope_def, scaIntercept_def]
  ring

private lemma inv_two_pow_eq_mul_exp (tBar tRate : ℝ) :
    (2 : ℝ) ^ (-tRate) =
      (2 : ℝ) ^ (-tBar) * Real.exp (Real.log 2 * -(tRate - tBar)) := by
  have hsplit : -tRate = -tBar + -(tRate - tBar) := by ring
  rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  conv_lhs =>
    rhs
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Global convexity lower bound `scaTangent tBar tRate ≤ 2^{-tRate}` for the first-order Taylor
approximation of `t ↦ 2^{-t}` around `tBar`. -/
theorem inv_two_pow_ge_scaTangent (tBar tRate : ℝ) :
    scaTangent tBar tRate ≤ (2 : ℝ) ^ (-tRate) := by
  rw [scaTangent_eq_mul_add_one, inv_two_pow_eq_mul_exp tBar tRate]
  have hpow : 0 ≤ (2 : ℝ) ^ (-tBar) := (Real.rpow_pos_of_pos (by norm_num) _).le
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hpow

/-- Tangency equality `scaTangent tBar tRate = 2^{-tRate}` holds if and only if
`tRate = tBar`. -/
theorem inv_two_pow_eq_scaTangent_iff (tBar tRate : ℝ) :
    scaTangent tBar tRate = (2 : ℝ) ^ (-tRate) ↔ tRate = tBar := by
  constructor
  · intro heq
    rw [scaTangent_eq_mul_add_one, inv_two_pow_eq_mul_exp tBar tRate] at heq
    have hpow : (2 : ℝ) ^ (-tBar) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp : Real.log 2 * -(tRate - tBar) + 1 = Real.exp (Real.log 2 * -(tRate - tBar)) :=
      mul_left_cancel₀ hpow heq
    set x := Real.log 2 * -(tRate - tBar)
    have hx1_pos : 0 < x + 1 := by
      rw [hexp]
      exact Real.exp_pos x
    have hx0 : x = 0 := by
      by_contra hne
      have hx1_ne : x + 1 ≠ 1 := fun h ↦ hne (by linarith)
      have hlt : Real.log (x + 1) < (x + 1) - 1 := Real.log_lt_sub_one_of_pos hx1_pos hx1_ne
      rw [hexp, Real.log_exp] at hlt
      linarith
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hdiff0 : -(tRate - tBar) = 0 := (mul_eq_zero.mp hx0).resolve_left hlog
    linarith
  · rintro rfl
    rw [scaTangent_def, scaSlope_def, scaIntercept_def]
    ring

/-- The negated affine SCA tangent `(t, tBar) ↦ -scaTangent tBar t` is a global majorizer of
`t ↦ -2^{-t}` on `Set.univ`. -/
theorem isMajorizerOn_inv_two_pow :
    Optimization.IsMajorizerOn (fun t ↦ -(2 : ℝ) ^ (-t))
      (fun t tBar ↦ -scaTangent tBar t) Set.univ := by
  rw [Optimization.isMajorizerOn_iff]
  intro tBar _
  refine ⟨?_, fun t _ ↦ neg_le_neg (inv_two_pow_ge_scaTangent tBar t)⟩
  rw [(inv_two_pow_eq_scaTangent_iff tBar tBar).2 rfl]

/-- Every feasible tuple of the linearized SCA epigraph subproblem Eq. `(9)` is feasible for the
exact non-convex epigraph problem. -/
theorem isEpigraphFeasible_of_isScaEpigraphFeasible {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (h : IsScaEpigraphFeasible H S t P_T N0 tBar w u r_c r tRate) :
    IsEpigraphFeasible H S t P_T N0 w u r_c r tRate := by
  rcases h with ⟨hp, hrc, hsub⟩
  refine ⟨hp, hrc, fun k hk T hT i ↦ ?_⟩
  rcases hsub k hk T hT i with ⟨hrt, hmse⟩
  exact ⟨hrt, hmse.trans (inv_two_pow_ge_scaTangent (tBar k T i) (tRate k T i))⟩

/-- Expanding the SCA linearization around `tBar = tRate` preserves exact epigraph feasibility. -/
theorem isScaEpigraphFeasible_self {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (h : IsEpigraphFeasible H S t P_T N0 w u r_c r tRate) :
    IsScaEpigraphFeasible H S t P_T N0 tRate w u r_c r tRate := by
  rcases h with ⟨hp, hrc, hsub⟩
  refine ⟨hp, hrc, fun k hk T hT i ↦ ?_⟩
  rcases hsub k hk T hT i with ⟨hrt, hmse⟩
  refine ⟨hrt, hmse.trans_eq ?_⟩
  exact ((inv_two_pow_eq_scaTangent_iff (tRate k T i) (tRate k T i)).2 rfl).symm

/-- Updating receive combiners to the LMMSE combiners `u_mid` for fixed transmit beamformers `w`
never decreases `worstCaseSumRate`. -/
theorem worstCaseSumRate_le_lmmse {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (t : ℕ)
    (hG : ∀ k ∈ S, (desiredGroups S t k).Nonempty)
    {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    (u u_mid : RxCombiners K G q)
    (hu_mid : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      u_mid k T i = lmmseCombiner (H k) S t N0 w T i) :
    worstCaseSumRate H S hS t hG N0 w u ≤ worstCaseSumRate H S hS t hG N0 w u_mid := by
  rw [worstCaseSumRate_def, worstCaseSumRate_def]
  refine Finset.le_inf' _ _ fun k _ ↦ ?_
  have h1 : S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) (fun k' ↦ ∑ i : Fin q,
      (desiredGroups S t k'.1).inf' (hG k'.1 k'.2) fun T ↦
        substreamRate (H k'.1) S t N0 w T i (u k'.1 T i)) ≤
      ∑ i : Fin q, (desiredGroups S t k.1).inf' (hG k.1 k.2) fun T ↦
        substreamRate (H k.1) S t N0 w T i (u k.1 T i) :=
    Finset.inf'_le _ (Finset.mem_attach S k)
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine Finset.le_inf' _ _ fun T hT ↦ ?_
  have h2 : (desiredGroups S t k.1).inf' (hG k.1 k.2) (fun T' ↦
      substreamRate (H k.1) S t N0 w T' i (u k.1 T' i)) ≤
      substreamRate (H k.1) S t N0 w T i (u k.1 T i) :=
    Finset.inf'_le _ hT
  refine h2.trans ?_
  rw [substreamRate_def, substreamRate_def, hu_mid k.1 k.2 T hT i]
  have hT_mc : T ∈ multicastGroups S t := (mem_desiredGroups.mp hT).1
  have hsinr_le : sinr (H k.1) S t N0 w T i (u k.1 T i) ≤
      sinr (H k.1) S t N0 w T i (lmmseCombiner (H k.1) S t N0 w T i) := by
    by_cases hu0 : u k.1 T i = 0
    · rw [hu0]
      simp only [sinr_def, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      have hnum : 0 ≤ ‖inner ℂ (lmmseCombiner (H k.1) S t N0 w T i)
          ((H k.1).toEuclideanLin (w T i))‖ ^ 2 := sq_nonneg _
      have hden : 0 ≤ interferenceNoisePower (H k.1) S t N0 w T i
          (lmmseCombiner (H k.1) S t N0 w T i) := by
        rw [interferenceNoisePower_def]
        have hs : 0 ≤ ∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
            ‖inner ℂ (lmmseCombiner (H k.1) S t N0 w T i)
              ((H k.1).toEuclideanLin (w p.1 p.2))‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hn : 0 ≤ N0 * ‖lmmseCombiner (H k.1) S t N0 w T i‖ ^ 2 := by positivity
        linarith
      exact div_nonneg hnum hden
    · exact sinr_le_sinr_lmmseCombiner (H k.1) S t hN0 w hT_mc i hu0
  have hpos1 : 0 < 1 + sinr (H k.1) S t N0 w T i (u k.1 T i) := by
    have hs0 : 0 ≤ sinr (H k.1) S t N0 w T i (u k.1 T i) := by
      rw [sinr_def, interferenceNoisePower_def]
      have hnum : 0 ≤ ‖inner ℂ (u k.1 T i) ((H k.1).toEuclideanLin (w T i))‖ ^ 2 := sq_nonneg _
      have hs : 0 ≤ ∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
          ‖inner ℂ (u k.1 T i) ((H k.1).toEuclideanLin (w p.1 p.2))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hn : 0 ≤ N0 * ‖u k.1 T i‖ ^ 2 := by positivity
      exact div_nonneg hnum (by linarith)
    linarith
  have hpos2 : 0 < 1 + sinr (H k.1) S t N0 w T i (lmmseCombiner (H k.1) S t N0 w T i) := by
    linarith
  exact (Real.logb_le_logb (by norm_num) hpos1 hpos2).2 (by linarith)

/-- Any SCA-feasible common rate `r_c'` for transmit beamformers `w'` is bounded above by the
worst-case multicast sum-rate achieved by `(w', u')` under the LMMSE combiners `u'` of `w'`. -/
theorem r_c_le_worstCaseSumRate_of_isScaEpigraphFeasible {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (t : ℕ)
    (hG : ∀ k ∈ S, (desiredGroups S t k).Nonempty)
    {P_T N0 : ℝ} (hN0 : 0 < N0)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (w' : TxBeamformers K L q) (u u' : RxCombiners K G q)
    (hu' : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      u' k T i = lmmseCombiner (H k) S t N0 w' T i)
    {r_c' : ℝ} {r' : Fin K → Fin q → ℝ} {tRate' : Fin K → Finset (Fin K) → Fin q → ℝ}
    (hSca : IsScaEpigraphFeasible H S t P_T N0 tBar w' u r_c' r' tRate') :
    r_c' ≤ worstCaseSumRate H S hS t hG N0 w' u' := by
  rcases isEpigraphFeasible_of_isScaEpigraphFeasible H S t P_T N0 tBar w' u r_c' r' tRate' hSca
    with ⟨_, hrc, hsub⟩
  rw [worstCaseSumRate_def]
  refine Finset.le_inf' _ _ fun k _ ↦ ?_
  refine (hrc k.1 k.2).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine Finset.le_inf' _ _ fun T hT ↦ ?_
  rcases hsub k.1 k.2 T hT i with ⟨hrt, hmse⟩
  have hT_mc : T ∈ multicastGroups S t := (mem_desiredGroups.mp hT).1
  have hmmse_le : mmse (H k.1) S t N0 w' T i ≤ (2 : ℝ) ^ (-tRate' k.1 T i) :=
    (mmse_le_mse (H k.1) S t hN0 w' hT_mc i (u k.1 T i)).trans hmse
  have hm_pos : 0 < mmse (H k.1) S t N0 w' T i := mmse_pos (H k.1) S t hN0 w' T i
  have hpow_pos : 0 < (2 : ℝ) ^ (-tRate' k.1 T i) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv_le : ((2 : ℝ) ^ (-tRate' k.1 T i))⁻¹ ≤ (mmse (H k.1) S t N0 w' T i)⁻¹ :=
    inv_anti₀ hm_pos hmmse_le
  have hlog_le : Real.logb 2 (((2 : ℝ) ^ (-tRate' k.1 T i))⁻¹) ≤
      Real.logb 2 ((mmse (H k.1) S t N0 w' T i)⁻¹) :=
    (Real.logb_le_logb (by norm_num) (inv_pos.mpr hpow_pos) (inv_pos.mpr hm_pos)).2 hinv_le
  have hlog_lhs : Real.logb 2 (((2 : ℝ) ^ (-tRate' k.1 T i))⁻¹) = tRate' k.1 T i := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_rhs : Real.logb 2 ((mmse (H k.1) S t N0 w' T i)⁻¹) =
      substreamRate (H k.1) S t N0 w' T i (u' k.1 T i) := by
    rw [substreamRate_def, hu' k.1 k.2 T hT i,
      sinr_lmmseCombiner_eq_inv_mmse_sub_one (H k.1) S t hN0 w' hT_mc i]
    ring_nf
  linarith

/-- Single-step objective monotonicity of the alternating LMMSE–SCA iteration (Algorithm 1):
updating `u_mid` to the LMMSE combiners of `w`, linearizing at
`tBar k T i = log_2((mmse(w))⁻¹)`, solving the convex SCA subproblem Eq. `(9)` for
`(w', r_c', r', tRate')`, and updating `u'` to the LMMSE combiners of `w'` satisfies
`worstCaseSumRate ... w u ≤ r_c' ≤ worstCaseSumRate ... w' u'`. -/
theorem algorithm1_step_monotone {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (t : ℕ)
    (hG : ∀ k ∈ S, (desiredGroups S t k).Nonempty)
    {P_T N0 : ℝ} (hN0 : 0 < N0)
    {w w' : TxBeamformers K L q} (hw : totalTxPower S t w ≤ P_T)
    (u u_mid u' : RxCombiners K G q)
    (hu_mid : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      u_mid k T i = lmmseCombiner (H k) S t N0 w T i)
    (hu' : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      u' k T i = lmmseCombiner (H k) S t N0 w' T i)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (htBar : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      tBar k T i = Real.logb 2 ((mmse (H k) S t N0 w T i)⁻¹))
    {r_c' : ℝ} {r' : Fin K → Fin q → ℝ} {tRate' : Fin K → Finset (Fin K) → Fin q → ℝ}
    (hSca : IsScaEpigraphFeasible H S t P_T N0 tBar w' u_mid r_c' r' tRate')
    (hOpt : ∀ w'' r_c'' r'' tRate'',
      IsScaEpigraphFeasible H S t P_T N0 tBar w'' u_mid r_c'' r'' tRate'' → r_c'' ≤ r_c') :
    worstCaseSumRate H S hS t hG N0 w u ≤ r_c' ∧
      r_c' ≤ worstCaseSumRate H S hS t hG N0 w' u' := by
  refine ⟨?_, r_c_le_worstCaseSumRate_of_isScaEpigraphFeasible H S hS t hG hN0 tBar w' u_mid u'
    hu' hSca⟩
  let r_mid : Fin K → Fin q → ℝ := fun k i ↦
    if hk : k ∈ S then
      (desiredGroups S t k).inf' (hG k hk) fun T ↦
        substreamRate (H k) S t N0 w T i (u_mid k T i)
    else 0
  let r_c_mid : ℝ := worstCaseSumRate H S hS t hG N0 w u_mid
  have hEpi_mid : IsEpigraphFeasible H S t P_T N0 w u_mid r_c_mid r_mid tBar := by
    refine ⟨hw, ?_, ?_⟩
    · intro k hk
      dsimp only [r_c_mid, r_mid]
      rw [worstCaseSumRate_def]
      refine (Finset.inf'_le (f := fun k' : {x // x ∈ S} ↦ ∑ i : Fin q,
        (desiredGroups S t k'.1).inf' (hG k'.1 k'.2) fun T ↦
          substreamRate (H k'.1) S t N0 w T i (u_mid k'.1 T i))
        (Finset.mem_attach S ⟨k, hk⟩)).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [dite_eq_left hk]
    · intro k hk T hT i
      have hT_mc : T ∈ multicastGroups S t := (mem_desiredGroups.mp hT).1
      have hrate_eq : substreamRate (H k) S t N0 w T i (u_mid k T i) = tBar k T i := by
        rw [substreamRate_def, hu_mid k hk T hT i,
          sinr_lmmseCombiner_eq_inv_mmse_sub_one (H k) S t hN0 w hT_mc i, htBar k hk T hT i]
        ring_nf
      refine ⟨?_, ?_⟩
      · dsimp only [r_mid]
        rw [dite_eq_left hk, ← hrate_eq]
        exact Finset.inf'_le _ hT
      · rw [hu_mid k hk T hT i, htBar k hk T hT i, ← mmse_def]
        have hm_pos : 0 < mmse (H k) S t N0 w T i := mmse_pos (H k) S t hN0 w T i
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hm_pos), inv_inv]
  have hSca_mid : IsScaEpigraphFeasible H S t P_T N0 tBar w u_mid r_c_mid r_mid tBar :=
    isScaEpigraphFeasible_self H S t P_T N0 w u_mid r_c_mid r_mid tBar hEpi_mid
  exact (worstCaseSumRate_le_lmmse H S hS t hG hN0 w u u_mid hu_mid).trans
    (hOpt w r_c_mid r_mid tBar hSca_mid)

end Papers.arxiv_2312_02839
