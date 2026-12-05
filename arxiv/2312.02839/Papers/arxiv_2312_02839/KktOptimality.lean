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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKT Sufficiency, Lemma 1 Updates, and Algorithm 2 Dual Properties (`arXiv:2312.02839v1`)

Formalization of Lagrangian strong duality and KKT primal optimality for the convex SCA
subproblem (Eqs. `(9)`–`(10)`), Lemma 1 (, Eqs. `(11)`–`(16)`), and the
projected subgradient ascent and user-level dual normalization properties in Eqs. `(17)`–`(18)`
and Algorithm 2 of Mohammad NaseriTehrani, MohammadJavad Salehi, and Antti Tölli,
*Low-complexity Linear Multicast Beamforming for Cache-aided MIMO Communications*
(`arXiv:2312.02839v1`), under standard Lean axioms.

## Main declarations

- **Convex SCA Subproblem Duality & KKT Sufficiency (`Eqs. 9–10`)**:
  `Papers.arxiv_2312_02839.scaLagrangian_le_neg_rc_of_feasible`,
  `Papers.arxiv_2312_02839.scaLagrangian_eq_neg_rc_of_isKktStationary`,
  `Papers.arxiv_2312_02839.scaLagrangian_le_of_isKktStationary`,
  `Papers.arxiv_2312_02839.kkt_primal_optimal_of_isKktStationary`.
- **Lemma 1 Closed-Form KKT Updates & Uplink–Downlink Power Duality (`Eqs. 11–16`)**:
  `Papers.arxiv_2312_02839.kktPrecoderMatrix_isHermitian`,
  `Papers.arxiv_2312_02839.kktPrecoderMatrix_posDef`,
  `Papers.arxiv_2312_02839.isUnit_kktPrecoderMatrix`,
  `Papers.arxiv_2312_02839.kkt_beamformer_eq_inv_mulVec`,
  `Papers.arxiv_2312_02839.kkt_dual_v_sum_eq_zeta`,
  `Papers.arxiv_2312_02839.kkt_total_dual_v_sum_eq_one`,
  `Papers.arxiv_2312_02839.kkt_lambda_eq_of_tight`,
  `Papers.arxiv_2312_02839.kkt_stream_rate_eq`,
  `Papers.arxiv_2312_02839.kkt_common_rate_eq`,
  `Papers.arxiv_2312_02839.kkt_power_multiplier_mul_power_eq`,
  `Papers.arxiv_2312_02839.kkt_power_multiplier_eq`.
- **Subgradient Ascent & Algorithm 2 Normalization (`Eqs. 17–18`, Algorithm 2)**:
  `Papers.arxiv_2312_02839.subgradientV_eq_lagrangian_coeff`,
  `Papers.arxiv_2312_02839.subgradientV_eq_rc_add_logb`,
  `Papers.arxiv_2312_02839.projectedSubgradientStep_nonneg`,
  `Papers.arxiv_2312_02839.projectedSubgradientStep_fixed_point_iff`,
  `Papers.arxiv_2312_02839.normalizeUserDualWeights_nonneg`,
  `Papers.arxiv_2312_02839.normalizeUserDualWeights_sum_eq_one`.

## Source correspondence

- `Multi-Group_Multicast_Communication_in_Coded_caching.tex`
  (`arXiv:2312.02839v1`, Section III):
  - Eqs. `(9)`–`(10)`:
    `scaLagrangian_le_neg_rc_of_feasible`, `scaLagrangian_eq_neg_rc_of_isKktStationary`,
    `scaLagrangian_le_of_isKktStationary`, `kkt_primal_optimal_of_isKktStationary`.
  - Lemma 1:
    - Eq. `(11)`: `kktPrecoderMatrix_isHermitian`,
      `kktPrecoderMatrix_posDef`, `isUnit_kktPrecoderMatrix`, `kkt_beamformer_eq_inv_mulVec`.
    - Eq. `(12)`: `kkt_stream_rate_eq`.
    - Eq. `(13)`: `kkt_common_rate_eq`.
    - Eq. `(14)`: `kkt_dual_v_sum_eq_zeta`,
      `kkt_total_dual_v_sum_eq_one`.
    - Eq. `(15)`: `kkt_lambda_eq_of_tight`.
    - Eq. `(16)`: `kkt_power_multiplier_mul_power_eq`,
      `kkt_power_multiplier_eq`.
  - Eqs. `(17)`–`(18)`:
    `subgradientV_eq_lagrangian_coeff`, `subgradientV_eq_rc_add_logb`,
    `projectedSubgradientStep_nonneg`, `projectedSubgradientStep_fixed_point_iff`.
- `SIMULATION_RESULTS.tex` (`arXiv:2312.02839v1`, Algorithm 2):
  - Algorithm 2 (, Step 8): `normalizeUserDualWeights_nonneg`,
    `normalizeUserDualWeights_sum_eq_one`.
-/

public section

namespace Papers.arxiv_2312_02839

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Private Linear Algebra and Summation Helpers -/

private lemma inner_re_symm {L : ℕ} (x y : EuclideanSpace ℂ (Fin L)) :
    RCLike.re (inner ℂ x y) = RCLike.re (inner ℂ y x) := by
  rw [← inner_conj_symm, RCLike.conj_re]

private lemma rclike_re_ofReal (r : ℝ) : RCLike.re (r : ℂ) = r := by
  simp

private lemma rclike_re_ofReal_mul (r : ℝ) (z : ℂ) :
    RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
  simp

private lemma norm_sq_eq_re_inner_self {L : ℕ} (x : EuclideanSpace ℂ (Fin L)) :
    ‖x‖ ^ 2 = RCLike.re (inner ℂ x x) := by
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]

private lemma norm_add_sq_inner {L : ℕ} (a b : EuclideanSpace ℂ (Fin L)) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (inner ℂ a b) + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_re_inner_self, norm_sq_eq_re_inner_self, norm_sq_eq_re_inner_self,
    inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
    inner_re_symm b a]
  ring

private lemma norm_sq_diff_ge_two_re_inner {L : ℕ} (w w' : EuclideanSpace ℂ (Fin L)) :
    2 * RCLike.re (inner ℂ (w' - w) w) ≤ ‖w'‖ ^ 2 - ‖w‖ ^ 2 := by
  have hw' : w' = w + (w' - w) := (add_sub_cancel w w').symm
  have hsq : ‖w'‖ ^ 2 = ‖w‖ ^ 2 + 2 * RCLike.re (inner ℂ w (w' - w)) + ‖w' - w‖ ^ 2 := by
    conv_lhs => rw [hw']
    exact norm_add_sq_inner w (w' - w)
  have hnonneg : 0 ≤ ‖w' - w‖ ^ 2 := sq_nonneg _
  rw [inner_re_symm (w' - w) w]
  linarith

private lemma norm_add_sq_complex (z δ : ℂ) :
    ‖z + δ‖ ^ 2 = ‖z‖ ^ 2 + 2 * RCLike.re (star z * δ) + ‖δ‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma norm_sq_complex_diff_ge_two_re (z z' : ℂ) :
    2 * RCLike.re (star z * (z' - z)) ≤ ‖z'‖ ^ 2 - ‖z‖ ^ 2 := by
  have hz' : z' = z + (z' - z) := (add_sub_cancel z z').symm
  have hsq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 + 2 * RCLike.re (star z * (z' - z)) + ‖z' - z‖ ^ 2 := by
    conv_lhs => rw [hz']
    exact norm_add_sq_complex z (z' - z)
  have hnonneg : 0 ≤ ‖z' - z‖ ^ 2 := sq_nonneg _
  linarith

private lemma inner_conjTranspose_left {G L : ℕ} (A : Matrix (Fin G) (Fin L) ℂ)
    (x : EuclideanSpace ℂ (Fin L)) (y : EuclideanSpace ℂ (Fin G)) :
    inner ℂ x (A.conjTranspose.toEuclideanLin y) = inner ℂ (A.toEuclideanLin x) y := by
  have hadj : A.conjTranspose.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin :=
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [hadj]
  exact LinearMap.adjoint_inner_right A.toEuclideanLin x y

private lemma inner_outerSelf_right {L : ℕ} (x v y : EuclideanSpace ℂ (Fin L)) :
    inner ℂ x ((outerSelf v).toEuclideanLin y) = inner ℂ x v * inner ℂ v y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, outerSelf_apply, Pi.star_apply,
    RCLike.star_def]
  calc
    ∑ r : Fin L, (∑ c : Fin L, v r * starRingEnd ℂ (v c) * y c) * starRingEnd ℂ (x r)
        = ∑ r : Fin L, ∑ c : Fin L,
            (v r * starRingEnd ℂ (x r)) * (y c * starRingEnd ℂ (v c)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
    _ = (∑ r : Fin L, v r * starRingEnd ℂ (x r)) *
          (∑ c : Fin L, y c * starRingEnd ℂ (v c)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]

private lemma re_star_inner_mul_inner_eq {G L : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (u : EuclideanSpace ℂ (Fin G)) (x y : EuclideanSpace ℂ (Fin L)) :
    RCLike.re (star (inner ℂ u (H_k.toEuclideanLin y)) * inner ℂ u (H_k.toEuclideanLin x)) =
      RCLike.re (inner ℂ x
        ((outerSelf (H_k.conjTranspose.toEuclideanLin u)).toEuclideanLin y)) := by
  have h1 : inner ℂ (H_k.conjTranspose.toEuclideanLin u) y = inner ℂ u (H_k.toEuclideanLin y) := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [inner_outerSelf_right, inner_conjTranspose_left, h1,
    ← inner_conj_symm (H_k.toEuclideanLin x) u, ← RCLike.conj_re]
  congr 1
  simp [RCLike.star_def, mul_comm]

private lemma sum_desiredGroups_eq_sum_multicastGroups {K : ℕ} {α : Type*} [AddCommMonoid α]
    (S : Finset (Fin K)) (t : ℕ) (f : Fin K → Finset (Fin K) → α) :
    (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, f k T) =
      ∑ T ∈ multicastGroups S t, ∑ k ∈ T, f k T := by
  calc
    (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, f k T)
        = ∑ k ∈ S, ∑ T ∈ multicastGroups S t, if k ∈ T then f k T else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [desiredGroups_def, Finset.sum_filter]
    _ = ∑ T ∈ multicastGroups S t, ∑ k ∈ S, if k ∈ T then f k T else 0 :=
          Finset.sum_comm
    _ = ∑ T ∈ multicastGroups S t, ∑ k ∈ T, f k T := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun hk ↦ ⟨(mem_multicastGroups.mp hT).1 hk, hk⟩⟩

private lemma outerSelf_isHermitian_L {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) :
    (outerSelf v).IsHermitian := by
  ext r c
  simp [Matrix.conjTranspose_apply, outerSelf_apply, mul_comm]

private lemma sum_finset_isHermitian_L {α : Type*} {L : ℕ}
    {s : Finset α} {f : α → Matrix (Fin L) (Fin L) ℂ} (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma toEuclideanLin_add_apply_L {L : ℕ} (A B : Matrix (Fin L) (Fin L) ℂ)
    (v : EuclideanSpace ℂ (Fin L)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  rw [map_add, LinearMap.add_apply]

private lemma toEuclideanLin_sum_apply_L {α : Type*} {L : ℕ} (s : Finset α)
    (f : α → Matrix (Fin L) (Fin L) ℂ) (v : EuclideanSpace ℂ (Fin L)) :
    (∑ a ∈ s, f a).toEuclideanLin v = ∑ a ∈ s, (f a).toEuclideanLin v := by
  rw [map_sum, LinearMap.sum_apply]

private lemma toEuclideanLin_smul_apply_L {L : ℕ} (c : ℂ) (A : Matrix (Fin L) (Fin L) ℂ)
    (v : EuclideanSpace ℂ (Fin L)) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  rw [map_smul, LinearMap.smul_apply]

private lemma toEuclideanLin_smul_one_apply_L {L : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin L)) :
    (c • (1 : Matrix (Fin L) (Fin L) ℂ)).toEuclideanLin v = c • v := by
  ext l
  simp [Matrix.toEuclideanLin]

private lemma inner_hermitian_symm_L {L : ℕ} {A : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.IsHermitian) (x y : EuclideanSpace ℂ (Fin L)) :
    inner ℂ x (A.toEuclideanLin y) = inner ℂ (A.toEuclideanLin x) y := by
  have hadj : A.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  conv_lhs => rw [hadj]
  exact LinearMap.adjoint_inner_right A.toEuclideanLin x y

private lemma inner_hermitian_self_im_L {L : ℕ} {A : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℂ (Fin L)) :
    (inner ℂ v (A.toEuclideanLin v)).im = 0 := by
  have hconj : starRingEnd ℂ (inner ℂ v (A.toEuclideanLin v)) =
      inner ℂ v (A.toEuclideanLin v) := by
    rw [inner_conj_symm, inner_hermitian_symm_L hA]
  have him : -(inner ℂ v (A.toEuclideanLin v)).im = (inner ℂ v (A.toEuclideanLin v)).im := by
    simpa only [Complex.conj_im] using congrArg Complex.im hconj
  linarith

private lemma inner_kktPrecoderMatrix_eq {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ) (mu : ℝ) (u : RxCombiners K G q)
    (v : EuclideanSpace ℂ (Fin L)) :
    RCLike.re (inner ℂ v ((kktPrecoderMatrix H S t lam mu u).toEuclideanLin v)) =
      (∑ k ∈ S, ∑ Tbar ∈ desiredGroups S t k, ∑ j : Fin q,
        lam k Tbar j * ‖inner ℂ v ((H k).conjTranspose.toEuclideanLin (u k Tbar j))‖ ^ 2) +
        mu * ‖v‖ ^ 2 := by
  rw [kktPrecoderMatrix_def]
  rw [toEuclideanLin_add_apply_L, toEuclideanLin_sum_apply_L, toEuclideanLin_smul_one_apply_L,
    inner_add_right, map_add, inner_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toEuclideanLin_sum_apply_L, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
    rw [toEuclideanLin_sum_apply_L, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanLin_smul_apply_L, inner_smul_right, inner_outerSelf_toEuclideanLin,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, rclike_re_ofReal]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← map_pow,
      rclike_re_ofReal_mul, RCLike.ofReal_re]

private lemma inner_rxCovMatrix_eq {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (u : EuclideanSpace ℂ (Fin G)) :
    RCLike.re (inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u)) =
      (∑ T ∈ multicastGroups S t, ∑ i : Fin q, ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2) +
        N0 * ‖u‖ ^ 2 := by
  rw [rxCovMatrix_def, toEuclideanLin_add_apply_L, toEuclideanLin_sum_apply_L,
    toEuclideanLin_smul_one_apply_L, inner_add_right, map_add, inner_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [toEuclideanLin_sum_apply_L, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_outerSelf_toEuclideanLin, ← Complex.ofReal_pow, rclike_re_ofReal]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← map_pow,
      rclike_re_ofReal_mul, RCLike.ofReal_re]

private lemma norm_sub_one_sq_complex (z : ℂ) :
    ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * RCLike.re z + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  simp only [RCLike.re_eq_complex_re, map_one, mul_one]
  ring

private lemma mse_eq_quadForm {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    (u : EuclideanSpace ℂ (Fin G)) :
    mse H_k S t N0 w T i u =
      RCLike.re (inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u)) -
        2 * RCLike.re (inner ℂ u (H_k.toEuclideanLin (w T i))) + 1 := by
  rw [mse_def, interferenceNoisePower_def, inner_rxCovMatrix_eq, norm_sub_one_sq_complex]
  have hmem : (T, i) ∈ multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q)) :=
    Finset.mem_product.mpr ⟨hT, Finset.mem_univ i⟩
  have herase :
      ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2 +
        (∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
          ‖inner ℂ u (H_k.toEuclideanLin (w p.1 p.2))‖ ^ 2) =
      ∑ T' ∈ multicastGroups S t, ∑ j : Fin q,
        ‖inner ℂ u (H_k.toEuclideanLin (w T' j))‖ ^ 2 := by
    rw [Finset.add_sum_erase (s := multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q)))
      (f := fun p ↦ ‖inner ℂ u (H_k.toEuclideanLin (w p.1 p.2))‖ ^ 2) hmem, Finset.sum_product]
  linarith

private lemma rxCovMatrix_isHermitian_priv {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q) :
    (rxCovMatrix H_k S t N0 w).IsHermitian := by
  rw [rxCovMatrix_def]
  refine (sum_finset_isHermitian_L fun T _ ↦ sum_finset_isHermitian_L fun i _ ↦
    outerSelf_isHermitian_L _).add ?_
  have hN : IsSelfAdjoint (N0 : ℂ) := by
    rw [IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal]
  exact Matrix.isHermitian_one.smul hN

private lemma rxCovMatrix_posDef_priv {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q) :
    (rxCovMatrix H_k S t N0 w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (rxCovMatrix_isHermitian_priv H_k S t N0 w) ?_
  intro x hx
  let u : EuclideanSpace ℂ (Fin G) := WithLp.toLp 2 x
  have hu : u ≠ 0 := by
    intro h0
    apply hx
    exact congrArg WithLp.ofLp h0
  have hinner : star x ⬝ᵥ (rxCovMatrix H_k S t N0 w).mulVec x =
      inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u) := by
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
  rw [hinner, Complex.lt_def]
  refine ⟨?_, (inner_hermitian_self_im_L (rxCovMatrix_isHermitian_priv H_k S t N0 w) u).symm⟩
  change 0 < RCLike.re (inner ℂ u ((rxCovMatrix H_k S t N0 w).toEuclideanLin u))
  rw [inner_rxCovMatrix_eq]
  have hsum : 0 ≤ ∑ T ∈ multicastGroups S t, ∑ i : Fin q,
      ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hunorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hnoise : 0 < N0 * ‖u‖ ^ 2 := mul_pos hN0 hunorm
  linarith

private lemma rxCovMatrix_mulVec_lmmseCombiner {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) {N0 : ℝ} (hN0 : 0 < N0) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) :
    (rxCovMatrix H_k S t N0 w).toEuclideanLin (lmmseCombiner H_k S t N0 w T i) =
      H_k.toEuclideanLin (w T i) := by
  rw [lmmseCombiner_def]
  have hunit : IsUnit (rxCovMatrix H_k S t N0 w) :=
    (rxCovMatrix_posDef_priv H_k S t hN0 w).isUnit
  have hdet : IsUnit (rxCovMatrix H_k S t N0 w).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : rxCovMatrix H_k S t N0 w * (rxCovMatrix H_k S t N0 w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  ext g
  have hmv : (rxCovMatrix H_k S t N0 w).mulVec
      ((rxCovMatrix H_k S t N0 w)⁻¹.mulVec (H_k.mulVec (w T i).ofLp)) =
      H_k.mulVec (w T i).ofLp := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmv g

/-! ### 1. Convex SCA Subproblem Strong Duality & KKT Sufficiency (`Eqs. 9–10`) -/

/-- Weak duality upper bound `ℒ(dual, w', u, r_c', r', t') ≤ -r_c'` for any nonnegative dual
multipliers and any SCA-epigraph-feasible primal point `(w', r_c', r', t')` in Eqs. `(9)`–`(10)`.
-/
theorem scaLagrangian_le_neg_rc_of_feasible {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (hlam : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q, 0 ≤ dual.lam k T i)
    (hzeta : ∀ k ∈ S, 0 ≤ dual.zeta k)
    (hv : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q, 0 ≤ dual.v k T i)
    (hmu : 0 ≤ dual.mu)
    (w' : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c' : ℝ) (r' : Fin K → Fin q → ℝ) (tRate' : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hFeas : IsScaEpigraphFeasible H S t P_T N0 tBar w' u r_c' r' tRate') :
    scaLagrangian H S t P_T N0 tBar dual w' u r_c' r' tRate' ≤ -r_c' := by
  rcases hFeas with ⟨hp, hrc, hsub⟩
  rw [scaLagrangian_def]
  have h1 : dual.mu * (totalTxPower S t w' - P_T) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hmu (sub_nonpos.mpr hp)
  have h2 : ∑ k ∈ S, dual.zeta k * (r_c' - ∑ i : Fin q, r' k i) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦
      mul_nonpos_of_nonneg_of_nonpos (hzeta k hk) (sub_nonpos.mpr (hrc k hk))
  have h3 : ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
      dual.v k T i * (r' k i - tRate' k T i) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ Finset.sum_nonpos fun T hT ↦ Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hv k hk T hT i) (sub_nonpos.mpr (hsub k hk T hT i).1)
  have h4 : ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
      dual.lam k T i *
        (mse (H k) S t N0 w' T i (u k T i) - scaTangent (tBar k T i) (tRate' k T i)) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ Finset.sum_nonpos fun T hT ↦ Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam k hk T hT i) (sub_nonpos.mpr (hsub k hk T hT i).2)
  linarith

/-- Zero duality gap at a KKT point: `ℒ(dual, w, u, r_c, r, t) = -r_c` by complementary
slackness. -/
theorem scaLagrangian_eq_neg_rc_of_isKktStationary {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate) :
    scaLagrangian H S t P_T N0 tBar dual w u r_c r tRate = -r_c := by
  rw [scaLagrangian_def]
  have h2 : ∑ k ∈ S, dual.zeta k * (r_c - ∑ i : Fin q, r k i) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hKkt.comp_zeta k hk
  have h3 : ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
      dual.v k T i * (r k i - tRate k T i) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun T hT ↦ Finset.sum_eq_zero fun i _ ↦
      hKkt.comp_v k hk T hT i
  have h4 : ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
      dual.lam k T i *
        (mse (H k) S t N0 w T i (u k T i) - scaTangent (tBar k T i) (tRate k T i)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun T hT ↦ Finset.sum_eq_zero fun i _ ↦
      hKkt.comp_lam k hk T hT i
  rw [hKkt.comp_power, h2, h3, h4]
  ring

private lemma mse_diff_ge_linear {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w w' : TxBeamformers K L q)
    {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q)
    (u : EuclideanSpace ℂ (Fin G)) :
    (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
      2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
        ((outerSelf (H_k.conjTranspose.toEuclideanLin u)).toEuclideanLin (w Tbar j)))) -
    2 * RCLike.re (inner ℂ (w' T i - w T i) (H_k.conjTranspose.toEuclideanLin u)) ≤
      mse H_k S t N0 w' T i u - mse H_k S t N0 w T i u := by
  rw [mse_eq_quadForm H_k S t N0 w' hT i u, mse_eq_quadForm H_k S t N0 w hT i u,
    inner_rxCovMatrix_eq H_k S t N0 w' u, inner_rxCovMatrix_eq H_k S t N0 w u]
  have hsum_ge :
      (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
          ((outerSelf (H_k.conjTranspose.toEuclideanLin u)).toEuclideanLin (w Tbar j)))) ≤
      (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        ‖inner ℂ u (H_k.toEuclideanLin (w' Tbar j))‖ ^ 2) -
      (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        ‖inner ℂ u (H_k.toEuclideanLin (w Tbar j))‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Tbar _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← re_star_inner_mul_inner_eq, map_sub, inner_sub_right]
    exact norm_sq_complex_diff_ge_two_re
      (inner ℂ u (H_k.toEuclideanLin (w Tbar j)))
      (inner ℂ u (H_k.toEuclideanLin (w' Tbar j)))
  have hlin_eq :
      RCLike.re (inner ℂ u (H_k.toEuclideanLin (w' T i))) -
        RCLike.re (inner ℂ u (H_k.toEuclideanLin (w T i))) =
      RCLike.re (inner ℂ (w' T i - w T i) (H_k.conjTranspose.toEuclideanLin u)) := by
    rw [← map_sub, ← inner_sub_right, ← map_sub, inner_conjTranspose_left, inner_re_symm]
  linarith

private lemma lagrangian_w_part_diff_ge_zero {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w w' : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate) :
    0 ≤ dual.mu * (totalTxPower S t w' - totalTxPower S t w) +
      ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i *
          (mse (H k) S t N0 w' T i (u k T i) - mse (H k) S t N0 w T i (u k T i)) := by
  have hpow :
      2 * dual.mu * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j) (w Tbar j)) ≤
      dual.mu * (totalTxPower S t w' - totalTxPower S t w) := by
    rw [totalTxPower_def, totalTxPower_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun Tbar _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle := norm_sq_diff_ge_two_re_inner (w Tbar j) (w' Tbar j)
    nlinarith [hKkt.mu_nonneg]
  have hmse :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.lam k T i *
        ((∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
            ((outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
              (w Tbar j)))) -
        2 * RCLike.re (inner ℂ (w' T i - w T i)
          ((H k).conjTranspose.toEuclideanLin (u k T i))))) ≤
      ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i *
          (mse (H k) S t N0 w' T i (u k T i) - mse (H k) S t N0 w T i (u k T i)) := by
    refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun T hT ↦
      Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (mse_diff_ge_linear (H k) S t N0 w w' (mem_desiredGroups.mp hT).1 i (u k T i))
      (hKkt.lam_nonneg k hk T hT i)
  have hgram :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.lam k T i *
        ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
            ((outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
              (w Tbar j)))) =
      2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
          ((∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
            (dual.lam k T i : ℂ) •
              outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
            (w Tbar j))) := by
    let f : Fin K → Finset (Fin K) → Fin q → Finset (Fin K) → Fin q → ℝ :=
      fun k T i Tbar j ↦ dual.lam k T i * (2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
        ((outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin (w Tbar j))))
    have hrhs_expand :
        (2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
            ((∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
              (dual.lam k T i : ℂ) •
                outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
              (w Tbar j)))) =
        ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f k T i Tbar j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [toEuclideanLin_sum_apply_L, inner_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toEuclideanLin_sum_apply_L, inner_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [toEuclideanLin_sum_apply_L, inner_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toEuclideanLin_smul_apply_L, inner_smul_right, rclike_re_ofReal_mul]
      dsimp only [f]
      ring
    rw [hrhs_expand]
    simp_rw [Finset.mul_sum]
    change (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q, f k T i Tbar j) =
      ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f k T i Tbar j
    calc
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
          ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q, f k T i Tbar j)
          = ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ Tbar ∈ multicastGroups S t,
              ∑ i : Fin q, ∑ j : Fin q, f k T i Tbar j := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T _ ↦ Finset.sum_comm
      _ = ∑ k ∈ S, ∑ Tbar ∈ multicastGroups S t, ∑ T ∈ desiredGroups S t k,
            ∑ i : Fin q, ∑ j : Fin q, f k T i Tbar j := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ Tbar ∈ multicastGroups S t, ∑ k ∈ S, ∑ T ∈ desiredGroups S t k,
            ∑ i : Fin q, ∑ j : Fin q, f k T i Tbar j := Finset.sum_comm
      _ = ∑ Tbar ∈ multicastGroups S t, ∑ k ∈ S, ∑ T ∈ desiredGroups S t k,
            ∑ j : Fin q, ∑ i : Fin q, f k T i Tbar j := by
            refine Finset.sum_congr rfl fun Tbar _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun T _ ↦ Finset.sum_comm
      _ = ∑ Tbar ∈ multicastGroups S t, ∑ k ∈ S, ∑ j : Fin q,
            ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f k T i Tbar j := by
            refine Finset.sum_congr rfl fun Tbar _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_comm
      _ = ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q, ∑ k ∈ S,
            ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f k T i Tbar j := by
            refine Finset.sum_congr rfl fun Tbar _ ↦ Finset.sum_comm
  have hlin :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.lam k T i *
        (2 * RCLike.re (inner ℂ (w' T i - w T i)
          ((H k).conjTranspose.toEuclideanLin (u k T i))))) =
      2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j) (kktPrecoderVector H dual.lam u Tbar j)) := by
    rw [sum_desiredGroups_eq_sum_multicastGroups S t (fun k T ↦ ∑ i : Fin q,
      dual.lam k T i * (2 * RCLike.re (inner ℂ (w' T i - w T i)
        ((H k).conjTranspose.toEuclideanLin (u k T i)))))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kktPrecoderVector_def]
    rw [inner_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, rclike_re_ofReal_mul]
    ring
  have hstat_zero :
      2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
          ((kktPrecoderMatrix H S t dual.lam dual.mu u).toEuclideanLin (w Tbar j) -
            kktPrecoderVector H dual.lam u Tbar j)) = 0 := by
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun Tbar hTbar ↦
      Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [hKkt.stat_w Tbar hTbar j, sub_self, inner_zero_right, map_zero]
  have hcombine :
      2 * dual.mu * (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j) (w Tbar j))) +
      (2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
          ((∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
            (dual.lam k T i : ℂ) •
              outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
            (w Tbar j)))) -
      (2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j) (kktPrecoderVector H dual.lam u Tbar j))) =
      2 * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
          ((kktPrecoderMatrix H S t dual.lam dual.mu u).toEuclideanLin (w Tbar j) -
            kktPrecoderVector H dual.lam u Tbar j)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kktPrecoderMatrix_def]
    rw [toEuclideanLin_add_apply_L, toEuclideanLin_smul_one_apply_L, inner_sub_right,
      inner_add_right, inner_smul_right, map_sub, map_add, rclike_re_ofReal_mul]
    ring
  have hsplit :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.lam k T i *
        ((∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
            ((outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
              (w Tbar j)))) -
        2 * RCLike.re (inner ℂ (w' T i - w T i)
          ((H k).conjTranspose.toEuclideanLin (u k T i))))) =
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.lam k T i *
        ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          2 * RCLike.re (inner ℂ (w' Tbar j - w Tbar j)
            ((outerSelf ((H k).conjTranspose.toEuclideanLin (u k T i))).toEuclideanLin
              (w Tbar j)))) -
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.lam k T i *
        (2 * RCLike.re (inner ℂ (w' T i - w T i)
          ((H k).conjTranspose.toEuclideanLin (u k T i))))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

private lemma lagrangian_affine_part_diff_eq_zero {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c r_c' : ℝ) (r r' : Fin K → Fin q → ℝ) (tRate tRate' : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate) :
    -(r_c' - r_c) +
      (∑ k ∈ S, dual.zeta k * ((r_c' - r_c) - ∑ i : Fin q, (r' k i - r k i))) +
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.v k T i * ((r' k i - r k i) - (tRate' k T i - tRate k T i))) -
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * (scaSlope (tBar k T i) * (tRate' k T i - tRate k T i))) = 0 := by
  have hrc_sum : ∑ k ∈ S, dual.zeta k * (r_c' - r_c) = r_c' - r_c := by
    rw [← Finset.sum_mul, hKkt.stat_rc, one_mul]
  have hr_sum :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i * (r' k i - r k i)) =
      ∑ k ∈ S, dual.zeta k * ∑ i : Fin q, (r' k i - r k i) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hKkt.stat_r k hk i]
  have ht_sum :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.v k T i * (tRate' k T i - tRate k T i)) +
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * (scaSlope (tBar k T i) * (tRate' k T i - tRate k T i))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hst := hKkt.stat_t k hk T hT i
    calc
      dual.v k T i * (tRate' k T i - tRate k T i) +
          dual.lam k T i * (scaSlope (tBar k T i) * (tRate' k T i - tRate k T i))
          = (dual.v k T i + dual.lam k T i * scaSlope (tBar k T i)) *
              (tRate' k T i - tRate k T i) := by ring
      _ = 0 := by rw [hst, zero_mul]
  have hz_split :
      (∑ k ∈ S, dual.zeta k * ((r_c' - r_c) - ∑ i : Fin q, (r' k i - r k i))) =
      (∑ k ∈ S, dual.zeta k * (r_c' - r_c)) -
        ∑ k ∈ S, dual.zeta k * ∑ i : Fin q, (r' k i - r k i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hv_split :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.v k T i * ((r' k i - r k i) - (tRate' k T i - tRate k T i))) =
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i * (r' k i - r k i)) -
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.v k T i * (tRate' k T i - tRate k T i)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Global Lagrangian minimization over primal variables at a KKT point:
`ℒ(dual, w, u, r_c, r, t) ≤ ℒ(dual, w', u, r_c', r', t')` for all `(w', r_c', r', t')`. -/
theorem scaLagrangian_le_of_isKktStationary {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (w' : TxBeamformers K L q) (r_c' : ℝ) (r' : Fin K → Fin q → ℝ)
    (tRate' : Fin K → Finset (Fin K) → Fin q → ℝ) :
    scaLagrangian H S t P_T N0 tBar dual w u r_c r tRate ≤
      scaLagrangian H S t P_T N0 tBar dual w' u r_c' r' tRate' := by
  have hw := lagrangian_w_part_diff_ge_zero H S t P_T N0 tBar dual w w' u r_c r tRate hKkt
  have haff := lagrangian_affine_part_diff_eq_zero H S t P_T N0 tBar dual w u r_c r_c' r r'
    tRate tRate' hKkt
  have hdiff :
      scaLagrangian H S t P_T N0 tBar dual w' u r_c' r' tRate' -
        scaLagrangian H S t P_T N0 tBar dual w u r_c r tRate =
      (dual.mu * (totalTxPower S t w' - totalTxPower S t w) +
        ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
          dual.lam k T i *
            (mse (H k) S t N0 w' T i (u k T i) - mse (H k) S t N0 w T i (u k T i))) +
      (-(r_c' - r_c) +
        (∑ k ∈ S, dual.zeta k * ((r_c' - r_c) - ∑ i : Fin q, (r' k i - r k i))) +
        (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
          dual.v k T i * ((r' k i - r k i) - (tRate' k T i - tRate k T i))) -
        (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
          dual.lam k T i * (scaSlope (tBar k T i) * (tRate' k T i - tRate k T i)))) := by
    simp only [scaLagrangian_def, scaTangent_def, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  linarith

/-- KKT sufficiency for the convex SCA subproblem Eq. `(9)`: every KKT stationary point
`(w, r_c, r, t)` attains the global maximum common rate `r_c' ≤ r_c` over all SCA-epigraph-feasible
tuples `(w', r_c', r', t')`. -/
theorem kkt_primal_optimal_of_isKktStationary {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (w' : TxBeamformers K L q) (r_c' : ℝ) (r' : Fin K → Fin q → ℝ)
    (tRate' : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hFeas : IsScaEpigraphFeasible H S t P_T N0 tBar w' u r_c' r' tRate') :
    r_c' ≤ r_c := by
  have h1 := scaLagrangian_eq_neg_rc_of_isKktStationary H S t P_T N0 tBar dual w u r_c r tRate hKkt
  have h2 := scaLagrangian_le_of_isKktStationary H S t P_T N0 tBar dual w u r_c r tRate hKkt
    w' r_c' r' tRate'
  have h3 := scaLagrangian_le_neg_rc_of_feasible H S t P_T N0 tBar dual
    hKkt.lam_nonneg hKkt.zeta_nonneg hKkt.v_nonneg hKkt.mu_nonneg w' u r_c' r' tRate' hFeas
  linarith

/-! ### 2. Lemma 1 Closed-Form KKT Updates & Uplink–Downlink Power Duality (`Eqs. 11–16`) -/

/-- The repaired KKT precoder Gram matrix in Eq. `(11)` is Hermitian. -/
theorem kktPrecoderMatrix_isHermitian {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ) (mu : ℝ) (u : RxCombiners K G q) :
    (kktPrecoderMatrix H S t lam mu u).IsHermitian := by
  rw [kktPrecoderMatrix_def]
  refine (sum_finset_isHermitian_L fun k _ ↦ sum_finset_isHermitian_L fun Tbar _ ↦
    sum_finset_isHermitian_L fun j _ ↦ ?_).add ?_
  · have hself : IsSelfAdjoint (lam k Tbar j : ℂ) := by
      rw [IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal]
    exact (outerSelf_isHermitian_L _).smul hself
  · have hmu_self : IsSelfAdjoint (mu : ℂ) := by
      rw [IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal]
    exact Matrix.isHermitian_one.smul hmu_self

/-- Whenever `0 < mu` and `lam ≥ 0`, the KKT precoder Gram matrix in Eq. `(11)` is Hermitian
positive definite. -/
theorem kktPrecoderMatrix_posDef {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ)
    {lam : Fin K → Finset (Fin K) → Fin q → ℝ}
    (hlam : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q, 0 ≤ lam k T i)
    {mu : ℝ} (hmu : 0 < mu) (u : RxCombiners K G q) :
    (kktPrecoderMatrix H S t lam mu u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (kktPrecoderMatrix_isHermitian H S t lam mu u) ?_
  intro x hx
  let v : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 x
  have hv : v ≠ 0 := by
    intro h0
    apply hx
    exact congrArg WithLp.ofLp h0
  have hinner : star x ⬝ᵥ (kktPrecoderMatrix H S t lam mu u).mulVec x =
      inner ℂ v ((kktPrecoderMatrix H S t lam mu u).toEuclideanLin v) := by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
  rw [hinner, Complex.lt_def]
  refine ⟨?_, (inner_hermitian_self_im_L (kktPrecoderMatrix_isHermitian H S t lam mu u) v).symm⟩
  change 0 < RCLike.re (inner ℂ v ((kktPrecoderMatrix H S t lam mu u).toEuclideanLin v))
  rw [inner_kktPrecoderMatrix_eq]
  have hsum : 0 ≤ ∑ k ∈ S, ∑ Tbar ∈ desiredGroups S t k, ∑ j : Fin q,
      lam k Tbar j * ‖inner ℂ v ((H k).conjTranspose.toEuclideanLin (u k Tbar j))‖ ^ 2 :=
    Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun Tbar hTbar ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hlam k hk Tbar hTbar j) (sq_nonneg _)
  have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hmuv : 0 < mu * ‖v‖ ^ 2 := mul_pos hmu hvnorm
  linarith

/-- Whenever `0 < mu` and `lam ≥ 0`, the KKT precoder Gram matrix in Eq. `(11)` is invertible
(`IsUnit`). -/
theorem isUnit_kktPrecoderMatrix {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ)
    {lam : Fin K → Finset (Fin K) → Fin q → ℝ}
    (hlam : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q, 0 ≤ lam k T i)
    {mu : ℝ} (hmu : 0 < mu) (u : RxCombiners K G q) :
    IsUnit (kktPrecoderMatrix H S t lam mu u) :=
  (kktPrecoderMatrix_posDef H S t hlam hmu u).isUnit

/-- Closed-form transmit beamformer update (Lemma 1, Eq. `(11)`): when `0 < dual.mu`, every KKT
beamformer `w T i` equals `(kktPrecoderMatrix ...)⁻¹ * kktPrecoderVector ...`. -/
theorem kkt_beamformer_eq_inv_mulVec {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (hmu : 0 < dual.mu) {T : Finset (Fin K)} (hT : T ∈ multicastGroups S t) (i : Fin q) :
    w T i =
      (kktPrecoderMatrix H S t dual.lam dual.mu u)⁻¹.toEuclideanLin
        (kktPrecoderVector H dual.lam u T i) := by
  rw [← hKkt.stat_w T hT i]
  set M := kktPrecoderMatrix H S t dual.lam dual.mu u
  have hunit : IsUnit M := isUnit_kktPrecoderMatrix H S t hKkt.lam_nonneg hmu u
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  ext l
  have hmv : M⁻¹.mulVec (M.mulVec (w T i).ofLp) = (w T i).ofLp := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using (congrFun hmv l).symm

/-- Repaired per-user dual weight sum identity (Lemma 1, Eq. `(14)`):
`(1 / q) ∑_{T ∈ 𝒮_k^S, i ∈ [q]} v_{k,T}^i = ζ_k` for each served user `k ∈ S`. -/
theorem kkt_dual_v_sum_eq_zeta {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    {k : Fin K} (hk : k ∈ S) (hq : q ≠ 0) :
    ((1 : ℝ) / (q : ℝ)) * ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i =
      dual.zeta k := by
  have hsum : (∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i) =
      (q : ℝ) * dual.zeta k := by
    rw [Finset.sum_comm]
    simp only [hKkt.stat_r k hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [hsum]
  field_simp

/-- Network-wide dual weight normalization identity (Lemma 1, Eq. `(14)` summed over `k ∈ S`):
`∑_{k ∈ S} (1 / q) ∑_{T ∈ 𝒮_k^S, i ∈ [q]} v_{k,T}^i = 1`. -/
theorem kkt_total_dual_v_sum_eq_one {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (hq : q ≠ 0) :
    ∑ k ∈ S, ((1 : ℝ) / (q : ℝ)) * ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i = 1 := by
  rw [Finset.sum_congr rfl fun k hk ↦ kkt_dual_v_sum_eq_zeta H S t P_T N0 tBar dual w u r_c r tRate
    hKkt hk hq]
  exact hKkt.stat_rc

/-- Closed-form MSE dual multiplier update (Lemma 1, Eq. `(15)`): when
`2^{-t̄_{k,T}^i} = ε_{k,T}^i`, stationarity `v_{k,T}^i + λ_{k,T}^i ᾱ_{k,T}^i = 0` yields
`λ_{k,T}^i = v_{k,T}^i / (ε_{k,T}^i ln 2)`. -/
theorem kkt_lambda_eq_of_tight {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    {k : Fin K} (hk : k ∈ S) {T : Finset (Fin K)} (hT : T ∈ desiredGroups S t k) (i : Fin q)
    (htight : (2 : ℝ) ^ (-tBar k T i) = mse (H k) S t N0 w T i (u k T i)) :
    dual.lam k T i =
      kktMultiplierLambda (dual.v k T i) (mse (H k) S t N0 w T i (u k T i)) := by
  have hstat := hKkt.stat_t k hk T hT i
  rw [scaSlope_def, htight] at hstat
  have hmse_pos : 0 < mse (H k) S t N0 w T i (u k T i) := by
    rw [← htight]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_ne : mse (H k) S t N0 w T i (u k T i) * Real.log 2 ≠ 0 :=
    (mul_pos hmse_pos hlog_pos).ne'
  rw [kktMultiplierLambda_def, eq_div_iff hden_ne]
  linarith

/-- Closed-form per-user sub-stream rate recovery (Lemma 1, Eq. `(12)`): when `0 < ζ_k` and
`2^{-t_{k,T}^i} = ε_{k,T}^i > 0`, complementary slackness `v_{k,T}^i (r_k^i - t_{k,T}^i) = 0` yields
`r_k^i = (∑_{T ∈ 𝒮_k^S} v_{k,T}^i log_2(ε_{k,T}^i⁻¹)) / (∑_{T ∈ 𝒮_k^S} v_{k,T}^i)`. -/
theorem kkt_stream_rate_eq {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    {k : Fin K} (hk : k ∈ S) (hzeta : 0 < dual.zeta k) (i : Fin q)
    (eps : Fin K → Finset (Fin K) → Fin q → ℝ)
    (heps : ∀ T ∈ desiredGroups S t k, 0 < eps k T i ∧ (2 : ℝ) ^ (-tRate k T i) = eps k T i) :
    r k i =
      (∑ T ∈ desiredGroups S t k, dual.v k T i * Real.logb 2 ((eps k T i)⁻¹)) /
        (∑ T ∈ desiredGroups S t k, dual.v k T i) := by
  have hden_eq : ∑ T ∈ desiredGroups S t k, dual.v k T i = dual.zeta k := hKkt.stat_r k hk i
  have hden_ne : ∑ T ∈ desiredGroups S t k, dual.v k T i ≠ 0 := by
    rw [hden_eq]
    exact hzeta.ne'
  have hnum : (∑ T ∈ desiredGroups S t k, dual.v k T i) * r k i =
      ∑ T ∈ desiredGroups S t k, dual.v k T i * Real.logb 2 ((eps k T i)⁻¹) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rcases heps T hT with ⟨heps_pos, hpow⟩
    have ht_eq : tRate k T i = Real.logb 2 ((eps k T i)⁻¹) := by
      have hlog : Real.logb 2 ((2 : ℝ) ^ (-tRate k T i)) = Real.logb 2 (eps k T i) :=
        congrArg (Real.logb 2) hpow
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      rw [Real.logb_inv]
      linarith
    have hcomp := hKkt.comp_v k hk T hT i
    rw [ht_eq] at hcomp
    linarith
  exact (eq_div_iff hden_ne).mpr (by rw [mul_comm]; exact hnum)

/-- Closed-form common rate recovery (Lemma 1, Eq. `(13)`): summing `ζ_k r_k^i` across `k ∈ S`
and `i : Fin q` expresses `r_c` directly in terms of `(ζ_k, v_{k,T}^i, ε_{k,T}^i)`. -/
theorem kkt_common_rate_eq {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (eps : Fin K → Finset (Fin K) → Fin q → ℝ)
    (heps : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      0 < eps k T i ∧ (2 : ℝ) ^ (-tRate k T i) = eps k T i) :
    r_c =
      ∑ k ∈ S, ∑ i : Fin q,
        (∑ T ∈ desiredGroups S t k, dual.zeta k * dual.v k T i * Real.logb 2 ((eps k T i)⁻¹)) /
          (∑ T ∈ desiredGroups S t k, dual.v k T i) := by
  have hrc : r_c = ∑ k ∈ S, ∑ i : Fin q, dual.zeta k * r k i := by
    calc
      r_c = (∑ k ∈ S, dual.zeta k) * r_c := by rw [hKkt.stat_rc, one_mul]
      _ = ∑ k ∈ S, dual.zeta k * r_c := Finset.sum_mul _ _ _
      _ = ∑ k ∈ S, dual.zeta k * ∑ i : Fin q, r k i := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hcomp := hKkt.comp_zeta k hk
            linarith
      _ = ∑ k ∈ S, ∑ i : Fin q, dual.zeta k * r k i := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  rw [hrc]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hz0 : dual.zeta k = 0
  · simp [hz0]
  · have hz_pos : 0 < dual.zeta k :=
      lt_of_le_of_ne (hKkt.zeta_nonneg k hk) (Ne.symm hz0)
    rw [kkt_stream_rate_eq H S t P_T N0 tBar dual w u r_c r tRate hKkt hk hz_pos i eps
      (fun T hT ↦ heps k hk T hT i), mul_div_assoc', Finset.mul_sum]
    refine congrArg (· / ∑ T ∈ desiredGroups S t k, dual.v k T i)
      (Finset.sum_congr rfl fun T _ ↦ by ring)

/-- Uplink–downlink power balance identity (Lemma 1, Eq. `(16)`): when `u` consists of the LMMSE
receive combiners of `w`, `μ ∑_{T,i} ‖w_T^i‖^2 = N0 ∑_{k,T,i} λ_{k,T}^i ‖u_{k,T}^i‖^2`. -/
theorem kkt_power_multiplier_mul_power_eq {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (hN0 : 0 < N0)
    (hu : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      u k T i = lmmseCombiner (H k) S t N0 w T i) :
    dual.mu * totalTxPower S t w =
      N0 * ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * ‖u k T i‖ ^ 2 := by
  have hstat_sum :
      (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w Tbar j)
          ((kktPrecoderMatrix H S t dual.lam dual.mu u).toEuclideanLin (w Tbar j)))) =
      ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w Tbar j) (kktPrecoderVector H dual.lam u Tbar j)) := by
    refine Finset.sum_congr rfl fun Tbar hTbar ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hKkt.stat_w Tbar hTbar j]
  have hlhs :
      (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w Tbar j)
          ((kktPrecoderMatrix H S t dual.lam dual.mu u).toEuclideanLin (w Tbar j)))) =
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          ‖inner ℂ (u k T i) ((H k).toEuclideanLin (w Tbar j))‖ ^ 2) +
        dual.mu * totalTxPower S t w := by
    simp_rw [inner_kktPrecoderMatrix_eq, Finset.sum_add_distrib]
    congr 1
    · let f : Finset (Fin K) → Fin q → Fin K → Finset (Fin K) → Fin q → ℝ :=
        fun Tbar j k T i ↦
          dual.lam k T i * ‖inner ℂ (w Tbar j) ((H k).conjTranspose.toEuclideanLin (u k T i))‖ ^ 2
      have hcomm :
          (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
            ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f Tbar j k T i) =
          ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
            ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q, f Tbar j k T i := by
        calc
          (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
              ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f Tbar j k T i)
              = ∑ Tbar ∈ multicastGroups S t, ∑ k ∈ S,
                  ∑ j : Fin q, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f Tbar j k T i := by
                refine Finset.sum_congr rfl fun Tbar _ ↦ Finset.sum_comm
          _ = ∑ k ∈ S, ∑ Tbar ∈ multicastGroups S t,
                ∑ j : Fin q, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f Tbar j k T i :=
                Finset.sum_comm
          _ = ∑ k ∈ S, ∑ Tbar ∈ multicastGroups S t,
                ∑ T ∈ desiredGroups S t k, ∑ j : Fin q, ∑ i : Fin q, f Tbar j k T i := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun Tbar _ ↦
                  Finset.sum_comm
          _ = ∑ k ∈ S, ∑ T ∈ desiredGroups S t k,
                ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q, ∑ i : Fin q, f Tbar j k T i := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          _ = ∑ k ∈ S, ∑ T ∈ desiredGroups S t k,
                ∑ Tbar ∈ multicastGroups S t, ∑ i : Fin q, ∑ j : Fin q, f Tbar j k T i := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T _ ↦
                  Finset.sum_congr rfl fun Tbar _ ↦ Finset.sum_comm
          _ = ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
                ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q, f Tbar j k T i := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T _ ↦
                  Finset.sum_comm
      change (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, f Tbar j k T i) = _
      rw [hcomm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnorm :
          ‖inner ℂ (w Tbar j) ((H k).conjTranspose.toEuclideanLin (u k T i))‖ =
          ‖inner ℂ (u k T i) ((H k).toEuclideanLin (w Tbar j))‖ := by
        rw [inner_conjTranspose_left, ← inner_conj_symm, Complex.norm_conj]
      dsimp only [f]
      rw [hnorm]
    · rw [totalTxPower_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
      rw [Finset.mul_sum]
  have hrhs :
      (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
        RCLike.re (inner ℂ (w Tbar j) (kktPrecoderVector H dual.lam u Tbar j))) =
      ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * RCLike.re (inner ℂ (u k T i) ((H k).toEuclideanLin (w T i))) := by
    rw [sum_desiredGroups_eq_sum_multicastGroups S t (fun k T ↦ ∑ i : Fin q,
      dual.lam k T i * RCLike.re (inner ℂ (u k T i) ((H k).toEuclideanLin (w T i))))]
    refine Finset.sum_congr rfl fun Tbar _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kktPrecoderVector_def]
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, rclike_re_ofReal_mul, inner_conjTranspose_left,
      inner_re_symm]
  have hlmmse :
      (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * ∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          ‖inner ℂ (u k T i) ((H k).toEuclideanLin (w Tbar j))‖ ^ 2) +
      N0 * (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * ‖u k T i‖ ^ 2) =
      ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * RCLike.re (inner ℂ (u k T i) ((H k).toEuclideanLin (w T i))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm_eq :
        (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          ‖inner ℂ (u k T i) ((H k).toEuclideanLin (w Tbar j))‖ ^ 2) +
          N0 * ‖u k T i‖ ^ 2 =
        RCLike.re (inner ℂ (u k T i) ((H k).toEuclideanLin (w T i))) := by
      rw [← inner_rxCovMatrix_eq (H k) S t N0 w (u k T i), hu k hk T hT i,
        rxCovMatrix_mulVec_lmmseCombiner (H k) S t hN0 w T i]
    calc
      dual.lam k T i * (∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
          ‖inner ℂ (u k T i) ((H k).toEuclideanLin (w Tbar j))‖ ^ 2) +
          N0 * (dual.lam k T i * ‖u k T i‖ ^ 2)
          = dual.lam k T i *
              ((∑ Tbar ∈ multicastGroups S t, ∑ j : Fin q,
                ‖inner ℂ (u k T i) ((H k).toEuclideanLin (w Tbar j))‖ ^ 2) +
                N0 * ‖u k T i‖ ^ 2) := by ring
      _ = dual.lam k T i * RCLike.re (inner ℂ (u k T i) ((H k).toEuclideanLin (w T i))) := by
          rw [hnorm_eq]
  linarith

/-- Repaired power dual multiplier formula (Lemma 1, Eq. `(16)`): when the total transmit power
budget is active (`totalTxPower S t w = P_T`, `P_T ≠ 0`) and `u` is LMMSE-optimal,
`μ = (N0 / P_T) ∑_{k,T,i} λ_{k,T}^i ‖u_{k,T}^i‖^2`. -/
theorem kkt_power_multiplier_eq {K G L q : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ)
    (hKkt : IsKktStationary H S t P_T N0 tBar dual w u r_c r tRate)
    (hN0 : 0 < N0)
    (hu : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      u k T i = lmmseCombiner (H k) S t N0 w T i)
    (hPow : totalTxPower S t w = P_T) (hPT : P_T ≠ 0) :
    dual.mu = kktPowerMultiplier S t P_T N0 dual.lam u := by
  have hmul := kkt_power_multiplier_mul_power_eq H S t P_T N0 tBar dual w u r_c r tRate hKkt hN0 hu
  rw [hPow] at hmul
  rw [kktPowerMultiplier_def]
  have heq : P_T * dual.mu =
      P_T * ((N0 / P_T) * ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        dual.lam k T i * ‖u k T i‖ ^ 2) := by
    calc
      P_T * dual.mu = dual.mu * P_T := mul_comm _ _
      _ = N0 * ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
            dual.lam k T i * ‖u k T i‖ ^ 2 := hmul
      _ = P_T * ((N0 / P_T) * ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
            dual.lam k T i * ‖u k T i‖ ^ 2) := by field_simp
  exact mul_left_cancel₀ hPT heq

/-! ### 3. Subgradient Ascent & Algorithm 2 Normalization Properties (`Eqs. 17–18`, Algorithm 2) -/

/-- The repaired subgradient `subgradientV (r k i) eps` equals `r k i - log_2(eps⁻¹)`, matching
the exact partial derivative `∂ℒ / ∂v_{k,T}^i = r_k^i - t_{k,T}^i` of `scaLagrangian` when
`t_{k,T}^i = log_2(eps⁻¹)` (Eqs. `(10)` and `(17)`–`(18)`). -/
theorem subgradientV_eq_lagrangian_coeff (r_ki eps : ℝ) :
    subgradientV r_ki eps = r_ki - Real.logb 2 (eps⁻¹) := by
  rw [subgradientV_def, Real.logb, Real.logb, Real.log_inv]
  ring

/-- In the single-substream specialization `q = 1` with `r_k^0 = r_c`, `subgradientV (r k 0) eps`
reduces to the printed formula `r_c + log_2(eps)` in Eq. `(18)`. -/
theorem subgradientV_eq_rc_add_logb {r_c r_k0 eps : ℝ} (hr : r_k0 = r_c) :
    subgradientV r_k0 eps = r_c + Real.logb 2 eps := by
  rw [subgradientV_def, hr]

/-- Every projected subgradient ascent step in Eq. `(17)` preserves nonnegativity `0 ≤ v_{k,T}^i`.
-/
theorem projectedSubgradientStep_nonneg (v_old eta r_ki eps : ℝ) :
    0 ≤ projectedSubgradientStep v_old eta r_ki eps := by
  rw [projectedSubgradientStep_def]
  exact le_max_right _ _

/-- Fixed-point characterization of projected subgradient ascent (Eq. `(17)`): for `0 ≤ v_old`
and step size `0 < eta`, `projectedSubgradientStep v_old eta r_ki eps = v_old` holds if and only
if primal feasibility `subgradientV r_ki eps ≤ 0` and complementary slackness
`v_old * subgradientV r_ki eps = 0` hold. -/
theorem projectedSubgradientStep_fixed_point_iff {v_old eta r_ki eps : ℝ}
    (hv : 0 ≤ v_old) (heta : 0 < eta) :
    projectedSubgradientStep v_old eta r_ki eps = v_old ↔
      subgradientV r_ki eps ≤ 0 ∧ v_old * subgradientV r_ki eps = 0 := by
  rw [projectedSubgradientStep_def]
  set g := subgradientV r_ki eps
  constructor
  · intro hfix
    have hle : v_old + eta * g ≤ v_old := (le_max_left (v_old + eta * g) 0).trans_eq hfix
    have hg_nonpos : g ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) heta
    refine ⟨hg_nonpos, ?_⟩
    by_cases hv0 : v_old = 0
    · simp [hv0]
    · have hv_pos : 0 < v_old := lt_of_le_of_ne hv (Ne.symm hv0)
      have hmax_left : max (v_old + eta * g) 0 = v_old + eta * g := by
        refine max_eq_left ?_
        by_contra hlt
        push Not at hlt
        rw [max_eq_right hlt.le] at hfix
        linarith
      have hsum_eq : v_old + eta * g = v_old := hmax_left.symm.trans hfix
      have hg0 : g = 0 := (mul_eq_zero.mp (by linarith)).resolve_left heta.ne'
      simp [hg0]
  · rintro ⟨hg_nonpos, hcomp⟩
    rcases mul_eq_zero.mp hcomp with hv0 | hg0
    · subst hv0
      have hmul : eta * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos heta.le hg_nonpos
      simpa using max_eq_right hmul
    · rw [hg0, mul_zero, add_zero]
      exact max_eq_left hv

/-- User-level normalization in Step 8 of Algorithm 2 preserves nonnegativity of
all dual weights `v_{k,T}^i`. -/
theorem normalizeUserDualWeights_nonneg {K q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (v : Fin K → Finset (Fin K) → Fin q → ℝ) {k : Fin K} {T : Finset (Fin K)}
    (hT : T ∈ desiredGroups S t k) (i : Fin q)
    (hv : ∀ T' ∈ desiredGroups S t k, ∀ j : Fin q, 0 ≤ v k T' j) :
    0 ≤ normalizeUserDualWeights S t v k T i := by
  rw [normalizeUserDualWeights_def]
  have hnum : 0 ≤ v k T i := hv T hT i
  have hsum : 0 ≤ ∑ T' ∈ desiredGroups S t k, ∑ j : Fin q, v k T' j :=
    Finset.sum_nonneg fun T' hT' ↦ Finset.sum_nonneg fun j _ ↦ hv T' hT' j
  positivity

/-- User-level normalization in Step 8 of Algorithm 2 enforces the per-user KKT
normalization `(1 / q) ∑_{T ∈ 𝒮_k^S, i ∈ [q]} v_{k,T}^i = 1` whenever `0 < q` and the unnormalized
user weight sum is strictly positive. -/
theorem normalizeUserDualWeights_sum_eq_one {K q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (v : Fin K → Finset (Fin K) → Fin q → ℝ) (k : Fin K) (hq : 0 < q)
    (hv_sum : 0 < ∑ T' ∈ desiredGroups S t k, ∑ j : Fin q, v k T' j) :
    ((1 : ℝ) / (q : ℝ)) *
        ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, normalizeUserDualWeights S t v k T i = 1 := by
  simp_rw [normalizeUserDualWeights_def]
  set den : ℝ := ((1 : ℝ) / (q : ℝ)) * ∑ T' ∈ desiredGroups S t k, ∑ j : Fin q, v k T' j
  have hsum : (∑ T ∈ desiredGroups S t k, ∑ i : Fin q, v k T i / den) =
      (∑ T ∈ desiredGroups S t k, ∑ i : Fin q, v k T i) / den := by
    simp_rw [← Finset.sum_div]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hv_ne : ∑ T' ∈ desiredGroups S t k, ∑ j : Fin q, v k T' j ≠ 0 := hv_sum.ne'
  rw [hsum]
  dsimp only [den]
  field_simp

end Papers.arxiv_2312_02839
