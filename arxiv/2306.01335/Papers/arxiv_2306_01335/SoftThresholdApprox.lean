module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, Alexander Denker, Sören
   Dittmer, Nick Heilenkötter, Meira Iske, Tobias Kluth, Peter Maass, Judith Nickel, "Invertible
   residual networks in the context of regularization theory for linear inverse problems",
   arXiv:2306.01335, https://arxiv.org/abs/2306.01335, DOI:
   https://doi.org/10.1088/1361-6420/ad0660. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01335.SoftThresholdTrain

/-!
# Local Approximation Property for the Soft-Thresholding iResNet

Formalizes Lemma 4.6, Remark 4.3, and the contraharmonic data
ratio analysis of Subsection 4.4 of Arndt–Denker–Dittmer–Heilenkötter–Iske–Kluth–Maass–Nickel
(*Invertible residual networks in the context of regularization theory for linear inverse
problems*, `arXiv:2306.01335`) under standard Lean axioms:

1. **Full contraharmonic data ratios and Hilbert-space vectors (`softThreshFullRatio`,
   `softThreshFullRatioVec`, `softThreshActiveRatioVec`)**:
   bounds `(4.21)`–`(4.22)`, square-summability, unconditional `HasSum` expansions of `p†` and
   `p_L`, contraharmonic monotonicity `p_j† ≤ p_{L, j}` for active modes, eventual mode-wise
   stabilization `p_{L, j} = p_j†`, and Hilbert-space convergence `p_L → p†` as `L → 1⁻`.
2. **Quantitative `(I) + (II)` error decomposition (`(4.24)`–`(4.27)`) and Remark 4.3**:
   squared-norm bound `norm_sq_gramOp_sub_softThreshOpt_le`, explicit split into
   `softThreshTermI` and `softThreshTermII`, sharp bounds `(4.26)`–`(4.27)`, and vanishing of
   term `(II)` when `α = 0` (`termII_eq_zero_of_alpha_zero`).
3. **Lemma 4.6 and reconstruction convergence**:
   local approximation property `hasLocalApproxProperty_softThreshOpt`, equality
   `approxPropertySet_softThreshOpt_eq_orthogonal_ker`, compact-operator and strictly-decreasing
   continuous parameter specializations, and convergence `tendsto_iResNetReconstruct_softThreshOpt`.

## Source correspondence

Corresponds to `main_1.tex` (`arXiv:2306.01335`) Subsection 4.4
(lines 1259–1372): `(4.21)`–`(4.22)`, `\label{eq:STF_source_ass1}` (Lemma 4.6),
`\label{eq:soft_thres_source_auxil1}` (`(4.24)`), `(4.25)`,
`\label{eq:soft_thres_source_auxil2}` (`(4.26)`),
`\label{eq:soft_thres_source_auxil3}` (`(4.27)`), and Remark 4.3. In infinite dimensions the
mode-wise stabilization `p_{L, j} = p_j†` holds for each fixed `j` and `p_L → p†` in `X`, whereas
uniform equality `p_L = p†` across all modes can fail if `p_j† → 0`; contraharmonic monotonicity
`p_j† ≤ p_{L, j}` yields `α_j(L) / p_{L, j} ≤ β(L)` uniformly in `j`, completing Lemma 4.6
unconditionally in arbitrary Hilbert spaces.
-/

public section

namespace Papers.arxiv_2306_01335

open Filter Topology
open InnerProductSpace (orthonormalDiagOp summable_smul_orthonormal_iff)
open scoped InnerProductSpace NNReal

/-! ### 1. Full Contraharmonic Ratio, Monotonicity, and Hilbert-Space Convergence -/

private theorem nat_le_two_pow_pred {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (2 : ℝ) ^ (k + 1 - 1) = 2 * (2 : ℝ) ^ (k - 1) := by
      have heq : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [heq, pow_succ']
    rw [Nat.cast_succ, hpow]; linarith

private theorem fin_sq_sum_le_mul_sum_sq {N : ℕ} (a : Fin N → ℝ) :
    (∑ i : Fin N, a i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, a i ^ 2 := by
  have h : 0 ≤ ∑ i : Fin N, ∑ k : Fin N, (a i - a k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ i : Fin N, ∑ k : Fin N, (a i - a k) ^ 2 =
      (N : ℝ) * a i ^ 2 - 2 * a i * (∑ k : Fin N, a k) + ∑ k : Fin N, a k ^ 2 := fun i ↦ by
    have hexp : ∑ k : Fin N, (a i - a k) ^ 2 =
        ∑ k : Fin N, (a i ^ 2 - 2 * a i * a k + a k ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp2 : ∑ i : Fin N, ∑ k : Fin N, (a i - a k) ^ 2 =
      2 * ((N : ℝ) * (∑ i : Fin N, a i ^ 2) - (∑ i : Fin N, a i) ^ 2) := by
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    rw [← Finset.mul_sum (a := (N : ℝ)), ← Finset.mul_sum (a := (2 : ℝ))]
    ring
  linarith

private theorem contraharmonic_le_sum {N : ℕ} (S : Finset (Fin N)) (a : Fin N → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) : (∑ i ∈ S, a i ^ 2) / (∑ i ∈ S, a i) ≤ ∑ i ∈ S, a i := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg ha) with h0 | hpos
  · rw [← h0, div_zero]
  · rw [div_le_iff₀ hpos, ← sq]
    calc ∑ i ∈ S, a i ^ 2 ≤ ∑ i ∈ S, (∑ k ∈ S, a k) * a i :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum ha hi) (ha i hi)
      _ = (∑ k ∈ S, a k) ^ 2 := by rw [← Finset.mul_sum, sq]

private theorem hasSum_norm_sq_orthonormal_series {ι X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {v : ι → X} (hv : Orthonormal ℝ v) (c : ι → ℝ) {x : X}
    (hsum : HasSum (fun j ↦ c j • v j) x) : HasSum (fun j ↦ c j ^ 2) (‖x‖ ^ 2) := by
  have horth : Pairwise fun i j ↦ ⟪c i • v i, c j • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, hv.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hsum).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one, sq_abs]

private theorem eventually_forall_mem_finset {ι α : Type*} {l : Filter α} {p : ι → α → Prop}
    (F : Finset ι) (hp : ∀ j ∈ F, ∀ᶠ a in l, p j a) : ∀ᶠ a in l, ∀ j ∈ F, p j a := by
  classical
  induction F using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | insert j s _ ih =>
    filter_upwards [hp j (Finset.mem_insert_self j s),
      ih fun k hk ↦ hp k (Finset.mem_insert_of_mem hk)] with a hj hs k hk
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hj
    · exact hs k hks

private theorem tendsto_tsum_zero_of_dominated {ι α : Type*} {l : Filter α}
    {f : α → ι → ℝ} {M : ι → ℝ} (hM : Summable M) (hM_nn : ∀ j, 0 ≤ M j)
    (hf_nn : ∀ a j, 0 ≤ f a j) (hf_le : ∀ a j, f a j ≤ M j)
    (hf_ev : ∀ j, ∀ᶠ a in l, f a j = 0) : Tendsto (fun a ↦ ∑' j, f a j) l (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hM.hasSum ε hε
  have hF_dist : ∑' j, M j - ∑ j ∈ F, M j < ε := by
    have h0 := hF F le_rfl
    rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hM.sum_le_tsum F fun _ _ ↦ hM_nn _)),
      neg_sub] at h0
  let M_head : ι → ℝ := fun j ↦ if j ∈ F then M j else 0
  let M_tail : ι → ℝ := fun j ↦ if j ∈ F then 0 else M j
  have hhead_sum : Summable M_head :=
    hM.of_nonneg_of_le (fun j ↦ by dsimp only [M_head]; split_ifs <;> simp [hM_nn j])
      (fun j ↦ by dsimp only [M_head]; split_ifs <;> simp [hM_nn j])
  have htail_sum : Summable M_tail :=
    hM.of_nonneg_of_le (fun j ↦ by dsimp only [M_tail]; split_ifs <;> simp [hM_nn j])
      (fun j ↦ by dsimp only [M_tail]; split_ifs <;> simp [hM_nn j])
  have hhead_eq : ∑' j, M_head j = ∑ j ∈ F, M j := by
    rw [tsum_eq_sum (s := F) fun j hj ↦ by
      dsimp only [M_head]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [M_head]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
  have hsplit : ∑' j, M j = (∑' j, M_head j) + ∑' j, M_tail j := by
    rw [← hhead_sum.tsum_add htail_sum]; congr 1; ext j; dsimp only [M_head, M_tail]
    split_ifs <;> ring
  have htail_lt : ∑' j, M_tail j < ε := by linarith
  filter_upwards [eventually_forall_mem_finset F fun j _ ↦ hf_ev j] with a ha
  have hfa_sum : Summable (f a) := hM.of_nonneg_of_le (hf_nn a) (hf_le a)
  have hfa_le : ∑' j, f a j ≤ ∑' j, M_tail j := by
    refine hfa_sum.tsum_le_tsum (fun j ↦ ?_) htail_sum
    dsimp only [M_tail]
    split_ifs with hj
    · rw [ha j hj]
    · exact hf_le a j
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (hf_nn a))]
  exact hfa_le.trans_lt htail_lt

section FullContraharmonicRatio

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Full contraharmonic coordinate ratio `p_j† = (∑ i, |⟪x_i, v_j⟫|^2) / (∑ i, |⟪x_i, v_j⟫|)`. -/
noncomputable def softThreshFullRatio {N : ℕ} (xData : Fin N → X) (v : ι → X) (j : ι) : ℝ :=
  (∑ i : Fin N, |⟪xData i, v j⟫_ℝ| ^ 2) / (∑ i : Fin N, |⟪xData i, v j⟫_ℝ|)

/-- Definitional formula for `softThreshFullRatio`. -/
theorem softThreshFullRatio_def {N : ℕ} (xData : Fin N → X) (v : ι → X) :
    softThreshFullRatio xData v = fun j ↦
      (∑ i : Fin N, |⟪xData i, v j⟫_ℝ| ^ 2) / (∑ i : Fin N, |⟪xData i, v j⟫_ℝ|) := by rfl

/-- Evaluation formula for `softThreshFullRatio`. -/
@[simp, grind =]
theorem softThreshFullRatio_apply {N : ℕ} (xData : Fin N → X) (v : ι → X) (j : ι) :
    softThreshFullRatio xData v j =
      (∑ i : Fin N, |⟪xData i, v j⟫_ℝ| ^ 2) / (∑ i : Fin N, |⟪xData i, v j⟫_ℝ|) := by rfl

/-- Nonnegativity of `softThreshFullRatio`. -/
theorem softThreshFullRatio_nonneg {N : ℕ} (xData : Fin N → X) (v : ι → X) (j : ι) :
    0 ≤ softThreshFullRatio xData v j :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Positivity `0 < softThreshFullRatio xData v j` whenever some sample has nonzero coordinate. -/
theorem softThreshFullRatio_pos {N : ℕ} {xData : Fin N → X} {v : ι → X} {j : ι}
    (hne : ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ 0) : 0 < softThreshFullRatio xData v j := by
  obtain ⟨i₀, hi₀⟩ := hne; rw [softThreshFullRatio_apply]
  exact div_pos
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (abs_pos.mpr hi₀)⟩)
    (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩)

/-- Upper bound `softThreshFullRatio xData v j ≤ ∑ i, |⟪xData i, v j⟫_ℝ|`. -/
theorem softThreshFullRatio_le_sum_abs {N : ℕ} (xData : Fin N → X) (v : ι → X) (j : ι) :
    softThreshFullRatio xData v j ≤ ∑ i : Fin N, |⟪xData i, v j⟫_ℝ| := by
  rw [softThreshFullRatio_apply]
  exact contraharmonic_le_sum Finset.univ (fun i ↦ |⟪xData i, v j⟫_ℝ|) fun _ _ ↦ abs_nonneg _

/-- Upper bound `softThreshActiveRatio xData v α L j ≤ ∑ i, |⟪xData i, v j⟫_ℝ|`. -/
theorem softThreshActiveRatio_le_sum_abs {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) (j : ι) :
    softThreshActiveRatio xData v α L j ≤ ∑ i : Fin N, |⟪xData i, v j⟫_ℝ| := by
  rw [softThreshActiveRatio_apply]
  exact (contraharmonic_le_sum (softThreshActiveFinset xData v α L j)
    (fun i ↦ |⟪xData i, v j⟫_ℝ|) fun _ _ ↦ abs_nonneg _).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)

private theorem summable_sum_abs_sq {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) : Summable fun j ↦ (∑ i : Fin N, |⟪xData i, v j⟫_ℝ|) ^ 2 := by
  have hsum_i : ∀ i : Fin N, Summable fun j ↦ |⟪xData i, v j⟫_ℝ| ^ 2 := fun i ↦ by
    simpa only [Real.norm_eq_abs, real_inner_comm] using hv.inner_products_summable (xData i)
  exact ((summable_sum fun i (_ : i ∈ Finset.univ) ↦ hsum_i i).mul_left (N : ℝ)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun j ↦ fin_sq_sum_le_mul_sum_sq fun i ↦ |⟪xData i, v j⟫_ℝ|

private theorem tsum_sum_abs_sq_le {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) :
    ∑' j, (∑ i : Fin N, |⟪xData i, v j⟫_ℝ|) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖xData i‖ ^ 2 := by
  have hsum_i : ∀ i : Fin N, Summable fun j ↦ |⟪xData i, v j⟫_ℝ| ^ 2 := fun i ↦ by
    simpa only [Real.norm_eq_abs, real_inner_comm] using hv.inner_products_summable (xData i)
  calc ∑' j, (∑ i : Fin N, |⟪xData i, v j⟫_ℝ|) ^ 2
      ≤ ∑' j, (N : ℝ) * ∑ i : Fin N, |⟪xData i, v j⟫_ℝ| ^ 2 :=
        (summable_sum_abs_sq xData hv).tsum_le_tsum
          (fun j ↦ fin_sq_sum_le_mul_sum_sq fun i ↦ |⟪xData i, v j⟫_ℝ|)
          ((summable_sum fun i (_ : i ∈ Finset.univ) ↦ hsum_i i).mul_left (N : ℝ))
    _ = (N : ℝ) * ∑ i : Fin N, ∑' j, |⟪xData i, v j⟫_ℝ| ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ ↦ hsum_i i]
    _ ≤ (N : ℝ) * ∑ i : Fin N, ‖xData i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs, real_inner_comm] using hv.tsum_inner_products_le (xData i))
          (Nat.cast_nonneg N)

/-- Square-summability of `softThreshFullRatio xData v` along an orthonormal family `v`. -/
theorem summable_softThreshFullRatio_sq {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) : Summable fun j ↦ softThreshFullRatio xData v j ^ 2 :=
  (summable_sum_abs_sq xData hv).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦
    pow_le_pow_left₀ (softThreshFullRatio_nonneg xData v j)
      (softThreshFullRatio_le_sum_abs xData v j) 2

/-- Sharp Cauchy–Schwarz bound for `∑' j, softThreshFullRatio xData v j ^ 2`. -/
theorem tsum_softThreshFullRatio_sq_le {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) :
    ∑' j, softThreshFullRatio xData v j ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖xData i‖ ^ 2 :=
  ((summable_softThreshFullRatio_sq xData hv).tsum_le_tsum
    (fun j ↦ pow_le_pow_left₀ (softThreshFullRatio_nonneg xData v j)
      (softThreshFullRatio_le_sum_abs xData v j) 2)
    (summable_sum_abs_sq xData hv)).trans (tsum_sum_abs_sq_le xData hv)

/-- Bound `(4.22)`: for `1 ≤ N`, `∑' j, (p_j†)^2 ≤ 2^(N - 1) * ∑ i, ‖x_i‖^2`. -/
theorem tsum_softThreshFullRatio_sq_le_two_pow {N : ℕ} (hN : 1 ≤ N) (xData : Fin N → X)
    {v : ι → X} (hv : Orthonormal ℝ v) :
    ∑' j, softThreshFullRatio xData v j ^ 2 ≤ (2 : ℝ) ^ (N - 1) * ∑ i : Fin N, ‖xData i‖ ^ 2 :=
  (tsum_softThreshFullRatio_sq_le xData hv).trans <|
    mul_le_mul_of_nonneg_right (nat_le_two_pow_pred hN)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Square-summability of `softThreshActiveRatio xData v α L` along an orthonormal family `v`. -/
theorem summable_softThreshActiveRatio_sq {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) (α : ι → ℝ) (L : ℝ) :
    Summable fun j ↦ softThreshActiveRatio xData v α L j ^ 2 :=
  (summable_sum_abs_sq xData hv).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦
    pow_le_pow_left₀ (softThreshActiveRatio_nonneg xData v α L j)
      (softThreshActiveRatio_le_sum_abs xData v α L j) 2

/-- Sharp Cauchy–Schwarz bound for `∑' j, softThreshActiveRatio xData v α L j ^ 2`. -/
theorem tsum_softThreshActiveRatio_sq_le {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) (α : ι → ℝ) (L : ℝ) :
    ∑' j, softThreshActiveRatio xData v α L j ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖xData i‖ ^ 2 :=
  ((summable_softThreshActiveRatio_sq xData hv α L).tsum_le_tsum
    (fun j ↦ pow_le_pow_left₀ (softThreshActiveRatio_nonneg xData v α L j)
      (softThreshActiveRatio_le_sum_abs xData v α L j) 2)
    (summable_sum_abs_sq xData hv)).trans (tsum_sum_abs_sq_le xData hv)

/-- Bound `(4.22)` for `p_L`: for `1 ≤ N`, `∑' j, p_{L, j}^2 ≤ 2^(N - 1) * ∑ i, ‖x_i‖^2`. -/
theorem tsum_softThreshActiveRatio_sq_le_two_pow {N : ℕ} (hN : 1 ≤ N) (xData : Fin N → X)
    {v : ι → X} (hv : Orthonormal ℝ v) (α : ι → ℝ) (L : ℝ) :
    ∑' j, softThreshActiveRatio xData v α L j ^ 2 ≤
      (2 : ℝ) ^ (N - 1) * ∑ i : Fin N, ‖xData i‖ ^ 2 :=
  (tsum_softThreshActiveRatio_sq_le xData hv α L).trans <|
    mul_le_mul_of_nonneg_right (nat_le_two_pow_pred hN)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Full contraharmonic data ratio vector `p† = ∑' j, p_j† • v_j ∈ X`. -/
noncomputable def softThreshFullRatioVec {N : ℕ} (xData : Fin N → X) (v : ι → X) : X :=
  ∑' j, softThreshFullRatio xData v j • v j

/-- Definitional formula for `softThreshFullRatioVec`. -/
theorem softThreshFullRatioVec_def {N : ℕ} (xData : Fin N → X) (v : ι → X) :
    softThreshFullRatioVec xData v = ∑' j, softThreshFullRatio xData v j • v j := by rfl

/-- Active contraharmonic data ratio vector `p_L = ∑' j, p_{L, j} • v_j ∈ X`. -/
noncomputable def softThreshActiveRatioVec {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) : X :=
  ∑' j, softThreshActiveRatio xData v α L j • v j

/-- Definitional formula for `softThreshActiveRatioVec`. -/
theorem softThreshActiveRatioVec_def {N : ℕ} (xData : Fin N → X) (v : ι → X)
    (α : ι → ℝ) (L : ℝ) :
    softThreshActiveRatioVec xData v α L = ∑' j, softThreshActiveRatio xData v α L j • v j := by
  rfl

/-- Contraharmonic monotonicity: restricting a nonnegative sum to entries exceeding `α j / L`
cannot decrease the contraharmonic mean `p_j† ≤ p_{L, j}`. -/
theorem softThreshFullRatio_le_activeRatio {N : ℕ} {xData : Fin N → X} {v : ι → X}
    {α : ι → ℝ} {L : ℝ} {j : ι} (hL : 0 < L) (hα : 0 ≤ α j)
    (hact : ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ|) :
    softThreshFullRatio xData v j ≤ softThreshActiveRatio xData v α L j := by
  let a : Fin N → ℝ := fun i ↦ |⟪xData i, v j⟫_ℝ|
  let t : ℝ := α j / L
  let S : Finset (Fin N) := softThreshActiveFinset xData v α L j
  let T : Finset (Fin N) := Finset.univ \ S
  obtain ⟨i₀, hi₀⟩ := hact
  have hS_ne : S.Nonempty := ⟨i₀, mem_softThreshActiveFinset_iff.mpr hi₀⟩
  have hA₁_pos : 0 < ∑ i ∈ S, a i :=
    Finset.sum_pos (fun i hi ↦ (div_nonneg hα hL.le).trans_lt
      (mem_softThreshActiveFinset_iff.mp hi)) hS_ne
  have hB₁_nn : 0 ≤ ∑ i ∈ T, a i := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum1 : ∑ i : Fin N, a i = (∑ i ∈ S, a i) + ∑ i ∈ T, a i := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hsum2 : ∑ i : Fin N, a i ^ 2 = (∑ i ∈ S, a i ^ 2) + ∑ i ∈ T, a i ^ 2 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hB₂_le : ∑ i ∈ T, a i ^ 2 ≤ t * ∑ i ∈ T, a i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_sdiff, mem_softThreshActiveFinset_iff] at hi
    rw [sq]; exact mul_le_mul_of_nonneg_right (not_lt.mp hi.2) (abs_nonneg _)
  have hA₂_ge : t * ∑ i ∈ S, a i ≤ ∑ i ∈ S, a i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mem_softThreshActiveFinset_iff.mp hi).le (abs_nonneg _)
  rw [softThreshFullRatio_apply, softThreshActiveRatio_apply]
  change (∑ i : Fin N, a i ^ 2) / (∑ i : Fin N, a i) ≤ (∑ i ∈ S, a i ^ 2) / (∑ i ∈ S, a i)
  rw [hsum1, hsum2, div_le_div_iff₀ (add_pos_of_pos_of_nonneg hA₁_pos hB₁_nn) hA₁_pos]
  have hcross : (∑ i ∈ T, a i ^ 2) * ∑ i ∈ S, a i ≤ (∑ i ∈ S, a i ^ 2) * ∑ i ∈ T, a i :=
    calc (∑ i ∈ T, a i ^ 2) * ∑ i ∈ S, a i
        ≤ (t * ∑ i ∈ T, a i) * ∑ i ∈ S, a i := mul_le_mul_of_nonneg_right hB₂_le hA₁_pos.le
      _ = (t * ∑ i ∈ S, a i) * ∑ i ∈ T, a i := by ring
      _ ≤ (∑ i ∈ S, a i ^ 2) * ∑ i ∈ T, a i := mul_le_mul_of_nonneg_right hA₂_ge hB₁_nn
  linarith

/-- Active sample existence from `α j ≤ p_j† * β` with `β < L` and a nonzero sample coordinate. -/
private theorem exists_active_of_alpha_le_fullRatio_mul {N : ℕ} {xData : Fin N → X} {v : ι → X}
    {α : ι → ℝ} {L β : ℝ} {j : ι} (hL : 0 < L) (hβL : β < L)
    (hα_le : α j ≤ softThreshFullRatio xData v j * β)
    (hne : ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ 0) :
    ∃ i : Fin N, α j / L < |⟪xData i, v j⟫_ℝ| := by
  by_contra hno; push Not at hno; obtain ⟨i₀, hi₀⟩ := hne
  have hden_pos : 0 < ∑ i : Fin N, |⟪xData i, v j⟫_ℝ| :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  have hp_pos : 0 < softThreshFullRatio xData v j := softThreshFullRatio_pos ⟨i₀, hi₀⟩
  have hp_le : softThreshFullRatio xData v j ≤ α j / L := by
    rw [softThreshFullRatio_apply, div_le_iff₀ hden_pos, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hno i) (abs_nonneg _)
  have hdiv_lt : α j / L < softThreshFullRatio xData v j := by
    rw [div_lt_iff₀ hL]; exact hα_le.trans_lt (mul_lt_mul_of_pos_left hβL hp_pos)
  linarith

/-- Mode-wise eventual stabilization: for each fixed `j`, `p_{L, j} = p_j†` eventually as
`L → 1⁻` whenever `α L j → 0` and `0 ≤ α L j` eventually. -/
theorem softThreshActiveRatio_eq_fullRatio_eventually {N : ℕ} (xData : Fin N → X) (v : ι → X)
    {α : ℝ → ι → ℝ} (j : ι) (hα_lim : Tendsto (fun L ↦ α L j) (𝓝[<] 1) (𝓝 0))
    (hα_nn : ∀ᶠ L in 𝓝[<] 1, 0 ≤ α L j) :
    ∀ᶠ L in 𝓝[<] 1, softThreshActiveRatio xData v (α L) L j = softThreshFullRatio xData v j := by
  classical
  let P : Finset (Fin N) := Finset.univ.filter fun i ↦ ⟪xData i, v j⟫_ℝ ≠ 0
  have hL_pos : ∀ᶠ L : ℝ in 𝓝[<] 1, 0 < L :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ h ↦ h.1
  by_cases hP : P.Nonempty
  · let m : ℝ := P.inf' hP fun i ↦ |⟪xData i, v j⟫_ℝ|
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hP).mpr fun i hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
    have hdiv_lim : Tendsto (fun L : ℝ ↦ α L j / L) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ ↦ L) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun L : ℝ ↦ α L j / L) (𝓝[<] 1) (𝓝 (0 / 1)) := hα_lim.div h1 one_ne_zero
      rwa [zero_div] at hdiv
    filter_upwards [hL_pos, hα_nn, hdiv_lim.eventually (gt_mem_nhds hm_pos)] with L hL0 hα0 hlt
    have hS_eq : softThreshActiveFinset xData v (α L) L j = P := by
      ext i
      simp only [mem_softThreshActiveFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨fun hi h0 ↦ by rw [h0, abs_zero] at hi; linarith [div_nonneg hα0 hL0.le],
        fun hi ↦ hlt.trans_le (Finset.inf'_le (f := fun k ↦ |⟪xData k, v j⟫_ℝ|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))⟩
    rw [softThreshActiveRatio_apply, hS_eq, softThreshFullRatio_apply]
    have hzero : ∀ i ∈ Finset.univ, i ∉ P → ⟪xData i, v j⟫_ℝ = 0 := fun i _ hi ↦ by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    congr 1
    · exact Finset.sum_subset (Finset.subset_univ P) fun i hm hi ↦ by simp [hzero i hm hi]
    · exact Finset.sum_subset (Finset.subset_univ P) fun i hm hi ↦ by simp [hzero i hm hi]
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    have hall0 : ∀ i : Fin N, ⟪xData i, v j⟫_ℝ = 0 := fun i ↦ by
      by_contra hne; have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hP] at this; exact Finset.notMem_empty i this
    filter_upwards [hL_pos, hα_nn] with L hL0 hα0
    have hS_emp : softThreshActiveFinset xData v (α L) L j = ∅ := by
      ext i; simp only [mem_softThreshActiveFinset_iff, hall0 i, abs_zero, Finset.notMem_empty,
        iff_false, not_lt]; exact div_nonneg hα0 hL0.le
    rw [softThreshActiveRatio_apply, hS_emp, softThreshFullRatio_apply]; simp [hall0]

section CompleteVectors

variable [CompleteSpace X]

/-- Unconditional series expansion of `softThreshFullRatioVec`. -/
theorem hasSum_softThreshFullRatioVec {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) :
    HasSum (fun j ↦ softThreshFullRatio xData v j • v j) (softThreshFullRatioVec xData v) :=
  ((summable_smul_orthonormal_iff hv _).mpr (summable_softThreshFullRatio_sq xData hv)).hasSum

/-- Coordinate extraction `⟪softThreshFullRatioVec xData v, v j⟫_ℝ = p_j†`. -/
theorem inner_softThreshFullRatioVec {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) (j : ι) :
    ⟪softThreshFullRatioVec xData v, v j⟫_ℝ = softThreshFullRatio xData v j := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then softThreshFullRatio xData v j else 0)
      ⟪v j, softThreshFullRatioVec xData v⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum (hasSum_softThreshFullRatioVec xData hv)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]; rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]; exact ((hasSum_ite_eq j (softThreshFullRatio xData v j)).unique hsum).symm

/-- Parseval identity `‖p†‖^2 = ∑' j, (p_j†)^2`. -/
theorem norm_sq_softThreshFullRatioVec_eq_tsum {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) :
    ‖softThreshFullRatioVec xData v‖ ^ 2 = ∑' j, softThreshFullRatio xData v j ^ 2 :=
  (hasSum_norm_sq_orthonormal_series hv _ (hasSum_softThreshFullRatioVec xData hv)).tsum_eq.symm

/-- Unconditional series expansion of `softThreshActiveRatioVec`. -/
theorem hasSum_softThreshActiveRatioVec {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) (α : ι → ℝ) (L : ℝ) :
    HasSum (fun j ↦ softThreshActiveRatio xData v α L j • v j)
      (softThreshActiveRatioVec xData v α L) :=
  ((summable_smul_orthonormal_iff hv _).mpr
    (summable_softThreshActiveRatio_sq xData hv α L)).hasSum

/-- Coordinate extraction `⟪softThreshActiveRatioVec xData v α L, v j⟫_ℝ = p_{L, j}`. -/
theorem inner_softThreshActiveRatioVec {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) (α : ι → ℝ) (L : ℝ) (j : ι) :
    ⟪softThreshActiveRatioVec xData v α L, v j⟫_ℝ = softThreshActiveRatio xData v α L j := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then softThreshActiveRatio xData v α L j else 0)
      ⟪v j, softThreshActiveRatioVec xData v α L⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum
      (hasSum_softThreshActiveRatioVec xData hv α L)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]; rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (softThreshActiveRatio xData v α L j)).unique hsum).symm

/-- Hilbert-space convergence `p_L → p†` as `L → 1⁻` whenever `α L j → 0` and `0 ≤ α L j`
eventually for each mode `j`. -/
theorem tendsto_softThreshActiveRatioVec_nhdsLT_one {N : ℕ} (xData : Fin N → X) {v : ι → X}
    (hv : Orthonormal ℝ v) {α : ℝ → ι → ℝ}
    (hα_lim : ∀ j, Tendsto (fun L ↦ α L j) (𝓝[<] 1) (𝓝 0))
    (hα_nn : ∀ j, ∀ᶠ L in 𝓝[<] 1, 0 ≤ α L j) :
    Tendsto (fun L ↦ softThreshActiveRatioVec xData v (α L) L) (𝓝[<] 1)
      (𝓝 (softThreshFullRatioVec xData v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto
      (fun L ↦ ∑' j, (softThreshActiveRatio xData v (α L) L j -
        softThreshFullRatio xData v j) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_tsum_zero_of_dominated (summable_sum_abs_sq xData hv)
      (fun _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _) (fun L j ↦ ?_) (fun j ↦ ?_)
    · have habs : |softThreshActiveRatio xData v (α L) L j - softThreshFullRatio xData v j| ≤
          ∑ i : Fin N, |⟪xData i, v j⟫_ℝ| := abs_le.mpr
        ⟨by linarith [softThreshActiveRatio_nonneg xData v (α L) L j,
            softThreshFullRatio_le_sum_abs xData v j],
         by linarith [softThreshActiveRatio_le_sum_abs xData v (α L) L j,
            softThreshFullRatio_nonneg xData v j]⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    · filter_upwards [softThreshActiveRatio_eq_fullRatio_eventually xData v j
        (hα_lim j) (hα_nn j)] with L hL
      rw [hL, sub_self, zero_pow two_ne_zero]
  have hnorm_sq : Tendsto
      (fun L ↦ ‖softThreshActiveRatioVec xData v (α L) L -
        softThreshFullRatioVec xData v‖ ^ 2) (𝓝[<] 1) (𝓝 0) :=
    hsq.congr fun L ↦
      (hasSum_norm_sq_orthonormal_series hv _
        (((hasSum_softThreshActiveRatioVec xData hv (α L) L).sub
          (hasSum_softThreshFullRatioVec xData hv)).congr_fun fun j ↦ by rw [sub_smul])).tsum_eq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq

end CompleteVectors
end FullContraharmonicRatio

/-! ### 2. Quantitative `(I) + (II)` Bounds `(4.24)`–`(4.27)` and Remark 4.3 -/

private theorem abs_sub_softThreshold_le {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    |s - Real.softThreshold a s| ≤ a := by
  rcases le_or_gt |s| a with hle | hgt
  · rw [Real.softThreshold_of_abs_le hle, sub_zero]; exact hle
  · rcases lt_abs.mp hgt with hs | hs
    · rw [Real.softThreshold_of_ge ha hs.le, sub_sub_cancel, abs_of_nonneg ha]
    · rw [Real.softThreshold_of_le_neg ha (by linarith), show s - (s + a) = -a by ring,
        abs_neg, abs_of_nonneg ha]

section ErrorDecomposition

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Term `(I)` in the `(4.25)` error decomposition: modes with `σ_j^2 ≤ 1 - L + α_j / p_{L, j}`. -/
noncomputable def softThreshTermI (σ α pL : ι → ℝ) (L : ℝ) (v : ι → X) (xdag : X) : ℝ :=
  ∑' j, if σ j ^ 2 ≤ 1 - L + α j / pL j then
    (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0

omit [CompleteSpace X] in
/-- Definitional formula for `softThreshTermI`. -/
theorem softThreshTermI_def (σ α pL : ι → ℝ) (L : ℝ) (v : ι → X) (xdag : X) :
    softThreshTermI σ α pL L v xdag =
      ∑' j, if σ j ^ 2 ≤ 1 - L + α j / pL j then
        (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0 := by rfl

/-- Term `(II)` in the `(4.25)` error decomposition: modes with `σ_j^2 > 1 - L + α_j / p_{L, j}`. -/
noncomputable def softThreshTermII (σ α pL : ι → ℝ) (L : ℝ) (v : ι → X) (xdag : X) : ℝ :=
  ∑' j, if 1 - L + α j / pL j < σ j ^ 2 then
    (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0

omit [CompleteSpace X] in
/-- Definitional formula for `softThreshTermII`. -/
theorem softThreshTermII_def (σ α pL : ι → ℝ) (L : ℝ) (v : ι → X) (xdag : X) :
    softThreshTermII σ α pL L v xdag =
      ∑' j, if 1 - L + α j / pL j < σ j ^ 2 then
        (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0 := by rfl

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem summable_weight_res_sq {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) (xdag : X) :
    Summable fun j ↦ (1 - σ j ^ 2 - w j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 := by
  obtain ⟨M, hM⟩ := hw
  have hbound : ∀ j, (1 - σ j ^ 2 - w j) ^ 2 ≤ (1 + ‖Atilde‖ ^ 2 + max M 0) ^ 2 := fun j ↦ by
    have hσ := pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2
    have hwj : |w j| ≤ max M 0 := (hM ⟨j, rfl⟩).trans (le_max_left M 0)
    have habs : |1 - σ j ^ 2 - w j| ≤ 1 + ‖Atilde‖ ^ 2 + max M 0 :=
      calc |1 - σ j ^ 2 - w j| ≤ |1 - σ j ^ 2| + |w j| := abs_sub _ _
        _ ≤ (|1| + |σ j ^ 2|) + max M 0 := add_le_add (abs_sub _ _) hwj
        _ = 1 + σ j ^ 2 + max M 0 := by rw [abs_one, abs_of_nonneg (sq_nonneg _)]
        _ ≤ 1 + ‖Atilde‖ ^ 2 + max M 0 := by linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hx_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      h.orthonormal_right.inner_products_summable xdag
  exact (hx_sum.mul_left ((1 + ‖Atilde‖ ^ 2 + max M 0) ^ 2)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    fun j ↦ mul_le_mul_of_nonneg_right (hbound j) (sq_nonneg _)

/-- General squared-error bound `(4.24)` for any diagonal weight `w` and `α ∈ ℓ²(ι)` at
`xdag ∈ (ker Atilde)ᗮ`. -/
theorem norm_sq_gramOp_sub_softThreshLinear_le {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α : ι → ℝ} (h : Atilde.IsSVD u v σ) (hα : ∀ j, 0 ≤ α j)
    (hα_sq : Summable fun j ↦ α j ^ 2) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|))
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    ‖gramOp Atilde xdag - iResNetPhi (softThreshLinearResidual v α
        (orthonormalDiagOp h.orthonormal_right w hw)) xdag‖ ^ 2 ≤
      2 * (∑' j, (1 - σ j ^ 2 - w j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2) + 2 * (∑' j, α j ^ 2) := by
  have hproj0 : (LinearMap.ker (Atilde : X →ₗ[ℝ] Y)).starProjection xdag = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (by simpa using hx)
  have hsum := hasSum_norm_sq_softThreshLinear_res h hα w hw xdag
  rw [hproj0, norm_zero, zero_pow two_ne_zero, sub_zero, norm_sub_rev] at hsum
  refine hasSum_le (fun j ↦ ?_) hsum
    (((summable_weight_res_sq h w hw xdag).hasSum.mul_left 2).add (hα_sq.hasSum.mul_left 2))
  let t := ⟪xdag, v j⟫_ℝ
  have hst : (w j * t - Real.softThreshold (α j) (w j * t)) ^ 2 ≤ α j ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_sub_softThreshold_le (hα j) (w j * t)) 2
  have hsplit : (1 - σ j ^ 2) * t - Real.softThreshold (α j) (w j * t) =
      (1 - σ j ^ 2 - w j) * t + (w j * t - Real.softThreshold (α j) (w j * t)) := by ring
  rw [hsplit]
  nlinarith [sq_nonneg ((1 - σ j ^ 2 - w j) * t - (w j * t - Real.softThreshold (α j) (w j * t)))]

/-- Bound `(4.24)` for `WOpt` under `α j ≤ p_j† * β`. -/
theorem norm_sq_gramOp_sub_softThreshOpt_le {N : ℕ} {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (xData : Fin N → X)
    (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j) (L β : ℝ)
    (hα_le : ∀ j, α j ≤ softThreshFullRatio xData v j * β)
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    ‖gramOp Atilde xdag - iResNetPhi (softThreshLinearResidual v α
        (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ α pL L)
          (bddAbove_abs_softThreshWeightOpt h hα hpL L))) xdag‖ ^ 2 ≤
      2 * (∑' j, (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2) +
        2 * β ^ 2 * ‖softThreshFullRatioVec xData v‖ ^ 2 := by
  have hp_sq := summable_softThreshFullRatio_sq xData h.orthonormal_right
  have hα_sq_le : ∀ j, α j ^ 2 ≤ β ^ 2 * softThreshFullRatio xData v j ^ 2 := fun j ↦ by
    have h0 := pow_le_pow_left₀ (hα j) (hα_le j) 2; rw [mul_pow, mul_comm] at h0; exact h0
  have hα_sq : Summable fun j ↦ α j ^ 2 :=
    (hp_sq.mul_left (β ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hα_sq_le
  refine (norm_sq_gramOp_sub_softThreshLinear_le h hα hα_sq (softThreshWeightOpt σ α pL L)
    (bddAbove_abs_softThreshWeightOpt h hα hpL L) hx).trans ?_
  have htsum : ∑' j, α j ^ 2 ≤ β ^ 2 * ‖softThreshFullRatioVec xData v‖ ^ 2 := by
    rw [norm_sq_softThreshFullRatioVec_eq_tsum xData h.orthonormal_right, ← tsum_mul_left]
    exact hα_sq.tsum_le_tsum hα_sq_le (hp_sq.mul_left (β ^ 2))
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Decomposition `(4.25)`: splitting the weight residual series into `(I) + (II)`. -/
theorem tsum_softThreshWeightOpt_sub_eq_termI_add_termII {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ α pL : ι → ℝ} (h : Atilde.IsSVD u v σ) (hα : ∀ j, 0 ≤ α j)
    (hpL : ∀ j, 0 ≤ pL j) (L : ℝ) (xdag : X) :
    ∑' j, (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 =
      softThreshTermI σ α pL L v xdag + softThreshTermII σ α pL L v xdag := by
  have hsum := summable_weight_res_sq h (softThreshWeightOpt σ α pL L)
    (bddAbove_abs_softThreshWeightOpt h hα hpL L) xdag
  have h1 : Summable fun j ↦ if σ j ^ 2 ≤ 1 - L + α j / pL j then
      (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0 :=
    hsum.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
  have h2 : Summable fun j ↦ if 1 - L + α j / pL j < σ j ^ 2 then
      (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0 :=
    hsum.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
  rw [softThreshTermI_def, softThreshTermII_def, ← h1.tsum_add h2]
  congr 1; ext j
  rcases le_or_gt (σ j ^ 2) (1 - L + α j / pL j) with hle | hgt
  · simp [hle, not_lt.mpr hle]
  · simp [hgt, not_le.mpr hgt]

omit [CompleteSpace X] in
/-- Bound `(4.26)` on term `(I)`:
`softThreshTermI ≤ (1 - L)^2 * ∑_{σ_j^2 ≤ 1 - L} ⟪x†, v_j⟫^2 + β^2 * ‖x†‖^2`. -/
theorem softThreshTermI_le {v : ι → X} (hv : Orthonormal ℝ v) (σ : ι → ℝ) {α pL : ι → ℝ}
    {L β : ℝ} (hratio : ∀ j, α j / pL j ≤ β) (xdag : X) :
    softThreshTermI σ α pL L v xdag ≤
      (1 - L) ^ 2 * (∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) +
        β ^ 2 * ‖xdag‖ ^ 2 := by
  have hx_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hv.inner_products_summable xdag
  have htail_sum : Summable fun j ↦ if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0 :=
    hx_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hrhs_sum := (htail_sum.mul_left ((1 - L) ^ 2)).add (hx_sum.mul_left (β ^ 2))
  have hpt : ∀ j, (if σ j ^ 2 ≤ 1 - L + α j / pL j then
      (1 - σ j ^ 2 - softThreshWeightOpt σ α pL L j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0) ≤
      (1 - L) ^ 2 * (if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) +
        β ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 := fun j ↦ by
    split_ifs with hle hle1
    · rw [softThreshWeightOpt_apply, min_eq_right (by linarith)]
      have hsq : (1 - σ j ^ 2 - L) ^ 2 ≤ (1 - L) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg (σ j)]) 2
      nlinarith [sq_nonneg ⟪xdag, v j⟫_ℝ, sq_nonneg β]
    · rw [softThreshWeightOpt_apply, min_eq_right (by linarith), mul_zero, zero_add,
        show (1 - σ j ^ 2 - L) ^ 2 = (σ j ^ 2 - (1 - L)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [not_le.mp hle1]) (by linarith [hratio j]) 2) (sq_nonneg _)
    · positivity
    · positivity
  have hI_sum := hrhs_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) hpt
  calc softThreshTermI σ α pL L v xdag
      ≤ ∑' j, ((1 - L) ^ 2 * (if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) +
          β ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2) := by
        rw [softThreshTermI_def]; exact hI_sum.tsum_le_tsum hpt hrhs_sum
    _ = (1 - L) ^ 2 * (∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) +
          β ^ 2 * (∑' j, ⟪xdag, v j⟫_ℝ ^ 2) := by
        rw [(htail_sum.mul_left ((1 - L) ^ 2)).tsum_add (hx_sum.mul_left (β ^ 2)),
          tsum_mul_left, tsum_mul_left]
    _ ≤ (1 - L) ^ 2 * (∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) +
          β ^ 2 * ‖xdag‖ ^ 2 := by
        gcongr; simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
          hv.tsum_inner_products_le xdag

omit [CompleteSpace X] in
/-- Exact formula `(4.27)` for term `(II)`:
`softThreshTermII = ∑_{σ_j^2 > 1 - L + α_j / p_{L, j}} (α_j / p_{L, j})^2 * ⟪x†, v_j⟫^2`. -/
theorem softThreshTermII_eq (σ α pL : ι → ℝ) (L : ℝ) (v : ι → X) (xdag : X) :
    softThreshTermII σ α pL L v xdag =
      ∑' j, if 1 - L + α j / pL j < σ j ^ 2 then
        (α j / pL j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0 := by
  rw [softThreshTermII_def]; congr 1; ext j
  split_ifs with hgt
  · rw [softThreshWeightOpt_apply, min_eq_left (by linarith),
      show (1 - σ j ^ 2 - (α j / pL j + 1 - σ j ^ 2)) ^ 2 = (α j / pL j) ^ 2 by ring]
  · rfl

omit [CompleteSpace X] in
/-- Bound `(4.27)` on term `(II)`: `softThreshTermII ≤ β^2 * ‖x†‖^2`. -/
theorem softThreshTermII_le {v : ι → X} (hv : Orthonormal ℝ v) (σ : ι → ℝ) {α pL : ι → ℝ}
    {L β : ℝ} (hα : ∀ j, 0 ≤ α j) (hpL : ∀ j, 0 ≤ pL j) (hratio : ∀ j, α j / pL j ≤ β)
    (xdag : X) : softThreshTermII σ α pL L v xdag ≤ β ^ 2 * ‖xdag‖ ^ 2 := by
  have hx_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hv.inner_products_summable xdag
  have hpt : ∀ j, (if 1 - L + α j / pL j < σ j ^ 2 then
      (α j / pL j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0) ≤ β ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 := fun j ↦ by
    split_ifs
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (hα j) (hpL j)) (hratio j) 2) (sq_nonneg _)
    · positivity
  have hII_sum :=
    (hx_sum.mul_left (β ^ 2)).of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) hpt
  rw [softThreshTermII_eq]
  calc (∑' j, if 1 - L + α j / pL j < σ j ^ 2 then (α j / pL j) ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 else 0)
      ≤ ∑' j, β ^ 2 * ⟪xdag, v j⟫_ℝ ^ 2 := hII_sum.tsum_le_tsum hpt (hx_sum.mul_left (β ^ 2))
    _ = β ^ 2 * ∑' j, ⟪xdag, v j⟫_ℝ ^ 2 := tsum_mul_left
    _ ≤ β ^ 2 * ‖xdag‖ ^ 2 := by
        gcongr; simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
          hv.tsum_inner_products_le xdag

omit [CompleteSpace X] in
/-- **Remark 4.3**: when `α = 0` (linear regime), term `(II)` vanishes identically for every
`xdag : X`. -/
theorem termII_eq_zero_of_alpha_zero (σ pL : ι → ℝ) (L : ℝ) (v : ι → X) (xdag : X) :
    softThreshTermII σ (fun _ ↦ 0) pL L v xdag = 0 := by
  rw [softThreshTermII_eq]
  simp only [zero_div, zero_pow two_ne_zero, zero_mul, ite_self, tsum_zero]

end ErrorDecomposition

/-! ### 3. Lemma 4.6, `approxPropertySet = (ker Atilde)ᗮ`, and Reconstruction Convergence -/

section Lemma46

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem tendsto_one_sub_mul_indexFunction {ψ : ℝ → ℝ} (hψ : Real.IsIndexFunction ψ) :
    Tendsto (fun L : ℝ ↦ (1 - L) * ψ (1 - L)) (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝[<] 1) (𝓝 0) := by
    have hc : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at hc; exact hc.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul] using hsub.mul hψ.tendsto_sub_one_nhdsLT

/-- **Lemma 4.6**: under active sample coverage
`∀ j, ∃ i, ⟪x_i, v_j⟫ ≠ 0` and threshold decay `α_j(L) ≤ p_j† * β(L)` with
`β(L) = O((1 - L) * ψ(1 - L))` as `L → 1⁻` for an index function `ψ`, the optimal
soft-thresholding diagonal iResNet satisfies `HasLocalApproxProperty Atilde` at every
`x† ∈ (ker Atilde)ᗮ`. -/
theorem hasLocalApproxProperty_softThreshOpt {N : ℕ}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (xData : Fin N → X) (hdata : ∀ j, ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ 0)
    (α : ℝ → ι → ℝ) (hα_nonneg : ∀ L j, 0 ≤ α L j) (β ψ : ℝ → ℝ)
    (hψ : Real.IsIndexFunction ψ)
    (hα_bound : ∀ᶠ L in 𝓝[<] 1,
      0 ≤ β L ∧ ∀ j, α L j ≤ softThreshFullRatio xData v j * β L)
    (hβ_rate : β =O[𝓝[<] 1] fun L ↦ (1 - L) * ψ (1 - L))
    {xdag : X} (hx : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    ∃ ψtilde : ℝ → ℝ, HasLocalApproxProperty Atilde
      (fun L ↦ softThreshLinearResidual v (α L)
        (orthonormalDiagOp h.orthonormal_right
          (softThreshWeightOpt σ (α L) (softThreshActiveRatio xData v (α L) L) L)
          (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L)
            (softThreshActiveRatio_nonneg xData v (α L) L) L)))
      ψtilde xdag := by
  have hx_sum : Summable fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      h.orthonormal_right.inner_products_summable xdag
  obtain ⟨ψ', hψ', hdom⟩ := Real.exists_isIndexFunction_dominating_tailSum σ
    (fun j ↦ ⟪xdag, v j⟫_ℝ ^ 2) h.singularValue_pos (fun _ ↦ sq_nonneg _) hx_sum
  let ψtilde : ℝ → ℝ := fun t ↦ max (ψ t) (ψ' t)
  have hψtilde : Real.IsIndexFunction ψtilde := hψ.max hψ'
  obtain ⟨C₀, hC₀⟩ := hβ_rate.bound; let C : ℝ := max C₀ 0
  have hβ_lt_half : ∀ᶠ L in 𝓝[<] 1, β L < 1 / 2 :=
    (hβ_rate.trans_tendsto (tendsto_one_sub_mul_indexFunction hψ)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let M : ℝ := 2 + (4 * ‖xdag‖ ^ 2 + 2 * ‖softThreshFullRatioVec xData v‖ ^ 2) * C ^ 2
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨ψtilde, hψtilde, Asymptotics.IsBigO.of_bound (Real.sqrt M) ?_⟩
  filter_upwards [hα_bound, hC₀, hβ_lt_half, Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with
    L hαL hCL hβ_half hL
  have hL_pos : 0 < L := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hL.1
  have h1L_pos : 0 < 1 - L := sub_pos.mpr hL.2
  have hβ_le : β L ≤ C * ((1 - L) * ψ (1 - L)) := by
    have hpos : 0 < (1 - L) * ψ (1 - L) := mul_pos h1L_pos (hψ.pos h1L_pos)
    rw [Real.norm_eq_abs, abs_of_nonneg hαL.1, Real.norm_eq_abs, abs_of_pos hpos] at hCL
    exact hCL.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hpos.le)
  have hratio : ∀ j, α L j / softThreshActiveRatio xData v (α L) L j ≤ β L := fun j ↦ by
    have hact := exists_active_of_alpha_le_fullRatio_mul hL_pos (hβ_half.trans hL.1) (hαL.2 j)
      (hdata j)
    have hmono := softThreshFullRatio_le_activeRatio hL_pos (hα_nonneg L j) hact
    have hp_pos := softThreshFullRatio_pos (hdata j)
    exact (div_le_div_of_nonneg_left (hα_nonneg L j) hp_pos hmono).trans
      ((div_le_iff₀ hp_pos).mpr (by linarith [hαL.2 j]))
  let pL := softThreshActiveRatio xData v (α L) L
  let hpL := softThreshActiveRatio_nonneg xData v (α L) L
  have h424 := norm_sq_gramOp_sub_softThreshOpt_le h xData (hα_nonneg L) hpL L (β L) hαL.2 hx
  have h425 := tsum_softThreshWeightOpt_sub_eq_termI_add_termII h (hα_nonneg L) hpL L xdag
  have h426 := softThreshTermI_le h.orthonormal_right σ (L := L) hratio xdag
  have h427 := softThreshTermII_le h.orthonormal_right σ (L := L) (hα_nonneg L) hpL hratio xdag
  have hβ_sq : β L ^ 2 ≤ C ^ 2 * ((1 - L) * ψtilde (1 - L)) ^ 2 := by
    have h1 : β L ≤ C * ((1 - L) * ψtilde (1 - L)) :=
      hβ_le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h1L_pos.le) (le_max_right C₀ 0))
    simpa only [mul_pow] using pow_le_pow_left₀ hαL.1 h1 2
  have htail_sq : (1 - L) ^ 2 * (∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0) ≤
      ((1 - L) * ψtilde (1 - L)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      ((hdom (1 - L) h1L_pos.le).trans (pow_le_pow_left₀ (hψ'.nonneg h1L_pos.le)
        (le_max_right _ _) 2)) (sq_nonneg _)
  have hnorm_sq :
      ‖gramOp Atilde xdag - iResNetPhi (softThreshLinearResidual v (α L)
          (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ (α L) pL L)
            (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L) hpL L))) xdag‖ ^ 2 ≤
        (Real.sqrt M * ((1 - L) * ψtilde (1 - L))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM_nn]
    rw [h425] at h424
    have hcoef_nn : 0 ≤ 4 * ‖xdag‖ ^ 2 + 2 * ‖softThreshFullRatioVec xData v‖ ^ 2 := by positivity
    have hcomb :
        ‖gramOp Atilde xdag - iResNetPhi (softThreshLinearResidual v (α L)
            (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ (α L) pL L)
              (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L) hpL L))) xdag‖ ^ 2 ≤
          2 * ((1 - L) ^ 2 * (∑' j, if σ j ^ 2 ≤ 1 - L then ⟪xdag, v j⟫_ℝ ^ 2 else 0)) +
            (4 * ‖xdag‖ ^ 2 + 2 * ‖softThreshFullRatioVec xData v‖ ^ 2) * β L ^ 2 := by linarith
    calc ‖gramOp Atilde xdag - iResNetPhi (softThreshLinearResidual v (α L)
            (orthonormalDiagOp h.orthonormal_right (softThreshWeightOpt σ (α L) pL L)
              (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L) hpL L))) xdag‖ ^ 2
        ≤ 2 * ((1 - L) * ψtilde (1 - L)) ^ 2 +
            (4 * ‖xdag‖ ^ 2 + 2 * ‖softThreshFullRatioVec xData v‖ ^ 2) *
              (C ^ 2 * ((1 - L) * ψtilde (1 - L)) ^ 2) :=
          hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left htail_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hβ_sq hcoef_nn))
      _ = M * ((1 - L) * ψtilde (1 - L)) ^ 2 := by dsimp only [M]; ring
  have hpsi_nn : 0 ≤ (1 - L) * ψtilde (1 - L) :=
    mul_nonneg h1L_pos.le (hψtilde.nonneg h1L_pos.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hpsi_nn]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg M) hpsi_nn) two_ne_zero).mp hnorm_sq

/-- Equality `approxPropertySet = (ker Atilde)ᗮ` for the optimal soft-thresholding diagonal
iResNet. -/
theorem approxPropertySet_softThreshOpt_eq_orthogonal_ker {N : ℕ}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (xData : Fin N → X) (hdata : ∀ j, ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ 0)
    (α : ℝ → ι → ℝ) (hα_nonneg : ∀ L j, 0 ≤ α L j) (β ψ : ℝ → ℝ)
    (hψ : Real.IsIndexFunction ψ)
    (hα_bound : ∀ᶠ L in 𝓝[<] 1,
      0 ≤ β L ∧ ∀ j, α L j ≤ softThreshFullRatio xData v j * β L)
    (hβ_rate : β =O[𝓝[<] 1] fun L ↦ (1 - L) * ψ (1 - L)) :
    approxPropertySet Atilde
      (fun L ↦ softThreshLinearResidual v (α L)
        (orthonormalDiagOp h.orthonormal_right
          (softThreshWeightOpt σ (α L) (softThreshActiveRatio xData v (α L) L) L)
          (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L)
            (softThreshActiveRatio_nonneg xData v (α L) L) L))) =
      ((LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ : Set X) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine approxPropertySet_subset_orthogonal_ker_of_range Atilde _
      (Eventually.of_forall fun L x ↦ ?_)
    rw [softThreshLinearResidual_apply, softThreshDiagMap_apply]
    exact orthonormalDiagMap_mem_orthogonal_ker h _ _
  · intro xdag hx; rw [SetLike.mem_coe] at hx; rw [mem_approxPropertySet_iff]
    exact hasLocalApproxProperty_softThreshOpt h xData hdata α hα_nonneg β ψ hψ hα_bound hβ_rate hx

/-- Compact-operator specialization of Lemma 4.6: every compact operator `Atilde` admits a
countable SVD `(s, u, v, σ)` with `σ → 0` along `cofinite` for which `approxPropertySet =
(ker Atilde)ᗮ`. -/
theorem approxPropertySet_softThreshOpt_eq_orthogonal_ker_of_isCompact
    {Atilde : X →L[ℝ] Y} (hcomp : IsCompactOperator Atilde) :
    ∃ (s : Set X) (_ : s.Countable) (u : s → Y) (σ : s → ℝ)
      (h : Atilde.IsSVD u ((↑) : s → X) σ),
      Tendsto σ cofinite (𝓝 0) ∧
      ∀ {N : ℕ} (xData : Fin N → X)
        (_ : ∀ j : s, ∃ i : Fin N, ⟪xData i, (j : X)⟫_ℝ ≠ 0)
        (α : ℝ → s → ℝ) (hα_nonneg : ∀ L j, 0 ≤ α L j)
        (β ψ : ℝ → ℝ) (_ : Real.IsIndexFunction ψ)
        (_ : ∀ᶠ L in 𝓝[<] 1, 0 ≤ β L ∧
          ∀ j : s, α L j ≤ softThreshFullRatio xData ((↑) : s → X) j * β L)
        (_ : β =O[𝓝[<] 1] fun L ↦ (1 - L) * ψ (1 - L)),
        approxPropertySet Atilde
          (fun L ↦ softThreshLinearResidual ((↑) : s → X) (α L)
            (orthonormalDiagOp h.orthonormal_right
              (softThreshWeightOpt σ (α L)
                (softThreshActiveRatio xData ((↑) : s → X) (α L) L) L)
              (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L)
                (softThreshActiveRatio_nonneg xData ((↑) : s → X) (α L) L) L))) =
          ((LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ : Set X) := by
  obtain ⟨s, hs, u, σ, h, htend⟩ := hcomp.exists_isSVD
  exact ⟨s, hs, u, σ, h, htend, fun xData hdata α hα_nn β ψ hψ hbound hrate ↦
    approxPropertySet_softThreshOpt_eq_orthogonal_ker h xData hdata α hα_nn β ψ hψ hbound hrate⟩

/-- Specialization of Lemma 4.6 matching the paper's architecture assumptions on `(0, 1)`: for
strictly decreasing continuous parameter choices `α_j, β : (0, 1) → [0, ∞)` satisfying
`α_j(L) ≤ p_j† * β(L)` on `(0, 1)` and `β(L) = O((1 - L) * ψ(1 - L))`, the parameters are
strictly positive on `(0, 1)`, tend to `0` as `L → 1⁻`, `β` hits every value in `(0, β L₀)` on
`(L₀, 1)`, each optimal weight `w_j(L)` is eventually continuous as `L → 1⁻`, `p_L → p†` in `X`,
and `approxPropertySet = (ker Atilde)ᗮ`. -/
theorem approxPropertySet_softThreshOpt_eq_orthogonal_ker_of_strictAntiOn {N : ℕ}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (xData : Fin N → X) (hdata : ∀ j, ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ 0)
    (α : ℝ → ι → ℝ) (hα_nonneg : ∀ L j, 0 ≤ α L j)
    (hα_cont : ∀ j, ContinuousOn (fun L ↦ α L j) (Set.Ioo 0 1))
    (hα_anti : ∀ j, StrictAntiOn (fun L ↦ α L j) (Set.Ioo 0 1))
    (β ψ : ℝ → ℝ) (hβ_nonneg : ∀ L ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ β L)
    (hβ_cont : ContinuousOn β (Set.Ioo 0 1)) (hβ_anti : StrictAntiOn β (Set.Ioo 0 1))
    (hψ : Real.IsIndexFunction ψ)
    (hα_le : ∀ L ∈ Set.Ioo (0 : ℝ) 1, ∀ j, α L j ≤ softThreshFullRatio xData v j * β L)
    (hβ_rate : β =O[𝓝[<] 1] fun L ↦ (1 - L) * ψ (1 - L)) :
    (∀ L ∈ Set.Ioo (0 : ℝ) 1, 0 < β L ∧ ∀ j, 0 < α L j) ∧
      Tendsto β (𝓝[<] 1) (𝓝 0) ∧
      (∀ j, Tendsto (fun L ↦ α L j) (𝓝[<] 1) (𝓝 0)) ∧
      (∀ L₀ ∈ Set.Ioo (0 : ℝ) 1, Set.Ioo 0 (β L₀) ⊆ β '' Set.Ioo L₀ 1) ∧
      (∀ j, ∀ᶠ L in 𝓝[<] 1, ContinuousAt (fun M ↦ softThreshWeightOpt σ (α M)
        (softThreshActiveRatio xData v (α M) M) M j) L) ∧
      Tendsto (fun L ↦ softThreshActiveRatioVec xData v (α L) L) (𝓝[<] 1)
        (𝓝 (softThreshFullRatioVec xData v)) ∧
      approxPropertySet Atilde
        (fun L ↦ softThreshLinearResidual v (α L)
          (orthonormalDiagOp h.orthonormal_right
            (softThreshWeightOpt σ (α L) (softThreshActiveRatio xData v (α L) L) L)
            (bddAbove_abs_softThreshWeightOpt h (hα_nonneg L)
              (softThreshActiveRatio_nonneg xData v (α L) L) L))) =
        ((LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ : Set X) := by
  have hβ_lim : Tendsto β (𝓝[<] 1) (𝓝 0) :=
    hβ_rate.trans_tendsto (tendsto_one_sub_mul_indexFunction hψ)
  have hα_lim : ∀ j, Tendsto (fun L ↦ α L j) (𝓝[<] 1) (𝓝 0) := fun j ↦ by
    refine squeeze_zero' (Eventually.of_forall fun L ↦ hα_nonneg L j) ?_
      (by simpa only [mul_zero] using hβ_lim.const_mul (softThreshFullRatio xData v j))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with L hL
    exact hα_le L hL j
  have hpos : ∀ L ∈ Set.Ioo (0 : ℝ) 1, 0 < β L ∧ ∀ j, 0 < α L j := fun L hL ↦ by
    have hmid : (L + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hL.1, hL.2], by linarith [hL.2]⟩
    have hlt : L < (L + 1) / 2 := by linarith [hL.2]
    exact ⟨(hβ_nonneg _ hmid).trans_lt (hβ_anti hL hmid hlt),
      fun j ↦ (hα_nonneg _ j).trans_lt (hα_anti j hL hmid hlt)⟩
  have hsurj : ∀ L₀ ∈ Set.Ioo (0 : ℝ) 1, Set.Ioo 0 (β L₀) ⊆ β '' Set.Ioo L₀ 1 :=
    fun L₀ hL₀ ε hε ↦ by
    have hev : ∀ᶠ L in 𝓝[<] 1, L ∈ Set.Ioo L₀ 1 ∧ β L < ε :=
      Filter.inter_mem (Ioo_mem_nhdsLT hL₀.2) (hβ_lim.eventually (gt_mem_nhds hε.1))
    obtain ⟨L₁, hL₁, hβL₁⟩ := hev.exists
    have hsub : Set.Icc L₀ L₁ ⊆ Set.Ioo 0 1 := fun x hx ↦
      ⟨lt_of_lt_of_le hL₀.1 hx.1, lt_of_le_of_lt hx.2 hL₁.2⟩
    have hmem : ε ∈ β '' Set.Ioo L₀ L₁ :=
      intermediate_value_Ioo' hL₁.1.le (hβ_cont.mono hsub) ⟨hβL₁, hε.2⟩
    obtain ⟨L, hL, rfl⟩ := hmem
    exact ⟨L, ⟨hL.1, hL.2.trans hL₁.2⟩, rfl⟩
  have hw_cont : ∀ j, ∀ᶠ L in 𝓝[<] 1, ContinuousAt (fun M ↦ softThreshWeightOpt σ (α M)
      (softThreshActiveRatio xData v (α M) M) M j) L := fun j ↦ by
    have hev := softThreshActiveRatio_eq_fullRatio_eventually xData v j (hα_lim j)
      (Eventually.of_forall fun L ↦ hα_nonneg L j)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let a : ℝ := 1 - δ
    have ha : ∀ M, a < M → M < 1 →
        softThreshActiveRatio xData v (α M) M j = softThreshFullRatio xData v j := by
      intro M hMa hM1
      refine hball ⟨?_, hM1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hM1), neg_sub]
      linarith
    let b : ℝ := max a 0
    have hb1 : b < 1 := max_lt (by linarith) zero_lt_one
    filter_upwards [Ioo_mem_nhdsLT hb1] with L hL
    have hagree : (fun M ↦ softThreshWeightOpt σ (α M)
        (softThreshActiveRatio xData v (α M) M) M j) =ᶠ[𝓝 L]
        (fun M ↦ min (α M j / softThreshFullRatio xData v j + 1 - σ j ^ 2) M) := by
      filter_upwards [isOpen_Ioo.mem_nhds hL] with M hM
      rw [softThreshWeightOpt_apply, ha M (lt_of_le_of_lt (le_max_left a 0) hM.1) hM.2]
    refine ContinuousAt.congr ?_ hagree.symm
    have hL_Ioo : L ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (le_max_right a 0) hL.1, hL.2⟩
    have hα_at : ContinuousAt (fun M ↦ α M j) L :=
      (hα_cont j).continuousAt (isOpen_Ioo.mem_nhds hL_Ioo)
    exact (((hα_at.div_const _).add continuousAt_const).sub continuousAt_const).min continuousAt_id
  have hα_bound : ∀ᶠ L in 𝓝[<] 1,
      0 ≤ β L ∧ ∀ j, α L j ≤ softThreshFullRatio xData v j * β L := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with L hL
    exact ⟨hβ_nonneg L hL, hα_le L hL⟩
  exact ⟨hpos, hβ_lim, hα_lim, hsurj, hw_cont,
    tendsto_softThreshActiveRatioVec_nhdsLT_one xData h.orthonormal_right hα_lim
      (fun j ↦ Eventually.of_forall fun L ↦ hα_nonneg L j),
    approxPropertySet_softThreshOpt_eq_orthogonal_ker h xData hdata α hα_nonneg β ψ hψ
      hα_bound hβ_rate⟩

/-- Reconstruction convergence for the optimal soft-thresholding diagonal iResNet as `δ → 0⁺`,
combining Lemma 4.6 with `tendsto_iResNetReconstruct_of_hasLocalApproxProperty`. -/
theorem tendsto_iResNetReconstruct_softThreshOpt {N : ℕ}
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (hnorm : ‖Atilde‖ ≤ 1) (xData : Fin N → X)
    (hdata : ∀ j, ∃ i : Fin N, ⟪xData i, v j⟫_ℝ ≠ 0)
    (α : ℝ → ι → ℝ) (hα_nonneg : ∀ M j, 0 ≤ α M j) (β ψ : ℝ → ℝ)
    (hψ : Real.IsIndexFunction ψ)
    (hα_bound : ∀ᶠ M in 𝓝[<] 1,
      0 ≤ β M ∧ ∀ j, α M j ≤ softThreshFullRatio xData v j * β M)
    (hβ_rate : β =O[𝓝[<] 1] fun M ↦ (1 - M) * ψ (1 - M))
    {xdag : X} {y : Y} (hx_orth : xdag ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    (hx : Atilde xdag = y) {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - y‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_rate : Tendsto (fun δ ↦ δ / (1 - L δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        iResNetReconstruct Atilde
          (softThreshLinearResidual v (α (L δ))
            (orthonormalDiagOp h.orthonormal_right
              (softThreshWeightOpt σ (α (L δ))
                (softThreshActiveRatio xData v (α (L δ)) (L δ)) (L δ))
              (bddAbove_abs_softThreshWeightOpt h (hα_nonneg (L δ))
                (softThreshActiveRatio_nonneg xData v (α (L δ)) (L δ)) (L δ))))
          (Real.toNNReal_lt_one.mpr (hL_mem δ hδ).2)
          (lipschitzWith_softThreshOpt h hnorm (hL_mem δ hδ).1 (hα_nonneg (L δ))
            (softThreshActiveRatio_nonneg xData v (α (L δ)) (L δ)))
          (yd δ)
      else xdag)
      (𝓝[>] 0) (𝓝 xdag) := by
  obtain ⟨ψtilde, happrox⟩ := hasLocalApproxProperty_softThreshOpt h xData hdata α hα_nonneg
    β ψ hψ hα_bound hβ_rate hx_orth
  exact tendsto_iResNetReconstruct_of_hasLocalApproxProperty Atilde hx hyd
    (fun M hM ↦ lipschitzWith_softThreshOpt h hnorm hM.1 (hα_nonneg M)
      (softThreshActiveRatio_nonneg xData v (α M) M))
    happrox hL_mem hL_lim hL_rate

end Lemma46

end Papers.arxiv_2306_01335
