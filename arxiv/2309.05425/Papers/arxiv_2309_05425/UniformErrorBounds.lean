module

public import Papers.arxiv_2309_05425.SmoothnessClass
public import Papers.arxiv_2309_05425.TruncationOp

/-!
# Uniform-Metric Truncation Error Bounds and Sample Complexity

Formalizes Section 4 of Y. V. Semenova and S. G. Solodky (`arXiv:2309.05425v1`), establishing
absolute `C(Q)` norm-summability of `f^{(r,0)}` on `L^{\overline{\mu}}_{s,2}(Q)`, the uniform
approximation and `\ell_p` data-perturbation error bounds for hyperbolic cross truncation, the
combined `C(Q)` recovery rate under balanced cutoffs, the sample-complexity bounds on
`\mathrm{card}(\Gamma_{n,\gamma})` for `1 < \gamma` and `\gamma = 1`, and the `r = 1, s = p = 2`
specialization.

## Main declarations

* **Continuous `(r, 0)`-derivative convergence**: `summable_norm_partialDerivTermC`,
  `hasPartialDerivC_partialDerivC`, `toL2SquareCLM_partialDerivC`.
* **Uniform approximation and perturbation bounds**: `uniformTruncErrConst`,
  `uniformTruncErrConst_def`, `uniformTruncErrConst_pos`,
  `norm_partialDerivC_sub_truncationHC_le_explicit`, `norm_partialDerivC_sub_truncationHC_le`,
  `uniformPertErrConst`, `uniformPertErrConst_def`, `uniformPertErrConst_pos`,
  `norm_truncationHC_C_sub_le_explicit`, `norm_truncationHC_C_sub_le`.
* **Combined recovery rate, cutoff complexity, and specialization**: `uniformCutoff`,
  `uniformCutoff_def`, `norm_partialDerivC_sub_truncationHC_pert_space_le`,
  `norm_partialDerivC_sub_truncationHC_pert_le`, `exists_cutoff_uniform_of_one_lt`,
  `exists_cutoff_uniform_of_eq_one`, `norm_partialDerivC_one_sub_truncationHC_pert_le_l2_case`,
  `exists_nontrivial_uniform_recovery_witness`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`), Section 2
  (`\label{r_deriv}`, L285–289) and Section 4 (`\label{lemma_BoundErrHCC}`, L785–970).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

/-! ### 1. Hölder slice estimates and absolute `C(Q)` convergence of `f^{(r,0)}` -/

private lemma tsum_mul_le_holder {a b : ℕ → ℝ} {s A : ℝ} (B : ℝ) (hs : 1 ≤ s)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hsa : Summable (fun k ↦ a k ^ s))
    (ha_le : (∑' k, a k ^ s) ^ (1 / s) ≤ A) (hb₁ : s = 1 → ∀ k, b k ≤ B)
    (hbq : 1 < s → Summable (fun k ↦ b k ^ (s / (s - 1))) ∧
      (∑' k, b k ^ (s / (s - 1))) ^ ((s - 1) / s) ≤ B) :
    Summable (fun k ↦ a k * b k) ∧ ∑' k, a k * b k ≤ A * B := by
  have hA_nn : 0 ≤ A :=
    (Real.rpow_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg (ha k) s) _).trans ha_le
  rcases hs.eq_or_lt with rfl | hs_gt
  · obtain ⟨hsum, hle⟩ := tsum_mul_le_tsum_mul_const ha hb (hb₁ rfl) (by simpa using hsa)
    exact ⟨hsum, hle.trans (mul_le_mul_of_nonneg_right (by simpa using ha_le)
      ((hb 0).trans (hb₁ rfl 0)))⟩
  · obtain ⟨hsb, hbq_le⟩ := hbq hs_gt
    obtain ⟨hsum, hle⟩ := tsum_mul_le_tsum_rpow_mul ha hb hs_gt hsa hsb
    exact ⟨hsum, hle.trans (mul_le_mul ha_le hbq_le
      (Real.rpow_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg (hb k) _) _) hA_nn)⟩

private lemma holder_conjugate_identities {s γ₀ : ℝ} (hs : 1 < s) (hγ₀ : 1 - 1 / s < γ₀) :
    let α := γ₀ * (s / (s - 1))
    1 < α ∧ α / (α - 1) = γ₀ / (γ₀ - 1 + 1 / s) ∧
      1 + α / (α - 1) = (2 * γ₀ - 1 + 1 / s) / (γ₀ - 1 + 1 / s) ∧
      (1 - α) * ((s - 1) / s) = -(γ₀ - 1 + 1 / s) := by
  intro α
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
  have hden : 0 < γ₀ - 1 + 1 / s := by linarith
  have hα_sub : α - 1 = s * (γ₀ - 1 + 1 / s) / (s - 1) := by
    dsimp only [α]; have := hs_pos.ne'; have := hs1_pos.ne'; field_simp; ring
  have hα : 1 < α := by linarith [show 0 < α - 1 by rw [hα_sub]; positivity]
  have hquot : α / (α - 1) = γ₀ / (γ₀ - 1 + 1 / s) := by
    rw [hα_sub]; dsimp only [α]; have := hden.ne'; have := hs_pos.ne'; have := hs1_pos.ne'
    field_simp
  refine ⟨hα, hquot, by rw [hquot, one_add_div hden.ne']; congr 1; ring, ?_⟩
  rw [show 1 - α = -(α - 1) by ring, hα_sub]; have := hs_pos.ne'; have := hs1_pos.ne'; field_simp

private def uniformTailHolderConst (r : ℕ) (s μ₁ : ℝ) : ℝ :=
  ((μ₁ - 2 * (r : ℝ) - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) ^ ((s - 1) / s)

private lemma uniformTailHolderConst_pos {r : ℕ} {s μ₁ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) : 0 < uniformTailHolderConst r s μ₁ :=
  Real.rpow_pos_of_pos (div_pos (by linarith [div_le_self zero_le_one hs]) (by linarith)) _

private def uniformSliceConst (s β : ℝ) : ℝ :=
  ((2 * β - 1 + 1 / s) / (β - 1 + 1 / s)) ^ ((s - 1) / s)

private lemma uniformSliceConst_pos {s β : ℝ} (hs : 1 ≤ s) (hβ : 1 - 1 / s < β) :
    0 < uniformSliceConst s β :=
  Real.rpow_pos_of_pos (div_pos (by linarith [div_le_self zero_le_one hs]) (by linarith)) _

private lemma tsum_underlineNat_rpow_mul_smoothnessSlice_uniform_le {s μ₁ μ₂ β : ℝ} (hs : 1 ≤ s)
    (hβ : 1 - 1 / s < β) {f : L2Square} (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    Summable (fun j : ℕ ↦ underlineNat j ^ (-β) * smoothnessSlice s μ₁ μ₂ f j) ∧
      ∑' j : ℕ, underlineNat j ^ (-β) * smoothnessSlice s μ₁ μ₂ f j ≤
        uniformSliceConst s β * smoothnessNorm s μ₁ μ₂ f := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨hsum, hle⟩ := tsum_mul_le_holder (uniformSliceConst s β) hs
    (fun j ↦ smoothnessSlice_nonneg s μ₁ μ₂ f j) (fun j ↦ underlineNat_rpow_nonneg j (-β))
    (summable_smoothnessSlice_rpow hs_pos hf) (rpow_tsum_smoothnessSlice_rpow hs_pos hf).le
    (by
      rintro rfl j; simp only [uniformSliceConst, sub_self, zero_div, Real.rpow_zero]
      exact (Real.rpow_le_rpow_of_exponent_le (one_le_underlineNat j) (by linarith)).trans_eq
        (Real.rpow_zero _))
    fun hs_gt ↦ by
      obtain ⟨hα, _, hquot, _⟩ := holder_conjugate_identities hs_gt hβ
      have hbq : ∀ j : ℕ,
          (underlineNat j ^ (-β)) ^ (s / (s - 1)) = underlineNat j ^ (-(β * (s / (s - 1)))) :=
        fun j ↦ by rw [← Real.rpow_mul (underlineNat_pos j).le, neg_mul]
      refine ⟨(summable_underlineNat_rpow_neg hα).congr fun j ↦ (hbq j).symm, ?_⟩
      have htail : ∑' j : ℕ, (underlineNat j ^ (-β)) ^ (s / (s - 1)) ≤
          1 + β * (s / (s - 1)) / (β * (s / (s - 1)) - 1) := by
        simp_rw [hbq]; exact tsum_underlineNat_rpow_neg_le hα
      exact (Real.rpow_le_rpow
        (tsum_nonneg fun j ↦ Real.rpow_nonneg (underlineNat_rpow_nonneg j (-β)) _) htail
        (div_nonneg (sub_pos.mpr hs_gt).le hs_pos.le)).trans_eq (by rw [uniformSliceConst, hquot])
  exact ⟨hsum.congr fun _ ↦ mul_comm _ _,
    (tsum_congr fun j ↦ mul_comm (underlineNat j ^ (-β)) _).trans_le (hle.trans_eq (mul_comm _ _))⟩

private lemma summable_and_tsum_norm_partialDerivTermC_from_le {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁)
    {f : L2Square} (hf : MemSmoothnessClass s μ₁ μ₂ f) (j : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦ if M ≤ k then ‖partialDerivTermC r f (k, j)‖ else 0) ∧
      ∑' k : ℕ, (if M ≤ k then ‖partialDerivTermC r f (k, j)‖ else 0) ≤
        2 * uniformTailHolderConst r s μ₁ * underlineNat j ^ (1 / 2 - μ₂) *
          smoothnessSlice s μ₁ μ₂ f j * (M : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hslice_sum := summable_fst_of_memSmoothnessClass hf j
  let γ₀ := μ₁ - 2 * (r : ℝ) - 1 / 2
  let a : ℕ → ℝ := fun k ↦
    if M ≤ k then (k : ℝ) ^ μ₁ * underlineNat j ^ μ₂ * |flCoeff f k j| else 0
  let b : ℕ → ℝ := fun k ↦ if M ≤ k then (k : ℝ) ^ (-γ₀) else 0
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]; split_ifs <;> positivity [underlineNat_rpow_nonneg j μ₂]
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by dsimp only [b]; split_ifs <;> positivity
  have ha_le : ∀ k, a k ^ s ≤
      underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s := fun k ↦ by
    dsimp only [a]; split_ifs with hk
    · rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (underlineNat_rpow_nonneg j μ₂)) (abs_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) (underlineNat_rpow_nonneg j μ₂),
        ← Real.rpow_mul (Nat.cast_nonneg k), ← Real.rpow_mul (underlineNat_pos j).le,
        underlineNat_eq_of_one_le (hM.trans hk), mul_comm μ₁ s, mul_comm μ₂ s]
    · rw [Real.zero_rpow hs_pos.ne']
      exact mul_nonneg (mul_nonneg (underlineNat_rpow_nonneg k _) (underlineNat_rpow_nonneg j _))
        (Real.rpow_nonneg (abs_nonneg _) s)
  have hsa : Summable (fun k ↦ a k ^ s) :=
    hslice_sum.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (ha_nn k) s) ha_le
  have ha_tsum : (∑' k, a k ^ s) ^ (1 / s) ≤ smoothnessSlice s μ₁ μ₂ f j :=
    (Real.rpow_le_rpow (tsum_nonneg fun k ↦ Real.rpow_nonneg (ha_nn k) s)
      ((hsa.tsum_le_tsum ha_le hslice_sum).trans_eq (smoothnessSlice_rpow hs_pos f j).symm)
      (one_div_nonneg.mpr hs_pos.le)).trans_eq (by
        rw [← Real.rpow_mul (smoothnessSlice_nonneg _ _ _ _ _),
          mul_one_div_cancel hs_pos.ne', Real.rpow_one])
  obtain ⟨hab_sum, hab_le⟩ := tsum_mul_le_holder
    (uniformTailHolderConst r s μ₁ * (M : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2)) hs
    ha_nn hb_nn hsa ha_tsum
    (by
      rintro rfl k; dsimp only [b]
      simp only [uniformTailHolderConst, sub_self, zero_div, Real.rpow_zero, one_mul]
      rw [show -μ₁ + 2 * (r : ℝ) - 1 / (1 : ℝ) + 3 / 2 = -γ₀ by dsimp only [γ₀]; ring]
      split_ifs with hk
      · exact Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hk)
          (by dsimp only [γ₀]; linarith)
      · exact Real.rpow_nonneg hM_pos.le _)
    fun hs_gt ↦ by
      obtain ⟨hα, hquot, _, hexp⟩ :=
        holder_conjugate_identities hs_gt (γ₀ := γ₀) (by dsimp only [γ₀]; linarith)
      have hbq : ∀ k, b k ^ (s / (s - 1)) =
          if M ≤ k then (k : ℝ) ^ (-(γ₀ * (s / (s - 1)))) else 0 := fun k ↦ by
        dsimp only [b]; split_ifs with hk
        · rw [← Real.rpow_mul (Nat.cast_nonneg k), neg_mul]
        · exact Real.zero_rpow (div_pos hs_pos (sub_pos.mpr hs_gt)).ne'
      have hsb : Summable (fun k ↦ b k ^ (s / (s - 1))) := by
        simp_rw [hbq]
        exact (summable_nat_rpow_neg hα).of_nonneg_of_le
          (fun k ↦ by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg k) _; exact le_rfl])
          (fun k ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg k) _])
      refine ⟨hsb, ?_⟩
      have htail : ∑' k, b k ^ (s / (s - 1)) ≤
          (γ₀ * (s / (s - 1)) / (γ₀ * (s / (s - 1)) - 1)) *
            (M : ℝ) ^ (1 - γ₀ * (s / (s - 1))) := by
        simp_rw [hbq]; exact tsum_from_rpow_neg_le hα hM
      exact (Real.rpow_le_rpow (tsum_nonneg fun k ↦ Real.rpow_nonneg (hb_nn k) _) htail
        (div_nonneg (sub_pos.mpr hs_gt).le hs_pos.le)).trans_eq (by
          rw [Real.mul_rpow (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
            (Real.rpow_nonneg (Nat.cast_nonneg M) _), ← Real.rpow_mul (Nat.cast_nonneg M),
            hquot, hexp, uniformTailHolderConst]
          dsimp only [γ₀]; congr 2 <;> ring)
  have hdom := hab_sum.mul_left (2 * underlineNat j ^ (1 / 2 - μ₂))
  have hle_k : ∀ k : ℕ, (if M ≤ k then ‖partialDerivTermC r f (k, j)‖ else 0) ≤
      2 * underlineNat j ^ (1 / 2 - μ₂) * (a k * b k) := fun k ↦ by
    dsimp only [a, b]; split_ifs with hMk
    · rw [partialDerivTermC_def]; split_ifs with hrk
      · have hj_exp : underlineNat j ^ (1 / 2 - μ₂) * underlineNat j ^ μ₂ =
            underlineNat j ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add (underlineNat_pos j), sub_add_cancel]
        have hk_exp : (k : ℝ) ^ μ₁ * (k : ℝ) ^ (-γ₀) = (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) := by
          rw [← Real.rpow_add (by exact_mod_cast hM.trans hMk)]; dsimp only [γ₀]; congr 1; ring
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (norm_legendreDerivTensorC_le hr k j)
          (abs_nonneg _)).trans_eq (by rw [← hj_exp, ← hk_exp]; ring)
      · rw [norm_zero]; positivity [underlineNat_rpow_nonneg j (1 / 2 - μ₂),
          underlineNat_rpow_nonneg j μ₂]
    · ring_nf; exact le_rfl
  have hsum_k : Summable (fun k ↦ if M ≤ k then ‖partialDerivTermC r f (k, j)‖ else 0) :=
    hdom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hle_k
  exact ⟨hsum_k, ((hsum_k.tsum_le_tsum hle_k hdom).trans_eq tsum_mul_left).trans
    ((mul_le_mul_of_nonneg_left hab_le
      (mul_nonneg zero_le_two (underlineNat_rpow_nonneg j _))).trans_eq (by ring))⟩

/-- Absolute `C(Q)` norm-summability of `partialDerivTermC r f` for `1 ≤ r`, `1 ≤ s`,
`2 * r - 1 / s + 3 / 2 < μ₁`, `3 / 2 - 1 / s < μ₂`, and `MemSmoothnessClass s μ₁ μ₂ f`. -/
theorem summable_norm_partialDerivTermC {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : 3 / 2 - 1 / s < μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    Summable (fun p : ℕ × ℕ ↦ ‖partialDerivTermC r f p‖) := by
  let g : ℕ × ℕ → ℝ := fun q ↦ ‖partialDerivTermC r f (q.2, q.1)‖
  have hcongr : ∀ j k, (if 1 ≤ k then ‖partialDerivTermC r f (k, j)‖ else 0) = g (j, k) := by
    intro j k; dsimp only [g]; split_ifs with hk
    · rfl
    · rw [partialDerivTermC_def, ite_eq_right (by omega), norm_zero]
  have hg_row : ∀ j : ℕ, Summable (fun k : ℕ ↦ g (j, k)) ∧ ∑' k : ℕ, g (j, k) ≤
      (2 * uniformTailHolderConst r s μ₁) *
        (underlineNat j ^ (-(μ₂ - 1 / 2)) * smoothnessSlice s μ₁ μ₂ f j) := fun j ↦ by
    obtain ⟨hs_k, hle_k⟩ := summable_and_tsum_norm_partialDerivTermC_from_le hr hs hμ₁ hf j le_rfl
    simp_rw [hcongr j, Nat.cast_one, Real.one_rpow, mul_one,
      show (1 / 2 : ℝ) - μ₂ = -(μ₂ - 1 / 2) by ring] at hs_k hle_k
    exact ⟨hs_k, hle_k.trans_eq (by ring)⟩
  obtain ⟨hslice_sum, _⟩ := tsum_underlineNat_rpow_mul_smoothnessSlice_uniform_le
    (β := μ₂ - 1 / 2) hs (by linarith) hf
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun j ↦ (hg_row j).1, (hslice_sum.mul_left _).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun j ↦ (hg_row j).2⟩)

/-- Unconditional `C(Q)` convergence `HasPartialDerivC r f (partialDerivC r f)` when `1 ≤ r`,
`1 ≤ s`, `2 * r - 1 / s + 3 / 2 < μ₁`, and `3 / 2 - 1 / s < μ₂`. -/
theorem hasPartialDerivC_partialDerivC {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : 3 / 2 - 1 / s < μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) : HasPartialDerivC r f (partialDerivC r f) :=
  hasPartialDerivC_of_summable_norm (summable_norm_partialDerivTermC hr hs hμ₁ hμ₂ hf)

/-- Compatibility `toL2SquareCLM (partialDerivC r f) = partialDerivL2 r f` between the `C(Q)` and
`L²(Q)` `(r, 0)`-partial derivatives when `1 ≤ r`, `1 ≤ s`, `2 * r - 1 / s + 3 / 2 < μ₁`, and
`3 / 2 - 1 / s < μ₂`. -/
theorem toL2SquareCLM_partialDerivC {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : 3 / 2 - 1 / s < μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    toL2SquareCLM (partialDerivC r f) = partialDerivL2 r f := by
  rw [partialDerivL2_def]
  exact ((hasPartialDerivL2_def r f _).mp
    (hasPartialDerivC_partialDerivC hr hs hμ₁ hμ₂ hf).hasPartialDerivL2).tsum_eq.symm

/-! ### 2. Uniform approximation error on exact coefficients -/

/-- Explicit constant in the `C(Q)` hyperbolic cross truncation approximation error bound. -/
def uniformTruncErrConst (r : ℕ) (s μ₁ μ₂ γ : ℝ) : ℝ :=
  2 * ((μ₁ - 2 * (r : ℝ) - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) ^ ((s - 1) / s) *
    ((2 * (μ₂ - 1 / 2 - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) - 1 + 1 / s) /
      (μ₂ - 1 / 2 - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) - 1 + 1 / s)) ^ ((s - 1) / s)

theorem uniformTruncErrConst_def (r : ℕ) (s μ₁ μ₂ γ : ℝ) :
    uniformTruncErrConst r s μ₁ μ₂ γ =
      2 * ((μ₁ - 2 * (r : ℝ) - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) ^ ((s - 1) / s) *
        ((2 * (μ₂ - 1 / 2 - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) - 1 + 1 / s) /
          (μ₂ - 1 / 2 - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) - 1 + 1 / s)) ^ ((s - 1) / s) := rfl

private lemma uniformTruncErrConst_eq (r : ℕ) (s μ₁ μ₂ γ : ℝ) :
    uniformTruncErrConst r s μ₁ μ₂ γ =
      2 * uniformTailHolderConst r s μ₁ *
        uniformSliceConst s (μ₂ - 1 / 2 - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) := rfl

/-- Positivity of `uniformTruncErrConst r s μ₁ μ₂ γ` in the admissible parameter regime. -/
theorem uniformTruncErrConst_pos {r : ℕ} {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) :
    0 < uniformTruncErrConst r s μ₁ μ₂ γ := by
  rw [uniformTruncErrConst_eq]
  have hγ_mul := (lt_div_iff₀ (by linarith)).mp hγ2
  exact mul_pos (mul_pos zero_lt_two (uniformTailHolderConst_pos hs hμ₁))
    (uniformSliceConst_pos hs (by linarith))

private lemma norm_ite_zero (P : Prop) [Decidable P] (v : ContinuousSquare) :
    ‖if P then (0 : ContinuousSquare) else v‖ = if P then 0 else ‖v‖ := by
  by_cases h : P <;> simp [h]

private lemma partialDerivC_sub_truncationHC_eq_tsum {r : ℕ} (n : ℕ) (γ : ℝ) {f : L2Square}
    (hsum : Summable (partialDerivTermC r f)) :
    partialDerivC r f - truncationHC_C r n γ (flCoeffSeq f) =
      ∑' p : ℕ × ℕ, if p ∈ hyperbolicCross r n γ then 0 else partialDerivTermC r f p := by
  let u₁ : ℕ × ℕ → ContinuousSquare :=
    fun p ↦ if p ∈ hyperbolicCross r n γ then partialDerivTermC r f p else 0
  have hu₁ : Summable u₁ :=
    summable_of_ne_finset_zero (s := hyperbolicCross r n γ) fun p hp ↦ ite_eq_right hp
  have htrunc : truncationHC_C r n γ (flCoeffSeq f) = ∑' p : ℕ × ℕ, u₁ p := by
    rw [tsum_eq_sum (s := hyperbolicCross r n γ) fun p hp ↦ ite_eq_right hp,
      truncationHC_C_def, truncationOpC_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    change _ = if p ∈ hyperbolicCross r n γ then partialDerivTermC r f p else 0
    rw [ite_eq_left hp, partialDerivTermC_def, ite_eq_left (fst_ge_of_mem_hyperbolicCross hp),
      flCoeffSeq_apply]
  rw [partialDerivC_def, htrunc, ← hsum.tsum_sub hu₁]
  refine tsum_congr fun p ↦ ?_
  change partialDerivTermC r f p - (if p ∈ hyperbolicCross r n γ then _ else _) = _
  by_cases hp : p ∈ hyperbolicCross r n γ <;>
    [rw [ite_eq_left hp, ite_eq_left hp, sub_self]; rw [ite_eq_right hp, ite_eq_right hp, sub_zero]]

/-- Explicit-constant uniform approximation bound on hyperbolic cross truncation with exact
Fourier-Legendre coefficients. -/
theorem norm_partialDerivC_sub_truncationHC_le_explicit {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2))
    {f : L2Square} (hf : MemSmoothnessClass s μ₁ μ₂ f) {n : ℕ} (hn : 1 ≤ n) :
    ‖partialDerivC r f - truncationHC_C r n γ (flCoeffSeq f)‖ ≤
      uniformTruncErrConst r s μ₁ μ₂ γ * smoothnessNorm s μ₁ μ₂ f *
        (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  let α := μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2
  have hγ_mul : γ * α < μ₂ + 1 / s - 3 / 2 := (lt_div_iff₀ (by dsimp only [α]; linarith)).mp hγ2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnorm_sum := summable_norm_partialDerivTermC hr hs hμ₁ (by linarith) hf
  have hrem : Summable (fun p : ℕ × ℕ ↦
      ‖if p ∈ hyperbolicCross r n γ then (0 : ContinuousSquare) else partialDerivTermC r f p‖) :=
    hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      rw [norm_ite_zero]
      by_cases hp : p ∈ hyperbolicCross r n γ <;>
        [exact (ite_eq_left hp).trans_le (norm_nonneg _); rw [ite_eq_right hp]]
  let g : ℕ × ℕ → ℝ := fun q ↦
    if (q.2, q.1) ∈ hyperbolicCross r n γ then 0 else ‖partialDerivTermC r f (q.2, q.1)‖
  have hg_sum : Summable g := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hrem).congr fun q ↦
    norm_ite_zero ((q.2, q.1) ∈ hyperbolicCross r n γ) (partialDerivTermC r f (q.2, q.1))
  let β := μ₂ - 1 / 2 - γ * α
  have hexp_eq : -μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2 = -α := by dsimp only [α]; ring
  have hrow_le : ∀ j : ℕ, ∑' k : ℕ, g (j, k) ≤
      (2 * uniformTailHolderConst r s μ₁ * (n : ℝ) ^ (-α)) *
        (underlineNat j ^ (-β) * smoothnessSlice s μ₁ μ₂ f j) := fun j ↦ by
    let x := (n : ℝ) / underlineNat j ^ γ
    have hx_pos : 0 < x := div_pos hn_pos (underlineNat_rpow_pos j γ)
    obtain ⟨hdom_sum, hdom_le⟩ :=
      summable_and_tsum_norm_partialDerivTermC_from_le hr hs hμ₁ hf j (by omega : 1 ≤ ⌊x⌋₊ + 1)
    have hle_k : ∀ k : ℕ, g (j, k) ≤
        if ⌊x⌋₊ + 1 ≤ k then ‖partialDerivTermC r f (k, j)‖ else 0 := fun k ↦ by
      dsimp only [g]
      by_cases hmem : (k, j) ∈ hyperbolicCross r n γ
      · rw [ite_eq_left hmem]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
      · rw [ite_eq_right hmem]
        by_cases hrk : r ≤ k
        · have hx_lt : x < (k : ℝ) := lt_of_not_ge fun hkx ↦
            hmem ((mem_hyperbolicCross_iff_div_underlineNat hr hγ1 k j).mpr ⟨hrk, hkx⟩)
          rw [ite_eq_left (Nat.add_one_le_iff.mpr ((Nat.floor_lt hx_pos.le).mpr hx_lt))]
        · rw [partialDerivTermC_def, ite_eq_right hrk, norm_zero, ite_self]
    have hM_rpow : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-α) * underlineNat j ^ (γ * α) :=
      (Real.rpow_le_rpow_of_nonpos hx_pos (by push_cast; exact (Nat.lt_floor_add_one x).le)
        (by dsimp only [α]; linarith)).trans_eq (by
          dsimp only [x]
          rw [div_eq_mul_inv, ← Real.rpow_neg (underlineNat_pos j).le,
            Real.mul_rpow hn_pos.le (underlineNat_rpow_nonneg j (-γ)),
            ← Real.rpow_mul (underlineNat_pos j).le, show -γ * -α = γ * α by ring])
    have hj_exp : underlineNat j ^ (1 / 2 - μ₂) * underlineNat j ^ (γ * α) =
        underlineNat j ^ (-β) := by
      rw [← Real.rpow_add (underlineNat_pos j)]; dsimp only [β]; congr 1; ring
    rw [hexp_eq] at hdom_le
    exact ((hg_sum.prod_factor j).tsum_le_tsum hle_k hdom_sum).trans
      ((hdom_le.trans (mul_le_mul_of_nonneg_left hM_rpow
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (uniformTailHolderConst_pos hs hμ₁).le)
          (underlineNat_rpow_nonneg j _)) (smoothnessSlice_nonneg s μ₁ μ₂ f j)))).trans_eq (by
            rw [← hj_exp]; ring))
  obtain ⟨hslice_sum, hslice_le⟩ :=
    tsum_underlineNat_rpow_mul_smoothnessSlice_uniform_le (β := β) hs (by dsimp only [β]; linarith)
      hf
  rw [hexp_eq, partialDerivC_sub_truncationHC_eq_tsum n γ hnorm_sum.of_norm]
  refine (norm_tsum_le_tsum_norm hrem).trans ?_
  simp_rw [norm_ite_zero]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  change (∑' q : ℕ × ℕ, g q) ≤ _
  rw [hg_sum.tsum_prod' hg_sum.prod_factor]
  exact (((hg_sum.prod.tsum_le_tsum hrow_le (hslice_sum.mul_left _)).trans_eq tsum_mul_left).trans
    (mul_le_mul_of_nonneg_left hslice_le (mul_nonneg (mul_nonneg zero_le_two
      (uniformTailHolderConst_pos hs hμ₁).le) (Real.rpow_nonneg hn_pos.le _)))).trans_eq
    (by rw [uniformTruncErrConst_eq]; dsimp only [β, α]; ring)

/-- Uniform approximation error bound for hyperbolic cross truncation on exact Fourier-Legendre
coefficients for `1 ≤ r`, `1 ≤ s`, `2 * r - 1 / s + 3 / 2 < μ₁`, `μ₁ - 2 * r < μ₂`, and
`1 ≤ γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * r + 1 / s - 3 / 2)`. -/
theorem norm_partialDerivC_sub_truncationHC_le {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) :
    ∃ c > 0, ∀ (f : L2Square), MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ‖partialDerivC r f - truncationHC_C r n γ (flCoeffSeq f)‖ ≤
        c * smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) :=
  ⟨uniformTruncErrConst r s μ₁ μ₂ γ, uniformTruncErrConst_pos hs hμ₁ hγ2,
    fun _ hf _ hn ↦ norm_partialDerivC_sub_truncationHC_le_explicit hr hs hμ₁ hμ₂ hγ1 hγ2 hf hn⟩

/-! ### 3. Uniform data-perturbation error -/

/-- Explicit constant `6 * 2 ^ (2 * r + 3 / 2)` in the `C(Q)` hyperbolic cross perturbation
bound. -/
def uniformPertErrConst (r : ℕ) : ℝ := 6 * (2 : ℝ) ^ (2 * (r : ℝ) + 3 / 2)

theorem uniformPertErrConst_def (r : ℕ) :
    uniformPertErrConst r = 6 * (2 : ℝ) ^ (2 * (r : ℝ) + 3 / 2) := rfl

/-- Positivity of `uniformPertErrConst r`. -/
theorem uniformPertErrConst_pos (r : ℕ) : 0 < uniformPertErrConst r := by
  rw [uniformPertErrConst_def]; positivity

/-- Explicit-constant uniform data-perturbation bound on hyperbolic cross truncation. -/
theorem norm_truncationHC_C_sub_le_explicit {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {γ : ℝ} (hγ : 1 ≤ γ) {δ : ℝ} {f : L2Square} {fδ : ℕ × ℕ → ℝ}
    (hpert : IsPerturbedCoeff p δ f fδ) (n : ℕ) :
    ‖truncationHC_C r n γ (flCoeffSeq f) - truncationHC_C r n γ fδ‖ ≤
      uniformPertErrConst r * δ * (n : ℝ) ^ (2 * (r : ℝ) - invExponent p + 3 / 2) := by
  have hδ : 0 ≤ δ := nonneg_of_isPerturbedCoeff hpert
  let η := 2 * (r : ℝ) - invExponent p + 3 / 2
  have hη : 5 / 2 ≤ η := by
    dsimp only [η]; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, invExponent_le_one hp]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · rw [truncationHC_C_def, truncationOpC_def, hyperbolicCross_empty_of_lt hr, Finset.sum_empty,
      truncationHC_C_def, truncationOpC_def, hyperbolicCross_empty_of_lt hr, Finset.sum_empty,
      sub_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (uniformPertErrConst_pos r).le hδ)
      (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  · let M := ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊
    let d : ℕ → ℕ := fun j ↦ ⌊(n : ℝ) / underlineNat j ^ γ⌋₊
    have hrow : ∀ j ∈ Finset.Icc 0 M,
        ‖∑ k ∈ Finset.Icc r (d j),
            (flCoeffSeq f (k, j) - fδ (k, j)) • legendreDerivTensorC r k j‖ ≤
          2 * (2 : ℝ) ^ (2 * (r : ℝ) + 3 / 2) * δ * (n : ℝ) ^ η *
            underlineNat j ^ (-2 : ℝ) := fun j _ ↦ by
      have hd_rpow : (d j : ℝ) ^ η ≤ (n : ℝ) ^ η * underlineNat j ^ (-γ * η) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          ((Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (underlineNat_rpow_nonneg j γ))).trans_eq
            (by rw [div_eq_mul_inv, ← Real.rpow_neg (underlineNat_pos j).le]))
          (by linarith)).trans_eq (by
            rw [Real.mul_rpow (Nat.cast_nonneg n) (underlineNat_rpow_nonneg j (-γ)),
              ← Real.rpow_mul (underlineNat_pos j).le])
      have hj_le : underlineNat j ^ (1 / 2 : ℝ) * underlineNat j ^ (-γ * η) ≤
          underlineNat j ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (underlineNat_pos j)]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_underlineNat j) (by nlinarith)
      have hlp := sum_Icc_sub_flCoeff_mul_rpow_le hp hpert hr j (d := d j)
        (α := 2 * (r : ℝ) + 1 / 2) (by positivity)
      rw [show 2 * (r : ℝ) + 1 / 2 + 1 - invExponent p = η by dsimp only [η]; ring,
        show (2 : ℝ) ^ (2 * (r : ℝ) + 1 / 2 + 1) = (2 : ℝ) ^ (2 * (r : ℝ) + 3 / 2) by
          congr 1; ring] at hlp
      have hj_nn : 0 ≤ 2 * underlineNat j ^ (1 / 2 : ℝ) :=
        mul_nonneg zero_le_two (underlineNat_rpow_nonneg j _)
      refine ((((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [flCoeffSeq_apply, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (norm_legendreDerivTensorC_le hr k j)
            (abs_nonneg _)).trans_eq (by ring))).trans_eq (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hlp hj_nn).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_rpow (by positivity))
            hj_nn))).trans ?_
      exact (mul_le_mul_of_nonneg_left hj_le
        (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (2 * (r : ℝ) + 3 / 2) * δ * (n : ℝ) ^ η)).trans_eq'
        (by ring)
    rw [truncationHC_C_sub, truncationHC_C_eq_sum_snd hr n hγ]
    exact (((norm_sum_le _ _).trans (Finset.sum_le_sum hrow)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left (sum_Icc_underlineNat_rpow_neg_le (by norm_num) M)
          (by positivity)).trans_eq (by rw [uniformPertErrConst_def]; ring))

/-- Uniform data-perturbation bound for hyperbolic cross truncation for `1 ≤ r`, `1 ≤ p`, and
`1 ≤ γ`. -/
theorem norm_truncationHC_C_sub_le {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ c > 0, ∀ (f : L2Square) (δ : ℝ) (fδ : ℕ × ℕ → ℝ),
      IsPerturbedCoeff p δ f fδ → ∀ (n : ℕ),
        ‖truncationHC_C r n γ (flCoeffSeq f) - truncationHC_C r n γ fδ‖ ≤
          c * δ * (n : ℝ) ^ (2 * (r : ℝ) - invExponent p + 3 / 2) :=
  ⟨uniformPertErrConst r, uniformPertErrConst_pos r,
    fun _ _ _ hpert n ↦ norm_truncationHC_C_sub_le_explicit hr hp hγ hpert n⟩

/-! ### 4. Combined `C(Q)` recovery error, cutoff complexity, and specializations -/

/-- Combined `C(Q)` recovery error bound on the smoothness space `L^{\overline{\mu}}_{s,2}(Q)`
under balanced cutoffs `n ≍ δ ^ (-1 / (μ₁ - invExponent p + 1 / s))`. -/
theorem norm_partialDerivC_sub_truncationHC_pert_space_le {r : ℕ} (hr : 1 ≤ r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {s μ₁ μ₂ γ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
        (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
          ∀ (f : L2Square), MemSmoothnessClass s μ₁ μ₂ f →
            ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedCoeff p δ f fδ →
              ‖partialDerivC r f - truncationHC_C r n γ fδ‖ ≤
                C * (smoothnessNorm s μ₁ μ₂ f + 1) *
                  δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) /
                    (μ₁ - invExponent p + 1 / s)) := by
  let α := μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2
  let η := 2 * (r : ℝ) - invExponent p + 3 / 2
  let θ := μ₁ - invExponent p + 1 / s
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hη_pos : 0 < η := by
    dsimp only [η]; linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, invExponent_le_one hp]
  have hθ_eq : α + η = θ := by dsimp only [α, η, θ]; ring
  have hθ_pos : 0 < θ := by linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  let A := uniformTruncErrConst r s μ₁ μ₂ γ * c₁ ^ (-α)
  let B := uniformPertErrConst r * c₂ ^ η
  have hA_pos : 0 < A :=
    mul_pos (uniformTruncErrConst_pos hs hμ₁ hγ2) (Real.rpow_pos_of_pos hc₁ _)
  have hB_pos : 0 < B := mul_pos (uniformPertErrConst_pos r) (Real.rpow_pos_of_pos hc₂_pos _)
  refine ⟨A + B, add_pos hA_pos hB_pos, fun δ hδ0 _ n hn hn_lo hn_hi f hf fδ hpert ↦ ?_⟩
  have hn_rpow_neg : (n : ℝ) ^ (-α) ≤ c₁ ^ (-α) * δ ^ (α / θ) :=
    (Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ (Real.rpow_pos_of_pos hδ0 _)) hn_lo
      (by linarith)).trans_eq (by
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hδ0.le _), ← Real.rpow_mul hδ0.le,
          show -1 / θ * -α = α / θ by ring])
  have hn_rpow_pos : δ * (n : ℝ) ^ η ≤ c₂ ^ η * δ ^ (α / θ) := by
    calc δ * (n : ℝ) ^ η
        ≤ δ * (c₂ * δ ^ (-1 / θ)) ^ η :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_hi hη_pos.le) hδ0.le
      _ = c₂ ^ η * (δ ^ (1 : ℝ) * δ ^ (-1 / θ * η)) := by
          rw [Real.mul_rpow hc₂_pos.le (Real.rpow_nonneg hδ0.le _), ← Real.rpow_mul hδ0.le,
            Real.rpow_one]; ring
      _ = c₂ ^ η * δ ^ (α / θ) := by
          rw [← Real.rpow_add hδ0,
            show 1 + -1 / θ * η = α / θ by have := hθ_pos.ne'; rw [← hθ_eq]; field_simp; ring]
  have herr1 := norm_partialDerivC_sub_truncationHC_le_explicit hr hs hμ₁ hμ₂ hγ1 hγ2 hf hn
  have herr2 : ‖truncationHC_C r n γ (flCoeffSeq f) - truncationHC_C r n γ fδ‖ ≤
      uniformPertErrConst r * (c₂ ^ η * δ ^ (α / θ)) :=
    (norm_truncationHC_C_sub_le_explicit hr hp hγ1 hpert n).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn_rpow_pos (uniformPertErrConst_pos r).le)
  rw [show -μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2 = -α by dsimp only [α]; ring] at herr1
  have hnorm_nn : 0 ≤ smoothnessNorm s μ₁ μ₂ f := smoothnessNorm_nonneg s μ₁ μ₂ f
  rw [sub_truncationHC_C_eq_add r n γ (partialDerivC r f) (flCoeffSeq f) fδ]
  refine (((norm_add_le _ _).trans (add_le_add (herr1.trans (mul_le_mul_of_nonneg_left hn_rpow_neg
      (mul_nonneg (uniformTruncErrConst_pos hs hμ₁ hγ2).le hnorm_nn))) herr2)).trans_eq
    (show _ = (A * smoothnessNorm s μ₁ μ₂ f + B) * δ ^ (α / θ) by dsimp only [A, B]; ring)).trans ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hδ0.le _)

/-- Combined `C(Q)` recovery error bound for hyperbolic cross truncation on the unit ball of
`L^{\overline{\mu}}_{s,2}(Q)` under balanced cutoffs
`c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ n ≤
c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s))`. -/
theorem norm_partialDerivC_sub_truncationHC_pert_le {r : ℕ} (hr : 1 ≤ r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {s μ₁ μ₂ γ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
        (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
          ∀ (f : L2Square), InSmoothnessUnitBall s μ₁ μ₂ f →
            ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedCoeff p δ f fδ →
              ‖partialDerivC r f - truncationHC_C r n γ fδ‖ ≤
                C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) /
                  (μ₁ - invExponent p + 1 / s)) := by
  obtain ⟨C, hC, hsp⟩ :=
    norm_partialDerivC_sub_truncationHC_pert_space_le hr hp hs hμ₁ hμ₂ hγ1 hγ2 hc₁ hc₂
  refine ⟨2 * C, mul_pos zero_lt_two hC, fun δ hδ0 hδ1 n hn hlo hhi f hf fδ hpert ↦ ?_⟩
  rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, hf_norm⟩
  exact (hsp hδ0 hδ1 hn hlo hhi f hf_mem fδ hpert).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : smoothnessNorm s μ₁ μ₂ f + 1 ≤ 2) hC.le)
    (Real.rpow_nonneg hδ0.le _)).trans_eq (by ring))

/-- Canonical balanced discretization cutoff `⌈δ ^ (-1 / (μ₁ - invExponent p + 1 / s))⌉₊` for
uniform-metric hyperbolic cross differentiation. -/
def uniformCutoff (p : ℝ≥0∞) (s μ₁ δ : ℝ) : ℕ :=
  ⌈δ ^ (-1 / (μ₁ - invExponent p + 1 / s))⌉₊

theorem uniformCutoff_def (p : ℝ≥0∞) (s μ₁ δ : ℝ) :
    uniformCutoff p s μ₁ δ = ⌈δ ^ (-1 / (μ₁ - invExponent p + 1 / s))⌉₊ := rfl

private lemma uniformCutoff_bounds {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s μ₁ δ : ℝ} (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 ≤ uniformCutoff p s μ₁ δ ∧
      δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (uniformCutoff p s μ₁ δ : ℝ) ∧
      (uniformCutoff p s μ₁ δ : ℝ) ≤ 2 * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) := by
  rw [uniformCutoff_def]
  let θ := μ₁ - invExponent p + 1 / s
  have hθ_pos : 0 < θ := by
    linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, invExponent_le_one hp]
  have hgt : 1 < δ ^ (-1 / θ) := by
    rw [show δ ^ (-1 / θ) = (δ⁻¹) ^ (1 / θ) by
      rw [← Real.rpow_neg_one δ, ← Real.rpow_mul hδ0.le]; congr 1; ring]
    exact Real.one_lt_rpow ((one_lt_inv₀ hδ0).mpr hδ1) (one_div_pos.mpr hθ_pos)
  have hlo : δ ^ (-1 / θ) ≤ (⌈δ ^ (-1 / θ)⌉₊ : ℝ) := Nat.le_ceil _
  have hhi_lt := Nat.ceil_lt_add_one (Real.rpow_nonneg hδ0.le (-1 / θ))
  have h1lt : 1 < ⌈δ ^ (-1 / θ)⌉₊ := by exact_mod_cast hgt.trans_le hlo
  dsimp only [θ] at h1lt ⊢
  exact ⟨by omega, hlo, by linarith⟩

private lemma le_uniformCutoff_of_le_min {r K : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {s μ₁ δ : ℝ} (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) (hδ0 : 0 < δ)
    (hδ : δ ≤ min (1 / 2 : ℝ) ((K : ℝ) ^ (-(μ₁ - invExponent p + 1 / s)))) :
    δ < 1 ∧ (K : ℝ) ≤ δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ∧
      K ≤ uniformCutoff p s μ₁ δ ∧ 2 ≤ uniformCutoff p s μ₁ δ ∧
      δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (uniformCutoff p s μ₁ δ : ℝ) ∧
      (uniformCutoff p s μ₁ δ : ℝ) ≤ 2 * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) := by
  let θ := μ₁ - invExponent p + 1 / s
  have hθ_pos : 0 < θ := by
    linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, invExponent_le_one hp]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hδ1 : δ < 1 := (hδ.trans (min_le_left _ _)).trans_lt (by norm_num)
  obtain ⟨hn2, hlo, hhi⟩ := uniformCutoff_bounds hr hp hμ₁ hδ0 hδ1
  have hKX : (K : ℝ) ≤ δ ^ (-1 / θ) :=
    (Real.rpow_le_rpow_of_nonpos hδ0 (hδ.trans (min_le_right _ _))
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ_pos.le)).trans_eq' (by
        rw [← Real.rpow_mul hK_pos.le,
          show -θ * (-1 / θ) = 1 by have := hθ_pos.ne'; field_simp, Real.rpow_one])
  exact ⟨hδ1, hKX, Nat.cast_le.mp (hKX.trans hlo), hn2, hlo, hhi⟩

/-- Uniform-metric accuracy and sample-complexity bounds for `uniformCutoff` in the regime
`1 < γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * r + 1 / s - 3 / 2)`. -/
theorem exists_cutoff_uniform_of_one_lt {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 < γ)
    (hγ2 : γ < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2)) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := uniformCutoff p s μ₁ δ
        (n : ℝ) / 2 ≤ ((hyperbolicCross r n γ).card : ℝ) ∧
          ((hyperbolicCross r n γ).card : ℝ) ≤ (1 + γ / (γ - 1)) * (n : ℝ) ∧
          c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ ((hyperbolicCross r n γ).card : ℝ) ∧
          ((hyperbolicCross r n γ).card : ℝ) ≤
            c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ∧
          ∀ (f : L2Square), InSmoothnessUnitBall s μ₁ μ₂ f →
            ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedCoeff p δ f fδ →
              ‖partialDerivC r f - truncationHC_C r n γ fδ‖ ≤
                C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) /
                  (μ₁ - invExponent p + 1 / s)) := by
  obtain ⟨C, hC, hpt⟩ := norm_partialDerivC_sub_truncationHC_pert_le hr hp hs hμ₁ hμ₂ hγ1.le hγ2
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  let δ₀ := min (1 / 2 : ℝ) (((2 * r : ℕ) : ℝ) ^ (-(μ₁ - invExponent p + 1 / s)))
  have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have hγ_pos : 0 < 1 + γ / (γ - 1) :=
    add_pos zero_lt_one (div_pos (zero_lt_one.trans hγ1) (sub_pos.mpr hγ1))
  refine ⟨δ₀, ⟨lt_min (by norm_num) (Real.rpow_pos_of_pos h2r_pos _),
      (min_le_left _ _).trans_lt (by norm_num)⟩, C, hC, 1 / 2, by norm_num,
    2 * (1 + γ / (γ - 1)), mul_pos zero_lt_two hγ_pos, fun δ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨hδ1, _, h2rn, hn2, hX_le_n, hn_le_2X⟩ :=
    le_uniformCutoff_of_le_min hr (K := 2 * r) (by omega) hp hμ₁ hδ0 hδ_le
  have hcard_lo := le_card_hyperbolicCross γ h2rn
  have hcard_hi := card_hyperbolicCross_le_of_one_lt hr hγ1 (uniformCutoff p s μ₁ δ)
  have hlo_half : (1 / 2 : ℝ) * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤
      (uniformCutoff p s μ₁ δ : ℝ) / 2 := by linarith
  exact ⟨hcard_lo, hcard_hi, hlo_half.trans hcard_lo,
    hcard_hi.trans ((mul_le_mul_of_nonneg_left hn_le_2X hγ_pos.le).trans_eq (by ring)),
    fun f hf fδ hpert ↦ hpt hδ0 hδ1 (by omega) (by simpa only [one_mul] using hX_le_n)
      hn_le_2X f hf fδ hpert⟩

/-- Uniform-metric accuracy and sample-complexity bounds for `uniformCutoff` at `γ = 1`. -/
theorem exists_cutoff_uniform_of_eq_one {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := uniformCutoff p s μ₁ δ
        (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCross r n 1).card : ℝ) ∧
          ((hyperbolicCross r n 1).card : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) ∧
          c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * Real.log (1 / δ) ≤
            ((hyperbolicCross r n 1).card : ℝ) ∧
          ((hyperbolicCross r n 1).card : ℝ) ≤
            c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * Real.log (1 / δ) ∧
          ∀ (f : L2Square), InSmoothnessUnitBall s μ₁ μ₂ f →
            ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedCoeff p δ f fδ →
              ‖partialDerivC r f - truncationHC_C r n 1 fδ‖ ≤
                C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) /
                  (μ₁ - invExponent p + 1 / s)) := by
  let θ := μ₁ - invExponent p + 1 / s
  have hθ_pos : 0 < θ := by
    linarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, invExponent_le_one hp]
  have hγ2 : (1 : ℝ) < (μ₂ + 1 / s - 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) :=
    (one_lt_div (by linarith)).mpr (by linarith)
  obtain ⟨C, hC, hpt⟩ := norm_partialDerivC_sub_truncationHC_pert_le hr hp hs hμ₁ hμ₂ le_rfl hγ2
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  let δ₀ := min (1 / 2 : ℝ) (((4 * r ^ 2 : ℕ) : ℝ) ^ (-θ))
  have h4r2_pos : (0 : ℝ) < ((4 * r ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 0 < 4 * r ^ 2)
  refine ⟨δ₀, ⟨lt_min (by norm_num) (Real.rpow_pos_of_pos h4r2_pos _),
      (min_le_left _ _).trans_lt (by norm_num)⟩, C, hC, 1 / (4 * θ),
    div_pos zero_lt_one (by positivity), 16 / θ, div_pos (by norm_num) hθ_pos,
    fun δ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨hδ1, h4r2_le_X, h4r2_n, hn2, hX_le_n, hn_le_2X⟩ :=
    le_uniformCutoff_of_le_min hr (K := 4 * r ^ 2) (by nlinarith) hp hμ₁ hδ0 hδ_le
  let X := δ ^ (-1 / θ)
  let n := uniformCutoff p s μ₁ δ
  have h4_le_X : 4 ≤ X := (show (4 : ℝ) ≤ ((4 * r ^ 2 : ℕ) : ℝ) by
    exact_mod_cast (by nlinarith : 4 ≤ 4 * r ^ 2)).trans h4r2_le_X
  have hlog_X : Real.log X = (1 / θ) * Real.log (1 / δ) := by
    rw [show X = (1 / δ) ^ (1 / θ) by
      dsimp only [X]; rw [one_div, ← Real.rpow_neg_one δ, ← Real.rpow_mul hδ0.le]; congr 1; ring,
      Real.log_rpow (one_div_pos.mpr hδ0)]
  have hlog_X_pos : 0 < Real.log X := by
    rw [hlog_X]; exact mul_pos (one_div_pos.mpr hθ_pos) (Real.log_pos ((one_lt_div hδ0).mpr hδ1))
  have hcard_lo_n := quarter_mul_log_le_card_hyperbolicCross_one hr h4r2_n
  have hcard_hi_n := card_hyperbolicCross_one_le hr hn2
  have hlog_lo : Real.log X ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hX_le_n
  have hlog_hi : Real.log (n : ℝ) ≤ 2 * Real.log X :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
      (by nlinarith : (n : ℝ) ≤ X ^ 2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  refine ⟨hcard_lo_n, hcard_hi_n, ?_, ?_, fun f hf fδ hpert ↦
    hpt hδ0 hδ1 (by omega) (by simpa only [one_mul] using hX_le_n) hn_le_2X f hf fδ hpert⟩
  · exact (show (1 / (4 * θ)) * X * Real.log (1 / δ) = (1 / 4 : ℝ) * X * Real.log X by
        rw [hlog_X]; have := hθ_pos.ne'; field_simp).le.trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hX_le_n (by norm_num)) hlog_lo
        hlog_X_pos.le (by positivity)).trans hcard_lo_n)
  · refine hcard_hi_n.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hn_le_2X (by norm_num)) hlog_hi
      (hlog_X_pos.le.trans hlog_lo) (by positivity)).trans_eq ?_)
    rw [hlog_X]; have := hθ_pos.ne'; field_simp; ring

/-- Specialization of the combined `C(Q)` hyperbolic cross recovery bound to `r = 1`, `s = 2`,
and `p = 2` yielding uniform accuracy `O(δ ^ ((μ₁ - 3) / μ₁))`. -/
theorem norm_partialDerivC_one_sub_truncationHC_pert_le_l2_case
    {μ₁ μ₂ γ c₁ c₂ : ℝ} (hμ₁ : 3 < μ₁) (hμ₂ : μ₁ - 2 < μ₂)
    (hγ1 : 1 ≤ γ) (hγ2 : γ < (μ₂ - 1) / (μ₁ - 3)) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        c₁ * δ ^ (-1 / μ₁) ≤ (n : ℝ) → (n : ℝ) ≤ c₂ * δ ^ (-1 / μ₁) →
          ∀ (f : L2Square), InSmoothnessUnitBall 2 μ₁ μ₂ f →
            ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedCoeff 2 δ f fδ →
              ‖partialDerivC 1 f - truncationHC_C 1 n γ fδ‖ ≤ C * δ ^ ((μ₁ - 3) / μ₁) := by
  have hinv2 : invExponent (2 : ℝ≥0∞) = 1 / 2 := by
    rw [invExponent_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]; norm_num
  have hγ2' : γ < (μ₂ + 1 / (2 : ℝ) - 3 / 2) /
      (μ₁ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 3 / 2) := by
    rwa [show μ₂ + 1 / (2 : ℝ) - 3 / 2 = μ₂ - 1 by ring,
      show μ₁ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 3 / 2 = μ₁ - 3 by push_cast; ring]
  obtain ⟨C, hC_pos, hC⟩ := norm_partialDerivC_sub_truncationHC_pert_le
    (r := 1) le_rfl (p := 2) (by norm_num) (s := 2) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) hγ1 hγ2' hc₁ hc₂
  have hθ : μ₁ - invExponent (2 : ℝ≥0∞) + 1 / (2 : ℝ) = μ₁ := by rw [hinv2]; ring
  have hexp : (μ₁ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 3 / 2) /
      (μ₁ - invExponent (2 : ℝ≥0∞) + 1 / (2 : ℝ)) = (μ₁ - 3) / μ₁ := by
    rw [hθ]; push_cast; congr 1; ring
  exact ⟨C, hC_pos, fun δ hδ0 hδ1 n hn hlo hhi f hf fδ hpert ↦
    hexp ▸ hC hδ0 hδ1 hn (by rwa [hθ]) (by rwa [hθ]) f hf fδ hpert⟩

/-- Intended-domain non-vacuity check: exhibits `f ∈ L^{(4,3)}_{2,2}(Q)` in the smoothness unit
ball with `partialDerivC 1 f ≠ 0` and, for every `0 < δ < 1`, a genuinely perturbed sequence
`fδ ≠ flCoeffSeq f` satisfying `IsPerturbedCoeff 2 δ f fδ` and the uniform recovery bound. -/
theorem exists_nontrivial_uniform_recovery_witness :
    ∃ f : L2Square, InSmoothnessUnitBall 2 4 3 f ∧ partialDerivC 1 f ≠ 0 ∧
      ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
        ∃ fδ : ℕ × ℕ → ℝ, fδ ≠ flCoeffSeq f ∧ IsPerturbedCoeff 2 δ f fδ ∧
          ‖partialDerivC 1 f - truncationHC_C 1 (uniformCutoff 2 2 4 δ) (3 / 2) fδ‖ ≤
            C * δ ^ ((1 : ℝ) / 4) := by
  let S : Finset (ℕ × ℕ) := {(1, 1)}
  let f : L2Square := ∑ q ∈ S, (1 : ℝ) • legendreSquareBasis q
  have hf_mem := memSmoothnessClass_sum_legendreBasis (s := 2) (μ₁ := 4) (μ₂ := 3)
    zero_lt_two S fun _ ↦ 1
  have hf_ball : InSmoothnessUnitBall 2 4 3 f := (inSmoothnessUnitBall_iff 2 4 3 f).mpr
    ⟨hf_mem, by rw [smoothnessNorm_sum_legendreBasis zero_lt_two S]; simp [S]⟩
  have hderiv_eq : partialDerivC 1 f = legendreDerivTensorC 1 1 1 := by
    have hhas1 := hasPartialDerivC_partialDerivC (r := 1) le_rfl (s := 2) (μ₁ := 4) (μ₂ := 3)
      (by norm_num) (by norm_num) (by norm_num) hf_mem
    have hhas2 := hasPartialDerivC_sum_legendreTensorC 1 S fun _ ↦ (1 : ℝ)
    rw [show toL2SquareCLM (∑ q ∈ S, (1 : ℝ) • legendreTensorC q.1 q.2) = f by
      simp [f, S, toL2SquareCLM_legendreTensorC]] at hhas2
    simpa [f, S] using hhas1.unique hhas2
  have hf_deriv_ne : partialDerivC 1 f ≠ 0 := by
    rw [hderiv_eq]; intro hzero
    have heval := DFunLike.congr_fun hzero ⟨(1, 1), ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩⟩
    rw [legendreDerivTensorC_apply, ContinuousMap.zero_apply] at heval
    change legendreONDeriv 1 1 1 * legendreON 1 1 = 0 at heval
    have hd1 : 0 < legendreONDeriv 1 1 1 := by
      rw [legendreONDeriv_eq_mullerSum le_rfl 1 1, Nat.sub_self, Finset.Icc_self,
        Finset.sum_singleton, mullerCoeff_one, ite_eq_left ⟨zero_lt_one, odd_one⟩,
        legendreON_at_one]; positivity
    rw [legendreON_at_one] at heval
    exact (mul_pos hd1 (Real.sqrt_pos.mpr (by norm_num))).ne' heval
  obtain ⟨C, hC, hpt⟩ := norm_partialDerivC_one_sub_truncationHC_pert_le_l2_case
    (μ₁ := 4) (μ₂ := 3) (γ := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨f, hf_ball, hf_deriv_ne, C, hC, fun δ hδ0 hδ1 ↦ ?_⟩
  obtain ⟨hn2, hlo, hhi⟩ := uniformCutoff_bounds (r := 1) le_rfl (p := 2) (by norm_num)
    (s := 2) (μ₁ := 4) (by norm_num) hδ0 hδ1
  rw [show (4 : ℝ) - invExponent (2 : ℝ≥0∞) + 1 / 2 = 4 by
    rw [invExponent_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]; norm_num] at hlo hhi
  let fδ : ℕ × ℕ → ℝ := fun q ↦ flCoeff f q.1 q.2 - if q ∈ S then δ else 0
  have hpert : IsPerturbedCoeff 2 δ f fδ :=
    isPerturbedCoeff_of_indicator_finset (by norm_num) (Finset.singleton_nonempty (1, 1)) hδ0.le
      (fun k j ↦ by dsimp only [fδ]; ring) (by simp)
  have herr := hpt hδ0 hδ1 (by omega) (by simpa only [one_mul] using hlo) hhi f hf_ball fδ hpert
  rw [show ((4 : ℝ) - 3) / 4 = 1 / 4 by norm_num] at herr
  exact ⟨fδ, fun heq ↦ hδ0.ne' (by simpa [fδ, S] using congrFun heq (1, 1)), hpert, herr⟩

end Papers.arxiv_2309_05425
