module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "On optimal
   recovering high order partial derivatives of bivariate functions", arXiv:2309.05425,
   https://arxiv.org/abs/2309.05425v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05425/README.md.
-/

public import Papers.arxiv_2309_05425.SmoothnessClass
public import Papers.arxiv_2309_05425.TruncationOp

/-!
# `L²(Q)` Partial Derivative Convergence and Truncation Approximation Bounds

Formalizes the first part of Section 3 of Y. V. Semenova and S. G. Solodky (`arXiv:2309.05425v1`):
row-wise `L²(Q)` convergence of `f^{(r,0)}`, the Fourier-Legendre remainder expansions `\Delta_1`
and `\Delta_2`, and the exact-coefficient hyperbolic cross approximation error bounds for `2 ≤ s`
and `1 ≤ s < 2`.

## Main declarations

* **Derivative convergence and remainder expansion**:
  `norm_partialDerivRowL2_le`, `summable_partialDerivRowL2_of_two_le`,
  `hasPartialDerivL2_partialDerivL2_of_two_le`, `summable_partialDerivRowL2_of_lt_two`,
  `hasPartialDerivL2_partialDerivL2_of_lt_two`, `flCoeff_truncationHC_L2`,
  `flCoeff_partialDerivL2_sub_truncationHC`, `truncationErrDelta1L2`,
  `truncationErrDelta1L2_def`, `truncationErrDelta2L2`, `truncationErrDelta2L2_def`,
  `partialDerivL2_sub_truncationHC_eq_delta1_add_delta2`.
* **Exact-coefficient approximation error bounds**:
  `l2TruncErrConstTwoLe`, `l2TruncErrConstTwoLe_def`, `l2TruncErrConstTwoLe_pos`,
  `norm_partialDerivL2_sub_truncationHC_le_const_of_two_le`,
  `norm_partialDerivL2_sub_truncationHC_le_of_two_le`,
  `norm_partialDerivL2_sub_truncationHC_le_of_lt_two`,
  `norm_partialDerivL2_sub_truncationHC_le_rpow_of_unitBall`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`): Section 3,
  remainder expansion (`\label{Bound_err}`–`\label{Triangle_2HC}`, L397–479) and approximation
  bounds Lemma 3.1 (`\label{lemma_BoundErrHC}`, L426–639) and Lemma 3.2
  (`\label{lemma_Bound1+1}`, L643–650).

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped ENNReal
namespace Papers.arxiv_2309_05425

/-! ### 1. Convergence of `f^{(r,0)}` in `L²(Q)` and Remainder Coefficient Expansion -/

private lemma tsum_mul_le_holder {a b : ℕ → ℝ} {s A B : ℝ} (hs : 1 ≤ s) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (hsa : Summable (fun k ↦ a k ^ s)) (ha_le : (∑' k, a k ^ s) ^ (1 / s) ≤ A)
    (hb₁ : s = 1 → ∀ k, b k ≤ B)
    (hbq : 1 < s → Summable (fun k ↦ b k ^ (s / (s - 1))) ∧
      (∑' k, b k ^ (s / (s - 1))) ^ ((s - 1) / s) ≤ B) :
    Summable (fun k ↦ a k * b k) ∧ ∑' k, a k * b k ≤ A * B := by
  have hA := (Real.rpow_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg (ha k) s) _).trans ha_le
  rcases hs.eq_or_lt with rfl | hgt
  · obtain ⟨hs, hl⟩ := tsum_mul_le_tsum_mul_const ha hb (hb₁ rfl) (by simpa using hsa)
    exact ⟨hs, hl.trans (mul_le_mul_of_nonneg_right (by simpa using ha_le)
      ((hb 0).trans (hb₁ rfl 0)))⟩
  · obtain ⟨hsb, hbq_le⟩ := hbq hgt; obtain ⟨hab, hl⟩ := tsum_mul_le_tsum_rpow_mul ha hb hgt hsa hsb
    exact ⟨hab, hl.trans (mul_le_mul ha_le hbq_le
      (Real.rpow_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg (hb k) _) _) hA)⟩

private lemma rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm a 2]

private lemma div_underlineNat_rpow {n j : ℕ} (hn : 1 ≤ n) (γ e : ℝ) :
    ((n : ℝ) / underlineNat j ^ γ) ^ e = (n : ℝ) ^ e * underlineNat j ^ (-γ * e) := by
  rw [Real.div_rpow (Nat.cast_pos.mpr hn).le (underlineNat_rpow_nonneg j γ), div_eq_mul_inv,
    ← Real.rpow_mul (underlineNat_pos j).le, ← Real.rpow_neg (underlineNat_pos j).le]; ring_nf

private lemma floor_div_underlineNat_le {γ : ℝ} (hγ : 1 ≤ γ) (n j : ℕ) :
    ⌊(n : ℝ) / underlineNat j ^ γ⌋₊ ≤ n :=
  Nat.cast_le.mp <| (Nat.floor_le (div_nonneg (Nat.cast_nonneg n)
    (underlineNat_rpow_nonneg j γ))).trans (div_le_self (Nat.cast_nonneg n)
      (one_le_underlineNat_rpow j (zero_le_one.trans hγ)))

private lemma tsum_sub_sum_Icc {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {u : ℕ → E} (hu : Summable u) (M : ℕ) :
    (∑' i : ℕ, u i) - ∑ i ∈ Finset.Icc 0 M, u i = ∑' i : ℕ, if M + 1 ≤ i then u i else 0 := by
  have hout : ∀ i ∉ Finset.Icc 0 M, (if i ≤ M then u i else 0) = 0 :=
    fun i hi ↦ ite_eq_right fun hle ↦ hi (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hle⟩)
  rw [show ∑ i ∈ Finset.Icc 0 M, u i = ∑' i : ℕ, if i ≤ M then u i else 0 from
    (Finset.sum_congr rfl fun i hi ↦ (ite_eq_left (Finset.mem_Icc.mp hi).2).symm).trans
      (tsum_eq_sum (s := Finset.Icc 0 M) hout).symm,
    ← hu.tsum_sub (summable_of_ne_finset_zero hout)]
  exact tsum_congr fun i ↦ by by_cases hi : i ≤ M <;> simp [hi, show M + 1 ≤ i ↔ ¬i ≤ M by omega]

private lemma muller_weight_le {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (l : ℕ) :
    |(2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
        mullerCoeff r k l| ≤
      (2 : ℝ) ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
  have hm := mullerCoeff_nonneg r k l; rw [abs_of_nonneg (mul_nonneg (by positivity) hm)]
  have hsk := (Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk] :
    (k : ℝ) + 1 / 2 ≤ 2 ^ 2 * (k : ℝ))).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow])
  have hkp : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (2 * (r - 1)) = (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.mpr hk), Nat.cast_mul, Nat.cast_sub hr]
    congr 1; push_cast; ring
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk (by positivity))
    (Real.sqrt_nonneg _)) (mullerCoeff_le_pow hr k l) hm (by positivity)).trans_eq
    (by rw [← hkp, pow_succ]; ring)

/-- Row-wise `L²(Q)` norm bound for `partialDerivRowL2 r f k` (`1 ≤ r`). -/
theorem norm_partialDerivRowL2_le {r : ℕ} (hr : 1 ≤ r) (f : L2Square) (k : ℕ) :
    ‖partialDerivRowL2 r f k‖ ≤ if r ≤ k then (2 : ℝ) ^ (r + 1) *
      (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2) * Real.sqrt (∑' j, (flCoeff f k j) ^ 2) else 0 := by
  by_cases hrk : r ≤ k
  · rw [ite_eq_left hrk]; let A : ℕ → ℝ := fun l ↦
      (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l
    have h0 := summable_flCoeff_sq (legendreDerivTensorL2 r k 0)
    have hu := summable_flCoeff_sq (partialDerivRowL2 r f k)
    have hA : ∑' l, (A l) ^ 2 = ‖legendreDerivTensorL2 r k 0‖ ^ 2 := by
      rw [norm_sq_eq_tsum_flCoeff_sq, h0.tsum_prod' h0.prod_factor]
      exact (tsum_congr fun l ↦ by
        rw [tsum_eq_single 0 fun m hm ↦ by simp [flCoeff_legendreDerivTensorL2 hr, hm]]
        simp [flCoeff_legendreDerivTensorL2 hr, A]).symm
    have hu_sq : ‖partialDerivRowL2 r f k‖ ^ 2 =
        ‖legendreDerivTensorL2 r k 0‖ ^ 2 * ∑' j, (flCoeff f k j) ^ 2 := by
      rw [norm_sq_eq_tsum_flCoeff_sq, hu.tsum_prod' hu.prod_factor, ← hA, ← tsum_mul_right]
      exact tsum_congr fun l ↦ by simp_rw [show ∀ j, (flCoeff (partialDerivRowL2 r f k) l j) ^ 2 =
        (A l) ^ 2 * (flCoeff f k j) ^ 2 from fun j ↦ by rw [flCoeff_partialDerivRowL2 hr, mul_pow],
        tsum_mul_left]
    rw [← Real.sqrt_sq (norm_nonneg _), hu_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (norm_legendreDerivTensorL2_le hr k 0) (Real.sqrt_nonneg _)
  · rw [ite_eq_right hrk, partialDerivRowL2_def, ite_eq_right hrk, norm_zero]

private def jFactorTwoLe (s μ : ℝ) : ℝ := if s = 2 then 1
  else (1 + ((2 * s / (s - 2)) * μ) / (((2 * s / (s - 2)) * μ) - 1)) ^ ((s - 2) / (2 * s))

private lemma jFactorTwoLe_pos {s μ : ℝ} (hs : 2 ≤ s) (hμ : 1 / 2 - 1 / s < μ) :
    0 < jFactorTwoLe s μ ∧ (2 < s → 1 < (2 * s / (s - 2)) * μ) := by
  have hc : 2 < s → 1 < (2 * s / (s - 2)) * μ := fun hgt ↦ by
    have : 0 < (2 * s / (s - 2)) * μ - 1 := by
      rw [show (2 * s / (s - 2)) * μ - 1 = 2 * s * (μ - (1 / 2 - 1 / s)) / (s - 2) by
        have := (sub_pos.mpr hgt).ne'; field_simp]
      exact div_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hgt)
    linarith
  refine ⟨?_, hc⟩; dsimp [jFactorTwoLe]; split_ifs with h2; · exact zero_lt_one
  have hlt := hc (lt_of_le_of_ne hs (Ne.symm h2))
  exact Real.rpow_pos_of_pos (add_pos zero_lt_one (div_pos (by linarith) (by linarith))) _

private lemma tsum_underlineNat_neg_mul_le_of_two_le {s μ : ℝ} (hs : 2 ≤ s) (hμ : 1 / 2 - 1 / s < μ)
    {v : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) (hsum : Summable (fun j ↦ v j ^ s)) :
    Summable (fun j : ℕ ↦ underlineNat j ^ (-2 * μ) * (v j) ^ 2) ∧
      ∑' j : ℕ, underlineNat j ^ (-2 * μ) * (v j) ^ 2 ≤
        (jFactorTwoLe s μ) ^ 2 * ((∑' j : ℕ, v j ^ s) ^ (1 / s)) ^ 2 := by
  have hs_pos : 0 < s := by linarith
  have hts : 0 ≤ ∑' j : ℕ, v j ^ s := tsum_nonneg fun j ↦ Real.rpow_nonneg (hv j) s
  let p' := s / 2; let β := (2 * s / (s - 2)) * μ
  have hap : ∀ j, ((v j) ^ 2) ^ p' = v j ^ s := fun j ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hv j)]; congr 1; dsimp [p']; ring
  have ha_eq : (∑' j, ((v j) ^ 2) ^ p') ^ (1 / p') = ((∑' j, v j ^ s) ^ (1 / s)) ^ 2 := by
    simp_rw [hap]; rw [rpow_two_mul hts]; congr 1; dsimp [p']; field_simp [hs_pos.ne']
  obtain ⟨hhs, hhold⟩ := tsum_mul_le_holder (B := (jFactorTwoLe s μ) ^ 2) (by dsimp [p']; linarith)
    (fun j ↦ sq_nonneg (v j)) (fun j ↦ underlineNat_rpow_nonneg j (-2 * μ))
    (hsum.congr fun j ↦ (hap j).symm) ha_eq.le
    (fun h2 j ↦ by
      have hs2 : s = 2 := by dsimp [p'] at h2; linarith
      subst hs2; dsimp [jFactorTwoLe]; rw [ite_eq_left rfl, one_pow]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_underlineNat j) (by linarith))
    (fun hgt ↦ by
      have hsgt : 2 < s := by dsimp [p'] at hgt; linarith
      have hβ := (jFactorTwoLe_pos hs hμ).2 hsgt
      have hbq : ∀ j, (underlineNat j ^ (-2 * μ)) ^ (p' / (p' - 1)) = underlineNat j ^ (-β) :=
        fun j ↦ by rw [← Real.rpow_mul (underlineNat_pos j).le]; congr 1; dsimp [p', β]
                   have := (sub_pos.mpr hsgt).ne'; field_simp
      refine ⟨(summable_underlineNat_rpow_neg hβ).congr fun j ↦ (hbq j).symm, ?_⟩
      dsimp [jFactorTwoLe]; rw [ite_eq_right hsgt.ne', rpow_two_mul (by positivity),
        show 2 * ((s - 2) / (2 * s)) = (p' - 1) / p' by dsimp [p']; field_simp [hs_pos.ne']]
      simp_rw [hbq]; exact Real.rpow_le_rpow (tsum_nonneg fun j ↦ underlineNat_rpow_nonneg j _)
        (tsum_underlineNat_rpow_neg_le hβ) (div_nonneg (by linarith) (by linarith)))
  refine ⟨hhs.congr fun _ ↦ mul_comm _ _, ?_⟩
  rw [tsum_congr fun j ↦ mul_comm (underlineNat j ^ (-2 * μ)) ((v j) ^ 2)]
  exact hhold.trans_eq (mul_comm _ _)

private lemma summable_partialDerivRowL2_of_row_bound {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ}
    (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ k, r ≤ k → Summable (fun j ↦ underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s) →
      Real.sqrt (∑' j, (flCoeff f k j) ^ 2) ≤
        C * (∑' j, underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s) ^ (1 / s)) :
    Summable (partialDerivRowL2 r f) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hf_sum := (memSmoothnessClass_iff s μ₁ μ₂ f).1 hf
  let sl : ℕ → ℝ := fun k ↦ ∑' j, underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s
  have hsl_nn : ∀ k, 0 ≤ sl k := fun k ↦ tsum_nonneg fun j ↦
    mul_nonneg (underlineNat_rpow_nonneg j _) (Real.rpow_nonneg (abs_nonneg _) s)
  let W : ℕ → ℝ := fun k ↦ underlineNat k ^ μ₁ * sl k ^ (1 / s)
  have hW_nn : ∀ k, 0 ≤ W k := fun k ↦
    mul_nonneg (underlineNat_rpow_nonneg k _) (Real.rpow_nonneg (hsl_nn k) _)
  have hW_sum : Summable (fun k ↦ W k ^ s) := hf_sum.prod.congr fun k ↦ by
    dsimp [W, sl]; rw [Real.mul_rpow (underlineNat_rpow_nonneg k _)
      (Real.rpow_nonneg (hsl_nn k) _), ← Real.rpow_mul (underlineNat_pos k).le,
      ← Real.rpow_mul (hsl_nn k), one_div_mul_cancel hs_pos.ne', Real.rpow_one, mul_comm μ₁ s,
      ← tsum_mul_left]; exact tsum_congr fun _ ↦ mul_assoc _ _ _
  let b : ℕ → ℝ := fun k ↦ if r ≤ k then (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / 2)) else 0
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by dsimp [b]; split_ifs <;> positivity
  let α := (μ₁ - 2 * (r : ℝ) + 1 / 2) * (s / (s - 1))
  let B : ℝ := if s = 1 then 1 else (∑' k : ℕ, b k ^ (s / (s - 1))) ^ ((s - 1) / s)
  have hWb_sum : Summable (fun k ↦ W k * b k) := (tsum_mul_le_holder (B := B) hs hW_nn hb_nn
    hW_sum le_rfl (fun hs1 k ↦ by
      dsimp [B, b]; rw [ite_eq_left hs1]; split_ifs with hrk
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr.trans hrk)
          (by rw [hs1] at hμ₁; linarith)
      · exact zero_le_one)
    (fun hs_gt ↦ by
      have hs1 : 0 < s - 1 := sub_pos.mpr hs_gt
      have hα : 1 < α := by
        have : 0 < α - 1 := by
          rw [show α - 1 = s * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (s - 1) by
            dsimp [α]; field_simp; ring]
          exact div_pos (mul_pos hs_pos (by linarith)) hs1
        linarith
      dsimp [B]; rw [ite_eq_right hs_gt.ne']
      refine ⟨(summable_nat_rpow_neg hα).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_, le_rfl⟩
      dsimp [b]; split_ifs; · rw [← Real.rpow_mul (Nat.cast_nonneg k), neg_mul]
      · rw [Real.zero_rpow (div_pos hs_pos hs1).ne']
        exact Real.rpow_nonneg (Nat.cast_nonneg k) _)).1
  refine Summable.of_norm ((hWb_sum.mul_left ((2 : ℝ) ^ (r + 1) * C)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ (norm_partialDerivRowL2_le hr f k).trans ?_)
  dsimp [b, W, sl]; split_ifs with hrk
  · have hj_sum : Summable (fun j ↦ underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s) :=
      ((hf_sum.prod_factor k).mul_left (underlineNat k ^ (s * μ₁))⁻¹).congr fun j ↦ by
        field_simp [underlineNat_rpow_ne_zero k (s * μ₁)]
    rw [underlineNat_eq_of_one_le (hr.trans hrk)]
    refine (mul_le_mul_of_nonneg_left (hrow k hrk hj_sum) (by positivity)).trans_eq ?_
    rw [show (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2) = (k : ℝ) ^ μ₁ * (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) +
      1 / 2)) by rw [← Real.rpow_add (Nat.cast_pos.mpr (hr.trans hrk))]; congr 1; ring]; ring
  · exact mul_nonneg (mul_nonneg (by positivity) hC) (mul_nonneg (hW_nn k) le_rfl)

/-- Row-wise `L²(Q)` summability of `partialDerivRowL2 r f` (`2 ≤ s`). -/
theorem summable_partialDerivRowL2_of_two_le {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 2 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) : Summable (partialDerivRowL2 r f) := by
  have hJ := (jFactorTwoLe_pos hs (by linarith : 1 / 2 - 1 / s < μ₂)).1
  refine summable_partialDerivRowL2_of_row_bound hr (by linarith) hμ₁ hf hJ.le fun k _ hj_sum ↦ ?_
  have hvs : (fun j ↦ (underlineNat j ^ μ₂ * |flCoeff f k j|) ^ s) =
      fun j ↦ underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s := by
    ext j; rw [Real.mul_rpow (underlineNat_rpow_nonneg j _) (abs_nonneg _),
      ← Real.rpow_mul (underlineNat_pos j).le, mul_comm μ₂ s]
  obtain ⟨_, hbound⟩ := tsum_underlineNat_neg_mul_le_of_two_le hs
    (by linarith : 1 / 2 - 1 / s < μ₂)
    (fun j ↦ mul_nonneg (underlineNat_rpow_nonneg j _) (abs_nonneg _)) (hvs ▸ hj_sum)
  have hterm : (fun j ↦
      underlineNat j ^ (-2 * μ₂) * (underlineNat j ^ μ₂ * |flCoeff f k j|) ^ 2) =
      fun j ↦ (flCoeff f k j) ^ 2 := by
    ext j; rw [mul_pow, ← mul_assoc, rpow_two_mul (underlineNat_pos j).le,
      ← Real.rpow_add (underlineNat_pos j), neg_mul, neg_add_cancel, Real.rpow_zero, one_mul,
      sq_abs]
  rw [hterm, hvs, ← mul_pow] at hbound
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (mul_nonneg hJ.le (Real.rpow_nonneg
    (tsum_nonneg fun j ↦ mul_nonneg (underlineNat_rpow_nonneg j _)
      (Real.rpow_nonneg (abs_nonneg _) s)) _)))

/-- Convergence of `f^{(r,0)}` in `L²(Q)` (`2 ≤ s`, `2r - 1/s + 1/2 < μ₁`, `μ₁ - 2r < μ₂`). -/
theorem hasPartialDerivL2_partialDerivL2_of_two_le {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs : 2 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) : HasPartialDerivL2 r f (partialDerivL2 r f) :=
  hasPartialDerivL2_of_summable (summable_partialDerivRowL2_of_two_le hr hs hμ₁ hμ₂ hf)

/-- Row-wise `L²(Q)` summability of `partialDerivRowL2 r f` (`1 ≤ s < 2`). -/
theorem summable_partialDerivRowL2_of_lt_two {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : 0 ≤ μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) : Summable (partialDerivRowL2 r f) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  refine summable_partialDerivRowL2_of_row_bound hr hs1 hμ₁ hf zero_le_one fun k _ hj_sum ↦ ?_
  rw [one_mul, Real.sqrt_eq_rpow]
  have hle : ∀ j, |flCoeff f k j| ^ s ≤ underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s := fun j ↦
    le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) s)
      (one_le_underlineNat_rpow j (mul_nonneg hs_pos.le hμ₂))
  have habs := hj_sum.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (abs_nonneg _) s) hle
  obtain ⟨_, hlp⟩ := tsum_rpow_le_rpow_tsum (fun j ↦ abs_nonneg (flCoeff f k j)) hs_pos hs2.le habs
  rw [show (fun j ↦ (flCoeff f k j) ^ 2) = fun j ↦ |flCoeff f k j| ^ (2 : ℝ) by
    ext j; rw [Real.rpow_ofNat, sq_abs]]
  exact hlp.trans (Real.rpow_le_rpow (tsum_nonneg fun j ↦ Real.rpow_nonneg (abs_nonneg _) s)
    (habs.tsum_le_tsum hle hj_sum) (one_div_nonneg.mpr hs_pos.le))

/-- Convergence of `f^{(r,0)}` in `L²(Q)` (`1 ≤ s < 2`, `2r - 1/s + 1/2 < μ₁`, `0 ≤ μ₂`). -/
theorem hasPartialDerivL2_partialDerivL2_of_lt_two {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : 0 ≤ μ₂) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) : HasPartialDerivL2 r f (partialDerivL2 r f) :=
  hasPartialDerivL2_of_summable (summable_partialDerivRowL2_of_lt_two hr hs1 hs2 hμ₁ hμ₂ hf)

/-- Exact `(l, j)`-th Fourier-Legendre coefficient of `truncationHC_L2 r n γ c` (`1 ≤ r`). -/
theorem flCoeff_truncationHC_L2 {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (γ : ℝ) (c : ℕ × ℕ → ℝ) (l j : ℕ) :
    flCoeff (truncationHC_L2 r n γ c) l j = ∑ k ∈ Finset.Icc r n,
      if (k, j) ∈ hyperbolicCross r n γ then (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * c (k, j) else 0 := by
  rw [truncationHC_L2_def, truncationOpL2_def, flCoeff_eq_inner, inner_sum]
  simp_rw [← flCoeff_eq_inner]
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hsub : ((Finset.Icc r n).filter fun k ↦ (k, j) ∈ hyperbolicCross r n γ).map emb ⊆
      hyperbolicCross r n γ := fun _ hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨_, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
  rw [← Finset.sum_subset hsub fun ⟨k, m⟩ hm hnot ↦ by
    rw [flCoeff_smul, flCoeff_legendreDerivTensorL2 hr k m l j]; split_ifs with hjm
    · subst hjm; exact absurd (Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨fst_ge_of_mem_hyperbolicCross hm, fst_le_of_mem_hyperbolicCross hm⟩, hm⟩, rfl⟩) hnot
    · exact mul_zero _, Finset.sum_map, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change flCoeff (c (k, j) • legendreDerivTensorL2 r k j) l j = _
  rw [flCoeff_smul, flCoeff_legendreDerivTensorL2 hr k j l j, ite_eq_left rfl]; ring

/-- Series formula for `flCoeff (partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)) l j`. -/
theorem flCoeff_partialDerivL2_sub_truncationHC {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (γ : ℝ)
    {f : L2Square} (hsum : Summable (partialDerivRowL2 r f)) (l j : ℕ) :
    flCoeff (partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)) l j =
      ∑' k : ℕ, if r ≤ k ∧ (k, j) ∉ hyperbolicCross r n γ then (2 : ℝ) ^ r *
        Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l *
          flCoeff f k j else 0 := by
  let T : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
    Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * flCoeff f k j
  have h1 : Summable (fun k : ℕ ↦ if r ≤ k then T k else 0) :=
    (hasSum_flCoeff hsum.hasSum l j).summable.congr fun k ↦ flCoeff_partialDerivRowL2_ite hr f k l j
  have hout : ∀ k ∉ Finset.Icc r n, (if (k, j) ∈ hyperbolicCross r n γ then T k else 0) = 0 :=
    fun k hk ↦ ite_eq_right fun hm ↦ hk (Finset.mem_Icc.mpr
      ⟨fst_ge_of_mem_hyperbolicCross hm, fst_le_of_mem_hyperbolicCross hm⟩)
  rw [flCoeff_sub, partialDerivL2_def, flCoeff_tsum hsum l j, flCoeff_truncationHC_L2 hr]
  simp_rw [flCoeff_partialDerivRowL2_ite hr f _ l j, flCoeffSeq_apply]
  rw [show ∑ k ∈ Finset.Icc r n, (if (k, j) ∈ hyperbolicCross r n γ then T k else 0) =
      ∑' k : ℕ, if (k, j) ∈ hyperbolicCross r n γ then T k else 0 from
      (tsum_eq_sum (s := Finset.Icc r n) hout).symm,
    ← h1.tsum_sub (summable_of_ne_finset_zero hout)]
  exact tsum_congr fun k ↦ by
    by_cases hm : (k, j) ∈ hyperbolicCross r n γ
    · simp [fst_ge_of_mem_hyperbolicCross hm, hm]
    · by_cases hrk : r ≤ k <;> simp [hrk, hm, T]

/-- High-frequency `k`-tail `\Delta_1` (`k ≥ n + 1`) of the `L²(Q)` truncation error. -/
@[expose] def truncationErrDelta1L2 (r n : ℕ) (f : L2Square) : L2Square :=
  ∑' k : ℕ, if n + 1 ≤ k then partialDerivRowL2 r f k else 0

/-- Definitional unfolding of `truncationErrDelta1L2`. -/
theorem truncationErrDelta1L2_def (r n : ℕ) (f : L2Square) :
    truncationErrDelta1L2 r n f = ∑' k : ℕ, if n + 1 ≤ k then partialDerivRowL2 r f k else 0 := rfl

/-- Hyperbolic-cross complement `\Delta_2` (`r ≤ k ≤ n`, `j > (n / k)^{1/γ}`). -/
@[expose] def truncationErrDelta2L2 (r n : ℕ) (γ : ℝ) (f : L2Square) : L2Square :=
  ∑ k ∈ Finset.Icc r n, ∑' j : ℕ,
    if ((n : ℝ) / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then flCoeff f k j • legendreDerivTensorL2 r k j
    else 0

/-- Definitional unfolding of `truncationErrDelta2L2`. -/
theorem truncationErrDelta2L2_def (r n : ℕ) (γ : ℝ) (f : L2Square) :
    truncationErrDelta2L2 r n γ f = ∑ k ∈ Finset.Icc r n, ∑' j : ℕ,
      if ((n : ℝ) / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then flCoeff f k j • legendreDerivTensorL2 r k j
      else 0 := rfl

/-- Remainder decomposition `f^{(r,0)} - \mathcal{D}_{n,\gamma}^{(r,0)} f = \Delta_1 + \Delta_2`. -/
theorem partialDerivL2_sub_truncationHC_eq_delta1_add_delta2 {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    {γ : ℝ} (hγ : 1 ≤ γ) {f : L2Square} (hsum : Summable (partialDerivRowL2 r f)) :
    partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f) =
      truncationErrDelta1L2 r n f + truncationErrDelta2L2 r n γ f := by
  have h1 : partialDerivL2 r f - ∑ k ∈ Finset.Icc r n, partialDerivRowL2 r f k =
      truncationErrDelta1L2 r n f := by
    rw [Finset.sum_subset (Finset.Icc_subset_Icc (Nat.zero_le r) le_rfl) fun k hk hnot ↦ by
      rw [partialDerivRowL2_def, ite_eq_right fun hrk ↦
        hnot (Finset.mem_Icc.mpr ⟨hrk, (Finset.mem_Icc.mp hk).2⟩)],
      partialDerivL2_def, truncationErrDelta1L2_def, tsum_sub_sum_Icc hsum n]
  have h2 : ∑ k ∈ Finset.Icc r n, partialDerivRowL2 r f k -
      truncationHC_L2 r n γ (flCoeffSeq f) = truncationErrDelta2L2 r n γ f := by
    rw [truncationHC_L2_eq_sum_fst hr n hγ, truncationErrDelta2L2_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; have hrk := (Finset.mem_Icc.mp hk).1
    have hR : 0 ≤ ((n : ℝ) / (k : ℝ)) ^ (1 / γ) :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_pos.mpr (hr.trans hrk)).le) _
    rw [partialDerivRowL2_def, ite_eq_left hrk]; simp_rw [flCoeffSeq_apply]
    rw [tsum_sub_sum_Icc (summable_partialDerivRowTermL2 r f k) ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊]
    exact tsum_congr fun j ↦ by simp only [show ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊ + 1 ≤ j ↔
      ((n : ℝ) / (k : ℝ)) ^ (1 / γ) < (j : ℝ) by
        rw [← not_lt, Nat.lt_succ_iff, Nat.le_floor_iff hR, not_le]]
  rw [← h1, ← h2]; abel

/-! ### 2. Approximation Error Bounds in `L²(Q)` -/

private lemma flCoeff_sub_truncationHC_sq_le {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {f : L2Square} (hf : MemSmoothnessClass s μ₁ μ₂ f)
    (hsum : Summable (partialDerivRowL2 r f)) (n l j : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hcut : ∀ k, r ≤ k → (k, j) ∉ hyperbolicCross r n γ → l + r ≤ k → M ≤ k) :
    (flCoeff (partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)) l j) ^ 2 ≤
      (2 : ℝ) ^ (2 * r + 4) * ((l : ℝ) + 1 / 2) * underlineNat j ^ (-2 * μ₂) *
        (smoothnessSlice s μ₁ μ₂ f j) ^ 2 *
        (M : ℝ) ^ (-2 * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) - 2) := by
  rw [flCoeff_partialDerivL2_sub_truncationHC hr n γ hsum l j]
  let g : ℕ → ℝ := fun k ↦ if r ≤ k ∧ (k, j) ∉ hyperbolicCross r n γ then (2 : ℝ) ^ r *
    Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * flCoeff f k j
    else 0
  let maj : ℕ → ℝ := fun k ↦
    if M ≤ k then |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) else 0
  obtain ⟨hmaj_sum, hmaj_tsum⟩ := tsum_tail_flCoeff_mul_rpow_le hs hμ₁ hf j hM
  let W := (2 : ℝ) ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2)
  have hg_le : ∀ k, |g k| ≤ W * maj k := fun k ↦ by
    dsimp [g, maj, W]; split_ifs with h1 h2
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_right
        (muller_weight_le hr (hr.trans h1.1) l) (abs_nonneg _)).trans_eq (by ring)
    · by_cases hlr : l + r ≤ k
      · exact absurd (hcut k h1.1 h1.2 hlr) h2
      · rw [mullerCoeff_eq_zero_of_gt hr (lt_of_not_ge hlr)]; simp
    · rw [abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _))
    · simp
  have hg_abs := (hmaj_sum.mul_left W).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hg_le
  have habs_le : |∑' k, g k| ≤ (2 : ℝ) ^ (r + 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
      underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
      (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
    have hnorm : |∑' k, g k| ≤ ∑' k, |g k| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (by simpa only [Real.norm_eq_abs] using hg_abs : Summable fun k ↦ ‖g k‖)
    refine hnorm.trans ((hg_abs.tsum_le_tsum hg_le (hmaj_sum.mul_left W)).trans ?_)
    rw [tsum_mul_left]
    have h2 : tailHolderConst r s μ₁ * underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
        (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) ≤ 2 * (underlineNat j ^ (-μ₂) *
          smoothnessSlice s μ₁ μ₂ f j * (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2))) := by
      rw [mul_assoc (tailHolderConst r s μ₁), mul_assoc (tailHolderConst r s μ₁)]
      exact mul_le_mul_of_nonneg_right (tailHolderConst_le_two hs hμ₁) (mul_nonneg (mul_nonneg
        (underlineNat_rpow_nonneg j _) (smoothnessSlice_nonneg s μ₁ μ₂ f j))
        (Real.rpow_nonneg (Nat.cast_nonneg M) _))
    exact (mul_le_mul_of_nonneg_left (hmaj_tsum.trans h2) (by positivity)).trans_eq
      (by dsimp [W]; rw [show (2 : ℝ) ^ (r + 2) = (2 : ℝ) ^ (r + 1) * 2 by rw [pow_succ]]; ring)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2; rw [sq_abs] at hsq; refine hsq.trans_eq ?_
  simp only [mul_pow]; rw [← pow_mul, show (r + 2) * 2 = 2 * r + 4 by omega,
    Real.sq_sqrt (by positivity), rpow_two_mul (underlineNat_pos j).le, mul_neg, ← neg_mul,
    rpow_two_mul (Nat.cast_nonneg M),
    show 2 * -(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2) = -2 * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) - 2 by
      ring]

private lemma tsum_max_rpow_le {α₁ : ℝ} (hα₁ : 0 < α₁) {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 1 / 2) * ((max K (l + 1) : ℕ) : ℝ) ^ (-2 * α₁ - 2)) ∧
      ∑' l : ℕ, ((l : ℝ) + 1 / 2) * ((max K (l + 1) : ℕ) : ℝ) ^ (-2 * α₁ - 2) ≤
        ((3 * α₁ + 1) / (2 * α₁)) * (K : ℝ) ^ (-2 * α₁) := by
  let u : ℕ → ℝ := fun l ↦ ((l : ℝ) + 1 / 2) * ((max K (l + 1) : ℕ) : ℝ) ^ (-2 * α₁ - 2)
  let u₁ : ℕ → ℝ := fun l ↦ if l < K then u l else 0
  let u₂ : ℕ → ℝ := fun l ↦ if K ≤ l then u l else 0
  have hu₁_out : ∀ l ∉ Finset.Icc 0 (K - 1), u₁ l = 0 := fun l hl ↦
    ite_eq_right fun hlt ↦ hl (Finset.mem_Icc.mpr ⟨Nat.zero_le l, by omega⟩)
  have h2α : 1 < 2 * α₁ + 1 := by linarith
  have hu₂_le : ∀ l, u₂ l ≤ if K ≤ l then (l : ℝ) ^ (-(2 * α₁ + 1)) else 0 := fun l ↦ by
    dsimp [u₂, u]; split_ifs with hKl
    · have hl1 : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
      have hadd := Real.rpow_add hl1 1 (-2 * α₁ - 2)
      rw [Real.rpow_one, show 1 + (-2 * α₁ - 2) = -(2 * α₁ + 1) by ring] at hadd
      rw [max_eq_right (by omega : K ≤ l + 1)]
      exact (mul_le_mul_of_nonneg_right (by push_cast; linarith)
        (Real.rpow_nonneg hl1.le _)).trans (hadd.symm ▸ Real.rpow_le_rpow_of_nonpos
          (Nat.cast_pos.mpr (hK.trans hKl)) (by exact_mod_cast Nat.le_succ l) (by linarith))
    · exact le_rfl
  have htail : Summable (fun k : ℕ ↦ if K ≤ k then (k : ℝ) ^ (-(2 * α₁ + 1)) else 0) :=
    (summable_nat_rpow_neg h2α).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun k ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg k) _]
  have hu₁_sum : Summable u₁ := summable_of_ne_finset_zero hu₁_out
  have hu₂_sum := htail.of_nonneg_of_le (fun _ ↦ by dsimp [u₂, u]; split_ifs <;> positivity) hu₂_le
  have hu_eq : ∀ l, u l = u₁ l + u₂ l := fun l ↦ by
    by_cases hlt : l < K <;> simp [u₁, u₂, hlt, not_le.mpr, not_lt.mp]
  refine ⟨(hu₁_sum.add hu₂_sum).congr fun l ↦ (hu_eq l).symm, ?_⟩
  have h1 : ∑' l, u₁ l = (1 / 2 : ℝ) * (K : ℝ) ^ (-2 * α₁) := by
    rw [tsum_eq_sum (s := Finset.Icc 0 (K - 1)) hu₁_out, show ∑ l ∈ Finset.Icc 0 (K - 1), u₁ l =
      (∑ l ∈ Finset.Icc 0 (K - 1), ((l : ℝ) + 1 / 2)) * (K : ℝ) ^ (-2 * α₁ - 2) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        dsimp [u₁, u]; rw [ite_eq_left (by have := (Finset.mem_Icc.mp hl).2; omega),
          max_eq_left (by have := (Finset.mem_Icc.mp hl).2; omega)],
      sum_Icc_add_half (K - 1), show K - 1 + 1 = K by omega, div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ),
      mul_assoc, ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_add (Nat.cast_pos.mpr hK), one_div]
    congr 2; push_cast; ring
  have h2 : ∑' l, u₂ l ≤ ((2 * α₁ + 1) / (2 * α₁)) * (K : ℝ) ^ (-2 * α₁) :=
    (hu₂_sum.tsum_le_tsum hu₂_le htail).trans (by
      simpa [show 2 * α₁ + 1 - 1 = 2 * α₁ by ring, show 1 - (2 * α₁ + 1) = -2 * α₁ by ring]
        using tsum_from_rpow_neg_le h2α hK)
  rw [tsum_congr hu_eq, hu₁_sum.tsum_add hu₂_sum, h1]
  exact (add_le_add_right h2 _).trans_eq (by field_simp [show 2 * α₁ ≠ 0 by positivity]; ring)

private lemma norm_partialDerivL2_sub_truncationHC_le_of_j_bound {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hγ : 1 ≤ γ)
    {f : L2Square} (hf : MemSmoothnessClass s μ₁ μ₂ f) (hsum : Summable (partialDerivRowL2 r f))
    {J : ℝ} (hJ : 0 ≤ J) (hj_sum : Summable (fun j : ℕ ↦
      underlineNat j ^ (-2 * (μ₂ - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))) *
        (smoothnessSlice s μ₁ μ₂ f j) ^ 2))
    (hj_bound : ∑' j : ℕ, underlineNat j ^ (-2 * (μ₂ - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))) *
        (smoothnessSlice s μ₁ μ₂ f j) ^ 2 ≤ J ^ 2 * (smoothnessNorm s μ₁ μ₂ f) ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
      (2 : ℝ) ^ (r + 2) * Real.sqrt ((3 * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) + 1) /
        (2 * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))) * J *
        smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
  let α₁ := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2; have hα₁ : 0 < α₁ := by dsimp [α₁]; linarith
  let diff := partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)
  have hswap : Summable (fun q : ℕ × ℕ ↦ (flCoeff diff q.2 q.1) ^ 2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_flCoeff_sq diff)
  let K₀ := (2 : ℝ) ^ (2 * r + 4) * ((3 * α₁ + 1) / (2 * α₁)) * (n : ℝ) ^ (-2 * α₁)
  have hj_slice : ∀ j, ∑' l, (flCoeff diff l j) ^ 2 ≤
      K₀ * (underlineNat j ^ (-2 * (μ₂ - γ * α₁)) * (smoothnessSlice s μ₁ μ₂ f j) ^ 2) := fun j ↦ by
    let x := (n : ℝ) / underlineNat j ^ γ
    have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hn) (underlineNat_rpow_pos j γ)
    obtain ⟨hmax_sum, hmax_tsum⟩ := tsum_max_rpow_le hα₁ (Nat.succ_pos ⌊x⌋₊)
    let Cj := (2 : ℝ) ^ (2 * r + 4) * underlineNat j ^ (-2 * μ₂) * (smoothnessSlice s μ₁ μ₂ f j) ^ 2
    have hK_rpow : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ (-2 * α₁) ≤
        (n : ℝ) ^ (-2 * α₁) * underlineNat j ^ (2 * γ * α₁) :=
      (Real.rpow_le_rpow_of_nonpos hx_pos (by push_cast; exact (Nat.lt_floor_add_one x).le)
        (by linarith)).trans_eq (by rw [div_underlineNat_rpow hn]; congr 2; ring)
    refine ((hswap.prod_factor j).tsum_le_tsum (fun l ↦ (flCoeff_sub_truncationHC_sq_le hr hs hμ₁ hf
        hsum n l j (M := max (⌊x⌋₊ + 1) (l + 1)) (le_max_of_le_left (Nat.succ_pos _))
        fun k hrk hnot hlr ↦ max_le (Nat.add_one_le_iff.mpr ((Nat.floor_lt hx_pos.le).mpr
          (lt_of_not_ge fun hle ↦
            hnot ((mem_hyperbolicCross_iff_div_underlineNat hr hγ k j).mpr ⟨hrk, hle⟩))))
          (by omega)).trans_eq (by dsimp [Cj, α₁]; ring)) (hmax_sum.mul_left Cj)).trans ?_
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (hmax_tsum.trans (mul_le_mul_of_nonneg_left hK_rpow
      (by positivity))) (mul_nonneg (mul_nonneg (by positivity) (underlineNat_rpow_nonneg j _))
        (sq_nonneg _))).trans_eq ?_
    dsimp [Cj, K₀]; rw [show underlineNat j ^ (-2 * (μ₂ - γ * α₁)) =
      underlineNat j ^ (-2 * μ₂) * underlineNat j ^ (2 * γ * α₁) by
        rw [← Real.rpow_add (underlineNat_pos j)]; congr 1; ring]; ring
  have hsq : ‖diff‖ ^ 2 ≤ ((2 : ℝ) ^ (r + 2) * Real.sqrt ((3 * α₁ + 1) / (2 * α₁)) * J *
      smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 := by
    rw [norm_sq_eq_tsum_flCoeff_sq, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
    change ∑' q : ℕ × ℕ, (flCoeff diff q.2 q.1) ^ 2 ≤ _; rw [hswap.tsum_prod' hswap.prod_factor]
    refine (hswap.prod.tsum_le_tsum hj_slice (hj_sum.mul_left K₀)).trans ?_; rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hj_bound (by dsimp [K₀]; positivity)).trans_eq ?_
    dsimp [K₀]; rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul,
      show (r + 2) * 2 = 2 * r + 4 by omega, Real.sq_sqrt (by positivity),
      rpow_two_mul (Nat.cast_nonneg n),
      show 2 * (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) = -2 * α₁ by dsimp [α₁]; ring]; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hJ)
    (smoothnessNorm_nonneg _ _ _ _)) (Real.rpow_nonneg (Nat.cast_nonneg n) _))).2

/-- Explicit closed-form approximation-error constant in `L²(Q)` for `2 ≤ s`. -/
@[expose] def l2TruncErrConstTwoLe (r : ℕ) (s μ₁ μ₂ γ : ℝ) : ℝ :=
  let α₁ := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2; let β := (2 * s / (s - 2)) * (μ₂ - γ * α₁)
  (2 : ℝ) ^ (r + 2) * Real.sqrt ((3 * α₁ + 1) / (2 * α₁)) *
    if s = 2 then 1 else (1 + β / (β - 1)) ^ ((s - 2) / (2 * s))

/-- Definitional unfolding of `l2TruncErrConstTwoLe`. -/
theorem l2TruncErrConstTwoLe_def (r : ℕ) (s μ₁ μ₂ γ : ℝ) :
    l2TruncErrConstTwoLe r s μ₁ μ₂ γ =
      let α₁ := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2; let β := (2 * s / (s - 2)) * (μ₂ - γ * α₁)
      (2 : ℝ) ^ (r + 2) * Real.sqrt ((3 * α₁ + 1) / (2 * α₁)) *
        if s = 2 then 1 else (1 + β / (β - 1)) ^ ((s - 2) / (2 * s)) := rfl

/-- Positivity of `l2TruncErrConstTwoLe r s μ₁ μ₂ γ` in the admissible parameter regime. -/
theorem l2TruncErrConstTwoLe_pos (r : ℕ) {s μ₁ μ₂ γ : ℝ} (hs : 2 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) :
    0 < l2TruncErrConstTwoLe r s μ₁ μ₂ γ := by
  rw [l2TruncErrConstTwoLe_def]; dsimp only
  have hγα := (lt_div_iff₀ (by linarith : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)).mp hγ2
  exact mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))))
    (jFactorTwoLe_pos hs (μ := μ₂ - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) (by linarith)).1

/-- Explicit-constant `L²(Q)` approximation error bound (`2 ≤ s`). -/
theorem norm_partialDerivL2_sub_truncationHC_le_const_of_two_le {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) {n : ℕ} (hn : 1 ≤ n) :
    ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
      l2TruncErrConstTwoLe r s μ₁ μ₂ γ * smoothnessNorm s μ₁ μ₂ f *
        (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
  have hs_pos : 0 < s := by linarith
  have hγα := (lt_div_iff₀ (by linarith : 0 < μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)).mp hγ2
  have hμ_gt : 1 / 2 - 1 / s < μ₂ - γ * (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) := by linarith
  obtain ⟨hj_sum, hj_le⟩ := tsum_underlineNat_neg_mul_le_of_two_le hs hμ_gt
    (fun j ↦ smoothnessSlice_nonneg s μ₁ μ₂ f j) (summable_smoothnessSlice_rpow hs_pos hf)
  rw [rpow_tsum_smoothnessSlice_rpow hs_pos hf] at hj_le; rw [l2TruncErrConstTwoLe_def]
  exact norm_partialDerivL2_sub_truncationHC_le_of_j_bound hr (by linarith) hμ₁ hγ1 hf
    (summable_partialDerivRowL2_of_two_le hr hs hμ₁ hμ₂ hf) (jFactorTwoLe_pos hs hμ_gt).1.le hj_sum
    hj_le hn

/-- `L²(Q)` approximation error bound (`2 ≤ s`, `2r - 1/s + 1/2 < μ₁`, `μ₁ - 2r < μ₂`). -/
theorem norm_partialDerivL2_sub_truncationHC_le_of_two_le {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂)
    (hγ1 : 1 ≤ γ) (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) :
    ∃ c > 0, ∀ (f : L2Square), MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
        c * smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) :=
  ⟨l2TruncErrConstTwoLe r s μ₁ μ₂ γ, l2TruncErrConstTwoLe_pos r hs hμ₁ hγ2, fun _ hf _ hn ↦
    norm_partialDerivL2_sub_truncationHC_le_const_of_two_le hr hs hμ₁ hμ₂ hγ1 hγ2 hf hn⟩

/-- Space-wide homogeneous `L²(Q)` approximation error bound when `1 ≤ s < 2`. -/
theorem norm_partialDerivL2_sub_truncationHC_le_of_lt_two {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) :
    ∃ c > 0, ∀ (f : L2Square), MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
        c * smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
  let α₁ := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2; have hα₁ : 0 < α₁ := by dsimp [α₁]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1; have hγα := (le_div_iff₀ hα₁).mp hγ2
  refine ⟨(2 : ℝ) ^ (r + 2) * Real.sqrt ((3 * α₁ + 1) / (2 * α₁)),
    mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)), fun f hf n hn ↦ ?_⟩
  obtain ⟨hs2_sum, hs2_le⟩ := tsum_rpow_le_rpow_tsum (fun j ↦ smoothnessSlice_nonneg s μ₁ μ₂ f j)
    hs_pos hs2.le (summable_smoothnessSlice_rpow hs_pos hf)
  rw [rpow_tsum_smoothnessSlice_rpow hs_pos hf] at hs2_le
  have hj_term : ∀ j, underlineNat j ^ (-2 * (μ₂ - γ * α₁)) *
      (smoothnessSlice s μ₁ μ₂ f j) ^ 2 ≤ smoothnessSlice s μ₁ μ₂ f j ^ (2 : ℝ) := fun j ↦ by
    rw [Real.rpow_ofNat]; exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_underlineNat j) (by linarith))
  have hj_sum := hs2_sum.of_nonneg_of_le
    (fun j ↦ mul_nonneg (underlineNat_rpow_nonneg j _) (sq_nonneg _)) hj_term
  have hj_bound : ∑' j, underlineNat j ^ (-2 * (μ₂ - γ * α₁)) *
      (smoothnessSlice s μ₁ μ₂ f j) ^ 2 ≤ 1 ^ 2 * (smoothnessNorm s μ₁ μ₂ f) ^ 2 := by
    rw [one_pow, one_mul]; refine (hj_sum.tsum_le_tsum hj_term hs2_sum).trans ?_
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (tsum_nonneg fun j ↦
      Real.rpow_nonneg (smoothnessSlice_nonneg s μ₁ μ₂ f j) _) _) hs2_le 2
    rwa [rpow_two_mul (tsum_nonneg fun j ↦ Real.rpow_nonneg
      (smoothnessSlice_nonneg s μ₁ μ₂ f j) _), show 2 * (1 / (2 : ℝ)) = 1 by norm_num,
      Real.rpow_one] at hpow
  simpa only [mul_one] using norm_partialDerivL2_sub_truncationHC_le_of_j_bound hr hs1 hμ₁ hγ1 hf
    (summable_partialDerivRowL2_of_lt_two hr hs1 hs2 hμ₁ (by linarith) hf) zero_le_one hj_sum
    hj_bound hn

/-- Unit-ball `L²(Q)` approximation error bound with `smoothnessNorm s μ₁ μ₂ f ^ (s / 2)`. -/
theorem norm_partialDerivL2_sub_truncationHC_le_rpow_of_unitBall {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) :
    ∃ c > 0, ∀ (f : L2Square), InSmoothnessUnitBall s μ₁ μ₂ f → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
        c * smoothnessNorm s μ₁ μ₂ f ^ (s / 2) * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) := by
  obtain ⟨c, hc, hb⟩ := norm_partialDerivL2_sub_truncationHC_le_of_lt_two hr hs1 hs2 hμ₁ hμ₂ hγ1 hγ2
  refine ⟨c, hc, fun f hf n hn ↦ (hb f ((inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf).1 hn).trans ?_⟩
  have hx_le : smoothnessNorm s μ₁ μ₂ f ≤ smoothnessNorm s μ₁ μ₂ f ^ (s / 2) := by
    rcases (smoothnessNorm_nonneg s μ₁ μ₂ f).eq_or_lt with h0 | hx_pos
    · rw [← h0, Real.zero_rpow (by linarith : s / 2 ≠ 0)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos
        ((inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf).2 (by linarith : s / 2 ≤ 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le hc.le)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end Papers.arxiv_2309_05425
