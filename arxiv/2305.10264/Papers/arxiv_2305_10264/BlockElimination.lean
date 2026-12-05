module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoria Rudykh, Nikita Shulga, "Difference
   of irrationality measure functions", arXiv:2305.10264, https://arxiv.org/abs/2305.10264, DOI:
   https://doi.org/10.1007/s00605-023-01914-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10264.WordBlocks

/-!
# Quantitative Block Elimination at Threshold `277 / 500`

Generalization of the Section 3 single-letter, consecutive-block, and case-elimination arguments
of Viktoria Rudykh and Nikita Shulga, *Difference of irrationality measure functions*
(`arXiv:2305.10264`), from `C_2 = √(√2 + 1) - 1` to the rational threshold
`277 / 500 = 777 / 500 - 1` (standard Lean axioms only).
-/

public section

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics

/-! ### 1. Complete-quotient bounds and convergent reciprocal helpers -/

private lemma cfIter_eq_pq_add_inv {γ : ℝ} (hγ : Irrational γ) (m : ℕ) :
    cfIter γ m = (cfPartQuot γ m : ℝ) + 1 / cfIter γ (m + 1) := by
  have hfr : Int.fract (cfIter γ m) ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ :=
      Int.fract_eq_zero_iff.mp h0; exact irrational_cfIter hγ m ⟨z, by simpa using hz⟩
  rw [cfPartQuot_def, cfIter_succ, one_div, inv_inv, Int.floor_add_fract]

private lemma cfIter_lt_two_of_pq_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha : cfPartQuot γ m = 1) : cfIter γ m < 2 := by
  rw [cfIter_eq_pq_add_inv hγ m, ha, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt zero_lt_one (one_lt_cfIter_succ hγ m)]

private lemma cfIter_gt_three_halves_of_pq_ge_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : 1 ≤ cfPartQuot γ m) (ha1 : cfPartQuot γ (m + 1) = 1) : 3 / 2 < cfIter γ m := by
  have hy_pos : 0 < cfIter γ (m + 1) := zero_lt_one.trans (one_lt_cfIter_succ hγ m)
  have ha0' : (1 : ℝ) ≤ (cfPartQuot γ m : ℝ) := mod_cast ha0
  rw [cfIter_eq_pq_add_inv hγ m]
  linarith [one_div_lt_one_div_of_lt hy_pos (cfIter_lt_two_of_pq_one hγ ha1)]

private lemma cfIter_lt_five_thirds_of_pq_one_ge_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : 1 ≤ cfPartQuot γ (m + 1)) (ha2 : cfPartQuot γ (m + 2) = 1) :
    cfIter γ m < 5 / 3 := by
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 3 / 2)
    (cfIter_gt_three_halves_of_pq_ge_one_one hγ ha1 ha2)]

private lemma cfIter_gt_eight_fifths_of_pq_one_one_ge_one_one {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) = 1)
    (ha2 : 1 ≤ cfPartQuot γ (m + 2)) (ha3 : cfPartQuot γ (m + 3) = 1) : 8 / 5 < cfIter γ m := by
  have hy_pos : 0 < cfIter γ (m + 1) := zero_lt_one.trans (one_lt_cfIter_succ hγ m)
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt hy_pos
    (cfIter_lt_five_thirds_of_pq_one_ge_one_one hγ ha1 ha2 ha3)]

private lemma cfIter_gt_four_thirds_of_pq_one_le_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) ≤ 2) : 4 / 3 < cfIter γ m := by
  have h1_lt3 : cfIter γ (m + 1) < 3 := by
    have hfl := Int.lt_floor_add_one (cfIter γ (m + 1)); rw [← cfPartQuot_def] at hfl
    have : (cfPartQuot γ (m + 1) : ℝ) ≤ 2 := mod_cast ha1; linarith
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt (zero_lt_one.trans (one_lt_cfIter_succ hγ m)) h1_lt3]

private lemma cfIter_gt_eleven_sevenths_of_pq_one_one_one_le_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 1) (ha1 : cfPartQuot γ (m + 1) = 1)
    (ha2 : cfPartQuot γ (m + 2) = 1) (ha3 : cfPartQuot γ (m + 3) ≤ 2) : 11 / 7 < cfIter γ m := by
  have hy_lt : cfIter γ (m + 1) < 7 / 4 := by
    have hgt := cfIter_gt_four_thirds_of_pq_one_le_two hγ ha2 ha3
    rw [cfIter_eq_pq_add_inv hγ (m + 1), ha1, Int.cast_one]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 4 / 3) hgt]
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_one]
  linarith [one_div_lt_one_div_of_lt (zero_lt_one.trans (one_lt_cfIter_succ hγ m)) hy_lt]

private lemma cfIter_gt_two_of_pq_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha0 : cfPartQuot γ m = 2) : 2 < cfIter γ m := by
  rw [cfIter_eq_pq_add_inv hγ m, ha0, Int.cast_ofNat]
  linarith [one_div_pos.mpr (zero_lt_one.trans (one_lt_cfIter_succ hγ m))]

private lemma cfIter_succ_gt_twelve_fifths_of_pq_two {γ : ℝ} (hγ : Irrational γ) {m : ℕ}
    (ha : cfPartQuot γ m = 2) (hlt : cfIter γ m < 29 / 12) : 12 / 5 < cfIter γ (m + 1) := by
  rw [cfIter_eq_pq_add_inv hγ m, ha, Int.cast_ofNat] at hlt
  have hinv : 1 / cfIter γ (m + 1) < 5 / 12 := by linarith
  rw [div_lt_iff₀ (zero_lt_one.trans (one_lt_cfIter_succ hγ m))] at hinv; linarith

private lemma convDenPred_eq_sub {γ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    convDenPred γ m = convDen γ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp

private lemma convDen_pred_lt {γ : ℝ} (hγ : Irrational γ) {m : ℕ} (hm : 2 ≤ m) :
    convDen γ (m - 1) < convDen γ m := by
  have h := convDen_lt_succ_of_one_le hγ (by omega : 1 ≤ m - 1)
  rwa [show m - 1 + 1 = m by omega] at h

private lemma convDen_succ_of_pq_one {γ : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : cfPartQuot γ (m + 1) = 1) :
    convDen γ (m + 1) = convDen γ m + convDen γ (m - 1) := by
  have hn : cfPartQuotNat γ (m + 1) = 1 := by rw [cfPartQuotNat_def, h]; rfl
  rw [convDen_succ_eq, hn, one_mul, convDenPred_eq_sub hm]

private lemma convDen_succ_of_pq_two {γ : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : cfPartQuot γ (m + 1) = 2) :
    convDen γ (m + 1) = 2 * convDen γ m + convDen γ (m - 1) := by
  have hn : cfPartQuotNat γ (m + 1) = 2 := by rw [cfPartQuotNat_def, h]; rfl
  rw [convDen_succ_eq, hn, convDenPred_eq_sub hm]

private lemma convDen_eq_of_pq_one {γ : ℝ} {r : ℕ} (hr : 2 ≤ r) (h : cfPartQuot γ r = 1) :
    convDen γ r = convDen γ (r - 1) + convDen γ (r - 2) := by
  have h1 := convDen_succ_of_pq_one (by omega : 1 ≤ r - 1) (by rwa [show r - 1 + 1 = r by omega])
  rwa [show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at h1

private lemma convDen_eq_of_pq_two {γ : ℝ} {r : ℕ} (hr : 2 ≤ r) (h : cfPartQuot γ r = 2) :
    convDen γ r = 2 * convDen γ (r - 1) + convDen γ (r - 2) := by
  have h1 := convDen_succ_of_pq_two (by omega : 1 ≤ r - 1) (by rwa [show r - 1 + 1 = r by omega])
  rwa [show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at h1

private lemma irrFun_eq_of_mem_Ico {γ : ℝ} (hγ : Irrational γ) {m : ℕ} {x y : ℝ}
    (hx0 : (convDen γ m : ℝ) ≤ x) (hx1 : x < (convDen γ (m + 1) : ℝ))
    (hy0 : (convDen γ m : ℝ) ≤ y) (hy1 : y < (convDen γ (m + 1) : ℝ)) :
    γ.irrationalityMeasureFun x = γ.irrationalityMeasureFun y := by
  rw [hγ.irrationalityMeasureFun_eq_cfApproxDist hx0 hx1,
    hγ.irrationalityMeasureFun_eq_cfApproxDist hy0 hy1]

private lemma irrFun_convDen_eq_succ_add {γ : ℝ} (hγ : Irrational γ) {m : ℕ} (hm : 1 ≤ m) :
    γ.irrationalityMeasureFun (convDen γ m) =
      1 / ((convDen γ (m + 1) : ℝ) + (convDen γ m : ℝ) / cfIter γ (m + 2)) := by
  have hidx := lastConvDenIdx_eq_of_mem_Ico hγ le_rfl (mod_cast convDen_lt_succ_of_one_le hγ hm)
  have h := hγ.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx
    (show (1 : ℝ) ≤ (convDen γ m : ℝ) from mod_cast one_le_convDen hγ m)
  rwa [hidx] at h

private lemma irrFun_convDen_pred_eq {γ : ℝ} (hγ : Irrational γ) {m : ℕ} (hm : 2 ≤ m) :
    γ.irrationalityMeasureFun (convDen γ (m - 1)) =
      1 / ((convDen γ m : ℝ) + (convDen γ (m - 1) : ℝ) / cfIter γ (m + 1)) := by
  have h := irrFun_convDen_eq_succ_add hγ (by omega : 1 ≤ m - 1)
  rwa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at h

private lemma irrFun_convDen_eq_mul_add {γ : ℝ} (hγ : Irrational γ) {m : ℕ} (hm : 1 ≤ m) :
    γ.irrationalityMeasureFun (convDen γ m) =
      1 / ((convDen γ m : ℝ) * cfIter γ (m + 1) + (convDen γ (m - 1) : ℝ)) := by
  have hidx := lastConvDenIdx_eq_of_mem_Ico hγ le_rfl (mod_cast convDen_lt_succ_of_one_le hγ hm)
  have h := hγ.irrationalityMeasureFun_eq_one_div_lastConvDenIdx
    (show (1 : ℝ) ≤ (convDen γ m : ℝ) from mod_cast one_le_convDen hγ m)
  rwa [hidx, convDenPred_eq_sub hm] at h

private lemma div_cfIter_lt_mul {γ : ℝ} (hγ : Irrational γ) {m : ℕ} {q c : ℝ} (hq : 0 < q)
    (h : 1 < c * cfIter γ (m + 1)) : q / cfIter γ (m + 1) < c * q :=
  (div_lt_iff₀ (zero_lt_one.trans (one_lt_cfIter_succ hγ m))).mpr (by nlinarith)

private lemma mul_lt_div_cfIter {γ : ℝ} (hγ : Irrational γ) {m : ℕ} {q c : ℝ} (hq : 0 < q)
    (h : c * cfIter γ (m + 1) < 1) : c * q < q / cfIter γ (m + 1) :=
  (lt_div_iff₀ (zero_lt_one.trans (one_lt_cfIter_succ hγ m))).mpr (by nlinarith)

private lemma irrFun_lt_of_abs_sub_lt {x y : ℝ}
    (h : |x - y| < (277 / 500 : ℝ) * min x y) : x < (777 / 500 : ℝ) * y := by
  have := le_abs_self (x - y)
  have := mul_le_mul_of_nonneg_left (min_le_right x y) (by norm_num : (0 : ℝ) ≤ 277 / 500); linarith

private lemma irrFun_gt_of_lt_convDen_pred {γ : ℝ} (hγ : Irrational γ) {m t : ℕ} {c : ℝ}
    (hm : 3 ≤ m) (ht1 : 1 ≤ t) (ht : t < convDen γ (m - 1)) (hc0 : 0 < c) (hc : c < cfIter γ m)
    (hnext : 12 / 5 < cfIter γ (m + 1)) (h2q : 2 * convDen γ (m - 1) < convDen γ m) :
    (24 * c / 29) / (convDen γ m : ℝ) < γ.irrationalityMeasureFun t := by
  have hpred_lt : convDen γ (m - 2) < convDen γ (m - 1) := by
    simpa [show m - 1 - 1 = m - 2 by omega] using convDen_pred_lt hγ (m := m - 1) (by omega)
  have hanti : γ.irrationalityMeasureFun (convDen γ (m - 2)) ≤ γ.irrationalityMeasureFun t := by
    have h1 : (convDen γ (m - 2) : ℝ) + 1 ≤ (convDen γ (m - 1) : ℝ) := mod_cast hpred_lt
    have h2 : (t : ℝ) + 1 ≤ (convDen γ (m - 1) : ℝ) := mod_cast ht
    have heq := irrFun_eq_of_mem_Ico hγ (m := m - 2)
      (x := (convDen γ (m - 1) : ℝ) - 1) (y := (convDen γ (m - 2) : ℝ)) (by linarith)
      (by rw [show m - 2 + 1 = m - 1 by omega]; linarith) le_rfl
      (by rw [show m - 2 + 1 = m - 1 by omega]; exact_mod_cast hpred_lt)
    exact heq ▸ irrationalityMeasureFun_anti γ (mod_cast ht1) (by linarith)
  have hratio := hγ.irrationalityMeasureFun_convDen_pred_div_of_two_le (n := m - 1) (by omega)
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 + 1 = m by omega] at hratio
  have hinv := irrFun_convDen_pred_eq hγ (by omega : 2 ≤ m)
  have hpos := hγ.irrationalityMeasureFun_pos
    (show (1 : ℝ) ≤ (convDen γ (m - 1) : ℝ) from mod_cast one_le_convDen hγ (m - 1))
  have heq : γ.irrationalityMeasureFun (convDen γ (m - 2)) =
      cfIter γ m / ((convDen γ m : ℝ) + (convDen γ (m - 1) : ℝ) / cfIter γ (m + 1)) := by
    rw [← div_mul_cancel₀ (γ.irrationalityMeasureFun (convDen γ (m - 2))) hpos.ne',
      hratio, hinv, mul_one_div]
  have hqm_pos : 0 < (convDen γ m : ℝ) := mod_cast one_le_convDen hγ m
  have h2qR : 2 * (convDen γ (m - 1) : ℝ) < (convDen γ m : ℝ) := mod_cast h2q
  have hdiv : (convDen γ (m - 1) : ℝ) / cfIter γ (m + 1) < (5 / 24 : ℝ) * (convDen γ m : ℝ) := by
    rw [div_lt_iff₀ (zero_lt_one.trans (one_lt_cfIter_succ hγ m))]; nlinarith
  have hden_pos : 0 < (convDen γ m : ℝ) + (convDen γ (m - 1) : ℝ) / cfIter γ (m + 1) := by
    have := one_le_convDen hγ (m - 1); have := one_lt_cfIter_succ hγ m; positivity
  have hstep : (24 * c / 29) / (convDen γ m : ℝ) <
      cfIter γ m / ((convDen γ m : ℝ) + (convDen γ (m - 1) : ℝ) / cfIter γ (m + 1)) := by
    rw [show (24 * c / 29) / (convDen γ m : ℝ) = c / ((29 / 24 : ℝ) * (convDen γ m : ℝ)) by ring]
    exact (div_lt_div_of_pos_right hc (by positivity)).trans
      (div_lt_div_of_pos_left (hc0.trans hc) hden_pos (by linarith))
  exact hstep.trans_le (heq ▸ hanti)

private lemma contra_of_lt_convDen_pred {γ δ T₀ : ℝ} (hγ : Irrational γ) (hδ : Irrational δ)
    (heq : ∀ x : ℝ, T₀ ≤ x → |γ.irrationalityMeasureFun x - δ.irrationalityMeasureFun x| <
      (277 / 500 : ℝ) * min (γ.irrationalityMeasureFun x) (δ.irrationalityMeasureFun x))
    {m s : ℕ} {c : ℝ} (hm : 3 ≤ m) (hs : 2 ≤ s) (heq_end : convDen γ m = convDen δ s)
    (ht_lt : convDen δ (s - 1) < convDen γ (m - 1)) (hT : T₀ ≤ (convDen δ (s - 1) : ℝ))
    (hc_lb : 2 ≤ c) (hc : c < cfIter γ m) (hnext : 12 / 5 < cfIter γ (m + 1))
    (h2q : 2 * convDen γ (m - 1) < convDen γ m) : False := by
  have hlb := irrFun_gt_of_lt_convDen_pred hγ hm (one_le_convDen hδ (s - 1)) ht_lt
    (by linarith) hc hnext h2q
  have hub := irrFun_lt_of_abs_sub_lt (heq (convDen δ (s - 1) : ℝ) hT)
  have hδ_eq : δ.irrationalityMeasureFun (convDen δ (s - 1)) =
      1 / ((convDen γ m : ℝ) + (convDen δ (s - 1) : ℝ) / cfIter δ (s + 1)) := by
    have h := irrFun_convDen_pred_eq hδ hs; rwa [← heq_end] at h
  have hqm_pos : 0 < (convDen γ m : ℝ) := mod_cast one_le_convDen hγ m
  have ht_pos : 0 < (convDen δ (s - 1) : ℝ) := mod_cast one_le_convDen hδ (s - 1)
  have hδ_lt : δ.irrationalityMeasureFun (convDen δ (s - 1)) < 1 / (convDen γ m : ℝ) := by
    rw [hδ_eq]; exact one_div_lt_one_div_of_lt hqm_pos
      (by linarith [div_pos ht_pos (zero_lt_one.trans (one_lt_cfIter_succ hδ s))])
  have hcomb : (24 * c / 29) / (convDen γ m : ℝ) < (777 / 500 : ℝ) / (convDen γ m : ℝ) :=
    hlb.trans (hub.trans ((mul_lt_mul_of_pos_left hδ_lt (by norm_num)).trans_eq (by ring)))
  rw [div_lt_div_iff₀ hqm_pos hqm_pos] at hcomb; nlinarith

/-! ### 2. Single-letter partial-quotient bounds (`prop1`) at threshold `277 / 500` -/

private lemma plateau_values_around_left_letter {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n : ℕ} (hn : DenomLetter.left n ∈ Set.range (denomWord α β)) :
    let qr := convDen α n
    α.irrationalityMeasureFun ((qr : ℝ) - 1 / 2) = α.irrationalityMeasureFun (convDen α (n - 1)) ∧
      α.irrationalityMeasureFun ((qr : ℝ) + 1 / 2) = α.irrationalityMeasureFun qr ∧
      β.irrationalityMeasureFun ((qr : ℝ) - 1 / 2) = β.irrationalityMeasureFun qr ∧
      β.irrationalityMeasureFun ((qr : ℝ) + 1 / 2) = β.irrationalityMeasureFun qr := by
  obtain ⟨hn1, hqr2, hq_lt⟩ := one_le_and_convDen_pred_lt_of_left_mem_denomWord hα hβ hn
  have hnotβ := (left_mem_range_denomWord_iff hα hβ).mp hn
  let qr := convDen α n
  have hqr_sub : (1 : ℝ) ≤ (qr : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ (qr : ℝ) := mod_cast hqr2; linarith
  have hq_ltR : (convDen α (n - 1) : ℝ) + 1 ≤ (qr : ℝ) := mod_cast hq_lt
  have hqn1R : (qr : ℝ) + 1 ≤ (convDen α (n + 1) : ℝ) := mod_cast convDen_lt_succ_of_one_le hα hn1
  have hsucc_eq : convDen α (n - 1 + 1) = qr := by dsimp only [qr]; congr 1; omega
  let l := lastConvDenIdx β ((qr : ℝ) - 1 / 2)
  have hl_le : (convDen β l : ℝ) ≤ (qr : ℝ) - 1 / 2 := convDen_lastConvDenIdx_le hβ hqr_sub
  have hl_gt := lt_convDen_lastConvDenIdx_succ hβ ((qr : ℝ) - 1 / 2)
  have hqr_tl1 : (qr : ℝ) < (convDen β (l + 1) : ℝ) := by
    have hcast : (qr : ℝ) < ((convDen β (l + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mod_cast (Nat.lt_succ_iff.mp (mod_cast hcast)).lt_of_ne fun heq ↦ hnotβ ⟨l + 1, heq.symm⟩
  have hqr_tl1R : (qr : ℝ) + 1 ≤ (convDen β (l + 1) : ℝ) := mod_cast hqr_tl1
  exact ⟨irrFun_eq_of_mem_Ico hα (m := n - 1) (by linarith) (by rw [hsucc_eq]; linarith) le_rfl
      (by rw [hsucc_eq]; exact_mod_cast hq_lt),
    irrFun_eq_of_mem_Ico hα (m := n) (by linarith) (by linarith) le_rfl (by linarith),
    irrFun_eq_of_mem_Ico hβ hl_le hl_gt (hl_le.trans (by linarith)) hqr_tl1,
    irrFun_eq_of_mem_Ico hβ (hl_le.trans (by linarith)) (by linarith) (hl_le.trans (by linarith))
      hqr_tl1⟩

/-- Quantitative `Q^n` single-letter partial-quotient restriction under the rational relative
difference bound `|ψ_α(t) - ψ_β(t)| < (277 / 500) * min (ψ_α(t)) (ψ_β(t))` for `t ≥ T₀`. -/
theorem prop1_of_denomWord_left_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n : ℕ} (hn : DenomLetter.left n ∈ Set.range (denomWord α β))
    (hT : T₀ ≤ (convDen α n : ℝ) - 1 / 2) :
    (α.irrationalityMeasureFun (convDen α n) < β.irrationalityMeasureFun (convDen α n) →
        β.irrationalityMeasureFun (convDen α n) < α.irrationalityMeasureFun (convDen α (n - 1)) →
        cfIter α (n + 1) < (777 / 500 : ℝ) ^ 2 ∧
          (cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2) ∧
          ¬ (cfPartQuot α (n + 1) = 2 ∧ cfPartQuot α (n + 2) = 1)) ∧
      ((α.irrationalityMeasureFun (convDen α (n - 1)) ≤ β.irrationalityMeasureFun (convDen α n) ∨
          β.irrationalityMeasureFun (convDen α n) ≤ α.irrationalityMeasureFun (convDen α n)) →
        cfIter α (n + 1) < (777 / 500 : ℝ) ∧ cfPartQuot α (n + 1) = 1) ∧
      cfIter α (n + 1) < (777 / 500 : ℝ) ^ 2 ∧
      (cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2) ∧
      ¬ (cfPartQuot α (n + 1) = 2 ∧ cfPartQuot α (n + 2) = 1) := by
  obtain ⟨_, hqr2, hq_lt⟩ := one_le_and_convDen_pred_lt_of_left_mem_denomWord hα hβ hn
  obtain ⟨hα_left, hα_right, hβ_left, hβ_right⟩ := plateau_values_around_left_letter hα hβ hn
  let qr := convDen α n; let ξprev := α.irrationalityMeasureFun (convDen α (n - 1))
  let ξcur := α.irrationalityMeasureFun qr; let y := β.irrationalityMeasureFun qr
  have hqr_ge1 : (1 : ℝ) ≤ (qr : ℝ) := by have : (2 : ℝ) ≤ (qr : ℝ) := mod_cast hqr2; linarith
  have hξcur_pos : 0 < ξcur := hα.irrationalityMeasureFun_pos hqr_ge1
  have hratio : ξprev / ξcur = cfIter α (n + 1) := hα.irrationalityMeasureFun_convDen_pred_div hq_lt
  have hpq_ge1 := one_le_cfPartQuot_succ hα n
  have hpart1 : ξcur < y → y < ξprev →
      cfIter α (n + 1) < (777 / 500 : ℝ) ^ 2 ∧
        (cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2) ∧
        ¬ (cfPartQuot α (n + 1) = 2 ∧ cfPartQuot α (n + 2) = 1) := fun hlt1 hlt2 ↦ by
    have h1 := heq1 (qr : ℝ) (by linarith); have h2 := heq1 ((qr : ℝ) - 1 / 2) hT
    change |ξcur - y| < (277 / 500 : ℝ) * min ξcur y at h1
    rw [hα_left, hβ_left] at h2; change |ξprev - y| < (277 / 500 : ℝ) * min ξprev y at h2
    rw [min_eq_left hlt1.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt1.le)] at h1
    rw [min_eq_right hlt2.le, abs_of_nonneg (sub_nonneg.mpr hlt2.le)] at h2
    have hiter_lt : cfIter α (n + 1) < (777 / 500 : ℝ) ^ 2 := by
      rw [← hratio]; exact (div_lt_iff₀ hξcur_pos).mpr (by nlinarith)
    have hpq_lt3 : cfPartQuot α (n + 1) < 3 := by
      rw [cfPartQuot_def, Int.floor_lt]; exact hiter_lt.trans (by norm_num)
    exact ⟨hiter_lt, by omega,
      fun ⟨ha1, ha2⟩ ↦ by linarith [five_halves_lt_cfIter_of_two_one hα ha1 ha2]⟩
  have hpart2 : (ξprev ≤ y ∨ y ≤ ξcur) →
      cfIter α (n + 1) < (777 / 500 : ℝ) ∧ cfPartQuot α (n + 1) = 1 := fun hor ↦ by
    have hxi_lt : ξcur < ξprev := by
      have := (lt_div_iff₀ hξcur_pos).mp (hratio.symm ▸ one_lt_cfIter_succ hα n); linarith
    have hiter_lt : cfIter α (n + 1) < (777 / 500 : ℝ) := by
      rcases hor with hge | hle
      · have h := heq1 ((qr : ℝ) + 1 / 2) (by linarith)
        rw [hα_right, hβ_right] at h; change |ξcur - y| < (277 / 500 : ℝ) * min ξcur y at h
        rw [min_eq_left (hxi_lt.trans_le hge).le, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (hxi_lt.trans_le hge).le)] at h
        rw [← hratio]; exact (div_lt_iff₀ hξcur_pos).mpr (by linarith)
      · have h := heq1 ((qr : ℝ) - 1 / 2) hT
        rw [hα_left, hβ_left] at h; change |ξprev - y| < (277 / 500 : ℝ) * min ξprev y at h
        rw [min_eq_right (hle.trans_lt hxi_lt).le,
          abs_of_nonneg (sub_nonneg.mpr (hle.trans_lt hxi_lt).le)] at h
        rw [← hratio]; exact (div_lt_iff₀ hξcur_pos).mpr (by linarith)
    have hpq_lt2 : cfPartQuot α (n + 1) < 2 := by
      rw [cfPartQuot_def, Int.floor_lt]; exact hiter_lt.trans (by norm_num)
    exact ⟨hiter_lt, by omega⟩
  refine ⟨hpart1, hpart2, ?_⟩
  rcases lt_or_ge ξcur y with h1 | h1
  · rcases lt_or_ge y ξprev with h2 | h2
    · exact hpart1 h1 h2
    · obtain ⟨hlt, hpq⟩ := hpart2 (Or.inl h2); exact ⟨hlt.trans (by norm_num), Or.inl hpq, by omega⟩
  · obtain ⟨hlt, hpq⟩ := hpart2 (Or.inr h1); exact ⟨hlt.trans (by norm_num), Or.inl hpq, by omega⟩

/-- Quantitative `T_s` single-letter partial-quotient restriction under the rational relative
difference bound `277 / 500`. -/
theorem prop1_of_denomWord_right_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {s : ℕ} (hs : DenomLetter.right s ∈ Set.range (denomWord α β))
    (hT : T₀ ≤ (convDen β s : ℝ) - 1 / 2) :
    cfIter β (s + 1) < (777 / 500 : ℝ) ^ 2 ∧
      (cfPartQuot β (s + 1) = 1 ∨ cfPartQuot β (s + 1) = 2) ∧
      ¬ (cfPartQuot β (s + 1) = 2 ∧ cfPartQuot β (s + 2) = 1) :=
  (prop1_of_denomWord_left_of_lt hβ hα
    (fun t ht ↦ by rw [abs_sub_comm, min_comm]; exact heq1 t ht)
    ((left_mem_range_denomWord_iff hβ hα).mpr ((right_mem_range_denomWord_iff hα hβ).mp hs)) hT).2.2

/-! ### 3. Algebraic comparison bridges at threshold `277 / 500` -/

private lemma recip_lt_mul_of_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : 1 / A < (777 / 500 : ℝ) * (1 / B)) : B < (777 / 500 : ℝ) * A := by
  have hmul := (div_lt_iff₀ hA).mp h
  rw [show (777 / 500 : ℝ) * (1 / B) * A = ((777 / 500 : ℝ) * A) / B by ring] at hmul
  simpa only [one_mul] using (lt_div_iff₀ hB).mp hmul

/-- Comparison bridge at `t = q_{n-1} = t_{s-1}` under relative difference threshold `277 / 500`.
-/
theorem bridge_pred_eq_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hψ_lt : β.irrationalityMeasureFun (convDen β (s - 1)) <
      α.irrationalityMeasureFun (convDen α (n - 1))) :
    (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1) <
      (777 / 500 : ℝ) * ((convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)) := by
  have h1 := heq1 (convDen α (n - 1) : ℝ) hT
  rw [show β.irrationalityMeasureFun (convDen α (n - 1)) =
      β.irrationalityMeasureFun (convDen β (s - 1)) by rw [hpred_eq]] at h1
  set ξ := α.irrationalityMeasureFun (convDen α (n - 1))
  set η := β.irrationalityMeasureFun (convDen β (s - 1))
  rw [min_eq_right hψ_lt.le, abs_of_nonneg (sub_nonneg.mpr hψ_lt.le)] at h1
  have hA_pos : 0 < (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1) := by
    have := one_le_convDen hα n; have := one_lt_cfIter_succ hα n; positivity
  have hB_pos : 0 < (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
    have := one_le_convDen hβ s; have := one_lt_cfIter_succ hβ s; positivity
  have hξ_inv : ξ = 1 / ((convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1)) :=
    irrFun_convDen_pred_eq hα hn
  have hη_inv : η = 1 / ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
    have h := irrFun_convDen_pred_eq hβ hs; change η = _ at h; rwa [← hpred_eq] at h
  exact recip_lt_mul_of_div hA_pos hB_pos (by rw [← hξ_inv, ← hη_inv]; linarith)

/-- Comparison bridge at `t = t_s - 1 / 2` in the sandwich `q_{n+1} < t_s < q_{n+2}` under
relative difference threshold `277 / 500`. -/
theorem bridge_mid_sandwich_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hs : 2 ≤ s) (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hsand_lo : convDen α (n + 1) < convDen β s) (hsand_hi : convDen β s < convDen α (n + 2))
    (hT : T₀ ≤ (convDen β s : ℝ) - 1 / 2)
    (hψ_lt : α.irrationalityMeasureFun (convDen α (n + 1)) <
      β.irrationalityMeasureFun (convDen β (s - 1))) :
    (convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ) <
      (777 / 500 : ℝ) * ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
  have hts_pred_lt : convDen β (s - 1) < convDen β s := convDen_pred_lt hβ hs
  have hβ_val := irrFun_eq_of_mem_Ico hβ (m := s - 1)
    (x := (convDen β s : ℝ) - 1 / 2) (y := (convDen β (s - 1) : ℝ))
    (by linarith [show (convDen β (s - 1) : ℝ) + 1 ≤ convDen β s from mod_cast hts_pred_lt])
    (by rw [show s - 1 + 1 = s by omega]; linarith) le_rfl
    (by rw [show s - 1 + 1 = s by omega]; exact_mod_cast hts_pred_lt)
  have hα_val := irrFun_eq_of_mem_Ico hα (m := n + 1)
    (x := (convDen β s : ℝ) - 1 / 2) (y := (convDen α (n + 1) : ℝ))
    (by linarith [show (convDen α (n + 1) : ℝ) + 1 ≤ convDen β s from mod_cast hsand_lo])
    (by rw [show n + 1 + 1 = n + 2 by omega]
        linarith [show (convDen β s : ℝ) < convDen α (n + 2) from mod_cast hsand_hi])
    le_rfl (by rw [show n + 1 + 1 = n + 2 by omega]; exact_mod_cast hsand_lo.trans hsand_hi)
  have h1 := heq1 ((convDen β s : ℝ) - 1 / 2) hT; rw [hα_val, hβ_val] at h1
  set ξ := α.irrationalityMeasureFun (convDen α (n + 1))
  set η := β.irrationalityMeasureFun (convDen β (s - 1))
  rw [min_eq_left hψ_lt.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hψ_lt.le)] at h1
  have hξ_inv : ξ = 1 / ((convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ)) := by
    have h := irrFun_convDen_eq_mul_add hα (by omega : 1 ≤ n + 1)
    rwa [show n + 1 + 1 = n + 2 by omega, Nat.add_sub_cancel] at h
  have hη_inv : η = 1 / ((convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1)) := by
    have h := irrFun_convDen_pred_eq hβ hs; change η = _ at h; rwa [← hpred_eq] at h
  have hA_pos : 0 < (convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ) := by
    have := one_le_convDen hα (n + 1); have := one_lt_cfIter_succ hα (n + 1); positivity
  have hB_pos : 0 < (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
    have := one_le_convDen hβ s; have := one_lt_cfIter_succ hβ s; positivity
  exact recip_lt_mul_of_div hB_pos hA_pos (by rw [← hξ_inv, ← hη_inv]; linarith)

/-! ### 4. Consecutive `B`-block classification (`prop2`) at threshold `277 / 500` -/

private lemma prop2_left_hm3_contra_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {N S : ℕ} (hN : 3 ≤ N) (hS : 3 ≤ S) (htS_eq : convDen β S = convDen α N)
    (htS_rec : convDen β S = convDen β (S - 1) + convDen β (S - 2)) (hbS1 : cfPartQuot β S = 1)
    (hqN_lt5 : 2 * convDen α N < 5 * convDen α (N - 1))
    (hqNm1_lt : 2 * convDen α (N - 1) < convDen α N) (hαN_gt : 12 / 5 < cfIter α N)
    (hαN1_gt : 12 / 5 < cfIter α (N + 1)) (htSm1_lb : 3 * convDen α N < 5 * convDen β (S - 1))
    (htSm1_ub : 3 * convDen β (S - 1) < 2 * convDen α N)
    (htSm2_lt : convDen β (S - 2) < convDen α (N - 1))
    (hT_qN : T₀ ≤ (convDen α N : ℝ)) (hT_tSm2 : T₀ ≤ (convDen β (S - 2) : ℝ)) : False := by
  set u := cfIter β (S + 1); have hu1 : 1 < u := one_lt_cfIter_succ hβ S
  have hβS_eq : cfIter β S = (u + 1) / u := by
    have h := cfIter_eq_pq_add_inv hβ S; rw [hbS1, Int.cast_one] at h
    have : u ≠ 0 := (zero_lt_one.trans hu1).ne'; change cfIter β S = 1 + 1 / u at h
    rw [h]; field_simp
  have hqN_pos : 0 < (convDen α N : ℝ) := mod_cast one_le_convDen hα N
  have hψβ_lt_N : β.irrationalityMeasureFun (convDen α N) <
      (777 / 500 : ℝ) * α.irrationalityMeasureFun (convDen α N) :=
    irrFun_lt_of_abs_sub_lt (by rw [abs_sub_comm, min_comm]; exact heq1 _ hT_qN)
  have hξN_eq := irrFun_convDen_eq_mul_add hα (by omega : 1 ≤ N)
  have hηS_eq : β.irrationalityMeasureFun (convDen α N) =
      1 / ((convDen α N : ℝ) * u + (convDen β (S - 1) : ℝ)) := by
    rw [← htS_eq]; exact irrFun_convDen_eq_mul_add hβ (by omega : 1 ≤ S)
  have hdenα_gt : (14 / 5 : ℝ) * (convDen α N : ℝ) <
      (convDen α N : ℝ) * cfIter α (N + 1) + (convDen α (N - 1) : ℝ) := by
    have : 2 * (convDen α N : ℝ) < 5 * (convDen α (N - 1) : ℝ) := mod_cast hqN_lt5
    linarith [mul_lt_mul_of_pos_left hαN1_gt hqN_pos]
  have hdenβ_pos : 0 < (convDen α N : ℝ) * u + (convDen β (S - 1) : ℝ) :=
    add_pos (mul_pos hqN_pos (zero_lt_one.trans hu1)) (mod_cast one_le_convDen hβ (S - 1))
  have hu1_lb : 79 / 37 < u + 1 := by
    rw [hξN_eq, hηS_eq] at hψβ_lt_N
    have h14 : 1 / ((convDen α N : ℝ) * u + (convDen β (S - 1) : ℝ)) <
        (777 / 500 : ℝ) / ((14 / 5 : ℝ) * (convDen α N : ℝ)) := hψβ_lt_N.trans
      (by rw [mul_one_div]; exact div_lt_div_of_pos_left (by norm_num) (by positivity) hdenα_gt)
    rw [div_lt_div_iff₀ hdenβ_pos (by positivity)] at h14
    have : 3 * (convDen β (S - 1) : ℝ) < 2 * (convDen α N : ℝ) := mod_cast htSm1_ub
    have : (42 / 37 : ℝ) < u := (mul_lt_mul_iff_of_pos_left hqN_pos).mp (by linarith); linarith
  have hψα_lt_Sm2 := irrFun_lt_of_abs_sub_lt (heq1 (convDen β (S - 2) : ℝ) hT_tSm2)
  have hψα_lb_Sm2 := irrFun_gt_of_lt_convDen_pred hα hN (one_le_convDen hβ (S - 2))
    htSm2_lt (by norm_num) hαN_gt hαN1_gt hqNm1_lt
  have htSm2_lt_qN : (convDen β (S - 2) : ℝ) < convDen α N :=
    mod_cast (by have := one_le_convDen hβ (S - 1); omega : convDen β (S - 2) < convDen α N)
  have hdenom_pos : 0 < (convDen α N : ℝ) * (u + 1) - (convDen β (S - 2) : ℝ) := by
    linarith [mul_lt_mul_of_pos_left (by linarith : (1 : ℝ) < u + 1) hqN_pos]
  have hηSm2_eq : β.irrationalityMeasureFun (convDen β (S - 2)) =
      (u + 1) / ((convDen α N : ℝ) * (u + 1) - (convDen β (S - 2) : ℝ)) := by
    have h := irrFun_convDen_eq_succ_add hβ (by omega : 1 ≤ S - 2)
    rw [show S - 2 + 1 = S - 1 by omega, show S - 2 + 2 = S by omega] at h
    have htS_R : (convDen β (S - 1) : ℝ) = (convDen α N : ℝ) - convDen β (S - 2) := by
      linarith [show (convDen β (S - 1) : ℝ) + convDen β (S - 2) = convDen α N from
        mod_cast htS_rec.symm.trans htS_eq]
    rw [h, hβS_eq, htS_R]
    have : (convDen α N : ℝ) * (u + 1) - convDen β (S - 2) ≠ 0 := hdenom_pos.ne'
    have : u ≠ 0 := (zero_lt_one.trans hu1).ne'; have : u + 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hηSm2_eq] at hψα_lt_Sm2
  have htSm2_ubR : 5 * (convDen β (S - 2) : ℝ) < 2 * (convDen α N : ℝ) := by
    have : 3 * (convDen α N : ℝ) < 5 * convDen β (S - 1) := mod_cast htSm1_lb
    have : (convDen α N : ℝ) = convDen β (S - 1) + convDen β (S - 2) := by
      rw [← htS_eq]; exact_mod_cast htS_rec
    linarith
  have hcomb : (24 * (12 / 5) / 29 : ℝ) / (convDen α N : ℝ) < ((777 / 500 : ℝ) * (u + 1)) /
      ((convDen α N : ℝ) * (u + 1) - (convDen β (S - 2) : ℝ)) :=
    hψα_lb_Sm2.trans (hψα_lt_Sm2.trans_eq (by ring))
  rw [div_lt_div_iff₀ hqN_pos hdenom_pos] at hcomb
  linarith [show ((777 / 500 : ℝ) * (u + 1)) * (convDen α N : ℝ) =
    (777 / 500 : ℝ) * ((convDen α N : ℝ) * (u + 1)) by ring,
    mul_lt_mul_of_pos_left hu1_lb hqN_pos]

private lemma prop2_left_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {k₁ k₂ n s : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth)
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ)) :
    let k := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card
    let m := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card
    denomWord α β k₁ = .both (n - 1) (s - 1) → denomWord α β k₂ = .both (n + k) (s + m) →
    convDen α (n + k - 1) ≠ convDen β (s + m - 1) → 1 ≤ k →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1) ∧
        (cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2) := by
  intro k m hb₁ hb₂ hneq_pred hk1
  obtain ⟨_, _, _, _, _, hL_ex, hR_ex⟩ := denomWord_block_between_both hα hβ hk₁ hk hb₁ hb₂ hmid
  obtain ⟨hq0, ht0⟩ := (both_mem_range_denomWord_of_one_le hα hβ hk₁).mp hb₁
  obtain ⟨hq2, ht2⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hb₂
  have hpred_eq : convDen α (n - 1) = convDen β (s - 1) := hq0.trans ht0.symm
  have hend_eq : convDen α (n + k) = convDen β (s + m) := hq2.trans ht2.symm
  have hmonα := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hmonβ := monotone_nat_of_le_succ (convDen_le_succ hβ)
  have hleft_prop1 : ∀ j : ℕ, j ≤ k - 1 → cfIter α (n + j + 1) < (777 / 500 : ℝ) ^ 2 ∧
      (cfPartQuot α (n + j + 1) = 1 ∨ cfPartQuot α (n + j + 1) = 2) ∧
      ¬ (cfPartQuot α (n + j + 1) = 2 ∧ cfPartQuot α (n + j + 2) = 1) := fun j hj ↦ by
    obtain ⟨p, _, hpw⟩ := hL_ex (n + j) (by omega) (by omega)
    have : (convDen α (n - 1) : ℝ) + 1 ≤ (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
    have : (convDen α n : ℝ) ≤ (convDen α (n + j) : ℝ) := mod_cast hmonα (by omega)
    exact (prop1_of_denomWord_left_of_lt hα hβ heq1 ⟨p, hpw⟩ (by linarith)).2.2
  have hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2 := by
    simpa [show n + (k - 1) + 1 = n + k by omega] using (hleft_prop1 (k - 1) le_rfl).2.1
  refine ⟨fun i hi1 hi2 ↦ ?_, hlastα⟩
  by_contra! hne1
  have hk2 : 2 ≤ k := by omega
  have hi_eq2 : cfPartQuot α (n + i) = 2 := by
    have h := (hleft_prop1 (i - 1) (by omega)).2.1; rw [show n + (i - 1) + 1 = n + i by omega] at h
    rcases h with h1 | h2 <;> [exact absurd h1 hne1; exact h2]
  have htail2 : ∀ r : ℕ, i ≤ r → r ≤ k → cfPartQuot α (n + r) = 2 := fun r hr1 hr2 ↦ by
    induction r, hr1 using Nat.le_induction with
    | base => exact hi_eq2
    | succ r hr ih =>
      have hno := (hleft_prop1 (r - 1) (by omega)).2.2; have hor := (hleft_prop1 r (by omega)).2.1
      rw [show n + (r - 1) + 1 = n + r by omega, show n + (r - 1) + 2 = n + (r + 1) by omega] at hno
      rw [show n + r + 1 = n + (r + 1) by omega] at hor
      rcases hor with h1 | h2 <;> [exact absurd ⟨ih (by omega), h1⟩ hno; exact h2]
  set N := n + k; set S := s + m
  have haNm1 : cfPartQuot α (N - 1) = 2 := by
    simpa [N, show n + k - 1 = n + (k - 1) by omega] using htail2 (k - 1) (by omega) (by omega)
  have haN : cfPartQuot α N = 2 := htail2 k (by omega) le_rfl
  have hαNm1_lt : cfIter α (N - 1) < 29 / 12 := by
    have h := (hleft_prop1 (k - 2) (by omega)).1
    rw [show n + (k - 2) + 1 = N - 1 by omega] at h; exact h.trans (by norm_num)
  have hαN_lt : cfIter α N < 29 / 12 := by
    have h := (hleft_prop1 (k - 1) le_rfl).1
    rw [show n + (k - 1) + 1 = N by omega] at h; exact h.trans (by norm_num)
  have hαN_gt : 12 / 5 < cfIter α N := by
    simpa [show N - 1 + 1 = N by omega] using
      cfIter_succ_gt_twelve_fifths_of_pq_two hα haNm1 hαNm1_lt
  have hαN1_gt : 12 / 5 < cfIter α (N + 1) := cfIter_succ_gt_twelve_fifths_of_pq_two hα haN hαN_lt
  have hqN_eq := convDen_eq_of_pq_two (by omega : 2 ≤ N) haN
  have hqNm1_eq := convDen_eq_of_pq_two (by omega : 2 ≤ N - 1) haNm1
  rw [show N - 1 - 1 = N - 2 by omega, show N - 1 - 2 = N - 3 by omega] at hqNm1_eq
  have hqNm1_lt : 2 * convDen α (N - 1) < convDen α N := by have := one_le_convDen hα (N - 2); omega
  have hqN_lt5 : 2 * convDen α N < 5 * convDen α (N - 1) := by
    have := one_le_convDen hα (N - 3); omega
  have htS_eq : convDen β S = convDen α N := hend_eq.symm
  rcases lt_or_gt_of_ne hneq_pred with hq_lt_t | ht_lt_q
  · have hm1 : 1 ≤ m := by
      by_contra! hm0
      have hts_eq : convDen β (S - 1) = convDen α (n - 1) := by
        simpa [S, show m = 0 by omega] using hpred_eq.symm
      have := (convDen_pred_lt hα hn).trans_le (hmonα (by omega : n ≤ N - 1)); omega
    have hright_prop1 : ∀ j : ℕ, j ≤ m - 1 → cfIter β (s + j + 1) < (777 / 500 : ℝ) ^ 2 ∧
        (cfPartQuot β (s + j + 1) = 1 ∨ cfPartQuot β (s + j + 1) = 2) ∧
        ¬ (cfPartQuot β (s + j + 1) = 2 ∧ cfPartQuot β (s + j + 2) = 1) := fun j hj ↦ by
      obtain ⟨p, _, hpw⟩ := hR_ex (s + j) (by omega) (by omega)
      have : (convDen β (s - 1) : ℝ) + 1 ≤ (convDen β s : ℝ) := mod_cast convDen_pred_lt hβ hs
      have : (convDen β s : ℝ) ≤ (convDen β (s + j) : ℝ) := mod_cast hmonβ (by omega)
      have : (convDen β (s - 1) : ℝ) = (convDen α (n - 1) : ℝ) := mod_cast hpred_eq.symm
      exact prop1_of_denomWord_right_of_lt hα hβ heq1 ⟨p, hpw⟩ (by linarith)
    have hstepR : ∀ j : ℕ, j ≤ m - 1 → cfPartQuot β (s + j + 2) = 1 →
        cfPartQuot β (s + j + 1) = 1 := fun j hj hnext ↦ by
      rcases (hright_prop1 j hj).2.1 with h1 | h2 <;>
        [exact h1; exact absurd ⟨h2, hnext⟩ (hright_prop1 j hj).2.2]
    have hbS_or : cfPartQuot β S = 1 ∨ cfPartQuot β S = 2 := by
      simpa [S, show s + (m - 1) + 1 = s + m by omega] using (hright_prop1 (m - 1) le_rfl).2.1
    have hβS_lt : cfIter β S < 29 / 12 := by
      have h := (hright_prop1 (m - 1) le_rfl).1
      rw [show s + (m - 1) + 1 = S by omega] at h; exact h.trans (by norm_num)
    rcases hbS_or with hbS1 | hbS2
    · by_cases hm12 : m = 1 ∨ m = 2
      · have hm_nat : m * convDen β s + convDen α (n - 1) = convDen α N := by
          rcases hm12 with hm_eq | hm_eq
          · have h1 := convDen_succ_of_pq_one (by omega : 1 ≤ s) (by simpa [S, hm_eq] using hbS1)
            rw [hm_eq, one_mul, hpred_eq, ← h1, show s + 1 = S by omega, htS_eq]
          · have hb1 := hstepR 0 (by omega) (by simpa [S, hm_eq] using hbS1)
            have h1 := convDen_succ_of_pq_one (by omega : 1 ≤ s) hb1
            have h2 := convDen_succ_of_pq_one (by omega : 1 ≤ s + 1)
              (by simpa [S, hm_eq, show s + 1 + 1 = s + 2 by omega] using hbS1)
            rw [Nat.add_sub_cancel] at h2; rw [hm_eq, ← htS_eq]; dsimp only [S]
            rw [hm_eq, show s + 2 = s + 1 + 1 by omega, h2, h1, hpred_eq]; ring
        have hqn_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
        have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
        have h2t : (convDen α N : ℝ) - (convDen α (n - 1) : ℝ) ≤ 2 * (convDen β s : ℝ) := by
          have hm_le2 : (m : ℝ) ≤ 2 := by rcases hm12 with h | h <;> simp [h]
          have : (m : ℝ) * convDen β s + convDen α (n - 1) = convDen α N := mod_cast hm_nat
          have : 0 < (convDen β s : ℝ) := mod_cast one_le_convDen hβ s; nlinarith
        have hterm_β : 0 < (convDen α (n - 1) : ℝ) / cfIter β (s + 1) :=
          div_pos hqpred_pos (zero_lt_one.trans (one_lt_cfIter_succ hβ s))
        rcases eq_or_lt_of_le hk2 with hk2_eq | hk3
        · have hqn1_eq : convDen α (n + 1) = 2 * convDen α n + convDen α (n - 1) :=
            convDen_succ_of_pq_two (by omega) (by rw [show n + 1 = N - 1 by omega]; exact haNm1)
          have hqN2 : convDen α N = 5 * convDen α n + 2 * convDen α (n - 1) := by
            rw [hqN_eq, show N - 1 = n + 1 by omega, show N - 2 = n by omega, hqn1_eq]; ring
          have hts_ge : convDen α (n + 1) ≤ convDen β s := by
            have := convDen_pred_lt hα hn
            have : m * convDen α (n + 1) < m * convDen β s := by
              rw [hqn1_eq]; rcases hm12 with hm_eq | hm_eq <;>
                [rw [hm_eq] at hm_nat ⊢; rw [hm_eq] at hm_nat ⊢] <;> omega
            exact ((Nat.mul_lt_mul_left hm1).mp this).le
          have hbridge := bridge_pred_eq_of_lt hα hβ heq1 hn hs hpred_eq hT
            (hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hts_ge)
          have ha_np1 : cfPartQuot α (n + 1) = 2 := by rw [show n + 1 = N - 1 by omega]; exact haNm1
          have := div_cfIter_lt_mul hα (m := n) (c := 1 / 2) hqpred_pos
            (by linarith [cfIter_gt_two_of_pq_two hα ha_np1])
          have : (convDen α N : ℝ) = 5 * convDen α n + 2 * convDen α (n - 1) := mod_cast hqN2
          linarith
        · have hqn1_le : convDen α (n + 1) ≤ 2 * convDen α n + convDen α (n - 1) := by
            have ha1n : cfPartQuotNat α (n + 1) ≤ 2 := by
              rw [cfPartQuotNat_def]
              rcases show cfPartQuot α (n + 1) = 1 ∨ cfPartQuot α (n + 1) = 2 from
                (hleft_prop1 0 (by omega)).2.1 with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
            rw [convDen_succ_eq, convDenPred_eq_sub (by omega : 1 ≤ n)]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ha1n) _
          have hqn_ge_succ : convDen α n + convDen α (n - 1) ≤ convDen α (n + 1) := by
            rw [convDen_succ_eq, convDenPred_eq_sub (by omega : 1 ≤ n)]
            exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (one_le_cfPartQuotNat_succ hα n)) _
          have hqN_lb : 7 * convDen α n + 5 * convDen α (n - 1) ≤ convDen α N := by
            have := hmonα (by omega : n + 1 ≤ N - 2); have := hmonα (by omega : n ≤ N - 3)
            rw [hqN_eq, hqNm1_eq]; omega
          have hts_ge : convDen α (n + 1) ≤ convDen β s := by
            have : m * convDen α (n + 1) ≤ m * convDen β s := by
              rcases hm12 with hm_eq | hm_eq <;>
                [rw [hm_eq] at hm_nat ⊢; rw [hm_eq] at hm_nat ⊢] <;> omega
            exact Nat.le_of_mul_le_mul_left this hm1
          have hbridge := bridge_pred_eq_of_lt hα hβ heq1 hn hs hpred_eq hT
            (hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hts_ge)
          have hα1_gt : 4 / 3 < cfIter α (n + 1) := by
            rcases (hleft_prop1 0 (by omega)).2.1 with h1 | h2
            · have ha2_le2 : cfPartQuot α (n + 1 + 1) ≤ 2 := by
                rcases (hleft_prop1 1 (by omega)).2.1 with h' | h' <;> omega
              exact cfIter_gt_four_thirds_of_pq_one_le_two hα (by simpa using h1) ha2_le2
            · linarith [cfIter_gt_two_of_pq_two hα (by simpa using h2)]
          have := div_cfIter_lt_mul hα (m := n) (c := 3 / 4) hqpred_pos (by linarith)
          have : 7 * (convDen α n : ℝ) + 5 * convDen α (n - 1) ≤ convDen α N := mod_cast hqN_lb
          linarith
      · have hm3 : 3 ≤ m := by omega
        have hbSm1 : cfPartQuot β (S - 1) = 1 := by
          simpa [show s + (m - 2) + 1 = S - 1 by omega] using
            hstepR (m - 2) (by omega) (by rw [show s + (m - 2) + 2 = S by omega]; exact hbS1)
        have hbSm2 : cfPartQuot β (S - 2) = 1 := by
          simpa [show s + (m - 3) + 1 = S - 2 by omega] using
            hstepR (m - 3) (by omega) (by rw [show s + (m - 3) + 2 = S - 1 by omega]; exact hbSm1)
        have htS_rec := convDen_eq_of_pq_one (by omega : 2 ≤ S) hbS1
        have htSm1_rec := convDen_eq_of_pq_one (by omega : 2 ≤ S - 1) hbSm1
        have htSm2_rec := convDen_eq_of_pq_one (by omega : 2 ≤ S - 2) hbSm2
        rw [show S - 1 - 1 = S - 2 by omega, show S - 1 - 2 = S - 3 by omega] at htSm1_rec
        rw [show S - 2 - 1 = S - 3 by omega, show S - 2 - 2 = S - 4 by omega] at htSm2_rec
        have ht_lt := convDen_pred_lt hβ (by omega : 2 ≤ S - 3)
        rw [show S - 3 - 1 = S - 4 by omega] at ht_lt; have ht4_pos := one_le_convDen hβ (S - 4)
        have htSm1_lb : 3 * convDen α N < 5 * convDen β (S - 1) := by rw [← htS_eq]; omega
        have htSm1_ub : 3 * convDen β (S - 1) < 2 * convDen α N := by rw [← htS_eq]; omega
        have htSm2_lt : convDen β (S - 2) < convDen α (N - 1) := by omega
        have hT_qN : T₀ ≤ (convDen α N : ℝ) := by
          linarith [show (convDen α (n - 1) : ℝ) ≤ convDen α N from mod_cast hmonα (by omega)]
        have hT_tSm2 : T₀ ≤ (convDen β (S - 2) : ℝ) := by
          have : (convDen α (n - 1) : ℝ) ≤ convDen β (S - 2) := by
            rw [hpred_eq]; exact_mod_cast hmonβ (by omega : s - 1 ≤ S - 2)
          linarith
        exact prop2_left_hm3_contra_of_lt hα hβ heq1 (by omega) (by omega) htS_eq htS_rec hbS1
          hqN_lt5 hqNm1_lt hαN_gt hαN1_gt htSm1_lb htSm1_ub htSm2_lt hT_qN hT_tSm2
    · have htS_rec := convDen_eq_of_pq_two (by omega : 2 ≤ S) hbS2
      have h2t : 2 * convDen β (S - 1) < convDen β S := by have := one_le_convDen hβ (S - 2); omega
      have hT' : T₀ ≤ (convDen α (N - 1) : ℝ) := by
        linarith [show (convDen α (n - 1) : ℝ) ≤ convDen α (N - 1) from mod_cast hmonα (by omega)]
      exact contra_of_lt_convDen_pred hβ hα
        (fun x hx ↦ by rw [abs_sub_comm, min_comm]; exact heq1 x hx) (by omega : 3 ≤ S)
        (by omega : 2 ≤ N) htS_eq hq_lt_t hT' le_rfl (cfIter_gt_two_of_pq_two hβ hbS2)
        (cfIter_succ_gt_twelve_fifths_of_pq_two hβ hbS2 hβS_lt) h2t
  · have hT' : T₀ ≤ (convDen β (S - 1) : ℝ) := by
      have : (convDen α (n - 1) : ℝ) ≤ convDen β (S - 1) := by
        rw [hpred_eq]; exact_mod_cast hmonβ (by omega : s - 1 ≤ S - 1)
      linarith
    exact contra_of_lt_convDen_pred hα hβ heq1 (by omega : 3 ≤ N) (by omega : 2 ≤ S) hend_eq
      ht_lt_q hT' (by norm_num) hαN_gt hαN1_gt hqNm1_lt

/-- Consecutive `B`-block partial-quotient classification under the rational relative difference
bound `|ψ_α(t) - ψ_β(t)| < (277 / 500) * min (ψ_α(t)) (ψ_β(t))` when `q_{n+k-1} ≠ t_{s+m-1}`. -/
theorem prop2_of_denomWord_block_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {k₁ k₂ n s : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth)
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ)) :
    let k := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card
    let m := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card
    denomWord α β k₁ = .both (n - 1) (s - 1) → denomWord α β k₂ = .both (n + k) (s + m) →
    convDen α (n + k - 1) ≠ convDen β (s + m - 1) →
      (1 ≤ k → (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1) ∧
          (cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)) ∧
      (1 ≤ m → (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1) ∧
          (cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)) := by
  intro k m hb₁ hb₂ hneq_pred
  refine ⟨prop2_left_of_lt hα hβ heq1 hk₁ hk hn hs hmid hT hb₁ hb₂ hneq_pred, fun hm1 ↦ ?_⟩
  have hk_swap : ({p ∈ Finset.Ioo k₁ k₂ | (denomWord β α p).IsLeft}).card = m := by
    congr 1; ext p; simp only [Finset.mem_filter, ← denomWord_swap α β p, DenomLetter.isLeft_swap]
  have hm_swap : ({p ∈ Finset.Ioo k₁ k₂ | (denomWord β α p).IsRight}).card = k := by
    congr 1; ext p; simp only [Finset.mem_filter, ← denomWord_swap α β p, DenomLetter.isRight_swap]
  obtain ⟨hq0, ht0⟩ := (both_mem_range_denomWord_of_one_le hα hβ hk₁).mp hb₁
  have hL := prop2_left_of_lt hβ hα (fun t ht ↦ by rw [abs_sub_comm, min_comm]; exact heq1 t ht)
    hk₁ hk hs hn (fun p hp₁ hp₂ ↦ by
      rw [← denomWord_swap, DenomLetter.isBoth_swap]; exact hmid p hp₁ hp₂)
    (by rwa [show (convDen β (s - 1) : ℝ) =
      (convDen α (n - 1) : ℝ) from mod_cast ht0.trans hq0.symm])
  dsimp only at hL; rw [hk_swap, hm_swap] at hL
  exact hL (by rw [← denomWord_swap, hb₁, DenomLetter.swap_both])
    (by rw [← denomWord_swap, hb₂, DenomLetter.swap_both]) hneq_pred.symm hm1

/-! ### 5. Fibonacci ratio inequalities and elimination of Cases 1 and 2 -/

private lemma fib_ratio_ge_eight_fifths : ∀ r : ℕ, 4 ≤ r → 8 * Nat.fib (r + 1) ≤ 5 * Nat.fib (r + 2)
  | 0, _ | 1, _ | 2, _ | 3, _ => by omega
  | 4, _ | 5, _ => by decide
  | r + 6, _ => by
    have := fib_ratio_ge_eight_fifths (r + 5) (by omega)
    have := fib_ratio_ge_eight_fifths (r + 4) (by omega)
    rw [Nat.fib_add_two (n := r + 6), Nat.fib_add_two (n := r + 5)]; linarith

private lemma fib_diff_ge_three_eighths : ∀ r : ℕ, 4 ≤ r → 3 * Nat.fib (r + 1) ≤ 8 * Nat.fib (r - 1)
  | 0, _ | 1, _ | 2, _ | 3, _ => by omega
  | 4, _ | 5, _ => by decide
  | r + 6, _ => by
    have ih1 := fib_diff_ge_three_eighths (r + 5) (by omega)
    have ih0 := fib_diff_ge_three_eighths (r + 4) (by omega)
    rw [show r + 5 - 1 = r + 4 by omega, show r + 5 + 1 = r + 6 by omega] at ih1
    rw [show r + 4 - 1 = r + 3 by omega, show r + 4 + 1 = r + 5 by omega] at ih0
    rw [show r + 6 - 1 = r + 5 by omega, show r + 6 + 1 = r + 7 by omega]
    have h7 : Nat.fib (r + 7) = Nat.fib (r + 5) + Nat.fib (r + 6) := Nat.fib_add_two
    have h5 : Nat.fib (r + 5) = Nat.fib (r + 3) + Nat.fib (r + 4) := Nat.fib_add_two
    omega

private lemma fib_ratio_ge_five_halves {m' k' : ℕ} (hm : 1 ≤ m') (hk : m' + 2 ≤ k') :
    5 * Nat.fib (m' + 1) ≤ 2 * Nat.fib (k' + 1) := by
  have hmono : Nat.fib (m' + 3) ≤ Nat.fib (k' + 1) := Nat.fib_mono (by omega)
  have hstep : 5 * Nat.fib (m' + 1) ≤ 2 * Nat.fib (m' + 3) := by
    have hmono' : Nat.fib (m' - 1) ≤ Nat.fib m' := Nat.fib_mono (by omega)
    have h_m1 : Nat.fib (m' + 1) = Nat.fib (m' - 1) + Nat.fib m' := by
      have := Nat.fib_add_two (n := m' - 1)
      rwa [show m' - 1 + 2 = m' + 1 by omega, show m' - 1 + 1 = m' by omega] at this
    have h_m2 : Nat.fib (m' + 2) = Nat.fib m' + Nat.fib (m' + 1) := Nat.fib_add_two
    have h_m3 : Nat.fib (m' + 3) = Nat.fib (m' + 1) + Nat.fib (m' + 2) := Nat.fib_add_two
    omega
  exact hstep.trans (Nat.mul_le_mul_left 2 hmono)

private lemma fib_diff_ge_one {m' k' : ℕ} (_hm : 1 ≤ m') (hk : m' + 2 ≤ k') :
    Nat.fib (m' + 1) + Nat.fib m' ≤ Nat.fib k' := by
  have hmono : Nat.fib (m' + 2) ≤ Nat.fib k' := Nat.fib_mono hk
  rwa [Nat.fib_add_two, add_comm] at hmono

/-- Elimination of Case 1 (`m = 0` or symmetric `k = 0`) under relative difference threshold
`277 / 500`. -/
theorem case1_contradiction_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β s) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hk1_case : k = 1 → cfPartQuot α (n + 1) = 2)
    (hk2_case : 2 ≤ k → cfPartQuot α (n + 1) = 1 ∧
      (cfPartQuot α (n + 2) = 1 ∨ cfPartQuot α (n + 2) = 2)) : False := by
  have hq_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
  have hts_ge : 2 * convDen α n + convDen α (n - 1) ≤ convDen β s := by
    rw [← hend_eq]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact (convDen_succ_of_pq_two (by omega) (hk1_case rfl)).symm.le
    · obtain ⟨ha1, _⟩ := hk2_case hk2
      have hqn1 := convDen_succ_of_pq_one (by omega : 1 ≤ n) ha1
      have hqn2 : 2 * convDen α n + convDen α (n - 1) ≤ convDen α (n + 2) := by
        have := one_le_cfPartQuotNat_succ hα (n + 1)
        rw [convDen_add_two, hqn1]; nlinarith [one_le_convDen hα (n + 1)]
      exact hqn2.trans (monotone_nat_of_le_succ (convDen_le_succ hα) (by omega : n + 2 ≤ n + k))
  have hα_gt : 4 / 3 < cfIter α (n + 1) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · linarith [cfIter_gt_two_of_pq_two hα (hk1_case rfl)]
    · obtain ⟨ha1, ha2⟩ := hk2_case hk2
      exact cfIter_gt_four_thirds_of_pq_one_le_two hα ha1 (by
        rw [show n + 1 + 1 = n + 2 by omega]; rcases ha2 with h | h <;> omega)
  have hqn1_le_ts : convDen α (n + 1) ≤ convDen β s :=
    (monotone_nat_of_le_succ (convDen_le_succ hα) (by omega : n + 1 ≤ n + k)).trans hend_eq.le
  have hbridge := bridge_pred_eq_of_lt hα hβ heq1 hn hs hpred_eq hT
    (hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hqn1_le_ts)
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have := div_cfIter_lt_mul hα (m := n) (c := 3 / 4) hqpred_pos (by linarith)
  have : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ (convDen β s : ℝ) := mod_cast hts_ge
  have := div_pos hqpred_pos (zero_lt_one.trans (one_lt_cfIter_succ hβ s)); linarith

/-- Elimination of Case 2.1 (`k' = m'`): forces consecutive denominators `q_{n-1} = t_{s-1}` and
`q_n = t_s`. -/
theorem case2_1_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {n s k m : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m))
    (heq_km : (if cfPartQuot α (n + k) = 1 then k else k + 1) =
      if cfPartQuot β (s + m) = 1 then m else m + 1) :
    convDen α (n - 1) = convDen β (s - 1) ∧ convDen α ((n - 1) + 1) = convDen β ((s - 1) + 1) := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ hn hs hk hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq
  dsimp only at heq3; rw [heq_km] at heq3
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hFm'1_ne : (Nat.fib (m' + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  rw [div_self hFm'1_ne, sub_self, zero_div, one_mul, zero_mul, add_zero] at heq3
  have hns : convDen α n = convDen β s := by exact_mod_cast heq3.symm
  exact ⟨hpred_eq, by rwa [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega]⟩

/-- Elimination of Case 2.2 (`k' ≥ m' + 2` or `k' = m' + 1 ≥ 4`) under relative difference
threshold `277 / 500`. -/
theorem case2_2_contradiction_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hcase : (if cfPartQuot β (s + m) = 1 then m else m + 1) + 2 ≤
        (if cfPartQuot α (n + k) = 1 then k else k + 1) ∨
      ((if cfPartQuot α (n + k) = 1 then k else k + 1) =
          (if cfPartQuot β (s + m) = 1 then m else m + 1) + 1 ∧
        4 ≤ (if cfPartQuot α (n + k) = 1 then k else k + 1))) : False := by
  set k' := if cfPartQuot α (n + k) = 1 then k else k + 1
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hk'_ge_m'1 : m' + 1 ≤ k' := by rcases hcase with h | ⟨h, _⟩ <;> omega
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have : 1 ≤ m' := by dsimp only [m']; split_ifs <;> omega
    have : k' ≤ 2 := by dsimp only [k']; split_ifs <;> omega
    omega
  have hsand := convDen_succ_lt_of_block_gt hα hβ hn (by omega : 1 ≤ s) hk2 hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hk'_ge_m'1
  have hbridge := bridge_pred_eq_of_lt hα hβ heq1 hn hs hpred_eq hT
    (hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hsand.le)
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega) hk hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq
  dsimp only at heq3
  have hq_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hFm'1_pos : 0 < (Nat.fib (m' + 1) : ℝ) := mod_cast Nat.fib_pos.mpr (by omega : 0 < m' + 1)
  rcases hcase with hge2 | ⟨heq_succ, hk'4⟩
  · have hm'1 : 1 ≤ m' := by dsimp only [m']; split_ifs <;> omega
    have hfib1 : 5 / 2 ≤ (Nat.fib (k' + 1) : ℝ) / (Nat.fib (m' + 1) : ℝ) := by
      rw [le_div_iff₀ hFm'1_pos]
      linarith [show (5 : ℝ) * Nat.fib (m' + 1) ≤ 2 * Nat.fib (k' + 1) from
        mod_cast fib_ratio_ge_five_halves hm'1 hge2]
    have hfib2 : 1 ≤ ((Nat.fib k' : ℝ) - (Nat.fib m' : ℝ)) / (Nat.fib (m' + 1) : ℝ) := by
      rw [le_div_iff₀ hFm'1_pos]
      linarith [show (Nat.fib (m' + 1) : ℝ) + Nat.fib m' ≤ Nat.fib k' from
        mod_cast fib_diff_ge_one hm'1 hge2]
    have := div_cfIter_lt_mul hα (m := n) (c := 1) hqpred_pos
      (by linarith [one_lt_cfIter_succ hα n])
    have := div_pos hqpred_pos (zero_lt_one.trans (one_lt_cfIter_succ hβ s))
    have hts_lb : (5 / 2) * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ (convDen β s : ℝ) := by
      rw [heq3]; nlinarith
    linarith
  · have hm'3 : 3 ≤ m' := by omega
    have hα_gt : 11 / 7 < cfIter α (n + 1) := by
      by_cases hk3 : k = 3
      · subst hk3
        have ha3 : cfPartQuot α (n + 3) = 2 := by
          rcases hlastα with h1 | h2 <;> [simp [k', h1] at hk'4; exact h2]
        have h2_lt : cfIter α (n + 2) < 3 / 2 := by
          rw [cfIter_eq_pq_add_inv hα (n + 2), hmidα 2 (by omega) (by omega), Int.cast_one]
          linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2)
            (cfIter_gt_two_of_pq_two hα ha3)]
        rw [cfIter_eq_pq_add_inv hα (n + 1), hmidα 1 le_rfl (by omega), Int.cast_one]
        linarith [one_div_lt_one_div_of_lt (zero_lt_one.trans (one_lt_cfIter_succ hα (n + 1)))
          h2_lt]
      · have hk4 : 4 ≤ k := by dsimp only [k'] at hk'4; split_ifs at hk'4 <;> omega
        have ha4 : cfPartQuot α (n + 4) ≤ 2 := by
          rcases eq_or_lt_of_le hk4 with rfl | hk5
          · rcases hlastα with h1 | h2 <;> omega
          · rw [hmidα 4 (by omega) (by omega)]; norm_num
        exact cfIter_gt_eleven_sevenths_of_pq_one_one_one_le_two hα (hmidα 1 le_rfl (by omega))
          (hmidα 2 (by omega) (by omega)) (hmidα 3 (by omega) (by omega)) ha4
    have hβ_lt : cfIter β (s + 1) < 7 / 4 := by
      have hm2 : 2 ≤ m := by dsimp only [m'] at hm'3; split_ifs at hm'3 <;> omega
      by_cases hm2_eq : m = 2
      · subst hm2_eq
        have hb2 : cfPartQuot β (s + 2) = 2 := by
          rcases hlastβ with h1 | h2 <;> [simp [m', h1] at hm'3; exact h2]
        rw [cfIter_eq_pq_add_inv hβ (s + 1), hmidβ 1 le_rfl (by omega), Int.cast_one]
        linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2)
          (cfIter_gt_two_of_pq_two hβ hb2)]
      · have hm3 : 3 ≤ m := by omega
        have hb3 : cfPartQuot β (s + 3) ≤ 2 := by
          rcases eq_or_lt_of_le hm3 with rfl | hm4
          · rcases hlastβ with h1 | h2 <;> omega
          · rw [hmidβ 3 (by omega) (by omega)]; norm_num
        rw [cfIter_eq_pq_add_inv hβ (s + 1), hmidβ 1 le_rfl (by omega), Int.cast_one]
        linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 4 / 3)
          (cfIter_gt_four_thirds_of_pq_one_le_two hβ (hmidβ 2 (by omega) (by omega)) hb3)]
    have hinv_α := div_cfIter_lt_mul hα (m := n) (c := 7 / 11) hqpred_pos (by linarith)
    have hinv_β := mul_lt_div_cfIter hβ (m := s) (c := 4 / 7) hqpred_pos (by linarith)
    have hts_lb : (8 / 5) * (convDen α n : ℝ) + (3 / 8) * (convDen α (n - 1) : ℝ) ≤
        (convDen β s : ℝ) := by
      rcases eq_or_lt_of_le hk'4 with hk'eq | hk'5
      · have hm'eq : m' = 3 := by omega
        rw [heq3, show (Nat.fib (k' + 1) : ℝ) = 5 by rw [← hk'eq]; norm_cast,
          show (Nat.fib k' : ℝ) = 3 by rw [← hk'eq]; norm_cast,
          show (Nat.fib (m' + 1) : ℝ) = 3 by rw [hm'eq]; norm_cast,
          show (Nat.fib m' : ℝ) = 2 by rw [hm'eq]; norm_cast]; linarith
      · have hm'4 : 4 ≤ m' := by omega
        have hfib1 : 8 / 5 ≤ (Nat.fib (k' + 1) : ℝ) / (Nat.fib (m' + 1) : ℝ) := by
          rw [heq_succ, le_div_iff₀ hFm'1_pos]
          linarith [show (8 : ℝ) * Nat.fib (m' + 1) ≤ 5 * Nat.fib (m' + 2) from
            mod_cast fib_ratio_ge_eight_fifths m' hm'4]
        have hfib2 : 3 / 8 ≤ ((Nat.fib k' : ℝ) - (Nat.fib m' : ℝ)) / (Nat.fib (m' + 1) : ℝ) := by
          rw [heq_succ, le_div_iff₀ hFm'1_pos]
          have h2 : (3 : ℝ) * Nat.fib (m' + 1) ≤ 8 * Nat.fib (m' - 1) :=
            mod_cast fib_diff_ge_three_eighths m' hm'4
          have hsub : (Nat.fib (m' + 1) : ℝ) - Nat.fib m' = Nat.fib (m' - 1) := by
            have := Nat.fib_add_two (n := m' - 1)
            rw [show m' - 1 + 2 = m' + 1 by omega, show m' - 1 + 1 = m' by omega] at this
            linarith [show (Nat.fib (m' + 1) : ℝ) = Nat.fib (m' - 1) + Nat.fib m' from
              mod_cast this]
          linarith
        rw [heq3]; nlinarith
    linarith

private lemma sandwich_three_halves {α β T₀ : ℝ} (hα : Irrational α) {n s : ℕ} (hn : 2 ≤ n)
    (ha1 : cfPartQuot α (n + 1) = 1) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hts_eq : (convDen β s : ℝ) = (3 / 2) * (convDen α n : ℝ) + (1 / 2) * (convDen α (n - 1) : ℝ)) :
    convDen α (n + 1) = convDen α n + convDen α (n - 1) ∧ convDen α (n + 1) < convDen β s ∧
      convDen β s < convDen α (n + 2) ∧ T₀ ≤ (convDen β s : ℝ) - 1 / 2 := by
  have hqn1 := convDen_succ_of_pq_one (by omega : 1 ≤ n) ha1
  have hqn_gtR : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
  have hlo : (convDen α (n + 1) : ℝ) < convDen β s := by rw [hqn1]; push_cast; linarith
  have hqn2 : 2 * convDen α n + convDen α (n - 1) ≤ convDen α (n + 2) := by
    have := one_le_cfPartQuotNat_succ hα (n + 1)
    rw [convDen_add_two, hqn1]; nlinarith [one_le_convDen hα (n + 1)]
  have hhi : (convDen β s : ℝ) < convDen α (n + 2) := by
    have : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) ≤ convDen α (n + 2) := mod_cast hqn2
    linarith
  have hq_lt1 : convDen α (n - 1) < convDen α (n + 1) := by
    rw [hqn1]; have := one_le_convDen hα n; omega
  have : (convDen α (n - 1) : ℝ) + 1 ≤ convDen β s := mod_cast (hq_lt1.trans (mod_cast hlo))
  exact ⟨hqn1, mod_cast hlo, mod_cast hhi, by linarith⟩

/-- Elimination of Case 2.3.a (`(k', m') = (3, 2)` with a partial quotient `2` at the end) under
relative difference threshold `277 / 500`. -/
theorem case2_3_a_contradiction_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hk'3 : (if cfPartQuot α (n + k) = 1 then k else k + 1) = 3)
    (hm'2 : (if cfPartQuot β (s + m) = 1 then m else m + 1) = 2)
    (hor2 : cfPartQuot α (n + k) = 2 ∨ cfPartQuot β (s + m) = 2) : False := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega) hk hm
    hmidα hlastα hmidβ hlastβ hpred_eq hend_eq
  dsimp only at heq3
  rw [hk'3, hm'2, show Nat.fib 4 = 3 by decide, show Nat.fib 3 = 2 by decide,
    show Nat.fib 2 = 1 by decide] at heq3; push_cast at heq3
  have hts_eq : (convDen β s : ℝ) =
      (3 / 2) * (convDen α n : ℝ) + (1 / 2) * (convDen α (n - 1) : ℝ) := by linarith
  have hk2 : 2 ≤ k := by split_ifs at hk'3 <;> omega
  obtain ⟨hqn1, hsand_lo, hsand_hi, hT_mid⟩ :=
    sandwich_three_halves hα hn (hmidα 1 le_rfl (by omega)) hT hts_eq
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hqn_gtR : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
  have hqn1R : (convDen α (n + 1) : ℝ) = convDen α n + convDen α (n - 1) := mod_cast hqn1
  have hψ_lt : α.irrationalityMeasureFun (convDen α (n + 1)) <
      β.irrationalityMeasureFun (convDen β (s - 1)) := by
    have hξ : α.irrationalityMeasureFun (convDen α (n + 1)) =
        1 / ((convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ)) := by
      have h := irrFun_convDen_eq_mul_add hα (by omega : 1 ≤ n + 1)
      rwa [show n + 1 + 1 = n + 2 by omega, Nat.add_sub_cancel] at h
    have hη := irrFun_convDen_pred_eq hβ hs; rw [← hpred_eq] at hη
    have hB_pos : 0 < (convDen β s : ℝ) + (convDen α (n - 1) : ℝ) / cfIter β (s + 1) := by
      have := one_le_convDen hβ s; have := one_lt_cfIter_succ hβ s; positivity
    have := div_cfIter_lt_mul hβ (m := s) (c :=
      1) hqpred_pos (by linarith [one_lt_cfIter_succ hβ s])
    have hA_gt : 2 * (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) <
        (convDen α (n + 1) : ℝ) * cfIter α (n + 2) + (convDen α n : ℝ) := by
      rw [hqn1R]; nlinarith [one_lt_cfIter_succ hα (n + 1)]
    rw [← hpred_eq, hξ, hη]; exact one_div_lt_one_div_of_lt hB_pos (by linarith)
  have hbridge := bridge_mid_sandwich_of_lt hα hβ heq1 hs hpred_eq hsand_lo hsand_hi hT_mid hψ_lt
  by_cases hb1 : cfPartQuot β (s + 1) = 2
  · have hα_gt : 3 / 2 < cfIter α (n + 2) := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have ha2 : cfPartQuot α (n + 2) = 2 := by
          rcases hlastα with h1 | h2 <;> [simp [h1] at hk'3; exact h2]
        linarith [cfIter_gt_two_of_pq_two hα ha2]
      · have hk_eq3 : k = 3 := by split_ifs at hk'3 <;> omega
        subst hk_eq3
        have ha3 : cfPartQuot α (n + 3) = 1 := by
          rcases hlastα with h1 | h2 <;> [exact h1; simp [h2] at hk'3]
        exact cfIter_gt_three_halves_of_pq_ge_one_one hα (by rw [hmidα 2 (by omega) (by omega)]) ha3
    have := div_cfIter_lt_mul hβ (m := s) (c := 1 / 2) hqpred_pos
      (by linarith [cfIter_gt_two_of_pq_two hβ hb1])
    rw [hqn1R, hts_eq] at hbridge; nlinarith
  · have hm_eq2 : m = 2 := by
      by_cases h1 : cfPartQuot β (s + m) = 1
      · simp only [h1, ↓reduceIte] at hm'2; exact hm'2
      · simp only [h1, ↓reduceIte] at hm'2; have hm1 : m = 1 := by omega
        subst hm1; rcases hlastβ with h | h <;> contradiction
    subst hm_eq2
    have hb2 : cfPartQuot β (s + 2) = 1 := by
      rcases hlastβ with h1 | h2 <;> [exact h1; simp [h2] at hm'2]
    have := cfIter_gt_three_halves_of_pq_ge_one_one hβ (by rw [hmidβ 1 le_rfl (by omega)]) hb2
    have hk_eq2 : k = 2 := by rcases hor2 with ha2 | hb2' <;> [split_ifs at hk'3 <;> omega; omega]
    subst hk_eq2
    have ha2 : cfPartQuot α (n + 2) = 2 := by
      rcases hlastα with h1 | h2 <;> [simp [h1] at hk'3; exact h2]
    have := cfIter_gt_two_of_pq_two hα ha2
    have := div_cfIter_lt_mul hβ (m := s) (c := 2 / 3) hqpred_pos (by linarith)
    rw [hqn1R, hts_eq] at hbridge; nlinarith

/-- Elimination of Case 2.3.b (`(k', m') = (2, 1)` with a partial quotient `2` at the end) under
relative difference threshold `277 / 500`. -/
theorem case2_3_b_contradiction_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hk'2 : (if cfPartQuot α (n + k) = 1 then k else k + 1) = 2)
    (hm'1 : (if cfPartQuot β (s + m) = 1 then m else m + 1) = 1)
    (hor2 : cfPartQuot α (n + k) = 2 ∨ cfPartQuot β (s + m) = 2) : False := by
  have hm_eq1 : m = 1 := by split_ifs at hm'1 <;> omega
  subst hm_eq1
  have hb1 : cfPartQuot β (s + 1) = 1 := by
    by_cases h1 : cfPartQuot β (s + 1) = 1 <;> [exact h1; simp [h1] at hm'1]
  have hk_eq1 : k = 1 := by split_ifs at hk'2 <;> omega
  subst hk_eq1
  have ha1 : cfPartQuot α (n + 1) = 2 := by rcases hor2 with ha | hb <;> [exact ha; omega]
  have hts1_eq : convDen β (s + 1) = convDen β s + convDen α (n - 1) := by
    rw [convDen_succ_of_pq_one (by omega) hb1, hpred_eq]
  have hqn1 := convDen_succ_of_pq_two (by omega : 1 ≤ n) ha1
  have hts_eq : convDen β s = 2 * convDen α n := by omega
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have hqn_gtR : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
  have hψ_lt : β.irrationalityMeasureFun (convDen β (s - 1)) <
      α.irrationalityMeasureFun (convDen α (n - 1)) := by
    have hξ := irrFun_convDen_pred_eq hα hn
    have hη := irrFun_convDen_pred_eq hβ hs; rw [← hpred_eq] at hη
    have ha_den : 0 < (convDen α n : ℝ) + (convDen α (n - 1) : ℝ) / cfIter α (n + 1) := by
      have := one_le_convDen hα n; have := one_lt_cfIter_succ hα n; positivity
    rw [← hpred_eq, hξ, hη]; apply one_div_lt_one_div_of_lt ha_den
    have := div_cfIter_lt_mul hα (m := n) (c :=
      1) hqpred_pos (by linarith [one_lt_cfIter_succ hα n])
    have := div_pos hqpred_pos (zero_lt_one.trans (one_lt_cfIter_succ hβ s))
    linarith [show (convDen β s : ℝ) = 2 * convDen α n from mod_cast hts_eq]
  have hbridge := bridge_pred_eq_of_lt hα hβ heq1 hn hs hpred_eq hT hψ_lt
  have := div_cfIter_lt_mul hα (m := n) (c := 1 / 2) hqpred_pos
    (by linarith [cfIter_gt_two_of_pq_two hα ha1])
  have := mul_lt_div_cfIter hβ (m := s) (c := 1 / 2) hqpred_pos
    (by linarith [cfIter_lt_two_of_pq_one hβ hb1])
  rw [show (convDen β s : ℝ) = 2 * convDen α n from mod_cast hts_eq] at hbridge; linarith

/-- Elimination of the first Case 2.4 configuration (`(k, m) = (2, 1)` with `b_{s+3} = 1`) under
relative difference threshold `277 / 500`. -/
theorem case2_4_first_contradiction_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + 2) = convDen β (s + 1)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (ha1 : cfPartQuot α (n + 1) = 1) (ha2 : cfPartQuot α (n + 2) = 1)
    (hb1 : cfPartQuot β (s + 1) = 1) (hb3 : cfPartQuot β (s + 3) = 1) : False := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega)
    (k := 2) (m := 1) (by omega) (by omega) (fun i _ _ ↦ by interval_cases i; exact ha1)
    (Or.inl ha2) (fun j _ _ ↦ by omega) (Or.inl hb1) hpred_eq hend_eq
  dsimp only at heq3; simp only [ha2, hb1, ↓reduceIte, show Nat.fib 3 = 2 by decide,
    show Nat.fib 2 = 1 by decide, show Nat.fib 1 = 1 by decide] at heq3; push_cast at heq3
  have hts_eq : (convDen β s : ℝ) = 2 * (convDen α n : ℝ) := by linarith
  have hqn1 := convDen_succ_of_pq_one (by omega : 1 ≤ n) ha1
  have hqn_gt : (convDen α (n - 1) : ℝ) < (convDen α n : ℝ) := mod_cast convDen_pred_lt hα hn
  have hqn1_le : convDen α (n + 1) ≤ convDen β s := by
    rw [hqn1]; exact_mod_cast (by linarith : (convDen α n : ℝ) + convDen α (n - 1) ≤ convDen β s)
  have hbridge := bridge_pred_eq_of_lt hα hβ heq1 hn hs hpred_eq hT
    (hα.irrationalityMeasureFun_convDen_lt_of_convDen_le hβ hn hs hqn1_le)
  have hb2_ge1 : 1 ≤ cfPartQuot β (s + 2) :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_cfIter_succ hβ (s + 1)).le)
  have := cfIter_gt_three_halves_of_pq_ge_one_one hα (by rw [ha1]) ha2
  have := cfIter_lt_five_thirds_of_pq_one_ge_one_one hβ hb1 hb2_ge1 hb3
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have := div_cfIter_lt_mul hα (m := n) (c := 2 / 3) hqpred_pos (by linarith)
  have := mul_lt_div_cfIter hβ (m := s) (c := 3 / 5) hqpred_pos (by linarith)
  rw [hts_eq] at hbridge; linarith

/-- Elimination of the second Case 2.4 configuration (`(k, m) = (3, 2)` with `a_{n+5} = 1` and
`b_{s+4} = 1`) under relative difference threshold `277 / 500`. -/
theorem case2_4_second_contradiction_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + 3) = convDen β (s + 2)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (ha1 : cfPartQuot α (n + 1) = 1) (ha2 : cfPartQuot α (n + 2) = 1)
    (ha3 : cfPartQuot α (n + 3) = 1) (ha5 : cfPartQuot α (n + 5) = 1)
    (hb1 : cfPartQuot β (s + 1) = 1) (hb2 : cfPartQuot β (s + 2) = 1)
    (hb4 : cfPartQuot β (s + 4) = 1) : False := by
  have heq3 := convDen_eq_fib_ratio_of_block_eq hα hβ (by omega) (by omega)
    (k := 3) (m := 2) (by omega) (by omega) (fun i _ _ ↦ by interval_cases i <;> assumption)
    (Or.inl ha3) (fun j _ _ ↦ by interval_cases j; exact hb1) (Or.inl hb2) hpred_eq hend_eq
  dsimp only at heq3; simp only [ha3, hb2, ↓reduceIte, show Nat.fib 4 = 3 by decide,
    show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide] at heq3; push_cast at heq3
  have hts_eq : (convDen β s : ℝ) =
      (3 / 2) * (convDen α n : ℝ) + (1 / 2) * (convDen α (n - 1) : ℝ) := by linarith
  obtain ⟨hqn1, hsand_lo, hsand_hi, hT_mid⟩ := sandwich_three_halves hα hn ha1 hT hts_eq
  have hψ_lt : α.irrationalityMeasureFun (convDen α (n + 1)) <
      β.irrationalityMeasureFun (convDen β (s - 1)) := by
    have hts1_le : convDen β (s + 1) ≤ convDen α (n + 2) := by
      have hts1_R : (convDen β (s + 1) : ℝ) =
          (3 / 2) * (convDen α n : ℝ) + (3 / 2) * (convDen α (n - 1) : ℝ) := by
        rw [convDen_succ_of_pq_one (by omega) hb1, ← hpred_eq]; push_cast; linarith
      have h2R : (convDen α (n + 2) : ℝ) = 2 * convDen α n + convDen α (n - 1) := by
        have ha2_n : cfPartQuotNat α (n + 2) = 1 := by rw [cfPartQuotNat_def, ha2]; rfl
        rw [convDen_add_two, ha2_n, one_mul, hqn1]; push_cast; ring
      have : (convDen α (n - 1) : ℝ) < convDen α n := mod_cast convDen_pred_lt hα hn
      exact_mod_cast (show (convDen β (s + 1) : ℝ) ≤ convDen α (n + 2) by linarith)
    have h := hβ.irrationalityMeasureFun_convDen_lt_of_convDen_le
      (n := s) (s := n + 2) hα (by omega) (by omega) hts1_le
    rwa [show n + 2 - 1 = n + 1 by omega] at h
  have hbridge := bridge_mid_sandwich_of_lt hα hβ heq1 hs hpred_eq hsand_lo hsand_hi hT_mid hψ_lt
  have ha4_ge1 : 1 ≤ cfPartQuot α (n + 4) :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_cfIter_succ hα (n + 3)).le)
  have hb3_ge1 : 1 ≤ cfPartQuot β (s + 3) :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_cfIter_succ hβ (s + 2)).le)
  have := cfIter_gt_eight_fifths_of_pq_one_one_ge_one_one hα ha2 ha3 ha4_ge1 ha5
  have := cfIter_gt_eight_fifths_of_pq_one_one_ge_one_one hβ hb1 hb2 hb3_ge1 hb4
  have hq_pos : 0 < (convDen α n : ℝ) := mod_cast one_le_convDen hα n
  have hqpred_pos : 0 < (convDen α (n - 1) : ℝ) := mod_cast one_le_convDen hα (n - 1)
  have := (mod_cast convDen_pred_lt hα hn : (convDen α (n - 1) : ℝ) < convDen α n)
  have := div_cfIter_lt_mul hβ (m := s) (c := 5 / 8) hqpred_pos (by linarith)
  have hqn1R : (convDen α (n + 1) : ℝ) = convDen α n + convDen α (n - 1) := mod_cast hqn1
  rw [hqn1R, hts_eq] at hbridge; nlinarith

/-! ### 6. Finiteness of `B`-letters and CF-equivalence classification at threshold `277 / 500` -/

private lemma block_m_ne_zero_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {K_1 k₁ k₂ n s k m : ℕ} (hk₁ : K_1 + 1 ≤ k₁) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hK_1L : ∀ k₀ : ℕ, (∃ n₀ s₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ s₀ ∧
      denomWord α β k₀ = .both (n₀ - 1) (s₀ - 1) ∧ denomWord α β (k₀ + 1) = .left n₀ ∧
      denomWord α β (k₀ + 2) = .both (n₀ + 1) s₀ ∧ cfPartQuot α (n₀ + 1) = 1) → k₀ ≤ K_1)
    (hb₁ : denomWord α β k₁ = .both (n - 1) (s - 1))
    (hb₂ : denomWord α β k₂ = .both (n + k) (s + m)) (hsum : k + m = k₂ - k₁ - 1)
    (hL_ex : ∀ j, n - 1 < j → j < n + k → ∃ p ∈ Finset.Ioo k₁ k₂, denomWord α β p = .left j)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hleft2 : 1 ≤ k → (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1) ∧
      (cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)) (hm0 : m = 0) (hk1 : 1 ≤ k) :
    False := by
  obtain ⟨hmidα, hlastα⟩ := hleft2 hk1
  refine case1_contradiction_of_lt hα hβ heq1 hn hs hk1 hpred_eq
    (by simpa [hm0] using hend_eq) hT ?_ fun hk2 ↦ ⟨hmidα 1 le_rfl (by omega), by
      rcases eq_or_lt_of_le hk2 with rfl | _
      · exact hlastα
      · exact Or.inl (hmidα 2 (by omega) (by omega))⟩
  rintro rfl; rcases hlastα with h1 | h2
  · exfalso; have hk2_eq : k₂ = k₁ + 2 := by rw [hm0] at hsum; omega
    obtain ⟨p, hp_mem, hpw⟩ := hL_ex n (by omega) (by omega)
    have := Finset.mem_Ioo.mp hp_mem; have hp_eq : p = k₁ + 1 := by omega
    have := hK_1L k₁ ⟨n, s, by omega, by omega, hb₁, hp_eq ▸ hpw,
      by simpa [hk2_eq, hm0] using hb₂, h1⟩; omega
  · exact h2

private lemma block_of_lt_km_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n s k m : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    (hmidα : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → cfPartQuot α (n + i) = 1)
    (hlastα : cfPartQuot α (n + k) = 1 ∨ cfPartQuot α (n + k) = 2)
    (hmidβ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → cfPartQuot β (s + j) = 1)
    (hlastβ : cfPartQuot β (s + m) = 1 ∨ cfPartQuot β (s + m) = 2)
    (hpred_eq : convDen α (n - 1) = convDen β (s - 1))
    (hend_eq : convDen α (n + k) = convDen β (s + m)) (hT : T₀ ≤ (convDen α (n - 1) : ℝ))
    (hlt : (if cfPartQuot β (s + m) = 1 then m else m + 1) <
      if cfPartQuot α (n + k) = 1 then k else k + 1) :
    ((k = 2 ∧ m = 1) ∨ (k = 3 ∧ m = 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → cfPartQuot α (n + i) = 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → cfPartQuot β (s + j) = 1) := by
  set k' := if cfPartQuot α (n + k) = 1 then k else k + 1
  set m' := if cfPartQuot β (s + m) = 1 then m else m + 1
  have hk'1 : 1 ≤ k' := by dsimp only [k']; split_ifs <;> omega
  have hm'1 : 1 ≤ m' := by dsimp only [m']; split_ifs <;> omega
  by_cases hbig : m' + 1 < k' ∨ (k' = m' + 1 ∧ 4 ≤ k')
  · exact False.elim (case2_2_contradiction_of_lt hα hβ heq1 hn hs hk1 hm1
      hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hT hbig)
  · have hk'_le3 : k' ≤ 3 := by omega
    by_cases hor2 : cfPartQuot α (n + k) = 2 ∨ cfPartQuot β (s + m) = 2
    · rcases eq_or_lt_of_le hk'_le3 with hk'3 | hk'2
      · exact False.elim (case2_3_a_contradiction_of_lt hα hβ heq1 hn hs hk1 hm1
          hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hT (by omega) (by omega) hor2)
      · exact False.elim (case2_3_b_contradiction_of_lt hα hβ heq1 hn hs hk1 hm1
          hpred_eq hend_eq hT (by omega) (by omega) hor2)
    · have ha_last1 : cfPartQuot α (n + k) = 1 := by rcases hlastα with h1 | h2 <;> omega
      have hb_last1 : cfPartQuot β (s + m) = 1 := by rcases hlastβ with h1 | h2 <;> omega
      have hk'_eq2 : k' = k := by simp [k', ha_last1]
      have hm'_eq : m' = m := by simp [m', hb_last1]
      refine ⟨by omega, fun i hi1 hi2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
      · rcases eq_or_lt_of_le hi2 with rfl | _ <;> [exact ha_last1; exact hmidα i hi1 (by omega)]
      · rcases eq_or_lt_of_le hj2 with rfl | _ <;> [exact hb_last1; exact hmidβ j hj1 (by omega)]

private lemma block_must_be_case2_4_or_swap_of_lt {α β T₀ : ℝ} (hα : Irrational α)
    (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {N_eq K_1 : ℕ} (hN_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → convDen α p.1 = convDen β p.2 →
      convDen α (p.1 + 1) = convDen β (p.2 + 1) → p.1 ≤ N_eq ∧ p.2 ≤ N_eq)
    (hK_1L : ∀ k₀ : ℕ, (∃ n₀ s₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ s₀ ∧
      denomWord α β k₀ = .both (n₀ - 1) (s₀ - 1) ∧ denomWord α β (k₀ + 1) = .left n₀ ∧
      denomWord α β (k₀ + 2) = .both (n₀ + 1) s₀ ∧ cfPartQuot α (n₀ + 1) = 1) → k₀ ≤ K_1)
    (hK_1R : ∀ k₀ : ℕ, (∃ n₀ s₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ s₀ ∧
      denomWord α β k₀ = .both (n₀ - 1) (s₀ - 1) ∧ denomWord α β (k₀ + 1) = .right s₀ ∧
      denomWord α β (k₀ + 2) = .both n₀ (s₀ + 1) ∧ cfPartQuot β (s₀ + 1) = 1) → k₀ ≤ K_1)
    {k₁ k₂ n s k m : ℕ} (hk₁ : K_1 + 1 ≤ k₁) (hk12 : k₁ < k₂)
    (hn : 3 ≤ n) (hs : 3 ≤ s) (hN : N_eq < n - 1 ∧ N_eq < s - 1)
    (hb₁ : denomWord α β k₁ = .both (n - 1) (s - 1))
    (hb₂ : denomWord α β k₂ = .both (n + k) (s + m))
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth)
    (hk_def : k = ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card)
    (hm_def : m = ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card)
    (hT : T₀ ≤ (convDen α (n - 1) : ℝ)) :
    (((k = 2 ∧ m = 1) ∨ (k = 3 ∧ m = 2)) ∨ ((k = 1 ∧ m = 2) ∨ (k = 2 ∧ m = 3))) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → cfPartQuot α (n + i) = 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → cfPartQuot β (s + j) = 1) := by
  have heq1' : ∀ t : ℝ, T₀ ≤ t → |β.irrationalityMeasureFun t - α.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (β.irrationalityMeasureFun t) (α.irrationalityMeasureFun t) :=
    fun t ht ↦ by rw [abs_sub_comm, min_comm]; exact heq1 t ht
  obtain ⟨_, _, _, _, hsum, hL_ex, hR_ex⟩ :=
    denomWord_block_between_both hα hβ (by omega : 1 ≤ k₁) hk12 hb₁ hb₂ hmid
  rw [← hk_def, ← hm_def] at hsum
  obtain ⟨hq0, ht0⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega : 1 ≤ k₁)).mp hb₁
  obtain ⟨hq2, ht2⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hb₂
  have hpred_eq : convDen α (n - 1) = convDen β (s - 1) := hq0.trans ht0.symm
  have hend_eq : convDen α (n + k) = convDen β (s + m) := hq2.trans ht2.symm
  have hTβ : T₀ ≤ (convDen β (s - 1) : ℝ) := hT.trans_eq (mod_cast hpred_eq)
  have hneq_pred : convDen α (n + k - 1) ≠ convDen β (s + m - 1) := fun h ↦ by
    have := hN_eq (n + k - 1, s + m - 1) (by omega) (by omega) h
      (by simpa [show n + k - 1 + 1 = n + k by omega,
        show s + m - 1 + 1 = s + m by omega] using hend_eq); omega
  have hprop2 := prop2_of_denomWord_block_of_lt hα hβ heq1 (n := n) (s := s)
    (by omega : 1 ≤ k₁) hk12 (by omega) (by omega) hmid hT
  dsimp only at hprop2; rw [← hk_def, ← hm_def] at hprop2
  obtain ⟨hleft2, hright2⟩ := hprop2 hb₁ hb₂ hneq_pred
  have hkm_ne0 : ¬ (k = 0 ∧ m = 0) := fun ⟨hk0, hm0⟩ ↦ by
    subst hk0 hm0; have := hN_eq (n - 1, s - 1) (by omega) (by omega) hpred_eq
      (by simpa [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega] using hend_eq); omega
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ block_m_ne_zero_of_lt hα hβ heq1 hk₁ (by omega) (by omega)
    hK_1L hb₁ hb₂ hsum hL_ex hpred_eq hend_eq hT hleft2 hm0 (by omega)
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ block_m_ne_zero_of_lt hβ hα heq1' hk₁ (by omega) (by omega)
    (fun k₀ ⟨s₀, n₀, hs₀, hn₀, h0, h1, h2, hbq⟩ ↦ hK_1R k₀ ⟨n₀, s₀, hn₀, hs₀,
      by rw [← denomWord_swap, h0, DenomLetter.swap_both],
      by rw [← denomWord_swap, h1, DenomLetter.swap_left],
      by rw [← denomWord_swap, h2, DenomLetter.swap_both], hbq⟩)
    (by rw [← denomWord_swap, hb₁, DenomLetter.swap_both])
    (by rw [← denomWord_swap, hb₂, DenomLetter.swap_both]) (by omega)
    (fun j hj1 hj2 ↦ by obtain ⟨p, hp, hpw⟩ := hR_ex j hj1 hj2
                        exact ⟨p, hp, by rw [← denomWord_swap, hpw, DenomLetter.swap_right]⟩)
    hpred_eq.symm hend_eq.symm hTβ hright2 hk0 (by omega)
  obtain ⟨hmidα, hlastα⟩ := hleft2 (by omega); obtain ⟨hmidβ, hlastβ⟩ := hright2 (by omega)
  have hne_km : (if cfPartQuot α (n + k) = 1 then k else k + 1) ≠
      if cfPartQuot β (s + m) = 1 then m else m + 1 := fun heq_km ↦ by
    have h1 := case2_1_eq hα hβ (by omega) (by omega) (by omega) (by omega)
      hmidα hlastα hmidβ hlastβ hpred_eq hend_eq heq_km
    have := hN_eq (n - 1, s - 1) (by omega) (by omega) h1.1 h1.2; omega
  rcases lt_or_gt_of_ne hne_km with hlt | hgt
  · obtain ⟨hkm, hallβ, hallα⟩ := block_of_lt_km_of_lt hβ hα heq1' (by omega) (by omega)
      (by omega) (by omega) hmidβ hlastβ hmidα hlastα hpred_eq.symm hend_eq.symm hTβ hlt
    refine ⟨Or.inr ?_, hallα, hallβ⟩
    rcases hkm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact .inl ⟨h2, h1⟩; exact .inr ⟨h2, h1⟩]
  · obtain ⟨hkm, hallα, hallβ⟩ := block_of_lt_km_of_lt hα hβ heq1 (by omega) (by omega)
      (by omega) (by omega) hmidα hlastα hmidβ hlastβ hpred_eq hend_eq hT hgt
    exact ⟨Or.inl hkm, hallα, hallβ⟩

private lemma block_pair_contra_of_lt {α β T₀ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t))
    {n₀ s₀ n₁ s₁ k_1 m_1 : ℕ} (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀)
    (hpred : convDen α n₀ = convDen β s₀) (hend : convDen α n₁ = convDen β s₁)
    (hn₁ : n₁ = n₀ + k_1 + 1) (hs₁ : s₁ = s₀ + m_1 + 1) (hT : T₀ ≤ (convDen α n₀ : ℝ))
    (ha_after : cfPartQuot α (n₁ + 2) = 1) (hb_after : cfPartQuot β (s₁ + 2) = 1)
    (hallα : ∀ i : ℕ, 1 ≤ i → i ≤ k_1 → cfPartQuot α ((n₀ + 1) + i) = 1)
    (hallβ : ∀ j : ℕ, 1 ≤ j → j ≤ m_1 → cfPartQuot β ((s₀ + 1) + j) = 1)
    (hkm : (k_1 = 2 ∧ m_1 = 1) ∨ (k_1 = 3 ∧ m_1 = 2)) : False := by
  rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact case2_4_first_contradiction_of_lt hα hβ heq1 (by omega) (by omega) (by simpa using hpred)
      (by rw [show (n₀ + 1) + 2 = n₁ by omega, show (s₀ + 1) + 1 = s₁ by omega]; exact hend)
      (by simpa using hT) (hallα 1 le_rfl (by omega)) (hallα 2 (by omega) (by omega))
      (hallβ 1 le_rfl (by omega)) (by rw [show (s₀ + 1) + 3 = s₁ + 2 by omega]; exact hb_after)
  · exact case2_4_second_contradiction_of_lt hα hβ heq1 (by omega) (by omega) (by simpa using hpred)
      (by rw [show (n₀ + 1) + 3 = n₁ by omega, show (s₀ + 1) + 2 = s₁ by omega]; exact hend)
      (by simpa using hT) (hallα 1 le_rfl (by omega)) (hallα 2 (by omega) (by omega))
      (hallα 3 (by omega) (by omega)) (by rw [show (n₀ + 1) + 5 = n₁ + 2 by omega]; exact ha_after)
      (hallβ 1 le_rfl (by omega)) (hallβ 2 (by omega) (by omega))
      (by rw [show (s₀ + 1) + 4 = s₁ + 2 by omega]; exact hb_after)

/-- Finiteness of `B`-letters in `denomWord α β` under the rational relative difference bound
`|ψ_α(t) - ψ_β(t)| < (277 / 500) * min (ψ_α(t)) (ψ_β(t))` for `t ≥ T₀`. -/
theorem finite_isBoth_denomWord_of_eventually_diff_lt_of_lt {α β T₀ : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) :
    {k : ℕ | (denomWord α β k).IsBoth}.Finite := by
  by_contra hinf; have hinf' : {k : ℕ | (denomWord α β k).IsBoth}.Infinite := hinf
  obtain ⟨S_eq, hS_eq⟩ := (finite_convDen_eq_and_succ_eq hα hβ hsep).exists_finset_coe
  let N_eq := S_eq.sup (fun p ↦ max p.1 p.2)
  have hN_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → convDen α p.1 = convDen β p.2 →
      convDen α (p.1 + 1) = convDen β (p.2 + 1) → p.1 ≤ N_eq ∧ p.2 ≤ N_eq := fun p h1 h2 h3 h4 ↦ by
    have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2)
      (by rw [← Finset.mem_coe, hS_eq]; exact ⟨h1, h2, h3, h4⟩)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  obtain ⟨K_1L, hK_1L⟩ := (finite_subword_both_left_both_one hα hβ hsep).bddAbove
  obtain ⟨K_1R, hK_1R⟩ := (finite_subword_both_right_both_one hα hβ hsep).bddAbove
  let K_1 := max K_1L K_1R
  let M_thresh := max (max (K_1 + 1) (N_eq + 5))
    (max (convDen α (N_eq + 5) + 1) (max (convDen β (N_eq + 5) + 1) (⌈T₀⌉₊ + 2)))
  obtain ⟨k₁, hk₁_both, hk₁_gt⟩ := hinf'.exists_gt M_thresh
  simp only [M_thresh, max_lt_iff] at hk₁_gt
  obtain ⟨⟨hM_K1, hM_N⟩, hM_qα, hM_qβ, hM_T⟩ := hk₁_gt
  have hex₂ := hinf'.exists_gt k₁; let k₂ := Nat.find hex₂; have hk₂_spec := Nat.find_spec hex₂
  have hex₃ := hinf'.exists_gt k₂; let k₃ := Nat.find hex₃; have hk₃_spec := Nat.find_spec hex₃
  have hmid₁₂ : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth :=
    fun p h1 h2 hb ↦ Nat.find_min hex₂ h2 ⟨hb, h1⟩
  have hmid₂₃ : ∀ p, k₂ < p → p < k₃ → ¬ (denomWord α β p).IsBoth :=
    fun p h1 h2 hb ↦ Nat.find_min hex₃ h2 ⟨hb, h1⟩
  obtain ⟨n₀, s₀, hb₁⟩ := DenomLetter.isBoth_iff.mp hk₁_both
  obtain ⟨n₁, s₁, hb₂⟩ := DenomLetter.isBoth_iff.mp hk₂_spec.1
  obtain ⟨n₂, s₂, hb₃⟩ := DenomLetter.isBoth_iff.mp hk₃_spec.1
  obtain ⟨hn₀1, hs₀1, hn₁_eq, hs₁_eq, _, _, _⟩ :=
    denomWord_block_between_both hα hβ (by omega : 1 ≤ k₁) hk₂_spec.2 hb₁ hb₂ hmid₁₂
  obtain ⟨_, _, hn₂_eq, hs₂_eq, _, _, _⟩ :=
    denomWord_block_between_both hα hβ (by omega : 1 ≤ k₂) hk₃_spec.2 hb₂ hb₃ hmid₂₃
  set k_1 := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card
  set m_1 := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card
  set k_2 := ({p ∈ Finset.Ioo k₂ k₃ | (denomWord α β p).IsLeft}).card
  set m_2 := ({p ∈ Finset.Ioo k₂ k₃ | (denomWord α β p).IsRight}).card
  have hk₁_u : k₁ ≤ denomUnionSeq α β k₁ := (denomUnionSeq_strictMono (β := β) (Or.inl hα)).id_le k₁
  obtain ⟨hq₀_eq, ht₀_eq⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega : 1 ≤ k₁)).mp hb₁
  have hmonα := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hmonβ := monotone_nat_of_le_succ (convDen_le_succ hβ)
  have hn₀_gt : N_eq + 4 < n₀ := by_contra fun _ ↦ not_le_of_gt (Nat.lt_trans (Nat.lt_succ_self _)
    hM_qα) ((hk₁_u.trans hq₀_eq.symm.le).trans (hmonα (by omega : n₀ ≤ N_eq + 5)))
  have hs₀_gt : N_eq + 4 < s₀ := by_contra fun _ ↦ not_le_of_gt (Nat.lt_trans (Nat.lt_succ_self _)
    hM_qβ) ((hk₁_u.trans ht₀_eq.symm.le).trans (hmonβ (by omega : s₀ ≤ N_eq + 5)))
  have hT₀ : T₀ ≤ (convDen α n₀ : ℝ) := (Nat.le_ceil T₀).trans (mod_cast (by
    have := hk₁_u.trans hq₀_eq.symm.le; omega : ⌈T₀⌉₊ ≤ convDen α n₀))
  have hT₁ : T₀ ≤ (convDen α n₁ : ℝ) := hT₀.trans (mod_cast hmonα (by omega : n₀ ≤ n₁))
  obtain ⟨hcase₁, hallα₁, hallβ₁⟩ := block_must_be_case2_4_or_swap_of_lt hα hβ heq1 hN_eq
    (fun k₀ h ↦ (hK_1L h).trans (le_max_left _ _)) (fun k₀ h ↦ (hK_1R h).trans (le_max_right _ _))
    (n := n₀ + 1) (s := s₀ + 1) (by omega) hk₂_spec.2 (by omega) (by omega) (by omega)
    (by simpa using hb₁) (by rw [hb₂, hn₁_eq, hs₁_eq]; congr 1 <;> ring) hmid₁₂ rfl rfl
    (by simpa using hT₀)
  obtain ⟨_, hallα₂, hallβ₂⟩ := block_must_be_case2_4_or_swap_of_lt hα hβ heq1 hN_eq
    (fun k₀ h ↦ (hK_1L h).trans (le_max_left _ _)) (fun k₀ h ↦ (hK_1R h).trans (le_max_right _ _))
    (n := n₁ + 1) (s := s₁ + 1) (by omega) hk₃_spec.2 (by omega) (by omega) (by omega)
    (by simpa using hb₂) (by rw [hb₃, hn₂_eq, hs₂_eq]; congr 1 <;> ring) hmid₂₃ rfl rfl
    (by simpa using hT₁)
  have ha_after2 : cfPartQuot α (n₁ + 2) = 1 := by
    simpa [show n₁ + 1 + 1 = n₁ + 2 by omega] using hallα₂ 1 le_rfl (by omega)
  have hb_after2 : cfPartQuot β (s₁ + 2) = 1 := by
    simpa [show s₁ + 1 + 1 = s₁ + 2 by omega] using hallβ₂ 1 le_rfl (by omega)
  obtain ⟨hq₁_eq, ht₁_eq⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hb₂
  have hpred₁ : convDen α n₀ = convDen β s₀ := hq₀_eq.trans ht₀_eq.symm
  have hend₁ : convDen α n₁ = convDen β s₁ := hq₁_eq.trans ht₁_eq.symm
  have heq1' : ∀ t : ℝ, T₀ ≤ t → |β.irrationalityMeasureFun t - α.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (β.irrationalityMeasureFun t) (α.irrationalityMeasureFun t) :=
    fun t ht ↦ by rw [abs_sub_comm, min_comm]; exact heq1 t ht
  have hT₀β : T₀ ≤ (convDen β s₀ : ℝ) := hT₀.trans_eq (mod_cast hpred₁)
  rcases hcase₁ with h | h
  · exact block_pair_contra_of_lt hα hβ heq1 hn₀1 hs₀1 hpred₁ hend₁ hn₁_eq hs₁_eq hT₀
      ha_after2 hb_after2 hallα₁ hallβ₁ h
  · exact block_pair_contra_of_lt hβ hα heq1' hs₀1 hn₀1 hpred₁.symm hend₁.symm hs₁_eq hn₁_eq
      hT₀β hb_after2 ha_after2 hallβ₁ hallα₁
      (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact .inl ⟨h2, h1⟩; exact .inr ⟨h2, h1⟩])

private lemma isCFEquiv_goldenRatio_or_sqrt_two_left {α β T₀ : ℝ} (hα : Irrational α)
    (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) :
    IsCFEquiv α goldenRatio ∨ IsCFEquiv α (√2) := by
  obtain ⟨K_B, hK_B⟩ :=
    (finite_isBoth_denomWord_of_eventually_diff_lt_of_lt hα hβ hsep heq1).bddAbove
  let U_B := denomUnionSeq α β (K_B + 1) + ⌈T₀⌉₊ + 2
  have hlarge : ∀ m : ℕ, U_B + 2 ≤ m →
      (cfPartQuot α m = 1 ∨ cfPartQuot α m = 2) ∧
        ¬ (cfPartQuot α m = 2 ∧ cfPartQuot α (m + 1) = 1) := fun m hm ↦ by
    have hqn_ge : m - 2 ≤ convDen α (m - 1) := by
      have := le_convDen_succ hα (m - 2); rwa [show m - 2 + 1 = m - 1 by omega] at this
    have hT : T₀ ≤ (convDen α (m - 1) : ℝ) - 1 / 2 := by
      have := Nat.le_ceil T₀
      linarith [show (⌈T₀⌉₊ + 1 : ℝ) ≤ convDen α (m - 1) from mod_cast (by omega : ⌈T₀⌉₊ + 1 ≤ _)]
    have hmem : DenomLetter.left (m - 1) ∈ Set.range (denomWord α β) := by
      refine (left_mem_range_denomWord_iff hα hβ).mpr fun ⟨s, hs_eq⟩ ↦ ?_
      obtain ⟨k, hk_eq⟩ : convDen α (m - 1) ∈ Set.range (denomUnionSeq α β) := by
        rw [range_denomUnionSeq (Or.inl hα), mem_denomUnionSet_iff]; exact Or.inl ⟨m - 1, rfl⟩
      have hk_gt : K_B + 1 < k := by
        by_contra! h; have := (denomUnionSeq_strictMono (β := β) (Or.inl hα)).monotone h; omega
      have hboth : denomWord α β k = .both (m - 1) s :=
        (both_mem_range_denomWord_of_one_le hα hβ (by omega : 1 ≤ k)).mpr
          ⟨hk_eq.symm, hs_eq.trans hk_eq.symm⟩
      have := hK_B (by simp [hboth] : (denomWord α β k).IsBoth); omega
    have hprop := (prop1_of_denomWord_left_of_lt hα hβ heq1 hmem hT).2.2.2
    rwa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hprop
  by_cases hex : ∃ n₀ : ℕ, U_B + 2 ≤ n₀ ∧ cfPartQuot α n₀ ≠ 1
  · obtain ⟨n₀, hn₀, hne1⟩ := hex
    have h2 : ∀ k : ℕ, n₀ ≤ k → cfPartQuot α k = 2 := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rcases (hlarge n₀ hn₀).1 with h | h <;> [exact absurd h hne1; exact h]
      | succ k hk' ih =>
        rcases (hlarge (k + 1) (by omega)).1 with h1 | h2 <;>
          [exact absurd ⟨ih, h1⟩ (hlarge k (hn₀.trans hk')).2; exact h2]
    exact Or.inr (isCFEquiv_sqrt_two_iff.mpr ⟨hα, Filter.eventually_atTop.mpr ⟨n₀, h2⟩⟩)
  · exact Or.inl (isCFEquiv_goldenRatio_iff.mpr ⟨hα, Filter.eventually_atTop.mpr
      ⟨U_B + 2, fun m hm ↦ by_contra fun hne ↦ hex ⟨m, hm, hne⟩⟩⟩)

/-- Tail classification under `|ψ_α(t) - ψ_β(t)| < (277 / 500) * min (ψ_α(t)) (ψ_β(t))`:
each of `α` and `β` is continued-fraction tail equivalent to `Real.goldenRatio` or `√2`. -/
theorem isCFEquiv_goldenRatio_or_sqrt_two_of_eventually_diff_lt {α β T₀ : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (heq1 : ∀ t : ℝ, T₀ ≤ t → |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
      (277 / 500 : ℝ) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) :
    (IsCFEquiv α goldenRatio ∨ IsCFEquiv α (√2)) ∧
      (IsCFEquiv β goldenRatio ∨ IsCFEquiv β (√2)) :=
  ⟨isCFEquiv_goldenRatio_or_sqrt_two_left hα hβ hsep heq1,
    isCFEquiv_goldenRatio_or_sqrt_two_left hβ hα
      (fun z ↦ ⟨by rw [add_comm]; exact (hsep z).1, fun h ↦ (hsep (-z)).2 (by push_cast; linarith)⟩)
      (fun t ht ↦ by rw [abs_sub_comm, min_comm]; exact heq1 t ht)⟩

/-- Tail classification under `irrationalityDiffConst α β < ENNReal.ofReal (277 / 500)`:
each of `α` and `β` is continued-fraction tail equivalent to `Real.goldenRatio` or `√2`. -/
theorem isCFEquiv_goldenRatio_or_sqrt_two_of_irrationalityDiffConst_lt {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z)
    (hlt : irrationalityDiffConst α β < ENNReal.ofReal (277 / 500)) :
    (IsCFEquiv α goldenRatio ∨ IsCFEquiv α (√2)) ∧
      (IsCFEquiv β goldenRatio ∨ IsCFEquiv β (√2)) := by
  obtain ⟨T₀, _, heq1⟩ := exists_eventually_lt_of_irrationalityDiffConst_lt hlt
  exact isCFEquiv_goldenRatio_or_sqrt_two_of_eventually_diff_lt hα hβ hsep heq1

end Papers.arxiv_2305_10264
