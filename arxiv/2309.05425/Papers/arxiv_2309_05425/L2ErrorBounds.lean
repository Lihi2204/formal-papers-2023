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

public import Papers.arxiv_2309_05425.L2Approximation

/-!
# Perturbation Bounds, Total `L²(Q)` Recovery Error, and Sample Complexity

Formalizes the second half of Section 3 of Y. V. Semenova and S. G. Solodky (`arXiv:2309.05425v1`):
the `\ell_p` data-perturbation error bound for hyperbolic cross truncation in `L²(Q)`, combined
total `L²(Q)` recovery rates under balanced cutoffs for `2 ≤ s` and `1 ≤ s < 2`, order-optimal
cutoffs `optimalCutoff` with `card(Γ_{n,γ})` complexity bounds (`γ > 1` and `γ = 1`), the
`r = 1, s = p = 2` specialization, and a non-trivial witness.

## Main declarations

* **Data-perturbation error bound in `L²(Q)`**:
  `l2PertErrConst`, `l2PertErrConst_def`, `l2PertErrConst_pos`, `norm_truncationHC_L2_sub_le`,
  `exists_norm_truncationHC_L2_sub_le`.
* **Optimal discretization cutoff**:
  `optimalCutoff`, `optimalCutoff_def`, `le_optimalCutoff`, `one_le_optimalCutoff`,
  `two_le_optimalCutoff_of_le_half`, `optimalCutoff_le_two_mul`.
* **Total `L²(Q)` recovery rates and sample complexity**:
  `norm_partialDerivL2_sub_truncationHC_pert_le_space_of_two_le`,
  `norm_partialDerivL2_sub_truncationHC_pert_le_of_two_le`,
  `exists_optimalCutoff_l2_of_two_le_one_lt`, `exists_optimalCutoff_l2_of_two_le_eq_one`,
  `norm_partialDerivL2_sub_truncationHC_pert_le_space_of_lt_two`,
  `norm_partialDerivL2_sub_truncationHC_pert_le_of_lt_two`,
  `exists_optimalCutoff_l2_of_lt_two_one_lt`, `exists_optimalCutoff_l2_of_lt_two_eq_one`,
  `norm_partialDerivL2_one_sub_truncationHC_pert_le_l2_case`,
  `exists_nontrivial_l2_recovery_witness`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 3: Lemma 3.3 (`\label{lemma_BoundPertHC}`, L657–722), Theorem 3.4 (`\label{Th1}`,
    L725–732), Corollary 3.5 (`\label{Cor1}`, L736–750), Theorem 3.6 (`\label{Th1+1}`,
    L755–762), Corollary 3.7 (`\label{Cor1+1}`, L766–780).
  - Section 4: Remark 4.5 (`\label{Rem3}`, L965–970), `r = 1, p = s = 2` `L²(Q)` specialization.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped ENNReal
namespace Papers.arxiv_2309_05425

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

/-! ### 1. Data-Perturbation Error Bound in `L²(Q)` -/

/-- Explicit closed-form data-perturbation error constant `(2 : ℝ) ^ (3 * r + 2)` in `L²(Q)`. -/
@[expose] def l2PertErrConst (r : ℕ) : ℝ := (2 : ℝ) ^ (3 * r + 2)

/-- Definitional unfolding of `l2PertErrConst`. -/
theorem l2PertErrConst_def (r : ℕ) : l2PertErrConst r = (2 : ℝ) ^ (3 * r + 2) := rfl

/-- Positivity of `l2PertErrConst r`. -/
theorem l2PertErrConst_pos (r : ℕ) : 0 < l2PertErrConst r := by rw [l2PertErrConst_def]; positivity

private lemma flCoeff_pert_diff_eq {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) (f : L2Square)
    (fδ : ℕ × ℕ → ℝ) (l j : ℕ) :
    flCoeff (truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ) l j =
      ∑ k ∈ Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊, (2 : ℝ) ^ r *
        Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l *
          (flCoeff f k j - fδ (k, j)) := by
  have hnn : 0 ≤ (n : ℝ) / underlineNat j ^ γ :=
    div_nonneg (Nat.cast_nonneg n) (underlineNat_rpow_nonneg j γ)
  rw [truncationHC_L2_sub, flCoeff_truncationHC_L2 hr, ← Finset.sum_filter]
  simp_rw [flCoeffSeq_apply]; congr 1; ext k
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc,
    mem_hyperbolicCross_iff_div_underlineNat hr hγ k j]
  exact ⟨fun ⟨⟨hrk, _⟩, _, hle⟩ ↦ ⟨hrk, (Nat.le_floor_iff hnn).mpr hle⟩,
    fun ⟨hrk, hkd⟩ ↦ ⟨⟨hrk, hkd.trans (floor_div_underlineNat_le hγ n j)⟩,
      hrk, (Nat.le_floor_iff hnn).mp hkd⟩⟩

private lemma flCoeff_pert_diff_eq_zero_of_lt {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ)
    (n : ℕ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) {l j : ℕ}
    (hlt : ⌊(n : ℝ) / underlineNat j ^ γ⌋₊ < l + r) :
    (flCoeff (truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ) l j) ^ 2 = 0 := by
  rw [flCoeff_pert_diff_eq hr hγ, Finset.sum_eq_zero fun k hk ↦ by
    rw [mullerCoeff_eq_zero_of_gt hr (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hlt),
      mul_zero, zero_mul], zero_pow (by norm_num)]

private lemma pert_slice_sum_sq_le {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ}
    (hγ : 1 ≤ γ) {δ : ℝ} {f : L2Square} {fδ : ℕ × ℕ → ℝ} (hpert : IsPerturbedCoeff p δ f fδ)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∑ l ∈ Finset.Icc 0 n,
        (flCoeff (truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ) l j) ^ 2 ≤
      ((2 : ℝ) ^ (6 * r + 1) * δ ^ 2 * (n : ℝ) ^ (2 * (2 * (r : ℝ) - invExponent p + 1 / 2))) *
        underlineNat j ^ (-3 : ℝ) := by
  have hδ := nonneg_of_isPerturbedCoeff hpert
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Δ := truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ
  let d := ⌊(n : ℝ) / underlineNat j ^ γ⌋₊; let θ := 2 * (r : ℝ) - invExponent p + 1 / 2
  have hθ : 3 / 2 ≤ θ := by
    dsimp [θ]; linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  by_cases hrd : r ≤ d
  · have hdn := floor_div_underlineNat_le hγ n j
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hr.trans hrd)
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : d - r ≤ n))
      fun l _ hnot ↦ flCoeff_pert_diff_eq_zero_of_lt hr hγ n f fδ (by simp at hnot; omega)]
    have hl_term : ∀ l ∈ Finset.Icc 0 (d - r), (flCoeff Δ l j) ^ 2 ≤
        (2 : ℝ) ^ (6 * r + 2) * δ ^ 2 * (d : ℝ) ^ (2 * (2 * (r : ℝ) - 1 / 2 - invExponent p)) *
          ((l : ℝ) + 1 / 2) := fun l _ ↦ by
      have hk_sum := sum_Icc_sub_flCoeff_mul_rpow_le hp hpert hr (d := d) j
        (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr] : 0 ≤ 2 * (r : ℝ) - 3 / 2)
      have h2pow : (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * (r : ℝ) - 3 / 2 + 1) ≤
          (2 : ℝ) ^ (3 * r + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_natCast (2 : ℝ) (3 * r + 1),
          ← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have habs : |flCoeff Δ l j| ≤ (2 : ℝ) ^ (3 * r + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * δ *
          (d : ℝ) ^ (2 * (r : ℝ) - 1 / 2 - invExponent p) := by
        rw [flCoeff_pert_diff_eq hr hγ]
        have hsum1 : |∑ k ∈ Finset.Icc r d, (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
              Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * (flCoeff f k j - fδ (k, j))| ≤
            ∑ k ∈ Finset.Icc r d, ((2 : ℝ) ^ (r + 1) * Real.sqrt ((l : ℝ) + 1 / 2)) *
              (|flCoeff f k j - fδ (k, j)| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (muller_weight_le hr
              (hr.trans (Finset.mem_Icc.mp hk).1) l) (abs_nonneg _)).trans_eq (by ring))
        rw [← Finset.mul_sum] at hsum1
        refine hsum1.trans ((mul_le_mul_of_nonneg_left hk_sum (by positivity)).trans ?_)
        rw [show 2 * (r : ℝ) - 3 / 2 + 1 - invExponent p =
          2 * (r : ℝ) - 1 / 2 - invExponent p by ring]
        exact (mul_le_mul_of_nonneg_right h2pow (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ)
          (Real.rpow_nonneg hd_pos.le _))).trans_eq' (by ring) |>.trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq; refine hsq.trans_eq ?_
      simp only [mul_pow]; rw [← pow_mul, show (3 * r + 1) * 2 = 6 * r + 2 by omega,
        Real.sq_sqrt (by positivity), rpow_two_mul hd_pos.le]; ring
    have hl_sum : ∑ l ∈ Finset.Icc 0 (d - r), ((l : ℝ) + 1 / 2) ≤ (d : ℝ) ^ 2 / 2 :=
      (sum_Icc_add_half (d - r)).trans_le (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : d - r + 1 ≤ d)) 2) (by norm_num))
    have hd_rpow : (d : ℝ) ^ (2 * θ) ≤ (n : ℝ) ^ (2 * θ) * underlineNat j ^ (-3 : ℝ) := by
      refine (Real.rpow_le_rpow hd_pos.le (Nat.floor_le (div_nonneg hn_pos.le
        (underlineNat_rpow_nonneg j γ))) (by linarith)).trans ?_
      rw [div_underlineNat_rpow hn]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_underlineNat j) (by nlinarith))
        (Real.rpow_nonneg hn_pos.le _)
    refine (Finset.sum_le_sum hl_term).trans ?_; rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hl_sum (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ (6 * r + 2) * δ ^ 2 *
        (d : ℝ) ^ (2 * (2 * (r : ℝ) - 1 / 2 - invExponent p)) * ((d : ℝ) ^ 2 / 2) =
        (2 : ℝ) ^ (6 * r + 1) * δ ^ 2 *
          ((d : ℝ) ^ (2 * (2 * (r : ℝ) - 1 / 2 - invExponent p)) * (d : ℝ) ^ 2) by
        rw [show (2 : ℝ) ^ (6 * r + 2) = (2 : ℝ) ^ (6 * r + 1) * 2 by rw [pow_succ]]; ring,
      show (d : ℝ) ^ (2 * (2 * (r : ℝ) - 1 / 2 - invExponent p)) * (d : ℝ) ^ 2 = (d : ℝ) ^ (2 * θ)
        by rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]; congr 1; dsimp [θ]; ring]
    exact (mul_le_mul_of_nonneg_left hd_rpow (by positivity)).trans_eq (by ring)
  · rw [Finset.sum_eq_zero fun l _ ↦ flCoeff_pert_diff_eq_zero_of_lt hr hγ n f fδ (by omega)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg δ))
      (Real.rpow_nonneg hn_pos.le _)) (underlineNat_rpow_nonneg j _)

/-- `L²(Q)` data-perturbation bound for `truncationHC_L2`. -/
theorem norm_truncationHC_L2_sub_le {r : ℕ} (hr : 1 ≤ r) {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ}
    (hγ : 1 ≤ γ) {δ : ℝ} {f : L2Square} {fδ : ℕ × ℕ → ℝ} (hpert : IsPerturbedCoeff p δ f fδ)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ‖ ≤
      l2PertErrConst r * δ * (n : ℝ) ^ (2 * (r : ℝ) - invExponent p + 1 / 2) := by
  let Δ := truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ
  have hout : ∀ q ∉ Finset.Icc 0 n ×ˢ Finset.Icc 0 n, (flCoeff Δ q.1 q.2) ^ 2 = 0 := by
    rintro ⟨l, j⟩ hq; refine flCoeff_pert_diff_eq_zero_of_lt hr hγ n f fδ (l := l) (j := j) ?_
    by_cases hj : j ≤ n
    · have hdn := floor_div_underlineNat_le hγ n j
      have hln : n < l := by by_contra hle; exact hq (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.zero_le l, not_lt.mp hle⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩⟩)
      omega
    · have hd0 : ⌊(n : ℝ) / underlineNat j ^ γ⌋₊ = 0 := Nat.floor_eq_zero.mpr
        ((div_lt_one (underlineNat_rpow_pos j γ)).mpr ((show (n : ℝ) < underlineNat j by
          rw [underlineNat_eq_of_one_le (by omega)]; exact_mod_cast not_le.mp hj).trans_le
          (by simpa using Real.rpow_le_rpow_of_exponent_le (one_le_underlineNat j) hγ)))
      omega
  let θ := 2 * (r : ℝ) - invExponent p + 1 / 2
  have hsq : ‖Δ‖ ^ 2 ≤ (l2PertErrConst r * δ * (n : ℝ) ^ θ) ^ 2 := by
    rw [norm_sq_eq_tsum_flCoeff_sq, tsum_eq_sum hout, Finset.sum_product_right]
    refine (Finset.sum_le_sum fun j _ ↦ pert_slice_sum_sq_le hr hp hγ hpert hn j).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((sum_Icc_underlineNat_rpow_neg_le
      (by norm_num : (1 : ℝ) < 3) n).trans (by norm_num : 1 + (3 : ℝ) / (3 - 1) ≤ 2 ^ 3))
      (by positivity)).trans_eq ?_
    rw [l2PertErrConst_def, mul_pow, mul_pow, ← pow_mul, show (3 * r + 2) * 2 = (6 * r + 1) + 3 by
      omega, pow_add, sq ((n : ℝ) ^ θ), ← Real.rpow_add (Nat.cast_pos.mpr hn), two_mul]
    norm_num; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (mul_nonneg (l2PertErrConst_pos r).le
    (nonneg_of_isPerturbedCoeff hpert)) (Real.rpow_nonneg (Nat.cast_nonneg n) _))).2

/-- Existential form of `norm_truncationHC_L2_sub_le` with constant depending only on `r`. -/
theorem exists_norm_truncationHC_L2_sub_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ c > 0, ∀ ⦃p : ℝ≥0∞⦄, 1 ≤ p → ∀ ⦃γ : ℝ⦄, 1 ≤ γ → ∀ ⦃δ : ℝ⦄ ⦃f : L2Square⦄
      ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ → ∀ ⦃n : ℕ⦄, 1 ≤ n →
        ‖truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ‖ ≤
          c * δ * (n : ℝ) ^ (2 * (r : ℝ) - invExponent p + 1 / 2) :=
  ⟨l2PertErrConst r, l2PertErrConst_pos r,
    fun _ hp _ hγ _ _ _ hpert _ hn ↦ norm_truncationHC_L2_sub_le hr hp hγ hpert hn⟩

/-! ### 2. Optimal Discretization Parameter, Accuracy, and Sample Complexity -/

/-- Order-optimal discretization cutoff `⌈δ ^ (-1 / (μ₁ - invExponent p + 1 / s))⌉₊`. -/
@[expose] def optimalCutoff (μ₁ s : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℕ :=
  ⌈δ ^ (-1 / (μ₁ - invExponent p + 1 / s))⌉₊

/-- Definitional unfolding of `optimalCutoff`. -/
theorem optimalCutoff_def (μ₁ s : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    optimalCutoff μ₁ s p δ = ⌈δ ^ (-1 / (μ₁ - invExponent p + 1 / s))⌉₊ := rfl

/-- Lower scaling bound `δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ optimalCutoff μ₁ s p δ`. -/
theorem le_optimalCutoff (μ₁ s : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (optimalCutoff μ₁ s p δ : ℝ) := by
  rw [optimalCutoff_def]; exact Nat.le_ceil _

/-- Positivity `1 ≤ optimalCutoff μ₁ s p δ` whenever `0 < δ`. -/
theorem one_le_optimalCutoff {μ₁ s : ℝ} {p : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ optimalCutoff μ₁ s p δ := by
  rw [optimalCutoff_def]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hδ _)

/-- Lower bound `2 ≤ optimalCutoff μ₁ s p δ` for `0 < δ ≤ 1 / 2`. -/
theorem two_le_optimalCutoff_of_le_half {μ₁ s : ℝ} {p : ℝ≥0∞} {δ : ℝ}
    (hβ : 0 < μ₁ - invExponent p + 1 / s) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    2 ≤ optimalCutoff μ₁ s p δ := by
  exact_mod_cast (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 (hδ1.trans_lt (by norm_num))
    (div_neg_of_neg_of_pos neg_one_lt_zero hβ)).trans_le (le_optimalCutoff μ₁ s p δ)

/-- Upper bound `optimalCutoff μ₁ s p δ ≤ 2 * δ ^ (-1 / (μ₁ - invExponent p + 1 / s))`. -/
theorem optimalCutoff_le_two_mul {μ₁ s : ℝ} {p : ℝ≥0∞} {δ : ℝ}
    (hβ : 0 < μ₁ - invExponent p + 1 / s) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (optimalCutoff μ₁ s p δ : ℝ) ≤ 2 * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) := by
  have hx1 : 1 ≤ δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) := by
    rcases hδ1.eq_or_lt with rfl | hlt; · rw [Real.one_rpow]
    · exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 hlt
        (div_neg_of_neg_of_pos neg_one_lt_zero hβ)).le
  rw [optimalCutoff_def]; exact (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le.trans (by linarith)

private lemma total_l2_err_of_cutoff_bounds {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ c₁ c₂ : ℝ}
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hγ1 : 1 ≤ γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (htr_ex : ∃ c > 0, ∀ (f : L2Square), MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
        c * smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) :
    (∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      ∀ ⦃f : L2Square⦄, MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃fδ : ℕ × ℕ → ℝ⦄,
      IsPerturbedCoeff p δ f fδ → ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤
        C * (smoothnessNorm s μ₁ μ₂ f + 1) *
          δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s))) ∧
    (∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ ⦃fδ : ℕ × ℕ → ℝ⦄,
      IsPerturbedCoeff p δ f fδ → ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤
        C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s))) := by
  obtain ⟨C_tr, hC_tr, htr⟩ := htr_ex
  let α₁ := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2; let θ := 2 * (r : ℝ) - invExponent p + 1 / 2
  let β := μ₁ - invExponent p + 1 / s; let C := max (C_tr * c₁ ^ (-α₁)) (l2PertErrConst r * c₂ ^ θ)
  have hα₁ : 0 < α₁ := by dsimp [α₁]; linarith
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]; linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have hβ : 0 < β := by dsimp [α₁, θ, β] at *; linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hC_pos : 0 < C := lt_max_of_lt_left (mul_pos hC_tr (Real.rpow_pos_of_pos hc₁ _))
  have hspace : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / β) ≤ (n : ℝ) → (n : ℝ) ≤ c₂ * δ ^ (-1 / β) →
      ∀ ⦃f : L2Square⦄, MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃fδ : ℕ × ℕ → ℝ⦄,
      IsPerturbedCoeff p δ f fδ → ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤
        C * (smoothnessNorm s μ₁ μ₂ f + 1) * δ ^ (α₁ / β) := by
    intro δ hδ _ n hn hn_lo hn_hi f hf fδ hpert
    have hn_neg : (n : ℝ) ^ (-α₁) ≤ c₁ ^ (-α₁) * δ ^ (α₁ / β) :=
      (Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ (Real.rpow_pos_of_pos hδ _)) hn_lo
        (by linarith)).trans_eq (by
          rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
          congr 2; ring)
    have hn_pos : δ * (n : ℝ) ^ θ ≤ c₂ ^ θ * δ ^ (α₁ / β) := by
      calc δ * (n : ℝ) ^ θ ≤ δ * (c₂ * δ ^ (-1 / β)) ^ θ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_hi hθ_nn) hδ.le
        _ = c₂ ^ θ * (δ ^ (1 : ℝ) * δ ^ (-1 / β * θ)) := by
            rw [Real.mul_rpow hc₂_pos.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
              Real.rpow_one]; ring
        _ = c₂ ^ θ * δ ^ (α₁ / β) := by
            rw [← Real.rpow_add hδ, show 1 + -1 / β * θ = α₁ / β by
              field_simp [hβ.ne']; dsimp [α₁, θ, β]; ring]
    have h1 : ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
        C * smoothnessNorm s μ₁ μ₂ f * δ ^ (α₁ / β) := by
      refine (htr f hf hn).trans ?_
      rw [show -μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2 = -α₁ by ring]
      refine (mul_le_mul_of_nonneg_left hn_neg
        (mul_nonneg hC_tr.le (smoothnessNorm_nonneg s μ₁ μ₂ f))).trans ?_
      rw [show C_tr * smoothnessNorm s μ₁ μ₂ f * (c₁ ^ (-α₁) * δ ^ (α₁ / β)) =
        (C_tr * c₁ ^ (-α₁)) * (smoothnessNorm s μ₁ μ₂ f * δ ^ (α₁ / β)) by ring]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg
        (smoothnessNorm_nonneg s μ₁ μ₂ f) (Real.rpow_nonneg hδ.le _))).trans_eq (by ring)
    have h2 : ‖truncationHC_L2 r n γ (flCoeffSeq f) - truncationHC_L2 r n γ fδ‖ ≤
        C * δ ^ (α₁ / β) :=
      ((norm_truncationHC_L2_sub_le hr hp hγ1 hpert hn).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn_pos (l2PertErrConst_pos r).le)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)).trans_eq'
          (mul_assoc _ _ _))
    rw [sub_truncationHC_L2_eq_add r n γ (partialDerivL2 r f) (flCoeffSeq f) fδ]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨⟨C, hC_pos, hspace⟩, ⟨2 * C, by positivity, fun δ hδ0 hδ1 n hn hlo hhi f hf fδ hpt ↦ ?_⟩⟩
  rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, _⟩
  exact (hspace hδ0 hδ1 hn hlo hhi hf_mem hpt).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hδ0.le _))

private lemma le_optimalCutoff_of_le {μ₁ s : ℝ} {p : ℝ≥0∞} {δ : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hβ : 0 < μ₁ - invExponent p + 1 / s) (hδ0 : 0 < δ)
    (hδK : δ ≤ (K : ℝ) ^ (-(μ₁ - invExponent p + 1 / s))) :
    (K : ℝ) ≤ δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ∧ K ≤ optimalCutoff μ₁ s p δ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpow := (Real.rpow_le_rpow_of_nonpos hδ0 hδK
    (div_neg_of_neg_of_pos neg_one_lt_zero hβ).le).trans_eq' (by
      rw [← Real.rpow_mul hK_pos.le,
        show -(μ₁ - invExponent p + 1 / s) * (-1 / (μ₁ - invExponent p + 1 / s)) = 1 by
          field_simp [hβ.ne'], Real.rpow_one])
  exact ⟨hpow, by exact_mod_cast hpow.trans (le_optimalCutoff μ₁ s p δ)⟩

private lemma card_optimalCutoff_of_one_lt {r : ℕ} (hr : 1 ≤ r) {μ₁ s γ : ℝ} (hγ : 1 < γ)
    {p : ℝ≥0∞} (hβ : 0 < μ₁ - invExponent p + 1 / s) :
    ∃ c_low > 0, ∃ c_high > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ((hyperbolicCross r (optimalCutoff μ₁ s p δ) γ).card : ℝ) ≤
        c_high * δ ^ (-1 / (μ₁ - invExponent p + 1 / s))) ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := optimalCutoff μ₁ s p δ
        (n : ℝ) / 2 ≤ ((hyperbolicCross r n γ).card : ℝ) ∧
          ((hyperbolicCross r n γ).card : ℝ) ≤ (1 + γ / (γ - 1)) * (n : ℝ) ∧
          c_low * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤
            ((hyperbolicCross r n γ).card : ℝ)) := by
  have hr_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  refine ⟨1 / 2, by norm_num, 2 * (1 + γ / (γ - 1)), by positivity,
    min (1 / 2) (((2 * r : ℕ) : ℝ) ^ (-(μ₁ - invExponent p + 1 / s))),
    lt_min (by norm_num) (Real.rpow_pos_of_pos hr_pos _), (min_le_left _ _).trans_lt (by norm_num),
    fun δ hδ0 hδ1 ↦ (card_hyperbolicCross_le_of_one_lt hr hγ _).trans
      ((mul_le_mul_of_nonneg_left (optimalCutoff_le_two_mul hβ hδ0 hδ1.le)
        (by positivity)).trans_eq (by ring)), fun δ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨_, hn2r⟩ := le_optimalCutoff_of_le (by omega : 1 ≤ 2 * r) hβ hδ0
    (hδ_le.trans (min_le_right _ _))
  have hlo := le_card_hyperbolicCross γ hn2r
  exact ⟨hlo, card_hyperbolicCross_le_of_one_lt hr hγ _,
    (by linarith [le_optimalCutoff μ₁ s p δ] :
      (1 / 2 : ℝ) * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤
        (optimalCutoff μ₁ s p δ : ℝ) / 2).trans hlo⟩

private lemma card_optimalCutoff_one {r : ℕ} (hr : 1 ≤ r) {μ₁ s : ℝ} {p : ℝ≥0∞}
    (hβ : 0 < μ₁ - invExponent p + 1 / s) :
    ∃ c_low > 0, ∃ c_high > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := optimalCutoff μ₁ s p δ
        let card := ((hyperbolicCross r n 1).card : ℝ)
        let X := δ ^ (-1 / (μ₁ - invExponent p + 1 / s))
        (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ card ∧ card ≤ 4 * (n : ℝ) * Real.log (n : ℝ) ∧
          c_low * X * Real.log (1 / δ) ≤ card ∧ card ≤ c_high * X * Real.log (1 / δ) := by
  let β := μ₁ - invExponent p + 1 / s
  have h4r : (4 : ℝ) ≤ ((4 * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ 4 * r ^ 2)
  refine ⟨1 / (4 * β), by positivity, 16 / β, by positivity,
    min (1 / 2) (((4 * r ^ 2 : ℕ) : ℝ) ^ (-β)),
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _),
    (min_le_left _ _).trans_lt (by norm_num), fun δ hδ0 hδ_le ↦ ?_⟩
  let n := optimalCutoff μ₁ s p δ; let x := δ ^ (-1 / β)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hδ0 _
  have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_left _ _)
  obtain ⟨h4r_x, hn4r⟩ := le_optimalCutoff_of_le (by nlinarith : 1 ≤ 4 * r ^ 2) hβ hδ0
    (hδ_le.trans (min_le_right _ _))
  have hxn : x ≤ (n : ℝ) := le_optimalCutoff μ₁ s p δ
  have hnx : (n : ℝ) ≤ 2 * x := optimalCutoff_le_two_mul hβ hδ0 (hδ_half.trans (by norm_num))
  have hn2 : 2 ≤ n := by have := Nat.one_le_pow 2 r hr; omega
  have hlog_x : Real.log x = (1 / β) * Real.log (1 / δ) := by
    dsimp [x]; rw [Real.log_rpow hδ0, one_div δ, Real.log_inv]; ring
  have hlog_nn : 0 ≤ (1 / β) * Real.log (1 / δ) := mul_nonneg (one_div_nonneg.mpr hβ.le)
    (Real.log_nonneg ((one_le_div hδ0).mpr (hδ_half.trans (by norm_num))))
  have hll : (1 / β) * Real.log (1 / δ) ≤ Real.log (n : ℝ) := hlog_x ▸ Real.log_le_log hx_pos hxn
  have hlh : Real.log (n : ℝ) ≤ (2 / β) * Real.log (1 / δ) := by
    have h := Real.log_le_log (hx_pos.trans_le hxn) (by nlinarith : (n : ℝ) ≤ x ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat, hlog_x] at h; exact h.trans_eq (by ring)
  have hcard_lo_n := quarter_mul_log_le_card_hyperbolicCross_one hr hn4r
  have hcard_hi_n := card_hyperbolicCross_one_le hr hn2
  refine ⟨hcard_lo_n, hcard_hi_n, ?_, hcard_hi_n.trans ((mul_le_mul
    (by linarith : 4 * (n : ℝ) ≤ 8 * x) hlh (hlog_nn.trans hll) (by positivity)).trans_eq
    (by ring))⟩
  rw [show (1 / (4 * β)) * x * Real.log (1 / δ) =
    ((1 / 4 : ℝ) * x) * ((1 / β) * Real.log (1 / δ)) by rw [one_div (4 * β), mul_inv]; ring]
  exact (mul_le_mul (by linarith) hll hlog_nn (by positivity)).trans hcard_lo_n

private lemma optimalCutoff_err_of_htr {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hγ1 : 1 ≤ γ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (htr_ex : ∃ c > 0, ∀ (f : L2Square), MemSmoothnessClass s μ₁ μ₂ f → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ‖partialDerivL2 r f - truncationHC_L2 r n γ (flCoeffSeq f)‖ ≤
        c * smoothnessNorm s μ₁ μ₂ f * (n : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
      ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
      ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
        ‖partialDerivL2 r f - truncationHC_L2 r (optimalCutoff μ₁ s p δ) γ fδ‖ ≤
          C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨C, hC, herr⟩ := (total_l2_err_of_cutoff_bounds hr hμ₁ hγ1 hp zero_lt_one
    (by norm_num : (1 : ℝ) ≤ 2) htr_ex).2
  exact ⟨C, hC, fun δ hδ0 hδ1 _ hf _ hpt ↦ herr hδ0 hδ1 (one_le_optimalCutoff hδ0)
    (by simpa only [one_mul] using le_optimalCutoff μ₁ s p δ)
    (optimalCutoff_le_two_mul hβ hδ0 hδ1.le) hf hpt⟩

/-- Space-wide total `L²(Q)` error bound (`2 ≤ s`). -/
theorem norm_partialDerivL2_sub_truncationHC_pert_le_space_of_two_le {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      ∀ ⦃f : L2Square⦄, MemSmoothnessClass s μ₁ μ₂ f →
      ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
        ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤ C * (smoothnessNorm s μ₁ μ₂ f + 1) *
          δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) :=
  (total_l2_err_of_cutoff_bounds hr hμ₁ hγ1 hp hc₁ hc₂
    (norm_partialDerivL2_sub_truncationHC_le_of_two_le hr hs hμ₁ hμ₂ hγ1 hγ2)).1

/-- Unit-ball total `L²(Q)` error bound (`2 ≤ s`). -/
theorem norm_partialDerivL2_sub_truncationHC_pert_le_of_two_le {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
      ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
        ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤
          C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) :=
  (total_l2_err_of_cutoff_bounds hr hμ₁ hγ1 hp hc₁ hc₂
    (norm_partialDerivL2_sub_truncationHC_le_of_two_le hr hs hμ₁ hμ₂ hγ1 hγ2)).2

/-- Order-optimal `L²(Q)` accuracy and sample complexity at `optimalCutoff` (`2 ≤ s`, `1 < γ`). -/
theorem exists_optimalCutoff_l2_of_two_le_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂)
    (hγ1 : 1 < γ) (hγ2 : γ < (μ₂ + 1 / s - 1 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ c_low > 0, ∃ c_high > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ((hyperbolicCross r (optimalCutoff μ₁ s p δ) γ).card : ℝ) ≤
        c_high * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ∧
        ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
        ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
          ‖partialDerivL2 r f - truncationHC_L2 r (optimalCutoff μ₁ s p δ) γ fδ‖ ≤
            C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s))) ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := optimalCutoff μ₁ s p δ
        (n : ℝ) / 2 ≤ ((hyperbolicCross r n γ).card : ℝ) ∧
          ((hyperbolicCross r n γ).card : ℝ) ≤ (1 + γ / (γ - 1)) * (n : ℝ) ∧
          c_low * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤
            ((hyperbolicCross r n γ).card : ℝ)) := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨C, hC, herr⟩ := optimalCutoff_err_of_htr hr hμ₁ hγ1.le hp
    (norm_partialDerivL2_sub_truncationHC_le_of_two_le hr hs hμ₁ hμ₂ hγ1.le hγ2)
  obtain ⟨cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, hhi, hlo⟩ := card_optimalCutoff_of_one_lt hr hγ1 hβ
  exact ⟨C, hC, cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, fun δ hδ0 hδ1 ↦
    ⟨hhi hδ0 hδ1, fun _ hf _ hpt ↦ herr hδ0 hδ1 hf hpt⟩, hlo⟩

/-- `L²(Q)` accuracy and `n * log n` sample complexity at `optimalCutoff` (`2 ≤ s`, `γ = 1`). -/
theorem exists_optimalCutoff_l2_of_two_le_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ}
    (hs : 2 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) (hμ₂ : μ₁ - 2 * (r : ℝ) < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ c_low > 0, ∃ c_high > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := optimalCutoff μ₁ s p δ
        (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCross r n 1).card : ℝ) ∧
          ((hyperbolicCross r n 1).card : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) ∧
          c_low * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * Real.log (1 / δ) ≤
            ((hyperbolicCross r n 1).card : ℝ) ∧
          ((hyperbolicCross r n 1).card : ℝ) ≤
            c_high * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * Real.log (1 / δ) ∧
          ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
          ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
            ‖partialDerivL2 r f - truncationHC_L2 r n 1 fδ‖ ≤
              C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨C, hC, herr⟩ := optimalCutoff_err_of_htr hr hμ₁ le_rfl hp
    (norm_partialDerivL2_sub_truncationHC_le_of_two_le hr hs hμ₁ hμ₂ le_rfl
      ((one_lt_div (by linarith)).mpr (by linarith)))
  obtain ⟨cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, hcard⟩ := card_optimalCutoff_one hr hβ
  refine ⟨C, hC, cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, fun δ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨hn_lo, hn_hi, hlo, hhi⟩ := hcard hδ0 hδ_le
  exact ⟨hn_lo, hn_hi, hlo, hhi, fun _ hf _ hpt ↦ herr hδ0 (hδ_le.trans_lt hδ₀1) hf hpt⟩

/-- Space-wide total `L²(Q)` error bound (`1 ≤ s < 2`). -/
theorem norm_partialDerivL2_sub_truncationHC_pert_le_space_of_lt_two {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      ∀ ⦃f : L2Square⦄, MemSmoothnessClass s μ₁ μ₂ f →
      ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
        ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤ C * (smoothnessNorm s μ₁ μ₂ f + 1) *
          δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) :=
  (total_l2_err_of_cutoff_bounds hr hμ₁ hγ1 hp hc₁ hc₂
    (norm_partialDerivL2_sub_truncationHC_le_of_lt_two hr hs1 hs2 hμ₁ hμ₂ hγ1 hγ2)).1

/-- Unit-ball total `L²(Q)` error bound (`1 ≤ s < 2`). -/
theorem norm_partialDerivL2_sub_truncationHC_pert_le_of_lt_two {r : ℕ} (hr : 1 ≤ r)
    {s μ₁ μ₂ γ : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (n : ℝ) →
      (n : ℝ) ≤ c₂ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) →
      ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
      ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
        ‖partialDerivL2 r f - truncationHC_L2 r n γ fδ‖ ≤
          C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) :=
  (total_l2_err_of_cutoff_bounds hr hμ₁ hγ1 hp hc₁ hc₂
    (norm_partialDerivL2_sub_truncationHC_le_of_lt_two hr hs1 hs2 hμ₁ hμ₂ hγ1 hγ2)).2

/-- Order-optimal `L²(Q)` accuracy and sample complexity at `optimalCutoff`
(`1 ≤ s < 2`, `1 < γ`). -/
theorem exists_optimalCutoff_l2_of_lt_two_one_lt {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ γ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) (hγ1 : 1 < γ)
    (hγ2 : γ ≤ μ₂ / (μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ c_low > 0, ∃ c_high > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ((hyperbolicCross r (optimalCutoff μ₁ s p δ) γ).card : ℝ) ≤
        c_high * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ∧
        ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
        ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
          ‖partialDerivL2 r f - truncationHC_L2 r (optimalCutoff μ₁ s p δ) γ fδ‖ ≤
            C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s))) ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := optimalCutoff μ₁ s p δ
        (n : ℝ) / 2 ≤ ((hyperbolicCross r n γ).card : ℝ) ∧
          ((hyperbolicCross r n γ).card : ℝ) ≤ (1 + γ / (γ - 1)) * (n : ℝ) ∧
          c_low * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤
            ((hyperbolicCross r n γ).card : ℝ)) := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨C, hC, herr⟩ := optimalCutoff_err_of_htr hr hμ₁ hγ1.le hp
    (norm_partialDerivL2_sub_truncationHC_le_of_lt_two hr hs1 hs2 hμ₁ hμ₂ hγ1.le hγ2)
  obtain ⟨cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, hhi, hlo⟩ := card_optimalCutoff_of_one_lt hr hγ1 hβ
  exact ⟨C, hC, cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, fun δ hδ0 hδ1 ↦
    ⟨hhi hδ0 hδ1, fun _ hf _ hpt ↦ herr hδ0 hδ1 hf hpt⟩, hlo⟩

/-- `L²(Q)` accuracy and `n * log n` sample complexity at `optimalCutoff`
(`1 ≤ s < 2`, `γ = 1`). -/
theorem exists_optimalCutoff_l2_of_lt_two_eq_one {r : ℕ} (hr : 1 ≤ r) {s μ₁ μ₂ : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    (hμ₂ : μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2 ≤ μ₂) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ c_low > 0, ∃ c_high > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        let n := optimalCutoff μ₁ s p δ
        (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCross r n 1).card : ℝ) ∧
          ((hyperbolicCross r n 1).card : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) ∧
          c_low * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * Real.log (1 / δ) ≤
            ((hyperbolicCross r n 1).card : ℝ) ∧
          ((hyperbolicCross r n 1).card : ℝ) ≤
            c_high * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) * Real.log (1 / δ) ∧
          ∀ ⦃f : L2Square⦄, InSmoothnessUnitBall s μ₁ μ₂ f →
          ∀ ⦃fδ : ℕ × ℕ → ℝ⦄, IsPerturbedCoeff p δ f fδ →
            ‖partialDerivL2 r f - truncationHC_L2 r n 1 fδ‖ ≤
              C * δ ^ ((μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ₁ - invExponent p + 1 / s)) := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨C, hC, herr⟩ := optimalCutoff_err_of_htr hr hμ₁ le_rfl hp
    (norm_partialDerivL2_sub_truncationHC_le_of_lt_two hr hs1 hs2 hμ₁ hμ₂ le_rfl
      ((one_le_div (by linarith)).mpr hμ₂))
  obtain ⟨cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, hcard⟩ := card_optimalCutoff_one hr hβ
  refine ⟨C, hC, cl, hcl, ch, hch, δ₀, hδ₀, hδ₀1, fun δ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨hn_lo, hn_hi, hlo, hhi⟩ := hcard hδ0 hδ_le
  exact ⟨hn_lo, hn_hi, hlo, hhi, fun _ hf _ hpt ↦ herr hδ0 (hδ_le.trans_lt hδ₀1) hf hpt⟩

/-- Specialization of the combined `L²(Q)` hyperbolic cross recovery bound to `r = 1`, `s = 2`,
and `p = 2` yielding accuracy `O(δ ^ ((μ₁ - 2) / μ₁))`. -/
theorem norm_partialDerivL2_one_sub_truncationHC_pert_le_l2_case
    {μ₁ μ₂ γ c₁ c₂ : ℝ} (hμ₁ : 2 < μ₁) (hμ₂ : μ₁ - 2 < μ₂)
    (hγ1 : 1 ≤ γ) (hγ2 : γ < μ₂ / (μ₁ - 2)) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      c₁ * δ ^ (-1 / μ₁) ≤ (n : ℝ) → (n : ℝ) ≤ c₂ * δ ^ (-1 / μ₁) →
      ∀ (f : L2Square), InSmoothnessUnitBall 2 μ₁ μ₂ f →
      ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedCoeff 2 δ f fδ →
        ‖partialDerivL2 1 f - truncationHC_L2 1 n γ fδ‖ ≤ C * δ ^ ((μ₁ - 2) / μ₁) := by
  have hinv2 : invExponent (2 : ℝ≥0∞) = 1 / 2 := by
    rw [invExponent_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]; norm_num
  have hγ2' : γ < (μ₂ + 1 / (2 : ℝ) - 1 / 2) /
      (μ₁ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 1 / 2) := by
    rwa [show μ₂ + 1 / (2 : ℝ) - 1 / 2 = μ₂ by ring,
      show μ₁ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 1 / 2 = μ₁ - 2 by push_cast; ring]
  obtain ⟨C, hC, hpt⟩ := norm_partialDerivL2_sub_truncationHC_pert_le_of_two_le
    (r := 1) le_rfl (s := 2) le_rfl (by push_cast; linarith) (by push_cast; linarith)
    hγ1 hγ2' (p := 2) (by norm_num) hc₁ hc₂
  have hθ : μ₁ - invExponent (2 : ℝ≥0∞) + 1 / (2 : ℝ) = μ₁ := by rw [hinv2]; ring
  have hexp : (μ₁ - 2 * ((1 : ℕ) : ℝ) + 1 / (2 : ℝ) - 1 / 2) /
      (μ₁ - invExponent (2 : ℝ≥0∞) + 1 / (2 : ℝ)) = (μ₁ - 2) / μ₁ := by
    rw [hθ]; push_cast; congr 1; ring
  exact ⟨C, hC, fun δ hδ0 hδ1 n hn hlo hhi f hf fδ hpert ↦
    hexp ▸ hpt hδ0 hδ1 hn (by rwa [hθ]) (by rwa [hθ]) hf hpert⟩

/-- Non-vacuity witness in `L^{(4,4)}_{2,2}(Q)` with `partialDerivL2 1 f ≠ 0` and
`O(δ^{1/2})` error. -/
theorem exists_nontrivial_l2_recovery_witness :
    ∃ f : L2Square, InSmoothnessUnitBall 2 4 4 f ∧ partialDerivL2 1 f ≠ 0 ∧
      ∃ C > 0, ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
        ∃ fδ : ℕ × ℕ → ℝ, fδ ≠ flCoeffSeq f ∧ IsPerturbedCoeff 2 δ f fδ ∧
          ‖partialDerivL2 1 f - truncationHC_L2 1 (optimalCutoff 4 2 2 δ) (3 / 2) fδ‖ ≤
            C * δ ^ ((1 : ℝ) / 2) := by
  let S : Finset (ℕ × ℕ) := {(1, 1)}; let f : L2Square := ∑ q ∈ S, (1 : ℝ) • legendreSquareBasis q
  have hf_mem := memSmoothnessClass_sum_legendreBasis (s := 2) (μ₁ := 4) (μ₂ := 4) zero_lt_two S
    fun _ ↦ 1
  have hf_ball : InSmoothnessUnitBall 2 4 4 f := (inSmoothnessUnitBall_iff 2 4 4 f).mpr
    ⟨hf_mem, by rw [smoothnessNorm_sum_legendreBasis zero_lt_two S]; simp [S]⟩
  have hderiv_ne : partialDerivL2 1 f ≠ 0 := by
    have h1 := hasPartialDerivL2_partialDerivL2_of_two_le (r := 1) le_rfl (s := 2) (μ₁ := 4)
      (μ₂ := 4) le_rfl (by norm_num) (by norm_num) hf_mem
    have h2 : HasPartialDerivL2 1 f (legendreDerivTensorL2 1 1 1) := by
      simpa [f, S] using hasPartialDerivL2_sum_legendreBasis 1 S fun _ ↦ (1 : ℝ)
    rw [h1.unique h2]; intro h0; have hfl := congrArg (fun u ↦ flCoeff u 0 1) h0
    rw [flCoeff_legendreDerivTensorL2 le_rfl 1 1 0 1, ite_eq_left rfl, mullerCoeff_one,
      ite_eq_left ⟨zero_lt_one, odd_one⟩, flCoeff_zero] at hfl
    exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ 1 * Real.sqrt ((1 : ℕ) + 1 / 2) *
      Real.sqrt ((0 : ℕ) + 1 / 2) * 1).ne' hfl
  obtain ⟨C, hC, _, _, _, _, _, _, _, hrec, _⟩ := exists_optimalCutoff_l2_of_two_le_one_lt
    (r := 1) le_rfl (s := 2) (μ₁ := 4) (μ₂ := 4) (γ := 3 / 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (p := 2) (by norm_num)
  refine ⟨f, hf_ball, hderiv_ne, C, hC, fun δ hδ0 hδ1 ↦ ?_⟩
  let fδ : ℕ × ℕ → ℝ := fun q ↦ flCoeff f q.1 q.2 - if q ∈ S then δ else 0
  have hpert : IsPerturbedCoeff 2 δ f fδ := isPerturbedCoeff_of_indicator_finset (by norm_num)
    (Finset.singleton_nonempty (1, 1)) hδ0.le (fun k j ↦ by dsimp [fδ]; ring) (by simp)
  have herr := (hrec hδ0 hδ1).2 hf_ball hpert
  rw [show ((4 : ℝ) - 2 * ((1 : ℕ) : ℝ) + 1 / 2 - 1 / 2) /
      (4 - invExponent (2 : ℝ≥0∞) + 1 / 2) = 1 / 2 by
    rw [invExponent_of_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]; norm_num] at herr
  exact ⟨fδ, fun heq ↦ hδ0.ne' (by simpa [fδ, S] using congrFun heq (1, 1)), hpert, herr⟩

end Papers.arxiv_2309_05425
