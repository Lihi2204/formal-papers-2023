module

public import Papers.arxiv_2309_05425.LegendreBasis
public import Papers.arxiv_2309_05425.MullerFormula
public import Papers.arxiv_2309_05425.HyperbolicCross

/-!
# Partial Derivative Series, Galerkin Information, and Hyperbolic Cross Truncation Operators

Constructs the continuous and `L²(Q)` Legendre derivative basis tensors, proves their iterated
Müller expansions, `j`-orthogonality, and sharp `C(Q)` and `L²(Q)` norm bounds, defines the
bivariate `(r, 0)` and `(0, r)` partial derivative series in `L²(Q)` and `C(Q)` with exact
polynomial agreement against `iteratedDeriv`, and develops the Galerkin information map and
hyperbolic cross spectral truncation operators.

## Main declarations

* **Legendre derivative basis tensors**: `legendreDerivTensorC`, `legendreDerivTensorC_def`,
  `legendreDerivTensorC_apply`, `legendreDerivTensorC_zero`, `legendreDerivTensorC_eq_zero_of_lt`,
  `legendreDerivTensorC_eq_mullerSum`, `norm_legendreTensorC_le`, `norm_legendreDerivTensorC_le`,
  `legendreDerivTensorL2`, `legendreDerivTensorL2_def`, `legendreDerivTensorL2_zero`,
  `legendreDerivTensorL2_eq_zero_of_lt`, `legendreDerivTensorL2_eq_mullerSum`,
  `flCoeff_legendreDerivTensorL2`, `inner_legendreDerivTensorL2_eq_zero_of_ne`,
  `norm_legendreDerivTensorL2_le`, `legendreDerivTensorYC`, `legendreDerivTensorYC_def`,
  `legendreDerivTensorYC_apply`, `legendreDerivTensorYL2`, `legendreDerivTensorYL2_def`,
  `toL2SquareCLM_legendreDerivTensorYC`.
* **Partial derivative series `f^{(r,0)}` and `f^{(0,r)}`**: `hasSum_flCoeff`, `flCoeff_tsum`,
  `swapL2Square_swapL2Square`, `swapContinuousSquare_swapContinuousSquare`, `partialDerivRowL2`,
  `partialDerivRowL2_def`, `summable_partialDerivRowTermL2`, `flCoeff_partialDerivRowL2`,
  `flCoeff_partialDerivRowL2_ite`, `HasPartialDerivL2`, `hasPartialDerivL2_def`,
  `HasPartialDerivL2.unique`, `partialDerivL2`, `partialDerivL2_def`,
  `hasPartialDerivL2_of_summable`, `partialDerivTermC`, `partialDerivTermC_def`,
  `partialDerivTermC_apply`, `HasPartialDerivC`, `hasPartialDerivC_def`, `HasPartialDerivC.unique`,
  `partialDerivC`, `partialDerivC_def`, `hasPartialDerivC_of_summable_norm`,
  `HasPartialDerivC.hasPartialDerivL2`, `hasPartialDerivC_sum_legendreTensorC`,
  `hasPartialDerivL2_sum_legendreBasis`, `partialDerivC_sum_eq_iteratedDeriv`, `partialDerivRowYL2`,
  `partialDerivRowYL2_def`, `partialDerivRowYL2_eq_swap`, `HasPartialDerivYL2`,
  `hasPartialDerivYL2_def`, `HasPartialDerivYL2.unique`, `partialDerivYL2`, `partialDerivYL2_def`,
  `hasPartialDerivYL2_iff_swap`, `partialDerivTermYC`, `partialDerivTermYC_def`,
  `partialDerivTermYC_apply`, `HasPartialDerivYC`, `hasPartialDerivYC_def`,
  `HasPartialDerivYC.unique`, `partialDerivYC`, `partialDerivYC_def`,
  `hasPartialDerivYC_iff_swap`.
* **Galerkin information and truncation operators**: `galerkinInfo`, `galerkinInfo_def`,
  `galerkinInfo_apply`, `truncationAlgoL2`, `truncationAlgoL2_def`, `truncationAlgoC`,
  `truncationAlgoC_def`, `truncationOpL2`, `truncationOpL2_def`, `truncationOpL2_eq_algo`,
  `truncationOpC`, `truncationOpC_def`, `truncationOpC_eq_algo`, `toL2SquareCLM_truncationOpC`,
  `truncationHC_L2`, `truncationHC_L2_def`, `truncationHC_L2_sub`, `truncationHC_C`,
  `truncationHC_C_def`, `toL2SquareCLM_truncationHC_C`, `truncationHC_C_sub`,
  `truncationHC_C_eq_sum_fst`, `truncationHC_L2_eq_sum_fst`, `truncationHC_C_eq_sum_snd`,
  `truncationHC_L2_eq_sum_snd`, `sub_truncationHC_L2_eq_add`, `sub_truncationHC_C_eq_add`,
  `truncationAlgoYL2`, `truncationAlgoYL2_def`, `truncationAlgoYC`, `truncationAlgoYC_def`,
  `truncationOpYL2`, `truncationOpYL2_def`, `truncationOpYL2_eq_algo`, `truncationOpYC`,
  `truncationOpYC_def`, `truncationOpYC_eq_algo`, `toL2SquareCLM_truncationOpYC`,
  `truncationHCY_L2`, `truncationHCY_L2_def`, `truncationHCY_C`, `truncationHCY_C_def`,
  `truncationHCY_L2_eq_swap`, `truncationHCY_C_eq_swap`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 2 (`\label{r_deriv}`, L285–330): derivative series `f^{(r,0)}` and Galerkin map `G`.
  - Section 3 (`\label{ModVer}`, L363–396): truncation operators
    `\mathcal{D}_\Omega^{(r,0)}`, `\mathcal{D}_{n,\gamma}^{(r,0)}`, and error decomposition.
  - Section 5 (`\label{D_n_f_delta_(0,r)}`, L1362–1384): `(0, r)` series `f^{(0,r)}` and
    reflected hyperbolic cross truncation `\mathcal{D}_{n,\gamma}^{(0,r)}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Nat Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2309_05425

/-! ### 1. Continuous and `L²(Q)` Legendre derivative basis tensors -/

/-- Continuous `(r, 0)`-derivative tensor `(t, τ) ↦ \varphi_k^{(r)}(t)\,\varphi_j(\tau)`. -/
def legendreDerivTensorC (r k j : ℕ) : ContinuousSquare :=
  ⟨fun p ↦ legendreONDeriv r k p.1.1 * legendreON j p.1.2,
    (continuous_legendreONDeriv r k).comp (continuous_fst.comp continuous_subtype_val) |>.mul
      ((continuous_legendreON j).comp (continuous_snd.comp continuous_subtype_val))⟩
lemma legendreDerivTensorC_def (r k j : ℕ) :
    legendreDerivTensorC r k j =
      ⟨fun p ↦ legendreONDeriv r k p.1.1 * legendreON j p.1.2,
        (continuous_legendreONDeriv r k).comp (continuous_fst.comp continuous_subtype_val) |>.mul
          ((continuous_legendreON j).comp (continuous_snd.comp continuous_subtype_val))⟩ := rfl

@[simp] theorem legendreDerivTensorC_apply (r k j : ℕ) (p : unitSquare) :
    legendreDerivTensorC r k j p = legendreONDeriv r k p.1.1 * legendreON j p.1.2 := rfl

@[simp] theorem legendreDerivTensorC_zero (k j : ℕ) :
    legendreDerivTensorC 0 k j = legendreTensorC k j := by
  ext p; rw [legendreDerivTensorC_apply, legendreONDeriv_zero, legendreTensorC_apply]

/-- Vanishing of `legendreDerivTensorC r k j` when `k < r`. -/
theorem legendreDerivTensorC_eq_zero_of_lt {r k : ℕ} (hk : k < r) (j : ℕ) :
    legendreDerivTensorC r k j = 0 := by
  ext p; rw [legendreDerivTensorC_apply, legendreONDeriv_eq_zero_of_lt hk, zero_mul,
    ContinuousMap.zero_apply]

/-- Iterated Müller expansion of `legendreDerivTensorC r k j` in `ContinuousSquare` (`1 ≤ r`). -/
theorem legendreDerivTensorC_eq_mullerSum {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    legendreDerivTensorC r k j = ∑ l ∈ Finset.Icc 0 (k - r),
      ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l) • legendreTensorC l j := by
  ext p; rw [legendreDerivTensorC_apply, legendreONDeriv_eq_mullerSum hr k p.1.1,
    ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousMap.smul_apply, legendreTensorC_apply, smul_eq_mul]; ring

private lemma sqrt_add_half_le_sqrt_two_mul_underlineNat (j : ℕ) :
    Real.sqrt ((j : ℝ) + 1 / 2) ≤ Real.sqrt 2 * underlineNat j ^ (1 / 2 : ℝ) :=
  (Real.sqrt_le_sqrt (add_half_le_two_mul_underlineNat j)).trans_eq
    (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (underlineNat j)])

/-- Uniform norm bound `‖legendreTensorC k j‖ ≤ \sqrt{2}\,\sqrt{k + 1/2}\,\underline{j}^{1/2}`. -/
theorem norm_legendreTensorC_le (k j : ℕ) :
    ‖legendreTensorC k j‖ ≤
      Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1 / 2) * underlineNat j ^ (1 / 2 : ℝ) := by
  have hnn := underlineNat_rpow_nonneg j (1 / 2 : ℝ)
  rw [ContinuousMap.norm_le _ (by positivity)]; intro p
  rw [legendreTensorC_apply, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_legendreON_le k p.2.1)
    ((abs_legendreON_le j p.2.2).trans (sqrt_add_half_le_sqrt_two_mul_underlineNat j))
    (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Uniform norm bound `‖legendreDerivTensorC r k j‖ ≤ 2 * k^{2r + 1/2} * \underline{j}^{1/2}`
(`1 ≤ r`). -/
theorem norm_legendreDerivTensorC_le {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    ‖legendreDerivTensorC r k j‖ ≤
      2 * (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * underlineNat j ^ (1 / 2 : ℝ) := by
  have hnn := underlineNat_rpow_nonneg j (1 / 2 : ℝ)
  rw [ContinuousMap.norm_le _ (by positivity)]; intro p
  rw [legendreDerivTensorC_apply, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (abs_legendreONDeriv_le_sqrt_two_mul_pow hr k p.2.1)
    ((abs_legendreON_le j p.2.2).trans (sqrt_add_half_le_sqrt_two_mul_underlineNat j))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (Real.sqrt 2 * (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2)) *
      (Real.sqrt 2 * underlineNat j ^ (1 / 2 : ℝ)) =
      (Real.sqrt 2 * Real.sqrt 2) * (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) *
        underlineNat j ^ (1 / 2 : ℝ) by ring, Real.mul_self_sqrt (by norm_num)]

/-- `L²(Q)` `(r, 0)`-derivative basis tensor `\varphi_k^{(r)}(t)\,\varphi_j(\tau)`. -/
def legendreDerivTensorL2 (r k j : ℕ) : L2Square := toL2SquareCLM (legendreDerivTensorC r k j)
lemma legendreDerivTensorL2_def (r k j : ℕ) :
    legendreDerivTensorL2 r k j = toL2SquareCLM (legendreDerivTensorC r k j) := rfl

@[simp] theorem legendreDerivTensorL2_zero (k j : ℕ) :
    legendreDerivTensorL2 0 k j = legendreSquareBasis (k, j) := by
  rw [legendreDerivTensorL2_def, legendreDerivTensorC_zero, toL2SquareCLM_legendreTensorC]

/-- Vanishing of `legendreDerivTensorL2 r k j` when `k < r`. -/
theorem legendreDerivTensorL2_eq_zero_of_lt {r k : ℕ} (hk : k < r) (j : ℕ) :
    legendreDerivTensorL2 r k j = 0 := by
  rw [legendreDerivTensorL2_def, legendreDerivTensorC_eq_zero_of_lt hk, map_zero]

/-- Iterated Müller expansion of `legendreDerivTensorL2 r k j` in `legendreSquareBasis`
(`1 ≤ r`). -/
theorem legendreDerivTensorL2_eq_mullerSum {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    legendreDerivTensorL2 r k j = ∑ l ∈ Finset.Icc 0 (k - r),
      ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l) • legendreSquareBasis (l, j) := by
  rw [legendreDerivTensorL2_def, legendreDerivTensorC_eq_mullerSum hr, map_sum]
  simp_rw [map_smul, toL2SquareCLM_legendreTensorC]

private lemma flCoeff_sum {ι : Type*} (s : Finset ι) (u : ι → L2Square) (l m : ℕ) :
    flCoeff (∑ i ∈ s, u i) l m = ∑ i ∈ s, flCoeff (u i) l m := by
  rw [flCoeff_eq_inner, inner_sum]; simp_rw [← flCoeff_eq_inner]

/-- Exact Fourier-Legendre coefficients of `legendreDerivTensorL2 r k j` (`1 ≤ r`). -/
theorem flCoeff_legendreDerivTensorL2 {r : ℕ} (hr : 1 ≤ r) (k j l m : ℕ) :
    flCoeff (legendreDerivTensorL2 r k j) l m =
      if m = j then
        (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l
      else 0 := by
  by_cases hkr : k < r
  · rw [legendreDerivTensorL2_eq_zero_of_lt hkr, flCoeff_zero,
      mullerCoeff_eq_zero_of_gt hr (by omega), mul_zero, ite_self]
  · rw [legendreDerivTensorL2_eq_mullerSum hr, flCoeff_sum]; simp_rw [flCoeff_smul, flCoeff_basis]
    split_ifs with hmj
    · subst hmj; by_cases hl : l ≤ k - r
      · rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [Prod.mk.injEq, hl'.symm])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le l, hl⟩) hnot)]; simp
      · rw [mullerCoeff_eq_zero_of_gt hr (by omega), mul_zero]
        exact Finset.sum_eq_zero fun l' hl' ↦ by
          have := (Finset.mem_Icc.mp hl').2; simp [Prod.mk.injEq, show l ≠ l' by omega]
    · exact Finset.sum_eq_zero fun l' _ ↦ by simp [Prod.mk.injEq, hmj]

/-- `L²(Q)` orthogonality of `legendreDerivTensorL2 r k₁ j₁` and `legendreDerivTensorL2 r k₂ j₂`
for `j₁ ≠ j₂`. -/
theorem inner_legendreDerivTensorL2_eq_zero_of_ne (r k₁ k₂ : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    inner ℝ (legendreDerivTensorL2 r k₁ j₁) (legendreDerivTensorL2 r k₂ j₂) = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [legendreDerivTensorL2_zero, legendreDerivTensorL2_zero,
      orthonormal_iff_ite.mp legendreSquareBasis.orthonormal]; simp [Prod.mk.injEq, hj]
  · rw [legendreDerivTensorL2_eq_mullerSum hr, legendreDerivTensorL2_eq_mullerSum hr, sum_inner]
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_; rw [inner_smul_left, inner_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l₂ _ ↦ ?_)
    rw [inner_smul_right, orthonormal_iff_ite.mp legendreSquareBasis.orthonormal]
    simp [Prod.mk.injEq, hj]

/-- Sharp `L²(Q)` norm bound `‖legendreDerivTensorL2 r k j‖ ≤ 2^{r + 1} * k^{2r - 1/2}`
(`1 ≤ r`). -/
theorem norm_legendreDerivTensorL2_le {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    ‖legendreDerivTensorL2 r k j‖ ≤ (2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2) := by
  by_cases hkr : k < r
  · rw [legendreDerivTensorL2_eq_zero_of_lt hkr, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · have hk1 : 1 ≤ k := hr.trans (Nat.le_of_not_lt hkr)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let c : ℕ → ℝ := fun l ↦
      (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun l ↦ (l, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hnorm_sq : ‖legendreDerivTensorL2 r k j‖ ^ 2 = ∑ l ∈ Finset.Icc 0 (k - r), (c l) ^ 2 := by
      rw [show legendreDerivTensorL2 r k j =
        ∑ p ∈ (Finset.Icc 0 (k - r)).map emb, c p.1 • legendreSquareBasis p by
          rw [legendreDerivTensorL2_eq_mullerSum hr k j, Finset.sum_map]; rfl,
        sum_legendreBasis_norm_sq, Finset.sum_map]; rfl
    have hterm : ∀ l ∈ Finset.Icc 0 (k - r),
        (c l) ^ 2 ≤ (2 : ℝ) ^ (2 * r) * (2 * (k : ℝ)) * (k : ℝ) ^ (4 * (r - 1)) *
          ((l : ℝ) + 1 / 2) := fun l _ ↦ by
      have hm_sq : (mullerCoeff r k l) ^ 2 ≤ (k : ℝ) ^ (4 * (r - 1)) :=
        (pow_le_pow_left₀ (mullerCoeff_nonneg r k l) (mullerCoeff_le_pow hr k l) 2).trans_eq
          (by rw [← pow_mul]; congr 1; omega)
      have hk_half : (k : ℝ) + 1 / 2 ≤ 2 * (k : ℝ) := by
        linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
      rw [show (c l) ^ 2 = (2 : ℝ) ^ (2 * r) * ((k : ℝ) + 1 / 2) *
        (mullerCoeff r k l) ^ 2 * ((l : ℝ) + 1 / 2) by
          dsimp only [c]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity), mul_comm r 2]; ring]; gcongr
    have hsum_l : ∑ l ∈ Finset.Icc 0 (k - r), ((l : ℝ) + 1 / 2) ≤ (k : ℝ) ^ 2 / 2 :=
      (sum_Icc_add_half_le 0 (k - r)).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k - r + 1 ≤ k)) 2)
        (by norm_num))
    have hpow_k : (k : ℝ) * (k : ℝ) ^ (4 * (r - 1)) * (k : ℝ) ^ 2 = (k : ℝ) ^ (4 * r - 1) := by
      rw [show (k : ℝ) * (k : ℝ) ^ (4 * (r - 1)) * (k : ℝ) ^ 2 =
        (k : ℝ) ^ (4 * (r - 1) + 3) by rw [pow_add]; ring]; congr 1; omega
    have hrhs_sq : ((2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) ^ 2 =
        (2 : ℝ) ^ (2 * (r + 1)) * (k : ℝ) ^ (4 * r - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (r + 1) 2, ← Real.rpow_natCast ((k : ℝ) ^ _) 2,
        ← Real.rpow_mul hk_pos.le, show (2 * (r : ℝ) - 1 / 2) * ((2 : ℕ) : ℝ) =
          ((4 * r - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)]; push_cast; ring,
        Real.rpow_natCast]
    have hsq : ‖legendreDerivTensorL2 r k j‖ ^ 2 ≤
        ((2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) ^ 2 := by
      calc ‖legendreDerivTensorL2 r k j‖ ^ 2
          ≤ (2 : ℝ) ^ (2 * r) * (2 * (k : ℝ)) * (k : ℝ) ^ (4 * (r - 1)) *
              ∑ l ∈ Finset.Icc 0 (k - r), ((l : ℝ) + 1 / 2) := by
            rw [hnorm_sq, Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (2 : ℝ) ^ (2 * r) * (2 * (k : ℝ)) * (k : ℝ) ^ (4 * (r - 1)) * ((k : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hsum_l (by positivity)
        _ = (2 : ℝ) ^ (2 * r) * (k : ℝ) ^ (4 * r - 1) := by rw [← hpow_k]; ring
        _ ≤ (2 : ℝ) ^ (2 * (r + 1)) * (k : ℝ) ^ (4 * r - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ = ((2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) ^ 2 := hrhs_sq.symm
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) (Real.rpow_nonneg hk_pos.le _))).2

/-- Continuous `(0, r)`-derivative tensor `(t, τ) ↦ \varphi_k(t)\,\varphi_j^{(r)}(\tau)`. -/
def legendreDerivTensorYC (r k j : ℕ) : ContinuousSquare :=
  swapContinuousSquare (legendreDerivTensorC r j k)
lemma legendreDerivTensorYC_def (r k j : ℕ) :
    legendreDerivTensorYC r k j = swapContinuousSquare (legendreDerivTensorC r j k) := rfl

@[simp] theorem legendreDerivTensorYC_apply (r k j : ℕ) (p : unitSquare) :
    legendreDerivTensorYC r k j p = legendreON k p.1.1 * legendreONDeriv r j p.1.2 := by
  rw [legendreDerivTensorYC_def, swapContinuousSquare_apply, legendreDerivTensorC_apply, mul_comm]

/-- `L²(Q)` `(0, r)`-derivative basis tensor `\varphi_k(t)\,\varphi_j^{(r)}(\tau)`. -/
def legendreDerivTensorYL2 (r k j : ℕ) : L2Square := swapL2Square (legendreDerivTensorL2 r j k)
lemma legendreDerivTensorYL2_def (r k j : ℕ) :
    legendreDerivTensorYL2 r k j = swapL2Square (legendreDerivTensorL2 r j k) := rfl

/-- `toL2SquareCLM` maps `legendreDerivTensorYC r k j` to `legendreDerivTensorYL2 r k j`. -/
theorem toL2SquareCLM_legendreDerivTensorYC (r k j : ℕ) :
    toL2SquareCLM (legendreDerivTensorYC r k j) = legendreDerivTensorYL2 r k j := by
  rw [legendreDerivTensorYC_def, toL2SquareCLM_swapContinuousSquare, ← legendreDerivTensorL2_def,
    ← legendreDerivTensorYL2_def]

/-! ### 2. Partial derivative series `f^{(r,0)}` and `f^{(0,r)}` -/

/-- `HasSum` continuity of the `(k, j)`-th Fourier-Legendre coefficient functional. -/
theorem hasSum_flCoeff {ι : Type*} {u : ι → L2Square} {g : L2Square} (hu : HasSum u g) (k j : ℕ) :
    HasSum (fun i ↦ flCoeff (u i) k j) (flCoeff g k j) := by
  simpa only [flCoeff_eq_inner, innerSL_apply_apply] using
    (innerSL ℝ (legendreSquareBasis (k, j))).hasSum hu

/-- Infinite-series linearity of `flCoeff` for summable families in `L²(Q)`. -/
theorem flCoeff_tsum {ι : Type*} {u : ι → L2Square} (hu : Summable u) (k j : ℕ) :
    flCoeff (∑' i, u i) k j = ∑' i, flCoeff (u i) k j :=
  (hasSum_flCoeff hu.hasSum k j).tsum_eq.symm

@[simp] theorem swapL2Square_swapL2Square (f : L2Square) :
    swapL2Square (swapL2Square f) = f := by
  apply legendreSquareBasis.repr.injective; ext ⟨k, j⟩
  rw [← flCoeff_def, ← flCoeff_def, flCoeff_swapL2Square, flCoeff_swapL2Square]

@[simp] theorem swapContinuousSquare_swapContinuousSquare (g : ContinuousSquare) :
    swapContinuousSquare (swapContinuousSquare g) = g := by ext p; simp

private lemma hasSum_swapL2Square {ι : Type*} {u : ι → L2Square} {g : L2Square} (h : HasSum u g) :
    HasSum (fun i ↦ swapL2Square (u i)) (swapL2Square g) :=
  swapL2Square.toContinuousLinearEquiv.toContinuousLinearMap.hasSum h

private lemma hasSum_swapContinuousSquare {ι : Type*} {u : ι → ContinuousSquare}
    {g : ContinuousSquare} (h : HasSum u g) :
    HasSum (fun i ↦ swapContinuousSquare (u i)) (swapContinuousSquare g) :=
  swapContinuousSquare.toContinuousLinearEquiv.toContinuousLinearMap.hasSum h

/-- Inner `j`-series `∑_{j=0}^∞ \langle f, \varphi_{k,j}\rangle \varphi_k^{(r)}(t)\varphi_j(\tau)`
for fixed `k` in the `(r, 0)`-partial derivative expansion of `f : L2Square`. -/
def partialDerivRowL2 (r : ℕ) (f : L2Square) (k : ℕ) : L2Square :=
  if r ≤ k then ∑' j : ℕ, flCoeff f k j • legendreDerivTensorL2 r k j else 0
lemma partialDerivRowL2_def (r : ℕ) (f : L2Square) (k : ℕ) :
    partialDerivRowL2 r f k =
      if r ≤ k then ∑' j : ℕ, flCoeff f k j • legendreDerivTensorL2 r k j else 0 := rfl

private lemma summable_smul_legendreSquareBasis_snd {a : ℕ → ℝ}
    (ha : Summable fun j : ℕ ↦ (a j) ^ 2) (l : ℕ) :
    Summable fun j : ℕ ↦ a j • legendreSquareBasis (l, j) := by
  have hv : Orthonormal ℝ (fun j : ℕ ↦ legendreSquareBasis (l, j)) :=
    legendreSquareBasis.orthonormal.comp (fun j ↦ (l, j)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hsum := (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr
    (by simpa only [Real.norm_eq_abs, sq_abs] using ha)
  exact hsum.congr fun j ↦ LinearIsometry.toSpanSingleton_apply (hv.1 j) (a j)

/-- Summability of the inner `j`-series `j ↦ flCoeff f k j • legendreDerivTensorL2 r k j` in
`L²(Q)` for every `f : L2Square` and `r, k : ℕ`. -/
theorem summable_partialDerivRowTermL2 (r : ℕ) (f : L2Square) (k : ℕ) :
    Summable (fun j : ℕ ↦ flCoeff f k j • legendreDerivTensorL2 r k j) := by
  have hsq : Summable fun j : ℕ ↦ (flCoeff f k j) ^ 2 := (summable_flCoeff_sq f).prod_factor k
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (summable_smul_legendreSquareBasis_snd hsq k).congr fun j ↦ by
      rw [legendreDerivTensorL2_zero]
  · let c : ℕ → ℝ := fun l ↦
      (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l
    have hl : ∀ l ∈ Finset.Icc 0 (k - r),
        Summable fun j : ℕ ↦ (flCoeff f k j * c l) • legendreSquareBasis (l, j) := fun l _ ↦
      summable_smul_legendreSquareBasis_snd
        ((hsq.mul_right (c l ^ 2)).congr fun j ↦ (mul_pow (flCoeff f k j) (c l) 2).symm) l
    refine (summable_sum hl).congr fun j ↦ ?_
    rw [legendreDerivTensorL2_eq_mullerSum hr k j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (smul_smul (flCoeff f k j) (c l) _).symm

private lemma partialDerivRowL2_eq_tsum (r : ℕ) (f : L2Square) (k : ℕ) :
    partialDerivRowL2 r f k = ∑' j : ℕ, flCoeff f k j • legendreDerivTensorL2 r k j := by
  rw [partialDerivRowL2_def]; split_ifs with hrk
  · rfl
  · symm; simp [legendreDerivTensorL2_eq_zero_of_lt (lt_of_not_ge hrk)]

/-- Exact `(l, j)`-th Fourier-Legendre coefficient of `partialDerivRowL2 r f k` (`1 ≤ r`). -/
theorem flCoeff_partialDerivRowL2 {r : ℕ} (hr : 1 ≤ r) (f : L2Square) (k l j : ℕ) :
    flCoeff (partialDerivRowL2 r f k) l j =
      (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * flCoeff f k j := by
  rw [partialDerivRowL2_eq_tsum, flCoeff_tsum (summable_partialDerivRowTermL2 r f k)]
  simp_rw [flCoeff_smul, flCoeff_legendreDerivTensorL2 hr]
  have hfn : (fun m : ℕ ↦ flCoeff f k m *
        if j = m then (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l else 0) =
      fun m : ℕ ↦ if m = j then
        (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * flCoeff f k j else 0 := by
    ext m; split_ifs with h1 h2 <;> [(subst h1; ring); omega; omega; exact mul_zero _]
  rw [hfn, tsum_ite_eq]

/-- Conditional `if r ≤ k` form of `flCoeff_partialDerivRowL2` (`1 ≤ r`). -/
theorem flCoeff_partialDerivRowL2_ite {r : ℕ} (hr : 1 ≤ r) (f : L2Square) (k l j : ℕ) :
    flCoeff (partialDerivRowL2 r f k) l j =
      if r ≤ k then
        (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * flCoeff f k j
      else 0 := by
  rw [flCoeff_partialDerivRowL2 hr]; split_ifs with hrk
  · rfl
  · rw [mullerCoeff_eq_zero_of_gt hr (by omega), mul_zero, zero_mul]

/-- Predicate asserting that `g : L2Square` is the `L²(Q)` sum of the `(r, 0)`-derivative series. -/
def HasPartialDerivL2 (r : ℕ) (f g : L2Square) : Prop := HasSum (partialDerivRowL2 r f) g
lemma hasPartialDerivL2_def (r : ℕ) (f g : L2Square) :
    HasPartialDerivL2 r f g = HasSum (partialDerivRowL2 r f) g := rfl

/-- Uniqueness of the `L²(Q)` `(r, 0)`-partial derivative series sum. -/
theorem HasPartialDerivL2.unique {r : ℕ} {f g₁ g₂ : L2Square}
    (h₁ : HasPartialDerivL2 r f g₁) (h₂ : HasPartialDerivL2 r f g₂) : g₁ = g₂ :=
  HasSum.unique h₁ h₂

/-- The `(r, 0)`-partial derivative `f^{(r,0)}` in `L²(Q)`. -/
def partialDerivL2 (r : ℕ) (f : L2Square) : L2Square := ∑' k : ℕ, partialDerivRowL2 r f k
lemma partialDerivL2_def (r : ℕ) (f : L2Square) :
    partialDerivL2 r f = ∑' k : ℕ, partialDerivRowL2 r f k := rfl

/-- Summability of `partialDerivRowL2 r f` yields `HasPartialDerivL2 r f (partialDerivL2 r f)`. -/
theorem hasPartialDerivL2_of_summable {r : ℕ} {f : L2Square}
    (h : Summable (partialDerivRowL2 r f)) : HasPartialDerivL2 r f (partialDerivL2 r f) := h.hasSum

/-- Individual `(k, j)` summand of the `(r, 0)`-partial derivative series in `C(Q)`. -/
def partialDerivTermC (r : ℕ) (f : L2Square) (p : ℕ × ℕ) : ContinuousSquare :=
  if r ≤ p.1 then flCoeff f p.1 p.2 • legendreDerivTensorC r p.1 p.2 else 0
lemma partialDerivTermC_def (r : ℕ) (f : L2Square) (p : ℕ × ℕ) :
    partialDerivTermC r f p =
      if r ≤ p.1 then flCoeff f p.1 p.2 • legendreDerivTensorC r p.1 p.2 else 0 := rfl

@[simp] theorem partialDerivTermC_apply (r : ℕ) (f : L2Square) (p : ℕ × ℕ) (q : unitSquare) :
    partialDerivTermC r f p q =
      if r ≤ p.1 then flCoeff f p.1 p.2 * (legendreONDeriv r p.1 q.1.1 * legendreON p.2 q.1.2)
      else 0 := by rw [partialDerivTermC_def]; split_ifs <;> simp

private lemma partialDerivTermC_eq_smul (r : ℕ) (f : L2Square) (p : ℕ × ℕ) :
    partialDerivTermC r f p = flCoeff f p.1 p.2 • legendreDerivTensorC r p.1 p.2 := by
  rw [partialDerivTermC_def]; split_ifs with hrp
  · rfl
  · rw [legendreDerivTensorC_eq_zero_of_lt (lt_of_not_ge hrp), smul_zero]

/-- Predicate asserting that `g : ContinuousSquare` is the `C(Q)` sum of `f^{(r,0)}`. -/
def HasPartialDerivC (r : ℕ) (f : L2Square) (g : ContinuousSquare) : Prop :=
  HasSum (partialDerivTermC r f) g
lemma hasPartialDerivC_def (r : ℕ) (f : L2Square) (g : ContinuousSquare) :
    HasPartialDerivC r f g = HasSum (partialDerivTermC r f) g := rfl

/-- Uniqueness of the `C(Q)` `(r, 0)`-partial derivative series sum. -/
theorem HasPartialDerivC.unique {r : ℕ} {f : L2Square} {g₁ g₂ : ContinuousSquare}
    (h₁ : HasPartialDerivC r f g₁) (h₂ : HasPartialDerivC r f g₂) : g₁ = g₂ :=
  HasSum.unique h₁ h₂

/-- The `(r, 0)`-partial derivative `f^{(r,0)}` in `C(Q)`. -/
def partialDerivC (r : ℕ) (f : L2Square) : ContinuousSquare := ∑' p : ℕ × ℕ, partialDerivTermC r f p
lemma partialDerivC_def (r : ℕ) (f : L2Square) :
    partialDerivC r f = ∑' p : ℕ × ℕ, partialDerivTermC r f p := rfl

/-- Norm summability of `partialDerivTermC r f` gives `HasPartialDerivC r f (partialDerivC r f)`. -/
theorem hasPartialDerivC_of_summable_norm {r : ℕ} {f : L2Square}
    (h : Summable (fun p : ℕ × ℕ ↦ ‖partialDerivTermC r f p‖)) :
    HasPartialDerivC r f (partialDerivC r f) := h.of_norm.hasSum

/-- Convergence `HasPartialDerivC r f g` implies `HasPartialDerivL2 r f (toL2SquareCLM g)`. -/
theorem HasPartialDerivC.hasPartialDerivL2 {r : ℕ} {f : L2Square} {g : ContinuousSquare}
    (h : HasPartialDerivC r f g) : HasPartialDerivL2 r f (toL2SquareCLM g) := by
  refine (toL2SquareCLM.hasSum h).prod_fiberwise fun k ↦ ?_
  have hrow : (fun j : ℕ ↦ toL2SquareCLM (partialDerivTermC r f (k, j))) =
      fun j : ℕ ↦ flCoeff f k j • legendreDerivTensorL2 r k j := by
    ext j; rw [partialDerivTermC_eq_smul, map_smul, ← legendreDerivTensorL2_def]
  rw [hrow, partialDerivRowL2_eq_tsum]; exact (summable_partialDerivRowTermL2 r f k).hasSum

/-- Exact `C(Q)` `(r, 0)`-partial derivative of a finite sum of Legendre basis tensors. -/
theorem hasPartialDerivC_sum_legendreTensorC (r : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    HasPartialDerivC r (toL2SquareCLM (∑ p ∈ S, c p • legendreTensorC p.1 p.2))
      (∑ p ∈ S, if r ≤ p.1 then c p • legendreDerivTensorC r p.1 p.2 else 0) := by
  have hl2 : toL2SquareCLM (∑ p ∈ S, c p • legendreTensorC p.1 p.2) =
      ∑ p ∈ S, c p • legendreSquareBasis p := by
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul, toL2SquareCLM_legendreTensorC]
  rw [hasPartialDerivC_def, hl2]
  let u : ℕ × ℕ → ContinuousSquare := fun p ↦
    if p ∈ S then (if r ≤ p.1 then c p • legendreDerivTensorC r p.1 p.2 else 0) else 0
  rw [← Finset.sum_congr rfl fun p hp ↦ (ite_eq_left hp : u p = _)]
  refine (hasSum_sum_of_ne_finset_zero (f := u) (s := S) fun p hp ↦ ite_eq_right hp).congr_fun
    fun p ↦ ?_
  dsimp only [u]; rw [partialDerivTermC_def, flCoeff_sum_legendreBasis]; split_ifs <;> simp

/-- Exact `L²(Q)` `(r, 0)`-partial derivative of a finite sum of `legendreSquareBasis`. -/
theorem hasPartialDerivL2_sum_legendreBasis (r : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    HasPartialDerivL2 r (∑ p ∈ S, c p • legendreSquareBasis p)
      (∑ p ∈ S, if r ≤ p.1 then c p • legendreDerivTensorL2 r p.1 p.2 else 0) := by
  have hl2 : toL2SquareCLM (∑ p ∈ S, c p • legendreTensorC p.1 p.2) =
      ∑ p ∈ S, c p • legendreSquareBasis p := by
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul, toL2SquareCLM_legendreTensorC]
  have hrhs : toL2SquareCLM
        (∑ p ∈ S, if r ≤ p.1 then c p • legendreDerivTensorC r p.1 p.2 else 0) =
      ∑ p ∈ S, if r ≤ p.1 then c p • legendreDerivTensorL2 r p.1 p.2 else 0 := by
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [legendreDerivTensorL2_def]
  rw [← hl2, ← hrhs]; exact (hasPartialDerivC_sum_legendreTensorC r S c).hasPartialDerivL2

private lemma iteratedDeriv_sum_legendreONDeriv {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (k : ι → ℕ) (r m : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x ↦ ∑ i ∈ S, a i * legendreONDeriv m (k i) x) t =
      ∑ i ∈ S, a i * legendreONDeriv (m + r) (k i) t := by
  induction r generalizing m t with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    have hderiv : deriv (fun x ↦ ∑ i ∈ S, a i * legendreONDeriv m (k i) x) =
        fun x ↦ ∑ i ∈ S, a i * legendreONDeriv (m + 1) (k i) x :=
      funext fun x ↦ (HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_legendreONDeriv m (k i) x).const_mul (a i)).deriv
    rw [iteratedDeriv_succ', hderiv, ih (m + 1) t]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 2; omega

/-- Pointwise agreement of the formal `C(Q)` `(r, 0)`-derivative of any finite Legendre expansion
with `iteratedDeriv r` in the first variable. -/
theorem partialDerivC_sum_eq_iteratedDeriv (r : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ)
    {t τ : ℝ} (ht : t ∈ unitIntervalIcc) (hτ : τ ∈ unitIntervalIcc) :
    (∑ p ∈ S, if r ≤ p.1 then c p • legendreDerivTensorC r p.1 p.2 else 0) ⟨(t, τ), ⟨ht, hτ⟩⟩ =
      iteratedDeriv r (fun x ↦ ∑ p ∈ S, c p * legendreON p.1 x * legendreON p.2 τ) t := by
  have hfun : (fun x ↦ ∑ p ∈ S, c p * legendreON p.1 x * legendreON p.2 τ) =
      fun x ↦ ∑ p ∈ S, (c p * legendreON p.2 τ) * legendreONDeriv 0 p.1 x :=
    funext fun x ↦ Finset.sum_congr rfl fun p _ ↦ by rw [legendreONDeriv_zero]; ring
  rw [hfun, iteratedDeriv_sum_legendreONDeriv, zero_add, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hrp
  · rw [ContinuousMap.smul_apply, legendreDerivTensorC_apply, smul_eq_mul]; ring
  · rw [ContinuousMap.zero_apply, legendreONDeriv_eq_zero_of_lt (lt_of_not_ge hrp), mul_zero]

/-- Inner `k`-series `∑_{k=0}^∞ \langle f, \varphi_{k,j}\rangle \varphi_k(t)\varphi_j^{(r)}(\tau)`
for fixed `j` in the `(0, r)`-partial derivative expansion of `f : L2Square`. -/
def partialDerivRowYL2 (r : ℕ) (f : L2Square) (j : ℕ) : L2Square :=
  if r ≤ j then ∑' k : ℕ, flCoeff f k j • legendreDerivTensorYL2 r k j else 0
lemma partialDerivRowYL2_def (r : ℕ) (f : L2Square) (j : ℕ) :
    partialDerivRowYL2 r f j =
      if r ≤ j then ∑' k : ℕ, flCoeff f k j • legendreDerivTensorYL2 r k j else 0 := rfl

/-- Coordinate-swap identity for `partialDerivRowYL2`. -/
theorem partialDerivRowYL2_eq_swap (r : ℕ) (f : L2Square) (j : ℕ) :
    partialDerivRowYL2 r f j = swapL2Square (partialDerivRowL2 r (swapL2Square f) j) := by
  rw [partialDerivRowYL2_def, partialDerivRowL2_def]; split_ifs with hrj
  · refine ((hasSum_swapL2Square
      (summable_partialDerivRowTermL2 r (swapL2Square f) j).hasSum).congr_fun fun k ↦ ?_).tsum_eq
    rw [map_smul, flCoeff_swapL2Square, ← legendreDerivTensorYL2_def]
  · exact (map_zero swapL2Square).symm

/-- Predicate asserting that `g : L2Square` is the `L²(Q)` sum of `f^{(0,r)}`. -/
def HasPartialDerivYL2 (r : ℕ) (f g : L2Square) : Prop := HasSum (partialDerivRowYL2 r f) g
lemma hasPartialDerivYL2_def (r : ℕ) (f g : L2Square) :
    HasPartialDerivYL2 r f g = HasSum (partialDerivRowYL2 r f) g := rfl

/-- Uniqueness of the `L²(Q)` `(0, r)`-partial derivative series sum. -/
theorem HasPartialDerivYL2.unique {r : ℕ} {f g₁ g₂ : L2Square}
    (h₁ : HasPartialDerivYL2 r f g₁) (h₂ : HasPartialDerivYL2 r f g₂) : g₁ = g₂ :=
  HasSum.unique h₁ h₂

/-- The `(0, r)`-partial derivative `f^{(0,r)}` in `L²(Q)`. -/
def partialDerivYL2 (r : ℕ) (f : L2Square) : L2Square := ∑' j : ℕ, partialDerivRowYL2 r f j
lemma partialDerivYL2_def (r : ℕ) (f : L2Square) :
    partialDerivYL2 r f = ∑' j : ℕ, partialDerivRowYL2 r f j := rfl

@[simp] theorem hasPartialDerivYL2_iff_swap (r : ℕ) (f g : L2Square) :
    HasPartialDerivYL2 r f g ↔ HasPartialDerivL2 r (swapL2Square f) (swapL2Square g) := by
  rw [hasPartialDerivYL2_def, hasPartialDerivL2_def]
  refine ⟨fun h ↦ (hasSum_swapL2Square h).congr_fun fun j ↦ ?_, fun h ↦ ?_⟩
  · rw [partialDerivRowYL2_eq_swap, swapL2Square_swapL2Square]
  · have h' := hasSum_swapL2Square h; rw [swapL2Square_swapL2Square] at h'
    exact h'.congr_fun (partialDerivRowYL2_eq_swap r f)

/-- Individual `(k, j)` summand of the `(0, r)`-partial derivative series in `C(Q)`. -/
def partialDerivTermYC (r : ℕ) (f : L2Square) (p : ℕ × ℕ) : ContinuousSquare :=
  if r ≤ p.2 then flCoeff f p.1 p.2 • legendreDerivTensorYC r p.1 p.2 else 0
lemma partialDerivTermYC_def (r : ℕ) (f : L2Square) (p : ℕ × ℕ) :
    partialDerivTermYC r f p =
      if r ≤ p.2 then flCoeff f p.1 p.2 • legendreDerivTensorYC r p.1 p.2 else 0 := rfl

@[simp] theorem partialDerivTermYC_apply (r : ℕ) (f : L2Square) (p : ℕ × ℕ) (q : unitSquare) :
    partialDerivTermYC r f p q =
      if r ≤ p.2 then flCoeff f p.1 p.2 * (legendreON p.1 q.1.1 * legendreONDeriv r p.2 q.1.2)
      else 0 := by rw [partialDerivTermYC_def]; split_ifs <;> simp

private lemma partialDerivTermYC_eq_swap (r : ℕ) (f : L2Square) (p : ℕ × ℕ) :
    partialDerivTermYC r f p =
      swapContinuousSquare (partialDerivTermC r (swapL2Square f) p.swap) := by
  rw [partialDerivTermYC_def, partialDerivTermC_def]
  simp only [Prod.fst_swap, Prod.snd_swap, flCoeff_swapL2Square]
  split_ifs with hrp
  · rw [map_smul, ← legendreDerivTensorYC_def]
  · exact (map_zero swapContinuousSquare).symm

/-- Predicate asserting that `g : ContinuousSquare` is the `C(Q)` sum of `f^{(0,r)}`. -/
def HasPartialDerivYC (r : ℕ) (f : L2Square) (g : ContinuousSquare) : Prop :=
  HasSum (partialDerivTermYC r f) g
lemma hasPartialDerivYC_def (r : ℕ) (f : L2Square) (g : ContinuousSquare) :
    HasPartialDerivYC r f g = HasSum (partialDerivTermYC r f) g := rfl

/-- Uniqueness of the `C(Q)` `(0, r)`-partial derivative series sum. -/
theorem HasPartialDerivYC.unique {r : ℕ} {f : L2Square} {g₁ g₂ : ContinuousSquare}
    (h₁ : HasPartialDerivYC r f g₁) (h₂ : HasPartialDerivYC r f g₂) : g₁ = g₂ :=
  HasSum.unique h₁ h₂

/-- The `(0, r)`-partial derivative `f^{(0,r)}` in `C(Q)`. -/
def partialDerivYC (r : ℕ) (f : L2Square) : ContinuousSquare :=
  ∑' p : ℕ × ℕ, partialDerivTermYC r f p
lemma partialDerivYC_def (r : ℕ) (f : L2Square) :
    partialDerivYC r f = ∑' p : ℕ × ℕ, partialDerivTermYC r f p := rfl

@[simp] theorem hasPartialDerivYC_iff_swap (r : ℕ) (f : L2Square) (g : ContinuousSquare) :
    HasPartialDerivYC r f g ↔ HasPartialDerivC r (swapL2Square f) (swapContinuousSquare g) := by
  rw [hasPartialDerivYC_def, hasPartialDerivC_def]; constructor
  · intro h
    refine (Equiv.prodComm ℕ ℕ).hasSum_iff.mp
      ((hasSum_swapContinuousSquare h).congr_fun fun p ↦ ?_)
    dsimp only [Function.comp_apply, Equiv.prodComm_apply]
    rw [partialDerivTermYC_eq_swap, swapContinuousSquare_swapContinuousSquare]
  · intro h
    have h' := hasSum_swapContinuousSquare ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h)
    rw [swapContinuousSquare_swapContinuousSquare] at h'
    exact h'.congr_fun (partialDerivTermYC_eq_swap r f)

/-! ### 3. Galerkin information map and spectral truncation operators -/

/-- Galerkin information map `G(\Omega, \overline{f}^\delta)` restricting perturbed
Fourier-Legendre coefficients `fδ : ℕ × ℕ → ℝ` to a finite frequency domain `Ω`. -/
def galerkinInfo (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) : Ω → ℝ := fun q ↦ fδ q.1
lemma galerkinInfo_def (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    galerkinInfo Ω fδ = fun q ↦ fδ q.1 := rfl

@[simp] theorem galerkinInfo_apply (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) (q : Ω) :
    galerkinInfo Ω fδ q = fδ q.1 := rfl

/-- Spectral truncation recovery algorithm `(Ω → ℝ) → L²(Q)` for `(r, 0)`-derivatives. -/
def truncationAlgoL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) : L2Square :=
  ∑ q ∈ Ω.attach, v q • legendreDerivTensorL2 r q.1.1 q.1.2
lemma truncationAlgoL2_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) :
    truncationAlgoL2 r Ω v = ∑ q ∈ Ω.attach, v q • legendreDerivTensorL2 r q.1.1 q.1.2 := rfl

/-- Spectral truncation recovery algorithm `(Ω → ℝ) → C(Q)` for `(r, 0)`-derivatives. -/
def truncationAlgoC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) : ContinuousSquare :=
  ∑ q ∈ Ω.attach, v q • legendreDerivTensorC r q.1.1 q.1.2
lemma truncationAlgoC_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) :
    truncationAlgoC r Ω v = ∑ q ∈ Ω.attach, v q • legendreDerivTensorC r q.1.1 q.1.2 := rfl

/-- Finite-domain spectral truncation operator `\mathcal{D}_\Omega^{(r,0)} f^\delta` in `L²(Q)`. -/
def truncationOpL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) : L2Square :=
  ∑ p ∈ Ω, fδ p • legendreDerivTensorL2 r p.1 p.2
lemma truncationOpL2_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpL2 r Ω fδ = ∑ p ∈ Ω, fδ p • legendreDerivTensorL2 r p.1 p.2 := rfl

/-- `truncationOpL2 r Ω` factors through `galerkinInfo Ω`. -/
theorem truncationOpL2_eq_algo (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpL2 r Ω fδ = truncationAlgoL2 r Ω (galerkinInfo Ω fδ) :=
  (Finset.sum_attach Ω fun p ↦ fδ p • legendreDerivTensorL2 r p.1 p.2).symm

/-- Finite-domain spectral truncation operator `\mathcal{D}_\Omega^{(r,0)} f^\delta` in `C(Q)`. -/
def truncationOpC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) : ContinuousSquare :=
  ∑ p ∈ Ω, fδ p • legendreDerivTensorC r p.1 p.2
lemma truncationOpC_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpC r Ω fδ = ∑ p ∈ Ω, fδ p • legendreDerivTensorC r p.1 p.2 := rfl

/-- `truncationOpC r Ω` factors through `galerkinInfo Ω`. -/
theorem truncationOpC_eq_algo (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpC r Ω fδ = truncationAlgoC r Ω (galerkinInfo Ω fδ) :=
  (Finset.sum_attach Ω fun p ↦ fδ p • legendreDerivTensorC r p.1 p.2).symm

/-- `toL2SquareCLM` maps `truncationOpC r Ω fδ` to `truncationOpL2 r Ω fδ`. -/
theorem toL2SquareCLM_truncationOpC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    toL2SquareCLM (truncationOpC r Ω fδ) = truncationOpL2 r Ω fδ := by
  rw [truncationOpC_def, truncationOpL2_def, map_sum]
  simp_rw [map_smul, ← legendreDerivTensorL2_def]

/-- Hyperbolic cross truncation operator `\mathcal{D}_{n,\gamma}^{(r,0)} f^\delta` in `L²(Q)`. -/
def truncationHC_L2 (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) : L2Square :=
  truncationOpL2 r (hyperbolicCross r n γ) fδ
lemma truncationHC_L2_def (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    truncationHC_L2 r n γ fδ = truncationOpL2 r (hyperbolicCross r n γ) fδ := rfl

/-- Difference identity for `truncationHC_L2`. -/
theorem truncationHC_L2_sub (r n : ℕ) (γ : ℝ) (c fδ : ℕ × ℕ → ℝ) :
    truncationHC_L2 r n γ c - truncationHC_L2 r n γ fδ =
      truncationHC_L2 r n γ (fun p ↦ c p - fδ p) := by
  simp only [truncationHC_L2_def, truncationOpL2_def, ← Finset.sum_sub_distrib, sub_smul]

/-- Hyperbolic cross truncation operator `\mathcal{D}_{n,\gamma}^{(r,0)} f^\delta` in `C(Q)`. -/
def truncationHC_C (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) : ContinuousSquare :=
  truncationOpC r (hyperbolicCross r n γ) fδ
lemma truncationHC_C_def (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    truncationHC_C r n γ fδ = truncationOpC r (hyperbolicCross r n γ) fδ := rfl

/-- `toL2SquareCLM` maps `truncationHC_C r n γ fδ` to `truncationHC_L2 r n γ fδ`. -/
theorem toL2SquareCLM_truncationHC_C (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    toL2SquareCLM (truncationHC_C r n γ fδ) = truncationHC_L2 r n γ fδ :=
  toL2SquareCLM_truncationOpC r (hyperbolicCross r n γ) fδ

/-- Difference identity for `truncationHC_C`. -/
theorem truncationHC_C_sub (r n : ℕ) (γ : ℝ) (c fδ : ℕ × ℕ → ℝ) :
    truncationHC_C r n γ c - truncationHC_C r n γ fδ =
      truncationHC_C r n γ (fun p ↦ c p - fδ p) := by
  simp only [truncationHC_C_def, truncationOpC_def, ← Finset.sum_sub_distrib, sub_smul]

/-- Iterated `k`-fiber sum representation of `truncationHC_C r n γ fδ` (`1 ≤ r`, `1 ≤ γ`). -/
theorem truncationHC_C_eq_sum_fst {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {γ : ℝ} (hγ : 1 ≤ γ)
    (fδ : ℕ × ℕ → ℝ) :
    truncationHC_C r n γ fδ = ∑ k ∈ Finset.Icc r n,
      ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊,
        fδ (k, j) • legendreDerivTensorC r k j := by
  rw [truncationHC_C_def, truncationOpC_def, sum_hyperbolicCross_eq_sum_fst hr hγ]

/-- Iterated `k`-fiber sum representation of `truncationHC_L2 r n γ fδ` (`1 ≤ r`, `1 ≤ γ`). -/
theorem truncationHC_L2_eq_sum_fst {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {γ : ℝ} (hγ : 1 ≤ γ)
    (fδ : ℕ × ℕ → ℝ) :
    truncationHC_L2 r n γ fδ = ∑ k ∈ Finset.Icc r n,
      ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊,
        fδ (k, j) • legendreDerivTensorL2 r k j := by
  rw [truncationHC_L2_def, truncationOpL2_def, sum_hyperbolicCross_eq_sum_fst hr hγ]

/-- Iterated `j`-fiber sum representation of `truncationHC_C r n γ fδ` (`1 ≤ r`, `1 ≤ γ`). -/
theorem truncationHC_C_eq_sum_snd {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {γ : ℝ} (hγ : 1 ≤ γ)
    (fδ : ℕ × ℕ → ℝ) :
    truncationHC_C r n γ fδ = ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊,
      ∑ k ∈ Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊,
        fδ (k, j) • legendreDerivTensorC r k j := by
  rw [truncationHC_C_def, truncationOpC_def, sum_hyperbolicCross_eq_sum_snd hr hγ]

/-- Iterated `j`-fiber sum representation of `truncationHC_L2 r n γ fδ` (`1 ≤ r`, `1 ≤ γ`). -/
theorem truncationHC_L2_eq_sum_snd {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {γ : ℝ} (hγ : 1 ≤ γ)
    (fδ : ℕ × ℕ → ℝ) :
    truncationHC_L2 r n γ fδ = ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊,
      ∑ k ∈ Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊,
        fδ (k, j) • legendreDerivTensorL2 r k j := by
  rw [truncationHC_L2_def, truncationOpL2_def, sum_hyperbolicCross_eq_sum_snd hr hγ]

/-- Decomposition of total `L²(Q)` error into approximation error and data-perturbation error. -/
theorem sub_truncationHC_L2_eq_add (r n : ℕ) (γ : ℝ) (g : L2Square) (c fδ : ℕ × ℕ → ℝ) :
    g - truncationHC_L2 r n γ fδ =
      (g - truncationHC_L2 r n γ c) + (truncationHC_L2 r n γ c - truncationHC_L2 r n γ fδ) :=
  (sub_add_sub_cancel g (truncationHC_L2 r n γ c) (truncationHC_L2 r n γ fδ)).symm

/-- Decomposition of total `C(Q)` error into approximation error and data-perturbation error. -/
theorem sub_truncationHC_C_eq_add (r n : ℕ) (γ : ℝ) (g : ContinuousSquare) (c fδ : ℕ × ℕ → ℝ) :
    g - truncationHC_C r n γ fδ =
      (g - truncationHC_C r n γ c) + (truncationHC_C r n γ c - truncationHC_C r n γ fδ) :=
  (sub_add_sub_cancel g (truncationHC_C r n γ c) (truncationHC_C r n γ fδ)).symm

/-- Spectral truncation recovery algorithm `(Ω → ℝ) → L²(Q)` for `(0, r)`-derivatives. -/
def truncationAlgoYL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) : L2Square :=
  ∑ q ∈ Ω.attach, v q • legendreDerivTensorYL2 r q.1.1 q.1.2
lemma truncationAlgoYL2_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) :
    truncationAlgoYL2 r Ω v = ∑ q ∈ Ω.attach, v q • legendreDerivTensorYL2 r q.1.1 q.1.2 := rfl

/-- Spectral truncation recovery algorithm `(Ω → ℝ) → C(Q)` for `(0, r)`-derivatives. -/
def truncationAlgoYC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) : ContinuousSquare :=
  ∑ q ∈ Ω.attach, v q • legendreDerivTensorYC r q.1.1 q.1.2
lemma truncationAlgoYC_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) :
    truncationAlgoYC r Ω v = ∑ q ∈ Ω.attach, v q • legendreDerivTensorYC r q.1.1 q.1.2 := rfl

/-- Finite-domain spectral truncation operator `\mathcal{D}_\Omega^{(0,r)} f^\delta` in `L²(Q)`. -/
def truncationOpYL2 (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) : L2Square :=
  ∑ p ∈ Ω, fδ p • legendreDerivTensorYL2 r p.1 p.2
lemma truncationOpYL2_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpYL2 r Ω fδ = ∑ p ∈ Ω, fδ p • legendreDerivTensorYL2 r p.1 p.2 := rfl

/-- `truncationOpYL2 r Ω` factors through `galerkinInfo Ω`. -/
theorem truncationOpYL2_eq_algo (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpYL2 r Ω fδ = truncationAlgoYL2 r Ω (galerkinInfo Ω fδ) :=
  (Finset.sum_attach Ω fun p ↦ fδ p • legendreDerivTensorYL2 r p.1 p.2).symm

/-- Finite-domain spectral truncation operator `\mathcal{D}_\Omega^{(0,r)} f^\delta` in `C(Q)`. -/
def truncationOpYC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) : ContinuousSquare :=
  ∑ p ∈ Ω, fδ p • legendreDerivTensorYC r p.1 p.2
lemma truncationOpYC_def (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpYC r Ω fδ = ∑ p ∈ Ω, fδ p • legendreDerivTensorYC r p.1 p.2 := rfl

/-- `truncationOpYC r Ω` factors through `galerkinInfo Ω`. -/
theorem truncationOpYC_eq_algo (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    truncationOpYC r Ω fδ = truncationAlgoYC r Ω (galerkinInfo Ω fδ) :=
  (Finset.sum_attach Ω fun p ↦ fδ p • legendreDerivTensorYC r p.1 p.2).symm

/-- `toL2SquareCLM` maps `truncationOpYC r Ω fδ` to `truncationOpYL2 r Ω fδ`. -/
theorem toL2SquareCLM_truncationOpYC (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    toL2SquareCLM (truncationOpYC r Ω fδ) = truncationOpYL2 r Ω fδ := by
  rw [truncationOpYC_def, truncationOpYL2_def, map_sum]
  simp_rw [map_smul, toL2SquareCLM_legendreDerivTensorYC]

/-- Reflected hyperbolic cross operator `\mathcal{D}_{n,\gamma}^{(0,r)} f^\delta` in `L²(Q)`. -/
def truncationHCY_L2 (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) : L2Square :=
  truncationOpYL2 r (hyperbolicCrossY r n γ) fδ
lemma truncationHCY_L2_def (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    truncationHCY_L2 r n γ fδ = truncationOpYL2 r (hyperbolicCrossY r n γ) fδ := rfl

/-- Reflected hyperbolic cross operator `\mathcal{D}_{n,\gamma}^{(0,r)} f^\delta` in `C(Q)`. -/
def truncationHCY_C (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) : ContinuousSquare :=
  truncationOpYC r (hyperbolicCrossY r n γ) fδ
lemma truncationHCY_C_def (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    truncationHCY_C r n γ fδ = truncationOpYC r (hyperbolicCrossY r n γ) fδ := rfl

/-- Coordinate-swap identity relating `truncationHCY_L2` and `truncationHC_L2`. -/
theorem truncationHCY_L2_eq_swap (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    truncationHCY_L2 r n γ fδ = swapL2Square (truncationHC_L2 r n γ (fδ ∘ Prod.swap)) := by
  rw [truncationHCY_L2_def, truncationOpYL2_def, sum_hyperbolicCrossY_eq_sum_swap,
    truncationHC_L2_def, truncationOpL2_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Function.comp_apply, map_smul, ← legendreDerivTensorYL2_def, Prod.fst_swap, Prod.snd_swap]

/-- Coordinate-swap identity relating `truncationHCY_C` and `truncationHC_C`. -/
theorem truncationHCY_C_eq_swap (r n : ℕ) (γ : ℝ) (fδ : ℕ × ℕ → ℝ) :
    truncationHCY_C r n γ fδ = swapContinuousSquare (truncationHC_C r n γ (fδ ∘ Prod.swap)) := by
  rw [truncationHCY_C_def, truncationOpYC_def, sum_hyperbolicCrossY_eq_sum_swap,
    truncationHC_C_def, truncationOpC_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Function.comp_apply, map_smul, ← legendreDerivTensorYC_def, Prod.fst_swap, Prod.snd_swap]

end Papers.arxiv_2309_05425
