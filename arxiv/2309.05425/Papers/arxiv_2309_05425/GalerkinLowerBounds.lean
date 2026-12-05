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

public import Papers.arxiv_2309_05425.GalerkinInfo
public import Papers.arxiv_2309_05425.L2Approximation

/-!
# Information Lower Bounds for Minimal Galerkin Radius

Formalizes the information-based complexity lower bounds of Section 5 in Y. V. Semenova and
S. G. Solodky (`arXiv:2309.05425v1`): Theorem 5.1 for the `C(Q)` minimal
Galerkin radius `R^{(r,0)}_{N,\delta}` and Theorem 5.3 for the `L²(Q)` minimal
Galerkin radius `R^{(r,0)}_{N,\delta}` under the repaired range condition `r ≤ N`, together with
antitonicity transfer lemmas for asymptotic budgets `N ≍ δ^{-1/β}`.

## Main declarations

* **Benchmark constants**:
  `cTilde`, `cTilde_def`, `cTilde_pos`, `overlineC`, `overlineC_def`, `overlineC_pos`,
  `overlineC2`, `overlineC2_def`, `overlineC2_pos`.
* **Lower bounds for minimal Galerkin information radii**:
  `le_minGalerkinRadiusC_of_le` (Theorem 5.1, with `r ≤ N`),
  `le_minGalerkinRadiusL2_of_le` (Theorem 5.3, with `r ≤ N`).
* **Asymptotic budget lower-bound transfer**:
  `le_minGalerkinRadiusC_of_asymptotic_N`, `le_minGalerkinRadiusL2_of_asymptotic_N`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`): Section 5,
  auxiliary functions `f_1, f_2` (L975–1092), Theorem 5.1 (`\label{Th5.1}`, L1098–1105),
  and Theorem 5.3 (`\label{Th5.4}`, L1165–1250).

## Formalization Notes

* Theorems 5.1 and 5.3 omit the hypothesis `r ≤ N` (which is
  used implicitly in L999–1000 via `3 * N + r ≤ 4 * N`); counterexamples for `1 ≤ N < r` are proved
  in `Papers/arxiv_2309_05425/GalerkinCounterexamples.lean` (see
  `README.md#formalization-notes`).
-/

public section
noncomputable section
open scoped ENNReal Nat
namespace Papers.arxiv_2309_05425

/-! ### 1. Benchmark Constants -/

/-- Normalization constant `\widetilde{c} = (1 + 4^{s \mu_1})^{-1/s}` for the benchmark functions
`f_1` and `f_2`. -/
@[expose] def cTilde (s μ₁ : ℝ) : ℝ := (1 + (4 : ℝ) ^ (s * μ₁)) ^ (-1 / s)

/-- Definitional unfolding of `cTilde`. -/
theorem cTilde_def (s μ₁ : ℝ) : cTilde s μ₁ = (1 + (4 : ℝ) ^ (s * μ₁)) ^ (-1 / s) := rfl

/-- Positivity of `cTilde s μ₁`. -/
theorem cTilde_pos (s μ₁ : ℝ) : 0 < cTilde s μ₁ := by
  rw [cTilde_def]; exact Real.rpow_pos_of_pos (by positivity) _

private lemma cTilde_le_one {s : ℝ} (hs : 0 < s) (μ₁ : ℝ) : cTilde s μ₁ ≤ 1 := by
  rw [cTilde_def]
  have h1 : 1 ≤ 1 + (4 : ℝ) ^ (s * μ₁) := le_add_of_nonneg_right (by positivity)
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le)

/-- Constant `\overline{c} = \sqrt{3/2} / (2^r r!) \cdot \widetilde{c}` in `Th5.1`. -/
@[expose] def overlineC (r : ℕ) (s μ₁ : ℝ) : ℝ :=
  Real.sqrt (3 / 2) / ((2 : ℝ) ^ r * (r ! : ℝ)) * cTilde s μ₁

/-- Definitional unfolding of `overlineC`. -/
theorem overlineC_def (r : ℕ) (s μ₁ : ℝ) :
    overlineC r s μ₁ = Real.sqrt (3 / 2) / ((2 : ℝ) ^ r * (r ! : ℝ)) * cTilde s μ₁ := rfl

/-- Positivity of `overlineC r s μ₁`. -/
theorem overlineC_pos (r : ℕ) (s μ₁ : ℝ) : 0 < overlineC r s μ₁ := by
  rw [overlineC_def]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)) (cTilde_pos s μ₁)

/-- Constant `\overline{\overline{c}} = \widetilde{c} / (2^{3r - 1} (r - 1)!)` in `Th5.4`. -/
@[expose] def overlineC2 (r : ℕ) (s μ₁ : ℝ) : ℝ :=
  cTilde s μ₁ / ((2 : ℝ) ^ (3 * r - 1) * ((r - 1)! : ℝ))

/-- Definitional unfolding of `overlineC2`. -/
theorem overlineC2_def (r : ℕ) (s μ₁ : ℝ) :
    overlineC2 r s μ₁ = cTilde s μ₁ / ((2 : ℝ) ^ (3 * r - 1) * ((r - 1)! : ℝ)) := rfl

/-- Positivity of `overlineC2 r s μ₁`. -/
theorem overlineC2_pos (r : ℕ) (s μ₁ : ℝ) : 0 < overlineC2 r s μ₁ := by
  rw [overlineC2_def]; exact div_pos (cTilde_pos s μ₁) (by positivity)

/-! ### 2. Benchmark Two-Point Construction Avoiding `Ω` -/

private lemma exists_avoiding_finset {r N : ℕ} (Ω : Finset (ℕ × ℕ)) (hΩ : Ω.card ≤ N) :
    ∃ S' : Finset ℕ, S' ⊆ Finset.Icc (N + r) (3 * N + r) ∧ S'.card = N ∧
      ∀ k ∈ S', (k, 1) ∉ Ω := by
  let I := Finset.Icc (N + r) (3 * N + r)
  let avail := I.filter fun k ↦ (k, 1) ∉ Ω
  have hI : I.card = 2 * N + 1 := by simp only [I, Nat.card_Icc]; omega
  have hsub : I ⊆ avail ∪ Ω.image Prod.fst := fun k hk ↦ by
    by_cases hmem : (k, 1) ∈ Ω
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, 1), hmem, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hmem⟩)
  have hcard : N ≤ avail.card := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le avail (Ω.image Prod.fst))
    have h2 : (Ω.image Prod.fst).card ≤ N := Finset.card_image_le.trans hΩ
    omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨S', hS'_sub.trans (Finset.filter_subset _ _), hS'_card,
    fun k hk ↦ (Finset.mem_filter.mp (hS'_sub hk)).2⟩

private lemma benchmark_two_point_setup {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (hN_delta : (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (N : ℝ))
    {S' : Finset ℕ} (hS'_sub : S' ⊆ Finset.Icc (N + r) (3 * N + r)) (hS'_card : S'.card = N)
    {Ω : Finset (ℕ × ℕ)} (hS'_avoid : ∀ k ∈ S', (k, 1) ∉ Ω) :
    let a := cTilde s μ₁ * (N : ℝ) ^ (-μ₁ - 1 / s)
    let F₂ : ContinuousSquare := cTilde s μ₁ • legendreTensorC 0 0
    let F₁ : ContinuousSquare := F₂ + a • ∑ k ∈ S', legendreTensorC k 1
    let f₁ : L2Square := toL2SquareCLM F₁
    let f₂ : L2Square := toL2SquareCLM F₂
    let G₁ : ContinuousSquare := a • ∑ k ∈ S', legendreDerivTensorC r k 1
    InSmoothnessUnitBall s μ₁ μ₂ f₁ ∧ InSmoothnessUnitBall s μ₁ μ₂ f₂ ∧
      HasPartialDerivC r f₁ G₁ ∧ HasPartialDerivC r f₂ 0 ∧
      HasPartialDerivL2 r f₁ (toL2SquareCLM G₁) ∧ HasPartialDerivL2 r f₂ 0 ∧
      IsPerturbedCoeff p δ f₁ (flCoeffSeq f₂) ∧ IsPerturbedCoeff p δ f₂ (flCoeffSeq f₁) ∧
      galerkinInfo Ω (flCoeffSeq f₂) = galerkinInfo Ω (flCoeffSeq f₁) := by
  intro a F₂ F₁ f₁ f₂ G₁
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun k ↦ (k, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let T := S'.map emb
  let T₀ := insert (0, 0) T
  let coeff : ℕ × ℕ → ℝ := fun q ↦ if q = (0, 0) then cTilde s μ₁ else a
  have hN1 : 1 ≤ N := hr.trans hrN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hc_pos : 0 < cTilde s μ₁ := cTilde_pos s μ₁
  have hμ₁_pos : 0 < μ₁ := by
    have hinv : 1 / s ≤ 1 := div_le_self zero_le_one hs
    linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have ha_nn : 0 ≤ a := mul_nonneg hc_pos.le (Real.rpow_nonneg hN_pos.le _)
  have h00_T : (0, 0) ∉ T := by
    intro h; rcases Finset.mem_map.mp h with ⟨k, _, hk⟩; exact Nat.one_ne_zero (Prod.mk.inj hk).2
  have hf₂_eq : f₂ = ∑ q ∈ ({(0, 0)} : Finset (ℕ × ℕ)), cTilde s μ₁ • legendreSquareBasis q := by
    simp only [f₂, F₂, Finset.sum_singleton, map_smul, toL2SquareCLM_legendreTensorC]
  have hf₁_C : F₁ = ∑ q ∈ T₀, coeff q • legendreTensorC q.1 q.2 := by
    have h00 : coeff (0, 0) = cTilde s μ₁ := by simp [coeff]
    rw [Finset.sum_insert h00_T, h00]
    have hT : ∑ q ∈ T, coeff q • legendreTensorC q.1 q.2 =
        a • ∑ k ∈ S', legendreTensorC k 1 := by
      rw [Finset.sum_map, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : emb k ≠ (0, 0) := fun h ↦ Nat.one_ne_zero (Prod.mk.inj h).2
      simp only [coeff, hne, ite_false]; rfl
    rw [hT]
  have hf₁_eq : f₁ = ∑ q ∈ T₀, coeff q • legendreSquareBasis q := by
    simp only [f₁, hf₁_C, map_sum, map_smul, toL2SquareCLM_legendreTensorC]
  have hf₂_mem := hf₂_eq ▸ memSmoothnessClass_sum_legendreBasis (μ₁ := μ₁) (μ₂ := μ₂) hs_pos
    {(0, 0)} (fun _ ↦ cTilde s μ₁)
  have hf₂_norm : smoothnessNorm s μ₁ μ₂ f₂ ≤ 1 := by
    have hpow : smoothnessNorm s μ₁ μ₂ f₂ ^ s ≤ 1 := by
      rw [hf₂_eq, smoothnessNorm_sum_legendreBasis_rpow hs_pos, Finset.sum_singleton,
        underlineNat_zero]
      simp only [Real.one_rpow, one_mul, abs_of_pos hc_pos]
      exact Real.rpow_le_one hc_pos.le (cTilde_le_one hs_pos μ₁) hs_pos.le
    exact (Real.rpow_le_rpow_iff (smoothnessNorm_nonneg _ _ _ _) zero_le_one hs_pos).mp
      (hpow.trans_eq (Real.one_rpow s).symm)
  have hf₁_mem := hf₁_eq ▸ memSmoothnessClass_sum_legendreBasis (μ₁ := μ₁) (μ₂ := μ₂) hs_pos T₀
    coeff
  have hf₁_norm : smoothnessNorm s μ₁ μ₂ f₁ ≤ 1 := by
    have hpow : smoothnessNorm s μ₁ μ₂ f₁ ^ s ≤ 1 := by
      have h00 : coeff (0, 0) = cTilde s μ₁ := by simp [coeff]
      rw [hf₁_eq, smoothnessNorm_sum_legendreBasis_rpow hs_pos, Finset.sum_insert h00_T,
        h00, underlineNat_zero, Finset.sum_map]
      simp only [Real.one_rpow, one_mul, abs_of_pos hc_pos]
      have hterm : ∀ k ∈ S', underlineNat (emb k).1 ^ (s * μ₁) * underlineNat (emb k).2 ^ (s * μ₂) *
          |coeff (emb k)| ^ s ≤ cTilde s μ₁ ^ s * (4 : ℝ) ^ (s * μ₁) * (N : ℝ) ^ (-1 : ℝ) := by
        intro k hk
        have hkr := Finset.mem_Icc.mp (hS'_sub hk)
        have hne : emb k ≠ (0, 0) := fun h ↦ Nat.one_ne_zero (Prod.mk.inj h).2
        simp only [coeff, emb, hne, ite_false]
        change underlineNat k ^ (s * μ₁) * underlineNat 1 ^ (s * μ₂) * |a| ^ s ≤ _
        rw [underlineNat_eq_of_one_le (by omega : 1 ≤ k), underlineNat_eq_of_one_le le_rfl,
          Nat.cast_one, Real.one_rpow, mul_one, abs_of_nonneg ha_nn]
        have hk4N : (k : ℝ) ^ (s * μ₁) ≤ (4 : ℝ) ^ (s * μ₁) * (N : ℝ) ^ (s * μ₁) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg k)
            (show (k : ℝ) ≤ ((4 * N : ℕ) : ℝ) by exact_mod_cast (by omega : k ≤ 4 * N))
            (mul_nonneg hs_pos.le hμ₁_pos.le)).trans_eq
              (by rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hN_pos.le])
        have ha_s : (cTilde s μ₁ * (N : ℝ) ^ (-μ₁ - 1 / s)) ^ s =
            cTilde s μ₁ ^ s * (N : ℝ) ^ (-s * μ₁ - 1) := by
          rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
          congr 2; field_simp [hs_pos.ne']
        have hN_exp : (N : ℝ) ^ (s * μ₁) * (N : ℝ) ^ (-s * μ₁ - 1) = (N : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        rw [ha_s]
        refine (mul_le_mul_of_nonneg_right hk4N (by positivity)).trans_eq ?_
        calc (4 : ℝ) ^ (s * μ₁) * (N : ℝ) ^ (s * μ₁) * (cTilde s μ₁ ^ s * (N : ℝ) ^ (-s * μ₁ - 1))
            = cTilde s μ₁ ^ s * (4 : ℝ) ^ (s * μ₁) *
                ((N : ℝ) ^ (s * μ₁) * (N : ℝ) ^ (-s * μ₁ - 1)) := by ring
          _ = cTilde s μ₁ ^ s * (4 : ℝ) ^ (s * μ₁) * (N : ℝ) ^ (-1 : ℝ) := by rw [hN_exp]
      have hsum_le : ∑ k ∈ S', underlineNat (emb k).1 ^ (s * μ₁) *
            underlineNat (emb k).2 ^ (s * μ₂) * |coeff (emb k)| ^ s ≤
          cTilde s μ₁ ^ s * (4 : ℝ) ^ (s * μ₁) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, hS'_card, nsmul_eq_mul, Real.rpow_neg_one,
          mul_comm (N : ℝ), mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one]
      have hct : cTilde s μ₁ ^ s * (1 + (4 : ℝ) ^ (s * μ₁)) = 1 := by
        rw [cTilde_def, ← Real.rpow_mul (by positivity),
          show (-1 / s) * s = -1 by field_simp [hs_pos.ne'], Real.rpow_neg_one,
          inv_mul_cancel₀ (by positivity)]
      linarith
    exact (Real.rpow_le_rpow_iff (smoothnessNorm_nonneg _ _ _ _) zero_le_one hs_pos).mp
      (hpow.trans_eq (Real.one_rpow s).symm)
  have hderiv₂ : HasPartialDerivC r f₂ 0 := by
    have h := hasPartialDerivC_sum_legendreTensorC r {(0, 0)} (fun _ ↦ cTilde s μ₁)
    have hS : (∑ p ∈ ({(0, 0)} : Finset (ℕ × ℕ)), cTilde s μ₁ • legendreTensorC p.1 p.2) = F₂ := by
      simp [F₂]
    have hG : (∑ p ∈ ({(0, 0)} : Finset (ℕ × ℕ)),
        if r ≤ p.1 then cTilde s μ₁ • legendreDerivTensorC r p.1 p.2 else 0) = 0 := by
      simp [show ¬ r ≤ 0 by omega]
    rwa [hS, hG] at h
  have hderiv₁ : HasPartialDerivC r f₁ G₁ := by
    have h := hasPartialDerivC_sum_legendreTensorC r T₀ coeff
    rw [← hf₁_C] at h
    have hG : (∑ p ∈ T₀, if r ≤ p.1 then coeff p • legendreDerivTensorC r p.1 p.2 else 0) = G₁ := by
      have hnr : ¬ r ≤ (0 : ℕ) := by omega
      rw [Finset.sum_insert h00_T]
      simp only [hnr, ite_false, zero_add, T, Finset.sum_map]
      rw [show G₁ = ∑ k ∈ S', a • legendreDerivTensorC r k 1 from Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr := Finset.mem_Icc.mp (hS'_sub hk)
      have hne : emb k ≠ (0, 0) := fun h ↦ Nat.one_ne_zero (Prod.mk.inj h).2
      have hrk : r ≤ k := by omega
      simp only [coeff, hne, ite_false]
      change (if r ≤ k then a • legendreDerivTensorC r k 1 else 0) = a • legendreDerivTensorC r k 1
      split_ifs; rfl
    rwa [hG] at h
  have hdiff : ∀ k j, flCoeff f₁ k j - flCoeff f₂ k j = if (k, j) ∈ T then a else 0 := by
    intro k j; rw [hf₁_eq, hf₂_eq, flCoeff_sum_legendreBasis, flCoeff_sum_legendreBasis]
    by_cases h0 : (k, j) = (0, 0)
    · simp [h0, h00_T, T₀, coeff]
    · have hmem : (k, j) ∈ T₀ ↔ (k, j) ∈ T := by simp [T₀, h0]
      simp [hmem, coeff, h0]
  have hpert_bound : a * (T.card : ℝ) ^ invExponent p ≤ δ := by
    have hβ : 0 < μ₁ + 1 / s - invExponent p := by
      have hinv1 : 1 / s ≤ 1 := div_le_self zero_le_one hs
      linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
    have hN_pow : (N : ℝ) ^ (-(μ₁ + 1 / s - invExponent p)) ≤ δ / cTilde s μ₁ :=
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hδ hc_pos) _) hN_delta
        (neg_nonpos.mpr hβ.le)).trans_eq (by
          rw [← Real.rpow_mul (div_pos hδ hc_pos).le,
            show (-1 / (μ₁ + 1 / s - invExponent p)) * -(μ₁ + 1 / s - invExponent p) = 1 by
              rw [neg_div, neg_mul_neg, one_div, inv_mul_cancel₀ hβ.ne'],
            Real.rpow_one])
    rw [Finset.card_map, hS'_card]
    calc a * (N : ℝ) ^ invExponent p
        = cTilde s μ₁ * ((N : ℝ) ^ (-μ₁ - 1 / s) * (N : ℝ) ^ invExponent p) := by dsimp [a]; ring
      _ = cTilde s μ₁ * (N : ℝ) ^ (-(μ₁ + 1 / s - invExponent p)) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ cTilde s μ₁ * (δ / cTilde s μ₁) := mul_le_mul_of_nonneg_left hN_pow hc_pos.le
      _ = δ := mul_div_cancel₀ δ hc_pos.ne'
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have hc : T.card = 0 := by rw [h, Finset.card_empty]
    simp only [T, Finset.card_map, hS'_card] at hc
    omega
  have hpert₁ := isPerturbedCoeff_of_indicator_finset hp hT_ne ha_nn hdiff hpert_bound
  have hpert₂ : IsPerturbedCoeff p δ f₂ (flCoeffSeq f₁) := by
    rcases hpert₁ with ⟨ξ, hξ, hξ_norm⟩
    have : Fact (1 ≤ p) := ⟨hp⟩
    refine ⟨-ξ, fun k j ↦ ?_, by rw [norm_neg]; exact hξ_norm⟩
    rw [lp.coeFn_neg, Pi.neg_apply, hξ k j, flCoeffSeq_apply, flCoeff_def, flCoeff_def]; ring
  have hinfo : galerkinInfo Ω (flCoeffSeq f₂) = galerkinInfo Ω (flCoeffSeq f₁) := by
    ext q; simp only [galerkinInfo_apply, flCoeffSeq_apply]
    have hnot : q.1 ∉ T := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨k, hk, hkq⟩
      have hq1 : (k, 1) = q.1 := hkq
      exact hS'_avoid k hk (hq1 ▸ q.2)
    have hd := hdiff q.1.1 q.1.2
    simp only [Prod.mk.eta, hnot, ite_false] at hd; linarith
  exact ⟨(inSmoothnessUnitBall_iff _ _ _ _).mpr ⟨hf₁_mem, hf₁_norm⟩,
    (inSmoothnessUnitBall_iff _ _ _ _).mpr ⟨hf₂_mem, hf₂_norm⟩,
    hderiv₁, hderiv₂, hderiv₁.hasPartialDerivL2,
    by simpa [map_zero] using hderiv₂.hasPartialDerivL2, hpert₁, hpert₂, hinfo⟩

/-! ### 3. Theorem 5.1: Uniform-Metric Lower Bound -/

/-- **Theorem 5.1** (`\label{Th5.1}`, repaired with `hrN : r ≤ N`): for `1 ≤ r`, `1 ≤ s < ∞`,
`μ₁ > 2 * r - 1 / s + 3 / 2`, `1 ≤ p ≤ ∞`, `0 < δ`, and
`N ≥ max r ((δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)))`, the minimal `C(Q)` Galerkin
information radius satisfies
`R^{(r,0)}_{N,\delta}(L^{\overline{\mu}}_{s,2}, C, \ell_p) ≥`
`(\overline{c} / 2) N^{-\mu_1 + 2r - 1/s + 3/2}`. -/
theorem le_minGalerkinRadiusC_of_le {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) {s μ₁ : ℝ} (μ₂ : ℝ)
    (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ : 0 < δ)
    (hN_delta : (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (N : ℝ)) :
    ENNReal.ofReal ((overlineC r s μ₁ / 2) * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2)) ≤
      minGalerkinRadiusC r N δ s μ₁ μ₂ p := by
  refine le_minGalerkinRadiusC_of_forall_domain fun Ω hΩ ψ ↦ ?_
  obtain ⟨S', hS'_sub, hS'_card, hS'_avoid⟩ := exists_avoiding_finset (r := r) Ω hΩ
  obtain ⟨hf₁, hf₂, hg₁, hg₂, _, _, hpert₁, hpert₂, hinfo⟩ :=
    benchmark_two_point_setup (μ₂ := μ₂) hr hrN hs (by linarith) hp hδ hN_delta
      hS'_sub hS'_card hS'_avoid
  have hN1 : 1 ≤ N := hr.trans hrN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let G₁ : ContinuousSquare :=
    (cTilde s μ₁ * (N : ℝ) ^ (-μ₁ - 1 / s)) • ∑ k ∈ S', legendreDerivTensorC r k 1
  change HasPartialDerivC r _ G₁ at hg₁
  have hnorm_ge : (overlineC r s μ₁ / 2) * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) ≤
      ‖G₁ - 0‖ / 2 := by
    rw [sub_zero]
    let p₁ : unitSquare := ⟨(1, 1), ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩⟩
    have heval : G₁ p₁ = cTilde s μ₁ * (N : ℝ) ^ (-μ₁ - 1 / s) * Real.sqrt (3 / 2) *
        ∑ k ∈ S', legendreONDeriv r k 1 := by
      simp only [G₁, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        legendreDerivTensorC_apply, legendreON_at_one, smul_eq_mul, ← Finset.sum_mul, p₁]
      norm_num; ring
    have hsum_ge : (N : ℝ) * ((N : ℝ) ^ (2 * (r : ℝ) + 1 / 2) / ((2 : ℝ) ^ r * (r ! : ℝ))) ≤
        ∑ k ∈ S', legendreONDeriv r k 1 := by
      have hterm : ∀ k ∈ S', (N : ℝ) ^ (2 * (r : ℝ) + 1 / 2) / ((2 : ℝ) ^ r * (r ! : ℝ)) ≤
          legendreONDeriv r k 1 := fun k hk ↦ by
        have hkr := Finset.mem_Icc.mp (hS'_sub hk)
        exact legendreONDeriv_at_one_ge hN1 hkr.1
      calc (N : ℝ) * ((N : ℝ) ^ (2 * (r : ℝ) + 1 / 2) / ((2 : ℝ) ^ r * (r ! : ℝ)))
          = ∑ _k ∈ S', (N : ℝ) ^ (2 * (r : ℝ) + 1 / 2) / ((2 : ℝ) ^ r * (r ! : ℝ)) := by
            rw [Finset.sum_const, hS'_card, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S', legendreONDeriv r k 1 := Finset.sum_le_sum hterm
    have hpt_le : overlineC r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) ≤ G₁ p₁ := by
      rw [heval]
      have hfac_nn : 0 ≤ cTilde s μ₁ * (N : ℝ) ^ (-μ₁ - 1 / s) * Real.sqrt (3 / 2) :=
        mul_nonneg (mul_nonneg (cTilde_pos s μ₁).le (Real.rpow_nonneg hN_pos.le _))
          (Real.sqrt_nonneg _)
      have hexp : (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) =
          (N : ℝ) ^ (-μ₁ - 1 / s) * (N : ℝ) * (N : ℝ) ^ (2 * (r : ℝ) + 1 / 2) := by
        rw [show (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2) =
          ((-μ₁ - 1 / s) + 1) + (2 * (r : ℝ) + 1 / 2) by ring,
          Real.rpow_add hN_pos, Real.rpow_add hN_pos, Real.rpow_one]
      refine (mul_le_mul_of_nonneg_left hsum_ge hfac_nn).trans_eq' ?_
      rw [overlineC_def, hexp]
      ring
    have h_abs := hpt_le.trans (le_abs_self (G₁ p₁))
    have hnorm := h_abs.trans (by simpa [Real.norm_eq_abs] using G₁.norm_coe_le_norm p₁)
    linarith
  exact (ENNReal.ofReal_le_ofReal hnorm_ge).trans
    (le_algoErrorC_of_two_point hf₁ hf₂ hg₁ hg₂ hpert₁ hpert₂ hinfo ψ)

/-! ### 4. Theorem 5.3: `L²(Q)`-Metric Lower Bound -/

private lemma quarter_sq_le_sum_Icc_filter_mod_two (b : ℕ) (hb : b < 2) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ^ 2 / 4 ≤ ∑ l ∈ (Finset.Icc 0 M).filter (fun l ↦ l % 2 = b), ((l : ℝ) + 1 / 2) := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · let K := M / 2
    have himg : (Finset.range (K + 1)).image (fun i ↦ 2 * i) =
        (Finset.Icc 0 M).filter (fun l ↦ l % 2 = 0) := by
      ext l; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨⟨_, hlM⟩, hmod⟩; exact ⟨l / 2, by omega, by omega⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (((2 * i : ℕ) : ℝ) + 1 / 2) =
        (n : ℝ) * ((n : ℝ) - 1 / 2) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hsum]
    have hK1 : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
      have : (M : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * (K + 1))
      linarith
    have hK2 : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) - 1 / 2 := by
      have : (M : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ 2 * K + 1)
      push_cast; linarith
    calc (M : ℝ) ^ 2 / 4 = ((M : ℝ) / 2) * ((M : ℝ) / 2) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) - 1 / 2) :=
          mul_le_mul hK1 hK2 (by positivity) (by positivity)
  · let K := (M + 1) / 2
    have hK_pos : 1 ≤ K := by omega
    have himg : (Finset.range K).image (fun i ↦ 2 * i + 1) =
        (Finset.Icc 0 M).filter (fun l ↦ l % 2 = 1) := by
      ext l; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨⟨_, hlM⟩, hmod⟩; exact ⟨l / 2, by omega, by omega⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (((2 * i + 1 : ℕ) : ℝ) + 1 / 2) =
        (n : ℝ) * ((n : ℝ) + 1 / 2) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hsum]
    have hK1 : (M : ℝ) / 2 ≤ (K : ℝ) := by
      have : (M : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * K)
      linarith
    have hK2 : (M : ℝ) / 2 ≤ (K : ℝ) + 1 / 2 := by linarith
    calc (M : ℝ) ^ 2 / 4 = ((M : ℝ) / 2) * ((M : ℝ) / 2) := by ring
      _ ≤ (K : ℝ) * ((K : ℝ) + 1 / 2) := mul_le_mul hK1 hK2 (by positivity) (by positivity)

private lemma mullerCoeff_ge_of_range_two_le {r N k l : ℕ} (hr : 2 ≤ r) (hN : r ≤ N)
    (hk : N + r ≤ k) (hl : l ≤ N / 2) (hpar : Even (k - l - r)) :
    (((N : ℝ) + 3) / (N : ℝ)) * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))) ≤
      mullerCoeff r k l := by
  have hr1 : 1 ≤ r := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hr1.trans hN)
  rw [mullerCoeff_eq_closed hr1]
  have hcond : l + r ≤ k ∧ Even (k - l - r) := ⟨by omega, hpar⟩
  simp only [hcond]
  let f : ℕ → ℝ := fun j ↦ if j = 1 then ((N : ℝ) / 4) * ((N : ℝ) + 3) else ((N : ℝ) ^ 2 / 4)
  have hprod : ∏ j ∈ Finset.Icc 1 (r - 1), f j ≤
      ∏ j ∈ Finset.Icc 1 (r - 1),
        ((((k - l - r) / 2 + j : ℕ) : ℝ) * (((k + l - r + 2 * j + 1 : ℕ) : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by dsimp [f]; split_ifs <;> positivity) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m, hm⟩ := hpar
    have hdiv : (k - l - r) / 2 = m := by omega
    have hf1 : (N : ℝ) / 4 ≤ (((k - l - r) / 2 + j : ℕ) : ℝ) := by
      rw [hdiv]
      have hleR : (N : ℝ) ≤ 4 * ((m + j : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (m + j))
      linarith
    dsimp [f]; split_ifs with hj_one
    · subst hj_one
      have hf2 : (N : ℝ) + 3 ≤ (((k + l - r + 2 * 1 + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : N + 3 ≤ k + l - r + 2 * 1 + 1)
      exact mul_le_mul hf1 hf2 (by positivity) (by positivity)
    · have hf2 : (N : ℝ) ≤ (((k + l - r + 2 * j + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : N ≤ k + l - r + 2 * j + 1)
      exact (mul_le_mul hf1 hf2 (by positivity) (by positivity)).trans_eq' (by ring)
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hf_prod : ∏ j ∈ Finset.Icc 1 (r - 1), f j =
      (((N : ℝ) + 3) / (N : ℝ)) * ((N : ℝ) ^ 2 / 4) ^ (r - 1) := by
    rw [← Finset.mul_prod_erase (Finset.Icc 1 (r - 1)) f h1mem]
    have hrest : ∏ j ∈ (Finset.Icc 1 (r - 1)).erase 1, f j = ((N : ℝ) ^ 2 / 4) ^ (r - 2) := by
      have hcongr : ∀ j ∈ (Finset.Icc 1 (r - 1)).erase 1, f j = (N : ℝ) ^ 2 / 4 := fun j hj ↦ by
        simp only [f, (Finset.mem_erase.mp hj).1, ite_false]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem h1mem,
        Nat.card_Icc, show r - 1 + 1 - 1 - 1 = r - 2 by omega]
    rw [hrest, show f 1 = ((N : ℝ) + 3) / (N : ℝ) * ((N : ℝ) ^ 2 / 4) by
      simp only [f, ite_true]; field_simp [hN_pos.ne']]
    conv_rhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
    ring
  rw [hf_prod, div_pow, ← pow_mul, show (4 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (2 * (r - 1)) by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]] at hprod
  refine (mul_le_mul_of_nonneg_left hprod
    (by positivity : 0 ≤ 1 / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ)))).trans_eq' ?_
  rw [show 2 * r - 2 = 2 * (r - 1) by omega, show 3 * r - 3 = (r - 1) + 2 * (r - 1) by omega,
    pow_add]
  have hden : (2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ) ≠ 0 := by positivity
  have hden2 : (2 : ℝ) ^ (2 * (r - 1)) ≠ 0 := by positivity
  field_simp [hden, hden2, hN_pos.ne']

/-- **Theorem 5.3** (`\label{Th5.4}`, repaired with `hrN : r ≤ N`): for `1 ≤ r`, `1 ≤ s < ∞`,
`μ₁ > 2 * r - 1 / s + 1 / 2`, `1 ≤ p ≤ ∞`, `0 < δ`, and
`N ≥ max r ((δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)))`, the minimal `L²(Q)` Galerkin
information radius satisfies
`R^{(r,0)}_{N,\delta}(L^{\overline{\mu}}_{s,2}, L_2, \ell_p) ≥`
`\overline{\overline{c}} N^{-\mu_1 + 2r - 1/s + 1/2}`. -/
theorem le_minGalerkinRadiusL2_of_le {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) {s μ₁ : ℝ} (μ₂ : ℝ)
    (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ : 0 < δ)
    (hN_delta : (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (N : ℝ)) :
    ENNReal.ofReal (overlineC2 r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ≤
      minGalerkinRadiusL2 r N δ s μ₁ μ₂ p := by
  refine le_minGalerkinRadiusL2_of_forall_domain fun Ω hΩ ψ ↦ ?_
  obtain ⟨S', hS'_sub, hS'_card, hS'_avoid⟩ := exists_avoiding_finset (r := r) Ω hΩ
  obtain ⟨hf₁, hf₂, _, _, hg₁, hg₂, hpert₁, hpert₂, hinfo⟩ :=
    benchmark_two_point_setup (μ₂ := μ₂) hr hrN hs hμ₁ hp hδ hN_delta hS'_sub hS'_card hS'_avoid
  have hN1 : 1 ≤ N := hr.trans hrN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let a := cTilde s μ₁ * (N : ℝ) ^ (-μ₁ - 1 / s)
  let g₁ : L2Square := toL2SquareCLM (a • ∑ k ∈ S', legendreDerivTensorC r k 1)
  change HasPartialDerivL2 r _ g₁ at hg₁
  have ha_nn : 0 ≤ a := mul_nonneg (cTilde_pos s μ₁).le (Real.rpow_nonneg hN_pos.le _)
  have hg₁_eq : g₁ = a • ∑ k ∈ S', legendreDerivTensorL2 r k 1 := by
    simp [g₁, map_smul, map_sum, legendreDerivTensorL2_def]
  have hfl_g₁ : ∀ l : ℕ, flCoeff g₁ l 1 = a * (2 : ℝ) ^ r * Real.sqrt ((l : ℝ) + 1 / 2) *
      ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * mullerCoeff r k l := fun l ↦ by
    rw [hg₁_eq, flCoeff_smul, flCoeff_eq_inner, inner_sum]
    simp_rw [← flCoeff_eq_inner, flCoeff_legendreDerivTensorL2 hr _ 1 l 1, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let S₀ := S'.filter fun k ↦ (k - r) % 2 = 0
  let S₁ := S'.filter fun k ↦ (k - r) % 2 = 1
  have hpart : S₀.card + S₁.card = N := by
    have hun : S₀ ∪ S₁ = S' := Finset.ext fun k ↦ by
      by_cases hk : k ∈ S' <;> simp [S₀, S₁, hk]; omega
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    rw [← Finset.card_union_of_disjoint hdisj, hun, hS'_card]
  have hpar_ex : ∃ b : ℕ, b < 2 ∧ (N : ℝ) / 2 ≤ ((S'.filter fun k ↦ (k - r) % 2 = b).card : ℝ) := by
    by_cases h0 : N ≤ 2 * S₀.card
    · refine ⟨0, by norm_num, ?_⟩
      have h0' : (N : ℝ) ≤ 2 * (S₀.card : ℝ) := by exact_mod_cast h0
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      have h1 : (N : ℝ) ≤ 2 * (S₁.card : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * S₁.card)
      linarith
  obtain ⟨b, hb2, hb_card⟩ := hpar_ex
  let M : ℕ := if r = 1 then N else N / 2
  let Lset := (Finset.Icc 0 M).filter fun l ↦ l % 2 = b
  let S_b := S'.filter fun k ↦ (k - r) % 2 = b
  have hM1 : 1 ≤ M := by
    dsimp [M]; split_ifs with hr1; · exact hN1
    · omega
  have hL_sum : (2 * overlineC2 r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 ≤
      ∑ l ∈ Lset, (flCoeff g₁ l 1) ^ 2 := by
    let fac := if r = 1 then (1 : ℝ) else ((N : ℝ) + 3) / (N : ℝ)
    have hmull_ge : ∀ l ∈ Lset, ∀ k ∈ S_b,
        fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))) ≤
          mullerCoeff r k l := fun l hl k hk ↦ by
      have hlM : l ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
      have hlb : l % 2 = b := (Finset.mem_filter.mp hl).2
      have hkr := Finset.mem_Icc.mp (hS'_sub (Finset.mem_filter.mp hk).1)
      have hkb : (k - r) % 2 = b := (Finset.mem_filter.mp hk).2
      have hpar : Even (k - l - r) := by
        have hk_ge : l + r ≤ k := by dsimp [M] at hlM; split_ifs at hlM <;> omega
        exact ⟨(k - l - r) / 2, by omega⟩
      by_cases hr1 : r = 1
      · subst hr1
        have hlt : l < k := by dsimp [M] at hlM; omega
        have hodd : Odd (k + l) := Nat.odd_iff.mpr (by omega)
        simp only [fac, ite_true, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
          mul_one, div_one, mullerCoeff_one, hlt, hodd, and_self, le_rfl]
      · have hle2 : 2 ≤ r := by omega
        have hl_half : l ≤ N / 2 := by simpa [M, hr1] using hlM
        simpa [fac, hr1] using mullerCoeff_ge_of_range_two_le hle2 hrN hkr.1 hl_half hpar
    have hfl_sq_ge : ∀ l ∈ Lset,
        (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
          (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) ^ 2 *
          ((l : ℝ) + 1 / 2) ≤ (flCoeff g₁ l 1) ^ 2 := fun l hl ↦ by
      have hsum_k : (N : ℝ) / 2 * Real.sqrt (N : ℝ) *
          (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) ≤
          ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * mullerCoeff r k l := by
        have hsub_le : ∑ k ∈ S_b, Real.sqrt ((k : ℝ) + 1 / 2) * mullerCoeff r k l ≤
            ∑ k ∈ S', Real.sqrt ((k : ℝ) + 1 / 2) * mullerCoeff r k l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (mullerCoeff_nonneg r k l)
        refine le_trans ?_ hsub_le
        have hterm : ∀ k ∈ S_b, Real.sqrt (N : ℝ) *
            (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) ≤
            Real.sqrt ((k : ℝ) + 1 / 2) * mullerCoeff r k l := fun k hk ↦ by
          have hkr := Finset.mem_Icc.mp (hS'_sub (Finset.mem_filter.mp hk).1)
          exact mul_le_mul (Real.sqrt_le_sqrt (by
            linarith [show (N : ℝ) ≤ k by exact_mod_cast (by omega : N ≤ k)]))
            (hmull_ge l hl k hk) (by dsimp [fac]; split_ifs <;> positivity) (Real.sqrt_nonneg _)
        have hfac_nn : 0 ≤ fac * ((N : ℝ) ^ (2 * r - 2) /
            ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))) := by
          dsimp [fac]; split_ifs <;> positivity
        have hfb_card : (N : ℝ) / 2 * (Real.sqrt (N : ℝ) *
            (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) ≤
            (S_b.card : ℝ) * (Real.sqrt (N : ℝ) *
              (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) :=
          mul_le_mul_of_nonneg_right hb_card (mul_nonneg (Real.sqrt_nonneg _) hfac_nn)
        refine (hfb_card.trans_eq' (by ring)).trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm
      have hmul_le : a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
          (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) *
          Real.sqrt ((l : ℝ) + 1 / 2) ≤ flCoeff g₁ l 1 := by
        rw [hfl_g₁ l]
        refine (mul_le_mul_of_nonneg_left hsum_k (by positivity)).trans_eq' ?_
        ring
      have hsq := pow_le_pow_left₀ (by dsimp [fac]; split_ifs <;> positivity) hmul_le 2
      refine hsq.trans_eq' ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hL_ge : (N : ℝ) ^ 2 / 4 ≤ (if r = 1 then (1 : ℝ) else 4) * fac ^ 2 *
        ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) := by
      have hpar_sum := quarter_sq_le_sum_Icc_filter_mod_two b hb2 hM1
      dsimp [fac]; split_ifs with hr1
      · rw [one_pow, one_mul, one_mul]
        simpa only [Lset, M, hr1, ite_true] using hpar_sum
      · have hpar_sub : ((N / 2 : ℕ) : ℝ) ^ 2 / 4 ≤ ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) := by
          simpa only [Lset, M, hr1, ite_false] using hpar_sum
        have hM_lo : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
          have hsub_le : (N : ℝ) - 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N - 1 ≤ 2 * (N / 2))
          linarith
        have hstep : (((N : ℝ) - 1) ^ 2 / 16) ≤ ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) := by
          have : (((N : ℝ) - 1) / 2) ^ 2 / 4 = ((N : ℝ) - 1) ^ 2 / 16 := by ring
          exact this ▸ (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
            linarith) hM_lo 2) (by norm_num)).trans hpar_sub
        have hN2 : 2 ≤ N := by omega
        have halg : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 3) ^ 2 * ((N : ℝ) - 1) ^ 2 := by
          have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 3) * ((N : ℝ) - 1) := by
            have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            nlinarith
          have h2 := (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (mul_pow _ _ 2)
          rwa [← pow_mul] at h2
        have hfrac : (N : ℝ) ^ 2 / 4 ≤
            4 * (((N : ℝ) + 3) / (N : ℝ)) ^ 2 * (((N : ℝ) - 1) ^ 2 / 16) := by
          rw [div_pow, show 4 * (((N : ℝ) + 3) ^ 2 / (N : ℝ) ^ 2) * (((N : ℝ) - 1) ^ 2 / 16) =
            (((N : ℝ) + 3) ^ 2 * ((N : ℝ) - 1) ^ 2) / (4 * (N : ℝ) ^ 2) by ring,
            le_div_iff₀ (by positivity)]
          linarith [show (N : ℝ) ^ 2 / 4 * (4 * (N : ℝ) ^ 2) = (N : ℝ) ^ 4 by ring]
        exact hfrac.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
    have hsum_fac : (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
          (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) ^ 2 *
          ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) ≤ ∑ l ∈ Lset, (flCoeff g₁ l 1) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hfl_sq_ge
    refine le_trans ?_ hsum_fac
    · have hpow_alg :
          (2 * overlineC2 r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 ≤
          (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
            (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) ^ 2 *
            ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) := by
        have hLHS : (2 * overlineC2 r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 ≤
            (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) ^ 2 *
              ((N : ℝ) ^ 2 / 4) * (if r = 1 then (1 : ℝ) else 4)⁻¹ := by
          rw [overlineC2_def]
          have hpow_2 : (2 : ℝ) ^ 2 / ((2 : ℝ) ^ (3 * r - 1)) ^ 2 ≤
              (2 : ℝ) ^ (2 * r) / (4 * ((2 : ℝ) ^ (3 * r - 3)) ^ 2 * 4) *
                (if r = 1 then (1 : ℝ) else 4)⁻¹ := by
            split_ifs with hr1
            · subst hr1; norm_num
            · have hr2 : 2 ≤ r := by omega
              have hnum : (2 : ℝ) ^ 2 * (4 * ((2 : ℝ) ^ (3 * r - 3)) ^ 2 * 4 * 4) ≤
                  (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (3 * r - 1)) ^ 2 := by
                have hexp : 2 + (4 + 2 * (3 * r - 3) + 2) ≤ 2 * r + 2 * (3 * r - 1) := by omega
                calc (2 : ℝ) ^ 2 * (4 * ((2 : ℝ) ^ (3 * r - 3)) ^ 2 * 4 * 4)
                    = (2 : ℝ) ^ (2 + (4 + 2 * (3 * r - 3) + 2)) := by
                      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm (3 * r - 3) 2]
                      simp only [pow_add]; ring
                  _ ≤ (2 : ℝ) ^ (2 * r + 2 * (3 * r - 1)) :=
                      pow_le_pow_right₀ (by norm_num) hexp
                  _ = (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (3 * r - 1)) ^ 2 := by
                      rw [pow_add, ← pow_mul, mul_comm (3 * r - 1) 2]
              rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              exact hnum
          have hpow_N : ((N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 =
              ((N : ℝ) ^ (-μ₁ - 1 / s) * (N : ℝ) * Real.sqrt (N : ℝ) *
                (N : ℝ) ^ (2 * r - 2)) ^ 2 * (N : ℝ) ^ 2 := by
            have he2 : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ 2 * r)]; push_cast; ring
            have h1 : ∀ e : ℝ, ((N : ℝ) ^ e) ^ 2 = (N : ℝ) ^ (e * 2) := fun e ↦ by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
            have h2 : (N : ℝ) ^ (2 : ℕ) * (N : ℝ) * (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (5 : ℝ) := by
              rw [show (N : ℝ) ^ (2 : ℕ) * (N : ℝ) * (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (5 : ℕ) by ring,
                ← Real.rpow_natCast]; norm_num
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le,
              ← Real.rpow_natCast (N : ℝ) (2 * r - 2), he2, h1, h1, h1]
            calc (N : ℝ) ^ ((-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) * 2)
                = (N : ℝ) ^ (((-μ₁ - 1 / s) * 2 + (2 * (r : ℝ) - 2) * 2) + 5) := by
                  congr 1; ring
              _ = (N : ℝ) ^ ((-μ₁ - 1 / s) * 2) * (N : ℝ) ^ ((2 * (r : ℝ) - 2) * 2) *
                    (N : ℝ) ^ (5 : ℝ) := by
                  rw [Real.rpow_add hN_pos, Real.rpow_add hN_pos]
              _ = _ := by rw [← h2]; ring
          calc (2 * (cTilde s μ₁ / ((2 : ℝ) ^ (3 * r - 1) * ((r - 1)! : ℝ))) *
                (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2
              = cTilde s μ₁ ^ 2 / (((r - 1)! : ℝ) ^ 2) *
                  ((2 : ℝ) ^ 2 / ((2 : ℝ) ^ (3 * r - 1)) ^ 2) *
                  ((N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 := by ring
            _ ≤ cTilde s μ₁ ^ 2 / (((r - 1)! : ℝ) ^ 2) *
                  ((2 : ℝ) ^ (2 * r) / (4 * ((2 : ℝ) ^ (3 * r - 3)) ^ 2 * 4) *
                    (if r = 1 then (1 : ℝ) else 4)⁻¹) *
                  (((N : ℝ) ^ (-μ₁ - 1 / s) * (N : ℝ) * Real.sqrt (N : ℝ) *
                    (N : ℝ) ^ (2 * r - 2)) ^ 2 * (N : ℝ) ^ 2) := by
                gcongr; exact hpow_N.le
            _ = _ := by
                dsimp [a]
                rw [show (2 : ℝ) ^ (2 * r) = ((2 : ℝ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]
                ring
        refine hLHS.trans ?_
        have hRHS : (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) ^ 2 *
              ((N : ℝ) ^ 2 / 4) * (if r = 1 then (1 : ℝ) else 4)⁻¹ ≤
            (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
              (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) ^ 2 *
              ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) := by
          let cr : ℝ := if r = 1 then 1 else 4
          have hcr_ne : cr ≠ 0 := by dsimp [cr]; split_ifs <;> norm_num
          have hrew : (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
                (fac * ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ))))) ^ 2 *
                ∑ l ∈ Lset, ((l : ℝ) + 1 / 2) =
              (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
                ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) ^ 2 *
                (cr * fac ^ 2 * ∑ l ∈ Lset, ((l : ℝ) + 1 / 2)) * cr⁻¹ := by
            calc _ = (a * (2 : ℝ) ^ r * ((N : ℝ) / 2) * Real.sqrt (N : ℝ) *
                    ((N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)))) ^ 2 *
                    (fac ^ 2 * ∑ l ∈ Lset, ((l : ℝ) + 1 / 2)) * (cr * cr⁻¹) := by
                  rw [mul_inv_cancel₀ hcr_ne]; ring
              _ = _ := by ring
          change _ ≤ _
          rw [hrew]; gcongr
        exact hRHS
      exact hpow_alg
  have hnorm_ge : overlineC2 r s μ₁ * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2) ≤
      ‖g₁ - 0‖ / 2 := by
    rw [sub_zero]
    let T_L : Finset (ℕ × ℕ) := Lset.map ⟨fun l ↦ (l, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hsum_eq : ∑ l ∈ Lset, (flCoeff g₁ l 1) ^ 2 = ∑ p ∈ T_L, (flCoeff g₁ p.1 p.2) ^ 2 := by
      rw [Finset.sum_map]; rfl
    have hparseval : ∑ l ∈ Lset, (flCoeff g₁ l 1) ^ 2 ≤ ‖g₁‖ ^ 2 := by
      rw [norm_sq_eq_tsum_flCoeff_sq, hsum_eq]
      exact (summable_flCoeff_sq g₁).sum_le_tsum T_L fun _ _ ↦ sq_nonneg _
    have hsq := hL_sum.trans hparseval
    have hle := (abs_le_of_sq_le_sq' hsq (norm_nonneg g₁)).2
    linarith
  exact (ENNReal.ofReal_le_ofReal hnorm_ge).trans
    (le_algoErrorL2_of_two_point hf₁ hf₂ hg₁ hg₂ hpert₁ hpert₂ hinfo ψ)

/-! ### 5. Asymptotic Lower-Bound Transfer via Antitonicity -/

private lemma asymptotic_N_lower_transfer {r : ℕ} (hr : 1 ≤ r) {s μ₁ α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} (hβ : 0 < μ₁ - invExponent p + 1 / s) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {F : ℕ → ℝ → ℝ≥0∞}
    (hanti : ∀ ⦃δ : ℝ⦄ ⦃N K : ℕ⦄, N ≤ K → F K δ ≤ F N δ)
    (hle : ∀ ⦃δ : ℝ⦄ ⦃K : ℕ⦄, 0 < δ → r ≤ K →
      (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (K : ℝ) →
      ENNReal.ofReal (c₂ * (K : ℝ) ^ (-α)) ≤ F K δ) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        ∀ ⦃N : ℕ⦄, c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (N : ℝ) →
          ENNReal.ofReal (C * (N : ℝ) ^ (-α)) ≤ F N δ := by
  let β := μ₁ - invExponent p + 1 / s
  have hβ_eq : μ₁ + 1 / s - invExponent p = β := by dsimp [β]; ring
  change 0 < β at hβ
  let c₀ := cTilde s μ₁ ^ (1 / β)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (cTilde_pos s μ₁) _
  let C := c₂ * (max 1 ((c₀ + 1) / c₁)) ^ (-α)
  have hC_pos : 0 < C := by positivity
  let B := max (r : ℝ) (c₀ + 1)
  have hB_pos : 0 < B := lt_max_of_lt_left (by exact_mod_cast hr)
  let δ₀ := min (1 / 2 : ℝ) ((B / c₁) ^ (-β))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hB_pos hc₁) _)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ₀, ⟨hδ₀_pos, hδ₀_lt1⟩, C, hC_pos, fun δ hδ0 hδ_le N hN_lo ↦ ?_⟩
  let X := δ ^ (-1 / β)
  have hB_le : B ≤ c₁ * X := by
    have hpow : B / c₁ ≤ X := (Real.rpow_le_rpow_of_nonpos hδ0 (hδ_le.trans (min_le_right _ _))
      (div_neg_of_neg_of_pos neg_one_lt_zero hβ).le).trans_eq' (by
        rw [← Real.rpow_mul (div_pos hB_pos hc₁).le,
          show -β * (-1 / β) = 1 by field_simp [hβ.ne'], Real.rpow_one])
    exact ((div_le_iff₀ hc₁).mp hpow).trans_eq (mul_comm _ _)
  have hr_N : r ≤ N := by exact_mod_cast ((le_max_left (r : ℝ) _).trans hB_le).trans hN_lo
  let T_val := (δ / cTilde s μ₁) ^ (-1 / β)
  have hT_eq : T_val = c₀ * X := by
    dsimp [T_val, c₀, X]
    rw [div_eq_mul_inv, Real.mul_rpow hδ0.le (inv_nonneg.mpr (cTilde_pos s μ₁).le),
      ← Real.rpow_neg_one (cTilde s μ₁), ← Real.rpow_mul (cTilde_pos s μ₁).le,
      show (-1 : ℝ) * (-1 / β) = 1 / β by ring, mul_comm]
  let K := max N ⌈T_val⌉₊
  have hNK : N ≤ K := le_max_left N _
  have hrK : r ≤ K := hr_N.trans hNK
  have hKT : (δ / cTilde s μ₁) ^ (-1 / (μ₁ + 1 / s - invExponent p)) ≤ (K : ℝ) := by
    rw [hβ_eq]; exact (Nat.le_ceil T_val).trans (by exact_mod_cast le_max_right N ⌈T_val⌉₊)
  have hK_ub : (K : ℝ) ≤ max 1 ((c₀ + 1) / c₁) * (N : ℝ) := by
    dsimp only [K]; rw [Nat.cast_max]
    refine max_le
      (le_mul_of_one_le_left (Nat.cast_nonneg N) (le_max_left (1 : ℝ) ((c₀ + 1) / c₁))) ?_
    have hceil : (⌈T_val⌉₊ : ℝ) ≤ c₀ * X + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (div_pos hδ0 (cTilde_pos s μ₁)).le _)).le.trans
        (by linarith [hT_eq])
    have hX1 : 1 ≤ X := (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 (hδ_le.trans_lt hδ₀_lt1)
      (div_neg_of_neg_of_pos neg_one_lt_zero hβ)).le
    have hNX : (c₀ + 1) * X ≤ ((c₀ + 1) / c₁) * (N : ℝ) := by
      rw [show ((c₀ + 1) / c₁) * (N : ℝ) = (c₀ + 1) * ((N : ℝ) / c₁) by ring]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc₁).mpr (by linarith)) (by linarith)
    exact hceil.trans ((by nlinarith : c₀ * X + 1 ≤ (c₀ + 1) * X).trans
      (hNX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N))))
  have hK_pow : (max 1 ((c₀ + 1) / c₁)) ^ (-α) * (N : ℝ) ^ (-α) ≤ (K : ℝ) ^ (-α) := by
    rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (hr.trans hrK)) hK_ub
      (neg_nonpos.mpr hα.le)
  have hC_le : C * (N : ℝ) ^ (-α) ≤ c₂ * (K : ℝ) ^ (-α) := by
    dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK_pow hc₂.le
  exact (ENNReal.ofReal_le_ofReal hC_le).trans ((hle hδ0 hrK hKT).trans (hanti hNK))

/-- Transfers Theorem 5.1 to any lower budget sequence `c₁ * δ ^ (-1 / β) ≤ N`. -/
theorem le_minGalerkinRadiusC_of_asymptotic_N {r : ℕ} (hr : 1 ≤ r) {s μ₁ : ℝ} (μ₂ : ℝ)
    (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ₁) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        ∀ ⦃N : ℕ⦄, c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (N : ℝ) →
          ENNReal.ofReal (C * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2)) ≤
            minGalerkinRadiusC r N δ s μ₁ μ₂ p := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    have hinv1 : 1 / s ≤ 1 := div_le_self zero_le_one hs
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have hexp : -(μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) = -μ₁ + 2 * (r : ℝ) - 1 / s + 3 / 2 := by ring
  simpa only [hexp] using
    asymptotic_N_lower_transfer hr (α := μ₁ - 2 * (r : ℝ) + 1 / s - 3 / 2) (by linarith) hβ hc₁
      (half_pos (overlineC_pos r s μ₁))
      (F := fun N δ ↦ minGalerkinRadiusC r N δ s μ₁ μ₂ p)
      (fun _ _ _ hNK ↦ minGalerkinRadiusC_antitone_N hNK)
      (fun δ K hδ0 hrK hKT ↦ by
        rw [hexp]; exact le_minGalerkinRadiusC_of_le hr hrK μ₂ hs hμ₁ hp hδ0 hKT)

/-- Transfers Theorem 5.3 to any lower budget sequence `c₁ * δ ^ (-1 / β) ≤ N`. -/
theorem le_minGalerkinRadiusL2_of_asymptotic_N {r : ℕ} (hr : 1 ≤ r) {s μ₁ : ℝ} (μ₂ : ℝ)
    (hs : 1 ≤ s) (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ →
        ∀ ⦃N : ℕ⦄, c₁ * δ ^ (-1 / (μ₁ - invExponent p + 1 / s)) ≤ (N : ℝ) →
          ENNReal.ofReal (C * (N : ℝ) ^ (-μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ≤
            minGalerkinRadiusL2 r N δ s μ₁ μ₂ p := by
  have hβ : 0 < μ₁ - invExponent p + 1 / s := by
    have hinv1 : 1 / s ≤ 1 := div_le_self zero_le_one hs
    linarith [invExponent_le_one hp, show (1 : ℝ) ≤ r by exact_mod_cast hr]
  have hexp : -(μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) = -μ₁ + 2 * (r : ℝ) - 1 / s + 1 / 2 := by ring
  simpa only [hexp] using
    asymptotic_N_lower_transfer hr (α := μ₁ - 2 * (r : ℝ) + 1 / s - 1 / 2) (by linarith) hβ hc₁
      (overlineC2_pos r s μ₁)
      (F := fun N δ ↦ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p)
      (fun _ _ _ hNK ↦ minGalerkinRadiusL2_antitone_N hNK)
      (fun δ K hδ0 hrK hKT ↦ by
        rw [hexp]; exact le_minGalerkinRadiusL2_of_le hr hrK μ₂ hs hμ₁ hp hδ0 hKT)

end Papers.arxiv_2309_05425
