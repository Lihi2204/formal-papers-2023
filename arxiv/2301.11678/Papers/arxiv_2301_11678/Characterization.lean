module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11678.HosuUpdates

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Characterization of Higher-Order Secant Updates

Full equivalence of the four characterizations of the weighted Frobenius least-change higher-order
secant update (`HOSU`) in Section 4 (Theorem 4.1) of `arXiv:2301.11678v2`:

1. **Weighted Frobenius minimizer** (`IsHosuMinimizer`): `C_+ ∈ SymTensor`, `C_+[s] = C_tilde[s]`,
   minimizing `‖(C - C_bullet)[W]^p‖_F`.
2. **Explicit closed-form update** (`hosuExplicit` / `hosuExplicitVec`): alternating binomial
   outer-power sum in `v = W⁻ᵀ W⁻¹ s` and `(C_tilde - C_bullet)[s]^j`.
3. **Low-rank representation** (`IsHosuLowRankForm`, `hosuLowRankTensorVec`):
   `C_+ = C_bullet + P_sym(A ⊗ v)` for the unique symmetric `(p - 1)`-tensor `A` solving
   `P_sym(A ⊗ v)[s] = (C_tilde - C_bullet)[s]`.
4. **Recursive projection identity** (`hosuRecursive`):
   `(C_+ - C_tilde)[W]^p = (C_bullet - C_tilde)[W]^p [P]^p` where `P = scaledStepProj W s`.

Also proves the secant FTC cancellation identity (`applyVec_hosuExplicitVec`) and the `p = 2`
rank-one SR1 specialization (`hosuExplicitVec_two_sr1`).

## Main declarations

- `Papers.«arxiv-2301.11678».applyVec_hosuExplicitVec`,
  `Papers.«arxiv-2301.11678».existsUnique_hosuLowRankTensorVec`,
  `Papers.«arxiv-2301.11678».existsUnique_hosuLowRankTensor`.
- `Papers.«arxiv-2301.11678».isHosuMinimizer_iff_eq_hosuUpdate`,
  `Papers.«arxiv-2301.11678».hosuUpdate_eq_hosuRecursive`,
  `Papers.«arxiv-2301.11678».characterization_equiv`,
  `Papers.«arxiv-2301.11678».hosuExplicitVec_two_sr1`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 4 (Theorem 4.1, lines 176–292).
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### Telescoping binomial secant identity and low-rank uniqueness -/

section SecantAndLowRank

private lemma binomial_coeff_left (q k : ℕ) :
    ((Nat.choose (q + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) / ((q + 1 : ℕ) : ℝ) =
      (Nat.choose q k : ℝ) := by
  have hnat : Nat.choose (q + 1) (k + 1) * (k + 1) = (q + 1) * Nat.choose q k :=
    (Nat.add_one_mul_choose_eq q k).symm
  have hreal : (Nat.choose (q + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((q + 1 : ℕ) : ℝ) * (Nat.choose q k : ℝ) := by exact_mod_cast hnat
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  rw [hreal, mul_div_cancel_left₀ _ hq1]

private lemma binomial_coeff_right (q k : ℕ) :
    ((Nat.choose (q + 1) (k + 1) : ℝ) * ((q - k : ℕ) : ℝ)) / ((q + 1 : ℕ) : ℝ) =
      (Nat.choose q (k + 1) : ℝ) := by
  have hnat : Nat.choose (q + 1) (k + 1) * (q - k) = (q + 1) * Nat.choose q (k + 1) := by
    have h1 := Nat.add_one_mul_choose_eq q k
    have h2 := Nat.choose_succ_right_eq q k
    have h3 : (Nat.choose (q + 1) (k + 1) * (q - k)) * (k + 1) =
        ((q + 1) * Nat.choose q (k + 1)) * (k + 1) := by
      calc
        (Nat.choose (q + 1) (k + 1) * (q - k)) * (k + 1)
            = (Nat.choose (q + 1) (k + 1) * (k + 1)) * (q - k) := by ring
        _ = ((q + 1) * Nat.choose q k) * (q - k) := by rw [h1]
        _ = (q + 1) * (Nat.choose q k * (q - k)) := by ring
        _ = (q + 1) * (Nat.choose q (k + 1) * (k + 1)) := by rw [← h2]
        _ = ((q + 1) * Nat.choose q (k + 1)) * (k + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h3
  have hreal : (Nat.choose (q + 1) (k + 1) : ℝ) * ((q - k : ℕ) : ℝ) =
      ((q + 1 : ℕ) : ℝ) * (Nat.choose q (k + 1) : ℝ) := by exact_mod_cast hnat
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  rw [hreal, mul_div_cancel_left₀ _ hq1]

private theorem hosuLowRankTensorVec_secant_eq {n p : ℕ} (hp : 1 ≤ p) {B : Tensor n (p - 1)}
    (hB : IsSymmetric B) {v s : EuclideanSpace ℝ (Fin n)} (hvs : ⟪v, s⟫_ℝ ≠ 0) :
    applyVec (symmetrize (outerProd (hosuLowRankTensorVec hp B v s) (vecTensor v))) s = B := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_sub_one] at B hB ⊢
  let c : ℝ := (⟪v, s⟫_ℝ)⁻¹
  have hc_mul : c * ⟪v, s⟫_ℝ = 1 := inv_mul_cancel₀ hvs
  let term : ℕ → Tensor n q := fun k ↦
    if hk : k ≤ q then
      ((-1 : ℝ) ^ k * (Nat.choose q k : ℝ) * c ^ k) •
        castOrder (Nat.add_sub_of_le hk)
          (symmetrize (outerProd (outerPow k v) (contractVecPow B k s)))
    else 0
  have hterm_zero : term 0 = B := by
    have h0le : 0 ≤ q := Nat.zero_le q
    have h0q : 0 + (q - 0) = q := Nat.sub_zero q ▸ Nat.zero_add q
    have hsym : symmetrize (castOrder h0q (outerProd (outerPow 0 v) (contractVecPow B 0 s))) =
        B := by
      have hcast : castOrder h0q (outerProd (outerPow 0 v) (contractVecPow B 0 s)) = B := by
        rw [outerPow_zero, contractVecPow_zero, outerProd_zero_order_left h0q]
        simp [castOrder_comp]
      rw [hcast, hB.symmetrize_eq_self]
    simpa [term, h0le, ← symmetrize_castOrder] using hsym
  have hterm_succ : term (q + 1) = 0 := by simp [term]
  have htele : ∀ (k : ℕ) (hk : k ∈ Finset.range (q + 1)),
      ((-1 : ℝ) ^ ((k + 1) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * c ^ (k + 1)) •
        applyVec (castOrder (by have := Finset.mem_range.mp hk; omega : (k + 1) + (q - k) = q + 1)
          (symmetrize (outerProd (outerPow (k + 1) v) (contractVecPow B k s)))) s =
        term k - term (k + 1) := fun k hk ↦ by
    have hk_le : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk_lt : k < q
    · let b : ℕ := q - (k + 1)
      have hb_eq : q - k = b + 1 := by omega
      let B₂ : Tensor n (b + 1) := castOrder hb_eq (contractVecPow B k s)
      have hB₂_sym : IsSymmetric B₂ := (hB.contractVecPow s).castOrder hb_eq
      have hcast_eq :
          castOrder (by omega : (k + 1) + (q - k) = q + 1)
            (symmetrize (outerProd (outerPow (k + 1) v) (contractVecPow B k s))) =
          castOrder (by omega : (k + 1) + (b + 1) = q + 1)
            (symmetrize (outerProd (outerPow (k + 1) v) B₂)) := by
        dsimp only [B₂]
        rw [outerProd_castOrder_right hb_eq (by omega : (k + 1) + (q - k) = (k + 1) + (b + 1)),
          symmetrize_castOrder, castOrder_comp]
      rw [hcast_eq, applyVec_castOrder_symmetrize_outerProd (by omega : (k + 1) + (b + 1) = q + 1)
        (by omega : k + (b + 1) = q) (by omega : (k + 1) + b = q)
        (isSymmetric_outerPow v) hB₂_sym s]
      have hleft_tens :
          castOrder (by omega : k + (b + 1) = q)
            (symmetrize (outerProd (applyVec (outerPow (k + 1) v) s) B₂)) =
          ⟪v, s⟫_ℝ • castOrder (Nat.add_sub_of_le hk_le)
            (symmetrize (outerProd (outerPow k v) (contractVecPow B k s))) := by
        rw [applyVec_outerPow, outerProd_smul_left, symmetrize_smul, castOrder_smul]
        congr 1
        dsimp only [B₂]
        rw [outerProd_castOrder_right hb_eq (by omega : k + (q - k) = k + (b + 1)),
          symmetrize_castOrder, castOrder_comp]
      have hright_tens :
          castOrder (by omega : (k + 1) + b = q)
            (symmetrize (outerProd (outerPow (k + 1) v) (applyVec B₂ s))) =
          castOrder (Nat.add_sub_of_le hk_lt)
            (symmetrize (outerProd (outerPow (k + 1) v) (contractVecPow B (k + 1) s))) := by
        have hcv : applyVec B₂ s = contractVecPow B (k + 1) s :=
          applyVec_castOrder_contractVecPow hk_lt B s
        rw [hcv]
      rw [hleft_tens, hright_tens, smul_add, smul_smul, smul_smul, smul_smul]
      have hc1 : (-1 : ℝ) ^ ((k + 1) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * c ^ (k + 1) *
          ((k + 1 : ℝ) / ((q + 1 : ℕ) : ℝ)) * ⟪v, s⟫_ℝ =
          (-1 : ℝ) ^ k * (Nat.choose q k : ℝ) * c ^ k := by
        have hk_real : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        calc
          (-1 : ℝ) ^ ((k + 1) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * c ^ (k + 1) *
              ((k + 1 : ℝ) / ((q + 1 : ℕ) : ℝ)) * ⟪v, s⟫_ℝ
              = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ 2) *
                  ((Nat.choose (q + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) *
                  (c ^ k * (c * ⟪v, s⟫_ℝ)) := by
                rw [hk_real, pow_succ c k]; ring
          _ = (-1 : ℝ) ^ k * (Nat.choose q k : ℝ) * c ^ k := by
                rw [binomial_coeff_left q k, hc_mul]; ring
      have hc2 : (-1 : ℝ) ^ ((k + 1) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * c ^ (k + 1) *
          ((b + 1 : ℝ) / ((q + 1 : ℕ) : ℝ)) =
          -((-1 : ℝ) ^ (k + 1) * (Nat.choose q (k + 1) : ℝ) * c ^ (k + 1)) := by
        have hb_real : (b : ℝ) + 1 = ((q - k : ℕ) : ℝ) := by
          have hb1 : b + 1 = q - k := hb_eq.symm
          exact_mod_cast hb1
        calc
          (-1 : ℝ) ^ ((k + 1) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * c ^ (k + 1) *
              ((b + 1 : ℝ) / ((q + 1 : ℕ) : ℝ))
              = -((-1 : ℝ) ^ (k + 1) *
                  ((Nat.choose (q + 1) (k + 1) : ℝ) * ((q - k : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) *
                  c ^ (k + 1)) := by
                rw [hb_real, pow_succ (-1 : ℝ) (k + 1)]; ring
          _ = -((-1 : ℝ) ^ (k + 1) * (Nat.choose q (k + 1) : ℝ) * c ^ (k + 1)) := by
                rw [binomial_coeff_right q k]
      rw [hc1, hc2, neg_smul, ← sub_eq_add_neg]
      simp [term, hk_le, Nat.succ_le_of_lt hk_lt]
    · have hkq : k = q := by omega
      subst k
      let z0 : Fin (q - q) → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
      have hcast :
          castOrder (by omega : (q + 1) + (q - q) = q + 1)
            (symmetrize (outerProd (outerPow (q + 1) v) (contractVecPow B q s))) =
          (contractVecPow B q s z0) • outerPow (q + 1) v := by
        have h1 : outerProd (outerPow (q + 1) v) (contractVecPow B q s) =
            castOrder (by omega : q + 1 = (q + 1) + (q - q))
              ((contractVecPow B q s z0) • outerPow (q + 1) v) := by
          ext u
          simp only [outerProd_apply, castOrder_apply, smul_apply, smul_eq_mul]
          have hfun0 : (fun j : Fin (q - q) ↦ u (Fin.natAdd (q + 1) j)) = z0 :=
            funext fun j ↦ Fin.elim0 ⟨j.val, by omega⟩
          rw [mul_comm, hfun0]
          congr 3
        rw [h1, symmetrize_castOrder, castOrder_comp, castOrder_rfl, symmetrize_smul,
          (isSymmetric_outerPow v).symmetrize_eq_self]
      rw [hcast, applyVec_smul_left, applyVec_outerPow, smul_smul, smul_smul]
      have hterm_q : term q = ((-1 : ℝ) ^ q * c ^ q * (contractVecPow B q s z0)) •
          outerPow q v := by
        have hq0 : q + (q - q) = q := by omega
        have h2 : castOrder hq0
            (symmetrize (outerProd (outerPow q v) (contractVecPow B q s))) =
            (contractVecPow B q s z0) • outerPow q v := by
          have h1 : outerProd (outerPow q v) (contractVecPow B q s) =
              castOrder hq0.symm ((contractVecPow B q s z0) • outerPow q v) := by
            ext u
            simp only [outerProd_apply, castOrder_apply, smul_apply, smul_eq_mul]
            have hfun0 : (fun j : Fin (q - q) ↦ u (Fin.natAdd q j)) = z0 :=
              funext fun j ↦ Fin.elim0 ⟨j.val, by omega⟩
            rw [mul_comm, hfun0]
            congr 3
          rw [h1, symmetrize_castOrder, castOrder_comp, castOrder_rfl, symmetrize_smul,
            (isSymmetric_outerPow v).symmetrize_eq_self]
        simp only [term, le_rfl, ↓reduceDIte, Nat.choose_self, Nat.cast_one, mul_one, h2,
          smul_smul]
      rw [hterm_succ, sub_zero, hterm_q]
      congr 1
      calc
        (-1 : ℝ) ^ ((q + 1) + 1) * (Nat.choose (q + 1) (q + 1) : ℝ) * c ^ (q + 1) *
            (contractVecPow B q s z0) * ⟪v, s⟫_ℝ
            = ((-1 : ℝ) ^ q * (-1 : ℝ) ^ 2) * (c ^ q * (c * ⟪v, s⟫_ℝ)) *
                (contractVecPow B q s z0) := by
              rw [Nat.choose_self, Nat.cast_one, mul_one, pow_succ c q]; ring
        _ = (-1 : ℝ) ^ q * c ^ q * (contractVecPow B q s z0) := by
              rw [hc_mul]; ring
  rw [symmetrize_outerProd_hosuLowRankTensorVec, ← applyVecCLM_apply, map_sum]
  simp_rw [applyVecCLM_apply]
  have hsum_eq :
      (∑ j ∈ Finset.Icc 1 (q + 1),
        applyVec (((-1 : ℝ) ^ (j + 1) * (Nat.choose (q + 1) j : ℝ) * (⟪v, s⟫_ℝ)⁻¹ ^ j) •
          if hj : 1 ≤ j ∧ j ≤ q + 1 then
            castOrder (by have := hj.1; have := hj.2; omega : j + (q - (j - 1)) = q + 1)
              (symmetrize (outerProd (outerPow j v) (contractVecPow B (j - 1) s)))
          else 0) s) =
      ∑ j ∈ Finset.Icc 1 (q + 1),
        ((-1 : ℝ) ^ (j + 1) * (Nat.choose (q + 1) j : ℝ) * c ^ j) •
          (if hj : 1 ≤ j ∧ j ≤ q + 1 then
            applyVec (castOrder (by have := hj.1; have := hj.2; omega : j + (q - (j - 1)) = q + 1)
              (symmetrize (outerProd (outerPow j v) (contractVecPow B (j - 1) s)))) s
          else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_and : 1 ≤ j ∧ j ≤ q + 1 := Finset.mem_Icc.mp hj
    rw [applyVec_smul_left]
    simp only [hj_and, and_self, ↓reduceDIte]
    rfl
  rw [hsum_eq]
  have hIcc_eq : Finset.Icc 1 (q + 1) = Finset.image (· + 1) (Finset.range (q + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨hj1, hj2⟩; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega⟩
  rw [hIcc_eq, Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
  have hsum_tele :
      (∑ k ∈ Finset.range (q + 1),
        ((-1 : ℝ) ^ ((k + 1) + 1) * (Nat.choose (q + 1) (k + 1) : ℝ) * c ^ (k + 1)) •
          (if hj : 1 ≤ k + 1 ∧ k + 1 ≤ q + 1 then
            applyVec (castOrder (by have := hj.1; have := hj.2; omega :
                (k + 1) + (q - (k + 1 - 1)) = q + 1)
              (symmetrize (outerProd (outerPow (k + 1) v) (contractVecPow B (k + 1 - 1) s)))) s
          else 0)) =
      ∑ k ∈ Finset.range (q + 1), (term k - term (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hj_and : 1 ≤ k + 1 ∧ k + 1 ≤ q + 1 := ⟨by omega, by omega⟩
    simp only [hj_and, and_self, ↓reduceDIte]
    exact htele k hk
  rw [hsum_tele, Finset.sum_range_sub' term (q + 1), hterm_zero, hterm_succ, sub_zero]

/-- **Secant equation for `hosuExplicitVec`** (`work.tex:201, 277`): holds for any `v` with
`⟪v, s⟫_ℝ ≠ 0` and symmetric `C_bullet`, `C_tilde`. -/
theorem applyVec_hosuExplicitVec {n p : ℕ} (hp : 1 ≤ p) {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (hCt : IsSymmetric C_tilde)
    {v s : EuclideanSpace ℝ (Fin n)} (hvs : ⟪v, s⟫_ℝ ≠ 0) :
    applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuExplicitVec C_bullet C_tilde v s)) s =
      applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s := by
  let B := applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s
  have hB : IsSymmetric B := ((hCt.sub hCb).castOrder _).applyVec s
  rw [hosuExplicitVec_eq_lowRank hp C_bullet C_tilde v s, castOrder_add, applyVec_add_left,
    castOrder_comp, castOrder_rfl, hosuLowRankTensorVec_secant_eq hp hB hvs]
  simp only [B, castOrder_sub, applyVec_sub_left]
  abel

private lemma eq_hosuLowRankTensorVec_of_secant {n p : ℕ} (hp : 1 ≤ p) {B : Tensor n (p - 1)}
    {v s : EuclideanSpace ℝ (Fin n)} (hvs : ⟪v, s⟫_ℝ ≠ 0)
    {A : Tensor n (p - 1)} (hAsym : IsSymmetric A)
    (hAeq : applyVec (symmetrize (outerProd A (vecTensor v))) s = B) :
    A = hosuLowRankTensorVec hp B v s := by
  let S := symTensorSubmodule n (p - 1)
  have : FiniteDimensional ℝ (Tensor n (p - 1)) := finiteDimensional_tensor n (p - 1)
  have hBsym : IsSymmetric B := hAeq ▸ (isSymmetric_symmetrize _).applyVec s
  let φ : S →ₗ[ℝ] S :=
    { toFun := fun X ↦
        ⟨applyVec (symmetrize (outerProd X.1 (vecTensor v))) s,
          mem_symTensorSubmodule_iff.mpr ((isSymmetric_symmetrize _).applyVec s)⟩
      map_add' := fun X₁ X₂ ↦ by
        ext u; simp [outerProd_add_left, symmetrize_add, applyVec_add_left]
      map_smul' := fun c X ↦ by
        ext u; simp [outerProd_smul_left, symmetrize_smul, applyVec_smul_left] }
  have hsurj : Function.Surjective φ := fun Y ↦
    ⟨⟨hosuLowRankTensorVec hp Y.1 v s,
        mem_symTensorSubmodule_iff.mpr (isSymmetric_hosuLowRankTensorVec hp Y.1 v s)⟩,
      Subtype.ext (hosuLowRankTensorVec_secant_eq hp (mem_symTensorSubmodule_iff.mp Y.2) hvs)⟩
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
  have heq : φ ⟨A, mem_symTensorSubmodule_iff.mpr hAsym⟩ =
      φ ⟨hosuLowRankTensorVec hp B v s,
        mem_symTensorSubmodule_iff.mpr (isSymmetric_hosuLowRankTensorVec hp B v s)⟩ := by
    ext u; dsimp [φ]; rw [hAeq, hosuLowRankTensorVec_secant_eq hp hBsym hvs]
  exact congrArg Subtype.val (hinj heq)

/-- **Uniqueness of the low-rank `(p - 1)`-tensor factor `A`** (`work.tex:242-250`). -/
theorem existsUnique_hosuLowRankTensorVec {n p : ℕ} (hp : 1 ≤ p) {B : Tensor n (p - 1)}
    (hB : IsSymmetric B) {v s : EuclideanSpace ℝ (Fin n)} (hvs : ⟪v, s⟫_ℝ ≠ 0) :
    ∃! A : Tensor n (p - 1), IsSymmetric A ∧
      applyVec (symmetrize (outerProd A (vecTensor v))) s = B :=
  ⟨hosuLowRankTensorVec hp B v s,
    ⟨isSymmetric_hosuLowRankTensorVec hp B v s, hosuLowRankTensorVec_secant_eq hp hB hvs⟩,
    fun _ ⟨hAsym, hAeq⟩ ↦ eq_hosuLowRankTensorVec_of_secant hp hvs hAsym hAeq⟩

/-- **Uniqueness of the `(HOSU)` low-rank factor `A` in Theorem 4.1(c)**. -/
theorem existsUnique_hosuLowRankTensor {n p : ℕ} (hp : 1 ≤ p) {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (hCt : IsSymmetric C_tilde) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    ∃! A : Tensor n (p - 1), IsSymmetric A ∧
      applyVec (symmetrize (outerProd A (vecTensor (weightStepVec W s)))) s =
        applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s :=
  existsUnique_hosuLowRankTensorVec hp (((hCt.sub hCb).castOrder _).applyVec s)
    (inner_weightStepVec_pos hW hs).ne'

end SecantAndLowRank

/-! ### Characterization theorem equivalence and `p = 2` SR1 formula -/

section CharacterizationTheorem

private theorem eq_zero_of_isSymmetric_of_applyVec_eq_zero_of_orth {n p : ℕ} (hp : 1 ≤ p)
    {U : Tensor n p} (hUsym : IsSymmetric U) {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0)
    (hUsec : applyVec (castOrder (by omega : p = (p - 1) + 1) U) s = 0)
    (hUorth : ∀ u : Fin p → EuclideanSpace ℝ (Fin n), (∀ i, ⟪s, u i⟫_ℝ = 0) → U u = 0) :
    U = 0 := by
  obtain ⟨hn, Q, r, hQ_mem, hr_ne, hQe0⟩ := exists_householder_unitary_mulVec_single hs
  let k₀ : Fin n := ⟨0, hn⟩
  have hUQ : tensorMatMul U Q = 0 := by
    apply tensorToRealTensor.injective
    rw [map_zero]
    ext I
    rw [tensorToRealTensor_apply]
    change (tensorMatMul U Q) (fun j ↦ EuclideanSpace.single (I j) 1) = 0
    by_cases hzero : ∃ i₀ : Fin p, I i₀ = k₀
    · obtain ⟨i₀, hi₀⟩ := hzero
      let p0 : Fin p := ⟨0, hp⟩
      let σ : Equiv.Perm (Fin p) := Equiv.swap p0 i₀
      have hsym : tensorMatMul U Q (fun j ↦ EuclideanSpace.single (I j) 1) =
          tensorMatMul U Q ((fun j ↦ EuclideanSpace.single (I j) 1) ∘ σ) :=
        ((hUsym.tensorMatMul Q).apply_comp σ _).symm
      rw [hsym, tensorMatMul_apply]
      have h0 : Q.toEuclideanLin (((fun j ↦ EuclideanSpace.single (I j) 1) ∘ σ) p0) = r • s := by
        dsimp only [Function.comp_apply, σ]
        rw [Equiv.swap_apply_left, hi₀]
        exact hQe0
      have hcast : U (fun j ↦ Q.toEuclideanLin (((fun j ↦ EuclideanSpace.single (I j) 1) ∘ σ) j)) =
          applyVec (castOrder (by omega : p = (p - 1) + 1) U) (r • s)
            (fun j : Fin (p - 1) ↦
              Q.toEuclideanLin (((fun i ↦ EuclideanSpace.single (I i) 1) ∘ σ)
                (Fin.cast (by omega : (p - 1) + 1 = p) j.succ))) := by
        rw [applyVec_apply, castOrder_apply]
        congr 1; funext j
        rcases j with ⟨j, hj⟩
        cases j with
        | zero => simp [← h0]; rfl
        | succ k => rfl
      rw [hcast, applyVec_smul_right, hUsec, smul_zero, zero_apply]
    · push Not at hzero
      rw [tensorMatMul_apply]
      refine hUorth _ fun i ↦ ?_
      have hQTQ : Qᵀ * Q = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ_mem
      have hinner_Q : ∀ x y : EuclideanSpace ℝ (Fin n),
          ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
        rw [← inner_toEuclideanLin_transpose_left', ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same, hQTQ]; simp
      have h_e0_i : ⟪EuclideanSpace.single k₀ (1 : ℝ), EuclideanSpace.single (I i) (1 : ℝ)⟫_ℝ =
          0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single k₀]
        · simp [EuclideanSpace.single, (hzero i).symm]
        · intro b _ hb; simp [EuclideanSpace.single, hb]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      have hmul : r * ⟪s, Q.toEuclideanLin (EuclideanSpace.single (I i) 1)⟫_ℝ = 0 := by
        rw [← real_inner_smul_left, ← hQe0, hinner_Q, h_e0_i]
      exact (mul_eq_zero.mp hmul).resolve_left hr_ne
  have hQT : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ_mem
  have hrec : tensorMatMul (tensorMatMul U Q) Qᵀ = U := by
    rw [tensorMatMul_tensorMatMul, hQT, tensorMatMul_one]
  rw [← hrec, hUQ, tensorMatMul_zero_left]

/-- **Optimality of `hosuUpdate`**: `hosuUpdate C_bullet C_tilde W s` is the unique weighted
Frobenius least-change symmetric secant minimizer. -/
theorem isHosuMinimizer_iff_eq_hosuUpdate {n p : ℕ} (hp : 1 ≤ p) {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (hCt : IsSymmetric C_tilde) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (C_plus : Tensor n p) :
    IsHosuMinimizer hp C_bullet C_tilde W s C_plus ↔
      C_plus = hosuUpdate C_bullet C_tilde W s := by
  let C_exp := hosuUpdate C_bullet C_tilde W s
  have hCexp_sym : IsSymmetric C_exp := isSymmetric_hosuUpdate hCb W s
  have hCexp_sec : applyVec (castOrder (by omega : p = (p - 1) + 1) C_exp) s =
      applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s := by
    dsimp only [C_exp]
    rw [hosuUpdate_def, hosuExplicit_def]
    exact applyVec_hosuExplicitVec hp hCb hCt (inner_weightStepVec_pos hW hs).ne'
  have hpyth : ∀ C : Tensor n p, IsSymmetric C →
      applyVec (castOrder (by omega : p = (p - 1) + 1) C) s =
        applyVec (castOrder (by omega : p = (p - 1) + 1) C_tilde) s →
      frobNorm (tensorMatMul (C - C_bullet) W) ^ 2 =
        frobNorm (tensorMatMul (C_exp - C_bullet) W) ^ 2 +
          frobNorm (tensorMatMul (C - C_exp) W) ^ 2 := fun C hCsym hCsec ↦ by
    let B := applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s
    let A := hosuLowRankTensorVec hp B (weightStepVec W s) s
    have hlow : C_exp - C_bullet =
        castOrder (by omega : (p - 1) + 1 = p)
          (symmetrize (outerProd A (vecTensor (weightStepVec W s)))) := by
      dsimp only [C_exp]
      rw [hosuUpdate_def, hosuExplicit_def,
        hosuExplicitVec_eq_lowRank hp C_bullet C_tilde (weightStepVec W s) s, add_sub_cancel_left]
    have horth : frobInner (tensorMatMul (C_exp - C_bullet) W) (tensorMatMul (C - C_exp) W) =
        0 := by
      have hW_exp : tensorMatMul (C_exp - C_bullet) W =
          castOrder (by omega : (p - 1) + 1 = p)
            (symmetrize (outerProd (tensorMatMul A W) (vecTensor (W⁻¹.toEuclideanLin s)))) := by
        rw [hlow, ← castOrder_tensorMatMul, ← symmetrize_tensorMatMul, tensorMatMul_outerProd,
          tensorMatMul_vecTensor, transpose_toEuclideanLin_weightStepVec hW s]
      have hW_diff_sec :
          applyVec (castOrder (by omega : p = (p - 1) + 1) (tensorMatMul (C - C_exp) W))
            (W⁻¹.toEuclideanLin s) = 0 := by
        rw [applyVec_castOrder_tensorMatMul, toEuclideanLin_mul_inv' hW s, castOrder_sub,
          applyVec_sub_left, hCsec, hCexp_sec, sub_self, tensorMatMul_zero_left]
      rw [frobInner_comm, hW_exp, ← frobInner_castOrder (by omega : p = (p - 1) + 1),
        castOrder_comp, castOrder_rfl,
        frobInner_symmetrize_outerProd_vecTensor
          ((hCsym.sub hCexp_sym).tensorMatMul W |>.castOrder _)
          (tensorMatMul A W) (W⁻¹.toEuclideanLin s),
        hW_diff_sec, frobInner_zero_left]
    have hsplit : tensorMatMul (C - C_bullet) W =
        tensorMatMul (C_exp - C_bullet) W + tensorMatMul (C - C_exp) W := by
      rw [← tensorMatMul_add]; congr 1; abel
    rw [hsplit, frobNorm_add_sq, horth, mul_zero, add_zero]
  rw [isHosuMinimizer_iff]
  constructor
  · intro ⟨hCsym, hCsec, hCmin⟩
    have hle := hCmin C_exp hCexp_sym hCexp_sec
    have hsq_le : frobNorm (tensorMatMul (C_exp - C_bullet) W) ^ 2 +
        frobNorm (tensorMatMul (C_plus - C_exp) W) ^ 2 ≤
        frobNorm (tensorMatMul (C_exp - C_bullet) W) ^ 2 := by
      rw [← hpyth C_plus hCsym hCsec]
      exact pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
    have hdiff0 : frobNorm (tensorMatMul (C_plus - C_exp) W) = 0 := by
      have hsq0 : frobNorm (tensorMatMul (C_plus - C_exp) W) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    rw [frobNorm_eq_zero] at hdiff0
    have hrec := congrArg (fun X ↦ tensorMatMul X W⁻¹) hdiff0
    rw [tensorMatMul_tensorMatMul, Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW),
      tensorMatMul_one, tensorMatMul_zero_left] at hrec
    exact sub_eq_zero.mp hrec
  · rintro rfl
    refine ⟨hCexp_sym, hCexp_sec, fun C hCsym hCsec ↦ ?_⟩
    refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
    rw [hpyth C hCsym hCsec]
    linarith [sq_nonneg (frobNorm (tensorMatMul (C - C_exp) W))]

/-- **Recursive projection identity**: `hosuUpdate C_bullet C_tilde W s = hosuRecursive C_bullet
C_tilde W s` for symmetric inputs and nonsingular `W`. -/
theorem hosuUpdate_eq_hosuRecursive {n p : ℕ} {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (hCt : IsSymmetric C_tilde) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (s : EuclideanSpace ℝ (Fin n)) :
    hosuUpdate C_bullet C_tilde W s = hosuRecursive C_bullet C_tilde W s := by
  by_cases hs : s = 0
  · subst hs; rw [hosuUpdate_def, hosuExplicit_zero_right, hosuRecursive_zero_right _ _ hW]
  cases p with
  | zero =>
    ext u
    rw [hosuUpdate_def, hosuExplicit_def, hosuExplicitVec_def, hosuRecursive_def]
    simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, add_zero, add_apply,
      tensorMatMul_apply, sub_apply]
    have hfun : (fun i : Fin 0 ↦ (conjStepProj W s).toEuclideanLin (u i)) = u :=
      Subsingleton.elim _ u
    rw [hfun]; ring
  | succ q =>
    let C_exp := hosuUpdate C_bullet C_tilde W s
    let C_rec := hosuRecursive C_bullet C_tilde W s
    let r_vec := W⁻¹.toEuclideanLin s
    have hr_ne : r_vec ≠ 0 := fun h0 ↦ hs <| by
      rw [← toEuclideanLin_mul_inv' hW s, show W⁻¹.toEuclideanLin s = 0 from h0, map_zero]
    let U := tensorMatMul (C_rec - C_exp) W
    have hUsym : IsSymmetric U :=
      ((isSymmetric_hosuRecursive hCb hCt W s).sub
        (isSymmetric_hosuUpdate hCb W s)).tensorMatMul W
    have hCrec_sec : applyVec C_rec s = applyVec C_tilde s := by
      dsimp only [C_rec]
      rw [hosuRecursive_def, applyVec_add_left, applyVec_tensorMatMul,
        conjStepProj_toEuclideanLin_self hW s, applyVec_zero_right,
        tensorMatMul_zero_left, add_zero]
    have hCexp_sec : applyVec C_exp s = applyVec C_tilde s := by
      dsimp only [C_exp]
      rw [hosuUpdate_def, hosuExplicit_def]
      simpa using applyVec_hosuExplicitVec (Nat.succ_pos q) hCb hCt
        (inner_weightStepVec_pos hW hs).ne'
    have hUsec : applyVec (castOrder rfl U) r_vec = 0 := by
      rw [castOrder_rfl, show U = tensorMatMul (C_rec - C_exp) W from rfl,
        applyVec_tensorMatMul, toEuclideanLin_mul_inv' hW s, applyVec_sub_left,
        hCrec_sec, hCexp_sec, sub_self, tensorMatMul_zero_left]
    have hUorth : ∀ u : Fin (q + 1) → EuclideanSpace ℝ (Fin n),
        (∀ i, ⟪r_vec, u i⟫_ℝ = 0) → U u = 0 := fun u hu ↦ by
      have hrec_diff : tensorMatMul (C_rec - C_bullet) W u = 0 := by
        have hdecomp : tensorMatMul (C_rec - C_bullet) W =
            tensorMatMul (C_tilde - C_bullet) W -
              tensorMatMul (tensorMatMul (C_tilde - C_bullet) W) (scaledStepProj W s) := by
          dsimp only [C_rec]
          rw [hosuRecursive_def,
            show C_tilde + tensorMatMul (C_bullet - C_tilde) (conjStepProj W s) - C_bullet =
              (C_tilde - C_bullet) - tensorMatMul (C_tilde - C_bullet) (conjStepProj W s) by
            rw [show C_bullet - C_tilde = -(C_tilde - C_bullet) by abel, tensorMatMul_neg]; abel,
            tensorMatMul_sub, tensorMatMul_tensorMatMul, tensorMatMul_tensorMatMul,
            conjStepProj_def, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.nonsing_inv_mul W (W.isUnit_iff_isUnit_det.mp hW), Matrix.mul_one]
        rw [hdecomp, sub_apply, tensorMatMul_apply (T := tensorMatMul _ W)]
        have hproj : (fun i : Fin (q + 1) ↦ (scaledStepProj W s).toEuclideanLin (u i)) = u :=
          funext fun i ↦ by
            rw [scaledStepProj_def]
            exact orthComplProj_toEuclideanLin_of_inner_eq_zero (hu i)
        rw [hproj, sub_self]
      have hexp_diff : tensorMatMul (C_exp - C_bullet) W u = 0 := by
        dsimp only [C_exp]
        rw [hosuUpdate_def, hosuExplicit_def, tensorMatMul_apply]
        refine hosuExplicitVec_apply_of_orth C_bullet C_tilde (weightStepVec W s) s
          fun i ↦ ?_
        rw [← inner_toEuclideanLin_transpose_left', transpose_toEuclideanLin_weightStepVec hW s]
        exact hu i
      have hU_eq : U = tensorMatMul (C_rec - C_bullet) W - tensorMatMul (C_exp - C_bullet) W := by
        dsimp only [U]
        rw [← tensorMatMul_sub]; congr 1
        exact (sub_sub_sub_cancel_right C_rec C_exp C_bullet).symm
      rw [hU_eq, sub_apply, hrec_diff, hexp_diff, sub_zero]
    have hU0 : U = 0 :=
      eq_zero_of_isSymmetric_of_applyVec_eq_zero_of_orth (Nat.succ_pos q) hUsym hr_ne hUsec hUorth
    have hdiff0 := congrArg (fun X ↦ tensorMatMul X W⁻¹) hU0
    rw [show U = tensorMatMul (C_rec - C_exp) W from rfl, tensorMatMul_tensorMatMul,
      Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW), tensorMatMul_one,
      tensorMatMul_zero_left] at hdiff0
    exact (sub_eq_zero.mp hdiff0).symm

/-- **Main Characterization Theorem (Theorem 4.1, `work.tex:176-186`)**:
for `1 ≤ p`, symmetric `C_bullet` and `C_tilde`, nonsingular `W`, and nonzero `s`, all four
characterizations (a) weighted Frobenius minimization, (b) explicit sum formula, (c) symmetric
low-rank representation, and (d) recursive `scaledStepProj` identity uniquely characterize
`C_plus = hosuUpdate C_bullet C_tilde W s`. -/
theorem characterization_equiv {n p : ℕ} (hp : 1 ≤ p) {C_bullet C_tilde : Tensor n p}
    (hCb : IsSymmetric C_bullet) (hCt : IsSymmetric C_tilde) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (C_plus : Tensor n p) :
    (IsHosuMinimizer hp C_bullet C_tilde W s C_plus ↔ C_plus = hosuUpdate C_bullet C_tilde W s) ∧
    (C_plus = hosuExplicit C_bullet C_tilde W s ↔ C_plus = hosuUpdate C_bullet C_tilde W s) ∧
    (IsHosuLowRankForm hp C_bullet C_tilde W s C_plus ↔ C_plus = hosuUpdate C_bullet C_tilde W s) ∧
    (tensorMatMul (C_plus - C_tilde) W =
      tensorMatMul (tensorMatMul (C_bullet - C_tilde) W) (scaledStepProj W s) ↔
        C_plus = hosuUpdate C_bullet C_tilde W s) := by
  have h1 := isHosuMinimizer_iff_eq_hosuUpdate hp hCb hCt hW hs C_plus
  have h2 : C_plus = hosuExplicit C_bullet C_tilde W s ↔
      C_plus = hosuUpdate C_bullet C_tilde W s := by
    rw [hosuUpdate_def]
  have hvs : ⟪weightStepVec W s, s⟫_ℝ ≠ 0 := (inner_weightStepVec_pos hW hs).ne'
  let B := applyVec (castOrder (by omega : p = (p - 1) + 1) (C_tilde - C_bullet)) s
  have hB : IsSymmetric B := ((hCt.sub hCb).castOrder _).applyVec s
  have h3 : IsHosuLowRankForm hp C_bullet C_tilde W s C_plus ↔
      C_plus = hosuUpdate C_bullet C_tilde W s := by
    rw [isHosuLowRankForm_iff]
    constructor
    · rintro ⟨A, hAsym, rfl, hAsec⟩
      have hA_eq := eq_hosuLowRankTensorVec_of_secant hp hvs hAsym hAsec
      rw [hA_eq, hosuUpdate_def, hosuExplicit_def]
      exact (hosuExplicitVec_eq_lowRank hp C_bullet C_tilde (weightStepVec W s) s).symm
    · rintro rfl
      refine ⟨hosuLowRankTensorVec hp B (weightStepVec W s) s,
        isSymmetric_hosuLowRankTensorVec hp B (weightStepVec W s) s, ?_, ?_⟩
      · rw [hosuUpdate_def, hosuExplicit_def]
        exact hosuExplicitVec_eq_lowRank hp C_bullet C_tilde (weightStepVec W s) s
      · exact hosuLowRankTensorVec_secant_eq hp hB hvs
  have h4 : tensorMatMul (C_plus - C_tilde) W =
      tensorMatMul (tensorMatMul (C_bullet - C_tilde) W) (scaledStepProj W s) ↔
        C_plus = hosuUpdate C_bullet C_tilde W s := by
    have hrec_eq : hosuRecursive C_bullet C_tilde W s = hosuUpdate C_bullet C_tilde W s :=
      (hosuUpdate_eq_hosuRecursive hCb hCt hW s).symm
    rw [← hrec_eq]
    constructor
    · intro hmat
      have hinv := congrArg (fun X ↦ tensorMatMul X W⁻¹) hmat
      rw [tensorMatMul_tensorMatMul, Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hW),
        tensorMatMul_one, tensorMatMul_tensorMatMul, tensorMatMul_tensorMatMul,
        ← Matrix.mul_assoc, ← conjStepProj_def] at hinv
      calc
        C_plus = C_tilde + (C_plus - C_tilde) := by abel
        _ = hosuRecursive C_bullet C_tilde W s := by rw [hinv, hosuRecursive_def]
    · rintro rfl
      rw [hosuRecursive_def, add_sub_cancel_left, tensorMatMul_tensorMatMul,
        tensorMatMul_tensorMatMul, conjStepProj_def, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul W (W.isUnit_iff_isUnit_det.mp hW), Matrix.mul_one]
  exact ⟨h1, h2, h3, h4⟩

/-- **`p = 2` SR1 recovery (`work.tex:291`)**: when `p = 2`, `applyVec (C_tilde - C_bullet) s =
vecTensor v`, and `⟪v, s⟫_ℝ ≠ 0`, `hosuExplicitVec` reduces to the rank-one SR1 update
`C_bullet + (⟪v, s⟫_ℝ)⁻¹ • outerPow 2 v`. -/
theorem hosuExplicitVec_two_sr1 {n : ℕ} (C_bullet C_tilde : Tensor n 2)
    {v s : EuclideanSpace ℝ (Fin n)} (hsec : applyVec (C_tilde - C_bullet) s = vecTensor v)
    (hvs : ⟪v, s⟫_ℝ ≠ 0) :
    hosuExplicitVec C_bullet C_tilde v s = C_bullet + (⟪v, s⟫_ℝ)⁻¹ • outerPow 2 v := by
  have h12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have houter1 : symmetrize (outerProd (outerPow 1 v) (contractVecPow (C_tilde - C_bullet) 1 s)) =
      outerPow 2 v := by
    rw [outerPow_one, contractVecPow_one, hsec]
    have hpow2 : outerProd (vecTensor v) (vecTensor v) = outerPow 2 v := by
      ext u
      simp only [outerProd_apply, vecTensor_apply, outerPow_apply, Fin.prod_univ_two]
      rfl
    rw [hpow2, (isSymmetric_outerPow v).symmetrize_eq_self]
  have hcontract2 : contractVecPow (C_tilde - C_bullet) 2 s Fin.elim0 = ⟪v, s⟫_ℝ := by
    rw [contractVecPow_apply (le_refl 2)]
    have hfun : (fun k : Fin 2 ↦ if _ : k.val < 2 then s
        else (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin n)) ⟨k.val - 2, by omega⟩) =
        fun _ ↦ s := funext fun k ↦ by simp [k.isLt]
    rw [hfun]
    have hcons : Fin.cons s (fun _ : Fin 1 ↦ s) = (fun _ : Fin 2 ↦ s) := by
      ext i; fin_cases i <;> rfl
    have hval := congrArg (fun T : Tensor n 1 ↦ T (fun _ ↦ s)) hsec
    simpa [applyVec_apply, hcons] using hval
  have houter2 :
      castOrder (by omega : 2 + (2 - 2) = 2)
        (symmetrize (outerProd (outerPow 2 v) (contractVecPow (C_tilde - C_bullet) 2 s))) =
      ⟪v, s⟫_ℝ • outerPow 2 v := by
    have h0 : 2 + 0 = 2 := by omega
    have hcast : outerProd (outerPow 2 v) (contractVecPow (C_tilde - C_bullet) 2 s) =
        castOrder h0.symm (⟪v, s⟫_ℝ • outerPow 2 v) := by
      rw [outerProd_outerPow_zero_order h0 v, hcontract2]
    rw [hcast, symmetrize_castOrder, castOrder_comp, castOrder_rfl, symmetrize_smul,
      (isSymmetric_outerPow v).symmetrize_eq_self]
  rw [hosuExplicitVec_def, h12, Finset.sum_pair (by decide)]
  simp only [Nat.reduceLeDiff, ↓reduceDIte]
  rw [show castOrder (Nat.add_sub_of_le (by decide : 1 ≤ 2))
      (symmetrize (outerProd (outerPow 1 v) (contractVecPow (C_tilde - C_bullet) 1 s))) =
      outerPow 2 v from by rw [houter1, castOrder_rfl],
    houter2, smul_smul]
  norm_num [Nat.choose]
  have hcoeff : -(((⟪v, s⟫_ℝ ^ 2)⁻¹ * ⟪v, s⟫_ℝ)) • outerPow 2 v =
      -(⟪v, s⟫_ℝ)⁻¹ • outerPow 2 v := by
    congr 1; field_simp [hvs]
  rw [← neg_smul, hcoeff, ← add_smul]
  congr 1
  field_simp [hvs]; ring

end CharacterizationTheorem

end Papers.arxiv_2301_11678
