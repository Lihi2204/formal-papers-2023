module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.SubaddSplit
public import Papers.arxiv_2312_03076.Subadditivity
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Shot Marginal Information Bound

This module formalizes Theorem 1.7 (`lem:single-shot-marg-bound`, `main.tex:154-156`,
`subadd.tex:14-33`) of Iyer and Rao, *XOR Lemmas for Communication via Marginal Information*
(arXiv:2312.03076), reducing an $n$-fold XOR protocol distribution to a single-coordinate
protocol distribution while preserving the round count $r$ and all message alphabets $M_j$ for
$j > 1$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SingleShot

universe u

/-- **Theorem (`lem:single-shot-marg-bound`, `main.tex:154-156`, floored-log repair)**:
There is a universal constant $\Delta > 0$ such that for all $I \ge 1$, $n \ge 1$, $r \ge 1$,
and any $r$-round protocol distribution $p$ for $f^{\oplus n}$ with $p(xy) = \mu^n(xy)$ and
$\mathsf{M}_I(p, f^{\oplus n}) \le M_{\mathrm{val}}$, there exist message alphabets $M'$ with
$M'_j = M_j$ for all $j > 1$ and an $r$-round protocol distribution $p'$ for $f$ with
$p'(x_1 y_1) = \mu(x_1 y_1)$ such that
$$\mathsf{M}_I(p', f) \le \frac{M_{\mathrm{val}}}{n} +
  \Delta I \cdot \Big(1 + \log_2 \max\Big(1, \frac{M_{\mathrm{val}}}{n I}\Big)\Big).$$ -/
theorem thm_single_shot_marg_bound :
    ∃ Δ : ℝ, 0 < Δ ∧
    ∀ {X Y : Type u} [Fintype X] [Fintype Y] {n r : ℕ}, 0 < n → 0 < r →
      ∀ {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        {μ : PMF (X × Y)}
        {p : PMF ((Fin n → X) × (Fin n → Y) × Transcript M)},
        IsProtocolDist p → margXY p = prodDistPow μ n →
        ∀ (f : X → Y → Bool) {I M_val : ℝ}, 1 ≤ I → 0 ≤ M_val →
        marginalInfo I p (xorPow f n) ≤ (M_val : EReal) →
      ∃ (M' : Fin (r + 1) → Type u) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
        (p' : PMF (X × Y × Transcript M')),
        (∀ j : Fin (r + 1), 1 < j.val → M' j = M j) ∧
        IsProtocolDist p' ∧ margXY p' = μ ∧
        marginalInfo I p' f ≤
          ((M_val / n + Δ * I * (1 + Real.logb 2 (max 1 (M_val / (n * I)))) : ℝ) : EReal) := by
  -- Choose `k₀ = 2 ^ 800`, `Δ = k₀ + 12 * 800 + 12`.
  obtain ⟨k0, hk0_ge1, hlog_k0⟩ : ∃ k0 : ℝ, (1 : ℝ) ≤ k0 ∧ Real.logb 2 k0 = 800 :=
    ⟨(2 : ℝ) ^ (800 : ℝ), Real.one_le_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)⟩
  have hk0_pos : 0 < k0 := by linarith
  refine ⟨k0 + 12 * 800 + 12, by positivity, ?_⟩
  intro X Y _ _ n r hn hr M _ _ μ p hp hp_xy f I M_val hI hM_nn hM_ub
  classical
  have hI_pos : 0 < I := by linarith
  -- Strong induction on `ℓ ≥ 1`: for any `S ≥ k0 * I`, if `marginalInfo I p (xorPow f ℓ) ≤ ℓ * S +
  -- 12 * I * log₂(ℓ * S / I)`,
  -- then there is a single-shot protocol `p'` with `marginalInfo I p' f ≤ S + 12 * I * log₂(S /
  -- I)`.
  have hind : ∀ (ℓ : ℕ), 0 < ℓ →
      ∀ {M_c : Fin (r + 1) → Type u} [∀ j, Fintype (M_c j)] [∀ j, Nonempty (M_c j)]
        {p_c : PMF ((Fin ℓ → X) × (Fin ℓ → Y) × Transcript M_c)}
        (hp_c : IsProtocolDist p_c) (hp_c_xy : margXY p_c = prodDistPow μ ℓ)
        {S : ℝ} (hS : k0 * I ≤ S)
        (hM_c : marginalInfo I p_c (xorPow f ℓ) ≤
          (((ℓ : ℝ) * S + 12 * I * Real.logb 2 ((ℓ : ℝ) * S / I) : ℝ) : EReal)),
        ∃ (M' : Fin (r + 1) → Type u) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
          (p' : PMF (X × Y × Transcript M')),
          (∀ j : Fin (r + 1), 1 < j.val → M' j = M_c j) ∧
          IsProtocolDist p' ∧ margXY p' = μ ∧
          marginalInfo I p' f ≤ ((S + 12 * I * Real.logb 2 (S / I) : ℝ) : EReal) := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      intro hℓ_pos M_c _ _ p_c hp_c hp_c_xy S hS hM_c
      have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hk0_pos hI_pos) hS
      by_cases h1 : ℓ = 1
      · subst h1
        let eX : (Fin 1 → X) ≃ X := Equiv.funUnique (Fin 1) X
        let eY : (Fin 1 → Y) ≃ Y := Equiv.funUnique (Fin 1) Y
        refine ⟨M_c, inferInstance, inferInstance, mapInputs eX eY p_c,
          fun _ _ => rfl, isProtocolDist_mapInputs eX eY hp_c, ?_, ?_⟩
        · ext ⟨x, y⟩
          apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          have hXY : (margXY (mapInputs eX eY p_c) (x, y)).toReal =
              (margXY p_c (eX.symm x, eY.symm y)).toReal := by
            conv_lhs => rw [← eX.apply_symm_apply x, ← eY.apply_symm_apply y]
            rw [margXY_apply_toReal, margXY_apply_toReal]
            exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p_c _ _ _
          rw [hXY, hp_c_xy, prodDistPow_apply_toReal]
          simp [eX, eY]
        · rw [marginalInfo_mapInputs]
          have hfx : (fun (x : Fin 1 → X) (y : Fin 1 → Y) => f (eX x) (eY y)) = xorPow f 1 := by
            funext x y; simp [xorPow_eq_foldl, eX, eY]
          rw [hfx]
          simpa using hM_c
      · -- `ℓ ≥ 2`: split into `ℓ₁ = (ℓ + 1) / 2` and `ℓ₂ = ℓ / 2` with `γ = ℓ₁ / ℓ ∈ [1/3, 2/3]`.
        have hℓ2 : 2 ≤ ℓ := by omega
        let ℓ₁ : ℕ := (ℓ + 1) / 2
        let ℓ₂ : ℕ := ℓ / 2
        have hsum_ℓ : ℓ₁ + ℓ₂ = ℓ := by dsimp [ℓ₁, ℓ₂]; omega
        have hℓ₁_pos : 0 < ℓ₁ := by dsimp [ℓ₁]; omega
        have hℓ₂_pos : 0 < ℓ₂ := by dsimp [ℓ₂]; omega
        have hℓ₁_lt : ℓ₁ < ℓ := by dsimp [ℓ₁]; omega
        have hℓ₂_lt : ℓ₂ < ℓ := by dsimp [ℓ₂]; omega
        let γ : ℝ := (ℓ₁ : ℝ) / (ℓ : ℝ)
        have hγ_lo : (1 / 3 : ℝ) ≤ γ := by
          dsimp [γ]; rw [le_div_iff₀ (by positivity)]
          have hnat : ℓ ≤ 3 * ℓ₁ := by dsimp [ℓ₁]; omega
          have hreal : (ℓ : ℝ) ≤ (3 * ℓ₁ : ℕ) := by exact_mod_cast hnat
          push_cast at hreal; linarith
        have hγ_hi : γ ≤ 2 / 3 := by
          dsimp [γ]; rw [div_le_iff₀ (by positivity)]
          have : 3 * ℓ₁ ≤ 2 * ℓ := by dsimp [ℓ₁]; omega
          have h' : (3 * ℓ₁ : ℝ) ≤ (2 * ℓ : ℝ) := by exact_mod_cast this
          linarith
        have h1mγ : 1 - γ = (ℓ₂ : ℝ) / (ℓ : ℝ) := by
          dsimp [γ]
          have hsum_r : (ℓ₁ : ℝ) + (ℓ₂ : ℝ) = (ℓ : ℝ) := by exact_mod_cast hsum_ℓ
          have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
          field_simp [hℓ_ne]; linarith
        -- Build equivalences `(Fin ℓ → X) ≃ (Fin ℓ₁ → X) × (Fin ℓ₂ → X)` via `finSumFinEquiv`.
        let eFin : Fin ℓ₁ ⊕ Fin ℓ₂ ≃ Fin ℓ :=
          finSumFinEquiv.trans (Equiv.cast (congrArg Fin hsum_ℓ))
        let eX : (Fin ℓ → X) ≃ (Fin ℓ₁ → X) × (Fin ℓ₂ → X) :=
          (Equiv.arrowCongr eFin (Equiv.refl X)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ X)
        let eY : (Fin ℓ → Y) ≃ (Fin ℓ₁ → Y) × (Fin ℓ₂ → Y) :=
          (Equiv.arrowCongr eFin (Equiv.refl Y)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ Y)
        let p_split := mapInputs eX eY p_c
        have hp_split : IsProtocolDist p_split := isProtocolDist_mapInputs eX eY hp_c
        have hp_split_xy : margXY p_split =
            prodInputDist (prodDistPow μ ℓ₁) (prodDistPow μ ℓ₂) := by
          ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
          apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          have hXY : (margXY p_split ((x₁, x₂), (y₁, y₂))).toReal =
              (margXY p_c (eX.symm (x₁, x₂), eY.symm (y₁, y₂))).toReal := by
            conv_lhs => rw [← eX.apply_symm_apply (x₁, x₂), ← eY.apply_symm_apply (y₁, y₂)]
            rw [margXY_apply_toReal, margXY_apply_toReal]
            exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p_c _ _ _
          rw [hXY, hp_c_xy, prodDistPow_apply_toReal, prodInputDist_apply, ENNReal.toReal_mul,
            prodDistPow_apply_toReal, prodDistPow_apply_toReal]
          rw [← eFin.prod_comp, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hx : eX.symm (x₁, x₂) (eFin (Sum.inl i)) = x₁ i := by simp [eX]
            have hy : eY.symm (y₁, y₂) (eFin (Sum.inl i)) = y₁ i := by simp [eY]
            rw [hx, hy]
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hx : eX.symm (x₁, x₂) (eFin (Sum.inr i)) = x₂ i := by simp [eX]
            have hy : eY.symm (y₁, y₂) (eFin (Sum.inr i)) = y₂ i := by simp [eY]
            rw [hx, hy]
        have hxor_eq : (fun x y => xor (xorPow f ℓ₁ x.1 y.1) (xorPow f ℓ₂ x.2 y.2)) =
            (fun x y => xorPow f ℓ (eX.symm x) (eY.symm y)) := by
          funext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
          have hb : boolSign (xor (xorPow f ℓ₁ x₁ y₁) (xorPow f ℓ₂ x₂ y₂)) =
              boolSign (xorPow f ℓ (eX.symm (x₁, x₂)) (eY.symm (y₁, y₂))) := by
            rw [boolSign_xor, boolSign_xorPow, boolSign_xorPow, boolSign_xorPow,
              ← eFin.prod_comp, Fintype.prod_sum_type]
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_; simp [eX, eY]
            · refine Finset.prod_congr rfl fun i _ => ?_; simp [eX, eY]
          cases hL : xor (xorPow f ℓ₁ x₁ y₁) (xorPow f ℓ₂ x₂ y₂) <;>
            cases hR : xorPow f ℓ (eX.symm (x₁, x₂)) (eY.symm (y₁, y₂)) <;>
            simp [hL, hR, boolSign_eq_ite] at hb ⊢ <;> norm_num at hb
        set M_cval : ℝ := (ℓ : ℝ) * S + 12 * I * Real.logb 2 ((ℓ : ℝ) * S / I)
        have hℓS_ge : k0 ≤ (ℓ : ℝ) * S / I := by
          have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_pos
          have h2 : k0 ≤ S / I := (le_div_iff₀ hI_pos).mpr hS
          calc
            k0 ≤ S / I := h2
            _ = 1 * (S / I) := (one_mul _).symm
            _ ≤ (ℓ : ℝ) * (S / I) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (ℓ : ℝ) * S / I := by ring
        have hlog_nn : 0 ≤ Real.logb 2 ((ℓ : ℝ) * S / I) := by
          simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (hk0_ge1.trans hℓS_ge)
        have hM_cval_nn : 0 ≤ M_cval := by dsimp [M_cval]; positivity
        have hM_split : marginalInfo I p_split
            (fun x y => xor (xorPow f ℓ₁ x.1 y.1) (xorPow f ℓ₂ x.2 y.2)) ≤ (M_cval : EReal) := by
          rw [hxor_eq]
          have h1 := marginalInfo_mapInputs eX.symm eY.symm I p_split (xorPow f ℓ)
          have h2 : mapInputs eX.symm eY.symm p_split = p_c := by
            ext ⟨x, y, m⟩
            refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)).mp ?_
            conv_lhs => rw [← eX.symm_apply_apply x, ← eY.symm_apply_apply y]
            rw [mapInputs_apply, mapInputs_apply]
          rw [h2] at h1; rw [← h1]; exact hM_c
        obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_xy, hp₂_xy, hchoice⟩ :=
          thm_subadditivity hr hp_split hp_split_xy (xorPow f ℓ₁) (xorPow f ℓ₂)
            hI hγ_lo hγ_hi hM_cval_nn hM_split
        -- Arithmetic step (`subadd.tex:24-30`): for `ℓ' ∈ {ℓ₁, ℓ₂}`,
        -- `(ℓ'/ℓ) * M_cval + 3 * I * log₂(max 1 (M_cval / I)) + 754 * I ≤ ℓ' * S + 12 * I * log₂(ℓ'
        -- * S / I)`.
        have harith : ∀ (ℓ' : ℕ), 0 < ℓ' → (ℓ' : ℝ) / ℓ ≤ 2 / 3 → (1 / 3 : ℝ) ≤ (ℓ' : ℝ) / ℓ →
            ((ℓ' : ℝ) / ℓ) * M_cval + 3 * I * Real.logb 2 (max 1 (M_cval / I)) + 754 * I ≤
              (ℓ' : ℝ) * S + 12 * I * Real.logb 2 ((ℓ' : ℝ) * S / I) := by
          intro ℓ' hℓ'_pos hhi hlo
          have hℓ'_S_ge : k0 ≤ (ℓ' : ℝ) * S / I := by
            have h1 : (1 : ℝ) ≤ ℓ' := by exact_mod_cast hℓ'_pos
            calc
              k0 ≤ S / I := (le_div_iff₀ hI_pos).mpr hS
              _ = 1 * (S / I) := (one_mul _).symm
              _ ≤ (ℓ' : ℝ) * (S / I) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (ℓ' : ℝ) * S / I := by ring
          have hlog_ℓ' : 800 ≤ Real.logb 2 ((ℓ' : ℝ) * S / I) := by
            rw [← hlog_k0]
            exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hℓ'_S_ge
          -- `M_cval / I = u + 12 * log₂ u ≤ 13 * u` (since `log₂ u ≤ u` for `u ≥ 1`).
          set u : ℝ := (ℓ : ℝ) * S / I
          have hu_ge1 : 1 ≤ u := hk0_ge1.trans hℓS_ge
          have hlog_le_u : Real.logb 2 u ≤ u := by
            have h1 : Real.log u ≤ u :=
              le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
            have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have := Real.log_two_gt_d9; linarith
            rw [Real.logb]; rw [div_le_iff₀ (Real.log_pos (by norm_num))]
            -- Actually `log₂ u ≤ u` for `u ≥ 1` via `log u ≤ u - 1` and `log 2 > 1/2` gives `log₂ u
            -- ≤ 2(u-1)`;
            -- wait: even simpler, `Real.logb 2 u ≤ u` holds because `log u ≤ (1/2) * u`? Let's
            -- check:
            -- `log(u) = 2 * log(√u) ≤ 2 * (√u - 1) ≤ u / 2`? At `u = 4`: `2 * 1 = 2 ≤ 2`;
            -- `√u - 1 ≤ u/4` since `(√u - 2)² ≥ 0`! YES! `log u ≤ (u / 2)` for ALL `u > 0`, and
            -- `log 2 > 1/2`!
            have hsq : Real.sqrt u ≤ u / 4 + 1 := by
              have h0 : 0 ≤ (Real.sqrt u - 2) ^ 2 := sq_nonneg _
              have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by positivity)
              nlinarith
            have hlog_half : Real.log u ≤ u / 2 := by
              have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
                Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
              have hsq_u : (Real.sqrt u) ^ (2 : ℕ) = u := Real.sq_sqrt (by positivity)
              have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
                conv_lhs => rw [← hsq_u, Real.log_pow]
                push_cast; ring
              linarith
            calc
              Real.log u ≤ u * (1 / 2) := by linarith
              _ ≤ u * Real.log 2 := mul_le_mul_of_nonneg_left hln2 (by positivity)
          have hM_div_le : max 1 (M_cval / I) ≤ 13 * u := by
            have h1 : M_cval / I = u + 12 * Real.logb 2 u := by
              dsimp [M_cval, u]; field_simp [hI_pos.ne']
            rw [h1]; exact max_le (by linarith) (by linarith)
          have hlog_M : Real.logb 2 (max 1 (M_cval / I)) ≤ Real.logb 2 u + 4 := by
            have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hM_div_le
            have h13 : Real.logb 2 13 ≤ 4 := by
              have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
                (by norm_num : (13 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ))
              rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
            rw [Real.logb_mul (by norm_num) (by positivity)] at h1
            linarith
          have hlog_ratio : Real.logb 2 u ≤ Real.logb 2 ((ℓ' : ℝ) * S / I) + 2 := by
            have hu_eq : u = ((ℓ' : ℝ) * S / I) * ((ℓ : ℝ) / (ℓ' : ℝ)) := by
              dsimp [u]; field_simp [show (ℓ' : ℝ) ≠ 0 by positivity]
            have hrat_le : (ℓ : ℝ) / (ℓ' : ℝ) ≤ 3 := by
              rw [div_le_iff₀ (by positivity)]
              have := (le_div_iff₀ (by positivity)).mp hlo
              linarith
            have hlog3 : Real.logb 2 ((ℓ : ℝ) / (ℓ' : ℝ)) ≤ 2 := by
              have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hrat_le
              have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
                (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ))
              rw [Real.logb_rpow (by norm_num) (by norm_num)] at h2
              linarith
            rw [hu_eq, Real.logb_mul (by positivity) (by positivity)]
            linarith
          have hterm1 : ((ℓ' : ℝ) / ℓ) * M_cval ≤ (ℓ' : ℝ) * S + 8 * I * Real.logb 2 u := by
            have hrew : ((ℓ' : ℝ) / ℓ) * M_cval =
              (ℓ' : ℝ) * S + ((ℓ' : ℝ) / ℓ) * (12 * I * Real.logb 2 u) := by
              dsimp [M_cval, u]; field_simp [show (ℓ : ℝ) ≠ 0 by positivity]
            rw [hrew]
            have : ((ℓ' : ℝ) / ℓ) * (12 * I * Real.logb 2 u) ≤
              (2 / 3 : ℝ) * (12 * I * Real.logb 2 u) :=
              mul_le_mul_of_nonneg_right hhi (by positivity)
            linarith
          have hmul3 : 3 * I * Real.logb 2 (max 1 (M_cval / I)) ≤ 3 * I * (Real.logb 2 u + 4) :=
            mul_le_mul_of_nonneg_left hlog_M (by positivity)
          have hmul11 : 11 * I * Real.logb 2 u ≤ 11 * I * (Real.logb 2 ((ℓ' : ℝ) * S / I) + 2) :=
            mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
          -- `11 * 2 + 3 * 4 + 754 = 788 ≤ 800 ≤ log₂(ℓ' * S / I)`!
          nlinarith
        obtain ⟨⟨x0, y0⟩, _⟩ := μ.support_nonempty
        have : Nonempty X := ⟨x0⟩
        have : Nonempty Y := ⟨y0⟩
        have hNM1 : ∀ j, Nonempty (SplitM1 (Fin ℓ₂ → Y) M_c j) := fun j => by
          simp_rw [SplitM1_apply]; split_ifs <;> infer_instance
        have hNM2 : ∀ j, Nonempty (SplitM2 (Fin ℓ₁ → X) M_c j) := fun j => by
          simp_rw [SplitM2_apply]; split_ifs <;> infer_instance
        rcases hchoice with h1' | h2'
        · have hstep := h1'.trans (EReal.coe_le_coe_iff.mpr (harith ℓ₁ hℓ₁_pos hγ_hi hγ_lo))
          obtain ⟨M', hFM', hNM', p', hM'_eq, hp', hp'_xy, hp'_ub⟩ :=
            @ih ℓ₁ hℓ₁_lt hℓ₁_pos (SplitM1 (Fin ℓ₂ → Y) M_c) inferInstance hNM1 p₁ hp₁ hp₁_xy
              S hS hstep
          refine ⟨M', hFM', hNM', p', fun j hj => ?_, hp', hp'_xy, hp'_ub⟩
          rw [hM'_eq j hj]; simp [SplitM1_apply, show j.val ≠ 1 by omega]
        · rw [h1mγ] at h2'
          have hstep := h2'.trans (EReal.coe_le_coe_iff.mpr
            (harith ℓ₂ hℓ₂_pos (by linarith : (ℓ₂ : ℝ) / ℓ ≤ 2 / 3) (by linarith : (1 / 3 : ℝ) ≤
              (ℓ₂ : ℝ) / ℓ)))
          obtain ⟨M', hFM', hNM', p', hM'_eq, hp', hp'_xy, hp'_ub⟩ :=
            @ih ℓ₂ hℓ₂_lt hℓ₂_pos (SplitM2 (Fin ℓ₁ → X) M_c) inferInstance hNM2 p₂ hp₂ hp₂_xy
              S hS hstep
          refine ⟨M', hFM', hNM', p', fun j hj => ?_, hp', hp'_xy, hp'_ub⟩
          rw [hM'_eq j hj]; simp [SplitM2_apply, show j.val ≠ 0 by omega]
  -- Apply `hind n hn` with `S = max (M_val / n) (k0 * I)`!
  let S : ℝ := max (M_val / n) (k0 * I)
  have hS_ge : k0 * I ≤ S := le_max_right _ _
  have hM_le_nS : M_val ≤ (n : ℝ) * S := by
    have h1 : M_val / n ≤ S := le_max_left _ _
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp h1
    linarith
  have hlog_nS : 0 ≤ Real.logb 2 ((n : ℝ) * S / I) := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : k0 ≤ (n : ℝ) * S / I := by
      calc
        k0 ≤ S / I := (le_div_iff₀ hI_pos).mpr hS_ge
        _ = 1 * (S / I) := (one_mul _).symm
        _ ≤ (n : ℝ) * (S / I) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (n : ℝ) * S / I := by ring
    simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (hk0_ge1.trans h2)
  have hM_init : marginalInfo I p (xorPow f n) ≤
      (((n : ℝ) * S + 12 * I * Real.logb 2 ((n : ℝ) * S / I) : ℝ) : EReal) := by
    have hnn : 0 ≤ 12 * I * Real.logb 2 ((n : ℝ) * S / I) :=
      mul_nonneg (by positivity) hlog_nS
    exact hM_ub.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  obtain ⟨M', hFM', hNM', p', hM'_eq, hp', hp'_xy, hp'_ub⟩ := hind n hn hp hp_xy hS_ge hM_init
  refine ⟨M', hFM', hNM', p', hM'_eq, hp', hp'_xy, hp'_ub.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have hlog_max_nn : 0 ≤ Real.logb 2 (max 1 (M_val / (n * I))) := by
    simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (le_max_left (1 : ℝ) _)
  rcases le_or_gt (M_val / n) (k0 * I) with hle | hgt
  · have hS_eq : S = k0 * I := max_eq_right hle
    rw [hS_eq, show k0 * I / I = k0 by field_simp [hI_pos.ne'], hlog_k0]
    have h1 : 0 ≤ M_val / n := div_nonneg hM_nn (by positivity)
    have h2 : 0 ≤ (k0 + 12 * 800 + 12) * I * Real.logb 2 (max 1 (M_val / (n * I))) :=
      mul_nonneg (mul_nonneg (by linarith) hI_pos.le) hlog_max_nn
    linarith
  · have hS_eq : S = M_val / n := max_eq_left hgt.le
    rw [hS_eq]
    have hdiv : M_val / n / I = M_val / (n * I) := by ring
    rw [hdiv]
    have hmax : max 1 (M_val / (n * I)) = M_val / (n * I) := by
      refine max_eq_right ?_
      have h1 : k0 ≤ M_val / (n * I) := by
        rw [le_div_iff₀ (by positivity)]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hgt
        nlinarith
      exact hk0_ge1.trans h1
    rw [hmax]
    have hlog_pos : 0 ≤ Real.logb 2 (M_val / (n * I)) := by rw [← hmax]; exact hlog_max_nn
    have h1 : 12 * I * Real.logb 2 (M_val / (n * I)) ≤
        (k0 + 12 * 800 + 12) * I * (1 + Real.logb 2 (M_val / (n * I))) := by
      have h12 : 12 ≤ k0 + 12 * 800 + 12 := by linarith
      have hmul1 : 12 * (I * Real.logb 2 (M_val / (n * I))) ≤
          (k0 + 12 * 800 + 12) * (I * Real.logb 2 (M_val / (n * I))) :=
        mul_le_mul_of_nonneg_right h12 (mul_nonneg hI_pos.le hlog_pos)
      have hmul2 : 0 ≤ (k0 + 12 * 800 + 12) * I := mul_nonneg (by linarith) hI_pos.le
      nlinarith
    linarith

end SingleShot

end Papers.arxiv_2312_03076
