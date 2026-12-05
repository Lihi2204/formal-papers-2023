module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraLLLCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clamped LLL Specification, Babai Nearest-Plane Specification, and Flatness Theorem

This module proves the full specifications of the clamped list-based LLL algorithm
(`listLLLClamped_spec`) and Babai's nearest-plane algorithm (`listNearestPlaneClamped_spec`),
together with the LLL+Babai flatness theorem (`lll_babai_flatness`) used in Lenstra's
fixed-dimension ILP algorithm.
-/

namespace Papers.arxiv_2312_01804

open Cslib.Algorithms.LatticeReduction InnerProductSpace

public section

/-! ### Complete Specification of Clamped List-Based LLL -/

/-- Exact specification of `listLLLClamped`: for any `p × p` linearly independent integer matrix
`B₀`, when `fuel ≥ p + 2 * (lllSwapBudget p (listSqNormSum p B₀) + 1)` and
`(lllMaxScalar p (max 1 (listSqNormSum p B₀))).size ≤ maxBits`, `listLLLClamped` outputs a `p × p`
`3/4`-reduced linearly independent integer basis spanning the exact same integer lattice, with
explicit polynomial potential and row-norm bounds. -/
theorem listLLLClamped_spec {p maxBits fuel : ℕ} (B_in : List (List ℤ))
    (hli₀ : LinearIndependent ℝ (listRealRows p B_in))
    (hfuel : p + 2 * (lllSwapBudget p (listSqNormSum p B_in) + 1) ≤ fuel)
    (hbits : (lllMaxScalar p (max 1 (listSqNormSum p B_in))).size ≤ maxBits) :
    let B_red := listLLLClamped maxBits p fuel B_in
    let Q₀ := max 1 (listSqNormSum p B_in) ^ (p * p)
    IsRectMat p B_red ∧
    IsReduced (3 / 4 : ℝ) (listRealRows p B_red) ∧
    LinearIndependent ℝ (listRealRows p B_red) ∧
    Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B_red.getD i.val [])) =
      Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B_in.getD i.val [])) ∧
    potential (listRealRows p B_red) ≤ (Q₀ : ℝ) ∧
    gramPrefixDet (listRealRows p B_red) p ≤ (Q₀ : ℝ) ∧
    ∀ i : Fin p, ‖listRealRows p B_red i‖ ^ 2 ≤ (p : ℝ) * (Q₀ : ℝ) := by
  set S₀ := max 1 (listSqNormSum p B_in)
  set Q₀ := S₀ ^ (p * p)
  set M_top := p * Q₀ + S₀
  set α := 3 * (p + 1) * Q₀ ^ 2
  set R_max := α ^ p * M_top
  have hS0 : 1 ≤ S₀ := le_max_left 1 _
  have hQ0 : 1 ≤ Q₀ := one_le_pow₀ hS0
  have hMtop : 1 ≤ M_top := by omega
  have hα1 : 1 ≤ α := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos p)) (one_le_pow₀ hQ0)
  have hR_bits : R_max.size ≤ maxBits := by
    have hle : R_max ≤ lllMaxScalar p S₀ := by
      rw [lllMaxScalar_eq]; dsimp only
      calc R_max ≤ R_max ^ 2 := Nat.le_self_pow two_ne_zero _
        _ ≤ Q₀ * R_max ^ 2 := Nat.le_mul_of_pos_left _ hQ0
    exact le_trans (Nat.size_le_size hle) hbits
  have hQ0_pot0 : potential (listRealRows p B_in) ≤ (Q₀ : ℝ) := by
    have h1 := potential_le (B := (S₀ : ℝ)) (fun i =>
      le_trans (norm_sq_listRealRows_le p B_in i) (by exact_mod_cast le_max_right 1 _))
    have hexp : p * (p - 1) / 2 ≤ p * p :=
      le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left p (Nat.sub_le p 1))
    exact le_trans h1 (by exact_mod_cast Nat.pow_le_pow_right hS0 hexp)
  have hQ0_dp0 : gramPrefixDet (listRealRows p B_in) p ≤ (Q₀ : ℝ) := by
    have h1 := gramPrefixDet_le (B := (S₀ : ℝ)) (fun i =>
      le_trans (norm_sq_listRealRows_le p B_in i) (by exact_mod_cast le_max_right 1 _)) le_rfl
    have hexp : p ≤ p * p := by
      cases p with
      | zero => simp
      | succ p' => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos p')
    exact le_trans h1 (by exact_mod_cast Nat.pow_le_pow_right hS0 hexp)
  have hpot_lt0 : potential (listRealRows p B_in) <
      (((3 / 4 : ℚ) : ℝ))⁻¹ ^ (lllSwapBudget p (listSqNormSum p B_in) + 1) := by
    have hgt : (1 : ℝ) < (((3 / 4 : ℚ) : ℝ))⁻¹ := by norm_num
    have h2 : (listSqNormSum p B_in : ℝ) ≤ 2 ^ ((listSqNormSum p B_in).size + 1) := by
      have hlt : listSqNormSum p B_in < 2 ^ (listSqNormSum p B_in).size := Nat.size_le.mp le_rfl
      have hle : listSqNormSum p B_in ≤ 2 ^ ((listSqNormSum p B_in).size + 1) :=
        le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      exact_mod_cast hle
    have h3 : (2 : ℝ) ≤ (((3 / 4 : ℚ) : ℝ))⁻¹ ^ 3 := by norm_num
    calc potential (listRealRows p B_in)
        ≤ (listSqNormSum p B_in : ℝ) ^ (p * (p - 1) / 2) :=
          potential_le (norm_sq_listRealRows_le p B_in)
      _ ≤ ((2 : ℝ) ^ ((listSqNormSum p B_in).size + 1)) ^ (p * (p - 1) / 2) := by gcongr
      _ ≤ (((((3 / 4 : ℚ) : ℝ))⁻¹ ^ 3) ^ ((listSqNormSum p B_in).size + 1)) ^
            (p * (p - 1) / 2) := by gcongr
      _ = (((3 / 4 : ℚ) : ℝ))⁻¹ ^ lllSwapBudget p (listSqNormSum p B_in) := by
          rw [← pow_mul, ← pow_mul, lllSwapBudget_eq, mul_assoc]
      _ < (((3 / 4 : ℚ) : ℝ))⁻¹ ^ (lllSwapBudget p (listSqNormSum p B_in) + 1) :=
          pow_lt_pow_right₀ hgt (Nat.lt_succ_self _)
  -- Loop invariant with swap counter `s`:
  let LLLInv (B : List (List ℤ)) (k s : ℕ) : Prop :=
    IsRectMat p B ∧
    LinearIndependent ℝ (listRealRows p B) ∧
    PrefixReducedAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B) k ∧
    Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B.getD i.val [])) =
      Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B_in.getD i.val [])) ∧
    potential (listRealRows p B) < (((3 / 4 : ℚ) : ℝ))⁻¹ ^ s ∧
    potential (listRealRows p B) ≤ (Q₀ : ℝ) ∧
    gramPrefixDet (listRealRows p B) p ≤ (Q₀ : ℝ) ∧
    (∀ i : Fin p, i.val ≠ k → ‖listRealRows p B i‖ ^ 2 ≤ (M_top : ℝ)) ∧
    (∀ hk : k < p, ‖listRealRows p B ⟨k, hk⟩‖ ≤ (α : ℝ) ^ (p - k) * (M_top : ℝ))
  have hnorm_of_inv : ∀ {B k s}, LLLInv B k s →
      ∀ i : Fin p, ‖listRealRows p B i‖ ≤ (R_max : ℝ) := by
    intro B k s hinv i
    obtain ⟨_, _, _, _, _, _, _, hne, hact⟩ := hinv
    by_cases hik : i.val = k
    · have hk : k < p := hik ▸ i.isLt
      have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
      rw [hi_eq]
      have hpow : (α : ℝ) ^ (p - k) ≤ (α : ℝ) ^ p :=
        pow_le_pow_right₀ (by exact_mod_cast hα1) (Nat.sub_le p k)
      calc ‖listRealRows p B ⟨k, hk⟩‖ ≤ (α : ℝ) ^ (p - k) * (M_top : ℝ) := hact hk
        _ ≤ (α : ℝ) ^ p * (M_top : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (R_max : ℝ) := by push_cast [R_max]; rfl
    · have h1 := hne i hik
      have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
      have hle_M : ‖listRealRows p B i‖ ≤ (M_top : ℝ) := by
        nlinarith [norm_nonneg (listRealRows p B i)]
      exact le_trans hle_M (by exact_mod_cast Nat.le_mul_of_pos_left M_top (one_le_pow₀ hα1))
  -- Clamped `listReduceRowClamped` invariant on row `k` against `k - 2, ..., 0`:
  have hredRow_spec : ∀ {G : List (List ℚ)} {B₁ : List (List ℤ)} (k : ℕ) (hk : k < p) (hk0 : 0 < k),
      IsRectMat p B₁ →
      (∀ l : Fin p, ratToEuclidean (fun m : Fin p => (G.getD l.val []).getD m.val 0) =
        gramSchmidt ℝ (listRealRows p B₁) l) →
      LinearIndependent ℝ (listRealRows p B₁) →
      PrefixReducedAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B₁) k →
      potential (listRealRows p B₁) ≤ (Q₀ : ℝ) →
      gramPrefixDet (listRealRows p B₁) p ≤ (Q₀ : ℝ) →
      (∀ i : Fin p, i.val ≠ k → ‖listRealRows p B₁ i‖ ^ 2 ≤ (M_top : ℝ)) →
      ‖listRealRows p B₁ ⟨k, hk⟩‖ ≤ (α : ℝ) ^ (p - (k - 1)) * (M_top : ℝ) →
      let B' := listReduceRowClamped maxBits p G k (k - 1) B₁
      IsRectMat p B' ∧
      gramSchmidt ℝ (listRealRows p B') = gramSchmidt ℝ (listRealRows p B₁) ∧
      potential (listRealRows p B') = potential (listRealRows p B₁) ∧
      LinearIndependent ℝ (listRealRows p B') ∧
      Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B'.getD i.val [])) =
        Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B₁.getD i.val [])) ∧
      (∀ i : Fin p, i ≠ ⟨k, hk⟩ →
        intVecOfList p (B'.getD i.val []) = intVecOfList p (B₁.getD i.val [])) ∧
      (∀ l : Fin p, l.val < k - 1 → |gramSchmidtCoeff ℝ (listRealRows p B') ⟨k, hk⟩ l| ≤ 1 / 2) ∧
      gramSchmidtCoeff ℝ (listRealRows p B') ⟨k, hk⟩ ⟨k - 1, by omega⟩ =
        gramSchmidtCoeff ℝ (listRealRows p B₁) ⟨k, hk⟩ ⟨k - 1, by omega⟩ ∧
      ∀ i : Fin p, ‖listRealRows p B' i‖ ≤ (R_max : ℝ) := by
    intro G B₁ k hk hk0 hrect₁ hG₁ hli₁ hpre₁ hpot₁ hdp₁ hne₁ hact₁
    have hgo : ∀ s ≤ k - 1,
        let Bs := (List.range s).foldl (listReduceRowStepClamped maxBits p G k (k - 1)) B₁
        IsRectMat p Bs ∧
        gramSchmidt ℝ (listRealRows p Bs) = gramSchmidt ℝ (listRealRows p B₁) ∧
        potential (listRealRows p Bs) = potential (listRealRows p B₁) ∧
        LinearIndependent ℝ (listRealRows p Bs) ∧
        Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (Bs.getD i.val [])) =
          Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B₁.getD i.val [])) ∧
        (∀ i : Fin p, i ≠ ⟨k, hk⟩ →
          intVecOfList p (Bs.getD i.val []) = intVecOfList p (B₁.getD i.val [])) ∧
        (∀ l : Fin p, k - 1 - s ≤ l.val → l.val < k - 1 →
          |gramSchmidtCoeff ℝ (listRealRows p Bs) ⟨k, hk⟩ l| ≤ 1 / 2) ∧
        gramSchmidtCoeff ℝ (listRealRows p Bs) ⟨k, hk⟩ ⟨k - 1, by omega⟩ =
          gramSchmidtCoeff ℝ (listRealRows p B₁) ⟨k, hk⟩ ⟨k - 1, by omega⟩ ∧
        ‖listRealRows p Bs ⟨k, hk⟩‖ ≤ (α : ℝ) ^ (p - (k - 1) + s) * (M_top : ℝ) := by
      intro s hs
      induction s with
      | zero =>
        exact ⟨hrect₁, rfl, rfl, hli₁, rfl, fun _ _ => rfl, fun l h1 h2 => by omega, rfl,
          by simpa using hact₁⟩
      | succ s ih =>
        obtain ⟨hrect_s, hgs_s, hpot_s, hli_s, hspan_s, hrows_s, hmu_s, hkm1_s, hact_s⟩ :=
          ih (by omega)
        set Bs := (List.range s).foldl (listReduceRowStepClamped maxBits p G k (k - 1)) B₁
        have hj_lt : k - 1 - 1 - s < p := by omega
        let jFin : Fin p := ⟨k - 1 - 1 - s, hj_lt⟩
        have hjk : jFin < ⟨k, hk⟩ := Fin.lt_def.mpr (by dsimp [jFin]; omega)
        have hG_s : ∀ l : Fin p, ratToEuclidean (fun m : Fin p => (G.getD l.val []).getD m.val 0) =
            gramSchmidt ℝ (listRealRows p Bs) l := fun l => (hG₁ l).trans (congrFun hgs_s.symm l)
        set Bs' := listReduceStep p G Bs k (k - 1 - 1 - s)
        have hBs'_real : listRealRows p Bs' = Function.update (listRealRows p Bs) ⟨k, hk⟩
            (listRealRows p Bs ⟨k, hk⟩ -
              round (gramSchmidtCoeff ℝ (listRealRows p Bs) ⟨k, hk⟩ jFin) •
                listRealRows p Bs jFin) :=
          listReduceStep_realRows hG_s ⟨k, hk⟩ jFin
        have hstep : IsSizeStep (listRealRows p Bs) (listRealRows p Bs') :=
          ⟨⟨k, hk⟩, jFin, hjk, _, hBs'_real⟩
        have hdp_s : gramPrefixDet (listRealRows p Bs) p ≤ (Q₀ : ℝ) := by
          have : gramPrefixDet (listRealRows p Bs) p = gramPrefixDet (listRealRows p B₁) p := by
            simp only [gramPrefixDet, hgs_s]
          rw [this]; exact hdp₁
        have hBs_norm : ∀ i : Fin p, ‖listRealRows p Bs i‖ ≤ (R_max : ℝ) := by
          intro i
          by_cases hik : i = ⟨k, hk⟩
          · subst hik
            have hpow : (α : ℝ) ^ (p - (k - 1) + s) ≤ (α : ℝ) ^ p :=
              pow_le_pow_right₀ (by exact_mod_cast hα1) (by omega)
            calc ‖listRealRows p Bs ⟨k, hk⟩‖
                ≤ (α : ℝ) ^ (p - (k - 1) + s) * (M_top : ℝ) := hact_s
              _ ≤ (α : ℝ) ^ p * (M_top : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
              _ = (R_max : ℝ) := by push_cast [R_max]; rfl
          · have hrw : listRealRows p Bs i = listRealRows p B₁ i := by
              ext m; simp only [listRealRows_apply]
              exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hrows_s i hik) m)
            rw [hrw]
            have h1 := hne₁ i (fun hv => hik (Fin.ext hv))
            have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
            have hle_M : ‖listRealRows p B₁ i‖ ≤ (M_top : ℝ) := by
              nlinarith [norm_nonneg (listRealRows p B₁ i)]
            exact le_trans hle_M (by exact_mod_cast Nat.le_mul_of_pos_left M_top (one_le_pow₀ hα1))
        have hpre_s : PrefixReducedAt (3 / 4 : ℝ) (listRealRows p Bs) k := by
          have hq : (3 / 4 : ℝ) = ((3 / 4 : ℚ) : ℝ) := by norm_num
          rw [hq]
          exact hpre₁.congr fun i hi => by
            ext m; simp only [listRealRows_apply]
            exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hrows_s i (Fin.ne_of_lt hi)) m)
        have hbj_le : ‖listRealRows p Bs jFin‖ ^ 2 ≤ (p : ℝ) * (Q₀ : ℝ) :=
          norm_sq_of_prefixReduced hli_s (hasIntegralGram_listRealRows p Bs) (hpot_s.symm ▸ hpot₁)
            hdp_s hQ0 hpre_s (by dsimp [jFin]; omega)
        have hR1 : (1 : ℝ) ≤ (α : ℝ) ^ (p - (k - 1) + s) * (M_top : ℝ) := by
          have h1 : (1 : ℝ) ≤ (α : ℝ) ^ (p - (k - 1) + s) := one_le_pow₀ (by exact_mod_cast hα1)
          have h2 : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
          nlinarith
        have hact_next : ‖listRealRows p Bs' ⟨k, hk⟩‖ ≤
            (α : ℝ) ^ (p - (k - 1) + (s + 1)) * (M_top : ℝ) := by
          rw [hBs'_real, Function.update_self, gramSchmidtCoeff]
          have hnb := norm_sub_round_smul_le hli_s (hasIntegralGram_listRealRows p Bs)
            (hpot_s.symm ▸ hpot₁) hdp_s hQ0 jFin hbj_le (listRealRows p Bs ⟨k, hk⟩)
            ((α : ℝ) ^ (p - (k - 1) + s) * (M_top : ℝ)) hR1 hact_s
          calc ‖listRealRows p Bs ⟨k, hk⟩ - _‖
              ≤ (α : ℝ) * ((α : ℝ) ^ (p - (k - 1) + s) * (M_top : ℝ)) := hnb
            _ = (α : ℝ) ^ (p - (k - 1) + (s + 1)) * (M_top : ℝ) := by
                rw [show p - (k - 1) + (s + 1) = (p - (k - 1) + s) + 1 by omega, pow_succ]; ring
        have hBs'_norm : ∀ i : Fin p, ‖listRealRows p Bs' i‖ ≤ (R_max : ℝ) := by
          intro i
          by_cases hik : i = ⟨k, hk⟩
          · subst hik
            have hpow : (α : ℝ) ^ (p - (k - 1) + (s + 1)) ≤ (α : ℝ) ^ p :=
              pow_le_pow_right₀ (by exact_mod_cast hα1) (by omega)
            calc ‖listRealRows p Bs' ⟨k, hk⟩‖
                ≤ (α : ℝ) ^ (p - (k - 1) + (s + 1)) * (M_top : ℝ) := hact_next
              _ ≤ (α : ℝ) ^ p * (M_top : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
              _ = (R_max : ℝ) := by push_cast [R_max]; rfl
          · rw [hBs'_real, Function.update_of_ne hik]; exact hBs_norm i
        have hok_s : matIntSizeOk maxBits Bs = true :=
          matIntSizeOk_of_norm_bound hrect_s hBs_norm hR_bits
        have hrect_s' : IsRectMat p Bs' := listSubRow_rect hrect_s _ _ _
        have hok_s' : matIntSizeOk maxBits Bs' = true :=
          matIntSizeOk_of_norm_bound hrect_s' hBs'_norm hR_bits
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [listReduceRowStepClamped_eq]; dsimp only
        rw [hok_s, hok_s']; simp only [↓reduceIte]
        have hspan' : Submodule.span ℤ
            (Set.range fun i : Fin p => intVecOfList p (Bs'.getD i.val [])) =
            Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B₁.getD i.val [])) := by
          rw [← hspan_s]
          dsimp only [Bs']; rw [listReduceStep_eq]; dsimp only
          rw [listSubRow_intRows Bs ⟨k, hk⟩ jFin _]
          exact Submodule.span_range_update_sub_smul (ne_of_lt hjk) _ _
        have hrows' : ∀ i : Fin p, i ≠ ⟨k, hk⟩ →
            intVecOfList p (Bs'.getD i.val []) = intVecOfList p (B₁.getD i.val []) := by
          intro i hi
          rw [← hrows_s i hi]
          dsimp only [Bs']; rw [listReduceStep_eq]; dsimp only
          exact (congrFun (listSubRow_intRows Bs ⟨k, hk⟩ jFin _) i).trans
            (Function.update_of_ne hi _ _)
        have hmu' : ∀ l : Fin p, k - 1 - (s + 1) ≤ l.val → l.val < k - 1 →
            |gramSchmidtCoeff ℝ (listRealRows p Bs') ⟨k, hk⟩ l| ≤ 1 / 2 := by
          intro l h1 h2
          by_cases hlj : l = jFin
          · subst hlj
            rw [hBs'_real]
            exact abs_gramSchmidtCoeff_round_le hli_s hjk
          · have hgt : jFin < l := Fin.lt_def.mpr (by
              have hne : l.val ≠ k - 1 - 1 - s := fun hv => hlj (Fin.ext hv)
              dsimp [jFin]; omega)
            rw [hBs'_real, gramSchmidtCoeff_update_sub_smul _ hjk,
              gramSchmidtCoeff_eq_zero_of_lt ℝ _ hgt, mul_zero, sub_zero]
            exact hmu_s l (by have := Fin.lt_def.mp hgt; dsimp [jFin] at this; omega) h2
        have hkm1' : gramSchmidtCoeff ℝ (listRealRows p Bs') ⟨k, hk⟩ ⟨k - 1, by omega⟩ =
            gramSchmidtCoeff ℝ (listRealRows p B₁) ⟨k, hk⟩ ⟨k - 1, by omega⟩ := by
          have hgt : jFin < ⟨k - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp [jFin]; omega)
          rw [hBs'_real, gramSchmidtCoeff_update_sub_smul _ hjk,
            gramSchmidtCoeff_eq_zero_of_lt ℝ _ hgt, mul_zero, sub_zero, hkm1_s]
        exact ⟨hrect_s', hstep.gramSchmidt_eq.trans hgs_s, hstep.potential_eq.trans hpot_s,
          hstep.linearIndependent hli_s, hspan', hrows', hmu', hkm1', hact_next⟩
    obtain ⟨hrect', hgs', hpot', hli', hspan', hrows', hmu', hkm1', hact'⟩ := hgo (k - 1) le_rfl
    refine ⟨hrect', hgs', hpot', hli', hspan', hrows',
      fun l hl => hmu' l (by omega) hl, hkm1', fun i => ?_⟩
    by_cases hik : i = ⟨k, hk⟩
    · subst hik
      have hpow : (α : ℝ) ^ (p - (k - 1) + (k - 1)) ≤ (α : ℝ) ^ p :=
        pow_le_pow_right₀ (by exact_mod_cast hα1) (by omega)
      calc ‖listRealRows p (listReduceRowClamped maxBits p G k (k - 1) B₁) ⟨k, hk⟩‖
          ≤ (α : ℝ) ^ (p - (k - 1) + (k - 1)) * (M_top : ℝ) := hact'
        _ ≤ (α : ℝ) ^ p * (M_top : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (R_max : ℝ) := by push_cast [R_max]; rfl
    · have hrw : listRealRows p (listReduceRowClamped maxBits p G k (k - 1) B₁) i =
          listRealRows p B₁ i := by
        ext m; simp only [listRealRows_apply]
        exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hrows' i hik) m)
      rw [hrw]
      have h1 := hne₁ i (fun hv => hik (Fin.ext hv))
      have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
      have hle_M : ‖listRealRows p B₁ i‖ ≤ (M_top : ℝ) := by
        nlinarith [norm_nonneg (listRealRows p B₁ i)]
      exact le_trans hle_M (by exact_mod_cast Nat.le_mul_of_pos_left M_top (one_le_pow₀ hα1))
  -- Main induction on `steps`: whenever `p - k + 2 * s ≤ steps`, the fold terminates reduced.
  have hmain : ∀ (steps : ℕ) (B : List (List ℤ)) (k s : ℕ),
      LLLInv B k s → p - k + 2 * s ≤ steps →
      let st_end := (List.range steps).foldl (listLLLStepClamped maxBits p) (B, k)
      IsRectMat p st_end.1 ∧
      IsReduced ((3 / 4 : ℚ) : ℝ) (listRealRows p st_end.1) ∧
      LinearIndependent ℝ (listRealRows p st_end.1) ∧
      Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (st_end.1.getD i.val [])) =
        Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B_in.getD i.val [])) ∧
      potential (listRealRows p st_end.1) ≤ (Q₀ : ℝ) ∧
      gramPrefixDet (listRealRows p st_end.1) p ≤ (Q₀ : ℝ) := by
    intro steps
    induction steps with
    | zero =>
      intro B k s hinv hst
      obtain ⟨_, hli, _, _, hpot_lt, _, _, _, _⟩ := hinv
      have hs0 : s = 0 := by omega
      subst hs0
      rw [pow_zero] at hpot_lt
      exact absurd hpot_lt (not_lt.mpr (one_le_potential hli (hasIntegralGram_listRealRows p B)))
    | succ steps ih =>
      intro B k s hinv hst
      rw [List.range_succ_eq_map, List.foldl_cons]
      have hfold_shift : ∀ (L : List ℕ) (acc : List (List ℤ) × ℕ),
          (L.map Nat.succ).foldl (listLLLStepClamped maxBits p) acc =
          L.foldl (listLLLStepClamped maxBits p) acc := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons a L ihL => intro acc; simp only [List.map_cons, List.foldl_cons]; exact ihL _
      rw [hfold_shift]
      obtain ⟨hrect, hli, hpre, hspan, hpot_lt, hpot, hdp, hne, hact⟩ := hinv
      rw [listLLLStepClamped_eq]; dsimp only
      by_cases hk : k < p
      · simp only [hk, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ih B 1 s ⟨hrect, hli, prefixReducedAt_one _ _, hspan, hpot_lt, hpot, hdp, ?_, ?_⟩
            (by omega)
          · intro i hi
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, hk⟩ := Fin.ext hi0
              rw [hi_eq]
              have hgs0 : gramSchmidt ℝ (listRealRows p B) ⟨0, hk⟩ = listRealRows p B ⟨0, hk⟩ := by
                rw [gramSchmidt_def]
                have hempty : Finset.Iio (⟨0, hk⟩ : Fin p) = ∅ := by
                  ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
                  exact Fin.le_def.mpr (Nat.zero_le j.val)
                rw [hempty, Finset.sum_empty, sub_zero]
              have h1 := (norm_sq_gramSchmidt_bounds hli (hasIntegralGram_listRealRows p B) hpot hdp
                hQ0 ⟨0, hk⟩).2
              rw [hgs0] at h1
              have hQM : Q₀ ≤ M_top := le_trans (Nat.le_mul_of_pos_left Q₀ (by omega))
                (Nat.le_add_right _ _)
              exact le_trans h1 (by exact_mod_cast hQM)
            · exact hne i hi0
          · intro h1p
            have h1 := hne ⟨1, h1p⟩ (by dsimp; omega)
            have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
            have hle_M : ‖listRealRows p B ⟨1, h1p⟩‖ ≤ (M_top : ℝ) := by
              nlinarith [norm_nonneg (listRealRows p B ⟨1, h1p⟩)]
            exact le_trans hle_M (le_mul_of_one_le_left (by positivity)
              (one_le_pow₀ (by exact_mod_cast hα1)))
        · have hk0b : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          have hokB : matIntSizeOk maxBits B = true :=
            matIntSizeOk_of_norm_bound hrect (hnorm_of_inv ⟨hrect, hli, hpre, hspan, hpot_lt, hpot,
              hdp, hne, hact⟩) hR_bits
          simp only [hk0b, Bool.false_eq_true, hokB, Bool.not_true, ↓reduceIte]
          have hM_B : ∀ i : Fin p, ‖listRealRows p B i‖ ^ 2 ≤ ((R_max ^ 2 : ℕ) : ℝ) := fun i => by
            have h1 := hnorm_of_inv ⟨hrect, hli, hpre, hspan, hpot_lt, hpot, hdp, hne, hact⟩ i
            push_cast; nlinarith [norm_nonneg (listRealRows p B i)]
          have hR2_1 : 1 ≤ R_max ^ 2 := one_le_pow₀ (Nat.mul_pos (one_le_pow₀ hα1) hMtop)
          obtain ⟨_, hG_spec⟩ := listGSRowsClamped_spec hli hpot hM_B hQ0 hR2_1 hbits
          set G := listGSRowsClamped maxBits p B
          let kFin : Fin p := ⟨k, hk⟩
          let km1Fin : Fin p := ⟨k - 1, by omega⟩
          have hk1 : km1Fin < kFin := Fin.lt_def.mpr (by dsimp [kFin, km1Fin]; omega)
          set B₁ := listReduceStep p G B k (k - 1)
          have hrect₁ : IsRectMat p B₁ := listSubRow_rect hrect _ _ _
          have hB₁_real : listRealRows p B₁ = Function.update (listRealRows p B) kFin
              (listRealRows p B kFin - round (gramSchmidtCoeff ℝ (listRealRows p B) kFin km1Fin) •
                listRealRows p B km1Fin) := listReduceStep_realRows hG_spec kFin km1Fin
          have hstep : IsSizeStep (listRealRows p B) (listRealRows p B₁) :=
            ⟨kFin, km1Fin, hk1, _, hB₁_real⟩
          have hli₁ := hstep.linearIndependent hli
          have hpot₁ : potential (listRealRows p B₁) ≤ (Q₀ : ℝ) := hstep.potential_eq.symm ▸ hpot
          have hpot_lt₁ : potential (listRealRows p B₁) < (((3 / 4 : ℚ) : ℝ))⁻¹ ^ s :=
            hstep.potential_eq.symm ▸ hpot_lt
          have hdp₁ : gramPrefixDet (listRealRows p B₁) p ≤ (Q₀ : ℝ) := by
            have : gramPrefixDet (listRealRows p B₁) p = gramPrefixDet (listRealRows p B) p := by
              simp only [gramPrefixDet, hstep.gramSchmidt_eq]
            rw [this]; exact hdp
          have hspan₁ :
              Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B₁.getD i.val [])) =
              Submodule.span ℤ
                (Set.range fun i : Fin p => intVecOfList p (B_in.getD i.val [])) := by
            rw [← hspan]
            dsimp only [B₁]; rw [listReduceStep_eq]; dsimp only
            rw [listSubRow_intRows B kFin km1Fin _]
            exact Submodule.span_range_update_sub_smul (ne_of_lt hk1) _ _
          have hG₁ : ∀ l : Fin p, ratToEuclidean (fun m : Fin p => (G.getD l.val []).getD m.val 0) =
              gramSchmidt ℝ (listRealRows p B₁) l :=
            fun l => (hG_spec l).trans (congrFun hstep.gramSchmidt_eq.symm l)
          have hne₁ : ∀ i : Fin p, i.val ≠ k → ‖listRealRows p B₁ i‖ ^ 2 ≤ (M_top : ℝ) := by
            intro i hi
            have hne_fin : i ≠ kFin := fun hv => hi (congrArg Fin.val hv)
            rw [hB₁_real, Function.update_of_ne hne_fin]; exact hne i hi
          have hpre₁ : PrefixReducedAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B₁) k :=
            hpre.congr fun i hi => by rw [hB₁_real, Function.update_of_ne (Fin.ne_of_lt hi)]
          have hpre_R : PrefixReducedAt (3 / 4 : ℝ) (listRealRows p B) k := by
            have hq : (3 / 4 : ℝ) = ((3 / 4 : ℚ) : ℝ) := by norm_num
            rwa [hq]
          have hact₁ : ‖listRealRows p B₁ kFin‖ ≤ (α : ℝ) ^ (p - (k - 1)) * (M_top : ℝ) := by
            have hbj_le : ‖listRealRows p B km1Fin‖ ^ 2 ≤ (p : ℝ) * (Q₀ : ℝ) :=
              norm_sq_of_prefixReduced hli (hasIntegralGram_listRealRows p B) hpot hdp hQ0 hpre_R
                (by dsimp [km1Fin]; omega)
            have hR1 : (1 : ℝ) ≤ (α : ℝ) ^ (p - k) * (M_top : ℝ) := by
              have h1 : (1 : ℝ) ≤ (α : ℝ) ^ (p - k) := one_le_pow₀ (by exact_mod_cast hα1)
              have h2 : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
              nlinarith
            rw [hB₁_real, Function.update_self, gramSchmidtCoeff]
            have hnb := norm_sub_round_smul_le hli (hasIntegralGram_listRealRows p B) hpot hdp hQ0
              km1Fin hbj_le (listRealRows p B kFin) ((α : ℝ) ^ (p - k) * (M_top : ℝ)) hR1 (hact hk)
            calc ‖listRealRows p B kFin - _‖
                ≤ (α : ℝ) * ((α : ℝ) ^ (p - k) * (M_top : ℝ)) := hnb
              _ = (α : ℝ) ^ (p - (k - 1)) * (M_top : ℝ) := by
                  rw [show p - (k - 1) = (p - k) + 1 by omega, pow_succ]; ring
          have hB₁_norm : ∀ i : Fin p, ‖listRealRows p B₁ i‖ ≤ (R_max : ℝ) := by
            intro i
            by_cases hik : i = kFin
            · subst hik
              have hpow : (α : ℝ) ^ (p - (k - 1)) ≤ (α : ℝ) ^ p :=
                pow_le_pow_right₀ (by exact_mod_cast hα1) (Nat.sub_le p _)
              calc ‖listRealRows p B₁ kFin‖ ≤ (α : ℝ) ^ (p - (k - 1)) * (M_top : ℝ) := hact₁
                _ ≤ (α : ℝ) ^ p * (M_top : ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
                _ = (R_max : ℝ) := by push_cast [R_max]; rfl
            · have h1 := hne₁ i (fun hv => hik (Fin.ext hv))
              have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
              have hle_M : ‖listRealRows p B₁ i‖ ≤ (M_top : ℝ) := by
                nlinarith [norm_nonneg (listRealRows p B₁ i)]
              exact le_trans hle_M
                (by exact_mod_cast Nat.le_mul_of_pos_left M_top (one_le_pow₀ hα1))
          have hokB₁ : matIntSizeOk maxBits B₁ = true :=
            matIntSizeOk_of_norm_bound hrect₁ hB₁_norm hR_bits
          simp only [hokB₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hex : listExchangeCond p G B₁ (k - 1) k = true
          · simp only [hex, ↓reduceIte]
            have hex_at : ExchangeCondAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B₁) km1Fin kFin :=
              (listExchangeCond_iff hG₁ hk1).mp hex
            set B' := listReduceRowClamped maxBits p G k (k - 1) B₁
            obtain ⟨hrect', hgs', hpot', hli', hspan', hrows', hmu', hkm1', hnorm'⟩ :=
              hredRow_spec k hk (by omega) hrect₁ hG₁ hli₁ hpre₁ hpot₁ hdp₁ hne₁ hact₁
            have hokB' : matIntSizeOk maxBits B' = true :=
              matIntSizeOk_of_norm_bound hrect' hnorm' hR_bits
            simp only [hokB', ↓reduceIte]
            have hdp' : gramPrefixDet (listRealRows p B') p ≤ (Q₀ : ℝ) := by
              have : gramPrefixDet (listRealRows p B') p = gramPrefixDet (listRealRows p B₁) p := by
                dsimp only [B']; simp only [gramPrefixDet, hgs']
              rw [this]; exact hdp₁
            have hpre' : PrefixReducedAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B') (k + 1) := by
              have hpk : PrefixReducedAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B') k :=
                hpre₁.congr fun i hi => by
                  ext m; simp only [listRealRows_apply]
                  exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hrows' i (Fin.ne_of_lt hi)) m)
              refine hpk.succ hk (fun l hl => ?_) fun _ => ?_
              · rcases Nat.lt_or_ge (l : ℕ) (k - 1) with hl' | hl'
                · exact hmu' l hl'
                · have hl_eq : l = km1Fin := Fin.ext (by dsimp [km1Fin]; omega)
                  subst hl_eq
                  dsimp only [B']
                  rw [hkm1', hB₁_real]
                  exact abs_gramSchmidtCoeff_round_le hli hk1
              · dsimp only [B']
                simpa only [ExchangeCondAt, hgs', hkm1'] using hex_at
            have hpre'_R : PrefixReducedAt (3 / 4 : ℝ) (listRealRows p B') (k + 1) := by
              have hq : (3 / 4 : ℝ) = ((3 / 4 : ℚ) : ℝ) := by norm_num
              rwa [hq]
            have hne' : ∀ i : Fin p, i.val ≠ k + 1 → ‖listRealRows p B' i‖ ^ 2 ≤ (M_top : ℝ) := by
              intro i hi
              by_cases hik : i = kFin
              · subst hik
                have hpk := norm_sq_of_prefixReduced hli' (hasIntegralGram_listRealRows p B')
                  (hpot'.symm ▸ hpot₁) hdp' hQ0 hpre'_R (i := kFin) (Nat.lt_succ_self k)
                exact le_trans hpk (by exact_mod_cast Nat.le_add_right (p * Q₀) S₀)
              · have hrw : listRealRows p B' i = listRealRows p B₁ i := by
                  ext m; simp only [listRealRows_apply]
                  exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hrows' i hik) m)
                rw [hrw]; exact hne₁ i (fun hv => hik (Fin.ext hv))
            have hact' : ∀ hk1' : k + 1 < p,
                ‖listRealRows p B' ⟨k + 1, hk1'⟩‖ ≤ (α : ℝ) ^ (p - (k + 1)) * (M_top : ℝ) := by
              intro hk1'
              have hneq : (⟨k + 1, hk1'⟩ : Fin p) ≠ kFin := fun hv => by
                have := congrArg Fin.val hv; dsimp [kFin] at this; omega
              have hrw : listRealRows p B' ⟨k + 1, hk1'⟩ = listRealRows p B₁ ⟨k + 1, hk1'⟩ := by
                ext m; simp only [listRealRows_apply]
                exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hrows' _ hneq) m)
              rw [hrw]
              have h1 := hne₁ ⟨k + 1, hk1'⟩ (by dsimp; omega)
              have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
              have hle_M : ‖listRealRows p B₁ ⟨k + 1, hk1'⟩‖ ≤ (M_top : ℝ) := by
                nlinarith [norm_nonneg (listRealRows p B₁ ⟨k + 1, hk1'⟩)]
              exact le_trans hle_M (le_mul_of_one_le_left (by positivity)
                (one_le_pow₀ (by exact_mod_cast hα1)))
            exact ih B' (k + 1) s ⟨hrect', hli', hpre', hspan'.trans hspan₁, hpot'.symm ▸ hpot_lt₁,
              hpot'.symm ▸ hpot₁, hdp', hne', hact'⟩ (by omega)
          · have hex_f : listExchangeCond p G B₁ (k - 1) k = false :=
              Bool.eq_false_iff.mpr hex
            simp only [hex_f, Bool.false_eq_true, ↓reduceIte]
            have hnot_ex : ¬ ExchangeCondAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B₁) km1Fin kFin :=
              fun h => hex ((listExchangeCond_iff hG₁ hk1).mpr h)
            set B' := listSwapRows p B₁ (k - 1) k
            have hrect' : IsRectMat p B' := listSwapRows_rect hrect₁ km1Fin kFin
            have hB'_real : listRealRows p B' = listRealRows p B₁ ∘ Equiv.swap km1Fin kFin :=
              listSwapRows_realRows B₁ km1Fin kFin
            have hswap : IsSwapStep ((3 / 4 : ℚ) : ℝ) (listRealRows p B₁) (listRealRows p B') :=
              ⟨km1Fin, kFin, by dsimp [km1Fin, kFin]; omega, hnot_ex, hB'_real⟩
            obtain _ | s := s
            · rw [pow_zero] at hpot_lt₁
              exact absurd hpot_lt₁
                (not_lt.mpr (one_le_potential hli₁ (hasIntegralGram_listRealRows p B₁)))
            have hpot_lt' : potential (listRealRows p B') < (((3 / 4 : ℚ) : ℝ))⁻¹ ^ s := by
              calc potential (listRealRows p B')
                  < ((3 / 4 : ℚ) : ℝ) * potential (listRealRows p B₁) := hswap.potential_lt hli₁
                _ < ((3 / 4 : ℚ) : ℝ) * (((3 / 4 : ℚ) : ℝ))⁻¹ ^ (s + 1) :=
                    mul_lt_mul_of_pos_left hpot_lt₁ (by norm_num)
                _ = (((3 / 4 : ℚ) : ℝ))⁻¹ ^ s := by rw [pow_succ]; field_simp
            have hpot' : potential (listRealRows p B') ≤ (Q₀ : ℝ) := by
              have hlt := hswap.potential_lt hli₁
              have hpos := le_of_lt (potential_pos hli₁)
              have h34 : ((3 / 4 : ℚ) : ℝ) ≤ 1 := by norm_num
              nlinarith
            have hdp' : gramPrefixDet (listRealRows p B') p ≤ (Q₀ : ℝ) := by
              rw [hB'_real, gramPrefixDet_full_swap]; exact hdp₁
            have hspan' :
                Submodule.span ℤ (Set.range fun i : Fin p => intVecOfList p (B'.getD i.val [])) =
                Submodule.span ℤ
                  (Set.range fun i : Fin p => intVecOfList p (B_in.getD i.val [])) := by
              rw [← hspan₁]
              dsimp only [B']
              rw [listSwapRows_intRows B₁ km1Fin kFin, Set.range_comp,
                (Equiv.swap km1Fin kFin).range_eq_univ, Set.image_univ]
            have hpre' : PrefixReducedAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B') (k - 1) := by
              refine (hpre₁.mono (Nat.sub_le k 1)).congr fun i hi => ?_
              have hne1 : i ≠ km1Fin := Fin.ne_of_lt hi
              have hne2 : i ≠ kFin := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [kFin]; omega))
              rw [hB'_real, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            have hne' : ∀ i : Fin p, i.val ≠ k - 1 → ‖listRealRows p B' i‖ ^ 2 ≤ (M_top : ℝ) := by
              intro i hi
              by_cases hik : i = kFin
              · subst hik
                rw [hB'_real, Function.comp_apply, Equiv.swap_apply_right]
                exact hne₁ km1Fin (by dsimp [km1Fin]; omega)
              · have hne1 : i ≠ km1Fin := fun hv => hi (congrArg Fin.val hv)
                rw [hB'_real, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hik]
                exact hne₁ i (fun hv => hik (Fin.ext hv))
            have hact' : ∀ hkm : k - 1 < p,
                ‖listRealRows p B' ⟨k - 1, hkm⟩‖ ≤ (α : ℝ) ^ (p - (k - 1)) * (M_top : ℝ) := by
              intro _
              have heq : (⟨k - 1, by omega⟩ : Fin p) = km1Fin := rfl
              rw [heq, hB'_real, Function.comp_apply, Equiv.swap_apply_left]
              exact hact₁
            have hinv' : LLLInv B' (k - 1) s :=
              ⟨hrect', hswap.linearIndependent hli₁, hpre', hspan', hpot_lt', hpot', hdp',
                hne', hact'⟩
            have hokB' : matIntSizeOk maxBits B' = true :=
              matIntSizeOk_of_norm_bound hrect' (hnorm_of_inv hinv') hR_bits
            simp only [hokB', ↓reduceIte]
            exact ih B' (k - 1) s hinv' (by omega)
      · simp only [hk, ↓reduceIte]
        have hfix : ∀ m, (List.range m).foldl (listLLLStepClamped maxBits p) (B, k) = (B, k) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihm]
            simp [listLLLStepClamped_eq, hk]
        rw [hfix]
        exact ⟨hrect, hpre.isReduced (not_lt.mp hk), hli, hspan, hpot, hdp⟩
  set B0 := (List.range p).map fun i => (List.range p).map fun j => (B_in.getD i []).getD j 0
  have hB0_rect : IsRectMat p B0 := ⟨by simp [B0], fun row hrow => by
    simp only [B0, List.mem_map, List.mem_range] at hrow; obtain ⟨_, _, rfl⟩ := hrow; simp⟩
  have hB0_int : ∀ i : Fin p,
      intVecOfList p (B0.getD i.val []) = intVecOfList p (B_in.getD i.val []) := by
    intro i; ext j
    simp only [intVecOfList_apply]
    rw [List.getD_eq_getElem (l := B0) _ (by simp [B0, i.isLt])]
    dsimp only [B0]
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simp [j.isLt]),
      List.getElem_map, List.getElem_range]
  have hB0_real : listRealRows p B0 = listRealRows p B_in := by
    funext i; ext j; simp only [listRealRows_apply]
    exact congrArg (Int.cast : ℤ → ℝ) (congrFun (hB0_int i) j)
  have hinit : LLLInv B0 0 (lllSwapBudget p (listSqNormSum p B_in) + 1) := by
    refine ⟨hB0_rect, hB0_real ▸ hli₀, prefixReducedAt_zero _ _, ?_, hB0_real ▸ hpot_lt0,
      hB0_real ▸ hQ0_pot0, hB0_real ▸ hQ0_dp0, ?_, ?_⟩
    · simp only [hB0_int]
    · intro i _
      rw [hB0_real]
      exact le_trans (norm_sq_listRealRows_le p B_in i)
        (by exact_mod_cast le_trans (le_max_right 1 _) (Nat.le_add_left S₀ (p * Q₀)))
    · intro h0p
      rw [hB0_real]
      have h1 : ‖listRealRows p B_in ⟨0, h0p⟩‖ ^ 2 ≤ (M_top : ℝ) :=
        le_trans (norm_sq_listRealRows_le p B_in ⟨0, h0p⟩)
          (by exact_mod_cast le_trans (le_max_right 1 _) (Nat.le_add_left S₀ (p * Q₀)))
      have hM1R : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hMtop
      have hle_M : ‖listRealRows p B_in ⟨0, h0p⟩‖ ≤ (M_top : ℝ) := by
        nlinarith [norm_nonneg (listRealRows p B_in ⟨0, h0p⟩)]
      exact le_trans hle_M (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by exact_mod_cast hα1)))
  obtain ⟨hrect_e, hred_e, hli_e, hspan_e, hpot_e, hdp_e⟩ := hmain fuel B0 0 _ hinit (by omega)
  have hq : (3 / 4 : ℝ) = ((3 / 4 : ℚ) : ℝ) := by norm_num
  have hred_R : IsReduced (3 / 4 : ℝ) (listRealRows p (listLLLClamped maxBits p fuel B_in)) := by
    rwa [hq]
  refine ⟨hrect_e, hred_R, hli_e, hspan_e, hpot_e, hdp_e, fun i => ?_⟩
  have hpre_full : PrefixReducedAt (3 / 4 : ℝ) (listRealRows p (listLLLClamped maxBits p fuel B_in))
      p := ⟨fun a b _ hba => hred_R.sizeReduced a b hba, fun a b _ hab => hred_R.exchange a b hab⟩
  exact norm_sq_of_prefixReduced hli_e (hasIntegralGram_listRealRows p _) hpot_e hdp_e hQ0
    hpre_full i.isLt

/-! ### Complete Specification of Clamped List-Based Babai Nearest-Plane -/

/-- Exact specification of `listNearestPlaneClamped`: on any `p × p` linearly independent basis
`B` with `potential ≤ Q₀`, `gramPrefixDet p ≤ Q₀`, and `‖bᵢ‖² ≤ p * Q₀`, returns a length-`p`
integer lattice point `y` satisfying `IsNearestPlane (listRealRows p B) (listIntToEuc p t)
(listIntToEuc p y)`. -/
theorem listNearestPlaneClamped_spec {p maxBits Q₀ T_max : ℕ} (B : List (List ℤ)) (t : List ℤ)
    (hli : LinearIndependent ℝ (listRealRows p B))
    (hpot : potential (listRealRows p B) ≤ (Q₀ : ℝ))
    (hdp : gramPrefixDet (listRealRows p B) p ≤ (Q₀ : ℝ))
    (hB_norm : ∀ i : Fin p, ‖listRealRows p B i‖ ^ 2 ≤ (p : ℝ) * (Q₀ : ℝ))
    (hQ₀ : 1 ≤ Q₀) (hT : 1 ≤ T_max)
    (ht : ∀ j : Fin p, (t.getD j.val 0).natAbs ≤ T_max)
    (hbits : (Q₀ * ((3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * T_max + (p + 1) * Q₀) ^ 2).size ≤
      maxBits) :
    let y := listNearestPlaneClamped maxBits p B t
    y.length = p ∧
    (∃ e : Fin p → ℤ, intVecOfList p y = ∑ i : Fin p, e i • intVecOfList p (B.getD i.val [])) ∧
    IsNearestPlane (listRealRows p B) (listIntToEuc p t) (listIntToEuc p y) := by
  set α := 3 * (p + 1) * Q₀ ^ 2
  set R_np := α ^ p * (p + 1) * T_max + (p + 1) * Q₀
  have hα1 : 1 ≤ α := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos p)) (one_le_pow₀ hQ₀)
  have hR_bits : R_np.size ≤ maxBits := by
    have hle : R_np ≤ Q₀ * R_np ^ 2 :=
      le_trans (Nat.le_self_pow two_ne_zero _) (Nat.le_mul_of_pos_left _ hQ₀)
    exact le_trans (Nat.size_le_size hle) hbits
  have hM_le : p * Q₀ ≤ R_np ^ 2 := by
    have h1 : p * Q₀ ≤ (p + 1) * Q₀ := Nat.mul_le_mul_right Q₀ (Nat.le_succ p)
    have h2 : (p + 1) * Q₀ ≤ R_np := Nat.le_add_left _ _
    exact le_trans (le_trans h1 h2) (Nat.le_self_pow two_ne_zero _)
  have hM1 : 1 ≤ R_np ^ 2 := one_le_pow₀ (by
    have : 1 ≤ (p + 1) * Q₀ := Nat.mul_pos (Nat.succ_pos p) hQ₀; omega)
  obtain ⟨_, hG_spec⟩ := listGSRowsClamped_spec hli hpot
    (fun i => le_trans (hB_norm i) (by exact_mod_cast hM_le)) hQ₀ hM1 hbits
  set G := listGSRowsClamped maxBits p B
  set r0 := (List.range p).map fun l => t.getD l 0
  have hr0_int : intVecOfList p r0 = intVecOfList p t := by
    ext l; simp only [intVecOfList_apply]
    rw [List.getD_eq_getElem (l := r0) _ (by simp [r0, l.isLt])]
    dsimp only [r0]; rw [List.getElem_map, List.getElem_range]
  have ht_norm : ‖listIntToEuc p r0‖ ≤ (((p + 1) * T_max : ℕ) : ℝ) := by
    have hsq : ‖listIntToEuc p r0‖ ^ 2 ≤ (((p + 1) * T_max : ℕ) : ℝ) ^ 2 := by
      rw [norm_sq_listIntToEuc, hr0_int]
      have hsum : dotProduct (intVecOfList p t) (intVecOfList p t) ≤ ((p * T_max ^ 2 : ℕ) : ℤ) := by
        rw [dotProduct]
        have hterm : ∀ j : Fin p,
            intVecOfList p t j * intVecOfList p t j ≤ (T_max ^ 2 : ℤ) := fun j => by
          have h1 : intVecOfList p t j * intVecOfList p t j =
              ((intVecOfList p t j).natAbs : ℤ) ^ 2 := by
            rw [← sq, ← sq_abs, Int.abs_eq_natAbs]
          rw [h1]; exact_mod_cast Nat.pow_le_pow_left (ht j) 2
        calc ∑ j : Fin p, intVecOfList p t j * intVecOfList p t j
            ≤ ∑ _j : Fin p, (T_max ^ 2 : ℤ) := Finset.sum_le_sum fun j _ => hterm j
          _ = ((p * T_max ^ 2 : ℕ) : ℤ) := by simp
      have hR : ((dotProduct (intVecOfList p t) (intVecOfList p t) : ℤ) : ℝ) ≤
          ((p * T_max ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsum
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hT_nn : (0 : ℝ) ≤ (T_max : ℝ) := Nat.cast_nonneg T_max
      push_cast at hR ⊢; nlinarith
    nlinarith [norm_nonneg (listIntToEuc p r0)]
  have hvec_ok : ∀ rL : List ℤ, rL.length = p → ‖listIntToEuc p rL‖ ≤ (R_np : ℝ) →
      vecIntSizeOk maxBits rL = true := by
    intro rL hlen hnr
    refine List.all_eq_true.mpr fun z hz => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    have hj' : j < p := hlen ▸ hj
    have hz_eq : rL[j] = rL.getD j 0 := (List.getD_eq_getElem _ _ hj).symm
    rw [hz_eq]
    have habs : (rL.getD j 0).natAbs ≤ R_np := by
      have h1 : |((rL.getD j 0 : ℤ) : ℝ)| ≤ ‖listIntToEuc p rL‖ := by
        rw [← Real.norm_eq_abs, ← listIntToEuc_apply p rL ⟨j, hj'⟩]
        exact PiLp.norm_apply_le (listIntToEuc p rL) ⟨j, hj'⟩
      have h2 : ((rL.getD j 0).natAbs : ℝ) ≤ (R_np : ℝ) := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        exact le_trans h1 hnr
      exact_mod_cast h2
    simp only [intSizeOk_eq, decide_eq_true_eq]
    exact le_trans (Nat.size_le_size habs) hR_bits
  -- Induction on `s ≤ p` (processing coordinates `p - 1, p - 2, ..., p - s`):
  have hgo : ∀ s ≤ p,
      let rs := (List.range s).foldl (listNearestPlaneStepClamped maxBits p G B) r0
      rs.length = p ∧
      ‖listIntToEuc p rs‖ ≤ (α : ℝ) ^ s * (((p + 1) * T_max : ℕ) : ℝ) ∧
      (∃ e : Fin p → ℤ,
        (∀ i : Fin p, i.val < p - s → e i = 0) ∧
        intVecOfList p t - intVecOfList p rs =
          ∑ i : Fin p, e i • intVecOfList p (B.getD i.val [])) ∧
      (∀ j : Fin p, p - s ≤ j.val →
        |inner ℝ (gramSchmidt ℝ (listRealRows p B) j) (listIntToEuc p rs)| ≤
          ‖gramSchmidt ℝ (listRealRows p B) j‖ ^ 2 / 2) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨by simp [r0], by simpa using ht_norm, ⟨0, fun _ _ => rfl, ?_⟩, fun j hj => by
        have := j.isLt; omega⟩
      simp [hr0_int]
    | succ s ih =>
      obtain ⟨hlen_s, hnr_s, ⟨e, he0, he_sum⟩, hcoord_s⟩ := ih (by omega)
      set rs := (List.range s).foldl (listNearestPlaneStepClamped maxBits p G B) r0
      have hk_lt : p - 1 - s < p := by omega
      let kFin : Fin p := ⟨p - 1 - s, hk_lt⟩
      set c : ℤ := ratRound (listProjCoeff p (G.getD (p - 1 - s) [])
        ((List.range p).map fun l => (rs.getD l 0 : ℚ)))
      set rs' := (List.range p).map fun l => rs.getD l 0 - c * (B.getD (p - 1 - s) []).getD l 0
      have hc_eq : c = round (inner ℝ (gramSchmidt ℝ (listRealRows p B) kFin) (listIntToEuc p rs) /
          ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2) := by
        dsimp only [c]
        rw [ratRound_eq, ← round_eq, ← Rat.round_cast (α := ℝ), cast_listProjCoeff, hG_spec kFin]
        have hr_euc : ratToEuclidean (fun l : Fin p =>
            ((List.range p).map fun m => (rs.getD m 0 : ℚ)).getD l.val 0) = listIntToEuc p rs := by
          ext l
          rw [ratToEuclidean_apply, List.getD_eq_getElem _ _ (by simp [l.isLt]), List.getElem_map,
            List.getElem_range, listIntToEuc_apply]; simp
        rw [hr_euc]
      have hrs'_int : intVecOfList p rs' =
          intVecOfList p rs - c • intVecOfList p (B.getD kFin.val []) := by
        ext l
        simp only [intVecOfList_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [List.getD_eq_getElem (l := rs') _ (by simp [rs', l.isLt])]
        dsimp only [rs', kFin]
        rw [List.getElem_map, List.getElem_range]
      have hrs'_euc : listIntToEuc p rs' = listIntToEuc p rs - c • listRealRows p B kFin := by
        ext l
        have h := congrFun hrs'_int l
        simp only [intVecOfList_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
        simp only [listIntToEuc_apply, PiLp.sub_apply, PiLp.smul_apply, zsmul_eq_mul,
          listRealRows_apply, h, Int.cast_sub, Int.cast_mul]
      have hnr_s_R : ‖listIntToEuc p rs‖ ≤ (R_np : ℝ) := by
        have hpow : (α : ℝ) ^ s ≤ (α : ℝ) ^ p :=
          pow_le_pow_right₀ (by exact_mod_cast hα1) (by omega)
        have h1 : (α : ℝ) ^ s * (((p + 1) * T_max : ℕ) : ℝ) ≤
            (α : ℝ) ^ p * (((p + 1) * T_max : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        have h2 : α ^ p * ((p + 1) * T_max) ≤ R_np := by
          dsimp only [R_np]; rw [mul_assoc]; exact Nat.le_add_right _ _
        exact le_trans hnr_s (le_trans h1 (by exact_mod_cast h2))
      have hR1 : (1 : ℝ) ≤ (α : ℝ) ^ s * (((p + 1) * T_max : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (α : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hα1)
        have h2 : (1 : ℝ) ≤ (((p + 1) * T_max : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.succ_pos p) hT
        nlinarith
      have hnr_next : ‖listIntToEuc p rs'‖ ≤ (α : ℝ) ^ (s + 1) * (((p + 1) * T_max : ℕ) : ℝ) := by
        rw [hrs'_euc, hc_eq]
        have hnb := norm_sub_round_smul_le hli (hasIntegralGram_listRealRows p B) hpot hdp hQ₀
          kFin (hB_norm kFin) (listIntToEuc p rs)
          ((α : ℝ) ^ s * (((p + 1) * T_max : ℕ) : ℝ)) hR1 hnr_s
        calc ‖listIntToEuc p rs - _‖
            ≤ (α : ℝ) * ((α : ℝ) ^ s * (((p + 1) * T_max : ℕ) : ℝ)) := hnb
          _ = (α : ℝ) ^ (s + 1) * (((p + 1) * T_max : ℕ) : ℝ) := by rw [pow_succ]; ring
      have hnr_next_R : ‖listIntToEuc p rs'‖ ≤ (R_np : ℝ) := by
        have hpow : (α : ℝ) ^ (s + 1) ≤ (α : ℝ) ^ p :=
          pow_le_pow_right₀ (by exact_mod_cast hα1) hs
        have h1 : (α : ℝ) ^ (s + 1) * (((p + 1) * T_max : ℕ) : ℝ) ≤
            (α : ℝ) ^ p * (((p + 1) * T_max : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        have h2 : α ^ p * ((p + 1) * T_max) ≤ R_np := by
          dsimp only [R_np]; rw [mul_assoc]; exact Nat.le_add_right _ _
        exact le_trans hnr_next (le_trans h1 (by exact_mod_cast h2))
      have hok_s : vecIntSizeOk maxBits rs = true := hvec_ok rs hlen_s hnr_s_R
      have hok_s' : vecIntSizeOk maxBits rs' = true := hvec_ok rs' (by simp [rs']) hnr_next_R
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [listNearestPlaneStepClamped_eq]; dsimp only
      rw [hok_s, hok_s']; simp only [↓reduceIte]
      refine ⟨by simp, hnr_next, ⟨Function.update e kFin c, ?_, ?_⟩, ?_⟩
      · intro i hi
        have hne : i ≠ kFin := fun hv => by have := congrArg Fin.val hv; dsimp [kFin] at this; omega
        rw [Function.update_of_ne hne]; exact he0 i (by omega)
      · have hsplit : intVecOfList p t - intVecOfList p rs' =
            (intVecOfList p t - intVecOfList p rs) + c • intVecOfList p (B.getD kFin.val []) := by
          rw [hrs'_int]; abel
        rw [hsplit, he_sum,
          ← Finset.add_sum_erase _ (fun i : Fin p => Function.update e kFin c i •
            intVecOfList p (B.getD i.val [])) (Finset.mem_univ kFin),
          Function.update_self, add_comm,
          ← Finset.add_sum_erase _ (fun i : Fin p => e i • intVecOfList p (B.getD i.val []))
            (Finset.mem_univ kFin),
          he0 kFin (by dsimp [kFin]; omega), zero_smul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      · intro j hj
        by_cases hjk : j = kFin
        · subst hjk
          rw [hrs'_euc, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right,
            inner_gramSchmidt_self_right]
          have hgk_ne : gramSchmidt ℝ (listRealRows p B) kFin ≠ 0 :=
            gramSchmidt_ne_zero kFin hli
          have hN : 0 < ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hgk_ne)
          have hr : |inner ℝ (gramSchmidt ℝ (listRealRows p B) kFin) (listIntToEuc p rs) /
              ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 - (c : ℝ)| ≤ 1 / 2 := by
            rw [hc_eq]; exact abs_sub_round _
          calc |inner ℝ (gramSchmidt ℝ (listRealRows p B) kFin) (listIntToEuc p rs) -
                (c : ℝ) * ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2|
              = |(inner ℝ (gramSchmidt ℝ (listRealRows p B) kFin) (listIntToEuc p rs) /
                  ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 - (c : ℝ)) *
                  ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2| := by
                rw [sub_mul, div_mul_cancel₀ _ hN.ne']
            _ = |inner ℝ (gramSchmidt ℝ (listRealRows p B) kFin) (listIntToEuc p rs) /
                  ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 - (c : ℝ)| *
                  ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 := by
                rw [abs_mul, abs_of_pos hN]
            _ ≤ (1 / 2) * ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 := by gcongr
            _ = ‖gramSchmidt ℝ (listRealRows p B) kFin‖ ^ 2 / 2 := by ring
        · have hgt : kFin < j := Fin.lt_def.mpr (by
            have hne : j.val ≠ p - 1 - s := fun hv => hjk (Fin.ext hv)
            dsimp [kFin]; omega)
          rw [hrs'_euc, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
          have horth :
              inner ℝ (gramSchmidt ℝ (listRealRows p B) j) (listRealRows p B kFin) = 0 := by
            rw [real_inner_comm]
            have hmem := gramSchmidt_mem_orthogonal_span_Iio ℝ (listRealRows p B) j
            rw [Submodule.mem_orthogonal] at hmem
            exact hmem _ (Submodule.subset_span ⟨kFin, hgt, rfl⟩)
          rw [horth, mul_zero, sub_zero]
          exact hcoord_s j (by have := Fin.lt_def.mp hgt; dsimp [kFin] at this; omega)
  obtain ⟨_, _, ⟨e, _, he_sum⟩, hcoord_end⟩ := hgo p le_rfl
  set r_end := (List.range p).foldl (listNearestPlaneStepClamped maxBits p G B) r0
  set y := (List.range p).map fun l => t.getD l 0 - r_end.getD l 0
  have hy_int : intVecOfList p y = intVecOfList p t - intVecOfList p r_end := by
    ext l
    simp only [intVecOfList_apply, Pi.sub_apply]
    rw [List.getD_eq_getElem (l := y) _ (by simp [y, l.isLt])]
    dsimp only [y]
    rw [List.getElem_map, List.getElem_range]
  have hy_euc : listIntToEuc p y = ∑ i : Fin p, e i • listRealRows p B i := by
    ext l
    have hsum_app : (∑ i : Fin p, e i • listRealRows p B i) l =
        ∑ i : Fin p, (e i : ℝ) * listRealRows p B i l := by
      have hgo' : ∀ (s : Finset (Fin p)),
          (∑ i ∈ s, e i • listRealRows p B i) l = ∑ i ∈ s, (e i : ℝ) * listRealRows p B i l := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
            zsmul_eq_mul, ih]
      exact hgo' Finset.univ
    have h := congrFun (hy_int.trans he_sum) l
    simp only [intVecOfList_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [listIntToEuc_apply, hsum_app, listRealRows_apply, h, Int.cast_sum, Int.cast_mul]
  have hdiff_euc : listIntToEuc p t - listIntToEuc p y = listIntToEuc p r_end := by
    ext l
    have h := congrFun hy_int l
    simp only [intVecOfList_apply, Pi.sub_apply] at h
    simp only [PiLp.sub_apply, listIntToEuc_apply, h, Int.cast_sub]; ring
  rw [listNearestPlaneClamped_eq]; dsimp only
  refine ⟨by simp, ⟨e, hy_int.trans he_sum⟩, ?_, fun j => ?_⟩
  · rw [hy_euc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [hdiff_euc]
    exact hcoord_end j (by omega)

/-! ### LLL + Babai Flatness Theorem -/

/-- **LLL+Babai Flatness Theorem**: Let `B_red` be a `3/4`-reduced linearly independent `p × p`
integer row basis (`p ≥ 1`), `t, y` integer vectors with `IsNearestPlane (listRealRows p B_red)
(listIntToEuc p t) (listIntToEuc p y)`, and `0 < r_in`, `0 ≤ R_out`. If `r_in ≤ ‖y - t‖`, then
for ANY `z ∈ EuclideanSpace ℝ (Fin p)` with `‖z - t‖ ≤ R_out` expressed in `B_red` as
`z = ∑ j, c j • listRealRows p B_red j` and `t = ∑ j, c_t j • listRealRows p B_red j`, the last
coordinate satisfies `|c (p - 1) - c_t (p - 1)| ≤ (R_out / (2 * r_in)) * 2 ^ p`. -/
theorem lll_babai_flatness {p : ℕ} (hp : 1 ≤ p) (B_red : List (List ℤ))
    (hred : IsReduced (3 / 4 : ℝ) (listRealRows p B_red))
    (hli_red : LinearIndependent ℝ (listRealRows p B_red))
    (t y : List ℤ)
    (hnp : IsNearestPlane (listRealRows p B_red) (listIntToEuc p t) (listIntToEuc p y))
    {r_in R_out : ℝ} (hr_in : 0 < r_in) (hR_out : 0 ≤ R_out)
    (hfar : r_in ≤ ‖listIntToEuc p y - listIntToEuc p t‖)
    {z : EuclideanSpace ℝ (Fin p)} (hz : ‖z - listIntToEuc p t‖ ≤ R_out)
    {c c_t : Fin p → ℝ}
    (hc : z = ∑ j : Fin p, c j • listRealRows p B_red j)
    (hc_t : listIntToEuc p t = ∑ j : Fin p, c_t j • listRealRows p B_red j) :
    |c ⟨p - 1, by omega⟩ - c_t ⟨p - 1, by omega⟩| ≤ (R_out / (2 * r_in)) * (2 : ℝ) ^ p := by
  set g := gramSchmidt ℝ (listRealRows p B_red)
  let last : Fin p := ⟨p - 1, by omega⟩
  have hg_li : LinearIndependent ℝ g := gramSchmidt_linearIndependent hli_red
  have hg_top : Submodule.span ℝ (Set.range g) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hg_li, Fintype.card_fin, finrank_euclideanSpace_fin])
  set d := listIntToEuc p t - listIntToEuc p y
  have hd_mem : d ∈ Submodule.span ℝ (Set.range g) := hg_top ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hd_mem
  have ha_val : ∀ j : Fin p, a j * ‖g j‖ ^ 2 = inner ℝ (g j) d := by
    intro j
    rw [← ha, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    · intro l _ hlj
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ (listRealRows p B_red) hlj.symm, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hsum_orth : ∀ (s : Finset (Fin p)),
      ‖∑ j ∈ s, a j • g j‖ ^ 2 = ∑ j ∈ s, a j ^ 2 * ‖g j‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu]
      have hin : inner ℝ (a u • g u) (∑ j ∈ s, a j • g j) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : u ≠ j := fun h => hu (h ▸ hj)
        rw [real_inner_smul_left, inner_smul_right,
          gramSchmidt_orthogonal ℝ (listRealRows p B_red) hne, mul_zero, mul_zero]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hin
      rw [sq, hpy, ← sq, ← sq, ih, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hd_sq_le : ‖d‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ j : Fin p, ‖g j‖ ^ 2 := by
    rw [← ha, hsum_orth, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hgj_ne : g j ≠ 0 := gramSchmidt_ne_zero j hli_red
    have hgj_pos : 0 < ‖g j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgj_ne)
    have hnp_j : |inner ℝ (g j) d| ≤ ‖g j‖ ^ 2 / 2 := hnp.abs_inner_le j
    have ha_le : |a j| ≤ 1 / 2 := by
      have h1 : |a j| * ‖g j‖ ^ 2 = |inner ℝ (g j) d| := by
        rw [← ha_val j, abs_mul, abs_of_pos hgj_pos]
      nlinarith
    have ha_sq : a j ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (a j), abs_nonneg (a j)]
    nlinarith
  have hchain : ∀ j : Fin p, ‖g j‖ ^ 2 ≤ (2 : ℝ) ^ (p - 1 - j.val) * ‖g last‖ ^ 2 := by
    intro j
    have hc' := hred.norm_sq_gramSchmidt_chain (by norm_num) j (p - 1 - j.val) (by omega)
    have h4 : (4 : ℝ) / (4 * (3 / 4 : ℝ) - 1) = 2 := by norm_num
    have hidx : (⟨(j : ℕ) + (p - 1 - j.val), by omega⟩ : Fin p) = last :=
      Fin.ext (by dsimp [last]; omega)
    rwa [h4, hidx] at hc'
  have hsum_g_le : ∑ j : Fin p, ‖g j‖ ^ 2 ≤ (2 : ℝ) ^ p * ‖g last‖ ^ 2 := by
    calc ∑ j : Fin p, ‖g j‖ ^ 2
        ≤ ∑ j : Fin p, (2 : ℝ) ^ (p - 1 - j.val) * ‖g last‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hchain j
      _ = (∑ j : Fin p, (2 : ℝ) ^ (p - 1 - j.val)) * ‖g last‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ p * ‖g last‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hsum_geom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ n := by
            intro n; induction n with
            | zero => simp
            | succ n ihn => rw [Finset.sum_range_succ, pow_succ]; linarith
          have heq : ∑ j : Fin p, (2 : ℝ) ^ (p - 1 - j.val) =
              ∑ i ∈ Finset.range p, (2 : ℝ) ^ i := by
            rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ (p - 1 - j)) p,
              ← Finset.sum_range_reflect]
            exact Finset.sum_congr rfl fun i hi => by
              have := Finset.mem_range.mp hi; congr 1; omega
          rw [heq]; exact hsum_geom p
  have hd_ge : r_in ≤ ‖d‖ := by
    have : ‖d‖ = ‖listIntToEuc p y - listIntToEuc p t‖ := norm_sub_rev _ _
    rw [this]; exact hfar
  have hglast_lo : 4 * r_in ^ 2 ≤ (2 : ℝ) ^ p * ‖g last‖ ^ 2 := by
    have h1 : r_in ^ 2 ≤ ‖d‖ ^ 2 := by nlinarith
    have h2 : ‖d‖ ^ 2 ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ p * ‖g last‖ ^ 2) :=
      le_trans hd_sq_le (mul_le_mul_of_nonneg_left hsum_g_le (by norm_num))
    linarith
  have hinner_diff : inner ℝ (g last) (z - listIntToEuc p t) =
      (c last - c_t last) * ‖g last‖ ^ 2 := by
    have hsub : z - listIntToEuc p t = ∑ j : Fin p, (c j - c_t j) • listRealRows p B_red j := by
      rw [hc, hc_t, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [sub_smul]
    rw [hsub, inner_sum, Finset.sum_eq_single last]
    · rw [inner_smul_right, inner_gramSchmidt_self_right]; rfl
    · intro j _ hjlast
      have hlt : j < last := Fin.lt_def.mpr (by
        have hne : j.val ≠ p - 1 := fun hv => hjlast (Fin.ext hv)
        have := j.isLt; dsimp [last]; omega)
      rw [inner_smul_right]
      have horth : inner ℝ (g last) (listRealRows p B_red j) = 0 := by
        rw [real_inner_comm]
        have hmem := gramSchmidt_mem_orthogonal_span_Iio ℝ (listRealRows p B_red) last
        rw [Submodule.mem_orthogonal] at hmem
        exact hmem _ (Submodule.subset_span ⟨j, hlt, rfl⟩)
      rw [horth, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ last) hm
  have hcs : |c last - c_t last| * ‖g last‖ ^ 2 ≤ ‖g last‖ * R_out := by
    have h1 : |inner ℝ (g last) (z - listIntToEuc p t)| ≤
        ‖g last‖ * ‖z - listIntToEuc p t‖ := abs_real_inner_le_norm _ _
    rw [hinner_diff, abs_mul, abs_of_nonneg (sq_nonneg ‖g last‖)] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  have hglast_pos : 0 < ‖g last‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero last hli_red)
  have hcs_div : |c last - c_t last| * ‖g last‖ ≤ R_out := by nlinarith
  have hsq_final : (|c last - c_t last| * (2 * r_in)) ^ 2 ≤ (R_out * (2 : ℝ) ^ p) ^ 2 := by
    have h1 : (|c last - c_t last| * ‖g last‖) ^ 2 ≤ R_out ^ 2 := by
      have hnn : 0 ≤ |c last - c_t last| * ‖g last‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      nlinarith
    have h2p_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    calc (|c last - c_t last| * (2 * r_in)) ^ 2
        = (c last - c_t last) ^ 2 * (4 * r_in ^ 2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ (c last - c_t last) ^ 2 * ((2 : ℝ) ^ p * ‖g last‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hglast_lo (sq_nonneg _)
      _ = (2 : ℝ) ^ p * (|c last - c_t last| * ‖g last‖) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (2 : ℝ) ^ p * R_out ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((2 : ℝ) ^ p) ^ 2 * R_out ^ 2 := by
          have : (2 : ℝ) ^ p ≤ ((2 : ℝ) ^ p) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = (R_out * (2 : ℝ) ^ p) ^ 2 := by ring
  have hlin : |c last - c_t last| * (2 * r_in) ≤ R_out * (2 : ℝ) ^ p := by
    have hnn1 : 0 ≤ |c last - c_t last| * (2 * r_in) := by positivity
    have hnn2 : 0 ≤ R_out * (2 : ℝ) ^ p := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact hlin

end

end Papers.arxiv_2312_01804
