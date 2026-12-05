module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix Marginalization of Protocol Distributions

Establishes prefix marginalization identities for `IsProtocolDist`:
`p(x, y, m_0) = p(x, y) * p(m_0)`, exact prefix factorization on `p.support`, and
`condMsgGivenXY_eq` (`p(m_i | x, y, m_{<i}) = p(m_i | x, m_{<i})` for odd `i`, and `y` for even).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section ProtocolMarginal

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Prefix marginalization of protocol distributions (`IsProtocolDist`) -/

omit [Fintype X] [Fintype Y] in
/-- For any protocol distribution `p`, `p(x, y, m_{\le k})` is bounded above by the product of
`p(x, y) * p(m_0)` and the first `k` conditional message probabilities. -/
theorem IsProtocolDist.margXYPrefixLE_le_prod [Finite X] [Finite Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (k : Fin (r + 1)) (x : X) (y : Y) (m : Transcript M) :
    (margXYPrefixLE p k (x, y, prefixLE m k)).toReal ≤
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
        ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k.val },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun j => Fintype.ofFinite (M j)
  -- Downward induction on `d = r - k.val`.
  suffices h : ∀ (d : ℕ) (k : Fin (r + 1)), r - k.val = d → ∀ x y m,
      (margXYPrefixLE p k (x, y, prefixLE m k)).toReal ≤
        (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
          ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m by
    exact h (r - k.val) k rfl x y m
  intro d
  induction d with
  | zero =>
    intro k hk x y m
    have hkr : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (show k.val = r by have := k.isLt; omega)
    subst hkr
    -- At `k = r`, `prefixLE m ⟨r, _⟩` determines `m` uniquely.
    have hEq : (margXYPrefixLE p ⟨r, Nat.lt_succ_self r⟩
        (x, y, prefixLE m ⟨r, Nat.lt_succ_self r⟩)).toReal = (p (x, y, m)).toReal := by
      rw [margXYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      rw [Finset.sum_eq_single (x, y, m)]
      · simp
      · intro u _ hu
        have hne : (x, y, prefixLE m ⟨r, Nat.lt_succ_self r⟩) ≠
            (u.1, u.2.1, prefixLE u.2.2 ⟨r, Nat.lt_succ_self r⟩) := by
          intro heq
          apply hu
          simp only [Prod.mk.injEq] at heq
          rcases u with ⟨x', y', m'⟩
          rcases heq with ⟨rfl, rfl, hm'⟩
          have hmf : m = m' := funext fun j =>
            congrFun hm' ⟨j, Nat.le_of_lt_succ j.isLt⟩
          rw [hmf]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq, hp x y m]
    refine le_of_eq (congrArg _ ?_)
    let e : { i : Fin (r + 1) // 0 < i.val } ≃
        { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ r } :=
      { toFun := fun i => ⟨i.1, i.2, Nat.le_of_lt_succ i.1.isLt⟩
        invFun := fun i => ⟨i.1, i.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  | succ d ih =>
    intro k hk x y m
    have hk_lt : k.val < r := by omega
    let k1 : Fin (r + 1) := ⟨k.val + 1, by omega⟩
    have hk1_eq : r - k1.val = d := by dsimp [k1]; omega
    -- Update transcript `m` at coordinate `k1` to value `v : M k1`.
    let upd : M k1 → Transcript M := fun v j => if h : j = k1 then h ▸ v else m j
    -- Sum the `k1` bound over `v : M k1`.
    have hsum_lhs : (margXYPrefixLE p k (x, y, prefixLE m k)).toReal =
        ∑ v : M k1, (margXYPrefixLE p k1 (x, y, prefixLE (upd v) k1)).toReal := by
      have hmap : ∀ (j : Fin (r + 1)) (u : Transcript M),
          (margXYPrefixLE p j (x, y, prefixLE u j)).toReal =
            ∑ t : X × Y × Transcript M,
              (if (x, y, prefixLE u j) = (t.1, t.2.1, prefixLE t.2.2 j) then p t else 0).toReal :=
        fun j u => by
          rw [margXYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      rw [hmap k m]
      simp_rw [hmap k1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hpre : (x, y, prefixLE m k) = (t.1, t.2.1, prefixLE t.2.2 k)
      · rw [Finset.sum_eq_single (t.2.2 k1)]
        · have heq1 : (x, y, prefixLE (upd (t.2.2 k1)) k1) = (t.1, t.2.1, prefixLE t.2.2 k1) := by
            simp only [Prod.mk.injEq] at hpre ⊢
            refine ⟨hpre.1, hpre.2.1, funext fun j => ?_⟩
            by_cases hj : j.1 = k1
            · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, upd]
            · have hj_le : j.1.val ≤ k.val := by
                have := j.2; have : j.1.val ≠ k1.val :=
                  fun h => hj (Fin.ext h); dsimp [k1] at *; omega
              have := congrFun hpre.2.2 ⟨j.1, hj_le⟩
              simpa [prefixLE_apply, upd, hj] using this
          simp [hpre, heq1]
        · intro v _ hv
          have hne : (x, y, prefixLE (upd v) k1) ≠ (t.1, t.2.1, prefixLE t.2.2 k1) := by
            intro heq
            simp only [Prod.mk.injEq] at heq
            have := congrFun heq.2.2 ⟨k1, le_rfl⟩
            simp only [prefixLE_apply, upd, ↓reduceDIte] at this
            exact hv this
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hpre, ↓reduceIte, ENNReal.toReal_zero]
        refine (Finset.sum_eq_zero fun v _ => ?_).symm
        have hne : (x, y, prefixLE (upd v) k1) ≠ (t.1, t.2.1, prefixLE t.2.2 k1) := by
          intro heq
          apply hpre
          simp only [Prod.mk.injEq] at heq ⊢
          refine ⟨heq.1, heq.2.1, funext fun j => ?_⟩
          have hj_ne : j.1 ≠ k1 := by
            intro h; have := congrArg Fin.val h; dsimp [k1] at this; have := j.2; omega
          have := congrFun heq.2.2 ⟨j.1, by have := j.2; dsimp [k1]; omega⟩
          simpa [prefixLE_apply, upd, hj_ne] using this
        simp [hne]
    rw [hsum_lhs]
    have hstep := fun v : M k1 => ih k1 hk1_eq x y (upd v)
    refine (Finset.sum_le_sum fun v _ => hstep v).trans ?_
    -- Factor out the `≤ k` product (independent of `v`) and sum the `k1` factor over `v`.
    have hfactor : ∀ v : M k1,
        (margXY p (x, y)).toReal * (margM0 p (upd v 0)).toReal *
          (∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k1.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd v)
            else condMsgGivenY p i.1 y (upd v)) =
        ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
          ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) *
          (if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
           else condMsgGivenY p k1 y (upd v)) := by
      intro v
      have h0 : upd v 0 = m 0 := by
        have hne : (0 : Fin (r + 1)) ≠ k1 := by
          intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
        simp [upd, hne]
      rw [h0]
      let ek1 : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k1.val } :=
        ⟨k1, by dsimp [k1]; omega, le_rfl⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ek1)]
      have hrest : (∏ i ∈ Finset.univ.erase ek1,
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd v)
          else condMsgGivenY p i.1 y (upd v)) =
          ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
            have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
            have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
            have := i.2.2; dsimp [k1] at *; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z => z.1) h))
          (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; dsimp [k1]; omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by
              have hval := congrArg (fun z => z.1.val) h
              dsimp [ek1, k1] at hval; have := j.2.2; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => ?_)
        dsimp only
        have hle_k : i.1.val ≤ k.val := by
          have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
          have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
          have := i.2.2; dsimp [k1] at *; omega
        have hpreLT : prefixLT (upd v) i.1 = prefixLT m i.1 := funext fun j => by
          have : j.1 ≠ k1 := by
            intro h; have := congrArg Fin.val h; have := j.2; dsimp [k1] at *; omega
          simp [prefixLT_apply, upd, this]
        have hpreLE : prefixLE (upd v) i.1 = prefixLE m i.1 := funext fun j => by
          have : j.1 ≠ k1 := by
            intro h; have := congrArg Fin.val h; have := j.2; dsimp [k1] at *; omega
          simp [prefixLE_apply, upd, this]
        simp only [condMsgGivenX_eq_div, condMsgGivenY_eq_div, hpreLT, hpreLE]
      rw [hrest]; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have hsum_v : (∑ v : M k1, if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
        else condMsgGivenY p k1 y (upd v)) ≤ 1 := by
      have hlt_eq : ∀ v : M k1, prefixLT (upd v) k1 = prefixLT m k1 := fun v => funext fun j => by
        have : j.1 ≠ k1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simp [prefixLT_apply, upd, this]
      split_ifs with hodd
      · by_cases hden : (margXPrefixLT p k1 (x, prefixLT m k1)).toReal = 0
        · simp [condMsgGivenX_eq_div, hlt_eq, hden]
        · have hden_pos : 0 < (margXPrefixLT p k1 (x, prefixLT m k1)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden)
          simp_rw [condMsgGivenX_eq_div, hlt_eq]
          rw [← Finset.sum_div, div_le_one hden_pos]
          -- `∑_v p(x, m_{<k1}, v) = p(x, m_{<k1})`
          have htot : (∑ v : M k1, (margXPrefixLE p k1 (x, prefixLE (upd v) k1)).toReal) =
              (margXPrefixLT p k1 (x, prefixLT m k1)).toReal := by
            have hm1 : ∀ v : M k1, (margXPrefixLE p k1 (x, prefixLE (upd v) k1)).toReal =
                ∑ t : X × Y × Transcript M,
                  (if (x, prefixLE (upd v) k1) = (t.1, prefixLE t.2.2 k1) then p t else 0).toReal :=
              fun v => by
                rw [margXPrefixLE_eq_map, PMF.map_apply, tsum_fintype,
                  ENNReal.toReal_sum (fun _ _ => by
                  split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
                exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
            simp_rw [hm1]
            rw [Finset.sum_comm, margXPrefixLT_eq_map, PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => by
                split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases hpre : (x, prefixLT m k1) = (t.1, prefixLT t.2.2 k1)
            · rw [Finset.sum_eq_single (t.2.2 k1)]
              · have heq1 : (x, prefixLE (upd (t.2.2 k1)) k1) = (t.1, prefixLE t.2.2 k1) := by
                  simp only [Prod.mk.injEq] at hpre ⊢
                  refine ⟨hpre.1, funext fun j => ?_⟩
                  by_cases hj : j.1 = k1
                  · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, upd]
                  · have hj_lt : j.1.val < k1.val := by
                      have := j.2; have : j.1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                    have := congrFun hpre.2 ⟨j.1, hj_lt⟩
                    simpa [prefixLE_apply, prefixLT_apply, upd, hj] using this
                simp [hpre, heq1]
              · intro v _ hv
                have hne : (x, prefixLE (upd v) k1) ≠ (t.1, prefixLE t.2.2 k1) := by
                  intro heq; simp only [Prod.mk.injEq] at heq
                  have := congrFun heq.2 ⟨k1, le_rfl⟩
                  simp only [prefixLE_apply, upd, ↓reduceDIte] at this; exact hv this
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hpre, ↓reduceIte, ENNReal.toReal_zero]
              refine Finset.sum_eq_zero fun v _ => ?_
              have hne : (x, prefixLE (upd v) k1) ≠ (t.1, prefixLE t.2.2 k1) := by
                intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
                refine ⟨heq.1, funext fun j => ?_⟩
                have hj_ne : j.1 ≠ k1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
                have := congrFun heq.2 ⟨j.1, le_of_lt j.2⟩
                simpa [prefixLE_apply, prefixLT_apply, upd, hj_ne] using this
              simp [hne]
          exact le_of_eq htot
      · by_cases hden : (margYPrefixLT p k1 (y, prefixLT m k1)).toReal = 0
        · simp [condMsgGivenY_eq_div, hlt_eq, hden]
        · have hden_pos : 0 < (margYPrefixLT p k1 (y, prefixLT m k1)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden)
          simp_rw [condMsgGivenY_eq_div, hlt_eq]
          rw [← Finset.sum_div, div_le_one hden_pos]
          have htot : (∑ v : M k1, (margYPrefixLE p k1 (y, prefixLE (upd v) k1)).toReal) =
              (margYPrefixLT p k1 (y, prefixLT m k1)).toReal := by
            have hm1 : ∀ v : M k1, (margYPrefixLE p k1 (y, prefixLE (upd v) k1)).toReal =
                ∑ t : X × Y × Transcript M,
                  (if (y, prefixLE (upd v) k1) =
                    (t.2.1, prefixLE t.2.2 k1) then p t else 0).toReal :=
              fun v => by
                rw [margYPrefixLE_eq_map, PMF.map_apply, tsum_fintype,
                  ENNReal.toReal_sum (fun _ _ => by
                  split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
                exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
            simp_rw [hm1]
            rw [Finset.sum_comm, margYPrefixLT_eq_map, PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => by
                split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases hpre : (y, prefixLT m k1) = (t.2.1, prefixLT t.2.2 k1)
            · rw [Finset.sum_eq_single (t.2.2 k1)]
              · have heq1 : (y, prefixLE (upd (t.2.2 k1)) k1) = (t.2.1, prefixLE t.2.2 k1) := by
                  simp only [Prod.mk.injEq] at hpre ⊢
                  refine ⟨hpre.1, funext fun j => ?_⟩
                  by_cases hj : j.1 = k1
                  · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, upd]
                  · have hj_lt : j.1.val < k1.val := by
                      have := j.2; have : j.1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                    have := congrFun hpre.2 ⟨j.1, hj_lt⟩
                    simpa [prefixLE_apply, prefixLT_apply, upd, hj] using this
                simp [hpre, heq1]
              · intro v _ hv
                have hne : (y, prefixLE (upd v) k1) ≠ (t.2.1, prefixLE t.2.2 k1) := by
                  intro heq; simp only [Prod.mk.injEq] at heq
                  have := congrFun heq.2 ⟨k1, le_rfl⟩
                  simp only [prefixLE_apply, upd, ↓reduceDIte] at this; exact hv this
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hpre, ↓reduceIte, ENNReal.toReal_zero]
              refine Finset.sum_eq_zero fun v _ => ?_
              have hne : (y, prefixLE (upd v) k1) ≠ (t.2.1, prefixLE t.2.2 k1) := by
                intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
                refine ⟨heq.1, funext fun j => ?_⟩
                have hj_ne : j.1 ≠ k1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
                have := congrFun heq.2 ⟨j.1, le_of_lt j.2⟩
                simpa [prefixLE_apply, prefixLT_apply, upd, hj_ne] using this
              simp [hne]
          exact le_of_eq htot
    have hnn_pref : 0 ≤ (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
        ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k.val },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Finset.prod_nonneg fun _ _ => by
          split_ifs <;> exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact (mul_le_mul_of_nonneg_left hsum_v hnn_pref).trans (by rw [mul_one])

omit [Fintype X] [Fintype Y] in
/-- For any protocol distribution `p`, `m_0` is independent of `(x, y)`:
`p(x, y, m_0) = p(x, y) * p(m_0)`. -/
theorem IsProtocolDist.margXYPrefixLE_zero_eq [Finite X] [Finite Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (x : X) (y : Y) (m : Transcript M) :
    (margXYPrefixLE p 0 (x, y, prefixLE m 0)).toReal =
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun j => Fintype.ofFinite (M j)
  let p0 : M 0 → PrefixLE M 0 := fun m0 j =>
    (Fin.ext (Nat.eq_zero_of_le_zero j.2) : j.1 = 0).symm ▸ m0
  -- By `margXYPrefixLE_le_prod` at `k = 0`, LHS ≤ RHS for every `m_0`, and both sum to `p(x, y)`.
  have hle : ∀ m0 : M 0,
      (margXYPrefixLE p 0 (x, y, p0 m0)).toReal ≤
        (margXY p (x, y)).toReal * (margM0 p m0).toReal := by
    intro m0
    let m' : Transcript M := fun j => if h : j = 0 then h ▸ m0 else m j
    have h0 := hp.margXYPrefixLE_le_prod 0 x y m'
    have hpre : prefixLE m' 0 = p0 m0 := funext fun j => by
      rcases j with ⟨j1, hj1⟩
      have hj0 : j1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj1)
      subst hj0; rw [prefixLE_apply]; simp [m', p0]
    have hm0 : m' 0 = m0 := by simp [m']
    have hempty : IsEmpty { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ (0 : Fin (r + 1)).val } :=
      ⟨fun i => by have := i.2.1; have := i.2.2; simp only [Fin.val_zero] at this; omega⟩
    rw [hpre, hm0, Finset.prod_eq_one (fun i _ => (hempty.false i).elim), mul_one] at h0
    exact h0
  have hsum : (∑ m0 : M 0, (margXYPrefixLE p 0 (x, y, p0 m0)).toReal) =
      ∑ m0 : M 0, (margXY p (x, y)).toReal * (margM0 p m0).toReal := by
    rw [← Finset.mul_sum, PMF.sum_toReal, mul_one]
    have h1 : ∀ m0 : M 0, (margXYPrefixLE p 0 (x, y, p0 m0)).toReal =
        ∑ t : X × Y × Transcript M,
          (if (x, y, p0 m0) = (t.1, t.2.1, prefixLE t.2.2 0) then p t else 0).toReal :=
      fun m0 => by
        rw [margXYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    simp_rw [h1]
    rw [Finset.sum_comm, margXY_eq_map, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hxy : (x, y) = (t.1, t.2.1)
    · rw [Finset.sum_eq_single (t.2.2 0)]
      · have heq : (x, y, p0 (t.2.2 0)) = (t.1, t.2.1, prefixLE t.2.2 0) := by
          simp only [Prod.mk.injEq] at hxy ⊢
          exact ⟨hxy.1, hxy.2, funext fun ⟨j1, hj1⟩ => by
            have hj0 : j1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj1)
            subst hj0; rw [prefixLE_apply]⟩
        simp [hxy, heq]
      · intro m0 _ hm0
        have hne : (x, y, p0 m0) ≠ (t.1, t.2.1, prefixLE t.2.2 0) := by
          intro heq; simp only [Prod.mk.injEq] at heq
          have := congrFun heq.2.2 ⟨0, le_rfl⟩
          simp only [p0, prefixLE_apply] at this
          exact hm0 this
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxy, ↓reduceIte, ENNReal.toReal_zero]
      refine Finset.sum_eq_zero fun m0 _ => ?_
      have hne : (x, y, p0 m0) ≠ (t.1, t.2.1, prefixLE t.2.2 0) := by
        intro heq; apply hxy; simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1, heq.2.1⟩
      simp [hne]
  have heq_all : ∀ m0 : M 0, (margXYPrefixLE p 0 (x, y, p0 m0)).toReal =
      (margXY p (x, y)).toReal * (margM0 p m0).toReal := by
    intro m0
    by_contra hne
    have hlt : (margXYPrefixLE p 0 (x, y, p0 m0)).toReal <
        (margXY p (x, y)).toReal * (margM0 p m0).toReal := lt_of_le_of_ne (hle m0) hne
    have := Finset.sum_lt_sum (fun m0' _ => hle m0') ⟨m0, Finset.mem_univ m0, hlt⟩
    linarith
  have hpre : prefixLE m 0 = p0 (m 0) := funext fun ⟨j1, hj1⟩ => by
    have hj0 : j1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj1)
    subst hj0; rw [prefixLE_apply]
  rw [hpre]
  exact heq_all (m 0)

omit [Fintype X] [Fintype Y] in
/-- On the support of a protocol distribution `p`, every prefix marginal satisfies exact
factorization. -/
theorem IsProtocolDist.margXYPrefixLE_eq_of_mem_support [Finite X] [Finite Y]
    {r : ℕ} {M : Fin (r + 1) → Type*}
    [∀ j, Finite (M j)] {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (k : Fin (r + 1)) {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support) :
    (margXYPrefixLE p k (x, y, prefixLE m k)).toReal =
      (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
        ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k.val },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun j => Fintype.ofFinite (M j)
  -- Combine `≤` from `margXYPrefixLE_le_prod` with `≥` from multiplying `(r - k)` remaining factors
  -- (each of which is `≤ 1` and multiplies `margXYPrefixLE p k` down to `p (x, y, m)`!).
  -- Actually, even simpler: prove by induction on `k` that for ALL `(x, y, m) ∈ p.support`,
  -- `margXYPrefixLE p k = F_k` using `margXYPrefixLE_le_prod` + the fact that at `k = r` they are
  -- equal, and `F_k > 0` on `p.support`!
  -- Wait: for `(x, y, m) ∈ p.support`, at EVERY step `j > k`, `p(x, m_{<j}) > 0` and
  -- `p(y, m_{<j}) > 0`, so `∑_v factor_j(v) = 1`!
  -- Even simpler: let `g(u)` be `margXYPrefixLE p k (x, y, prefixLE u k)` for `u` with same `≤ k`
  -- prefix; wait: we just repeat the downward induction for `m` with `(x, y, m) ∈ p.support`!
  -- Wait: in the downward step `k + 1 → k`, `upd v` might NOT be in `p.support`, so we need
  -- `margXYPrefixLE p (k+1) (x, y, prefixLE (upd v) (k+1)) ≤ F_{k+1} (upd v)` (which we ALREADY
  -- HAVE for ALL `v`!) and notice that if STRICT `<` held at `k` for `(x, y, m) ∈ p.support`,
  -- then `margXYPrefixLE p 0 < F_0` would follow by induction... NO, even better:
  -- For ANY `k` and ANY `(x, y, m) ∈ p.support`, `F_k (x, y, m) > 0` and `margXYPrefixLE p k > 0`.
  -- Check: `p(x, y, m) = F_r = F_k * ∏_{j > k} factor_j`!
  -- Let's prove `∀ k, (x, y, m) ∈ p.support → margXYPrefixLE p k = F_k` by UPWARD induction on `k`?
  -- No, `p(x, y, m_0) = F_0` is ALREADY proved! What about `k → k + 1`?
  -- Wait: at step `k → k + 1`, `margXYPrefixLE p k = ∑_v margXYPrefixLE p (k+1) (upd v)`,
  -- and `∑_v F_{k+1} (upd v) = F_k * ∑_v factor_{k+1}(v) = F_k * 1 = F_k` (because `(x, y, m) ∈
  -- p.support`
  -- gives `p(x, m_{\le k}) > 0` and `p(y, m_{\le k}) > 0`!).
  -- Since `margXYPrefixLE p (k+1) (upd v) ≤ F_{k+1} (upd v)` for EVERY `v`, and their sums over
  -- `v` are BOTH equal to `F_k` (by IH!), EQUALITY MUST HOLD FOR EVERY `v` (in particular `v = m
  -- (k+1)`)!!
  -- OH!! UPWARD INDUCTION FROM `k = 0` IS 8 LINES!!
  suffices h : ∀ (n : ℕ) (hn : n < r + 1),
      (margXYPrefixLE p ⟨n, hn⟩ (x, y, prefixLE m ⟨n, hn⟩)).toReal =
        (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
          ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m by
    exact h k.val k.isLt
  intro n
  induction n with
  | zero =>
    intro hn
    have h0 := hp.margXYPrefixLE_zero_eq x y m
    have hempty : IsEmpty { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ 0 } :=
      ⟨fun i => by omega⟩
    rw [Finset.prod_eq_one (fun i _ => (hempty.false i).elim), mul_one]
    exact h0
  | succ n ih =>
    intro hn
    let k : Fin (r + 1) := ⟨n, by omega⟩
    let k1 : Fin (r + 1) := ⟨n + 1, hn⟩
    let upd : M k1 → Transcript M := fun v j => if h : j = k1 then h ▸ v else m j
    have hih := ih (by omega)
    have hle_all : ∀ v : M k1,
        (margXYPrefixLE p k1 (x, y, prefixLE (upd v) k1)).toReal ≤
          (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
            (∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n },
              if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) *
            (if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
             else condMsgGivenY p k1 y (upd v)) := by
      intro v
      have h0 := hp.margXYPrefixLE_le_prod k1 x y (upd v)
      have hm0 : upd v 0 = m 0 := by
        have hne : (0 : Fin (r + 1)) ≠ k1 := by
          intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
        simp [upd, hne]
      rw [hm0] at h0
      refine h0.trans_eq ?_
      let ek1 : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ k1.val } :=
        ⟨k1, by dsimp [k1]; omega, le_rfl⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ek1)]
      have hrest : (∏ i ∈ Finset.univ.erase ek1,
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x (upd v)
          else condMsgGivenY p i.1 y (upd v)) =
          ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
            have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
            have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
            have := i.2.2; dsimp [k1] at *; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z => z.1) h))
          (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; dsimp [k1]; omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by
              have hval := congrArg (fun z => z.1.val) h
              dsimp [ek1, k1] at hval; have := j.2.2; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => ?_)
        dsimp only
        have hpreLT : prefixLT (upd v) i.1 = prefixLT m i.1 := funext fun j => by
          have : j.1 ≠ k1 := by
            have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
            have hi_le : i.1.val ≤ n := by
              have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
              have := i.2.2; dsimp [k1] at *; omega
            intro h; have := congrArg Fin.val h; have := j.2; dsimp [k1] at *; omega
          simp [prefixLT_apply, upd, this]
        have hpreLE : prefixLE (upd v) i.1 = prefixLE m i.1 := funext fun j => by
          have : j.1 ≠ k1 := by
            have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
            have hi_le : i.1.val ≤ n := by
              have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
              have := i.2.2; dsimp [k1] at *; omega
            intro h; have := congrArg Fin.val h; have := j.2; dsimp [k1] at *; omega
          simp [prefixLE_apply, upd, this]
        simp only [condMsgGivenX_eq_div, condMsgGivenY_eq_div, hpreLT, hpreLE]
      rw [hrest]; ring
    -- Sum of LHS over `v` equals `margXYPrefixLE p k`.
    have hsum_lhs : (∑ v : M k1, (margXYPrefixLE p k1 (x, y, prefixLE (upd v) k1)).toReal) =
        (margXYPrefixLE p k (x, y, prefixLE m k)).toReal := by
      have hm1 : ∀ (j : Fin (r + 1)) (u : Transcript M),
          (margXYPrefixLE p j (x, y, prefixLE u j)).toReal =
            ∑ t : X × Y × Transcript M,
              (if (x, y, prefixLE u j) = (t.1, t.2.1, prefixLE t.2.2 j) then p t else 0).toReal :=
        fun j u => by
          rw [margXYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      simp_rw [hm1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hpre : (x, y, prefixLE m k) = (t.1, t.2.1, prefixLE t.2.2 k)
      · rw [Finset.sum_eq_single (t.2.2 k1)]
        · have heq1 : (x, y, prefixLE (upd (t.2.2 k1)) k1) = (t.1, t.2.1, prefixLE t.2.2 k1) := by
            simp only [Prod.mk.injEq] at hpre ⊢
            refine ⟨hpre.1, hpre.2.1, funext fun j => ?_⟩
            by_cases hj : j.1 = k1
            · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, upd]
            · have hj_le : j.1.val ≤ k.val := by
                have := j.2; have : j.1.val ≠ k1.val :=
                  fun h => hj (Fin.ext h); dsimp [k, k1] at *; omega
              have := congrFun hpre.2.2 ⟨j.1, hj_le⟩
              simpa [prefixLE_apply, upd, hj] using this
          simp [hpre, heq1]
        · intro v _ hv
          have hne : (x, y, prefixLE (upd v) k1) ≠ (t.1, t.2.1, prefixLE t.2.2 k1) := by
            intro heq; simp only [Prod.mk.injEq] at heq
            have := congrFun heq.2.2 ⟨k1, le_rfl⟩
            simp only [prefixLE_apply, upd, ↓reduceDIte] at this; exact hv this
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hpre, ↓reduceIte, ENNReal.toReal_zero]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hne : (x, y, prefixLE (upd v) k1) ≠ (t.1, t.2.1, prefixLE t.2.2 k1) := by
          intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
          refine ⟨heq.1, heq.2.1, funext fun j => ?_⟩
          have hj_ne : j.1 ≠ k1 := by
            intro h; have := congrArg Fin.val h; have := j.2; dsimp [k, k1] at *; omega
          have := congrFun heq.2.2 ⟨j.1, by have := j.2; dsimp [k, k1] at *; omega⟩
          simpa [prefixLE_apply, upd, hj_ne] using this
        simp [hne]
    -- Sum of `factor_{k1}` over `v` equals `1` because `(x, y, m) ∈ p.support`.
    have hsum_fac : (∑ v : M k1, if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
        else condMsgGivenY p k1 y (upd v)) = 1 := by
      have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hmem
      have hlt_eq : ∀ v : M k1, prefixLT (upd v) k1 = prefixLT m k1 := fun v => funext fun j => by
        have : j.1 ≠ k1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simp [prefixLT_apply, upd, this]
      have hden_x : 0 < (margXPrefixLT p k1 (x, prefixLT m k1)).toReal := by
        have hle : (p (x, y, m)).toReal ≤ (margXPrefixLT p k1 (x, prefixLT m k1)).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply p (fun t => (t.1, prefixLT t.2.2 k1)) (x, y, m))
        linarith
      have hden_y : 0 < (margYPrefixLT p k1 (y, prefixLT m k1)).toReal := by
        have hle : (p (x, y, m)).toReal ≤ (margYPrefixLT p k1 (y, prefixLT m k1)).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply p (fun t => (t.2.1, prefixLT t.2.2 k1)) (x, y, m))
        linarith
      split_ifs with hodd
      · simp_rw [condMsgGivenX_eq_div, hlt_eq]
        rw [← Finset.sum_div, div_eq_one_iff_eq hden_x.ne']
        have hm1 : ∀ v : M k1, (margXPrefixLE p k1 (x, prefixLE (upd v) k1)).toReal =
            ∑ t : X × Y × Transcript M,
              (if (x, prefixLE (upd v) k1) = (t.1, prefixLE t.2.2 k1) then p t else 0).toReal :=
          fun v => by
            rw [margXPrefixLE_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        simp_rw [hm1]
        rw [Finset.sum_comm, margXPrefixLT_eq_map, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hpre : (x, prefixLT m k1) = (t.1, prefixLT t.2.2 k1)
        · rw [Finset.sum_eq_single (t.2.2 k1)]
          · have heq1 : (x, prefixLE (upd (t.2.2 k1)) k1) = (t.1, prefixLE t.2.2 k1) := by
              simp only [Prod.mk.injEq] at hpre ⊢
              refine ⟨hpre.1, funext fun j => ?_⟩
              by_cases hj : j.1 = k1
              · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, upd]
              · have hj_lt : j.1.val < k1.val := by
                  have := j.2; have : j.1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                have := congrFun hpre.2 ⟨j.1, hj_lt⟩
                simpa [prefixLE_apply, prefixLT_apply, upd, hj] using this
            simp [hpre, heq1]
          · intro v _ hv
            have hne : (x, prefixLE (upd v) k1) ≠ (t.1, prefixLE t.2.2 k1) := by
              intro heq; simp only [Prod.mk.injEq] at heq
              have := congrFun heq.2 ⟨k1, le_rfl⟩
              simp only [prefixLE_apply, upd, ↓reduceDIte] at this; exact hv this
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hpre, ↓reduceIte, ENNReal.toReal_zero]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : (x, prefixLE (upd v) k1) ≠ (t.1, prefixLE t.2.2 k1) := by
            intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
            refine ⟨heq.1, funext fun j => ?_⟩
            have hj_ne : j.1 ≠ k1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
            have := congrFun heq.2 ⟨j.1, le_of_lt j.2⟩
            simpa [prefixLE_apply, prefixLT_apply, upd, hj_ne] using this
          simp [hne]
      · simp_rw [condMsgGivenY_eq_div, hlt_eq]
        rw [← Finset.sum_div, div_eq_one_iff_eq hden_y.ne']
        have hm1 : ∀ v : M k1, (margYPrefixLE p k1 (y, prefixLE (upd v) k1)).toReal =
            ∑ t : X × Y × Transcript M,
              (if (y, prefixLE (upd v) k1) = (t.2.1, prefixLE t.2.2 k1) then p t else 0).toReal :=
          fun v => by
            rw [margYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        simp_rw [hm1]
        rw [Finset.sum_comm, margYPrefixLT_eq_map, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hpre : (y, prefixLT m k1) = (t.2.1, prefixLT t.2.2 k1)
        · rw [Finset.sum_eq_single (t.2.2 k1)]
          · have heq1 : (y, prefixLE (upd (t.2.2 k1)) k1) = (t.2.1, prefixLE t.2.2 k1) := by
              simp only [Prod.mk.injEq] at hpre ⊢
              refine ⟨hpre.1, funext fun j => ?_⟩
              by_cases hj : j.1 = k1
              · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, upd]
              · have hj_lt : j.1.val < k1.val := by
                  have := j.2; have : j.1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                have := congrFun hpre.2 ⟨j.1, hj_lt⟩
                simpa [prefixLE_apply, prefixLT_apply, upd, hj] using this
            simp [hpre, heq1]
          · intro v _ hv
            have hne : (y, prefixLE (upd v) k1) ≠ (t.2.1, prefixLE t.2.2 k1) := by
              intro heq; simp only [Prod.mk.injEq] at heq
              have := congrFun heq.2 ⟨k1, le_rfl⟩
              simp only [prefixLE_apply, upd, ↓reduceDIte] at this; exact hv this
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hpre, ↓reduceIte, ENNReal.toReal_zero]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : (y, prefixLE (upd v) k1) ≠ (t.2.1, prefixLE t.2.2 k1) := by
            intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
            refine ⟨heq.1, funext fun j => ?_⟩
            have hj_ne : j.1 ≠ k1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
            have := congrFun heq.2 ⟨j.1, le_of_lt j.2⟩
            simpa [prefixLE_apply, prefixLT_apply, upd, hj_ne] using this
          simp [hne]
    -- Since `LHS(v) ≤ RHS(v)` for all `v` and `∑_v LHS(v) = ∑_v RHS(v)`, equality holds at `v = m
    -- k1`!
    have hsum_eq : (∑ v : M k1, (margXYPrefixLE p k1 (x, y, prefixLE (upd v) k1)).toReal) =
        ∑ v : M k1,
          (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
            (∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n },
              if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) *
            (if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd v)
             else condMsgGivenY p k1 y (upd v)) := by
      rw [hsum_lhs, hih, ← Finset.mul_sum, hsum_fac, mul_one]
    have hEq_mk1 : (margXYPrefixLE p k1 (x, y, prefixLE (upd (m k1)) k1)).toReal =
        (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
          (∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) *
          (if k1.val % 2 = 1 then condMsgGivenX p k1 x (upd (m k1))
           else condMsgGivenY p k1 y (upd (m k1))) := by
      by_contra hne
      have hlt := lt_of_le_of_ne (hle_all (m k1)) hne
      have := Finset.sum_lt_sum (fun v _ => hle_all v) ⟨m k1, Finset.mem_univ _, hlt⟩
      linarith
    have hupd_self : upd (m k1) = m := funext fun j => by
      by_cases hj : j = k1
      · subst hj; simp [upd]
      · simp [upd, hj]
    rw [hupd_self] at hEq_mk1
    rw [hEq_mk1]
    let ek1 : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n + 1 } := ⟨k1, by dsimp [k1]; omega, le_rfl⟩
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ek1)]
    have hrest : (∏ i ∈ Finset.univ.erase ek1,
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) =
        ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ n },
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m := by
      refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
          have hne : i ≠ ek1 := (Finset.mem_erase.mp hi).1
          have : i.1.val ≠ k1.val := fun h => hne (Subtype.ext (Fin.ext h))
          have := i.2.2; dsimp [k1] at *; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z => z.1) h))
        (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by
            have hval := congrArg (fun z => z.1.val) h
            dsimp [ek1, k1] at hval; have := j.2.2; omega,
            Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hrest]; ring

omit [Fintype X] [Fintype Y] in
/-- On the support of a protocol distribution `p`, `p(m_i | x, y, m_{< i}) = p(m_i | x, m_{< i})`
for odd `i`, and `= p(m_i | y, m_{< i})` for even `i > 0`. -/
theorem IsProtocolDist.condMsgGivenXY_eq [Finite X] [Finite Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p) {i : Fin (r + 1)} (hi : 0 < i.val)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support) :
    condMsgGivenXY p i x y m =
      if i.val % 2 = 1 then condMsgGivenX p i x m else condMsgGivenY p i y m := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun j => Fintype.ofFinite (M j)
  let im1 : Fin (r + 1) := ⟨i.val - 1, by omega⟩
  have hle_eq := hp.margXYPrefixLE_eq_of_mem_support i hmem
  have hlt_eq : (margXYPrefixLT p i (x, y, prefixLT m i)).toReal =
      (margXYPrefixLE p im1 (x, y, prefixLE m im1)).toReal := by
    rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map]
    -- Direct equality of indicator functions
    have hiff : ∀ t : X × Y × Transcript M,
        ((x, y, prefixLT m i) = (t.1, t.2.1, prefixLT t.2.2 i)) ↔
        ((x, y, prefixLE m im1) = (t.1, t.2.1, prefixLE t.2.2 im1)) := by
      intro t
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy, hm⟩
        refine ⟨hx, hy, funext fun j => ?_⟩
        exact congrFun hm ⟨j.1, by have := j.2; dsimp [im1] at this; omega⟩
      · rintro ⟨hx, hy, hm⟩
        refine ⟨hx, hy, funext fun j => ?_⟩
        exact congrFun hm ⟨j.1, by have := j.2; dsimp [im1]; omega⟩
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (x, y, prefixLT m i) = (t.1, t.2.1, prefixLT t.2.2 i)
    · simp [h, (hiff t).mp h]
    · simp [h, mt (hiff t).mpr h]
  have hlt_prod := hp.margXYPrefixLE_eq_of_mem_support im1 hmem
  have hlt_pos : 0 < (margXYPrefixLT p i (x, y, prefixLT m i)).toReal := by
    have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr hmem
    have hle : (p (x, y, m)).toReal ≤ (margXYPrefixLT p i (x, y, prefixLT m i)).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply p (fun t => (t.1, t.2.1, prefixLT t.2.2 i)) (x, y, m))
    linarith
  simp_rw [condMsgGivenXY_eq_div]
  rw [hle_eq, hlt_eq, hlt_prod]
  -- Split off `i` from the product up to `i`.
  let ei : { j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ i.val } := ⟨i, hi, le_rfl⟩
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ei)]
  have hrest : (∏ j ∈ Finset.univ.erase ei,
      if j.1.val % 2 = 1 then condMsgGivenX p j.1 x m else condMsgGivenY p j.1 y m) =
      ∏ j : { j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ im1.val },
        if j.1.val % 2 = 1 then condMsgGivenX p j.1 x m else condMsgGivenY p j.1 y m := by
    refine Finset.prod_bij (fun j hj => ⟨j.1, j.2.1, by
        have hne : j ≠ ei := (Finset.mem_erase.mp hj).1
        have : j.1.val ≠ i.val := fun h => hne (Subtype.ext (Fin.ext h))
        have := j.2.2; dsimp [im1]; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z => z.1) h))
      (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; dsimp [im1] at this; omega⟩,
        Finset.mem_erase.mpr ⟨fun h => by
          have hval := congrArg (fun z => z.1.val) h
          have hj2 := j.2.2
          dsimp [ei, im1] at hval hj2; have := hi; omega,
          Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hrest]
  have hden_ne : (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
      (∏ j : { j : Fin (r + 1) // 0 < j.val ∧ j.val ≤ im1.val },
        if j.1.val % 2 = 1 then condMsgGivenX p j.1 x m else condMsgGivenY p j.1 y m) ≠ 0 := by
    rw [← hlt_prod, ← hlt_eq]; exact hlt_pos.ne'
  rw [← mul_assoc ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal),
    mul_div_cancel_left₀ _ hden_ne]


end ProtocolMarginal

end Papers.arxiv_2312_03076
