module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2311_09370.RestrictedParity
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Degree Independent Sets and Theorem 18 (`arXiv:2311.09370`, §5.1)

Formalizes greedy independent sets in bounded-degree polynomial graphs, Lemmas 28–29
(`\label{lemma:low-degree-loses}`, `\label{lemma:low-degree-loses-all}` including the `φ = π/2`
endpoint witness and uniform `(π/4, π/2]` bound), and **Theorem 18**.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

@[simp]
private lemma zmod2_beq_zero_zero : ((0 : ZMod 2) == 0) = true :=
  rfl

@[simp]
private lemma zmod2_beq_one_zero : ((1 : ZMod 2) == 0) = false :=
  rfl

/-! ### Greedy independent set & Lemmas 28–29 -/

/-- Greedy independent-set lemma (`corr_may17.tex:1513-1514, 1560-1561`): in any simple graph `G`
and subset `W : Finset V` where every vertex in `W` has at most `t` neighbors inside `W`, there
exists an independent set `T ⊆ W` of `G` with `#W ≤ #T * (t + 1)`. -/
theorem exists_isIndepSet_subset_card_ge {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} {t : ℕ}
    (hdeg : ∀ v ∈ W, #(G.neighborFinset v ∩ W) ≤ t) :
    ∃ T ⊆ W, G.IsIndepSet (T : Set V) ∧ #W ≤ #T * (t + 1) := by
  classical
  suffices h : ∀ m : ℕ, ∀ W : Finset V, #W = m → (∀ v ∈ W, #(G.neighborFinset v ∩ W) ≤ t) →
      ∃ T ⊆ W, G.IsIndepSet (T : Set V) ∧ #W ≤ #T * (t + 1) from h #W W rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hWm hWdeg
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, empty_subset _, by simp [SimpleGraph.IsIndepSet, Set.Pairwise], by simp⟩
    · let N : Finset V := insert v (G.neighborFinset v ∩ W)
      let W' : Finset V := W \ N
      have hvN : v ∈ N := mem_insert_self v _
      have hv_not_W' : v ∉ W' := fun h ↦ (mem_sdiff.mp h).2 hvN
      have hW'_ssub : W' ⊂ W := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun heq ↦ hv_not_W' (heq ▸ hv)⟩
      have hW'_lt : #W' < m := hWm ▸ card_lt_card hW'_ssub
      have hN_card : #N ≤ t + 1 :=
        (card_insert_le v _).trans (Nat.add_le_add_right (hWdeg v hv) 1)
      have hW_le : #W ≤ #W' + (t + 1) := by
        have hsub : W ⊆ W' ∪ N := fun x hx ↦ by
          by_cases hxN : x ∈ N
          · exact mem_union_right _ hxN
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxN⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have hW'_deg : ∀ u ∈ W', #(G.neighborFinset u ∩ W') ≤ t := fun u hu ↦
        (card_le_card fun x hx ↦
          mem_inter.mpr ⟨(mem_inter.mp hx).1, sdiff_subset (mem_inter.mp hx).2⟩).trans
          (hWdeg u (sdiff_subset hu))
      obtain ⟨T', hT'_sub, hT'_ind, hT'_card⟩ := ih #W' hW'_lt W' rfl hW'_deg
      have hv_not_T' : v ∉ T' := fun h ↦ hv_not_W' (hT'_sub h)
      refine ⟨insert v T', insert_subset hv (hT'_sub.trans sdiff_subset), ?_, ?_⟩
      · intro a ha b hb hab hadj
        simp only [coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha'
        · rcases hb with rfl | hb'
          · exact hab rfl
          · have hbW' := hT'_sub hb'
            exact (mem_sdiff.mp hbW').2 (mem_insert_of_mem
              (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, (mem_sdiff.mp hbW').1⟩))
        · rcases hb with rfl | hb'
          · have haW' := hT'_sub ha'
            exact (mem_sdiff.mp haW').2 (mem_insert_of_mem
              (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,
                (mem_sdiff.mp haW').1⟩))
          · exact hT'_ind ha' hb' hab hadj
      · rw [card_insert_of_notMem hv_not_T', Nat.add_mul, one_mul]
        omega

/-- Core upper bound on `2 ^ starCount r * c(p, r)` given any independent set `T ⊆ starSet r` in
`quadGraph p` (`corr_may17.tex:1529-1540, 1564-1566`). -/
private lemma restrictedContrib_le_of_isIndepSet {n : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 ≤ φ)
    (hφ2 : φ ≤ Real.pi / 2) {p : BoolPoly n} (hp : IsQuadraticPoly n p) (r : Restriction n)
    (hno_zero : zeroSet r = ∅) {T : Finset (Fin n)} (hT : T ⊆ starSet r)
    (hind : (quadGraph p).IsIndepSet (T : Set (Fin n))) :
    (2 : ℝ) ^ starCount r * restrictedContrib n φ p r ≤
      Real.sin φ ^ rWeight r * (1 + Real.cos φ) ^ #T * (1 + Real.sin φ) ^ #(starSet r \ T) := by
  classical
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos_le_sin : Real.cos φ ≤ Real.sin φ := by
    rcases eq_or_lt_of_le hφ1 with rfl | hlt
    · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    · exact (sin_cos_bounds_high hlt hφ2).2.1.le
  have hsin_nn : 0 ≤ Real.sin φ := hcos_nn.trans hcos_le_sin
  have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  -- Since `T` is an independent set, for every `a : T`, `(quadGraph p).neighborFinset a.1 ∩ T = ∅`.
  let U := starSet r \ T
  let e := splitStarEquiv hT
  -- Define `cT yU a` = linear coeff of `a.1` when `yU` is fixed (independent of `yT`!).
  let cT (yU : U → Bool) (a : T) : ZMod 2 :=
    derivLinCoeff p (applyRestriction r (e.symm (0, yU))) a.1
  have hcT_indep : ∀ (yT : T → Bool) (yU : U → Bool) (a : T),
      derivLinCoeff p (applyRestriction r (e.symm (yT, yU))) a.1 = cT yU a := by
    intro yT yU a
    unfold cT
    rw [derivLinCoeff_eq_sum, derivLinCoeff_eq_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    congr 1
    have hadj : (quadGraph p).Adj a.1 j := ((quadGraph p).mem_neighborFinset _ _).mp hj
    have hj_not_T : j ∉ T := fun hjT ↦
      hind a.2 hjT (quadGraph p |>.ne_of_adj hadj) hadj
    by_cases hjs : r j = .star
    · dsimp only [e]
      rw [applyRestriction_of_eq_star hjs, applyRestriction_of_eq_star hjs,
        splitStarEquiv_symm_of_notMem hT _ hj_not_T,
        splitStarEquiv_symm_of_notMem hT _ hj_not_T]
    · rw [applyRestriction_of_ne_star hjs, applyRestriction_of_ne_star hjs]
  -- Partition `Fin n` into `oneSet r`, `T`, and `U`.
  have hpart_univ : (univ : Finset (Fin n)) = oneSet r ∪ (T ∪ U) := by
    ext j
    have hU : T ∪ U = starSet r := union_sdiff_of_subset hT
    rw [hU]
    simp only [mem_univ, mem_union, mem_oneSet, mem_starSet, true_iff]
    cases hrj : r j
    · have hj0 : j ∈ zeroSet r := mem_zeroSet.mpr hrj
      rw [hno_zero] at hj0; exact absurd hj0 (notMem_empty j)
    · left; rfl
    · right; rfl
  have hd_one_star : Disjoint (oneSet r) (T ∪ U) := by
    rw [union_sdiff_of_subset hT, disjoint_left]
    intro j hj1 hjs
    have h1 : r j = .one := mem_oneSet.mp hj1
    have hs : r j = .star := mem_starSet.mp hjs
    rw [h1] at hs; cases hs
  have hd_TU : Disjoint T U := disjoint_sdiff_self_right
  -- Bound each `‖contrib‖` in factored form over `oneSet r`, `T`, and `U`.
  have hterm_ub : ∀ (yT : T → Bool) (yU : U → Bool),
      ‖contrib n φ p (applyRestriction r (e.symm (yT, yU)))‖ ≤
        Real.sin φ ^ rWeight r * Real.sin φ ^ weight yU *
          ∏ a : T, ‖coordFactor φ (cT yU a) (yT a)‖ := by
    intro yT yU
    set y := e.symm (yT, yU)
    rw [contrib_eq_prod_coordFactor φ hp (applyRestriction r y), norm_mul, norm_polySignC,
      one_mul, norm_prod, hpart_univ, prod_union hd_one_star, prod_union hd_TU]
    have hone_ub : (∏ j ∈ oneSet r,
        ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j) (applyRestriction r y j)‖) ≤
        Real.sin φ ^ rWeight r := by
      calc
        _ ≤ ∏ _j ∈ oneSet r, Real.sin φ := by
          refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
          have hrj : r j = .one := mem_oneSet.mp hj
          have hyj : applyRestriction r y j = true := by
            rw [applyRestriction_of_ne_star (by rw [hrj]; decide), hrj]; rfl
          rw [hyj, norm_coordFactor]
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
              (derivLinCoeff p (applyRestriction r y) j) with hc | hc <;>
            rw [hc]
          · simp [abs_of_nonneg hcos_nn, hcos_le_sin]
          · simp [abs_of_nonneg hsin_nn]
        _ = Real.sin φ ^ rWeight r := by rw [prod_const, rWeight_eq_card]
    have hU_ub : (∏ j ∈ U,
        ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j) (applyRestriction r y j)‖) ≤
        Real.sin φ ^ weight yU := by
      rw [← prod_attach U]
      calc
        _ ≤ ∏ b ∈ U.attach, Real.sin φ ^ (yU b).toNat := by
          refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b _ ↦ ?_
          have hrb : r b.1 = .star := mem_starSet.mp (mem_sdiff.mp b.2).1
          have hb_not_T : b.1 ∉ T := (mem_sdiff.mp b.2).2
          have hyb : applyRestriction r y b.1 = yU b := by
            dsimp only [y, e]
            rw [applyRestriction_of_eq_star hrb,
              splitStarEquiv_symm_of_notMem hT _ hb_not_T]
          rw [hyb, norm_coordFactor]
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
              (derivLinCoeff p (applyRestriction r y) b.1) with hc | hc <;>
            cases yU b <;> rw [hc]
          · simp
          · simp [abs_of_nonneg hcos_nn, hcos_le_sin]
          · simp
          · simp [abs_of_nonneg hsin_nn]
        _ = Real.sin φ ^ weight yU := by
          rw [prod_pow_eq_pow_sum, weight_eq_sum_toNat]; rfl
    have hT_eq : (∏ j ∈ T,
        ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j) (applyRestriction r y j)‖) =
        ∏ a : T, ‖coordFactor φ (cT yU a) (yT a)‖ := by
      rw [← prod_attach T]
      refine prod_congr rfl fun a _ ↦ ?_
      have hra : r a.1 = .star := mem_starSet.mp (hT a.2)
      have hya : applyRestriction r y a.1 = yT a := by
        dsimp only [y, e]
        rw [applyRestriction_of_eq_star hra, splitStarEquiv_symm_of_mem hT _ a.2]
      rw [hcT_indep yT yU a, hya]
    rw [hT_eq]
    calc
      (∏ j ∈ oneSet r,
          ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j) (applyRestriction r y j)‖) *
        ((∏ a : T, ‖coordFactor φ (cT yU a) (yT a)‖) *
          (∏ j ∈ U,
            ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j)
              (applyRestriction r y j)‖))
          = (∏ j ∈ oneSet r,
              ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j)
                (applyRestriction r y j)‖) *
            (∏ j ∈ U,
              ‖coordFactor φ (derivLinCoeff p (applyRestriction r y) j)
                (applyRestriction r y j)‖) *
            (∏ a : T, ‖coordFactor φ (cT yU a) (yT a)‖) := by ring
      _ ≤ Real.sin φ ^ rWeight r * Real.sin φ ^ weight yU *
            (∏ a : T, ‖coordFactor φ (cT yU a) (yT a)‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hone_ub hU_ub (prod_nonneg fun _ _ ↦ norm_nonneg _)
              (pow_nonneg hsin_nn _))
            (prod_nonneg fun _ _ ↦ norm_nonneg _)
  -- Sum over `y` by factoring into `yU` and `yT`!
  have h2c : (2 : ℝ) ^ starCount r * restrictedContrib n φ p r =
      ∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖ := by
    rw [restrictedContrib_eq_expect, expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, ← starCount_eq_card, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)
  rw [h2c, Fintype.sum_equiv e _ (fun q ↦ ‖contrib n φ p (applyRestriction r (e.symm q))‖)
    (fun y ↦ by simp), Fintype.sum_prod_type_right]
  calc
    (∑ yU : U → Bool, ∑ yT : T → Bool,
        ‖contrib n φ p (applyRestriction r (e.symm (yT, yU)))‖)
        ≤ ∑ yU : U → Bool, ∑ yT : T → Bool,
            Real.sin φ ^ rWeight r * Real.sin φ ^ weight yU *
              ∏ a : T, ‖coordFactor φ (cT yU a) (yT a)‖ :=
          sum_le_sum fun yU _ ↦ sum_le_sum fun yT _ ↦ hterm_ub yT yU
    _ ≤ ∑ yU : U → Bool,
          Real.sin φ ^ rWeight r * Real.sin φ ^ weight yU * (1 + Real.cos φ) ^ #T := by
          refine sum_le_sum fun yU _ ↦ ?_
          rw [← mul_sum,
            ← Fintype.prod_sum (fun (a : T) (b : Bool) ↦ ‖coordFactor φ (cT yU a) b‖)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc
            (∏ a : T, ∑ b : Bool, ‖coordFactor φ (cT yU a) b‖)
                ≤ ∏ _a : T, (1 + Real.cos φ) := by
                  refine prod_le_prod₀ (fun a _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) fun a _ ↦ ?_
                  rw [Fintype.sum_bool, norm_coordFactor, norm_coordFactor]
                  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (cT yU a) with hc | hc <;>
                    rw [hc]
                  · simp [abs_of_nonneg hcos_nn]; linarith
                  · simp [abs_of_nonneg hsin_nn]; linarith
            _ = (1 + Real.cos φ) ^ #T := by rw [prod_const, card_univ, Fintype.card_coe]
    _ = Real.sin φ ^ rWeight r * (1 + Real.cos φ) ^ #T * (1 + Real.sin φ) ^ #U := by
          simp_rw [mul_right_comm (Real.sin φ ^ rWeight r) _ ((1 + Real.cos φ) ^ #T)]
          rw [← mul_sum, sum_pow_weight, Fintype.card_coe]

/-- General-position **Lemma 28**: for any restriction `r` with
`zeroSet r = ∅`, `2 * rWeight r < n`, every `*` variable connected in `quadGraph p` to at most `t`
other `*` variables, and `((1 + cos φ) / (1 + sin φ)) ^ ((n - rWeight r) / (t + 1) + ...) ≤ 1 / 4`
(specifically whenever `#T ≥ m` implies `((1 + cos φ) / (1 + sin φ)) ^ #T ≤ 1 / 4`),
`c(p, r) ≤ v_φ(r)`. -/
theorem low_degree_loses_of_no_zeros {n t m : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) {p : BoolPoly n} (hp : IsQuadraticPoly n p) (r : Restriction n)
    (hno_zero : zeroSet r = ∅) (hj_lt : 2 * rWeight r < n)
    (hdeg : ∀ v ∈ starSet r, #((quadGraph p).neighborFinset v ∩ starSet r) ≤ t)
    (hm_le : m * (t + 1) ≤ starCount r)
    (hm_small : ((1 + Real.cos φ) / (1 + Real.sin φ)) ^ m ≤ 1 / 4) :
    restrictedContrib n φ p r ≤ restrictedVPhi n φ r := by
  classical
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  have hsum_card : rWeight r + starCount r = n := by
    have hpart : (univ : Finset (Fin n)) = oneSet r ∪ starSet r := by
      ext j
      simp only [mem_univ, mem_union, mem_oneSet, mem_starSet, true_iff]
      cases hrj : r j
      · have hj0 : j ∈ zeroSet r := mem_zeroSet.mpr hrj
        rw [hno_zero] at hj0; exact absurd hj0 (notMem_empty j)
      · left; rfl
      · right; rfl
    have hdisj : Disjoint (oneSet r) (starSet r) := by
      rw [disjoint_left]; intro j hj1 hjs
      have h1 : r j = .one := mem_oneSet.mp hj1
      have hs : r j = .star := mem_starSet.mp hjs
      rw [h1] at hs; cases hs
    have hc := card_union_of_disjoint hdisj
    rw [← hpart, card_univ, Fintype.card_fin, ← rWeight_eq_card, ← starCount_eq_card] at hc
    exact hc.symm
  have hsc_pos : 1 ≤ starCount r := by omega
  obtain ⟨T, hT_sub, hT_ind, hT_card⟩ := exists_isIndepSet_subset_card_ge (quadGraph p) hdeg
  have hm_le_T : m ≤ #T := by
    rw [starCount_eq_card] at hm_le
    by_contra hlt
    push Not at hlt
    have hmul : (#T + 1) * (t + 1) ≤ m * (t + 1) := Nat.mul_le_mul_right (t + 1) hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hc_ub := restrictedContrib_le_of_isIndepSet hφ1.le hφ2 hp r hno_zero hT_sub hT_ind
  have hTU_card : #(starSet r \ T) + #T = starCount r := by
    rw [starCount_eq_card]; exact card_sdiff_add_card_eq_card hT_sub
  -- Lower bound `2 ^ starCount r * restrictedVPhi n φ r ≥ sin φ ^ rWeight r * (1 + sin φ) ^
  -- starCount r / 4`.
  have hv_lb : Real.sin φ ^ rWeight r * (1 + Real.sin φ) ^ starCount r / 4 ≤
      (2 : ℝ) ^ starCount r * restrictedVPhi n φ r := by
    rw [restrictedVPhi_eq_div, mul_div_cancel₀ _ (by positivity)]
    simp_rw [weight_applyRestriction, pow_add, ← mul_sum]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hsin_pos.le _)
    rcases Nat.even_or_odd (rWeight r) with hr_ev | hr_odd
    · have hflt : (univ.filter fun y : starSet r → Bool ↦ Even (rWeight r + weight y)) =
          univ.filter fun y : starSet r → Bool ↦ Even (weight y) := by
        refine filter_congr fun y _ ↦ ?_
        rcases hr_ev with ⟨k₀, hk₀⟩
        rcases Nat.even_or_odd (weight y) with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩
        · constructor
          · intro _; exact ⟨k₁, hk₁⟩
          · intro _; exact ⟨k₀ + k₁, by omega⟩
        · constructor
          · rintro ⟨q, hq⟩; omega
          · rintro ⟨q, hq⟩; omega
      rw [hflt, sum_filter_even_weight_pow, Fintype.card_coe, ← starCount_eq_card]
      have hnn : 0 ≤ (1 - Real.sin φ) ^ starCount r :=
        pow_nonneg (by linarith [Real.sin_le_one φ]) _
      have hpos : 0 ≤ (1 + Real.sin φ) ^ starCount r := pow_nonneg (by linarith) _
      linarith
    · have hflt : (univ.filter fun y : starSet r → Bool ↦ Even (rWeight r + weight y)) =
          univ.filter fun y : starSet r → Bool ↦ Odd (weight y) := by
        refine filter_congr fun y _ ↦ ?_
        rcases hr_odd with ⟨k₀, hk₀⟩
        rcases Nat.even_or_odd (weight y) with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩
        · constructor
          · rintro ⟨q, hq⟩; omega
          · rintro ⟨q, hq⟩; omega
        · constructor
          · intro _; exact ⟨k₁, hk₁⟩
          · intro _; exact ⟨k₀ + k₁ + 1, by omega⟩
      rw [hflt, sum_filter_odd_weight_pow, Fintype.card_coe, ← starCount_eq_card]
      have hb_le := one_sub_sin_le_half_one_add_sin hφ1.le hφ2
      have hb_pow : (1 - Real.sin φ) ^ starCount r ≤ (1 + Real.sin φ) ^ starCount r / 2 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : starCount r ≠ 0)
        rw [hk, pow_succ', pow_succ']
        calc
          (1 - Real.sin φ) * (1 - Real.sin φ) ^ k
              ≤ ((1 + Real.sin φ) / 2) * (1 + Real.sin φ) ^ k :=
                mul_le_mul hb_le
                  (pow_le_pow_left₀ (by linarith [Real.sin_le_one φ]) (by linarith) k)
                  (pow_nonneg (by linarith [Real.sin_le_one φ]) k) (by linarith)
          _ = (1 + Real.sin φ) * (1 + Real.sin φ) ^ k / 2 := by ring
      linarith
  -- Compare `(1 + cos φ) ^ #T * (1 + sin φ) ^ #(starSet r \ T)` with `(1 + sin φ) ^ starCount r /
  -- 4`.
  let q : ℝ := (1 + Real.cos φ) / (1 + Real.sin φ)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_T : q ^ #T ≤ 1 / 4 := (pow_le_pow_of_le_one hq_nn hq_lt1.le hm_le_T).trans hm_small
  dsimp only [q] at hq_T
  rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)] at hq_T
  have hprod_le : Real.sin φ ^ rWeight r * (1 + Real.cos φ) ^ #T *
      (1 + Real.sin φ) ^ #(starSet r \ T) ≤
      Real.sin φ ^ rWeight r * (1 + Real.sin φ) ^ starCount r / 4 := by
    calc
      Real.sin φ ^ rWeight r * (1 + Real.cos φ) ^ #T * (1 + Real.sin φ) ^ #(starSet r \ T)
          ≤ Real.sin φ ^ rWeight r * (1 / 4 * (1 + Real.sin φ) ^ #T) *
              (1 + Real.sin φ) ^ #(starSet r \ T) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq_T (pow_nonneg hsin_pos.le _))
              (pow_nonneg (by linarith) _)
      _ = Real.sin φ ^ rWeight r * (1 + Real.sin φ) ^ starCount r / 4 := by
            rw [← hTU_card, pow_add]; ring
  have h2_le := (hc_ub.trans hprod_le).trans hv_lb
  exact le_of_mul_le_mul_left h2_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ starCount r)

/-- **Lemma 28 (`\label{lemma:low-degree-loses}`, canonical prefix `1^j *^{n-j}`)**
(`corr_may17.tex:1236-1240`): for fixed `φ ∈ (π/4, π/2]` and `t : ℕ`, for all sufficiently large
`n`, if `2 * j < n` and every `*` variable of `r = 1^j *^{n-j}` has at most `t` `*` neighbors in
`quadGraph p`, then `c(p, 1^j *^{n-j}) ≤ v_φ(1^j *^{n-j})`. -/
theorem low_degree_loses {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 2 * j < n →
      ∀ p : BoolPoly n, IsQuadraticPoly n p →
        (∀ v ∈ starSet (onesThenStars n j),
          #((quadGraph p).neighborFinset v ∩ starSet (onesThenStars n j)) ≤ t) →
        restrictedContrib n φ p (onesThenStars n j) ≤
          restrictedVPhi n φ (onesThenStars n j) := by
  obtain ⟨hcos_nn, hcos_lt_sin, _, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  let q : ℝ := (1 + Real.cos φ) / (1 + Real.sin φ)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hq_lt1
  refine ⟨2 * m * (t + 1) + 2, fun n hn j hj_lt p hp hdeg ↦ ?_⟩
  have hjn : j ≤ n := by omega
  have hrw : rWeight (onesThenStars n j) = j := by
    rw [rWeight_eq_card, ← card_range j]
    refine card_bij (fun m _ ↦ m.1)
      (fun m hm ↦ mem_range.mpr (by simpa [onesThenStars_apply] using hm))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (mem_range.mp hk).trans_le hjn⟩,
        by simp [onesThenStars_apply, mem_range.mp hk], rfl⟩)
  have hno_zero : zeroSet (onesThenStars n j) = ∅ := by
    ext x; simp [onesThenStars_apply]; split_ifs <;> simp
  have hsc : starCount (onesThenStars n j) = n - j := by
    have hpart : (univ : Finset (Fin n)) =
        oneSet (onesThenStars n j) ∪ starSet (onesThenStars n j) := by
      ext x
      simp only [mem_univ, mem_union, mem_oneSet, mem_starSet, onesThenStars_apply, true_iff]
      split_ifs <;> simp
    have hdisj : Disjoint (oneSet (onesThenStars n j)) (starSet (onesThenStars n j)) := by
      rw [disjoint_left]; intro x hx1 hxs
      have h1 : onesThenStars n j x = .one := mem_oneSet.mp hx1
      have hs : onesThenStars n j x = .star := mem_starSet.mp hxs
      rw [h1] at hs; cases hs
    have hc := card_union_of_disjoint hdisj
    rw [← hpart, card_univ, Fintype.card_fin, ← rWeight_eq_card, ← starCount_eq_card, hrw] at hc
    omega
  have hm_le : m * (t + 1) ≤ starCount (onesThenStars n j) := by
    rw [hsc]
    have : m * (t + 1) + m * (t + 1) + 2 ≤ n := by linarith
    omega
  exact low_degree_loses_of_no_zeros hφ1 hφ2 hp (onesThenStars n j) hno_zero (hrw.symm ▸ hj_lt)
    hdeg hm_le hm.le

/-- **Formalization-note witness for Lemma 29 (`\label{lemma:low-degree-loses-all}`,
`corr_may17.tex:1244-1248, 1574`)**: at the endpoint `φ = π / 2` (`sin(π/2) = 1, cos(π/2) = 0`),
for every `n : ℕ` and `t : ℕ`, the zero quadratic polynomial `p = 0` has degree `0 ≤ t` at all `n`
variables (`n ≥ n - t`), yet `c(0, *^n) = (1 / 2) ^ n > 0 = (1 - (sin(π/2) - cos(π/2))) * v_{π/2}`.
-/
theorem low_degree_loses_all_pi_div_two_counterexample (n t : ℕ) :
    IsQuadraticPoly n 0 ∧
      n - t ≤ #(univ.filter fun v : Fin n ↦ (quadGraph (0 : BoolPoly n)).degree v ≤ t) ∧
      (1 - (Real.sin (Real.pi / 2) - Real.cos (Real.pi / 2))) *
          restrictedVPhi n (Real.pi / 2) (allStars n) <
        restrictedContrib n (Real.pi / 2) 0 (allStars n) := by
  refine ⟨Submodule.zero_mem _, ?_, ?_⟩
  · have hall : ∀ v : Fin n, (quadGraph (0 : BoolPoly n)).degree v ≤ t := fun v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hempty : (quadGraph (0 : BoolPoly n)).neighborFinset v = ∅ := by
        ext u; simp [SimpleGraph.mem_neighborFinset, quadGraph_adj, quadEdgeCoeff_eq]
      rw [hempty, card_empty]; exact Nat.zero_le t
    simp [hall]
  · rw [Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, sub_self, zero_mul,
      restrictedContrib_allStars]
    have hpos : (0 : ℝ) < modCorr n (Real.pi / 2) 0 ^ 2 := by
      rw [modCorr_zero_sq, Real.cos_pi_div_two, add_zero]
      positivity
    exact hpos.trans_le (modCorr_sq_le_expect_norm_contrib n (Real.pi / 2) 0)

/-- **Lemma 29 (`\label{lemma:low-degree-loses-all}`, literal `(1 - (sin φ - cos φ))` form on
`φ ∈ (π/4, π/2)`)** (`corr_may17.tex:1244-1248`): for any `φ ∈ (π/4, π/2)` and `t : ℕ`, for all
sufficiently large `n`, if at least `n - t` variables have degree `≤ t` in `quadGraph p`, then
`c(p, *^n) ≤ (1 - (sin φ - cos φ)) * v_φ(*^n)`. -/
theorem low_degree_loses_all_lt_pi_div_two {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ < Real.pi / 2) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      n - t ≤ #(univ.filter fun v : Fin n ↦ (quadGraph p).degree v ≤ t) →
      restrictedContrib n φ p (allStars n) ≤
        (1 - (Real.sin φ - Real.cos φ)) * restrictedVPhi n φ (allStars n) := by
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hfactor_pos : 0 < (1 - (Real.sin φ - Real.cos φ)) / 2 := by linarith
  obtain ⟨hcos_nn, hcos_lt_sin, _, _, _⟩ := sin_cos_bounds_high hφ1 hφ2.le
  let q : ℝ := (1 + Real.cos φ) / (1 + Real.sin φ)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hfactor_pos hq_lt1
  refine ⟨m * (t + 1) + t, fun n hn p hp hmany ↦ ?_⟩
  let W := univ.filter fun v : Fin n ↦ (quadGraph p).degree v ≤ t
  have hW_deg : ∀ v ∈ W, #((quadGraph p).neighborFinset v ∩ W) ≤ t := fun v hv ↦
    (card_le_card inter_subset_left).trans
      ((SimpleGraph.card_neighborFinset_eq_degree _ _).trans_le (mem_filter.mp hv).2)
  obtain ⟨T, hT_W, hT_ind, hT_card⟩ := exists_isIndepSet_subset_card_ge (quadGraph p) hW_deg
  have hT_stars : T ⊆ starSet (allStars n) := fun v _ ↦ by simp
  have hno_zero : zeroSet (allStars n) = ∅ := zeroSet_allStars n
  have hsc : starCount (allStars n) = n := starCount_allStars n
  have hrw : rWeight (allStars n) = 0 := rWeight_allStars n
  have hm_le_T : m ≤ #T := by
    have hmW : m * (t + 1) ≤ #W := (Nat.le_sub_of_add_le hn).trans hmany
    by_contra hlt; push Not at hlt
    have hmul : (#T + 1) * (t + 1) ≤ m * (t + 1) := Nat.mul_le_mul_right (t + 1) hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hc_ub := restrictedContrib_le_of_isIndepSet hφ1.le hφ2.le hp (allStars n) hno_zero
    hT_stars hT_ind
  rw [hsc, hrw, pow_zero, one_mul] at hc_ub
  have hTU : #(starSet (allStars n) \ T) + #T = n :=
    (card_sdiff_add_card_eq_card hT_stars).trans
      (by rw [starSet_allStars, card_univ, Fintype.card_fin])
  have hq_T : q ^ #T ≤ (1 - (Real.sin φ - Real.cos φ)) / 2 :=
    (pow_le_pow_of_le_one hq_nn hq_lt1.le hm_le_T).trans hm.le
  dsimp only [q] at hq_T
  rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)] at hq_T
  have hv_lb : (1 + Real.sin φ) ^ n / 2 ≤
      (2 : ℝ) ^ n * restrictedVPhi n φ (allStars n) := by
    rw [restrictedVPhi_allStars, vPhi_eq_div]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rw [h2]
    have hcancel : (2 : ℝ) ^ n *
        (((1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n) / (2 * (2 : ℝ) ^ n)) =
        ((1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n) / 2 := by field_simp
    rw [hcancel]
    have hnn : 0 ≤ (1 - Real.sin φ) ^ n := pow_nonneg (by linarith) n
    linarith
  have h2_le : (2 : ℝ) ^ n * restrictedContrib n φ p (allStars n) ≤
      (2 : ℝ) ^ n * ((1 - (Real.sin φ - Real.cos φ)) * restrictedVPhi n φ (allStars n)) := by
    calc
      (2 : ℝ) ^ n * restrictedContrib n φ p (allStars n)
          ≤ (1 + Real.cos φ) ^ #T * (1 + Real.sin φ) ^ #(starSet (allStars n) \ T) := hc_ub
      _ ≤ ((1 - (Real.sin φ - Real.cos φ)) / 2 * (1 + Real.sin φ) ^ #T) *
            (1 + Real.sin φ) ^ #(starSet (allStars n) \ T) :=
            mul_le_mul_of_nonneg_right hq_T (pow_nonneg (by linarith) _)
      _ = (1 - (Real.sin φ - Real.cos φ)) * ((1 + Real.sin φ) ^ n / 2) := by
            rw [mul_assoc, ← pow_add, add_comm #T, hTU]; ring
      _ ≤ (1 - (Real.sin φ - Real.cos φ)) *
            ((2 : ℝ) ^ n * restrictedVPhi n φ (allStars n)) :=
            mul_le_mul_of_nonneg_left hv_lb (by linarith)
      _ = (2 : ℝ) ^ n * ((1 - (Real.sin φ - Real.cos φ)) *
            restrictedVPhi n φ (allStars n)) := by ring
  exact le_of_mul_le_mul_left h2_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)

/-- **Lemma 29 (`\label{lemma:low-degree-loses-all}`, sharp `(1 - (sin φ - cos φ) / 2)` bound on
full `φ ∈ (π/4, π/2]`)**: holds uniformly on `(π/4, π/2]` including `φ = π/2` (in fact proving
`c(p, *^n) ≤ (1 / 2) * v_φ(*^n) ≤ (1 - (sin φ - cos φ) / 2) * v_φ(*^n)`). -/
theorem low_degree_loses_all {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) (t : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      n - t ≤ #(univ.filter fun v : Fin n ↦ (quadGraph p).degree v ≤ t) →
      restrictedContrib n φ p (allStars n) ≤
        (1 - (Real.sin φ - Real.cos φ) / 2) * restrictedVPhi n φ (allStars n) := by
  obtain ⟨hcos_nn, hcos_lt_sin, _, _, hsin_le1⟩ := sin_cos_bounds_high hφ1 hφ2
  let q : ℝ := (1 + Real.cos φ) / (1 + Real.sin φ)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hq_lt1
  refine ⟨m * (t + 1) + t, fun n hn p hp hmany ↦ ?_⟩
  let W := univ.filter fun v : Fin n ↦ (quadGraph p).degree v ≤ t
  have hW_deg : ∀ v ∈ W, #((quadGraph p).neighborFinset v ∩ W) ≤ t := fun v hv ↦
    (card_le_card inter_subset_left).trans
      ((SimpleGraph.card_neighborFinset_eq_degree _ _).trans_le (mem_filter.mp hv).2)
  obtain ⟨T, _, hT_ind, hT_card⟩ := exists_isIndepSet_subset_card_ge (quadGraph p) hW_deg
  have hT_stars : T ⊆ starSet (allStars n) := fun v _ ↦ by simp
  have hno_zero : zeroSet (allStars n) = ∅ := zeroSet_allStars n
  have hsc : starCount (allStars n) = n := starCount_allStars n
  have hrw : rWeight (allStars n) = 0 := rWeight_allStars n
  have hm_le_T : m ≤ #T := by
    have hmW : m * (t + 1) ≤ #W := (Nat.le_sub_of_add_le hn).trans hmany
    by_contra hlt; push Not at hlt
    have hmul : (#T + 1) * (t + 1) ≤ m * (t + 1) := Nat.mul_le_mul_right (t + 1) hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hc_ub := restrictedContrib_le_of_isIndepSet hφ1.le hφ2 hp (allStars n) hno_zero
    hT_stars hT_ind
  rw [hsc, hrw, pow_zero, one_mul] at hc_ub
  have hTU : #(starSet (allStars n) \ T) + #T = n :=
    (card_sdiff_add_card_eq_card hT_stars).trans
      (by rw [starSet_allStars, card_univ, Fintype.card_fin])
  have hq_T : q ^ #T ≤ 1 / 4 :=
    (pow_le_pow_of_le_one hq_nn hq_lt1.le hm_le_T).trans hm.le
  dsimp only [q] at hq_T
  rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)] at hq_T
  have hv_lb : (1 + Real.sin φ) ^ n / 2 ≤
      (2 : ℝ) ^ n * restrictedVPhi n φ (allStars n) := by
    rw [restrictedVPhi_allStars, vPhi_eq_div]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rw [h2]
    have hcancel : (2 : ℝ) ^ n *
        (((1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n) / (2 * (2 : ℝ) ^ n)) =
        ((1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n) / 2 := by field_simp
    rw [hcancel]
    have hnn : 0 ≤ (1 - Real.sin φ) ^ n := pow_nonneg (by linarith) n
    linarith
  have hv_nn : 0 ≤ (2 : ℝ) ^ n * restrictedVPhi n φ (allStars n) :=
    (div_nonneg (pow_nonneg (by linarith) _) zero_le_two).trans hv_lb
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - (Real.sin φ - Real.cos φ) / 2 := by linarith
  have h2_le : (2 : ℝ) ^ n * restrictedContrib n φ p (allStars n) ≤
      (2 : ℝ) ^ n * ((1 - (Real.sin φ - Real.cos φ) / 2) *
        restrictedVPhi n φ (allStars n)) := by
    calc
      (2 : ℝ) ^ n * restrictedContrib n φ p (allStars n)
          ≤ (1 + Real.cos φ) ^ #T * (1 + Real.sin φ) ^ #(starSet (allStars n) \ T) := hc_ub
      _ ≤ (1 / 4 * (1 + Real.sin φ) ^ #T) *
            (1 + Real.sin φ) ^ #(starSet (allStars n) \ T) :=
            mul_le_mul_of_nonneg_right hq_T (pow_nonneg (by linarith) _)
      _ = (1 / 2) * ((1 + Real.sin φ) ^ n / 2) := by
            rw [mul_assoc, ← pow_add, add_comm #T, hTU]; ring
      _ ≤ (1 / 2) * ((2 : ℝ) ^ n * restrictedVPhi n φ (allStars n)) :=
            mul_le_mul_of_nonneg_left hv_lb (by norm_num)
      _ ≤ (1 - (Real.sin φ - Real.cos φ) / 2) *
            ((2 : ℝ) ^ n * restrictedVPhi n φ (allStars n)) :=
            mul_le_mul_of_nonneg_right hhalf_le hv_nn
      _ = (2 : ℝ) ^ n * ((1 - (Real.sin φ - Real.cos φ) / 2) *
            restrictedVPhi n φ (allStars n)) := by ring
  exact le_of_mul_le_mul_left h2_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)

/-! ### Theorem 18 (`\label{thm:c(p)-upper-bound}`, `corr_may17.tex:1090-1094, 1251-1309`) -/

/-- Iterative directional-opening bound (`corr_may17.tex:1266-1297`): for any restriction `r` with
`zeroSet r = ∅` and `1 ≤ rWeight r`, opening `*` variables as long as Lemma 24 or Lemma 25 applies
and terminating via Lemma 27 or Lemma 28 yields
`(restrictedContrib n φ p r - restrictedVPhi n φ r) / 2 ^ rWeight r ≤`
`((sin φ - cos φ) / 1000) * v_φ`.
-/
private lemma iterative_open_bound {n t J m : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) (ht : GapThreshold φ t)
    (hJ : ∀ j ≥ J, (Real.sin φ / (1 + Real.sin φ)) ^ j < (Real.sin φ - Real.cos φ) / 2000)
    (hnJ : 2 * J ≤ n) (hnm : 2 * m * (t + 1) + 2 ≤ n)
    (hm : ((1 + Real.cos φ) / (1 + Real.sin φ)) ^ m ≤ 1 / 4)
    {p : BoolPoly n} (hp : IsQuadraticPoly n p) :
    ∀ k : ℕ, ∀ r : Restriction n, starCount r = k → zeroSet r = ∅ →
      (restrictedContrib n φ p r - restrictedVPhi n φ r) / (2 : ℝ) ^ rWeight r ≤
        ((Real.sin φ - Real.cos φ) / 1000) * vPhi n φ := by
  classical
  intro k
  induction k with
  | zero =>
    intro r hsc hno_zero
    -- `starCount r = 0` and `zeroSet r = ∅`, so `rWeight r = n ≥ 2 * J`, hence Lemma 27 applies!
    have hrw : rWeight r = n := by
      have hpart : (univ : Finset (Fin n)) = oneSet r ∪ starSet r := by
        ext x; simp only [mem_univ, mem_union, mem_oneSet, mem_starSet, true_iff]
        cases hrx : r x
        · have hx0 : x ∈ zeroSet r := mem_zeroSet.mpr hrx
          rw [hno_zero] at hx0; exact absurd hx0 (notMem_empty x)
        · left; rfl
        · right; rfl
      have hdisj : Disjoint (oneSet r) (starSet r) := by
        rw [disjoint_left]; intro x hx1 hxs
        have h1 : r x = .one := mem_oneSet.mp hx1
        have hs : r x = .star := mem_starSet.mp hxs
        rw [h1] at hs; cases hs
      have hc := card_union_of_disjoint hdisj
      rw [← hpart, card_univ, Fintype.card_fin, ← rWeight_eq_card, ← starCount_eq_card] at hc
      omega
    have hlt := done_if_most_open_of_no_zeros hφ1 hφ2 hp r hno_zero (hJ _ (by omega))
    have hv_nn : 0 ≤ restrictedVPhi n φ r := by
      rw [restrictedVPhi_eq_div]
      exact div_nonneg
        (sum_nonneg fun _ _ ↦ pow_nonneg
          ((sin_cos_bounds_high hφ1 hφ2).1.trans (sin_cos_bounds_high hφ1 hφ2).2.1.le) _)
        (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  | succ k ih =>
    intro r hsc hno_zero
    -- Check if there is `i ∈ starSet r` eligible for Lemma 24 or Lemma 25 when set to `0`.
    by_cases hex : ∃ i ∈ starSet r,
        Odd #((quadGraph p).neighborFinset i ∩ oneSet r) ∨
          (Even #((quadGraph p).neighborFinset i ∩ oneSet r) ∧
            t ≤ #((quadGraph p).neighborFinset i ∩ (starSet r).erase i))
    · obtain ⟨i, hi, hcond⟩ := hex
      let r₀ := Function.update r i .zero
      let r₁ := Function.update r i .one
      have hi0 : i ∈ zeroSet r₀ := by simp [r₀]
      have hone₀ : oneSet r₀ = oneSet r := by
        ext j; by_cases hji : j = i
        · subst hji; have hs := mem_starSet.mp hi; simp [r₀, hs]
        · simp [r₀, hji]
      have hstar₀ : starSet r₀ = (starSet r).erase i := by
        ext j; by_cases hji : j = i <;> simp [r₀, hji]
      have hr₀_le : restrictedContrib n φ p r₀ ≤ restrictedVPhi n φ r₀ := by
        rcases hcond with hodd | ⟨hev, hstars⟩
        · exact restrictedContrib_le_of_zero_odd_ones hφ1.le hφ2 hp r₀ hi0 (hone₀.symm ▸ hodd)
        · exact restrictedContrib_le_of_zero_even_ones_many_stars hφ1 hφ2 ht hp r₀ hi0
            (hone₀.symm ▸ hev) (hstar₀.symm ▸ hstars)
      have hsc₁ : starCount r₁ = k := by
        have hstar₁ : starSet r₁ = (starSet r).erase i := by
          ext j; by_cases hji : j = i <;> simp [r₁, hji]
        rw [starCount_eq_card, hstar₁, card_erase_of_mem hi, ← starCount_eq_card]
        omega
      have hno_zero₁ : zeroSet r₁ = ∅ := by
        ext j; by_cases hji : j = i
        · subst hji; simp [r₁]
        · have hj0 : j ∉ zeroSet r := by rw [hno_zero]; exact notMem_empty j
          simp only [mem_zeroSet, notMem_empty, iff_false, r₁, Function.update_of_ne hji]
          exact fun h ↦ hj0 (mem_zeroSet.mpr h)
      have hrw₁ : rWeight r₁ = rWeight r + 1 := by
        have hone₁ : oneSet r₁ = insert i (oneSet r) := by
          ext j; by_cases hji : j = i
          · subst hji; simp [r₁]
          · simp [r₁, hji]
        have hi_not_one : i ∉ oneSet r := fun h ↦ by
          have h1 := mem_oneSet.mp h; have hs := mem_starSet.mp hi
          rw [h1] at hs; cases hs
        rw [rWeight_eq_card, hone₁, card_insert_of_notMem hi_not_one, rWeight_eq_card]
      have hih := ih r₁ hsc₁ hno_zero₁
      rw [hrw₁, pow_succ] at hih
      rw [restrictedContrib_eq_avg_update φ p r hi, restrictedVPhi_eq_avg_update φ r hi]
      have hcalc : ((restrictedContrib n φ p r₀ + restrictedContrib n φ p r₁) / 2 -
          (restrictedVPhi n φ r₀ + restrictedVPhi n φ r₁) / 2) / (2 : ℝ) ^ rWeight r =
          (restrictedContrib n φ p r₀ - restrictedVPhi n φ r₀) / ((2 : ℝ) ^ rWeight r * 2) +
            (restrictedContrib n φ p r₁ - restrictedVPhi n φ r₁) / ((2 : ℝ) ^ rWeight r * 2) := by
        ring
      rw [hcalc]
      have hneg : (restrictedContrib n φ p r₀ - restrictedVPhi n φ r₀) /
          ((2 : ℝ) ^ rWeight r * 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    · -- Stopping case: every `i ∈ starSet r` has `< t` `*`-neighbors!
      push Not at hex
      have hdeg : ∀ v ∈ starSet r, #((quadGraph p).neighborFinset v ∩ starSet r) ≤ t := by
        intro v hv
        have hn_v : v ∉ (quadGraph p).neighborFinset v := by
          simp [SimpleGraph.mem_neighborFinset]
        have heq : (quadGraph p).neighborFinset v ∩ (starSet r).erase v =
            (quadGraph p).neighborFinset v ∩ starSet r := by
          ext u; simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨hu1, _, hu2⟩; exact ⟨hu1, hu2⟩
          · rintro ⟨hu1, hu2⟩; exact ⟨hu1, fun huv ↦ hn_v (huv ▸ hu1), hu2⟩
        have h := hex v hv
        have hlt_t := h.2 h.1
        rw [heq] at hlt_t
        omega
      have hsum_card : rWeight r + starCount r = n := by
        have hpart : (univ : Finset (Fin n)) = oneSet r ∪ starSet r := by
          ext x; simp only [mem_univ, mem_union, mem_oneSet, mem_starSet, true_iff]
          cases hrx : r x
          · have hx0 : x ∈ zeroSet r := mem_zeroSet.mpr hrx
            rw [hno_zero] at hx0; exact absurd hx0 (notMem_empty x)
          · left; rfl
          · right; rfl
        have hdisj : Disjoint (oneSet r) (starSet r) := by
          rw [disjoint_left]; intro x hx1 hxs
          have h1 : r x = .one := mem_oneSet.mp hx1
          have hs : r x = .star := mem_starSet.mp hxs
          rw [h1] at hs; cases hs
        have hc := card_union_of_disjoint hdisj
        rw [← hpart, card_univ, Fintype.card_fin, ← rWeight_eq_card, ← starCount_eq_card] at hc
        exact hc.symm
      by_cases hj_lt : 2 * rWeight r < n
      · -- Case A (`2 * rWeight r < n`): Lemma 28 gives `c(p, r) ≤ v_φ(r)`.
        have hm_le : m * (t + 1) ≤ starCount r := by
          have hnm2 : m * (t + 1) + m * (t + 1) + 2 ≤ n := by linarith
          omega
        have hle := low_degree_loses_of_no_zeros hφ1 hφ2 hp r hno_zero hj_lt hdeg hm_le hm
        have hnonpos : (restrictedContrib n φ p r - restrictedVPhi n φ r) /
            (2 : ℝ) ^ rWeight r ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hpos_rhs : 0 ≤ ((Real.sin φ - Real.cos φ) / 1000) * vPhi n φ :=
          mul_nonneg (div_nonneg (by linarith [(sin_cos_bounds_high hφ1 hφ2).2.1]) (by norm_num))
            (vPhi_pos n φ).le
        exact hnonpos.trans hpos_rhs
      · -- Case B (`n ≤ 2 * rWeight r`): Lemma 27 gives `c(p, r) < 2^j * ((σ - γ) / 1000) * v_φ`.
        have hjJ : J ≤ rWeight r := by omega
        have hlt := done_if_most_open_of_no_zeros hφ1 hφ2 hp r hno_zero (hJ _ hjJ)
        have hv_nn : 0 ≤ restrictedVPhi n φ r := by
          rw [restrictedVPhi_eq_div]
          exact div_nonneg
            (sum_nonneg fun _ _ ↦ pow_nonneg
              ((sin_cos_bounds_high hφ1 hφ2).1.trans (sin_cos_bounds_high hφ1 hφ2).2.1.le) _)
            (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- **Theorem 18** (`corr_may17.tex:1090-1094`):
for fixed `φ ∈ (π/4, π/2]` and all sufficiently large `n`, if `p` is a quadratic polynomial not of
the form `e^2 + ℓ` for any linear `ℓ`, then
`𝔼_y ‖c_y(p)‖ ≤ (1 - (sin φ - cos φ) / 40) * v_φ`. -/
theorem expect_norm_contrib_le_of_not_e2_add_linear {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      (¬ ∃ ℓ : BoolPoly n, IsLinearPoly n ℓ ∧ p = e2 n + ℓ) →
      (𝔼 y : Cslib.BitString n, ‖contrib n φ p y‖) ≤
        (1 - (Real.sin φ - Real.cos φ) / 40) * vPhi n φ := by
  classical
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  obtain ⟨t, ht⟩ := exists_gapThreshold hφ1 hφ2
  -- Parameters `J` (Lemma 27), `m` (Lemma 28), and `N₂₉` (Lemma 29).
  let q₁ : ℝ := Real.sin φ / (1 + Real.sin φ)
  have hq₁_nn : 0 ≤ q₁ := div_nonneg hsin_pos.le (by linarith)
  have hq₁_lt1 : q₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one
    (by linarith : 0 < (Real.sin φ - Real.cos φ) / 2000) hq₁_lt1
  let q₂ : ℝ := (1 + Real.cos φ) / (1 + Real.sin φ)
  have hq₂_nn : 0 ≤ q₂ := div_nonneg (by linarith) (by linarith)
  have hq₂_lt1 : q₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hq₂_lt1
  obtain ⟨N₂₉, hN₂₉⟩ := low_degree_loses_all hφ1 hφ2 t
  refine ⟨max (max (2 * J) (2 * m * (t + 1) + 2)) (max N₂₉ (t + 2)), fun n hn p hp hnot_top ↦ ?_⟩
  have hnJ : 2 * J ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnm : 2 * m * (t + 1) + 2 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn29 : N₂₉ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnt2 : t + 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rw [← restrictedContrib_allStars]
  -- Case split on whether some variable `i` has degree in `[t, n - 2]` in `quadGraph p`!
  by_cases hex_mid : ∃ i : Fin n, t ≤ (quadGraph p).degree i ∧ (quadGraph p).degree i ≤ n - 2
  · obtain ⟨i, hdeg_lo, hdeg_hi⟩ := hex_mid
    have hi_star : i ∈ starSet (allStars n) := by simp
    rw [restrictedContrib_eq_avg_update φ p (allStars n) hi_star]
    have hv_split := restrictedVPhi_eq_avg_update φ (allStars n) hi_star
    rw [restrictedVPhi_allStars] at hv_split
    let r₀ := Function.update (allStars n) i .zero
    let r₁ := Function.update (allStars n) i .one
    -- Apply Lemma 26 (`buffer_general_of_singleton_zero`) to `r₀`.
    have hone₀ : oneSet r₀ = ∅ := by
      ext j; by_cases hji : j = i <;> simp [r₀, hji]
    have hzero₀ : zeroSet r₀ = {i} := by
      ext j; by_cases hji : j = i <;> simp [r₀, hji]
    have hnbr₀ : (quadGraph p).neighborFinset i ∩ starSet r₀ =
        (quadGraph p).neighborFinset i := by
      ext j
      simp only [mem_inter, mem_starSet, r₀, and_iff_left_iff_imp]
      intro hj
      have hne : j ≠ i :=
        (quadGraph p).ne_of_adj (((quadGraph p).mem_neighborFinset _ _).mp hj).symm
      simp [hne]
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_lo hdeg_hi
    have hbuf := buffer_general_of_singleton_zero hφ1 hφ2 ht hp r₀ hone₀ hzero₀
      (hnbr₀.symm ▸ hdeg_lo) (hnbr₀.symm ▸ hdeg_hi)
    -- Apply `iterative_open_bound` to `r₁`.
    have hno_zero₁ : zeroSet r₁ = ∅ := by
      ext j; by_cases hji : j = i <;> simp [r₁, hji]
    have hrw₁ : rWeight r₁ = 1 := by
      have hone₁ : oneSet r₁ = {i} := by
        ext j; by_cases hji : j = i <;> simp [r₁, hji]
      rw [rWeight_eq_card, hone₁, card_singleton]
    have hiter := iterative_open_bound hφ1 hφ2 ht
      (fun j hj ↦ (pow_le_pow_of_le_one hq₁_nn hq₁_lt1.le hj).trans_lt hJ)
      hnJ hnm hm.le hp (starCount r₁) r₁ rfl hno_zero₁
    rw [hrw₁, pow_one] at hiter
    have hv_pos := vPhi_pos n φ
    change vPhi n φ = (restrictedVPhi n φ r₀ + restrictedVPhi n φ r₁) / 2 at hv_split
    change (restrictedContrib n φ p r₀ + restrictedContrib n φ p r₁) / 2 ≤ _
    have hprod_pos : 0 < (Real.sin φ - Real.cos φ) * vPhi n φ := mul_pos (by linarith) hv_pos
    have hbuf' : restrictedContrib n φ p r₀ ≤
        restrictedVPhi n φ r₀ - (1 / 16 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) := by
      linarith [show (Real.sin φ - Real.cos φ) / 16 * vPhi n φ =
        (1 / 16 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) by ring]
    have hiter' : (restrictedContrib n φ p r₁ - restrictedVPhi n φ r₁) / 2 ≤
        (1 / 1000 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) := by
      linarith [show (Real.sin φ - Real.cos φ) / 1000 * vPhi n φ =
        (1 / 1000 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) by ring]
    have h1 : (restrictedContrib n φ p r₀ + restrictedContrib n φ p r₁) / 2 ≤
        vPhi n φ - (121 / 4000 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) := by
      linarith
    have h2 : vPhi n φ - (121 / 4000 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) ≤
        vPhi n φ - (1 / 40 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) := by
      linarith
    exact h1.trans (h2.trans_eq (by ring))
  · -- Every vertex has degree `< t` or `= n - 1`; fewer than `t` vertices have degree `n - 1`.
    push Not at hex_mid
    have hmany_low : n - t ≤ #(univ.filter fun v : Fin n ↦ (quadGraph p).degree v ≤ t) := by
      let H := univ.filter fun v : Fin n ↦ (quadGraph p).degree v = n - 1
      suffices hH_lt : #H < t by
        have hpart : ∀ v : Fin n, v ∈ H ∨ (quadGraph p).degree v ≤ t := by
          intro v
          by_cases hlo : (quadGraph p).degree v < t
          · right; omega
          · left
            have hhi : n - 2 < (quadGraph p).degree v := hex_mid v (by omega)
            have hmax_deg : (quadGraph p).degree v < n := by
              simpa using (quadGraph p).degree_lt_card_verts v
            exact mem_filter.mpr ⟨mem_univ v, by omega⟩
        have hcov : (univ : Finset (Fin n)) ⊆
            H ∪ univ.filter (fun v : Fin n ↦ (quadGraph p).degree v ≤ t) := fun v _ ↦ by
          rcases hpart v with h1 | h2
          · exact mem_union_left _ h1
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h2⟩)
        have hcard := (card_le_card hcov).trans (card_union_le _ _)
        rw [card_univ, Fintype.card_fin] at hcard
        omega
      -- Suppose `#H ≥ t`. Every `u ∈ H` has degree `n - 1`, so is adjacent to every `v ≠ u`!
      by_contra hH_ge
      push Not at hH_ge
      have htop : quadGraph p = ⊤ := by
        -- First show every `v : Fin n` has `t ≤ degree v`, hence `degree v = n - 1`, hence is
        -- adjacent to every `w ≠ v`!
        have huniv_adj : ∀ u ∈ H, ∀ w : Fin n, u ≠ w → (quadGraph p).Adj u w := by
          intro u hu w huw
          have hdeg_u : #((quadGraph p).neighborFinset u) = n - 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact (mem_filter.mp hu).2
          have hsub : (quadGraph p).neighborFinset u ⊆ univ.erase u := fun x hx ↦
            mem_erase.mpr
              ⟨(quadGraph p).ne_of_adj (((quadGraph p).mem_neighborFinset _ _).mp hx) |>.symm,
                mem_univ x⟩
          have heq_erase : (quadGraph p).neighborFinset u = univ.erase u :=
            eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ u), card_univ,
              Fintype.card_fin, hdeg_u])
          exact ((quadGraph p).mem_neighborFinset _ _).mp
            (heq_erase ▸ mem_erase.mpr ⟨huw.symm, mem_univ w⟩)
        have hall_H : ∀ v : Fin n, v ∈ H := by
          intro v
          by_cases hvH : v ∈ H
          · exact hvH
          · have hsub : H ⊆ (quadGraph p).neighborFinset v := fun u hu ↦
              ((quadGraph p).mem_neighborFinset _ _).mpr
                ((huniv_adj u hu v (fun huv ↦ hvH (huv ▸ hu))).symm)
            have hdeg_ge : t ≤ (quadGraph p).degree v :=
              hH_ge.trans ((card_le_card hsub).trans_eq
                (SimpleGraph.card_neighborFinset_eq_degree _ _))
            have hhi := hex_mid v hdeg_ge
            have hmax_deg : (quadGraph p).degree v < n := by
              simpa using (quadGraph p).degree_lt_card_verts v
            exact mem_filter.mpr ⟨mem_univ v, by omega⟩
        ext v w
        simp only [SimpleGraph.top_adj]
        exact ⟨(quadGraph p).ne_of_adj, fun hvw ↦ huniv_adj v (hall_H v) w hvw⟩
      exact hnot_top ((quadGraph_eq_top_iff_exists_linear hp).mp htop)
    have h29 := hN₂₉ n hn29 p hp hmany_low
    rw [restrictedVPhi_allStars] at h29
    have hv_pos := vPhi_pos n φ
    have hprod_pos : 0 < (Real.sin φ - Real.cos φ) * vPhi n φ := mul_pos (by linarith) hv_pos
    have h29' : restrictedContrib n φ p (allStars n) ≤
        vPhi n φ - (1 / 2 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) := by
      linarith [show (1 - (Real.sin φ - Real.cos φ) / 2) * vPhi n φ =
        vPhi n φ - (1 / 2 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) by ring]
    have h2 : vPhi n φ - (1 / 2 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) ≤
        vPhi n φ - (1 / 40 : ℝ) * ((Real.sin φ - Real.cos φ) * vPhi n φ) := by
      linarith
    exact h29'.trans (h2.trans_eq (by ring))

end Papers.arxiv_2311_09370
