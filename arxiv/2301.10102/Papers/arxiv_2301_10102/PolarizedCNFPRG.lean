module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.Depth2CriticalityHelpers
public import Papers.arxiv_2301_10102.PolarizedWalk
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Depth-2 Half-Criticality and Polarized CNF PRG

Proves unconditionally under standard Lean axioms (zero `megatheorem`s or external axioms):
- Hereditary half-point criticality of depth-2 `AC0Formula n 2` of size `≤ M` at scale
  `depth2CritInt M = 2 ^ (20 + Nat.clog 2 (Nat.clog 2 (M + 2))) = O(log M)`
  (`ac0_depth2_isHereditarilyCriticalAtHalf`).
- The explicit unconditional depth-2 `AC0Formula` PRG `polarizedDepth2PRG` and concrete valid
  `CNFPRGProvider` `uncondPolarizedCNFPRG` (`uncondPolarizedCNFPRG_isValid`), used to instantiate
  Theorem 3 unconditionally.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Self-Contained Unconditional Depth-2 Half-Criticality Theorem -/

/-- Exact power-of-two half-criticality parameter for depth-2 `AC0Formula n 2` of size `≤ M`:
`depth2CritInt M = 2 ^ (20 + Nat.clog 2 (Nat.clog 2 (M + 2))) = O(log M)`. -/
@[expose] def depth2CritInt (M : ℕ) : ℕ :=
  2 ^ (20 + Nat.clog 2 (Nat.clog 2 (M + 2)))

/-- Bounds `2^20 * L ≤ depth2CritInt M ≤ 2^21 * L` where `L = Nat.clog 2 (M + 2)`. -/
theorem depth2CritInt_bounds (M : ℕ) :
    let L := Nat.clog 2 (M + 2)
    1 ≤ L ∧ 2 ^ 20 * L ≤ depth2CritInt M ∧ depth2CritInt M ≤ 2 ^ 21 * L := by
  intro L
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    have hpos : 0 < Nat.clog 2 (M + 2) := Nat.clog_pos (by decide : 1 < 2) (by omega)
    omega
  refine ⟨hL1, ?_, ?_⟩
  · unfold depth2CritInt
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) L)
  · unfold depth2CritInt
    rw [pow_add, show (2 : ℕ) ^ 21 = 2 ^ 20 * 2 by norm_num, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    change 2 ^ Nat.clog 2 L ≤ 2 * L
    by_cases hL_eq : L = 1
    · rw [hL_eq]; simp
    · have hpos : 0 < Nat.clog 2 L := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hlt : 2 ^ (Nat.clog 2 L - 1) < L :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
      have heq : Nat.clog 2 L = (Nat.clog 2 L - 1) + 1 := by omega
      rw [heq, pow_succ]
      omega

/-- **Unconditional Depth-2 Half-Point Criticality**:
every depth-2 `AC0Formula n 2` of size `≤ M` is hereditarily half-point critical at scale
`depth2CritInt M = O(log M)`, proven directly from the derandomized single- and multi-switching
lemmas under standard Lean axioms. -/
theorem ac0_depth2_isHereditarilyCriticalAtHalf {n M : ℕ} (F : AC0Formula n 2)
    (hsize : F.size ≤ M) :
    IsHereditarilyCriticalAtHalf F.eval (depth2CritInt M : ℝ) := by
  classical
  intro ρ₀
  have hreq : restrictFunc F.eval ρ₀ = (F.restrict ρ₀).eval :=
    funext fun x => (AC0Formula.eval_restrict ρ₀ F x).symm
  rw [hreq]
  let F₀ := F.restrict ρ₀
  have hF₀size : F₀.size ≤ M := by
    rw [AC0Formula.size_restrict]; exact hsize
  obtain ⟨neg, G, hGlen, hGterm, hGnd, hGeval⟩ := ac0Formula_depth2_to_normDNF F₀
  have hGlenM : G.length ≤ M := le_trans hGlen hF₀size
  have hGtermM : ∀ T ∈ G, T.length ≤ M := fun T hT => le_trans (hGterm T hT) hF₀size
  have hdt_eq : ∀ ρ : Restriction n,
      dtDepth (restrictFunc F₀.eval ρ) =
        dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) := by
    intro ρ
    cases neg
    · have hfn : restrictFunc F₀.eval ρ =
          restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ := by
        funext x; simp [restrictFunc_eval, hGeval]
      rw [hfn]
    · have hfn : restrictFunc F₀.eval ρ =
          fun x => !(restrictFunc (fun y => Cslib.Logic.PL.DNF.eval y G) ρ x) := by
        funext x; simp [restrictFunc_eval, hGeval]
      rw [hfn, dtDepth_not_eq]
  intro t
  have htail_eq : rpDtTail (1 / (2 * (depth2CritInt M : ℝ))) F₀.eval t =
      rpDtTail (1 / (2 * (depth2CritInt M : ℝ))) (fun x => Cslib.Logic.PL.DNF.eval x G) t := by
    rw [rpDtTail_eq_sum, rpDtTail_eq_sum]
    simp_rw [hdt_eq]
  rw [htail_eq]
  let L := Nat.clog 2 (M + 2)
  obtain ⟨hL1, hcrit_lo, _⟩ := depth2CritInt_bounds M
  let a := 20 + Nat.clog 2 L + 1
  have ha_ge : 21 ≤ a := by dsimp only [a]; omega
  have hp_eq : (1 / (2 * (depth2CritInt M : ℝ))) = (1 / 2 : ℝ) ^ a := by
    unfold depth2CritInt
    dsimp only [a]
    push_cast
    rw [one_div_pow, pow_succ, mul_comm ((2 : ℝ) ^ _)]
  rw [hp_eq]
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
  have hp1 : (1 / 2 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hML : M ≤ 2 ^ L := le_trans (Nat.le_add_right M 2) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hL_p_bound : (L : ℝ) * (1 / 2 : ℝ) ^ a ≤ 1 / (2 ^ 21 : ℝ) := by
    rw [← hp_eq]
    have hpos : (0 : ℝ) < 2 * (depth2CritInt M : ℝ) := by
      have : 1 ≤ depth2CritInt M := by
        have := hcrit_lo; omega
      positivity
    rw [mul_one_div, div_le_div_iff₀ hpos (by positivity)]
    have hcast : ((2 ^ 21 * L : ℕ) : ℝ) ≤ ((2 * depth2CritInt M : ℕ) : ℝ) := by
      exact_mod_cast (by
        have h1 : 2 ^ 21 * L = 2 * (2 ^ 20 * L) := by ring
        omega : 2 ^ 21 * L ≤ 2 * depth2CritInt M)
    push_cast at hcast
    linarith
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · rw [rpDtTail_eq_sum, pow_zero]
    calc
      (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n =>
          0 ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ)),
          rpWeight ((1 / 2 : ℝ) ^ a) ρ)
        ≤ ∑ ρ : Restriction n, rpWeight ((1 / 2 : ℝ) ^ a) ρ :=
          Finset.sum_le_univ_sum_of_nonneg fun ρ => rpWeight_nonneg hp0 hp1 ρ
      _ = 1 := sum_rpWeight_eq_one _
  · by_cases ht_small : t ≤ 2 * L
    · -- Case 1: `1 ≤ t ≤ 2 * L`. Split `a = 2 + (a - 2)` so `p = (1/4) * p₂`.
      let p₁ : ℝ := (1 / 2 : ℝ) ^ 2
      let p₂ : ℝ := (1 / 2 : ℝ) ^ (a - 2)
      have hp_prod : (1 / 2 : ℝ) ^ a = p₁ * p₂ := by
        dsimp only [p₁, p₂]
        rw [← pow_add]
        congr 1
        omega
      have hp1_0 : 0 ≤ p₁ := by dsimp only [p₁]; positivity
      have hp1_1 : p₁ ≤ 1 := by dsimp only [p₁]; norm_num
      have hp2_0 : 0 ≤ p₂ := by dsimp only [p₂]; positivity
      have hp2_1 : p₂ ≤ 1 := by dsimp only [p₂]; exact pow_le_one₀ (by norm_num) (by norm_num)
      let bad1 (ρ₁ : Restriction n) : Prop :=
        ∃ T ∈ G, 10 * L < T.length ∧ termKilled ρ₁ T = false
      let g_ind (ρ : Restriction n) : ℝ :=
        if t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) then 1 else 0
      have htail_comp :
          rpDtTail ((1 / 2 : ℝ) ^ a) (fun x => Cslib.Logic.PL.DNF.eval x G) t =
            ∑ ρ₁ : Restriction n, rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂) := by
        rw [hp_prod, rpWeight_compRestr, rpDtTail_eq_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        dsimp only [g_ind]
        split_ifs <;> ring
      rw [htail_comp, ← Finset.sum_filter_add_sum_filter_not Finset.univ bad1]
      -- Part 1A: `bad1 ρ₁` has total weight `≤ (1/2) * (1/2)^t`
      have hbad1_bound :
          (∑ ρ₁ ∈ Finset.univ.filter bad1, rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
        have hinner_le1 : ∀ ρ₁ : Restriction n,
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤ 1 := by
          intro ρ₁
          calc
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
              ≤ ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * 1 := by
                refine Finset.sum_le_sum fun ρ₂ _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp2_0 hp2_1 ρ₂)
                dsimp only [g_ind]; split_ifs <;> norm_num
            _ = 1 := by simp [sum_rpWeight_eq_one]
        have hsum_bad :
            (∑ ρ₁ ∈ Finset.univ.filter bad1, rpWeight p₁ ρ₁) ≤
              (G.length : ℝ) * (5 / 8 : ℝ) ^ (10 * L) := by
          have hsub : ∀ ρ₁ : Restriction n,
              (if bad1 ρ₁ then rpWeight p₁ ρ₁ else 0) ≤
                ∑ j : Fin G.length,
                  if 10 * L < (G.get j).length ∧ termKilled ρ₁ (G.get j) = false then
                    rpWeight p₁ ρ₁
                  else 0 := by
            intro ρ₁
            by_cases hb : bad1 ρ₁
            · simp only [hb, ↓reduceIte]
              rcases hb with ⟨T, hTG, hTlen, hTnk⟩
              obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hTG
              have hle := Finset.single_le_sum
                (f := fun j' : Fin G.length =>
                  if 10 * L < (G.get j').length ∧ termKilled ρ₁ (G.get j') = false then
                    rpWeight p₁ ρ₁
                  else 0)
                (fun j' _ => by
                  split_ifs
                  · exact rpWeight_nonneg hp1_0 hp1_1 ρ₁
                  · exact le_rfl)
                (Finset.mem_univ j)
              simp only [List.get_eq_getElem] at hTlen hTnk hle ⊢
              simp only [hTlen, hTnk, and_self, ↓reduceIte] at hle
              exact hle
            · simp only [hb, ↓reduceIte]
              exact Finset.sum_nonneg fun j _ => by
                split_ifs
                · exact rpWeight_nonneg hp1_0 hp1_1 ρ₁
                · exact le_rfl
          calc
            (∑ ρ₁ ∈ Finset.univ.filter bad1, rpWeight p₁ ρ₁)
              = ∑ ρ₁ : Restriction n, if bad1 ρ₁ then rpWeight p₁ ρ₁ else 0 :=
                Finset.sum_filter _ _
            _ ≤ ∑ ρ₁ : Restriction n, ∑ j : Fin G.length,
                  if 10 * L < (G.get j).length ∧ termKilled ρ₁ (G.get j) = false then
                    rpWeight p₁ ρ₁
                  else 0 := Finset.sum_le_sum fun ρ₁ _ => hsub ρ₁
            _ = ∑ j : Fin G.length, ∑ ρ₁ : Restriction n,
                  if 10 * L < (G.get j).length ∧ termKilled ρ₁ (G.get j) = false then
                    rpWeight p₁ ρ₁
                  else 0 := Finset.sum_comm
            _ ≤ ∑ _j : Fin G.length, (5 / 8 : ℝ) ^ (10 * L) := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hlen_j : 10 * L < (G.get j).length
                · have hsimp :
                      (∑ ρ₁ : Restriction n,
                        if 10 * L < (G.get j).length ∧ termKilled ρ₁ (G.get j) = false then
                          rpWeight p₁ ρ₁
                        else 0) =
                      ∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => termKilled ρ₁ (G.get j) = false),
                        rpWeight p₁ ρ₁ := by
                    rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl fun ρ₁ _ => by simp only [hlen_j, true_and]
                  rw [hsimp, rp_not_termKilled_nodup_eq p₁ (hGnd _ (List.get_mem G j))]
                  have hp1_val : (1 + p₁) / 2 = (5 / 8 : ℝ) := by dsimp only [p₁]; norm_num
                  rw [hp1_val]
                  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                · simp only [hlen_j, false_and, ↓reduceIte, Finset.sum_const_zero]
                  positivity
            _ = (G.length : ℝ) * (5 / 8 : ℝ) ^ (10 * L) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc
          (∑ ρ₁ ∈ Finset.univ.filter bad1, rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
            ≤ ∑ ρ₁ ∈ Finset.univ.filter bad1, rpWeight p₁ ρ₁ * 1 :=
              Finset.sum_le_sum fun ρ₁ _ =>
                mul_le_mul_of_nonneg_left (hinner_le1 ρ₁) (rpWeight_nonneg hp1_0 hp1_1 ρ₁)
          _ = ∑ ρ₁ ∈ Finset.univ.filter bad1, rpWeight p₁ ρ₁ := by simp
          _ ≤ (G.length : ℝ) * (5 / 8 : ℝ) ^ (10 * L) := hsum_bad
          _ ≤ (2 : ℝ) ^ L * (5 / 8 : ℝ) ^ (10 * L) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast le_trans hGlenM hML
          _ = (2 * (5 / 8 : ℝ) ^ 10) ^ L := by rw [pow_mul, ← mul_pow]
          _ ≤ (1 / 8 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) (by norm_num) L
          _ = (1 / 2 : ℝ) ^ (3 * L) := by
              rw [pow_mul]; congr 1; norm_num
          _ ≤ (1 / 2 : ℝ) ^ (t + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by rw [pow_succ, mul_comm]
      -- Part 1B: good `ρ₁` makes `restrictDNF ρ₁ G` a `(10 * L)`-DNF
      have hgood1_bound :
          (∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => ¬bad1 ρ₁), rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
        have hper_good : ∀ ρ₁ : Restriction n, ¬bad1 ρ₁ →
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤
              (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
          intro ρ₁ hgood
          have hw_ρ₁ : (restrictDNF ρ₁ G).WidthAtMost (10 * L) := by
            intro T' hT'
            rw [restrictDNF_eq_filterMap] at hT'
            rcases List.mem_filterMap.mp hT' with ⟨T, hTG, hres⟩
            have hnk : termKilled ρ₁ T = false := by
              by_contra hkill
              have hkt : termKilled ρ₁ T = true := by
                cases h : termKilled ρ₁ T <;> simp_all
              rw [termKilled_eq_any] at hkt
              rcases List.any_eq_true.mp hkt with ⟨l, hlT, hlk⟩
              have hnone : restrictTerm ρ₁ T = none := by
                clear hres hgood hT' hTG hkt hkill
                induction T with
                | nil => cases hlT
                | cons hd tl ih =>
                  rcases List.mem_cons.mp hlT with rfl | htl
                  · rw [restrictTerm_cons]
                    obtain ⟨b, hρ, hne⟩ := (litKilled_eq_true_iff ρ₁ l).mp hlk
                    rw [restrictLit_eq_some_false_of_ne hρ hne]
                  · rw [restrictTerm_cons]
                    cases hhd : restrictLit ρ₁ hd with
                    | none => rw [ih htl]; rfl
                    | some b =>
                      cases b
                      · rfl
                      · exact ih htl
              rw [hnone] at hres
              cases hres
            have hTle : T.length ≤ 10 * L := by
              by_contra hgt
              exact hgood ⟨T, hTG, by omega, hnk⟩
            exact le_trans (restrictTerm_length_le ρ₁ T hres) hTle
          have htail_eq2 :
              (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) =
                rpDtTail p₂ (fun x => Cslib.Logic.PL.DNF.eval x (restrictDNF ρ₁ G)) t := by
            rw [rpDtTail_eq_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun ρ₂ _ => ?_
            have hfn : restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) (compRestr ρ₁ ρ₂) =
                restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x (restrictDNF ρ₁ G)) ρ₂ := by
              funext x
              simp only [restrictFunc_eval, ← fill_compRestr, restrictDNF_eval]
            dsimp only [g_ind]
            rw [hfn]
            split_ifs <;> ring
          rw [htail_eq2]
          have hsw := rpDtTail_dyadic_le_single_switching (a := a - 2) (by omega : 1 ≤ 10 * L) ht1
            hw_ρ₁
          have hbase : 10 * ((10 * L : ℕ) : ℝ) * p₂ ≤ 1 / 4 := by
            have hp2_eq : p₂ = 4 * (1 / 2 : ℝ) ^ a := by
              dsimp only [p₂]
              have ha2 : a = (a - 2) + 2 := by omega
              conv_rhs => rw [ha2, pow_add]
              ring
            rw [hp2_eq]
            push_cast
            have h1 := hL_p_bound
            nlinarith
          calc
            rpDtTail p₂ (fun x => Cslib.Logic.PL.DNF.eval x (restrictDNF ρ₁ G)) t
              ≤ (10 * ((10 * L : ℕ) : ℝ) * p₂) ^ t := hsw
            _ ≤ (1 / 4 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hbase t
            _ = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t := by rw [← mul_pow]; congr 1; norm_num
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (1 / 2 : ℝ) ≤ 1) ht1
                simpa using this
        calc
          (∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => ¬bad1 ρ₁), rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
            ≤ ∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => ¬bad1 ρ₁),
                rpWeight p₁ ρ₁ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) :=
              Finset.sum_le_sum fun ρ₁ hρ₁ =>
                mul_le_mul_of_nonneg_left (hper_good ρ₁ (Finset.mem_filter.mp hρ₁).2)
                  (rpWeight_nonneg hp1_0 hp1_1 ρ₁)
          _ ≤ ∑ ρ₁ : Restriction n, rpWeight p₁ ρ₁ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) :=
              Finset.sum_le_univ_sum_of_nonneg fun ρ₁ =>
                mul_nonneg (rpWeight_nonneg hp1_0 hp1_1 ρ₁) (by positivity)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
              rw [← Finset.sum_mul, sum_rpWeight_eq_one, one_mul]
      linarith
    · -- Case 2: `t > 2 * L` (hence `t ≥ 3`). Split `a = 13 + (a - 13)` so `p = 2^{-13} * p₂`.
      have ht_gt : 2 * L < t := by omega
      let t₁ := t / 2
      let t₂ := t - t₁
      have ht1_ge_L : L ≤ t₁ := by dsimp only [t₁]; omega
      have ht1_pos : 1 ≤ t₁ := by omega
      have ht2_ge_t1 : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; omega
      have ht2_ge2 : 2 ≤ t₂ := by dsimp only [t₁, t₂]; omega
      have hsum_t : t₁ + t₂ = t := by dsimp only [t₁, t₂]; omega
      let p₁ : ℝ := (1 / 2 : ℝ) ^ 13
      let p₂ : ℝ := (1 / 2 : ℝ) ^ (a - 13)
      have hp_prod : (1 / 2 : ℝ) ^ a = p₁ * p₂ := by
        dsimp only [p₁, p₂]
        rw [← pow_add]
        congr 1
        omega
      have hp1_0 : 0 ≤ p₁ := by dsimp only [p₁]; positivity
      have hp1_1 : p₁ ≤ 1 := by dsimp only [p₁]; norm_num
      have hp2_0 : 0 ≤ p₂ := by dsimp only [p₂]; positivity
      have hp2_1 : p₂ ≤ 1 := by dsimp only [p₂]; exact pow_le_one₀ (by norm_num) (by norm_num)
      -- Build the width-1 DNF family `Fs` of negated terms of `G`
      let Fs : List (DNF n) := G.map (fun T => T.map fun l => [litNeg l])
      let m := 2 ^ L
      have hm1 : 1 ≤ m := Nat.one_le_two_pow
      have hFs_len : Fs.length ≤ m := by
        dsimp only [Fs, m]
        rw [List.length_map]
        exact le_trans hGlenM hML
      have hFs_width : ∀ H ∈ Fs, H.WidthAtMost 1 := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨T, _, rfl⟩
        intro cl hcl
        rcases List.mem_map.mp hcl with ⟨l, _, rfl⟩
        simp
      have hFs_leaf : ∀ H ∈ Fs, dnfLeafCount H ≤ m := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨T, hTG, rfl⟩
        have hlc : dnfLeafCount (T.map fun l => [litNeg l]) = T.length := by
          rw [dnfLeafCount_eq_sum, List.map_map]
          have h1 : (T.map (List.length ∘ fun l : Literal n => [litNeg l])) =
              List.replicate T.length 1 := by
            clear hTG hH
            induction T with
            | nil => rfl
            | cons _ tl ih => simp [ih, List.replicate_succ]
          rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
        rw [hlc]
        exact le_trans (hGtermM T hTG) hML
      let bad2 (ρ₁ : Restriction n) : Prop := ¬HasPartialDT L t₁ (Fs.map (restrictDNF ρ₁))
      let g_ind (ρ : Restriction n) : ℝ :=
        if t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) then 1 else 0
      have htail_comp :
          rpDtTail ((1 / 2 : ℝ) ^ a) (fun x => Cslib.Logic.PL.DNF.eval x G) t =
            ∑ ρ₁ : Restriction n, rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂) := by
        rw [hp_prod, rpWeight_compRestr, rpDtTail_eq_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        dsimp only [g_ind]
        split_ifs <;> ring
      rw [htail_comp, ← Finset.sum_filter_add_sum_filter_not Finset.univ bad2]
      -- Part 2A: multi-switching failure bound `≤ (1/2) * (1/2)^t`
      have hbad2_bound :
          (∑ ρ₁ ∈ Finset.univ.filter bad2, rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
        have hinner_le1 : ∀ ρ₁ : Restriction n,
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤ 1 := by
          intro ρ₁
          calc
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
              ≤ ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * 1 := by
                refine Finset.sum_le_sum fun ρ₂ _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp2_0 hp2_1 ρ₂)
                dsimp only [g_ind]; split_ifs <;> norm_num
            _ = 1 := by simp [sum_rpWeight_eq_one]
        have hms := rp_not_hasPartialDT_dyadic_le_multi_switching (a := 13)
          le_rfl hm1 hL1 ht1_pos hFs_len hFs_width hFs_leaf
        have hceil_mul : L * ceilDiv t₁ L ≤ 2 * t₁ := by
          rw [ceilDiv_eq_div, mul_comm]
          have h1 : ((t₁ + L - 1) / L) * L ≤ t₁ + L - 1 := Nat.div_mul_le_self _ L
          omega
        calc
          (∑ ρ₁ ∈ Finset.univ.filter bad2, rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
            ≤ ∑ ρ₁ ∈ Finset.univ.filter bad2, rpWeight p₁ ρ₁ * 1 :=
              Finset.sum_le_sum fun ρ₁ _ =>
                mul_le_mul_of_nonneg_left (hinner_le1 ρ₁) (rpWeight_nonneg hp1_0 hp1_1 ρ₁)
          _ = ∑ ρ₁ ∈ Finset.univ.filter bad2, rpWeight p₁ ρ₁ := by simp
          _ = ∑ ρ₁ : Restriction n,
                Set.indicator {ρ₁ : Restriction n | bad2 ρ₁} (rpWeight p₁) ρ₁ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun ρ₁ _ => ?_
              by_cases h : HasPartialDT L t₁ (Fs.map (restrictDNF ρ₁)) <;>
                simp [bad2, Set.indicator, h]
          _ ≤ 4 * (m : ℝ) ^ (ceilDiv t₁ L) * (24 * (1 : ℝ) * p₁) ^ t₁ := by
              simpa [bad2, p₁] using hms
          _ ≤ 4 * (4 : ℝ) ^ t₁ * (24 * p₁) ^ t₁ := by
              have hm_le : (m : ℝ) ^ (ceilDiv t₁ L) ≤ (4 : ℝ) ^ t₁ := by
                dsimp only [m]
                push_cast
                rw [← pow_mul]
                calc
                  (2 : ℝ) ^ (L * ceilDiv t₁ L) ≤ (2 : ℝ) ^ (2 * t₁) :=
                    pow_le_pow_right₀ (by norm_num) hceil_mul
                  _ = (4 : ℝ) ^ t₁ := by rw [pow_mul]; norm_num
              have hmul : 24 * (1 : ℝ) * p₁ = 24 * p₁ := by ring
              rw [hmul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_le (by norm_num)) (by positivity)
          _ = 4 * (4 * (24 * p₁)) ^ t₁ := by rw [mul_assoc, ← mul_pow]
          _ ≤ 4 * (1 / 64 : ℝ) ^ t₁ := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine pow_le_pow_left₀ (by positivity) ?_ t₁
              dsimp only [p₁]; norm_num
          _ = (1 / 2 : ℝ) ^ (6 * t₁ - 2) := by
              have h6 : 6 * t₁ = (6 * t₁ - 2) + 2 := by omega
              have h64 : (1 / 64 : ℝ) ^ t₁ = (1 / 2 : ℝ) ^ (6 * t₁) := by
                rw [pow_mul]; congr 1; norm_num
              conv_lhs => rw [h64, h6, pow_add]
              ring
          _ ≤ (1 / 2 : ℝ) ^ (t + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by rw [pow_succ, mul_comm]
      -- Part 2B: on good `ρ₁`, union bound single switching over `≤ 2^t₁` leaves of `T_top`
      have hgood2_bound :
          (∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => ¬bad2 ρ₁), rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
        have hper_good : ∀ ρ₁ : Restriction n, ¬bad2 ρ₁ →
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂)) ≤
              (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
          intro ρ₁ hgood
          have hpart : HasPartialDT L t₁ (Fs.map (restrictDNF ρ₁)) := not_not.mp hgood
          rw [hasPartialDT_map_restrictDNF_iff] at hpart
          rcases hpart with ⟨T_top, hT_depth, hT_leaves⟩
          -- At each leaf of `T_top`, `restrictDNF (compRestr ρ₁ leaf.1) G` has width `≤ L`
          have hleaf_width : ∀ leaf ∈ dtLeaves T_top,
              (restrictDNF (compRestr ρ₁ leaf.1) G).WidthAtMost L := by
            intro leaf hleaf T' hT'
            rw [restrictDNF_eq_filterMap] at hT'
            rcases List.mem_filterMap.mp hT' with ⟨T, hTG, hres⟩
            have hHmem : (T.map fun l => [litNeg l]) ∈ Fs := List.mem_map_of_mem hTG
            have hdtL := hT_leaves leaf hleaf (T.map fun l => [litNeg l]) hHmem
            have hT'nd : (T'.map litVar).Nodup := by
              have hsub : T'.Sublist T := by
                clear hdtL hHmem hT_leaves hgood hTG hT'
                induction T generalizing T' with
                | nil =>
                  simp only [restrictTerm_nil, Option.some.injEq] at hres
                  subst hres; exact List.Sublist.slnil
                | cons hd tl ih =>
                  rw [restrictTerm_cons] at hres
                  cases hrl : restrictLit (compRestr ρ₁ leaf.1) hd with
                  | none =>
                    rw [hrl] at hres
                    cases htl : restrictTerm (compRestr ρ₁ leaf.1) tl with
                    | none => rw [htl] at hres; cases hres
                    | some r =>
                      simp only [htl, Option.map_some, Option.some.injEq] at hres
                      subst hres
                      exact List.Sublist.cons_cons hd (ih r htl)
                  | some b =>
                    rw [hrl] at hres
                    cases b
                    · cases hres
                    · dsimp only at hres
                      exact List.Sublist.cons hd (ih T' hres)
              exact (hGnd T hTG).sublist (hsub.map litVar)
            have hneg_eval :
                restrictFunc
                  (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x
                    (T.map fun l => [litNeg l])) ρ₁) leaf.1 =
                fun x => !(Cslib.Logic.PL.Term.eval x T') := by
              funext x
              have hev_neg : ∀ y : Assignment n,
                  Cslib.Logic.PL.DNF.eval y (T.map fun l => [litNeg l]) =
                    !(Cslib.Logic.PL.Term.eval y T) := by
                intro y
                apply Bool.eq_iff_iff.mpr
                rw [Cslib.Logic.PL.DNF.eval_eq_true_iff]
                constructor
                · rintro ⟨cl, hcl, hcle⟩
                  rcases List.mem_map.mp hcl with ⟨l, hlT, rfl⟩
                  have hl_f : y l.1 ≠ l.2 := by
                    simp only [Cslib.Logic.PL.Term.eval, List.all_cons, List.all_nil,
                      Bool.and_true, Cslib.Logic.PL.Literal.eval, litNeg_fst, litNeg_snd] at hcle
                    cases h1 : y l.1 <;> cases h2 : l.2 <;> simp_all
                  have hTf : Cslib.Logic.PL.Term.eval y T = false := by
                    by_contra hne
                    have ht : Cslib.Logic.PL.Term.eval y T = true := by
                      cases h : Cslib.Logic.PL.Term.eval y T <;> simp_all
                    exact hl_f ((Cslib.Logic.PL.Term.eval_eq_true_iff y T).mp ht l hlT)
                  simp [hTf]
                · intro hnot
                  have hTf : Cslib.Logic.PL.Term.eval y T = false := by
                    cases h : Cslib.Logic.PL.Term.eval y T <;> simp_all
                  have hnotAll : ¬∀ l ∈ T, y l.1 = l.2 := by
                    intro hall
                    have := (Cslib.Logic.PL.Term.eval_eq_true_iff y T).mpr hall
                    rw [hTf] at this; cases this
                  push Not at hnotAll
                  rcases hnotAll with ⟨l, hlT, hlf⟩
                  refine ⟨[litNeg l], List.mem_map_of_mem hlT, ?_⟩
                  simp only [Cslib.Logic.PL.Term.eval, List.all_cons, List.all_nil, Bool.and_true,
                    Cslib.Logic.PL.Literal.eval, litNeg_fst, litNeg_snd]
                  cases h1 : y l.1 <;> cases h2 : l.2 <;> simp_all
              rw [restrictFunc_compRestr, restrictFunc_eval]
              rw [hev_neg, ← restrictTerm_eval (compRestr ρ₁ leaf.1) T x, hres]
            rw [hneg_eval] at hdtL
            exact le_trans (length_le_dtDepth_neg_nodup_term hT'nd) hdtL
          -- Pointwise union bound: if `g_ind (compRestr ρ₁ ρ₂) = 1`, some leaf has `dtDepth ≥ t₂`
          have hpt_union : ∀ ρ₂ : Restriction n,
              g_ind (compRestr ρ₁ ρ₂) ≤
                ∑ idx : Fin (dtLeaves T_top).length,
                  if t₂ ≤ dtDepth (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x
                      (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx).1) G)) ρ₂)
                  then (1 : ℝ) else 0 := by
            intro ρ₂
            dsimp only [g_ind]
            split_ifs with hbad_ρ₂
            · by_contra hlt
              push Not at hlt
              have hall_lt : ∀ leaf ∈ dtLeaves T_top,
                  dtDepth (restrictFunc (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x G) (compRestr ρ₁ leaf.1)) ρ₂) ≤
                    t₂ - 1 := by
                intro leaf hleaf
                obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hleaf
                have hzero : (if t₂ ≤ dtDepth (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x
                      (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx).1) G)) ρ₂)
                    then (1 : ℝ) else 0) < 1 :=
                  lt_of_le_of_lt
                    (Finset.single_le_sum
                      (f := fun idx' : Fin (dtLeaves T_top).length =>
                        if t₂ ≤ dtDepth (restrictFunc
                          (fun x => Cslib.Logic.PL.DNF.eval x
                            (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx').1) G)) ρ₂)
                        then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ idx))
                    hlt
                have hnotge : ¬(t₂ ≤ dtDepth (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x
                      (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx).1) G)) ρ₂)) := by
                  intro hge; simp only [hge, ↓reduceIte] at hzero; linarith
                have hfn : restrictFunc (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x G)
                      (compRestr ρ₁ ((dtLeaves T_top).get idx).1)) ρ₂ =
                    restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x
                      (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx).1) G)) ρ₂ := by
                  funext x; simp [restrictFunc_eval, restrictDNF_eval]
                rw [hfn]
                omega
              let cont (ρ_leaf : Restriction n) : DecisionTree n :=
                (Cslib.DecisionTree.exists_computes_depth_eq_complexity
                  (restrictFunc (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x G) (compRestr ρ₁ ρ_leaf)) ρ₂)).choose
              have hcont_spec : ∀ ρ_leaf : Restriction n,
                  (cont ρ_leaf).Computes (restrictFunc (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x G) (compRestr ρ₁ ρ_leaf)) ρ₂) ∧
                  (cont ρ_leaf).depth = dtDepth (restrictFunc (restrictFunc
                    (fun x => Cslib.Logic.PL.DNF.eval x G) (compRestr ρ₁ ρ_leaf)) ρ₂) :=
                fun ρ_leaf =>
                  (Cslib.DecisionTree.exists_computes_depth_eq_complexity _).choose_spec
              let T_comb := dtComposeUnderRestr ρ₂ (fun _ => none) cont T_top
              have hT_comb_comp : T_comb.Computes
                  (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) (compRestr ρ₁ ρ₂)) := by
                intro x
                exact dtComposeUnderRestr_eval_eq ρ₁ ρ₂ (fun y => Cslib.Logic.PL.DNF.eval y G)
                  cont T_top (fun _ => none) [] (fun leaf hl => (hcont_spec leaf.1).1) x
                  (fun _ _ h => by cases h)
              have hT_comb_d : T_comb.depth ≤ T_top.depth + (t₂ - 1) :=
                dtComposeUnderRestr_depth_le ρ₂ cont (t₂ - 1) T_top (fun _ => none) []
                  (fun leaf hl => by rw [(hcont_spec leaf.1).2]; exact hall_lt leaf hl)
              have hdt_le : dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G)
                  (compRestr ρ₁ ρ₂)) ≤ T_comb.depth :=
                Cslib.DecisionTree.complexity_le_depth hT_comb_comp
              omega
            · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hleaves_card : (dtLeaves T_top).length ≤ 2 ^ t₁ :=
            le_trans (dtLeaves_length_and_depth T_top).1 (Nat.pow_le_pow_right (by omega) hT_depth)
          have hbase2 : 10 * (L : ℝ) * p₂ ≤ 1 / 16 := by
            have hp2_eq : p₂ = 8192 * (1 / 2 : ℝ) ^ a := by
              dsimp only [p₂]
              have ha13 : a = (a - 13) + 13 := by omega
              conv_rhs => rw [ha13, pow_add]
              ring
            rw [hp2_eq]
            have h1 := hL_p_bound
            nlinarith
          calc
            (∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
              ≤ ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ *
                  ∑ idx : Fin (dtLeaves T_top).length,
                    if t₂ ≤ dtDepth (restrictFunc
                      (fun x => Cslib.Logic.PL.DNF.eval x
                        (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx).1) G)) ρ₂)
                    then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun ρ₂ _ =>
                  mul_le_mul_of_nonneg_left (hpt_union ρ₂) (rpWeight_nonneg hp2_0 hp2_1 ρ₂)
            _ = ∑ idx : Fin (dtLeaves T_top).length,
                  rpDtTail p₂ (fun x => Cslib.Logic.PL.DNF.eval x
                    (restrictDNF (compRestr ρ₁ ((dtLeaves T_top).get idx).1) G)) t₂ := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun idx _ => ?_
                rw [rpDtTail_eq_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun ρ₂ _ => by split_ifs <;> ring
            _ ≤ ∑ _idx : Fin (dtLeaves T_top).length, (10 * (L : ℝ) * p₂) ^ t₂ := by
                refine Finset.sum_le_sum fun idx _ => ?_
                exact rpDtTail_dyadic_le_single_switching (a := a - 13) hL1 (by omega)
                  (hleaf_width _ (List.get_mem _ idx))
            _ = ((dtLeaves T_top).length : ℝ) * (10 * (L : ℝ) * p₂) ^ t₂ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ t₂ * (1 / 16 : ℝ) ^ t₂ := by
                refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hbase2 t₂)
                  (by positivity) (by positivity)
                have h2le : (dtLeaves T_top).length ≤ 2 ^ t₂ :=
                  le_trans hleaves_card (Nat.pow_le_pow_right (by omega) ht2_ge_t1)
                exact_mod_cast h2le
            _ = (1 / 8 : ℝ) ^ t₂ := by rw [← mul_pow]; congr 1; norm_num
            _ = (1 / 2 : ℝ) ^ (3 * t₂) := by rw [pow_mul]; congr 1; norm_num
            _ ≤ (1 / 2 : ℝ) ^ (t + 1) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by rw [pow_succ, mul_comm]
        calc
          (∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => ¬bad2 ρ₁), rpWeight p₁ ρ₁ *
              ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g_ind (compRestr ρ₁ ρ₂))
            ≤ ∑ ρ₁ ∈ Finset.univ.filter (fun ρ₁ => ¬bad2 ρ₁),
                rpWeight p₁ ρ₁ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) :=
              Finset.sum_le_sum fun ρ₁ hρ₁ =>
                mul_le_mul_of_nonneg_left (hper_good ρ₁ (Finset.mem_filter.mp hρ₁).2)
                  (rpWeight_nonneg hp1_0 hp1_1 ρ₁)
          _ ≤ ∑ ρ₁ : Restriction n, rpWeight p₁ ρ₁ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) :=
              Finset.sum_le_univ_sum_of_nonneg fun ρ₁ =>
                mul_nonneg (rpWeight_nonneg hp1_0 hp1_1 ρ₁) (by positivity)
          _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
              rw [← Finset.sum_mul, sum_rpWeight_eq_one, one_mul]
      linarith

/-! ### Unconditional Explicit Depth-2 `AC0Formula` PRG and Concrete `CNFPRGProvider` -/

/-- Number of polarized steps for unconditional depth-2 `AC0Formula` fooling. -/
@[expose] def depth2WalkRounds (n M epsInv : ℕ) : ℕ :=
  (512 * (depth2CritInt M) ^ 2) * Nat.clog 2 (n * epsInv + 2)

/-- Formula for `depth2WalkRounds`. -/
theorem depth2WalkRounds_eq (n M epsInv : ℕ) :
    depth2WalkRounds n M epsInv =
      (512 * (depth2CritInt M) ^ 2) * Nat.clog 2 (n * epsInv + 2) := rfl

/-- Small-bias field dimension for unconditional depth-2 `AC0Formula` fooling. -/
@[expose] def depth2WalkFieldDim (n M epsInv : ℕ) : ℕ :=
  Nat.clog 2 (max (128 * n * depth2CritInt M) (depth2WalkRounds n M epsInv * n * epsInv) + 2)

/-- Formula for `depth2WalkFieldDim`. -/
theorem depth2WalkFieldDim_eq (n M epsInv : ℕ) :
    depth2WalkFieldDim n M epsInv =
      Nat.clog 2
        (max (128 * n * depth2CritInt M) (depth2WalkRounds n M epsInv * n * epsInv) + 2) := rfl

/-- **Unconditional Explicit Boolean PRG for Depth-2 `AC0Formula n 2` of Size `≤ M`**. -/
@[expose] noncomputable def polarizedDepth2PRG (n M epsInv : ℕ) :
    Assignment ((2 * depth2WalkFieldDim n M epsInv) * depth2WalkRounds n M epsInv) →
      Assignment n :=
  polarizedWalkPRG (1 / (8 * (depth2CritInt M : ℝ)))
    (depth2WalkFieldDim n M epsInv) n (depth2WalkRounds n M epsInv)

/-- `polarizedDepth2PRG n M epsInv` `(1 / epsInv)`-fools every depth-2 `AC0Formula n 2` of size
`≤ M`, unconditionally under standard Lean axioms. -/
theorem polarizedDepth2PRG_fools_ac0_depth2 (n M epsInv : ℕ) (heps1 : 1 ≤ epsInv) :
    EpsFools (polarizedDepth2PRG n M epsInv)
      {f : BoolFunc n | ∃ F : AC0Formula n 2, F.size ≤ M ∧ F.eval = f}
      (1 / (epsInv : ℝ)) := by
  unfold polarizedDepth2PRG
  set L : ℕ := depth2CritInt M
  have hL1_nat : 1 ≤ L := by
    have h := depth2CritInt_bounds M
    dsimp only [L]
    omega
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1_nat
  set p : ℝ := 1 / (8 * (L : ℝ))
  have hp_pos : 0 < p := by positivity
  set K : ℕ := 512 * L ^ 2
  set B : ℕ := Nat.clog 2 (n * epsInv + 2)
  set R : ℕ := depth2WalkRounds n M epsInv
  set r : ℕ := depth2WalkFieldDim n M epsInv
  have hr_ge1 : 128 * n * L ≤ 2 ^ r := by
    dsimp only [r, depth2WalkFieldDim]
    exact le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ 2))
      (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hr_ge2 : R * n * epsInv ≤ 2 ^ r := by
    dsimp only [r, depth2WalkFieldDim]
    exact le_trans (le_trans (le_max_right _ _) (Nat.le_add_right _ 2))
      (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hr_bias : (n : ℝ) / (2 ^ r : ℝ) ≤ p / 16 := by
    rw [show p / 16 = 1 / (128 * (L : ℝ)) by dsimp only [p]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((128 * n * L : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr hr_ge1
    push_cast at hcast
    linarith
  have h1mp_nn : 0 ≤ 1 - p ^ 2 / 8 := by
    have hp_le1 : p ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith
  have hdecay_K : (1 - p ^ 2 / 8) ^ K ≤ (1 / 2 : ℝ) := by
    have h1_sub : 1 - p ^ 2 / 8 ≤ Real.exp (-(p ^ 2 / 8)) := by
      linarith [Real.add_one_le_exp (-(p ^ 2 / 8))]
    have hpow_exp : (1 - p ^ 2 / 8) ^ K ≤ Real.exp (-(K : ℝ) * (p ^ 2 / 8)) := by
      calc
        (1 - p ^ 2 / 8) ^ K
          ≤ (Real.exp (-(p ^ 2 / 8))) ^ K := pow_le_pow_left₀ h1mp_nn h1_sub K
        _ = Real.exp ((K : ℝ) * (-(p ^ 2 / 8))) := (Real.exp_nat_mul _ K).symm
        _ = Real.exp (-(K : ℝ) * (p ^ 2 / 8)) := by ring_nf
    have hprod_one : -(K : ℝ) * (p ^ 2 / 8) = -1 := by
      dsimp only [K, p]
      push_cast
      have hL_ne : (L : ℝ) ≠ 0 := by linarith
      field_simp [hL_ne]
      ring
    rw [hprod_one, Real.exp_neg] at hpow_exp
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv_le : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_eq_one_div, one_div_le_one_div (Real.exp_pos 1) (by norm_num)]
      exact hexp1
    exact le_trans hpow_exp hinv_le
  have hround_term : (n : ℝ) * (1 - p ^ 2 / 8) ^ R ≤ 1 / (epsInv : ℝ) := by
    have hR_eq : R = K * B := rfl
    rw [hR_eq, pow_mul]
    have hpow_B : ((1 - p ^ 2 / 8) ^ K) ^ B ≤ 1 / (2 : ℝ) ^ B := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (pow_nonneg h1mp_nn K) hdecay_K B
    have h2B : n * epsInv + 2 ≤ 2 ^ B := Nat.le_pow_clog (by decide : 1 < 2) _
    calc
      (n : ℝ) * ((1 - p ^ 2 / 8) ^ K) ^ B
        ≤ (n : ℝ) * (1 / (2 : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left hpow_B (Nat.cast_nonneg _)
      _ ≤ 1 / (epsInv : ℝ) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hle : n * epsInv ≤ 2 ^ B := by omega
          have hcast : ((n * epsInv : ℕ) : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) :=
            (Nat.cast_le (α := ℝ)).mpr hle
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hwalk_term : (R : ℝ) * ((n : ℝ) / (2 ^ r : ℝ)) ≤ 1 / (epsInv : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hcast : ((R * n * epsInv : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr hr_ge2
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have herr_sum :
      (1 / 2 : ℝ) * ((n : ℝ) * (1 - p ^ 2 / 8) ^ R + (R : ℝ) * ((n : ℝ) / (2 ^ r : ℝ))) ≤
        1 / (epsInv : ℝ) := by linarith
  have hfools_crit := polarizedWalkPRG_fools_hereditarilyCriticalAtHalf
    (r := r) (n := n) (R := R) (lam := (L : ℝ)) (p := p) (eps := 1 / (epsInv : ℝ))
    hL1 hp_pos.le le_rfl hr_bias herr_sum
  intro f hf
  rcases hf with ⟨F, hFsize, hFeval⟩
  rw [← hFeval]
  exact hfools_crit F.eval (ac0_depth2_isHereditarilyCriticalAtHalf F hFsize)

/-- Deduplicate and filter tautological clauses so each surviving clause has length `≤ n`. -/
@[expose] def normClause (n : ℕ) (cl : Clause n) : Option (Clause n) :=
  if (List.finRange n).any (fun i => decide ((i, true) ∈ cl ∧ (i, false) ∈ cl)) then
    none
  else
    some ((List.finRange n).filterMap fun i =>
      if (i, true) ∈ cl then some (i, true)
      else if (i, false) ∈ cl then some (i, false)
      else none)

/-- Specification of `normClause`: preserves clause evaluation and bounds clause length by `n`. -/
theorem normClause_spec {n : ℕ} (cl : Clause n) :
    match normClause n cl with
    | none => ∀ x : Assignment n, Cslib.Logic.PL.Clause.eval x cl = true
    | some clOut =>
      clOut.length ≤ n ∧
      ∀ x : Assignment n, Cslib.Logic.PL.Clause.eval x clOut = Cslib.Logic.PL.Clause.eval x cl := by
  unfold normClause
  cases htaut : (List.finRange n).any (fun i => decide ((i, true) ∈ cl ∧ (i, false) ∈ cl))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hno_taut : ∀ i : Fin n, ¬((i, true) ∈ cl ∧ (i, false) ∈ cl) := by
      intro i hboth
      have htrue : (List.finRange n).any
          (fun j => decide ((j, true) ∈ cl ∧ (j, false) ∈ cl)) = true :=
        List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hboth⟩
      rw [htrue] at htaut
      cases htaut
    refine ⟨?_, fun x => ?_⟩
    · calc
        ((List.finRange n).filterMap _).length
          ≤ (List.finRange n).length := List.length_filterMap_le _ _
        _ = n := List.length_finRange
    · apply Bool.eq_iff_iff.mpr
      simp only [Cslib.Logic.PL.Clause.eval_eq_true_iff, List.mem_filterMap,
        List.mem_finRange, true_and]
      constructor
      · rintro ⟨l, ⟨i, hi_opt⟩, hl_eval⟩
        by_cases ht : (i, true) ∈ cl
        · simp only [ht, ↓reduceIte, Option.some.injEq] at hi_opt
          subst hi_opt
          exact ⟨(i, true), ht, hl_eval⟩
        · simp only [ht, ↓reduceIte] at hi_opt
          by_cases hf : (i, false) ∈ cl
          · simp only [hf, ↓reduceIte, Option.some.injEq] at hi_opt
            subst hi_opt
            exact ⟨(i, false), hf, hl_eval⟩
          · simp only [hf, ↓reduceIte] at hi_opt
            cases hi_opt
      · rintro ⟨⟨i, pos⟩, hmem, hl_eval⟩
        refine ⟨(i, pos), ⟨i, ?_⟩, hl_eval⟩
        cases pos
        · have hnt : (i, true) ∉ cl := fun ht => hno_taut i ⟨ht, hmem⟩
          simp only [hnt, hmem, ↓reduceIte]
        · simp only [hmem, ↓reduceIte]
  · simp only [↓reduceIte]
    intro x
    rcases List.any_eq_true.mp htaut with ⟨i, _, hi⟩
    rw [decide_eq_true_eq] at hi
    rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
    cases hxi : x i
    · exact ⟨(i, false), hi.2, by simp [hxi]⟩
    · exact ⟨(i, true), hi.1, by simp [hxi]⟩

/-- Normalize a `CNF n` so every clause has length `≤ n` without increasing clause count. -/
@[expose] def normCNF (n : ℕ) (C : CNF n) : CNF n :=
  C.filterMap (normClause n)

/-- Normalization preserves CNF evaluation. -/
theorem normCNF_eval {n : ℕ} (C : CNF n) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (normCNF n C) = Cslib.Logic.PL.CNF.eval x C := by
  unfold normCNF Cslib.Logic.PL.CNF.eval
  induction C with
  | nil => rfl
  | cons cl tl ih =>
    have hsp := normClause_spec cl
    simp only [List.filterMap_cons, List.all_cons]
    cases hnc : normClause n cl with
    | none =>
      rw [hnc] at hsp
      simp [hsp x, ih]
    | some clOut =>
      rw [hnc] at hsp
      simp [hsp.2 x, ih]

/-- Size bound for `(cnfToAC0Formula (normCNF n C))`: at most `1 + C.length * (n + 1)`. -/
theorem normCNF_toAC0Formula_size_le {n : ℕ} (C : CNF n) :
    (cnfToAC0Formula (normCNF n C)).size ≤ 1 + C.length * (n + 1) := by
  have hcl_sum : ∀ bs : List (AC0Formula n 0),
      (bs.map (@AC0Formula.size n 0)).sum = bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ ls ih =>
      change 1 + (ls.map (@AC0Formula.size n 0)).sum = ls.length + 1
      omega
  have hcl_size : ∀ clOut : Clause n, clOut.length ≤ n →
      (@AC0Formula.size n 1 (AC0Layer.bigOr (clOut.map AC0Base.lit))) ≤ n + 1 := by
    intro clOut hlen
    have hs := hcl_sum (clOut.map AC0Base.lit)
    have hl : ((clOut.map AC0Base.lit) : List (AC0Formula n 0)).length = clOut.length :=
      List.length_map _
    change 1 + (((clOut.map AC0Base.lit) : List (AC0Formula n 0)).map
      (@AC0Formula.size n 0)).sum ≤ n + 1
    omega
  rw [cnfToAC0Formula_eq]
  suffices hsum :
      (((normCNF n C).map fun cl =>
          (AC0Layer.bigOr (cl.map AC0Base.lit) : AC0Formula n 1)).map
        (@AC0Formula.size n 1)).sum ≤
      C.length * (n + 1) by
    change 1 + (((normCNF n C).map fun cl =>
      (AC0Layer.bigOr (cl.map AC0Base.lit) : AC0Formula n 1)).map
        (@AC0Formula.size n 1)).sum ≤ 1 + C.length * (n + 1)
    omega
  unfold normCNF
  induction C with
  | nil => exact Nat.zero_le _
  | cons cl tl ih =>
    have hsp := normClause_spec cl
    simp only [List.filterMap_cons, List.length_cons]
    cases hnc : normClause n cl with
    | none =>
      calc
        (((tl.filterMap (normClause n)).map _).map _).sum ≤ tl.length * (n + 1) := ih
        _ ≤ (tl.length + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    | some clOut =>
      rw [hnc] at hsp
      have hc := hcl_size clOut hsp.1
      change (@AC0Formula.size n 1 (AC0Layer.bigOr (clOut.map AC0Base.lit))) +
          (((tl.filterMap (normClause n)).map _).map _).sum ≤ (tl.length + 1) * (n + 1)
      calc
        (@AC0Formula.size n 1 (AC0Layer.bigOr (clOut.map AC0Base.lit))) +
            (((tl.filterMap (normClause n)).map _).map _).sum
          ≤ (n + 1) + tl.length * (n + 1) := Nat.add_le_add hc ih
        _ = (tl.length + 1) * (n + 1) := by ring

/-- **Unconditional Polarized-Walk `CNFPRGProvider`**:
explicit CNF pseudorandom generator, provably valid under standard Lean axioms. -/
@[expose] noncomputable def uncondPolarizedCNFPRG : CNFPRGProvider where
  seedLen n m epsInv :=
    (2 * depth2WalkFieldDim n (1 + m * (n + 1)) epsInv) *
      depth2WalkRounds n (1 + m * (n + 1)) epsInv
  gen n m epsInv :=
    polarizedDepth2PRG n (1 + m * (n + 1)) epsInv

/-- `uncondPolarizedCNFPRG` seed-length projection formula. -/
theorem uncondPolarizedCNFPRG_seedLen (n m epsInv : ℕ) :
    uncondPolarizedCNFPRG.seedLen n m epsInv =
      (2 * depth2WalkFieldDim n (1 + m * (n + 1)) epsInv) *
        depth2WalkRounds n (1 + m * (n + 1)) epsInv := rfl

/-- `uncondPolarizedCNFPRG` is unconditionally valid under standard Lean axioms. -/
theorem uncondPolarizedCNFPRG_isValid : uncondPolarizedCNFPRG.IsValid := by
  intro n m epsInv heps1 f hf
  rcases hf with ⟨C, hClen, hCeval⟩
  have hfools := polarizedDepth2PRG_fools_ac0_depth2 n (1 + m * (n + 1)) epsInv heps1
  refine hfools f ⟨cnfToAC0Formula (normCNF n C), ?_, ?_⟩
  · calc
      (cnfToAC0Formula (normCNF n C)).size ≤ 1 + C.length * (n + 1) :=
        normCNF_toAC0Formula_size_le C
      _ ≤ 1 + m * (n + 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hClen) 1
  · funext x
    rw [eval_cnfToAC0Formula, normCNF_eval]
    exact congrFun hCeval x

end Papers.arxiv_2301_10102
