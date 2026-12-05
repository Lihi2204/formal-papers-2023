module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "On extremal
   problems on multigraphs", arXiv:2301.10430, https://arxiv.org/abs/2301.10430, DOI:
   https://doi.org/10.1007/s00373-024-02850-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10430.PartitionOpt

import Mathlib.Data.Fin.VecNotation

/-!
# Small Cases, Asymptotics, and Case 1 Errata (`n ≥ 8`, `n = 6`, `n = 5`)

This module formalizes the averaging/AM-GM upper bounds, Theorem 1(i) (`n ≥ 8`, proved for all
`n ≥ 7`), Theorem 1(iii) (`n = 6`, `a ≥ 3`) together with the failure of the
Day-Falgas-Ravry-Treglown conjecture at `n = 6`, Theorem 1(iv) (`n = 5`, `a ≥ 3`), and the
two Case 1 source discrepancy witnesses in Ran Gu and Shuaichao Wang ("On extremal problems on
multigraphs", `arXiv:2301.10430`).

## Source correspondence

- `MULTIGRAPH.tex`:
  - Lines 264-275: `isSQMultigraph_five_uniformTotalWeight_le`, `prodExtremal_five_le_amgm`,
    `turanMaxProd_two_two_le_prodExtremal_five`.
  - Lines 140-141, 257-298, `\eqref{e2}`: `tendsto_amgm_div_turan22Prod`,
    `theorem_one_part_i_ge_seven`, `theorem_one_part_i`.
  - Lines 148-153, 162-163, 428-449: `c6CycleWeight`, `isSQMultigraph_c6CycleWeight`,
    `uniformTotalProd_c6CycleWeight`, `theorem_one_part_iii`, `conj_pointwise_fails_at_six`.
  - Lines 155-156, 451-456: `theorem_one_part_iv`.
  - Lines 176-182 (Lemma 1 `\label{gg}` literal print discrepancy):
    `erratum_lemma_one_literal_discrepancy`.
  - Lines 373-384 (Case II Subcase 3 intermediate bound & Case II summary):
    `counterexampleGStar`, `erratum_case_two_subcase_three`.

## Formalization Notes

- Lemma 1 (`\label{gg}`, lines 176-182): part (ii) literally prints `∏_{i=1}^t ω_i` in place of
  `∏_{i=1}^n ω_i`, `a, n ∈ [0, n]` in place of `t ∈ [0, n]`, and omits `a ≥ 1`. Witnessed by
  `erratum_lemma_one_literal_discrepancy`.
- Case II Subcase 3(b)(ii) (line 374) & Case II conclusion (line 384): `counterexampleGStar a`
  satisfies all hypotheses of Case II Subcase 3(b)(ii) and is a `(7, 5, 10a + 4)`-multigraph,
  but has `5 > 3` edges of multiplicity `a + 1` (a `C_4` on `{3, 4, 5, 6}` plus `{1, 2}`),
  giving product `a ^ 15 * (a + 1) ^ 5 * (a + 2)` strictly exceeding both `a ^ 17 * (a + 1) ^ 3
  * (a + 2)` (line 374) and `a ^ 16 * (a + 1) ^ 4 * (a + 2)` (line 384). Witnessed by
  `erratum_case_two_subcase_three`.
-/

namespace Papers.arxiv_2301_10430

public section

open Finset Filter Topology ExtremalMultigraph TauCeti.UniformHypergraph

/-! ### 1. Averaging Edge Bound and Integral AM-GM Upper Bound (`n ≥ 5`) -/

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma div_five_le_choose_two (n : ℕ) : (n * (n - 1)) / 5 ≤ n.choose 2 := by
  rw [← two_mul_choose_two_eq n]
  have h : 2 * n.choose 2 < 5 * (n.choose 2 + 1) := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h)

/-- Averaging upper bound on total edge multiplicity: any `(n, 5, 10a + 4)`-multigraph on
`n ≥ 5` vertices has at most `C(n, 2) * a + ⌊n(n - 1) / 5⌋` edges. -/
theorem isSQMultigraph_five_uniformTotalWeight_le {n a : ℕ} {w : Finset (Fin n) → ℕ}
    (hn : 5 ≤ n) (hw : IsSQMultigraph 5 (10 * a + 4) w) :
    uniformTotalWeight 2 w ≤ n.choose 2 * a + (n * (n - 1)) / 5 := by
  have havg := choose_mul_uniformTotalWeight_le_of_isSQMultigraph (by decide : 2 ≤ 5) hw
  simp only [Fintype.card_fin] at havg
  have hchoose_id : n.choose 5 * 10 = n.choose 2 * (n - 2).choose 3 := by
    have hcm := Nat.choose_mul (n := n) (k := 5) (s := 2) (by decide : 2 ≤ 5)
    simpa [show (5 : ℕ).choose 2 = 10 by decide] using hcm
  have hpos : 0 < (n - 2).choose 3 := Nat.choose_pos (by omega)
  have h10 : 10 * uniformTotalWeight 2 w ≤ n.choose 2 * (10 * a + 4) := by
    have hmul : (n - 2).choose 3 * (10 * uniformTotalWeight 2 w) ≤
        (n - 2).choose 3 * (n.choose 2 * (10 * a + 4)) := by
      calc (n - 2).choose 3 * (10 * uniformTotalWeight 2 w)
          = 10 * ((n - 2).choose 3 * uniformTotalWeight 2 w) := by ring
        _ ≤ 10 * (n.choose 5 * (10 * a + 4)) := Nat.mul_le_mul_left 10 havg
        _ = (n.choose 5 * 10) * (10 * a + 4) := by ring
        _ = (n.choose 2 * (n - 2).choose 3) * (10 * a + 4) := by rw [hchoose_id]
        _ = (n - 2).choose 3 * (n.choose 2 * (10 * a + 4)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have h2c : 4 * n.choose 2 = 2 * (n * (n - 1)) := by
    rw [← two_mul_choose_two_eq n]; ring
  have h2mul : 2 * (5 * uniformTotalWeight 2 w) ≤ 2 * (5 * (n.choose 2 * a) + n * (n - 1)) := by
    calc 2 * (5 * uniformTotalWeight 2 w)
        = 10 * uniformTotalWeight 2 w := by ring
      _ ≤ n.choose 2 * (10 * a + 4) := h10
      _ = 2 * (5 * (n.choose 2 * a)) + 4 * n.choose 2 := by ring
      _ = 2 * (5 * (n.choose 2 * a) + n * (n - 1)) := by rw [h2c]; ring
  have h5 : 5 * uniformTotalWeight 2 w ≤ 5 * (n.choose 2 * a) + n * (n - 1) := by linarith
  have hdiv : uniformTotalWeight 2 w ≤ (5 * (n.choose 2 * a) + n * (n - 1)) / 5 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by linarith)
  rwa [Nat.mul_add_div (by decide : 0 < 5)] at hdiv

/-- Integral AM-GM upper bound on `ex_Π(n, 5, 10a + 4)` for `n ≥ 5` and `a ≥ 1`. -/
theorem prodExtremal_five_le_amgm {n a : ℕ} (hn : 5 ≤ n) (ha : 1 ≤ a) :
    prodExtremal n 5 (10 * a + 4) ≤
      a ^ (n.choose 2 - (n * (n - 1)) / 5) * (a + 1) ^ ((n * (n - 1)) / 5) := by
  obtain ⟨w, hw, hprod⟩ := exists_isSQMultigraph_edgeTotalProd_eq (n := n) (s := 5)
    (q := 10 * a + 4) (by decide : 2 ≤ 5) hn
  rw [← hprod, uniformTotalProd_def]
  set S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  by_cases hzero : ∏ e ∈ S, w e = 0
  · rw [hzero]
    exact (Nat.mul_pos (pow_pos ha _) (pow_pos (by omega : 0 < a + 1) _)).le
  · have hwt := isSQMultigraph_five_uniformTotalWeight_le hn hw
    rw [uniformTotalWeight_def] at hwt
    have hcardS : #S = n.choose 2 := by simp [S]
    let e₀ : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have he₀ : e₀ ∈ S := by
      refine mem_powersetCard.mpr ⟨subset_univ _, card_pair ?_⟩
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    set T : ℕ := n.choose 2 * a + (n * (n - 1)) / 5
    set d : ℕ := T - ∑ e ∈ S, w e
    let w' : Finset (Fin n) → ℕ := Function.update w e₀ (w e₀ + d)
    have hle_w : ∀ e ∈ S, w e ≤ w' e := fun e _ ↦ by
      by_cases he : e = e₀
      · subst he; simp [w']
      · simp [w', he]
    have hprod_le : ∏ e ∈ S, w e ≤ ∏ e ∈ S, w' e := by
      gcongr with e he
      exact hle_w e he
    have hsum_w' : ∑ e ∈ S, w' e = a * #S + (n * (n - 1)) / 5 := by
      have hsplit_w := add_sum_erase S w he₀
      have hsplit_w' := add_sum_erase S w' he₀
      have hcongr : ∑ e ∈ S.erase e₀, w' e = ∑ e ∈ S.erase e₀, w e :=
        sum_congr rfl fun e he ↦ by simp [w', (mem_erase.mp he).1]
      have he₀' : w' e₀ = w e₀ + d := by simp [w']
      have hd_sum : (∑ e ∈ S, w e) + d = T := Nat.add_sub_of_le hwt
      have hsum_eq_T : ∑ e ∈ S, w' e = T := by linarith
      rw [hsum_eq_T, hcardS]
      change n.choose 2 * a + (n * (n - 1)) / 5 = a * n.choose 2 + (n * (n - 1)) / 5
      ring
    have hamgm := prod_le_pow_mul_pow_of_sum_eq S w' (hcardS ▸ div_five_le_choose_two n) hsum_w'
    rw [hcardS] at hamgm
    exact hprod_le.trans hamgm

/-- Canonical Turán lower bound for `n ≥ 5` and `a ≥ 2`:
`Π_{2,2}(a, n) ≤ ex_Π(n, 5, 10a + 4)`. -/
theorem turanMaxProd_two_two_le_prodExtremal_five {n a : ℕ} (hn : 5 ≤ n) (ha : 2 ≤ a) :
    turanMaxProd 2 2 a n ≤ prodExtremal n 5 (10 * a + 4) := by
  simpa [sigma_two_two_five ha] using
    turanMaxProd_le_prodExtremal (r := 2) (d := 2) (a := a) (s := 5) (n := n)
      (by decide) (by decide) hn

/-! ### 2. Asymptotic Theorem 1(i) (`n ≥ 8`, proved for `n ≥ 7`) -/

/-- Asymptotic ratio bound: for fixed `n ≥ 5` and `x ≤ n`, the integral AM-GM upper bound
divided by `turan22Prod a n x` tends to `1` as `a → ∞`. -/
theorem tendsto_amgm_div_turan22Prod {n x : ℕ} (hn : 5 ≤ n) (hx : x ≤ n) :
    Tendsto (fun a : ℕ ↦
      ((a ^ (n.choose 2 - (n * (n - 1)) / 5) * (a + 1) ^ ((n * (n - 1)) / 5) : ℕ) : ℝ) /
        (turan22Prod a n x : ℝ)) atTop (𝓝 1) := by
  set m : ℕ := n.choose 2
  set t : ℕ := (n * (n - 1)) / 5
  set c₁ : ℕ := x.choose 2
  set c₂ : ℕ := (n - x).choose 2
  set c₃ : ℕ := x * (n - x)
  have ht : t ≤ m := div_five_le_choose_two n
  have hsplit : c₁ + c₂ + c₃ = m := choose_two_split hx
  have hcast_eq :
      (fun a : ℕ ↦ ((a ^ (m - t) * (a + 1) ^ t : ℕ) : ℝ) / (turan22Prod a n x : ℝ)) =ᶠ[atTop]
        fun a : ℕ ↦ (1 + 1 / (a : ℝ)) ^ t /
          ((1 - 2 / (a : ℝ)) ^ c₁ * (1 + 1 / (a : ℝ)) ^ c₃) := by
    filter_upwards [eventually_ge_atTop n] with a han
    have ha : 3 ≤ a := by omega
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : ((a ^ (m - t) * (a + 1) ^ t : ℕ) : ℝ) =
        (a : ℝ) ^ m * (1 + 1 / (a : ℝ)) ^ t := by
      have hm_eq : m = (m - t) + t := (Nat.sub_add_cancel ht).symm
      push_cast
      calc (a : ℝ) ^ (m - t) * ((a : ℝ) + 1) ^ t
          = (a : ℝ) ^ (m - t) * ((a : ℝ) * (1 + 1 / (a : ℝ))) ^ t := by
            congr 2; field_simp
        _ = (a : ℝ) ^ ((m - t) + t) * (1 + 1 / (a : ℝ)) ^ t := by
            rw [mul_pow, pow_add]; ring
        _ = (a : ℝ) ^ m * (1 + 1 / (a : ℝ)) ^ t := by rw [← hm_eq]
    have hden : (turan22Prod a n x : ℝ) =
        (a : ℝ) ^ m * ((1 - 2 / (a : ℝ)) ^ c₁ * (1 + 1 / (a : ℝ)) ^ c₃) := by
      rw [turan22Prod_apply]
      have ha2 : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      push_cast
      rw [ha2]
      calc ((a : ℝ) - 2) ^ c₁ * (a : ℝ) ^ c₂ * ((a : ℝ) + 1) ^ c₃
          = ((a : ℝ) * (1 - 2 / (a : ℝ))) ^ c₁ * (a : ℝ) ^ c₂ *
              ((a : ℝ) * (1 + 1 / (a : ℝ))) ^ c₃ := by
            congr 3
            · field_simp
            · field_simp
        _ = (a : ℝ) ^ (c₁ + c₂ + c₃) *
              ((1 - 2 / (a : ℝ)) ^ c₁ * (1 + 1 / (a : ℝ)) ^ c₃) := by
            rw [mul_pow, mul_pow, pow_add, pow_add]; ring
        _ = (a : ℝ) ^ m * ((1 - 2 / (a : ℝ)) ^ c₁ * (1 + 1 / (a : ℝ)) ^ c₃) := by
            rw [hsplit]
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero m ha0)]
  have h1 : Tendsto (fun a : ℕ ↦ 1 + 1 / (a : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun a : ℕ ↦ 1 - 2 / (a : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simp only [add_zero, sub_zero] at h1 h2
  have hlim : Tendsto (fun a : ℕ ↦ (1 + 1 / (a : ℝ)) ^ t /
      ((1 - 2 / (a : ℝ)) ^ c₁ * (1 + 1 / (a : ℝ)) ^ c₃)) atTop (𝓝 1) := by
    have hpow := (h1.pow t).div ((h2.pow c₁).mul (h1.pow c₃)) (by norm_num)
    simpa [Pi.div_def] using hpow
  exact hlim.congr' hcast_eq.symm

/-- Asymptotic equivalence `ex_Π(n, 5, 10a + 4) / Π_{2,2}(a, n) → 1` as `a → ∞` for all
`n ≥ 7`. -/
theorem theorem_one_part_i_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    Tendsto (fun a : ℕ ↦ (prodExtremal n 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a n : ℝ))
      atTop (𝓝 1) := by
  have hn5 : 5 ≤ n := by omega
  have ht_amgm := tendsto_amgm_div_turan22Prod (n := n) (x := 0) hn5 (Nat.zero_le n)
  have ht_pos_at : ∀ a : ℕ, 2 ≤ a → 0 < turan22Prod a n 0 := fun a ha ↦ by
    rw [turan22Prod_apply, show (0 : ℕ).choose 2 = 0 by decide]
    simp only [pow_zero, one_mul, zero_mul, mul_one, Nat.sub_zero]
    exact pow_pos (by omega) _
  have hlo : ∀ᶠ a : ℕ in atTop,
      (1 : ℝ) ≤ (prodExtremal n 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with a ha
    have ht_ge : turan22Prod a n 0 ≤ turanMaxProd 2 2 a n := by
      rw [turanMaxProd_two_two_eq_sup]
      exact le_sup (mem_range.mpr (Nat.zero_lt_succ n))
    have hm_pos : (0 : ℝ) < (turanMaxProd 2 2 a n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (ht_pos_at a ha) ht_ge)
    refine (one_le_div hm_pos).mpr ?_
    exact_mod_cast turanMaxProd_two_two_le_prodExtremal_five hn5 ha
  have hhi : ∀ᶠ a : ℕ in atTop,
      (prodExtremal n 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a n : ℝ) ≤
        ((a ^ (n.choose 2 - (n * (n - 1)) / 5) *
          (a + 1) ^ ((n * (n - 1)) / 5) : ℕ) : ℝ) / (turan22Prod a n 0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with a ha
    have ht_ge : turan22Prod a n 0 ≤ turanMaxProd 2 2 a n := by
      rw [turanMaxProd_two_two_eq_sup]
      exact le_sup (mem_range.mpr (Nat.zero_lt_succ n))
    have hnum_le : prodExtremal n 5 (10 * a + 4) ≤
        a ^ (n.choose 2 - (n * (n - 1)) / 5) * (a + 1) ^ ((n * (n - 1)) / 5) :=
      prodExtremal_five_le_amgm hn5 (by omega)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hnum_le)
      (Nat.cast_pos.mpr (ht_pos_at a ha)) (by exact_mod_cast ht_ge)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_amgm hlo hhi

/-- For `n ≥ 8`, `ex_Π(n, 5, 10a + 4) / Π_{2,2}(a, n) → 1` as `a → ∞`. -/
theorem theorem_one_part_i {n : ℕ} (hn : 8 ≤ n) :
    Tendsto (fun a : ℕ ↦ (prodExtremal n 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a n : ℝ))
      atTop (𝓝 1) :=
  theorem_one_part_i_ge_seven (by omega)

/-! ### 3. Theorem 1(iii) (`n = 6`, `a ≥ 3`) and Failure of Conjecture 1 at `n = 6` -/

/-- Edge-weight function of the 6-vertex multigraph `H'` whose `(a + 1)`-edges form a 6-cycle
`0 - 1 - 2 - 3 - 4 - 5 - 0`, with all other pairs of weight `a` and non-pairs `0`. -/
def c6CycleWeight (a : ℕ) (e : Finset (Fin 6)) : ℕ :=
  if #e = 2 then
    if e = {0, 1} ∨ e = {1, 2} ∨ e = {2, 3} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 0} then
      a + 1
    else a
  else 0

/-- Definitional unfolding of `c6CycleWeight`. -/
lemma c6CycleWeight_def (a : ℕ) (e : Finset (Fin 6)) :
    c6CycleWeight a e =
      if #e = 2 then
        if e = {0, 1} ∨ e = {1, 2} ∨ e = {2, 3} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 0} then
          a + 1
        else a
      else 0 := by rfl

/-- Evaluation of `c6CycleWeight`. -/
@[simp] lemma c6CycleWeight_apply (a : ℕ) (e : Finset (Fin 6)) :
    c6CycleWeight a e =
      if #e = 2 then
        if e = {0, 1} ∨ e = {1, 2} ∨ e = {2, 3} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 0} then
          a + 1
        else a
      else 0 := by rfl

private def c6Excess (e : Finset (Fin 6)) : ℕ :=
  if e = {0, 1} ∨ e = {1, 2} ∨ e = {2, 3} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 0} then 1 else 0

private lemma c6Excess_cases (e : Finset (Fin 6)) : c6Excess e = 0 ∨ c6Excess e = 1 := by
  dsimp only [c6Excess]
  split_ifs <;> simp

private lemma c6CycleWeight_eq_add {a : ℕ} {e : Finset (Fin 6)} (he : #e = 2) :
    c6CycleWeight a e = a + c6Excess e := by
  rw [c6CycleWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
  dsimp only [c6Excess]
  split_ifs <;> omega

/-- The 6-cycle construction `c6CycleWeight a` is a `(6, 5, 10a + 4)`-multigraph. -/
theorem isSQMultigraph_c6CycleWeight (a : ℕ) :
    IsSQMultigraph 5 (10 * a + 4) (c6CycleWeight a) := by
  rw [isSQMultigraph_def]
  intro X hX
  have hsum_excess : ∑ e ∈ X.powersetCard 2, c6Excess e ≤ 4 := by
    have hforall : ∀ Y ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5,
        ∑ e ∈ Y.powersetCard 2, c6Excess e ≤ 4 := by decide
    exact hforall X (mem_powersetCard.mpr ⟨subset_univ _, hX⟩)
  have hcongr : ∑ e ∈ X.powersetCard 2, c6CycleWeight a e =
      ∑ e ∈ X.powersetCard 2, (a + c6Excess e) :=
    sum_congr rfl fun e he ↦ c6CycleWeight_eq_add (mem_powersetCard.mp he).2
  rw [hcongr, sum_add_distrib, sum_const, card_powersetCard, hX, smul_eq_mul,
    show (5 : ℕ).choose 2 = 10 by decide]
  omega

/-- The multiplicity product of `c6CycleWeight a` is `a ^ 9 * (a + 1) ^ 6`. -/
theorem uniformTotalProd_c6CycleWeight (a : ℕ) :
    uniformTotalProd 2 (c6CycleWeight a) = a ^ 9 * (a + 1) ^ 6 := by
  rw [uniformTotalProd_def]
  set P := (Finset.univ : Finset (Fin 6)).powersetCard 2
  set C := P.filter (fun e ↦ c6Excess e = 1)
  set N := P.filter (fun e ↦ c6Excess e = 0)
  have hdisj : Disjoint N C := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hunion : N ∪ C = P := by
    ext e
    simp only [mem_union, mem_filter, N, C]
    refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
    rcases c6Excess_cases e with h0 | h1
    · exact Or.inl ⟨he, h0⟩
    · exact Or.inr ⟨he, h1⟩
  have hN_card : #N = 9 := by decide
  have hC_card : #C = 6 := by decide
  have hN_wt : ∀ e ∈ N, c6CycleWeight a e = a := fun e he ↦ by
    have hmem := mem_filter.mp he
    rw [c6CycleWeight_eq_add (mem_powersetCard.mp hmem.1).2, hmem.2, add_zero]
  have hC_wt : ∀ e ∈ C, c6CycleWeight a e = a + 1 := fun e he ↦ by
    have hmem := mem_filter.mp he
    rw [c6CycleWeight_eq_add (mem_powersetCard.mp hmem.1).2, hmem.2]
  rw [← hunion, prod_union hdisj, prod_congr rfl hN_wt, prod_congr rfl hC_wt,
    prod_const, prod_const, hN_card, hC_card]

/-- For `a ≥ 3`, `ex_Π(6, 5, 10a + 4) = a ^ 9 * (a + 1) ^ 6 > Π_{2,2}(a, 6)` and `Π_{2,2}(a, 6)`
equals `(a + 1) ^ 5 * a ^ 10` for `a = 3, 4` and `(a - 2) * (a + 1) ^ 8 * a ^ 6` for `a ≥ 5`. -/
theorem theorem_one_part_iii {a : ℕ} (ha : 3 ≤ a) :
    prodExtremal 6 5 (10 * a + 4) = a ^ 9 * (a + 1) ^ 6 ∧
      turanMaxProd 2 2 a 6 < prodExtremal 6 5 (10 * a + 4) ∧
      turanMaxProd 2 2 a 6 =
        if a ≤ 4 then (a + 1) ^ 5 * a ^ 10 else (a - 2) * (a + 1) ^ 8 * a ^ 6 := by
  have hub : prodExtremal 6 5 (10 * a + 4) ≤ a ^ 9 * (a + 1) ^ 6 := by
    have h := prodExtremal_five_le_amgm (n := 6) (a := a) (by decide) (by omega)
    simpa [show (6 : ℕ).choose 2 = 15 by decide,
      show (6 * (6 - 1)) / 5 = 6 by decide] using h
  have hlb : a ^ 9 * (a + 1) ^ 6 ≤ prodExtremal 6 5 (10 * a + 4) := by
    rw [← uniformTotalProd_c6CycleWeight a]
    simpa only [Fintype.card_fin] using uniformTotalProd_le_prodExtremal
      (by decide : 2 ≤ 5) (by decide : 5 ≤ Fintype.card (Fin 6)) (isSQMultigraph_c6CycleWeight a)
  have hex : prodExtremal 6 5 (10 * a + 4) = a ^ 9 * (a + 1) ^ 6 := le_antisymm hub hlb
  have hpi : turanMaxProd 2 2 a 6 =
      if a ≤ 4 then (a + 1) ^ 5 * a ^ 10 else (a - 2) * (a + 1) ^ 8 * a ^ 6 := by
    by_cases ha4 : a ≤ 4
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha4 h)]; exact pi_two_two_six_three_four ha ha4
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha4)]; exact pi_two_two_six_ge_five (by omega)
  have hlt : turanMaxProd 2 2 a 6 < prodExtremal 6 5 (10 * a + 4) := by
    rw [hex, hpi]
    by_cases ha4 : a ≤ 4
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha4 h)]
      have h1 : (a + 1) ^ 5 * a ^ 10 = a ^ 9 * (a + 1) ^ 5 * a := by ring
      have h2 : a ^ 9 * (a + 1) ^ 6 = a ^ 9 * (a + 1) ^ 5 * (a + 1) := by ring
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self a)
        (Nat.mul_pos (pow_pos (by omega) 9) (pow_pos (by omega) 5))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha4)]
      have h1 : (a - 2) * (a + 1) ^ 8 * a ^ 6 =
          a ^ 6 * (a + 1) ^ 6 * ((a - 2) * (a + 1) ^ 2) := by ring
      have h2 : a ^ 9 * (a + 1) ^ 6 = a ^ 6 * (a + 1) ^ 6 * a ^ 3 := by ring
      rw [h1, h2]
      refine Nat.mul_lt_mul_of_pos_left ?_
        (Nat.mul_pos (pow_pos (by omega) 6) (pow_pos (by omega) 6))
      zify [show 2 ≤ a by omega]
      nlinarith
  exact ⟨hex, hlt, hpi⟩

/-- Failure of the Day-Falgas-Ravry-Treglown pointwise equality at `n = 6` for all `a ≥ 3`:
`Π_{2,2}(a, 6) < ex_Π(6, 5, Σ_{2,2}(a, 5))` and `ex_Π(6, 5, Σ_{2,2}(a, 5)) ≠ Π_{2,2}(a, 6)`. -/
theorem conj_pointwise_fails_at_six {a : ℕ} (ha : 3 ≤ a) :
    turanMaxProd 2 2 a 6 < prodExtremal 6 5 (turanMaxEdges 2 2 a 5) ∧
      prodExtremal 6 5 (turanMaxEdges 2 2 a 5) ≠ turanMaxProd 2 2 a 6 := by
  rw [sigma_two_two_five (by omega)]
  have h := (theorem_one_part_iii ha).2.1
  exact ⟨h, h.ne'⟩

/-! ### 4. Exact Extremal Value at `n = 5` (`a ≥ 3`) -/

/-- For `a ≥ 3`, `ex_Π(5, 5, 10a + 4) = Π_{2,2}(a, 5) = (a + 1) ^ 4 * a ^ 6`. -/
theorem theorem_one_part_iv {a : ℕ} (ha : 3 ≤ a) :
    prodExtremal 5 5 (10 * a + 4) = turanMaxProd 2 2 a 5 ∧
      turanMaxProd 2 2 a 5 = (a + 1) ^ 4 * a ^ 6 := by
  have hpi : turanMaxProd 2 2 a 5 = (a + 1) ^ 4 * a ^ 6 := pi_two_two_five ha
  have hlb : turanMaxProd 2 2 a 5 ≤ prodExtremal 5 5 (10 * a + 4) :=
    turanMaxProd_two_two_le_prodExtremal_five (by decide) (by omega)
  have hub : prodExtremal 5 5 (10 * a + 4) ≤ turanMaxProd 2 2 a 5 := by
    have h := prodExtremal_five_le_amgm (n := 5) (a := a) (by decide) (by omega)
    rw [hpi]
    simpa [show (5 : ℕ).choose 2 = 10 by decide,
      show (5 * (5 - 1)) / 5 = 4 by decide, mul_comm (a ^ 6) ((a + 1) ^ 4)] using h
  exact ⟨le_antisymm hub hlb, hpi⟩

/-! ### 5. Source Discrepancy Witnesses -/

/-- Counterexample witnessing the literal print discrepancy in the truncated integral AM-GM
product: for `a = 1`, `n = 2`, `t = 0`, `ω = ![0, 2]`, the prefix product `∏_{i < 0} ω i` is the
empty product `1 > 0`. -/
theorem erratum_lemma_one_literal_discrepancy :
    let ω : Fin 2 → ℕ := ![0, 2]
    ω 0 = 1 - 1 ∧
      0 ≤ 2 - 2 ∧
      (∑ i, ω i = 1 * 2 + 0) ∧
      ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val < 0), ω i >
        (1 - 1) * 1 ^ (2 - 0 - 2) * (1 + 1) ^ (0 + 1) := by
  decide

/-- Edge-weight function of the 7-vertex counterexample multigraph `G*`:
`w {0, 1} = a + 2`, `w {1, 2} = a + 1`, `w {3, 4} = w {4, 5} = w {5, 6} = w {6, 3} = a + 1`,
all other pairs have weight `a`, and non-pairs have weight `0`. -/
def counterexampleGStar (a : ℕ) (e : Finset (Fin 7)) : ℕ :=
  if #e = 2 then
    if e = {0, 1} then a + 2
    else if e = {1, 2} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 6} ∨ e = {6, 3} then a + 1
    else a
  else 0

/-- Definitional unfolding of `counterexampleGStar`. -/
lemma counterexampleGStar_def (a : ℕ) (e : Finset (Fin 7)) :
    counterexampleGStar a e =
      if #e = 2 then
        if e = {0, 1} then a + 2
        else if e = {1, 2} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 6} ∨ e = {6, 3} then a + 1
        else a
      else 0 := by rfl

/-- Evaluation of `counterexampleGStar`. -/
@[simp] lemma counterexampleGStar_apply (a : ℕ) (e : Finset (Fin 7)) :
    counterexampleGStar a e =
      if #e = 2 then
        if e = {0, 1} then a + 2
        else if e = {1, 2} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 6} ∨ e = {6, 3} then a + 1
        else a
      else 0 := by rfl

private def gStarExcess (e : Finset (Fin 7)) : ℕ :=
  if e = {0, 1} then 2
  else if e = {1, 2} ∨ e = {3, 4} ∨ e = {4, 5} ∨ e = {5, 6} ∨ e = {6, 3} then 1
  else 0

private lemma gStarExcess_cases (e : Finset (Fin 7)) :
    gStarExcess e = 0 ∨ gStarExcess e = 1 ∨ gStarExcess e = 2 := by
  dsimp only [gStarExcess]
  split_ifs <;> simp

private lemma counterexampleGStar_eq_add {a : ℕ} {e : Finset (Fin 7)} (he : #e = 2) :
    counterexampleGStar a e = a + gStarExcess e := by
  rw [counterexampleGStar_def, ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
  dsimp only [gStarExcess]
  split_ifs <;> omega

private lemma gStarExcess_le (e : Finset (Fin 7)) :
    gStarExcess e ≤
      (if e = {0, 1} then 2 else 0) +
      (if e = {1, 2} then 1 else 0) +
      (if e = {3, 4} then 1 else 0) +
      (if e = {4, 5} then 1 else 0) +
      (if e = {5, 6} then 1 else 0) +
      (if e = {6, 3} then 1 else 0) := by
  dsimp only [gStarExcess]
  by_cases h01 : e = {0, 1}
  · simp only [h01, ↓reduceIte]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01)]
    by_cases h12 : e = {1, 2}
    · simp only [h12, ↓reduceIte, true_or]; omega
    · by_cases h34 : e = {3, 4}
      · simp only [h34, ↓reduceIte, or_true, true_or]; omega
      · by_cases h45 : e = {4, 5}
        · simp only [h45, ↓reduceIte, or_true, true_or]; omega
        · by_cases h56 : e = {5, 6}
          · simp only [h56, ↓reduceIte, or_true, true_or]; omega
          · by_cases h63 : e = {6, 3}
            · simp only [h63, ↓reduceIte, or_true]; omega
            · simp [h12, h34, h45, h56, h63]

private lemma sum_ite_pair_eq {X : Finset (Fin 7)} {u v : Fin 7} (huv : u ≠ v) (k : ℕ) :
    ∑ e ∈ X.powersetCard 2, (if e = {u, v} then k else 0) =
      if u ∈ X ∧ v ∈ X then k else 0 := by
  rw [Finset.sum_ite_eq']
  have hiff : ({u, v} : Finset (Fin 7)) ∈ X.powersetCard 2 ↔ u ∈ X ∧ v ∈ X := by
    simp [mem_powersetCard, insert_subset_iff, card_pair huv]
  simp only [hiff]

private lemma gStar_bound_A {m0 m1 m2 e01 e12 : ℕ}
    (hm0 : m0 ≤ 1) (hm2 : m2 ≤ 1)
    (he01 : e01 ≤ m0 ∧ e01 ≤ m1) (he12 : e12 ≤ m1 ∧ e12 ≤ m2) :
    (m0 + m1 + m2 ≤ 1 → 2 * e01 + e12 = 0) ∧
      2 * e01 + e12 ≤ m0 + m1 + m2 ∧ 2 * e01 + e12 ≤ 3 :=
  ⟨fun _ ↦ by omega, by omega, by omega⟩

private lemma gStar_bound_B {m3 m4 m5 m6 e34 e45 e56 e63 : ℕ}
    (hm3 : m3 ≤ 1) (hm4 : m4 ≤ 1) (hm5 : m5 ≤ 1) (hm6 : m6 ≤ 1)
    (he34 : e34 ≤ m3 ∧ e34 ≤ m4) (he45 : e45 ≤ m4 ∧ e45 ≤ m5)
    (he56 : e56 ≤ m5 ∧ e56 ≤ m6) (he63 : e63 ≤ m6 ∧ e63 ≤ m3) :
    (m3 + m4 + m5 + m6 ≤ 1 → e34 + e45 + e56 + e63 = 0) ∧
      (m3 + m4 + m5 + m6 = 2 → e34 + e45 + e56 + e63 ≤ 1) ∧
      (m3 + m4 + m5 + m6 ≤ 3 → e34 + e45 + e56 + e63 ≤ 2) ∧
      e34 + e45 + e56 + e63 ≤ 4 := by
  refine ⟨fun _ ↦ by omega, fun h2 ↦ ?_, fun h3 ↦ ?_, by omega⟩
  · rcases (show e34 = 0 ∨ e34 = 1 by omega) with h | h
    · rcases (show e45 = 0 ∨ e45 = 1 by omega) with h' | h'
      · rcases (show e56 = 0 ∨ e56 = 1 by omega) with h'' | h'' <;> omega
      · omega
    · omega
  · have hzero : m3 = 0 ∨ m4 = 0 ∨ m5 = 0 ∨ m6 = 0 := by omega
    rcases hzero with h | h | h | h <;> omega

private lemma isSQMultigraph_counterexampleGStar (a : ℕ) :
    IsSQMultigraph 5 (10 * a + 4) (counterexampleGStar a) := by
  rw [isSQMultigraph_def]
  intro X hX
  have hsum_le : ∑ e ∈ X.powersetCard 2, gStarExcess e ≤
      (if (0 : Fin 7) ∈ X ∧ (1 : Fin 7) ∈ X then 2 else 0) +
      (if (1 : Fin 7) ∈ X ∧ (2 : Fin 7) ∈ X then 1 else 0) +
      (if (3 : Fin 7) ∈ X ∧ (4 : Fin 7) ∈ X then 1 else 0) +
      (if (4 : Fin 7) ∈ X ∧ (5 : Fin 7) ∈ X then 1 else 0) +
      (if (5 : Fin 7) ∈ X ∧ (6 : Fin 7) ∈ X then 1 else 0) +
      (if (6 : Fin 7) ∈ X ∧ (3 : Fin 7) ∈ X then 1 else 0) := by
    calc ∑ e ∈ X.powersetCard 2, gStarExcess e
        ≤ ∑ e ∈ X.powersetCard 2,
            ((if e = {0, 1} then 2 else 0) +
              (if e = {1, 2} then 1 else 0) +
              (if e = {3, 4} then 1 else 0) +
              (if e = {4, 5} then 1 else 0) +
              (if e = {5, 6} then 1 else 0) +
              (if e = {6, 3} then 1 else 0)) :=
          sum_le_sum fun e _ ↦ gStarExcess_le e
      _ = (if (0 : Fin 7) ∈ X ∧ (1 : Fin 7) ∈ X then 2 else 0) +
            (if (1 : Fin 7) ∈ X ∧ (2 : Fin 7) ∈ X then 1 else 0) +
            (if (3 : Fin 7) ∈ X ∧ (4 : Fin 7) ∈ X then 1 else 0) +
            (if (4 : Fin 7) ∈ X ∧ (5 : Fin 7) ∈ X then 1 else 0) +
            (if (5 : Fin 7) ∈ X ∧ (6 : Fin 7) ∈ X then 1 else 0) +
            (if (6 : Fin 7) ∈ X ∧ (3 : Fin 7) ∈ X then 1 else 0) := by
          simp only [sum_add_distrib,
            sum_ite_pair_eq (by decide : (0 : Fin 7) ≠ 1) 2,
            sum_ite_pair_eq (by decide : (1 : Fin 7) ≠ 2) 1,
            sum_ite_pair_eq (by decide : (3 : Fin 7) ≠ 4) 1,
            sum_ite_pair_eq (by decide : (4 : Fin 7) ≠ 5) 1,
            sum_ite_pair_eq (by decide : (5 : Fin 7) ≠ 6) 1,
            sum_ite_pair_eq (by decide : (6 : Fin 7) ≠ 3) 1]
  have hcard_sum :
      (if (0 : Fin 7) ∈ X then 1 else 0) + (if (1 : Fin 7) ∈ X then 1 else 0) +
      (if (2 : Fin 7) ∈ X then 1 else 0) + (if (3 : Fin 7) ∈ X then 1 else 0) +
      (if (4 : Fin 7) ∈ X then 1 else 0) + (if (5 : Fin 7) ∈ X then 1 else 0) +
      (if (6 : Fin 7) ∈ X then 1 else 0) = 5 := by
    have hsum : ∑ i : Fin 7, (if i ∈ X then 1 else 0) = 5 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter, hX]
    rw [Fin.sum_univ_seven] at hsum
    linarith
  let m0 := if (0 : Fin 7) ∈ X then 1 else 0
  let m1 := if (1 : Fin 7) ∈ X then 1 else 0
  let m2 := if (2 : Fin 7) ∈ X then 1 else 0
  let m3 := if (3 : Fin 7) ∈ X then 1 else 0
  let m4 := if (4 : Fin 7) ∈ X then 1 else 0
  let m5 := if (5 : Fin 7) ∈ X then 1 else 0
  let m6 := if (6 : Fin 7) ∈ X then 1 else 0
  let e01 := if (0 : Fin 7) ∈ X ∧ (1 : Fin 7) ∈ X then 1 else 0
  let e12 := if (1 : Fin 7) ∈ X ∧ (2 : Fin 7) ∈ X then 1 else 0
  let e34 := if (3 : Fin 7) ∈ X ∧ (4 : Fin 7) ∈ X then 1 else 0
  let e45 := if (4 : Fin 7) ∈ X ∧ (5 : Fin 7) ∈ X then 1 else 0
  let e56 := if (5 : Fin 7) ∈ X ∧ (6 : Fin 7) ∈ X then 1 else 0
  let e63 := if (6 : Fin 7) ∈ X ∧ (3 : Fin 7) ∈ X then 1 else 0
  have hm0 : m0 ≤ 1 := by dsimp [m0]; split_ifs <;> decide
  have hm1 : m1 ≤ 1 := by dsimp [m1]; split_ifs <;> decide
  have hm2 : m2 ≤ 1 := by dsimp [m2]; split_ifs <;> decide
  have hm3 : m3 ≤ 1 := by dsimp [m3]; split_ifs <;> decide
  have hm4 : m4 ≤ 1 := by dsimp [m4]; split_ifs <;> decide
  have hm5 : m5 ≤ 1 := by dsimp [m5]; split_ifs <;> decide
  have hm6 : m6 ≤ 1 := by dsimp [m6]; split_ifs <;> decide
  have he01 : e01 ≤ m0 ∧ e01 ≤ m1 := by
    by_cases h0 : (0 : Fin 7) ∈ X <;> by_cases h1 : (1 : Fin 7) ∈ X <;>
      simp [e01, m0, m1, h0, h1]
  have he12 : e12 ≤ m1 ∧ e12 ≤ m2 := by
    by_cases h1 : (1 : Fin 7) ∈ X <;> by_cases h2 : (2 : Fin 7) ∈ X <;>
      simp [e12, m1, m2, h1, h2]
  have he34 : e34 ≤ m3 ∧ e34 ≤ m4 := by
    by_cases h3 : (3 : Fin 7) ∈ X <;> by_cases h4 : (4 : Fin 7) ∈ X <;>
      simp [e34, m3, m4, h3, h4]
  have he45 : e45 ≤ m4 ∧ e45 ≤ m5 := by
    by_cases h4 : (4 : Fin 7) ∈ X <;> by_cases h5 : (5 : Fin 7) ∈ X <;>
      simp [e45, m4, m5, h4, h5]
  have he56 : e56 ≤ m5 ∧ e56 ≤ m6 := by
    by_cases h5 : (5 : Fin 7) ∈ X <;> by_cases h6 : (6 : Fin 7) ∈ X <;>
      simp [e56, m5, m6, h5, h6]
  have he63 : e63 ≤ m6 ∧ e63 ≤ m3 := by
    by_cases h6 : (6 : Fin 7) ∈ X <;> by_cases h3 : (3 : Fin 7) ∈ X <;>
      simp [e63, m6, m3, h6, h3]
  have h201 : (if (0 : Fin 7) ∈ X ∧ (1 : Fin 7) ∈ X then 2 else 0) = 2 * e01 := by
    dsimp [e01]; split_ifs <;> decide
  obtain ⟨hA1, hA2, hA3⟩ := gStar_bound_A hm0 hm2 he01 he12
  obtain ⟨hB1, hB2, hB3, hB4⟩ := gStar_bound_B hm3 hm4 hm5 hm6 he34 he45 he56 he63
  have hsum_m : (m0 + m1 + m2) + (m3 + m4 + m5 + m6) = 5 := by
    change m0 + m1 + m2 + m3 + m4 + m5 + m6 = 5 at hcard_sum
    linarith
  have hcomb : 2 * e01 + e12 + (e34 + e45 + e56 + e63) ≤ 4 := by
    rcases Nat.lt_trichotomy (m3 + m4 + m5 + m6) 2 with hlt2 | heq2 | hgt2
    · have := hB1 (by omega); omega
    · have := hB2 heq2; omega
    · rcases eq_or_lt_of_le (show 3 ≤ m3 + m4 + m5 + m6 by omega) with heq3 | hgt3
      · have := hB3 (by omega)
        have : 2 * e01 + e12 ≤ m0 + m1 + m2 := hA2
        omega
      · have := hA1 (by omega)
        omega
  have hsum_excess : ∑ e ∈ X.powersetCard 2, gStarExcess e ≤ 4 := by
    change ∑ e ∈ X.powersetCard 2, gStarExcess e ≤
      (if (0 : Fin 7) ∈ X ∧ (1 : Fin 7) ∈ X then 2 else 0) +
        e12 + e34 + e45 + e56 + e63 at hsum_le
    rw [h201] at hsum_le
    linarith
  have hcongr : ∑ e ∈ X.powersetCard 2, counterexampleGStar a e =
      ∑ e ∈ X.powersetCard 2, (a + gStarExcess e) :=
    sum_congr rfl fun e he ↦ counterexampleGStar_eq_add (mem_powersetCard.mp he).2
  rw [hcongr, sum_add_distrib, sum_const, card_powersetCard, hX, smul_eq_mul,
    show (5 : ℕ).choose 2 = 10 by decide]
  omega

private lemma uniformTotalProd_counterexampleGStar (a : ℕ) :
    uniformTotalProd 2 (counterexampleGStar a) = a ^ 15 * (a + 1) ^ 5 * (a + 2) := by
  rw [uniformTotalProd_def]
  set P := (Finset.univ : Finset (Fin 7)).powersetCard 2
  set E0 := P.filter (fun e ↦ gStarExcess e = 0)
  set E1 := P.filter (fun e ↦ gStarExcess e = 1)
  set E2 := P.filter (fun e ↦ gStarExcess e = 2)
  have h01 : Disjoint E0 E1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have h01_2 : Disjoint (E0 ∪ E1) E2 := Finset.disjoint_left.mpr fun e h01e h2e ↦ by
    rcases mem_union.mp h01e with h | h
    · exact absurd ((mem_filter.mp h).2.symm.trans (mem_filter.mp h2e).2) (by decide)
    · exact absurd ((mem_filter.mp h).2.symm.trans (mem_filter.mp h2e).2) (by decide)
  have hunion : E0 ∪ E1 ∪ E2 = P := by
    ext e
    simp only [mem_union, mem_filter, E0, E1, E2]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun he ↦ ?_⟩
    rcases gStarExcess_cases e with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨he, h0⟩)
    · exact Or.inl (Or.inr ⟨he, h1⟩)
    · exact Or.inr ⟨he, h2⟩
  have hE0_card : #E0 = 15 := by decide
  have hE1_card : #E1 = 5 := by decide
  have hE2_card : #E2 = 1 := by decide
  have hE0_wt : ∀ e ∈ E0, counterexampleGStar a e = a := fun e he ↦ by
    have hm := mem_filter.mp he
    rw [counterexampleGStar_eq_add (mem_powersetCard.mp hm.1).2, hm.2, add_zero]
  have hE1_wt : ∀ e ∈ E1, counterexampleGStar a e = a + 1 := fun e he ↦ by
    have hm := mem_filter.mp he
    rw [counterexampleGStar_eq_add (mem_powersetCard.mp hm.1).2, hm.2]
  have hE2_wt : ∀ e ∈ E2, counterexampleGStar a e = a + 2 := fun e he ↦ by
    have hm := mem_filter.mp he
    rw [counterexampleGStar_eq_add (mem_powersetCard.mp hm.1).2, hm.2]
  rw [← hunion, prod_union h01_2, prod_union h01,
    prod_congr rfl hE0_wt, prod_congr rfl hE1_wt, prod_congr rfl hE2_wt,
    prod_const, prod_const, prod_const, hE0_card, hE1_card, hE2_card, pow_one]

/-- For all `a ≥ 3`, `counterexampleGStar a` is a `(7, 5, 10a + 4)`-multigraph with every edge
weight at least `a`, `w {0, 1} = a + 2`, `w {1, 2} = a + 1`, `w {0, 2} = a`, all cross pairs
between `{3, 4, 5, 6}` and `{0, 1, 2}` of weight `a`, and `5 > 3` edges of weight `a + 1`,
whose product `a ^ 15 * (a + 1) ^ 5 * (a + 2)` strictly exceeds both
`a ^ 17 * (a + 1) ^ 3 * (a + 2)` and `a ^ 16 * (a + 1) ^ 4 * (a + 2)`. -/
theorem erratum_case_two_subcase_three {a : ℕ} (ha : 3 ≤ a) :
    IsSQMultigraph 5 (10 * a + 4) (counterexampleGStar a) ∧
      (∀ e : Finset (Fin 7), #e = 2 → a ≤ counterexampleGStar a e) ∧
      counterexampleGStar a {0, 1} = a + 2 ∧
      counterexampleGStar a {1, 2} = a + 1 ∧
      counterexampleGStar a {0, 2} = a ∧
      (∀ x ∈ ({3, 4, 5, 6} : Finset (Fin 7)),
        ∀ y ∈ ({0, 1, 2} : Finset (Fin 7)), counterexampleGStar a {x, y} = a) ∧
      (∀ e : Finset (Fin 7), #e = 2 → e ≠ {0, 1} → counterexampleGStar a e ≤ a + 1) ∧
      #(((Finset.univ : Finset (Fin 7)).powersetCard 2).filter
        (fun e ↦ counterexampleGStar a e = a + 1)) = 5 ∧
      3 < #(((Finset.univ : Finset (Fin 7)).powersetCard 2).filter
        (fun e ↦ counterexampleGStar a e = a + 1)) ∧
      a ^ 17 * (a + 1) ^ 3 * (a + 2) < uniformTotalProd 2 (counterexampleGStar a) ∧
      a ^ 16 * (a + 1) ^ 4 * (a + 2) < uniformTotalProd 2 (counterexampleGStar a) ∧
      uniformTotalProd 2 (counterexampleGStar a) = a ^ 15 * (a + 1) ^ 5 * (a + 2) := by
  have hsq := isSQMultigraph_counterexampleGStar a
  have hprod := uniformTotalProd_counterexampleGStar a
  have hge : ∀ e : Finset (Fin 7), #e = 2 → a ≤ counterexampleGStar a e := fun e he ↦ by
    rw [counterexampleGStar_eq_add he]; omega
  have h01 : counterexampleGStar a {0, 1} = a + 2 := by
    rw [counterexampleGStar_eq_add (by decide), show gStarExcess {0, 1} = 2 by decide]
  have h12 : counterexampleGStar a {1, 2} = a + 1 := by
    rw [counterexampleGStar_eq_add (by decide), show gStarExcess {1, 2} = 1 by decide]
  have h02 : counterexampleGStar a {0, 2} = a := by
    rw [counterexampleGStar_eq_add (by decide), show gStarExcess {0, 2} = 0 by decide, add_zero]
  have hcross : ∀ x ∈ ({3, 4, 5, 6} : Finset (Fin 7)),
      ∀ y ∈ ({0, 1, 2} : Finset (Fin 7)), counterexampleGStar a {x, y} = a := by
    have hdec : ∀ x ∈ ({3, 4, 5, 6} : Finset (Fin 7)),
        ∀ y ∈ ({0, 1, 2} : Finset (Fin 7)), x ≠ y ∧ gStarExcess {x, y} = 0 := by decide
    intro x hx y hy
    obtain ⟨hxy, hzero⟩ := hdec x hx y hy
    rw [counterexampleGStar_eq_add (card_pair hxy), hzero, add_zero]
  have hno_other_a2 : ∀ e : Finset (Fin 7), #e = 2 → e ≠ {0, 1} →
      counterexampleGStar a e ≤ a + 1 := by
    intro e he hne
    rw [counterexampleGStar_eq_add he]
    dsimp only [gStarExcess]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    split_ifs <;> omega
  have hfilt : ((Finset.univ : Finset (Fin 7)).powersetCard 2).filter
      (fun e ↦ counterexampleGStar a e = a + 1) =
      ((Finset.univ : Finset (Fin 7)).powersetCard 2).filter
        (fun e ↦ gStarExcess e = 1) := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor <;> rintro ⟨he, h⟩ <;> refine ⟨he, ?_⟩
    · rw [counterexampleGStar_eq_add he] at h; omega
    · rw [counterexampleGStar_eq_add he, h]
  have hcount : #(((Finset.univ : Finset (Fin 7)).powersetCard 2).filter
      (fun e ↦ counterexampleGStar a e = a + 1)) = 5 := by
    rw [hfilt]; decide
  have hlt17 : a ^ 17 * (a + 1) ^ 3 * (a + 2) < uniformTotalProd 2 (counterexampleGStar a) := by
    rw [hprod]
    have h1 : a ^ 17 * (a + 1) ^ 3 * (a + 2) =
        a ^ 15 * (a + 1) ^ 3 * (a + 2) * a ^ 2 := by ring
    have h2 : a ^ 15 * (a + 1) ^ 5 * (a + 2) =
        a ^ 15 * (a + 1) ^ 3 * (a + 2) * (a + 1) ^ 2 := by ring
    rw [h1, h2]
    refine Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by decide)) ?_
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 15) (pow_pos (by omega) 3)) (by omega)
  have hlt16 : a ^ 16 * (a + 1) ^ 4 * (a + 2) < uniformTotalProd 2 (counterexampleGStar a) := by
    rw [hprod]
    have h1 : a ^ 16 * (a + 1) ^ 4 * (a + 2) =
        a ^ 15 * (a + 1) ^ 4 * (a + 2) * a := by ring
    have h2 : a ^ 15 * (a + 1) ^ 5 * (a + 2) =
        a ^ 15 * (a + 1) ^ 4 * (a + 2) * (a + 1) := by ring
    rw [h1, h2]
    refine Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self a) ?_
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 15) (pow_pos (by omega) 4)) (by omega)
  exact ⟨hsq, hge, h01, h12, h02, hcross, hno_other_a2, hcount, by omega, hlt17, hlt16, hprod⟩

end

end Papers.arxiv_2301_10430
