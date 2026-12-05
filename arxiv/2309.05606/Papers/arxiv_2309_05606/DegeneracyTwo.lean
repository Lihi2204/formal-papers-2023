module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Wu, Jun Yan, "Distribution of colours
   in rainbow H-free colourings", arXiv:2309.05606, https://arxiv.org/abs/2309.05606v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05606.Defs
public import Papers.arxiv_2309_05606.StandardColoring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degeneracy 2 Upper Bound and the Gyarfás-Pálvölgyi-Patkós-Wales Theorem

Formalizes the upper bound on `g(H, k)` for finite graphs `H` of positive degeneracy `2` from
Zhuo Wu and Jun Yan, *"Distribution of colours in rainbow H-free colourings"*
(`arXiv:2309.05606v1`, Section 4), and the theorem of Gyárfás, Pálvölgyi, Patkós,
and Wales (`\cite{GPPW}`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_05606.degen2_threshold_upper`, `Papers.arxiv_2309_05606.degen2_finite`,
  `Papers.arxiv_2309_05606.degen2_isBigO`, `Papers.arxiv_2309_05606.gppw_theorem`.

## Source correspondence

- `main.tex`: `\cite{GPPW}` (`main.tex:53`), `\label{degen2}`
  upper bound (`main.tex:105`, `352-454`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05606

open Finset Function

/-! ### 1. Asymptotic Parameters -/

private abbrev beta : ℝ := 5000000
private noncomputable def nReal (k : ℕ) : ℝ :=
  beta * (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)
private noncomputable def targetN (k : ℕ) : ℕ := Nat.floor (nReal k)

private structure LargeParams (k : ℕ) where
  s : ℝ
  u : ℝ
  hs_pos : 0 < s
  hu_pos : 0 < u
  hs_pow : s ^ 8 = (k : ℝ)
  hu_pow : u ^ 4 = Real.log (k : ℝ)
  hs_lb : (10 ^ 4 : ℝ) ≤ s
  hu_lb : (10 : ℝ) ≤ u
  hu_s : u ^ 40 ≤ s

private lemma eventually_large_k_params :
    ∀ᶠ k : ℕ in Filter.atTop, Nonempty (LargeParams k) := by
  have hlog_ge : ∀ᶠ k : ℕ in Filter.atTop, (10 ^ 6 : ℝ) ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (10 ^ 6 : ℝ))
  have hk_ge : ∀ᶠ k : ℕ in Filter.atTop, (10 ^ 32 : ℝ) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 32 : ℝ))
  have hbound : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ ((1 : ℝ) / 80)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num)).bound zero_lt_one
  have hlog_rpow : ∀ᶠ k : ℕ in Filter.atTop, Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 80) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound, hk_ge, hlog_ge]
      with k hbk hk hlog
    rwa [one_mul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbk
  filter_upwards [hlog_ge, hk_ge, hlog_rpow] with k hlog hk hrpow
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog_pos : 0 < Real.log k := by linarith
  let s : ℝ := (k : ℝ) ^ ((1 : ℝ) / 8); let u : ℝ := (Real.log (k : ℝ)) ^ ((1 : ℝ) / 4)
  have hs_pow : s ^ 8 = (k : ℝ) := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
  have hu_pow : u ^ 4 = Real.log (k : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
  have hs_lb : (10 ^ 4 : ℝ) ≤ s := by
    by_contra hlt; push Not at hlt; have h8 : s ^ 8 < ((10 ^ 4 : ℝ)) ^ 8 := by gcongr
    linarith [show ((10 ^ 4 : ℝ)) ^ 8 = (10 ^ 32 : ℝ) by norm_num]
  have hu_lb : (10 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt; have h4 : u ^ 4 < (10 : ℝ) ^ 4 := by gcongr
    linarith [show (10 : ℝ) ^ 4 ≤ 10 ^ 6 by norm_num]
  have hu_s : u ^ 40 ≤ s := by
    have h10 : (Real.log (k : ℝ)) ^ 10 ≤ ((k : ℝ) ^ ((1 : ℝ) / 80)) ^ 10 := by gcongr
    have hk18 : ((k : ℝ) ^ ((1 : ℝ) / 80)) ^ 10 = s := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    linarith [show u ^ 40 = (Real.log (k : ℝ)) ^ 10 by rw [← hu_pow]; ring]
  exact ⟨⟨s, u, Real.rpow_pos_of_pos hk_pos _, Real.rpow_pos_of_pos hlog_pos _,
    hs_pow, hu_pow, hs_lb, hu_lb, hu_s⟩⟩

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self m))

namespace LargeParams

private lemma one_le_s {k : ℕ} (P : LargeParams k) : (1 : ℝ) ≤ P.s := by linarith [P.hs_lb]
private lemma one_le_u {k : ℕ} (P : LargeParams k) : (1 : ℝ) ≤ P.u := by linarith [P.hu_lb]
private lemma k_pos {k : ℕ} (P : LargeParams k) : 1 ≤ k := by
  exact_mod_cast (P.hs_pow ▸ one_le_pow₀ P.one_le_s : (1 : ℝ) ≤ (k : ℝ))
private lemma s_pow_le {k : ℕ} (P : LargeParams k) {a b : ℕ} (h : a ≤ b) : P.s ^ a ≤ P.s ^ b :=
  pow_le_pow_right₀ P.one_le_s h
private lemma s_pow_ge {k : ℕ} (P : LargeParams k) (m : ℕ) : ((10 ^ 4 : ℝ) ^ m) ≤ P.s ^ m :=
  pow_le_pow_left₀ (by norm_num) P.hs_lb m
private lemma u_pow_le_s {k : ℕ} (P : LargeParams k) {m : ℕ} (hm : m ≤ 40) : P.u ^ m ≤ P.s :=
  (pow_le_pow_right₀ P.one_le_u hm).trans P.hu_s
private lemma u_le_s {k : ℕ} (P : LargeParams k) : P.u ≤ P.s := by
  simpa using P.u_pow_le_s (m := 1) (by decide)
private lemma sqrt_beta_gt : (2000 : ℝ) < Real.sqrt beta := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt_beta_lt : Real.sqrt beta < 2500 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma s11_le_s12_div_u2 {k : ℕ} (P : LargeParams k) : P.s ^ 11 ≤ P.s ^ 12 / P.u ^ 2 := by
  rw [le_div_iff₀ (pow_pos P.hu_pos 2)]
  have := mul_le_mul_of_nonneg_left (P.u_pow_le_s (m := 2) (by decide))
    (pow_nonneg P.hs_pos.le 11)
  linarith only [this, show P.s ^ 11 * P.s = P.s ^ 12 by ring]
private lemma nReal_eq {k : ℕ} (P : LargeParams k) : nReal k = beta * P.s ^ 12 / P.u ^ 2 := by
  have hk_r : (k : ℝ) ^ ((3 : ℝ) / 2) = P.s ^ 12 := by
    rw [← P.hs_pow, ← Real.rpow_natCast, ← Real.rpow_mul P.hs_pos.le]; norm_num
  have hlog_r : (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) = P.u ^ 2 := by
    rw [← P.hu_pow, ← Real.rpow_natCast, ← Real.rpow_mul P.hu_pos.le]; norm_num
  rw [nReal, hk_r, hlog_r]
private lemma nReal_pos {k : ℕ} (P : LargeParams k) : 0 < beta * P.s ^ 12 / P.u ^ 2 :=
  div_pos (mul_pos (by norm_num) (pow_pos P.hs_pos 12)) (pow_pos P.hu_pos 2)
private lemma nReal_ge {k : ℕ} (P : LargeParams k) :
    (10 ^ 10 : ℝ) ≤ beta * P.s ^ 12 / P.u ^ 2 := by
  have hs := P.hs_pos; have hu := P.hu_pos; rw [le_div_iff₀ (pow_pos hu 2)]
  have h1 := mul_le_mul ((by norm_num : (10 ^ 10 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 3).trans
    ((P.s_pow_ge 3).trans (P.s_pow_le (by decide))))
    (P.u_pow_le_s (m := 2) (by decide)) (pow_nonneg hu.le 2) (pow_nonneg hs.le 11)
  linarith only [h1, pow_nonneg hs.le 12, show P.s ^ 11 * P.s = P.s ^ 12 by ring]
private lemma targetN_le {k : ℕ} (P : LargeParams k) :
    (targetN k : ℝ) ≤ beta * P.s ^ 12 / P.u ^ 2 :=
  P.nReal_eq ▸ Nat.floor_le (P.nReal_eq ▸ P.nReal_pos.le)
private lemma targetN_ge {k : ℕ} (P : LargeParams k) :
    (0.999 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (targetN k : ℝ) := by
  have hlt := Nat.sub_one_lt_floor (nReal k)
  rw [← targetN, P.nReal_eq] at hlt; linarith [P.nReal_ge]
private lemma two_mul_k_le_targetN {k : ℕ} (P : LargeParams k) : 2 * k ≤ targetN k := by
  suffices h : ((2 * k : ℕ) : ℝ) ≤ (targetN k : ℝ) by exact_mod_cast h
  have hs := P.hs_pos
  have h0 := mul_le_mul_of_nonneg_right ((by norm_num : (10 ^ 12 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 3).trans
    (P.s_pow_ge 3)) (pow_nonneg hs.le 8)
  have h2 := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 0.999 * beta * 10 ^ 12)
    (pow_nonneg hs.le 8)
  have h3 := mul_le_mul_of_nonneg_left P.s11_le_s12_div_u2 (by norm_num : (0 : ℝ) ≤ 0.999 * beta)
  push_cast; rw [← P.hs_pow]
  nlinarith only [h0, h2, h3, P.targetN_ge, show P.s ^ 3 * P.s ^ 8 = P.s ^ 11 by ring,
    show (0.999 : ℝ) * beta * (P.s ^ 12 / P.u ^ 2) = 0.999 * (beta * P.s ^ 12 / P.u ^ 2) by ring]
private lemma e_ge {k : ℕ} (P : LargeParams k) :
    (0.49 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ^ 2 ≤ ((targetN k).choose 2 : ℝ) := by
  have h1N : 1 ≤ targetN k := by have := P.two_mul_k_le_targetN; have := P.k_pos; omega
  have h2r : 2 * ((targetN k).choose 2 : ℝ) = (targetN k : ℝ) * ((targetN k : ℝ) - 1) := by
    have hc : 2 * ((targetN k).choose 2 : ℝ) = (targetN k : ℝ) * ((targetN k - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two (targetN k)
    rwa [Nat.cast_sub h1N, Nat.cast_one] at hc
  have hmul := mul_le_mul P.targetN_ge (by linarith [P.targetN_ge, P.nReal_ge] :
    (0.998 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (targetN k : ℝ) - 1)
    (mul_nonneg (by norm_num) P.nReal_pos.le) (Nat.cast_nonneg _)
  linarith [hmul, h2r, sq_nonneg (beta * P.s ^ 12 / P.u ^ 2)]
private lemma e_gt {k : ℕ} (P : LargeParams k) :
    beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4) < ((targetN k).choose 2 : ℝ) := by
  have hs := P.hs_pos; have hu := P.hu_pos; have he := P.e_ge
  rw [show (beta * P.s ^ 12 / P.u ^ 2) ^ 2 = beta ^ 2 * P.s ^ 24 / P.u ^ 4 by ring] at he
  linarith only [he, show 0 < beta ^ 2 * P.s ^ 24 / P.u ^ 4 by positivity, show
    beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4) = (1 / 3 : ℝ) * (beta ^ 2 * P.s ^ 24 / P.u ^ 4) by ring]
private lemma e_le {k : ℕ} (P : LargeParams k) :
    ((targetN k).choose 2 : ℝ) ≤ beta ^ 2 * P.s ^ 24 / (2 * P.u ^ 4) := by
  have h2r : 2 * ((targetN k).choose 2 : ℝ) ≤ (targetN k : ℝ) ^ 2 := by
    exact_mod_cast (by rw [two_mul_choose_two, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have hsq : (targetN k : ℝ) ^ 2 ≤ (beta * P.s ^ 12 / P.u ^ 2) ^ 2 := by
    have := P.targetN_le; gcongr
  linarith only [h2r, hsq,
    show (beta * P.s ^ 12 / P.u ^ 2) ^ 2 = beta ^ 2 * P.s ^ 24 / P.u ^ 4 by ring,
    show beta ^ 2 * P.s ^ 24 / (2 * P.u ^ 4) = (beta ^ 2 * P.s ^ 24 / P.u ^ 4) / 2 by ring]

end LargeParams

/-! ### 2. Stepwise Coloring and Binomial Helpers -/

private lemma choose_two_cast (m : ℕ) : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hc : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two m
    rw [Nat.cast_sub hm, Nat.cast_one] at hc; linarith
private lemma choose_two_ge_sq_div_three {m : ℕ} (hm : 3 ≤ m) :
    (m : ℝ) ^ 2 / 3 ≤ (m.choose 2 : ℝ) := by
  rw [choose_two_cast]; have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ (m : ℝ) - 3)]
private lemma choose_two_le_sq_div_two (m : ℕ) : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
  rw [choose_two_cast]; nlinarith only [Nat.cast_nonneg (α := ℝ) m]
private lemma not_disjoint_self_of_mem {n k : ℕ} {s : ColoringState n k} {B : Finset (Fin n)}
    (hB : B ∈ s.partition.parts) (hdisj : Disjoint B B) : False :=
  let ⟨_, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (s.partition.ne_empty hB)
  Finset.disjoint_left.mp hdisj hx hx
private lemma not_subset_of_disjoint_part {n k : ℕ} {s : ColoringState n k}
    {A B : Finset (Fin n)} (hB : B ∈ s.partition.parts) (hdisj : Disjoint A B) (hsub : B ⊆ A) :
    False :=
  let ⟨_, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (s.partition.ne_empty hB)
  Finset.disjoint_left.mp hdisj (hsub hx) hx
private lemma stepReachableOn_to_stepReachable {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k}
    (h : StepReachableOn S C M s s') : StepReachable s s' :=
  h.mono (Finset.subset_univ _) (Finset.subset_univ _) fun _ hm ↦ by cases hm
private lemma standardStep_parts_eq {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (h : StandardStep s s' A A₁ A₂ i) :
    s'.partition.parts = insert A₁ (insert A₂ (s.partition.parts.erase A)) := h.2.2.2.2.2.2.1
private lemma standardStep_rem_eq {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (h : StandardStep s s' A A₁ A₂ i) :
    s'.rem = Function.update s.rem i (s.rem i - A₁.card * A₂.card) := h.2.2.2.2.2.2.2.1
private lemma standardStep_mem_left {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (h : StandardStep s s' A A₁ A₂ i) :
    A₁ ∈ s'.partition.parts := by rw [standardStep_parts_eq h]; exact Finset.mem_insert_self _ _
private lemma standardStep_mem_right {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (h : StandardStep s s' A A₁ A₂ i) :
    A₂ ∈ s'.partition.parts := by
  rw [standardStep_parts_eq h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
private lemma standardStep_mem_of_ne {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ B : Finset (Fin n)} {i : Fin k} (h : StandardStep s s' A A₁ A₂ i)
    (hB : B ∈ s.partition.parts) (hne : B ≠ A) : B ∈ s'.partition.parts := by
  rw [standardStep_parts_eq h]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hB⟩))
private lemma stepReachableOn_rem_of_notMem {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k}
    (h : StepReachableOn S C M s s') {j : Fin k} (hj : j ∉ C) : s'.rem j = s.rem j := by
  induction h with
  | refl => rfl
  | tail _ hstep _ hiC _ ih =>
    rw [standardStep_rem_eq hstep, Function.update_of_ne (by rintro rfl; exact hj hiC), ih]
private lemma stepReachableOn_sum_rem_le {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k}
    (h : StepReachableOn S C M s s') : ∑ j : Fin k, s'.rem j ≤ ∑ j : Fin k, s.rem j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep _ _ _ ih =>
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) ih
    rw [standardStep_rem_eq hstep, Function.update_apply]
    split_ifs with hj <;> [subst hj; exact le_rfl]; omega

/-! ### 3. Initialization and Stage 1: Small Cushion Steps -/

private noncomputable def smallCushionSize {k : ℕ} (P : LargeParams k) : ℕ :=
  Nat.floor (beta * P.s ^ 4 / (30 * P.u ^ 2))
private lemma smallCushionSize_ge {k : ℕ} (P : LargeParams k) :
    (beta * P.s ^ 4 / (31 * P.u ^ 2) : ℝ) ≤ (smallCushionSize P : ℝ) - 1 := by
  have hs := P.hs_pos; have hu := P.hu_pos; let X : ℝ := beta * P.s ^ 4 / (30 * P.u ^ 2)
  have hX_ge : (10 ^ 6 : ℝ) ≤ X := by
    dsimp [X]; rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hu 2))]
    have h1 := mul_le_mul (by norm_num : (3 * 10 ^ 7 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 3)
      (P.u_pow_le_s (m := 2) (by decide)) (pow_nonneg hu.le 2) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right (P.s_pow_ge 3) hs.le
    linarith only [h1, h2, pow_nonneg hs.le 4,
      show (10 ^ 6 : ℝ) * (30 * P.u ^ 2) = (3 * 10 ^ 7) * P.u ^ 2 by ring,
      show P.s ^ 3 * P.s = P.s ^ 4 by ring]
  have hlt := Nat.sub_one_lt_floor X
  rw [smallCushionSize]; change beta * P.s ^ 4 / (31 * P.u ^ 2) ≤ (Nat.floor X : ℝ) - 1
  rw [show beta * P.s ^ 4 / (31 * P.u ^ 2) = (30 / 31 : ℝ) * X by dsimp [X]; ring]
  linarith only [hlt, hX_ge]
private lemma smallCushionSize_pos {k : ℕ} (P : LargeParams k) : 1 ≤ smallCushionSize P := by
  have hs := P.hs_pos; have hu := P.hu_pos
  have hpos : (0 : ℝ) < beta * P.s ^ 4 / (31 * P.u ^ 2) := by positivity
  exact_mod_cast (by linarith only [smallCushionSize_ge P, hpos] : (1 : ℝ) ≤ smallCushionSize P)
private lemma smallCushionSize_le {k : ℕ} (P : LargeParams k) :
    (smallCushionSize P : ℝ) ≤ beta * P.s ^ 4 / (30 * P.u ^ 2) := by
  have hs := P.hs_pos; have hu := P.hu_pos; exact Nat.floor_le (by positivity)

private structure Stage1Result {k : ℕ} (P : LargeParams k) (n : ℕ) (e : Fin k → ℕ) where
  s₁ : ColoringState n k
  partsR : Finset (Finset (Fin n))
  A₁ : Finset (Fin n)
  hreach : StepReachable (ColoringState.init n k e) s₁
  hpartsR_card : partsR.card = k
  hpartsR_mem : ∀ R ∈ partsR, R ∈ s₁.partition.parts ∧ R.card = smallCushionSize P
  hA₁_mem : A₁ ∈ s₁.partition.parts
  hdisj_RA : ∀ R ∈ partsR, Disjoint R A₁
  hcover : ∀ B ∈ s₁.partition.parts, B ∈ partsR ∨ B = A₁ ∨ B.card = 1
  hA₁_card_ge : (0.96 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A₁.card : ℝ)
  hA₁_card_le : A₁.card ≤ targetN k
  hrem_ge : (0.9 : ℝ) * ((targetN k).choose 2 : ℝ) ≤ ∑ j : Fin k, (s₁.rem j : ℝ)
  hrem_le : ∑ j : Fin k, s₁.rem j ≤ (targetN k).choose 2
  hR_cushion_ge : beta ^ 2 * P.s ^ 16 / (2000 * P.u ^ 4) ≤
    ∑ R ∈ partsR, (R.card.choose 2 : ℝ)
  hR_cushion_le : ∑ R ∈ partsR, (R.card.choose 2 : ℝ) ≤
    (0.001 : ℝ) * ((targetN k).choose 2 : ℝ)

private lemma init_and_stage1 {k : ℕ} (P : LargeParams k) {n : ℕ} (hn : targetN k ≤ n)
    {e : Fin k → ℕ} (he : IsNGoodSequence n k e) : Nonempty (Stage1Result P n e) := by
  have hs := P.hs_pos; have hu := P.hu_pos; have hk_pos : 1 ≤ k := P.k_pos
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈
      (ColoringState.init n k e).partition.parts := by
    rw [ColoringState.init_parts_of_pos (by have := P.two_mul_k_le_targetN; omega)]
    exact Finset.mem_singleton_self _
  have hsum_e : ∑ j : Fin k, e j = n.choose 2 := isNGoodSequence_iff.mp he
  obtain ⟨s₀, A₀, hreach₀_on, hA₀_mem, _, hA₀_card, hother₀⟩ :=
    exists_simpleSteps_reduce_to (ColoringState.init n k e) hk_pos
      (sum_card_parts_choose_two_eq (StepReachableOn.refl (ColoringState.init n k e)) hsum_e)
      huniv_mem P.two_mul_k_le_targetN (by simpa using hn)
  have hreach₀ := stepReachableOn_to_stepReachable hreach₀_on
  have hsum_rem₀ : ∑ j : Fin k, s₀.rem j = (targetN k).choose 2 := by
    rw [← sum_card_parts_choose_two_eq hreach₀ hsum_e,
      ← Finset.add_sum_erase s₀.partition.parts (fun B ↦ B.card.choose 2) hA₀_mem,
      Finset.sum_eq_zero fun B hB ↦ by
        rw [Finset.mem_erase] at hB; rw [hother₀ B hB.2 (Finset.subset_univ B) hB.1]; rfl,
      add_zero, hA₀_card]
  let r := smallCushionSize P; have hr_pos : 1 ≤ r := smallCushionSize_pos P
  have hk_eq : (k : ℝ) = P.s ^ 8 := P.hs_pow.symm
  have hkr_le : (k + 1) * r ≤ A₀.card := by
    rw [hA₀_card]; suffices h : (((k + 1) * r : ℕ) : ℝ) ≤ (targetN k : ℝ) by exact_mod_cast h
    have h1k : (k : ℝ) + 1 ≤ 2 * P.s ^ 8 := by
      have : (1 : ℝ) ≤ P.s ^ 8 := hk_eq ▸ (by exact_mod_cast hk_pos); linarith [hk_eq]
    have hmul := mul_le_mul h1k (smallCushionSize_le P) (Nat.cast_nonneg r) (by positivity)
    push_cast; linarith only [hmul, P.nReal_pos, P.targetN_ge, show (2 * P.s ^ 8) *
      (beta * P.s ^ 4 / (30 * P.u ^ 2)) = (1 / 15 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) by ring]
  have hrNk_lt : r * A₀.card * (k + (Finset.univ : Finset (Fin k)).card) <
      ∑ i ∈ Finset.univ, s₀.rem i := by
    rw [Finset.card_univ, Fintype.card_fin, hA₀_card, hsum_rem₀]
    suffices h : ((r * targetN k * (k + k) : ℕ) : ℝ) < ((targetN k).choose 2 : ℝ) by
      exact_mod_cast h
    have hmul : (r : ℝ) * (targetN k : ℝ) * (2 * P.s ^ 8) ≤
        (beta * P.s ^ 4 / (30 * P.u ^ 2)) * (beta * P.s ^ 12 / P.u ^ 2) * (2 * P.s ^ 8) := by
      gcongr; exacts [smallCushionSize_le P, P.targetN_le]
    push_cast; rw [hk_eq]
    linarith only [hmul, P.e_gt, show 0 < beta ^ 2 * P.s ^ 24 / P.u ^ 4 by positivity,
      show (r : ℝ) * (targetN k : ℝ) * (P.s ^ 8 + P.s ^ 8) =
        (r : ℝ) * (targetN k : ℝ) * (2 * P.s ^ 8) by ring,
      show (beta * P.s ^ 4 / (30 * P.u ^ 2)) * (beta * P.s ^ 12 / P.u ^ 2) * (2 * P.s ^ 8) =
        (1 / 15 : ℝ) * (beta ^ 2 * P.s ^ 24 / P.u ^ 4) by ring, show
      beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4) = (1 / 3 : ℝ) * (beta ^ 2 * P.s ^ 24 / P.u ^ 4) by ring]
  obtain ⟨s₁, partsR, A₁, hreach₁_on, hpartsR_card, hpartsR_sub, hA₁_mem, _, hA₁_card,
      hdisj_RA, hcover₁⟩ :=
    exists_consecutive_standardStepsOn s₀ hA₀_mem Finset.univ hk_pos hr_pos hkr_le hrNk_lt
  have hreach₁ := hreach₀.trans (stepReachableOn_to_stepReachable hreach₁_on)
  have hcover : ∀ B ∈ s₁.partition.parts, B ∈ partsR ∨ B = A₁ ∨ B.card = 1 := fun B hB ↦ by
    rcases hreach₁_on.mem_parts_or_subset hB with hB₀ | hBA₀
    · by_cases hBA : B = A₀
      · rcases hcover₁ B hB (hBA ▸ Subset.rfl) with h1 | h2 <;>
          [exact Or.inl h1; exact Or.inr (Or.inl h2)]
      · exact Or.inr (Or.inr (hother₀ B hB₀ (Finset.subset_univ B) hBA))
    · rcases hcover₁ B hB hBA₀ with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2)]
  have hA₁_card_ge : (0.96 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A₁.card : ℝ) := by
    have hkr_u := mul_le_mul_of_nonneg_left (smallCushionSize_le P) (pow_nonneg hs.le 8)
    rw [hA₁_card, Nat.cast_sub (by nlinarith only [hkr_le] : k * r ≤ A₀.card), hA₀_card]
    linarith only [hkr_u, P.targetN_ge,
      show ((k * r : ℕ) : ℝ) = P.s ^ 8 * (r : ℝ) by push_cast; rw [hk_eq],
      show P.s ^ 8 * (beta * P.s ^ 4 / (30 * P.u ^ 2)) =
        (1 / 30 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) by ring]
  have hrem_ge : (0.9 : ℝ) * ((targetN k).choose 2 : ℝ) ≤ ∑ j : Fin k, (s₁.rem j : ℝ) := by
    have hle_real : (A₁.card.choose 2 : ℝ) ≤ ∑ j : Fin k, (s₁.rem j : ℝ) := by
      exact_mod_cast (sum_card_parts_choose_two_eq hreach₁ hsum_e) ▸ Finset.single_le_sum
        (f := fun B : Finset (Fin n) ↦ B.card.choose 2) (fun _ _ ↦ Nat.zero_le _) hA₁_mem
    have hmul := mul_le_mul hA₁_card_ge (by linarith only [hA₁_card_ge, P.nReal_ge] :
      (0.955 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A₁.card : ℝ) - 1)
      (mul_nonneg (by norm_num) P.nReal_pos.le) (Nat.cast_nonneg _)
    rw [choose_two_cast] at hle_real
    linarith only [hle_real, hmul, sq_nonneg (beta * P.s ^ 12 / P.u ^ 2), P.e_le,
      show (beta * P.s ^ 12 / P.u ^ 2) ^ 2 = beta ^ 2 * P.s ^ 24 / P.u ^ 4 by ring,
      show beta ^ 2 * P.s ^ 24 / (2 * P.u ^ 4) = (beta ^ 2 * P.s ^ 24 / P.u ^ 4) / 2 by ring]
  have hR_sum_eq : ∑ R ∈ partsR, (R.card.choose 2 : ℝ) = (k : ℝ) * (r.choose 2 : ℝ) := by
    rw [Finset.sum_congr rfl fun R hR ↦ by rw [(hpartsR_sub R hR).2.2],
      Finset.sum_const, nsmul_eq_mul, hpartsR_card]
  have hR_cushion_ge : beta ^ 2 * P.s ^ 16 / (2000 * P.u ^ 4) ≤
      ∑ R ∈ partsR, (R.card.choose 2 : ℝ) := by
    rw [hR_sum_eq]; have hr1 := smallCushionSize_ge P
    have hr0 : (0 : ℝ) ≤ beta * P.s ^ 4 / (31 * P.u ^ 2) := by positivity
    have hsq := mul_le_mul (by linarith only [hr1] : beta * P.s ^ 4 / (31 * P.u ^ 2) ≤ r)
      hr1 hr0 (by linarith only [hr1, hr0])
    have hr_c2 : beta ^ 2 * P.s ^ 8 / (2000 * P.u ^ 4) ≤ (r.choose 2 : ℝ) := by
      rw [choose_two_cast]; linarith only [hsq, show 0 ≤ beta ^ 2 * P.s ^ 8 / P.u ^ 4 by
        positivity, show (beta * P.s ^ 4 / (31 * P.u ^ 2)) * (beta * P.s ^ 4 / (31 * P.u ^ 2)) =
        (1 / 961 : ℝ) * (beta ^ 2 * P.s ^ 8 / P.u ^ 4) by ring,
        show beta ^ 2 * P.s ^ 8 / (2000 * P.u ^ 4) =
          (1 / 2000 : ℝ) * (beta ^ 2 * P.s ^ 8 / P.u ^ 4) by ring]
    have hmul := mul_le_mul_of_nonneg_left hr_c2 (pow_nonneg hs.le 8)
    rwa [show P.s ^ 8 * (beta ^ 2 * P.s ^ 8 / (2000 * P.u ^ 4)) =
      beta ^ 2 * P.s ^ 16 / (2000 * P.u ^ 4) by ring, ← hk_eq] at hmul
  have hR_cushion_le : ∑ R ∈ partsR, (R.card.choose 2 : ℝ) ≤
      (0.001 : ℝ) * ((targetN k).choose 2 : ℝ) := by
    rw [hR_sum_eq, hk_eq]
    have hsq : (r : ℝ) ^ 2 ≤ (beta * P.s ^ 4 / (30 * P.u ^ 2)) ^ 2 := by
      have := smallCushionSize_le P; gcongr
    have hle1 : (r.choose 2 : ℝ) ≤ (beta * P.s ^ 4 / (30 * P.u ^ 2)) ^ 2 / 2 :=
      (choose_two_le_sq_div_two r).trans (by linarith only [hsq])
    have h1 := mul_le_mul_of_nonneg_left hle1 (pow_nonneg hs.le 8)
    have h2 := mul_le_mul_of_nonneg_left (by
      linarith only [(by norm_num : (10 ^ 32 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 8).trans (P.s_pow_ge 8)] :
      (1 / 1800 : ℝ) ≤ 0.001 * (P.s ^ 8 / 3)) (by positivity : 0 ≤ beta ^ 2 * P.s ^ 16 / P.u ^ 4)
    have h3 : (0.001 : ℝ) * (beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4)) ≤
        (0.001 : ℝ) * ((targetN k).choose 2 : ℝ) := by gcongr; exact P.e_gt.le
    linarith only [h1, h2, h3, show P.s ^ 8 * ((beta * P.s ^ 4 / (30 * P.u ^ 2)) ^ 2 / 2) =
      (beta ^ 2 * P.s ^ 16 / P.u ^ 4) * (1 / 1800 : ℝ) by ring, show
      (beta ^ 2 * P.s ^ 16 / P.u ^ 4) * (0.001 * (P.s ^ 8 / 3)) =
        (0.001 : ℝ) * (beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4)) by ring]
  exact ⟨⟨s₁, partsR, A₁, hreach₁, hpartsR_card,
    fun R hR ↦ ⟨(hpartsR_sub R hR).1, (hpartsR_sub R hR).2.2⟩,
    hA₁_mem, hdisj_RA, hcover, hA₁_card_ge, by rw [hA₁_card, hA₀_card]; exact Nat.sub_le _ _,
    hrem_ge, hsum_rem₀ ▸ stepReachableOn_sum_rem_le hreach₁_on, hR_cushion_ge, hR_cushion_le⟩⟩

/-! ### 4. Stage 2: Big Cushion Steps (Case 1) -/

private structure Stage2Result {k : ℕ} (P : LargeParams k) (n : ℕ) (e : Fin k → ℕ)
    (partsR : Finset (Finset (Fin n))) where
  s₂ : ColoringState n k
  partsC : Finset (Finset (Fin n))
  A_end : Finset (Fin n)
  hreach : StepReachable (ColoringState.init n k e) s₂
  hpartsR_mem : ∀ R ∈ partsR, R ∈ s₂.partition.parts ∧ R.card = smallCushionSize P
  hpartsC_mem : ∀ C ∈ partsC, C ∈ s₂.partition.parts ∧
    k * C.card ≤ ∑ R ∈ partsR, R.card.choose 2
  hdisj_RC : Disjoint partsR partsC
  hA_end_mem : A_end ∈ s₂.partition.parts
  hA_end_ge : 2 * k ≤ A_end.card
  hA_end_not_R : A_end ∉ partsR
  hA_end_not_C : A_end ∉ partsC
  hcover : ∀ B ∈ s₂.partition.parts, B ∈ partsR ∨ B ∈ partsC ∨ B = A_end ∨ B.card = 1
  hC_cushion : (k ^ 2 - k) / 2 ≤ ∑ C ∈ partsC, C.card.choose 2

private noncomputable def threshHigh {k : ℕ} (P : LargeParams k) : ℝ :=
  beta ^ 2 * P.s ^ 18 / P.u ^ 5
private noncomputable def largeRemColors {k : ℕ} (P : LargeParams k) {n : ℕ}
    (s₁ : ColoringState n k) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ threshHigh P ≤ (s₁.rem j : ℝ)
private lemma largeRemColors_card_le {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (S1 : Stage1Result P n e) :
    ((largeRemColors P S1.s₁).card : ℝ) ≤ (1 / 2 : ℝ) * P.s ^ 6 * P.u := by
  have hs := P.hs_pos; have hu := P.hu_pos; let J₁ := largeRemColors P S1.s₁
  have h1 : (J₁.card : ℝ) * threshHigh P ≤ ∑ j ∈ J₁, (S1.s₁.rem j : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := J₁) fun j hj ↦ (Finset.mem_filter.mp hj).2
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ (S1.s₁.rem j : ℝ))
    (Finset.subset_univ J₁) fun _ _ _ ↦ Nat.cast_nonneg _
  calc (J₁.card : ℝ)
      ≤ (beta ^ 2 * P.s ^ 24 / (2 * P.u ^ 4)) / (beta ^ 2 * P.s ^ 18 / P.u ^ 5) :=
        (le_div_iff₀ (by positivity)).mpr (h1.trans (h2.trans ((by exact_mod_cast S1.hrem_le :
          ∑ j : Fin k, (S1.s₁.rem j : ℝ) ≤ ((targetN k).choose 2 : ℝ)).trans P.e_le)))
    _ = (1 / 2 : ℝ) * P.s ^ 6 * P.u := by field_simp [hs.ne', hu.ne']
private lemma stage2_case1 {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (S1 : Stage1Result P n e)
    (hcase1 : (0.1 : ℝ) * ((targetN k).choose 2 : ℝ) ≤
      ∑ j ∈ largeRemColors P S1.s₁, (S1.s₁.rem j : ℝ)) :
    Nonempty (Stage2Result P n e S1.partsR) := by
  have hs := P.hs_pos; have hu := P.hu_pos; let J₁ := largeRemColors P S1.s₁
  let c : ℕ := Nat.floor (P.s ^ 6 / P.u ^ 3); let m_C : ℕ := Nat.ceil (P.s ^ 6 * P.u)
  have hX : (10 ^ 20 : ℝ) ≤ P.s ^ 6 / P.u ^ 3 := by
    rw [le_div_iff₀ (pow_pos hu 3)]
    have hm := mul_le_mul ((by norm_num : (10 ^ 20 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 5).trans (P.s_pow_ge 5))
      (P.u_pow_le_s (m := 3) (by decide)) (pow_nonneg hu.le 3) (pow_nonneg hs.le 5)
    linarith only [hm, show P.s ^ 5 * P.s = P.s ^ 6 by ring]
  have hc_lb : (0.5 : ℝ) * (P.s ^ 6 / P.u ^ 3) ≤ (c : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (P.s ^ 6 / P.u ^ 3)
    change P.s ^ 6 / P.u ^ 3 - 1 < (c : ℝ) at hlt; linarith only [hlt, hX]
  have hc_ge3 : 3 ≤ c := by exact_mod_cast (by linarith only [hc_lb, hX] : (3 : ℝ) ≤ c)
  have hc_pos : 1 ≤ c := by omega
  have hc_le : (c : ℝ) ≤ P.s ^ 6 / P.u ^ 3 := Nat.floor_le (by positivity)
  have h1_s6u : (1 : ℝ) ≤ P.s ^ 6 * P.u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ P.one_le_s) P.one_le_u
  have hm_ge : P.s ^ 6 * P.u ≤ (m_C : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m_C := by exact_mod_cast h1_s6u.trans hm_ge
  have hm_le : (m_C : ℝ) ≤ 2 * P.s ^ 6 * P.u := by
    have hlt := Nat.ceil_lt_add_one (by linarith only [h1_s6u] : 0 ≤ P.s ^ 6 * P.u)
    change (m_C : ℝ) < P.s ^ 6 * P.u + 1 at hlt; linarith only [hlt, h1_s6u]
  have hmc_le : (m_C + 1) * c ≤ S1.A₁.card := by
    suffices h : (((m_C + 1) * c : ℕ) : ℝ) ≤ (S1.A₁.card : ℝ) by exact_mod_cast h
    have hmul := mul_le_mul (by linarith only [hm_le, h1_s6u] : (m_C : ℝ) + 1 ≤ 3 * P.s ^ 6 * P.u)
      hc_le (Nat.cast_nonneg _) (by positivity)
    have h4' := mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 0.96 * beta)
      (by positivity : 0 ≤ P.s ^ 12 / P.u ^ 2)
    push_cast; linarith only [hmul, h4', S1.hA₁_card_ge, show (3 * P.s ^ 6 * P.u) *
      (P.s ^ 6 / P.u ^ 3) = 3 * (P.s ^ 12 / P.u ^ 2) by field_simp [hu.ne'],
      show (0.96 * beta) * (P.s ^ 12 / P.u ^ 2) = 0.96 * (beta * P.s ^ 12 / P.u ^ 2) by ring]
  have hsum_lt : c * S1.A₁.card * (m_C + J₁.card) < ∑ j ∈ J₁, S1.s₁.rem j := by
    suffices h : ((c * S1.A₁.card * (m_C + J₁.card) : ℕ) : ℝ) <
        ∑ j ∈ J₁, (S1.s₁.rem j : ℝ) by exact_mod_cast h
    have hA₁_le : (S1.A₁.card : ℝ) ≤ beta * P.s ^ 12 / P.u ^ 2 :=
      (by exact_mod_cast S1.hA₁_card_le : (S1.A₁.card : ℝ) ≤ (targetN k : ℝ)).trans P.targetN_le
    have hmul := mul_le_mul (mul_le_mul hc_le hA₁_le (Nat.cast_nonneg _) (by positivity))
      (by linarith only [hm_le, largeRemColors_card_le P S1] :
        (m_C : ℝ) + (J₁.card : ℝ) ≤ 2.5 * P.s ^ 6 * P.u) (by positivity) (by positivity)
    have hlt := mul_lt_mul_of_pos_right (by norm_num : (2.5 * beta : ℝ) < 0.1 * beta ^ 2 / 3)
      (by positivity : 0 < P.s ^ 24 / P.u ^ 4)
    push_cast; linarith only [hmul, hlt, P.e_gt, hcase1,
      show ((P.s ^ 6 / P.u ^ 3) * (beta * P.s ^ 12 / P.u ^ 2)) * (2.5 * P.s ^ 6 * P.u) =
        (2.5 * beta) * (P.s ^ 24 / P.u ^ 4) by field_simp [hu.ne'],
      show (0.1 * beta ^ 2 / 3) * (P.s ^ 24 / P.u ^ 4) =
        0.1 * (beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4)) by ring]
  obtain ⟨s₂, partsC, A_end, hreach₂_on, hpartsC_card, hpartsC_sub, hA_end_mem, hA_end_sub,
      hA_end_card, hdisj_CA, hcover₂⟩ :=
    exists_consecutive_standardStepsOn S1.s₁ S1.hA₁_mem J₁ hm_pos hc_pos hmc_le hsum_lt
  have hA_end_ge : 2 * k ≤ A_end.card := by
    suffices h : ((2 * k : ℕ) : ℝ) ≤ (A_end.card : ℝ) by exact_mod_cast h
    have hmc_upper : ((m_C * c : ℕ) : ℝ) ≤ 2 * (P.s ^ 12 / P.u ^ 2) := by
      push_cast; calc (m_C : ℝ) * (c : ℝ) ≤ (2 * P.s ^ 6 * P.u) * (P.s ^ 6 / P.u ^ 3) := by gcongr
        _ = 2 * (P.s ^ 12 / P.u ^ 2) := by field_simp [hu.ne']
    have h2X : 2 * P.s ^ 8 ≤ 2 * (P.s ^ 12 / P.u ^ 2) :=
      mul_le_mul_of_nonneg_left ((P.s_pow_le (by decide)).trans P.s11_le_s12_div_u2) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 0.96 * beta)
      (by positivity : 0 ≤ P.s ^ 12 / P.u ^ 2)
    rw [show ((2 * k : ℕ) : ℝ) = 2 * P.s ^ 8 by push_cast; rw [P.hs_pow],
      hA_end_card, Nat.cast_sub (by nlinarith only [hmc_le] : m_C * c ≤ S1.A₁.card)]
    linarith only [h2X, hmc_upper, h4, S1.hA₁_card_ge,
      show (0.96 * beta) * (P.s ^ 12 / P.u ^ 2) = 0.96 * (beta * P.s ^ 12 / P.u ^ 2) by ring]
  have hcover : ∀ B ∈ s₂.partition.parts,
      B ∈ S1.partsR ∨ B ∈ partsC ∨ B = A_end ∨ B.card = 1 := fun B hB ↦ by
    rcases hreach₂_on.mem_parts_and_disjoint_or_subset S1.hA₁_mem hB with ⟨hB₁, hdisj⟩ | hBA₁
    · rcases S1.hcover B hB₁ with hR | rfl | h1c <;>
        [exact Or.inl hR; exact (not_disjoint_self_of_mem hB₁ hdisj).elim;
         exact Or.inr (Or.inr (Or.inr h1c))]
    · rcases hcover₂ B hB hBA₁ with hC | rfl <;>
        [exact Or.inr (Or.inl hC); exact Or.inr (Or.inr (Or.inl rfl))]
  have hpartsC_mem : ∀ C ∈ partsC,
      C ∈ s₂.partition.parts ∧ k * C.card ≤ ∑ R ∈ S1.partsR, R.card.choose 2 := by
    intro C hC; refine ⟨(hpartsC_sub C hC).1, ?_⟩
    suffices h : ((k * C.card : ℕ) : ℝ) ≤ ∑ R ∈ S1.partsR, (R.card.choose 2 : ℝ) by
      exact_mod_cast h
    have hcmp : P.s ^ 14 / P.u ^ 3 ≤ beta ^ 2 * P.s ^ 16 / (2000 * P.u ^ 4) := by
      rw [div_le_div_iff₀ (pow_pos hu 3) (mul_pos (by norm_num) (pow_pos hu 4))]
      have hu2 : P.u ≤ P.s ^ 2 := P.u_le_s.trans (by nlinarith only [P.one_le_s])
      have hs2 := (by norm_num : (10 ^ 8 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 2).trans (P.s_pow_ge 2)
      have hm := mul_le_mul_of_nonneg_right (by nlinarith only [hu2, hs2] :
        2000 * P.u ≤ beta ^ 2 * P.s ^ 2) (by positivity : 0 ≤ P.s ^ 14 * P.u ^ 3)
      linarith only [hm, show P.s ^ 14 * (2000 * P.u ^ 4) =
        (2000 * P.u) * (P.s ^ 14 * P.u ^ 3) by ring,
        show (beta ^ 2 * P.s ^ 2) * (P.s ^ 14 * P.u ^ 3) = beta ^ 2 * P.s ^ 16 * P.u ^ 3 by ring]
    push_cast; rw [(hpartsC_sub C hC).2.2, ← P.hs_pow]
    exact ((mul_le_mul_of_nonneg_left hc_le (pow_nonneg hs.le 8)).trans_eq (by ring)).trans
      (hcmp.trans S1.hR_cushion_ge)
  have hC_cushion : (k ^ 2 - k) / 2 ≤ ∑ C ∈ partsC, C.card.choose 2 := by
    suffices h : (k : ℝ) ^ 2 ≤ ∑ C ∈ partsC, (C.card.choose 2 : ℝ) by
      exact ((Nat.div_le_self _ 2).trans (Nat.sub_le _ _)).trans (by exact_mod_cast h)
    have hsum_eq : ∑ C ∈ partsC, (C.card.choose 2 : ℝ) = (m_C : ℝ) * (c.choose 2 : ℝ) := by
      rw [Finset.sum_congr rfl fun C hC ↦ by rw [(hpartsC_sub C hC).2.2],
        Finset.sum_const, nsmul_eq_mul, hpartsC_card]
    have hc2_lb : P.s ^ 12 / (12 * P.u ^ 6) ≤ (c.choose 2 : ℝ) := by
      have hsq : (0.5 * (P.s ^ 6 / P.u ^ 3)) ^ 2 ≤ (c : ℝ) ^ 2 := by gcongr
      exact (by linarith only [hsq, show P.s ^ 12 / (12 * P.u ^ 6) =
        (0.5 * (P.s ^ 6 / P.u ^ 3)) ^ 2 / 3 by ring] :
        P.s ^ 12 / (12 * P.u ^ 6) ≤ (c : ℝ) ^ 2 / 3).trans (choose_two_ge_sq_div_three hc_ge3)
    have hu7 : 12 * P.u ^ 5 ≤ P.s :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [P.hu_lb] : 12 ≤ P.u ^ 2)
        (pow_nonneg hu.le 5)).trans ((by ring : P.u ^ 2 * P.u ^ 5 = P.u ^ 7).symm ▸
        P.u_pow_le_s (by decide))
    have h18 : P.s ^ 16 ≤ P.s ^ 18 / (12 * P.u ^ 5) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hu 5))]
      exact (mul_le_mul_of_nonneg_left hu7 (pow_nonneg hs.le 16)).trans
        ((by ring : P.s ^ 16 * P.s = P.s ^ 17).symm ▸ P.s_pow_le (by decide))
    rw [hsum_eq, ← P.hs_pow]
    calc (P.s ^ 8) ^ 2 = P.s ^ 16 := by ring
      _ ≤ (P.s ^ 6 * P.u) * (P.s ^ 12 / (12 * P.u ^ 6)) := by
          rw [show (P.s ^ 6 * P.u) * (P.s ^ 12 / (12 * P.u ^ 6)) =
            P.s ^ 18 / (12 * P.u ^ 5) by field_simp [hu.ne']]; exact h18
      _ ≤ (m_C : ℝ) * (c.choose 2 : ℝ) := by gcongr
  exact ⟨⟨s₂, partsC, A_end, S1.hreach.trans (stepReachableOn_to_stepReachable hreach₂_on),
    fun R hR ↦ ⟨hreach₂_on.mem_parts_of_disjoint (S1.hpartsR_mem R hR).1 (S1.hdisj_RA R hR),
      (S1.hpartsR_mem R hR).2⟩,
    hpartsC_mem, Finset.disjoint_left.mpr fun R hR hC ↦
      not_subset_of_disjoint_part (hpartsC_sub R hC).1
        (S1.hdisj_RA R hR).symm (hpartsC_sub R hC).2.1,
    hA_end_mem, hA_end_ge,
    fun h ↦ not_subset_of_disjoint_part hA_end_mem (S1.hdisj_RA _ h).symm hA_end_sub,
    fun hmem ↦ not_disjoint_self_of_mem hA_end_mem (hdisj_CA A_end hmem), hcover, hC_cushion⟩⟩

/-! ### 5. Stage 2: Big Cushion Steps (Case 2) -/

private noncomputable def threshLow {k : ℕ} (P : LargeParams k) : ℝ :=
  beta ^ 2 * P.s ^ 16 / (30 * P.u ^ 4)
private noncomputable def smallRemColors {k : ℕ} (P : LargeParams k) {n : ℕ}
    (s₁ : ColoringState n k) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ (s₁.rem j : ℝ) ≤ threshLow P
private noncomputable def midRemColors {k : ℕ} (P : LargeParams k) {n : ℕ}
    (s₁ : ColoringState n k) : Finset (Fin k) :=
  Finset.univ \ (largeRemColors P s₁ ∪ smallRemColors P s₁)
private noncomputable def greedyThresh {k : ℕ} (P : LargeParams k) : ℝ :=
  2 * Real.sqrt beta * P.s ^ 10 / P.u
private lemma midRemColors_sum_ge {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (S1 : Stage1Result P n e)
    (hcase2 : ∑ j ∈ largeRemColors P S1.s₁, (S1.s₁.rem j : ℝ) <
      (0.1 : ℝ) * ((targetN k).choose 2 : ℝ)) :
    (0.7 : ℝ) * ((targetN k).choose 2 : ℝ) ≤
      ∑ j ∈ midRemColors P S1.s₁, (S1.s₁.rem j : ℝ) := by
  have hs := P.hs_pos; have hu := P.hu_pos
  let J₁ := largeRemColors P S1.s₁; let J₂ := smallRemColors P S1.s₁
  have hJ₂_le : ∑ j ∈ J₂, (S1.s₁.rem j : ℝ) ≤ (0.1 : ℝ) * ((targetN k).choose 2 : ℝ) := by
    have hsum : ∑ j ∈ J₂, (S1.s₁.rem j : ℝ) ≤ (J₂.card : ℝ) * threshLow P := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := J₂) fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hcard : (J₂.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ J₂).trans_eq (Fintype.card_fin k)
    have h1 := hsum.trans (mul_le_mul_of_nonneg_right hcard (by rw [threshLow]; positivity))
    have h2 : (0.1 : ℝ) * (beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4)) ≤
        (0.1 : ℝ) * ((targetN k).choose 2 : ℝ) := by gcongr; exact P.e_gt.le
    rw [threshLow, ← P.hs_pow] at h1
    linarith only [h1, h2, show P.s ^ 8 * (beta ^ 2 * P.s ^ 16 / (30 * P.u ^ 4)) =
      0.1 * (beta ^ 2 * P.s ^ 24 / (3 * P.u ^ 4)) by ring]
  have hunion : ∑ j ∈ J₁ ∪ J₂, (S1.s₁.rem j : ℝ) ≤
      ∑ j ∈ J₁, (S1.s₁.rem j : ℝ) + ∑ j ∈ J₂, (S1.s₁.rem j : ℝ) := by
    have h := Finset.sum_union_inter (s₁ := J₁) (s₂ := J₂) (f := fun j ↦ (S1.s₁.rem j : ℝ))
    linarith only [h, show 0 ≤ ∑ j ∈ J₁ ∩ J₂, (S1.s₁.rem j : ℝ) from
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _]
  have hsdiff := Finset.sum_sdiff (Finset.subset_univ (J₁ ∪ J₂)) (f := fun j ↦ (S1.s₁.rem j : ℝ))
  change ∑ j ∈ midRemColors P S1.s₁, (S1.s₁.rem j : ℝ) + ∑ j ∈ J₁ ∪ J₂, (S1.s₁.rem j : ℝ) =
    ∑ j : Fin k, (S1.s₁.rem j : ℝ) at hsdiff
  linarith only [hsdiff, hunion, hcase2, hJ₂_le, S1.hrem_ge]
private lemma burn_off_lb {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (hsum_e : ∑ j : Fin k, e j = n.choose 2) (S1 : Stage1Result P n e)
    (hJ₃_ge : (0.7 : ℝ) * ((targetN k).choose 2 : ℝ) ≤
      ∑ j ∈ midRemColors P S1.s₁, (S1.s₁.rem j : ℝ))
    {s : ColoringState n k} {A : Finset (Fin n)}
    (hreach_on : StepReachableOn S1.A₁
      (largeRemColors P S1.s₁ ∪ smallRemColors P S1.s₁) (some 1) S1.s₁ s)
    (hA_mem : A ∈ s.partition.parts) (hA_sub : A ⊆ S1.A₁)
    (hother : ∀ B ∈ s.partition.parts, B ⊆ S1.A₁ → B ≠ A → B.card = 1) :
    (4 / 5 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A.card : ℝ) ∧ 2 ≤ A.card := by
  have hrel := sum_card_parts_choose_two_eq
    (S1.hreach.trans (stepReachableOn_to_stepReachable hreach_on)) hsum_e
  have hsub_u : S1.partsR ∪ {A} ⊆ s.partition.parts := fun B hB ↦ by
    rcases Finset.mem_union.mp hB with hR | hA
    · exact hreach_on.mem_parts_of_disjoint (S1.hpartsR_mem B hR).1 (S1.hdisj_RA B hR)
    · rw [Finset.mem_singleton.mp hA]; exact hA_mem
  have hsum_parts : ∑ B ∈ s.partition.parts, (B.card.choose 2 : ℝ) =
      (A.card.choose 2 : ℝ) + ∑ R ∈ S1.partsR, (R.card.choose 2 : ℝ) := by
    have hsum_nat : ∑ B ∈ s.partition.parts, B.card.choose 2 =
        ∑ B ∈ S1.partsR ∪ {A}, B.card.choose 2 := by
      refine (Finset.sum_subset hsub_u fun B hB hnot ↦ ?_).symm
      rcases hreach_on.mem_parts_and_disjoint_or_subset S1.hA₁_mem hB with ⟨hB₁, hdisj⟩ | hBA₁
      · rcases S1.hcover B hB₁ with hR | rfl | h1c
        · exact (hnot (Finset.mem_union_left _ hR)).elim
        · exact (not_disjoint_self_of_mem hB₁ hdisj).elim
        · simp [h1c]
      · by_cases hBA : B = A
        · exact (hnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr hBA))).elim
        · simp [hother B hB hBA₁ hBA]
    rw [(by exact_mod_cast hsum_nat : ∑ B ∈ s.partition.parts, (B.card.choose 2 : ℝ) =
      ∑ B ∈ S1.partsR ∪ {A}, (B.card.choose 2 : ℝ)),
      Finset.sum_union (Finset.disjoint_singleton_right.mpr
        fun h ↦ not_subset_of_disjoint_part hA_mem (S1.hdisj_RA A h).symm hA_sub),
      Finset.sum_singleton, add_comm]
  have hJ₃_rem : ∑ j ∈ midRemColors P S1.s₁, (S1.s₁.rem j : ℝ) ≤ ∑ j : Fin k, (s.rem j : ℝ) := by
    have hcongr : ∑ j ∈ midRemColors P S1.s₁, (S1.s₁.rem j : ℝ) =
        ∑ j ∈ midRemColors P S1.s₁, (s.rem j : ℝ) := Finset.sum_congr rfl fun j hj ↦
      by rw [stepReachableOn_rem_of_notMem hreach_on (Finset.mem_sdiff.mp hj).2]
    exact hcongr ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Nat.cast_nonneg _
  have hc2_ge : (0.66 : ℝ) * ((targetN k).choose 2 : ℝ) ≤ (A.card.choose 2 : ℝ) :=
    by linarith only [hsum_parts, (by exact_mod_cast hrel : ∑ B ∈ s.partition.parts,
      (B.card.choose 2 : ℝ) = ∑ j : Fin k, (s.rem j : ℝ)), hJ₃_rem, hJ₃_ge, S1.hR_cushion_le]
  have hsq : (4 / 5 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A.card : ℝ) := by
    have hA_sq : (0.32 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ^ 2 ≤ (A.card : ℝ) ^ 2 / 2 :=
      by linarith only [hc2_ge, P.e_ge, choose_two_le_sq_div_two A.card]
    by_contra hlt; push Not at hlt
    nlinarith only [hA_sq, pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)]
  exact ⟨hsq, by exact_mod_cast (by linarith only [hsq, P.nReal_ge] : (2 : ℝ) ≤ (A.card : ℝ))⟩
private lemma burn_off_simpleSteps {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (hsum_e : ∑ j : Fin k, e j = n.choose 2) (S1 : Stage1Result P n e)
    (hJ₃_ge : (0.7 : ℝ) * ((targetN k).choose 2 : ℝ) ≤
      ∑ j ∈ midRemColors P S1.s₁, (S1.s₁.rem j : ℝ)) :
    ∃ (s_N : ColoringState n k) (A_rem₀ : Finset (Fin n)),
      StepReachableOn S1.A₁
        (largeRemColors P S1.s₁ ∪ smallRemColors P S1.s₁) (some 1) S1.s₁ s_N ∧
      A_rem₀ ∈ s_N.partition.parts ∧ A_rem₀ ⊆ S1.A₁ ∧
      (∀ B ∈ s_N.partition.parts, B ⊆ S1.A₁ → B ≠ A_rem₀ → B.card = 1) ∧
      (∀ j ∈ largeRemColors P S1.s₁ ∪ smallRemColors P S1.s₁, s_N.rem j < targetN k) ∧
      (4 / 5 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A_rem₀.card : ℝ) ∧
      A_rem₀.card ≤ targetN k := by
  let J₁₂ := largeRemColors P S1.s₁ ∪ smallRemColors P S1.s₁
  let Inv (s : ColoringState n k) (A : Finset (Fin n)) : Prop :=
    StepReachableOn S1.A₁ J₁₂ (some 1) S1.s₁ s ∧ A ∈ s.partition.parts ∧ A ⊆ S1.A₁ ∧
    (∀ B ∈ s.partition.parts, B ⊆ S1.A₁ → B ≠ A → B.card = 1)
  suffices hmain : ∀ M s A, ∑ j ∈ J₁₂, s.rem j = M → Inv s A →
      ∃ s_N A_rem₀, Inv s_N A_rem₀ ∧ (∀ j ∈ J₁₂, s_N.rem j < targetN k) ∧
        (4 / 5 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) ≤ (A_rem₀.card : ℝ) ∧ A_rem₀.card ≤ targetN k by
    obtain ⟨s_N, A_rem₀, ⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hmain _ S1.s₁ S1.A₁ rfl
      ⟨StepReachableOn.refl _, S1.hA₁_mem, Subset.rfl, fun B hB hBA hBne ↦ by
        rcases S1.hcover B hB with hR | rfl | h1c
        · exact (not_subset_of_disjoint_part hB (S1.hdisj_RA B hR).symm hBA).elim
        · exact (hBne rfl).elim
        · exact h1c⟩
    exact ⟨s_N, A_rem₀, h1, h2, h3, h4, h5, h6, h7⟩
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro s A hM ⟨hreach_on, hA_mem, hA_sub, hother⟩
    obtain ⟨hA_lb, hA2⟩ := burn_off_lb P hsum_e S1 hJ₃_ge hreach_on hA_mem hA_sub hother
    have hA_le_N : A.card ≤ targetN k := (Finset.card_le_card hA_sub).trans S1.hA₁_card_le
    by_cases hex : ∃ j ∈ J₁₂, A.card - 1 ≤ s.rem j
    · obtain ⟨j, hj_mem, hj_rem⟩ := hex
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have herase_card : (A.erase v).card = A.card - 1 := Finset.card_erase_of_mem hv
      have hhalf : ({v} : Finset (Fin n)).card ≤ A.card / 2 := by
        simp only [Finset.card_singleton]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      obtain ⟨s', hstep⟩ := StandardStep.exists_next s A {v} (A.erase v) j hA_mem
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v A))
        (Finset.insert_erase hv) (by simp) hhalf
        (by rw [Finset.card_singleton, one_mul, herase_card]; exact hj_rem)
      have hother' : ∀ B ∈ s'.partition.parts, B ⊆ S1.A₁ → B ≠ A.erase v → B.card = 1 := by
        intro B hB hBA hBne; rw [standardStep_parts_eq hstep] at hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · simp
        · rcases Finset.mem_insert.mp hB with rfl | hB
          · exact (hBne rfl).elim
          · exact hother B (Finset.mem_erase.mp hB).2 hBA (Finset.mem_erase.mp hB).1
      have hM_lt : ∑ j' ∈ J₁₂, s'.rem j' < M := by
        rw [← hM, standardStep_rem_eq hstep, Finset.sum_update_of_mem hj_mem,
          Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase J₁₂ s.rem hj_mem,
          Finset.card_singleton, one_mul, herase_card]; omega
      exact ih _ hM_lt s' (A.erase v) rfl ⟨hreach_on.trans
        (StepReachableOn.single hstep hA_sub hj_mem fun m hm ↦ by cases hm; simp),
        standardStep_mem_right hstep, (Finset.erase_subset v A).trans hA_sub, hother'⟩
    · push Not at hex; exact ⟨s, A, ⟨hreach_on, hA_mem, hA_sub, hother⟩,
        fun j hj ↦ by have := hex j hj; omega, hA_lb, hA_le_N⟩
private lemma greedyThresh_ge_10_6 {k : ℕ} (P : LargeParams k) :
    (10 ^ 6 : ℝ) ≤ greedyThresh P := by
  have hs := P.hs_pos; have hu := P.hu_pos; rw [greedyThresh, le_div_iff₀ hu]
  have h1 := mul_le_mul ((by norm_num : (10 ^ 6 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 3).trans
    ((P.s_pow_ge 3).trans (P.s_pow_le (by decide)))) P.u_le_s hu.le (pow_nonneg hs.le 9)
  have h2 := mul_le_mul_of_nonneg_right
    (by linarith [LargeParams.sqrt_beta_gt] : (1 : ℝ) ≤ 2 * Real.sqrt beta) (pow_nonneg hs.le 10)
  linarith only [h1, h2, show P.s ^ 9 * P.s = P.s ^ 10 by ring]
private lemma two_mul_targetN_lt_threshLow {k : ℕ} (P : LargeParams k) :
    2 * (targetN k : ℝ) < threshLow P := by
  have hs := P.hs_pos; have hu := P.hu_pos; rw [threshLow]
  have h1 : 2 * (targetN k : ℝ) ≤ (2 * beta * P.s ^ 12) / P.u ^ 2 := by
    have := P.targetN_le; linarith only [this,
      show (2 * beta * P.s ^ 12) / P.u ^ 2 = 2 * (beta * P.s ^ 12 / P.u ^ 2) by ring]
  have hu2 : P.u ^ 2 ≤ P.s := P.u_pow_le_s (m := 2) (by decide)
  have hs14 : P.s ≤ P.s ^ 4 := by simpa using P.s_pow_le (a := 1) (b := 4) (by decide)
  have hmul : (2 * beta * P.s ^ 12) / P.u ^ 2 < beta ^ 2 * P.s ^ 16 / (30 * P.u ^ 4) := by
    rw [div_lt_div_iff₀ (pow_pos hu 2) (mul_pos (by norm_num) (pow_pos hu 4))]
    have hlt := mul_lt_mul_of_pos_right (by nlinarith only [hu2, hs14, P.hs_lb] :
      60 * P.u ^ 2 < beta * P.s ^ 4) (by positivity : 0 < beta * P.s ^ 12 * P.u ^ 2)
    linarith only [hlt, show (2 * beta * P.s ^ 12) * (30 * P.u ^ 4) =
      (60 * P.u ^ 2) * (beta * P.s ^ 12 * P.u ^ 2) by ring,
      show (beta * P.s ^ 4) * (beta * P.s ^ 12 * P.u ^ 2) = beta ^ 2 * P.s ^ 16 * P.u ^ 2 by ring]
  exact h1.trans_lt hmul
private lemma greedy_split_quarter {k : ℕ} (P : LargeParams k) {x remCol : ℕ}
    (hT : greedyThresh P ≤ (x : ℝ)) (hrem_ub : (remCol : ℝ) < threshHigh P)
    {c : ℕ} (hc_lt : c < x / 2) (hc_prod : c * (x - c) ≤ remCol) : c ≤ x / 4 := by
  have hs := P.hs_pos; have hu := P.hu_pos; by_contra hlt; push Not at hlt
  have hc_real : (x : ℝ) / 4 < (c : ℝ) := by
    have h4 : (x : ℝ) < 4 * (c : ℝ) := by exact_mod_cast (by omega : x < 4 * c)
    linarith only [h4]
  have hxc_real : (x : ℝ) / 2 < ((x - c : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have h2c : 2 * (c : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 2 * c < x)
    linarith only [h2c]
  have hprod_gt : (x : ℝ) ^ 2 / 8 < ((c * (x - c) : ℕ) : ℝ) := by
    push_cast; nlinarith only [hc_real, hxc_real, show (0 : ℝ) ≤ x from Nat.cast_nonneg x]
  have hT2 : (greedyThresh P) ^ 2 / 8 = beta * P.s ^ 20 / (2 * P.u ^ 2) := by
    rw [greedyThresh, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hx2 : (greedyThresh P) ^ 2 / 8 ≤ (x : ℝ) ^ 2 / 8 := by
    have hT0 : 0 ≤ greedyThresh P := by rw [greedyThresh]; positivity
    gcongr
  have hcmp : threshHigh P < beta * P.s ^ 20 / (2 * P.u ^ 2) := by
    rw [threshHigh, div_lt_div_iff₀ (pow_pos hu 5) (mul_pos (by norm_num) (pow_pos hu 2))]
    have hs2 := (by norm_num : (10 ^ 8 : ℝ) ≤ (10 ^ 4 : ℝ) ^ 2).trans (P.s_pow_ge 2)
    have hu3 : (10 ^ 3 : ℝ) ≤ P.u ^ 3 :=
      (by norm_num : (10 ^ 3 : ℝ) = (10 : ℝ) ^ 3).symm ▸ pow_le_pow_left₀ (by norm_num) P.hu_lb 3
    have hlt := mul_lt_mul_of_pos_right (by nlinarith only [hs2, hu3] :
      2 * beta < P.s ^ 2 * P.u ^ 3) (by positivity : 0 < beta * P.s ^ 18 * P.u ^ 2)
    linarith only [hlt, show beta ^ 2 * P.s ^ 18 * (2 * P.u ^ 2) =
      (2 * beta) * (beta * P.s ^ 18 * P.u ^ 2) by ring,
      show (P.s ^ 2 * P.u ^ 3) * (beta * P.s ^ 18 * P.u ^ 2) = beta * P.s ^ 20 * P.u ^ 5 by ring]
  have hrem_real : ((c * (x - c) : ℕ) : ℝ) ≤ (remCol : ℝ) := by exact_mod_cast hc_prod
  linarith only [hprod_gt, hT2, hx2, hcmp, hrem_real, hrem_ub]

private lemma greedy_single_step {k : ℕ} (P : LargeParams k) {n : ℕ}
    (s : ColoringState n k) {A : Finset (Fin n)} (hA_mem : A ∈ s.partition.parts)
    (hA_le_N : A.card ≤ targetN k) (hT : greedyThresh P ≤ (A.card : ℝ))
    (col : Fin k) (hrem_lb : threshLow P < (s.rem col : ℝ))
    (hrem_ub : (s.rem col : ℝ) < threshHigh P) :
    ∃ (s' : ColoringState n k) (C A' : Finset (Fin n)),
      StandardStep s s' A C A' col ∧ Disjoint C A' ∧ C ∪ A' = A ∧ A' = A \ C ∧
      3 ≤ C.card ∧ (C.card : ℝ) ≤ beta * Real.sqrt beta * (k : ℝ) / P.u ^ 4 ∧
      s'.rem col < A'.card ∧ Real.sqrt beta * P.s ^ 10 / P.u ≤ (A'.card : ℝ) ∧
      (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) *
        (Real.log (A.card : ℝ) - Real.log (A'.card : ℝ)) ≤ (C.card.choose 2 : ℝ) := by
  have hs := P.hs_pos; have hu := P.hu_pos; let x := A.card
  have hsqrt_pos : 0 < Real.sqrt beta := Real.sqrt_pos.mpr (by norm_num)
  have hx_ge : 10 ^ 6 ≤ x := by exact_mod_cast (greedyThresh_ge_10_6 P).trans hT
  have h2N_lt := two_mul_targetN_lt_threshLow P
  let S : Finset ℕ := (Finset.range (x / 2)).filter fun c ↦ 1 ≤ c ∧ c * (x - c) ≤ s.rem col
  have h1_mem : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]; refine ⟨by omega, le_rfl, ?_⟩
    have hx_real : (x : ℝ) ≤ (targetN k : ℝ) := by exact_mod_cast hA_le_N
    have h1_le : ((1 * (x - 1) : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (by omega : 1 * (x - 1) ≤ x)
    exact_mod_cast (by linarith only [hx_real, h2N_lt, hrem_lb, h1_le] :
      ((1 * (x - 1) : ℕ) : ℝ) ≤ (s.rem col : ℝ))
  let c : ℕ := S.max' ⟨1, h1_mem⟩
  have hc_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1_mem⟩)
  have hc_lt_half : c < x / 2 := Finset.mem_range.mp hc_mem.1
  have hc_ge1 : 1 ≤ c := hc_mem.2.1; have hc_prod : c * (x - c) ≤ s.rem col := hc_mem.2.2
  have hc_le_quarter : c ≤ x / 4 := greedy_split_quarter P hT hrem_ub hc_lt_half hc_prod
  have hc1_gt : s.rem col < (c + 1) * (x - (c + 1)) := by
    have hnot : c + 1 ∉ S := fun hmem ↦ by have := Finset.le_max' S (c + 1) hmem; omega
    rw [Finset.mem_filter, Finset.mem_range] at hnot; push Not at hnot
    exact hnot (by omega) (by omega)
  obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq (by omega : c ≤ A.card)
  let A' := A \ C; have hdisj : Disjoint C A' := disjoint_sdiff_self_right
  have hunion : C ∪ A' = A := Finset.union_sdiff_of_subset hC_sub
  have hA'_card : A'.card = x - c := by rw [Finset.card_sdiff_of_subset hC_sub, hC_card]
  obtain ⟨s', hstep⟩ := StandardStep.exists_next s A C A' col hA_mem hdisj hunion
    (hC_card ▸ hc_ge1) (hC_card ▸ by omega) (by rw [hC_card, hA'_card]; exact hc_prod)
  have hs'_lt : s'.rem col < A'.card := by
    rw [standardStep_rem_eq hstep, Function.update_self, hC_card, hA'_card]
    have hmul : (c + 1) * (x - (c + 1)) = c * (x - c) + (x - (2 * c + 1)) := by
      zify [show c + 1 ≤ x by omega, show c ≤ x by omega, show 2 * c + 1 ≤ x by omega]; ring
    omega
  have hsq_pos : 0 < Real.sqrt beta * P.s ^ 10 / P.u :=
    div_pos (mul_pos hsqrt_pos (pow_pos hs 10)) hu
  have hA'_lb : Real.sqrt beta * P.s ^ 10 / P.u ≤ (A'.card : ℝ) := by
    have h4c : 4 * (c : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 4 * c ≤ x)
    have hsub : (A'.card : ℝ) = (x : ℝ) - (c : ℝ) := by rw [hA'_card, Nat.cast_sub (by omega)]
    rw [greedyThresh] at hT; linarith only [h4c, hsub, hT, hsq_pos,
      show 2 * Real.sqrt beta * P.s ^ 10 / P.u = 2 * (Real.sqrt beta * P.s ^ 10 / P.u) by ring]
  have hA'_pos : 0 < (A'.card : ℝ) := hsq_pos.trans_le hA'_lb
  have hc_ub : (C.card : ℝ) ≤ beta * Real.sqrt beta * (k : ℝ) / P.u ^ 4 := by
    rw [hC_card]
    have hprod_r : (c : ℝ) * (A'.card : ℝ) ≤ (s.rem col : ℝ) := by
      exact_mod_cast (by rwa [← hA'_card] at hc_prod)
    have hdiv : (beta ^ 2 * P.s ^ 18 / P.u ^ 5) / (A'.card : ℝ) ≤
        (beta ^ 2 * P.s ^ 18 / P.u ^ 5) / (Real.sqrt beta * P.s ^ 10 / P.u) :=
      div_le_div_of_nonneg_left (by positivity) hsq_pos hA'_lb
    have hsimp : (beta ^ 2 * P.s ^ 18 / P.u ^ 5) / (Real.sqrt beta * P.s ^ 10 / P.u) =
        beta * Real.sqrt beta * (k : ℝ) / P.u ^ 4 := by
      rw [← P.hs_pow]
      have hsq : Real.sqrt beta * Real.sqrt beta = beta := Real.mul_self_sqrt (by norm_num)
      field_simp [hs.ne', hu.ne', hsqrt_pos.ne']; nlinarith only [hsq]
    exact (((le_div_iff₀ hA'_pos).mpr (hprod_r.trans hrem_ub.le)).trans hdiv).trans_eq hsimp
  have hc_lb_ratio : (s.rem col : ℝ) / (2 * (A'.card : ℝ)) ≤ (c : ℝ) := by
    have hsub : ((x - (c + 1) : ℕ) : ℝ) = (A'.card : ℝ) - 1 := by
      rw [hA'_card, Nat.cast_sub (by omega : c + 1 ≤ x), Nat.cast_sub (by omega : c ≤ x)]
      push_cast; ring
    have hc1_r : (s.rem col : ℝ) < ((c : ℝ) + 1) * ((A'.card : ℝ) - 1) := by
      have h' : (s.rem col : ℝ) < ((c + 1 : ℕ) : ℝ) * ((x - (c + 1) : ℕ) : ℝ) := by
        exact_mod_cast hc1_gt
      push_cast at h'; rwa [hsub] at h'
    have hmul_lt : (s.rem col : ℝ) < ((c : ℝ) + 1) * (A'.card : ℝ) := by
      nlinarith only [hc1_r, show (0 : ℝ) ≤ (c : ℝ) + 1 by positivity]
    have hAx : (A'.card : ℝ) ≤ (targetN k : ℝ) := by
      exact_mod_cast (by omega : A'.card ≤ x).trans hA_le_N
    have h2 : 2 < (s.rem col : ℝ) / (A'.card : ℝ) :=
      (lt_div_iff₀ hA'_pos).mpr (by linarith only [hAx, h2N_lt, hrem_lb])
    linarith only [(div_lt_iff₀ hA'_pos).mpr hmul_lt, h2,
      show (s.rem col : ℝ) / (2 * (A'.card : ℝ)) = ((s.rem col : ℝ) / (A'.card : ℝ)) / 2 by ring]
  have hc_ge_three : 3 ≤ C.card := by
    rw [hC_card]
    have hA'_le : 2 * (A'.card : ℝ) ≤ 2 * (beta * P.s ^ 12 / P.u ^ 2) := by
      have h1 : (A'.card : ℝ) ≤ (targetN k : ℝ) := by
        exact_mod_cast (by omega : A'.card ≤ x).trans hA_le_N
      linarith only [h1, P.targetN_le]
    have hlow : (3 : ℝ) ≤ threshLow P / (2 * (beta * P.s ^ 12 / P.u ^ 2)) := by
      rw [threshLow, le_div_iff₀ (mul_pos (by norm_num) P.nReal_pos),
        show 3 * (2 * (beta * P.s ^ 12 / P.u ^ 2)) = (6 * beta * P.s ^ 12) / P.u ^ 2 by ring,
        div_le_div_iff₀ (pow_pos hu 2) (mul_pos (by norm_num) (pow_pos hu 4))]
      have hu2 : P.u ^ 2 ≤ P.s := P.u_pow_le_s (m := 2) (by decide)
      have hs14 : P.s ≤ P.s ^ 4 := by simpa using P.s_pow_le (a := 1) (b := 4) (by decide)
      have hm := mul_le_mul_of_nonneg_right (by nlinarith only [hu2, hs14, P.hs_lb] :
        180 * P.u ^ 2 ≤ beta * P.s ^ 4) (by positivity : 0 ≤ beta * P.s ^ 12 * P.u ^ 2)
      linarith only [hm, show (6 * beta * P.s ^ 12) * (30 * P.u ^ 4) =
        (180 * P.u ^ 2) * (beta * P.s ^ 12 * P.u ^ 2) by ring, show
        (beta * P.s ^ 4) * (beta * P.s ^ 12 * P.u ^ 2) = beta ^ 2 * P.s ^ 16 * P.u ^ 2 by ring]
    have hth_nn : 0 ≤ threshLow P := by rw [threshLow]; positivity
    have hdiv_le := (div_le_div_of_nonneg_left hth_nn (by positivity) hA'_le).trans
      (div_le_div_of_nonneg_right hrem_lb.le (by positivity) :
        threshLow P / (2 * (A'.card : ℝ)) ≤ (s.rem col : ℝ) / (2 * (A'.card : ℝ)))
    exact_mod_cast hlow.trans (hdiv_le.trans hc_lb_ratio)
  have hlog_bound : (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) *
      (Real.log (x : ℝ) - Real.log (A'.card : ℝ)) ≤ (C.card.choose 2 : ℝ) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlog_c : Real.log (x : ℝ) - Real.log (A'.card : ℝ) ≤ (c : ℝ) / (A'.card : ℝ) := by
      have hcA : (x : ℝ) - (A'.card : ℝ) = (c : ℝ) := by
        rw [hA'_card, Nat.cast_sub (by omega : c ≤ x)]; ring
      have hsub_eq : (x : ℝ) / (A'.card : ℝ) - 1 = (c : ℝ) / (A'.card : ℝ) := by
        rw [← hcA]; field_simp [hA'_pos.ne']
      rw [← Real.log_div hx_pos.ne' hA'_pos.ne', ← hsub_eq]
      exact Real.log_le_sub_one_of_pos (div_pos hx_pos hA'_pos)
    have hlow_le : beta ^ 2 * P.s ^ 16 / (30 * P.u ^ 4) ≤ (s.rem col : ℝ) := by
      rw [← threshLow]; exact hrem_lb.le
    calc (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) * (Real.log (x : ℝ) - Real.log (A'.card : ℝ))
        ≤ (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) * ((c : ℝ) / (A'.card : ℝ)) := by gcongr
      _ = (c : ℝ) * ((beta ^ 2 * P.s ^ 16 / (30 * P.u ^ 4)) / (2 * (A'.card : ℝ))) / 3 := by ring
      _ ≤ (c : ℝ) * ((s.rem col : ℝ) / (2 * (A'.card : ℝ))) / 3 := by gcongr
      _ ≤ (c : ℝ) ^ 2 / 3 := by
          nlinarith only [hc_lb_ratio, show (0 : ℝ) ≤ (c : ℝ) from Nat.cast_nonneg c]
      _ ≤ (C.card.choose 2 : ℝ) := hC_card ▸ choose_two_ge_sq_div_three hc_ge_three
  exact ⟨s', C, A', hstep, hdisj, hunion, rfl, hc_ge_three, hc_ub, hs'_lt, hA'_lb, hlog_bound⟩

private structure GreedyInv {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (S1 : Stage1Result P n e) (s_N : ColoringState n k) (A_rem₀ : Finset (Fin n))
    (remCols : List (Fin k)) where
  s : ColoringState n k
  partsC : Finset (Finset (Fin n))
  A : Finset (Fin n)
  hreach : StepReachableOn A_rem₀ (midRemColors P S1.s₁) none s_N s
  hA_mem : A ∈ s.partition.parts
  hA_sub : A ⊆ A_rem₀
  hpartsC : ∀ C ∈ partsC, C ∈ s.partition.parts ∧ C ⊆ A_rem₀ ∧ Disjoint C A ∧
    3 ≤ C.card ∧ (C.card : ℝ) ≤ beta * Real.sqrt beta * (k : ℝ) / P.u ^ 4
  hcover : ∀ B ∈ s.partition.parts, B ⊆ A_rem₀ → B ∈ partsC ∨ B = A
  hdid : ∀ c ∈ midRemColors P S1.s₁, c ∉ remCols →
    s.rem c < targetN k ∨ (A.card : ℝ) < greedyThresh P
  hrem : ∀ c ∈ remCols, s.rem c = S1.s₁.rem c
  hA_lb : Real.sqrt beta * P.s ^ 10 / P.u ≤ (A.card : ℝ)
  hlog : (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) *
    (Real.log (A_rem₀.card : ℝ) - Real.log (A.card : ℝ)) ≤
    ∑ C ∈ partsC, (C.card.choose 2 : ℝ)

private lemma greedy_fold_loop {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (S1 : Stage1Result P n e) (s_N : ColoringState n k) (A_rem₀ : Finset (Fin n))
    (hA_rem₀_le_N : A_rem₀.card ≤ targetN k) (remCols : List (Fin k))
    (hnd : remCols.Nodup) (hsub : ∀ c ∈ remCols, c ∈ midRemColors P S1.s₁)
    (inv : GreedyInv P S1 s_N A_rem₀ remCols) :
    Nonempty (GreedyInv P S1 s_N A_rem₀ []) := by
  revert hnd hsub inv
  induction remCols with
  | nil => exact fun _ _ inv ↦ ⟨inv⟩
  | cons col rest ih =>
    intro hnd hsub inv
    have hnd_rest := (List.nodup_cons.mp hnd).2
    have hcol_notin_rest := (List.nodup_cons.mp hnd).1
    have hcol_J₃ := hsub col List.mem_cons_self
    have hsub_rest : ∀ c ∈ rest, c ∈ midRemColors P S1.s₁ := fun c hc ↦
      hsub c (List.mem_cons_of_mem col hc)
    by_cases hstop : (inv.A.card : ℝ) < greedyThresh P
    · exact ih hnd_rest hsub_rest ⟨inv.s, inv.partsC, inv.A, inv.hreach, inv.hA_mem, inv.hA_sub,
        inv.hpartsC, inv.hcover, fun _ _ _ ↦ Or.inr hstop,
        fun c hc ↦ inv.hrem c (List.mem_cons_of_mem col hc), inv.hA_lb, inv.hlog⟩
    · push Not at hstop
      have hcol_not_J1 : col ∉ largeRemColors P S1.s₁ := fun hm ↦
        (Finset.mem_sdiff.mp hcol_J₃).2 (Finset.mem_union_left _ hm)
      have hcol_not_J2 : col ∉ smallRemColors P S1.s₁ := fun hm ↦
        (Finset.mem_sdiff.mp hcol_J₃).2 (Finset.mem_union_right _ hm)
      simp only [largeRemColors, smallRemColors, Finset.mem_filter, Finset.mem_univ,
        true_and] at hcol_not_J1 hcol_not_J2
      have hcol_rem := inv.hrem col List.mem_cons_self
      have hrem_ub : (inv.s.rem col : ℝ) < threshHigh P := by
        rw [hcol_rem]; by_contra hle; push Not at hle; exact hcol_not_J1 hle
      have hrem_lb : threshLow P < (inv.s.rem col : ℝ) := by
        rw [hcol_rem]; by_contra hle; push Not at hle; exact hcol_not_J2 hle
      obtain ⟨s', C, A', hstep, hdisj, hunion, hA'_eq, hC3, hC_ub, hs'_col, hA'_lb, hlog_step⟩ :=
        greedy_single_step P inv.s inv.hA_mem
          ((Finset.card_le_card inv.hA_sub).trans hA_rem₀_le_N) hstop col hrem_lb hrem_ub
      have hA'_sub : A' ⊆ A_rem₀ := (hA'_eq ▸ Finset.sdiff_subset).trans inv.hA_sub
      have hC_not_mem : C ∉ inv.partsC := fun hmem ↦ by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        exact Finset.disjoint_left.mp (inv.hpartsC C hmem).2.2.1 hx
          (hunion ▸ Finset.mem_union_left _ hx)
      have hpartsC' : ∀ D ∈ insert C inv.partsC, D ∈ s'.partition.parts ∧ D ⊆ A_rem₀ ∧
          Disjoint D A' ∧ 3 ≤ D.card ∧
          (D.card : ℝ) ≤ beta * Real.sqrt beta * (k : ℝ) / P.u ^ 4 := fun D hD ↦ by
        rcases Finset.mem_insert.mp hD with rfl | hD
        · exact ⟨standardStep_mem_left hstep,
            (hunion ▸ Finset.subset_union_left).trans inv.hA_sub, hdisj, hC3, hC_ub⟩
        · obtain ⟨hD_mem, hD_sub, hD_disj, hD3, hD_ub⟩ := inv.hpartsC D hD
          have hDA : D ≠ inv.A := fun heq ↦ not_disjoint_self_of_mem hD_mem (heq ▸ hD_disj)
          exact ⟨standardStep_mem_of_ne hstep hD_mem hDA, hD_sub,
            hD_disj.mono_right (hA'_eq ▸ Finset.sdiff_subset), hD3, hD_ub⟩
      have hcover' : ∀ B ∈ s'.partition.parts, B ⊆ A_rem₀ → B ∈ insert C inv.partsC ∨ B = A' := by
        intro B hB hBA; rw [standardStep_parts_eq hstep] at hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp hB with rfl | hB
          · exact Or.inr rfl
          · rcases inv.hcover B (Finset.mem_erase.mp hB).2 hBA with hC | rfl
            · exact Or.inl (Finset.mem_insert_of_mem hC)
            · exact ((Finset.mem_erase.mp hB).1 rfl).elim
      have hdid' : ∀ c ∈ midRemColors P S1.s₁, c ∉ rest →
          s'.rem c < targetN k ∨ (A'.card : ℝ) < greedyThresh P := fun c hc hnot ↦ by
        by_cases hceq : c = col
        · subst hceq
          exact Or.inl (hs'_col.trans_le ((Finset.card_le_card hA'_sub).trans hA_rem₀_le_N))
        · have hc_notin : c ∉ col :: rest := by rw [List.mem_cons]; push Not; exact ⟨hceq, hnot⟩
          rcases inv.hdid c hc hc_notin with hlt | hlt
          · rw [standardStep_rem_eq hstep, Function.update_of_ne hceq]; exact Or.inl hlt
          · linarith only [hstop, hlt]
      have hrem' : ∀ c ∈ rest, s'.rem c = S1.s₁.rem c := fun c hc ↦ by
        have hne : c ≠ col := fun heq ↦ hcol_notin_rest (heq ▸ hc)
        rw [standardStep_rem_eq hstep, Function.update_of_ne hne,
          inv.hrem c (List.mem_cons_of_mem col hc)]
      have hlog' : (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) *
          (Real.log (A_rem₀.card : ℝ) - Real.log (A'.card : ℝ)) ≤
          ∑ D ∈ insert C inv.partsC, (D.card.choose 2 : ℝ) := by
        rw [Finset.sum_insert hC_not_mem]; linarith only [inv.hlog, hlog_step]
      exact ih hnd_rest hsub_rest ⟨s', insert C inv.partsC, A',
        inv.hreach.trans (StepReachableOn.single hstep inv.hA_sub hcol_J₃ fun _ h ↦ by cases h),
        standardStep_mem_right hstep, hA'_sub, hpartsC', hcover', hdid', hrem', hA'_lb, hlog'⟩
private lemma stage2_case2 {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (hsum_e : ∑ j : Fin k, e j = n.choose 2) (S1 : Stage1Result P n e)
    (hcase2 : ∑ j ∈ largeRemColors P S1.s₁, (S1.s₁.rem j : ℝ) <
      (0.1 : ℝ) * ((targetN k).choose 2 : ℝ)) :
    Nonempty (Stage2Result P n e S1.partsR) := by
  have hs := P.hs_pos; have hu := P.hu_pos; have hJ₃_ge := midRemColors_sum_ge P S1 hcase2
  obtain ⟨s_N, A_rem₀, hreach_N, hA_rem₀_mem, hA_rem₀_sub, hother_N, hrem_N_lt,
      hA_rem₀_lb, hA_rem₀_le_N⟩ := burn_off_simpleSteps P hsum_e S1 hJ₃_ge
  have hsqrt_pos : 0 < Real.sqrt beta := Real.sqrt_pos.mpr (by norm_num)
  have hA_rem₀_lb' : (4 * beta * P.s ^ 12) / (5 * P.u ^ 2) ≤ (A_rem₀.card : ℝ) := by
    linarith only [hA_rem₀_lb, show (4 / 5 : ℝ) * (beta * P.s ^ 12 / P.u ^ 2) =
      (4 * beta * P.s ^ 12) / (5 * P.u ^ 2) by ring]
  have h2_T : P.s * greedyThresh P ≤ (4 * beta * P.s ^ 12) / (5 * P.u ^ 2) := by
    rw [greedyThresh, mul_div_assoc', div_le_div_iff₀ hu (mul_pos (by norm_num) (pow_pos hu 2))]
    have h10_cmp : 10 * Real.sqrt beta * P.u ≤ 4 * beta * P.s :=
      (mul_le_mul (by linarith [LargeParams.sqrt_beta_lt] : 10 * Real.sqrt beta ≤ 10 * 2500)
        P.u_le_s hu.le (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) hs.le)
    have h11 := mul_le_mul_of_nonneg_right h10_cmp (by positivity : 0 ≤ P.s ^ 11 * P.u)
    linarith only [h11, show P.s * (2 * Real.sqrt beta * P.s ^ 10) * (5 * P.u ^ 2) =
      (10 * Real.sqrt beta * P.u) * (P.s ^ 11 * P.u) by ring,
      show (4 * beta * P.s) * (P.s ^ 11 * P.u) = 4 * beta * P.s ^ 12 * P.u by ring]
  have hA_rem₀_ge_T : Real.sqrt beta * P.s ^ 10 / P.u ≤ (A_rem₀.card : ℝ) := by
    have hT_le : Real.sqrt beta * P.s ^ 10 / P.u ≤ P.s * greedyThresh P := by
      rw [greedyThresh, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (by nlinarith only [P.one_le_s, show 0 ≤ Real.sqrt beta * P.s ^ 10 by positivity]) hu.le
    exact hT_le.trans (h2_T.trans hA_rem₀_lb')
  let J₃ := midRemColors P S1.s₁
  obtain ⟨inv_end⟩ := greedy_fold_loop P S1 s_N A_rem₀ hA_rem₀_le_N J₃.toList
    (Finset.nodup_toList J₃) (fun c hc ↦ Finset.mem_toList.mp hc)
    ⟨s_N, ∅, A_rem₀, StepReachableOn.refl _, hA_rem₀_mem, Subset.rfl,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun B hB hBA ↦ Or.inr (by
        by_contra hne
        exact not_subset_of_disjoint_part hB
          (s_N.partition.disjoint hA_rem₀_mem hB (Ne.symm hne)) hBA),
      fun c hc hnot ↦ (hnot (Finset.mem_toList.mpr hc)).elim,
      fun c hc ↦ stepReachableOn_rem_of_notMem hreach_N
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp hc)).2,
      hA_rem₀_ge_T, by simp⟩
  rcases inv_end with ⟨s_end, partsC, A_end, hreach_end_on, hA_end_mem, hA_end_sub, hpartsC,
    hcover_end, hdid_end, _, hA_end_lb, hcushion_log⟩
  have hreach_all_on : StepReachableOn S1.A₁ Finset.univ none S1.s₁ s_end :=
    (hreach_N.mono Subset.rfl (Finset.subset_univ _) fun _ h ↦ by cases h).trans
      (hreach_end_on.mono hA_rem₀_sub (Finset.subset_univ _) fun _ h ↦ by cases h)
  have hreach_all := S1.hreach.trans (stepReachableOn_to_stepReachable hreach_all_on)
  have hA_end_lt : (A_end.card : ℝ) < greedyThresh P := by
    by_contra hge; push Not at hge
    have hrem_all_lt : ∀ j : Fin k, s_end.rem j < targetN k := fun j ↦ by
      by_cases hj : j ∈ J₃
      · exact (hdid_end j hj (by simp)).resolve_right (by linarith only [hge])
      · rw [stepReachableOn_rem_of_notMem hreach_end_on hj]
        exact hrem_N_lt j (by
          by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
    have hle_sum : A_end.card.choose 2 ≤ ∑ j : Fin k, s_end.rem j :=
      (sum_card_parts_choose_two_eq hreach_all hsum_e) ▸
        Finset.single_le_sum (f := fun B : Finset (Fin n) ↦ B.card.choose 2)
          (fun _ _ ↦ Nat.zero_le _) hA_end_mem
    have hsum_lt : ∑ j : Fin k, s_end.rem j < k * targetN k := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, P.k_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ hrem_all_lt j
    have hlt_real : (A_end.card.choose 2 : ℝ) < (k : ℝ) * (targetN k : ℝ) := by
      exact_mod_cast hle_sum.trans_lt hsum_lt
    have hA_ge3 : 3 ≤ A_end.card := by
      have h3T : (3 : ℝ) ≤ greedyThresh P := by linarith only [greedyThresh_ge_10_6 P]
      exact_mod_cast h3T.trans hge
    have hc2 : (greedyThresh P) ^ 2 / 3 ≤ (A_end.card.choose 2 : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by rw [greedyThresh]; positivity) hge 2)
        (by norm_num)).trans (choose_two_ge_sq_div_three hA_ge3)
    have hT2 : (greedyThresh P) ^ 2 / 3 = (4 / 3 : ℝ) * (beta * P.s ^ 20 / P.u ^ 2) := by
      rw [greedyThresh, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hkN : (k : ℝ) * (targetN k : ℝ) ≤ beta * P.s ^ 20 / P.u ^ 2 := by
      rw [← P.hs_pow]; have := mul_le_mul_of_nonneg_left P.targetN_le (pow_nonneg hs.le 8)
      linarith only [this, show P.s ^ 8 * (beta * P.s ^ 12 / P.u ^ 2) =
        beta * P.s ^ 20 / P.u ^ 2 by ring]
    linarith only [hlt_real, hc2, hT2, hkN, show 0 < beta * P.s ^ 20 / P.u ^ 2 by positivity]
  have hA_end_ge : 2 * k ≤ A_end.card := by
    suffices h : ((2 * k : ℕ) : ℝ) ≤ (A_end.card : ℝ) by exact_mod_cast h
    have h1 : ((2 * k : ℕ) : ℝ) ≤ Real.sqrt beta * P.s ^ 10 / P.u := by
      push_cast; rw [← P.hs_pow, le_div_iff₀ hu]
      calc 2 * P.s ^ 8 * P.u ≤ 2 * P.s ^ 8 * P.s := by gcongr; exact P.u_le_s
        _ = 2 * P.s ^ 9 := by ring
        _ ≤ 2 * P.s ^ 10 := mul_le_mul_of_nonneg_left (P.s_pow_le (by decide)) (by norm_num)
        _ ≤ Real.sqrt beta * P.s ^ 10 := by gcongr; linarith only [LargeParams.sqrt_beta_gt]
    exact h1.trans hA_end_lb
  have hC_cushion : (k ^ 2 - k) / 2 ≤ ∑ C ∈ partsC, C.card.choose 2 := by
    suffices h : (k : ℝ) ^ 2 ≤ ∑ C ∈ partsC, (C.card.choose 2 : ℝ) by
      exact ((Nat.div_le_self _ 2).trans (Nat.sub_le _ _)).trans (by exact_mod_cast h)
    have hA_end_pos : 0 < (A_end.card : ℝ) := by
      have : 0 < 2 * k := by have := P.k_pos; omega
      exact_mod_cast this.trans_le hA_end_ge
    have hratio : P.s ≤ (A_rem₀.card : ℝ) / (A_end.card : ℝ) := (le_div_iff₀ hA_end_pos).mpr
      ((mul_le_mul_of_nonneg_left hA_end_lt.le hs.le).trans (h2_T.trans hA_rem₀_lb'))
    have hlog_ge : (1 / 8 : ℝ) * P.u ^ 4 ≤
        Real.log (A_rem₀.card : ℝ) - Real.log (A_end.card : ℝ) := by
      have hA_rem₀_pos : 0 < (A_rem₀.card : ℝ) := by
        linarith only [show 0 < Real.sqrt beta * P.s ^ 10 / P.u by positivity, hA_rem₀_ge_T]
      rw [← Real.log_div hA_rem₀_pos.ne' hA_end_pos.ne']
      have hlog_pow : Real.log P.s = (1 / 8 : ℝ) * P.u ^ 4 := by
        have h8 : Real.log (P.s ^ 8) = ((8 : ℕ) : ℝ) * Real.log P.s := Real.log_pow P.s 8
        rw [P.hs_pow] at h8; norm_num at h8; rw [P.hu_pow]; linarith only [h8]
      exact hlog_pow ▸ Real.log_le_log hs hratio
    have hsimp : (beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4)) * ((1 / 8 : ℝ) * P.u ^ 4) =
        beta ^ 2 * P.s ^ 16 / 1440 := by field_simp [hu.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hlog_ge
      (by positivity : 0 ≤ beta ^ 2 * P.s ^ 16 / (180 * P.u ^ 4))
    have hk2_le : (k : ℝ) ^ 2 ≤ beta ^ 2 * P.s ^ 16 / 1440 := by
      rw [← P.hs_pow, show (P.s ^ 8) ^ 2 = 1 * P.s ^ 16 by ring,
        show beta ^ 2 * P.s ^ 16 / 1440 = (beta ^ 2 / 1440) * P.s ^ 16 by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hs.le 16)
    exact hk2_le.trans (hsimp ▸ hmul.trans hcushion_log)
  have hpartsC_mem : ∀ C ∈ partsC,
      C ∈ s_end.partition.parts ∧ k * C.card ≤ ∑ R ∈ S1.partsR, R.card.choose 2 := by
    intro C hC; obtain ⟨hC_mem, _, _, _, hC_ub⟩ := hpartsC C hC; refine ⟨hC_mem, ?_⟩
    suffices h : ((k * C.card : ℕ) : ℝ) ≤ ∑ R ∈ S1.partsR, (R.card.choose 2 : ℝ) by
      exact_mod_cast h
    have hsq_lt : 2000 * Real.sqrt beta ≤ beta := by
      have h2 := mul_le_mul_of_nonneg_right LargeParams.sqrt_beta_gt.le hsqrt_pos.le
      rwa [Real.mul_self_sqrt (by norm_num)] at h2
    have hcmp : beta * Real.sqrt beta * (k : ℝ) ^ 2 / P.u ^ 4 ≤
        beta ^ 2 * P.s ^ 16 / (2000 * P.u ^ 4) := by
      rw [show (k : ℝ) ^ 2 = P.s ^ 16 by rw [← P.hs_pow]; ring]
      have hmul2 := mul_le_mul_of_nonneg_right (by nlinarith only [hsq_lt] :
        beta * Real.sqrt beta ≤ beta ^ 2 / 2000) (by positivity : 0 ≤ P.s ^ 16 / P.u ^ 4)
      linarith only [hmul2, show beta * Real.sqrt beta * (P.s ^ 16 / P.u ^ 4) =
        beta * Real.sqrt beta * P.s ^ 16 / P.u ^ 4 by ring, show
        beta ^ 2 / 2000 * (P.s ^ 16 / P.u ^ 4) = beta ^ 2 * P.s ^ 16 / (2000 * P.u ^ 4) by ring]
    push_cast
    exact ((mul_le_mul_of_nonneg_left hC_ub (Nat.cast_nonneg k)).trans_eq (by ring)).trans
      (hcmp.trans S1.hR_cushion_ge)
  have hcover : ∀ B ∈ s_end.partition.parts,
      B ∈ S1.partsR ∨ B ∈ partsC ∨ B = A_end ∨ B.card = 1 := fun B hB ↦ by
    rcases hreach_end_on.mem_parts_and_disjoint_or_subset hA_rem₀_mem hB with ⟨hB_N, hdisj⟩ | hBA
    · rcases hreach_N.mem_parts_and_disjoint_or_subset S1.hA₁_mem hB_N with ⟨hB₁, hdisj1⟩ | hBA₁
      · rcases S1.hcover B hB₁ with hR | rfl | h1c <;>
          [exact Or.inl hR; exact (not_disjoint_self_of_mem hB₁ hdisj1).elim;
           exact Or.inr (Or.inr (Or.inr h1c))]
      · have hne : B ≠ A_rem₀ := fun heq ↦ not_disjoint_self_of_mem hB_N (heq ▸ hdisj)
        exact Or.inr (Or.inr (Or.inr (hother_N B hB_N hBA₁ hne)))
    · rcases hcover_end B hB hBA with hC | rfl <;>
        [exact Or.inr (Or.inl hC); exact Or.inr (Or.inr (Or.inl rfl))]
  exact ⟨⟨s_end, partsC, A_end, hreach_all,
    fun R hR ↦ ⟨hreach_all_on.mem_parts_of_disjoint (S1.hpartsR_mem R hR).1 (S1.hdisj_RA R hR),
      (S1.hpartsR_mem R hR).2⟩,
    hpartsC_mem, Finset.disjoint_left.mpr fun R hR hC ↦
      not_subset_of_disjoint_part (hpartsC R hC).1
        (S1.hdisj_RA R hR).symm ((hpartsC R hC).2.1.trans hA_rem₀_sub),
    hA_end_mem, hA_end_ge, fun h ↦ not_subset_of_disjoint_part
      hA_end_mem (S1.hdisj_RA _ h).symm (hA_end_sub.trans hA_rem₀_sub),
    fun hmem ↦ not_disjoint_self_of_mem hA_end_mem (hpartsC A_end hmem).2.2.1,
    hcover, hC_cushion⟩⟩

/-! ### 6. Stage 3: Completing the Standard Coloring -/

private lemma stage3_reduce_A_end {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (hsum_e : ∑ j : Fin k, e j = n.choose 2) {partsR : Finset (Finset (Fin n))}
    (R2 : Stage2Result P n e partsR) :
    ∃ s₄ : ColoringState n k,
      StepReachable (ColoringState.init n k e) s₄ ∧
      (∀ R ∈ partsR, R ∈ s₄.partition.parts ∧ R.card = smallCushionSize P) ∧
      (∀ C ∈ R2.partsC, C ∈ s₄.partition.parts ∧
        k * C.card ≤ ∑ R ∈ partsR, R.card.choose 2) ∧
      (∀ B ∈ s₄.partition.parts, B ∈ partsR ∨ B ∈ R2.partsC ∨ B.card = 1) := by
  have hk_pos : 1 ≤ k := P.k_pos; have hrel₂ := sum_card_parts_choose_two_eq R2.hreach hsum_e
  obtain ⟨s₃, A_2k, hreach₃_on, hA_2k_mem, hA_2k_sub, hA_2k_card, hother₃⟩ :=
    exists_simpleSteps_reduce_to R2.s₂ hk_pos hrel₂ R2.hA_end_mem le_rfl R2.hA_end_ge
  have hreach₃ := R2.hreach.trans (stepReachableOn_to_stepReachable hreach₃_on)
  have hrel₃ := sum_card_parts_choose_two_eq hreach₃ hsum_e
  have hpartsC_mem₃ : ∀ C ∈ R2.partsC, C ∈ s₃.partition.parts := fun C hC ↦
    hreach₃_on.mem_parts_of_disjoint (R2.hpartsC_mem C hC).1
      (R2.s₂.partition.disjoint (R2.hpartsC_mem C hC).1 R2.hA_end_mem
        fun heq ↦ R2.hA_end_not_C (heq ▸ hC))
  have hcushion₃ : min ((k ^ 2 - k) / 2) (k * A_2k.card) ≤ s₃.cushion A_2k := by
    rw [s₃.cushion_eq_sum_erase hrel₃ hA_2k_mem]
    have hsub : R2.partsC ⊆ s₃.partition.parts.erase A_2k := fun C hC ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ not_subset_of_disjoint_part hA_2k_mem
        ((R2.s₂.partition.disjoint (R2.hpartsC_mem C hC).1 R2.hA_end_mem
          fun h ↦ R2.hA_end_not_C (h ▸ hC)).mono_right hA_2k_sub) heq.symm.subset,
        hpartsC_mem₃ C hC⟩
    exact (min_le_left _ _).trans (R2.hC_cushion.trans (Finset.sum_le_sum_of_subset hsub))
  obtain ⟨s₄, hreach₄_on, hA_2k_single⟩ :=
    exists_simpleSteps_of_cushion s₃ hk_pos hrel₃ hA_2k_mem (by omega) hcushion₃
  have hdisj_A : ∀ B ∈ R2.s₂.partition.parts, B ≠ R2.A_end → Disjoint B A_2k :=
    fun B hB hne ↦ (R2.s₂.partition.disjoint hB R2.hA_end_mem hne).mono_right hA_2k_sub
  refine ⟨s₄, hreach₃.trans (stepReachableOn_to_stepReachable hreach₄_on), ?_, ?_, ?_⟩
  · intro R hR; have hne : R ≠ R2.A_end := fun h ↦ R2.hA_end_not_R (h ▸ hR)
    have hR₃ := hreach₃_on.mem_parts_of_disjoint (R2.hpartsR_mem R hR).1
      (R2.s₂.partition.disjoint (R2.hpartsR_mem R hR).1 R2.hA_end_mem hne)
    exact ⟨hreach₄_on.mem_parts_of_disjoint hR₃ (hdisj_A R (R2.hpartsR_mem R hR).1 hne),
      (R2.hpartsR_mem R hR).2⟩
  · intro C hC; have hne : C ≠ R2.A_end := fun h ↦ R2.hA_end_not_C (h ▸ hC)
    exact ⟨hreach₄_on.mem_parts_of_disjoint (hpartsC_mem₃ C hC)
      (hdisj_A C (R2.hpartsC_mem C hC).1 hne), (R2.hpartsC_mem C hC).2⟩
  · intro B hB
    rcases hreach₄_on.mem_parts_and_disjoint_or_subset hA_2k_mem hB with ⟨hB₃, hdisj4⟩ | hBA2k
    · rcases hreach₃_on.mem_parts_and_disjoint_or_subset R2.hA_end_mem hB₃ with
        ⟨hB₂, hdisj3⟩ | hBAend
      · rcases R2.hcover B hB₂ with hR | hC | rfl | h1c <;>
          [exact Or.inl hR; exact Or.inr (Or.inl hC);
           exact (not_disjoint_self_of_mem hB₂ hdisj3).elim; exact Or.inr (Or.inr h1c)]
      · exact Or.inr (Or.inr (hother₃ B hB₃ hBAend
          fun h ↦ not_disjoint_self_of_mem hB₃ (h ▸ hdisj4)))
    · exact Or.inr (Or.inr (hA_2k_single B hB hBA2k))
private lemma stage3_clear_partsC {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (hsum_e : ∑ j : Fin k, e j = n.choose 2) (partsR P_C : Finset (Finset (Fin n)))
    (hdisj_RP : Disjoint partsR P_C) (s : ColoringState n k)
    (hreach : StepReachable (ColoringState.init n k e) s)
    (hpartsR : ∀ R ∈ partsR, R ∈ s.partition.parts ∧ R.card = smallCushionSize P)
    (hP_C : ∀ C ∈ P_C, C ∈ s.partition.parts ∧ k * C.card ≤ ∑ R ∈ partsR, R.card.choose 2)
    (hcover : ∀ B ∈ s.partition.parts, B ∈ partsR ∨ B ∈ P_C ∨ B.card = 1) :
    ∃ s' : ColoringState n k,
      StepReachable (ColoringState.init n k e) s' ∧
      (∀ R ∈ partsR, R ∈ s'.partition.parts ∧ R.card = smallCushionSize P) ∧
      (∀ B ∈ s'.partition.parts, B ∈ partsR ∨ B.card = 1) := by
  classical
  induction P_C using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨s, hreach, hpartsR, fun B hB ↦ ?_⟩
    rcases hcover B hB with hR | hC | h1c <;>
      [exact Or.inl hR; exact (Finset.notMem_empty B hC).elim; exact Or.inr h1c]
  | insert C P_rest hC_not_mem ih =>
    have hdisj_rest := hdisj_RP.mono_right (Finset.subset_insert C P_rest)
    have hC_in : C ∈ insert C P_rest := Finset.mem_insert_self C P_rest
    obtain ⟨hC_mem, hC_bound⟩ := hP_C C hC_in
    by_cases hC_le : C.card ≤ 1
    · have hne := Finset.nonempty_iff_ne_empty.mpr (s.partition.ne_empty hC_mem)
      have hC1 : C.card = 1 := by have := Finset.card_pos.mpr hne; omega
      refine ih hdisj_rest s hreach hpartsR (fun D hD ↦ hP_C D (Finset.mem_insert_of_mem hD))
        fun B hB ↦ ?_
      rcases hcover B hB with hR | hD | h1c
      · exact Or.inl hR
      · rcases Finset.mem_insert.mp hD with rfl | hD <;>
          [exact Or.inr (Or.inr hC1); exact Or.inr (Or.inl hD)]
      · exact Or.inr (Or.inr h1c)
    · push Not at hC_le; have hrel := sum_card_parts_choose_two_eq hreach hsum_e
      have hcushion : min ((k ^ 2 - k) / 2) (k * C.card) ≤ s.cushion C := by
        rw [s.cushion_eq_sum_erase hrel hC_mem]
        have hsub : partsR ⊆ s.partition.parts.erase C := fun R hR ↦ Finset.mem_erase.mpr
          ⟨fun heq ↦ Finset.disjoint_left.mp hdisj_RP hR (heq ▸ hC_in), (hpartsR R hR).1⟩
        exact (min_le_right _ _).trans (hC_bound.trans (Finset.sum_le_sum_of_subset hsub))
      obtain ⟨s₁, hreach₁_on, hC_single⟩ :=
        exists_simpleSteps_of_cushion s P.k_pos hrel hC_mem hC_le hcushion
      refine ih hdisj_rest s₁
        (hreach.trans (stepReachableOn_to_stepReachable hreach₁_on)) ?_ ?_ ?_
      · intro R hR
        have hne : R ≠ C := fun heq ↦ Finset.disjoint_left.mp hdisj_RP hR (heq ▸ hC_in)
        exact ⟨hreach₁_on.mem_parts_of_disjoint (hpartsR R hR).1
          (s.partition.disjoint (hpartsR R hR).1 hC_mem hne), (hpartsR R hR).2⟩
      · intro D hD; have hne : D ≠ C := fun heq ↦ hC_not_mem (heq ▸ hD)
        obtain ⟨hD_mem, hD_bound⟩ := hP_C D (Finset.mem_insert_of_mem hD)
        exact ⟨hreach₁_on.mem_parts_of_disjoint hD_mem
          (s.partition.disjoint hD_mem hC_mem hne), hD_bound⟩
      · intro B hB
        rcases hreach₁_on.mem_parts_and_disjoint_or_subset hC_mem hB with ⟨hB_old, hdisj⟩ | hBC
        · rcases hcover B hB_old with hR | hD | h1c
          · exact Or.inl hR
          · rcases Finset.mem_insert.mp hD with rfl | hD <;>
              [exact (not_disjoint_self_of_mem hB_old hdisj).elim; exact Or.inr (Or.inl hD)]
          · exact Or.inr (Or.inr h1c)
        · exact Or.inr (Or.inr (hC_single B hB hBC))
private lemma stage3_clear_partsR {k : ℕ} (P : LargeParams k) {n : ℕ} {e : Fin k → ℕ}
    (hsum_e : ∑ j : Fin k, e j = n.choose 2) (partsR : Finset (Finset (Fin n)))
    (hpartsR_card : partsR.card = k) (s : ColoringState n k)
    (hreach : StepReachable (ColoringState.init n k e) s)
    (hpartsR : ∀ R ∈ partsR, R ∈ s.partition.parts ∧ R.card = smallCushionSize P)
    (hcover : ∀ B ∈ s.partition.parts, B ∈ partsR ∨ B.card = 1) :
    ∃ s_final : ColoringState n k,
      s_final.IsComplete ∧ StepReachable (ColoringState.init n k e) s_final := by
  let eR : partsR ≃ Fin k := partsR.equivFinOfCardEq hpartsR_card
  let B₀ : Fin k → Finset (Fin n) := fun i ↦ (eR.symm i).1
  let Goal := ∃ s_final : ColoringState n k,
    s_final.IsComplete ∧ StepReachable (ColoringState.init n k e) s_final
  suffices hmain : ∀ M s (B : Fin k → Finset (Fin n)),
      ∑ i : Fin k, (B i).card = M → StepReachable (ColoringState.init n k e) s →
      (∀ i, B i ∈ s.partition.parts) → (∀ i j, i ≠ j → B i ≠ B j) →
      (∀ A ∈ s.partition.parts, (∃ i, B i = A) ∨ A.card = 1) →
      (∀ i j, (B i).card ≤ (B j).card + 1) → Goal by
    refine hmain (∑ i : Fin k, (B₀ i).card) s B₀ rfl hreach
      (fun i ↦ (hpartsR (B₀ i) (eR.symm i).2).1)
      (fun i j hij heq ↦ hij (eR.symm.injective (Subtype.ext heq)))
      (fun A hA ↦ ?_) (fun i j ↦ ?_)
    · rcases hcover A hA with hR | h1c
      · exact Or.inl ⟨eR ⟨A, hR⟩, congrArg Subtype.val (eR.symm_apply_apply ⟨A, hR⟩)⟩
      · exact Or.inr h1c
    · rw [(hpartsR (B₀ i) (eR.symm i).2).2, (hpartsR (B₀ j) (eR.symm j).2).2]; exact Nat.le_succ _
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro s B hM hreach hB_mem hB_inj hB_cover hB_bal
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (fun i ↦ (B i).card) ⟨⟨0, P.k_pos⟩, Finset.mem_univ _⟩
    let t := (B i₀).card
    by_cases ht : t ≤ 1
    · refine ⟨s, fun A hA ↦ ?_, hreach⟩
      rcases hB_cover A hA with ⟨i, rfl⟩ | h1c
      · have hle : (B i).card ≤ 1 := (hi₀_max i (Finset.mem_univ i)).trans ht
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (s.partition.ne_empty hA))
        omega
      · exact h1c
    · push Not at ht; have hrel := sum_card_parts_choose_two_eq hreach hsum_e
      have hsum_ge : ∑ i : Fin k, (B i).card.choose 2 ≤ ∑ c : Fin k, s.rem c := by
        rw [← hrel]; have h1 : ∑ i : Fin k, (B i).card.choose 2 =
            ∑ A ∈ Finset.univ.image B, A.card.choose 2 :=
          (Finset.sum_image (f := fun A : Finset (Fin n) ↦ A.card.choose 2) fun i _ j _ heq ↦ by
            by_contra hne; exact hB_inj i j hne heq).symm
        exact h1 ▸ Finset.sum_le_sum_of_subset fun A hA ↦ by
          rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact hB_mem i
      have hsub_le : ∀ m : ℕ, m ≤ (m + 1).choose 2 := fun m ↦ by
        have h2c := two_mul_choose_two (m + 1)
        have hmul : 2 * m ≤ (m + 1) * m := by have : m ≤ m * m := Nat.le_mul_self m; nlinarith
        rw [Nat.add_sub_cancel] at h2c; omega
      have hchoose_ge : (t - 1) + (k - 1) * (t - 2) ≤ ∑ i : Fin k, (B i).card.choose 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (B i).card.choose 2) (Finset.mem_univ i₀)]
        have ht_ge : t - 1 ≤ t.choose 2 := by
          simpa [show (t - 1) + 1 = t by omega] using hsub_le (t - 1)
        have hother_ge : ∀ j ∈ Finset.univ.erase i₀, t - 2 ≤ (B j).card.choose 2 := fun j _ ↦ by
          have h1 : t - 1 ≤ (B j).card := by have := hB_bal i₀ j; omega
          have h2 : t - 2 ≤ (t - 1).choose 2 := by
            simpa [show (t - 2) + 1 = t - 1 by omega] using hsub_le (t - 2)
          exact h2.trans (Nat.choose_le_choose 2 h1)
        have hconst : ∑ _j ∈ Finset.univ.erase i₀, (t - 2) = (k - 1) * (t - 2) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        exact Nat.add_le_add ht_ge (hconst ▸ Finset.sum_le_sum hother_ge)
      have hpigeon : ∃ col : Fin k, t - 1 ≤ s.rem col := by
        by_contra hnot; push Not at hnot
        have hsum_lt : ∑ c : Fin k, s.rem c ≤ k * (t - 2) := by
          simpa [Finset.sum_const, smul_eq_mul] using
            Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
              (by have := hnot c; omega : s.rem c ≤ t - 2)
        have hid : (t - 1) + (k - 1) * (t - 2) = k * (t - 2) + 1 := by
          zify [P.k_pos, show 1 ≤ t from by omega, show 2 ≤ t from ht]; ring
        omega
      obtain ⟨col, hcol⟩ := hpigeon
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (B i₀).card)
      have herase_card : ((B i₀).erase v).card = t - 1 := Finset.card_erase_of_mem hv
      have hhalf : ({v} : Finset (Fin n)).card ≤ (B i₀).card / 2 := by
        simp only [Finset.card_singleton]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      obtain ⟨s', hstep⟩ := StandardStep.exists_next s (B i₀) {v} ((B i₀).erase v) col
        (hB_mem i₀) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v (B i₀)))
        (Finset.insert_erase hv) (by simp) hhalf
        (by rw [Finset.card_singleton, one_mul, herase_card]; exact hcol)
      let B' := Function.update B i₀ ((B i₀).erase v)
      have hM_lt : ∑ i : Fin k, (B' i).card < M := by
        have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, (B' i).card =
            ∑ i ∈ Finset.univ.erase i₀, (B i).card := Finset.sum_congr rfl
          fun i hi ↦ congrArg Finset.card (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ B)
        rw [← hM, ← Finset.add_sum_erase Finset.univ (fun i ↦ (B i).card) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ (B' i).card) (Finset.mem_univ i₀), hsum_eq]
        have hB'i0 : (B' i₀).card = t - 1 := by simp only [B', Function.update_self, herase_card]
        omega
      have hdisj_erase : ∀ j, j ≠ i₀ → (B i₀).erase v ≠ B j := fun j hne heq ↦
        not_subset_of_disjoint_part (hB_mem j)
          (s.partition.disjoint (hB_mem i₀) (hB_mem j) (hB_inj i₀ j hne.symm))
          (heq ▸ Finset.erase_subset v _)
      refine ih _ hM_lt s' B' rfl (hreach.trans (stepReachableOn_to_stepReachable
        (StepReachableOn.single (M := none) hstep (Finset.subset_univ _) (Finset.mem_univ col)
          fun _ h ↦ by cases h))) ?_ ?_ ?_ ?_
      · intro i; by_cases hi : i = i₀
        · subst hi; simp only [B', Function.update_self]; exact standardStep_mem_right hstep
        · simp only [B', Function.update_of_ne hi]
          exact standardStep_mem_of_ne hstep (hB_mem i) (hB_inj i i₀ hi)
      · intro i j hij heq; dsimp only [B'] at heq
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · exact hij (hi.trans hj.symm)
        · rw [hi, Function.update_self, Function.update_of_ne hj] at heq
          exact hdisj_erase j hj heq
        · rw [hj, Function.update_self, Function.update_of_ne hi] at heq
          exact hdisj_erase i hi heq.symm
        · rw [Function.update_of_ne hi, Function.update_of_ne hj] at heq; exact hB_inj i j hij heq
      · intro A hA; rw [standardStep_parts_eq hstep] at hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Or.inr (by simp)
        · rcases Finset.mem_insert.mp hA with rfl | hA
          · exact Or.inl ⟨i₀, Function.update_self i₀ _ B⟩
          · rcases hB_cover A (Finset.mem_erase.mp hA).2 with ⟨i, rfl⟩ | h1c
            · exact Or.inl ⟨i, Function.update_of_ne
                (fun heq ↦ (Finset.mem_erase.mp hA).1 (congrArg B heq)) _ B⟩
            · exact Or.inr h1c
      · intro i j
        have hi_le : (B' i).card ≤ t := by
          by_cases hi : i = i₀
          · subst hi; simp only [B', Function.update_self, herase_card]; omega
          · simp only [B', Function.update_of_ne hi]; exact hi₀_max i (Finset.mem_univ i)
        have hj_ge : t - 1 ≤ (B' j).card := by
          by_cases hj : j = i₀
          · subst hj; simp only [B', Function.update_self, herase_card]; exact le_rfl
          · simp only [B', Function.update_of_ne hj]; have := hB_bal i₀ j; omega
        omega
private lemma exists_standardColoring_of_largeParams {k : ℕ} (P : LargeParams k)
    {n : ℕ} (hn : targetN k ≤ n) {e : Fin k → ℕ} (he : IsNGoodSequence n k e) :
    ∃ s_final : ColoringState n k,
      s_final.IsComplete ∧ StepReachable (ColoringState.init n k e) s_final := by
  have hsum_e : ∑ j : Fin k, e j = n.choose 2 := isNGoodSequence_iff.mp he
  obtain ⟨S1⟩ := init_and_stage1 P hn he
  obtain ⟨R2⟩ : Nonempty (Stage2Result P n e S1.partsR) := by
    by_cases hcase1 : (0.1 : ℝ) * ((targetN k).choose 2 : ℝ) ≤
        ∑ j ∈ largeRemColors P S1.s₁, (S1.s₁.rem j : ℝ)
    · exact stage2_case1 P S1 hcase1
    · push Not at hcase1; exact stage2_case2 P hsum_e S1 hcase1
  obtain ⟨s₄, hreach₄, hpartsR₄, hpartsC₄, hcover₄⟩ := stage3_reduce_A_end P hsum_e R2
  obtain ⟨s₅, hreach₅, hpartsR₅, hcover₅⟩ := stage3_clear_partsC P hsum_e S1.partsR R2.partsC
    R2.hdisj_RC s₄ hreach₄ hpartsR₄ hpartsC₄ hcover₄
  exact stage3_clear_partsR P hsum_e S1.partsR S1.hpartsR_card s₅ hreach₅ hpartsR₅ hcover₅

/-! ### 7. Main Public Theorems -/

/-- Upper bound for `posDegeneracy H = 2`: for all sufficiently large `k`,
`rainbowColorThreshold H k ≤ Nat.floor (5000000 * k^(3/2) / (Real.log k)^(1/2))`. -/
theorem degen2_threshold_upper {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : posDegeneracy H = 2) :
    ∀ᶠ k : ℕ in Filter.atTop,
      rainbowColorThreshold H k ≤
        ((Nat.floor ((5000000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) /
          (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) : ℕ) : ℕ∞) := by
  have hH_deg : 2 ≤ H.degeneracy := ((posDegeneracy_eq_iff_degeneracy_eq le_rfl).mp hdeg).ge
  filter_upwards [eventually_large_k_params] with k ⟨P⟩
  change rainbowColorThreshold H k ≤ ((targetN k : ℕ) : ℕ∞)
  rw [rainbowColorThreshold_le_iff, realizesAllDistributions_def]; intro n hn e he
  obtain ⟨s_final, hs_final, hreach⟩ := exists_standardColoring_of_largeParams P hn he
  refine ⟨s_final.toTopEdgeLabeling hs_final, ?_, ?_⟩
  · rw [hasColorDistribution_iff]
    exact fun j ↦
      s_final.toTopEdgeLabeling_filter_card hs_final hreach (isNGoodSequence_iff.mp he) j
  · rw [isRainbowFree_def]
    exact isRainbowFree_of_isStandardColoring ⟨s_final, hs_final, hreach, rfl⟩ H hH_deg

/-- Finiteness of `rainbowColorThreshold H k` for every `k : ℕ` when `posDegeneracy H = 2`. -/
theorem degen2_finite {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : posDegeneracy H = 2) (k : ℕ) :
    rainbowColorThreshold H k ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hle : rainbowColorThreshold H 0 ≤ ((2 : ℕ) : ℕ∞) := by
      rw [rainbowColorThreshold_le_iff, realizesAllDistributions_def]; intro n hn e he
      rw [isNGoodSequence_iff] at he
      have h0 : ∑ i : Fin 0, e i = 0 := by simp
      have h1 : 1 ≤ n.choose 2 := by simpa using Nat.choose_le_choose 2 hn
      omega
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle
  · obtain ⟨K, hle, hK⟩ :=
      ((Filter.eventually_ge_atTop k).and (degen2_threshold_upper hdeg)).exists
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      ((rainbowColorThreshold_mono_colors H hk hle).trans hK)

/-- Asymptotic `O(k^(3/2) / (Real.log k)^(1/2))` upper bound on
`(rainbowColorThreshold H k).toNat` when `posDegeneracy H = 2`. -/
theorem degen2_isBigO {W : Type*} [Finite W] {H : SimpleGraph W}
    (hdeg : posDegeneracy H = 2) :
    (fun k : ℕ ↦ ((rainbowColorThreshold H k).toNat : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨5000000, ?_⟩
  filter_upwards [degen2_threshold_upper hdeg, eventually_large_k_params] with k hle ⟨P⟩
  have hne : rainbowColorThreshold H k ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hm_le : m ≤ targetN k := by
    change rainbowColorThreshold H k ≤ ((targetN k : ℕ) : ℕ∞) at hle
    rw [← hm, Nat.cast_le] at hle; exact hle
  have htoNat : (rainbowColorThreshold H k).toNat = m := by rw [← hm]; rfl
  have hm_real : ((rainbowColorThreshold H k).toNat : ℝ) ≤ nReal k := by
    rw [htoNat]
    exact (by exact_mod_cast hm_le : (m : ℝ) ≤ (targetN k : ℝ)).trans
      (P.targetN_le.trans_eq P.nReal_eq.symm)
  have hg_nonneg : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (k : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast P.k_pos
    have hlog_pos : 0 < Real.log (k : ℝ) := by rw [← P.hu_pow]; exact pow_pos P.hu_pos 4
    positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nonneg]
  rwa [nReal, mul_div_assoc] at hm_real

/-- Gyárfás-Pálvölgyi-Patkós-Wales theorem: for every `k ≥ 2`, there exists `N` such that for
all `n ≥ N` and every `n`-good sequence `e : Fin k → ℕ`, there exists a Gallai `k`-colouring of
`K_n` with colour distribution `e`. -/
theorem gppw_theorem (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ e : Fin k → ℕ, IsNGoodSequence n k e →
      ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        HasColorDistribution c e ∧ c.IsGallaiColoring := by
  obtain ⟨K, hle, hK⟩ :=
    ((Filter.eventually_ge_atTop k).and (degen2_threshold_upper posDegeneracy_witnesses.1)).exists
  have hmono : rainbowColorThreshold (⊤ : SimpleGraph (Fin 3)) k ≤
      ((Nat.floor ((5000000 : ℝ) * (K : ℝ) ^ ((3 : ℝ) / 2) /
        (Real.log (K : ℝ)) ^ ((1 : ℝ) / 2)) : ℕ) : ℕ∞) :=
    (rainbowColorThreshold_mono_colors (⊤ : SimpleGraph (Fin 3)) (by omega) hle).trans hK
  obtain ⟨N, _, hN⟩ := exists_eq_of_rainbowColorThreshold_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hmono)
  rw [realizesAllDistributions_def] at hN; refine ⟨N, fun n hn e he ↦ ?_⟩
  obtain ⟨c, hdist, hrf⟩ := hN n hn e he
  exact ⟨c, hdist, isRainbowFree_top_three_iff_isGallaiColoring.mp hrf⟩

end Papers.arxiv_2309_05606
