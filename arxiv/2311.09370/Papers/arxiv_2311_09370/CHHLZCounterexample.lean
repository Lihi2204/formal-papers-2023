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

public import CslibFrontier.Probability.Resilience
public import Papers.arxiv_2311_09370.Defs
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the CHHLZ Conjecture (`arXiv:2311.09370`, Section 2)

This module formalizes Section 2 of Ivanov, Pavlovic, and Viola,
*"On correlation bounds against polynomials"* (`arXiv:2311.09370`):

* Definition 10 (`corr_may17.tex:736-741`): `tribesWidth n`, `tribesBool n`, and `tribesPoly n`,
  instantiating Ben-Or and Linial's read-once monotone DNF `TRIBES` on arbitrary `n` bits via
  `Cslib.BitString.tribes` with width `w = ⌊log₂ n⌋ - ⌊log₂ ⌊log₂ n⌋⌋ - 1` so that
  `|𝔼_x[TRIBES(x)] - 1/2| ≤ O(log n) / n`.
* Lemma 11 (`\label{lem:tribes-resilient}`, `corr_may17.tex:749-755`): for any `S ⊆ [n]` of size
  `|S| ≤ c · n / log² n`, `ℙ_{x^{\overline{S}}}[TRIBES(x) not fixed] ≤ 1/2 + o(1)` (and in fact
  `ℙ_{x^{\overline{S}}}[TRIBES(x) fixed to 1] ≥ 1/2 - o(1)`).
* Lemma 12 (`\label{cor:lem-degree-resilient}`, `corr_may17.tex:774-780`): Razborov low-degree
  approximation of `TRIBES` by an `O(log n)`-degree polynomial `p` over `𝔽₂` achieving
  `𝔼_x[e(TRIBES(x)) e(p(x))] ≥ 1/2 + 1/4`.
* Theorem 9 (`\label{thm:counterex-CHLLZ}`, `corr_may17.tex:727-731`): existence of a degree-
  `O(log n)` polynomial `p` over `𝔽₂` with `localCorrelation S (polySign p) ≥ Ω(1)` for every
  `S ⊆ [n]` of size `≤ c · n / log² n`, together with `not_chhlzConjecture : ¬ CHHLZConjecture`
  refuting Conjecture 8.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Cslib.Circuits.Boolean.Smolensky Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Definition 10: `TRIBES` on `n` bits (`corr_may17.tex:736-741`) -/

/-- Term width `w(n) = ⌊log₂ n⌋ - ⌊log₂ ⌊log₂ n⌋⌋ - 1` for `TRIBES` on `n` bits
(`corr_may17.tex:740`). -/
def tribesWidth (n : ℕ) : ℕ :=
  Nat.log 2 n - Nat.log 2 (Nat.log 2 n) - 1

private lemma tribesWidth_pos {n : ℕ} (hn : 16 ≤ n) : 1 ≤ tribesWidth n := by
  unfold tribesWidth
  set k := Nat.log 2 n
  have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn)
  set ℓ := Nat.log 2 k
  have h2ℓ_le_k : 2 ^ ℓ ≤ k := Nat.pow_log_le_self 2 (by omega)
  -- For `ℓ ≥ 2`, `ℓ + 2 ≤ 2 ^ ℓ ≤ k`.
  have hℓ2 : 2 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hk4)
  have hgap : ℓ + 2 ≤ 2 ^ ℓ := by
    obtain ⟨m, hℓm⟩ := Nat.exists_eq_add_of_le hℓ2
    rw [hℓm]
    clear hk4 h2ℓ_le_k hℓ2 hℓm k ℓ
    induction m with
    | zero => decide
    | succ m ih =>
      rw [← add_assoc, pow_succ]
      omega
  omega

private lemma tribesWidth_le_log {n : ℕ} : tribesWidth n ≤ Nat.log 2 n := by
  unfold tribesWidth
  omega

private lemma tribesSize_mul_tribesWidth_le {n : ℕ} (hn : 16 ≤ n) :
    tribesSize (tribesWidth n) * tribesWidth n ≤ n := by
  set k := Nat.log 2 n
  set ℓ := Nat.log 2 k
  set w := tribesWidth n
  have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn)
  have hw_pos : 1 ≤ w := tribesWidth_pos hn
  have hℓ_lt : k < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hw_le_k : w ≤ k := tribesWidth_le_log
  have hw_lt : w < 2 ^ (ℓ + 1) := hw_le_k.trans_lt hℓ_lt
  have hs_lt : tribesSize w < 2 ^ w := tribesSize_lt_two_pow w
  have hsum : w + (ℓ + 1) = k := by
    have h2ℓ : 2 ^ ℓ ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hℓ_le : ℓ + 1 ≤ k := by
      have := Nat.lt_two_pow_self (n := ℓ)
      omega
    have hw_eq : w = k - ℓ - 1 := rfl
    rw [hw_eq]
    omega
  calc
    tribesSize w * w ≤ 2 ^ w * 2 ^ (ℓ + 1) :=
      Nat.mul_le_mul hs_lt.le hw_lt.le
    _ = 2 ^ k := by rw [← pow_add, hsum]
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

private lemma two_inv_pow_tribesWidth_le {n : ℕ} (hn : 16 ≤ n) :
    (2⁻¹ : ℝ) ^ tribesWidth n ≤ 4 * (Nat.log 2 n : ℝ) / n := by
  set k := Nat.log 2 n
  set ℓ := Nat.log 2 k
  set w := tribesWidth n
  have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn)
  have hsum : w + (ℓ + 1) = k := by
    have h2ℓ : 2 ^ ℓ ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hℓ_le : ℓ + 1 ≤ k := by
      have := Nat.lt_two_pow_self (n := ℓ)
      omega
    have hw_eq : w = k - ℓ - 1 := rfl
    rw [hw_eq]
    omega
  have hn_lt : n < 2 * 2 ^ k := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rwa [pow_succ'] at this
  have h2ℓ_le : 2 ^ (ℓ + 1) ≤ 2 * k := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hn_le : n ≤ 4 * k * 2 ^ w := by
    calc
      n ≤ 2 * 2 ^ k := hn_lt.le
      _ = 2 * (2 ^ w * 2 ^ (ℓ + 1)) := by rw [← pow_add, hsum]
      _ ≤ 2 * (2 ^ w * (2 * k)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h2ℓ_le)
      _ = 4 * k * 2 ^ w := by ring
  have hn_real : (n : ℝ) ≤ 4 * (k : ℝ) * (2 : ℝ) ^ w := by exact_mod_cast hn_le
  rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Definition 10 (`TRIBES` Boolean function)** (`corr_may17.tex:736-741`): read-once monotone
DNF on `n` bits evaluating `Cslib.BitString.tribes w (tribesSize w)` on the first `s * w ≤ n`
variables (`n ≥ 16`, and `false` for `n < 16`). -/
noncomputable def tribesBool (n : ℕ) : Cslib.BooleanFunction n :=
  if hn : 16 ≤ n then
    let w := tribesWidth n
    let s := tribesSize w
    fun x ↦ tribes w s (fun j ↦ x (Fin.castLE (tribesSize_mul_tribesWidth_le hn) j))
  else
    fun _ ↦ false

/-- `TRIBES` viewed as an `𝔽₂`-valued function `{0, 1}^n → ZMod 2`. -/
noncomputable def tribesPoly (n : ℕ) : BoolPoly n :=
  fun x ↦ bitVal (ZMod 2) (tribesBool n x)

private lemma polySign_tribesPoly (n : ℕ) (x : Cslib.BitString n) :
    polySign (tribesPoly n) x = signVal (tribesBool n x) := by
  rw [polySign_apply]
  unfold tribesPoly
  cases tribesBool n x <;> simp [bitVal_false, bitVal_true, signVal_false, signVal_true]

private lemma expect_comp_castLE {m n : ℕ} (hmn : m ≤ n) (g : Cslib.BitString m → ℝ) :
    (𝔼 x : Cslib.BitString n, g (fun j ↦ x (Fin.castLE hmn j))) = 𝔼 y : Cslib.BitString m, g y := by
  have heq : m + (n - m) = n := Nat.add_sub_of_le hmn
  let σ : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso heq).toEquiv
  let e : (Fin m ⊕ Fin (n - m) → Bool) ≃ Cslib.BitString n :=
    σ.arrowCongr (Equiv.refl Bool)
  rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl)]
  have hσ : ∀ j : Fin m, Fin.castLE hmn j = σ (Sum.inl j) := fun j ↦ by
    ext; simp [σ]
  have hproj : ∀ z : Fin m ⊕ Fin (n - m) → Bool,
      (fun j : Fin m ↦ e z (Fin.castLE hmn j)) = fun j : Fin m ↦ z (Sum.inl j) := by
    intro z
    funext j
    rw [hσ j]
    change z (σ.symm (σ (Sum.inl j))) = z (Sum.inl j)
    rw [σ.symm_apply_apply]
  simp_rw [hproj]
  rw [Fintype.expect_sumElim]
  simp

/-- Balance property of `tribesBool n` (`corr_may17.tex:739`): for `n ≥ 16`,
`|𝔼_x[TRIBES(x)] - 1 / 2| ≤ 4 * log₂ n / n` (and `|𝔼_x[e(TRIBES(x))]| ≤ 8 * log₂ n / n`). -/
theorem abs_expect_tribesBool_sub_half_le {n : ℕ} (hn : 16 ≤ n) :
    |(𝔼 x : Cslib.BitString n, bitVal ℝ (tribesBool n x)) - 1 / 2| ≤
      4 * (Nat.log 2 n : ℝ) / n := by
  unfold tribesBool
  rw [dite_eq_left hn]
  rw [expect_comp_castLE (tribesSize_mul_tribesWidth_le hn)
    (fun y ↦ bitVal ℝ (tribes (tribesWidth n) (tribesSize (tribesWidth n)) y))]
  exact (abs_expect_bitVal_tribes_sub_half_le
    (one_div_two_le_pow_tribesSize (tribesWidth n))
    (pow_tribesSize_add_one_lt_one_div_two (tribesWidth n))).trans
    (two_inv_pow_tribesWidth_le hn)

private lemma abs_expect_polySign_tribesPoly_le {n : ℕ} (hn : 16 ≤ n) :
    |𝔼 x : Cslib.BitString n, polySign (tribesPoly n) x| ≤ 8 * (Nat.log 2 n : ℝ) / n := by
  have hrel : ∀ x : Cslib.BitString n,
      polySign (tribesPoly n) x = 1 - 2 * bitVal ℝ (tribesBool n x) := fun x ↦ by
    rw [polySign_tribesPoly, signVal_eq_one_sub_two_mul_bitVal]
  simp_rw [hrel]
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  have hbal := abs_expect_tribesBool_sub_half_le hn
  have hrew : (1 : ℝ) - 2 * (𝔼 x : Cslib.BitString n, bitVal ℝ (tribesBool n x)) =
      -2 * ((𝔼 x : Cslib.BitString n, bitVal ℝ (tribesBool n x)) - 1 / 2) := by ring
  rw [hrew, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |(𝔼 x : Cslib.BitString n, bitVal ℝ (tribesBool n x)) - 1 / 2|
        ≤ 2 * (4 * (Nat.log 2 n : ℝ) / n) := by linarith
    _ = 8 * (Nat.log 2 n : ℝ) / n := by ring

/-! ### Lemma 11 (`\label{lem:tribes-resilient}`, `corr_may17.tex:749-770`) -/

/-- Event that `tribesBool n` is fixed to `true` across the entire `S`-subcube through `x`. -/
def TribesFixedToTrue {n : ℕ} (S : Finset (Fin n)) (x : Cslib.BitString n) : Prop :=
  ∀ y : Cslib.BitString n, tribesBool n (S.piecewise y x) = true

noncomputable instance instDecidablePredTribesFixedToTrue {n : ℕ} (S : Finset (Fin n)) :
    DecidablePred (TribesFixedToTrue S) :=
  fun x ↦
    decidable_of_iff (∀ y : Cslib.BitString n, tribesBool n (S.piecewise y x) = true)
      (by unfold TribesFixedToTrue; rfl)

/-- Explicit quantitative bound underlying Lemma 11 (`corr_may17.tex:763-769`): for `n ≥ 16` and
any `S ⊆ Fin n` with `(1 + #S) * 2⁻¹ ^ w < 1`, the probability that `tribesBool n` is fixed to
`true` outside `S` is at least `1 - 1 / (2 * (1 - (#S + 1) * 2⁻¹ ^ w))`, and the probability that
`tribesBool n` is undetermined (`IsUndetermined S (tribesBool n) x`) is at most
`1 / (2 * (1 - (#S + 1) * 2⁻¹ ^ w))`. -/
theorem prob_tribesBool_undetermined_le_explicit {n : ℕ} (hn : 16 ≤ n) (S : Finset (Fin n))
    (hS_small : ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n < 1) :
    (𝔼 x : Cslib.BitString n,
        if IsUndetermined S (tribesBool n) x then (1 : ℝ) else 0) ≤
      (𝔼 x : Cslib.BitString n, if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0) ∧
    (𝔼 x : Cslib.BitString n, if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0) ≤
      1 / (2 * (1 - ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n)) := by
  classical
  -- First inequality: `IsUndetermined S (tribesBool n) x → ¬ TribesFixedToTrue S x`.
  have himp : ∀ x : Cslib.BitString n,
      IsUndetermined S (tribesBool n) x → ¬ TribesFixedToTrue S x := by
    rintro x ⟨y, z, hy, hz, hne⟩ hfix
    have hy' : S.piecewise y x = y := by
      funext i
      by_cases hi : i ∈ S
      · exact piecewise_eq_of_mem S y x hi
      · rw [piecewise_eq_of_notMem S y x hi, hy i hi]
    have hz' : S.piecewise z x = z := by
      funext i
      by_cases hi : i ∈ S
      · exact piecewise_eq_of_mem S z x hi
      · rw [piecewise_eq_of_notMem S z x hi, hz i hi]
    have hfy := hfix y
    have hfz := hfix z
    rw [hy'] at hfy
    rw [hz'] at hfz
    exact hne (hfy.trans hfz.symm)
  refine ⟨expect_le_expect fun x _ ↦ by
    by_cases hu : IsUndetermined S (tribesBool n) x
    · simp [hu, himp x hu]
    · by_cases hf : TribesFixedToTrue S x <;> simp [hu, hf], ?_⟩
  -- Second inequality: count untouched tribes `U ⊆ Fin s`.
  set w := tribesWidth n
  set s := tribesSize w
  have hsw : s * w ≤ n := tribesSize_mul_tribesWidth_le hn
  let emb : Fin s × Fin w ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans ⟨Fin.castLE hsw, Fin.castLE_injective hsw⟩
  let U : Finset (Fin s) := univ.filter fun j ↦ ∀ i : Fin w, emb (j, i) ∉ S
  let hit : Finset (Fin s) := univ.filter fun j ↦ ¬ ∀ i : Fin w, emb (j, i) ∉ S
  have hpart_s : #U + #hit = s := by
    simpa [U, hit] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
        (fun j ↦ ∀ i : Fin w, emb (j, i) ∉ S)
  -- Each hit tribe contains at least one element of `S`, and tribes are disjoint, so `#hit ≤ #S`.
  have hhit_le : #hit ≤ #S := by
    have hex : ∀ j ∈ hit, ∃ i : Fin w, emb (j, i) ∈ S := by
      intro j hj
      have h := (mem_filter.mp hj).2
      push Not at h
      exact h
    choose pick hpick using hex
    refine card_le_card_of_injOn (fun j ↦ if hj : j ∈ hit then emb (j, pick j hj) else ⟨0,
      by omega⟩)
      (fun j hj ↦ by
        have hj' : j ∈ hit := mem_coe.mp hj
        dsimp only; rw [dite_eq_left hj']; exact hpick j hj') ?_
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ hit := mem_coe.mp hj₁
    have hj₂' : j₂ ∈ hit := mem_coe.mp hj₂
    dsimp only at heq
    rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
    exact (Prod.ext_iff.mp (emb.injective heq)).1
  -- If some untouched tribe `j ∈ U` is all-`true` in `x`, then `TribesFixedToTrue S x` holds.
  have hall_not_fix : ∀ x : Cslib.BitString n, ¬ TribesFixedToTrue S x →
      ∀ j ∈ U, ¬ (∀ i : Fin w, x (emb (j, i)) = true) := by
    intro x hnot j hjU hall_i
    apply hnot
    intro y
    unfold tribesBool
    rw [dite_eq_left hn, tribes_eq_true_iff]
    refine ⟨j, fun i ↦ ?_⟩
    have hnotS : emb (j, i) ∉ S := (mem_filter.mp hjU).2 i
    change (S.piecewise y x) (emb (j, i)) = true
    rw [piecewise_eq_of_notMem S y x hnotS]
    exact hall_i i
  -- Bound indicator by product over tribes of `g j`.
  let g : Fin s → (Fin w → Bool) → ℝ := fun j z ↦
    if j ∈ U then (if ∀ i : Fin w, z i = true then 0 else 1) else 1
  have hpt_le : ∀ x : Cslib.BitString n,
      (if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0) ≤
        ∏ j : Fin s, g j (fun i ↦ x (Fin.castLE hsw (finProdFinEquiv (j, i)))) := by
    intro x
    by_cases hnf : ¬ TribesFixedToTrue S x
    · rw [ite_eq_left hnf]
      have h1 : ∀ j : Fin s,
          g j (fun i ↦ x (Fin.castLE hsw (finProdFinEquiv (j, i)))) = 1 := by
        intro j
        dsimp only [g]
        by_cases hjU : j ∈ U
        · have hnot_all : ¬ ∀ i : Fin w, x (Fin.castLE hsw (finProdFinEquiv (j, i))) = true :=
            hall_not_fix x hnf j hjU
          rw [ite_eq_left hjU, ite_eq_right hnot_all]
        · rw [ite_eq_right hjU]
      simp [h1]
    · rw [ite_eq_right hnf]
      refine prod_nonneg fun j _ ↦ ?_
      dsimp only [g]
      split_ifs <;> norm_num
  have hexp_g :
      (𝔼 x : Cslib.BitString n,
          ∏ j : Fin s, g j (fun i ↦ x (Fin.castLE hsw (finProdFinEquiv (j, i))))) =
        (1 - (2⁻¹ : ℝ) ^ w) ^ #U := by
    have hproj := expect_comp_castLE hsw
      (fun u : Cslib.BitString (s * w) ↦ ∏ j : Fin s, g j (fun i ↦ u (finProdFinEquiv (j, i))))
    rw [hproj, expect_prod_tribe]
    have hfactor : ∀ j : Fin s,
        (𝔼 z : Fin w → Bool, g j z) = if j ∈ U then 1 - (2⁻¹ : ℝ) ^ w else 1 := by
      intro j
      dsimp only [g]
      by_cases hjU : j ∈ U
      · simp only [hjU, ↓reduceIte]
        have hsub : ∀ z : Fin w → Bool,
            (if ∀ i : Fin w, z i = true then (0 : ℝ) else 1) =
              1 - (∏ i : Fin w, bitVal ℝ (z i)) := fun z ↦ by
          by_cases hz : ∀ i : Fin w, z i = true
          · simp [hz, bitVal_true]
          · obtain ⟨i, hi⟩ := not_forall.mp hz
            rw [ite_eq_right hz, prod_eq_zero (mem_univ i)
              (by simp [Bool.eq_false_iff.mpr hi, bitVal_false]), sub_zero]
        simp_rw [hsub]
        rw [expect_sub_distrib, Fintype.expect_const,
          ← Fintype.prod_expect (fun _ : Fin w ↦ fun b : Bool ↦ bitVal ℝ b)]
        have hb : ∀ _i : Fin w, (𝔼 b : Bool, bitVal ℝ b) = 2⁻¹ := fun _ ↦ by
          rw [Fintype.expect_bool, bitVal_false, bitVal_true]
          norm_num
        rw [prod_congr rfl fun i _ ↦ hb i, prod_const, card_univ, Fintype.card_fin]
      · simp [hjU]
    simp_rw [hfactor]
    rw [← prod_filter_mul_prod_filter_not univ (fun j : Fin s ↦ j ∈ U)]
    have h1 : (∏ j ∈ univ.filter (fun j ↦ j ∈ U), (if j ∈ U then 1 - (2⁻¹ : ℝ) ^ w else 1)) =
        (1 - (2⁻¹ : ℝ) ^ w) ^ #U := by
      have hcongr : (∏ j ∈ univ.filter (fun j ↦ j ∈ U),
          (if j ∈ U then 1 - (2⁻¹ : ℝ) ^ w else 1)) =
          ∏ _j ∈ U, (1 - (2⁻¹ : ℝ) ^ w) := by
        rw [filter_mem_eq_inter, univ_inter]
        exact prod_congr rfl fun j hj ↦ ite_eq_left hj
      rw [hcongr, prod_const]
    have h2 : (∏ j ∈ univ.filter (fun j ↦ j ∉ U), (if j ∈ U then 1 - (2⁻¹ : ℝ) ^ w else 1)) =
        1 := prod_eq_one fun j hj ↦ ite_eq_right (mem_filter.mp hj).2
    rw [h1, h2, mul_one]
  -- Combine `(1 - 2⁻¹^w)^#U * (1 - 2⁻¹^w)^(#S + 1) ≤ (1 - 2⁻¹^w)^(s + 1) < 1 / 2`.
  have hbase0 : 0 ≤ 1 - (2⁻¹ : ℝ) ^ w :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hbase1 : 1 - (2⁻¹ : ℝ) ^ w ≤ 1 := sub_le_self 1 (by positivity)
  have hexp_ge : s + 1 ≤ #U + (#S + 1) := by omega
  have hprod_pow :
      (1 - (2⁻¹ : ℝ) ^ w) ^ #U * (1 - (2⁻¹ : ℝ) ^ w) ^ (#S + 1) ≤ 1 / 2 := by
    rw [← pow_add]
    exact (pow_le_pow_of_le_one hbase0 hbase1 hexp_ge).trans
      (pow_tribesSize_add_one_lt_one_div_two w).le
  -- Bernoulli's inequality: `1 - (#S + 1) * 2⁻¹ ^ w ≤ (1 - 2⁻¹ ^ w) ^ (#S + 1)`.
  have hbern : 1 - ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ w ≤ (1 - (2⁻¹ : ℝ) ^ w) ^ (#S + 1) := by
    have hb := one_add_mul_le_pow (a := -(2⁻¹ : ℝ) ^ w)
      (by linarith [pow_le_one₀ (n := w) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)])
      (#S + 1)
    push_cast at hb
    convert hb using 1; ring
  have hden_pos : 0 < 1 - ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ w := by linarith
  calc
    (𝔼 x : Cslib.BitString n, if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0)
        ≤ 𝔼 x : Cslib.BitString n,
            ∏ j : Fin s, g j (fun i ↦ x (Fin.castLE hsw (finProdFinEquiv (j, i)))) :=
          expect_le_expect fun x _ ↦ hpt_le x
    _ = (1 - (2⁻¹ : ℝ) ^ w) ^ #U := hexp_g
    _ ≤ 1 / (2 * (1 - ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ w)) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : (1 - (2⁻¹ : ℝ) ^ w) ^ #U * (1 - ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ w) ≤
              (1 - (2⁻¹ : ℝ) ^ w) ^ #U * (1 - (2⁻¹ : ℝ) ^ w) ^ (#S + 1) :=
            mul_le_mul_of_nonneg_left hbern (pow_nonneg hbase0 _)
          linarith

private lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.log_exp (1 / 2)]
  exact Real.log_lt_log (Real.exp_pos _) exp_half_lt_two

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log two_pos (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private lemma log_sq_le_self_of_ge_sixteen {n : ℕ} (hn16 : 16 ≤ n) :
    (Real.log n) ^ 2 ≤ (n : ℝ) := by
  have hsq_pos : 0 < Real.sqrt n / 2 := by positivity
  have hub := Real.log_le_sub_one_of_pos hsq_pos
  rw [Real.log_div (by positivity) two_ne_zero, Real.log_sqrt (by positivity)] at hub
  have hlog_sqrt : Real.log n ≤ Real.sqrt n := by linarith [log_two_lt_one]
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc
    (Real.log n) ^ 2 ≤ (Real.sqrt n) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_sqrt 2
    _ = (n : ℝ) := Real.sq_sqrt (by positivity)

/-- **Lemma 11** (`corr_may17.tex:749-755`): for any constant
`C > 0` and any `ε > 0`, for all sufficiently large `n` and any `S ⊆ Fin n` with
`#S ≤ C * n / (Real.log n) ^ 2`, the probability that `tribesBool n` is undetermined outside `S` is
at most `1 / 2 + ε`. -/
theorem tribes_resilient (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset (Fin n),
      (#S : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ 2 →
        (𝔼 x : Cslib.BitString n,
            if IsUndetermined S (tribesBool n) x then (1 : ℝ) else 0) ≤ 1 / 2 + ε := by
  let δ : ℝ := min (1 / 2) (2 * ε / (1 + 2 * ε))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  let K : ℝ := (4 * C + 4) / Real.log 2
  have hK_pos : 0 < K := div_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 16 ≤ N₀ ∧ K / δ < Real.log N₀ := by
    let m : ℕ := max 16 (Nat.ceil (Real.exp (K / δ + 1)))
    refine ⟨m, le_max_left _ _, ?_⟩
    have hm_ge : Real.exp (K / δ + 1) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 16 _)
    have hlog : K / δ + 1 ≤ Real.log m := by
      rw [← Real.log_exp (K / δ + 1)]
      exact Real.log_le_log (Real.exp_pos _) hm_ge
    linarith
  refine ⟨N₀, fun n hn S hS ↦ ?_⟩
  have hn16 : 16 ≤ n := hN₀.1.trans hn
  have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast (by linarith [hN₀.1] : 0 < N₀)
  have hlog_ge : Real.log N₀ ≤ Real.log n := Real.log_le_log hN₀_pos (by exact_mod_cast hn)
  have hlog_pos : 1 < Real.log n := by
    have hexp1_lt16 : Real.exp 1 < 16 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [exp_half_lt_two, Real.exp_pos (1 / 2 : ℝ)]
    have hlog16 : 1 < Real.log 16 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt16
    exact hlog16.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn16))
  have hlog2_le : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_pow
    rwa [le_div_iff₀ (Real.log_pos (by norm_num))]
  have hprod_le_δ : ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n ≤ δ := by
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [log_sq_le_self_of_ge_sixteen hn16])
    calc
      ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n
          ≤ ((C + 1) * (n : ℝ) / (Real.log n) ^ 2) *
              (4 * (Real.log n / Real.log 2) / n) := by
            refine mul_le_mul ?_
              ((two_inv_pow_tribesWidth_le hn16).trans (by gcongr))
              (by positivity) (by positivity)
            have hsplit : (C + 1) * (n : ℝ) / (Real.log n) ^ 2 =
                C * (n : ℝ) / (Real.log n) ^ 2 + (n : ℝ) / (Real.log n) ^ 2 := by ring
            linarith
      _ = K / Real.log n := by
            dsimp only [K]
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            have hl_ne : Real.log n ≠ 0 := by positivity
            have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            field_simp [hn_ne, hl_ne, hl2_ne]
      _ ≤ δ := by
            rw [div_le_iff₀ (by linarith)]
            have hlt : K < Real.log N₀ * δ := (div_lt_iff₀ hδ_pos).mp hN₀.2
            nlinarith [hδ_pos]
  have hlt1 : ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n < 1 :=
    hprod_le_δ.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨h1, h2⟩ := prob_tribesBool_undetermined_le_explicit hn16 S hlt1
  refine h1.trans (h2.trans ?_)
  have hδ_le : δ ≤ 2 * ε / (1 + 2 * ε) := min_le_right _ _
  have hpos1 : 0 < 1 - 2 * ε / (1 + 2 * ε) := by
    have : 2 * ε / (1 + 2 * ε) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  calc
    1 / (2 * (1 - ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n))
        ≤ 1 / (2 * (1 - 2 * ε / (1 + 2 * ε))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    _ = 1 / 2 + ε := by
          have hne : (1 + 2 * ε : ℝ) ≠ 0 := by positivity
          field_simp [hne]
          ring

/-! ### Lemma 12 (`\label{cor:lem-degree-resilient}`, `corr_may17.tex:774-799`) -/

/-- **Lemma 12** (`corr_may17.tex:774-780`): for `n ≥ 16`,
there exists a polynomial `p : BoolPoly n` of degree at most `3 * tribesWidth n ≤ 3 * log₂ n` such
that `ℙ_x[p(x) ≠ TRIBES(x)] ≤ 1 / 8`, and hence
`𝔼_x[e(TRIBES(x)) e(p(x))] ≥ 3 / 4 = 1 / 2 + 1 / 4`. -/
theorem exists_lowDegree_approx_tribes {n : ℕ} (hn : 16 ≤ n) :
    ∃ p : BoolPoly n,
      IsDegreeLE n (3 * tribesWidth n) p ∧
      (𝔼 x : Cslib.BitString n,
          if p x ≠ tribesPoly n x then (1 : ℝ) else 0) ≤ 1 / 8 ∧
      (3 / 4 : ℝ) ≤ 𝔼 x : Cslib.BitString n, polySign (tribesPoly n) x * polySign p x := by
  classical
  set w := tribesWidth n
  set s := tribesSize w
  have hsw : s * w ≤ n := tribesSize_mul_tribesWidth_le hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Define the `s` tribe conjunctions `u x j : Bool` and their monomials `v j : BoolPoly n`.
  let termSet (j : Fin s) : Finset (Fin n) :=
    (univ : Finset (Fin w)).map
      (finProdFinEquiv.toEmbedding.trans ⟨Fin.castLE hsw, Fin.castLE_injective hsw⟩ |>
        fun e ↦ ⟨fun i ↦ e (j, i), fun i₁ i₂ h ↦ (Prod.ext_iff.mp (e.injective h)).2⟩)
  let u : Cslib.BitString n → Fin s → Bool :=
    fun x j ↦ decide (∀ i : Fin w, x (Fin.castLE hsw (finProdFinEquiv (j, i))) = true)
  let v : Fin s → BoolPoly n := fun j ↦ monomial (ZMod 2) (termSet j)
  have hv_deg : ∀ j : Fin s, v j ∈ lowDegree (ZMod 2) (Fin n) w := fun j ↦ by
    refine monomial_mem_lowDegree ?_
    simp [termSet]
  have hv_eq_u : ∀ (x : Cslib.BitString n) (j : Fin s),
      v j x = bitVal (ZMod 2) (u x j) := by
    intro x j
    dsimp only [v, u]
    rw [monomial_apply]
    have hiff : (∀ k ∈ termSet j, x k = true) ↔
        ∀ i : Fin w, x (Fin.castLE hsw (finProdFinEquiv (j, i))) = true := by
      simp [termSet]
    by_cases h : ∀ i : Fin w, x (Fin.castLE hsw (finProdFinEquiv (j, i))) = true
    · rw [ite_eq_left (hiff.mpr h), decide_eq_true h, bitVal_true]
    · rw [ite_eq_right (mt hiff.mp h), decide_eq_false h, bitVal_false]
  have htribes_eq : ∀ x : Cslib.BitString n,
      tribesPoly n x = bitVal (ZMod 2) (decide (∃ j : Fin s, u x j = true)) := by
    intro x
    unfold tribesPoly tribesBool
    rw [dite_eq_left hn]
    congr 1
    rw [Bool.eq_iff_iff, tribes_eq_true_iff, decide_eq_true_iff]
    simp only [u, decide_eq_true_eq]
    rfl
  -- Double-count `orApprox 2 T` with `ℓ = 3` across `T : Fin 3 → Finset (Fin s)`.
  let Wrong (T : Fin 3 → Finset (Fin s)) (x : Cslib.BitString n) : Prop :=
    orApprox 2 T (fun j ↦ bitVal (ZMod 2) (u x j)) ≠
      bitVal (ZMod 2) (decide (∃ j : Fin s, u x j = true))
  have havg : ∃ T : Fin 3 → Finset (Fin s),
      #(univ.filter fun x : Cslib.BitString n ↦ Wrong T x) * 2 ^ 3 ≤ 2 ^ n := by
    have hsum :
        (∑ T : Fin 3 → Finset (Fin s),
            #(univ.filter fun x : Cslib.BitString n ↦ Wrong T x) * 2 ^ 3) ≤
          ∑ _T : Fin 3 → Finset (Fin s), 2 ^ n := by
      calc
        (∑ T : Fin 3 → Finset (Fin s),
            #(univ.filter fun x : Cslib.BitString n ↦ Wrong T x) * 2 ^ 3)
            = ∑ x : Cslib.BitString n,
                #(univ.filter fun T : Fin 3 → Finset (Fin s) ↦ Wrong T x) * 2 ^ 3 := by
              simp only [card_filter, sum_mul]
              exact sum_comm
        _ ≤ ∑ _x : Cslib.BitString n, (2 ^ s) ^ 3 :=
              sum_le_sum fun x _ ↦ card_orApprox_wrong_mul_le (R := ZMod 2) (p := 2) (ℓ := 3) (u x)
        _ = ∑ _T : Fin 3 → Finset (Fin s), 2 ^ n := by
              simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_finset,
                Fintype.card_fin, Fintype.card_bool, prod_const]
              ring
    obtain ⟨T, _, hT⟩ := exists_le_of_sum_le univ_nonempty hsum
    exact ⟨T, hT⟩
  obtain ⟨T, hT⟩ := havg
  let p : BoolPoly n := fun x ↦ orApprox 2 T (fun j ↦ v j x)
  have hp_deg : IsDegreeLE n (3 * w) p := by
    have hmem := orApprox_comp_mem (R := ZMod 2) (n := n) (m := s) (ℓ := 3) 2 T hv_deg
    rw [isDegreeLE_iff]
    simpa [p] using hmem
  have herr : (𝔼 x : Cslib.BitString n, if p x ≠ tribesPoly n x then (1 : ℝ) else 0) ≤ 1 / 8 := by
    have hiff_wrong : ∀ x : Cslib.BitString n, (p x ≠ tribesPoly n x) ↔ Wrong T x := fun x ↦ by
      dsimp only [p, Wrong]
      simp_rw [hv_eq_u x, htribes_eq x]
    simp_rw [hiff_wrong]
    have hsum_card : (∑ x : Cslib.BitString n, if Wrong T x then (1 : ℝ) else 0) =
        (#(univ.filter fun x : Cslib.BitString n ↦ Wrong T x) : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [Fintype.expect_eq_sum_div_card, hsum_card, card_bitString, Nat.cast_pow,
      Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    have hT_real : (#(univ.filter fun x : Cslib.BitString n ↦ Wrong T x) : ℝ) * 8 ≤
        (2 : ℝ) ^ n := by
      exact_mod_cast hT
    linarith
  have hcorr : (3 / 4 : ℝ) ≤ 𝔼 x : Cslib.BitString n, polySign (tribesPoly n) x * polySign p x := by
    have hpt : ∀ x : Cslib.BitString n,
        polySign (tribesPoly n) x * polySign p x =
          1 - 2 * (if p x ≠ tribesPoly n x then (1 : ℝ) else 0) := by
      intro x
      rw [polySign_apply, polySign_apply]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (p x) with hp | hp <;>
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (tribesPoly n x) with ht | ht <;>
        simp [hp, ht] <;> norm_num
    simp_rw [hpt]
    rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect]
    linarith
  exact ⟨p, hp_deg, herr, hcorr⟩

/-! ### Theorem 9 and refutation of `CHHLZConjecture` -/

private lemma expect_expect_piecewise_eq {n : ℕ} (S : Finset (Fin n))
    (g : Cslib.BitString n → ℝ) :
    (𝔼 x : Cslib.BitString n, 𝔼 y : Cslib.BitString n, g (S.piecewise y x)) =
      𝔼 z : Cslib.BitString n, g z := by
  have hg_four : ∀ w : Cslib.BitString n,
      g w = ∑ T : Finset (Fin n), fourierCoeff g T * chi ℝ T w :=
    fun w ↦ (sum_fourierCoeff_mul_chi g w).symm
  conv_lhs =>
    arg 2; ext x; arg 2; ext y
    rw [hg_four (S.piecewise y x)]
  simp_rw [expect_sum_comm, ← mul_expect]
  -- Evaluate `𝔼 x, 𝔼 y, chi ℝ T (S.piecewise y x)`:
  have hchi : ∀ T : Finset (Fin n),
      (𝔼 x : Cslib.BitString n, 𝔼 y : Cslib.BitString n, chi ℝ T (S.piecewise y x)) =
        if T = ∅ then 1 else 0 := by
    intro T
    have hsplit : ∀ x y : Cslib.BitString n,
        chi ℝ T (S.piecewise y x) = chi ℝ (T ∩ S) y * chi ℝ (T \ S) x := fun x y ↦ by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal,
        ← prod_inter_mul_prod_sdiff T S]
      congr 1
      · exact prod_congr rfl fun i hi ↦ by rw [piecewise_eq_of_mem _ _ _ (mem_inter.mp hi).2]
      · exact prod_congr rfl fun i hi ↦ by rw [piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hi).2]
    simp_rw [hsplit, ← expect_mul, ← mul_expect, expect_chi]
    by_cases hT : T = ∅
    · subst hT; simp
    · rw [ite_eq_right hT]
      by_cases h1 : T ∩ S = ∅
      · have h2 : T \ S ≠ ∅ := by
          intro hdiff
          apply hT
          ext i
          by_cases hiS : i ∈ S
          · have : i ∉ T ∩ S := by simp [h1]
            simp_all
          · have : i ∉ T \ S := by simp [hdiff]
            simp_all
        simp [h1, h2]
      · simp [h1]
  simp_rw [hchi, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ ∅), fourierCoeff_empty]

/-- **Theorem 9** (`corr_may17.tex:727-731`): for any constant
`c > 0`, for all sufficiently large `n`, there exists a polynomial `p : BoolPoly n` of degree at
most `3 * log₂ n` (`= O(log n)`) such that for every `S ⊆ Fin n` of size
`|S| ≤ c · n / (Real.log n) ^ 2`, `localCorrelation S (polySign p) ≥ 1 / 400` (`= Ω(1)`). -/
theorem counterexample_chhlz (c : ℝ) (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : BoolPoly n,
      IsDegreeLE n (3 * Nat.log 2 n) p ∧
      ∀ S : Finset (Fin n),
        (#S : ℝ) ≤ c * (n : ℝ) / (Real.log n) ^ 2 →
          (1 / 400 : ℝ) ≤ localCorrelation S (polySign p) := by
  let K : ℝ := (4 * c + 4) / Real.log 2
  have hK4 : 4 ≤ K := by
    dsimp only [K]
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [log_two_lt_one]
  let N₁ : ℕ := max 256 (Nat.ceil (Real.exp (18 * K + 1)))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hn256 : 256 ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := by omega
  obtain ⟨p, hp_deg_w, hp_err, _⟩ := exists_lowDegree_approx_tribes hn16
  have hp_deg : IsDegreeLE n (3 * Nat.log 2 n) p :=
    lowDegree_mono (Nat.mul_le_mul_left 3 tribesWidth_le_log) hp_deg_w
  refine ⟨p, hp_deg, fun S hS ↦ ?_⟩
  -- Step 1: Bound `|𝔼[polySign (tribesPoly n)]| ≤ 1 / 16`.
  have hbias_T : |𝔼 x : Cslib.BitString n, polySign (tribesPoly n) x| ≤ 1 / 16 := by
    refine (abs_expect_polySign_tribesPoly_le hn16).trans ?_
    have hn_exp : Real.exp 73 ≤ (n : ℝ) := by
      have hexp_le : Real.exp 73 ≤ Real.exp (18 * K + 1) :=
        Real.exp_le_exp.mpr (by linarith)
      exact hexp_le.trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 256 _).trans hn))
    have hlog2_le : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_pow := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_pow
      rwa [le_div_iff₀ (Real.log_pos (by norm_num))]
    have hsqrt_big : 1000 ≤ Real.sqrt n := by
      have hexp6 : (7 : ℝ) ≤ Real.exp 6 := by
        linarith [Real.add_one_lt_exp (by norm_num : (6 : ℝ) ≠ 0)]
      have hexp36 : (1000 : ℝ) ^ 2 ≤ Real.exp 72 := by
        have : Real.exp 72 = (Real.exp 6) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have h7 : (1000 : ℝ) ^ 2 ≤ (7 : ℝ) ^ 12 := by norm_num
        exact h7.trans (pow_le_pow_left₀ (by norm_num) hexp6 12)
      have hn_ge : (1000 : ℝ) ^ 2 ≤ (n : ℝ) :=
        hexp36.trans ((Real.exp_le_exp.mpr (by norm_num : (72 : ℝ) ≤ 73)).trans hn_exp)
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)) ▸ Real.sqrt_le_sqrt hn_ge
    have hlog_le_2sqrt : Real.log n ≤ 2 * Real.sqrt n := by
      have hu := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n))
      rw [Real.log_sqrt (by positivity)] at hu
      linarith
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := half_lt_log_two.le
    calc
      8 * (Nat.log 2 n : ℝ) / n
          ≤ 8 * (Real.log n / Real.log 2) / n := by gcongr
      _ = 8 * (Real.log n / Real.log 2) / (Real.sqrt n * Real.sqrt n) := by
            rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n)]
      _ ≤ 8 * (2 * Real.sqrt n / (1 / 2)) / (Real.sqrt n * Real.sqrt n) := by gcongr
      _ = 32 / Real.sqrt n := by
            have hs_ne : Real.sqrt n ≠ 0 := by positivity
            field_simp [hs_ne]
            ring
      _ ≤ 32 / 1000 := by gcongr
      _ ≤ 1 / 16 := by norm_num
  -- Step 2: Bound `μ := 𝔼[polySign p] ≥ -5 / 16`.
  set μ : ℝ := 𝔼 x : Cslib.BitString n, polySign p x
  have hμ_diff : |μ - 𝔼 x : Cslib.BitString n, polySign (tribesPoly n) x| ≤ 1 / 4 := by
    have hsub : μ - (𝔼 x : Cslib.BitString n, polySign (tribesPoly n) x) =
        𝔼 x : Cslib.BitString n, (polySign p x - polySign (tribesPoly n) x) :=
      (expect_sub_distrib _ _ _).symm
    rw [hsub]
    calc
      |𝔼 x : Cslib.BitString n, (polySign p x - polySign (tribesPoly n) x)|
          ≤ 𝔼 x : Cslib.BitString n, |polySign p x - polySign (tribesPoly n) x| := by
            rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < Fintype.card _)]
            exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = 2 * 𝔼 x : Cslib.BitString n, if p x ≠ tribesPoly n x then (1 : ℝ) else 0 := by
            rw [mul_expect]
            refine expect_congr rfl fun x _ ↦ ?_
            rw [polySign_apply, polySign_apply]
            rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (p x) with hp | hp <;>
              rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (tribesPoly n x) with ht | ht <;>
              simp [hp, ht] <;> norm_num
      _ ≤ 2 * (1 / 8) := by linarith
      _ = 1 / 4 := by norm_num
  have h1_add_μ : (11 / 16 : ℝ) ≤ 1 + μ := by
    have h1 := (abs_le.mp hbias_T).1
    have h2 := (abs_le.mp hμ_diff).1
    linarith
  -- Step 3: Show `ℙ_x[TribesFixedToTrue S x] ≥ 7 / 16`.
  have hprod_le : ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n ≤ 1 / 18 := by
    have hexp_n : Real.exp (18 * K + 1) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 256 _).trans hn)
    have hlog_ge : 18 * K + 1 ≤ Real.log n := by
      rw [← Real.log_exp (18 * K + 1)]
      exact Real.log_le_log (Real.exp_pos _) hexp_n
    have hlog_pos : 1 < Real.log n := by linarith
    have hlog2_le : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_pow := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_pow
      rwa [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [log_sq_le_self_of_ge_sixteen hn16])
    calc
      ((#S : ℝ) + 1) * (2⁻¹ : ℝ) ^ tribesWidth n
          ≤ ((c + 1) * (n : ℝ) / (Real.log n) ^ 2) *
              (4 * (Real.log n / Real.log 2) / n) := by
            refine mul_le_mul ?_
              ((two_inv_pow_tribesWidth_le hn16).trans (by gcongr))
              (by positivity) (by positivity)
            have hsplit : (c + 1) * (n : ℝ) / (Real.log n) ^ 2 =
                c * (n : ℝ) / (Real.log n) ^ 2 + (n : ℝ) / (Real.log n) ^ 2 := by ring
            linarith
      _ = K / Real.log n := by
            dsimp only [K]
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            have hl_ne : Real.log n ≠ 0 := by positivity
            have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            field_simp [hn_ne, hl_ne, hl2_ne]
      _ ≤ 1 / 18 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
  have hprob_not_fix :
      (𝔼 x : Cslib.BitString n, if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0) ≤ 9 / 16 := by
    have h2 := (prob_tribesBool_undetermined_le_explicit hn16 S (by linarith)).2
    refine h2.trans ?_
    have : (1 / (2 * (1 - 1 / 18)) : ℝ) ≤ 9 / 16 := by norm_num
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)).trans this
  have hprob_fix :
      (7 / 16 : ℝ) ≤ 𝔼 x : Cslib.BitString n, if TribesFixedToTrue S x then (1 : ℝ) else 0 := by
    have hsum : (𝔼 x : Cslib.BitString n, if TribesFixedToTrue S x then (1 : ℝ) else 0) +
        (𝔼 x : Cslib.BitString n, if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0) = 1 := by
      rw [← expect_add_distrib]
      have hpt : ∀ x : Cslib.BitString n,
          (if TribesFixedToTrue S x then (1 : ℝ) else 0) +
            (if ¬ TribesFixedToTrue S x then (1 : ℝ) else 0) = 1 := fun x ↦ by
        by_cases h : TribesFixedToTrue S x <;> simp [h]
      simp_rw [hpt]
      exact Fintype.expect_const 1
    linarith
  -- Step 4: Cauchy-Schwarz on `TribesFixedToTrue S` gives `localCorrelation ≥ (13 / 256)^2 ≥
  -- 1/400`.
  let errInd : Cslib.BitString n → ℝ := fun z ↦ if p z ≠ tribesPoly n z then 1 else 0
  have herr_subcube : ∀ x : Cslib.BitString n, TribesFixedToTrue S x →
      1 + (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x)) =
        2 * (𝔼 y : Cslib.BitString n, errInd (S.piecewise y x)) := by
    intro x hx
    have hpt : ∀ y : Cslib.BitString n,
        1 + polySign p (S.piecewise y x) = 2 * errInd (S.piecewise y x) := by
      intro y
      have hT1 : tribesPoly n (S.piecewise y x) = 1 := by
        unfold tribesPoly
        rw [hx y, bitVal_true]
      dsimp only [errInd]
      rw [polySign_apply, hT1]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (p (S.piecewise y x)) with h | h
      · simp [h]; norm_num
      · simp [h]
    have hlhs : 1 + (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x)) =
        𝔼 y : Cslib.BitString n, (1 + polySign p (S.piecewise y x)) := by
      rw [expect_add_distrib, Fintype.expect_const]
    rw [hlhs]
    simp_rw [hpt]
    exact (mul_expect univ _ 2).symm
  have hupper :
      (𝔼 x : Cslib.BitString n,
          if TribesFixedToTrue S x then
            1 + (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
          else 0) ≤ 1 / 4 := by
    calc
      (𝔼 x : Cslib.BitString n,
          if TribesFixedToTrue S x then
            1 + (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
          else 0)
          ≤ 𝔼 x : Cslib.BitString n, 2 * (𝔼 y : Cslib.BitString n, errInd (S.piecewise y x)) := by
            refine expect_le_expect fun x _ ↦ ?_
            by_cases hx : TribesFixedToTrue S x
            · rw [ite_eq_left hx, herr_subcube x hx]
            · rw [ite_eq_right hx]
              refine mul_nonneg zero_le_two (expect_nonneg fun y _ ↦ ?_)
              dsimp only [errInd]; split_ifs <;> norm_num
      _ = 2 * (𝔼 z : Cslib.BitString n, errInd z) := by
            rw [← mul_expect, expect_expect_piecewise_eq]
      _ ≤ 2 * (1 / 8) := by linarith
      _ = 1 / 4 := by norm_num
  have hdev_lb :
      (13 / 256 : ℝ) ≤
        𝔼 x : Cslib.BitString n,
          if TribesFixedToTrue S x then
            μ - (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
          else 0 := by
    have hid : ∀ x : Cslib.BitString n,
        (if TribesFixedToTrue S x then
            μ - (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
          else 0) =
        (1 + μ) * (if TribesFixedToTrue S x then (1 : ℝ) else 0) -
          (if TribesFixedToTrue S x then
              1 + (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
            else 0) := fun x ↦ by
      by_cases hx : TribesFixedToTrue S x
      · simp [hx]
      · simp [hx]
    simp_rw [hid]
    rw [expect_sub_distrib, ← mul_expect]
    have hmul_lb : (77 / 256 : ℝ) ≤
        (1 + μ) * (𝔼 x : Cslib.BitString n, if TribesFixedToTrue S x then (1 : ℝ) else 0) := by
      calc
        (77 / 256 : ℝ) = (11 / 16) * (7 / 16) := by norm_num
        _ ≤ (1 + μ) * (𝔼 x : Cslib.BitString n, if TribesFixedToTrue S x then (1 : ℝ) else 0) :=
          mul_le_mul h1_add_μ hprob_fix (by norm_num) (by linarith)
    linarith
  calc
    (1 / 400 : ℝ) ≤ (13 / 256 : ℝ) ^ 2 := by norm_num
    _ ≤ (𝔼 x : Cslib.BitString n,
          if TribesFixedToTrue S x then
            μ - (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
          else 0) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hdev_lb 2
    _ ≤ 𝔼 x : Cslib.BitString n,
          (if TribesFixedToTrue S x then
            μ - (𝔼 y : Cslib.BitString n, polySign p (S.piecewise y x))
          else 0) ^ 2 :=
        sq_expect_le_expect_sq univ _
    _ ≤ localCorrelation S (polySign p) := by
        rw [localCorrelation_eq_expect]
        refine expect_le_expect fun x _ ↦ ?_
        by_cases hx : TribesFixedToTrue S x
        · rw [ite_eq_left hx]
          exact le_of_eq (by ring)
        · rw [ite_eq_right hx, zero_pow (by decide)]
          exact sq_nonneg _

/-- **Formal refutation of the CHHLZ Conjecture**
(`corr_may17.tex:714-731`): `¬ CHHLZConjecture`. -/
theorem not_chhlzConjecture : ¬ CHHLZConjecture := by
  rintro ⟨C, A, hC, hA, hconj⟩
  obtain ⟨N₁, hN₁⟩ := counterexample_chhlz 1 zero_le_one
  -- Use `isLittleO` of `(Real.log x) ^ (k + 2)` against `x` at `Filter.atTop`:
  let k : ℕ := Nat.ceil A
  have hk_ge : A ≤ (k : ℝ) := Nat.le_ceil A
  -- Pick `n = 2 ^ m` with `m` large enough so `(C + 1) * (10 * m) ^ k * m ^ 2 < 2 ^ m`.
  -- Elementary growth: for any `B : ℕ`, `2 ^ m > B * m ^ (k + 2)` for sufficiently large `m`!
  have hex_m : ∃ m : ℕ, N₁ ≤ 2 ^ m ∧ 16 ≤ m ∧
      (C + 1) * (10 * (m : ℝ)) ^ k * (m : ℝ) ^ 2 < (2 : ℝ) ^ m := by
    have hlim : Filter.Tendsto (fun m : ℕ ↦
        (C + 1) * (10 * (m : ℝ)) ^ k * (m : ℝ) ^ 2 / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
      have hrewrite : (fun m : ℕ ↦ (C + 1) * (10 * (m : ℝ)) ^ k * (m : ℝ) ^ 2 / (2 : ℝ) ^ m) =
          fun m : ℕ ↦ ((C + 1) * (10 : ℝ) ^ k) * ((m : ℝ) ^ (k + 2) / (2 : ℝ) ^ m) := by
        ext m
        rw [mul_pow, pow_add]
        ring
      rw [hrewrite, ← mul_zero ((C + 1) * (10 : ℝ) ^ k)]
      exact Filter.Tendsto.const_mul _
        (tendsto_pow_const_div_const_pow_of_one_lt (k + 2) one_lt_two)
    have hev := (tendsto_order.mp hlim).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    let m : ℕ := max (max 16 M₀) N₁
    have hm16 : 16 ≤ m := (le_max_left 16 M₀).trans (le_max_left _ _)
    have hmM : M₀ ≤ m := (le_max_right 16 M₀).trans (le_max_left _ _)
    have hmN : N₁ ≤ 2 ^ m := (le_max_right _ _).trans (Nat.lt_two_pow_self (n := m)).le
    have hlt := hM₀ m hmM
    rw [div_lt_one (by positivity)] at hlt
    exact ⟨m, hmN, hm16, hlt⟩
  obtain ⟨m, hmN, hm16, hm_growth⟩ := hex_m
  let n : ℕ := 2 ^ m
  obtain ⟨p, hp_deg, hp_lb⟩ := hN₁ n hmN
  obtain ⟨S, hS_card, hS_corr⟩ :=
    hconj n (3 * Nat.log 2 n) (1 / 1000) (by norm_num) (by norm_num) p hp_deg
  push_cast at hS_card
  have hlog2_n : Nat.log 2 n = m := Nat.log_pow (by decide) m
  -- Bound `C * (3 * m + log 1000 + 1) ^ A ≤ (C + 1) * (10 * m) ^ k`.
  have hlog1000 : Real.log (1 / (1 / 1000 : ℝ)) ≤ 10 := by
    have hle : (1 / (1 / 1000 : ℝ)) ≤ (2 : ℝ) ^ 10 := by norm_num
    refine (Real.log_le_log (by norm_num) hle).trans ?_
    rw [Real.log_pow]
    push_cast
    linarith [log_two_lt_one]
  have hbase_le : 3 * (Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1 ≤ 10 * (m : ℝ) := by
    rw [hlog2_n]
    have hm_real : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    linarith
  have hbase_ge1 : 1 ≤ 3 * (Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1 := by
    have hlog_pos : 0 ≤ Real.log (1 / (1 / 1000 : ℝ)) :=
      Real.log_nonneg (by norm_num)
    have hnat_nonneg : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    linarith
  have hcard_ub : (#S : ℝ) ≤ 1 * (n : ℝ) / (Real.log n) ^ 2 := by
    have hrpow : ((3 * Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1) ^ A ≤
        (10 * (m : ℝ)) ^ k := by
      calc
        ((3 * Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1) ^ A
            ≤ ((3 * Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1) ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk_ge
        _ = ((3 * Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1) ^ k :=
              Real.rpow_natCast _ k
        _ ≤ (10 * (m : ℝ)) ^ k :=
              pow_le_pow_left₀ (by linarith) hbase_le k
    have hlog_n : Real.log n = (m : ℝ) * Real.log 2 := by
      dsimp only [n]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog_n_sq : (Real.log n) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [hlog_n, mul_pow]
      have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_one.le
      have hsq : Real.log 2 ^ 2 ≤ 1 := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      nlinarith [sq_nonneg (m : ℝ)]
    have hlog_n_pos : 0 < (Real.log n) ^ 2 := by
      rw [hlog_n]
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hm_pos : (0 : ℝ) < m := by positivity
      positivity
    rw [le_div_iff₀ hlog_n_pos]
    calc
      (#S : ℝ) * (Real.log n) ^ 2
          ≤ (C * ((3 * Nat.log 2 n : ℝ) + Real.log (1 / (1 / 1000 : ℝ)) + 1) ^ A) *
              (m : ℝ) ^ 2 :=
            mul_le_mul hS_card hlog_n_sq hlog_n_pos.le (by positivity)
      _ ≤ (C + 1) * (10 * (m : ℝ)) ^ k * (m : ℝ) ^ 2 := by
            gcongr
            linarith
      _ ≤ 1 * (n : ℝ) := by
            dsimp only [n]
            rw [Nat.cast_pow, Nat.cast_ofNat, one_mul]
            exact hm_growth.le
  have hlb := hp_lb S hcard_ub
  linarith

end Papers.arxiv_2311_09370
