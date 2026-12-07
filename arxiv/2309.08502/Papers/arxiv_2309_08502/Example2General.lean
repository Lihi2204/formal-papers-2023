module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2309_08502.Examples

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.Polynomial.RootLocation
import Papers.arxiv_2309_08502.Example1Structure
import Papers.arxiv_2309_08502.Example2Case3b
import Papers.arxiv_2309_08502.Example2GeneralCases
import Papers.arxiv_2309_08502.Example2HigherOrder
import Papers.arxiv_2309_08502.Example2Resultant
import Papers.arxiv_2309_08502.Example2Structure

/-!
# Full Higher-Order Irreducibility for Example 2 (`example2Poly`)

This module completes the formalization of Section 3, Example 2 (`JSSK2023v4.tex`, lines 301–314)
of Jitender Singh and Sanjeev Kumar, *Irreducibility via location of zeros* (`arXiv:2309.08502v2`),
proving `Papers.arxiv_2309_08502.irreducible_example2Poly`: unconditional irreducibility of
`example2Poly p ℓ j m k d ε` in `ℤ[X]` for all `ℓ ≥ 2` and all `m ≥ j + 1` under the parameter
hypotheses of Example 2 (without requiring `k.Coprime ℓ`).

## Main declaration

* `Papers.arxiv_2309_08502.irreducible_example2Poly`: unconditional irreducibility of
  `example2Poly p ℓ j m k d ε` in `ℤ[X]` for every prime `p ≥ 1 + d`, `2 ≤ ℓ`, `ℓ < j`,
  `j + 1 ≤ m`, `2 * (m + ℓ) + j ≤ k`, `1 ≤ d`, `p.Coprime (ℓ - 1)`, and `ε ∈ {1, -1}`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Private root-counting and root-product bounds -/

private lemma norm_multiset_prod'' (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_lt_of_forall'' {α : Type*} {M : Multiset α} {f g : α → ℝ}
    (hpos : ∀ x ∈ M, 0 ≤ f x) (hlt : ∀ x ∈ M, f x < g x) (hne : M ≠ 0) :
    (M.map f).prod < (M.map g).prod := by
  induction M using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ha_lt := hlt a (Multiset.mem_cons_self a s)
    have ha_nn := hpos a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · subst hs; simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]; exact ha_lt
    · have ih_lt := ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hlt x (Multiset.mem_cons_of_mem hx)) hs
      have hs_nn : 0 ≤ (s.map f).prod :=
        Multiset.prod_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact hpos x (Multiset.mem_cons_of_mem hx)
      have hga_pos : 0 < g a := ha_nn.trans_lt ha_lt
      exact mul_lt_mul' ha_lt.le ih_lt hs_nn hga_pos

private lemma multiset_prod_le_of_forall'' {α : Type*} {M : Multiset α} {f g : α → ℝ}
    (hpos : ∀ x ∈ M, 0 ≤ f x) (hle : ∀ x ∈ M, f x ≤ g x) :
    (M.map f).prod ≤ (M.map g).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have ha_le := hle a (Multiset.mem_cons_self a s)
    have ha_nn := hpos a (Multiset.mem_cons_self a s)
    have hs_le := ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))
    have hs_nn : 0 ≤ (s.map f).prod :=
      Multiset.prod_nonneg fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hpos x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha_le hs_le hs_nn (ha_nn.trans ha_le)

private lemma multiset_prod_const_le'' {M : Multiset ℂ} {c : ℝ} {f : ℂ → ℝ}
    (hc : 0 ≤ c) (hle : ∀ θ ∈ M, c ≤ f θ) :
    c ^ M.card ≤ (M.map f).prod := by
  simpa using multiset_prod_le_of_forall'' (M := M) (fun _ _ ↦ hc) hle

private lemma multiset_prod_const_lt'' {M : Multiset ℂ} {c : ℝ} {f : ℂ → ℝ}
    (hc : 0 ≤ c) (hne : M ≠ 0) (hlt : ∀ θ ∈ M, c < f θ) :
    c ^ M.card < (M.map f).prod := by
  simpa using multiset_prod_lt_of_forall'' (M := M) (fun _ _ ↦ hc) hlt hne

private lemma abs_eval_eq_abs_lc_mul_prod_roots'' (P : ℤ[X]) (x : ℤ) :
    |((P.eval x : ℤ) : ℝ)| =
      |((P.leadingCoeff : ℤ) : ℝ)| *
        ((P.map (algebraMap ℤ ℂ)).roots.map fun θ ↦ ‖(x : ℂ) - θ‖).prod := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_lc : Q.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, eq_intCast]
  have hQ_eval : Q.eval (x : ℂ) = ((P.eval x : ℤ) : ℂ) := by
    change (P.map (algebraMap ℤ ℂ)).eval (algebraMap ℤ ℂ x) = algebraMap ℤ ℂ (P.eval x)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have hnorm_lc : ‖Q.leadingCoeff‖ = |((P.leadingCoeff : ℤ) : ℝ)| := by
    rw [hQ_lc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  calc |((P.eval x : ℤ) : ℝ)|
      = ‖((P.eval x : ℤ) : ℂ)‖ := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖Q.eval (x : ℂ)‖ := by rw [hQ_eval]
    _ = ‖Q.leadingCoeff * (Q.roots.map ((x : ℂ) - ·)).prod‖ := by
        rw [hQ_splits.eval_eq_prod_roots (x : ℂ)]
    _ = |((P.leadingCoeff : ℤ) : ℝ)| * (Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖).prod := by
        rw [norm_mul, norm_multiset_prod'', Multiset.map_map, hnorm_lc]; rfl

private lemma card_outer_roots_example2Poly_eq {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) :
    (((example2Poly p ℓ j m k d ε).map (algebraMap ℤ ℂ)).roots.filter
      fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖).card = m - j := by
  set f := example2Poly p ℓ j m k d ε
  set Q : ℂ[X] := f.map (algebraMap ℤ ℂ)
  have hdeg : f.natDegree = m := natDegree_example2Poly' hℓ hj hm ε
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective f, hdeg]
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hQ_deg]; omega)
  have hQ_pellet_deg : ∀ i > m, Q.coeff i = 0 := fun i hi ↦ by
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hi),
      map_zero]
  have hQ_pellet_dom :
      ∑ i ∈ (Finset.range (m + 1)).erase j, ‖Q.coeff i‖ * ((p : ℝ) ^ 2) ^ i <
        ‖Q.coeff j‖ * ((p : ℝ) ^ 2) ^ j := by
    have hnorm_coeff : ∀ i, ‖Q.coeff i‖ = |(f.coeff i : ℝ)| := fun i ↦ by
      rw [Polynomial.coeff_map, eq_intCast, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_eq_abs]
    simp_rw [hnorm_coeff]
    have hdom := annulus_dom_example2Poly hp hℓ hj hm hk hd1 hε
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1_le_psq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2_r]
    have hrhs_le : |(f.coeff j : ℝ)| * (1 : ℝ) ^ j ≤ |(f.coeff j : ℝ)| * ((p : ℝ) ^ 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1_le_psq j) (abs_nonneg _)
    exact hdom.trans_le hrhs_le
  have hp_pos' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hinner_card : (Q.roots.filter fun θ ↦ ‖θ‖ < (p : ℝ) ^ 2).card = j :=
    Polynomial.card_roots_lt_eq_of_pellet hQ_pellet_deg (by omega) (by positivity) hQ_pellet_dom
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_roots_card : Q.roots.card = m := by
    rw [← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hfilter_congr :
      Q.roots.filter (fun θ ↦ (p : ℝ) ^ 2 < ‖θ‖) =
        Q.roots.filter (fun θ ↦ ¬ ‖θ‖ < (p : ℝ) ^ 2) := by
    refine Multiset.filter_congr fun θ hθ ↦ ?_
    have hθf : Polynomial.aeval θ f = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv_lt : 1 / (p : ℝ) < (p : ℝ) ^ 2 := by
      have h1 : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      have h2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
      linarith
    rcases norm_lt_or_lt_norm_example2Poly hp hℓ hj hm hk hd1 hε hθf with hlt | hgt
    · constructor
      · intro h; exfalso; linarith
      · intro h; exfalso; exact h (hlt.trans hinv_lt)
    · constructor
      · intro _ hlt; linarith
      · intro _; exact hgt
  have hsum_cards :
      (Q.roots.filter fun θ ↦ ‖θ‖ < (p : ℝ) ^ 2).card +
        (Q.roots.filter fun θ ↦ ¬ ‖θ‖ < (p : ℝ) ^ 2).card = Q.roots.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  rw [hinner_card, ← hfilter_congr, hQ_roots_card] at hsum_cards
  omega

private lemma factor_root_product_bounds_with_card {P : ℤ[X]} (hP_deg : 0 < P.natDegree)
    (hPlc : P.leadingCoeff.natAbs = 1) (hP0_ne : P.eval 0 ≠ 0) {p : ℕ} (hp : p.Prime)
    (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖)
    {c_in c_out : ℝ} (hc_in_pos : 0 < c_in) (hc_in_le : c_in ≤ 1 / (p : ℝ))
    (hc_out_ge : (p : ℝ) ^ 2 ≤ c_out)
    (hsep_sharp : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < c_in ∨ c_out < ‖θ‖) :
    let R_in := (P.map (algebraMap ℤ ℂ)).roots.filter fun θ : ℂ ↦ ‖θ‖ < 1 / (p : ℝ)
    let R_out := (P.map (algebraMap ℤ ℂ)).roots.filter fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖
    R_in.card + R_out.card = P.natDegree ∧
      ((p : ℝ) - c_in) ^ R_in.card * (c_out - (p : ℝ)) ^ R_out.card <
        |((P.eval (p : ℤ) : ℤ) : ℝ)| ∧
      (((p : ℝ) - c_in) / c_in) ^ R_in.card * ((c_out - (p : ℝ)) / c_out) ^ R_out.card *
          |((P.eval 0 : ℤ) : ℝ)| < |((P.eval (p : ℤ) : ℤ) : ℝ)| ∧
      (1 ≤ R_in.card ∨ 1 ≤ R_out.card) ∧
      (1 < (P.eval 0).natAbs → 1 ≤ R_out.card) ∧
      (R_in.card = 0 → c_out ^ R_out.card < |((P.eval 0 : ℤ) : ℝ)|) := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by rw [hQ_deg]; exact hP_deg)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hR_card : Q.roots.card = P.natDegree := by
    rw [← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  let R_in := Q.roots.filter fun θ : ℂ ↦ ‖θ‖ < 1 / (p : ℝ)
  let R_out := Q.roots.filter fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hinv_lt_psq : 1 / (p : ℝ) < (p : ℝ) ^ 2 := by
    have h1 : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    have h2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    linarith
  have hc_in_lt_out : c_in < c_out := hc_in_le.trans_lt (hinv_lt_psq.trans_le hc_out_ge)
  have hnot_filter : Q.roots.filter (fun θ : ℂ ↦ ¬ ‖θ‖ < 1 / (p : ℝ)) = R_out := by
    refine Multiset.filter_congr fun θ hθ ↦ ?_
    have hθP : Polynomial.aeval θ P = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    rcases hsep θ hθP with hlt | hgt
    · exact ⟨fun h ↦ absurd hlt h, fun h ↦ by linarith⟩
    · exact ⟨fun _ ↦ hgt, fun h hlt ↦ by linarith⟩
  have hR_eq : R_in + R_out = Q.roots := by
    dsimp [R_in]; rw [← hnot_filter, Multiset.filter_add_not]
  have h_in_sharp : ∀ θ ∈ R_in, ‖θ‖ < c_in ∧ 0 < ‖θ‖ := by
    intro θ hθ
    obtain ⟨hm, hlt⟩ := Multiset.mem_filter.mp hθ
    have hθP : Polynomial.aeval θ P = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hm
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    have hne0 : θ ≠ 0 := fun h0 ↦ hP0_ne (by
      rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero] at hθP
      have h0' : ((P.eval 0 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by simpa using hθP
      exact Int.cast_injective h0')
    have hc : ‖θ‖ < c_in := by
      rcases hsep_sharp θ hθP with h1 | h2
      · exact h1
      · exfalso; linarith [hc_out_ge, hinv_lt_psq]
    exact ⟨hc, norm_pos_iff.mpr hne0⟩
  have h_out_sharp : ∀ θ ∈ R_out, c_out < ‖θ‖ := by
    intro θ hθ
    obtain ⟨hm, hgt⟩ := Multiset.mem_filter.mp hθ
    have hθP : Polynomial.aeval θ P = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hm
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    rcases hsep_sharp θ hθP with h1 | h2
    · exfalso; linarith [hc_in_le, hinv_lt_psq]
    · exact h2
  have hlc_one : |((P.leadingCoeff : ℤ) : ℝ)| = 1 := by
    rw [abs_intCast_eq_natAbs, hPlc, Nat.cast_one]
  have hev_p : |((P.eval (p : ℤ) : ℤ) : ℝ)| =
      (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod *
        (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
    rw [abs_eval_eq_abs_lc_mul_prod_roots'', hlc_one, one_mul, ← hR_eq, Multiset.map_add,
      Multiset.prod_add]
  have hev_0 : |((P.eval 0 : ℤ) : ℝ)| =
      (R_in.map norm).prod * (R_out.map norm).prod := by
    rw [abs_eval_eq_abs_lc_mul_prod_roots'', hlc_one, one_mul, ← hR_eq, Multiset.map_add,
      Multiset.prod_add]
    simp
  have hp_in_sub_pos : 0 < (p : ℝ) - c_in := by
    have : c_in < 1 := hc_in_le.trans_lt ((div_lt_one hp_pos).mpr (by linarith))
    linarith
  have hc_out_sub_pos : 0 < c_out - (p : ℝ) := by
    have : (p : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    linarith
  have h_in_dist_lt : ∀ θ ∈ R_in, (p : ℝ) - c_in < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    have h1 := (h_in_sharp θ hθ).1
    have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
    have hp_c : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    rw [hp_c] at htri
    linarith
  have h_out_dist_lt : ∀ θ ∈ R_out, c_out - (p : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    have h1 := h_out_sharp θ hθ
    have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
    have hp_c : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    rw [norm_sub_rev, hp_c] at htri
    linarith
  have h_in_ratio : ∀ θ ∈ R_in, ((p : ℝ) - c_in) / c_in * ‖θ‖ < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    obtain ⟨hlt, hpos⟩ := h_in_sharp θ hθ
    have h1 : ((p : ℝ) - c_in) / c_in * ‖θ‖ < ((p : ℝ) - c_in) / ‖θ‖ * ‖θ‖ := by
      exact mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left hp_in_sub_pos hpos hlt) hpos
    have h2 : ((p : ℝ) - c_in) / ‖θ‖ * ‖θ‖ = (p : ℝ) - c_in := div_mul_cancel₀ _ hpos.ne'
    linarith [h_in_dist_lt θ hθ]
  have h_out_ratio : ∀ θ ∈ R_out, ((c_out - (p : ℝ)) / c_out) * ‖θ‖ < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro θ hθ
    have hgt := h_out_sharp θ hθ
    have hc_out_pos : 0 < c_out := hc_in_pos.trans hc_in_lt_out
    have hθ_pos : 0 < ‖θ‖ := hc_out_pos.trans hgt
    have h1 : (c_out - (p : ℝ)) / c_out = 1 - (p : ℝ) / c_out := by field_simp
    have h2 : 1 - (p : ℝ) / c_out < 1 - (p : ℝ) / ‖θ‖ := by
      have : (p : ℝ) / ‖θ‖ < (p : ℝ) / c_out :=
        div_lt_div_of_pos_left hp_pos hc_out_pos hgt
      linarith
    have h3 : (1 - (p : ℝ) / ‖θ‖) * ‖θ‖ = ‖θ‖ - (p : ℝ) := by field_simp
    have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
    have hp_c : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    rw [norm_sub_rev, hp_c] at htri
    calc ((c_out - (p : ℝ)) / c_out) * ‖θ‖ = (1 - (p : ℝ) / c_out) * ‖θ‖ := by rw [h1]
      _ < (1 - (p : ℝ) / ‖θ‖) * ‖θ‖ := mul_lt_mul_of_pos_right h2 hθ_pos
      _ = ‖θ‖ - (p : ℝ) := h3
      _ ≤ ‖((p : ℤ) : ℂ) - θ‖ := htri
  have hrs : R_in.card + R_out.card = P.natDegree := by
    rw [← Multiset.card_add, hR_eq, hR_card]
  have hne_both : 1 ≤ R_in.card ∨ 1 ≤ R_out.card := by omega
  have h_in_le : ((p : ℝ) - c_in) ^ R_in.card ≤
      (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    multiset_prod_const_le'' hp_in_sub_pos.le (fun θ hθ ↦ (h_in_dist_lt θ hθ).le)
  have h_out_le : (c_out - (p : ℝ)) ^ R_out.card ≤
      (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    multiset_prod_const_le'' hc_out_sub_pos.le (fun θ hθ ↦ (h_out_dist_lt θ hθ).le)
  have h_in_ratio_le : (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod ≤
      (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
    have h1 : (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod =
        (R_in.map fun θ : ℂ ↦ ((p : ℝ) - c_in) / c_in * ‖θ‖).prod := by
      have hconst : (R_in.map fun _ : ℂ ↦ ((p : ℝ) - c_in) / c_in).prod =
          (((p : ℝ) - c_in) / c_in) ^ R_in.card := by simp
      rw [← hconst, ← Multiset.prod_map_mul]
    rw [h1]
    exact multiset_prod_le_of_forall''
      (fun θ _ ↦ mul_nonneg (div_nonneg hp_in_sub_pos.le hc_in_pos.le) (norm_nonneg θ))
      (fun θ hθ ↦ (h_in_ratio θ hθ).le)
  have h_out_ratio_le : ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod ≤
      (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
    have hc_out_pos : 0 < c_out := hc_in_pos.trans hc_in_lt_out
    have h1 : ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod =
        (R_out.map fun θ : ℂ ↦ ((c_out - (p : ℝ)) / c_out) * ‖θ‖).prod := by
      have hconst : (R_out.map fun _ : ℂ ↦ (c_out - (p : ℝ)) / c_out).prod =
          ((c_out - (p : ℝ)) / c_out) ^ R_out.card := by simp
      rw [← hconst, ← Multiset.prod_map_mul]
    rw [h1]
    exact multiset_prod_le_of_forall''
      (fun θ _ ↦ mul_nonneg (div_nonneg hc_out_sub_pos.le hc_out_pos.le) (norm_nonneg θ))
      (fun θ hθ ↦ (h_out_ratio θ hθ).le)
  have h_in_prod_pos : 0 < (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    Multiset.prod_pos fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨θ, hθ, rfl⟩
      exact hp_in_sub_pos.trans (h_in_dist_lt θ hθ)
  have h_out_prod_pos : 0 < (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
    Multiset.prod_pos fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨θ, hθ, rfl⟩
      exact hc_out_sub_pos.trans (h_out_dist_lt θ hθ)
  have hf2 : ((p : ℝ) - c_in) ^ R_in.card * (c_out - (p : ℝ)) ^ R_out.card <
      |((P.eval (p : ℤ) : ℤ) : ℝ)| := by
    rw [hev_p]
    rcases hne_both with hrin | hrout
    · have hne : R_in ≠ 0 := fun h0 ↦ by simp [h0] at hrin
      have h_in_lt : ((p : ℝ) - c_in) ^ R_in.card <
          (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
        multiset_prod_const_lt'' hp_in_sub_pos.le hne (fun θ hθ ↦ h_in_dist_lt θ hθ)
      rw [mul_comm, mul_comm ((R_in.map _).prod)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_out_le h_in_lt
        (pow_nonneg hp_in_sub_pos.le _) h_out_prod_pos
    · have hne : R_out ≠ 0 := fun h0 ↦ by simp [h0] at hrout
      have h_out_lt : (c_out - (p : ℝ)) ^ R_out.card <
          (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod :=
        multiset_prod_const_lt'' hc_out_sub_pos.le hne (fun θ hθ ↦ h_out_dist_lt θ hθ)
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_in_le h_out_lt
        (pow_nonneg hc_out_sub_pos.le _) h_in_prod_pos
  have hf1 : (((p : ℝ) - c_in) / c_in) ^ R_in.card *
      ((c_out - (p : ℝ)) / c_out) ^ R_out.card * |((P.eval 0 : ℤ) : ℝ)| <
      |((P.eval (p : ℤ) : ℤ) : ℝ)| := by
    rw [hev_p, hev_0]
    have hmul_eq : (((p : ℝ) - c_in) / c_in) ^ R_in.card *
          ((c_out - (p : ℝ)) / c_out) ^ R_out.card *
          ((R_in.map norm).prod * (R_out.map norm).prod) =
        ((((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod) *
          (((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod) := by ring
    rw [hmul_eq]
    have hc_out_pos : 0 < c_out := hc_in_pos.trans hc_in_lt_out
    have h_in_nn : 0 ≤ (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod :=
      mul_nonneg (pow_nonneg (div_nonneg hp_in_sub_pos.le hc_in_pos.le) _)
        (Multiset.prod_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨θ, _, rfl⟩; exact norm_nonneg θ)
    have h_out_nn : 0 ≤ ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod :=
      mul_nonneg (pow_nonneg (div_nonneg hc_out_sub_pos.le hc_out_pos.le) _)
        (Multiset.prod_nonneg fun y hy ↦ by
          rcases Multiset.mem_map.mp hy with ⟨θ, _, rfl⟩; exact norm_nonneg θ)
    rcases hne_both with hrin | hrout
    · have hne : R_in ≠ 0 := fun h0 ↦ by simp [h0] at hrin
      have h1 : (((p : ℝ) - c_in) / c_in) ^ R_in.card * (R_in.map norm).prod <
          (R_in.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
        have hc : (R_in.map fun _ : ℂ ↦ ((p : ℝ) - c_in) / c_in).prod =
            (((p : ℝ) - c_in) / c_in) ^ R_in.card := by simp
        rw [← hc, ← Multiset.prod_map_mul]
        exact multiset_prod_lt_of_forall''
          (fun θ _ ↦ mul_nonneg (div_nonneg hp_in_sub_pos.le hc_in_pos.le) (norm_nonneg θ))
          (fun θ hθ ↦ h_in_ratio θ hθ) hne
      rw [mul_comm, mul_comm ((R_in.map _).prod)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_out_ratio_le h1 h_in_nn h_out_prod_pos
    · have hne : R_out ≠ 0 := fun h0 ↦ by simp [h0] at hrout
      have h2 : ((c_out - (p : ℝ)) / c_out) ^ R_out.card * (R_out.map norm).prod <
          (R_out.map fun θ : ℂ ↦ ‖((p : ℤ) : ℂ) - θ‖).prod := by
        have hc : (R_out.map fun _ : ℂ ↦ (c_out - (p : ℝ)) / c_out).prod =
            ((c_out - (p : ℝ)) / c_out) ^ R_out.card := by simp
        rw [← hc, ← Multiset.prod_map_mul]
        exact multiset_prod_lt_of_forall''
          (fun θ _ ↦ mul_nonneg (div_nonneg hc_out_sub_pos.le hc_out_pos.le) (norm_nonneg θ))
          (fun θ hθ ↦ h_out_ratio θ hθ) hne
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h_in_ratio_le h2 h_out_nn h_in_prod_pos
  have hs_of : 1 < (P.eval 0).natAbs → 1 ≤ R_out.card := by
    intro h0_gt
    by_contra hs0
    have hs_eq0 : R_out.card = 0 := by omega
    have hRout0 : R_out = 0 := Multiset.card_eq_zero.mp hs_eq0
    have hP0_r : (1 : ℝ) < |((P.eval 0 : ℤ) : ℝ)| := by
      rw [abs_intCast_eq_natAbs]; exact_mod_cast h0_gt
    have h_in_le1 : (R_in.map norm).prod ≤ 1 := by
      have h1 : (R_in.map fun _ : ℂ ↦ (1 : ℝ)).prod = 1 := by simp
      rw [← h1]
      exact multiset_prod_le_of_forall'' (fun θ _ ↦ norm_nonneg θ) fun θ hθ ↦ by
        have hlt := (h_in_sharp θ hθ).1.trans_le hc_in_le
        have h1_lt : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
        linarith
    rw [hev_0, hRout0, Multiset.map_zero, Multiset.prod_zero, mul_one] at hP0_r
    linarith
  have hr0_eval0 : R_in.card = 0 → c_out ^ R_out.card < |((P.eval 0 : ℤ) : ℝ)| := by
    intro hr0
    have hRin0 : R_in = 0 := Multiset.card_eq_zero.mp hr0
    have hRout_ne : R_out ≠ 0 := by
      intro h0
      have hdeg0 : P.natDegree = 0 := by
        rw [← hrs, hr0, show R_out.card = 0 from by simp [h0]]
      omega
    have hc_out_nn : 0 ≤ c_out := (hc_in_pos.trans hc_in_lt_out).le
    calc c_out ^ R_out.card < (R_out.map norm).prod :=
          multiset_prod_const_lt'' hc_out_nn hRout_ne h_out_sharp
      _ = |((P.eval 0 : ℤ) : ℝ)| := by
          rw [hev_0, hRin0, Multiset.map_zero, Multiset.prod_zero, one_mul]
  exact ⟨hrs, hf2, hf1, hne_both, hs_of, hr0_eval0⟩

/-! ### Case 3a (`1 ≤ vP ∧ 1 ≤ vQ` and `m - ℓ ≤ E`) -/

private lemma contra_subcase_m_sub_ell_le_E {p ℓ j m k d aX vX δX E : ℕ} {ε : ℤ}
    (hp : p.Prime) (hℓ : 3 ≤ ℓ) (hj : ℓ < j) (hm : j + 2 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k)
    (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1)
    (hmE : m - ℓ ≤ E) (hE3 : 3 ≤ E) (hpE_le : p ^ E ≤ ℓ) (h2E1_le : 2 ^ (E + 1) ≤ ℓ)
    {P Q X : ℤ[X]} (hmulPQ : example2Poly p ℓ j m k d ε = P * Q)
    (hXPQ : X = P ∨ X = Q) (hX_deg : 0 < X.natDegree) (hXlc : X.leadingCoeff.natAbs = 1)
    (hX0_ne : X.eval 0 ≠ 0) (haX1 : 1 ≤ aX) (haX_le : aX ≤ X.natDegree) (hδX_d : δX ∣ d)
    (hX0 : (p : ℝ) ^ aX ≤ |((X.eval 0 : ℤ) : ℝ)|)
    (hXp : (X.eval (p : ℤ)).natAbs = p ^ (aX + vX) * δX)
    (_hvX1 : 1 ≤ vX) (hvX_le : vX ≤ padicValNat p (ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m))
    (hsepF : ∀ θ : ℂ, aeval θ (example2Poly p ℓ j m k d ε) = 0 →
      ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖) : False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hsepX : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
    intro θ hθ
    apply hsepF θ
    rcases hXPQ with rfl | rfl
    · rw [hmulPQ, map_mul, hθ, zero_mul]
    · rw [hmulPQ, map_mul, hθ, mul_zero]
  set c_out : ℝ := ((1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ)) ^ (((m - j : ℕ) : ℝ)⁻¹)
  obtain ⟨hpsq_c, hpow_cout, hhalf_c⟩ := c_out_real_properties hp hℓ hj hm hk hd1
  have hm2j : m ≤ 2 * j := by
    have hE_le : E ≤ ℓ / 2 := by
      have : 2 * (E + 1) ≤ 2 ^ (E + 1) := two_mul_le_two_pow' (E + 1)
      omega
    omega
  have hc_out_sep : ∀ θ : ℂ, aeval θ X = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ c_out < ‖θ‖ := by
    intro θ hθ
    rcases hsepX θ hθ with hin | hout
    · exact Or.inl hin
    · right
      have hθF : aeval θ (example2Poly p ℓ j m k d ε) = 0 := by
        rcases hXPQ with rfl | rfl
        · rw [hmulPQ, map_mul, hθ, zero_mul]
        · rw [hmulPQ, map_mul, hθ, mul_zero]
      have hgt := norm_pow_outer_gt_example2Poly hp (by omega) hj (by omega) hk hd1 hε hθF hout
      rw [← hpow_cout] at hgt
      by_contra hle
      push Not at hle
      have hc0 : 0 ≤ c_out := (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2).trans hpsq_c
      have hpow_le : ‖θ‖ ^ (m - j) ≤ c_out ^ (m - j) := pow_le_pow_left₀ (norm_nonneg _) hle _
      linarith
  have hbounds := factor_root_product_bounds_with_card hX_deg hXlc hX0_ne hp hsepX
    (by positivity) le_rfl hpsq_c hc_out_sep
  dsimp only at hbounds
  set R_in := (X.map (algebraMap ℤ ℂ)).roots.filter fun θ : ℂ ↦ ‖θ‖ < 1 / (p : ℝ)
  set R_out := (X.map (algebraMap ℤ ℂ)).roots.filter fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖
  set r := R_in.card
  set s := R_out.card
  obtain ⟨hrs, hf2, hf1, _, hs1, _⟩ := hbounds
  have hs_le_mj : s ≤ m - j := by
    set F := example2Poly p ℓ j m k d ε
    have hF_deg : F.natDegree = m := natDegree_example2Poly' (by omega) hj (by omega) ε
    have hF_ne : F.map (algebraMap ℤ ℂ) ≠ 0 := by
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective F, hF_deg]
      omega
    have hXdvd : X.map (algebraMap ℤ ℂ) ∣ F.map (algebraMap ℤ ℂ) := by
      rcases hXPQ with rfl | rfl
      · exact ⟨Q.map (algebraMap ℤ ℂ), by rw [← Polynomial.map_mul, ← hmulPQ]⟩
      · exact ⟨P.map (algebraMap ℤ ℂ), by rw [← Polynomial.map_mul, mul_comm, ← hmulPQ]⟩
    have hle_roots := Multiset.filter_le_filter (fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖)
      (Polynomial.roots.le_of_dvd hF_ne hXdvd)
    have hcard_le :
        s ≤ ((F.map (algebraMap ℤ ℂ)).roots.filter fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖).card :=
      Multiset.card_le_card hle_roots
    have hF_card :
        ((F.map (algebraMap ℤ ℂ)).roots.filter fun θ : ℂ ↦ (p : ℝ) ^ 2 < ‖θ‖).card = m - j :=
      card_outer_roots_example2Poly_eq hp (by omega) hj (by omega) hk hd1 hε
    rw [hF_card] at hcard_le
    exact hcard_le
  have hX0_gt1 : 1 < (X.eval 0).natAbs := by
    have h1 : 1 < p ^ aX := one_lt_pow₀ (by omega) (by omega)
    have h2 : ((p ^ aX : ℕ) : ℝ) ≤ |((X.eval 0 : ℤ) : ℝ)| := by push_cast; exact hX0
    rw [abs_intCast_eq_natAbs] at h2
    have : p ^ aX ≤ (X.eval 0).natAbs := by exact_mod_cast h2
    omega
  have hs_pos : 1 ≤ s := hs1 hX0_gt1
  have hevX_p_r : |((X.eval (p : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ (aX + vX) * (δX : ℝ) := by
    rw [abs_intCast_eq_natAbs, hXp]; push_cast; rfl
  have hδX_lt : (δX : ℝ) < (p : ℝ) := by
    have := (Nat.le_of_dvd hd1 hδX_d).trans (by omega : d ≤ p - 1)
    exact_mod_cast (by omega : δX < p)
  set E1 := padicValNat p (ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m)
  have h4r_le : 3 * r ≤ 2 * E1 + E + 1 := by
    have hc4 : (p : ℝ) ^ 4 ≤ c_out := by
      have hnat : 2 * p ^ (4 * (m - j)) ≤ p ^ (k - j) * d := by
        have h2 : 2 ≤ p ^ 6 := by have := Nat.pow_le_pow_left hp2 6; omega
        have hexp : 4 * (m - j) + 6 ≤ k - j := by omega
        calc
          2 * p ^ (4 * (m - j)) ≤ p ^ 6 * p ^ (4 * (m - j)) := Nat.mul_le_mul_right _ h2
          _ = p ^ (6 + 4 * (m - j)) := (pow_add p 6 _).symm
          _ = p ^ (4 * (m - j) + 6) := by rw [add_comm]
          _ ≤ p ^ (k - j) := Nat.pow_le_pow_right hp.pos hexp
          _ ≤ p ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
      have hr : ((p : ℝ) ^ 4) ^ (m - j) ≤ c_out ^ (m - j) := by
        rw [hpow_cout]
        have : ((2 * p ^ (4 * (m - j)) : ℕ) : ℝ) ≤ ((p ^ (k - j) * d : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at this
        rw [← pow_mul]
        linarith
      by_contra hlt
      push Not at hlt
      have hc0 : 0 ≤ c_out := (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2).trans hpsq_c
      have hpow_lt : c_out ^ (m - j) < ((p : ℝ) ^ 4) ^ (m - j) :=
        pow_lt_pow_left₀ hlt hc0 (by omega)
      linarith
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hc_out_pos : 0 < c_out := (by positivity : (0 : ℝ) < (p : ℝ) ^ 2).trans_le hpsq_c
    have hc_out_ne : c_out ≠ 0 := hc_out_pos.ne'
    have hmono4 : ((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4 ≤ (c_out - (p : ℝ)) / c_out := by
      have h1 : ((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4 = 1 - (p : ℝ) / (p : ℝ) ^ 4 := by field_simp
      have h2 : (c_out - (p : ℝ)) / c_out = 1 - (p : ℝ) / c_out := by field_simp
      rw [h1, h2]
      have hdiv : (p : ℝ) / c_out ≤ (p : ℝ) / (p : ℝ) ^ 4 :=
        div_le_div_of_nonneg_left hp_pos.le (by positivity) hc4
      linarith
    have hsub_in : ((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ)) = (p : ℝ) ^ 2 - 1 := by field_simp
    have hsub_out4 : ((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4 = ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3 := by
      field_simp
    have hp3_sub_pos : (0 : ℝ) < (p : ℝ) ^ 3 - 1 := by
      have : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2_r 3
      linarith
    have hf1_lt : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s <
        (p : ℝ) ^ (E1 + 1) := by
      have hpos_in : 0 ≤ ((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ)) := by
        rw [hsub_in]; nlinarith only [hp2_r]
      have hpos_out : 0 ≤ ((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4 := by
        rw [hsub_out4]; exact div_nonneg hp3_sub_pos.le (by positivity)
      have hpow_le : (((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4) ^ s ≤
          ((c_out - (p : ℝ)) / c_out) ^ s := pow_le_pow_left₀ hpos_out hmono4 s
      have hlhs_le : ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s * (p : ℝ) ^ aX ≤
          (((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ))) ^ r * ((c_out - (p : ℝ)) / c_out) ^ s *
            |((X.eval 0 : ℤ) : ℝ)| := by
        rw [← hsub_in, ← hsub_out4]
        have h_in_le : (((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ))) ^ r *
              (((p : ℝ) ^ 4 - (p : ℝ)) / (p : ℝ) ^ 4) ^ s ≤
            (((p : ℝ) - 1 / (p : ℝ)) / (1 / (p : ℝ))) ^ r * ((c_out - (p : ℝ)) / c_out) ^ s :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hpos_in r)
        have h_mul1 := mul_le_mul_of_nonneg_right h_in_le (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ aX)
        have h_mul2 := mul_le_mul_of_nonneg_left hX0
          (mul_nonneg (pow_nonneg hpos_in r) (pow_nonneg (hpos_out.trans hmono4) s))
        exact h_mul1.trans h_mul2
      have hrhs_lt : |((X.eval (p : ℤ) : ℤ) : ℝ)| < (p : ℝ) ^ (aX + E1 + 1) := by
        rw [hevX_p_r, show aX + E1 + 1 = (aX + E1) + 1 by ring, pow_succ]
        have hv_le : (p : ℝ) ^ (aX + vX) ≤ (p : ℝ) ^ (aX + E1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc
          (p : ℝ) ^ (aX + vX) * (δX : ℝ) ≤ (p : ℝ) ^ (aX + E1) * (δX : ℝ) := by gcongr
          _ < (p : ℝ) ^ (aX + E1) * (p : ℝ) := by gcongr
      have hcomb := hlhs_le.trans_lt (hf1.trans hrhs_lt)
      rw [show aX + E1 + 1 = (E1 + 1) + aX by omega, pow_add] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hp3_ge : ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ 4 ≤ 2 := by
      have h78 : (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) ≤ (8 / 7 : ℝ) := by
        have hp3_8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
          have : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2_r 3
          linarith
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      calc
        ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ 4 ≤ (8 / 7 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg (by positivity) hp3_sub_pos.le) h78 4
        _ ≤ 2 := by norm_num
    have hs_pow_lt : ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (2 * s) < (p : ℝ) ^ E := by
      have h2s_le : 2 * s ≤ 4 * (E - 1) := by omega
      have h_le1 : ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (2 * s) ≤
          ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (4 * (E - 1)) := by
        have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1) := by
          rw [le_div_iff₀ hp3_sub_pos]; linarith
        exact pow_le_pow_right₀ h1_le h2s_le
      have h_le2 : ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (4 * (E - 1)) ≤ (2 : ℝ) ^ (E - 1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hp3_ge (E - 1)
      have h_lt3 : (2 : ℝ) ^ (E - 1) < (p : ℝ) ^ E := by
        have : 2 ^ (E - 1) < p ^ E := by
          calc
            2 ^ (E - 1) ≤ p ^ (E - 1) := Nat.pow_le_pow_left hp2 (E - 1)
            _ < p ^ E := Nat.pow_lt_pow_right hp.one_lt (by omega)
        exact_mod_cast this
      exact (h_le1.trans h_le2).trans_lt h_lt3
    have hf1_sq : (p : ℝ) ^ (3 * r) < (p : ℝ) ^ (2 * E1 + 2 + E) := by
      have hp_sq_ge : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2 - 1) ^ 2 := by
        set t : ℝ := (p : ℝ) - 2
        have ht : 0 ≤ t := by linarith
        have hid : ((p : ℝ) ^ 2 - 1) ^ 2 - (p : ℝ) ^ 3 =
            t ^ 4 + 7 * t ^ 3 + 16 * t ^ 2 + 12 * t + 1 := by
          dsimp [t]; ring
        have hpos : 0 ≤ t ^ 4 + 7 * t ^ 3 + 16 * t ^ 2 + 12 * t + 1 := by positivity
        linarith
      have h1 : ((p : ℝ) ^ 2 - 1) ^ (2 * r) <
          (p : ℝ) ^ (2 * E1 + 2) * ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (2 * s) := by
        have hnn_lhs : 0 ≤ ((p : ℝ) ^ 2 - 1) ^ r * (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ s :=
          mul_nonneg (pow_nonneg (by nlinarith only [hp2_r]) r)
            (pow_nonneg (div_nonneg hp3_sub_pos.le (by positivity)) s)
        have hf1_sq0 := pow_lt_pow_left₀ hf1_lt hnn_lhs (by decide : 2 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm s 2,
          mul_comm (E1 + 1) 2] at hf1_sq0
        have hinv : (((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3) ^ (2 * s) =
            (((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (2 * s))⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hinv, show 2 * (E1 + 1) = 2 * E1 + 2 by ring] at hf1_sq0
        rw [mul_inv_lt_iff₀ (by positivity)] at hf1_sq0
        exact hf1_sq0
      have h2 : (p : ℝ) ^ (3 * r) ≤ ((p : ℝ) ^ 2 - 1) ^ (2 * r) := by
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hp_sq_ge r
      calc
        (p : ℝ) ^ (3 * r) ≤ ((p : ℝ) ^ 2 - 1) ^ (2 * r) := h2
        _ < (p : ℝ) ^ (2 * E1 + 2) * ((p : ℝ) ^ 3 / ((p : ℝ) ^ 3 - 1)) ^ (2 * s) := h1
        _ < (p : ℝ) ^ (2 * E1 + 2) * (p : ℝ) ^ E :=
          mul_lt_mul_of_pos_left hs_pow_lt (pow_pos hp_pos _)
        _ = (p : ℝ) ^ (2 * E1 + 2 + E) := (pow_add _ _ _).symm
    have hexp_lt : 3 * r < 2 * E1 + 2 + E :=
      (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hf1_sq
    omega
  have hr_s_bound : 3 * (r + s + E1 + 1) ≤ 5 * E1 + 4 * E + 2 := by omega
  have hhf2_pow : (c_out / 2) ^ (m - j) < (p : ℝ) ^ ((r + s + E1 + 1) * (m - j)) := by
    have h1_le_in : (1 : ℝ) ≤ (p : ℝ) - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
      linarith
    have hr_ge1 : (1 : ℝ) ≤ ((p : ℝ) - 1 / (p : ℝ)) ^ r := one_le_pow₀ h1_le_in
    have hhalf_ge1 : (1 : ℝ) ≤ c_out - (p : ℝ) := by
      have : (2 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2_r 2
      linarith
    have hstep1 : c_out / 2 < (p : ℝ) ^ (r + s + E1 + 1) := by
      have haX_le' : aX ≤ r + s := by omega
      have hpow_r : (p : ℝ) ^ (aX + vX) * (δX : ℝ) < (p : ℝ) ^ (r + s + E1 + 1) := by
        have h1 : (p : ℝ) ^ (aX + vX) ≤ (p : ℝ) ^ (r + s + E1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc
          (p : ℝ) ^ (aX + vX) * (δX : ℝ) ≤ (p : ℝ) ^ (r + s + E1) * (δX : ℝ) := by gcongr
          _ < (p : ℝ) ^ (r + s + E1) * (p : ℝ) := by gcongr
          _ = (p : ℝ) ^ (r + s + E1 + 1) := (pow_succ (p : ℝ) _).symm
      calc
        c_out / 2 ≤ c_out - (p : ℝ) := hhalf_c
        _ = 1 * (c_out - (p : ℝ)) ^ 1 := by ring
        _ ≤ ((p : ℝ) - 1 / (p : ℝ)) ^ r * (c_out - (p : ℝ)) ^ s := by gcongr
        _ < |((X.eval (p : ℤ) : ℤ) : ℝ)| := hf2
        _ = (p : ℝ) ^ (aX + vX) * (δX : ℝ) := hevX_p_r
        _ < (p : ℝ) ^ (r + s + E1 + 1) := hpow_r
    have hpow := pow_lt_pow_left₀ hstep1 (by positivity) (by omega : m - j ≠ 0)
    rwa [← pow_mul] at hpow
  have hlhs_ge : (p : ℝ) ^ (2 * m + 2 * ℓ) ≤ 2 ^ (m - j + 1) * (c_out / 2) ^ (m - j) := by
    have hnum_nat : p ^ (2 * m + 2 * ℓ) ≤ p ^ (k - j) * d := by
      calc
        p ^ (2 * m + 2 * ℓ) ≤ p ^ (k - j) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ p ^ (k - j) * d := Nat.le_mul_of_pos_right _ hd1
    have hnum_r : (p : ℝ) ^ (2 * m + 2 * ℓ) ≤ (p : ℝ) ^ (k - j) * (d : ℝ) := by
      exact_mod_cast hnum_nat
    rw [div_pow, hpow_cout]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m - j) := by positivity
    calc
      (p : ℝ) ^ (2 * m + 2 * ℓ) ≤ (p : ℝ) ^ (k - j) * (d : ℝ) := hnum_r
      _ = 2 ^ (m - j + 1) * ((1 / 2 : ℝ) * (p : ℝ) ^ (k - j) * (d : ℝ) / (2 : ℝ) ^ (m - j)) := by
        rw [pow_succ]; field_simp
  have h2_le_pE : (2 : ℝ) ^ (m - j + 1) ≤ (p : ℝ) ^ E := by
    have hnat : 2 ^ (m - j + 1) ≤ p ^ E := by
      calc
        2 ^ (m - j + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ p ^ E := Nat.pow_le_pow_left hp2 E
    exact_mod_cast hnat
  have hcomb_r : (p : ℝ) ^ (2 * m + 2 * ℓ) < (p : ℝ) ^ (E + (r + s + E1 + 1) * (m - j)) := by
    calc
      (p : ℝ) ^ (2 * m + 2 * ℓ) ≤ 2 ^ (m - j + 1) * (c_out / 2) ^ (m - j) := hlhs_ge
      _ < (p : ℝ) ^ E * (p : ℝ) ^ ((r + s + E1 + 1) * (m - j)) := by
        have h1 : 2 ^ (m - j + 1) * (c_out / 2) ^ (m - j) ≤
            (p : ℝ) ^ E * (c_out / 2) ^ (m - j) := by gcongr
        have h2 : (p : ℝ) ^ E * (c_out / 2) ^ (m - j) <
            (p : ℝ) ^ E * (p : ℝ) ^ ((r + s + E1 + 1) * (m - j)) := by gcongr
        exact h1.trans_lt h2
      _ = (p : ℝ) ^ (E + (r + s + E1 + 1) * (m - j)) := (pow_add _ _ _).symm
  have hexp_main : 2 * m + 2 * ℓ < E + (r + s + E1 + 1) * (m - j) :=
    (pow_lt_pow_iff_right₀ (by linarith : (1 : ℝ) < (p : ℝ))).mp hcomb_r
  have hval_lt : ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m < 3 * ℓ ^ 2 := by
    have hT_le : ℓ * (ℓ - 1) / 2 ≤ ℓ ^ 2 / 2 :=
      Nat.div_le_div_right (by nlinarith only [show ℓ - 1 ≤ ℓ by omega])
    have hp_m_le : p ^ (m - ℓ) ≤ ℓ := (Nat.pow_le_pow_right hp.pos hmE).trans hpE_le
    have hm_lt : m < 2 * ℓ := by
      have : E ≤ ℓ / 2 := by have := two_mul_le_two_pow' (E + 1); omega
      omega
    have hpm_lt : p ^ (m - ℓ) * m < 2 * ℓ ^ 2 := by nlinarith only [hp_m_le, hm_lt]
    omega
  have h2E1_lt : 2 ^ E1 < 3 * ℓ ^ 2 := by
    have hval_pos : 0 < ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m := by
      have : 0 < p ^ (m - ℓ) * m := Nat.mul_pos (pow_pos hp.pos _) (by omega)
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hpE1_dvd : p ^ E1 ∣ ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m := by
      dsimp [E1]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
    have hpE1_le : p ^ E1 ≤ ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m := Nat.le_of_dvd hval_pos hpE1_dvd
    calc
      2 ^ E1 ≤ p ^ E1 := Nat.pow_le_pow_left hp2 E1
      _ ≤ ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m := hpE1_le
      _ < 3 * ℓ ^ 2 := hval_lt
  have hE1_sq_lt : E1 ^ 2 < 8 * ℓ := by
    have h4 : E1 ^ 4 < (8 * ℓ) ^ 2 := by
      have h1_le_lsq : 1 ≤ ℓ ^ 2 := by nlinarith only [hℓ]
      calc
        E1 ^ 4 ≤ 21 * 2 ^ E1 := pow_four_le_twentyOne_mul_two_pow E1
        _ < 21 * (3 * ℓ ^ 2) := Nat.mul_lt_mul_of_pos_left h2E1_lt (by decide)
        _ < 64 * ℓ ^ 2 := by nlinarith only [h1_le_lsq]
        _ = (8 * ℓ) ^ 2 := by ring
    by_contra hge
    have hle : (8 * ℓ) ^ 2 ≤ (E1 ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hpow4 : (E1 ^ 2) ^ 2 = E1 ^ 4 := by ring
    omega
  have hE_sq_le : 32 * (E - 1) ^ 2 ≤ 9 * ℓ :=
    (thirtyTwo_mul_sub_sq_le_nine_mul_two_pow E hE3).trans (Nat.mul_le_mul_left 9 h2E1_le)
  have h5E1_lt : 5 * E1 * (E - 1) < 8 * ℓ := by
    have hsq : 32 * (5 * E1 * (E - 1)) ^ 2 < 32 * (8 * ℓ) ^ 2 := by
      have h1 : 0 < 32 * (E - 1) ^ 2 := Nat.mul_pos (by decide) (pow_pos (by omega) 2)
      have h1_le_lsq : 1 ≤ ℓ ^ 2 := by nlinarith only [hℓ]
      calc
        32 * (5 * E1 * (E - 1)) ^ 2 = 25 * E1 ^ 2 * (32 * (E - 1) ^ 2) := by ring
        _ < 25 * (8 * ℓ) * (32 * (E - 1) ^ 2) := by nlinarith only [hE1_sq_lt, h1]
        _ ≤ 25 * (8 * ℓ) * (9 * ℓ) := by gcongr
        _ = 1800 * ℓ ^ 2 := by ring
        _ < 2048 * ℓ ^ 2 := by nlinarith only [h1_le_lsq]
        _ = 32 * (8 * ℓ) ^ 2 := by ring
    nlinarith only [hsq]
  have h4E_le : (4 * E + 2) * (E - 1) ≤ 2 * ℓ :=
    (four_mul_add_two_mul_sub_le_two_pow E hE3).trans (Nat.mul_le_mul_left 2 h2E1_le)
  have hfin : (5 * E1 + 4 * E + 2) * (E - 1) < 10 * ℓ := by linarith
  have hmj_le : m - j ≤ E - 1 := by omega
  have hmul1 : (r + s + E1 + 1) * (m - j) * 3 ≤ (5 * E1 + 4 * E + 2) * (E - 1) := by
    calc
      (r + s + E1 + 1) * (m - j) * 3 = 3 * (r + s + E1 + 1) * (m - j) := by ring
      _ ≤ (5 * E1 + 4 * E + 2) * (E - 1) := Nat.mul_le_mul hr_s_bound hmj_le
  have h5E_le_twoPow : ∀ n : ℕ, 3 ≤ n → 5 * n ≤ 2 ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have h3E_le_l : 3 * E ≤ ℓ := by
    have := (h5E_le_twoPow E hE3).trans h2E1_le
    omega
  omega

/-! ### Main Theorem (`irreducible_example2Poly`) -/

private lemma three_mul_sq_le_two_pow_three : ∀ ℓ : ℕ, 3 ≤ ℓ → 3 * ℓ ^ 2 ≤ 2 ^ (3 * ℓ)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | ℓ + 4, _ => by
    have ih := three_mul_sq_le_two_pow_three (ℓ + 3) (by omega)
    have hsq : 3 * (ℓ + 4) ^ 2 ≤ 8 * (3 * (ℓ + 3) ^ 2) := by
      rw [show 8 * (3 * (ℓ + 3) ^ 2) = 3 * (ℓ + 4) ^ 2 + (21 * ℓ ^ 2 + 120 * ℓ + 168) by ring]
      exact Nat.le_add_right _ _
    have hpow : 2 ^ (3 * (ℓ + 4)) = 8 * 2 ^ (3 * (ℓ + 3)) := by
      rw [show 3 * (ℓ + 4) = 3 * (ℓ + 3) + 3 by ring, pow_add]; ring
    omega

/-- Unconditional irreducibility in `ℤ[X]` of Section 3, Example 2
(`JSSK2023v4.tex`, lines 301–314, `arXiv:2309.08502v2`): for every prime `p ≥ 1 + d`,
`2 ≤ ℓ`, `ℓ < j`, `j + 1 ≤ m`, `2 * (m + ℓ) + j ≤ k`, `1 ≤ d`, `p.Coprime (ℓ - 1)`,
and `ε ∈ {1, -1}`, the polynomial `example2Poly p ℓ j m k d ε` is irreducible over `ℤ`
(without needing `k.Coprime ℓ`). -/
theorem irreducible_example2Poly {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hpd : 1 + d ≤ p) (hp_sub : p.Coprime (ℓ - 1)) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example2Poly p ℓ j m k d ε) := by
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    exact irreducible_example2Poly_of_ell_eq_two hp hj hm hk hd1 hpd hε
  · have hℓ3 : 3 ≤ ℓ := by omega
    by_cases hm1 : m = j + 1
    · subst hm1
      exact irreducible_example2Poly_of_m_eq_j_add_one hp hℓ hj hk hd1 hpd hε
    · have hm2 : j + 2 ≤ m := by omega
      set f := example2Poly p ℓ j m k d ε
      have hdeg : f.natDegree = m := natDegree_example2Poly' hℓ hj hm ε
      have hf_nu : ¬ IsUnit f := fun hu ↦ by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨hf_nu, fun f₁ f₂ hmul ↦ ?_⟩
      have hmul' : f = f₁ * f₂ := hmul
      by_contra hboth
      push Not at hboth
      obtain ⟨hnu₁, hnu₂⟩ := hboth
      obtain ⟨P, Q, hP, hQ, aP, aQ, vP, vQ, δP, δQ, hmulPQ, hP_deg, hQ_deg, hPlc, hQlc,
          haP1, haQ1, ha_sum, haP_le, haQ_le, hcompP, hcompQ, hhPQ, hhP0, _, hP0, hQ0,
          hhP1, hhQ1, hPp, hQp, hv_sum, hδ_mul, hndP, hndQ, hP_gt, hQ_gt, hP_fa, hQ_fa⟩ :=
        example2Poly_factor_structure hp hℓ hj hm hk hd1 hpd hp_sub hε hnu₁ hnu₂ hmul'
      have hmulPQ' : f = P * Q := hmulPQ
      have hsepF : ∀ θ : ℂ, aeval θ f = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ :=
        fun θ hθ ↦ norm_lt_or_lt_norm_example2Poly hp hℓ hj hm hk hd1 hε hθ
      have hsepP : ∀ θ : ℂ, aeval θ P = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
        intro θ hθ; apply hsepF; rw [hmulPQ', map_mul, hθ, zero_mul]
      have hsepQ : ∀ θ : ℂ, aeval θ Q = 0 → ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
        intro θ hθ; apply hsepF; rw [hmulPQ', map_mul, hθ, mul_zero]
      have hsepPF : ∀ θ : ℂ, aeval θ P = 0 → aeval θ f = 0 := by
        intro θ hθ; rw [hmulPQ', map_mul, hθ, zero_mul]
      have hsepQF : ∀ θ : ℂ, aeval θ Q = 0 → aeval θ f = 0 := by
        intro θ hθ; rw [hmulPQ', map_mul, hθ, mul_zero]
      have hP0_ne : P.eval 0 ≠ 0 := by
        intro h0
        have := hP0
        rw [h0, Int.natAbs_zero] at this
        exact absurd this.symm (pow_ne_zero _ hp.ne_zero)
      have hQ0_ne : Q.eval 0 ≠ 0 := by
        intro h0
        have := hQ0
        rw [h0, Int.natAbs_zero] at this
        exact absurd this.symm (pow_ne_zero _ hp.ne_zero)
      have hδP1 : 1 ≤ δP := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hδ_mul; omega
      have hδQ1 : 1 ≤ δQ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hδ_mul; omega
      have hδP_d : δP ∣ d := ⟨δQ, hδ_mul.symm⟩
      have hδQ_d : δQ ∣ d := ⟨δP, by rw [mul_comm, hδ_mul]⟩
      have hP_ne0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP_deg
      have hQ_ne0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hQ_deg
      have hhP_deg : hP.natDegree = P.natDegree :=
        natDegree_comp_C_mul_X_eq hp.pos hcompP hP_ne0
      have hhQ_deg : hQ.natDegree = Q.natDegree :=
        natDegree_comp_C_mul_X_eq hp.pos hcompQ hQ_ne0
      by_cases hvP0 : vP = 0
      · rw [hvP0, add_zero] at hPp
        exact contra_vP_eq_zero hp hℓ3 hj hm2 hk hd1 hpd hε haP1 (by omega) haP_le hδP_d hδP1
          rfl hhP_deg hPlc hP0_ne hP0 hPp hcompP hhPQ hhP0 hP_gt hP_fa hsepP hsepPF
      · by_cases hvQ0 : vQ = 0
        · rw [hvQ0, add_zero] at hQp
          exact contra_vQ_eq_zero hp hℓ3 hj hm2 hk hd1 hpd hε haP1 haQ1 ha_sum haQ_le hδQ_d hδQ1
            hQ_deg hQlc hQ0_ne hQ0 hQp hsepQ hsepQF
        · have hvP1 : 1 ≤ vP := by omega
          have hvQ1 : 1 ≤ vQ := by omega
          have hp_hP1 : (p : ℤ) ∣ hP.eval 1 := by
            refine Int.natCast_dvd.mpr ?_
            rw [hhP1]
            exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) δP
          have hp_hQ1 : (p : ℤ) ∣ hQ.eval 1 := by
            refine Int.natCast_dvd.mpr ?_
            rw [hhQ1]
            exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) δQ
          have hp_H2' : (p : ℤ) ∣ (example2ScaledPoly p ℓ j m k d ε).derivative.eval 1 := by
            rw [← hhPQ, derivative_mul, eval_add, eval_mul, eval_mul]
            exact dvd_add (dvd_mul_of_dvd_right hp_hQ1 _) (dvd_mul_of_dvd_left hp_hP1 _)
          have hH2_eq := eval_one_derivative_H2 (p := p) (ℓ := ℓ) (j := j) (m := m) (k := k)
            (d := d) hℓ ε
          have hdvd_T : p ∣ ℓ * (ℓ - 1) / 2 := by
            have h1 : (p : ℤ) ∣ -((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) +
                ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) -
                (p : ℤ) ^ (m - ℓ) * (m : ℤ) := by
              rw [← hH2_eq]; exact hp_H2'
            have hk_dvd : (p : ℤ) ∣ ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) :=
              dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) ε) _)
                _
            have hm_dvd : (p : ℤ) ∣ (p : ℤ) ^ (m - ℓ) * (m : ℤ) :=
              dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
            have hT_z : (p : ℤ) ∣ ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
              have h2 := dvd_add h1 hm_dvd
              rw [sub_add_cancel] at h2
              exact dvd_neg.mp ((dvd_add_left hk_dvd).mp h2)
            exact Int.ofNat_dvd.mp hT_z
          set E := padicValNat p (ℓ * (ℓ - 1) / 2)
          obtain ⟨hE1, _, hp2_four, hpE_le, h2E1_le, hval_ell⟩ :=
            padicValNat_ell_and_tri hp hℓ3 hp_sub hdvd_T
          have : Fact p.Prime := ⟨hp⟩
          by_cases hmE : m - ℓ ≤ E
          · have hE3 : 3 ≤ E := by omega
            have h2E1 : 2 ^ (E + 1) ≤ ℓ := h2E1_le hE3
            set B := ℓ * (ℓ - 1) / 2 + p ^ (m - ℓ) * m
            set E1 := padicValNat p B
            have hB_pos : 0 < B := Nat.add_pos_right _ (Nat.mul_pos (pow_pos hp.pos _) (by omega))
            have hE1_lt : E1 + 1 < k - ℓ := by
              have hB_lt : B < 3 * ℓ ^ 2 := by
                have hT_le : ℓ * (ℓ - 1) / 2 ≤ ℓ ^ 2 / 2 :=
                  Nat.div_le_div_right (by nlinarith only [show ℓ - 1 ≤ ℓ by omega])
                have hp_m_le : p ^ (m - ℓ) ≤ ℓ := (Nat.pow_le_pow_right hp.pos hmE).trans hpE_le
                have hm_lt : m < 2 * ℓ := by
                  have : E ≤ ℓ / 2 := by have := two_mul_le_two_pow' (E + 1); omega
                  omega
                have hpm_lt : p ^ (m - ℓ) * m < 2 * ℓ ^ 2 := by nlinarith only [hp_m_le, hm_lt]
                dsimp [B]; omega
              have h2E1_lt : 2 ^ E1 < 2 ^ (3 * ℓ) := by
                have hpE1_dvd : p ^ E1 ∣ B := by
                  dsimp [E1]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
                have hpE1_le : p ^ E1 ≤ B := Nat.le_of_dvd hB_pos hpE1_dvd
                calc
                  2 ^ E1 ≤ p ^ E1 := Nat.pow_le_pow_left hp.two_le E1
                  _ ≤ B := hpE1_le
                  _ < 3 * ℓ ^ 2 := hB_lt
                  _ ≤ 2 ^ (3 * ℓ) := three_mul_sq_le_two_pow_three ℓ hℓ3
              have hE1_lt3 : E1 < 3 * ℓ :=
                (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2E1_lt
              omega
            have hndvd_H2' : ¬ (p : ℤ) ^ (E1 + 1) ∣
                (example2ScaledPoly p ℓ j m k d ε).derivative.eval 1 := by
              intro h
              rw [hH2_eq] at h
              have hB_z : (-((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) +
                  ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) -
                  (p : ℤ) ^ (m - ℓ) * (m : ℤ)) =
                  ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) - (B : ℤ) := by
                dsimp [B]; ring
              rw [hB_z] at h
              have hk_dvd : (p : ℤ) ^ (E1 + 1) ∣
                  ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) :=
                dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                  (pow_dvd_pow (p : ℤ) (by omega)) ε) _) _
              have hB_dvd : (p : ℤ) ^ (E1 + 1) ∣ (B : ℤ) := (dvd_sub_right hk_dvd).mp h
              have hB_nat : p ^ (E1 + 1) ∣ B := Int.ofNat_dvd.mp hB_dvd
              have hle := (multiplicity_dvd_iff_le hB_pos.ne').mp hB_nat
              rw [← show E1 = multiplicity p B from Nat.padicValNat_def] at hle
              omega
            have hmin_le : min vP vQ ≤ E1 := by
              by_contra hlt
              have hm1 : E1 + 1 ≤ vP := by omega
              have hm2 : E1 + 1 ≤ vQ := by omega
              have hd1' : (p : ℤ) ^ (E1 + 1) ∣ hP.eval 1 :=
                Int.natCast_dvd.mpr ((pow_dvd_pow p hm1).trans
                  (hhP1 ▸ dvd_mul_of_dvd_left dvd_rfl δP))
              have hd2' : (p : ℤ) ^ (E1 + 1) ∣ hQ.eval 1 :=
                Int.natCast_dvd.mpr ((pow_dvd_pow p hm2).trans
                  (hhQ1 ▸ dvd_mul_of_dvd_left dvd_rfl δQ))
              apply hndvd_H2'
              rw [← hhPQ, derivative_mul, eval_add, eval_mul, eval_mul]
              exact dvd_add (dvd_mul_of_dvd_right hd2' _) (dvd_mul_of_dvd_left hd1' _)
            have hP0_ge : (p : ℝ) ^ aP ≤ |((P.eval 0 : ℤ) : ℝ)| := by
              rw [abs_intCast_eq_natAbs, hP0]; push_cast; rfl
            have hQ0_ge : (p : ℝ) ^ aQ ≤ |((Q.eval 0 : ℤ) : ℝ)| := by
              rw [abs_intCast_eq_natAbs, hQ0]
              exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : aQ ≤ m - aP)
            by_cases hvPQ : vP ≤ vQ
            · exact contra_subcase_m_sub_ell_le_E hp hℓ3 hj hm2 hk hd1 hpd hε hmE hE3 hpE_le
                h2E1 hmulPQ (Or.inl rfl) hP_deg hPlc hP0_ne haP1 haP_le hδP_d hP0_ge hPp
                hvP1 (by dsimp [E1, B] at hmin_le; omega) hsepF
            · exact contra_subcase_m_sub_ell_le_E hp hℓ3 hj hm2 hk hd1 hpd hε hmE hE3 hpE_le
                h2E1 hmulPQ (Or.inr rfl) hQ_deg hQlc hQ0_ne haQ1 haQ_le hδQ_d hQ0_ge hQp
                hvQ1 (by dsimp [E1, B] at hmin_le; omega) hsepF
          · have hmE' : E + 1 ≤ m - ℓ := by omega
            have hndvd_H2' : ¬ (p : ℤ) ^ (E + 1) ∣
                (example2ScaledPoly p ℓ j m k d ε).derivative.eval 1 := by
              intro h
              rw [hH2_eq] at h
              have hk_dvd : (p : ℤ) ^ (E + 1) ∣
                  ε * (p : ℤ) ^ (k - ℓ) * (d : ℤ) * (j : ℤ) :=
                dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                  (pow_dvd_pow (p : ℤ) (by omega)) ε) _) _
              have hm_dvd : (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ (m - ℓ) * (m : ℤ) :=
                dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hmE') _
              have hT_z : (p : ℤ) ^ (E + 1) ∣ ((ℓ * (ℓ - 1) / 2 : ℕ) : ℤ) := by
                have h2 := dvd_add h hm_dvd
                rw [sub_add_cancel] at h2
                exact dvd_neg.mp ((dvd_add_left hk_dvd).mp h2)
              have hT_pos : 0 < ℓ * (ℓ - 1) / 2 := by
                have : 2 ≤ ℓ * (ℓ - 1) := by nlinarith only [hℓ3, show 2 ≤ ℓ - 1 by omega]
                exact Nat.div_pos this (by decide)
              have hle := (multiplicity_dvd_iff_le hT_pos.ne').mp (Int.ofNat_dvd.mp hT_z)
              rw [← show E = multiplicity p (ℓ * (ℓ - 1) / 2) from Nat.padicValNat_def] at hle
              omega
            have hmin_le : min vP vQ ≤ E := by
              by_contra hlt
              have hm1 : E + 1 ≤ vP := by omega
              have hm2 : E + 1 ≤ vQ := by omega
              have hd1' : (p : ℤ) ^ (E + 1) ∣ hP.eval 1 :=
                Int.natCast_dvd.mpr ((pow_dvd_pow p hm1).trans
                  (hhP1 ▸ dvd_mul_of_dvd_left dvd_rfl δP))
              have hd2' : (p : ℤ) ^ (E + 1) ∣ hQ.eval 1 :=
                Int.natCast_dvd.mpr ((pow_dvd_pow p hm2).trans
                  (hhQ1 ▸ dvd_mul_of_dvd_left dvd_rfl δQ))
              apply hndvd_H2'
              rw [← hhPQ, derivative_mul, eval_add, eval_mul, eval_mul]
              exact dvd_add (dvd_mul_of_dvd_right hd2' _) (dvd_mul_of_dvd_left hd1' _)
            have hP0_ge : (p : ℝ) ^ aP ≤ |((P.eval 0 : ℤ) : ℝ)| := by
              rw [abs_intCast_eq_natAbs, hP0]; push_cast; rfl
            have hP0_eq_r : |((P.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ aP := by
              rw [abs_intCast_eq_natAbs, hP0]; push_cast; rfl
            have hQ0_ge : (p : ℝ) ^ aQ ≤ |((Q.eval 0 : ℤ) : ℝ)| := by
              rw [abs_intCast_eq_natAbs, hQ0]
              exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : aQ ≤ m - aP)
            have hQ0_eq_r : |((Q.eval 0 : ℤ) : ℝ)| = (p : ℝ) ^ (m - aP) := by
              rw [abs_intCast_eq_natAbs, hQ0]; push_cast; rfl
            by_cases hvPQ : vP ≤ vQ
            · have hb := ostrowski_bound_of_E_add_one_le hp hℓ3 hj hm2 hk hd1 hpd hε rfl hmE'
                hE1 hval_ell hpE_le hv_sum (by omega : vP ≤ E) hhPQ ha_sum hP_gt hQ_gt hP_fa
                hQ_fa hhP1 hhQ1 hδP1 hδQ1 hndP hndQ (Or.inl ⟨rfl, rfl⟩) hndvd_H2'
              exact contra_subcase_E_add_one_le hp hℓ3 hj hm2 hk hd1 hpd hε haP1 (by omega)
                haP_le hvP1 hδP_d hδP1 hp2_four hmulPQ
                (Or.inl ⟨rfl, rfl, hhP0, hP0_eq_r⟩) rfl hP_deg hhP_deg hPlc hP0_ne hP0_ge hPp
                hcompP hhPQ hP_gt hP_fa hb.1 hb.2.1 hb.2.2 hsepF
            · have hb := ostrowski_bound_of_E_add_one_le hp hℓ3 hj hm2 hk hd1 hpd hε rfl hmE'
                hE1 hval_ell hpE_le hv_sum (by omega : vQ ≤ E) hhPQ ha_sum hP_gt hQ_gt hP_fa
                hQ_fa hhP1 hhQ1 hδP1 hδQ1 hndP hndQ (Or.inr ⟨rfl, rfl⟩) hndvd_H2'
              have hhQP : hQ * hP = example2ScaledPoly p ℓ j m k d ε := by rw [mul_comm, hhPQ]
              exact contra_subcase_E_add_one_le hp hℓ3 hj hm2 hk hd1 hpd hε haQ1 (by omega)
                haQ_le hvQ1 hδQ_d hδQ1 hp2_four hmulPQ
                (Or.inr ⟨rfl, by omega, by omega, hQ0_eq_r⟩) rfl hQ_deg hhQ_deg hQlc hQ0_ne
                hQ0_ge hQp hcompQ hhQP hQ_gt hQ_fa hb.1 hb.2.1 hb.2.2 hsepF

end Papers.arxiv_2309_08502
