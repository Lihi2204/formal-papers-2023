module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Rishu Garg, "Some
   factorization results on polynomials having integer coefficients", arXiv:2311.15611,
   https://arxiv.org/abs/2311.15611, DOI: https://doi.org/10.1080/00927872.2023.2301530.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15611.FactorCountHelpers

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pellet Root-Separation and Dominant-Coefficient Factorization

Pellet-based root-separation factorization criteria over $\mathbb{Z}[X]$ and the main
dominant-coefficient factorization theorem via the rescaled polynomial $b^{m - 1} f(X / b)$,
isolated inside `Papers.arxiv_2311_15611`:
1. Compiling counterexamples showing that primitivity and $a_0 \neq 0$ are both necessary for
   root-separation factor counting, together with the repaired theorem
   `irredFactorCount_le_of_pellet_separation`.
2. `irredFactorCount_le_of_dominant_coeff_div` (strengthened without the redundant $\delta \le 1$
   or $m \ge 2$ hypotheses) plus the witness `th4_nonprimitive_rescaled_witness` showing that
   `rescaledDiv` itself can fail to be primitive and therefore requires `Polynomial.primPart`.

## Main declarations

- `lemma2_counterexample_nonprimitive`, `lemma2_counterexample_coeff_zero`,
  `irredFactorCount_le_of_pellet_separation`: errata disproofs and sharp repair for
  root-separation factor counting.
- `irredFactorCount_le_of_dominant_coeff_div`, `th4_nonprimitive_rescaled_witness`: general
  dominant-coefficient factorization theorem and non-primitive rescaled polynomial witness.

## Source correspondence

Read against `arXiv:2311.15611v1` (`JSRG-2023v1.tex`):
- Section 3, `\label{L2}` (lines 283–287):
  `lemma2_counterexample_nonprimitive`, `lemma2_counterexample_coeff_zero`,
  `irredFactorCount_le_of_pellet_separation`.
- Section 2, `\label{th:4}` (lines 144–150):
  `irredFactorCount_le_of_dominant_coeff_div`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15611

open Polynomial

section Helpers

private lemma card_roots_pred_multiset_prod (p : ℂ → Prop) [DecidablePred p] :
    ∀ s : Multiset (ℤ[X]), (0 : ℤ[X]) ∉ s →
      (((s.prod.map (Int.castRingHom ℂ)).roots).filter p).card =
        (s.map fun u ↦ (((u.map (Int.castRingHom ℂ)).roots).filter p).card).sum := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons u s ih =>
    have hu0 : u ≠ 0 := fun h0 ↦ hs (h0 ▸ Multiset.mem_cons_self 0 s)
    have hzero : (0 : ℤ[X]) ∉ s := fun h0 ↦ hs (Multiset.mem_cons_of_mem h0)
    have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero hzero
    have hU0 : u.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hu0
    have hS0 : s.prod.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hs0
    rw [Multiset.prod_cons, Polynomial.map_mul, roots_mul (mul_ne_zero hU0 hS0),
      Multiset.filter_add, Multiset.card_add, ih hzero, Multiset.map_cons, Multiset.sum_cons]

private lemma card_le_sum_of_forall_one_le {α : Type*} (s : Multiset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : s.card ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, add_comm s.card 1, Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (hf a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx))

private lemma irreducible_X_sub_C_int (a : ℤ) : Irreducible (X - C a : ℤ[X]) := by
  have hm : (X - C a : ℤ[X]).Monic := monic_X_sub_C a
  have hd : (X - C a : ℤ[X]).natDegree = 1 := natDegree_X_sub_C a
  refine irreducible_of_isPrimitive_of_min_natDegree_eq_zero hm.isPrimitive ?_ fun u v huv ↦ ?_
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hu0 : u ≠ 0 := left_ne_zero_of_mul (huv ▸ hm.ne_zero)
    have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv ▸ hm.ne_zero)
    have hdeg_add := natDegree_mul hu0 hv0
    rw [← huv, hd] at hdeg_add
    omega

private lemma irreducible_C_two_int : Irreducible (C (2 : ℤ) : ℤ[X]) := by
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases isUnit_int_poly_iff.mp hu with h | h <;>
      have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 0) h <;> simp at hc
  · have hne : (C (2 : ℤ) : ℤ[X]) ≠ 0 := by simp
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
    have hdeg_add : a.natDegree + b.natDegree = 0 := by
      rw [← natDegree_mul ha0 hb0, ← hab, natDegree_C]
    have haC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hbC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hc2 : (2 : ℤ) = a.coeff 0 * b.coeff 0 := by
      simpa using congrArg (fun p : ℤ[X] ↦ p.coeff 0) hab
    have hirr2 : Irreducible (2 : ℤ) :=
      (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
    rcases hirr2.isUnit_or_isUnit hc2 with hua | hub
    · left; rw [haC]; exact isUnit_C.mpr hua
    · right; rw [hbC]; exact isUnit_C.mpr hub

end Helpers

section PelletSeparation

/-- **Erratum counterexample (missing primitivity)**: $g(X) = 2 (X - 2) = -4 + 2 X$ in
$\mathbb{Z}[X]$ has $m = 1$, $j = 0$, $g(0) \neq 0$, $0$ zeros in $\{|z| < 1 / 2\}$, and $1$ zero
in $\{|z| > 1\}$, yet $g$ is a product of $2 > 1 = m - j$ irreducible factors in $\mathbb{Z}[X]$. -/
theorem lemma2_counterexample_nonprimitive :
    ∃ g : ℤ[X], g.natDegree ≤ 1 ∧ g.coeff 0 ≠ 0 ∧ g.coeff 1 ≠ 0 ∧
      ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ < 1 / |(g.coeff 1 : ℝ)|).card = 0 ∧
      ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 < ‖z‖).card = 1 - 0 ∧
      ¬ g.IsPrimitive ∧ 1 - 0 < g.irredFactorCount := by
  let g : ℤ[X] := C 2 * (X - C 2)
  have hg_exp : g = C (-4) * X ^ 0 + C 2 * X ^ 1 := by
    dsimp only [g]
    simp only [pow_zero, mul_one, pow_one, map_neg, map_ofNat]
    ring
  have hg0 : g.coeff 0 = -4 := by
    rw [hg_exp]; simp only [coeff_add, coeff_C_mul_X_pow]; decide
  have hg1 : g.coeff 1 = 2 := by
    rw [hg_exp]; simp only [coeff_add, coeff_C_mul_X_pow]; decide
  have hg_above : ∀ k > 1, g.coeff k = 0 := fun k hk ↦ by
    rw [hg_exp]
    simp only [coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), add_zero]
  have hdeg : g.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr hg_above
  have hroots : (g.map (Int.castRingHom ℂ)).roots = {(2 : ℂ)} := by
    have hmap : g.map (Int.castRingHom ℂ) = C (2 : ℂ) * (X - C (2 : ℂ)) := by
      dsimp only [g]
      rw [Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, eq_intCast, Int.cast_ofNat]
    rw [hmap, roots_C_mul _ (by norm_num), roots_X_sub_C]
  have hnot_prim : ¬ g.IsPrimitive := fun hp ↦ by
    have hdvd : C (2 : ℤ) ∣ g := ⟨X - C 2, rfl⟩
    have hu := isPrimitive_iff_isUnit_of_C_dvd.mp hp 2 hdvd
    have := Int.isUnit_iff.mp hu
    omega
  have hcount : g.irredFactorCount = 2 := by
    rw [show g = C (2 : ℤ) * (X - C 2) from rfl,
      irredFactorCount_mul (by simp) (monic_X_sub_C (2 : ℤ)).ne_zero,
      irredFactorCount_of_irreducible irreducible_C_two_int,
      irredFactorCount_of_irreducible (irreducible_X_sub_C_int 2)]
  refine ⟨g, hdeg, by omega, by omega, ?_, ?_, hnot_prim, by rw [hcount]; decide⟩
  · rw [hroots, hg1, Multiset.filter_singleton,
      ite_eq_right (by norm_num : ¬ ‖(2 : ℂ)‖ < 1 / |((2 : ℤ) : ℝ)|)]
    rfl
  · rw [hroots, Multiset.filter_singleton, ite_eq_left (by norm_num : 1 < ‖(2 : ℂ)‖),
      Multiset.card_singleton]

/-- **Erratum counterexample (missing $a_0 \neq 0$)**: the primitive polynomial
$g(X) = X (X - 2) = -2 X + X^2 \in \mathbb{Z}[X]$ has $m = 2$, $j = 1$, $1$ zero in $\{|z| < 1\}$,
and $1$ zero in $\{|z| > 1\}$, yet $g$ is a product of $2 > 1 = m - j$ irreducible factors in
$\mathbb{Z}[X]$. -/
theorem lemma2_counterexample_coeff_zero :
    ∃ g : ℤ[X], g.IsPrimitive ∧ g.natDegree ≤ 2 ∧ g.coeff 2 ≠ 0 ∧
      ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ < 1 / |(g.coeff 2 : ℝ)|).card = 1 ∧
      ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 < ‖z‖).card = 2 - 1 ∧
      2 - 1 < g.irredFactorCount := by
  let g : ℤ[X] := X * (X - C 2)
  have hg_monic : g.Monic := monic_X.mul (monic_X_sub_C 2)
  have hg2 : g.coeff 2 = 1 := by
    have hdeg2 : g.natDegree = 2 := by
      have h1 : (X : ℤ[X]).natDegree = 1 := natDegree_X
      have h2 : (X - C (2 : ℤ) : ℤ[X]).natDegree = 1 := natDegree_X_sub_C 2
      dsimp only [g]
      rw [natDegree_mul X_ne_zero (monic_X_sub_C (2 : ℤ)).ne_zero, h1, h2]
    simpa [Monic, leadingCoeff, hdeg2] using hg_monic
  have hdeg : g.natDegree ≤ 2 := by
    have h1 : (X : ℤ[X]).natDegree = 1 := natDegree_X
    have h2 : (X - C (2 : ℤ) : ℤ[X]).natDegree = 1 := natDegree_X_sub_C 2
    dsimp only [g]
    rw [natDegree_mul X_ne_zero (monic_X_sub_C (2 : ℤ)).ne_zero, h1, h2]
  have hroots : (g.map (Int.castRingHom ℂ)).roots = {(0 : ℂ), (2 : ℂ)} := by
    have hmap : g.map (Int.castRingHom ℂ) = X * (X - C (2 : ℂ)) := by
      dsimp only [g]
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eq_intCast, Int.cast_ofNat]
    rw [hmap, roots_mul (mul_ne_zero X_ne_zero (monic_X_sub_C (2 : ℂ)).ne_zero),
      roots_X, roots_X_sub_C]
    rfl
  have hX_irr : Irreducible (X : ℤ[X]) := by
    simpa using irreducible_X_sub_C_int 0
  have hcount : g.irredFactorCount = 2 := by
    rw [show g = X * (X - C 2) from rfl,
      irredFactorCount_mul X_ne_zero (monic_X_sub_C (2 : ℤ)).ne_zero,
      irredFactorCount_of_irreducible hX_irr,
      irredFactorCount_of_irreducible (irreducible_X_sub_C_int 2)]
  refine ⟨g, hg_monic.isPrimitive, hdeg, by omega, ?_, ?_, by rw [hcount]; decide⟩
  · rw [hroots, hg2]
    have h0 : ‖(0 : ℂ)‖ < 1 / |((1 : ℤ) : ℝ)| := by norm_num
    have h2 : ¬ ‖(2 : ℂ)‖ < 1 / |((1 : ℤ) : ℝ)| := by norm_num
    rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_pos ({(2 : ℂ)}) h0,
      Multiset.filter_singleton, ite_eq_right h2]
    rfl
  · rw [hroots]
    have h0 : ¬ 1 < ‖(0 : ℂ)‖ := by norm_num
    have h2 : 1 < ‖(2 : ℂ)‖ := by norm_num
    rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_neg ({(2 : ℂ)}) h0,
      Multiset.filter_singleton, ite_eq_left h2]
    rfl

/-- **Repaired Pellet root-separation factorization lemma**: if $g \in \mathbb{Z}[X]$ is
primitive with $\deg g \le m$, $g(0) \neq 0$, $g_m \neq 0$, $j < m$, $j$ complex roots of $g$ lie
in $\{|z| < 1 / |g_m|\}$, and $m - j$ complex roots lie in $\{|z| > 1\}$, then $g$ has at most
$m - j$ irreducible factors in $\mathbb{Z}[X]$. -/
theorem irredFactorCount_le_of_pellet_separation {g : ℤ[X]} {m j : ℕ} (hg_prim : g.IsPrimitive)
    (hjm : j < m) (hdeg : g.natDegree ≤ m) (hg0 : g.coeff 0 ≠ 0) (hgm : g.coeff m ≠ 0)
    (hroots_in :
      ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ ‖z‖ < 1 / |(g.coeff m : ℝ)|).card = j)
    (hroots_out : ((g.map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 < ‖z‖).card = m - j) :
    g.irredFactorCount ≤ m - j := by
  have hg_ne : g ≠ 0 := hg_prim.ne_zero
  have hg_deg : g.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hdeg hgm
  let φ := Int.castRingHom ℂ
  let G : ℂ[X] := g.map φ
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg_ne
  have hG_card : G.roots.card = m := by
    rw [← (IsAlgClosed.splits G).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective Int.cast_injective, hg_deg]
  have hgm_ge1 : (1 : ℝ) ≤ |(g.coeff m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hgm
  have hgm_pos : (0 : ℝ) < |(g.coeff m : ℝ)| := by linarith
  have hinv_le1 : 1 / |(g.coeff m : ℝ)| ≤ 1 := div_le_one_of_le₀ hgm_ge1 hgm_pos.le
  have hinv_pos : 0 < 1 / |(g.coeff m : ℝ)| := div_pos zero_lt_one hgm_pos
  have hroot_dich : ∀ z : ℂ, aeval z g = 0 → ‖z‖ < 1 / |(g.coeff m : ℝ)| ∨ 1 < ‖z‖ := by
    intro z hz
    by_contra! hneither
    have hz_mem : z ∈ G.roots := (mem_roots hG0).mpr (by
      rwa [aeval_def, eval₂_eq_eval_map] at hz)
    let B : Multiset ℂ := G.roots.filter fun w ↦ ¬ 1 < ‖w‖
    have hsplit : G.roots.card = (G.roots.filter fun w ↦ 1 < ‖w‖).card + B.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hB_card : B.card = j := by
      rw [hG_card, hroots_out] at hsplit
      omega
    have hAin_eq : (G.roots.filter fun w ↦ ‖w‖ < 1 / |(g.coeff m : ℝ)|) =
        B.filter fun w ↦ ‖w‖ < 1 / |(g.coeff m : ℝ)| := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun w _ ↦
        ⟨fun hw ↦ ⟨hw, fun hgt ↦ absurd (hgt.trans hw) (not_lt.mpr hinv_le1)⟩, And.left⟩
    have hB_split : B.card =
        (B.filter fun w ↦ ‖w‖ < 1 / |(g.coeff m : ℝ)|).card +
          (B.filter fun w ↦ ¬ ‖w‖ < 1 / |(g.coeff m : ℝ)|).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hzero : (B.filter fun w ↦ ¬ ‖w‖ < 1 / |(g.coeff m : ℝ)|).card = 0 := by
      rw [← hAin_eq, hroots_in, hB_card] at hB_split
      omega
    have hmem_bad : z ∈ B.filter fun w ↦ ¬ ‖w‖ < 1 / |(g.coeff m : ℝ)| :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hz_mem, not_lt.mpr hneither.2⟩,
        not_lt.mpr hneither.1⟩
    rw [Multiset.card_eq_zero] at hzero
    rw [hzero] at hmem_bad
    exact Multiset.notMem_zero z hmem_bad
  set fac := UniqueFactorizationMonoid.factors g
  have hfac_zero : (0 : ℤ[X]) ∉ fac := fun h0 ↦
    (UniqueFactorizationMonoid.irreducible_of_factor 0 h0).ne_zero rfl
  have hfac_outer : ∀ u ∈ fac, 1 ≤ (((u.map φ).roots).filter fun z ↦ 1 < ‖z‖).card := by
    intro u hu
    have hu_irr : Irreducible u := UniqueFactorizationMonoid.irreducible_of_factor u hu
    have hu_dvd : u ∣ g :=
      (Multiset.dvd_prod hu).trans (UniqueFactorizationMonoid.factors_prod hg_ne).dvd
    have hu_deg : 1 ≤ u.natDegree :=
      one_le_natDegree_of_isPrimitive_of_irreducible_dvd hg_prim hu_irr hu_dvd
    have hu_has_outer : ∃ z : ℂ, aeval z u = 0 ∧ 1 < ‖z‖ := by
      by_contra! hno
      have hu_in : ∀ z : ℂ, aeval z u = 0 → ‖z‖ < 1 / |(g.coeff m : ℝ)| := fun z hz ↦ by
        obtain ⟨v, hv⟩ := hu_dvd
        have hzg : aeval z g = 0 := by rw [hv, aeval_mul, hz, zero_mul]
        rcases hroot_dich z hzg with hin | hout
        · exact hin
        · exact absurd hout (not_lt.mpr (hno z hz))
      have hbound := abs_coeff_zero_lt_abs_leadingCoeff_mul_pow hu_deg hinv_pos hu_in
      have hu0_ge1 : (1 : ℝ) ≤ |(u.coeff 0 : ℝ)| := by
        have hu0_dvd : u.coeff 0 ∣ g.coeff 0 := by
          obtain ⟨v, hv⟩ := hu_dvd
          exact ⟨v.coeff 0, by rw [hv, mul_coeff_zero]⟩
        have hu0_ne : u.coeff 0 ≠ 0 := fun h0 ↦ hg0 (eq_zero_of_zero_dvd (h0 ▸ hu0_dvd))
        exact_mod_cast Int.one_le_abs hu0_ne
      have hulc_le : |(u.leadingCoeff : ℝ)| ≤ |(g.coeff m : ℝ)| := by
        have hlc_eq : g.leadingCoeff = g.coeff m := by rw [leadingCoeff, hg_deg]
        have hlc_dvd : u.leadingCoeff ∣ g.coeff m :=
          hlc_eq ▸ leadingCoeff_dvd_leadingCoeff hu_dvd
        have hnat : u.leadingCoeff.natAbs ≤ (g.coeff m).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hgm) (Int.natAbs_dvd_natAbs.mpr hlc_dvd)
        rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        exact_mod_cast hnat
      have hpow_le : (1 / |(g.coeff m : ℝ)|) ^ u.natDegree ≤ 1 / |(g.coeff m : ℝ)| := by
        calc (1 / |(g.coeff m : ℝ)|) ^ u.natDegree
            ≤ (1 / |(g.coeff m : ℝ)|) ^ 1 :=
              pow_le_pow_of_le_one hinv_pos.le hinv_le1 hu_deg
          _ = 1 / |(g.coeff m : ℝ)| := pow_one _
      have hrhs_le : |(u.leadingCoeff : ℝ)| * (1 / |(g.coeff m : ℝ)|) ^ u.natDegree ≤ 1 := by
        calc |(u.leadingCoeff : ℝ)| * (1 / |(g.coeff m : ℝ)|) ^ u.natDegree
            ≤ |(g.coeff m : ℝ)| * (1 / |(g.coeff m : ℝ)|) :=
              mul_le_mul hulc_le hpow_le (pow_nonneg hinv_pos.le _) hgm_pos.le
          _ = 1 := mul_one_div_cancel hgm_pos.ne'
      linarith
    rcases hu_has_outer with ⟨z, hz, hz_gt⟩
    have hU0 : u.map φ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hu_irr.ne_zero
    have hz_mem : z ∈ (u.map φ).roots := (mem_roots hU0).mpr (by
      rwa [aeval_def, eval₂_eq_eval_map] at hz)
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨hz_mem, hz_gt⟩⟩
  have hprod_roots :
      (G.roots.filter fun z ↦ 1 < ‖z‖).card =
        (fac.map fun u ↦ (((u.map φ).roots).filter fun z ↦ 1 < ‖z‖).card).sum := by
    have hsum := card_roots_pred_multiset_prod (fun z : ℂ ↦ 1 < ‖z‖) fac hfac_zero
    rcases factors_prod_eq_or_neg hg_ne with heq | heq
    · dsimp only [G, φ]
      rw [← heq]
      exact hsum
    · have hneg : (fac.prod.map φ).roots = G.roots := by
        rw [heq, Polynomial.map_neg, roots_neg]
      rw [← hneg]
      exact hsum
  have hcard_le := card_le_sum_of_forall_one_le fac
    (fun u ↦ (((u.map φ).roots).filter fun z ↦ 1 < ‖z‖).card) hfac_outer
  rw [irredFactorCount_def]
  change fac.card ≤ m - j
  calc fac.card
      ≤ (fac.map fun u ↦ (((u.map φ).roots).filter fun z ↦ 1 < ‖z‖).card).sum := hcard_le
    _ = (G.roots.filter fun z ↦ 1 < ‖z‖).card := hprod_roots.symm
    _ = m - j := hroots_out

end PelletSeparation

section DominantCoeffFactorization

/-- **Non-primitivity witness for rescaling**: $f(X) = 1 + 8 X + 4 X^2 \in \mathbb{Z}[X]$ is
primitive, yet `rescaledDiv f 2 2 = 2 + 8 X + 2 X^2` has content $2$ and is not primitive, showing
why downstream Pellet arguments must pass through `Polynomial.primPart`. -/
theorem th4_nonprimitive_rescaled_witness :
    let f : ℤ[X] := 1 + 8 * X + 4 * X ^ 2
    f.IsPrimitive ∧ ¬ (rescaledDiv f 2 2).IsPrimitive := by
  intro f
  let f₀ : ℤ[X] := C 1 * X ^ 0 + C 8 * X ^ 1 + C 4 * X ^ 2
  have hf_eq : f = f₀ := by simp [f, f₀]
  rw [hf_eq]
  have hf_c0 : f₀.coeff 0 = 1 := by simp only [f₀, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f₀.coeff 1 = 8 := by simp only [f₀, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f₀.coeff 2 = 4 := by simp only [f₀, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_prim : f₀.IsPrimitive :=
    isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      isUnit_of_dvd_one (by simpa [hf_c0] using (C_dvd_iff_dvd_coeff r f₀).mp hr 0)
  have hnot : ¬ (rescaledDiv f₀ 2 2).IsPrimitive := by
    intro hprim
    have hdvd : C (2 : ℤ) ∣ rescaledDiv f₀ 2 2 := by
      refine (C_dvd_iff_dvd_coeff 2 (rescaledDiv f₀ 2 2)).mpr fun k ↦ ?_
      rcases lt_trichotomy k 2 with hk | rfl | hk
      · rw [coeff_rescaledDiv_of_lt f₀ hk 2]
        interval_cases k <;> simp [hf_c0, hf_c1]
      · rw [coeff_rescaledDiv_self]
        simp [hf_c2]
      · rw [coeff_rescaledDiv_of_gt f₀ hk 2]
        exact dvd_zero _
    have hu := isPrimitive_iff_isUnit_of_C_dvd.mp hprim 2 hdvd
    have := Int.isUnit_iff.mp hu
    omega
  exact ⟨hf_prim, hnot⟩

/-- **Dominant-coefficient factorization criterion**: if $f \in \mathbb{Z}[X]$ is primitive with
$\deg f \le m$, $f(0) \neq 0$, $f_m \neq 0$, $b \ge 1$ divides $f_m$, $\delta \ge 1 / b$, and
$$|f_j| > \sum_{0 \le i < j} |f_i| |f_m|^{j - i} + \sum_{j < i \le m} |f_i| \delta^{i - j}$$
for some $j < m$, then $f$ has at most $m - j$ irreducible factors in $\mathbb{Z}[X]$; in
particular, if $j = m - 1$, then $f$ is irreducible. -/
theorem irredFactorCount_le_of_dominant_coeff_div {f : ℤ[X]} {m j : ℕ} {b : ℤ} {δ : ℝ}
    (hf_prim : f.IsPrimitive) (hjm : j < m) (hdeg : f.natDegree ≤ m)
    (hf0 : f.coeff 0 ≠ 0) (hfm : f.coeff m ≠ 0) (hb_pos : 1 ≤ b) (hb_dvd : b ∣ f.coeff m)
    (hδ : (1 : ℝ) / (b : ℝ) ≤ δ)
    (hdom :
      (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) +
          ∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * δ ^ (i - j) <
        |(f.coeff j : ℝ)|) :
    f.irredFactorCount ≤ m - j ∧ (j = m - 1 → Irreducible f) := by
  have hm_pos : 1 ≤ m := by omega
  have hb_ne : b ≠ 0 := by omega
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
  have ham_pos : (0 : ℝ) < |(f.coeff m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hfm)
  have hb_le_am : (b : ℝ) ≤ |(f.coeff m : ℝ)| := by
    have h1 : b ≤ |f.coeff m| := Int.le_of_dvd (abs_pos.mpr hfm) (by
      rcases abs_choice (f.coeff m) with h | h <;> simp [h, hb_dvd])
    exact_mod_cast h1
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos zero_lt_one hb_real_pos) hδ
  have ham_inv_le_δ : 1 / |(f.coeff m : ℝ)| ≤ δ :=
    (one_div_le_one_div_of_le hb_real_pos hb_le_am).trans hδ
  set g : ℤ[X] := rescaledDiv f m b
  let φ := Int.castRingHom ℂ
  set G : ℂ[X] := g.map φ
  have hg_ne : g ≠ 0 := rescaledDiv_ne_zero hf_prim.ne_zero hdeg hb_ne hb_dvd
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg_ne
  have hg_deg_above : ∀ i > m, G.coeff i = 0 := fun i hi ↦ by
    rw [coeff_map, coeff_rescaledDiv_of_gt f hi b, map_zero]
  have hG_norm_lt : ∀ i < m, ‖G.coeff i‖ = |(f.coeff i : ℝ)| * (b : ℝ) ^ (m - 1 - i) :=
    fun i hi ↦ by
      rw [coeff_map, eq_intCast, Complex.norm_intCast, coeff_rescaledDiv_of_lt f hi b]
      push_cast
      rw [abs_mul, abs_pow, abs_of_pos hb_real_pos]
  have hG_norm_self : ‖G.coeff m‖ = |(f.coeff m : ℝ)| / (b : ℝ) := by
    rw [coeff_map, eq_intCast, Complex.norm_intCast, coeff_rescaledDiv_self,
      Int.cast_div hb_dvd (Int.cast_ne_zero.mpr hb_ne), abs_div, abs_of_pos hb_real_pos]
  have herase_split : ∀ w : ℕ → ℝ,
      ∑ i ∈ (Finset.range (m + 1)).erase j, w i =
        (∑ i ∈ Finset.range j, w i) + ∑ i ∈ Finset.Ioc j m, w i := fun w ↦ by
    have herase : (Finset.range (m + 1)).erase j = Finset.range j ∪ Finset.Ioc j m := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ioc j m) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2
        omega
    rw [herase, Finset.sum_union hdisj]
  set r₁ : ℝ := (b : ℝ) / |(f.coeff m : ℝ)|
  have hr₁_pos : 0 < r₁ := div_pos hb_real_pos ham_pos
  have hr₁_le1 : r₁ ≤ 1 := div_le_one_of_le₀ hb_le_am ham_pos.le
  set C₁ : ℝ := (b : ℝ) ^ (m - 1) / |(f.coeff m : ℝ)| ^ j
  have hC₁_pos : 0 < C₁ := div_pos (pow_pos hb_real_pos _) (pow_pos ham_pos _)
  have hdom₁ : ∑ i ∈ (Finset.range (m + 1)).erase j, ‖G.coeff i‖ * r₁ ^ i <
      ‖G.coeff j‖ * r₁ ^ j := by
    have hrhs : ‖G.coeff j‖ * r₁ ^ j = |(f.coeff j : ℝ)| * C₁ := by
      rw [hG_norm_lt j hjm]
      have hpow_b : (b : ℝ) ^ (m - 1 - j) * (b : ℝ) ^ j = (b : ℝ) ^ (m - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      simp only [r₁, C₁, div_pow]
      linear_combination (|(f.coeff j : ℝ)| / |(f.coeff m : ℝ)| ^ j) * hpow_b
    have hlow : ∑ i ∈ Finset.range j, ‖G.coeff i‖ * r₁ ^ i ≤
        (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) * C₁ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ le_of_eq ?_
      have hij : i < j := Finset.mem_range.mp hi
      have him : i < m := hij.trans hjm
      rw [hG_norm_lt i him]
      have hpow_b : (b : ℝ) ^ (m - 1 - i) * (b : ℝ) ^ i = (b : ℝ) ^ (m - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow_m : |(f.coeff m : ℝ)| ^ (j - i) * |(f.coeff m : ℝ)| ^ i =
          |(f.coeff m : ℝ)| ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hij.le]
      simp only [r₁, C₁, div_pow]
      field_simp [ham_pos.ne']
      linear_combination |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ j * hpow_b -
        |(f.coeff i : ℝ)| * (b : ℝ) ^ (m - 1) * hpow_m
    have hhigh : ∑ i ∈ Finset.Ioc j m, ‖G.coeff i‖ * r₁ ^ i ≤
        (∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * δ ^ (i - j)) * C₁ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_Ioc.mp hi
      have hle_pow : (1 / |(f.coeff m : ℝ)|) ^ (i - j) ≤ δ ^ (i - j) :=
        pow_le_pow_left₀ (by positivity) ham_inv_le_δ _
      rcases lt_or_eq_of_le hi'.2 with him | him
      · have hterm_eq : ‖G.coeff i‖ * r₁ ^ i =
            |(f.coeff i : ℝ)| * (1 / |(f.coeff m : ℝ)|) ^ (i - j) * C₁ := by
          rw [hG_norm_lt i him]
          have hpow_b : (b : ℝ) ^ (m - 1 - i) * (b : ℝ) ^ i = (b : ℝ) ^ (m - 1) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hpow_m : (1 / |(f.coeff m : ℝ)|) ^ (i - j) / |(f.coeff m : ℝ)| ^ j =
              1 / |(f.coeff m : ℝ)| ^ i := by
            rw [one_div, one_div, inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_add,
              Nat.sub_add_cancel hi'.1.le]
          calc (|(f.coeff i : ℝ)| * (b : ℝ) ^ (m - 1 - i)) * r₁ ^ i
              = |(f.coeff i : ℝ)| * ((b : ℝ) ^ (m - 1 - i) * (b : ℝ) ^ i) *
                  (1 / |(f.coeff m : ℝ)| ^ i) := by simp only [r₁, div_pow]; ring
            _ = |(f.coeff i : ℝ)| * (b : ℝ) ^ (m - 1) *
                  ((1 / |(f.coeff m : ℝ)|) ^ (i - j) / |(f.coeff m : ℝ)| ^ j) := by
                rw [hpow_b, hpow_m]
            _ = |(f.coeff i : ℝ)| * (1 / |(f.coeff m : ℝ)|) ^ (i - j) * C₁ := by
                dsimp only [C₁]; ring
        rw [hterm_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_pow (abs_nonneg _)) hC₁_pos.le
      · rw [him]
        have hterm_eq : ‖G.coeff m‖ * r₁ ^ m =
            |(f.coeff m : ℝ)| * (1 / |(f.coeff m : ℝ)|) ^ (m - j) * C₁ := by
          rw [hG_norm_self]
          have hpow_b : (b : ℝ) ^ (m - 1) * (b : ℝ) = (b : ℝ) ^ m := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          have hpow_m : (1 / |(f.coeff m : ℝ)|) ^ (m - j) / |(f.coeff m : ℝ)| ^ j =
              1 / |(f.coeff m : ℝ)| ^ m := by
            rw [one_div, one_div, inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_add,
              Nat.sub_add_cancel hjm.le]
          calc (|(f.coeff m : ℝ)| / (b : ℝ)) * r₁ ^ m
              = (|(f.coeff m : ℝ)| / (b : ℝ)) * ((b : ℝ) ^ m / |(f.coeff m : ℝ)| ^ m) := by
                simp only [r₁, div_pow]
            _ = (|(f.coeff m : ℝ)| / (b : ℝ)) *
                  (((b : ℝ) ^ (m - 1) * (b : ℝ)) * (1 / |(f.coeff m : ℝ)| ^ m)) := by
                rw [hpow_b]; ring
            _ = |(f.coeff m : ℝ)| * (b : ℝ) ^ (m - 1) * (1 / |(f.coeff m : ℝ)| ^ m) := by
                field_simp [hb_real_pos.ne']
            _ = |(f.coeff m : ℝ)| * (1 / |(f.coeff m : ℝ)|) ^ (m - j) * C₁ := by
                rw [← hpow_m]; dsimp only [C₁]; ring
        rw [hterm_eq]
        have hle_m : (1 / |(f.coeff m : ℝ)|) ^ (m - j) ≤ δ ^ (m - j) := by
          simpa [him] using hle_pow
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_m (abs_nonneg _)) hC₁_pos.le
    rw [herase_split, hrhs]
    have hlt := mul_lt_mul_of_pos_right hdom hC₁_pos
    linarith
  set C₂ : ℝ := (b : ℝ) ^ (m - 1 - j)
  have hC₂_pos : 0 < C₂ := pow_pos hb_real_pos _
  have hdom₂ : ∑ i ∈ (Finset.range (m + 1)).erase j, ‖G.coeff i‖ * (1 : ℝ) ^ i <
      ‖G.coeff j‖ * (1 : ℝ) ^ j := by
    have hrhs : ‖G.coeff j‖ * (1 : ℝ) ^ j = |(f.coeff j : ℝ)| * C₂ := by
      rw [one_pow, mul_one, hG_norm_lt j hjm]
    have hlow : ∑ i ∈ Finset.range j, ‖G.coeff i‖ * (1 : ℝ) ^ i ≤
        (∑ i ∈ Finset.range j, |(f.coeff i : ℝ)| * |(f.coeff m : ℝ)| ^ (j - i)) * C₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      have him : i < m := hij.trans hjm
      rw [one_pow, mul_one, hG_norm_lt i him]
      have hpow_b : (b : ℝ) ^ (m - 1 - i) = (b : ℝ) ^ (j - i) * C₂ := by
        dsimp only [C₂]
        rw [← pow_add, show (j - i) + (m - 1 - j) = m - 1 - i by omega]
      rw [hpow_b, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_real_pos.le hb_le_am _) (abs_nonneg _))
        hC₂_pos.le
    have hhigh : ∑ i ∈ Finset.Ioc j m, ‖G.coeff i‖ * (1 : ℝ) ^ i ≤
        (∑ i ∈ Finset.Ioc j m, |(f.coeff i : ℝ)| * δ ^ (i - j)) * C₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_Ioc.mp hi
      have hle_pow : (1 / (b : ℝ)) ^ (i - j) ≤ δ ^ (i - j) :=
        pow_le_pow_left₀ (by positivity) hδ _
      rcases lt_or_eq_of_le hi'.2 with him | him
      · have hterm_eq : ‖G.coeff i‖ * (1 : ℝ) ^ i =
            |(f.coeff i : ℝ)| * (1 / (b : ℝ)) ^ (i - j) * C₂ := by
          rw [one_pow, mul_one, hG_norm_lt i him]
          have hpow_b : (b : ℝ) ^ (i - j) * (b : ℝ) ^ (m - 1 - i) = C₂ := by
            dsimp only [C₂]
            rw [← pow_add, show (i - j) + (m - 1 - i) = m - 1 - j by omega]
          rw [one_div, inv_pow, ← hpow_b]
          field_simp [hb_real_pos.ne']
        rw [hterm_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_pow (abs_nonneg _)) hC₂_pos.le
      · rw [him]
        have hterm_eq : ‖G.coeff m‖ * (1 : ℝ) ^ m =
            |(f.coeff m : ℝ)| * (1 / (b : ℝ)) ^ (m - j) * C₂ := by
          rw [one_pow, mul_one, hG_norm_self]
          have hpow_b : C₂ * (b : ℝ) = (b : ℝ) ^ (m - j) := by
            dsimp only [C₂]
            conv_rhs => rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ]
          rw [one_div, inv_pow, ← hpow_b]
          field_simp [hb_real_pos.ne']
        rw [hterm_eq]
        have hle_m : (1 / (b : ℝ)) ^ (m - j) ≤ δ ^ (m - j) := by
          simpa [him] using hle_pow
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_m (abs_nonneg _)) hC₂_pos.le
    rw [herase_split, hrhs]
    have hlt := mul_lt_mul_of_pos_right hdom hC₂_pos
    linarith
  have hcard_r1 : (G.roots.filter fun z ↦ ‖z‖ < r₁).card = j :=
    card_roots_lt_eq_of_pellet hg_deg_above hjm.le hr₁_pos hdom₁
  have hannulus : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ 1 → G.eval z ≠ 0 := fun z hz₁ hz₂ ↦
    eval_ne_zero_annulus_of_pellet hg_deg_above hjm.le hr₁_pos hdom₁ hdom₂ hz₁ hz₂
  set gp : ℤ[X] := g.primPart
  have hgp_prim : gp.IsPrimitive := isPrimitive_primPart g
  have hgp_ne : gp ≠ 0 := hgp_prim.ne_zero
  have hc0 : g.content ≠ 0 := content_eq_zero_iff.not.mpr hg_ne
  have hG_roots_eq : (gp.map φ).roots = G.roots := by
    have hG_eq : G = C (g.content : ℂ) * gp.map φ := by
      conv_lhs =>
        rw [show G = g.map φ from rfl, g.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
      simp [φ, gp, eq_intCast]
    rw [hG_eq, roots_C_mul _ (Int.cast_ne_zero.mpr hc0)]
  have hg_deg : g.natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_rescaledDiv_le f m b) ?_
    rw [coeff_rescaledDiv_self]
    intro h0
    apply hfm
    rw [← Int.mul_ediv_cancel' hb_dvd, h0, mul_zero]
  have hgp_deg_eq : gp.natDegree = m := by
    dsimp only [gp]
    rw [natDegree_primPart, hg_deg]
  have hgp0 : gp.coeff 0 ≠ 0 := by
    intro h0
    apply hf0
    have hprod : g.coeff 0 = g.content * gp.coeff 0 := by
      conv_lhs => rw [g.eq_C_content_mul_primPart, coeff_C_mul]
    rw [h0, mul_zero, coeff_rescaledDiv_of_lt f hm_pos b] at hprod
    have := mul_eq_zero.mp hprod
    exact this.resolve_right (pow_ne_zero _ hb_ne)
  have hgpm : gp.coeff m ≠ 0 := by
    rw [← hgp_deg_eq, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hgp_ne
  have hgp_m_le : |(gp.coeff m : ℝ)| ≤ |(g.coeff m : ℝ)| := by
    have hle : |gp.coeff m| ≤ |g.coeff m| := abs_primPart_coeff_le hg_ne m
    exact_mod_cast hle
  have hgp_m_ge1 : (1 : ℝ) ≤ |(gp.coeff m : ℝ)| := by exact_mod_cast Int.one_le_abs hgpm
  have hr₁_le_inv : r₁ ≤ 1 / |(gp.coeff m : ℝ)| := by
    have hr1_eq : r₁ = 1 / |(g.coeff m : ℝ)| := by
      have hgm_norm : |(g.coeff m : ℝ)| = |(f.coeff m : ℝ)| / (b : ℝ) := by
        simpa [G, φ, Complex.norm_intCast] using hG_norm_self
      rw [hgm_norm, one_div_div]
    rw [hr1_eq]
    exact one_div_le_one_div_of_le (by linarith) hgp_m_le
  have hinv_le1 : 1 / |(gp.coeff m : ℝ)| ≤ 1 := div_le_one_of_le₀ hgp_m_ge1 (by linarith)
  have hroot_no_annulus : ∀ z ∈ G.roots, ‖z‖ < r₁ ∨ 1 < ‖z‖ := fun z hz ↦ by
    by_contra! hboth
    exact hannulus z hboth.1 hboth.2 ((mem_roots hG0).mp hz)
  have hGP_in :
      ((gp.map φ).roots.filter fun z ↦ ‖z‖ < 1 / |(gp.coeff m : ℝ)|).card = j := by
    rw [hG_roots_eq]
    have hcongr : (G.roots.filter fun z ↦ ‖z‖ < 1 / |(gp.coeff m : ℝ)|) =
        G.roots.filter fun z ↦ ‖z‖ < r₁ := by
      refine Multiset.filter_congr fun z hz ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ hlt.trans_le hr₁_le_inv⟩
      rcases hroot_no_annulus z hz with hin | hout
      · exact hin
      · exact absurd (hout.trans hlt) (not_lt.mpr hinv_le1)
    rw [hcongr, hcard_r1]
  have hGP_out : ((gp.map φ).roots.filter fun z ↦ 1 < ‖z‖).card = m - j := by
    rw [hG_roots_eq]
    have hcongr : (G.roots.filter fun z ↦ 1 < ‖z‖) = G.roots.filter fun z ↦ ¬ ‖z‖ < r₁ := by
      refine Multiset.filter_congr fun z hz ↦ ⟨fun hout hlt ↦ ?_, fun hnot ↦ ?_⟩
      · linarith [hlt.trans_le hr₁_le1]
      · exact (hroot_no_annulus z hz).resolve_left hnot
    have hG_card : G.roots.card = m := by
      rw [← (IsAlgClosed.splits G).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective Int.cast_injective, hg_deg]
    have hsplit : G.roots.card =
        (G.roots.filter fun z ↦ ‖z‖ < r₁).card + (G.roots.filter fun z ↦ ¬ ‖z‖ < r₁).card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    rw [hG_card, hcard_r1] at hsplit
    rw [hcongr]
    omega
  have hcount_gp :=
    irredFactorCount_le_of_pellet_separation hgp_prim hjm hgp_deg_eq.le hgp0 hgpm hGP_in hGP_out
  rw [irredFactorCount_primPart_rescaledDiv_eq_of_isPrimitive
    hf_prim hdeg hm_pos hb_ne hb_dvd] at hcount_gp
  refine ⟨hcount_gp, fun hj_eq ↦ ?_⟩
  have hle1 : f.irredFactorCount ≤ 1 := by omega
  have hf_deg : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hdeg hfm
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  exact irreducible_of_isPrimitive_of_irredFactorCount_le_one hf_prim hf_nu hle1

end DominantCoeffFactorization

end Papers.arxiv_2311_15611
