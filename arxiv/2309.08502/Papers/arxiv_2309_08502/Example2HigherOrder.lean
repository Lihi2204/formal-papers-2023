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
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.Polynomial.RootLocation
import Papers.arxiv_2309_08502.MainTheorems

/-!
# Exact-Exponent Annular Separation and Higher-Order Irreducibility for Example 2 (`example2Poly`)

This module complements `Papers.arxiv_2309_08502.Examples` for Section 3, Example 2
(`JSSK2023v4.tex`, lines 301–314) of Jitender Singh and Sanjeev Kumar, *Irreducibility via
location of zeros* (`arXiv:2309.08502v1`), proving full complex zero separation under the paper's
exact exponent bound `2 * (m + ℓ) + j ≤ k`, unconditional irreducibility for `ℓ = 2`, and
unconditional irreducibility for all `ℓ ≥ 2` when `m = j + 1`.

## Main declarations

* `Papers.arxiv_2309_08502.annulus_dom_example2Poly`,
  `Papers.arxiv_2309_08502.annulus_dom_example2Poly_inv_prime`,
  `Papers.arxiv_2309_08502.norm_lt_or_lt_norm_example2Poly`: unscaled annular dominance and full
  complex zero separation `‖θ‖ < 1 / p ∨ p ^ 2 < ‖θ‖` for `example2Poly p ℓ j m k d ε` under the
  paper's exact exponent bound `2 * (m + ℓ) + j ≤ k` (using `α = 1, β = p ^ 2` together with
  `α = 1 / p, β = 1`).
* `Papers.arxiv_2309_08502.irreducible_example2Poly_of_ell_eq_two`: unconditional irreducibility of
  `example2Poly p 2 j m k d ε` under the exact parameter hypotheses of Example 2.
* `Papers.arxiv_2309_08502.irreducible_example2Poly_of_m_eq_j_add_one`: unconditional
  irreducibility of `example2Poly p ℓ j (j + 1) k d ε` for all `ℓ ≥ 2` under the exact parameter
  hypotheses of Example 2 (via Pellet's root count at radius `p ^ 2`).
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Private root-product, `p`-adic content, and Ostrowski-weight helpers -/

private lemma natDegree_pos_of_isPrimitive_of_not_isUnit {g : ℤ[X]} (hg : g.IsPrimitive)
    (hnu : ¬ IsUnit g) : 0 < g.natDegree := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · exfalso
    have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hu : IsUnit (g.coeff 0) := hg (g.coeff 0) ⟨1, by rw [mul_one, ← hg_eq]⟩
    exact hnu (hg_eq ▸ hu.map C)
  · exact hpos

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma natAbs_eps_mul_natCast {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (a : ℕ) :
    (ε * (a : ℤ)).natAbs = a := by
  rcases hε with rfl | rfl <;> simp

private lemma natAbs_eps_mul_pow_mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p e d : ℕ) :
    (ε * (p : ℤ) ^ e * (d : ℤ)).natAbs = p ^ e * d := by
  rcases hε with rfl | rfl <;> simp [Int.natAbs_mul]

private lemma abs_cast_eps_mul_pow_mul' {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p e d : ℕ) :
    |((ε * (p : ℤ) ^ e * (d : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ e * (d : ℝ) := by
  have hε_abs : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
  push_cast
  rw [abs_mul, abs_mul, hε_abs, one_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), abs_of_nonneg (Nat.cast_nonneg d)]

private lemma sum_pow_range_lt' {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, p ^ i < p ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := sum_pow_range_lt' hp n
    calc
      ∑ i ∈ Finset.range n, p ^ i + p ^ n < p ^ n + p ^ n := by omega
      _ = 2 * p ^ n := (two_mul _).symm
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp

private lemma sum_pow_injOn_lt' {p B : ℕ} (hp : 2 ≤ p) {s : Finset ℕ} {e : ℕ → ℕ}
    (hinj : Set.InjOn e s) (hB : ∀ i ∈ s, e i < B) : ∑ i ∈ s, p ^ e i < p ^ B := by
  have hle : ∑ i ∈ s, p ^ e i ≤ ∑ r ∈ Finset.range B, p ^ r := by
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (hB i hi)
  exact hle.trans_lt (sum_pow_range_lt' hp B)

private lemma nat_lt_pow_self' {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_lt_pow_self' hp n
    have hp1 : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
    rw [pow_succ']
    calc
      n + 1 < p ^ n + p ^ n := by omega
      _ = 2 * p ^ n := (two_mul _).symm
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma list_prod_gt_pow :
    ∀ {L : List ℝ} {c : ℝ}, 0 ≤ c → L ≠ [] → (∀ r ∈ L, c < r) → c ^ L.length < L.prod
  | [], _, _, hne, _ => absurd rfl hne
  | [r], c, _, _, hr => by simpa using hr r (by simp)
  | r :: s :: rest, c, hc, _, hr => by
    have hr0 : c < r := hr r (by simp)
    have htail : c ^ (s :: rest).length < (s :: rest).prod :=
      list_prod_gt_pow hc (List.cons_ne_nil s rest) fun x hx ↦ hr x (List.mem_cons_of_mem r hx)
    simpa [List.length_cons, List.prod_cons, pow_succ'] using
      mul_lt_mul'' hr0 htail hc (pow_nonneg hc _)

private lemma multiset_prod_gt_pow {M : Multiset ℝ} {c : ℝ} (hc : 0 ≤ c) (hne : M ≠ 0)
    (hgt : ∀ r ∈ M, c < r) : c ^ M.card < M.prod := by
  have hlen : M.toList.length = M.card := Multiset.length_toList M
  have hlne : M.toList ≠ [] := fun h ↦ hne (Multiset.card_eq_zero.mp (by rw [← hlen, h]; rfl))
  rw [← hlen, ← Multiset.prod_toList]
  exact list_prod_gt_pow hc hlne fun r hr ↦ hgt r (Multiset.mem_toList.mp hr)

private lemma list_prod_lt_pow :
    ∀ {L : List ℝ} {c : ℝ}, L ≠ [] → (∀ r ∈ L, 0 ≤ r ∧ r < c) → L.prod < c ^ L.length
  | [], _, hne, _ => absurd rfl hne
  | [r], _, _, hr => by simpa using (hr r (by simp)).2
  | r :: s :: rest, c, _, hr => by
    have hr0 := hr r (by simp)
    have htail : (s :: rest).prod < c ^ (s :: rest).length :=
      list_prod_lt_pow (List.cons_ne_nil s rest) fun x hx ↦ hr x (List.mem_cons_of_mem r hx)
    have htail_nn : 0 ≤ (s :: rest).prod :=
      List.prod_nonneg fun x hx ↦ (hr x (List.mem_cons_of_mem r hx)).1
    simpa [List.length_cons, List.prod_cons, pow_succ'] using
      mul_lt_mul'' hr0.2 htail hr0.1 htail_nn

private lemma abs_eval_eq_abs_leadingCoeff_mul_prod_roots (P : ℤ[X]) (x : ℤ) :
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
  calc
    |((P.eval x : ℤ) : ℝ)| = ‖((P.eval x : ℤ) : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖Q.eval (x : ℂ)‖ := by rw [hQ_eval]
    _ = ‖Q.leadingCoeff * (Q.roots.map ((x : ℂ) - ·)).prod‖ := by
      rw [hQ_splits.eval_eq_prod_roots (x : ℂ)]
    _ = |((P.leadingCoeff : ℤ) : ℝ)| * (Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖).prod := by
      rw [norm_mul, norm_multiset_prod, Multiset.map_map, hnorm_lc]; rfl

private lemma abs_eval_zero_lt_abs_leadingCoeff_mul_pow {P : ℤ[X]} (hP : 0 < P.natDegree)
    {c : ℝ} (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < c) :
    |((P.eval 0 : ℤ) : ℝ)| < |((P.leadingCoeff : ℤ) : ℝ)| * c ^ P.natDegree := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hlc_pos : 0 < |((P.leadingCoeff : ℤ) : ℝ)| := by
    rw [abs_intCast_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let M : Multiset ℝ := Q.roots.map fun θ ↦ ‖((0 : ℤ) : ℂ) - θ‖
  have hM_len : M.toList.length = P.natDegree := by
    rw [Multiset.length_toList, Multiset.card_map, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hM_ne : M.toList ≠ [] := by
    intro h
    have h0 : M.toList.length = 0 := by simp [h]
    omega
  have hM_lt : ∀ r ∈ M.toList, 0 ≤ r ∧ r < c := by
    intro r hr
    rcases Multiset.mem_map.mp (Multiset.mem_toList.mp hr) with ⟨θ, hθ_mem, rfl⟩
    have hroot : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ_mem
    have haeval : Polynomial.aeval θ P = 0 := by rwa [← Polynomial.eval_map_algebraMap]
    simpa using hsep θ haeval
  have hprod_lt : M.prod < c ^ P.natDegree := by
    rw [← hM_len, ← Multiset.prod_toList]
    exact list_prod_lt_pow hM_ne hM_lt
  rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots P 0]
  exact mul_lt_mul_of_pos_left hprod_lt hlc_pos

private lemma abs_leadingCoeff_mul_pow_lt_abs_eval {P : ℤ[X]} (hP : 0 < P.natDegree) {x : ℤ}
    {c : ℝ} (hc : 0 ≤ c) (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → c < ‖(x : ℂ) - θ‖) :
    |((P.leadingCoeff : ℤ) : ℝ)| * c ^ P.natDegree < |((P.eval x : ℤ) : ℝ)| := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hlc_pos : 0 < |((P.leadingCoeff : ℤ) : ℝ)| := by
    rw [abs_intCast_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let M : Multiset ℝ := Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖
  have hM_card : M.card = P.natDegree := by
    rw [Multiset.card_map, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hM_ne : M ≠ 0 := fun h ↦ by rw [h, Multiset.card_zero] at hM_card; omega
  have hM_gt : ∀ r ∈ M, c < r := by
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨θ, hθ_mem, rfl⟩
    have hroot : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ_mem
    have haeval : Polynomial.aeval θ P = 0 := by rwa [← Polynomial.eval_map_algebraMap]
    exact hsep θ haeval
  rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots P x]
  exact mul_lt_mul_of_pos_left (hM_card ▸ multiset_prod_gt_pow hc hM_ne hM_gt) hlc_pos

private lemma abs_eval_gt_of_outer_root_of_deg_ge_two {P : ℤ[X]} (hP : 2 ≤ P.natDegree)
    (hlc : P.leadingCoeff.natAbs = 1) {x : ℤ} {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → c < ‖(x : ℂ) - θ‖)
    (houter : ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧ B < ‖(x : ℂ) - θ‖) :
    B * c ^ (P.natDegree - 1) < |((P.eval x : ℤ) : ℝ)| := by
  let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h1 := hQ_deg.symm.trans (congr_arg Polynomial.natDegree h0)
    rw [Polynomial.natDegree_zero] at h1
    exact (by omega : P.natDegree ≠ 0) h1
  let M : Multiset ℝ := Q.roots.map fun θ ↦ ‖(x : ℂ) - θ‖
  have hM_card : M.card = P.natDegree := by
    rw [Multiset.card_map, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  obtain ⟨θ₀, hθ₀_aeval, hθ₀_gt⟩ := houter
  have hθ₀_mem : θ₀ ∈ Q.roots := by
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact hθ₀_aeval
  let r₀ := ‖(x : ℂ) - θ₀‖
  have hr₀_mem : r₀ ∈ M := Multiset.mem_map_of_mem _ hθ₀_mem
  have hM'_card : (M.erase r₀).card = P.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem hr₀_mem, hM_card, Nat.pred_eq_sub_one]
  have hM'_ne : M.erase r₀ ≠ 0 := fun h ↦ by
    rw [h, Multiset.card_zero] at hM'_card; omega
  have hM'_gt : ∀ r ∈ M.erase r₀, c < r := by
    intro r hr
    rcases Multiset.mem_map.mp (Multiset.mem_of_mem_erase hr) with ⟨θ, hθ_mem, rfl⟩
    have hroot : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ_mem
    have haeval : Polynomial.aeval θ P = 0 := by rwa [← Polynomial.eval_map_algebraMap]
    exact hsep θ haeval
  have hprod_erase : c ^ (P.natDegree - 1) < (M.erase r₀).prod :=
    hM'_card ▸ multiset_prod_gt_pow hc hM'_ne hM'_gt
  have hprod_M : B * c ^ (P.natDegree - 1) < M.prod := by
    rw [← Multiset.cons_erase hr₀_mem, Multiset.prod_cons]
    exact mul_lt_mul'' hθ₀_gt hprod_erase hB (pow_nonneg hc _)
  rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots P x, abs_intCast_eq_natAbs, hlc,
    Nat.cast_one, one_mul]
  exact hprod_M

private lemma exists_outer_root_of_one_lt_eval_zero {P : ℤ[X]} (hP : 0 < P.natDegree)
    (hlc : P.leadingCoeff.natAbs = 1) (h0 : 1 < (P.eval 0).natAbs)
    {β : ℝ} (hsep : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < 1 ∨ β < ‖θ‖) :
    ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧ β < ‖θ‖ := by
  by_contra hno
  push Not at hno
  have hlt1 : ∀ θ : ℂ, Polynomial.aeval θ P = 0 → ‖θ‖ < 1 :=
    fun θ hθ ↦ (hsep θ hθ).resolve_right (by linarith [hno θ hθ])
  have hbound := abs_eval_zero_lt_abs_leadingCoeff_mul_pow hP hlt1
  rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs, hlc, Nat.cast_one, one_pow, mul_one] at hbound
  have hnat : (P.eval 0).natAbs < 1 := by exact_mod_cast hbound
  omega

private lemma coeff_finset_sum_loc {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff ℤ i) g s

private lemma exists_eq_pow_mul_not_forall_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {P : ℤ[X]}, P ≠ 0 →
      ∃ (a : ℕ) (Q : ℤ[X]), P = C ((p : ℤ) ^ a) * Q ∧ ¬ ∀ i, (p : ℤ) ∣ Q.coeff i := by
  intro P hP
  induction hn : P.leadingCoeff.natAbs using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hall : ∀ i, (p : ℤ) ∣ P.coeff i
    · have hdvd_C : C (p : ℤ) ∣ P := by
        refine ⟨∑ i ∈ P.support, monomial i (P.coeff i / (p : ℤ)), ?_⟩
        ext i
        rw [Polynomial.coeff_C_mul, coeff_finset_sum_loc]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          Polynomial.mem_support_iff]
        split_ifs with hi
        · exact (Int.mul_ediv_cancel' (hall i)).symm
        · rw [not_not.mp hi, mul_zero]
      rcases hdvd_C with ⟨Q', hQ'⟩
      have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hP (by simp [hQ', h0])
      have hlc_eq : P.leadingCoeff = (p : ℤ) * Q'.leadingCoeff := by
        rw [hQ', Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hQ'_lt : Q'.leadingCoeff.natAbs < m := by
        rw [← hn, hlc_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left
          (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ'_ne)) hp.one_lt
      obtain ⟨a, Q, hQ_eq, hQ_ndvd⟩ := ih Q'.leadingCoeff.natAbs hQ'_lt hQ'_ne rfl
      refine ⟨a + 1, Q, ?_, hQ_ndvd⟩
      rw [hQ', hQ_eq, ← mul_assoc, ← C_mul, ← pow_succ']
    · exact ⟨0, P, by simp, hall⟩

private lemma not_forall_dvd_coeff_mul {p : ℕ} (hp : p.Prime) {A B : ℤ[X]}
    (hA : ¬ ∀ i, (p : ℤ) ∣ A.coeff i) (hB : ¬ ∀ j, (p : ℤ) ∣ B.coeff j) :
    ¬ ∀ k, (p : ℤ) ∣ (A * B).coeff k := by
  classical
  have hA_ex : ∃ i, ¬ (p : ℤ) ∣ A.coeff i := by push Not at hA; exact hA
  have hB_ex : ∃ j, ¬ (p : ℤ) ∣ B.coeff j := by push Not at hB; exact hB
  let i₀ := Nat.find hA_ex
  let j₀ := Nat.find hB_ex
  have hi₀ : ¬ (p : ℤ) ∣ A.coeff i₀ := Nat.find_spec hA_ex
  have hj₀ : ¬ (p : ℤ) ∣ B.coeff j₀ := Nat.find_spec hB_ex
  intro hall
  have hcoeff := hall (i₀ + j₀)
  rw [Polynomial.coeff_mul] at hcoeff
  rw [← Finset.add_sum_erase (Finset.antidiagonal (i₀ + j₀))
    (fun x ↦ A.coeff x.1 * B.coeff x.2) (a := (i₀, j₀)) (Finset.mem_antidiagonal.mpr rfl)] at hcoeff
  have hrest : (p : ℤ) ∣
      ∑ ij ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), A.coeff ij.1 * B.coeff ij.2 := by
    refine Finset.dvd_sum fun ij hij ↦ ?_
    obtain ⟨hne, hanti⟩ := Finset.mem_erase.mp hij
    have hsum : ij.1 + ij.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hanti
    rcases lt_trichotomy ij.1 i₀ with hlt | heq | hgt
    · exact dvd_mul_of_dvd_left (by simpa using Nat.find_min hA_ex hlt) _
    · exfalso; exact hne (Prod.ext heq (by omega))
    · have hj_lt : ij.2 < j₀ := by omega
      exact dvd_mul_of_dvd_right (by simpa using Nat.find_min hB_ex hj_lt) _
  have hp_mul := (dvd_add_left hrest).mp hcoeff
  have hp_nat : p ∣ (A.coeff i₀ * B.coeff j₀).natAbs := Int.ofNat_dvd_left.mp hp_mul
  rw [Int.natAbs_mul] at hp_nat
  rcases hp.dvd_mul.mp hp_nat with h1 | h2
  · exact hi₀ (Int.ofNat_dvd_left.mpr h1)
  · exact hj₀ (Int.ofNat_dvd_left.mpr h2)

private lemma comp_C_mul_X_factor {p ℓ : ℕ} (hp : p.Prime) {F A B H : ℤ[X]}
    (hmul : F = A * B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hcomp : F.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ ℓ) * H)
    (hH : ¬ ∀ i, (p : ℤ) ∣ H.coeff i) :
    ∃ (a₁ a₂ : ℕ) (h₁ h₂ : ℤ[X]),
      a₁ + a₂ = ℓ ∧
      A.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a₁) * h₁ ∧
      B.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a₂) * h₂ ∧
      h₁ * h₂ = H ∧
      (¬ ∀ i, (p : ℤ) ∣ h₁.coeff i) ∧
      (¬ ∀ i, (p : ℤ) ∣ h₂.coeff i) := by
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hinj_comp : ∀ {P : ℤ[X]}, P ≠ 0 → P.comp (C (p : ℤ) * X) ≠ 0 := by
    intro P hP h0
    have hext : ∀ i, P.coeff i = 0 := fun i ↦ by
      have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff i) h0
      rw [Polynomial.coeff_zero] at hci
      have hcomp_i : (P.comp (C (p : ℤ) * X)).coeff i = (p : ℤ) ^ i * P.coeff i := by
        rw [Polynomial.comp_C_mul_X_coeff]; ring
      rw [hcomp_i] at hci
      exact (mul_eq_zero.mp hci).resolve_left (pow_ne_zero i hp_ne)
    exact hP (by ext i; simp [hext i])
  obtain ⟨a₁, h₁, h₁_eq, h₁_ndvd⟩ := exists_eq_pow_mul_not_forall_dvd hp (hinj_comp hA)
  obtain ⟨a₂, h₂, h₂_eq, h₂_ndvd⟩ := exists_eq_pow_mul_not_forall_dvd hp (hinj_comp hB)
  have hprod_eq : C ((p : ℤ) ^ ℓ) * H = C ((p : ℤ) ^ (a₁ + a₂)) * (h₁ * h₂) := by
    rw [← hcomp, hmul, Polynomial.mul_comp, h₁_eq, h₂_eq, pow_add, C_mul]
    ring
  have hmul_ndvd : ¬ ∀ i, (p : ℤ) ∣ (h₁ * h₂).coeff i :=
    not_forall_dvd_coeff_mul hp h₁_ndvd h₂_ndvd
  have ha_eq : a₁ + a₂ = ℓ := by
    rcases lt_trichotomy (a₁ + a₂) ℓ with hlt | heq | hgt
    · exfalso
      have hpow_eq : (p : ℤ) ^ ℓ = (p : ℤ) ^ (a₁ + a₂) * (p : ℤ) ^ (ℓ - (a₁ + a₂)) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow_eq, C_mul, mul_assoc] at hprod_eq
      have hcancel := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero (a₁ + a₂) hp_ne)) hprod_eq
      apply hmul_ndvd
      intro i
      rw [← hcancel, Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
    · exact heq
    · exfalso
      have hpow_eq : (p : ℤ) ^ (a₁ + a₂) = (p : ℤ) ^ ℓ * (p : ℤ) ^ (a₁ + a₂ - ℓ) := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow_eq, C_mul, mul_assoc] at hprod_eq
      have hcancel := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero ℓ hp_ne)) hprod_eq
      apply hH
      intro i
      rw [hcancel, Polynomial.coeff_C_mul]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
  have hH_eq : h₁ * h₂ = H := by
    rw [ha_eq] at hprod_eq
    exact (mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero ℓ hp_ne)) hprod_eq).symm
  exact ⟨a₁, a₂, h₁, h₂, ha_eq, h₁_eq, h₂_eq, hH_eq, h₁_ndvd, h₂_ndvd⟩

private lemma prime_dvd_of_mul_eq_prime_pow_mul_of_lt {p k d : ℕ} (hp : p.Prime)
    (hpd : ¬ p ∣ d) {x y : ℤ} (hxy : x.natAbs * y.natAbs = p ^ k * d)
    (hx_gt : d < x.natAbs) : (p : ℤ) ∣ x := by
  by_contra hpx
  have hpx_nat : ¬ p ∣ x.natAbs := fun hd ↦ hpx (Int.ofNat_dvd_left.mpr hd)
  have hcop : x.natAbs.Coprime (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hpx_nat).symm.pow_right k
  have hdvd : x.natAbs ∣ d := hcop.dvd_of_dvd_mul_left ⟨y.natAbs, hxy.symm⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hpd (h0 ▸ dvd_zero p)
  exact hx_gt.not_ge (Nat.le_of_dvd hd_pos hdvd)

private lemma pow_dvd_of_prime_pow_mul_eq {p : ℕ} (hp : p.Prime) {a b e d : ℕ}
    (hpd : ¬ p ∣ d) (hab : a * b = p ^ e * d) :
    ∃ r₁ r₂ δ₁ δ₂ : ℕ, r₁ + r₂ = e ∧ δ₁ * δ₂ = d ∧ a = p ^ r₁ * δ₁ ∧ b = p ^ r₂ * δ₂ ∧
      ¬ p ∣ δ₁ ∧ ¬ p ∣ δ₂ := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hpd (h0 ▸ dvd_zero p)
  have hmul_pos : 0 < p ^ e * d := mul_pos (pow_pos hp.pos e) hd_pos
  have ha_pos : 0 < a :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hab; exact hmul_pos.ne' hab.symm
  have hb_pos : 0 < b :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hab; exact hmul_pos.ne' hab.symm
  have hex : ∀ {x : ℕ}, 0 < x → ∃ r δ, x = p ^ r * δ ∧ ¬ p ∣ δ := by
    intro x hx
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hpx : p ∣ x
      · rcases hpx with ⟨x', rfl⟩
        have hx' : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
        have hlt : x' < p * x' := lt_mul_of_one_lt_left hx' hp.one_lt
        obtain ⟨r, δ, rfl, hnd⟩ := ih x' hlt hx'
        exact ⟨r + 1, δ, by rw [pow_succ', mul_assoc], hnd⟩
      · exact ⟨0, x, by simp, hpx⟩
  obtain ⟨r₁, δ₁, ha_eq, hδ₁⟩ := hex ha_pos
  obtain ⟨r₂, δ₂, hb_eq, hδ₂⟩ := hex hb_pos
  have heq : p ^ (r₁ + r₂) * (δ₁ * δ₂) = p ^ e * d := by
    calc p ^ (r₁ + r₂) * (δ₁ * δ₂) = (p ^ r₁ * δ₁) * (p ^ r₂ * δ₂) := by
          rw [pow_add]; ring
      _ = a * b := by rw [← ha_eq, ← hb_eq]
      _ = p ^ e * d := hab
  have hcop₁ : (p ^ (r₁ + r₂)).Coprime d :=
    (hp.coprime_iff_not_dvd.mpr hpd).pow_left (r₁ + r₂)
  have hcop₂ : (p ^ e).Coprime (δ₁ * δ₂) :=
    (hp.coprime_iff_not_dvd.mpr (fun hd ↦ (hp.dvd_mul.mp hd).elim hδ₁ hδ₂)).pow_left e
  have hdvd₁ : p ^ (r₁ + r₂) ∣ p ^ e := hcop₁.dvd_of_dvd_mul_right ⟨δ₁ * δ₂, heq.symm⟩
  have hdvd₂ : p ^ e ∣ p ^ (r₁ + r₂) := hcop₂.dvd_of_dvd_mul_right ⟨d, heq⟩
  have hpow_eq : p ^ (r₁ + r₂) = p ^ e := Nat.dvd_antisymm hdvd₁ hdvd₂
  have hr_eq : r₁ + r₂ = e := Nat.pow_right_injective hp.two_le hpow_eq
  rw [hr_eq] at heq
  have hδ_eq : δ₁ * δ₂ = d := mul_left_cancel₀ (pow_ne_zero e hp.ne_zero) heq
  exact ⟨r₁, r₂, δ₁, δ₂, hr_eq, hδ_eq, ha_eq, hb_eq, hδ₁, hδ₂⟩

/-! ### Exact-exponent annular zero separation and `ℓ = 2` irreducibility for Example 2 -/

private lemma coeff_example2Poly' {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j < m)
    (ε : ℤ) (i : ℕ) :
    (example2Poly p ℓ j m k d ε).coeff i =
      if i = 0 then (p : ℤ) ^ m
      else if i < ℓ then (p : ℤ) ^ (ℓ - i)
      else if i = ℓ then -((ℓ : ℤ) - 1)
      else if i = j then ε * (p : ℤ) ^ (k - j) * (d : ℤ)
      else if i = m then -1
      else 0 := by
  rw [example2Poly_def, coeff_sub, coeff_add, coeff_sub, coeff_add, coeff_finset_sum_loc]
  simp only [coeff_C, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi0 : i = 0
  · subst hi0
    have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if 0 = x then (p : ℤ) ^ (ℓ - x) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_Ico] at hx; split_ifs <;> omega
    rw [hsum0]; split_ifs <;> omega
  · by_cases hiℓ : i < ℓ
    · rw [Finset.sum_ite_eq _ _]
      simp only [Finset.mem_Ico, show 1 ≤ i by omega, hiℓ, and_self, ↓reduceIte, hi0,
        show i ≠ ℓ by omega, show i ≠ j by omega, show i ≠ m by omega]; ring
    · have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if i = x then (p : ℤ) ^ (ℓ - x) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_Ico] at hx; split_ifs <;> omega
      rw [hsum0]; simp only [hi0, hiℓ, ↓reduceIte]; split_ifs <;> omega

private lemma natDegree_example2Poly {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m)
    (ε : ℤ) : (example2Poly p ℓ j m k d ε).natDegree = m := by
  have hjm : j < m := by omega
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_) ?_
  · simp [coeff_example2Poly' hℓ hj hjm, show i ≠ 0 by omega, show ¬ i < ℓ by omega,
      show i ≠ ℓ by omega, show i ≠ j by omega, hi.ne']
  · simp [coeff_example2Poly' hℓ hj hjm, show m ≠ 0 by omega, show ¬ m < ℓ by omega,
      show m ≠ ℓ by omega, hjm.ne']

/-- Under the paper's exact exponent bound `2 * (m + ℓ) + j ≤ k`, `example2Poly p ℓ j m k d ε`
satisfies the unscaled annular dominance inequality of Theorem 2 at `α = 1`, `β = p ^ 2`, and
index `j`. -/
theorem annulus_dom_example2Poly {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) :
    ∑ i ∈ (Finset.range (m + 1)).erase j,
        |((example2Poly p ℓ j m k d ε).coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i <
      |((example2Poly p ℓ j m k d ε).coeff j : ℝ)| * (1 : ℝ) ^ j := by
  set f := example2Poly p ℓ j m k d ε
  have hjm_lt : j < m := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hlhs : ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i =
      (p : ℝ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ + i)) +
        ((ℓ : ℝ) - 1) * (p : ℝ) ^ (2 * ℓ) + (p : ℝ) ^ (2 * m) := by
    set A : Finset ℕ := insert 0 (insert ℓ (insert m (Finset.Ico 1 ℓ)))
    have hsub_eq : ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i =
        ∑ i ∈ A, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i := by
      symm; refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
      · simp only [A, Finset.mem_insert, Finset.mem_Ico] at hi
        rw [Finset.mem_erase, Finset.mem_range]; omega
      · simp only [A, Finset.mem_insert, Finset.mem_Ico] at hnot
        rw [Finset.mem_erase, Finset.mem_range] at hi
        simp [f, coeff_example2Poly' hℓ hj hjm_lt, show i ≠ 0 by omega, show ¬ i < ℓ by omega,
          show i ≠ ℓ by omega, hi.1, show i ≠ m by omega]
    rw [hsub_eq, show A = insert 0 (insert ℓ (insert m (Finset.Ico 1 ℓ))) from rfl,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    have h0 : f.coeff 0 = (p : ℤ) ^ m := by simp [f, coeff_example2Poly' hℓ hj hjm_lt]
    have h1 : f.coeff ℓ = -((ℓ : ℤ) - 1) := by
      simp [f, coeff_example2Poly' hℓ hj hjm_lt, show ℓ ≠ 0 by omega]
    have hm1 : f.coeff m = -1 := by
      simp [f, coeff_example2Poly' hℓ hj hjm_lt, show m ≠ 0 by omega, show ¬ m < ℓ by omega,
        show m ≠ ℓ by omega, hjm_lt.ne']
    have hsum_Ico : ∑ i ∈ Finset.Ico 1 ℓ, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i =
        ∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ + i) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      have hci : f.coeff i = (p : ℤ) ^ (ℓ - i) := by
        simp [f, coeff_example2Poly' hℓ hj hjm_lt, show i ≠ 0 by omega, hi.2]
      rw [hci]; push_cast
      rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), ← pow_mul, ← pow_add,
        show ℓ - i + 2 * i = ℓ + i by omega]
    rw [h0, h1, hm1, hsum_Ico, pow_zero, mul_one, ← pow_mul, ← pow_mul]; push_cast
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), abs_neg,
      abs_of_nonneg (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]), abs_neg, abs_one]
    ring
  have hrhs : |(f.coeff j : ℝ)| * (1 : ℝ) ^ j = (p : ℝ) ^ (k - j) * (d : ℝ) := by
    have hcj : f.coeff j = ε * (p : ℤ) ^ (k - j) * (d : ℤ) := by
      simp [f, coeff_example2Poly' hℓ hj hjm_lt, show j ≠ 0 by omega, show ¬ j < ℓ by omega, hj.ne']
    rw [hcj, one_pow, mul_one, abs_cast_eps_mul_pow_mul' hε]
  rw [hlhs, hrhs]
  set E := 2 * m + 2 * ℓ - 2
  have hgeom : ∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i) < p ^ (2 * ℓ) :=
    sum_pow_injOn_lt' hp2 (fun _ _ _ _ heq ↦ by omega)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)
  have hmid : (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) < p ^ E := by
    calc
      (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ)
          < (1 + (ℓ - 1)) * p ^ (2 * ℓ) := by
            rw [add_mul, one_mul]; exact Nat.add_lt_add_right hgeom _
      _ = ℓ * p ^ (2 * ℓ) := by rw [show 1 + (ℓ - 1) = ℓ by omega]
      _ < p ^ ℓ * p ^ (2 * ℓ) :=
          Nat.mul_lt_mul_of_pos_right (nat_lt_pow_self' hp2 ℓ) (pow_pos hp.pos _)
      _ = p ^ (3 * ℓ) := by rw [← pow_add, show ℓ + 2 * ℓ = 3 * ℓ by omega]
      _ ≤ p ^ E := Nat.pow_le_pow_right hp.pos (by omega : 3 * ℓ ≤ E)
  have hm_le_E : p ^ m ≤ p ^ E := Nat.pow_le_pow_right hp.pos (by omega : m ≤ E)
  have h2m_le_E : p ^ (2 * m) ≤ p ^ E := Nat.pow_le_pow_right hp.pos (by omega : 2 * m ≤ E)
  have hnat_lt : p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) +
      p ^ (2 * m) < p ^ (k - j) * d := by
    calc
      p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) + p ^ (2 * m)
          < 4 * p ^ E := by have := pow_pos hp.pos E; omega
      _ ≤ p ^ 2 * p ^ E := Nat.mul_le_mul_right _ (by nlinarith)
      _ = p ^ (2 * (m + ℓ)) := by rw [← pow_add, show 2 + E = 2 * (m + ℓ) by omega]
      _ ≤ p ^ (k - j) * d :=
          (Nat.pow_le_pow_right hp.pos (by omega : 2 * (m + ℓ) ≤ k - j)).trans
            (by simpa using Nat.mul_le_mul_left (p ^ (k - j)) hd1)
  have hcast_eq : (p : ℝ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ + i)) +
      ((ℓ : ℝ) - 1) * (p : ℝ) ^ (2 * ℓ) + (p : ℝ) ^ (2 * m) =
      ((p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) +
        p ^ (2 * m) : ℕ) : ℝ) := by
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  rw [hcast_eq]; exact_mod_cast hnat_lt

/-- Under the paper's exact exponent bound `2 * (m + ℓ) + j ≤ k`, `example2Poly p ℓ j m k d ε`
also satisfies the unscaled annular dominance inequality of Theorem 2 at `α = 1 / p`, `β = 1`, and
index `j`. -/
theorem annulus_dom_example2Poly_inv_prime {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) :
    ∑ i ∈ (Finset.range (m + 1)).erase j,
        |((example2Poly p ℓ j m k d ε).coeff i : ℝ)| * (1 : ℝ) ^ i <
      |((example2Poly p ℓ j m k d ε).coeff j : ℝ)| * (1 / (p : ℝ)) ^ j := by
  set f := example2Poly p ℓ j m k d ε
  have hjm_lt : j < m := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hlhs : ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i =
      (p : ℝ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ - i)) + ((ℓ : ℝ) - 1) + 1 := by
    set A : Finset ℕ := insert 0 (insert ℓ (insert m (Finset.Ico 1 ℓ)))
    have hsub_eq : ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i =
        ∑ i ∈ A, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i := by
      symm; refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
      · simp only [A, Finset.mem_insert, Finset.mem_Ico] at hi
        rw [Finset.mem_erase, Finset.mem_range]; omega
      · simp only [A, Finset.mem_insert, Finset.mem_Ico] at hnot
        rw [Finset.mem_erase, Finset.mem_range] at hi
        simp [f, coeff_example2Poly' hℓ hj hjm_lt, show i ≠ 0 by omega, show ¬ i < ℓ by omega,
          show i ≠ ℓ by omega, hi.1, show i ≠ m by omega]
    rw [hsub_eq, show A = insert 0 (insert ℓ (insert m (Finset.Ico 1 ℓ))) from rfl,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    have h0 : f.coeff 0 = (p : ℤ) ^ m := by simp [f, coeff_example2Poly' hℓ hj hjm_lt]
    have h1 : f.coeff ℓ = -((ℓ : ℤ) - 1) := by
      simp [f, coeff_example2Poly' hℓ hj hjm_lt, show ℓ ≠ 0 by omega]
    have hm1 : f.coeff m = -1 := by
      simp [f, coeff_example2Poly' hℓ hj hjm_lt, show m ≠ 0 by omega, show ¬ m < ℓ by omega,
        show m ≠ ℓ by omega, hjm_lt.ne']
    have hsum_Ico : ∑ i ∈ Finset.Ico 1 ℓ, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i =
        ∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ - i) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      have hci : f.coeff i = (p : ℤ) ^ (ℓ - i) := by
        simp [f, coeff_example2Poly' hℓ hj hjm_lt, show i ≠ 0 by omega, hi.2]
      rw [hci, one_pow, mul_one]; push_cast
      exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)
    rw [h0, h1, hm1, hsum_Ico, one_pow, mul_one, one_pow, mul_one, one_pow, mul_one]; push_cast
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), abs_neg,
      abs_of_nonneg (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]), abs_neg, abs_one]
    ring
  have hrhs : |(f.coeff j : ℝ)| * (1 / (p : ℝ)) ^ j = (p : ℝ) ^ (k - 2 * j) * (d : ℝ) := by
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcj : f.coeff j = ε * (p : ℤ) ^ (k - j) * (d : ℤ) := by
      simp [f, coeff_example2Poly' hℓ hj hjm_lt, show j ≠ 0 by omega, show ¬ j < ℓ by omega, hj.ne']
    rw [hcj, abs_cast_eps_mul_pow_mul' hε, one_div, inv_pow,
      show (p : ℝ) ^ (k - j) = (p : ℝ) ^ (k - 2 * j) * (p : ℝ) ^ j by
        rw [← pow_add, show k - 2 * j + j = k - j by omega],
      mul_right_comm ((p : ℝ) ^ (k - 2 * j)), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero j hp_ne), mul_one]
  rw [hlhs, hrhs]
  have hgeom : ∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ - i) < p ^ ℓ :=
    sum_pow_injOn_lt' hp2 (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp only [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)
  have hℓ_lt := nat_lt_pow_self' hp2 ℓ
  have htail : (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ - i)) + (ℓ - 1) + 1 < p ^ m := by
    calc (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ - i)) + (ℓ - 1) + 1
        < p ^ ℓ + p ^ ℓ := by omega
      _ = 2 * p ^ ℓ := (two_mul _).symm
      _ ≤ p * p ^ ℓ := Nat.mul_le_mul_right _ hp2
      _ = p ^ (ℓ + 1) := (pow_succ' p ℓ).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
  have hnat_lt : p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ - i)) + (ℓ - 1) + 1 < p ^ (k - 2 * j) * d :=
    calc p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ - i)) + (ℓ - 1) + 1
        < 2 * p ^ m := by omega
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ hp2
      _ = p ^ (m + 1) := (pow_succ' p m).symm
      _ ≤ p ^ (k - 2 * j) * d :=
          (Nat.pow_le_pow_right hp.pos (by omega : m + 1 ≤ k - 2 * j)).trans
            (by simpa using Nat.mul_le_mul_left (p ^ (k - 2 * j)) hd1)
  have hcast_eq : (p : ℝ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ - i)) +
      ((ℓ : ℝ) - 1) + 1 =
      ((p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ - i)) + (ℓ - 1) + 1 : ℕ) : ℝ) := by
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hrhs_cast : (p : ℝ) ^ (k - 2 * j) * (d : ℝ) = ((p ^ (k - 2 * j) * d : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast_eq, hrhs_cast]
  exact Nat.cast_lt.mpr hnat_lt

/-- Under the paper's exact exponent bound `2 * (m + ℓ) + j ≤ k`, every complex root `θ` of
`example2Poly p ℓ j m k d ε` lies strictly outside the closed annulus `1 / p ≤ ‖θ‖ ≤ p ^ 2`. -/
theorem norm_lt_or_lt_norm_example2Poly {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) {θ : ℂ} (hθ : Polynomial.aeval θ (example2Poly p ℓ j m k d ε) = 0) :
    ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
  have hdeg := natDegree_example2Poly (p := p) (k := k) (d := d) hℓ hj hm ε
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1_lt_psq : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have hinv_lt_1 : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
  have hsep1 := norm_lt_or_lt_norm_of_annulus_dom (α := 1) (β := (p : ℝ) ^ 2)
    zero_lt_one h1_lt_psq (j := j) (by omega)
    (by rw [hdeg]; exact annulus_dom_example2Poly hp hℓ hj hm hk hd1 hε) hθ
  have hsep2 := norm_lt_or_lt_norm_of_annulus_dom (α := 1 / (p : ℝ)) (β := 1)
    (by positivity) hinv_lt_1 (j := j) (by omega)
    (by rw [hdeg]; exact annulus_dom_example2Poly_inv_prime hp hℓ hj hm hk hd1 hε) hθ
  rcases hsep1 with hlt1 | hgt_psq
  · left; exact hsep2.resolve_right (not_lt.mpr hlt1.le)
  · right; exact hgt_psq

private lemma eval_example2Poly_comp_ell2 {p j m k d : ℕ} (hj : 2 < j) (hm : j + 1 ≤ m)
    (hk : 2 * (m + 2) + j ≤ k) (ε : ℤ) :
    (example2Poly p 2 j m k d ε).comp (C (p : ℤ) * X) =
      C ((p : ℤ) ^ 2) *
        (C ((p : ℤ) ^ (m - 2)) + X - X ^ 2 +
          C (ε * (p : ℤ) ^ (k - 2) * (d : ℤ)) * X ^ j - C ((p : ℤ) ^ (m - 2)) * X ^ m) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [example2Poly_def, hIco, Finset.sum_singleton]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [sub_comp, add_comp, sub_comp, add_comp, C_comp, mul_comp, C_comp, X_comp,
    mul_comp, C_comp, pow_comp, X_comp, mul_comp, C_comp, pow_comp, X_comp, pow_comp, X_comp]
  have hpm : (p : ℤ) ^ m = (p : ℤ) ^ 2 * (p : ℤ) ^ (m - 2) := by
    rw [← pow_add, show 2 + (m - 2) = m by omega]
  have hpk : (p : ℤ) ^ (k - j) * (p : ℤ) ^ j = (p : ℤ) ^ 2 * (p : ℤ) ^ (k - 2) := by
    rw [← pow_add, ← pow_add, show k - j + j = k by omega, show 2 + (k - 2) = k by omega]
  rw [show C ((2 : ℤ) - 1) = 1 by norm_num, one_mul, mul_pow, mul_pow, mul_pow, ← C_pow, ← C_pow,
    ← C_pow]
  have h1 : C ((p : ℤ) ^ m) = C ((p : ℤ) ^ 2) * C ((p : ℤ) ^ (m - 2)) := by rw [← C_mul, hpm]
  have h3 : C (ε * (p : ℤ) ^ (k - j) * (d : ℤ)) * (C ((p : ℤ) ^ j) * X ^ j) =
      C ((p : ℤ) ^ 2) * (C (ε * (p : ℤ) ^ (k - 2) * (d : ℤ)) * X ^ j) := by
    rw [← mul_assoc, ← C_mul]
    have heq : ε * (p : ℤ) ^ (k - j) * (d : ℤ) * (p : ℤ) ^ j =
        (p : ℤ) ^ 2 * (ε * (p : ℤ) ^ (k - 2) * (d : ℤ)) := by
      linear_combination ε * (d : ℤ) * hpk
    rw [heq, C_mul, mul_assoc]
  rw [h1, h3]
  simp only [C_pow]
  ring

/-- Unconditional irreducibility of `example2Poly p 2 j m k d ε` in `ℤ[X]` under the exact
parameter hypotheses of Section 3, Example 2 (`arXiv:2309.08502v1`, lines 301–314) for `ℓ = 2`:
prime `p ≥ 1 + d`, `j > 2`, `m ≥ j + 1`, `k ≥ 2 * (m + 2) + j`, `d ≥ 1`, and `ε ∈ {1, -1}`. -/
theorem irreducible_example2Poly_of_ell_eq_two {p j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hj : 2 < j) (hm : j + 1 ≤ m) (hk : 2 * (m + 2) + j ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example2Poly p 2 j m k d ε) := by
  set f := example2Poly p 2 j m k d ε
  have hdeg : f.natDegree = m := natDegree_example2Poly (p := p) (k := k) (d := d) le_rfl hj hm ε
  have hlc_f : f.leadingCoeff = -1 := by
    have hmj : m ≠ j := by omega
    rw [Polynomial.leadingCoeff, hdeg, coeff_example2Poly' le_rfl hj (by omega)]
    simp [show m ≠ 0 by omega, show ¬ m < 2 by omega, show m ≠ 2 by omega, hmj]
  have hf_prim : f.IsPrimitive := by
    refine fun r ⟨q, hq⟩ ↦ isUnit_of_dvd_unit ⟨q.leadingCoeff, ?_⟩ isUnit_neg_one
    change f = C r * q at hq
    have := congr_arg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_f] at this
    exact this
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hf_nu, fun f₁ f₂ hmul ↦ ?_⟩
  have hmul' : f = f₁ * f₂ := hmul
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  have hf₁_prim : f₁.IsPrimitive := isPrimitive_of_dvd hf_prim ⟨f₂, hmul⟩
  have hf₂_prim : f₂.IsPrimitive := isPrimitive_of_dvd hf_prim ⟨f₁, by rw [hmul, mul_comm]⟩
  have hf₁_deg : 0 < f₁.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₁_prim hnu₁
  have hf₂_deg : 0 < f₂.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₂_prim hnu₂
  have hf₁_ne : f₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf₁_deg
  have hf₂_ne : f₂ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf₂_deg
  have hlc_prod : f₁.leadingCoeff * f₂.leadingCoeff = -1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul', hlc_f]
  have hlc₁_unit : IsUnit f₁.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨-f₂.leadingCoeff, by linear_combination -hlc_prod⟩
  have hlc₂_unit : IsUnit f₂.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨-f₁.leadingCoeff, by linear_combination -hlc_prod⟩
  have hlc₁ : f₁.leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hlc₁_unit
  have hlc₂ : f₂.leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hlc₂_unit
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hp2 : 2 ≤ p := hp.two_le
  have hnot_pd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
  have hp_eval_mul : (f₁.eval (p : ℤ)).natAbs * (f₂.eval (p : ℤ)).natAbs = p ^ k * d := by
    rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hmul',
      eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
  let H₂ : ℤ[X] := C ((p : ℤ) ^ (m - 2)) + X - X ^ 2 +
    C (ε * (p : ℤ) ^ (k - 2) * (d : ℤ)) * X ^ j - C ((p : ℤ) ^ (m - 2)) * X ^ m
  have hf_comp : f.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ 2) * H₂ :=
    eval_example2Poly_comp_ell2 hj hm hk ε
  have hH₂_c1 : H₂.coeff 1 = 1 := by
    simp only [H₂, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    simp [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
      show (1 : ℕ) ≠ j by omega, show (1 : ℕ) ≠ m by omega]
  have hH₂_ndvd : ¬ ∀ i, (p : ℤ) ∣ H₂.coeff i := fun hall ↦ by
    have h1 := hall 1; rw [hH₂_c1] at h1
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  obtain ⟨a₁, a₂, h₁, h₂, ha_sum, h₁_eq, h₂_eq, hH_eq, h₁_ndvd, h₂_ndvd⟩ :=
    comp_C_mul_X_factor hp hmul' hf₁_ne hf₂_ne hf_comp hH₂_ndvd
  have hroot_sep : ∀ {P : ℤ[X]}, P ∣ f → ∀ θ : ℂ, Polynomial.aeval θ P = 0 →
      ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
    intro P ⟨Q, hQ⟩ θ hθP
    have hθf : Polynomial.aeval θ f = 0 := by rw [hQ, map_mul, hθP, zero_mul]
    exact norm_lt_or_lt_norm_example2Poly hp le_rfl hj hm hk hd1 hε hθf
  have hdist_gt : ∀ {P : ℤ[X]}, P ∣ f → ∀ θ : ℂ, Polynomial.aeval θ P = 0 →
      (d : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro P hPf θ hθP
    have hp_real : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    have hpd_r : (1 : ℝ) + (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpd
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rcases hroot_sep hPf θ hθP with hlt | hgt
    · have hinv : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
      linarith
    · have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
      rw [norm_sub_rev] at htri
      have hsq : (p : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
      linarith
  have hp_dvd_eval0 : ∀ {P : ℤ[X]}, P ∣ f → 0 < P.natDegree → (p : ℤ) ∣ P.eval 0 := by
    intro P hPf hP_deg
    have hev := abs_leadingCoeff_mul_pow_lt_abs_eval hP_deg (x := (p : ℤ))
      (Nat.cast_nonneg d) (hdist_gt hPf)
    rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs] at hev
    have hev_nat : P.leadingCoeff.natAbs * d ^ P.natDegree < (P.eval (p : ℤ)).natAbs := by
      exact_mod_cast hev
    have hlc_pos : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP_deg))
    have hd_lt : d < (P.eval (p : ℤ)).natAbs := by
      have hpow : d ≤ d ^ P.natDegree := by simpa using Nat.pow_le_pow_right hd1 hP_deg
      calc d ≤ P.leadingCoeff.natAbs * d ^ P.natDegree := by nlinarith
        _ < (P.eval (p : ℤ)).natAbs := hev_nat
    rcases hPf with ⟨Q, hQ⟩
    have hmul_p : (P.eval (p : ℤ)).natAbs * (Q.eval (p : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hQ,
        eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
    have hp_evalp : (p : ℤ) ∣ P.eval (p : ℤ) :=
      prime_dvd_of_mul_eq_prime_pow_mul_of_lt hp hnot_pd hmul_p hd_lt
    have hcongr : (p : ℤ) ∣ P.eval (p : ℤ) - P.eval 0 := by
      simpa using P.sub_dvd_eval_sub (p : ℤ) 0
    exact (dvd_sub_right hp_evalp).mp hcongr
  have ha_pos : ∀ {P h : ℤ[X]} {a : ℕ}, P ∣ f → 0 < P.natDegree →
      P.comp (C (p : ℤ) * X) = C ((p : ℤ) ^ a) * h → (¬ ∀ i, (p : ℤ) ∣ h.coeff i) → 1 ≤ a := by
    intro P h a hPf hP_deg hcomp hnd
    by_contra ha0
    have ha_eq0 : a = 0 := by omega
    rw [ha_eq0, pow_zero, map_one, one_mul] at hcomp
    apply hnd
    intro i
    have hci := congr_arg (fun Q : ℤ[X] ↦ Q.coeff i) hcomp
    rw [Polynomial.comp_C_mul_X_coeff] at hci
    rw [← hci]
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using hp_dvd_eval0 hPf hP_deg
    · exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) hi0) _
  have ha₁_pos := ha_pos ⟨f₂, hmul'⟩ hf₁_deg h₁_eq h₁_ndvd
  have ha₂_pos := ha_pos ⟨f₁, by rw [hmul', mul_comm]⟩ hf₂_deg h₂_eq h₂_ndvd
  have ha₁_eq1 : a₁ = 1 := by omega
  have ha₂_eq1 : a₂ = 1 := by omega
  rw [ha₁_eq1, pow_one] at h₁_eq
  rw [ha₂_eq1, pow_one] at h₂_eq
  have hH0 : H₂.coeff 0 = (p : ℤ) ^ (m - 2) := by
    simp only [H₂, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    simp [show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ j by omega, show (0 : ℕ) ≠ m by omega]
  have hp_dvd_mul_c0 : (p : ℤ) ∣ h₁.coeff 0 * h₂.coeff 0 := by
    rw [← Polynomial.mul_coeff_zero, hH_eq, hH0]
    exact dvd_pow_self (p : ℤ) (by omega)
  have hH0_nat : (h₁.coeff 0).natAbs * (h₂.coeff 0).natAbs = p ^ (m - 2) := by
    rw [← Int.natAbs_mul, ← Polynomial.mul_coeff_zero, hH_eq, hH0]; simp
  have hnot_both_dvd : ¬ ((p : ℤ) ∣ h₁.coeff 0 ∧ (p : ℤ) ∣ h₂.coeff 0) := by
    rintro ⟨hp1, hp2⟩
    have hc1_eq : h₁.coeff 0 * h₂.coeff 1 + h₁.coeff 1 * h₂.coeff 0 = 1 := by
      have := congr_arg (fun Q : ℤ[X] ↦ Q.coeff 1) hH_eq
      rw [hH₂_c1, Polynomial.coeff_mul] at this
      have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide)] at this
      exact this
    have hdvd1 : (p : ℤ) ∣ 1 := by
      rw [← hc1_eq]
      exact dvd_add (dvd_mul_of_dvd_left hp1 _) (dvd_mul_of_dvd_right hp2 _)
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd1)
  have hp_dvd_eval_p_of_one : ∀ {P h : ℤ[X]}, P ∣ f → 0 < P.natDegree →
      P.leadingCoeff.natAbs = 1 → P.comp (C (p : ℤ) * X) = C (p : ℤ) * h →
      (h.coeff 0).natAbs = 1 → (p : ℤ) ∣ h.eval 1 := by
    intro P h hPf hP_deg hPlc hPcomp hh0
    have hP0_abs : (P.eval 0).natAbs = p := by
      have hev := congr_arg (fun Q : ℤ[X] ↦ Q.eval 0) hPcomp
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero] at hev
      rw [hev, Int.natAbs_mul, ← Polynomial.coeff_zero_eq_eval_zero, hh0, Int.natAbs_natCast,
        mul_one]
    have houter : ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧ (p : ℝ) ^ 2 < ‖θ‖ :=
      exists_outer_root_of_one_lt_eval_zero hP_deg hPlc (by rw [hP0_abs]; exact hp.one_lt)
        (fun θ hθ ↦ by
          rcases hroot_sep hPf θ hθ with hlt | hgt
          · left
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            exact hlt.trans ((div_lt_one hp_pos).mpr (by linarith))
          · exact Or.inr hgt)
    rcases houter with ⟨θ₀, hθ₀_aeval, hθ₀_gt⟩
    have hP_ge2 : 2 ≤ P.natDegree := by
      by_contra hlt2
      have hP1 : P.natDegree = 1 := by omega
      have hPeval : |((P.eval 0 : ℤ) : ℝ)| = |((P.leadingCoeff : ℤ) : ℝ)| * ‖θ₀‖ := by
        rw [abs_eval_eq_abs_leadingCoeff_mul_prod_roots P 0]
        let Q : ℂ[X] := P.map (algebraMap ℤ ℂ)
        have hQ_splits : Q.Splits := IsAlgClosed.splits Q
        have hQ_deg : Q.natDegree = 1 := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP1]
        have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
        have hcard : Q.roots.card = 1 := by rw [← hQ_splits.natDegree_eq_card_roots, hQ_deg]
        have hmem : θ₀ ∈ Q.roots := by
          rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
          exact hθ₀_aeval
        rw [Multiset.card_eq_one] at hcard
        rcases hcard with ⟨r, hr⟩
        have hr_eq : θ₀ = r := by rw [hr, Multiset.mem_singleton] at hmem; exact hmem
        rw [hr, Multiset.map_singleton, Multiset.prod_singleton, hr_eq]
        simp
      rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs, hP0_abs, hPlc, Nat.cast_one, one_mul]
        at hPeval
      have hp_lt_sq : (p : ℝ) < (p : ℝ) ^ 2 := by
        have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        nlinarith
      linarith
    have hB_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by
      have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      nlinarith
    have houter_p : ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧
        (p : ℝ) ^ 2 - (p : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
      refine ⟨θ₀, hθ₀_aeval, ?_⟩
      have htri := norm_sub_norm_le θ₀ ((p : ℤ) : ℂ)
      have hp_real : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
      rw [norm_sub_rev, hp_real] at htri
      linarith
    have hev_p := abs_eval_gt_of_outer_root_of_deg_ge_two hP_ge2 hPlc (x := (p : ℤ))
      (Nat.cast_nonneg d) hB_nonneg (hdist_gt hPf) houter_p
    rw [abs_intCast_eq_natAbs] at hev_p
    have hpd_lt_eval : p * d < (P.eval (p : ℤ)).natAbs := by
      have hle_B : (p : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by
        have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        nlinarith
      have hle_d : (d : ℝ) ≤ (d : ℝ) ^ (P.natDegree - 1) := by
        exact_mod_cast (by simpa using Nat.pow_le_pow_right hd1 (by omega : 1 ≤ P.natDegree - 1))
      have hmul_le : (p : ℝ) * (d : ℝ) ≤ ((p : ℝ) ^ 2 - (p : ℝ)) * (d : ℝ) ^ (P.natDegree - 1) :=
        mul_le_mul hle_B hle_d (by positivity) hB_nonneg
      exact_mod_cast hmul_le.trans_lt hev_p
    rcases hPf with ⟨Q, hQ⟩
    have hmul_p : (P.eval (p : ℤ)).natAbs * (Q.eval (p : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hQ,
        eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
    obtain ⟨u, _, δ', _, _, hδ'_mul, hu_eq, _, _, _⟩ :=
      pow_dvd_of_prime_pow_mul_eq hp hnot_pd hmul_p
    have hδ'_le : δ' ≤ d := Nat.le_of_dvd hd1 ⟨_, hδ'_mul.symm⟩
    have hu_ge2 : 2 ≤ u := by
      by_contra hlt2
      have hle_pd : (P.eval (p : ℤ)).natAbs ≤ p * d := by
        rw [hu_eq]
        have hpu : p ^ u ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
        rw [pow_one] at hpu
        exact Nat.mul_le_mul hpu hδ'_le
      omega
    have hp2_dvd_ev : (p : ℤ) ^ 2 ∣ P.eval (p : ℤ) := by
      rw [← Nat.cast_pow, Int.ofNat_dvd_left, hu_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hu_ge2) _
    have hev1 := congr_arg (fun Q : ℤ[X] ↦ Q.eval 1) hPcomp
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at hev1
    rw [hev1, sq] at hp2_dvd_ev
    exact (mul_dvd_mul_iff_left hp_ne).mp hp2_dvd_ev
  have hp_dvd_eval_p_of_pow : ∀ {P h : ℤ[X]}, P ∣ f → 0 < P.natDegree →
      P.leadingCoeff.natAbs = 1 → P.comp (C (p : ℤ) * X) = C (p : ℤ) * h →
      (h.coeff 0).natAbs = p ^ (m - 2) → (p : ℤ) ∣ h.eval 1 := by
    intro P h hPf hP_deg hPlc hPcomp hh0
    have hP0_abs : (P.eval 0).natAbs = p ^ (m - 1) := by
      have hev := congr_arg (fun Q : ℤ[X] ↦ Q.eval 0) hPcomp
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero] at hev
      rw [hev, Int.natAbs_mul, ← Polynomial.coeff_zero_eq_eval_zero, hh0, Int.natAbs_natCast,
        ← pow_succ']
      congr 1; omega
    have hpd_lt_eval : p * d < (P.eval (p : ℤ)).natAbs := by
      by_cases hP1 : P.natDegree = 1
      · have hP_eq : P = C P.leadingCoeff * X + C (P.eval 0) := by
          ext i
          rcases eq_or_ne i 0 with rfl | hi0
          · simp [Polynomial.coeff_zero_eq_eval_zero]
          · rcases eq_or_ne i 1 with rfl | hi1
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C]
              simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, add_zero]
              rw [← hP1, Polynomial.leadingCoeff]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
                Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C]
              simp [hi0, hi1.symm]
        have heval_p : P.eval (p : ℤ) = P.leadingCoeff * (p : ℤ) + P.eval 0 := by
          conv_lhs => rw [hP_eq]
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_C]
        have htri_nat : (P.eval 0).natAbs ≤ (P.eval (p : ℤ)).natAbs + p := by
          have hsub : P.eval 0 = P.eval (p : ℤ) - P.leadingCoeff * (p : ℤ) := by
            linear_combination -heval_p
          have habs : (P.eval 0).natAbs ≤
              (P.eval (p : ℤ)).natAbs + (P.leadingCoeff * (p : ℤ)).natAbs := by
            rw [hsub]; exact Int.natAbs_sub_le _ _
          rwa [Int.natAbs_mul, hPlc, one_mul, Int.natAbs_natCast] at habs
        have hm3 : 3 ≤ m - 1 := by omega
        have hp3_le : p ^ 3 ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp.pos hm3
        have hpd_lt_p3 : p * d + p < p ^ 3 := by
          have h1 : p * d + p ≤ p * (p - 1) + p :=
            Nat.add_le_add_right (Nat.mul_le_mul_left p (by omega)) p
          have h2 : p * (p - 1) + p = p * p := by zify [hp.pos]; ring
          have h3 : p * p < p * p * p := lt_mul_of_one_lt_right (by positivity) hp.one_lt
          have h4 : p * p * p = p ^ 3 := by ring
          omega
        omega
      · have hP_ge2 : 2 ≤ P.natDegree := by omega
        have houter : ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧ (p : ℝ) ^ 2 < ‖θ‖ :=
          exists_outer_root_of_one_lt_eval_zero hP_deg hPlc
            (by rw [hP0_abs]; exact one_lt_pow₀ hp.one_lt (by omega))
            (fun θ hθ ↦ by
              rcases hroot_sep hPf θ hθ with hlt | hgt
              · left
                have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
                have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
                exact hlt.trans ((div_lt_one hp_pos).mpr (by linarith))
              · exact Or.inr hgt)
        rcases houter with ⟨θ₀, hθ₀_aeval, hθ₀_gt⟩
        have hB_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by
          have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          nlinarith
        have houter_p : ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧
            (p : ℝ) ^ 2 - (p : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
          refine ⟨θ₀, hθ₀_aeval, ?_⟩
          have htri := norm_sub_norm_le θ₀ ((p : ℤ) : ℂ)
          have hp_real : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
          rw [norm_sub_rev, hp_real] at htri
          linarith
        have hev_p := abs_eval_gt_of_outer_root_of_deg_ge_two hP_ge2 hPlc (x := (p : ℤ))
          (Nat.cast_nonneg d) hB_nonneg (hdist_gt hPf) houter_p
        rw [abs_intCast_eq_natAbs] at hev_p
        have hle_B : (p : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by
          have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          nlinarith
        have hle_d : (d : ℝ) ≤ (d : ℝ) ^ (P.natDegree - 1) := by
          exact_mod_cast (by simpa using Nat.pow_le_pow_right hd1 (by omega : 1 ≤ P.natDegree - 1))
        have hmul_le : (p : ℝ) * (d : ℝ) ≤ ((p : ℝ) ^ 2 - (p : ℝ)) * (d : ℝ) ^ (P.natDegree - 1) :=
          mul_le_mul hle_B hle_d (by positivity) hB_nonneg
        exact_mod_cast hmul_le.trans_lt hev_p
    rcases hPf with ⟨Q, hQ⟩
    have hmul_p : (P.eval (p : ℤ)).natAbs * (Q.eval (p : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hQ,
        eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
    obtain ⟨u, _, δ', _, _, hδ'_mul, hu_eq, _, _, _⟩ :=
      pow_dvd_of_prime_pow_mul_eq hp hnot_pd hmul_p
    have hδ'_le : δ' ≤ d := Nat.le_of_dvd hd1 ⟨_, hδ'_mul.symm⟩
    have hu_ge2 : 2 ≤ u := by
      by_contra hlt2
      have hle_pd : (P.eval (p : ℤ)).natAbs ≤ p * d := by
        rw [hu_eq]
        have hpu : p ^ u ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
        rw [pow_one] at hpu
        exact Nat.mul_le_mul hpu hδ'_le
      omega
    have hp2_dvd_ev : (p : ℤ) ^ 2 ∣ P.eval (p : ℤ) := by
      rw [← Nat.cast_pow, Int.ofNat_dvd_left, hu_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hu_ge2) _
    have hev1 := congr_arg (fun Q : ℤ[X] ↦ Q.eval 1) hPcomp
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at hev1
    rw [hev1, sq] at hp2_dvd_ev
    exact (mul_dvd_mul_iff_left hp_ne).mp hp2_dvd_ev
  have hh₁_dvd : (p : ℤ) ∣ h₁.eval 1 := by
    by_cases hp_h1 : (p : ℤ) ∣ h₁.coeff 0
    · have hnh2 : ¬ (p : ℤ) ∣ h₂.coeff 0 := fun hp_h2 ↦ hnot_both_dvd ⟨hp_h1, hp_h2⟩
      have hnh2_nat : ¬ p ∣ (h₂.coeff 0).natAbs := fun h ↦ hnh2 (Int.ofNat_dvd_left.mpr h)
      have hcop2 : (h₂.coeff 0).natAbs.Coprime (p ^ (m - 2)) :=
        (hp.coprime_iff_not_dvd.mpr hnh2_nat).symm.pow_right (m - 2)
      have hh2_eq1 : (h₂.coeff 0).natAbs = 1 :=
        Nat.eq_one_of_dvd_one
          (hcop2.dvd_of_dvd_mul_left ⟨(h₁.coeff 0).natAbs, by rw [mul_one, mul_comm, hH0_nat]⟩)
      have hh1_eq : (h₁.coeff 0).natAbs = p ^ (m - 2) := by
        simpa [hh2_eq1] using hH0_nat
      exact hp_dvd_eval_p_of_pow ⟨f₂, hmul'⟩ hf₁_deg hlc₁ h₁_eq hh1_eq
    · have hnh1_nat : ¬ p ∣ (h₁.coeff 0).natAbs := fun h ↦ hp_h1 (Int.ofNat_dvd_left.mpr h)
      have hcop1 : (h₁.coeff 0).natAbs.Coprime (p ^ (m - 2)) :=
        (hp.coprime_iff_not_dvd.mpr hnh1_nat).symm.pow_right (m - 2)
      have hh1_eq1 : (h₁.coeff 0).natAbs = 1 :=
        Nat.eq_one_of_dvd_one
          (hcop1.dvd_of_dvd_mul_left ⟨(h₂.coeff 0).natAbs, by rw [mul_one, hH0_nat]⟩)
      exact hp_dvd_eval_p_of_one ⟨f₂, hmul'⟩ hf₁_deg hlc₁ h₁_eq hh1_eq1
  have hh₂_dvd : (p : ℤ) ∣ h₂.eval 1 := by
    by_cases hp_h2 : (p : ℤ) ∣ h₂.coeff 0
    · have hnh1 : ¬ (p : ℤ) ∣ h₁.coeff 0 := fun hp_h1 ↦ hnot_both_dvd ⟨hp_h1, hp_h2⟩
      have hnh1_nat : ¬ p ∣ (h₁.coeff 0).natAbs := fun h ↦ hnh1 (Int.ofNat_dvd_left.mpr h)
      have hcop1 : (h₁.coeff 0).natAbs.Coprime (p ^ (m - 2)) :=
        (hp.coprime_iff_not_dvd.mpr hnh1_nat).symm.pow_right (m - 2)
      have hh1_eq1 : (h₁.coeff 0).natAbs = 1 :=
        Nat.eq_one_of_dvd_one
          (hcop1.dvd_of_dvd_mul_left ⟨(h₂.coeff 0).natAbs, by rw [mul_one, hH0_nat]⟩)
      have hh2_eq : (h₂.coeff 0).natAbs = p ^ (m - 2) := by
        simpa [hh1_eq1] using hH0_nat
      exact hp_dvd_eval_p_of_pow ⟨f₁, by rw [hmul', mul_comm]⟩ hf₂_deg hlc₂ h₂_eq hh2_eq
    · have hnh2_nat : ¬ p ∣ (h₂.coeff 0).natAbs := fun h ↦ hp_h2 (Int.ofNat_dvd_left.mpr h)
      have hcop2 : (h₂.coeff 0).natAbs.Coprime (p ^ (m - 2)) :=
        (hp.coprime_iff_not_dvd.mpr hnh2_nat).symm.pow_right (m - 2)
      have hh2_eq1 : (h₂.coeff 0).natAbs = 1 :=
        Nat.eq_one_of_dvd_one
          (hcop2.dvd_of_dvd_mul_left ⟨(h₁.coeff 0).natAbs, by rw [mul_one, mul_comm, hH0_nat]⟩)
      exact hp_dvd_eval_p_of_one ⟨f₁, by rw [hmul', mul_comm]⟩ hf₂_deg hlc₂ h₂_eq hh2_eq1
  have hH_der : (p : ℤ) ∣ H₂.derivative.eval 1 := by
    rw [← hH_eq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right hh₂_dvd _) (dvd_mul_of_dvd_left hh₁_dvd _)
  have hH_der_val : H₂.derivative.eval 1 =
      -1 + ε * (p : ℤ) ^ (k - 2) * (d : ℤ) * (j : ℤ) - (p : ℤ) ^ (m - 2) * (m : ℤ) := by
    dsimp [H₂]
    simp only [derivative_add, derivative_sub, derivative_C, derivative_X, derivative_C_mul,
      derivative_X_pow, eval_add, eval_sub, eval_one, eval_mul, eval_C,
      eval_pow, eval_X, one_pow, mul_one, zero_add]
    ring
  rw [hH_der_val] at hH_der
  have hpk_dvd : (p : ℤ) ∣ ε * (p : ℤ) ^ (k - 2) * (d : ℤ) * (j : ℤ) :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) ε) _) _
  have hpm_dvd : (p : ℤ) ∣ (p : ℤ) ^ (m - 2) * (m : ℤ) :=
    dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
  have hp_neg1 : (p : ℤ) ∣ -1 := by
    have h1 : (p : ℤ) ∣ -1 + ε * (p : ℤ) ^ (k - 2) * (d : ℤ) * (j : ℤ) := by
      have ha := dvd_add hH_der hpm_dvd
      simpa only [sub_add_cancel] using ha
    exact (dvd_add_left hpk_dvd).mp h1
  exact hp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp hp_neg1))

/-- Unconditional irreducibility of `example2Poly p ℓ j (j + 1) k d ε` in `ℤ[X]` for all
`ℓ ≥ 2` when `m = j + 1`, under the exact parameter hypotheses of Section 3, Example 2
(`arXiv:2309.08502v1`, lines 301–314): prime `p ≥ 1 + d`, `ℓ ≥ 2`, `j > ℓ`,
`k ≥ 2 * (j + 1 + ℓ) + j`, `d ≥ 1`, and `ε ∈ {1, -1}`. -/
theorem irreducible_example2Poly_of_m_eq_j_add_one {p ℓ j k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hk : 2 * (j + 1 + ℓ) + j ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p)
    (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example2Poly p ℓ j (j + 1) k d ε) := by
  set m := j + 1
  set f := example2Poly p ℓ j m k d ε
  have hm : j + 1 ≤ m := le_rfl
  have hdeg : f.natDegree = m := natDegree_example2Poly (p := p) (k := k) (d := d) hℓ hj hm ε
  have hlc_f : f.leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hdeg, coeff_example2Poly' hℓ hj (by omega)]
    simp [show m ≠ 0 by omega, show ¬ m < ℓ by omega, show m ≠ ℓ by omega, show m ≠ j by omega]
  have hf_prim : f.IsPrimitive := by
    refine fun r ⟨q, hq⟩ ↦ isUnit_of_dvd_unit ⟨q.leadingCoeff, ?_⟩ isUnit_neg_one
    change f = C r * q at hq
    have := congr_arg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_f] at this
    exact this
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hf_nu, fun f₁ f₂ hmul ↦ ?_⟩
  have hmul' : f = f₁ * f₂ := hmul
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  have hf₁_prim : f₁.IsPrimitive := isPrimitive_of_dvd hf_prim ⟨f₂, hmul⟩
  have hf₂_prim : f₂.IsPrimitive := isPrimitive_of_dvd hf_prim ⟨f₁, by rw [hmul, mul_comm]⟩
  have hf₁_deg : 0 < f₁.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₁_prim hnu₁
  have hf₂_deg : 0 < f₂.natDegree := natDegree_pos_of_isPrimitive_of_not_isUnit hf₂_prim hnu₂
  have hf₁_ne : f₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf₁_deg
  have hf₂_ne : f₂ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf₂_deg
  have hlc_prod : f₁.leadingCoeff * f₂.leadingCoeff = -1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul', hlc_f]
  have hlc₁ : f₁.leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp
    (isUnit_iff_exists_inv.mpr ⟨-f₂.leadingCoeff, by linear_combination -hlc_prod⟩)
  have hlc₂ : f₂.leadingCoeff.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp
    (isUnit_iff_exists_inv.mpr ⟨-f₁.leadingCoeff, by linear_combination -hlc_prod⟩)
  have hp2 : 2 ≤ p := hp.two_le
  have hnot_pd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
  have hroot_sep : ∀ {P : ℤ[X]}, P ∣ f → ∀ θ : ℂ, Polynomial.aeval θ P = 0 →
      ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
    intro P ⟨Q, hQ⟩ θ hθP
    have hθf : Polynomial.aeval θ f = 0 := by rw [hQ, map_mul, hθP, zero_mul]
    exact norm_lt_or_lt_norm_example2Poly hp hℓ hj hm hk hd1 hε hθf
  have hdist_gt : ∀ {P : ℤ[X]}, P ∣ f → ∀ θ : ℂ, Polynomial.aeval θ P = 0 →
      (d : ℝ) < ‖((p : ℤ) : ℂ) - θ‖ := by
    intro P hPf θ hθP
    have hp_real : ‖((p : ℤ) : ℂ)‖ = (p : ℝ) := by simp
    have hpd_r : (1 : ℝ) + (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpd
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rcases hroot_sep hPf θ hθP with hlt | hgt
    · have hinv : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      have htri := norm_sub_norm_le ((p : ℤ) : ℂ) θ
      linarith
    · have htri := norm_sub_norm_le θ ((p : ℤ) : ℂ)
      rw [norm_sub_rev] at htri
      have hsq : (p : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
      linarith
  have hp_dvd_eval0 : ∀ {P : ℤ[X]}, P ∣ f → 0 < P.natDegree → (p : ℤ) ∣ P.eval 0 := by
    intro P hPf hP_deg
    have hev := abs_leadingCoeff_mul_pow_lt_abs_eval hP_deg (x := (p : ℤ))
      (Nat.cast_nonneg d) (hdist_gt hPf)
    rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs] at hev
    have hev_nat : P.leadingCoeff.natAbs * d ^ P.natDegree < (P.eval (p : ℤ)).natAbs := by
      exact_mod_cast hev
    have hlc_pos : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP_deg))
    have hd_lt : d < (P.eval (p : ℤ)).natAbs := by
      have hpow : d ≤ d ^ P.natDegree := by simpa using Nat.pow_le_pow_right hd1 hP_deg
      calc d ≤ P.leadingCoeff.natAbs * d ^ P.natDegree := by nlinarith
        _ < (P.eval (p : ℤ)).natAbs := hev_nat
    rcases hPf with ⟨Q, hQ⟩
    have hmul_p : (P.eval (p : ℤ)).natAbs * (Q.eval (p : ℤ)).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.eval_mul, ← hQ,
        eval_example2Poly_at_prime (by omega) (by omega), natAbs_eps_mul_pow_mul hε]
    have hp_evalp : (p : ℤ) ∣ P.eval (p : ℤ) :=
      prime_dvd_of_mul_eq_prime_pow_mul_of_lt hp hnot_pd hmul_p hd_lt
    have hcongr : (p : ℤ) ∣ P.eval (p : ℤ) - P.eval 0 := by
      simpa using P.sub_dvd_eval_sub (p : ℤ) 0
    exact (dvd_sub_right hp_evalp).mp hcongr
  have hf_eval0 : f.eval 0 = (p : ℤ) ^ m := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_example2Poly' hℓ hj (by omega)]
    simp
  have hf_eval0_ne : f.eval 0 ≠ 0 := by
    rw [hf_eval0]
    exact pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero)
  have heval0_mul : f₁.eval 0 * f₂.eval 0 = f.eval 0 := by rw [← Polynomial.eval_mul, ← hmul']
  have hf₁_eval0_ne : f₁.eval 0 ≠ 0 := fun h0 ↦ hf_eval0_ne (by rw [← heval0_mul, h0, zero_mul])
  have hf₂_eval0_ne : f₂.eval 0 ≠ 0 := fun h0 ↦ hf_eval0_ne (by rw [← heval0_mul, h0, mul_zero])
  have hone_lt_eval0 : ∀ {P : ℤ[X]}, P ∣ f → 0 < P.natDegree → P.eval 0 ≠ 0 →
      1 < (P.eval 0).natAbs := by
    intro P hPf hP_deg hP0_ne
    have hdvd : p ∣ (P.eval 0).natAbs := Int.ofNat_dvd_left.mp (hp_dvd_eval0 hPf hP_deg)
    have hpos : 0 < (P.eval 0).natAbs := Int.natAbs_pos.mpr hP0_ne
    have hle : p ≤ (P.eval 0).natAbs := Nat.le_of_dvd hpos hdvd
    omega
  have houter_of_factor : ∀ {P : ℤ[X]}, P ∣ f → 0 < P.natDegree → P.leadingCoeff.natAbs = 1 →
      P.eval 0 ≠ 0 → ∃ θ : ℂ, Polynomial.aeval θ P = 0 ∧ (p : ℝ) ^ 2 < ‖θ‖ := by
    intro P hPf hP_deg hPlc hP0_ne
    refine exists_outer_root_of_one_lt_eval_zero hP_deg hPlc (hone_lt_eval0 hPf hP_deg hP0_ne) ?_
    intro θ hθ
    rcases hroot_sep hPf θ hθ with hlt | hgt
    · left
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact hlt.trans ((div_lt_one hp_pos).mpr (by linarith))
    · exact Or.inr hgt
  obtain ⟨θ₁, hθ₁_aeval, hθ₁_gt⟩ :=
    houter_of_factor ⟨f₂, hmul'⟩ hf₁_deg hlc₁ hf₁_eval0_ne
  obtain ⟨θ₂, hθ₂_aeval, hθ₂_gt⟩ :=
    houter_of_factor ⟨f₁, by rw [hmul', mul_comm]⟩ hf₂_deg hlc₂ hf₂_eval0_ne
  let Q : ℂ[X] := f.map (algebraMap ℤ ℂ)
  let Q₁ : ℂ[X] := f₁.map (algebraMap ℤ ℂ)
  let Q₂ : ℂ[X] := f₂.map (algebraMap ℤ ℂ)
  have hQ₁_ne : Q₁ ≠ 0 := by
    have hQ₁_deg : Q₁.natDegree = f₁.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective f₁
    exact Polynomial.ne_zero_of_natDegree_gt (by rw [hQ₁_deg]; exact hf₁_deg)
  have hQ₂_ne : Q₂ ≠ 0 := by
    have hQ₂_deg : Q₂.natDegree = f₂.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective f₂
    exact Polynomial.ne_zero_of_natDegree_gt (by rw [hQ₂_deg]; exact hf₂_deg)
  have hQ_mul : Q = Q₁ * Q₂ := by simp only [Q, Q₁, Q₂, hmul', Polynomial.map_mul]
  have hQ_roots : Q.roots = Q₁.roots + Q₂.roots := by
    rw [hQ_mul]; exact Polynomial.roots_mul (mul_ne_zero hQ₁_ne hQ₂_ne)
  have hθ₁_mem : θ₁ ∈ Q₁.roots.filter fun θ ↦ (p : ℝ) ^ 2 < ‖θ‖ := by
    rw [Multiset.mem_filter, Polynomial.mem_roots hQ₁_ne, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
    exact ⟨hθ₁_aeval, hθ₁_gt⟩
  have hθ₂_mem : θ₂ ∈ Q₂.roots.filter fun θ ↦ (p : ℝ) ^ 2 < ‖θ‖ := by
    rw [Multiset.mem_filter, Polynomial.mem_roots hQ₂_ne, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
    exact ⟨hθ₂_aeval, hθ₂_gt⟩
  have hcard_ge2 : 2 ≤ (Q.roots.filter fun θ ↦ (p : ℝ) ^ 2 < ‖θ‖).card := by
    rw [hQ_roots, Multiset.filter_add, Multiset.card_add]
    have h1 := Multiset.card_pos.mpr fun h0 ↦ Multiset.notMem_zero θ₁ (h0 ▸ hθ₁_mem)
    have h2 := Multiset.card_pos.mpr fun h0 ↦ Multiset.notMem_zero θ₂ (h0 ▸ hθ₂_mem)
    omega
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective f, hdeg]
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by rw [hQ_deg]; exact Nat.succ_pos j)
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
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1_le_psq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hrhs_le : |(f.coeff j : ℝ)| * (1 : ℝ) ^ j ≤ |(f.coeff j : ℝ)| * ((p : ℝ) ^ 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1_le_psq j) (abs_nonneg _)
    exact hdom.trans_le hrhs_le
  have hinner_card : (Q.roots.filter fun θ ↦ ‖θ‖ < (p : ℝ) ^ 2).card = j :=
    Polynomial.card_roots_lt_eq_of_pellet hQ_pellet_deg (by omega) (by positivity) hQ_pellet_dom
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_roots_card : Q.roots.card = j + 1 := by
    rw [← hQ_splits.natDegree_eq_card_roots, hQ_deg]
  have hfilter_congr :
      Q.roots.filter (fun θ ↦ (p : ℝ) ^ 2 < ‖θ‖) =
        Q.roots.filter (fun θ ↦ ¬ ‖θ‖ < (p : ℝ) ^ 2) := by
    refine Multiset.filter_congr fun θ hθ ↦ ?_
    have hθf : Polynomial.aeval θ f = 0 := by
      have hr : Q.IsRoot θ := (Polynomial.mem_roots hQ_ne).mp hθ
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hr
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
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

end Papers.arxiv_2309_08502
