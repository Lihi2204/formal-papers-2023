module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.FourierHypergrid
public import Papers.arxiv_2302_09013.MeanTesting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Robust Pisier's Inequality over Hypergrids

Formalization of Section 3 (`main.tex:165-170, 276-280, 563-770`) of Xi Chen and Cassandra
Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"*
(`arXiv:2302.09013v2`):

- **Pisier subpart identity**: `pisierGradTerm` and `pisier_subpart` (`\label{pisier_subpart}`,
  `main.tex:623-628`) for arbitrary $\gamma \in \mathbb{R}$ and $t \in [0, 1)$.
- **Robust and standard Pisier inequalities**: `robustPisierKernel`, `extended_robust_pisier`
  (`\label{extended_robust_pisier}`, `main.tex:563-568`), `extended_pisier`
  (`\label{extended_pisier}`, `main.tex:165-170`), and the Boolean hypercube specialization
  `boolPisierGradTerm_eq`, `boolPisierKernel_eq`, and `pisier_original` (`\label{theo:original}`,
  `main.tex:276-280`).

## Main declarations

- `Papers.arxiv_2302_09013.pisierGradTerm`, `Papers.arxiv_2302_09013.pisier_subpart`
- `Papers.arxiv_2302_09013.robustPisierKernel`,
  `Papers.arxiv_2302_09013.extended_robust_pisier`,
  `Papers.arxiv_2302_09013.extended_robust_pisier_of_two_le`,
  `Papers.arxiv_2302_09013.extended_pisier`,
  `Papers.arxiv_2302_09013.extended_pisier_of_two_le`,
  `Papers.arxiv_2302_09013.boolPisierGradTerm_eq`,
  `Papers.arxiv_2302_09013.boolPisierKernel_eq`, `Papers.arxiv_2302_09013.pisier_original`,
  `Papers.arxiv_2302_09013.pisier_original_of_two_le`

## Source correspondence

- `\label{pisier_subpart}` (`main.tex:623-628`): `pisier_subpart`
- `\label{extended_robust_pisier}` (`main.tex:563-568, 696-770`): `extended_robust_pisier`
- `\label{extended_pisier}` (`main.tex:165-170`): `extended_pisier`
- `\label{theo:original}` (`main.tex:276-280`): `pisier_original`

## Formalization Notes

None in the statements of this module; in `main.tex:279`, the expectation subscript omits `y`,
which is restored here as uniform over `Hypergrid (fun _ ↦ 2) × Hypergrid (fun _ ↦ 2)`, and the
logarithmic factor is stated both with `6 * Real.log (n + 2)` (valid for all `n`) and
`9 * Real.log n` when `2 ≤ n`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Pisier subpart identity -/

section PisierSubpart

/-- Fourier-gradient kernel
$\sum_{i \in \iota} \sum_{a \in \mathbb{Z}_{m_i}^*} \omega_i^{-a y_i} \omega_i^{a x_i}
L_i (\Delta^\gamma f)(x)$ appearing in Lemma `\ref{pisier_subpart}` (`main.tex:626`). -/
noncomputable def pisierGradTerm {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (γ : ℝ) (f : Hypergrid m → ℂ) (x y : Hypergrid m) : ℂ :=
  ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
    ZMod.stdAddChar (-a * y i) * ZMod.stdAddChar (a * x i) * coordLaplacian i (degreeOp γ f) x

lemma pisierGradTerm_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (γ : ℝ) (f : Hypergrid m → ℂ) (x y : Hypergrid m) :
    pisierGradTerm γ f x y =
      ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
        ZMod.stdAddChar (-a * y i) * ZMod.stdAddChar (a * x i) *
          coordLaplacian i (degreeOp γ f) x := by rfl

private lemma expectUniformC_prod_hypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (h : ∀ j : ι, ZMod (m j) → ℂ) :
    expectUniformC (fun y : Hypergrid m ↦ ∏ j : ι, h j (y j)) =
      ∏ j : ι, expectUniformC (h j) := by
  rw [expectUniformC_def, card_hypergrid, Nat.cast_prod, ← Finset.prod_inv_distrib,
    ← Fintype.prod_sum fun j b ↦ h j b, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [expectUniformC_def, ZMod.card]

private lemma expectUniformC_prod_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (h : ∀ j : ι, ZMod (m j) → ZMod (m j) → ℂ) :
    expectUniformC (fun p : Hypergrid m × Hypergrid m ↦ ∏ j : ι, h j (p.1 j) (p.2 j)) =
      ∏ j : ι, expectUniformC (fun q : ZMod (m j) × ZMod (m j) ↦ h j q.1 q.2) := by
  let e : (∀ j : ι, ZMod (m j) × ZMod (m j)) ≃ Hypergrid m × Hypergrid m :=
    { toFun := fun r ↦ (fun j ↦ (r j).1, fun j ↦ (r j).2)
      invFun := fun p j ↦ (p.1 j, p.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← expectUniformC_equiv e, expectUniformC_def]
  simp only [e, Equiv.coe_fn_mk]
  have hcard : (Fintype.card (∀ j : ι, ZMod (m j) × ZMod (m j)) : ℂ)⁻¹ =
      ∏ j : ι, (Fintype.card (ZMod (m j) × ZMod (m j)) : ℂ)⁻¹ := by
    rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
  have hsum : ∑ r : (∀ j : ι, ZMod (m j) × ZMod (m j)), ∏ j : ι, h j (r j).1 (r j).2 =
      ∏ j : ι, ∑ q : ZMod (m j) × ZMod (m j), h j q.1 q.2 :=
    (Fintype.prod_sum fun j (q : ZMod (m j) × ZMod (m j)) ↦ h j q.1 q.2).symm
  rw [hcard, hsum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [expectUniformC_def]

private lemma expectUniformC_stdAddChar_mul {L : ℕ} [NeZero L] (k : ZMod L) :
    expectUniformC (fun a : ZMod L ↦ ZMod.stdAddChar (k * a)) = if k = 0 then 1 else 0 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [expectUniformC_def, sum_stdAddChar_mul, ZMod.card]
  split_ifs
  · exact inv_mul_cancel₀ hL
  · simp

private lemma expectUniformC_pisier_coord_i {L : ℕ} [NeZero L] (t : ℝ)
    (a u v : ZMod L) (ha : a ≠ 0) :
    expectUniformC (fun q : ZMod L × ZMod L ↦
      ZMod.stdAddChar (-a * q.2) * ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1) *
        ((t : ℂ) * ZMod.stdAddChar (-(v * q.1)) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v * q.2)))) =
      if a = -u ∧ v = u then ((1 - t : ℝ) : ℂ) else 0 := by
  have hsplit : (fun q : ZMod L × ZMod L ↦
      ZMod.stdAddChar (-a * q.2) * ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1) *
        ((t : ℂ) * ZMod.stdAddChar (-(v * q.1)) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v * q.2)))) =
      fun q ↦ (t : ℂ) * ((ZMod.stdAddChar ((a + u - v) * q.1)) * ZMod.stdAddChar (-a * q.2)) +
        ((1 - t : ℝ) : ℂ) * (ZMod.stdAddChar ((a + u) * q.1) *
          ZMod.stdAddChar (-(a + v) * q.2)) := by
    ext q
    have h1 : ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1) *
        ZMod.stdAddChar (-(v * q.1)) = ZMod.stdAddChar ((a + u - v) * q.1) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    have h2 : ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1) =
        ZMod.stdAddChar ((a + u) * q.1) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have h3 : ZMod.stdAddChar (-a * q.2) * ZMod.stdAddChar (-(v * q.2)) =
        ZMod.stdAddChar (-(a + v) * q.2) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc ZMod.stdAddChar (-a * q.2) * ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1) *
          ((t : ℂ) * ZMod.stdAddChar (-(v * q.1)) +
            ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v * q.2)))
        = (t : ℂ) * ((ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1) *
            ZMod.stdAddChar (-(v * q.1))) * ZMod.stdAddChar (-a * q.2)) +
          ((1 - t : ℝ) : ℂ) * ((ZMod.stdAddChar (a * q.1) * ZMod.stdAddChar (u * q.1)) *
            (ZMod.stdAddChar (-a * q.2) * ZMod.stdAddChar (-(v * q.2)))) := by ring
      _ = _ := by rw [h1, h2, h3]
  rw [hsplit, expectUniformC_add, expectUniformC_const_mul, expectUniformC_const_mul,
    expectUniformC_prod, expectUniformC_prod]
  have hna : (-a : ZMod L) ≠ 0 := neg_ne_zero.mpr ha
  have hzero : expectUniformC (fun x : ZMod L ↦ expectUniformC fun y : ZMod L ↦
      ZMod.stdAddChar ((a + u - v) * x) * ZMod.stdAddChar (-a * y)) = 0 := by
    simp_rw [expectUniformC_const_mul, expectUniformC_stdAddChar_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hna, mul_zero, expectUniformC_const]
  have hfact : expectUniformC (fun x : ZMod L ↦ expectUniformC fun y : ZMod L ↦
      ZMod.stdAddChar ((a + u) * x) * ZMod.stdAddChar (-(a + v) * y)) =
      (if a + u = 0 then (1 : ℂ) else 0) * (if -(a + v) = 0 then (1 : ℂ) else 0) := by
    simp_rw [expectUniformC_const_mul, expectUniformC_stdAddChar_mul,
      expectUniformC_mul_const, expectUniformC_stdAddChar_mul]
  rw [hzero, mul_zero, zero_add, hfact]
  by_cases h1 : a = -u <;> by_cases h2 : v = u
  · subst h1 h2; simp
  · have h2' : -(a + v) ≠ 0 := by
      rw [h1, neg_ne_zero, neg_add_eq_sub, sub_ne_zero]; exact h2
    rw [ite_eq_right h2', mul_zero, mul_zero, ite_eq_right fun h ↦ h2 h.2]
  · have h1' : a + u ≠ 0 := fun h ↦ h1 (eq_neg_iff_add_eq_zero.mpr h)
    rw [ite_eq_right h1', zero_mul, mul_zero, ite_eq_right fun h ↦ h1 h.1]
  · have h1' : a + u ≠ 0 := fun h ↦ h1 (eq_neg_iff_add_eq_zero.mpr h)
    rw [ite_eq_right h1', zero_mul, mul_zero, ite_eq_right fun h ↦ h1 h.1]

private lemma expectUniformC_pisier_coord_ne {L : ℕ} [NeZero L] (t : ℝ) (u v : ZMod L) :
    expectUniformC (fun q : ZMod L × ZMod L ↦
      ZMod.stdAddChar (u * q.1) *
        ((t : ℂ) * ZMod.stdAddChar (-(v * q.1)) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v * q.2)))) =
      if v = u then (if u ≠ 0 then (t : ℂ) else 1) else 0 := by
  have hsplit : (fun q : ZMod L × ZMod L ↦
      ZMod.stdAddChar (u * q.1) *
        ((t : ℂ) * ZMod.stdAddChar (-(v * q.1)) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v * q.2)))) =
      fun q ↦ (t : ℂ) * ZMod.stdAddChar ((u - v) * q.1) +
        ((1 - t : ℝ) : ℂ) * (ZMod.stdAddChar (u * q.1) * ZMod.stdAddChar (-v * q.2)) := by
    ext q
    have h1 : ZMod.stdAddChar (u * q.1) * ZMod.stdAddChar (-(v * q.1)) =
        ZMod.stdAddChar ((u - v) * q.1) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have h2 : ZMod.stdAddChar (-(v * q.2)) = ZMod.stdAddChar (-v * q.2) := by congr 1; ring
    calc ZMod.stdAddChar (u * q.1) *
          ((t : ℂ) * ZMod.stdAddChar (-(v * q.1)) +
            ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v * q.2)))
        = (t : ℂ) * (ZMod.stdAddChar (u * q.1) * ZMod.stdAddChar (-(v * q.1))) +
          ((1 - t : ℝ) : ℂ) * (ZMod.stdAddChar (u * q.1) * ZMod.stdAddChar (-(v * q.2))) := by
            ring
      _ = _ := by rw [h1, h2]
  rw [hsplit, expectUniformC_add, expectUniformC_const_mul, expectUniformC_const_mul,
    expectUniformC_prod, expectUniformC_prod]
  have ht1 : expectUniformC (fun x : ZMod L ↦
      expectUniformC fun _ : ZMod L ↦ ZMod.stdAddChar ((u - v) * x)) =
      if v = u then 1 else 0 := by
    simp_rw [expectUniformC_const, expectUniformC_stdAddChar_mul]
    simp [sub_eq_zero, eq_comm]
  have ht2 : expectUniformC (fun x : ZMod L ↦
      expectUniformC fun y : ZMod L ↦ ZMod.stdAddChar (u * x) * ZMod.stdAddChar (-v * y)) =
      (if u = 0 then (1 : ℂ) else 0) * (if v = 0 then (1 : ℂ) else 0) := by
    simp_rw [expectUniformC_const_mul, expectUniformC_stdAddChar_mul,
      expectUniformC_mul_const, expectUniformC_stdAddChar_mul, neg_eq_zero]
  rw [ht1, ht2]
  by_cases hvu : v = u
  · subst hvu
    by_cases hv0 : v = 0 <;> simp [hv0]
  · have hnot : ¬ (u = 0 ∧ v = 0) := fun ⟨h1, h2⟩ ↦ hvu (h2.trans h1.symm)
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;> simp_all

/-- Lemma `\ref{pisier_subpart}` (`main.tex:623-628`): exact Fourier identity relating the
weighted $\Delta^\gamma$ inner product to the interpolated gradient expectation for any
$\gamma \in \mathbb{R}$ and $t \in [0, 1)$. -/
theorem pisier_subpart {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (γ : ℝ)
    (f g : Hypergrid m → ℂ) :
    ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0),
        (t : ℂ) ^ (freqWeight u - 1) * (((freqWeight u : ℝ) ^ (γ + 1) : ℝ) : ℂ) *
          fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u) =
      ((1 - t : ℝ) : ℂ)⁻¹ *
        expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
          starRingEnd ℂ (interpOp t ht0 ht1.le g p.1 p.2) * pisierGradTerm γ f p.1 p.2) := by
  have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht1.ne')
  have hA (i : ι) (a : ZMod (m i)) (ha : a ≠ 0) (u v : Hypergrid m) (hui : u i ≠ 0) :
      expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        ZMod.stdAddChar (-a * p.2 i) * ZMod.stdAddChar (a * p.1 i) * hypergridChar u p.1 *
          ∏ j : ι, ((t : ℂ) * ZMod.stdAddChar (-(v j * p.1 j)) +
            ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v j * p.2 j)))) =
        if a = -u i ∧ v = u then ((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1) else 0 := by
    let h (j : ι) (x y : ZMod (m j)) : ℂ :=
      (if hji : j = i then ZMod.stdAddChar (-(hji ▸ a) * y) * ZMod.stdAddChar ((hji ▸ a) * x)
        else 1) * ZMod.stdAddChar (u j * x) *
        ((t : ℂ) * ZMod.stdAddChar (-(v j * x)) +
          ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v j * y)))
    have hfun : (fun p : Hypergrid m × Hypergrid m ↦
        ZMod.stdAddChar (-a * p.2 i) * ZMod.stdAddChar (a * p.1 i) * hypergridChar u p.1 *
          ∏ j : ι, ((t : ℂ) * ZMod.stdAddChar (-(v j * p.1 j)) +
            ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v j * p.2 j)))) =
        fun p ↦ ∏ j : ι, h j (p.1 j) (p.2 j) := by
      ext p
      have hfac : ZMod.stdAddChar (-a * p.2 i) * ZMod.stdAddChar (a * p.1 i) =
          ∏ j : ι, if hji : j = i then
            ZMod.stdAddChar (-(hji ▸ a) * p.2 j) * ZMod.stdAddChar ((hji ▸ a) * p.1 j)
          else 1 := by
        rw [Finset.prod_eq_single i (fun j _ hj ↦ dite_eq_right hj)
          (fun h ↦ absurd (mem_univ i) h), dite_eq_left rfl]
      rw [hfac, hypergridChar_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hfun, expectUniformC_prod_pair, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have hi_eval : expectUniformC (fun q : ZMod (m i) × ZMod (m i) ↦ h i q.1 q.2) =
        if a = -u i ∧ v i = u i then ((1 - t : ℝ) : ℂ) else 0 := by
      simpa [h] using expectUniformC_pisier_coord_i t a (u i) (v i) ha
    have hj_eval (j : ι) (hj : j ∈ univ.erase i) :
        expectUniformC (fun q : ZMod (m j) × ZMod (m j) ↦ h j q.1 q.2) =
          if v j = u j then (if u j ≠ 0 then (t : ℂ) else 1) else 0 := by
      simpa [h, Finset.ne_of_mem_erase hj] using expectUniformC_pisier_coord_ne t (u j) (v j)
    rw [hi_eval, Finset.prod_congr rfl hj_eval]
    by_cases hcond : a = -u i ∧ v = u
    · rcases hcond with ⟨ha_eq, hvu⟩
      rw [ha_eq, hvu]
      simp only [and_self, ↓reduceIte]
      have hprod_t : (∏ j ∈ univ.erase i, if u j ≠ 0 then (t : ℂ) else 1) =
          (t : ℂ) ^ (freqWeight u - 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        have hfilt : (univ.erase i).filter (fun j ↦ u j ≠ 0) = (freqSupport u).erase i := by
          ext j; simp [Finset.mem_erase, mem_freqSupport_iff]
        rw [hfilt, Finset.card_erase_of_mem (mem_freqSupport_iff.mpr hui), freqWeight_def]
      rw [hprod_t]
    · by_cases ha_eq : a = -u i
      · have hv_ne : v ≠ u := fun hvu ↦ hcond ⟨ha_eq, hvu⟩
        obtain ⟨k, hk⟩ : ∃ k : ι, v k ≠ u k := Function.ne_iff.mp hv_ne
        by_cases hki : k = i
        · subst hki
          have hne_vi : ¬(a = -u k ∧ v k = u k) := fun ⟨_, h⟩ ↦ hk h
          rw [ite_eq_right hne_vi, zero_mul, ite_eq_right hcond]
        · have hzero : ∏ j ∈ univ.erase i, (if v j = u j then
              (if u j ≠ 0 then (t : ℂ) else 1) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, mem_univ k⟩)
              (ite_eq_right hk)
          rw [hzero, mul_zero, ite_eq_right hcond]
      · have hne_vi : ¬(a = -u i ∧ v i = u i) := fun ⟨h, _⟩ ↦ ha_eq h
        rw [ite_eq_right hne_vi, zero_mul, ite_eq_right hcond]
  have hRHS_expand :
      expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1.le g p.1 p.2) * pisierGradTerm γ f p.1 p.2) =
      ∑ i : ι, ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u i ≠ 0),
        ((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1) *
          (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
          fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u) := by
    have hexpand (x y : Hypergrid m) :
        starRingEnd ℂ (interpOp t ht0 ht1.le g x y) * pisierGradTerm γ f x y =
          ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
            ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u i ≠ 0),
              ∑ v : Hypergrid m,
                (fourierCoeffHypergrid f u * (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
                  starRingEnd ℂ (fourierCoeffHypergrid g v)) *
                (ZMod.stdAddChar (-a * y i) * ZMod.stdAddChar (a * x i) * hypergridChar u x *
                  ∏ j : ι, ((t : ℂ) * ZMod.stdAddChar (-(v j * x j)) +
                    ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v j * y j)))) := by
      rw [interpOp_eq_fourier, map_sum, pisierGradTerm_def]
      simp_rw [map_mul, map_prod, map_add, map_mul, Complex.conj_ofReal, conj_stdAddChar,
        coordLaplacian_eq_fourier, fourierCoeffHypergrid_degreeOp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring_nf
    simp_rw [fun p : Hypergrid m × Hypergrid m ↦ hexpand p.1 p.2]
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectUniformC_sum, Finset.sum_congr rfl (fun _ _ ↦ expectUniformC_sum _ _),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hui : u i ≠ 0 := (Finset.mem_filter.mp hu).2
    have hswap_v : ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
        expectUniformC (fun p : Hypergrid m × Hypergrid m ↦ ∑ v : Hypergrid m,
          (fourierCoeffHypergrid f u * (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
            starRingEnd ℂ (fourierCoeffHypergrid g v)) *
          (ZMod.stdAddChar (-a * p.2 i) * ZMod.stdAddChar (a * p.1 i) * hypergridChar u p.1 *
            ∏ j : ι, ((t : ℂ) * ZMod.stdAddChar (-(v j * p.1 j)) +
              ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(v j * p.2 j))))) =
        ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ∑ v : Hypergrid m,
          (fourierCoeffHypergrid f u * (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
            starRingEnd ℂ (fourierCoeffHypergrid g v)) *
          (if a = -u i ∧ v = u then ((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1)
            else 0) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [expectUniformC_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [expectUniformC_const_mul, hA i a (Finset.mem_filter.mp ha).2 u v hui]
    rw [hswap_v]
    have hna : (-u i : ZMod (m i)) ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0) :=
      Finset.mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr hui⟩
    rw [Finset.sum_eq_single (-u i) (fun a _ hau ↦ by simp [hau]) (fun h ↦ absurd hna h),
      Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu]) (fun h ↦ absurd (mem_univ u) h)]
    simp only [and_self, ↓reduceIte]; ring
  rw [hRHS_expand]
  have hswap_ui : ∑ i : ι, ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u i ≠ 0),
      ((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1) *
        (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
        fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u) =
      ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0),
        ((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1) *
          (((freqWeight u : ℝ) ^ (γ + 1) : ℝ) : ℂ) *
          fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hu_pos : (0 : ℝ) < freqWeight u := by exact_mod_cast freqWeight_pos_iff.mpr hu0
      have hcount : ∑ i : ι, (if u i ≠ 0 then
          ((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1) *
            (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
            fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u)
          else 0) =
          (freqWeight u : ℂ) * (((1 - t : ℝ) : ℂ) * (t : ℂ) ^ (freqWeight u - 1) *
            (((freqWeight u : ℝ) ^ γ : ℝ) : ℂ) *
            fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp [freqWeight_def, freqSupport_def]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h), hcount,
        Real.rpow_add_one hu_pos.ne' γ, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
  rw [hswap_ui, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [mul_assoc]
  rw [inv_mul_cancel_left₀ h1t]

end PisierSubpart

/-! ### 2. Robust and standard Pisier's inequalities and Boolean hypercube corollaries -/

section RobustPisier

/-- Oriented gradient kernel inside Theorem `\ref{extended_robust_pisier}` (`main.tex:566`):
$$\sum_{i \in \iota} \sum_{a \in \mathbb{Z}_{m_i}^*}
\sum_{\substack{d \in \mathbb{Z}_{m_i}^* \\ (x, x^{(i) \to x_i + d}) \in G}}
(1 - \omega_i^{a d})\,\omega_i^{-a y_i}\,\omega_i^{a x_i}\,L_i^{x_i + d} f(x).$$ -/
noncomputable def robustPisierKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (G : Digraph (Hypergrid m))
    (x y : Hypergrid m) : ℂ := by
  classical
  exact ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
    ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
      (1 - ZMod.stdAddChar (a * d)) * ZMod.stdAddChar (-a * y i) *
        ZMod.stdAddChar (a * x i) * coordLaplacianDir i (x i + d) f x

lemma robustPisierKernel_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (G : Digraph (Hypergrid m))
    [DecidableRel G.Adj] (x y : Hypergrid m) :
    robustPisierKernel f G x y =
      ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
        ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
          (1 - ZMod.stdAddChar (a * d)) * ZMod.stdAddChar (-a * y i) *
            ZMod.stdAddChar (a * x i) * coordLaplacianDir i (x i + d) f x := by
  simp only [robustPisierKernel]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  exact Finset.sum_congr (by ext d; simp) fun d _ ↦ rfl

private lemma expectUniformC_interp_y_inv_coordUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : Hypergrid m → ℂ) (i : ι) {a : ZMod (m i)} (ha : a ≠ 0)
    (x : Hypergrid m) (c : ZMod (m i)) :
    expectUniformC (fun y : Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g (coordUpdate x i c) y) * ZMod.stdAddChar (-a * y i)) =
      expectUniformC (fun y : Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) := by
  let fac (x' u : Hypergrid m) (j : ι) (yj : ZMod (m j)) : ℂ :=
    (if hji : j = i then ZMod.stdAddChar (-(hji ▸ a) * yj) else 1) *
      ((t : ℂ) * ZMod.stdAddChar (-(u j * x' j)) +
        ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(u j * yj)))
  have hformula (x' : Hypergrid m) :
      expectUniformC (fun y : Hypergrid m ↦
          starRingEnd ℂ (interpOp t ht0 ht1 g x' y) * ZMod.stdAddChar (-a * y i)) =
        ∑ u : Hypergrid m, starRingEnd ℂ (fourierCoeffHypergrid g u) *
          ∏ j : ι, expectUniformC (fac x' u j) := by
    have hrew (y : Hypergrid m) :
        starRingEnd ℂ (interpOp t ht0 ht1 g x' y) * ZMod.stdAddChar (-a * y i) =
          ∑ u : Hypergrid m, starRingEnd ℂ (fourierCoeffHypergrid g u) *
            ∏ j : ι, fac x' u j (y j) := by
      rw [interpOp_eq_fourier, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [map_mul, map_prod, map_add, Complex.conj_ofReal, conj_stdAddChar]
      have hch : ZMod.stdAddChar (-a * y i) =
          ∏ j : ι, if hji : j = i then ZMod.stdAddChar (-(hji ▸ a) * y j) else 1 := by
        rw [Finset.prod_eq_single i (fun j _ hj ↦ dite_eq_right hj)
          (fun h ↦ absurd (mem_univ i) h), dite_eq_left rfl]
      rw [mul_assoc, hch, mul_comm (∏ _ : ι, _), ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [expectUniformC_const_mul, expectUniformC_prod_hypergrid]
  have hi_eval (x' u : Hypergrid m) :
      expectUniformC (fac x' u i) =
        ((1 - t : ℝ) : ℂ) * expectUniformC (fun yi : ZMod (m i) ↦
          ZMod.stdAddChar (-(a + u i) * yi)) := by
    have hna : (-a : ZMod (m i)) ≠ 0 := neg_ne_zero.mpr ha
    have hsplit : fac x' u i = fun yi : ZMod (m i) ↦
        ((t : ℂ) * ZMod.stdAddChar (-(u i * x' i))) * ZMod.stdAddChar (-a * yi) +
        ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(a + u i) * yi) := by
      ext yi
      dsimp only [fac]
      rw [dite_eq_left rfl]
      have hadd : ZMod.stdAddChar (-a * yi) * ZMod.stdAddChar (-(u i * yi)) =
          ZMod.stdAddChar (-(a + u i) * yi) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [mul_add, ← hadd]; ring
    rw [hsplit, expectUniformC_add, expectUniformC_const_mul, expectUniformC_const_mul,
      expectUniformC_stdAddChar_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hna, mul_zero,
      zero_add]
  rw [hformula (coordUpdate x i c), hformula x]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ _ (mem_univ i), hi_eval, hi_eval]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  congr 1
  ext yj
  simp [fac, hne]

private lemma expectUniformC_edge_pairing {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (f g : Hypergrid m → ℂ) {G : Digraph (Hypergrid m)}
    (hG : G.IsOrientationOf (hypergridGraph m)) :
    expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * pisierGradTerm 0 f p.1 p.2) =
      expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * robustPisierKernel f G p.1 p.2) := by
  classical
  have hLHS : expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * pisierGradTerm 0 f p.1 p.2) =
      ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
        expectUniformC (fun x : Hypergrid m ↦
          expectUniformC (fun y : Hypergrid m ↦
            starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
            ZMod.stdAddChar (a * x i) *
            ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0),
              coordLaplacianDir i (x i + d) f x) := by
    have hexpL (x y : Hypergrid m) :
        starRingEnd ℂ (interpOp t ht0 ht1 g x y) * pisierGradTerm 0 f x y =
          ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
            (starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
              ZMod.stdAddChar (a * x i) *
              ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0),
                coordLaplacianDir i (x i + d) f x := by
      rw [pisierGradTerm_def, degreeOp_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hshift : coordLaplacian i f x =
          ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0),
            coordLaplacianDir i (x i + d) f x := by
        rw [coordLaplacian_eq_sum_coordLaplacianDir,
          ← Fintype.sum_equiv (Equiv.addLeft (x i)) _ _ fun _ ↦ rfl, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hd : d = 0
        · subst hd; simp [coordLaplacianDir_self]
        · simp [hd]
      rw [hshift]; ring
    simp_rw [fun p : Hypergrid m × Hypergrid m ↦ hexpL p.1 p.2]
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [expectUniformC_prod]
    congr 1; ext x; dsimp only
    rw [expectUniformC_mul_const, expectUniformC_mul_const]
  have hRHS : expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * robustPisierKernel f G p.1 p.2) =
      ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
        expectUniformC (fun x : Hypergrid m ↦
          expectUniformC (fun y : Hypergrid m ↦
            starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
            ZMod.stdAddChar (a * x i) *
            ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦
                d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
              (1 - ZMod.stdAddChar (a * d)) * coordLaplacianDir i (x i + d) f x) := by
    have hexpR (x y : Hypergrid m) :
        starRingEnd ℂ (interpOp t ht0 ht1 g x y) * robustPisierKernel f G x y =
          ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
            (starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
              ZMod.stdAddChar (a * x i) *
              ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦
                  d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
                (1 - ZMod.stdAddChar (a * d)) * coordLaplacianDir i (x i + d) f x := by
      rw [robustPisierKernel_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (by ext d; simp) fun d _ ↦ ?_
      ring
    simp_rw [fun p : Hypergrid m × Hypergrid m ↦ hexpR p.1 p.2]
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [expectUniformC_prod]
    congr 1; ext x; dsimp only
    have hc := expectUniformC_mul_const
      (fun y : Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i) *
          ZMod.stdAddChar (a * x i))
      (∑ d ∈ univ.filter (fun d : ZMod (m i) ↦
          d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
        (1 - ZMod.stdAddChar (a * d)) * coordLaplacianDir i (x i + d) f x)
    rw [hc, expectUniformC_mul_const]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
  set S : Hypergrid m → ℂ := fun x ↦
    expectUniformC (fun y : Hypergrid m ↦
      starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i))
  have hS_inv (x : Hypergrid m) (c : ZMod (m i)) : S (coordUpdate x i c) = S x :=
    expectUniformC_interp_y_inv_coordUpdate ht0 ht1 g i ha_ne x c
  let F (x : Hypergrid m) (d : ZMod (m i)) : ℂ :=
    S x * ZMod.stdAddChar (a * x i) * coordLaplacianDir i (x i + d) f x
  have hsplit_pair (x : Hypergrid m) (d : ZMod (m i)) :
      F x d = (if d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d)) then F x d else 0) +
        (if d ≠ 0 ∧ G.Adj (coordUpdate x i (x i + d)) x then F x d else 0) := by
    by_cases hd0 : d = 0
    · subst hd0; simp [F, coordLaplacianDir_self]
    · have hne : x i ≠ x i + d := fun h ↦ hd0 (by simpa using congrArg (· - x i) h.symm)
      have hadjH : (hypergridGraph m).Adj x (coordUpdate x i (x i + d)) :=
        (hypergridGraph_adj_coordUpdate_iff x i (x i + d)).mpr hne
      rcases hG.adj_or_adj_of_adj hadjH with h1 | h2
      · have hnot2 : ¬ G.Adj (coordUpdate x i (x i + d)) x := hG.isOriented.not_adj_symm h1
        simp [hd0, h1, hnot2]
      · have hnot1 : ¬ G.Adj x (coordUpdate x i (x i + d)) := hG.isOriented.not_adj_symm h2
        simp [hd0, hnot1, h2]
  have hsum_F : expectUniformC (fun x : Hypergrid m ↦
      ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0), F x d) =
      expectUniformC (fun x : Hypergrid m ↦
        ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
          (F x d + F (coordUpdate x i (x i + d)) (-d))) := by
    simp_rw [expectUniformC_def]
    congr 1
    let inv : Hypergrid m × ZMod (m i) ≃ Hypergrid m × ZMod (m i) :=
      { toFun := fun p ↦ (coordUpdate p.1 i (p.1 i + p.2), -p.2)
        invFun := fun p ↦ (coordUpdate p.1 i (p.1 i + p.2), -p.2)
        left_inv := fun ⟨x, d⟩ ↦ by ext1 <;> simp [coordUpdate_idem, add_neg_cancel_right]
        right_inv := fun ⟨x, d⟩ ↦ by ext1 <;> simp [coordUpdate_idem, add_neg_cancel_right] }
    have hflip : (∑ x : Hypergrid m, ∑ d : ZMod (m i),
        if d ≠ 0 ∧ G.Adj (coordUpdate x i (x i + d)) x then F x d else 0) =
        ∑ x : Hypergrid m, ∑ d : ZMod (m i),
          if d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d)) then
            F (coordUpdate x i (x i + d)) (-d) else 0 := by
      rw [← Fintype.sum_prod_type (f := fun p : Hypergrid m × ZMod (m i) ↦
          if p.2 ≠ 0 ∧ G.Adj (coordUpdate p.1 i (p.1 i + p.2)) p.1 then F p.1 p.2 else 0),
        ← Fintype.sum_prod_type (f := fun p : Hypergrid m × ZMod (m i) ↦
          if p.2 ≠ 0 ∧ G.Adj p.1 (coordUpdate p.1 i (p.1 i + p.2)) then
            F (coordUpdate p.1 i (p.1 i + p.2)) (-p.2) else 0),
        ← Equiv.sum_comp inv]
      refine Finset.sum_congr rfl fun ⟨x, d⟩ _ ↦ ?_
      simp only [inv, Equiv.coe_fn_mk]
      have hback : coordUpdate (coordUpdate x i (x i + d)) i
          ((coordUpdate x i (x i + d)) i + -d) = x := by
        simp [coordUpdate_idem]
      simp only [hback, neg_ne_zero]
    calc ∑ x : Hypergrid m, ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0), F x d
        = ∑ x : Hypergrid m, ∑ d : ZMod (m i),
            ((if d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d)) then F x d else 0) +
              (if d ≠ 0 ∧ G.Adj (coordUpdate x i (x i + d)) x then F x d else 0)) := by
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          by_cases hd : d = 0
          · subst hd; simp
          · conv_lhs => rw [ite_eq_left hd, hsplit_pair x d]
      _ = (∑ x : Hypergrid m, ∑ d : ZMod (m i),
            if d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d)) then F x d else 0) +
          (∑ x : Hypergrid m, ∑ d : ZMod (m i),
            if d ≠ 0 ∧ G.Adj (coordUpdate x i (x i + d)) x then F x d else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = ∑ x : Hypergrid m, ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦
              d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
            (F x d + F (coordUpdate x i (x i + d)) (-d)) := by
          rw [hflip, ← Finset.sum_add_distrib]
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
  have hpair_eq (x : Hypergrid m) (d : ZMod (m i)) :
      F x d + F (coordUpdate x i (x i + d)) (-d) =
        S x * ZMod.stdAddChar (a * x i) *
          ((1 - ZMod.stdAddChar (a * d)) * coordLaplacianDir i (x i + d) f x) := by
    dsimp only [F]
    rw [hS_inv, coordUpdate_same, add_neg_cancel_right,
      coordLaplacianDir_skew i (x i + d) f x,
      show a * (x i + d) = a * x i + a * d by ring, AddChar.map_add_eq_mul]
    ring
  calc expectUniformC (fun x : Hypergrid m ↦ S x * ZMod.stdAddChar (a * x i) *
          ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0), coordLaplacianDir i (x i + d) f x)
      = expectUniformC (fun x : Hypergrid m ↦
          ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0), F x d) := by
          congr 1; ext x; simp [F, Finset.mul_sum]
    _ = expectUniformC (fun x : Hypergrid m ↦
          ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
            (F x d + F (coordUpdate x i (x i + d)) (-d))) := hsum_F
    _ = expectUniformC (fun x : Hypergrid m ↦ S x * ZMod.stdAddChar (a * x i) *
          ∑ d ∈ univ.filter (fun d : ZMod (m i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
            (1 - ZMod.stdAddChar (a * d)) * coordLaplacianDir i (x i + d) f x) := by
          congr 1; ext x; simp_rw [hpair_eq, Finset.mul_sum]

private lemma one_div_three_le_noise_rpow (n : ℕ) :
    (1 / 3 : ℝ) ≤ (2 * (1 - 1 / (2 * (n : ℝ) + 2)) - 1) ^ n := by
  have h2ρ : 2 * (1 - 1 / (2 * (n : ℝ) + 2)) - 1 = (n : ℝ) / ((n : ℝ) + 1) := by
    have hden : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [h2ρ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hadd : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / (n : ℝ))
    have hpow_exp : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      calc (1 + 1 / (n : ℝ)) ^ n
          ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hadd n
        _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
    have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv_eq : (n : ℝ) / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
      field_simp [hn_pos.ne']
    rw [hinv_eq, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (hpow_exp.trans hexp3.le)

private lemma pisier_integral_master {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {s : ℝ} (hs : 1 ≤ s) {f : Hypergrid m → ℂ}
    (hf0 : expectUniformC f = 0) (H : Hypergrid m × Hypergrid m → ℂ)
    (hEq : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : Hypergrid m → ℂ),
      expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * pisierGradTerm 0 f p.1 p.2) =
      expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * H p)) :
    lpNormUniform s f ≤ 3 * Real.log (2 * (Fintype.card ι : ℝ) + 2) * lpNormUniform s H := by
  let n := Fintype.card ι
  let ρ : ℝ := 1 - 1 / (2 * (n : ℝ) + 2)
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hρ_half : 1 / 2 ≤ ρ := by
    have hden_ge : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have : 1 / (2 * (n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden_ge
    dsimp only [ρ]; linarith
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) hρ_half
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [one_div_pos.mpr hden_pos]
  have hρ1 : ρ ≤ 1 := hρ_lt1.le
  have hnorm_T : (1 / 3 : ℝ) * lpNormUniform s f ≤ lpNormUniform s (noiseOp ρ hρ0 hρ1 f) :=
    (mul_le_mul_of_nonneg_right (one_div_three_le_noise_rpow n)
      (lpNormUniform_nonneg s f)).trans (lpNormUniform_le_noiseOp hρ0 hρ1 hρ_half hs f)
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  rcases eq_or_lt_of_le (lpNormUniform_nonneg s (noiseOp ρ hρ0 hρ1 f)) with hT0 | hTpos
  · have hf_eq0 : lpNormUniform s f = 0 := le_antisymm (by linarith) (lpNormUniform_nonneg s f)
    rw [hf_eq0]
    exact mul_nonneg (mul_nonneg (by norm_num) hlog_nn) (lpNormUniform_nonneg s H)
  · have hwitness : ∃ g : Hypergrid m → ℂ,
        innerUniform (noiseOp ρ hρ0 hρ1 f) g = (lpNormUniform s (noiseOp ρ hρ0 hρ1 f) : ℂ) ∧
        ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          ‖expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
            starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * H p)‖ ≤ lpNormUniform s H := by
      rcases hs.eq_or_lt with rfl | hs_gt1
      · obtain ⟨g, hg_inf, hg_inn⟩ :=
          exists_norm_le_one_innerUniform_eq_lpNormUniform_one (noiseOp ρ hρ0 hρ1 f)
        refine ⟨g, hg_inn, fun t ht0 ht1 ↦ (norm_expectUniformC_le _).trans ?_⟩
        rw [lpNormUniform_one]
        refine expectPMF_mono (uniformPMF _) fun p ↦ ?_
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_interpOp_le ht0 ht1 hg_inf p.1 p.2)
      · let q := s.conjExponent
        have hpq : s.HolderConjugate q := Real.HolderConjugate.conjExponent hs_gt1
        obtain ⟨g, hg_q, hg_inn⟩ := exists_lpNormUniform_eq_one_innerUniform_eq hpq hTpos
        refine ⟨g, hg_inn, fun t ht0 ht1 ↦ ?_⟩
        have hholder := norm_expectUniformC_mul_le hpq.symm
          (fun p : Hypergrid m × Hypergrid m ↦ starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2)) H
        rw [lpNormUniform_conj] at hholder
        have hcon := lpNormUniform_interpOp_le ht0 ht1 hpq.symm.lt.le g
        have hmul_le : lpNormUniform q (fun p : Hypergrid m × Hypergrid m ↦
            interpOp t ht0 ht1 g p.1 p.2) * lpNormUniform s H ≤ 1 * lpNormUniform s H :=
          mul_le_mul_of_nonneg_right (hcon.trans_eq hg_q) (lpNormUniform_nonneg s H)
        exact hholder.trans (hmul_le.trans (one_mul _).le)
    obtain ⟨g, hg_inn, hg_bound⟩ := hwitness
    let coeff (u : Hypergrid m) : ℝ :=
      (freqWeight u : ℝ) *
        (fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u)).re
    let P (t : ℝ) : ℝ :=
      ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0), coeff u * t ^ (freqWeight u - 1)
    have hT_eq_int : lpNormUniform s (noiseOp ρ hρ0 hρ1 f) = ∫ t in (0 : ℝ)..ρ, P t := by
      have hT_sum : (lpNormUniform s (noiseOp ρ hρ0 hρ1 f) : ℂ) =
          ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0),
            (ρ : ℂ) ^ (freqWeight u) * fourierCoeffHypergrid f u *
              starRingEnd ℂ (fourierCoeffHypergrid g u) := by
        rw [← hg_inn, innerUniform_eq_sum_fourierCoeffHypergrid, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [fourierCoeffHypergrid_noiseOp]
        by_cases hu0 : u = 0
        · subst hu0; simp [hf0]
        · simp [hu0, mul_assoc]
      have hre : lpNormUniform s (noiseOp ρ hρ0 hρ1 f) =
          ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0),
            ρ ^ (freqWeight u) *
              (fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u)).re := by
        have h := congrArg Complex.re hT_sum
        rw [Complex.ofReal_re, Complex.re_sum] at h
        refine h.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
        rw [mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hP_sum : ∫ t in (0 : ℝ)..ρ, P t =
          ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0),
            ∫ t in (0 : ℝ)..ρ, coeff u * t ^ (freqWeight u - 1) :=
        intervalIntegral.integral_finsetSum fun u _ ↦
          (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 ρ
      rw [hre, hP_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hw_pos : 0 < freqWeight u := freqWeight_pos_iff.mpr hu0
      have hw_sub : freqWeight u - 1 + 1 = freqWeight u := Nat.sub_add_cancel hw_pos
      rw [intervalIntegral.integral_const_mul, integral_pow, hw_sub, zero_pow hw_pos.ne',
        sub_zero]
      have hne : (freqWeight u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
      dsimp only [coeff]
      have hcast : ((freqWeight u - 1 : ℕ) : ℝ) + 1 = (freqWeight u : ℝ) := by
        exact_mod_cast hw_sub
      rw [hcast]
      field_simp [hne]
    have hP_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) ρ) : P t ≤ (1 - t)⁻¹ * lpNormUniform s H := by
      have ht0 : 0 ≤ t := ht.1
      have ht_lt1 : t < 1 := ht.2.trans_lt hρ_lt1
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hsub_re := congrArg Complex.re (pisier_subpart ht0 ht_lt1 0 f g)
      have hP_eq : P t = (((1 - t : ℝ) : ℂ)⁻¹ *
          expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
            starRingEnd ℂ (interpOp t ht0 ht_lt1.le g p.1 p.2) *
              pisierGradTerm 0 f p.1 p.2)).re := by
        rw [← hsub_re, Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hterm : ((t : ℂ) ^ (freqWeight u - 1) *
            (((freqWeight u : ℝ) ^ (0 + 1 : ℝ) : ℝ) : ℂ) *
            fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u)).re =
            coeff u * t ^ (freqWeight u - 1) := by
          rw [zero_add, Real.rpow_one, ← Complex.ofReal_pow, mul_assoc, ← Complex.ofReal_mul,
            Complex.re_ofReal_mul]
          dsimp only [coeff]; ring
        exact hterm.symm
      rw [hP_eq, hEq t ht0 ht_lt1.le g, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hg_bound t ht0 ht_lt1.le))
        (inv_nonneg.mpr h1t_pos.le)
    have hP_int : IntervalIntegrable P MeasureTheory.volume 0 ρ :=
      (continuous_finsetSum _ fun u _ ↦
        continuous_const.mul (continuous_pow _)).intervalIntegrable 0 ρ
    have hR_cont : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹ * lpNormUniform s H) (Set.Icc 0 ρ) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      refine ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_
      linarith [ht.2, hρ_lt1]
    have hint_mono := intervalIntegral.integral_mono_on hρ0 hP_int
      (hR_cont.intervalIntegrable_of_Icc hρ0) hP_le
    have hlog_eq : ∫ t in (0 : ℝ)..ρ, (1 - t)⁻¹ = Real.log (2 * (n : ℝ) + 2) := by
      change ∫ t in (0 : ℝ)..ρ, (fun x : ℝ ↦ x⁻¹) (1 - t) = Real.log (2 * (n : ℝ) + 2)
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹) 1, sub_zero,
        integral_inv_of_pos (by dsimp only [ρ]; positivity) (by norm_num)]
      dsimp only [ρ]
      rw [show 1 - (1 - 1 / (2 * (n : ℝ) + 2)) = 1 / (2 * (n : ℝ) + 2) by ring, one_div_one_div]
    rw [← hT_eq_int, intervalIntegral.integral_mul_const, hlog_eq] at hint_mono
    linarith

private lemma three_log_two_mul_add_two_le_six_log (n : ℕ) :
    3 * Real.log (2 * (n : ℝ) + 2) ≤ 6 * Real.log ((n : ℝ) + 2) := by
  have h2 : 2 * (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma three_log_two_mul_add_two_le_nine_log {n : ℕ} (hn : 2 ≤ n) :
    3 * Real.log (2 * (n : ℝ) + 2) ≤ 9 * Real.log (n : ℝ) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : 2 * (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Theorem `\ref{extended_robust_pisier}` (`main.tex:563-568`): Robust Pisier's inequality for
hypergrids with arbitrary orientation `G` of `hypergridGraph m` and any `s ≥ 1`. -/
theorem extended_robust_pisier {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {s : ℝ} (hs : 1 ≤ s) {f : Hypergrid m → ℂ}
    (hf0 : expectUniformC f = 0) {G : Digraph (Hypergrid m)}
    (hG : G.IsOrientationOf (hypergridGraph m)) :
    lpNormUniform s f ≤ 6 * Real.log ((Fintype.card ι : ℝ) + 2) *
      lpNormUniform s (fun p : Hypergrid m × Hypergrid m ↦ robustPisierKernel f G p.1 p.2) :=
  (pisier_integral_master hs hf0
    (fun p : Hypergrid m × Hypergrid m ↦ robustPisierKernel f G p.1 p.2)
    (fun _ ht0 ht1 g ↦ expectUniformC_edge_pairing ht0 ht1 f g hG)).trans
    (mul_le_mul_of_nonneg_right (three_log_two_mul_add_two_le_six_log _)
      (lpNormUniform_nonneg s _))

/-- Theorem `\ref{extended_robust_pisier}` (`main.tex:563-568`) with `O(log n)` factor when
`2 ≤ Fintype.card ι`. -/
theorem extended_robust_pisier_of_two_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (hn : 2 ≤ Fintype.card ι) {s : ℝ} (hs : 1 ≤ s) {f : Hypergrid m → ℂ}
    (hf0 : expectUniformC f = 0) {G : Digraph (Hypergrid m)}
    (hG : G.IsOrientationOf (hypergridGraph m)) :
    lpNormUniform s f ≤ 9 * Real.log (Fintype.card ι : ℝ) *
      lpNormUniform s (fun p : Hypergrid m × Hypergrid m ↦ robustPisierKernel f G p.1 p.2) :=
  (pisier_integral_master hs hf0
    (fun p : Hypergrid m × Hypergrid m ↦ robustPisierKernel f G p.1 p.2)
    (fun _ ht0 ht1 g ↦ expectUniformC_edge_pairing ht0 ht1 f g hG)).trans
    (mul_le_mul_of_nonneg_right (three_log_two_mul_add_two_le_nine_log hn)
      (lpNormUniform_nonneg s _))

/-- Theorem `\ref{extended_pisier}` (`main.tex:165-170`): Pisier's inequality for hypergrids for
any `s ≥ 1`. -/
theorem extended_pisier {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {s : ℝ} (hs : 1 ≤ s) {f : Hypergrid m → ℂ}
    (hf0 : expectUniformC f = 0) :
    lpNormUniform s f ≤ 6 * Real.log ((Fintype.card ι : ℝ) + 2) *
      lpNormUniform s (fun p : Hypergrid m × Hypergrid m ↦ pisierGradTerm 0 f p.1 p.2) :=
  (pisier_integral_master hs hf0
    (fun p : Hypergrid m × Hypergrid m ↦ pisierGradTerm 0 f p.1 p.2) (fun _ _ _ _ ↦ rfl)).trans
    (mul_le_mul_of_nonneg_right (three_log_two_mul_add_two_le_six_log _)
      (lpNormUniform_nonneg s _))

/-- Theorem `\ref{extended_pisier}` (`main.tex:165-170`) with `O(log n)` factor when
`2 ≤ Fintype.card ι`. -/
theorem extended_pisier_of_two_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (hn : 2 ≤ Fintype.card ι) {s : ℝ} (hs : 1 ≤ s) {f : Hypergrid m → ℂ}
    (hf0 : expectUniformC f = 0) :
    lpNormUniform s f ≤ 9 * Real.log (Fintype.card ι : ℝ) *
      lpNormUniform s (fun p : Hypergrid m × Hypergrid m ↦ pisierGradTerm 0 f p.1 p.2) :=
  (pisier_integral_master hs hf0
    (fun p : Hypergrid m × Hypergrid m ↦ pisierGradTerm 0 f p.1 p.2) (fun _ _ _ _ ↦ rfl)).trans
    (mul_le_mul_of_nonneg_right (three_log_two_mul_add_two_le_nine_log hn)
      (lpNormUniform_nonneg s _))

lemma stdAddChar_zmodTwo_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hsum := sum_stdAddChar_mul (1 : ZMod 2)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [ite_eq_right h10] at hsum
  have hpair : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h2 : ∑ a : ZMod 2, ZMod.stdAddChar ((1 : ZMod 2) * a) =
      ZMod.stdAddChar ((1 : ZMod 2) * 0) + ZMod.stdAddChar ((1 : ZMod 2) * 1) := by
    rw [hpair, Finset.sum_pair (by decide)]
  rw [h2] at hsum
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

lemma stdAddChar_zmodTwo_eq_zmodTwoSign (x y : ZMod 2) :
    ZMod.stdAddChar (-1 * y) * ZMod.stdAddChar (1 * x) =
      ((zmodTwoSign y * zmodTwoSign x : ℝ) : ℂ) := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_mul, one_mul]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;>
    simp [stdAddChar_zmodTwo_one, zmodTwoSign_zero, zmodTwoSign_one]

/-- On the Boolean hypercube `m _ = 2`, `pisierGradTerm 0` simplifies to
$\sum_i y_i x_i L_i f(x)$ in `zmodTwoSign` coordinates (`main.tex:279`). -/
lemma boolPisierGradTerm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Hypergrid (fun _ : ι ↦ 2) → ℝ) (x y : Hypergrid (fun _ : ι ↦ 2)) :
    pisierGradTerm 0 (fun z ↦ (f z : ℂ)) x y =
      ∑ i : ι, ((zmodTwoSign (y i) * zmodTwoSign (x i) * coordLaplacianReal i f x : ℝ) : ℂ) := by
  rw [pisierGradTerm_def, degreeOp_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (univ.filter (fun a : ZMod 2 ↦ a ≠ 0)) = {1} := by decide
  rw [hfilt, Finset.sum_singleton, stdAddChar_zmodTwo_eq_zmodTwoSign,
    ← ofReal_coordLaplacianReal, ← Complex.ofReal_mul]

/-- On the Boolean hypercube `m _ = 2`, `robustPisierKernel` simplifies via `1 - (-1)^{1 \cdot 1}
= 2` and `coordLaplacianDir i (x_i + 1) f x = coordLaplacianReal i f x` to the oriented hypercube
gradient sum. -/
lemma boolPisierKernel_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Hypergrid (fun _ : ι ↦ 2) → ℝ) (G : Digraph (Hypergrid (fun _ : ι ↦ 2)))
    [DecidableRel G.Adj] (x y : Hypergrid (fun _ : ι ↦ 2)) :
    robustPisierKernel (fun z ↦ (f z : ℂ)) G x y =
      ∑ i : ι, if G.Adj x (coordUpdate x i (x i + 1)) then
        ((2 * zmodTwoSign (y i) * zmodTwoSign (x i) * coordLaplacianReal i f x : ℝ) : ℂ)
      else 0 := by
  rw [robustPisierKernel_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfa : (univ.filter (fun a : ZMod 2 ↦ a ≠ 0)) = {1} := by decide
  rw [hfa, Finset.sum_singleton, Finset.sum_filter]
  have hpair : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h2 : ∑ a : ZMod 2,
      (if a ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + a)) then
        (1 - ZMod.stdAddChar ((1 : ZMod 2) * a)) * ZMod.stdAddChar (-1 * y i) *
          ZMod.stdAddChar (1 * x i) * coordLaplacianDir i (x i + a) (fun z ↦ (f z : ℂ)) x
      else 0) =
      (if (0 : ZMod 2) ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + 0)) then
        (1 - ZMod.stdAddChar ((1 : ZMod 2) * 0)) * ZMod.stdAddChar (-1 * y i) *
          ZMod.stdAddChar (1 * x i) * coordLaplacianDir i (x i + 0) (fun z ↦ (f z : ℂ)) x
      else 0) +
      (if (1 : ZMod 2) ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + 1)) then
        (1 - ZMod.stdAddChar ((1 : ZMod 2) * 1)) * ZMod.stdAddChar (-1 * y i) *
          ZMod.stdAddChar (1 * x i) * coordLaplacianDir i (x i + 1) (fun z ↦ (f z : ℂ)) x
      else 0) := by
    rw [hpair, Finset.sum_pair (by decide)]
  have hlap : coordLaplacianDir i (x i + 1) (fun z ↦ (f z : ℂ)) x =
      ((coordLaplacianReal i f x : ℝ) : ℂ) := by
    rw [← ofReal_coordLaplacianDirReal, coordLaplacianDirReal_def, coordLaplacianReal_def]
    congr 1
    have hsum_z2 : ∑ a : ZMod 2, f (coordUpdate x i a) =
        f x + f (coordUpdate x i (x i + 1)) := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rw [hpair, Finset.sum_pair (by decide)]
      rcases hz2 (x i) with hxi | hxi
      · rw [← hxi, coordUpdate_eq_self, hxi, zero_add]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [hxi, h11]
        conv_lhs => rw [add_comm, ← hxi, coordUpdate_eq_self]
    rw [hsum_z2]; norm_num; ring
  have h0 : ((0 : ZMod 2) ≠ 0) = False := by decide
  have h1 : ((1 : ZMod 2) ≠ 0) = True := by decide
  rw [h2]
  simp only [h0, false_and, ↓reduceIte, h1, true_and, zero_add, mul_one,
    stdAddChar_zmodTwo_one, hlap]
  split_ifs
  · rw [mul_assoc _ (ZMod.stdAddChar (-1 * y i)), stdAddChar_zmodTwo_eq_zmodTwoSign]
    push_cast; ring
  · rfl

/-- Theorem `\ref{theo:original}` (`main.tex:276-280`): original $L^1$ Pisier's inequality on the
Boolean hypercube $\{\pm 1\}^\iota$. -/
theorem pisier_original {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Hypergrid (fun _ : ι ↦ 2) → ℝ)
    (hf0 : expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) f = 0) :
    expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) (fun x ↦ |f x|) ≤
      6 * Real.log ((Fintype.card ι : ℝ) + 2) *
        expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2) × Hypergrid (fun _ : ι ↦ 2)))
          (fun p ↦ |∑ i : ι, zmodTwoSign (p.2 i) * zmodTwoSign (p.1 i) *
            coordLaplacianReal i f p.1|) := by
  have hfC : expectUniformC (fun z ↦ (f z : ℂ)) = 0 := by
    rw [expectUniformC_ofReal, hf0, Complex.ofReal_zero]
  have h := extended_pisier (s := 1) le_rfl hfC
  simp only [lpNormUniform_one, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  congr 2
  simp_rw [boolPisierGradTerm_eq, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]

/-- Theorem `\ref{theo:original}` (`main.tex:276-280`) with `O(log n)` factor when
`2 ≤ Fintype.card ι`. -/
theorem pisier_original_of_two_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) (f : Hypergrid (fun _ : ι ↦ 2) → ℝ)
    (hf0 : expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) f = 0) :
    expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) (fun x ↦ |f x|) ≤
      9 * Real.log (Fintype.card ι : ℝ) *
        expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2) × Hypergrid (fun _ : ι ↦ 2)))
          (fun p ↦ |∑ i : ι, zmodTwoSign (p.2 i) * zmodTwoSign (p.1 i) *
            coordLaplacianReal i f p.1|) := by
  have hfC : expectUniformC (fun z ↦ (f z : ℂ)) = 0 := by
    rw [expectUniformC_ofReal, hf0, Complex.ofReal_zero]
  have h := extended_pisier_of_two_le hn (s := 1) le_rfl hfC
  simp only [lpNormUniform_one, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  congr 2
  simp_rw [boolPisierGradTerm_eq, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]

end RobustPisier

end Papers.arxiv_2302_09013
