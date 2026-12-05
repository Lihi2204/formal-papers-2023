module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.TrigonometricIdentity
public import Papers.arxiv_2303_07350.TrigonometricInternalSum
public import Papers.arxiv_2303_07350.KernelIdentity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 3 Comment 1: Trigonometric Kernel Function Scaling Limit (`L → +∞`)

Formalization of the Section 3 Comment 1 trigonometric scaling limit (`main.tex:498-500`) in
N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin, *Hypergeometric identities related to
Ruijsenaars systems* (`arXiv:2303.07350`): substituting `u_i = exp (2 i β x_i)`,
`v_a = exp (2 i β y_a)`, `t = exp (2 i β α)`, and `q = exp L` (`sq = exp (L / 2)`) into
`\label{p4}` and sending `L → +∞` yields a triangular expansion in the trigonometric
Kajihara–Noumi kernel differences, recovering `\label{I1}` for `s z = sin (β z)` by strong
induction on `K`.

## Main declarations

- `Papers.arxiv_2303_07350.tendsto_symSumU_trigKernelLimit`,
  `Papers.arxiv_2303_07350.tendsto_symSumV_trigKernelLimit`,
  `Papers.arxiv_2303_07350.tendsto_symDiff_trigKernelLimit`: `L → +∞` convergence of `symSumU`,
  `symSumV`, and `symSumU - symSumV`.
- `Papers.arxiv_2303_07350.trigKernelDiff_eq_zero_of_symHypergeometric`: inductive derivation of
  the trigonometric Kajihara–Noumi kernel function identity `\label{I1}` (`s z = sin (β z)`) from
  `symHypergeometricIdentity`.
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

section Helpers

private theorem tendsto_finset_prod_tk {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_finset_sum_tk {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem exp_I_sub_inv (w : ℂ) :
    Complex.exp (Complex.I * w) - (Complex.exp (Complex.I * w))⁻¹ =
      2 * Complex.I * Complex.sin w := by
  have h1 : Complex.exp (Complex.I * w) = Complex.cos w + Complex.sin w * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have h2 : (Complex.exp (Complex.I * w))⁻¹ = Complex.cos w - Complex.sin w * Complex.I := by
    rw [← Complex.exp_neg, show -(Complex.I * w) = (-w) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h2, h1]; ring

private theorem exp_two_I_ne_one_of_sin_ne_zero {w : ℂ} (hw : Complex.sin w ≠ 0) :
    (Complex.exp (Complex.I * w)) ^ 2 ≠ 1 := by
  intro heq
  have h0 : Complex.exp (Complex.I * w) - (Complex.exp (Complex.I * w))⁻¹ = 0 := by
    field_simp [Complex.exp_ne_zero _]
    linear_combination heq
  rw [exp_I_sub_inv] at h0
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact hw ((mul_eq_zero.mp h0).resolve_left h2I)

end Helpers

/-! ### `L → +∞` limit of `\label{p4}` and recovery of the trigonometric kernel identity -/

section TrigLimit

private theorem tendsto_exp_neg_half :
    Tendsto (fun L : ℝ ↦ (Complex.exp ((L : ℂ) / 2))⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun L : ℝ ↦ ‖(Complex.exp ((L : ℂ) / 2))⁻¹‖) = fun L : ℝ ↦ Real.exp (-L / 2) := by
    ext L
    rw [norm_inv, show ((L : ℂ) / 2) = (((L / 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_exp_ofReal, ← Real.exp_neg, neg_div]
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by norm_num : (0 : ℝ) < 2))

private theorem tendsto_symFactor_zpow (s : ℤ) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (_hz1 : s = 0 → z ^ 2 ≠ 1) :
    Tendsto (fun L : ℝ ↦
        ((Complex.exp ((L : ℂ) / 2)) ^ s * w - ((Complex.exp ((L : ℂ) / 2)) ^ s * w)⁻¹) /
          ((Complex.exp ((L : ℂ) / 2)) ^ s * z - ((Complex.exp ((L : ℂ) / 2)) ^ s * z)⁻¹))
      atTop
      (𝓝 (if 0 < s then w / z else if s < 0 then z / w else (w - w⁻¹) / (z - z⁻¹))) := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · simp only [hpos, ↓reduceIte]
    obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ s = (k : ℤ) :=
      ⟨s.natAbs, Int.natAbs_pos.mpr hpos.ne', by omega⟩
    have hinv0 : Tendsto (fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k))
        atTop (𝓝 0) := by
      simpa [zero_pow (by omega : 2 * k ≠ 0)] using tendsto_exp_neg_half.pow (2 * k)
    have hlim : Tendsto (fun L : ℝ ↦
        (w - ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * w⁻¹) /
          (z - ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * z⁻¹)) atTop (𝓝 (w / z)) := by
      have hnum : Tendsto (fun L : ℝ ↦ w - ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * w⁻¹)
          atTop (𝓝 w) := by
        simpa using tendsto_const_nhds.sub (hinv0.mul_const w⁻¹)
      have hden : Tendsto (fun L : ℝ ↦ z - ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * z⁻¹)
          atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.sub (hinv0.mul_const z⁻¹)
      simpa [Pi.div_def] using hnum.div hden hz
    refine hlim.congr' (Filter.Eventually.of_forall fun L ↦ ?_)
    have hq0 : Complex.exp ((L : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    simp only [zpow_natCast, inv_pow, pow_mul]
    field_simp [hq0, pow_ne_zero k hq0, hw, hz]; ring
  · simp only [lt_irrefl, ↓reduceIte, zpow_zero, one_mul]
    exact tendsto_const_nhds
  · have hnpos : ¬ (0 : ℤ) < s := not_lt_of_gt hneg
    simp only [hnpos, hneg, ↓reduceIte]
    obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ s = -(k : ℤ) :=
      ⟨s.natAbs, Int.natAbs_pos.mpr hneg.ne, by omega⟩
    have hinv0 : Tendsto (fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k))
        atTop (𝓝 0) := by
      simpa [zero_pow (by omega : 2 * k ≠ 0)] using tendsto_exp_neg_half.pow (2 * k)
    have hlim : Tendsto (fun L : ℝ ↦
        (((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * w - w⁻¹) /
          (((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * z - z⁻¹)) atTop (𝓝 (z / w)) := by
      have hnum : Tendsto (fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * w - w⁻¹)
          atTop (𝓝 (-w⁻¹)) := by
        simpa using (hinv0.mul_const w).sub tendsto_const_nhds
      have hden : Tendsto (fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) * z - z⁻¹)
          atTop (𝓝 (-z⁻¹)) := by
        simpa using (hinv0.mul_const z).sub tendsto_const_nhds
      have hd := hnum.div hden (neg_ne_zero.mpr (inv_ne_zero hz))
      have hval : (-w⁻¹) / (-z⁻¹) = z / w := by field_simp [hw, hz]
      simpa [Pi.div_def, hval] using hd
    refine hlim.congr' (Filter.Eventually.of_forall fun L ↦ ?_)
    have hq0 : Complex.exp ((L : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    simp only [zpow_neg, zpow_natCast, inv_pow, pow_mul]
    field_simp [hq0, pow_ne_zero k hq0, hw, hz]; ring

private theorem tendsto_symQPoch_shifted_div {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (m s : ℕ) (hz1 : s < m → z ^ 2 ≠ 1) :
    Tendsto (fun L : ℝ ↦
        symQPochhammerNat ((Complex.exp ((L : ℂ) / 2)) ^ (-(s : ℤ)) * w)
          (Complex.exp ((L : ℂ) / 2)) m /
          symQPochhammerNat ((Complex.exp ((L : ℂ) / 2)) ^ (-(s : ℤ)) * z)
            (Complex.exp ((L : ℂ) / 2)) m)
      atTop
      (𝓝 (if m ≤ s then (z / w) ^ m
          else (w / z) ^ ((m : ℤ) - 1 - 2 * (s : ℤ)) * ((w - w⁻¹) / (z - z⁻¹)))) := by
  have heq_fn : ∀ L : ℝ,
      symQPochhammerNat ((Complex.exp ((L : ℂ) / 2)) ^ (-(s : ℤ)) * w)
        (Complex.exp ((L : ℂ) / 2)) m /
        symQPochhammerNat ((Complex.exp ((L : ℂ) / 2)) ^ (-(s : ℤ)) * z)
          (Complex.exp ((L : ℂ) / 2)) m =
      ∏ r ∈ Finset.range m,
        (((Complex.exp ((L : ℂ) / 2)) ^ ((r : ℤ) - (s : ℤ)) * w -
          ((Complex.exp ((L : ℂ) / 2)) ^ ((r : ℤ) - (s : ℤ)) * w)⁻¹) /
          ((Complex.exp ((L : ℂ) / 2)) ^ ((r : ℤ) - (s : ℤ)) * z -
            ((Complex.exp ((L : ℂ) / 2)) ^ ((r : ℤ) - (s : ℤ)) * z)⁻¹)) := fun L ↦ by
    rw [symQPochhammerNat_def, symQPochhammerNat_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hq0 : Complex.exp ((L : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
    have hexp : ∀ c : ℂ, (Complex.exp ((L : ℂ) / 2)) ^ r *
        ((Complex.exp ((L : ℂ) / 2)) ^ (-(s : ℤ)) * c) =
        (Complex.exp ((L : ℂ) / 2)) ^ ((r : ℤ) - (s : ℤ)) * c := fun c ↦ by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hq0, sub_eq_add_neg]
    rw [hexp w, hexp z]
  simp_rw [heq_fn]
  have hlim_prod := tendsto_finset_prod_tk (Finset.range m) fun r hr ↦
    tendsto_symFactor_zpow ((r : ℤ) - (s : ℤ)) hw hz fun _ ↦
      hz1 (by have := Finset.mem_range.mp hr; omega)
  have hval_eq : (∏ r ∈ Finset.range m,
        (if 0 < (r : ℤ) - (s : ℤ) then w / z
         else if (r : ℤ) - (s : ℤ) < 0 then z / w else (w - w⁻¹) / (z - z⁻¹))) =
      if m ≤ s then (z / w) ^ m
      else (w / z) ^ ((m : ℤ) - 1 - 2 * (s : ℤ)) * ((w - w⁻¹) / (z - z⁻¹)) := by
    by_cases hms : m ≤ s
    · simp only [hms, ↓reduceIte]
      rw [show (z / w) ^ m = ∏ _r ∈ Finset.range m, (z / w) by
        rw [Finset.prod_const, Finset.card_range]]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrlt : (r : ℤ) - (s : ℤ) < 0 := by have := Finset.mem_range.mp hr; omega
      have hnpos : ¬ (0 : ℤ) < (r : ℤ) - (s : ℤ) := not_lt_of_gt hrlt
      simp only [hnpos, hrlt, ↓reduceIte]
    · simp only [hms, ↓reduceIte]
      have hsm : s < m := by omega
      have hrange_part : Finset.range m =
          Finset.range s ∪ ({s} ∪ Finset.Ioo s m) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
        omega
      have hd1 : Disjoint (Finset.range s) ({s} ∪ Finset.Ioo s m) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
          at h1 h2
        omega
      have hd2 : Disjoint ({s} : Finset ℕ) (Finset.Ioo s m) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_Ioo]; omega
      rw [hrange_part, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
      have hp_lt : (∏ r ∈ Finset.range s,
            (if 0 < (r : ℤ) - (s : ℤ) then w / z
             else if (r : ℤ) - (s : ℤ) < 0 then z / w else (w - w⁻¹) / (z - z⁻¹))) =
          (w / z) ^ (-(s : ℤ)) := by
        have hcongr : (∏ r ∈ Finset.range s,
              (if 0 < (r : ℤ) - (s : ℤ) then w / z
               else if (r : ℤ) - (s : ℤ) < 0 then z / w else (w - w⁻¹) / (z - z⁻¹))) =
            ∏ _r ∈ Finset.range s, (z / w) :=
          Finset.prod_congr rfl fun r hr ↦ by
            have h1 : (r : ℤ) - (s : ℤ) < 0 := by have := Finset.mem_range.mp hr; omega
            have h2 : ¬ (0 : ℤ) < (r : ℤ) - (s : ℤ) := not_lt_of_gt h1
            simp only [h2, h1, ↓reduceIte]
        rw [hcongr, Finset.prod_const, Finset.card_range, zpow_neg, zpow_natCast, ← inv_pow,
          inv_div]
      have hp_gt : (∏ r ∈ Finset.Ioo s m,
            (if 0 < (r : ℤ) - (s : ℤ) then w / z
             else if (r : ℤ) - (s : ℤ) < 0 then z / w else (w - w⁻¹) / (z - z⁻¹))) =
          (w / z) ^ ((m - 1 - s : ℕ) : ℤ) := by
        have hcongr : (∏ r ∈ Finset.Ioo s m,
              (if 0 < (r : ℤ) - (s : ℤ) then w / z
               else if (r : ℤ) - (s : ℤ) < 0 then z / w else (w - w⁻¹) / (z - z⁻¹))) =
            ∏ _r ∈ Finset.Ioo s m, (w / z) :=
          Finset.prod_congr rfl fun r hr ↦ by
            have h1 : 0 < (r : ℤ) - (s : ℤ) := by have := (Finset.mem_Ioo.mp hr).1; omega
            simp only [h1, ↓reduceIte]
        rw [hcongr, Finset.prod_const, Nat.card_Ioo, zpow_natCast]
        congr 1; omega
      have hp_eq : (if 0 < (s : ℤ) - (s : ℤ) then w / z
            else if (s : ℤ) - (s : ℤ) < 0 then z / w else (w - w⁻¹) / (z - z⁻¹)) =
          (w - w⁻¹) / (z - z⁻¹) := by simp
      rw [hp_lt, hp_gt, hp_eq]
      have hwz0 : w / z ≠ 0 := div_ne_zero hw hz
      calc (w / z) ^ (-(s : ℤ)) * (((w - w⁻¹) / (z - z⁻¹)) * (w / z) ^ ((m - 1 - s : ℕ) : ℤ))
          = ((w / z) ^ (-(s : ℤ)) * (w / z) ^ ((m - 1 - s : ℕ) : ℤ)) *
              ((w - w⁻¹) / (z - z⁻¹)) := by ring
        _ = (w / z) ^ ((m : ℤ) - 1 - 2 * (s : ℤ)) * ((w - w⁻¹) / (z - z⁻¹)) := by
            rw [← zpow_add₀ hwz0]; congr 2; omega
  rwa [hval_eq] at hlim_prod

private theorem tendsto_symSumU_general_limit {n : ℕ} {st : ℂ} (hst : st ≠ 0) {K : ℕ}
    (hK : 1 ≤ K) {su sv : Fin n → ℂ} (hsu0 : ∀ i, su i ≠ 0) (hsv0 : ∀ a, sv a ≠ 0)
    (hsuu : ∀ i j, i ≠ j → (su i) ^ 2 ≠ (su j) ^ 2)
    (hsuv : ∀ j a, (su j) ^ 2 ≠ (sv a) ^ 2) :
    Tendsto (fun L : ℝ ↦ symSumU (Complex.exp ((L : ℂ) / 2)) st K su sv) atTop
      (𝓝 (∑ r ∈ Finset.Icc 1 K, trigScaledWeight st K r *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I,
            ((∏ j ∈ Finset.univ \ I,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹)))) := by
  have hdiv_sq_ne : ∀ {a b : ℂ}, b ≠ 0 → a ^ 2 ≠ b ^ 2 → (a / b) ^ 2 ≠ 1 :=
    fun {a b} hb hab heq ↦ hab (by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      rw [div_pow, div_eq_one_iff_eq hb2] at heq; exact heq)
  have hsum_supp : ∀ k : Fin n → ℕ, ∑ i ∈ compSupport k, k i = ∑ i : Fin n, k i := fun k ↦
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [mem_compSupport, not_not] at hi; exact hi
  have hzpow_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℤ),
      st ^ (∑ x ∈ s, f x) = ∏ x ∈ s, st ^ f x := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ hst, ih]
  have hterm_lim : ∀ k ∈ weakCompositions n K,
      Tendsto (fun L : ℝ ↦ symTermU (Complex.exp ((L : ℂ) / 2)) st su sv k) atTop
        (𝓝 (st ^ ((K : ℤ) + ((compSupport k).card : ℤ) *
              ((K : ℤ) - ((compSupport k).card : ℤ)) +
              ((compSupport k).card : ℤ) * (((compSupport k).card : ℤ) - 1)) *
          (∏ i ∈ compSupport k,
            ((∏ j ∈ Finset.univ \ compSupport k,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹))) *
          (∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).erase i,
            if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
            else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
              (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))))) := by
    intro k hk
    have hk_sum : ∑ i : Fin n, k i = K := mem_weakCompositions.mp hk
    simp_rw [symTermU_eq_prod]
    have hp1 : Tendsto (fun L : ℝ ↦ ∏ i : Fin n,
        symQPochhammerNat (Complex.exp ((L : ℂ) / 2) * st) (Complex.exp ((L : ℂ) / 2)) (k i) /
          symQPochhammerNat (Complex.exp ((L : ℂ) / 2)) (Complex.exp ((L : ℂ) / 2)) (k i))
        atTop (𝓝 (st ^ (K : ℤ))) := by
      have hk_pow : st ^ (K : ℤ) = ∏ i : Fin n, st ^ (k i) := by
        rw [← hk_sum, Nat.cast_sum, hzpow_sum]
        exact Finset.prod_congr rfl fun i _ ↦ zpow_natCast st (k i)
      rw [hk_pow]
      refine tendsto_finset_prod_tk Finset.univ fun i _ ↦ ?_
      rw [show st ^ (k i) = ∏ _r ∈ Finset.range (k i), st by simp]
      simp_rw [symQPochhammerNat_def, ← Finset.prod_div_distrib]
      refine tendsto_finset_prod_tk (Finset.range (k i)) fun r _ ↦ ?_
      have heq_f : ∀ L : ℝ,
          ((Complex.exp ((L : ℂ) / 2)) ^ r * (Complex.exp ((L : ℂ) / 2) * st) -
            ((Complex.exp ((L : ℂ) / 2)) ^ r * (Complex.exp ((L : ℂ) / 2) * st))⁻¹) /
          ((Complex.exp ((L : ℂ) / 2)) ^ r * Complex.exp ((L : ℂ) / 2) -
            ((Complex.exp ((L : ℂ) / 2)) ^ r * Complex.exp ((L : ℂ) / 2))⁻¹) =
          ((Complex.exp ((L : ℂ) / 2)) ^ ((r + 1 : ℕ) : ℤ) * st -
            ((Complex.exp ((L : ℂ) / 2)) ^ ((r + 1 : ℕ) : ℤ) * st)⁻¹) /
          ((Complex.exp ((L : ℂ) / 2)) ^ ((r + 1 : ℕ) : ℤ) * 1 -
            ((Complex.exp ((L : ℂ) / 2)) ^ ((r + 1 : ℕ) : ℤ) * 1)⁻¹) := fun L ↦ by
        simp only [zpow_natCast, pow_succ, mul_one, mul_assoc]
      simp_rw [heq_f]
      have hpos : 0 < ((r + 1 : ℕ) : ℤ) := by omega
      simpa [hpos, div_one] using
        tendsto_symFactor_zpow ((r + 1 : ℕ) : ℤ) hst one_ne_zero (fun h0 ↦ by omega)
    have hp2 : Tendsto (fun L : ℝ ↦ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        symQPochhammerNat
          (st⁻¹ * (Complex.exp ((L : ℂ) / 2)) ^ (-(k j : ℤ)) * (su i / su j))
          (Complex.exp ((L : ℂ) / 2)) (k i) /
          symQPochhammerNat ((Complex.exp ((L : ℂ) / 2)) ^ (-(k j : ℤ)) * (su i / su j))
            (Complex.exp ((L : ℂ) / 2)) (k i))
        atTop
        (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          if k i ≤ k j then st ^ (k i)
          else (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) *
            ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
              (su i / su j - (su i / su j)⁻¹)))) := by
      refine tendsto_finset_prod_tk Finset.univ fun i _ ↦
        tendsto_finset_prod_tk (Finset.univ.erase i) fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hrew : ∀ L : ℝ,
          st⁻¹ * (Complex.exp ((L : ℂ) / 2)) ^ (-(k j : ℤ)) * (su i / su j) =
          (Complex.exp ((L : ℂ) / 2)) ^ (-(k j : ℤ)) * (st⁻¹ * (su i / su j)) :=
        fun _ ↦ by ring
      simp_rw [hrew]
      have hz0 : su i / su j ≠ 0 := div_ne_zero (hsu0 i) (hsu0 j)
      have hw0 : st⁻¹ * (su i / su j) ≠ 0 := mul_ne_zero (inv_ne_zero hst) hz0
      have hlim := tendsto_symQPoch_shifted_div hw0 hz0 (k i) (k j)
        (fun _ ↦ hdiv_sq_ne (hsu0 j) (hsuu i j hij))
      have hzdiv : (su i / su j) / (st⁻¹ * (su i / su j)) = st := by
        have h1 := hsu0 i; have h2 := hsu0 j; field_simp
      have hwdiv : (st⁻¹ * (su i / su j)) / (su i / su j) = st⁻¹ := mul_div_cancel_right₀ st⁻¹ hz0
      rwa [hzdiv, hwdiv] at hlim
    have hp3 : Tendsto (fun L : ℝ ↦ ∏ a : Fin n, ∏ j : Fin n,
        symQPochhammerNat (st * (su j / sv a)) (Complex.exp ((L : ℂ) / 2)) (k j) /
          symQPochhammerNat (su j / sv a) (Complex.exp ((L : ℂ) / 2)) (k j))
        atTop
        (𝓝 (∏ a : Fin n, ∏ j : Fin n,
          if k j ≤ 0 then ((su j / sv a) / (st * (su j / sv a))) ^ (k j)
          else st ^ ((k j : ℤ) - 1 - 2 * (0 : ℤ)) *
            ((st * (su j / sv a) - (st * (su j / sv a))⁻¹) /
              (su j / sv a - (su j / sv a)⁻¹)))) := by
      refine tendsto_finset_prod_tk Finset.univ fun a _ ↦
        tendsto_finset_prod_tk Finset.univ fun j _ ↦ ?_
      have hz0 : su j / sv a ≠ 0 := div_ne_zero (hsu0 j) (hsv0 a)
      have hw0 : st * (su j / sv a) ≠ 0 := mul_ne_zero hst hz0
      have hlim := tendsto_symQPoch_shifted_div hw0 hz0 (k j) 0
        (fun _ ↦ hdiv_sq_ne (hsv0 a) (hsuv j a))
      have hwdiv : (st * (su j / sv a)) / (su j / sv a) = st := mul_div_cancel_right₀ st hz0
      simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, hwdiv] using hlim
    have hprod_lim := (hp1.mul hp2).mul hp3
    let I := compSupport k
    have hsum_sub_one : ∑ i ∈ I, ((k i : ℤ) - 1) = (K : ℤ) - (I.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, ← Nat.cast_sum,
        (hsum_supp k).trans hk_sum]
    have hp3_val : (∏ a : Fin n, ∏ j : Fin n,
          if k j ≤ 0 then ((su j / sv a) / (st * (su j / sv a))) ^ (k j)
          else st ^ ((k j : ℤ) - 1 - 2 * (0 : ℤ)) *
            ((st * (su j / sv a) - (st * (su j / sv a))⁻¹) /
              (su j / sv a - (su j / sv a)⁻¹))) =
        st ^ ((n : ℤ) * ((K : ℤ) - (I.card : ℤ))) *
          ∏ i ∈ I, ∏ a : Fin n,
            (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
              (su i / sv a - (su i / sv a)⁻¹) := by
      rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
      have hsub : (∏ j : Fin n, ∏ a : Fin n,
            if k j ≤ 0 then ((su j / sv a) / (st * (su j / sv a))) ^ (k j)
            else st ^ ((k j : ℤ) - 1 - 2 * (0 : ℤ)) *
              ((st * (su j / sv a) - (st * (su j / sv a))⁻¹) /
                (su j / sv a - (su j / sv a)⁻¹))) =
          ∏ i ∈ I, ∏ a : Fin n,
            (st ^ ((k i : ℤ) - 1) *
              ((st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                (su i / sv a - (su i / sv a)⁻¹))) := by
        rw [← Finset.prod_subset (Finset.subset_univ I)]
        · refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun a _ ↦ ?_
          have hip : ¬ k i ≤ 0 := by have := mem_compSupport.mp hi; omega
          simp [hip]
        · intro i _ hi
          have hi0 : k i = 0 := by simpa [I, mem_compSupport] using hi
          simp [hi0]
      rw [hsub]
      have hpull : ∀ i ∈ I, (∏ a : Fin n,
            (st ^ ((k i : ℤ) - 1) *
              ((st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                (su i / sv a - (su i / sv a)⁻¹)))) =
          st ^ ((n : ℤ) * ((k i : ℤ) - 1)) *
            ∏ a : Fin n,
              (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                (su i / sv a - (su i / sv a)⁻¹) := fun i _ ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← zpow_natCast,
          ← zpow_mul, mul_comm ((k i : ℤ) - 1)]
      rw [Finset.prod_congr rfl hpull, Finset.prod_mul_distrib, ← hzpow_sum,
        ← Finset.mul_sum, hsum_sub_one]
    have hp2_val : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          if k i ≤ k j then st ^ (k i)
          else (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) *
            ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
              (su i / su j - (su i / su j)⁻¹))) =
        st ^ (-(((n : ℤ) - (I.card : ℤ)) * ((K : ℤ) - (I.card : ℤ)))) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
              (su i / su j - (su i / su j)⁻¹)) *
          (st ^ ((I.card : ℤ) * ((I.card : ℤ) - 1)) *
            ∏ i ∈ I, ∏ j ∈ I.erase i,
              if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))) := by
      have hsub : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            if k i ≤ k j then st ^ (k i)
            else (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) *
              ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹))) =
          ∏ i ∈ I, ∏ j ∈ Finset.univ.erase i,
            if k i ≤ k j then st ^ (k i)
            else (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) *
              ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) := by
        rw [← Finset.prod_subset (Finset.subset_univ I)]
        intro i _ hi
        have hi0 : k i = 0 := by simpa [I, mem_compSupport] using hi
        simp [hi0]
      rw [hsub]
      have hsplit_I : ∀ i ∈ I, Finset.univ.erase i = (Finset.univ \ I) ∪ I.erase i :=
        fun i hi ↦ by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_sdiff]
          exact ⟨fun hne ↦ if hj : j ∈ I then Or.inr ⟨hne, hj⟩ else Or.inl ⟨trivial, hj⟩,
            fun h ↦ h.elim (fun hj ↦ fun heq ↦ hj.2 (heq ▸ hi)) And.left⟩
      have hdisj_I : ∀ i : Fin n, Disjoint (Finset.univ \ I) (I.erase i) := fun i ↦ by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_of_mem_erase h2)
      have hcongr_I : (∏ i ∈ I, ∏ j ∈ Finset.univ.erase i,
            if k i ≤ k j then st ^ (k i)
            else (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) *
              ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹))) =
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (0 : ℤ)) *
              ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹))) *
          (∏ i ∈ I, ∏ j ∈ I.erase i,
            (st * (if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ k i := Nat.pos_of_ne_zero (mem_compSupport.mp hi)
        rw [hsplit_I i hi, Finset.prod_union (hdisj_I i)]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj0 : k j = 0 := by
            have hnI := (Finset.mem_sdiff.mp hj).2
            simpa [I, mem_compSupport] using hnI
          have hnle : ¬ k i ≤ 0 := by omega
          simp [hj0, hnle]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ k j := Nat.pos_of_ne_zero (mem_compSupport.mp (Finset.mem_of_mem_erase hj))
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          by_cases hle : k i ≤ k j
          · have hle' : k i - 1 ≤ k j - 1 := by omega
            simp only [hle, hle', ↓reduceIte]
            rw [← zpow_natCast st (k i),
              show (k i : ℤ) = 1 + ((k i - 1 : ℕ) : ℤ) by omega,
              zpow_add₀ hst, zpow_one]
          · have hnle' : ¬ k i - 1 ≤ k j - 1 := by omega
            simp only [hle, hnle', ↓reduceIte]
            have hexp : (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) =
                st * (st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) * st) := by
              calc (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ))
                  = st ^ (-((k i : ℤ) - 1 - 2 * (k j : ℤ))) := by rw [inv_zpow, ← zpow_neg]
                _ = st ^ (1 + (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) + 1) := by
                    congr 1; omega
                _ = st * (st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) * st) := by
                    rw [zpow_add₀ hst, zpow_add₀ hst, zpow_one]; ring
            have hrat : st * ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                  (su i / su j - (su i / su j)⁻¹)) =
                ((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2) := by
              have hsu_i : su i ≠ 0 := hsu0 i
              have hsu_j : su j ≠ 0 := hsu0 j
              have hdiff_ne : (su i) ^ 2 - (su j) ^ 2 ≠ 0 := sub_ne_zero.mpr (hsuu i j hij)
              have hden_ne : su i / su j - (su i / su j)⁻¹ ≠ 0 := by
                intro h0
                apply hdiff_ne
                have h1 : su i / su j = su j / su i := by
                  simpa [inv_div] using sub_eq_zero.mp h0
                rw [div_eq_div_iff hsu_j hsu_i] at h1
                linear_combination h1
              field_simp [hst, hsu_i, hsu_j, hdiff_ne, hden_ne]
            rw [hexp, mul_assoc, mul_assoc, hrat]
      rw [hcongr_I]
      have hsdiff_card : (Finset.univ \ I).card = n - I.card := by simp [Finset.card_sdiff]
      have hi_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
      have hext_prod : (∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
            (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (0 : ℤ)) *
              ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹))) =
          st ^ (-(((n : ℤ) - (I.card : ℤ)) * ((K : ℤ) - (I.card : ℤ)))) *
            ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹) := by
        have hp_i : ∀ i ∈ I, (∏ j ∈ Finset.univ \ I,
              (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (0 : ℤ)) *
                ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                  (su i / su j - (su i / su j)⁻¹))) =
            st ^ (-(((n : ℤ) - (I.card : ℤ)) * ((k i : ℤ) - 1))) *
              ∏ j ∈ Finset.univ \ I,
                (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                  (su i / su j - (su i / su j)⁻¹) := fun i _ ↦ by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hsdiff_card, inv_zpow, ← zpow_neg,
            ← zpow_natCast (st ^ _), ← zpow_mul]
          congr 2; push_cast [hi_le_n]; ring
        rw [Finset.prod_congr rfl hp_i, Finset.prod_mul_distrib, ← hzpow_sum]
        congr 2
        have hsum_neg : (∑ x ∈ I, -(((n : ℤ) - (I.card : ℤ)) * ((k x : ℤ) - 1))) =
            -(((n : ℤ) - (I.card : ℤ)) * ∑ x ∈ I, ((k x : ℤ) - 1)) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hsum_neg, hsum_sub_one]
      have hint_prod : (∏ i ∈ I, ∏ j ∈ I.erase i,
            (st * (if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))))) =
          st ^ ((I.card : ℤ) * ((I.card : ℤ) - 1)) *
            ∏ i ∈ I, ∏ j ∈ I.erase i,
              if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2)) := by
        have hp_i : ∀ i ∈ I, (∏ j ∈ I.erase i,
              (st * (if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
                else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                  (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))))) =
            st ^ ((I.card - 1 : ℕ) : ℤ) *
              ∏ j ∈ I.erase i,
                if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
                else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                  (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2)) :=
          fun i hi ↦ by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi,
              ← zpow_natCast st (I.card - 1)]
        rw [Finset.prod_congr rfl hp_i, Finset.prod_mul_distrib, Finset.prod_const,
          ← zpow_natCast (st ^ _), ← zpow_mul]
        rcases Nat.eq_zero_or_pos I.card with hI0 | hIpos
        · rw [Finset.card_eq_zero.mp hI0]; simp
        · congr 2; rw [Nat.cast_sub hIpos]; push_cast; ring
      rw [hext_prod, hint_prod]
    have hpow_comb : st ^ (K : ℤ) * st ^ (-(((n : ℤ) - (I.card : ℤ)) * ((K : ℤ) - (I.card : ℤ)))) *
          st ^ ((I.card : ℤ) * ((I.card : ℤ) - 1)) *
          st ^ ((n : ℤ) * ((K : ℤ) - (I.card : ℤ))) =
        st ^ ((K : ℤ) + (I.card : ℤ) * ((K : ℤ) - (I.card : ℤ)) +
          (I.card : ℤ) * ((I.card : ℤ) - 1)) := by
      rw [← zpow_add₀ hst, ← zpow_add₀ hst, ← zpow_add₀ hst]
      congr 1; ring
    have hcomb_val :
        st ^ (K : ℤ) *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            if k i ≤ k j then st ^ (k i)
            else (st⁻¹) ^ ((k i : ℤ) - 1 - 2 * (k j : ℤ)) *
              ((st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹))) *
          (∏ a : Fin n, ∏ j : Fin n,
            if k j ≤ 0 then ((su j / sv a) / (st * (su j / sv a))) ^ (k j)
            else st ^ ((k j : ℤ) - 1 - 2 * (0 : ℤ)) *
              ((st * (su j / sv a) - (st * (su j / sv a))⁻¹) /
                (su j / sv a - (su j / sv a)⁻¹))) =
        st ^ ((K : ℤ) + (I.card : ℤ) * ((K : ℤ) - (I.card : ℤ)) +
            (I.card : ℤ) * ((I.card : ℤ) - 1)) *
          (∏ i ∈ I,
            ((∏ j ∈ Finset.univ \ I,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹))) *
          (∏ i ∈ I, ∏ j ∈ I.erase i,
            if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
            else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
              (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))) := by
      rw [hp2_val, hp3_val, Finset.prod_mul_distrib, ← hpow_comb]
      ring
    rwa [hcomb_val] at hprod_lim
  simp_rw [symSumU_def]
  have hsum_lim := tendsto_finset_sum_tk (weakCompositions n K) hterm_lim
  have hsum_eq :
      (∑ k ∈ weakCompositions n K,
        st ^ ((K : ℤ) + ((compSupport k).card : ℤ) *
            ((K : ℤ) - ((compSupport k).card : ℤ)) +
            ((compSupport k).card : ℤ) * (((compSupport k).card : ℤ) - 1)) *
          (∏ i ∈ compSupport k,
            ((∏ j ∈ Finset.univ \ compSupport k,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹))) *
          (∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).erase i,
            if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
            else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
              (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2)))) =
      ∑ r ∈ Finset.Icc 1 K, trigScaledWeight st K r *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I,
            ((∏ j ∈ Finset.univ \ I,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹)) := by
    rw [sum_weakCompositions_by_support_of_pos n hK]
    have hIcc_ext :
        (∑ r ∈ Finset.Icc 1 (min n K), trigScaledWeight st K r *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ∏ i ∈ I,
              ((∏ j ∈ Finset.univ \ I,
                (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                  (su i / su j - (su i / su j)⁻¹)) *
                ∏ a : Fin n,
                  (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                    (su i / sv a - (su i / sv a)⁻¹))) =
        ∑ r ∈ Finset.Icc 1 K, trigScaledWeight st K r *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ∏ i ∈ I,
              ((∏ j ∈ Finset.univ \ I,
                (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                  (su i / su j - (su i / su j)⁻¹)) *
                ∏ a : Fin n,
                  (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                    (su i / sv a - (su i / sv a)⁻¹)) := by
      by_cases hnK : n ≤ K
      · rw [min_eq_left hnK]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnK) fun r hr hnot ↦ ?_
        rw [Finset.mem_Icc] at hr hnot
        have hnr : n < r := by omega
        rw [Finset.powersetCard_eq_empty.mpr (by simpa using hnr)]; simp
      · rw [min_eq_right (by omega)]
    rw [← hIcc_ext]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrK : r ≤ K := le_trans (Finset.mem_Icc.mp hr).2 (min_le_right n K)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    let e : Fin r ≃ I := (I.orderIsoOfFin hIcard).toEquiv
    have hinter_eq : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
          ∏ i ∈ I, ∏ j ∈ I.erase i,
            if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
            else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
              (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))) =
        trigInternalConst st r K := by
      have hbij : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
            ∏ i ∈ I, ∏ j ∈ I.erase i,
              if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2))) =
          trigInternalSum st (weakCompositions r (K - r)) (fun p : Fin r ↦ (su (e p).1) ^ 2) := by
        rw [trigInternalSum_def]
        refine Finset.sum_bij (fun k _ p ↦ k (e p).1 - 1) (fun k hk ↦ ?_)
          (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun c hc ↦ ?_) (fun k _ ↦ ?_)
        · obtain ⟨hkW, hsup⟩ := Finset.mem_filter.mp hk
          rw [mem_weakCompositions] at hkW ⊢
          have hge : ∀ p : Fin r, 1 ≤ k (e p).1 := fun p ↦ by
            have hp : (e p).1 ∈ compSupport k := hsup.symm ▸ (e p).2
            rw [mem_compSupport] at hp; omega
          have hsum_I : ∑ p : Fin r, k (e p).1 = K := by
            calc ∑ p : Fin r, k (e p).1 = ∑ i : I, k i.1 := e.sum_comp (fun i : I ↦ k i.1)
              _ = ∑ i ∈ I, k i := Finset.sum_coe_sort I k
              _ = ∑ i ∈ compSupport k, k i := by rw [hsup]
              _ = K := (hsum_supp k).trans hkW
          have hadd : (∑ p : Fin r, (k (e p).1 - 1)) + r = ∑ p : Fin r, k (e p).1 := by
            calc (∑ p : Fin r, (k (e p).1 - 1)) + r
                = ∑ p : Fin r, (k (e p).1 - 1 + 1) := by rw [Finset.sum_add_distrib]; simp
              _ = ∑ p : Fin r, k (e p).1 :=
                  Finset.sum_congr rfl fun p _ ↦ Nat.sub_add_cancel (hge p)
          omega
        · obtain ⟨_, hsup₁⟩ := Finset.mem_filter.mp hk₁
          obtain ⟨_, hsup₂⟩ := Finset.mem_filter.mp hk₂
          ext i
          by_cases hi : i ∈ I
          · obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
            have h1 : 1 ≤ k₁ (e p).1 := by
              have hm : (e p).1 ∈ compSupport k₁ := hsup₁.symm ▸ (e p).2
              rw [mem_compSupport] at hm; omega
            have h2 : 1 ≤ k₂ (e p).1 := by
              have hm : (e p).1 ∈ compSupport k₂ := hsup₂.symm ▸ (e p).2
              rw [mem_compSupport] at hm; omega
            have hv := congrFun h p
            have heq_i : (e p).1 = i := congrArg Subtype.val hp
            rw [← heq_i]; omega
          · have hn1 : k₁ i = 0 := by
              have hm : i ∉ compSupport k₁ := hsup₁.symm ▸ hi
              simpa [mem_compSupport] using hm
            have hn2 : k₂ i = 0 := by
              have hm : i ∉ compSupport k₂ := hsup₂.symm ▸ hi
              simpa [mem_compSupport] using hm
            exact hn1.trans hn2.symm
        · rw [mem_weakCompositions] at hc
          let k : Fin n → ℕ := fun i ↦ if hi : i ∈ I then c (e.symm ⟨i, hi⟩) + 1 else 0
          refine ⟨k, Finset.mem_filter.mpr ⟨mem_weakCompositions.mpr ?_, ?_⟩, ?_⟩
          · calc ∑ i, k i = ∑ i ∈ Finset.univ \ I, k i + ∑ i ∈ I, k i :=
                  (Finset.sum_sdiff (Finset.subset_univ I)).symm
              _ = ∑ i ∈ I, k i := by
                  rw [Finset.sum_eq_zero fun i hi ↦ by simp [k, (Finset.mem_sdiff.mp hi).2],
                    zero_add]
              _ = ∑ i : I, (c (e.symm i) + 1) := by
                  rw [← Finset.sum_coe_sort I k]
                  exact Finset.sum_congr rfl fun i _ ↦ by simp [k, i.2]
              _ = ∑ p : Fin r, (c p + 1) := e.symm.sum_comp (fun p ↦ c p + 1)
              _ = (∑ p : Fin r, c p) + r := by rw [Finset.sum_add_distrib]; simp
              _ = K := by omega
          · ext i; by_cases hi : i ∈ I <;> simp [mem_compSupport, k, hi]
          · ext p; simp [k, (e p).2]
        · rw [← Finset.prod_coe_sort I]
          refine (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun p _ ↦ ?_)
          refine (Finset.prod_bij (fun q _ ↦ (e q).1) (fun q hq ↦ ?_)
            (fun q₁ _ q₂ _ h ↦ e.injective (Subtype.ext h)) (fun j hj ↦ ?_)
            (fun _ _ ↦ rfl)).symm
          · exact Finset.mem_erase.mpr
              ⟨fun h ↦ Finset.ne_of_mem_erase hq (e.injective (Subtype.ext h)), (e q).2⟩
          · obtain ⟨hje, hjI⟩ := Finset.mem_erase.mp hj
            obtain ⟨q, hq⟩ := e.surjective ⟨j, hjI⟩
            have heq_j : (e q).1 = j := congrArg Subtype.val hq
            exact ⟨q, Finset.mem_erase.mpr
              ⟨fun hqp ↦ hje (heq_j ▸ congrArg (fun x ↦ (e x).1) hqp),
                Finset.mem_univ _⟩, heq_j⟩
      rw [hbij, trigInternalConst_def]
      exact trigInternalSum_eq_of_injective hst
        (fun c σ hc ↦ (comp_perm_mem_weakCompositions σ).mpr hc)
        (fun p q hpq ↦ hsuu (e p).1 (e q).1 fun h ↦ hpq (e.injective (Subtype.ext h)))
        (fun p q hpq heq ↦ hpq (Fin.ext (by
          have hn : p.1 + 1 = q.1 + 1 := Nat.cast_injective heq
          omega)))
    have hpull_I : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
          st ^ ((K : ℤ) + ((compSupport k).card : ℤ) *
              ((K : ℤ) - ((compSupport k).card : ℤ)) +
              ((compSupport k).card : ℤ) * (((compSupport k).card : ℤ) - 1)) *
            (∏ i ∈ compSupport k,
              ((∏ j ∈ Finset.univ \ compSupport k,
                (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                  (su i / su j - (su i / su j)⁻¹)) *
                ∏ a : Fin n,
                  (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                    (su i / sv a - (su i / sv a)⁻¹))) *
            (∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).erase i,
              if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2)))) =
        (st ^ ((K : ℤ) + (r : ℤ) * ((K : ℤ) - (r : ℤ)) + (r : ℤ) * ((r : ℤ) - 1)) *
          ∏ i ∈ I,
            ((∏ j ∈ Finset.univ \ I,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹))) *
          ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
            ∏ i ∈ I, ∏ j ∈ I.erase i,
              if k i - 1 ≤ k j - 1 then st ^ ((k i - 1 : ℕ) : ℤ)
              else st ^ (2 * ((k j - 1 : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ)) *
                (((su i) ^ 2 - st ^ 2 * (su j) ^ 2) / ((su i) ^ 2 - (su j) ^ 2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, hIcard]
    rw [hpull_I, hinter_eq, trigScaledWeight_def]; ring
  rwa [hsum_eq] at hsum_lim

/-- **Section 3 Comment 1 trigonometric scaling limit of `symSumU` (`main.tex:498-500`)**: for
`1 ≤ K`, under `su_i = exp (I β x_i)`, `sv_a = exp (I β y_a)`, `st = exp (I β α)`, and
`sq = exp (L / 2)`, `symSumU` converges as `L → +∞` to a triangular linear combination of
`kernelSumLHS (sin (β ·))` with top coefficient `st ^ (K ^ 2)` at `r = K`. -/
theorem tendsto_symSumU_trigKernelLimit {n : ℕ} (β α : ℂ) {K : ℕ} (hK : 1 ≤ K)
    {x y : Fin n → ℂ}
    (hz : ∀ i j, i ≠ j → Complex.sin (β * (x i - x j)) ≠ 0)
    (hzy : ∀ i a, Complex.sin (β * (x i - y a)) ≠ 0) :
    Tendsto (fun L : ℝ ↦
        symSumU (Complex.exp ((L : ℂ) / 2)) (Complex.exp (Complex.I * β * α)) K
          (fun i ↦ Complex.exp (Complex.I * β * x i))
          (fun a ↦ Complex.exp (Complex.I * β * y a)))
      atTop
      (𝓝 ((Complex.exp (Complex.I * β * α)) ^ (K ^ 2) *
          kernelSumLHS (fun w ↦ Complex.sin (β * w)) n K x y α +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight (Complex.exp (Complex.I * β * α)) K r *
          kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α)) := by
  let st := Complex.exp (Complex.I * β * α)
  let su : Fin n → ℂ := fun i ↦ Complex.exp (Complex.I * β * x i)
  let sv : Fin n → ℂ := fun a ↦ Complex.exp (Complex.I * β * y a)
  have hst0 : st ≠ 0 := Complex.exp_ne_zero _
  have hsuu : ∀ i j, i ≠ j → (su i) ^ 2 ≠ (su j) ^ 2 := fun i j hij heq ↦ by
    have hdiv : (Complex.exp (Complex.I * (β * (x i - x j)))) ^ 2 = 1 := by
      have h1 : Complex.exp (Complex.I * (β * (x i - x j))) = su i / su j := by
        dsimp only [su]; rw [← Complex.exp_sub]; congr 1; ring
      rw [h1, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (Complex.exp_ne_zero _))]
      exact heq
    exact exp_two_I_ne_one_of_sin_ne_zero (hz i j hij) hdiv
  have hsuv : ∀ j a, (su j) ^ 2 ≠ (sv a) ^ 2 := fun j a heq ↦ by
    have hdiv : (Complex.exp (Complex.I * (β * (x j - y a)))) ^ 2 = 1 := by
      have h1 : Complex.exp (Complex.I * (β * (x j - y a))) = su j / sv a := by
        dsimp only [su, sv]; rw [← Complex.exp_sub]; congr 1; ring
      rw [h1, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (Complex.exp_ne_zero _))]
      exact heq
    exact exp_two_I_ne_one_of_sin_ne_zero (hzy j a) hdiv
  have hlim := tendsto_symSumU_general_limit hst0 hK (fun _ ↦ Complex.exp_ne_zero _)
    (fun _ ↦ Complex.exp_ne_zero _) hsuu hsuv
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsum_sin : ∀ r : ℕ,
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∏ i ∈ I,
          ((∏ j ∈ Finset.univ \ I,
            (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
              (su i / su j - (su i / su j)⁻¹)) *
            ∏ a : Fin n,
              (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                (su i / sv a - (su i / sv a)⁻¹))) =
      kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α := fun r ↦ by
    rw [kernelSumLHS_def]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have he1 : st⁻¹ * (su i / su j) = Complex.exp (Complex.I * (β * (x i - x j - α))) := by
        dsimp only [st, su]
        rw [← Complex.exp_neg, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
      have he2 : su i / su j = Complex.exp (Complex.I * (β * (x i - x j))) := by
        dsimp only [su]; rw [← Complex.exp_sub]; congr 1; ring
      rw [he1, he2, exp_I_sub_inv, exp_I_sub_inv, mul_div_mul_left _ _ h2I]
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      have he1 : st * (su i / sv a) = Complex.exp (Complex.I * (β * (x i - y a + α))) := by
        dsimp only [st, su, sv]
        rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
      have he2 : su i / sv a = Complex.exp (Complex.I * (β * (x i - y a))) := by
        dsimp only [su, sv]; rw [← Complex.exp_sub]; congr 1; ring
      rw [he1, he2, exp_I_sub_inv, exp_I_sub_inv, mul_div_mul_left _ _ h2I]
  have hgoal_eq : (∑ r ∈ Finset.Icc 1 K, trigScaledWeight st K r *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I,
            ((∏ j ∈ Finset.univ \ I,
              (st⁻¹ * (su i / su j) - (st⁻¹ * (su i / su j))⁻¹) /
                (su i / su j - (su i / su j)⁻¹)) *
              ∏ a : Fin n,
                (st * (su i / sv a) - (st * (su i / sv a))⁻¹) /
                  (su i / sv a - (su i / sv a)⁻¹))) =
      st ^ (K ^ 2) * kernelSumLHS (fun w ↦ Complex.sin (β * w)) n K x y α +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight st K r *
          kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α := by
    simp_rw [hsum_sin]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hK,
      trigScaledWeight_self hst0 K, add_comm]
  rwa [hgoal_eq] at hlim

/-- **Section 3 Comment 1 trigonometric scaling limit of `symSumV` (`main.tex:498-500`)**: deduced
from `tendsto_symSumU_trigKernelLimit` via the involution `(x, y) ↦ (-y, -x)`
(`symTermU_inv_swap`). -/
theorem tendsto_symSumV_trigKernelLimit {n : ℕ} (β α : ℂ) {K : ℕ} (hK : 1 ≤ K)
    {x y : Fin n → ℂ}
    (hy : ∀ a b, a ≠ b → Complex.sin (β * (y a - y b)) ≠ 0)
    (hzy : ∀ i a, Complex.sin (β * (x i - y a)) ≠ 0) :
    Tendsto (fun L : ℝ ↦
        symSumV (Complex.exp ((L : ℂ) / 2)) (Complex.exp (Complex.I * β * α)) K
          (fun i ↦ Complex.exp (Complex.I * β * x i))
          (fun a ↦ Complex.exp (Complex.I * β * y a)))
      atTop
      (𝓝 ((Complex.exp (Complex.I * β * α)) ^ (K ^ 2) *
          kernelSumRHS (fun w ↦ Complex.sin (β * w)) n K x y α +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight (Complex.exp (Complex.I * β * α)) K r *
          kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r x y α)) := by
  have hy_neg : ∀ a b, a ≠ b → Complex.sin (β * (-y a - -y b)) ≠ 0 := fun a b hab ↦ by
    rw [show β * (-y a - -y b) = -(β * (y a - y b)) by ring, Complex.sin_neg]
    exact neg_ne_zero.mpr (hy a b hab)
  have hzy_neg : ∀ a i, Complex.sin (β * (-y a - -x i)) ≠ 0 := fun a i ↦ by
    have h1 : β * (-y a - -x i) = β * (x i - y a) := by ring
    rw [h1]; exact hzy i a
  have hlimU := tendsto_symSumU_trigKernelLimit β α hK hy_neg hzy_neg
  have hswap_fn : (fun L : ℝ ↦
      symSumU (Complex.exp ((L : ℂ) / 2)) (Complex.exp (Complex.I * β * α)) K
        (fun a ↦ Complex.exp (Complex.I * β * (-y a)))
        (fun i ↦ Complex.exp (Complex.I * β * (-x i)))) =
      fun L : ℝ ↦
      symSumV (Complex.exp ((L : ℂ) / 2)) (Complex.exp (Complex.I * β * α)) K
        (fun i ↦ Complex.exp (Complex.I * β * x i))
        (fun a ↦ Complex.exp (Complex.I * β * y a)) := by
    ext L
    have he1 : (fun a : Fin n ↦ Complex.exp (Complex.I * β * (-y a))) =
        fun a ↦ (Complex.exp (Complex.I * β * y a))⁻¹ := by
      ext a; rw [← Complex.exp_neg]; congr 1; ring
    have he2 : (fun i : Fin n ↦ Complex.exp (Complex.I * β * (-x i))) =
        fun i ↦ (Complex.exp (Complex.I * β * x i))⁻¹ := by
      ext i; rw [← Complex.exp_neg]; congr 1; ring
    rw [he1, he2, symSumU_def, symSumV_def]
    exact Finset.sum_congr rfl fun k _ ↦ symTermU_inv_swap _ _ _ _ k
  have hkern_eq : ∀ r : ℕ,
      kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r (fun a ↦ -y a) (fun i ↦ -x i) α =
        kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r x y α := fun r ↦ by
    rw [kernelSumLHS_def, kernelSumRHS_def]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    congr 1
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [show β * (-y a - -y b - α) = -(β * (y a - y b + α)) by ring,
        show β * (-y a - -y b) = -(β * (y a - y b)) by ring,
        Complex.sin_neg, Complex.sin_neg, neg_div_neg_eq]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : β * (-y a - -x i + α) = β * (x i - y a + α) := by ring
      have h2 : β * (-y a - -x i) = β * (x i - y a) := by ring
      rw [h1, h2]
  rw [hswap_fn] at hlimU
  simpa only [hkern_eq] using hlimU

/-- **Section 3 Comment 1 trigonometric scaling limit of `symSumU - symSumV`
(`main.tex:498-500`)**. -/
theorem tendsto_symDiff_trigKernelLimit {n : ℕ} (β α : ℂ) {K : ℕ} (hK : 1 ≤ K)
    {x y : Fin n → ℂ}
    (hz : ∀ i j, i ≠ j → Complex.sin (β * (x i - x j)) ≠ 0)
    (hy : ∀ a b, a ≠ b → Complex.sin (β * (y a - y b)) ≠ 0)
    (hzy : ∀ i a, Complex.sin (β * (x i - y a)) ≠ 0) :
    Tendsto (fun L : ℝ ↦
        symSumU (Complex.exp ((L : ℂ) / 2)) (Complex.exp (Complex.I * β * α)) K
          (fun i ↦ Complex.exp (Complex.I * β * x i))
          (fun a ↦ Complex.exp (Complex.I * β * y a)) -
        symSumV (Complex.exp ((L : ℂ) / 2)) (Complex.exp (Complex.I * β * α)) K
          (fun i ↦ Complex.exp (Complex.I * β * x i))
          (fun a ↦ Complex.exp (Complex.I * β * y a)))
      atTop
      (𝓝 ((Complex.exp (Complex.I * β * α)) ^ (K ^ 2) *
          (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n K x y α -
            kernelSumRHS (fun w ↦ Complex.sin (β * w)) n K x y α) +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight (Complex.exp (Complex.I * β * α)) K r *
          (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α -
            kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r x y α))) := by
  have hsub := (tendsto_symSumU_trigKernelLimit β α hK hz hzy).sub
    (tendsto_symSumV_trigKernelLimit β α hK hy hzy)
  have hgoal_eq :
      ((Complex.exp (Complex.I * β * α)) ^ (K ^ 2) *
          kernelSumLHS (fun w ↦ Complex.sin (β * w)) n K x y α +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight (Complex.exp (Complex.I * β * α)) K r *
          kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α) -
      ((Complex.exp (Complex.I * β * α)) ^ (K ^ 2) *
          kernelSumRHS (fun w ↦ Complex.sin (β * w)) n K x y α +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight (Complex.exp (Complex.I * β * α)) K r *
          kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r x y α) =
      (Complex.exp (Complex.I * β * α)) ^ (K ^ 2) *
          (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n K x y α -
            kernelSumRHS (fun w ↦ Complex.sin (β * w)) n K x y α) +
        ∑ r ∈ Finset.Ico 1 K, trigScaledWeight (Complex.exp (Complex.I * β * α)) K r *
          (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α -
            kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r x y α) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rwa [hgoal_eq] at hsub

private theorem eventually_exp_zpow_ne (p : ℤ) {c : ℂ} (hc0 : c ≠ 0) (hc1 : p = 0 → 1 ≠ c) :
    ∀ᶠ L : ℝ in atTop, ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ p ≠ c := by
  rcases lt_trichotomy 0 p with hpos | rfl | hneg
  · obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ p = (k : ℤ) :=
      ⟨p.natAbs, Int.natAbs_pos.mpr hpos.ne', by omega⟩
    have hinv_lim : Tendsto (fun L : ℝ ↦ (((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ (k : ℤ))⁻¹)
        atTop (𝓝 0) := by
      have heq : (fun L : ℝ ↦ (((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ (k : ℤ))⁻¹) =
          fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) := by
        ext L; simp [zpow_natCast, inv_pow, pow_mul]
      rw [heq]
      simpa [zero_pow (by omega : 2 * k ≠ 0)] using tendsto_exp_neg_half.pow (2 * k)
    refine (hinv_lim.eventually_ne (inv_ne_zero hc0).symm).mono fun L hne heq ↦ hne ?_
    rw [heq]
  · simp only [zpow_zero]
    exact Filter.Eventually.of_forall fun _ ↦ hc1 rfl
  · obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ p = -(k : ℤ) :=
      ⟨p.natAbs, Int.natAbs_pos.mpr hneg.ne, by omega⟩
    have hlim : Tendsto (fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ (-(k : ℤ)))
        atTop (𝓝 0) := by
      have heq : (fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ (-(k : ℤ))) =
          fun L : ℝ ↦ ((Complex.exp ((L : ℂ) / 2))⁻¹) ^ (2 * k) := by
        ext L; simp [zpow_neg, zpow_natCast, inv_pow, pow_mul]
      rw [heq]
      simpa [zero_pow (by omega : 2 * k ≠ 0)] using tendsto_exp_neg_half.pow (2 * k)
    exact hlim.eventually_ne hc0.symm

/-- **Inductive derivation of the trigonometric Kajihara–Noumi kernel identity (`\label{I1}` for
`s z = sin (β z)`) from `symHypergeometricIdentity` (`\label{p4}`, `main.tex:498-500`)**. -/
theorem trigKernelDiff_eq_zero_of_symHypergeometric {n : ℕ} (β α : ℂ) (r : ℕ)
    {x y : Fin n → ℂ}
    (hz : ∀ i j, i ≠ j → Complex.sin (β * (x i - x j)) ≠ 0)
    (hy : ∀ a b, a ≠ b → Complex.sin (β * (y a - y b)) ≠ 0)
    (hzy : ∀ i a, Complex.sin (β * (x i - y a)) ≠ 0) :
    kernelSumLHS (fun w ↦ Complex.sin (β * w)) n r x y α =
      kernelSumRHS (fun w ↦ Complex.sin (β * w)) n r x y α := by
  induction r using Nat.strong_induction_on with
  | ind K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp [kernelSumLHS_def, kernelSumRHS_def]
    · let su : Fin n → ℂ := fun i ↦ Complex.exp (Complex.I * β * x i)
      let sv : Fin n → ℂ := fun a ↦ Complex.exp (Complex.I * β * y a)
      let st : ℂ := Complex.exp (Complex.I * β * α)
      have hev_hq : ∀ᶠ L : ℝ in atTop, ∀ m ∈ Finset.Icc 1 K,
          ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ m ≠ 1 :=
        Filter.eventually_all_finset (Finset.Icc 1 K) |>.mpr fun m hm ↦ by
          have hm1 := (Finset.mem_Icc.mp hm).1
          simpa [zpow_natCast] using eventually_exp_zpow_ne (m : ℤ) one_ne_zero (by omega)
      have hev_uu : ∀ᶠ L : ℝ in atTop, ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          ∀ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
            (su i) ^ 2 ≠ ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ p * (su j) ^ 2 :=
        Filter.eventually_all.mpr fun i ↦
          Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj ↦
            Filter.eventually_all_finset (Finset.Ioo (-(K : ℤ)) (K : ℤ)) |>.mpr fun p _ ↦ by
              have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
              have hc0 : (su i) ^ 2 / (su j) ^ 2 ≠ 0 :=
                div_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
                  (pow_ne_zero 2 (Complex.exp_ne_zero _))
              have hc1 : 1 ≠ (su i) ^ 2 / (su j) ^ 2 := fun heq ↦ by
                have hdiv : (Complex.exp (Complex.I * (β * (x i - x j)))) ^ 2 = 1 := by
                  have h1 : Complex.exp (Complex.I * (β * (x i - x j))) = su i / su j := by
                    dsimp only [su]; rw [← Complex.exp_sub]; congr 1; ring
                  rw [h1, div_pow]; exact heq.symm
                exact exp_two_I_ne_one_of_sin_ne_zero (hz i j hij) hdiv
              refine (eventually_exp_zpow_ne p hc0 fun _ ↦ hc1).mono fun L hne heq ↦ hne ?_
              have hj2 : (su j) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
              rw [heq, mul_div_cancel_right₀ _ hj2]
      have hev_vv : ∀ᶠ L : ℝ in atTop, ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
          ∀ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
            (sv a) ^ 2 ≠ ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ p * (sv b) ^ 2 :=
        Filter.eventually_all.mpr fun a ↦
          Filter.eventually_all_finset (Finset.univ.erase a) |>.mpr fun b hb ↦
            Filter.eventually_all_finset (Finset.Ioo (-(K : ℤ)) (K : ℤ)) |>.mpr fun p _ ↦ by
              have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
              have hc0 : (sv a) ^ 2 / (sv b) ^ 2 ≠ 0 :=
                div_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
                  (pow_ne_zero 2 (Complex.exp_ne_zero _))
              have hc1 : 1 ≠ (sv a) ^ 2 / (sv b) ^ 2 := fun heq ↦ by
                have hdiv : (Complex.exp (Complex.I * (β * (y a - y b)))) ^ 2 = 1 := by
                  have h1 : Complex.exp (Complex.I * (β * (y a - y b))) = sv a / sv b := by
                    dsimp only [sv]; rw [← Complex.exp_sub]; congr 1; ring
                  rw [h1, div_pow]; exact heq.symm
                exact exp_two_I_ne_one_of_sin_ne_zero (hy a b hab) hdiv
              refine (eventually_exp_zpow_ne p hc0 fun _ ↦ hc1).mono fun L hne heq ↦ hne ?_
              have hb2 : (sv b) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
              rw [heq, mul_div_cancel_right₀ _ hb2]
      have hev_uv : ∀ᶠ L : ℝ in atTop, ∀ j : Fin n, ∀ a : Fin n, ∀ m ∈ Finset.range K,
          ((Complex.exp ((L : ℂ) / 2)) ^ 2) ^ m * (su j) ^ 2 ≠ (sv a) ^ 2 :=
        Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun a ↦
          Filter.eventually_all_finset (Finset.range K) |>.mpr fun m _ ↦ by
            have hc0 : (sv a) ^ 2 / (su j) ^ 2 ≠ 0 :=
              div_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
                (pow_ne_zero 2 (Complex.exp_ne_zero _))
            have hc1 : (m : ℤ) = 0 → 1 ≠ (sv a) ^ 2 / (su j) ^ 2 := fun _ heq ↦ by
              have hdiv : (Complex.exp (Complex.I * (β * (x j - y a)))) ^ 2 = 1 := by
                have h1 : Complex.exp (Complex.I * (β * (x j - y a))) = su j / sv a := by
                  dsimp only [su, sv]; rw [← Complex.exp_sub]; congr 1; ring
                have hj2 : (su j) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
                have ha2 : (sv a) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
                have heq2 : (su j) ^ 2 = (sv a) ^ 2 :=
                  (div_eq_one_iff_eq hj2).mp heq.symm |>.symm
                rw [h1, div_pow, div_eq_one_iff_eq ha2]; exact heq2
              exact exp_two_I_ne_one_of_sin_ne_zero (hzy j a) hdiv
            refine (eventually_exp_zpow_ne (m : ℤ) hc0 hc1).mono fun L hne heq ↦ hne ?_
            have hj2 : (su j) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
            rw [zpow_natCast, ← heq, mul_div_cancel_right₀ _ hj2]
      have hev0 : (fun L : ℝ ↦
          symSumU (Complex.exp ((L : ℂ) / 2)) st K su sv -
            symSumV (Complex.exp ((L : ℂ) / 2)) st K su sv) =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hev_hq, hev_uu, hev_vv, hev_uv] with L h1 h2 h3 h4
        refine sub_eq_zero.mpr (symHypergeometricIdentity ⟨?_⟩)
        exact
          { hq0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
            ht0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
            hu0 := fun _ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _)
            hv0 := fun _ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _)
            hq := fun m hm1 hmK ↦ h1 m (Finset.mem_Icc.mpr ⟨hm1, hmK⟩)
            huu := fun i j hij p hlo hhi ↦
              h2 i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) p
                (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
            hvv := fun a b hab p hlo hhi ↦
              h3 a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) p
                (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
            huv := fun j a m hm ↦ h4 j a m (Finset.mem_range.mpr hm) }
      have hcomb : st ^ (K ^ 2) *
            (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n K x y α -
              kernelSumRHS (fun w ↦ Complex.sin (β * w)) n K x y α) +
          ∑ s ∈ Finset.Ico 1 K, trigScaledWeight st K s *
            (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n s x y α -
              kernelSumRHS (fun w ↦ Complex.sin (β * w)) n s x y α) = 0 :=
        tendsto_nhds_unique (tendsto_symDiff_trigKernelLimit β α hKpos hz hy hzy)
          (tendsto_const_nhds.congr' hev0.symm)
      have hlow : ∑ s ∈ Finset.Ico 1 K, trigScaledWeight st K s *
            (kernelSumLHS (fun w ↦ Complex.sin (β * w)) n s x y α -
              kernelSumRHS (fun w ↦ Complex.sin (β * w)) n s x y α) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [sub_eq_zero.mpr (ih s (Finset.mem_Ico.mp hs).2), mul_zero]
      rw [hlow, add_zero] at hcomb
      have hst_pow : st ^ (K ^ 2) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hst_pow)

end TrigLimit

end Papers.arxiv_2303_07350

end
