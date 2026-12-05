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

public import Papers.arxiv_2303_07350.TrigonometricDefs
import Mathlib.Topology.Algebra.Monoid

/-!
# Asymptotic Zone Limits for Trigonometric Hypergeometric Sums

Formalization of the asymptotic zone evaluation ($u_1 \ll \dots \ll u_n \ll v_n \ll \dots \ll v_1$,
Section 2, lines 462–464) in N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.tendsto_symSumU_asymptotic`: asymptotic zone limit of `symSumU`.
- `Papers.arxiv_2303_07350.tendsto_symSumV_asymptotic`: asymptotic zone limit of `symSumV`.

## Source correspondence

Source file: `main.tex`:
- Section 2, lines 462–464: `tendsto_symSumU_asymptotic`, `tendsto_symSumV_asymptotic`.
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

/-! ### Asymptotic zone limit (`u_1 \ll \dots \ll u_n \ll v_n \ll \dots \ll v_1`) -/

section AsymptoticZone

private theorem tendsto_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (fun R ↦ f i R) atTop (𝓝 (a i))) :
    Tendsto (fun R ↦ ∏ i ∈ s, f i R) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (fun R ↦ f i R) atTop (𝓝 (a i))) :
    Tendsto (fun R ↦ ∑ i ∈ s, f i R) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem zpow_sum_fintype {x : ℂ} (hx : x ≠ 0) {ι : Type*} [Fintype ι] (f : ι → ℤ) :
    x ^ (∑ i, f i) = ∏ i, x ^ f i := by
  classical
  have h : ∀ s : Finset ι, x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]
  exact h Finset.univ

private theorem prod_erase_comm' {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, f i j := by
  have h1 : ∀ (i : Fin n) (g : Fin n → M),
      (∏ j ∈ Finset.univ.erase i, g j) = ∏ j : Fin n, if j = i then 1 else g j := fun i g ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then 1 else g j) (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    exact (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]).symm
  simp_rw [h1]
  trans ∏ j : Fin n, ∏ i : Fin n, if j = i then 1 else f i j
  · exact Finset.prod_comm
  · exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]

private theorem tendsto_symQPoch_ratio_zero {sq c : ℂ} (hsq : sq ≠ 0) (hc : c ≠ 0) (m : ℕ)
    {w : ℝ → ℂ} (hw0 : ∀ᶠ R in atTop, w R ≠ 0) (hw_lim : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun R ↦ symQPochhammerNat (c * w R) sq m / symQPochhammerNat (w R) sq m)
      atTop (𝓝 (c ^ (-(m : ℤ)))) := by
  simp_rw [symQPochhammerNat_def, ← Finset.prod_div_distrib]
  have hlim_eq : c ^ (-(m : ℤ)) = ∏ _r ∈ Finset.range m, c⁻¹ := by
    rw [Finset.prod_const, Finset.card_range, zpow_neg, zpow_natCast, inv_pow]
  rw [hlim_eq]
  refine tendsto_finset_prod _ fun r _ ↦ ?_
  have hqr : sq ^ r ≠ 0 := pow_ne_zero r hsq
  have hev : (fun R ↦ (sq ^ r * (c * w R) - (sq ^ r * (c * w R))⁻¹) /
      (sq ^ r * w R - (sq ^ r * w R)⁻¹)) =ᶠ[atTop]
      fun R ↦ (sq ^ (2 * r) * c * w R ^ 2 - c⁻¹) / (sq ^ (2 * r) * w R ^ 2 - 1) := by
    filter_upwards [hw0] with R hR
    have h1 : sq ^ r * (c * w R) ≠ 0 := mul_ne_zero hqr (mul_ne_zero hc hR)
    have h2 : sq ^ r * w R ≠ 0 := mul_ne_zero hqr hR
    field_simp [hqr, hc, hR, h1, h2]
    rw [pow_mul]; ring
  refine Tendsto.congr' hev.symm ?_
  have hw2 : Tendsto (fun R ↦ w R ^ 2) atTop (𝓝 0) := by simpa using hw_lim.pow 2
  have hnum : Tendsto (fun R ↦ sq ^ (2 * r) * c * w R ^ 2 - c⁻¹) atTop (𝓝 (-c⁻¹)) := by
    simpa using (tendsto_const_nhds.mul hw2).sub (tendsto_const_nhds (x := c⁻¹))
  have hden : Tendsto (fun R ↦ sq ^ (2 * r) * w R ^ 2 - 1) atTop (𝓝 (-1 : ℂ)) := by
    simpa using (tendsto_const_nhds.mul hw2).sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hdiv : Tendsto (fun R ↦ (sq ^ (2 * r) * c * w R ^ 2 - c⁻¹) / (sq ^ (2 * r) * w R ^ 2 - 1))
      atTop (𝓝 (-c⁻¹ / -1)) := hnum.div hden (by norm_num)
  rwa [neg_div_neg_eq, div_one] at hdiv

private theorem tendsto_symQPoch_ratio_inf {sq c : ℂ} (hsq : sq ≠ 0) (hc : c ≠ 0) (m : ℕ)
    {w : ℝ → ℂ} (hw0 : ∀ᶠ R in atTop, w R ≠ 0)
    (hw_inv : Tendsto (fun R ↦ (w R)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun R ↦ symQPochhammerNat (c * w R) sq m / symQPochhammerNat (w R) sq m)
      atTop (𝓝 (c ^ (m : ℤ))) := by
  let w' : ℝ → ℂ := fun R ↦ sq ^ (-(m - 1 : ℤ)) * (w R)⁻¹
  have hev : (fun R ↦ symQPochhammerNat (c * w R) sq m / symQPochhammerNat (w R) sq m) =ᶠ[atTop]
      fun R ↦ symQPochhammerNat (c⁻¹ * w' R) sq m / symQPochhammerNat (w' R) sq m := by
    filter_upwards [hw0] with R _
    have h1 : symQPochhammerNat (c⁻¹ * w' R) sq m =
        (-1 : ℂ) ^ m * symQPochhammerNat (c * w R) sq m := by
      have h := symQPochhammerNat_inv (sz := c * w R) hsq m
      rwa [mul_inv, show sq ^ (-(m - 1 : ℤ)) * (c⁻¹ * (w R)⁻¹) = c⁻¹ * w' R by
        dsimp only [w']; ring] at h
    have h2 : symQPochhammerNat (w' R) sq m = (-1 : ℂ) ^ m * symQPochhammerNat (w R) sq m :=
      symQPochhammerNat_inv (sz := w R) hsq m
    rw [h1, h2]
    have hsgn : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    exact (mul_div_mul_left _ _ hsgn).symm
  refine Tendsto.congr' hev.symm ?_
  have hw'0 : ∀ᶠ R in atTop, w' R ≠ 0 :=
    hw0.mono fun _ hR ↦ mul_ne_zero (zpow_ne_zero _ hsq) (inv_ne_zero hR)
  have hw'_lim : Tendsto w' atTop (𝓝 0) := by
    simpa [w'] using tendsto_const_nhds.mul hw_inv
  have hlim := tendsto_symQPoch_ratio_zero hsq (inv_ne_zero hc) m hw'0 hw'_lim
  simpa only [inv_zpow, zpow_neg, inv_inv] using hlim

/-- **Asymptotic zone limit of the LHS (`symSumU`)**: as $u_1 \ll \dots \ll u_n \ll v_n \ll
\dots \ll v_1$ (Section 2, lines 462–464 of `arXiv:2303.07350`), `symSumU sq st M su sv` converges
to $\sum_{|\bk|=M} \prod_{i=1}^n \frac{[sq \cdot st; q]_{k_i}}{[sq; q]_{k_i}} \cdot
st^{\sum_{i=1}^n (n - 1 - 2i) k_i - n M}$. -/
theorem tendsto_symSumU_asymptotic {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n M : ℕ}
    {su sv : Fin n → ℝ → ℂ}
    (hsu0 : ∀ i, ∀ᶠ R in atTop, su i R ≠ 0)
    (hsv0 : ∀ a, ∀ᶠ R in atTop, sv a R ≠ 0)
    (huu_lim : ∀ i j : Fin n, i < j → Tendsto (fun R ↦ su i R / su j R) atTop (𝓝 0))
    (huv_lim : ∀ i a : Fin n, Tendsto (fun R ↦ su i R / sv a R) atTop (𝓝 0)) :
    Tendsto (fun R ↦ symSumU sq st M (fun i ↦ su i R) (fun a ↦ sv a R)) atTop
      (𝓝 (∑ k ∈ weakCompositions n M,
        (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i) / symQPochhammerNat sq sq (k i)) *
          st ^ ((∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (k i : ℤ)) -
            (n : ℤ) * (M : ℤ)))) := by
  simp_rw [symSumU_def, symTermU_eq_prod]
  refine tendsto_finset_sum _ fun k hk ↦ ?_
  have hsum_k : (∑ i : Fin n, (k i : ℤ)) = (M : ℤ) := by
    rw [mem_weakCompositions] at hk; exact_mod_cast hk
  have hmid : Tendsto (fun R ↦ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i R / su j R)) sq (k i) /
        symQPochhammerNat (sq ^ (-(k j : ℤ)) * (su i R / su j R)) sq (k i)) atTop
      (𝓝 (st ^ (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (k i : ℤ)))) := by
    have hprod_eq : st ^ (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (k i : ℤ)) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          if i < j then st ^ (k i : ℤ) else st ^ (-(k i : ℤ)) := by
      rw [zpow_sum_fintype (ι := Fin n) hst]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsplit : Finset.univ.erase i =
          (Finset.univ.filter fun j : Fin n ↦ i < j) ∪
            (Finset.univ.filter fun j : Fin n ↦ j < i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact (ne_iff_lt_or_gt (a := j) (b := i)).trans or_comm
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ i < j)
          (Finset.univ.filter fun j : Fin n ↦ j < i) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hp1 : (∏ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
            if i < j then st ^ (k i : ℤ) else st ^ (-(k i : ℤ))) =
          ∏ _j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, st ^ (k i : ℤ) :=
        Finset.prod_congr rfl fun j hj ↦ by
          split_ifs with h'
          · rfl
          · exact absurd (Finset.mem_filter.mp hj).2 h'
      have hp2 : (∏ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
            if i < j then st ^ (k i : ℤ) else st ^ (-(k i : ℤ))) =
          ∏ _j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, st ^ (-(k i : ℤ)) :=
        Finset.prod_congr rfl fun j hj ↦ by
          split_ifs with h'
          · exact absurd (Finset.mem_filter.mp hj).2 (lt_asymm h')
          · rfl
      rw [hsplit, Finset.prod_union hdisj, hp1, hp2, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter fun j : Fin n ↦ i < j).card = n - 1 - i.1 := by
        have hbi : (Finset.univ.filter fun j : Fin n ↦ i < j) =
            (Finset.Ioo i.1 n).attach.image fun x ↦ ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
          refine ⟨fun hij ↦ ⟨j.1, ⟨hij, j.2⟩, rfl⟩, ?_⟩
          rintro ⟨m, ⟨him, hmn⟩, rfl⟩; exact him
        rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Nat.card_Ioo]
        omega
      have hc2 : (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.1 := by
        have hbi : (Finset.univ.filter fun j : Fin n ↦ j < i) =
            (Finset.range i.1).attach.image fun x ↦
              ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.2⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          refine ⟨fun hji ↦ ⟨j.1, hji, rfl⟩, ?_⟩
          rintro ⟨m, hmi, rfl⟩; exact hmi
        rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      rw [hc1, hc2, ← zpow_natCast (st ^ (k i : ℤ)), ← zpow_natCast (st ^ (-(k i : ℤ))),
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hst]
      congr 1
      have hi_le : i.1 ≤ n - 1 := Nat.le_pred_of_lt i.2
      have hn1 : 1 ≤ n := by omega
      push_cast [hi_le, hn1]; ring
    rw [hprod_eq]
    refine tendsto_finset_prod _ fun i _ ↦ tendsto_finset_prod _ fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have harg : ∀ R, st⁻¹ * sq ^ (-(k j : ℤ)) * (su i R / su j R) =
        st⁻¹ * (sq ^ (-(k j : ℤ)) * (su i R / su j R)) := fun R ↦ by ring
    simp_rw [harg]
    have hw0 : ∀ᶠ R in atTop, sq ^ (-(k j : ℤ)) * (su i R / su j R) ≠ 0 := by
      filter_upwards [hsu0 i, hsu0 j] with R hi hj'
      exact mul_ne_zero (zpow_ne_zero _ hsq) (div_ne_zero hi hj')
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hw_lim : Tendsto (fun R ↦ sq ^ (-(k j : ℤ)) * (su i R / su j R)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (huu_lim i j hlt)
      simpa using tendsto_symQPoch_ratio_zero hsq (inv_ne_zero hst) (k i) hw0 hw_lim
    · simp only [lt_asymm hgt, ↓reduceIte]
      have hw_inv : Tendsto (fun R ↦ (sq ^ (-(k j : ℤ)) * (su i R / su j R))⁻¹) atTop (𝓝 0) := by
        have hev : (fun R ↦ (sq ^ (-(k j : ℤ)) * (su i R / su j R))⁻¹) =
            fun R ↦ sq ^ (k j : ℤ) * (su j R / su i R) := by
          funext R; rw [mul_inv, zpow_neg, inv_inv, inv_div]
        rw [hev]; simpa using tendsto_const_nhds.mul (huu_lim j i hgt)
      simpa using tendsto_symQPoch_ratio_inf hsq (inv_ne_zero hst) (k i) hw0 hw_inv
  have hmix : Tendsto (fun R ↦ ∏ a : Fin n, ∏ j : Fin n,
      symQPochhammerNat (st * (su j R / sv a R)) sq (k j) /
        symQPochhammerNat (su j R / sv a R) sq (k j)) atTop
      (𝓝 (st ^ (-((n : ℤ) * (M : ℤ))))) := by
    have hprod_eq : st ^ (-((n : ℤ) * (M : ℤ))) =
        ∏ _a : Fin n, ∏ j : Fin n, st ^ (-(k j : ℤ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← zpow_sum_fintype (ι := Fin n) hst,
        ← zpow_natCast, ← zpow_mul, Finset.sum_neg_distrib, hsum_k]; congr 1; ring
    rw [hprod_eq]
    refine tendsto_finset_prod _ fun a _ ↦ tendsto_finset_prod _ fun j _ ↦ ?_
    have hw0 : ∀ᶠ R in atTop, su j R / sv a R ≠ 0 := by
      filter_upwards [hsu0 j, hsv0 a] with R hj ha; exact div_ne_zero hj ha
    exact tendsto_symQPoch_ratio_zero hsq hst (k j) hw0 (huv_lim j a)
  convert (tendsto_const_nhds.mul hmid).mul hmix using 2
  rw [mul_assoc, ← zpow_add₀ hst, ← sub_eq_add_neg]

/-- **Asymptotic zone limit of the RHS (`symSumV`)**: in the asymptotic zone
$u_1 \ll \dots \ll u_n \ll v_n \ll \dots \ll v_1$, `symSumV sq st M su sv` converges to the exact
same limit as `symSumU sq st M su sv`. -/
theorem tendsto_symSumV_asymptotic {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n M : ℕ}
    {su sv : Fin n → ℝ → ℂ}
    (hsu0 : ∀ i, ∀ᶠ R in atTop, su i R ≠ 0)
    (hsv0 : ∀ a, ∀ᶠ R in atTop, sv a R ≠ 0)
    (hvv_lim : ∀ a b : Fin n, a < b → Tendsto (fun R ↦ sv b R / sv a R) atTop (𝓝 0))
    (huv_lim : ∀ i a : Fin n, Tendsto (fun R ↦ su i R / sv a R) atTop (𝓝 0)) :
    Tendsto (fun R ↦ symSumV sq st M (fun i ↦ su i R) (fun a ↦ sv a R)) atTop
      (𝓝 (∑ k ∈ weakCompositions n M,
        (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i) / symQPochhammerNat sq sq (k i)) *
          st ^ ((∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (k i : ℤ)) -
            (n : ℤ) * (M : ℤ)))) := by
  simp_rw [symSumV_def, symTermV_eq_prod]
  refine tendsto_finset_sum _ fun k hk ↦ ?_
  have hsum_k : (∑ a : Fin n, (k a : ℤ)) = (M : ℤ) := by
    rw [mem_weakCompositions] at hk; exact_mod_cast hk
  have hmid : Tendsto (fun R ↦ ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a R / sv b R)) sq (k b) /
        symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a R / sv b R)) sq (k b)) atTop
      (𝓝 (st ^ (∑ b : Fin n, ((n : ℤ) - 1 - 2 * (b : ℤ)) * (k b : ℤ)))) := by
    have hprod_eq : st ^ (∑ b : Fin n, ((n : ℤ) - 1 - 2 * (b : ℤ)) * (k b : ℤ)) =
        ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          if a < b then st ^ (-(k b : ℤ)) else st ^ (k b : ℤ) := by
      rw [prod_erase_comm', zpow_sum_fintype (ι := Fin n) hst]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hsplit : Finset.univ.erase b =
          (Finset.univ.filter fun a : Fin n ↦ b < a) ∪
            (Finset.univ.filter fun a : Fin n ↦ a < b) := by
        ext a; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact (ne_iff_lt_or_gt (a := a) (b := b)).trans or_comm
      have hdisj : Disjoint (Finset.univ.filter fun a : Fin n ↦ b < a)
          (Finset.univ.filter fun a : Fin n ↦ a < b) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hp1 : (∏ a ∈ Finset.univ.filter fun a : Fin n ↦ b < a,
            if a < b then st ^ (-(k b : ℤ)) else st ^ (k b : ℤ)) =
          ∏ _a ∈ Finset.univ.filter fun a : Fin n ↦ b < a, st ^ (k b : ℤ) :=
        Finset.prod_congr rfl fun a ha ↦ by
          split_ifs with h'
          · exact absurd (Finset.mem_filter.mp ha).2 (lt_asymm h')
          · rfl
      have hp2 : (∏ a ∈ Finset.univ.filter fun a : Fin n ↦ a < b,
            if a < b then st ^ (-(k b : ℤ)) else st ^ (k b : ℤ)) =
          ∏ _a ∈ Finset.univ.filter fun a : Fin n ↦ a < b, st ^ (-(k b : ℤ)) :=
        Finset.prod_congr rfl fun a ha ↦ by
          split_ifs with h'
          · rfl
          · exact absurd (Finset.mem_filter.mp ha).2 h'
      rw [hsplit, Finset.prod_union hdisj, hp1, hp2, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter fun a : Fin n ↦ b < a).card = n - 1 - b.1 := by
        have hbi : (Finset.univ.filter fun a : Fin n ↦ b < a) =
            (Finset.Ioo b.1 n).attach.image fun x ↦ ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
          refine ⟨fun hba ↦ ⟨a.1, ⟨hba, a.2⟩, rfl⟩, ?_⟩
          rintro ⟨m, ⟨hbm, hmn⟩, rfl⟩; exact hbm
        rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Nat.card_Ioo]
        omega
      have hc2 : (Finset.univ.filter fun a : Fin n ↦ a < b).card = b.1 := by
        have hbi : (Finset.univ.filter fun a : Fin n ↦ a < b) =
            (Finset.range b.1).attach.image fun x ↦
              ⟨x.1, lt_trans (Finset.mem_range.mp x.2) b.2⟩ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          refine ⟨fun hab ↦ ⟨a.1, hab, rfl⟩, ?_⟩
          rintro ⟨m, hmb, rfl⟩; exact hmb
        rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      rw [hc1, hc2, ← zpow_natCast (st ^ (k b : ℤ)), ← zpow_natCast (st ^ (-(k b : ℤ))),
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hst]
      congr 1
      have hb_le : b.1 ≤ n - 1 := Nat.le_pred_of_lt b.2
      have hn1 : 1 ≤ n := by omega
      push_cast [hb_le, hn1]; ring
    rw [hprod_eq]
    refine tendsto_finset_prod _ fun a _ ↦ tendsto_finset_prod _ fun b hb ↦ ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have harg : ∀ R, st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a R / sv b R) =
        st⁻¹ * (sq ^ (-(k a : ℤ)) * (sv a R / sv b R)) := fun R ↦ by ring
    simp_rw [harg]
    have hw0 : ∀ᶠ R in atTop, sq ^ (-(k a : ℤ)) * (sv a R / sv b R) ≠ 0 := by
      filter_upwards [hsv0 a, hsv0 b] with R ha hb'
      exact mul_ne_zero (zpow_ne_zero _ hsq) (div_ne_zero ha hb')
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hw_inv : Tendsto (fun R ↦ (sq ^ (-(k a : ℤ)) * (sv a R / sv b R))⁻¹) atTop (𝓝 0) := by
        have hev : (fun R ↦ (sq ^ (-(k a : ℤ)) * (sv a R / sv b R))⁻¹) =
            fun R ↦ sq ^ (k a : ℤ) * (sv b R / sv a R) := by
          funext R; rw [mul_inv, zpow_neg, inv_inv, inv_div]
        rw [hev]; simpa using tendsto_const_nhds.mul (hvv_lim a b hlt)
      simpa using tendsto_symQPoch_ratio_inf hsq (inv_ne_zero hst) (k b) hw0 hw_inv
    · simp only [lt_asymm hgt, ↓reduceIte]
      have hw_lim : Tendsto (fun R ↦ sq ^ (-(k a : ℤ)) * (sv a R / sv b R)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (hvv_lim b a hgt)
      simpa using tendsto_symQPoch_ratio_zero hsq (inv_ne_zero hst) (k b) hw0 hw_lim
  have hmix : Tendsto (fun R ↦ ∏ a : Fin n, ∏ j : Fin n,
      symQPochhammerNat (st * (su j R / sv a R)) sq (k a) /
        symQPochhammerNat (su j R / sv a R) sq (k a)) atTop
      (𝓝 (st ^ (-((n : ℤ) * (M : ℤ))))) := by
    have hprod_eq : st ^ (-((n : ℤ) * (M : ℤ))) =
        ∏ a : Fin n, ∏ _j : Fin n, st ^ (-(k a : ℤ)) := by
      rw [Finset.prod_comm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← zpow_sum_fintype (ι := Fin n) hst, ← zpow_natCast, ← zpow_mul,
        Finset.sum_neg_distrib, hsum_k]
      congr 1; ring
    rw [hprod_eq]
    refine tendsto_finset_prod _ fun a _ ↦ tendsto_finset_prod _ fun j _ ↦ ?_
    have hw0 : ∀ᶠ R in atTop, su j R / sv a R ≠ 0 := by
      filter_upwards [hsu0 j, hsv0 a] with R hj ha; exact div_ne_zero hj ha
    exact tendsto_symQPoch_ratio_zero hsq hst (k a) hw0 (huv_lim j a)
  convert (tendsto_const_nhds.mul hmid).mul hmix using 2
  rw [mul_assoc, ← zpow_add₀ hst, ← sub_eq_add_neg]

/-- **Asymptotic vanishing of `W_M` (`symDiffW`)**: in the asymptotic zone
$u_1 \ll \dots \ll u_n \ll v_n \ll \dots \ll v_1$ (Section 2, line 465 of `arXiv:2303.07350`),
the difference `symDiffW sq st M su sv` converges to `0`. -/
theorem tendsto_symDiffW_asymptotic {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n M : ℕ}
    {su sv : Fin n → ℝ → ℂ}
    (hsu0 : ∀ i, ∀ᶠ R in atTop, su i R ≠ 0)
    (hsv0 : ∀ a, ∀ᶠ R in atTop, sv a R ≠ 0)
    (huu_lim : ∀ i j : Fin n, i < j → Tendsto (fun R ↦ su i R / su j R) atTop (𝓝 0))
    (hvv_lim : ∀ a b : Fin n, a < b → Tendsto (fun R ↦ sv b R / sv a R) atTop (𝓝 0))
    (huv_lim : ∀ i a : Fin n, Tendsto (fun R ↦ su i R / sv a R) atTop (𝓝 0)) :
    Tendsto (fun R ↦ symDiffW sq st M (fun i ↦ su i R) (fun a ↦ sv a R)) atTop (𝓝 0) := by
  simpa only [symDiffW_def, sub_self] using
    (tendsto_symSumU_asymptotic (M := M) hsq hst hsu0 hsv0 huu_lim huv_lim).sub
      (tendsto_symSumV_asymptotic (M := M) hsq hst hsu0 hsv0 hvv_lim huv_lim)

end AsymptoticZone

end Papers.arxiv_2303_07350

end
