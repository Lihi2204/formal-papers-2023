module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Sum-free sets in
   $Z_5^n$", arXiv:2301.06750 (v2), https://arxiv.org/abs/2301.06750v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06750.FourierAnalysis
public import Papers.arxiv_2301_06750.RichCosets

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Stability Theorem on `Z_5^n` (`Theorem \ref{t:main}`)

This module completes the proof of the main stability theorem of Vsevolod F. Lev,
*Sum-free sets in $\Z_5^n$* (`arXiv:2301.06750v2`), using the discrete Fourier-analytic and
algebraic ingredients (`charFn`, `fourierCoeff`, `exists_ne_zero_fourierCoeff_re_le`, and
`real_trig_contradiction`) from `Papers.arxiv_2301_06750.FourierAnalysis` together with the
coset-structure and rich-coset results from `Papers.arxiv_2301_06750.RichCosets`:

1. **`Theorem \ref{t:main}` (`exists_coset_union_neg_of_isSumFree`,
   `exists_coset_union_neg_of_isSumFree_card`, `exists_coset_union_neg_of_isSumFree_set`)**:
   For every $n \ge 1$ and every sum-free subset $A \subseteq \Z_5^n$ of size
   $|A| > \frac{3}{2} \cdot 5^{n-1}$, there exist a proper subgroup $H < \Z_5^n$ (moreover with
   $|H| = 5^{n-1}$) and an element $e \notin H$ such that $A \subseteq (e + H) \cup (-e + H)$.
2. **Non-vacuity (`exists_nonvacuous_main_theorem`)**:
   Explicit 10-element witness in $\Z_5^2$ jointly satisfying all hypotheses of
   `Theorem \ref{t:main}`.

## Main results

- `exists_coset_union_neg_of_isSumFree`: Main Theorem.
- `exists_coset_union_neg_of_isSumFree_card`: Abstract form (`Nat.card H = 5 ^ (n - 1)`).
- `exists_coset_union_neg_of_isSumFree_set`: `Set` form using `A.ncard`.
- `exists_nonvacuous_main_theorem`: joint non-vacuity witness in `Fin 2 → ZMod 5`.

## Source correspondence

Compiled `main.tex` (`arXiv:2301.06750v2`):
- Abstract (lines 65–68) & Theorem 3 (, lines 158–162; proof lines 368–420):
  `exists_coset_union_neg_of_isSumFree`, `exists_coset_union_neg_of_isSumFree_card`,
  `exists_coset_union_neg_of_isSumFree_set`.
-/

public section

namespace Papers.arxiv_2301_06750

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Main stability theorem (`Theorem \ref{t:main}`) and non-vacuity witness -/

section MainTheorem

private def freqFunctional {n : ℕ} (r : Fin n → ZMod 5) : (Fin n → ZMod 5) →+ ZMod 5 where
  toFun x := ∑ i : Fin n, r i * x i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, mul_add]
    exact Finset.sum_add_distrib

private lemma sum_zmod_five {M : Type*} [AddCommMonoid M] (g : ZMod 5 → M) :
    ∑ j : ZMod 5, g j = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) =
      {(0 : ZMod 5), (1 : ZMod 5), (2 : ZMod 5), (3 : ZMod 5), (4 : ZMod 5)} := by decide
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · simp only [add_assoc]
  all_goals decide

private lemma five_mul_fourierCoeff_re {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (Fin n → ZMod 5))
    {r : Fin n → ZMod 5} (hr : r ≠ 0) :
    let H : AddSubgroup (Fin n → ZMod 5) := AddMonoidHom.ker (freqFunctional r)
    ∃ e : Fin n → ZMod 5, e ∉ H ∧ IsCoatom H ∧
      let α : ZMod 5 → ℝ := fun j ↦ (#(cosetFiber A H e j) : ℝ) / (5 ^ (n - 1) : ℝ)
      5 * (fourierCoeff A r).re =
        α 0 + (α 1 + α 4) * ((Real.sqrt 5 - 1) / 4) +
          (α 2 + α 3) * (-(Real.sqrt 5 + 1) / 4) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let L : (Fin n → ZMod 5) →+ ZMod 5 := freqFunctional r
  let H : AddSubgroup (Fin n → ZMod 5) := AddMonoidHom.ker L
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
  let e : Fin n → ZMod 5 := Pi.single i₀ (r i₀)⁻¹
  have hLe : L e = 1 := by
    have hsingle : ∀ i : Fin n, r i * e i = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simp [e, mul_inv_cancel₀ hi₀]
      · simp [e, hi]
    change ∑ i : Fin n, r i * e i = 1
    simp [hsingle]
  have he_not_H : e ∉ H := by
    simp only [H, AddMonoidHom.mem_ker, hLe]
    decide
  have hL_surj : Function.Surjective L := by
    intro j
    refine ⟨j • e, ?_⟩
    have hL_smul : L (j • e) = j * L e := by
      change ∑ i : Fin n, r i * (j • e) i = j * ∑ i : Fin n, r i * e i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL_smul, hLe, mul_one]
  have hindex5 : H.index = 5 := by
    have hquot : Fintype.card ((Fin n → ZMod 5) ⧸ H) = Fintype.card (ZMod 5) :=
      Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective L hL_surj).toEquiv
    rw [← Nat.card_eq_fintype_card, ZMod.card] at hquot
    exact hquot
  have hH_coatom : IsCoatom H := (isCoatom_iff_index_eq_five (by omega : 1 ≤ n) H).mpr hindex5
  refine ⟨e, he_not_H, hH_coatom, ?_⟩
  dsimp only
  have hL_coset : ∀ (j : ZMod 5) (h : Fin n → ZMod 5), h ∈ H → L (j • e + h) = j := by
    intro j h hhH
    have hLh : L h = 0 := hhH
    have hLje : L (j • e) = j := by
      have h1 : L (j • e) = j * L e := by
        change ∑ i : Fin n, r i * (j • e) i = j * ∑ i : Fin n, r i * e i
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hLe, mul_one]
    rw [map_add, hLje, hLh, add_zero]
  have hsumA : ∑ a ∈ A, charFn r a =
      ∑ j : ZMod 5, (#(cosetFiber A H e j) : ℂ) * zmod5Char j := by
    have hpart : A = Finset.univ.biUnion
        (fun j : ZMod 5 ↦ (cosetFiber A H e j).image (fun h ↦ j • e + h)) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ha
        obtain ⟨⟨j, h⟩, ⟨hhH, hj_eq⟩, -⟩ :=
          existsUnique_coset_decomp (by omega) hH_coatom he_not_H a
        change h ∈ H at hhH
        change j • e + h = a at hj_eq
        exact ⟨j, h, mem_cosetFiber_iff.mpr ⟨hhH, hj_eq.symm ▸ ha⟩, hj_eq⟩
      · rintro ⟨j, h, hh, rfl⟩
        exact (mem_cosetFiber_iff.mp hh).2
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5))
        (fun j ↦ (cosetFiber A H e j).image (fun h ↦ j • e + h)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint ((cosetFiber A H e j₁).image (fun h ↦ j₁ • e + h))
        ((cosetFiber A H e j₂).image (fun h ↦ j₂ • e + h))
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨h₂, hh₂, heq⟩ := Finset.mem_image.mp ha₂
      have h1 := hL_coset j₁ h₁ (mem_cosetFiber_iff.mp hh₁).1
      have h2 := hL_coset j₂ h₂ (mem_cosetFiber_iff.mp hh₂).1
      rw [heq] at h2
      exact hne (h1.symm.trans h2)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective (j • e) h)]
    have hconst : ∀ h ∈ cosetFiber A H e j, charFn r (j • e + h) = zmod5Char j := by
      intro h hh
      rw [charFn_def]
      congr 1
      exact hL_coset j h (mem_cosetFiber_iff.mp hh).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have h5pow : (5 : ℝ) ^ n = 5 * (5 : ℝ) ^ (n - 1) := by
    have hsub1 : (n - 1) + 1 = n := by omega
    calc (5 : ℝ) ^ n = (5 : ℝ) ^ ((n - 1) + 1) := by rw [hsub1]
      _ = 5 * (5 : ℝ) ^ (n - 1) := pow_succ' (5 : ℝ) (n - 1)
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ (n - 1) := by positivity
  have hre_std : ∀ j : ZMod 5,
      ((#(cosetFiber A H e j) : ℂ) * zmod5Char j).re =
        (#(cosetFiber A H e j) : ℝ) * (zmod5Char j).re := by
    intro j
    have hnat : ((#(cosetFiber A H e j) : ℂ) * zmod5Char j) =
        ↑(#(cosetFiber A H e j) : ℝ) * zmod5Char j := by
      push_cast
      rfl
    rw [hnat, Complex.re_ofReal_mul]
  have hfc : (fourierCoeff A r).re =
      (((#(cosetFiber A H e 0) : ℂ) * zmod5Char 0).re +
        ((#(cosetFiber A H e 1) : ℂ) * zmod5Char 1).re +
        ((#(cosetFiber A H e 2) : ℂ) * zmod5Char 2).re +
        ((#(cosetFiber A H e 3) : ℂ) * zmod5Char 3).re +
        ((#(cosetFiber A H e 4) : ℂ) * zmod5Char 4).re) / (5 : ℝ) ^ n := by
    rw [fourierCoeff_def, hsumA, sum_zmod_five]
    have hinv : ((5 : ℂ) ^ n)⁻¹ = ↑(((5 : ℝ) ^ n)⁻¹) := by push_cast; ring
    rw [hinv, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.add_re, div_eq_inv_mul]
  rw [hfc, h5pow, hre_std 0, hre_std 1, hre_std 2, hre_std 3, hre_std 4,
    zmod5Char_re_zero, zmod5Char_re_one, zmod5Char_re_two,
    zmod5Char_re_three, zmod5Char_re_four]
  field_simp [ne_of_gt h5pos]
  ring

/-- **Theorem 3** of `arXiv:2301.06750v2`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is a sum-free set of size
`|A| > (3 / 2) * 5 ^ (n - 1)`. Then there exist a proper subgroup `H < Fin n → ZMod 5` and an
element `e ∉ H` such that `A ⊆ (e + H) ∪ (-e + H)`. -/
theorem exists_coset_union_neg_of_isSumFree {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A) :
    ∃ H : AddSubgroup (Fin n → ZMod 5), H ≠ ⊤ ∧
      ∃ e : Fin n → ZMod 5, e ∉ H ∧
        (A : Set (Fin n → ZMod 5)) ⊆
          (e +ᵥ (H : Set (Fin n → ZMod 5))) ∪ ((-e) +ᵥ (H : Set (Fin n → ZMod 5))) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hle5 : 2 * #A ≤ Fintype.card (Fin 1 → ZMod 5) :=
      Finset.two_mul_card_le_card_of_isSumFree hA
    have hV5 : Fintype.card (Fin 1 → ZMod 5) = 5 := by simp [ZMod.card]
    rw [hV5] at hle5
    have hA2 : #A = 2 := by simp at hcard; omega
    have hbot_ne : (⊥ : AddSubgroup (Fin 1 → ZMod 5)) ≠ ⊤ := by
      intro htop
      have h1 : Fintype.card (Fin 1 → ZMod 5) = 1 := by
        rw [← Nat.card_eq_fintype_card, ← AddSubgroup.card_top, ← htop]
        simp
      omega
    obtain ⟨e, heA⟩ := Finset.card_pos.mp (by omega : 0 < #A)
    have he_ne0 : e ≠ 0 := by
      intro he0
      subst he0
      exact hA heA heA (by simpa using heA)
    refine ⟨⊥, hbot_ne, e, by simp [he_ne0], fun x hxA ↦ ?_⟩
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      subst hx0
      exact hA hxA hxA (by simpa using hxA)
    have hpair_val : ∀ a b : ZMod 5,
        a ≠ 0 → b ≠ 0 → a + a ≠ b → b + b ≠ a → b = a ∨ b = -a := by
      decide
    have hsub_pair : x = e ∨ x = -e := by
      have h2e : e 0 + e 0 ≠ x 0 := by
        intro h
        have hxeq : e + e = x := funext fun i ↦ by fin_cases i; exact h
        exact hA heA heA (hxeq ▸ hxA)
      have h2x : x 0 + x 0 ≠ e 0 := by
        intro h
        have heeq : x + x = e := funext fun i ↦ by fin_cases i; exact h
        exact hA hxA hxA (heeq ▸ heA)
      rcases hpair_val (e 0) (x 0)
          (fun h ↦ he_ne0 (funext fun i ↦ by fin_cases i; exact h))
          (fun h ↦ hx_ne0 (funext fun i ↦ by fin_cases i; exact h))
          h2e h2x with hxe | hxne
      · exact Or.inl (funext fun i ↦ by fin_cases i; exact hxe)
      · exact Or.inr (funext fun i ↦ by fin_cases i; exact hxne)
    rcases hsub_pair with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · have hn2 : 2 ≤ n := by omega
    have hA_pos : 0 < #A := by omega
    have h0_not_A : (0 : Fin n → ZMod 5) ∉ A := by
      intro h0A
      exact hA h0A h0A (by simpa using h0A)
    have hA_lt : #A < 5 ^ n := by
      have hssub : A ⊂ Finset.univ := by
        refine ⟨Finset.subset_univ A, fun huniv ↦ ?_⟩
        exact h0_not_A (huniv (Finset.mem_univ 0))
      calc #A < #(Finset.univ : Finset (Fin n → ZMod 5)) := Finset.card_lt_card hssub
        _ = 5 ^ n := by simp [ZMod.card]
    obtain ⟨r, hr0, hr_re⟩ := exists_ne_zero_fourierCoeff_re_le hA hA_pos hA_lt
    dsimp only at hr_re
    let H : AddSubgroup (Fin n → ZMod 5) := AddMonoidHom.ker (freqFunctional r)
    obtain ⟨e, he_not_H, hH_coatom, hre_formula⟩ := five_mul_fourierCoeff_re hn2 A hr0
    dsimp only at hre_formula
    have hH_proper : H ≠ ⊤ := hH_coatom.1
    by_cases htwo : ∃ e₁ e₂ : Fin n → ZMod 5,
        (A : Set (Fin n → ZMod 5)) ⊆
          (e₁ +ᵥ (H : Set (Fin n → ZMod 5))) ∪ (e₂ +ᵥ (H : Set (Fin n → ZMod 5)))
    · obtain ⟨e₁, e₂, hsub⟩ := htwo
      obtain ⟨e', he', hsub'⟩ :=
        subset_coset_union_neg_of_two_cosets hn hA hcard hH_proper hsub
      exact ⟨H, hH_proper, e', he', hsub'⟩
    · exfalso
      let NonemptyCosets : Finset (ZMod 5) :=
        Finset.univ.filter fun j : ZMod 5 ↦ (cosetFiber A H e j).Nonempty
      have hne_gt3 : 3 < #NonemptyCosets := by
        have hne_ne3 : #NonemptyCosets ≠ 3 :=
          not_card_three_cosets_of_isSumFree hn hA hcard hH_coatom he_not_H
        have hne_not_le2 : ¬ (#NonemptyCosets ≤ 2) := by
          intro hle2
          apply htwo
          have hsub_ex : ∃ j₁ j₂ : ZMod 5, NonemptyCosets ⊆ {j₁, j₂} := by
            have hcases : #NonemptyCosets = 0 ∨ #NonemptyCosets = 1 ∨ #NonemptyCosets = 2 := by
              omega
            rcases hcases with h0 | h1 | h2
            · refine ⟨0, 0, ?_⟩
              rw [Finset.card_eq_zero.mp h0]
              exact Finset.empty_subset _
            · obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp h1
              refine ⟨j₁, j₁, ?_⟩
              rw [hj₁]
              simp
            · obtain ⟨j₁, j₂, _, hj₁₂⟩ := Finset.card_eq_two.mp h2
              refine ⟨j₁, j₂, ?_⟩
              rw [hj₁₂]
          obtain ⟨j₁, j₂, hsub12⟩ := hsub_ex
          refine ⟨j₁ • e, j₂ • e, fun a haA ↦ ?_⟩
          obtain ⟨⟨j, h⟩, ⟨hhH, hj_eq⟩, -⟩ :=
            existsUnique_coset_decomp hn hH_coatom he_not_H a
          change h ∈ H at hhH
          change j • e + h = a at hj_eq
          have hj_mem : j ∈ NonemptyCosets := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ⟨h, ?_⟩⟩
            exact mem_cosetFiber_iff.mpr ⟨hhH, hj_eq.symm ▸ haA⟩
          rcases Finset.mem_insert.mp (hsub12 hj_mem) with rfl | hj2
          · left
            rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
            have : -(j • e) + a = h := by rw [← hj_eq]; abel
            rw [this]
            exact hhH
          · rw [Finset.mem_singleton] at hj2
            subst hj2
            right
            rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
            have : -(j • e) + a = h := by rw [← hj_eq]; abel
            rw [this]
            exact hhH
        omega
      have hno_half : ∀ j : ZMod 5, 2 * #(cosetFiber A H e j) < 5 ^ (n - 1) := by
        intro j
        by_contra hge
        push Not at hge
        have hgt : 5 ^ (n - 1) < 2 * #(cosetFiber A H e j) := by
          refine lt_of_le_of_ne hge fun heq ↦ ?_
          have hodd : Odd (5 ^ (n - 1)) := Odd.pow (by decide)
          have heven : Even (2 * #(cosetFiber A H e j)) := even_two_mul _
          rw [← heq] at heven
          exact (Nat.not_even_iff_odd.mpr hodd) heven
        have hle3 := card_nonempty_cosets_le_three_of_exists_gt_half hn hA hH_coatom e ⟨j, hgt⟩
        change #NonemptyCosets ≤ 3 at hle3
        omega
      have hrich1 := card_rich_cosets_le_one hn hA hcard hH_coatom he_not_H hno_half
      change #{i | 2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e i)} ≤ 1 at hrich1
      let α : ℝ := (#A : ℝ) / (5 ^ n : ℝ)
      let f : ZMod 5 → ℝ := fun j ↦ (#(cosetFiber A H e j) : ℝ) / (5 ^ (n - 1) : ℝ)
      have h5pow_n : (5 : ℝ) ^ n = 5 * (5 : ℝ) ^ (n - 1) := by
        have hsub1 : (n - 1) + 1 = n := by omega
        calc (5 : ℝ) ^ n = (5 : ℝ) ^ ((n - 1) + 1) := by rw [hsub1]
          _ = 5 * (5 : ℝ) ^ (n - 1) := pow_succ' (5 : ℝ) (n - 1)
      have h5pos : (0 : ℝ) < (5 : ℝ) ^ (n - 1) := by positivity
      have hα_gt : 3 / 10 < α := by
        have hcardR : (3 : ℝ) * (5 : ℝ) ^ (n - 1) < 2 * (#A : ℝ) := by exact_mod_cast hcard
        simp only [α]
        rw [h5pow_n, lt_div_iff₀ (by positivity)]
        linarith
      have hα_lt : α < 1 := by
        simp only [α]
        rw [div_lt_one (by positivity)]
        exact_mod_cast hA_lt
      have hf_nonneg : ∀ j : ZMod 5, 0 ≤ f j := fun j ↦ by simp only [f]; positivity
      have hf_le_half : ∀ j : ZMod 5, f j ≤ 1 / 2 := by
        intro j
        have hj : 2 * (#(cosetFiber A H e j) : ℝ) ≤ (5 : ℝ) ^ (n - 1) := by
          exact_mod_cast le_of_lt (hno_half j)
        simp only [f]
        rw [div_le_iff₀ h5pos]
        linarith
      have hf_sum : f 0 + f 1 + f 2 + f 3 + f 4 = 5 * α := by
        have htot : (#(cosetFiber A H e 0) : ℝ) + (#(cosetFiber A H e 1) : ℝ) +
            (#(cosetFiber A H e 2) : ℝ) + (#(cosetFiber A H e 3) : ℝ) +
            (#(cosetFiber A H e 4) : ℝ) = (#A : ℝ) := by
          have hnat : (#A : ℝ) = ∑ j : ZMod 5, (#(cosetFiber A H e j) : ℝ) := by
            exact_mod_cast (sum_card_cosetFiber hn A hH_coatom he_not_H).symm
          rw [hnat, sum_zmod_five]
        simp only [f, α, h5pow_n]
        field_simp [ne_of_gt h5pos]
        linarith
      have hs2_le : f 2 + f 3 ≤ 9 / 10 := by
        by_cases h2_rich : 2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e 2)
        · have h3_not_rich : ¬ (2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e 3)) := by
            intro h3_rich
            have hsub23 : ({2, 3} : Finset (ZMod 5)) ⊆
                Finset.univ.filter fun i : ZMod 5 ↦
                  2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e i) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_filter]
              rcases hx with rfl | rfl
              · exact ⟨Finset.mem_univ _, h2_rich⟩
              · exact ⟨Finset.mem_univ _, h3_rich⟩
            have hcard23 : #({2, 3} : Finset (ZMod 5)) = 2 := by decide
            have hle := Finset.card_le_card hsub23
            omega
          have hf3_le : f 3 ≤ 2 / 5 := by
            have hj : 5 * (#(cosetFiber A H e 3) : ℝ) ≤ 2 * (5 : ℝ) ^ (n - 1) := by
              exact_mod_cast not_lt.mp h3_not_rich
            simp only [f]
            rw [div_le_iff₀ h5pos]
            linarith
          linarith [hf_le_half 2]
        · have hf2_le : f 2 ≤ 2 / 5 := by
            have hj : 5 * (#(cosetFiber A H e 2) : ℝ) ≤ 2 * (5 : ℝ) ^ (n - 1) := by
              exact_mod_cast not_lt.mp h2_rich
            simp only [f]
            rw [div_le_iff₀ h5pos]
            linarith
          linarith [hf_le_half 3]
      let c1 : ℝ := (Real.sqrt 5 - 1) / 4
      let c2 : ℝ := -(Real.sqrt 5 + 1) / 4
      have hc1_lt1 : c1 < 1 := by
        have : Real.sqrt 5 < 5 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        dsimp only [c1]
        linarith
      have hc2_lt_c1 : c2 < c1 := by
        have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [c1, c2]
        linarith
      have hbound1 : -5 * α ^ 2 / (1 - α) ≥
          f 0 + (f 1 + f 4) * c1 + (f 2 + f 3) * c2 := by
        have hre_scaled : 5 * (fourierCoeff A r).re ≤ -5 * α ^ 2 / (1 - α) := by
          have : -5 * α ^ 2 / (1 - α) = 5 * (-α ^ 2 / (1 - α)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hr_re (by norm_num)
        change 5 * (fourierCoeff A r).re =
          f 0 + (f 1 + f 4) * c1 + (f 2 + f 3) * c2 at hre_formula
        linarith
      have hbound2 :
          (5 * α - 9 / 10) * c1 + (9 / 10) * c2 ≤
            f 0 + (f 1 + f 4) * c1 + (f 2 + f 3) * c2 := by
        have hs1 : f 1 + f 4 = 5 * α - f 0 - (f 2 + f 3) := by linarith
        have hstep1 : (f 2 + f 3 - 9 / 10) * c1 ≤ (f 2 + f 3 - 9 / 10) * c2 :=
          mul_le_mul_of_nonpos_left (le_of_lt hc2_lt_c1) (by linarith)
        have hstep2 : 0 ≤ f 0 * (1 - c1) := mul_nonneg (hf_nonneg 0) (by linarith)
        calc (5 * α - 9 / 10) * c1 + (9 / 10) * c2
            ≤ f 0 * (1 - c1) + (5 * α - 9 / 10) * c1 + (9 / 10) * c2 := by linarith
          _ = f 0 + (5 * α - f 0 - (f 2 + f 3)) * c1 +
                (f 2 + f 3 - 9 / 10) * c1 + (9 / 10) * c2 := by ring
          _ ≤ f 0 + (5 * α - f 0 - (f 2 + f 3)) * c1 +
                (f 2 + f 3 - 9 / 10) * c2 + (9 / 10) * c2 := by linarith
          _ = f 0 + (f 1 + f 4) * c1 + (f 2 + f 3) * c2 := by rw [hs1]; ring
      have hcontra := real_trig_contradiction (le_of_lt hα_gt) hα_lt
      change -5 * α ^ 2 / (1 - α) < (5 * α - 9 / 10) * c1 + (9 / 10) * c2 at hcontra
      linarith

/-- Abstract form of **Theorem 3** of `arXiv:2301.06750v2`
(`main.tex`, lines 66–68):
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is a sum-free set of size
`|A| > (3 / 2) * 5 ^ (n - 1)`. Then there exist a proper subgroup `H < Fin n → ZMod 5` of
cardinality `Nat.card H = 5 ^ (n - 1)` and an element `e ∉ H` such that
`A ⊆ (e + H) ∪ (-e + H)`. -/
theorem exists_coset_union_neg_of_isSumFree_card {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A) :
    ∃ H : AddSubgroup (Fin n → ZMod 5), H ≠ ⊤ ∧ Nat.card H = 5 ^ (n - 1) ∧
      ∃ e : Fin n → ZMod 5, e ∉ H ∧
        (A : Set (Fin n → ZMod 5)) ⊆
          (e +ᵥ (H : Set (Fin n → ZMod 5))) ∪ ((-e) +ᵥ (H : Set (Fin n → ZMod 5))) := by
  obtain ⟨H, hH_top, e, he, hsub⟩ := exists_coset_union_neg_of_isSumFree hn hA hcard
  have hncard_H : (H : Set (Fin n → ZMod 5)).ncard = Nat.card H := Set.ncard_def _
  have hvadd_card : ∀ x : Fin n → ZMod 5,
      (x +ᵥ (H : Set (Fin n → ZMod 5))).ncard = Nat.card H := by
    intro x
    change ((fun y ↦ x + y) '' (H : Set (Fin n → ZMod 5))).ncard = Nat.card H
    rw [Set.ncard_image_of_injective _ (add_right_injective x), hncard_H]
  have hA_le : #A ≤ 2 * Nat.card H := by
    let Hset : Set (Fin n → ZMod 5) := (H : Set (Fin n → ZMod 5))
    calc #A = (A : Set (Fin n → ZMod 5)).ncard := (Set.ncard_coe_finset A).symm
      _ ≤ ((e +ᵥ Hset) ∪ ((-e) +ᵥ Hset)).ncard := Set.ncard_le_ncard hsub
      _ ≤ (e +ᵥ Hset).ncard + ((-e) +ᵥ Hset).ncard := Set.ncard_union_le _ _
      _ = 2 * Nat.card H := by rw [hvadd_card e, hvadd_card (-e), two_mul]
  obtain ⟨k, hkn, hcardH⟩ := natCard_addSubgroup_eq_five_pow H
  have hk_ne : k ≠ n := by
    intro hkn'
    apply hH_top
    have hlag : Nat.card H * H.index = Nat.card (Fin n → ZMod 5) := H.card_mul_index
    have hV : Nat.card (Fin n → ZMod 5) = 5 ^ n := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [hcardH, hkn', hV] at hlag
    have hidx : H.index = 1 :=
      Nat.mul_left_cancel (by positivity : 0 < 5 ^ n) (hlag.trans (mul_one _).symm)
    exact AddSubgroup.index_eq_one.mp hidx
  have hk_eq : k = n - 1 := by
    by_contra hk_ne1
    have hk_le2 : k ≤ n - 2 := by omega
    have hn2 : 2 ≤ n := by omega
    have hcard_le : Nat.card H ≤ 5 ^ (n - 2) := by
      rw [hcardH]
      exact Nat.pow_le_pow_right (by norm_num) hk_le2
    have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega
  exact ⟨H, hH_top, hcardH.trans (congrArg (5 ^ ·) hk_eq), e, he, hsub⟩

/-- `Set` form of **Theorem 3** of `arXiv:2301.06750v2`:
Let `n ≥ 1` and suppose `A : Set (Fin n → ZMod 5)` is a sum-free set with
`3 * 5 ^ (n - 1) < 2 * A.ncard`. Then there exist a proper subgroup `H < Fin n → ZMod 5` of
cardinality `Nat.card H = 5 ^ (n - 1)` and an element `e ∉ H` such that
`A ⊆ (e + H) ∪ (-e + H)`. -/
theorem exists_coset_union_neg_of_isSumFree_set {n : ℕ} (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : Set.IsSumFree A)
    (hcard : 3 * 5 ^ (n - 1) < 2 * A.ncard) :
    ∃ H : AddSubgroup (Fin n → ZMod 5), H ≠ ⊤ ∧ Nat.card H = 5 ^ (n - 1) ∧
      ∃ e : Fin n → ZMod 5, e ∉ H ∧
        A ⊆ (e +ᵥ (H : Set (Fin n → ZMod 5))) ∪ ((-e) +ᵥ (H : Set (Fin n → ZMod 5))) := by
  classical
  have hcoe : (A.toFinset : Set (Fin n → ZMod 5)) = A := Set.coe_toFinset A
  have hA' : Set.IsSumFree (A.toFinset : Set (Fin n → ZMod 5)) := by rwa [hcoe]
  have hcard' : 3 * 5 ^ (n - 1) < 2 * #A.toFinset := by
    rwa [← Set.ncard_coe_finset A.toFinset, hcoe]
  obtain ⟨H, hH_top, hH_card, e, heH, hsub⟩ :=
    exists_coset_union_neg_of_isSumFree_card hn hA' hcard'
  rw [hcoe] at hsub
  exact ⟨H, hH_top, hH_card, e, heH, hsub⟩

/-- Non-vacuity witness for **Theorem 3**:
In `Fin 2 → ZMod 5`, the 10-element union of cosets `{x | x 0 = 1 ∨ x 0 = 4}` is sum-free and
satisfies `3 * 5 ^ (2 - 1) < 2 * #A` (`15 < 20`), jointly inhabiting all hypotheses of
`exists_coset_union_neg_of_isSumFree`. -/
theorem exists_nonvacuous_main_theorem :
    ∃ (A : Finset (Fin 2 → ZMod 5)),
      Set.IsSumFree (A : Set (Fin 2 → ZMod 5)) ∧
      3 * 5 ^ (2 - 1) < 2 * #A ∧
      ∃ H : AddSubgroup (Fin 2 → ZMod 5), H ≠ ⊤ ∧
        ∃ e : Fin 2 → ZMod 5, e ∉ H ∧
          (A : Set (Fin 2 → ZMod 5)) ⊆
            (e +ᵥ (H : Set (Fin 2 → ZMod 5))) ∪ ((-e) +ᵥ (H : Set (Fin 2 → ZMod 5))) := by
  let A : Finset (Fin 2 → ZMod 5) := Finset.univ.filter fun x ↦ x 0 = 1 ∨ x 0 = 4
  have hA : Set.IsSumFree (A : Set (Fin 2 → ZMod 5)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hxy with hxy | hxy <;>
      (simp only [Pi.add_apply, hx, hy] at hxy; revert hxy; decide)
  have hcard : 3 * 5 ^ (2 - 1) < 2 * #A := by
    have hA10 : #A = 10 := by decide
    omega
  exact ⟨A, hA, hcard, exists_coset_union_neg_of_isSumFree (by decide : 1 ≤ 2) hA hcard⟩

end MainTheorem

end Papers.arxiv_2301_06750
