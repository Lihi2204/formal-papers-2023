module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Algebra.Polynomial
public import Papers.arxiv_2306_10655.ProductFormula

import Papers.arxiv_2306_10655.GrowthBounds
import Papers.arxiv_2306_10655.SuperExponentialBridge
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Endpoint Polynomial Coefficients of `(1 - α)^m * γ^(m - 1) * fCoeff` (`arXiv:2306.10655v4`)

Formalization of Remark 2.2 (lines 335--342) from N. S. Witte, *An Infinite Product of the
Incomplete Beta Function-type Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v4`):

For `m ≥ 3` and `γ ≠ 0`, `(1 - α)^m * γ^(m - 1) * fCoeff α γ m` is represented for all `α ≠ 1` by
a univariate polynomial `Q : Polynomial ℝ` in `α` of degree at most `m - 1` whose constant, linear,
quadratic, and degree-`(m - 1)` coefficients match Eq. (2.11):
- `Q.coeff 0 = 0`,
- `Q.coeff 1 = (-1)^(m - 1)`,
- `Q.coeff 2 = (-1)^(m - 1) * ((1 / 2) * (2^m - 2m)
    + (1 / 4) * (2^(m + 1) - 2m - 3 - (-1)^m) * γ)`,
- `Q.coeff (m - 1) = (-1)^(m - 1) * ((1 + γ)^(m - 1) - γ^(m - 1))`.

## Main declarations

- `exists_poly_one_sub_pow_mul_fCoeff`:
  univariate polynomial representation and exact endpoint coefficients (`0`, `1`, `2`, `m - 1`) of
  `(1 - α)^m * γ^(m - 1) * fCoeff α γ m` for `m ≥ 3` and `γ ≠ 0`.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v4`):
- Remark 2.2 (lines 335--342, Eq. (2.11)): `exists_poly_one_sub_pow_mul_fCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Filter
open scoped Topology

private lemma ascPochhammer_eval_real_eq_prod (l : ℕ) (γ : ℝ) :
    (ascPochhammer ℝ l).eval γ = ∏ j ∈ Finset.range l, (γ + (j : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma tendsto_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def ModCubed (g : ℝ → ℝ) (c₀ c₁ c₂ : ℝ) : Prop :=
  ∃ R : Polynomial ℝ, ∃ N : ℕ, ∀ {α : ℝ}, α ≠ 1 →
    g α = c₀ + c₁ * α + c₂ * α ^ 2 + α ^ 3 / (1 - α) ^ N * R.eval α

private lemma ModCubed.const (c : ℝ) : ModCubed (fun _ ↦ c) c 0 0 :=
  ⟨0, 0, fun _ ↦ by simp⟩

private lemma ModCubed.add {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : ModCubed f a₀ a₁ a₂) (hg : ModCubed g b₀ b₁ b₂) :
    ModCubed (fun α ↦ f α + g α) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  obtain ⟨R₁, N₁, h₁⟩ := hf; obtain ⟨R₂, N₂, h₂⟩ := hg
  refine ⟨R₁ * (1 - Polynomial.X) ^ N₂ + R₂ * (1 - Polynomial.X) ^ N₁, N₁ + N₂, fun {α} hα ↦ ?_⟩
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only; rw [h₁ hα, h₂ hα, pow_add]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  field_simp [pow_ne_zero N₁ h1α, pow_ne_zero N₂ h1α]; ring

private lemma ModCubed.neg {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : ModCubed f a₀ a₁ a₂) :
    ModCubed (fun α ↦ -f α) (-a₀) (-a₁) (-a₂) := by
  obtain ⟨R, N, h⟩ := hf
  exact ⟨-R, N, fun {α} hα ↦ by dsimp only; rw [h hα, Polynomial.eval_neg]; ring⟩

private lemma ModCubed.sub {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : ModCubed f a₀ a₁ a₂) (hg : ModCubed g b₀ b₁ b₂) :
    ModCubed (fun α ↦ f α - g α) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma ModCubed.smul (c : ℝ) {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : ModCubed f a₀ a₁ a₂) :
    ModCubed (fun α ↦ c * f α) (c * a₀) (c * a₁) (c * a₂) := by
  obtain ⟨R, N, h⟩ := hf
  exact ⟨Polynomial.C c * R, N, fun {α} hα ↦ by dsimp only; rw [h hα]; simp; ring⟩

private lemma ModCubed.mul {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : ModCubed f a₀ a₁ a₂) (hg : ModCubed g b₀ b₁ b₂) :
    ModCubed (fun α ↦ f α * g α) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀)
      (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
  obtain ⟨R₁, N₁, h₁⟩ := hf; obtain ⟨R₂, N₂, h₂⟩ := hg
  let P₁ : Polynomial ℝ := Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
    Polynomial.C a₂ * Polynomial.X ^ 2
  let P₂ : Polynomial ℝ := Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X +
    Polynomial.C b₂ * Polynomial.X ^ 2
  refine ⟨(Polynomial.C (a₁ * b₂ + a₂ * b₁) + Polynomial.C (a₂ * b₂) * Polynomial.X) *
      (1 - Polynomial.X) ^ (N₁ + N₂) + P₁ * R₂ * (1 - Polynomial.X) ^ N₁ +
      P₂ * R₁ * (1 - Polynomial.X) ^ N₂ + Polynomial.X ^ 3 * R₁ * R₂,
    N₁ + N₂, fun {α} hα ↦ ?_⟩
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only; rw [h₁ hα, h₂ hα, pow_add]
  simp only [P₁, P₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  field_simp [pow_ne_zero N₁ h1α, pow_ne_zero N₂ h1α]; ring

private lemma ModCubed.pow_zero {f : ℝ → ℝ} {a₁ a₂ : ℝ} (hf : ModCubed f 0 a₁ a₂) (d : ℕ) :
    ModCubed (fun α ↦ (f α) ^ d) (if d = 0 then 1 else 0)
      (if d = 1 then a₁ else 0)
      (if d = 1 then a₂ else if d = 2 then a₁ ^ 2 else 0) := by
  induction d with
  | zero => simpa using ModCubed.const 1
  | succ d ih =>
    rcases d with _ | _ | d
    · simpa using hf
    · simpa [sq] using hf.mul hf
    · simpa [pow_succ] using ih.mul hf

private lemma ModCubed.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (c₀ c₁ c₂ : ι → ℝ) (h : ∀ i ∈ s, ModCubed (f i) (c₀ i) (c₁ i) (c₂ i)) :
    ModCubed (fun α ↦ ∑ i ∈ s, f i α) (∑ i ∈ s, c₀ i) (∑ i ∈ s, c₁ i) (∑ i ∈ s, c₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ModCubed.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma stirlingSecond_two_right_real {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingSecond n 2 : ℝ) = (2 : ℝ) ^ (n - 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.stirlingSecond_eq_zero_of_lt (by decide : 1 < 2)]; simp
  | succ k hk ih =>
    have hrec : (Nat.stirlingSecond (k + 1) 2 : ℝ) =
        2 * (Nat.stirlingSecond k 2 : ℝ) + (Nat.stirlingSecond k 1 : ℝ) := by
      exact_mod_cast Nat.stirlingSecond_succ_succ k 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hrec, ih, Nat.stirlingSecond_one_right, Nat.cast_one]
    simp only [Nat.succ_sub_one]; rw [pow_succ']; ring

private lemma modCubed_tCoeff {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    ModCubed (fun α ↦ tCoeff α γ n) (if n = 0 then 1 else 0)
      (if n = 0 then 0 else (-1 : ℝ) ^ n * (γ ^ (n - 1))⁻¹)
      (if n = 0 then 0
        else (-1 : ℝ) ^ n * (γ ^ (n - 1))⁻¹ *
          ((2 : ℝ) ^ (n - 1) + ((2 : ℝ) ^ (n - 1) - 1) * γ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using ModCubed.const 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
  have hu : ModCubed (fun α ↦ α / (1 - α)) 0 1 1 := ⟨1, 1, fun {α} hα ↦ by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
    dsimp only; rw [Polynomial.eval_one, pow_one]; field_simp [h1α]; ring⟩
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ModCubed (fun α ↦ (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
          (ascPochhammer ℝ (k + 1)).eval γ * (α / (1 - α)) ^ (k + 1)) 0
        (if k = 0 then γ else 0)
        (if k = 0 then γ else if k = 1 then ((2 : ℝ) ^ m - 1) * γ * (γ + 1) else 0) := by
    intro k hk
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    have hp := (hu.pow_zero (k + 1)).smul
      ((Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * (ascPochhammer ℝ (k + 1)).eval γ)
    rcases k with _ | _ | k
    · simpa [Nat.stirlingSecond_one_right] using hp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨R, N, hR⟩ := hp
      refine ⟨R, N, fun {α} hα ↦ ?_⟩
      simpa [stirlingSecond_two_right_real (by omega : 1 ≤ j + 2), ascPochhammer_succ_eval,
        mul_assoc] using hR hα
    · simpa using hp
  obtain ⟨R, N, hR⟩ := (ModCubed.finset_sum (Finset.range (m + 1)) _ _ _ _ hterm).smul
    ((-1 : ℝ) ^ (m + 1) * (γ ^ (m + 1))⁻¹)
  refine ⟨R, N, fun {α} hα ↦ ?_⟩
  have ht_eq : tCoeff α γ (m + 1) = (-1 : ℝ) ^ (m + 1) * (γ ^ (m + 1))⁻¹ *
      ∑ k ∈ Finset.range (m + 1), (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
        (ascPochhammer ℝ (k + 1)).eval γ * (α / (1 - α)) ^ (k + 1) := by
    rw [tCoeff_def, Finset.sum_range_succ']; simp [Nat.stirlingSecond_succ_zero]
  dsimp only; change tCoeff α γ (m + 1) = _
  rw [ht_eq]
  have hR' := hR hα; dsimp only at hR'; rw [hR']
  have hs1 : (∑ k ∈ Finset.range (m + 1), if k = 0 then γ else 0) = γ := by
    simp [Finset.sum_ite_eq']
  have hs2 : (∑ k ∈ Finset.range (m + 1),
      if k = 0 then γ else if k = 1 then ((2 : ℝ) ^ m - 1) * γ * (γ + 1) else 0) =
      γ + ((2 : ℝ) ^ m - 1) * γ * (γ + 1) := by
    rcases m with _ | j
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [Finset.sum_eq_zero]; ring
  rw [Finset.sum_const_zero, hs1, hs2, mul_zero, pow_succ γ m]
  field_simp [pow_ne_zero m hγ, hγ]; ring

private lemma sum_Icc_cast_real (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ u ihu =>
    have htop : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [htop, Finset.sum_insert (by simp), ihu]; push_cast; ring

private lemma modCubed_dCoeff {γ : ℝ} (hγ : γ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ModCubed (fun α ↦ dCoeff α γ m) 0
      ((m : ℝ) * (-1 : ℝ) ^ (m - 1) * (γ ^ (m - 1))⁻¹)
      ((-1 : ℝ) ^ (m - 1) * (γ ^ (m - 1))⁻¹ *
        ((m : ℝ) * (2 : ℝ) ^ (m - 1) +
          ((m : ℝ) * ((2 : ℝ) ^ (m - 1) - 1) - (m : ℝ) * ((m : ℝ) - 1) / 2) * γ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_sub_one]
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        ModCubed (fun α ↦ tCoeff α γ (k + 1 - j) * dCoeff α γ j) 0 0
          ((j : ℝ) * (-1 : ℝ) ^ k * (γ ^ (k - 1))⁻¹) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      obtain ⟨R, N, hR⟩ := (modCubed_tCoeff hγ (k + 1 - j)).mul (ih j (by omega) hj1)
      refine ⟨R, N, fun {α} hα ↦ ?_⟩
      have hR' := hR hα; dsimp only at hR' ⊢; rw [hR']
      simp only [show k + 1 - j ≠ 0 by omega, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      have hsign : (-1 : ℝ) ^ (k + 1 - j) * (-1 : ℝ) ^ (j - 1) = (-1 : ℝ) ^ k := by
        rw [← pow_add, show k + 1 - j + (j - 1) = k by omega]
      have hpow : (γ ^ (k + 1 - j - 1))⁻¹ * (γ ^ (j - 1))⁻¹ = (γ ^ (k - 1))⁻¹ := by
        rw [← mul_inv, ← pow_add, show k + 1 - j - 1 + (j - 1) = k - 1 by omega]
      have hc : (-1 : ℝ) ^ (k + 1 - j) * (γ ^ (k + 1 - j - 1))⁻¹ *
          ((j : ℝ) * (-1 : ℝ) ^ (j - 1) * (γ ^ (j - 1))⁻¹) =
          (j : ℝ) * (-1 : ℝ) ^ k * (γ ^ (k - 1))⁻¹ := by
        calc
          _ = (j : ℝ) * ((-1 : ℝ) ^ (k + 1 - j) * (-1 : ℝ) ^ (j - 1)) *
                ((γ ^ (k + 1 - j - 1))⁻¹ * (γ ^ (j - 1))⁻¹) := by ring
          _ = _ := by rw [hsign, hpow]
      rw [hc]
    have hsum := ModCubed.finset_sum (Finset.Icc 1 k) _ _ _ _ hterm
    have ht := (modCubed_tCoeff hγ (k + 1)).smul ((k + 1 : ℕ) : ℝ)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero] at ht
    obtain ⟨R, N, hR⟩ := hsum.neg.sub ht
    refine ⟨R, N, fun {α} hα ↦ ?_⟩
    dsimp only; change dCoeff α γ (k + 1) = _
    have hR' := hR hα; dsimp only at hR'
    have hrec : dCoeff α γ (k + 1) =
        -∑ j ∈ Finset.Icc 1 k, tCoeff α γ (k + 1 - j) * dCoeff α γ j -
          ((k + 1 : ℕ) : ℝ) * tCoeff α γ (k + 1) := by
      simpa [Nat.add_sub_cancel] using dCoeff_recur α γ (Nat.succ_pos k)
    rw [hrec, hR']
    have htri : (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (-1 : ℝ) ^ k * (γ ^ (k - 1))⁻¹) =
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * (-1 : ℝ) ^ k * (γ ^ (k - 1))⁻¹ := by
      have h1 : ∀ j : ℕ, (j : ℝ) * (-1 : ℝ) ^ k * (γ ^ (k - 1))⁻¹ =
          (j : ℝ) * ((-1 : ℝ) ^ k * (γ ^ (k - 1))⁻¹) := fun _ ↦ by ring
      simp_rw [h1, ← Finset.sum_mul, sum_Icc_cast_real k]; ring
    simp only [Finset.sum_const_zero, neg_zero, zero_sub]
    rw [htri]
    have hneg_pow : -(((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (k + 1) * (γ ^ k)⁻¹)) =
        ((k + 1 : ℕ) : ℝ) * (-1 : ℝ) ^ k * (γ ^ k)⁻¹ := by rw [pow_succ (-1 : ℝ) k]; ring
    rw [hneg_pow]
    congr 1; congr 1
    rcases k with _ | j
    · simp
    · simp only [Nat.succ_sub_one]
      rw [pow_succ (-1 : ℝ) (j + 1), pow_succ γ j]
      field_simp [pow_ne_zero j hγ, hγ]; push_cast; ring

private lemma modCubed_fCoeff {γ : ℝ} (hγ : γ ≠ 0) (m : ℕ) :
    ModCubed (fun α ↦ fCoeff α γ m) (if m = 0 then 1 else 0)
      (if m = 0 then 0 else (-1 : ℝ) ^ (m - 1) * (γ ^ (m - 1))⁻¹)
      (if m = 0 then 0
        else (-1 : ℝ) ^ (m - 1) * (γ ^ (m - 1))⁻¹ *
          ((1 / 2 : ℝ) * (2 : ℝ) ^ m +
            (1 / 4 : ℝ) * ((2 : ℝ) ^ (m + 1) - 2 * (m : ℝ) - 3 - (-1 : ℝ) ^ m) * γ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simpa using ModCubed.const 1
    · refine ⟨1, 1, fun {α} hα ↦ ?_⟩
      have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
      dsimp only
      change fCoeff α γ 1 = _
      rw [show fCoeff α γ 1 = α / (1 - α) by
        apply mul_left_cancel₀ h1α; rw [fCoeff_one hα hγ, mul_div_cancel₀ _ h1α]]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, pow_zero, inv_one, mul_one,
        pow_one, Polynomial.eval_one]
      field_simp [h1α]; ring
    · change ModCubed (fun α ↦ fCoeff α γ (k + 2)) _ _ _
      simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega]
      have hdiv : ∀ p ∈ (k + 2).divisors.erase (k + 2),
          ModCubed (fun α ↦ (p : ℝ) * (-fCoeff α γ p) ^ ((k + 2) / p)) 0 0
            (if k + 2 = 2 * p then (p : ℝ) * (γ ^ k)⁻¹ else 0) := by
        intro p hp
        obtain ⟨hp_ne, hp_div⟩ := Finset.mem_erase.mp hp
        obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hp_div
        have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hplt : p < k + 2 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hp_ne
        have hq2 : 2 ≤ (k + 2) / p := by
          have hmul := Nat.div_mul_cancel hdvd
          by_contra hlt
          rcases Nat.eq_zero_or_pos ((k + 2) / p) with h0 | hpos
          · rw [h0, zero_mul] at hmul; omega
          · have h1 : (k + 2) / p = 1 := by omega
            rw [h1, one_mul] at hmul; exact hp_ne hmul
        have hp_mc := (ih p hplt).neg
        simp only [show p ≠ 0 by omega, ↓reduceIte, neg_zero] at hp_mc
        have hpow := (hp_mc.pow_zero ((k + 2) / p)).smul (p : ℝ)
        simp only [show (k + 2) / p ≠ 0 by omega, show (k + 2) / p ≠ 1 by omega, ↓reduceIte,
          mul_zero] at hpow
        obtain ⟨R, N, hR⟩ := hpow
        refine ⟨R, N, fun {α} hα ↦ ?_⟩
        have hR' := hR hα; dsimp only at hR' ⊢; rw [hR']
        have hiff : (k + 2) / p = 2 ↔ k + 2 = 2 * p :=
          ⟨fun h ↦ by have hm := Nat.div_mul_cancel hdvd; rw [h] at hm; omega,
           fun h ↦ by rw [h, Nat.mul_div_cancel _ (by omega : 0 < p)]⟩
        by_cases h2p : k + 2 = 2 * p
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr h2p) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2p h)]
          have hsq : (-((-1 : ℝ) ^ (p - 1) * (γ ^ (p - 1))⁻¹)) ^ 2 = (γ ^ k)⁻¹ := by
            rw [neg_sq, mul_pow, ← pow_mul, mul_comm (p - 1) 2, pow_mul,
              show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, inv_pow, ← pow_mul,
              show (p - 1) * 2 = k by omega]
          rw [hsq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) h2p),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2p), mul_zero]
      have hsum_div := ModCubed.finset_sum ((k + 2).divisors.erase (k + 2)) _ _ _ _ hdiv
      have hd := modCubed_dCoeff hγ (by omega : 1 ≤ k + 2)
      simp only [show k + 2 - 1 = k + 1 by omega] at hd
      obtain ⟨R, N, hR⟩ := (hd.add hsum_div).smul (((k + 2 : ℕ) : ℝ)⁻¹)
      refine ⟨R, N, fun {α} hα ↦ ?_⟩
      have hf_eq : fCoeff α γ (k + 2) = ((k + 2 : ℕ) : ℝ)⁻¹ *
          (dCoeff α γ (k + 2) +
            ∑ p ∈ (k + 2).divisors.erase (k + 2),
              (p : ℝ) * (-fCoeff α γ p) ^ ((k + 2) / p)) := by
        have hsub := natCast_mul_fCoeff_sub_dCoeff_eq α γ (by omega : 1 ≤ k + 2)
        have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hne
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]; linarith
      dsimp only; rw [hf_eq]
      have hR' := hR hα; dsimp only at hR'; rw [hR']
      simp only [Finset.sum_const_zero, add_zero, mul_zero]
      have hm_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc1 : ((k + 2 : ℕ) : ℝ)⁻¹ *
          (((k + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ (k + 1) * (γ ^ (k + 1))⁻¹) =
          (-1 : ℝ) ^ (k + 1) * (γ ^ (k + 1))⁻¹ := by field_simp [hm_ne]
      rw [hc1]
      congr 1; congr 1
      rcases Nat.even_or_odd (k + 2) with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hu_eq : k + 2 = 2 * u := by omega
        have hu_pos : 0 < u := by omega
        have hmem_u : u ∈ (k + 2).divisors.erase (k + 2) := by
          rw [Finset.mem_erase, Nat.mem_divisors]
          exact ⟨by omega, ⟨2, by omega⟩, by omega⟩
        have hsum_val : (∑ p ∈ (k + 2).divisors.erase (k + 2),
            if k + 2 = 2 * p then (p : ℝ) * (γ ^ k)⁻¹ else 0) = (u : ℝ) * (γ ^ k)⁻¹ := by
          rw [Finset.sum_eq_single u]
          · simp [hu_eq]
          · intro p _ hpu; rw [ite_eq_right_iff.mpr]; intro h; omega
          · intro h; exact absurd hmem_u h
        have hsign_m : (-1 : ℝ) ^ (k + 2) = 1 := by rw [hu_eq, pow_mul]; norm_num
        have hsign_k1 : (-1 : ℝ) ^ (k + 1) = -1 := by
          rw [show k + 1 = 2 * (u - 1) + 1 by omega, pow_add, pow_mul]; norm_num
        have hpow_u : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
        have hpow_u2 : (2 : ℝ) ^ (k + 2 + 1) = 4 * (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ', pow_succ']; ring
        have hm_cast : ((k + 2 : ℕ) : ℝ) = 2 * (u : ℝ) := by exact_mod_cast hu_eq
        have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
        rw [hsum_val, hsign_m, hsign_k1, hpow_u, hpow_u2, pow_succ γ k, hm_cast]
        field_simp [pow_ne_zero k hγ, hγ, hu_ne]; ring
      · have hsum_val : (∑ p ∈ (k + 2).divisors.erase (k + 2),
            if k + 2 = 2 * p then (p : ℝ) * (γ ^ k)⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hsign_m : (-1 : ℝ) ^ (k + 2) = -1 := by rw [hu, pow_add, pow_mul]; norm_num
        have hsign_k1 : (-1 : ℝ) ^ (k + 1) = 1 := by
          rw [show k + 1 = 2 * u by omega, pow_mul]; norm_num
        have hpow_u : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
        have hpow_u2 : (2 : ℝ) ^ (k + 2 + 1) = 4 * (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ', pow_succ']; ring
        rw [hsum_val, add_zero, hsign_m, hsign_k1, hpow_u, hpow_u2]
        field_simp [hm_ne, pow_ne_zero (k + 1) hγ]; ring

private lemma tendsto_poly_eval_div_pow_atTop (Q : Polynomial ℝ) (d : ℕ) (hd : Q.natDegree ≤ d) :
    Tendsto (fun α : ℝ ↦ Q.eval α / α ^ d) atTop (𝓝 (Q.coeff d)) := by
  have hsum : ∀ α : ℝ, α ≠ 0 → Q.eval α / α ^ d =
      (∑ i ∈ Finset.range d, Q.coeff i * (α⁻¹) ^ (d - i)) + Q.coeff d := fun α hα0 ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ, add_div,
      Finset.sum_div, mul_div_assoc, div_self (pow_ne_zero d hα0), mul_one]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := (Finset.mem_range.mp hi).le
    rw [inv_pow, ← div_eq_mul_inv, mul_div_assoc]; congr 1
    rw [div_eq_iff (pow_ne_zero d hα0)]
    calc
      α ^ i = (α ^ (d - i))⁻¹ * α ^ (d - i) * α ^ i := by
        rw [inv_mul_cancel₀ (pow_ne_zero (d - i) hα0), one_mul]
      _ = (α ^ (d - i))⁻¹ * α ^ d := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hid]
  have hlim0 : Tendsto (fun α : ℝ ↦ ∑ i ∈ Finset.range d, Q.coeff i * (α⁻¹) ^ (d - i))
      atTop (𝓝 0) := by
    rw [← (by simp : ∑ _i ∈ Finset.range d, (0 : ℝ) = 0)]
    refine tendsto_sum_real (Finset.range d) fun i hi ↦ ?_
    have hid : d - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simpa [zero_pow hid] using (tendsto_inv_atTop_zero.pow (d - i)).const_mul (Q.coeff i)
  have hlim := hlim0.add (tendsto_const_nhds (x := Q.coeff d))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (hsum α hα.ne').symm

private lemma tendsto_one_sub_mul_tCoeff_sub_one {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (1 - α) * (tCoeff α γ n - 1)) atTop
      (𝓝 (if n = 0 then 0 else -(((1 + γ) ^ n - γ ^ n) / γ ^ (n - 1)))) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hγ1 : γ + 1 = 0
    · obtain rfl : γ = -1 := by linarith
      have hval : -(((1 + (-1 : ℝ)) ^ (m + 1) - (-1 : ℝ) ^ (m + 1)) / (-1 : ℝ) ^ m) = -1 := by
        rw [show (1 + (-1 : ℝ)) = 0 by ring, zero_pow (Nat.succ_ne_zero m), zero_sub,
          pow_succ (-1 : ℝ) m]
        field_simp [pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)]
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have h1α : 1 - α ≠ 0 := by linarith
      rw [tCoeff_def, Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range m,
          (Nat.stirlingSecond (m + 1) (k + 2) : ℝ) *
            (ascPochhammer ℝ (k + 2)).eval (-1) * (α / (1 - α)) ^ (k + 2) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hp : (ascPochhammer ℝ (k + 2)).eval (-1 : ℝ) = 0 := by
            rw [ascPochhammer_eval_real_eq_prod]
            exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k + 2)) (by simp)
          simp [hp]
      rw [hrest, zero_add, Nat.stirlingSecond_one_right, Nat.stirlingSecond_succ_zero]
      simp only [Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, one_mul,
        ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
      have hsign : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero (m + 1) (by norm_num))
      calc
        (-1 : ℝ) = (1 - α) * ((-1 : ℝ) * (α / (1 - α)) ^ 1 - 1) := by field_simp [h1α]; ring
        _ = (1 - α) * ((-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1))⁻¹ *
              ((-1 : ℝ) * (α / (1 - α)) ^ 1) - 1) := by rw [hsign, one_mul]
    · have hcomb := ih.sub ((tendsto_tCoeff_atTop hγ1 m).const_mul ((1 + γ⁻¹) ^ m))
      have hlim_eq : (if m = 0 then 0 else -(((1 + γ) ^ m - γ ^ m) / γ ^ (m - 1))) -
          (1 + γ⁻¹) ^ m * 1 = -(((1 + γ) ^ (m + 1) - γ ^ (m + 1)) / γ ^ m) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
          rw [show (1 + γ⁻¹) ^ (k + 1) = (1 + γ) ^ (k + 1) / γ ^ (k + 1) by
            rw [← div_pow]; congr 1; field_simp [hγ]; ring,
            pow_succ γ (k + 1), pow_succ γ k, pow_succ (1 + γ) (k + 1)]
          field_simp [pow_ne_zero k hγ, hγ]; ring
      rw [hlim_eq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have h1α : 1 - α ≠ 0 := by linarith
      rw [tCoeff_recur (by linarith) hγ hγ1 (Nat.succ_pos m), Nat.succ_sub_one]
      field_simp [h1α]; ring

private lemma tendsto_one_sub_inv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun α : ℝ ↦ -(α + (-1 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).neg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
  field_simp [show 1 - α ≠ 0 by linarith, show α + (-1 : ℝ) ≠ 0 by linarith]; ring

private lemma sum_Icc_geom_diff_mul {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, ((1 + γ) ^ (n + 1 - j) - γ ^ (n + 1 - j)) / γ ^ (n - j)) *
        ((1 + γ) / γ - 1) =
      ((1 + γ) ^ (n + 1) - γ ^ (n + 1)) / γ ^ n - (1 + (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ u ihu =>
    have hIcc_u : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_u : ∑ j ∈ Finset.Icc 1 u,
          ((1 + γ) ^ (u + 2 - j) - γ ^ (u + 2 - j)) / γ ^ (u + 1 - j) =
        ((1 + γ) / γ) * (∑ j ∈ Finset.Icc 1 u,
          ((1 + γ) ^ (u + 1 - j) - γ ^ (u + 1 - j)) / γ ^ (u - j)) + (u : ℝ) := by
      have hcongr : ∑ j ∈ Finset.Icc 1 u,
            ((1 + γ) ^ (u + 2 - j) - γ ^ (u + 2 - j)) / γ ^ (u + 1 - j) =
          ∑ j ∈ Finset.Icc 1 u,
            (((1 + γ) / γ) * (((1 + γ) ^ (u + 1 - j) - γ ^ (u + 1 - j)) / γ ^ (u - j)) + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          obtain ⟨_, hju⟩ := Finset.mem_Icc.mp hj
          rw [show u + 2 - j = (u - j) + 1 + 1 by omega, show u + 1 - j = (u - j) + 1 by omega,
            pow_succ (1 + γ) (u - j + 1), pow_succ γ (u - j + 1), pow_succ γ (u - j)]
          field_simp [pow_ne_zero (u - j) hγ, hγ]; ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        show u + 1 - 1 = u by omega, nsmul_eq_mul, mul_one]
    rw [hIcc_u, Finset.sum_insert (by simp), hsplit_u,
      show u + 1 + 1 - (u + 1) = 1 by omega, show u + 1 - (u + 1) = 0 by omega,
      pow_one, pow_one, pow_zero, div_one,
      show (1 + γ - γ + ((1 + γ) / γ * (∑ j ∈ Finset.Icc 1 u,
        ((1 + γ) ^ (u + 1 - j) - γ ^ (u + 1 - j)) / γ ^ (u - j)) + (u : ℝ))) *
          ((1 + γ) / γ - 1) =
        ((1 + γ) / γ) * ((∑ j ∈ Finset.Icc 1 u,
          ((1 + γ) ^ (u + 1 - j) - γ ^ (u + 1 - j)) / γ ^ (u - j)) * ((1 + γ) / γ - 1)) +
          (1 + (u : ℝ)) * ((1 + γ) / γ - 1) by ring, ihu,
      pow_succ (1 + γ) (u + 1), pow_succ γ (u + 1), pow_succ γ u]
    field_simp [pow_ne_zero u hγ, hγ]; push_cast; ring

private lemma sum_Icc_succ_geom_diff {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, ((1 + γ) ^ (k + 1 - j) - γ ^ (k + 1 - j)) / γ ^ (k - j)) +
        (∑ j ∈ Finset.Icc 1 k, ((j : ℝ) * (((1 + γ) ^ (j - 1) - γ ^ (j - 1)) / γ ^ (j - 1)) +
          (j : ℝ))) =
      ((k + 1 : ℕ) : ℝ) * (((1 + γ) ^ (k + 1) - γ ^ (k + 1)) / γ ^ k) -
        (((k + 1 : ℕ) : ℝ) * (((1 + γ) ^ k - γ ^ k) / γ ^ k) + ((k + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hsplit : ∑ j ∈ Finset.Icc 1 n,
          ((1 + γ) ^ (n + 2 - j) - γ ^ (n + 2 - j)) / γ ^ (n + 1 - j) =
        ((1 + γ) / γ) * (∑ j ∈ Finset.Icc 1 n,
          ((1 + γ) ^ (n + 1 - j) - γ ^ (n + 1 - j)) / γ ^ (n - j)) + (n : ℝ) := by
      have hcongr : ∑ j ∈ Finset.Icc 1 n,
            ((1 + γ) ^ (n + 2 - j) - γ ^ (n + 2 - j)) / γ ^ (n + 1 - j) =
          ∑ j ∈ Finset.Icc 1 n,
            (((1 + γ) / γ) * (((1 + γ) ^ (n + 1 - j) - γ ^ (n + 1 - j)) / γ ^ (n - j)) + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          obtain ⟨_, hjn⟩ := Finset.mem_Icc.mp hj
          rw [show n + 2 - j = (n - j) + 1 + 1 by omega, show n + 1 - j = (n - j) + 1 by omega,
            pow_succ (1 + γ) (n - j + 1), pow_succ γ (n - j + 1), pow_succ γ (n - j)]
          field_simp [pow_ne_zero (n - j) hγ, hγ]; ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_one]
    rw [hIcc, Finset.sum_insert hnmem, Finset.sum_insert hnmem, hsplit,
      show n + 1 + 1 - (n + 1) = 1 by omega, show n + 1 - (n + 1) = 0 by omega,
      show n + 1 - 1 = n by omega, pow_one, pow_one, pow_zero, div_one]
    have hlhs : (1 + γ - γ + (((1 + γ) / γ) *
          (∑ j ∈ Finset.Icc 1 n, ((1 + γ) ^ (n + 1 - j) - γ ^ (n + 1 - j)) / γ ^ (n - j)) +
            (n : ℝ))) +
        (((n + 1 : ℕ) : ℝ) * (((1 + γ) ^ n - γ ^ n) / γ ^ n) + ((n + 1 : ℕ) : ℝ) +
          ∑ j ∈ Finset.Icc 1 n,
            ((j : ℝ) * (((1 + γ) ^ (j - 1) - γ ^ (j - 1)) / γ ^ (j - 1)) + (j : ℝ))) =
        ((∑ j ∈ Finset.Icc 1 n, ((1 + γ) ^ (n + 1 - j) - γ ^ (n + 1 - j)) / γ ^ (n - j)) *
            ((1 + γ) / γ - 1)) +
          ((∑ j ∈ Finset.Icc 1 n, ((1 + γ) ^ (n + 1 - j) - γ ^ (n + 1 - j)) / γ ^ (n - j)) +
            ∑ j ∈ Finset.Icc 1 n,
              ((j : ℝ) * (((1 + γ) ^ (j - 1) - γ ^ (j - 1)) / γ ^ (j - 1)) + (j : ℝ))) +
          (1 + (n : ℝ) + ((n + 1 : ℕ) : ℝ) * (((1 + γ) ^ n - γ ^ n) / γ ^ n) +
            ((n + 1 : ℕ) : ℝ)) := by ring
    rw [hlhs, ih, sum_Icc_geom_diff_mul hγ n, pow_succ (1 + γ) (n + 1), pow_succ γ (n + 1),
      pow_succ γ n]
    field_simp [pow_ne_zero n hγ, hγ]; push_cast; ring

private lemma tendsto_dCoeff_atTop {γ : ℝ} (hγ : γ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun α : ℝ ↦ dCoeff α γ m) atTop (𝓝 (-1)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hsum : Tendsto (fun α : ℝ ↦ ∑ j ∈ Finset.Icc 1 k, tCoeff α γ (k + 1 - j) * dCoeff α γ j)
        atTop (𝓝 (∑ _j ∈ Finset.Icc 1 k, (-1 : ℝ))) :=
      tendsto_sum_real (Finset.Icc 1 k) fun j hj ↦ by
        obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
        simpa using (tendsto_tCoeff_atTop hγ (k + 1 - j)).mul (ih j (by omega) hj1)
    have hcomb := hsum.neg.sub ((tendsto_tCoeff_atTop hγ (k + 1)).const_mul ((k + 1 : ℕ) : ℝ))
    have hval : -(∑ _j ∈ Finset.Icc 1 k, (-1 : ℝ)) - ((k + 1 : ℕ) : ℝ) * 1 = -1 := by
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
      push_cast; ring
    rw [hval] at hcomb
    exact hcomb.congr fun α ↦ by simpa [Nat.add_sub_cancel] using (dCoeff_recur α γ hm).symm

private lemma tendsto_one_sub_mul_dCoeff {γ : ℝ} (hγ : γ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun α : ℝ ↦ (1 - α) * (dCoeff α γ m + 1)) atTop
      (𝓝 ((m : ℝ) * (((1 + γ) ^ (m - 1) - γ ^ (m - 1)) / γ ^ (m - 1)) + (m : ℝ))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_sub_one]
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        Tendsto (fun α : ℝ ↦ (1 - α) * (tCoeff α γ (k + 1 - j) - 1) * dCoeff α γ j +
            (1 - α) * (dCoeff α γ j + 1)) atTop
          (𝓝 ((((1 + γ) ^ (k + 1 - j) - γ ^ (k + 1 - j)) / γ ^ (k - j)) +
            ((j : ℝ) * (((1 + γ) ^ (j - 1) - γ ^ (j - 1)) / γ ^ (j - 1)) + (j : ℝ)))) := by
      intro j hj
      obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      have ht := (tendsto_one_sub_mul_tCoeff_sub_one hγ (k + 1 - j)).mul
        (tendsto_dCoeff_atTop hγ hj1)
      simp only [show k + 1 - j ≠ 0 by omega, ↓reduceIte, show k + 1 - j - 1 = k - j by omega,
        mul_neg, mul_one, neg_neg] at ht
      exact ht.add (ih j (by omega) hj1)
    have hsum := tendsto_sum_real (Finset.Icc 1 k) hterm
    rw [Finset.sum_add_distrib] at hsum
    have ht_top := (tendsto_one_sub_mul_tCoeff_sub_one hγ (k + 1)).const_mul ((k + 1 : ℕ) : ℝ)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht_top
    have hcomb := hsum.neg.sub ht_top
    have hlim_eq : -((∑ j ∈ Finset.Icc 1 k,
            ((1 + γ) ^ (k + 1 - j) - γ ^ (k + 1 - j)) / γ ^ (k - j)) +
          ∑ j ∈ Finset.Icc 1 k,
            ((j : ℝ) * (((1 + γ) ^ (j - 1) - γ ^ (j - 1)) / γ ^ (j - 1)) + (j : ℝ))) -
        ((k + 1 : ℕ) : ℝ) * -(((1 + γ) ^ (k + 1) - γ ^ (k + 1)) / γ ^ k) =
        ((k + 1 : ℕ) : ℝ) * (((1 + γ) ^ k - γ ^ k) / γ ^ k) + ((k + 1 : ℕ) : ℝ) := by
      linarith [sum_Icc_succ_geom_diff hγ k]
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α _
    have hrec : dCoeff α γ (k + 1) =
        -(∑ j ∈ Finset.Icc 1 k, tCoeff α γ (k + 1 - j) * dCoeff α γ j) -
          ((k + 1 : ℕ) : ℝ) * tCoeff α γ (k + 1) := by
      simpa [Nat.add_sub_cancel] using dCoeff_recur α γ (Nat.succ_pos k)
    have hcard : ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) = (k : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one]
    have h1 : ∑ j ∈ Finset.Icc 1 k, ((1 - α) * (tCoeff α γ (k + 1 - j) - 1) * dCoeff α γ j +
          (1 - α) * (dCoeff α γ j + 1)) =
        (1 - α) * (∑ j ∈ Finset.Icc 1 k, tCoeff α γ (k + 1 - j) * dCoeff α γ j) +
          (1 - α) * ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    change -∑ i ∈ Finset.Icc 1 k,
          ((1 - α) * (tCoeff α γ (k + 1 - i) - 1) * dCoeff α γ i + (1 - α) * (dCoeff α γ i + 1)) -
        ((k + 1 : ℕ) : ℝ) * ((1 - α) * (tCoeff α γ (k + 1) - 1)) =
      (1 - α) * (dCoeff α γ (k + 1) + 1)
    rw [h1, hcard, hrec]
    push_cast; ring

private lemma tendsto_one_sub_mul_fCoeff_of_two_le {γ : ℝ} (hγ : γ ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun α : ℝ ↦ (1 - α) * fCoeff α γ m) atTop
      (𝓝 (((1 + γ) ^ (m - 1) - γ ^ (m - 1)) / γ ^ (m - 1))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hf1_eq : ∀ {α : ℝ}, α ≠ 1 → -fCoeff α γ 1 = -α / (1 - α) := fun {α} hα ↦ by
      have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
      apply mul_left_cancel₀ h1α
      have h := fCoeff_one hα hγ
      field_simp [h1α] at h ⊢; linarith
    have hf1_lim : Tendsto (fun α : ℝ ↦ -fCoeff α γ 1) atTop (𝓝 1) := by
      simpa using (tendsto_tCoeff_atTop hγ 1).congr fun α ↦ by rw [fCoeff_one_eq_tCoeff, neg_neg]
    have hf1_pow : Tendsto (fun α : ℝ ↦ (1 - α) * ((-fCoeff α γ 1) ^ m - 1)) atTop
        (𝓝 (-(m : ℝ))) := by
      have hgeom : Tendsto (fun α : ℝ ↦ -∑ i ∈ Finset.range m, (-fCoeff α γ 1) ^ i) atTop
          (𝓝 (-(m : ℝ))) := by
        have hs := (tendsto_sum_real (Finset.range m) fun i _ ↦ hf1_lim.pow i).neg
        simpa [Finset.sum_const, nsmul_eq_mul] using hs
      refine hgeom.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have h1α : 1 - α ≠ 0 := by linarith
      have hsub : (-fCoeff α γ 1) ^ m - 1 =
          (-fCoeff α γ 1 - 1) * ∑ i ∈ Finset.range m, (-fCoeff α γ 1) ^ i := by
        rw [mul_comm, geom_sum_mul]
      have hdiff : (1 - α) * (-fCoeff α γ 1 - 1) = -1 := by
        rw [hf1_eq hα.ne']; field_simp [h1α]; ring
      change -∑ i ∈ Finset.range m, (-fCoeff α γ 1) ^ i = (1 - α) * ((-fCoeff α γ 1) ^ m - 1)
      rw [hsub, ← mul_assoc, hdiff, neg_one_mul]
    let S : Finset ℕ := (m.divisors.erase m).erase 1
    have hdiv_zero : ∀ p ∈ S,
        Tendsto (fun α : ℝ ↦ (1 - α) * ((p : ℝ) * (-fCoeff α γ p) ^ (m / p))) atTop (𝓝 0) := by
      intro p hp
      obtain ⟨hp1_ne, hp_er⟩ := Finset.mem_erase.mp hp
      obtain ⟨hpm_ne, hp_div⟩ := Finset.mem_erase.mp hp_er
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hp_div
      have hp_pos : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hp2 : 2 ≤ p := by omega
      have hplt : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hpm_ne
      have hq2 : 2 ≤ m / p := by
        have hmul := Nat.div_mul_cancel hdvd
        by_contra hlt
        rcases Nat.eq_zero_or_pos (m / p) with h0 | hpos
        · rw [h0, zero_mul] at hmul; omega
        · have h1 : m / p = 1 := by omega
          rw [h1, one_mul] at hmul; exact hpm_ne hmul
      have hfp_lim : Tendsto (fun α : ℝ ↦ -fCoeff α γ p) atTop (𝓝 0) := by
        have h0 := (tendsto_one_sub_inv.mul (ih p hplt hp2)).neg
        simp only [zero_mul, neg_zero] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
        field_simp [show 1 - α ≠ 0 by linarith]
      have h1_lim := (ih p hplt hp2).neg
      have hrest_lim : Tendsto (fun α : ℝ ↦ (-fCoeff α γ p) ^ (m / p - 1)) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : m / p - 1 ≠ 0)] using hfp_lim.pow (m / p - 1)
      have hprod := (h1_lim.mul hrest_lim).const_mul (p : ℝ)
      simp only [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α _
      have hexp : m / p = 1 + (m / p - 1) := by omega
      change (p : ℝ) * (-((1 - α) * fCoeff α γ p) * (-fCoeff α γ p) ^ (m / p - 1)) =
        (1 - α) * ((p : ℝ) * (-fCoeff α γ p) ^ (m / p))
      conv_rhs => rw [hexp, pow_add, pow_one]
      ring
    have hsum_S := tendsto_sum_real S hdiv_zero
    rw [Finset.sum_const_zero] at hsum_S
    have hd_lim := tendsto_one_sub_mul_dCoeff hγ (by omega : 1 ≤ m)
    have htot := ((hd_lim.add hf1_pow).add hsum_S).const_mul ((m : ℝ)⁻¹)
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hlim_val : (m : ℝ)⁻¹ * (((m : ℝ) * (((1 + γ) ^ (m - 1) - γ ^ (m - 1)) / γ ^ (m - 1)) +
          (m : ℝ) + -(m : ℝ)) + 0) =
        ((1 + γ) ^ (m - 1) - γ ^ (m - 1)) / γ ^ (m - 1) := by field_simp [hm_ne]; ring
    rw [hlim_val] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α _
    have h1_mem : 1 ∈ m.divisors.erase m := by
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨by omega, one_dvd m, by omega⟩
    have herase : m.divisors.erase m = insert 1 S := (Finset.insert_erase h1_mem).symm
    have hsub := natCast_mul_fCoeff_sub_dCoeff_eq α γ (by omega : 1 ≤ m)
    rw [herase, Finset.sum_insert (Finset.notMem_erase 1 _), Nat.div_one, Nat.cast_one, one_mul]
      at hsub
    have hsum_mul : (1 - α) * ∑ p ∈ S, (p : ℝ) * (-fCoeff α γ p) ^ (m / p) =
        ∑ p ∈ S, (1 - α) * ((p : ℝ) * (-fCoeff α γ p) ^ (m / p)) := Finset.mul_sum ..
    apply mul_left_cancel₀ hm_ne
    calc
      (m : ℝ) * ((m : ℝ)⁻¹ * (((1 - α) * (dCoeff α γ m + 1) +
            (1 - α) * ((-fCoeff α γ 1) ^ m - 1)) +
          ∑ p ∈ S, (1 - α) * ((p : ℝ) * (-fCoeff α γ p) ^ (m / p))))
          = ((1 - α) * (dCoeff α γ m + 1) + (1 - α) * ((-fCoeff α γ 1) ^ m - 1)) +
              (1 - α) * ∑ p ∈ S, (p : ℝ) * (-fCoeff α γ p) ^ (m / p) := by
            rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, hsum_mul]
      _ = (1 - α) * (dCoeff α γ m + ((-fCoeff α γ 1) ^ m +
            ∑ p ∈ S, (p : ℝ) * (-fCoeff α γ p) ^ (m / p))) := by ring
      _ = (1 - α) * ((m : ℝ) * fCoeff α γ m) := by congr 1; linarith
      _ = (m : ℝ) * ((1 - α) * fCoeff α γ m) := by ring

/-- Univariate polynomial representation and endpoint coefficients (`0`, `1`, `2`, and `m - 1`) of
`(1 - α)^m * γ^(m - 1) * fCoeff α γ m` for `m ≥ 3` and `γ ≠ 0`. -/
theorem exists_poly_one_sub_pow_mul_fCoeff {m : ℕ} (hm : 3 ≤ m) {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ Q : Polynomial ℝ,
      Q.natDegree ≤ m - 1 ∧
      (∀ {α : ℝ}, α ≠ 1 → (1 - α) ^ m * γ ^ (m - 1) * fCoeff α γ m = Q.eval α) ∧
      Q.coeff 0 = 0 ∧
      Q.coeff 1 = (-1 : ℝ) ^ (m - 1) ∧
      Q.coeff 2 = (-1 : ℝ) ^ (m - 1) *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ m - 2 * (m : ℝ)) +
          (1 / 4 : ℝ) * ((2 : ℝ) ^ (m + 1) - 2 * (m : ℝ) - 3 - (-1 : ℝ) ^ m) * γ) ∧
      Q.coeff (m - 1) = (-1 : ℝ) ^ (m - 1) * ((1 + γ) ^ (m - 1) - γ ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨P, hdeg0, _, _, hP_eval⟩ := exists_mvPolynomial_fCoeff_succ (m := k) (by omega)
  let φ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C γ]
  let Q : Polynomial ℝ := φ (P.map (Int.castRingHom ℝ))
  have hQ_eval : ∀ {α : ℝ}, α ≠ 1 → (1 - α) ^ (k + 1) * γ ^ k * fCoeff α γ (k + 1) = Q.eval α :=
    fun {α} hα ↦ by
      rw [hP_eval hα hγ]
      dsimp only [Q, φ]
      rw [MvPolynomial.as_sum (P.map (Int.castRingHom ℝ)), MvPolynomial.eval_sum, map_sum,
        ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, MvPolynomial.eval_monomial, MvPolynomial.eval₂Hom_monomial,
        Finsupp.prod, Finsupp.prod]
      have hp1 : ∏ i ∈ d.support, (![α, γ] i) ^ d i = α ^ d 0 * γ ^ d 1 := by
        rw [Finset.prod_subset (Finset.subset_univ d.support)
            (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]),
          Fin.prod_univ_two]
        simp
      have hp2 : (∏ i ∈ d.support, (![Polynomial.X, Polynomial.C γ] i) ^ d i).eval α =
          α ^ d 0 * γ ^ d 1 := by
        rw [Finset.prod_subset (Finset.subset_univ d.support)
            (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]),
          Fin.prod_univ_two]
        simp
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hp1, hp2]
  have hQ_deg : Q.natDegree ≤ k := by
    dsimp only [Q, φ]
    rw [MvPolynomial.as_sum (P.map (Int.castRingHom ℝ)), map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
    have hdP : d ∈ P.support := MvPolynomial.support_map_subset _ P hd
    have hd0 : d 0 ≤ k := hdeg0 ▸ MvPolynomial.le_degreeOf_of_mem_support 0 hdP
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod,
      Finset.prod_subset (Finset.subset_univ d.support)
        (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_pow]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [mul_comm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le (d 0)).trans hd0)
  have hmc_pow : ModCubed (fun α ↦ (1 - α) ^ (k + 1) * γ ^ k) (γ ^ k)
      (-((k + 1 : ℕ) : ℝ) * γ ^ k)
      ((((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * γ ^ k) := by
    have hlin : ModCubed (fun α ↦ 1 - α) 1 (-1) 0 :=
      ⟨0, 0, fun _ ↦ by simp; ring⟩
    have hpow : ∀ n : ℕ, ModCubed (fun α ↦ (1 - α) ^ n) 1 (-(n : ℝ))
        ((n : ℝ) * ((n : ℝ) - 1) / 2) := fun n ↦ by
      induction n with
      | zero => simpa using ModCubed.const 1
      | succ u ihu =>
        obtain ⟨R, N, hR⟩ := ihu.mul hlin
        exact ⟨R, N, fun {α} hα ↦ by
          have h := hR hα; dsimp only at h ⊢; rw [pow_succ, h]; push_cast; ring⟩
    obtain ⟨R, N, hR⟩ := (hpow (k + 1)).smul (γ ^ k)
    refine ⟨R, N, fun {α} hα ↦ ?_⟩
    have h := hR hα; dsimp only at h ⊢
    rw [mul_comm ((1 - α) ^ (k + 1)) (γ ^ k), h]; push_cast; ring
  have hmc_f := modCubed_fCoeff hγ (k + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hmc_f
  obtain ⟨R, N, hR_prod⟩ := hmc_pow.mul hmc_f
  set c₁ : ℝ := (-1 : ℝ) ^ k
  set c₂ : ℝ := (-1 : ℝ) ^ k *
    ((1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) - 2 * ((k + 1 : ℕ) : ℝ)) +
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 2) - 2 * ((k + 1 : ℕ) : ℝ) - 3 - (-1 : ℝ) ^ (k + 1)) * γ)
  let P_lhs : Polynomial ℝ := Q * (1 - Polynomial.X) ^ N
  let P_rhs : Polynomial ℝ :=
    (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2) *
      (1 - Polynomial.X) ^ N + Polynomial.X ^ 3 * R
  have heval_eq : ∀ {α : ℝ}, α ≠ 1 → P_lhs.eval α = P_rhs.eval α := fun {α} hα ↦ by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
    have hRx := hR_prod hα; dsimp only at hRx
    rw [hQ_eval hα] at hRx
    have hc0 : γ ^ k * 0 = 0 := mul_zero _
    have hc1 : γ ^ k * (c₁ * (γ ^ k)⁻¹) + -((k + 1 : ℕ) : ℝ) * γ ^ k * 0 = c₁ := by
      dsimp [c₁]; field_simp [pow_ne_zero k hγ]; ring
    have hc2 : γ ^ k * (c₁ * (γ ^ k)⁻¹ *
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (k + 1) +
            (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 2) - 2 * ((k + 1 : ℕ) : ℝ) - 3 -
              (-1 : ℝ) ^ (k + 1)) * γ)) +
        -((k + 1 : ℕ) : ℝ) * γ ^ k * (c₁ * (γ ^ k)⁻¹) +
        (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * γ ^ k * 0 = c₂ := by
      dsimp [c₁, c₂]; field_simp [pow_ne_zero k hγ]; ring
    rw [hc0, hc1, hc2] at hRx
    dsimp [P_lhs, P_rhs]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
    rw [hRx]
    field_simp [pow_ne_zero N h1α]; ring
  have hpoly_id : P_lhs = P_rhs := by
    apply Polynomial.funext; intro α
    by_cases hα : α = 1
    · subst hα
      have hcontL : Continuous fun x : ℝ ↦ P_lhs.eval x := Polynomial.continuous P_lhs
      have hcontR : Continuous fun x : ℝ ↦ P_rhs.eval x := Polynomial.continuous P_rhs
      have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      have hL := (hcontL.tendsto 1).comp hseq
      have hR := (hcontR.tendsto 1).comp hseq
      refine tendsto_nhds_unique hL (hR.congr fun n ↦ ?_)
      have hne1 : (1 : ℝ) + (((n + 1 : ℕ) : ℝ))⁻¹ ≠ 1 := by
        have hpos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
        linarith
      exact (heval_eq hne1).symm
    · exact heval_eq hα
  let D : Polynomial ℝ := Q - (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2)
  have hD_mul : D * (1 - Polynomial.X) ^ N = Polynomial.X ^ 3 * R := by
    dsimp [D, P_lhs, P_rhs] at hpoly_id ⊢
    linear_combination hpoly_id
  have h1X_zero : ((1 - Polynomial.X : Polynomial ℝ) ^ N).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  have hXR_c0 : (Polynomial.X ^ 3 * R).coeff 0 = 0 := by
    rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
  have hXR_c1 : (Polynomial.X ^ 3 * R).coeff 1 = 0 := by
    rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
  have hXR_c2 : (Polynomial.X ^ 3 * R).coeff 2 = 0 := by
    rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
  have hD0 : D.coeff 0 = 0 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hD_mul
    rw [hXR_c0, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simpa [h1X_zero] using hc
  have hD1 : D.coeff 1 = 0 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hD_mul
    rw [hXR_c1, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one] at hc
    simpa [hD0, h1X_zero] using hc
  have hD2 : D.coeff 2 = 0 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hD_mul
    rw [hXR_c2, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc
    simpa [hD0, hD1, h1X_zero] using hc
  have hQ0 : Q.coeff 0 = 0 := by
    simpa [D] using hD0
  have hQ1 : Q.coeff 1 = c₁ := by
    dsimp [D] at hD1
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_X_pow, mul_one,
      show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, add_zero] at hD1
    linarith
  have hQ2 : Q.coeff 2 = c₂ := by
    dsimp [D] at hD2
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_add, mul_one] at hD2
    linarith
  have hQk : Q.coeff k = (-1 : ℝ) ^ k * ((1 + γ) ^ k - γ ^ k) := by
    have hlimQ := tendsto_poly_eval_div_pow_atTop Q k hQ_deg
    have hratio : Tendsto (fun α : ℝ ↦ (1 - α) / α) atTop (𝓝 (-1)) := by
      have h : Tendsto (fun α : ℝ ↦ α⁻¹ - 1) atTop (𝓝 (0 - 1)) :=
        tendsto_inv_atTop_zero.sub tendsto_const_nhds
      rw [zero_sub] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      field_simp [hα.ne']
    have hlim_rhs := ((hratio.pow k).mul (tendsto_const_nhds (x := γ ^ k))).mul
      (tendsto_one_sub_mul_fCoeff_of_two_le hγ (by omega : 2 ≤ k + 1))
    simp only [Nat.add_sub_cancel] at hlim_rhs
    have hval : ((-1 : ℝ) ^ k * γ ^ k) * (((1 + γ) ^ k - γ ^ k) / γ ^ k) =
        (-1 : ℝ) ^ k * ((1 + γ) ^ k - γ ^ k) := by
      field_simp [pow_ne_zero k hγ]
    rw [hval] at hlim_rhs
    refine tendsto_nhds_unique hlimQ (hlim_rhs.congr' ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα0 : α ≠ 0 := by linarith
    change ((1 - α) / α) ^ k * γ ^ k * ((1 - α) * fCoeff α γ (k + 1)) = Q.eval α / α ^ k
    rw [← hQ_eval hα.ne', pow_succ (1 - α) k, div_pow]
    field_simp [pow_ne_zero k hα0]
  refine ⟨Q, ?_, hQ_eval, hQ0, ?_, ?_, ?_⟩
  · simpa using hQ_deg
  · simpa [c₁] using hQ1
  · simpa [c₂] using hQ2
  · simpa using hQk

end Papers.arxiv_2306_10655
