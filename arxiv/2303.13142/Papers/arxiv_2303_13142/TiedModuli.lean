module

/- Source paper attribution (adapted work):
   Adapted from M. M. Chernyavskij et al. (https://arxiv.org/abs/2303.13142v1); copyright (c) 2023
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2303_13142/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import Papers.arxiv_2303_13142.TiedModuliCriteria

/-!
# Sharp Tied-Moduli Non-Convergence and Unconditional Regimes

Building on the exact grouped-weight convergence criteria established in
`Papers.arxiv_2303_13142.TiedModuliCriteria`, this module proves sharp non-convergence results
for consecutive Taylor and Laurent Hadamard determinant ratios when polynomial roots share tied
moduli:
1. **Two surviving extremal weights**: non-convergence whenever two distinct root-product values on
   the minimal-modulus circle (for Taylor determinants) or maximal-modulus circle (for Laurent
   determinants) carry nonzero grouped weights `rootProductWeight`.
2. **Unconditional Taylor tied-moduli regimes**: non-convergence for `r = 1`, for a strict prefix
   separation `‖z j‖ < ‖z (r - 1)‖ = ‖z r‖` (`j + 1 < r`), and for an equal-modulus prefix
   `‖z 0‖ = ‖z r‖`.
3. **Unconditional Laurent tied-moduli regimes**: the dual statements for `r = 1`, for a strict
   suffix separation `‖z (p - r - 1)‖ = ‖z (p - r)‖ < ‖z j‖` (`p - r + 1 ≤ j`), and for an
   equal-modulus suffix `‖z (p - r - 1)‖ = ‖z (p - 1)‖`, derived via reciprocal reversal.

## Main declarations

* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_taylorHadamardDet_of_two_min_weights`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_laurentHadamardDet_of_two_max_weights`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_taylorHadamardDet_of_strict_prefix`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_taylorHadamardDet_one`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_taylorHadamardDet_of_norm_first_eq`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_laurentHadamardDet_of_strict_suffix`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_laurentHadamardDet_one`
* `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_laurentHadamardDet_of_norm_last_eq`

## Source correspondence (`arXiv:2303.13142v1`, `main.tex`)

* `\ref{t-3}` (`main.tex:522-600`):
  `not_exists_hasRatioTendsto_taylorHadamardDet_of_two_min_weights`,
  `not_exists_hasRatioTendsto_taylorHadamardDet_of_strict_prefix`,
  `not_exists_hasRatioTendsto_taylorHadamardDet_one`,
  `not_exists_hasRatioTendsto_taylorHadamardDet_of_norm_first_eq`.
* `\ref{t-3'}` (`main.tex:855-860`):
  `not_exists_hasRatioTendsto_laurentHadamardDet_of_two_max_weights`,
  `not_exists_hasRatioTendsto_laurentHadamardDet_of_strict_suffix`,
  `not_exists_hasRatioTendsto_laurentHadamardDet_one`,
  `not_exists_hasRatioTendsto_laurentHadamardDet_of_norm_last_eq`.

## Formalization notes

In `main.tex:522-525` (`\ref{t-3}`) and `main.tex:855-858` (`\ref{t-3'}`), non-existence of the
consecutive Hadamard determinant ratio limit is stated under the modulus tie `|z_r| = |z_{r+1}|`
(respectively `|z_{p-r+1}| = |z_{p-r}|`) without ruling out algebraic cancellation among distinct
`r`-element root subsets sharing the same product `∏_{s=1}^r z_{j_s}`. The theorems below capture
both the sharp non-cancellation hypothesis (two distinct surviving extremal weights) and the
unconditional regimes (`r = 1`, strict prefix/suffix separation, and equal-modulus prefix/suffix)
where such cancellation cannot occur; see `Papers/arxiv_2303_13142/TiedModuliCounterexamples.lean`
for explicit degree-`9` polynomials (`p = 9`, `r = 6`) showing that the non-cancellation condition
is necessary. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_13142

open Filter Polynomial

section TiedModuliRegimes

private theorem finset_prod_le_prod_nonneg {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) : (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem prod_norm_prefix_le {p : ℕ} {z : Fin p → ℂ} {r : ℕ} (hr : r ≤ p)
    (hmono : Monotone fun j ↦ ‖z j‖) (J : Fin r ↪o Fin p) :
    (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) ≤ ‖∏ i : Fin r, z (J i)‖ := by
  rw [norm_prod]
  exact finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ hmono (Fin.le_iff_val_le_val.mpr (orderEmb_val_ge J i))

private theorem prod_norm_le_suffix {p : ℕ} {z : Fin p → ℂ} {r : ℕ} (hr : r ≤ p)
    (hmono : Monotone fun j ↦ ‖z j‖) (J : Fin r ↪o Fin p) :
    ‖∏ i : Fin r, z (J i)‖ ≤ ∏ i : Fin r, ‖z ⟨p - r + i, by omega⟩‖ := by
  rw [norm_prod]
  exact finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ hmono (Fin.le_iff_val_le_val.mpr (orderEmb_val_le_sub_add hr J i))

private theorem norm_eq_of_prod_norm_eq_prefix {p : ℕ} {z : Fin p → ℂ} (hz : ∀ j, z j ≠ 0)
    {r : ℕ} (hr : r ≤ p) (hmono : Monotone fun j ↦ ‖z j‖) (J : Fin r ↪o Fin p)
    (heq : ‖∏ i : Fin r, z (J i)‖ = ∏ i : Fin r, ‖z ⟨i, by omega⟩‖) :
    ∀ i : Fin r, ‖z (J i)‖ = ‖z ⟨i, by omega⟩‖ := by
  classical
  intro i₀
  have hle_all : ∀ i : Fin r, ‖z ⟨i, by omega⟩‖ ≤ ‖z (J i)‖ := fun i ↦
    hmono (Fin.le_iff_val_le_val.mpr (orderEmb_val_ge J i))
  by_contra hne
  have hlt₀ : ‖z ⟨i₀, by omega⟩‖ < ‖z (J i₀)‖ := lt_of_le_of_ne (hle_all i₀) (Ne.symm hne)
  have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, ‖z ⟨i, by omega⟩‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hz _)
  have hrest_le : (∏ i ∈ Finset.univ.erase i₀, ‖z ⟨i, by omega⟩‖) ≤
      ∏ i ∈ Finset.univ.erase i₀, ‖z (J i)‖ :=
    finset_prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hle_all i)
  linarith [show (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) < ‖∏ i : Fin r, z (J i)‖ by
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin r ↦ ‖z (J i)‖) (Finset.mem_univ i₀)]
    nlinarith [norm_nonneg (z ⟨i₀, by omega⟩)]]

/-- Sharp tied-moduli non-convergence for Taylor Hadamard determinants: when root norms are
nondecreasing and `W₁ ≠ W₂` on `‖W‖ = ∏_{i < r} ‖z i‖` both have nonzero `rootProductWeight`,
`taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r` has no guarded limit. -/
theorem not_exists_hasRatioTendsto_taylorHadamardDet_of_two_min_weights
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr : r ≤ p)
    (hmono : Monotone fun j ↦ ‖z j‖) {W₁ W₂ : ℂ} (hne : W₁ ≠ W₂)
    (hW₁ : ‖W₁‖ = ∏ i : Fin r, ‖z ⟨i, by omega⟩‖)
    (hW₂ : ‖W₂‖ = ∏ i : Fin r, ‖z ⟨i, by omega⟩‖)
    (hw₁ : rootProductWeight z m r W₁ ≠ 0) (hw₂ : rootProductWeight z m r W₂ ≠ 0) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ taylorHadamardDet P k r)
      (fun k ↦ taylorHadamardDet P (k + 1) r) L := by
  rw [exists_hasRatioTendsto_taylorHadamardDet_iff h r]
  rintro ⟨W₀, hW₀_mem, hW₀_min⟩
  obtain ⟨J₀, rfl⟩ := exists_emb_of_mem_survivingRootProducts hW₀_mem
  have hge := prod_norm_prefix_le hr hmono J₀
  by_cases h1 : W₁ = ∏ i : Fin r, z (J₀ i)
  · have hlt := hW₀_min W₂ (mem_survivingRootProducts_iff.mpr hw₂)
      (fun hq ↦ hne (h1.trans hq.symm))
    rw [← h1, hW₁, hW₂] at hlt
    exact lt_irrefl _ hlt
  · linarith [hW₀_min W₁ (mem_survivingRootProducts_iff.mpr hw₁) h1, hW₁]

/-- Sharp tied-moduli non-convergence for Laurent Hadamard determinants: when root norms are
nondecreasing and `W₁ ≠ W₂` on `‖W‖ = ∏_{i < r} ‖z (p - r + i)‖` both have nonzero
`rootProductWeight`, `laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r` has no guarded
limit. -/
theorem not_exists_hasRatioTendsto_laurentHadamardDet_of_two_max_weights
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr : r ≤ p)
    (hmono : Monotone fun j ↦ ‖z j‖) {W₁ W₂ : ℂ} (hne : W₁ ≠ W₂)
    (hW₁ : ‖W₁‖ = ∏ i : Fin r, ‖z ⟨p - r + i, by omega⟩‖)
    (hW₂ : ‖W₂‖ = ∏ i : Fin r, ‖z ⟨p - r + i, by omega⟩‖)
    (hw₁ : rootProductWeight z m r W₁ ≠ 0) (hw₂ : rootProductWeight z m r W₂ ≠ 0) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) L := by
  rw [exists_hasRatioTendsto_laurentHadamardDet_iff h r]
  rintro ⟨W₀, hW₀_mem, hW₀_max⟩
  obtain ⟨J₀, rfl⟩ := exists_emb_of_mem_survivingRootProducts hW₀_mem
  have hle := prod_norm_le_suffix hr hmono J₀
  by_cases h1 : W₁ = ∏ i : Fin r, z (J₀ i)
  · have hlt := hW₀_max W₂ (mem_survivingRootProducts_iff.mpr hw₂)
      (fun hq ↦ hne (h1.trans hq.symm))
    rw [← h1, hW₁, hW₂] at hlt
    exact lt_irrefl _ hlt
  · linarith [hW₀_max W₁ (mem_survivingRootProducts_iff.mpr hw₁) h1, hW₁]

private def prefixSwapOrderEmb {r p : ℕ} (hr : r < p) : Fin r ↪o Fin p :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin r ↦ if (i : ℕ) + 1 < r then ⟨i, by omega⟩ else ⟨r, hr⟩)
    fun a b hab ↦ by
      have hab_val := Fin.lt_def.mp hab
      have hb_lt := b.isLt
      by_cases hb : (b : ℕ) + 1 < r
      · simp only [show (a : ℕ) + 1 < r by omega, hb, ↓reduceIte, Fin.lt_def]
        exact hab_val
      · simp only [show (a : ℕ) + 1 < r by omega, hb, ↓reduceIte, Fin.lt_def]
        omega

private theorem prefixSwapOrderEmb_val {r p : ℕ} (hr : r < p) (i : Fin r) :
    (prefixSwapOrderEmb hr i : ℕ) = if (i : ℕ) + 1 < r then (i : ℕ) else r := by
  change (if (i : ℕ) + 1 < r then (⟨i, by omega⟩ : Fin p) else ⟨r, hr⟩).1 = _
  split_ifs <;> rfl

private theorem two_distinct_min_products {p : ℕ} {z : Fin p → ℂ} (hinj : Function.Injective z)
    (hz : ∀ j, z j ≠ 0) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (htie : ‖z ⟨r - 1, by omega⟩‖ = ‖z ⟨r, hr⟩‖) :
    let J₁ : Fin r ↪o Fin p := Fin.castLEOrderEmb hr.le
    let J₂ : Fin r ↪o Fin p := prefixSwapOrderEmb hr
    (∏ i : Fin r, z (J₁ i)) ≠ (∏ i : Fin r, z (J₂ i)) ∧
      ‖∏ i : Fin r, z (J₁ i)‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) ∧
      ‖∏ i : Fin r, z (J₂ i)‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) := by
  classical
  intro J₁ J₂
  let last : Fin r := ⟨r - 1, by omega⟩
  have hJ₂_last : J₂ last = ⟨r, hr⟩ := Fin.ext <| by
    rw [prefixSwapOrderEmb_val]
    exact ite_eq_right_iff.mpr fun h ↦ by dsimp [last] at h; omega
  have hprod₁ : (∏ i : Fin r, z (J₁ i)) =
      z ⟨r - 1, by omega⟩ * ∏ i ∈ Finset.univ.erase last, z (J₁ i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ z (J₁ i)) (Finset.mem_univ last)).symm
  have hprod₂ : (∏ i : Fin r, z (J₂ i)) =
      z ⟨r, hr⟩ * ∏ i ∈ Finset.univ.erase last, z (J₁ i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ z (J₂ i)) (Finset.mem_univ last), hJ₂_last]
    exact congrArg (z ⟨r, hr⟩ * ·) (Finset.prod_congr rfl fun i hi ↦ congrArg z (Fin.ext <| by
      have hne : (i : ℕ) ≠ r - 1 := fun hq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hq)
      rw [prefixSwapOrderEmb_val, ite_eq_left_iff.mpr (fun h ↦ by omega)]
      rfl))
  have hpref_ne : (∏ i ∈ Finset.univ.erase last, z (J₁ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hz _
  refine ⟨fun heq ↦ ?_, by rw [norm_prod]; rfl,
    by rw [hprod₂, norm_mul, ← htie, ← norm_mul, ← hprod₁, norm_prod]; rfl⟩
  rw [hprod₁, hprod₂] at heq
  have hidx := Fin.mk.inj_iff.mp (hinj (mul_right_cancel₀ hpref_ne heq))
  omega

private theorem exists_two_min_weights_of_strict_prefix {p : ℕ} {z : Fin p → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j, z j ≠ 0) {m : Fin p → ℕ} (hm : ∀ j, 0 < m j)
    {r : ℕ} (hr0 : 0 < r) (hr : r < p) (hmono : Monotone fun j ↦ ‖z j‖)
    (htie : ‖z ⟨r - 1, by omega⟩‖ = ‖z ⟨r, hr⟩‖)
    (hpref : ∀ j : Fin p, (j : ℕ) + 1 < r → ‖z j‖ < ‖z ⟨r - 1, by omega⟩‖) :
    ∃ W₁ W₂ : ℂ, W₁ ≠ W₂ ∧ ‖W₁‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) ∧
      ‖W₂‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) ∧
      rootProductWeight z m r W₁ ≠ 0 ∧ rootProductWeight z m r W₂ ≠ 0 := by
  classical
  let J₁ : Fin r ↪o Fin p := Fin.castLEOrderEmb hr.le
  let J₂ : Fin r ↪o Fin p := prefixSwapOrderEmb hr
  obtain ⟨hne, hnorm₁, hnorm₂⟩ := two_distinct_min_products hinj hz hr0 hr htie
  have hsingle : ∀ J₀ : Fin r ↪o Fin p,
      ‖∏ i : Fin r, z (J₀ i)‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) →
      rootProductWeight z m r (∏ i : Fin r, z (J₀ i)) ≠ 0 := by
    intro J₀ hJ₀_norm
    let last : Fin r := ⟨r - 1, by omega⟩
    have hfix : ∀ J : Fin r ↪o Fin p,
        ‖∏ i : Fin r, z (J i)‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) →
        ∀ i ∈ Finset.univ.erase last, J i = ⟨i, by omega⟩ := by
      intro J hJ_norm i hi
      have hnorms := norm_eq_of_prod_norm_eq_prefix hz hr.le hmono J hJ_norm
      have hne_last : (i : ℕ) ≠ r - 1 :=
        fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext (by simp [last, heq]))
      let preLast : Fin r := ⟨r - 2, by omega⟩
      have hpre_norm : ‖z (J preLast)‖ < ‖z ⟨r - 1, by omega⟩‖ := by
        rw [hnorms preLast]
        exact hpref ⟨r - 2, by omega⟩ (by dsimp only; omega)
      have hJpre_lt : (J preLast : ℕ) < r - 1 := by
        by_contra hge
        linarith [hmono (show (⟨r - 1, by omega⟩ : Fin p) ≤ J preLast from
          Fin.le_iff_val_le_val.mpr (by dsimp only; omega))]
      have hi_le_pre : i ≤ preLast :=
        Fin.le_iff_val_le_val.mpr (by dsimp only [preLast]; omega)
      have hdiff := orderEmb_val_sub_le J hi_le_pre
      have hge_i := orderEmb_val_ge J i
      have hJi_le_pre := Fin.le_iff_val_le_val.mp (J.monotone hi_le_pre)
      have hpre_val : (preLast : ℕ) = r - 2 := rfl
      rw [hpre_val] at hdiff
      exact Fin.ext (by dsimp only; omega)
    have hfilter_eq : Finset.univ.filter
        (fun J : Fin r ↪o Fin p ↦ (∏ i : Fin r, z (J i)) = ∏ i : Fin r, z (J₀ i)) = {J₀} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hprod_eq ↦ ?_, fun hJ ↦ by subst hJ; rfl⟩
      have hJ_pref := hfix J (by rw [hprod_eq, hJ₀_norm])
      have hJ₀_pref := hfix J₀ hJ₀_norm
      have herase_eq : (∏ i ∈ Finset.univ.erase last, z (J i)) =
          ∏ i ∈ Finset.univ.erase last, z (J₀ i) :=
        Finset.prod_congr rfl fun i hi ↦ by rw [hJ_pref i hi, hJ₀_pref i hi]
      have herase_ne : (∏ i ∈ Finset.univ.erase last, z (J₀ i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hz _
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ z (J i)) (Finset.mem_univ last),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ z (J₀ i)) (Finset.mem_univ last),
        herase_eq] at hprod_eq
      have hlast_eq := hinj (mul_right_cancel₀ herase_ne hprod_eq)
      ext i
      by_cases hi : i = last
      · rw [hi, hlast_eq]
      · have hmem := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [hJ_pref i hmem, hJ₀_pref i hmem]
    rw [rootProductWeight_def, hfilter_eq, Finset.sum_singleton]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hm (J₀ i)).ne')
      (pow_ne_zero 2 (vandermondeDet_ne_zero_iff.mpr (hinj.comp J₀.injective)))
  exact ⟨∏ i : Fin r, z (J₁ i), ∏ i : Fin r, z (J₂ i), hne, hnorm₁, hnorm₂,
    hsingle J₁ hnorm₁, hsingle J₂ hnorm₂⟩

private theorem exists_two_min_weights_of_norm_first_eq {p : ℕ} {z : Fin p → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j, z j ≠ 0) {m : Fin p → ℕ} (hm : ∀ j, 0 < m j)
    {r : ℕ} (hr0 : 0 < r) (hr : r < p) (hmono : Monotone fun j ↦ ‖z j‖)
    (heq : ‖z ⟨0, by omega⟩‖ = ‖z ⟨r, hr⟩‖) :
    ∃ W₁ W₂ : ℂ, W₁ ≠ W₂ ∧ ‖W₁‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) ∧
      ‖W₂‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) ∧
      rootProductWeight z m r W₁ ≠ 0 ∧ rootProductWeight z m r W₂ ≠ 0 := by
  classical
  let ρ : ℝ := ‖z ⟨0, by omega⟩‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr (hz _)
  have hnorm_le_r : ∀ j : Fin p, (j : ℕ) ≤ r → ‖z j‖ = ρ := fun j hj ↦ by
    have h1 : ρ ≤ ‖z j‖ := hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    have h2 : ‖z j‖ ≤ ‖z ⟨r, hr⟩‖ := hmono (Fin.le_iff_val_le_val.mpr hj)
    linarith [heq]
  have htie : ‖z ⟨r - 1, by omega⟩‖ = ‖z ⟨r, hr⟩‖ := by
    rw [hnorm_le_r ⟨r - 1, by omega⟩ (by dsimp only; omega)]
    exact heq
  let J₁ : Fin r ↪o Fin p := Fin.castLEOrderEmb hr.le
  let J₂ : Fin r ↪o Fin p := prefixSwapOrderEmb hr
  obtain ⟨hne, hnorm₁, hnorm₂⟩ := two_distinct_min_products hinj hz hr0 hr htie
  have hweight_ne : ∀ J₀ : Fin r ↪o Fin p,
      ‖∏ i : Fin r, z (J₀ i)‖ = (∏ i : Fin r, ‖z ⟨i, by omega⟩‖) →
      rootProductWeight z m r (∏ i : Fin r, z (J₀ i)) ≠ 0 := by
    intro J₀ hJ₀_norm
    let W := ∏ i : Fin r, z (J₀ i)
    let F : Finset (Fin r ↪o Fin p) := Finset.univ.filter fun J ↦ (∏ i : Fin r, z (J i)) = W
    have hterm_pos : ∀ J ∈ F, ∃ q : ℝ, 0 < q ∧ (∏ i : Fin r, (m (J i) : ℂ)) *
        vandermondeDet (z ∘ J) ^ 2 = ((-1 : ℂ) ^ (r / 2) * W ^ (r - 1)) * (q : ℂ) := by
      intro J hJ
      have hJW : (∏ i : Fin r, z (J i)) = W := (Finset.mem_filter.mp hJ).2
      have hJ_circle : ∀ i : Fin r, ‖(z ∘ J) i‖ = ρ := fun i ↦ by
        rw [Function.comp_apply,
          norm_eq_of_prod_norm_eq_prefix hz hr.le hmono J (by rw [hJW, hJ₀_norm]) i]
        exact hnorm_le_r ⟨i, by omega⟩ i.isLt.le
      obtain ⟨P_pos, hP_pos, hvand⟩ :=
        vandermondeDet_sq_eq_sign_mul_prod_pow_mul_pos_of_norm_eq (z ∘ J) hρ_pos
          hJ_circle (hinj.comp J.injective)
      let m_real : ℝ := ∏ i : Fin r, (m (J i) : ℝ)
      refine ⟨m_real * P_pos, mul_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hm (J i)))
        hP_pos, ?_⟩
      have hm_cast : (∏ i : Fin r, (m (J i) : ℂ)) = (m_real : ℂ) := by
        dsimp [m_real]
        push_cast
        rfl
      rw [hm_cast, hvand]
      change (m_real : ℂ) *
          ((-1 : ℂ) ^ (r / 2) * (∏ i : Fin r, z (J i)) ^ (r - 1) * (P_pos : ℂ)) =
        ((-1 : ℂ) ^ (r / 2) * W ^ (r - 1)) * ((m_real * P_pos : ℝ) : ℂ)
      rw [hJW]
      push_cast
      ring
    let q := fun J ↦ if hJ : J ∈ F then Classical.choose (hterm_pos J hJ) else 0
    have hsum_eq : rootProductWeight z m r W =
        ((-1 : ℂ) ^ (r / 2) * W ^ (r - 1)) * ((∑ J ∈ F, q J : ℝ) : ℂ) := by
      rw [rootProductWeight_def]
      change (∑ J ∈ F, _) = _
      rw [Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J hJ ↦ by
        simp only [q, hJ, ↓reduceDIte]
        exact (Classical.choose_spec (hterm_pos J hJ)).2
    have hq_pos : 0 < ∑ J ∈ F, q J := Finset.sum_pos (fun J hJ ↦ by
      simp only [q, hJ, ↓reduceDIte]
      exact (Classical.choose_spec (hterm_pos J hJ)).1)
      ⟨J₀, Finset.mem_filter.mpr ⟨Finset.mem_univ J₀, rfl⟩⟩
    rw [hsum_eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz (J₀ i))))
      (Complex.ofReal_ne_zero.mpr hq_pos.ne')
  exact ⟨∏ i : Fin r, z (J₁ i), ∏ i : Fin r, z (J₂ i), hne, hnorm₁, hnorm₂,
    hweight_ne J₁ hnorm₁, hweight_ne J₂ hnorm₂⟩

/-- Unconditional tied-moduli non-convergence for Taylor Hadamard determinants when
`∀ j, j + 1 < r → ‖z j‖ < ‖z (r - 1)‖` (covering `|z_{r-1}| < |z_r| = |z_{r+1}|` and `r = 1`). -/
theorem not_exists_hasRatioTendsto_taylorHadamardDet_of_strict_prefix
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j ↦ ‖z j‖) (htie : ‖z ⟨r - 1, by omega⟩‖ = ‖z ⟨r, hr⟩‖)
    (hpref : ∀ j : Fin p, (j : ℕ) + 1 < r → ‖z j‖ < ‖z ⟨r - 1, by omega⟩‖) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ taylorHadamardDet P k r)
      (fun k ↦ taylorHadamardDet P (k + 1) r) L := by
  obtain ⟨W₁, W₂, hne, hW₁, hW₂, hw₁, hw₂⟩ := exists_two_min_weights_of_strict_prefix
    h.injective h.root_ne_zero h.mult_pos hr0 hr hmono htie hpref
  exact not_exists_hasRatioTendsto_taylorHadamardDet_of_two_min_weights h hr.le hmono hne hW₁ hW₂
    hw₁ hw₂

/-- Unconditional tied-moduli non-convergence for order-`1` Taylor Hadamard determinants. -/
theorem not_exists_hasRatioTendsto_taylorHadamardDet_one
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (hp : 1 < p) (hmono : Monotone fun j ↦ ‖z j‖)
    (htie : ‖z ⟨0, by omega⟩‖ = ‖z ⟨1, hp⟩‖) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ taylorHadamardDet P k 1)
      (fun k ↦ taylorHadamardDet P (k + 1) 1) L :=
  not_exists_hasRatioTendsto_taylorHadamardDet_of_strict_prefix h zero_lt_one hp hmono htie
    (fun _ hj ↦ by omega)

/-- Tied-moduli non-convergence for Taylor Hadamard determinants when `‖z 0‖ = ‖z r‖`. -/
theorem not_exists_hasRatioTendsto_taylorHadamardDet_of_norm_first_eq
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j ↦ ‖z j‖) (heq : ‖z ⟨0, by omega⟩‖ = ‖z ⟨r, hr⟩‖) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ taylorHadamardDet P k r)
      (fun k ↦ taylorHadamardDet P (k + 1) r) L := by
  obtain ⟨W₁, W₂, hne, hW₁, hW₂, hw₁, hw₂⟩ := exists_two_min_weights_of_norm_first_eq
    h.injective h.root_ne_zero h.mult_pos hr0 hr hmono heq
  exact not_exists_hasRatioTendsto_taylorHadamardDet_of_two_min_weights h hr.le hmono hne hW₁ hW₂
    hw₁ hw₂

private theorem not_exists_laurent_of_dual_min_weights {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr : r ≤ p)
    (hmono : Monotone fun j ↦ ‖z j‖) (hdual : ∃ U₁ U₂ : ℂ, U₁ ≠ U₂ ∧
      ‖U₁‖ = (∏ i : Fin r, ‖(z (Fin.revPerm (⟨i, by omega⟩ : Fin p)))⁻¹‖) ∧
      ‖U₂‖ = (∏ i : Fin r, ‖(z (Fin.revPerm (⟨i, by omega⟩ : Fin p)))⁻¹‖) ∧
      rootProductWeight (fun j ↦ (z (Fin.revPerm j))⁻¹) (m ∘ Fin.revPerm) r U₁ ≠ 0 ∧
      rootProductWeight (fun j ↦ (z (Fin.revPerm j))⁻¹) (m ∘ Fin.revPerm) r U₂ ≠ 0) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) L := by
  obtain ⟨U₁, U₂, hUne, hU₁, hU₂, hwU₁, hwU₂⟩ := hdual
  have hprod_eq : (∏ i : Fin r, ‖(z (Fin.revPerm (⟨i, by omega⟩ : Fin p)))⁻¹‖) =
      (∏ i : Fin r, ‖z ⟨p - r + i, by omega⟩‖)⁻¹ := by
    simp_rw [norm_inv, Finset.prod_inv_distrib]
    congr 1
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    ext
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    omega
  rw [hprod_eq] at hU₁ hU₂
  have hw_t : ∀ U,
      rootProductWeight (fun j ↦ (z (Fin.revPerm j))⁻¹) (m ∘ Fin.revPerm) r U ≠ 0 →
      rootProductWeight z m r U⁻¹ ≠ 0 := fun U hU h0 ↦
    hU (by simpa [inv_inv, h0] using rootProductWeight_inv_comp_revPerm h.root_ne_zero m r U⁻¹)
  exact not_exists_hasRatioTendsto_laurentHadamardDet_of_two_max_weights h hr hmono
    (fun hq ↦ hUne (inv_inj.mp hq)) (by rw [norm_inv, hU₁, inv_inv])
    (by rw [norm_inv, hU₂, inv_inv]) (hw_t U₁ hwU₁) (hw_t U₂ hwU₂)

/-- Unconditional tied-moduli non-convergence for Laurent Hadamard determinants when
`∀ j, p - r + 1 ≤ j → ‖z (p - r)‖ < ‖z j‖`
(covering `|z_{p-r+2}| > |z_{p-r+1}| = |z_{p-r}|` and `r = 1`). -/
theorem not_exists_hasRatioTendsto_laurentHadamardDet_of_strict_suffix
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j ↦ ‖z j‖)
    (htie : ‖z ⟨p - r - 1, by omega⟩‖ = ‖z ⟨p - r, by omega⟩‖)
    (hsuff : ∀ j : Fin p, p - r + 1 ≤ (j : ℕ) → ‖z ⟨p - r, by omega⟩‖ < ‖z j‖) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) L := by
  refine not_exists_laurent_of_dual_min_weights h hr.le hmono ?_
  have hrev_r1 : Fin.revPerm (⟨r - 1, by omega⟩ : Fin p) = ⟨p - r, by omega⟩ :=
    Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  have hrev_r : Fin.revPerm (⟨r, hr⟩ : Fin p) = ⟨p - r - 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  refine exists_two_min_weights_of_strict_prefix (inv_injective.comp (h.injective.comp
    Fin.revPerm.injective)) (fun _ ↦ inv_ne_zero (h.root_ne_zero _)) (fun _ ↦ h.mult_pos _) hr0 hr
    (dual_norm_monotone h.root_ne_zero hmono)
    (by dsimp; rw [hrev_r1, hrev_r, norm_inv, norm_inv, htie])
    fun j hj ↦ by
      dsimp
      rw [hrev_r1, norm_inv, norm_inv]
      exact inv_strictAnti₀ (h.norm_root_pos _)
        (hsuff (Fin.revPerm j) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega))

/-- Unconditional tied-moduli non-convergence for order-`1` Laurent Hadamard determinants. -/
theorem not_exists_hasRatioTendsto_laurentHadamardDet_one
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (hp : 1 < p) (hmono : Monotone fun j ↦ ‖z j‖)
    (htie : ‖z ⟨p - 2, by omega⟩‖ = ‖z ⟨p - 1, by omega⟩‖) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) 1)
      (fun k ↦ laurentHadamardDet P k 1) L :=
  not_exists_hasRatioTendsto_laurentHadamardDet_of_strict_suffix h zero_lt_one hp hmono
    (by convert htie using 3) (fun j hj ↦ by have := j.isLt; omega)

/-- Laurent tied-moduli non-convergence when `‖z (p - r - 1)‖ = ‖z (p - 1)‖`. -/
theorem not_exists_hasRatioTendsto_laurentHadamardDet_of_norm_last_eq
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j ↦ ‖z j‖)
    (heq : ‖z ⟨p - r - 1, by omega⟩‖ = ‖z ⟨p - 1, by omega⟩‖) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) L := by
  refine not_exists_laurent_of_dual_min_weights h hr.le hmono ?_
  have hrev_0 : Fin.revPerm (⟨0, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev])
  have hrev_r : Fin.revPerm (⟨r, hr⟩ : Fin p) = ⟨p - r - 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  exact exists_two_min_weights_of_norm_first_eq (inv_injective.comp (h.injective.comp
    Fin.revPerm.injective)) (fun _ ↦ inv_ne_zero (h.root_ne_zero _)) (fun _ ↦ h.mult_pos _) hr0 hr
    (dual_norm_monotone h.root_ne_zero hmono)
    (by dsimp; rw [hrev_0, hrev_r, norm_inv, norm_inv, heq])

end TiedModuliRegimes

end Papers.arxiv_2303_13142
