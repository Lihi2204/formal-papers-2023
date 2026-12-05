module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_03096.InterchangeMLS
public import Papers.arxiv_2301_03096.Herbst

/-!
# Concentration for Suprema of Hoeffding Statistics

This module formalizes Section 4 ("Proof of Propositions 2.5 and 3.4") of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.

For a family of real matrices `R : Set (Fin n → Fin n → ℝ)` and a uniformly distributed
permutation `σ : Equiv.Perm (Fin n)` under `Equiv.Perm.uniformMeasure (Fin n)`:

1. **Supremum of Hoeffding statistics and quadratic envelope**:
   `hoeffdingSup R σ = sSup {∑ k, r k (σ k) | r ∈ R}` and
   `hoeffdingSupSq R σ = sSup {∑ k, r k (σ k) ^ 2 | r ∈ R}`, together with boundedness,
   nonnegativity, scalar homogeneity, and transposition-difference bounds.
2. **Non-negative MGF estimate (`Lemma 4.2`)**: for `R ⊆ [0, 1]^{n × n}`, applying the
   exponential-tilt modified logarithmic Sobolev inequality for the interchange process
   (`entropy_exp_le_interchange_posPart`) together with the self-bounding Herbst–Bernstein
   argument (`herbst_bernstein_laplace_of_entropy`) yields
   `(1 - 4 * l) * Real.log (∫ σ, Real.exp (l * hoeffdingSup R σ) ∂π_n) ≤
     l * ∫ σ, hoeffdingSup R σ ∂π_n`
   for all `l ≥ 0`, and in particular `Real.log (∫ σ, Real.exp (l * hoeffdingSup R σ) ∂π_n) ≤
   2 * l * ∫ σ, hoeffdingSup R σ ∂π_n` for all `l ∈ [0, 1 / 8]`.
3. **General Bernstein tail bound (`Proposition 4.1`)**: for `R ⊆ [-1, 1]^{n × n}`, coupling the
   transposition-difference bound `∑ i, ∑ j, (S σ - S (σ * swap i j))₊ ^ 2 ≤
   8 * n * (Σ_R^2 σ + E[Σ_R^2])` with Donsker–Varadhan variational duality
   (`MeasureTheory.Measure.integral_mul_sub_mul_log_integral_exp_le_entropy`), the non-negative MGF
   bound at `l = 1 / 8`, and the localized Herbst–Bernstein argument
   (`herbst_bernstein2_of_entropy`) on `[0, 1 / 16]` yields
   `π_n.real {σ | E[S] + t ≤ S σ} ≤ Real.exp (-min (t / 32) (t ^ 2 / (128 * E[Σ_R^2])))`
   for all `t ≥ 0`.

## Main declarations

* `Papers.arxiv_2301_03096.hoeffdingSup`, `Papers.arxiv_2301_03096.hoeffdingSupSq`:
  suprema of linear and squared Hoeffding statistics over a matrix family `R`.
* `Papers.arxiv_2301_03096.hoeffdingSup_tilt_cumulant_le_of_mem_Icc_zero_one`,
  `Papers.arxiv_2301_03096.hoeffdingSup_log_mgf_le_of_mem_Icc_zero_one`:
  non-negative cumulant-generating bounds for `R ⊆ [0, 1]^{n × n}`.
* `Papers.arxiv_2301_03096.hoeffdingSup_bernstein`:
  Bernstein upper-tail concentration inequality for `hoeffdingSup R` when `R ⊆ [-1, 1]^{n × n}`.

## Source correspondence

* `sampling.tex`, Section 4 (`\label{sec:missing-proofs}`,
  lines 1042–1312):
  - Supremum definition (`\label{eq:S_def}`, lines 1046–1048) ↔
    `Papers.arxiv_2301_03096.hoeffdingSup`, `Papers.arxiv_2301_03096.hoeffdingSupSq`.
  - Lemma 4.2 (`\label{L:S-Bernstein-positive}`, lines 1106–1166) ↔
    `Papers.arxiv_2301_03096.hoeffdingSup_tilt_cumulant_le_of_mem_Icc_zero_one`,
    `Papers.arxiv_2301_03096.hoeffdingSup_log_mgf_le_of_mem_Icc_zero_one`.
  - Proposition 4.1 (`\label{P:S-Bernstein-general}`, lines 1050–1069, 1168–1312) ↔
    `Papers.arxiv_2301_03096.hoeffdingSup_bernstein`.

## Formalization Notes

* In the proof of Lemma 4.2 (`sampling.tex`, line 1133), the
  intermediate bound `∑_{i,j} (r_{i,σ_i} + r_{j,σ_j})^2 ≤ 2 n ∑_i r_{i,σ_i}^2` omits a factor of
  `2` (the sharp bound is `4 n ∑_i r_{i,σ_i}^2`; see
  `Papers.arxiv_2301_03096.exists_hoeffdingSup_swap_sq_sum_gt_two_mul` for a concrete `n = 3`
  counterexample with `18 < 24`), giving `(1 - 4 λ) log E[e^{λ S}] ≤ λ E[S]` and hence
  `log E[e^{λ S}] ≤ 2 λ E[S]` on `[0, 1/8]`. Evaluating at `λ = 1/8` in Donsker–Varadhan duality
  preserves the exact constants `32` and `128` in Proposition 4.1 (`hoeffdingSup_bernstein`).
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_2301_03096

/-! ### 1. Definitions and basic properties of suprema of Hoeffding statistics -/

section Definitions

/-- Supremum of linear Hoeffding statistics `σ ↦ sSup {∑ k, r k (σ k) | r ∈ R}` over a family of
matrices `R : Set (Fin n → Fin n → ℝ)`. -/
@[expose] noncomputable def hoeffdingSup {n : ℕ} (R : Set (Fin n → Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  sSup ((fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k)) '' R)

/-- Definitional unfolding of `hoeffdingSup`. -/
theorem hoeffdingSup_def {n : ℕ} (R : Set (Fin n → Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    hoeffdingSup R σ = sSup ((fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k)) '' R) :=
  rfl

/-- Supremum of squared Hoeffding statistics `σ ↦ sSup {∑ k, r k (σ k) ^ 2 | r ∈ R}` over a family
of matrices `R : Set (Fin n → Fin n → ℝ)`. -/
@[expose] noncomputable def hoeffdingSupSq {n : ℕ} (R : Set (Fin n → Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  sSup ((fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k) ^ 2) '' R)

/-- Definitional unfolding of `hoeffdingSupSq`. -/
theorem hoeffdingSupSq_def {n : ℕ} (R : Set (Fin n → Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    hoeffdingSupSq R σ = sSup ((fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k) ^ 2) '' R) :=
  rfl

/-- `hoeffdingSup` vanishes on the empty matrix family. -/
@[simp]
theorem hoeffdingSup_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hoeffdingSup (∅ : Set (Fin n → Fin n → ℝ)) σ = 0 := by
  simp [hoeffdingSup_def]

/-- `hoeffdingSupSq` vanishes on the empty matrix family. -/
@[simp]
theorem hoeffdingSupSq_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hoeffdingSupSq (∅ : Set (Fin n → Fin n → ℝ)) σ = 0 := by
  simp [hoeffdingSupSq_def]

/-- `hoeffdingSup` on a singleton matrix family `{a}` evaluates to `∑ k, a k (σ k)`. -/
@[simp]
theorem hoeffdingSup_singleton {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingSup ({a} : Set (Fin n → Fin n → ℝ)) σ = ∑ k : Fin n, a k (σ k) := by
  simp [hoeffdingSup_def]

/-- `hoeffdingSupSq` on a singleton matrix family `{a}` evaluates to `∑ k, a k (σ k) ^ 2`. -/
@[simp]
theorem hoeffdingSupSq_singleton {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingSupSq ({a} : Set (Fin n → Fin n → ℝ)) σ = ∑ k : Fin n, a k (σ k) ^ 2 := by
  simp [hoeffdingSupSq_def]

/-- `hoeffdingSupSq R` equals `hoeffdingSup` applied to the entrywise-squared family. -/
theorem hoeffdingSupSq_eq_hoeffdingSup_sq {n : ℕ} (R : Set (Fin n → Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    hoeffdingSupSq R σ = hoeffdingSup ((fun r i j ↦ r i j ^ 2) '' R) σ := by
  simp only [hoeffdingSupSq_def, hoeffdingSup_def, Set.image_image]

/-- Entrywise boundedness implies `BddAbove` for the linear image defining `hoeffdingSup`. -/
theorem bddAbove_hoeffdingSup_image {n : ℕ} {R : Set (Fin n → Fin n → ℝ)} {M : ℝ}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ M) (σ : Equiv.Perm (Fin n)) :
    BddAbove ((fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k)) '' R) := by
  refine ⟨(n : ℝ) * max M 0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  calc
    ∑ k : Fin n, r k (σ k) ≤ ∑ k : Fin n, |r k (σ k)| :=
      Finset.sum_le_sum fun k _ ↦ le_abs_self _
    _ ≤ ∑ _k : Fin n, max M 0 :=
      Finset.sum_le_sum fun k _ ↦ (hR r hr k (σ k)).trans (le_max_left M 0)
    _ = (n : ℝ) * max M 0 := by simp

/-- Entrywise boundedness implies `BddAbove` for the quadratic image defining `hoeffdingSupSq`. -/
theorem bddAbove_hoeffdingSupSq_image {n : ℕ} {R : Set (Fin n → Fin n → ℝ)} {M : ℝ}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ M) (σ : Equiv.Perm (Fin n)) :
    BddAbove ((fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k) ^ 2) '' R) := by
  refine ⟨(n : ℝ) * max M 0 ^ 2, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  calc
    ∑ k : Fin n, r k (σ k) ^ 2 ≤ ∑ _k : Fin n, max M 0 ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : |r k (σ k)| ≤ max M 0 := (hR r hr k (σ k)).trans (le_max_left M 0)
      nlinarith [sq_abs (r k (σ k)), abs_nonneg (r k (σ k)), le_max_right M 0]
    _ = (n : ℝ) * max M 0 ^ 2 := by simp

/-- Every `r ∈ R` is bounded above by `hoeffdingSup R σ` when `R` is entrywise bounded. -/
theorem sum_le_hoeffdingSup {n : ℕ} {R : Set (Fin n → Fin n → ℝ)} {M : ℝ}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ M) {r : Fin n → Fin n → ℝ} (hr : r ∈ R)
    (σ : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, r k (σ k) ≤ hoeffdingSup R σ :=
  le_csSup (bddAbove_hoeffdingSup_image hR σ) ⟨r, hr, rfl⟩

/-- Every `r ∈ R` has diagonal sum of squares bounded above by `hoeffdingSupSq R σ` when `R` is
entrywise bounded. -/
theorem sum_sq_le_hoeffdingSupSq {n : ℕ} {R : Set (Fin n → Fin n → ℝ)} {M : ℝ}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ M) {r : Fin n → Fin n → ℝ} (hr : r ∈ R)
    (σ : Equiv.Perm (Fin n)) :
    ∑ k : Fin n, r k (σ k) ^ 2 ≤ hoeffdingSupSq R σ :=
  le_csSup (bddAbove_hoeffdingSupSq_image hR σ) ⟨r, hr, rfl⟩

/-- `hoeffdingSupSq R σ` is nonnegative for any entrywise-bounded matrix family `R`. -/
theorem hoeffdingSupSq_nonneg {n : ℕ} {R : Set (Fin n → Fin n → ℝ)} {M : ℝ}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ M) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hoeffdingSupSq R σ := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  · exact (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (sum_sq_le_hoeffdingSupSq hR hr σ)

/-- `hoeffdingSup R σ` is nonnegative whenever every matrix in `R` has entries in `[0, 1]`. -/
theorem hoeffdingSup_nonneg_of_mem_Icc_zero_one {n : ℕ} {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hoeffdingSup R σ := by
  have hM : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ 1 := fun r hr i j ↦
    abs_le.mpr ⟨by linarith [(hR r hr i j).1], (hR r hr i j).2⟩
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  · exact (Finset.sum_nonneg fun k _ ↦ (hR r hr k (σ k)).1).trans (sum_le_hoeffdingSup hM hr σ)

/-- `hoeffdingSup R σ ≤ n` whenever every matrix in `R` has entries in `[-1, 1]`. -/
theorem hoeffdingSup_le_of_mem_Icc {n : ℕ} {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    hoeffdingSup R σ ≤ (n : ℝ) := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · simp
  · refine csSup_le ⟨_, ⟨r₀, hr₀, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    calc
      ∑ k : Fin n, r k (σ k) ≤ ∑ _k : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (hR r hr k (σ k)).2
      _ = (n : ℝ) := by simp

/-- `hoeffdingSupSq R σ ≤ n` whenever every matrix in `R` has entries in `[-1, 1]`. -/
theorem hoeffdingSupSq_le_of_mem_Icc {n : ℕ} {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    hoeffdingSupSq R σ ≤ (n : ℝ) := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · simp
  · refine csSup_le ⟨_, ⟨r₀, hr₀, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    calc
      ∑ k : Fin n, r k (σ k) ^ 2 ≤ ∑ _k : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hlo := (hR r hr k (σ k)).1
        have hhi := (hR r hr k (σ k)).2
        nlinarith
      _ = (n : ℝ) := by simp

end Definitions

/-! ### 2. Transposition-difference identities and discrete gradient bounds -/

section DiscreteDifferences

private lemma sum_perm_sub_sum_perm_mul_swap {n : ℕ} (a : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (∑ k : Fin n, a k (σ k)) - (∑ k : Fin n, a k ((σ * Equiv.swap i j) k)) =
      if i = j then 0 else a i (σ i) + a j (σ j) - a i (σ j) - a j (σ i) := by
  split_ifs with hij
  · subst hij
    simp
  · rw [← Finset.sum_sub_distrib]
    have hrest : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, j} : Finset (Fin n)) →
        a k (σ k) - a k ((σ * Equiv.swap i j) k) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hrest,
      Finset.sum_pair hij]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

private lemma le_of_tendsto_hoeffdingSup {n : ℕ} {R : Set (Fin n → Fin n → ℝ)} {M : ℝ}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ M) (hR_ne : R.Nonempty)
    (σ : Equiv.Perm (Fin n)) {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) {B : ℝ}
    (hbound : ∀ r ∈ R, Φ (∑ k : Fin n, r k (σ k)) ≤ B) :
    Φ (hoeffdingSup R σ) ≤ B := by
  let s : Set ℝ := (fun r : Fin n → Fin n → ℝ ↦ ∑ k : Fin n, r k (σ k)) '' R
  have hs_ne : s.Nonempty := hR_ne.image _
  have hs_bdd : BddAbove s := bddAbove_hoeffdingSup_image hR σ
  obtain ⟨u, -, hu_lim, hu_mem⟩ := exists_seq_tendsto_sSup hs_ne hs_bdd
  have hΦ_lim : Tendsto (fun m ↦ Φ (u m)) atTop (𝓝 (Φ (sSup s))) :=
    (hΦ_cont.tendsto (sSup s)).comp hu_lim
  refine le_of_tendsto' hΦ_lim fun m ↦ ?_
  obtain ⟨r, hr, hru⟩ := hu_mem m
  rw [← hru]
  exact hbound r hr

private lemma sum_posPart_sq_hoeffdingSup_le_of_mem_Icc_zero_one {n : ℕ}
    {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
        (max (hoeffdingSup R σ - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2 ≤
      4 * (n : ℝ) * hoeffdingSup R σ := by
  rcases R.eq_empty_or_nonempty with rfl | hR_ne
  · simp
  · have hM : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ 1 := fun r hr i j ↦
      abs_le.mpr ⟨by linarith [(hR r hr i j).1], (hR r hr i j).2⟩
    let Φ : ℝ → ℝ := fun x ↦
      ∑ i : Fin n, ∑ j : Fin n, (max (x - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2
    have hΦ_cont : Continuous Φ := by
      dsimp only [Φ]
      fun_prop
    refine le_of_tendsto_hoeffdingSup hM hR_ne σ hΦ_cont fun r hr ↦ ?_
    have hterm : ∀ i j : Fin n,
        (max ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2 ≤
          2 * (r i (σ i) + r j (σ j)) := by
      intro i j
      have hsup_ge : ∑ k : Fin n, r k ((σ * Equiv.swap i j) k) ≤
          hoeffdingSup R (σ * Equiv.swap i j) :=
        sum_le_hoeffdingSup hM hr (σ * Equiv.swap i j)
      have hri0 : 0 ≤ r i (σ i) := (hR r hr i (σ i)).1
      have hri1 : r i (σ i) ≤ 1 := (hR r hr i (σ i)).2
      have hrj0 : 0 ≤ r j (σ j) := (hR r hr j (σ j)).1
      have hrj1 : r j (σ j) ≤ 1 := (hR r hr j (σ j)).2
      have hdiff_le : (∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j) ≤
          r i (σ i) + r j (σ j) := by
        have h1 : (∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j) ≤
            (∑ k : Fin n, r k (σ k)) - (∑ k : Fin n, r k ((σ * Equiv.swap i j) k)) :=
          sub_le_sub_left hsup_ge _
        rw [sum_perm_sub_sum_perm_mul_swap] at h1
        split_ifs at h1 with hij
        · linarith
        · linarith [(hR r hr i (σ j)).1, (hR r hr j (σ i)).1]
      have hmax_le : max ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) 0 ≤
          r i (σ i) + r j (σ j) :=
        max_le hdiff_le (by linarith)
      have hsq1 :
          (max ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2 ≤
            (r i (σ i) + r j (σ j)) ^ 2 := by
        nlinarith [le_max_right ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) 0]
      have hsq2 : (r i (σ i) + r j (σ j)) ^ 2 ≤ 2 * (r i (σ i) + r j (σ j)) := by
        nlinarith [sq_nonneg (r i (σ i) - r j (σ j))]
      exact hsq1.trans hsq2
    calc
      Φ (∑ k : Fin n, r k (σ k))
          ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * (r i (σ i) + r j (σ j)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 4 * (n : ℝ) * ∑ k : Fin n, r k (σ k) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            ring
      _ ≤ 4 * (n : ℝ) * hoeffdingSup R σ :=
            mul_le_mul_of_nonneg_left (sum_le_hoeffdingSup hM hr σ) (by positivity)

/-- Concrete `n = 3` counterexample showing that the intermediate inequality
`∑ i, ∑ j, max (S σ - S (σ * swap i j)) 0 ^ 2 ≤ 2 * n * S σ` (`sampling.tex`, line 1133)
fails on the identity matrix `R = {I_3} ⊆ [0, 1]^{3 × 3}` at `σ = 1` (`24 > 18`), whereas the sharp
`4 * n * S σ` bound holds (`24 ≤ 36`). -/
theorem exists_hoeffdingSup_swap_sq_sum_gt_two_mul :
    ∃ (R : Set (Fin 3 → Fin 3 → ℝ)) (σ : Equiv.Perm (Fin 3)),
      (∀ r ∈ R, ∀ i j : Fin 3, r i j ∈ Set.Icc (0 : ℝ) 1) ∧
      2 * (3 : ℝ) * hoeffdingSup R σ <
        ∑ i : Fin 3, ∑ j : Fin 3,
          (max (hoeffdingSup R σ - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2 := by
  let idMat : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 else 0
  refine ⟨{idMat}, 1, ?_, ?_⟩
  · rintro _ rfl i j
    dsimp only [idMat]
    split_ifs <;> norm_num
  · have hid : hoeffdingSup {idMat} (1 : Equiv.Perm (Fin 3)) = 3 := by
      rw [hoeffdingSup_singleton]
      simp [idMat]
    have hswap : ∀ i j : Fin 3,
        hoeffdingSup {idMat} ((1 : Equiv.Perm (Fin 3)) * Equiv.swap i j) =
          if i = j then 3 else 1 := by
      intro i j
      rw [hoeffdingSup_singleton]
      fin_cases i <;> fin_cases j <;>
        simp [-Finset.sum_boole, idMat, Equiv.swap_apply_def, Fin.sum_univ_three]
    simp only [hid, hswap, Fin.sum_univ_three]
    norm_num

private lemma sum_posPart_sq_hoeffdingSup_le_of_mem_Icc {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
        (max (hoeffdingSup R σ - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2 ≤
      8 * (n : ℝ) * (hoeffdingSupSq R σ +
        ∫ τ : Equiv.Perm (Fin n), hoeffdingSupSq R τ ∂Equiv.Perm.uniformMeasure (Fin n)) := by
  rcases R.eq_empty_or_nonempty with rfl | hR_ne
  · simp
  · have hM : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ 1 := fun r hr i j ↦
      abs_le.mpr ⟨(hR r hr i j).1, (hR r hr i j).2⟩
    let Φ : ℝ → ℝ := fun x ↦
      ∑ i : Fin n, ∑ j : Fin n, (max (x - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2
    have hΦ_cont : Continuous Φ := by
      dsimp only [Φ]
      fun_prop
    refine le_of_tendsto_hoeffdingSup hM hR_ne σ hΦ_cont fun r hr ↦ ?_
    have hterm : ∀ i j : Fin n,
        (max ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) 0) ^ 2 ≤
          4 * (r i (σ i) ^ 2 + r j (σ j) ^ 2 + r i (σ j) ^ 2 + r j (σ i) ^ 2) := by
      intro i j
      have hsup_ge : ∑ k : Fin n, r k ((σ * Equiv.swap i j) k) ≤
          hoeffdingSup R (σ * Equiv.swap i j) :=
        sum_le_hoeffdingSup hM hr (σ * Equiv.swap i j)
      have hdiff_le : (∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j) ≤
          (∑ k : Fin n, r k (σ k)) - (∑ k : Fin n, r k ((σ * Equiv.swap i j) k)) :=
        sub_le_sub_left hsup_ge _
      rw [sum_perm_sub_sum_perm_mul_swap] at hdiff_le
      split_ifs at hdiff_le with hij
      · subst hij
        rw [max_eq_right hdiff_le]
        norm_num
        positivity
      · rcases le_or_gt ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) 0 with
          hnp | hpos
        · rw [max_eq_right hnp]
          norm_num
          positivity
        · rw [max_eq_left hpos.le]
          have hsq1 :
              ((∑ k : Fin n, r k (σ k)) - hoeffdingSup R (σ * Equiv.swap i j)) ^ 2 ≤
                (r i (σ i) + r j (σ j) - r i (σ j) - r j (σ i)) ^ 2 := by
            nlinarith
          have hsq2 :
              (r i (σ i) + r j (σ j) - r i (σ j) - r j (σ i)) ^ 2 ≤
                4 * (r i (σ i) ^ 2 + r j (σ j) ^ 2 + r i (σ j) ^ 2 + r j (σ i) ^ 2) := by
            nlinarith [sq_nonneg (r i (σ i) - r j (σ j)), sq_nonneg (r i (σ i) + r i (σ j)),
              sq_nonneg (r i (σ i) + r j (σ i)), sq_nonneg (r j (σ j) + r i (σ j)),
              sq_nonneg (r j (σ j) + r j (σ i)), sq_nonneg (r i (σ j) - r j (σ i))]
          exact hsq1.trans hsq2
    have hdiag_le : ∑ k : Fin n, r k (σ k) ^ 2 ≤ hoeffdingSupSq R σ :=
      sum_sq_le_hoeffdingSupSq hM hr σ
    have hoff_eq : ∑ i : Fin n, ∑ j : Fin n, r i (σ j) ^ 2 =
        (n : ℝ) * ∫ τ : Equiv.Perm (Fin n), (∑ i : Fin n, r i (τ i) ^ 2)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
      have hinner : ∀ i : Fin n, ∑ j : Fin n, r i (σ j) ^ 2 = ∑ j : Fin n, r i j ^ 2 :=
        fun i ↦ Equiv.sum_comp σ (fun j ↦ r i j ^ 2)
      simp_rw [hinner]
      rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
      have hcomm : ∑ τ : Equiv.Perm (Fin n), ∑ i : Fin n, r i (τ i) ^ 2 =
          ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n), r i (τ i) ^ 2 := Finset.sum_comm
      rw [hcomm]
      have hfib : ∀ i : Fin n,
          ∑ τ : Equiv.Perm (Fin n), r i (τ i) ^ 2 =
            ((n - 1).factorial : ℝ) * ∑ j : Fin n, r i j ^ 2 := by
        intro i
        have hpart :
            ∑ τ : Equiv.Perm (Fin n), r i (τ i) ^ 2 =
              ∑ j : Fin n, ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ i = j),
                r i (τ i) ^ 2 :=
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun τ : Equiv.Perm (Fin n) ↦ τ i)
            (fun _ _ ↦ Finset.mem_univ _) (fun τ ↦ r i (τ i) ^ 2)).symm
        rw [hpart, Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
        have hcongr :
            ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ i = j), r i (τ i) ^ 2 =
              ∑ _τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ i = j),
                (r i j ^ 2 : ℝ) := by
          simp only [Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          split_ifs with h
          · rw [h]
          · rfl
        rw [hcongr, Finset.sum_const]
        have hcard :
            #(Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ i = j)) = (n - 1).factorial := by
          have hinj :
              _root_.Set.InjOn (fun _ : Fin n ↦ j) (({i} : Finset (Fin n)) : _root_.Set (Fin n)) :=
            by simp
          have heq : Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ i = j) =
              Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
                ∀ x ∈ ({i} : Finset (Fin n)), τ x = (fun _ : Fin n ↦ j) x) := by
            ext τ; simp
          rw [heq]
          dsimp only
          have hcard1 :=
            Equiv.Perm.card_filter_eqOn_finset ({i} : Finset (Fin n)) (fun _ ↦ j) hinj
          simp only [Fintype.card_fin, Finset.card_singleton] at hcard1
          convert hcard1 using 2
          ext σ; simp
        rw [hcard, nsmul_eq_mul]
      simp_rw [hfib, ← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn_pos, Nat.factorial_succ]
          push_cast
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
          ring
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hfac1_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac]
        field_simp [hn_ne, hfac1_ne]
    have hoff_le : ∑ i : Fin n, ∑ j : Fin n, r i (σ j) ^ 2 ≤
        (n : ℝ) *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingSupSq R τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
      rw [hoff_eq]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      exact integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) fun τ ↦ sum_sq_le_hoeffdingSupSq hM hr τ
    calc
      Φ (∑ k : Fin n, r k (σ k))
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              4 * (r i (σ i) ^ 2 + r j (σ j) ^ 2 + r i (σ j) ^ 2 + r j (σ i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 8 * (n : ℝ) * (∑ i : Fin n, r i (σ i) ^ 2) +
            8 * ∑ i : Fin n, ∑ j : Fin n, r i (σ j) ^ 2 := by
            have hswap : ∑ i : Fin n, ∑ j : Fin n, r j (σ i) ^ 2 =
                ∑ i : Fin n, ∑ j : Fin n, r i (σ j) ^ 2 := Finset.sum_comm
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            rw [hswap]
            ring
      _ ≤ 8 * (n : ℝ) * hoeffdingSupSq R σ +
            8 * ((n : ℝ) *
              ∫ τ : Equiv.Perm (Fin n), hoeffdingSupSq R τ ∂Equiv.Perm.uniformMeasure (Fin n)) :=
            add_le_add (mul_le_mul_of_nonneg_left hdiag_le (by positivity))
              (mul_le_mul_of_nonneg_left hoff_le (by positivity))
      _ = 8 * (n : ℝ) * (hoeffdingSupSq R σ +
            ∫ τ : Equiv.Perm (Fin n), hoeffdingSupSq R τ ∂Equiv.Perm.uniformMeasure (Fin n)) := by
            ring

end DiscreteDifferences

/-! ### 3. Non-negative MGF estimate (`Lemma 4.2`) -/

section NonnegMGF

/-- **Tilted cumulant inequality for suprema of non-negative Hoeffding statistics (`Lemma 4.2`)**:
for any matrix family `R ⊆ [0, 1]^{n × n}` and any `l ≥ 0`,
`(1 - 4 * l) * Real.log (∫ σ, Real.exp (l * hoeffdingSup R σ) ∂π_n) ≤
  l * ∫ σ, hoeffdingSup R σ ∂π_n`,
where `π_n = Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem hoeffdingSup_tilt_cumulant_le_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (0 : ℝ) 1)
    {l : ℝ} (hl : 0 ≤ l) :
    (1 - 4 * l) *
        Real.log (∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingSup R σ)
          ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      l * ∫ σ : Equiv.Perm (Fin n), hoeffdingSup R σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let S : Equiv.Perm (Fin n) → ℝ := hoeffdingSup R
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hS0 : S = fun _ ↦ 0 := funext fun σ ↦ by
      simp only [S, hoeffdingSup_def, Finset.univ_eq_empty, Finset.sum_empty]
      rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
      · simp
      · have hImg : ((fun _ : Fin 0 → Fin 0 → ℝ ↦ (0 : ℝ)) '' R) = {0} := by
          ext x
          simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨r₀, hr₀, h.symm⟩⟩
        rw [hImg, csSup_singleton]
    have hS0' : hoeffdingSup R = fun _ ↦ 0 := hS0
    simp [hS0']
  · have hhb := herbst_bernstein_laplace_of_entropy (Equiv.Perm.integrable_uniformMeasure S)
      (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _) (a := 4) (b := 0) (fun s hs ↦ ?_) hl
    · dsimp only [S] at hhb
      linarith
    have hmls := entropy_exp_le_interchange_posPart hn_pos S hs
    have hpt :
        (∫ σ : Equiv.Perm (Fin n),
          Real.exp (s * S σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-s * (S σ - S (σ * Equiv.swap i j)))) 0 *
                max (S σ - S (σ * Equiv.swap i j)) 0 ∂μ) ≤
        4 * (n : ℝ) * s * ∫ σ : Equiv.Perm (Fin n), S σ * Real.exp (s * S σ) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
      have hsum_step :
          (∑ i : Fin n, ∑ j : Fin n,
            max (1 - Real.exp (-s * (S σ - S (σ * Equiv.swap i j)))) 0 *
              max (S σ - S (σ * Equiv.swap i j)) 0) ≤
          s * ∑ i : Fin n, ∑ j : Fin n,
            (max (S σ - S (σ * Equiv.swap i j)) 0) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set d : ℝ := max (S σ - S (σ * Equiv.swap i j)) 0
        have hd_nn : 0 ≤ d := le_max_right _ _
        have h1 : 1 - Real.exp (-s * (S σ - S (σ * Equiv.swap i j))) ≤ s * d := by
          rcases le_or_gt (S σ - S (σ * Equiv.swap i j)) 0 with hnp | hpos
          · have hle1 : Real.exp (-s * (S σ - S (σ * Equiv.swap i j))) ≥ 1 :=
              Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs) hnp)
            have hd0 : d = 0 := max_eq_right hnp
            rw [hd0, mul_zero]
            linarith
          · have hdeq : d = S σ - S (σ * Equiv.swap i j) := max_eq_left hpos.le
            have hexp := Real.add_one_le_exp (-s * d)
            rw [← hdeq]
            linarith
        have hmax1 : max (1 - Real.exp (-s * (S σ - S (σ * Equiv.swap i j)))) 0 ≤ s * d :=
          max_le h1 (mul_nonneg hs hd_nn)
        calc
          max (1 - Real.exp (-s * (S σ - S (σ * Equiv.swap i j)))) 0 * d
              ≤ (s * d) * d := mul_le_mul_of_nonneg_right hmax1 hd_nn
          _ = s * d ^ 2 := by ring
      have hdiff := sum_posPart_sq_hoeffdingSup_le_of_mem_Icc_zero_one hR σ
      have hS_nn : 0 ≤ S σ := hoeffdingSup_nonneg_of_mem_Icc_zero_one hR σ
      calc
        Real.exp (s * S σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-s * (S σ - S (σ * Equiv.swap i j)))) 0 *
                max (S σ - S (σ * Equiv.swap i j)) 0
            ≤ Real.exp (s * S σ) * (s * ∑ i : Fin n, ∑ j : Fin n,
                (max (S σ - S (σ * Equiv.swap i j)) 0) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_step (Real.exp_pos _).le
        _ ≤ Real.exp (s * S σ) * (s * (4 * (n : ℝ) * S σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hs) (Real.exp_pos _).le
        _ = 4 * (n : ℝ) * s * (S σ * Real.exp (s * S σ)) := by ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left hpt (div_nonneg hs (Nat.cast_nonneg n))
    refine hmls.trans (hmul.trans_eq ?_)
    field_simp [hn_ne]
    ring

/-- **Log-MGF upper bound for suprema of non-negative Hoeffding statistics (`Lemma 4.2`)**:
for `R ⊆ [0, 1]^{n × n}` and all `l ∈ [0, 1 / 8]`,
`Real.log (∫ σ, Real.exp (l * hoeffdingSup R σ) ∂π_n) ≤ 2 * l * ∫ σ, hoeffdingSup R σ ∂π_n`. -/
theorem hoeffdingSup_log_mgf_le_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (0 : ℝ) 1)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    Real.log (∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingSup R σ)
        ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      2 * l * ∫ σ : Equiv.Perm (Fin n), hoeffdingSup R σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hcum := hoeffdingSup_tilt_cumulant_le_of_mem_Icc_zero_one hR hl.1
  have h14l : (1 / 2 : ℝ) ≤ 1 - 4 * l := by linarith [hl.2]
  have hmgf_ge : 1 ≤ ∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingSup R σ)
      ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have h1 : (∫ _σ : Equiv.Perm (Fin n), (1 : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
        ∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingSup R σ)
          ∂Equiv.Perm.uniformMeasure (Fin n) :=
      integral_mono (integrable_const 1) (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦
        Real.one_le_exp (mul_nonneg hl.1 (hoeffdingSup_nonneg_of_mem_Icc_zero_one hR σ))
    simpa [integral_const, probReal_univ] using h1
  have hlog_nn : 0 ≤ Real.log (∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingSup R σ)
      ∂Equiv.Perm.uniformMeasure (Fin n)) := Real.log_nonneg hmgf_ge
  nlinarith

end NonnegMGF

/-! ### 4. General Bernstein inequality (`Proposition 4.1`) -/

section GeneralBernstein

/-- **Bernstein concentration inequality for suprema of Hoeffding statistics (`Proposition 4.1`)**:
for any matrix family `R ⊆ [-1, 1]^{n × n}` and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[hoeffdingSup R] + t ≤ hoeffdingSup R σ} ≤
  Real.exp (-min (t / 32) (t ^ 2 / (128 * E[hoeffdingSupSq R])))`. -/
theorem hoeffdingSup_bernstein {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {R : Set (Fin n → Fin n → ℝ)}
    (hR : ∀ r ∈ R, ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingSup R τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingSup R σ} ≤
      Real.exp (-min (t / 32)
        (t ^ 2 / (128 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingSupSq R τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let S : Equiv.Perm (Fin n) → ℝ := hoeffdingSup R
  let V : ℝ := ∫ τ : Equiv.Perm (Fin n), hoeffdingSupSq R τ ∂μ
  have hM : ∀ r ∈ R, ∀ i j : Fin n, |r i j| ≤ 1 := fun r hr i j ↦
    abs_le.mpr ⟨(hR r hr i j).1, (hR r hr i j).2⟩
  have hV_nn : 0 ≤ V := integral_nonneg fun τ ↦ hoeffdingSupSq_nonneg hM τ
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hS0 : S = fun _ ↦ 0 := funext fun σ ↦ by
      simp only [S, hoeffdingSup_def, Finset.univ_eq_empty, Finset.sum_empty]
      rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
      · simp
      · have hImg : ((fun _ : Fin 0 → Fin 0 → ℝ ↦ (0 : ℝ)) '' R) = {0} := by
          ext x
          simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨r₀, hr₀, h.symm⟩⟩
        rw [hImg, csSup_singleton]
    have hV0 : V = 0 := by
      have hSq0 : hoeffdingSupSq R = fun _ ↦ 0 := funext fun σ ↦ by
        simp only [hoeffdingSupSq_def, Finset.univ_eq_empty, Finset.sum_empty]
        rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
        · simp
        · have hImg : ((fun _ : Fin 0 → Fin 0 → ℝ ↦ (0 : ℝ)) '' R) = {0} := by
            ext x
            simp only [Set.mem_image, Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨r₀, hr₀, h.symm⟩⟩
          rw [hImg, csSup_singleton]
      simp [V, hSq0]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hemp : {σ : Equiv.Perm (Fin 0) | (∫ τ, S τ ∂μ) + t ≤ S σ} = ∅ := by
        ext σ
        simp only [hS0, integral_zero, zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_le]
        exact ht_pos
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le
  · have hhb := herbst_bernstein2_of_entropy_nonneg (Equiv.Perm.integrable_uniformMeasure S)
      (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _) (by norm_num : (0 : ℝ) < 1 / 16)
      (b := 32 * V) (mul_nonneg (by norm_num) hV_nn) (fun l hl ↦ ?_) ht
    · refine hhb.trans_eq ?_
      dsimp only [V, μ]
      congr 2
      congr 1
      · ring
      · congr 1
        ring
    have hmls := entropy_exp_le_interchange_posPart hn_pos S hl.1
    have hstep1 :
        (∫ σ : Equiv.Perm (Fin n),
          Real.exp (l * S σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j)))) 0 *
                max (S σ - S (σ * Equiv.swap i j)) 0 ∂μ) ≤
        8 * (n : ℝ) * l *
          ((∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) ∂μ) * V +
            ∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) * hoeffdingSupSq R σ ∂μ) := by
      have hpt : ∀ σ : Equiv.Perm (Fin n),
          Real.exp (l * S σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j)))) 0 *
                max (S σ - S (σ * Equiv.swap i j)) 0 ≤
          8 * (n : ℝ) * l *
            (Real.exp (l * S σ) * V + Real.exp (l * S σ) * hoeffdingSupSq R σ) := by
        intro σ
        have hsum_step :
            (∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j)))) 0 *
                max (S σ - S (σ * Equiv.swap i j)) 0) ≤
            l * ∑ i : Fin n, ∑ j : Fin n,
              (max (S σ - S (σ * Equiv.swap i j)) 0) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          set d : ℝ := max (S σ - S (σ * Equiv.swap i j)) 0
          have hd_nn : 0 ≤ d := le_max_right _ _
          have h1 : 1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j))) ≤ l * d := by
            rcases le_or_gt (S σ - S (σ * Equiv.swap i j)) 0 with hnp | hpos
            · have hle1 : Real.exp (-l * (S σ - S (σ * Equiv.swap i j))) ≥ 1 :=
                Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.1) hnp)
              have hd0 : d = 0 := max_eq_right hnp
              rw [hd0, mul_zero]
              linarith
            · have hdeq : d = S σ - S (σ * Equiv.swap i j) := max_eq_left hpos.le
              have hexp := Real.add_one_le_exp (-l * d)
              rw [← hdeq]
              linarith
          have hmax1 : max (1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j)))) 0 ≤ l * d :=
            max_le h1 (mul_nonneg hl.1 hd_nn)
          calc
            max (1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j)))) 0 * d
                ≤ (l * d) * d := mul_le_mul_of_nonneg_right hmax1 hd_nn
            _ = l * d ^ 2 := by ring
        have hdiff := sum_posPart_sq_hoeffdingSup_le_of_mem_Icc hR σ
        calc
          Real.exp (l * S σ) *
              ∑ i : Fin n, ∑ j : Fin n,
                max (1 - Real.exp (-l * (S σ - S (σ * Equiv.swap i j)))) 0 *
                  max (S σ - S (σ * Equiv.swap i j)) 0
              ≤ Real.exp (l * S σ) * (l * ∑ i : Fin n, ∑ j : Fin n,
                  (max (S σ - S (σ * Equiv.swap i j)) 0) ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_step (Real.exp_pos _).le
          _ ≤ Real.exp (l * S σ) * (l * (8 * (n : ℝ) * (hoeffdingSupSq R σ + V))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hl.1) (Real.exp_pos _).le
          _ = 8 * (n : ℝ) * l *
                (Real.exp (l * S σ) * V + Real.exp (l * S σ) * hoeffdingSupSq R σ) := by ring
      have hint_mono := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) hpt
      rw [integral_const_mul,
        integral_add (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _),
        integral_mul_const] at hint_mono
      exact hint_mono
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hEnt1 :
        μ.entropy (fun σ ↦ Real.exp (l * S σ)) ≤
          8 * l ^ 2 * ((∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) ∂μ) * V +
            ∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) * hoeffdingSupSq R σ ∂μ) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (div_nonneg hl.1 (Nat.cast_nonneg n))
      refine hmls.trans (hmul.trans_eq ?_)
      field_simp [hn_ne]
    let Rsq : Set (Fin n → Fin n → ℝ) := (fun r i j ↦ r i j ^ 2) '' R
    have hRsq : ∀ r ∈ Rsq, ∀ i j : Fin n, r i j ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨r, hr, rfl⟩ i j
      have hlo := (hR r hr i j).1
      have hhi := (hR r hr i j).2
      exact ⟨sq_nonneg _, by nlinarith⟩
    have hlog_sq :
        Real.log (∫ σ : Equiv.Perm (Fin n), Real.exp ((1 / 8 : ℝ) * hoeffdingSupSq R σ) ∂μ) ≤
          (1 / 4 : ℝ) * V := by
      have h1 := hoeffdingSup_log_mgf_le_of_mem_Icc_zero_one hRsq
        (l := 1 / 8) ⟨by norm_num, le_rfl⟩
      have h_eq : hoeffdingSup Rsq = hoeffdingSupSq R :=
        funext fun σ ↦ (hoeffdingSupSq_eq_hoeffdingSup_sq R σ).symm
      rw [h_eq] at h1
      dsimp only [V, μ]
      linarith
    have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
      (μ := μ) (g := fun σ ↦ Real.exp (l * S σ))
      (u := fun σ ↦ (1 / 8 : ℝ) * hoeffdingSupSq R σ)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _)
    have hexp_nn : 0 ≤ ∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) ∂μ :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hcoupled :
        (∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) * hoeffdingSupSq R σ ∂μ) ≤
          8 * μ.entropy (fun σ ↦ Real.exp (l * S σ)) +
            2 * (∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) ∂μ) * V := by
      have hmul_dv := mul_le_mul_of_nonneg_left hdv (by norm_num : (0 : ℝ) ≤ 8)
      have hmul_log := mul_le_mul_of_nonneg_left hlog_sq hexp_nn
      have hrew :
          8 * (∫ σ : Equiv.Perm (Fin n),
                Real.exp (l * S σ) * ((1 / 8 : ℝ) * hoeffdingSupSq R σ) ∂μ) =
            ∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) * hoeffdingSupSq R σ ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun σ ↦ by ring)
      linarith
    have hl_sq_le : l ^ 2 ≤ 1 / 256 := by
      nlinarith [hl.1, hl.2]
    have hEnt_nn : 0 ≤ μ.entropy (fun σ ↦ Real.exp (l * S σ)) :=
      Measure.entropy_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)
    have hl_sq_nn : 0 ≤ l ^ 2 := sq_nonneg l
    have hcomb :
        (1 - 64 * l ^ 2) * μ.entropy (fun σ ↦ Real.exp (l * S σ)) ≤
          24 * l ^ 2 * V * ∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) ∂μ := by
      have h1 : 8 * l ^ 2 * (∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) * hoeffdingSupSq R σ ∂μ) ≤
          8 * l ^ 2 * (8 * μ.entropy (fun σ ↦ Real.exp (l * S σ)) +
            2 * (∫ σ : Equiv.Perm (Fin n), Real.exp (l * S σ) ∂μ) * V) :=
        mul_le_mul_of_nonneg_left hcoupled (by positivity)
      linarith
    have hcoeff : (3 / 4 : ℝ) ≤ 1 - 64 * l ^ 2 := by linarith
    dsimp only [S, V, μ] at hcomb hEnt_nn ⊢
    nlinarith

end GeneralBernstein

end Papers.arxiv_2301_03096
