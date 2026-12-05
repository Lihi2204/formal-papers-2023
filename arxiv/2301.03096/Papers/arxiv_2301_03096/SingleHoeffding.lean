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

public import Papers.arxiv_2301_03096.SupremumHoeffding

/-!
# Concentration Bounds for a Single Hoeffding Statistic

This module formalizes Section 3 ("Concentration for a single Hoeffding statistic") of Bartłomiej
Polaczyk, *Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.

For a real matrix `a : Fin n → Fin n → ℝ` and a uniformly distributed permutation
`σ : Equiv.Perm (Fin n)` under `Equiv.Perm.uniformMeasure (Fin n)`:

1. **Hoeffding statistic and quadratic variation**:
   `hoeffdingStat a σ = ∑ k, a k (σ k)` and `hoeffdingStatSq a σ = ∑ k, a k (σ k) ^ 2`, together
   with their expectations `E[hoeffdingStat a] = n⁻¹ * ∑ i, ∑ j, a i j` and
   `E[hoeffdingStatSq a] = n⁻¹ * ∑ i, ∑ j, a i j ^ 2`.
2. **Bernstein upper-tail bound (`Proposition 3.4`)**: for `a_{ij} ∈ [-1, 1]`, specializing
   `hoeffdingSup_bernstein` to the singleton family `{a}` gives
   `π_n.real {σ | E[f] + t ≤ f σ} ≤ Real.exp (-min (t / 32) (t ^ 2 / (128 * E[Σ^2])))` for `t ≥ 0`.
3. **Non-negative Bennett–Poisson bound (`Theorem 3.3`)**: for `a_{ij} ∈ [0, 1]`, combining the
   transposition-sum bound `∑ i, ∑ j, max (f (σ * swap i j) - f σ) 0 ≤ 2 * n * E[f]` with
   `entropy_exp_le_interchange_posPart` and `herbst_poisson_tail_gt_of_entropy_nonneg` yields
   `π_n.real {σ | E[f] + t < f σ} ≤ Real.exp (-(t / 4) * Real.log (1 + t / (4 * E[f])))`
   for `t ≥ 0`.
4. **General centered Bennett bound (`Theorem 3.1`)**: for `a_{ij} ∈ [-1, 1]` with
   `∑ i, ∑ j, a i j = 0`, truncating at level `ρ` (`f = f^↓ + f^↑`), applying
   `hoeffdingStat_bernstein` to `f^↓ / ρ` and `hoeffdingStat_bennett_nonneg` to `f^↑` for large
   `t` (and `hoeffdingStat_bernstein` directly for moderate `t`) yields
   `π_n.real {σ | t ≤ f σ} ≤ 2 * Real.exp (-(t / 36) * Real.log (1 + t / (36 * E[Σ^2])))`
   for all `t ≥ 0`.
5. **Double-centering decomposition (`Remark 3.2`)**: `doubleCenterMatrix a` satisfies
   `hoeffdingStat (doubleCenterMatrix a) σ = hoeffdingStat a σ - E[hoeffdingStat a]`,
   `|doubleCenterMatrix a i j| ≤ 2` when `a_{ij} ∈ [0, 1]`, and `|doubleCenterMatrix a i j| ≤ 4`
   for arbitrary `a_{ij} ∈ [-1, 1]`, giving centered Bennett inequalities around
   `E[hoeffdingStat a]`.

## Main declarations

* `Papers.arxiv_2301_03096.hoeffdingStat`, `Papers.arxiv_2301_03096.hoeffdingStatSq`:
  linear and squared Hoeffding statistics of a matrix `a : Fin n → Fin n → ℝ`.
* `Papers.arxiv_2301_03096.hoeffdingStat_bernstein`:
  Bernstein upper-tail bound (`Proposition 3.4`).
* `Papers.arxiv_2301_03096.hoeffdingStat_bennett_nonneg`:
  Bennett–Poisson upper-tail bound for matrices with entries in `[0, 1]` (`Theorem 3.3`).
* `Papers.arxiv_2301_03096.hoeffdingStat_bennett`:
  Bennett upper-tail bound for centered matrices with entries in `[-1, 1]` (`Theorem 3.1`).
* `Papers.arxiv_2301_03096.doubleCenterMatrix`,
  `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett`:
  double-centering decomposition and centered Bennett bound (`Remark 3.2`).

## Source correspondence

* `sampling.tex`, Section 3 (`\label{sec:single-hoeffding}`,
  lines 713–1037):
  - Hoeffding statistic (`\label{eq:Hoeffding-statistic}`, lines 716–718) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat`, `Papers.arxiv_2301_03096.hoeffdingStatSq`.
  - Proposition 3.4 (`\label{L:f-Bernstein-general}`, lines 876–893, 1074–1076) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat_bernstein`.
  - Theorem 3.3 (`\label{T:f-Bennett-positive}`, lines 800–816, 831–872) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat_bennett_nonneg`.
  - Theorem 3.1 (`\label{T:f-Bennett-general}`, lines 722–744, 894–1036) ↔
    `Papers.arxiv_2301_03096.hoeffdingStat_bennett`.
  - Remark 3.2 (lines 745–798) ↔ `Papers.arxiv_2301_03096.doubleCenterMatrix`,
    `Papers.arxiv_2301_03096.hoeffdingStat_doubleCenterMatrix_eq_sub_integral`,
    `Papers.arxiv_2301_03096.hoeffdingStat_centered_bennett`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_2301_03096

/-! ### 1. Definitions, linearity, and expectations of Hoeffding statistics -/

section Definitions

/-- The linear Hoeffding statistic `σ ↦ ∑ k : Fin n, a k (σ k)` associated with a real matrix
`a : Fin n → Fin n → ℝ`. -/
@[expose] def hoeffdingStat {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, a k (σ k)

/-- Definitional unfolding of `hoeffdingStat`. -/
theorem hoeffdingStat_def {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat a σ = ∑ k : Fin n, a k (σ k) :=
  rfl

/-- The squared Hoeffding statistic `σ ↦ ∑ k : Fin n, a k (σ k) ^ 2` associated with a real matrix
`a : Fin n → Fin n → ℝ`. -/
@[expose] def hoeffdingStatSq {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, a k (σ k) ^ 2

/-- Definitional unfolding of `hoeffdingStatSq`. -/
theorem hoeffdingStatSq_def {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStatSq a σ = ∑ k : Fin n, a k (σ k) ^ 2 :=
  rfl

/-- `hoeffdingSup` on a singleton `{a}` coincides with `hoeffdingStat a`. -/
theorem hoeffdingSup_singleton_eq_hoeffdingStat {n : ℕ} (a : Fin n → Fin n → ℝ) :
    hoeffdingSup ({a} : Set (Fin n → Fin n → ℝ)) = hoeffdingStat a :=
  funext fun σ ↦ hoeffdingSup_singleton a σ

/-- `hoeffdingSupSq` on a singleton `{a}` coincides with `hoeffdingStatSq a`. -/
theorem hoeffdingSupSq_singleton_eq_hoeffdingStatSq {n : ℕ} (a : Fin n → Fin n → ℝ) :
    hoeffdingSupSq ({a} : Set (Fin n → Fin n → ℝ)) = hoeffdingStatSq a :=
  funext fun σ ↦ hoeffdingSupSq_singleton a σ

@[simp]
theorem hoeffdingStat_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun _ _ : Fin n ↦ (0 : ℝ)) σ = 0 := by
  simp [hoeffdingStat_def]

theorem hoeffdingStat_neg {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ -a i j) σ = -hoeffdingStat a σ := by
  simp [hoeffdingStat_def, Finset.sum_neg_distrib]

theorem hoeffdingStat_add {n : ℕ} (a b : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ a i j + b i j) σ = hoeffdingStat a σ + hoeffdingStat b σ := by
  simp [hoeffdingStat_def, Finset.sum_add_distrib]

theorem hoeffdingStat_sub {n : ℕ} (a b : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ a i j - b i j) σ = hoeffdingStat a σ - hoeffdingStat b σ := by
  simp [hoeffdingStat_def, Finset.sum_sub_distrib]

theorem hoeffdingStat_const_mul {n : ℕ} (c : ℝ) (a : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (fun i j ↦ c * a i j) σ = c * hoeffdingStat a σ := by
  simp [hoeffdingStat_def, Finset.mul_sum]

theorem hoeffdingStat_nonneg_of_mem_Icc_zero_one {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hoeffdingStat a σ :=
  Finset.sum_nonneg fun k _ ↦ (ha k (σ k)).1

theorem hoeffdingStatSq_nonneg {n : ℕ} (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hoeffdingStatSq a σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact expectation of `hoeffdingStat a` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_hoeffdingStat {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) :
    (∫ σ : Equiv.Perm (Fin n), hoeffdingStat a σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, a i j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hoeffdingStat_def]
  · rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
    have hcomm :
        ∑ σ : Equiv.Perm (Fin n), hoeffdingStat a σ =
          ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), a i (σ i) := Finset.sum_comm
    rw [hcomm]
    have hfib : ∀ i : Fin n,
        ∑ σ : Equiv.Perm (Fin n), a i (σ i) = ((n - 1).factorial : ℝ) * ∑ j : Fin n, a i j := by
      intro i
      have hpart :
          ∑ σ : Equiv.Perm (Fin n), a i (σ i) =
            ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
              a i (σ i) :=
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun σ : Equiv.Perm (Fin n) ↦ σ i)
          (fun _ _ ↦ Finset.mem_univ _) (fun σ ↦ a i (σ i))).symm
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
      have hcongr :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), a i (σ i) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), (a i j : ℝ) := by
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs with h
        · rw [h]
        · rfl
      rw [hcongr, Finset.sum_const]
      have hcard :
          #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)) = (n - 1).factorial := by
        have hinj :
            _root_.Set.InjOn (fun _ : Fin n ↦ j) (({i} : Finset (Fin n)) : _root_.Set (Fin n)) :=
          by simp
        have heq : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j) =
            Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
              ∀ x ∈ ({i} : Finset (Fin n)), σ x = (fun _ : Fin n ↦ j) x) := by
          ext σ; simp
        rw [heq]
        dsimp only
        have hcard1 :=
          Equiv.Perm.card_filter_eqOn_finset ({i} : Finset (Fin n)) (fun _ ↦ j) hinj
        simp only [Fintype.card_fin, Finset.card_singleton] at hcard1
        convert hcard1 using 2
        ext σ; simp
      rw [hcard, nsmul_eq_mul]
    simp_rw [hfib, ← Finset.mul_sum]
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
      ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hfac1_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    field_simp [hn_ne, hfac1_ne]

/-- Exact expectation of `hoeffdingStatSq a` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_hoeffdingStatSq {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) :
    (∫ σ : Equiv.Perm (Fin n), hoeffdingStatSq a σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 :=
  integral_hoeffdingStat (fun i j ↦ a i j ^ 2)

end Definitions

/-! ### 2. Bernstein upper-tail inequality (`Proposition 3.4`) -/

section SingleBernstein

/-- **Bernstein concentration inequality for a single Hoeffding statistic (`Proposition 3.4`)**:
for any matrix `a : Fin n → Fin n → ℝ` with entries in `[-1, 1]` and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[hoeffdingStat a] + t ≤ hoeffdingStat a σ} ≤
  Real.exp (-min (t / 32) (t ^ 2 / (128 * E[hoeffdingStatSq a])))`. -/
theorem hoeffdingStat_bernstein {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      Real.exp (-min (t / 32)
        (t ^ 2 / (128 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  have hR : ∀ r ∈ ({a} : Set (Fin n → Fin n → ℝ)), ∀ i j : Fin n, r i j ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro r rfl i j
    exact ha i j
  have hb := hoeffdingSup_bernstein hR ht
  simpa only [hoeffdingSup_singleton_eq_hoeffdingStat,
    hoeffdingSupSq_singleton_eq_hoeffdingStatSq] using hb

end SingleBernstein

/-! ### 3. Bennett–Poisson upper-tail inequality for non-negative matrices (`Theorem 3.3`) -/

section NonnegBennett

private lemma sum_posPart_hoeffdingStat_swap_le {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
        max (hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ) 0 ≤
      2 * (n : ℝ) *
        ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hoeffdingStat_def]
  · have hterm : ∀ i j : Fin n,
        max (hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ) 0 ≤
          a i (σ j) + a j (σ i) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [Equiv.swap_self]
        have hrefl : hoeffdingStat a (σ * Equiv.refl (Fin n)) = hoeffdingStat a σ := rfl
        rw [hrefl, sub_self, max_self]
        linarith [(ha i (σ i)).1]
      · have hdiff :
            hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ =
              a i (σ j) + a j (σ i) - a i (σ i) - a j (σ j) := by
          simp only [hoeffdingStat_def]
          rw [← Finset.sum_sub_distrib]
          have hrest : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, j} : Finset (Fin n)) →
              a k ((σ * Equiv.swap i j) k) - a k (σ k) = 0 := by
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hrest,
            Finset.sum_pair hij]
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        rw [hdiff]
        exact max_le (by linarith [(ha i (σ i)).1, (ha j (σ j)).1])
          (by linarith [(ha i (σ j)).1, (ha j (σ i)).1])
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc
      ∑ i : Fin n, ∑ j : Fin n,
          max (hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ) 0
          ≤ ∑ i : Fin n, ∑ j : Fin n, (a i (σ j) + a j (σ i)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, a i (σ j) := by
            simp_rw [Finset.sum_add_distrib]
            have hcomm : ∑ i : Fin n, ∑ j : Fin n, a j (σ i) =
                ∑ i : Fin n, ∑ j : Fin n, a i (σ j) := Finset.sum_comm
            rw [hcomm, two_mul]
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, a i j := by
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ a i j)
      _ = 2 * (n : ℝ) *
            ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
            rw [integral_hoeffdingStat]
            field_simp [hn_ne]

private lemma hoeffdingStat_swap_sub_le_two {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ ≤ 2 := by
  by_cases hij : i = j
  · subst hij
    rw [Equiv.swap_self]
    have hrefl : hoeffdingStat a (σ * Equiv.refl (Fin n)) = hoeffdingStat a σ := rfl
    rw [hrefl, sub_self]
    norm_num
  · have hdiff :
        hoeffdingStat a (σ * Equiv.swap i j) - hoeffdingStat a σ =
          a i (σ j) + a j (σ i) - a i (σ i) - a j (σ j) := by
      simp only [hoeffdingStat_def]
      rw [← Finset.sum_sub_distrib]
      have hrest : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, j} : Finset (Fin n)) →
          a k ((σ * Equiv.swap i j) k) - a k (σ k) = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hrest,
        Finset.sum_pair hij]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    rw [hdiff]
    linarith [(ha i (σ j)).2, (ha j (σ i)).2, (ha i (σ i)).1, (ha j (σ j)).1]

private lemma entropy_exp_hoeffdingStat_le_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {l : ℝ} (hl : 0 ≤ l) :
    (Equiv.Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * hoeffdingStat a σ)) ≤
      (4 * ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) *
        l ^ 2 * Real.exp (2 * l) *
        ∫ σ : Equiv.Perm (Fin n), Real.exp (l * hoeffdingStat a σ)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let f : Equiv.Perm (Fin n) → ℝ := hoeffdingStat a
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show (fun σ : Equiv.Perm (Fin 0) ↦ Real.exp (l * hoeffdingStat a σ)) = fun _ ↦ 1 from
      funext fun σ ↦ by simp [hoeffdingStat_def], MeasureTheory.Measure.entropy_const]
    simp [hoeffdingStat_def]
  · have hmls := entropy_exp_le_interchange_posPart hn_pos f hl
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsum_step :
        (∫ σ : Equiv.Perm (Fin n),
          Real.exp (l * f σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                max (f σ - f (σ * Equiv.swap i j)) 0 ∂μ) ≤
        2 * l * Real.exp (2 * l) *
          (2 * (n : ℝ) * ∫ τ : Equiv.Perm (Fin n), f τ ∂μ) *
          ∫ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) ∂μ := by
      dsimp only [μ, f]
      simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
      rw [← mul_assoc]
      have hcomm1 :
          ∑ σ : Equiv.Perm (Fin n),
              Real.exp (l * f σ) *
                ∑ i : Fin n, ∑ j : Fin n,
                  max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                    max (f σ - f (σ * Equiv.swap i j)) 0 =
            ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
              Real.exp (l * f σ) *
                max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                  max (f σ - f (σ * Equiv.swap i j)) 0 := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hrew_swap : ∀ i j : Fin n,
          (∑ σ : Equiv.Perm (Fin n),
            Real.exp (l * f σ) *
              max (1 - Real.exp (-l * (f σ - f (σ * Equiv.swap i j)))) 0 *
                max (f σ - f (σ * Equiv.swap i j)) 0) =
          ∑ σ : Equiv.Perm (Fin n),
            Real.exp (l * f σ) *
              max (Real.exp (l * (f (σ * Equiv.swap i j) - f σ)) - 1) 0 *
                max (f (σ * Equiv.swap i j) - f σ) 0 := by
        intro i j
        rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Equiv.coe_mulRight, mul_assoc, Equiv.swap_mul_self, mul_one]
        set d : ℝ := f (σ * Equiv.swap i j) - f σ
        rcases le_or_gt d 0 with hd | hd
        · have hd_max : max d 0 = 0 := max_eq_right hd
          simp [hd_max]
        · have h1 : max (1 - Real.exp (-l * d)) 0 = 1 - Real.exp (-l * d) :=
            max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hd.le)))
          have h2 : max (Real.exp (l * d) - 1) 0 = Real.exp (l * d) - 1 :=
            max_eq_left (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl hd.le)))
          rw [h1, h2]
          have hfd : f (σ * Equiv.swap i j) = f σ + d := by dsimp only [d]; ring
          rw [hfd, mul_add, Real.exp_add]
          have hexp_inv : Real.exp (l * d) * Real.exp (-l * d) = 1 := by
            rw [← Real.exp_add]
            simp
          calc
            Real.exp (l * f σ) * Real.exp (l * d) * ((1 - Real.exp (-l * d)) * max d 0)
                = Real.exp (l * f σ) *
                    ((Real.exp (l * d) - Real.exp (l * d) * Real.exp (-l * d)) * max d 0) := by
                  ring
            _ = Real.exp (l * f σ) * ((Real.exp (l * d) - 1) * max d 0) := by rw [hexp_inv]
      have hterm_le : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
          Real.exp (l * f σ) *
            max (Real.exp (l * (f (σ * Equiv.swap i j) - f σ)) - 1) 0 *
              max (f (σ * Equiv.swap i j) - f σ) 0 ≤
          2 * l * Real.exp (2 * l) * Real.exp (l * f σ) *
            max (f (σ * Equiv.swap i j) - f σ) 0 := by
        intro σ i j
        set d : ℝ := f (σ * Equiv.swap i j) - f σ
        have hd_le2 : d ≤ 2 := hoeffdingStat_swap_sub_le_two ha σ i j
        have hexp_bound : max (Real.exp (l * d) - 1) 0 ≤ 2 * l * Real.exp (2 * l) := by
          rcases le_or_gt d 0 with hd | hd
          · rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonneg_of_nonpos hl hd)))]
            positivity
          · rw [max_eq_left (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl hd.le)))]
            have h1 := Real.add_one_le_exp (-l * d)
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * d)).le
            have hexp_id : Real.exp (l * d) * Real.exp (-l * d) = 1 := by
              rw [← Real.exp_add]
              simp
            have h3 : Real.exp (l * d) - 1 ≤ l * d * Real.exp (l * d) := by linarith
            have h4 : l * d * Real.exp (l * d) ≤ 2 * l * Real.exp (2 * l) := by
              have hld_le : l * d ≤ 2 * l := by nlinarith
              have hexp_le : Real.exp (l * d) ≤ Real.exp (2 * l) := Real.exp_le_exp.mpr hld_le
              nlinarith [Real.exp_pos (l * d)]
            exact h3.trans h4
        have hnonneg_rest : 0 ≤ Real.exp (l * f σ) * max d 0 :=
          mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
        calc
          Real.exp (l * f σ) * max (Real.exp (l * d) - 1) 0 * max d 0
              = max (Real.exp (l * d) - 1) 0 * (Real.exp (l * f σ) * max d 0) := by ring
          _ ≤ (2 * l * Real.exp (2 * l)) * (Real.exp (l * f σ) * max d 0) :=
                mul_le_mul_of_nonneg_right hexp_bound hnonneg_rest
          _ = 2 * l * Real.exp (2 * l) * Real.exp (l * f σ) * max d 0 := by ring
      have hsum_bound :
          (∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
            Real.exp (l * f σ) *
              max (Real.exp (l * (f (σ * Equiv.swap i j) - f σ)) - 1) 0 *
                max (f (σ * Equiv.swap i j) - f σ) 0) ≤
          2 * l * Real.exp (2 * l) *
            (2 * (n : ℝ) *
              ((Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), f τ)) *
            ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) := by
        calc
          ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
              Real.exp (l * f σ) *
                max (Real.exp (l * (f (σ * Equiv.swap i j) - f σ)) - 1) 0 *
                  max (f (σ * Equiv.swap i j) - f σ) 0
              ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
                  2 * l * Real.exp (2 * l) * Real.exp (l * f σ) *
                    max (f (σ * Equiv.swap i j) - f σ) 0 :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                  Finset.sum_le_sum fun σ _ ↦ hterm_le σ i j
          _ = 2 * l * Real.exp (2 * l) *
                ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) *
                  ∑ i : Fin n, ∑ j : Fin n, max (f (σ * Equiv.swap i j) - f σ) 0 := by
                have hswap_back :
                    (∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
                      2 * l * Real.exp (2 * l) * Real.exp (l * f σ) *
                        max (f (σ * Equiv.swap i j) - f σ) 0) =
                    ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
                      2 * l * Real.exp (2 * l) * Real.exp (l * f σ) *
                        max (f (σ * Equiv.swap i j) - f σ) 0 := by
                  rw [Finset.sum_comm]
                  have hstep2 :
                      (∑ j : Fin n, ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
                        2 * l * Real.exp (2 * l) * Real.exp (l * f σ) *
                          max (f (σ * Equiv.swap i j) - f σ) 0) =
                      ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
                        2 * l * Real.exp (2 * l) * Real.exp (l * f σ) *
                          max (f (σ * Equiv.swap i j) - f σ) 0 :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  rw [hstep2, Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                rw [hswap_back]
                simp_rw [mul_assoc, ← Finset.mul_sum]
          _ ≤ 2 * l * Real.exp (2 * l) *
                ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) *
                  (2 * (n : ℝ) *
                    ((Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), f τ)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                have hsp := sum_posPart_hoeffdingStat_swap_le ha σ
                rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin] at hsp
                exact hsp
          _ = 2 * l * Real.exp (2 * l) *
                (2 * (n : ℝ) *
                  ((Nat.factorial n : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin n), f τ)) *
                ∑ σ : Equiv.Perm (Fin n), Real.exp (l * f σ) := by
                simp_rw [← Finset.sum_mul]
                ring
      rw [hcomm1]
      simp_rw [hrew_swap]
      refine mul_le_mul_of_nonneg_left hsum_bound (by positivity) |>.trans_eq ?_
      ring
    have hmul := mul_le_mul_of_nonneg_left hsum_step (div_nonneg hl (Nat.cast_nonneg n))
    refine hmls.trans (hmul.trans_eq ?_)
    field_simp [hn_ne]
    ring

/-- **Bennett–Poisson upper-tail inequality for non-negative Hoeffding statistics (`Theorem 3.3`)**:
for any matrix `a : Fin n → Fin n → ℝ` with entries in `[0, 1]` and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | E[hoeffdingStat a] + t < hoeffdingStat a σ} ≤
  Real.exp (-(t / 4) * Real.log (1 + t / (4 * E[hoeffdingStat a])))`. -/
theorem hoeffdingStat_bennett_nonneg {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t <
            hoeffdingStat a σ} ≤
      Real.exp (-(t / 4) *
        Real.log (1 + t / (4 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let f : Equiv.Perm (Fin n) → ℝ := hoeffdingStat a
  have hm_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n), f τ ∂μ :=
    integral_nonneg fun τ ↦ hoeffdingStat_nonneg_of_mem_Icc_zero_one ha τ
  have hp := herbst_poisson_tail_gt_of_entropy_nonneg
    (Equiv.Perm.integrable_uniformMeasure f)
    (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)
    (a := 4 * ∫ τ : Equiv.Perm (Fin n), f τ ∂μ)
    (mul_nonneg (by norm_num) hm_nn)
    (b := 2) (by norm_num)
    (fun l hl ↦ entropy_exp_hoeffdingStat_le_of_mem_Icc_zero_one ha hl) ht
  refine hp.trans_eq ?_
  dsimp only [f, μ]
  congr 2
  · ring
  · congr 1
    field_simp

end NonnegBennett

/-! ### 4. General centered Bennett inequality (`Theorem 3.1`) -/

section GeneralBennett

private lemma log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1 : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have h2 : Real.log (1 + x) ≤ Real.log ((1 + Real.sqrt x) ^ 2) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  linarith [Real.log_le_sub_one_of_pos (by linarith [Real.sqrt_nonneg x] : 0 < 1 + Real.sqrt x)]

private lemma two_log_one_add_sqrt_ge_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.log (1 + Real.sqrt x) := by
  have h1 : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have h2 : Real.log (1 + x) ≤ Real.log ((1 + Real.sqrt x) ^ 2) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  exact h2

/-- **Bennett concentration inequality for a centered Hoeffding statistic (`Theorem 3.1`)**:
for any matrix `a : Fin n → Fin n → ℝ` with entries in `[-1, 1]` and total sum
`∑ i, ∑ j, a i j = 0`, and any `t ≥ 0`,
`(Equiv.Perm.uniformMeasure (Fin n)).real {σ | t ≤ hoeffdingStat a σ} ≤
  2 * Real.exp (-(t / 36) * Real.log (1 + t / (36 * E[hoeffdingStatSq a])))`. -/
theorem hoeffdingStat_bennett {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    (hsum0 : (∑ i : Fin n, ∑ j : Fin n, a i j) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 36) *
        Real.log (1 + t / (36 *
          ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let V : ℝ := ∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun τ ↦ hoeffdingStatSq_nonneg a τ
  have hmean0 : (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂μ) = 0 := by
    rw [integral_hoeffdingStat, hsum0, mul_zero]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, neg_zero, add_zero, Real.log_one, mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [probReal_univ])
  · rcases hV_nn.eq_or_lt with hV0 | hV_pos
    · have hV0' : (∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq a τ ∂μ) = 0 := hV0.symm
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hemp : {σ : Equiv.Perm (Fin 0) | t ≤ hoeffdingStat a σ} = ∅ := by
          ext σ
          simp only [hoeffdingStat_def, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_le]
          exact ht_pos
        rw [hemp, measureReal_empty]
        positivity
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [integral_hoeffdingStatSq, mul_eq_zero, inv_eq_zero, or_iff_right hn_ne] at hV0'
        have ha0 : ∀ i j : Fin n, a i j = 0 := by
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg (a i j)).mp hV0'
          intro i j
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            sq_nonneg (a i j)).mp (hi0 i (Finset.mem_univ i))
          exact sq_eq_zero_iff.mp (hj0 j (Finset.mem_univ j))
        have hemp : {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} = ∅ := by
          ext σ
          simp only [hoeffdingStat_def, ha0, Finset.sum_const_zero, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_le]
          exact ht_pos
        rw [hemp, measureReal_empty]
        positivity
    · by_cases ht_small : t ≤ 72 * V
      · have hbern := hoeffdingStat_bernstein ha ht
        rw [hmean0, zero_add] at hbern
        have h1 : t / 36 * Real.log (1 + t / (36 * V)) ≤ t ^ 2 / (128 * V) := by
          have hlog := Real.log_le_sub_one_of_pos
            (by positivity : 0 < 1 + t / (36 * V))
          have hlog' : Real.log (1 + t / (36 * V)) ≤ t / (36 * V) := by linarith
          calc
            t / 36 * Real.log (1 + t / (36 * V))
                ≤ (t / 36) * (t / (36 * V)) :=
                  mul_le_mul_of_nonneg_left hlog' (by positivity)
            _ = t ^ 2 / (1296 * V) := by ring
            _ ≤ t ^ 2 / (128 * V) := by gcongr; norm_num
        have h2 : t / 36 * Real.log (1 + t / (36 * V)) ≤ t / 32 := by
          have h1x : 1 + t / (36 * V) ≤ 3 := by
            have : t / (36 * V) ≤ 2 := by
              rw [div_le_iff₀ (by positivity)]
              linarith
            linarith
          have hexp3 : (3 : ℝ) ≤ Real.exp (9 / 8) := by
            have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) 5
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
              Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
            norm_num at hsum
            linarith
          have hlog3 : Real.log (1 + t / (36 * V)) ≤ 9 / 8 := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            exact h1x.trans hexp3
          nlinarith
        have hmin : t / 36 * Real.log (1 + t / (36 * V)) ≤
            min (t / 32) (t ^ 2 / (128 * V)) := le_min h2 h1
        have hexp_le : Real.exp (-min (t / 32) (t ^ 2 / (128 * V))) ≤
            Real.exp (-(t / 36) * Real.log (1 + t / (36 * V))) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2le : Real.exp (-(t / 36) * Real.log (1 + t / (36 * V))) ≤
            2 * Real.exp (-(t / 36) * Real.log (1 + t / (36 * V))) := by
          linarith [Real.exp_pos (-(t / 36) * Real.log (1 + t / (36 * V)))]
        exact hbern.trans (hexp_le.trans h2le)
      · push Not at ht_small
        let s : ℝ := (140 / 331 : ℝ) * t
        have hs_pos : 0 < s := by dsimp only [s]; positivity
        have hs_gt_30V : 30 * V < s := by
          dsimp only [s]
          linarith
        let L : ℝ := Real.log (1 + s / (15 * V))
        have hL_pos : 0 < L := Real.log_pos (by linarith [show 0 < s / (15 * V) by positivity])
        let ρinv : ℝ := (9 / 4 : ℝ) * L
        have hρinv_pos : 0 < ρinv := by dsimp only [ρinv]; positivity
        let ρ : ℝ := ρinv⁻¹
        have hρ_pos : 0 < ρ := inv_pos.mpr hρinv_pos
        let aDown : Fin n → Fin n → ℝ := fun i j ↦ if |a i j| ≤ ρ then a i j else 0
        let aUp : Fin n → Fin n → ℝ := fun i j ↦ if ρ < |a i j| then |a i j| else 0
        have haDown_Icc : ∀ i j : Fin n, ρ⁻¹ * aDown i j ∈ Set.Icc (-1 : ℝ) 1 := by
          intro i j
          dsimp only [aDown]
          split_ifs with hle
          · refine abs_le.mp ?_
            rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos), inv_mul_le_iff₀ hρ_pos, mul_one]
            exact hle
          · simp
        have haUp_Icc : ∀ i j : Fin n, aUp i j ∈ Set.Icc (0 : ℝ) 1 := by
          intro i j
          dsimp only [aUp]
          split_ifs with hgt
          · exact ⟨abs_nonneg _, abs_le.mpr ⟨(ha i j).1, (ha i j).2⟩⟩
          · exact ⟨le_rfl, zero_le_one⟩
        have hf_le_sum : ∀ σ : Equiv.Perm (Fin n),
            hoeffdingStat a σ ≤ hoeffdingStat aDown σ + hoeffdingStat aUp σ := by
          intro σ
          simp only [hoeffdingStat_def, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [aDown, aUp]
          split_ifs with h1 h2 h2
          · linarith
          · linarith [abs_nonneg (a k (σ k))]
          · linarith [le_abs_self (a k (σ k))]
          · exact absurd (lt_of_not_ge h1) h2
        have hUp_le_sq : ∀ σ : Equiv.Perm (Fin n),
            hoeffdingStat aUp σ ≤ ρinv * hoeffdingStatSq a σ := by
          intro σ
          simp only [hoeffdingStat_def, hoeffdingStatSq_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [aUp]
          split_ifs with hgt
          · have h1 : 1 ≤ ρinv * |a k (σ k)| := by
              rw [← inv_le_iff_one_le_mul₀' hρinv_pos]
              exact hgt.le
            calc
              |a k (σ k)| = 1 * |a k (σ k)| := (one_mul _).symm
              _ ≤ (ρinv * |a k (σ k)|) * |a k (σ k)| :=
                    mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ = ρinv * a k (σ k) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
          · exact mul_nonneg hρinv_pos.le (sq_nonneg _)
        have hEUp_le_V :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) ≤ ρinv * V := by
          have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _) hUp_le_sq
          rw [integral_const_mul] at h1
          exact h1
        have hEDown_le :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aDown τ ∂μ) ≤ (3 / 20 : ℝ) * s := by
          have hdiff_le : ∀ τ : Equiv.Perm (Fin n),
              hoeffdingStat aDown τ - hoeffdingStat a τ ≤ hoeffdingStat aUp τ := by
            intro τ
            simp only [hoeffdingStat_def, ← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            dsimp only [aDown, aUp]
            split_ifs with h1 h2 h2
            · linarith
            · linarith [abs_nonneg (a k (τ k))]
            · linarith [neg_abs_le (a k (τ k))]
            · exact absurd (lt_of_not_ge h1) h2
          have hint_diff := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _) hdiff_le
          rw [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _), hmean0, sub_zero] at hint_diff
          have hL_le : L ≤ s / (15 * V) := by
            have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s / (15 * V))
            dsimp only [L]
            linarith
          have hprod : ρinv * V ≤ (3 / 20 : ℝ) * s := by
            calc
              ρinv * V = (9 / 4 : ℝ) * L * V := rfl
              _ ≤ (9 / 4 : ℝ) * (s / (15 * V)) * V := by gcongr
              _ = (3 / 20 : ℝ) * s := by field_simp [hV_pos.ne']; ring
          exact hint_diff.trans (hEUp_le_V.trans hprod)
        have hEUp_le_s :
            (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) < (3 / 14 : ℝ) * s := by
          have hL_sqrt : L ≤ 2 * Real.sqrt (s / (15 * V)) :=
            log_one_add_le_two_sqrt (by positivity)
          have hsq1 : ρinv * V ≤ (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) := by
            calc
              ρinv * V = (9 / 4 : ℝ) * L * V := rfl
              _ ≤ (9 / 4 : ℝ) * (2 * Real.sqrt (s / (15 * V))) * V := by gcongr
              _ = (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) := by ring
          have hsq2 : 21 * (Real.sqrt (s / (15 * V)) * V) < s := by
            have hlhs_nn : 0 ≤ 21 * (Real.sqrt (s / (15 * V)) * V) := by positivity
            have hsq_lt : (21 * (Real.sqrt (s / (15 * V)) * V)) ^ 2 < s ^ 2 := by
              calc
                (21 * (Real.sqrt (s / (15 * V)) * V)) ^ 2
                    = 441 * (Real.sqrt (s / (15 * V)) ^ 2 * V ^ 2) := by ring
                _ = 441 * ((s / (15 * V)) * V ^ 2) := by
                      rw [Real.sq_sqrt (by positivity)]
                _ = (441 / 15 : ℝ) * V * s := by field_simp [hV_pos.ne']
                _ < s * s := by nlinarith
                _ = s ^ 2 := by ring
            nlinarith
          have hcomb_up : (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) < (3 / 14 : ℝ) * s := by
            linarith
          exact hEUp_le_V.trans_lt (hsq1.trans_lt hcomb_up)
        have htail_down :
            μ.real {σ : Equiv.Perm (Fin n) |
              (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aDown τ ∂μ) + s ≤ hoeffdingStat aDown σ} ≤
              Real.exp (-(t / 36) * Real.log (1 + t / (36 * V))) := by
          have hb := hoeffdingStat_bernstein haDown_Icc
            (t := ρinv * s) (mul_nonneg hρinv_pos.le hs_pos.le)
          have hset_eq :
              {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aDown τ ∂μ) + s ≤ hoeffdingStat aDown σ} =
              {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), hoeffdingStat (fun i j ↦ ρinv * aDown i j) τ ∂μ) +
                  ρinv * s ≤ hoeffdingStat (fun i j ↦ ρinv * aDown i j) σ} := by
            ext σ
            simp only [Set.mem_ofPred_eq, hoeffdingStat_const_mul, integral_const_mul, ← mul_add]
            exact (mul_le_mul_iff_of_pos_left hρinv_pos).symm
          rw [hset_eq]
          have hsq_bound :
              (∫ τ : Equiv.Perm (Fin n),
                hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ ∂μ) ≤ ρinv ^ 2 * V := by
            have hpt : ∀ τ : Equiv.Perm (Fin n),
                hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ ≤
                  ρinv ^ 2 * hoeffdingStatSq a τ := by
              intro τ
              simp only [hoeffdingStatSq_def, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              dsimp only [aDown]
              split_ifs
              · ring_nf; rfl
              · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                positivity
            have hint := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
              (Equiv.Perm.integrable_uniformMeasure _) hpt
            rw [integral_const_mul] at hint
            exact hint
          have hρ_inv_eq : ρ⁻¹ = ρinv := inv_inv ρinv
          simp only [hρ_inv_eq] at hb
          have hL_le : L ≤ s / (15 * V) := by
            have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s / (15 * V))
            dsimp only [L]
            linarith
          have hVdown_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n),
              hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ ∂μ :=
            integral_nonneg fun τ ↦ hoeffdingStatSq_nonneg _ τ
          rcases hVdown_nn.eq_or_lt with h0 | hVdown_pos
          · have hpt0 : ∀ τ : Equiv.Perm (Fin n),
                hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ = 0 := by
              intro τ
              have hnn : ∀ τ', 0 ≤ hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ' :=
                fun τ' ↦ hoeffdingStatSq_nonneg _ τ'
              have hint0 :
                  (∫ τ' : Equiv.Perm (Fin n),
                    hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ' ∂μ) = 0 := h0.symm
              rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin,
                mul_eq_zero, inv_eq_zero,
                or_iff_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hint0
              exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hnn τ').mp hint0
                τ (Finset.mem_univ τ)
            have haDown0 : ∀ i j : Fin n, aDown i j = 0 := by
              intro i j
              obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ i = j := by
                by_cases hij : i = j
                · exact ⟨1, by simp [hij]⟩
                · exact ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
              have hσ0 := hpt0 σ
              simp only [hoeffdingStatSq_def] at hσ0
              have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
                sq_nonneg _).mp hσ0 i (Finset.mem_univ i)
              rw [hσ, sq_eq_zero_iff, mul_eq_zero, or_iff_right hρinv_pos.ne'] at hk
              exact hk
            have hfDown0 : hoeffdingStat (fun i j ↦ ρinv * aDown i j) = fun _ ↦ 0 :=
              funext fun τ ↦ by simp [hoeffdingStat_def, haDown0]
            have hemp :
                {σ : Equiv.Perm (Fin n) |
                  (∫ τ : Equiv.Perm (Fin n),
                    hoeffdingStat (fun i j ↦ ρinv * aDown i j) τ ∂μ) + ρinv * s ≤
                    hoeffdingStat (fun i j ↦ ρinv * aDown i j) σ} = ∅ := by
              ext σ
              simp only [hfDown0, integral_zero, zero_add, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false, not_le]
              positivity
            rw [hemp, measureReal_empty]
            exact Real.exp_nonneg _
          · have hmin_eq :
                min (ρinv * s / 32)
                  ((ρinv * s) ^ 2 / (128 *
                    ∫ τ : Equiv.Perm (Fin n),
                      hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ ∂μ)) =
                  ρinv * s / 32 := by
              refine min_eq_left ?_
              have hden_pos :
                  0 < 128 * ∫ τ : Equiv.Perm (Fin n),
                    hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ ∂μ :=
                mul_pos (by norm_num) hVdown_pos
              calc
                ρinv * s / 32
                    = (ρinv ^ 2 * s ^ 2) / (32 * ρinv * s) := by
                        field_simp [hρinv_pos.ne', hs_pos.ne']
                _ ≤ (ρinv * s) ^ 2 / (128 * (ρinv ^ 2 * V)) := by
                      have hmul_le : 128 * (ρinv ^ 2 * V) ≤ 32 * ρinv * s := by
                        have h1 : 4 * ρinv * V ≤ s := by
                          calc
                            4 * ρinv * V = 9 * L * V := by dsimp only [ρinv]; ring
                            _ ≤ 9 * (s / (15 * V)) * V := by gcongr
                            _ = (3 / 5 : ℝ) * s := by field_simp [hV_pos.ne']; ring
                            _ ≤ s := by linarith
                        nlinarith
                      have heq_num : (ρinv * s) ^ 2 = ρinv ^ 2 * s ^ 2 := by ring
                      rw [heq_num]
                      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_le
                _ ≤ (ρinv * s) ^ 2 / (128 *
                      ∫ τ : Equiv.Perm (Fin n),
                        hoeffdingStatSq (fun i j ↦ ρinv * aDown i j) τ ∂μ) := by
                      exact div_le_div_of_nonneg_left (by positivity) hden_pos
                        (mul_le_mul_of_nonneg_left hsq_bound (by norm_num))
            rw [hmin_eq] at hb
            have hexp_cmp :
                (t / 36) * Real.log (1 + t / (36 * V)) ≤ ρinv * s / 32 := by
              have harg_le : 1 + t / (36 * V) ≤ 1 + s / (15 * V) := by
                have h1 : t / (36 * V) ≤ s / (15 * V) := by
                  dsimp only [s]
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
                linarith
              have hlog_le : Real.log (1 + t / (36 * V)) ≤ L :=
                Real.log_le_log (by positivity) harg_le
              have hcoeff : t / 36 ≤ (9 / 128 : ℝ) * s := by
                dsimp only [s]
                linarith
              have hprod_eq : ρinv * s / 32 = ((9 / 128 : ℝ) * s) * L := by
                dsimp only [ρinv]
                ring
              rw [hprod_eq]
              exact mul_le_mul hcoeff hlog_le
                (Real.log_nonneg (by linarith [show 0 < t / (36 * V) by positivity]))
                (by positivity)
            exact hb.trans (Real.exp_le_exp.mpr (by linarith))
        have htail_up :
            μ.real {σ : Equiv.Perm (Fin n) |
              (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) + s < hoeffdingStat aUp σ} ≤
              Real.exp (-(t / 36) * Real.log (1 + t / (36 * V))) := by
          have hEUp_nn : 0 ≤ ∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ :=
            integral_nonneg fun τ ↦ hoeffdingStat_nonneg_of_mem_Icc_zero_one haUp_Icc τ
          rcases hEUp_nn.eq_or_lt with h0 | hEUp_pos
          · have hpt0 : ∀ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ = 0 := by
              intro τ
              have hnn : ∀ τ', 0 ≤ hoeffdingStat aUp τ' :=
                fun τ' ↦ hoeffdingStat_nonneg_of_mem_Icc_zero_one haUp_Icc τ'
              have hint0 : (∫ τ' : Equiv.Perm (Fin n), hoeffdingStat aUp τ' ∂μ) = 0 := h0.symm
              rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin,
                mul_eq_zero, inv_eq_zero,
                or_iff_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hint0
              exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hnn τ').mp hint0
                τ (Finset.mem_univ τ)
            have hemp :
                {σ : Equiv.Perm (Fin n) |
                  (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) + s <
                    hoeffdingStat aUp σ} = ∅ := by
              ext σ
              simp only [hpt0, integral_zero, zero_add, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false, not_lt]
              exact hs_pos.le
            rw [hemp, measureReal_empty]
            exact Real.exp_nonneg _
          · have hp := hoeffdingStat_bennett_nonneg haUp_Icc hs_pos.le
            have h1 :
                (t / 36) * Real.log (1 + t / (36 * V)) ≤
                  (s / 4) * Real.log (1 + s / (4 *
                    ∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ)) := by
              have hE_bound : 4 * (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) ≤
                  4 * ((9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V)) := by
                have hL_sqrt : L ≤ 2 * Real.sqrt (s / (15 * V)) :=
                  log_one_add_le_two_sqrt (by positivity)
                have hsq1 : ρinv * V ≤ (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) := by
                  calc
                    ρinv * V = (9 / 4 : ℝ) * L * V := rfl
                    _ ≤ (9 / 4 : ℝ) * (2 * Real.sqrt (s / (15 * V))) * V := by gcongr
                    _ = (9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V) := by ring
                linarith [hEUp_le_V]
              have hsqrt_le :
                  (5 / 6 : ℝ) * Real.sqrt (s / (15 * V)) ≤
                    s / (18 * (Real.sqrt (s / (15 * V)) * V)) := by
                have hnum_pos : 0 < Real.sqrt (s / (15 * V)) := Real.sqrt_pos.mpr (by positivity)
                rw [le_div_iff₀ (by positivity)]
                refine le_of_eq ?_
                calc
                  (5 / 6 : ℝ) * Real.sqrt (s / (15 * V)) *
                      (18 * (Real.sqrt (s / (15 * V)) * V))
                      = 15 * (Real.sqrt (s / (15 * V)) ^ 2 * V) := by ring
                  _ = 15 * ((s / (15 * V)) * V) := by rw [Real.sq_sqrt (by positivity)]
                  _ = s := by field_simp [hV_pos.ne']
              have hdiv_ge : (5 / 6 : ℝ) * Real.sqrt (s / (15 * V)) ≤
                  s / (4 * ∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) := by
                have h1 : s / (4 * ((9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V))) ≤
                    s / (4 * ∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) :=
                  div_le_div_of_nonneg_left hs_pos.le (by positivity) hE_bound
                have heq_den : 4 * ((9 / 2 : ℝ) * (Real.sqrt (s / (15 * V)) * V)) =
                    18 * (Real.sqrt (s / (15 * V)) * V) := by ring
                rw [heq_den] at h1
                exact hsqrt_le.trans h1
              have hlog_ge :
                  (1 / 3 : ℝ) * Real.log (1 + s / (15 * V)) ≤
                    Real.log (1 + s / (4 *
                      ∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ)) := by
                set x : ℝ := s / (15 * V)
                set u : ℝ := Real.sqrt x
                have hx_ge2 : 2 ≤ x := by
                  dsimp only [x]
                  rw [le_div_iff₀ (by positivity)]
                  linarith
                have hu_sq : u ^ 2 = x := Real.sq_sqrt (by positivity)
                have hu_ge1 : 1 ≤ u := by
                  have h1 : 1 ^ 2 ≤ u ^ 2 := by linarith
                  nlinarith [Real.sqrt_nonneg x]
                have hpoly : 1 + x ≤ (1 + (5 / 6 : ℝ) * u) ^ 3 := by
                  have hu3 : u ^ 3 = x * u := by
                    calc
                      u ^ 3 = u ^ 2 * u := by ring
                      _ = x * u := by rw [hu_sq]
                  have hexp :
                      (1 + (5 / 6 : ℝ) * u) ^ 3 =
                        1 + (5 / 2 : ℝ) * u + (25 / 12 : ℝ) * u ^ 2 + (125 / 216 : ℝ) * u ^ 3 := by
                    ring
                  rw [hexp, hu_sq, hu3]
                  nlinarith
                have hlog3 : Real.log (1 + x) ≤ ((3 : ℕ) : ℝ) * Real.log (1 + (5 / 6 : ℝ) * u) := by
                  rw [← Real.log_pow]
                  exact Real.log_le_log (by positivity) hpoly
                norm_num at hlog3
                have hmono := Real.log_le_log (by positivity : 0 < 1 + (5 / 6 : ℝ) * u)
                  (add_le_add_right hdiv_ge 1)
                linarith
              have harg_le : 1 + t / (36 * V) ≤ 1 + s / (15 * V) := by
                have h1 : t / (36 * V) ≤ s / (15 * V) := by
                  dsimp only [s]
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
                linarith
              have hlog_t : Real.log (1 + t / (36 * V)) ≤ Real.log (1 + s / (15 * V)) :=
                Real.log_le_log (by positivity) harg_le
              have hcoeff : t / 36 ≤ (s / 4) * (1 / 3) := by
                dsimp only [s]
                linarith
              calc
                (t / 36) * Real.log (1 + t / (36 * V))
                    ≤ ((s / 4) * (1 / 3)) * Real.log (1 + s / (15 * V)) :=
                      mul_le_mul hcoeff hlog_t
                        (Real.log_nonneg (by linarith [show 0 < t / (36 * V) by positivity]))
                        (by positivity)
                _ = (s / 4) * ((1 / 3 : ℝ) * Real.log (1 + s / (15 * V))) := by ring
                _ ≤ (s / 4) * Real.log (1 + s / (4 *
                      ∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ)) :=
                      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
            exact hp.trans (Real.exp_le_exp.mpr (by linarith))
        have hsub_union :
            {σ : Equiv.Perm (Fin n) | t ≤ hoeffdingStat a σ} ⊆
              {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aDown τ ∂μ) + s ≤ hoeffdingStat aDown σ} ∪
              {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n), hoeffdingStat aUp τ ∂μ) + s < hoeffdingStat aUp σ} := by
          intro σ hσ
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hσ ⊢
          by_contra hnot
          push Not at hnot
          have h1 := hf_le_sum σ
          have h2 : (331 / 140 : ℝ) * s = t := by dsimp only [s]; ring
          linarith [hEDown_le, hEUp_le_s, hnot.1, hnot.2]
        have hunion := (measureReal_mono hsub_union (measure_ne_top μ _)).trans
          (measureReal_union_le _ _)
        linarith

end GeneralBennett

/-! ### 5. Double-centering decomposition (`Remark 3.2`) -/

section DoubleCentering

/-- The double-centered matrix `d_{ij} = a_{ij} - n⁻¹ ∑_k (a_{ik} + a_{kj}) + n⁻² ∑_{k,l} a_{kl}`
associated with `a : Fin n → Fin n → ℝ` (`Remark 3.2`). -/
@[expose] noncomputable def doubleCenterMatrix {n : ℕ} (a : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, (a i k + a k j) +
    ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l

/-- Definitional unfolding of `doubleCenterMatrix`. -/
theorem doubleCenterMatrix_def {n : ℕ} (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    doubleCenterMatrix a i j =
      a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, (a i k + a k j) +
        ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l :=
  rfl

/-- Every row sum of `doubleCenterMatrix a` vanishes for `1 ≤ n`. -/
theorem sum_doubleCenterMatrix_row {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, doubleCenterMatrix a i j) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [doubleCenterMatrix_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hcomm : ∑ j : Fin n, ∑ k : Fin n, a k j = ∑ k : Fin n, ∑ j : Fin n, a k j :=
    Finset.sum_comm
  rw [hcomm]
  field_simp [hn_ne]
  ring

/-- Every column sum of `doubleCenterMatrix a` vanishes for `1 ≤ n`. -/
theorem sum_doubleCenterMatrix_col {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, doubleCenterMatrix a i j) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [doubleCenterMatrix_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hcomm : ∑ i : Fin n, ∑ k : Fin n, a i k = ∑ k : Fin n, ∑ i : Fin n, a i k :=
    Finset.sum_comm
  rw [hcomm]
  field_simp [hn_ne]
  ring

/-- Total entry sum of `doubleCenterMatrix a` vanishes for every `n : ℕ`. -/
theorem sum_doubleCenterMatrix {n : ℕ} (a : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, doubleCenterMatrix a i j) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · exact Finset.sum_eq_zero fun i _ ↦ sum_doubleCenterMatrix_row hn_pos a i

/-- The Hoeffding statistic of `doubleCenterMatrix a` equals
`hoeffdingStat a σ - E[hoeffdingStat a]` (`Remark 3.2`). -/
theorem hoeffdingStat_doubleCenterMatrix_eq_sub_integral {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hoeffdingStat (doubleCenterMatrix a) σ =
      hoeffdingStat a σ -
        ∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hoeffdingStat_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [integral_hoeffdingStat]
    simp only [hoeffdingStat_def, doubleCenterMatrix_def, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hperm : ∑ i : Fin n, ∑ k : Fin n, a k (σ i) = ∑ k : Fin n, ∑ j : Fin n, a k j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Equiv.sum_comp σ (fun j ↦ a k j)
    rw [hperm]
    field_simp [hn_ne]
    ring

/-- Entrywise bound `|doubleCenterMatrix a i j| ≤ 2` when `a_{ij} ∈ [0, 1]`. -/
theorem doubleCenterMatrix_mem_Icc_two_of_mem_Icc_zero_one {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1) (i j : Fin n) :
    doubleCenterMatrix a i j ∈ Set.Icc (-2 : ℝ) 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Fin.elim0 i
  · have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos'.ne'
    have hrow0 : 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, a i k :=
      mul_nonneg (inv_nonneg.mpr hn_pos'.le) (Finset.sum_nonneg fun k _ ↦ (ha i k).1)
    have hrow1 : (n : ℝ)⁻¹ * ∑ k : Fin n, a i k ≤ 1 := by
      calc
        (n : ℝ)⁻¹ * ∑ k : Fin n, a i k ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (ha i k).2)
            (inv_nonneg.mpr hn_pos'.le)
        _ = 1 := by simp [inv_mul_cancel₀ hn_ne]
    have hcol0 : 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, a k j :=
      mul_nonneg (inv_nonneg.mpr hn_pos'.le) (Finset.sum_nonneg fun k _ ↦ (ha k j).1)
    have hcol1 : (n : ℝ)⁻¹ * ∑ k : Fin n, a k j ≤ 1 := by
      calc
        (n : ℝ)⁻¹ * ∑ k : Fin n, a k j ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (ha k j).2)
            (inv_nonneg.mpr hn_pos'.le)
        _ = 1 := by simp [inv_mul_cancel₀ hn_ne]
    have htot0 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ (ha k l).1)
    have htot1 : ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l ≤ 1 := by
      calc
        ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l
            ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _k : Fin n, ∑ _l : Fin n, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ (ha k l).2)
                (by positivity)
        _ = 1 := by simp; field_simp [hn_ne]
    have hrew : doubleCenterMatrix a i j =
        a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, a i k - (n : ℝ)⁻¹ * ∑ k : Fin n, a k j +
          ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l := by
      simp only [doubleCenterMatrix_def, Finset.sum_add_distrib]
      ring
    rw [hrew]
    constructor <;> linarith [(ha i j).1, (ha i j).2]

/-- Sharp entrywise bound `|doubleCenterMatrix a i j| ≤ 4` for arbitrary `a_{ij} ∈ [-1, 1]`. -/
theorem doubleCenterMatrix_mem_Icc_four {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1) (i j : Fin n) :
    doubleCenterMatrix a i j ∈ Set.Icc (-4 : ℝ) 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Fin.elim0 i
  · have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos'.ne'
    have hrow : |(n : ℝ)⁻¹ * ∑ k : Fin n, a i k| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos')]
      calc
        (n : ℝ)⁻¹ * |∑ k : Fin n, a i k|
            ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |a i k| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos'.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ ↦ abs_le.mpr ⟨(ha i k).1, (ha i k).2⟩)
                (inv_nonneg.mpr hn_pos'.le)
        _ = 1 := by simp [inv_mul_cancel₀ hn_ne]
    have hcol : |(n : ℝ)⁻¹ * ∑ k : Fin n, a k j| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos')]
      calc
        (n : ℝ)⁻¹ * |∑ k : Fin n, a k j|
            ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |a k j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos'.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ ↦ abs_le.mpr ⟨(ha k j).1, (ha k j).2⟩)
                (inv_nonneg.mpr hn_pos'.le)
        _ = 1 := by simp [inv_mul_cancel₀ hn_ne]
    have htot : |((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc
        ((n : ℝ) ^ 2)⁻¹ * |∑ k : Fin n, ∑ l : Fin n, a k l|
            ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, |a k l| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _k : Fin n, ∑ _l : Fin n, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum fun k _ ↦
                Finset.sum_le_sum fun l _ ↦ abs_le.mpr ⟨(ha k l).1, (ha k l).2⟩
        _ = 1 := by simp; field_simp [hn_ne]
    have hrew : doubleCenterMatrix a i j =
        a i j - (n : ℝ)⁻¹ * ∑ k : Fin n, a i k - (n : ℝ)⁻¹ * ∑ k : Fin n, a k j +
          ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ l : Fin n, a k l := by
      simp only [doubleCenterMatrix_def, Finset.sum_add_distrib]
      ring
    rw [hrew]
    have hr := abs_le.mp hrow
    have hc := abs_le.mp hcol
    have ht' := abs_le.mp htot
    constructor <;> linarith [(ha i j).1, (ha i j).2]

/-- **Centered Bennett bound for non-negative Hoeffding statistics (`Remark 3.2`)**: when
`a_{ij} ∈ [0, 1]`, `|doubleCenterMatrix a i j| ≤ 2` gives constants `2 * 36 = 72` and
`36 / 2 = 18`. -/
theorem hoeffdingStat_centered_bennett_of_mem_Icc_zero_one {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 72) *
        Real.log (1 + t / (18 *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let d2 : Fin n → Fin n → ℝ := fun i j ↦ (1 / 2 : ℝ) * doubleCenterMatrix a i j
  have hd2_Icc : ∀ i j : Fin n, d2 i j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i j
    have h := doubleCenterMatrix_mem_Icc_two_of_mem_Icc_zero_one ha i j
    dsimp only [d2]
    constructor <;> linarith [h.1, h.2]
  have hd2_sum : (∑ i : Fin n, ∑ j : Fin n, d2 i j) = 0 := by
    simp only [d2, ← Finset.mul_sum, sum_doubleCenterMatrix, mul_zero]
  have hb := hoeffdingStat_bennett hd2_Icc hd2_sum (t := t / 2) (by positivity)
  have hset :
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
          hoeffdingStat a σ} =
      {σ : Equiv.Perm (Fin n) | t / 2 ≤ hoeffdingStat d2 σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, d2, hoeffdingStat_const_mul,
      hoeffdingStat_doubleCenterMatrix_eq_sub_integral]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hb.trans_eq ?_
  have hsq_eq :
      (∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq d2 τ ∂Equiv.Perm.uniformMeasure (Fin n)) =
        (1 / 4 : ℝ) *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [hoeffdingStatSq_def, d2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq_eq]
  congr 2
  congr 1
  · ring
  · congr 1
    field_simp
    ring

/-- **Centered Bennett bound for general Hoeffding statistics (`Remark 3.2`)**: for arbitrary
`a_{ij} ∈ [-1, 1]`, `|doubleCenterMatrix a i j| ≤ 4` gives constants `4 * 36 = 144` and
`36 / 4 = 9`. -/
theorem hoeffdingStat_centered_bennett {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, a i j ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            hoeffdingStat a σ} ≤
      2 * Real.exp (-(t / 144) *
        Real.log (1 + t / (9 *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n)))) := by
  let d4 : Fin n → Fin n → ℝ := fun i j ↦ (1 / 4 : ℝ) * doubleCenterMatrix a i j
  have hd4_Icc : ∀ i j : Fin n, d4 i j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i j
    have h := doubleCenterMatrix_mem_Icc_four ha i j
    dsimp only [d4]
    constructor <;> linarith [h.1, h.2]
  have hd4_sum : (∑ i : Fin n, ∑ j : Fin n, d4 i j) = 0 := by
    simp only [d4, ← Finset.mul_sum, sum_doubleCenterMatrix, mul_zero]
  have hb := hoeffdingStat_bennett hd4_Icc hd4_sum (t := t / 4) (by positivity)
  have hset :
      {σ : Equiv.Perm (Fin n) |
        (∫ τ : Equiv.Perm (Fin n), hoeffdingStat a τ ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
          hoeffdingStat a σ} =
      {σ : Equiv.Perm (Fin n) | t / 4 ≤ hoeffdingStat d4 σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, d4, hoeffdingStat_const_mul,
      hoeffdingStat_doubleCenterMatrix_eq_sub_integral]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hb.trans_eq ?_
  have hsq_eq :
      (∫ τ : Equiv.Perm (Fin n), hoeffdingStatSq d4 τ ∂Equiv.Perm.uniformMeasure (Fin n)) =
        (1 / 16 : ℝ) *
          ∫ τ : Equiv.Perm (Fin n),
            hoeffdingStatSq (doubleCenterMatrix a) τ ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [hoeffdingStatSq_def, d4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq_eq]
  congr 2
  congr 1
  · ring
  · congr 1
    field_simp
    ring

end DoubleCentering

end Papers.arxiv_2301_03096
