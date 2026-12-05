module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.NewmanRational
public import Papers.arxiv_2305_03677.IntervalAAA

/-!
# Continuum AAA Witnesses: Newman's `|x|`, Zero-Weight Separation, and `AaaxReachable` Paths

Constructive non-vacuity and separation witnesses for `Papers.arxiv_2305_03677.IntervalAAA`
under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2305_03677.barycentric_newman_abs_error_le`,
  `Papers.arxiv_2305_03677.barycentric_newman_abs_error_le_even`: exact barycentric Loewner
  realization and `3 * Real.exp (-Real.sqrt n)` error bounds for `Approximation.newmanRat n` on
  any strict subdivision of `[-1, 1]` (general `Fin (n + 2)` and sharp even-degree `Fin (n + 1)`).
* `Papers.arxiv_2305_03677.interval_zero_weight_eval_and_pole_witness`: separation between
  `activeSupport w = {0, 2}` and `Finset.univ` for `s = ![-1, 0, 1]`, `w = ![1, 0, -1]`, and
  `f x = 1 - x ^ 2` (`barycentricReval` evaluates to `0` vs `1`).
* `Papers.arxiv_2305_03677.aaaxReachable_id_witness`: `AaaxReachable.init` witness for `f = id`.
* `Papers.arxiv_2305_03677.aaaxReachable_step_save_witness`: `AaaxReachable.step_save` witness
  for `f x = x ^ 3` (`r₁(x) = x`).
* `Papers.arxiv_2305_03677.aaaxReachable_step_keep_witness`: `AaaxReachable.step_keep` witness
  for `f x = x ^ 2` with symmetric weights `w 1 = w 0` and pole at `0`.

## Source correspondence

`p.tex` and `aaax.m`:
* Section 3 / Fig. 7 (`|x|` rational approximation):
  `barycentric_newman_abs_error_le`, `barycentric_newman_abs_error_le_even`.
* `aaax.m:94-121` (`prz` / `reval`): `interval_zero_weight_eval_and_pole_witness`.
* `aaax.m:17-56` (`init`, `step_save`, `step_keep` paths): `aaaxReachable_id_witness`,
  `aaaxReachable_step_save_witness`, `aaaxReachable_step_keep_witness`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis PaperLib.NumericalAnalysis.Approximation

/-! ### 1. Barycentric Realization of Newman's Approximant for `|x|` -/

section NewmanWitness

private theorem newmanDenomP_eval_pos {n : ℕ} (_hn : 1 ≤ n) (x : ℝ) :
    0 < (newmanDenomP n).eval x :=
  eval_newmanDenomP_pos n x

private theorem newman_loewner_recovery {n m M : ℕ} (hn : 4 ≤ n)
    (hPdeg : (newmanNumP n).natDegree ≤ m) (hQdeg : (newmanDenomP n).natDegree ≤ m)
    {s : Fin (m + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1)
    {Z : Fin M → ℝ} (hZs : ∀ i j, Z i ≠ s j) :
    let w : Fin (m + 1) → ℝ :=
      fun j ↦ (newmanDenomP n).eval (s j) * barycentricPolyWeights Finset.univ s j
    barycentricDenPoly Finset.univ s w = newmanDenomP n ∧
      barycentricNumPoly Finset.univ s w (newmanRat n ∘ s) = newmanNumP n ∧ w ≠ 0 ∧
      barycentricLoewnerMatrix Z (newmanRat n ∘ Z) s (newmanRat n ∘ s) *ᵥ w = 0 ∧
      ∀ x : ℝ, barycentricPolyQuot Finset.univ s w (newmanRat n ∘ s) x = newmanRat n x := by
  have hQpos : ∀ x : ℝ, 0 < (newmanDenomP n).eval x :=
    fun x ↦ newmanDenomP_eval_pos (by omega) x
  obtain ⟨hden, hnum, hw0, hker, hquot⟩ := barycentric_loewner_rational_recovery
    (Z := Z) (F := newmanRat n ∘ Z) (z := s) (f := newmanRat n ∘ s) hs.strictMono.injective hZs
    hPdeg hQdeg (fun j ↦ (hQpos (s j)).ne') (fun i ↦ (hQpos (Z i)).ne')
    (fun i ↦ newmanRat_eq_eval_div n (Z i)) (fun j ↦ newmanRat_eq_eval_div n (s j))
  exact ⟨hden, hnum, hw0, hker, fun x ↦ by rw [hquot x, ← newmanRat_eq_eval_div]⟩

private theorem newman_weights_props {n m : ℕ} (hn : 1 ≤ n) {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1)
    (hden : barycentricDenPoly Finset.univ s
      (fun j ↦ (newmanDenomP n).eval (s j) * barycentricPolyWeights Finset.univ s j) =
        newmanDenomP n) :
    let w : Fin (m + 1) → ℝ :=
      fun j ↦ (newmanDenomP n).eval (s j) * barycentricPolyWeights Finset.univ s j
    (∀ j, w j ≠ 0) ∧ activeSupport w = Finset.univ ∧ ¬ HasBadPoleOnInterval s w := by
  intro w
  have hwj : ∀ j, w j ≠ 0 := fun j ↦ mul_ne_zero (newmanDenomP_eval_pos hn (s j)).ne'
    (barycentricPolyWeights_ne_zero hs.strictMono.injective.injOn (Finset.mem_univ j))
  have hsupp : activeSupport w = Finset.univ := by
    ext j; simp only [mem_activeSupport, Finset.mem_univ, iff_true]; exact hwj j
  refine ⟨hwj, hsupp, ?_⟩
  rintro ⟨x, -, hx⟩; rw [hsupp, hden] at hx; exact (newmanDenomP_eval_pos hn x).ne' hx

private theorem newman_error_props {n m : ℕ} (hn : 4 ≤ n) {s : Fin (m + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1) {w : Fin (m + 1) → ℝ}
    (hsupp : activeSupport w = Finset.univ)
    (hquot : ∀ x : ℝ, barycentricPolyQuot Finset.univ s w (newmanRat n ∘ s) x = newmanRat n x) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x| - barycentricPolyQuot Finset.univ s w (newmanRat n ∘ s) x)| ≤
        3 * Real.exp (-Real.sqrt n)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |(|x| - barycentricReval (activeSupport w) s w (newmanRat n ∘ s) x)| ≤
          3 * Real.exp (-Real.sqrt n)) := by
  have hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x| - barycentricPolyQuot Finset.univ s w (newmanRat n ∘ s) x)| ≤
        3 * Real.exp (-Real.sqrt n) :=
    fun x hx ↦ by rw [hquot x]; exact newman_abs_error_le hn hx
  refine ⟨hp, fun x hx ↦ ?_⟩
  rw [barycentricReval_activeSupport_eq_barycentricPolyQuot hs.strictMono.injective.injOn, hsupp]
  exact hp x hx

/-- Barycentric realization of Newman's rational approximant `newmanRat n` to `|x|` on any strict
subdivision `s : Fin (n + 2) → ℝ` of `[-1, 1]` for `n ≥ 4`. -/
theorem barycentric_newman_abs_error_le {n M : ℕ} (hn : 4 ≤ n) {s : Fin (n + 2) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1) {Z : Fin M → ℝ}
    (hZs : ∀ i j, Z i ≠ s j) :
    let P := newmanNumP n
    let Q := newmanDenomP n
    let r := newmanRat n
    let w : Fin (n + 2) → ℝ := fun j ↦ Q.eval (s j) * barycentricPolyWeights Finset.univ s j
    barycentricDenPoly Finset.univ s w = Q ∧
      barycentricNumPoly Finset.univ s w (r ∘ s) = P ∧
      w ≠ 0 ∧
      (∀ j, w j ≠ 0) ∧
      activeSupport w = Finset.univ ∧
      ¬ HasBadPoleOnInterval s w ∧
      barycentricLoewnerMatrix Z (r ∘ Z) s (r ∘ s) *ᵥ w = 0 ∧
      (∀ x : ℝ, barycentricPolyQuot Finset.univ s w (r ∘ s) x = r x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |(|x| - barycentricPolyQuot Finset.univ s w (r ∘ s) x)| ≤ 3 * Real.exp (-Real.sqrt n)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |(|x| - barycentricReval (activeSupport w) s w (r ∘ s) x)| ≤
          3 * Real.exp (-Real.sqrt n)) := by
  intro P Q r w
  obtain ⟨hden, hnum, hw0, hker, hquot⟩ := newman_loewner_recovery hn
    (natDegree_newmanNumP_le_succ n) ((natDegree_newmanDenomP_le n).trans (Nat.le_succ n)) hs hZs
  obtain ⟨hwj, hsupp, hbad⟩ := newman_weights_props (by omega) hs hden
  exact ⟨hden, hnum, hw0, hwj, hsupp, hbad, hker, hquot, newman_error_props hn hs hsupp hquot⟩

/-- Sharp even-degree barycentric realization of `newmanRat n` to `|x|` on any strict subdivision
`s : Fin (n + 1) → ℝ` of `[-1, 1]` for even `n ≥ 4`. -/
theorem barycentric_newman_abs_error_le_even {n M : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {s : Fin (n + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1)
    {Z : Fin M → ℝ} (hZs : ∀ i j, Z i ≠ s j) :
    let P := newmanNumP n
    let Q := newmanDenomP n
    let r := newmanRat n
    let w : Fin (n + 1) → ℝ := fun j ↦ Q.eval (s j) * barycentricPolyWeights Finset.univ s j
    barycentricDenPoly Finset.univ s w = Q ∧
      barycentricNumPoly Finset.univ s w (r ∘ s) = P ∧
      w ≠ 0 ∧
      (∀ j, w j ≠ 0) ∧
      activeSupport w = Finset.univ ∧
      ¬ HasBadPoleOnInterval s w ∧
      barycentricLoewnerMatrix Z (r ∘ Z) s (r ∘ s) *ᵥ w = 0 ∧
      (∀ x : ℝ, barycentricPolyQuot Finset.univ s w (r ∘ s) x = r x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |(|x| - barycentricPolyQuot Finset.univ s w (r ∘ s) x)| ≤ 3 * Real.exp (-Real.sqrt n)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |(|x| - barycentricReval (activeSupport w) s w (r ∘ s) x)| ≤
          3 * Real.exp (-Real.sqrt n)) := by
  intro P Q r w
  obtain ⟨hden, hnum, hw0, hker, hquot⟩ := newman_loewner_recovery hn
    (natDegree_newmanNumP_le_of_even heven) (natDegree_newmanDenomP_le n) hs hZs
  obtain ⟨hwj, hsupp, hbad⟩ := newman_weights_props (by omega) hs hden
  exact ⟨hden, hnum, hw0, hwj, hsupp, hbad, hker, hquot, newman_error_props hn hs hsupp hquot⟩

end NewmanWitness

/-! ### 2. Active-Support vs `Finset.univ` Separation Witness -/

section SeparationWitness

/-- Separation witness between `activeSupport w` and `Finset.univ`: for `s = ![-1, 0, 1]`,
`w = ![1, 0, -1]`, and `f x = 1 - x ^ 2`, restricting to `activeSupport w = {0, 2}` removes the
spurious root of `barycentricDenPoly Finset.univ` at `0` and separates `barycentricReval` at `0`
(`0` vs `1`). -/
theorem interval_zero_weight_eval_and_pole_witness :
    let s : Fin 3 → ℝ := ![-1, 0, 1]
    let w : Fin 3 → ℝ := ![1, 0, -1]
    let f : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    activeSupport w = {0, 2} ∧
      ¬ HasBadPoleOnInterval s w ∧
      (barycentricDenPoly Finset.univ s w).eval 0 = 0 ∧
      barycentricReval (activeSupport w) s w (f ∘ s) 0 = 0 ∧
      barycentricReval Finset.univ s w (f ∘ s) 0 = 1 ∧
      barycentricReval (activeSupport w) s w (f ∘ s) 0 ≠
        barycentricReval Finset.univ s w (f ∘ s) 0 := by
  intro s w f
  have hsupp : activeSupport w = {0, 2} := by
    ext j; fin_cases j <;> simp [mem_activeSupport, w]
  have hden_active : ∀ x : ℝ,
      (barycentricDenPoly (activeSupport w) s w).eval x = -2 := fun x ↦ by
    rw [hsupp, barycentricDenPoly_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide,
      show ({0, 2} : Finset (Fin 3)).erase 2 = {0} by decide]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_singleton]
    norm_num [s, w]; ring
  have hbad : ¬ HasBadPoleOnInterval s w := by
    rintro ⟨x, -, hx⟩; rw [hden_active x] at hx; norm_num at hx
  have hden_univ0 : (barycentricDenPoly Finset.univ s w).eval 0 = 0 := by
    rw [barycentricDenPoly_eq_mul_erase_of_weight_zero s (Finset.mem_univ 1) (rfl : w 1 = 0)]
    simp [s]
  have hnot : (0 : ℝ) ∉ s '' ↑(activeSupport w) := by
    rintro ⟨j, hj, h0⟩; rw [hsupp] at hj
    fin_cases j <;> simp at hj <;> norm_num [s] at h0
  have hreval_active : barycentricReval (activeSupport w) s w (f ∘ s) 0 = 0 := by
    rw [barycentricReval_of_notMem w (f ∘ s) hnot, hsupp, barycentricQuot_def, barycentricNum_def,
      barycentricDen_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [s, w, f]
  have hs_inj : Set.InjOn s (Finset.univ : Finset (Fin 3)) := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [s] at hij <;> rfl
  have hreval_univ : barycentricReval Finset.univ s w (f ∘ s) 0 = 1 := by
    rw [show (0 : ℝ) = s 1 from rfl, barycentricReval_node hs_inj w (f ∘ s) (Finset.mem_univ 1)]
    norm_num [s, f]
  refine ⟨hsupp, hbad, hden_univ0, hreval_active, hreval_univ, ?_⟩
  rw [hreval_active, hreval_univ]; norm_num

end SeparationWitness

/-! ### 3. `AaaxReachable` Non-Vacuity Witnesses -/

section ReachableWitnesses

private lemma initSupport_zero : initSupport 0 = -1 := by rw [initSupport_def]; rfl

private lemma initSupport_one : initSupport 1 = 1 := by rw [initSupport_def]; rfl

private lemma intervalSampleGrid_initSupport_apply (p : ℕ) (k : Fin p) :
    intervalSampleGrid initSupport p (0, k) = -1 + 2 * ((k.val : ℝ) + 1) / (p + 1 : ℝ) := by
  rw [intervalSampleGrid_apply, initSupport_def]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma intervalSampleGrid_initSupport_rev (p : ℕ) (k : Fin p) :
    intervalSampleGrid initSupport p (0, Fin.rev k) =
      -intervalSampleGrid initSupport p (0, k) := by
  rw [intervalSampleGrid_initSupport_apply, intervalSampleGrid_initSupport_apply, Fin.val_rev,
    Nat.cast_sub (by have := k.isLt; omega), Nat.cast_add, Nat.cast_one]
  have hp : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp]; ring

private lemma sum_intervalSampleGrid_initSupport_odd (p : ℕ) (g : ℝ → ℝ)
    (hg : ∀ x, g (-x) = -g x) :
    ∑ k : Fin p, g (intervalSampleGrid initSupport p (0, k)) = 0 := by
  have hsymm :=
    (Equiv.sum_comp Fin.revPerm (fun k ↦ g (intervalSampleGrid initSupport p (0, k)))).symm
  simp only [Fin.revPerm_apply] at hsymm
  have hneg : ∑ k : Fin p, g (intervalSampleGrid initSupport p (0, Fin.rev k)) =
      -∑ k : Fin p, g (intervalSampleGrid initSupport p (0, k)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalSampleGrid_initSupport_rev, hg]
  linarith

private lemma sum_aaaxInitGrid_eq (g : ℝ → ℝ) :
    ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), g (aaaxInitGrid r) =
      g (-1) + g 1 + ∑ k : Fin 10, g (-1 + 2 * ((k.val : ℝ) + 1) / 11) := by
  rw [Fintype.sum_sum_type, aaaxInitGrid_def]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [Fin.sum_univ_two, initSupport_zero, initSupport_one]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalSampleGrid_initSupport_apply]; norm_num

private lemma sum_aaaxInitGrid_odd (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), g (aaaxInitGrid r) = 0 := by
  rw [Fintype.sum_sum_type, aaaxInitGrid_def]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [Fin.sum_univ_two, initSupport_zero, initSupport_one, hg 1, neg_add_cancel, zero_add]
  exact sum_intervalSampleGrid_initSupport_odd 10 g hg

private lemma sum_aaaxSampleFlat_initSupport (g : ℝ → ℝ) :
    ∑ r : Fin (1 * aaaxSamplePerInterval 2), g (aaaxSampleFlat initSupport r) =
      ∑ k : Fin (aaaxSamplePerInterval 2),
        g (intervalSampleGrid initSupport (aaaxSamplePerInterval 2) (0, k)) := by
  have heq : ∑ r : Fin (1 * aaaxSamplePerInterval 2), g (aaaxSampleFlat initSupport r) =
      ∑ ik : Fin 1 × Fin (aaaxSamplePerInterval 2),
        g (intervalSampleGrid initSupport (aaaxSamplePerInterval 2) ik) := by
    rw [aaaxSampleFlat_def]
    exact Equiv.sum_comp (finProdFinEquiv (m := 1) (n := aaaxSamplePerInterval 2)).symm
      (fun ik ↦ g (intervalSampleGrid initSupport (aaaxSamplePerInterval 2) ik))
  rw [heq, Fintype.sum_prod_type, Fin.sum_univ_one]

private lemma sum_aaaxSampleFlat_initSupport_odd (g : ℝ → ℝ) (hg : ∀ x, g (-x) = -g x) :
    ∑ r : Fin (1 * aaaxSamplePerInterval 2), g (aaaxSampleFlat initSupport r) = 0 := by
  rw [sum_aaaxSampleFlat_initSupport]
  exact sum_intervalSampleGrid_initSupport_odd (aaaxSamplePerInterval 2) g hg

private lemma aaaxSampleFlat_initSupport_mem_Ioo (r : Fin (1 * aaaxSamplePerInterval 2)) :
    aaaxSampleFlat initSupport r ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [aaaxSampleFlat_apply]
  exact intervalSampleGrid_mem_Ioo isStrictIntervalSubdivision_initSupport _ _

private lemma norm_toLp_fin_two_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma aaaxWeights_init_pq_symm (f p q : ℝ → ℝ) (sgn : ℝ)
    (h0 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, f t - f (-1) = (p t - q t) * (t + 1))
    (h1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, f t - f 1 = (p t + q t) * (t - 1))
    (hpq : ∀ t : ℝ, p (-t) * q (-t) = -(p t * q t))
    (hstrict : (sgn = 1 ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (q t) ^ 2 < (p t) ^ 2) ∨
      (sgn = -1 ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (p t) ^ 2 < (q t) ^ 2)) :
    aaaxWeights f initSupport 1 = -sgn * aaaxWeights f initSupport 0 ∧
      aaaxWeights f initSupport 0 ≠ 0 := by
  let x := aaaxSampleFlat initSupport
  let A := barycentricLoewnerMatrix x (f ∘ x) initSupport (f ∘ initSupport)
  let w := aaaxWeights f initSupport
  let a : ℝ := ∑ r : Fin (1 * aaaxSamplePerInterval 2), (p (x r)) ^ 2
  let b : ℝ := ∑ r : Fin (1 * aaaxSamplePerInterval 2), (q (x r)) ^ 2
  have hA0 : ∀ r, A r 0 = p (x r) - q (x r) := fun r ↦ by
    have hm := aaaxSampleFlat_initSupport_mem_Ioo r
    dsimp only [A]; rw [barycentricLoewnerMatrix_apply]; dsimp only [Function.comp_apply]
    rw [initSupport_zero, sub_neg_eq_add, h0 _ hm, mul_div_cancel_right₀ _ (by linarith [hm.1])]
  have hA1 : ∀ r, A r 1 = p (x r) + q (x r) := fun r ↦ by
    have hm := aaaxSampleFlat_initSupport_mem_Ioo r
    dsimp only [A]; rw [barycentricLoewnerMatrix_apply]; dsimp only [Function.comp_apply]
    rw [initSupport_one, h1 _ hm, mul_div_cancel_right₀ _ (by linarith [hm.2])]
  have hquad : ∀ v : Fin 2 → ℝ, ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 =
      (v 0 + v 1) ^ 2 * a + (v 1 - v 0) ^ 2 * b := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ r : Fin (1 * aaaxSamplePerInterval 2),
        ‖(WithLp.toLp 2 (A *ᵥ v)) r‖ ^ 2 = (v 0 + v 1) ^ 2 * (p (x r)) ^ 2 +
          2 * (v 0 + v 1) * (v 1 - v 0) * (p (x r) * q (x r)) +
          (v 1 - v 0) ^ 2 * (q (x r)) ^ 2 := fun r ↦ by
      rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mulVec, dotProduct, Fin.sum_univ_two,
        hA0 r, hA1 r]; ring
    have hsum_add : ∑ r : Fin (1 * aaaxSamplePerInterval 2),
        ‖(WithLp.toLp 2 (A *ᵥ v)) r‖ ^ 2 =
        (v 0 + v 1) ^ 2 * a + 2 * (v 0 + v 1) * (v 1 - v 0) *
          (∑ r : Fin (1 * aaaxSamplePerInterval 2), p (x r) * q (x r)) +
          (v 1 - v 0) ^ 2 * b := by
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    dsimp only [x] at hsum_add
    rw [sum_aaaxSampleFlat_initSupport_odd (fun t ↦ p t * q t) hpq, mul_zero,
      add_zero] at hsum_add
    exact hsum_add
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -sgn / Real.sqrt 2]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (Finset.univ : Finset (Fin (1 * aaaxSamplePerInterval 2))).Nonempty :=
    ⟨⟨0, by rw [aaaxSamplePerInterval_two]; decide⟩, Finset.mem_univ _⟩
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_toLp_fin_two_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hstrict with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> field_simp <;> rw [h2] <;> ring
    nlinarith [norm_nonneg u]
  have hw_le : ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_loewnerMatrix_mulVec_aaaxWeights]
    exact minBarycentricLoewnerResidual_le_of_norm_eq_one _ _ _ _ hu_norm
  have hw_norm : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    rw [← norm_toLp_fin_two_sq, norm_toLp_aaaxWeights, one_pow]
  rw [hquad w, hquad u.ofLp] at hw_le
  change _ ≤ (1 / Real.sqrt 2 + -sgn / Real.sqrt 2) ^ 2 * a +
      (-sgn / Real.sqrt 2 - 1 / Real.sqrt 2) ^ 2 * b at hw_le
  rcases hstrict with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · have hba : b < a :=
      Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ hlt _ (aaaxSampleFlat_initSupport_mem_Ioo r)
    have hAu : (1 / Real.sqrt 2 + -1 / Real.sqrt 2) ^ 2 * a +
        (-1 / Real.sqrt 2 - 1 / Real.sqrt 2) ^ 2 * b = 2 * b := by
      rw [show (1 / Real.sqrt 2 + -1 / Real.sqrt 2 : ℝ) = 0 by ring, zero_pow two_ne_zero,
        zero_mul, zero_add]; field_simp; rw [h2]; ring
    rw [hAu, show (w 1 - w 0) ^ 2 = 2 - (w 0 + w 1) ^ 2 by linarith] at hw_le
    have hsq0 : (w 0 + w 1) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) (sub_pos.mpr hba)
    have hw1 : w 1 = -1 * w 0 := by linarith [sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))]
    exact ⟨hw1, fun (h0 : w 0 = 0) ↦ by rw [hw1, h0] at hw_norm; norm_num at hw_norm⟩
  · have hab : a < b :=
      Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ hlt _ (aaaxSampleFlat_initSupport_mem_Ioo r)
    have hAu : (1 / Real.sqrt 2 + -(-1) / Real.sqrt 2) ^ 2 * a +
        (-(-1) / Real.sqrt 2 - 1 / Real.sqrt 2) ^ 2 * b = 2 * a := by
      rw [show (-(-1 : ℝ) / Real.sqrt 2 - 1 / Real.sqrt 2 : ℝ) = 0 by ring,
        zero_pow two_ne_zero, zero_mul, add_zero]; field_simp; rw [h2]; ring
    rw [hAu, show (w 0 + w 1) ^ 2 = 2 - (w 1 - w 0) ^ 2 by linarith] at hw_le
    have hsq0 : (w 1 - w 0) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) (sub_pos.mpr hab)
    have hw1 : w 1 = -(-1) * w 0 := by
      linarith [sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))]
    exact ⟨hw1, fun (h0 : w 0 = 0) ↦ by rw [hw1, h0] at hw_norm; norm_num at hw_norm⟩

private lemma not_hasBadPoleOnInterval_scale_init {c : ℝ} (hc : c ≠ 0) :
    ¬ HasBadPoleOnInterval initSupport (c • initWeights) := by
  rintro ⟨x, -, hx⟩
  have hsupp : activeSupport (c • initWeights) = Finset.univ := by
    rw [activeSupport_smul hc, activeSupport_initWeights]
  rw [hsupp, barycentricDenPoly_smul_weights, initSupport_def, initWeights_def,
    Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hx
  rcases hx with rfl | h0
  · exact hc rfl
  · exact barycentricDenPoly_eval_fin_two_one_neg_one_ne_zero (by norm_num) x h0

/-- Initial-state `AaaxReachable.init` witness for `f = id`, `deg = 10`, and
`tol = 10 ^ (-13)`. -/
theorem aaaxReachable_id_witness :
    let f : ℝ → ℝ := id
    let deg : ℕ := 10
    let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    aaaxInitMean f = 0 ∧
      aaaxInitStd f = Real.sqrt (52 / 121) ∧
      0 < aaaxInitStd f ∧
      ¬ AaaxEarlyExit deg tol f ∧
      AaaxReachable f deg tol 1 initSupport 1 initSupport initWeights (aaaxInitStd f) := by
  intro f deg tol
  have hmean : aaaxInitMean f = 0 := by
    rw [aaaxInitMean_def, sum_aaaxInitGrid_odd f (fun _ ↦ rfl), zero_div]
  have hsum_sq :
      ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), (f (aaaxInitGrid r) - aaaxInitMean f) ^ 2 = 52 / 11 := by
    rw [hmean]; simp only [sub_zero, f, id_eq]; rw [sum_aaaxInitGrid_eq (fun x ↦ x ^ 2)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hstd : aaaxInitStd f = Real.sqrt (52 / 121) := by rw [aaaxInitStd_def, hsum_sq]; norm_num
  have hstd_pos : 0 < aaaxInitStd f := by rw [hstd]; exact Real.sqrt_pos.mpr (by norm_num)
  have hnot : ¬ AaaxEarlyExit deg tol f := by
    rw [aaaxEarlyExit_iff, hmean, abs_zero, mul_zero]; push Not
    exact ⟨by decide, hstd_pos.ne', hstd_pos⟩
  exact ⟨hmean, hstd, hstd_pos, hnot, AaaxReachable.init hnot⟩

/-- Decreasing-error pole-free `AaaxReachable.step_save` witness for `f x = x ^ 3`
with `r₁(x) = x`. -/
theorem aaaxReachable_step_save_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    let deg : ℕ := 10
    let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    let w : Fin 2 → ℝ := aaaxWeights f initSupport
    aaaxInitMean f = 0 ∧
      aaaxInitStd f = Real.sqrt (443092 / 1771561) ∧
      1 / 2 < aaaxInitStd f ∧
      ¬ AaaxEarlyExit deg tol f ∧
      w 1 = -w 0 ∧
      w 0 ≠ 0 ∧
      activeSupport w = Finset.univ ∧
      ¬ HasBadPoleOnInterval initSupport w ∧
      (∀ x : ℝ, barycentricReval (activeSupport w) initSupport w (f ∘ initSupport) x = x) ∧
      aaaxStepError (by decide : 0 < 1) f initSupport < aaaxInitStd f ∧
      ¬ AaaxShouldStop deg tol 2 2 False (aaaxStepError (by decide : 0 < 1) f initSupport)
        (aaaxStepError (by decide : 0 < 1) f initSupport) (aaaxFmax f initSupport) ∧
      ∃ s' : Fin 3 → ℝ,
        AaaxReachable f deg tol 2 s' 1 initSupport w
          (aaaxStepError (by decide : 0 < 1) f initSupport) := by
  intro f deg tol w
  have hmean : aaaxInitMean f = 0 := by
    rw [aaaxInitMean_def, sum_aaaxInitGrid_odd f (fun x ↦ by dsimp only [f]; ring), zero_div]
  have hsum6 :
      ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), (f (aaaxInitGrid r) - aaaxInitMean f) ^ 2 =
        443092 / 161051 := by
    rw [hmean]; simp only [sub_zero, f]; rw [sum_aaaxInitGrid_eq (fun x ↦ (x ^ 3) ^ 2)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  have hstd : aaaxInitStd f = Real.sqrt (443092 / 1771561) := by
    rw [aaaxInitStd_def, hsum6]; norm_num
  have hstd_gt : 1 / 2 < aaaxInitStd f := by
    rw [hstd, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot : ¬ AaaxEarlyExit deg tol f := by
    rw [aaaxEarlyExit_iff, hmean, abs_zero, mul_zero]; push Not
    exact ⟨by decide, by linarith, by linarith⟩
  obtain ⟨hw1, (hw0 : w 0 ≠ 0)⟩ := aaaxWeights_init_pq_symm f (fun t ↦ t ^ 2 + 1) id 1
    (fun t _ ↦ by dsimp only [f, id_eq]; ring) (fun t _ ↦ by dsimp only [f, id_eq]; ring)
    (fun t ↦ by dsimp only [id_eq]; ring)
    (Or.inl ⟨rfl, fun t _ ↦ by dsimp only [id_eq]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]⟩)
  have hw1' : w 1 = -w 0 := by simpa using hw1
  have hw_scale : w = w 0 • initWeights := by ext j; fin_cases j <;> simp [initWeights_def, hw1']
  have hsupp : activeSupport w = Finset.univ := by
    rw [hw_scale, activeSupport_smul hw0, activeSupport_initWeights]
  have hbad : ¬ HasBadPoleOnInterval initSupport w := by
    rw [hw_scale]; exact not_hasBadPoleOnInterval_scale_init hw0
  have hreval : ∀ z : ℝ,
      barycentricReval (activeSupport w) initSupport w (f ∘ initSupport) z = z := fun z ↦ by
    rw [barycentricReval_activeSupport_eq_barycentricPolyQuot
      isStrictIntervalSubdivision_initSupport.strictMono.injective.injOn, hsupp, hw_scale,
      barycentricPolyQuot_smul_weights _ _ hw0, eval_initSupport_initWeights]
    norm_num [f]; ring
  have herr_lt : aaaxStepError (by decide : 0 < 1) f initSupport < aaaxInitStd f := by
    rw [aaaxStepError_def]
    obtain ⟨ik, hik⟩ := @exists_eq_gridMaxError (Fin 1 × Fin (aaaxSamplePerInterval 2)) _
      ⟨(0, ⟨0, aaaxSamplePerInterval_pos 2⟩)⟩
      f (barycentricReval (activeSupport w) initSupport w (f ∘ initSupport))
      (intervalSampleGrid initSupport (aaaxSamplePerInterval 2))
    rw [← hik, hreval]
    have hmem := intervalSampleGrid_mem_Ioo isStrictIntervalSubdivision_initSupport
      (aaaxSamplePerInterval 2) ik
    set y := intervalSampleGrid initSupport (aaaxSamplePerInterval 2) ik
    have hy_sq : (y ^ 3 - y) ^ 2 ≤ 4 / 27 := by
      have hfac : 4 / 27 - (y ^ 3 - y) ^ 2 = (3 * y ^ 2 - 1) ^ 2 * (4 - 3 * y ^ 2) / 27 := by ring
      have hpos : 0 ≤ 4 - 3 * y ^ 2 := by nlinarith [hmem.1, hmem.2]
      linarith [show 0 ≤ (3 * y ^ 2 - 1) ^ 2 * (4 - 3 * y ^ 2) / 27 by positivity]
    have hy_lt : |f y - y| < 1 / 2 := by
      dsimp only [f]; rw [abs_lt]; constructor <;> by_contra hle <;> push Not at hle <;> nlinarith
    exact hy_lt.trans hstd_gt
  have herr_ge : 8 / 27 ≤ aaaxStepError (by decide : 0 < 1) f initSupport := by
    rw [aaaxStepError_def]
    let k4 : Fin (aaaxSamplePerInterval 2) := ⟨4, by rw [aaaxSamplePerInterval_two]; decide⟩
    have hle := @abs_sub_le_gridMaxError (Fin 1 × Fin (aaaxSamplePerInterval 2)) _
      ⟨(0, ⟨0, aaaxSamplePerInterval_pos 2⟩)⟩
      f (barycentricReval (activeSupport w) initSupport w (f ∘ initSupport))
      (intervalSampleGrid initSupport (aaaxSamplePerInterval 2)) (0, k4)
    have hk4_val : intervalSampleGrid initSupport (aaaxSamplePerInterval 2) (0, k4) = -1 / 3 := by
      rw [intervalSampleGrid_initSupport_apply, show k4.val = 4 from rfl,
        aaaxSamplePerInterval_two]; norm_num
    rw [hreval, hk4_val] at hle; norm_num [f] at hle; exact hle
  have hfmax_le : aaaxFmax f initSupport ≤ 1 := by
    rw [aaaxFmax_def]; refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨r, -, rfl⟩
    cases r with
    | inl j =>
      have hj :=
        abs_le.mpr (isStrictIntervalSubdivision_initSupport.isIntervalSubdivision.mem_Icc j)
      change |f (initSupport j)| ≤ 1; dsimp only [f]; rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hj
    | inr ik =>
      have hik := abs_le.mpr (Set.Ioo_subset_Icc_self
        (intervalSampleGrid_mem_Ioo isStrictIntervalSubdivision_initSupport _ ik))
      change |f (intervalSampleGrid initSupport (aaaxSamplePerInterval 2) ik)| ≤ 1
      dsimp only [f]; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hik
  have hcont : ¬ AaaxShouldStop deg tol 2 2 False
      (aaaxStepError (by decide : 0 < 1) f initSupport)
      (aaaxStepError (by decide : 0 < 1) f initSupport) (aaaxFmax f initSupport) := by
    rw [aaaxShouldStop_iff]; rintro (⟨_, _, hrel⟩ | heq | ⟨h10, _, _⟩)
    · have htol_lt : tol * aaaxFmax f initSupport < 8 / 27 := by
        nlinarith [hfmax_le, show (0 : ℝ) ≤ tol by norm_num [tol],
          show tol < 1 / 100 by norm_num [tol]]
      exact absurd (herr_ge.trans_lt (hrel.trans_lt htol_lt)) (lt_irrefl _)
    · omega
    · omega
  exact ⟨hmean, hstd, hstd_gt, hnot, hw1', hw0, hsupp, hbad, hreval, herr_lt, hcont,
    _, AaaxReachable.step_save (AaaxReachable.init hnot) (by decide : 0 < 1) hbad herr_lt hcont⟩

/-- Bad-pole fallback `AaaxReachable.step_keep` witness for `f x = x ^ 2` with symmetric weights
`w 1 = w 0` and pole at `0 ∈ [-1, 1]`. -/
theorem aaaxReachable_step_keep_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let deg : ℕ := 10
    let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    let w : Fin 2 → ℝ := aaaxWeights f initSupport
    aaaxInitMean f = 13 / 33 ∧
      aaaxInitStd f = Real.sqrt (5824 / 43923) ∧
      0 < aaaxInitStd f ∧
      ¬ AaaxEarlyExit deg tol f ∧
      w 1 = w 0 ∧
      w 0 ≠ 0 ∧
      activeSupport w = Finset.univ ∧
      (barycentricDenPoly (activeSupport w) initSupport w).eval 0 = 0 ∧
      HasBadPoleOnInterval initSupport w ∧
      ∃ s' : Fin 3 → ℝ,
        AaaxReachable f deg tol 2 s' 1 initSupport initWeights (aaaxInitStd f) := by
  intro f deg tol w
  have hmean : aaaxInitMean f = 13 / 33 := by
    rw [aaaxInitMean_def, sum_aaaxInitGrid_eq f]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, f]; norm_num
  have hsum_sq :
      ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), (f (aaaxInitGrid r) - aaaxInitMean f) ^ 2 =
        5824 / 3993 := by
    rw [hmean, sum_aaaxInitGrid_eq (fun x ↦ (f x - 13 / 33) ^ 2)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, f]; norm_num
  have hstd : aaaxInitStd f = Real.sqrt (5824 / 43923) := by
    rw [aaaxInitStd_def, hsum_sq]; norm_num
  have hstd_pos : 0 < aaaxInitStd f := by rw [hstd]; exact Real.sqrt_pos.mpr (by norm_num)
  have hnot : ¬ AaaxEarlyExit deg tol f := by
    rw [aaaxEarlyExit_iff, hmean]; push Not; refine ⟨by decide, hstd_pos.ne', ?_⟩
    have hlt1 : tol * |(13 / 33 : ℝ)| < 1 / 10 := by norm_num [tol]
    have hlt2 : (1 / 10 : ℝ) < Real.sqrt (5824 / 43923) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hstd]
  obtain ⟨hw1, (hw0 : w 0 ≠ 0)⟩ := aaaxWeights_init_pq_symm f id (fun _ ↦ 1) (-1)
    (fun t _ ↦ by dsimp only [f, id_eq]; ring) (fun t _ ↦ by dsimp only [f, id_eq]; ring)
    (fun t ↦ by dsimp only [id_eq]; ring)
    (Or.inr ⟨rfl, fun t ht ↦ by dsimp only [id_eq]; nlinarith [ht.1, ht.2]⟩)
  have hw1' : w 1 = w 0 := by simpa using hw1
  have hw_scale : w = w 0 • ![1, 1] := by ext j; fin_cases j <;> simp [hw1']
  have hsupp : activeSupport w = Finset.univ := by
    ext j; fin_cases j <;> simp [mem_activeSupport, hw0, hw1']
  have hden0 : (barycentricDenPoly (activeSupport w) initSupport w).eval 0 = 0 := by
    rw [hsupp, hw_scale, barycentricDenPoly_smul_weights, initSupport_def, Polynomial.eval_mul]
    have h0 : (barycentricDenPoly Finset.univ ![-1, 1] (![1, 1] : Fin 2 → ℝ)).eval 0 = 0 := by
      have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      rw [barycentricDenPoly_def, Fin.sum_univ_two, he0, he1]; norm_num
    rw [h0, mul_zero]
  have hbad : HasBadPoleOnInterval initSupport w := ⟨0, ⟨by norm_num, by norm_num⟩, hden0⟩
  have hcont : ¬ AaaxShouldStop deg tol 2 2 (HasBadPoleOnInterval initSupport w)
      (aaaxStepError (by decide : 0 < 1) f initSupport) (aaaxInitStd f)
      (aaaxFmax f initSupport) := by
    rw [aaaxShouldStop_iff]; rintro (⟨hnotbad, _, _⟩ | heq | ⟨h10, _, _⟩)
    · exact hnotbad hbad
    · omega
    · omega
  exact ⟨hmean, hstd, hstd_pos, hnot, hw1', hw0, hsupp, hden0, hbad, _,
    AaaxReachable.step_keep (AaaxReachable.init hnot) (by decide : 0 < 1) (Or.inl hbad) hcont⟩

end ReachableWitnesses

end Papers.arxiv_2305_03677
