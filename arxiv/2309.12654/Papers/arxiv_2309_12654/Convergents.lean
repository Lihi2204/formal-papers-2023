module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
public import Papers.arxiv_2309_12654.Basic

/-!
# $\theta$-Expansion Admissibility, Ergodicity, and Convergents

Formalization of Section 1 of Sebe, Lascu, and Selmi (`arXiv:2309.12654`) on top of
`Papers.«arxiv-2309.12654».Basic`:
1. Inverse branches (`thetaBranch`), finite expansions (`thetaFinEvalWithTail`, `thetaFinEval`),
   rescaling to `GenContFract.genGaussBranch`, and forward/converse admissibility `(i)`--`(ii)`.
2. Strong mixing (`isStronglyMixing_thetaMap`), weak mixing (`isWeaklyMixing_thetaMap`),
   ergodicity (`ergodic_thetaMap`), and strict stationarity of `thetaDigit m` under
   `thetaGaussMeasure m` (`1 ≤ m`).
3. Convergent numerators and denominators `(1.4)`--`(1.5)` (`thetaNum`, `thetaNumPrev`,
   `thetaDen`, `thetaDenPrev`), Cassini's law `(1.6)`, M\"obius tail representation `(1.7)`,
   error bounds `(1.8)`--`(1.9)`, denominator growth `(1.10)`, convergence of `thetaNum / thetaDen`
   on `thetaIrrationalSet m`, and infinite evaluations `thetaInfEval`.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaBranch`,
  `thetaFinEvalWithTail`,
  `thetaFinEval`,
  `thetaBranch_mul_thetaParam`,
  `thetaDigit_finite_admissible`,
  `thetaFinEval_admissible`.
- `isStronglyMixing_thetaMap`,
  `isWeaklyMixing_thetaMap`,
  `ergodic_thetaMap`,
  `map_shift_thetaDigit_thetaGaussMeasure`,
  `map_thetaDigit_succ_thetaGaussMeasure`.
- `thetaNum`,
  `thetaNumPrev`,
  `thetaDen`,
  `thetaDenPrev`,
  `thetaFinEval_eq_div`,
  `thetaNumPrev_mul_thetaDen_sub`,
  `thetaIrrationalSet_eq_mobius`,
  `abs_sub_convergent_eq`,
  `one_div_le_abs_sub_convergent`,
  `abs_sub_convergent_le`,
  `thetaParam_le_thetaDen_thetaDigit`,
  `half_mul_thetaParam_sq_le_thetaDen_thetaDigit`,
  `tendsto_thetaNum_div_thetaDen`,
  `thetaInfEval`,
  `tendsto_thetaFinEval`,
  `thetaInfEval_mem_thetaIrrationalSet`,
  `thetaDigit_thetaInfEval`,
  `iterate_thetaMap_thetaInfEval`.

## Source correspondence

- `main.tex` (Section 1, lines 48--190):
  - Finite/infinite $\theta$-expansions and admissibility `(i)`--`(ii)`:
    `thetaDigit_finite_admissible`,
    `thetaFinEval_admissible`,
    `tendsto_thetaFinEval`,
    `thetaInfEval_mem_thetaIrrationalSet`,
    `thetaDigit_thetaInfEval`.
  - Ergodicity and strict stationarity: `ergodic_thetaMap`,
    `map_shift_thetaDigit_thetaGaussMeasure`.
  - Equations `(1.4)`--`(1.10)`: `thetaNum`,
    `thetaDen`,
    `thetaNumPrev_mul_thetaDen_sub`,
    `thetaIrrationalSet_eq_mobius`,
    `abs_sub_convergent_eq`,
    `one_div_le_abs_sub_convergent`,
    `abs_sub_convergent_le`,
    `thetaParam_le_thetaDen_thetaDigit`,
    `half_mul_thetaParam_sq_le_thetaDen_thetaDigit`,
    `tendsto_thetaNum_div_thetaDen`.

-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Branches, Finite $\theta$-Expansions, and Admissibility -/

section BranchesAndFinEval
/-- Inverse $\theta$-expansion branch $t \mapsto (a \theta_m + t)^{-1}$. -/
noncomputable def thetaBranch (m a : ℕ) (t : ℝ) : ℝ := 1 / ((a : ℝ) * thetaParam m + t)
theorem thetaBranch_def (m a : ℕ) (t : ℝ) :
    thetaBranch m a t = 1 / ((a : ℝ) * thetaParam m + t) := rfl

/-- Exact rescaling linking `thetaBranch` to `GenContFract.genGaussBranch`. -/
theorem thetaBranch_mul_thetaParam (m a : ℕ) (u : ℝ) :
    thetaBranch m a (thetaParam m * u) =
      thetaParam m * GenContFract.genGaussBranch (m : ℝ) (a : ℝ) u := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [thetaBranch_def]
  · rw [thetaBranch_def, GenContFract.genGaussBranch_def]
    calc 1 / ((a : ℝ) * thetaParam m + thetaParam m * u)
        = (thetaParam m)⁻¹ / ((a : ℝ) + u) := by
          rw [mul_comm (a : ℝ) (thetaParam m), ← mul_add (thetaParam m), one_div, mul_inv,
            div_eq_mul_inv]
      _ = ((m : ℝ) * thetaParam m) / ((a : ℝ) + u) := by rw [natCast_mul_thetaParam_eq_inv hm]
      _ = thetaParam m * ((m : ℝ) / ((a : ℝ) + u)) := by ring

/-- Finite $\theta$-expansion with tail `t`, folding `thetaBranch m` on `[a 1, ..., a n]`. -/
noncomputable def thetaFinEvalWithTail (m : ℕ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  ((List.range n).map fun i ↦ a (i + 1)).foldr (thetaBranch m) t
theorem thetaFinEvalWithTail_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    thetaFinEvalWithTail m a n t =
      ((List.range n).map fun i ↦ a (i + 1)).foldr (thetaBranch m) t := rfl
@[simp, grind =] theorem thetaFinEvalWithTail_zero (m : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    thetaFinEvalWithTail m a 0 t = t := rfl
@[simp, grind =] theorem thetaFinEvalWithTail_one (m : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    thetaFinEvalWithTail m a 1 t = thetaBranch m (a 1) t := rfl
theorem thetaFinEvalWithTail_succ_left (m : ℕ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    thetaFinEvalWithTail m a (n + 1) t =
      thetaBranch m (a 1) (thetaFinEvalWithTail m (fun i ↦ a (i + 1)) n t) := by
  rw [thetaFinEvalWithTail_def, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.foldr_cons]; rfl
theorem thetaFinEvalWithTail_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    thetaFinEvalWithTail m a (n + 1) t =
      thetaFinEvalWithTail m a n (thetaBranch m (a (n + 1)) t) := by
  rw [thetaFinEvalWithTail_def, List.range_succ, List.map_append, List.map_singleton,
    List.foldr_append, List.foldr_cons, List.foldr_nil]; rfl
theorem thetaFinEvalWithTail_congr {m : ℕ} {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) (t : ℝ) :
    thetaFinEvalWithTail m a n t = thetaFinEvalWithTail m b n t := by
  have hmap : ((List.range n).map fun i ↦ a (i + 1)) = (List.range n).map fun i ↦ b (i + 1) :=
    List.map_congr_left fun i hi ↦ h (i + 1) (by omega) (by rw [List.mem_range] at hi; omega)
  rw [thetaFinEvalWithTail_def, thetaFinEvalWithTail_def, hmap]

/-- Finite $\theta$-expansion `[a 1 θ, ..., a n θ]` obtained by folding `thetaBranch m` from `0`. -/
noncomputable def thetaFinEval (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ := thetaFinEvalWithTail m a n 0
theorem thetaFinEval_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaFinEval m a n = thetaFinEvalWithTail m a n 0 := rfl
@[simp, grind =] theorem thetaFinEval_zero (m : ℕ) (a : ℕ → ℕ) : thetaFinEval m a 0 = 0 := rfl
@[simp, grind =] theorem thetaFinEval_one (m : ℕ) (a : ℕ → ℕ) :
    thetaFinEval m a 1 = 1 / ((a 1 : ℝ) * thetaParam m) := by
  simp [thetaFinEval_def, thetaBranch_def]
theorem thetaFinEval_succ_left (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaFinEval m a (n + 1) = thetaBranch m (a 1) (thetaFinEval m (fun i ↦ a (i + 1)) n) :=
  thetaFinEvalWithTail_succ_left m a n 0
theorem thetaFinEval_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaFinEval m a (n + 1) = thetaFinEvalWithTail m a n (thetaBranch m (a (n + 1)) 0) :=
  thetaFinEvalWithTail_succ m a n 0
theorem thetaFinEval_congr {m : ℕ} {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) : thetaFinEval m a n = thetaFinEval m b n :=
  thetaFinEvalWithTail_congr h 0

private lemma thetaFinEval_add (m : ℕ) (a : ℕ → ℕ) (n k : ℕ) :
    thetaFinEval m a (n + k) =
      thetaFinEvalWithTail m a n (thetaFinEval m (fun i ↦ a (n + i)) k) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega, thetaFinEval_succ_left,
      thetaFinEvalWithTail_succ_left, ih, show (fun i ↦ a (n + i + 1)) =
        (fun i ↦ a (n + 1 + i)) from funext fun i ↦ congrArg a (by omega)]

private lemma exists_rat_thetaFinEvalWithTail (m : ℕ) (a : ℕ → ℕ) (n : ℕ) (q : ℚ) :
    ∃ q' : ℚ, thetaFinEvalWithTail m a n (thetaParam m * (q : ℝ)) = thetaParam m * (q' : ℝ) := by
  induction n generalizing q with
  | zero => exact ⟨q, by simp⟩
  | succ n ih =>
    rw [thetaFinEvalWithTail_succ, thetaBranch_mul_thetaParam, GenContFract.genGaussBranch_def,
      show ((m : ℝ) / ((a (n + 1) : ℝ) + (q : ℝ))) =
        (((m : ℚ) / ((a (n + 1) : ℚ) + q) : ℚ) : ℝ) by push_cast; rfl]
    exact ih _

/-- Every finite evaluation `thetaFinEval m a n` lies outside `thetaIrrationalSet m` (`1 ≤ m`). -/
theorem thetaFinEval_notMem_thetaIrrationalSet {m : ℕ} (hm : 1 ≤ m)
    (a : ℕ → ℕ) (n : ℕ) : thetaFinEval m a n ∉ thetaIrrationalSet m := by
  obtain ⟨q, hq⟩ := exists_rat_thetaFinEvalWithTail m a n 0; rw [Rat.cast_zero, mul_zero] at hq
  have hdiv : thetaFinEval m a n / thetaParam m = (q : ℝ) := by
    rw [thetaFinEval_def, hq, mul_div_cancel_left₀ _ (thetaParam_ne_zero hm)]
  exact fun hmem ↦ Rat.not_irrational q (hdiv ▸ hmem.2)

private lemma thetaBranch_mem_Ioo_of_nonneg {m a : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ha : m ≤ a) (hstrict : 0 < t ∨ m + 1 ≤ a) :
    thetaBranch m a t ∈ Ioo 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm
  have hlt : (m : ℝ) < (a : ℝ) + t / thetaParam m := by
    rcases hstrict with hpos | ha1
    · have : (m : ℝ) ≤ a := Nat.cast_le.mpr ha; linarith [div_pos hpos hθ]
    · have h1 : (m : ℝ) + 1 ≤ a := by exact_mod_cast ha1
      linarith [div_nonneg ht0 hθ.le]
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : 0 < (a : ℝ) + t / thetaParam m := lt_trans hmpos hlt
  rw [show thetaBranch m a t = thetaParam m * GenContFract.genGaussBranch (m : ℝ) (a : ℝ)
      (t / thetaParam m) by rw [← thetaBranch_mul_thetaParam, mul_div_cancel₀ _ hθ.ne'],
    GenContFract.genGaussBranch_def]
  exact ⟨mul_pos hθ (div_pos hmpos hden),
    by simpa using mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hlt) hθ⟩

/-- Every branch `thetaBranch m a t` with `m ≤ a` and `0 ≤ t` maps into `[0, thetaParam m]`. -/
theorem thetaBranch_mem_Icc {m a : ℕ} (hm : 1 ≤ m) (ha : m ≤ a) {t : ℝ} (ht0 : 0 ≤ t) :
    thetaBranch m a t ∈ Icc 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm; have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hapos : (0 : ℝ) < a := lt_of_lt_of_le hmpos (by exact_mod_cast ha)
  rw [thetaBranch_def]
  refine ⟨div_nonneg zero_le_one (by positivity), ?_⟩
  calc 1 / ((a : ℝ) * thetaParam m + t) ≤ 1 / ((m : ℝ) * thetaParam m) :=
        one_div_le_one_div_of_le (mul_pos hmpos hθ)
          (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (m : ℝ) ≤ a) hθ.le])
    _ = thetaParam m := by rw [natCast_mul_thetaParam_eq_inv hm, one_div, inv_inv]

private lemma thetaFinEval_mem_Icc {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → m ≤ a j) (n : ℕ) : thetaFinEval m a n ∈ Icc 0 (thetaParam m) := by
  induction n generalizing a with
  | zero => simp [thetaParam_nonneg]
  | succ n ih =>
    rw [thetaFinEval_succ_left]
    exact thetaBranch_mem_Icc hm (ha 1 le_rfl) (ih (fun j hj ↦ ha (j + 1) (by omega))).1

private lemma thetaMap_thetaBranch {m a : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ico 0 (thetaParam m)) : thetaMap m (thetaBranch m a t) = t := by
  have hθ := thetaParam_pos hm
  rw [← mul_div_cancel₀ t hθ.ne', thetaBranch_mul_thetaParam, thetaMap_eq_mul_genGaussMap hm,
    ← Int.cast_natCast a, GenContFract.genGaussMap_genGaussBranch (Nat.cast_ne_zero.mpr (by omega))
      (a : ℤ) (div_nonneg ht.1 hθ.le) ((div_lt_one hθ).mpr ht.2)]

private lemma thetaDigit_thetaBranch {m a : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Ico 0 (thetaParam m)) : thetaDigit m (thetaBranch m a t) 1 = a := by
  have hθ := thetaParam_pos hm
  rw [← mul_div_cancel₀ t hθ.ne', thetaBranch_mul_thetaParam, thetaDigit_mul_theta hm _ le_rfl,
    Nat.sub_self, Function.iterate_zero_apply, ← Int.cast_natCast a,
    GenContFract.genGaussDigit_genGaussBranch (Nat.cast_ne_zero.mpr (by omega)) (a : ℤ)
      (div_nonneg ht.1 hθ.le) ((div_lt_one hθ).mpr ht.2), Int.toNat_natCast]

private lemma thetaStep_reconstruct {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : z ∈ Ioo 0 (thetaParam m)) :
    m ≤ thetaDigit m z 1 ∧ z = thetaBranch m (thetaDigit m z 1) (thetaMap m z) := by
  have hθ := thetaParam_pos hm; set u : ℝ := z / thetaParam m
  have hu0 : 0 < u := div_pos hz.1 hθ; have hu1 : u < 1 := (div_lt_one hθ).mpr hz.2
  have hdigZ := GenContFract.natCast_le_genGaussDigit m ⟨hu0, hu1.le⟩
  have hdig_eq : thetaDigit m z 1 = (GenContFract.genGaussDigit (m : ℝ) u).toNat := by
    rw [← mul_div_cancel₀ z hθ.ne', thetaDigit_mul_theta hm u le_rfl, Nat.sub_self,
      Function.iterate_zero_apply]
  have hcast : (thetaDigit m z 1 : ℝ) = (GenContFract.genGaussDigit (m : ℝ) u : ℝ) := by
    rw [hdig_eq]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ GenContFract.genGaussDigit _ u)
  refine ⟨by rw [hdig_eq]; omega, ?_⟩
  rw [show thetaMap m z = thetaParam m * GenContFract.genGaussMap (m : ℝ) u by
      rw [← mul_div_cancel₀ z hθ.ne', thetaMap_eq_mul_genGaussMap hm u],
    thetaBranch_mul_thetaParam, hcast,
    GenContFract.genGaussBranch_genGaussDigit_genGaussMap (Nat.cast_ne_zero.mpr (by omega)) u]
  exact (mul_div_cancel₀ z hθ.ne').symm

/-- Non-terminating orbit reconstruction `x = thetaFinEvalWithTail m (thetaDigit m x) n (T^n x)`.
-/
theorem thetaFinEvalWithTail_thetaDigit_iterate {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ico 0 (thetaParam m)) :
    ∀ n : ℕ, (∀ k, k < n → (thetaMap m)^[k] x ≠ 0) →
      (∀ k, 1 ≤ k → k ≤ n → m ≤ thetaDigit m x k) ∧
        x = thetaFinEvalWithTail m (thetaDigit m x) n ((thetaMap m)^[n] x)
  | 0, _ => ⟨fun _ h1 h2 ↦ by omega, by simp⟩
  | n + 1, hne => by
    obtain ⟨ih_dig, ih_eq⟩ :=
      thetaFinEvalWithTail_thetaDigit_iterate hm hx n fun k hk ↦ hne k (by omega)
    have hmem_n := iterate_thetaMap_mem_Ico hm hx n
    obtain ⟨hdig_step, hrec_step⟩ := thetaStep_reconstruct hm
      ⟨lt_of_le_of_ne hmem_n.1 (hne n (Nat.lt_succ_self n)).symm, hmem_n.2⟩
    rw [thetaDigit_iterate_thetaMap m n x le_rfl] at hdig_step hrec_step
    rw [← Function.iterate_succ_apply' (thetaMap m) n x] at hrec_step
    exact ⟨fun k hk1 hkn ↦ hkn.lt_or_eq.elim (fun h ↦ ih_dig k hk1 (by omega)) (· ▸ hdig_step),
      by rw [thetaFinEvalWithTail_succ, ← hrec_step]; exact ih_eq⟩

/-- Forward finite-expansion admissibility: a terminating orbit of `thetaMap m` on
`(0, thetaParam m)` has all digits `≥ m`, final digit `≥ m + 1`, and equals `thetaFinEval`. -/
theorem thetaDigit_finite_admissible {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo 0 (thetaParam m)) (hterm : (thetaMap m)^[n] x = 0)
    (hne : ∀ k, k < n → (thetaMap m)^[k] x ≠ 0) :
    (∀ k, 1 ≤ k → k ≤ n → m ≤ thetaDigit m x k) ∧
      m + 1 ≤ thetaDigit m x n ∧ x = thetaFinEval m (thetaDigit m x) n := by
  obtain ⟨hdig, heq⟩ := thetaFinEvalWithTail_thetaDigit_iterate hm (Ioo_subset_Ico_self hx) n hne
  rw [hterm] at heq; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; have hθ := thetaParam_pos hm
  have hmem_k := iterate_thetaMap_mem_Ico hm (Ioo_subset_Ico_self hx) k
  have hpos_k : 0 < (thetaMap m)^[k] x := lt_of_le_of_ne hmem_k.1 (hne k (Nat.lt_succ_self k)).symm
  let u : ℝ := (thetaMap m)^[k] x / thetaParam m
  have hmap_k : GenContFract.genGaussMap (m : ℝ) u = 0 := by
    have hmul : thetaParam m * GenContFract.genGaussMap (m : ℝ) u = 0 := by
      rw [← thetaMap_eq_mul_genGaussMap hm u, mul_div_cancel₀ _ hθ.ne',
        ← Function.iterate_succ_apply' (thetaMap m) k x]; exact hterm
    exact (mul_eq_zero.mp hmul).resolve_left hθ.ne'
  have hsum := GenContFract.genGaussDigit_add_genGaussMap (m : ℝ) u; rw [hmap_k, add_zero] at hsum
  have hgt : (m : ℝ) < (GenContFract.genGaussDigit (m : ℝ) u : ℝ) := by
    rw [hsum]; exact (lt_div_iff₀ (div_pos hpos_k hθ)).mpr
      (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hm) ((div_lt_one hθ).mpr hmem_k.2))
  have hdig_last : m + 1 ≤ thetaDigit m x (k + 1) := by
    rw [← thetaDigit_iterate_thetaMap m k x le_rfl, ← mul_div_cancel₀ ((thetaMap m)^[k] x) hθ.ne',
      thetaDigit_mul_theta hm u le_rfl, Nat.sub_self, Function.iterate_zero_apply]
    have : (m : ℤ) < GenContFract.genGaussDigit (m : ℝ) u := by exact_mod_cast hgt
    omega
  exact ⟨hdig, hdig_last, heq⟩

/-- Generalized tail admissibility for `thetaFinEvalWithTail m a n t`. -/
theorem thetaFinEvalWithTail_admissible {m : ℕ} (hm : 1 ≤ m) :
    ∀ (n : ℕ) (a : ℕ → ℕ) (t : ℝ), 0 ≤ t → t < thetaParam m →
      (∀ k, 1 ≤ k → k ≤ n → m ≤ a k) → (n = 0 ∨ 0 < t ∨ m + 1 ≤ a n) →
      let x := thetaFinEvalWithTail m a n t
      (n = 0 ∨ x ∈ Ioo 0 (thetaParam m)) ∧ (thetaMap m)^[n] x = t ∧
        (∀ k, k < n → (thetaMap m)^[k] x ≠ 0) ∧ (∀ k, 1 ≤ k → k ≤ n → thetaDigit m x k = a k)
  | 0, _, _, _, _, _, _ => ⟨Or.inl rfl, rfl, fun _ hk ↦ by omega, fun _ _ h0 ↦ by omega⟩
  | 1, a, t, ht0, ht1, ha, hstrict => by
    have hstrict1 : 0 < t ∨ m + 1 ≤ a 1 := by
      rcases hstrict with h0 | hpos | h1 <;> [omega; exact Or.inl hpos; exact Or.inr h1]
    have hx := thetaBranch_mem_Ioo_of_nonneg hm ht0 (ha 1 le_rfl le_rfl) hstrict1
    refine ⟨Or.inr hx, ?_, ?_, ?_⟩
    · rw [thetaFinEvalWithTail_one, Function.iterate_one]; exact thetaMap_thetaBranch hm ⟨ht0, ht1⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      exact hx.1.ne'
    · intro k hk1 hk0
      obtain rfl : k = 1 := by omega
      exact thetaDigit_thetaBranch hm ⟨ht0, ht1⟩
  | d + 2, a, t, ht0, ht1, ha, hstrict => by
    let a' : ℕ → ℕ := fun i ↦ a (i + 1)
    have hstrict' : d + 1 = 0 ∨ 0 < t ∨ m + 1 ≤ a' (d + 1) := by
      rcases hstrict with h0 | hpos | h1
      · omega
      · exact Or.inr (Or.inl hpos)
      · exact Or.inr (Or.inr h1)
    obtain ⟨hy0, hy_map, hy_ne, hy_dig⟩ := thetaFinEvalWithTail_admissible hm (d + 1) a' t ht0 ht1
      (fun k _ _ ↦ ha (k + 1) (by omega) (by omega)) hstrict'
    have hy := hy0.resolve_left (by omega)
    have hx := thetaBranch_mem_Ioo_of_nonneg hm hy.1.le (ha 1 le_rfl (by omega)) (Or.inl hy.1)
    have hmap1 := thetaMap_thetaBranch (a := a 1) hm (Ioo_subset_Ico_self hy)
    have hdig1 := thetaDigit_thetaBranch (a := a 1) hm (Ioo_subset_Ico_self hy)
    dsimp only; rw [thetaFinEvalWithTail_succ_left]
    refine ⟨Or.inr hx, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hmap1]; exact hy_map
    · intro k hk
      rcases k with _ | s
      · exact hx.1.ne'
      · rw [Function.iterate_succ_apply, hmap1]; exact hy_ne s (by omega)
    · intro k hk1 hkd
      rcases k with _ | _ | s
      · omega
      · exact hdig1
      · rw [show s + 2 = 1 + (s + 1) by omega, ← thetaDigit_iterate_thetaMap m 1 _ (by omega),
          Function.iterate_one, hmap1]
        simpa [a', add_comm 1 (s + 1)] using hy_dig (s + 1) (by omega) (by omega)

/-- Converse finite-expansion admissibility: any sequence with `a k ≥ m` (`1 ≤ k < n`) and
`a n ≥ m + 1` evaluates to `(0, thetaParam m)`, terminates at `n`, and recovers `a 1..a n`. -/
theorem thetaFinEval_admissible {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ k, 1 ≤ k → k < n → m ≤ a k) (han : m + 1 ≤ a n) :
    let x := thetaFinEval m a n
    x ∈ Ioo 0 (thetaParam m) ∧ (thetaMap m)^[n] x = 0 ∧
      (∀ k, k < n → (thetaMap m)^[k] x ≠ 0) ∧ (∀ k, 1 ≤ k → k ≤ n → thetaDigit m x k = a k) := by
  obtain ⟨hx0, hmap, hne, hdig⟩ := thetaFinEvalWithTail_admissible hm n a 0 le_rfl
    (thetaParam_pos hm)
    (fun k hk1 hkn ↦ hkn.lt_or_eq.elim (ha k hk1) (fun h ↦ by subst h; omega))
    (Or.inr (Or.inr han))
  exact ⟨hx0.resolve_left (by omega), hmap, hne, hdig⟩
end BranchesAndFinEval

/-! ### 2. Ergodicity, Strong Mixing, and Strict Stationarity of Digits -/

section ErgodicityAndStationarity
/-- Strong mixing of `(thetaMap m, thetaGaussMeasure m)` for every `1 ≤ m`. -/
theorem isStronglyMixing_thetaMap {m : ℕ} (hm : 1 ≤ m) :
    IsStronglyMixing (thetaMap m) (thetaGaussMeasure m) :=
  MeasurePreserving.isStronglyMixing_of_semiconj
    ⟨measurable_const_mul _, map_mul_thetaParam_genGaussMeasure hm⟩
    (GenContFract.isStronglyMixing_genGaussMap hm) (measurable_thetaMap m)
    fun y ↦ (thetaMap_eq_mul_genGaussMap hm y).symm
/-- Weak mixing of `(thetaMap m, thetaGaussMeasure m)` for every `1 ≤ m`. -/
theorem isWeaklyMixing_thetaMap {m : ℕ} (hm : 1 ≤ m) :
    IsWeaklyMixing (thetaMap m) (thetaGaussMeasure m) :=
  (isStronglyMixing_thetaMap hm).isWeaklyMixing
/-- Ergodicity of `(thetaMap m, thetaGaussMeasure m)` for every `1 ≤ m`. -/
theorem ergodic_thetaMap {m : ℕ} (hm : 1 ≤ m) :
    Ergodic (thetaMap m) (thetaGaussMeasure m) := (isStronglyMixing_thetaMap hm).ergodic

/-- Strict stationarity of `(thetaDigit m · n)_{n ≥ 1}` under `thetaGaussMeasure m` (`1 ≤ m`). -/
theorem map_shift_thetaDigit_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Measure.map (fun x (i : ℕ) ↦ thetaDigit m x (k + i + 1)) (thetaGaussMeasure m) =
      Measure.map (fun x (i : ℕ) ↦ thetaDigit m x (i + 1)) (thetaGaussMeasure m) := by
  let Φ : ℝ → (ℕ → ℕ) := fun x i ↦ thetaDigit m x (i + 1)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦ measurable_thetaDigit m (i + 1)
  have hcomp : (fun x (i : ℕ) ↦ thetaDigit m x (k + i + 1)) = Φ ∘ (thetaMap m)^[k] := by
    ext x i; simp only [Φ, Function.comp_apply]
    rw [thetaDigit_iterate_thetaMap m k x (by omega), add_assoc]
  rw [hcomp, ← Measure.map_map hΦ ((measurable_thetaMap m).iterate k),
    (measurePreserving_iterate_thetaMap hm k).map_eq]

/-- Stationarity of 1D marginals of `thetaDigit m` under `thetaGaussMeasure m` (`1 ≤ m`). -/
theorem map_thetaDigit_succ_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Measure.map (thetaDigit m · (n + 1)) (thetaGaussMeasure m) =
      Measure.map (thetaDigit m · 1) (thetaGaussMeasure m) := by
  have hcomp : (thetaDigit m · (n + 1)) = (thetaDigit m · 1) ∘ (thetaMap m)^[n] := by
    ext x; simp only [Function.comp_apply]; rw [thetaDigit_iterate_thetaMap m n x le_rfl]
  rw [hcomp, ← Measure.map_map (measurable_thetaDigit m 1) ((measurable_thetaMap m).iterate n),
    (measurePreserving_iterate_thetaMap hm n).map_eq]
end ErgodicityAndStationarity

/-! ### 3. Convergents `(1.4)`--`(1.10)` and Infinite $\theta$-Expansions -/

section ConvergentsAndInfEval
/-- The $n$-th $\theta$-convergent numerator $p_n$ ($p_{-1} = 1$, $p_0 = 0$). -/
noncomputable def thetaNum (m : ℕ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0 | 1 => 1
  | n + 2 => (a (n + 2) : ℝ) * thetaParam m * thetaNum m a (n + 1) + thetaNum m a n
/-- The previous $\theta$-convergent numerator $p_{n-1}$ (`1` at `n = 0`). -/
noncomputable def thetaNumPrev (m : ℕ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1 | n + 1 => thetaNum m a n
/-- The $n$-th $\theta$-convergent denominator $q_n$ ($q_{-1} = 0$, $q_0 = 1$). -/
noncomputable def thetaDen (m : ℕ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1 | 1 => (a 1 : ℝ) * thetaParam m
  | n + 2 => (a (n + 2) : ℝ) * thetaParam m * thetaDen m a (n + 1) + thetaDen m a n
/-- The previous $\theta$-convergent denominator $q_{n-1}$ (`0` at `n = 0`). -/
noncomputable def thetaDenPrev (m : ℕ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0 | n + 1 => thetaDen m a n

theorem thetaNum_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : thetaNum m a n = match n with
    | 0 => 0 | 1 => 1
    | k + 2 => (a (k + 2) : ℝ) * thetaParam m * thetaNum m a (k + 1) + thetaNum m a k := by
  rcases n with _ | _ | k <;> rfl
theorem thetaNumPrev_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaNumPrev m a n = match n with | 0 => 1 | k + 1 => thetaNum m a k := by cases n <;> rfl
theorem thetaDen_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : thetaDen m a n = match n with
    | 0 => 1 | 1 => (a 1 : ℝ) * thetaParam m
    | k + 2 => (a (k + 2) : ℝ) * thetaParam m * thetaDen m a (k + 1) + thetaDen m a k := by
  rcases n with _ | _ | k <;> rfl
theorem thetaDenPrev_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaDenPrev m a n = match n with | 0 => 0 | k + 1 => thetaDen m a k := by cases n <;> rfl

@[simp, grind =] theorem thetaNum_zero (m : ℕ) (a : ℕ → ℕ) : thetaNum m a 0 = 0 := rfl
@[simp, grind =] theorem thetaNum_one (m : ℕ) (a : ℕ → ℕ) : thetaNum m a 1 = 1 := rfl
@[simp, grind =] theorem thetaNumPrev_zero (m : ℕ) (a : ℕ → ℕ) : thetaNumPrev m a 0 = 1 := rfl
@[simp, grind =] theorem thetaNumPrev_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaNumPrev m a (n + 1) = thetaNum m a n := rfl
theorem thetaNum_add_two (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : thetaNum m a (n + 2) =
    (a (n + 2) : ℝ) * thetaParam m * thetaNum m a (n + 1) + thetaNum m a n := rfl
theorem thetaNum_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : thetaNum m a (n + 1) =
    (a (n + 1) : ℝ) * thetaParam m * thetaNum m a n + thetaNumPrev m a n := by
  cases n with | zero => simp | succ k => rfl
@[simp, grind =] theorem thetaDen_zero (m : ℕ) (a : ℕ → ℕ) : thetaDen m a 0 = 1 := rfl
@[simp, grind =] theorem thetaDen_one (m : ℕ) (a : ℕ → ℕ) :
    thetaDen m a 1 = (a 1 : ℝ) * thetaParam m := rfl
@[simp, grind =] theorem thetaDenPrev_zero (m : ℕ) (a : ℕ → ℕ) : thetaDenPrev m a 0 = 0 := rfl
@[simp, grind =] theorem thetaDenPrev_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaDenPrev m a (n + 1) = thetaDen m a n := rfl
theorem thetaDen_add_two (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : thetaDen m a (n + 2) =
    (a (n + 2) : ℝ) * thetaParam m * thetaDen m a (n + 1) + thetaDen m a n := rfl
theorem thetaDen_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : thetaDen m a (n + 1) =
    (a (n + 1) : ℝ) * thetaParam m * thetaDen m a n + thetaDenPrev m a n := by
  cases n with | zero => simp | succ k => rfl

theorem thetaNum_congr {m : ℕ} {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    thetaNum m a n = thetaNum m b n ∧ thetaNumPrev m a n = thetaNumPrev m b n := by
  induction n with
  | zero => simp
  | succ n ih => obtain ⟨hn, hp⟩ := ih fun j hj1 hjn ↦ h j hj1 (by omega)
                 exact ⟨by rw [thetaNum_succ, thetaNum_succ, hn, hp, h (n + 1) (by omega) le_rfl],
                   hn⟩
theorem thetaDen_congr {m : ℕ} {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    thetaDen m a n = thetaDen m b n ∧ thetaDenPrev m a n = thetaDenPrev m b n := by
  induction n with
  | zero => simp
  | succ n ih => obtain ⟨hn, hp⟩ := ih fun j hj1 hjn ↦ h j hj1 (by omega)
                 exact ⟨by rw [thetaDen_succ, thetaDen_succ, hn, hp, h (n + 1) (by omega) le_rfl],
                   hn⟩
theorem thetaNum_nonneg (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    0 ≤ thetaNum m a n ∧ 0 ≤ thetaNumPrev m a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [thetaNum_succ, thetaNumPrev_succ]; exact ⟨add_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (thetaParam_nonneg m)) ih.1) ih.2, ih.1⟩
theorem thetaDen_nonneg (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    0 ≤ thetaDen m a n ∧ 0 ≤ thetaDenPrev m a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [thetaDen_succ, thetaDenPrev_succ]; exact ⟨add_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (thetaParam_nonneg m)) ih.1) ih.2, ih.1⟩

/-- Lower bound `thetaParam m ≤ thetaDen m a n` for `1 ≤ m` and `1 ≤ a j` (`1 ≤ j ≤ n`). -/
theorem thetaParam_le_thetaDen {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : thetaParam m ≤ thetaDen m a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simpa using thetaParam_le_one hm
    · rw [thetaDen_one]; simpa using mul_le_mul_of_nonneg_right
        (by exact_mod_cast ha 1 le_rfl le_rfl : (1 : ℝ) ≤ a 1) (thetaParam_nonneg m)
    · have ih_k := ih k (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have hnn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (a (k + 2))) (thetaParam_nonneg m))
        (thetaDen_nonneg m a (k + 1)).1
      rw [thetaDen_add_two]; linarith

theorem thetaDen_pos {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : 0 < thetaDen m a n :=
  lt_of_lt_of_le (thetaParam_pos hm) (thetaParam_le_thetaDen hm ha)

/-- Linear growth bound `((n / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2 ≤ thetaDen m a n`. -/
theorem half_mul_thetaParam_sq_le_thetaDen {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    ((n / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2 ≤ thetaDen m a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [show (1 : ℕ) / 2 = 0 by omega, Nat.cast_zero, zero_mul]; exact (thetaDen_nonneg m a 1).1
    · have ih_k := ih k (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have hq1 := thetaParam_le_thetaDen hm (n := k + 1) fun j h1 h2 ↦ ha j h1 (by omega)
      have ha2 : (1 : ℝ) ≤ a (k + 2) := by exact_mod_cast ha (k + 2) (by omega) le_rfl
      have hθ := thetaParam_nonneg m
      have hstep : (thetaParam m) ^ 2 ≤ (a (k + 2) : ℝ) * thetaParam m * thetaDen m a (k + 1) := by
        rw [sq]; exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_right ha2 hθ) hq1 hθ
          (by positivity)
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        thetaDen_add_two]; linarith

/-- Under `1 ≤ m` and `m ≤ a j` (`1 ≤ j ≤ n`), `1 ≤ thetaDen m a n` and
`thetaDenPrev m a n ≤ thetaParam m * thetaDen m a n`. -/
theorem one_le_thetaDen_and_prev_le_mul {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    1 ≤ thetaDen m a n ∧ thetaDenPrev m a n ≤ thetaParam m * thetaDen m a n := by
  induction n with
  | zero => simp [thetaParam_nonneg]
  | succ n ih =>
    obtain ⟨ih1, _⟩ := ih fun j h1 h2 ↦ ha j h1 (by omega)
    have hθ := thetaParam_pos hm
    have ham : (m : ℝ) ≤ a (n + 1) := by exact_mod_cast ha (n + 1) (by omega) le_rfl
    have hmθ : 1 ≤ (m : ℝ) * thetaParam m := by
      rw [natCast_mul_thetaParam_eq_inv hm, one_le_inv₀ hθ]; exact thetaParam_le_one hm
    have hqn := (thetaDen_nonneg m a n).1
    refine ⟨?_, ?_⟩
    · rw [thetaDen_succ]
      have hmul := mul_le_mul (hmθ.trans (mul_le_mul_of_nonneg_right ham hθ.le)) ih1 zero_le_one
        (by positivity)
      linarith [(thetaDen_nonneg m a n).2]
    · rw [thetaDenPrev_succ, thetaDen_succ, mul_add]
      have hθmul : thetaParam m * ((m : ℝ) * thetaParam m * thetaDen m a n) = thetaDen m a n := by
        calc thetaParam m * ((m : ℝ) * thetaParam m * thetaDen m a n)
            = ((m : ℝ) * (thetaParam m) ^ 2) * thetaDen m a n := by ring
          _ = thetaDen m a n := by rw [natCast_mul_thetaParam_sq hm, one_mul]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ham hθ.le) hqn) hθ.le
      linarith [mul_nonneg hθ.le (thetaDen_nonneg m a n).2]

/-- Cassini's determinant identity `p_{n-1} q_n - p_n q_{n-1} = (-1)^n`. -/
theorem thetaNumPrev_mul_thetaDen_sub (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaNumPrev m a n * thetaDen m a n - thetaNum m a n * thetaDenPrev m a n = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [thetaNumPrev_succ, thetaDen_succ, thetaNum_succ, thetaDenPrev_succ, pow_succ]
    linear_combination -ih

/-- M\"obius expression for `thetaFinEvalWithTail`. -/
theorem thetaFinEvalWithTail_eq_div {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    thetaFinEvalWithTail m a n t =
      (thetaNum m a n + t * thetaNumPrev m a n) / (thetaDen m a n + t * thetaDenPrev m a n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have hθ := thetaParam_pos hm; have ha1 : (1 : ℝ) ≤ a (n + 1) := by
      exact_mod_cast ha (n + 1) (by omega) le_rfl
    have hd : 0 < (a (n + 1) : ℝ) * thetaParam m + t := by positivity
    have hu : 0 ≤ thetaBranch m (a (n + 1)) t := by rw [thetaBranch_def]; positivity
    rw [thetaFinEvalWithTail_succ, ih han hu, thetaNum_succ, thetaNumPrev_succ,
      thetaDen_succ, thetaDenPrev_succ, thetaBranch_def]
    have hq := thetaDen_pos hm han; have hqp := (thetaDen_nonneg m a n).2
    have h1 : 0 < thetaDen m a n + (1 / ((a (n + 1) : ℝ) * thetaParam m + t)) *
        thetaDenPrev m a n := by positivity
    have h2 : 0 < ((a (n + 1) : ℝ) * thetaParam m * thetaDen m a n + thetaDenPrev m a n) +
        t * thetaDen m a n := by positivity
    field_simp [hd.ne', h1.ne', h2.ne']; ring

/-- Convergent ratio formula `thetaFinEval m a n = thetaNum m a n / thetaDen m a n`. -/
theorem thetaFinEval_eq_div {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : thetaFinEval m a n = thetaNum m a n / thetaDen m a n := by
  simpa [thetaFinEval_def] using thetaFinEvalWithTail_eq_div hm ha le_rfl

/-- Strict positivity of the M\"obius denominator `q_n + t * q_{n-1}` for `t ≥ 0`. -/
theorem thetaFinEvalWithTail_den_pos {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    0 < thetaDen m a n + t * thetaDenPrev m a n :=
  add_pos_of_pos_of_nonneg (thetaDen_pos hm ha) (mul_nonneg ht (thetaDen_nonneg m a n).2)

/-- Exact two-point difference identity for `thetaFinEvalWithTail m a n`. -/
theorem thetaFinEvalWithTail_sub {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    thetaFinEvalWithTail m a n t - thetaFinEvalWithTail m a n s =
      (-1 : ℝ) ^ n * (t - s) / ((thetaDen m a n + t * thetaDenPrev m a n) *
        (thetaDen m a n + s * thetaDenPrev m a n)) := by
  rw [thetaFinEvalWithTail_eq_div hm ha ht, thetaFinEvalWithTail_eq_div hm ha hs, div_sub_div _ _
    (thetaFinEvalWithTail_den_pos hm ha ht).ne' (thetaFinEvalWithTail_den_pos hm ha hs).ne']
  congr 1; linear_combination (t - s) * thetaNumPrev_mul_thetaDen_sub m a n

/-- Strict monotonicity of `thetaFinEvalWithTail m a n` on `[0, ∞)` for even `n`. -/
theorem strictMonoOn_thetaFinEvalWithTail_of_even {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (he : Even n) :
    StrictMonoOn (thetaFinEvalWithTail m a n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := thetaFinEvalWithTail_sub hm ha hs ht; rw [he.neg_one_pow, one_mul] at hsub
  have := div_pos (sub_pos.mpr hst)
    (mul_pos (thetaFinEvalWithTail_den_pos hm ha ht) (thetaFinEvalWithTail_den_pos hm ha hs))
  linarith

/-- Strict antitonicity of `thetaFinEvalWithTail m a n` on `[0, ∞)` for odd `n`. -/
theorem strictAntiOn_thetaFinEvalWithTail_of_odd {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (ho : Odd n) :
    StrictAntiOn (thetaFinEvalWithTail m a n) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  have hsub := thetaFinEvalWithTail_sub hm ha hs ht
  rw [ho.neg_one_pow, neg_one_mul, neg_div] at hsub
  have := div_pos (sub_pos.mpr hst)
    (mul_pos (thetaFinEvalWithTail_den_pos hm ha ht) (thetaFinEvalWithTail_den_pos hm ha hs))
  linarith

/-- Injectivity of `thetaFinEvalWithTail m a n` on `[0, ∞)`. -/
theorem injOn_thetaFinEvalWithTail {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : InjOn (thetaFinEvalWithTail m a n) (Ici (0 : ℝ)) :=
  (Nat.even_or_odd n).elim (fun h ↦ (strictMonoOn_thetaFinEvalWithTail_of_even hm ha h).injOn)
    (fun h ↦ (strictAntiOn_thetaFinEvalWithTail_of_odd hm ha h).injOn)

/-- M\"obius tail identity for infinite $\theta$-expansions on `thetaIrrationalSet m` (`1 ≤ m`). -/
theorem thetaIrrationalSet_eq_mobius {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    x = (thetaNum m (thetaDigit m x) n + (thetaMap m)^[n] x * thetaNumPrev m (thetaDigit m x) n) /
      (thetaDen m (thetaDigit m x) n + (thetaMap m)^[n] x * thetaDenPrev m (thetaDigit m x) n) := by
  have hne := (thetaIrrationalSet_iff_forall_ne_zero hm hx.1).mp hx
  have hx_Ico := Ioo_subset_Ico_self hx.1
  obtain ⟨hdig, heq⟩ := thetaFinEvalWithTail_thetaDigit_iterate hm hx_Ico n fun k _ ↦ hne k
  rwa [thetaFinEvalWithTail_eq_div hm (fun j hj1 hjn ↦ hm.trans (hdig j hj1 hjn))
    (iterate_thetaMap_mem_Ico hm hx_Ico n).1] at heq

/-- Convergent error identity for `x ∈ thetaIrrationalSet m` (`1 ≤ m`). -/
theorem abs_sub_convergent_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    |x - thetaNum m (thetaDigit m x) n / thetaDen m (thetaDigit m x) n| =
      1 / (thetaDen m (thetaDigit m x) n * (((thetaMap m)^[n] x)⁻¹ *
        thetaDen m (thetaDigit m x) n + thetaDenPrev m (thetaDigit m x) n)) := by
  have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
  have ha1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ thetaDigit m x j := fun j hj1 _ ↦ hm.trans (hdig j hj1)
  have hq := thetaDen_pos hm ha1; have hqp := (thetaDen_nonneg m (thetaDigit m x) n).2
  have ht : 0 < (thetaMap m)^[n] x := lt_of_le_of_ne
    (iterate_thetaMap_mem_Ico hm (Ioo_subset_Ico_self hx.1) n).1
    ((thetaIrrationalSet_iff_forall_ne_zero hm hx.1).mp hx n).symm
  have hden := thetaFinEvalWithTail_den_pos hm ha1 ht.le
  have hdiff : x - thetaNum m (thetaDigit m x) n / thetaDen m (thetaDigit m x) n =
      (-1 : ℝ) ^ n * (thetaMap m)^[n] x / (thetaDen m (thetaDigit m x) n *
        (thetaDen m (thetaDigit m x) n +
          (thetaMap m)^[n] x * thetaDenPrev m (thetaDigit m x) n)) := by
    nth_rw 1 [thetaIrrationalSet_eq_mobius hm hx n]; rw [div_sub_div _ _ hden.ne' hq.ne']
    congr 1
    · linear_combination (thetaMap m)^[n] x * thetaNumPrev_mul_thetaDen_sub m (thetaDigit m x) n
    · ring
  rw [hdiff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos ht,
    abs_of_pos (mul_pos hq hden)]
  have hpos : 0 < thetaDen m (thetaDigit m x) n * (((thetaMap m)^[n] x)⁻¹ *
      thetaDen m (thetaDigit m x) n + thetaDenPrev m (thetaDigit m x) n) := by positivity
  field_simp [ht.ne', hq.ne', hden.ne', hpos.ne']

private lemma inv_iterate_thetaMap_bounds {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    (thetaDigit m x (n + 1) : ℝ) * thetaParam m ≤ ((thetaMap m)^[n] x)⁻¹ ∧
      ((thetaMap m)^[n] x)⁻¹ ≤ ((thetaDigit m x (n + 1) : ℝ) + 1) * thetaParam m := by
  have hθ := thetaParam_pos hm
  have ht : 0 < (thetaMap m)^[n] x := lt_of_le_of_ne
    (iterate_thetaMap_mem_Ico hm (Ioo_subset_Ico_self hx.1) n).1
    ((thetaIrrationalSet_iff_forall_ne_zero hm hx.1).mp hx n).symm
  have harg : 0 ≤ ((thetaMap m)^[n] x * thetaParam m)⁻¹ := by positivity
  have hfl : (thetaDigit m x (n + 1) : ℝ) ≤ ((thetaMap m)^[n] x * thetaParam m)⁻¹ ∧
      ((thetaMap m)^[n] x * thetaParam m)⁻¹ < (thetaDigit m x (n + 1) : ℝ) + 1 := by
    rw [thetaDigit_succ, show ((Int.toNat ⌊((thetaMap m)^[n] x * thetaParam m)⁻¹⌋ : ℕ) : ℝ) =
        (⌊((thetaMap m)^[n] x * thetaParam m)⁻¹⌋ : ℝ) from
      by exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr harg)]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [show ((thetaMap m)^[n] x * thetaParam m)⁻¹ = ((thetaMap m)^[n] x)⁻¹ / thetaParam m by
    rw [mul_inv_rev, mul_comm, div_eq_mul_inv]] at hfl
  exact ⟨(le_div_iff₀ hθ).mp hfl.1, ((div_lt_iff₀ hθ).mp hfl.2).le⟩

/-- Lower convergent error bound for `x ∈ thetaIrrationalSet m` (`1 ≤ m`). -/
theorem one_div_le_abs_sub_convergent {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    1 / (thetaDen m (thetaDigit m x) n *
        (thetaDen m (thetaDigit m x) (n + 1) + thetaParam m * thetaDen m (thetaDigit m x) n)) ≤
      |x - thetaNum m (thetaDigit m x) n / thetaDen m (thetaDigit m x) n| := by
  have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
  have hq := thetaDen_pos hm (n := n) fun j hj1 _ ↦ hm.trans (hdig j hj1)
  have hqp := (thetaDen_nonneg m (thetaDigit m x) n).2
  have ht : 0 < (thetaMap m)^[n] x := lt_of_le_of_ne
    (iterate_thetaMap_mem_Ico hm (Ioo_subset_Ico_self hx.1) n).1
    ((thetaIrrationalSet_iff_forall_ne_zero hm hx.1).mp hx n).symm
  rw [abs_sub_convergent_eq hm hx n]
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hq.le)
  rw [thetaDen_succ]
  linarith [mul_le_mul_of_nonneg_right (inv_iterate_thetaMap_bounds hm hx n).2 hq.le]

/-- Upper convergent error bound for `x ∈ thetaIrrationalSet m` (`1 ≤ m`). -/
theorem abs_sub_convergent_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    |x - thetaNum m (thetaDigit m x) n / thetaDen m (thetaDigit m x) n| ≤
      1 / (thetaDen m (thetaDigit m x) n * thetaDen m (thetaDigit m x) (n + 1)) := by
  have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
  have ha1 : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ thetaDigit m x j := fun j hj1 _ ↦ hm.trans (hdig j hj1)
  have hq := thetaDen_pos hm (n := n) fun j h1 h2 ↦ ha1 j h1 (by omega)
  have hq1 := thetaDen_pos hm ha1; rw [abs_sub_convergent_eq hm hx n]
  refine one_div_le_one_div_of_le (mul_pos hq hq1) (mul_le_mul_of_nonneg_left ?_ hq.le)
  rw [thetaDen_succ]
  linarith [mul_le_mul_of_nonneg_right (inv_iterate_thetaMap_bounds hm hx n).1 hq.le]

/-- Lower bound `thetaParam m ≤ thetaDen m (thetaDigit m x) n` for `x ∈ thetaIrrationalSet m`. -/
theorem thetaParam_le_thetaDen_thetaDigit {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    thetaParam m ≤ thetaDen m (thetaDigit m x) n :=
  thetaParam_le_thetaDen hm fun j hj1 _ ↦
    hm.trans ((thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx j hj1)

/-- Linear denominator growth bound `((n / 2 : ℕ) : ℝ) * (thetaParam m)^2 ≤ q_n(x)` on
`thetaIrrationalSet m`. -/
theorem half_mul_thetaParam_sq_le_thetaDen_thetaDigit {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2 ≤ thetaDen m (thetaDigit m x) n :=
  half_mul_thetaParam_sq_le_thetaDen hm fun j hj1 _ ↦
    hm.trans ((thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx j hj1)

/-- Convergence of the $\theta$-convergents `p_n(x) / q_n(x) → x` on `thetaIrrationalSet m`. -/
theorem tendsto_thetaNum_div_thetaDen {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) :
    Tendsto (fun n : ℕ ↦ thetaNum m (thetaDigit m x) n / thetaDen m (thetaDigit m x) n)
      atTop (𝓝 x) := by
  have hθ := thetaParam_pos hm
  have hzero : Tendsto (fun n : ℕ ↦
      1 / (thetaParam m * (((n + 1) / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * Nat.ceil b, fun n hn ↦
      (Nat.le_ceil b).trans (Nat.cast_le.mpr (by omega))⟩).const_mul_atTop
        hθ).atTop_mul_const (sq_pos_of_pos hθ))
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have h12 : (1 : ℕ) ≤ (n + 1) / 2 := by omega
  have hpos : 0 < thetaParam m * (((n + 1) / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2 := by positivity
  have hbound : 1 / (thetaDen m (thetaDigit m x) n * thetaDen m (thetaDigit m x) (n + 1)) ≤
      1 / (thetaParam m * (((n + 1) / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2) :=
    one_div_le_one_div_of_le hpos <| by
      rw [mul_assoc]; exact mul_le_mul (thetaParam_le_thetaDen_thetaDigit hm hx n)
        (half_mul_thetaParam_sq_le_thetaDen_thetaDigit hm hx (n + 1))
        (by positivity) (thetaDen_nonneg m _ n).1
  have hlt : 1 / (thetaParam m * (((n + 1) / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2) < ε := by
    have hdist := hN n ((le_max_left N 1).trans hn); rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  rw [Real.dist_eq, abs_sub_comm]; exact ((abs_sub_convergent_le hm hx n).trans hbound).trans_lt hlt

/-- Infinite $\theta$-expansion evaluation `[a 1 θ, a 2 θ, ...]`. -/
noncomputable def thetaInfEval (m : ℕ) (a : ℕ → ℕ) : ℝ := limUnder atTop (thetaFinEval m a)
theorem thetaInfEval_def (m : ℕ) (a : ℕ → ℕ) :
    thetaInfEval m a = limUnder atTop (thetaFinEval m a) := rfl

/-- Convergence `thetaFinEval m a n → thetaInfEval m a` for `1 ≤ m` and `∀ n, 1 ≤ n → m ≤ a n`. -/
theorem tendsto_thetaFinEval {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → m ≤ a n) :
    Tendsto (thetaFinEval m a) atTop (𝓝 (thetaInfEval m a)) := by
  have hθ := thetaParam_pos hm
  have hzero : Tendsto (fun n : ℕ ↦ 1 / (((n / 2 : ℕ) : ℝ) * thetaParam m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * Nat.ceil b, fun n hn ↦
      (Nat.le_ceil b).trans (Nat.cast_le.mpr (by omega))⟩).atTop_mul_const hθ)
  have hcauchy : CauchySeq (thetaFinEval m a) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero (ε / 2) (half_pos hε); let n := max N 2
    have hgap : ∀ k, n ≤ k → |thetaFinEval m a k - thetaFinEval m a n| < ε / 2 := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      let t := thetaFinEval m (fun i ↦ a (n + i)) d
      have ht_mem := thetaFinEval_mem_Icc hm (fun j hj ↦ ha (n + j) (by omega)) d
      have ha1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j hj _ ↦ hm.trans (ha j hj)
      have hsub := thetaFinEvalWithTail_sub hm ha1 le_rfl ht_mem.1
      rw [show thetaFinEvalWithTail m a n t = thetaFinEval m a (n + d) from
          (thetaFinEval_add m a n d).symm,
        show thetaFinEvalWithTail m a n 0 = thetaFinEval m a n from rfl, zero_mul, add_zero] at hsub
      have hqn := thetaDen_pos hm ha1; have hqt := thetaFinEvalWithTail_den_pos hm ha1 ht_mem.1
      have hq1 : 1 ≤ thetaDen m a n := (one_le_thetaDen_and_prev_le_mul hm fun j hj _ ↦ ha j hj).1
      have h12 : (1 : ℕ) ≤ n / 2 := by omega
      have hden_lo : ((n / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2 ≤
          (thetaDen m a n + t * thetaDenPrev m a n) * thetaDen m a n := by
        simpa only [one_mul] using mul_le_mul
          (hq1.trans (le_add_of_nonneg_right (mul_nonneg ht_mem.1 (thetaDen_nonneg m a n).2)))
          (half_mul_thetaParam_sq_le_thetaDen hm ha1) (by positivity) (by positivity)
      have hsimp : thetaParam m / (((n / 2 : ℕ) : ℝ) * (thetaParam m) ^ 2) =
          1 / (((n / 2 : ℕ) : ℝ) * thetaParam m) := by
        have : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [this, hθ.ne']
      have hbound := (div_le_div₀ hθ.le ht_mem.2 (by positivity) hden_lo).trans_eq hsimp
      have hlt := hN n (le_max_left N 2)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
      rw [hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, sub_zero,
        abs_of_nonneg ht_mem.1, abs_of_pos (mul_pos hqt hqn)]
      exact hbound.trans_lt hlt
    refine ⟨n, fun p hp q hq ↦ ?_⟩; rw [Real.dist_eq]
    have htri := abs_sub_le (thetaFinEval m a p) (thetaFinEval m a n) (thetaFinEval m a q)
    have hq' := abs_sub_comm (thetaFinEval m a n) (thetaFinEval m a q) ▸ hgap q hq
    linarith [hgap p hp]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [thetaInfEval_def, hL.limUnder_eq]; exact hL

theorem thetaInfEval_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → m ≤ a n) :
    thetaInfEval m a ∈ Ioo 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm; have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha1 : (m : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl
  have ha2 : (m : ℝ) ≤ a 2 := by exact_mod_cast ha 2 (by omega)
  have ha1_pos : (0 : ℝ) < a 1 := lt_of_lt_of_le hmpos ha1
  have ha2_pos : (0 : ℝ) < a 2 := lt_of_lt_of_le hmpos ha2
  let lo : ℝ := 1 / (((a 1 : ℝ) + 1) * thetaParam m)
  let hi : ℝ := 1 / ((a 1 : ℝ) * thetaParam m + 1 / (((a 2 : ℝ) + 1) * thetaParam m))
  have hsub : ∀ k : ℕ, thetaFinEval m a (k + 2) ∈ Icc lo hi := fun k ↦ by
    let y := thetaFinEval m (fun i ↦ a (i + 1)) (k + 1)
    have hz := thetaFinEval_mem_Icc hm (fun j hj ↦ ha (j + 2) (by omega)) k
    have hdy_pos : 0 < (a 2 : ℝ) * thetaParam m + thetaFinEval m (fun i ↦ a (i + 2)) k :=
      add_pos_of_pos_of_nonneg (mul_pos ha2_pos hθ) hz.1
    have hy_lo : 1 / (((a 2 : ℝ) + 1) * thetaParam m) ≤ y := by
      dsimp only [y]; rw [thetaFinEval_succ_left, thetaBranch_def]
      exact one_div_le_one_div_of_le hdy_pos (by linarith [hz.2])
    have hy_hi : y ≤ thetaParam m :=
      (thetaFinEval_mem_Icc hm (fun j hj ↦ ha (j + 1) (by omega)) (k + 1)).2
    have hy_nn : 0 ≤ y :=
      (thetaFinEval_mem_Icc hm (fun j hj ↦ ha (j + 1) (by omega)) (k + 1)).1
    have hdx_pos : 0 < (a 1 : ℝ) * thetaParam m + y :=
      add_pos_of_pos_of_nonneg (mul_pos ha1_pos hθ) hy_nn
    rw [thetaFinEval_succ_left, thetaBranch_def]
    exact ⟨one_div_le_one_div_of_le hdx_pos (by linarith),
      one_div_le_one_div_of_le (by positivity) (by linarith)⟩
  have hmem := isClosed_Icc.mem_of_tendsto ((tendsto_thetaFinEval hm ha).comp
    (tendsto_add_atTop_nat 2)) (Eventually.of_forall hsub)
  have hhi_lt : hi < thetaParam m := by
    have h1 : 1 / (((a 2 : ℝ) + 1) * thetaParam m) > 0 := by positivity
    calc hi < 1 / ((a 1 : ℝ) * thetaParam m) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
      _ ≤ 1 / ((m : ℝ) * thetaParam m) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ha1 hθ.le)
      _ = thetaParam m := by rw [natCast_mul_thetaParam_eq_inv hm, one_div, inv_inv]
  exact ⟨lt_of_lt_of_le (by positivity) hmem.1, lt_of_le_of_lt hmem.2 hhi_lt⟩

theorem thetaInfEval_eq_thetaBranch {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → m ≤ a n) :
    thetaInfEval m a = thetaBranch m (a 1) (thetaInfEval m (fun i ↦ a (i + 1))) := by
  let a' : ℕ → ℕ := fun i ↦ a (i + 1)
  have ha' : ∀ n, 1 ≤ n → m ≤ a' n := fun n hn ↦ ha (n + 1) (by omega)
  have ht := thetaInfEval_mem_Ioo hm ha'; have hθ := thetaParam_pos hm
  have ha1 : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (hm.trans (ha 1 le_rfl))
  have hcont : ContinuousAt (thetaBranch m (a 1)) (thetaInfEval m a') := by
    rw [funext (thetaBranch_def m (a 1))]
    exact continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by have h := ht.1; positivity)
  have hlim1 : Tendsto (fun n ↦ thetaFinEval m a (n + 1)) atTop
      (𝓝 (thetaBranch m (a 1) (thetaInfEval m a'))) := by
    rw [show (fun n ↦ thetaFinEval m a (n + 1)) = (thetaBranch m (a 1)) ∘ thetaFinEval m a' from
      funext (thetaFinEval_succ_left m a)]
    exact hcont.tendsto.comp (tendsto_thetaFinEval hm ha')
  exact tendsto_nhds_unique ((tendsto_thetaFinEval hm ha).comp (tendsto_add_atTop_nat 1)) hlim1

/-- Orbit shift `(thetaMap m)^[k] (thetaInfEval m a) = thetaInfEval m (fun i ↦ a (k + i))`. -/
theorem iterate_thetaMap_thetaInfEval {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (a : ℕ → ℕ), (∀ n, 1 ≤ n → m ≤ a n) →
      (thetaMap m)^[k] (thetaInfEval m a) = thetaInfEval m (fun i ↦ a (k + i))
  | 0, a, _ => by simp
  | k + 1, a, ha => by
    let a' : ℕ → ℕ := fun i ↦ a (i + 1)
    have ha' : ∀ n, 1 ≤ n → m ≤ a' n := fun n hn ↦ ha (n + 1) (by omega)
    rw [Function.iterate_succ_apply, thetaInfEval_eq_thetaBranch hm ha,
      thetaMap_thetaBranch hm (Ioo_subset_Ico_self (thetaInfEval_mem_Ioo hm ha')),
      iterate_thetaMap_thetaInfEval hm k a' ha']
    congr 1; ext i; dsimp only [a']; congr 1; omega

/-- Digit extraction `thetaDigit m (thetaInfEval m a) n = a n` (`1 ≤ n`). -/
theorem thetaDigit_thetaInfEval {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → m ≤ a n) {n : ℕ} (hn : 1 ≤ n) :
    thetaDigit m (thetaInfEval m a) n = a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let ak : ℕ → ℕ := fun i ↦ a (k + i)
  have hak : ∀ i, 1 ≤ i → m ≤ ak i := fun i hi ↦ ha (k + i) (by omega)
  let ak' : ℕ → ℕ := fun i ↦ ak (i + 1)
  have hak' : ∀ i, 1 ≤ i → m ≤ ak' i := fun i hi ↦ hak (i + 1) (by omega)
  rw [← thetaDigit_iterate_thetaMap m k _ le_rfl, iterate_thetaMap_thetaInfEval hm k a ha]
  change thetaDigit m (thetaInfEval m ak) 1 = ak 1; rw [thetaInfEval_eq_thetaBranch hm hak]
  exact thetaDigit_thetaBranch hm (Ioo_subset_Ico_self (thetaInfEval_mem_Ioo hm hak'))

/-- Membership `thetaInfEval m a ∈ thetaIrrationalSet m` for `1 ≤ m` and `∀ n, 1 ≤ n → m ≤ a n`. -/
theorem thetaInfEval_mem_thetaIrrationalSet {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → m ≤ a n) : thetaInfEval m a ∈ thetaIrrationalSet m :=
  (thetaIrrationalSet_iff_forall_le_thetaDigit hm (thetaInfEval_mem_Ioo hm ha)).mpr fun n hn ↦ by
    rw [thetaDigit_thetaInfEval hm ha hn]; exact ha n hn

theorem thetaInfEval_thetaDigit_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ thetaIrrationalSet m) : thetaInfEval m (thetaDigit m x) = x := by
  have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
  have hlim : Tendsto (thetaFinEval m (thetaDigit m x)) atTop (𝓝 x) := by
    rw [show thetaFinEval m (thetaDigit m x) =
        fun n ↦ thetaNum m (thetaDigit m x) n / thetaDen m (thetaDigit m x) n from
      funext fun n ↦ thetaFinEval_eq_div hm fun j hj _ ↦ hm.trans (hdig j hj)]
    exact tendsto_thetaNum_div_thetaDen hm hx
  exact tendsto_nhds_unique (tendsto_thetaFinEval hm hdig) hlim
end ConvergentsAndInfEval

end Papers.arxiv_2309_12654.ThetaExpansion
