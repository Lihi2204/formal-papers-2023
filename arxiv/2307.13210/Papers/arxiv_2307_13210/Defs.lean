module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain and Benjamin Ward,
   "Weighted Twisted Inhomogeneous Diophantine Approximation", arXiv:2307.13210,
   https://arxiv.org/abs/2307.13210 (published in Nonlinearity, 2024-10-28,
   DOI: https://doi.org/10.1088/1361-6544/ad871b). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (and formalization
   discrepancies documented in README.md#formalization-notes); no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Weighted Norms, Twisted Approximation Sets, and Weighted Singular/Badly Approximable Matrices

Formalization of Sections 1 and 2.1 of Mumtaz Hussain and Benjamin Ward,
*Weighted Twisted Inhomogeneous Diophantine Approximation* (`arXiv:2307.13210`):

1. Normalized positive weight vectors (`IsWeightVec`) and weighted supremum quasi-norms on `ℝ ^ d`
   (`weightedSupNorm`) and `ℤ ^ d` (`weightedIntSupNorm`), together with shell/ball cardinality
   bounds (`card_weightedIntSupNorm_le_bound`, `ncard_weightedIntSupNorm_le_mul_pow`).
2. The twisted inhomogeneous `Ψ`-approximable set `W_A(Ψ)` (`twistedApproxSet`), projection to
   integer vectors `q` (`mem_twistedApproxSet_iff_infinite_q`), monotonicity, and Lebesgue
   measurability (`measurableSet_twistedApproxSet`).
3. Weighted `(v, α)`-singular matrices (`IsWeightedSingular`), `(v, α)`-badly approximable
   matrices (`IsWeightedBadlyApproximable`), and return level sets `L_α(v, A, ε)`
   (`returnLevelSet`), along with the limit-zero characterization of singularity, the global
   non-zero-vector characterization of bad approximability, the return-level-set equivalences, and
   the inclusion `Bad_α(v) ⊆ (Sing_α(v))ᶜ`.
4. Concrete witnesses: the zero matrix is weighted singular (`isWeightedSingular_zero`), whereas
   `Matrix.diagonal (fun _ : Fin 2 ↦ √2)` is weighted badly approximable and non-singular
   (`isWeightedBadlyApproximable_sqrt_two_diag_finTwo`,
   `not_isWeightedSingular_sqrt_two_diag_finTwo`).

## Main declarations

All declarations live in `Papers.arxiv_2307_13210`:

- `IsWeightVec`, `weightedSupNorm`, `weightedIntSupNorm`, `card_weightedIntSupNorm_le_bound`,
  `ncard_weightedIntSupNorm_le_mul_pow`: weight vectors, weighted quasi-norms, finiteness, and
  lattice-point counting bounds.
- `twistedApproxSet`, `mem_twistedApproxSet_iff_infinite_q`, `measurableSet_twistedApproxSet`:
  twisted inhomogeneous approximation sets `W_A(Ψ)` and their basic properties.
- `IsWeightedSingular`, `isWeightedSingular_iff_tendsto`, `IsWeightedBadlyApproximable`,
  `isWeightedBadlyApproximable_iff_forall_ne_zero`, `returnLevelSet`,
  `isWeightedSingular_iff_forall_finite_returnLevelSet`,
  `isWeightedBadlyApproximable_iff_exists_ici_subset_returnLevelSet`,
  `IsWeightedBadlyApproximable.not_isWeightedSingular`: weighted singular and badly approximable
  matrices and their return-level-set characterizations.
- `isWeightedSingular_zero`, `isWeightedBadlyApproximable_sqrt_two_diag_finTwo`,
  `not_isWeightedSingular_sqrt_two_diag_finTwo`: concrete singular and badly approximable matrix
  witnesses.

## Source correspondence

From `main.tex`:
- Section 1.1 (`main.tex:331-338`): `IsWeightVec`, `weightedSupNorm`, `weightedIntSupNorm`.
- Equation `\eqref{deftwisted}` (`main.tex:339-346`): `twistedApproxSet`,
  `mem_twistedApproxSet_iff_infinite_q`, `measurableSet_twistedApproxSet`.
- Equations `\eqref{system1}` and following (`main.tex:351-373`): `IsWeightedSingular`,
  `isWeightedSingular_iff_tendsto`, `IsWeightedBadlyApproximable`, `returnLevelSet`.
- Lemma `\ref{v-sing equivalency}` (`main.tex:458-479`):
  `isWeightedSingular_iff_forall_finite_returnLevelSet`.
- Lemma `\ref{v-bad return sequence}` (`main.tex:482-510`):
  `isWeightedBadlyApproximable_iff_exists_ici_subset_returnLevelSet`,
  `isWeightedBadlyApproximable_iff_forall_ne_zero`.
- Proof of Corollary `\ref{bad_corollary}` (`main.tex:402`):
  `IsWeightedBadlyApproximable.not_isWeightedSingular`.

## Formalization notes

All Section 2.1 theorem statements hold verbatim; the Lean proofs handle the following minor
proof-text details in `main.tex`:
- In the proof of Lemma `\ref{v-sing equivalency}` (`main.tex:472`), `2^{\max v_i}` omits the
  factor `m / n` that appears in the calculation on line 474 (`2^{(m/n) \max v_i}`).
- In the proof of Lemma `\ref{v-bad return sequence}` (`main.tex:490-494, 498, 502`): (i) scaling
  is needed to extend the lower bound from `|q|_α ≥ 2^t` to the finitely many nonzero `q` with
  `|q|_α < 2^t` (and `c(A)^{\min v_i}` requires `c(A) ≤ 1`); (ii) the negated system yields
  `\max_i |A_i · q - p_i|^{1/v_i} ≥ \min_i ε^{1/v_i} 2^{-ℓ m / n}` rather than `> ε 2^{-ℓ m / n}`;
  (iii) the dyadic bracket `2^ℓ ≤ |q|_α < 2^{ℓ+1}` is required instead of `2^ℓ < |q|_α ≤ 2^{ℓ+1}`
  when `|q|_α = 2^{ℓ+1}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2307_13210

/-! ### Weight vectors and weighted quasi-norms -/

/-- A weight vector of dimension `d` is a tuple of positive real weights summing to `d`. -/
def IsWeightVec {d : ℕ} (w : Fin d → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i : Fin d, w i = d

/-- Explicit defining equivalence for `IsWeightVec`. -/
theorem isWeightVec_def {d : ℕ} (w : Fin d → ℝ) :
    IsWeightVec w ↔ (∀ i, 0 < w i) ∧ ∑ i : Fin d, w i = d :=
  Iff.rfl

@[simp, grind =]
theorem isWeightVec_iff {d : ℕ} {w : Fin d → ℝ} :
    IsWeightVec w ↔ (∀ i, 0 < w i) ∧ ∑ i : Fin d, w i = d :=
  Iff.rfl

namespace IsWeightVec

/-- Every coordinate of a weight vector is strictly positive. -/
theorem pos {d : ℕ} {w : Fin d → ℝ} (hw : IsWeightVec w) (i : Fin d) : 0 < w i :=
  hw.1 i

/-- Every coordinate of a weight vector is nonnegative. -/
theorem nonneg {d : ℕ} {w : Fin d → ℝ} (hw : IsWeightVec w) (i : Fin d) : 0 ≤ w i :=
  (hw.pos i).le

/-- The entries of a `d`-dimensional weight vector sum to `d`. -/
theorem sum_eq {d : ℕ} {w : Fin d → ℝ} (hw : IsWeightVec w) : ∑ i : Fin d, w i = d :=
  hw.2

/-- Each entry of a `d`-dimensional weight vector is at most the weight sum `d`. -/
theorem le_sum {d : ℕ} {w : Fin d → ℝ} (hw : IsWeightVec w) (i : Fin d) : w i ≤ d :=
  (Finset.single_le_sum (fun j _ ↦ hw.nonneg j) (Finset.mem_univ i)).trans_eq hw.sum_eq

/-- The minimum entry of a weight vector on a nonempty coordinate set is strictly positive. -/
theorem inf_pos {d : ℕ} {w : Fin d → ℝ} (hw : IsWeightVec w) [Nonempty (Fin d)] :
    0 < Finset.univ.inf' Finset.univ_nonempty w :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw.pos i

end IsWeightVec

/-- The constant vector `1` is a weight vector in every dimension `d`. -/
theorem isWeightVec_const_one (d : ℕ) : IsWeightVec (fun _ : Fin d ↦ (1 : ℝ)) := by
  simp [IsWeightVec]

/-- The `w`-weighted quasi-norm `|x|_w = max_i |x_i| ^ (w_i)⁻¹` on `ℝ ^ d`, taking value `0`
when `d = 0`. -/
noncomputable def weightedSupNorm {d : ℕ} (w x : Fin d → ℝ) : ℝ :=
  if hd : d = 0 then 0
  else
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| ^ (w i)⁻¹

/-- Explicit defining formula for `weightedSupNorm`. -/
theorem weightedSupNorm_def {d : ℕ} (w x : Fin d → ℝ) :
    weightedSupNorm w x =
      if hd : d = 0 then 0
      else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| ^ (w i)⁻¹ :=
  rfl

@[simp]
theorem weightedSupNorm_zero_dim (w x : Fin 0 → ℝ) : weightedSupNorm w x = 0 :=
  rfl

/-- When `Fin d` is nonempty, `weightedSupNorm w x` equals the `Finset.sup'` over all
coordinates. -/
theorem weightedSupNorm_eq_sup' {d : ℕ} [Nonempty (Fin d)] (w x : Fin d → ℝ) :
    weightedSupNorm w x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| ^ (w i)⁻¹ := by
  have hd : d ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr inferInstance)
  simp only [weightedSupNorm_def, hd, ↓reduceDIte]

/-- The weighted quasi-norm is always nonnegative. -/
theorem weightedSupNorm_nonneg {d : ℕ} (w x : Fin d → ℝ) : 0 ≤ weightedSupNorm w x := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hdpos
    rw [weightedSupNorm_eq_sup']
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨0, hdpos⟩ : Fin d))
      (Real.rpow_nonneg (abs_nonneg _) _)

/-- Each weighted coordinate `|x_i| ^ (w_i)⁻¹` is bounded above by `weightedSupNorm w x`. -/
theorem le_weightedSupNorm {d : ℕ} (w x : Fin d → ℝ) (i : Fin d) :
    |x i| ^ (w i)⁻¹ ≤ weightedSupNorm w x := by
  have : Nonempty (Fin d) := ⟨i⟩
  rw [weightedSupNorm_eq_sup']
  exact Finset.le_sup' (fun j ↦ |x j| ^ (w j)⁻¹) (Finset.mem_univ i)

theorem weightedSupNorm_lt_iff {d : ℕ} {w x : Fin d → ℝ} {r : ℝ} (hr : 0 < r) :
    weightedSupNorm w x < r ↔ ∀ i, |x i| ^ (w i)⁻¹ < r := by
  by_cases hd : d = 0
  · subst hd; simp [hr]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    simp [weightedSupNorm_eq_sup']

theorem weightedSupNorm_le_iff {d : ℕ} {w x : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    weightedSupNorm w x ≤ r ↔ ∀ i, |x i| ^ (w i)⁻¹ ≤ r := by
  by_cases hd : d = 0
  · subst hd; simp [hr]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    simp [weightedSupNorm_eq_sup']

/-- For strictly positive weights `w`, `weightedSupNorm w x = 0` if and only if `x = 0`. -/
theorem weightedSupNorm_eq_zero_iff {d : ℕ} {w x : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    weightedSupNorm w x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : |x i| ^ (w i)⁻¹ ≤ 0 := (weightedSupNorm_le_iff le_rfl).mp h.le i
    have hpow : |x i| ^ (w i)⁻¹ = 0 := le_antisymm hi (Real.rpow_nonneg (abs_nonneg _) _)
    have habs : |x i| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg _) (inv_pos.mpr (hw i)).ne').mp hpow
    exact abs_eq_zero.mp habs
  · rintro rfl
    refine le_antisymm ((weightedSupNorm_le_iff le_rfl).mpr fun i ↦ ?_)
      (weightedSupNorm_nonneg w 0)
    simp [Real.zero_rpow (inv_pos.mpr (hw i)).ne']

/-- For strictly positive weights `w`, `0 < weightedSupNorm w x` if and only if `x ≠ 0`. -/
theorem weightedSupNorm_pos_iff {d : ℕ} {w x : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    0 < weightedSupNorm w x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, weightedSupNorm_eq_zero_iff hw, ← ne_eq]
  exact and_iff_right (weightedSupNorm_nonneg w x)

@[simp, grind =]
theorem weightedSupNorm_neg {d : ℕ} (w x : Fin d → ℝ) :
    weightedSupNorm w (-x) = weightedSupNorm w x := by
  by_cases hd : d = 0
  · subst hd; simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    simp [weightedSupNorm_eq_sup']

/-- For strictly positive weights `w`, `weightedSupNorm w 0 = 0`. -/
theorem weightedSupNorm_zero {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    weightedSupNorm w 0 = 0 :=
  (weightedSupNorm_eq_zero_iff hw).mpr rfl

/-- Evaluation of `weightedSupNorm` on a single-coordinate vector `Pi.single j a`. -/
theorem weightedSupNorm_pi_single {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    (j : Fin d) (a : ℝ) :
    weightedSupNorm w (Pi.single j a) = |a| ^ (w j)⁻¹ := by
  have : Nonempty (Fin d) := ⟨j⟩
  rw [weightedSupNorm_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij, Real.zero_rpow (inv_pos.mpr (hw i)).ne',
        Real.rpow_nonneg (abs_nonneg a)]
  · refine le_trans ?_ (Finset.le_sup'
      (fun i : Fin d ↦ |(Pi.single j a : Fin d → ℝ) i| ^ (w i)⁻¹) (Finset.mem_univ j))
    simp

/-- For `1 ≤ n`, `1 ≤ m`, and positive weights `v`, `(weightedSupNorm v x) ^ (n / m)` equals the
coordinatewise supremum of `|x_i| ^ (n / (m * v_i))`. -/
theorem weightedSupNorm_rpow_eq_sup' {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (x : Fin n → ℝ) :
    (weightedSupNorm v x) ^ ((n : ℝ) / m) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun i ↦
        |x i| ^ ((n : ℝ) / ((m : ℝ) * v i)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnm : 0 ≤ (n : ℝ) / m := by positivity
  have hpow (i : Fin n) :
      (|x i| ^ (v i)⁻¹) ^ ((n : ℝ) / m) = |x i| ^ ((n : ℝ) / ((m : ℝ) * v i)) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp [(hv i).ne', (Nat.cast_pos.mpr hm).ne']
  rw [weightedSupNorm_eq_sup']
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin n ↦ |x i| ^ (v i)⁻¹)
    rw [hi₀, hpow i₀]
    exact Finset.le_sup' (fun i : Fin n ↦ |x i| ^ ((n : ℝ) / ((m : ℝ) * v i)))
      (Finset.mem_univ i₀)
  · rw [← hpow i]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.le_sup' (fun j : Fin n ↦ |x j| ^ (v j)⁻¹) (Finset.mem_univ i)) hnm

/-- The `w`-weighted quasi-norm `|q|_w` on integer vectors `q : Fin d → ℤ`. -/
noncomputable def weightedIntSupNorm {d : ℕ} (w : Fin d → ℝ) (q : Fin d → ℤ) : ℝ :=
  weightedSupNorm w (fun j ↦ (q j : ℝ))

/-- Explicit defining formula for `weightedIntSupNorm`. -/
theorem weightedIntSupNorm_def {d : ℕ} (w : Fin d → ℝ) (q : Fin d → ℤ) :
    weightedIntSupNorm w q = weightedSupNorm w (fun j ↦ (q j : ℝ)) :=
  rfl

/-- The integer-vector weighted quasi-norm is always nonnegative. -/
theorem weightedIntSupNorm_nonneg {d : ℕ} (w : Fin d → ℝ) (q : Fin d → ℤ) :
    0 ≤ weightedIntSupNorm w q :=
  weightedSupNorm_nonneg w _

/-- Each weighted coordinate `|(q_i : ℝ)| ^ (w_i)⁻¹` is bounded by `weightedIntSupNorm w q`. -/
theorem le_weightedIntSupNorm {d : ℕ} (w : Fin d → ℝ) (q : Fin d → ℤ) (i : Fin d) :
    |(q i : ℝ)| ^ (w i)⁻¹ ≤ weightedIntSupNorm w q :=
  le_weightedSupNorm w (fun j ↦ (q j : ℝ)) i

theorem weightedIntSupNorm_lt_iff {d : ℕ} {w : Fin d → ℝ} {q : Fin d → ℤ} {r : ℝ} (hr : 0 < r) :
    weightedIntSupNorm w q < r ↔ ∀ i, |(q i : ℝ)| ^ (w i)⁻¹ < r :=
  weightedSupNorm_lt_iff hr

theorem weightedIntSupNorm_le_iff {d : ℕ} {w : Fin d → ℝ} {q : Fin d → ℤ} {r : ℝ} (hr : 0 ≤ r) :
    weightedIntSupNorm w q ≤ r ↔ ∀ i, |(q i : ℝ)| ^ (w i)⁻¹ ≤ r :=
  weightedSupNorm_le_iff hr

/-- For strictly positive weights `w`, `weightedIntSupNorm w q = 0` if and only if `q = 0`. -/
theorem weightedIntSupNorm_eq_zero_iff {d : ℕ} {w : Fin d → ℝ} {q : Fin d → ℤ}
    (hw : ∀ i, 0 < w i) : weightedIntSupNorm w q = 0 ↔ q = 0 := by
  rw [weightedIntSupNorm_def, weightedSupNorm_eq_zero_iff hw]
  simp [funext_iff]

/-- For strictly positive weights `w`, `0 < weightedIntSupNorm w q` if and only if `q ≠ 0`. -/
theorem weightedIntSupNorm_pos_iff {d : ℕ} {w : Fin d → ℝ} {q : Fin d → ℤ}
    (hw : ∀ i, 0 < w i) : 0 < weightedIntSupNorm w q ↔ q ≠ 0 := by
  rw [weightedIntSupNorm_def, weightedSupNorm_pos_iff hw]
  simp [funext_iff]

@[simp, grind =]
theorem weightedIntSupNorm_neg {d : ℕ} (w : Fin d → ℝ) (q : Fin d → ℤ) :
    weightedIntSupNorm w (-q) = weightedIntSupNorm w q := by
  rw [weightedIntSupNorm_def, weightedIntSupNorm_def, ← weightedSupNorm_neg w (fun j ↦ (q j : ℝ))]
  congr 1
  ext j
  simp

/-- For strictly positive weights `w`, `weightedIntSupNorm w 0 = 0`. -/
theorem weightedIntSupNorm_zero {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    weightedIntSupNorm w 0 = 0 :=
  (weightedIntSupNorm_eq_zero_iff hw).mpr rfl

/-- Every nonzero integer vector has weighted quasi-norm at least `1` when weights are positive. -/
theorem one_le_weightedIntSupNorm_of_ne_zero {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {q : Fin d → ℤ} (hq : q ≠ 0) : 1 ≤ weightedIntSupNorm w q := by
  have hex : ∃ j, q j ≠ 0 := by
    by_contra! hall
    exact hq (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hj1 : (1 : ℝ) ≤ |(q j : ℝ)| := by
    have : 1 ≤ (q j).natAbs := Int.natAbs_pos.mpr hj
    simpa [Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr this
  have hrpow : (1 : ℝ) ≤ |(q j : ℝ)| ^ (w j)⁻¹ :=
    Real.one_le_rpow hj1 (inv_pos.mpr (hw j)).le
  exact hrpow.trans (le_weightedIntSupNorm w q j)

/-- On the standard unit basis vector `Pi.single j 1`, `weightedIntSupNorm` equals `1`. -/
theorem weightedIntSupNorm_pi_single_one {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    (j : Fin d) : weightedIntSupNorm w (Pi.single j (1 : ℤ)) = 1 := by
  have hfn : (fun i : Fin d ↦ (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℝ)) =
      Pi.single j (1 : ℝ) := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  rw [weightedIntSupNorm_def, hfn, weightedSupNorm_pi_single hw j 1]
  simp

private lemma card_int_Icc_neg_self (k : ℕ) :
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, ih]
    · omega
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private lemma setOf_weightedIntSupNorm_le_subset_piFinset {m : ℕ} {α : Fin m → ℝ}
    (hα : ∀ j, 0 < α j) {R : ℝ} (hR : 0 ≤ R) :
    {q : Fin m → ℤ | weightedIntSupNorm α q ≤ R} ⊆
      (Fintype.piFinset fun j : Fin m ↦
        Finset.Icc (-(⌊R ^ (α j)⌋₊ : ℤ)) (⌊R ^ (α j)⌋₊ : ℤ) : Set (Fin m → ℤ)) := by
  intro q hq
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro j
  have hj1 : |(q j : ℝ)| ^ (α j)⁻¹ ≤ R := (weightedIntSupNorm_le_iff hR).mp hq j
  have hj2 : |(q j : ℝ)| ≤ R ^ (α j) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hj1 (hα j).le
    rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (hα j).ne', Real.rpow_one] at hpow
  have hnat : (q j).natAbs ≤ ⌊R ^ (α j)⌋₊ := by
    rw [Nat.le_floor_iff (Real.rpow_nonneg hR _)]
    simpa [Int.cast_abs] using hj2
  rw [Finset.mem_Icc]
  rcases Int.natAbs_eq (q j) with h | h <;> omega

/-- For strictly positive weights `α` and any `R : ℝ`, the closed weighted ball
`{q | weightedIntSupNorm α q ≤ R}` is finite. -/
theorem finite_setOf_weightedIntSupNorm_le {m : ℕ} {α : Fin m → ℝ}
    (hα : ∀ j, 0 < α j) (R : ℝ) :
    Set.Finite {q : Fin m → ℤ | weightedIntSupNorm α q ≤ R} := by
  by_cases hR : 0 ≤ R
  · exact Finset.finite_toSet _ |>.subset (setOf_weightedIntSupNorm_le_subset_piFinset hα hR)
  · have hempty : {q : Fin m → ℤ | weightedIntSupNorm α q ≤ R} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (lt_of_not_ge hR).trans_le (weightedIntSupNorm_nonneg α q)
    rw [hempty]
    exact Set.finite_empty

/-- For strictly positive weights `α` and any `R : ℝ`, the open weighted ball
`{q | weightedIntSupNorm α q < R}` is finite. -/
theorem finite_setOf_weightedIntSupNorm_lt {m : ℕ} {α : Fin m → ℝ}
    (hα : ∀ j, 0 < α j) (R : ℝ) :
    Set.Finite {q : Fin m → ℤ | weightedIntSupNorm α q < R} :=
  (finite_setOf_weightedIntSupNorm_le hα R).subset fun _ (hq : weightedIntSupNorm α _ < R) ↦ hq.le

/-- Box-counting cardinality upper bound on the closed weighted ball
`{q : Fin m → ℤ | weightedIntSupNorm α q ≤ R}`. -/
theorem card_weightedIntSupNorm_le_bound {m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) {R : ℝ} (hR : 0 ≤ R) :
    {q : Fin m → ℤ | weightedIntSupNorm α q ≤ R}.ncard ≤
      ∏ j : Fin m, (2 * ⌊R ^ (α j)⌋₊ + 1) := by
  let B : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun j : Fin m ↦ Finset.Icc (-(⌊R ^ (α j)⌋₊ : ℤ)) (⌊R ^ (α j)⌋₊ : ℤ)
  have hsub := setOf_weightedIntSupNorm_le_subset_piFinset hα.pos hR
  calc {q : Fin m → ℤ | weightedIntSupNorm α q ≤ R}.ncard
      ≤ (B : Set (Fin m → ℤ)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ = ∏ j : Fin m, (Finset.Icc (-(⌊R ^ (α j)⌋₊ : ℤ)) (⌊R ^ (α j)⌋₊ : ℤ)).card :=
      Fintype.card_piFinset _
    _ = ∏ j : Fin m, (2 * ⌊R ^ (α j)⌋₊ + 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ card_int_Icc_neg_self _

/-- Explicit `C * R ^ m` upper bound (with `C = 3 ^ m`) on the cardinality of the closed
weighted ball `{q : Fin m → ℤ | weightedIntSupNorm α q ≤ R}` for `R ≥ 1`. -/
theorem ncard_weightedIntSupNorm_le_mul_pow {m : ℕ} {α : Fin m → ℝ}
    (hα : IsWeightVec α) {R : ℝ} (hR : 1 ≤ R) :
    ({q : Fin m → ℤ | weightedIntSupNorm α q ≤ R}.ncard : ℝ) ≤ (3 : ℝ) ^ m * R ^ m := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hcard : ({q : Fin m → ℤ | weightedIntSupNorm α q ≤ R}.ncard : ℝ) ≤
      ∏ j : Fin m, (2 * (⌊R ^ (α j)⌋₊ : ℝ) + 1) := by
    exact_mod_cast card_weightedIntSupNorm_le_bound hα hR0
  refine hcard.trans ?_
  calc (∏ j : Fin m, (2 * (⌊R ^ (α j)⌋₊ : ℝ) + 1))
      ≤ ∏ j : Fin m, (3 * R ^ (α j)) := by
        gcongr with j
        have h1 : (1 : ℝ) ≤ R ^ (α j) := Real.one_le_rpow hR (hα.nonneg j)
        have hfl : (⌊R ^ (α j)⌋₊ : ℝ) ≤ R ^ (α j) := Nat.floor_le (by positivity)
        linarith
    _ = (3 : ℝ) ^ m * ∏ j : Fin m, R ^ (α j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (3 : ℝ) ^ m * R ^ m := by
        rw [← Real.rpow_sum_of_pos hRpos, hα.sum_eq, Real.rpow_natCast]

/-! ### Twisted inhomogeneous approximation set -/

/-- The twisted inhomogeneous `Ψ`-approximable set `W_A(Ψ) ⊆ [0, 1]^n` for a matrix
`A : Matrix (Fin n) (Fin m) ℝ` and weight vector `α : Fin m → ℝ`. -/
def twistedApproxSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (α : Fin m → ℝ)
    (Ψ : Fin n → ℝ → ℝ) : Set (Fin n → ℝ) :=
  {b ∈ Set.Icc (0 : Fin n → ℝ) 1 |
    Set.Infinite {qp : (Fin m → ℤ) × (Fin n → ℤ) | qp.1 ≠ 0 ∧
      ∀ i : Fin n,
        |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
          Ψ i (weightedIntSupNorm α qp.1)}}

/-- Explicit set-builder formula for `twistedApproxSet`. -/
theorem twistedApproxSet_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (α : Fin m → ℝ)
    (Ψ : Fin n → ℝ → ℝ) :
    twistedApproxSet A α Ψ =
      {b ∈ Set.Icc (0 : Fin n → ℝ) 1 |
        Set.Infinite {qp : (Fin m → ℤ) × (Fin n → ℤ) | qp.1 ≠ 0 ∧
          ∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
              Ψ i (weightedIntSupNorm α qp.1)}} :=
  rfl

@[grind =]
theorem mem_twistedApproxSet_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (α : Fin m → ℝ)
    (Ψ : Fin n → ℝ → ℝ) (b : Fin n → ℝ) :
    b ∈ twistedApproxSet A α Ψ ↔
      b ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧
        Set.Infinite {qp : (Fin m → ℤ) × (Fin n → ℤ) | qp.1 ≠ 0 ∧
          ∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
              Ψ i (weightedIntSupNorm α qp.1)} :=
  Iff.rfl

/-- Every point of `twistedApproxSet A α Ψ` lies in `[0, 1]^n`. -/
theorem twistedApproxSet_subset_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (α : Fin m → ℝ)
    (Ψ : Fin n → ℝ → ℝ) :
    twistedApproxSet A α Ψ ⊆ Set.Icc (0 : Fin n → ℝ) 1 :=
  fun _ hb ↦ hb.1

/-- `twistedApproxSet A α Ψ` is monotone in the approximating functions `Ψ`. -/
theorem twistedApproxSet_mono {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (α : Fin m → ℝ)
    {Ψ Ψ' : Fin n → ℝ → ℝ} (hΨ : ∀ i r, Ψ i r ≤ Ψ' i r) :
    twistedApproxSet A α Ψ ⊆ twistedApproxSet A α Ψ' := by
  intro b hb
  refine ⟨hb.1, hb.2.mono ?_⟩
  rintro ⟨q, p⟩ ⟨hq0, hqp⟩
  exact ⟨hq0, fun i ↦ (hqp i).trans_le (hΨ i _)⟩

/-- Membership in `twistedApproxSet A α Ψ` is equivalent to having infinitely many nonzero integer
vectors `q : Fin m → ℤ` admitting a corresponding `p : Fin n → ℤ`. -/
theorem mem_twistedApproxSet_iff_infinite_q {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (α : Fin m → ℝ) (Ψ : Fin n → ℝ → ℝ) (b : Fin n → ℝ) :
    b ∈ twistedApproxSet A α Ψ ↔
      b ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧
        Set.Infinite {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
          ∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
              Ψ i (weightedIntSupNorm α q)} := by
  rw [mem_twistedApproxSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hqp hqfin ↦ ?_, fun hqinf ↦ ?_⟩
  · have hPfin (q : Fin m → ℤ) :
        Set.Finite {p : Fin n → ℤ | ∀ i : Fin n,
          |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
            Ψ i (weightedIntSupNorm α q)} := by
      let B : Set (Fin n → ℤ) :=
        Set.pi Set.univ fun i ↦
          Set.Icc ⌈(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - Ψ i (weightedIntSupNorm α q)⌉
            ⌊(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i + Ψ i (weightedIntSupNorm α q)⌋
      have hB : B.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
      refine hB.subset fun p hp ↦ Set.mem_univ_pi.mpr fun i ↦ ?_
      have hi := abs_lt.mp (hp i)
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    have hsub : {qp : (Fin m → ℤ) × (Fin n → ℤ) | qp.1 ≠ 0 ∧
        ∀ i : Fin n, |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
          Ψ i (weightedIntSupNorm α qp.1)} ⊆
        ⋃ q ∈ {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
          ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
            Ψ i (weightedIntSupNorm α q)},
          ({q} ×ˢ {p : Fin n → ℤ | ∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
              Ψ i (weightedIntSupNorm α q)}) := by
      rintro ⟨q, p⟩ ⟨hq0, hqp⟩
      exact Set.mem_biUnion ⟨hq0, p, hqp⟩ ⟨rfl, hqp⟩
    exact hqp ((hqfin.biUnion fun q _ ↦ (Set.finite_singleton q).prod (hPfin q)).subset hsub)
  · classical
    let f : {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
        ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
          Ψ i (weightedIntSupNorm α q)} → (Fin m → ℤ) × (Fin n → ℤ) :=
      fun q ↦ (q.1, q.2.2.choose)
    have hf_inj : Function.Injective f := fun q₁ q₂ h ↦
      Subtype.ext (congrArg Prod.fst h)
    have hrange : Set.range f ⊆ {qp : (Fin m → ℤ) × (Fin n → ℤ) | qp.1 ≠ 0 ∧
        ∀ i : Fin n, |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
          Ψ i (weightedIntSupNorm α qp.1)} := by
      rintro _ ⟨q, rfl⟩
      exact ⟨q.2.1, q.2.2.choose_spec⟩
    have : Infinite {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
        ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
          Ψ i (weightedIntSupNorm α q)} := hqinf.to_subtype
    exact (Set.infinite_range_of_injective hf_inj).mono hrange

/-- `twistedApproxSet A α Ψ` is Borel measurable for arbitrary `A`, `α`, and `Ψ`. -/
theorem measurableSet_twistedApproxSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (α : Fin m → ℝ)
    (Ψ : Fin n → ℝ → ℝ) :
    MeasurableSet (twistedApproxSet A α Ψ) := by
  classical
  let E : (Fin m → ℤ) × (Fin n → ℤ) → Set (Fin n → ℝ) := fun qp ↦
    {b | qp.1 ≠ 0 ∧ ∀ i : Fin n,
      |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
        Ψ i (weightedIntSupNorm α qp.1)}
  have hE_meas (qp : (Fin m → ℤ) × (Fin n → ℤ)) : MeasurableSet (E qp) := by
    by_cases hq : qp.1 = 0
    · have : E qp = ∅ := by ext b; simp [E, hq]
      rw [this]
      exact MeasurableSet.empty
    · have : E qp = ⋂ i : Fin n, {b : Fin n → ℝ |
          |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)| <
            Ψ i (weightedIntSupNorm α qp.1)} := by
        ext b
        simp [E, hq]
      rw [this]
      refine MeasurableSet.iInter fun i ↦ IsOpen.measurableSet ?_
      have hcont : Continuous (fun b : Fin n → ℝ ↦
          |(A *ᵥ (fun j ↦ (qp.1 j : ℝ))) i - b i - (qp.2 i : ℝ)|) :=
        ((continuous_const.sub (continuous_apply i)).sub continuous_const).abs
      exact isOpen_lt hcont continuous_const
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat ((Fin m → ℤ) × (Fin n → ℤ))
  have heq : {b : Fin n → ℝ | Set.Infinite {qp : (Fin m → ℤ) × (Fin n → ℤ) | b ∈ E qp}} =
      ⋂ N : ℕ, ⋃ qp : (Fin m → ℤ) × (Fin n → ℤ), ⋃ (_ : N ≤ idx qp), E qp := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hinf N
      have himg : (idx '' {qp | b ∈ E qp}).Infinite := hinf.image hidx.injOn
      obtain ⟨k, ⟨qp, hqp, rfl⟩, hk⟩ := himg.exists_gt N
      exact ⟨qp, hk.le, hqp⟩
    · intro hall
      refine Set.Infinite.of_image idx ?_
      refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
      obtain ⟨qp, hk, hqp⟩ := hall (N + 1)
      exact ⟨idx qp, ⟨qp, hqp, rfl⟩, by omega⟩
  have hmain : MeasurableSet {b : Fin n → ℝ |
      Set.Infinite {qp : (Fin m → ℤ) × (Fin n → ℤ) | b ∈ E qp}} := by
    rw [heq]
    exact MeasurableSet.iInter fun N ↦
      MeasurableSet.iUnion fun qp ↦ MeasurableSet.iUnion fun _ ↦ hE_meas qp
  change MeasurableSet (Set.Icc (0 : Fin n → ℝ) 1 ∩
    {b : Fin n → ℝ | Set.Infinite {qp : (Fin m → ℤ) × (Fin n → ℤ) | b ∈ E qp}})
  exact measurableSet_Icc.inter hmain

/-! ### Weighted singular and badly approximable matrices -/

/-- A matrix `A : Matrix (Fin n) (Fin m) ℝ` is `(v, α)`-singular if for every `ε > 0` and all
sufficiently large `N ≥ 1`, there exist `(q, p)` with `0 < |q|_α < N` and
`|(A q)_i - p_i| < ε * N ^ (-(v_i * m / n))` for every `i`. -/
def IsWeightedSingular {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
      0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < N ∧
        ∀ i : Fin n,
          |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| <
            ε * N ^ (-(v i * ((m : ℝ) / n)))

/-- Explicit defining equivalence for `IsWeightedSingular`. -/
theorem isWeightedSingular_def {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedSingular v α A ↔
      ∀ ε > (0 : ℝ), ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
          0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < N ∧
            ∀ i : Fin n,
              |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| <
                ε * N ^ (-(v i * ((m : ℝ) / n))) :=
  Iff.rfl

@[grind =]
theorem isWeightedSingular_iff {n m : ℕ} {v : Fin n → ℝ} {α : Fin m → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} :
    IsWeightedSingular v α A ↔
      ∀ ε > (0 : ℝ), ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
          0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < N ∧
            ∀ i : Fin n,
              |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| <
                ε * N ^ (-(v i * ((m : ℝ) / n))) :=
  Iff.rfl

/-- Limit-zero characterization of `(v, α)`-singularity:
`lim_{N → ∞} N * inf_{0 < |q|_α < N, p ∈ ℤ^n} max_i |A_i · q - p_i| ^ (n / (m * v_i)) = 0`. -/
theorem isWeightedSingular_iff_tendsto {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedSingular v α A ↔
      Filter.Tendsto
        (fun N : ℝ ↦
          N * sInf {r : ℝ | ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
            0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < N ∧
              r = Finset.univ.sup'
                (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun i ↦
                  |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^
                    ((n : ℝ) / ((m : ℝ) * v i))})
        Filter.atTop (nhds 0) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let i₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin m := ⟨0, hm⟩
  let S : ℝ → Set ℝ := fun N ↦
    {r : ℝ | ∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
      0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < N ∧
        r = Finset.univ.sup' Finset.univ_nonempty fun i ↦
          |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v i))}
  have hS_nonempty {N : ℝ} (hN : 1 < N) : (S N).Nonempty := by
    refine ⟨_, Pi.single j₀ (1 : ℤ), 0, ?_, ?_, rfl⟩
    · simp [weightedIntSupNorm_pi_single_one hα.pos]
    · simpa [weightedIntSupNorm_pi_single_one hα.pos] using hN
  have hS_bdd {N : ℝ} : BddBelow (S N) := by
    refine ⟨0, ?_⟩
    rintro r ⟨q, p, -, -, rfl⟩
    exact Finset.le_sup'_of_le _ (Finset.mem_univ i₀)
      (Real.rpow_nonneg (abs_nonneg _) _)
  constructor
  · intro hsing
    rw [Metric.tendsto_atTop]
    intro η hη
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
      (η / 2) ^ (v i * ((m : ℝ) / n))
    have hε : 0 < ε :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        Real.rpow_pos_of_pos (half_pos hη) _
    obtain ⟨N₀, _, hN₀⟩ := hsing ε hε
    refine ⟨max N₀ 2, fun N hN ↦ ?_⟩
    have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) ((le_max_right N₀ 2).trans hN)
    have hNpos : 0 < N := zero_lt_one.trans hN1
    obtain ⟨q, p, hq0, hqN, hqp⟩ := hN₀ N ((le_max_left N₀ 2).trans hN)
    let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v i))
    have hr_mem : r ∈ S N := ⟨q, p, hq0, hqN, rfl⟩
    have hr_le : r ≤ (η / 2) * N⁻¹ := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hexp : 0 < (n : ℝ) / ((m : ℝ) * v i) := by positivity [hv.pos i]
      have h1 := Real.rpow_le_rpow (abs_nonneg _) (hqp i).le hexp.le
      have hmul : (ε * N ^ (-(v i * ((m : ℝ) / n)))) ^ ((n : ℝ) / ((m : ℝ) * v i)) =
          ε ^ ((n : ℝ) / ((m : ℝ) * v i)) * N⁻¹ := by
        rw [Real.mul_rpow hε.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le]
        have heq : -(v i * ((m : ℝ) / n)) * ((n : ℝ) / ((m : ℝ) * v i)) = -1 := by
          field_simp [(hv.pos i).ne', hn0.ne', hm0.ne']
        rw [heq, Real.rpow_neg_one]
      rw [hmul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hNpos.le))
      have hε_le : ε ≤ (η / 2) ^ (v i * ((m : ℝ) / n)) :=
        Finset.inf'_le (fun j : Fin n ↦ (η / 2) ^ (v j * ((m : ℝ) / n))) (Finset.mem_univ i)
      calc ε ^ ((n : ℝ) / ((m : ℝ) * v i))
          ≤ ((η / 2) ^ (v i * ((m : ℝ) / n))) ^ ((n : ℝ) / ((m : ℝ) * v i)) :=
            Real.rpow_le_rpow hε.le hε_le hexp.le
        _ = η / 2 := by
            rw [← Real.rpow_mul (half_pos hη).le]
            have heq : v i * ((m : ℝ) / n) * ((n : ℝ) / ((m : ℝ) * v i)) = 1 := by
              field_simp [(hv.pos i).ne', hn0.ne', hm0.ne']
            rw [heq, Real.rpow_one]
    have hinf_nonneg : 0 ≤ sInf (S N) := le_csInf (hS_nonempty hN1) fun y hy ↦ by
      rcases hy with ⟨_, _, _, _, rfl⟩
      exact Finset.le_sup'_of_le _ (Finset.mem_univ i₀)
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hinf_le : sInf (S N) ≤ (η / 2) * N⁻¹ := (csInf_le hS_bdd hr_mem).trans hr_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hNpos.le hinf_nonneg)]
    calc N * sInf (S N)
        ≤ N * ((η / 2) * N⁻¹) := mul_le_mul_of_nonneg_left hinf_le hNpos.le
      _ = η / 2 := by field_simp [hNpos.ne']
      _ < η := half_lt_self hη
  · intro htend ε hε
    rw [Metric.tendsto_atTop] at htend
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
      ε ^ ((n : ℝ) / ((m : ℝ) * v i))
    have hη : 0 < η :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ Real.rpow_pos_of_pos hε _
    obtain ⟨N₁, hN₁⟩ := htend (η / 2) (half_pos hη)
    refine ⟨max N₁ 2, le_trans (by norm_num) (le_max_right N₁ 2), fun N hN ↦ ?_⟩
    have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) ((le_max_right N₁ 2).trans hN)
    have hNpos : 0 < N := zero_lt_one.trans hN1
    have hdist := hN₁ N ((le_max_left N₁ 2).trans hN)
    rw [Real.dist_eq, sub_zero] at hdist
    have hNinf : N * sInf (S N) < η / 2 := (le_abs_self _).trans_lt hdist
    have hinf_lt : sInf (S N) < η * N⁻¹ := by
      have : N * sInf (S N) < η := hNinf.trans (half_lt_self hη)
      rwa [← lt_div_iff₀' hNpos, div_eq_mul_inv] at this
    obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff hS_bdd (hS_nonempty hN1)).mp hinf_lt
    rcases hr_mem with ⟨q, p, hq0, hqN, rfl⟩
    refine ⟨q, p, hq0, hqN, fun i ↦ ?_⟩
    have hi_lt : |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v i)) <
        η * N⁻¹ :=
      (Finset.le_sup' (fun j : Fin n ↦
        |(A *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v j)))
        (Finset.mem_univ i)).trans_lt hr_lt
    have hexp : 0 < v i * ((m : ℝ) / n) := by positivity [hv.pos i]
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) _) hi_lt hexp
    have hleft : (|(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^
        ((n : ℝ) / ((m : ℝ) * v i))) ^ (v i * ((m : ℝ) / n)) =
        |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      have heq : (n : ℝ) / ((m : ℝ) * v i) * (v i * ((m : ℝ) / n)) = 1 := by
        field_simp [(hv.pos i).ne', hn0.ne', hm0.ne']
      rw [heq, Real.rpow_one]
    rw [hleft, Real.mul_rpow hη.le (inv_nonneg.mpr hNpos.le), ← Real.rpow_neg_one N,
      ← Real.rpow_mul hNpos.le, neg_one_mul] at hpow
    refine hpow.trans_le (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _))
    have hη_le : η ≤ ε ^ ((n : ℝ) / ((m : ℝ) * v i)) :=
      Finset.inf'_le (fun j : Fin n ↦ ε ^ ((n : ℝ) / ((m : ℝ) * v j))) (Finset.mem_univ i)
    calc η ^ (v i * ((m : ℝ) * (n : ℝ)⁻¹))
        ≤ (ε ^ ((n : ℝ) / ((m : ℝ) * v i))) ^ (v i * ((m : ℝ) / n)) := by
          simpa [div_eq_mul_inv] using Real.rpow_le_rpow hη.le hη_le hexp.le
      _ = ε := by
          rw [← Real.rpow_mul hε.le]
          have heq : (n : ℝ) / ((m : ℝ) * v i) * (v i * ((m : ℝ) / n)) = 1 := by
            field_simp [(hv.pos i).ne', hn0.ne', hm0.ne']
          rw [heq, Real.rpow_one]

/-- A matrix `A : Matrix (Fin n) (Fin m) ℝ` is `(v, α)`-badly approximable if
`|q|_α * max_i |(A q)_i - p_i| ^ (n / (m * v_i))` is bounded below by a positive constant `c > 0`
for all integer pairs `(q, p)` with `|q|_α ≥ M`. -/
def IsWeightedBadlyApproximable {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ M : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ),
    M ≤ weightedIntSupNorm α q →
      c ≤ weightedIntSupNorm α q *
        if hn : n = 0 then 0
        else
          let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
          Finset.univ.sup' Finset.univ_nonempty fun i ↦
            |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v i))

/-- Explicit defining equivalence for `IsWeightedBadlyApproximable`. -/
theorem isWeightedBadlyApproximable_def {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedBadlyApproximable v α A ↔
      ∃ c > (0 : ℝ), ∃ M : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ),
        M ≤ weightedIntSupNorm α q →
          c ≤ weightedIntSupNorm α q *
            if hn : n = 0 then 0
            else
              let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
              Finset.univ.sup' Finset.univ_nonempty fun i ↦
                |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v i)) :=
  Iff.rfl

@[grind =]
theorem isWeightedBadlyApproximable_iff {n m : ℕ} {v : Fin n → ℝ} {α : Fin m → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} :
    IsWeightedBadlyApproximable v α A ↔
      ∃ c > (0 : ℝ), ∃ M : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ),
        M ≤ weightedIntSupNorm α q →
          c ≤ weightedIntSupNorm α q *
            if hn : n = 0 then 0
            else
              let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
              Finset.univ.sup' Finset.univ_nonempty fun i ↦
                |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ ((n : ℝ) / ((m : ℝ) * v i)) :=
  Iff.rfl

/-- Simplified characterization of `IsWeightedBadlyApproximable` when `1 ≤ n`, `1 ≤ m`, and
`v` is positive, expressed using `(weightedSupNorm v (A q - p)) ^ (n / m)`. -/
theorem isWeightedBadlyApproximable_iff_of_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (α : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedBadlyApproximable v α A ↔
      ∃ c > (0 : ℝ), ∃ M : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ),
        M ≤ weightedIntSupNorm α q →
          c ≤ weightedIntSupNorm α q *
            (weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ))) ^
              ((n : ℝ) / m) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp only [isWeightedBadlyApproximable_iff, hn0, ↓reduceDIte]
  constructor <;> rintro ⟨c, hc, M, h⟩ <;> refine ⟨c, hc, M, fun q p hq ↦ ?_⟩
  · simpa [weightedSupNorm_rpow_eq_sup' hn hm hv] using h q p hq
  · simpa [← weightedSupNorm_rpow_eq_sup' hn hm hv] using h q p hq

/-- Global characterization of `(v, α)`-bad approximability over all nonzero integer vectors
`q ≠ 0` and all `p : Fin n → ℤ`. -/
theorem isWeightedBadlyApproximable_iff_forall_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedBadlyApproximable v α A ↔
      ∃ c > (0 : ℝ), ∀ q : Fin m → ℤ, q ≠ 0 → ∀ p : Fin n → ℤ,
        c * (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) <
          weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) := by
  classical
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn : 0 < (m : ℝ) / n := div_pos hm0 hn0
  have hnm : 0 < (n : ℝ) / m := div_pos hn0 hm0
  rw [isWeightedBadlyApproximable_iff_of_pos hn hm hv.pos]
  constructor
  · rintro ⟨c, hc, M, hM⟩
    have hne : ∀ q : Fin m → ℤ, q ≠ 0 → ∀ p : Fin n → ℤ,
        0 < weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) := by
      intro q hq p
      rw [weightedSupNorm_pos_iff hv.pos]
      intro hzero
      obtain ⟨j₀, hj₀⟩ : ∃ j, q j ≠ 0 := by
        by_contra! hall
        exact hq (funext hall)
      obtain ⟨k, hk⟩ := exists_nat_ge ((max M 1) ^ (α j₀))
      have hk1 : 1 ≤ k := by
        have h1 : (1 : ℝ) ≤ (max M 1) ^ (α j₀) :=
          Real.one_le_rpow (le_max_right M 1) (hα.nonneg j₀)
        exact_mod_cast h1.trans hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      let q' : Fin m → ℤ := (k : ℤ) • q
      let p' : Fin n → ℤ := (k : ℤ) • p
      have hq'M : M ≤ weightedIntSupNorm α q' := by
        have hkj0 : M ≤ (k : ℝ) ^ (α j₀)⁻¹ := by
          have hk' : max M 1 ≤ (k : ℝ) ^ (α j₀)⁻¹ := by
            have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans (le_max_right M 1)) _)
              hk (inv_pos.mpr (hα.pos j₀)).le
            rwa [← Real.rpow_mul (zero_le_one.trans (le_max_right M 1)),
              mul_inv_cancel₀ (hα.pos j₀).ne', Real.rpow_one] at h1
          exact (le_max_left M 1).trans hk'
        have hqj0 : |(q' j₀ : ℝ)| ^ (α j₀)⁻¹ ≥ (k : ℝ) ^ (α j₀)⁻¹ := by
          have hjabs : (1 : ℝ) ≤ |(q j₀ : ℝ)| := by
            simpa [Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr (Int.natAbs_pos.mpr hj₀)
          have hkabs : (k : ℝ) ≤ |(q' j₀ : ℝ)| := by
            simp only [q', Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
              abs_of_pos hkpos]
            exact le_mul_of_one_le_right hkpos.le hjabs
          exact Real.rpow_le_rpow hkpos.le hkabs (inv_pos.mpr (hα.pos j₀)).le
        exact hkj0.trans (hqj0.trans (le_weightedIntSupNorm α q' j₀))
      have hzero' : (fun i ↦ (A *ᵥ (fun j ↦ (q' j : ℝ))) i - (p' i : ℝ)) = 0 := by
        ext i
        have hi := congrFun hzero i
        simp only [Pi.zero_apply] at hi
        have hmul : (fun j ↦ (q' j : ℝ)) = (k : ℝ) • (fun j ↦ (q j : ℝ)) := by
          ext j; simp [q', smul_eq_mul]
        rw [hmul, mulVec_smul]
        simp only [p', Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
        calc (k : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i - (k : ℝ) * (p i : ℝ)
            = (k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) := by ring
          _ = 0 := by rw [hi, mul_zero]
      have hbad := hM q' p' hq'M
      rw [hzero', weightedSupNorm_zero hv.pos, Real.zero_rpow hnm.ne', mul_zero] at hbad
      exact hc.not_ge hbad
    let f : (Fin m → ℤ) → ℝ := fun q ↦
      (weightedIntSupNorm α q) ^ ((m : ℝ) / n) *
        weightedSupNorm v (fun i ↦
          (A *ᵥ (fun j ↦ (q j : ℝ))) i - (round ((A *ᵥ (fun j ↦ (q j : ℝ))) i) : ℝ))
    have hf_pos : ∀ q : Fin m → ℤ, q ≠ 0 → 0 < f q := fun q hq ↦
      mul_pos (Real.rpow_pos_of_pos ((weightedIntSupNorm_pos_iff hα.pos).mpr hq) _)
        (hne q hq _)
    have hf_le (q : Fin m → ℤ) (p : Fin n → ℤ) :
        f q ≤ (weightedIntSupNorm α q) ^ ((m : ℝ) / n) *
          weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (weightedIntSupNorm_nonneg α q) _)
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      rw [weightedSupNorm_eq_sup', weightedSupNorm_eq_sup']
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hround : |(A *ᵥ (fun j ↦ (q j : ℝ))) i -
          (round ((A *ᵥ (fun j ↦ (q j : ℝ))) i) : ℝ)| ≤
          |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| := round_le _ _
      exact (Real.rpow_le_rpow (abs_nonneg _) hround (inv_pos.mpr (hv.pos i)).le).trans
        (Finset.le_sup' (fun j : Fin n ↦
          |(A *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)| ^ (v j)⁻¹) (Finset.mem_univ i))
    let S : Set (Fin m → ℤ) := {q | q ≠ 0 ∧ weightedIntSupNorm α q < M}
    have hS_fin : S.Finite := (finite_setOf_weightedIntSupNorm_lt hα.pos M).subset fun _ hq ↦ hq.2
    let c₀ : ℝ := c ^ ((m : ℝ) / n)
    have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos hc _
    have hbad_bound : ∀ (q : Fin m → ℤ) (p : Fin n → ℤ),
        M ≤ weightedIntSupNorm α q →
          c₀ ≤ (weightedIntSupNorm α q) ^ ((m : ℝ) / n) *
            weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) := by
      intro q p hqM
      have hpow := Real.rpow_le_rpow hc.le (hM q p hqM) hmn.le
      rw [Real.mul_rpow (weightedIntSupNorm_nonneg α q)
        (Real.rpow_nonneg (weightedSupNorm_nonneg v _) _),
        ← Real.rpow_mul (weightedSupNorm_nonneg v _)] at hpow
      have hexp1 : (n : ℝ) / m * ((m : ℝ) / n) = 1 := by field_simp [hn0.ne', hm0.ne']
      rw [hexp1, Real.rpow_one] at hpow
      exact hpow
    by_cases hS_empty : hS_fin.toFinset.Nonempty
    · let c₁ : ℝ := hS_fin.toFinset.inf' hS_empty f
      have hc₁ : 0 < c₁ := (Finset.lt_inf'_iff hS_empty).mpr fun q hq ↦
        hf_pos q ((hS_fin.mem_toFinset.mp hq).1)
      refine ⟨(min c₀ c₁) / 2, half_pos (lt_min hc₀ hc₁), fun q hq p ↦ ?_⟩
      have hqpos : 0 < weightedIntSupNorm α q := (weightedIntSupNorm_pos_iff hα.pos).mpr hq
      have hprod : min c₀ c₁ ≤ (weightedIntSupNorm α q) ^ ((m : ℝ) / n) *
          weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) := by
        by_cases hqM : M ≤ weightedIntSupNorm α q
        · exact (min_le_left c₀ c₁).trans (hbad_bound q p hqM)
        · have hqS : q ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨hq, lt_of_not_ge hqM⟩
          exact (min_le_right c₀ c₁).trans ((Finset.inf'_le f hqS).trans (hf_le q p))
      have hlt : min c₀ c₁ / 2 < (weightedIntSupNorm α q) ^ ((m : ℝ) / n) *
          weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) :=
        (half_lt_self (lt_min hc₀ hc₁)).trans_le hprod
      have hexp : (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) =
          ((weightedIntSupNorm α q) ^ ((m : ℝ) / n))⁻¹ := by
        rw [neg_div, Real.rpow_neg hqpos.le]
      rw [hexp, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hqpos _)]
      simpa [mul_comm] using hlt
    · refine ⟨c₀ / 2, half_pos hc₀, fun q hq p ↦ ?_⟩
      have hqpos : 0 < weightedIntSupNorm α q := (weightedIntSupNorm_pos_iff hα.pos).mpr hq
      have hqM : M ≤ weightedIntSupNorm α q := by
        by_contra! hlt
        exact hS_empty ⟨q, hS_fin.mem_toFinset.mpr ⟨hq, hlt⟩⟩
      have hlt : c₀ / 2 < (weightedIntSupNorm α q) ^ ((m : ℝ) / n) *
          weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) :=
        (half_lt_self hc₀).trans_le (hbad_bound q p hqM)
      have hexp : (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) =
          ((weightedIntSupNorm α q) ^ ((m : ℝ) / n))⁻¹ := by
        rw [neg_div, Real.rpow_neg hqpos.le]
      rw [hexp, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hqpos _)]
      simpa [mul_comm] using hlt
  · rintro ⟨c, hc, hforall⟩
    refine ⟨c ^ ((n : ℝ) / m), Real.rpow_pos_of_pos hc _, 1, fun q p hq1 ↦ ?_⟩
    have hqpos : 0 < weightedIntSupNorm α q := zero_lt_one.trans_le hq1
    have hqne : q ≠ 0 := (weightedIntSupNorm_pos_iff hα.pos).mp hqpos
    have hlt := hforall q hqne p
    have hpow := Real.rpow_le_rpow (by positivity) hlt.le hnm.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hqpos.le _), ← Real.rpow_mul hqpos.le] at hpow
    have heq : -(m : ℝ) / n * ((n : ℝ) / m) = -1 := by
      field_simp [hn0.ne', hm0.ne']
    rw [heq, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hqpos] at hpow
    simpa [mul_comm] using hpow

/-- The return level set `L_α(v, A, ε)` of natural numbers `l` for which the Diophantine system
`|(A q)_i - p_i| < ε * 2 ^ (-l * v_i * m / n)` with `0 < |q|_α < 2 ^ l` admits no integer
solution `(q, p)`. -/
noncomputable def returnLevelSet {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) : Set ℕ :=
  {l : ℕ | ¬∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
    0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < (2 : ℝ) ^ l ∧
      ∀ i : Fin n,
        |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| <
          ε * (2 : ℝ) ^ (-((l : ℝ) * v i * ((m : ℝ) / n)))}

/-- Explicit defining formula for `returnLevelSet`. -/
theorem returnLevelSet_def {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) :
    returnLevelSet v α A ε =
      {l : ℕ | ¬∃ (q : Fin m → ℤ) (p : Fin n → ℤ),
        0 < weightedIntSupNorm α q ∧ weightedIntSupNorm α q < (2 : ℝ) ^ l ∧
          ∀ i : Fin n,
            |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| <
              ε * (2 : ℝ) ^ (-((l : ℝ) * v i * ((m : ℝ) / n)))} :=
  rfl

@[simp, grind =]
theorem mem_returnLevelSet_iff {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) (l : ℕ) :
    l ∈ returnLevelSet v α A ε ↔
      ∀ (q : Fin m → ℤ) (p : Fin n → ℤ),
        0 < weightedIntSupNorm α q → weightedIntSupNorm α q < (2 : ℝ) ^ l →
          ∃ i : Fin n,
            ε * (2 : ℝ) ^ (-((l : ℝ) * v i * ((m : ℝ) / n))) ≤
              |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| := by
  simp only [returnLevelSet_def, Set.mem_ofPred_eq, not_exists, not_and, not_forall, not_lt]

/-- `returnLevelSet v α A ε` is antitone in `ε`. -/
theorem returnLevelSet_anti {n m : ℕ} (v : Fin n → ℝ) (α : Fin m → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    returnLevelSet v α A ε₂ ⊆ returnLevelSet v α A ε₁ := by
  intro l hl ⟨q, p, hq0, hql, hqp⟩
  refine hl ⟨q, p, hq0, hql, fun i ↦ (hqp i).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg zero_le_two _)

/-- `0` always belongs to `returnLevelSet v α A ε` when `α` is positive, since every nonzero
integer vector has `weightedIntSupNorm α q ≥ 1 = 2 ^ 0`. -/
theorem zero_mem_returnLevelSet {n m : ℕ} (v : Fin n → ℝ) {α : Fin m → ℝ}
    (hα : ∀ j, 0 < α j) (A : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) :
    0 ∈ returnLevelSet v α A ε := by
  rintro ⟨q, _, hq0, hql, -⟩
  have hqne : q ≠ 0 := (weightedIntSupNorm_pos_iff hα).mp hq0
  have hge1 : 1 ≤ weightedIntSupNorm α q := one_le_weightedIntSupNorm_of_ne_zero hα hqne
  simp only [pow_zero] at hql
  linarith

private lemma exists_pow_two_le_lt {k : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ k ≤ x) :
    ∃ l : ℕ, k ≤ l ∧ (2 : ℝ) ^ l ≤ x ∧ x < (2 : ℝ) ^ (l + 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hxnat : 2 ^ k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hxpos.le).mpr (by exact_mod_cast hx)
  have hfloor_pos : 0 < ⌊x⌋₊ := lt_of_lt_of_le (pow_pos zero_lt_two k) hxnat
  have hlog : k ≤ Nat.log 2 ⌊x⌋₊ := (Nat.le_log_iff_pow_le one_lt_two hfloor_pos.ne').mpr hxnat
  refine ⟨Nat.log 2 ⌊x⌋₊, hlog, ?_, ?_⟩
  · have := Nat.pow_log_le_self 2 hfloor_pos.ne'
    exact_mod_cast (le_trans (Nat.cast_le.mpr this) (Nat.floor_le hxpos.le))
  · have hlt : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hlt' : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1) := by exact_mod_cast hlt
    exact (Nat.lt_floor_add_one x).trans_le hlt'

/-- A matrix `A` is `(v, α)`-singular if and only if `returnLevelSet v α A ε` is finite for every
`ε > 0`. -/
theorem isWeightedSingular_iff_forall_finite_returnLevelSet {n m : ℕ}
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (α : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedSingular v α A ↔ ∀ ε > (0 : ℝ), (returnLevelSet v α A ε).Finite := by
  constructor
  · intro hsing ε hε
    obtain ⟨N₀, _, hN₀⟩ := hsing ε hε
    obtain ⟨k, hk⟩ := exists_nat_ge N₀
    refine (Finset.finite_toSet (Finset.range k)).subset fun l hl ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hkl
    have h2l : N₀ ≤ (2 : ℝ) ^ l := by
      refine hk.trans ?_
      exact_mod_cast (hkl.trans_lt Nat.lt_two_pow_self).le
    obtain ⟨q, p, hq0, hql, hqp⟩ := hN₀ ((2 : ℝ) ^ l) h2l
    refine hl ⟨q, p, hq0, hql, fun i ↦ ?_⟩
    convert hqp i using 2
    rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul zero_le_two]
    ring_nf
  · intro hfin ε hε
    by_cases hm : m = 0
    · exfalso
      have hfin1 := hfin 1 zero_lt_one
      have huniv : returnLevelSet v α A 1 = Set.univ := by
        ext l
        simp only [mem_returnLevelSet_iff, Set.mem_univ, iff_true]
        intro q _ hq0
        subst hm
        simp [weightedIntSupNorm_def] at hq0
      rw [huniv] at hfin1
      exact Set.infinite_univ hfin1
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    by_cases hn : n = 0
    · refine ⟨2, by norm_num, fun N hN ↦ ?_⟩
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      let j₀ : Fin m := ⟨0, hmpos⟩
      refine ⟨Pi.single j₀ (1 : ℤ), 0, ?_, ?_, fun i ↦ Fin.elim0 (hn ▸ i)⟩
      · have hle : (1 : ℝ) ≤ weightedIntSupNorm α (Pi.single j₀ (1 : ℤ)) := by
          have := le_weightedIntSupNorm α (Pi.single j₀ (1 : ℤ)) j₀
          simpa [j₀] using this
        linarith
      · have : Nonempty (Fin m) := ⟨j₀⟩
        rw [weightedIntSupNorm_def, weightedSupNorm_eq_sup', Finset.sup'_lt_iff]
        intro j _
        by_cases hj : j = j₀
        · subst hj
          simpa using (by linarith : (1 : ℝ) < N)
        · simp only [Pi.single_eq_of_ne hj, Int.cast_zero, abs_zero]
          rcases eq_or_ne (α j)⁻¹ 0 with h0 | hne
          · simp [h0]; linarith
          · simp [Real.zero_rpow hne]; linarith
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hnpos
    let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
    let ε' : ℝ := ε / (2 : ℝ) ^ (((m : ℝ) / n) * vmax)
    have hε' : 0 < ε' := div_pos hε (Real.rpow_pos_of_pos zero_lt_two _)
    have hfin' := hfin ε' hε'
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ l ≥ k, l ∉ returnLevelSet v α A ε' := by
      by_cases hne : (returnLevelSet v α A ε').Nonempty
      · obtain ⟨b, hb⟩ := hfin'.bddAbove
        exact ⟨b + 1, fun l hl hmem ↦ by have := hb hmem; omega⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun l _ hmem ↦ by rw [hne] at hmem; exact hmem⟩
    refine ⟨(2 : ℝ) ^ k, one_le_pow₀ one_le_two, fun N hN ↦ ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
    obtain ⟨l, hkl, h2l_le, hN_lt⟩ := exists_pow_two_le_lt hN
    have hnot := hk l hkl
    rw [mem_returnLevelSet_iff] at hnot
    push Not at hnot
    obtain ⟨q, p, hq0, hql, hqp⟩ := hnot
    refine ⟨q, p, hq0, hql.trans_le h2l_le, fun i ↦ (hqp i).trans ?_⟩
    have hvi_le : v i ≤ vmax := Finset.le_sup' v (Finset.mem_univ i)
    have h2pos : (0 : ℝ) < 2 := zero_lt_two
    have hexp1 : -((l : ℝ) * v i * ((m : ℝ) / n)) - ((m : ℝ) / n) * vmax ≤
        -(((l + 1 : ℕ) : ℝ) * v i * ((m : ℝ) / n)) := by
      push_cast
      nlinarith [div_pos hm0 hn0]
    have hstep1 : ε' * (2 : ℝ) ^ (-((l : ℝ) * v i * ((m : ℝ) / n))) ≤
        ε * (2 : ℝ) ^ (-(((l + 1 : ℕ) : ℝ) * v i * ((m : ℝ) / n))) := by
      have hdiv : ε' = ε * (2 : ℝ) ^ (-(((m : ℝ) / n) * vmax)) := by
        simp only [ε', div_eq_mul_inv, Real.rpow_neg h2pos.le]
      rw [hdiv, mul_assoc, ← Real.rpow_add h2pos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hε.le
      linarith
    have hstep2 : (2 : ℝ) ^ (-(((l + 1 : ℕ) : ℝ) * v i * ((m : ℝ) / n))) <
        N ^ (-(v i * ((m : ℝ) / n))) := by
      have hneg_exp : -(v i * ((m : ℝ) / n)) < 0 := by
        have : 0 < v i * ((m : ℝ) / n) := mul_pos (hv i) (div_pos hm0 hn0)
        linarith
      have hrewrite : (2 : ℝ) ^ (-(((l + 1 : ℕ) : ℝ) * v i * ((m : ℝ) / n))) =
          ((2 : ℝ) ^ (l + 1)) ^ (-(v i * ((m : ℝ) / n))) := by
        rw [← Real.rpow_natCast (2 : ℝ) (l + 1), ← Real.rpow_mul h2pos.le]
        congr 1
        ring
      rw [hrewrite]
      exact Real.rpow_lt_rpow_of_neg hNpos hN_lt hneg_exp
    exact hstep1.trans_lt (mul_lt_mul_of_pos_left hstep2 hε)

/-- Return-level-set characterization of `(v, α)`-bad approximability:
`IsWeightedBadlyApproximable v α A` if and only if there exist `ε > 0` and `k : ℕ` such that
`Set.Ici k ⊆ returnLevelSet v α A ε`. -/
theorem isWeightedBadlyApproximable_iff_exists_ici_subset_returnLevelSet {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ}
    (hv : IsWeightVec v) (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ) :
    IsWeightedBadlyApproximable v α A ↔
      ∃ ε > (0 : ℝ), ∃ k : ℕ, Set.Ici k ⊆ returnLevelSet v α A ε := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn_neg : -(m : ℝ) / n < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hm0) hn0
  have hnm : 0 < (n : ℝ) / m := div_pos hn0 hm0
  constructor
  · intro hbad
    obtain ⟨c, hc, hc_all⟩ :=
      (isWeightedBadlyApproximable_iff_forall_ne_zero hn hm hv hα A).mp hbad
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ c ^ (v i)
    have hε : 0 < ε :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ Real.rpow_pos_of_pos hc _
    refine ⟨ε, hε, 0, fun l _ ↦ ?_⟩
    rw [mem_returnLevelSet_iff]
    intro q p hq0 hql
    by_contra! hqp
    have hqne : q ≠ 0 := (weightedIntSupNorm_pos_iff hα.pos).mp hq0
    have hsup : weightedSupNorm v (fun i ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)) <
        c * (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) := by
      rw [weightedSupNorm_eq_sup', Finset.sup'_lt_iff]
      intro i _
      have hvi_inv : 0 < (v i)⁻¹ := inv_pos.mpr (hv.pos i)
      have h1 := Real.rpow_lt_rpow (abs_nonneg _) (hqp i) hvi_inv
      have h2 : (ε * (2 : ℝ) ^ (-((l : ℝ) * v i * ((m : ℝ) / n)))) ^ (v i)⁻¹ ≤
          c * ((2 : ℝ) ^ l) ^ (-(m : ℝ) / n) := by
        rw [Real.mul_rpow hε.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two]
        have heq : -((l : ℝ) * v i * ((m : ℝ) / n)) * (v i)⁻¹ = (l : ℝ) * (-(m : ℝ) / n) := by
          field_simp [(hv.pos i).ne']
        rw [heq, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pow_nonneg zero_le_two l) _)
        have hε_le : ε ≤ c ^ (v i) :=
          Finset.inf'_le (fun j : Fin n ↦ c ^ (v j)) (Finset.mem_univ i)
        calc ε ^ (v i)⁻¹
            ≤ (c ^ (v i)) ^ (v i)⁻¹ := Real.rpow_le_rpow hε.le hε_le hvi_inv.le
          _ = c := by rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ (hv.pos i).ne', Real.rpow_one]
      have h3 : ((2 : ℝ) ^ l) ^ (-(m : ℝ) / n) < (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) :=
        Real.rpow_lt_rpow_of_neg hq0 hql hmn_neg
      exact h1.trans (h2.trans_lt (mul_lt_mul_of_pos_left h3 hc))
    exact (hc_all q hqne p).not_gt hsup
  · rintro ⟨ε, hε, k, hk⟩
    let c₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ ε ^ (v i)⁻¹
    have hc₁ : 0 < c₁ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ Real.rpow_pos_of_pos hε _
    let c₀ : ℝ := (c₁ * (2 : ℝ) ^ (-(m : ℝ) / n)) ^ ((n : ℝ) / m)
    have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (mul_pos hc₁ (Real.rpow_pos_of_pos zero_lt_two _)) _
    rw [isWeightedBadlyApproximable_iff_of_pos hn hm hv.pos]
    refine ⟨c₀, hc₀, (2 : ℝ) ^ k, fun q p hqM ↦ ?_⟩
    have hqpos : 0 < weightedIntSupNorm α q := lt_of_lt_of_le (by positivity) hqM
    obtain ⟨l, hkl, h2l_le, hq_lt⟩ := exists_pow_two_le_lt hqM
    have hl1_mem : l + 1 ∈ returnLevelSet v α A ε := hk (show k ≤ l + 1 by omega)
    rw [mem_returnLevelSet_iff] at hl1_mem
    obtain ⟨i, hi⟩ := hl1_mem q p hqpos hq_lt
    have hvi_inv : 0 < (v i)⁻¹ := inv_pos.mpr (hv.pos i)
    have hi_pow :=
      Real.rpow_le_rpow (mul_nonneg hε.le (Real.rpow_nonneg zero_le_two _)) hi hvi_inv.le
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two] at hi_pow
    have hexp_eq : -(((l + 1 : ℕ) : ℝ) * v i * ((m : ℝ) / n)) * (v i)⁻¹ =
        (-(m : ℝ) / n) + (l : ℝ) * (-(m : ℝ) / n) := by
      push_cast
      field_simp [(hv.pos i).ne']
      ring
    rw [hexp_eq, Real.rpow_add zero_lt_two, Real.rpow_mul zero_le_two,
      Real.rpow_natCast] at hi_pow
    have hc₁_le : c₁ ≤ ε ^ (v i)⁻¹ :=
      Finset.inf'_le (fun j : Fin n ↦ ε ^ (v j)⁻¹) (Finset.mem_univ i)
    have hq_exp : (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) ≤ ((2 : ℝ) ^ l) ^ (-(m : ℝ) / n) :=
      Real.rpow_le_rpow_of_nonpos (pow_pos zero_lt_two l) h2l_le hmn_neg.le
    have hbound : c₁ * (2 : ℝ) ^ (-(m : ℝ) / n) * (weightedIntSupNorm α q) ^ (-(m : ℝ) / n) ≤
        weightedSupNorm v (fun r ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) r - (p r : ℝ)) := by
      calc c₁ * (2 : ℝ) ^ (-(m : ℝ) / n) * (weightedIntSupNorm α q) ^ (-(m : ℝ) / n)
          ≤ ε ^ (v i)⁻¹ * ((2 : ℝ) ^ (-(m : ℝ) / n) * ((2 : ℝ) ^ l) ^ (-(m : ℝ) / n)) := by
            rw [mul_assoc]
            gcongr
        _ ≤ |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ^ (v i)⁻¹ := hi_pow
        _ ≤ weightedSupNorm v (fun r ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) r - (p r : ℝ)) :=
            le_weightedSupNorm v (fun r ↦ (A *ᵥ (fun j ↦ (q j : ℝ))) r - (p r : ℝ)) i
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg zero_le_two _))
        (Real.rpow_nonneg hqpos.le _)) hbound hnm.le
    rw [Real.mul_rpow (mul_nonneg hc₁.le (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg hqpos.le _), ← Real.rpow_mul hqpos.le] at hpow
    have heq : -(m : ℝ) / n * ((n : ℝ) / m) = -1 := by
      field_simp [hn0.ne', hm0.ne']
    rw [heq, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hqpos] at hpow
    simpa [c₀, mul_comm] using hpow

/-- Every `(v, α)`-badly approximable matrix is `(v, α)`-non-singular (`Bad_α(v) ⊆ Sing_α(v)ᶜ`). -/
theorem IsWeightedBadlyApproximable.not_isWeightedSingular {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A) :
    ¬IsWeightedSingular v α A := by
  intro hsing
  obtain ⟨ε, hε, k, hk⟩ :=
    (isWeightedBadlyApproximable_iff_exists_ici_subset_returnLevelSet hn hm hv hα A).mp hbad
  have hfin := (isWeightedSingular_iff_forall_finite_returnLevelSet hv.pos α A).mp hsing ε hε
  exact (Set.Ici_infinite k) (hfin.subset hk)

/-! ### Nontrivial witnesses -/

/-- The zero matrix is `(v, α)`-singular whenever `1 ≤ m` and `α` is a weight vector. -/
theorem isWeightedSingular_zero {n m : ℕ} (hm : 1 ≤ m)
    (v : Fin n → ℝ) {α : Fin m → ℝ} (hα : IsWeightVec α) :
    IsWeightedSingular v α (0 : Matrix (Fin n) (Fin m) ℝ) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (Nat.ne_of_gt hm)
  intro ε hε
  refine ⟨2, by norm_num, fun N hN ↦ ?_⟩
  refine ⟨Pi.single ⟨0, hmpos⟩ (1 : ℤ), 0, ?_, ?_, fun i ↦ ?_⟩
  · simp [weightedIntSupNorm_pi_single_one hα.pos]
  · simp only [weightedIntSupNorm_pi_single_one hα.pos]
    linarith
  · simp only [zero_mulVec, Pi.zero_apply, Int.cast_zero, sub_self, abs_zero]
    exact mul_pos hε (Real.rpow_pos_of_pos (by linarith) _)

/-- The zero matrix is not `(v, α)`-badly approximable whenever `1 ≤ n`, `1 ≤ m`, and `v`, `α`
are weight vectors. -/
theorem not_isWeightedBadlyApproximable_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α) :
    ¬IsWeightedBadlyApproximable v α (0 : Matrix (Fin n) (Fin m) ℝ) :=
  fun hbad ↦ hbad.not_isWeightedSingular hn hm hv hα (isWeightedSingular_zero hm v hα)

/-- For `n = m = 2` with equal weights `![1, 1]`, the diagonal matrix `diag(√2, √2)` is
badly approximable. -/
theorem isWeightedBadlyApproximable_sqrt_two_diag_finTwo :
    IsWeightedBadlyApproximable (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
      (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) := by
  obtain ⟨c, hc, hsqrt⟩ := TauCeti.badlyApproximable_iff.mp TauCeti.badlyApproximable_sqrt_two
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  have hcoord : ∀ (z p : ℤ), z ≠ 0 → c ≤ |(z : ℝ)| * |√2 * (z : ℝ) - (p : ℝ)| := by
    intro z p hz
    have hnat : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    rcases le_or_gt 0 z with hz0 | hz0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      have hk : 0 < k := by exact_mod_cast hnat
      have h1 := hsqrt k hk
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
      rw [mul_comm √2 (k : ℝ)]
      exact round_le ((k : ℝ) * √2) p
    · obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hz0.le)
      have hkpos : 0 < k := by omega
      have hzeq : (z : ℝ) = -(k : ℝ) := by
        have : z = -(k : ℤ) := by omega
        simp [this]
      have h1 := hsqrt k hkpos
      rw [hzeq, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
      have habs : |√2 * -(k : ℝ) - (p : ℝ)| = |(k : ℝ) * √2 - ((-p : ℤ) : ℝ)| := by
        rw [← abs_neg]
        congr 1
        push_cast
        ring
      rw [habs]
      exact round_le ((k : ℝ) * √2) (-p)
  rw [isWeightedBadlyApproximable_iff_of_pos (by decide) (by decide) h11.pos]
  refine ⟨c, hc, 1, fun q p hq1 ↦ ?_⟩
  have hnorm_eq : weightedIntSupNorm (![1, 1] : Fin 2 → ℝ) q =
      max |(q 0 : ℝ)| |(q 1 : ℝ)| := by
    refine le_antisymm ((weightedIntSupNorm_le_iff (by positivity)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp
      · simp
    · refine max_le ?_ ?_
      · simpa using le_weightedIntSupNorm (![1, 1] : Fin 2 → ℝ) q 0
      · simpa using le_weightedIntSupNorm (![1, 1] : Fin 2 → ℝ) q 1
  have hmax : (1 : ℝ) ≤ max |(q 0 : ℝ)| |(q 1 : ℝ)| := hnorm_eq ▸ hq1
  have herr : ∀ i : Fin 2, |√2 * (q i : ℝ) - (p i : ℝ)| ≤
      weightedSupNorm (![1, 1] : Fin 2 → ℝ) (fun j ↦
        (Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)) := by
    intro i
    have hle := le_weightedSupNorm (![1, 1] : Fin 2 → ℝ)
      (fun j ↦ (Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)) i
    have h1i : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
    simpa [h1i, Matrix.mulVec_diagonal] using hle
  have hpow1 : ((Nat.succ 1 : ℝ) / (Nat.succ 1 : ℝ)) = 1 := by norm_num
  rw [hpow1, Real.rpow_one, hnorm_eq]
  rcases le_total |(q 0 : ℝ)| |(q 1 : ℝ)| with h01 | h10
  · have hq1_ge : (1 : ℝ) ≤ |(q 1 : ℝ)| := by simpa [max_eq_right h01] using hmax
    have hq1_ne : q 1 ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero] at hq1_ge
      linarith
    rw [max_eq_right h01]
    exact (hcoord (q 1) (p 1) hq1_ne).trans
      (mul_le_mul_of_nonneg_left (herr 1) (abs_nonneg _))
  · have hq0_ge : (1 : ℝ) ≤ |(q 0 : ℝ)| := by simpa [max_eq_left h10] using hmax
    have hq0_ne : q 0 ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero] at hq0_ge
      linarith
    rw [max_eq_left h10]
    exact (hcoord (q 0) (p 0) hq0_ne).trans
      (mul_le_mul_of_nonneg_left (herr 0) (abs_nonneg _))

/-- For `n = m = 2` with equal weights `![1, 1]`, the diagonal matrix `diag(√2, √2)` is not
weighted singular. -/
theorem not_isWeightedSingular_sqrt_two_diag_finTwo :
    ¬IsWeightedSingular (![1, 1] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)
      (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) := by
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  exact isWeightedBadlyApproximable_sqrt_two_diag_finTwo.not_isWeightedSingular
    (by decide) (by decide) h11 h11

end Papers.arxiv_2307_13210
