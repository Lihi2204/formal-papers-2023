module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
public import Papers.arxiv_2310_00995.Preliminaries
public import Papers.arxiv_2310_00995.VarElim
public import Papers.arxiv_2310_00995.Algorithm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness, Satisfiability Completeness, and Theorem 6 (Algorithm 1a)

Formalizes the soundness and satisfiability completeness of **Algorithms 1a and 1b** together with
**Theorem 6** (`thm:global-conflict`, `main.tex:617-620`) of
*FMplex: A Novel Method for Solving Linear Real Arithmetic Problems* (`arXiv:2310.00995`), as well
as the Farkas-multiplier lifting machinery reused in `Termination.lean` for Theorem 10.

## Main definitions

- `liftCoeff`, `liftCoeffUnbounded`: lifting nonnegative Farkas multipliers across bounded and
  unbounded FMplex projection matrices.

## Main results

- `fmplex1a_sat_sound`, `fmplex1a_unsat_sound`, `fmplex1b_sat_sound`, `fmplex1b_unsat_sound`:
  soundness of returned rational witnesses and MUS conflict cores for Algorithms 1a and 1b.
- `fmplex1a_sat_iff`, `fmplex1b_sat_iff`: satisfiability completeness for Algorithms 1a and 1b.
- `fmplex1a_global_conflict_iff_unsat`: **Theorem 6** (`thm:global-conflict`, `main.tex:617-620`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-! ### `BranchSelection` Elimination Helpers -/

/-- When `sel.side = none`, variable `sel.var` is unbounded on at least one side. -/
theorem branchSelection_unbounded_of_none {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {rem : Finset (Fin n)} {I_cur : Finset (Fin m)} (sel : BranchSelection A rem I_cur)
    (h : sel.side = none) :
    ¬ ((lowerBounds A sel.var).Nonempty ∧ (upperBounds A sel.var).Nonempty) := by
  rcases sel with ⟨var, _, side, side_valid, _, _, _⟩
  subst h
  exact side_valid

/-- When `sel.side = some b`, variable `sel.var` has both lower and upper bounds. -/
theorem branchSelection_bounded_of_some {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {rem : Finset (Fin n)} {I_cur : Finset (Fin m)} (sel : BranchSelection A rem I_cur)
    {b : Bool} (h : sel.side = some b) :
    (lowerBounds A sel.var).Nonempty ∧ (upperBounds A sel.var).Nonempty := by
  rcases sel with ⟨var, _, side, side_valid, _, _, _⟩
  subst h
  exact side_valid

/-- Membership characterization of `sel.order` when `sel.side = some false` (lower bounds). -/
theorem branchSelection_mem_order_false {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {rem : Finset (Fin n)} {I_cur : Finset (Fin m)} (sel : BranchSelection A rem I_cur)
    (h : sel.side = some false) (i : Fin m) :
    i ∈ sel.order ↔ i ∈ lowerBounds A sel.var \ I_cur := by
  rcases sel with ⟨var, _, side, _, order, _, order_mem⟩
  subst h
  exact order_mem i

/-- Membership characterization of `sel.order` when `sel.side = some true` (upper bounds). -/
theorem branchSelection_mem_order_true {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {rem : Finset (Fin n)} {I_cur : Finset (Fin m)} (sel : BranchSelection A rem I_cur)
    (h : sel.side = some true) (i : Fin m) :
    i ∈ sel.order ↔ i ∈ upperBounds A sel.var \ I_cur := by
  rcases sel with ⟨var, _, side, _, order, _, order_mem⟩
  subst h
  exact order_mem i

/-! ### Projection Row Decomposition and Farkas Multiplier Lifting -/

/-- Each row `k` of `projMatrix A j i` is a combination `α • e_i + β • e_r` with `β > 0`. -/
theorem projMatrix_row_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (i : Fin m) (k : Fin (m - 1)) :
    ∃ α β : ℚ, 0 < β ∧
      projMatrix A j i k = α • Pi.single i 1 + β • Pi.single (projParentRow i k) 1 := by
  rcases lt_trichotomy (A (projParentRow i k) j) 0 with hlt | heq | hgt
  · refine ⟨(A i j)⁻¹, -(A (projParentRow i k) j)⁻¹, neg_pos.mpr (inv_lt_zero.mpr hlt), ?_⟩
    rw [projMatrix_row_of_neg hlt]
    ext t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine ⟨0, 1, by norm_num, ?_⟩
    rw [projMatrix_row_of_zero heq]
    ext t
    simp
  · refine ⟨-(A i j)⁻¹, (A (projParentRow i k) j)⁻¹, inv_pos.mpr hgt, ?_⟩
    rw [projMatrix_row_of_pos hgt]

/-- Row `k` of `projMatrix A j i * M` as `α • M i + β • M r` with `β > 0`. -/
theorem projMatrix_mul_row_decomp {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (i : Fin m) (M : Matrix (Fin m) (Fin p) ℚ) (k : Fin (m - 1)) :
    ∃ α β : ℚ, 0 < β ∧
      (projMatrix A j i * M) k = α • M i + β • M (projParentRow i k) := by
  obtain ⟨α, β, hβ, hrow⟩ := projMatrix_row_decomp A j i k
  refine ⟨α, β, hβ, ?_⟩
  funext t
  change projMatrix A j i k ⬝ᵥ (fun s => M s t) = _
  rw [hrow, add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul, smul_eq_mul, smul_eq_mul]
  rfl

/-- When `A (projParentRow i k) j = 0`, row `k` of `projMatrix A j i * M` equals row
`projParentRow i k` of `M`. -/
theorem projMatrix_mul_row_of_zero {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (i : Fin m) (M : Matrix (Fin m) (Fin p) ℚ) {k : Fin (m - 1)}
    (hzero : A (projParentRow i k) j = 0) :
    (projMatrix A j i * M) k = M (projParentRow i k) := by
  funext t
  change projMatrix A j i k ⬝ᵥ (fun s => M s t) = _
  rw [projMatrix_row_of_zero hzero, single_dotProduct, one_mul]

/-- Row `k` of `projMatrixUnbounded A j * M` equals row `unboundedParentRow A j k` of `M`. -/
theorem projMatrixUnbounded_mul_row {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (M : Matrix (Fin m) (Fin p) ℚ) (k : Fin (noBounds A j).card) :
    (projMatrixUnbounded A j * M) k = M (unboundedParentRow A j k) := by
  funext t
  change projMatrixUnbounded A j k ⬝ᵥ (fun s => M s t) = _
  rw [projMatrixUnbounded_row, single_dotProduct, one_mul]

/-- Lifted nonnegative multiplier vector across a bounded projection `projMatrix A j i`. -/
def liftCoeff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m)
    (c : Fin m → ℚ) (k : Fin (m - 1)) : ℚ :=
  if A (projParentRow i k) j = 0 then
    c (projParentRow i k)
  else
    c (projParentRow i k) * |A (projParentRow i k) j|

/-- `liftCoeff` preserves nonnegativity. -/
theorem liftCoeff_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {c : Fin m → ℚ} (hc : ∀ r, 0 ≤ c r) (k : Fin (m - 1)) :
    0 ≤ liftCoeff A j i c k := by
  unfold liftCoeff
  split_ifs
  · exact hc _
  · exact mul_nonneg (hc _) (abs_nonneg _)

/-- `liftCoeff` preserves strict positivity on each lifted row. -/
theorem liftCoeff_pos_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {c : Fin m → ℚ} (hc : ∀ r, 0 ≤ c r) (k : Fin (m - 1)) :
    0 < liftCoeff A j i c k ↔ 0 < c (projParentRow i k) := by
  unfold liftCoeff
  split_ifs with h0
  · rfl
  · have habs : 0 < |A (projParentRow i k) j| := abs_pos.mpr h0
    constructor
    · intro h
      rcases lt_or_eq_of_le (hc (projParentRow i k)) with hp | hz
      · exact hp
      · rw [← hz, zero_mul] at h; exact (lt_irrefl 0 h).elim
    · intro h
      exact mul_pos h habs

/-- Key identity: if `(c ᵥ* A) j = 0` and `A i j ≠ 0`, then `liftCoeff A j i c` pulls back along
`projMatrix A j i` to `c` identically. -/
theorem liftCoeff_vecMul_projMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n}
    {i : Fin m} (hi : A i j ≠ 0) {c : Fin m → ℚ} (hcol : ∑ r : Fin m, c r * A r j = 0) :
    liftCoeff A j i c ᵥ* projMatrix A j i = c := by
  funext t
  by_cases hti : t = i
  · subst hti
    simp only [vecMul, dotProduct]
    have hterm : ∀ k : Fin (m - 1),
        liftCoeff A j t c k * projMatrix A j t k t =
          -(c (projParentRow t k) * A (projParentRow t k) j) * (A t j)⁻¹ := by
      intro k
      have hne : projParentRow t k ≠ t := projParentRow_ne t k
      rcases lt_trichotomy (A (projParentRow t k) j) 0 with hlt | heq | hgt
      · have hne0 : A (projParentRow t k) j ≠ 0 := ne_of_lt hlt
        unfold liftCoeff
        rw [ite_eq_right hne0, abs_of_neg hlt, projMatrix_row_of_neg hlt]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hne.symm, mul_one, mul_zero, sub_zero]
        ring
      · unfold liftCoeff
        rw [ite_eq_left heq, projMatrix_row_of_zero heq, heq]
        simp [Pi.single_eq_of_ne hne.symm]
      · have hne0 : A (projParentRow t k) j ≠ 0 := ne_of_gt hgt
        unfold liftCoeff
        rw [ite_eq_right hne0, abs_of_pos hgt, projMatrix_row_of_pos hgt]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hne.symm, mul_one, mul_zero, add_zero]
        ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin (m - 1), c (projParentRow t k) * A (projParentRow t k) j =
        ∑ r ∈ Finset.univ.erase t, c r * A r j := by
      refine Finset.sum_bij (fun k _ => projParentRow t k)
        (fun k _ => Finset.mem_erase.mpr ⟨projParentRow_ne t k, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => projParentRow_injective t h)
        (fun r hr => ⟨projRowOfNe t r (Finset.mem_erase.mp hr).1, Finset.mem_univ _,
          projParentRow_projRowOfNe t r (Finset.mem_erase.mp hr).1⟩)
        (fun _ _ => rfl)
    rw [hsum]
    have herase : ∑ r ∈ Finset.univ.erase t, c r * A r j + c t * A t j =
        ∑ r : Fin m, c r * A r j :=
      Finset.sum_erase_add Finset.univ (fun r => c r * A r j) (Finset.mem_univ t)
    have hsub : ∑ r ∈ Finset.univ.erase t, c r * A r j = -(c t * A t j) := by linarith
    rw [hsub, neg_neg, mul_assoc, mul_inv_cancel₀ hi, mul_one]
  · simp only [vecMul, dotProduct]
    set k₀ := projRowOfNe i t hti
    rw [Finset.sum_eq_single k₀]
    · have hp : projParentRow i k₀ = t := projParentRow_projRowOfNe i t hti
      rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
      · have hne0 : A t j ≠ 0 := ne_of_lt hlt
        have hlt' : A (projParentRow i k₀) j < 0 := hp ▸ hlt
        unfold liftCoeff
        rw [hp, ite_eq_right hne0, abs_of_neg hlt, projMatrix_row_of_neg hlt']
        simp only [hp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hti,
          Pi.single_eq_same, mul_zero, mul_one, zero_sub]
        field_simp [hne0]
      · have heq' : A (projParentRow i k₀) j = 0 := hp ▸ heq
        unfold liftCoeff
        rw [hp, ite_eq_left heq, projMatrix_row_of_zero heq']
        simp [hp]
      · have hne0 : A t j ≠ 0 := ne_of_gt hgt
        have hgt' : 0 < A (projParentRow i k₀) j := hp ▸ hgt
        unfold liftCoeff
        rw [hp, ite_eq_right hne0, abs_of_pos hgt, projMatrix_row_of_pos hgt']
        simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hti,
          Pi.single_eq_same, mul_zero, mul_one, zero_add]
        field_simp [hne0]
    · intro k _ hkne
      have htr : t ≠ projParentRow i k := by
        intro heq
        apply hkne
        have := projParentRow_projRowOfNe i t hti
        exact projParentRow_injective i (heq.symm.trans this.symm)
      rw [projMatrix_eq_zero_of_ne A j i k hti htr, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Lifted nonnegative multiplier vector across an unbounded projection
`projMatrixUnbounded A j`. -/
def liftCoeffUnbounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (c : Fin m → ℚ) (k : Fin (noBounds A j).card) : ℚ :=
  c (unboundedParentRow A j k)

/-- Unfolding lemma for `liftCoeffUnbounded`. -/
@[simp]
theorem liftCoeffUnbounded_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (c : Fin m → ℚ) (k : Fin (noBounds A j).card) :
    liftCoeffUnbounded A j c k = c (unboundedParentRow A j k) := by rfl

/-- Pullback identity for `liftCoeffUnbounded` when all positively weighted rows vanish at `j`. -/
theorem liftCoeffUnbounded_vecMul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n}
    {c : Fin m → ℚ} (hc : ∀ r, 0 ≤ c r) (hzero : ∀ r, 0 < c r → A r j = 0) :
    liftCoeffUnbounded A j c ᵥ* projMatrixUnbounded A j = c := by
  funext t
  simp only [vecMul, dotProduct, projMatrixUnbounded_row]
  by_cases ht : A t j = 0
  · obtain ⟨k₀, hk₀⟩ := exists_unboundedParentRow_eq ht
    rw [Finset.sum_eq_single k₀]
    · simp [liftCoeffUnbounded_apply, hk₀]
    · intro k _ hkne
      have hne : t ≠ unboundedParentRow A j k := fun heq =>
        hkne (unboundedParentRow_injective A j (heq.symm.trans hk₀.symm))
      simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · have hct : c t = 0 := by
      rcases lt_or_eq_of_le (hc t) with hp | hz
      · exact (ht (hzero t hp)).elim
      · exact hz.symm
    rw [hct]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : t ≠ unboundedParentRow A j k := fun heq =>
      ht (heq ▸ unboundedParentRow_coeff_zero A j k)
    simp [Pi.single_eq_of_ne hne]

/-! ### Shared MUS & Conflict Helpers -/

/-- `IsTrivialSat A b` implies the zero assignment satisfies `A x ≤ b` over `ℚ`. -/
theorem satisfiesRat_zero_of_isTrivialSat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} (h : IsTrivialSat A b) :
    SatisfiesRat A b (fun _ => 0) := by
  obtain ⟨hA0, hb0⟩ := isTrivialSat_iff.mp h
  rw [satisfiesRat_iff]
  intro i
  simp [Matrix.mulVec, dotProduct, hA0 i, hb0 i]

/-- Any MUS `K` witnesses unsatisfiability of the full system `A₀ x ≤ b₀`. -/
theorem not_isSatisfiable_of_isMinimalUnsat {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {K : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ K) :
    ¬ IsSatisfiable A₀ b₀ := by
  intro hsat
  obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
  apply (isMinimalUnsat_iff.mp hK).1
  rw [isSatisfiable_iff]
  exact ⟨α, satisfiesReal_subMatrix_iff.mpr fun i _ => satisfiesReal_iff.mp hα i⟩

/-- If `c ≥ 0` satisfies `∑ r, c r * A r j = 0` and some row with `c r > 0` has nonzero
coefficient in column `j`, then there exist both a lower-bound row and an upper-bound row with
strictly positive `c`. -/
theorem exists_pos_lower_and_upper {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n}
    {c : Fin m → ℚ} (hc : ∀ r, 0 ≤ c r) (hcol : ∑ r : Fin m, c r * A r j = 0)
    {r₀ : Fin m} (hr₀ : 0 < c r₀) (hne : A r₀ j ≠ 0) :
    (∃ r₁ : Fin m, 0 < c r₁ ∧ A r₁ j < 0) ∧ (∃ r₂ : Fin m, 0 < c r₂ ∧ 0 < A r₂ j) := by
  constructor
  · by_contra hno
    push Not at hno
    have hterm_nonneg : ∀ r : Fin m, 0 ≤ c r * A r j := by
      intro r
      rcases lt_or_eq_of_le (hc r) with hp | hz
      · exact mul_nonneg hp.le (hno r hp)
      · rw [← hz, zero_mul]
    have hgt : 0 < c r₀ * A r₀ j :=
      mul_pos hr₀ (lt_of_le_of_ne (hno r₀ hr₀) hne.symm)
    have hsum_pos : 0 < ∑ r : Fin m, c r * A r j :=
      Finset.sum_pos' (fun r _ => hterm_nonneg r) ⟨r₀, Finset.mem_univ r₀, hgt⟩
    linarith
  · by_contra hno
    push Not at hno
    have hterm_nonpos : ∀ r : Fin m, c r * A r j ≤ 0 := by
      intro r
      rcases lt_or_eq_of_le (hc r) with hp | hz
      · exact mul_nonpos_of_nonneg_of_nonpos hp.le (hno r hp)
      · rw [← hz, zero_mul]
    have hlt : c r₀ * A r₀ j < 0 :=
      mul_neg_of_pos_of_neg hr₀ (lt_of_le_of_ne (hno r₀ hr₀) hne)
    have hsum_neg : ∑ r : Fin m, c r * A r j < 0 := by
      have hpos : 0 < ∑ r : Fin m, -(c r * A r j) :=
        Finset.sum_pos' (fun r _ => neg_nonneg.mpr (hterm_nonpos r))
          ⟨r₀, Finset.mem_univ r₀, neg_pos.mpr hlt⟩
      rw [Finset.sum_neg_distrib] at hpos
      linarith
    linarith

/-- In any `ValidState` with `c ᵥ* F = y`, we have `y (bmap r) = c r * F r (bmap r)`. -/
theorem validState_comb_bmap_eq {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {rem : Finset (Fin n)} (hv : ValidState A₀ b₀ A b F N bmap rem)
    {c : Fin m → ℚ} {y : Fin m₀ → ℚ} (hcy : c ᵥ* F = y) (r : Fin m) :
    y (bmap r) = c r * F r (bmap r) := by
  rw [← hcy]
  change ∑ s : Fin m, c s * F s (bmap r) = c r * F r (bmap r)
  rw [Finset.sum_eq_single r]
  · intro s _ hsr
    have hFs : F s (bmap r) = 0 := by
      by_contra hne
      rcases hv.comb_supp s (bmap r) hne with heq | hN
      · exact hsr (hv.bmap_inj heq).symm
      · exact hv.bmap_not_mem r hN
    rw [hFs, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- If `c ≥ 0`, `c ᵥ* F = y`, `F *ᵥ b₀ = b`, and `y ⬝ᵥ b₀ < 0`, then `¬ IsTrivialSat A b` and
there exists `r` with `0 < c r`. -/
theorem exists_pos_and_not_trivialSat {m₀ m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ} {b₀ : Fin m₀ → ℚ}
    {c : Fin m → ℚ} {y : Fin m₀ → ℚ} (hc : ∀ r, 0 ≤ c r) (hcy : c ᵥ* F = y)
    (hFb : F *ᵥ b₀ = b) (hyb : y ⬝ᵥ b₀ < 0) :
    ¬ IsTrivialSat A b ∧ ∃ r : Fin m, 0 < c r := by
  have hcb : c ⬝ᵥ b < 0 := by
    rw [← hFb, dotProduct_mulVec, hcy]
    exact hyb
  refine ⟨fun htriv => ?_, ?_⟩
  · have hnonneg : 0 ≤ c ⬝ᵥ b :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hc r) ((isTrivialSat_iff.mp htriv).2 r)
    linarith
  · by_contra hno
    push Not at hno
    have hc0 : c = 0 := funext fun r => le_antisymm (hno r) (hc r)
    rw [hc0, zero_dotProduct] at hcb
    exact lt_irrefl 0 hcb

/-! ### Soundness of Algorithms 1a and 1b -/

/-- Inductive soundness of `fmplex1aRec`: any `.sat α` output satisfies `A x ≤ b`, and any
`.unsat K` output is an MUS of `A₀ x ≤ b₀`. -/
theorem fmplex1aRec_sound {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {rem : Finset (Fin n)},
      rem.card = k → ValidState A₀ b₀ A b F N bmap rem →
      (∀ α, fmplex1aRec strat m A b F rem = .sat α → SatisfiesRat A b α) ∧
      (∀ K, fmplex1aRec strat m A b F rem = .unsat K → IsMinimalUnsat A₀ b₀ K) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N bmap rem hcard hv
    rw [fmplex1aRec_eq]
    by_cases htriv : IsTrivialSat A b
    · simp only [htriv, ↓reduceIte]
      refine ⟨fun α hα => ?_, fun _ hK => nomatch hK⟩
      cases hα
      exact satisfiesRat_zero_of_isTrivialSat htriv
    · simp only [htriv, ↓reduceIte]
      cases hgc : findGlobalConflict A b F with
      | some i =>
        dsimp only
        refine ⟨(fun _ hα => nomatch hα), fun K hK => ?_⟩
        cases hK
        exact globalConflict_is_minimalUnsat hv (findGlobalConflict_eq_some hgc)
      | none =>
        dsimp only
        by_cases hrem : rem.Nonempty
        · simp only [hrem, ↓reduceDIte]
          set sel := strat m A b F ∅ ∅ rem ∅ hrem
          set rem' := rem.erase sel.var
          have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
          cases hside : sel.side with
          | none =>
            dsimp only
            have hunb := branchSelection_unbounded_of_none sel hside
            have hv' := hv.step_unbounded hunb
            obtain ⟨ih_sat, ih_unsat⟩ := ih rem'.card hlt rfl hv'
            cases hres : fmplex1aRec strat (noBounds A sel.var).card
                (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                (projMatrixUnbounded A sel.var * F) rem' with
            | sat α =>
              dsimp only
              refine ⟨fun α' hα' => ?_, (fun _ hK => nomatch hK)⟩
              cases hα'
              exact update_unboundedWitnessRat_satisfies hunb (ih_sat α hres)
            | unsat K =>
              dsimp only
              refine ⟨(fun _ hα => nomatch hα), fun K' hK' => ?_⟩
              cases hK'
              exact ih_unsat K hres
            | partialUnsat =>
              dsimp only
              exact ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK)⟩
          | some _ =>
            dsimp only
            have hloop : ∀ l : List (Fin m), (∀ i ∈ l, A i sel.var ≠ 0) →
                (∀ α, fmplex1aLoop
                  (fun i => fmplex1aRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  l = .sat α → SatisfiesRat A b α) ∧
                (∀ K, fmplex1aLoop
                  (fun i => fmplex1aRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  l = .unsat K → IsMinimalUnsat A₀ b₀ K) := by
              intro l
              induction l with
              | nil =>
                intro _
                simp [fmplex1aLoop_nil]
              | cons i rest ihr =>
                intro hall
                have hi : A i sel.var ≠ 0 := hall i List.mem_cons_self
                have hv' := hv.step_bounded sel.var_mem hi
                obtain ⟨ih_sat, ih_unsat⟩ := ih rem'.card hlt rfl hv'
                rw [fmplex1aLoop_cons]
                cases hres : fmplex1aRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) rem' with
                | sat α =>
                  dsimp only
                  refine ⟨fun α' hα' => ?_, (fun _ hK => nomatch hK)⟩
                  cases hα'
                  exact update_boundValRat_satisfies hi (ih_sat α hres)
                | unsat K =>
                  dsimp only
                  refine ⟨(fun _ hα => nomatch hα), fun K' hK' => ?_⟩
                  cases hK'
                  exact ih_unsat K hres
                | partialUnsat =>
                  dsimp only
                  exact ihr fun r hr => hall r (List.mem_cons_of_mem i hr)
            exact hloop sel.order fun i hi => branchSelection_coeff_ne_zero sel hi
        · simp only [hrem, ↓reduceDIte]
          exact ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK)⟩

/-- Inductive soundness of `fmplex1bRec`. -/
theorem fmplex1bRec_sound {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {rem : Finset (Fin n)},
      rem.card = k → ValidState A₀ b₀ A b F N bmap rem →
      (∀ α, fmplex1bRec strat m A b F N I bmap rem = .sat α → SatisfiesRat A b α) ∧
      (∀ K, fmplex1bRec strat m A b F N I bmap rem = .unsat K → IsMinimalUnsat A₀ b₀ K) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N I bmap rem hcard hv
    rw [fmplex1bRec_eq]
    by_cases htriv : IsTrivialSat A b
    · simp only [htriv, ↓reduceIte]
      refine ⟨fun α hα => ?_, (fun _ hK => nomatch hK)⟩
      cases hα
      exact satisfiesRat_zero_of_isTrivialSat htriv
    · simp only [htriv, ↓reduceIte]
      cases hgc : findGlobalConflict A b F with
      | some i =>
        dsimp only
        refine ⟨(fun _ hα => nomatch hα), fun K hK => ?_⟩
        cases hK
        exact globalConflict_is_minimalUnsat hv (findGlobalConflict_eq_some hgc)
      | none =>
        dsimp only
        by_cases hrem : rem.Nonempty
        · simp only [hrem, ↓reduceDIte]
          set I_cur : Finset (Fin m) := Finset.univ.filter fun r => bmap r ∈ I
          set sel := strat m A b F N I rem I_cur hrem
          set rem' := rem.erase sel.var
          have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
          cases hside : sel.side with
          | none =>
            dsimp only
            have hunb := branchSelection_unbounded_of_none sel hside
            have hv' := hv.step_unbounded hunb
            obtain ⟨ih_sat, ih_unsat⟩ := ih rem'.card hlt rfl hv'
            cases hres : fmplex1bRec strat (noBounds A sel.var).card
                (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                (projMatrixUnbounded A sel.var * F) N I
                (fun k => bmap (unboundedParentRow A sel.var k)) rem' with
            | sat α =>
              dsimp only
              refine ⟨fun α' hα' => ?_, (fun _ hK => nomatch hK)⟩
              cases hα'
              exact update_unboundedWitnessRat_satisfies hunb (ih_sat α hres)
            | unsat K =>
              dsimp only
              refine ⟨(fun _ hα => nomatch hα), fun K' hK' => ?_⟩
              cases hK'
              exact ih_unsat K hres
            | partialUnsat =>
              dsimp only
              exact ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK)⟩
          | some _ =>
            dsimp only
            have hloop : ∀ l : List (Fin m), ∀ I_acc : Finset (Fin m₀),
                (∀ i ∈ l, A i sel.var ≠ 0) →
                (∀ α, fmplex1bLoop bmap
                  (fun i I' => fmplex1bRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I'
                    (fun k => bmap (projParentRow i k)) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  l I_acc = .sat α → SatisfiesRat A b α) ∧
                (∀ K, fmplex1bLoop bmap
                  (fun i I' => fmplex1bRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I'
                    (fun k => bmap (projParentRow i k)) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  l I_acc = .unsat K → IsMinimalUnsat A₀ b₀ K) := by
              intro l
              induction l with
              | nil =>
                intro I_acc _
                simp [fmplex1bLoop_nil]
              | cons i rest ihr =>
                intro I_acc hall
                have hi : A i sel.var ≠ 0 := hall i List.mem_cons_self
                have hv' := hv.step_bounded sel.var_mem hi
                obtain ⟨ih_sat, ih_unsat⟩ := ih rem'.card hlt rfl hv'
                rw [fmplex1bLoop_cons]
                cases hres : fmplex1bRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                    (fun k => bmap (projParentRow i k)) rem' with
                | sat α =>
                  dsimp only
                  refine ⟨fun α' hα' => ?_, (fun _ hK => nomatch hK)⟩
                  cases hα'
                  exact update_boundValRat_satisfies hi (ih_sat α hres)
                | unsat K =>
                  dsimp only
                  refine ⟨(fun _ hα => nomatch hα), fun K' hK' => ?_⟩
                  cases hK'
                  exact ih_unsat K hres
                | partialUnsat =>
                  dsimp only
                  exact ihr (insert (bmap i) I_acc) fun r hr => hall r (List.mem_cons_of_mem i hr)
            exact hloop sel.order I fun i hi => branchSelection_coeff_ne_zero sel hi
        · simp only [hrem, ↓reduceDIte]
          exact ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK)⟩

/-- Soundness of Algorithm 1a on `.sat`: every returned rational assignment satisfies
`A₀ x ≤ b₀`. -/
theorem fmplex1a_sat_sound {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {α : Fin n → ℚ}
    (h : fmplex1a strat A₀ b₀ = .sat α) :
    SatisfiesRat A₀ b₀ α := by
  rw [fmplex1a_eq] at h
  exact (fmplex1aRec_sound strat A₀ b₀ Finset.univ.card rfl (validState_root A₀ b₀)).1 α h

/-- Soundness of Algorithm 1a on `.unsat`: every returned core `K` is an MUS (and `A₀ x ≤ b₀` is
unsatisfiable). -/
theorem fmplex1a_unsat_sound {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {K : Finset (Fin m₀)}
    (h : fmplex1a strat A₀ b₀ = .unsat K) :
    IsMinimalUnsat A₀ b₀ K ∧ ¬ IsSatisfiable A₀ b₀ := by
  rw [fmplex1a_eq] at h
  have hmus := (fmplex1aRec_sound strat A₀ b₀ Finset.univ.card rfl (validState_root A₀ b₀)).2 K h
  exact ⟨hmus, not_isSatisfiable_of_isMinimalUnsat hmus⟩

/-- Soundness of Algorithm 1b on `.sat`: every returned rational assignment satisfies
`A₀ x ≤ b₀`. -/
theorem fmplex1b_sat_sound {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {α : Fin n → ℚ}
    (h : fmplex1b strat A₀ b₀ = .sat α) :
    SatisfiesRat A₀ b₀ α := by
  rw [fmplex1b_eq] at h
  exact (fmplex1bRec_sound strat A₀ b₀ Finset.univ.card rfl (validState_root A₀ b₀)).1 α h

/-- Soundness of Algorithm 1b on `.unsat`: every returned core `K` is an MUS (and `A₀ x ≤ b₀` is
unsatisfiable). -/
theorem fmplex1b_unsat_sound {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {K : Finset (Fin m₀)}
    (h : fmplex1b strat A₀ b₀ = .unsat K) :
    IsMinimalUnsat A₀ b₀ K ∧ ¬ IsSatisfiable A₀ b₀ := by
  rw [fmplex1b_eq] at h
  have hmus := (fmplex1bRec_sound strat A₀ b₀ Finset.univ.card rfl (validState_root A₀ b₀)).2 K h
  exact ⟨hmus, not_isSatisfiable_of_isMinimalUnsat hmus⟩

/-! ### Satisfiability Completeness of Algorithms 1a and 1b -/

/-- Helper: if `rem = ∅` in a `ValidState` and `A x ≤ b` is satisfiable, then `IsTrivialSat A b`. -/
private theorem isTrivialSat_of_empty_rem {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {rem : Finset (Fin n)} (hv : ValidState A₀ b₀ A b F N bmap rem)
    (hrem : ¬ rem.Nonempty) (hsat : IsSatisfiable A b) :
    IsTrivialSat A b := by
  have hA0 : ∀ i j, A i j = 0 := fun i j =>
    hv.col_zero j (fun hj => hrem ⟨j, hj⟩) i
  rw [isTrivialSat_iff]
  refine ⟨hA0, fun i => ?_⟩
  obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
  have hi := satisfiesReal_iff.mp hα i
  rw [evalMat_apply, evalRhs_apply] at hi
  have hsum : (∑ j : Fin n, (A i j : ℝ) * α j) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hA0 i j]
  rw [hsum] at hi
  exact Rat.cast_nonneg.mp hi

/-- Inductive completeness of `fmplex1aRec` on satisfiable intermediate states. -/
private theorem fmplex1aRec_sat_complete {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {rem : Finset (Fin n)},
      rem.card = k → ValidState A₀ b₀ A b F N bmap rem → IsSatisfiable A b →
      ∃ α : Fin n → ℚ, fmplex1aRec strat m A b F rem = .sat α := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N bmap rem hcard hv hsat
    have hsat₀ : IsSatisfiable A₀ b₀ := by
      obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
      obtain ⟨β, _, hβsat, _⟩ := (hv.sol_iff α).mp hα
      exact isSatisfiable_iff.mpr ⟨β, hβsat⟩
    rw [fmplex1aRec_eq]
    by_cases htriv : IsTrivialSat A b
    · exact ⟨fun _ => 0, by simp [htriv]⟩
    · simp only [htriv, ↓reduceIte]
      cases hgc : findGlobalConflict A b F with
      | some i =>
        exfalso
        exact not_isSatisfiable_of_isMinimalUnsat
          (globalConflict_is_minimalUnsat hv (findGlobalConflict_eq_some hgc)) hsat₀
      | none =>
        dsimp only
        by_cases hrem : rem.Nonempty
        · simp only [hrem, ↓reduceDIte]
          set sel := strat m A b F ∅ ∅ rem ∅ hrem
          set rem' := rem.erase sel.var
          have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
          cases hside : sel.side with
          | none =>
            dsimp only
            have hunb := branchSelection_unbounded_of_none sel hside
            have hsat' : IsSatisfiable (projMatrixUnbounded A sel.var * A)
                (projMatrixUnbounded A sel.var *ᵥ b) := by
              obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
              have hsat_u := (restrictedProjUnbounded_satisfies_iff hunb α).mpr
                ⟨α sel.var, by simpa using hα⟩
              exact isSatisfiable_iff.mpr ⟨α, hsat_u⟩
            obtain ⟨α, hα⟩ := ih rem'.card hlt rfl (hv.step_unbounded hunb) hsat'
            exact ⟨Function.update α sel.var (unboundedWitnessRat A b sel.var α), by rw [hα]⟩
          | some sideb =>
            dsimp only
            have hLU := branchSelection_bounded_of_some sel hside
            have hex_child : ∃ i ∈ sel.order,
                IsSatisfiable (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b) := by
              obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
              have hex_r : ∃ r : ℝ, SatisfiesReal A b (Function.update α sel.var r) :=
                ⟨α sel.var, by simpa using hα⟩
              cases sideb with
              | false =>
                obtain ⟨i, hi, hproj⟩ := (exists_update_satisfies_iff_lower hLU.1 α).mp hex_r
                have hi_ord : i ∈ sel.order := (branchSelection_mem_order_false sel hside i).mpr
                  (Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_empty _⟩)
                exact ⟨i, hi_ord, isSatisfiable_iff.mpr ⟨α, hproj⟩⟩
              | true =>
                obtain ⟨i, hi, hproj⟩ := (exists_update_satisfies_iff_upper hLU.2 α).mp hex_r
                have hi_ord : i ∈ sel.order := (branchSelection_mem_order_true sel hside i).mpr
                  (Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_empty _⟩)
                exact ⟨i, hi_ord, isSatisfiable_iff.mpr ⟨α, hproj⟩⟩
            have hloop : ∀ l : List (Fin m), (∀ i ∈ l, A i sel.var ≠ 0) →
                (∃ i ∈ l, IsSatisfiable (projMatrix A sel.var i * A)
                  (projMatrix A sel.var i *ᵥ b)) →
                ∃ α : Fin n → ℚ, fmplex1aLoop
                  (fun i => fmplex1aRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  l = .sat α := by
              intro l
              induction l with
              | nil => rintro _ ⟨i, hi, _⟩; exact (List.not_mem_nil hi).elim
              | cons i rest ihr =>
                intro hall hex
                have hi : A i sel.var ≠ 0 := hall i List.mem_cons_self
                have hv' := hv.step_bounded sel.var_mem hi
                rw [fmplex1aLoop_cons]
                cases hres : fmplex1aRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) rem' with
                | sat α =>
                  exact ⟨Function.update α sel.var (boundValRat A b sel.var i α), rfl⟩
                | unsat K =>
                  exfalso
                  have hmus := (fmplex1aRec_sound strat A₀ b₀ rem'.card rfl hv').2 K hres
                  exact not_isSatisfiable_of_isMinimalUnsat hmus hsat₀
                | partialUnsat =>
                  obtain ⟨r, hr_mem, hr_sat⟩ := hex
                  rcases List.mem_cons.mp hr_mem with rfl | hr_rest
                  · obtain ⟨α, hα⟩ := ih rem'.card hlt rfl hv' hr_sat
                    rw [hα] at hres
                    cases hres
                  · exact ihr (fun t ht => hall t (List.mem_cons_of_mem i ht))
                      ⟨r, hr_rest, hr_sat⟩
            exact hloop sel.order (fun i hi => branchSelection_coeff_ne_zero sel hi) hex_child
        · exfalso
          exact htriv (isTrivialSat_of_empty_rem hv hrem hsat)

/-- Inductive completeness of `fmplex1bRec` on satisfiable intermediate states whose ignored set
`I` contains only constraints that make `(A₀ x ≤ b₀) ∧ (A₀[N ∪ {t}] x = b₀[N ∪ {t}])`
unsatisfiable. -/
private theorem fmplex1bRec_sat_complete {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {rem : Finset (Fin n)},
      rem.card = k → ValidState A₀ b₀ A b F N bmap rem → IsSatisfiable A b →
      (∀ t ∈ I, ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
        SatisfiesEqReal A₀ b₀ (insert t N) β) →
      ∃ α : Fin n → ℚ, fmplex1bRec strat m A b F N I bmap rem = .sat α := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N I bmap rem hcard hv hsat hI
    have hsat₀ : IsSatisfiable A₀ b₀ := by
      obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
      obtain ⟨β, _, hβsat, _⟩ := (hv.sol_iff α).mp hα
      exact isSatisfiable_iff.mpr ⟨β, hβsat⟩
    rw [fmplex1bRec_eq]
    by_cases htriv : IsTrivialSat A b
    · exact ⟨fun _ => 0, by simp [htriv]⟩
    · simp only [htriv, ↓reduceIte]
      cases hgc : findGlobalConflict A b F with
      | some i =>
        exfalso
        exact not_isSatisfiable_of_isMinimalUnsat
          (globalConflict_is_minimalUnsat hv (findGlobalConflict_eq_some hgc)) hsat₀
      | none =>
        dsimp only
        by_cases hrem : rem.Nonempty
        · simp only [hrem, ↓reduceDIte]
          set I_cur : Finset (Fin m) := Finset.univ.filter fun r => bmap r ∈ I
          set sel := strat m A b F N I rem I_cur hrem
          set rem' := rem.erase sel.var
          have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
          cases hside : sel.side with
          | none =>
            dsimp only
            have hunb := branchSelection_unbounded_of_none sel hside
            have hsat' : IsSatisfiable (projMatrixUnbounded A sel.var * A)
                (projMatrixUnbounded A sel.var *ᵥ b) := by
              obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
              have hsat_u := (restrictedProjUnbounded_satisfies_iff hunb α).mpr
                ⟨α sel.var, by simpa using hα⟩
              exact isSatisfiable_iff.mpr ⟨α, hsat_u⟩
            obtain ⟨α, hα⟩ := ih rem'.card hlt rfl (hv.step_unbounded hunb) hsat' hI
            exact ⟨Function.update α sel.var (unboundedWitnessRat A b sel.var α), by rw [hα]⟩
          | some sideb =>
            dsimp only
            have hLU := branchSelection_bounded_of_some sel hside
            have hnot_ignored : ∀ i : Fin m, A i sel.var ≠ 0 →
                IsSatisfiable (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b) →
                i ∉ I_cur := by
              intro i hi hsat_i hmemI
              have hbi : bmap i ∈ I := (Finset.mem_filter.mp hmemI).2
              have hv' := hv.step_bounded sel.var_mem hi
              obtain ⟨α', hα'⟩ := isSatisfiable_iff.mp hsat_i
              obtain ⟨β, _, hβsat, hβeq⟩ := (hv'.sol_iff α').mp hα'
              exact hI (bmap i) hbi ⟨β, hβsat, hβeq⟩
            have hex_child : ∃ i ∈ sel.order,
                IsSatisfiable (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b) := by
              obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
              have hex_r : ∃ r : ℝ, SatisfiesReal A b (Function.update α sel.var r) :=
                ⟨α sel.var, by simpa using hα⟩
              cases sideb with
              | false =>
                obtain ⟨i, hi, hproj⟩ := (exists_update_satisfies_iff_lower hLU.1 α).mp hex_r
                have hsat_i : IsSatisfiable (projMatrix A sel.var i * A)
                    (projMatrix A sel.var i *ᵥ b) := isSatisfiable_iff.mpr ⟨α, hproj⟩
                have hne : A i sel.var ≠ 0 := ne_of_lt (mem_lowerBounds.mp hi)
                have hi_ord : i ∈ sel.order := (branchSelection_mem_order_false sel hside i).mpr
                  (Finset.mem_sdiff.mpr ⟨hi, hnot_ignored i hne hsat_i⟩)
                exact ⟨i, hi_ord, hsat_i⟩
              | true =>
                obtain ⟨i, hi, hproj⟩ := (exists_update_satisfies_iff_upper hLU.2 α).mp hex_r
                have hsat_i : IsSatisfiable (projMatrix A sel.var i * A)
                    (projMatrix A sel.var i *ᵥ b) := isSatisfiable_iff.mpr ⟨α, hproj⟩
                have hne : A i sel.var ≠ 0 := ne_of_gt (mem_upperBounds.mp hi)
                have hi_ord : i ∈ sel.order := (branchSelection_mem_order_true sel hside i).mpr
                  (Finset.mem_sdiff.mpr ⟨hi, hnot_ignored i hne hsat_i⟩)
                exact ⟨i, hi_ord, hsat_i⟩
            have hloop : ∀ l : List (Fin m), ∀ I_acc : Finset (Fin m₀),
                (∀ i ∈ l, A i sel.var ≠ 0) →
                (∀ t ∈ I_acc, ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
                  SatisfiesEqReal A₀ b₀ (insert t N) β) →
                (∃ i ∈ l, IsSatisfiable (projMatrix A sel.var i * A)
                  (projMatrix A sel.var i *ᵥ b)) →
                ∃ α : Fin n → ℚ, fmplex1bLoop bmap
                  (fun i I' => fmplex1bRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I'
                    (fun k => bmap (projParentRow i k)) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  l I_acc = .sat α := by
              intro l
              induction l with
              | nil => rintro _ _ _ ⟨i, hi, _⟩; exact (List.not_mem_nil hi).elim
              | cons i rest ihr =>
                intro I_acc hall hI_acc hex
                have hi : A i sel.var ≠ 0 := hall i List.mem_cons_self
                have hv' := hv.step_bounded sel.var_mem hi
                have hI_child : ∀ t ∈ I_acc, ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
                    SatisfiesEqReal A₀ b₀ (insert t (insert (bmap i) N)) β := by
                  intro t ht ⟨β, hβsat, hβeq⟩
                  refine hI_acc t ht ⟨β, hβsat, satisfiesEqReal_iff.mpr fun s hs => ?_⟩
                  apply satisfiesEqReal_iff.mp hβeq s
                  rcases Finset.mem_insert.mp hs with rfl | hsN
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsN)
                rw [fmplex1bLoop_cons]
                cases hres : fmplex1bRec strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                    (fun k => bmap (projParentRow i k)) rem' with
                | sat α =>
                  exact ⟨Function.update α sel.var (boundValRat A b sel.var i α), rfl⟩
                | unsat K =>
                  exfalso
                  have hmus := (fmplex1bRec_sound strat A₀ b₀ rem'.card rfl hv').2 K hres
                  exact not_isSatisfiable_of_isMinimalUnsat hmus hsat₀
                | partialUnsat =>
                  have hunsat_i : ¬ IsSatisfiable (projMatrix A sel.var i * A)
                      (projMatrix A sel.var i *ᵥ b) := by
                    intro hsat_i
                    obtain ⟨α, hα⟩ := ih rem'.card hlt rfl hv' hsat_i hI_child
                    rw [hα] at hres
                    cases hres
                  have hI_next : ∀ t ∈ insert (bmap i) I_acc,
                      ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
                        SatisfiesEqReal A₀ b₀ (insert t N) β := by
                    intro t ht
                    rcases Finset.mem_insert.mp ht with rfl | htacc
                    · rintro ⟨β, hβsat, hβeq⟩
                      apply hunsat_i
                      rw [isSatisfiable_iff]
                      exact ⟨β, (hv'.sol_iff β).mpr ⟨β, fun _ _ => rfl, hβsat, hβeq⟩⟩
                    · exact hI_acc t htacc
                  obtain ⟨r, hr_mem, hr_sat⟩ := hex
                  rcases List.mem_cons.mp hr_mem with rfl | hr_rest
                  · exact (hunsat_i hr_sat).elim
                  · exact ihr (insert (bmap i) I_acc)
                      (fun t ht => hall t (List.mem_cons_of_mem i ht)) hI_next
                      ⟨r, hr_rest, hr_sat⟩
            exact hloop sel.order I (fun i hi => branchSelection_coeff_ne_zero sel hi) hI hex_child
        · exfalso
          exact htriv (isTrivialSat_of_empty_rem hv hrem hsat)

/-- Full satisfiability characterization of **Algorithm 1a**: `A₀ x ≤ b₀` is satisfiable iff
`fmplex1a strat A₀ b₀` returns `.sat α` (with a valid rational solution). -/
theorem fmplex1a_sat_iff {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    IsSatisfiable A₀ b₀ ↔ ∃ α : Fin n → ℚ, fmplex1a strat A₀ b₀ = .sat α := by
  constructor
  · intro hsat
    rw [fmplex1a_eq]
    exact fmplex1aRec_sat_complete strat A₀ b₀ Finset.univ.card rfl (validState_root A₀ b₀) hsat
  · rintro ⟨α, hα⟩
    exact isSatisfiable_iff.mpr
      ⟨fun k => (α k : ℝ), satisfiesReal_of_satisfiesRat (fmplex1a_sat_sound strat hα)⟩

/-- Full satisfiability characterization of **Algorithm 1b**: `A₀ x ≤ b₀` is satisfiable iff
`fmplex1b strat A₀ b₀` returns `.sat α` (with a valid rational solution). -/
theorem fmplex1b_sat_iff {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    IsSatisfiable A₀ b₀ ↔ ∃ α : Fin n → ℚ, fmplex1b strat A₀ b₀ = .sat α := by
  constructor
  · intro hsat
    rw [fmplex1b_eq]
    exact fmplex1bRec_sat_complete strat A₀ b₀ Finset.univ.card rfl (validState_root A₀ b₀) hsat
      (fun _ ht => (Finset.notMem_empty _ ht).elim)
  · rintro ⟨α, hα⟩
    exact isSatisfiable_iff.mpr
      ⟨fun k => (α k : ℝ), satisfiesReal_of_satisfiesRat (fmplex1b_sat_sound strat hα)⟩

/-! ### Theorem 6: Global-Conflict Termination of Algorithm 1a (`main.tex:617-620`) -/

/-- Inductive invariant proving **Theorem 6** (`fmplex1a` terminates with a global conflict
whenever `A₀ x ≤ b₀` has an MUS `K̂`). -/
private theorem fmplex1aRec_unsat_complete {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {Khat : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ Khat)
    {y : Fin m₀ → ℚ} (hy_nonneg : ∀ t, 0 ≤ y t) (hy_pos : ∀ t, 0 < y t ↔ t ∈ Khat)
    (hyA : y ᵥ* A₀ = 0) (hyb : y ⬝ᵥ b₀ < 0) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {rem : Finset (Fin n)} {c : Fin m → ℚ},
      rem.card = k → ValidState A₀ b₀ A b F N bmap rem →
      (∀ r, 0 ≤ c r) → c ᵥ* F = y →
      (∀ r, 0 < c r → ∀ t, F r t ≠ 0 → t ∈ Khat) →
      ∃ K : Finset (Fin m₀), fmplex1aRec strat m A b F rem = .unsat K := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N bmap rem c hcard hv hc hcy hsupp
    obtain ⟨hnot_triv, r_ex, hr_ex⟩ := exists_pos_and_not_trivialSat A hc hcy hv.mul_rhs hyb
    rw [fmplex1aRec_eq]
    simp only [hnot_triv, ↓reduceIte]
    cases hgc : findGlobalConflict A b F with
    | some i => exact ⟨rowSupport (F i), rfl⟩
    | none =>
      dsimp only
      have hrow_nonzero : ∀ r : Fin m, 0 < c r → ∃ j : Fin n, A r j ≠ 0 := by
        intro r hr
        by_contra hall0
        push Not at hall0
        have hFrA : F r ᵥ* A₀ = 0 := by
          funext j
          have : (F * A₀) r j = (F r ᵥ* A₀) j := rfl
          rw [← this, hv.mul_mat, hall0 j]
          rfl
        have hpos_neg := minimalUnsat_pos_and_neg_rhs hK hy_nonneg hy_pos hyA hyb
          (hsupp r hr) hFrA (hv.comb_bmap_pos r)
        have hbr : b r < 0 := by
          have : F r ⬝ᵥ b₀ = (F *ᵥ b₀) r := rfl
          rw [← hv.mul_rhs, ← this]
          exact hpos_neg.2
        have hg : IsGlobalConflict A b F r :=
          isGlobalConflict_iff.mpr ⟨isConflict_iff.mpr ⟨hall0, hbr⟩, hpos_neg.1⟩
        exact findGlobalConflict_eq_none hgc r hg
      have hrem : rem.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hrow_nonzero r_ex hr_ex
        refine ⟨j₀, ?_⟩
        by_contra hnot
        exact hj₀ (hv.col_zero j₀ hnot r_ex)
      simp only [hrem, ↓reduceDIte]
      set sel := strat m A b F ∅ ∅ rem ∅ hrem
      set j := sel.var
      set rem' := rem.erase j
      have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
      have hcol : ∑ r : Fin m, c r * A r j = 0 := by
        have hvec : c ᵥ* A = 0 := by
          rw [← hv.mul_mat, ← Matrix.vecMul_vecMul, hcy, hyA]
        exact congr_fun hvec j
      by_cases hall_zero : ∀ r : Fin m, 0 < c r → A r j = 0
      · cases hside : sel.side with
        | none =>
          dsimp only
          have hunb := branchSelection_unbounded_of_none sel hside
          have hv' := hv.step_unbounded hunb
          let c' := liftCoeffUnbounded A j c
          have hc' : ∀ r', 0 ≤ c' r' := fun r' => hc _
          have hcy' : c' ᵥ* (projMatrixUnbounded A j * F) = y := by
            rw [← Matrix.vecMul_vecMul, liftCoeffUnbounded_vecMul hc hall_zero, hcy]
          have hsupp' :
              ∀ r', 0 < c' r' → ∀ t, (projMatrixUnbounded A j * F) r' t ≠ 0 → t ∈ Khat := by
            intro r' hr' t ht
            rw [projMatrixUnbounded_mul_row] at ht
            exact hsupp (unboundedParentRow A j r') hr' t ht
          obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hsupp'
          exact ⟨K, by rw [hK']⟩
        | some sideb =>
          dsimp only
          have hLU := branchSelection_bounded_of_some sel hside
          have hne_ord : sel.order ≠ [] := by
            cases sideb with
            | false =>
              obtain ⟨i₀, hi₀⟩ := hLU.1
              have hmem : i₀ ∈ sel.order := (branchSelection_mem_order_false sel hside i₀).mpr
                (Finset.mem_sdiff.mpr ⟨hi₀, Finset.notMem_empty _⟩)
              exact List.ne_nil_of_mem hmem
            | true =>
              obtain ⟨i₀, hi₀⟩ := hLU.2
              have hmem : i₀ ∈ sel.order := (branchSelection_mem_order_true sel hside i₀).mpr
                (Finset.mem_sdiff.mpr ⟨hi₀, Finset.notMem_empty _⟩)
              exact List.ne_nil_of_mem hmem
          rcases List.exists_cons_of_ne_nil hne_ord with ⟨i, rest, hord⟩
          have hi : A i j ≠ 0 := branchSelection_coeff_ne_zero sel (hord ▸ List.mem_cons_self)
          have hv' := hv.step_bounded sel.var_mem hi
          let c' := liftCoeff A j i c
          have hc' : ∀ r', 0 ≤ c' r' := liftCoeff_nonneg hc
          have hcy' : c' ᵥ* (projMatrix A j i * F) = y := by
            rw [← Matrix.vecMul_vecMul, liftCoeff_vecMul_projMatrix hi hcol, hcy]
          have hsupp' : ∀ r', 0 < c' r' → ∀ t, (projMatrix A j i * F) r' t ≠ 0 → t ∈ Khat := by
            intro r' hr' t ht
            have hr_pos : 0 < c (projParentRow i r') := (liftCoeff_pos_iff hc r').mp hr'
            have hr_zero : A (projParentRow i r') j = 0 := hall_zero _ hr_pos
            have hrow := projMatrix_mul_row_of_zero A j i F hr_zero
            rw [congr_fun hrow t] at ht
            exact hsupp (projParentRow i r') hr_pos t ht
          obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hsupp'
          rw [hord, fmplex1aLoop_cons]
          exact ⟨K, by rw [hK']⟩
      · push Not at hall_zero
        obtain ⟨r₀, hr₀, hne₀⟩ := hall_zero
        obtain ⟨⟨r₁, hr₁, hlt₁⟩, ⟨r₂, hr₂, hgt₂⟩⟩ := exists_pos_lower_and_upper hc hcol hr₀ hne₀
        cases hside : sel.side with
        | none =>
          exfalso
          exact branchSelection_unbounded_of_none sel hside
            ⟨⟨r₁, mem_lowerBounds.mpr hlt₁⟩, ⟨r₂, mem_upperBounds.mpr hgt₂⟩⟩
        | some sideb =>
          dsimp only
          have hex_pos : ∃ r ∈ sel.order, 0 < c r := by
            cases sideb with
            | false =>
              refine ⟨r₁, (branchSelection_mem_order_false sel hside r₁).mpr ?_, hr₁⟩
              exact Finset.mem_sdiff.mpr ⟨mem_lowerBounds.mpr hlt₁, Finset.notMem_empty _⟩
            | true =>
              refine ⟨r₂, (branchSelection_mem_order_true sel hside r₂).mpr ?_, hr₂⟩
              exact Finset.mem_sdiff.mpr ⟨mem_upperBounds.mpr hgt₂, Finset.notMem_empty _⟩
          have hloop : ∀ l : List (Fin m), (∀ i ∈ l, A i j ≠ 0) → (∃ r ∈ l, 0 < c r) →
              ∃ K : Finset (Fin m₀), fmplex1aLoop
                (fun i => fmplex1aRec strat (m - 1)
                  (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
                  (projMatrix A j i * F) rem')
                (fun i α => Function.update α j (boundValRat A b j i α))
                l = .unsat K := by
            intro l
            induction l with
            | nil => rintro _ ⟨r, hr, _⟩; exact (List.not_mem_nil hr).elim
            | cons i rest ihr =>
              intro hall hex
              have hi : A i j ≠ 0 := hall i List.mem_cons_self
              have hv' := hv.step_bounded sel.var_mem hi
              rw [fmplex1aLoop_cons]
              by_cases hci : 0 < c i
              · let c' := liftCoeff A j i c
                have hc' : ∀ r', 0 ≤ c' r' := liftCoeff_nonneg hc
                have hcy' : c' ᵥ* (projMatrix A j i * F) = y := by
                  rw [← Matrix.vecMul_vecMul, liftCoeff_vecMul_projMatrix hi hcol, hcy]
                have hsupp' : ∀ r', 0 < c' r' → ∀ t,
                    (projMatrix A j i * F) r' t ≠ 0 → t ∈ Khat := by
                  intro r' hr' t ht
                  have hr_pos : 0 < c (projParentRow i r') := (liftCoeff_pos_iff hc r').mp hr'
                  obtain ⟨α, β, _, hrow⟩ := projMatrix_mul_row_decomp A j i F r'
                  rw [congr_fun hrow t, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
                    smul_eq_mul, smul_eq_mul] at ht
                  by_contra hnot
                  have hFi : F i t = 0 := by_contra fun hne => hnot (hsupp i hci t hne)
                  have hFr : F (projParentRow i r') t = 0 :=
                    by_contra fun hne => hnot (hsupp (projParentRow i r') hr_pos t hne)
                  exact ht (by simp [hFi, hFr])
                obtain ⟨K, hK'⟩ := ih rem'.card hlt rfl hv' hc' hcy' hsupp'
                exact ⟨K, by rw [hK']⟩
              · cases hres : fmplex1aRec strat (m - 1)
                    (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
                    (projMatrix A j i * F) rem' with
                | unsat K => exact ⟨K, rfl⟩
                | sat α =>
                  exfalso
                  have hsat' := (fmplex1aRec_sound strat A₀ b₀ rem'.card rfl hv').1 α hres
                  obtain ⟨β, _, hβsat, _⟩ :=
                    (hv'.sol_iff _).mp (satisfiesReal_of_satisfiesRat hsat')
                  exact not_isSatisfiable_of_isMinimalUnsat hK (isSatisfiable_iff.mpr ⟨β, hβsat⟩)
                | partialUnsat =>
                  obtain ⟨r, hr_mem, hr_pos⟩ := hex
                  rcases List.mem_cons.mp hr_mem with rfl | hr_rest
                  · exact (hci hr_pos).elim
                  · exact ihr (fun t ht => hall t (List.mem_cons_of_mem i ht))
                      ⟨r, hr_rest, hr_pos⟩
          exact hloop sel.order (fun i hi => branchSelection_coeff_ne_zero sel hi) hex_pos

/-- **Theorem 6** (`thm:global-conflict`, `main.tex:617-620`):
`A₀ x ≤ b₀` is unsatisfiable if and only if the call `FMplex(A₀ x ≤ b₀)` to **Algorithm 1a**
terminates with a global conflict (yielding an MUS `K`). Holds for every valid branching
strategy `strat`. -/
theorem fmplex1a_global_conflict_iff_unsat {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ¬ IsSatisfiable A₀ b₀ ↔ ∃ K : Finset (Fin m₀), fmplex1a strat A₀ b₀ = .unsat K := by
  constructor
  · intro hunsat
    rw [fmplex1a_eq]
    obtain ⟨Khat, hK⟩ := exists_minimalUnsat hunsat
    obtain ⟨y, hy_nonneg, hy_pos, hyA, hyb⟩ := minimalUnsat_exists_pos_farkas hK
    refine fmplex1aRec_unsat_complete strat hK hy_nonneg hy_pos hyA hyb Finset.univ.card rfl
      (validState_root A₀ b₀) hy_nonneg (Matrix.vecMul_one y) ?_
    intro r hr t ht
    have hrt : r = t := by_contra fun hne => ht (Matrix.one_apply_ne hne)
    exact (hy_pos t).mp (hrt ▸ hr)
  · rintro ⟨K, hK⟩
    exact (fmplex1a_unsat_sound strat hK).2

end Papers.arxiv_2310_00995
