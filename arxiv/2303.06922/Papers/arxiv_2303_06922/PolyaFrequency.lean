module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyile Liang, Yaling Wang, Yi Wang,
   "Analytic aspects of generalized central trinomial coefficients", arXiv:2303.06922,
   https://arxiv.org/abs/2303.06922, DOI: https://doi.org/10.1016/j.jmaa.2023.127424. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.TotalPositivity.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Pólya Frequency Sequences and the Aissen–Schoenberg–Whitney Theorem

Self-contained formalization of upper-triangular Toeplitz matrices `seqToeplitz`, infinite and
finite Pólya frequency sequences (`IsPolyaFreq`, `IsFinitePolyaFreq`), and the
Aissen–Schoenberg–Whitney theorem (`isFinitePolyaFreq_iff_isNonposRealRooted`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2303_06922

open scoped BigOperators Nat Topology
open Filter Matrix Polynomial

/-! ### 1. Toeplitz Matrices and Pólya Frequency Sequences -/

/-- The infinite upper-triangular Toeplitz matrix `(a_{j - i})_{i, j ≥ 0}` of a real sequence `a`,
with `0` below the main diagonal. -/
def seqToeplitz (a : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then a (j - i) else 0

@[simp]
theorem seqToeplitz_apply (a : ℕ → ℝ) (i j : ℕ) :
    seqToeplitz a i j = if i ≤ j then a (j - i) else 0 := by
  rw [seqToeplitz, Matrix.of_apply]

/-- An infinite real sequence `a : ℕ → ℝ` is a Pólya frequency sequence if its Toeplitz
matrix `seqToeplitz a` is totally nonnegative (every finite minor is nonnegative). -/
def IsPolyaFreq (a : ℕ → ℝ) : Prop :=
  (seqToeplitz a).IsTotallyNonnegRect

theorem isPolyaFreq_iff (a : ℕ → ℝ) :
    IsPolyaFreq a ↔ ∀ (r : ℕ) (row col : Fin r → ℕ), StrictMono row → StrictMono col →
      0 ≤ ((seqToeplitz a).submatrix row col).det := by
  rw [IsPolyaFreq, Matrix.isTotallyNonnegRect_def]

/-- A finite real sequence `a : Fin (n + 1) → ℝ` is a Pólya frequency sequence if its
zero-extension to `ℕ → ℝ` is a Pólya frequency sequence. -/
def IsFinitePolyaFreq {n : ℕ} (a : Fin (n + 1) → ℝ) : Prop :=
  IsPolyaFreq (fun k ↦ if hk : k < n + 1 then a ⟨k, hk⟩ else 0)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def seqToeplitzFin (a : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (seqToeplitz a).submatrix Fin.val Fin.val

@[simp]
private lemma seqToeplitzFin_apply (a : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    seqToeplitzFin a N i j = if i.1 ≤ j.1 then a (j.1 - i.1) else 0 := by
  simp [seqToeplitzFin]

private lemma isPolyaFreq_iff_forall_fin (a : ℕ → ℝ) :
    IsPolyaFreq a ↔ ∀ N : ℕ, (seqToeplitzFin a N).IsTotallyNonnegRect := by
  constructor
  · intro h N
    exact h.submatrix Fin.val_strictMono Fin.val_strictMono
  · intro h
    rw [isPolyaFreq_iff]
    intro r row col hrow hcol
    rcases r with _ | r
    · simp [Matrix.det_isEmpty]
    · set N := max (row (Fin.last r)) (col (Fin.last r)) + 1
      let row' : Fin (r + 1) → Fin N := fun i ↦
        ⟨row i, Nat.lt_succ_of_le ((hrow.monotone (Fin.le_last i)).trans (le_max_left _ _))⟩
      let col' : Fin (r + 1) → Fin N := fun j ↦
        ⟨col j, Nat.lt_succ_of_le ((hcol.monotone (Fin.le_last j)).trans (le_max_right _ _))⟩
      have hsub : (seqToeplitz a).submatrix row col =
          (seqToeplitzFin a N).submatrix row' col' := by
        ext i j; rfl
      rw [hsub]
      exact (Matrix.isTotallyNonnegRect_def _).mp (h N)
        (fun i j hij ↦ hrow hij) (fun i j hij ↦ hcol hij)

private lemma seqToeplitzFin_det_eq_one {a : ℕ → ℝ} (ha0 : a 0 = 1) (N : ℕ) :
    (seqToeplitzFin a N).det = 1 := by
  have htri : (seqToeplitzFin a N).IsUpperTriangular := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    simp only [seqToeplitzFin_apply, show ¬ i.1 ≤ j.1 by omega, ↓reduceIte]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ by simp [seqToeplitzFin_apply, ha0]

private lemma seqToeplitzFin_mul_eq {a b c : ℕ → ℝ}
    (hconv : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * b (m - k) = c m) (N : ℕ) :
    seqToeplitzFin a N * seqToeplitzFin b N = seqToeplitzFin c N := by
  ext i j
  simp only [Matrix.mul_apply, seqToeplitzFin_apply]
  by_cases hij : i.1 ≤ j.1
  · simp only [hij, ↓reduceIte]
    rw [← hconv (j.1 - i.1)]
    have hsum : ∑ k : Fin N,
        (if i.1 ≤ k.1 then a (k.1 - i.1) else 0) * (if k.1 ≤ j.1 then b (j.1 - k.1) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i.1 ≤ k.1 ∧ k.1 ≤ j.1),
          a (k.1 - i.1) * b (j.1 - k.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : i.1 ≤ k.1 <;> by_cases h2 : k.1 ≤ j.1 <;> simp [h1, h2]
    rw [hsum]
    refine Finset.sum_bij (fun k _ ↦ k.1 - i.1) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun t ht ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      ext; omega
    · simp only [Finset.mem_range] at ht
      have hltN : i.1 + t < N := by have := j.2; omega
      refine ⟨⟨i.1 + t, hltN⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [show j.1 - i.1 - (k.1 - i.1) = j.1 - k.1 by omega]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : i.1 ≤ k.1
    · have h2 : ¬ k.1 ≤ j.1 := by omega
      simp [h1, h2]
    · simp [h1]

/-! ### 2. Nonpositive Real-Rooted Polynomials Are Pólya Frequency -/

private lemma isPolyaFreq_mul {p q : ℝ[X]} (hp : IsPolyaFreq p.coeff)
    (hq : IsPolyaFreq q.coeff) : IsPolyaFreq (p * q).coeff := by
  rw [isPolyaFreq_iff_forall_fin] at hp hq ⊢
  intro N
  have hmul : seqToeplitzFin (p * q).coeff N =
      seqToeplitzFin p.coeff N * seqToeplitzFin q.coeff N := by
    refine (seqToeplitzFin_mul_eq (fun m ↦ ?_) N).symm
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j)]
  rw [hmul]
  exact (hp N).mul (hq N)

private lemma isPolyaFreq_C {c : ℝ} (hc : 0 ≤ c) : IsPolyaFreq (C c).coeff := by
  rw [isPolyaFreq_iff]
  intro r row col hrow hcol
  induction r with
  | zero => simp [Matrix.det_isEmpty]
  | succ r ih =>
    have h0 : ∀ a b : Fin (r + 1),
        ((seqToeplitz (C c).coeff).submatrix row col) a b =
          if row a = col b then c else 0 := fun a b ↦ by
      simp only [Matrix.submatrix_apply, seqToeplitz_apply, Polynomial.coeff_C]
      by_cases hle : row a ≤ col b
      · simp only [hle, ↓reduceIte]
        by_cases heq : row a = col b
        · simp [heq]
        · have hne : col b - row a ≠ 0 := by omega
          simp [heq, hne]
      · have hne : row a ≠ col b := by omega
        simp [hle, hne]
    by_cases heq : row 0 = col 0
    · rw [Matrix.det_succ_column_zero]
      have hcol0 : ∀ a : Fin (r + 1), a ≠ 0 →
          ((seqToeplitz (C c).coeff).submatrix row col) a 0 = 0 := fun a ha ↦ by
        rw [h0]
        have hlt : row 0 < row a := hrow (Fin.pos_of_ne_zero ha)
        simp [show row a ≠ col 0 by omega]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ i : Fin r, (-1 : ℝ) ^ (i.succ : ℕ) *
          ((seqToeplitz (C c).coeff).submatrix row col) i.succ 0 *
          (((seqToeplitz (C c).coeff).submatrix row col).submatrix i.succ.succAbove
            Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hcol0 i.succ (Fin.succ_ne_zero i)]; ring
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, h0]
      simp only [heq, ↓reduceIte]
      have htail : ((seqToeplitz (C c).coeff).submatrix row col).submatrix
          (0 : Fin (r + 1)).succAbove Fin.succ =
          (seqToeplitz (C c).coeff).submatrix (row ∘ Fin.succ) (col ∘ Fin.succ) := by
        ext a b; rfl
      rw [htail]
      exact mul_nonneg hc (ih (row ∘ Fin.succ) (col ∘ Fin.succ)
        (hrow.comp Fin.strictMono_succ) (hcol.comp Fin.strictMono_succ))
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hrow0 : ∀ b : Fin (r + 1),
            ((seqToeplitz (C c).coeff).submatrix row col) 0 b = 0 := fun b ↦ by
          rw [h0]
          have hle : col 0 ≤ col b := hcol.monotone (Fin.zero_le b)
          simp [show row 0 ≠ col b by omega]
        rw [Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (r + 1)) hrow0]
      · have hcol0 : ∀ a : Fin (r + 1),
            ((seqToeplitz (C c).coeff).submatrix row col) a 0 = 0 := fun a ↦ by
          rw [h0]
          have hle : row 0 ≤ row a := hrow.monotone (Fin.zero_le a)
          simp [show row a ≠ col 0 by omega]
        rw [Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (r + 1)) hcol0]

private lemma isPolyaFreq_X_add_C {x : ℝ} (hx : 0 ≤ x) : IsPolyaFreq (X + C x).coeff := by
  rw [isPolyaFreq_iff]
  intro r row col hrow hcol
  induction r with
  | zero => simp [Matrix.det_isEmpty]
  | succ r ih =>
    have hentry : ∀ a b : Fin (r + 1),
        ((seqToeplitz (X + C x).coeff).submatrix row col) a b =
          if row a = col b then x else if row a + 1 = col b then 1 else 0 := fun a b ↦ by
      simp only [Matrix.submatrix_apply, seqToeplitz_apply, Polynomial.coeff_add,
        Polynomial.coeff_X, Polynomial.coeff_C]
      by_cases hle : row a ≤ col b
      · simp only [hle, ↓reduceIte]
        by_cases h1 : row a = col b
        · simp [h1]
        · by_cases h2 : row a + 1 = col b
          · have hsub : col b - row a = 1 := by omega
            simp [h1, h2, hsub]
          · have hne0 : col b - row a ≠ 0 := by omega
            have hne1 : 1 ≠ col b - row a := by omega
            simp [h1, h2, hne0, hne1]
      · have h1 : row a ≠ col b := by omega
        have h2 : row a + 1 ≠ col b := by omega
        simp [hle, h1, h2]
    by_cases hgt : col 0 < row 0
    · have hcol0 : ∀ a : Fin (r + 1),
          ((seqToeplitz (X + C x).coeff).submatrix row col) a 0 = 0 := fun a ↦ by
        rw [hentry]
        have hle : row 0 ≤ row a := hrow.monotone (Fin.zero_le a)
        simp [show row a ≠ col 0 by omega, show row a + 1 ≠ col 0 by omega]
      rw [Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (r + 1)) hcol0]
    · by_cases heq : row 0 = col 0
      · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hrest : ∑ i : Fin r, (-1 : ℝ) ^ (i.succ : ℕ) *
            ((seqToeplitz (X + C x).coeff).submatrix row col) i.succ 0 *
            (((seqToeplitz (X + C x).coeff).submatrix row col).submatrix i.succ.succAbove
              Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hlt : row 0 < row i.succ := hrow (Fin.succ_pos i)
            have hz : ((seqToeplitz (X + C x).coeff).submatrix row col) i.succ 0 = 0 := by
              rw [hentry]
              simp [show row i.succ ≠ col 0 by omega, show row i.succ + 1 ≠ col 0 by omega]
            rw [hz]; ring
        rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hentry]
        simp only [heq, ↓reduceIte]
        have htail : ((seqToeplitz (X + C x).coeff).submatrix row col).submatrix
            (0 : Fin (r + 1)).succAbove Fin.succ =
            (seqToeplitz (X + C x).coeff).submatrix (row ∘ Fin.succ) (col ∘ Fin.succ) := by
          ext a b; rfl
        rw [htail]
        exact mul_nonneg hx (ih (row ∘ Fin.succ) (col ∘ Fin.succ)
          (hrow.comp Fin.strictMono_succ) (hcol.comp Fin.strictMono_succ))
      · by_cases hsucc : row 0 + 1 = col 0
        · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hrest : ∑ j : Fin r, (-1 : ℝ) ^ (j.succ : ℕ) *
              ((seqToeplitz (X + C x).coeff).submatrix row col) 0 j.succ *
              (((seqToeplitz (X + C x).coeff).submatrix row col).submatrix Fin.succ
                j.succ.succAbove).det = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hlt : col 0 < col j.succ := hcol (Fin.succ_pos j)
              have hz : ((seqToeplitz (X + C x).coeff).submatrix row col) 0 j.succ = 0 := by
                rw [hentry]
                simp [show row 0 ≠ col j.succ by omega, show row 0 + 1 ≠ col j.succ by omega]
              rw [hz]; ring
          rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hentry]
          simp only [heq, hsucc, ↓reduceIte, one_mul]
          have htail : ((seqToeplitz (X + C x).coeff).submatrix row col).submatrix Fin.succ
              (0 : Fin (r + 1)).succAbove =
              (seqToeplitz (X + C x).coeff).submatrix (row ∘ Fin.succ) (col ∘ Fin.succ) := by
            ext a b; rfl
          rw [htail]
          exact ih (row ∘ Fin.succ) (col ∘ Fin.succ)
            (hrow.comp Fin.strictMono_succ) (hcol.comp Fin.strictMono_succ)
        · have hrow0 : ∀ b : Fin (r + 1),
              ((seqToeplitz (X + C x).coeff).submatrix row col) 0 b = 0 := fun b ↦ by
            rw [hentry]
            have hle : col 0 ≤ col b := hcol.monotone (Fin.zero_le b)
            simp [show row 0 ≠ col b by omega, show row 0 + 1 ≠ col b by omega]
          rw [Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (r + 1)) hrow0]

/-- Every nonpositive real-rooted polynomial has a Pólya frequency coefficient sequence. -/
theorem isPolyaFreq_coeff_of_isNonposRealRooted {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    IsPolyaFreq p.coeff := by
  have hfac : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod :=
    hp.splits.eq_prod_roots
  rw [hfac]
  refine isPolyaFreq_mul (isPolyaFreq_C hp.leadingCoeff_pos.le) ?_
  have hprod : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) →
      IsPolyaFreq (s.map fun r ↦ X - C r).prod.coeff := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      simpa only [Multiset.map_zero, Multiset.prod_zero, ← C_1] using isPolyaFreq_C zero_le_one
    | @cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      have hr : 0 ≤ -r := neg_nonneg.mpr (hs r (Multiset.mem_cons_self r s))
      have hlin : X - C r = X + C (-r) := by simp [sub_eq_add_neg]
      rw [hlin]
      exact isPolyaFreq_mul (isPolyaFreq_X_add_C hr)
        (ih fun t ht ↦ hs t (Multiset.mem_cons_of_mem ht))
  exact hprod p.roots fun r hr ↦ hp.root_le_zero hr

/-! ### 3. Checkerboard-Signed Inverses via Jacobi's Complementary-Minor Identity -/

private lemma card_subset_compl {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) :
    (Finset.univ.image f)ᶜ.card = N - k := by
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_compl, Fintype.card_fin, hcard]

private lemma le_of_strictMono_fin {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f)
    (i : Fin k) : i.1 ≤ (f i).1 := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 : i ≤ (f ⟨i, by omega⟩).1 := ih (by omega)
    have hlt : (f ⟨i, by omega⟩).1 < (f ⟨i + 1, hi⟩).1 := hf (by change i < i + 1; omega)
    dsimp only
    omega

private lemma le_of_strictMono_card {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) :
    k ≤ N := by
  have hcard := Finset.card_le_univ (Finset.univ.image f)
  rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin] at hcard
  exact hcard

private noncomputable def splitEquiv (N k : ℕ) (hk : k ≤ N) :
    Fin (N - k) ⊕ Fin k ≃ Fin N :=
  (Equiv.sumComm (Fin (N - k)) (Fin k)).trans
    (finSumFinEquiv.trans (finCongr (by omega : k + (N - k) = N)))

private lemma splitEquiv_inr {N k : ℕ} (hk : k ≤ N) (i : Fin k) :
    (splitEquiv N k hk (Sum.inr i)).1 = i.1 := by
  simp [splitEquiv]

private lemma splitEquiv_inl {N k : ℕ} (hk : k ≤ N) (j : Fin (N - k)) :
    (splitEquiv N k hk (Sum.inl j)).1 = k + j.1 := by
  simp [splitEquiv]

private lemma subsetShuffle_bijective {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) :
    Function.Bijective
      (Sum.elim ((Finset.univ.image f)ᶜ.orderEmbOfFin (card_subset_compl hf)) f) := by
  let S : Finset (Fin N) := Finset.univ.image f
  let g : Fin (N - k) ↪o Fin N := Sᶜ.orderEmbOfFin (card_subset_compl hf)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (g.injective hxy)
    · exfalso
      have hx : g x ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem (card_subset_compl hf) x
      have hy : f y ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ y)
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      exact (Finset.mem_compl.mp hx) (hxy ▸ hy)
    · exfalso
      have hy : g y ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem (card_subset_compl hf) y
      have hx : f x ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ x)
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      exact (Finset.mem_compl.mp hy) (hxy.symm ▸ hx)
    · exact congrArg Sum.inr (hf.injective hxy)
  · intro z
    by_cases hz : z ∈ S
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨Sum.inr i, rfl⟩
    · have hzc : z ∈ Sᶜ := Finset.mem_compl.mpr hz
      have hmem : z ∈ Set.range g := by
        rw [Finset.range_orderEmbOfFin]
        exact hzc
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨Sum.inl j, rfl⟩

private noncomputable def subsetShuffleEquiv {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) :
    Fin (N - k) ⊕ Fin k ≃ Fin N :=
  Equiv.ofBijective _ (subsetShuffle_bijective hf)

private lemma subsetShuffleEquiv_inr {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f)
    (i : Fin k) : subsetShuffleEquiv hf (Sum.inr i) = f i := rfl

private lemma subsetShuffleEquiv_inl {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f)
    (j : Fin (N - k)) :
    subsetShuffleEquiv hf (Sum.inl j) =
      (Finset.univ.image f)ᶜ.orderEmbOfFin (card_subset_compl hf) j := rfl

private noncomputable def subsetShufflePerm {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) :
    Equiv.Perm (Fin N) :=
  (splitEquiv N k (le_of_strictMono_card hf)).symm.trans (subsetShuffleEquiv hf)

private lemma subsetShufflePerm_comp_inr {N k : ℕ} {f : Fin k → Fin N} (hf : StrictMono f) :
    (⇑(subsetShufflePerm hf) ∘ ⇑(splitEquiv N k (le_of_strictMono_card hf)) ∘ Sum.inr) =
      f := by
  ext i
  simp only [Function.comp_apply, subsetShufflePerm, Equiv.trans_apply, Equiv.symm_apply_apply,
    subsetShuffleEquiv_inr]

private lemma subsetShufflePerm_comp_inl_strictMono {N k : ℕ} {f : Fin k → Fin N}
    (hf : StrictMono f) :
    StrictMono (⇑(subsetShufflePerm hf) ∘
      ⇑(splitEquiv N k (le_of_strictMono_card hf)) ∘ Sum.inl) := by
  intro a b hab
  simp only [Function.comp_apply, subsetShufflePerm, Equiv.trans_apply, Equiv.symm_apply_apply,
    subsetShuffleEquiv_inl]
  exact ((Finset.univ.image f)ᶜ.orderEmbOfFin (card_subset_compl hf)).strictMono hab

private lemma card_inversions_subsetShufflePerm {N k : ℕ} {f : Fin k → Fin N}
    (hf : StrictMono f) :
    (Finset.univ.inversions (subsetShufflePerm hf)).card = ∑ i : Fin k, ((f i).1 - i.1) := by
  classical
  set hk := le_of_strictMono_card hf
  set σ := subsetShufflePerm hf
  set S : Finset (Fin N) := Finset.univ.image f
  set g : Fin (N - k) ↪o Fin N := Sᶜ.orderEmbOfFin (card_subset_compl hf)
  have hσ_lt : ∀ (x : Fin N) (hx : x.1 < k), σ x = f ⟨x.1, hx⟩ := fun x hx ↦ by
    have he : splitEquiv N k hk (Sum.inr ⟨x.1, hx⟩) = x := by
      ext; exact splitEquiv_inr hk ⟨x.1, hx⟩
    calc σ x = σ (splitEquiv N k hk (Sum.inr ⟨x.1, hx⟩)) := congrArg σ he.symm
      _ = f ⟨x.1, hx⟩ := congrFun (subsetShufflePerm_comp_inr hf) ⟨x.1, hx⟩
  have hσ_ge : ∀ (x : Fin N) (hx : k ≤ x.1), σ x = g ⟨x.1 - k, by omega⟩ :=
    fun x hx ↦ by
    have he : splitEquiv N k hk (Sum.inl ⟨x.1 - k, by omega⟩) = x := by
      ext; rw [splitEquiv_inl hk]; dsimp only; omega
    calc σ x = σ (splitEquiv N k hk (Sum.inl ⟨x.1 - k, by omega⟩)) := congrArg σ he.symm
      _ = g ⟨x.1 - k, by omega⟩ := by
        simp only [σ, subsetShufflePerm, Equiv.trans_apply, Equiv.symm_apply_apply,
          subsetShuffleEquiv_inl, g, S]
  have hinv_bounds : ∀ p : Fin N × Fin N, p ∈ Finset.univ.inversions σ →
      p.1.1 < k ∧ k ≤ p.2.1 := fun p hp ↦ by
    have hp' : p.1 < p.2 ∧ σ p.2 < σ p.1 := by simpa [Finset.mem_inversions] using hp
    have hp1 : p.1.1 < k := by
      by_contra! hge
      have hge2 : k ≤ p.2.1 := le_trans hge (le_of_lt hp'.1)
      have h1 := hσ_ge p.1 hge
      have h2 := hσ_ge p.2 hge2
      rw [h1, h2] at hp'
      have hlt : (⟨p.1.1 - k, by omega⟩ : Fin (N - k)) < ⟨p.2.1 - k, by omega⟩ := by
        change p.1.1 - k < p.2.1 - k; have : p.1.1 < p.2.1 := hp'.1; omega
      exact lt_asymm hp'.2 (g.strictMono hlt)
    have hp2 : k ≤ p.2.1 := by
      by_contra! hlt
      have h1 := hσ_lt p.1 hp1
      have h2 := hσ_lt p.2 hlt
      rw [h1, h2] at hp'
      have h12 : (⟨p.1.1, hp1⟩ : Fin k) < ⟨p.2.1, hlt⟩ := hp'.1
      exact lt_asymm hp'.2 (hf h12)
    exact ⟨hp1, hp2⟩
  have hinv_eq : (Finset.univ.inversions σ).card =
      ∑ i : Fin k, (Finset.univ.filter fun j : Fin (N - k) ↦ g j < f i).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (p : Fin N × Fin N) hp ↦
        ⟨⟨p.1.1, (hinv_bounds p hp).1⟩,
          ⟨p.2.1 - k, by have := p.2.2; have := (hinv_bounds p hp).2; omega⟩⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      have hp' : p.1 < p.2 ∧ σ p.2 < σ p.1 := by simpa [Finset.mem_inversions] using hp
      have hb := hinv_bounds p hp
      rw [← hσ_lt p.1 hb.1, ← hσ_ge p.2 hb.2]
      exact hp'.2
    · simp only [Sigma.mk.inj_iff, Fin.ext_iff, heq_eq_eq] at h
      have hb1 := hinv_bounds p₁ hp₁
      have hb2 := hinv_bounds p₂ hp₂
      ext
      · exact h.1
      · have := h.2; omega
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      refine ⟨(⟨q.1.1, by omega⟩, ⟨k + q.2.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
        have h1 := hσ_lt ⟨q.1.1, by omega⟩ q.1.2
        have h2 := hσ_ge ⟨k + q.2.1, by omega⟩ (by dsimp only; omega)
        have hq2 : (⟨k + q.2.1 - k, by omega⟩ : Fin (N - k)) = q.2 := by ext; simp
        rw [h1, h2, hq2]
        exact ⟨show q.1.1 < k + q.2.1 by omega, hq⟩
      · ext <;> simp
  rw [hinv_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbij : (Finset.univ.filter fun j : Fin (N - k) ↦ g j < f i).card =
      ((Finset.Iio (f i)) \ (S.filter (· < f i))).card := by
    refine Finset.card_bij (fun j _ ↦ g j) (fun j hj ↦ ?_)
      (fun j₁ _ j₂ _ h ↦ g.injective h) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_filter]
      refine ⟨hj, fun hmem ↦ ?_⟩
      exact (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem (card_subset_compl hf) j)) hmem.1
    · rw [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_filter] at hx
      have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr fun hxS ↦ hx.2 ⟨hxS, hx.1⟩
      have hmem : x ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hxc
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, by simpa using hx.1, rfl⟩
  rw [hbij, Finset.card_sdiff]
  have hsub : S.filter (· < f i) ⊆ Finset.Iio (f i) := fun x hx ↦ by
    rw [Finset.mem_Iio]; exact (Finset.mem_filter.mp hx).2
  rw [Finset.inter_eq_left.mpr hsub]
  have hIio : (Finset.Iio (f i)).card = (f i).1 := by
    rw [Fin.card_Iio]
  have hSlt : (S.filter (· < f i)).card = i.1 := by
    have heq : S.filter (· < f i) = (Finset.Iio i).image f := by
      ext x
      simp only [Finset.mem_filter, S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨⟨a, rfl⟩, ha⟩
        exact ⟨a, hf.lt_iff_lt.mp ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, rfl⟩, hf ha⟩
    rw [heq, Finset.card_image_of_injective _ hf.injective, Fin.card_Iio]
  rw [hIio, hSlt]

private lemma isTotallyNonnegRect_checkerboard_inv {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hAB : A * B = 1) (hA_det : A.det = 1) (hA : A.IsTotallyNonnegRect) :
    (Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1) * B i j).IsTotallyNonnegRect := by
  have hadj : A.adjugate * A = 1 := by
    rw [Matrix.adjugate_mul, hA_det, one_smul]
  have hBeq : B = A.adjugate := by
    calc B = 1 * B := (one_mul B).symm
      _ = (A.adjugate * A) * B := by rw [hadj]
      _ = A.adjugate * (A * B) := Matrix.mul_assoc _ _ _
      _ = A.adjugate := by rw [hAB, mul_one]
  have hBA : B * A = 1 := hBeq ▸ hadj
  have hB_det : B.det = 1 := by
    have hmul := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one, hA_det, one_mul] at hmul
    exact hmul
  rw [Matrix.isTotallyNonnegRect_def]
  intro k rows cols hrows hcols
  have hdiag : (Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1) * B i j) =
      Matrix.diagonal (fun i : Fin N ↦ (-1 : ℝ) ^ i.1) * B *
        Matrix.diagonal (fun j : Fin N ↦ (-1 : ℝ) ^ j.1) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, pow_add]; ring
  rw [hdiag, Matrix.det_submatrix_diagonal_mul_mul_diagonal]
  have hk : k ≤ N := le_of_strictMono_card hrows
  set e := splitEquiv N k hk
  set σ := subsetShufflePerm hcols
  set τ := subsetShufflePerm hrows
  have hJac := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    B A hBA hB_det e σ τ
  have hrows_eq : (⇑τ ∘ ⇑e ∘ Sum.inr) = rows := subsetShufflePerm_comp_inr hrows
  have hcols_eq : (⇑σ ∘ ⇑e ∘ Sum.inr) = cols := subsetShufflePerm_comp_inr hcols
  rw [hrows_eq, hcols_eq] at hJac
  rw [hJac]
  have hsignσ :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) = (-1 : ℝ) ^ (∑ j : Fin k, ((cols j).1 - j.1)) := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, card_inversions_subsetShufflePerm hcols]
    simp
  have hsignτ :
      ((Equiv.Perm.sign τ : ℤ) : ℝ) = (-1 : ℝ) ^ (∑ i : Fin k, ((rows i).1 - i.1)) := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, card_inversions_subsetShufflePerm hrows]
    simp
  rw [hsignσ, hsignτ]
  have hprod_r :
      (∏ a : Fin k, (-1 : ℝ) ^ (rows a).1) = (-1 : ℝ) ^ (∑ a : Fin k, (rows a).1) := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hprod_c :
      (∏ b : Fin k, (-1 : ℝ) ^ (cols b).1) = (-1 : ℝ) ^ (∑ b : Fin k, (cols b).1) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod_r, hprod_c]
  have hcancel : (-1 : ℝ) ^ (∑ a : Fin k, (rows a).1) *
      ((-1 : ℝ) ^ (∑ b : Fin k, ((cols b).1 - b.1)) *
        (-1 : ℝ) ^ (∑ a : Fin k, ((rows a).1 - a.1)) *
        (A.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det) *
      (-1 : ℝ) ^ (∑ b : Fin k, (cols b).1) =
      (A.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
    have hsum_r : ∑ a : Fin k, (rows a).1 =
        (∑ a : Fin k, ((rows a).1 - a.1)) + ∑ a : Fin k, a.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hle := le_of_strictMono_fin hrows a
      omega
    have hsum_c : ∑ b : Fin k, (cols b).1 =
        (∑ b : Fin k, ((cols b).1 - b.1)) + ∑ b : Fin k, b.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hle := le_of_strictMono_fin hcols b
      omega
    have heven : (-1 : ℝ) ^ (∑ a : Fin k, (rows a).1) *
        (-1 : ℝ) ^ (∑ b : Fin k, ((cols b).1 - b.1)) *
        (-1 : ℝ) ^ (∑ a : Fin k, ((rows a).1 - a.1)) *
        (-1 : ℝ) ^ (∑ b : Fin k, (cols b).1) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add, hsum_r, hsum_c]
      have h2 : ∑ a : Fin k, ((rows a).1 - a.1) + ∑ a : Fin k, a.1 +
          ∑ b : Fin k, ((cols b).1 - b.1) + ∑ a : Fin k, ((rows a).1 - a.1) +
          (∑ b : Fin k, ((cols b).1 - b.1) + ∑ b : Fin k, b.1) =
          2 * (∑ a : Fin k, ((rows a).1 - a.1) + ∑ b : Fin k, ((cols b).1 - b.1) +
            ∑ a : Fin k, a.1) := by ring
      rw [h2, pow_mul, neg_one_sq, one_pow]
    linear_combination
      (A.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det * heven
  rw [hcancel]
  exact (Matrix.isTotallyNonnegRect_def A).mp hA
    (subsetShufflePerm_comp_inl_strictMono hcols)
    (subsetShufflePerm_comp_inl_strictMono hrows)

/-! ### 4. Inverse Power Series, Ratio Limit, and Fekete Reduction -/

private noncomputable def invSeq (P : ℝ[X]) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * P.coeff (k + 1) * invSeq P (m - k)

private lemma invSeq_zero (P : ℝ[X]) : invSeq P 0 = 1 := by
  simp [invSeq]

private lemma invSeq_conv {P : ℝ[X]} (hP0 : P.coeff 0 = 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * P.coeff k * invSeq P (m - k) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [invSeq_zero, hP0]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, hP0, Nat.sub_zero]
    rw [invSeq]
    have hneg : ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (k + 1) * P.coeff (k + 1) * invSeq P (m + 1 - (k + 1)) =
        -(∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * P.coeff (k + 1) * invSeq P (m - k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ, pow_succ]
      ring
    rw [hneg, neg_add_cancel]

private lemma invSeq_isPolyaFreq {P : ℝ[X]} (hP0 : P.coeff 0 = 1) (hPF : IsPolyaFreq P.coeff) :
    IsPolyaFreq (invSeq P) := by
  rw [isPolyaFreq_iff_forall_fin] at hPF ⊢
  intro N
  let b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * invSeq P k
  have hmul : seqToeplitzFin P.coeff N * seqToeplitzFin b N = 1 := by
    have hconv : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), P.coeff k * b (m - k) =
        if m = 0 then 1 else 0 := fun m ↦ by
      have hrew : ∑ k ∈ Finset.range (m + 1), P.coeff k * b (m - k) =
          (-1 : ℝ) ^ m *
            ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * P.coeff k * invSeq P (m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [b]
        have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k) := by
          rw [← pow_add, show m + k = (m - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq,
            one_pow, mul_one]
        linear_combination P.coeff k * invSeq P (m - k) * hpow.symm
      rw [hrew, invSeq_conv hP0]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [seqToeplitzFin_mul_eq hconv N]
    ext i j
    simp only [seqToeplitzFin_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases hle : i.1 ≤ j.1
      · have hne : j.1 - i.1 ≠ 0 := by intro h; exact hij (Fin.ext (by omega))
        simp [hle, hne]
      · simp [hle]
  have hcheck : seqToeplitzFin (invSeq P) N =
      Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1) * seqToeplitzFin b N i j := by
    ext i j
    simp only [seqToeplitzFin_apply, Matrix.of_apply, b]
    by_cases hij : i.1 ≤ j.1
    · simp only [hij, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (i.1 + j.1) * (-1 : ℝ) ^ (j.1 - i.1) = 1 := by
        rw [← pow_add, show i.1 + j.1 + (j.1 - i.1) = 2 * j.1 by omega, pow_mul, neg_one_sq,
          one_pow]
      linear_combination invSeq P (j.1 - i.1) * hpow.symm
    · simp [hij]
  rw [hcheck]
  exact isTotallyNonnegRect_checkerboard_inv hmul (seqToeplitzFin_det_eq_one hP0 N) (hPF N)

private lemma coeff_nonneg_of_isPolyaFreq {a : ℕ → ℝ} (ha : IsPolyaFreq a) (k : ℕ) :
    0 ≤ a k := by
  have h1 := (isPolyaFreq_iff a).mp ha 1 (fun _ ↦ 0) (fun _ ↦ k)
    (fun i j h ↦ absurd h (by omega)) (fun i j h ↦ absurd h (by omega))
  simpa [Matrix.det_fin_one, seqToeplitz_apply] using h1

private lemma det_two_minor_of_isPolyaFreq {a : ℕ → ℝ} (ha : IsPolyaFreq a)
    {r₀ r₁ c₀ c₁ : ℕ} (hr : r₀ < r₁) (hc : c₀ < c₁) :
    0 ≤ seqToeplitz a r₀ c₀ * seqToeplitz a r₁ c₁ -
      seqToeplitz a r₀ c₁ * seqToeplitz a r₁ c₀ := by
  let row : Fin 2 → ℕ := ![r₀, r₁]
  let col : Fin 2 → ℕ := ![c₀, c₁]
  have hrow : StrictMono row := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [row]
  have hcol : StrictMono col := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [col]
  have h := (isPolyaFreq_iff a).mp ha 2 row col hrow hcol
  rw [Matrix.det_fin_two] at h
  simpa only [Matrix.submatrix_apply, row, col, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using h

private lemma invSeq_pos {P : ℝ[X]} (hP0 : P.coeff 0 = 1) (hdeg : 1 ≤ P.natDegree)
    (hPF : IsPolyaFreq P.coeff) (hinvPF : IsPolyaFreq (invSeq P)) :
    ∀ m : ℕ, 0 < invSeq P m := by
  have hnn : ∀ m, 0 ≤ invSeq P m := coeff_nonneg_of_isPolyaFreq hinvPF
  have hP_nn : ∀ k, 0 ≤ P.coeff k := coeff_nonneg_of_isPolyaFreq hPF
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hP0; linarith
  have hlead_pos : 0 < P.coeff P.natDegree :=
    leadingCoeff_pos_of_coeff_nonneg hP_ne hP_nn
  have ha1_pos : 0 < P.coeff 1 := by
    by_cases hd1 : P.natDegree = 1
    · rwa [← hd1]
    · have hd2 : 2 ≤ P.natDegree := by omega
      have h2 := det_two_minor_of_isPolyaFreq hPF
        (r₀ := 0) (r₁ := P.natDegree - 1) (c₀ := P.natDegree - 1) (c₁ := P.natDegree)
        (by omega) (by omega)
      simp only [seqToeplitz_apply, Nat.zero_le, ↓reduceIte, Nat.sub_zero, le_refl,
        Nat.sub_self, hP0, show P.natDegree - 1 ≤ P.natDegree by omega,
        show P.natDegree - (P.natDegree - 1) = 1 by omega] at h2
      have ha1_ne : P.coeff 1 ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at h2; linarith
      exact lt_of_le_of_ne (hP_nn 1) ha1_ne.symm
  intro m
  by_contra hle
  have hm0 : invSeq P m = 0 := le_antisymm (not_lt.mp hle) (hnn m)
  have hm_ge2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [invSeq_zero] at hm0; linarith
    · have h1 : invSeq P 1 = P.coeff 1 := by simp [invSeq, invSeq_zero]
      linarith
    · omega
  have htail_zero : ∀ j : ℕ, m ≤ j → invSeq P j = 0 := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hm0
    · have h2 := det_two_minor_of_isPolyaFreq hinvPF
        (r₀ := 0) (r₁ := j - m) (c₀ := j - m) (c₁ := j) (by omega) (by omega)
      simp only [seqToeplitz_apply, Nat.zero_le, ↓reduceIte, Nat.sub_zero, le_refl,
        Nat.sub_self, invSeq_zero, show j - m ≤ j by omega,
        show j - (j - m) = m by omega, hm0, mul_zero, mul_one, zero_sub, neg_nonneg] at h2
      exact le_antisymm h2 (hnn j)
  let H : ℝ[X] := ∑ j ∈ Finset.range m, C ((-1 : ℝ) ^ j * invSeq P j) * X ^ j
  have hH_coeff : ∀ j : ℕ, H.coeff j = (-1 : ℝ) ^ j * invSeq P j := fun j ↦ by
    change (lcoeff ℝ j) (∑ i ∈ Finset.range m, C ((-1 : ℝ) ^ i * invSeq P i) * X ^ i) = _
    rw [map_sum]
    simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · rw [htail_zero j (not_lt.mp hj), mul_zero]
  have hPH : P * H = 1 := by
    ext k
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * H.coeff j),
      Polynomial.coeff_one]
    have hrew : ∑ j ∈ Finset.range (k + 1), P.coeff j * H.coeff (k - j) =
        (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * P.coeff j * invSeq P (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hH_coeff]
      have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k - j) := by
        rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one]
      linear_combination P.coeff j * invSeq P (k - j) * hpow.symm
    rw [hrew, invSeq_conv hP0]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hH_ne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPH; exact zero_ne_one hPH
  have hdeg_eq := congrArg Polynomial.natDegree hPH
  rw [Polynomial.natDegree_mul hP_ne hH_ne, Polynomial.natDegree_one] at hdeg_eq
  omega

private lemma tendsto_invSeq_ratio_div {h : ℕ → ℝ} {L : ℝ} (hh : ∀ m, 0 < h m)
    (hr : Tendsto (fun m ↦ h (m + 1) / h m) atTop (𝓝 L)) (s : ℕ) :
    Tendsto (fun m ↦ h (m + s) / h m) atTop (𝓝 (L ^ s)) := by
  induction s with
  | zero =>
    simpa [pow_zero] using (tendsto_const_nhds (x := (1 : ℝ))).congr fun m ↦
      (div_self (hh m).ne').symm
  | succ s ih =>
    have hshift : Tendsto (fun m ↦ h (m + s + 1) / h (m + s)) atTop (𝓝 L) :=
      hr.comp (tendsto_add_atTop_nat s)
    have hmul := ih.mul hshift
    rw [← pow_succ] at hmul
    refine hmul.congr fun m ↦ ?_
    have hms : h (m + s) ≠ 0 := (hh (m + s)).ne'
    have hm : h m ≠ 0 := (hh m).ne'
    rw [← Nat.add_assoc]
    field_simp

private lemma exists_linear_factor_of_isPolyaFreq {P : ℝ[X]} (hP0 : P.coeff 0 = 1)
    (hdeg : 1 ≤ P.natDegree) (hPF : IsPolyaFreq P.coeff) :
    ∃ (L : ℝ) (Q : ℝ[X]), 0 < L ∧ P = (1 + C L * X) * Q ∧ Q.coeff 0 = 1 ∧
      Q.natDegree + 1 = P.natDegree ∧
      Tendsto (fun m ↦ invSeq P (m + 1) / invSeq P m) atTop (𝓝 L) := by
  have hinvPF : IsPolyaFreq (invSeq P) := invSeq_isPolyaFreq hP0 hPF
  have hpos : ∀ m, 0 < invSeq P m := invSeq_pos hP0 hdeg hPF hinvPF
  let r : ℕ → ℝ := fun m ↦ invSeq P (m + 1) / invSeq P m
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun m ↦ by
    have h2 := det_two_minor_of_isPolyaFreq hinvPF (r₀ := 0) (r₁ := 1)
      (c₀ := m + 1) (c₁ := m + 2) (by omega) (by omega)
    simp only [seqToeplitz_apply, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      show 1 ≤ m + 1 by omega, show 1 ≤ m + 2 by omega,
      show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega] at h2
    dsimp only [r]
    rw [div_le_div_iff₀ (hpos (m + 1)) (hpos m)]
    linarith
  have hr_bdd : BddBelow (Set.range r) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact div_nonneg (hpos _).le (hpos _).le⟩
  set L : ℝ := ⨅ m, r m
  have hL_tend : Tendsto r atTop (𝓝 L) := tendsto_atTop_ciInf hr_anti hr_bdd
  have hL_nn : 0 ≤ L := le_ciInf fun m ↦ div_nonneg (hpos _).le (hpos _).le
  set d := P.natDegree
  have hrec : ∀ m : ℕ,
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ k * P.coeff k * (invSeq P (m + (d - k)) / invSeq P m) = 0 := by
    intro m
    have hconv := invSeq_conv hP0 (m + d)
    simp only [show m + d ≠ 0 by omega, ↓reduceIte] at hconv
    have hsub : Finset.range (d + 1) ⊆ Finset.range (m + d + 1) := Finset.range_mono (by omega)
    have htrunc :
        ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * P.coeff k * invSeq P (m + d - k) = 0 := by
      rw [← hconv]
      refine Finset.sum_subset hsub fun k _ hk ↦ ?_
      have hgt : d < k := by simp only [Finset.mem_range] at hk; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; ring
    have hdiv := congrArg (· * (invSeq P m)⁻¹) htrunc
    rw [zero_mul, Finset.sum_mul] at hdiv
    rw [← hdiv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + d - k = m + (d - k) by omega, div_eq_mul_inv]
    ring
  have hlim_sum : Tendsto (fun m ↦ ∑ k ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ k * P.coeff k * (invSeq P (m + (d - k)) / invSeq P m))
      atTop (𝓝 (∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * P.coeff k * L ^ (d - k))) :=
    tendsto_finset_sum_real _ _ _ fun k _ ↦
      (tendsto_invSeq_ratio_div hpos hL_tend (d - k)).const_mul _
  have hsum_zero : ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * P.coeff k * L ^ (d - k) = 0 :=
    tendsto_nhds_unique (hlim_sum.congr fun m ↦ hrec m) tendsto_const_nhds
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, coeff_zero] at hP0; linarith
  have hlead_pos : 0 < P.coeff d :=
    leadingCoeff_pos_of_coeff_nonneg hP_ne (coeff_nonneg_of_isPolyaFreq hPF)
  have hL_pos : 0 < L := by
    refine lt_of_le_of_ne hL_nn fun hL0 ↦ ?_
    rw [← hL0, Finset.sum_range_succ] at hsum_zero
    have hrest : ∑ k ∈ Finset.range d, (-1 : ℝ) ^ k * P.coeff k * (0 : ℝ) ^ (d - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkd : k < d := Finset.mem_range.mp hk
        rw [zero_pow (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_self, pow_zero, mul_one] at hsum_zero
    have hne : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have : P.coeff d = 0 := (mul_eq_zero.mp hsum_zero).resolve_left hne
    linarith
  have heval : P.eval (-L⁻¹) = 0 := by
    rw [Polynomial.eval_eq_sum_range]
    have hmul : L ^ d * ∑ k ∈ Finset.range (d + 1), P.coeff k * (-L⁻¹) ^ k =
        ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * P.coeff k * L ^ (d - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
      have hLpow : L ^ d * (L ^ k)⁻¹ = L ^ (d - k) := by
        rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero k hL_pos.ne'), ← pow_add,
          Nat.sub_add_cancel hkd]
      linear_combination (-1 : ℝ) ^ k * P.coeff k * hLpow
    have hLd : L ^ d ≠ 0 := pow_ne_zero d hL_pos.ne'
    exact (mul_eq_zero.mp (hmul.trans hsum_zero)).resolve_left hLd
  have hdvd : X - C (-L⁻¹) ∣ P := Polynomial.dvd_iff_isRoot.mpr heval
  obtain ⟨Q₀, hQ₀⟩ := hdvd
  let Q : ℝ[X] := C L⁻¹ * Q₀
  have hPQ : P = (1 + C L * X) * Q := by
    have hlin : (1 + C L * X : ℝ[X]) * C L⁻¹ = X - C (-L⁻¹) := by
      rw [add_mul, mul_assoc, mul_comm X (C L⁻¹), ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hL_pos.ne', map_one, one_mul, one_mul, map_neg, sub_neg_eq_add, add_comm]
    calc P = (X - C (-L⁻¹)) * Q₀ := hQ₀
      _ = ((1 + C L * X) * C L⁻¹) * Q₀ := by rw [hlin]
      _ = (1 + C L * X) * Q := by dsimp only [Q]; ring
  have hQ0_coeff : Q.coeff 0 = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hPQ
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, add_zero, one_mul, ← Polynomial.coeff_zero_eq_eval_zero] at h0
    linarith
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, coeff_zero] at hQ0_coeff; linarith
  have hlin_deg : (1 + C L * X : ℝ[X]).natDegree = 1 := by
    have hrew : (1 + C L * X : ℝ[X]) = C L * (X + C L⁻¹) := by
      rw [mul_add, ← C_mul, mul_inv_cancel₀ hL_pos.ne', map_one, add_comm]
    rw [hrew, Polynomial.natDegree_C_mul hL_pos.ne', Polynomial.natDegree_X_add_C]
  have hlin_ne : (1 + C L * X : ℝ[X]) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hlin_deg; omega
  have hQ_deg : Q.natDegree + 1 = P.natDegree := by
    have h := congrArg Polynomial.natDegree hPQ
    rw [Polynomial.natDegree_mul hlin_ne hQ_ne, hlin_deg] at h
    omega
  exact ⟨L, Q, hL_pos, hPQ, hQ0_coeff, hQ_deg, hL_tend⟩

private lemma det_consecutive_rows_shifted_nonneg {h : ℕ → ℝ} {L : ℝ}
    (hh_PF : IsPolyaFreq h) (hh_pos : ∀ m, 0 < h m)
    (hL_tend : Tendsto (fun m ↦ h (m + 1) / h m) atTop (𝓝 L)) :
    let g : ℕ → ℝ := fun m ↦ if m = 0 then h 0 else h m - L * h (m - 1)
    ∀ (N k r₀ : ℕ) (hr : r₀ + k ≤ N) (cols : Fin k → Fin N), StrictMono cols →
      0 ≤ ((seqToeplitzFin g N).submatrix
        (fun a : Fin k ↦ ⟨r₀ + a.1, by omega⟩) cols).det := by
  intro g N k r₀ hr cols hcols
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.1 + 1 = j.1 then -L else 0
  have hU_det : U.det = 1 := by
    have htri : U.IsUpperTriangular := fun i j hij ↦ by
      simp only [U, Matrix.of_apply]
      have h1 : i ≠ j := ne_of_gt hij
      have h2 : i.1 + 1 ≠ j.1 := by have : j.1 < i.1 := hij; omega
      simp [h1, h2]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a b ↦
      if hb : b.1 < k then seqToeplitz h (r₀ + a.1) (cols ⟨b.1, hb⟩).1
      else L ^ (k - a.1)
  have hUM : (U * M).det =
      ((seqToeplitzFin g N).submatrix (fun a : Fin k ↦ ⟨r₀ + a.1, by omega⟩) cols).det := by
    have hrow_UM : ∀ (a b : Fin (k + 1)), (U * M) a b =
        if ha : a.1 < k then M a b - L * M ⟨a.1 + 1, by omega⟩ b else M a b := fun a b ↦ by
      rw [Matrix.mul_apply]
      by_cases ha : a.1 < k
      · simp only [ha, ↓reduceDIte]
        have honly : ∀ t : Fin (k + 1),
            t ≠ a → t ≠ ⟨a.1 + 1, by omega⟩ → U a t * M t b = 0 := by
          intro t hta hts
          have h1 : a ≠ t := hta.symm
          have h2 : a.1 + 1 ≠ t.1 := fun heq ↦ hts (Fin.ext heq.symm)
          simp [U, h1, h2]
        have hsum : ∑ t : Fin (k + 1), U a t * M t b =
            U a a * M a b + U a ⟨a.1 + 1, by omega⟩ * M ⟨a.1 + 1, by omega⟩ b := by
          rw [← Finset.sum_subset (s₁ := {a, ⟨a.1 + 1, by omega⟩}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
          · intro t _ ht
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
            exact honly t ht.1 ht.2
        rw [hsum]
        have hne : a ≠ ⟨a.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [U, hne]; ring
      · simp only [ha, ↓reduceDIte]
        rw [Finset.sum_eq_single a]
        · simp [U]
        · intro t _ hta
          have h1 : a ≠ t := hta.symm
          have h2 : a.1 + 1 ≠ t.1 := by omega
          simp [U, h1, h2]
        · intro h; exact absurd (Finset.mem_univ a) h
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    have hblocks : (U * M).submatrix e e =
        Matrix.fromBlocks
          ((seqToeplitzFin g N).submatrix (fun a : Fin k ↦ ⟨r₀ + a.1, by omega⟩) cols)
          0
          (Matrix.of fun (_ : Fin 1) (b : Fin k) ↦ M (Fin.last k) b.castSucc)
          1 := by
      ext u v
      rcases u with a | a <;> rcases v with b | b
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
        dsimp only [e]
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, hrow_UM]
        simp only [Fin.val_castAdd, a.2, ↓reduceDIte, M, b.2, Matrix.of_apply,
          seqToeplitzFin_apply, seqToeplitz_apply, g, Matrix.submatrix_apply]
        by_cases hle : r₀ + a.1 ≤ (cols b).1
        · simp only [hle, ↓reduceIte]
          by_cases heq : r₀ + a.1 = (cols b).1
          · have hsub : (cols b).1 - (r₀ + a.1) = 0 := by omega
            have hnot : ¬ r₀ + (a.1 + 1) ≤ (cols b).1 := by omega
            simp [hsub, hnot]
          · have hle' : r₀ + (a.1 + 1) ≤ (cols b).1 := by omega
            have hne0 : (cols b).1 - (r₀ + a.1) ≠ 0 := by omega
            have hsub' : (cols b).1 - (r₀ + (a.1 + 1)) = (cols b).1 - (r₀ + a.1) - 1 := by omega
            simp [hle', hne0, hsub']
        · have hnot' : ¬ r₀ + (a.1 + 1) ≤ (cols b).1 := by omega
          simp [hle, hnot']
      · fin_cases b
        rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        dsimp only [e]
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hrow_UM]
        simp only [Fin.val_castAdd, a.2, ↓reduceDIte, M, Matrix.of_apply, Fin.val_natAdd,
          add_zero, lt_self_iff_false, ↓reduceDIte]
        have hpow : L ^ (k - a.1) = L * L ^ (k - (a.1 + 1)) := by
          rw [← pow_succ', show k - (a.1 + 1) + 1 = k - a.1 by omega]
        linarith
      · fin_cases a
        rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        dsimp only [e]
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, hrow_UM]
        simp only [Fin.val_natAdd, add_zero, lt_self_iff_false, ↓reduceDIte]
        rfl
      · fin_cases a; fin_cases b
        rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
        dsimp only [e]
        rw [finSumFinEquiv_apply_right, hrow_UM]
        simp only [Fin.val_natAdd, add_zero, lt_self_iff_false, ↓reduceDIte, M,
          Matrix.of_apply, Nat.sub_self, pow_zero]
    have hdet := congrArg Matrix.det hblocks
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      at hdet
    exact hdet
  rw [← hUM, Matrix.det_mul, hU_det, one_mul]
  let Mseq : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun m ↦
    Matrix.of fun a b ↦
      if hb : b.1 < k then seqToeplitz h (r₀ + a.1) (cols ⟨b.1, hb⟩).1
      else h (m + (k - a.1)) / h m
  have hentry_tend : ∀ a b : Fin (k + 1),
      Tendsto (fun m ↦ Mseq m a b) atTop (𝓝 (M a b)) := by
    intro a b
    simp only [Mseq, M, Matrix.of_apply]
    split_ifs with hb
    · exact tendsto_const_nhds
    · exact tendsto_invSeq_ratio_div hh_pos hL_tend (k - a.1)
  have hdet_tend : Tendsto (fun m ↦ (Mseq m).det) atTop (𝓝 M.det) := by
    simp only [Matrix.det_apply]
    refine tendsto_finset_sum_real _ _ _ fun σ _ ↦ ?_
    exact (tendsto_finset_prod_real _ _ _ fun i _ ↦ hentry_tend (σ i) i).const_smul _
  refine ge_of_tendsto hdet_tend ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  let rowm : Fin (k + 1) → ℕ := fun a ↦ r₀ + a.1
  let colm : Fin (k + 1) → ℕ := fun b ↦
    if hb : b.1 < k then (cols ⟨b.1, hb⟩).1 else m + r₀ + k
  have hrowm : StrictMono rowm := fun a b hab ↦ by
    dsimp only [rowm]; have : a.1 < b.1 := hab; omega
  have hcolm : StrictMono colm := fun a b hab ↦ by
    dsimp only [colm]
    have hval : a.1 < b.1 := hab
    split_ifs with ha hb
    · exact hcols (show (⟨a.1, ha⟩ : Fin k) < ⟨b.1, hb⟩ from hval)
    · have : (cols ⟨a.1, ha⟩).1 < N := (cols ⟨a.1, ha⟩).2; omega
    · omega
    · omega
  have hminor_nn : 0 ≤ ((seqToeplitz h).submatrix rowm colm).det :=
    (isPolyaFreq_iff h).mp hh_PF (k + 1) rowm colm hrowm hcolm
  have hscale : Mseq m = ((seqToeplitz h).submatrix rowm colm) *
      Matrix.diagonal (fun b : Fin (k + 1) ↦ if b.1 < k then 1 else (h m)⁻¹) := by
    ext a b
    simp only [Mseq, Matrix.of_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, rowm, colm]
    split_ifs with hb
    · rw [mul_one]
    · simp only [seqToeplitz_apply, show r₀ + a.1 ≤ m + r₀ + k by omega, ↓reduceIte,
        show m + r₀ + k - (r₀ + a.1) = m + (k - a.1) by omega, div_eq_mul_inv]
  rw [hscale, Matrix.det_mul, Matrix.det_diagonal]
  have hdiag_nn : 0 ≤ ∏ b : Fin (k + 1), if b.1 < k then (1 : ℝ) else (h m)⁻¹ :=
    Finset.prod_nonneg fun b _ ↦ by
      split_ifs
      · exact zero_le_one
      · exact inv_nonneg.mpr (hh_pos m).le
  exact mul_nonneg hminor_nn hdiag_nn

private noncomputable def gaussKernel (N : ℕ) (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 / ε)

private lemma gaussKernel_isTotallyPositive (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (gaussKernel N ε).IsTotallyPositive := by
  let d : Fin N → ℝ := fun i ↦ Real.exp (-((i.1 : ℝ) ^ 2) / ε)
  let x : Fin N → ℝ := fun i ↦ (2 / ε) * (i.1 : ℝ)
  let y : Fin N → ℝ := fun j ↦ (j.1 : ℝ)
  have hfact : gaussKernel N ε =
      Matrix.diagonal d * (Matrix.of fun i j ↦ Real.exp (x i * y j)) * Matrix.diagonal d := by
    ext i j
    simp only [gaussKernel, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, d, x, y,
      ← Real.exp_add]
    congr 1; field_simp; ring
  rw [hfact, Matrix.isTotallyPositive_diagonal_mul_mul_diagonal_iff _
    (fun i ↦ Real.exp_pos _) (fun j ↦ Real.exp_pos _)]
  exact Matrix.isTotallyPositive_exp_mul
    (fun i j hij ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by positivity))
    (fun i j hij ↦ Nat.cast_lt.mpr hij)

private lemma isTotallyNonnegRect_of_consecutive_rows_unitriangular {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ}
    (hdiag : ∀ i : Fin N, G i i = 1)
    (hupper : ∀ i j : Fin N, j < i → G i j = 0)
    (hconsec : ∀ (k r₀ : ℕ) (hr : r₀ + k ≤ N) (cols : Fin k → Fin N),
      StrictMono cols →
      0 ≤ (G.submatrix (fun a : Fin k ↦ ⟨r₀ + a.1, by omega⟩) cols).det) :
    G.IsTotallyNonnegRect := by
  have hTP : ∀ ε : ℝ, 0 < ε → (G * gaussKernel N ε).IsTotallyPositive := by
    intro ε hε
    have hK := gaussKernel_isTotallyPositive N hε
    rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors]
    intro k r₀ c₀ hr hc
    rw [Matrix.contiguousSubmatrix_def, Matrix.det_submatrix_mul_eq_sum_powersetCard]
    let rows : Fin k → Fin N := fun a ↦ ⟨r₀ + a.1, by omega⟩
    let cols : Fin k → Fin N := fun b ↦ ⟨c₀ + b.1, by omega⟩
    have hrows : StrictMono rows := fun a b hab ↦ by
      change r₀ + a.1 < r₀ + b.1; have : a.1 < b.1 := hab; omega
    have hcols : StrictMono cols := fun a b hab ↦ by
      change c₀ + a.1 < c₀ + b.1; have : a.1 < b.1 := hab; omega
    let s₀ : {s : Finset (Fin N) // s.card = k} :=
      ⟨Finset.univ.image rows, by
        rw [Finset.card_image_of_injective _ hrows.injective, Finset.card_univ, Fintype.card_fin]⟩
    have hs₀_emb : (s₀.1.orderEmbOfFin s₀.2 : Fin k → Fin N) = rows := by
      refine (s₀.1.orderEmbOfFin s₀.2).strictMono.eq_of_range_eq hrows ?_
      rw [Finset.range_orderEmbOfFin]
      simp [s₀]
    have hterm_nn : ∀ s : {s : Finset (Fin N) // s.card = k},
        0 ≤ (G.submatrix rows (s.1.orderEmbOfFin s.2)).det *
          ((gaussKernel N ε).submatrix (s.1.orderEmbOfFin s.2) cols).det := fun s ↦
      mul_nonneg (hconsec k r₀ hr _ (s.1.orderEmbOfFin s.2).strictMono)
        (hK (s.1.orderEmbOfFin s.2).strictMono hcols).le
    have hG_s₀ : (G.submatrix rows (s₀.1.orderEmbOfFin s₀.2)).det = 1 := by
      rw [hs₀_emb]
      have htri : (G.submatrix rows rows).IsUpperTriangular := fun a b hab ↦ by
        simp only [Matrix.submatrix_apply]
        exact hupper _ _ (hrows hab)
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_one fun a _ ↦ hdiag (rows a)
    have hs₀_pos : 0 < (G.submatrix rows (s₀.1.orderEmbOfFin s₀.2)).det *
        ((gaussKernel N ε).submatrix (s₀.1.orderEmbOfFin s₀.2) cols).det := by
      rw [hG_s₀, one_mul]
      exact hK (s₀.1.orderEmbOfFin s₀.2).strictMono hcols
    exact Finset.sum_pos' (fun s _ ↦ hterm_nn s) ⟨s₀, Finset.mem_univ s₀, hs₀_pos⟩
  rw [Matrix.isTotallyNonnegRect_def]
  intro k rows cols hrows hcols
  have hK_tend : ∀ i j : Fin N,
      Tendsto (fun t : ℕ ↦ gaussKernel N (1 / ((t : ℝ) + 1)) i j) atTop
        (𝓝 ((1 : Matrix (Fin N) (Fin N) ℝ) i j)) := by
    intro i j
    simp only [gaussKernel, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      have hsq : 0 < ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by
        have hne : (i.1 : ℝ) ≠ (j.1 : ℝ) := by
          intro h; exact hij (Fin.ext (Nat.cast_injective h))
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have harg : Tendsto (fun t : ℕ ↦ -((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 / (1 / ((t : ℝ) + 1)))
          atTop atBot := by
        have hrew : (fun t : ℕ ↦ -((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 / (1 / ((t : ℝ) + 1))) =
            fun t : ℕ ↦ -(((t : ℝ) + 1) * ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2) := by
          ext t; field_simp
        rw [hrew, tendsto_neg_atBot_iff]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hsq
      exact Real.tendsto_exp_atBot.comp harg
  have hentry : ∀ a b : Fin k,
      Tendsto (fun t : ℕ ↦ ((G * gaussKernel N (1 / ((t : ℝ) + 1))).submatrix rows cols) a b)
        atTop (𝓝 ((G.submatrix rows cols) a b)) := by
    intro a b
    have hmul : (G.submatrix rows cols) a b =
        ∑ s : Fin N, G (rows a) s * (1 : Matrix _ _ ℝ) s (cols b) := by
      rw [← Matrix.mul_apply, Matrix.mul_one]; rfl
    rw [hmul]
    exact tendsto_finset_sum_real _ _ _ fun s _ ↦ (hK_tend s (cols b)).const_mul _
  have hdet :
      Tendsto (fun t : ℕ ↦ ((G * gaussKernel N (1 / ((t : ℝ) + 1))).submatrix rows cols).det)
        atTop (𝓝 ((G.submatrix rows cols).det)) := by
    simp only [Matrix.det_apply]
    refine tendsto_finset_sum_real _ _ _ fun σ _ ↦ ?_
    exact (tendsto_finset_prod_real _ _ _ fun i _ ↦ hentry (σ i) i).const_smul _
  refine ge_of_tendsto hdet (Eventually.of_forall fun t ↦ ?_)
  have hε : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
  exact (hTP _ hε hrows hcols).le

private lemma isPolyaFreq_quotient_of_linear_factor {P Q : ℝ[X]} {L : ℝ}
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) (hdeg : 1 ≤ P.natDegree)
    (hPF : IsPolyaFreq P.coeff) (hPQ : P = (1 + C L * X) * Q)
    (hL_tend : Tendsto (fun m ↦ invSeq P (m + 1) / invSeq P m) atTop (𝓝 L)) :
    IsPolyaFreq Q.coeff := by
  have hinvPF : IsPolyaFreq (invSeq P) := invSeq_isPolyaFreq hP0 hPF
  have hpos : ∀ m, 0 < invSeq P m := invSeq_pos hP0 hdeg hPF hinvPF
  let g : ℕ → ℝ := fun m ↦ if m = 0 then invSeq P 0 else invSeq P m - L * invSeq P (m - 1)
  have hg0 : g 0 = 1 := by simp [g, invSeq_zero]
  have hg_PF : IsPolyaFreq g := by
    rw [isPolyaFreq_iff_forall_fin]
    intro N
    refine isTotallyNonnegRect_of_consecutive_rows_unitriangular
      (fun i ↦ by simp [seqToeplitzFin_apply, hg0])
      (fun i j hij ↦ by simp [seqToeplitzFin_apply, not_le.mpr hij])
      (fun k r₀ hr cols hcols ↦
        det_consecutive_rows_shifted_nonneg hinvPF hpos hL_tend N k r₀ hr cols hcols)
  have hg_conv : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), g k * ((-1 : ℝ) ^ (m - k) * Q.coeff (m - k)) =
        if m = 0 then 1 else 0 := by
    have hPcoeff : ∀ j : ℕ,
        P.coeff j = Q.coeff j + (if j = 0 then 0 else L * Q.coeff (j - 1)) := by
      intro j
      rw [hPQ, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
      cases j with
      | zero => simp
      | succ j => simp [Polynomial.coeff_X_mul]
    intro m
    cases m with
    | zero => simp [hg0, hQ0]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hLHS : ∑ k ∈ Finset.range (m + 2),
          g k * ((-1 : ℝ) ^ (m + 1 - k) * Q.coeff (m + 1 - k)) =
          (∑ k ∈ Finset.range (m + 2),
            invSeq P k * ((-1 : ℝ) ^ (m + 1 - k) * Q.coeff (m + 1 - k))) -
          L * ∑ k ∈ Finset.range (m + 1),
            invSeq P k * ((-1 : ℝ) ^ (m - k) * Q.coeff (m - k)) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k ↦ invSeq P k * _)]
        simp only [g, ↓reduceIte, Nat.succ_ne_zero, Nat.succ_sub_succ, Nat.sub_zero]
        rw [add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hRHS : ∑ k ∈ Finset.range (m + 2),
          invSeq P k * ((-1 : ℝ) ^ (m + 1 - k) * P.coeff (m + 1 - k)) =
          (∑ k ∈ Finset.range (m + 2),
            invSeq P k * ((-1 : ℝ) ^ (m + 1 - k) * Q.coeff (m + 1 - k))) -
          L * ∑ k ∈ Finset.range (m + 1),
            invSeq P k * ((-1 : ℝ) ^ (m - k) * Q.coeff (m - k)) := by
        rw [Finset.sum_range_succ
            (fun k ↦ invSeq P k * ((-1 : ℝ) ^ (m + 1 - k) * P.coeff (m + 1 - k))),
          Finset.sum_range_succ
            (fun k ↦ invSeq P k * ((-1 : ℝ) ^ (m + 1 - k) * Q.coeff (m + 1 - k)))]
        simp only [Nat.sub_self, pow_zero, one_mul, hP0, hQ0]
        rw [add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hPc : P.coeff (m + 1 - k) = Q.coeff (m + 1 - k) + L * Q.coeff (m - k) := by
          rw [hPcoeff (m + 1 - k)]
          simp only [show m + 1 - k ≠ 0 by omega, ↓reduceIte,
            show m + 1 - k - 1 = m - k by omega]
        rw [hPc, show m + 1 - k = (m - k) + 1 by omega, pow_succ]
        ring
      rw [hLHS, ← hRHS]
      have hrev : ∑ k ∈ Finset.range (m + 2),
          invSeq P k * ((-1 : ℝ) ^ (m + 1 - k) * P.coeff (m + 1 - k)) =
          ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * P.coeff k * invSeq P (m + 1 - k) := by
        rw [← Finset.sum_range_reflect
          (fun k ↦ (-1 : ℝ) ^ k * P.coeff k * invSeq P (m + 1 - k))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show m + 2 - 1 - k = m + 1 - k by omega,
          show m + 1 - (m + 1 - k) = k by omega]
        ring
      rw [hrev, invSeq_conv hP0 (m + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
  rw [isPolyaFreq_iff_forall_fin] at hg_PF ⊢
  intro N
  let b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Q.coeff k
  have hmul : seqToeplitzFin g N * seqToeplitzFin b N = 1 := by
    rw [seqToeplitzFin_mul_eq (fun m ↦ hg_conv m) N]
    ext i j
    simp only [seqToeplitzFin_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases hle : i.1 ≤ j.1
      · have hne : j.1 - i.1 ≠ 0 := by intro h; exact hij (Fin.ext (by omega))
        simp [hle, hne]
      · simp [hle]
  have hcheck : seqToeplitzFin Q.coeff N =
      Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1) * seqToeplitzFin b N i j := by
    ext i j
    simp only [seqToeplitzFin_apply, Matrix.of_apply, b]
    by_cases hij : i.1 ≤ j.1
    · simp only [hij, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (i.1 + j.1) * (-1 : ℝ) ^ (j.1 - i.1) = 1 := by
        rw [← pow_add, show i.1 + j.1 + (j.1 - i.1) = 2 * j.1 by omega, pow_mul, neg_one_sq,
          one_pow]
      linear_combination Q.coeff (j.1 - i.1) * hpow.symm
    · simp [hij]
  rw [hcheck]
  exact isTotallyNonnegRect_checkerboard_inv hmul (seqToeplitzFin_det_eq_one hg0 N) (hg_PF N)

/-! ### 5. The Aissen–Schoenberg–Whitney Theorem -/

private lemma isNonposRealRooted_of_isPolyaFreq :
    ∀ (d : ℕ) (P : ℝ[X]), P.natDegree = d → P ≠ 0 → IsPolyaFreq P.coeff →
      P.IsNonposRealRooted := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hdeg hP_ne hPF
    have hP_nn : ∀ k, 0 ≤ P.coeff k := coeff_nonneg_of_isPolyaFreq hPF
    have hlead : 0 < P.leadingCoeff := leadingCoeff_pos_of_coeff_nonneg hP_ne hP_nn
    suffices hsplit : P.Splits from
      IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg ⟨hsplit, hlead⟩ hP_nn
    rcases d with _ | d
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      exact Polynomial.Splits.C _
    · by_cases hP0 : P.coeff 0 = 0
      · have hPX : P = X * P.divX := by
          ext k
          cases k with
          | zero => simp [hP0]
          | succ k => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
        have hQ_ne : P.divX ≠ 0 := by intro h0; rw [h0, mul_zero] at hPX; exact hP_ne hPX
        have hQ_deg : P.divX.natDegree = d := by
          have h := congrArg Polynomial.natDegree hPX
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQ_ne, Polynomial.natDegree_X] at h
          omega
        have hQ_PF : IsPolyaFreq P.divX.coeff := by
          have hsub : seqToeplitz P.divX.coeff =
              (seqToeplitz P.coeff).submatrix id Nat.succ := by
            ext i j
            simp only [seqToeplitz_apply, Matrix.submatrix_apply, id_eq, Polynomial.coeff_divX]
            by_cases hij : i ≤ j
            · simp only [hij, show i ≤ j.succ by omega, ↓reduceIte,
                show j.succ - i = j - i + 1 by omega]
            · simp only [hij, ↓reduceIte]
              by_cases heq : i = j.succ
              · simp [heq, hP0]
              · simp [show ¬ i ≤ j.succ by omega]
          rw [IsPolyaFreq, hsub]
          exact hPF.submatrix strictMono_id (fun _ _ h ↦ Nat.succ_lt_succ h)
        have hQ_root := ih d (Nat.lt_succ_self d) P.divX hQ_deg hQ_ne hQ_PF
        rw [hPX]
        exact Polynomial.Splits.X.mul hQ_root.splits
      · have hc_pos : 0 < P.coeff 0 := lt_of_le_of_ne (hP_nn 0) (Ne.symm hP0)
        let P₁ : ℝ[X] := C (P.coeff 0)⁻¹ * P
        have hP₁0 : P₁.coeff 0 = 1 := by
          simp [P₁, inv_mul_cancel₀ hc_pos.ne']
        have hP₁_deg : P₁.natDegree = d + 1 := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero hc_pos.ne'), hdeg]
        have hP₁_PF : IsPolyaFreq P₁.coeff :=
          isPolyaFreq_mul (isPolyaFreq_C (inv_nonneg.mpr hc_pos.le)) hPF
        obtain ⟨L, Q, hL_pos, hP₁Q, hQ0, hQ_deg, hL_tend⟩ :=
          exists_linear_factor_of_isPolyaFreq hP₁0 (by omega) hP₁_PF
        have hQ_PF : IsPolyaFreq Q.coeff :=
          isPolyaFreq_quotient_of_linear_factor hP₁0 hQ0 (by omega) hP₁_PF hP₁Q hL_tend
        have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, coeff_zero] at hQ0; linarith
        have hQ_root := ih Q.natDegree (by omega) Q rfl hQ_ne hQ_PF
        have hlin_split : (1 + C L * X : ℝ[X]).Splits := by
          have hrew : (1 + C L * X : ℝ[X]) = C L * (X + C L⁻¹) := by
            rw [mul_add, ← C_mul, mul_inv_cancel₀ hL_pos.ne', map_one, add_comm]
          rw [hrew]
          exact (Polynomial.Splits.C L).mul (Polynomial.Splits.X_add_C _)
        have hP₁_split : P₁.Splits := hP₁Q ▸ hlin_split.mul hQ_root.splits
        have hP_eq : P = C (P.coeff 0) * P₁ := by
          simp only [P₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_pos.ne', map_one, one_mul]
        rw [hP_eq]
        exact (Polynomial.Splits.C _).mul hP₁_split

/-- **Aissen–Schoenberg–Whitney Theorem**: a nonzero finite real sequence
`a : Fin (n + 1) → ℝ` is a Pólya frequency sequence if and only if its generating polynomial
is nonpositive real-rooted. -/
theorem isFinitePolyaFreq_iff_isNonposRealRooted {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha0 : a ≠ 0) :
    IsFinitePolyaFreq a ↔ (∑ k : Fin (n + 1), C (a k) * X ^ k.val).IsNonposRealRooted := by
  let P : ℝ[X] := ∑ k : Fin (n + 1), C (a k) * X ^ k.val
  have hP_coeff : P.coeff = fun k ↦ if hk : k < n + 1 then a ⟨k, hk⟩ else 0 := by
    ext k
    change (lcoeff ℝ k) (∑ j : Fin (n + 1), C (a j) * X ^ j.val) = _
    rw [map_sum]
    simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < n + 1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        simp [show k ≠ j.val from fun heq ↦ hj (Fin.ext heq.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ j.val by omega]
  have hP_ne : P ≠ 0 := by
    intro h0
    apply ha0
    ext k
    have hk := congrFun hP_coeff k.val
    simp only [h0, coeff_zero, k.2, ↓reduceDIte] at hk
    exact hk.symm
  change IsPolyaFreq (fun k ↦ if hk : k < n + 1 then a ⟨k, hk⟩ else 0) ↔
    P.IsNonposRealRooted
  rw [← hP_coeff]
  exact ⟨fun hPF ↦ isNonposRealRooted_of_isPolyaFreq P.natDegree P rfl hP_ne hPF,
    isPolyaFreq_coeff_of_isNonposRealRooted⟩

end Papers.arxiv_2303_06922
