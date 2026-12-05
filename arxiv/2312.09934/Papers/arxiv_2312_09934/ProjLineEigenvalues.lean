module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09934.Defs
public import Papers.arxiv_2312_09934.EigenvalueBounds

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Exact 1-Based Sorted Eigenvalues of `A(H)`, `diagT`, and `diagNilp` (`arXiv:2312.09934` §3.2)

Extracts the exact nonincreasing 1-based eigenvalue lists of `A(H) = (projLineGraph F).adjMatrix ℝ`,
`diagT F`, and `diagNilp F` over every finite field `F` from `charpoly_adjMatrix_projLineGraph`,
together with quadratic root bounds and scalar-scaling lemmas for Hermitian matrices.
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Matrix Polynomial

/-! ### 1. Eigenvalue-List Bridge and Quadratic Root Bounds -/

section RootAndListHelpers

/-- `diagT F` is Hermitian over `ℝ`. -/
theorem isHermitian_diagT (F : Type*) [Zero F] [DecidableEq F] :
    (diagT F).IsHermitian := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

/-- `diagNilp F` is Hermitian over `ℝ`. -/
theorem isHermitian_diagNilp (F : Type*) [DecidableEq F] :
    (diagNilp F).IsHermitian := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

/-- `(projLineGraph F).adjMatrix ℝ` is Hermitian over `ℝ`. -/
theorem isHermitian_projLineGraph (F : Type*) [DecidableEq F] :
    ((projLineGraph F).adjMatrix ℝ).IsHermitian :=
  (projLineGraph F).isHermitian_adjMatrix_real

/-- A natural-number scalar multiple of a real Hermitian matrix is Hermitian. -/
theorem isHermitian_nsmul_real {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℕ) :
    ((c : ℝ) • A).IsHermitian := by
  ext x y
  have hxy := congrFun (congrFun hA x) y
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial] at hxy ⊢
  rw [hxy]

theorem card_projLineVerts (F : Type*) [Field F] [Fintype F] :
    Fintype.card (Option F × Option F) = (fieldOrderPred F + 2) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_option, ← fieldOrderPred_add_one F]; ring

theorem hermEigOneBased_eq_getElem_of_roots_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (L : List ℝ)
    (hlen : L.length = Fintype.card ι) (hsorted : L.Pairwise (· ≥ ·))
    (hroots : A.charpoly.roots = Multiset.ofList L)
    (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card ι) :
    hermEigOneBased hA i hi1 hiN = L[i - 1]'(by omega) := by
  have h1 : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn hA.eigenvalues₀ :=
    hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map RCLike.re = Multiset.ofList L := by rw [hroots]; simp
  rw [hre] at h1
  have hperm : ((Multiset.ofList L).sort (· ≥ ·)).Perm L :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList L) (· ≥ ·))
  have hlist : (Multiset.ofList L).sort (· ≥ ·) = L :=
    hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsorted
  rw [hlist] at h1
  have hget := congrArg (fun l : List ℝ ↦ l[i - 1]?) h1.symm
  simp only [List.getElem?_ofFn, show i - 1 < Fintype.card ι by omega, dite_true,
    List.getElem?_eq_getElem (show i - 1 < L.length by omega), Option.some.injEq] at hget
  rw [hermEigOneBased_def]
  exact hget

private lemma roots_X_sub_C_pow (a : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ k).roots = Multiset.replicate k a := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_X_add_C_pow (a : ℝ) (k : ℕ) :
    ((Polynomial.X + Polynomial.C a) ^ k).roots = Multiset.replicate k (-a) := by
  rw [show Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) by
    rw [map_neg, sub_neg_eq_add], roots_X_sub_C_pow]

theorem roots_quad_of_pos_disc (b c : ℝ) (hdisc : 0 < b ^ 2 + 4 * c) :
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c).roots =
      {(b + Real.sqrt (b ^ 2 + 4 * c)) / 2, (b - Real.sqrt (b ^ 2 + 4 * c)) / 2} := by
  set r₁ := (b + Real.sqrt (b ^ 2 + 4 * c)) / 2
  set r₂ := (b - Real.sqrt (b ^ 2 + 4 * c)) / 2
  have hsq : Real.sqrt (b ^ 2 + 4 * c) ^ 2 = b ^ 2 + 4 * c := Real.sq_sqrt hdisc.le
  have hsum : r₁ + r₂ = b := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = -c := by
    dsimp [r₁, r₂]
    calc ((b + Real.sqrt (b ^ 2 + 4 * c)) / 2) * ((b - Real.sqrt (b ^ 2 + 4 * c)) / 2)
        = (b ^ 2 - Real.sqrt (b ^ 2 + 4 * c) ^ 2) / 4 := by ring
      _ = (b ^ 2 - (b ^ 2 + 4 * c)) / 4 := by rw [hsq]
      _ = -c := by ring
  have hfac : Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [← hsum, sub_eq_add_neg (Polynomial.X ^ 2 - _), ← map_neg, ← hprod]
    simp only [map_add, map_mul]; ring
  rw [hfac, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.monic_X_sub_C r₁).ne_zero (Polynomial.monic_X_sub_C r₂).ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  ext x; simp

/-- Larger root `((2n + 1) + √((2n + 1)² + 16(n + 1))) / 2` of `X² - (2n + 1)X - 4(n + 1)`. -/
@[expose] noncomputable def projLineRoot1Pos (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) + Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1))) / 2

/-- Larger root `((n - 1) + √((n - 1)² + 8n)) / 2` of `X² - (n - 1)X - 2n`. -/
@[expose] noncomputable def projLineRoot2Pos (n : ℕ) : ℝ :=
  (((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ))) / 2

/-- Smaller root `((n - 1) - √((n - 1)² + 8n)) / 2` of `X² - (n - 1)X - 2n`. -/
@[expose] noncomputable def projLineRoot2Neg (n : ℕ) : ℝ :=
  (((n : ℝ) - 1) - Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ))) / 2

/-- Smaller root `((2n + 1) - √((2n + 1)² + 16(n + 1))) / 2` of `X² - (2n + 1)X - 4(n + 1)`. -/
@[expose] noncomputable def projLineRoot1Neg (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) - Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1))) / 2

theorem projLineRoot1Pos_def (n : ℕ) : projLineRoot1Pos n =
    ((2 * (n : ℝ) + 1) + Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1))) / 2 := rfl

theorem projLineRoot2Pos_def (n : ℕ) : projLineRoot2Pos n =
    (((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ))) / 2 := rfl

theorem projLineRoot2Neg_def (n : ℕ) : projLineRoot2Neg n =
    (((n : ℝ) - 1) - Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ))) / 2 := rfl

theorem projLineRoot1Neg_def (n : ℕ) : projLineRoot1Neg n =
    ((2 * (n : ℝ) + 1) - Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1))) / 2 := rfl

private lemma sqrt_disc1_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) + 4 < Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1)) ∧
      Real.sqrt ((2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1)) < 2 * (n : ℝ) + 5 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set D := (2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  refine ⟨?_, ?_⟩ <;> nlinarith

private lemma sqrt_disc2_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) + 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ)) ∧
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ)) < (n : ℝ) + 3 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set D := ((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- Strict bounds `2n + 2 < projLineRoot1Pos n < 2n + 3` for all `1 ≤ n`. -/
theorem projLineRoot1Pos_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) + 2 < projLineRoot1Pos n ∧ projLineRoot1Pos n < 2 * (n : ℝ) + 3 := by
  obtain ⟨hlo, hhi⟩ := sqrt_disc1_bounds hn; rw [projLineRoot1Pos_def]; constructor <;> linarith

/-- Strict bounds `n < projLineRoot2Pos n < n + 1` for all `1 ≤ n`. -/
theorem projLineRoot2Pos_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) < projLineRoot2Pos n ∧ projLineRoot2Pos n < (n : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := sqrt_disc2_bounds hn; rw [projLineRoot2Pos_def]; constructor <;> linarith

/-- Strict bounds `-2 < projLineRoot2Neg n < -1` for all `1 ≤ n`. -/
theorem projLineRoot2Neg_bounds {n : ℕ} (hn : 1 ≤ n) :
    (-2 : ℝ) < projLineRoot2Neg n ∧ projLineRoot2Neg n < -1 := by
  obtain ⟨hlo, hhi⟩ := sqrt_disc2_bounds hn; rw [projLineRoot2Neg_def]; constructor <;> linarith

/-- Strict bounds `-2 < projLineRoot1Neg n < -3/2` for all `1 ≤ n`. -/
theorem projLineRoot1Neg_bounds {n : ℕ} (hn : 1 ≤ n) :
    (-2 : ℝ) < projLineRoot1Neg n ∧ projLineRoot1Neg n < -3 / 2 := by
  obtain ⟨hlo, hhi⟩ := sqrt_disc1_bounds hn; rw [projLineRoot1Neg_def]; constructor <;> linarith

/-- Strict ordering `projLineRoot1Neg n < projLineRoot2Neg n` for all `1 ≤ n`. -/
theorem projLineRoot1Neg_lt_projLineRoot2Neg {n : ℕ} (hn : 1 ≤ n) :
    projLineRoot1Neg n < projLineRoot2Neg n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set D₁ := (2 * (n : ℝ) + 1) ^ 2 + 16 * ((n : ℝ) + 1)
  set D₂ := ((n : ℝ) - 1) ^ 2 + 8 * (n : ℝ)
  have hs₁ : 0 ≤ Real.sqrt D₁ := Real.sqrt_nonneg D₁
  have hs₂ : 0 ≤ Real.sqrt D₂ := Real.sqrt_nonneg D₂
  have hsq₁ : Real.sqrt D₁ ^ 2 = D₁ := Real.sq_sqrt (by positivity)
  have hsq₂ : Real.sqrt D₂ ^ 2 = D₂ := Real.sq_sqrt (by nlinarith)
  have hstep1 : ((n : ℝ) + 2) * Real.sqrt D₂ < (n : ℝ) ^ 2 + 5 * (n : ℝ) + 6 := by
    have : (((n : ℝ) + 2) * Real.sqrt D₂) ^ 2 < ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 6) ^ 2 := by
      rw [mul_pow, hsq₂]; dsimp [D₂]; nlinarith
    nlinarith
  have hstep2 : (n : ℝ) + 2 + Real.sqrt D₂ < Real.sqrt D₁ := by
    have : ((n : ℝ) + 2 + Real.sqrt D₂) ^ 2 < Real.sqrt D₁ ^ 2 := by
      rw [hsq₁, show ((n : ℝ) + 2 + Real.sqrt D₂) ^ 2 =
        ((n : ℝ) + 2) ^ 2 + Real.sqrt D₂ ^ 2 + 2 * (((n : ℝ) + 2) * Real.sqrt D₂) by ring, hsq₂]
      dsimp [D₁, D₂]; nlinarith
    nlinarith
  rw [projLineRoot1Neg_def, projLineRoot2Neg_def]
  change ((2 * (n : ℝ) + 1) - Real.sqrt D₁) / 2 < (((n : ℝ) - 1) - Real.sqrt D₂) / 2
  linarith

end RootAndListHelpers

/-! ### 2. Exact 1-Based Sorted Eigenvalues of `A(H)`, `diagT F`, and `diagNilp F` -/

section ExactSortedEigenvalues

/-- Explicit nonincreasing list of the `(n + 2)²` real eigenvalues of `A(H)` for `n = |F| - 1`. -/
@[expose] noncomputable def projLineSortedEigList (n : ℕ) : List ℝ :=
  [projLineRoot1Pos n] ++
  (List.replicate (n + 1) (projLineRoot2Pos n) ++
  (List.replicate (n * (n + 1) / 2) 1 ++
  (List.replicate (n * (n + 1) / 2 - 1) (-1) ++
  (List.replicate (n + 1) (projLineRoot2Neg n) ++
  ([projLineRoot1Neg n] ++
  List.replicate (n + 1) (-((n + 1 : ℕ) : ℝ)))))))

private lemma projLineSortedEigList_length {n : ℕ} (hn : 1 ≤ n) :
    (projLineSortedEigList n).length = (n + 2) ^ 2 := by
  have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hpos : 1 ≤ n * (n + 1) / 2 := by
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  simp only [projLineSortedEigList, List.length_append, List.length_singleton,
    List.length_replicate]
  zify [hpos] at hdiv ⊢
  linarith

private lemma pairwise_replicate_append {a : ℝ} {k : ℕ} {L : List ℝ}
    (hL : L.Pairwise (· ≥ ·)) (ha : ∀ w ∈ L, w ≤ a) :
    (List.replicate k a ++ L).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hL, fun z hz w hw ↦ ?_⟩
  rcases List.mem_replicate.mp hz with ⟨_, rfl⟩
  exact ha w hw

private lemma projLineSortedEigList_pairwise {n : ℕ} (hn : 1 ≤ n) :
    (projLineSortedEigList n).Pairwise (· ≥ ·) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  obtain ⟨hr1p_lo, _⟩ := projLineRoot1Pos_bounds hn
  obtain ⟨hr2p_lo, hr2p_hi⟩ := projLineRoot2Pos_bounds hn
  obtain ⟨_, hr2n_hi⟩ := projLineRoot2Neg_bounds hn
  obtain ⟨hr1n_lo, _⟩ := projLineRoot1Neg_bounds hn
  have hr12n : projLineRoot1Neg n < projLineRoot2Neg n := projLineRoot1Neg_lt_projLineRoot2Neg hn
  let L7 := List.replicate (n + 1) (-((n + 1 : ℕ) : ℝ))
  let L6 := List.replicate 1 (projLineRoot1Neg n) ++ L7
  let L5 := List.replicate (n + 1) (projLineRoot2Neg n) ++ L6
  let L4 := List.replicate (n * (n + 1) / 2 - 1) (-1 : ℝ) ++ L5
  let L3 := List.replicate (n * (n + 1) / 2) (1 : ℝ) ++ L4
  let L2 := List.replicate (n + 1) (projLineRoot2Pos n) ++ L3
  have hL7 : L7.Pairwise (· ≥ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hL6 : L6.Pairwise (· ≥ ·) := pairwise_replicate_append hL7 fun w hw ↦ by
    rcases List.mem_replicate.mp hw with ⟨_, rfl⟩; push_cast; linarith
  have hL5 : L5.Pairwise (· ≥ ·) := pairwise_replicate_append hL6 fun w hw ↦ by
    simp only [L6, L7, List.mem_append, List.mem_replicate] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (try push_cast) <;> linarith
  have hL4 : L4.Pairwise (· ≥ ·) := pairwise_replicate_append hL5 fun w hw ↦ by
    simp only [L5, L6, L7, List.mem_append, List.mem_replicate] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (try push_cast) <;> linarith
  have hL3 : L3.Pairwise (· ≥ ·) := pairwise_replicate_append hL4 fun w hw ↦ by
    simp only [L4, L5, L6, L7, List.mem_append, List.mem_replicate] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (try push_cast) <;> linarith
  have hL2 : L2.Pairwise (· ≥ ·) := pairwise_replicate_append hL3 fun w hw ↦ by
    simp only [L3, L4, L5, L6, L7, List.mem_append, List.mem_replicate] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (try push_cast) <;> linarith
  change (List.replicate 1 (projLineRoot1Pos n) ++ L2).Pairwise (· ≥ ·)
  exact pairwise_replicate_append hL2 fun w hw ↦ by
    simp only [L2, L3, L4, L5, L6, L7, List.mem_append, List.mem_replicate] at hw
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (try push_cast) <;> linarith

private lemma roots_charpoly_projLineGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ((projLineGraph F).adjMatrix ℝ).charpoly.roots =
      Multiset.ofList (projLineSortedEigList (fieldOrderPred F)) := by
  set n := fieldOrderPred F
  have hn : 1 ≤ n := one_le_fieldOrderPred F
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hcp := charpoly_adjMatrix_projLineGraph F
  dsimp only at hcp
  change ((projLineGraph F).adjMatrix ℝ).charpoly = _ at hcp
  set q1 := Polynomial.X ^ 2 - Polynomial.C ((2 * n + 1 : ℕ) : ℝ) * Polynomial.X -
    Polynomial.C ((4 * (n + 1) : ℕ) : ℝ)
  set q2 := Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X -
    Polynomial.C ((2 * n : ℕ) : ℝ)
  set p3 := (Polynomial.X - 1 : Polynomial ℝ) ^ (n * (n + 1) / 2)
  set p4 := (Polynomial.X + 1 : Polynomial ℝ) ^ (n * (n + 1) / 2 - 1)
  set p5 := (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) ^ (n + 1)
  have hq1_monic : q1.Monic := by
    dsimp [q1]; rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hq2_monic : q2.Monic := by
    dsimp [q2]; rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hp3_monic : p3.Monic := (Polynomial.monic_X_sub_C (1 : ℝ)).pow _
  have hp4_monic : p4.Monic := by
    dsimp [p4]
    rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) by
      simp [sub_eq_add_neg]]
    exact (Polynomial.monic_X_sub_C (-1 : ℝ)).pow _
  have hp5_monic : p5.Monic := by
    dsimp [p5]
    rw [show Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ) =
      Polynomial.X - Polynomial.C (-((n + 1 : ℕ) : ℝ)) by simp [sub_eq_add_neg]]
    exact (Polynomial.monic_X_sub_C _).pow _
  have hq1_roots : q1.roots = {projLineRoot1Pos n, projLineRoot1Neg n} := by
    rw [show q1 = Polynomial.X ^ 2 - Polynomial.C (2 * (n : ℝ) + 1) * Polynomial.X -
      Polynomial.C (4 * ((n : ℝ) + 1)) by dsimp [q1]; push_cast; ring,
      roots_quad_of_pos_disc _ _ (by nlinarith), projLineRoot1Pos_def, projLineRoot1Neg_def]
    ring_nf
  have hq2_roots : q2.roots = {projLineRoot2Pos n, projLineRoot2Neg n} := by
    rw [show q2 = Polynomial.X ^ 2 - Polynomial.C ((n : ℝ) - 1) * Polynomial.X -
      Polynomial.C (2 * (n : ℝ)) by dsimp [q2]; rw [Nat.cast_sub hn]; push_cast; ring,
      roots_quad_of_pos_disc _ _ (by nlinarith), projLineRoot2Pos_def, projLineRoot2Neg_def]
    ring_nf
  rw [hcp,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq1_monic.ne_zero
      (hq2_monic.pow _).ne_zero) hp3_monic.ne_zero) hp4_monic.ne_zero) hp5_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hq1_monic.ne_zero
      (hq2_monic.pow _).ne_zero) hp3_monic.ne_zero) hp4_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hq1_monic.ne_zero
      (hq2_monic.pow _).ne_zero) hp3_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero hq1_monic.ne_zero (hq2_monic.pow _).ne_zero),
    Polynomial.roots_pow, hq1_roots, hq2_roots,
    show p3.roots = Multiset.replicate (n * (n + 1) / 2) 1 by
      simpa [p3] using roots_X_sub_C_pow (1 : ℝ) (n * (n + 1) / 2),
    show p4.roots = Multiset.replicate (n * (n + 1) / 2 - 1) (-1) by
      simpa [p4] using roots_X_add_C_pow (1 : ℝ) (n * (n + 1) / 2 - 1),
    roots_X_add_C_pow ((n + 1 : ℕ) : ℝ) (n + 1)]
  ext x
  simp only [projLineSortedEigList, Multiset.insert_eq_cons, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate,
    Multiset.coe_count, List.count_append, List.count_cons, List.count_nil, List.count_replicate]
  simp only [show ∀ a b : ℝ, (a == b) = decide (a = b) from fun _ _ ↦ rfl, decide_eq_true_eq]
  have h1 : (1 = x) = (x = 1) := propext eq_comm
  have hn1 : (-1 = x) = (x = -1) := propext eq_comm
  have hnl : (-((n + 1 : ℕ) : ℝ) = x) = (x = -((n + 1 : ℕ) : ℝ)) := propext eq_comm
  have hnl1 : (-((1 + n : ℕ) : ℝ) = x) = (x = -((1 + n : ℕ) : ℝ)) := propext eq_comm
  have hr1p : (projLineRoot1Pos n = x) = (x = projLineRoot1Pos n) := propext eq_comm
  have hr2p : (projLineRoot2Pos n = x) = (x = projLineRoot2Pos n) := propext eq_comm
  have hr2n : (projLineRoot2Neg n = x) = (x = projLineRoot2Neg n) := propext eq_comm
  have hr1n : (projLineRoot1Neg n = x) = (x = projLineRoot1Neg n) := propext eq_comm
  simp only [h1, hn1, hnl, hr1p, hr2p, hr2n, hr1n]
  change ((((if x = projLineRoot1Neg n then 1 else 0) +
      (if x = projLineRoot1Pos n then 1 else 0)) +
      (n + 1) * ((if x = projLineRoot2Neg n then 1 else 0) +
      (if x = projLineRoot2Pos n then 1 else 0)) +
      (if x = 1 then n * (n + 1) / 2 else 0)) +
      (if x = -1 then n * (n + 1) / 2 - 1 else 0)) +
      (if x = -((n + 1 : ℕ) : ℝ) then n + 1 else 0) = _
  simp only [mul_add, mul_ite, mul_one, mul_zero]
  ring

/-- Exact 1-based eigenvalue `μ_i` (`1 ≤ i ≤ (n + 2)²`) of `(projLineGraph F).adjMatrix ℝ`. -/
theorem hermEigOneBased_projLineGraph_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i hi1 hiN =
      (projLineSortedEigList (fieldOrderPred F))[i - 1]'(by
        rw [projLineSortedEigList_length (one_le_fieldOrderPred F), ← card_projLineVerts F]
        omega) :=
  hermEigOneBased_eq_getElem_of_roots_eq (isHermitian_projLineGraph F)
    (projLineSortedEigList (fieldOrderPred F))
    (by rw [projLineSortedEigList_length (one_le_fieldOrderPred F), card_projLineVerts F])
    (projLineSortedEigList_pairwise (one_le_fieldOrderPred F))
    (roots_charpoly_projLineGraph F) i hi1 hiN

/-- `μ_1 = projLineRoot1Pos n` for `(projLineGraph F).adjMatrix ℝ`. -/
theorem hermEigOneBased_projLineGraph_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h1 : 1 ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) 1 le_rfl h1 =
      projLineRoot1Pos (fieldOrderPred F) := by
  rw [hermEigOneBased_projLineGraph_eq]; rfl

/-- `μ_i = projLineRoot2Pos n` for `2 ≤ i ≤ n + 2`. -/
theorem hermEigOneBased_projLineGraph_two_to_add_two (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {i : ℕ} (hi2 : 2 ≤ i) (hi_hi : i ≤ fieldOrderPred F + 2)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i (by omega) hiN =
      projLineRoot2Pos (fieldOrderPred F) := by
  rw [hermEigOneBased_projLineGraph_eq]
  simp only [projLineSortedEigList, List.getElem_append, List.length_singleton,
    List.length_replicate]
  split_ifs <;> (try simp only [List.getElem_replicate]) <;> exfalso <;> omega

/-- `μ_i = 1` for `n + 3 ≤ i ≤ n + 2 + n(n + 1)/2`. -/
theorem hermEigOneBased_projLineGraph_one_locus (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {i : ℕ} (hi_lo : fieldOrderPred F + 3 ≤ i)
    (hi_hi : i ≤ fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) / 2)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i (by omega) hiN = 1 := by
  rw [hermEigOneBased_projLineGraph_eq]
  simp only [projLineSortedEigList, List.getElem_append, List.length_singleton,
    List.length_replicate]
  split_ifs <;> (try simp only [List.getElem_replicate]) <;> exfalso <;> omega

/-- `μ_i = -1` for `n + 3 + n(n + 1)/2 ≤ i ≤ n + 1 + n(n + 1)`. -/
theorem hermEigOneBased_projLineGraph_neg_one_locus (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {i : ℕ}
    (hi_lo : fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) / 2 ≤ i)
    (hi_hi : i ≤ fieldOrderPred F + 1 + fieldOrderPred F * (fieldOrderPred F + 1))
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i (by omega) hiN = -1 := by
  rw [hermEigOneBased_projLineGraph_eq]
  have hdiv : 2 * (fieldOrderPred F * (fieldOrderPred F + 1) / 2) =
      fieldOrderPred F * (fieldOrderPred F + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (fieldOrderPred F)).two_dvd
  simp only [projLineSortedEigList, List.getElem_append, List.length_singleton,
    List.length_replicate]
  split_ifs <;> (try simp only [List.getElem_replicate]) <;> exfalso <;> omega

theorem projLine_index_facts (F : Type*) [Field F] [Fintype F] :
    1 ≤ fieldOrderPred F ∧
    2 * (fieldOrderPred F * (fieldOrderPred F + 1) / 2) =
      fieldOrderPred F * (fieldOrderPred F + 1) ∧
    1 ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 ∧
    (fieldOrderPred F + 2) ^ 2 =
      fieldOrderPred F * (fieldOrderPred F + 1) + 3 * fieldOrderPred F + 4 := by
  have hn := one_le_fieldOrderPred F
  have hdiv := Nat.mul_div_cancel' (Nat.even_mul_succ_self (fieldOrderPred F)).two_dvd
  have hpos : 1 ≤ fieldOrderPred F * (fieldOrderPred F + 1) / 2 := by
    have : 2 ≤ fieldOrderPred F * (fieldOrderPred F + 1) := by nlinarith
    omega
  exact ⟨hn, hdiv, hpos, by ring⟩

/-- `μ_i = projLineRoot2Neg n` for `n + 2 + n(n + 1) ≤ i ≤ 2n + 2 + n(n + 1)`. -/
theorem hermEigOneBased_projLineGraph_root2Neg_locus (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {i : ℕ}
    (hi_lo : fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1) ≤ i)
    (hi_hi : i ≤ 2 * fieldOrderPred F + 2 + fieldOrderPred F * (fieldOrderPred F + 1))
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i (by omega) hiN =
      projLineRoot2Neg (fieldOrderPred F) := by
  rw [hermEigOneBased_projLineGraph_eq]
  obtain ⟨hn, hdiv, hpos, _⟩ := projLine_index_facts F
  simp only [projLineSortedEigList, List.getElem_append, List.length_singleton,
    List.length_replicate]
  split_ifs <;> (try simp only [List.getElem_replicate]) <;> exfalso <;> omega

/-- `μ_{2n + 3 + n(n + 1)} = projLineRoot1Neg n`. -/
theorem hermEigOneBased_projLineGraph_root1Neg (F : Type*) [Field F] [Fintype F]
    [DecidableEq F]
    (hiN : 2 * fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1) ≤
      Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F)
      (2 * fieldOrderPred F + 3 + fieldOrderPred F * (fieldOrderPred F + 1)) (by omega) hiN =
      projLineRoot1Neg (fieldOrderPred F) := by
  rw [hermEigOneBased_projLineGraph_eq]
  obtain ⟨hn, hdiv, hpos, _⟩ := projLine_index_facts F
  simp only [projLineSortedEigList, List.getElem_append, List.length_singleton,
    List.length_replicate]
  split_ifs <;> simp only [List.getElem_singleton, List.getElem_replicate] <;> exfalso <;> omega

/-- `μ_i = -(n + 1)` for `(n + 2)² - n ≤ i ≤ (n + 2)²`. -/
theorem hermEigOneBased_projLineGraph_neg_n_add_one_locus (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {i : ℕ}
    (hi_lo : (fieldOrderPred F + 2) ^ 2 - fieldOrderPred F ≤ i)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_projLineGraph F) i hi1 hiN =
      -((fieldOrderPred F + 1 : ℕ) : ℝ) := by
  rw [hermEigOneBased_projLineGraph_eq]
  obtain ⟨hn, hdiv, hpos, hsq⟩ := projLine_index_facts F
  rw [card_projLineVerts F] at hiN
  simp only [projLineSortedEigList, List.getElem_append, List.length_singleton,
    List.length_replicate]
  split_ifs <;> simp only [List.getElem_singleton, List.getElem_replicate] <;> exfalso <;> omega

private lemma multiset_map_ite_one_zero {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    s.val.map (fun x ↦ if p x then (1 : ℝ) else 0) =
      Multiset.replicate (s.filter p).card 1 +
        Multiset.replicate (s.filter (fun x ↦ ¬ p x)).card 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hp : p a
    · have hp1 : (if p a then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hp h)
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, hp1, ih,
        Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd hp h),
        Finset.card_insert_of_notMem (by simp [ha]), Multiset.replicate_succ,
        ← Multiset.singleton_add, ← Multiset.singleton_add, add_assoc]
    · have hp1 : (if p a then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hp)
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, hp1, ih,
        Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
        Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        Finset.card_insert_of_notMem (by simp [ha]), Multiset.replicate_succ,
        ← Multiset.singleton_add, ← Multiset.singleton_add, add_left_comm]

private lemma hermEigOneBased_diag_support_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.IsHermitian) (p : ι → Prop) [DecidablePred p]
    (hdiag : D = Matrix.diagonal (fun x ↦ if p x then (1 : ℝ) else 0))
    (k : ℕ) (hk : (Finset.univ.filter p).card = k) (hkN : k ≤ Fintype.card ι)
    (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card ι) :
    hermEigOneBased hD i hi1 hiN = if i ≤ k then 1 else 0 := by
  let d : ι → ℝ := fun x ↦ if p x then 1 else 0
  let L := List.replicate k (1 : ℝ) ++ List.replicate (Fintype.card ι - k) 0
  have hcard0 : (Finset.univ.filter (fun x ↦ ¬ p x)).card = Fintype.card ι - k := by
    rw [show Finset.univ.filter (fun x ↦ ¬ p x) = (Finset.univ.filter p)ᶜ by ext x; simp,
      Finset.card_compl, hk]
  have hroots : D.charpoly.roots = Multiset.ofList L := by
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun x _ ↦ (Polynomial.monic_X_sub_C (d x)).ne_zero)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, d]
    rw [multiset_map_ite_one_zero, hk, hcard0]
    ext x; simp [L, Multiset.count_replicate, List.count_replicate]
  have hlen : L.length = Fintype.card ι := by
    simp only [L, List.length_append, List.length_replicate]; omega
  have hsorted : L.Pairwise (· ≥ ·) :=
    pairwise_replicate_append (List.pairwise_replicate.mpr (Or.inr le_rfl)) fun w hw ↦ by
      rcases List.mem_replicate.mp hw with ⟨_, rfl⟩; norm_num
  have hres := hermEigOneBased_eq_getElem_of_roots_eq hD L hlen hsorted hroots i hi1 hiN
  simp only [L, List.getElem_append, List.length_replicate] at hres
  split_ifs at hres with h
  · simp only [List.getElem_replicate] at hres
    rw [hres, ite_eq_left_iff.mpr (fun hn ↦ absurd (show i ≤ k by omega) hn)]
  · simp only [List.getElem_replicate] at hres
    rw [hres, ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by omega))]

private lemma card_diagT_support (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter (fun x : Option F × Option F ↦
      x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2)).card = fieldOrderPred F := by
  let p : Option F × Option F → Prop := fun x ↦ x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2
  let e : {a : F // ¬ (a = 0)} ≃ {x : Option F × Option F // p x} :=
    { toFun := fun a ↦ ⟨(some a.1, some a.1), by simp [p, a.2]⟩
      invFun := fun x ↦ ⟨x.1.1.get (Option.ne_none_iff_isSome.mp x.2.1), fun h ↦
        x.2.2.1 (by rw [← Option.some_get (Option.ne_none_iff_isSome.mp x.2.1), h])⟩
      left_inv := fun a ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (Prod.ext
        (Option.some_get (Option.ne_none_iff_isSome.mp x.2.1))
        ((Option.some_get (Option.ne_none_iff_isSome.mp x.2.1)).trans x.2.2.2)) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e,
    Fintype.card_subtype_compl (fun a : F ↦ a = 0),
    (Fintype.card_unique : Fintype.card {a : F // a = 0} = 1), fieldOrderPred_def]

private lemma card_diagNilp_support (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter (fun x : Option F × Option F ↦ x.1 = x.2)).card =
      fieldOrderPred F + 2 := by
  let e : Option F ≃ {x : Option F × Option F // x.1 = x.2} :=
    { toFun := fun q ↦ ⟨(q, q), rfl⟩, invFun := fun x ↦ x.1.1
      left_inv := fun _ ↦ rfl, right_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.2) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_option,
    ← fieldOrderPred_add_one F]

private lemma hermEigOneBased_diagT_ite (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_diagT F) i hi1 hiN =
      if i ≤ fieldOrderPred F then 1 else 0 :=
  hermEigOneBased_diag_support_ite (isHermitian_diagT F)
    (fun x ↦ x.1 ≠ none ∧ x.1 ≠ some 0 ∧ x.1 = x.2)
    (by ext x y; by_cases hxy : x = y <;> simp [hxy]) (fieldOrderPred F)
    (card_diagT_support F) (by rw [card_projLineVerts F]; nlinarith) i hi1 hiN

private lemma hermEigOneBased_diagNilp_ite (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_diagNilp F) i hi1 hiN =
      if i ≤ fieldOrderPred F + 2 then 1 else 0 :=
  hermEigOneBased_diag_support_ite (isHermitian_diagNilp F) (fun x ↦ x.1 = x.2)
    (by ext x y; by_cases hxy : x = y <;> simp [hxy]) (fieldOrderPred F + 2)
    (card_diagNilp_support F) (by rw [card_projLineVerts F]; nlinarith) i hi1 hiN

/-- `λ_i(T) = 1` for `1 ≤ i ≤ n`. -/
theorem hermEigOneBased_diagT_one_locus (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi1 : 1 ≤ i) (hi_hi : i ≤ fieldOrderPred F)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_diagT F) i hi1 hiN = 1 := by
  rw [hermEigOneBased_diagT_ite]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi_hi h

/-- `λ_i(T) = 0` for `n + 1 ≤ i ≤ (n + 2)²`. -/
theorem hermEigOneBased_diagT_zero_locus (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi_lo : fieldOrderPred F + 1 ≤ i)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_diagT F) i (by omega) hiN = 0 := by
  rw [hermEigOneBased_diagT_ite]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- `λ_i(D_nilp) = 1` for `1 ≤ i ≤ n + 2`. -/
theorem hermEigOneBased_diagNilp_one_locus (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi1 : 1 ≤ i) (hi_hi : i ≤ fieldOrderPred F + 2)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_diagNilp F) i hi1 hiN = 1 := by
  rw [hermEigOneBased_diagNilp_ite]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi_hi h

/-- `λ_i(D_nilp) = 0` for `n + 3 ≤ i ≤ (n + 2)²`. -/
theorem hermEigOneBased_diagNilp_zero_locus (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {i : ℕ} (hi_lo : fieldOrderPred F + 3 ≤ i)
    (hiN : i ≤ Fintype.card (Option F × Option F)) :
    hermEigOneBased (isHermitian_diagNilp F) i (by omega) hiN = 0 := by
  rw [hermEigOneBased_diagNilp_ite]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Positive integer scalar multiplication scales 1-based Hermitian eigenvalues by `(c : ℝ)`. -/
theorem hermEigOneBased_nsmul_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℕ} (hc : 0 < c)
    (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card ι) :
    hermEigOneBased (isHermitian_nsmul_real hA c) i hi1 hiN =
      (c : ℝ) * hermEigOneBased hA i hi1 hiN := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hspec : (c : ℝ) • A =
      U * Matrix.diagonal (fun k ↦ (c : ℝ) * hA.eigenvalues k) * star U := by
    let D := Matrix.diagonal (fun k ↦ hA.eigenvalues k)
    have hA_eq : A = U * D * star U := hA.spectral_theorem
    conv_lhs => rw [hA_eq]
    rw [← smul_mul_assoc (c : ℝ) (U * D) (star U),
      ← smul_mul_assoc (c : ℝ) U D, smul_mul_assoc (c : ℝ) U D,
      ← mul_smul_comm (c : ℝ) U D]
    congr 2; ext x y; by_cases hxy : x = y <;> simp [D, hxy]
  have hcp : ((c : ℝ) • A).charpoly =
      ∏ k : ι, (Polynomial.X - Polynomial.C ((c : ℝ) * hA.eigenvalues k)) := by
    rw [hspec, Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      Matrix.charpoly_diagonal]
  have heig_map : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    have h2 := hA.roots_charpoly_eq_eigenvalues₀
    rw [h1] at h2; simpa using h2
  let L := List.ofFn (fun k : Fin (Fintype.card ι) ↦ (c : ℝ) * hA.eigenvalues₀ k)
  have hroots : ((c : ℝ) • A).charpoly.roots = Multiset.ofList L := by
    rw [hcp, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Polynomial.monic_X_sub_C _).ne_zero)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hmap : Multiset.map (fun k ↦ (c : ℝ) * hA.eigenvalues k) Finset.univ.val =
        (Multiset.map hA.eigenvalues Finset.univ.val).map ((c : ℝ) * ·) := by
      rw [Multiset.map_map]; rfl
    rw [hmap, heig_map, Multiset.map_map]
    ext x; simp [L, List.count_ofFn]
  have hsorted : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [L, List.getElem_ofFn]
    exact mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hab.le))
      hc_pos.le
  rw [hermEigOneBased_eq_getElem_of_roots_eq _ L List.length_ofFn hsorted hroots i hi1 hiN,
    hermEigOneBased_def]
  simp [L]

end ExactSortedEigenvalues

end

end Papers.arxiv_2312_09934
