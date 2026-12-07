module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, Quoc Tung Le, Hoang Ta, "On
   the Asymptotic Nonnegative Rank of Matrices and its Applications in Information Theory",
   arXiv:2308.07187 (v3), https://arxiv.org/abs/2308.07187v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07187.SubrankDuality
public import Papers.arxiv_2308_07187.RankSpectrum
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Asymptotic Spectrum of Triangular Nonnegative Matrices

This module formalizes Section 4.3 ("Asymptotic spectrum of triangular nonnegative matrices") of
Chee–Le–Ta (`arXiv:2308.07187v3`):

1. **Rectangular triangular predicates**:
   - `IsRectUpperTriangular A` (`(j : ℕ) < (i : ℕ) → A i j = 0`), matching the paper's explicit
     entrywise condition `$A_{i,j} = 0$ for all $i > j$` (called "nonnegative rectangle lower
     triangular" in the paper's prose, lines 947 and 974).
   - `IsRectLowerTriangular A` (`(i : ℕ) < (j : ℕ) → A i j = 0`), together with the transpose
     equivalence `isRectUpperTriangular_transpose_iff` so both indexing conventions are covered.
2. **Kronecker power coordinate equivalence (`kronPowEquiv`)**: radix-`p` indexing
   `(Fin N → Fin p) ≃ Fin (p ^ N)` satisfying
   `(A.kronPow N).val ... = ∏ k : Fin N, A.val (f k) (g k)`.
3. **Central multinomial lower bound**: `pow_card_le_card_mul_central_multinomial` and
   `tendsto_central_multinomial_rpow`, proving
   `(Nat.multinomial V (fun _ ↦ k) : ℝ) ^ (1 / (k * |V|)) → |V|` as `k → ∞`.
4. **Lemma `lem:Triagle-rank` (`diagSupp_card_le_asympNonnegSubrank`)**:
   for any entrywise nonnegative rectangular triangular matrix `A`,
   `|(diagSupp A)| ≤ Q̃_+(A)`, proved for both `IsRectUpperTriangular` and
   `IsRectLowerTriangular` (via transpose invariance of nonnegative rank and subrank).
5. **Corollary (lines 988–994)**: when every diagonal entry `A i i` (`i < min m n`) is nonzero,
   every spectral point `φ ∈ 𝐗(𝕄₊, ≤₊)` satisfies `φ([A]) = min m n`, and
   `Q̃_+(A) = R̃_+(A) = rank(A) = min m n`.
6. **Subsemiring `T ⊆ 𝕄₊` and singleton spectrum (lines 765, 978)**:
   for the subsemirings `rectUpperTriangularSubsemiring` and `rectLowerTriangularSubsemiring`
   generated under `⊕` and `⊗` by triangular nonnegative matrices with nonzero diagonal, their
   asymptotic spectra contain a unique point
   (`existsUnique_asymptoticSpectrum_rectUpperTriangularSubsemiring`,
   `existsUnique_asymptoticSpectrum_rectLowerTriangularSubsemiring`).

## Main declarations

- `IsRectUpperTriangular`, `IsRectLowerTriangular`, `isRectUpperTriangular_transpose_iff`
- `kronPowEquiv`, `kronPow_val_kronPowEquiv`
- `pow_card_le_card_mul_central_multinomial`, `tendsto_central_multinomial_rpow`
- `diagSupp`, `diagSupp_card_le_asympNonnegSubrank`,
  `diagSupp_card_le_asympNonnegSubrank_of_lower`
- `spectralPoint_eq_min_of_isRectUpperTriangular`,
  `spectralPoint_eq_min_of_isRectLowerTriangular`,
  `asympNonnegRank_eq_min_of_isRectUpperTriangular`,
  `asympNonnegSubrank_eq_min_of_isRectUpperTriangular`,
  `rank_eq_min_of_isRectUpperTriangular_diag_ne_zero`
- `rectUpperTriangularSubsemiring`, `rectLowerTriangularSubsemiring`, `restrictSpectralPoint`,
  `existsUnique_asymptoticSpectrum_rectUpperTriangularSubsemiring`,
  `existsUnique_asymptoticSpectrum_rectLowerTriangularSubsemiring`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.07187v3`), Section
`\label{sec4:elements_spectral_point}`, Subsection `Asymptotic spectrum of triangular nonnegative
matrices` (lines 942–995), including Lemma `\label{lem:Triagle-rank}` and its Corollary.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2308_07187

/-! ### 1. Rectangular Triangular Matrix Predicates -/

section TriangularPredicates

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` satisfies `A i j = 0` for all `(j : ℕ) < (i : ℕ)`.
This directly matches the paper's explicit formula `$A_{i,j} = 0$ for all $i > j$` in Section 4.3
(lines 947 and 974 of `arXiv:2308.07187v3`). -/
def IsRectUpperTriangular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (j : ℕ) < (i : ℕ) → A i j = 0

theorem isRectUpperTriangular_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsRectUpperTriangular A =
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) < (i : ℕ) → A i j = 0 := by rfl

theorem isRectUpperTriangular_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsRectUpperTriangular A ↔
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) < (i : ℕ) → A i j = 0 := Iff.rfl

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` satisfies `A i j = 0` for all `(i : ℕ) < (j : ℕ)`. -/
def IsRectLowerTriangular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (i : ℕ) < (j : ℕ) → A i j = 0

theorem isRectLowerTriangular_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsRectLowerTriangular A =
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) < (j : ℕ) → A i j = 0 := by rfl

theorem isRectLowerTriangular_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsRectLowerTriangular A ↔
      ∀ (i : Fin m) (j : Fin n), (i : ℕ) < (j : ℕ) → A i j = 0 := Iff.rfl

/-- Transpose duality between `IsRectUpperTriangular` and `IsRectLowerTriangular`. -/
@[simp] theorem isRectUpperTriangular_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsRectUpperTriangular Aᵀ ↔ IsRectLowerTriangular A := by
  simp only [isRectUpperTriangular_iff, isRectLowerTriangular_iff, Matrix.transpose_apply]
  exact ⟨fun h i j hij ↦ h j i hij, fun h j i hji ↦ h i j hji⟩

/-- Transpose duality between `IsRectLowerTriangular` and `IsRectUpperTriangular`. -/
@[simp] theorem isRectLowerTriangular_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsRectLowerTriangular Aᵀ ↔ IsRectUpperTriangular A := by
  simp only [isRectLowerTriangular_iff, isRectUpperTriangular_iff, Matrix.transpose_apply]
  exact ⟨fun h i j hij ↦ h j i hij, fun h j i hji ↦ h i j hji⟩

end TriangularPredicates

/-! ### 2. Kronecker Power Coordinate Indexing -/

section KronPowIndexing

/-- Equivalence `(Fin N → Fin p) ≃ Fin (p ^ N)` matching `NonnegMatrix.kronPow` (`N = 0` maps to
`Fin 1`, and `N + 1` applies `finProdFinEquiv` to `(kronPowEquiv p N (Fin.init f), f (last N))`). -/
def kronPowEquiv (p : ℕ) : (N : ℕ) → (Fin N → Fin p) ≃ Fin (p ^ N)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ isEmptyElim
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun i ↦ (Fin.eq_zero i).symm }
  | N + 1 =>
    { toFun := fun f ↦ finProdFinEquiv (kronPowEquiv p N (Fin.init f), f (Fin.last N))
      invFun := fun i ↦
        let q := finProdFinEquiv.symm i
        Fin.snoc ((kronPowEquiv p N).symm q.1) q.2
      left_inv := fun f ↦ by
        simp only [finProdFinEquiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.snoc_init_self]
      right_inv := fun i ↦ by
        simp only [Fin.init_snoc, Equiv.apply_symm_apply, Fin.snoc_last, Prod.mk.eta]
        exact finProdFinEquiv.apply_symm_apply i }

theorem kronPowEquiv_zero (p : ℕ) (f : Fin 0 → Fin p) :
    kronPowEquiv p 0 f = 0 := by rfl

theorem kronPowEquiv_succ (p N : ℕ) (f : Fin (N + 1) → Fin p) :
    kronPowEquiv p (N + 1) f =
      finProdFinEquiv (kronPowEquiv p N (Fin.init f), f (Fin.last N)) := by rfl

private lemma finCongr_finProdFinEquiv {a b c : ℕ} (h : a = b) (x : Fin a) (y : Fin c) :
    finCongr (congrArg (· * c) h) (finProdFinEquiv (x, y)) =
      finProdFinEquiv (finCongr h x, y) := by
  ext
  simp [finProdFinEquiv]

/-- Entry evaluation of `A.kronPow N` at coordinates indexed by `kronPowEquiv`. -/
theorem kronPow_val_kronPowEquiv (A : NonnegMatrix) (N : ℕ)
    (f : Fin N → Fin A.rows) (g : Fin N → Fin A.cols) :
    (A.kronPow N).val (finCongr (A.kronPow_rows N).symm (kronPowEquiv A.rows N f))
      (finCongr (A.kronPow_cols N).symm (kronPowEquiv A.cols N g)) =
      ∏ k : Fin N, A.val (f k) (g k) := by
  induction N with
  | zero =>
    let i0 : Fin 1 := finCongr (A.kronPow_rows 0).symm (kronPowEquiv A.rows 0 f)
    let j0 : Fin 1 := finCongr (A.kronPow_cols 0).symm (kronPowEquiv A.cols 0 g)
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) i0 j0 = ∏ k : Fin 0, A.val (f k) (g k)
    rw [Fin.eq_zero i0, Fin.eq_zero j0, Matrix.one_apply, Fin.prod_univ_zero]
    simp
  | succ N ih =>
    rw [kronPowEquiv_succ, kronPowEquiv_succ]
    have hrow : finCongr (A.kronPow_rows (N + 1)).symm
        (finProdFinEquiv (kronPowEquiv A.rows N (Fin.init f), f (Fin.last N))) =
        finProdFinEquiv (finCongr (A.kronPow_rows N).symm (kronPowEquiv A.rows N (Fin.init f)),
          f (Fin.last N)) :=
      finCongr_finProdFinEquiv (A.kronPow_rows N).symm _ _
    have hcol : finCongr (A.kronPow_cols (N + 1)).symm
        (finProdFinEquiv (kronPowEquiv A.cols N (Fin.init g), g (Fin.last N))) =
        finProdFinEquiv (finCongr (A.kronPow_cols N).symm (kronPowEquiv A.cols N (Fin.init g)),
          g (Fin.last N)) :=
      finCongr_finProdFinEquiv (A.kronPow_cols N).symm _ _
    change kronMat (A.kronPow N).val A.val _ _ = _
    rw [hrow, hcol, kronMat_finProdFinEquiv, ih (Fin.init f) (Fin.init g), Fin.prod_univ_castSucc]
    rfl

end KronPowIndexing

/-! ### 3. Central Multinomial Lower Bound -/

section MultinomialBound

private lemma factorial_mul_zpow_le_factorial {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    (Nat.factorial k : ℝ) * (k : ℝ) ^ ((a : ℤ) - k) ≤ (Nat.factorial a : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases le_total k a with hka | hak
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hka
    have hexp : ((k + d : ℕ) : ℤ) - k = (d : ℤ) := by omega
    rw [hexp, zpow_natCast]
    clear hexp hka
    induction d with
    | zero => simp
    | succ d ih =>
      have hfac : (Nat.factorial (k + (d + 1)) : ℝ) =
          (Nat.factorial (k + d) : ℝ) * ((k + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_comm]
      rw [pow_succ, ← mul_assoc, hfac]
      have hkd : (k : ℝ) ≤ ((k + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + d + 1)
      calc
        (Nat.factorial k : ℝ) * (k : ℝ) ^ d * (k : ℝ)
            ≤ (Nat.factorial (k + d) : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right ih hk_pos.le
        _ ≤ (Nat.factorial (k + d) : ℝ) * ((k + d + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hkd (Nat.cast_nonneg _)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hak
    have hexp : ((a : ℤ) - (k : ℕ)) = -(d : ℤ) := by omega
    rw [hexp, _root_.zpow_neg, zpow_natCast, mul_inv_le_iff₀ (pow_pos hk_pos d)]
    rw [hd]
    clear hexp hak hd hk hk_pos
    induction d with
    | zero => simp
    | succ d ih =>
      have hfac : (Nat.factorial (a + (d + 1)) : ℝ) =
          (Nat.factorial (a + d) : ℝ) * ((a + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_comm]
      have hpow_le : ((a + d : ℕ) : ℝ) ^ d ≤ ((a + (d + 1) : ℕ) : ℝ) ^ d := by
        gcongr; omega
      rw [hfac, pow_succ]
      calc
        (Nat.factorial (a + d) : ℝ) * ((a + d + 1 : ℕ) : ℝ)
            ≤ (Nat.factorial a : ℝ) * ((a + d : ℕ) : ℝ) ^ d * ((a + d + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)
        _ ≤ (Nat.factorial a : ℝ) * ((a + (d + 1) : ℕ) : ℝ) ^ d * ((a + d + 1 : ℕ) : ℝ) := by
          gcongr
        _ = (Nat.factorial a : ℝ) * (((a + (d + 1) : ℕ) : ℝ) ^ d * ((a + (d + 1) : ℕ) : ℝ)) := by
          push_cast; ring

private lemma zpow_sum_eq_prod {α : Type*} {x : ℝ} (hx : x ≠ 0) (s : Finset α) (e : α → ℤ) :
    x ^ (∑ v ∈ s, e v) = ∏ v ∈ s, x ^ (e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

private lemma multinomial_le_central {α : Type*} [DecidableEq α] (V : Finset α)
    {k : ℕ} (hk : 1 ≤ k) {s : α → ℕ} (hs : s ∈ V.piAntidiag (k * V.card)) :
    Nat.multinomial V s ≤ Nat.multinomial V (fun _ ↦ k) := by
  have hsum : ∑ v ∈ V, s v = k * V.card := (Finset.mem_piAntidiag.mp hs).1
  have hfac_le : (∏ v ∈ V, (Nat.factorial k : ℝ)) ≤ ∏ v ∈ V, (Nat.factorial (s v) : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod : ∏ v ∈ V, ((Nat.factorial k : ℝ) * (k : ℝ) ^ ((s v : ℤ) - k)) ≤
        ∏ v ∈ V, (Nat.factorial (s v) : ℝ) := by
      clear hsum hs
      induction V using Finset.induction_on with
      | empty => simp
      | insert a V' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (factorial_mul_zpow_le_factorial hk (s a)) ih
          (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (zpow_nonneg (Nat.cast_nonneg _) _))
          (Nat.cast_nonneg _)
    have hsplit : (∏ v ∈ V, ((Nat.factorial k : ℝ) * (k : ℝ) ^ ((s v : ℤ) - k))) =
        (∏ v ∈ V, (Nat.factorial k : ℝ)) * ∏ v ∈ V, (k : ℝ) ^ ((s v : ℤ) - k) :=
      Finset.prod_mul_distrib
    have hexp : (∑ v ∈ V, ((s v : ℤ) - k)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsum_z : (∑ v ∈ V, (s v : ℤ)) = (k : ℤ) * (V.card : ℤ) := by exact_mod_cast hsum
      rw [hsum_z]; ring
    have hzprod : (∏ v ∈ V, (k : ℝ) ^ ((s v : ℤ) - k)) = 1 := by
      rw [← zpow_sum_eq_prod hk_ne V (fun v ↦ (s v : ℤ) - k), hexp, zpow_zero]
    rw [hsplit, hzprod, mul_one] at hprod
    exact hprod
  have hfac_nat : (∏ v ∈ V, Nat.factorial k) ≤ ∏ v ∈ V, Nat.factorial (s v) := by
    exact_mod_cast hfac_le
  have hspec_s := Nat.multinomial_spec V s
  have hspec_c := Nat.multinomial_spec V (fun _ ↦ k)
  have hsum_c : (∑ _v ∈ V, k) = k * V.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at hspec_s
  rw [hsum_c] at hspec_c
  have hprod_eq : (∏ v ∈ V, Nat.factorial (s v)) * Nat.multinomial V s =
      (∏ v ∈ V, Nat.factorial k) * Nat.multinomial V (fun _ ↦ k) := hspec_s.trans hspec_c.symm
  have hpos_prod : 0 < ∏ v ∈ V, Nat.factorial k :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  nlinarith

private lemma card_piAntidiag_le {α : Type*} [DecidableEq α] (V : Finset α) (N : ℕ) :
    (V.piAntidiag N).card ≤ (N + 1) ^ V.card := by
  let φ : V.piAntidiag N → (↥V → Fin (N + 1)) := fun s v ↦
    ⟨s.1 v.1, Nat.lt_succ_of_le <| by
      have hle : s.1 v.1 ≤ ∑ u ∈ V, s.1 u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) v.2
      exact hle.trans_eq (Finset.mem_piAntidiag.mp s.2).1⟩
  have hφ : Function.Injective φ := fun s₁ s₂ heq ↦ by
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ V
    · exact congrArg Fin.val (congrFun heq ⟨v, hv⟩)
    · have h1 : s₁.1 v = 0 := by
        by_contra hne; exact hv ((Finset.mem_piAntidiag.mp s₁.2).2 v hne)
      have h2 : s₂.1 v = 0 := by
        by_contra hne; exact hv ((Finset.mem_piAntidiag.mp s₂.2).2 v hne)
      rw [h1, h2]
  have hcard := Fintype.card_le_of_injective φ hφ
  simpa [Fintype.card_coe, Fintype.card_fun] using hcard

/-- Central multinomial lower bound: for `1 ≤ k` and `N = k * V.card`,
`(V.card : ℝ) ^ N ≤ ((N + 1 : ℝ) ^ V.card) * (Nat.multinomial V (fun _ ↦ k) : ℝ)`. -/
theorem pow_card_le_card_mul_central_multinomial {α : Type*}
    (V : Finset α) {k : ℕ} (hk : 1 ≤ k) :
    (V.card : ℝ) ^ (k * V.card) ≤
      ((k * V.card + 1 : ℝ) ^ V.card) * (Nat.multinomial V (fun _ ↦ k) : ℝ) := by
  classical
  have hsum : V.card ^ (k * V.card) = ∑ s ∈ V.piAntidiag (k * V.card), Nat.multinomial V s := by
    have h := Finset.sum_pow_eq_sum_piAntidiag V (fun _ ↦ (1 : ℕ)) (k * V.card)
    simpa using h
  have hle_sum : ∑ s ∈ V.piAntidiag (k * V.card), Nat.multinomial V s ≤
      (V.piAntidiag (k * V.card)).card * Nat.multinomial V (fun _ ↦ k) := by
    calc
      ∑ s ∈ V.piAntidiag (k * V.card), Nat.multinomial V s
          ≤ ∑ _s ∈ V.piAntidiag (k * V.card), Nat.multinomial V (fun _ ↦ k) :=
        Finset.sum_le_sum fun s hs ↦ multinomial_le_central V hk hs
      _ = (V.piAntidiag (k * V.card)).card * Nat.multinomial V (fun _ ↦ k) := by
        rw [Finset.sum_const, smul_eq_mul]
  have hnat : V.card ^ (k * V.card) ≤
      (k * V.card + 1) ^ V.card * Nat.multinomial V (fun _ ↦ k) := by
    rw [hsum]
    exact hle_sum.trans (Nat.mul_le_mul_right _ (card_piAntidiag_le V (k * V.card)))
  exact_mod_cast hnat

/-- The `(1 / (k * V.card))`-th root of the central multinomial coefficient converges to
`V.card` as `k → ∞` whenever `0 < V.card`. -/
theorem tendsto_central_multinomial_rpow {α : Type*}
    (V : Finset α) (hV : 0 < V.card) :
    Tendsto (fun k : ℕ ↦ (Nat.multinomial V (fun _ ↦ k) : ℝ) ^ (((k * V.card : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (V.card : ℝ)) := by
  classical
  let d : ℕ := V.card
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hV
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) * d + 1) atTop atTop :=
    Filter.Tendsto.atTop_add
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd_pos) tendsto_const_nhds
  have hroot1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) * d + 1) ^ ((d : ℝ) / (1 * ((k : ℝ) * d + 1) + (-1))))
      atTop (𝓝 1) :=
    (tendsto_rpow_div_mul_add (d : ℝ) 1 (-1) (by norm_num)).comp htop
  have hden : Tendsto (fun k : ℕ ↦ ((k * d + 1 : ℝ) ^ ((d : ℝ) * ((k * d : ℕ) : ℝ)⁻¹)))
      atTop (𝓝 1) := by
    refine hroot1.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    congr 1
    push_cast
    ring
  have hlow : Tendsto (fun k : ℕ ↦
      (d : ℝ) / ((k * d + 1 : ℝ) ^ ((d : ℝ) * ((k * d : ℕ) : ℝ)⁻¹))) atTop (𝓝 (d : ℝ)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (d : ℝ))).div hden one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    have hkd_pos : (0 : ℝ) < (k * d : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hk hV)
    have hbd := pow_card_le_card_mul_central_multinomial V hk
    have hpow_pos : (0 : ℝ) < (k * d + 1 : ℝ) ^ d := by positivity
    have hdiv : (d : ℝ) ^ (k * d) / ((k * d + 1 : ℝ) ^ d) ≤
        (Nat.multinomial V (fun _ ↦ k) : ℝ) :=
      (div_le_iff₀' hpow_pos).2 (by simpa [d] using hbd)
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr hkd_pos.le)
    have hsimp_num : ((d : ℝ) ^ (k * d)) ^ ((k * d : ℕ) : ℝ)⁻¹ = (d : ℝ) := by
      rw [← Real.rpow_natCast (d : ℝ) (k * d), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_inv_cancel₀ hkd_pos.ne', Real.rpow_one]
    have hsimp_den : (((k * d + 1 : ℝ) ^ d) ^ ((k * d : ℕ) : ℝ)⁻¹) =
        (k * d + 1 : ℝ) ^ ((d : ℝ) * ((k * d : ℕ) : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast ((k * d + 1 : ℝ)) d, ← Real.rpow_mul (by positivity)]
    rw [Real.div_rpow (by positivity) hpow_pos.le, hsimp_num, hsimp_den] at hrpow
    exact hrpow
  · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
    have hkd_pos : (0 : ℝ) < (k * d : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hk hV)
    have hsum : ∑ s ∈ V.piAntidiag (k * d), Nat.multinomial V s = d ^ (k * d) := by
      have h := Finset.sum_pow_eq_sum_piAntidiag V (fun _ ↦ (1 : ℕ)) (k * d)
      simpa [d] using h.symm
    let c0 : α → ℕ := fun v ↦ if v ∈ V then k else 0
    have hc0_mem : c0 ∈ V.piAntidiag (k * d) := by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, ?_⟩
      · calc
          ∑ v ∈ V, c0 v = ∑ _v ∈ V, k := Finset.sum_congr rfl fun v hv ↦ by simp [c0, hv]
          _ = k * d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro v hv; by_contra hnv; simp [c0, hnv] at hv
    have hle_pow : Nat.multinomial V (fun _ ↦ k) ≤ d ^ (k * d) := by
      have hcongr : Nat.multinomial V (fun _ ↦ k) = Nat.multinomial V c0 :=
        Nat.multinomial_congr fun v hv ↦ by simp [c0, hv]
      rw [hcongr, ← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc0_mem
    have hle_real : (Nat.multinomial V (fun _ ↦ k) : ℝ) ≤ (d : ℝ) ^ (k * d) := by
      exact_mod_cast hle_pow
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle_real (inv_nonneg.mpr hkd_pos.le)
    have hsimp : ((d : ℝ) ^ (k * d)) ^ ((k * d : ℕ) : ℝ)⁻¹ = (d : ℝ) := by
      rw [← Real.rpow_natCast (d : ℝ) (k * d), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_inv_cancel₀ hkd_pos.ne', Real.rpow_one]
    rw [hsimp] at hrpow
    exact hrpow

end MultinomialBound

/-! ### 4. Balanced Tuples, Transpose Invariance, and Lemma `lem:Triagle-rank` -/

section TriangularSubrank

/-- Diagonal support of a rectangular matrix `A : Matrix (Fin m) (Fin n) ℝ`:
the set of indices `i : Fin (min m n)` where `A i i ≠ 0`. -/
noncomputable def diagSupp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin (min m n)) :=
  Finset.univ.filter fun i ↦
    A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0

theorem diagSupp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    diagSupp A = Finset.univ.filter fun i ↦
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0 := by rfl

@[simp] theorem mem_diagSupp_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin (min m n)} :
    i ∈ diagSupp A ↔
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0 := by
  simp [diagSupp_def]

/-- When all diagonal entries `i < min m n` are nonzero, `diagSupp A` has cardinality `min m n`. -/
theorem diagSupp_card_eq_of_diag_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    (diagSupp A).card = min m n := by
  have huniv : diagSupp A = Finset.univ := by
    ext i; simp [hdiag i]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Transpose preserves nonnegative rank. -/
theorem nonnegRank_transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegRank Aᵀ = nonnegRank A := by
  have hle : ∀ {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ},
      M.IsEntrywiseNonneg → nonnegRank Mᵀ ≤ nonnegRank M := by
    intro p q M hM
    rw [nonnegRank_le_iff hM.transpose]
    obtain ⟨B, C, hB, hC, hEq⟩ := exists_factorization_nonnegRank hM
    exact ⟨Cᵀ, Bᵀ, hC.transpose, hB.transpose, by rw [← Matrix.transpose_mul, ← hEq]⟩
  exact le_antisymm (hle hA) (by simpa using hle hA.transpose)

/-- Transpose preserves nonnegative subrank. -/
theorem nonnegSubrank_transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegSubrank Aᵀ = nonnegSubrank A := by
  have hle : ∀ {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ},
      M.IsEntrywiseNonneg → nonnegSubrank M ≤ nonnegSubrank Mᵀ := by
    intro p q M hM
    rw [le_nonnegSubrank_iff hM.transpose]
    obtain ⟨X, Y, hX, hY, hEq⟩ := (le_nonnegSubrank_iff hM).mp le_rfl
    refine ⟨Y, X, hY, hX, ?_⟩
    have hT := congrArg Matrix.transpose hEq
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hT
  exact le_antisymm (by simpa using hle hA.transpose) (hle hA)

/-- Transpose preserves matrix induced matching number on nonnegative matrices. -/
theorem matrixInducedMatchingNumber_transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    matrixInducedMatchingNumber Aᵀ = matrixInducedMatchingNumber A := by
  rw [← nonnegSubrank_eq_matrixInducedMatchingNumber hA.transpose,
    ← nonnegSubrank_eq_matrixInducedMatchingNumber hA, nonnegSubrank_transpose hA]

private lemma kronPow_transpose_cong (A : NonnegMatrix) (N : ℕ) :
    NonnegMatrixCong
      (toNonnegMatrix (A.kronPow N).valᵀ (A.kronPow N).nonneg.transpose)
      ((toNonnegMatrix A.valᵀ A.nonneg.transpose).kronPow N) := by
  induction N with
  | zero =>
    have h0 : toNonnegMatrix (A.kronPow 0).valᵀ (A.kronPow 0).nonneg.transpose = idMat 1 := by
      refine NonnegMatrix.ext_val (by simp) (by simp) ?_
      change (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ =
        Matrix.reindex (finCongr rfl) (finCongr rfl) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      simp [Matrix.reindex_apply]
    rw [h0, NonnegMatrix.kronPow_zero]
    exact nonnegMatrixCong_refl _
  | succ N ih =>
    have hsplit : toNonnegMatrix (A.kronPow (N + 1)).valᵀ
        (A.kronPow (N + 1)).nonneg.transpose =
        (toNonnegMatrix (A.kronPow N).valᵀ (A.kronPow N).nonneg.transpose).kron
          (toNonnegMatrix A.valᵀ A.nonneg.transpose) := by
      refine NonnegMatrix.ext_val rfl rfl ?_
      change (kronMat (A.kronPow N).val A.val)ᵀ =
        Matrix.reindex (finCongr rfl) (finCongr rfl)
          (kronMat (A.kronPow N).valᵀ A.valᵀ)
      rw [kronMat_transpose]
      ext i j; simp [Matrix.reindex_apply]
    rw [hsplit, NonnegMatrix.kronPow_succ]
    exact ih.kron (nonnegMatrixCong_refl _)

/-- Transpose preserves asymptotic nonnegative subrank. -/
theorem asympNonnegSubrank_transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    asympNonnegSubrank (toNonnegMatrix Aᵀ hA.transpose) =
      asympNonnegSubrank (toNonnegMatrix A hA) := by
  rw [asympNonnegSubrank_def, asympNonnegSubrank_def]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_Ici]
  have hsub : ∀ N : ℕ, nonnegSubrank ((toNonnegMatrix Aᵀ hA.transpose).kronPow N).val =
      nonnegSubrank ((toNonnegMatrix A hA).kronPow N).val := fun N ↦ by
    have hcong := (kronPow_transpose_cong (toNonnegMatrix A hA) N).nonnegSubrank_eq
    simpa [nonnegSubrank_transpose ((toNonnegMatrix A hA).kronPow N).nonneg] using hcong.symm
  constructor
  · rintro ⟨N, hN, rfl⟩; exact ⟨N, hN, by simp [hsub N]⟩
  · rintro ⟨N, hN, rfl⟩; exact ⟨N, hN, by simp [hsub N]⟩

private lemma card_balancedTuples_eq {p : ℕ} (s : Finset (Fin p)) (c : Fin p → ℕ)
    (N : ℕ) (hN : s.sum c = N) :
    ((Finset.univ : Finset (Fin N → Fin p)).filter fun f ↦
      (∀ i, f i ∈ s) ∧ ∀ v ∈ s, (Finset.univ.filter fun i ↦ f i = v).card = c v).card =
      Nat.multinomial s c := by
  induction s using Finset.cons_induction generalizing N with
  | empty =>
    have hN0 : N = 0 := by simpa using hN.symm
    subst hN0
    simp [Nat.multinomial_empty]
  | cons a s ha ih =>
    rw [Finset.sum_cons] at hN
    let M : ℕ := s.sum c
    have hcaM : c a + M = N := hN
    let Psets := (Finset.univ : Finset (Fin N)).powersetCard (c a)
    let Ball : Finset (Fin N → Fin p) :=
      (Finset.univ : Finset (Fin N → Fin p)).filter fun f ↦
        (∀ i, f i ∈ s.cons a ha) ∧
          ∀ v ∈ s.cons a ha, (Finset.univ.filter fun i ↦ f i = v).card = c v
    let Bsub : Finset (Fin M → Fin p) :=
      (Finset.univ : Finset (Fin M → Fin p)).filter fun g ↦
        (∀ j, g j ∈ s) ∧ ∀ v ∈ s, (Finset.univ.filter fun j ↦ g j = v).card = c v
    have hcard_compl : ∀ I : Finset (Fin N), I.card = c a → Iᶜ.card = M := fun I hI ↦ by
      have hsum := Finset.card_add_card_compl I
      rw [hI, Fintype.card_fin] at hsum
      omega
    let mkEquiv (I : Psets) : Fin M ≃o ↥(I.1ᶜ) :=
      (I.1ᶜ).orderIsoOfFin (hcard_compl I.1 (Finset.mem_powersetCard.mp I.2).2)
    let mkMap (I : Psets) (g : Fin M → Fin p) : Fin N → Fin p :=
      fun i ↦ if hi : i ∈ I.1 then a else g ((mkEquiv I).symm ⟨i, Finset.mem_compl.mpr hi⟩)
    let piece (I : Psets) : Finset (Fin N → Fin p) := Bsub.image (mkMap I)
    have hmk_inj : ∀ I : Psets, Function.Injective (mkMap I) := fun I g₁ g₂ heq ↦ by
      funext j
      have hnot : (mkEquiv I j).1 ∉ I.1 := Finset.mem_compl.mp (mkEquiv I j).2
      have hpt := congrFun heq (mkEquiv I j).1
      dsimp only [mkMap] at hpt
      split_ifs at hpt
      change g₁ ((mkEquiv I).symm (mkEquiv I j)) = g₂ ((mkEquiv I).symm (mkEquiv I j)) at hpt
      rw [(mkEquiv I).symm_apply_apply j] at hpt
      exact hpt
    have hmk_a : ∀ (I : Psets) (g : Fin M → Fin p), g ∈ Bsub →
        (Finset.univ.filter fun i ↦ mkMap I g i = a) = I.1 := fun I g hg ↦ by
      have hg_mem : ∀ j, g j ∈ s := (Finset.mem_filter.mp hg).2.1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkMap]
      split_ifs with hi
      · simp [hi]
      · constructor
        · intro hga; exfalso; exact ha (hga ▸ hg_mem _)
        · intro hi'; exact absurd hi' hi
    have hdisj : ∀ I₁ ∈ (Finset.univ : Finset Psets), ∀ I₂ ∈ (Finset.univ : Finset Psets),
        I₁ ≠ I₂ → Disjoint (piece I₁) (piece I₂) := by
      intro I₁ _ I₂ _ hne
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      rcases Finset.mem_image.mp hf₁ with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨g₂, hg₂, heq⟩
      have hI₁ := hmk_a I₁ g₁ hg₁
      have hI₂ := hmk_a I₂ g₂ hg₂
      rw [← heq, hI₂] at hI₁
      exact hne (Subtype.ext hI₁.symm)
    have hunion : Ball = Finset.univ.biUnion piece := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece]
      constructor
      · intro hf
        rcases Finset.mem_filter.mp hf with ⟨_, hf_mem, hf_cnt⟩
        let I0 : Finset (Fin N) := Finset.univ.filter fun i ↦ f i = a
        have hI0 : I0.card = c a := hf_cnt a (Finset.mem_cons_self a s)
        have hI0_mem : I0 ∈ Psets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI0⟩
        let I0p : Psets := ⟨I0, hI0_mem⟩
        let g : Fin M → Fin p := fun j ↦ f (mkEquiv I0p j).1
        have hg_mem : ∀ j, g j ∈ s := fun j ↦ by
          have hne : f (mkEquiv I0p j).1 ≠ a := by
            have hcompl := Finset.mem_compl.mp (mkEquiv I0p j).2
            dsimp only [I0p] at hcompl
            simpa [I0] using hcompl
          rcases Finset.mem_cons.mp (hf_mem (mkEquiv I0p j).1) with h1 | h2
          · exact absurd h1 hne
          · exact h2
        have hg_cnt : ∀ v ∈ s, (Finset.univ.filter fun j ↦ g j = v).card = c v := fun v hv ↦ by
          have hva : v ≠ a := fun h ↦ ha (h ▸ hv)
          have hbij : (Finset.univ.filter fun j ↦ g j = v).card =
              (Finset.univ.filter fun i ↦ f i = v).card := by
            refine Finset.card_bij (fun j _ ↦ (mkEquiv I0p j).1) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ h; exact (mkEquiv I0p).injective (Subtype.ext h)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hi_c : i ∈ I0ᶜ := Finset.mem_compl.mpr <| by simp [I0, hi, hva]
              refine ⟨(mkEquiv I0p).symm ⟨i, hi_c⟩, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
              simpa using hi
          rw [hbij, hf_cnt v (Finset.mem_cons_of_mem hv)]
        refine ⟨I0p, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hg_mem, hg_cnt⟩, ?_⟩⟩
        funext i
        dsimp only [mkMap]
        split_ifs with hi
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, I0, I0p] at hi
          exact hi.symm
        · simp [g]
      · rintro ⟨I, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨g, hg, rfl⟩
        rcases Finset.mem_filter.mp hg with ⟨_, hg_mem, hg_cnt⟩
        have hI : I.1.card = c a := (Finset.mem_powersetCard.mp I.2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_, fun v hv ↦ ?_⟩
        · dsimp only [mkMap]
          split_ifs
          · exact Finset.mem_cons_self a s
          · exact Finset.mem_cons_of_mem (hg_mem _)
        · rcases Finset.mem_cons.mp hv with rfl | hv_s
          · rw [hmk_a I g hg, hI]
          · have hva : v ≠ a := fun h ↦ ha (h ▸ hv_s)
            have hbij : (Finset.univ.filter fun j ↦ g j = v).card =
                (Finset.univ.filter fun i ↦ mkMap I g i = v).card := by
              refine Finset.card_bij (fun j _ ↦ (mkEquiv I j).1) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have hnot : (mkEquiv I j).1 ∉ I.1 := Finset.mem_compl.mp (mkEquiv I j).2
                dsimp only [mkMap]
                split_ifs
                change g ((mkEquiv I).symm (mkEquiv I j)) = v
                rw [(mkEquiv I).symm_apply_apply j]
                exact hj
              · intro j₁ _ j₂ _ h; exact (mkEquiv I).injective (Subtype.ext h)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hnot : i ∉ I.1 := fun hiI ↦ by
                  have hfa : mkMap I g i = a := by
                    dsimp only [mkMap]
                    split_ifs
                    rfl
                  exact hva (hi.symm.trans hfa)
                refine ⟨(mkEquiv I).symm ⟨i, Finset.mem_compl.mpr hnot⟩, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                dsimp only [mkMap] at hi
                split_ifs at hi
                exact hi
            rw [← hbij, hg_cnt v hv_s]
    have hPsets_card : Fintype.card Psets = N.choose (c a) := by
      rw [Fintype.card_coe]
      simp [Psets, Finset.card_powersetCard]
    have hBall_card : Ball.card = N.choose (c a) * Bsub.card := by
      rw [hunion, Finset.card_biUnion hdisj]
      have hconst : ∀ I : Psets, (piece I).card = Bsub.card := fun I ↦
        Finset.card_image_of_injective Bsub (hmk_inj I)
      rw [Finset.sum_congr rfl fun I _ ↦ hconst I, Finset.sum_const, Finset.card_univ,
        hPsets_card, smul_eq_mul]
    rw [show ((Finset.univ : Finset (Fin N → Fin p)).filter fun f ↦
        (∀ i, f i ∈ s.cons a ha) ∧
          ∀ v ∈ s.cons a ha, (Finset.univ.filter fun i ↦ f i = v).card = c v).card = Ball.card
        from rfl,
      hBall_card, ih M rfl, Nat.multinomial_cons ha c, hcaM]

private lemma toNonnegMatrix_submatrix_min_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    toNonnegMatrix (A.submatrix (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n)))
      (fun _ _ ↦ hA _ _) ≤₊ toNonnegMatrix A hA := by
  let p := min m n
  let X : Matrix (Fin p) (Fin m) ℝ :=
    Matrix.of fun i r ↦ if Fin.castLE (min_le_left m n) i = r then 1 else 0
  let Y : Matrix (Fin p) (Fin n) ℝ :=
    Matrix.of fun j c ↦ if Fin.castLE (min_le_right m n) j = c then 1 else 0
  have hX : X.IsEntrywiseNonneg := fun i r ↦ by
    dsimp only [X, Matrix.of_apply]; split_ifs <;> norm_num
  have hY : Y.IsEntrywiseNonneg := fun j c ↦ by
    dsimp only [Y, Matrix.of_apply]; split_ifs <;> norm_num
  rw [nonnegMatrixLe_iff]
  change ∃ (X' : Matrix (Fin p) (Fin m) ℝ) (Y' : Matrix (Fin p) (Fin n) ℝ),
    X'.IsEntrywiseNonneg ∧ Y'.IsEntrywiseNonneg ∧
      A.submatrix (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n)) = X' * A * Y'ᵀ
  refine ⟨X, Y, hX, hY, ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∀ c : Fin n,
      (∑ r : Fin m, X i r * A r c) = A (Fin.castLE (min_le_left m n) i) c := fun c ↦ by
    have hterm : ∀ r : Fin m, X i r * A r c =
        if Fin.castLE (min_le_left m n) i = r then
          A (Fin.castLE (min_le_left m n) i) c else 0 := fun r ↦ by
      by_cases hr : Fin.castLE (min_le_left m n) i = r
      · subst hr; simp [X]
      · simp [X, hr]
    simp [hterm]
  simp_rw [hL]
  have hR : ∀ c : Fin n, A (Fin.castLE (min_le_left m n) i) c * Y j c =
      if Fin.castLE (min_le_right m n) j = c then
        A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) j) else 0 :=
    fun c ↦ by
      by_cases hc : Fin.castLE (min_le_right m n) j = c
      · subst hc; simp [Y]
      · simp [Y, hc]
  simp [hR]

private lemma multinomial_le_toQuot_kronPow_of_isRectUpperTriangular {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (k : ℕ) :
    ((Nat.multinomial (diagSupp A) (fun _ ↦ k) : ℕ) : NonnegMatrixQuot) ≤
      (toQuot (toNonnegMatrix A hA)) ^ (k * (diagSupp A).card) := by
  let V : Finset (Fin (min m n)) := diagSupp A
  let d : ℕ := V.card
  let p : ℕ := min m n
  let B₀ : Matrix (Fin p) (Fin p) ℝ :=
    A.submatrix (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n))
  have hB₀ : B₀.IsEntrywiseNonneg := fun i j ↦ hA _ _
  let B : NonnegMatrix := toNonnegMatrix B₀ hB₀
  let A₀ : NonnegMatrix := toNonnegMatrix A hA
  have hBA : B ≤₊ A₀ := toNonnegMatrix_submatrix_min_le hA
  have hB_tri : IsRectUpperTriangular B₀ := fun i j hij ↦
    htri (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) j) hij
  have hV_pos : ∀ v ∈ V, 0 < B₀ v v := fun v hv ↦ by
    have hne : B₀ v v ≠ 0 := (mem_diagSupp_iff.mp hv)
    exact lt_of_le_of_ne (hB₀ v v) hne.symm
  let N : ℕ := k * d
  let SN : Finset (Fin N → Fin p) := (Finset.univ : Finset (Fin N → Fin p)).filter fun f ↦
    (∀ t, f t ∈ V) ∧ ∀ v ∈ V, (Finset.univ.filter fun t ↦ f t = v).card = k
  have hSN_card : SN.card = Nat.multinomial V (fun _ ↦ k) := by
    apply card_balancedTuples_eq V (fun _ ↦ k) N
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hBr : p ^ N = (B.kronPow N).rows := by simp [B]
  have hBc : p ^ N = (B.kronPow N).cols := by simp [B]
  let emb : (Fin N → Fin p) → Fin (B.kronPow N).rows × Fin (B.kronPow N).cols :=
    fun f ↦
      (finCongr hBr (kronPowEquiv p N f), finCongr hBc (kronPowEquiv p N f))
  have hval : ∀ f g : Fin N → Fin p,
      (B.kronPow N).val (finCongr hBr (kronPowEquiv p N f))
        (finCongr hBc (kronPowEquiv p N g)) = ∏ t : Fin N, B₀ (f t) (g t) := fun f g ↦
    kronPow_val_kronPowEquiv B N f g
  have hemb_inj : Function.Injective emb := fun f g heq ↦ by
    have hfst := (Prod.ext_iff.mp heq).1
    exact (kronPowEquiv p N).injective ((finCongr hBr).injective hfst)
  have hSN_match : IsMatrixInducedMatching (B.kronPow N).val
      ((SN.image emb : Finset _) : Set _) := by
    rw [isMatrixInducedMatching_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨f, hf, rfl⟩
      have hf_mem := (Finset.mem_filter.mp hf).2.1
      change 0 < (B.kronPow N).val
        (finCongr hBr (kronPowEquiv p N f))
        (finCongr hBc (kronPowEquiv p N f))
      rw [hval]
      exact Finset.prod_pos fun t _ ↦ hV_pos (f t) (hf_mem t)
    · intro x y hx hy hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨g, hg, rfl⟩
      have hfg : f ≠ g := fun h ↦ hne (congrArg emb h)
      have hsum_eq : ∑ t : Fin N, (f t : ℕ) = ∑ t : Fin N, (g t : ℕ) := by
        have hf_mem := (Finset.mem_filter.mp hf).2.1
        have hg_mem := (Finset.mem_filter.mp hg).2.1
        have hf_cnt := (Finset.mem_filter.mp hf).2.2
        have hg_cnt := (Finset.mem_filter.mp hg).2.2
        have hsf : ∑ t : Fin N, (f t : ℕ) = ∑ v ∈ V, k * (v : ℕ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun t _ ↦ hf_mem t) (fun t ↦ (f t : ℕ))]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hterm : ∑ t ∈ Finset.univ with f t = v, (f t : ℕ) =
              ∑ t ∈ Finset.univ with f t = v, (v : ℕ) :=
            Finset.sum_congr rfl fun t ht ↦ by
              rw [(Finset.mem_filter.mp ht).2]
          rw [hterm, Finset.sum_const, smul_eq_mul, hf_cnt v hv]
        have hsg : ∑ t : Fin N, (g t : ℕ) = ∑ v ∈ V, k * (v : ℕ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun t _ ↦ hg_mem t) (fun t ↦ (g t : ℕ))]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hterm : ∑ t ∈ Finset.univ with g t = v, (g t : ℕ) =
              ∑ t ∈ Finset.univ with g t = v, (v : ℕ) :=
            Finset.sum_congr rfl fun t ht ↦ by
              rw [(Finset.mem_filter.mp ht).2]
          rw [hterm, Finset.sum_const, smul_eq_mul, hg_cnt v hv]
        exact hsf.trans hsg.symm
      have hexists_gt : ∀ u w : Fin N → Fin p, u ≠ w →
          (∑ t : Fin N, (u t : ℕ) = ∑ t : Fin N, (w t : ℕ)) →
          ∃ ℓ : Fin N, (w ℓ : ℕ) < (u ℓ : ℕ) := fun u w huw hsum ↦ by
        by_contra! hle
        have ht0 : ∃ t₀ : Fin N, (u t₀ : ℕ) < (w t₀ : ℕ) := by
          by_contra! hge
          apply huw; ext t; exact Nat.le_antisymm (hle t) (hge t)
        rcases ht0 with ⟨t₀, ht₀⟩
        have hlt : ∑ t : Fin N, (u t : ℕ) < ∑ t : Fin N, (w t : ℕ) :=
          Finset.sum_lt_sum (fun t _ ↦ hle t) ⟨t₀, Finset.mem_univ t₀, ht₀⟩
        omega
      obtain ⟨ℓ₁, hℓ₁⟩ := hexists_gt f g hfg hsum_eq
      obtain ⟨ℓ₂, hℓ₂⟩ := hexists_gt g f hfg.symm hsum_eq.symm
      constructor
      · change (B.kronPow N).val
          (finCongr hBr (kronPowEquiv p N f))
          (finCongr hBc (kronPowEquiv p N g)) = 0
        rw [hval]
        exact Finset.prod_eq_zero (Finset.mem_univ ℓ₁) (hB_tri (f ℓ₁) (g ℓ₁) hℓ₁)
      · change (B.kronPow N).val
          (finCongr hBr (kronPowEquiv p N g))
          (finCongr hBc (kronPowEquiv p N f)) = 0
        rw [hval]
        exact Finset.prod_eq_zero (Finset.mem_univ ℓ₂) (hB_tri (g ℓ₂) (f ℓ₂) hℓ₂)
  have hcard_le : Nat.multinomial V (fun _ ↦ k) ≤
      Order.semiringSubrank ((toQuot B) ^ (k * d)) := by
    rw [← toQuot_kronPow, semiringSubrank_toQuot,
      nonnegSubrank_eq_matrixInducedMatchingNumber (B.kronPow N).nonneg,
      ← hSN_card, ← Finset.card_image_of_injective SN hemb_inj]
    exact hSN_match.card_le_matrixInducedMatchingNumber (B.kronPow N).nonneg
  have hle_B : ((Nat.multinomial V (fun _ ↦ k) : ℕ) : NonnegMatrixQuot) ≤ (toQuot B) ^ (k * d) :=
    Order.le_semiringSubrank_iff.mp hcard_le
  have hpow : (toQuot B) ^ (k * d) ≤ (toQuot A₀) ^ (k * d) := by
    clear hcard_le hle_B hSN_match
    induction (k * d) with
    | zero => simp
    | succ M ih =>
      rw [pow_succ, pow_succ]
      exact Order.IsStrassenPreorder.mul_le_mul ih (toQuot_le_toQuot_iff.mpr hBA)
  exact hle_B.trans hpow

/-- **Lemma `lem:Triagle-rank` (`IsRectUpperTriangular` form)**:
for an entrywise nonnegative matrix `A` satisfying `A i j = 0` for all `i > j`,
`|(diagSupp A)| ≤ Q̃_+(A)`. -/
theorem diagSupp_card_le_asympNonnegSubrank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A) :
    ((diagSupp A).card : ℝ) ≤ asympNonnegSubrank (toNonnegMatrix A hA) := by
  let V : Finset (Fin (min m n)) := diagSupp A
  let d : ℕ := V.card
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have h0 : (V.card : ℝ) = 0 := by simpa [d] using congrArg (Nat.cast : ℕ → ℝ) hd0
    rw [show (diagSupp A).card = V.card from rfl, h0]
    obtain ⟨⟨φ, hφ⟩, -⟩ := (nonnegMatrix_spectral_duality (toNonnegMatrix A hA)).2
    rw [← hφ]
    exact φ.toRealHom_nonneg _
  · have hbound : ∀ k : ℕ, 1 ≤ k →
        (Nat.multinomial V (fun _ ↦ k) : ℝ) ^ (((k * d : ℕ) : ℝ)⁻¹) ≤
          asympNonnegSubrank (toNonnegMatrix A hA) := fun k hk ↦ by
      have hcard_le : Nat.multinomial V (fun _ ↦ k) ≤
          Order.semiringSubrank ((toQuot (toNonnegMatrix A hA)) ^ (k * d)) :=
        Order.le_semiringSubrank_iff.mpr
          (multinomial_le_toQuot_kronPow_of_isRectUpperTriangular hA htri k)
      have hrpow_le : (Nat.multinomial V (fun _ ↦ k) : ℝ) ^ (((k * d : ℕ) : ℝ)⁻¹) ≤
          (Order.semiringSubrank ((toQuot (toNonnegMatrix A hA)) ^ (k * d)) : ℝ) ^
            (((k * d : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le) (by positivity)
      have hN0 : k * d ≠ 0 := Nat.mul_ne_zero (by omega) hd_pos.ne'
      have hle_asymp := Order.rpow_le_asymptoticSemiringSubrank (toQuot (toNonnegMatrix A hA)) hN0
      rw [asymptoticSemiringSubrank_toQuot] at hle_asymp
      exact hrpow_le.trans hle_asymp
    exact le_of_tendsto (tendsto_central_multinomial_rpow V hd_pos)
      (eventually_atTop.2 ⟨1, hbound⟩)

/-- **Lemma `lem:Triagle-rank` (`IsRectLowerTriangular` form)**:
for an entrywise nonnegative matrix `A` satisfying `A i j = 0` for all `i < j`,
`|(diagSupp A)| ≤ Q̃_+(A)`. -/
theorem diagSupp_card_le_asympNonnegSubrank_of_lower {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A) :
    ((diagSupp A).card : ℝ) ≤ asympNonnegSubrank (toNonnegMatrix A hA) := by
  have hcard : (diagSupp A).card = (diagSupp Aᵀ).card := by
    let e : Fin (min m n) ≃ Fin (min n m) := finCongr (Nat.min_comm m n)
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_diagSupp_iff, Matrix.transpose_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [mem_diagSupp_iff, Matrix.transpose_apply] at hj ⊢
      exact hj
  rw [hcard, ← asympNonnegSubrank_transpose hA]
  exact diagSupp_card_le_asympNonnegSubrank hA.transpose
    ((isRectUpperTriangular_transpose_iff A).mpr htri)

end TriangularSubrank

/-! ### 5. Corollary: Spectral Collapse for Full-Diagonal Triangular Matrices -/

section Corollary

/-- Every spectral point `φ ∈ 𝐗(𝕄₊, ≤₊)` evaluates to `min m n` on any entrywise nonnegative
`IsRectUpperTriangular` matrix with all diagonal entries nonzero (Corollary, lines 988–994). -/
theorem spectralPoint_eq_min_of_isRectUpperTriangular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0)
    (φ : Order.AsymptoticSpectrum NonnegMatrixQuot) :
    (φ (toQuot (toNonnegMatrix A hA)) : ℝ) = (min m n : ℝ) := by
  let A₀ := toNonnegMatrix A hA
  have hlow : (min m n : ℝ) ≤ asympNonnegSubrank A₀ := by
    have hcard : ((diagSupp A).card : ℝ) = (min m n : ℝ) := by
      exact_mod_cast diagSupp_card_eq_of_diag_ne_zero hdiag
    rw [← hcard]
    exact diagSupp_card_le_asympNonnegSubrank hA htri
  have hup : asympNonnegRank A₀ ≤ (min m n : ℝ) := by
    have h1 := asympNonnegRank_le_nonnegRank A₀
    have h2 : (nonnegRank A : ℝ) ≤ (min m n : ℝ) := by
      exact_mod_cast le_min (nonnegRank_le_rows hA) (nonnegRank_le_cols hA)
    exact h1.trans h2
  have hduality := nonnegMatrix_spectral_duality A₀
  have hφ_ge : asympNonnegSubrank A₀ ≤ (φ (toQuot A₀) : ℝ) := hduality.2.2 ⟨φ, rfl⟩
  have hφ_le : (φ (toQuot A₀) : ℝ) ≤ asympNonnegRank A₀ := hduality.1.2 ⟨φ, rfl⟩
  linarith

/-- Every spectral point `φ ∈ 𝐗(𝕄₊, ≤₊)` evaluates to `min m n` on any entrywise nonnegative
`IsRectLowerTriangular` matrix with all diagonal entries nonzero. -/
theorem spectralPoint_eq_min_of_isRectLowerTriangular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0)
    (φ : Order.AsymptoticSpectrum NonnegMatrixQuot) :
    (φ (toQuot (toNonnegMatrix A hA)) : ℝ) = (min m n : ℝ) := by
  let A₀ := toNonnegMatrix A hA
  have hlow : (min m n : ℝ) ≤ asympNonnegSubrank A₀ := by
    have hcard : ((diagSupp A).card : ℝ) = (min m n : ℝ) := by
      exact_mod_cast diagSupp_card_eq_of_diag_ne_zero hdiag
    rw [← hcard]
    exact diagSupp_card_le_asympNonnegSubrank_of_lower hA htri
  have hup : asympNonnegRank A₀ ≤ (min m n : ℝ) := by
    have h1 := asympNonnegRank_le_nonnegRank A₀
    have h2 : (nonnegRank A : ℝ) ≤ (min m n : ℝ) := by
      exact_mod_cast le_min (nonnegRank_le_rows hA) (nonnegRank_le_cols hA)
    exact h1.trans h2
  have hduality := nonnegMatrix_spectral_duality A₀
  have hφ_ge : asympNonnegSubrank A₀ ≤ (φ (toQuot A₀) : ℝ) := hduality.2.2 ⟨φ, rfl⟩
  have hφ_le : (φ (toQuot A₀) : ℝ) ≤ asympNonnegRank A₀ := hduality.1.2 ⟨φ, rfl⟩
  linarith

/-- `R̃_+(A) = min m n` for an entrywise nonnegative `IsRectUpperTriangular` matrix with nonzero
diagonal. -/
theorem asympNonnegRank_eq_min_of_isRectUpperTriangular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    asympNonnegRank (toNonnegMatrix A hA) = (min m n : ℝ) := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := (nonnegMatrix_spectral_duality (toNonnegMatrix A hA)).1
  rw [← hφ]
  exact spectralPoint_eq_min_of_isRectUpperTriangular hA htri hdiag φ

/-- `Q̃_+(A) = min m n` for an entrywise nonnegative `IsRectUpperTriangular` matrix with nonzero
diagonal. -/
theorem asympNonnegSubrank_eq_min_of_isRectUpperTriangular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    asympNonnegSubrank (toNonnegMatrix A hA) = (min m n : ℝ) := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := (nonnegMatrix_spectral_duality (toNonnegMatrix A hA)).2
  rw [← hφ]
  exact spectralPoint_eq_min_of_isRectUpperTriangular hA htri hdiag φ

/-- `rank(A) = min m n` for an entrywise nonnegative `IsRectUpperTriangular` matrix with nonzero
diagonal. -/
theorem rank_eq_min_of_isRectUpperTriangular_diag_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    A.rank = min m n := by
  have h := spectralPoint_eq_min_of_isRectUpperTriangular hA htri hdiag rankSpectralPoint
  rw [rankSpectralPoint_toQuot_real] at h
  exact_mod_cast h

/-- `R̃_+(A) = min m n` for an entrywise nonnegative `IsRectLowerTriangular` matrix with nonzero
diagonal. -/
theorem asympNonnegRank_eq_min_of_isRectLowerTriangular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    asympNonnegRank (toNonnegMatrix A hA) = (min m n : ℝ) := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := (nonnegMatrix_spectral_duality (toNonnegMatrix A hA)).1
  rw [← hφ]
  exact spectralPoint_eq_min_of_isRectLowerTriangular hA htri hdiag φ

/-- `Q̃_+(A) = min m n` for an entrywise nonnegative `IsRectLowerTriangular` matrix with nonzero
diagonal. -/
theorem asympNonnegSubrank_eq_min_of_isRectLowerTriangular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    asympNonnegSubrank (toNonnegMatrix A hA) = (min m n : ℝ) := by
  obtain ⟨⟨φ, hφ⟩, -⟩ := (nonnegMatrix_spectral_duality (toNonnegMatrix A hA)).2
  rw [← hφ]
  exact spectralPoint_eq_min_of_isRectLowerTriangular hA htri hdiag φ

/-- `rank(A) = min m n` for an entrywise nonnegative `IsRectLowerTriangular` matrix with nonzero
diagonal. -/
theorem rank_eq_min_of_isRectLowerTriangular_diag_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    A.rank = min m n := by
  have h := spectralPoint_eq_min_of_isRectLowerTriangular hA htri hdiag rankSpectralPoint
  rw [rankSpectralPoint_toQuot_real] at h
  exact_mod_cast h

end Corollary

/-! ### 6. Subsemiring Generated by Triangular Matrices and Singleton Spectrum -/

section TriangularSubsemiring

/-- The subsemiring `T ⊆ 𝕄₊` generated under `⊕` and `⊗` by nonnegative triangular matrices
`A` satisfying `A i j = 0` for `i > j` (`IsRectUpperTriangular`) with all diagonal entries
nonzero (Section 4.3, line 978 of `arXiv:2308.07187v3`). -/
def rectUpperTriangularSubsemiring : Subsemiring NonnegMatrixQuot :=
  Subsemiring.closure
    { x | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.IsEntrywiseNonneg),
      IsRectUpperTriangular A ∧
        (∀ i : Fin (min m n),
          A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) ∧
        x = toQuot (toNonnegMatrix A hA) }

/-- The subsemiring of `𝕄₊` generated under `⊕` and `⊗` by nonnegative `IsRectLowerTriangular`
matrices (`A i j = 0` for `i < j`) with all diagonal entries nonzero. -/
def rectLowerTriangularSubsemiring : Subsemiring NonnegMatrixQuot :=
  Subsemiring.closure
    { x | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.IsEntrywiseNonneg),
      IsRectLowerTriangular A ∧
        (∀ i : Fin (min m n),
          A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) ∧
        x = toQuot (toNonnegMatrix A hA) }

/-- Every entrywise nonnegative `IsRectUpperTriangular` matrix with nonzero diagonal belongs to
`rectUpperTriangularSubsemiring`. -/
theorem toQuot_mem_rectUpperTriangularSubsemiring {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    toQuot (toNonnegMatrix A hA) ∈ rectUpperTriangularSubsemiring :=
  Subsemiring.subset_closure ⟨m, n, A, hA, htri, hdiag, rfl⟩

/-- Every entrywise nonnegative `IsRectLowerTriangular` matrix with nonzero diagonal belongs to
`rectLowerTriangularSubsemiring`. -/
theorem toQuot_mem_rectLowerTriangularSubsemiring {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0) :
    toQuot (toNonnegMatrix A hA) ∈ rectLowerTriangularSubsemiring :=
  Subsemiring.subset_closure ⟨m, n, A, hA, htri, hdiag, rfl⟩

/-- Restriction of a spectral point on `NonnegMatrixQuot` to any subsemiring `T`. -/
def restrictSpectralPoint (T : Subsemiring NonnegMatrixQuot)
    (φ : Order.AsymptoticSpectrum NonnegMatrixQuot) : Order.AsymptoticSpectrum ↥T where
  toRingHom := φ.toRingHom.comp T.subtype
  monotone' _ _ hxy := φ.mono hxy

private lemma multinomial_le_toQuot_kronPow_of_isRectLowerTriangular {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (k : ℕ) :
    ((Nat.multinomial (diagSupp Aᵀ) (fun _ ↦ k) : ℕ) : NonnegMatrixQuot) ≤
      (toQuot (toNonnegMatrix A hA)) ^ (k * (diagSupp Aᵀ).card) := by
  have hT := multinomial_le_toQuot_kronPow_of_isRectUpperTriangular hA.transpose
    ((isRectUpperTriangular_transpose_iff A).mpr htri) k
  have hsub :
      Order.semiringSubrank ((toQuot (toNonnegMatrix Aᵀ hA.transpose)) ^
        (k * (diagSupp Aᵀ).card)) =
        Order.semiringSubrank ((toQuot (toNonnegMatrix A hA)) ^ (k * (diagSupp Aᵀ).card)) := by
    rw [← toQuot_kronPow, ← toQuot_kronPow, semiringSubrank_toQuot, semiringSubrank_toQuot]
    have hcong :=
      (kronPow_transpose_cong (toNonnegMatrix A hA) (k * (diagSupp Aᵀ).card)).nonnegSubrank_eq
    simpa [nonnegSubrank_transpose
      ((toNonnegMatrix A hA).kronPow (k * (diagSupp Aᵀ).card)).nonneg] using hcong.symm
  exact Order.le_semiringSubrank_iff.mp (hsub ▸ Order.le_semiringSubrank_iff.mpr hT)

private lemma generator_eval_eq_min {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {T : Subsemiring NonnegMatrixQuot}
    (hx : toQuot (toNonnegMatrix A hA) ∈ T)
    {α : Type*} (V : Finset α) (hV_card : V.card = min m n)
    (hmult : ∀ k : ℕ, 1 ≤ k →
      ((Nat.multinomial V (fun _ ↦ k) : ℕ) : NonnegMatrixQuot) ≤
        (toQuot (toNonnegMatrix A hA)) ^ (k * V.card))
    (φ : Order.AsymptoticSpectrum ↥T) :
    (φ ⟨toQuot (toNonnegMatrix A hA), hx⟩ : ℝ) = (min m n : ℝ) := by
  let A₀ : NonnegMatrix := toNonnegMatrix A hA
  let g : ↥T := ⟨toQuot A₀, hx⟩
  have hup : (φ g : ℝ) ≤ ((min m n : ℕ) : ℝ) := by
    have hrank_le : toQuot A₀ ≤ ((min m n : ℕ) : NonnegMatrixQuot) := by
      rw [← toQuot_idMat, toQuot_le_toQuot_iff]
      exact (nonnegRank_le_iff_nonnegMatrixLe hA).mp
        (le_min (nonnegRank_le_rows hA) (nonnegRank_le_cols hA))
    have hle_T : g ≤ ((min m n : ℕ) : ↥T) := by
      change toQuot A₀ ≤ ((min m n : ℕ) : NonnegMatrixQuot)
      exact hrank_le
    simpa [Order.AsymptoticSpectrum.map_natCast] using φ.toRealHom_mono hle_T
  rcases Nat.eq_zero_or_pos (min m n) with h0 | hd_pos
  · have hA0 : toQuot A₀ = 0 := by
      rw [toQuot_eq_zero_iff]
      ext i j
      rcases Nat.min_eq_zero_iff.mp h0 with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    have hg0 : g = 0 := Subtype.ext hA0
    have hφ0 : (φ g : ℝ) = 0 := by rw [hg0]; simp
    have hmin0 : (min m n : ℝ) = 0 := by
      rw [← Nat.cast_min (α := ℝ) m n, h0, Nat.cast_zero]
    exact hφ0.trans hmin0.symm
  · have hV_pos : 0 < V.card := hV_card ▸ hd_pos
    have hbound : ∀ k : ℕ, 1 ≤ k →
        (Nat.multinomial V (fun _ ↦ k) : ℝ) ^ (((k * V.card : ℕ) : ℝ)⁻¹) ≤ (φ g : ℝ) := by
      intro k hk
      have hle_T : ((Nat.multinomial V (fun _ ↦ k) : ℕ) : ↥T) ≤ g ^ (k * V.card) := by
        change ((Nat.multinomial V (fun _ ↦ k) : ℕ) : NonnegMatrixQuot) ≤
          (toQuot A₀) ^ (k * V.card)
        exact hmult k hk
      have hmono := φ.toRealHom_mono hle_T
      simp only [Order.AsymptoticSpectrum.map_natCast, NNReal.coe_natCast,
        Order.AsymptoticSpectrum.map_pow, NNReal.coe_pow] at hmono
      have hkd_pos : (0 : ℝ) < (k * V.card : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hk hV_pos)
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hmono (inv_nonneg.mpr hkd_pos.le)
      have hrpow_rhs :
          ((φ g : ℝ) ^ (k * V.card)) ^ (((k * V.card : ℕ) : ℝ)⁻¹) = (φ g : ℝ) := by
        rw [← Real.rpow_natCast (φ g : ℝ) (k * V.card),
          ← Real.rpow_mul (φ.toRealHom_nonneg g), mul_inv_cancel₀ hkd_pos.ne', Real.rpow_one]
      exact hrpow.trans_eq hrpow_rhs
    have hlow : ((min m n : ℕ) : ℝ) ≤ (φ g : ℝ) := by
      rw [← hV_card]
      exact le_of_tendsto (tendsto_central_multinomial_rpow V hV_pos)
        (eventually_atTop.2 ⟨1, hbound⟩)
    have hEq : (φ g : ℝ) = ((min m n : ℕ) : ℝ) := le_antisymm hup hlow
    exact hEq.trans (Nat.cast_min m n)

/-- Every spectral point `φ ∈ 𝐗(T, ≤₊)` on `rectUpperTriangularSubsemiring` evaluates to
`min m n` on every generator `A`. -/
theorem spectralPoint_rectUpperTriangularSubsemiring_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectUpperTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0)
    (φ : Order.AsymptoticSpectrum ↥rectUpperTriangularSubsemiring) :
    (φ ⟨toQuot (toNonnegMatrix A hA),
      toQuot_mem_rectUpperTriangularSubsemiring hA htri hdiag⟩ : ℝ) = (min m n : ℝ) :=
  generator_eval_eq_min hA (toQuot_mem_rectUpperTriangularSubsemiring hA htri hdiag)
    (diagSupp A) (diagSupp_card_eq_of_diag_ne_zero hdiag)
    (fun k _ ↦ multinomial_le_toQuot_kronPow_of_isRectUpperTriangular hA htri k) φ

/-- Every spectral point `φ ∈ 𝐗(T, ≤₊)` on `rectLowerTriangularSubsemiring` evaluates to
`min m n` on every generator `A`. -/
theorem spectralPoint_rectLowerTriangularSubsemiring_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (htri : IsRectLowerTriangular A)
    (hdiag : ∀ i : Fin (min m n),
      A (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i) ≠ 0)
    (φ : Order.AsymptoticSpectrum ↥rectLowerTriangularSubsemiring) :
    (φ ⟨toQuot (toNonnegMatrix A hA),
      toQuot_mem_rectLowerTriangularSubsemiring hA htri hdiag⟩ : ℝ) = (min m n : ℝ) := by
  have hdiagT : ∀ i : Fin (min n m),
      Aᵀ (Fin.castLE (min_le_left n m) i) (Fin.castLE (min_le_right n m) i) ≠ 0 := by
    intro i
    let j : Fin (min m n) := finCongr (Nat.min_comm n m) i
    have h1 : Fin.castLE (min_le_right n m) i = Fin.castLE (min_le_left m n) j := Fin.ext rfl
    have h2 : Fin.castLE (min_le_left n m) i = Fin.castLE (min_le_right m n) j := Fin.ext rfl
    rw [Matrix.transpose_apply, h1, h2]
    exact hdiag j
  exact generator_eval_eq_min hA (toQuot_mem_rectLowerTriangularSubsemiring hA htri hdiag)
    (diagSupp Aᵀ) ((diagSupp_card_eq_of_diag_ne_zero hdiagT).trans (Nat.min_comm n m))
    (fun k _ ↦ multinomial_le_toQuot_kronPow_of_isRectLowerTriangular hA htri k) φ

/-- The asymptotic spectrum of `rectUpperTriangularSubsemiring` is nonempty. -/
theorem nonempty_asymptoticSpectrum_rectUpperTriangularSubsemiring :
    Nonempty (Order.AsymptoticSpectrum ↥rectUpperTriangularSubsemiring) :=
  ⟨restrictSpectralPoint rectUpperTriangularSubsemiring rankSpectralPoint⟩

/-- The asymptotic spectrum of `rectUpperTriangularSubsemiring` contains at most one point. -/
theorem subsingleton_asymptoticSpectrum_rectUpperTriangularSubsemiring :
    Subsingleton (Order.AsymptoticSpectrum ↥rectUpperTriangularSubsemiring) := by
  refine ⟨fun φ ψ ↦ Order.AsymptoticSpectrum.ext fun x ↦ ?_⟩
  rcases x with ⟨x, hx⟩
  induction hx using Subsemiring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨m, n, A, hA, htri, hdiag, rfl⟩
    apply NNReal.eq
    rw [spectralPoint_rectUpperTriangularSubsemiring_eq hA htri hdiag φ,
      spectralPoint_rectUpperTriangularSubsemiring_eq hA htri hdiag ψ]
  | zero =>
    change φ 0 = ψ 0
    simp
  | one =>
    change φ 1 = ψ 1
    simp
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    change φ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = ψ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)
    simp only [Order.AsymptoticSpectrum.map_add, ih₁, ih₂]
  | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    change φ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = ψ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)
    simp only [Order.AsymptoticSpectrum.map_mul, ih₁, ih₂]

/-- The asymptotic spectrum `𝐗(T, ≤₊)` of `rectUpperTriangularSubsemiring` (`main.tex`, line 978)
contains a unique point. -/
theorem existsUnique_asymptoticSpectrum_rectUpperTriangularSubsemiring :
    ∃! _φ : Order.AsymptoticSpectrum ↥rectUpperTriangularSubsemiring, True := by
  obtain ⟨φ₀⟩ := nonempty_asymptoticSpectrum_rectUpperTriangularSubsemiring
  exact ⟨φ₀, trivial, fun φ _ ↦
    subsingleton_asymptoticSpectrum_rectUpperTriangularSubsemiring.elim φ φ₀⟩

/-- The asymptotic spectrum of `rectLowerTriangularSubsemiring` is nonempty. -/
theorem nonempty_asymptoticSpectrum_rectLowerTriangularSubsemiring :
    Nonempty (Order.AsymptoticSpectrum ↥rectLowerTriangularSubsemiring) :=
  ⟨restrictSpectralPoint rectLowerTriangularSubsemiring rankSpectralPoint⟩

/-- The asymptotic spectrum of `rectLowerTriangularSubsemiring` contains at most one point. -/
theorem subsingleton_asymptoticSpectrum_rectLowerTriangularSubsemiring :
    Subsingleton (Order.AsymptoticSpectrum ↥rectLowerTriangularSubsemiring) := by
  refine ⟨fun φ ψ ↦ Order.AsymptoticSpectrum.ext fun x ↦ ?_⟩
  rcases x with ⟨x, hx⟩
  induction hx using Subsemiring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨m, n, A, hA, htri, hdiag, rfl⟩
    apply NNReal.eq
    rw [spectralPoint_rectLowerTriangularSubsemiring_eq hA htri hdiag φ,
      spectralPoint_rectLowerTriangularSubsemiring_eq hA htri hdiag ψ]
  | zero =>
    change φ 0 = ψ 0
    simp
  | one =>
    change φ 1 = ψ 1
    simp
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    change φ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = ψ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)
    simp only [Order.AsymptoticSpectrum.map_add, ih₁, ih₂]
  | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    change φ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = ψ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)
    simp only [Order.AsymptoticSpectrum.map_mul, ih₁, ih₂]

/-- The asymptotic spectrum `𝐗(T, ≤₊)` of `rectLowerTriangularSubsemiring` contains a unique
point. -/
theorem existsUnique_asymptoticSpectrum_rectLowerTriangularSubsemiring :
    ∃! _φ : Order.AsymptoticSpectrum ↥rectLowerTriangularSubsemiring, True := by
  obtain ⟨φ₀⟩ := nonempty_asymptoticSpectrum_rectLowerTriangularSubsemiring
  exact ⟨φ₀, trivial, fun φ _ ↦
    subsingleton_asymptoticSpectrum_rectLowerTriangularSubsemiring.elim φ φ₀⟩

end TriangularSubsemiring

end Papers.arxiv_2308_07187
