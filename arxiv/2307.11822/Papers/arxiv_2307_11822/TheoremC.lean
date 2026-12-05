module

/- Source paper attribution (adapted work):
   Adapted from: Projesh Nath Choudhury and Shivangi Yadav, "Sign regular matrices and variation
   diminution: Single-vector tests and characterizations, following Schoenberg, Gantmacher-Krein,
   and Motzkin", arXiv:2307.11822, https://arxiv.org/abs/2307.11822,
   https://doi.org/10.1090/proc/17026. Copyright (c) 2023-2024 Projesh Nath Choudhury and
   Shivangi Yadav, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SignRegularity.Basic
public import PaperLib.Analysis.SignRegularity.SignVariations

import PaperLib.Analysis.SignRegularity.Order

/-!
# Variation-Diminishing and Single-Vector Characterizations of Sign-Regular Matrices

Characterization of real sign-regular matrices with a prescribed sign pattern `ε` by weak
variation diminution with endpoint sign preservation and by single-vector adjugate tests on every
square submatrix, following Choudhury and Yadav (`arXiv:2307.11822`).

## Main declarations

* `Matrix.IsPosAlternating`, `Matrix.isPosAlternating_def`: strictly alternating sign vectors
  `α : Fin k → ℝ` satisfying `0 < (-1) ^ j * α j` for every `j`.
* `Matrix.HasWeakVariationDiminutionWith`, `Matrix.hasWeakVariationDiminutionWith_def`: weak
  variation diminution `S⁻(A x) ≤ S⁻(x)` together with endpoint sign scaling by `ε_r * ε_{r + 1}`
  when `A x ≠ 0` and `S⁻(A x) = S⁻(x) = r < min m n`.
* `Matrix.HasWeakSingleVectorTestAt`, `Matrix.hasWeakSingleVectorTestAt_def`: the single-vector
  weak variation-diminution and endpoint-sign test for a square submatrix `A_k` at
  `y = adj(A_k) α`.
* `Matrix.hasWeakVariationDiminutionWith_of_isSignRegularWith`: `(1) → (2)` via Gantmacher–Krein
  density of strictly sign-regular matrices and Pinkus semicontinuity of sign variations.
* `Matrix.isSignRegularWith_of_hasWeakVariationDiminutionWith`: direct `(2) → (1)` by induction on
  minor order via Cramer's rule.
* `Matrix.hasWeakSingleVectorTestAt_submatrix_of_hasWeakVariationDiminutionWith`: stronger
  `(2) → (3)` holding for arbitrary vectors on arbitrary square submatrices.
* `Matrix.isSignRegularWith_of_submatrix_single_vector_test`: `(3) → (1)` by induction on minor
  order using the non-strict adjugate checkerboard sign bound.
* `Matrix.isSignRegularWith_tfae`, `Matrix.isSignRegularWith_tfae_forall`,
  `Matrix.isSignRegularWith_tfae_exists`: the three-way equivalence characterizing real
  `SR(ε)` matrices.
* `Matrix.exists_singular_signRegularWith_alt_tfae_finThree`: concrete `3 × 3` singular witness
  in `SR(1, -1, 1)` (neither strictly sign-regular nor totally nonnegative) realizing all three
  equivalent conditions simultaneously.

## Source correspondence

* `SSR-VD-v7.tex`:
  - `\label{VD_SRE}` -> `Matrix.IsPosAlternating`, `Matrix.HasWeakVariationDiminutionWith`,
    `Matrix.HasWeakSingleVectorTestAt`,
    `Matrix.hasWeakVariationDiminutionWith_of_isSignRegularWith`,
    `Matrix.isSignRegularWith_of_hasWeakVariationDiminutionWith`,
    `Matrix.hasWeakSingleVectorTestAt_submatrix_of_hasWeakVariationDiminutionWith`,
    `Matrix.isSignRegularWith_of_submatrix_single_vector_test`, `Matrix.isSignRegularWith_tfae`,
    `Matrix.isSignRegularWith_tfae_forall`, `Matrix.isSignRegularWith_tfae_exists`.
  - `\label{sec_VDSR}` -> density/semicontinuity `(1) → (2)`, direct `(2) → (1)`, strengthened
    `(2) → (3)`, and inductive `(3) → (1)` proofs.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2307_11822

open Matrix

/-! ### 1. Definitions -/

/-- A vector `α : Fin k → ℝ` is **strictly alternating** (in the positive alternating orthant)
if `0 < (-1) ^ j * α j` for every `j : Fin k`. -/
def IsPosAlternating {k : ℕ} (α : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, 0 < (-1 : ℝ) ^ j.1 * α j

theorem isPosAlternating_def {k : ℕ} (α : Fin k → ℝ) :
    IsPosAlternating α ↔ ∀ j : Fin k, 0 < (-1 : ℝ) ^ j.1 * α j :=
  Iff.rfl

/-- `A : Matrix (Fin m) (Fin n) ℝ` satisfies **weak variation diminution with sign pattern `ε`**
if for every `x : Fin n → ℝ`, `weakSignChanges (A *ᵥ x) ≤ weakSignChanges x`, and whenever
`A *ᵥ x ≠ 0` and `weakSignChanges (A *ᵥ x) = weakSignChanges x = r < min m n`, the first and
last nonzero signs of `A *ᵥ x` equal `ε_r * ε_{r + 1}` (with `ε_0 := 1`) times those of `x`. -/
def HasWeakVariationDiminutionWith (ε : ℕ → ℤˣ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ,
    weakSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
      (A *ᵥ x ≠ 0 → weakSignChanges (A *ᵥ x) = weakSignChanges x →
        weakSignChanges x < min m n →
        firstNonzeroSign (A *ᵥ x) =
          SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
            ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x ∧
        lastNonzeroSign (A *ᵥ x) =
          SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
            ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * lastNonzeroSign x)

theorem hasWeakVariationDiminutionWith_def (ε : ℕ → ℤˣ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasWeakVariationDiminutionWith ε A ↔
      ∀ x : Fin n → ℝ,
        weakSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
          (A *ᵥ x ≠ 0 → weakSignChanges (A *ᵥ x) = weakSignChanges x →
            weakSignChanges x < min m n →
            firstNonzeroSign (A *ᵥ x) =
              SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
                ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x ∧
            lastNonzeroSign (A *ᵥ x) =
              SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
                ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * lastNonzeroSign x) :=
  Iff.rfl

/-- Single-vector weak variation-diminution test for a `k × k` real matrix `A_k` with sign pattern
`ε` at test vector `α : Fin k → ℝ`, evaluated on `y := A_k.adjugate *ᵥ α`. -/
def HasWeakSingleVectorTestAt (ε : ℕ → ℤˣ) {k : ℕ} (A_k : Matrix (Fin k) (Fin k) ℝ)
    (α : Fin k → ℝ) : Prop :=
  let y := A_k.adjugate *ᵥ α
  weakSignChanges (A_k *ᵥ y) ≤ weakSignChanges y ∧
    (A_k *ᵥ y ≠ 0 → weakSignChanges (A_k *ᵥ y) = weakSignChanges y →
      weakSignChanges y < k →
      firstNonzeroSign (A_k *ᵥ y) =
        SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
          ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * firstNonzeroSign y ∧
      lastNonzeroSign (A_k *ᵥ y) =
        SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
          ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * lastNonzeroSign y)

theorem hasWeakSingleVectorTestAt_def (ε : ℕ → ℤˣ) {k : ℕ} (A_k : Matrix (Fin k) (Fin k) ℝ)
    (α : Fin k → ℝ) :
    HasWeakSingleVectorTestAt ε A_k α ↔
      let y := A_k.adjugate *ᵥ α
      weakSignChanges (A_k *ᵥ y) ≤ weakSignChanges y ∧
        (A_k *ᵥ y ≠ 0 → weakSignChanges (A_k *ᵥ y) = weakSignChanges y →
          weakSignChanges y < k →
          firstNonzeroSign (A_k *ᵥ y) =
            SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
              ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * firstNonzeroSign y ∧
          lastNonzeroSign (A_k *ᵥ y) =
            SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
              ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * lastNonzeroSign y) :=
  Iff.rfl

/-! ### 2. Private algebraic, sign, and SSR variation-diminution helpers -/

section PrivateHelpers

private lemma sign_unitsInt_mul_self_thmC (u : ℤˣ) :
    SignType.sign (u : ℤ) * SignType.sign (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma unitsInt_real_mul_self (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma sign_eq_unitsInt_of_mul_pos {u : ℤˣ} {a : ℝ} (h : 0 < (u : ℝ) * a) :
    SignType.sign a = SignType.sign (u : ℤ) := by
  have h1 : SignType.sign ((u : ℝ) * a) = 1 := sign_pos h
  rw [sign_mul, sign_intCast] at h1
  calc SignType.sign a
      = (SignType.sign (u : ℤ) * SignType.sign (u : ℤ)) * SignType.sign a := by
        rw [sign_unitsInt_mul_self_thmC, one_mul]
    _ = SignType.sign (u : ℤ) * (SignType.sign (u : ℤ) * SignType.sign a) := mul_assoc _ _ _
    _ = SignType.sign (u : ℤ) := by rw [h1, mul_one]

private lemma mul_pos_of_sign_eq_unitsInt {u : ℤˣ} {a : ℝ}
    (h : SignType.sign a = SignType.sign (u : ℤ)) : 0 < (u : ℝ) * a := by
  rw [← sign_eq_one_iff, sign_mul, sign_intCast, h, sign_unitsInt_mul_self_thmC]

private lemma neg_one_pow_real_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

/-- Column-compressed block matrix `Y` attached to a sign-block partition `(σ, s)` of `x`. -/
private def blockMatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin (r + 2) → ℕ) (x : Fin n → ℝ) : Matrix (Fin m) (Fin (r + 1)) ℝ :=
  Matrix.of fun i b ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s b.castSucc ≤ k.1 ∧ k.1 < s b.succ),
      |x k| * A i k

private lemma mulVec_eq_blockMatrix_mulVec {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (σ : ℤˣ) (s : Fin (r + 2) → ℕ)
    (hs_mono : StrictMono s) (hs0 : s 0 = 0) (hslast : s (Fin.last (r + 1)) = n)
    (hsign : ∀ b : Fin (r + 1), ∀ k : Fin n,
      s b.castSucc ≤ k.1 → k.1 < s b.succ → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * x k) :
    A *ᵥ x = blockMatrix A s x *ᵥ fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1 := by
  ext i
  simp only [mulVec, dotProduct, blockMatrix, Matrix.of_apply, Finset.sum_mul]
  let B : Fin (r + 1) → Finset (Fin n) := fun b ↦
    Finset.univ.filter fun k : Fin n ↦ s b.castSucc ≤ k.1 ∧ k.1 < s b.succ
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (r + 1)))) B := by
    intro a _ b _ hab
    change Disjoint (B a) (B b)
    rw [Finset.disjoint_left]
    intro k hka hkb
    obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp hka).2
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hkb).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : s a.succ ≤ s b.castSucc := hs_mono.monotone (show a.succ ≤ b.castSucc by
        change a.1 + 1 ≤ b.1; exact hlt)
      omega
    · have hle : s b.succ ≤ s a.castSucc := hs_mono.monotone (show b.succ ≤ a.castSucc by
        change b.1 + 1 ≤ a.1; exact hgt)
      omega
  have hcover : (Finset.univ : Finset (Fin (r + 1))).biUnion B = Finset.univ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, B, Finset.mem_filter]
    have hT : (Finset.univ.filter fun b : Fin (r + 1) ↦ s b.castSucc ≤ k.1).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Fin.castSucc_zero, hs0]; exact Nat.zero_le _⟩⟩
    let b := (Finset.univ.filter fun b : Fin (r + 1) ↦ s b.castSucc ≤ k.1).max' hT
    have hb_le : s b.castSucc ≤ k.1 := (Finset.mem_filter.mp (Finset.max'_mem _ hT)).2
    refine ⟨b, hb_le, ?_⟩
    by_cases hlast : b.1 = r
    · have hsucc : b.succ = Fin.last (r + 1) := Fin.ext (by simp [hlast])
      rw [hsucc, hslast]; exact k.2
    · have hlt : b.1 + 1 < r + 1 := by omega
      let b' : Fin (r + 1) := ⟨b.1 + 1, hlt⟩
      by_contra hge
      push Not at hge
      have hmem : b' ∈ Finset.univ.filter (fun c : Fin (r + 1) ↦ s c.castSucc ≤ k.1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcast : b'.castSucc = b.succ := Fin.ext rfl
        rwa [hcast]
      have hle := Finset.le_max' _ b' hmem
      change b.1 + 1 ≤ b.1 at hle; omega
  have hterm : ∀ (b : Fin (r + 1)) (k : Fin n), k ∈ B b →
      |x k| * A i k * ((σ : ℝ) * (-1 : ℝ) ^ b.1) = A i k * x k := fun b k hk ↦ by
    obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
    have hnn := hsign b k hk1 hk2
    have habs : |x k| = (σ : ℝ) * (-1 : ℝ) ^ b.1 * x k := by
      have habs_mul : |(σ : ℝ) * (-1 : ℝ) ^ b.1 * x k| = |x k| := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        rcases Int.units_eq_one_or σ with hσ | hσ <;> simp [hσ]
      rw [← habs_mul, abs_of_nonneg hnn]
    rw [habs]
    calc (σ : ℝ) * (-1 : ℝ) ^ b.1 * x k * A i k * ((σ : ℝ) * (-1 : ℝ) ^ b.1)
        = ((σ : ℝ) * (σ : ℝ)) * ((-1 : ℝ) ^ b.1 * (-1 : ℝ) ^ b.1) * (A i k * x k) := by ring
      _ = A i k * x k := by rw [unitsInt_real_mul_self, neg_one_pow_real_mul_self, one_mul, one_mul]
  calc ∑ k : Fin n, A i k * x k
      = ∑ k ∈ (Finset.univ : Finset (Fin (r + 1))).biUnion B, A i k * x k := by rw [hcover]
    _ = ∑ b : Fin (r + 1), ∑ k ∈ B b, A i k * x k := Finset.sum_biUnion hdisj
    _ = ∑ b : Fin (r + 1), ∑ k ∈ B b, |x k| * A i k * ((σ : ℝ) * (-1 : ℝ) ^ b.1) :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k hk ↦ (hterm b k hk).symm

private lemma det_submatrix_blockMatrix {m n r k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin (r + 2) → ℕ) (x : Fin n → ℝ) (rows : Fin k → Fin m) (cols : Fin k → Fin (r + 1)) :
    ((blockMatrix A s x).submatrix rows cols).det =
      ∑ f : ∀ a : Fin k, {t : Fin n // s (cols a).castSucc ≤ t.1 ∧ t.1 < s (cols a).succ},
        (∏ a : Fin k, |x (f a).1|) * (A.submatrix rows (fun a ↦ (f a).1)).det := by
  let B : Fin (r + 1) → Finset (Fin n) := fun b ↦
    Finset.univ.filter fun t : Fin n ↦ s b.castSucc ≤ t.1 ∧ t.1 < s b.succ
  let T : Fin k → Type := fun a ↦
    {t : Fin n // s (cols a).castSucc ≤ t.1 ∧ t.1 < s (cols a).succ}
  rw [← Matrix.det_transpose]
  have hT : ((blockMatrix A s x).submatrix rows cols)ᵀ =
      Matrix.of fun a : Fin k ↦
        ∑ t ∈ B (cols a), |x t| • fun i : Fin k ↦ A (rows i) t := by
    ext a i
    simp [blockMatrix, B]
  rw [hT]
  change (Matrix.detRowAlternating (n := Fin k) (R := ℝ)).toMultilinearMap
    (fun a : Fin k ↦ ∑ t ∈ B (cols a), |x t| • fun i : Fin k ↦ A (rows i) t) = _
  rw [MultilinearMap.map_sum_finset]
  let e : (∀ a : Fin k, T a) ≃ {f : Fin k → Fin n // f ∈ Fintype.piFinset (fun a ↦ B (cols a))} :=
    { toFun := fun f ↦ ⟨fun a ↦ (f a).1, Fintype.mem_piFinset.mpr fun a ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f a).2⟩⟩
      invFun := fun g a ↦ ⟨g.1 a, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp g.2 a)).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_attach (Fintype.piFinset fun a ↦ B (cols a))]
  refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
  dsimp only [e, Equiv.coe_fn_mk]
  rw [MultilinearMap.map_smul_univ]
  congr 1
  change (A.submatrix rows (fun a ↦ (f a).1)).det =
    (Matrix.of fun a i : Fin k ↦ A (rows i) (f a).1).det
  rw [← Matrix.det_transpose]
  rfl

private lemma blockMatrix_isStrictlySignRegularWith {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    {x : Fin n → ℝ} {s : Fin (r + 2) → ℕ} (hs_mono : StrictMono s)
    (hnz : ∀ b : Fin (r + 1), ∃ k : Fin n, s b.castSucc ≤ k.1 ∧ k.1 < s b.succ ∧ x k ≠ 0) :
    (blockMatrix A s x).IsStrictlySignRegularWith ε := by
  intro k hk rows cols hrows hcols
  rw [det_submatrix_blockMatrix, Finset.mul_sum]
  have hmono : ∀ (f : ∀ a : Fin k, {t : Fin n //
      s (cols a).castSucc ≤ t.1 ∧ t.1 < s (cols a).succ}),
      StrictMono (fun a ↦ (f a).1) := fun f a b hab ↦ by
    have hlt : cols a < cols b := hcols hab
    have hle : s (cols a).succ ≤ s (cols b).castSucc := hs_mono.monotone
      (show (cols a).succ ≤ (cols b).castSucc by change (cols a).1 + 1 ≤ (cols b).1; exact hlt)
    exact Nat.lt_of_lt_of_le (f a).2.2 (hle.trans (f b).2.1)
  choose g hg1 hg2 hgnz using hnz
  let f₀ : ∀ a : Fin k, {t : Fin n // s (cols a).castSucc ≤ t.1 ∧ t.1 < s (cols a).succ} :=
    fun a ↦ ⟨g (cols a), hg1 (cols a), hg2 (cols a)⟩
  refine Finset.sum_pos' (fun f _ ↦ ?_) ⟨f₀, Finset.mem_univ _, ?_⟩
  · have hre : (ε k : ℝ) * ((∏ a, |x (f a).1|) * (A.submatrix rows (fun a ↦ (f a).1)).det) =
        (∏ a, |x (f a).1|) * ((ε k : ℝ) * (A.submatrix rows (fun a ↦ (f a).1)).det) := by ring
    rw [hre]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hA hk hrows (hmono f)).le
  · have hre : (ε k : ℝ) * ((∏ a, |x (f₀ a).1|) * (A.submatrix rows (fun a ↦ (f₀ a).1)).det) =
        (∏ a, |x (f₀ a).1|) * ((ε k : ℝ) * (A.submatrix rows (fun a ↦ (f₀ a).1)).det) := by ring
    rw [hre]
    exact mul_pos (Finset.prod_pos fun a _ ↦ abs_pos.mpr (hgnz (cols a))) (hA hk hrows (hmono f₀))

private lemma det_consCol_zero_of_mulVec {r : ℕ} (Y : Matrix (Fin (r + 2)) (Fin (r + 1)) ℝ)
    (v : Fin (r + 1) → ℝ) :
    (Matrix.of fun i : Fin (r + 2) ↦ Fin.cons ((Y *ᵥ v) i) (Y i)).det = 0 := by
  let M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
    Matrix.of fun i ↦ Fin.cons ((Y *ᵥ v) i) (Y i)
  refine (Matrix.exists_mulVec_eq_zero_iff (M := M)).mp ⟨Fin.cons (-1) v, ?_, ?_⟩
  · intro h0; have := congr_fun h0 0; simp at this
  · ext i
    simp only [M, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    ring

private lemma ssr_submatrix_mulVec_ne_zero {m r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin m) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularWith ε)
    {rows : Fin (r + 1) → Fin m} (hrows : StrictMono rows) {d : Fin (r + 1) → ℝ}
    (hd : d ≠ 0) : (Y *ᵥ d) ∘ rows ≠ 0 := by
  intro h0
  let Y' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Y.submatrix rows id
  have hY'0 : Y' *ᵥ d = 0 := by
    ext i; simpa [Y', mulVec, dotProduct] using congr_fun h0 i
  have hdet0 : Y'.det = 0 := (Matrix.exists_mulVec_eq_zero_iff (M := Y')).mp ⟨d, hd, hY'0⟩
  exact (hY.submatrix hrows strictMono_id).det_ne_zero (Nat.succ_pos r) hdet0

/-- Strong variation diminution `S⁺(Y d) ≤ r` for an `m × (r + 1)` strictly sign-regular matrix
`Y` applied to a strictly alternating sign vector `d_b = σ * (-1)^b`. -/
private lemma ssr_block_strongSignChanges_le {m r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin m) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    strongSignChanges (Y *ᵥ fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1) ≤ r := by
  set d : Fin (r + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  have hd_ne : d ≠ 0 := fun hd ↦ by
    have h0d := congr_fun hd 0
    simp only [d, Fin.val_zero, pow_zero, mul_one, Pi.zero_apply] at h0d
    exact (by exact_mod_cast σ.ne_zero : (σ : ℝ) ≠ 0) h0d
  by_cases hm : m ≤ r
  · exact (strongSignChanges_le (Y *ᵥ d)).trans hm
  · have hrows0 : StrictMono (fun i : Fin (r + 1) ↦ (⟨i.1, by omega⟩ : Fin m)) :=
      fun _ _ hab ↦ hab
    have hne : Y *ᵥ d ≠ 0 := fun h0 ↦
      ssr_submatrix_mulVec_ne_zero hY hrows0 hd_ne (by rw [h0]; rfl)
    by_cases hmeq : m = r + 1
    · have hle := strongSignChanges_le_sub_one_of_ne_zero hne; omega
    · by_contra hgt
      push Not at hgt
      obtain ⟨idx, θ, hidx, hnn⟩ :=
        (le_strongSignChanges_iff_exists_strictMono hne (r + 1)).mp hgt
      let Ysub : Matrix (Fin (r + 2)) (Fin (r + 1)) ℝ := Y.submatrix idx id
      let C : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
        Matrix.of fun i ↦ Fin.cons ((Ysub *ᵥ d) i) (Ysub i)
      have hdet0 : C.det = 0 := det_consCol_zero_of_mulVec Ysub d
      rw [Matrix.det_succ_column_zero] at hdet0
      have hex_nz : ∃ j : Fin (r + 2), (Y *ᵥ d) (idx j) ≠ 0 := by
        by_contra hall; push Not at hall
        exact ssr_submatrix_mulVec_ne_zero hY (hidx.comp Fin.strictMono_castSucc) hd_ne
          (funext fun a ↦ hall a.castSucc)
      obtain ⟨j₀, hj₀⟩ := hex_nz
      have hterm : ∀ j : Fin (r + 2),
          ((θ : ℝ) * (ε (r + 1) : ℝ)) *
            ((-1 : ℝ) ^ j.1 * C j 0 * (C.submatrix j.succAbove Fin.succ).det) =
          ((θ : ℝ) * (-1 : ℝ) ^ j.1 * (Y *ᵥ d) (idx j)) *
            ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) := fun j ↦ by
        have hsub : C.submatrix j.succAbove Fin.succ = Y.submatrix (idx ∘ j.succAbove) id := by
          ext a b; simp [C, Ysub]
        have hcol0 : C j 0 = (Y *ᵥ d) (idx j) := by simp [C, Ysub, mulVec, dotProduct]
        rw [hsub, hcol0]; ring
      have hsum_pos : 0 < ∑ j : Fin (r + 2),
          ((θ : ℝ) * (ε (r + 1) : ℝ)) *
            ((-1 : ℝ) ^ j.1 * C j 0 * (C.submatrix j.succAbove Fin.succ).det) := by
        refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
        · rw [hterm j]
          exact mul_nonneg (hnn j)
            (hY (Nat.succ_pos r) (hidx.comp j.strictMono_succAbove) strictMono_id).le
        · rw [hterm j₀]
          have hpos1 : 0 < (θ : ℝ) * (-1 : ℝ) ^ j₀.1 * (Y *ᵥ d) (idx j₀) :=
            lt_of_le_of_ne (hnn j₀)
              (mul_ne_zero (mul_ne_zero (by exact_mod_cast θ.ne_zero)
                (pow_ne_zero _ (by norm_num))) hj₀).symm
          exact mul_pos hpos1
            (hY (Nat.succ_pos r) (hidx.comp j₀.strictMono_succAbove) strictMono_id)
      rw [← Finset.mul_sum, hdet0, mul_zero] at hsum_pos
      exact lt_irrefl 0 hsum_pos

/-- Variation diminution and endpoint strong-sign preservation for strictly sign-regular matrices
(used inside the `(1) → (2)` density argument). -/
private lemma ssr_strongVariationDiminution {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) {x : Fin n → ℝ}
    (hx : x ≠ 0) :
    strongSignChanges (A *ᵥ x) ≤ weakSignChanges x ∧
      (A *ᵥ x ≠ 0 → strongSignChanges (A *ᵥ x) = weakSignChanges x →
        weakSignChanges x < min m n →
        firstStrongSign (A *ᵥ x) =
          SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
            ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * firstNonzeroSign x ∧
        lastStrongSign (A *ᵥ x) =
          SignType.sign (((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
            ε (weakSignChanges x + 1) : ℤˣ) : ℤ) * lastNonzeroSign x) := by
  set r := weakSignChanges x
  obtain ⟨σ, s, hσ, hs_mono, hs0, hslast, hsign, hnz⟩ := exists_signBlockPartition hx
  change Fin (r + 2) → ℕ at s
  let Y : Matrix (Fin m) (Fin (r + 1)) ℝ := blockMatrix A s x
  have hY : Y.IsStrictlySignRegularWith ε := blockMatrix_isStrictlySignRegularWith hA hs_mono hnz
  let d : Fin (r + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  have hAx : A *ᵥ x = Y *ᵥ d := mulVec_eq_blockMatrix_mulVec A x σ s hs_mono hs0 hslast hsign
  have hvd : strongSignChanges (A *ᵥ x) ≤ r := hAx ▸ ssr_block_strongSignChanges_le hY σ
  refine ⟨hvd, fun hAx_ne heq hlt ↦ ?_⟩
  obtain ⟨idx, θ, hidx, hnn⟩ :=
    (le_strongSignChanges_iff_exists_strictMono hAx_ne r).mp heq.ge
  have hθ_eq : SignType.sign (θ : ℤ) = firstStrongSign (A *ᵥ x) :=
    sign_eq_firstStrongSign_of_strongSignChanges_eq hAx_ne heq hidx hnn
  let Ysub : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Y.submatrix idx id
  have hYsub_eq : Ysub *ᵥ d = (A *ᵥ x) ∘ idx := by
    ext j; simp [Ysub, hAx, mulVec, dotProduct]
  have hYsub_det_pos : 0 < (ε (r + 1) : ℝ) * Ysub.det :=
    hY (Nat.succ_pos r) hidx strictMono_id
  have hadj0 : Ysub.det * d 0 =
      ∑ j : Fin (r + 1),
        (-1 : ℝ) ^ j.1 * (A *ᵥ x) (idx j) * (Ysub.submatrix j.succAbove Fin.succ).det := by
    have hmul : Ysub.adjugate *ᵥ (Ysub *ᵥ d) = Ysub.det • d := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h0 := congr_fun hmul 0
    rw [hYsub_eq] at h0
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsucc0 : (0 : Fin (r + 1)).succAbove = Fin.succ := funext Fin.zero_succAbove
    rw [hsucc0]
    simp only [Fin.val_zero, add_zero, Function.comp_apply]
    ring
  have hd0 : d 0 = (σ : ℝ) := by simp [d]
  rw [hd0] at hadj0
  let s_r : ℤˣ := if r = 0 then 1 else ε r
  have hminor_pos : ∀ j : Fin (r + 1),
      0 < (s_r : ℝ) * (Ysub.submatrix j.succAbove Fin.succ).det := fun j ↦ by
    rcases eq_or_ne r 0 with hr0 | hr0
    · have hsr : s_r = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hr0 h
      have hEmpty : IsEmpty (Fin r) := hr0 ▸ Fin.isEmpty
      rw [hsr, Matrix.det_isEmpty]
      norm_num
    · have hsr : s_r = ε r := ite_eq_right_iff.mpr fun h ↦ absurd h hr0
      rw [hsr, submatrix_submatrix]
      exact hY (Nat.pos_of_ne_zero hr0) (hidx.comp j.strictMono_succAbove) Fin.strictMono_succ
  have hsum_nn : 0 ≤ (θ : ℝ) * (s_r : ℝ) * (Ysub.det * (σ : ℝ)) := by
    rw [hadj0, Finset.mul_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hre : (θ : ℝ) * (s_r : ℝ) *
        ((-1 : ℝ) ^ j.1 * (A *ᵥ x) (idx j) * (Ysub.submatrix j.succAbove Fin.succ).det) =
        ((θ : ℝ) * (-1 : ℝ) ^ j.1 * (A *ᵥ x) (idx j)) *
          ((s_r : ℝ) * (Ysub.submatrix j.succAbove Fin.succ).det) := by ring
    rw [hre]
    exact mul_nonneg (hnn j) (hminor_pos j).le
  have hdet_ne : Ysub.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hYsub_det_pos; exact lt_irrefl 0 hYsub_det_pos
  have hsum_ne : (θ : ℝ) * (s_r : ℝ) * (Ysub.det * (σ : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast θ.ne_zero) (by exact_mod_cast s_r.ne_zero))
      (mul_ne_zero hdet_ne (by exact_mod_cast σ.ne_zero))
  have hsum_pos : 0 < (θ : ℝ) * (s_r : ℝ) * (Ysub.det * (σ : ℝ)) :=
    lt_of_le_of_ne hsum_nn hsum_ne.symm
  have hprod_pos : 0 < ((θ * s_r * ε (r + 1) * σ : ℤˣ) : ℝ) := by
    have hmul : ((θ * s_r * ε (r + 1) * σ : ℤˣ) : ℝ) * ((ε (r + 1) : ℝ) * Ysub.det) =
        (θ : ℝ) * (s_r : ℝ) * (Ysub.det * (σ : ℝ)) := by
      simp only [Units.val_mul, Int.cast_mul]
      calc (θ : ℝ) * (s_r : ℝ) * (ε (r + 1) : ℝ) * (σ : ℝ) * ((ε (r + 1) : ℝ) * Ysub.det)
          = ((ε (r + 1) : ℝ) * (ε (r + 1) : ℝ)) *
              ((θ : ℝ) * (s_r : ℝ) * (Ysub.det * (σ : ℝ))) := by ring
        _ = (θ : ℝ) * (s_r : ℝ) * (Ysub.det * (σ : ℝ)) := by
            rw [unitsInt_real_mul_self, one_mul]
    exact pos_of_mul_pos_left (hmul.symm ▸ hsum_pos) hYsub_det_pos.le
  have hunit_eq : θ * s_r * ε (r + 1) * σ = 1 := by
    rcases Int.units_eq_one_or (θ * s_r * ε (r + 1) * σ) with h1 | h1
    · exact h1
    · rw [h1] at hprod_pos; norm_num at hprod_pos
  have hθ_val : θ = s_r * ε (r + 1) * σ := by
    have h1 : θ * s_r * ε (r + 1) * σ * (s_r * ε (r + 1) * σ) = s_r * ε (r + 1) * σ := by
      rw [hunit_eq, one_mul]
    have hsq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
    calc θ = θ * ((s_r * s_r) * (ε (r + 1) * ε (r + 1)) * (σ * σ)) := by
          rw [hsq s_r, hsq (ε (r + 1)), hsq σ, mul_one, mul_one, mul_one]
      _ = θ * s_r * ε (r + 1) * σ * (s_r * ε (r + 1) * σ) := by ac_rfl
      _ = s_r * ε (r + 1) * σ := h1
  have hfirst : firstStrongSign (A *ᵥ x) =
      SignType.sign (((s_r * ε (r + 1) : ℤˣ) : ℤ)) * firstNonzeroSign x := by
    rw [← hθ_eq, hθ_val, ← hσ, Units.val_mul, sign_mul]
  refine ⟨hfirst, ?_⟩
  rw [lastStrongSign_eq_pow_mul_firstStrongSign, lastNonzeroSign_eq_pow_mul_firstNonzeroSign,
    heq, hfirst]
  rw [mul_left_comm]

private lemma weakSignChanges_eq_sub_one_of_alt_pos {r : ℕ} (hr : 1 ≤ r) {y : Fin r → ℝ}
    {θ : ℤˣ} (hpos : ∀ i : Fin r, 0 < (θ : ℝ) * (-1 : ℝ) ^ i.1 * y i) :
    weakSignChanges y = r - 1 ∧ firstNonzeroSign y = SignType.sign (θ : ℤ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hne : y ≠ 0 := by
    intro h0
    have h0' := hpos 0
    simp [h0] at h0'
  have hge : s ≤ weakSignChanges y :=
    (le_weakSignChanges_iff_exists_strictMono hne s).mpr ⟨id, θ, strictMono_id, hpos⟩
  have hle : weakSignChanges y ≤ s := by simpa using weakSignChanges_le_sub_one y
  have heq : weakSignChanges y = s := le_antisymm hle hge
  have hfirst := sign_eq_firstNonzeroSign_of_weakSignChanges_eq heq strictMono_id hpos
  exact ⟨by simpa using heq, hfirst.symm⟩

private lemma weakSignChanges_posAlternating {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : IsPosAlternating α) :
    weakSignChanges α = k - 1 ∧ firstNonzeroSign α = 1 := by
  simpa using weakSignChanges_eq_sub_one_of_alt_pos hk (θ := 1) (fun j ↦ by simpa using hα j)

private lemma strictMono_card_le_min {m n k : ℕ} {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective)

end PrivateHelpers

/-! ### 3. Main implications and Theorem C -/

/-- `(1) → (2)`: every real sign-regular matrix with sign pattern `ε` satisfies weak variation
diminution and endpoint sign preservation with pattern `ε`. -/
theorem hasWeakVariationDiminutionWith_of_isSignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularWith ε) :
    HasWeakVariationDiminutionWith ε A := by
  obtain ⟨B, hB_ssr, hB_tend⟩ := exists_tendsto_isStrictlySignRegularWith hA
  intro x
  by_cases hx : x = 0
  · subst hx
    refine ⟨by simp, fun h0 _ _ ↦ absurd (by simp) h0⟩
  · have hBx_tend : Filter.Tendsto (fun l ↦ B l *ᵥ x) Filter.atTop (nhds (A *ᵥ x)) := by
      have hcont : Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ M *ᵥ x :=
        continuous_pi fun i ↦ by
          change Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * x j
          fun_prop
      exact hcont.continuousAt.tendsto.comp hB_tend
    have hev_sc := eventually_weakSignChanges_le_and_strongSignChanges_ge hBx_tend
    have hvd : weakSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
      obtain ⟨l, hl⟩ := hev_sc.exists
      exact hl.1.trans ((weakSignChanges_le_strongSignChanges (B l *ᵥ x)).trans
        (ssr_strongVariationDiminution (hB_ssr l) hx).1)
    refine ⟨hvd, fun hAx_ne heq hlt ↦ ?_⟩
    have hev_end := eventually_firstStrongSign_eq_firstNonzeroSign hBx_tend hAx_ne
    obtain ⟨l, hl_sc, hl_ne, hl_end⟩ := (hev_sc.and hev_end).exists
    have hssr_l := ssr_strongVariationDiminution (hB_ssr l) hx
    have hstrong_eq : strongSignChanges (B l *ᵥ x) = weakSignChanges x :=
      le_antisymm hssr_l.1 (heq ▸ hl_sc.1.trans (weakSignChanges_le_strongSignChanges _))
    have hstrong_eq' : strongSignChanges (B l *ᵥ x) = weakSignChanges (A *ᵥ x) :=
      hstrong_eq.trans heq.symm
    obtain ⟨hfirst_lim, hlast_lim⟩ := hl_end hstrong_eq'
    obtain ⟨hfirst_ssr, hlast_ssr⟩ := hssr_l.2 hl_ne hstrong_eq hlt
    exact ⟨hfirst_lim.symm.trans hfirst_ssr, hlast_lim.symm.trans hlast_ssr⟩

/-- Direct `(2) → (1)`: if `A` satisfies weak variation diminution and endpoint sign preservation
with pattern `ε`, then `A` is sign-regular with pattern `ε`. -/
theorem isSignRegularWith_of_hasWeakVariationDiminutionWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasWeakVariationDiminutionWith ε A) :
    A.IsSignRegularWith ε := by
  have hord : ∀ p : ℕ, A.IsSignRegularOfOrderWith p ε := by
    intro p
    induction p with
    | zero => exact isSignRegularOfOrderWith_zero ε A
    | succ q ih =>
      intro r hr1 hrq rows cols hrows hcols
      rcases Nat.lt_or_eq_of_le hrq with hlt | rfl
      · exact ih hr1 (Nat.lt_succ_iff.mp hlt) hrows hcols
      · rcases q with _ | s
        · rw [det_fin_one, submatrix_apply]
          by_cases h0 : A (rows 0) (cols 0) = 0
          · rw [h0, mul_zero]
          · let x : Fin n → ℝ := Pi.single (cols 0) 1
            have hAx_i : (A *ᵥ x) (rows 0) = A (rows 0) (cols 0) := by
              simp [x, Matrix.mulVec_single]
            have hAx_ne : A *ᵥ x ≠ 0 := fun h ↦ h0 (by rw [← hAx_i, congr_fun h (rows 0)]; rfl)
            have hwx : weakSignChanges x = 0 := weakSignChanges_single (cols 0)
            have hle := (hA x).1
            rw [hwx] at hle
            have hwAx : weakSignChanges (A *ᵥ x) = 0 := Nat.eq_zero_of_le_zero hle
            have hmin : 0 < min m n :=
              Nat.lt_of_lt_of_le Nat.zero_lt_one (strictMono_card_le_min hrows hcols)
            have hfirst := ((hA x).2 hAx_ne (hwAx.trans hwx.symm) (hwx ▸ hmin)).1
            rw [hwx, ite_eq_left rfl, one_mul, firstNonzeroSign_single, mul_one] at hfirst
            have hsign : SignType.sign (A (rows 0) (cols 0)) = SignType.sign (ε 1 : ℤ) := by
              rw [← hAx_i, sign_eq_firstNonzeroSign_of_weakSignChanges_eq_zero hwAx
                (hAx_i.symm ▸ h0), hfirst]
            exact (mul_pos_of_sign_eq_unitsInt hsign).le
        · let M : Matrix (Fin (s + 2)) (Fin (s + 2)) ℝ := A.submatrix rows cols
          by_cases hdet : M.det = 0
          · rw [hdet, mul_zero]
          · let d : Fin (s + 2) → ℝ := fun j ↦ (-1 : ℝ) ^ j.1
            let z : Fin (s + 2) → ℝ := M.det⁻¹ • (M.adjugate *ᵥ d)
            have hMz : M *ᵥ z = d := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
                Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
            let x : Fin n → ℝ := extendZero cols z
            have hAx_rows : (A *ᵥ x) ∘ rows = d := by
              rw [mulVec_extendZero_comp A rows hcols.injective z]; exact hMz
            have hd_alt : IsPosAlternating d := fun j ↦ by
              simp only [d, neg_one_pow_real_mul_self]; exact zero_lt_one
            obtain ⟨hwd, hfirst_d⟩ := weakSignChanges_posAlternating (by omega) hd_alt
            have hd_ne : d ≠ 0 := fun h0 ↦ by
              have := congr_fun h0 0; simp [d] at this
            have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hd_ne (by rw [← hAx_rows, h0]; rfl)
            have hwx_eq : weakSignChanges x = weakSignChanges z :=
              weakSignChanges_extendZero hcols z
            have hle1 : s + 1 ≤ weakSignChanges (A *ᵥ x) := by
              have := weakSignChanges_comp_strictMono_le (A *ᵥ x) hrows
              rw [hAx_rows, hwd] at this; simpa using this
            have hle2 : weakSignChanges (A *ᵥ x) ≤ weakSignChanges x := (hA x).1
            have hle3 : weakSignChanges z ≤ s + 1 := by
              simpa using weakSignChanges_le_sub_one z
            have hwAx : weakSignChanges (A *ᵥ x) = s + 1 := by omega
            have hwx : weakSignChanges x = s + 1 := by omega
            have hwz : weakSignChanges z = s + 1 := by omega
            have hmin : weakSignChanges x < min m n := by
              have hcard := strictMono_card_le_min hrows hcols
              omega
            have hfirst_Ax : firstNonzeroSign (A *ᵥ x) = 1 := by
              have h := firstNonzeroSign_comp_strictMono_eq_of_eq hrows (hAx_rows.symm ▸ hd_ne)
                (by rw [hAx_rows, hwd, hwAx]; simp)
              rw [hAx_rows, hfirst_d] at h; exact h.symm
            have hfirst_eq := ((hA x).2 hAx_ne (hwAx.trans hwx.symm) hmin).1
            rw [hfirst_Ax, hwx, ite_eq_right (Nat.succ_ne_zero s),
              firstNonzeroSign_extendZero hcols z] at hfirst_eq
            have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, weakSignChanges_zero] at hwz; omega
            obtain ⟨idx, θ, hidx, hθ_pos⟩ :=
              (le_weakSignChanges_iff_exists_strictMono hz_ne (s + 1)).mp hwz.ge
            have hidx_id : idx = id := by
              ext j
              have hge : j.1 ≤ (idx j).1 := hidx.id_le j
              have hle_end : (idx j).1 + (s + 1 - j.1) ≤ (idx (Fin.last (s + 1))).1 := by
                have hstep : ∀ t : ℕ, (ht : j.1 + t ≤ s + 1) →
                    (idx j).1 + t ≤ (idx ⟨j.1 + t, by omega⟩).1 := by
                  intro t
                  induction t with
                  | zero => intro _; simp
                  | succ t iht =>
                    intro ht
                    have h1 := iht (by omega)
                    have h2 := hidx (show (⟨j.1 + t, by omega⟩ : Fin (s + 2)) <
                      ⟨j.1 + (t + 1), by omega⟩ by change j.1 + t < j.1 + (t + 1); omega)
                    exact Nat.le_trans (Nat.succ_le_succ h1) h2
                simpa [Fin.last, Nat.add_sub_cancel' (show j.1 ≤ s + 1 by omega)] using
                  hstep (s + 1 - j.1) (by omega)
              have hlt_last : (idx (Fin.last (s + 1))).1 < s + 2 := (idx (Fin.last (s + 1))).2
              change (idx j).1 = j.1; omega
            have hfirst_z : firstNonzeroSign z = SignType.sign (z 0) := by
              have hθ0 := hθ_pos 0
              rw [hidx_id, id_eq, Fin.val_zero, pow_zero, mul_one] at hθ0
              rw [← sign_eq_firstNonzeroSign_of_weakSignChanges_eq hwz hidx hθ_pos,
                sign_eq_unitsInt_of_mul_pos hθ0]
            rw [hfirst_z] at hfirst_eq
            have hsign_z0 : SignType.sign (z 0) =
                SignType.sign (((ε (s + 1) * ε (s + 2) : ℤˣ) : ℤ)) := by
              calc SignType.sign (z 0)
                  = (SignType.sign (((ε (s + 1) * ε (s + 2) : ℤˣ) : ℤ)) *
                      SignType.sign (((ε (s + 1) * ε (s + 2) : ℤˣ) : ℤ))) *
                      SignType.sign (z 0) := by rw [sign_unitsInt_mul_self_thmC, one_mul]
                _ = SignType.sign (((ε (s + 1) * ε (s + 2) : ℤˣ) : ℤ)) * 1 := by
                    rw [mul_assoc, ← hfirst_eq]
                _ = SignType.sign (((ε (s + 1) * ε (s + 2) : ℤˣ) : ℤ)) := mul_one _
            have hz0_pos : 0 < ((ε (s + 1) * ε (s + 2) : ℤˣ) : ℝ) * z 0 :=
              mul_pos_of_sign_eq_unitsInt hsign_z0
            have hcramer : M.det * z 0 =
                ∑ l : Fin (s + 2), (M.submatrix l.succAbove Fin.succ).det := by
              have hmul : M.det * z 0 = (M.adjugate *ᵥ d) 0 := by
                simp only [z, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet,
                  one_mul]
              rw [hmul, mulVec, dotProduct]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
              have hsucc0 : (0 : Fin (s + 2)).succAbove = Fin.succ := funext Fin.zero_succAbove
              rw [hsucc0]
              simp only [d, Fin.val_zero, add_zero]
              calc (-1 : ℝ) ^ l.1 * (M.submatrix l.succAbove Fin.succ).det * (-1 : ℝ) ^ l.1
                  = ((-1 : ℝ) ^ l.1 * (-1 : ℝ) ^ l.1) *
                      (M.submatrix l.succAbove Fin.succ).det := by ring
                _ = (M.submatrix l.succAbove Fin.succ).det := by
                    rw [neg_one_pow_real_mul_self, one_mul]
            have hsum_nn : 0 ≤ (ε (s + 1) : ℝ) *
                ∑ l : Fin (s + 2), (M.submatrix l.succAbove Fin.succ).det := by
              rw [Finset.mul_sum]
              refine Finset.sum_nonneg fun l _ ↦ ?_
              rw [show M.submatrix l.succAbove Fin.succ =
                  A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ) by rfl]
              exact ih (Nat.succ_pos s) le_rfl (hrows.comp l.strictMono_succAbove)
                (hcols.comp Fin.strictMono_succ)
            have hprod_eq : (((ε (s + 1) * ε (s + 2) : ℤˣ) : ℝ) * z 0) *
                ((ε (s + 2) : ℝ) * M.det) =
                (ε (s + 1) : ℝ) *
                  ∑ l : Fin (s + 2), (M.submatrix l.succAbove Fin.succ).det := by
              rw [← hcramer]
              simp only [Units.val_mul, Int.cast_mul]
              calc (ε (s + 1) : ℝ) * (ε (s + 2) : ℝ) * z 0 * ((ε (s + 2) : ℝ) * M.det)
                  = ((ε (s + 2) : ℝ) * (ε (s + 2) : ℝ)) * ((ε (s + 1) : ℝ) * (M.det * z 0)) := by
                    ring
                _ = (ε (s + 1) : ℝ) * (M.det * z 0) := by rw [unitsInt_real_mul_self, one_mul]
            exact nonneg_of_mul_nonneg_right (hprod_eq.symm ▸ hsum_nn) hz0_pos
  exact (isSignRegularWith_iff_ofOrder ε A le_rfl).mpr (hord (min m n))

/-- Strengthened `(2) → (3)`: weak variation diminution and endpoint sign preservation for `A`
imply the same properties for every `k × k` submatrix `A.submatrix rows cols` on every vector
`y : Fin k → ℝ` (in particular, `HasWeakSingleVectorTestAt ε (A.submatrix rows cols) α`). -/
theorem hasWeakSingleVectorTestAt_submatrix_of_hasWeakVariationDiminutionWith
    {m n k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasWeakVariationDiminutionWith ε A) {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) (y : Fin k → ℝ) :
    weakSignChanges (A.submatrix rows cols *ᵥ y) ≤ weakSignChanges y ∧
      (A.submatrix rows cols *ᵥ y ≠ 0 →
        weakSignChanges (A.submatrix rows cols *ᵥ y) = weakSignChanges y →
        weakSignChanges y < k →
        firstNonzeroSign (A.submatrix rows cols *ᵥ y) =
          SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
            ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * firstNonzeroSign y ∧
        lastNonzeroSign (A.submatrix rows cols *ᵥ y) =
          SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
            ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * lastNonzeroSign y) := by
  let x : Fin n → ℝ := extendZero cols y
  have hcomp : (A *ᵥ x) ∘ rows = A.submatrix rows cols *ᵥ y :=
    mulVec_extendZero_comp A rows hcols.injective y
  have hwx : weakSignChanges x = weakSignChanges y := weakSignChanges_extendZero hcols y
  have hle1 : weakSignChanges (A.submatrix rows cols *ᵥ y) ≤ weakSignChanges (A *ᵥ x) := by
    rw [← hcomp]; exact weakSignChanges_comp_strictMono_le (A *ᵥ x) hrows
  have hle2 : weakSignChanges (A *ᵥ x) ≤ weakSignChanges x := (hA x).1
  refine ⟨hle1.trans (hle2.trans_eq hwx), fun hsub_ne heq hlt ↦ ?_⟩
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hsub_ne (by rw [← hcomp, h0]; rfl)
  have hwAx : weakSignChanges (A *ᵥ x) = weakSignChanges x :=
    le_antisymm hle2 (by rw [hwx, ← heq]; exact hle1)
  have hcard : k ≤ min m n := strictMono_card_le_min hrows hcols
  have hmin : weakSignChanges x < min m n := hwx.symm ▸ lt_of_lt_of_le hlt hcard
  have hcomp_eq : weakSignChanges ((A *ᵥ x) ∘ rows) = weakSignChanges (A *ᵥ x) := by
    rw [hcomp, heq, ← hwx, hwAx]
  have hfirst_sub : firstNonzeroSign (A.submatrix rows cols *ᵥ y) = firstNonzeroSign (A *ᵥ x) := by
    rw [← hcomp]; exact firstNonzeroSign_comp_strictMono_eq_of_eq hrows (hcomp.symm ▸ hsub_ne)
      hcomp_eq
  have hlast_sub : lastNonzeroSign (A.submatrix rows cols *ᵥ y) = lastNonzeroSign (A *ᵥ x) := by
    rw [← hcomp]; exact lastNonzeroSign_comp_strictMono_eq_of_eq hrows (hcomp.symm ▸ hsub_ne)
      hcomp_eq
  obtain ⟨hfirst, hlast⟩ := (hA x).2 hAx_ne hwAx hmin
  rw [hwx, firstNonzeroSign_extendZero hcols y] at hfirst
  rw [hwx, lastNonzeroSign_extendZero hcols y] at hlast
  exact ⟨hfirst_sub.trans hfirst, hlast_sub.trans hlast⟩

/-- `(3) → (1)`: if every `k × k` (`1 ≤ k`) square submatrix `A_k` of `A` passes the single-vector
weak variation-diminution test at some strictly alternating vector `α`, then `A` is sign-regular
with pattern `ε`. -/
theorem isSignRegularWith_of_submatrix_single_vector_test {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (htest : ∀ (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      1 ≤ k → StrictMono rows → StrictMono cols →
      ∃ α : Fin k → ℝ, IsPosAlternating α ∧ HasWeakSingleVectorTestAt ε (A.submatrix rows cols) α) :
    A.IsSignRegularWith ε := by
  have hord : ∀ p : ℕ, A.IsSignRegularOfOrderWith p ε := by
    intro p
    induction p with
    | zero => exact isSignRegularOfOrderWith_zero ε A
    | succ q ih =>
      intro r hr1 hrq rows cols hrows hcols
      rcases Nat.lt_or_eq_of_le hrq with hlt | rfl
      · exact ih hr1 (Nat.lt_succ_iff.mp hlt) hrows hcols
      · obtain ⟨α, hα, htest_sub⟩ := htest (q + 1) rows cols (Nat.succ_pos q) hrows hcols
        let M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := A.submatrix rows cols
        change HasWeakSingleVectorTestAt ε M α at htest_sub
        rcases q with _ | s
        · change 0 ≤ (ε 1 : ℝ) * M.det
          rw [det_fin_one]
          by_cases h0 : M 0 0 = 0
          · rw [h0, mul_zero]
          · have hadj1 : M.adjugate = 1 := by
              ext i j; fin_cases i; fin_cases j
              simp [Matrix.adjugate_apply]
            have hy : M.adjugate *ᵥ α = α := by rw [hadj1, Matrix.one_mulVec]
            have hα0 : 0 < α 0 := by simpa using hα 0
            have hMy : (M *ᵥ (M.adjugate *ᵥ α)) 0 = M 0 0 * α 0 := by
              rw [hy, mulVec, dotProduct, Fin.sum_univ_one]
            have hMy_ne : M *ᵥ (M.adjugate *ᵥ α) ≠ 0 := fun h ↦
              mul_ne_zero h0 hα0.ne' (by rw [← hMy, congr_fun h 0]; rfl)
            have hwy : weakSignChanges (M.adjugate *ᵥ α) = 0 :=
              Nat.eq_zero_of_le_zero (weakSignChanges_le_sub_one _)
            have hwMy : weakSignChanges (M *ᵥ (M.adjugate *ᵥ α)) = 0 :=
              Nat.eq_zero_of_le_zero (weakSignChanges_le_sub_one _)
            have hfirst := (htest_sub.2 hMy_ne (hwMy.trans hwy.symm)
              (by rw [hwy]; exact Nat.zero_lt_one)).1
            rw [hwy, ite_eq_left rfl, one_mul] at hfirst
            have hfirst_y : firstNonzeroSign (M.adjugate *ᵥ α) = 1 := by
              rw [hy]; exact (weakSignChanges_posAlternating le_rfl hα).2
            have hfirst_My : firstNonzeroSign (M *ᵥ (M.adjugate *ᵥ α)) = SignType.sign (M 0 0) := by
              rw [← sign_eq_firstNonzeroSign_of_weakSignChanges_eq_zero hwMy (i := 0)
                (by rw [hMy]; exact mul_ne_zero h0 hα0.ne'), hMy, sign_mul, sign_pos hα0, mul_one]
            rw [hfirst_y, mul_one, hfirst_My] at hfirst
            exact (mul_pos_of_sign_eq_unitsInt hfirst).le
        · by_cases hdet : M.det = 0
          · rw [hdet, mul_zero]
          · let y : Fin (s + 2) → ℝ := M.adjugate *ᵥ α
            have hM_sr : M.IsSignRegularOfOrderWith (s + 1) ε := ih.submatrix hrows hcols
            have hrow_ne : ∀ i : Fin (s + 2), ∃ j : Fin (s + 2), M.adjugate i j ≠ 0 := by
              intro i
              by_contra hall
              push Not at hall
              have hprod := congr_fun (congr_fun (Matrix.adjugate_mul M) i) i
              simp only [Matrix.mul_apply, hall, zero_mul, Finset.sum_const_zero,
                Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hprod
              exact hdet hprod.symm
            have hy_pos : ∀ i : Fin (s + 2),
                0 < (ε (s + 1) : ℝ) * (-1 : ℝ) ^ i.1 * y i := by
              intro i
              simp only [y, mulVec, dotProduct, Finset.mul_sum]
              obtain ⟨j₀, hj₀⟩ := hrow_ne i
              have hterm_eq : ∀ j : Fin (s + 2),
                  (ε (s + 1) : ℝ) * (-1 : ℝ) ^ i.1 * (M.adjugate i j * α j) =
                    ((-1 : ℝ) ^ (i.1 + j.1) * (ε (s + 1) : ℝ) * M.adjugate i j) *
                      ((-1 : ℝ) ^ j.1 * α j) := fun j ↦ by
                rw [pow_add]
                calc (ε (s + 1) : ℝ) * (-1 : ℝ) ^ i.1 * (M.adjugate i j * α j)
                    = ((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1) *
                        ((ε (s + 1) : ℝ) * (-1 : ℝ) ^ i.1 * (M.adjugate i j * α j)) := by
                      rw [neg_one_pow_real_mul_self, one_mul]
                  _ = (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1 * (ε (s + 1) : ℝ) * M.adjugate i j *
                        ((-1 : ℝ) ^ j.1 * α j) := by ring
              have hchk : ∀ j : Fin (s + 2),
                  0 ≤ (-1 : ℝ) ^ (i.1 + j.1) * (ε (s + 1) : ℝ) * M.adjugate i j := fun j ↦ by
                simpa using hM_sr.adjugate_sign (by omega) i j
              refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
              · rw [hterm_eq j]
                exact mul_nonneg (hchk j) (hα j).le
              · rw [hterm_eq j₀]
                have hpos1 : 0 < (-1 : ℝ) ^ (i.1 + j₀.1) * (ε (s + 1) : ℝ) * M.adjugate i j₀ :=
                  lt_of_le_of_ne (hchk j₀)
                    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
                      (by exact_mod_cast (ε (s + 1)).ne_zero)) hj₀).symm
                exact mul_pos hpos1 (hα j₀)
            obtain ⟨hwy, hfirst_y⟩ := weakSignChanges_eq_sub_one_of_alt_pos (by omega) hy_pos
            have hMy : M *ᵥ y = M.det • α := by
              rw [show y = M.adjugate *ᵥ α from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
                Matrix.smul_mulVec, Matrix.one_mulVec]
            have hα0 : 0 < α 0 := by simpa using hα 0
            have hMy_ne : M *ᵥ y ≠ 0 := fun h0 ↦
              mul_ne_zero hdet hα0.ne' (by simpa [hMy] using congr_fun h0 0)
            obtain ⟨hwα, hfirst_α⟩ := weakSignChanges_posAlternating (by omega) hα
            have hwMy : weakSignChanges (M *ᵥ y) = s + 1 := by
              rw [hMy, weakSignChanges_smul_of_ne_zero hdet, hwα]; simp
            have hwy' : weakSignChanges y = s + 1 := by simpa using hwy
            have hfirst_My : firstNonzeroSign (M *ᵥ y) = SignType.sign M.det := by
              rw [hMy, firstNonzeroSign_smul, hfirst_α, mul_one]
            have hlt_y : weakSignChanges y < s + 2 := by omega
            have hfirst_eq := (htest_sub.2 hMy_ne (hwMy.trans hwy'.symm) hlt_y).1
            change firstNonzeroSign (M *ᵥ y) =
              SignType.sign (((if weakSignChanges y = 0 then (1 : ℤˣ) else ε (weakSignChanges y)) *
                ε (weakSignChanges y + 1) : ℤˣ) : ℤ) * firstNonzeroSign y at hfirst_eq
            rw [hfirst_My, hwy', ite_eq_right (Nat.succ_ne_zero s), hfirst_y, Units.val_mul,
              sign_mul, mul_assoc, mul_comm (SignType.sign (ε (s + 2) : ℤ)), ← mul_assoc,
              sign_unitsInt_mul_self_thmC, one_mul] at hfirst_eq
            exact (mul_pos_of_sign_eq_unitsInt hfirst_eq).le
  exact (isSignRegularWith_iff_ofOrder ε A le_rfl).mpr (hord (min m n))

/-- Characterization of real sign-regular matrices with a given sign pattern `ε`: for any fixed
family of strictly alternating vectors `α` indexed by all `k × k` (`1 ≤ k`) square submatrices of
`A`, sign regularity with pattern `ε`, weak variation diminution with endpoint sign preservation,
and the single-vector adjugate tests on all square submatrices are equivalent. -/
theorem isSignRegularWith_tfae {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ → ℤˣ)
    (α : ∀ (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      1 ≤ k → StrictMono rows → StrictMono cols → (Fin k → ℝ))
    (hα : ∀ k rows cols hk hr hc, IsPosAlternating (α k rows cols hk hr hc)) :
    List.TFAE
      [ A.IsSignRegularWith ε
      , HasWeakVariationDiminutionWith ε A
      , ∀ (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n)
          (hk : 1 ≤ k) (hr : StrictMono rows) (hc : StrictMono cols),
          HasWeakSingleVectorTestAt ε (A.submatrix rows cols) (α k rows cols hk hr hc)
      ] := by
  tfae_have 1 → 2 := hasWeakVariationDiminutionWith_of_isSignRegularWith
  tfae_have 2 → 3 := fun h2 k rows cols _ hr hc ↦
    hasWeakSingleVectorTestAt_submatrix_of_hasWeakVariationDiminutionWith h2 hr hc _
  tfae_have 3 → 1 := fun h3 ↦
    isSignRegularWith_of_submatrix_single_vector_test fun k rows cols hk hr hc ↦
      ⟨α k rows cols hk hr hc, hα k rows cols hk hr hc, h3 k rows cols hk hr hc⟩
  tfae_finish

/-- Universal-vector variant of the sign-regularity equivalence: condition `(3)` holds for every
square submatrix and every strictly alternating vector `α`. -/
theorem isSignRegularWith_tfae_forall {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ → ℤˣ) :
    List.TFAE
      [ A.IsSignRegularWith ε
      , HasWeakVariationDiminutionWith ε A
      , ∀ (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n),
          1 ≤ k → StrictMono rows → StrictMono cols →
          ∀ α : Fin k → ℝ, IsPosAlternating α →
            HasWeakSingleVectorTestAt ε (A.submatrix rows cols) α
      ] := by
  tfae_have 1 → 2 := hasWeakVariationDiminutionWith_of_isSignRegularWith
  tfae_have 2 → 3 := fun h2 k rows cols _ hr hc α _ ↦
    hasWeakSingleVectorTestAt_submatrix_of_hasWeakVariationDiminutionWith h2 hr hc _
  tfae_have 3 → 1 := fun h3 ↦
    isSignRegularWith_of_submatrix_single_vector_test fun k rows cols hk hr hc ↦
      ⟨fun j ↦ (-1 : ℝ) ^ j.1, fun j ↦ by rw [neg_one_pow_real_mul_self]; exact zero_lt_one,
        h3 k rows cols hk hr hc _ (fun j ↦ by rw [neg_one_pow_real_mul_self]; exact zero_lt_one)⟩
  tfae_finish

/-- Existential-vector variant of the sign-regularity equivalence: for every square submatrix,
there exists a strictly alternating test vector `α` passing the single-vector test. -/
theorem isSignRegularWith_tfae_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ → ℤˣ) :
    List.TFAE
      [ A.IsSignRegularWith ε
      , HasWeakVariationDiminutionWith ε A
      , ∀ (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n),
          1 ≤ k → StrictMono rows → StrictMono cols →
          ∃ α : Fin k → ℝ, IsPosAlternating α ∧
            HasWeakSingleVectorTestAt ε (A.submatrix rows cols) α
      ] := by
  tfae_have 1 → 2 := hasWeakVariationDiminutionWith_of_isSignRegularWith
  tfae_have 2 → 3 := fun h2 k rows cols _ hr hc ↦
    ⟨fun j ↦ (-1 : ℝ) ^ j.1, fun j ↦ by rw [neg_one_pow_real_mul_self]; exact zero_lt_one,
      hasWeakSingleVectorTestAt_submatrix_of_hasWeakVariationDiminutionWith h2 hr hc _⟩
  tfae_have 3 → 1 := isSignRegularWith_of_submatrix_single_vector_test
  tfae_finish

/-! ### 4. Concrete intended-domain witness -/

/-- Concrete `3 × 3` singular sign-regular witness realizing all three equivalent conditions for
the alternating sign pattern `ε k = (-1) ^ (k - 1)`: padding `((1, 2), (2, 1))` with a zero row
and zero column yields a singular matrix in `SR(1, -1, 1)` that is neither strictly sign-regular
nor totally nonnegative, yet satisfies weak variation diminution and every single-vector
submatrix test. -/
theorem exists_singular_signRegularWith_alt_tfae_finThree :
    let ε : ℕ → ℤˣ := fun k ↦ (-1) ^ (k - 1)
    let α : ∀ (k : ℕ) (_ : Fin k → Fin 3) (_ : Fin k → Fin 3),
        1 ≤ k → StrictMono _ → StrictMono _ → (Fin k → ℝ) :=
      fun _ _ _ _ _ _ j ↦ (-1 : ℝ) ^ j.1
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.det = 0 ∧ ¬ A.IsStrictlySignRegular ∧ ¬ A.IsTotallyNonnegRect ∧
        A.IsSignRegularWith ε ∧ HasWeakVariationDiminutionWith ε A ∧
        (∀ (k : ℕ) (rows cols : Fin k → Fin 3) (hk : 1 ≤ k)
            (hr : StrictMono rows) (hc : StrictMono cols),
          HasWeakSingleVectorTestAt ε (A.submatrix rows cols) (α k rows cols hk hr hc)) := by
  intro ε α
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  let A : Matrix (Fin 3) (Fin 3) ℝ := B.padZero 1 1
  have hB : B.IsSignRegularWith ε := by
    rw [isSignRegularWith_finTwo_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [B, ε]
    · rw [det_fin_two]; norm_num [B, ε]
  have hSR : A.IsSignRegularWith ε := (isSignRegularWith_padZero_iff ε 1 1 B).mpr hB
  have hdet : A.det = 0 :=
    det_eq_zero_of_row_eq_zero (Fin.last 2) fun j ↦ by simp [A, padZero_apply]
  have hnotSSR : ¬ A.IsStrictlySignRegular := fun h ↦ h.det_ne_zero (by decide) hdet
  have hnotTN : ¬ A.IsTotallyNonnegRect := fun h ↦ by
    have hnn := h (rows := Fin.castAdd 1) (cols := Fin.castAdd 1)
      (Fin.strictMono_castAdd 1) (Fin.strictMono_castAdd 1)
    rw [padZero_submatrix_castAdd, det_fin_two] at hnn
    norm_num [B] at hnn
  have htfae := isSignRegularWith_tfae A ε α fun _ _ _ _ _ _ j ↦ by
    dsimp only [α]; rw [neg_one_pow_real_mul_self]; exact zero_lt_one
  exact ⟨A, hdet, hnotSSR, hnotTN, hSR, (htfae.out 1 2).mp hSR, (htfae.out 1 3).mp hSR⟩

end Papers.arxiv_2307_11822
