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

import Papers.arxiv_2307_11822.TheoremA

/-!
# Strict Sign Regularity via Variation Diminution and Single-Vector Tests

Characterization of real `m × n` strictly sign-regular matrices with a prescribed sign pattern
`ε : ℕ → ℤˣ` (`Matrix.IsStrictlySignRegularWith ε`) via strict variation diminution with matching
strong endpoint signs (`Matrix.HasStrictVariationDiminutionWith ε`) and via single-vector adjugate
tests (`Matrix.HasStrictSingleVectorTestAt ε`) on every nonempty contiguous square submatrix `A_k`
with any fixed nonzero nonnegative alternating vector `v` (`Matrix.IsNonnegAlternating v`). While
the source assumes `m, n ≥ 1` throughout, all characterizations in this module hold for all
`m n : ℕ` (all three conditions hold vacuously when `m = 0` or `n = 0`).

The module establishes the cyclic equivalence `(1) → (2) → (3) → (1)` (using order-bounded
variation diminution and endpoint-sign rigidity from `TheoremA` for `(1) → (2)`, arbitrary
submatrix transfer for `(2) → (3)`, and Karlin's contiguous-minor criterion together with adjugate
checkerboard signs for `(3) → (1)`), together with the direct inductive proof of `(2) → (1)` via
Cramer's rule, the universal and existential single-vector TFAE variants, the pattern-free
single-vector characterization, and a concrete `3 × 3` alternating witness.

## Main declarations

* Definitions (`_def`): `Matrix.IsNonnegAlternating`, `Matrix.HasStrictVariationDiminutionWith`,
  `Matrix.HasStrictSingleVectorTestAt`.
* Core implications:
  - `Matrix.hasStrictVariationDiminutionWith_of_isStrictlySignRegularWith` (`(1) → (2)`)
  - `Matrix.isStrictlySignRegularWith_of_hasStrictVariationDiminutionWith` (direct `(2) → (1)`)
  - `Matrix.HasStrictVariationDiminutionWith.submatrix` (arbitrary submatrix transfer of `(2)`)
  - `Matrix.hasStrictSingleVectorTestAt_submatrix_of_hasStrictVariationDiminutionWith`
    (strengthened `(2) → (3)` for arbitrary square submatrices and arbitrary nonzero vectors)
  - `Matrix.isStrictlySignRegularWith_of_contiguous_single_vector_test` (`(3) → (1)`)
* Main equivalences & corollaries:
  - `Matrix.isStrictlySignRegularWith_tfae` (fixed single-vector TFAE)
  - `Matrix.isStrictlySignRegularWith_tfae_forall` (universally quantified alternating vectors)
  - `Matrix.isStrictlySignRegularWith_tfae_exists` (existentially quantified alternating vectors)
  - `Matrix.isStrictlySignRegular_iff_exists_pattern_contiguous_single_vector_test`
* Concrete witness:
  - `Matrix.exists_isStrictlySignRegularWith_tfae_witness_finThree`

## Source correspondence

* `SSR-VD-v7.tex` (`arXiv:2307.11822`):
  - `\label{B}` -> `Matrix.IsNonnegAlternating`, `Matrix.HasStrictVariationDiminutionWith`,
    `Matrix.HasStrictSingleVectorTestAt`,
    `Matrix.hasStrictVariationDiminutionWith_of_isStrictlySignRegularWith`,
    `Matrix.isStrictlySignRegularWith_of_hasStrictVariationDiminutionWith`,
    `Matrix.HasStrictVariationDiminutionWith.submatrix`,
    `Matrix.hasStrictSingleVectorTestAt_submatrix_of_hasStrictVariationDiminutionWith`,
    `Matrix.isStrictlySignRegularWith_of_contiguous_single_vector_test`,
    `Matrix.isStrictlySignRegularWith_tfae`, `Matrix.isStrictlySignRegularWith_tfae_forall`,
    `Matrix.isStrictlySignRegularWith_tfae_exists`.
  - `\label{x^A_k}` -> `Matrix.HasStrictSingleVectorTestAt`.
  - Remark 1.2 (following `\label{B}`) ->
    `isStrictlySignRegular_iff_exists_pattern_contiguous_single_vector_test`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2307_11822

open Matrix

/-! ### 1. Definitions -/

section Defs

/-- A nonzero vector `v : Fin k → ℝ` belongs to the nonnegative alternating half-orthant
`(α₁, -α₂, …, (-1)^(k - 1) α_k)` with all `α_j ≥ 0`. -/
def IsNonnegAlternating {k : ℕ} (v : Fin k → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ j : Fin k, 0 ≤ (-1 : ℝ) ^ j.1 * v j

theorem isNonnegAlternating_def {k : ℕ} (v : Fin k → ℝ) :
    IsNonnegAlternating v ↔ v ≠ 0 ∧ ∀ j : Fin k, 0 ≤ (-1 : ℝ) ^ j.1 * v j :=
  Iff.rfl

/-- Strict variation diminution with prescribed sign pattern `ε : ℕ → ℤˣ`: for every nonzero
`x : Fin n → ℝ`, `strongSignChanges (A *ᵥ x) ≤ weakSignChanges x`, and whenever `A *ᵥ x ≠ 0`,
`strongSignChanges (A *ᵥ x) = weakSignChanges x = r`, and `r < min m n`, the first and last strong
signs of `A *ᵥ x` agree with `ε_r ε_{r + 1}` (with `ε_0 = 1`) times the first and last nonzero
signs of `x`. -/
def HasStrictVariationDiminutionWith (ε : ℕ → ℤˣ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Prop :=
  (∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x) ∧
    ∀ x : Fin n → ℝ, A *ᵥ x ≠ 0 → strongSignChanges (A *ᵥ x) = weakSignChanges x →
      weakSignChanges x < min m n →
      let r := weakSignChanges x
      let sgn : SignType :=
        SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
      firstStrongSign (A *ᵥ x) = sgn * firstNonzeroSign x ∧
        lastStrongSign (A *ᵥ x) = sgn * lastNonzeroSign x

theorem hasStrictVariationDiminutionWith_def (ε : ℕ → ℤˣ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    HasStrictVariationDiminutionWith ε A ↔
      (∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x) ∧
        ∀ x : Fin n → ℝ, A *ᵥ x ≠ 0 → strongSignChanges (A *ᵥ x) = weakSignChanges x →
          weakSignChanges x < min m n →
          let r := weakSignChanges x
          let sgn : SignType :=
            SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
          firstStrongSign (A *ᵥ x) = sgn * firstNonzeroSign x ∧
            lastStrongSign (A *ᵥ x) = sgn * lastNonzeroSign x :=
  Iff.rfl

/-- Single-vector strict variation-diminution test for a square matrix
`A_k : Matrix (Fin k) (Fin k) ℝ` with sign pattern `ε : ℕ → ℤˣ` and vector `v : Fin k → ℝ`,
evaluated at `x := A_k.adjugate *ᵥ v`. -/
def HasStrictSingleVectorTestAt (ε : ℕ → ℤˣ) {k : ℕ} (A_k : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) : Prop :=
  let x := A_k.adjugate *ᵥ v
  strongSignChanges (A_k *ᵥ x) ≤ weakSignChanges x ∧
    (strongSignChanges (A_k *ᵥ x) = weakSignChanges x → weakSignChanges x < k →
      let r := weakSignChanges x
      let sgn : SignType :=
        SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
      firstStrongSign (A_k *ᵥ x) = sgn * firstNonzeroSign x ∧
        lastStrongSign (A_k *ᵥ x) = sgn * lastNonzeroSign x)

theorem hasStrictSingleVectorTestAt_def (ε : ℕ → ℤˣ) {k : ℕ} (A_k : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) :
    HasStrictSingleVectorTestAt ε A_k v ↔
      let x := A_k.adjugate *ᵥ v
      strongSignChanges (A_k *ᵥ x) ≤ weakSignChanges x ∧
        (strongSignChanges (A_k *ᵥ x) = weakSignChanges x → weakSignChanges x < k →
          let r := weakSignChanges x
          let sgn : SignType :=
            SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
          firstStrongSign (A_k *ᵥ x) = sgn * firstNonzeroSign x ∧
            lastStrongSign (A_k *ᵥ x) = sgn * lastNonzeroSign x) :=
  Iff.rfl

end Defs

/-! ### 2. Private algebraic and sign helpers -/

section PrivateHelpers

private lemma unitsInt_coe_sq_real (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma unitsInt_mul_pos_iff_sign_eq (u : ℤˣ) (a : ℝ) :
    0 < (u : ℝ) * a ↔ SignType.sign a = SignType.sign (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [sign_eq_one_iff]
  · simp [sign_eq_neg_one_iff]

private lemma sign_unitsInt_mul_self (u : ℤˣ) :
    SignType.sign (u : ℤ) * SignType.sign (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma neg_one_pow_sq_real (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

private lemma strictMono_card_le {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) : k ≤ n := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective

private lemma strictMono_fin_eq_id {p : ℕ} {f : Fin p → Fin p} (hf : StrictMono f) : f = id := by
  ext i
  have hle : ∀ a : Fin p, a.1 ≤ (f a).1 := fun a ↦ hf.id_le a
  let e : Fin p ≃ Fin p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
  have hsum : ∑ a : Fin p, (f a).1 = ∑ a : Fin p, a.1 :=
    Equiv.sum_comp e (fun a : Fin p ↦ a.1)
  exact ((Finset.sum_eq_sum_iff_of_le (fun a _ ↦ hle a)).mp hsum.symm i (Finset.mem_univ i)).symm

private lemma adjugate_checkerboard_pos {k : ℕ} {ε : ℕ → ℤˣ}
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : B.IsStrictlySignRegularOfOrderWith k ε) (i j : Fin (k + 1)) :
    0 < (-1 : ℝ) ^ (i.1 + j.1) * ((if k = 0 then (1 : ℤˣ) else ε k : ℤˣ) : ℝ) *
      B.adjugate i j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · fin_cases i; fin_cases j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Matrix.det_isEmpty]
  · rw [ite_eq_right (Nat.ne_of_gt hk)]
    simpa only [Nat.add_sub_cancel] using hB.adjugate_sign (show 2 ≤ k + 1 by omega) i j

private lemma isNonnegAlternating_alt (k : ℕ) (hk : 1 ≤ k) :
    IsNonnegAlternating (fun j : Fin k ↦ (-1 : ℝ) ^ j.1) := by
  refine ⟨fun h0 ↦ ?_, fun j ↦ by rw [neg_one_pow_sq_real]; exact zero_le_one⟩
  have h := congrFun h0 ⟨0, hk⟩
  simp at h

private lemma strongSignChanges_and_firstStrongSign_of_isNonnegAlternating {k : ℕ}
    {v : Fin (k + 1) → ℝ} (hv : IsNonnegAlternating v) :
    strongSignChanges v = k ∧ firstStrongSign v = 1 := by
  have hle : strongSignChanges v ≤ k := by
    simpa using strongSignChanges_le_sub_one_of_ne_zero hv.1
  have hnn : ∀ j : Fin (k + 1), 0 ≤ ((1 : ℤˣ) : ℝ) * (-1 : ℝ) ^ j.1 * v j := fun j ↦ by
    simpa using hv.2 j
  have hge : k ≤ strongSignChanges v :=
    (le_strongSignChanges_iff_exists_strictMono hv.1 k).mpr ⟨id, 1, strictMono_id, hnn⟩
  have heq : strongSignChanges v = k := le_antisymm hle hge
  have hfirst := sign_eq_firstStrongSign_of_strongSignChanges_eq hv.1 heq strictMono_id hnn
  exact ⟨heq, by simpa using hfirst.symm⟩

end PrivateHelpers

/-! ### 3. Core implications `(1) → (2)`, `(2) → (1)`, `(2) → (3)`, and `(3) → (1)` -/

section CoreImplications

/-- Every real `m × n` strictly sign-regular matrix with sign pattern `ε` satisfies strict
variation diminution with sign pattern `ε`. -/
theorem hasStrictVariationDiminutionWith_of_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    HasStrictVariationDiminutionWith ε A := by
  refine ⟨fun x hx ↦
      strongSignChanges_mulVec_le_of_isStrictlySignRegularOfOrderWith hx (hA.ofOrder _),
    fun x hAx_ne heq _ ↦ ?_⟩
  have hx : x ≠ 0 := fun h0 ↦ hAx_ne (by rw [h0, mulVec_zero])
  exact ⟨by
      simpa only [Units.val_mul] using
        firstStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith hx (hA.ofOrder _) hAx_ne heq,
    by
      simpa only [Units.val_mul] using
        lastStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith hx (hA.ofOrder _) hAx_ne heq⟩

/-- Direct proof that strict variation diminution with sign pattern `ε` implies strict sign
regularity with sign pattern `ε`, proceeding by strong induction on minor order via Cramer's
rule. -/
theorem isStrictlySignRegularWith_of_hasStrictVariationDiminutionWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hVD : HasStrictVariationDiminutionWith ε A) :
    A.IsStrictlySignRegularWith ε := by
  have hstep : ∀ s : ℕ, ∀ ⦃rows : Fin (s + 1) → Fin m⦄ ⦃cols : Fin (s + 1) → Fin n⦄,
      StrictMono rows → StrictMono cols →
      0 < (ε (s + 1) : ℝ) * (A.submatrix rows cols).det := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro rows cols hrows hcols
      let Ap := A.submatrix rows cols
      have hdet_ne : Ap.det ≠ 0 :=
        det_submatrix_ne_zero_of_strongSignChanges_mulVec_le hVD.1 hrows hcols
      let d : Fin (s + 1) → ℝ := fun j ↦ (-1 : ℝ) ^ j.1
      have hd_alt : IsNonnegAlternating d := isNonnegAlternating_alt (s + 1) (Nat.succ_pos s)
      obtain ⟨hd_strong, hd_first⟩ :=
        strongSignChanges_and_firstStrongSign_of_isNonnegAlternating hd_alt
      let z : Fin (s + 1) → ℝ := (Ap.det)⁻¹ • (Ap.adjugate *ᵥ d)
      have hAz : Ap *ᵥ z = d := by
        simp only [z, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
      have hz_ne : z ≠ 0 := fun h0 ↦ hd_alt.1 (by rw [← hAz, h0, mulVec_zero])
      let x := extendZero cols z
      have hx_ne : x ≠ 0 := mt (extendZero_eq_zero_iff hcols.injective z).mp hz_ne
      have hcomp : (A *ᵥ x) ∘ rows = d := by
        rw [mulVec_extendZero_comp A rows hcols.injective z, hAz]
      have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hd_alt.1 (by rw [← hcomp, h0]; rfl)
      have hchain1 : s ≤ strongSignChanges (A *ᵥ x) := by
        calc s = strongSignChanges d := hd_strong.symm
          _ = strongSignChanges ((A *ᵥ x) ∘ rows) := by rw [hcomp]
          _ ≤ strongSignChanges (A *ᵥ x) := strongSignChanges_comp_strictMono_le _ hrows
      have hchain2 : strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := hVD.1 x hx_ne
      have hchain3 : weakSignChanges x ≤ s := by
        rw [weakSignChanges_extendZero hcols z]
        simpa using weakSignChanges_le_sub_one z
      have hsAx : strongSignChanges (A *ᵥ x) = s := by omega
      have hwx : weakSignChanges x = s := by omega
      have hwz : weakSignChanges z = s := by rwa [weakSignChanges_extendZero hcols z] at hwx
      have hlt_min : weakSignChanges x < min m n := by
        rw [hwx]
        exact lt_min (lt_of_lt_of_le (Nat.lt_succ_self s) (strictMono_card_le hrows))
          (lt_of_lt_of_le (Nat.lt_succ_self s) (strictMono_card_le hcols))
      have hfirst := (hVD.2 x hAx_ne (hsAx.trans hwx.symm) hlt_min).1
      have hfirst_Ax : firstStrongSign (A *ᵥ x) = 1 := by
        have hcomp_eq := firstStrongSign_comp_strictMono_eq_of_eq hrows
          (by rw [hcomp]; exact hd_alt.1) (by rw [hcomp, hd_strong, hsAx])
        rw [← hcomp_eq, hcomp, hd_first]
      obtain ⟨idx, θ, hidx, hθ⟩ := (le_weakSignChanges_iff_exists_strictMono hz_ne s).mp hwz.ge
      have hidx_id : idx = id := strictMono_fin_eq_id hidx
      have hz0_ne : z 0 ≠ 0 := by
        have h0 := hθ 0
        rw [hidx_id] at h0
        intro hz0
        simp [hz0] at h0
      have hfirst_x : firstNonzeroSign x = SignType.sign (z 0) := by
        rw [firstNonzeroSign_extendZero hcols z, firstNonzeroSign_def, List.ofFn_succ,
          List.firstSign_cons_of_ne_zero _ hz0_ne]
      let ε₀ : ℤˣ := if s = 0 then 1 else ε s
      rw [hfirst_Ax, hfirst_x, hwx] at hfirst
      change (1 : SignType) = SignType.sign ((ε₀ * ε (s + 1) : ℤˣ) : ℤ) * SignType.sign (z 0)
        at hfirst
      have hz0_pos : 0 < ((ε₀ * ε (s + 1) : ℤˣ) : ℝ) * z 0 := by
        rw [unitsInt_mul_pos_iff_sign_eq]
        have hmul := congrArg (SignType.sign ((ε₀ * ε (s + 1) : ℤˣ) : ℤ) * ·) hfirst
        rw [mul_one, ← mul_assoc, sign_unitsInt_mul_self, one_mul] at hmul
        exact hmul.symm
      have hdet_z0 : Ap.det * z 0 =
          ∑ l : Fin (s + 1), (A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ)).det := by
        have h1 : Ap.det * z 0 = (Ap.adjugate *ᵥ d) 0 := by
          simp only [z, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]
        rw [h1]
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
        have hsub : Ap.submatrix l.succAbove (0 : Fin (s + 1)).succAbove =
            A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ) := by
          ext a b; simp [Ap]
        rw [hsub]
        simp only [Fin.val_zero, add_zero, d]
        calc
          (-1 : ℝ) ^ l.1 * (A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ)).det *
              (-1 : ℝ) ^ l.1
              = ((-1 : ℝ) ^ l.1 * (-1 : ℝ) ^ l.1) *
                  (A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ)).det := by ring
          _ = (A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ)).det := by
                rw [neg_one_pow_sq_real, one_mul]
      have hminor_pos : ∀ l : Fin (s + 1),
          0 < (ε₀ : ℝ) * (A.submatrix (rows ∘ l.succAbove) (cols ∘ Fin.succ)).det := by
        intro l
        rcases s with _ | s'
        · simp [ε₀, Matrix.det_isEmpty]
        · dsimp only [ε₀]
          rw [ite_eq_right (Nat.succ_ne_zero s')]
          exact ih s' (Nat.lt_succ_self s') (hrows.comp l.strictMono_succAbove)
            (hcols.comp Fin.strictMono_succ)
      have hprod_pos :
          0 < ((ε (s + 1) : ℝ) * Ap.det) * (((ε₀ * ε (s + 1) : ℤˣ) : ℝ) * z 0) := by
        have hEq : ((ε (s + 1) : ℝ) * Ap.det) * (((ε₀ * ε (s + 1) : ℤˣ) : ℝ) * z 0) =
            (ε₀ : ℝ) * (Ap.det * z 0) := by
          push_cast
          calc
            (ε (s + 1) : ℝ) * Ap.det * ((ε₀ : ℝ) * (ε (s + 1) : ℝ) * z 0)
                = ((ε (s + 1) : ℝ) * (ε (s + 1) : ℝ)) * ((ε₀ : ℝ) * (Ap.det * z 0)) := by ring
            _ = (ε₀ : ℝ) * (Ap.det * z 0) := by rw [unitsInt_coe_sq_real, one_mul]
        rw [hEq, hdet_z0, Finset.mul_sum]
        exact Finset.sum_pos (fun l _ ↦ hminor_pos l) ⟨0, Finset.mem_univ 0⟩
      exact pos_of_mul_pos_left hprod_pos hz0_pos.le
  intro k hk rows cols hrows hcols
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hstep s hrows hcols

/-- Strict variation diminution with sign pattern `ε` transfers to every order-preserving submatrix
`A.submatrix rows cols` (not necessarily square or contiguous) and every nonzero vector. -/
protected theorem HasStrictVariationDiminutionWith.submatrix {m n p q : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hVD : HasStrictVariationDiminutionWith ε A)
    {rows : Fin p → Fin m} {cols : Fin q → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) : HasStrictVariationDiminutionWith ε (A.submatrix rows cols) := by
  let B := A.submatrix rows cols
  refine ⟨?_, ?_⟩
  · intro z hz
    let x := extendZero cols z
    have hx : x ≠ 0 := mt (extendZero_eq_zero_iff hcols.injective z).mp hz
    have hcomp : (A *ᵥ x) ∘ rows = B *ᵥ z := mulVec_extendZero_comp A rows hcols.injective z
    calc strongSignChanges (B *ᵥ z)
        = strongSignChanges ((A *ᵥ x) ∘ rows) := by rw [hcomp]
      _ ≤ strongSignChanges (A *ᵥ x) := strongSignChanges_comp_strictMono_le _ hrows
      _ ≤ weakSignChanges x := hVD.1 x hx
      _ = weakSignChanges z := weakSignChanges_extendZero hcols z
  · intro z hBz_ne heq hlt
    change B *ᵥ z ≠ 0 at hBz_ne
    change strongSignChanges (B *ᵥ z) = weakSignChanges z at heq
    have hz : z ≠ 0 := fun h0 ↦ hBz_ne (by rw [h0, mulVec_zero])
    let x := extendZero cols z
    have hx : x ≠ 0 := mt (extendZero_eq_zero_iff hcols.injective z).mp hz
    have hcomp : (A *ᵥ x) ∘ rows = B *ᵥ z := mulVec_extendZero_comp A rows hcols.injective z
    have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hBz_ne (by rw [← hcomp, h0]; rfl)
    have hle1 : strongSignChanges (B *ᵥ z) ≤ strongSignChanges (A *ᵥ x) :=
      hcomp ▸ strongSignChanges_comp_strictMono_le (A *ᵥ x) hrows
    have hle2 : strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := hVD.1 x hx
    have hwx : weakSignChanges x = weakSignChanges z := weakSignChanges_extendZero hcols z
    have hs_eq : strongSignChanges (A *ᵥ x) = weakSignChanges x := by omega
    have hcomp_s : strongSignChanges ((A *ᵥ x) ∘ rows) = strongSignChanges (A *ᵥ x) := by
      rw [hcomp]; omega
    have hmin_le : min p q ≤ min m n :=
      min_le_min (strictMono_card_le hrows) (strictMono_card_le hcols)
    have hlt_mn : weakSignChanges x < min m n := hwx ▸ lt_of_lt_of_le hlt hmin_le
    obtain ⟨hfirst, hlast⟩ := hVD.2 x hAx_ne hs_eq hlt_mn
    rw [hwx] at hfirst hlast
    rw [← firstStrongSign_comp_strictMono_eq_of_eq hrows (hcomp ▸ hBz_ne) hcomp_s, hcomp,
      firstNonzeroSign_extendZero hcols z] at hfirst
    rw [← lastStrongSign_comp_strictMono_eq_of_eq hrows (hcomp ▸ hBz_ne) hcomp_s, hcomp,
      lastNonzeroSign_extendZero hcols z] at hlast
    exact ⟨hfirst, hlast⟩

/-- Strengthened `(2) → (3)`: under strict variation diminution with sign pattern `ε`, every
square submatrix `A.submatrix rows cols` (not necessarily contiguous) satisfies the strict
variation-diminution and endpoint-sign test for every nonzero vector `x : Fin k → ℝ` (and in
particular `HasStrictSingleVectorTestAt ε (A.submatrix rows cols) v` for every nonzero `v`). -/
theorem hasStrictSingleVectorTestAt_submatrix_of_hasStrictVariationDiminutionWith {m n k : ℕ}
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ} (hVD : HasStrictVariationDiminutionWith ε A)
    {rows : Fin k → Fin m} {cols : Fin k → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) {v : Fin k → ℝ} (hv : v ≠ 0) :
    HasStrictSingleVectorTestAt ε (A.submatrix rows cols) v := by
  let Ak := A.submatrix rows cols
  have hVD_k : HasStrictVariationDiminutionWith ε Ak := hVD.submatrix hrows hcols
  have hdet_ne : Ak.det ≠ 0 :=
    det_submatrix_ne_zero_of_strongSignChanges_mulVec_le hVD.1 hrows hcols
  let x := Ak.adjugate *ᵥ v
  have hAx_eq : Ak *ᵥ x = Ak.det • v := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAx_ne : Ak *ᵥ x ≠ 0 := by
    rw [hAx_eq]
    exact smul_ne_zero hdet_ne hv
  have hx_ne : x ≠ 0 := fun h0 ↦ hAx_ne (by rw [h0, mulVec_zero])
  refine ⟨hVD_k.1 x hx_ne, fun heq hlt ↦ ?_⟩
  exact hVD_k.2 x hAx_ne heq (by simpa only [min_self] using hlt)

/-- If every nonempty contiguous square submatrix `A_k` of `A` admits a nonzero nonnegative
alternating vector `v` passing `HasStrictSingleVectorTestAt ε A_k v`, then `A` is strictly
sign-regular with sign pattern `ε`. -/
theorem isStrictlySignRegularWith_of_contiguous_single_vector_test {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (htest : ∀ (k i₀ j₀ : ℕ), 1 ≤ k → (hi : i₀ + k ≤ m) → (hj : j₀ + k ≤ n) →
      ∃ v : Fin k → ℝ, IsNonnegAlternating v ∧
        HasStrictSingleVectorTestAt ε (A.contiguousSubmatrix k hi hj) v) :
    A.IsStrictlySignRegularWith ε := by
  have horder : ∀ k : ℕ, A.HasSignedContiguousMinorsOfOrderWith k ε := by
    intro k
    induction k with
    | zero =>
      intro r hr1 hr0 _ _ _ _
      exact absurd (hr1.trans hr0) (by decide)
    | succ k ih =>
      have hA_k : A.IsStrictlySignRegularOfOrderWith k ε :=
        (isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith k ε A).mpr ih
      intro r hr1 hrk i₀ j₀ hi hj
      rcases lt_or_eq_of_le hrk with hlt | rfl
      · exact ih hr1 (Nat.lt_succ_iff.mp hlt) hi hj
      · let B := A.contiguousSubmatrix (k + 1) hi hj
        have hB_k : B.IsStrictlySignRegularOfOrderWith k ε := by
          rw [show B = A.submatrix (fun a : Fin (k + 1) ↦ ⟨i₀ + a.1, by omega⟩)
              (fun b : Fin (k + 1) ↦ ⟨j₀ + b.1, by omega⟩) from contiguousSubmatrix_def A _ hi hj]
          exact hA_k.submatrix (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
            (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega)
        obtain ⟨v, hv, hB_test⟩ := htest (k + 1) i₀ j₀ (Nat.succ_pos k) hi hj
        let ε₀ : ℤˣ := if k = 0 then 1 else ε k
        let x := B.adjugate *ᵥ v
        have hv_nz : ∃ j₁ : Fin (k + 1), v j₁ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv.1 (funext hall)
        obtain ⟨j₁, hj₁⟩ := hv_nz
        have hx_pos : ∀ i : Fin (k + 1), 0 < (ε₀ : ℝ) * (-1 : ℝ) ^ i.1 * x i := by
          intro i
          have hexp : (ε₀ : ℝ) * (-1 : ℝ) ^ i.1 * x i =
              ∑ j : Fin (k + 1),
                ((-1 : ℝ) ^ (i.1 + j.1) * (ε₀ : ℝ) * B.adjugate i j) *
                  ((-1 : ℝ) ^ j.1 * v j) := by
            simp only [x, mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]
            calc
              (ε₀ : ℝ) * (-1 : ℝ) ^ i.1 * (B.adjugate i j * v j)
                  = (-1 : ℝ) ^ i.1 * ((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1) *
                      (ε₀ : ℝ) * B.adjugate i j * v j := by rw [neg_one_pow_sq_real, mul_one]; ring
              _ = (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1 * (ε₀ : ℝ) * B.adjugate i j *
                    ((-1 : ℝ) ^ j.1 * v j) := by ring
          rw [hexp]
          refine Finset.sum_pos'
            (fun j _ ↦ mul_nonneg (adjugate_checkerboard_pos hB_k i j).le (hv.2 j))
            ⟨j₁, Finset.mem_univ j₁, mul_pos (adjugate_checkerboard_pos hB_k i j₁) ?_⟩
          exact lt_of_le_of_ne (hv.2 j₁) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hj₁).symm
        have hx_ne : x ≠ 0 := fun h0 ↦ by
          have h := hx_pos 0
          rw [h0] at h
          simp at h
        have hwx : weakSignChanges x = k :=
          le_antisymm (by simpa using weakSignChanges_le_sub_one x)
            ((le_weakSignChanges_iff_exists_strictMono hx_ne k).mpr
              ⟨id, ε₀, strictMono_id, hx_pos⟩)
        have hx_first : firstNonzeroSign x = SignType.sign (ε₀ : ℤ) :=
          (sign_eq_firstNonzeroSign_of_weakSignChanges_eq hwx strictMono_id hx_pos).symm
        have hBx_eq : B *ᵥ x = B.det • v := by
          simp only [x, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        have hdet_ne : B.det ≠ 0 := by
          intro hdet0
          have hs_le : strongSignChanges (B *ᵥ x) ≤ weakSignChanges x := hB_test.1
          rw [hBx_eq, hdet0, zero_smul, strongSignChanges_zero, hwx] at hs_le
          omega
        obtain ⟨hv_strong, hv_first⟩ :=
          strongSignChanges_and_firstStrongSign_of_isNonnegAlternating hv
        have hs_eq : strongSignChanges (B *ᵥ x) = weakSignChanges x := by
          rw [hBx_eq, strongSignChanges_smul_of_ne_zero hdet_ne v, hv_strong, hwx]
        have hwx_lt : weakSignChanges x < k + 1 := by rw [hwx]; exact Nat.lt_succ_self k
        have hfirst := (hB_test.2 hs_eq hwx_lt).1
        rw [hBx_eq, firstStrongSign_smul, hv_first, mul_one, hwx, hx_first] at hfirst
        rw [unitsInt_mul_pos_iff_sign_eq, hfirst]
        change SignType.sign ((ε₀ * ε (k + 1) : ℤˣ) : ℤ) * SignType.sign (ε₀ : ℤ) = _
        rw [Units.val_mul, sign_mul, mul_right_comm, sign_unitsInt_mul_self, one_mul]
  rw [isStrictlySignRegularWith_iff_hasSignedContiguousMinorsWith]
  intro r hr1 i₀ j₀ hi hj
  exact horder r hr1 le_rfl hi hj

end CoreImplications

/-! ### 4. Main characterizations and concrete witness -/

section MainTheorems

/-- **Single-vector and variation-diminution characterization of strict sign regularity with a
prescribed sign pattern**: given any fixed family of nonzero nonnegative alternating vectors `v`
(one for each nonempty contiguous square submatrix of `A`), the following are equivalent:
1. `A` is strictly sign-regular with sign pattern `ε`.
2. `A` satisfies strict variation diminution with sign pattern `ε`
   (`HasStrictVariationDiminutionWith`).
3. Every nonempty contiguous square submatrix `A_k` of `A` passes the single-vector test
   `HasStrictSingleVectorTestAt` at `adj(A_k) v`. -/
theorem isStrictlySignRegularWith_tfae {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ → ℤˣ)
    (v : ∀ (k i₀ j₀ : ℕ), 1 ≤ k → i₀ + k ≤ m → j₀ + k ≤ n → (Fin k → ℝ))
    (hv : ∀ k i₀ j₀ hk hi hj, IsNonnegAlternating (v k i₀ j₀ hk hi hj)) :
    List.TFAE
      [A.IsStrictlySignRegularWith ε,
       HasStrictVariationDiminutionWith ε A,
       ∀ (k i₀ j₀ : ℕ) (hk : 1 ≤ k) (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
         HasStrictSingleVectorTestAt ε (A.contiguousSubmatrix k hi hj)
           (v k i₀ j₀ hk hi hj)] := by
  tfae_have 1 → 2 := hasStrictVariationDiminutionWith_of_isStrictlySignRegularWith
  tfae_have 2 → 3 := fun hVD k i₀ j₀ hk hi hj ↦ by
    rw [contiguousSubmatrix_def]
    exact hasStrictSingleVectorTestAt_submatrix_of_hasStrictVariationDiminutionWith hVD
      (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
      (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega)
      (hv k i₀ j₀ hk hi hj).1
  tfae_have 3 → 1 := fun htest ↦ isStrictlySignRegularWith_of_contiguous_single_vector_test
    fun k i₀ j₀ hk hi hj ↦ ⟨v k i₀ j₀ hk hi hj, hv k i₀ j₀ hk hi hj, htest k i₀ j₀ hk hi hj⟩
  tfae_finish

/-- Universally quantified single-vector form of the strict sign-regularity equivalence:
`IsStrictlySignRegularWith ε`, `HasStrictVariationDiminutionWith ε`, and passing
`HasStrictSingleVectorTestAt` on every nonempty contiguous square submatrix for all nonzero
nonnegative alternating vectors are equivalent. -/
theorem isStrictlySignRegularWith_tfae_forall {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ε : ℕ → ℤˣ) :
    List.TFAE
      [A.IsStrictlySignRegularWith ε,
       HasStrictVariationDiminutionWith ε A,
       ∀ (k i₀ j₀ : ℕ), 1 ≤ k → (hi : i₀ + k ≤ m) → (hj : j₀ + k ≤ n) →
         ∀ v : Fin k → ℝ, IsNonnegAlternating v →
           HasStrictSingleVectorTestAt ε (A.contiguousSubmatrix k hi hj) v] := by
  tfae_have 1 → 2 := hasStrictVariationDiminutionWith_of_isStrictlySignRegularWith
  tfae_have 2 → 3 := fun hVD k i₀ j₀ _ hi hj v hv ↦ by
    rw [contiguousSubmatrix_def]
    exact hasStrictSingleVectorTestAt_submatrix_of_hasStrictVariationDiminutionWith hVD
      (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
      (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega)
      hv.1
  tfae_have 3 → 1 := fun htest ↦ isStrictlySignRegularWith_of_contiguous_single_vector_test
    fun k i₀ j₀ hk hi hj ↦
      ⟨fun j ↦ (-1 : ℝ) ^ j.1, isNonnegAlternating_alt k hk,
        htest k i₀ j₀ hk hi hj _ (isNonnegAlternating_alt k hk)⟩
  tfae_finish

/-- Existentially quantified single-vector form of the strict sign-regularity equivalence:
`IsStrictlySignRegularWith ε`, `HasStrictVariationDiminutionWith ε`, and the existence on every
nonempty contiguous square submatrix of some nonzero nonnegative alternating vector passing
`HasStrictSingleVectorTestAt` are equivalent. -/
theorem isStrictlySignRegularWith_tfae_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ε : ℕ → ℤˣ) :
    List.TFAE
      [A.IsStrictlySignRegularWith ε,
       HasStrictVariationDiminutionWith ε A,
       ∀ (k i₀ j₀ : ℕ), 1 ≤ k → (hi : i₀ + k ≤ m) → (hj : j₀ + k ≤ n) →
         ∃ v : Fin k → ℝ, IsNonnegAlternating v ∧
           HasStrictSingleVectorTestAt ε (A.contiguousSubmatrix k hi hj) v] := by
  tfae_have 1 → 2 := hasStrictVariationDiminutionWith_of_isStrictlySignRegularWith
  tfae_have 2 → 3 := fun hVD k i₀ j₀ hk hi hj ↦
    ⟨fun j ↦ (-1 : ℝ) ^ j.1, isNonnegAlternating_alt k hk, by
      rw [contiguousSubmatrix_def]
      exact hasStrictSingleVectorTestAt_submatrix_of_hasStrictVariationDiminutionWith hVD
        (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
        (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega)
        (isNonnegAlternating_alt k hk).1⟩
  tfae_have 3 → 1 := isStrictlySignRegularWith_of_contiguous_single_vector_test
  tfae_finish

/-- Pattern-free single-vector contiguous-submatrix characterization of strict sign regularity:
given any fixed family of nonzero nonnegative alternating vectors `v`, `A` is strictly sign-regular
if and only if there exists a sign pattern `ε : ℕ → ℤˣ` for which every nonempty contiguous square
submatrix of `A` passes `HasStrictSingleVectorTestAt` at `adj(A_k) v`. -/
theorem isStrictlySignRegular_iff_exists_pattern_contiguous_single_vector_test {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (v : ∀ (k i₀ j₀ : ℕ), 1 ≤ k → i₀ + k ≤ m → j₀ + k ≤ n → (Fin k → ℝ))
    (hv : ∀ k i₀ j₀ hk hi hj, IsNonnegAlternating (v k i₀ j₀ hk hi hj)) :
    A.IsStrictlySignRegular ↔
      ∃ ε : ℕ → ℤˣ,
        ∀ (k i₀ j₀ : ℕ) (hk : 1 ≤ k) (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
          HasStrictSingleVectorTestAt ε (A.contiguousSubmatrix k hi hj)
            (v k i₀ j₀ hk hi hj) :=
  exists_congr fun ε ↦ (isStrictlySignRegularWith_tfae A ε v hv).out 1 3

/-- Concrete intended-domain witness on `Fin 3 × Fin 3`: there exists a real `3 × 3` matrix that
is strictly sign-regular with alternating sign pattern `(1, -1, 1)` (`fun k ↦ (-1) ^ (k - 1)`),
not totally positive, and simultaneously satisfies all three equivalent characterizations with fixed
alternating test vectors `j ↦ (-1) ^ j`. -/
theorem exists_isStrictlySignRegularWith_tfae_witness_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      let ε : ℕ → ℤˣ := fun k ↦ (-1) ^ (k - 1)
      let v : ∀ (k i₀ j₀ : ℕ), 1 ≤ k → i₀ + k ≤ 3 → j₀ + k ≤ 3 → (Fin k → ℝ) :=
        fun _ _ _ _ _ _ j ↦ (-1 : ℝ) ^ j.1
      ¬ A.IsTotallyPositive ∧
        A.IsStrictlySignRegularWith ε ∧
        HasStrictVariationDiminutionWith ε A ∧
        ∀ (k i₀ j₀ : ℕ) (hk : 1 ≤ k) (hi : i₀ + k ≤ 3) (hj : j₀ + k ≤ 3),
          HasStrictSingleVectorTestAt ε (A.contiguousSubmatrix k hi hj)
            (v k i₀ j₀ hk hi hj) := by
  obtain ⟨A, hSSR, hNotTP⟩ := exists_isStrictlySignRegularWith_alt_finThree
  let ε : ℕ → ℤˣ := fun k ↦ (-1) ^ (k - 1)
  let v : ∀ (k i₀ j₀ : ℕ), 1 ≤ k → i₀ + k ≤ 3 → j₀ + k ≤ 3 → (Fin k → ℝ) :=
    fun _ _ _ _ _ _ j ↦ (-1 : ℝ) ^ j.1
  have hv : ∀ k i₀ j₀ hk hi hj, IsNonnegAlternating (v k i₀ j₀ hk hi hj) :=
    fun k _ _ hk _ _ ↦ isNonnegAlternating_alt k hk
  have htfae := isStrictlySignRegularWith_tfae A ε v hv
  exact ⟨A, hNotTP, hSSR, (htfae.out 1 2).mp hSSR, (htfae.out 1 3).mp hSSR⟩

end MainTheorems

end Papers.arxiv_2307_11822
