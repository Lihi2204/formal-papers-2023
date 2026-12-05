module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2308_03857.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pólya Urn Replacement Matrix for Random $m$-ary Hooking Networks

This module constructs the `(mk) × (mk)` block replacement matrix `A` associated with an `m`-ary
hooking network (Bhutani, Kalpathy, and Mahmoud, `arXiv:2308.03857v1`, Section 3) over an
arbitrary commutative ring `R`, establishes its row-sum balance `θ = m τ₀ - m - 1`, proves the
pathwise urn balance equation `Xₙ = Aᵀ Yₙ + X₀` along any valid hooking trajectory, constructs
the explicit closed-form inverse `(Aᵀ)⁻¹` whenever `λ₁ = m τ₀ - m - 1 ≠ 0`, and verifies the
`6 × 6` ternary replacement matrix of Example 3.1.

## Main declarations

* `Papers.arxiv_2308_03857.blockH`, `blockHPrime`, `blockHPrime_eq_blockH_add`: the `k × k`
  top-left block `Hₖ` and sub-row blocks `H'ₖ = Hₖ + m Iₖ`.
* `Papers.arxiv_2308_03857.replacementMatrix`: the `(mk) × (mk)` block replacement matrix `A`
  indexed by `Fin m × Fin k`.
* `Papers.arxiv_2308_03857.balanceFactor`, `replacementMatrix_rowSum`: constant row sum
  `θ = m τ₀ - m - 1` of the replacement matrix.
* `Papers.arxiv_2308_03857.ValidHookingTrajectory.virtualVec_eq_transpose_mulVec_drawVec_add`:
  pathwise urn balance identity `Xₙ = Aᵀ Yₙ + X₀`.
* `Papers.arxiv_2308_03857.replacementMatrixTransposeInv`,
  `replacementMatrix_transpose_mul_inv`, `inv_mul_replacementMatrix_transpose`: explicit
  closed-form inverse `(Aᵀ)⁻¹` over any characteristic-zero field when `0 < m` and
  `balanceFactor mult m ≠ 0`.
* `Papers.arxiv_2308_03857.example_ternary_replacementMatrix`: verification of Example 3.1.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 3 (`\label{Sec:urnunderlying}`, lines 904--1014): `blockH`, `blockHPrime`,
  `blockHPrime_eq_blockH_add`, `replacementMatrix`, `balanceFactor`, `replacementMatrix_rowSum`,
  `example_ternary_replacementMatrix`.
* Section 4 (`\label{Eq:XnYn}`, Footnote 1, lines 1261--1336):
  `ValidHookingTrajectory.virtualVec_eq_transpose_mulVec_drawVec_add`,
  `replacementMatrixTransposeInv`, `replacementMatrix_transpose_mul_inv`,
  `inv_mul_replacementMatrix_transpose`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_03857

section MatrixBlocks

variable {R : Type*} [CommRing R] {m k : ℕ}

/-- Top-left `k × k` block `Hₖ` of the `m`-ary hooking network replacement matrix, whose `(r, c)`
entry is `m (n_c - δ_{r,c} - δ_{c,i})`. -/
def blockH (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c ↦
    (m : R) * ((mult c : R) - (if r = c then 1 else 0) - (if c = i then 1 else 0))

/-- Entrywise evaluation of `blockH`. -/
@[simp]
theorem blockH_apply (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (r c : Fin k) :
    blockH (R := R) mult i m r c =
      (m : R) * ((mult c : R) - (if r = c then 1 else 0) - (if c = i then 1 else 0)) := by rfl

/-- Sub-row `k × k` block `H'ₖ = Hₖ + m Iₖ`, whose `(r, c)` entry is `m (n_c - δ_{c,i})`. -/
def blockHPrime (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun _ c ↦ (m : R) * ((mult c : R) - (if c = i then 1 else 0))

/-- Entrywise evaluation of `blockHPrime`. -/
@[simp]
theorem blockHPrime_apply (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (r c : Fin k) :
    blockHPrime (R := R) mult i m r c =
      (m : R) * ((mult c : R) - (if c = i then 1 else 0)) := by rfl

/-- Relation `H'ₖ = Hₖ + m Iₖ` (`\label{Sec:urnunderlying}`, line 942). -/
theorem blockHPrime_eq_blockH_add (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    blockHPrime (R := R) mult i m =
      blockH mult i m + (m : R) • (1 : Matrix (Fin k) (Fin k) R) := by
  ext r c
  simp only [blockHPrime_apply, Matrix.add_apply, blockH_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- All rows of `blockHPrime` are identical. -/
theorem blockHPrime_row_const (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (r₁ r₂ c : Fin k) :
    blockHPrime (R := R) mult i m r₁ c = blockHPrime (R := R) mult i m r₂ c := by rfl

/-- Full `(mk) × (mk)` replacement matrix `A` of the Pólya urn underlying an `m`-ary hooking
network, indexed by `(recruitmentCount, degreeClass) : Fin m × Fin k`. -/
def replacementMatrix (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) R :=
  Matrix.of fun p q ↦
    if p.1.val = 0 ∧ q.1.val = 0 then
      blockH mult i m p.2 q.2
    else if 0 < p.1.val ∧ q.1.val = 0 then
      blockHPrime mult i m p.2 q.2
    else if 0 < p.1.val ∧ p.1 = q.1 then
      -((m - p.1.val : ℕ) : R) * (if p.2 = q.2 then 1 else 0)
    else if q.1.val = p.1.val + 1 then
      ((m - 1 - p.1.val : ℕ) : R) * (if p.2 = q.2 then 1 else 0)
    else
      0

/-- Entrywise evaluation of `replacementMatrix`. -/
@[simp]
theorem replacementMatrix_apply (mult : Fin k → ℕ) (i : Fin k) (m : ℕ)
    (p q : Fin m × Fin k) :
    replacementMatrix (R := R) mult i m p q =
      if p.1.val = 0 ∧ q.1.val = 0 then
        blockH mult i m p.2 q.2
      else if 0 < p.1.val ∧ q.1.val = 0 then
        blockHPrime mult i m p.2 q.2
      else if 0 < p.1.val ∧ p.1 = q.1 then
        -((m - p.1.val : ℕ) : R) * (if p.2 = q.2 then 1 else 0)
      else if q.1.val = p.1.val + 1 then
        ((m - 1 - p.1.val : ℕ) : R) * (if p.2 = q.2 then 1 else 0)
      else
        0 := by rfl

/-- Balance factor `θ = m τ₀ - m - 1` (the constant row sum and principal eigenvalue of `A`). -/
def balanceFactor (mult : Fin k → ℕ) (m : ℕ) : R :=
  (m : R) * (∑ j : Fin k, (mult j : R)) - (m : R) - 1

/-- Unfolding lemma for `balanceFactor`. -/
theorem balanceFactor_def (mult : Fin k → ℕ) (m : ℕ) :
    balanceFactor (R := R) mult m =
      (m : R) * (∑ j : Fin k, (mult j : R)) - (m : R) - 1 := by rfl

/-- Every row of `blockH` sums to `m τ₀ - 2 m`. -/
theorem sum_blockH_row (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (r : Fin k) :
    ∑ c : Fin k, blockH (R := R) mult i m r c =
      (m : R) * (∑ j : Fin k, (mult j : R)) - 2 * (m : R) := by
  simp only [blockH_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Every row of `blockHPrime` sums to `m τ₀ - m`. -/
theorem sum_blockHPrime_row (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) (r : Fin k) :
    ∑ c : Fin k, blockHPrime (R := R) mult i m r c =
      (m : R) * (∑ j : Fin k, (mult j : R)) - (m : R) := by
  simp only [blockHPrime_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- The replacement matrix is balanced: every row of `replacementMatrix mult i m` sums to
`balanceFactor mult m = m τ₀ - m - 1` when `0 < m`. -/
theorem replacementMatrix_rowSum (mult : Fin k → ℕ) (i : Fin k) {m : ℕ} (hm : 0 < m)
    (p : Fin m × Fin k) :
    ∑ q : Fin m × Fin k, replacementMatrix (R := R) mult i m p q = balanceFactor mult m := by
  rcases p with ⟨s, r⟩
  rw [Fintype.sum_prod_type]
  let s₀ : Fin m := ⟨0, hm⟩
  by_cases hs0 : s.val = 0
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have h0 : ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s₀, c) =
        ∑ c : Fin k, blockH mult i m r c :=
      Finset.sum_congr rfl fun c _ ↦ by simp [s₀, hs0]
    rw [h0, sum_blockH_row]
    by_cases hm1 : m = 1
    · have herase : (Finset.univ.erase s₀ : Finset (Fin m)) = ∅ := by
        ext t
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
          not_not]
        exact Fin.ext (by omega)
      rw [herase, Finset.sum_empty]
      simp only [balanceFactor_def, hm1, Nat.cast_one]
      ring
    · have hm2 : 1 < m := by omega
      let s₁ : Fin m := ⟨1, hm2⟩
      have hs₁_mem : s₁ ∈ Finset.univ.erase s₀ := by
        simp [s₀, s₁, Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ hs₁_mem]
      have h1 : ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s₁, c) =
          ((m - 1 : ℕ) : R) := by
        have hterm : ∀ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s₁, c) =
            if r = c then ((m - 1 : ℕ) : R) else 0 := by
          intro c
          by_cases hrc : r = c <;> simp [hrc, hs0, s₁]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hrest : ∑ t ∈ (Finset.univ.erase s₀).erase s₁,
          ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (t, c) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        have ht0 : t.val ≠ 0 := fun h ↦ ht.2 (Fin.ext h)
        have ht1 : t.val ≠ 1 := fun h ↦ ht.1 (Fin.ext h)
        simp [hs0, ht0, ht1]
      rw [h1, hrest, Nat.cast_sub hm, Nat.cast_one, balanceFactor_def]
      ring
  · have hspos : 0 < s.val := Nat.pos_of_ne_zero hs0
    have hs_mem : s ∈ Finset.univ.erase s₀ := by
      simp [s₀, hs0, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
      ← Finset.add_sum_erase _ _ hs_mem]
    have h0 : ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s₀, c) =
        ∑ c : Fin k, blockHPrime mult i m r c :=
      Finset.sum_congr rfl fun c _ ↦ by simp [s₀, hs0, hspos]
    have hs_diag : ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s, c) =
        -((m - s.val : ℕ) : R) := by
      have hterm : ∀ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s, c) =
          if r = c then -((m - s.val : ℕ) : R) else 0 := by
        intro c
        simp only [replacementMatrix_apply, hs0, hspos, and_self, and_false, ↓reduceIte]
        split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h0, sum_blockHPrime_row, hs_diag]
    by_cases hlast : s.val + 1 = m
    · have hrest : ∑ t ∈ (Finset.univ.erase s₀).erase s,
          ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (t, c) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        have ht0 : t.val ≠ 0 := fun h ↦ ht.2 (Fin.ext h)
        have hts : s ≠ t := Ne.symm ht.1
        have hts1 : t.val ≠ s.val + 1 := by omega
        simp [hs0, ht0, hts, hts1]
      have hsub1 : m - s.val = 1 := by omega
      rw [hrest, hsub1, Nat.cast_one, balanceFactor_def]
      ring
    · have hlt : s.val + 1 < m := by omega
      let s_next : Fin m := ⟨s.val + 1, hlt⟩
      have hnext_mem : s_next ∈ (Finset.univ.erase s₀).erase s := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have : s.val + 1 = s.val := congrArg Fin.val h; omega
        · have : s.val + 1 = 0 := congrArg Fin.val h; omega
      rw [← Finset.add_sum_erase _ _ hnext_mem]
      have hnext : ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s_next, c) =
          ((m - 1 - s.val : ℕ) : R) := by
        have hne : s ≠ s_next := fun h ↦ by
          have : s.val = s.val + 1 := congrArg Fin.val h
          omega
        have hterm : ∀ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (s_next, c) =
            if r = c then ((m - 1 - s.val : ℕ) : R) else 0 := by
          intro c
          by_cases hrc : r = c <;> simp [hrc, hs0, hspos, hne, s_next]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hrest : ∑ t ∈ ((Finset.univ.erase s₀).erase s).erase s_next,
          ∑ c : Fin k, replacementMatrix (R := R) mult i m (s, r) (t, c) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        have ht1 : t.val ≠ s.val + 1 := fun h ↦ ht.1 (Fin.ext h)
        have hts : s ≠ t := Ne.symm ht.2.1
        have ht0 : t.val ≠ 0 := fun h ↦ ht.2.2 (Fin.ext h)
        simp [hs0, ht0, hts, ht1]
      rw [hnext, hrest, Nat.cast_sub (le_of_lt s.isLt), Nat.cast_sub (by omega),
        Nat.cast_sub hm, Nat.cast_one, balanceFactor_def]
      ring

end MatrixBlocks

/-! ### Pathwise Urn Balance Equation (`Xₙ = Aᵀ Yₙ + X₀`) -/

section PathwiseUrn

variable {m k n : ℕ}

/-- Single-step increment of `virtualVec` under a valid `hookingStep` equals the corresponding
column of `Aᵀ`. -/
theorem virtualVec_hookingStep_sub {mult : Fin k → ℕ} {i : Fin k}
    (hmult : ∀ j, 0 < mult j) {st : HookingState m k} {c : Fin m × Fin k}
    (hc : 0 < st.activeCount c.1 c.2) (p : Fin m × Fin k) :
    (hookingStep mult i st c).virtualVec p - st.virtualVec p =
      (replacementMatrix (R := ℝ) mult i m)ᵀ p c := by
  rcases p with ⟨s, l⟩
  rcases c with ⟨sc, jc⟩
  simp only [HookingState.virtualVec_apply, hookingStep_activeCount, Matrix.transpose_apply,
    replacementMatrix_apply]
  have hdec_le : (if s = sc ∧ l = jc then 1 else 0) ≤ st.activeCount s l := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact hc
    · exact Nat.zero_le _
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hdec_le]
  by_cases hs0 : s.val = 0
  · have hns : ¬ (s.val = sc.val + 1 ∧ l = jc) := by omega
    rw [if_congr (show (s.val = sc.val + 1 ∧ l = jc) ↔ False from iff_false_intro hns) rfl rfl]
    by_cases hsc0 : sc.val = 0
    · have hs_eq : s = sc := Fin.ext (hs0.trans hsc0.symm)
      subst hs_eq
      simp only [hs0, true_and, ↓reduceIte, blockH_apply, Nat.sub_zero, Nat.cast_zero, add_zero]
      by_cases hli : l = i <;> by_cases hlj : l = jc
      · subst hli; subst hlj
        simp only [↓reduceIte, Nat.cast_one, Nat.cast_sub (hmult l)]
        ring
      · subst hli
        have hjc : jc ≠ l := Ne.symm hlj
        simp only [hlj, hjc, ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_sub (hmult l)]
        ring
      · subst hlj
        simp only [hli, ↓reduceIte, Nat.cast_one]
        ring
      · have hjc : jc ≠ l := Ne.symm hlj
        simp only [hli, hlj, hjc, ↓reduceIte, Nat.cast_zero]
        ring
    · have hscpos : 0 < sc.val := Nat.pos_of_ne_zero hsc0
      have hs_ne : s ≠ sc := fun h ↦ hsc0 ((congrArg Fin.val h).symm.trans hs0)
      simp only [hs0, hsc0, hscpos, hs_ne, false_and, and_true, ↓reduceIte, blockHPrime_apply,
        Nat.sub_zero, Nat.cast_zero, sub_zero, add_zero]
      by_cases hli : l = i
      · subst hli
        simp only [↓reduceIte, Nat.cast_one, Nat.cast_sub (hmult l)]
        ring
      · simp only [hli, ↓reduceIte]
        ring
  · have hspos : 0 < s.val := Nat.pos_of_ne_zero hs0
    simp only [hs0, and_false, ↓reduceIte, Nat.cast_zero, add_zero]
    by_cases hsc0 : sc.val = 0
    · have hs_ne : s ≠ sc := fun h ↦ hs0 ((congrArg Fin.val h).trans hsc0)
      have hsc_ne : sc ≠ s := Ne.symm hs_ne
      simp only [hsc0, hs_ne, hsc_ne, lt_irrefl, false_and, ↓reduceIte, Nat.cast_zero, sub_zero,
        zero_add, Nat.sub_zero]
      by_cases hs1 : s.val = 1
      · have hw : m - 1 = m - s.val := by omega
        by_cases hlj : l = jc
        · subst hlj
          simp only [hs1, and_self, ↓reduceIte, Nat.cast_one, hw]
          ring
        · have hjc : jc ≠ l := Ne.symm hlj
          simp only [hs1, hlj, hjc, and_false, ↓reduceIte, Nat.cast_zero]
          ring
      · simp only [hs1, false_and, ↓reduceIte, Nat.cast_zero]
        ring
    · have hscpos : 0 < sc.val := Nat.pos_of_ne_zero hsc0
      simp only [hscpos, true_and]
      by_cases hs_eq : s = sc
      · subst hs_eq
        have hnot_succ : s.val ≠ s.val + 1 := by omega
        simp only [hnot_succ, false_and, ↓reduceIte, Nat.cast_zero, add_zero]
        by_cases hlj : l = jc
        · subst hlj
          simp only [and_self, ↓reduceIte, Nat.cast_one]
          ring
        · have hjc : jc ≠ l := Ne.symm hlj
          simp only [hlj, hjc, and_false, ↓reduceIte, Nat.cast_zero]
          ring
      · have hsc_ne : sc ≠ s := Ne.symm hs_eq
        simp only [hs_eq, hsc_ne, false_and, ↓reduceIte, Nat.cast_zero, sub_zero]
        by_cases hsucc : s.val = sc.val + 1
        · have hw : m - 1 - sc.val = m - s.val := by omega
          by_cases hlj : l = jc
          · subst hlj
            simp only [hsucc, and_self, ↓reduceIte, Nat.cast_one, hw]
            ring
          · have hjc : jc ≠ l := Ne.symm hlj
            simp only [hsucc, hlj, hjc, and_false, ↓reduceIte, Nat.cast_zero]
            ring
        · simp only [hsucc, false_and, ↓reduceIte, Nat.cast_zero]
          ring

/-- Pathwise Pólya urn balance equation `Xₙ = Aᵀ Yₙ + X₀` (`\label{Eq:XnYn}`, line 1328)
holding at every step `t` along any valid trajectory. -/
theorem ValidHookingTrajectory.virtualVec_eq_transpose_mulVec_drawVec_add
    {mult : Fin k → ℕ} {i : Fin k} (T : ValidHookingTrajectory mult i m n)
    (hmult : ∀ j, 0 < mult j) (t : Fin (n + 1)) :
    (T.state t).virtualVec =
      (replacementMatrix (R := ℝ) mult i m)ᵀ *ᵥ (T.state t).drawVec +
        (initialState mult m).virtualVec := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    have h0 : (⟨0, ht⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, T.init_eq]
    ext p
    simp [Matrix.mulVec, dotProduct]
  | succ t ih =>
    have hts : t < n := Nat.lt_of_succ_lt_succ ht
    let idx : Fin n := ⟨t, hts⟩
    have hsucc : (⟨t + 1, ht⟩ : Fin (n + 1)) = idx.succ := rfl
    ext p
    have hstep := virtualVec_hookingStep_sub (mult := mult) (i := i) hmult
      (T.valid_choice idx) p
    have hprev := congrFun (ih (Nat.lt_succ_of_lt hts)) p
    rw [hsucc, T.step_eq idx]
    have hdraw : (hookingStep mult i (T.state idx.castSucc) (T.choice idx)).drawVec =
        fun q ↦ (T.state idx.castSucc).drawVec q + if q = T.choice idx then 1 else 0 := by
      ext ⟨sq, lq⟩
      simp only [HookingState.drawVec_apply, hookingStep_drawCount, Nat.cast_add]
      congr 1
      have hiff : (sq = (T.choice idx).1 ∧ lq = (T.choice idx).2) ↔ (sq, lq) = T.choice idx :=
        ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hprev ⊢
    rw [hdraw]
    have hmul :
        (∑ q : Fin m × Fin k,
          (replacementMatrix (R := ℝ) mult i m)ᵀ p q *
            ((T.state idx.castSucc).drawVec q + if q = T.choice idx then 1 else 0)) =
        (∑ q : Fin m × Fin k,
          (replacementMatrix (R := ℝ) mult i m)ᵀ p q * (T.state idx.castSucc).drawVec q) +
        (replacementMatrix (R := ℝ) mult i m)ᵀ p (T.choice idx) := by
      have hexp : ∀ q : Fin m × Fin k,
          (replacementMatrix (R := ℝ) mult i m)ᵀ p q *
            ((T.state idx.castSucc).drawVec q + if q = T.choice idx then 1 else 0) =
          (replacementMatrix (R := ℝ) mult i m)ᵀ p q * (T.state idx.castSucc).drawVec q +
            if q = T.choice idx then (replacementMatrix (R := ℝ) mult i m)ᵀ p q else 0 := by
        intro q
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hmul]
    dsimp [idx] at hstep hprev ⊢
    linarith

end PathwiseUrn

/-! ### Explicit Inverse of `Aᵀ` (`\label{Eq:Yn}`, Footnote 1) -/

section InverseTranspose

variable {F : Type*} [Field F] {m k : ℕ}

/-- Explicit closed-form inverse `(Aᵀ)⁻¹` of the transposed replacement matrix over any
characteristic-zero field `F` when `0 < m` and `λ₁ = balanceFactor mult m ≠ 0`. -/
noncomputable def replacementMatrixTransposeInv (mult : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) F :=
  Matrix.of fun p q ↦
    ((mult p.2 : F) - (if p.2 = i then 1 else 0)) / balanceFactor mult m -
      if p.2 = q.2 then
        if q.1.val = 0 then 1 / (m : F)
        else if q.1.val ≤ p.1.val then 1 / ((m - q.1.val : ℕ) : F)
        else 0
      else 0

/-- Entrywise evaluation of `replacementMatrixTransposeInv`. -/
@[simp]
theorem replacementMatrixTransposeInv_apply (mult : Fin k → ℕ) (i : Fin k) (m : ℕ)
    (p q : Fin m × Fin k) :
    replacementMatrixTransposeInv (F := F) mult i m p q =
      ((mult p.2 : F) - (if p.2 = i then 1 else 0)) / balanceFactor mult m -
        if p.2 = q.2 then
          if q.1.val = 0 then 1 / (m : F)
          else if q.1.val ≤ p.1.val then 1 / ((m - q.1.val : ℕ) : F)
          else 0
        else 0 := by rfl

variable [CharZero F]

/-- Column sum of `replacementMatrixTransposeInv` equals `1 / balanceFactor mult m` for every
column `q`, reflecting `(1ᵀ Aᵀ) (Aᵀ)⁻¹ = λ₁ 1ᵀ (Aᵀ)⁻¹ = 1ᵀ`. -/
private theorem sum_col_replacementMatrixTransposeInv (mult : Fin k → ℕ) (i : Fin k)
    {m : ℕ} (hm_pos : 0 < m) (hlam : balanceFactor (R := F) mult m ≠ 0) (q : Fin m × Fin k) :
    ∑ t : Fin m × Fin k, replacementMatrixTransposeInv (F := F) mult i m t q =
      1 / balanceFactor mult m := by
  have hm : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases q with ⟨sc, lc⟩
  simp only [replacementMatrixTransposeInv_apply, Finset.sum_sub_distrib]
  have hfirst :
      ∑ t : Fin m × Fin k,
        (((mult t.2 : F) - (if t.2 = i then 1 else 0)) / balanceFactor mult m) =
      (m : F) * ((∑ j : Fin k, (mult j : F)) - 1) / balanceFactor mult m := by
    rw [Fintype.sum_prod_type]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hsecond :
      (∑ t : Fin m × Fin k,
        if t.2 = lc then
          if sc.val = 0 then 1 / (m : F)
          else if sc.val ≤ t.1.val then 1 / ((m - sc.val : ℕ) : F)
          else 0
        else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : Fin m,
        (∑ c : Fin k,
          if c = lc then
            if sc.val = 0 then 1 / (m : F)
            else if sc.val ≤ s.val then 1 / ((m - sc.val : ℕ) : F)
            else 0
          else 0) =
        if sc.val = 0 then 1 / (m : F)
        else if sc.val ≤ s.val then 1 / ((m - sc.val : ℕ) : F)
        else 0 := by
      intro s
      simp [Finset.sum_ite_eq']
    simp_rw [hinner]
    by_cases hsc0 : sc.val = 0
    · simp only [hsc0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_one_div_cancel hm
    · simp only [hsc0, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hmsc : ((m - sc.val : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcard : (Finset.univ.filter fun s : Fin m ↦ sc.val ≤ s.val).card = m - sc.val := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (fun s : Fin m ↦ sc.val ≤ s.val)
        have hlt_card : (Finset.univ.filter fun s : Fin m ↦ ¬ sc.val ≤ s.val).card = sc.val := by
          conv_rhs => rw [← Finset.card_range sc.val]
          refine Finset.card_bij (fun (s : Fin m) _ ↦ s.val)
            (fun s hs ↦ Finset.mem_range.mpr (not_le.mp (Finset.mem_filter.mp hs).2))
            (fun _ _ _ _ h ↦ Fin.ext h) ?_
          intro j hj
          have hj_lt : j < sc.val := Finset.mem_range.mp hj
          exact ⟨⟨j, lt_trans hj_lt sc.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_gt hj_lt⟩, rfl⟩
        rw [Finset.card_univ, Fintype.card_fin, hlt_card] at hpart
        omega
      rw [hcard]
      exact mul_one_div_cancel hmsc
  rw [hfirst, hsecond]
  have hlam_eq : balanceFactor (R := F) mult m =
      (m : F) * ((∑ j : Fin k, (mult j : F)) - 1) - 1 := by
    simp only [balanceFactor_def]
    ring
  rw [hlam_eq] at hlam ⊢
  field_simp [hlam]
  ring

/-- Right inverse identity `Aᵀ * (Aᵀ)⁻¹ = 1` whenever `0 < m` and `balanceFactor mult m ≠ 0`. -/
theorem replacementMatrix_transpose_mul_inv (mult : Fin k → ℕ) (i : Fin k)
    (hlam : balanceFactor (R := F) mult m ≠ 0) (hm_pos : 0 < m) :
    (replacementMatrix (R := F) mult i m)ᵀ * replacementMatrixTransposeInv mult i m = 1 := by
  have hm : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨sr, lr⟩ ⟨sc, lc⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hsr0 : sr.val = 0
  · have hsr_eq : sr = ⟨0, hm_pos⟩ := Fin.ext hsr0
    subst sr
    have hrow : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := F) mult i m)ᵀ (⟨0, hm_pos⟩, lr) t =
          (m : F) * ((mult lr : F) - (if lr = i then 1 else 0)) -
            if t = (⟨0, hm_pos⟩, lr) then (m : F) else 0 := by
      rintro ⟨t, c⟩
      simp only [Matrix.transpose_apply, replacementMatrix_apply, Prod.mk.injEq]
      by_cases ht0 : t.val = 0
      · have ht_eq : t = ⟨0, hm_pos⟩ := Fin.ext ht0
        subst t
        simp only [↓reduceIte, and_self, true_and, blockH_apply]
        split_ifs <;> ring
      · have htpos : 0 < t.val := Nat.pos_of_ne_zero ht0
        have ht_ne : t ≠ ⟨0, hm_pos⟩ := fun h ↦ ht0 (congrArg Fin.val h)
        simp only [ht0, htpos, ht_ne, false_and, and_true, ↓reduceIte, blockHPrime_apply]
        ring
    have hexp : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := F) mult i m)ᵀ (⟨0, hm_pos⟩, lr) t *
          replacementMatrixTransposeInv mult i m t (sc, lc) =
        (m : F) * ((mult lr : F) - (if lr = i then 1 else 0)) *
          replacementMatrixTransposeInv mult i m t (sc, lc) -
        if t = (⟨0, hm_pos⟩, lr) then
          (m : F) * replacementMatrixTransposeInv mult i m t (sc, lc)
        else 0 := by
      intro t
      rw [hrow t]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    rw [sum_col_replacementMatrixTransposeInv mult i hm_pos hlam]
    simp only [Finset.mem_univ, ↓reduceIte, replacementMatrixTransposeInv_apply, Prod.mk.injEq]
    by_cases hsc0 : sc.val = 0
    · have hsc_eq : sc = ⟨0, hm_pos⟩ := Fin.ext hsc0
      subst sc
      simp only [↓reduceIte, true_and]
      by_cases hlr : lr = lc
      · subst lr
        simp only [↓reduceIte]
        field_simp [hm, hlam]
        ring
      · simp only [hlr, ↓reduceIte]
        field_simp [hm, hlam]
        ring
    · have hsc_ne : (⟨0, hm_pos⟩ : Fin m) ≠ sc := fun h ↦ hsc0 (congrArg Fin.val h).symm
      have hnot_le : ¬ (sc.val ≤ 0) := by omega
      simp only [hsc0, hsc_ne, hnot_le, false_and, ↓reduceIte]
      split_ifs <;> field_simp [hm, hlam] <;> ring
  · have hsrpos : 0 < sr.val := Nat.pos_of_ne_zero hsr0
    have hmsr : ((m - sr.val : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let sr_prev : Fin m := ⟨sr.val - 1, by omega⟩
    have hprev_ne : (sr_prev, lr) ≠ (sr, lr) := by
      intro h
      have : sr.val - 1 = sr.val := congrArg (fun x : Fin m × Fin k ↦ x.1.val) h
      omega
    have hrow : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := F) mult i m)ᵀ (sr, lr) t =
          (if t = (sr_prev, lr) then ((m - sr.val : ℕ) : F) else 0) -
          (if t = (sr, lr) then ((m - sr.val : ℕ) : F) else 0) := by
      rintro ⟨t, c⟩
      simp only [Matrix.transpose_apply, replacementMatrix_apply, hsr0, and_false, ↓reduceIte,
        Prod.mk.injEq]
      by_cases ht_sr : t = sr
      · subst t
        have hne_prev : sr ≠ sr_prev := fun h ↦ hprev_ne (Prod.ext h.symm rfl)
        by_cases hcl : c = lr
        · subst c
          simp [hsrpos, hne_prev]
        · simp [hsrpos, hne_prev, hcl]
      · have hsr_succ_iff : sr.val = t.val + 1 ↔ t = sr_prev := by
          constructor
          · intro h; exact Fin.ext (by dsimp [sr_prev]; omega)
          · intro h; subst t; dsimp [sr_prev]; omega
        by_cases ht_prev : t = sr_prev
        · subst t
          have hsucc : sr.val = sr_prev.val + 1 := by dsimp [sr_prev]; omega
          have hw : m - 1 - sr_prev.val = m - sr.val := by dsimp [sr_prev]; omega
          by_cases hcl : c = lr
          · subst c
            simp [ht_sr, hsucc, hw]
          · simp [ht_sr, hsucc, hw, hcl]
        · have hnot_succ : sr.val ≠ t.val + 1 := mt hsr_succ_iff.mp ht_prev
          simp [ht_sr, ht_prev, hnot_succ]
    have hexp : ∀ t : Fin m × Fin k,
        (replacementMatrix (R := F) mult i m)ᵀ (sr, lr) t *
          replacementMatrixTransposeInv mult i m t (sc, lc) =
        (if t = (sr_prev, lr) then
          ((m - sr.val : ℕ) : F) * replacementMatrixTransposeInv mult i m t (sc, lc) else 0) -
        (if t = (sr, lr) then
          ((m - sr.val : ℕ) : F) * replacementMatrixTransposeInv mult i m t (sc, lc) else 0) := by
      intro t
      rw [hrow t]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, replacementMatrixTransposeInv_apply, Prod.mk.injEq]
    by_cases hsc0 : sc.val = 0
    · have hsr_ne_sc : sr ≠ sc := fun h ↦ hsr0 ((congrArg Fin.val h).trans hsc0)
      simp only [hsc0, hsr_ne_sc, false_and, ↓reduceIte]
      split_ifs <;> ring
    · by_cases hsr_sc : sr = sc
      · subst hsr_sc
        have hnot_le : ¬ (sr.val ≤ sr_prev.val) := by dsimp [sr_prev]; omega
        have hle_self : sr.val ≤ sr.val := le_rfl
        simp only [hsc0, hnot_le, hle_self, true_and, ↓reduceIte]
        by_cases hlr : lr = lc
        · subst hlr
          simp only [↓reduceIte]
          field_simp [hmsr]
          ring
        · simp only [hlr, ↓reduceIte]
          ring
      · have hle_iff : sc.val ≤ sr_prev.val ↔ sc.val ≤ sr.val := by
          have hval : sr.val ≠ sc.val := fun h ↦ hsr_sc (Fin.ext h)
          dsimp [sr_prev]
          omega
        simp only [hsc0, hsr_sc, hle_iff, false_and, ↓reduceIte]
        split_ifs <;> ring

/-- Left inverse identity `(Aᵀ)⁻¹ * Aᵀ = 1` whenever `0 < m` and `balanceFactor mult m ≠ 0`. -/
theorem inv_mul_replacementMatrix_transpose (mult : Fin k → ℕ) (i : Fin k)
    (hlam : balanceFactor (R := F) mult m ≠ 0) (hm_pos : 0 < m) :
    replacementMatrixTransposeInv mult i m * (replacementMatrix (R := F) mult i m)ᵀ = 1 :=
  mul_eq_one_comm.mp (replacementMatrix_transpose_mul_inv mult i hlam hm_pos)

/-- Invertibility of `Aᵀ` over any characteristic-zero field `F` whenever `0 < m` and
`balanceFactor mult m ≠ 0`. -/
theorem isUnit_det_replacementMatrix_transpose (mult : Fin k → ℕ) (i : Fin k)
    (hlam : balanceFactor (R := F) mult m ≠ 0) (hm_pos : 0 < m) :
    IsUnit (replacementMatrix (R := F) mult i m)ᵀ.det :=
  Matrix.isUnit_det_of_right_inverse
    (replacementMatrix_transpose_mul_inv mult i hlam hm_pos)

end InverseTranspose

/-! ### Example 3.1: Ternary Replacement Matrix (`m = 3`, `k = 2`) -/

/-- Exact `6 × 6` replacement matrix for the ternary hooking network (`m = 3`, `k = 2`,
`n = (3, 1)`, hook index `0`) in Example 3.1 (lines 1002--1014 of `main.tex`). -/
theorem example_ternary_replacementMatrix :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (replacementMatrix (R := ℤ) ![3, 1] 0 3) =
    Matrix.of fun r c : Fin 6 ↦
      match r.val, c.val with
      | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 2 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0
      | 1, 0 => 6 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 2 | 1, 4 => 0 | 1, 5 => 0
      | 2, 0 => 6 | 2, 1 => 3 | 2, 2 => -2 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 0
      | 3, 0 => 6 | 3, 1 => 3 | 3, 2 => 0 | 3, 3 => -2 | 3, 4 => 0 | 3, 5 => 1
      | 4, 0 => 6 | 4, 1 => 3 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => -1 | 4, 5 => 0
      | 5, 0 => 6 | 5, 1 => 3 | 5, 2 => 0 | 5, 3 => 0 | 5, 4 => 0 | 5, 5 => -1
      | _, _ => 0 := by
  decide

end Papers.arxiv_2308_03857
