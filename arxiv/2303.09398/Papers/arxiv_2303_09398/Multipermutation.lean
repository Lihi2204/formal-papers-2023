module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v2), https://arxiv.org/abs/2303.09398v2.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_09398.Constructions
public import Papers.arxiv_2303_09398.DyadicTower

/-!
# Dyadic Multipermutation Cycle Matrices of Arbitrary Level

This module formalizes Section 5 (*Construction of multi-permutation solutions*) of Arpan Kanrar
and Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter
Equations* (`arXiv:2303.09398v2`), constructing explicit finite cycle matrices and involutive
non-degenerate Yang--Baxter solutions of exact multipermutation level $r$ for every $r \ge 1$ under
standard Lean axioms, scoped inside `Papers.arxiv_2303_09398`:

- **Imported dyadic tower (`Papers.arxiv_2303_09398.DyadicTower`)**: `CycleMatrix.cast`,
  `dyadicHalfSwap` ($\sigma_{2^m}$), `multipermTower`, `dyadicMultipermMatrix` ($X_{2^m}$), and
  the explicit $4 \times 4$ and $8 \times 8$ benchmarks are imported from
  `Papers.arxiv_2303_09398.DyadicTower`.
- **Level-$2$ base case (`Papers.arxiv_2303_09398.proposition_multiperm_two`)**: identification
  of $X_{2^2}$ with `IntervalPartition.trivialCycleMatrix` and proof that it has exact
  multipermutation level $2$.
- **Pair-quotient retraction isomorphism (`Papers.arxiv_2303_09398.divTwoHom`,
  `Papers.arxiv_2303_09398.retDyadicMultipermEquiv`)**: the surjective homomorphism
  $j \mapsto \lfloor j / 2 \rfloor$ inducing the canonical cycle set isomorphism
  $\mathrm{Ret}(X_{2^{m+1}}) \simeq X_{2^m}$.
- **Arbitrary-level theorem
  (`Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermMatrix_succ`)**:
  proof that $X_{2^{m+1}}$ has exact multipermutation level $m + 1$ for all $m \ge 1$, iterated
  retraction cardinalities, and existence of level-$r$ solutions for all $r \ge 1$.

## Main declarations

- `Papers.arxiv_2303_09398.dyadicMultipermMatrix_two_eq_trivialCycleMatrix`,
  `Papers.arxiv_2303_09398.proposition_multiperm_two`,
  `Papers.arxiv_2303_09398.multipermLevel_dyadicMultipermMatrix_two`: level-$2$ base proposition.
- `Papers.arxiv_2303_09398.divTwoMap`,
  `Papers.arxiv_2303_09398.rowPerm_multipermTower_ne_dyadicHalfSwap`,
  `Papers.arxiv_2303_09398.rowPerm_multipermTower_succ_eq_iff`,
  `Papers.arxiv_2303_09398.divTwoHom`,
  `Papers.arxiv_2303_09398.retMultipermTowerEquiv`,
  `Papers.arxiv_2303_09398.retDyadicMultipermEquiv`: pair-quotient homomorphism and canonical
  cycle set isomorphism $\mathrm{Ret}(X_{2^{m+1}}) \simeq X_{2^m}$.
- `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermMatrix_succ`,
  `Papers.arxiv_2303_09398.multipermLevel_dyadicMultipermMatrix_succ`,
  `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermMatrix`,
  `Papers.arxiv_2303_09398.multipermLevel_dyadicMultipermMatrix`,
  `Papers.arxiv_2303_09398.isMultipermutation_dyadicMultipermMatrix`,
  `Papers.arxiv_2303_09398.not_isMultipermutationOfLevel_dyadicMultipermMatrix_zero`,
  `Papers.arxiv_2303_09398.natCard_iteratedRet_dyadicMultipermMatrix`,
  `Papers.arxiv_2303_09398.exists_cycleMatrix_isMultipermutationOfLevel`,
  `Papers.arxiv_2303_09398.dyadicMultipermYBESolution`,
  `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermYBESolution`,
  `Papers.arxiv_2303_09398.exists_involutiveNondegenerateYBESolution_isMultipermutationOfLevel`:
  exact multipermutation level of the dyadic family and existence of level-$r$ solutions for all
  $r \ge 1$.

## Source correspondence

- Arbitrary-level existence (`sec_multiperm.tex`,
  lines 1--2): `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermMatrix`,
  `Papers.arxiv_2303_09398.exists_cycleMatrix_isMultipermutationOfLevel`,
  `Papers.arxiv_2303_09398.exists_involutiveNondegenerateYBESolution_isMultipermutationOfLevel`.
- Level-$2$ base case (`sec_multiperm.tex`, lines 3--16):
  `Papers.arxiv_2303_09398.dyadicMultipermMatrix_two_eq_trivialCycleMatrix`,
  `Papers.arxiv_2303_09398.proposition_multiperm_two`,
  `Papers.arxiv_2303_09398.multipermLevel_dyadicMultipermMatrix_two`.
- Recursive dyadic tower and exact level $m + 1$ (`sec_multiperm.tex`, lines 17--58):
  `Papers.arxiv_2303_09398.divTwoMap`,
  `Papers.arxiv_2303_09398.rowPerm_multipermTower_succ_eq_iff`,
  `Papers.arxiv_2303_09398.divTwoHom`,
  `Papers.arxiv_2303_09398.retDyadicMultipermEquiv`,
  `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermMatrix_succ`,
  `Papers.arxiv_2303_09398.multipermLevel_dyadicMultipermMatrix_succ`,
  `Papers.arxiv_2303_09398.natCard_iteratedRet_dyadicMultipermMatrix`,
  `Papers.arxiv_2303_09398.dyadicMultipermYBESolution`,
  `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermYBESolution`.

## Formalization Notes

- The exact-level theorems require `1 ≤ m` / `1 ≤ r`
  (`not_isMultipermutationOfLevel_dyadicMultipermMatrix_zero` confirms that
  `dyadicMultipermMatrix 0` on `Fin 1` is irretractable and has no positive exact level).
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

private lemma two_pow_add_self (k : ℕ) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

private lemma sub_two_pow_lt {m x : ℕ} (hx : x < 2 ^ (m + 1)) : x - 2 ^ m < 2 ^ m := by
  have h : x < 2 ^ m + 2 ^ m := hx.trans_eq (two_pow_add_self m).symm; omega

private lemma lt_two_pow_succ_of_lt {m x : ℕ} (hx : x < 2 ^ m) : x < 2 ^ (m + 1) :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))

private lemma add_two_pow_lt_succ {m x : ℕ} (hx : x < 2 ^ m) : x + 2 ^ m < 2 ^ (m + 1) :=
  (Nat.add_lt_add_right hx (2 ^ m)).trans_eq (two_pow_add_self m)

private lemma mul_two_lt_two_pow_succ {m x : ℕ} (hx : x < 2 ^ m) : 2 * x < 2 ^ (m + 1) := by
  have h : 2 * x < 2 ^ m + 2 ^ m := by omega
  exact h.trans_eq (two_pow_add_self m)

/-! ### Level-$2$ Base Case $X_{2^2}$ -/

section BaseLevelTwo

/-- Identification of $X_{2^2}$ (`dyadicMultipermMatrix 2`) with the single-block
`IntervalPartition.trivialCycleMatrix` built from two copies of $X_2$ and the transposition
$\sigma_2 = \mathrm{dyadicHalfSwap}\;1$. -/
theorem dyadicMultipermMatrix_two_eq_trivialCycleMatrix :
    let P := IntervalPartition.single (k₁ := 2) (by decide)
    let e : ∀ c : Fin 1, {x : Fin 2 // P.blockOf x = c} ≃ Fin 2 := fun c ↦
      ⟨Subtype.val, fun x ↦ ⟨x, (IntervalPartition.blockOf_single _ x).trans
        (Subsingleton.elim 0 c)⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    dyadicMultipermMatrix 2 = P.trivialCycleMatrix
      (fun c ↦ (e c).symm.permCongr (dyadicHalfSwap 1)) (fun _ ↦ dyadicHalfSwap 1)
      (fun c₁ c₂ ↦ by fin_cases c₁; fin_cases c₂; exact Commute.refl _) := by decide

/-- The $4 \times 4$ dyadic cycle matrix $X_{2^2}$ (`dyadicMultipermMatrix 2`) has exact
multipermutation level $2$, proved via `IntervalPartition.isMultipermutationOfLevel_two_iff`. -/
theorem proposition_multiperm_two : (dyadicMultipermMatrix 2).IsMultipermutationOfLevel 2 := by
  rw [dyadicMultipermMatrix_two_eq_trivialCycleMatrix]
  exact (IntervalPartition.isMultipermutationOfLevel_two_iff
    (by decide) (by decide) _ _ _ _).mpr (Or.inr ⟨0, dyadicHalfSwap_ne_one le_rfl⟩)

/-- The multipermutation level of `dyadicMultipermMatrix 2` equals $2$. -/
@[grind =] theorem multipermLevel_dyadicMultipermMatrix_two :
    (dyadicMultipermMatrix 2).multipermLevel = 2 :=
  @CycleSet.IsMultipermutationOfLevel.multipermLevel_eq (Fin 4)
    (dyadicMultipermMatrix 2).toCycleSet inferInstance 2 proposition_multiperm_two

end BaseLevelTwo


/-! ### Explicit Retraction Isomorphism $\mathrm{Ret}(X_{2^{m+1}}) \simeq X_{2^m}$ -/

section RetractionIsomorphism

/-- Pair-quotient projection `Fin (2 ^ (k + 2)) → Fin (2 ^ (k + 1))` sending `i` to `⌊i / 2⌋`,
collapsing each adjacent pair `{2t, 2t + 1}` to `t`. -/
@[expose, nolint defsWithUnderscore]
def divTwoMap (k : ℕ) (i : Fin (2 ^ (k + 2))) : Fin (2 ^ (k + 1)) :=
  ⟨i.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.isLt.trans_eq (pow_succ 2 (k + 1)))⟩
lemma divTwoMap_def (k : ℕ) (i : Fin (2 ^ (k + 2))) :
    divTwoMap k i = ⟨i.val / 2, Nat.div_lt_of_lt_mul
      (by rw [mul_comm]; exact i.isLt.trans_eq (pow_succ 2 (k + 1)))⟩ := rfl
@[simp, grind =] lemma val_divTwoMap (k : ℕ) (i : Fin (2 ^ (k + 2))) :
    (divTwoMap k i).val = i.val / 2 := rfl

/-- Fiber characterization of `divTwoMap k`: `divTwoMap k i = y` iff `i.val` is `2 * y.val` or
`2 * y.val + 1`. -/
theorem divTwoMap_eq_iff (k : ℕ) (i : Fin (2 ^ (k + 2))) (y : Fin (2 ^ (k + 1))) :
    divTwoMap k i = y ↔ i.val = 2 * y.val ∨ i.val = 2 * y.val + 1 := by
  rw [Fin.ext_iff, val_divTwoMap]; omega

/-- Surjectivity of `divTwoMap k`. -/
theorem divTwoMap_surjective (k : ℕ) : Function.Surjective (divTwoMap k) := fun y ↦
  ⟨⟨2 * y.val, mul_two_lt_two_pow_succ y.isLt⟩, Fin.ext (by simp only [val_divTwoMap]; omega)⟩

/-- No row permutation of `multipermTower k` equals the half-swap permutation
`dyadicHalfSwap (k + 1)`. -/
theorem rowPerm_multipermTower_ne_dyadicHalfSwap (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    (multipermTower k).rowPerm i ≠ dyadicHalfSwap (k + 1) := by
  rcases k with _ | k
  · simp only [Ne, Equiv.ext_iff, CycleMatrix.rowPerm_apply]; revert i; decide
  · intro h
    have hn : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
    by_cases hi : i.val < 2 ^ (k + 1)
    · let j₀ : Fin (2 ^ (k + 2)) := ⟨0, Nat.two_pow_pos (k + 2)⟩
      have hj₀ : j₀.val < 2 ^ (k + 1) := hn
      have h0 := congr_arg Fin.val (Equiv.congr_fun h j₀)
      rw [CycleMatrix.rowPerm_apply, val_multipermTower_succ_lt_lt k hi hj₀,
        val_dyadicHalfSwap_succ] at h0
      simp only [hj₀, ↓reduceIte] at h0
      have hlt := (multipermTower k ⟨i.val, hi⟩ ⟨0, hn⟩).isLt
      dsimp only [j₀] at h0; omega
    · have hi' : 2 ^ (k + 1) ≤ i.val := Nat.le_of_not_lt hi
      let j₁ : Fin (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by omega⟩
      have hj₁ : 2 ^ (k + 1) ≤ j₁.val := le_rfl
      have h1 := congr_arg Fin.val (Equiv.congr_fun h j₁)
      rw [CycleMatrix.rowPerm_apply, val_multipermTower_succ_ge_ge k hi' hj₁,
        val_dyadicHalfSwap_succ] at h1
      have hnot : ¬ j₁.val < 2 ^ (k + 1) := by dsimp only [j₁]; omega
      simp only [hnot, ↓reduceIte] at h1; dsimp only [j₁] at h1; omega

private lemma half_ne_rowPerm_multipermTower_succ (k : ℕ) {i₁ i₂ : Fin (2 ^ (k + 3))}
    (hi₁ : i₁.val < 2 ^ (k + 2)) (hi₂ : 2 ^ (k + 2) ≤ i₂.val) :
    (multipermTower (k + 2)).rowPerm i₁ ≠ (multipermTower (k + 2)).rowPerm i₂ := by
  intro h
  refine rowPerm_multipermTower_ne_dyadicHalfSwap (k + 1) ⟨i₁.val, hi₁⟩ (Equiv.ext fun b ↦ ?_)
  let j : Fin (2 ^ (k + 3)) := ⟨b.val, lt_two_pow_succ_of_lt b.isLt⟩
  have hjb := congr_arg Fin.val (Equiv.congr_fun h j)
  rw [CycleMatrix.rowPerm_apply, CycleMatrix.rowPerm_apply,
    val_multipermTower_succ_lt_lt (k + 1) hi₁ b.isLt,
    val_multipermTower_succ_ge_lt (k + 1) hi₂ b.isLt] at hjb
  exact Fin.ext hjb

/-- Two rows of `multipermTower (k + 1)` coincide if and only if their indices lie in the same
`divTwoMap k` fiber (`⌊i₁ / 2⌋ = ⌊i₂ / 2⌋`). -/
theorem rowPerm_multipermTower_succ_eq_iff (k : ℕ) (i₁ i₂ : Fin (2 ^ (k + 2))) :
    (multipermTower (k + 1)).rowPerm i₁ = (multipermTower (k + 1)).rowPerm i₂ ↔
      divTwoMap k i₁ = divTwoMap k i₂ := by
  induction k with
  | zero => simp only [Equiv.ext_iff, CycleMatrix.rowPerm_apply]; revert i₁ i₂; decide
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
    by_cases hi₁ : i₁.val < 2 ^ (k + 2)
    · by_cases hi₂ : i₂.val < 2 ^ (k + 2)
      · let a₁ : Fin (2 ^ (k + 2)) := ⟨i₁.val, hi₁⟩
        let a₂ : Fin (2 ^ (k + 2)) := ⟨i₂.val, hi₂⟩
        have hdiv : (divTwoMap (k + 1) i₁ = divTwoMap (k + 1) i₂) ↔
            divTwoMap k a₁ = divTwoMap k a₂ := by simp only [Fin.ext_iff, val_divTwoMap, a₁, a₂]
        rw [hdiv, ← ih a₁ a₂]
        refine ⟨fun h ↦ Equiv.ext fun b ↦ Fin.ext ?_, fun h ↦ Equiv.ext fun j ↦ Fin.ext ?_⟩
        · let j : Fin (2 ^ (k + 3)) := ⟨b.val, lt_two_pow_succ_of_lt b.isLt⟩
          have hj : j.val < 2 ^ (k + 2) := b.isLt
          simpa only [CycleMatrix.rowPerm_apply,
            val_multipermTower_succ_lt_lt (k + 1) hi₁ hj,
            val_multipermTower_succ_lt_lt (k + 1) hi₂ hj] using
            congr_arg Fin.val (Equiv.congr_fun h j)
        · rw [CycleMatrix.rowPerm_apply, CycleMatrix.rowPerm_apply]
          by_cases hj : j.val < 2 ^ (k + 2)
          · rw [val_multipermTower_succ_lt_lt (k + 1) hi₁ hj,
              val_multipermTower_succ_lt_lt (k + 1) hi₂ hj]
            exact congr_arg Fin.val (Equiv.congr_fun h ⟨j.val, hj⟩)
          · have hj' : 2 ^ (k + 2) ≤ j.val := Nat.le_of_not_lt hj
            rw [val_multipermTower_succ_lt_ge (k + 1) hi₁ hj',
              val_multipermTower_succ_lt_ge (k + 1) hi₂ hj']
      · refine iff_of_false (half_ne_rowPerm_multipermTower_succ k hi₁ (Nat.le_of_not_lt hi₂)) ?_
        rw [Fin.ext_iff, val_divTwoMap, val_divTwoMap]; omega
    · have hi₁' : 2 ^ (k + 2) ≤ i₁.val := Nat.le_of_not_lt hi₁
      by_cases hi₂ : i₂.val < 2 ^ (k + 2)
      · refine iff_of_false (fun h ↦ half_ne_rowPerm_multipermTower_succ k hi₂ hi₁' h.symm) ?_
        rw [Fin.ext_iff, val_divTwoMap, val_divTwoMap]; omega
      · have hi₂' : 2 ^ (k + 2) ≤ i₂.val := Nat.le_of_not_lt hi₂
        let a₁ : Fin (2 ^ (k + 2)) := ⟨i₁.val - 2 ^ (k + 2), sub_two_pow_lt i₁.isLt⟩
        let a₂ : Fin (2 ^ (k + 2)) := ⟨i₂.val - 2 ^ (k + 2), sub_two_pow_lt i₂.isLt⟩
        have hdiv : (divTwoMap (k + 1) i₁ = divTwoMap (k + 1) i₂) ↔
            divTwoMap k a₁ = divTwoMap k a₂ := by
          simp only [Fin.ext_iff, val_divTwoMap, a₁, a₂]; omega
        rw [hdiv, ← ih a₁ a₂]
        refine ⟨fun h ↦ Equiv.ext fun b ↦ Fin.ext ?_, fun h ↦ Equiv.ext fun j ↦ Fin.ext ?_⟩
        · let j : Fin (2 ^ (k + 3)) := ⟨b.val + 2 ^ (k + 2), add_two_pow_lt_succ b.isLt⟩
          have hj : 2 ^ (k + 2) ≤ j.val := Nat.le_add_left _ _
          have hjb := congr_arg Fin.val (Equiv.congr_fun h j)
          rw [CycleMatrix.rowPerm_apply, CycleMatrix.rowPerm_apply,
            val_multipermTower_succ_ge_ge (k + 1) hi₁' hj,
            val_multipermTower_succ_ge_ge (k + 1) hi₂' hj] at hjb
          have hb : ⟨j.val - 2 ^ (k + 2), sub_two_pow_lt j.isLt⟩ = b :=
            Fin.ext (Nat.add_sub_cancel _ _)
          rw [hb] at hjb
          exact Nat.add_right_cancel hjb
        · rw [CycleMatrix.rowPerm_apply, CycleMatrix.rowPerm_apply]
          by_cases hj : j.val < 2 ^ (k + 2)
          · rw [val_multipermTower_succ_ge_lt (k + 1) hi₁' hj,
              val_multipermTower_succ_ge_lt (k + 1) hi₂' hj]
          · have hj' : 2 ^ (k + 2) ≤ j.val := Nat.le_of_not_lt hj
            rw [val_multipermTower_succ_ge_ge (k + 1) hi₁' hj',
              val_multipermTower_succ_ge_ge (k + 1) hi₂' hj']
            exact congr_arg (· + 2 ^ (k + 2))
              (congr_arg Fin.val (Equiv.congr_fun h ⟨j.val - 2 ^ (k + 2), sub_two_pow_lt j.isLt⟩))

/-- Adjacent paired rows `2 * t` and `2 * t + 1` of `multipermTower (k + 1)` induce equal row
permutations ($\psi_{2i-1} = \psi_{2i}$ in $1$-indexed notation). -/
theorem rowPerm_multipermTower_succ_pair_eq (k : ℕ) (t : Fin (2 ^ (k + 1))) :
    (multipermTower (k + 1)).rowPerm
        ⟨2 * t.val, (by omega : 2 * t.val < 2 ^ (k + 1) * 2).trans_eq
          (pow_succ 2 (k + 1)).symm⟩ =
      (multipermTower (k + 1)).rowPerm
        ⟨2 * t.val + 1, (by omega : 2 * t.val + 1 < 2 ^ (k + 1) * 2).trans_eq
          (pow_succ 2 (k + 1)).symm⟩ := by
  rw [rowPerm_multipermTower_succ_eq_iff, Fin.ext_iff, val_divTwoMap, val_divTwoMap]
  dsimp only; omega

/-- Consecutive cross-pair rows `2 * t + 1` and `2 * t + 2` of `multipermTower (k + 1)` induce
distinct row permutations ($\psi_{2i} \neq \psi_{2i+1}$ in $1$-indexed notation). -/
theorem rowPerm_multipermTower_succ_adj_ne (k : ℕ) {t : ℕ} (ht : t + 1 < 2 ^ (k + 1)) :
    (multipermTower (k + 1)).rowPerm
        ⟨2 * t + 1, (by omega : 2 * t + 1 < 2 ^ (k + 1) * 2).trans_eq
          (pow_succ 2 (k + 1)).symm⟩ ≠
      (multipermTower (k + 1)).rowPerm
        ⟨2 * t + 2, (by omega : 2 * t + 2 < 2 ^ (k + 1) * 2).trans_eq
          (pow_succ 2 (k + 1)).symm⟩ := by
  rw [Ne, rowPerm_multipermTower_succ_eq_iff, Fin.ext_iff, val_divTwoMap, val_divTwoMap]
  dsimp only; omega

/-- Equivariance of `divTwoMap k` with respect to the dyadic half-swap permutations
`dyadicHalfSwap (k + 2)` and `dyadicHalfSwap (k + 1)`. -/
theorem divTwoMap_dyadicHalfSwap_succ (k : ℕ) (j : Fin (2 ^ (k + 2))) :
    divTwoMap k (dyadicHalfSwap (k + 2) j) = dyadicHalfSwap (k + 1) (divTwoMap k j) := by
  refine Fin.ext ?_
  rw [val_divTwoMap, val_dyadicHalfSwap_succ, val_dyadicHalfSwap_succ, val_divTwoMap]
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  split_ifs <;> omega

/-- `divTwoMap k` intertwines the cycle matrix entries of `multipermTower (k + 1)` and
`multipermTower k`. -/
theorem divTwoMap_multipermTower_succ (k : ℕ) (i j : Fin (2 ^ (k + 2))) :
    divTwoMap k (multipermTower (k + 1) i j) =
      multipermTower k (divTwoMap k i) (divTwoMap k j) := by
  induction k with
  | zero => revert i j; decide
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
    refine Fin.ext ?_
    rw [val_divTwoMap]
    by_cases hi : i.val < 2 ^ (k + 2)
    · have hdi : (divTwoMap (k + 1) i).val < 2 ^ (k + 1) := by rw [val_divTwoMap]; omega
      by_cases hj : j.val < 2 ^ (k + 2)
      · have hdj : (divTwoMap (k + 1) j).val < 2 ^ (k + 1) := by rw [val_divTwoMap]; omega
        rw [val_multipermTower_succ_lt_lt (k + 1) hi hj,
          val_multipermTower_succ_lt_lt k hdi hdj]
        exact congr_arg Fin.val (ih ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      · have hj' : 2 ^ (k + 2) ≤ j.val := Nat.le_of_not_lt hj
        have hdj : 2 ^ (k + 1) ≤ (divTwoMap (k + 1) j).val := by rw [val_divTwoMap]; omega
        rw [val_multipermTower_succ_lt_ge (k + 1) hi hj',
          val_multipermTower_succ_lt_ge k hdi hdj]
        let b : Fin (2 ^ (k + 2)) := ⟨j.val - 2 ^ (k + 2), sub_two_pow_lt j.isLt⟩
        have hmod : ((dyadicHalfSwap (k + 2) b).val + 2 ^ (k + 2)) / 2 =
            (dyadicHalfSwap (k + 2) b).val / 2 + 2 ^ (k + 1) := by omega
        have hswap := congr_arg Fin.val (divTwoMap_dyadicHalfSwap_succ k b)
        rw [val_divTwoMap] at hswap
        have hb : divTwoMap k b =
            ⟨(divTwoMap (k + 1) j).val - 2 ^ (k + 1), sub_two_pow_lt (divTwoMap (k + 1) j).isLt⟩ :=
          Fin.ext (by simp only [val_divTwoMap, b]; omega)
        rw [hmod, hswap, hb]
    · have hi' : 2 ^ (k + 2) ≤ i.val := Nat.le_of_not_lt hi
      have hdi : 2 ^ (k + 1) ≤ (divTwoMap (k + 1) i).val := by rw [val_divTwoMap]; omega
      by_cases hj : j.val < 2 ^ (k + 2)
      · have hdj : (divTwoMap (k + 1) j).val < 2 ^ (k + 1) := by rw [val_divTwoMap]; omega
        rw [val_multipermTower_succ_ge_lt (k + 1) hi' hj,
          val_multipermTower_succ_ge_lt k hdi hdj]
        exact congr_arg Fin.val (divTwoMap_dyadicHalfSwap_succ k ⟨j.val, hj⟩)
      · have hj' : 2 ^ (k + 2) ≤ j.val := Nat.le_of_not_lt hj
        have hdj : 2 ^ (k + 1) ≤ (divTwoMap (k + 1) j).val := by rw [val_divTwoMap]; omega
        rw [val_multipermTower_succ_ge_ge (k + 1) hi' hj',
          val_multipermTower_succ_ge_ge k hdi hdj]
        let a : Fin (2 ^ (k + 2)) := ⟨i.val - 2 ^ (k + 2), sub_two_pow_lt i.isLt⟩
        let b : Fin (2 ^ (k + 2)) := ⟨j.val - 2 ^ (k + 2), sub_two_pow_lt j.isLt⟩
        have hmod : ((multipermTower (k + 1) a b).val + 2 ^ (k + 2)) / 2 =
            (multipermTower (k + 1) a b).val / 2 + 2 ^ (k + 1) := by omega
        have hih := congr_arg Fin.val (ih a b)
        rw [val_divTwoMap] at hih
        have ha : divTwoMap k a =
            ⟨(divTwoMap (k + 1) i).val - 2 ^ (k + 1), sub_two_pow_lt (divTwoMap (k + 1) i).isLt⟩ :=
          Fin.ext (by simp only [val_divTwoMap, a]; omega)
        have hb : divTwoMap k b =
            ⟨(divTwoMap (k + 1) j).val - 2 ^ (k + 1), sub_two_pow_lt (divTwoMap (k + 1) j).isLt⟩ :=
          Fin.ext (by simp only [val_divTwoMap, b]; omega)
        rw [hmod, hih, ha, hb]

/-- Surjective cycle set homomorphism `(multipermTower (k + 1)).toCycleSet →
(multipermTower k).toCycleSet` given by `divTwoMap k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def divTwoHom (k : ℕ) :
    @CycleSetHom (Fin (2 ^ (k + 2))) (Fin (2 ^ (k + 1)))
      (multipermTower (k + 1)).toCycleSet (multipermTower k).toCycleSet :=
  let _ : CycleSet (Fin (2 ^ (k + 2))) := (multipermTower (k + 1)).toCycleSet
  let _ : CycleSet (Fin (2 ^ (k + 1))) := (multipermTower k).toCycleSet
  ⟨divTwoMap k, divTwoMap_multipermTower_succ k⟩

lemma divTwoHom_def (k : ℕ) :
    (@CycleSetHom.toFun (Fin (2 ^ (k + 2))) (Fin (2 ^ (k + 1)))
      (multipermTower (k + 1)).toCycleSet (multipermTower k).toCycleSet (divTwoHom k)) =
      divTwoMap k := rfl
@[simp, grind =] lemma divTwoHom_apply (k : ℕ) (i : Fin (2 ^ (k + 2))) :
    divTwoHom k i = divTwoMap k i := rfl

/-- Canonical cycle set isomorphism $\mathrm{Ret}(\mathrm{multipermTower}(k + 1)) \simeq
\mathrm{multipermTower}(k)$ induced by `divTwoHom k` via `CycleSet.retEquivOfSurjective`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def retMultipermTowerEquiv (k : ℕ) :
    @CycleSetEquiv (@CycleSet.Ret (Fin (2 ^ (k + 2))) (multipermTower (k + 1)).toCycleSet)
      (Fin (2 ^ (k + 1))) (@CycleSet.instCycleSetRet (Fin (2 ^ (k + 2)))
        (multipermTower (k + 1)).toCycleSet inferInstance) (multipermTower k).toCycleSet :=
  let _ : CycleSet (Fin (2 ^ (k + 2))) := (multipermTower (k + 1)).toCycleSet
  let _ : CycleSet (Fin (2 ^ (k + 1))) := (multipermTower k).toCycleSet
  CycleSet.retEquivOfSurjective (divTwoHom k) (divTwoMap_surjective k)
    fun i₁ i₂ ↦ (rowPerm_multipermTower_succ_eq_iff k i₁ i₂).symm

lemma retMultipermTowerEquiv_def (k : ℕ) :
    retMultipermTowerEquiv k = @CycleSet.retEquivOfSurjective (Fin (2 ^ (k + 2)))
      (Fin (2 ^ (k + 1))) (multipermTower (k + 1)).toCycleSet (multipermTower k).toCycleSet
      inferInstance (divTwoHom k) (divTwoMap_surjective k)
      (fun i₁ i₂ ↦ (rowPerm_multipermTower_succ_eq_iff k i₁ i₂).symm) := rfl
@[simp, grind =] lemma retMultipermTowerEquiv_retMk (k : ℕ) (i : Fin (2 ^ (k + 2))) :
    retMultipermTowerEquiv k
      (@CycleSet.retMk (Fin (2 ^ (k + 2))) (multipermTower (k + 1)).toCycleSet i) =
      divTwoMap k i := rfl

/-- Canonical cycle set isomorphism $\mathrm{Ret}(X_{2^{m+1}}) \simeq X_{2^m}$ for every
$m \ge 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def retDyadicMultipermEquiv :
    ∀ {m : ℕ}, 1 ≤ m → @CycleSetEquiv
      (@CycleSet.Ret (Fin (2 ^ (m + 1))) (dyadicMultipermMatrix (m + 1)).toCycleSet) (Fin (2 ^ m))
      (@CycleSet.instCycleSetRet (Fin (2 ^ (m + 1)))
        (dyadicMultipermMatrix (m + 1)).toCycleSet inferInstance)
      (dyadicMultipermMatrix m).toCycleSet
  | 0, hm => absurd hm (by omega)
  | k + 1, _ => retMultipermTowerEquiv k

@[simp, grind =] lemma retDyadicMultipermEquiv_succ (k : ℕ) (hm : 1 ≤ k + 1) :
    retDyadicMultipermEquiv hm = retMultipermTowerEquiv k := rfl

/-- Coordinate action of `retDyadicMultipermEquiv hm` on any retraction class `[i]`: its underlying
natural number value is `i.val / 2`. -/
@[simp, grind =] theorem val_retDyadicMultipermEquiv_retMk {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (2 ^ (m + 1))) :
    (retDyadicMultipermEquiv hm
      (@CycleSet.retMk (Fin (2 ^ (m + 1))) (dyadicMultipermMatrix (m + 1)).toCycleSet i)).val =
      i.val / 2 := by
  rcases m with _ | k; · omega
  rfl

end RetractionIsomorphism

/-! ### Exact Multipermutation Level of $X_{2^{m+1}}$ and Level-$r$ Existence Corollaries -/

section ArbitraryLevel

/-- For every $m \ge 1$, the $2^{m+1} \times 2^{m+1}$ dyadic cycle matrix $X_{2^{m+1}}$
(`dyadicMultipermMatrix (m + 1)`) has exact multipermutation level $m + 1$. -/
theorem isMultipermutationOfLevel_dyadicMultipermMatrix_succ {m : ℕ} (hm : 1 ≤ m) :
    (dyadicMultipermMatrix (m + 1)).IsMultipermutationOfLevel (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact proposition_multiperm_two
  | succ m hm ih =>
    let _ : CycleSet (Fin (2 ^ (m + 2))) := (dyadicMultipermMatrix (m + 2)).toCycleSet
    let _ : CycleSet (Fin (2 ^ (m + 1))) := (dyadicMultipermMatrix (m + 1)).toCycleSet
    rw [CycleMatrix.isMultipermutationOfLevel_iff,
      CycleSet.isMultipermutationOfLevel_succ_iff (Nat.le_add_left 1 m),
      CycleSet.isMultipermutationOfLevel_congr
        (retDyadicMultipermEquiv (Nat.le_add_left 1 m)) (m + 1)]
    exact ih

/-- For every $m \ge 1$, the multipermutation level of `dyadicMultipermMatrix (m + 1)` equals
$m + 1$. -/
@[grind =] theorem multipermLevel_dyadicMultipermMatrix_succ {m : ℕ} (hm : 1 ≤ m) :
    (dyadicMultipermMatrix (m + 1)).multipermLevel = m + 1 :=
  @CycleSet.IsMultipermutationOfLevel.multipermLevel_eq (Fin (2 ^ (m + 1)))
    (dyadicMultipermMatrix (m + 1)).toCycleSet inferInstance (m + 1)
    (isMultipermutationOfLevel_dyadicMultipermMatrix_succ hm)

/-- For every $r \ge 1$, the $2^r \times 2^r$ dyadic cycle matrix $X_{2^r}$
(`dyadicMultipermMatrix r`) has exact multipermutation level $r$. -/
theorem isMultipermutationOfLevel_dyadicMultipermMatrix {r : ℕ} (hr : 1 ≤ r) :
    (dyadicMultipermMatrix r).IsMultipermutationOfLevel r := by
  rcases r with _ | k; · omega
  rcases k with _ | m
  · change @CycleSet.IsMultipermutationOfLevel (Fin 2)
      (CycleMatrix.trivial 2).toCycleSet inferInstance 1
    rw [CycleMatrix.toCycleSet_trivial]; exact CycleSet.isMultipermutationOfLevel_trivial
  · exact isMultipermutationOfLevel_dyadicMultipermMatrix_succ (Nat.succ_pos m)

/-- For every $r \ge 1$, the multipermutation level of `dyadicMultipermMatrix r` equals $r$. -/
theorem multipermLevel_dyadicMultipermMatrix {r : ℕ} (hr : 1 ≤ r) :
    (dyadicMultipermMatrix r).multipermLevel = r :=
  @CycleSet.IsMultipermutationOfLevel.multipermLevel_eq (Fin (2 ^ r))
    (dyadicMultipermMatrix r).toCycleSet inferInstance r
    (isMultipermutationOfLevel_dyadicMultipermMatrix hr)

/-- For every $m \in \mathbb{N}$ (including $m = 0$), `dyadicMultipermMatrix m` is a
multipermutation cycle matrix. -/
theorem isMultipermutation_dyadicMultipermMatrix :
    ∀ m : ℕ, (dyadicMultipermMatrix m).IsMultipermutation
  | 0 => @CycleSet.IsMultipermutation.of_subsingleton (Fin 1)
      (dyadicMultipermMatrix 0).toCycleSet inferInstance inferInstance
  | m + 1 => @CycleSet.IsMultipermutationOfLevel.isMultipermutation (Fin (2 ^ (m + 1)))
      (dyadicMultipermMatrix (m + 1)).toCycleSet inferInstance (m + 1)
      (isMultipermutationOfLevel_dyadicMultipermMatrix (Nat.succ_pos m))

/-- Sharpness of the hypothesis $r \ge 1$: at $r = 0$, `dyadicMultipermMatrix 0` lives on the
singleton `Fin 1`, which is irretractable and hence satisfies `¬ IsMultipermutationOfLevel s` for
every $s \in \mathbb{N}$. -/
theorem not_isMultipermutationOfLevel_dyadicMultipermMatrix_zero (s : ℕ) :
    ¬ (dyadicMultipermMatrix 0).IsMultipermutationOfLevel s := fun h ↦
  @CycleSet.not_isRetractable_of_subsingleton (Fin 1) (dyadicMultipermMatrix 0).toCycleSet
    inferInstance h.1

/-- Exact cardinality of every iterated retraction of $X_{2^r}$: for all $k \le r$,
$|\mathrm{Ret}^k(X_{2^r})| = 2^{r - k}$. -/
theorem natCard_iteratedRet_dyadicMultipermMatrix :
    ∀ {r k : ℕ}, k ≤ r → Nat.card (@CycleSet.IteratedRet k (Fin (2 ^ r))
      (dyadicMultipermMatrix r).toCycleSet inferInstance) = 2 ^ (r - k)
  | r, 0, _ => by
    let _ : CycleSet (Fin (2 ^ r)) := (dyadicMultipermMatrix r).toCycleSet
    rw [Nat.sub_zero, Nat.card_congr (CycleSet.iteratedRetZeroEquiv (Fin (2 ^ r))).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  | 0, _ + 1, hkr => absurd hkr (by omega)
  | 1, k + 1, hkr => by
    obtain rfl : k = 0 := by omega
    exact (isMultipermutationOfLevel_dyadicMultipermMatrix (le_rfl : 1 ≤ 1)).2.1.2
  | m + 2, k + 1, hkr => by
    let _ : CycleSet (Fin (2 ^ (m + 2))) := (dyadicMultipermMatrix (m + 2)).toCycleSet
    let _ : CycleSet (Fin (2 ^ (m + 1))) := (dyadicMultipermMatrix (m + 1)).toCycleSet
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    calc Nat.card (CycleSet.IteratedRet (k + 1) (Fin (2 ^ (m + 2))))
        = Nat.card (CycleSet.IteratedRet k (CycleSet.Ret (Fin (2 ^ (m + 2))))) :=
          Nat.card_congr (CycleSet.iteratedRetSuccEquiv k (Fin (2 ^ (m + 2)))).toEquiv
      _ = Nat.card (CycleSet.IteratedRet k (Fin (2 ^ (m + 1)))) :=
          Nat.card_congr (CycleSet.iteratedRetMapEquiv k (retDyadicMultipermEquiv hm)).toEquiv
      _ = 2 ^ (m + 1 - k) := natCard_iteratedRet_dyadicMultipermMatrix (by omega)
      _ = 2 ^ (m + 2 - (k + 1)) := by rw [Nat.succ_sub_succ_eq_sub]

/-- For every integer $r \ge 1$, there exists a nonempty finite cycle matrix of exact
multipermutation level $r$. -/
theorem exists_cycleMatrix_isMultipermutationOfLevel {r : ℕ} (hr : 1 ≤ r) :
    ∃ (n : ℕ) (M : CycleMatrix n), 0 < n ∧ M.IsMultipermutationOfLevel r :=
  ⟨2 ^ r, dyadicMultipermMatrix r, Nat.two_pow_pos r,
    isMultipermutationOfLevel_dyadicMultipermMatrix hr⟩

/-- The bundled involutive non-degenerate set-theoretic Yang--Baxter solution on `Fin (2 ^ r)`
associated to `dyadicMultipermMatrix r`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dyadicMultipermYBESolution (r : ℕ) :
    InvolutiveNondegenerateYBESolution (Fin (2 ^ r)) := (dyadicMultipermMatrix r).toYBESolution
lemma dyadicMultipermYBESolution_def (r : ℕ) :
    dyadicMultipermYBESolution r = (dyadicMultipermMatrix r).toYBESolution := rfl
@[simp, grind =] lemma dyadicMultipermYBESolution_toCycleSet (r : ℕ) :
    (dyadicMultipermYBESolution r).toNondegenerateCycleSet.toCycleSet =
      (dyadicMultipermMatrix r).toCycleSet := (dyadicMultipermMatrix r).toYBESolution_toCycleSet

/-- For every $r \ge 1$, the bundled involutive non-degenerate Yang--Baxter solution
`dyadicMultipermYBESolution r` on `Fin (2 ^ r)` has exact multipermutation level $r$. -/
theorem isMultipermutationOfLevel_dyadicMultipermYBESolution {r : ℕ} (hr : 1 ≤ r) :
    @CycleSet.IsMultipermutationOfLevel (Fin (2 ^ r))
      (dyadicMultipermYBESolution r).toNondegenerateCycleSet.toCycleSet inferInstance r := by
  rw [dyadicMultipermYBESolution_toCycleSet]
  exact isMultipermutationOfLevel_dyadicMultipermMatrix hr

/-- For every integer $r \ge 1$, there exists an involutive non-degenerate set-theoretic solution of
the Yang--Baxter equation on `Fin (2 ^ r)` of exact multipermutation level $r$. -/
theorem exists_involutiveNondegenerateYBESolution_isMultipermutationOfLevel {r : ℕ} (hr : 1 ≤ r) :
    ∃ R : InvolutiveNondegenerateYBESolution (Fin (2 ^ r)),
      @CycleSet.IsMultipermutationOfLevel (Fin (2 ^ r))
        R.toNondegenerateCycleSet.toCycleSet inferInstance r :=
  ⟨dyadicMultipermYBESolution r, isMultipermutationOfLevel_dyadicMultipermYBESolution hr⟩

end ArbitraryLevel

end Papers.arxiv_2303_09398
