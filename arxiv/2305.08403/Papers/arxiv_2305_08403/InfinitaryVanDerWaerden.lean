module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shahram Mohsenipour, "An Infinitary Generalization of the Brauer-Schur Theorem",
arXiv:2305.08403, https://arxiv.org/abs/2305.08403. Original paper copyright (c) 2023
Shahram Mohsenipour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2305_08403.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generalized Infinitary van der Waerden Theorem

This module proves the generalized infinitary van der Waerden theorem (both for finite cube levels
and for full `1`-indexed cube unions) together with the Section 1 infinitary van der Waerden
theorem on `ℕ+`:

1. **Finite-level monochromatic cube theorem**: By induction on the dimension `n ≥ 1` using the
   van der Waerden tower `vdwTower` and the strict translate-separation bijection onto
   `cubeLevel (fun _ ↦ a) l (vdwTower k c) n`, every `c`-coloring of the `n`-th tower cube
   contains a monochromatic subcube `cubeLevel (fun _ ↦ aₙ) d k n` whose steps satisfy
   `d i = α i * l i` with `1 ≤ α i ≤ (vdwTower k c i - 1) / (k i - 1)`.
2. **Infinitary cube-union theorem (triplet form)**: By applying the finite-level theorem at every
   level `m ≥ 1`, pigeonholing on the finite color palette `Fin c`, and inductively refining an
   infinite subset chain so the multiplier coordinates `α` stabilize coherently across all levels,
   every `c`-coloring of `cubeUnion (fun _ ↦ a) l (vdwTower k c)` admits a monochromatic
   sub-union `cubeUnion a' d k`.
3. **Infinitary van der Waerden theorem**: Choosing a sparse step sequence for `vdwTower k c` from
   `exists_isSparseStepSeq` yields the Section 1 infinitary van der Waerden theorem for arbitrary
   finite colorings of `ℕ+`.
4. **Joint non-vacuity checks**: Explicit non-degenerate instances (`a = 1`, `c = 2`,
   `k i = i + 1`, surjective `χ`) jointly satisfying all hypotheses of the finite-level and
   cube-union theorems.

## Main declarations

- `Papers.arxiv_2305_08403.exists_mono_cubeLevel_of_fin_coloring`,
  `Papers.arxiv_2305_08403.exists_mono_cubeLevel`:
  finite-level monochromatic cube existence for `c`-colorings of `cubeLevel` and ambient `ℕ`.
- `Papers.arxiv_2305_08403.exists_mono_cubeUnion_of_fin_coloring`,
  `Papers.arxiv_2305_08403.exists_mono_cubeUnion`:
  generalized infinitary van der Waerden theorem in triplet cube-union form for `c`-colorings of
  `cubeUnion` and ambient `ℕ`.
- `Papers.arxiv_2305_08403.infinitary_van_der_waerden`: Section 1 infinitary van der Waerden
  theorem for arbitrary `[Finite κ]` colorings `χ : ℕ+ → κ`.
- `Papers.arxiv_2305_08403.exists_joint_prop_one_instance`,
  `Papers.arxiv_2305_08403.exists_joint_thm_two_instance`:
  explicit non-degenerate joint non-vacuity witnesses for the finite-level and cube-union
  hypotheses with surjective `2`-colorings.

## Source correspondence

Corresponds to Sections 1--2 of `Infinitary_Brauer-Schur.tex`
(`arXiv:2305.08403`):
- Section 1 (`\section{Introduction}`, lines 68--72):
  `Papers.arxiv_2305_08403.infinitary_van_der_waerden`.
- Section 2 (`\label{1}`, Proposition 2.1, lines 91--101):
  `Papers.arxiv_2305_08403.exists_mono_cubeLevel_of_fin_coloring` and
  `Papers.arxiv_2305_08403.exists_mono_cubeLevel`.
- Section 2 (`\label{2}`, Theorem 2.2 and triplet reformulation, lines 164--174 and 204--219):
  `Papers.arxiv_2305_08403.exists_mono_cubeUnion_of_fin_coloring` and
  `Papers.arxiv_2305_08403.exists_mono_cubeUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08403

section FiniteLevel

private lemma two_le_of_bounded_mono {n : ℕ} {k : ℕ → ℕ} (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → i < n → k i ≤ k (i + 1)) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    2 ≤ k i := by
  induction i, hi1 using Nat.le_induction with
  | base => exact hk₁
  | succ m hm ih => exact le_trans (ih (by omega)) (hk_mono m hm (by omega))

private lemma two_le_vdwTower_of_bounded {c n : ℕ} (hc : 1 ≤ c) {k : ℕ → ℕ} (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → i < n → k i ≤ k (i + 1)) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    2 ≤ vdwTower k c i := by
  have hki := two_le_of_bounded_mono hk₁ hk_mono hi1 hin
  refine le_trans hki (le_vdwTower hc hi1 fun j hj1 _ ↦ ?_)
  exact le_trans (by omega) (two_le_of_bounded_mono hk₁ hk_mono hj1 (by omega))

private def cubeEval (a : ℕ) (l W : ℕ → ℕ) (n : ℕ)
    (y : (j : Fin n) → Fin (W (j.1 + 1))) : ℕ :=
  a + ∑ j : Fin n, (y j).1 * l (j.1 + 1)

private lemma cubeEval_mem (a : ℕ) (l W : ℕ → ℕ) (n : ℕ)
    (y : (j : Fin n) → Fin (W (j.1 + 1))) :
    cubeEval a l W n y ∈ cubeLevel (fun _ ↦ a) l W n := by
  classical
  let x : ℕ → ℕ := fun i ↦ if hi : 1 ≤ i ∧ i ≤ n then (y ⟨i - 1, by omega⟩).1 else 0
  refine mem_cubeLevel_iff.mpr ⟨x, fun i hi ↦ ?_, ?_⟩
  · have hi' := Finset.mem_Icc.mp hi
    have hxi : x i = (y ⟨i - 1, by omega⟩).1 := by simp [x, hi'.1, hi'.2]
    rw [hxi]
    have heq : (⟨i - 1, by omega⟩ : Fin n).1 + 1 = i := by dsimp; omega
    exact lt_of_lt_of_eq (y ⟨i - 1, by omega⟩).2 (congrArg W heq)
  · simp only [cubeEval]
    congr 1
    refine Finset.sum_bij (s := Finset.univ) (t := Finset.Icc 1 n)
      (fun (j : Fin n) _ ↦ j.1 + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
      (fun j _ ↦ ?_)
    have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, j.2⟩
    simp [x, hj]

private lemma cubeEval_surj (a : ℕ) (l W : ℕ → ℕ) (n : ℕ) :
    ∀ m ∈ cubeLevel (fun _ ↦ a) l W n, ∃ y, cubeEval a l W n y = m := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hm
  let y : (j : Fin n) → Fin (W (j.1 + 1)) :=
    fun j ↦ ⟨x (j.1 + 1), hx (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, j.2⟩)⟩
  refine ⟨y, ?_⟩
  simp only [cubeEval]
  congr 1
  exact Finset.sum_bij (fun (j : Fin n) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.2⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩,
      Finset.mem_univ _, by have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma cubeEval_inj (a : ℕ) {n : ℕ} (hn : 1 ≤ n) (l W : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → i ≤ n → ∑ j ∈ Finset.Ico 1 i, (W j - 1) * l j < l i) :
    Function.Injective (cubeEval a l W n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro y₁ y₂ heq
    simp only [cubeEval, Fin.sum_univ_one, Fin.val_zero, zero_add] at heq
    have h0 : (y₁ 0).1 = (y₂ 0).1 := Nat.eq_of_mul_eq_mul_right hl₁ (Nat.add_left_cancel heq)
    ext j
    rw [Subsingleton.elim j 0, h0]
  | succ m hm ih =>
    intro y₁ y₂ heq
    let y₁' : (j : Fin m) → Fin (W (j.1 + 1)) := fun j ↦ y₁ j.castSucc
    let y₂' : (j : Fin m) → Fin (W (j.1 + 1)) := fun j ↦ y₂ j.castSucc
    have hsplit : ∀ y : (j : Fin (m + 1)) → Fin (W (j.1 + 1)),
        cubeEval a l W (m + 1) y =
          cubeEval a l W m (fun j ↦ y j.castSucc) + (y (Fin.last m)).1 * l (m + 1) := by
      intro y
      simp only [cubeEval, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.add_assoc]
    rw [hsplit y₁, hsplit y₂] at heq
    have hm₁ := cubeEval_mem a l W m y₁'
    have hm₂ := cubeEval_mem a l W m y₂'
    have hstep : ∑ j ∈ Finset.Icc 1 m, (W j - 1) * l j < l (m + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      exact hl_gap (m + 1) (by omega) le_rfl
    have hlast_val : (y₁ (Fin.last m)).1 = (y₂ (Fin.last m)).1 := by
      rcases lt_trichotomy (y₁ (Fin.last m)).1 (y₂ (Fin.last m)).1 with hlt | heql | hgt
      · exact absurd heq (ne_of_lt (cubeLevel_translate_lt hm hstep hm₁ hm₂ hlt))
      · exact heql
      · exact absurd heq.symm (ne_of_lt (cubeLevel_translate_lt hm hstep hm₂ hm₁ hgt))
    have hprev_eq : cubeEval a l W m y₁' = cubeEval a l W m y₂' := by
      rw [hlast_val] at heq
      exact Nat.add_right_cancel heq
    have hy' : y₁' = y₂' := ih (fun i hi him ↦ hl_gap i hi (by omega)) hprev_eq
    funext j
    induction j using Fin.lastCases with
    | last => exact Fin.ext hlast_val
    | cast j₀ => exact congrFun hy' j₀

private noncomputable def cubeLevelEquiv (a : ℕ) {n : ℕ} (hn : 1 ≤ n) (l W : ℕ → ℕ)
    (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → i ≤ n → ∑ j ∈ Finset.Ico 1 i, (W j - 1) * l j < l i) :
    ((j : Fin n) → Fin (W (j.1 + 1))) ≃ ↥(cubeLevel (fun _ ↦ a) l W n) :=
  Equiv.ofBijective
    (fun y ↦ ⟨cubeEval a l W n y, cubeEval_mem a l W n y⟩)
    ⟨fun {y₁ y₂} h ↦ @cubeEval_inj a n hn l W hl₁ hl_gap y₁ y₂ (congrArg Subtype.val h),
     fun ⟨m, hm⟩ ↦ let ⟨y, hy⟩ := cubeEval_surj a l W n m hm; ⟨y, Subtype.ext hy⟩⟩

private lemma prod_fin_succ (W : ℕ → ℕ) (n : ℕ) :
    (∏ j : Fin n, W (j.1 + 1)) = ∏ i ∈ Finset.Ico 1 (n + 1), W i :=
  Finset.prod_bij (fun (j : Fin n) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := j.2; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Ico.mp hi; omega⟩,
      Finset.mem_univ _, by have := Finset.mem_Ico.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma exists_mono_cubeLevel_base (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → i < 1 → k i ≤ k (i + 1)) (l : ℕ → ℕ)
    (χ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) 1) → Fin c) :
    ∃ (a₁ : ℕ) (d α : ℕ → ℕ) (γ : Fin c), 1 ≤ a₁ ∧
      (∀ i ∈ Finset.Icc 1 1, 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
      ∃ hsub : cubeLevel (fun _ ↦ a₁) d k 1 ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) 1,
        ∀ m (hm : m ∈ cubeLevel (fun _ ↦ a₁) d k 1), χ ⟨m, hsub hm⟩ = γ := by
  have hW1 : vdwTower k c 1 = Nat.vanDerWaerden c (k 1) := by
    rw [vdwTower_eq k c le_rfl]
    simp
  have hmem₁ : ∀ u : Fin (vdwTower k c 1),
      a + u.1 * l 1 ∈ cubeLevel (fun _ ↦ a) l (vdwTower k c) 1 := by
    intro u
    refine mem_cubeLevel_iff.mpr ⟨fun _ ↦ u.1, fun j hj ↦ ?_, by simp⟩
    have hj' := Finset.mem_Icc.mp hj
    obtain rfl : j = 1 := by omega
    exact u.2
  let col : Fin (Nat.vanDerWaerden c (k 1)) → Fin c :=
    fun u ↦ χ ⟨a + u.1 * l 1, hmem₁ (Fin.cast hW1.symm u)⟩
  obtain ⟨γ, b₁, dStar, hdStar, hprog⟩ := Nat.isArithProgRamsey_vanDerWaerden c (k 1) col
  obtain ⟨hlast, _⟩ := hprog (k 1 - 1) (by dsimp; omega)
  have hW1_pos : 1 ≤ vdwTower k c 1 :=
    le_trans (by omega) (two_le_vdwTower_of_bounded hc hk₁ hk_mono le_rfl le_rfl)
  have hle_pred : b₁ + (k 1 - 1) * dStar ≤ vdwTower k c 1 - 1 := by
    rw [← Nat.lt_add_one_iff, Nat.sub_add_cancel hW1_pos]
    omega
  have hdStar_le : dStar ≤ (vdwTower k c 1 - 1) / (k 1 - 1) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    rw [Nat.mul_comm]
    omega
  have hsub : cubeLevel (fun _ ↦ a + b₁ * l 1) (fun _ ↦ dStar * l 1) k 1 ⊆
      cubeLevel (fun _ ↦ a) l (vdwTower k c) 1 := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hm
    have hx1 : x 1 < k 1 := hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    obtain ⟨hu, _⟩ := hprog (x 1) hx1
    have hm_eq : a + b₁ * l 1 + ∑ j ∈ Finset.Icc 1 1, x j * (dStar * l 1) =
        a + (b₁ + x 1 * dStar) * l 1 := by
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hm_eq]
    exact hmem₁ ⟨b₁ + x 1 * dStar, hW1 ▸ hu⟩
  refine ⟨a + b₁ * l 1, fun _ ↦ dStar * l 1, fun _ ↦ dStar, γ, by omega, fun i hi ↦ ?_,
    hsub, fun m hm ↦ ?_⟩
  · have hi' := Finset.mem_Icc.mp hi
    obtain rfl : i = 1 := by omega
    exact ⟨hdStar, hdStar_le, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hm
    have hx1 : x 1 < k 1 := hx 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    obtain ⟨hu, hcol⟩ := hprog (x 1) hx1
    have hm_eq : a + b₁ * l 1 + ∑ j ∈ Finset.Icc 1 1, x j * (dStar * l 1) =
        a + (b₁ + x 1 * dStar) * l 1 := by
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hsub_eq : (⟨a + b₁ * l 1 + ∑ j ∈ Finset.Icc 1 1, x j * (dStar * l 1),
        hsub hm⟩ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) 1)) =
        ⟨a + (Fin.cast hW1.symm ⟨b₁ + x 1 * dStar, hu⟩).1 * l 1,
          hmem₁ (Fin.cast hW1.symm ⟨b₁ + x 1 * dStar, hu⟩)⟩ := by
      ext
      simpa using hm_eq
    rw [hsub_eq]
    exact hcol

private lemma exists_mono_cubeLevel_step {c m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m)
    {k l : ℕ → ℕ} (hk₁ : 2 ≤ k 1) (hl₁ : 0 < l 1)
    (ih : ∀ (a : ℕ), 1 ≤ a → (∀ i, 1 ≤ i → i < m → k i ≤ k (i + 1)) →
      (∀ i, 2 ≤ i → i ≤ m → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i) →
      ∀ (χ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) m) → Fin c),
      ∃ (aₙ : ℕ) (d α : ℕ → ℕ) (γ : Fin c), 1 ≤ aₙ ∧
        (∀ i ∈ Finset.Icc 1 m, 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
        ∃ hsub : cubeLevel (fun _ ↦ aₙ) d k m ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) m,
          ∀ x (hx : x ∈ cubeLevel (fun _ ↦ aₙ) d k m), χ ⟨x, hsub hx⟩ = γ)
    {a : ℕ} (ha : 1 ≤ a) (hk_mono : ∀ i, 1 ≤ i → i < m + 1 → k i ≤ k (i + 1))
    (hl_gap : ∀ i, 2 ≤ i → i ≤ m + 1 → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i)
    (χ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) (m + 1)) → Fin c) :
    ∃ (aₙ : ℕ) (d α : ℕ → ℕ) (γ : Fin c), 1 ≤ aₙ ∧
      (∀ i ∈ Finset.Icc 1 (m + 1),
        1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
      ∃ hsub : cubeLevel (fun _ ↦ aₙ) d k (m + 1) ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) (m + 1),
        ∀ x (hx : x ∈ cubeLevel (fun _ ↦ aₙ) d k (m + 1)), χ ⟨x, hsub hx⟩ = γ := by
  let W := vdwTower k c
  let eDom := cubeLevelEquiv a hm l W hl₁ (fun i hi him ↦ hl_gap i hi (by omega))
  let Y := (j : Fin m) → Fin (W (j.1 + 1))
  have hcard : Fintype.card (Y → Fin c) = c ^ (∏ j ∈ Finset.Ico 1 (m + 1), W j) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact congrArg (c ^ ·) (prod_fin_succ W m)
  let eCod : (Y → Fin c) ≃ Fin (c ^ (∏ j ∈ Finset.Ico 1 (m + 1), W j)) :=
    Fintype.equivFinOfCardEq hcard
  have hW_succ : W (m + 1) =
      Nat.vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 (m + 1), W j)) (k (m + 1)) :=
    vdwTower_succ k c m
  have hmem_succ : ∀ (m₀ : ℕ) (hm₀ : m₀ ∈ cubeLevel (fun _ ↦ a) l W m) (u : Fin (W (m + 1))),
      m₀ + u.1 * l (m + 1) ∈ cubeLevel (fun _ ↦ a) l W (m + 1) := fun m₀ hm₀ u ↦
    mem_cubeLevel_succ_iff.mpr ⟨m₀, hm₀, u.1, u.2, rfl⟩
  let col : Fin (Nat.vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 (m + 1), W j)) (k (m + 1))) →
      Fin (c ^ (∏ j ∈ Finset.Ico 1 (m + 1), W j)) :=
    fun u ↦ eCod fun y ↦
      χ ⟨(eDom y).1 + (Fin.cast hW_succ.symm u).1 * l (m + 1),
        hmem_succ (eDom y).1 (eDom y).2 (Fin.cast hW_succ.symm u)⟩
  obtain ⟨φ₀, b₁, dStar, hdStar, hprog⟩ :=
    Nat.isArithProgRamsey_vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 (m + 1), W j)) (k (m + 1)) col
  have hk_succ : 2 ≤ k (m + 1) := two_le_of_bounded_mono hk₁ hk_mono (by omega) le_rfl
  obtain ⟨hb₁_vw, hcol_b₁⟩ := hprog 0 (by dsimp; omega)
  have hb₁ : b₁ < W (m + 1) := by
    rw [hW_succ]
    simpa using hb₁_vw
  obtain ⟨hlast_vw, _⟩ := hprog (k (m + 1) - 1) (by dsimp; omega)
  have hW_pos : 1 ≤ W (m + 1) :=
    le_trans (by omega) (two_le_vdwTower_of_bounded hc hk₁ hk_mono (by omega) le_rfl)
  have hle_pred : b₁ + (k (m + 1) - 1) * dStar ≤ W (m + 1) - 1 := by
    rw [← Nat.lt_add_one_iff, Nat.sub_add_cancel hW_pos, hW_succ]
    exact hlast_vw
  have hdStar_le : dStar ≤ (W (m + 1) - 1) / (k (m + 1) - 1) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    rw [Nat.mul_comm]
    omega
  have hcolor_step : ∀ (m₀ : ℕ) (hm₀ : m₀ ∈ cubeLevel (fun _ ↦ a) l W m)
      (r : ℕ) (hr : r < k (m + 1)),
      ∃ hrW : b₁ + r * dStar < W (m + 1),
        χ ⟨m₀ + (b₁ + r * dStar) * l (m + 1), hmem_succ m₀ hm₀ ⟨b₁ + r * dStar, hrW⟩⟩ =
          χ ⟨m₀ + b₁ * l (m + 1), hmem_succ m₀ hm₀ ⟨b₁, hb₁⟩⟩ := by
    intro m₀ hm₀ r hr
    obtain ⟨hr_vw, hcol_r⟩ := hprog r hr
    refine ⟨hW_succ ▸ hr_vw, ?_⟩
    have hfun : (fun y : Y ↦ χ ⟨(eDom y).1 + (b₁ + r * dStar) * l (m + 1),
          hmem_succ (eDom y).1 (eDom y).2 ⟨b₁ + r * dStar, hW_succ ▸ hr_vw⟩⟩) =
        (fun y : Y ↦ χ ⟨(eDom y).1 + b₁ * l (m + 1),
          hmem_succ (eDom y).1 (eDom y).2 ⟨b₁, hb₁⟩⟩) := by
      apply eCod.injective
      have h10 : col ⟨b₁ + r * dStar, hr_vw⟩ = col ⟨b₁ + 0 * dStar, hb₁_vw⟩ :=
        hcol_r.trans hcol_b₁.symm
      simpa [col] using h10
    have hpt := congrFun hfun (eDom.symm ⟨m₀, hm₀⟩)
    have heval : (eDom (eDom.symm ⟨m₀, hm₀⟩)).1 = m₀ :=
      congrArg Subtype.val (eDom.apply_symm_apply ⟨m₀, hm₀⟩)
    simpa [heval] using hpt
  have hshift : ∀ {m' : ℕ}, m' ∈ cubeLevel (fun _ ↦ a + b₁ * l (m + 1)) l W m →
      ∃ m₀ ∈ cubeLevel (fun _ ↦ a) l W m, m' = m₀ + b₁ * l (m + 1) := by
    intro m' hm'
    obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hm'
    refine ⟨a + ∑ j ∈ Finset.Icc 1 m, x j * l j, mem_cubeLevel_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
    omega
  have hshift_mem : ∀ {m' : ℕ}, m' ∈ cubeLevel (fun _ ↦ a + b₁ * l (m + 1)) l W m →
      m' ∈ cubeLevel (fun _ ↦ a) l W (m + 1) := by
    intro m' hm'
    obtain ⟨m₀, hm₀, hm'_eq⟩ := hshift hm'
    rw [hm'_eq]
    exact hmem_succ m₀ hm₀ ⟨b₁, hb₁⟩
  let χ' : ↥(cubeLevel (fun _ ↦ a + b₁ * l (m + 1)) l W m) → Fin c :=
    fun m' ↦ χ ⟨m'.1, hshift_mem m'.2⟩
  obtain ⟨aₙ, d₀, α₀, γ, haₙ, hα₀, hsub₀, hmono₀⟩ :=
    ih (a + b₁ * l (m + 1)) (by omega)
      (fun i hi him ↦ hk_mono i hi (by omega))
      (fun i hi him ↦ hl_gap i hi (by omega)) χ'
  let d : ℕ → ℕ := fun i ↦ if i = m + 1 then dStar * l (m + 1) else d₀ i
  let α : ℕ → ℕ := fun i ↦ if i = m + 1 then dStar else α₀ i
  have hcube_prev : ∀ x₀ ∈ cubeLevel (fun _ ↦ aₙ) d k m,
      x₀ ∈ cubeLevel (fun _ ↦ aₙ) d₀ k m := by
    intro x₀ hx₀
    obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hx₀
    refine mem_cubeLevel_iff.mpr ⟨x, hx, ?_⟩
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hjne : j ≠ m + 1 := by omega
    simp [d, hjne]
  have hsub : cubeLevel (fun _ ↦ aₙ) d k (m + 1) ⊆ cubeLevel (fun _ ↦ a) l W (m + 1) := by
    intro x hx
    obtain ⟨x₀, hx₀, r, hr, rfl⟩ := mem_cubeLevel_succ_iff.mp hx
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := hshift (hsub₀ (hcube_prev x₀ hx₀))
    obtain ⟨hrW, _⟩ := hcolor_step m₀ hm₀ r hr
    have hx_eq : x₀ + r * d (m + 1) = m₀ + (b₁ + r * dStar) * l (m + 1) := by
      simp only [d, ↓reduceIte, hm₀_eq]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hx_eq]
    exact hmem_succ m₀ hm₀ ⟨b₁ + r * dStar, hrW⟩
  refine ⟨aₙ, d, α, γ, haₙ, fun i hi ↦ ?_, hsub, fun x hx ↦ ?_⟩
  · have hi' := Finset.mem_Icc.mp hi
    by_cases him : i = m + 1
    · subst him
      simp only [d, α, ↓reduceIte]
      exact ⟨hdStar, hdStar_le, trivial⟩
    · simp only [d, α, him, ↓reduceIte]
      exact hα₀ i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)
  · obtain ⟨x₀, hx₀, r, hr, rfl⟩ := mem_cubeLevel_succ_iff.mp hx
    have hx₀' := hsub₀ (hcube_prev x₀ hx₀)
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := hshift hx₀'
    obtain ⟨hrW, hcol_eq⟩ := hcolor_step m₀ hm₀ r hr
    have hx_eq : x₀ + r * d (m + 1) = m₀ + (b₁ + r * dStar) * l (m + 1) := by
      simp only [d, ↓reduceIte, hm₀_eq]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hLHS : (⟨x₀ + r * d (m + 1), hsub hx⟩ : ↥(cubeLevel (fun _ ↦ a) l W (m + 1))) =
        ⟨m₀ + (b₁ + r * dStar) * l (m + 1), hmem_succ m₀ hm₀ ⟨b₁ + r * dStar, hrW⟩⟩ := by
      ext
      exact hx_eq
    have hRHS : (⟨m₀ + b₁ * l (m + 1), hmem_succ m₀ hm₀ ⟨b₁, hb₁⟩⟩ :
          ↥(cubeLevel (fun _ ↦ a) l W (m + 1))) =
        ⟨x₀, hshift_mem hx₀'⟩ := by
      ext
      exact hm₀_eq.symm
    rw [hLHS, hcol_eq, hRHS]
    exact hmono₀ x₀ (hcube_prev x₀ hx₀)

private lemma exists_mono_cubeLevel_aux (c : ℕ) (hc : 1 ≤ c) (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (l : ℕ → ℕ) (hl₁ : 0 < l 1) :
    ∀ n : ℕ, 1 ≤ n →
      ∀ (a : ℕ), 1 ≤ a →
      (∀ i, 1 ≤ i → i < n → k i ≤ k (i + 1)) →
      (∀ i, 2 ≤ i → i ≤ n → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i) →
      ∀ (χ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) n) → Fin c),
      ∃ (aₙ : ℕ) (d α : ℕ → ℕ) (γ : Fin c), 1 ≤ aₙ ∧
        (∀ i ∈ Finset.Icc 1 n, 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
        ∃ hsub : cubeLevel (fun _ ↦ aₙ) d k n ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) n,
          ∀ m (hm : m ∈ cubeLevel (fun _ ↦ aₙ) d k n), χ ⟨m, hsub hm⟩ = γ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro a ha hk_mono _ χ
    exact exists_mono_cubeLevel_base a c ha hc k hk₁ hk_mono l χ
  | succ _ hm ih =>
    intro a ha hk_mono hl_gap χ
    exact exists_mono_cubeLevel_step hc hm hk₁ hl₁ ih ha hk_mono hl_gap χ

/-- Every `c`-coloring of the `n`-th finite cube level `cubeLevel (fun _ ↦ a) l (vdwTower k c) n`
(`a, c, n ≥ 1`) with monotone lengths `2 ≤ k 1 ≤ ⋯ ≤ k n` and sparse steps `l` admits a
monochromatic subcube `cubeLevel (fun _ ↦ aₙ) d k n` with `1 ≤ aₙ` and
`d i = α i * l i` for `1 ≤ α i ≤ (vdwTower k c i - 1) / (k i - 1)`. -/
theorem exists_mono_cubeLevel_of_fin_coloring
    (a c n : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n) (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → i < n → k i ≤ k (i + 1))
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → i ≤ n → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i)
    (χ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) n) → Fin c) :
    ∃ (aₙ : ℕ) (d α : ℕ → ℕ) (γ : Fin c), 1 ≤ aₙ ∧
      (∀ i ∈ Finset.Icc 1 n, 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
      ∃ hsub : cubeLevel (fun _ ↦ aₙ) d k n ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) n,
        ∀ m (hm : m ∈ cubeLevel (fun _ ↦ aₙ) d k n), χ ⟨m, hsub hm⟩ = γ :=
  exists_mono_cubeLevel_aux c hc k hk₁ l hl₁ n hn a ha hk_mono hl_gap χ

/-- Ambient `ℕ → Fin c` coloring variant of the finite-level monochromatic cube theorem. -/
theorem exists_mono_cubeLevel
    (a c n : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n) (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → i < n → k i ≤ k (i + 1))
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → i ≤ n → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i)
    (χ : ℕ → Fin c) :
    ∃ (aₙ : ℕ) (d α : ℕ → ℕ) (γ : Fin c), 1 ≤ aₙ ∧
      (∀ i ∈ Finset.Icc 1 n, 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
      cubeLevel (fun _ ↦ aₙ) d k n ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) n ∧
      ∀ m ∈ cubeLevel (fun _ ↦ aₙ) d k n, χ m = γ := by
  obtain ⟨aₙ, d, α, γ, haₙ, hα, hsub, hmono⟩ :=
    exists_mono_cubeLevel_of_fin_coloring a c n ha hc hn k hk₁ hk_mono l hl₁ hl_gap
      (fun m ↦ χ m.1)
  exact ⟨aₙ, d, α, γ, haₙ, hα, hsub, fun m hm ↦ hmono m hm⟩

end FiniteLevel

section CubeUnion

private lemma infinite_inter_fiber_of_le {S : Set ℕ} (hS : S.Infinite) (f : ℕ → ℕ) (B : ℕ)
    (hf : ∀ m ∈ S, f m ≤ B) :
    ∃ v ≤ B, {m ∈ S | f m = v}.Infinite := by
  have hInf : Infinite S := Set.infinite_coe_iff.mpr hS
  let g : S → Fin (B + 1) := fun m ↦ ⟨f m.1, Nat.lt_succ_of_le (hf m.1 m.2)⟩
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber g
  refine ⟨v.1, Nat.le_of_lt_succ v.2, ?_⟩
  have himg : Subtype.val '' (g ⁻¹' {v}) = {m ∈ S | f m = v.1} := by
    ext m
    constructor
    · rintro ⟨⟨m', hm'⟩, hgm, rfl⟩
      exact ⟨hm', congrArg Fin.val (Set.mem_singleton_iff.mp hgm)⟩
    · rintro ⟨hmS, hfm⟩
      exact ⟨⟨m, hmS⟩, Set.mem_singleton_iff.mpr (Fin.ext hfm), rfl⟩
  rw [← himg]
  exact (Set.infinite_coe_iff.mp hv).image (Subtype.val_injective.injOn)

private lemma infinite_fin_fiber {S : Set ℕ} (hS : S.Infinite) {c : ℕ} (f : ℕ → Fin c) :
    ∃ γ : Fin c, {m ∈ S | f m = γ}.Infinite := by
  have hInf : Infinite S := Set.infinite_coe_iff.mpr hS
  let g : S → Fin c := fun m ↦ f m.1
  obtain ⟨γ, hγ⟩ := Finite.exists_infinite_fiber g
  refine ⟨γ, ?_⟩
  have himg : Subtype.val '' (g ⁻¹' {γ}) = {m ∈ S | f m = γ} := by
    ext m
    constructor
    · rintro ⟨⟨m', hm'⟩, hgm, rfl⟩
      exact ⟨hm', Set.mem_singleton_iff.mp hgm⟩
    · rintro ⟨hmS, hfm⟩
      exact ⟨⟨m, hmS⟩, Set.mem_singleton_iff.mpr hfm, rfl⟩
  rw [← himg]
  exact (Set.infinite_coe_iff.mp hγ).image (Subtype.val_injective.injOn)

private lemma exists_coherent_index_seq (αSeq : ℕ → ℕ → ℕ) (B : ℕ → ℕ)
    (S₀ : Set ℕ) (hS₀_inf : S₀.Infinite)
    (hbd : ∀ m ∈ S₀, ∀ i, 1 ≤ i → i ≤ m → αSeq m i ≤ B i) :
    ∃ n : ℕ → ℕ, (∀ t, n t ∈ S₀) ∧ (∀ t, t ≤ n t) ∧
      ∀ {i j : ℕ}, 1 ≤ j → j ≤ i → αSeq (n i) j = αSeq (n j) j := by
  classical
  have hshrink : ∀ (t : ℕ) (T : Set ℕ), T.Infinite → T ⊆ S₀ →
      ∃ T' ⊆ T, T'.Infinite ∧ (∀ m ∈ T', t + 1 ≤ m) ∧
        ∀ m₁ ∈ T', ∀ m₂ ∈ T', αSeq m₁ (t + 1) = αSeq m₂ (t + 1) := by
    intro t T hT hTsub
    let T1 : Set ℕ := T \ {m : ℕ | m < t + 1}
    have hT1_inf : T1.Infinite := hT.sdiff (Set.finite_lt_nat (t + 1))
    have hbd1 : ∀ m ∈ T1, αSeq m (t + 1) ≤ B (t + 1) := fun m hm ↦
      hbd m (hTsub hm.1) (t + 1) (by omega) (not_lt.mp hm.2)
    obtain ⟨v, _, hT2_inf⟩ := infinite_inter_fiber_of_le hT1_inf (fun m ↦ αSeq m (t + 1)) _ hbd1
    refine ⟨{m ∈ T1 | αSeq m (t + 1) = v}, fun _ hm ↦ hm.1.1, hT2_inf, fun _ hm ↦ ?_,
      fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    · exact not_lt.mp hm.1.2
    · exact hm₁.2.trans hm₂.2.symm
  let chain : ℕ → {T : Set ℕ // T.Infinite ∧ T ⊆ S₀} := fun t ↦
    Nat.recOn t ⟨S₀, hS₀_inf, Set.Subset.rfl⟩ fun t prev ↦
      let h := hshrink t prev.1 prev.2.1 prev.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.1,
        Set.Subset.trans (Classical.choose_spec h).1 prev.2.2⟩
  have hchain_succ_sub : ∀ t, (chain (t + 1)).1 ⊆ (chain t).1 := fun t ↦
    (Classical.choose_spec (hshrink t (chain t).1 (chain t).2.1 (chain t).2.2)).1
  have hchain_sub_of_le : ∀ {i j : ℕ}, j ≤ i → (chain i).1 ⊆ (chain j).1 := by
    intro i j hji
    induction i, hji using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ m _ ih => exact Set.Subset.trans (hchain_succ_sub m) ih
  have hchain_ge : ∀ t m, m ∈ (chain (t + 1)).1 → t + 1 ≤ m := fun t ↦
    (Classical.choose_spec (hshrink t (chain t).1 (chain t).2.1 (chain t).2.2)).2.2.1
  have hchain_alpha : ∀ t, ∀ m₁ ∈ (chain (t + 1)).1, ∀ m₂ ∈ (chain (t + 1)).1,
      αSeq m₁ (t + 1) = αSeq m₂ (t + 1) := fun t ↦
    (Classical.choose_spec (hshrink t (chain t).1 (chain t).2.1 (chain t).2.2)).2.2.2
  let n : ℕ → ℕ := fun t ↦ Classical.choose (chain t).2.1.nonempty
  have hn_mem : ∀ t, n t ∈ (chain t).1 := fun t ↦ Classical.choose_spec (chain t).2.1.nonempty
  refine ⟨n, fun t ↦ (chain t).2.2 (hn_mem t), fun t ↦ ?_, fun {i j} hj1 hji ↦ ?_⟩
  · rcases t with _ | u
    · exact Nat.zero_le _
    · exact hchain_ge u (n (u + 1)) (hn_mem (u + 1))
  · rcases j with _ | u
    · omega
    · exact hchain_alpha u (n i) (hchain_sub_of_le hji (hn_mem i)) (n (u + 1)) (hn_mem (u + 1))

/-- **Generalized infinitary van der Waerden theorem** (triplet cube-union form): for every
`c`-coloring of `cubeUnion (fun _ ↦ a) l (vdwTower k c)` (`a, c ≥ 1`, monotone `2 ≤ k 1 ≤ ⋯`,
sparse steps `l`), there exist sequences `a', d, α : ℕ → ℕ` and a color `γ : Fin c` with
`1 ≤ a' i`, `1 ≤ α i ≤ (vdwTower k c i - 1) / (k i - 1)`, `d i = α i * l i`,
`cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower k c)`, and `cubeUnion a' d k` monochromatic
with color `γ`. -/
theorem exists_mono_cubeUnion_of_fin_coloring
    (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i)
    (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower k c)) → Fin c) :
    ∃ (a' d α : ℕ → ℕ) (γ : Fin c), (∀ i, 1 ≤ i → 1 ≤ a' i) ∧
      (∀ i, 1 ≤ i → 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
      ∃ hsub : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower k c),
        ∀ m (hm : m ∈ cubeUnion a' d k), χ ⟨m, hsub hm⟩ = γ := by
  classical
  have hlevel : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ (b : ℕ) (dm αm : ℕ → ℕ) (γm : Fin c), 1 ≤ b ∧
        (∀ i ∈ Finset.Icc 1 m,
          1 ≤ αm i ∧ αm i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ dm i = αm i * l i) ∧
        ∃ hsub : cubeLevel (fun _ ↦ b) dm k m ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) m,
          ∀ x (hx : x ∈ cubeLevel (fun _ ↦ b) dm k m),
            χ ⟨x, cubeLevel_subset_cubeUnion hm (hsub hx)⟩ = γm := by
    intro m hm
    exact exists_mono_cubeLevel_of_fin_coloring a c m ha hc hm k hk₁
      (fun i hi _ ↦ hk_mono i hi) l hl₁ (fun i hi _ ↦ hl_gap i hi)
      (fun x ↦ χ ⟨x.1, cubeLevel_subset_cubeUnion hm x.2⟩)
  let bSeq : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m then Classical.choose (hlevel m hm) else 1
  let dSeq : ℕ → ℕ → ℕ := fun m ↦
    if hm : 1 ≤ m then Classical.choose (Classical.choose_spec (hlevel m hm)) else fun _ ↦ 0
  let αSeq : ℕ → ℕ → ℕ := fun m ↦
    if hm : 1 ≤ m then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hlevel m hm)))
    else fun _ ↦ 0
  let γSeq : ℕ → Fin c := fun m ↦
    if hm : 1 ≤ m then
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hlevel m hm))))
    else ⟨0, hc⟩
  have hbSeq : ∀ m, 1 ≤ m → 1 ≤ bSeq m := by
    intro m hm
    simp only [bSeq, hm, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hlevel m hm))))).1
  have hαSeq : ∀ m, 1 ≤ m → ∀ i ∈ Finset.Icc 1 m,
      1 ≤ αSeq m i ∧ αSeq m i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ dSeq m i = αSeq m i * l i := by
    intro m hm
    simp only [αSeq, dSeq, hm, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hlevel m hm))))).2.1
  have hsubSeq : ∀ m, 1 ≤ m →
      cubeLevel (fun _ ↦ bSeq m) (dSeq m) k m ⊆ cubeLevel (fun _ ↦ a) l (vdwTower k c) m := by
    intro m hm
    simp only [bSeq, dSeq, hm, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hlevel m hm))))).2.2.1
  have hmonoSeq : ∀ m (hm : 1 ≤ m) x (hx : x ∈ cubeLevel (fun _ ↦ bSeq m) (dSeq m) k m),
      χ ⟨x, cubeLevel_subset_cubeUnion hm (hsubSeq m hm hx)⟩ = γSeq m := by
    intro m hm x hx
    have hx' : x ∈ cubeLevel (fun _ ↦ Classical.choose (hlevel m hm))
        (Classical.choose (Classical.choose_spec (hlevel m hm))) k m := by
      simpa only [bSeq, dSeq, hm, ↓reduceDIte] using hx
    simpa only [γSeq, hm, ↓reduceDIte] using
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hlevel m hm))))).2.2.2 x hx'
  have hIci_inf : ({m : ℕ | 1 ≤ m}).Infinite := by
    have hcomp : ({m : ℕ | m < 1})ᶜ = {m : ℕ | 1 ≤ m} := by
      ext m
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      omega
    rw [← hcomp]
    exact (Set.finite_lt_nat 1).infinite_compl
  obtain ⟨γ, hS₀_inf⟩ := infinite_fin_fiber hIci_inf γSeq
  let S₀ : Set ℕ := {m ∈ {m : ℕ | 1 ≤ m} | γSeq m = γ}
  obtain ⟨n, hn_S₀, hn_ge, halpha_stab⟩ := exists_coherent_index_seq αSeq
    (fun i ↦ (vdwTower k c i - 1) / (k i - 1)) S₀ hS₀_inf
    (fun m hm i hi him ↦ (hαSeq m hm.1 i (Finset.mem_Icc.mpr ⟨hi, him⟩)).2.1)
  let a' : ℕ → ℕ := fun i ↦ bSeq (n i)
  let α : ℕ → ℕ := fun i ↦ αSeq (n i) i
  let d : ℕ → ℕ := fun i ↦ α i * l i
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a' i := fun i hi ↦ hbSeq (n i) (le_trans hi (hn_ge i))
  have hα : ∀ i, 1 ≤ i →
      1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i := by
    intro i hi
    have hni : 1 ≤ n i := le_trans hi (hn_ge i)
    have h := hαSeq (n i) hni i (Finset.mem_Icc.mpr ⟨hi, hn_ge i⟩)
    exact ⟨h.1, h.2.1, rfl⟩
  have hk_pos : ∀ i, 1 ≤ i → 1 ≤ k i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_trans (by omega) hk₁
    | succ m hm ih => exact le_trans ih (hk_mono m hm)
  have hlevel_sub : ∀ i, 1 ≤ i →
      cubeLevel a' d k i ⊆ cubeLevel (fun _ ↦ bSeq (n i)) (dSeq (n i)) k (n i) := by
    intro i hi m hm
    obtain ⟨x, hx, rfl⟩ := mem_cubeLevel_iff.mp hm
    have hm_ni : a' i + ∑ j ∈ Finset.Icc 1 i, x j * d j ∈
        cubeLevel (fun _ ↦ bSeq (n i)) (dSeq (n i)) k i := by
      refine mem_cubeLevel_iff.mpr ⟨x, hx, ?_⟩
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hni : 1 ≤ n i := le_trans hi (hn_ge i)
      have hdj := (hαSeq (n i) hni j (Finset.mem_Icc.mpr ⟨hj'.1, le_trans hj'.2 (hn_ge i)⟩)).2.2
      rw [hdj, halpha_stab hj'.1 hj'.2]
    exact cubeLevel_subset_of_const_base_le (hn_ge i)
      (fun j hj ↦ hk_pos j (Finset.mem_Icc.mp hj).1) hm_ni
  have hsub : cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower k c) := by
    intro m hm
    obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
    have hni : 1 ≤ n i := le_trans hi (hn_ge i)
    exact cubeLevel_subset_cubeUnion hni (hsubSeq (n i) hni (hlevel_sub i hi hmi))
  refine ⟨a', d, α, γ, ha', hα, hsub, fun m hm ↦ ?_⟩
  obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
  have hni : 1 ≤ n i := le_trans hi (hn_ge i)
  have hγni : γSeq (n i) = γ := (hn_S₀ i).2
  rw [← hγni]
  exact hmonoSeq (n i) hni m (hlevel_sub i hi hmi)

/-- Ambient `ℕ → Fin c` coloring variant of the generalized infinitary van der Waerden theorem. -/
theorem exists_mono_cubeUnion
    (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1))
    (l : ℕ → ℕ) (hl₁ : 0 < l 1)
    (hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i)
    (χ : ℕ → Fin c) :
    ∃ (a' d α : ℕ → ℕ) (γ : Fin c), (∀ i, 1 ≤ i → 1 ≤ a' i) ∧
      (∀ i, 1 ≤ i → 1 ≤ α i ∧ α i ≤ (vdwTower k c i - 1) / (k i - 1) ∧ d i = α i * l i) ∧
      cubeUnion a' d k ⊆ cubeUnion (fun _ ↦ a) l (vdwTower k c) ∧
      ∀ m ∈ cubeUnion a' d k, χ m = γ := by
  obtain ⟨a', d, α, γ, ha', hα, hsub, hmono⟩ :=
    exists_mono_cubeUnion_of_fin_coloring a c ha hc k hk₁ hk_mono l hl₁ hl_gap (fun m ↦ χ m.1)
  exact ⟨a', d, α, γ, ha', hα, hsub, fun m hm ↦ hmono m hm⟩

end CubeUnion

section InfinitaryVanDerWaerden

/-- **Infinitary van der Waerden's theorem** on `ℕ+`: for every finite color type `κ`, every
monotone progression-length sequence `2 ≤ k 1 ≤ k 2 ≤ ⋯`, and every coloring `χ : ℕ+ → κ`,
there exist a step sequence `d : ℕ → ℕ+` and a color `γ : κ` such that for every `n ≥ 1`, some
shift `aₙ : ℕ+` makes `{aₙ + ∑ i ∈ Finset.Icc 1 n, x i * d i | x i < k i}` monochromatic of
color `γ`. -/
theorem infinitary_van_der_waerden {κ : Type*} [Finite κ] (k : ℕ → ℕ) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) (χ : ℕ+ → κ) :
    ∃ (d : ℕ → ℕ+) (γ : κ), ∀ n : ℕ, 1 ≤ n → ∃ aₙ : ℕ+, ∀ x : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 n, x i < k i) →
      χ ⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc 1 n, x i * (d i : ℕ), Nat.add_pos_left aₙ.2 _⟩ = γ := by
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hc : 1 ≤ c := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (e (χ 1)).isLt)
  obtain ⟨l, hl⟩ := exists_isSparseStepSeq (vdwTower k c)
  have hl₁ : 0 < l 1 := hl.pos le_rfl
  have hl_gap : ∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i :=
    fun i hi ↦ isSparseStepSeq_iff.mp hl i (by omega)
  let χ' : ↥(cubeUnion (fun _ ↦ 1) l (vdwTower k c)) → Fin c :=
    fun m ↦ e (χ ⟨m.1, pos_of_mem_cubeUnion (fun _ _ ↦ le_rfl) m.2⟩)
  obtain ⟨a', d, α, γ', ha', hα, hsub, hmono⟩ :=
    exists_mono_cubeUnion_of_fin_coloring 1 c le_rfl hc k hk₁ hk_mono l hl₁ hl_gap χ'
  have hd_pos : ∀ i, 1 ≤ i → 0 < d i := by
    intro i hi
    obtain ⟨hαi, _, hdi⟩ := hα i hi
    rw [hdi]
    exact Nat.mul_pos hαi (hl.pos hi)
  let dPlus : ℕ → ℕ+ := fun i ↦ if hi : 1 ≤ i then ⟨d i, hd_pos i hi⟩ else 1
  refine ⟨dPlus, e.symm γ', fun n hn ↦ ?_⟩
  let aₙ : ℕ+ := ⟨a' n, ha' n hn⟩
  refine ⟨aₙ, fun x hx ↦ ?_⟩
  have hsum : ∑ i ∈ Finset.Icc 1 n, x i * (dPlus i : ℕ) =
      ∑ i ∈ Finset.Icc 1 n, x i * d i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    simp [dPlus, hi1]
  let m : ℕ := a' n + ∑ i ∈ Finset.Icc 1 n, x i * d i
  have hm : m ∈ cubeUnion a' d k :=
    cubeLevel_subset_cubeUnion hn (mem_cubeLevel_iff.mpr ⟨x, hx, rfl⟩)
  have hcol : e (χ ⟨m, pos_of_mem_cubeUnion (fun _ _ ↦ le_rfl) (hsub hm)⟩) = γ' := hmono m hm
  have hpt : (⟨(aₙ : ℕ) + ∑ i ∈ Finset.Icc 1 n, x i * (dPlus i : ℕ),
      Nat.add_pos_left aₙ.2 _⟩ : ℕ+) =
      ⟨m, pos_of_mem_cubeUnion (fun _ _ ↦ le_rfl) (hsub hm)⟩ := by
    ext
    simp [aₙ, m, hsum]
  rw [hpt]
  exact (e.symm_apply_eq.mpr hcol.symm).symm

end InfinitaryVanDerWaerden

section NonVacuity

/-- Concrete intended-domain joint non-vacuity check for `exists_mono_cubeLevel_of_fin_coloring`:
`a = 1`, `c = 2`, `n = 2`, `k i = i + 1`, a sparse step sequence `l`, and a surjective coloring
`χ` jointly satisfy every hypothesis of the finite-level theorem. -/
theorem exists_joint_prop_one_instance :
    ∃ (a c n : ℕ) (k l : ℕ → ℕ)
      (χ : ↥(cubeLevel (fun _ ↦ a) l (vdwTower k c) n) → Fin c),
      a = 1 ∧ c = 2 ∧ n = 2 ∧ k = (fun i ↦ i + 1) ∧
      1 ≤ a ∧ 1 ≤ c ∧ 1 ≤ n ∧ 2 ≤ k 1 ∧
      (∀ i, 1 ≤ i → i < n → k i ≤ k (i + 1)) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i → i ≤ n → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i) ∧
      Function.Surjective χ := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  obtain ⟨l, hl⟩ := exists_isSparseStepSeq (vdwTower k 2)
  have hl₁ : 0 < l 1 := hl.pos le_rfl
  have hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1) := fun i _ ↦ by dsimp [k]; omega
  have hw1 : 2 ≤ vdwTower k 2 1 :=
    two_le_vdwTower (by omega) (by dsimp [k]; omega) hk_mono le_rfl
  have hw2 : 2 ≤ vdwTower k 2 2 :=
    two_le_vdwTower (by omega) (by dsimp [k]; omega) hk_mono (by omega)
  have hm0 : 1 ∈ cubeLevel (fun _ ↦ 1) l (vdwTower k 2) 2 :=
    base_mem_cubeLevel fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> omega
  have hm1 : 1 + l 1 ∈ cubeLevel (fun _ ↦ 1) l (vdwTower k 2) 2 := by
    refine mem_cubeLevel_iff.mpr ⟨fun j ↦ if j = 1 then 1 else 0, fun j hj ↦ ?_, ?_⟩
    · have hj' := Finset.mem_Icc.mp hj
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp <;> omega
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
      simp
  let χ : ↥(cubeLevel (fun _ ↦ 1) l (vdwTower k 2) 2) → Fin 2 :=
    fun m ↦ if m.1 = 1 then 0 else 1
  refine ⟨1, 2, 2, k, l, χ, rfl, rfl, rfl, rfl, le_rfl, by omega, by omega, by dsimp [k]; omega,
    fun i _ _ ↦ by dsimp [k]; omega, hl₁, fun i hi _ ↦ isSparseStepSeq_iff.mp hl i (by omega), ?_⟩
  rintro ⟨_ | _ | v, hv⟩
  · exact ⟨⟨1, hm0⟩, by simp [χ]⟩
  · exact ⟨⟨1 + l 1, hm1⟩, by simp [χ, Nat.ne_of_gt hl₁]⟩
  · omega

/-- Concrete intended-domain joint non-vacuity check for `exists_mono_cubeUnion_of_fin_coloring`:
`a = 1`, `c = 2`, `k i = i + 1`, a sparse step sequence `l`, and a surjective coloring `χ` jointly
satisfy every hypothesis of the cube-union theorem. -/
theorem exists_joint_thm_two_instance :
    ∃ (a c : ℕ) (k l : ℕ → ℕ)
      (χ : ↥(cubeUnion (fun _ ↦ a) l (vdwTower k c)) → Fin c),
      a = 1 ∧ c = 2 ∧ k = (fun i ↦ i + 1) ∧
      1 ≤ a ∧ 1 ≤ c ∧ 2 ≤ k 1 ∧
      (∀ i, 1 ≤ i → k i ≤ k (i + 1)) ∧
      0 < l 1 ∧
      (∀ i, 2 ≤ i → ∑ j ∈ Finset.Ico 1 i, (vdwTower k c j - 1) * l j < l i) ∧
      Function.Surjective χ := by
  let k : ℕ → ℕ := fun i ↦ i + 1
  obtain ⟨l, hl⟩ := exists_isSparseStepSeq (vdwTower k 2)
  have hl₁ : 0 < l 1 := hl.pos le_rfl
  have hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1) := fun i _ ↦ by dsimp [k]; omega
  have hw1 : 2 ≤ vdwTower k 2 1 :=
    two_le_vdwTower (by omega) (by dsimp [k]; omega) hk_mono le_rfl
  have hm0 : 1 ∈ cubeUnion (fun _ ↦ 1) l (vdwTower k 2) :=
    cubeLevel_subset_cubeUnion le_rfl <| base_mem_cubeLevel fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      obtain rfl : j = 1 := by omega
      omega
  have hm1 : 1 + l 1 ∈ cubeUnion (fun _ ↦ 1) l (vdwTower k 2) := by
    refine cubeLevel_subset_cubeUnion le_rfl (mem_cubeLevel_iff.mpr ⟨fun _ ↦ 1, fun j hj ↦ ?_, ?_⟩)
    · have hj' := Finset.mem_Icc.mp hj
      obtain rfl : j = 1 := by omega
      dsimp
      omega
    · simp
  let χ : ↥(cubeUnion (fun _ ↦ 1) l (vdwTower k 2)) → Fin 2 :=
    fun m ↦ if m.1 = 1 then 0 else 1
  refine ⟨1, 2, k, l, χ, rfl, rfl, rfl, le_rfl, by omega, by dsimp [k]; omega, hk_mono, hl₁,
    fun i hi ↦ isSparseStepSeq_iff.mp hl i (by omega), ?_⟩
  rintro ⟨_ | _ | v, hv⟩
  · exact ⟨⟨1, hm0⟩, by simp [χ]⟩
  · exact ⟨⟨1 + l 1, hm1⟩, by simp [χ, Nat.ne_of_gt hl₁]⟩
  · omega

end NonVacuity

end Papers.arxiv_2305_08403
