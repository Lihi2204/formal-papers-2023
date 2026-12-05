module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden

/-!
# Theoretical Foundations of the $L$ Number and Theorem 2.1

This module formalizes the foundational definitions and Theorem 2.1 from Section 2 of
*"On SAT Solvers and Ramsey-type Numbers"* (`arXiv:2312.01159`, `ramseysat.tex`), together with the
$4 \times 4$ lower-bound witness for $R_2(L)$:

1. **Grid $L$-configurations and the $L$ number**: A monochromatic $L$ in an $n \times n$ grid
   (`Papers.«arxiv-2312.01159».HasMonoL` on `Fin n × Fin n` and
   `Papers.«arxiv-2312.01159».HasMonoLIccOne` on `[n] × [n]`) is a triple
   `{(i, j), (i, j + t), (i + t, j + t)}` with `1 ≤ t`. We define
   `Papers.«arxiv-2312.01159».IsLRamsey n c` and the $L$ number $R_c(L)$
   (`Papers.«arxiv-2312.01159».lNumber c`).
2. **Theorem 2.1 ($L$ Number Theorem)**: For every `c ≥ 1`, there exists `n > c` such that every
   `c`-coloring of `[n] × [n]` contains a monochromatic $L$ (derived from the finitary Gallai–Witt
   homothetic theorem), and every valid threshold satisfies `c < n`.
3. **Lower bound $R_2(L) > 4$**: Explicit $2$-coloring `Papers.«arxiv-2312.01159».lTwoGrid4` of
   `Fin 4 × Fin 4` with no monochromatic $L$.

## Main declarations

- `Papers.«arxiv-2312.01159».HasMonoL`, `Papers.«arxiv-2312.01159».HasMonoLIccOne`,
  `Papers.«arxiv-2312.01159».hasMonoL_comp_finEquivIccOne_iff`: monochromatic $L$-subgrid
  predicates on `Fin n × Fin n` and `[n] × [n]`.
- `Papers.«arxiv-2312.01159».IsLRamsey`, `Papers.«arxiv-2312.01159».isLRamsey_iff_iccOne`,
  `Papers.«arxiv-2312.01159».lNumber`, `Papers.«arxiv-2312.01159».lNumber_le_iff`,
  `Papers.«arxiv-2312.01159».lt_lNumber_iff`: $L$-Ramsey predicates and the $L$ number $R_c(L)$.
- `Papers.«arxiv-2312.01159».exists_isLRamsey`, `Papers.«arxiv-2312.01159».lt_lNumber`,
  `Papers.«arxiv-2312.01159».isLRamsey_lNumber`: Theorem 2.1 ($L$ Number Theorem).
- `Papers.«arxiv-2312.01159».hasMonoLBool`, `Papers.«arxiv-2312.01159».hasMonoLBool_eq_false_iff`,
  `Papers.«arxiv-2312.01159».lTwoGrid4`, `Papers.«arxiv-2312.01159».not_isLRamsey_four_two`:
  computable $L$-checker and $4 \times 4$ witness showing `¬ IsLRamsey 4 2`.

## Source correspondence

Formalizes Section 2 (definitions and Theorem 2.1) of
`ramseysat.tex` (`arXiv:2312.01159`):
- Definition of $L$ (`ramseysat.tex`, line 90): `Papers.«arxiv-2312.01159».HasMonoL`,
  `Papers.«arxiv-2312.01159».HasMonoLIccOne`.
- Theorem 2.1 (`ramseysat.tex`, lines 91–93): `Papers.«arxiv-2312.01159».exists_isLRamsey`,
  `Papers.«arxiv-2312.01159».lt_lNumber`, `Papers.«arxiv-2312.01159».isLRamsey_lNumber`,
  `Papers.«arxiv-2312.01159».lNumber_le_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

open Combinatorics

/-! ### 1. Grid $L$-configurations and the $L$ number $R_c(L)$ -/

section Definitions

variable {κ κ' : Type*}

/-- A coloring `col : Fin n × Fin n → κ` contains a monochromatic right isosceles triangle $L$ of
positive side length `t ≥ 1` at `{(i, j), (i, j + t), (i + t, j + t)}`. -/
def HasMonoL (n : ℕ) (col : Fin n × Fin n → κ) : Prop :=
  ∃ (r : κ) (i j t : ℕ), 1 ≤ t ∧ ∃ (hi : i + t < n) (hj : j + t < n),
    col (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi⟩,
        ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_right j t) hj⟩) = r ∧
      col (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi⟩, ⟨j + t, hj⟩) = r ∧
      col (⟨i + t, hi⟩, ⟨j + t, hj⟩) = r

/-- Definitional equality for `HasMonoL`. -/
theorem hasMonoL_def (n : ℕ) (col : Fin n × Fin n → κ) :
    HasMonoL n col =
      (∃ (r : κ) (i j t : ℕ), 1 ≤ t ∧ ∃ (hi : i + t < n) (hj : j + t < n),
        col (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi⟩,
            ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_right j t) hj⟩) = r ∧
          col (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi⟩, ⟨j + t, hj⟩) = r ∧
          col (⟨i + t, hi⟩, ⟨j + t, hj⟩) = r) := rfl

/-- Unfolding equivalence for `HasMonoL`. -/
@[simp, grind =] theorem hasMonoL_iff {n : ℕ} {col : Fin n × Fin n → κ} :
    HasMonoL n col ↔
      ∃ (r : κ) (i j t : ℕ), 1 ≤ t ∧ ∃ (hi : i + t < n) (hj : j + t < n),
        col (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi⟩,
            ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_right j t) hj⟩) = r ∧
          col (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi⟩, ⟨j + t, hj⟩) = r ∧
          col (⟨i + t, hi⟩, ⟨j + t, hj⟩) = r := Iff.rfl

/-- `1`-indexed `[n] × [n]` version of `HasMonoL`. -/
def HasMonoLIccOne (n : ℕ)
    (col : {x : ℕ // 1 ≤ x ∧ x ≤ n} × {y : ℕ // 1 ≤ y ∧ y ≤ n} → κ) : Prop :=
  ∃ (r : κ) (i j t : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j), 1 ≤ t ∧
    ∃ (hi : i + t ≤ n) (hj : j + t ≤ n),
      col (⟨i, ⟨hi1, le_trans (Nat.le_add_right i t) hi⟩⟩,
          ⟨j, ⟨hj1, le_trans (Nat.le_add_right j t) hj⟩⟩) = r ∧
        col (⟨i, ⟨hi1, le_trans (Nat.le_add_right i t) hi⟩⟩,
            ⟨j + t, ⟨Nat.le_add_right_of_le hj1, hj⟩⟩) = r ∧
        col (⟨i + t, ⟨Nat.le_add_right_of_le hi1, hi⟩⟩,
            ⟨j + t, ⟨Nat.le_add_right_of_le hj1, hj⟩⟩) = r

/-- Definitional equality for `HasMonoLIccOne`. -/
theorem hasMonoLIccOne_def (n : ℕ)
    (col : {x : ℕ // 1 ≤ x ∧ x ≤ n} × {y : ℕ // 1 ≤ y ∧ y ≤ n} → κ) :
    HasMonoLIccOne n col =
      (∃ (r : κ) (i j t : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j), 1 ≤ t ∧
        ∃ (hi : i + t ≤ n) (hj : j + t ≤ n),
          col (⟨i, ⟨hi1, le_trans (Nat.le_add_right i t) hi⟩⟩,
              ⟨j, ⟨hj1, le_trans (Nat.le_add_right j t) hj⟩⟩) = r ∧
            col (⟨i, ⟨hi1, le_trans (Nat.le_add_right i t) hi⟩⟩,
                ⟨j + t, ⟨Nat.le_add_right_of_le hj1, hj⟩⟩) = r ∧
            col (⟨i + t, ⟨Nat.le_add_right_of_le hi1, hi⟩⟩,
                ⟨j + t, ⟨Nat.le_add_right_of_le hj1, hj⟩⟩) = r) := rfl

/-- Unfolding equivalence for `HasMonoLIccOne`. -/
@[simp, grind =] theorem hasMonoLIccOne_iff {n : ℕ}
    {col : {x : ℕ // 1 ≤ x ∧ x ≤ n} × {y : ℕ // 1 ≤ y ∧ y ≤ n} → κ} :
    HasMonoLIccOne n col ↔
      ∃ (r : κ) (i j t : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j), 1 ≤ t ∧
        ∃ (hi : i + t ≤ n) (hj : j + t ≤ n),
          col (⟨i, ⟨hi1, le_trans (Nat.le_add_right i t) hi⟩⟩,
              ⟨j, ⟨hj1, le_trans (Nat.le_add_right j t) hj⟩⟩) = r ∧
            col (⟨i, ⟨hi1, le_trans (Nat.le_add_right i t) hi⟩⟩,
                ⟨j + t, ⟨Nat.le_add_right_of_le hj1, hj⟩⟩) = r ∧
            col (⟨i + t, ⟨Nat.le_add_right_of_le hi1, hi⟩⟩,
                ⟨j + t, ⟨Nat.le_add_right_of_le hj1, hj⟩⟩) = r := Iff.rfl

/-- Equivalence between `HasMonoL` on `Fin n × Fin n` and `HasMonoLIccOne` on `[n] × [n]`
via `Nat.finEquivIccOne`. -/
theorem hasMonoL_comp_finEquivIccOne_iff {n : ℕ}
    {col : {x : ℕ // 1 ≤ x ∧ x ≤ n} × {y : ℕ // 1 ≤ y ∧ y ≤ n} → κ} :
    HasMonoL n (fun p ↦ col (Nat.finEquivIccOne n p.1, Nat.finEquivIccOne n p.2)) ↔
      HasMonoLIccOne n col := by
  refine ⟨fun ⟨r, i, j, t, ht, hi, hj, h1, h2, h3⟩ ↦ ?_,
    fun ⟨r, i, j, t, hi1, hj1, ht, hi, hj, h1, h2, h3⟩ ↦ ?_⟩
  · refine ⟨r, i + 1, j + 1, t, by omega, by omega, ht, by omega, by omega, ?_, ?_, ?_⟩
    · simpa [Nat.finEquivIccOne_def] using h1
    · exact (congrArg col (Prod.ext
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]))
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega)))).symm.trans h2
    · exact (congrArg col (Prod.ext
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega)))).symm.trans h3
  · refine ⟨r, i - 1, j - 1, t, ht, by omega, by omega, ?_, ?_, ?_⟩
    · exact (congrArg col (Prod.ext
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega)))).trans h1
    · exact (congrArg col (Prod.ext
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega)))).trans h2
    · exact (congrArg col (Prod.ext
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega))
        (Subtype.ext (by simp [Nat.finEquivIccOne_def]; omega)))).trans h3

/-- Upward persistence of `HasMonoL` along `Fin.castLE hmn`. -/
theorem HasMonoL.of_castLE {m n : ℕ} {col : Fin n × Fin n → κ} (hmn : m ≤ n)
    (h : HasMonoL m (fun p ↦ col (Fin.castLE hmn p.1, Fin.castLE hmn p.2))) :
    HasMonoL n col := by
  rcases h with ⟨r, i, j, t, ht, hi, hj, h1, h2, h3⟩
  exact ⟨r, i, j, t, ht, lt_of_lt_of_le hi hmn, lt_of_lt_of_le hj hmn, h1, h2, h3⟩

/-- Pushforward of `HasMonoL` along a palette map `f : κ → κ'`. -/
theorem HasMonoL.map_color {n : ℕ} {col : Fin n × Fin n → κ} (f : κ → κ')
    (h : HasMonoL n col) : HasMonoL n (f ∘ col) := by
  rcases h with ⟨r, i, j, t, ht, hi, hj, h1, h2, h3⟩
  exact ⟨f r, i, j, t, ht, hi, hj, congrArg f h1, congrArg f h2, congrArg f h3⟩

/-- Grid side `n` is $L$-Ramsey for `c` colors if every `Fin c`-coloring of `Fin n × Fin n`
contains a monochromatic $L$. -/
def IsLRamsey (n c : ℕ) : Prop :=
  ∀ col : Fin n × Fin n → Fin c, HasMonoL n col

/-- Definitional equality for `IsLRamsey`. -/
theorem isLRamsey_def (n c : ℕ) :
    IsLRamsey n c = ∀ col : Fin n × Fin n → Fin c, HasMonoL n col := rfl

/-- Unfolding equivalence for `IsLRamsey`. -/
@[simp, grind =] theorem isLRamsey_iff {n c : ℕ} :
    IsLRamsey n c ↔ ∀ col : Fin n × Fin n → Fin c, HasMonoL n col := Iff.rfl

/-- `1`-indexed `[n] × [n]` characterization of `IsLRamsey`. -/
theorem isLRamsey_iff_iccOne {n c : ℕ} :
    IsLRamsey n c ↔
      ∀ col : {x : ℕ // 1 ≤ x ∧ x ≤ n} × {y : ℕ // 1 ≤ y ∧ y ≤ n} → Fin c,
        HasMonoLIccOne n col := by
  refine ⟨fun h col ↦ hasMonoL_comp_finEquivIccOne_iff.mp
    (h fun p ↦ col (Nat.finEquivIccOne n p.1, Nat.finEquivIccOne n p.2)), fun h col ↦ ?_⟩
  let col' : {x : ℕ // 1 ≤ x ∧ x ≤ n} × {y : ℕ // 1 ≤ y ∧ y ≤ n} → Fin c :=
    fun p ↦ col ((Nat.finEquivIccOne n).symm p.1, (Nat.finEquivIccOne n).symm p.2)
  have h' := hasMonoL_comp_finEquivIccOne_iff.mpr (h col')
  simpa [col'] using h'

/-- Upward persistence of `IsLRamsey` in grid size `n`. -/
theorem IsLRamsey.mono_left {m n c : ℕ} (hmn : m ≤ n) (hm : IsLRamsey m c) :
    IsLRamsey n c :=
  fun col ↦ (hm fun p ↦ col (Fin.castLE hmn p.1, Fin.castLE hmn p.2)).of_castLE hmn

/-- The $L$ number $R_c(L)$, defined as the least positive integer `n` such that every
`c`-coloring of `[n] × [n]` contains a monochromatic $L$. -/
noncomputable def lNumber (c : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ IsLRamsey n c}

/-- Definitional equality for `lNumber`. -/
theorem lNumber_def (c : ℕ) :
    lNumber c = sInf {n : ℕ | 0 < n ∧ IsLRamsey n c} := rfl

end Definitions

/-! ### 2. $L$ Number Theorem (Theorem 2.1) -/

/-- No grid of side `n ≤ c` (for `1 ≤ c`) forces a monochromatic $L$: coloring `(i, j)` by `j`
avoids all monochromatic $L$'s since `(i, j)` and `(i, j + t)` lie in distinct rows when `1 ≤ t`. -/
theorem not_isLRamsey_of_le {n c : ℕ} (hn : n ≤ c) (hc : 1 ≤ c) : ¬ IsLRamsey n c := by
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain ⟨_, _, _, _, _, hi, _⟩ := h fun _ ↦ ⟨0, hc⟩
    omega
  · obtain ⟨_, i, j, t, ht, _, hj, h1, h2, _⟩ :=
      h fun p ↦ ⟨p.2.1, lt_of_lt_of_le p.2.2 hn⟩
    have heq : j = j + t := by simpa using congrArg Fin.val (h1.trans h2.symm)
    omega

/-- **Theorem 2.1 ($L$ Number Theorem)**: For every positive integer `c`, there exists `n > c`
such that every `c`-coloring of `[n] × [n]` contains a monochromatic $L$. -/
theorem exists_isLRamsey {c : ℕ} (hc : 1 ≤ c) : ∃ n : ℕ, c < n ∧ IsLRamsey n c := by
  classical
  let pt00 : Fin 2 → ℕ := fun _ ↦ 0
  let pt01 : Fin 2 → ℕ := fun k ↦ if k.1 = 0 then 0 else 1
  let pt11 : Fin 2 → ℕ := fun _ ↦ 1
  let F : Finset (Fin 2 → ℕ) := {pt00, pt01, pt11}
  obtain ⟨N, hN_pos, hgw⟩ := exists_fin_mono_homothetic_copy (κ := Fin c) 2 F
  have hram : IsLRamsey N c := by
    intro col
    obtain ⟨a, d, r, hd, hmono⟩ := hgw (fun v ↦ col (v 0, v 1))
    obtain ⟨hb00, hc00⟩ := hmono pt00 (by simp [F])
    obtain ⟨hb01, hc01⟩ := hmono pt01 (by simp [F])
    obtain ⟨hb11, hc11⟩ := hmono pt11 (by simp [F])
    have hi : a 0 + d < N := by simpa [pt11] using hb11 0
    have hj : a 1 + d < N := by simpa [pt11] using hb11 1
    refine ⟨r, a 0, a 1, d, hd, hi, hj, ?_, ?_, ?_⟩
    · exact (congrArg col (Prod.ext (Fin.ext (by simp [pt00]))
        (Fin.ext (by simp [pt00])))).symm.trans hc00
    · exact (congrArg col (Prod.ext (Fin.ext (by simp [pt01]))
        (Fin.ext (by simp [pt01])))).symm.trans hc01
    · exact (congrArg col (Prod.ext (Fin.ext (by simp [pt11]))
        (Fin.ext (by simp [pt11])))).symm.trans hc11
  have hgt : c < N := by
    by_contra! hle
    exact not_isLRamsey_of_le hle hc hram
  exact ⟨N, hgt, hram⟩

/-- For `1 ≤ c`, `c < lNumber c`. -/
theorem lt_lNumber {c : ℕ} (hc : 1 ≤ c) : c < lNumber c := by
  by_contra! hle
  obtain ⟨n, hgt, hram⟩ := exists_isLRamsey hc
  have hmem : lNumber c ∈ {m : ℕ | 0 < m ∧ IsLRamsey m c} :=
    Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ IsLRamsey m c})
      ⟨n, lt_of_le_of_lt (Nat.zero_le c) hgt, hram⟩
  exact not_isLRamsey_of_le hle hc hmem.2

/-- Attainment of `lNumber c`: `IsLRamsey (lNumber c) c` holds for every `c ≥ 1`. -/
theorem isLRamsey_lNumber {c : ℕ} (hc : 1 ≤ c) : IsLRamsey (lNumber c) c := by
  obtain ⟨n, hgt, hram⟩ := exists_isLRamsey hc
  exact (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ IsLRamsey m c})
    ⟨n, lt_of_le_of_lt (Nat.zero_le c) hgt, hram⟩).2

/-- Threshold equivalence for `lNumber c` (`1 ≤ c`). -/
@[simp, grind =] theorem lNumber_le_iff {c n : ℕ} (hc : 1 ≤ c) :
    lNumber c ≤ n ↔ IsLRamsey n c := by
  refine ⟨fun hle ↦ (isLRamsey_lNumber hc).mono_left hle, fun hram ↦ ?_⟩
  have hn : 0 < n := by
    by_contra! h0
    have h0' : n = 0 := by omega
    subst h0'
    exact not_isLRamsey_of_le (Nat.zero_le c) hc hram
  exact Nat.sInf_le ⟨hn, hram⟩

/-- Strict lower-bound characterization for `lNumber c` (`1 ≤ c`). -/
theorem lt_lNumber_iff {c n : ℕ} (hc : 1 ≤ c) :
    n < lNumber c ↔ ¬ IsLRamsey n c := by
  rw [← not_le, lNumber_le_iff hc]

/-! ### 3. Computable $L$-checker and $4 \times 4$ lower-bound witness -/

/-- Boolean checker verifying that a finite grid coloring `col : Fin n × Fin n → Fin c` contains
no monochromatic $L$. -/
def hasMonoLBool (n c : ℕ) (col : Fin n × Fin n → Fin c) : Bool :=
  (List.finRange n).any fun i ↦
    (List.finRange n).any fun j ↦
      (List.range n).any fun t ↦
        decide (1 ≤ t) &&
          if hi : i.1 + t < n then
            if hj : j.1 + t < n then
              let c0 := col (i, j)
              (col (i, ⟨j.1 + t, hj⟩) == c0) && (col (⟨i.1 + t, hi⟩, ⟨j.1 + t, hj⟩) == c0)
            else false
          else false

/-- Definitional equality for `hasMonoLBool`. -/
theorem hasMonoLBool_def (n c : ℕ) (col : Fin n × Fin n → Fin c) :
    hasMonoLBool n c col =
      (List.finRange n).any fun i ↦
        (List.finRange n).any fun j ↦
          (List.range n).any fun t ↦
            decide (1 ≤ t) &&
              if hi : i.1 + t < n then
                if hj : j.1 + t < n then
                  let c0 := col (i, j)
                  (col (i, ⟨j.1 + t, hj⟩) == c0) && (col (⟨i.1 + t, hi⟩, ⟨j.1 + t, hj⟩) == c0)
                else false
              else false := rfl

/-- Exact soundness/completeness bridge between `hasMonoLBool` and `HasMonoL`. -/
theorem hasMonoLBool_eq_false_iff {n c : ℕ} {col : Fin n × Fin n → Fin c} :
    hasMonoLBool n c col = false ↔ ¬ HasMonoL n col := by
  rw [Bool.eq_false_iff, hasMonoLBool_def, hasMonoL_iff]
  apply not_congr
  simp only [List.any_eq_true, List.mem_finRange, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i, j, t, _, ht, hrest⟩
    split_ifs at hrest with hi hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    exact ⟨col (i, j), i.1, j.1, t, ht, hi, hj, rfl, hrest.1, hrest.2⟩
  · rintro ⟨_, i, j, t, ht, hi, hj, h1, h2, h3⟩
    have hi0 : i < n := lt_of_le_of_lt (Nat.le_add_right i t) hi
    have hj0 : j < n := lt_of_le_of_lt (Nat.le_add_right j t) hj
    refine ⟨⟨i, hi0⟩, ⟨j, hj0⟩, t, by omega, ht, ?_⟩
    simp only [hi, hj, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h2.trans h1.symm, h3.trans h1.symm⟩

/-- Explicit $2$-coloring of `Fin 4 × Fin 4` (`1010 / 1010 / 0101 / 1101`) avoiding monochromatic
$L$'s. -/
def lTwoGrid4 (p : Fin 4 × Fin 4) : Fin 2 :=
  let bits : Array (Fin 2) := #[1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1]
  bits[p.1.1 * 4 + p.2.1]'(by simp [bits]; omega)

/-- `lTwoGrid4` avoids all monochromatic $L$'s in `Fin 4 × Fin 4`. -/
theorem not_hasMonoL_lTwoGrid4 : ¬ HasMonoL 4 lTwoGrid4 :=
  hasMonoLBool_eq_false_iff.mp (by decide)

/-- Consequently `¬ IsLRamsey 4 2` (`4 < R_2(L)`). -/
theorem not_isLRamsey_four_two : ¬ IsLRamsey 4 2 :=
  fun h ↦ not_hasMonoL_lTwoGrid4 (h lTwoGrid4)

end Papers.arxiv_2312_01159

end
