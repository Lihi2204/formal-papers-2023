module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Britten, Michael Kinyon, Kenneth Kunen,
   and J. D. Phillips, "Loops with universal and semi-universal flexibility", arXiv:2312.06061 (v1),
   https://arxiv.org/abs/2312.06061. Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Variety

/-!
# Foundations and Semi-Universal Flexibility (Sections 2 and 3)

Section 2 definitions (`sec:intro`) and Section 3 results (`sec:leftSUF`) from
*Loops with universal and semi-universal flexibility* (`arXiv:2312.06061v1`), built directly on
`PaperLib.Algebra.Loop.Variety` and `PaperLib.Algebra.Loop.Isotope`:
- Section 2: universally flexible (`Loop.IsUniversallyFlexible`), left/right semi-universally
  flexible (`Loop.IsLeftSUF`, `Loop.IsRightSUF`, `Loop.IsSUF`), and equational / commutator
  characterizations `\eqref{eq:uflex}`--`\eqref{eq:hflex-t2}`.
- Section 3: alternative left-SUF equation `\eqref{eq:leftSUF3}`, associativity transfer
  `Lemma~\ref{lem:assoc}`, power-commutation `Lemma~\ref{lem:xyx}`, power-associativity of left
  SUF loops (`Theorem~\ref{thm:pa}`), the fivefold SUF associativity equivalence `\eqref{eqn:abc}`,
  generalized power flexibility `Theorem~\ref{thm:xyx}`, and the 6-element left-SUF, non-right-SUF
  example (`Table~\ref{table:lsuf}`) with all structural properties (simplicity, trivial nuclei,
  two-element proper subloops, `LIP`, `LALT`, and automorphisms `R(x) L(x)⁻¹`).

## Main declarations

- `Papers.arxiv_2312_06061.leftSUF_rdiv_eq`,
  `Papers.arxiv_2312_06061.leftSUF_assoc_iff_assoc_mul_left`,
  `Papers.arxiv_2312_06061.leftSUF_assoc_iff_assoc_ldiv_right`,
  `Papers.arxiv_2312_06061.leftSUF_mul_zpow_assoc`,
  `Papers.arxiv_2312_06061.leftSUF_isPowerAssociative`,
  `Papers.arxiv_2312_06061.suf_assoc_fivefold`,
  `Papers.arxiv_2312_06061.suf_zpow_mul_zpow_assoc`,
  `Papers.arxiv_2312_06061.suf_commute_leftMulPerm_rightMulPerm_zpow`: general left-SUF and SUF
  associativity and power theorems.
- `Papers.arxiv_2312_06061.LeftSUFLoop6`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.isLeftSUF`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.not_isRightSUF`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.isSimple`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.leftNucleus_eq_singleton`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.midNucleus_eq_singleton`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.rightNucleus_eq_singleton`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.subloop_eq_of_isSubloop`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.hasLeftInverseProperty`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.isLeftAlternative`,
  `Papers.arxiv_2312_06061.LeftSUFLoop6.rightMulCompLeftMulInvAut`: the 6-element
  counterexample (`table:lsuf`).

## Source correspondence

- `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06061

open Loop

/-! ### Section 3: Left SUF and SUF Power-Associativity -/

section LeftSUFTheory
variable {L : Type*} [Loop L]

/-- Equation `\eqref{eq:leftSUF3}`: in a left SUF loop,
`(x * (y * u)) / u = (x * (y * (x * u))) / (x * u)` for all `u, x, y : L`. -/
theorem leftSUF_rdiv_eq (h : IsLeftSUF L) (u x y : L) :
    Quasigroup.rdiv (x * (y * u)) u =
      Quasigroup.rdiv (x * (y * (x * u))) (x * u) := by
  have heq := isLeftSUF_iff_eq.mp h u (x * u) (y * u)
  simp only [Quasigroup.mul_rdiv_cancel] at heq
  exact Quasigroup.mul_right_cancel (x := x * u) <| by
    rw [Quasigroup.rdiv_mul_cancel, ← heq]

/-- Equivalence `(i) ↔ (ii)` of `Lemma~\ref{lem:assoc}`: in a left SUF loop `L`,
`a * (b * c) = (a * b) * c ↔ (a * b) * (a * c) = a * (b * (a * c))`. -/
theorem leftSUF_assoc_iff_assoc_mul_left (h : IsLeftSUF L) (a b c : L) :
    a * (b * c) = (a * b) * c ↔ (a * b) * (a * c) = a * (b * (a * c)) := by
  have h1 := leftSUF_rdiv_eq h c a b
  constructor
  · intro habc
    rw [habc] at h1
    have h2 := congrArg (· * (a * c)) h1
    simp only [Quasigroup.mul_rdiv_cancel, Quasigroup.rdiv_mul_cancel] at h2
    exact h2
  · intro hmul
    have h2 : Quasigroup.rdiv (a * (b * c)) c = a * b := by
      rw [h1, ← hmul, Quasigroup.mul_rdiv_cancel]
    exact (Quasigroup.rdiv_eq_iff.mp h2).symm

/-- Equivalence `(i) ↔ (iii)` of `Lemma~\ref{lem:assoc}`: in a left SUF loop `L`,
`a * (b * c) = (a * b) * c ↔ (a * b) * Quasigroup.ldiv a c = a * (b * Quasigroup.ldiv a c)`. -/
theorem leftSUF_assoc_iff_assoc_ldiv_right (h : IsLeftSUF L) (a b c : L) :
    a * (b * c) = (a * b) * c ↔
      (a * b) * Quasigroup.ldiv a c = a * (b * Quasigroup.ldiv a c) := by
  have h1 := leftSUF_assoc_iff_assoc_mul_left h a b (Quasigroup.ldiv a c)
  rw [Quasigroup.mul_ldiv_cancel] at h1
  exact eq_comm.trans (h1.symm.trans eq_comm)

/-- Helper step for `Lemma~\ref{lem:xyx}`: shifting the exponent by `+1` or `-1`. -/
private theorem leftSUF_mul_zpow_assoc_step (h : IsLeftSUF L) (x y : L) (n : ℤ) :
    (x * (y * zpow x n) = (x * y) * zpow x n) ↔
      (x * (y * zpow x (n + 1)) = (x * y) * zpow x (n + 1)) := by
  have h1 := leftSUF_assoc_iff_assoc_mul_left h x y (zpow x n)
  rw [← Loop.zpow_add_one x n] at h1
  exact h1.trans eq_comm

/-- `Lemma~\ref{lem:xyx}`: in a left SUF loop `L`, `x * (y * zpow x n) = (x * y) * zpow x n`
for all `x, y : L` and `n : ℤ`. -/
theorem leftSUF_mul_zpow_assoc (h : IsLeftSUF L) (x y : L) (n : ℤ) :
    x * (y * zpow x n) = (x * y) * zpow x n := by
  induction n using Int.induction_on with
  | zero => simp only [Loop.zpow_zero, mul_one]
  | succ k ih => exact (leftSUF_mul_zpow_assoc_step h x y k).mp ih
  | pred k ih =>
    have hstep := leftSUF_mul_zpow_assoc_step h x y (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1 + 1 : ℤ) = -(k : ℤ) by omega] at hstep
    exact hstep.mpr ih

/-- `Theorem~\ref{thm:pa}`: every left SUF loop is power-associative. -/
theorem leftSUF_isPowerAssociative (h : IsLeftSUF L) : IsPowerAssociative L := by
  rw [isPowerAssociative_iff_zpow_add]
  intro x m n
  induction m using Int.induction_on with
  | zero => simp only [Loop.zpow_zero, one_mul, zero_add]
  | succ k ih =>
    rw [Loop.zpow_add_one, show (k : ℤ) + 1 + n = (k : ℤ) + n + 1 by omega,
      Loop.zpow_add_one, ← ih]
    exact (leftSUF_mul_zpow_assoc h x (zpow x k) n).symm
  | pred k ih =>
    apply Quasigroup.mul_left_cancel (x := x)
    have hstep := leftSUF_mul_zpow_assoc h x (zpow x (-(k : ℤ) - 1)) n
    rw [← Loop.zpow_add_one, show (-(k : ℤ) - 1 + 1 : ℤ) = -(k : ℤ) by omega] at hstep
    have hrhs : x * zpow x (-(k : ℤ) - 1 + n) = zpow x (-(k : ℤ) - 1 + n + 1) :=
      (Loop.zpow_add_one x _).symm
    rw [hrhs, show (-(k : ℤ) - 1 + n + 1 : ℤ) = -(k : ℤ) + n by omega, ← ih]
    exact hstep

end LeftSUFTheory

section SUFTheory
variable {L : Type*} [Loop L]

/-- Right-SUF dual of `Lemma~\ref{lem:assoc}`: obtained by duality on `MulOpposite L`. -/
private theorem rightSUF_assoc_iff_mul_right_assoc (h : IsRightSUF L) (a b c : L) :
    (a * b) * c = a * (b * c) ↔
      ((a * c) * b) * c = (a * c) * (b * c) := by
  have hop : IsLeftSUF (MulOpposite L) := isLeftSUF_mulOpposite_iff.mpr h
  have h1 := leftSUF_assoc_iff_assoc_mul_left hop
    (MulOpposite.op c) (MulOpposite.op b) (MulOpposite.op a)
  have hl : (MulOpposite.op c * (MulOpposite.op b * MulOpposite.op a) =
      MulOpposite.op c * MulOpposite.op b * MulOpposite.op a) ↔
      (a * b) * c = a * (b * c) := by
    simp only [← MulOpposite.op_mul, MulOpposite.op_inj, eq_comm]
  have hr : ((MulOpposite.op c * MulOpposite.op b) * (MulOpposite.op c * MulOpposite.op a) =
      MulOpposite.op c * (MulOpposite.op b * (MulOpposite.op c * MulOpposite.op a))) ↔
      ((a * c) * b) * c = (a * c) * (b * c) := by
    simp only [← MulOpposite.op_mul, MulOpposite.op_inj, eq_comm]
  exact hl.symm.trans (h1.trans hr)

/-- Right-SUF dual `(i) ↔ (v)` of `\eqref{eqn:abc}` via `MulOpposite L`. -/
private theorem rightSUF_assoc_iff_rdiv_left_assoc (h : IsRightSUF L) (a b c : L) :
    (a * b) * c = a * (b * c) ↔
      (Quasigroup.rdiv a c * b) * c = Quasigroup.rdiv a c * (b * c) := by
  have hop : IsLeftSUF (MulOpposite L) := isLeftSUF_mulOpposite_iff.mpr h
  have h1 := leftSUF_assoc_iff_assoc_ldiv_right hop
    (MulOpposite.op c) (MulOpposite.op b) (MulOpposite.op a)
  have hl : (MulOpposite.op c * (MulOpposite.op b * MulOpposite.op a) =
      MulOpposite.op c * MulOpposite.op b * MulOpposite.op a) ↔
      (a * b) * c = a * (b * c) := by
    simp only [← MulOpposite.op_mul, MulOpposite.op_inj, eq_comm]
  have hr : ((MulOpposite.op c * MulOpposite.op b) *
      Quasigroup.ldiv (MulOpposite.op c) (MulOpposite.op a) =
      MulOpposite.op c * (MulOpposite.op b *
        Quasigroup.ldiv (MulOpposite.op c) (MulOpposite.op a))) ↔
      (Quasigroup.rdiv a c * b) * c = Quasigroup.rdiv a c * (b * c) := by
    simp only [MulOpposite.op_ldiv, ← MulOpposite.op_mul, MulOpposite.op_inj, eq_comm]
  exact hl.symm.trans (h1.trans hr)

/-- Equation `\eqref{eqn:abc}`: fivefold equivalence for associativity in an SUF loop `L`. -/
theorem suf_assoc_fivefold (h : IsSUF L) (a b c : L) :
    ((a * b) * c = a * (b * c) ↔ (a * b) * (a * c) = a * (b * (a * c))) ∧
    ((a * b) * c = a * (b * c) ↔ ((a * c) * b) * c = (a * c) * (b * c)) ∧
    ((a * b) * c = a * (b * c) ↔
      (a * b) * Quasigroup.ldiv a c = a * (b * Quasigroup.ldiv a c)) ∧
    ((a * b) * c = a * (b * c) ↔
      (Quasigroup.rdiv a c * b) * c = Quasigroup.rdiv a c * (b * c)) :=
  ⟨eq_comm.trans (leftSUF_assoc_iff_assoc_mul_left h.1 a b c),
    rightSUF_assoc_iff_mul_right_assoc h.2 a b c,
    eq_comm.trans (leftSUF_assoc_iff_assoc_ldiv_right h.1 a b c),
    rightSUF_assoc_iff_rdiv_left_assoc h.2 a b c⟩

private theorem suf_assoc_pos_pos (h : IsSUF L) (x y : L) (hpa : IsPowerAssociative L) :
    ∀ m n : ℕ, (zpow x (m : ℤ) * y) * zpow x (n : ℤ) =
      zpow x (m : ℤ) * (y * zpow x (n : ℤ)) := by
  intro m n
  induction hm : m + n using Nat.strong_induction_on generalizing m n with
  | _ k ih =>
    rcases m with _ | m'
    · simp only [Nat.cast_zero, Loop.zpow_zero, one_mul]
    rcases n with _ | n'
    · simp only [Nat.cast_zero, Loop.zpow_zero, mul_one]
    by_cases hlt : m' + 1 < n' + 1
    · have hih := ih ((m' + 1) + (n' - m')) (by omega) (m' + 1) (n' - m') rfl
      have hr := (suf_assoc_fivefold h (zpow x ((m' + 1 : ℕ) : ℤ)) y
        (zpow x ((n' - m' : ℕ) : ℤ))).1
      rw [hpa.zpow_add,
        show ((m' + 1 : ℕ) : ℤ) + ((n' - m' : ℕ) : ℤ) = ((n' + 1 : ℕ) : ℤ) by omega] at hr
      exact hr.mp hih
    · by_cases hgt : n' + 1 < m' + 1
      · have hih := ih ((m' - n') + (n' + 1)) (by omega) (m' - n') (n' + 1) rfl
        have hl := (suf_assoc_fivefold h (zpow x ((m' - n' : ℕ) : ℤ)) y
          (zpow x ((n' + 1 : ℕ) : ℤ))).2.1
        rw [hpa.zpow_add,
          show ((m' - n' : ℕ) : ℤ) + ((n' + 1 : ℕ) : ℤ) = ((m' + 1 : ℕ) : ℤ) by omega] at hl
        exact hl.mp hih
      · have heq : m' = n' := by omega
        subst heq
        exact h.isFlexible (zpow x ((m' + 1 : ℕ) : ℤ)) y

/-- `Theorem~\ref{thm:xyx}`: in an SUF loop `L`, `(x^m * y) * x^n = x^m * (y * x^n)` for all
`x, y : L` and all `m, n : ℤ`. Equivalently, `leftMulPerm (zpow x m)` and
`rightMulPerm (zpow x n)` commute. -/
theorem suf_zpow_mul_zpow_assoc (h : IsSUF L) (x y : L) (m n : ℤ) :
    (zpow x m * y) * zpow x n = zpow x m * (y * zpow x n) := by
  have hpa : IsPowerAssociative L := leftSUF_isPowerAssociative h.1
  have hshift_r : ∀ a b : ℤ,
      ((zpow x a * y) * zpow x b = zpow x a * (y * zpow x b)) ↔
      ((zpow x a * y) * zpow x (a + b) = zpow x a * (y * zpow x (a + b))) := fun a b ↦ by
    have hr := (suf_assoc_fivefold h (zpow x a) y (zpow x b)).1
    rwa [hpa.zpow_add] at hr
  have hshift_l : ∀ a b : ℤ,
      ((zpow x a * y) * zpow x b = zpow x a * (y * zpow x b)) ↔
      ((zpow x (a + b) * y) * zpow x b = zpow x (a + b) * (y * zpow x b)) := fun a b ↦ by
    have hl := (suf_assoc_fivefold h (zpow x a) y (zpow x b)).2.1
    rwa [hpa.zpow_add] at hl
  have hshift_ri : ∀ a b i : ℤ,
      ((zpow x a * y) * zpow x b = zpow x a * (y * zpow x b)) ↔
      ((zpow x a * y) * zpow x (i * a + b) = zpow x a * (y * zpow x (i * a + b))) := by
    intro a b i
    induction i using Int.induction_on with
    | zero => simp only [zero_mul, zero_add]
    | succ k ih =>
      rw [ih, hshift_r a ((k : ℤ) * a + b),
        show ((k : ℤ) + 1) * a + b = a + ((k : ℤ) * a + b) by rw [Int.add_mul, Int.one_mul]; omega]
    | pred k ih =>
      have h1 := hshift_r a ((-(k : ℤ) - 1) * a + b)
      rw [show a + ((-(k : ℤ) - 1) * a + b) = -(k : ℤ) * a + b by
        rw [Int.sub_mul, Int.one_mul]; omega] at h1
      exact ih.trans h1.symm
  have hshift_lj : ∀ a b j : ℤ,
      ((zpow x a * y) * zpow x b = zpow x a * (y * zpow x b)) ↔
      ((zpow x (a + j * b) * y) * zpow x b = zpow x (a + j * b) * (y * zpow x b)) := by
    intro a b j
    induction j using Int.induction_on with
    | zero => simp only [zero_mul, add_zero]
    | succ k ih =>
      rw [ih, hshift_l (a + (k : ℤ) * b) b,
        show a + ((k : ℤ) + 1) * b = a + (k : ℤ) * b + b by rw [Int.add_mul, Int.one_mul]; omega]
    | pred k ih =>
      have h1 := hshift_l (a + (-(k : ℤ) - 1) * b) b
      rw [show a + (-(k : ℤ) - 1) * b + b = a + -(k : ℤ) * b by
        rw [Int.sub_mul, Int.one_mul]; omega] at h1
      exact ih.trans h1.symm
  by_cases hm0 : m = 0
  · subst hm0; simp only [Loop.zpow_zero, one_mul]
  by_cases hn0 : n = 0
  · subst hn0; simp only [Loop.zpow_zero, mul_one]
  obtain ⟨i, hi⟩ : ∃ i : ℤ, 0 < i * m + n := by
    by_cases hm_pos : 0 < m
    · refine ⟨(n.natAbs + 1 : ℤ), ?_⟩
      have h1 : (n.natAbs + 1 : ℤ) ≤ (n.natAbs + 1 : ℤ) * m :=
        le_mul_of_one_le_right (by omega) (by omega)
      omega
    · refine ⟨-(n.natAbs + 1 : ℤ), ?_⟩
      have hm_neg : 1 ≤ -m := by omega
      have h1 : (n.natAbs + 1 : ℤ) ≤ (n.natAbs + 1 : ℤ) * (-m) :=
        le_mul_of_one_le_right (by omega) hm_neg
      rw [Int.neg_mul, ← Int.mul_neg]
      omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 0 < m + j * (i * m + n) := by
    refine ⟨(m.natAbs + 1 : ℤ), ?_⟩
    have h1 : (m.natAbs + 1 : ℤ) ≤ (m.natAbs + 1 : ℤ) * (i * m + n) :=
      le_mul_of_one_le_right (by omega) (by omega)
    omega
  rw [hshift_ri m n i, hshift_lj m (i * m + n) j]
  lift (m + j * (i * m + n)) to ℕ using le_of_lt hj with a ha
  lift (i * m + n) to ℕ using le_of_lt hi with b hb
  exact suf_assoc_pos_pos h x y hpa a b

/-- Permutation commutator form of `Theorem~\ref{thm:xyx}`: in an SUF loop `L`,
`leftMulPerm (zpow x m)` commutes with `rightMulPerm (zpow x n)`. -/
theorem suf_commute_leftMulPerm_rightMulPerm_zpow (h : IsSUF L) (x : L) (m n : ℤ) :
    Commute (Quasigroup.leftMulPerm (zpow x m)) (Quasigroup.rightMulPerm (zpow x n)) :=
  Equiv.ext fun y ↦ (suf_zpow_mul_zpow_assoc h x y m n).symm

end SUFTheory

/-! ### Section 3 Example (`Table~\ref{table:lsuf}`) -/

/-- The 6-element loop of `Table~\ref{table:lsuf}`: left semi-universally flexible, not right
semi-universally flexible, simple, with trivial nuclei, only 2-element proper subloops, `LIP`,
`LALT`, and every `R(x) * L(x)⁻¹` an automorphism. -/
@[ext] structure LeftSUFLoop6 where
  /-- Underlying index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

namespace LeftSUFLoop6

/-- Multiplication table of `Table~\ref{table:lsuf}`. -/
def mulVal (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 0, _ => y
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 1
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 5 | 4, 4 => 0 | 4, 5 => 3
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0
  | _, _ => y

/-- Left division table of `Table~\ref{table:lsuf}` (`x \ y = x * y`). -/
def ldivVal (x y : Fin 6) : Fin 6 := mulVal x y

/-- Right division table of `Table~\ref{table:lsuf}`. -/
def rdivVal (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | _, 0 => x
  | 0, _ => y
  | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 2
  | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 3
  | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 4
  | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1
  | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 4 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => x

/-- Loop structure on `LeftSUFLoop6`. -/
instance instLoop : Loop LeftSUFLoop6 where
  one := ⟨0⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨ldivVal x.val y.val⟩
  rdiv x y := ⟨rdivVal x.val y.val⟩
  one_mul x := LeftSUFLoop6.ext ((by decide : ∀ u : Fin 6, mulVal 0 u = u) x.val)
  mul_one x := LeftSUFLoop6.ext ((by decide : ∀ u : Fin 6, mulVal u 0 = u) x.val)
  mul_ldiv_cancel x y :=
    LeftSUFLoop6.ext ((by decide : ∀ u v : Fin 6, mulVal u (ldivVal u v) = v) x.val y.val)
  ldiv_mul_cancel x y :=
    LeftSUFLoop6.ext ((by decide : ∀ u v : Fin 6, ldivVal u (mulVal u v) = v) x.val y.val)
  rdiv_mul_cancel x y :=
    LeftSUFLoop6.ext ((by decide : ∀ u v : Fin 6, mulVal (rdivVal u v) v = u) x.val y.val)
  mul_rdiv_cancel x y :=
    LeftSUFLoop6.ext ((by decide : ∀ u v : Fin 6, rdivVal (mulVal u v) v = u) x.val y.val)

instance instNontrivial : Nontrivial LeftSUFLoop6 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private theorem isLeftSUF_fin6 : ∀ u x y : Fin 6,
    mulVal (rdivVal x u) (mulVal (rdivVal y u) x) =
      mulVal (rdivVal (mulVal (rdivVal x u) y) u) x := by decide

/-- `LeftSUFLoop6` is left semi-universally flexible. -/
theorem isLeftSUF : IsLeftSUF LeftSUFLoop6 :=
  isLeftSUF_iff_eq.mpr fun u x y ↦ LeftSUFLoop6.ext (isLeftSUF_fin6 u.val x.val y.val)

/-- `LeftSUFLoop6` is not right semi-universally flexible:
`1 * (3 \ (2 * (3 \ 1))) ≠ (1 * (3 \ 2)) * (3 \ 1)`. -/
theorem not_isRightSUF : ¬ IsRightSUF LeftSUFLoop6 := by
  intro h
  have h1 := congrArg LeftSUFLoop6.val (isRightSUF_iff_eq.mp h ⟨3⟩ ⟨1⟩ ⟨2⟩)
  revert h1; decide

private theorem lip_fin6 : ∀ x y : Fin 6, mulVal (rdivVal 0 x) (mulVal x y) = y := by decide
private theorem lalt_fin6 : ∀ x y : Fin 6,
    mulVal x (mulVal x y) = mulVal (mulVal x x) y := by decide

/-- `LeftSUFLoop6` has the left inverse property (`LIP`). -/
theorem hasLeftInverseProperty : HasLeftInverseProperty LeftSUFLoop6 :=
  fun x y ↦ LeftSUFLoop6.ext (lip_fin6 x.val y.val)

/-- `LeftSUFLoop6` is left alternative (`LALT`). -/
theorem isLeftAlternative : IsLeftAlternative LeftSUFLoop6 :=
  fun x y ↦ LeftSUFLoop6.ext (lalt_fin6 x.val y.val)

/-- In `LeftSUFLoop6`, for every `x`, the permutation `R(x) L(x)⁻¹` (written in left-acting
composition as `(Quasigroup.leftMulPerm x).symm.trans (Quasigroup.rightMulPerm x)`, i.e.
`y ↦ (x \ y) * x`) is a loop automorphism of `LeftSUFLoop6`. -/
def rightMulCompLeftMulInvAut (x : LeftSUFLoop6) : LeftSUFLoop6 ≃* LeftSUFLoop6 where
  toEquiv := (Quasigroup.leftMulPerm x).symm.trans (Quasigroup.rightMulPerm x)
  map_mul' a b := LeftSUFLoop6.ext <| (by
    decide : ∀ u p q : Fin 6, mulVal (ldivVal u (mulVal p q)) u =
      mulVal (mulVal (ldivVal u p) u) (mulVal (ldivVal u q) u)) x.val a.val b.val

private theorem leftNucleus_fin6 : ∀ a : Fin 6,
    (∀ x y : Fin 6, mulVal (mulVal a x) y = mulVal a (mulVal x y)) → a = 0 := by decide

private theorem midNucleus_fin6 : ∀ a : Fin 6,
    (∀ x y : Fin 6, mulVal (mulVal x a) y = mulVal x (mulVal a y)) → a = 0 := by decide

private theorem rightNucleus_fin6 : ∀ a : Fin 6,
    (∀ x y : Fin 6, mulVal (mulVal x y) a = mulVal x (mulVal y a)) → a = 0 := by decide

/-- `LeftSUFLoop6` has trivial left nucleus. -/
theorem leftNucleus_eq_singleton : leftNucleus LeftSUFLoop6 = {1} := by
  ext a
  simp only [mem_leftNucleus_iff, Set.mem_singleton_iff]
  constructor
  · intro ha
    exact LeftSUFLoop6.ext
      (leftNucleus_fin6 a.val fun x y ↦ congrArg LeftSUFLoop6.val (ha ⟨x⟩ ⟨y⟩))
  · rintro rfl x y; simp only [one_mul]

/-- `LeftSUFLoop6` has trivial middle nucleus. -/
theorem midNucleus_eq_singleton : midNucleus LeftSUFLoop6 = {1} := by
  ext a
  simp only [mem_midNucleus_iff, Set.mem_singleton_iff]
  constructor
  · intro ha
    exact LeftSUFLoop6.ext
      (midNucleus_fin6 a.val fun x y ↦ congrArg LeftSUFLoop6.val (ha ⟨x⟩ ⟨y⟩))
  · rintro rfl x y; simp only [mul_one, one_mul]

/-- `LeftSUFLoop6` has trivial right nucleus. -/
theorem rightNucleus_eq_singleton : rightNucleus LeftSUFLoop6 = {1} := by
  ext a
  simp only [mem_rightNucleus_iff, Set.mem_singleton_iff]
  constructor
  · intro ha
    exact LeftSUFLoop6.ext
      (rightNucleus_fin6 a.val fun x y ↦ congrArg LeftSUFLoop6.val (ha ⟨x⟩ ⟨y⟩))
  · rintro rfl x y; simp only [mul_one]

private theorem fin6_gen_of_ne : ∀ u v z : Fin 6, u ≠ 0 → v ≠ 0 → u ≠ v →
    z = 0 ∨ z = u ∨ z = v ∨ z = mulVal u v ∨ z = mulVal v u ∨
      z = mulVal u (mulVal v u) ∨ z = mulVal v (mulVal u v) ∨
      z = mulVal (mulVal u v) u ∨ z = mulVal (mulVal v u) v := by decide

/-- Every proper subloop of `LeftSUFLoop6` is either `{1}` or a 2-element subloop `{1, a}`. -/
theorem subloop_eq_of_isSubloop {S : Set LeftSUFLoop6} (hS : IsSubloop S) :
    S = {1} ∨ S = Set.univ ∨ ∃ a : LeftSUFLoop6, a ≠ 1 ∧ S = {1, a} := by
  by_cases h1 : ∀ a ∈ S, a = (1 : LeftSUFLoop6)
  · left; ext x; exact ⟨fun hx ↦ h1 x hx, fun hx ↦ hx ▸ hS.one_mem⟩
  push Not at h1
  obtain ⟨a, haS, ha1⟩ := h1
  by_cases h2 : ∀ b ∈ S, b = (1 : LeftSUFLoop6) ∨ b = a
  · right; right; refine ⟨a, ha1, ?_⟩
    ext x; constructor
    · intro hx; exact h2 x hx
    · rintro (rfl | rfl)
      · exact hS.one_mem
      · exact haS
  push Not at h2
  obtain ⟨b, hbS, hb1, hba⟩ := h2
  right; left
  have hcl : ∀ x : LeftSUFLoop6, x ∈ S := by
    have ha0 : a.val ≠ 0 := fun h0 ↦ ha1 (LeftSUFLoop6.ext h0)
    have hb0 : b.val ≠ 0 := fun h0 ↦ hb1 (LeftSUFLoop6.ext h0)
    have hab : a.val ≠ b.val := fun h0 ↦ hba (LeftSUFLoop6.ext h0.symm)
    have hmul : ∀ u v : Fin 6, (⟨u⟩ : LeftSUFLoop6) ∈ S → (⟨v⟩ : LeftSUFLoop6) ∈ S →
        (⟨mulVal u v⟩ : LeftSUFLoop6) ∈ S := fun u v hu hv ↦ hS.mul_mem hu hv
    intro x
    rcases fin6_gen_of_ne a.val b.val x.val ha0 hb0 hab with
      h | h | h | h | h | h | h | h | h
    all_goals have hx : x = ⟨_⟩ := LeftSUFLoop6.ext h
    · rw [hx]; exact hS.one_mem
    · rw [hx]; exact haS
    · rw [hx]; exact hbS
    · rw [hx]; exact hmul _ _ haS hbS
    · rw [hx]; exact hmul _ _ hbS haS
    · rw [hx]; exact hmul _ _ haS (hmul _ _ hbS haS)
    · rw [hx]; exact hmul _ _ hbS (hmul _ _ haS hbS)
    · rw [hx]; exact hmul _ _ (hmul _ _ haS hbS) haS
    · rw [hx]; exact hmul _ _ (hmul _ _ hbS haS) hbS
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hcl x⟩

private theorem fin6_normal_witness : ∀ a : Fin 6, a ≠ 0 →
    ∃ u v : Fin 6, ldivVal (mulVal u v) (mulVal u (mulVal v a)) ≠ 0 ∧
      ldivVal (mulVal u v) (mulVal u (mulVal v a)) ≠ a := by decide

/-- `LeftSUFLoop6` is simple: its only normal subloops are `{1}` and `Set.univ`. -/
theorem isSimple {N : Set LeftSUFLoop6} (hN : IsNormalSubloop N) :
    N = {1} ∨ N = Set.univ := by
  rcases subloop_eq_of_isSubloop hN.isSubloop with rfl | rfl | ⟨a, ha1, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    obtain ⟨u, v, hu0, hua⟩ := fin6_normal_witness a.val (fun h0 ↦ ha1 (LeftSUFLoop6.ext h0))
    have hmem : leftInnerPerm (⟨u⟩ : LeftSUFLoop6) ⟨v⟩ a ∈ ({1, a} : Set LeftSUFLoop6) :=
      hN.leftInnerPerm_mem ⟨u⟩ ⟨v⟩ (Or.inr rfl)
    rcases hmem with h | h
    · exact hu0 (congrArg LeftSUFLoop6.val h)
    · exact hua (congrArg LeftSUFLoop6.val h)

end LeftSUFLoop6

end Papers.arxiv_2312_06061
