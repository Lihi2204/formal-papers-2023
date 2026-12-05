module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.AxiomatisationWkRA2
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Finite Sugihara Chains, Weakening Representations, and Proper Quasivariety

Formalization of Section 6 (Part 1, `main.tex:682-720`) of Jipsen and Šemrl (`arXiv:2301.02213v1`),
covering the odd and even finite Sugihara chains $S_{2k+1}$ and $S_{2(k+1)}$, the canonical
surjective homomorphism $S_{2(k+1)} \twoheadrightarrow S_{2k+1}$, explicit representations of all
even Sugihara chains $S_{2(k+1)}$ by weakening relations on lexicographic $\mathbb{Q}^k$ (as well as
the non-existence of finite representations for $S_4$), the absence of `~`-fixed points in
nontrivial $\mathsf{wkRA}_2$ algebras, even cardinality of finite $\mathsf{wkRA}_2$ algebras,
non-representability of odd Sugihara chains $S_{2k+1}$ ($k \ge 1$), and the failure of closure under
homomorphic images (showing that $\mathsf{RwkRA}$ and $\mathsf{wkRA}$ are proper quasivarieties).

## Main declarations

- `sugiharaMul`: integer index multiplication on finite Sugihara chains.
- `SugiharaOdd`, `SugiharaEven`: the finite Sugihara chains $S_{2k+1}$ and $S_{2(k+1)}$ equipped
  with `CyclicInvolutiveUnitalDLatticeMagma` instances.
- `main_tex_685_formula_not_unital`: erratum witness showing that the literal formula
  $a_i ; a_j = a_{-\max(|i|, |j|)}$ in `main.tex:685` fails unitality on $S_2$.
- `sugiharaEvenToOdd`, `sugiharaEvenToOdd_surjective`: surjective homomorphism
  $S_{2(k+1)} \twoheadrightarrow S_{2k+1}$ identifying $a_1$ and $a_{-1}$.
- `LexRatVec`, `lexTruncRel`: lexicographic partial order on $\mathbb{Q}^k$ and its truncated
  strict lexicographic weakening relations $R_m$ ($0 \le m \le k$).
- `sugiharaTwo_isRepresentable`, `sugiharaFour_isRepresentable`,
  `sugiharaFour_no_finite_representation`, `sugiharaEven_isRepresentable`: representability of all
  even Sugihara chains $S_{2(k+1)}$ ($k \ge 0$) and impossibility of representing $S_4$ over any
  finite poset.
- `no_tilde_fixedPoint_of_satisfiesPhi2`, `no_tilde_fixedPoint_of_inWkRA2`,
  `even_card_of_inWkRA2`, `sugiharaOdd_not_inWkRA2`, `sugiharaOdd_not_isRepresentable`: absence
  of `~`-fixed points in nontrivial $\mathsf{wkRA}_2$ algebras, even cardinality of finite members,
  and non-representability of $S_{2k+1}$ ($k \ge 1$).
- `not_closed_under_surjective_hom_of_between_rep_and_phi2`,
  `not_isEquationalVariety_of_between_rep_and_phi2`: non-closure under homomorphic images and
  failure to form an equational variety.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 6
(`main.tex:682-720`):
- Finite Sugihara chains (`main.tex:682-685`): `sugiharaMul`, `SugiharaOdd`, `SugiharaEven`,
  `main_tex_685_formula_not_unital`.
- Surjective homomorphism $S_{2(k+1)} \to S_{2k+1}$ (`main.tex:687`): `sugiharaEvenToOdd`,
  `sugiharaEvenToOdd_surjective`.
- Representations of $S_{2(k+1)}$ and infinite base requirement for $S_4$ (`main.tex:689`):
  `sugiharaTwo_isRepresentable`, `sugiharaFour_isRepresentable`,
  `sugiharaFour_no_finite_representation`, `sugiharaEven_isRepresentable`.
- No `~`-fixed points in nontrivial $\mathsf{wkRA}_2$, even cardinality, non-representability of
  $S_{2k+1}$, and proper quasivariety (`main.tex:718-720`): `no_tilde_fixedPoint_of_inWkRA2`,
  `even_card_of_inWkRA2`, `sugiharaOdd_not_isRepresentable`,
  `not_closed_under_surjective_hom_of_between_rep_and_phi2`,
  `not_isEquationalVariety_of_between_rep_and_phi2`.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Integer Index Arithmetic for Sugihara Chains -/

section SugiharaIndexArithmetic

/-- Multiplication on integer indices of a finite Sugihara chain (`main.tex:684-685`): returns the
index of strictly larger absolute value `max i (-i)`,
  and `min i j` when absolute values coincide. -/
@[expose] def sugiharaMul (i j : ℤ) : ℤ :=
  if max j (-j) < max i (-i) then i else if max i (-i) < max j (-j) then j else min i j

/-- Definitional characterization of `sugiharaMul`. -/
theorem sugiharaMul_def (i j : ℤ) :
    sugiharaMul i j =
      if max j (-j) < max i (-i) then i else if max i (-i) < max j (-j) then j else min i j :=
  rfl

/-- Characterization of `sugiharaMul` in terms of `|i|` and `|j|`. -/
theorem sugiharaMul_eq_abs (i j : ℤ) :
    sugiharaMul i j = if |j| < |i| then i else if |i| < |j| then j else min i j := by
  simp only [sugiharaMul, abs_eq_max_neg]
  omega

/-- Bounds preservation for `sugiharaMul` on symmetric or asymmetric intervals `[lo, hi]`. -/
theorem sugiharaMul_bounds {lo hi i j : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi)
    (h3 : lo ≤ j) (h4 : j ≤ hi) :
    lo ≤ sugiharaMul i j ∧ sugiharaMul i j ≤ hi := by
  simp only [sugiharaMul]
  omega

/-- `sugiharaMul` preserves nonzeroness of integer indices. -/
theorem sugiharaMul_ne_zero {i j : ℤ} (_ : i ≠ 0) (_ : j ≠ 0) :
    sugiharaMul i j ≠ 0 := by
  simp only [sugiharaMul]
  omega

private theorem sugiharaMul_comm (i j : ℤ) : sugiharaMul i j = sugiharaMul j i := by
  simp only [sugiharaMul]
  omega

private theorem sugiharaMul_bot_left {lo i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ -lo) :
    sugiharaMul lo i = lo := by
  simp only [sugiharaMul]
  omega

private theorem sugiharaMul_bot_right {lo i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ -lo) :
    sugiharaMul i lo = lo := by
  rw [sugiharaMul_comm, sugiharaMul_bot_left h1 h2]

private theorem sugiharaMul_zero_left (i : ℤ) : sugiharaMul 0 i = i := by
  simp only [sugiharaMul]
  omega

private theorem sugiharaMul_zero_right (i : ℤ) : sugiharaMul i 0 = i := by
  rw [sugiharaMul_comm, sugiharaMul_zero_left]

private theorem sugiharaMul_one_left {i : ℤ} (_ : i ≠ 0) : sugiharaMul 1 i = i := by
  simp only [sugiharaMul]
  omega

private theorem sugiharaMul_one_right {i : ℤ} (hi : i ≠ 0) : sugiharaMul i 1 = i := by
  rw [sugiharaMul_comm, sugiharaMul_one_left hi]

private theorem sugiharaMul_max_left (i j l : ℤ) :
    sugiharaMul (max i j) l = max (sugiharaMul i l) (sugiharaMul j l) := by
  simp only [sugiharaMul]
  omega

private theorem sugiharaMul_max_right (i j l : ℤ) :
    sugiharaMul i (max j l) = max (sugiharaMul i j) (sugiharaMul i l) := by
  rw [sugiharaMul_comm, sugiharaMul_max_left, sugiharaMul_comm j i, sugiharaMul_comm l i]

private theorem sugiharaMul_sup_mul_sup (i j l m : ℤ) :
    sugiharaMul (max i j) (max l m) =
      max (max (max (sugiharaMul i l) (sugiharaMul i m)) (sugiharaMul j l))
        (sugiharaMul j m) := by
  simp only [sugiharaMul_max_left, sugiharaMul_max_right, max_assoc, max_left_comm]

end SugiharaIndexArithmetic

/-! ### Finite Sugihara Chains $S_{2k+1}$ and $S_{2(k+1)}$ -/

section SugiharaChains

/-- The odd finite Sugihara chain $S_{2k+1} = \{a_{-k}, \dots, a_0, \dots, a_k\}$
(`main.tex:683-685`). -/
@[ext]
structure SugiharaOdd (k : ℕ) : Type where
  /-- Integer index $i \in [-k, k]$. -/
  val : ℤ
  /-- Lower bound $-k \le i$. -/
  lower : -(k : ℤ) ≤ val
  /-- Upper bound $i \le k$. -/
  upper : val ≤ (k : ℤ)
  deriving DecidableEq

namespace SugiharaOdd

instance (k : ℕ) : LinearOrder (SugiharaOdd k) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := SugiharaOdd.ext (le_antisymm h1 h2)
  le_total a b := le_total a.val b.val
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.val < b.val))

@[simp]
theorem val_le_val_iff {k : ℕ} (a b : SugiharaOdd k) : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

@[simp]
theorem val_lt_val_iff {k : ℕ} (a b : SugiharaOdd k) : a.val < b.val ↔ a < b := Iff.rfl

@[simp]
theorem val_inf {k : ℕ} (a b : SugiharaOdd k) : (a ⊓ b).val = min a.val b.val := by
  change (if a.val ≤ b.val then a else b).val = min a.val b.val
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

@[simp]
theorem val_sup {k : ℕ} (a b : SugiharaOdd k) : (a ⊔ b).val = max a.val b.val := by
  change (if a.val ≤ b.val then b else a).val = max a.val b.val
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

instance (k : ℕ) : BoundedOrder (SugiharaOdd k) where
  bot := ⟨-(k : ℤ), le_rfl, by omega⟩
  top := ⟨(k : ℤ), by omega, le_rfl⟩
  bot_le a := a.lower
  le_top a := a.upper

@[simp]
theorem val_bot (k : ℕ) : (⊥ : SugiharaOdd k).val = -(k : ℤ) := rfl

@[simp]
theorem val_top (k : ℕ) : (⊤ : SugiharaOdd k).val = (k : ℤ) := rfl

instance (k : ℕ) : Mul (SugiharaOdd k) where
  mul a b := ⟨sugiharaMul a.val b.val,
    (sugiharaMul_bounds a.lower a.upper b.lower b.upper).1,
    (sugiharaMul_bounds a.lower a.upper b.lower b.upper).2⟩

@[simp]
theorem val_mul {k : ℕ} (a b : SugiharaOdd k) : (a * b).val = sugiharaMul a.val b.val := rfl

instance (k : ℕ) : One (SugiharaOdd k) where
  one := ⟨0, by omega, by omega⟩

@[simp]
theorem val_one (k : ℕ) : (1 : SugiharaOdd k).val = 0 := rfl

instance (k : ℕ) : HasTilde (SugiharaOdd k) where
  tilde a :=
    ⟨-a.val,
      by
        have := a.upper
        omega,
      by
        have := a.lower
        omega⟩

@[simp]
theorem val_tilde {k : ℕ} (a : SugiharaOdd k) : (~a).val = -a.val := rfl

instance (k : ℕ) : CyclicInvolutiveUnitalDLatticeMagma (SugiharaOdd k) where
  sup_mul_sup a b c d := by
    ext
    simp only [val_mul, val_sup]
    exact sugiharaMul_sup_mul_sup a.val b.val c.val d.val
  mul_bot a := by
    ext
    simp only [val_mul, val_bot]
    have := a.upper
    exact sugiharaMul_bot_right a.lower (by omega)
  bot_mul a := by
    ext
    simp only [val_mul, val_bot]
    have := a.upper
    exact sugiharaMul_bot_left a.lower (by omega)
  mul_one a := by
    ext
    simp only [val_mul, val_one]
    exact sugiharaMul_zero_right a.val
  one_mul a := by
    ext
    simp only [val_mul, val_one]
    exact sugiharaMul_zero_left a.val
  tilde_tilde a := by
    ext
    simp only [val_tilde, neg_neg]
  tilde_inf a b := by
    ext
    simp only [val_tilde, val_inf, val_sup]
    omega

/-- For $k \ge 1$, the odd Sugihara chain $S_{2k+1}$ has at least $3$ elements and is nontrivial. -/
theorem nontrivial_of_one_le {k : ℕ} (hk : 1 ≤ k) : Nontrivial (SugiharaOdd k) where
  exists_pair_ne := ⟨1, ⊤, fun h ↦ by
    have hv := congrArg SugiharaOdd.val h
    simp only [val_one, val_top] at hv
    omega⟩

end SugiharaOdd

/-- The even finite Sugihara chain $S_{2(k+1)} = \{a_{-(k+1)}, \dots, a_{-1}, a_1, \dots, a_{k+1}\}$
(`main.tex:683-685`), indexed by $k \in \mathbb{N}$ so that $S_{2(k+1)}$ has $2(k+1)$ elements
(`SugiharaEven 0` is $S_2$, `SugiharaEven 1` is $S_4$, `SugiharaEven 2` is $S_6$, etc.). -/
@[ext]
structure SugiharaEven (k : ℕ) : Type where
  /-- Nonzero integer index $i \in [-(k+1), k+1] \setminus \{0\}$. -/
  val : ℤ
  /-- Lower bound $-(k + 1) \le i$. -/
  lower : -((k + 1 : ℕ) : ℤ) ≤ val
  /-- Upper bound $i \le k + 1$. -/
  upper : val ≤ ((k + 1 : ℕ) : ℤ)
  /-- Exclusion of the middle element $a_0$. -/
  ne_zero : val ≠ 0
  deriving DecidableEq

namespace SugiharaEven

instance (k : ℕ) : LinearOrder (SugiharaEven k) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := SugiharaEven.ext (le_antisymm h1 h2)
  le_total a b := le_total a.val b.val
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.val < b.val))

@[simp]
theorem val_le_val_iff {k : ℕ} (a b : SugiharaEven k) : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

@[simp]
theorem val_lt_val_iff {k : ℕ} (a b : SugiharaEven k) : a.val < b.val ↔ a < b := Iff.rfl

@[simp]
theorem val_inf {k : ℕ} (a b : SugiharaEven k) : (a ⊓ b).val = min a.val b.val := by
  change (if a.val ≤ b.val then a else b).val = min a.val b.val
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

@[simp]
theorem val_sup {k : ℕ} (a b : SugiharaEven k) : (a ⊔ b).val = max a.val b.val := by
  change (if a.val ≤ b.val then b else a).val = max a.val b.val
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

instance (k : ℕ) : BoundedOrder (SugiharaEven k) where
  bot := ⟨-((k + 1 : ℕ) : ℤ), le_rfl, by omega, by omega⟩
  top := ⟨((k + 1 : ℕ) : ℤ), by omega, le_rfl, by omega⟩
  bot_le a := a.lower
  le_top a := a.upper

@[simp]
theorem val_bot (k : ℕ) : (⊥ : SugiharaEven k).val = -((k + 1 : ℕ) : ℤ) := rfl

@[simp]
theorem val_top (k : ℕ) : (⊤ : SugiharaEven k).val = ((k + 1 : ℕ) : ℤ) := rfl

instance (k : ℕ) : Mul (SugiharaEven k) where
  mul a b := ⟨sugiharaMul a.val b.val,
    (sugiharaMul_bounds a.lower a.upper b.lower b.upper).1,
    (sugiharaMul_bounds a.lower a.upper b.lower b.upper).2,
    sugiharaMul_ne_zero a.ne_zero b.ne_zero⟩

@[simp]
theorem val_mul {k : ℕ} (a b : SugiharaEven k) : (a * b).val = sugiharaMul a.val b.val := rfl

instance (k : ℕ) : One (SugiharaEven k) where
  one := ⟨1, by omega, by omega, by omega⟩

@[simp]
theorem val_one (k : ℕ) : (1 : SugiharaEven k).val = 1 := rfl

instance (k : ℕ) : HasTilde (SugiharaEven k) where
  tilde a :=
    ⟨-a.val,
      by
        have := a.upper
        omega,
      by
        have := a.lower
        omega,
      neg_ne_zero.mpr a.ne_zero⟩

@[simp]
theorem val_tilde {k : ℕ} (a : SugiharaEven k) : (~a).val = -a.val := rfl

instance (k : ℕ) : CyclicInvolutiveUnitalDLatticeMagma (SugiharaEven k) where
  sup_mul_sup a b c d := by
    ext
    simp only [val_mul, val_sup]
    exact sugiharaMul_sup_mul_sup a.val b.val c.val d.val
  mul_bot a := by
    ext
    simp only [val_mul, val_bot]
    have := a.upper
    exact sugiharaMul_bot_right a.lower (by omega)
  bot_mul a := by
    ext
    simp only [val_mul, val_bot]
    have := a.upper
    exact sugiharaMul_bot_left a.lower (by omega)
  mul_one a := by
    ext
    simp only [val_mul, val_one]
    exact sugiharaMul_one_right a.ne_zero
  one_mul a := by
    ext
    simp only [val_mul, val_one]
    exact sugiharaMul_one_left a.ne_zero
  tilde_tilde a := by
    ext
    simp only [val_tilde, neg_neg]
  tilde_inf a b := by
    ext
    simp only [val_tilde, val_inf, val_sup]
    omega

instance (k : ℕ) : Nontrivial (SugiharaEven k) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    have hv := congrArg SugiharaEven.val h
    simp only [val_bot, val_top] at hv
    omega⟩

end SugiharaEven

/-- Erratum witness for `main.tex:685`: the literal formula $a_i ; a_j = a_{-\max(|i|, |j|)}$
printed in `main.tex:685` violates unitality on $S_2 = \{a_{-1}, a_1\}$ (`SugiharaEven 0`), since
$1 = a_1$ satisfies $-\max(|1|, |1|) = -1 \ne 1$. -/
theorem main_tex_685_formula_not_unital :
    let litMul : SugiharaEven 0 → SugiharaEven 0 → SugiharaEven 0 := fun a b ↦
      ⟨-max |a.val| |b.val|,
        by
          have := a.lower
          have := a.upper
          have := b.lower
          have := b.upper
          simp only [abs_eq_max_neg]
          omega,
        by
          simp only [abs_eq_max_neg]
          omega,
        by
          have := a.ne_zero
          have := b.ne_zero
          simp only [abs_eq_max_neg]
          omega⟩
    litMul 1 1 ≠ 1 := by
  intro litMul h
  have hv := congrArg SugiharaEven.val h
  simp only [litMul, SugiharaEven.val_one, abs_eq_max_neg] at hv
  omega

end SugiharaChains

/-! ### Surjective Homomorphism $S_{2(k+1)} \to S_{2k+1}$ (`main.tex:687`) -/

section EvenToOdd

/-- Index collapse map sending positive indices $i \mapsto i - 1$ and negative indices
$i \mapsto i + 1$. -/
@[expose] def evenToOddIdx (i : ℤ) : ℤ :=
  if 0 < i then i - 1 else i + 1

private theorem evenToOddIdx_mul {i j : ℤ} (_ : i ≠ 0) (_ : j ≠ 0) :
    evenToOddIdx (sugiharaMul i j) = sugiharaMul (evenToOddIdx i) (evenToOddIdx j) := by
  simp only [sugiharaMul, evenToOddIdx]
  omega

/-- Canonical surjective homomorphism $S_{2(k+1)} \to S_{2k+1}$ (`main.tex:687`), collapsing $a_1$
and $a_{-1}$ to $a_0$ and shifting all outer indices by one toward $0$. -/
@[expose] def sugiharaEvenToOdd (k : ℕ) : Hom (SugiharaEven k) (SugiharaOdd k) where
  toFun (a : SugiharaEven k) :=
    ⟨evenToOddIdx a.val,
      by
        simp only [evenToOddIdx]
        have := a.lower
        have := a.ne_zero
        omega,
      by
        simp only [evenToOddIdx]
        have := a.upper
        have := a.ne_zero
        omega⟩
  map_inf' a b := by
    ext
    simp only [SugiharaOdd.val_inf, SugiharaEven.val_inf, evenToOddIdx]
    have ha := a.ne_zero
    have hb := b.ne_zero
    omega
  map_sup' a b := by
    ext
    simp only [SugiharaOdd.val_sup, SugiharaEven.val_sup, evenToOddIdx]
    have ha := a.ne_zero
    have hb := b.ne_zero
    omega
  map_bot' := by
    ext
    simp only [SugiharaOdd.val_bot, SugiharaEven.val_bot, evenToOddIdx]
    omega
  map_top' := by
    ext
    simp only [SugiharaOdd.val_top, SugiharaEven.val_top, evenToOddIdx]
    omega
  map_mul' a b := by
    ext
    exact evenToOddIdx_mul a.ne_zero b.ne_zero
  map_one' := by
    ext
    simp only [SugiharaOdd.val_one, SugiharaEven.val_one, evenToOddIdx]
    omega
  map_tilde' a := by
    ext
    simp only [SugiharaOdd.val_tilde, SugiharaEven.val_tilde, evenToOddIdx]
    have ha := a.ne_zero
    omega

/-- Evaluation of `sugiharaEvenToOdd` on the underlying integer index. -/
@[simp]
theorem sugiharaEvenToOdd_val (k : ℕ) (a : SugiharaEven k) :
    (sugiharaEvenToOdd k a).val = if 0 < a.val then a.val - 1 else a.val + 1 := rfl

/-- `sugiharaEvenToOdd k` identifies $a_1$ and $a_{-1}$ (`main.tex:687`). -/
theorem sugiharaEvenToOdd_identifies_one_neg_one (k : ℕ) :
    sugiharaEvenToOdd k 1 = sugiharaEvenToOdd k (~1) := by
  ext
  simp

/-- `sugiharaEvenToOdd k` is surjective for every $k \in \mathbb{N}$ (`main.tex:687`). -/
theorem sugiharaEvenToOdd_surjective (k : ℕ) :
    Function.Surjective (sugiharaEvenToOdd k) := by
  intro y
  have hy_lo := y.lower
  have hy_hi := y.upper
  by_cases hy : 0 ≤ y.val
  · refine ⟨⟨y.val + 1, by omega, by omega, by omega⟩, ?_⟩
    ext
    simp only [sugiharaEvenToOdd_val]
    omega
  · refine ⟨⟨y.val - 1, by omega, by omega, by omega⟩, ?_⟩
    ext
    simp only [sugiharaEvenToOdd_val]
    omega

end EvenToOdd

/-! ### Lexicographic Representations of Even Sugihara Chains (`main.tex:689`) -/

section EvenRepresentations

/-- Rational $k$-tuples equipped with the lexicographic partial order, serving as the base poset
for representing $S_{2(k+1)}$ (`main.tex:689`). -/
@[ext]
structure LexRatVec (k : ℕ) : Type where
  /-- Coordinate tuple in $\mathbb{Q}^k$. -/
  coord : Fin k → ℚ

namespace LexRatVec

/-- Strict lexicographic comparison on `LexRatVec k`. -/
@[expose] def lexLt {k : ℕ} (x y : LexRatVec k) : Prop :=
  ∃ i : Fin k, (∀ l : Fin k, l < i → x.coord l = y.coord l) ∧ x.coord i < y.coord i

private theorem lexLt_irrefl {k : ℕ} (x : LexRatVec k) : ¬ lexLt x x := by
  rintro ⟨i, _, hlt⟩
  exact lt_irrefl _ hlt

private theorem lexLt_trans {k : ℕ} {x y z : LexRatVec k}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  obtain ⟨i, hiEq, hiLt⟩ := hxy
  obtain ⟨j, hjEq, hjLt⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun l hl ↦ (hiEq l hl).trans (hjEq l (hl.trans hij)), ?_⟩
    rw [← hjEq i hij]
    exact hiLt
  · refine ⟨i, fun l hl ↦ (hiEq l hl).trans (hjEq l hl), hiLt.trans hjLt⟩
  · refine ⟨j, fun l hl ↦ (hiEq l (hl.trans hji)).trans (hjEq l hl), ?_⟩
    rw [hiEq j hji]
    exact hjLt

instance (k : ℕ) : PartialOrder (LexRatVec k) where
  le x y := x = y ∨ lexLt x y
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy'
    · exact hyz
    · rcases hyz with rfl | hyz'
      · exact Or.inr hxy'
      · exact Or.inr (lexLt_trans hxy' hyz')
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy'
    · rfl
    · rcases hyx with rfl | hyx'
      · rfl
      · exact False.elim (lexLt_irrefl x (lexLt_trans hxy' hyx'))

private theorem coord_eq_and_le_of_le {k : ℕ} {x y : LexRatVec k} (hxy : x ≤ y) (i : Fin k) :
    (∀ l : Fin k, l < i → x.coord l = y.coord l) → x.coord i ≤ y.coord i := by
  intro hpre
  rcases hxy with rfl | ⟨j, hjEq, hjLt⟩
  · exact le_rfl
  · rcases lt_trichotomy j i with hji | rfl | hij
    · exact absurd (hpre j hji) (ne_of_lt hjLt)
    · exact le_of_lt hjLt
    · exact le_of_eq (hjEq i hij)

private theorem prefix_eq_or_first_diff {k : ℕ} (x y : LexRatVec k) (i : Fin k) :
    (∀ l : Fin k, l < i → x.coord l = y.coord l) ∨
      ∃ r : Fin k, r < i ∧ (∀ l : Fin k, l < r → x.coord l = y.coord l) ∧
        x.coord r ≠ y.coord r := by
  classical
  by_cases hpre : ∀ l : Fin k, l < i → x.coord l = y.coord l
  · exact Or.inl hpre
  · have hex : ∃ n : ℕ, ∃ (hn : n < k), n < i.1 ∧ x.coord ⟨n, hn⟩ ≠ y.coord ⟨n, hn⟩ := by
      push Not at hpre
      obtain ⟨l, hli, hnl⟩ := hpre
      exact ⟨l.1, l.2, hli, hnl⟩
    let n := Nat.find hex
    obtain ⟨hnk, hni, hne⟩ := Nat.find_spec hex
    refine Or.inr ⟨⟨n, hnk⟩, hni, fun l hl ↦ ?_, hne⟩
    by_contra hnl
    exact Nat.find_min hex hl ⟨l.2, lt_trans hl hni, hnl⟩

private theorem not_lexLt_iff_le {k : ℕ} (x y : LexRatVec k) : ¬ lexLt y x ↔ x ≤ y := by
  classical
  constructor
  · intro hnot
    by_cases heq : x = y
    · exact Or.inl heq
    · have hne : ∃ n : ℕ, ∃ (hn : n < k), x.coord ⟨n, hn⟩ ≠ y.coord ⟨n, hn⟩ := by
        by_contra hall
        push Not at hall
        exact heq (LexRatVec.ext (funext fun r ↦ hall r.1 r.2))
      let i := Nat.find hne
      obtain ⟨hik, hne_i⟩ := Nat.find_spec hne
      let idx : Fin k := ⟨i, hik⟩
      have hpre : ∀ l : Fin k, l < idx → x.coord l = y.coord l := by
        intro l hl
        by_contra hnl
        exact Nat.find_min hne hl ⟨l.2, hnl⟩
      rcases lt_trichotomy (x.coord idx) (y.coord idx) with hlt | heq_i | hgt
      · exact Or.inr ⟨idx, hpre, hlt⟩
      · exact absurd heq_i hne_i
      · exact absurd ⟨idx, fun l hl ↦ (hpre l hl).symm, hgt⟩ hnot
  · rintro (rfl | hxy) hyx
    · exact lexLt_irrefl x hyx
    · exact lexLt_irrefl x (lexLt_trans hxy hyx)

private theorem isWeakening_lexTrunc {k m : ℕ} :
    IsWeakeningRelation {p : LexRatVec k × LexRatVec k | ∃ i : Fin k, i.1 < m ∧
      (∀ l : Fin k, l < i → p.1.coord l = p.2.coord l) ∧ p.1.coord i < p.2.coord i} := by
  rw [isWeakeningRelation_def]
  rintro x' x y y' hx'x ⟨i, him, hiEq, hiLt⟩ hyy'
  rcases prefix_eq_or_first_diff x' x i with hpre_x | ⟨r, hri, hr_pre, hr_ne⟩
  · rcases prefix_eq_or_first_diff y y' i with hpre_y | ⟨r, hri, hr_pre, hr_ne⟩
    · refine ⟨i, him, fun l hl ↦ (hpre_x l hl).trans ((hiEq l hl).trans (hpre_y l hl)), ?_⟩
      exact lt_of_le_of_lt (coord_eq_and_le_of_le hx'x i hpre_x)
        (lt_of_lt_of_le hiLt (coord_eq_and_le_of_le hyy' i hpre_y))
    · have hyr_lt : y.coord r < y'.coord r :=
        lt_of_le_of_ne (coord_eq_and_le_of_le hyy' r hr_pre) hr_ne
      have hx'r_le : x'.coord r ≤ x.coord r :=
        coord_eq_and_le_of_le hx'x r fun l hlr ↦ hpre_x l (lt_trans hlr hri)
      refine ⟨r, lt_trans hri him, ?_, ?_⟩
      · intro l hlr
        exact (hpre_x l (lt_trans hlr hri)).trans ((hiEq l (lt_trans hlr hri)).trans (hr_pre l hlr))
      · rw [hiEq r hri] at hx'r_le
        exact lt_of_le_of_lt hx'r_le hyr_lt
  · have hx'r_lt : x'.coord r < x.coord r :=
      lt_of_le_of_ne (coord_eq_and_le_of_le hx'x r hr_pre) hr_ne
    rcases prefix_eq_or_first_diff y y' r with hy_eq | ⟨r', hr'r, hr'_pre, hr'_ne⟩
    · have hyr_le : y.coord r ≤ y'.coord r := coord_eq_and_le_of_le hyy' r hy_eq
      refine ⟨r, lt_trans hri him, ?_, ?_⟩
      · intro l hlr
        exact (hr_pre l hlr).trans ((hiEq l (lt_trans hlr hri)).trans (hy_eq l hlr))
      · rw [hiEq r hri] at hx'r_lt
        exact lt_of_lt_of_le hx'r_lt hyr_le
    · have hyr'_lt : y.coord r' < y'.coord r' :=
        lt_of_le_of_ne (coord_eq_and_le_of_le hyy' r' hr'_pre) hr'_ne
      refine ⟨r', lt_trans (lt_trans hr'r hri) him, ?_, ?_⟩
      · intro l hlr'
        exact (hr_pre l (lt_trans hlr' hr'r)).trans
          ((hiEq l (lt_trans (lt_trans hlr' hr'r) hri)).trans (hr'_pre l hlr'))
      · rw [hr_pre r' hr'r, hiEq r' (lt_trans hr'r hri)]
        exact hyr'_lt

/-- Truncated strict lexicographic weakening relation $R_m$ on `LexRatVec k`: $(x, y) \in R_m$ iff
$x$ and $y$ first differ at some coordinate $i < m$ with $x_i < y_i$. -/
def lexTruncRel (k m : ℕ) : WeakeningRel (LexRatVec k) where
  carrier := {p | ∃ i : Fin k, i.1 < m ∧
    (∀ l : Fin k, l < i → p.1.coord l = p.2.coord l) ∧ p.1.coord i < p.2.coord i}
  isWeakening := isWeakening_lexTrunc

@[simp]
theorem mem_lexTruncRel {k m : ℕ} {p : LexRatVec k × LexRatVec k} :
    p ∈ lexTruncRel k m ↔
      ∃ i : Fin k, i.1 < m ∧ (∀ l : Fin k, l < i → p.1.coord l = p.2.coord l) ∧
        p.1.coord i < p.2.coord i := Iff.rfl

private theorem lexTruncRel_zero (k : ℕ) : lexTruncRel k 0 = ⊥ := by
  apply SetLike.ext
  rintro ⟨x, y⟩
  simp only [mem_lexTruncRel, WeakeningRel.mem_bot]
  exact ⟨fun ⟨i, hi, _, _⟩ ↦ Nat.not_lt_zero i.1 hi, False.elim⟩

private theorem tilde_lexTruncRel_self (k : ℕ) : ~(lexTruncRel k k) = 1 := by
  apply SetLike.ext
  rintro ⟨x, y⟩
  rw [WeakeningRel.mem_tilde, WeakeningRel.mem_one, mem_lexTruncRel]
  have hiff : (∃ i : Fin k, i.1 < k ∧ (∀ l : Fin k, l < i → y.coord l = x.coord l) ∧
      y.coord i < x.coord i) ↔ lexLt y x :=
    ⟨fun ⟨i, _, h1, h2⟩ ↦ ⟨i, h1, h2⟩, fun ⟨i, h1, h2⟩ ↦ ⟨i, i.2, h1, h2⟩⟩
  rw [hiff, not_lexLt_iff_le]

private theorem lexTruncRel_mono {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    lexTruncRel k m₁ ≤ lexTruncRel k m₂ := by
  rintro ⟨x, y⟩ ⟨i, him, h1, h2⟩
  exact ⟨i, lt_of_lt_of_le him hm, h1, h2⟩

private theorem lexTruncRel_le_tilde {k m₁ m₂ : ℕ} :
    lexTruncRel k m₁ ≤ ~(lexTruncRel k m₂) := by
  rintro ⟨x, y⟩ ⟨i, _, h1, h2⟩
  change (x, y) ∈ ~(lexTruncRel k m₂)
  rw [WeakeningRel.mem_tilde, mem_lexTruncRel]
  rintro ⟨j, _, h3, h4⟩
  exact lexLt_irrefl x (lexLt_trans ⟨i, h1, h2⟩ ⟨j, h3, h4⟩)

private theorem one_le_tilde_lexTruncRel {k m : ℕ} (hm : m ≤ k) :
    (1 : WeakeningRel (LexRatVec k)) ≤ ~(lexTruncRel k m) := by
  rw [← tilde_lexTruncRel_self k]
  exact tilde_le_tilde_iff.mpr (lexTruncRel_mono hm)

private theorem lexTruncRel_strict_step {k m : ℕ} (hm : m < k) :
    lexTruncRel k m ≠ lexTruncRel k (m + 1) := by
  intro heq
  let x₀ : LexRatVec k := ⟨fun _ ↦ 0⟩
  let y₀ : LexRatVec k := ⟨fun j ↦ if j.1 = m then 1 else 0⟩
  have hmem : (x₀, y₀) ∈ lexTruncRel k (m + 1) := by
    refine ⟨⟨m, hm⟩, Nat.lt_succ_self m, ?_, ?_⟩
    · intro l hl
      have hne : l.1 ≠ m := Nat.ne_of_lt hl
      simp [x₀, y₀, hne]
    · simp [x₀, y₀]
  rw [← heq] at hmem
  obtain ⟨i, him, _, hlt⟩ := hmem
  have hne : i.1 ≠ m := Nat.ne_of_lt him
  simp only [x₀, y₀, hne, ↓reduceIte] at hlt
  exact lt_irrefl _ hlt

private theorem lexTruncRel_ne_tilde {k m₁ m₂ : ℕ} :
    lexTruncRel k m₁ ≠ ~(lexTruncRel k m₂) := by
  intro heq
  let x₀ : LexRatVec k := ⟨fun _ ↦ 0⟩
  have hmem : (x₀, x₀) ∈ ~(lexTruncRel k m₂) := by
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel]
    rintro ⟨i, _, _, hlt⟩
    exact lt_irrefl _ hlt
  rw [← heq] at hmem
  obtain ⟨i, _, _, hlt⟩ := hmem
  exact lt_irrefl _ hlt

private theorem lexTruncRel_mul_lexTruncRel {k m₁ m₂ : ℕ} :
    lexTruncRel k m₁ * lexTruncRel k m₂ = lexTruncRel k (min m₁ m₂) := by
  apply SetLike.ext
  rintro ⟨x, z⟩
  rw [WeakeningRel.mem_mul, mem_lexTruncRel]
  constructor
  · rintro ⟨y, ⟨i, him₁, hiEq, hiLt⟩, ⟨j, hjm₂, hjEq, hjLt⟩⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨i, lt_min him₁ (lt_trans hij hjm₂),
        fun l hl ↦ (hiEq l hl).trans (hjEq l (lt_trans hl hij)), ?_⟩
      rw [← hjEq i hij]
      exact hiLt
    · refine ⟨i, lt_min him₁ hjm₂,
        fun l hl ↦ (hiEq l hl).trans (hjEq l hl), lt_trans hiLt hjLt⟩
    · refine ⟨j, lt_min (lt_trans hji him₁) hjm₂,
        fun l hl ↦ (hiEq l (lt_trans hl hji)).trans (hjEq l hl), ?_⟩
      rw [hiEq j hji]
      exact hjLt
  · rintro ⟨i, himin, hiEq, hiLt⟩
    let y : LexRatVec k := ⟨fun l ↦
      if l < i then x.coord l else if l = i then (x.coord i + z.coord i) / 2 else z.coord l⟩
    refine ⟨y, ⟨i, (lt_min_iff.mp himin).1, ?_, ?_⟩, ⟨i, (lt_min_iff.mp himin).2, ?_, ?_⟩⟩
    · intro l hl
      simp [y, hl]
    · simp only [y, lt_irrefl, ↓reduceIte]
      linarith
    · intro l hl
      simp only [y, hl, ↓reduceIte]
      exact hiEq l hl
    · simp only [y, lt_irrefl, ↓reduceIte]
      linarith

private theorem lexTruncRel_mul_tilde_of_le {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ k) :
    lexTruncRel k m₁ * ~(lexTruncRel k m₂) = lexTruncRel k m₁ := by
  apply le_antisymm
  · rintro ⟨x, z⟩ hmem
    change (x, z) ∈ lexTruncRel k m₁ * ~(lexTruncRel k m₂) at hmem
    rw [WeakeningRel.mem_mul] at hmem
    obtain ⟨y, ⟨i, him₁, hiEq, hiLt⟩, hyz⟩ := hmem
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hyz
    rcases prefix_eq_or_first_diff y z i with hpre | ⟨r, hri, hr_pre, hr_ne⟩
    · have hyz_i : y.coord i ≤ z.coord i := by
        by_contra hgt
        push Not at hgt
        exact hyz ⟨i, lt_of_lt_of_le him₁ hm, fun l hl ↦ (hpre l hl).symm, hgt⟩
      exact ⟨i, him₁, fun l hl ↦ (hiEq l hl).trans (hpre l hl), lt_of_lt_of_le hiLt hyz_i⟩
    · have hyz_r : y.coord r < z.coord r := by
        rcases lt_trichotomy (y.coord r) (z.coord r) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hr_ne
        · exact absurd ⟨r, lt_of_lt_of_le (lt_trans hri him₁) hm,
            fun l hl ↦ (hr_pre l hl).symm, hgt⟩ hyz
      refine ⟨r, lt_trans hri him₁, fun l hl ↦ (hiEq l (lt_trans hl hri)).trans (hr_pre l hl), ?_⟩
      rw [hiEq r hri]
      exact hyz_r
  · calc
      lexTruncRel k m₁ = lexTruncRel k m₁ * 1 :=
        (CyclicInvolutiveUnitalDLatticeMagma.mul_one _).symm
      _ ≤ lexTruncRel k m₁ * ~(lexTruncRel k m₂) :=
        mul_le_mul_left _ (one_le_tilde_lexTruncRel hm₂)

private theorem lexTruncRel_mul_tilde_of_gt {k m₁ m₂ : ℕ} (hm : m₂ < m₁) (hm₁ : m₁ ≤ k) :
    lexTruncRel k m₁ * ~(lexTruncRel k m₂) = ~(lexTruncRel k m₂) := by
  apply le_antisymm
  · rintro ⟨x, z⟩ hmem
    change (x, z) ∈ lexTruncRel k m₁ * ~(lexTruncRel k m₂) at hmem
    rw [WeakeningRel.mem_mul] at hmem
    obtain ⟨y, ⟨i, _, hiEq, hiLt⟩, hyz⟩ := hmem
    change (x, z) ∈ ~(lexTruncRel k m₂)
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hyz ⊢
    rintro ⟨j, hjm₂, hjEq, hjLt⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · refine hyz ⟨j, hjm₂, fun l hl ↦ (hjEq l hl).trans (hiEq l (lt_trans hl hji)), ?_⟩
      rw [← hiEq j hji]
      exact hjLt
    · exact hyz ⟨j, hjm₂, fun l hl ↦ (hjEq l hl).trans (hiEq l hl), lt_trans hjLt hiLt⟩
    · refine hyz ⟨i, lt_trans hij hjm₂,
        fun l hl ↦ (hjEq l (lt_trans hl hij)).trans (hiEq l hl), ?_⟩
      rw [hjEq i hij]
      exact hiLt
  · rintro ⟨x, z⟩ hxz
    change (x, z) ∈ ~(lexTruncRel k m₂) at hxz
    change (x, z) ∈ lexTruncRel k m₁ * ~(lexTruncRel k m₂)
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hxz
    rw [WeakeningRel.mem_mul]
    let j₀ : Fin k := ⟨m₂, lt_of_lt_of_le hm hm₁⟩
    let y : LexRatVec k := ⟨fun l ↦
      if l < j₀ then x.coord l else if l = j₀ then max (x.coord j₀) (z.coord j₀) + 1 else 0⟩
    refine ⟨y, ⟨j₀, hm, ?_, ?_⟩, ?_⟩
    · intro l hl
      simp [y, hl]
    · simp only [y, lt_irrefl, ↓reduceIte]
      have hmax := le_max_left (x.coord j₀) (z.coord j₀)
      linarith
    · rw [WeakeningRel.mem_tilde, mem_lexTruncRel]
      rintro ⟨r, hrm₂, hrEq, hrLt⟩
      have hrj₀ : r < j₀ := hrm₂
      have hpre : ∀ l : Fin k, l < r → z.coord l = x.coord l := by
        intro l hlr
        have h1 := hrEq l hlr
        simp only [y, lt_trans hlr hrj₀, ↓reduceIte] at h1
        exact h1
      simp only [y, hrj₀, ↓reduceIte] at hrLt
      exact hxz ⟨r, hrm₂, hpre, hrLt⟩

private theorem tilde_mul_lexTruncRel_of_le {k m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k) (hm : m₂ ≤ m₁) :
    ~(lexTruncRel k m₁) * lexTruncRel k m₂ = lexTruncRel k m₂ := by
  apply le_antisymm
  · rintro ⟨x, z⟩ hmem
    change (x, z) ∈ ~(lexTruncRel k m₁) * lexTruncRel k m₂ at hmem
    rw [WeakeningRel.mem_mul] at hmem
    obtain ⟨y, hxy, ⟨i, him₂, hiEq, hiLt⟩⟩ := hmem
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hxy
    rcases prefix_eq_or_first_diff x y i with hpre | ⟨r, hri, hr_pre, hr_ne⟩
    · have hxy_i : x.coord i ≤ y.coord i := by
        by_contra hgt
        push Not at hgt
        exact hxy ⟨i, lt_of_lt_of_le him₂ hm, fun l hl ↦ (hpre l hl).symm, hgt⟩
      exact ⟨i, him₂, fun l hl ↦ (hpre l hl).trans (hiEq l hl), lt_of_le_of_lt hxy_i hiLt⟩
    · have hxy_r : x.coord r < y.coord r := by
        rcases lt_trichotomy (x.coord r) (y.coord r) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hr_ne
        · exact absurd ⟨r, lt_of_lt_of_le (lt_trans hri him₂) hm,
            fun l hl ↦ (hr_pre l hl).symm, hgt⟩ hxy
      refine ⟨r, lt_trans hri him₂, fun l hl ↦ (hr_pre l hl).trans (hiEq l (lt_trans hl hri)), ?_⟩
      rw [← hiEq r hri]
      exact hxy_r
  · calc
      lexTruncRel k m₂ = 1 * lexTruncRel k m₂ :=
        (CyclicInvolutiveUnitalDLatticeMagma.one_mul _).symm
      _ ≤ ~(lexTruncRel k m₁) * lexTruncRel k m₂ :=
        mul_le_mul_right (one_le_tilde_lexTruncRel hm₁) _

private theorem tilde_mul_lexTruncRel_of_gt {k m₁ m₂ : ℕ} (hm : m₁ < m₂) (hm₂ : m₂ ≤ k) :
    ~(lexTruncRel k m₁) * lexTruncRel k m₂ = ~(lexTruncRel k m₁) := by
  apply le_antisymm
  · rintro ⟨x, z⟩ hmem
    change (x, z) ∈ ~(lexTruncRel k m₁) * lexTruncRel k m₂ at hmem
    rw [WeakeningRel.mem_mul] at hmem
    obtain ⟨y, hxy, ⟨i, _, hiEq, hiLt⟩⟩ := hmem
    change (x, z) ∈ ~(lexTruncRel k m₁)
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hxy ⊢
    rintro ⟨j, hjm₁, hjEq, hjLt⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine hxy ⟨i, lt_trans hij hjm₁,
        fun l hl ↦ (hiEq l hl).trans (hjEq l (lt_trans hl hij)), ?_⟩
      rw [← hjEq i hij]
      exact hiLt
    · exact hxy ⟨i, hjm₁, fun l hl ↦ (hiEq l hl).trans (hjEq l hl), lt_trans hiLt hjLt⟩
    · refine hxy ⟨j, hjm₁, fun l hl ↦ (hiEq l (lt_trans hl hji)).trans (hjEq l hl), ?_⟩
      rw [hiEq j hji]
      exact hjLt
  · rintro ⟨x, z⟩ hxz
    change (x, z) ∈ ~(lexTruncRel k m₁) at hxz
    change (x, z) ∈ ~(lexTruncRel k m₁) * lexTruncRel k m₂
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hxz
    rw [WeakeningRel.mem_mul]
    let j₀ : Fin k := ⟨m₁, lt_of_lt_of_le hm hm₂⟩
    let y : LexRatVec k := ⟨fun l ↦
      if l < j₀ then z.coord l else if l = j₀ then min (x.coord j₀) (z.coord j₀) - 1 else 0⟩
    refine ⟨y, ?_, ⟨j₀, hm, ?_, ?_⟩⟩
    · rw [WeakeningRel.mem_tilde, mem_lexTruncRel]
      rintro ⟨r, hrm₁, hrEq, hrLt⟩
      have hrj₀ : r < j₀ := hrm₁
      have hpre : ∀ l : Fin k, l < r → z.coord l = x.coord l := by
        intro l hlr
        have h1 := hrEq l hlr
        simp only [y, lt_trans hlr hrj₀, ↓reduceIte] at h1
        exact h1
      simp only [y, hrj₀, ↓reduceIte] at hrLt
      exact hxz ⟨r, hrm₁, hpre, hrLt⟩
    · intro l hl
      simp [y, hl]
    · simp only [y, lt_irrefl, ↓reduceIte]
      have hmin := min_le_right (x.coord j₀) (z.coord j₀)
      linarith

private theorem tilde_mul_tilde {k m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k) (hm₂ : m₂ ≤ k) :
    ~(lexTruncRel k m₁) * ~(lexTruncRel k m₂) = ~(lexTruncRel k (min m₁ m₂)) := by
  apply le_antisymm
  · rintro ⟨x, z⟩ hmem
    change (x, z) ∈ ~(lexTruncRel k m₁) * ~(lexTruncRel k m₂) at hmem
    rw [WeakeningRel.mem_mul] at hmem
    obtain ⟨y, hxy, hyz⟩ := hmem
    change (x, z) ∈ ~(lexTruncRel k (min m₁ m₂))
    rw [WeakeningRel.mem_tilde, mem_lexTruncRel] at hxy hyz ⊢
    rintro ⟨i, himin, hiEq, hiLt⟩
    have him₁ : i.1 < m₁ := (lt_min_iff.mp himin).1
    have him₂ : i.1 < m₂ := (lt_min_iff.mp himin).2
    rcases prefix_eq_or_first_diff y x i with hpre | ⟨r, hri, hr_pre, hr_ne⟩
    · have hxy_i : x.coord i ≤ y.coord i := by
        by_contra hgt
        push Not at hgt
        exact hxy ⟨i, him₁, hpre, hgt⟩
      refine hyz ⟨i, him₂, fun l hl ↦ (hiEq l hl).trans (hpre l hl).symm, ?_⟩
      exact lt_of_lt_of_le hiLt hxy_i
    · rcases lt_trichotomy (y.coord r) (x.coord r) with hlt | heq | hgt
      · exact hxy ⟨r, lt_trans hri him₁, hr_pre, hlt⟩
      · exact absurd heq hr_ne
      · refine hyz ⟨r, lt_trans hri him₂,
          fun l hl ↦ (hiEq l (lt_trans hl hri)).trans (hr_pre l hl).symm, ?_⟩
        rw [hiEq r hri]
        exact hgt
  · rintro ⟨x, z⟩ hxz
    change (x, z) ∈ ~(lexTruncRel k (min m₁ m₂)) at hxz
    change (x, z) ∈ ~(lexTruncRel k m₁) * ~(lexTruncRel k m₂)
    rw [WeakeningRel.mem_mul]
    by_cases hm : m₁ ≤ m₂
    · rw [min_eq_left hm] at hxz
      exact ⟨z, hxz, one_le_tilde_lexTruncRel hm₂ ((WeakeningRel.mem_one (z, z)).mpr le_rfl)⟩
    · have hm' : m₂ ≤ m₁ := Nat.le_of_not_ge hm
      rw [min_eq_right hm'] at hxz
      exact ⟨x, one_le_tilde_lexTruncRel hm₁ ((WeakeningRel.mem_one (x, x)).mpr le_rfl), hxz⟩

/-- Map assigning to each integer index $i \in [-(k+1), k+1] \setminus \{0\}$ its truncated
lexicographic weakening relation in $\mathbf{wk}(\mathbb{Q}^k_{\mathrm{lex}})$. -/
@[expose] def evenElemRel (k : ℕ) (i : ℤ) : WeakeningRel (LexRatVec k) :=
  if i < 0 then
    lexTruncRel k ((k + 1 : ℤ) + i).toNat
  else
    ~(lexTruncRel k ((k + 1 : ℤ) - i).toNat)

private theorem evenElemRel_of_neg {k : ℕ} {i : ℤ} (hi : i < 0) :
    evenElemRel k i = lexTruncRel k ((k + 1 : ℤ) + i).toNat :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

private theorem evenElemRel_of_nonneg {k : ℕ} {i : ℤ} (hi : 0 ≤ i) :
    evenElemRel k i = ~(lexTruncRel k ((k + 1 : ℤ) - i).toNat) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hi (not_le.mpr h)

private theorem evenElemRel_mul (k : ℕ) {i j : ℤ}
    (hi1 : -((k + 1 : ℕ) : ℤ) ≤ i) (hi2 : i ≤ ((k + 1 : ℕ) : ℤ)) (hi0 : i ≠ 0)
    (hj1 : -((k + 1 : ℕ) : ℤ) ≤ j) (hj2 : j ≤ ((k + 1 : ℕ) : ℤ)) (hj0 : j ≠ 0) :
    evenElemRel k (sugiharaMul i j) = evenElemRel k i * evenElemRel k j := by
  by_cases hi : i < 0
  · by_cases hj : j < 0
    · by_cases hij : i ≤ j
      · have hmul : sugiharaMul i j = i := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_neg hi, evenElemRel_of_neg hj, lexTruncRel_mul_lexTruncRel]
        congr 1
        omega
      · have hmul : sugiharaMul i j = j := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_neg hi, evenElemRel_of_neg hj, lexTruncRel_mul_lexTruncRel]
        congr 1
        omega
    · have hjpos : 0 < j := by omega
      by_cases hle : j ≤ -i
      · have hmul : sugiharaMul i j = i := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_neg hi, evenElemRel_of_nonneg (le_of_lt hjpos),
          lexTruncRel_mul_tilde_of_le (by omega) (by omega)]
      · have hmul : sugiharaMul i j = j := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_neg hi, evenElemRel_of_nonneg (le_of_lt hjpos),
          lexTruncRel_mul_tilde_of_gt (by omega) (by omega)]
  · have hipos : 0 < i := by omega
    by_cases hj : j < 0
    · by_cases hle : i ≤ -j
      · have hmul : sugiharaMul i j = j := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_nonneg (le_of_lt hipos), evenElemRel_of_neg hj,
          tilde_mul_lexTruncRel_of_le (by omega) (by omega)]
      · have hmul : sugiharaMul i j = i := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_nonneg (le_of_lt hipos), evenElemRel_of_neg hj,
          tilde_mul_lexTruncRel_of_gt (by omega) (by omega)]
    · have hjpos : 0 < j := by omega
      by_cases hij : i ≤ j
      · have hmul : sugiharaMul i j = j := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_nonneg (le_of_lt hipos), evenElemRel_of_nonneg (le_of_lt hjpos)]
        rw [tilde_mul_tilde (by omega) (by omega)]
        congr 2
        omega
      · have hmul : sugiharaMul i j = i := by
          simp only [sugiharaMul]
          omega
        rw [hmul]
        rw [evenElemRel_of_nonneg (le_of_lt hipos), evenElemRel_of_nonneg (le_of_lt hjpos)]
        rw [tilde_mul_tilde (by omega) (by omega)]
        congr 2
        omega

/-- Underlying function of the representation
$S_{2(k+1)} \to \mathbf{wk}(\mathbb{Q}^k_{\mathrm{lex}})$ (`main.tex:689`). -/
@[expose] def sugiharaEvenRepFun (k : ℕ) (a : SugiharaEven k) : WeakeningRel (LexRatVec k) :=
  evenElemRel k a.val

private theorem sugiharaEvenRepFun_mono (k : ℕ) : Monotone (sugiharaEvenRepFun k) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  simp only [sugiharaEvenRepFun, evenElemRel]
  have ha_lo := a.lower
  have ha_hi := a.upper
  have ha_nz := a.ne_zero
  have hb_lo := b.lower
  have hb_hi := b.upper
  have hb_nz := b.ne_zero
  split_ifs with ha hb hb
  · exact lexTruncRel_mono (by omega)
  · exact lexTruncRel_le_tilde
  · exfalso
    omega
  · exact tilde_le_tilde_iff.mpr (lexTruncRel_mono (by omega))

private theorem sugiharaEvenRepFun_injective (k : ℕ) :
    Function.Injective (sugiharaEvenRepFun k) := by
  suffices hStrict : StrictMono (sugiharaEvenRepFun k) from hStrict.injective
  intro a b hab
  have hab' : a.val < b.val := hab
  refine lt_of_le_of_ne (sugiharaEvenRepFun_mono k (le_of_lt hab)) ?_
  simp only [sugiharaEvenRepFun, evenElemRel]
  have ha_lo := a.lower
  have ha_hi := a.upper
  have ha_nz := a.ne_zero
  have hb_lo := b.lower
  have hb_hi := b.upper
  have hb_nz := b.ne_zero
  split_ifs with ha hb hb
  · intro heq
    have hm1 : ((k + 1 : ℤ) + a.val).toNat + 1 ≤ ((k + 1 : ℤ) + b.val).toNat := by omega
    have hlt1 : ((k + 1 : ℤ) + a.val).toNat < k := by omega
    have hle1 := lexTruncRel_mono (k := k) hm1
    have hne1 := lexTruncRel_strict_step hlt1
    have heq1 : lexTruncRel k ((k + 1 : ℤ) + a.val).toNat =
        lexTruncRel k (((k + 1 : ℤ) + a.val).toNat + 1) :=
      le_antisymm (lexTruncRel_mono (Nat.le_succ _)) (heq ▸ hle1)
    exact hne1 heq1
  · exact lexTruncRel_ne_tilde
  · exfalso
    omega
  · intro heq
    have heq' : lexTruncRel k ((k + 1 : ℤ) - a.val).toNat =
        lexTruncRel k ((k + 1 : ℤ) - b.val).toNat :=
      tilde_injective heq
    have hm1 : ((k + 1 : ℤ) - b.val).toNat + 1 ≤ ((k + 1 : ℤ) - a.val).toNat := by omega
    have hlt1 : ((k + 1 : ℤ) - b.val).toNat < k := by omega
    have hle1 := lexTruncRel_mono (k := k) hm1
    have hne1 := lexTruncRel_strict_step hlt1
    have heq1 : lexTruncRel k ((k + 1 : ℤ) - b.val).toNat =
        lexTruncRel k (((k + 1 : ℤ) - b.val).toNat + 1) :=
      le_antisymm (lexTruncRel_mono (Nat.le_succ _)) (heq'.symm ▸ hle1)
    exact hne1 heq1

/-- Explicit homomorphism $S_{2(k+1)} \to \mathbf{wk}(\mathbb{Q}^k_{\mathrm{lex}})$
(`main.tex:689`). -/
@[expose] def sugiharaEvenHom (k : ℕ) : Hom (SugiharaEven k) (WeakeningRel (LexRatVec k)) where
  toFun := sugiharaEvenRepFun k
  map_inf' a b := by
    by_cases h : a ≤ b
    · rw [inf_of_le_left h, inf_of_le_left (sugiharaEvenRepFun_mono k h)]
    · have h' : b ≤ a := le_of_not_ge h
      rw [inf_of_le_right h', inf_of_le_right (sugiharaEvenRepFun_mono k h')]
  map_sup' a b := by
    by_cases h : a ≤ b
    · rw [sup_of_le_right h, sup_of_le_right (sugiharaEvenRepFun_mono k h)]
    · have h' : b ≤ a := le_of_not_ge h
      rw [sup_of_le_left h', sup_of_le_left (sugiharaEvenRepFun_mono k h')]
  map_bot' := by
    change evenElemRel k (⊥ : SugiharaEven k).val = ⊥
    rw [SugiharaEven.val_bot, evenElemRel_of_neg (by omega)]
    have hzero : ((k + 1 : ℤ) + -((k + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [hzero, lexTruncRel_zero]
  map_top' := by
    change evenElemRel k (⊤ : SugiharaEven k).val = ⊤
    rw [SugiharaEven.val_top, evenElemRel_of_nonneg (by omega)]
    have hzero : ((k + 1 : ℤ) - ((k + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [hzero, lexTruncRel_zero, tilde_bot]
  map_mul' a b := by
    change evenElemRel k (a * b).val = evenElemRel k a.val * evenElemRel k b.val
    rw [SugiharaEven.val_mul]
    exact evenElemRel_mul k a.lower a.upper a.ne_zero b.lower b.upper b.ne_zero
  map_one' := by
    change evenElemRel k (1 : SugiharaEven k).val = 1
    rw [SugiharaEven.val_one, evenElemRel_of_nonneg (by omega)]
    have hk : ((k + 1 : ℤ) - 1).toNat = k := by omega
    rw [hk, tilde_lexTruncRel_self]
  map_tilde' a := by
    have ha_lo := a.lower
    have ha_hi := a.upper
    have ha_nz := a.ne_zero
    change evenElemRel k (~a).val = ~(evenElemRel k a.val)
    rw [SugiharaEven.val_tilde]
    by_cases ha : a.val < 0
    · rw [evenElemRel_of_nonneg (by omega), evenElemRel_of_neg ha]
      congr 2
      omega
    · rw [evenElemRel_of_neg (by omega), evenElemRel_of_nonneg (by omega), tilde_tilde]
      congr 2

/-- `sugiharaEvenHom k` is a representation of $S_{2(k+1)}$ over `LexRatVec k` (`main.tex:689`). -/
theorem isRepresentation_sugiharaEvenHom (k : ℕ) :
    IsRepresentation (sugiharaEvenHom k) where
  injective := sugiharaEvenRepFun_injective k
  top_equivalence := by
    rw [(sugiharaEvenHom k).map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

end LexRatVec

/-- Every even finite Sugihara chain $S_{2(k+1)}$ ($k \in \mathbb{N}$) is representable by
weakening relations (`main.tex:689`). -/
theorem sugiharaEven_isRepresentable (k : ℕ) :
    IsRepresentable (SugiharaEven k) :=
  ⟨LexRatVec k, inferInstance, LexRatVec.sugiharaEvenHom k,
    LexRatVec.isRepresentation_sugiharaEvenHom k⟩

/-- $S_2$ (`SugiharaEven 0`) is representable (`main.tex:689`), e.g. over the one-element poset
`PUnit` (or `LexRatVec 0`). -/
theorem sugiharaTwo_isRepresentable :
    IsRepresentable (SugiharaEven 0) :=
  sugiharaEven_isRepresentable 0

/-- $S_4$ (`SugiharaEven 1`) is representable (`main.tex:689`), e.g. over $(\mathbb{Q}, \le)$
(`LexRatVec 1`). -/
theorem sugiharaFour_isRepresentable :
    IsRepresentable (SugiharaEven 1) :=
  sugiharaEven_isRepresentable 1

/-- $S_4$ (`SugiharaEven 1`) admits no representation over any finite poset (`main.tex:689`): the
element $a_{-1}$ satisfies $a_{-1} \ne \bot$, $a_{-1} * a_{-1} = a_{-1}$, and ${\sim}a_{-1} = 1$,
forcing any nonempty pair $(x, y) \in h(a_{-1})$ to satisfy $x < y$ and split as
$x < z < y$ with $(x, z) \in h(a_{-1})$, generating an infinite strictly descending chain. -/
theorem sugiharaFour_no_finite_representation :
    ∀ (X : Type*) [PartialOrder X] [Finite X]
      (h : Hom (SugiharaEven 1) (WeakeningRel X)), ¬ IsRepresentation h := by
  intro X _ _ h hh
  let a : SugiharaEven 1 := ⟨-1, by omega, by omega, by omega⟩
  have ha_ne_bot : a ≠ ⊥ := by
    intro heq
    have hv := congrArg SugiharaEven.val heq
    simp [a] at hv
  have ha_tilde : ~a = 1 := by
    ext
    rw [SugiharaEven.val_tilde, SugiharaEven.val_one]
    change -(-1 : ℤ) = 1
    omega
  have ha_idem : a * a = a := by
    ext
    simp [a, sugiharaMul]
  have ha_nonempty : ∃ p : X × X, p ∈ h a := by
    by_contra hnone
    push Not at hnone
    have hbot : h a = h ⊥ := by
      apply SetLike.ext
      intro p
      rw [h.map_bot, WeakeningRel.mem_bot]
      exact ⟨fun hp ↦ hnone p hp, False.elim⟩
    exact ha_ne_bot (hh.injective hbot)
  have hlt_of_mem : ∀ {x y : X}, (x, y) ∈ h a → x < y := by
    intro x y hxy
    have hle : x ≤ y := by
      have ha1 : a ≤ 1 := by
        change a.val ≤ (1 : SugiharaEven 1).val
        simp [a]
      exact (WeakeningRel.mem_one (x, y)).mp (h.map_one ▸ h.monotone ha1 hxy)
    have hnle : ¬ (y ≤ x) := by
      have htilde_mem : (x, y) ∈ ~(h 1) := by
        have h1 : h (~a) = h 1 := congrArg h ha_tilde
        rw [← h1, ← h.map_tilde, tilde_tilde]
        exact hxy
      exact fun hyx ↦
        ((WeakeningRel.mem_tilde (h 1) (x, y)).mp htilde_mem)
          (h.map_one ▸ (WeakeningRel.mem_one (y, x)).mpr hyx)
    exact lt_of_le_not_ge hle hnle
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := ha_nonempty
  have hstep : ∀ y : X, (x₀, y) ∈ h a → ∃ z : X, (x₀, z) ∈ h a ∧ z < y := by
    intro y hy
    have hmul : (x₀, y) ∈ h a * h a := by
      rw [← h.map_mul, ha_idem]
      exact hy
    obtain ⟨z, hxz, hzy⟩ := (WeakeningRel.mem_mul (h a) (h a) (x₀, y)).mp hmul
    exact ⟨z, hxz, hlt_of_mem hzy⟩
  choose next hnext_mem hnext_lt using hstep
  let seq : ℕ → {y : X // (x₀, y) ∈ h a} :=
    Nat.rec ⟨y₀, hxy₀⟩ fun _ cur ↦ ⟨next cur.1 cur.2, hnext_mem cur.1 cur.2⟩
  have hstrict : StrictAnti fun n ↦ (seq n).1 := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    exact hnext_lt (seq n).1 (seq n).2
  have _ : Infinite X := Infinite.of_injective (fun n ↦ (seq n).1) hstrict.injective
  exact not_finite X

end EvenRepresentations

/-! ### Fixed-Point-Free Involution, Even Cardinality, Odd Sugihara Non-Representability,
and Proper Quasivariety (`main.tex:718-720`) -/

section ProperQuasivariety

/-- No nontrivial model of $\Phi_2$ possesses an element fixed by ${\sim}$ (`main.tex:718`). -/
theorem no_tilde_fixedPoint_of_satisfiesPhi2 {A : Type*}
    [CyclicInvolutiveUnitalDLatticeMagma A] [Nontrivial A]
    (h : SatisfiesPhi2 A) (a : A) : ~a ≠ a := by
  intro ha
  have ha_le_zero : a ≤ zero := by
    calc
      a = a ⊓ ~a := by rw [ha, inf_idem]
      _ ≤ zero := h.inf_tilde_le_zero a
  have hone_le_sup : (1 : A) ≤ a ⊔ ~a := by
    rw [h.le_iff 1 (a ⊔ ~a), CyclicInvolutiveUnitalDLatticeMagma.one_mul,
      tilde_sup, tilde_tilde, inf_comm (~a) a]
    exact inf_le_left.trans (h.inf_tilde_le_zero a)
  have hone_le_zero : (1 : A) ≤ zero := by
    have hone_le_a : (1 : A) ≤ a := by
      simpa only [ha, sup_idem] using hone_le_sup
    exact hone_le_a.trans ha_le_zero
  have htop_le_bot : (⊤ : A) ≤ ⊥ :=
    (h.le_iff (⊤ : A) ⊥).mpr (inf_le_right.trans hone_le_zero)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact hxy (le_antisymm
    (le_top.trans (htop_le_bot.trans bot_le))
    (le_top.trans (htop_le_bot.trans bot_le)))

/-- No nontrivial member of $\mathsf{wkRA}_2$ has an element satisfying ${\sim}a = a$
(`main.tex:718`). -/
theorem no_tilde_fixedPoint_of_inWkRA2 {A : Type*}
    [CyclicInvolutiveUnitalDLatticeMagma A] [Nontrivial A] (hIn : InWkRA 2 A)
    (a : A) : ~a ≠ a :=
  no_tilde_fixedPoint_of_satisfiesPhi2 ((inWkRA_two_iff_satisfiesPhi2 A).mp hIn) a

private theorem even_card_of_involutive_fixedPointFree {α : Type*} [Fintype α]
    (f : α → α) (hf : Function.Involutive f) (hfree : ∀ x : α, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  suffices h : ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, f x ∈ s) → Even n from
    h (Fintype.card α) Finset.univ rfl fun x _ ↦ Finset.mem_univ (f x)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Finset.card_empty] at hcard
      subst hcard
      exact Even.zero
    · have hfx : f x ∈ s := hclosed x hx
      have hne : f x ≠ x := hfree x
      let s' : Finset α := (s.erase x).erase (f x)
      have hfx_mem_erase : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : s'.card + 2 = n := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem_erase
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hclosed' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x ∧ y ∈ s.erase x := Finset.mem_erase.mp hy
        have hy2 : y ≠ x ∧ y ∈ s := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hy2.2⟩⟩
        · intro hfy
          exact hy2.1 (hf.injective hfy)
        · intro hfy
          have hfy' := congrArg f hfy
          rw [hf y] at hfy'
          exact hy1.1 hfy'
      obtain ⟨m, hm⟩ := ih s'.card (by omega) s' rfl hclosed'
      refine ⟨m + 1, ?_⟩
      omega

/-- Every finite nontrivial member of $\mathsf{wkRA}_2$ (and hence every finite nontrivial
$\mathsf{wkRA}$ or representable weakening relation algebra) has an even number of elements
(`main.tex:718-719`). -/
theorem even_card_of_inWkRA2 {A : Type*}
    [CyclicInvolutiveUnitalDLatticeMagma A] [Nontrivial A] [Fintype A] (hIn : InWkRA 2 A) :
    Even (Fintype.card A) :=
  even_card_of_involutive_fixedPointFree (HasTilde.tilde : A → A)
    tilde_tilde (no_tilde_fixedPoint_of_inWkRA2 hIn)

/-- Odd Sugihara chains $S_{2k+1}$ ($k \ge 1$) do not satisfy $\Phi_2$, since ${\sim}a_0 = a_0$. -/
theorem sugiharaOdd_not_satisfiesPhi2 (k : ℕ) (hk : 1 ≤ k) :
    ¬ SatisfiesPhi2 (SugiharaOdd k) := by
  intro hPhi2
  have _ : Nontrivial (SugiharaOdd k) := SugiharaOdd.nontrivial_of_one_le hk
  have hfix : ~(1 : SugiharaOdd k) = 1 := by
    ext
    simp only [SugiharaOdd.val_tilde, SugiharaOdd.val_one, neg_zero]
  exact no_tilde_fixedPoint_of_satisfiesPhi2 hPhi2 (1 : SugiharaOdd k) hfix

/-- Odd Sugihara chains $S_{2k+1}$ ($k \ge 1$) do not belong to $\mathsf{wkRA}_2$
(`main.tex:718-719`). -/
theorem sugiharaOdd_not_inWkRA2 (k : ℕ) (hk : 1 ≤ k) :
    ¬ InWkRA 2 (SugiharaOdd k) := by
  rw [inWkRA_two_iff_satisfiesPhi2]
  exact sugiharaOdd_not_satisfiesPhi2 k hk

/-- Odd Sugihara chains $S_{2k+1}$ ($k \ge 1$) are not representable by weakening relations
(`main.tex:719`). -/
theorem sugiharaOdd_not_isRepresentable (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsRepresentable (SugiharaOdd k) := by
  rintro ⟨X, _, h, hh⟩
  have hPhi2 : SatisfiesPhi2 (SugiharaOdd k) := by
    have hX := weakeningRel_satisfiesPhi2 X
    rw [satisfiesPhi2_iff] at hX ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s
      have hle : h (s ⊓ ~s) ≤ h zero := by
        rw [h.map_inf, h.map_tilde, zero_def, h.map_tilde, h.map_one]
        exact hX.1 (h s)
      exact inf_eq_left.mp (hh.injective (by
        rw [h.map_inf]
        exact inf_eq_left.mpr hle))
    · intro s t
      constructor
      · intro hst
        have hle : h ((s * ~t) ⊓ 1) ≤ h zero := by
          rw [h.map_inf, h.map_mul, h.map_tilde, h.map_one, zero_def, h.map_tilde, h.map_one]
          exact (hX.2.1 (h s) (h t)).mp (h.monotone hst)
        exact inf_eq_left.mp (hh.injective (by
          rw [h.map_inf]
          exact inf_eq_left.mpr hle))
      · intro hle
        have hle' : (h s * ~(h t)) ⊓ 1 ≤ zero := by
          have := h.monotone hle
          rwa [h.map_inf, h.map_mul, h.map_tilde, h.map_one, zero_def, h.map_tilde, h.map_one]
            at this
        have hst : h s ≤ h t := (hX.2.1 (h s) (h t)).mpr hle'
        exact inf_eq_left.mp (hh.injective (by
          rw [h.map_inf]
          exact inf_eq_left.mpr hst))
    · intro s t u h1 h2
      have hle : h (s ⊓ 1) ≤ h zero := by
        rw [h.map_inf, h.map_one, zero_def, h.map_tilde, h.map_one]
        refine hX.2.2.1 (h s) (h t) (h u) ?_ ?_
        · simpa only [h.map_mul] using h.monotone h1
        · simpa only [h.map_mul, h.map_tilde] using h.monotone h2
      exact inf_eq_left.mp (hh.injective (by
        rw [h.map_inf]
        exact inf_eq_left.mpr hle))
    · intro s t u h1 h2
      have hle : h (s ⊓ 1) ≤ h zero := by
        rw [h.map_inf, h.map_one, zero_def, h.map_tilde, h.map_one]
        refine hX.2.2.2.1 (h s) (h t) (h u) ?_ ?_
        · simpa only [h.map_mul] using h.monotone h1
        · simpa only [h.map_mul, h.map_tilde] using h.monotone h2
      exact inf_eq_left.mp (hh.injective (by
        rw [h.map_inf]
        exact inf_eq_left.mpr hle))
    · intro s t u v h1 h2
      have hle : h (s ⊓ 1) ≤ h zero := by
        rw [h.map_inf, h.map_one, zero_def, h.map_tilde, h.map_one]
        refine hX.2.2.2.2 (h s) (h t) (h u) (h v) ?_ ?_
        · simpa only [h.map_mul] using h.monotone h1
        · have h2' := h.monotone h2
          simpa only [h.map_sup, h.map_inf, h.map_mul, h.map_tilde, h.map_one,
            zero_def] using h2'
      exact inf_eq_left.mp (hh.injective (by
        rw [h.map_inf]
        exact inf_eq_left.mpr hle))
  exact sugiharaOdd_not_satisfiesPhi2 k hk hPhi2

/-- Any class $\mathcal{K}$ of bounded cyclic involutive unital $d\ell$-magmas containing
$\mathsf{RwkRA}$ and contained in $\mathsf{wkRA}_2$ (in particular $\mathsf{RwkRA}$ itself and
$\mathsf{wkRA} = \mathsf{wkRA}_4$) is not closed under surjective homomorphic images: $S_4$
(`SugiharaEven 1`) is representable while its surjective homomorphic image $S_3$
(`SugiharaOdd 1`) fails $\Phi_2$ (`main.tex:719`). -/
theorem not_closed_under_surjective_hom_of_between_rep_and_phi2
    (K : ∀ (A : Type) [CyclicInvolutiveUnitalDLatticeMagma A], Prop)
    (hRep : ∀ (A : Type) [CyclicInvolutiveUnitalDLatticeMagma A], IsRepresentable A → K A)
    (hPhi2 : ∀ (A : Type) [CyclicInvolutiveUnitalDLatticeMagma A], K A → SatisfiesPhi2 A) :
    ¬ ∀ (A B : Type) [CyclicInvolutiveUnitalDLatticeMagma A]
      [CyclicInvolutiveUnitalDLatticeMagma B] (f : Hom A B),
      Function.Surjective f → K A → K B := by
  intro hClosed
  have hS4 : K (SugiharaEven 1) := hRep (SugiharaEven 1) sugiharaFour_isRepresentable
  have hS3 : K (SugiharaOdd 1) :=
    hClosed (SugiharaEven 1) (SugiharaOdd 1) (sugiharaEvenToOdd 1)
      (sugiharaEvenToOdd_surjective 1) hS4
  exact sugiharaOdd_not_satisfiesPhi2 1 le_rfl (hPhi2 (SugiharaOdd 1) hS3)

/-- Any homomorphism of bounded cyclic involutive unital $d\ell$-magmas induces a first-order
homomorphism of `wkRALang`-structures. -/
def wkRALangHomOfHom {A B : Type*}
    [CyclicInvolutiveUnitalDLatticeMagma A] [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom A B) : FirstOrder.Language.Hom wkRALang A B where
  toFun := f
  map_fun' {_} fn v := by
    cases fn with
    | bot => exact f.map_bot
    | top => exact f.map_top
    | one => exact f.map_one
    | tilde => exact f.map_tilde (v 0)
    | inf => exact f.map_inf (v 0) (v 1)
    | sup => exact f.map_sup (v 0) (v 1)
    | mul => exact f.map_mul (v 0) (v 1)
  map_rel' r := Empty.elim r

/-- Any class $V$ of `wkRALang`-structures containing $S_4$ (`SugiharaEven 1`) and excluding
$S_3$ (`SugiharaOdd 1`) — in particular $\mathsf{RwkRA}$, $\mathsf{wkRA}$, and
$\mathsf{wkRA}_2$ — fails to be an equational variety, since $S_3 \in \mathsf{H}(\{S_4\})$
(`main.tex:719`). -/
theorem not_isEquationalVariety_of_between_rep_and_phi2
    (V : Set (CategoryTheory.Bundled.{0} wkRALang.Structure))
    (hS4 : CategoryTheory.Bundled.of (c := wkRALang.Structure) (SugiharaEven 1) ∈ V)
    (hS3 : CategoryTheory.Bundled.of (c := wkRALang.Structure) (SugiharaOdd 1) ∉ V) :
    ¬ FirstOrder.Language.IsEquationalVariety V := by
  intro hVar
  have hH : FirstOrder.Language.classH V ⊆ V :=
    (FirstOrder.Language.isEquationalVariety_iff_closed.mp hVar).1
  apply hS3
  apply hH
  let hom1 : FirstOrder.Language.Hom wkRALang (SugiharaEven 1) (SugiharaOdd 1) :=
    wkRALangHomOfHom (sugiharaEvenToOdd 1)
  exact ⟨CategoryTheory.Bundled.of (c := wkRALang.Structure) (SugiharaEven 1), hS4,
    ⟨hom1, sugiharaEvenToOdd_surjective 1⟩⟩

end ProperQuasivariety

end Papers.arxiv_2301_02213
