module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "HMC real numbers in
   Countable Mathematical Analysis", arXiv:2308.04474 (v1), https://arxiv.org/abs/2308.04474.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04474.SetTheoreticFoundations
public import Papers.arxiv_2308_04474.WeakOrderedField

import Mathlib.Tactic

/-!
# Weak Least Upper Bound Property and Set-Theoretic Cardinality of HMC Reals

This module formalizes the weak least upper bound property for HMC Cantorean real numbers
(`HMCReal`) and the Zermelo–Fraenkel (`ZFSet`) cardinality results from Martin Klazar's
*HMC real numbers in Countable Mathematical Analysis* (`arXiv:2308.04474v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_04474.IsWeakUpperBound`, `Papers.arxiv_2308_04474.IsWeakLUB`,
  `Papers.arxiv_2308_04474.isWeakLUB_equiv_of_isWeakLUB`: weak upper bounds, weak least upper
  bounds, congruence with respect to closeness `≈`, and `≈`-uniqueness.
- `Papers.arxiv_2308_04474.exists_pnat_ratEmbed_gt`,
  `Papers.arxiv_2308_04474.exists_pnat_neg_ratEmbed_lt`,
  `Papers.arxiv_2308_04474.exists_pnat_isWeakUpperBound`: Archimedean bounds for `HMCReal`.
- `Papers.arxiv_2308_04474.lubStep`, `Papers.arxiv_2308_04474.lubProcNat`,
  `Papers.arxiv_2308_04474.lubSeqA`, `Papers.arxiv_2308_04474.lubSeqB`,
  `Papers.arxiv_2308_04474.lubNoCount`, `Papers.arxiv_2308_04474.constructedLUB`,
  `Papers.arxiv_2308_04474.isWeakLUB_constructedLUB`: Klazar's four-command inductive LUB
  procedure proved directly on `HMCReal`.
- `Papers.arxiv_2308_04474.hmcReal_weak_lubp`: the weak least upper bound property for
  `HMCReal`.
- `Papers.arxiv_2308_04474.hmcSqLtTwo`, `Papers.arxiv_2308_04474.hmcSqrtTwo`,
  `Papers.arxiv_2308_04474.hmcSqrtTwo_sq_equiv_two`,
  `Papers.arxiv_2308_04474.not_exists_ratEmbed_equiv_hmcSqrtTwo`: construction and
  irrationality of `√2` in `HMCReal`, contrasting with `ℚ`.
- `Papers.arxiv_2308_04474.hmcRealToZF`,
  `Papers.arxiv_2308_04474.isCountableInfiniteZF_hmcRealToZF`,
  `Papers.arxiv_2308_04474.isHMCZF_hmcRealToZF`,
  `Papers.arxiv_2308_04474.card_hmcReal_eq_continuum`,
  `Papers.arxiv_2308_04474.not_countable_hmcReal`,
  `Papers.arxiv_2308_04474.card_closenessClass_eq_continuum`,
  `Papers.arxiv_2308_04474.cantoreanBlockZF`,
  `Papers.arxiv_2308_04474.isUncountableZF_cantoreanBlockZF`,
  `Papers.arxiv_2308_04474.not_isHMCZF_cantoreanBlockZF`: Zermelo–Fraenkel sets (`ZFSet`)
  comparison showing that every HMC real is a countably infinite HMC set, whereas `HMCReal` and
  every Cantorean equivalence block `[a]_~` have cardinality `𝔠` and fail to be HMC.

## Source correspondence

- Section 1 (`arXiv:2308.04474v1`, lines 112–118) & Section 3 (lines 292–306):
  `hmcRealToZF`, `isCountableInfiniteZF_hmcRealToZF`, `isHMCZF_hmcRealToZF`,
  `card_hmcReal_eq_continuum`, `not_countable_hmcReal`, `dyadicPerturb`,
  `card_closenessClass_eq_continuum`, `cantoreanBlockZF`,
  `cantoreanBlockZF_card_eq_continuum`, `isUncountableZF_cantoreanBlockZF`,
  `not_isHMCZF_cantoreanBlockZF`.
- Section 2 (`arXiv:2308.04474v1`, lines 208–219) & Section 3 (lines 423–485):
  `IsWeakUpperBound`, `IsWeakLUB`, `exists_pnat_ratEmbed_gt`, `exists_pnat_isWeakUpperBound`,
  `lubStep`, `lubProcNat`, `lubSeqA`, `lubSeqB`, `lubNoCount`, `infinite_no_steps`,
  `exists_step_lubSeqB_eq_one_div`, `lubSeqB_tendsto_zero`, `isRationalCauchy_lubSeqA`,
  `constructedLUB`, `isWeakLUB_constructedLUB`, `hmcReal_weak_lubp`, `hmcSqLtTwo`, `hmcSqrtTwo`,
  `hmcSqrtTwo_sq_equiv_two`, `not_exists_ratEmbed_equiv_hmcSqrtTwo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04474

private lemma pnat_cast_rat_pos (k : ℕ+) : (0 : ℚ) < (k : ℚ) := by
  exact_mod_cast k.pos

private lemma pnat_cast_rat_ne_zero (k : ℕ+) : (k : ℚ) ≠ 0 :=
  (pnat_cast_rat_pos k).ne'

private lemma pnat_one_div_pos (k : ℕ+) : (0 : ℚ) < 1 / (k : ℚ) :=
  one_div_pos.mpr (pnat_cast_rat_pos k)

private lemma pnat_cast_mul_rat (a b : ℕ+) : ((a * b : ℕ+) : ℚ) = (a : ℚ) * (b : ℚ) := by
  change ((a.val * b.val : ℕ) : ℚ) = (a.val : ℚ) * (b.val : ℚ)
  push_cast
  rfl

private lemma pnat_two_mul_one_div_add (k : ℕ+) :
    1 / ((2 * k : ℕ+) : ℚ) + 1 / ((2 * k : ℕ+) : ℚ) = 1 / (k : ℚ) := by
  have hk := pnat_cast_rat_ne_zero k
  rw [pnat_cast_mul_rat]
  change 1 / (2 * (k : ℚ)) + 1 / (2 * (k : ℚ)) = 1 / (k : ℚ)
  field_simp
  ring

private lemma mul_lt_mul_of_pos_right_hmc {a b c : HMCReal} (hab : a < b) (hc : (0 : HMCReal) < c) :
    a * c < b * c := by
  have hdiff : (0 : HMCReal) < b - a := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using
      IsOrderedFieldCongruent.add_lt_add_right HMCReal.Closeness (-a) hab
  have hmul : (0 : HMCReal) < (b - a) * c :=
    IsOrderedFieldCongruent.mul_pos HMCReal.Closeness hdiff hc
  have hadd := IsOrderedFieldCongruent.add_lt_add_right HMCReal.Closeness (a * c) hmul
  have h1 : (0 : HMCReal) + a * c = a * c := zero_add _
  have h2 : (b - a) * c + a * c = b * c := by ring
  rwa [h1, h2] at hadd

private lemma mul_lt_mul_of_pos_left_hmc {a b c : HMCReal} (hab : a < b) (hc : (0 : HMCReal) < c) :
    c * a < c * b := by
  simpa only [mul_comm c] using mul_lt_mul_of_pos_right_hmc hab hc

private lemma mul_le_mul_of_nonneg_left_hmc {a b c : HMCReal} (hab : a ≤ b)
    (hc : (0 : HMCReal) ≤ c) : c * a ≤ c * b := by
  rw [HMCReal.le_iff_lt_or_equiv] at hab hc
  rcases hab with hab_lt | hab_eq
  · rcases hc with hc_lt | hc_eq
    · exact le_of_lt (mul_lt_mul_of_pos_left_hmc hab_lt hc_lt)
    · have hcl : HMCReal.Closeness 0 c := (HMCReal.equiv_iff_closeness).mp hc_eq
      have h0a : (0 : HMCReal) ≈ c * a := (HMCReal.equiv_iff_closeness).mpr <| by
        simpa only [zero_mul] using
          IsOrderedFieldCongruent.mul_congr (eqv := HMCReal.Closeness) hcl
            ((HMCReal.equiv_iff_closeness).mp (Setoid.refl a))
      have h0b : (0 : HMCReal) ≈ c * b := (HMCReal.equiv_iff_closeness).mpr <| by
        simpa only [zero_mul] using
          IsOrderedFieldCongruent.mul_congr (eqv := HMCReal.Closeness) hcl
            ((HMCReal.equiv_iff_closeness).mp (Setoid.refl b))
      exact (HMCReal.le_iff_lt_or_equiv).mpr (Or.inr (Setoid.trans (Setoid.symm h0a) h0b))
  · exact (HMCReal.le_iff_lt_or_equiv).mpr <| Or.inr <| (HMCReal.equiv_iff_closeness).mpr <|
      IsOrderedFieldCongruent.mul_congr (eqv := HMCReal.Closeness)
        ((HMCReal.equiv_iff_closeness).mp (Setoid.refl c))
        ((HMCReal.equiv_iff_closeness).mp hab_eq)

private lemma add_rat_one_div_lt_of_lt {a b : HMCReal} (hab : a < b) :
    ∃ k : ℕ+, a + ratEmbed (1 / (k : ℚ)) < b := by
  obtain ⟨k, n₀, hn₀⟩ := (HMCReal.lt_def a b).mp hab
  refine ⟨2 * k, (HMCReal.lt_def _ _).mpr ⟨2 * k, n₀, fun n hn ↦ ?_⟩⟩
  have h1 := hn₀ n hn
  have h2 := pnat_two_mul_one_div_add k
  simp only [HMCReal.add_seq, ratEmbed_seq]
  linarith

/-! ### Part 1: Weak Upper Bounds, Weak LUBs, and Archimedeanness -/

section WeakLUBAndArchimedean

/-- `u` is a weak upper bound of `B : Set HMCReal` when `b ≤ u` holds for every `b ∈ B`. -/
def IsWeakUpperBound (B : Set HMCReal) (u : HMCReal) : Prop :=
  ∀ b ∈ B, b ≤ u

/-- Definitional unfolding of `IsWeakUpperBound`. -/
theorem isWeakUpperBound_def (B : Set HMCReal) (u : HMCReal) :
    IsWeakUpperBound B u = (∀ b ∈ B, b ≤ u) := rfl

/-- Characterization of `IsWeakUpperBound` as universal weak inequality over `B`. -/
@[simp, grind =]
theorem isWeakUpperBound_iff {B : Set HMCReal} {u : HMCReal} :
    IsWeakUpperBound B u ↔ ∀ b ∈ B, b ≤ u := Iff.rfl

/-- Weak upper boundedness is invariant under replacing the upper bound by a close HMC real. -/
theorem IsWeakUpperBound.congr_right {B : Set HMCReal} {u₁ u₂ : HMCReal} (hu : u₁ ≈ u₂) :
    IsWeakUpperBound B u₁ ↔ IsWeakUpperBound B u₂ := by
  simp only [isWeakUpperBound_iff]
  exact forall₂_congr fun b _ ↦ HMCReal.le_congr (Setoid.refl b) hu

/-- `s` is a weak least upper bound of `B : Set HMCReal` when it is a weak upper bound of `B` and
every `c < s` is strictly exceeded by some `b ∈ B`. -/
def IsWeakLUB (B : Set HMCReal) (s : HMCReal) : Prop :=
  IsWeakUpperBound B s ∧ ∀ c : HMCReal, c < s → ∃ b ∈ B, c < b

/-- Definitional unfolding of `IsWeakLUB`. -/
theorem isWeakLUB_def (B : Set HMCReal) (s : HMCReal) :
    IsWeakLUB B s = (IsWeakUpperBound B s ∧ ∀ c : HMCReal, c < s → ∃ b ∈ B, c < b) := rfl

/-- Characterization of `IsWeakLUB`. -/
theorem isWeakLUB_iff {B : Set HMCReal} {s : HMCReal} :
    IsWeakLUB B s ↔ IsWeakUpperBound B s ∧ ∀ c : HMCReal, c < s → ∃ b ∈ B, c < b := Iff.rfl

/-- Being a weak least upper bound is invariant under closeness `≈`. -/
theorem IsWeakLUB.congr_right {B : Set HMCReal} {s₁ s₂ : HMCReal} (hs : s₁ ≈ s₂) :
    IsWeakLUB B s₁ ↔ IsWeakLUB B s₂ := by
  have hs_cl : HMCReal.Closeness s₁ s₂ := (HMCReal.equiv_iff_closeness).mp hs
  refine and_congr (IsWeakUpperBound.congr_right hs) (forall_congr' fun c ↦ ?_)
  have hc_cl : HMCReal.Closeness c c := (HMCReal.equiv_iff_closeness).mp (Setoid.refl c)
  exact imp_congr (IsOrderedFieldCongruent.lt_congr (eqv := HMCReal.Closeness) hc_cl hs_cl) Iff.rfl

private lemma le_of_isWeakLUB_of_isWeakLUB {B : Set HMCReal} {s₁ s₂ : HMCReal}
    (h₁ : IsWeakLUB B s₁) (h₂ : IsWeakLUB B s₂) : s₁ ≤ s₂ := by
  by_contra hnot
  have hlt : s₂ < s₁ := HMCReal.not_le_iff_lt.mp hnot
  obtain ⟨b, hbB, hcb⟩ := h₁.2 s₂ hlt
  have hbs₂ : b ≤ s₂ := h₂.1 b hbB
  exact (lt_iff_le_not_ge.mp (lt_of_lt_of_le hcb hbs₂)).2 le_rfl

/-- Any two weak least upper bounds of the same set `B : Set HMCReal` are close (`s₁ ≈ s₂`). -/
theorem isWeakLUB_equiv_of_isWeakLUB {B : Set HMCReal} {s₁ s₂ : HMCReal}
    (h₁ : IsWeakLUB B s₁) (h₂ : IsWeakLUB B s₂) : s₁ ≈ s₂ :=
  HMCReal.le_antisymm_equiv.mp
    ⟨le_of_isWeakLUB_of_isWeakLUB h₁ h₂, le_of_isWeakLUB_of_isWeakLUB h₂ h₁⟩

/-- Archimedean upper bound: every HMC real `a` is strictly below `ratEmbed m` for some
`m : ℕ+`. -/
theorem exists_pnat_ratEmbed_gt (a : HMCReal) : ∃ m : ℕ+, a < ratEmbed (m : ℚ) := by
  obtain ⟨l, hl⟩ := a.isCauchy.exists_abs_le
  refine ⟨l + 1, (HMCReal.lt_def a (ratEmbed ((l + 1 : ℕ+) : ℚ))).mpr ⟨2, 1, fun n _ ↦ ?_⟩⟩
  have hle : a.seq n ≤ (l : ℚ) := (abs_le.mp (hl n)).2
  have hcast : ((l + 1 : ℕ+) : ℚ) = (l : ℚ) + 1 := by
    change ((l.val + 1 : ℕ) : ℚ) = (l.val : ℚ) + 1
    push_cast
    rfl
  have h2 : ((2 : ℕ+) : ℚ) = 2 := rfl
  simp only [ratEmbed_seq, hcast, h2]
  linarith

/-- Archimedean lower bound: every HMC real `a` lies strictly above `ratEmbed (-m)` for some
`m : ℕ+`. -/
theorem exists_pnat_neg_ratEmbed_lt (a : HMCReal) : ∃ m : ℕ+, ratEmbed (-(m : ℚ)) < a := by
  obtain ⟨l, hl⟩ := a.isCauchy.exists_abs_le
  refine ⟨l + 1, (HMCReal.lt_def (ratEmbed (-((l + 1 : ℕ+) : ℚ))) a).mpr ⟨2, 1, fun n _ ↦ ?_⟩⟩
  have hle : -(l : ℚ) ≤ a.seq n := (abs_le.mp (hl n)).1
  have hcast : ((l + 1 : ℕ+) : ℚ) = (l : ℚ) + 1 := by
    change ((l.val + 1 : ℕ) : ℚ) = (l.val : ℚ) + 1
    push_cast
    rfl
  have h2 : ((2 : ℕ+) : ℚ) = 2 := rfl
  simp only [ratEmbed_seq, hcast, h2]
  linarith

/-- If `B : Set HMCReal` admits a weak upper bound `a`, then it admits a positive integer weak
upper bound `ratEmbed m` (`m : ℕ+`). -/
theorem exists_pnat_isWeakUpperBound {B : Set HMCReal} {a : HMCReal}
    (ha : IsWeakUpperBound B a) : ∃ m : ℕ+, IsWeakUpperBound B (ratEmbed (m : ℚ)) := by
  obtain ⟨m, hm⟩ := exists_pnat_ratEmbed_gt a
  exact ⟨m, fun b hb ↦ le_trans (ha b hb) (le_of_lt hm)⟩

end WeakLUBAndArchimedean

/-! ### Part 2: Klazar's Four-Command Inductive LUB Procedure -/

section InductiveLUBProcedure

/-- Single transition step `(aₙ', bₙ) ↦ (aₙ'₊₁, bₙ₊₁)` of Klazar's four-command LUB procedure. -/
noncomputable def lubStep (B : Set HMCReal) (p : ℚ × ℚ) : ℚ × ℚ := by
  classical
  exact if IsWeakUpperBound B (ratEmbed (p.1 - p.2)) then (p.1 - p.2, p.2)
    else (p.1, 1 / (1 + 1 / p.2))

/-- Definitional unfolding of `lubStep`. -/
theorem lubStep_def (B : Set HMCReal) (p : ℚ × ℚ) :
    lubStep B p = by
      classical
      exact if IsWeakUpperBound B (ratEmbed (p.1 - p.2)) then (p.1 - p.2, p.2)
        else (p.1, 1 / (1 + 1 / p.2)) := rfl

private lemma lubStep_of_yes {B : Set HMCReal} {p : ℚ × ℚ}
    (h : IsWeakUpperBound B (ratEmbed (p.1 - p.2))) : lubStep B p = (p.1 - p.2, p.2) := by
  classical
  rw [lubStep_def]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

private lemma lubStep_of_no {B : Set HMCReal} {p : ℚ × ℚ}
    (h : ¬ IsWeakUpperBound B (ratEmbed (p.1 - p.2))) :
    lubStep B p = (p.1, 1 / (1 + 1 / p.2)) := by
  classical
  rw [lubStep_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Zero-based iterate of Klazar's four-command procedure starting from `((m : ℚ), 1)`. -/
noncomputable def lubProcNat (B : Set HMCReal) (m : ℕ+) : ℕ → ℚ × ℚ
  | 0 => ((m : ℚ), 1)
  | k + 1 => lubStep B (lubProcNat B m k)

/-- Definitional base equation for `lubProcNat`. -/
theorem lubProcNat_zero (B : Set HMCReal) (m : ℕ+) : lubProcNat B m 0 = ((m : ℚ), 1) := rfl

/-- Definitional successor equation for `lubProcNat`. -/
theorem lubProcNat_succ (B : Set HMCReal) (m : ℕ+) (k : ℕ) :
    lubProcNat B m (k + 1) = lubStep B (lubProcNat B m k) := rfl

/-- The `ℕ+`-indexed upper-approximation sequence `(aₙ')` of Klazar's LUB procedure. -/
noncomputable def lubSeqA (B : Set HMCReal) (m : ℕ+) (n : ℕ+) : ℚ :=
  (lubProcNat B m (n.val - 1)).1

/-- The `ℕ+`-indexed step-size sequence `(bₙ)` of Klazar's LUB procedure. -/
noncomputable def lubSeqB (B : Set HMCReal) (m : ℕ+) (n : ℕ+) : ℚ :=
  (lubProcNat B m (n.val - 1)).2

/-- Initial value of `lubSeqA` (Command 1). -/
theorem lubSeqA_one (B : Set HMCReal) (m : ℕ+) : lubSeqA B m 1 = (m : ℚ) := rfl

/-- Initial value of `lubSeqB` (Command 1). -/
theorem lubSeqB_one (B : Set HMCReal) (m : ℕ+) : lubSeqB B m 1 = 1 := rfl

private lemma pnat_add_one_val_sub_one (n : ℕ+) : (n + 1 : ℕ+).val - 1 = (n.val - 1) + 1 := by
  have hn : 1 ≤ n.val := n.pos
  change (n.val + 1) - 1 = (n.val - 1) + 1
  omega

/-- Update of `lubSeqA` on a YES branch (Command 3). -/
theorem lubSeqA_add_one_of_yes {B : Set HMCReal} {m n : ℕ+}
    (h : IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n))) :
    lubSeqA B m (n + 1) = lubSeqA B m n - lubSeqB B m n := by
  simp only [lubSeqA, lubSeqB, pnat_add_one_val_sub_one, lubProcNat_succ] at h ⊢
  rw [lubStep_of_yes h]

/-- Update of `lubSeqB` on a YES branch (Command 3). -/
theorem lubSeqB_add_one_of_yes {B : Set HMCReal} {m n : ℕ+}
    (h : IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n))) :
    lubSeqB B m (n + 1) = lubSeqB B m n := by
  simp only [lubSeqA, lubSeqB, pnat_add_one_val_sub_one, lubProcNat_succ] at h ⊢
  rw [lubStep_of_yes h]

/-- Update of `lubSeqA` on a NO branch (Command 4). -/
theorem lubSeqA_add_one_of_no {B : Set HMCReal} {m n : ℕ+}
    (h : ¬ IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n))) :
    lubSeqA B m (n + 1) = lubSeqA B m n := by
  simp only [lubSeqA, lubSeqB, pnat_add_one_val_sub_one, lubProcNat_succ] at h ⊢
  rw [lubStep_of_no h]

/-- Update of `lubSeqB` on a NO branch (Command 4). -/
theorem lubSeqB_add_one_of_no {B : Set HMCReal} {m n : ℕ+}
    (h : ¬ IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n))) :
    lubSeqB B m (n + 1) = 1 / (1 + 1 / lubSeqB B m n) := by
  simp only [lubSeqA, lubSeqB, pnat_add_one_val_sub_one, lubProcNat_succ] at h ⊢
  rw [lubStep_of_no h]

/-- Zero-based count of NO branches executed strictly before step `k : ℕ`. -/
noncomputable def lubNoCountNat (B : Set HMCReal) (m : ℕ+) : ℕ → ℕ
  | 0 => 0
  | k + 1 => by
    classical
    exact if IsWeakUpperBound B
        (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))
      then lubNoCountNat B m k
      else lubNoCountNat B m k + 1

/-- Number of NO branches (Command 4 executions) performed strictly before step `n : ℕ+`. -/
noncomputable def lubNoCount (B : Set HMCReal) (m : ℕ+) (n : ℕ+) : ℕ :=
  lubNoCountNat B m (n.val - 1)

/-- At the initial step `n = 1`, zero NO branches have occurred. -/
theorem lubNoCount_one (B : Set HMCReal) (m : ℕ+) : lubNoCount B m 1 = 0 := rfl

private lemma lubNoCountNat_succ (B : Set HMCReal) (m : ℕ+) (k : ℕ) :
    lubNoCountNat B m (k + 1) = by
      classical
      exact if IsWeakUpperBound B
          (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))
        then lubNoCountNat B m k
        else lubNoCountNat B m k + 1 := rfl

private lemma lubNoCountNat_succ_of_yes {B : Set HMCReal} {m : ℕ+} {k : ℕ}
    (h : IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))) :
    lubNoCountNat B m (k + 1) = lubNoCountNat B m k := by
  classical
  rw [lubNoCountNat_succ]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

private lemma lubNoCountNat_succ_of_no {B : Set HMCReal} {m : ℕ+} {k : ℕ}
    (h : ¬ IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))) :
    lubNoCountNat B m (k + 1) = lubNoCountNat B m k + 1 := by
  classical
  rw [lubNoCountNat_succ]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- `lubNoCount` stays unchanged across a YES branch. -/
theorem lubNoCount_add_one_of_yes {B : Set HMCReal} {m n : ℕ+}
    (h : IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n))) :
    lubNoCount B m (n + 1) = lubNoCount B m n := by
  simp only [lubNoCount, lubSeqA, lubSeqB, pnat_add_one_val_sub_one] at h ⊢
  exact lubNoCountNat_succ_of_yes h

/-- `lubNoCount` increments by `1` across a NO branch. -/
theorem lubNoCount_add_one_of_no {B : Set HMCReal} {m n : ℕ+}
    (h : ¬ IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n))) :
    lubNoCount B m (n + 1) = lubNoCount B m n + 1 := by
  simp only [lubNoCount, lubSeqA, lubSeqB, pnat_add_one_val_sub_one] at h ⊢
  exact lubNoCountNat_succ_of_no h

private lemma lubNoCountNat_mono (B : Set HMCReal) (m : ℕ+) : Monotone (lubNoCountNat B m) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases h : IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))
  · rw [lubNoCountNat_succ_of_yes h]
  · rw [lubNoCountNat_succ_of_no h]; omega

/-- `lubNoCount B m` is monotone in the step index. -/
theorem lubNoCount_mono (B : Set HMCReal) (m : ℕ+) : Monotone (lubNoCount B m) := by
  intro i j hij
  exact lubNoCountNat_mono B m (Nat.sub_le_sub_right hij 1)

private lemma lubProcNat_snd_eq (B : Set HMCReal) (m : ℕ+) (k : ℕ) :
    (lubProcNat B m k).2 = 1 / ((lubNoCountNat B m k + 1 : ℕ) : ℚ) := by
  induction k with
  | zero => simp [lubProcNat_zero, lubNoCountNat]
  | succ k ih =>
    rw [lubProcNat_succ]
    by_cases h : IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))
    · rw [lubStep_of_yes h, lubNoCountNat_succ_of_yes h, ih]
    · rw [lubStep_of_no h, lubNoCountNat_succ_of_no h, ih]
      have hkpos : ((lubNoCountNat B m k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hsucc : ((lubNoCountNat B m k + 1 + 1 : ℕ) : ℚ) =
          ((lubNoCountNat B m k + 1 : ℕ) : ℚ) + 1 := by
        push_cast; ring
      rw [hsucc]
      field_simp
      ring

/-- At every step `n : ℕ+`, `lubSeqB B m n = 1 / (lubNoCount B m n + 1)`. -/
theorem lubSeqB_eq_one_div_succ_noCount (B : Set HMCReal) (m n : ℕ+) :
    lubSeqB B m n = 1 / ((lubNoCount B m n + 1 : ℕ) : ℚ) :=
  lubProcNat_snd_eq B m (n.val - 1)

/-- The step size `lubSeqB B m n` is strictly positive for all `n : ℕ+`. -/
theorem lubSeqB_pos (B : Set HMCReal) (m n : ℕ+) : 0 < lubSeqB B m n := by
  rw [lubSeqB_eq_one_div_succ_noCount]
  positivity

/-- The step-size sequence `lubSeqB B m` is antitone (non-increasing). -/
theorem lubSeqB_antitone (B : Set HMCReal) (m : ℕ+) : Antitone (lubSeqB B m) := by
  intro i j hij
  rw [lubSeqB_eq_one_div_succ_noCount, lubSeqB_eq_one_div_succ_noCount]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : lubNoCount B m i ≤ lubNoCount B m j := lubNoCount_mono B m hij
  exact_mod_cast Nat.succ_le_succ hle

/-- The sequence `lubSeqA B m` is antitone (non-increasing). -/
theorem lubSeqA_antitone (B : Set HMCReal) (m : ℕ+) : Antitone (lubSeqA B m) := by
  have hnat : Antitone (fun k ↦ (lubProcNat B m k).1) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [lubProcNat_succ]
    by_cases h : IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))
    · rw [lubStep_of_yes h]
      have hb : 0 < (lubProcNat B m k).2 := by
        rw [lubProcNat_snd_eq]; positivity
      linarith
    · rw [lubStep_of_no h]
  intro i j hij
  exact hnat (Nat.sub_le_sub_right hij 1)

/-- Every iterate `ratEmbed (lubSeqA B m n)` remains a weak upper bound of `B`, provided
`ratEmbed m` is a weak upper bound of `B`. -/
theorem isWeakUpperBound_ratEmbed_lubSeqA {B : Set HMCReal} {m : ℕ+}
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) (n : ℕ+) :
    IsWeakUpperBound B (ratEmbed (lubSeqA B m n)) := by
  have hnat : ∀ k : ℕ, IsWeakUpperBound B (ratEmbed (lubProcNat B m k).1) := by
    intro k
    induction k with
    | zero => simpa only [lubProcNat_zero] using hm
    | succ k ih =>
      rw [lubProcNat_succ]
      by_cases h : IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2))
      · rwa [lubStep_of_yes h]
      · rwa [lubStep_of_no h]
  exact hnat (n.val - 1)

private lemma lubProcNat_all_yes_from {B : Set HMCReal} {m : ℕ+} {k₀ : ℕ}
    (hyes : ∀ k ≥ k₀, IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2)))
    (t : ℕ) :
    (lubProcNat B m (k₀ + t)).1 = (lubProcNat B m k₀).1 - (t : ℚ) * (lubProcNat B m k₀).2 ∧
      (lubProcNat B m (k₀ + t)).2 = (lubProcNat B m k₀).2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := hyes (k₀ + t) (Nat.le_add_right k₀ t)
    have hadd : k₀ + (t + 1) = (k₀ + t) + 1 := by omega
    rw [hadd, lubProcNat_succ, lubStep_of_yes hstep, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    push_cast
    ring

/-- When `B` is nonempty and bounded above by `ratEmbed m`, Command 4 (the NO branch) occurs
infinitely many times. -/
theorem infinite_no_steps {B : Set HMCReal} {m : ℕ+} (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) (N : ℕ+) :
    ∃ n ≥ N, ¬ IsWeakUpperBound B (ratEmbed (lubSeqA B m n - lubSeqB B m n)) := by
  by_contra hnone
  push Not at hnone
  have hyes : ∀ k ≥ N.val - 1,
      IsWeakUpperBound B (ratEmbed ((lubProcNat B m k).1 - (lubProcNat B m k).2)) := by
    intro k hk
    let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hn : N ≤ n := by
      change N.val ≤ k + 1
      have := N.pos
      omega
    simpa [lubSeqA, lubSeqB, n] using hnone n hn
  obtain ⟨b, hbB⟩ := hB
  obtain ⟨l, hl⟩ := exists_pnat_neg_ratEmbed_lt b
  have hb_pos : 0 < (lubProcNat B m (N.val - 1)).2 := by
    rw [lubProcNat_snd_eq]; positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (((lubProcNat B m (N.val - 1)).1 + (l : ℚ)) /
    (lubProcNat B m (N.val - 1)).2)
  have hmul : (lubProcNat B m (N.val - 1)).1 + (l : ℚ) <
      (t : ℚ) * (lubProcNat B m (N.val - 1)).2 :=
    (div_lt_iff₀ hb_pos).mp ht
  let n : ℕ+ := ⟨(N.val - 1) + t + 1, Nat.succ_pos _⟩
  have hval := (lubProcNat_all_yes_from hyes t).1
  have hseqA : lubSeqA B m n < -(l : ℚ) := by
    change (lubProcNat B m ((N.val - 1) + t)).1 < -(l : ℚ)
    rw [hval]
    linarith
  have hub : b ≤ ratEmbed (lubSeqA B m n) := isWeakUpperBound_ratEmbed_lubSeqA hm n b hbB
  have hlt : ratEmbed (-(l : ℚ)) < ratEmbed (lubSeqA B m n) := lt_of_lt_of_le hl hub
  have hq : -(l : ℚ) < lubSeqA B m n := ratEmbed_lt_iff.mp hlt
  linarith

private lemma exists_k_lubNoCountNat_ge {B : Set HMCReal} {m : ℕ+} (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) :
    ∀ t : ℕ, ∃ k : ℕ, t ≤ lubNoCountNat B m k := by
  intro t
  induction t with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih
    let N : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    obtain ⟨n, hnN, hno⟩ := infinite_no_steps hB hm N
    have hkn : k ≤ n.val - 1 := by
      have : k + 1 ≤ n.val := hnN
      omega
    have hk_le : t ≤ lubNoCountNat B m (n.val - 1) :=
      hk.trans (lubNoCountNat_mono B m hkn)
    have hno' : ¬ IsWeakUpperBound B
        (ratEmbed ((lubProcNat B m (n.val - 1)).1 - (lubProcNat B m (n.val - 1)).2)) := hno
    refine ⟨(n.val - 1) + 1, ?_⟩
    rw [lubNoCountNat_succ_of_no hno']
    omega

/-- For every `i : ℕ+`, there exists a NO-step index `mᵢ : ℕ+` at which `lubSeqB B m mᵢ = 1 / i`
and `ratEmbed (lubSeqA B m mᵢ - 1 / i)` is not a weak upper bound of `B`. -/
theorem exists_step_lubSeqB_eq_one_div {B : Set HMCReal} {m : ℕ+} (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) (i : ℕ+) :
    ∃ mᵢ : ℕ+, lubSeqB B m mᵢ = 1 / (i : ℚ) ∧
      ¬ IsWeakUpperBound B (ratEmbed (lubSeqA B m mᵢ - 1 / (i : ℚ))) := by
  classical
  have hex : ∃ k : ℕ, i.val ≤ lubNoCountNat B m k := exists_k_lubNoCountNat_ge hB hm i.val
  let k₁ : ℕ := Nat.find hex
  have hk₁_ge : i.val ≤ lubNoCountNat B m k₁ := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    have hzero : i.val ≤ lubNoCountNat B m 0 := hk0 ▸ hk₁_ge
    have hipos : 1 ≤ i.val := i.pos
    change i.val ≤ 0 at hzero
    omega
  let k₀ : ℕ := k₁ - 1
  have hk₁_eq : k₁ = k₀ + 1 := (Nat.sub_add_cancel hk₁_pos).symm
  have hk₀_lt : lubNoCountNat B m k₀ < i.val :=
    Nat.lt_of_not_le (Nat.find_min hex (Nat.sub_lt hk₁_pos Nat.zero_lt_one))
  have hno : ¬ IsWeakUpperBound B
      (ratEmbed ((lubProcNat B m k₀).1 - (lubProcNat B m k₀).2)) := by
    intro hyes
    have heq := lubNoCountNat_succ_of_yes hyes
    rw [← hk₁_eq] at heq
    omega
  have hk₀_succ : lubNoCountNat B m (k₀ + 1) = lubNoCountNat B m k₀ + 1 :=
    lubNoCountNat_succ_of_no hno
  have hk₀_eq : lubNoCountNat B m k₀ = i.val - 1 := by
    rw [← hk₁_eq] at hk₀_succ
    omega
  let mᵢ : ℕ+ := ⟨k₀ + 1, Nat.succ_pos k₀⟩
  have hcount : lubNoCount B m mᵢ = i.val - 1 := hk₀_eq
  have hb_eq : lubSeqB B m mᵢ = 1 / (i : ℚ) := by
    rw [lubSeqB_eq_one_div_succ_noCount, hcount]
    have hi : i.val - 1 + 1 = i.val := Nat.sub_add_cancel i.pos
    rw [hi]
  refine ⟨mᵢ, hb_eq, ?_⟩
  have hk₀_idx : mᵢ.val - 1 = k₀ := Nat.add_sub_cancel k₀ 1
  have ha_eq : (lubProcNat B m k₀).1 = lubSeqA B m mᵢ := by
    change (lubProcNat B m k₀).1 = (lubProcNat B m (mᵢ.val - 1)).1
    rw [hk₀_idx]
  have hb_eq' : (lubProcNat B m k₀).2 = 1 / (i : ℚ) := by
    rw [← hk₀_idx]
    exact hb_eq
  rw [← ha_eq, ← hb_eq']
  exact hno

/-- The step-size sequence `lubSeqB B m` converges to `0` whenever `B` is nonempty and bounded
above by `ratEmbed m`. -/
theorem lubSeqB_tendsto_zero {B : Set HMCReal} {m : ℕ+} (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) :
    ∀ k : ℕ+, ∃ n₀ : ℕ+, ∀ n ≥ n₀, |lubSeqB B m n| ≤ 1 / (k : ℚ) := by
  intro k
  obtain ⟨n₀, hn₀, _⟩ := exists_step_lubSeqB_eq_one_div hB hm k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hpos := lubSeqB_pos B m n
  have hanti := lubSeqB_antitone B m hn
  rw [abs_of_pos hpos]
  exact hanti.trans_eq hn₀

/-- The sequence `lubSeqA B m` generated by Klazar's procedure is a rational Cauchy sequence. -/
theorem isRationalCauchy_lubSeqA {B : Set HMCReal} {m : ℕ+} (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) : IsRationalCauchy (lubSeqA B m) := by
  rw [isRationalCauchy_iff]
  intro k
  obtain ⟨mₖ, _, hno⟩ := exists_step_lubSeqB_eq_one_div hB hm k
  rw [isWeakUpperBound_iff] at hno
  push Not at hno
  obtain ⟨b', hb'B, hnotle⟩ := hno
  have hlt : ratEmbed (lubSeqA B m mₖ - 1 / (k : ℚ)) < b' := HMCReal.not_le_iff_lt.mp hnotle
  have hband : ∀ n ≥ mₖ,
      lubSeqA B m mₖ - 1 / (k : ℚ) < lubSeqA B m n ∧ lubSeqA B m n ≤ lubSeqA B m mₖ := by
    intro n hn
    have hub : b' ≤ ratEmbed (lubSeqA B m n) := isWeakUpperBound_ratEmbed_lubSeqA hm n b' hb'B
    have hlow : lubSeqA B m mₖ - 1 / (k : ℚ) < lubSeqA B m n :=
      ratEmbed_lt_iff.mp (lt_of_lt_of_le hlt hub)
    exact ⟨hlow, lubSeqA_antitone B m hn⟩
  refine ⟨mₖ, fun u hu v hv ↦ ?_⟩
  obtain ⟨hu_low, hu_high⟩ := hband u hu
  obtain ⟨hv_low, hv_high⟩ := hband v hv
  rw [abs_le]
  constructor <;> linarith

/-- The HMC real number constructed by Klazar's four-command procedure from `B` and an integer
upper bound `m : ℕ+`. -/
noncomputable def constructedLUB (B : Set HMCReal) (m : ℕ+) (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) : HMCReal where
  seq := lubSeqA B m
  isCauchy := by exact isRationalCauchy_lubSeqA hB hm

/-- Sequence entries of `constructedLUB` equal `lubSeqA`. -/
@[simp]
theorem constructedLUB_seq (B : Set HMCReal) (m : ℕ+) (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) (n : ℕ+) :
    (constructedLUB B m hB hm).seq n = lubSeqA B m n := rfl

/-- Klazar's constructed sequence `constructedLUB B m hB hm` is a weak least upper bound of `B`,
proved directly on `HMCReal`. -/
theorem isWeakLUB_constructedLUB {B : Set HMCReal} {m : ℕ+} (hB : B.Nonempty)
    (hm : IsWeakUpperBound B (ratEmbed (m : ℚ))) :
    IsWeakLUB B (constructedLUB B m hB hm) := by
  let s : HMCReal := constructedLUB B m hB hm
  refine ⟨?_, ?_⟩
  · intro b hbB
    by_contra hnot
    have hlt : s < b := HMCReal.not_le_iff_lt.mp hnot
    obtain ⟨k, n₀, hn₀⟩ := (HMCReal.lt_def s b).mp hlt
    obtain ⟨n₁, hn₁⟩ := (isRationalCauchy_iff.mp s.isCauchy) (2 * k)
    let N : ℕ+ := max n₀ n₁
    have hN_lt : ratEmbed (s.seq N) < b := by
      refine (HMCReal.lt_def (ratEmbed (s.seq N)) b).mpr ⟨2 * k, N, fun n hn ↦ ?_⟩
      have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
      have hN1 : n₁ ≤ N := le_max_right _ _
      have hdiff : s.seq N - s.seq n ≤ 1 / ((2 * k : ℕ+) : ℚ) :=
        (abs_le.mp (hn₁ N hN1 n hn1)).2
      have hbn : s.seq n < b.seq n - 1 / (k : ℚ) := hn₀ n hn0
      have htwo := pnat_two_mul_one_div_add k
      simp only [ratEmbed_seq]
      linarith
    have hub : b ≤ ratEmbed (s.seq N) := by
      simpa only [s, constructedLUB_seq] using isWeakUpperBound_ratEmbed_lubSeqA hm N b hbB
    exact (lt_iff_le_not_ge.mp (lt_of_lt_of_le hN_lt hub)).2 le_rfl
  · intro c hc
    obtain ⟨k, n₀, hn₀⟩ := (HMCReal.lt_def c s).mp hc
    obtain ⟨mₖ, _, hno⟩ := exists_step_lubSeqB_eq_one_div hB hm k
    rw [isWeakUpperBound_iff] at hno
    push Not at hno
    obtain ⟨b', hb'B, hnotle⟩ := hno
    have hb'_lt : ratEmbed (lubSeqA B m mₖ - 1 / (k : ℚ)) < b' := HMCReal.not_le_iff_lt.mp hnotle
    obtain ⟨lₖ, nₖ', hnₖ'⟩ :=
      (HMCReal.lt_def (ratEmbed (lubSeqA B m mₖ - 1 / (k : ℚ))) b').mp hb'_lt
    refine ⟨b', hb'B, (HMCReal.lt_def c b').mpr ⟨lₖ, max n₀ (max mₖ nₖ'), fun n hn ↦ ?_⟩⟩
    have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnm : mₖ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnk : nₖ' ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h1 : c.seq n < lubSeqA B m n - 1 / (k : ℚ) := by
      simpa only [s, constructedLUB_seq] using hn₀ n hn0
    have h2 : lubSeqA B m n ≤ lubSeqA B m mₖ := lubSeqA_antitone B m hnm
    have h3 : lubSeqA B m mₖ - 1 / (k : ℚ) < b'.seq n - 1 / (lₖ : ℚ) := by
      simpa only [ratEmbed_seq] using hnₖ' n hnk
    linarith

end InductiveLUBProcedure

/-! ### Part 3: Weak Least Upper Bound Property and Irrationality of `√2` in `HMCReal` -/

section WeakLUBPAndSqrtTwo

/-- Every nonempty weakly bounded-above subset `B` of `HMCReal` has a `≈`-unique weak least upper
bound `a' : HMCReal`. -/
theorem hmcReal_weak_lubp {B : Set HMCReal} (hB : B.Nonempty)
    (hBdd : ∃ a : HMCReal, ∀ b ∈ B, b ≤ a) :
    ∃ a' : HMCReal, (∀ b ∈ B, b ≤ a') ∧ (∀ c : HMCReal, c < a' → ∃ b ∈ B, c < b) ∧
      (∀ a'' : HMCReal, ((∀ b ∈ B, b ≤ a'') ∧ (∀ c : HMCReal, c < a'' → ∃ b ∈ B, c < b)) ↔
        (a'' ≈ a')) := by
  obtain ⟨a, ha⟩ := hBdd
  obtain ⟨m, hm⟩ := exists_pnat_isWeakUpperBound (isWeakUpperBound_iff.mpr ha)
  let a' : HMCReal := constructedLUB B m hB hm
  have ha' : IsWeakLUB B a' := isWeakLUB_constructedLUB hB hm
  refine ⟨a', ha'.1, ha'.2, fun a'' ↦ ?_⟩
  exact ⟨fun ha'' ↦ isWeakLUB_equiv_of_isWeakLUB ha'' ha',
    fun heqv ↦ (IsWeakLUB.congr_right heqv).mpr ha'⟩

/-- The set `{b : HMCReal | b ^ 2 < ratEmbed 2}` inside `HMCReal`. -/
def hmcSqLtTwo : Set HMCReal := {b : HMCReal | b ^ 2 < ratEmbed 2}

/-- Definitional unfolding of `hmcSqLtTwo`. -/
theorem hmcSqLtTwo_def : hmcSqLtTwo = {b : HMCReal | b ^ 2 < ratEmbed 2} := rfl

/-- Membership characterization for `hmcSqLtTwo`. -/
@[simp, grind =]
theorem mem_hmcSqLtTwo_iff {b : HMCReal} : b ∈ hmcSqLtTwo ↔ b ^ 2 < ratEmbed 2 := Iff.rfl

/-- `hmcSqLtTwo` is nonempty (`1 ∈ hmcSqLtTwo`). -/
theorem hmcSqLtTwo_nonempty : hmcSqLtTwo.Nonempty := by
  refine ⟨1, ?_⟩
  rw [mem_hmcSqLtTwo_iff]
  have h1 : (1 : HMCReal) ^ 2 = ratEmbed 1 := by
    rw [one_pow, ratEmbed_one]
  rw [h1, ratEmbed_lt_iff]
  norm_num

/-- `ratEmbed 2` is a weak upper bound of `hmcSqLtTwo`. -/
theorem isWeakUpperBound_hmcSqLtTwo_two : IsWeakUpperBound hmcSqLtTwo (ratEmbed 2) := by
  intro b hb
  rw [mem_hmcSqLtTwo_iff] at hb
  by_contra hnot
  have h2b : ratEmbed 2 < b := HMCReal.not_le_iff_lt.mp hnot
  have h02 : (0 : HMCReal) < ratEmbed 2 := by
    rw [← ratEmbed_zero, ratEmbed_lt_iff]; norm_num
  have h0b : (0 : HMCReal) < b := lt_trans h02 h2b
  have hmul1 : ratEmbed 2 * ratEmbed 2 < b * ratEmbed 2 :=
    mul_lt_mul_of_pos_right_hmc h2b h02
  have hmul2 : b * ratEmbed 2 < b * b :=
    mul_lt_mul_of_pos_left_hmc h2b h0b
  have h4_lt : ratEmbed 2 * ratEmbed 2 < b ^ 2 := by
    simpa only [pow_two] using lt_trans hmul1 hmul2
  have h2_lt_4 : ratEmbed 2 < ratEmbed 2 * ratEmbed 2 := by
    rw [← ratEmbed_mul, ratEmbed_lt_iff]; norm_num
  exact (lt_iff_le_not_ge.mp (lt_trans h2_lt_4 h4_lt)).2 (le_of_lt hb)

/-- The canonical HMC real square root of `2`, constructed via Klazar's LUB procedure on
`hmcSqLtTwo`. -/
noncomputable def hmcSqrtTwo : HMCReal :=
  constructedLUB hmcSqLtTwo 2 hmcSqLtTwo_nonempty (by
    change IsWeakUpperBound hmcSqLtTwo (ratEmbed ((2 : ℕ) : ℚ))
    simpa using isWeakUpperBound_hmcSqLtTwo_two)

/-- `hmcSqrtTwo` is a weak least upper bound of `hmcSqLtTwo`. -/
theorem isWeakLUB_hmcSqrtTwo : IsWeakLUB hmcSqLtTwo hmcSqrtTwo :=
  isWeakLUB_constructedLUB hmcSqLtTwo_nonempty _

/-- `hmcSqrtTwo` is strictly positive (`0 < hmcSqrtTwo`). -/
theorem hmcSqrtTwo_pos : (0 : HMCReal) < hmcSqrtTwo := by
  have h1_mem : (1 : HMCReal) ∈ hmcSqLtTwo := by
    rw [mem_hmcSqLtTwo_iff, one_pow, ← ratEmbed_one, ratEmbed_lt_iff]; norm_num
  have h1_le : (1 : HMCReal) ≤ hmcSqrtTwo := isWeakLUB_hmcSqrtTwo.1 1 h1_mem
  exact lt_of_lt_of_le HMCReal.zero_lt_one h1_le

private lemma hmcSqrtTwo_le_two : hmcSqrtTwo ≤ ratEmbed 2 := by
  by_contra hnot
  have hlt : ratEmbed 2 < hmcSqrtTwo := HMCReal.not_le_iff_lt.mp hnot
  obtain ⟨b, hb, h2b⟩ := isWeakLUB_hmcSqrtTwo.2 (ratEmbed 2) hlt
  have hb2 : b ≤ ratEmbed 2 := isWeakUpperBound_hmcSqLtTwo_two b hb
  exact (lt_iff_le_not_ge.mp (lt_of_lt_of_le h2b hb2)).2 le_rfl

private lemma add_ratEmbed_sq_le {x : HMCReal} (hx2 : x ≤ ratEmbed 2) (d : ℕ+) :
    (x + ratEmbed (1 / ((5 * d : ℕ+) : ℚ))) ^ 2 ≤ x ^ 2 + ratEmbed (1 / (d : ℚ)) := by
  let δ : ℚ := 1 / ((5 * d : ℕ+) : ℚ)
  have hδ_pos : 0 < δ := pnat_one_div_pos (5 * d)
  have hδ_le_one : δ ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (5 * d).pos
  have hδ_sq : δ * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hδ_le_one
  have h2δ_nonneg : (0 : HMCReal) ≤ ratEmbed (2 * δ) := by
    rw [← ratEmbed_zero, ratEmbed_le_iff]; positivity
  have hmid : ratEmbed (2 * δ) * x ≤ ratEmbed (4 * δ) := by
    calc ratEmbed (2 * δ) * x ≤ ratEmbed (2 * δ) * ratEmbed 2 :=
          mul_le_mul_of_nonneg_left_hmc hx2 h2δ_nonneg
      _ = ratEmbed (4 * δ) := by rw [← ratEmbed_mul]; ring_nf
  have htail : ratEmbed (δ * δ) ≤ ratEmbed δ := ratEmbed_le_iff.mpr hδ_sq
  have hsum : ratEmbed (2 * δ) * x + ratEmbed (δ * δ) ≤ ratEmbed (1 / (d : ℚ)) := by
    have h5 : ratEmbed (4 * δ) + ratEmbed δ = ratEmbed (1 / (d : ℚ)) := by
      rw [← ratEmbed_add]
      congr 1
      change 4 * (1 / ((5 * d : ℕ+) : ℚ)) + 1 / ((5 * d : ℕ+) : ℚ) = 1 / (d : ℚ)
      rw [pnat_cast_mul_rat]
      have hd : (d : ℚ) ≠ 0 := pnat_cast_rat_ne_zero d
      change 4 * (1 / ((5 : ℚ) * (d : ℚ))) + 1 / ((5 : ℚ) * (d : ℚ)) = 1 / (d : ℚ)
      field_simp
      ring
    exact (HMCReal.add_le_add hmid htail).trans_eq h5
  have hexpand : (x + ratEmbed δ) ^ 2 = x ^ 2 + (ratEmbed (2 * δ) * x + ratEmbed (δ * δ)) := by
    have h2 : ratEmbed (2 * δ) * x = (ratEmbed 2 * ratEmbed δ) * x := by
      rw [← ratEmbed_mul]
    have h2' : ratEmbed 2 = (2 : HMCReal) := by
      ext n
      rw [ratEmbed_seq]
      change (2 : ℚ) = ((2 : ℕ) : HMCReal).seq n
      rw [HMCReal.natCast_seq]
      norm_num
    have hsq : ratEmbed δ ^ 2 = ratEmbed (δ * δ) := by rw [pow_two, ratEmbed_mul]
    rw [h2, h2', ← hsq]
    ring
  rw [hexpand]
  exact HMCReal.add_le_add le_rfl hsum

/-- `hmcSqrtTwo ^ 2` is close to `ratEmbed 2`. -/
theorem hmcSqrtTwo_sq_equiv_two : hmcSqrtTwo ^ 2 ≈ ratEmbed 2 := by
  rcases IsOrderedFieldCongruent.weak_trichotomy (eqv := HMCReal.Closeness)
      (hmcSqrtTwo ^ 2) (ratEmbed 2) with hlt | hgt | heqv
  · obtain ⟨k, hk⟩ := add_rat_one_div_lt_of_lt hlt
    let δ : ℚ := 1 / ((5 * k : ℕ+) : ℚ)
    have hδ_pos : (0 : HMCReal) < ratEmbed δ := by
      rw [← ratEmbed_zero, ratEmbed_lt_iff]; exact pnat_one_div_pos (5 * k)
    have hsq_lt : (hmcSqrtTwo + ratEmbed δ) ^ 2 < ratEmbed 2 :=
      lt_of_le_of_lt (add_ratEmbed_sq_le hmcSqrtTwo_le_two k) hk
    have hle : hmcSqrtTwo + ratEmbed δ ≤ hmcSqrtTwo := isWeakLUB_hmcSqrtTwo.1 _ hsq_lt
    have hlt_s : hmcSqrtTwo < hmcSqrtTwo + ratEmbed δ := by
      simpa only [add_zero] using
        IsOrderedFieldCongruent.add_lt_add_left (eqv := HMCReal.Closeness) hmcSqrtTwo hδ_pos
    exact False.elim ((lt_iff_le_not_ge.mp hlt_s).2 hle)
  · obtain ⟨k, hk⟩ := add_rat_one_div_lt_of_lt hgt
    let δ : ℚ := 1 / ((5 * k : ℕ+) : ℚ)
    have hδ_pos : (0 : HMCReal) < ratEmbed δ := by
      rw [← ratEmbed_zero, ratEmbed_lt_iff]; exact pnat_one_div_pos (5 * k)
    have hc_lt : hmcSqrtTwo - ratEmbed δ < hmcSqrtTwo := by
      have hneg : -ratEmbed δ < (0 : HMCReal) := by
        simpa only [neg_zero] using
          (IsOrderedFieldCongruent.neg_lt_neg_iff (eqv := HMCReal.Closeness)).mpr hδ_pos
      simpa only [add_zero, sub_eq_add_neg] using
        IsOrderedFieldCongruent.add_lt_add_left (eqv := HMCReal.Closeness) hmcSqrtTwo hneg
    obtain ⟨b, hb_mem, hcb⟩ := isWeakLUB_hmcSqrtTwo.2 (hmcSqrtTwo - ratEmbed δ) hc_lt
    have hb_le2 : b ≤ ratEmbed 2 := isWeakUpperBound_hmcSqLtTwo_two b hb_mem
    have hs_lt_bδ : hmcSqrtTwo < b + ratEmbed δ := by
      have hadd := IsOrderedFieldCongruent.add_lt_add_right HMCReal.Closeness (ratEmbed δ) hcb
      simpa only [sub_add_cancel] using hadd
    have h0_lt_bδ : (0 : HMCReal) < b + ratEmbed δ := lt_trans hmcSqrtTwo_pos hs_lt_bδ
    have hs_sq_lt : hmcSqrtTwo ^ 2 < (b + ratEmbed δ) ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right_hmc hs_lt_bδ hmcSqrtTwo_pos
      have h2 := mul_lt_mul_of_pos_left_hmc hs_lt_bδ h0_lt_bδ
      simpa only [pow_two] using lt_trans h1 h2
    have hbound := add_ratEmbed_sq_le hb_le2 k
    have hlt_chain : ratEmbed 2 + ratEmbed (1 / (k : ℚ)) < b ^ 2 + ratEmbed (1 / (k : ℚ)) :=
      lt_of_lt_of_le (lt_trans hk hs_sq_lt) hbound
    have h2_lt_b2 : ratEmbed 2 < b ^ 2 := by
      have hadd := IsOrderedFieldCongruent.add_lt_add_right HMCReal.Closeness
        (-ratEmbed (1 / (k : ℚ))) hlt_chain
      simpa only [add_neg_cancel_right] using hadd
    have hb2 : b ^ 2 < ratEmbed 2 := mem_hmcSqLtTwo_iff.mp hb_mem
    exact False.elim ((lt_iff_le_not_ge.mp (lt_trans h2_lt_b2 hb2)).2 le_rfl)
  · exact heqv

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hsq
  let a : ℕ := q.num.natAbs
  let d : ℕ := q.den
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hnum_sq : (q.num : ℚ) ^ 2 = 2 * (d : ℚ) ^ 2 := by
    have h1 : ((q.num : ℚ) / (d : ℚ)) ^ 2 = 2 := by rwa [Rat.num_div_den q]
    rwa [div_pow, div_eq_iff (pow_ne_zero 2 hd0)] at h1
  have ha_sq_int : (a : ℤ) ^ 2 = 2 * (d : ℤ) ^ 2 := by
    have hint : q.num ^ 2 = 2 * (d : ℤ) ^ 2 := by exact_mod_cast hnum_sq
    dsimp [a]
    rwa [Int.natAbs_sq]
  have ha_sq : a ^ 2 = 2 * d ^ 2 := by exact_mod_cast ha_sq_int
  obtain ⟨t, ht⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨d ^ 2, ha_sq⟩
  have hd_sq : d ^ 2 = 2 * t ^ 2 := by rw [ht] at ha_sq; nlinarith
  have hdvd_d : 2 ∣ d := Nat.prime_two.dvd_of_dvd_pow ⟨t ^ 2, hd_sq⟩
  have hdvd_gcd : 2 ∣ Nat.gcd a d := Nat.dvd_gcd ⟨t, ht⟩ hdvd_d
  have hcop : Nat.gcd a d = 1 := q.reduced
  rw [hcop] at hdvd_gcd
  omega

/-- `hmcSqrtTwo` is irrational in `HMCReal`: no rational HMC real `ratEmbed q` is close to
`hmcSqrtTwo`. -/
theorem not_exists_ratEmbed_equiv_hmcSqrtTwo : ¬ ∃ q : ℚ, hmcSqrtTwo ≈ ratEmbed q := by
  rintro ⟨q, hq⟩
  have hsq : hmcSqrtTwo ^ 2 ≈ ratEmbed (q ^ 2) := (HMCReal.equiv_iff_closeness).mpr <| by
    have hq_cl := (HMCReal.equiv_iff_closeness).mp hq
    have hmul := IsOrderedFieldCongruent.mul_congr (eqv := HMCReal.Closeness) hq_cl hq_cl
    simpa only [pow_two, ratEmbed_mul] using hmul
  have heqv : ratEmbed (q ^ 2) ≈ ratEmbed 2 :=
    Setoid.trans (Setoid.symm hsq) hmcSqrtTwo_sq_equiv_two
  exact rat_sq_ne_two q (ratEmbed_equiv_iff.mp heqv)

/-- Consequently, `hmcSqLtTwo` has no weak least upper bound in `ℚ_C`. -/
theorem not_exists_isWeakLUB_hmcSqLtTwo_ratEmbed :
    ¬ ∃ q : ℚ, IsWeakLUB hmcSqLtTwo (ratEmbed q) := by
  rintro ⟨q, hq⟩
  exact not_exists_ratEmbed_equiv_hmcSqrtTwo
    ⟨q, isWeakLUB_equiv_of_isWeakLUB isWeakLUB_hmcSqrtTwo hq⟩

end WeakLUBPAndSqrtTwo

/-! ### Part 4: Zermelo–Fraenkel HMC Property vs Uncountability of `C` and `C / ~` -/

section ZermeloFraenkelCardinality

/-- Canonical encoding of an HMC real `a` as the Zermelo–Fraenkel function graph
`ratSeqGraphZF a.seq` in `ZFSet.{0}`. -/
noncomputable def hmcRealToZF (a : HMCReal) : ZFSet.{0} := ratSeqGraphZF a.seq

/-- Definitional unfolding of `hmcRealToZF`. -/
theorem hmcRealToZF_def (a : HMCReal) : hmcRealToZF a = ratSeqGraphZF a.seq := rfl

/-- The Zermelo–Fraenkel encoding `hmcRealToZF : HMCReal → ZFSet.{0}` is injective. -/
theorem hmcRealToZF_injective : Function.Injective hmcRealToZF := by
  intro a b hab
  exact HMCReal.ext (ratSeqGraphZF_injective hab)

/-- Every encoded HMC real `hmcRealToZF a` is a countably infinite Zermelo–Fraenkel set. -/
theorem isCountableInfiniteZF_hmcRealToZF (a : HMCReal) :
    IsCountableInfiniteZF (hmcRealToZF a) :=
  isCountableInfiniteZF_ratSeqGraphZF a.seq

/-- Every encoded HMC real `hmcRealToZF a` is a hereditarily at most countable (HMC)
Zermelo–Fraenkel set. -/
theorem isHMCZF_hmcRealToZF (a : HMCReal) : IsHMCZF (hmcRealToZF a) :=
  isHMCZF_ratSeqGraphZF a.seq

/-- Every encoded HMC real `hmcRealToZF a` belongs to `ZFSet.hereditarilyLt ℵ₁`. -/
theorem hmcRealToZF_mem_hereditarilyLt (a : HMCReal) :
    hmcRealToZF a ∈ ZFSet.hereditarilyLt (Cardinal.aleph 1) :=
  isHMCZF_iff_mem_hereditarilyLt.mp (isHMCZF_hmcRealToZF a)

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt Nat.lt_two_pow_self

private lemma isRationalCauchy_dyadicPerturb (f : ℕ+ → Bool) :
    IsRationalCauchy (fun n : ℕ+ ↦ if f n then 1 / (2 : ℚ) ^ (n : ℕ) else 0) := by
  rw [isRationalCauchy_iff]
  intro k
  refine ⟨2 * k, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ u : ℕ+, 2 * k ≤ u →
      0 ≤ (if f u then (1 : ℚ) / (2 : ℚ) ^ (u : ℕ) else 0) ∧
        (if f u then (1 : ℚ) / (2 : ℚ) ^ (u : ℕ) else 0) ≤ 1 / ((2 * k : ℕ+) : ℚ) := by
    intro u hu
    have hpow_le : ((u : ℕ) : ℚ) ≤ (2 : ℚ) ^ (u : ℕ) := by
      exact_mod_cast nat_le_two_pow (u : ℕ)
    have hle1 : 1 / (2 : ℚ) ^ (u : ℕ) ≤ 1 / ((u : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (pnat_cast_rat_pos u) hpow_le
    have hle2 : 1 / ((u : ℕ) : ℚ) ≤ 1 / ((2 * k : ℕ+) : ℚ) :=
      one_div_le_one_div_of_le (pnat_cast_rat_pos (2 * k)) (by exact_mod_cast hu)
    split_ifs
    · exact ⟨by positivity, hle1.trans hle2⟩
    · exact ⟨le_rfl, (pnat_one_div_pos (2 * k)).le⟩
  obtain ⟨hm0, hm_le⟩ := hbound m hm
  obtain ⟨hn0, hn_le⟩ := hbound n hn
  have htwo := pnat_two_mul_one_div_add k
  rw [abs_le]
  constructor <;> linarith

/-- Dyadic perturbation sequence `n ↦ if f n then 1 / 2 ^ n else 0` in `HMCReal`, witnessing
continuum-many distinct rational Cauchy sequences close to `0`. -/
def dyadicPerturb (f : ℕ+ → Bool) : HMCReal where
  seq n := if f n then 1 / (2 : ℚ) ^ (n : ℕ) else 0
  isCauchy := by exact isRationalCauchy_dyadicPerturb f

/-- Sequence evaluation of `dyadicPerturb`. -/
@[simp]
theorem dyadicPerturb_seq (f : ℕ+ → Bool) (n : ℕ+) :
    (dyadicPerturb f).seq n = if f n then 1 / (2 : ℚ) ^ (n : ℕ) else 0 := rfl

/-- Every dyadic perturbation `dyadicPerturb f` is close to `0 : HMCReal`. -/
theorem dyadicPerturb_equiv_zero (f : ℕ+ → Bool) : dyadicPerturb f ≈ 0 := by
  rw [HMCReal.equiv_iff_closeness, HMCReal.closeness_def]
  intro k
  refine ⟨k, fun n hn ↦ ?_⟩
  simp only [dyadicPerturb_seq, HMCReal.zero_seq, sub_zero]
  have hpow_le : ((n : ℕ) : ℚ) ≤ (2 : ℚ) ^ (n : ℕ) := by
    exact_mod_cast nat_le_two_pow (n : ℕ)
  have hle1 : 1 / (2 : ℚ) ^ (n : ℕ) ≤ 1 / ((n : ℕ) : ℚ) :=
    one_div_le_one_div_of_le (pnat_cast_rat_pos n) hpow_le
  have hle2 : 1 / ((n : ℕ) : ℚ) ≤ 1 / (k : ℚ) :=
    one_div_le_one_div_of_le (pnat_cast_rat_pos k) (by exact_mod_cast hn)
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact hle1.trans hle2
  · rw [abs_zero]
    exact (pnat_one_div_pos k).le

/-- The map `dyadicPerturb : (ℕ+ → Bool) → HMCReal` is injective. -/
theorem dyadicPerturb_injective : Function.Injective dyadicPerturb := by
  intro f g hfg
  funext n
  have hseq := congrArg (fun x : HMCReal ↦ x.seq n) hfg
  simp only [dyadicPerturb_seq] at hseq
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (n : ℕ) := by positivity
  cases hfn : f n <;> cases hgn : g n <;> simp only [hfn, hgn] at hseq
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at hseq
    exact False.elim (hpos.ne' hseq.symm)
  · simp only [Bool.false_eq_true, ↓reduceIte] at hseq
    exact False.elim (hpos.ne' hseq)
  · rfl

/-- The set `HMCReal` of all rational Cauchy sequences has cardinality equal to the continuum
`𝔠`. -/
theorem card_hmcReal_eq_continuum : Cardinal.mk HMCReal = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hrat_count : Countable ℚ := Function.Injective.countable
      (f := fun q : ℚ ↦ (q.num, q.den))
      fun _ _ h ↦ Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
    have hrat_le : Cardinal.mk ℚ ≤ Cardinal.aleph0 := @Cardinal.mk_le_aleph0 ℚ hrat_count
    have hinj : Function.Injective (HMCReal.seq : HMCReal → ℕ+ → ℚ) := fun _ _ h ↦ HMCReal.ext h
    have hle := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_pnat] at hle
    exact hle.trans ((Cardinal.power_le_power_right hrat_le).trans_eq Cardinal.aleph0_power_aleph0)
  · have hle := Cardinal.mk_le_of_injective dyadicPerturb_injective
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_bool, Cardinal.mk_pnat, Cardinal.two_power_aleph0] at hle
    exact hle

/-- The type `HMCReal` of all rational Cauchy sequences is uncountable. -/
theorem not_countable_hmcReal : ¬ Countable HMCReal := by
  intro hcount
  have hle : Cardinal.mk HMCReal ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [card_hmcReal_eq_continuum] at hle
  exact (not_lt_of_ge hle) Cardinal.aleph0_lt_continuum

/-- Every closeness equivalence class `{b : HMCReal // a ≈ b}` has cardinality `𝔠`. -/
theorem card_closenessClass_eq_continuum (a : HMCReal) :
    Cardinal.mk {b : HMCReal // a ≈ b} = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hle := Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun b ↦ a ≈ b))
    rwa [card_hmcReal_eq_continuum] at hle
  · let shift : (ℕ+ → Bool) → {b : HMCReal // a ≈ b} := fun f ↦
      ⟨a + dyadicPerturb f, by
        have hadd : a + dyadicPerturb f ≈ a + 0 := (HMCReal.equiv_iff_closeness).mpr <|
          IsOrderedFieldCongruent.add_congr (eqv := HMCReal.Closeness)
            ((HMCReal.equiv_iff_closeness).mp (Setoid.refl a))
            ((HMCReal.equiv_iff_closeness).mp (dyadicPerturb_equiv_zero f))
        rw [add_zero] at hadd
        exact Setoid.symm hadd⟩
    have hinj : Function.Injective shift := by
      intro f g hfg
      have hval : a + dyadicPerturb f = a + dyadicPerturb g := congrArg Subtype.val hfg
      exact dyadicPerturb_injective (add_left_cancel hval)
    have hle := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_bool, Cardinal.mk_pnat, Cardinal.two_power_aleph0] at hle
    exact hle

/-- Zermelo–Fraenkel encoding of the Cantorean equivalence block `[a]_~` inside `ZFSet.{0}` as
the range of `hmcRealToZF` over `{b : HMCReal // a ≈ b}`. -/
noncomputable def cantoreanBlockZF (a : HMCReal) : ZFSet.{0} :=
  ZFSet.range fun b : {b : HMCReal // a ≈ b} ↦ hmcRealToZF b.1

/-- Definitional unfolding of `cantoreanBlockZF`. -/
theorem cantoreanBlockZF_def (a : HMCReal) :
    cantoreanBlockZF a = ZFSet.range fun b : {b : HMCReal // a ≈ b} ↦ hmcRealToZF b.1 := rfl

/-- Membership characterization for `cantoreanBlockZF a`. -/
@[simp, grind =]
theorem mem_cantoreanBlockZF_iff {a : HMCReal} {z : ZFSet.{0}} :
    z ∈ cantoreanBlockZF a ↔ ∃ b : HMCReal, (a ≈ b) ∧ hmcRealToZF b = z := by
  rw [cantoreanBlockZF_def, ZFSet.mem_range]
  exact ⟨fun ⟨⟨b, hb⟩, hz⟩ ↦ ⟨b, hb, hz⟩, fun ⟨b, hb, hz⟩ ↦ ⟨⟨b, hb⟩, hz⟩⟩

/-- Every Zermelo–Fraenkel Cantorean equivalence block `cantoreanBlockZF a` has cardinality `𝔠`. -/
theorem cantoreanBlockZF_card_eq_continuum (a : HMCReal) :
    (cantoreanBlockZF a).card = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hle := Cardinal.lift_le.1 (ZFSet.lift_card_range_le.{0, 0}
      (f := fun b : {b : HMCReal // a ≈ b} ↦ hmcRealToZF b.1))
    rwa [card_closenessClass_eq_continuum] at hle
  · let emb : ULift.{1} {b : HMCReal // a ≈ b} → cantoreanBlockZF a := fun ⟨b⟩ ↦
      ⟨hmcRealToZF b.1, ZFSet.mem_range.2 ⟨b, rfl⟩⟩
    have hinj : Function.Injective emb := fun ⟨b₁⟩ ⟨b₂⟩ h ↦
      congrArg ULift.up (Subtype.ext (hmcRealToZF_injective (congrArg Subtype.val h)))
    have hmk := Cardinal.mk_le_of_injective hinj
    rw [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, card_closenessClass_eq_continuum,
      Cardinal.lift_le] at hmk
    exact hmk

/-- Every Zermelo–Fraenkel Cantorean equivalence block `cantoreanBlockZF a` is uncountable. -/
theorem isUncountableZF_cantoreanBlockZF (a : HMCReal) :
    IsUncountableZF (cantoreanBlockZF a) := by
  rw [isUncountableZF_iff, cantoreanBlockZF_card_eq_continuum]
  exact Cardinal.aleph_one_le_continuum

/-- No Zermelo–Fraenkel Cantorean equivalence block `cantoreanBlockZF a` is an HMC set. -/
theorem not_isHMCZF_cantoreanBlockZF (a : HMCReal) : ¬ IsHMCZF (cantoreanBlockZF a) := by
  intro hhmc
  have hlt : (cantoreanBlockZF a).card < Cardinal.aleph 1 :=
    isAtMostCountableZF_iff_card_lt_aleph_one.mp hhmc.isAtMostCountableZF
  have hge : Cardinal.aleph 1 ≤ (cantoreanBlockZF a).card :=
    isUncountableZF_iff.mp (isUncountableZF_cantoreanBlockZF a)
  exact (not_lt_of_ge hge) hlt

/-- Consequently, `cantoreanBlockZF a` does not belong to `ZFSet.hereditarilyLt ℵ₁`. -/
theorem cantoreanBlockZF_not_mem_hereditarilyLt (a : HMCReal) :
    cantoreanBlockZF a ∉ ZFSet.hereditarilyLt (Cardinal.aleph 1) :=
  fun hmem ↦ not_isHMCZF_cantoreanBlockZF a (isHMCZF_iff_mem_hereditarilyLt.mpr hmem)

end ZermeloFraenkelCardinality

end Papers.arxiv_2308_04474
