module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Sonnleitner, "Unlocking Your Bike
   the Easy Way", arXiv:2308.10321 (v1), https://arxiv.org/abs/2308.10321, DOI:
   https://doi.org/10.1080/00029890.2024.2346070. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10321.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interval Representation Cost and Total Variation

Proves Propositions 4 and 5 (`pro:budget`, `pro:budget-general`), the discrete Harman superlevel
counting identity (`eq:discrete-harman`), the real-coefficient lower bound used in Remark 8, and
the connection between `C(g)` and the total variation `V(g^{\mathrm{ext}})` (`eq:variation`,
`eq:budget-var`) from Mathias Sonnleitner, *Unlocking Your Bike the Easy Way*
(`arXiv:2308.10321v1`, Sections 1–3).

## Main declarations

- `maximalIntervals`: decomposes any decidable subset of `Fin m` into strictly interlaced maximal
  contiguous intervals `[a_k, b_k]` with `a_k ≤ b_k` and `b_k + 1 < a_{k+1}`.
- `unitSuperlevelMoves`, `canonicalIntervalMoves`: explicit optimal interval representations
  via superlevel decomposition of `f_+` and `f_-` (`eq:optimal-rep`).
- `sum_intPosPart_fwdDiff_le_realCost`, `sum_intPosPart_fwdDiff_le_moveSeqCost`: lower bound on
  real and integer representation costs (`eq:lower-goal`).
- `intCost_eq_sum_intPosPart`, `intCost_eq_sum_intNegPart`,
  `intCost_cast_real_eq_half_sum_abs`: Propositions 4 and 5 (`pro:budget`, `pro:budget-general`).
- `rescaledExt`, `eVariationOn_rescaledExt_eq`, `eVariationOn_rescaledExt_eq_two_mul_intCost`:
  total variation identity `V(g^{\mathrm{ext}}) = ∑_{i=0}^n |Δg(i)| = 2 C(g)` (`eq:variation`,
  `eq:budget-var`).

## Source correspondence

- `pro:budget`, `eq:pro-budget` (`UnlockingYourBikeTheEasyWay.tex:176`):
  `intCost_cast_real_eq_half_sum_abs`.
- `pro:budget-general` (`UnlockingYourBikeTheEasyWay.tex:191`): `intCost_eq_sum_intPosPart`,
  `intCost_eq_sum_intNegPart`, `intCost_cast_real_eq_half_sum_abs`.
- `eq:interlacing-ell`, `eq:discrete-harman` (`UnlockingYourBikeTheEasyWay.tex:231-252`):
  `maximalIntervals`, `moveSeqCost_unitSuperlevelMoves`.
- `eq:decomposition`, `eq:interlacing`, `eq:lower-goal`
  (`UnlockingYourBikeTheEasyWay.tex:285-325`): `sum_intPosPart_fwdDiff_le_realCost`.
- `eq:variation`, `eq:budget-var` (`UnlockingYourBikeTheEasyWay.tex:488-498`): `rescaledExt`,
  `eVariationOn_rescaledExt_eq`, `eVariationOn_rescaledExt_eq_two_mul_intCost`.
-/

namespace Papers.arxiv_2308_10321

public section

/-- Sum of positive forward jumps equals sum of negative forward jumps. -/
theorem sum_intPosPart_eq_sum_intNegPart (n : ℕ) (f : Fin n → ℤ) :
    ∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) =
      ∑ i : Fin (n + 1), intNegPart (fwdDiff n f i) := by
  have hsum := sum_fwdDiff_eq_zero n f
  have hz : ((∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) : ℕ) : ℤ) -
      ((∑ i : Fin (n + 1), intNegPart (fwdDiff n f i) : ℕ) : ℤ) = 0 := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp_rw [intPosPart_sub_intNegPart]
    exact hsum
  omega

/-- Twice the positive-jump sum equals `∑_{i=0}^n |Δf(i)|`. -/
theorem sum_abs_fwdDiff_eq_two_mul_pos (n : ℕ) (f : Fin n → ℤ) :
    ∑ i : Fin (n + 1), (fwdDiff n f i).natAbs =
      2 * ∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) := by
  have heq := sum_intPosPart_eq_sum_intNegPart n f
  have habs : ∀ i : Fin (n + 1),
      (fwdDiff n f i).natAbs = intPosPart (fwdDiff n f i) + intNegPart (fwdDiff n f i) :=
    fun i ↦ (intPosPart_add_intNegPart (fwdDiff n f i)).symm
  simp_rw [habs]
  rw [Finset.sum_add_distrib, ← heq, two_mul]

/-- Twice the negative-jump sum equals `∑_{i=0}^n |Δf(i)|`. -/
theorem sum_abs_fwdDiff_eq_two_mul_neg (n : ℕ) (f : Fin n → ℤ) :
    ∑ i : Fin (n + 1), (fwdDiff n f i).natAbs =
      2 * ∑ i : Fin (n + 1), intNegPart (fwdDiff n f i) := by
  rw [sum_abs_fwdDiff_eq_two_mul_pos, sum_intPosPart_eq_sum_intNegPart]

private def scanIntervalsAux {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    ∀ k : ℕ, k ≤ m → List (Fin m × Fin m) → Option (Fin m) → List (Fin m × Fin m)
  | 0, _, acc, openStart =>
    match openStart with
    | none => acc.reverse
    | some a =>
      if hm : 0 < m then ((a, ⟨m - 1, by omega⟩) :: acc).reverse else acc.reverse
  | k + 1, hk, acc, openStart =>
    let idx := m - (k + 1)
    have hidx : idx < m := by omega
    let j : Fin m := ⟨idx, hidx⟩
    if P j then
      let openStart' := match openStart with | none => some j | some a => some a
      scanIntervalsAux P k (by omega) acc openStart'
    else
      match openStart with
      | none => scanIntervalsAux P k (by omega) acc none
      | some a =>
        if hprev : 0 < idx then
          scanIntervalsAux P k (by omega) ((a, ⟨idx - 1, by omega⟩) :: acc) none
        else
          scanIntervalsAux P k (by omega) acc none

/-- Maximal contiguous intervals `[a_k, b_k]` partitioning `{i : Fin m | P i}`. -/
def maximalIntervals {m : ℕ} (P : Fin m → Prop) [DecidablePred P] : List (Fin m × Fin m) :=
  scanIntervalsAux P m le_rfl [] none

private theorem scanIntervalsAux_spec {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    ∀ (k : ℕ) (hk : k ≤ m) (acc : List (Fin m × Fin m)) (openStart : Option (Fin m)),
      (∀ p ∈ acc, p.1 ≤ p.2 ∧ (p.2 : ℕ) + 1 < m - k ∧
        (∀ i : Fin m, p.1 ≤ i ∧ i ≤ p.2 → P i)) →
      acc.Pairwise (fun p q ↦ (q.2 : ℕ) + 1 < (p.1 : ℕ)) →
      (∀ a, openStart = some a →
        (∀ p ∈ acc, (p.2 : ℕ) + 1 < (a : ℕ)) ∧
        (a : ℕ) < m - k ∧
        (∀ h : 0 < (a : ℕ), ¬ P ⟨(a : ℕ) - 1, by omega⟩) ∧
        (∀ i : Fin m, a ≤ i ∧ (i : ℕ) < m - k → P i)) →
      (openStart = none → ∀ h : 0 < m - k, ¬ P ⟨m - k - 1, by omega⟩) →
      (∀ i : Fin m, (i : ℕ) < m - k →
        (P i ↔ (∃ p ∈ acc, p.1 ≤ i ∧ i ≤ p.2) ∨ (∃ a, openStart = some a ∧ a ≤ i))) →
      acc.length + (match openStart with | none => 0 | some _ => 1) =
        (Finset.univ.filter (fun i : Fin m ↦
          (i : ℕ) < m - k ∧ P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩)).card →
      (∀ p ∈ scanIntervalsAux P k hk acc openStart,
        p.1 ≤ p.2 ∧ (∀ i : Fin m, p.1 ≤ i ∧ i ≤ p.2 → P i)) ∧
      (scanIntervalsAux P k hk acc openStart).Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ)) ∧
      (∀ i : Fin m, P i ↔ ∃ p ∈ scanIntervalsAux P k hk acc openStart, p.1 ≤ i ∧ i ≤ p.2) ∧
      (scanIntervalsAux P k hk acc openStart).length =
        (Finset.univ.filter (fun i : Fin m ↦
          P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩)).card := by
  intro k
  induction k with
  | zero =>
    intro hk acc openStart hacc hpw hopen _ hcov hcnt
    simp only [scanIntervalsAux]
    have hm0 : ∀ i : Fin m, (i : ℕ) < m - 0 := fun i ↦ by omega
    have hfilt_eq :
        Finset.univ.filter (fun i : Fin m ↦
          (i : ℕ) < m - 0 ∧ P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩) =
        Finset.univ.filter (fun i : Fin m ↦
          P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩) := by
      ext i
      simp
    cases openStart with
    | none =>
      refine ⟨fun p hp ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
      · obtain ⟨h1, _, h3⟩ := hacc p (List.mem_reverse.mp hp)
        exact ⟨h1, h3⟩
      · rw [List.pairwise_reverse]
        exact hpw
      · rw [hcov i (hm0 i)]
        simp only [List.mem_reverse, reduceCtorEq, false_and, exists_false, or_false]
      · simp only [List.length_reverse]
        simpa [hfilt_eq] using hcnt
    | some a =>
      obtain ⟨hp_lt_a, ha1, _, ha3⟩ := hopen a rfl
      have hm_pos : 0 < m := by omega
      let last : Fin m := ⟨m - 1, by omega⟩
      simp only [hm_pos, ↓reduceDIte, List.mem_reverse, List.mem_cons, List.pairwise_reverse,
        List.pairwise_cons, List.length_reverse, List.length_cons]
      refine ⟨?_, ?_, fun i ↦ ?_, ?_⟩
      · rintro p (rfl | hp)
        · refine ⟨Fin.le_def.mpr (by change (a : ℕ) ≤ m - 1; omega), fun i ⟨hi1, _⟩ ↦ ?_⟩
          exact ha3 i ⟨hi1, hm0 i⟩
        · obtain ⟨h1, _, h3⟩ := hacc p hp
          exact ⟨h1, h3⟩
      · exact ⟨fun q hq ↦ hp_lt_a q hq, hpw⟩
      · rw [hcov i (hm0 i)]
        simp only [Option.some.injEq, exists_eq_left']
        constructor
        · rintro (⟨p, hp, hp1, hp2⟩ | hai)
          · exact ⟨p, Or.inr hp, hp1, hp2⟩
          · exact ⟨(a, last), Or.inl rfl, hai, Fin.le_def.mpr (by change (i : ℕ) ≤ m - 1; omega)⟩
        · rintro ⟨p, rfl | hp, hp1, hp2⟩
          · exact Or.inr hp1
          · exact Or.inl ⟨p, hp, hp1, hp2⟩
      · simpa [hfilt_eq] using hcnt
  | succ k ih =>
    intro hk acc openStart hacc hpw hopen hnone hcov hcnt
    set idx := m - (k + 1)
    have hidx : idx < m := by omega
    let j : Fin m := ⟨idx, hidx⟩
    have h_step_filter :
        Finset.univ.filter (fun i : Fin m ↦
          (i : ℕ) < m - k ∧ P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩) =
        (if P j ∧ ∀ h : 0 < idx, ¬ P ⟨idx - 1, by omega⟩ then insert j else id)
          (Finset.univ.filter (fun i : Fin m ↦
            (i : ℕ) < m - (k + 1) ∧ P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩)) := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hcond
        · have hlt1 : (j : ℕ) < m - k := by change idx < m - k; omega
          simp only [Finset.mem_insert, true_or, iff_true]
          exact ⟨hlt1, hcond.1, hcond.2⟩
        · have hfalse : ¬ (P j ∧ ∀ (h : 0 < (j : ℕ)), ¬ P ⟨(j : ℕ) - 1, by omega⟩) := hcond
          simp [hfalse]
      · have hne : (i : ℕ) ≠ idx := fun h ↦ hij (Fin.ext h)
        dsimp only [idx] at hne
        split_ifs with hcond <;> simp [hij] <;> omega
    by_cases hPj : P j
    · dsimp only [scanIntervalsAux]
      simp only [j, idx] at hPj
      simp only [hPj, ↓reduceIte]
      let openStart' := match openStart with | none => some j | some a => some a
      have hopen' : ∀ a, openStart' = some a →
          (∀ p ∈ acc, (p.2 : ℕ) + 1 < (a : ℕ)) ∧
          (a : ℕ) < m - k ∧
          (∀ h : 0 < (a : ℕ), ¬ P ⟨(a : ℕ) - 1, by omega⟩) ∧
          (∀ i : Fin m, a ≤ i ∧ (i : ℕ) < m - k → P i) := by
        intro a ha
        cases openStart with
        | none =>
          dsimp [openStart'] at ha
          injection ha with ha_eq
          subst ha_eq
          refine ⟨fun p hp ↦ (hacc p hp).2.1, by change idx < m - k; omega,
            fun h0 ↦ hnone rfl (by omega), fun i ⟨hi1, hi2⟩ ↦ ?_⟩
          have hij : i = j := Fin.ext (by change (i : ℕ) = idx; have : idx ≤ (i : ℕ) := hi1; omega)
          subst hij; simp only [j, idx]; exact hPj
        | some a₀ =>
          dsimp [openStart'] at ha
          injection ha with ha_eq
          subst ha_eq
          obtain ⟨hp_lt_a, h1, h2, h3⟩ := hopen a₀ rfl
          refine ⟨hp_lt_a, by omega, h2, fun i ⟨hi1, hi2⟩ ↦ ?_⟩
          by_cases hij : (i : ℕ) = idx
          · have hij' : i = j := Fin.ext hij
            subst hij'; simp only [j, idx]; exact hPj
          · exact h3 i ⟨hi1, by omega⟩
      have hnone' : openStart' = none → ∀ h : 0 < m - k, ¬ P ⟨m - k - 1, by omega⟩ := by
        intro hn
        cases openStart <;> simp [openStart'] at hn
      have hcov' : ∀ i : Fin m, (i : ℕ) < m - k →
          (P i ↔ (∃ p ∈ acc, p.1 ≤ i ∧ i ≤ p.2) ∨ (∃ a, openStart' = some a ∧ a ≤ i)) := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          simp only [j, idx] at hPj ⊢
          simp only [hPj, true_iff]
          cases openStart with
          | none => exact Or.inr ⟨⟨m - (k + 1), hidx⟩, rfl, le_rfl⟩
          | some a₀ =>
            obtain ⟨_, ha1, _, _⟩ := hopen a₀ rfl
            exact Or.inr ⟨a₀, rfl, Fin.le_def.mpr (by change (a₀ : ℕ) ≤ m - (k + 1); omega)⟩
        · have hlt : (i : ℕ) < m - (k + 1) := by
            have hne : (i : ℕ) ≠ idx := fun h ↦ hij (Fin.ext h)
            omega
          rw [hcov i hlt]
          cases openStart with
          | none =>
            simp only [openStart', reduceCtorEq, false_and, exists_false, or_false,
              Option.some.injEq, exists_eq_left']
            refine ⟨fun h ↦ Or.inl h, ?_⟩
            rintro (h | hji)
            · exact h
            · have : idx ≤ (i : ℕ) := hji
              omega
          | some a₀ =>
            simp [openStart']
      have hcnt' : acc.length + (match openStart' with | none => 0 | some _ => 1) =
          (Finset.univ.filter (fun i : Fin m ↦
            (i : ℕ) < m - k ∧ P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩)).card := by
        rw [h_step_filter]
        cases openStart with
        | none =>
          have hstart_j : ∀ h : 0 < idx, ¬ P ⟨idx - 1, by omega⟩ := fun h0 ↦ hnone rfl (by omega)
          have hj_not_mem : j ∉ Finset.univ.filter (fun i : Fin m ↦
              (i : ℕ) < m - (k + 1) ∧ P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩) := by
            simp [j, idx]
          have hcond_j : P j ∧ ∀ h : 0 < idx, ¬ P ⟨idx - 1, by omega⟩ := by
            refine ⟨?_, hstart_j⟩
            simp only [j, idx]
            exact hPj
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond_j)),
            Finset.card_insert_of_notMem hj_not_mem, ← hcnt]
          simp [openStart']
        | some a₀ =>
          obtain ⟨_, ha1, _, ha3⟩ := hopen a₀ rfl
          have hnot_start_j : ¬ (P j ∧ ∀ h : 0 < idx, ¬ P ⟨idx - 1, by omega⟩) := by
            intro ⟨_, h0⟩
            have hpos : 0 < idx := by omega
            apply h0 hpos
            apply ha3 ⟨idx - 1, by omega⟩
            refine ⟨Fin.le_def.mpr (by change (a₀ : ℕ) ≤ idx - 1; omega),
              by change idx - 1 < m - (k + 1); omega⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_start_j h))]
          simpa [openStart'] using hcnt
      exact ih (by omega) acc openStart'
        (fun p hp ↦ let ⟨h1, h2, h3⟩ := hacc p hp; ⟨h1, by omega, h3⟩)
        hpw hopen' hnone' hcov' hcnt'
    · have hnot_start_j : ¬ (P j ∧ ∀ h : 0 < idx, ¬ P ⟨idx - 1, by omega⟩) := fun h ↦ hPj h.1
      simp only [j, idx] at hPj
      cases openStart with
      | none =>
        dsimp only [scanIntervalsAux]
        simp only [hPj, ↓reduceIte]
        have hcov' : ∀ i : Fin m, (i : ℕ) < m - k →
            (P i ↔ (∃ p ∈ acc, p.1 ≤ i ∧ i ≤ p.2) ∨
              (∃ a, (none : Option (Fin m)) = some a ∧ a ≤ i)) := by
          intro i hi
          by_cases hij : i = j
          · subst hij
            simp only [reduceCtorEq, false_and, exists_false, or_false]
            refine ⟨fun h ↦ False.elim ?_, ?_⟩
            · simp only [j, idx] at h
              exact hPj h
            · rintro ⟨p, hp, _, hp2⟩
              obtain ⟨_, h2, _⟩ := hacc p hp
              have : idx ≤ (p.2 : ℕ) := hp2
              omega
          · have hlt : (i : ℕ) < m - (k + 1) := by
              have hne : (i : ℕ) ≠ idx := fun h ↦ hij (Fin.ext h)
              omega
            exact hcov i hlt
        exact ih (by omega) acc none
          (fun p hp ↦ let ⟨h1, h2, h3⟩ := hacc p hp; ⟨h1, by omega, h3⟩)
          hpw
          (fun _ h ↦ by simp at h)
          (fun _ _ ↦ by
            have heq : (⟨m - k - 1, by omega⟩ : Fin m) = ⟨m - (k + 1), hidx⟩ :=
              Fin.ext (Nat.sub_sub m k 1).symm
            rw [heq]; exact hPj)
          hcov'
          (by
            rw [h_step_filter, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_start_j h))]
            simpa using hcnt)
      | some a =>
        obtain ⟨hp_lt_a, ha1, ha2, ha3⟩ := hopen a rfl
        have hprev : 0 < idx := by omega
        dsimp only [scanIntervalsAux]
        simp only [hPj, ↓reduceIte]
        split_ifs with h0
        swap
        · exfalso; exact h0 hprev
        let b : Fin m := ⟨idx - 1, by omega⟩
        have hacc' : ∀ p ∈ ((a, b) :: acc),
            p.1 ≤ p.2 ∧ (p.2 : ℕ) + 1 < m - k ∧ ∀ i : Fin m, p.1 ≤ i ∧ i ≤ p.2 → P i := by
          simp only [List.mem_cons]
          rintro p (hp_eq | hp)
          · rw [hp_eq]
            refine ⟨Fin.le_def.mpr (by change (a : ℕ) ≤ idx - 1; omega),
              by change idx - 1 + 1 < m - k; omega, fun i ⟨hi1, hi2⟩ ↦ ?_⟩
            apply ha3 i ⟨hi1, ?_⟩
            have hi2' : (i : ℕ) ≤ idx - 1 := hi2
            omega
          · obtain ⟨h1, h2, h3⟩ := hacc p hp
            exact ⟨h1, by omega, h3⟩
        have hpw' : ((a, b) :: acc).Pairwise (fun p q ↦ (q.2 : ℕ) + 1 < (p.1 : ℕ)) := by
          rw [List.pairwise_cons]
          exact ⟨fun q hq ↦ hp_lt_a q hq, hpw⟩
        have hcov' : ∀ i : Fin m, (i : ℕ) < m - k →
            (P i ↔ (∃ p ∈ ((a, b) :: acc), p.1 ≤ i ∧ i ≤ p.2) ∨
              (∃ a₀, (none : Option (Fin m)) = some a₀ ∧ a₀ ≤ i)) := by
          intro i hi
          by_cases hij : i = j
          · subst hij
            simp only [List.mem_cons, reduceCtorEq, false_and, exists_false, or_false]
            refine ⟨fun h ↦ False.elim (hPj h), ?_⟩
            rintro ⟨p, hp_eq | hp, _, hp2⟩
            · rw [hp_eq] at hp2
              have : idx ≤ idx - 1 := hp2
              omega
            · obtain ⟨_, h2, _⟩ := hacc p hp
              have : idx ≤ (p.2 : ℕ) := hp2
              omega
          · have hlt : (i : ℕ) < m - (k + 1) := by
              have hne : (i : ℕ) ≠ idx := fun h ↦ hij (Fin.ext h)
              omega
            rw [hcov i hlt]
            simp only [Option.some.injEq, exists_eq_left', List.mem_cons, reduceCtorEq, false_and,
              exists_false, or_false]
            constructor
            · rintro (⟨p, hp, hp1, hp2⟩ | hai)
              · exact ⟨p, Or.inr hp, hp1, hp2⟩
              · exact ⟨(a, b), Or.inl rfl, hai, Fin.le_def.mpr (by change (i : ℕ) ≤ idx - 1; omega)⟩
            · rintro ⟨p, hp_eq | hp, hp1, hp2⟩
              · rw [hp_eq] at hp1
                exact Or.inr hp1
              · exact Or.inl ⟨p, hp, hp1, hp2⟩
        exact ih (by omega) ((a, b) :: acc) none hacc' hpw' (fun _ h ↦ by simp at h)
          (fun _ _ ↦ by
            have heq : (⟨m - k - 1, by omega⟩ : Fin m) = ⟨m - (k + 1), hidx⟩ :=
              Fin.ext (Nat.sub_sub m k 1).symm
            rw [heq]; exact hPj)
          hcov'
          (by
            rw [h_step_filter, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_start_j h))]
            simpa using hcnt)

theorem maximalIntervals_spec {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    (∀ p ∈ maximalIntervals P, p.1 ≤ p.2 ∧ (∀ i : Fin m, p.1 ≤ i ∧ i ≤ p.2 → P i)) ∧
    (maximalIntervals P).Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ)) ∧
    (∀ i : Fin m, P i ↔ ∃ p ∈ maximalIntervals P, p.1 ≤ i ∧ i ≤ p.2) ∧
    (maximalIntervals P).length =
      (Finset.univ.filter (fun i : Fin m ↦
        P i ∧ ∀ h : 0 < (i : ℕ), ¬ P ⟨(i : ℕ) - 1, by omega⟩)).card := by
  dsimp [maximalIntervals]
  exact scanIntervalsAux_spec P m le_rfl [] none
    (by simp) List.Pairwise.nil (by simp) (by simp) (by intro i hi; omega)
    (by simp)

/-- Pointwise sum of indicators of `maximalIntervals P` equals `1_P`. -/
theorem sum_maximalIntervals_ind {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (i : Fin m) :
    ((maximalIntervals P).map (fun p ↦ intervalInd p.1 p.2 i)).sum =
      if P i then 1 else 0 := by
  obtain ⟨_, hpw, hcov, _⟩ := maximalIntervals_spec P
  have h_unique : ∀ (l : List (Fin m × Fin m)),
      l.Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ)) →
      (l.map (fun p ↦ intervalInd p.1 p.2 i)).sum =
        if ∃ p ∈ l, p.1 ≤ i ∧ i ≤ p.2 then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.pairwise_cons]
      rintro ⟨hp_l, hl_pw⟩
      simp only [List.map_cons, List.sum_cons, ih hl_pw, List.mem_cons]
      by_cases hpi : p.1 ≤ i ∧ i ≤ p.2
      · have hnot : ¬ ∃ q ∈ l, q.1 ≤ i ∧ i ≤ q.2 := by
          rintro ⟨q, hq, hq1, _⟩
          have hlt := hp_l q hq
          have h1 : (i : ℕ) ≤ (p.2 : ℕ) := hpi.2
          have h2 : (q.1 : ℕ) ≤ (i : ℕ) := hq1
          omega
        simp [hpi.1, hpi.2, hnot]
      · simp [hpi]
  rw [h_unique _ hpw]
  by_cases hPi : P i
  · have hex : ∃ p ∈ maximalIntervals P, p.1 ≤ i ∧ i ≤ p.2 := (hcov i).mp hPi
    simp [hPi, hex]
  · have hnex : ¬ ∃ p ∈ maximalIntervals P, p.1 ≤ i ∧ i ≤ p.2 := fun h ↦ hPi ((hcov i).mpr h)
    simp [hPi, hnex]

private def intervalsToMoves {n : ℕ} (c : ℤ) : List (Fin n × Fin n) → List (IntervalMove n)
  | [] => []
  | p :: ps =>
    if h : p.1 ≤ p.2 then
      ⟨p.1, p.2, h, c⟩ :: intervalsToMoves c ps
    else
      intervalsToMoves c ps

private theorem intervalsToMoves_of_le {n : ℕ} (c : ℤ) (ps : List (Fin n × Fin n))
    (hps : ∀ p ∈ ps, p.1 ≤ p.2) :
    (∀ i : Fin n, moveSeqEval (intervalsToMoves c ps) i =
      c * (ps.map (fun p ↦ intervalInd p.1 p.2 i)).sum) ∧
    moveSeqCost (intervalsToMoves c ps) = c.natAbs * ps.length := by
  induction ps with
  | nil => simp [intervalsToMoves]
  | cons p ps ih =>
    have hp : p.1 ≤ p.2 := hps p (List.mem_cons_self ..)
    obtain ⟨heval, hcost⟩ := ih (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))
    simp only [intervalsToMoves, hp, ↓reduceDIte, moveSeqEval_cons, List.map_cons, List.sum_cons,
      moveSeqCost_cons, List.length_cons, heval, hcost]
    constructor
    · intro i
      ring
    · ring

/-- Constructive unit-weight superlevel interval representation for nonnegative `f : Fin n → ℤ`. -/
def unitSuperlevelMoves (n : ℕ) (f : Fin n → ℤ) : List (IntervalMove n) :=
  let L := Finset.univ.sup (fun i : Fin n ↦ (f i).toNat)
  (List.range L).flatMap (fun k ↦
    intervalsToMoves 1 (maximalIntervals (fun i : Fin n ↦ (k : ℤ) + 1 ≤ f i)))

theorem representsInt_unitSuperlevelMoves {n : ℕ} {f : Fin n → ℤ} (hf : ∀ i, 0 ≤ f i) :
    RepresentsInt f (unitSuperlevelMoves n f) := by
  rw [representsInt_iff]
  intro i
  unfold unitSuperlevelMoves
  dsimp only
  set L := Finset.univ.sup (fun j : Fin n ↦ (f j).toNat)
  have hiL : (f i).toNat ≤ L := Finset.le_sup (f := fun j : Fin n ↦ (f j).toNat) (Finset.mem_univ i)
  have heval_flat : ∀ (ks : List ℤ),
      moveSeqEval (ks.flatMap (fun (k : ℤ) ↦
        intervalsToMoves 1 (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j)))) i =
      (ks.map (fun (k : ℤ) ↦ if k + 1 ≤ f i then (1 : ℤ) else 0)).sum := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons, moveSeqEval_append, ih, List.map_cons, List.sum_cons]
      congr 1
      obtain ⟨heval, _⟩ := intervalsToMoves_of_le 1
        (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j))
        (fun p hp ↦ ((maximalIntervals_spec _).1 p hp).1)
      rw [heval i, one_mul, sum_maximalIntervals_ind]
  rw [heval_flat]
  have hmap_eval :
      ((do let a ← List.range L; pure (a : ℤ)).map
        (fun (k : ℤ) ↦ if k + 1 ≤ f i then (1 : ℤ) else 0)).sum =
      ((List.range L).map (fun (k : ℕ) ↦ if (k : ℤ) + 1 ≤ f i then (1 : ℤ) else 0)).sum := by
    congr 1
    induction List.range L with
    | nil => rfl
    | cons a as ih =>
      change ((a : ℤ) :: do let x ← as; pure (x : ℤ)).map
          (fun (k : ℤ) ↦ if k + 1 ≤ f i then (1 : ℤ) else 0) = _
      rw [List.map_cons, ih]
      rfl
  rw [hmap_eval]
  have h_sum_range : ∀ M : ℕ, (f i).toNat ≤ M →
      ((List.range M).map (fun (k : ℕ) ↦ if (k : ℤ) + 1 ≤ f i then (1 : ℤ) else 0)).sum = f i := by
    intro M
    induction M with
    | zero =>
      intro h0
      have hfi0 : f i = 0 := by have := hf i; omega
      simp [hfi0]
    | succ M ih =>
      intro hM
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hle : (f i).toNat ≤ M
      · have hnot : ¬ ((M : ℤ) + 1 ≤ f i) := by
          have := hf i
          omega
        simp [ih hle, hnot]
      · have heq : (f i).toNat = M + 1 := by omega
        have hpos : (M : ℤ) + 1 ≤ f i := by
          have := hf i
          omega
        have hfi : f i = (M : ℤ) + 1 := by
          have := hf i
          omega
        have h_all : ∀ k ∈ List.range M, (k : ℤ) + 1 ≤ f i := by
          intro k hk
          rw [List.mem_range] at hk
          omega
        have h_sum_M : ((List.range M).map (fun (k : ℕ) ↦
            if (k : ℤ) + 1 ≤ f i then (1 : ℤ) else 0)).sum = (M : ℤ) := by
          clear ih hM hle heq hpos hfi
          induction M with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            have hm1 : (m : ℤ) + 1 ≤ f i := h_all m (List.mem_range.mpr (Nat.lt_succ_self m))
            rw [ihm (fun k hk ↦ h_all k
                (List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hk)))),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm1))]
            push_cast
            ring
        rw [h_sum_M, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)), hfi]
  exact (h_sum_range L hiL).symm

theorem moveSeqCost_unitSuperlevelMoves {n : ℕ} {f : Fin n → ℤ} (hf : ∀ i, 0 ≤ f i) :
    moveSeqCost (unitSuperlevelMoves n f) = ∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) := by
  unfold unitSuperlevelMoves
  dsimp only
  set L := Finset.univ.sup (fun j : Fin n ↦ (f j).toNat)
  have hcost_flat : ∀ (ks : List ℤ),
      moveSeqCost (ks.flatMap (fun (k : ℤ) ↦
        intervalsToMoves 1 (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j)))) =
      (ks.map (fun (k : ℤ) ↦
        (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j)).length)).sum := by
    intro ks
    induction ks with
    | nil => rw [List.flatMap_nil, moveSeqCost_nil, List.map_nil, List.sum_nil]
    | cons k ks ih =>
      rw [List.flatMap_cons, moveSeqCost_append, ih, List.map_cons, List.sum_cons]
      congr 1
      obtain ⟨_, hcost⟩ := intervalsToMoves_of_le 1
        (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j))
        (fun p hp ↦ ((maximalIntervals_spec _).1 p hp).1)
      rw [hcost, Int.natAbs_one, one_mul]
  rw [hcost_flat]
  have hmap_cost :
      ((do let a ← List.range L; pure (a : ℤ)).map
        (fun (k : ℤ) ↦ (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j)).length)).sum =
      ((List.range L).map
        (fun (k : ℕ) ↦ (maximalIntervals (fun j : Fin n ↦ (k : ℤ) + 1 ≤ f j)).length)).sum := by
    congr 1
    induction List.range L with
    | nil => rfl
    | cons a as ih =>
      change ((a : ℤ) :: do let x ← as; pure (x : ℤ)).map
          (fun (k : ℤ) ↦ (maximalIntervals (fun j : Fin n ↦ k + 1 ≤ f j)).length) = _
      rw [List.map_cons, ih]
      rfl
  rw [hmap_cost]
  have h_len_eq : ∀ k : ℕ,
      (maximalIntervals (fun j : Fin n ↦ (k : ℤ) + 1 ≤ f j)).length =
        (Finset.univ.filter (fun j : Fin n ↦
          extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j)).card := by
    intro k
    rw [(maximalIntervals_spec _).2.2.2]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj0 : (j : ℕ) = 0
    · have hj_eq : (j : ℤ) = 0 := by exact_mod_cast hj0
      rw [hj_eq, extZero_zero]
      constructor
      · intro ⟨h1, _⟩
        exact ⟨by positivity, h1⟩
      · intro ⟨_, h2⟩
        exact ⟨h2, fun h0 ↦ by omega⟩
    · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
      let jPrev : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      have hex : extZero n f (j : ℤ) = f jPrev := by
        have hcast : (j : ℤ) = (jPrev : ℤ) + 1 := by
          dsimp [jPrev]
          omega
        rw [hcast, extZero_fin]
      rw [hex]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨not_le.mp (h2 hj_pos), h1⟩
      · intro ⟨h1, h2⟩
        exact ⟨h2, fun _ ↦ not_le.mpr h1⟩
  simp_rw [h_len_eq]
  have h_range_sum :
      ((List.range L).map (fun (k : ℕ) ↦ (Finset.univ.filter (fun j : Fin n ↦
        extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j)).card)).sum =
      ∑ k ∈ Finset.range L, ∑ j : Fin n,
        if extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j then 1 else 0 := by
    have hsum_list : ∀ M : ℕ,
        ((List.range M).map (fun (k : ℕ) ↦ (Finset.univ.filter (fun j : Fin n ↦
          extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j)).card)).sum =
        ∑ k ∈ Finset.range M, (Finset.univ.filter (fun j : Fin n ↦
          extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j)).card := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hsum_list]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_filter]
  rw [h_range_sum, Finset.sum_comm]
  have h_inner : ∀ j : Fin n,
      (∑ k ∈ Finset.range L,
        if extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j then 1 else 0) =
      intPosPart (fwdDiff n f j.castSucc) := by
    intro j
    have hjL : (f j).toNat ≤ L :=
      Finset.le_sup (f := fun i : Fin n ↦ (f i).toNat) (Finset.mem_univ j)
    have hdiff : fwdDiff n f j.castSucc = f j - extZero n f (j : ℤ) := by
      rw [fwdDiff_def]
      have hcast : ((j.castSucc : ℕ) : ℤ) + 1 = (j : ℤ) + 1 := rfl
      have hcast0 : ((j.castSucc : ℕ) : ℤ) = (j : ℤ) := rfl
      rw [hcast, hcast0, extZero_fin]
    have hprev_nonneg : 0 ≤ extZero n f (j : ℤ) := by
      by_cases hj0 : (j : ℕ) = 0
      · have hj_eq : (j : ℤ) = 0 := by exact_mod_cast hj0
        rw [hj_eq, extZero_zero]
      · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        let jPrev : Fin n := ⟨(j : ℕ) - 1, by omega⟩
        have hcast : (j : ℤ) = (jPrev : ℤ) + 1 := by dsimp [jPrev]; omega
        rw [hcast, extZero_fin]
        exact hf jPrev
    have hfj : 0 ≤ f j := hf j
    have h_gen : ∀ M : ℕ, (f j).toNat ≤ M →
        (∑ k ∈ Finset.range M,
          if extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j then 1 else 0) =
        intPosPart (f j - extZero n f (j : ℤ)) := by
      intro M
      induction M with
      | zero =>
        intro h0
        have hfj0 : f j = 0 := by omega
        simp [hfj0, hprev_nonneg]
      | succ M ih =>
        intro hM
        rw [Finset.sum_range_succ]
        by_cases hle : (f j).toNat ≤ M
        · have hnot : ¬ (extZero n f (j : ℤ) < (M : ℤ) + 1 ∧ (M : ℤ) + 1 ≤ f j) := by
            omega
          rw [ih hle, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), add_zero]
        · have heq : (f j).toNat = M + 1 := by omega
          have hfj_eq : f j = (M : ℤ) + 1 := by omega
          have h_each : ∀ k ∈ Finset.range M,
              (if extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j then 1 else 0) =
              if extZero n f (j : ℤ) < (k : ℤ) + 1 then 1 else 0 := by
            intro k hk
            rw [Finset.mem_range] at hk
            have hk_le : (k : ℤ) + 1 ≤ f j := by omega
            simp [hk_le]
          have h_count_gt : ∀ (A : ℕ) (x : ℤ), 0 ≤ x → x ≤ A →
              (∑ k ∈ Finset.range A, if x < (k : ℤ) + 1 then 1 else 0) =
                (A - x.toNat) := by
            intro A
            induction A with
            | zero =>
              intro x hx0 hxA
              have hx0' : x = 0 := by omega
              simp [hx0']
            | succ a iha =>
              intro x hx0 hxa
              rw [Finset.sum_range_succ]
              by_cases hxa' : x ≤ a
              · have hlt : x < (a : ℤ) + 1 := by omega
                rw [iha x hx0 hxa', ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
                omega
              · have hxeq : x = (a : ℤ) + 1 := by omega
                have hnot : ¬ (x < (a : ℤ) + 1) := by omega
                rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), add_zero]
                have h_zero_sum : ∑ k ∈ Finset.range a,
                    (if x < (k : ℤ) + 1 then 1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun k hk ↦ ?_
                  rw [Finset.mem_range] at hk
                  have : ¬ (x < (k : ℤ) + 1) := by omega
                  simp [this]
                rw [h_zero_sum]
                omega
          by_cases hprev_le : extZero n f (j : ℤ) ≤ M
          · have hcond : extZero n f (j : ℤ) < (M : ℤ) + 1 ∧ (M : ℤ) + 1 ≤ f j := by
              omega
            rw [Finset.sum_congr rfl h_each,
              h_count_gt M (extZero n f (j : ℤ)) hprev_nonneg hprev_le,
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
            have hpos_diff : 0 ≤ f j - extZero n f (j : ℤ) := by omega
            have hpos_eq :
                (intPosPart (f j - extZero n f (j : ℤ)) : ℤ) = f j - extZero n f (j : ℤ) :=
              intPosPart_of_nonneg hpos_diff
            omega
          · have hcond : ¬ (extZero n f (j : ℤ) < (M : ℤ) + 1 ∧ (M : ℤ) + 1 ≤ f j) := by
              omega
            have h_zero_sum : ∑ k ∈ Finset.range M,
                (if extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              have : ¬ (extZero n f (j : ℤ) < (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ f j) := by
                omega
              simp [this]
            rw [h_zero_sum, ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h)),
              intPosPart_of_nonpos (by omega)]
    rw [hdiff, h_gen L hjL]
  rw [Fin.sum_univ_castSucc]
  have hlast : intPosPart (fwdDiff n f (Fin.last n)) = 0 := by
    apply intPosPart_of_nonpos
    rw [fwdDiff_def]
    have hcast : ((Fin.last n : ℕ) : ℤ) = (n : ℤ) := rfl
    rw [hcast, extZero_succ_last]
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · let jLast : Fin n := ⟨n - 1, by omega⟩
      have hcastn : (n : ℤ) = (jLast : ℤ) + 1 := by dsimp [jLast]; omega
      rw [hcastn, extZero_fin]
      have := hf jLast
      omega
  rw [hlast, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ h_inner j

/-- Explicit optimal interval representation of any `f : Fin n → ℤ` built from `f_+` and `f_-`
(`eq:optimal-rep`). -/
def canonicalIntervalMoves (n : ℕ) (f : Fin n → ℤ) : List (IntervalMove n) :=
  unitSuperlevelMoves n (fun i ↦ (intPosPart (f i) : ℤ)) ++
    (unitSuperlevelMoves n (fun i ↦ (intNegPart (f i) : ℤ))).map
      (fun t ↦ ⟨t.a, t.b, t.hab, -t.coeff⟩)

theorem representsInt_canonicalIntervalMoves (n : ℕ) (f : Fin n → ℤ) :
    RepresentsInt f (canonicalIntervalMoves n f) := by
  rw [representsInt_iff]
  intro i
  dsimp [canonicalIntervalMoves]
  have hpos_eval := (representsInt_iff _ _).mp
    (representsInt_unitSuperlevelMoves (f := fun j ↦ (intPosPart (f j) : ℤ))
      (fun j ↦ Nat.cast_nonneg _)) i
  have hneg_base := (representsInt_iff _ _).mp
    (representsInt_unitSuperlevelMoves (f := fun j ↦ (intNegPart (f j) : ℤ))
      (fun j ↦ Nat.cast_nonneg _)) i
  rw [moveSeqEval_append, ← hpos_eval]
  have hneg_eval :
      moveSeqEval ((unitSuperlevelMoves n (fun j ↦ (intNegPart (f j) : ℤ))).map
        (fun t ↦ ⟨t.a, t.b, t.hab, -t.coeff⟩)) i =
      - moveSeqEval (unitSuperlevelMoves n (fun j ↦ (intNegPart (f j) : ℤ))) i := by
    induction unitSuperlevelMoves n (fun j ↦ (intNegPart (f j) : ℤ)) with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, moveSeqEval_cons, ih]
      ring
  rw [hneg_eval, ← hneg_base]
  exact (intPosPart_sub_intNegPart (f i)).symm

private theorem extZero_intPosPart (n : ℕ) (f : Fin n → ℤ) (x : ℤ) :
    extZero n (fun j ↦ (intPosPart (f j) : ℤ)) x = (intPosPart (extZero n f x) : ℤ) := by
  by_cases hx1 : x < 1
  · rw [extZero_of_lt_one _ hx1, extZero_of_lt_one _ hx1, intPosPart_of_nonpos le_rfl,
      Nat.cast_zero]
  · by_cases hxn : (n : ℤ) < x
    · rw [extZero_of_gt _ hxn, extZero_of_gt _ hxn, intPosPart_of_nonpos le_rfl, Nat.cast_zero]
    · let j : Fin n := ⟨(x - 1).toNat, by omega⟩
      have hx : x = (j : ℤ) + 1 := by dsimp [j]; omega
      rw [hx, extZero_fin, extZero_fin]

private theorem extZero_intNegPart (n : ℕ) (f : Fin n → ℤ) (x : ℤ) :
    extZero n (fun j ↦ (intNegPart (f j) : ℤ)) x = (intNegPart (extZero n f x) : ℤ) := by
  by_cases hx1 : x < 1
  · rw [extZero_of_lt_one _ hx1, extZero_of_lt_one _ hx1, intNegPart_of_nonneg le_rfl,
      Nat.cast_zero]
  · by_cases hxn : (n : ℤ) < x
    · rw [extZero_of_gt _ hxn, extZero_of_gt _ hxn, intNegPart_of_nonneg le_rfl, Nat.cast_zero]
    · let j : Fin n := ⟨(x - 1).toNat, by omega⟩
      have hx : x = (j : ℤ) + 1 := by dsimp [j]; omega
      rw [hx, extZero_fin, extZero_fin]

private theorem natAbs_posPart_sub_add_negPart_sub (u v : ℤ) :
    ((intPosPart u : ℤ) - (intPosPart v : ℤ)).natAbs +
      ((intNegPart u : ℤ) - (intNegPart v : ℤ)).natAbs =
    (u - v).natAbs := by
  simp only [intPosPart_def, intNegPart_def]
  omega

theorem moveSeqCost_canonicalIntervalMoves (n : ℕ) (f : Fin n → ℤ) :
    moveSeqCost (canonicalIntervalMoves n f) = ∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) := by
  dsimp [canonicalIntervalMoves]
  rw [moveSeqCost_append]
  have hneg_cost :
      moveSeqCost ((unitSuperlevelMoves n (fun j ↦ (intNegPart (f j) : ℤ))).map
        (fun t ↦ ⟨t.a, t.b, t.hab, -t.coeff⟩)) =
      moveSeqCost (unitSuperlevelMoves n (fun j ↦ (intNegPart (f j) : ℤ))) := by
    induction unitSuperlevelMoves n (fun j ↦ (intNegPart (f j) : ℤ)) with
    | nil => simp
    | cons t ts ih =>
      simp [moveSeqCost_cons, ih]
  rw [hneg_cost,
    moveSeqCost_unitSuperlevelMoves (fun j ↦ Nat.cast_nonneg _),
    moveSeqCost_unitSuperlevelMoves (fun j ↦ Nat.cast_nonneg _)]
  have h2_pos := sum_abs_fwdDiff_eq_two_mul_pos n (fun j ↦ (intPosPart (f j) : ℤ))
  have h2_neg := sum_abs_fwdDiff_eq_two_mul_pos n (fun j ↦ (intNegPart (f j) : ℤ))
  have h2_f := sum_abs_fwdDiff_eq_two_mul_pos n f
  have h_abs_sum :
      (∑ i : Fin (n + 1), (fwdDiff n (fun j ↦ (intPosPart (f j) : ℤ)) i).natAbs) +
        (∑ i : Fin (n + 1), (fwdDiff n (fun j ↦ (intNegPart (f j) : ℤ)) i).natAbs) =
      ∑ i : Fin (n + 1), (fwdDiff n f i).natAbs := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fwdDiff_def, fwdDiff_def, fwdDiff_def,
      extZero_intPosPart, extZero_intPosPart, extZero_intNegPart, extZero_intNegPart]
    exact natAbs_posPart_sub_add_negPart_sub _ _
  omega

private theorem interlacing_ind_diff_abs_le_one {n : ℕ} (a b : Fin n)
    (ps : List (Fin (n + 1) × Fin (n + 1)))
    (hp1 : ∀ p ∈ ps, p.1 ≤ p.2)
    (hpw : ps.Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ))) :
    |((ps.map (fun p ↦
        extZero n (intervalInd a b) ((p.2 : ℤ) + 1) -
          extZero n (intervalInd a b) (p.1 : ℤ))).sum : ℝ)| ≤ 1 := by
  let A : ℤ := (a : ℤ) + 1
  let B : ℤ := (b : ℤ) + 1
  let indZ : ℤ → ℤ := fun x ↦ if x < A then 0 else if x ≤ B then 1 else 0
  let loB : ℤ → ℤ := fun u ↦ if u < A then -1 else if u ≤ B then -1 else 0
  let hiB : ℤ → ℤ := fun u ↦ if u < A then 1 else if u ≤ B then 0 else 0
  have hind_eq : ∀ x : ℤ, extZero n (intervalInd a b) x = indZ x := by
    intro x
    by_cases hx1 : x < 1
    · rw [extZero_of_lt_one _ hx1]
      dsimp [indZ, A, B]
      split_ifs <;> omega
    · by_cases hxn : (n : ℤ) < x
      · rw [extZero_of_gt _ hxn]
        dsimp [indZ, A, B]
        split_ifs <;> omega
      · let j : Fin n := ⟨(x - 1).toNat, by omega⟩
        have hx : x = (j : ℤ) + 1 := by dsimp [j]; omega
        rw [hx, extZero_fin, intervalInd_def]
        dsimp [indZ, A, B]
        by_cases hmem : a ≤ j ∧ j ≤ b
        · have h1 : (a : ℕ) ≤ (j : ℕ) := hmem.1
          have h2 : (j : ℕ) ≤ (b : ℕ) := hmem.2
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]
          split_ifs <;> omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))]
          split_ifs with hlt hle
          · rfl
          · exfalso; apply hmem
            exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
          · rfl
  have h_bound_strong : ∀ (lo : ℤ) (l : List (Fin (n + 1) × Fin (n + 1))),
      (∀ p ∈ l, p.1 ≤ p.2 ∧ lo ≤ (p.1 : ℤ)) →
      l.Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ)) →
      loB lo ≤ (l.map (fun p ↦ indZ ((p.2 : ℤ) + 1) - indZ (p.1 : ℤ))).sum ∧
      (l.map (fun p ↦ indZ ((p.2 : ℤ) + 1) - indZ (p.1 : ℤ))).sum ≤ hiB lo := by
    intro lo l
    induction l generalizing lo with
    | nil =>
      intro _ _
      simp only [List.map_nil, List.sum_nil, loB, hiB]
      split_ifs <;> omega
    | cons p l ih =>
      intro hpl hlpw
      rw [List.pairwise_cons] at hlpw
      obtain ⟨hp12, hlo_p1⟩ := hpl p (List.mem_cons_self ..)
      have hp12' : (p.1 : ℕ) ≤ (p.2 : ℕ) := hp12
      have hnext : ∀ q ∈ l, q.1 ≤ q.2 ∧ ((p.2 : ℤ) + 2) ≤ (q.1 : ℤ) := by
        intro q hq
        have hq12 := (hpl q (List.mem_cons_of_mem _ hq)).1
        have hpq := hlpw.1 q hq
        exact ⟨hq12, by omega⟩
      obtain ⟨ih_lo, ih_hi⟩ := ih ((p.2 : ℤ) + 2) hnext hlpw.2
      simp only [List.map_cons, List.sum_cons]
      have h_le_step : ∀ (lo' x y z : ℤ),
          lo' ≤ x → x < y → y < z →
          loB lo' ≤ (indZ y - indZ x) + loB z ∧
          (indZ y - indZ x) + hiB z ≤ hiB lo' := by
        intro lo' x y z hlox hxy hyz
        dsimp [indZ, loB, hiB]
        split_ifs <;> omega
      obtain ⟨hstep_lo, hstep_hi⟩ := h_le_step lo (p.1 : ℤ) ((p.2 : ℤ) + 1) ((p.2 : ℤ) + 2)
        hlo_p1 (by omega) (by omega)
      omega
  obtain ⟨hlo, hhi⟩ := h_bound_strong 0 ps
    (fun p hp ↦ ⟨hp1 p hp, Nat.cast_nonneg _⟩) hpw
  have hsum_eq : (ps.map (fun p ↦
      extZero n (intervalInd a b) ((p.2 : ℤ) + 1) -
        extZero n (intervalInd a b) (p.1 : ℤ))).sum =
      (ps.map (fun p ↦ indZ ((p.2 : ℤ) + 1) - indZ (p.1 : ℤ))).sum := by
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    rw [hind_eq, hind_eq]
  rw [hsum_eq, abs_le]
  have hlo' : (-1 : ℤ) ≤ (ps.map (fun p ↦ indZ ((p.2 : ℤ) + 1) - indZ (p.1 : ℤ))).sum := by
    dsimp [loB] at hlo
    split_ifs at hlo <;> omega
  have hhi' : (ps.map (fun p ↦ indZ ((p.2 : ℤ) + 1) - indZ (p.1 : ℤ))).sum ≤ (1 : ℤ) := by
    dsimp [hiB] at hhi
    split_ifs at hhi <;> omega
  exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩

private theorem list_map_sub_real {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_map_add_real {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem real_triangle_interlacing_bound {n : ℕ}
    (ps : List (Fin (n + 1) × Fin (n + 1)))
    (hp1 : ∀ p ∈ ps, p.1 ≤ p.2)
    (hpw : ps.Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ)))
    (ms : List (RealIntervalMove n)) :
    |(ms.map (fun t ↦ t.coeff *
      ((ps.map (fun p ↦
        extZero n (intervalInd t.a t.b) ((p.2 : ℤ) + 1) -
          extZero n (intervalInd t.a t.b) (p.1 : ℤ))).sum : ℝ))).sum| ≤
      realMoveSeqCost ms := by
  rw [realMoveSeqCost_def]
  induction ms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    rw [abs_mul]
    have hb := interlacing_ind_diff_abs_le_one t.a t.b ps hp1 hpw
    calc
      |t.coeff| * |((ps.map (fun p ↦
          extZero n (intervalInd t.a t.b) ((p.2 : ℤ) + 1) -
            extZero n (intervalInd t.a t.b) (p.1 : ℤ))).sum : ℝ)|
        ≤ |t.coeff| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |t.coeff| := mul_one _

/-- Lower bound (`eq:lower-goal`) on any real-weighted representation of `f : Fin n → ℤ`. -/
theorem sum_intPosPart_fwdDiff_le_realCost (n : ℕ) (f : Fin n → ℤ)
    (ms : List (RealIntervalMove n)) (h : RepresentsReal (fun i ↦ (f i : ℝ)) ms) :
    ((∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) : ℕ) : ℝ) ≤ realMoveSeqCost ms := by
  let ps := maximalIntervals (fun i : Fin (n + 1) ↦ 0 ≤ fwdDiff n f i)
  obtain ⟨hp_spec, hpw, hcov, _⟩ := maximalIntervals_spec (fun i : Fin (n + 1) ↦ 0 ≤ fwdDiff n f i)
  have h_pos_sum_eq :
      ((∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) : ℕ) : ℝ) =
      ((ps.map (fun p ↦ extZero n f ((p.2 : ℤ) + 1) - extZero n f (p.1 : ℤ))).sum : ℝ) := by
    have hz : ((∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) : ℕ) : ℤ) =
        (ps.map (fun p ↦ extZero n f ((p.2 : ℤ) + 1) - extZero n f (p.1 : ℤ))).sum := by
      have h_interval_sum : ∀ (a b : Fin (n + 1)), a ≤ b →
          (∑ i ∈ Finset.Icc a b, fwdDiff n f i) =
            extZero n f ((b : ℤ) + 1) - extZero n f (a : ℤ) := by
        intro a b hab
        have h_icc : ∀ (u v : ℕ), u ≤ v → v < n + 1 →
            (∑ x ∈ Finset.Icc u v, (extZero n f ((x : ℤ) + 1) - extZero n f (x : ℤ))) =
              extZero n f ((v : ℤ) + 1) - extZero n f (u : ℤ) := by
          intro u v huv _
          induction v, huv using Nat.le_induction with
          | base => simp
          | succ v huv ihv =>
            rw [Finset.sum_Icc_succ_top (by omega), ihv (by omega)]
            push_cast
            ring
        have h_fin_icc : (∑ i ∈ Finset.Icc a b, fwdDiff n f i) =
            ∑ x ∈ Finset.Icc (a : ℕ) (b : ℕ),
              (extZero n f ((x : ℤ) + 1) - extZero n f (x : ℤ)) := by
          refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi ⊢
            exact ⟨hi.1, hi.2⟩
          · intro i₁ _ i₂ _ h12
            exact Fin.ext h12
          · intro x hx
            rw [Finset.mem_Icc] at hx
            refine ⟨⟨x, by omega⟩, Finset.mem_Icc.mpr ⟨hx.1, hx.2⟩, rfl⟩
          · intro i _
            rw [fwdDiff_def]
        rw [h_fin_icc, h_icc (a : ℕ) (b : ℕ) hab b.isLt]
      have h_list_icc : ∀ (l : List (Fin (n + 1) × Fin (n + 1))),
          (∀ p ∈ l, p.1 ≤ p.2) →
          l.Pairwise (fun p q ↦ (p.2 : ℕ) + 1 < (q.1 : ℕ)) →
          (l.map (fun p ↦ extZero n f ((p.2 : ℤ) + 1) - extZero n f (p.1 : ℤ))).sum =
            ∑ i : Fin (n + 1), if ∃ p ∈ l, p.1 ≤ i ∧ i ≤ p.2 then fwdDiff n f i else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih =>
          intro hlp1 hlpw
          rw [List.pairwise_cons] at hlpw
          have hp12 : p.1 ≤ p.2 := hlp1 p (List.mem_cons_self ..)
          have h_icc_if : (∑ i ∈ Finset.Icc p.1 p.2, fwdDiff n f i) =
              ∑ i : Fin (n + 1), if p.1 ≤ i ∧ i ≤ p.2 then fwdDiff n f i else 0 := by
            have h1 := Finset.sum_ite_mem Finset.univ (Finset.Icc p.1 p.2) (fwdDiff n f)
            rw [Finset.univ_inter] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Finset.mem_Icc]
          rw [List.map_cons, List.sum_cons,
            ih (fun q hq ↦ hlp1 q (List.mem_cons_of_mem _ hq)) hlpw.2,
            ← h_interval_sum p.1 p.2 hp12, h_icc_if, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hpi : p.1 ≤ i ∧ i ≤ p.2
          · have hnot : ¬ ∃ q ∈ l, q.1 ≤ i ∧ i ≤ q.2 := by
              rintro ⟨q, hq, hq1, _⟩
              have hlt := hlpw.1 q hq
              have h1 : (i : ℕ) ≤ (p.2 : ℕ) := hpi.2
              have h2 : (q.1 : ℕ) ≤ (i : ℕ) := hq1
              omega
            simp [hpi.1, hpi.2, hnot]
          · simp [hpi]
      rw [h_list_icc ps (fun p hp ↦ (hp_spec p hp).1) hpw, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 ≤ fwdDiff n f i
      · have hex : ∃ p ∈ ps, p.1 ≤ i ∧ i ≤ p.2 := (hcov i).mp hi
        simp [hi, hex]
      · have hnex : ¬ ∃ p ∈ ps, p.1 ≤ i ∧ i ≤ p.2 := fun h' ↦ hi ((hcov i).mpr h')
        have hle : fwdDiff n f i ≤ 0 := by omega
        simp [hle, hnex]
    exact_mod_cast hz
  have h_ext_rep : ∀ x : ℤ, (extZero n f x : ℝ) =
      (ms.map (fun t ↦ t.coeff * (extZero n (intervalInd t.a t.b) x : ℝ))).sum := by
    intro x
    by_cases hx1 : x < 1
    · rw [extZero_of_lt_one _ hx1]
      simp [extZero_of_lt_one _ hx1]
    · by_cases hxn : (n : ℤ) < x
      · rw [extZero_of_gt _ hxn]
        simp [extZero_of_gt _ hxn]
      · let j : Fin n := ⟨(x - 1).toNat, by omega⟩
        have hx : x = (j : ℤ) + 1 := by dsimp [j]; omega
        rw [hx, extZero_fin, (representsReal_iff _ _).mp h j, realMoveSeqEval_def]
        congr 1
        refine List.map_congr_left fun t _ ↦ ?_
        rw [extZero_fin]
  have h_inner : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((extZero n f ((p.2 : ℤ) + 1) - extZero n f (p.1 : ℤ) : ℤ) : ℝ) =
      (ms.map (fun t ↦ t.coeff *
        ((extZero n (intervalInd t.a t.b) ((p.2 : ℤ) + 1) -
          extZero n (intervalInd t.a t.b) (p.1 : ℤ) : ℤ) : ℝ))).sum := by
    intro p
    rw [Int.cast_sub, h_ext_rep, h_ext_rep, ← list_map_sub_real]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    rw [Int.cast_sub]
    ring
  have h_interchange :
      ((ps.map (fun p ↦ extZero n f ((p.2 : ℤ) + 1) - extZero n f (p.1 : ℤ))).sum : ℝ) =
      (ms.map (fun t ↦ t.coeff *
        ((ps.map (fun p ↦
          extZero n (intervalInd t.a t.b) ((p.2 : ℤ) + 1) -
            extZero n (intervalInd t.a t.b) (p.1 : ℤ))).sum : ℝ))).sum := by
    induction ps with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, h_inner p,
        ← list_map_add_real]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      ring
  rw [h_pos_sum_eq, h_interchange]
  exact le_trans (le_abs_self _)
    (real_triangle_interlacing_bound ps (fun p hp ↦ (hp_spec p hp).1) hpw ms)

private theorem map_int_to_real_moves_props {n : ℕ} (ms : List (IntervalMove n)) :
    (∀ i : Fin n,
      realMoveSeqEval (ms.map (fun t ↦ ⟨t.a, t.b, t.hab, (t.coeff : ℝ)⟩)) i =
        (moveSeqEval ms i : ℝ)) ∧
    realMoveSeqCost (ms.map (fun t ↦ ⟨t.a, t.b, t.hab, (t.coeff : ℝ)⟩)) =
      (moveSeqCost ms : ℝ) := by
  induction ms with
  | nil => simp [realMoveSeqEval_def, realMoveSeqCost_def]
  | cons t ts ih =>
    obtain ⟨heval, hcost⟩ := ih
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [List.map_cons, realMoveSeqEval_def, List.map_cons, List.sum_cons,
        ← realMoveSeqEval_def, heval i, moveSeqEval_cons, Int.cast_add, Int.cast_mul]
    · rw [List.map_cons, realMoveSeqCost_def, List.map_cons, List.sum_cons,
        ← realMoveSeqCost_def, hcost, moveSeqCost_cons, Nat.cast_add, Nat.cast_natAbs,
        Int.cast_abs]

/-- Lower bound (`eq:lower-goal`) on any integer interval representation of `f : Fin n → ℤ`. -/
theorem sum_intPosPart_fwdDiff_le_moveSeqCost (n : ℕ) (f : Fin n → ℤ)
    (ms : List (IntervalMove n)) (h : RepresentsInt f ms) :
    ∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) ≤ moveSeqCost ms := by
  obtain ⟨heval, hcost⟩ := map_int_to_real_moves_props ms
  have hrep : RepresentsReal (fun i ↦ (f i : ℝ))
      (ms.map (fun t ↦ ⟨t.a, t.b, t.hab, (t.coeff : ℝ)⟩)) := by
    rw [representsReal_iff]
    intro i
    rw [heval i, (representsInt_iff _ _).mp h i]
  have hle := sum_intPosPart_fwdDiff_le_realCost n f
    (ms.map (fun t ↦ ⟨t.a, t.b, t.hab, (t.coeff : ℝ)⟩)) hrep
  rw [hcost] at hle
  exact_mod_cast hle

/-- Proposition 5 (`pro:budget-general`, positive-jump form): `C(f) = ∑_{i=0}^n (Δf(i))_+`. -/
theorem intCost_eq_sum_intPosPart (n : ℕ) (f : Fin n → ℤ) :
    intCost n f = ∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) := by
  apply le_antisymm
  · rw [← moveSeqCost_canonicalIntervalMoves n f]
    exact intCost_le_of_represents (representsInt_canonicalIntervalMoves n f)
  · obtain ⟨ms, hrep, hcost⟩ := exists_min_representsInt n f
    rw [← hcost]
    exact sum_intPosPart_fwdDiff_le_moveSeqCost n f ms hrep

/-- Proposition 5 (`pro:budget-general`, negative-jump form): `C(f) = ∑_{i=0}^n (Δf(i))_-`. -/
theorem intCost_eq_sum_intNegPart (n : ℕ) (f : Fin n → ℤ) :
    intCost n f = ∑ i : Fin (n + 1), intNegPart (fwdDiff n f i) := by
  rw [intCost_eq_sum_intPosPart, sum_intPosPart_eq_sum_intNegPart]

/-- Proposition 4 (`pro:budget`, `eq:pro-budget`): `C(f) = (1/2) ∑_{i=0}^n |Δf(i)|`. -/
theorem intCost_cast_real_eq_half_sum_abs (n : ℕ) (f : Fin n → ℤ) :
    (intCost n f : ℝ) = (1 / 2 : ℝ) * ∑ i : Fin (n + 1), |(fwdDiff n f i : ℝ)| := by
  rw [intCost_eq_sum_intPosPart]
  have h2 := sum_abs_fwdDiff_eq_two_mul_pos n f
  have h2r : (∑ i : Fin (n + 1), |(fwdDiff n f i : ℝ)|) =
      2 * ((∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) : ℕ) : ℝ) := by
    have hc : ((∑ i : Fin (n + 1), (fwdDiff n f i).natAbs : ℕ) : ℝ) =
        2 * ((∑ i : Fin (n + 1), intPosPart (fwdDiff n f i) : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [← hc, Nat.cast_sum]
    simp only [Nat.cast_natAbs, Int.cast_abs]
  linarith

/-- Rescaled piecewise-constant extension `g^{\mathrm{ext}}(n x)` (`eq:variation`). -/
noncomputable def rescaledExt (n : ℕ) (g : Fin n → ℤ) (x : ℝ) : ℤ :=
  extZero n g ⌈(n : ℝ) * x⌉

private noncomputable def clampCeilIndex (n : ℕ) (x : ℝ) : ℕ :=
  min (n + 1) ⌈(n : ℝ) * x⌉.toNat

private theorem monotone_clampCeilIndex (n : ℕ) : Monotone (clampCeilIndex n) := by
  intro x y hxy
  dsimp [clampCeilIndex]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul : (n : ℝ) * x ≤ (n : ℝ) * y := mul_le_mul_of_nonneg_left hxy hn
  have hceil : ⌈(n : ℝ) * x⌉ ≤ ⌈(n : ℝ) * y⌉ := Int.ceil_le_ceil hmul
  omega

private theorem rescaledExt_eq_comp_clampCeilIndex (n : ℕ) (g : Fin n → ℤ) (x : ℝ) :
    rescaledExt n g x = extZero n g (clampCeilIndex n x : ℤ) := by
  dsimp [rescaledExt, clampCeilIndex]
  set c : ℤ := ⌈(n : ℝ) * x⌉
  by_cases hc0 : c ≤ 0
  · have htoNat : c.toNat = 0 := Int.toNat_eq_zero.mpr hc0
    have hmin : min (n + 1) c.toNat = 0 := by omega
    rw [hmin, Nat.cast_zero, extZero_zero, extZero_of_lt_one g (by omega)]
  · by_cases hcn : c ≤ n
    · have htoNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
      have hmin : min (n + 1) c.toNat = c.toNat := by omega
      rw [hmin, htoNat]
    · have htoNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
      have hmin : min (n + 1) c.toNat = n + 1 := by omega
      rw [hmin, Nat.cast_add, Nat.cast_one, extZero_succ_last, extZero_of_gt g (by omega)]

private theorem image_clampCeilIndex_Icc {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : a ≤ 0) (hb : 1 < b) :
    clampCeilIndex n '' Set.Icc a b = id '' Set.Iic (n + 1) := by
  ext m
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_Iic, id_eq, exists_eq_right]
  constructor
  · rintro ⟨x, _, rfl⟩
    dsimp [clampCeilIndex]
    exact min_le_left _ _
  · intro hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩
      dsimp [clampCeilIndex]
      have hna : (n : ℝ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ha
      have hceil : ⌈(n : ℝ) * a⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using hna)
      have htoNat : ⌈(n : ℝ) * a⌉.toNat = 0 := Int.toNat_eq_zero.mpr hceil
      omega
    · by_cases hmn : m ≤ n
      · refine ⟨(m : ℝ) / (n : ℝ), ⟨?_, ?_⟩, ?_⟩
        · have : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by positivity
          linarith
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hdiv_le : (m : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn_pos]
            exact_mod_cast hmn
          linarith
        · dsimp [clampCeilIndex]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmul : (n : ℝ) * ((m : ℝ) / (n : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hn_ne
          rw [hmul, Int.ceil_natCast, Int.toNat_natCast]
          omega
      · have hm_eq : m = n + 1 := by omega
        subst hm_eq
        refine ⟨b, ⟨by linarith, le_rfl⟩, ?_⟩
        dsimp [clampCeilIndex]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hnb : (n : ℝ) < (n : ℝ) * b := lt_mul_of_one_lt_right hn_pos hb
        have hceil : ((n + 1 : ℕ) : ℤ) ≤ ⌈(n : ℝ) * b⌉ := by
          rw [Int.le_ceil_iff]
          push_cast
          linarith
        omega

/-- Total variation identity (`eq:variation`): `V(g^{\mathrm{ext}}) = ∑_{i=0}^n |Δg(i)|`
on any interval `[a, b]` with `a ≤ 0` and `1 < b`. -/
theorem eVariationOn_rescaledExt_eq (n : ℕ) (hn : 1 ≤ n) (g : Fin n → ℤ) {a b : ℝ}
    (ha : a ≤ 0) (hb : 1 < b) :
    eVariationOn (fun x ↦ (rescaledExt n g x : ℝ)) (Set.Icc a b) =
      ENNReal.ofReal (∑ i : Fin (n + 1), |(fwdDiff n g i : ℝ)|) := by
  have hcomp : (fun x ↦ (rescaledExt n g x : ℝ)) =
      (fun k : ℕ ↦ (extZero n g (k : ℤ) : ℝ)) ∘ clampCeilIndex n := by
    ext x
    simp [rescaledExt_eq_comp_clampCeilIndex]
  have hed : ∀ u v : ℤ, edist (u : ℝ) (v : ℝ) = ENNReal.ofReal |(v : ℝ) - (u : ℝ)| := by
    intro u v
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
  rw [hcomp,
    eVariationOn.comp_eq_of_monotoneOn _ _ ((monotone_clampCeilIndex n).monotoneOn (Set.Icc a b)),
    image_clampCeilIndex_Icc hn ha hb,
    eVariationOn.image_range_of_monotone _ monotone_id (n + 1)]
  simp only [id_eq, hed, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  congr 1
  have hrhs : (∑ i : Fin (n + 1), |(fwdDiff n g i : ℝ)|) =
      ∑ i ∈ Finset.range (n + 1),
        |(extZero n g ((i + 1 : ℕ) : ℤ) : ℝ) - (extZero n g (i : ℤ) : ℝ)| := by
    have hstep : (∑ i : Fin (n + 1), |(fwdDiff n g i : ℝ)|) =
        ∑ i : Fin (n + 1), |(extZero n g ((i : ℤ) + 1) : ℝ) - (extZero n g (i : ℤ) : ℝ)| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fwdDiff_def]
      push_cast
      rfl
    rw [hstep, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      |(extZero n g ((i : ℤ) + 1) : ℝ) - (extZero n g (i : ℤ) : ℝ)|)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rfl
  exact hrhs.symm

/-- Variation-cost identity (`eq:budget-var`): `V(g^{\mathrm{ext}}) = 2 C(g)`. -/
theorem eVariationOn_rescaledExt_eq_two_mul_intCost (n : ℕ) (hn : 1 ≤ n) (g : Fin n → ℤ)
    {a b : ℝ} (ha : a ≤ 0) (hb : 1 < b) :
    eVariationOn (fun x ↦ (rescaledExt n g x : ℝ)) (Set.Icc a b) =
      ENNReal.ofReal (2 * (intCost n g : ℝ)) := by
  rw [eVariationOn_rescaledExt_eq n hn g ha hb, intCost_cast_real_eq_half_sum_abs]
  congr 1
  ring

end

end Papers.arxiv_2308_10321
