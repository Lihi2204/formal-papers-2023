module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.Enumerative.Riordan
public import Mathlib.Data.Fin.VecNotation

/-!
# Generalized Dyck Paths, Generalized Riordan Paths, and Callan's Bijection

Bijective lattice-path constructions and enumerations for `arXiv:2307.15985` (Section 7):
- Generalized Dyck paths `NLP n k` from `(0, 0)` to `(n, n - 2 * k)`, step counts, and ballot
  enumeration `card_NLP`.
- Unconstrained `UHDPath ℓ m` words and trinomial polynomial coefficient enumeration, plus
  Generalized Riordan paths `GRP ℓ m`, equivalence `grpZeroEquivRiordanPath` with
  `Combinatorics.RiordanPath ℓ`, Callan's bijection `callanEquiv`
  (`lem:path-interpretn-trinomial-diff`), concrete evaluation witnesses (`fig:Callan_proof`),
  and `GRP 4 m` counts (`eg:illustrate_paths`).
- Peaks `IsPeakAt`, odd-height peaks `HasOddPeak`, 2-step block characterization `oddPeakBlocks`,
  and the 2-step doubling bijection `riordanDyckEquiv` (`lem:riordan-dyck`).

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open Combinatorics (MotzkinStep MotzkinPath DyckPath RiordanPath)

/-! ## 1. Generalized Dyck paths, UHD words, and Generalized Riordan paths -/

/-- Generalized Dyck paths from `(0, 0)` to `(n, n - 2 * k)` with `n - k` `.up` steps and `k`
`.down` steps (when `2 * k ≤ n`). -/
abbrev NLP (n k : ℕ) : Type := DyckPath n 0 (n - 2 * k)

/-- Vertical displacement of a `MotzkinStep` (`U ↦ +1`, `H ↦ 0`, `D ↦ -1`). -/
def uhdStepDelta : MotzkinStep → ℤ
  | .up => 1
  | .level => 0
  | .down => -1

@[simp] theorem uhdStepDelta_up : uhdStepDelta .up = 1 := by rw [uhdStepDelta]
@[simp] theorem uhdStepDelta_level : uhdStepDelta .level = 0 := by rw [uhdStepDelta]
@[simp] theorem uhdStepDelta_down : uhdStepDelta .down = -1 := by rw [uhdStepDelta]

@[simp] theorem uhdStepDelta_reverse (s : MotzkinStep) :
    uhdStepDelta s.reverse = -uhdStepDelta s := by
  cases s <;> simp [MotzkinStep.reverse_up, MotzkinStep.reverse_level, MotzkinStep.reverse_down]

/-- Net vertical displacement of a `UHD` step word. -/
def uhdEndHeight {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) : ℤ :=
  ∑ j : Fin ℓ, uhdStepDelta (w j)

theorem uhdEndHeight_def {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) :
    uhdEndHeight w = ∑ j : Fin ℓ, uhdStepDelta (w j) := by
  rw [uhdEndHeight]

@[simp] theorem uhdEndHeight_zero (w : Fin 0 → MotzkinStep) : uhdEndHeight w = 0 := by
  simp [uhdEndHeight_def]

/-- Height profile of a `UHD` step word `w : Fin ℓ → MotzkinStep` at `t : Fin (ℓ + 1)`. -/
def uhdHeight {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) (t : Fin (ℓ + 1)) : ℤ :=
  ∑ j : Fin ℓ, if (j : ℕ) < (t : ℕ) then uhdStepDelta (w j) else 0

theorem uhdHeight_def {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) (t : Fin (ℓ + 1)) :
    uhdHeight w t = ∑ j : Fin ℓ, if (j : ℕ) < (t : ℕ) then uhdStepDelta (w j) else 0 := by
  rw [uhdHeight]

@[simp] theorem uhdHeight_zero {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) : uhdHeight w 0 = 0 := by
  simp [uhdHeight_def]

@[simp] theorem uhdHeight_last {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) :
    uhdHeight w (Fin.last ℓ) = uhdEndHeight w := by
  simp [uhdHeight_def, uhdEndHeight_def, Fin.is_lt]

theorem uhdHeight_succ {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) (t : Fin ℓ) :
    uhdHeight w t.succ = uhdHeight w t.castSucc + uhdStepDelta (w t) := by
  have h1 : ∀ j : Fin ℓ, (if (j : ℕ) < t.1 + 1 then uhdStepDelta (w j) else 0) =
      (if (j : ℕ) < t.1 then uhdStepDelta (w j) else 0) +
        (if j = t then uhdStepDelta (w j) else 0) := by
    intro j
    by_cases hjt : j = t
    · subst hjt; simp
    · have hjne : j.1 ≠ t.1 := Fin.val_ne_of_ne hjt
      split_ifs <;> omega
  simp only [uhdHeight_def, Fin.val_succ, Fin.val_castSucc, h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem uhdHeight_nat_succ {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) {k : ℕ} (hk : k < ℓ) :
    uhdHeight w ⟨k + 1, by omega⟩ = uhdHeight w ⟨k, by omega⟩ + uhdStepDelta (w ⟨k, hk⟩) :=
  uhdHeight_succ w ⟨k, hk⟩

@[simp] theorem uhdHeight_reverse {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) (t : Fin (ℓ + 1)) :
    uhdHeight (fun i ↦ (w i).reverse) t = -uhdHeight w t := by
  rw [uhdHeight_def, uhdHeight_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Unconstrained `UHD` lattice paths from `(0, 0)` to `(ℓ, m)`. -/
abbrev UHDPath (ℓ : ℕ) (m : ℤ) : Type :=
  { w : Fin ℓ → MotzkinStep // uhdEndHeight w = m }

@[ext] theorem UHDPath.ext {ℓ : ℕ} {m : ℤ} {a b : UHDPath ℓ m} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

private lemma uhdHeight_tail {ℓ : ℕ} (w : Fin (ℓ + 1) → MotzkinStep) (t : Fin (ℓ + 1)) :
    uhdHeight (fun i : Fin ℓ ↦ w i.succ) t =
      uhdHeight w t.succ - uhdStepDelta (w 0) := by
  rw [uhdHeight_def, uhdHeight_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.add_lt_add_iff_right]
  ring

theorem uhdHeight_nat_add_two {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) {k : ℕ} (hk : k + 2 ≤ ℓ) :
    uhdHeight w ⟨k + 2, by omega⟩ =
      uhdHeight w ⟨k, by omega⟩ + uhdStepDelta (w ⟨k, by omega⟩) +
        uhdStepDelta (w ⟨k + 1, by omega⟩) := by
  rw [uhdHeight_nat_succ w (by omega), uhdHeight_nat_succ w (by omega)]

private lemma motzkinStep_nextHeight?_some_iff {j k : ℕ} {s : MotzkinStep} :
    s.nextHeight? j = some k ↔ (k : ℤ) = (j : ℤ) + uhdStepDelta s := by
  cases s with
  | up => simp [MotzkinStep.nextHeight?_up]; omega
  | level => simp [MotzkinStep.nextHeight?_level]; omega
  | down =>
    cases j with
    | zero => simp [MotzkinStep.nextHeight?_down_zero]
    | succ j' => simp [MotzkinStep.nextHeight?_down_succ]; omega

theorem motzkinPath_intCast_height {p j l : ℕ} (ω : MotzkinPath p j l)
    (t : Fin (p + 1)) : (ω.height t : ℤ) = (j : ℤ) + uhdHeight ω.step t := by
  induction t using Fin.induction with
  | zero => simp [MotzkinPath.height_zero]
  | succ i ih =>
    have hs := ω.nextHeight?_height_castSucc i
    rw [motzkinStep_nextHeight?_some_iff] at hs
    rw [hs, ih, uhdHeight_succ]; ring

theorem motzkinPath_intCast_end {p j l : ℕ} (ω : MotzkinPath p j l) :
    (l : ℤ) = (j : ℤ) + uhdEndHeight ω.step := by
  simpa [MotzkinPath.height_last] using motzkinPath_intCast_height ω (Fin.last p)

/-- Construct a `MotzkinPath` from a step word together with prefix-nonnegativity and endpoint
proofs. -/
def motzkinPathOfWord :
    ∀ {ℓ : ℕ} (j m : ℕ) (w : Fin ℓ → MotzkinStep),
      (∀ t : Fin (ℓ + 1), 0 ≤ (j : ℤ) + uhdHeight w t) →
      (j : ℤ) + uhdEndHeight w = (m : ℤ) →
      MotzkinPath ℓ j m
  | 0, j, m, w, _, hend =>
    (Int.ofNat.inj (by simpa [uhdEndHeight_zero] using hend)) ▸ MotzkinPath.nil j
  | ℓ + 1, j, m, w, hnn, hend =>
    let kZ : ℤ := (j : ℤ) + uhdStepDelta (w 0)
    have hk0 : 0 ≤ kZ := by
      have h1 := hnn (0 : Fin (ℓ + 1)).succ
      rw [uhdHeight_succ, show ((0 : Fin (ℓ + 1)).castSucc : Fin (ℓ + 2)) = 0 from rfl,
        uhdHeight_zero, zero_add] at h1
      exact h1
    let k : ℕ := kZ.toNat
    have hkZ : (k : ℤ) = kZ := Int.toNat_of_nonneg hk0
    have hs : (w 0).nextHeight? j = some k := motzkinStep_nextHeight?_some_iff.mpr hkZ
    let w' : Fin ℓ → MotzkinStep := fun i ↦ w i.succ
    MotzkinPath.cons (w 0) hs (motzkinPathOfWord k m w'
      (fun t ↦ by rw [hkZ, uhdHeight_tail]; have ht := hnn t.succ; linarith)
      (by
        rw [← uhdHeight_last w', hkZ, uhdHeight_tail,
          show (Fin.last ℓ).succ = Fin.last (ℓ + 1) from rfl, uhdHeight_last]
        linarith))

theorem motzkinPathOfWord_step :
    ∀ {ℓ : ℕ} (j m : ℕ) (w : Fin ℓ → MotzkinStep)
      (hnn : ∀ t : Fin (ℓ + 1), 0 ≤ (j : ℤ) + uhdHeight w t)
      (hend : (j : ℤ) + uhdEndHeight w = (m : ℤ)),
      (motzkinPathOfWord j m w hnn hend).step = w
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | ℓ + 1, j, m, w, hnn, hend => funext fun i ↦
    Fin.cases (by simp [motzkinPathOfWord])
      (fun r ↦ by
        simp only [motzkinPathOfWord, MotzkinPath.step_cons_succ]
        exact congrFun (motzkinPathOfWord_step _ m (fun s ↦ w s.succ) _ _) r) i

private lemma dyckPath_up_add_down {p j l : ℕ} (ω : DyckPath p j l) :
    (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .up).card +
      (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .down).card = p ∧
    (j : ℤ) + ((Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .up).card : ℤ) =
      (l : ℤ) + ((Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .down).card : ℤ) := by
  have hd : ∀ t : Fin p, ω.1.step t = .up ∨ ω.1.step t = .down := fun t ↦ by
    cases h : ω.1.step t <;> [exact Or.inl rfl; exact absurd h (ω.2 t); exact Or.inr rfl]
  have hunion : Finset.univ = (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .up) ∪
      (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .down) := by ext t; simp [hd t]
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .up)
      (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .down) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
  have hcard : (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .up).card +
      (Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .down).card = p := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_univ, Fintype.card_fin]
  have hend := motzkinPath_intCast_end ω.1
  have hsum : uhdEndHeight ω.1.step =
      ((Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .up).card : ℤ) -
        ((Finset.univ.filter fun t : Fin p ↦ ω.1.step t = .down).card : ℤ) := by
    rw [uhdEndHeight_def]
    simp_rw [fun t : Fin p ↦ show uhdStepDelta (ω.1.step t) =
      (if ω.1.step t = .up then (1 : ℤ) else 0) -
        (if ω.1.step t = .down then (1 : ℤ) else 0) by cases ω.1.step t <;> simp]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  exact ⟨hcard, by linarith⟩

/-- Every path in `NLP n k` (when `2 * k ≤ n`) has `n - k` `.up` steps. -/
theorem NLP.card_up_steps {n k : ℕ} (hk : 2 * k ≤ n) (P : NLP n k) :
    (Finset.univ.filter fun t : Fin n ↦ P.1.step t = .up).card = n - k := by
  have h := dyckPath_up_add_down P; omega

/-- Every path in `NLP n k` (when `2 * k ≤ n`) has `k` `.down` steps. -/
theorem NLP.card_down_steps {n k : ℕ} (hk : 2 * k ≤ n) (P : NLP n k) :
    (Finset.univ.filter fun t : Fin n ↦ P.1.step t = .down).card = k := by
  have h := dyckPath_up_add_down P; omega

private lemma choose_le_choose_succ_of_two_mul_le {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    n.choose k ≤ n.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq n k
  have hmul : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
    rw [h]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

private def ballotCount (n l : ℕ) : ℕ :=
  if l ≤ n ∧ Even (n + l) then
    if (n - l) / 2 = 0 then 1
    else n.choose ((n - l) / 2) - n.choose ((n - l) / 2 - 1)
  else 0

private lemma ballotCount_eq_sub {n l : ℕ} (hl : l ≤ n) (hev : Even (n + l))
    (hpos : (n - l) / 2 ≠ 0) :
    ballotCount n l = n.choose ((n - l) / 2) - n.choose ((n - l) / 2 - 1) := by
  rw [ballotCount, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hl, hev⟩ h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]

private lemma ballotCount_succ_zero (n : ℕ) : ballotCount (n + 1) 0 = ballotCount n 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [ballotCount, show ¬ Even (2 * m + 1) by rintro ⟨k, hk⟩; omega]
  · cases m with
    | zero => simp [ballotCount]
    | succ m' =>
      rw [ballotCount_eq_sub (Nat.zero_le _) ⟨m' + 2, by omega⟩ (by omega),
        ballotCount_eq_sub (by omega) ⟨m' + 2, by omega⟩ (by omega),
        show (2 * m'.succ + 1 + 1 - 0) / 2 = m' + 2 by omega,
        show (2 * m'.succ + 1 - 1) / 2 = m' + 1 by omega,
        show m' + 2 - 1 = m' + 1 by omega, Nat.add_sub_cancel]
      have hsymm : (2 * (m' + 1) + 1).choose (m' + 1 + 1) =
          (2 * (m' + 1) + 1).choose (m' + 1) := by
        rw [← Nat.choose_symm (by omega : m' + 1 ≤ 2 * (m' + 1) + 1)]; congr 1; omega
      have hch1 := Nat.choose_succ_succ (2 * (m' + 1) + 1) (m' + 1)
      have hch2 := Nat.choose_succ_succ (2 * (m' + 1) + 1) m'
      have hle := choose_le_choose_succ_of_two_mul_le (n := 2 * (m' + 1) + 1) (k := m') (by omega)
      simp only [Nat.succ_eq_add_one] at hch1 hch2 ⊢
      rw [show m' + 2 = m' + 1 + 1 by omega]
      rw [hch1, hsymm, hch2]; omega

private lemma ballotCount_succ_succ (n l : ℕ) :
    ballotCount (n + 1) (l + 1) = ballotCount n l + ballotCount n (l + 2) := by
  have hp1 : Even (n + 1 + (l + 1)) ↔ Even (n + l) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
  have hp2 : Even (n + (l + 2)) ↔ Even (n + l) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
  by_cases hpar : Even (n + l)
  · by_cases hln : l ≤ n
    · by_cases h2 : l + 2 ≤ n
      · rw [ballotCount_eq_sub (by omega) (hp1.mpr hpar) (by omega),
          ballotCount_eq_sub hln hpar (by omega)]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ (n - l) / 2)
        have hd1 : (n + 1 - (l + 1)) / 2 = k + 1 := by omega
        have hd2 : (n - (l + 2)) / 2 = k := by omega
        rw [hd1, hk, Nat.add_sub_cancel]
        cases k with
        | zero =>
          have hR : ballotCount n (l + 2) = 1 := by
            rw [ballotCount, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h2, hp2.mpr hpar⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hd2 h)]
          rw [hR]; simp; omega
        | succ k' =>
          rw [ballotCount_eq_sub h2 (hp2.mpr hpar) (by omega), hd2, Nat.add_sub_cancel]
          have hle1 := choose_le_choose_succ_of_two_mul_le (n := n) (k := k' + 1) (by omega)
          have hle2 := choose_le_choose_succ_of_two_mul_le (n := n) (k := k') (by omega)
          have hch1 := Nat.choose_succ_succ n (k' + 1)
          have hch2 := Nat.choose_succ_succ n k'
          simp only [Nat.succ_eq_add_one] at hch1 hch2; omega
      · rcases hpar with ⟨r, hr⟩
        have hnl : n = l := by omega
        subst hnl; simp [ballotCount]
    · simp [ballotCount, hp1, hp2, hpar, hln, show ¬ l + 1 ≤ n + 1 by omega,
        show ¬ l + 2 ≤ n by omega]
  · simp [ballotCount, hp1, hp2, hpar]

private lemma card_dyckPath_eq_motzkinWeightSum (n l : ℕ) :
    Fintype.card (DyckPath n 0 l) =
      Combinatorics.motzkinWeightSum (fun _ ↦ 0) (fun _ ↦ 1) n 0 l := by
  rw [Combinatorics.motzkinWeightSum_zero_left]; symm
  calc ∑ ω : DyckPath n 0 l, ω.1.weight (fun _ ↦ 0) (fun _ ↦ 1)
    _ = ∑ _ : DyckPath n 0 l, 1 := Finset.sum_congr rfl fun ω _ ↦ by
      rw [Combinatorics.MotzkinPath.weight_eq_prod]
      exact Finset.prod_eq_one fun t _ ↦ by
        cases h : ω.1.step t
        · simp [Combinatorics.MotzkinStep.weight_up]
        · exact absurd h (ω.2 t)
        · simp [Combinatorics.MotzkinStep.weight_down]
    _ = Fintype.card (DyckPath n 0 l) := by simp

/-- Ballot enumeration of `DyckPath n 0 l`. -/
theorem card_dyckPath_zero (n l : ℕ) :
    Fintype.card (DyckPath n 0 l) =
      if l ≤ n ∧ Even (n + l) then
        if (n - l) / 2 = 0 then 1
        else n.choose ((n - l) / 2) - n.choose ((n - l) / 2 - 1)
      else 0 := by
  change Fintype.card (DyckPath n 0 l) = ballotCount n l
  rw [card_dyckPath_eq_motzkinWeightSum]
  induction n generalizing l with
  | zero => rw [Combinatorics.motzkinWeightSum_zero]; cases l <;> simp [ballotCount]
  | succ n ih =>
    rw [Combinatorics.motzkinWeightSum_succ_right]
    cases l with
    | zero => simp only [zero_add, zero_mul, one_mul, ih 1, ballotCount_succ_zero]
    | succ l' => simp only [zero_mul, add_zero, one_mul, ih l', ih (l' + 2), ballotCount_succ_succ]

/-- Ballot enumeration of generalized Dyck paths `NLP n k` (`2 * k ≤ n`). -/
theorem card_NLP (n k : ℕ) (hk : 2 * k ≤ n) :
    Fintype.card (NLP n k) = if k = 0 then 1 else n.choose k - n.choose (k - 1) := by
  change Fintype.card (DyckPath n 0 (n - 2 * k)) = _
  rw [card_dyckPath_zero]
  have hle : n - 2 * k ≤ n := Nat.sub_le n (2 * k)
  have hev : Even (n + (n - 2 * k)) := ⟨n - k, by omega⟩
  have hdiv : (n - (n - 2 * k)) / 2 = k := by omega
  simp [hle, hev, hdiv]

theorem card_NLP_zero (n : ℕ) : Fintype.card (NLP n 0) = 1 := by
  simp [card_NLP n 0 (Nat.zero_le n)]

theorem card_NLP_succ (n k : ℕ) (hk : 2 * (k + 1) ≤ n) :
    Fintype.card (NLP n (k + 1)) = n.choose (k + 1) - n.choose k := by
  simp [card_NLP n (k + 1) hk]

private lemma coeff_mul_trinom (p : Polynomial ℕ) (k : ℕ) :
    (p * (1 + Polynomial.X + Polynomial.X ^ 2)).coeff k =
      p.coeff k + (if 1 ≤ k then p.coeff (k - 1) else 0) +
        (if 2 ≤ k then p.coeff (k - 2) else 0) := by
  have h : p * (1 + Polynomial.X + Polynomial.X ^ 2) =
      p + p * Polynomial.X ^ 1 + p * Polynomial.X ^ 2 := by ring
  rw [h, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_X_pow']

theorem uhdEndHeight_init_add_last {ℓ : ℕ} (w : Fin (ℓ + 1) → MotzkinStep) :
    uhdEndHeight (Fin.init w) + uhdStepDelta (w (Fin.last ℓ)) = uhdEndHeight w := by
  rw [uhdEndHeight_def, uhdEndHeight_def, Fin.sum_univ_castSucc]; simp [Fin.init]

theorem uhdEndHeight_snoc {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) (s : MotzkinStep) :
    uhdEndHeight (Fin.snoc w s) = uhdEndHeight w + uhdStepDelta s := by
  rw [uhdEndHeight_def, uhdEndHeight_def, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def uhdSnoc {ℓ : ℕ} {m : ℤ} :
    UHDPath ℓ (m + 1) ⊕ UHDPath ℓ m ⊕ UHDPath ℓ (m - 1) → UHDPath (ℓ + 1) m
  | Sum.inl w => ⟨Fin.snoc w.1 .down, by rw [uhdEndHeight_snoc, w.2]; simp⟩
  | Sum.inr (Sum.inl w) => ⟨Fin.snoc w.1 .level, by rw [uhdEndHeight_snoc, w.2]; simp⟩
  | Sum.inr (Sum.inr w) => ⟨Fin.snoc w.1 .up, by rw [uhdEndHeight_snoc, w.2]; simp⟩

private def uhdPathSuccEquiv (ℓ : ℕ) (m : ℤ) :
    UHDPath (ℓ + 1) m ≃ UHDPath ℓ (m + 1) ⊕ UHDPath ℓ m ⊕ UHDPath ℓ (m - 1) where
  toFun w :=
    if hd : w.1 (Fin.last ℓ) = .down then
      Sum.inl ⟨Fin.init w.1, by
        have h := uhdEndHeight_init_add_last w.1; rw [hd, uhdStepDelta_down, w.2] at h; linarith⟩
    else if hl : w.1 (Fin.last ℓ) = .level then
      Sum.inr (Sum.inl ⟨Fin.init w.1, by
        have h := uhdEndHeight_init_add_last w.1; rw [hl, uhdStepDelta_level, w.2] at h; linarith⟩)
    else
      have hu : w.1 (Fin.last ℓ) = .up := by
        cases h : w.1 (Fin.last ℓ) <;> [rfl; exact absurd h hl; exact absurd h hd]
      Sum.inr (Sum.inr ⟨Fin.init w.1, by
        have h := uhdEndHeight_init_add_last w.1; rw [hu, uhdStepDelta_up, w.2] at h; linarith⟩)
  invFun := uhdSnoc
  left_inv w := UHDPath.ext <| funext fun i ↦ by
    dsimp only; split_ifs with hd hl
    · refine Fin.lastCases ?_ (fun j ↦ by simp [uhdSnoc, Fin.init]) i
      simp only [uhdSnoc, Fin.snoc_last]; exact hd.symm
    · refine Fin.lastCases ?_ (fun j ↦ by simp [uhdSnoc, Fin.init]) i
      simp only [uhdSnoc, Fin.snoc_last]; exact hl.symm
    · refine Fin.lastCases ?_ (fun j ↦ by simp [uhdSnoc, Fin.init]) i
      simp only [uhdSnoc, Fin.snoc_last]
      cases h : w.1 (Fin.last ℓ) <;> [rfl; exact absurd h hl; exact absurd h hd]
  right_inv x := by
    rcases x with w | w | w <;> · dsimp only [uhdSnoc]; simp only [Fin.snoc_last]; simp

private lemma uhdPath_le_endHeight {ℓ : ℕ} {m : ℤ} (w : UHDPath ℓ m) : -(ℓ : ℤ) ≤ m := by
  have hs : ∀ i : Fin ℓ, (-1 : ℤ) ≤ uhdStepDelta (w.1 i) := fun i ↦ by cases w.1 i <;> simp
  have hle : -(ℓ : ℤ) ≤ ∑ i : Fin ℓ, uhdStepDelta (w.1 i) := by
    calc -(ℓ : ℤ) = ∑ _ : Fin ℓ, (-1 : ℤ) := by simp
      _ ≤ ∑ i : Fin ℓ, uhdStepDelta (w.1 i) := Finset.sum_le_sum fun i _ ↦ hs i
  have hw := w.2; rw [uhdEndHeight_def] at hw; omega

/-- Number of `UHD` paths from `(0, 0)` to `(ℓ, m)` equals the coefficient of `X^(ℓ + m)` in
`(1 + X + X^2)^ℓ` whenever `-ℓ ≤ m`. -/
theorem card_UHDPath_of_le (ℓ : ℕ) {m : ℤ} (hm : -(ℓ : ℤ) ≤ m) :
    Fintype.card (UHDPath ℓ m) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (ℓ + m).toNat := by
  induction ℓ generalizing m with
  | zero =>
    by_cases hm0 : m = 0
    · subst hm0
      let instU : Unique (UHDPath 0 0) :=
        ⟨⟨⟨Fin.elim0, uhdEndHeight_zero _⟩⟩, fun w ↦ UHDPath.ext (funext fun i ↦ i.elim0)⟩
      simp
    · have instE : IsEmpty (UHDPath 0 m) := ⟨fun w ↦ hm0 (by simpa using w.2.symm)⟩
      have hpos : 0 < m.toNat := by omega
      simp [Polynomial.coeff_one, hpos.ne']
  | succ ℓ ih =>
    rw [Fintype.card_congr (uhdPathSuccEquiv ℓ m), Fintype.card_sum, Fintype.card_sum,
      pow_succ, coeff_mul_trinom]
    have h0 : Fintype.card (UHDPath ℓ (m + 1)) =
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff
          ((ℓ + 1 : ℕ) + m).toNat := by
      rw [@ih (m + 1) (by omega)]; congr 1; omega
    have h1 : Fintype.card (UHDPath ℓ m) =
        if 1 ≤ ((ℓ + 1 : ℕ) + m).toNat then
          ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff
            (((ℓ + 1 : ℕ) + m).toNat - 1)
        else 0 := by
      split_ifs with hk
      · rw [@ih m (by omega)]; congr 1; omega
      · have instE : IsEmpty (UHDPath ℓ m) := ⟨fun w ↦ by have := uhdPath_le_endHeight w; omega⟩
        simp
    have h2 : Fintype.card (UHDPath ℓ (m - 1)) =
        if 2 ≤ ((ℓ + 1 : ℕ) + m).toNat then
          ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff
            (((ℓ + 1 : ℕ) + m).toNat - 2)
        else 0 := by
      split_ifs with hk
      · rw [@ih (m - 1) (by omega)]; congr 1; omega
      · have instE : IsEmpty (UHDPath ℓ (m - 1)) :=
          ⟨fun w ↦ by have := uhdPath_le_endHeight w; omega⟩
        simp
    omega

theorem card_UHDPath_nat (ℓ m : ℕ) :
    Fintype.card (UHDPath ℓ (m : ℤ)) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (ℓ + m) := by
  rw [card_UHDPath_of_le ℓ (by omega)]; congr 1

/-- Vertical reflection `s ↦ s.reverse` gives a bijection `UHDPath ℓ m ≃ UHDPath ℓ (-m)`. -/
theorem card_UHDPath_neg (ℓ : ℕ) (m : ℤ) :
    Fintype.card (UHDPath ℓ (-m)) = Fintype.card (UHDPath ℓ m) := by
  refine Fintype.card_congr ⟨fun w ↦ ⟨fun i ↦ (w.1 i).reverse, ?_⟩,
    fun w ↦ ⟨fun i ↦ (w.1 i).reverse, ?_⟩, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hw := w.2; rw [uhdEndHeight_def] at hw ⊢; simp [Finset.sum_neg_distrib, hw]
  · have hw := w.2; rw [uhdEndHeight_def] at hw ⊢; simp [Finset.sum_neg_distrib, hw]
  · ext i; simp [MotzkinStep.reverse_reverse]
  · ext i; simp [MotzkinStep.reverse_reverse]

/-- Palindromicity of `(1 + X + X^2)^ℓ`. -/
theorem coeff_one_add_X_add_X_sq_symm (ℓ k : ℕ) (hk : k ≤ 2 * ℓ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (2 * ℓ - k) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff k := by
  let m : ℤ := (k : ℤ) - (ℓ : ℤ)
  have h1 := card_UHDPath_of_le ℓ (m := m) (by omega)
  have h2 := card_UHDPath_of_le ℓ (m := -m) (by omega)
  rw [card_UHDPath_neg] at h2
  rw [show ((ℓ : ℤ) + m).toNat = k by omega] at h1
  rw [show ((ℓ : ℤ) + -m).toNat = 2 * ℓ - k by omega] at h2
  linarith

/-- **Generalized Riordan paths** `GRP ℓ m`: non-negative `UHD` paths from `(0, 0)` to `(ℓ, m)`
with no horizontal step `.level` starting at height `0`. -/
abbrev GRP (ℓ m : ℕ) : Type :=
  { ω : MotzkinPath ℓ 0 m // ∀ t : Fin ℓ, ω.height t.castSucc = 0 → ω.step t ≠ .level }

@[ext] theorem GRP.ext {ℓ m : ℕ} {a b : GRP ℓ m} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Predicate characterizing `UHD` words that form a Generalized Riordan path. -/
def IsGRPWord {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) : Prop :=
  (∀ t : Fin (ℓ + 1), 0 ≤ uhdHeight w t) ∧
    ∀ t : Fin ℓ, uhdHeight w t.castSucc = 0 → w t ≠ .level

theorem isGRPWord_def {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) :
    IsGRPWord w ↔ (∀ t : Fin (ℓ + 1), 0 ≤ uhdHeight w t) ∧
      ∀ t : Fin ℓ, uhdHeight w t.castSucc = 0 → w t ≠ .level := by
  rw [IsGRPWord]

instance instDecidableIsGRPWord {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) : Decidable (IsGRPWord w) :=
  decidable_of_iff' _ (isGRPWord_def w)

/-- Canonical embedding `GRP ℓ m ↪ UHDPath ℓ m`. -/
def grpToUHD (ℓ m : ℕ) : GRP ℓ m ↪ UHDPath ℓ m where
  toFun ω := ⟨ω.1.step, by simpa using (motzkinPath_intCast_end ω.1).symm⟩
  inj' a b h := GRP.ext (MotzkinPath.step_injective (congrArg Subtype.val h))

@[simp] theorem grpToUHD_apply (ℓ m : ℕ) (ω : GRP ℓ m) :
    (grpToUHD ℓ m ω).1 = ω.1.step := by
  rw [grpToUHD]; rfl

/-- Equivalence between `GRP ℓ m` and `UHDPath ℓ m` satisfying `IsGRPWord`. -/
def grpEquivSubtypeUHDPath (ℓ m : ℕ) :
    GRP ℓ m ≃ { w : UHDPath ℓ m // IsGRPWord w.1 } where
  toFun ω := ⟨grpToUHD ℓ m ω, (isGRPWord_def _).mpr ⟨
    fun t ↦ by simpa [motzkinPath_intCast_height] using Int.natCast_nonneg (ω.1.height t),
    fun t ht ↦ ω.2 t (by
      have hh := motzkinPath_intCast_height ω.1 t.castSucc
      simp only [grpToUHD_apply, Nat.cast_zero, zero_add] at ht hh; omega)⟩⟩
  invFun w :=
    let hnn : ∀ t : Fin (ℓ + 1), 0 ≤ (0 : ℤ) + uhdHeight w.1.1 t :=
      fun t ↦ by simpa using ((isGRPWord_def _).mp w.2).1 t
    let hend : (0 : ℤ) + uhdEndHeight w.1.1 = (m : ℤ) := by simpa using w.1.2
    ⟨motzkinPathOfWord 0 m w.1.1 hnn hend, fun t ht ↦ by
      have hstep := motzkinPathOfWord_step 0 m w.1.1 hnn hend
      have hh := motzkinPath_intCast_height (motzkinPathOfWord 0 m w.1.1 hnn hend) t.castSucc
      rw [hstep, ht] at hh; rw [hstep]
      exact ((isGRPWord_def _).mp w.2).2 t (by omega)⟩
  left_inv ω := GRP.ext (MotzkinPath.step_injective (motzkinPathOfWord_step 0 m ω.1.step _ _))
  right_inv w := Subtype.ext (UHDPath.ext (motzkinPathOfWord_step 0 m w.1.1 _ _))

@[simp] theorem grpEquivSubtypeUHDPath_apply (ℓ m : ℕ) (ω : GRP ℓ m) :
    (grpEquivSubtypeUHDPath ℓ m ω).1 = grpToUHD ℓ m ω := by
  rw [grpEquivSubtypeUHDPath]; rfl

private def stepOfInt (z : ℤ) : MotzkinStep :=
  if z = 1 then .up else if z = 0 then .level else .down

private lemma uhdStepDelta_stepOfInt {z : ℤ} (hlo : -1 ≤ z) (hhi : z ≤ 1) :
    uhdStepDelta (stepOfInt z) = z := by
  rw [stepOfInt]; split_ifs <;> simp <;> omega

private lemma stepOfInt_uhdStepDelta (s : MotzkinStep) :
    stepOfInt (uhdStepDelta s) = s := by
  cases s <;> simp [stepOfInt]

/-- Bijection between `GRP ℓ 0` and canonical `Combinatorics.RiordanPath ℓ`. -/
def grpZeroEquivRiordanPath (ℓ : ℕ) : GRP ℓ 0 ≃ RiordanPath ℓ where
  toFun ω :=
    let lp : LukasiewiczPath ℓ :=
      { steps := fun i ↦ uhdStepDelta (ω.1.step i)
        step_ge := fun i ↦ by cases ω.1.step i <;> simp
        prefix_nonneg := fun k hk ↦ by
          have hh := motzkinPath_intCast_height ω.1 ⟨k, Nat.lt_succ_of_le hk⟩
          simp only [uhdHeight_def] at hh; omega
        final_zero := by simpa [uhdEndHeight_def] using (motzkinPath_intCast_end ω.1).symm }
    ⟨⟨lp, fun i ↦ by cases h : ω.1.step i <;> simp [lp, h]⟩, by
      rw [LukasiewiczPath.horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hhi
      have hpre : lp.prefixHeight i.1 = ω.1.height i.castSucc := by
        rw [← Int.natCast_inj, LukasiewiczPath.intCast_prefixHeight, motzkinPath_intCast_height]
        simp [lp, uhdHeight_def]
      dsimp only at hhi; rw [hpre] at hhi
      have hne := ω.2 i hhi.1
      cases h : ω.1.step i <;> simp_all [lp]⟩
  invFun r :=
    let w : Fin ℓ → MotzkinStep := fun i ↦ stepOfInt (r.1.1.steps i)
    have hw : ∀ i : Fin ℓ, uhdStepDelta (w i) = r.1.1.steps i :=
      fun i ↦ uhdStepDelta_stepOfInt (r.1.1.step_ge i) (r.1.2 i)
    have hnn : ∀ t : Fin (ℓ + 1), 0 ≤ (0 : ℤ) + uhdHeight w t := fun t ↦ by
      rw [zero_add, uhdHeight_def]; simp_rw [hw]
      exact r.1.1.prefix_nonneg t.1 (Nat.lt_succ_iff.mp t.2)
    have hend : (0 : ℤ) + uhdEndHeight w = (0 : ℕ) := by
      rw [zero_add, uhdEndHeight_def]; simp_rw [hw]; exact r.1.1.final_zero
    ⟨motzkinPathOfWord 0 0 w hnn hend, fun t ht ↦ by
      have hstep := motzkinPathOfWord_step 0 0 w hnn hend
      have hht : r.1.1.prefixHeight t.1 = 0 := by
        rw [← Int.natCast_inj, LukasiewiczPath.intCast_prefixHeight]
        have hh := motzkinPath_intCast_height (motzkinPathOfWord 0 0 w hnn hend) t.castSucc
        rw [hstep, ht] at hh
        simp only [uhdHeight_def, Fin.val_castSucc, Nat.cast_zero, zero_add] at hh
        simp_rw [hw] at hh; simp only [Nat.cast_zero]; exact hh.symm
      rw [hstep]; intro hlev
      have hzero : r.1.1.steps t = 0 := by rw [← hw t, hlev, uhdStepDelta_level]
      have hhc := r.2
      rw [LukasiewiczPath.horizCountAt_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hhc
      exact hhc (Finset.mem_univ t) ⟨hht, hzero⟩⟩
  left_inv ω := GRP.ext (MotzkinPath.step_injective (funext fun i ↦ by
    simp only [motzkinPathOfWord_step, stepOfInt_uhdStepDelta]))
  right_inv r := by
    apply RiordanPath.ext; apply _root_.MotzkinPath.ext
    rcases r with ⟨⟨⟨steps, sg, pn, fz⟩, hup⟩, h0⟩
    simp only [motzkinPathOfWord_step]; congr; funext i
    exact uhdStepDelta_stepOfInt (sg i) (hup i)

theorem card_GRP_zero (ℓ : ℕ) : Fintype.card (GRP ℓ 0) = Nat.riordan ℓ := by
  rw [Fintype.card_congr (grpZeroEquivRiordanPath ℓ), Combinatorics.card_riordanPath]

/-! ## 2. Callan's bijection (`lem:path-interpretn-trinomial-diff`) and examples -/

private def swapLevelUp : MotzkinStep → MotzkinStep
  | .level => .up
  | .up => .level
  | .down => .down

private lemma swapLevelUp_swapLevelUp (s : MotzkinStep) : swapLevelUp (swapLevelUp s) = s := by
  cases s <;> rfl

private def callanTransform {ℓ : ℕ} (k : Fin ℓ) (w : Fin ℓ → MotzkinStep) :
    Fin ℓ → MotzkinStep :=
  fun i ↦ if i < k then (w i).reverse else if i = k then swapLevelUp (w k) else w i

private lemma callanTransform_invol {ℓ : ℕ} (k : Fin ℓ) (w : Fin ℓ → MotzkinStep) :
    callanTransform k (callanTransform k w) = w := by
  ext i; simp only [callanTransform]
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h, MotzkinStep.reverse_reverse]
  · simp [swapLevelUp_swapLevelUp]
  · simp [Fin.not_lt.mpr h.le, h.ne']

private def callanSplitSet (h : ℤ) {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) : Finset (Fin ℓ) :=
  Finset.univ.filter fun k : Fin ℓ ↦
    (uhdHeight w k.castSucc = h ∧ w k = .level) ∨
      (uhdHeight w k.castSucc = h - 1 ∧ w k = .up)

private lemma exists_last_below_mem_callanSplitSet (h : ℤ) {ℓ : ℕ} {w : Fin ℓ → MotzkinStep}
    (hend : h ≤ uhdEndHeight w) {t : Fin (ℓ + 1)} (ht : uhdHeight w t < h) :
    ∃ k : Fin ℓ, t ≤ k.castSucc ∧ k ∈ callanSplitSet h w := by
  let S := Finset.univ.filter fun s : Fin (ℓ + 1) ↦ uhdHeight w s < h
  have hts : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
  let s₀ := S.max' ⟨t, hts⟩
  have hs₀_lt_h : uhdHeight w s₀ < h := (Finset.mem_filter.mp (Finset.max'_mem S ⟨t, hts⟩)).2
  have hs₀_lt : s₀.1 < ℓ := by
    by_contra hge
    have heq : s₀ = Fin.last ℓ := Fin.ext (by simp; omega)
    rw [heq, uhdHeight_last] at hs₀_lt_h; omega
  let k : Fin ℓ := ⟨s₀.1, hs₀_lt⟩
  have hk_cast : k.castSucc = s₀ := Fin.ext rfl
  have hsucc_not : k.succ ∉ S := fun hm ↦ by
    have hle : k.succ.1 ≤ s₀.1 := Finset.le_max' S k.succ hm
    dsimp [k] at hle; omega
  have hsucc_ge : h ≤ uhdHeight w k.succ := by
    by_contra hlt; push Not at hlt
    exact hsucc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hs := uhdHeight_succ w k; rw [hk_cast] at hs
  have hwk : w k = .up := by
    cases hw : w k <;> [rfl; (rw [hw] at hs; simp at hs; omega);
      (rw [hw] at hs; simp at hs; omega)]
  have hs₀_eq : uhdHeight w s₀ = h - 1 := by rw [hwk, uhdStepDelta_up] at hs; omega
  exact ⟨k, hk_cast ▸ Finset.le_max' S t hts, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
    Or.inr ⟨hk_cast ▸ hs₀_eq, hwk⟩⟩⟩

private lemma callanSplitSet_fwd_nonempty {ℓ : ℕ} {w : Fin ℓ → MotzkinStep}
    (hend : 0 ≤ uhdEndHeight w) (hbad : ¬ IsGRPWord w) :
    (callanSplitSet 0 w).Nonempty := by
  by_cases hnn : ∀ t : Fin (ℓ + 1), 0 ≤ uhdHeight w t
  · have hex : ∃ k : Fin ℓ, uhdHeight w k.castSucc = 0 ∧ w k = .level := by
      by_contra hno; push Not at hno; exact hbad ((isGRPWord_def w).mpr ⟨hnn, hno⟩)
    rcases hex with ⟨k, hk1, hk2⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Or.inl ⟨hk1, hk2⟩⟩⟩
  · push Not at hnn; rcases hnn with ⟨t, ht⟩
    obtain ⟨k, _, hk⟩ := exists_last_below_mem_callanSplitSet 0 hend ht
    exact ⟨k, hk⟩

private lemma callanSplitSet_inv_nonempty {ℓ : ℕ} {w : Fin ℓ → MotzkinStep}
    (hend : 1 ≤ uhdEndHeight w) : (callanSplitSet 1 w).Nonempty := by
  obtain ⟨k, _, hk⟩ := exists_last_below_mem_callanSplitSet 1 hend (t := 0) (by simp)
  exact ⟨k, hk⟩

private lemma callanSplit_suffix_good (h : ℤ) {ℓ : ℕ} {w : Fin ℓ → MotzkinStep}
    (hend : h ≤ uhdEndHeight w) {k : Fin ℓ}
    (hk_mem : k ∈ callanSplitSet h w) (hk_max : ∀ u : Fin ℓ, k < u → u ∉ callanSplitSet h w) :
    uhdHeight w k.succ = h ∧
      (∀ t : Fin (ℓ + 1), k.succ ≤ t → h ≤ uhdHeight w t) ∧
      (∀ u : Fin ℓ, k < u → uhdHeight w u.castSucc = h → w u ≠ .level) := by
  have hk_cond := (Finset.mem_filter.mp hk_mem).2
  have hsucc : uhdHeight w k.succ = h := by
    rw [uhdHeight_succ]; rcases hk_cond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine ⟨hsucc, ?_, ?_⟩
  · intro t ht; by_contra hlt; push Not at hlt
    obtain ⟨u, htu, hu⟩ := exists_last_below_mem_callanSplitSet h hend hlt
    have hku : k < u := Fin.lt_def.mpr (by
      have h1 : k.succ.1 ≤ t.1 := ht; have h2 : t.1 ≤ u.castSucc.1 := htu
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; omega)
    exact hk_max u hku hu
  · intro u hku huh hlev
    exact hk_max u hku (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huh, hlev⟩⟩)

private lemma uhdHeight_callanTransform_le {ℓ : ℕ} (k : Fin ℓ) (w : Fin ℓ → MotzkinStep)
    {t : Fin (ℓ + 1)} (ht : t ≤ k.castSucc) :
    uhdHeight (callanTransform k w) t = -uhdHeight w t := by
  rw [uhdHeight_def, uhdHeight_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hjk : j < k := Fin.lt_def.mpr (by have : t.1 ≤ k.1 := ht; omega)
    simp [callanTransform, hjk]
  · simp

private lemma uhdHeight_callanTransform_ge {h : ℤ} {ℓ : ℕ} {k : Fin ℓ}
    {w : Fin ℓ → MotzkinStep} (hk : k ∈ callanSplitSet h w) {t : Fin (ℓ + 1)} (ht : k.succ ≤ t) :
    uhdHeight (callanTransform k w) t = uhdHeight w t + (1 - 2 * h) := by
  have hk_cond := (Finset.mem_filter.mp hk).2
  have hcast := uhdHeight_callanTransform_le k w le_rfl
  have hk_step : callanTransform k w k = swapLevelUp (w k) := by simp [callanTransform]
  have hsucc_new : uhdHeight (callanTransform k w) k.succ = 1 - h := by
    rw [uhdHeight_succ, hcast, hk_step]
    rcases hk_cond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, swapLevelUp]; ring
  have hsucc_old : uhdHeight w k.succ = h := by
    rw [uhdHeight_succ]; rcases hk_cond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hsum_split : ∀ f : Fin ℓ → MotzkinStep, uhdHeight f t = uhdHeight f k.succ +
      ∑ j : Fin ℓ, if k.1 + 1 ≤ j.1 ∧ j.1 < t.1 then uhdStepDelta (f j) else 0 := fun f ↦ by
    simp only [uhdHeight_def, Fin.val_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkt : k.1 + 1 ≤ t.1 := ht; split_ifs <;> omega
  rw [hsum_split (callanTransform k w), hsum_split w, hsucc_new, hsucc_old]
  have heq : (∑ j : Fin ℓ, if k.1 + 1 ≤ j.1 ∧ j.1 < t.1 then
        uhdStepDelta (callanTransform k w j) else 0) =
      ∑ j : Fin ℓ, if k.1 + 1 ≤ j.1 ∧ j.1 < t.1 then uhdStepDelta (w j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have hjk : ¬ j < k := Fin.not_lt.mpr (Fin.le_def.mpr (by omega))
      have hjne : j ≠ k := Fin.ne_of_val_ne (by omega)
      simp [callanTransform, hjk, hjne]
    · rfl
  rw [heq]; ring

/-- Forward map in Callan's bijection `lem:path-interpretn-trinomial-diff`. -/
def callanFwd (ℓ m : ℕ) (w : { w : UHDPath ℓ m // ¬ IsGRPWord w.1 }) : UHDPath ℓ (m + 1) :=
  let hne := callanSplitSet_fwd_nonempty (by rw [w.1.2]; omega) w.2
  let k := (callanSplitSet 0 w.1.1).max' hne
  ⟨callanTransform k w.1.1, by
    rw [← uhdHeight_last, uhdHeight_callanTransform_ge (Finset.max'_mem _ hne)
      (Fin.le_last _), uhdHeight_last, w.1.2]; ring⟩

private lemma callanFwd_val {ℓ m : ℕ} (x : { w : UHDPath ℓ m // ¬ IsGRPWord w.1 }) :
    ∃ hne : (callanSplitSet 0 x.1.1).Nonempty,
      (callanFwd ℓ m x).1 = callanTransform ((callanSplitSet 0 x.1.1).max' hne) x.1.1 :=
  ⟨_, by rw [callanFwd]⟩

/-- Inverse map in Callan's bijection `lem:path-interpretn-trinomial-diff`. -/
def callanInv (ℓ m : ℕ) (w : UHDPath ℓ (m + 1)) : { w : UHDPath ℓ m // ¬ IsGRPWord w.1 } :=
  let hne := callanSplitSet_inv_nonempty (by rw [w.2]; omega)
  let k := (callanSplitSet 1 w.1).max' hne
  have hk_mem := Finset.max'_mem _ hne
  ⟨⟨callanTransform k w.1, by
    rw [← uhdHeight_last, uhdHeight_callanTransform_ge hk_mem (Fin.le_last _),
      uhdHeight_last, w.2]; ring⟩,
  fun hgood ↦ by
    have hk_cond := (Finset.mem_filter.mp hk_mem).2
    have hcast := uhdHeight_callanTransform_le k w.1 le_rfl
    have hk_step : callanTransform k w.1 k = swapLevelUp (w.1 k) := by simp [callanTransform]
    rcases hk_cond with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hnn := ((isGRPWord_def _).mp hgood).1 k.castSucc
      change 0 ≤ uhdHeight (callanTransform k w.1) k.castSucc at hnn
      rw [hcast, h1] at hnn; omega
    · have hnl := ((isGRPWord_def _).mp hgood).2 k (by rw [hcast, h1]; ring)
      change callanTransform k w.1 k ≠ .level at hnl
      rw [hk_step, h2] at hnl; exact hnl rfl⟩

private lemma callanInv_val {ℓ m : ℕ} (y : UHDPath ℓ (m + 1)) :
    ∃ hne : (callanSplitSet 1 y.1).Nonempty,
      (callanInv ℓ m y).1.1 = callanTransform ((callanSplitSet 1 y.1).max' hne) y.1 :=
  ⟨_, by rw [callanInv]⟩

private lemma callan_max'_flip (h : ℤ) (hh : h = 0 ∨ h = 1) {ℓ : ℕ}
    {w : Fin ℓ → MotzkinStep} (hend : h ≤ uhdEndHeight w)
    {hne : (callanSplitSet h w).Nonempty}
    (hne' : (callanSplitSet (1 - h) (callanTransform ((callanSplitSet h w).max' hne) w)).Nonempty) :
    (callanSplitSet (1 - h)
      (callanTransform ((callanSplitSet h w).max' hne) w)).max' hne' =
      (callanSplitSet h w).max' hne := by
  set k := (callanSplitSet h w).max' hne
  have hk_mem := Finset.max'_mem _ hne
  have hgood := callanSplit_suffix_good h hend hk_mem
    (fun u hu hm ↦ Nat.not_lt_of_ge (Finset.le_max' _ u hm) hu)
  set w' := callanTransform k w
  refine le_antisymm ?_ (Finset.le_max' _ k ?_)
  · apply Finset.max'_le; intro u hu; by_contra hlt
    have hku : k < u := Fin.not_le.mp hlt
    have hu_ge : k.succ ≤ u.castSucc := Fin.le_def.mpr (by
      have : k.1 < u.1 := hku
      simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    have hht := uhdHeight_callanTransform_ge hk_mem hu_ge
    have hge := hgood.2.1 u.castSucc hu_ge
    have hw'u : w' u = w u := by
      have h1 : ¬ u < k := Fin.not_lt.mpr hku.le
      simp [w', callanTransform, h1, hku.ne']
    rcases (Finset.mem_filter.mp hu).2 with ⟨hu1, hu2⟩ | ⟨hu1, _⟩
    · exact hgood.2.2 u hku (by omega) (hw'u ▸ hu2)
    · omega
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcast := uhdHeight_callanTransform_le k w le_rfl
    have hk_step : callanTransform k w k = swapLevelUp (w k) := by simp [callanTransform]
    rcases (Finset.mem_filter.mp hk_mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by rw [hcast, h1]; rcases hh with rfl | rfl <;> ring,
        by change callanTransform k w k = .up; rw [hk_step, h2]; rfl⟩
    · exact Or.inl ⟨by rw [hcast, h1]; rcases hh with rfl | rfl <;> ring,
        by change callanTransform k w k = .level; rw [hk_step, h2]; rfl⟩

/-- **Callan's bijection** (`lem:path-interpretn-trinomial-diff`): non-GRP `UHD` paths to
`(ℓ, m)` are in bijection with all `UHD` paths to `(ℓ, m + 1)`. -/
def callanEquiv (ℓ m : ℕ) : { w : UHDPath ℓ m // ¬ IsGRPWord w.1 } ≃ UHDPath ℓ (m + 1) where
  toFun := callanFwd ℓ m
  invFun := callanInv ℓ m
  left_inv x := by
    apply Subtype.ext; apply UHDPath.ext
    obtain ⟨hne0, hfwd⟩ := callanFwd_val x
    obtain ⟨hne1, hinv⟩ := callanInv_val (callanFwd ℓ m x)
    rw [hinv]; simp only [hfwd] at hne1 ⊢
    have hm := callan_max'_flip 0 (Or.inl rfl) (by rw [x.1.2]; omega) hne1
    have hm' : (callanSplitSet 1 (callanTransform ((callanSplitSet 0 x.1.1).max' hne0)
        x.1.1)).max' hne1 = (callanSplitSet 0 x.1.1).max' hne0 := by simpa using hm
    rw [hm', callanTransform_invol]
  right_inv y := by
    apply UHDPath.ext
    obtain ⟨hne1, hinv⟩ := callanInv_val y
    obtain ⟨hne0, hfwd⟩ := callanFwd_val (callanInv ℓ m y)
    rw [hfwd]; simp only [hinv] at hne0 ⊢
    have hm := callan_max'_flip 1 (Or.inr rfl) (by rw [y.2]; omega) hne0
    have hm' : (callanSplitSet 0 (callanTransform ((callanSplitSet 1 y.1).max' hne1)
        y.1)).max' hne0 = (callanSplitSet 1 y.1).max' hne1 := by simpa using hm
    rw [hm', callanTransform_invol]

theorem card_GRP_add_card_UHDPath (ℓ m : ℕ) :
    Fintype.card (GRP ℓ m) + Fintype.card (UHDPath ℓ (m + 1)) =
      Fintype.card (UHDPath ℓ m) := by
  have h1 := Fintype.card_congr (grpEquivSubtypeUHDPath ℓ m)
  have h2 := Fintype.card_congr (callanEquiv ℓ m)
  have h3 := Fintype.card_congr (Equiv.sumCompl fun w : UHDPath ℓ m ↦ IsGRPWord w.1)
  rw [Fintype.card_sum] at h3; omega

/-- Trinomial difference formula `Fintype.card (GRP ℓ m) = p_{ℓ, ℓ+m} - p_{ℓ, ℓ+m+1}`. -/
theorem card_GRP (ℓ m : ℕ) :
    Fintype.card (GRP ℓ m) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (ℓ + m) -
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (ℓ + m + 1) := by
  have h := card_GRP_add_card_UHDPath ℓ m
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
    card_UHDPath_nat ℓ m, card_UHDPath_nat ℓ (m + 1), ← Nat.add_assoc] at h
  omega

/-- Trinomial difference formula `p_{ℓ, ℓ-m} - p_{ℓ, ℓ-m-1}` (with `p_{ℓ,-1} = 0`) for `m ≤ ℓ`. -/
theorem card_GRP_sub (ℓ m : ℕ) (hm : m ≤ ℓ) :
    Fintype.card (GRP ℓ m) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (ℓ - m) -
        if m = ℓ then 0
        else ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff (ℓ - m - 1) := by
  rw [card_GRP ℓ m, ← coeff_one_add_X_add_X_sq_symm ℓ (ℓ + m) (by omega),
    show 2 * ℓ - (ℓ + m) = ℓ - m by omega]
  split_ifs with hml
  · subst m
    have hcoeff : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ ℓ).coeff
        (2 * ℓ + 1) = 0 := by
      rw [show 2 * ℓ + 1 = ℓ + (ℓ + 1) by omega, ← card_UHDPath_nat ℓ (ℓ + 1)]
      have instE : IsEmpty (UHDPath ℓ ((ℓ : ℤ) + 1)) := ⟨fun w ↦ by
        have hs : ∀ i : Fin ℓ, uhdStepDelta (w.1 i) ≤ 1 := fun i ↦ by cases w.1 i <;> simp
        have hhi : uhdEndHeight w.1 ≤ (ℓ : ℤ) := by
          calc uhdEndHeight w.1 = ∑ i : Fin ℓ, uhdStepDelta (w.1 i) := by rw [uhdEndHeight_def]
            _ ≤ ∑ _ : Fin ℓ, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ hs i
            _ = (ℓ : ℤ) := by simp
        have hw := w.2; omega⟩
      simp only [Nat.cast_add, Nat.cast_one, Fintype.card_eq_zero]
    rw [show ℓ + ℓ + 1 = 2 * ℓ + 1 by omega, hcoeff, Nat.sub_zero]
  · rw [← coeff_one_add_X_add_X_sq_symm ℓ (ℓ + m + 1) (by omega)]
    congr 2; omega

/-- Figure `fig:Callan_proof` example 1: `f(UDDUUUUH) = DUUHUUUH`. -/
theorem callan_example_fwd :
    (callanEquiv 8 3
      ⟨⟨![.up, .down, .down, .up, .up, .up, .up, .level], by decide⟩, by decide⟩).1 =
      ![.down, .up, .up, .level, .up, .up, .up, .level] := by
  decide

/-- Figure `fig:Callan_proof` example 2: `f⁻¹(UDDHDUUU) = DUUHUDDH`. -/
theorem callan_example_inv :
    ((callanEquiv 8 0).symm
      ⟨![.up, .down, .down, .level, .down, .up, .up, .up], by decide⟩).1.1 =
      ![.down, .up, .up, .level, .up, .down, .down, .level] := by
  decide

/-- Example `eg:illustrate_paths`: counts `|GRP 4 m|` for `m = 4, 3, 2, 1, 0` are
`1, 3, 6, 6, 3`. -/
theorem card_GRP_four :
    Fintype.card (GRP 4 4) = 1 ∧
      Fintype.card (GRP 4 3) = 3 ∧
      Fintype.card (GRP 4 2) = 6 ∧
      Fintype.card (GRP 4 1) = 6 ∧
      Fintype.card (GRP 4 0) = 3 := by
  have hpoly : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 4 =
      Polynomial.C 1 * Polynomial.X ^ 0 + Polynomial.C 4 * Polynomial.X ^ 1 +
        Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X ^ 3 +
        Polynomial.C 19 * Polynomial.X ^ 4 + Polynomial.C 16 * Polynomial.X ^ 5 +
        Polynomial.C 10 * Polynomial.X ^ 6 + Polynomial.C 4 * Polynomial.X ^ 7 +
        Polynomial.C 1 * Polynomial.X ^ 8 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one]; ring
  simp only [card_GRP, hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  decide

/-! ## 3. Peaks, odd-height peaks, and 2-step block bijection (`lem:riordan-dyck`) -/

/-- A lattice point `(p, y)` on a generalized Dyck path `P` is a **peak** if step `p - 1` is
`.up` and step `p` is `.down`. -/
def IsPeakAt {n m : ℕ} (P : DyckPath n 0 m) (p : Fin (n + 1)) : Prop :=
  ∃ (i : Fin n) (hi : i.1 + 1 < n),
    p.1 = i.1 + 1 ∧ P.1.step i = .up ∧ P.1.step ⟨i.1 + 1, hi⟩ = .down

theorem isPeakAt_def {n m : ℕ} (P : DyckPath n 0 m) (p : Fin (n + 1)) :
    IsPeakAt P p ↔ ∃ (i : Fin n) (hi : i.1 + 1 < n),
      p.1 = i.1 + 1 ∧ P.1.step i = .up ∧ P.1.step ⟨i.1 + 1, hi⟩ = .down := by
  rw [IsPeakAt]

instance instDecidableIsPeakAt {n m : ℕ} (P : DyckPath n 0 m) (p : Fin (n + 1)) :
    Decidable (IsPeakAt P p) :=
  decidable_of_iff' _ (isPeakAt_def P p)

/-- Predicate asserting that `P` has at least one peak at an odd height. -/
def HasOddPeak {n m : ℕ} (P : DyckPath n 0 m) : Prop :=
  ∃ p : Fin (n + 1), IsPeakAt P p ∧ Odd (P.1.height p)

theorem hasOddPeak_def {n m : ℕ} (P : DyckPath n 0 m) :
    HasOddPeak P ↔ ∃ p : Fin (n + 1), IsPeakAt P p ∧ Odd (P.1.height p) := by
  rw [HasOddPeak]

instance instDecidableHasOddPeak {n m : ℕ} (P : DyckPath n 0 m) : Decidable (HasOddPeak P) :=
  decidable_of_iff' _ (hasOddPeak_def P)

/-- The set of 2-step block indices `j : Fin (n / 2)` where `P` has an `(.up, .down)` pair
`(2j, 2j + 1)`. -/
def oddPeakBlocks {n m : ℕ} (P : DyckPath n 0 m) : Finset (Fin (n / 2)) :=
  Finset.univ.filter fun j : Fin (n / 2) ↦
    P.1.step ⟨2 * j.1, by omega⟩ = .up ∧ P.1.step ⟨2 * j.1 + 1, by omega⟩ = .down

theorem oddPeakBlocks_def {n m : ℕ} (P : DyckPath n 0 m) :
    oddPeakBlocks P = Finset.univ.filter (fun j : Fin (n / 2) ↦
      P.1.step ⟨2 * j.1, by omega⟩ = .up ∧ P.1.step ⟨2 * j.1 + 1, by omega⟩ = .down) := by
  rw [oddPeakBlocks]

@[simp] theorem mem_oddPeakBlocks_iff {n m : ℕ} (P : DyckPath n 0 m) (j : Fin (n / 2)) :
    j ∈ oddPeakBlocks P ↔
      P.1.step ⟨2 * j.1, by omega⟩ = .up ∧ P.1.step ⟨2 * j.1 + 1, by omega⟩ = .down := by
  simp [oddPeakBlocks_def]

theorem dyckPath_height_mod_two {n m : ℕ} (P : DyckPath n 0 m) (t : Fin (n + 1)) :
    P.1.height t % 2 = t.1 % 2 := by
  induction t using Fin.induction with
  | zero => simp [MotzkinPath.height_zero]
  | succ i ih =>
    have hs := P.1.nextHeight?_height_castSucc i
    rw [motzkinStep_nextHeight?_some_iff] at hs
    cases hst : P.1.step i
    · rw [hst, uhdStepDelta_up] at hs
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
    · exact absurd hst (P.2 i)
    · rw [hst, uhdStepDelta_down] at hs
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega

private lemma dyckPath_even_height_two_mul {n m : ℕ} (P : DyckPath n 0 m) {k : ℕ} (hk : 2 * k ≤ n) :
    Even (P.1.height ⟨2 * k, by omega⟩) := by
  rw [Nat.even_iff, dyckPath_height_mod_two]; dsimp only; omega

private lemma dyckPath_odd_height_two_mul_add_one {n m : ℕ} (P : DyckPath n 0 m)
    {k : ℕ} (hk : 2 * k + 1 ≤ n) : Odd (P.1.height ⟨2 * k + 1, by omega⟩) := by
  rw [Nat.odd_iff, dyckPath_height_mod_two]; dsimp only; omega

theorem mem_oddPeakBlocks_iff_isPeakAt_odd {n m : ℕ} (P : DyckPath n 0 m) (j : Fin (n / 2)) :
    j ∈ oddPeakBlocks P ↔
      IsPeakAt P ⟨2 * j.1 + 1, by omega⟩ ∧ Odd (P.1.height ⟨2 * j.1 + 1, by omega⟩) := by
  have hjlt := j.isLt
  have hodd := dyckPath_odd_height_two_mul_add_one P (k := j.1) (by omega)
  rw [mem_oddPeakBlocks_iff, isPeakAt_def]
  constructor
  · rintro ⟨hu, hd⟩
    exact ⟨⟨⟨2 * j.1, by omega⟩, by dsimp only; omega, rfl, hu, hd⟩, hodd⟩
  · rintro ⟨⟨i, hi, hp, hu, hd⟩, _⟩
    dsimp only at hp
    have hieq : i = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hi1eq : (⟨i.1 + 1, hi⟩ : Fin n) = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [← hieq, ← hi1eq]; exact ⟨hu, hd⟩

theorem isPeakAt_and_odd_iff_exists_mem_oddPeakBlocks {n m : ℕ} (P : DyckPath n 0 m)
    (p : Fin (n + 1)) :
    (IsPeakAt P p ∧ Odd (P.1.height p)) ↔
      ∃ j ∈ oddPeakBlocks P, p.1 = 2 * j.1 + 1 := by
  constructor
  · rintro ⟨hp, hodd⟩
    rcases (isPeakAt_def P p).mp hp with ⟨i, hi, hpi, hu, hd⟩
    have hmod : P.1.height p % 2 = 1 := Nat.odd_iff.mp hodd
    rw [dyckPath_height_mod_two] at hmod
    let j : Fin (n / 2) := ⟨i.1 / 2, by omega⟩
    have h1 : (⟨2 * j.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
    have h2 : (⟨2 * j.1 + 1, by omega⟩ : Fin n) = ⟨i.1 + 1, hi⟩ := Fin.ext (by dsimp [j]; omega)
    refine ⟨j, (mem_oddPeakBlocks_iff P j).mpr ⟨h1 ▸ hu, h2 ▸ hd⟩, by dsimp [j]; omega⟩
  · rintro ⟨j, hj, hpj⟩
    have hp : p = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext hpj
    simpa [hp] using (mem_oddPeakBlocks_iff_isPeakAt_odd P j).mp hj

theorem hasOddPeak_iff_oddPeakBlocks_nonempty {n m : ℕ} (P : DyckPath n 0 m) :
    HasOddPeak P ↔ (oddPeakBlocks P).Nonempty := by
  rw [hasOddPeak_def]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨j, hj, _⟩ := (isPeakAt_and_odd_iff_exists_mem_oddPeakBlocks P p).mp hp; exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨2 * j.1 + 1, by omega⟩, (mem_oddPeakBlocks_iff_isPeakAt_odd P j).mp hj⟩

theorem oddPeakBlocks_eq_empty_iff_not_hasOddPeak {n m : ℕ} (P : DyckPath n 0 m) :
    oddPeakBlocks P = ∅ ↔ ¬ HasOddPeak P := by
  rw [hasOddPeak_iff_oddPeakBlocks_nonempty, Finset.not_nonempty_iff_eq_empty]

private def expandStepPair : MotzkinStep → MotzkinStep × MotzkinStep
  | .up => (.up, .up)
  | .down => (.down, .down)
  | .level => (.down, .up)

private def collapseStepPair : MotzkinStep × MotzkinStep → MotzkinStep
  | (.up, .up) => .up
  | (.down, .down) => .down
  | _ => .level

private def expandWord {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) : Fin (2 * ℓ) → MotzkinStep :=
  fun i ↦ if i.1 % 2 = 0 then (expandStepPair (w ⟨i.1 / 2, by omega⟩)).1
    else (expandStepPair (w ⟨i.1 / 2, by omega⟩)).2

private def collapseWord {ℓ : ℕ} (w : Fin (2 * ℓ) → MotzkinStep) : Fin ℓ → MotzkinStep :=
  fun j ↦ collapseStepPair (w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩)

private lemma expandWord_even {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) {q : ℕ} (hq : q < ℓ) :
    expandWord w ⟨2 * q, by omega⟩ = (expandStepPair (w ⟨q, hq⟩)).1 := by
  simp only [expandWord, show (2 * q) % 2 = 0 by omega, ↓reduceIte]
  congr 3; exact Fin.ext (by dsimp only; omega)

private lemma expandWord_odd {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) {q : ℕ} (hq : q < ℓ) :
    expandWord w ⟨2 * q + 1, by omega⟩ = (expandStepPair (w ⟨q, hq⟩)).2 := by
  simp only [expandWord, show (2 * q + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
  congr 3; exact Fin.ext (by dsimp only; omega)

private lemma collapseWord_expandWord {ℓ : ℕ} (w : Fin ℓ → MotzkinStep) :
    collapseWord (expandWord w) = w := by
  funext j; simp only [collapseWord, expandWord_even w j.isLt, expandWord_odd w j.isLt]
  cases w j <;> rfl

private lemma expandWord_collapseWord {ℓ : ℕ} {w : Fin (2 * ℓ) → MotzkinStep}
    (hdyck : ∀ i : Fin (2 * ℓ), w i ≠ .level)
    (hno : ∀ j : Fin ℓ, ¬ (w ⟨2 * j.1, by omega⟩ = .up ∧ w ⟨2 * j.1 + 1, by omega⟩ = .down)) :
    expandWord (collapseWord w) = w := by
  funext i
  have hq : i.1 / 2 < ℓ := by omega
  have hnoq : ¬ (w ⟨2 * (i.1 / 2), by omega⟩ = .up ∧ w ⟨2 * (i.1 / 2) + 1, by omega⟩ = .down) :=
    hno ⟨i.1 / 2, hq⟩
  have hd1 := hdyck ⟨2 * (i.1 / 2), by omega⟩
  have hd2 := hdyck ⟨2 * (i.1 / 2) + 1, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
  · have hi : i = ⟨2 * (i.1 / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi, expandWord_even _ hq, collapseWord]
    cases ha : w ⟨2 * (i.1 / 2), by omega⟩ with
    | level => exact absurd ha hd1
    | up =>
      cases hb : w ⟨2 * (i.1 / 2) + 1, by omega⟩ with
      | up => rfl
      | level => exact absurd hb hd2
      | down => exact absurd ⟨ha, hb⟩ hnoq
    | down =>
      cases hb : w ⟨2 * (i.1 / 2) + 1, by omega⟩ with
      | level => exact absurd hb hd2
      | up => simp [collapseStepPair, expandStepPair]
      | down => simp [collapseStepPair, expandStepPair]
  · have hi : i = ⟨2 * (i.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi, expandWord_odd _ hq, collapseWord]
    cases ha : w ⟨2 * (i.1 / 2), by omega⟩ with
    | level => exact absurd ha hd1
    | up =>
      cases hb : w ⟨2 * (i.1 / 2) + 1, by omega⟩ with
      | up => rfl
      | level => exact absurd hb hd2
      | down => exact absurd ⟨ha, hb⟩ hnoq
    | down =>
      cases hb : w ⟨2 * (i.1 / 2) + 1, by omega⟩ with
      | level => exact absurd hb hd2
      | up => simp [collapseStepPair, expandStepPair]
      | down => simp [collapseStepPair, expandStepPair]

private lemma uhdHeight_expandWord_even {ℓ : ℕ} (w : Fin ℓ → MotzkinStep)
    (q : ℕ) (hq : q ≤ ℓ) :
    uhdHeight (expandWord w) ⟨2 * q, by omega⟩ = 2 * uhdHeight w ⟨q, by omega⟩ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (⟨2 * (q + 1), by omega⟩ : Fin (2 * ℓ + 1)) = ⟨2 * q + 2, by omega⟩ from
        Fin.ext (by dsimp only; omega),
      uhdHeight_nat_add_two (expandWord w) (k := 2 * q) (by omega), ih (by omega),
      uhdHeight_nat_succ w (by omega), expandWord_even w (by omega), expandWord_odd w (by omega)]
    cases w ⟨q, by omega⟩ <;> simp [expandStepPair] <;> ring

private lemma uhdHeight_collapseWord_eq {ℓ : ℕ} {w : Fin (2 * ℓ) → MotzkinStep}
    (hdyck : ∀ i : Fin (2 * ℓ), w i ≠ .level)
    (hno : ∀ j : Fin ℓ, ¬ (w ⟨2 * j.1, by omega⟩ = .up ∧ w ⟨2 * j.1 + 1, by omega⟩ = .down))
    (t : Fin (ℓ + 1)) :
    2 * uhdHeight (collapseWord w) t = uhdHeight w ⟨2 * t.1, by omega⟩ := by
  induction t using Fin.induction with
  | zero => simp
  | succ q ih =>
    rw [uhdHeight_succ,
      show (⟨2 * q.succ.1, by omega⟩ : Fin (2 * ℓ + 1)) = ⟨2 * q.1 + 2, by omega⟩ from
        Fin.ext (by simp; omega),
      uhdHeight_nat_add_two w (k := 2 * q.1) (by omega), mul_add, ih, collapseWord]
    have hnoq : ¬ (w ⟨2 * q.1, by omega⟩ = .up ∧ w ⟨2 * q.1 + 1, by omega⟩ = .down) := hno q
    have hd1 := hdyck ⟨2 * q.1, by omega⟩
    have hd2 := hdyck ⟨2 * q.1 + 1, by omega⟩
    cases hw1 : w ⟨2 * q.1, by omega⟩ with
    | level => exact absurd hw1 hd1
    | up =>
      cases hw2 : w ⟨2 * q.1 + 1, by omega⟩ with
      | up => simp [collapseStepPair]; ring
      | level => exact absurd hw2 hd2
      | down => exact absurd ⟨hw1, hw2⟩ hnoq
    | down =>
      cases hw2 : w ⟨2 * q.1 + 1, by omega⟩ with
      | up => simp [collapseStepPair]
      | level => exact absurd hw2 hd2
      | down => simp [collapseStepPair]; ring

/-- **2-Step block bijection** (`lem:riordan-dyck`): `GRP ℓ (ℓ - k)` is in bijection with
generalized Dyck paths `NLP (2 * ℓ) k` having no odd-height peaks (`oddPeakBlocks Q = ∅`). -/
def riordanDyckEquiv (ℓ k : ℕ) (hk : k ≤ ℓ) :
    GRP ℓ (ℓ - k) ≃ { Q : NLP (2 * ℓ) k // oddPeakBlocks Q = ∅ } where
  toFun P :=
    let w := expandWord P.1.step
    have hnn : ∀ t : Fin (2 * ℓ + 1), 0 ≤ (0 : ℤ) + uhdHeight w t := fun t ↦ by
      rw [zero_add]
      rcases Nat.even_or_odd' t.1 with ⟨q, hq | hq⟩
      · rw [show t = ⟨2 * q, by omega⟩ from Fin.ext (by dsimp only; omega),
          uhdHeight_expandWord_even P.1.step q (by omega)]
        have hh := motzkinPath_intCast_height P.1 ⟨q, by omega⟩
        simp only [Nat.cast_zero, zero_add] at hh; linarith
      · let j : Fin ℓ := ⟨q, by omega⟩
        rw [show t = ⟨2 * q + 1, by omega⟩ from Fin.ext (by dsimp only; omega),
          uhdHeight_nat_succ w (by omega), uhdHeight_expandWord_even P.1.step q (by omega),
          show w ⟨2 * q, by omega⟩ = (expandStepPair (P.1.step j)).1 from
            expandWord_even P.1.step j.isLt]
        have hh := motzkinPath_intCast_height P.1 j.castSucc
        rw [Nat.cast_zero, zero_add] at hh
        rw [show (⟨q, by omega⟩ : Fin (ℓ + 1)) = j.castSucc from rfl, ← hh]
        cases hps : P.1.step j with
        | up => simp [expandStepPair]; omega
        | level =>
          have hpos : 0 < P.1.height j.castSucc := Nat.pos_of_ne_zero fun hz ↦ P.2 j hz hps
          simp [expandStepPair]; omega
        | down =>
          have hnxt := P.1.nextHeight?_height_castSucc j
          rw [hps, MotzkinStep.nextHeight?_down] at hnxt
          have hpos : 1 ≤ P.1.height j.castSucc := by split_ifs at hnxt; omega
          simp [expandStepPair]; omega
    have hend : (0 : ℤ) + uhdEndHeight w = (2 * ℓ - 2 * k : ℕ) := by
      have he := motzkinPath_intCast_end P.1
      rw [zero_add, ← uhdHeight_last, show Fin.last (2 * ℓ) = ⟨2 * ℓ, by omega⟩ from rfl,
        uhdHeight_expandWord_even P.1.step ℓ le_rfl,
        show (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) = Fin.last ℓ from rfl, uhdHeight_last]
      omega
    have hdyck : (motzkinPathOfWord 0 (2 * ℓ - 2 * k) w hnn hend).IsDyck := by
      rw [MotzkinPath.isDyck_iff, motzkinPathOfWord_step]
      intro i; simp only [w, expandWord]
      cases P.1.step ⟨i.1 / 2, by omega⟩ <;> split_ifs <;> simp [expandStepPair]
    ⟨⟨motzkinPathOfWord 0 (2 * ℓ - 2 * k) w hnn hend, hdyck⟩, by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      rw [mem_oddPeakBlocks_iff, motzkinPathOfWord_step] at hj
      let j' : Fin ℓ := ⟨j.1, by omega⟩
      rw [show w ⟨2 * j.1, by omega⟩ = (expandStepPair (P.1.step j')).1 from
          expandWord_even P.1.step j'.isLt,
        show w ⟨2 * j.1 + 1, by omega⟩ = (expandStepPair (P.1.step j')).2 from
          expandWord_odd P.1.step j'.isLt] at hj
      cases hps : P.1.step j' <;> simp [hps, expandStepPair] at hj⟩
  invFun Q :=
    let w := collapseWord Q.1.1.step
    have hno : ∀ j : Fin ℓ,
        ¬ (Q.1.1.step ⟨2 * j.1, by omega⟩ = .up ∧
          Q.1.1.step ⟨2 * j.1 + 1, by omega⟩ = .down) := fun j h ↦ by
      have hm : (⟨j.1, by omega⟩ : Fin (2 * ℓ / 2)) ∈ oddPeakBlocks Q.1 :=
        (mem_oddPeakBlocks_iff Q.1 _).mpr h
      rw [Q.2] at hm; exact Finset.notMem_empty _ hm
    have hcol := uhdHeight_collapseWord_eq Q.1.2 hno
    have hnn : ∀ t : Fin (ℓ + 1), 0 ≤ (0 : ℤ) + uhdHeight w t := fun t ↦ by
      have hc := hcol t
      have hh := motzkinPath_intCast_height Q.1.1 ⟨2 * t.1, by omega⟩
      dsimp only [w]; simp only [Nat.cast_zero, zero_add] at hh; omega
    have hend : (0 : ℤ) + uhdEndHeight w = (ℓ - k : ℕ) := by
      have hc := hcol (Fin.last ℓ)
      have he := motzkinPath_intCast_end Q.1.1
      rw [uhdHeight_last, show (⟨2 * (Fin.last ℓ).1, by omega⟩ : Fin (2 * ℓ + 1)) =
          Fin.last (2 * ℓ) from rfl, uhdHeight_last] at hc
      dsimp only [w]; omega
    ⟨motzkinPathOfWord 0 (ℓ - k) w hnn hend, fun t ht hlev ↦ by
      have hstep := motzkinPathOfWord_step 0 (ℓ - k) w hnn hend
      rw [hstep] at hlev
      have hh := motzkinPath_intCast_height (motzkinPathOfWord 0 (ℓ - k) w hnn hend) t.castSucc
      rw [hstep, ht] at hh
      have hc := hcol t.castSucc
      have hQ := motzkinPath_intCast_height Q.1.1 ⟨2 * t.1, by omega⟩
      dsimp only [w] at hh hc
      have hQ0 : Q.1.1.height ⟨2 * t.1, by omega⟩ = 0 := by
        simp only [Fin.val_castSucc, Nat.cast_zero, zero_add] at hh hc hQ; omega
      have hnxt := Q.1.1.nextHeight?_height_castSucc ⟨2 * t.1, by omega⟩
      have hd1 := Q.1.2 ⟨2 * t.1, by omega⟩
      have hd2 := Q.1.2 ⟨2 * t.1 + 1, by omega⟩
      have hnoq := hno t
      have hqstep : Q.1.1.step ⟨2 * t.1, by omega⟩ = .down := by
        simp only [w, collapseWord] at hlev
        cases ha : Q.1.1.step ⟨2 * t.1, by omega⟩ with
        | down => rfl
        | level => exact absurd ha hd1
        | up =>
          cases hb : Q.1.1.step ⟨2 * t.1 + 1, by omega⟩ with
          | level => exact absurd hb hd2
          | down => exact absurd ⟨ha, hb⟩ hnoq
          | up => rw [ha, hb] at hlev; simp [collapseStepPair] at hlev
      change (Q.1.1.step ⟨2 * t.1, by omega⟩).nextHeight?
        (Q.1.1.height ⟨2 * t.1, by omega⟩) = _ at hnxt
      rw [hqstep, hQ0, MotzkinStep.nextHeight?_down_zero] at hnxt
      cases hnxt⟩
  left_inv P := GRP.ext (MotzkinPath.step_injective (by
    simp only [motzkinPathOfWord_step, collapseWord_expandWord]))
  right_inv Q := Subtype.ext (Subtype.ext (MotzkinPath.step_injective (by
    simp only [motzkinPathOfWord_step]
    exact expandWord_collapseWord Q.1.2 fun j h ↦ by
      have hm : (⟨j.1, by omega⟩ : Fin (2 * ℓ / 2)) ∈ oddPeakBlocks Q.1 :=
        (mem_oddPeakBlocks_iff Q.1 _).mpr h
      rw [Q.2] at hm; exact Finset.notMem_empty _ hm)))

theorem card_NLP_noOddPeak (ℓ k : ℕ) (hk : k ≤ ℓ) :
    Fintype.card { Q : NLP (2 * ℓ) k // oddPeakBlocks Q = ∅ } = Fintype.card (GRP ℓ (ℓ - k)) :=
  (Fintype.card_congr (riordanDyckEquiv ℓ k hk)).symm

/-- Worked diagram witness (`fig:riordan4_2` and `fig:riordan4_2-up-down`, `draft.tex:1272-1339`):
the six Generalized Riordan paths in `GRP 4 2` (`UUHH`, `UHHU`, `UHUH`, `UUUD`, `UUDU`, `UDUU`)
map under `riordanDyckEquiv 4 2` to the six odd-peak-free generalized Dyck paths in `NLP 8 2`
(`UUUUDUDU`, `UUDUDUUU`, `UUDUUUDU`, `UUUUUUDD`, `UUUUDDUU`, `UUDDUUUU`). -/
theorem riordanDyck_example_four_two :
    let mkGRP (w : Fin 4 → MotzkinStep)
        (hnn : ∀ t : Fin 5, 0 ≤ (0 : ℤ) + uhdHeight w t)
        (hend : (0 : ℤ) + uhdEndHeight w = (2 : ℕ))
        (h0 : ∀ t : Fin 4, (motzkinPathOfWord 0 2 w hnn hend).height t.castSucc = 0 →
          (motzkinPathOfWord 0 2 w hnn hend).step t ≠ .level) : GRP 4 2 :=
      ⟨motzkinPathOfWord 0 2 w hnn hend, h0⟩
    (riordanDyckEquiv 4 2 (by omega)
        (mkGRP ![.up, .up, .level, .level] (by decide) (by decide) (by decide))).1.1.step =
      ![.up, .up, .up, .up, .down, .up, .down, .up] ∧
    (riordanDyckEquiv 4 2 (by omega)
        (mkGRP ![.up, .level, .level, .up] (by decide) (by decide) (by decide))).1.1.step =
      ![.up, .up, .down, .up, .down, .up, .up, .up] ∧
    (riordanDyckEquiv 4 2 (by omega)
        (mkGRP ![.up, .level, .up, .level] (by decide) (by decide) (by decide))).1.1.step =
      ![.up, .up, .down, .up, .up, .up, .down, .up] ∧
    (riordanDyckEquiv 4 2 (by omega)
        (mkGRP ![.up, .up, .up, .down] (by decide) (by decide) (by decide))).1.1.step =
      ![.up, .up, .up, .up, .up, .up, .down, .down] ∧
    (riordanDyckEquiv 4 2 (by omega)
        (mkGRP ![.up, .up, .down, .up] (by decide) (by decide) (by decide))).1.1.step =
      ![.up, .up, .up, .up, .down, .down, .up, .up] ∧
    (riordanDyckEquiv 4 2 (by omega)
        (mkGRP ![.up, .down, .up, .up] (by decide) (by decide) (by decide))).1.1.step =
      ![.up, .up, .down, .down, .up, .up, .up, .up] := by
  dsimp only [riordanDyckEquiv, Equiv.coe_fn_mk]
  simp only [motzkinPathOfWord_step]
  decide

end Papers.arxiv_2307_15985
