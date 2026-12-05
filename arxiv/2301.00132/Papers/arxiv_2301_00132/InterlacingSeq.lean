module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.RiggedConfigDefs
public import Papers.arxiv_2301_00132.SeatLinearization

/-!
# Interlacing Young Diagram Pairs and Seat Correspondence

Defines the growing sequence of interlacing Young diagrams `interlacingDiag`
($\mu^\uparrow(x), \mu^\downarrow(x)$), proves `colLen_interlacingDiag_eq_seatCount`, and
links interlacing indices to seat-load extrema.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Growing Sequence of Interlacing Young Diagrams -/

/-- Growing sequence of pairs of Young diagrams $(\mu^\uparrow(x), \mu^\downarrow(x))$ associated
to a half-line box-ball configuration $\eta \in \Omega$. -/
noncomputable def interlacingPairSeq (η : BBSConfig) : ℕ → YoungDiagram × YoungDiagram
  | 0 => (⊥, ⊥)
  | x + 1 =>
    let p := interlacingPairSeq η x
    if η (x + 1) then (p.1.incrementCol (p.1.interlacedUpIndex p.2), p.2)
    else match p.1.interlacedDownIndex p.2 with
      | ⊤ => (p.1, p.2)
      | (k₀ : ℕ) => (p.1, p.2.incrementCol k₀)

theorem interlacingPairSeq_def (η : BBSConfig) (x : ℕ) :
    interlacingPairSeq η x = match x with
      | 0 => (⊥, ⊥)
      | y + 1 =>
        let p := interlacingPairSeq η y
        if η (y + 1) then (p.1.incrementCol (p.1.interlacedUpIndex p.2), p.2)
        else match p.1.interlacedDownIndex p.2 with
          | ⊤ => (p.1, p.2)
          | (k₀ : ℕ) => (p.1, p.2.incrementCol k₀) := by cases x <;> rfl

@[simp, grind =]
theorem interlacingPairSeq_zero (η : BBSConfig) : interlacingPairSeq η 0 = (⊥, ⊥) := rfl
/-- Step recurrence for the interlacing Young-diagram pair `interlacingPairSeq η (x + 1)`. -/
theorem interlacingPairSeq_succ (η : BBSConfig) (x : ℕ) :
    interlacingPairSeq η (x + 1) =
      let p := interlacingPairSeq η x
      if η (x + 1) then (p.1.incrementCol (p.1.interlacedUpIndex p.2), p.2)
      else match p.1.interlacedDownIndex p.2 with
        | ⊤ => (p.1, p.2)
        | (k₀ : ℕ) => (p.1, p.2.incrementCol k₀) := rfl

/-- Polarized Young diagram $\mu^\sigma(x)$ projecting `interlacingPairSeq η x` to its first
component at `.up` and its second component at `.down`. -/
noncomputable def interlacingDiag (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) : YoungDiagram :=
  match σ with | .up => (interlacingPairSeq η x).1 | .down => (interlacingPairSeq η x).2

theorem interlacingDiag_def (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    interlacingDiag σ η x =
      match σ with | .up => (interlacingPairSeq η x).1 | .down => (interlacingPairSeq η x).2 := rfl

@[simp, grind =] theorem interlacingDiag_zero (σ : SeatPolarity) (η : BBSConfig) :
    interlacingDiag σ η 0 = ⊥ := by cases σ <;> rfl
/-- Upper interlacing diagram $\mu^\uparrow(x)$ as the first component of `interlacingPairSeq`. -/
theorem interlacingDiag_up (η : BBSConfig) (x : ℕ) :
    interlacingDiag .up η x = (interlacingPairSeq η x).1 := rfl
/-- Lower interlacing diagram $\mu^\downarrow(x)$ as `(interlacingPairSeq η x).2`. -/
theorem interlacingDiag_down (η : BBSConfig) (x : ℕ) :
    interlacingDiag .down η x = (interlacingPairSeq η x).2 := rfl
@[simp, grind =] theorem fst_interlacingPairSeq (η : BBSConfig) (x : ℕ) :
    (interlacingPairSeq η x).1 = interlacingDiag .up η x := rfl
@[simp, grind =] theorem snd_interlacingPairSeq (η : BBSConfig) (x : ℕ) :
    (interlacingPairSeq η x).2 = interlacingDiag .down η x := rfl

/-- Step recurrence for the upper interlacing diagram $\mu^\uparrow(x + 1)$. -/
theorem interlacingDiag_up_succ (η : BBSConfig) (x : ℕ) :
    interlacingDiag .up η (x + 1) =
      if η (x + 1) then
        (interlacingDiag .up η x).incrementCol
          ((interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x))
      else interlacingDiag .up η x := by
  rw [interlacingDiag_up, interlacingPairSeq_succ]; dsimp only
  rw [fst_interlacingPairSeq, snd_interlacingPairSeq]; cases η (x + 1) <;> [skip; simp]
  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  cases (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) <;> rfl

/-- Step recurrence for the lower interlacing diagram $\mu^\downarrow(x + 1)$. -/
theorem interlacingDiag_down_succ (η : BBSConfig) (x : ℕ) :
    interlacingDiag .down η (x + 1) =
      if η (x + 1) then interlacingDiag .down η x
      else match (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) with
        | ⊤ => interlacingDiag .down η x
        | (k₀ : ℕ) => (interlacingDiag .down η x).incrementCol k₀ := by
  rw [interlacingDiag_down, interlacingPairSeq_succ]; dsimp only
  rw [fst_interlacingPairSeq, snd_interlacingPairSeq]; cases η (x + 1) <;> [skip; simp]
  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  cases (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) <;> rfl

/-- Prefix locality of `interlacingPairSeq`: $(\mu^\uparrow(x), \mu^\downarrow(x))$ depends only on
$\eta(1), \dots, \eta(x)$. -/
theorem interlacingPairSeq_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) :
    interlacingPairSeq η₁ x = interlacingPairSeq η₂ x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [interlacingPairSeq_succ, interlacingPairSeq_succ,
      ih (fun y hy1 hyx ↦ h y hy1 (by omega)), h (x + 1) (by omega) le_rfl]

/-- Prefix locality of `interlacingDiag`: $\mu^\sigma(x)$ depends only on
$\eta(1), \dots, \eta(x)$. -/
theorem interlacingDiag_congr {η₁ η₂ : BBSConfig} {x : ℕ}
    (h : ∀ y, 1 ≤ y → y ≤ x → η₁ y = η₂ y) (σ : SeatPolarity) :
    interlacingDiag σ η₁ x = interlacingDiag σ η₂ x := by
  rw [interlacingDiag_def, interlacingDiag_def, interlacingPairSeq_congr h]

/-- At every lattice site $x \in \mathbb{N}$, $\mu^\uparrow(x)$ is interlaced by
$\mu^\downarrow(x)$. -/
theorem interlacingDiag_interlacedBy (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).InterlacedBy (interlacingDiag .down η x) := by
  induction x with
  | zero =>
    rw [interlacingDiag_zero, interlacingDiag_zero, PaperLib.YoungDiagram.interlacedBy_iff_colLen]
    simp
  | succ x ih =>
    rw [interlacingDiag_up_succ, interlacingDiag_down_succ]
    cases hη : η (x + 1)
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      cases hk₀ : (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) with
      | top => exact ih
      | coe k₀ => exact PaperLib.YoungDiagram.InterlacedBy.interlacedBy_incrementCol ih hk₀
    · simp only [↓reduceIte]; exact PaperLib.YoungDiagram.InterlacedBy.incrementCol_interlacedBy ih

/-! ### 2. Seat-Interlacing Correspondence -/

/-- Successor-indexed conjugate column-length formula:
$(\mu^\sigma(x))'_k = \sum_{y=1}^x \eta_{k+1}^\sigma(y)$. -/
theorem colLen_interlacingDiag_eq_seatCount_succ (σ : SeatPolarity) (η : BBSConfig) (x k : ℕ) :
    (interlacingDiag σ η x).colLen k = seatCount (k + 1) σ η x := by
  revert σ k
  induction x with
  | zero => intro σ k; simp
  | succ x ih =>
    have hint := interlacingDiag_interlacedBy η x
    have hload : ∀ m : ℕ,
        (interlacingDiag .up η x).colLen m - (interlacingDiag .down η x).colLen m =
          seatLoad (m + 1) η x := fun m ↦ by
      have hle := PaperLib.YoungDiagram.InterlacedBy.colLen_le hint m
      have hdiff := seatCount_up_sub_down_eq_seatLoad (m + 1) η x
      rw [← ih .up m, ← ih .down m] at hdiff; omega
    intro σ k; rw [seatCount_succ]
    cases hη : η (x + 1)
    · cases hk₀ : (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) with
      | top =>
        have heq_diag :=
          (PaperLib.YoungDiagram.InterlacedBy.interlacedDownIndex_eq_top_iff hint).mp hk₀
        have hW0 : carrierLoad ⊤ η x = 0 := by
          rw [carrierLoad_top_eq_sum_seatLoad]
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hm := hload (l - 1)
          rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hl).1, heq_diag, Nat.sub_self] at hm
          exact hm.symm
        have hrec : isRecord η (x + 1) = true := by
          rw [isRecord_succ, hη, Bool.not_false, Bool.true_and, decide_eq_true_eq]; exact hW0
        have hnotseat : isSeat (k + 1) σ η (x + 1) = false := by
          cases hs : isSeat (k + 1) σ η (x + 1) <;>
            [rfl; exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec) Bool.false_ne_true]
        cases σ
        · rw [interlacingDiag_up_succ, hη, ite_eq_right Bool.false_ne_true, ih .up k, hnotseat,
            Bool.toNat_false, add_zero]
        · rw [interlacingDiag_down_succ, hη, ite_eq_right Bool.false_ne_true, hk₀]
          change (interlacingDiag .down η x).colLen k = _
          rw [ih .down k, hnotseat, Bool.toNat_false, add_zero]
      | coe k₀ =>
        have hk₀_load : seatLoad (k₀ + 1) η x = 1 := by
          have :=
            PaperLib.YoungDiagram.InterlacedBy.colLen_eq_add_one_of_interlacedDownIndex_eq_coe
              hint hk₀
          have := hload k₀; omega
        have hall_lt : ∀ l ∈ Finset.Icc 1 k₀, seatLoad l η x = 0 := fun l hl ↦ by
          rw [Finset.mem_Icc] at hl
          have hc :=
            PaperLib.YoungDiagram.InterlacedBy.colLen_eq_of_lt_of_interlacedDownIndex_eq_coe
              hint hk₀ (by omega : l - 1 < k₀)
          have hm := hload (l - 1); rw [Nat.sub_add_cancel hl.1, hc, Nat.sub_self] at hm
          exact hm.symm
        have hdyn := seatLoad_succ_eq_dynamics (by omega : 1 ≤ k₀ + 1) η x
        have hprod : (∏ l ∈ Finset.Icc 1 k₀, (1 - (seatLoad l η x : ℤ))) = 1 :=
          (Finset.prod_congr rfl fun l hl ↦ by simp [hall_lt l hl]).trans Finset.prod_const_one
        rw [Nat.add_sub_cancel, hη, Bool.toNat_false, Nat.cast_zero, hk₀_load, Nat.cast_one,
          hprod] at hdyn
        have hseat_k₀ : isSeat (k₀ + 1) .down η (x + 1) = true :=
          isSeat_down_eq_true_iff.mpr ⟨by omega, by omega, by simpa using hk₀_load, by omega⟩
        cases σ
        · have hnot : isSeat (k + 1) .up η (x + 1) = false := by
            cases hs : isSeat (k + 1) .up η (x + 1) <;>
              [rfl; exact absurd (isSeat_unique hs hseat_k₀).2 SeatPolarity.noConfusion]
          rw [interlacingDiag_up_succ, hη, ite_eq_right Bool.false_ne_true, ih .up k, hnot,
            Bool.toNat_false, add_zero]
        · rw [interlacingDiag_down_succ, hη, ite_eq_right Bool.false_ne_true, hk₀]
          dsimp only [YoungDiagram.incrementCol]
          rw [PaperLib.YoungDiagram.colLen_incrementCol
            (PaperLib.YoungDiagram.InterlacedBy.addable_of_interlacedDownIndex_eq_coe hint hk₀) k,
            ih .down k]
          by_cases hkk₀ : k = k₀
          · subst hkk₀; simp [hseat_k₀]
          · have hnot : isSeat (k + 1) .down η (x + 1) = false := by
              cases hs : isSeat (k + 1) .down η (x + 1) <;>
                [rfl; (have := (isSeat_unique hs hseat_k₀).1; omega)]
            rw [ite_eq_right hkk₀, hnot, Bool.toNat_false]
    · set k₀ := (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x)
      have hk₀_load : seatLoad (k₀ + 1) η x = 0 := by
        have hc := PaperLib.YoungDiagram.colLen_interlacedUpIndex
          (interlacingDiag .up η x) (interlacingDiag .down η x)
        have := hload k₀
        change (interlacingDiag .up η x).colLen k₀ = (interlacingDiag .down η x).colLen k₀ at hc
        omega
      have hall_lt : ∀ l ∈ Finset.Icc 1 k₀, seatLoad l η x = 1 := fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        have :=
          PaperLib.YoungDiagram.InterlacedBy.colLen_eq_add_one_of_lt_interlacedUpIndex
            hint (by omega : l - 1 < k₀)
        have hm := hload (l - 1); rw [Nat.sub_add_cancel hl.1] at hm; omega
      have hdyn := seatLoad_succ_eq_dynamics (by omega : 1 ≤ k₀ + 1) η x
      have hprod : (∏ l ∈ Finset.Icc 1 k₀, (seatLoad l η x : ℤ)) = 1 :=
        (Finset.prod_congr rfl fun l hl ↦ by simp [hall_lt l hl]).trans Finset.prod_const_one
      rw [Nat.add_sub_cancel, hη, Bool.toNat_true, Nat.cast_one, hk₀_load, Nat.cast_zero,
        hprod] at hdyn
      have hseat_k₀ : isSeat (k₀ + 1) .up η (x + 1) = true :=
        isSeat_up_eq_true_iff.mpr ⟨by omega, by omega, by simpa using hk₀_load, by omega⟩
      cases σ
      · rw [interlacingDiag_up_succ, hη, ite_eq_left rfl]
        dsimp only [YoungDiagram.incrementCol]
        rw [PaperLib.YoungDiagram.colLen_incrementCol
          (PaperLib.YoungDiagram.InterlacedBy.addable_interlacedUpIndex hint) k, ih .up k]
        change seatCount (k + 1) .up η x + (if k = k₀ then 1 else 0) = _
        by_cases hkk₀ : k = k₀
        · rw [ite_eq_left hkk₀, hkk₀, hseat_k₀, Bool.toNat_true]
        · have hnot : isSeat (k + 1) .up η (x + 1) = false := by
            cases hs : isSeat (k + 1) .up η (x + 1) <;>
              [rfl; (have := (isSeat_unique hs hseat_k₀).1; omega)]
          rw [ite_eq_right hkk₀, hnot, Bool.toNat_false]
      · have hnot : isSeat (k + 1) .down η (x + 1) = false := by
          cases hs : isSeat (k + 1) .down η (x + 1) <;>
            [rfl; exact absurd (isSeat_unique hs hseat_k₀).2 SeatPolarity.noConfusion]
        rw [interlacingDiag_down_succ, hη, ite_eq_left rfl, ih .down k, hnot,
          Bool.toNat_false, add_zero]

/-- Conjugate column-length formula for `interlacingDiag`: for $k \ge 1$,
$(\mu^\sigma(x))'_{k-1} = \sum_{y=1}^x \eta_k^\sigma(y)$. -/
theorem colLen_interlacingDiag_eq_seatCount (σ : SeatPolarity) (η : BBSConfig) (x : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    (interlacingDiag σ η x).colLen (k - 1) = seatCount k σ η x := by
  rw [colLen_interlacingDiag_eq_seatCount_succ, Nat.sub_add_cancel hk]

/-- Seat carrier occupancy as column-length difference ($1 \le l$):
$\mathcal{W}_l(x) = (\mu^\uparrow(x))'_{l-1} - (\mu^\downarrow(x))'_{l-1}$. -/
theorem seatLoad_eq_colLen_interlacingDiag_sub {l : ℕ} (hl : 1 ≤ l) (η : BBSConfig) (x : ℕ) :
    seatLoad l η x =
      (interlacingDiag .up η x).colLen (l - 1) - (interlacingDiag .down η x).colLen (l - 1) := by
  have hle :=
    PaperLib.YoungDiagram.InterlacedBy.colLen_le (interlacingDiag_interlacedBy η x) (l - 1)
  have hdiff := seatCount_up_sub_down_eq_seatLoad l η x
  rw [← colLen_interlacingDiag_eq_seatCount .up η x hl,
    ← colLen_interlacingDiag_eq_seatCount .down η x hl] at hdiff; omega

/-- Successor-indexed column-difference formula:
$\mathcal{W}_{k+1}(x) = (\mu^\uparrow(x))'_k - (\mu^\downarrow(x))'_k$. -/
theorem seatLoad_succ_eq_colLen_interlacingDiag_sub (k : ℕ) (η : BBSConfig) (x : ℕ) :
    seatLoad (k + 1) η x =
      (interlacingDiag .up η x).colLen k - (interlacingDiag .down η x).colLen k :=
  seatLoad_eq_colLen_interlacingDiag_sub (Nat.le_add_left 1 k) η x

/-- Seat multiplicity equals row multiplicity of the polarized Young diagram. -/
theorem seatMult_eq_rowMult_interlacingDiag (k : ℕ) (σ : SeatPolarity) (η : BBSConfig) (x : ℕ) :
    seatMult k σ η x = (interlacingDiag σ η x).rowMult k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hdiff := (interlacingDiag σ η x).colLen_sub_colLen_add_eq_sum_rowMult (k - 1) 1
    rw [Nat.sub_add_cancel hk, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_add_cancel hk] at hdiff
    rw [← hdiff, colLen_interlacingDiag_eq_seatCount σ η x hk,
      colLen_interlacingDiag_eq_seatCount_succ, seatMult_of_pos hk]

/-- For $1 \le k$, $m_k^\sigma(x) = (\mu^\sigma(x))'_{k-1} - (\mu^\sigma(x))'_k$. -/
theorem seatMult_eq_colLen_interlacingDiag_sub {k : ℕ} (hk : 1 ≤ k) (σ : SeatPolarity)
    (η : BBSConfig) (x : ℕ) :
    seatMult k σ η x =
      (interlacingDiag σ η x).colLen (k - 1) - (interlacingDiag σ η x).colLen k := by
  rw [seatMult_of_pos hk, colLen_interlacingDiag_eq_seatCount σ η x hk,
    colLen_interlacingDiag_eq_seatCount_succ]

/-- Upward column-coincidence index $k^\uparrow(x)$ as $\inf \{k \in \mathbb{N} \mid
\mathcal{W}_{k+1}(x) = 0\}$. -/
theorem interlacedUpIndex_eq_sInf_seatLoad (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x) =
      sInf {k : ℕ | seatLoad (k + 1) η x = 0} := by
  dsimp only [YoungDiagram.interlacedUpIndex]
  rw [PaperLib.YoungDiagram.interlacedUpIndex_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, seatLoad_succ_eq_colLen_interlacingDiag_sub]
  have := PaperLib.YoungDiagram.InterlacedBy.colLen_le (interlacingDiag_interlacedBy η x) k; omega

/-- Upward column-coincidence index $k^\uparrow(x)$ as $\sup \{k \in \mathbb{N} \mid
\forall l \in [1, k],\, \mathcal{W}_l(x) = 1\}$. -/
theorem interlacedUpIndex_eq_sSup_seatLoad (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).interlacedUpIndex (interlacingDiag .down η x) =
      sSup {k : ℕ | ∀ l ∈ Finset.Icc 1 k, seatLoad l η x = 1} := by
  rw [interlacedUpIndex_eq_sInf_seatLoad]
  set S := {k : ℕ | seatLoad (k + 1) η x = 0}
  have hSne : S.Nonempty := ⟨x, seatLoad_eq_zero_of_gt η (Nat.lt_succ_self x)⟩
  have hk₀_mem : sInf S ∈ S := Nat.sInf_mem hSne
  change seatLoad (sInf S + 1) η x = 0 at hk₀_mem
  have hset : {k : ℕ | ∀ l ∈ Finset.Icc 1 k, seatLoad l η x = 1} = Set.Iic (sInf S) := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    refine ⟨fun hall ↦ ?_, fun hle l hl ↦ ?_⟩
    · by_contra hgt
      have h1 := hall (sInf S + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
    · rw [Finset.mem_Icc] at hl
      have hnot : l - 1 ∉ S := Nat.notMem_of_lt_sInf (by omega : l - 1 < sInf S)
      simp only [S, Set.mem_ofPred_eq, Nat.sub_add_cancel hl.1] at hnot
      rcases seatLoad_eq_zero_or_one l η x with h0 | h1 <;> [exact absurd h0 hnot; exact h1]
  rw [hset, csSup_Iic]

/-- Downward column-strictness index $k^\downarrow(x)$ in $\mathbb{N}_\infty$ as the infimum of
$k \in \mathbb{N}$ with $\mathcal{W}_{k+1}(x) = 1$. -/
theorem interlacedDownIndex_eq_sInf_seatLoad (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) =
      sInf ((↑) '' {k : ℕ | seatLoad (k + 1) η x = 1}) := by
  dsimp only [YoungDiagram.interlacedDownIndex]
  rw [PaperLib.YoungDiagram.interlacedDownIndex_def]; congr 2; ext k
  simp only [Set.mem_ofPred_eq, seatLoad_succ_eq_colLen_interlacingDiag_sub]
  have := PaperLib.YoungDiagram.InterlacedBy.colLen_le (interlacingDiag_interlacedBy η x) k
  have := PaperLib.YoungDiagram.InterlacedBy.le_colLen_add_one (interlacingDiag_interlacedBy η x) k
  omega

/-- Supremum characterization of $k^\downarrow(x)$ in $\mathbb{N}_\infty$. -/
theorem interlacedDownIndex_eq_sSup_seatLoad (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) =
      sSup {k : ℕ∞ | ∀ l : ℕ, 1 ≤ l → (l : ℕ∞) ≤ k → seatLoad l η x = 0} := by
  rw [interlacedDownIndex_eq_sInf_seatLoad]
  set A := {k : ℕ | seatLoad (k + 1) η x = 1}
  by_cases hA : A.Nonempty
  · let k₀ := sInf A
    have hk₀_mem : k₀ ∈ A := Nat.sInf_mem hA
    simp only [A, Set.mem_ofPred_eq] at hk₀_mem
    have hsInf : sInf ((↑) '' A : Set ℕ∞) = (k₀ : ℕ∞) := by
      symm; change (↑(sInf A) : ℕ∞) = sInf ((↑) '' A : Set ℕ∞)
      rw [ENat.natCast_sInf hA, sInf_image]
    rw [hsInf]; symm
    refine le_antisymm (sSup_le fun k hk ↦ ?_) (le_sSup fun l hl1 hlk₀ ↦ ?_)
    · by_contra hgt
      have h0 := hk (k₀ + 1) (by omega) (Order.add_one_le_of_lt (not_le.mp hgt)); omega
    · rw [ENat.natCast_le_natCast] at hlk₀
      have hnot : l - 1 ∉ A := Nat.notMem_of_lt_sInf (by omega : l - 1 < k₀)
      simp only [A, Set.mem_ofPred_eq, Nat.sub_add_cancel hl1] at hnot
      rcases seatLoad_eq_zero_or_one l η x with h0 | h1 <;> [exact h0; exact absurd h1 hnot]
  · rw [Set.not_nonempty_iff_eq_empty] at hA; rw [hA, Set.image_empty, sInf_empty]
    symm; rw [eq_top_iff]; refine le_sSup fun l hl1 _ ↦ ?_
    have hnot : l - 1 ∉ ({k : ℕ | seatLoad (k + 1) η x = 1} : Set ℕ) := by
      change l - 1 ∉ A; rw [hA]; exact Set.notMem_empty _
    simp only [Set.mem_ofPred_eq, Nat.sub_add_cancel hl1] at hnot
    rcases seatLoad_eq_zero_or_one l η x with h0 | h1 <;> [exact h0; exact absurd h1 hnot]

/-- Equality $\mu^\uparrow(x) = \mu^\downarrow(x)$ holds iff $W_\infty(x) = 0$. -/
theorem interlacingDiag_up_eq_down_iff_carrierLoad_top_eq_zero (η : BBSConfig) (x : ℕ) :
    interlacingDiag .up η x = interlacingDiag .down η x ↔ carrierLoad ⊤ η x = 0 := by
  rw [← PaperLib.YoungDiagram.InterlacedBy.interlacedDownIndex_eq_top_iff
    (interlacingDiag_interlacedBy η x)]
  change (interlacingDiag .up η x).interlacedDownIndex (interlacingDiag .down η x) = ⊤ ↔ _
  rw [interlacedDownIndex_eq_sInf_seatLoad, sInf_eq_top, carrierLoad_top_eq_sum_seatLoad,
    Finset.sum_eq_zero_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ENat.natCast_ne_top, imp_false, Finset.mem_Icc]
  refine ⟨fun hall l hl1 _ ↦ ?_, fun hall k hk1 ↦ ?_⟩
  · rcases seatLoad_eq_zero_or_one l η x with h0 | h1
    · exact h0
    · exact absurd (Nat.sub_add_cancel hl1 ▸ h1) (hall (l - 1))
  · by_cases hkx : k + 1 ≤ x
    · have := hall (k + 1) (by omega) hkx; omega
    · have := seatLoad_eq_zero_of_gt η (by omega : x < k + 1); omega

private theorem eq_of_forall_colLen_eq {μ ν : YoungDiagram}
    (h : ∀ l, μ.colLen l = ν.colLen l) : μ = ν :=
  YoungDiagram.transpose_eq_iff.mp <| YoungDiagram.rowLen_injective <| funext fun l ↦ by
    simpa only [YoungDiagram.rowLen_transpose] using h l

/-- A $(k, \sigma)$-seat at `x + 1` ensures column `k - 1` is strictly longer than `k`. -/
theorem colLen_lt_pred_of_isSeat_succ {m x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (hm : 1 ≤ m) (h : isSeat (m + 1) σ η (x + 1) = true) :
    (interlacingDiag σ η x).colLen m < (interlacingDiag σ η x).colLen (m - 1) := by
  rw [colLen_interlacingDiag_eq_seatCount_succ, colLen_interlacingDiag_eq_seatCount σ η x hm]
  have hb1 := seatCount_up_sub_down_eq_seatLoad m η x
  have hb2 := seatCount_up_sub_down_eq_seatLoad (m + 1) η x
  have hu := seatCount_antitone hm (by omega : m ≤ m + 1) .up η x
  have hd := seatCount_antitone hm (by omega : m ≤ m + 1) .down η x
  cases σ
  · have hp1 := seatLoad_pred_eq_one_of_isSeat_up h hm (by omega : m < m + 1)
    have hp0 := (isSeat_up_eq_true_iff.mp h).2.2.1
    simp only [Nat.add_sub_cancel] at hp1 hp0; omega
  · have hp0 := seatLoad_pred_eq_zero_of_isSeat_down h hm (by omega : m < m + 1)
    have hp1 := (isSeat_down_eq_true_iff.mp h).2.2.1
    simp only [Nat.add_sub_cancel] at hp0 hp1; omega

/-- Seat-driven update of `interlacingDiag` when site $x + 1$ is a $(k, \sigma)$-seat. -/
theorem interlacingDiag_succ_of_isSeat {k x : ℕ} {σ : SeatPolarity} {η : BBSConfig}
    (h : isSeat k σ η (x + 1) = true) :
    interlacingDiag σ η (x + 1) = (interlacingDiag σ η x).incrementCol (k - 1) ∧
      interlacingDiag σ.flip η (x + 1) = interlacingDiag σ.flip η x := by
  have hk1 : 1 ≤ k := by
    cases σ <;> [exact (isSeat_up_eq_true_iff.mp h).1; exact (isSeat_down_eq_true_iff.mp h).1]
  have hadd : k - 1 = 0 ∨
      (interlacingDiag σ η x).colLen (k - 1) < (interlacingDiag σ η x).colLen (k - 1 - 1) := by
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · exact .inl rfl
    · exact .inr (colLen_lt_pred_of_isSeat_succ (by omega) (Nat.sub_add_cancel hk1 ▸ h))
  refine ⟨eq_of_forall_colLen_eq fun l ↦ ?_, eq_of_forall_colLen_eq fun l ↦ ?_⟩
  · dsimp only [YoungDiagram.incrementCol]
    rw [colLen_interlacingDiag_eq_seatCount_succ, seatCount_succ,
      PaperLib.YoungDiagram.colLen_incrementCol hadd l, colLen_interlacingDiag_eq_seatCount_succ]
    by_cases hlk : l = k - 1
    · rw [ite_eq_left hlk, hlk, Nat.sub_add_cancel hk1, h, Bool.toNat_true]
    · have hnot : isSeat (l + 1) σ η (x + 1) = false := by
        cases hs : isSeat (l + 1) σ η (x + 1) <;> [rfl; (have := (isSeat_unique hs h).1; omega)]
      rw [ite_eq_right hlk, hnot, Bool.toNat_false]
  · rw [colLen_interlacingDiag_eq_seatCount_succ, seatCount_succ,
      colLen_interlacingDiag_eq_seatCount_succ]
    have hnot : isSeat (l + 1) σ.flip η (x + 1) = false := by
      cases hs : isSeat (l + 1) σ.flip η (x + 1)
      · rfl
      · have heq := (isSeat_unique hs h).2; cases σ <;> cases heq
    rw [hnot, Bool.toNat_false, add_zero]

/-- Record-driven update of `interlacingDiag`: unchanged when $x + 1$ is a record. -/
theorem interlacingDiag_succ_of_isRecord (σ : SeatPolarity) {x : ℕ} {η : BBSConfig}
    (h : isRecord η (x + 1) = true) :
    interlacingDiag σ η (x + 1) = interlacingDiag σ η x := by
  refine eq_of_forall_colLen_eq fun l ↦ ?_
  rw [colLen_interlacingDiag_eq_seatCount_succ, seatCount_succ,
    colLen_interlacingDiag_eq_seatCount_succ]
  have hnot : isSeat (l + 1) σ η (x + 1) = false := by
    cases hs : isSeat (l + 1) σ η (x + 1)
    · rfl
    · exact absurd ((not_isRecord_of_isSeat hs).symm.trans h) Bool.false_ne_true
  rw [hnot, Bool.toNat_false, add_zero]

/-- Total cell count $|\mu^\uparrow(x)| = \sum_{y=1}^x \eta(y)$. -/
theorem card_interlacingDiag_up (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).card = ∑ y ∈ Finset.Icc 1 x, (η y).toNat := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Icc_succ_top (by omega), interlacingDiag_up_succ]
    cases hη : η (x + 1)
    · simp [ih]
    · simp only [↓reduceIte, Bool.toNat_true]
      dsimp only [YoungDiagram.incrementCol]
      rw [PaperLib.YoungDiagram.card_incrementCol
        (PaperLib.YoungDiagram.InterlacedBy.addable_interlacedUpIndex
          (interlacingDiag_interlacedBy η x)), ih]

/-- Cell-count difference $|\mu^\uparrow(x)| - |\mu^\downarrow(x)| = W_\infty(x)$. -/
theorem card_interlacingDiag_up_sub_down (η : BBSConfig) (x : ℕ) :
    (interlacingDiag .up η x).card - (interlacingDiag .down η x).card = carrierLoad ⊤ η x := by
  set K := max ((interlacingDiag .up η x).rowLen 0) x
  have hK1 : (interlacingDiag .up η x).rowLen 0 ≤ K := le_max_left _ _
  have hK2 : x ≤ K := le_max_right _ _
  rw [PaperLib.YoungDiagram.InterlacedBy.card_sub_eq_sum_colLen_sub_of_le
    (interlacingDiag_interlacedBy η x) hK1,
    carrierLoad_top_eq_sum_seatLoad_of_le η hK2]
  refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    (fun l _ ↦ (seatLoad_succ_eq_colLen_interlacingDiag_sub l η x).symm)
  · intro l hl; rw [Finset.mem_range] at hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro l hl; rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hl.1⟩


end Papers.arxiv_2301_00132
