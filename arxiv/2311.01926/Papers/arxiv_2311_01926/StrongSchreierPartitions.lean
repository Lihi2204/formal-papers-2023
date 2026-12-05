module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Beanland, Hung Viet Chu, "On
   Schreier-type Sets, Partitions, and Compositions", arXiv:2311.01926,
   https://arxiv.org/abs/2311.01926v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01926.IntroPartitions

/-!
# $\ell$-Strong Schreier Sets and Restricted Partitions (Section 2)

Formalizes Section 2 and proves Theorem `m1` of Kevin Beanland and Hùng Việt Chu,
*On Schreier-type Sets, Partitions, and Compositions* (`arXiv:2311.01926`):

- **Lemma `l1`** (`auxSparseBoundaryCardMinEquivPartitionsPartsGeDiff`,
  `card_auxSparseBoundaryCardMinFinset`): for $n \ge \ell + 1$, $k \ge 2$, and $q \ge 1$,
  $|\mathcal{F}_{n, \ell, k+1, \ell k + q}| = |\mathcal{E}_{n, \ell+1, k, q-1}|$.
- **Corollaries `c1` and `c2`** (`card_partitionsPartsGeExact_eq_card_auxSparseBoundaryCardFinset`,
  `card_partitionsPartsGe_eq_card_auxSparseBoundaryFinset_add_one`):
  $|\mathcal{E}_{n, \ell+1, k}| = |\mathcal{F}_{n, \ell, k+1}|$ for $k \ge 2$ and
  $|\mathcal{E}_{n, \ell+1}| = |\mathcal{F}_{n, \ell}| + 1$ for $n \ge \ell + 1$.
- **Claim `cl1` & Theorem `m1`** (`card_strongSchreierSparseFinset`,
  `card_strongSchreierStronglySparseFinset`): for all $n \ge 1$ and $\ell \ge 0$,
  $$|\mathcal{A}_{n, \ell}| = \sum_{i = 0}^{n - 1} |\mathcal{E}_{i, \ell + 1}|
    \quad \text{and} \quad
    |\mathcal{A}^s_{n, \ell}| = \sum_{i = 0}^{n - 1} |\mathcal{E}^d_{i, \ell + 1}|.$$
-/

public section

namespace Papers.arxiv_2311_01926

/-! ### 1. Structural tail operations on lists (`addLast`, `subLast`, and last-two predicates) -/

/-- Add `c` to the last element of a list. -/
def addLast (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x + c]
  | x :: y :: rest => x :: addLast c (y :: rest)

@[simp] theorem addLast_nil (c : ℕ) : addLast c [] = [] := by rfl
@[simp] theorem addLast_singleton (c x : ℕ) : addLast c [x] = [x + c] := by rfl
@[simp] theorem addLast_cons_cons (c x y : ℕ) (rest : List ℕ) :
    addLast c (x :: y :: rest) = x :: addLast c (y :: rest) := by rfl

/-- Subtract `c` from the last element of a list. -/
def subLast (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x - c]
  | x :: y :: rest => x :: subLast c (y :: rest)

@[simp] theorem subLast_nil (c : ℕ) : subLast c [] = [] := by rfl
@[simp] theorem subLast_singleton (c x : ℕ) : subLast c [x] = [x - c] := by rfl
@[simp] theorem subLast_cons_cons (c x y : ℕ) (rest : List ℕ) :
    subLast c (x :: y :: rest) = x :: subLast c (y :: rest) := by rfl

@[simp]
theorem length_addLast (c : ℕ) (l : List ℕ) : (addLast c l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tail => simpa [addLast] using ih

@[simp]
theorem length_subLast (c : ℕ) (l : List ℕ) : (subLast c l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tail => simpa [subLast] using ih

theorem sum_addLast (c : ℕ) {l : List ℕ} (hl : l ≠ []) :
    (addLast c l).sum = l.sum + c := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x rest ih =>
    cases rest with
    | nil => simp [addLast]
    | cons y tail =>
      have hih := ih (List.cons_ne_nil y tail)
      simp only [addLast, List.sum_cons] at hih ⊢
      omega

theorem subLast_addLast (c : ℕ) (l : List ℕ) : subLast c (addLast c l) = l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => simp [addLast]
    | cons y tail =>
      cases tail with
      | nil => simp [addLast, subLast]
      | cons z rest2 =>
        simp only [addLast, subLast] at ih ⊢
        exact congrArg (x :: ·) ih

theorem mem_addLast_ge {c v : ℕ} {l : List ℕ} (hv : ∀ x ∈ l, v ≤ x) :
    ∀ x ∈ addLast c l, v ≤ x := by
  induction l with
  | nil => simp [addLast]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [addLast, List.mem_singleton]
      rintro z rfl
      have hx := hv x List.mem_cons_self
      omega
    | cons y tail =>
      simp only [addLast, List.mem_cons]
      rintro z (rfl | hz)
      · exact hv z List.mem_cons_self
      · exact ih (fun w hw ↦ hv w (List.mem_cons_of_mem x hw)) z hz

private theorem mem_addLast_head_le {c y z : ℕ} {tail : List ℕ}
    (hpw : (addLast c (y :: tail)).Pairwise (· ≤ ·)) (hz : z ∈ addLast c (y :: tail)) :
    y ≤ z := by
  cases tail with
  | nil =>
    simp only [addLast, List.mem_singleton] at hz
    omega
  | cons w rest =>
    simp only [addLast, List.pairwise_cons, List.mem_cons] at hpw hz
    rcases hz with rfl | hz'
    · exact le_rfl
    · exact hpw.1 z hz'

theorem pairwise_le_addLast {c : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (addLast c l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons y tail =>
      rw [List.pairwise_cons] at hl
      simp only [addLast, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      have hxy : x ≤ y := hl.1 y List.mem_cons_self
      have hyz : y ≤ z := mem_addLast_head_le (ih hl.2) (by simpa [addLast] using hz)
      exact hxy.trans hyz

theorem pairwise_lt_addLast {c : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (addLast c l).Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons y tail =>
      rw [List.pairwise_cons] at hl
      simp only [addLast, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      have hxy : x < y := hl.1 y List.mem_cons_self
      have hyz : y ≤ z :=
        mem_addLast_head_le ((ih hl.2).imp fun h ↦ h.le) (by simpa [addLast] using hz)
      exact lt_of_lt_of_le hxy hyz

/-- Inductive predicate asserting that the last two elements of a list are equal. -/
def LastTwoEqual : List ℕ → Prop
  | [a, b] => a = b
  | _ :: y :: z :: rest => LastTwoEqual (y :: z :: rest)
  | _ => False

/-- Inductive predicate asserting that the last element exceeds the second-to-last by `1`. -/
def LastTwoStepOne : List ℕ → Prop
  | [a, b] => b = a + 1
  | _ :: y :: z :: rest => LastTwoStepOne (y :: z :: rest)
  | _ => False

@[simp] theorem lastTwoStepOne_nil : LastTwoStepOne [] ↔ False := Iff.rfl
@[simp] theorem lastTwoStepOne_singleton (a : ℕ) : LastTwoStepOne [a] ↔ False := Iff.rfl
@[simp] theorem lastTwoStepOne_pair (a b : ℕ) : LastTwoStepOne [a, b] ↔ b = a + 1 := Iff.rfl
@[simp] theorem lastTwoStepOne_cons_cons_cons (x y z : ℕ) (rest : List ℕ) :
    LastTwoStepOne (x :: y :: z :: rest) ↔ LastTwoStepOne (y :: z :: rest) := Iff.rfl

/-- Inductive predicate asserting that the last element minus the second-to-last equals `q`. -/
def LastTwoDiffEq (q : ℕ) : List ℕ → Prop
  | [a, b] => b - a = q
  | _ :: y :: z :: rest => LastTwoDiffEq q (y :: z :: rest)
  | _ => False

@[simp] theorem lastTwoDiffEq_nil (q : ℕ) : LastTwoDiffEq q [] ↔ False := Iff.rfl
@[simp] theorem lastTwoDiffEq_singleton (q a : ℕ) : LastTwoDiffEq q [a] ↔ False := Iff.rfl
@[simp] theorem lastTwoDiffEq_pair (q a b : ℕ) : LastTwoDiffEq q [a, b] ↔ b - a = q := Iff.rfl
@[simp] theorem lastTwoDiffEq_cons_cons_cons (q x y z : ℕ) (rest : List ℕ) :
    LastTwoDiffEq q (x :: y :: z :: rest) ↔ LastTwoDiffEq q (y :: z :: rest) := Iff.rfl

private theorem hasEqualTopTwoDiffs_iff_lastTwoEqual_aux (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) :
    (3 ≤ s.length ∧ s[s.length - 1]?.getD 0 + s[s.length - 3]?.getD 0 =
      2 * s[s.length - 2]?.getD 0) ↔ LastTwoEqual (consecutiveDiffs s) := by
  induction s with
  | nil => simp [LastTwoEqual]
  | cons a rest ih =>
    cases rest with
    | nil => simp [LastTwoEqual]
    | cons b tail =>
      cases tail with
      | nil => simp [LastTwoEqual]
      | cons c more =>
        cases more with
        | nil =>
          rw [List.pairwise_cons] at hs
          have hab : a ≤ b := hs.1 b List.mem_cons_self
          have hbc : b ≤ c := (List.pairwise_cons.mp hs.2).1 c List.mem_cons_self
          have hlen3 : [a, b, c].length = 3 := rfl
          simp [hlen3, consecutiveDiffs_cons_cons, consecutiveDiffs_singleton, LastTwoEqual]
          omega
        | cons d tail2 =>
          rw [List.pairwise_cons] at hs
          have hrec := ih hs.2
          have hl1 : (a :: b :: c :: d :: tail2).length = tail2.length + 4 := rfl
          have hl2 : (b :: c :: d :: tail2).length = tail2.length + 3 := rfl
          rw [hl1]
          rw [hl2] at hrec
          simp only [consecutiveDiffs_cons_cons, LastTwoEqual] at hrec ⊢
          have he1 : (a :: b :: c :: d :: tail2)[tail2.length + 4 - 1]?.getD 0 =
              (b :: c :: d :: tail2)[tail2.length + 3 - 1]?.getD 0 := rfl
          have he3 : (a :: b :: c :: d :: tail2)[tail2.length + 4 - 3]?.getD 0 =
              (b :: c :: d :: tail2)[tail2.length + 3 - 3]?.getD 0 := rfl
          have he2 : (a :: b :: c :: d :: tail2)[tail2.length + 4 - 2]?.getD 0 =
              (b :: c :: d :: tail2)[tail2.length + 3 - 2]?.getD 0 := rfl
          have hlen34 : (3 ≤ tail2.length + 4) ↔ (3 ≤ tail2.length + 3) := by omega
          rw [he1, he2, he3, hlen34]
          exact hrec

theorem hasEqualTopTwoDiffs_iff_lastTwoEqual {A : Finset ℕ} :
    HasEqualTopTwoDiffs A ↔ LastTwoEqual (consecutiveDiffs (A.sort (· ≤ ·))) :=
  hasEqualTopTwoDiffs_iff_lastTwoEqual_aux (A.sort (· ≤ ·)) (Finset.pairwise_sort A (· ≤ ·))

private theorem hasUnitTopTwoDiffStep_iff_lastTwoStepOne_aux (s : List ℕ)
    (hs : s.Pairwise (· ≤ ·)) :
    (3 ≤ s.length ∧ s[s.length - 1]?.getD 0 + s[s.length - 3]?.getD 0 =
      2 * s[s.length - 2]?.getD 0 + 1) ↔ LastTwoStepOne (consecutiveDiffs s) := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      cases tail with
      | nil => simp
      | cons c more =>
        cases more with
        | nil =>
          rw [List.pairwise_cons] at hs
          have hab : a ≤ b := hs.1 b List.mem_cons_self
          have hbc : b ≤ c := (List.pairwise_cons.mp hs.2).1 c List.mem_cons_self
          have hlen3 : [a, b, c].length = 3 := rfl
          simp [hlen3, consecutiveDiffs_cons_cons, consecutiveDiffs_singleton]
          omega
        | cons d tail2 =>
          rw [List.pairwise_cons] at hs
          have hrec := ih hs.2
          have hl1 : (a :: b :: c :: d :: tail2).length = tail2.length + 4 := rfl
          have hl2 : (b :: c :: d :: tail2).length = tail2.length + 3 := rfl
          rw [hl1]
          rw [hl2] at hrec
          simp only [consecutiveDiffs_cons_cons, LastTwoStepOne] at hrec ⊢
          have he1 : (a :: b :: c :: d :: tail2)[tail2.length + 4 - 1]?.getD 0 =
              (b :: c :: d :: tail2)[tail2.length + 3 - 1]?.getD 0 := rfl
          have he3 : (a :: b :: c :: d :: tail2)[tail2.length + 4 - 3]?.getD 0 =
              (b :: c :: d :: tail2)[tail2.length + 3 - 3]?.getD 0 := rfl
          have he2 : (a :: b :: c :: d :: tail2)[tail2.length + 4 - 2]?.getD 0 =
              (b :: c :: d :: tail2)[tail2.length + 3 - 2]?.getD 0 := rfl
          have hlen34 : (3 ≤ tail2.length + 4) ↔ (3 ≤ tail2.length + 3) := by omega
          rw [he1, he2, he3, hlen34]
          exact hrec

theorem hasUnitTopTwoDiffStep_iff_lastTwoStepOne {A : Finset ℕ} :
    HasUnitTopTwoDiffStep A ↔ LastTwoStepOne (consecutiveDiffs (A.sort (· ≤ ·))) :=
  hasUnitTopTwoDiffStep_iff_lastTwoStepOne_aux (A.sort (· ≤ ·)) (Finset.pairwise_sort A (· ≤ ·))

private theorem topTwoPartDiff_eq_iff_lastTwoDiffEq_aux (s : List ℕ) {q : ℕ} (hs : 2 ≤ s.length) :
    (s[s.length - 1]?.getD 0 - s[s.length - 2]?.getD 0 = q) ↔ LastTwoDiffEq q s := by
  induction s with
  | nil => simp at hs
  | cons a rest ih =>
    cases rest with
    | nil => simp at hs
    | cons b tail =>
      cases tail with
      | nil =>
        simp [LastTwoDiffEq]
      | cons c more =>
        have hrec := ih (by simp)
        simp only [LastTwoDiffEq, List.length_cons, Nat.add_sub_cancel] at hrec ⊢
        exact hrec

theorem topTwoPartDiff_eq_iff_lastTwoDiffEq {n q : ℕ} {p : n.Partition} (hk : 2 ≤ p.parts.card) :
    topTwoPartDiff p = q ↔ LastTwoDiffEq q (p.parts.sort (· ≤ ·)) :=
  topTwoPartDiff_eq_iff_lastTwoDiffEq_aux (p.parts.sort (· ≤ ·)) (by simpa using hk)

private theorem lastTwoDiffEq_addLast_of_lastTwoEqual {ds : List ℕ} {q ℓ : ℕ}
    (h : LastTwoEqual ds) (hq : 1 ≤ q) :
    LastTwoDiffEq (q - 1) ((addLast (q - 1) ds).map (· + ℓ)) := by
  induction ds with
  | nil => simp [LastTwoEqual] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [LastTwoEqual] at h
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [LastTwoEqual] at h
        simp only [addLast, List.map_cons, List.map_nil, LastTwoDiffEq]
        omega
      | cons c more =>
        simp only [LastTwoEqual] at h
        have hih := ih h
        cases more <;> simpa [addLast, List.map_cons, LastTwoDiffEq] using hih

private theorem lastTwoDiffEq_addLast_of_lastTwoStepOne {ds : List ℕ} {q ℓ : ℕ}
    (h : LastTwoStepOne ds) (hq : 1 ≤ q) :
    LastTwoDiffEq q ((addLast (q - 1) ds).map (· + ℓ)) := by
  induction ds with
  | nil => simp [LastTwoStepOne] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [LastTwoStepOne] at h
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [LastTwoStepOne] at h
        simp only [addLast, List.map_cons, List.map_nil, LastTwoDiffEq]
        omega
      | cons c more =>
        simp only [LastTwoStepOne] at h
        have hih := ih h
        cases more <;> simpa [addLast, List.map_cons, LastTwoDiffEq] using hih

private theorem addLast_map_add_comm (c ℓ : ℕ) (xs : List ℕ) :
    (addLast c xs).map (· + ℓ) = addLast c (xs.map (· + ℓ)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => simp [addLast, Nat.add_right_comm]
    | cons y tail =>
      simp only [addLast, List.map_cons] at ih ⊢
      exact congrArg ((x + ℓ) :: ·) ih

private theorem subLast_ne_nil {c : ℕ} {l : List ℕ} (hl : l ≠ []) : subLast c l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x rest => cases rest <;> simp [subLast]

private theorem lastTwoEqual_cons_of_ne_nil {x y : ℕ} {rest : List ℕ} (h : rest ≠ []) :
    LastTwoEqual (x :: y :: rest) ↔ LastTwoEqual (y :: rest) := by
  cases rest with
  | nil => exact absurd rfl h
  | cons z tail => rfl

private theorem lastTwoStepOne_cons_of_ne_nil {x y : ℕ} {rest : List ℕ} (h : rest ≠ []) :
    LastTwoStepOne (x :: y :: rest) ↔ LastTwoStepOne (y :: rest) := by
  cases rest with
  | nil => exact absurd rfl h
  | cons z tail => rfl

private theorem subLast_map_sub_props_equal {l : List ℕ} {ℓ q : ℕ}
    (hl : l.Pairwise (· ≤ ·)) (hge : ∀ x ∈ l, ℓ + 1 ≤ x)
    (hdiff : LastTwoDiffEq (q - 1) l) (hq : 1 ≤ q) :
    (∀ d ∈ subLast (q - 1) (l.map (· - ℓ)), 1 ≤ d) ∧
    (subLast (q - 1) (l.map (· - ℓ))).Pairwise (· ≤ ·) ∧
    LastTwoEqual (subLast (q - 1) (l.map (· - ℓ))) ∧
    (addLast (q - 1) (subLast (q - 1) (l.map (· - ℓ)))).map (· + ℓ) = l := by
  induction l with
  | nil => simp [LastTwoDiffEq] at hdiff
  | cons a rest ih =>
    cases rest with
    | nil => simp [LastTwoDiffEq] at hdiff
    | cons b tail =>
      cases tail with
      | nil =>
        rw [List.pairwise_cons] at hl
        have hab : a ≤ b := hl.1 b List.mem_cons_self
        have ha : ℓ + 1 ≤ a := hge a List.mem_cons_self
        have hb : ℓ + 1 ≤ b := hge b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [LastTwoDiffEq] at hdiff
        have hba : b - ℓ - (q - 1) = a - ℓ := by omega
        simp only [List.map_cons, List.map_nil, subLast, addLast, List.mem_cons,
          List.not_mem_nil, or_false, List.pairwise_cons, forall_eq, LastTwoEqual, hba]
        refine ⟨?_, ⟨by omega, ⟨fun _ h ↦ False.elim h, List.Pairwise.nil⟩⟩, trivial, ?_⟩
        · rintro d (rfl | rfl) <;> omega
        · congr 1
          · omega
          · congr 1
            omega
      | cons c more =>
        rw [List.pairwise_cons] at hl
        simp only [LastTwoDiffEq] at hdiff
        have hrec := ih hl.2 (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) hdiff
        obtain ⟨hpos', hle', heq', hback'⟩ := hrec
        have ha : ℓ + 1 ≤ a := hge a List.mem_cons_self
        have hab : a ≤ b := hl.1 b List.mem_cons_self
        have hsub_ne : subLast (q - 1) ((c - ℓ) :: more.map (· - ℓ)) ≠ [] :=
          subLast_ne_nil (List.cons_ne_nil _ _)
        simp only [List.map_cons, subLast, addLast] at hpos' hle' heq' hback' ⊢
        refine ⟨?_, ?_, (lastTwoEqual_cons_of_ne_nil hsub_ne).mpr heq', ?_⟩
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with hda | hd'
          · omega
          · exact hpos' d (List.mem_cons.mpr hd')
        · rw [List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, hle'⟩
          simp only [List.mem_cons] at hz
          rcases hz with hzb | hz'
          · omega
          · have hb_le_z : b - ℓ ≤ z := (List.pairwise_cons.mp hle').1 z hz'
            omega
        · rw [List.cons.injEq]
          exact ⟨by omega, hback'⟩

private theorem subLast_map_sub_props_stepOne {l : List ℕ} {ℓ q : ℕ}
    (hl : l.Pairwise (· < ·)) (hge : ∀ x ∈ l, ℓ + 1 ≤ x)
    (hdiff : LastTwoDiffEq q l) (hq : 1 ≤ q) :
    (∀ d ∈ subLast (q - 1) (l.map (· - ℓ)), 1 ≤ d) ∧
    (subLast (q - 1) (l.map (· - ℓ))).Pairwise (· < ·) ∧
    LastTwoStepOne (subLast (q - 1) (l.map (· - ℓ))) ∧
    (addLast (q - 1) (subLast (q - 1) (l.map (· - ℓ)))).map (· + ℓ) = l := by
  induction l with
  | nil => simp [LastTwoDiffEq] at hdiff
  | cons a rest ih =>
    cases rest with
    | nil => simp [LastTwoDiffEq] at hdiff
    | cons b tail =>
      cases tail with
      | nil =>
        rw [List.pairwise_cons] at hl
        have hab : a < b := hl.1 b List.mem_cons_self
        have ha : ℓ + 1 ≤ a := hge a List.mem_cons_self
        have hb : ℓ + 1 ≤ b := hge b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [LastTwoDiffEq] at hdiff
        have hba : b - ℓ - (q - 1) = (a - ℓ) + 1 := by omega
        simp only [List.map_cons, List.map_nil, subLast, addLast, List.mem_cons,
          List.not_mem_nil, or_false, List.pairwise_cons, forall_eq, LastTwoStepOne, hba]
        refine ⟨?_, ⟨by omega, ⟨fun _ h ↦ False.elim h, List.Pairwise.nil⟩⟩, trivial, ?_⟩
        · rintro d (rfl | rfl) <;> omega
        · congr 1
          · omega
          · congr 1
            omega
      | cons c more =>
        rw [List.pairwise_cons] at hl
        simp only [LastTwoDiffEq] at hdiff
        have hrec := ih hl.2 (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) hdiff
        obtain ⟨hpos', hlt', hstep', hback'⟩ := hrec
        have ha : ℓ + 1 ≤ a := hge a List.mem_cons_self
        have hab : a < b := hl.1 b List.mem_cons_self
        have hsub_ne : subLast (q - 1) ((c - ℓ) :: more.map (· - ℓ)) ≠ [] :=
          subLast_ne_nil (List.cons_ne_nil _ _)
        simp only [List.map_cons, subLast, addLast] at hpos' hlt' hstep' hback' ⊢
        refine ⟨?_, ?_, (lastTwoStepOne_cons_of_ne_nil hsub_ne).mpr hstep', ?_⟩
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with hda | hd'
          · omega
          · exact hpos' d (List.mem_cons.mpr hd')
        · rw [List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, hlt'⟩
          simp only [List.mem_cons] at hz
          rcases hz with hzb | hz'
          · omega
          · have hb_lt_z : b - ℓ < z := (List.pairwise_cons.mp hlt').1 z hz'
            omega
        · rw [List.cons.injEq]
          exact ⟨by omega, hback'⟩

theorem sum_addLast_map_add (ds : List ℕ) (c ℓ : ℕ) (hds : ds ≠ []) :
    ((addLast c ds).map (· + ℓ)).sum = ds.sum + c + ℓ * ds.length := by
  have h1 : ∀ xs : List ℕ, (xs.map (· + ℓ)).sum = xs.sum + ℓ * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.mul_succ]; omega
  rw [h1, sum_addLast c hds, length_addLast]

theorem sum_subLast_map_sub (l : List ℕ) (c ℓ : ℕ) (hl : l ≠ [])
    (hge : ∀ x ∈ l, ℓ + 1 ≤ x) (hc : c ≤ l.getLast hl - ℓ) :
    (subLast c (l.map (· - ℓ))).sum + c + ℓ * l.length = l.sum := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha := hge a List.mem_cons_self
      simp only [List.getLast_singleton] at hc
      simp only [List.map_cons, List.map_nil, subLast, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil]
      omega
    | cons b tail =>
      have ha := hge a List.mem_cons_self
      have hne' : b :: tail ≠ [] := List.cons_ne_nil b tail
      simp only [List.getLast_cons hne'] at hc
      have hih := ih hne' (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) hc
      simp only [List.map_cons, subLast, List.sum_cons, List.length_cons, Nat.mul_succ] at hih ⊢
      omega

theorem addLast_map_add_subLast_map_sub (ds : List ℕ) (c ℓ : ℕ) :
    subLast c (((addLast c ds).map (· + ℓ)).map (· - ℓ)) = ds := by
  have hcancel : (((addLast c ds).map (· + ℓ)).map (· - ℓ)) = addLast c ds := by
    simp [List.map_map, Function.comp_def]
  rw [hcancel, subLast_addLast]

/-! ### 2. Lemma `l1` and Corollaries `c1`, `c2` -/

private def forwardAuxSparse {n ℓ k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (F : auxSparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q)) :
    partitionsPartsGeDiff n (ℓ + 1) k (q - 1) := by
  rcases F with ⟨F, hF⟩
  simp only [auxSparseBoundaryCardMinFinset_def, auxSparseBoundaryCardFinset_def,
    auxSparseBoundaryFinset_def,
    Finset.mem_filter, Finset.mem_powerset] at hF
  obtain ⟨⟨⟨hsub, _, hn1F, hSp, _, heqTop⟩, hcard⟩, hex⟩ := hF
  have hne : F.Nonempty := hex.1
  have hmin : F.min' hne = ℓ * k + q := hex.2
  let s := F.sort (· ≤ ·)
  let ds := consecutiveDiffs s
  have hds_len : ds.length = k := by
    rw [length_consecutiveDiffs, Finset.length_sort, hcard]; omega
  have hds_ne : ds ≠ [] := by
    intro h; rw [h] at hds_len; simp at hds_len; omega
  have hds_pos : ∀ d ∈ ds, 1 ≤ d := consecutiveDiffs_pos_of_pairwise_lt (pairwise_lt_sort F)
  have hmax : F.max' hne = n + 1 :=
    le_antisymm (Finset.max'_le F hne (n + 1) fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2)
      (Finset.le_max' F (n + 1) hn1F)
  have hsum : ds.sum + (ℓ * k + q) = n + 1 := by
    have hs := sum_consecutiveDiffs_of_pairwise_le (Finset.pairwise_sort F (· ≤ ·))
      (sort_ne_nil_of_nonempty hne)
    rwa [head_sort_eq_min' hne, hmin, getLast_sort_eq_max' hne, hmax] at hs
  let partsList := (addLast (q - 1) ds).map (· + ℓ)
  have hparts_ge : ∀ x ∈ partsList, ℓ + 1 ≤ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy1 := mem_addLast_ge hds_pos y hy
    omega
  have hparts_sum : partsList.sum = n := by
    dsimp [partsList]
    rw [sum_addLast_map_add ds (q - 1) ℓ hds_ne, hds_len]
    omega
  have hparts_card : partsList.length = k := by
    simp [partsList, hds_len]
  have hparts_le : partsList.Pairwise (· ≤ ·) :=
    (pairwise_le_addLast hSp).map (· + ℓ) fun a b hab ↦ Nat.add_le_add_right hab ℓ
  have hfilt : (↑partsList : Multiset ℕ).filter (· ≠ 0) = ↑partsList := by
    rw [Multiset.filter_eq_self]
    intro x hx
    have := hparts_ge x (Multiset.mem_coe.mp hx); omega
  have hparts_sort : (↑partsList : Multiset ℕ).sort (· ≤ ·) = partsList := by
    have hperm : ((↑partsList : Multiset ℕ).sort (· ≤ ·)).Perm partsList := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
      (Multiset.pairwise_sort _ _) hparts_le
  let p := Nat.Partition.ofSums n ↑partsList (by simpa using hparts_sum)
  have hp_parts : p.parts = ↑partsList := by
    dsimp [p, Nat.Partition.ofSums_parts]; exact hfilt
  refine ⟨p, ?_⟩
  simp only [partitionsPartsGeDiff_def, partitionsPartsGeExact_def, partitionsPartsGe_def,
    Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, hp_parts]
  refine ⟨⟨fun i hi ↦ hparts_ge i (Multiset.mem_coe.mp hi), by simpa using hparts_card⟩, ?_⟩
  rw [topTwoPartDiff_eq_iff_lastTwoDiffEq (by rw [hp_parts]; simpa [hparts_card] using hk),
    hp_parts, hparts_sort]
  exact lastTwoDiffEq_addLast_of_lastTwoEqual (hasEqualTopTwoDiffs_iff_lastTwoEqual.mp heqTop) hq

private def backwardAuxSparse {n ℓ k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (p : partitionsPartsGeDiff n (ℓ + 1) k (q - 1)) :
    auxSparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) := by
  rcases p with ⟨p, hp⟩
  simp only [partitionsPartsGeDiff_def, partitionsPartsGeExact_def, partitionsPartsGe_def,
    Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨⟨hge, hcard⟩, hdiff⟩ := hp
  let l := p.parts.sort (· ≤ ·)
  have hl_len : l.length = k := by simp [l, hcard]
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len; omega
  have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hl_ge : ∀ x ∈ l, ℓ + 1 ≤ x := fun x hx ↦
    hge x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hl_sum : l.sum = n := by
    have : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
    rw [← Multiset.sum_coe, this, p.parts_sum]
  have hlast_diff : LastTwoDiffEq (q - 1) l :=
    (topTwoPartDiff_eq_iff_lastTwoDiffEq (by omega)).mp hdiff
  obtain ⟨hds_pos, hds_le, heqLast, _⟩ := subLast_map_sub_props_equal hl_le hl_ge hlast_diff hq
  let ds := subLast (q - 1) (l.map (· - ℓ))
  have hds_len : ds.length = k := by simp [ds, hl_len]
  have hq_le_last : q - 1 ≤ l.getLast hl_ne - ℓ := by
    have hmem : l.getLast hl_ne ∈ l := List.getLast_mem hl_ne
    have hge_last := hl_ge _ hmem
    have hle_sum : l.getLast hl_ne ≤ l.sum := List.le_sum_of_mem hmem
    -- Use `LastTwoDiffEq` to show `q - 1 ≤ l.getLast - ℓ`:
    have : ∀ xs : List ℕ, (hne : xs ≠ []) → (∀ x ∈ xs, ℓ + 1 ≤ x) →
        LastTwoDiffEq (q - 1) xs → q - 1 ≤ xs.getLast hne - ℓ := by
      intro xs hne hxs hd
      induction xs with
      | nil => exact absurd rfl hne
      | cons a rest ih =>
        cases rest with
        | nil => simp [LastTwoDiffEq] at hd
        | cons b tail =>
          cases tail with
          | nil =>
            simp only [LastTwoDiffEq] at hd
            have ha := hxs a List.mem_cons_self
            simp only [List.getLast_cons_cons, List.getLast_singleton]
            omega
          | cons c more =>
            simp only [LastTwoDiffEq] at hd
            simp only [List.getLast_cons (List.cons_ne_nil b (c :: more))]
            exact ih _ (fun x hx ↦ hxs x (List.mem_cons_of_mem a hx)) hd
    exact this l hl_ne hl_ge hlast_diff
  have hds_sum : ds.sum + (q - 1) + ℓ * k = n := by
    rw [← hl_sum, ← hl_len]
    exact sum_subLast_map_sub l (q - 1) ℓ hl_ne hl_ge hq_le_last
  let F := (prefixSums (ℓ * k + q) ds).toFinset
  have hsort : F.sort (· ≤ ·) = prefixSums (ℓ * k + q) ds :=
    sort_toFinset_prefixSums (ℓ * k + q) hds_pos
  have hF_ne : F.Nonempty := by
    refine ⟨ℓ * k + q, List.mem_toFinset.mpr ?_⟩
    cases ds <;> simp
  have hF_min : F.min' hF_ne = ℓ * k + q := by
    rw [← head_sort_eq_min' hF_ne]; simp [hsort]
  have hF_max : F.max' hF_ne = n + 1 := by
    rw [← getLast_sort_eq_max' hF_ne]; simp only [hsort, getLast_prefixSums]; omega
  have hF_card : F.card = k + 1 := by
    rw [← Finset.length_sort (· ≤ ·), hsort, length_prefixSums, hds_len]
  have hF_sub : F ⊆ Finset.Icc 1 (n + 1) := by
    intro x hx
    refine Finset.mem_Icc.mpr ⟨?_, hF_max ▸ Finset.le_max' F x hx⟩
    have hx' : ℓ * k + q ≤ x := hF_min ▸ Finset.min'_le F x hx
    omega
  refine ⟨F, ?_⟩
  simp only [auxSparseBoundaryCardMinFinset_def, auxSparseBoundaryCardFinset_def,
    auxSparseBoundaryFinset_def,
    Finset.mem_filter, Finset.mem_powerset]
  refine ⟨⟨⟨hF_sub, by omega, hF_max ▸ Finset.max'_mem F hF_ne,
    by rw [isSparse_def, hsort, consecutiveDiffs_prefixSums]; exact hds_le,
    fun _ ↦ by rw [hF_card, hF_min]; simp; omega,
    hasEqualTopTwoDiffs_iff_lastTwoEqual.mpr
      (by rw [hsort, consecutiveDiffs_prefixSums]; exact heqLast)⟩, hF_card⟩, hF_ne, hF_min⟩

/-- Explicit bijection
$\mathcal{F}_{n, \ell, k+1, \ell k + q} \simeq \mathcal{E}_{n, \ell+1, k, q-1}$
for $n \ge \ell + 1$, $k \ge 2$, and $q \ge 1$ (Lemma `l1`). -/
def auxSparseBoundaryCardMinEquivPartitionsPartsGeDiff {n ℓ k q : ℕ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) :
    auxSparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) ≃
      partitionsPartsGeDiff n (ℓ + 1) k (q - 1) where
  toFun := forwardAuxSparse hk hq
  invFun := backwardAuxSparse hk hq
  left_inv F := by
    rcases F with ⟨F, hF⟩
    have hF' := hF
    ext1
    simp only [auxSparseBoundaryCardMinFinset_def, auxSparseBoundaryCardFinset_def,
      auxSparseBoundaryFinset_def,
      Finset.mem_filter, Finset.mem_powerset] at hF'
    obtain ⟨⟨⟨_, _, _, hSp, _, _⟩, _⟩, hex⟩ := hF'
    have hne : F.Nonempty := hex.1
    have hmin : F.min' hne = ℓ * k + q := hex.2
    let s := F.sort (· ≤ ·)
    let ds := consecutiveDiffs s
    have hds_pos : ∀ d ∈ ds, 1 ≤ d := consecutiveDiffs_pos_of_pairwise_lt (pairwise_lt_sort F)
    let partsList := (addLast (q - 1) ds).map (· + ℓ)
    have hfilt : (↑partsList : Multiset ℕ).filter (· ≠ 0) = ↑partsList := by
      rw [Multiset.filter_eq_self]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
      have := mem_addLast_ge hds_pos y hy; omega
    have hparts_le : partsList.Pairwise (· ≤ ·) :=
      (pairwise_le_addLast hSp).map (· + ℓ) fun a b hab ↦ Nat.add_le_add_right hab ℓ
    have hparts_sort : (↑partsList : Multiset ℕ).sort (· ≤ ·) = partsList := by
      have hperm : ((↑partsList : Multiset ℕ).sort (· ≤ ·)).Perm partsList := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
        (Multiset.pairwise_sort _ _) hparts_le
    have hhead : s.head (sort_ne_nil_of_nonempty hne) = ℓ * k + q :=
      (head_sort_eq_min' hne).trans hmin
    have hps : prefixSums (ℓ * k + q) ds = s := by
      rw [← hhead]
      exact prefixSums_consecutiveDiffs (sort_ne_nil_of_nonempty hne) (Finset.pairwise_sort F _)
    have hf_parts : (forwardAuxSparse hk hq ⟨F, hF⟩).1.parts = ↑partsList := by
      dsimp only [forwardAuxSparse, Nat.Partition.ofSums_parts]; exact hfilt
    have hback_eq : (backwardAuxSparse hk hq (forwardAuxSparse hk hq ⟨F, hF⟩)).1 =
        (prefixSums (ℓ * k + q) (subLast (q - 1)
          (((forwardAuxSparse hk hq ⟨F, hF⟩).1.parts.sort (· ≤ ·)).map (· - ℓ)))).toFinset := rfl
    rw [hback_eq, hf_parts, hparts_sort]
    dsimp only [partsList]
    rw [addLast_map_add_subLast_map_sub, hps]
    exact Finset.sort_toFinset F (· ≤ ·)
  right_inv p := by
    rcases p with ⟨p, hpMem⟩
    have hp := hpMem
    ext1
    apply Nat.Partition.ext
    simp only [partitionsPartsGeDiff_def, partitionsPartsGeExact_def, partitionsPartsGe_def,
      Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hge, hcard⟩, hdiff⟩ := hp
    let l := p.parts.sort (· ≤ ·)
    have hl_len : l.length = k := by simp [l, hcard]
    have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hl_ge : ∀ x ∈ l, ℓ + 1 ≤ x := fun x hx ↦
      hge x ((Multiset.mem_sort (· ≤ ·)).mp hx)
    have hlast_diff : LastTwoDiffEq (q - 1) l :=
      (topTwoPartDiff_eq_iff_lastTwoDiffEq (by omega)).mp hdiff
    obtain ⟨hds_pos, _, _, hback⟩ := subLast_map_sub_props_equal hl_le hl_ge hlast_diff hq
    let ds := subLast (q - 1) (l.map (· - ℓ))
    have hsort : (prefixSums (ℓ * k + q) ds).toFinset.sort (· ≤ ·) = prefixSums (ℓ * k + q) ds :=
      sort_toFinset_prefixSums (ℓ * k + q) hds_pos
    have hfilt : (↑l : Multiset ℕ).filter (· ≠ 0) = ↑l := by
      rw [Multiset.filter_eq_self]
      intro x hx
      have := hl_ge x (Multiset.mem_coe.mp hx); omega
    have hb_val : (backwardAuxSparse hk hq ⟨p, hpMem⟩).1 =
        (prefixSums (ℓ * k + q) ds).toFinset := rfl
    dsimp only [forwardAuxSparse]
    rw [Nat.Partition.ofSums_parts, hb_val, hsort, consecutiveDiffs_prefixSums, hback, hfilt]
    exact Multiset.sort_eq p.parts (· ≤ ·)

/-- Cardinality equality from the boundary-to-partition bijection: for $k \ge 2$ and $q \ge 1$,
$|\mathcal{F}_{n, \ell, k+1, \ell k + q}| = |\mathcal{E}_{n, \ell+1, k, q-1}|$. -/
theorem card_auxSparseBoundaryCardMinFinset {n ℓ k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    (auxSparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q)).card =
      (partitionsPartsGeDiff n (ℓ + 1) k (q - 1)).card := by
  simp only [← Fintype.card_coe]
  exact Fintype.card_congr (auxSparseBoundaryCardMinEquivPartitionsPartsGeDiff hk hq)

/-- Fixed-part-count boundary identity: for $k \ge 2$,
$|\mathcal{E}_{n, \ell+1, k}| = |\mathcal{F}_{n, \ell, k+1}|$. -/
theorem card_partitionsPartsGeExact_eq_card_auxSparseBoundaryCardFinset {n ℓ k : ℕ}
    (hk : 2 ≤ k) :
    (partitionsPartsGeExact n (ℓ + 1) k).card =
      (auxSparseBoundaryCardFinset n ℓ (k + 1)).card := by
  have h1 : partitionsPartsGeExact n (ℓ + 1) k =
      (Finset.Icc 1 (n + 1)).biUnion fun q ↦ partitionsPartsGeDiff n (ℓ + 1) k (q - 1) := by
    ext p
    simp only [partitionsPartsGeExact_def, partitionsPartsGeDiff_def, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hp
      have hd_le : topTwoPartDiff p ≤ n := by
        let s := p.parts.sort (· ≤ ·)
        have hs_len : s.length = k := by simp [s, hp.2]
        have hs_ne : s ≠ [] := by intro h; rw [h] at hs_len; simp at hs_len; omega
        have hmem : s[s.length - 1] ∈ p.parts := by
          rw [← List.getLast_eq_getElem hs_ne]
          exact (Multiset.mem_sort (· ≤ ·)).mp (List.getLast_mem hs_ne)
        have hle := Nat.Partition.le_of_mem_parts hmem
        change s[s.length - 1]?.getD 0 - s[s.length - 2]?.getD 0 ≤ n
        rw [List.getElem?_eq_getElem (by omega : s.length - 1 < s.length)]
        simp only [Option.getD_some]
        omega
      refine ⟨topTwoPartDiff p + 1, ⟨by omega, by omega⟩, hp, by simp⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj1 : (Finset.Icc 1 (n + 1) : Set ℕ).PairwiseDisjoint
      fun q ↦ partitionsPartsGeDiff n (ℓ + 1) k (q - 1) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    simp only [partitionsPartsGeDiff_def, Finset.mem_filter] at hpa hpb
    have hda := hpa.2
    have hdb := hpb.2
    omega
  have h2 : auxSparseBoundaryCardFinset n ℓ (k + 1) =
      (Finset.Icc 1 (n + 1)).biUnion fun q ↦
        auxSparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) := by
    ext F
    simp only [auxSparseBoundaryCardMinFinset_def, auxSparseBoundaryCardFinset_def,
      auxSparseBoundaryFinset_def,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, h3, hn1F, hSp, hSch, heqTop⟩, hcard⟩
      have hne : F.Nonempty := ⟨n + 1, hn1F⟩
      have hmin_ge : ℓ * k + 1 ≤ F.min' hne := by
        have := hSch hne; rw [hcard] at this; simpa using this
      have hmin_le : F.min' hne ≤ n + 1 :=
        (Finset.mem_Icc.mp (hsub (Finset.min'_mem F hne))).2
      refine ⟨F.min' hne - ℓ * k, ⟨by omega, by omega⟩,
        ⟨⟨hsub, h3, hn1F, hSp, hSch, heqTop⟩, hcard⟩, hne, by omega⟩
    · rintro ⟨_, _, hF, _⟩
      exact hF
  have hdisj2 : (Finset.Icc 1 (n + 1) : Set ℕ).PairwiseDisjoint
      fun q ↦ auxSparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun F hFa hFb ↦ ?_
    simp only [auxSparseBoundaryCardMinFinset_def, Finset.mem_filter] at hFa hFb
    obtain ⟨_, hne₁, hmin₁⟩ := hFa
    obtain ⟨_, hne₂, hmin₂⟩ := hFb
    omega
  rw [h1, Finset.card_biUnion hdisj1, h2, Finset.card_biUnion hdisj2]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  exact (card_auxSparseBoundaryCardMinFinset hk (Finset.mem_Icc.mp hq).1).symm

/-- Total boundary identity: for $n \ge \ell + 1$,
$|\mathcal{E}_{n, \ell+1}| = |\mathcal{F}_{n, \ell}| + 1$. -/
theorem card_partitionsPartsGe_eq_card_auxSparseBoundaryFinset_add_one {n ℓ : ℕ}
    (hn : ℓ + 1 ≤ n) :
    (partitionsPartsGe n (ℓ + 1)).card = (auxSparseBoundaryFinset n ℓ).card + 1 := by
  have h1 : partitionsPartsGe n (ℓ + 1) =
      {Nat.Partition.indiscrete n} ∪
        (Finset.Icc 2 n).biUnion fun k ↦ partitionsPartsGeExact n (ℓ + 1) k := by
    ext p
    simp only [partitionsPartsGe_def, partitionsPartsGeExact_def, Nat.Partition.restricted,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hge
      have hne_parts : p.parts ≠ 0 := by
        intro h0
        have hsum := p.parts_sum
        rw [h0, Multiset.sum_zero] at hsum
        omega
      have hpos_card : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne_parts
      have hcard_le_n : p.parts.card ≤ n := by
        have hle : p.parts.card ≤ p.parts.sum := by
          have hpos : ∀ a ∈ p.parts, 1 ≤ a := fun a ha ↦ p.parts_pos ha
          generalize p.parts = ms at hpos ⊢
          induction ms using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
            have ih' := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
            simp only [Multiset.card_cons, Multiset.sum_cons]
            omega
        rw [p.parts_sum] at hle; exact hle
      rcases eq_or_lt_of_le hpos_card with h1c | h2c
      · left
        have h1c' : p.parts.card = 1 := h1c.symm
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1c'
        have han : a = n := by
          have hsum := p.parts_sum
          rw [ha, Multiset.sum_singleton] at hsum; exact hsum
        apply Nat.Partition.ext
        rw [ha, han, Nat.Partition.indiscrete_parts (by omega)]
      · right
        exact ⟨p.parts.card, ⟨h2c, hcard_le_n⟩, hge, rfl⟩
    · rintro (rfl | ⟨_, _, hge, _⟩)
      · intro i hi
        rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hi
        omega
      · exact hge
  have hdisj_top : Disjoint ({Nat.Partition.indiscrete n} : Finset n.Partition)
      ((Finset.Icc 2 n).biUnion fun k ↦ partitionsPartsGeExact n (ℓ + 1) k) := by
    refine Finset.disjoint_singleton_left.mpr fun h ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_Icc, partitionsPartsGeExact_def,
      Finset.mem_filter] at h
    obtain ⟨k, ⟨hk2, _⟩, _, hcard⟩ := h
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton] at hcard
    omega
  have hdisj1 : (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint
      fun k ↦ partitionsPartsGeExact n (ℓ + 1) k := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    simp only [partitionsPartsGeExact_def, Finset.mem_filter] at hpa hpb
    omega
  have h2 : auxSparseBoundaryFinset n ℓ =
      (Finset.Icc 2 n).biUnion fun k ↦ auxSparseBoundaryCardFinset n ℓ (k + 1) := by
    ext F
    simp only [auxSparseBoundaryFinset_def, auxSparseBoundaryCardFinset_def, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, h3, hn1F, hSp, hSch, heqTop⟩
      have hcard_le : F.card ≤ n + 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      refine ⟨F.card - 1, ⟨by omega, by omega⟩, ⟨hsub, h3, hn1F, hSp, hSch, heqTop⟩, by omega⟩
    · rintro ⟨_, _, hF, _⟩
      exact hF
  have hdisj2 : (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint
      fun k ↦ auxSparseBoundaryCardFinset n ℓ (k + 1) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun F hFa hFb ↦ ?_
    simp only [auxSparseBoundaryCardFinset_def, Finset.mem_filter] at hFa hFb
    omega
  rw [h1, Finset.card_union_of_disjoint hdisj_top, Finset.card_singleton,
    Finset.card_biUnion hdisj1, h2, Finset.card_biUnion hdisj2, Nat.add_comm 1]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact card_partitionsPartsGeExact_eq_card_auxSparseBoundaryCardFinset (Finset.mem_Icc.mp hk).1

/-! ### 3. Top-two difference characterization and cumulative sparse identity -/

/-- Characterization of sparsity failure when replacing $n + 1$ by $n$: for
$A \subseteq \{1, \ldots, n + 1\}$ sparse with $|A| \ge 3$, $n + 1 \in A$, and $n \notin A$,
replacing $n + 1$ by $n$ fails to be sparse if and only if $(n + 1) + a_{p-1} = 2 a_p$. -/
theorem claim_equalTopTwoDiffs_iff_not_isSparse_erase_succ {n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 (n + 1)) (h3 : 3 ≤ A.card) (hn1A : n + 1 ∈ A) (hnA : n ∉ A)
    (hSp : IsSparse A) :
    HasEqualTopTwoDiffs A ↔ ¬ IsSparse (insert n (A.erase (n + 1))) := by
  let s := A.sort (· ≤ ·)
  have hs_len : s.length = A.card := Finset.length_sort _
  have hs_lt : s.Pairwise (· < ·) := pairwise_lt_sort A
  have hne : A.Nonempty := ⟨n + 1, hn1A⟩
  have hmax : s.getLast (sort_ne_nil_of_nonempty hne) = n + 1 := by
    rw [getLast_sort_eq_max' hne]
    exact le_antisymm (Finset.max'_le A hne (n + 1) fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2)
      (Finset.le_max' A (n + 1) hn1A)
  -- Express `insert n (A.erase (n + 1))` via `subLast 1` on `s`
  have hs_ne : s ≠ [] := sort_ne_nil_of_nonempty hne
  have hs_mem_lt : ∀ x ∈ s, x ≤ n + 1 := fun x hx ↦
    (Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))).2
  -- Show `(insert n (A.erase (n + 1))).sort (· ≤ ·) = subLast 1 s`
  have hsubLast_lt : (subLast 1 s).Pairwise (· < ·) := by
    have : ∀ xs : List ℕ, xs.Pairwise (· < ·) → (∀ x ∈ xs, x ≤ n + 1) →
        n ∉ xs → n + 1 ∈ xs → (subLast 1 xs).Pairwise (· < ·) := by
      intro xs hlt hle hn_xs hn1_xs
      induction xs with
      | nil => simp at hn1_xs
      | cons a rest ih =>
        cases rest with
        | nil => exact List.pairwise_singleton _ _
        | cons b tail =>
          rw [List.pairwise_cons] at hlt
          simp only [subLast, List.pairwise_cons]
          have hnot_a : a ≠ n := fun h ↦ hn_xs (h ▸ List.mem_cons_self)
          have hnot_n_rest : n ∉ b :: tail := fun h ↦ hn_xs (List.mem_cons_of_mem a h)
          have hle_a : a ≤ n + 1 := hle a List.mem_cons_self
          have hab : a < b := hlt.1 b List.mem_cons_self
          have hb_le : b ≤ n + 1 := hle b (List.mem_cons_of_mem a List.mem_cons_self)
          have ha_lt_n : a < n := by omega
          have hn1_rest : n + 1 ∈ b :: tail := by
            rcases List.mem_cons.mp hn1_xs with rfl | h
            · omega
            · exact h
          have hih := ih hlt.2 (fun x hx ↦ hle x (List.mem_cons_of_mem a hx))
            hnot_n_rest hn1_rest
          refine ⟨fun z hz ↦ ?_, hih⟩
          cases tail with
          | nil =>
            simp only [subLast, List.mem_singleton] at hz
            have hb_eq : b = n + 1 := by simp at hn1_rest; exact hn1_rest.symm
            omega
          | cons c more =>
            simp only [subLast, List.pairwise_cons, List.mem_cons] at hih hz
            rcases hz with rfl | hz'
            · exact hab
            · exact lt_trans hab (hih.1 z hz')
    exact this s hs_lt hs_mem_lt (by simpa [s] using hnA) (by simpa [s] using hn1A)
  have hB_sort : (insert n (A.erase (n + 1))).sort (· ≤ ·) = subLast 1 s := by
    have hnd : (subLast 1 s).Nodup := hsubLast_lt.imp fun h ↦ h.ne
    have hle : (subLast 1 s).Pairwise (· ≤ ·) := hsubLast_lt.imp fun h ↦ h.le
    have hperm : ((insert n (A.erase (n + 1))).sort (· ≤ ·)).Perm (subLast 1 s) := by
      rw [← Multiset.coe_eq_coe, Finset.sort_eq]
      have hset : (insert n (A.erase (n + 1))) = (subLast 1 s).toFinset := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
        have : ∀ xs : List ℕ, xs.Pairwise (· < ·) → (∀ y ∈ xs, y ≤ n + 1) →
            n ∉ xs → n + 1 ∈ xs → (x ∈ subLast 1 xs ↔ x = n ∨ (x ≠ n + 1 ∧ x ∈ xs)) := by
          intro xs hlt hle hn_xs hn1_xs
          induction xs with
          | nil => simp at hn1_xs
          | cons a rest ih =>
            cases rest with
            | nil =>
              simp only [List.mem_singleton] at hn1_xs
              subst hn1_xs
              simp [subLast]
            | cons b tail =>
              rw [List.pairwise_cons] at hlt
              have ha_le : a ≤ n + 1 := hle a List.mem_cons_self
              have hab : a < b := hlt.1 b List.mem_cons_self
              have hb_le : b ≤ n + 1 := hle b (List.mem_cons_of_mem a List.mem_cons_self)
              have hnot_a : a ≠ n := fun h ↦ hn_xs (h ▸ List.mem_cons_self)
              have ha_lt_n : a < n := by omega
              have hn1_rest : n + 1 ∈ b :: tail := by
                rcases List.mem_cons.mp hn1_xs with rfl | h
                · omega
                · exact h
              have hrec := ih hlt.2 (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
                (fun h ↦ hn_xs (List.mem_cons_of_mem a h)) hn1_rest
              simp only [subLast, List.mem_cons] at hrec ⊢
              constructor
              · rintro (rfl | hx)
                · right; exact ⟨by omega, Or.inl rfl⟩
                · rcases hrec.mp hx with rfl | ⟨hne1, hmem⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hne1, Or.inr hmem⟩
              · rintro (rfl | ⟨hne1, rfl | hmem⟩)
                · right; exact hrec.mpr (Or.inl rfl)
                · left; rfl
                · right; exact hrec.mpr (Or.inr ⟨hne1, hmem⟩)
        rw [this s hs_lt hs_mem_lt (by simpa [s] using hnA) (by simpa [s] using hn1A)]
        simp [s]
      rw [hset, List.toFinset_val, hnd.dedup]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
      (Finset.pairwise_sort _ _) hle
  -- Now compare `HasEqualTopTwoDiffs A` and `IsSparse` on `subLast 1 s`
  rw [hasEqualTopTwoDiffs_iff_lastTwoEqual, isSparse_def, hB_sort]
  -- Reduce to induction on `s` of length ≥ 3
  have hmain : ∀ xs : List ℕ, 3 ≤ xs.length → xs.Pairwise (· < ·) →
      (consecutiveDiffs xs).Pairwise (· ≤ ·) →
      (LastTwoEqual (consecutiveDiffs xs) ↔
        ¬ (consecutiveDiffs (subLast 1 xs)).Pairwise (· ≤ ·)) := by
    intro xs hlen hlt hsp
    induction xs with
    | nil => simp at hlen
    | cons a rest ih =>
      cases rest with
      | nil => simp at hlen
      | cons b tail =>
        cases tail with
        | nil => simp at hlen
        | cons c more =>
          cases more with
          | nil =>
            rw [List.pairwise_cons] at hlt
            have hab : a < b := hlt.1 b List.mem_cons_self
            have hbc : b < c := (List.pairwise_cons.mp hlt.2).1 c List.mem_cons_self
            simp [consecutiveDiffs_cons_cons, consecutiveDiffs_singleton,
              subLast, LastTwoEqual] at hsp ⊢
            omega
          | cons d tail2 =>
            rw [List.pairwise_cons] at hlt
            rw [consecutiveDiffs_cons_cons, List.pairwise_cons] at hsp
            have hrec := ih (by simp) hlt.2 hsp.2
            have hba_le : b - a ≤ c - b := by
              rw [consecutiveDiffs_cons_cons] at hsp
              exact hsp.1 (c - b) List.mem_cons_self
            cases tail2 with
            | nil =>
              have hcb_le_dc : c - b ≤ d - c :=
                (List.pairwise_cons.mp hsp.2).1 (d - c) List.mem_cons_self
              simp only [consecutiveDiffs_cons_cons, consecutiveDiffs_singleton, subLast,
                LastTwoEqual, List.pairwise_cons] at hrec ⊢
              constructor
              · intro heq hpw
                exact (hrec.mp heq) hpw.2
              · intro hnot
                refine hrec.mpr fun hpw2 ↦ hnot ⟨fun z hz ↦ ?_, hpw2⟩
                have hcb_le_d1 : c - b ≤ d - 1 - c := hpw2.1 (d - 1 - c) List.mem_cons_self
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with hzc | hzd <;> omega
            | cons e tail3 =>
              have hcb_le_dc : c - b ≤ d - c :=
                (List.pairwise_cons.mp hsp.2).1 (d - c) List.mem_cons_self
              simp only [consecutiveDiffs_cons_cons, subLast, LastTwoEqual, List.pairwise_cons]
                at hrec ⊢
              constructor
              · intro heq hpw
                exact (hrec.mp heq) hpw.2
              · intro hnot
                refine hrec.mpr fun hpw2 ↦ hnot ⟨fun z hz ↦ ?_, hpw2⟩
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact hba_le
                · rcases hz' with hzd | hz''
                  · omega
                  · have hdc_le_z : d - c ≤ z := hpw2.2.1 z hz''
                    omega
  exact hmain s (by omega) hs_lt hSp

/-- Step recurrence for $|\mathcal{A}_{n, \ell}|$ when $n \ge \ell + 1$:
$|\mathcal{A}_{n+1, \ell}| = |\mathcal{A}_{n, \ell}| + |\mathcal{E}_{n, \ell+1}|$. -/
theorem card_strongSchreierSparseFinset_succ_of_le {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) :
    (strongSchreierSparseFinset (n + 1) ℓ).card =
      (strongSchreierSparseFinset n ℓ).card + (partitionsPartsGe n (ℓ + 1)).card := by
  let f : Finset ℕ → Finset ℕ := fun B ↦ insert (n + 1) (B.erase n)
  have hf_inj : Set.InjOn f (strongSchreierSparseFinset n ℓ) := by
    intro B₁ hB₁ B₂ hB₂ heq
    simp only [Finset.mem_coe, strongSchreierSparseFinset_def, Finset.mem_filter,
      Finset.mem_powerset] at hB₁ hB₂
    have hn1_1 : n + 1 ∉ B₁ := fun h ↦ by
      have := (Finset.mem_Icc.mp (hB₁.1 h)).2; omega
    have hn1_2 : n + 1 ∉ B₂ := fun h ↦ by
      have := (Finset.mem_Icc.mp (hB₂.1 h)).2; omega
    have her : ∀ B : Finset ℕ, n ∈ B → n + 1 ∉ B → insert n ((f B).erase (n + 1)) = B := by
      intro B hnB hn1B
      dsimp [f]
      rw [Finset.erase_insert (fun h ↦ hn1B (Finset.mem_of_mem_erase h)),
        Finset.insert_erase hnB]
    rw [← her B₁ hB₁.2.1 hn1_1, ← her B₂ hB₂.2.1 hn1_2, heq]
  have hsplit : strongSchreierSparseFinset (n + 1) ℓ =
      (strongSchreierSparseFinset n ℓ).image f ∪
        ({{n, n + 1}} ∪ auxSparseBoundaryFinset n ℓ) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      strongSchreierSparseFinset_def, auxSparseBoundaryFinset_def, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hn1A, hSp, hSch⟩
      by_cases hnA : n ∈ A
      · by_cases hcard2 : A.card ≤ 2
        · right; left
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ hnA) (· ▸ hn1A)⟩
          by_contra hne_both
          push Not at hne_both
          have h3 : 3 ≤ A.card := by
            have : ({x, n, n + 1} : Finset ℕ) ⊆ A := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have h3c : ({x, n, n + 1} : Finset ℕ).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp
              · simp [hne_both.1, hne_both.2]
            exact h3c ▸ Finset.card_le_card this
          omega
        · right; right
          have h3 : 3 ≤ A.card := by omega
          refine ⟨hsub, h3, hn1A, hSp, hSch, ?_⟩
          -- When `n ∈ A` and `3 ≤ A.card` and `IsSparse A`, `HasEqualTopTwoDiffs A` holds
          rw [hasEqualTopTwoDiffs_iff_lastTwoEqual]
          let s := A.sort (· ≤ ·)
          have hs_lt : s.Pairwise (· < ·) := pairwise_lt_sort A
          have hs_mem_le : ∀ x ∈ s, x ≤ n + 1 := fun x hx ↦
            (Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))).2
          have : ∀ xs : List ℕ, 3 ≤ xs.length → xs.Pairwise (· < ·) →
              (consecutiveDiffs xs).Pairwise (· ≤ ·) → (∀ x ∈ xs, x ≤ n + 1) →
              n ∈ xs → n + 1 ∈ xs → LastTwoEqual (consecutiveDiffs xs) := by
            intro xs hlen hlt hsp hle hn_xs hn1_xs
            induction xs with
            | nil => simp at hlen
            | cons a rest ih =>
              cases rest with
              | nil => simp at hlen
              | cons b tail =>
                cases tail with
                | nil => simp at hlen
                | cons c more =>
                  cases more with
                  | nil =>
                    rw [List.pairwise_cons] at hlt
                    have hab : a < b := hlt.1 b List.mem_cons_self
                    have hbc : b < c := (List.pairwise_cons.mp hlt.2).1 c List.mem_cons_self
                    have hc_le : c ≤ n + 1 := hle c (by simp)
                    have hn_in : n = a ∨ n = b ∨ n = c := by simpa using hn_xs
                    have hn1_in : n + 1 = a ∨ n + 1 = b ∨ n + 1 = c := by simpa using hn1_xs
                    simp [consecutiveDiffs_cons_cons, consecutiveDiffs_singleton,
                      LastTwoEqual] at hsp ⊢
                    omega
                  | cons d tail2 =>
                    rw [List.pairwise_cons] at hlt
                    rw [consecutiveDiffs_cons_cons, List.pairwise_cons] at hsp
                    have ha_le : a ≤ n + 1 := hle a List.mem_cons_self
                    have hab : a < b := hlt.1 b List.mem_cons_self
                    have hbc : b < c := (List.pairwise_cons.mp hlt.2).1 c List.mem_cons_self
                    have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hlt.2).2).1
                      d List.mem_cons_self
                    have hd_le : d ≤ n + 1 := hle d (by simp)
                    have hn_rest : n ∈ b :: c :: d :: tail2 := by
                      rcases List.mem_cons.mp hn_xs with rfl | h
                      · omega
                      · exact h
                    have hn1_rest : n + 1 ∈ b :: c :: d :: tail2 := by
                      rcases List.mem_cons.mp hn1_xs with rfl | h
                      · omega
                      · exact h
                    exact ih (by simp) hlt.2 hsp.2
                      (fun x hx ↦ hle x (List.mem_cons_of_mem a hx)) hn_rest hn1_rest
          exact this s (by simpa [s] using h3) hs_lt hSp hs_mem_le
            (by simpa [s] using hnA) (by simpa [s] using hn1A)
      · -- `n ∉ A`
        by_cases hcard2 : A.card ≤ 2
        · left
          let B := insert n (A.erase (n + 1))
          have hB_card : B.card = A.card := by
            dsimp [B]
            rw [Finset.card_insert_of_notMem (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hn1A]
            have hpos : 1 ≤ A.card :=
              (Finset.nonempty_of_ne_empty (by intro h; simp [h] at hn1A)).card_pos
            omega
          refine ⟨B, ⟨?_, Finset.mem_insert_self _ _, isSparse_of_card_le_two (by omega), ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx_er
            · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
            · obtain ⟨hne1, hxA⟩ := Finset.mem_erase.mp hx_er
              have h1 := (Finset.mem_Icc.mp (hsub hxA)).1
              have h2 := (Finset.mem_Icc.mp (hsub hxA)).2
              exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
          · intro hB_ne
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hB_ne.card_pos) with h1c | h2c
            · rw [← h1c]
              simp only [Nat.sub_self, mul_zero, zero_add]
              refine Finset.le_min' B _ 1 fun x hx ↦ ?_
              rcases Finset.mem_insert.mp hx with rfl | hx_er
              · omega
              · exact (Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hx_er))).1
            · have hA2 : A.card = 2 := by omega
              have hB2 : B.card = 2 := by omega
              have hA_ne : A.Nonempty := ⟨n + 1, hn1A⟩
              have hminA : ℓ * 1 + 1 ≤ A.min' hA_ne := by
                have := hSch hA_ne; rw [hA2] at this; exact this
              have hmin_lt : A.min' hA_ne < n + 1 := by
                refine lt_of_le_of_ne (Finset.min'_le A (n + 1) hn1A) fun heq ↦ ?_
                have hA1 : A = {n + 1} := by
                  ext x; simp only [Finset.mem_singleton]
                  exact ⟨fun hx ↦ le_antisymm (Finset.mem_Icc.mp (hsub hx)).2
                    (heq ▸ Finset.min'_le A x hx), fun hx ↦ hx ▸ hn1A⟩
                rw [hA1, Finset.card_singleton] at hA2; omega
              have hmin_mem_B : A.min' hA_ne ∈ B :=
                Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hmin_lt.ne, Finset.min'_mem A hA_ne⟩)
              have hB_min : B.min' hB_ne = A.min' hA_ne := by
                refine le_antisymm (Finset.min'_le B _ hmin_mem_B)
                  (Finset.le_min' B _ _ fun x hx ↦ ?_)
                rcases Finset.mem_insert.mp hx with rfl | hx_er
                · omega
                · exact Finset.min'_le A x (Finset.mem_of_mem_erase hx_er)
              rw [hB2, hB_min]; exact hminA
          · dsimp [f, B]
            rw [Finset.erase_insert (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
              Finset.insert_erase hn1A]
        · have h3 : 3 ≤ A.card := by omega
          by_cases heqTop : HasEqualTopTwoDiffs A
          · right; right
            exact ⟨hsub, h3, hn1A, hSp, hSch, heqTop⟩
          · left
            let B := insert n (A.erase (n + 1))
            have hB_sp : IsSparse B := by
              by_contra hnot
              exact heqTop ((claim_equalTopTwoDiffs_iff_not_isSparse_erase_succ
                hsub h3 hn1A hnA hSp).mpr hnot)
            have hB_card : B.card = A.card := by
              dsimp [B]
              rw [Finset.card_insert_of_notMem (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hn1A]
              omega
            refine ⟨B, ⟨?_, Finset.mem_insert_self _ _, hB_sp, ?_⟩, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx_er
              · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
              · obtain ⟨hne1, hxA⟩ := Finset.mem_erase.mp hx_er
                have h1 := (Finset.mem_Icc.mp (hsub hxA)).1
                have h2 := (Finset.mem_Icc.mp (hsub hxA)).2
                exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
            · intro hB_ne
              have hA_ne : A.Nonempty := ⟨n + 1, hn1A⟩
              have hmin_lt_n : A.min' hA_ne < n := by
                by_contra hge_n
                have hsub_pair : A ⊆ {n, n + 1} := by
                  intro x hx
                  have h1 : n ≤ x := by have := Finset.min'_le A x hx; omega
                  have h2 : x ≤ n + 1 := (Finset.mem_Icc.mp (hsub hx)).2
                  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                have hle2 : A.card ≤ ({n, n + 1} : Finset ℕ).card := Finset.card_le_card hsub_pair
                have hc2 : ({n, n + 1} : Finset ℕ).card ≤ 2 :=
                  (Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self n))).le
                omega
              have hmin_mem_B : A.min' hA_ne ∈ B :=
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.min'_mem A hA_ne⟩)
              have hB_min : B.min' hB_ne = A.min' hA_ne := by
                refine le_antisymm (Finset.min'_le B _ hmin_mem_B)
                  (Finset.le_min' B _ _ fun x hx ↦ ?_)
                rcases Finset.mem_insert.mp hx with rfl | hx_er
                · exact hmin_lt_n.le
                · exact Finset.min'_le A x (Finset.mem_of_mem_erase hx_er)
              rw [hB_card, hB_min]
              exact hSch hA_ne
            · dsimp [f, B]
              rw [Finset.erase_insert (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
                Finset.insert_erase hn1A]
    · -- Reverse inclusion
      rintro (⟨B, ⟨hsub, hnB, hSp, hSch⟩, rfl⟩ | rfl | ⟨hsub, h3, hn1A, hSp, hSch, _⟩)
      · have hn1B : n + 1 ∉ B := fun h ↦ by
          have := (Finset.mem_Icc.mp (hsub h)).2; omega
        have hB_ne : B.Nonempty := ⟨n, hnB⟩
        have hf_card : (f B).card = B.card := by
          dsimp [f]
          rw [Finset.card_insert_of_notMem (fun h ↦ hn1B (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hnB]
          have := hB_ne.card_pos; omega
        refine ⟨?_, Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_er
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · obtain ⟨_, hxB⟩ := Finset.mem_erase.mp hx_er
            have h1 := (Finset.mem_Icc.mp (hsub hxB)).1
            have h2 := (Finset.mem_Icc.mp (hsub hxB)).2
            exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
        · by_cases hcard2 : B.card ≤ 2
          · exact isSparse_of_card_le_two (by omega)
          · have hsort_fB : (f B).sort (· ≤ ·) = addLast 1 (B.sort (· ≤ ·)) := by
              let s := B.sort (· ≤ ·)
              have hs_lt : s.Pairwise (· < ·) := pairwise_lt_sort B
              have hs_le_n : ∀ x ∈ s, x ≤ n := fun x hx ↦
                (Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))).2
              have hadd_lt : (addLast 1 s).Pairwise (· < ·) := pairwise_lt_addLast hs_lt
              have hnd : (addLast 1 s).Nodup := hadd_lt.imp fun h ↦ h.ne
              have hle : (addLast 1 s).Pairwise (· ≤ ·) := hadd_lt.imp fun h ↦ h.le
              have hperm : ((f B).sort (· ≤ ·)).Perm (addLast 1 s) := by
                rw [← Multiset.coe_eq_coe, Finset.sort_eq]
                have hset : f B = (addLast 1 s).toFinset := by
                  ext x
                  simp only [f, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
                  have : ∀ xs : List ℕ, xs.Pairwise (· < ·) → (∀ y ∈ xs, y ≤ n) →
                      n ∈ xs → (x ∈ addLast 1 xs ↔ x = n + 1 ∨ (x ≠ n ∧ x ∈ xs)) := by
                    intro xs hlt hle_xs hn_xs
                    induction xs with
                    | nil => simp at hn_xs
                    | cons a rest ih =>
                      cases rest with
                      | nil =>
                        simp only [List.mem_singleton] at hn_xs
                        subst hn_xs
                        simp [addLast]
                      | cons b tail =>
                        rw [List.pairwise_cons] at hlt
                        have ha_le : a ≤ n := hle_xs a List.mem_cons_self
                        have hab : a < b := hlt.1 b List.mem_cons_self
                        have hb_le : b ≤ n := hle_xs b (List.mem_cons_of_mem a List.mem_cons_self)
                        have hn_rest : n ∈ b :: tail := by
                          rcases List.mem_cons.mp hn_xs with rfl | h
                          · omega
                          · exact h
                        have hrec := ih hlt.2 (fun y hy ↦ hle_xs y (List.mem_cons_of_mem a hy))
                          hn_rest
                        simp only [addLast, List.mem_cons] at hrec ⊢
                        constructor
                        · rintro (rfl | hx)
                          · right; exact ⟨by omega, Or.inl rfl⟩
                          · rcases hrec.mp hx with rfl | ⟨hnen, hmem⟩
                            · exact Or.inl rfl
                            · exact Or.inr ⟨hnen, Or.inr hmem⟩
                        · rintro (rfl | ⟨hnen, rfl | hmem⟩)
                          · right; exact hrec.mpr (Or.inl rfl)
                          · left; rfl
                          · right; exact hrec.mpr (Or.inr ⟨hnen, hmem⟩)
                  rw [this s hs_lt hs_le_n (by simpa [s] using hnB)]
                  simp [s]
                rw [hset, List.toFinset_val, hnd.dedup]
              exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
                (Finset.pairwise_sort _ _) hle
            have hdiffs_add : ∀ xs : List ℕ, xs.Pairwise (· ≤ ·) →
                (consecutiveDiffs xs).Pairwise (· ≤ ·) →
                (consecutiveDiffs (addLast 1 xs)).Pairwise (· ≤ ·) := by
              intro xs hle_xs hsp_xs
              induction xs with
              | nil => simp [addLast]
              | cons a rest ih =>
                cases rest with
                | nil => simp [addLast]
                | cons b tail =>
                  cases tail with
                  | nil => simp [addLast]
                  | cons c more =>
                    rw [List.pairwise_cons] at hle_xs
                    rw [consecutiveDiffs_cons_cons, List.pairwise_cons] at hsp_xs
                    have hbc : b ≤ c := (List.pairwise_cons.mp hle_xs.2).1 c List.mem_cons_self
                    have hba_le : b - a ≤ c - b := by
                      rw [consecutiveDiffs_cons_cons] at hsp_xs
                      exact hsp_xs.1 (c - b) List.mem_cons_self
                    have hrec := ih hle_xs.2 hsp_xs.2
                    cases more with
                    | nil =>
                      simp only [addLast, consecutiveDiffs_cons_cons, consecutiveDiffs_singleton,
                        List.pairwise_cons, List.mem_singleton] at hrec ⊢
                      refine ⟨fun z hz ↦ ?_, hrec⟩
                      omega
                    | cons d tail2 =>
                      simp only [addLast, consecutiveDiffs_cons_cons, List.pairwise_cons] at hrec ⊢
                      refine ⟨fun z hz ↦ ?_, hrec⟩
                      simp only [List.mem_cons] at hz
                      rcases hz with rfl | hz'
                      · exact hba_le
                      · exact hba_le.trans (hrec.1 z hz')
            rw [isSparse_def, hsort_fB]
            exact hdiffs_add _ (Finset.pairwise_sort B _) hSp
        · intro hf_ne
          have hmin_le : B.min' hB_ne ≤ (f B).min' hf_ne := by
            refine Finset.le_min' _ _ _ fun x hx ↦ ?_
            rcases Finset.mem_insert.mp hx with rfl | hx_er
            · exact (Finset.mem_Icc.mp (hsub (Finset.min'_mem B hB_ne))).2.trans (Nat.le_succ n)
            · exact Finset.min'_le B x (Finset.mem_of_mem_erase hx_er)
          rw [hf_card]
          exact (hSch hB_ne).trans hmin_le
      · refine ⟨fun x hx ↦ ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          isSparse_of_card_le_two (by simp), fun hne ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hc : ({n, n + 1} : Finset ℕ).card = 2 :=
            Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self n))
          have hmin : ({n, n + 1} : Finset ℕ).min' hne = n := by
            refine le_antisymm (Finset.min'_le _ n (Finset.mem_insert_self _ _))
              (Finset.le_min' _ _ _ fun x hx ↦ ?_)
            simp at hx; omega
          rw [hc, hmin]; omega
      · exact ⟨hsub, hn1A, hSp, hSch⟩
  have hdisj_left : Disjoint ((strongSchreierSparseFinset n ℓ).image f)
      ({{n, n + 1}} ∪ auxSparseBoundaryFinset n ℓ) := by
    refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
    obtain ⟨B, hB_in, rfl⟩ := Finset.mem_image.mp hA1
    have hn_not : n ∉ f B := by simp [f]
    simp only [Finset.mem_union, Finset.mem_singleton, auxSparseBoundaryFinset_def,
      Finset.mem_filter] at hA2
    rcases hA2 with heq | ⟨_, h3, _, _, _, heqTop⟩
    · exact hn_not (heq ▸ Finset.mem_insert_self _ _)
    · simp only [strongSchreierSparseFinset_def, Finset.mem_filter, Finset.mem_powerset] at hB_in
      have hn1B : n + 1 ∉ B := fun h ↦ by
        have := (Finset.mem_Icc.mp (hB_in.1 h)).2; omega
      have hback : insert n ((f B).erase (n + 1)) = B := by
        dsimp [f]
        rw [Finset.erase_insert (fun h ↦ hn1B (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hB_in.2.1]
      have hf_mem : f B ∈ strongSchreierSparseFinset (n + 1) ℓ := by
        rw [hsplit]; exact Finset.mem_union_left _ hA1
      simp only [strongSchreierSparseFinset_def, Finset.mem_filter, Finset.mem_powerset] at hf_mem
      have hnot_sp := (claim_equalTopTwoDiffs_iff_not_isSparse_erase_succ
        hf_mem.1 h3 hf_mem.2.1 hn_not hf_mem.2.2.1).mp heqTop
      rw [hback] at hnot_sp
      exact hnot_sp hB_in.2.2.1
  have hdisj_right : Disjoint ({{n, n + 1}} : Finset (Finset ℕ)) (auxSparseBoundaryFinset n ℓ) := by
    refine Finset.disjoint_singleton_left.mpr fun h ↦ ?_
    simp only [auxSparseBoundaryFinset_def, Finset.mem_filter] at h
    have hc : ({n, n + 1} : Finset ℕ).card ≤ 2 :=
      (Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self n))).le
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj_left,
    Finset.card_union_of_disjoint hdisj_right, Finset.card_image_of_injOn hf_inj,
    Finset.card_singleton, Nat.add_comm 1,
    card_partitionsPartsGe_eq_card_auxSparseBoundaryFinset_add_one hn]

/-- Cumulative partition identity for sparse $\ell$-strong Schreier sets:
for all $n \ge 1$ and $\ell \ge 0$,
$|\mathcal{A}_{n, \ell}| = \sum_{i = 0}^{n - 1} |\mathcal{E}_{i, \ell + 1}|$. -/
theorem card_strongSchreierSparseFinset {n ℓ : ℕ} (hn : 1 ≤ n) :
    (strongSchreierSparseFinset n ℓ).card =
      ∑ i ∈ Finset.range n, (partitionsPartsGe i (ℓ + 1)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    have hA1 : strongSchreierSparseFinset 1 ℓ = {{1}} := by
      ext A
      simp only [strongSchreierSparseFinset_def, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, h1A, _⟩
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1A⟩
        have := Finset.mem_Icc.mp (hsub hx); omega
      · rintro rfl
        exact ⟨Finset.Subset.refl _, Finset.mem_singleton_self 1,
          isSparse_of_card_le_two (by simp), isStrongSchreier_singleton_iff.mpr le_rfl⟩
    have hE0 : partitionsPartsGe 0 (ℓ + 1) = {default} := by
      ext p
      simp [partitionsPartsGe_def, Nat.Partition.restricted, Subsingleton.elim p default]
    simp [hA1, hE0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    by_cases hle : ℓ + 1 ≤ k + 1
    · exact card_strongSchreierSparseFinset_succ_of_le hle
    · push Not at hle
      have hA_eq : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ + 1 → strongSchreierSparseFinset m ℓ = {{m}} := by
        intro m hm1 hml
        ext A
        simp only [strongSchreierSparseFinset_def, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hmA, _, hSch⟩
          have hne : A.Nonempty := ⟨m, hmA⟩
          have hcard1 : A.card = 1 := by
            by_contra hne1
            have h2 : 2 ≤ A.card := by have := hne.card_pos; omega
            have hmin_ge : ℓ * (A.card - 1) + 1 ≤ A.min' hne := hSch hne
            have hmin_lt : A.min' hne < m := by
              refine lt_of_le_of_ne (Finset.min'_le A m hmA) fun heq ↦ ?_
              have hA1 : A = {m} := by
                ext x; simp only [Finset.mem_singleton]
                exact ⟨fun hx ↦ le_antisymm (Finset.mem_Icc.mp (hsub hx)).2
                  (heq ▸ Finset.min'_le A x hx), fun hx ↦ hx ▸ hmA⟩
              rw [hA1, Finset.card_singleton] at h2; omega
            have h1_le_sub : 1 ≤ A.card - 1 := by omega
            have hmul : ℓ * 1 ≤ ℓ * (A.card - 1) := Nat.mul_le_mul_left ℓ h1_le_sub
            omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
          rw [Finset.mem_singleton.mp hmA]
        · rintro rfl
          exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩),
            Finset.mem_singleton_self m, isSparse_of_card_le_two (by simp),
            isStrongSchreier_singleton_iff.mpr hm1⟩
      have hE0 : partitionsPartsGe (k + 1) (ℓ + 1) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
        simp only [partitionsPartsGe_def, Nat.Partition.restricted, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        have hne : p.parts ≠ 0 := by
          intro h0; have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hx1 := hp x hx
        have hx2 := Nat.Partition.le_of_mem_parts hx
        omega
      rw [hA_eq (k + 1 + 1) (by omega) (by omega), hA_eq (k + 1) (by omega) (by omega),
        hE0, Finset.card_singleton, Finset.card_singleton, Finset.card_empty, Nat.add_zero]

end Papers.arxiv_2311_01926
