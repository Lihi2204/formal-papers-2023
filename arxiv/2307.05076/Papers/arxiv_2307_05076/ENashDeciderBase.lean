module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ENashUpperBound
public import Papers.arxiv_2307_05076.Automata.LTLToNBWPolyTime
public import Papers.arxiv_2307_05076.Automata.PitermanPolyTime
public import Papers.arxiv_2307_05076.Automata.ParityGamesPolyTime
import Mathlib.Tactic.Linarith

/-!
# Executable Building Blocks for the Double-Exponential E-Nash Decider

Defines the budget-clamped mixed-radix primitives (`rawProfileCount`, `rawSetActionIdx`,
`rawProdList`, `rawUnpackMixed`, `rawPackMixed`), the executable punishment parity-game builder
(`buildRawPunGame`), fixed-point bitvector reachability (`rawReachIn`), and the top-level
decision procedure `decideENash` together with its polynomial double-log budget
`enashDoubleLogBound`.

## Main definitions

* `Papers.arxiv_2307_05076.rawProfileCount`: budget-clamped action-profile count.
* `Papers.arxiv_2307_05076.rawSetActionIdx`: non-recursive mixed-radix profile update.
* `Papers.arxiv_2307_05076.rawProdList`: budget-clamped product of a list of dimensions.
* `Papers.arxiv_2307_05076.rawUnpackMixed`: mixed-radix digit unpacking.
* `Papers.arxiv_2307_05076.rawPackMixed`: budget-clamped mixed-radix digit packing.
* `Papers.arxiv_2307_05076.buildRawPunGame`: executable punishment parity-game builder.
* `Papers.arxiv_2307_05076.rawReachIn`: fixed-point bitvector reachability inside an allowed set.
* `Papers.arxiv_2307_05076.enashDoubleLogBound`: polynomial bound `L(G, Υ)` for double-exp budget.
* `Papers.arxiv_2307_05076.decideENash`: executable E-Nash decision procedure.

## Main results

* `Papers.arxiv_2307_05076.rawSetActionIdx_eq`: agreement with `setActionIdx`.
* `Papers.arxiv_2307_05076.buildRawPunGame_toParityGame`: agreement with `punGame`.
* `Papers.arxiv_2307_05076.rawReachIn_getD_eq`: agreement with `ReachIn`.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Budgeted Action-Profile Count and Non-Recursive Coordinate Update -/

/-- Budget-clamped product `min (profileCount cs) M`. -/
@[expose] def rawProfileCount (cs : List ℕ) (M : ℕ) : ℕ :=
  cs.foldl (fun acc a => min (acc * (a + 1)) M) (min 1 M)

private lemma foldl_mul_succ_le (cs : List ℕ) (M acc : ℕ) (hacc : acc ≤ M) :
    cs.foldl (fun x a => min (x * (a + 1)) M) acc ≤ M := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons a rest ih => exact ih _ (min_le_right _ M)

theorem rawProfileCount_le (cs : List ℕ) (M : ℕ) : rawProfileCount cs M ≤ M :=
  foldl_mul_succ_le cs M (min 1 M) (min_le_right 1 M)

private lemma foldl_mul_succ_eq (cs : List ℕ) (M acc : ℕ)
    (hM : acc * profileCount cs ≤ M) :
    cs.foldl (fun x a => min (x * (a + 1)) M) acc = acc * profileCount cs := by
  induction cs generalizing acc with
  | nil => simp [profileCount_nil]
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hprod : profileCount (a :: rest) = (a + 1) * profileCount rest := profileCount_cons a rest
    have hstep : acc * (a + 1) ≤ M := by
      have hpos : 1 ≤ profileCount rest := profileCount_pos rest
      have h1 : acc * (a + 1) ≤ acc * (a + 1) * profileCount rest :=
        Nat.le_mul_of_pos_right _ hpos
      rw [mul_assoc] at h1
      exact h1.trans (hprod ▸ hM)
    rw [Nat.min_eq_left hstep, ih (acc * (a + 1)) (by rw [mul_assoc]; exact hprod ▸ hM),
      mul_assoc, hprod]

theorem rawProfileCount_eq (cs : List ℕ) {M : ℕ} (hM : profileCount cs ≤ M) :
    rawProfileCount cs M = profileCount cs := by
  unfold rawProfileCount
  have h1 : 1 ≤ M := le_trans (profileCount_pos cs) hM
  rw [Nat.min_eq_left h1, foldl_mul_succ_eq cs M 1 (by simpa using hM), one_mul]

private lemma profileCount_take_le (cs : List ℕ) (i : ℕ) :
    profileCount (cs.take i) ≤ profileCount cs := by
  induction cs generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, profileCount_nil]
      exact profileCount_pos _
    | succ i =>
      simp only [List.take_succ_cons, profileCount_cons]
      exact Nat.mul_le_mul_left (a + 1) (ih i)

/-- Non-recursive mixed-radix profile update matching `setActionIdx`. -/
@[expose] def rawSetActionIdx (cs : List ℕ) (idx i v M : ℕ) : ℕ :=
  if i < cs.length then
    let pref := rawProfileCount (cs.take i) M
    let a := cs.getD i 0
    let oldD := (idx / pref) % (a + 1)
    idx - oldD * pref + (v % (a + 1)) * pref
  else idx

private lemma setActionIdx_eq_formula (cs : List ℕ) (idx i v : ℕ) :
    setActionIdx cs idx i v =
      if i < cs.length then
        let pref := profileCount (cs.take i)
        let a := cs.getD i 0
        let oldD := (idx / pref) % (a + 1)
        idx - oldD * pref + (v % (a + 1)) * pref
      else idx := by
  induction cs generalizing idx i with
  | nil => simp [setActionIdx_nil]
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [setActionIdx_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
        List.take_zero, profileCount_nil, List.getD_cons_zero, Nat.div_one, mul_one]
      have hdm := Nat.mod_add_div idx (a + 1)
      omega
    | succ i =>
      simp only [setActionIdx_succ, List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons,
        List.getD_cons_succ]
      rw [ih (idx / (a + 1)) i]
      by_cases hlt : i < rest.length
      · simp only [hlt, ↓reduceIte]
        set pref' := profileCount (rest.take i)
        set b := rest.getD i 0
        have hpref : profileCount (a :: rest.take i) = (a + 1) * pref' :=
          profileCount_cons a (rest.take i)
        rw [hpref, Nat.div_div_eq_div_mul]
        set oldD := (idx / ((a + 1) * pref')) % (b + 1)
        have hle1 : oldD * pref' ≤ idx / (a + 1) := by
          have h1 : oldD ≤ (idx / (a + 1)) / pref' := by
            rw [Nat.div_div_eq_div_mul]; exact Nat.mod_le _ _
          calc oldD * pref' ≤ ((idx / (a + 1)) / pref') * pref' := Nat.mul_le_mul_right _ h1
            _ ≤ idx / (a + 1) := Nat.div_mul_le_self _ _
        have hdm : idx % (a + 1) + (a + 1) * (idx / (a + 1)) = idx := Nat.mod_add_div idx (a + 1)
        have hmulSub : (a + 1) * (idx / (a + 1) - oldD * pref') =
            (a + 1) * (idx / (a + 1)) - oldD * ((a + 1) * pref') := by
          rw [Nat.mul_sub, show (a + 1) * (oldD * pref') = oldD * ((a + 1) * pref') by ring]
        have hle2 : oldD * ((a + 1) * pref') ≤ (a + 1) * (idx / (a + 1)) := by
          calc oldD * ((a + 1) * pref') = (a + 1) * (oldD * pref') := by ring
            _ ≤ (a + 1) * (idx / (a + 1)) := Nat.mul_le_mul_left _ hle1
        calc idx % (a + 1) + (a + 1) * (idx / (a + 1) - oldD * pref' + v % (b + 1) * pref')
            = idx % (a + 1) + (a + 1) * (idx / (a + 1) - oldD * pref') +
                v % (b + 1) * ((a + 1) * pref') := by ring
          _ = idx % (a + 1) + ((a + 1) * (idx / (a + 1)) - oldD * ((a + 1) * pref')) +
                v % (b + 1) * ((a + 1) * pref') := by rw [hmulSub]
          _ = (idx % (a + 1) + (a + 1) * (idx / (a + 1))) - oldD * ((a + 1) * pref') +
                v % (b + 1) * ((a + 1) * pref') := by omega
          _ = idx - oldD * ((a + 1) * pref') + v % (b + 1) * ((a + 1) * pref') := by rw [hdm]
      · simp only [hlt, ↓reduceIte]
        exact Nat.mod_add_div idx (a + 1)

theorem rawSetActionIdx_eq (cs : List ℕ) (idx i v : ℕ) {M : ℕ}
    (hM : profileCount cs ≤ M) :
    rawSetActionIdx cs idx i v M = setActionIdx cs idx i v := by
  rw [setActionIdx_eq_formula]
  unfold rawSetActionIdx
  by_cases hlt : i < cs.length
  · simp only [hlt, ↓reduceIte, rawProfileCount_eq _ ((profileCount_take_le cs i).trans hM)]
  · simp only [hlt, ↓reduceIte]

/-! ### Budgeted Mixed-Radix Packing and Unpacking -/

/-- Budget-clamped product `min dims.prod M`. -/
@[expose] def rawProdList (dims : List ℕ) (M : ℕ) : ℕ :=
  dims.foldl (fun acc d => min (acc * d) M) (min 1 M)

private lemma foldl_mul_le (dims : List ℕ) (M acc : ℕ) (hacc : acc ≤ M) :
    dims.foldl (fun x d => min (x * d) M) acc ≤ M := by
  induction dims generalizing acc with
  | nil => exact hacc
  | cons d rest ih => exact ih _ (min_le_right _ M)

theorem rawProdList_le (dims : List ℕ) (M : ℕ) : rawProdList dims M ≤ M :=
  foldl_mul_le dims M (min 1 M) (min_le_right 1 M)

private lemma list_prod_pos {dims : List ℕ} (hpos : ∀ d ∈ dims, 0 < d) : 0 < dims.prod := by
  induction dims with
  | nil => simp
  | cons d rest ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (hpos d (List.mem_cons_self ..))
      (ih fun x hx => hpos x (List.mem_cons_of_mem d hx))

private lemma foldl_mul_eq (dims : List ℕ) (M acc : ℕ)
    (hpos : ∀ d ∈ dims, 0 < d) (hM : acc * dims.prod ≤ M) :
    dims.foldl (fun x d => min (x * d) M) acc = acc * dims.prod := by
  induction dims generalizing acc with
  | nil => simp
  | cons d rest ih =>
    simp only [List.foldl_cons, List.prod_cons] at hM ⊢
    have hrestPos : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem d hx)
    have hstep : acc * d ≤ M := by
      have h1 : acc * d ≤ acc * d * rest.prod := Nat.le_mul_of_pos_right _ (list_prod_pos hrestPos)
      rw [mul_assoc] at h1
      exact h1.trans hM
    rw [Nat.min_eq_left hstep, ih (acc * d) hrestPos (by rw [mul_assoc]; exact hM), mul_assoc]

theorem rawProdList_eq (dims : List ℕ) {M : ℕ}
    (hpos : ∀ d ∈ dims, 0 < d) (hM : dims.prod ≤ M) :
    rawProdList dims M = dims.prod := by
  unfold rawProdList
  have h1 : 1 ≤ M := le_trans (list_prod_pos hpos) hM
  rw [Nat.min_eq_left h1, foldl_mul_eq dims M 1 hpos (by simpa using hM), one_mul]

/-- Unpack natural number `x` into mixed-radix digits for bases `dims` (least significant first). -/
@[expose] def rawUnpackMixed (dims : List ℕ) (x : ℕ) : List ℕ :=
  (dims.foldl (fun (st : ℕ × List ℕ) d => (st.1 / d, (st.1 % d) :: st.2)) (x, [])).2.reverse

private lemma foldl_unpackMixed_spec (dims : List ℕ) :
    ∀ x acc,
      (dims.foldl (fun (st : ℕ × List ℕ) d => (st.1 / d, (st.1 % d) :: st.2)) (x, acc)).2 =
        (rawUnpackMixed dims x).reverse ++ acc := by
  induction dims with
  | nil => intro x acc; simp [rawUnpackMixed]
  | cons d rest ih =>
    intro x acc
    unfold rawUnpackMixed
    simp only [List.foldl_cons]
    rw [ih (x / d) ((x % d) :: acc), ih (x / d) [x % d]]
    simp [List.append_assoc]

theorem rawUnpackMixed_nil (x : ℕ) : rawUnpackMixed [] x = [] := rfl

theorem rawUnpackMixed_cons (d : ℕ) (rest : List ℕ) (x : ℕ) :
    rawUnpackMixed (d :: rest) x = (x % d) :: rawUnpackMixed rest (x / d) := by
  conv_lhs => unfold rawUnpackMixed
  simp only [List.foldl_cons]
  rw [foldl_unpackMixed_spec rest (x / d) [x % d]]
  simp

theorem rawUnpackMixed_length (dims : List ℕ) (x : ℕ) :
    (rawUnpackMixed dims x).length = dims.length := by
  induction dims generalizing x with
  | nil => rfl
  | cons d rest ih => simp [rawUnpackMixed_cons, ih]

theorem rawUnpackMixed_getD_lt (dims : List ℕ) (x : ℕ)
    (hpos : ∀ d ∈ dims, 0 < d) {j : ℕ} (hj : j < dims.length) :
    (rawUnpackMixed dims x).getD j 0 < dims[j] := by
  induction dims generalizing x j with
  | nil => cases hj
  | cons d rest ih =>
    cases j with
    | zero =>
      simp only [rawUnpackMixed_cons, List.getD_cons_zero, List.getElem_cons_zero]
      exact Nat.mod_lt x (hpos d (List.mem_cons_self ..))
    | succ j =>
      simp only [rawUnpackMixed_cons, List.getD_cons_succ, List.getElem_cons_succ]
      exact ih (x / d) (fun y hy => hpos y (List.mem_cons_of_mem d hy)) (Nat.lt_of_succ_lt_succ hj)

/-- Budget-clamped mixed-radix packing of `ds` with bases `dims` (least significant first). -/
@[expose] def rawPackMixed (dims ds : List ℕ) (M : ℕ) : ℕ :=
  (dims.zip ds).reverse.foldl (fun acc p => min (p.2 + p.1 * acc) M) 0

theorem rawPackMixed_nil (M : ℕ) : rawPackMixed [] [] M = 0 := rfl

theorem rawPackMixed_cons (d v : ℕ) (restD restV : List ℕ) (M : ℕ) :
    rawPackMixed (d :: restD) (v :: restV) M =
      min (v + d * rawPackMixed restD restV M) M := by
  unfold rawPackMixed
  simp [List.zip_cons_cons, List.reverse_cons, List.foldl_append]

theorem rawPackMixed_le (dims ds : List ℕ) (M : ℕ) : rawPackMixed dims ds M ≤ M := by
  unfold rawPackMixed
  have h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc ≤ M →
      l.foldl (fun x p => min (p.2 + p.1 * x) M) acc ≤ M := by
    intro l
    induction l with
    | nil => intro _ hacc; exact hacc
    | cons p rest ih => intro _ _; exact ih _ (min_le_right _ M)
  exact h _ 0 (Nat.zero_le M)

theorem rawPackMixed_lt {dims ds : List ℕ} {M : ℕ}
    (hlen : ds.length = dims.length)
    (hdig : ∀ (j : ℕ) (hj : j < dims.length), ds.getD j 0 < dims[j])
    (hM : dims.prod ≤ M) :
    rawPackMixed dims ds M < dims.prod := by
  induction dims generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [rawPackMixed]
    | cons _ _ => simp at hlen
  | cons d rest ih =>
    cases ds with
    | nil => simp at hlen
    | cons v restV =>
      have hlen' : restV.length = rest.length := by simpa using hlen
      have hvLt : v < d := hdig 0 (by simp)
      have hdig' : ∀ (j : ℕ) (hj : j < rest.length), restV.getD j 0 < rest[j] := fun j hj =>
        hdig (j + 1) (Nat.succ_lt_succ hj)
      have hrestLe : rest.prod ≤ M :=
        (Nat.le_mul_of_pos_left _ (by omega : 0 < d)).trans (by simpa using hM)
      have hrec : rawPackMixed rest restV M < rest.prod := ih hlen' hdig' hrestLe
      have hsumLt : v + d * rawPackMixed rest restV M < d * rest.prod := by
        have h1 : rawPackMixed rest restV M + 1 ≤ rest.prod := hrec
        calc v + d * rawPackMixed rest restV M
            < d + d * rawPackMixed rest restV M := Nat.add_lt_add_right hvLt _
          _ = d * (rawPackMixed rest restV M + 1) := by ring
          _ ≤ d * rest.prod := Nat.mul_le_mul_left d h1
      rw [rawPackMixed_cons, List.prod_cons]
      exact (min_le_left _ M).trans_lt hsumLt

theorem rawUnpackMixed_rawPackMixed {dims ds : List ℕ} {M : ℕ}
    (hlen : ds.length = dims.length)
    (hdig : ∀ (j : ℕ) (hj : j < dims.length), ds.getD j 0 < dims[j])
    (hM : dims.prod ≤ M) :
    rawUnpackMixed dims (rawPackMixed dims ds M) = ds := by
  induction dims generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons d rest ih =>
    cases ds with
    | nil => simp at hlen
    | cons v restV =>
      have hlen' : restV.length = rest.length := by simpa using hlen
      have hvLt : v < d := hdig 0 (by simp)
      have hdig' : ∀ (j : ℕ) (hj : j < rest.length), restV.getD j 0 < rest[j] := fun j hj =>
        hdig (j + 1) (Nat.succ_lt_succ hj)
      have hrestLe : rest.prod ≤ M :=
        (Nat.le_mul_of_pos_left _ (by omega : 0 < d)).trans (by simpa using hM)
      have hrec : rawPackMixed rest restV M < rest.prod := rawPackMixed_lt hlen' hdig' hrestLe
      have hsumLe : v + d * rawPackMixed rest restV M ≤ M := by
        have hsumLt : v + d * rawPackMixed rest restV M < d * rest.prod := by
          calc v + d * rawPackMixed rest restV M
              < d + d * rawPackMixed rest restV M := Nat.add_lt_add_right hvLt _
            _ = d * (rawPackMixed rest restV M + 1) := by ring
            _ ≤ d * rest.prod := Nat.mul_le_mul_left d hrec
        exact le_of_lt (hsumLt.trans_le (by simpa using hM))
      rw [rawPackMixed_cons, Nat.min_eq_left hsumLe, rawUnpackMixed_cons]
      have hmod : (v + d * rawPackMixed rest restV M) % d = v := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvLt]
      have hdiv : (v + d * rawPackMixed rest restV M) / d = rawPackMixed rest restV M := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hvLt, Nat.zero_add]
      rw [hmod, hdiv, ih hlen' hdig' hrestLe]

theorem rawPackMixed_rawUnpackMixed {dims : List ℕ} {x M : ℕ}
    (hpos : ∀ d ∈ dims, 0 < d) (hx : x < dims.prod) (hM : dims.prod ≤ M) :
    rawPackMixed dims (rawUnpackMixed dims x) M = x := by
  induction dims generalizing x with
  | nil =>
    simp only [List.prod_nil] at hx
    rw [rawUnpackMixed_nil, rawPackMixed_nil]
    omega
  | cons d rest ih =>
    have hdPos : 0 < d := hpos d (List.mem_cons_self ..)
    have hrestPos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem d hy)
    have hdivLt : x / d < rest.prod := Nat.div_lt_of_lt_mul (by simpa using hx)
    have hrestLe : rest.prod ≤ M :=
      (Nat.le_mul_of_pos_left _ hdPos).trans (by simpa using hM)
    rw [rawUnpackMixed_cons, rawPackMixed_cons, ih hrestPos hdivLt hrestLe, Nat.mod_add_div]
    exact Nat.min_eq_left (le_of_lt (hx.trans_le hM))

/-! ### Executable Punishment Parity-Game Builder (`buildRawPunGame`) -/

/-- Default empty `RawDPW` used for totalized list lookup. -/
@[expose] def defaultRawDPW : RawDPW := ⟨0, 0, [], []⟩

/-- Executable flat-table builder for the punishment parity game of agent `i` and DPW `D`. -/
@[expose] def buildRawPunGame (G : FinGame) (D : RawDPW) (i M : ℕ) : RawParityGame :=
  let S := G.statesMinusOne + 1
  let Q := D.numStates
  let SQ := min (S * Q) M
  let P := rawProfileCount G.actionCounts M
  let V := min (SQ * (1 + P)) M
  let acI := G.actionCounts.getD i 0 + 1
  { numVerts := V
    owner := (List.range V).map fun u => decide (u < SQ)
    prio := (List.range V).map fun u =>
      let sq := if u < SQ then u else (u - SQ) / P
      D.prio.getD (sq % Q) 0
    edge := (List.range V).map fun u =>
      (List.range V).map fun v =>
        if u < SQ then
          decide (SQ ≤ v ∧ (v - SQ) / P = u)
        else
          let rem := u - SQ
          let sq := rem / P
          let α := rem % P
          let s := sq / Q
          let q := sq % Q
          let q' := ((D.step.getD q []).getD (s % S) 0) % Q
          (List.range acI).any fun a =>
            let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
            v == s' * Q + q' }

private lemma fin_val_eq_of_heq_pg {n m : ℕ} {a : Fin n} {b : Fin m}
    (h : n = m) (hab : a ≍ b) : a.val = b.val := by
  cases h; cases hab; rfl

theorem buildRawPunGame_toParityGame (G : FinGame) (D : RawDPW) (i : Fin G.actionCounts.length)
    (hQ : 0 < D.numStates) {M : ℕ}
    (hM : punNumVerts G (D.toDPW (G.statesMinusOne + 1) hQ) ≤ M) :
    (buildRawPunGame G D i.val M).toParityGame =
      punGame G (D.toDPW (G.statesMinusOne + 1) hQ) i hQ := by
  set S := G.statesMinusOne + 1
  set Q := D.numStates
  set P := profileCount G.actionCounts
  have hSQpos : 0 < S * Q := Nat.mul_pos (Nat.succ_pos _) hQ
  have hPunEq : punNumVerts G (D.toDPW S hQ) = S * Q * (1 + P) := rfl
  have hSQle : S * Q ≤ M :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + P)).trans (hPunEq ▸ hM)
  have hPle : P ≤ M := by
    have h1 : P ≤ 1 + P := Nat.le_add_left P 1
    have h2 : 1 + P ≤ S * Q * (1 + P) := Nat.le_mul_of_pos_left _ hSQpos
    exact (h1.trans h2).trans (hPunEq ▸ hM)
  have hPeq : rawProfileCount G.actionCounts M = P := rawProfileCount_eq G.actionCounts hPle
  have hSQeq : min (S * Q) M = S * Q := Nat.min_eq_left hSQle
  have hVeq : min (min (S * Q) M * (1 + rawProfileCount G.actionCounts M)) M = S * Q * (1 + P) := by
    rw [hSQeq, hPeq, Nat.min_eq_left (hPunEq ▸ hM)]
  have hAcEq : G.actionCounts.getD i.val 0 = G.actionCounts[i] := by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  apply ParityGame.ext
  · exact hVeq
  · refine Function.hfunext (congrArg Fin hVeq) fun u₁ u₂ hu => ?_
    have hv : u₁.val = u₂.val := fin_val_eq_of_heq_pg hVeq hu
    have hlt : u₂.val < S * Q * (1 + P) := by rw [← hVeq, ← hv]; exact u₁.isLt
    rw [heq_eq_eq]
    change ((List.range (min (min (S * Q) M * (1 + rawProfileCount G.actionCounts M)) M)).map
        fun u => decide (u < min (S * Q) M)).getD u₁.val false =
      decide (u₂.val < S * Q)
    rw [hVeq, hSQeq, hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
  · refine Function.hfunext (congrArg Fin hVeq) fun u₁ u₂ hu => ?_
    have hv : u₁.val = u₂.val := fin_val_eq_of_heq_pg hVeq hu
    have hlt : u₂.val < S * Q * (1 + P) := by rw [← hVeq, ← hv]; exact u₁.isLt
    rw [heq_eq_eq]
    change ((List.range (min (min (S * Q) M * (1 + rawProfileCount G.actionCounts M)) M)).map
        fun u =>
          let sq := if u < min (S * Q) M then u
            else (u - min (S * Q) M) / rawProfileCount G.actionCounts M
          D.prio.getD (sq % Q) 0).getD u₁.val 0 = _
    rw [hVeq, hSQeq, hPeq, hv, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some]
    rfl
  · refine Function.hfunext (congrArg Fin hVeq) fun u₁ u₂ hu => ?_
    refine Function.hfunext (congrArg Fin hVeq) fun v₁ v₂ hv => ?_
    have hvu : u₁.val = u₂.val := fin_val_eq_of_heq_pg hVeq hu
    have hvv : v₁.val = v₂.val := fin_val_eq_of_heq_pg hVeq hv
    have hltU : u₂.val < S * Q * (1 + P) := by rw [← hVeq, ← hvu]; exact u₁.isLt
    have hltV : v₂.val < S * Q * (1 + P) := by rw [← hVeq, ← hvv]; exact v₁.isLt
    rw [heq_eq_eq]
    change ((((List.range (min (min (S * Q) M * (1 + rawProfileCount G.actionCounts M)) M)).map
        fun u => (List.range (min (min (S * Q) M * (1 + rawProfileCount G.actionCounts M)) M)).map
          fun v =>
            if u < min (S * Q) M then
              decide (min (S * Q) M ≤ v ∧
                (v - min (S * Q) M) / rawProfileCount G.actionCounts M = u)
            else
              let rem := u - min (S * Q) M
              let sq := rem / rawProfileCount G.actionCounts M
              let α := rem % rawProfileCount G.actionCounts M
              let s := sq / Q
              let q := sq % Q
              let q' := ((D.step.getD q []).getD (s % S) 0) % Q
              (List.range (G.actionCounts.getD i.val 0 + 1)).any fun a =>
                let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i.val a M)
                v == s' * Q + q').getD u₁.val []).getD v₁.val false) = _
    rw [hVeq, hSQeq, hPeq, hAcEq, hvu, hvv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hltU, List.getElem?_range hltV, Option.map_some, Option.getD_some]
    by_cases hlt : u₂.val < S * Q
    · simp only [hlt, ↓reduceIte]
      change decide (S * Q ≤ v₂.val ∧ (v₂.val - S * Q) / P = u₂.val) =
        if u₂.val < S * Q then decide (S * Q ≤ v₂.val ∧ (v₂.val - S * Q) / P = u₂.val) else _
      simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      change ((List.range (G.actionCounts[i] + 1)).any fun a =>
          v₂.val == G.transRaw ((u₂.val - S * Q) / P / Q)
            (rawSetActionIdx G.actionCounts ((u₂.val - S * Q) % P) i.val a M) * Q +
            ((D.step[((u₂.val - S * Q) / P % Q)]?.getD [])[((u₂.val - S * Q) / P / Q % S)]?.getD
              0) % Q) =
        if u₂.val < S * Q then _ else
          (List.range (G.actionCounts[i] + 1)).any fun a =>
            v₂.val == G.transRaw ((u₂.val - S * Q) / P / Q)
              (setActionIdx G.actionCounts ((u₂.val - S * Q) % P) i.val a) * Q +
              ((D.step.getD ((u₂.val - S * Q) / P % Q) []).getD
                ((u₂.val - S * Q) / P / Q % S) 0) % Q
      simp only [hlt, ↓reduceIte]
      congr 1
      funext a
      rw [rawSetActionIdx_eq G.actionCounts _ i.val a hPle,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]

/-! ### Executable Product-Graph Reachability (`rawReachIn`) -/

/-- One breadth-first expansion step inside `allowed` over an adjacency matrix `adj`. -/
@[expose] def rawReachStep (V : ℕ) (adj : List (List Bool)) (allowed : List Bool)
    (vis : List Bool) : List Bool :=
  (List.range V).map fun v =>
    allowed.getD v false &&
      (vis.getD v false ||
        (List.range V).any fun u => vis.getD u false && (adj.getD u []).getD v false)

/-- Bitvector of all vertices reachable from `src` staying inside `allowed`. -/
@[expose] def rawReachIn (V : ℕ) (adj : List (List Bool)) (allowed : List Bool) (src : ℕ) :
    List Bool :=
  (rawReachStep V adj allowed)^[V]
    ((List.range V).map fun v => (v == src) && allowed.getD v false)

theorem rawReachStep_length (V : ℕ) (adj : List (List Bool)) (allowed vis : List Bool) :
    (rawReachStep V adj allowed vis).length = V := by
  simp [rawReachStep]

private lemma rawReachStep_getD {V : ℕ} (adj : List (List Bool)) (allowed vis : List Bool)
    {v : ℕ} (hv : v < V) :
    (rawReachStep V adj allowed vis).getD v false =
      (allowed.getD v false &&
        (vis.getD v false ||
          (List.range V).any fun u => vis.getD u false && (adj.getD u []).getD v false)) := by
  simp [rawReachStep, List.getD_eq_getElem?_getD, hv]

private lemma bvToFinset_rawReachStep_sub (V : ℕ) (adj : List (List Bool))
    (allowed vis : List Bool)
    (hSub : ∀ u : Fin V, vis.getD u.val false = true → allowed.getD u.val false = true) :
    bvToFinset V vis ⊆ bvToFinset V (rawReachStep V adj allowed vis) := by
  intro u hu
  rw [mem_bvToFinset_iff] at hu ⊢
  rw [rawReachStep_getD adj allowed vis u.isLt]
  simp only [hu, hSub u hu, Bool.true_or, Bool.and_self]

private lemma rawReachStep_iter_sub_allowed (V : ℕ) (adj : List (List Bool))
    (allowed : List Bool) (src k : ℕ) (u : Fin V) :
    ((rawReachStep V adj allowed)^[k]
      ((List.range V).map fun v => (v == src) && allowed.getD v false)).getD u.val false = true →
    allowed.getD u.val false = true := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range u.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true]
    exact fun h => h.2
  | succ k _ =>
    rw [Function.iterate_succ_apply', rawReachStep_getD adj allowed _ u.isLt, Bool.and_eq_true]
    exact fun h => h.1

private lemma rawReachStep_eq_of_bvToFinset_eq (V : ℕ) (adj : List (List Bool))
    (allowed : List Bool) {vis₁ vis₂ : List Bool}
    (h : bvToFinset V vis₁ = bvToFinset V vis₂) :
    rawReachStep V adj allowed vis₁ = rawReachStep V adj allowed vis₂ := by
  have hpt : ∀ u < V, vis₁.getD u false = vis₂.getD u false := by
    intro u hu
    have hiff : vis₁.getD u false = true ↔ vis₂.getD u false = true := by
      have := Finset.ext_iff.mp h ⟨u, hu⟩
      simpa only [mem_bvToFinset_iff] using this
    cases h1 : vis₁.getD u false <;> cases h2 : vis₂.getD u false <;> simp_all
  apply List.ext_getElem
  · simp [rawReachStep]
  · intro v hv _
    have hvLt : v < V := by simpa [rawReachStep] using hv
    simp only [rawReachStep, List.getElem_map, List.getElem_range]
    rw [hpt v hvLt]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨u, hu, h1⟩; exact ⟨u, hu, by rwa [← hpt u hu]⟩
    · rintro ⟨u, hu, h1⟩; exact ⟨u, hu, by rwa [hpt u hu]⟩

private lemma rawReachIn_fixed (V : ℕ) (adj : List (List Bool)) (allowed : List Bool) (src : ℕ) :
    bvToFinset V (rawReachStep V adj allowed (rawReachIn V adj allowed src)) =
      bvToFinset V (rawReachIn V adj allowed src) := by
  let initBv := (List.range V).map fun v => (v == src) && allowed.getD v false
  let f : ℕ → Finset (Fin V) := fun k => bvToFinset V ((rawReachStep V adj allowed)^[k] initBv)
  have hmono : ∀ k, f k ⊆ f (k + 1) := fun k => by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact bvToFinset_rawReachStep_sub V adj allowed _
      (rawReachStep_iter_sub_allowed V adj allowed src k)
  have hstab : ∀ k, f k = f (k + 1) → f (k + 1) = f (k + 2) := fun k hk => by
    dsimp only [f] at hk ⊢
    have h1 := rawReachStep_eq_of_bvToFinset_eq V adj allowed hk
    conv_lhs => rw [Function.iterate_succ_apply']
    conv_rhs => rw [Function.iterate_succ_apply']
    exact congrArg (bvToFinset V) h1
  have hstabAll : ∀ k m, f k = f (k + 1) → f (k + m) = f k := by
    intro k m hk
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 : f (k + m) = f (k + m + 1) := by
        clear ih
        induction m with
        | zero => exact hk
        | succ m ihm => exact hstab (k + m) ihm
      rw [show k + (m + 1) = k + m + 1 by omega, ← h1, ih]
  have hExFix : ∃ k ≤ V, f k = f (k + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ V + 1, k ≤ (f k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : f k ⊂ f (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hno k (by omega)⟩
        have hclt := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have hleV : (f (V + 1)).card ≤ V := by
      calc (f (V + 1)).card ≤ (Finset.univ : Finset (Fin V)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = V := by simp
    have := hcard (V + 1) le_rfl
    omega
  obtain ⟨k, hkLe, hfk⟩ := hExFix
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkLe
  have hVeq : f V = f k := (congrArg f hd).trans (hstabAll k d hfk)
  have hV1eq : f (V + 1) = f k :=
    (congrArg f (show V + 1 = k + (d + 1) by omega)).trans (hstabAll k (d + 1) hfk)
  have hEq : f (V + 1) = f V := hV1eq.trans hVeq.symm
  dsimp only [f] at hEq
  rw [Function.iterate_succ_apply'] at hEq
  exact hEq

theorem rawReachIn_getD_eq {V : ℕ} (adj : List (List Bool)) (allowed : List Bool)
    (src dst : Fin V) :
    (rawReachIn V adj allowed src.val).getD dst.val false = true ↔
      ReachIn (fun u v : Fin V => (adj.getD u.val []).getD v.val false = true)
        (fun u : Fin V => allowed.getD u.val false = true) src dst := by
  let E : Fin V → Fin V → Prop := fun u v => (adj.getD u.val []).getD v.val false = true
  let P : Fin V → Prop := fun u => allowed.getD u.val false = true
  constructor
  · intro h
    suffices ∀ k (v : Fin V),
        ((rawReachStep V adj allowed)^[k]
          ((List.range V).map fun x => (x == src.val) && allowed.getD x false)).getD v.val false =
            true →
        ReachIn E P src v from this V dst h
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [Function.iterate_zero_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range v.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true,
        beq_iff_eq] at hv
      have hvEq : v = src := Fin.ext hv.1
      subst hvEq
      exact ReachIn.refl hv.2
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply', rawReachStep_getD adj allowed _ v.isLt,
        Bool.and_eq_true, Bool.or_eq_true] at hv
      rcases hv.2 with hvPrev | hEx
      · exact ih v hvPrev
      · rw [List.any_eq_true] at hEx
        obtain ⟨u, huMem, huProp⟩ := hEx
        have huLt : u < V := List.mem_range.mp huMem
        rw [Bool.and_eq_true] at huProp
        exact ReachIn.trans (ih ⟨u, huLt⟩ huProp.1)
          (ReachIn.step (rawReachStep_iter_sub_allowed V adj allowed src.val k ⟨u, huLt⟩ huProp.1)
            huProp.2 (ReachIn.refl hv.1))
  · intro hR
    have hSelf : ∀ u : Fin V, P u → u ∈ bvToFinset V (rawReachIn V adj allowed u.val) := by
      intro u hu
      have h0 : u ∈ bvToFinset V
          ((List.range V).map fun x => (x == u.val) && allowed.getD x false) := by
        rw [mem_bvToFinset_iff]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt,
          Option.map_some, Option.getD_some, beq_self_eq_true, Bool.true_and]
        exact hu
      have hmonoIter : ∀ k,
          bvToFinset V ((List.range V).map fun x => (x == u.val) && allowed.getD x false) ⊆
            bvToFinset V ((rawReachStep V adj allowed)^[k]
              ((List.range V).map fun x => (x == u.val) && allowed.getD x false)) := by
        intro k
        induction k with
        | zero => exact Finset.Subset.refl _
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact ihk.trans (bvToFinset_rawReachStep_sub V adj allowed _
            (rawReachStep_iter_sub_allowed V adj allowed u.val k))
      exact hmonoIter V h0
    have hstepTo : ∀ u a b : Fin V,
        a ∈ bvToFinset V (rawReachIn V adj allowed u.val) →
        E a b → P b → b ∈ bvToFinset V (rawReachIn V adj allowed u.val) := by
      intro u a b ha hab hb
      rw [← rawReachIn_fixed V adj allowed u.val, mem_bvToFinset_iff,
        rawReachStep_getD adj allowed _ b.isLt, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨hb, Or.inr ?_⟩
      rw [List.any_eq_true]
      have hab' : (adj.getD a.val []).getD b.val false = true := hab
      exact ⟨a.val, List.mem_range.mpr a.isLt,
        by simp only [(mem_bvToFinset_iff V _ a).mp ha, hab', Bool.and_self]⟩
    have hclosed : ∀ {u x y : Fin V}, ReachIn E P x y →
        x ∈ bvToFinset V (rawReachIn V adj allowed u.val) →
        y ∈ bvToFinset V (rawReachIn V adj allowed u.val) := by
      intro u x y hxy hx
      induction hxy with
      | refl _ => exact hx
      | step _ hxyE hrest ih2 =>
        exact ih2 (hstepTo u _ _ hx hxyE (ReachIn.head_mem hrest))
    exact (mem_bvToFinset_iff V _ dst).mp (hclosed hR (hSelf src (ReachIn.head_mem hR)))

/-! ### Executable E-Nash Decision Procedure (`decideENash`) -/

/-- Executable formula size `φ.size + 1` via `ltlToRawNBW` at unit budget `M = 1`. -/
@[expose] def ltlRawSize (φ : LTL ℕ) : ℕ :=
  (ltlToRawNBW 1 1 [] φ 1).numStates

private lemma pow2Bounded_one (m : ℕ) : pow2Bounded m 1 = 1 := by
  induction m with
  | zero => exact pow2Bounded_zero 1
  | succ m ih => rw [pow2Bounded_succ, ih]; rfl

theorem ltlRawSize_eq (φ : LTL ℕ) : ltlRawSize φ = φ.size + 1 := by
  unfold ltlRawSize
  rw [ltlToRawNBW_numStates, pow2Bounded_one, one_mul]

/-- Polynomial double-logarithmic budget `L(G, Υ)` such that `2 ^ (2 ^ L(G, Υ))` exceeds all
automaton, parity-game, Zielonka-step, product-graph, and threshold sizes. -/
@[expose] def enashDoubleLogBound (G : FinGame) (Υ : LTL ℕ) : ℕ :=
  let S := G.statesMinusOne + 1
  let n := G.actionCounts.length
  let aMax := G.actionCounts.foldl max 0
  let sMax := max (ltlRawSize Υ)
    ((G.goals.take n).foldl (fun acc φ => max acc (ltlRawSize φ)) 2)
  let B := S + n + aMax + sMax + 4
  10 * B ^ 2

theorem enashDoubleLogBound_eq (G : FinGame) (Υ : LTL ℕ) :
    enashDoubleLogBound G Υ =
      10 * ((G.statesMinusOne + 1) + G.actionCounts.length + G.actionCounts.foldl max 0 +
        max (ltlRawSize Υ)
          ((G.goals.take G.actionCounts.length).foldl
            (fun acc φ => max acc (ltlRawSize φ)) 2) + 4) ^ 2 := rfl

/-- Single product-graph transition on packed vertex index `u` and action profile index `α`. -/
@[expose] def rawProdStep (G : FinGame) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (dims : List ℕ) (M u α : ℕ) : ℕ :=
  let uDigits := rawUnpackMixed dims u
  let s := uDigits.getD 0 0
  let qΥ := uDigits.getD 1 0
  let s' := G.transRaw s α
  let qΥ' := ((DΥ.step.getD qΥ []).getD s 0) % DΥ.numStates
  let n := G.actionCounts.length
  let qAs' := (List.range n).map fun i =>
    let D := agentDPWs.getD i defaultRawDPW
    ((D.step.getD (uDigits.getD (i + 2) 0) []).getD s 0) % D.numStates
  rawPackMixed dims (s' :: qΥ' :: qAs') M

theorem rawProdStep_eq (G : FinGame) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (dims : List ℕ) (M u α : ℕ) :
    rawProdStep G DΥ agentDPWs dims M u α =
      let uDigits := rawUnpackMixed dims u
      let s := uDigits.getD 0 0
      let qΥ := uDigits.getD 1 0
      let s' := G.transRaw s α
      let qΥ' := ((DΥ.step.getD qΥ []).getD s 0) % DΥ.numStates
      let qAs' := (List.range G.actionCounts.length).map fun i =>
        let D := agentDPWs.getD i defaultRawDPW
        ((D.step.getD (uDigits.getD (i + 2) 0) []).getD s 0) % D.numStates
      rawPackMixed dims (s' :: qΥ' :: qAs') M := rfl

/-- Executable deviation-safety check for packed vertex `u` and action profile index `α`. -/
@[expose] def rawSafeAction (G : FinGame) (agentDPWs : List RawDPW) (punWin0 : List (List Bool))
    (dims : List ℕ) (M wMask u α : ℕ) : Bool :=
  let uDigits := rawUnpackMixed dims u
  let s := uDigits.getD 0 0
  let n := G.actionCounts.length
  (List.range n).all fun i =>
    bitAt wMask i ||
      (List.range (G.actionCounts.getD i 0 + 1)).all fun a =>
        let D := agentDPWs.getD i defaultRawDPW
        let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
        let q' := ((D.step.getD (uDigits.getD (i + 2) 0) []).getD s 0) % D.numStates
        !((punWin0.getD i []).getD (s' * D.numStates + q') false)

theorem rawSafeAction_eq (G : FinGame) (agentDPWs : List RawDPW) (punWin0 : List (List Bool))
    (dims : List ℕ) (M wMask u α : ℕ) :
    rawSafeAction G agentDPWs punWin0 dims M wMask u α =
      let uDigits := rawUnpackMixed dims u
      let s := uDigits.getD 0 0
      (List.range G.actionCounts.length).all fun i =>
        bitAt wMask i ||
          (List.range (G.actionCounts.getD i 0 + 1)).all fun a =>
            let D := agentDPWs.getD i defaultRawDPW
            let s' := G.transRaw s (rawSetActionIdx G.actionCounts α i a M)
            let q' := ((D.step.getD (uDigits.getD (i + 2) 0) []).getD s 0) % D.numStates
            !((punWin0.getD i []).getD (s' * D.numStates + q') false) := rfl

/-- Executable check for a fixed winning-set mask `wMask` and threshold tuple `thIdx`. -/
@[expose] def rawCheckThreshold (V n : ℕ) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (dims thDims : List ℕ) (adj : List (List Bool)) (stemReach : List Bool)
    (wMask thIdx : ℕ) : Bool :=
  let ks := rawUnpackMixed thDims thIdx
  let eGoal := 2 * ks.getD 0 0
  let safeMask := (List.range V).map fun u =>
    let uDigits := rawUnpackMixed dims u
    decide (eGoal ≤ DΥ.prio.getD (uDigits.getD 1 0) 0) &&
      (List.range n).all fun i =>
        !bitAt wMask i ||
          decide (2 * ks.getD (i + 1) 0 ≤
            (agentDPWs.getD i defaultRawDPW).prio.getD (uDigits.getD (i + 2) 0) 0)
  (List.range V).any fun vStar =>
    stemReach.getD vStar false && safeMask.getD vStar false &&
      let fromStar := rawReachIn V adj safeMask vStar
      ((List.range V).any fun u =>
        safeMask.getD u false && (adj.getD vStar []).getD u false &&
          (rawReachIn V adj safeMask u).getD vStar false) &&
      ((List.range V).any fun w =>
        safeMask.getD w false &&
          (DΥ.prio.getD ((rawUnpackMixed dims w).getD 1 0) 0 == eGoal) &&
          fromStar.getD w false &&
          (rawReachIn V adj safeMask w).getD vStar false) &&
      ((List.range n).all fun i =>
        !bitAt wMask i ||
          (List.range V).any fun w =>
            safeMask.getD w false &&
              ((agentDPWs.getD i defaultRawDPW).prio.getD
                ((rawUnpackMixed dims w).getD (i + 2) 0) 0 == 2 * ks.getD (i + 1) 0) &&
              fromStar.getD w false &&
              (rawReachIn V adj safeMask w).getD vStar false)

theorem rawCheckThreshold_eq (V n : ℕ) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (dims thDims : List ℕ) (adj : List (List Bool)) (stemReach : List Bool)
    (wMask thIdx : ℕ) :
    rawCheckThreshold V n DΥ agentDPWs dims thDims adj stemReach wMask thIdx =
      let ks := rawUnpackMixed thDims thIdx
      let eGoal := 2 * ks.getD 0 0
      let safeMask := (List.range V).map fun u =>
        let uDigits := rawUnpackMixed dims u
        decide (eGoal ≤ DΥ.prio.getD (uDigits.getD 1 0) 0) &&
          (List.range n).all fun i =>
            !bitAt wMask i ||
              decide (2 * ks.getD (i + 1) 0 ≤
                (agentDPWs.getD i defaultRawDPW).prio.getD (uDigits.getD (i + 2) 0) 0)
      (List.range V).any fun vStar =>
        stemReach.getD vStar false && safeMask.getD vStar false &&
          let fromStar := rawReachIn V adj safeMask vStar
          ((List.range V).any fun u =>
            safeMask.getD u false && (adj.getD vStar []).getD u false &&
              (rawReachIn V adj safeMask u).getD vStar false) &&
          ((List.range V).any fun w =>
            safeMask.getD w false &&
              (DΥ.prio.getD ((rawUnpackMixed dims w).getD 1 0) 0 == eGoal) &&
              fromStar.getD w false &&
              (rawReachIn V adj safeMask w).getD vStar false) &&
          ((List.range n).all fun i =>
            !bitAt wMask i ||
              (List.range V).any fun w =>
                safeMask.getD w false &&
                  ((agentDPWs.getD i defaultRawDPW).prio.getD
                    ((rawUnpackMixed dims w).getD (i + 2) 0) 0 == 2 * ks.getD (i + 1) 0) &&
                  fromStar.getD w false &&
                  (rawReachIn V adj safeMask w).getD vStar false) := rfl

/-- Executable check for a fixed winning-set mask `wMask`. -/
@[expose] def rawCheckMask (G : FinGame) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (punWin0 : List (List Bool)) (dims thDims : List ℕ) (V P initIdx thCount M wMask : ℕ) :
    Bool :=
  let n := G.actionCounts.length
  let adj := (List.range V).map fun u =>
    (List.range V).map fun v =>
      (List.range P).any fun α =>
        rawSafeAction G agentDPWs punWin0 dims M wMask u α &&
          (rawProdStep G DΥ agentDPWs dims M u α == v)
  let stemReach := rawReachIn V adj (bvAll V) initIdx
  (List.range thCount).any fun thIdx =>
    rawCheckThreshold V n DΥ agentDPWs dims thDims adj stemReach wMask thIdx

theorem rawCheckMask_eq (G : FinGame) (DΥ : RawDPW) (agentDPWs : List RawDPW)
    (punWin0 : List (List Bool)) (dims thDims : List ℕ) (V P initIdx thCount M wMask : ℕ) :
    rawCheckMask G DΥ agentDPWs punWin0 dims thDims V P initIdx thCount M wMask =
      let n := G.actionCounts.length
      let adj := (List.range V).map fun u =>
        (List.range V).map fun v =>
          (List.range P).any fun α =>
            rawSafeAction G agentDPWs punWin0 dims M wMask u α &&
              (rawProdStep G DΥ agentDPWs dims M u α == v)
      let stemReach := rawReachIn V adj (bvAll V) initIdx
      (List.range thCount).any fun thIdx =>
        rawCheckThreshold V n DΥ agentDPWs dims thDims adj stemReach wMask thIdx := rfl

/-- Executable E-Nash decision procedure taking `((G, Υ), M)` with unary budget `M`. -/
@[expose] def decideENash (inp : (FinGame × LTL ℕ) × ℕ) : Bool :=
  let G := inp.1.1
  let Υ := inp.1.2
  let M := inp.2
  let S := G.statesMinusOne + 1
  let Pr := G.propsMinusOne + 1
  let n := G.actionCounts.length
  let P := rawProfileCount G.actionCounts M
  let RΥ := ltlToRawNBW S Pr G.labelTable Υ M
  let DΥ := rawNBWToRawDPW S RΥ M
  let agentNBWs := (List.range n).map fun i =>
    ltlToRawNBW S Pr G.labelTable (G.goals.getD i .top) M
  let agentDPWs := agentNBWs.map fun R => rawNBWToRawDPW S R M
  let punWin0 := (List.range n).map fun i =>
    solveParityGameRaw (buildRawPunGame G (agentDPWs.getD i defaultRawDPW) i M) M
  let dims := S :: DΥ.numStates :: agentDPWs.map RawDPW.numStates
  let V := rawProdList dims M
  let initIdx := rawPackMixed dims (0 :: DΥ.init :: agentDPWs.map RawDPW.init) M
  let thDims := (RΥ.numStates + 1) :: agentNBWs.map (fun R => R.numStates + 1)
  let thCount := rawProdList thDims M
  (List.range (pow2Bounded n M)).any fun wMask =>
    rawCheckMask G DΥ agentDPWs punWin0 dims thDims V P initIdx thCount M wMask

theorem decideENash_eq (G : FinGame) (Υ : LTL ℕ) (M : ℕ) :
    decideENash ((G, Υ), M) =
      let S := G.statesMinusOne + 1
      let Pr := G.propsMinusOne + 1
      let n := G.actionCounts.length
      let P := rawProfileCount G.actionCounts M
      let RΥ := ltlToRawNBW S Pr G.labelTable Υ M
      let DΥ := rawNBWToRawDPW S RΥ M
      let agentNBWs := (List.range n).map fun i =>
        ltlToRawNBW S Pr G.labelTable (G.goals.getD i .top) M
      let agentDPWs := agentNBWs.map fun R => rawNBWToRawDPW S R M
      let punWin0 := (List.range n).map fun i =>
        solveParityGameRaw (buildRawPunGame G (agentDPWs.getD i defaultRawDPW) i M) M
      let dims := S :: DΥ.numStates :: agentDPWs.map RawDPW.numStates
      let V := rawProdList dims M
      let initIdx := rawPackMixed dims (0 :: DΥ.init :: agentDPWs.map RawDPW.init) M
      let thDims := (RΥ.numStates + 1) :: agentNBWs.map (fun R => R.numStates + 1)
      let thCount := rawProdList thDims M
      (List.range (pow2Bounded n M)).any fun wMask =>
        rawCheckMask G DΥ agentDPWs punWin0 dims thDims V P initIdx thCount M wMask := rfl

end

end Papers.arxiv_2307_05076
