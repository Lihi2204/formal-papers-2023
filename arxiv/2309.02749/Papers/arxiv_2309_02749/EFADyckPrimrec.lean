module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.EFADyckEngine
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Section 4 (Part 5b): Word-EFA Subdivision, Bounded `FinENFA`, Product Digraph, and `Primrec`

Effective constructions and primitive-recursiveness proofs for Theorem `main.tex:414-416` of
Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular
Languages"* (`arXiv:2309.02749`), built atop `EFADyckEngine`.

## Main definitions

* `Papers.arxiv_2309_02749.RawWordEFA`: raw finite word-EFA tuple.
* `Papers.arxiv_2309_02749.maxEdgeWordLen`, `subdivWordEdges`, `WordWalk`: chain subdivision
  from word-labeled edges to single-generator edges.
* `Papers.arxiv_2309_02749.allIdxSeqs`, `encIdxSeq`, `efaBState`, `seqIsIdentity`,
  `wordEFABoundedENFA`: effective `FinENFA` recognizing `L(A, ≤ c)`.
* `Papers.arxiv_2309_02749.wordEFAProdDFADigraph`, `decWordEFAGmcLe`: product digraph with a
  `FinDFA` and total primitive-recursive decision procedure for `∀ n, gmc(n) ≤ c`.

## Main results

* `subdivWordEdges_walk_iff`: exact walk equivalence between `DyckWalk (subdivWordEdges Q edges)`
  and `WordWalk edges` on original vertices `< Q`.
* `primrec_decWordEFAGmcLe`: `decWordEFAGmcLe symm` is primitive recursive.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Word-labeled digraph subdivision into single-generator edges -/

/-- Raw finite word-EFA tuple `(numStates, numAlpha, start, accept, edges)` where each edge
`(q, a, q', w)` carries a word `w : List (ℕ × Bool)` of generator literals. -/
abbrev RawWordEFA := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List (ℕ × Bool))

/-- Strict upper bound `1 + max |w|` on word lengths in a list of word-labeled edges. -/
def maxEdgeWordLen (edges : List (ℕ × ℕ × List (ℕ × Bool))) : ℕ :=
  1 + edges.foldl (fun acc e ↦ max acc e.2.2.length) 0

/-- Subdivide word-labeled edges `(p, q, w)` on vertices `< Q` into single-generator edges on
vertices `< Q + edges.length * maxEdgeWordLen edges`. -/
def subdivWordEdges (Q : ℕ) (edges : List (ℕ × ℕ × List (ℕ × Bool))) :
    List (ℕ × ℕ × Option (ℕ × Bool)) :=
  let M := maxEdgeWordLen edges
  (List.range edges.length).flatMap fun idx ↦
    match edges[idx]? with
    | none => []
    | some e =>
      if decide (e.1 < Q) && decide (e.2.1 < Q) then
        let base := Q + idx * M
        let stepEdges := (List.range e.2.2.length).flatMap fun j ↦
          match e.2.2[j]? with
          | none => []
          | some x => [(base + j, base + j + 1, some x)]
        [(e.1, base, none)] ++ stepEdges ++ [(base + e.2.2.length, e.2.1, none)]
      else []

private lemma length_lt_maxEdgeWordLen (edges : List (ℕ × ℕ × List (ℕ × Bool)))
    {e : ℕ × ℕ × List (ℕ × Bool)} (he : e ∈ edges) :
    e.2.2.length < maxEdgeWordLen edges := by
  unfold maxEdgeWordLen
  have hfold : ∀ (l : List (ℕ × ℕ × List (ℕ × Bool))) (acc : ℕ),
      acc ≤ l.foldl (fun a x ↦ max a x.2.2.length) acc ∧
      ∀ x ∈ l, x.2.2.length ≤ l.foldl (fun a x ↦ max a x.2.2.length) acc := by
    intro l; induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
    | cons y rest ih =>
      intro acc; rcases ih (max acc y.2.2.length) with ⟨h1, h2⟩
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'
  have := (hfold edges 0).2 e he; omega

/-- Every subdivided edge has endpoints strictly below `Q + edges.length * maxEdgeWordLen edges`. -/
theorem subdivWordEdges_lt (Q : ℕ) (edges : List (ℕ × ℕ × List (ℕ × Bool))) :
    ∀ e ∈ subdivWordEdges Q edges,
      e.1 < Q + edges.length * maxEdgeWordLen edges ∧
      e.2.1 < Q + edges.length * maxEdgeWordLen edges := by
  intro e he
  simp only [subdivWordEdges, List.mem_flatMap, List.mem_range] at he
  rcases he with ⟨idx, hidx, hbody⟩
  simp only [List.getElem?_eq_getElem hidx] at hbody
  split_ifs at hbody with hQ
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    have hM := length_lt_maxEdgeWordLen edges (List.getElem_mem hidx)
    have hmul : (idx + 1) * maxEdgeWordLen edges ≤ edges.length * maxEdgeWordLen edges :=
      Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, Nat.one_mul] at hmul
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hbody
    rcases hbody with (rfl | ⟨j, hj, hstep⟩) | rfl
    · dsimp only []; exact ⟨by omega, by omega⟩
    · simp only [List.getElem?_eq_getElem hj, List.mem_singleton] at hstep; subst hstep
      dsimp only []; exact ⟨by omega, by omega⟩
    · dsimp only []; exact ⟨by omega, by omega⟩
  · cases hbody

/-- Walk relation on original vertices `< Q` using word-labeled edges. -/
inductive WordWalk (edges : List (ℕ × ℕ × List (ℕ × Bool))) :
    ℕ → ℕ → List (ℕ × Bool) → Prop
  | nil (p : ℕ) : WordWalk edges p p []
  | cons {p p' q : ℕ} {w₁ w₂ : List (ℕ × Bool)}
      (he : (p, p', w₁) ∈ edges) (hrest : WordWalk edges p' q w₂) :
      WordWalk edges p q (w₁ ++ w₂)

/-- Exact walk equivalence between the subdivided single-generator digraph and the original
word-labeled digraph on vertices `< Q`. -/
theorem subdivWordEdges_walk_iff (Q : ℕ) (edges : List (ℕ × ℕ × List (ℕ × Bool)))
    (hedges : ∀ e ∈ edges, e.1 < Q ∧ e.2.1 < Q)
    {p q : ℕ} (hp : p < Q) (hq : q < Q) (w : List (ℕ × Bool)) :
    DyckWalk (subdivWordEdges Q edges) p q w ↔ WordWalk edges p q w := by
  let M := maxEdgeWordLen edges
  have hmid_inj : ∀ {idx₁ j₁ idx₂ j₂ : ℕ}, j₁ < M → j₂ < M →
      Q + idx₁ * M + j₁ = Q + idx₂ * M + j₂ → idx₁ = idx₂ ∧ j₁ = j₂ := by
    intro idx₁ j₁ idx₂ j₂ hj₁ hj₂ h
    have h1 : M * idx₁ + j₁ = M * idx₂ + j₂ := by
      rw [Nat.mul_comm M idx₁, Nat.mul_comm M idx₂]; omega
    have hMpos : 0 < M := by omega
    have hdiv := congrArg (· / M) h1
    have hmod := congrArg (· % M) h1
    rw [Nat.mul_add_div hMpos, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj₁,
      Nat.div_eq_of_lt hj₂, add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
    exact ⟨hdiv, hmod⟩
  constructor
  · intro hdw
    have hgen : ∀ (u v : ℕ) (w : List (ℕ × Bool)), DyckWalk (subdivWordEdges Q edges) u v w →
        v < Q →
        (u < Q → WordWalk edges u v w) ∧
        (∀ idx (hidx : idx < edges.length) (j : ℕ) (hj : j ≤ (edges[idx]'hidx).2.2.length),
          u = Q + idx * M + j →
          ∃ wrest, w = (edges[idx]'hidx).2.2.drop j ++ wrest ∧
            WordWalk edges (edges[idx]'hidx).2.1 v wrest) := by
      intro u v w hdw
      induction hdw with
      | nil u =>
        intro hv
        refine ⟨fun _ ↦ .nil u, fun idx hidx j hj hu ↦ by omega⟩
      | @cons_none u u' v w he hrest ih =>
        intro hv
        rcases ih hv with ⟨ihQ, ihMid⟩
        simp only [subdivWordEdges, List.mem_flatMap, List.mem_range] at he
        rcases he with ⟨idx, hidx, hbody⟩
        simp only [List.getElem?_eq_getElem hidx] at hbody
        have hQ := hedges (edges[idx]'hidx) (List.getElem_mem hidx)
        simp only [hQ.1, hQ.2, decide_true, Bool.and_self, ↓reduceIte, List.mem_append,
          List.mem_singleton, List.mem_flatMap, List.mem_range] at hbody
        rcases hbody with (hEntry | ⟨j, hj, hstep⟩) | hExit
        · simp only [Prod.mk.injEq, and_true] at hEntry
          rcases hEntry with ⟨rfl, rfl⟩
          refine ⟨fun _ ↦ ?_, fun _ _ _ _ hu ↦ by omega⟩
          rcases ihMid idx hidx 0 (Nat.zero_le _) (by simp [M]) with ⟨wrest, rfl, hww⟩
          simp only [List.drop_zero]
          exact WordWalk.cons (List.getElem_mem hidx) hww
        · simp only [List.getElem?_eq_getElem hj, List.mem_singleton, Prod.mk.injEq] at hstep
          cases hstep.2.2
        · simp only [Prod.mk.injEq, and_true] at hExit
          rcases hExit with ⟨rfl, rfl⟩
          refine ⟨fun hlt ↦ by omega, fun idx' hidx' j hj hu ↦ ?_⟩
          have hM1 := length_lt_maxEdgeWordLen edges (List.getElem_mem hidx)
          have hM2 := length_lt_maxEdgeWordLen edges (List.getElem_mem hidx')
          rcases hmid_inj (by omega) hM1 hu.symm with ⟨rfl, rfl⟩
          refine ⟨w, by simp, ihQ hQ.2⟩
      | @cons_some u u' v x w he hrest ih =>
        intro hv
        rcases ih hv with ⟨ihQ, ihMid⟩
        simp only [subdivWordEdges, List.mem_flatMap, List.mem_range] at he
        rcases he with ⟨idx, hidx, hbody⟩
        simp only [List.getElem?_eq_getElem hidx] at hbody
        have hQ := hedges (edges[idx]'hidx) (List.getElem_mem hidx)
        simp only [hQ.1, hQ.2, decide_true, Bool.and_self, ↓reduceIte, List.mem_append,
          List.mem_singleton, List.mem_flatMap, List.mem_range] at hbody
        rcases hbody with (hEntry | ⟨j, hj, hstep⟩) | hExit
        · simp only [Prod.mk.injEq] at hEntry; cases hEntry.2.2
        · simp only [List.getElem?_eq_getElem hj, List.mem_singleton, Prod.mk.injEq,
            Option.some.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          refine ⟨fun hlt ↦ by omega, fun idx' hidx' j' hj' hu ↦ ?_⟩
          have hM1 := length_lt_maxEdgeWordLen edges (List.getElem_mem hidx)
          have hM2 := length_lt_maxEdgeWordLen edges (List.getElem_mem hidx')
          rcases hmid_inj (by omega) (by omega) hu.symm with ⟨rfl, rfl⟩
          rcases ihMid idx' hidx' (j' + 1) hj (by dsimp only [M]; omega) with ⟨wrest, rfl, hww⟩
          refine ⟨wrest, ?_, hww⟩
          rw [← List.cons_append, List.cons_getElem_drop_succ]
        · simp only [Prod.mk.injEq] at hExit; cases hExit.2.2
    exact (hgen p q w hdw hq).1 hp
  · intro hww
    induction hww with
    | nil p => exact .nil p
    | @cons p p' q w₁ w₂ he hrest ih =>
      rcases List.getElem_of_mem he with ⟨idx, hidx, he_eq⟩
      have hQ := hedges (edges[idx]'hidx) (List.getElem_mem hidx)
      have hEntry : (p, Q + idx * M, none) ∈ subdivWordEdges Q edges := by
        simp only [subdivWordEdges, List.mem_flatMap, List.mem_range]
        refine ⟨idx, hidx, ?_⟩
        simp only [List.getElem?_eq_getElem hidx, he_eq]
        rw [he_eq] at hQ
        simp [hQ.1, hQ.2, M]
      have hExit : (Q + idx * M + w₁.length, p', none) ∈ subdivWordEdges Q edges := by
        simp only [subdivWordEdges, List.mem_flatMap, List.mem_range]
        refine ⟨idx, hidx, ?_⟩
        simp only [List.getElem?_eq_getElem hidx, he_eq]
        rw [he_eq] at hQ
        simp [hQ.1, hQ.2, M]
      have hChain : ∀ k (hk : k ≤ w₁.length),
          DyckWalk (subdivWordEdges Q edges) (Q + idx * M + (w₁.length - k))
            (Q + idx * M + w₁.length) (w₁.drop (w₁.length - k)) := by
        intro k
        induction k with
        | zero => intro _; simp only [tsub_zero, List.drop_length]; exact .nil _
        | succ k' ihk =>
          intro hk
          let j := w₁.length - (k' + 1)
          have hj : j < w₁.length := by omega
          have hstep_mem : (Q + idx * M + j, Q + idx * M + j + 1, some (w₁[j]'hj)) ∈
              subdivWordEdges Q edges := by
            simp only [subdivWordEdges, List.mem_flatMap, List.mem_range]
            refine ⟨idx, hidx, ?_⟩
            simp only [List.getElem?_eq_getElem hidx, he_eq]
            rw [he_eq] at hQ
            simp only [hQ.1, hQ.2, decide_true, Bool.and_self, ↓reduceIte,
              List.mem_append, List.mem_flatMap, List.mem_range]
            left; right
            refine ⟨j, hj, ?_⟩
            simp [List.getElem?_eq_getElem hj, M]
          have hsub_eq : w₁.length - k' = j + 1 := by omega
          have htail := ihk (by omega)
          rw [hsub_eq] at htail
          have hadd : Q + idx * M + (j + 1) = Q + idx * M + j + 1 := by omega
          rw [hadd] at htail
          have hdrop : w₁.drop j = w₁[j]'hj :: w₁.drop (j + 1) :=
            (List.cons_getElem_drop_succ (h := hj)).symm
          rw [hdrop]
          exact DyckWalk.cons_some hstep_mem htail
      have hChainFull : DyckWalk (subdivWordEdges Q edges) (Q + idx * M)
          (Q + idx * M + w₁.length) w₁ := by
        simpa using hChain w₁.length le_rfl
      have hOne : DyckWalk (subdivWordEdges Q edges) p p' w₁ :=
        DyckWalk.cons_none hEntry
          (by simpa using hChainFull.trans (DyckWalk.cons_none hExit (.nil p')))
      exact hOne.trans (ih (by rw [he_eq] at hQ; exact hQ.2) hq)

/-! ### Effective bounded-`gmc` `FinENFA` and DFA product for word-EFAs -/

/-- All sequences of edge indices `< L` of length `≤ c`. -/
def allIdxSeqs (L : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | c + 1 =>
    let prev := allIdxSeqs L c
    prev ++ (List.range L).flatMap fun i ↦ prev.map fun s ↦ i :: s

/-- Base-`(L + 1)` injective encoding of a sequence of indices `< L`. -/
def encIdxSeq (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (i + 1) + (L + 1) * encIdxSeq L rest

/-- State encoding `(q, seq)` for `q < Q` and `seq` of length `≤ c` over `< L`. -/
@[expose] def efaBState (Q L q : ℕ) (seq : List ℕ) : ℕ :=
  q + Q * encIdxSeq L seq

/-- Characterization of membership in `allIdxSeqs L c`. -/
theorem mem_allIdxSeqs_iff (L : ℕ) :
    ∀ c (s : List ℕ), s ∈ allIdxSeqs L c ↔ s.length ≤ c ∧ ∀ x ∈ s, x < L := by
  intro c
  induction c with
  | zero =>
    intro s; simp only [allIdxSeqs, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h ↦ by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ c ih =>
    intro s
    simp only [allIdxSeqs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro (⟨hl, hall⟩ | ⟨i, hi, rest, ⟨hl, hall⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hl, hall⟩
      · refine ⟨by simp [hl], fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hi
        · exact hall x hx'
    · rintro ⟨hl, hall⟩
      cases s with
      | nil => left; exact ⟨Nat.zero_le _, fun _ h ↦ by cases h⟩
      | cons i rest =>
        right
        exact ⟨i, hall i List.mem_cons_self, rest,
          ⟨by simp only [List.length_cons] at hl; omega,
            fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private lemma encIdxSeq_lt (L : ℕ) :
    ∀ (s : List ℕ), (∀ x ∈ s, x < L) → encIdxSeq L s < (L + 1) ^ (s.length + 1) := by
  intro s
  induction s with
  | nil => intro _; simp [encIdxSeq]
  | cons i rest ih =>
    intro hall
    have hi : i < L := hall i List.mem_cons_self
    have hrest := ih (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
    rw [encIdxSeq, List.length_cons, pow_succ']
    have hmul : (L + 1) * (encIdxSeq L rest + 1) ≤ (L + 1) * (L + 1) ^ (rest.length + 1) :=
      Nat.mul_le_mul_left (L + 1) hrest
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private lemma encIdxSeq_inj (L : ℕ) :
    ∀ {s₁ s₂ : List ℕ}, (∀ x ∈ s₁, x < L) → (∀ x ∈ s₂, x < L) →
      encIdxSeq L s₁ = encIdxSeq L s₂ → s₁ = s₂ := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ _ _ h
    cases s₂ with
    | nil => rfl
    | cons i rest => simp only [encIdxSeq] at h; omega
  | cons i₁ r₁ ih =>
    intro s₂ h₁ h₂ h
    cases s₂ with
    | nil => simp only [encIdxSeq] at h; omega
    | cons i₂ r₂ =>
      simp only [encIdxSeq] at h
      have hi₁ : i₁ < L := h₁ i₁ List.mem_cons_self
      have hi₂ : i₂ < L := h₂ i₂ List.mem_cons_self
      have hL : 0 < L + 1 := Nat.succ_pos L
      have hmod := congrArg (· % (L + 1)) h
      have hdiv := congrArg (· / (L + 1)) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      rw [Nat.add_mul_div_left _ _ hL, Nat.add_mul_div_left _ _ hL,
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add, zero_add] at hdiv
      have hi : i₁ = i₂ := by omega
      subst hi
      exact congrArg (i₁ :: ·) (ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) hdiv)

/-- Upper bound on `efaBState`. -/
theorem efaBState_lt {Q L c q : ℕ} {seq : List ℕ} (hq : q < Q)
    (hlen : seq.length ≤ c) (hall : ∀ x ∈ seq, x < L) :
    efaBState Q L q seq < Q * (L + 1) ^ (c + 1) := by
  simp only [efaBState]
  have henc := encIdxSeq_lt L seq hall
  have hpow : (L + 1) ^ (seq.length + 1) ≤ (L + 1) ^ (c + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.succ_le_succ hlen)
  have hle : encIdxSeq L seq + 1 ≤ (L + 1) ^ (c + 1) := by omega
  have hmul : Q * (encIdxSeq L seq + 1) ≤ Q * (L + 1) ^ (c + 1) := Nat.mul_le_mul_left Q hle
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Injectivity of `efaBState` on valid states and index sequences. -/
theorem efaBState_inj {Q L q₁ q₂ : ℕ} {s₁ s₂ : List ℕ}
    (hq₁ : q₁ < Q) (hq₂ : q₂ < Q) (hs₁ : ∀ x ∈ s₁, x < L) (hs₂ : ∀ x ∈ s₂, x < L)
    (h : efaBState Q L q₁ s₁ = efaBState Q L q₂ s₂) :
    q₁ = q₂ ∧ s₁ = s₂ := by
  simp only [efaBState] at h
  have hQ : 0 < Q := by omega
  have hmod := congrArg (· % Q) h
  have hdiv := congrArg (· / Q) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hmod
  rw [Nat.add_mul_div_left _ _ hQ, Nat.add_mul_div_left _ _ hQ,
    Nat.div_eq_of_lt hq₁, Nat.div_eq_of_lt hq₂, zero_add, zero_add] at hdiv
  exact ⟨hmod, encIdxSeq_inj L hs₁ hs₂ hdiv⟩

/-- Evaluate the reversed sequence of edge indices against `edges` under `dyckStackRun symm`,
checking whether the resulting stack is `some []`. -/
@[expose] def seqIsIdentity (symm : Bool) (edges : List (ℕ × ℕ × ℕ × List (ℕ × Bool)))
    (seq : List ℕ) : Bool :=
  let w := seq.reverse.flatMap fun idx ↦
    match edges[idx]? with
    | none => []
    | some e => e.2.2.2
  dyckStackRun symm (some []) w == some []

/-- Effective `FinENFA` recognizing `L(A, ≤ c)` for a raw word-EFA (`symm = true` for free group,
`symm = false` for polycyclic monoid). -/
@[expose] def wordEFABoundedENFA (symm : Bool) (A : RawWordEFA) (c : ℕ) : FinENFA :=
  let Q := A.1 + 1
  let edges := A.2.2.2.2
  let L := edges.length
  let seqs := allIdxSeqs L c
  { numStates := Q * (L + 1) ^ (c + 1)
    numAlpha := A.2.1
    starts := [efaBState Q L (A.2.2.1 % Q) []]
    accepts :=
      (A.2.2.2.1.filter (· < Q)).flatMap fun qf ↦
        (seqs.filter (seqIsIdentity symm edges)).map fun seq ↦
          efaBState Q L qf seq
    epsEdges := []
    charEdges :=
      (List.range L).flatMap fun idx ↦
        match edges[idx]? with
        | none => []
        | some e =>
          if decide (e.1 < Q) && decide (e.2.1 < A.2.1) && decide (e.2.2.1 < Q) then
            if dyckStackRun symm (some []) e.2.2.2 == some [] then
              seqs.map fun seq ↦
                (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 seq)
            else
              (seqs.filter fun seq ↦ decide (seq.length < c)).map fun seq ↦
                (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 (idx :: seq))
          else [] }

/-- State-count field of `wordEFABoundedENFA`. -/
theorem wordEFABoundedENFA_numStates (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    (wordEFABoundedENFA symm A c).numStates = (A.1 + 1) * (A.2.2.2.2.length + 1) ^ (c + 1) := rfl

/-- Alphabet-size field of `wordEFABoundedENFA`. -/
theorem wordEFABoundedENFA_numAlpha (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    (wordEFABoundedENFA symm A c).numAlpha = A.2.1 := rfl

/-- Initial states of `wordEFABoundedENFA`. -/
theorem wordEFABoundedENFA_starts (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    (wordEFABoundedENFA symm A c).starts =
      [efaBState (A.1 + 1) A.2.2.2.2.length (A.2.2.1 % (A.1 + 1)) []] := rfl

/-- Accepting states of `wordEFABoundedENFA`. -/
theorem wordEFABoundedENFA_accepts (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    (wordEFABoundedENFA symm A c).accepts =
      (A.2.2.2.1.filter (· < A.1 + 1)).flatMap fun qf ↦
        ((allIdxSeqs A.2.2.2.2.length c).filter (seqIsIdentity symm A.2.2.2.2)).map fun seq ↦
          efaBState (A.1 + 1) A.2.2.2.2.length qf seq := rfl

/-- Epsilon edges of `wordEFABoundedENFA` are empty. -/
theorem wordEFABoundedENFA_epsEdges (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    (wordEFABoundedENFA symm A c).epsEdges = [] := rfl

/-- Character edges of `wordEFABoundedENFA`. -/
theorem wordEFABoundedENFA_charEdges (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    (wordEFABoundedENFA symm A c).charEdges =
      let Q := A.1 + 1
      let edges := A.2.2.2.2
      let L := edges.length
      let seqs := allIdxSeqs L c
      (List.range L).flatMap fun idx ↦
        match edges[idx]? with
        | none => []
        | some e =>
          if decide (e.1 < Q) && decide (e.2.1 < A.2.1) && decide (e.2.2.1 < Q) then
            if dyckStackRun symm (some []) e.2.2.2 == some [] then
              seqs.map fun seq ↦
                (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 seq)
            else
              (seqs.filter fun seq ↦ decide (seq.length < c)).map fun seq ↦
                (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 (idx :: seq))
          else [] := rfl

/-- Product of a word-EFA `A` with a `FinDFA` `D`, projecting out input letters to obtain a
word-labeled digraph on `Q_A * Q_D` vertices accepting `L(A) ∩ L(D)`. -/
@[expose] def wordEFAProdDFADigraph (A : RawWordEFA) (D : FinDFA) :
    ℕ × ℕ × List ℕ × List (ℕ × ℕ × List (ℕ × Bool)) :=
  let QA := A.1 + 1
  let QD := D.numStates + 1
  let Q := QA * QD
  let st0 := (A.2.2.1 % QA) * QD + (D.start % QD)
  let acc := (A.2.2.2.1.filter (· < QA)).flatMap fun qf ↦
    (D.accepts.filter (· < QD)).map fun df ↦ qf * QD + df
  let edges := A.2.2.2.2.flatMap fun e ↦
    if decide (e.1 < QA) && decide (e.2.1 < A.2.1) && decide (e.2.2.1 < QA) then
      (List.range QD).map fun d ↦
        (e.1 * QD + d, e.2.2.1 * QD + D.lookupStep d e.2.1, e.2.2.2)
    else []
  (Q, st0, acc, edges)

/-- State-count component of `wordEFAProdDFADigraph`. -/
theorem wordEFAProdDFADigraph_fst (A : RawWordEFA) (D : FinDFA) :
    (wordEFAProdDFADigraph A D).1 = (A.1 + 1) * (D.numStates + 1) := rfl

/-- Initial-vertex component of `wordEFAProdDFADigraph`. -/
theorem wordEFAProdDFADigraph_start (A : RawWordEFA) (D : FinDFA) :
    (wordEFAProdDFADigraph A D).2.1 =
      (A.2.2.1 % (A.1 + 1)) * (D.numStates + 1) + (D.start % (D.numStates + 1)) := rfl

/-- Accepting-vertex component of `wordEFAProdDFADigraph`. -/
theorem wordEFAProdDFADigraph_acc (A : RawWordEFA) (D : FinDFA) :
    (wordEFAProdDFADigraph A D).2.2.1 =
      (A.2.2.2.1.filter (· < A.1 + 1)).flatMap fun qf ↦
        (D.accepts.filter (· < D.numStates + 1)).map fun df ↦ qf * (D.numStates + 1) + df := rfl

/-- Edge-list component of `wordEFAProdDFADigraph`. -/
theorem wordEFAProdDFADigraph_edges (A : RawWordEFA) (D : FinDFA) :
    (wordEFAProdDFADigraph A D).2.2.2 =
      A.2.2.2.2.flatMap fun e ↦
        if decide (e.1 < A.1 + 1) && decide (e.2.1 < A.2.1) && decide (e.2.2.1 < A.1 + 1) then
          (List.range (D.numStates + 1)).map fun d ↦
            (e.1 * (D.numStates + 1) + d,
              e.2.2.1 * (D.numStates + 1) + D.lookupStep d e.2.1, e.2.2.2)
        else [] := rfl

/-- Complete primitive-recursive decision procedure for `∀ n, gmc(n) ≤ c` on a raw word-EFA. -/
@[expose] def decWordEFAGmcLe (symm : Bool) (A : RawWordEFA) (c : ℕ) : Bool :=
  let E := wordEFABoundedENFA symm A c
  let D := finDFACompl (finENFAToDFA E)
  let prod := wordEFAProdDFADigraph A D
  let Q := prod.1
  let st0 := prod.2.1
  let acc := prod.2.2.1
  let edges := prod.2.2.2
  let sub := subdivWordEdges Q edges
  let N := Q + edges.length * maxEdgeWordLen edges
  !(finCFGNonempty (dyckGraphCFG symm N st0 acc sub))

/-- Expansion equation for `decWordEFAGmcLe`. -/
theorem decWordEFAGmcLe_eq (symm : Bool) (A : RawWordEFA) (c : ℕ) :
    decWordEFAGmcLe symm A c =
      let E := wordEFABoundedENFA symm A c
      let D := finDFACompl (finENFAToDFA E)
      let prod := wordEFAProdDFADigraph A D
      let Q := prod.1
      let st0 := prod.2.1
      let acc := prod.2.2.1
      let edges := prod.2.2.2
      let sub := subdivWordEdges Q edges
      let N := Q + edges.length * maxEdgeWordLen edges
      !(finCFGNonempty (dyckGraphCFG symm N st0 acc sub)) := rfl

/-! ### Primitive recursiveness proofs -/

private lemma primrec_orConst (symm : Bool) : Primrec (fun b : Bool ↦ symm || b) := by
  cases symm
  · exact Primrec.id.of_eq fun b ↦ by simp
  · exact (Primrec.const true).of_eq fun b ↦ by simp

private lemma primrec_notBool : Primrec (fun b : Bool ↦ !b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const false) (Primrec.const true)).of_eq fun b ↦ by cases b <;> rfl

private lemma primrec_dyckPairNT :
    Primrec (fun t : (ℕ × ℕ) × ℕ ↦ dyckPairNT t.1.1 t.1.2 t.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)))
    Primrec.snd

private lemma primrec_dyckStackStep (symm : Bool) :
    Primrec (fun p : Option (List (ℕ × Bool)) × (ℕ × Bool) ↦ dyckStackStep symm p.1 p.2) := by
  have hhd : Primrec (List.head? : List (ℕ × Bool) → Option (ℕ × Bool)) :=
    (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl
  have htl : Primrec (List.tail : List (ℕ × Bool) → List (ℕ × Bool)) :=
    (Primrec.list_drop.comp (Primrec.const 1) Primrec.id).of_eq fun l ↦ by cases l <;> rfl
  have hpush : PrimrecPred (fun p : (ℕ × Bool) × List (ℕ × Bool) ↦ (symm || p.1.2) = true) :=
    Primrec.eq.comp ((primrec_orConst symm).comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const true)
  have hcons_st : Primrec₂ (fun (q : (ℕ × Bool) × List (ℕ × Bool)) (jb : ℕ × Bool) ↦
      if decide (q.1.1 = jb.1) && decide (q.1.2 = !jb.2) && (symm || jb.2) then
        some q.2.tail
      else if symm || q.1.2 then
        some (q.1 :: q.2)
      else none) := by
    let U := ((ℕ × Bool) × List (ℕ × Bool)) × (ℕ × Bool)
    have hnotb : Primrec (fun u : U ↦ !u.2.2) :=
      primrec_notBool.comp (Primrec.snd.comp Primrec.snd)
    have hsym_b : PrimrecPred (fun u : U ↦ (symm || u.2.2) = true) :=
      Primrec.eq.comp ((primrec_orConst symm).comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const true)
    have hcan : PrimrecPred (fun u : U ↦
        (u.1.1.1 = u.2.1 ∧ u.1.1.2 = !u.2.2) ∧ (symm || u.2.2) = true) :=
      ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) hnotb)).and hsym_b
    have hp2 : PrimrecPred (fun u : U ↦ (symm || u.1.1.2) = true) := hpush.comp Primrec.fst
    refine (Primrec.ite hcan
      (Primrec.option_some.comp (htl.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.ite hp2
        (Primrec.option_some.comp (Primrec.list_cons.comp
          (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
        (Primrec.const none))).to₂.of_eq fun q jb ↦ ?_
    by_cases h1 : (q.1.1 = jb.1 ∧ q.1.2 = !jb.2) ∧ (symm || jb.2) = true
    · simp [h1]
    · have hb : (decide (q.1.1 = jb.1) && decide (q.1.2 = !jb.2) && (symm || jb.2)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h1 h
      rw [ite_eq_right (fun h ↦ absurd h h1), hb, ite_eq_right (fun h ↦ Bool.false_ne_true h)]
  have hsome_case : Primrec₂ (fun (x : ℕ × Bool) (st : List (ℕ × Bool)) ↦
      dyckStackStep symm (some st) x) := by
    have hnil_branch : Primrec (fun p : (ℕ × Bool) × List (ℕ × Bool) ↦
        if symm || p.1.2 then some [p.1] else none) :=
      (Primrec.ite hpush
        (Primrec.option_some.comp (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))
        (Primrec.const none)).of_eq fun p ↦ by cases symm || p.1.2 <;> rfl
    have hoc := Primrec.option_casesOn (hhd.comp Primrec.snd) hnil_branch hcons_st
    refine hoc.to₂.of_eq fun x st ↦ ?_
    cases st <;> rfl
  exact (Primrec.option_casesOn Primrec.fst (Primrec.const none)
    (hsome_case.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p ↦ by
    rcases p with ⟨st, x⟩; cases st <;> rfl

private lemma primrec_dyckStackRun (symm : Bool) :
    Primrec (fun p : Option (List (ℕ × Bool)) × List (ℕ × Bool) ↦ dyckStackRun symm p.1 p.2) :=
  (Primrec.list_foldl Primrec.snd Primrec.fst
    ((primrec_dyckStackStep symm).comp Primrec.snd).to₂).of_eq fun _ ↦ rfl

private lemma primrec_dyckMatchPair :
    Primrec (fun p : ((ℕ × ℕ × ℕ) × (ℕ × Bool)) × (ℕ × ℕ × Option (ℕ × Bool)) ↦
      match p.2.2.2 with
      | none => ([] : List (ℕ × List (Bool × ℕ)))
      | some x₂ =>
        if decide (p.2.1 < p.1.1.1) && decide (p.2.2.1 < p.1.1.1) &&
            decide (x₂.1 = p.1.2.1) && decide (x₂.2 = !p.1.2.2) then
          [(dyckPairNT p.1.1.1 p.1.1.2.1 p.2.2.1,
            [(true, dyckPairNT p.1.1.1 p.1.1.2.2 p.2.1)])]
        else []) := by
  let P := ((ℕ × ℕ × ℕ) × (ℕ × Bool)) × (ℕ × ℕ × Option (ℕ × Bool))
  let W := P × (ℕ × Bool)
  have hN : Primrec (fun w : W ↦ w.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have he1a : Primrec (fun w : W ↦ w.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have he1b : Primrec (fun w : W ↦ w.1.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hx1a : Primrec (fun w : W ↦ w.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hx1b : Primrec (fun w : W ↦ !w.1.1.2.2) :=
    primrec_notBool.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have he2a : Primrec (fun w : W ↦ w.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have he2b : Primrec (fun w : W ↦ w.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hc : PrimrecPred (fun w : W ↦
      ((w.1.2.1 < w.1.1.1.1 ∧ w.1.2.2.1 < w.1.1.1.1) ∧ w.2.1 = w.1.1.2.1) ∧
      w.2.2 = !w.1.1.2.2) :=
    (((Primrec.nat_lt.comp he2a hN).and (Primrec.nat_lt.comp he2b hN)).and
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) hx1a)).and
    (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) hx1b)
  have hsing : Primrec (fun w : W ↦
      [(dyckPairNT w.1.1.1.1 w.1.1.1.2.1 w.1.2.2.1,
        [(true, dyckPairNT w.1.1.1.1 w.1.1.1.2.2 w.1.2.1)])]) :=
    Primrec.list_cons.comp
      ((primrec_dyckPairNT.comp ((hN.pair he1a).pair he2b)).pair
        (Primrec.list_cons.comp
          ((Primrec.const true).pair (primrec_dyckPairNT.comp ((hN.pair he1b).pair he2a)))
          (Primrec.const [])))
      (Primrec.const [])
  have hoc := Primrec.option_casesOn (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))
    (Primrec.ite hc hsing (Primrec.const [])).to₂
  refine hoc.of_eq fun p ↦ ?_
  cases h : p.2.2.2 with
  | none => rfl
  | some x₂ =>
    dsimp only []
    by_cases h1 : ((p.2.1 < p.1.1.1 ∧ p.2.2.1 < p.1.1.1) ∧ x₂.1 = p.1.2.1) ∧ x₂.2 = !p.1.2.2
    · simp [h1]
    · have hb : (decide (p.2.1 < p.1.1.1) && decide (p.2.2.1 < p.1.1.1) &&
          decide (x₂.1 = p.1.2.1) && decide (x₂.2 = !p.1.2.2)) = false := by
        rw [Bool.eq_false_iff]; intro h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h1 h2
      simp only [h1, hb, Bool.false_eq_true, ↓reduceIte]

private lemma primrec_dyckMatchRules (symm : Bool) :
    Primrec (fun p : ℕ × List (ℕ × ℕ × Option (ℕ × Bool)) ↦
      p.2.flatMap fun e₁ ↦
        match e₁.2.2 with
        | none => ([] : List (ℕ × List (Bool × ℕ)))
        | some x₁ =>
          if decide (e₁.1 < p.1) && decide (e₁.2.1 < p.1) && (symm || x₁.2) then
            p.2.flatMap fun e₂ ↦
              match e₂.2.2 with
              | none => []
              | some x₂ =>
                if decide (e₂.1 < p.1) && decide (e₂.2.1 < p.1) &&
                    decide (x₂.1 = x₁.1) && decide (x₂.2 = !x₁.2) then
                  [(dyckPairNT p.1 e₁.1 e₂.2.1, [(true, dyckPairNT p.1 e₁.2.1 e₂.1)])]
                else []
          else []) := by
  let P := ℕ × List (ℕ × ℕ × Option (ℕ × Bool))
  let U := (P × (ℕ × ℕ × Option (ℕ × Bool))) × (ℕ × Bool)
  have hN : Primrec (fun u : U ↦ u.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have he1a : Primrec (fun u : U ↦ u.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have he1b : Primrec (fun u : U ↦ u.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hc1 : PrimrecPred (fun u : U ↦
      (u.1.2.1 < u.1.1.1 ∧ u.1.2.2.1 < u.1.1.1) ∧ (symm || u.2.2) = true) :=
    ((Primrec.nat_lt.comp he1a hN).and (Primrec.nat_lt.comp he1b hN)).and
    (Primrec.eq.comp ((primrec_orConst symm).comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const true))
  have hctx : Primrec (fun u : U ↦ ((u.1.1.1, u.1.2.1, u.1.2.2.1), u.2)) :=
    (hN.pair (he1a.pair he1b)).pair Primrec.snd
  have hfm2 : Primrec (fun u : U ↦
      u.1.1.2.flatMap fun e₂ ↦
        match e₂.2.2 with
        | none => ([] : List (ℕ × List (Bool × ℕ)))
        | some x₂ =>
          if decide (e₂.1 < u.1.1.1) && decide (e₂.2.1 < u.1.1.1) &&
              decide (x₂.1 = u.2.1) && decide (x₂.2 = !u.2.2) then
            [(dyckPairNT u.1.1.1 u.1.2.1 e₂.2.1, [(true, dyckPairNT u.1.1.1 u.1.2.2.1 e₂.1)])]
          else []) :=
    Primrec.list_flatMap (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (primrec_dyckMatchPair.comp ((hctx.comp Primrec.fst).pair Primrec.snd)).to₂
  have houter := Primrec.option_casesOn (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))
    (Primrec.ite hc1 hfm2 (Primrec.const [])).to₂
  refine Primrec.list_flatMap Primrec.snd (houter.to₂.of_eq fun p e₁ ↦ ?_)
  cases h : e₁.2.2 with
  | none => rfl
  | some x₁ =>
    dsimp only []
    by_cases h1 : (e₁.1 < p.1 ∧ e₁.2.1 < p.1) ∧ (symm || x₁.2) = true
    · have hb : (decide (e₁.1 < p.1) && decide (e₁.2.1 < p.1) && (symm || x₁.2)) = true := by
        simp [h1]
      rw [hb]; split_ifs <;> first | rfl | contradiction
    · have hb : (decide (e₁.1 < p.1) && decide (e₁.2.1 < p.1) && (symm || x₁.2)) = false := by
        rw [Bool.eq_false_iff]; intro h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h1 h2
      rw [hb]; split_ifs <;> first | rfl | contradiction

private lemma primrec_dyckTransRules :
    Primrec (fun N : ℕ ↦
      (List.range N).flatMap fun a ↦
        (List.range N).flatMap fun b ↦
          (List.range N).map fun r ↦
            (dyckPairNT N a b, [(true, dyckPairNT N a r), (true, dyckPairNT N r b)])) := by
  have hinner : Primrec₂ (fun (u : (ℕ × ℕ) × ℕ) (r : ℕ) ↦
      (dyckPairNT u.1.1 u.1.2 u.2,
        [(true, dyckPairNT u.1.1 u.1.2 r), (true, dyckPairNT u.1.1 r u.2)])) := by
    let Q := ((ℕ × ℕ) × ℕ) × ℕ
    have hN : Primrec (fun q : Q ↦ q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have ha : Primrec (fun q : Q ↦ q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hb : Primrec (fun q : Q ↦ q.1.2) := Primrec.snd.comp Primrec.fst
    have hr : Primrec (fun q : Q ↦ q.2) := Primrec.snd
    exact ((primrec_dyckPairNT.comp ((hN.pair ha).pair hb)).pair
      (Primrec.list_cons.comp
        ((Primrec.const true).pair (primrec_dyckPairNT.comp ((hN.pair ha).pair hr)))
        (Primrec.list_cons.comp
          ((Primrec.const true).pair (primrec_dyckPairNT.comp ((hN.pair hr).pair hb)))
          (Primrec.const [])))).to₂
  have hmid : Primrec₂ (fun (u : ℕ × ℕ) (b : ℕ) ↦
      (List.range u.1).map fun r ↦
        (dyckPairNT u.1 u.2 b, [(true, dyckPairNT u.1 u.2 r), (true, dyckPairNT u.1 r b)])) :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hinner).to₂
  have hout : Primrec₂ (fun (N : ℕ) (a : ℕ) ↦
      (List.range N).flatMap fun b ↦
        (List.range N).map fun r ↦
          (dyckPairNT N a b, [(true, dyckPairNT N a r), (true, dyckPairNT N r b)])) :=
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hmid).to₂
  exact Primrec.list_flatMap Primrec.list_range hout

private lemma primrec_dyckGraphCFG (symm : Bool) :
    Primrec (fun p : ((ℕ × ℕ) × List ℕ) × List (ℕ × ℕ × Option (ℕ × Bool)) ↦
      dyckGraphCFG symm p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((ℕ × ℕ) × List ℕ) × List (ℕ × ℕ × Option (ℕ × Bool))
  have hN : Primrec (fun p : P ↦ p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hst : Primrec (fun p : P ↦ p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hacc : Primrec (fun p : P ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hedges : Primrec (fun p : P ↦ p.2) := Primrec.snd
  have hstartRules : Primrec (fun p : P ↦
      (p.1.2.filter (· < p.1.1.1)).map fun qf ↦
        (0, [(true, dyckPairNT p.1.1.1 (p.1.1.2 % p.1.1.1) qf)])) := by
    have hfilt := (PrimrecRel.listFilter (Primrec.nat_lt : PrimrecRel (· < ·))).comp hacc hN
    exact (Primrec.list_map hfilt
      ((Primrec.const 0).pair
        (Primrec.list_cons.comp
          ((Primrec.const true).pair
            (primrec_dyckPairNT.comp (((hN.comp Primrec.fst).pair
              (Primrec.nat_mod.comp (hst.comp Primrec.fst) (hN.comp Primrec.fst))).pair
              Primrec.snd)))
          (Primrec.const []))).to₂).of_eq fun _ ↦ rfl
  have hreflRules : Primrec (fun p : P ↦
      (List.range p.1.1.1).map fun q ↦ (dyckPairNT p.1.1.1 q q, ([] : List (Bool × ℕ)))) :=
    Primrec.list_map (Primrec.list_range.comp hN)
      ((primrec_dyckPairNT.comp (((hN.comp Primrec.fst).pair Primrec.snd).pair Primrec.snd)).pair
        (Primrec.const [])).to₂
  have hepsRules : Primrec (fun p : P ↦
      p.2.flatMap fun e ↦
        if decide (e.1 < p.1.1.1) && decide (e.2.1 < p.1.1.1) && e.2.2.isNone then
          (List.range p.1.1.1).map fun q ↦
            (dyckPairNT p.1.1.1 e.1 q, [(true, dyckPairNT p.1.1.1 e.2.1 q)])
        else []) := by
    let U := P × (ℕ × ℕ × Option (ℕ × Bool))
    have hc : PrimrecPred (fun u : U ↦
        (u.2.1 < u.1.1.1.1 ∧ u.2.2.1 < u.1.1.1.1) ∧ u.2.2.2 = none) :=
      ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hN.comp Primrec.fst)).and
        (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (hN.comp Primrec.fst))).and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none))
    have hbody : Primrec (fun u : U ↦
        (List.range u.1.1.1.1).map fun q ↦
          (dyckPairNT u.1.1.1.1 u.2.1 q, [(true, dyckPairNT u.1.1.1.1 u.2.2.1 q)])) :=
      Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
        ((primrec_dyckPairNT.comp (((hN.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)).pair
          (Primrec.list_cons.comp
            ((Primrec.const true).pair
              (primrec_dyckPairNT.comp (((hN.comp (Primrec.fst.comp Primrec.fst)).pair
                (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
                Primrec.snd)))
            (Primrec.const []))).to₂
    refine Primrec.list_flatMap hedges
      ((Primrec.ite hc hbody (Primrec.const [])).to₂.of_eq fun p e ↦ ?_)
    by_cases h1 : (e.1 < p.1.1.1 ∧ e.2.1 < p.1.1.1) ∧ e.2.2 = none
    · simp [h1]
    · have hb : (decide (e.1 < p.1.1.1) && decide (e.2.1 < p.1.1.1) && e.2.2.isNone) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h; exact h1 h
      simp [h1, hb]
  have hmatchRules := (primrec_dyckMatchRules symm).comp (hN.pair hedges)
  have htransRules := primrec_dyckTransRules.comp hN
  have hallRules := Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hstartRules hreflRules) hepsRules)
      hmatchRules)
    htransRules
  have hraw : Primrec (fun p : P ↦
      (p.1.1.1 * p.1.1.1, 0, 0,
        (dyckGraphCFG symm p.1.1.1 p.1.1.2 p.1.2 p.2).rules)) :=
    ((Primrec.nat_mul.comp hN hN).pair
      ((Primrec.const 0).pair ((Primrec.const 0).pair hallRules))).of_eq fun _ ↦ rfl
  exact ((Primrec.of_equiv_symm (e := FinCFG.equivTuple)).comp hraw).of_eq fun _ ↦ rfl

private lemma primrec_maxEdgeWordLen : Primrec maxEdgeWordLen := by
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ × List (ℕ × Bool)))
      (q : ℕ × (ℕ × ℕ × List (ℕ × Bool))) ↦ max q.1 q.2.2.2.length) :=
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  have hfold : Primrec (fun l : List (ℕ × ℕ × List (ℕ × Bool)) ↦
      l.foldl (fun acc e ↦ max acc e.2.2.length) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0) hstep
  exact (Primrec.nat_add.comp (Primrec.const 1) hfold).of_eq fun _ ↦ rfl

private lemma primrec_subdivWordEdges :
    Primrec (fun p : ℕ × List (ℕ × ℕ × List (ℕ × Bool)) ↦ subdivWordEdges p.1 p.2) := by
  let P := ℕ × List (ℕ × ℕ × List (ℕ × Bool))
  have hM : Primrec (fun p : P ↦ maxEdgeWordLen p.2) := primrec_maxEdgeWordLen.comp Primrec.snd
  have hsteps : Primrec (fun u : ((P × ℕ) × (ℕ × ℕ × List (ℕ × Bool))) ↦
      let base := u.1.1.1 + u.1.2 * maxEdgeWordLen u.1.1.2
      (List.range u.2.2.2.length).flatMap fun j ↦
        match u.2.2.2[j]? with
        | none => []
        | some x => [(base + j, base + j + 1, some x)]) := by
    let U := (P × ℕ) × (ℕ × ℕ × List (ℕ × Bool))
    have hbase : Primrec (fun u : U ↦ u.1.1.1 + u.1.2 * maxEdgeWordLen u.1.1.2) :=
      Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (hM.comp (Primrec.fst.comp Primrec.fst)))
    have hget : Primrec (fun v : U × ℕ ↦ v.1.2.2.2[v.2]?) :=
      Primrec.list_getElem?.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
    have hsome : Primrec₂ (fun (v : U × ℕ) (x : ℕ × Bool) ↦
        [(v.1.1.1.1 + v.1.1.2 * maxEdgeWordLen v.1.1.1.2 + v.2,
          v.1.1.1.1 + v.1.1.2 * maxEdgeWordLen v.1.1.1.2 + v.2 + 1, some x)]) :=
      let hbj := Primrec.nat_add.comp (hbase.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp
        (hbj.pair ((Primrec.succ.comp hbj).pair (Primrec.option_some.comp Primrec.snd)))
        (Primrec.const [])).to₂
    exact Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      ((Primrec.option_casesOn hget (Primrec.const []) hsome).to₂.of_eq fun u j ↦ by
        cases u.2.2.2[j]? <;> rfl)
  have hbody : Primrec₂ (fun (p : P) (idx : ℕ) ↦
      match p.2[idx]? with
      | none => []
      | some e =>
        if decide (e.1 < p.1) && decide (e.2.1 < p.1) then
          let base := p.1 + idx * maxEdgeWordLen p.2
          [(e.1, base, none)] ++
            ((List.range e.2.2.length).flatMap fun j ↦
              match e.2.2[j]? with
              | none => []
              | some x => [(base + j, base + j + 1, some x)]) ++
            [(base + e.2.2.length, e.2.1, none)]
        else []) := by
    let U := (P × ℕ) × (ℕ × ℕ × List (ℕ × Bool))
    have hbase : Primrec (fun u : U ↦ u.1.1.1 + u.1.2 * maxEdgeWordLen u.1.1.2) :=
      Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (hM.comp (Primrec.fst.comp Primrec.fst)))
    have hcond : PrimrecPred (fun u : U ↦ u.2.1 < u.1.1.1 ∧ u.2.2.1 < u.1.1.1) :=
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).and
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hpre : Primrec (fun u : U ↦
        [(u.2.1, u.1.1.1 + u.1.2 * maxEdgeWordLen u.1.1.2, (none : Option (ℕ × Bool)))]) :=
      Primrec.list_cons.comp
        ((Primrec.fst.comp Primrec.snd).pair (hbase.pair (Primrec.const none)))
        (Primrec.const [])
    have hsuf : Primrec (fun u : U ↦
        [(u.1.1.1 + u.1.2 * maxEdgeWordLen u.1.1.2 + u.2.2.2.length, u.2.2.1,
          (none : Option (ℕ × Bool)))]) :=
      Primrec.list_cons.comp
        ((Primrec.nat_add.comp hbase
            (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const none)))
        (Primrec.const [])
    have hfull := Primrec.list_append.comp (Primrec.list_append.comp hpre hsteps) hsuf
    refine (Primrec.option_casesOn
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const [])
      (Primrec.ite hcond hfull (Primrec.const [])).to₂).to₂.of_eq fun p idx ↦ ?_
    cases h : p.2[idx]? with
    | none => rfl
    | some e =>
      dsimp only []
      by_cases h1 : e.1 < p.1 ∧ e.2.1 < p.1
      · simp [h1]
      · have hb : (decide (e.1 < p.1) && decide (e.2.1 < p.1)) = false := by
          rw [Bool.eq_false_iff]; intro hb'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'; exact h1 hb'
        simp [h1, hb]
  exact (Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) hbody).of_eq fun _ ↦ rfl

/-- `allIdxSeqs` is primitive recursive. -/
theorem primrec_allIdxSeqs : Primrec (fun p : ℕ × ℕ ↦ allIdxSeqs p.1 p.2) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (ih : ℕ × List (List ℕ)) ↦
      ih.2 ++ (List.range p.1).flatMap fun i ↦ ih.2.map fun s ↦ i :: s) := by
    have hmap : Primrec₂ (fun (u : (ℕ × ℕ) × (ℕ × List (List ℕ))) (i : ℕ) ↦
        u.2.2.map fun s ↦ i :: s) :=
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    exact (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hmap)).to₂
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const ([[]] : List (List ℕ))) hstep
  refine hrec.of_eq fun p ↦ ?_
  induction p.2 with
  | zero => rfl
  | succ c ih => simp only [allIdxSeqs, ← ih]

/-- `encIdxSeq` is primitive recursive. -/
theorem primrec_encIdxSeq : Primrec (fun p : ℕ × List ℕ ↦ encIdxSeq p.1 p.2) := by
  have hstep : Primrec₂ (fun (p : ℕ × List ℕ) (q : ℕ × ℕ) ↦ (q.1 + 1) + (p.1 + 1) * q.2) :=
    (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂
  have hfold := Primrec.list_foldr Primrec.snd (Primrec.const 0) hstep
  refine hfold.of_eq fun p ↦ ?_
  rcases p with ⟨L, s⟩
  induction s with
  | nil => rfl
  | cons i rest ih => simpa [encIdxSeq] using congrArg (fun x ↦ i + 1 + (L + 1) * x) ih

private lemma primrec_efaBState :
    Primrec (fun t : ((ℕ × ℕ) × ℕ) × List ℕ ↦ efaBState t.1.1.1 t.1.1.2 t.1.2 t.2) :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_encIdxSeq.comp
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)))

private lemma primrec_mapSeqSame :
    Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × List (List ℕ) ↦
      p.2.map fun seq ↦ (efaBState p.1.1.1 p.1.1.2 p.1.2.1 seq, p.1.2.2.1,
        efaBState p.1.1.1 p.1.1.2 p.1.2.2.2 seq)) := by
  let V := (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × List (List ℕ)) × List ℕ
  have hQL : Primrec (fun v : V ↦ v.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have he1 : Primrec (fun v : V ↦ v.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hea : Primrec (fun v : V ↦ v.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have he2 : Primrec (fun v : V ↦ v.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.list_map Primrec.snd
    ((primrec_efaBState.comp ((hQL.pair he1).pair Primrec.snd)).pair
      (hea.pair (primrec_efaBState.comp ((hQL.pair he2).pair Primrec.snd)))).to₂

private lemma primrec_mapSeqCons :
    Primrec (fun p : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) × List (List ℕ) ↦
      p.2.map fun seq ↦ (efaBState p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 seq, p.1.1.2.2.1,
        efaBState p.1.1.1.1 p.1.1.1.2 p.1.1.2.2.2 (p.1.2 :: seq))) := by
  let V := ((((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) × List (List ℕ)) × List ℕ
  have hQL : Primrec (fun v : V ↦ v.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have he1 : Primrec (fun v : V ↦ v.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hea : Primrec (fun v : V ↦ v.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have he2 : Primrec (fun v : V ↦ v.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hidx : Primrec (fun v : V ↦ v.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.list_map Primrec.snd
    ((primrec_efaBState.comp ((hQL.pair he1).pair Primrec.snd)).pair
      (hea.pair (primrec_efaBState.comp
        ((hQL.pair he2).pair (Primrec.list_cons.comp hidx Primrec.snd))))).to₂

private lemma primrec_wordEFACharEdgeBody (symm : Bool) :
    Primrec (fun u : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ × List (ℕ × Bool)) ↦
      let Q := u.1.1.1.1
      let A := u.1.1.1.2
      let L := u.1.1.2.1
      let c := u.1.1.2.2
      let idx := u.1.2
      let e := u.2
      if decide (e.1 < Q) && decide (e.2.1 < A) && decide (e.2.2.1 < Q) then
        if dyckStackRun symm (some []) e.2.2.2 == some [] then
          (allIdxSeqs L c).map fun seq ↦ (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 seq)
        else
          ((allIdxSeqs L c).filter fun seq ↦ decide (seq.length < c)).map fun seq ↦
            (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 (idx :: seq))
      else []) := by
  let U := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ × List (ℕ × Bool))
  have hQ : Primrec (fun u : U ↦ u.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hA : Primrec (fun u : U ↦ u.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hL : Primrec (fun u : U ↦ u.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hc : Primrec (fun u : U ↦ u.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hidx : Primrec (fun u : U ↦ u.1.2) := Primrec.snd.comp Primrec.fst
  have he1 : Primrec (fun u : U ↦ u.2.1) := Primrec.fst.comp Primrec.snd
  have hea : Primrec (fun u : U ↦ u.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have he2 : Primrec (fun u : U ↦ u.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hew : Primrec (fun u : U ↦ u.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hseqs : Primrec (fun u : U ↦ allIdxSeqs u.1.1.2.1 u.1.1.2.2) :=
    primrec_allIdxSeqs.comp (hL.pair hc)
  have hcond : PrimrecPred (fun u : U ↦
      (u.2.1 < u.1.1.1.1 ∧ u.2.2.1 < u.1.1.1.2) ∧ u.2.2.2.1 < u.1.1.1.1) :=
    ((Primrec.nat_lt.comp he1 hQ).and (Primrec.nat_lt.comp hea hA)).and
      (Primrec.nat_lt.comp he2 hQ)
  have his1 : PrimrecPred (fun u : U ↦ dyckStackRun symm (some []) u.2.2.2.2 = some []) :=
    Primrec.eq.comp ((primrec_dyckStackRun symm).comp ((Primrec.const (some [])).pair hew))
      (Primrec.const (some []))
  have hmeta : Primrec (fun u : U ↦ ((u.1.1.1.1, u.1.1.2.1), (u.2.1, u.2.2.1, u.2.2.2.1))) :=
    (hQ.pair hL).pair (he1.pair (hea.pair he2))
  have hbr1 : Primrec (fun u : U ↦
      (allIdxSeqs u.1.1.2.1 u.1.1.2.2).map fun seq ↦
        (efaBState u.1.1.1.1 u.1.1.2.1 u.2.1 seq, u.2.2.1,
          efaBState u.1.1.1.1 u.1.1.2.1 u.2.2.2.1 seq)) :=
    primrec_mapSeqSame.comp (hmeta.pair hseqs)
  have hlenRel : PrimrecRel (fun (seq : List ℕ) (c : ℕ) ↦ seq.length < c) :=
    PrimrecRel.comp Primrec.nat_lt (Primrec.list_length.comp Primrec.fst) Primrec.snd
  have hseqFilt : Primrec (fun u : U ↦
      (allIdxSeqs u.1.1.2.1 u.1.1.2.2).filter fun seq ↦ decide (seq.length < u.1.1.2.2)) :=
    ((PrimrecRel.listFilter hlenRel).comp hseqs hc).of_eq fun _ ↦ rfl
  have hbr2 : Primrec (fun u : U ↦
      ((allIdxSeqs u.1.1.2.1 u.1.1.2.2).filter fun seq ↦ decide (seq.length < u.1.1.2.2)).map
        fun seq ↦
          (efaBState u.1.1.1.1 u.1.1.2.1 u.2.1 seq, u.2.2.1,
            efaBState u.1.1.1.1 u.1.1.2.1 u.2.2.2.1 (u.1.2 :: seq))) :=
    primrec_mapSeqCons.comp ((hmeta.pair hidx).pair hseqFilt)
  refine (Primrec.ite hcond (Primrec.ite his1 hbr1 hbr2) (Primrec.const [])).of_eq fun u ↦ ?_
  dsimp only []
  by_cases h1 : (u.2.1 < u.1.1.1.1 ∧ u.2.2.1 < u.1.1.1.2) ∧ u.2.2.2.1 < u.1.1.1.1
  · have hb1 : (decide (u.2.1 < u.1.1.1.1) && decide (u.2.2.1 < u.1.1.1.2) &&
        decide (u.2.2.2.1 < u.1.1.1.1)) = true := by simp [h1]
    rw [hb1, ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    by_cases h2 : dyckStackRun symm (some []) u.2.2.2.2 = some []
    · rw [beq_iff_eq.mpr h2, ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · have hb2 : (dyckStackRun symm (some []) u.2.2.2.2 == some []) = false :=
        Bool.eq_false_iff.mpr fun h ↦ h2 (beq_iff_eq.mp h)
      rw [hb2, ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
  · have hb1 : (decide (u.2.1 < u.1.1.1.1) && decide (u.2.2.1 < u.1.1.1.2) &&
        decide (u.2.2.2.1 < u.1.1.1.1)) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h1 h
    rw [hb1, ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]

private lemma primrec_wordEFAAccepts :
    Primrec (fun p : (ℕ × ℕ) × (List ℕ × List (List ℕ)) ↦
      p.2.1.flatMap fun qf ↦ p.2.2.map fun seq ↦ efaBState p.1.1 p.1.2 qf seq) :=
  Primrec.list_flatMap (Primrec.fst.comp Primrec.snd)
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (primrec_efaBState.comp
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂).to₂

private lemma primrec_wordEFACharEdges (symm : Bool) :
    Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ × ℕ × List (ℕ × Bool)) ↦
      (List.range p.1.2.1).flatMap fun idx ↦
        match p.2[idx]? with
        | none => []
        | some e =>
          if decide (e.1 < p.1.1.1) && decide (e.2.1 < p.1.1.2) &&
              decide (e.2.2.1 < p.1.1.1) then
            if dyckStackRun symm (some []) e.2.2.2 == some [] then
              (allIdxSeqs p.1.2.1 p.1.2.2).map fun seq ↦
                (efaBState p.1.1.1 p.1.2.1 e.1 seq, e.2.1, efaBState p.1.1.1 p.1.2.1 e.2.2.1 seq)
            else
              ((allIdxSeqs p.1.2.1 p.1.2.2).filter fun seq ↦ decide (seq.length < p.1.2.2)).map
                fun seq ↦
                  (efaBState p.1.1.1 p.1.2.1 e.1 seq, e.2.1,
                    efaBState p.1.1.1 p.1.2.1 e.2.2.1 (idx :: seq))
          else []) := by
  have hbody := Primrec.option_casesOn
    (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const ([] : List (ℕ × ℕ × ℕ)))
    ((primrec_wordEFACharEdgeBody symm).comp
      ((((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)).to₂
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (hbody.to₂.of_eq fun p idx ↦ by cases p.2[idx]? <;> rfl)

private lemma primrec_seqIdRel (symm : Bool) :
    PrimrecRel (fun (seq : List ℕ) (es : List (ℕ × ℕ × ℕ × List (ℕ × Bool))) ↦
      seqIsIdentity symm es seq = true) := by
  have hseqWord : Primrec (fun u : List (ℕ × ℕ × ℕ × List (ℕ × Bool)) × List ℕ ↦
      u.2.reverse.flatMap fun idx ↦
        match u.1[idx]? with
        | none => []
        | some e => e.2.2.2) := by
    have hget : Primrec (fun v : (List (ℕ × ℕ × ℕ × List (ℕ × Bool)) × List ℕ) × ℕ ↦
        v.1.1[v.2]?) :=
      Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact Primrec.list_flatMap (Primrec.list_reverse.comp Primrec.snd)
      ((Primrec.option_casesOn hget (Primrec.const [])
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂).to₂.of_eq
        fun u idx ↦ by cases u.1[idx]? <;> rfl)
  have hrun := (primrec_dyckStackRun symm).comp
    ((Primrec.const (some [])).pair (hseqWord.comp (Primrec.snd.pair Primrec.fst)))
  exact (Primrec.eq.comp hrun (Primrec.const (some []))).of_eq fun _ ↦ beq_iff_eq.symm

private lemma primrec_wordEFABoundedENFA_accepts (symm : Bool) :
    Primrec (fun p : RawWordEFA × ℕ ↦ (wordEFABoundedENFA symm p.1 p.2).accepts) := by
  let P := RawWordEFA × ℕ
  have hQ : Primrec (fun p : P ↦ p.1.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hacc : Primrec (fun p : P ↦ p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hedges : Primrec (fun p : P ↦ p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hL : Primrec (fun p : P ↦ p.1.2.2.2.2.length) := Primrec.list_length.comp hedges
  have hseqs : Primrec (fun p : P ↦ allIdxSeqs p.1.2.2.2.2.length p.2) :=
    primrec_allIdxSeqs.comp (hL.pair Primrec.snd)
  have hqfFilt : Primrec (fun p : P ↦ p.1.2.2.2.1.filter (· < p.1.1 + 1)) :=
    ((PrimrecRel.listFilter (Primrec.nat_lt : PrimrecRel (· < ·))).comp hacc hQ).of_eq fun p ↦ by
      congr 1
  have hseqFilt : Primrec (fun p : P ↦
      (allIdxSeqs p.1.2.2.2.2.length p.2).filter (seqIsIdentity symm p.1.2.2.2.2)) :=
    ((PrimrecRel.listFilter (primrec_seqIdRel symm)).comp hseqs hedges).of_eq fun p ↦ by
      congr 1
  exact (primrec_wordEFAAccepts.comp ((hQ.pair hL).pair (hqfFilt.pair hseqFilt))).of_eq fun _ ↦ rfl

private lemma primrec_wordEFABoundedENFA_charEdges (symm : Bool) :
    Primrec (fun p : RawWordEFA × ℕ ↦ (wordEFABoundedENFA symm p.1 p.2).charEdges) := by
  let P := RawWordEFA × ℕ
  have hQ : Primrec (fun p : P ↦ p.1.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hA : Primrec (fun p : P ↦ p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hedges : Primrec (fun p : P ↦ p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hL : Primrec (fun p : P ↦ p.1.2.2.2.2.length) := Primrec.list_length.comp hedges
  exact ((primrec_wordEFACharEdges symm).comp
    (((hQ.pair hA).pair (hL.pair Primrec.snd)).pair hedges)).of_eq fun _ ↦ rfl

private lemma primrec_wordEFABoundedENFA (symm : Bool) :
    Primrec (fun p : RawWordEFA × ℕ ↦ wordEFABoundedENFA symm p.1 p.2) := by
  let P := RawWordEFA × ℕ
  have hQ : Primrec (fun p : P ↦ p.1.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hA : Primrec (fun p : P ↦ p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hst : Primrec (fun p : P ↦ p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hL : Primrec (fun p : P ↦ p.1.2.2.2.2.length) :=
    Primrec.list_length.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hnumSt : Primrec (fun p : P ↦ (p.1.1 + 1) * (p.1.2.2.2.2.length + 1) ^ (p.2 + 1)) :=
    Primrec.nat_mul.comp hQ
      (Primrec.nat_pow.comp (Primrec.succ.comp hL) (Primrec.succ.comp Primrec.snd))
  have hstartList : Primrec (fun p : P ↦
      [efaBState (p.1.1 + 1) p.1.2.2.2.2.length (p.1.2.2.1 % (p.1.1 + 1)) []]) :=
    Primrec.list_cons.comp
      (primrec_efaBState.comp
        (((hQ.pair hL).pair (Primrec.nat_mod.comp hst hQ)).pair (Primrec.const [])))
      (Primrec.const [])
  have hraw : Primrec (fun p : P ↦ FinENFA.equivTuple (wordEFABoundedENFA symm p.1 p.2)) :=
    (hnumSt.pair (hA.pair (hstartList.pair ((primrec_wordEFABoundedENFA_accepts symm).pair
      ((Primrec.const []).pair (primrec_wordEFABoundedENFA_charEdges symm)))))).of_eq fun _ ↦ rfl
  exact ((Primrec.of_equiv_symm (e := FinENFA.equivTuple)).comp hraw).of_eq fun p ↦ by
    simp only [Equiv.symm_apply_apply]

private lemma primrec_prodEdgeRow :
    Primrec (fun u : ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ × List (ℕ × Bool)) ↦
      if decide (u.2.1 < u.1.1.1) && decide (u.2.2.1 < u.1.1.2) &&
          decide (u.2.2.2.1 < u.1.1.1) then
        (List.range (u.1.2.1 + 1)).map fun d ↦
          (u.2.1 * (u.1.2.1 + 1) + d,
            u.2.2.2.1 * (u.1.2.1 + 1) + dfaLookupRaw u.1.2.1 u.1.2.2 d u.2.2.1, u.2.2.2.2)
      else []) := by
  let U := ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ × List (ℕ × Bool))
  have hQA : Primrec (fun u : U ↦ u.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hA : Primrec (fun u : U ↦ u.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hD : Primrec (fun u : U ↦ u.1.2) := Primrec.snd.comp Primrec.fst
  have hQD : Primrec (fun u : U ↦ u.1.2.1 + 1) := Primrec.succ.comp (Primrec.fst.comp hD)
  have he1 : Primrec (fun u : U ↦ u.2.1) := Primrec.fst.comp Primrec.snd
  have hea : Primrec (fun u : U ↦ u.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have he2 : Primrec (fun u : U ↦ u.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hew : Primrec (fun u : U ↦ u.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc : PrimrecPred (fun u : U ↦
      (u.2.1 < u.1.1.1 ∧ u.2.2.1 < u.1.1.2) ∧ u.2.2.2.1 < u.1.1.1) :=
    ((Primrec.nat_lt.comp he1 hQA).and (Primrec.nat_lt.comp hea hA)).and
      (Primrec.nat_lt.comp he2 hQA)
  have hmap : Primrec (fun u : U ↦
      (List.range (u.1.2.1 + 1)).map fun d ↦
        (u.2.1 * (u.1.2.1 + 1) + d,
          u.2.2.2.1 * (u.1.2.1 + 1) + dfaLookupRaw u.1.2.1 u.1.2.2 d u.2.2.1, u.2.2.2.2)) :=
    Primrec.list_map (Primrec.list_range.comp hQD)
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp (he1.comp Primrec.fst) (hQD.comp Primrec.fst))
          Primrec.snd).pair
        ((Primrec.nat_add.comp
            (Primrec.nat_mul.comp (he2.comp Primrec.fst) (hQD.comp Primrec.fst))
            (primrec_dfaLookupRaw.comp
              ((hD.comp Primrec.fst).pair (Primrec.snd.pair (hea.comp Primrec.fst))))).pair
          (hew.comp Primrec.fst))).to₂
  refine (Primrec.ite hc hmap (Primrec.const [])).of_eq fun u ↦ ?_
  by_cases h1 : (u.2.1 < u.1.1.1 ∧ u.2.2.1 < u.1.1.2) ∧ u.2.2.2.1 < u.1.1.1
  · simp [h1]
  · have hb : (decide (u.2.1 < u.1.1.1) && decide (u.2.2.1 < u.1.1.2) &&
        decide (u.2.2.2.1 < u.1.1.1)) = false := by
      rw [Bool.eq_false_iff]; intro hb'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'; exact h1 hb'
    simp only [h1, hb, Bool.false_eq_true, ↓reduceIte]

private lemma primrec_prodAccepts :
    Primrec (fun p : ℕ × (List ℕ × List ℕ) ↦
      p.2.1.flatMap fun qf ↦ p.2.2.map fun df ↦ qf * p.1 + df) :=
  Primrec.list_flatMap (Primrec.fst.comp Primrec.snd)
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd).to₂).to₂

private lemma primrec_prodEdges :
    Primrec (fun p : ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ × ℕ))) ×
        List (ℕ × ℕ × ℕ × List (ℕ × Bool)) ↦
      p.2.flatMap fun e ↦
        if decide (e.1 < p.1.1.1) && decide (e.2.1 < p.1.1.2) &&
            decide (e.2.2.1 < p.1.1.1) then
          (List.range (p.1.2.1 + 1)).map fun d ↦
            (e.1 * (p.1.2.1 + 1) + d,
              e.2.2.1 * (p.1.2.1 + 1) + dfaLookupRaw p.1.2.1 p.1.2.2 d e.2.1, e.2.2.2)
        else []) :=
  Primrec.list_flatMap Primrec.snd
    (primrec_prodEdgeRow.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂

private abbrev RawDFATup := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)

private lemma primrec_wordEFAProdRaw_acc :
    Primrec (fun p : RawWordEFA × RawDFATup ↦
      (wordEFAProdDFADigraph p.1 (FinDFA.equivTuple.symm p.2)).2.2.1) := by
  let P := RawWordEFA × RawDFATup
  have hQA : Primrec (fun p : P ↦ p.1.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have haccA : Primrec (fun p : P ↦ p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hQD : Primrec (fun p : P ↦ p.2.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have haccD : Primrec (fun p : P ↦ p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hfa : Primrec (fun p : P ↦ p.1.2.2.2.1.filter (· < p.1.1 + 1)) :=
    ((PrimrecRel.listFilter (Primrec.nat_lt : PrimrecRel (· < ·))).comp haccA hQA).of_eq fun p ↦ by
      congr 1
  have hfd : Primrec (fun p : P ↦ p.2.2.2.2.1.filter (· < p.2.1 + 1)) :=
    ((PrimrecRel.listFilter (Primrec.nat_lt : PrimrecRel (· < ·))).comp haccD hQD).of_eq fun p ↦ by
      congr 1
  exact (primrec_prodAccepts.comp (hQD.pair (hfa.pair hfd))).of_eq fun _ ↦ rfl

private lemma primrec_wordEFAProdRaw_edges :
    Primrec (fun p : RawWordEFA × RawDFATup ↦
      (wordEFAProdDFADigraph p.1 (FinDFA.equivTuple.symm p.2)).2.2.2) := by
  let P := RawWordEFA × RawDFATup
  have hQA : Primrec (fun p : P ↦ p.1.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hA : Primrec (fun p : P ↦ p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hedgesA : Primrec (fun p : P ↦ p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hnumD : Primrec (fun p : P ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have htransD : Primrec (fun p : P ↦ p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hctx : Primrec (fun p : P ↦ ((p.1.1 + 1, p.1.2.1), (p.2.1, p.2.2.2.2.2))) :=
    (hQA.pair hA).pair (hnumD.pair htransD)
  exact (primrec_prodEdges.comp (hctx.pair hedgesA)).of_eq fun _ ↦ rfl

private lemma primrec_wordEFAProdRaw :
    Primrec (fun p : RawWordEFA × RawDFATup ↦
      wordEFAProdDFADigraph p.1 (FinDFA.equivTuple.symm p.2)) := by
  let P := RawWordEFA × RawDFATup
  have hQA : Primrec (fun p : P ↦ p.1.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hstA : Primrec (fun p : P ↦ p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hQD : Primrec (fun p : P ↦ p.2.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hstD : Primrec (fun p : P ↦ p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hQ : Primrec (fun p : P ↦ (p.1.1 + 1) * (p.2.1 + 1)) := Primrec.nat_mul.comp hQA hQD
  have hst0 : Primrec (fun p : P ↦
      (p.1.2.2.1 % (p.1.1 + 1)) * (p.2.1 + 1) + p.2.2.2.1 % (p.2.1 + 1)) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mod.comp hstA hQA) hQD)
      (Primrec.nat_mod.comp hstD hQD)
  exact (hQ.pair (hst0.pair (primrec_wordEFAProdRaw_acc.pair
    primrec_wordEFAProdRaw_edges))).of_eq fun _ ↦ rfl

private lemma primrec_wordEFAProdDFADigraph :
    Primrec (fun p : RawWordEFA × FinDFA ↦ wordEFAProdDFADigraph p.1 p.2) :=
  (primrec_wordEFAProdRaw.comp
    (Primrec.fst.pair ((Primrec.of_equiv (e := FinDFA.equivTuple)).comp Primrec.snd))).of_eq
    fun p ↦ by simp only [Equiv.symm_apply_apply]

/-- `decWordEFAGmcLe symm` is primitive recursive. -/
theorem primrec_decWordEFAGmcLe (symm : Bool) :
    Primrec (fun p : RawWordEFA × ℕ ↦ decWordEFAGmcLe symm p.1 p.2) := by
  have hD : Primrec (fun p : RawWordEFA × ℕ ↦
      finDFACompl (finENFAToDFA (wordEFABoundedENFA symm p.1 p.2))) :=
    primrec_finDFACompl.comp (primrec_finENFAToDFA.comp (primrec_wordEFABoundedENFA symm))
  have hprod : Primrec (fun p : RawWordEFA × ℕ ↦
      wordEFAProdDFADigraph p.1
        (finDFACompl (finENFAToDFA (wordEFABoundedENFA symm p.1 p.2)))) :=
    primrec_wordEFAProdDFADigraph.comp (Primrec.fst.pair hD)
  have hQ : Primrec (fun p : RawWordEFA × ℕ ↦
      (wordEFAProdDFADigraph p.1
        (finDFACompl (finENFAToDFA (wordEFABoundedENFA symm p.1 p.2)))).1) :=
    Primrec.fst.comp hprod
  have hst0 : Primrec (fun p : RawWordEFA × ℕ ↦
      (wordEFAProdDFADigraph p.1
        (finDFACompl (finENFAToDFA (wordEFABoundedENFA symm p.1 p.2)))).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hprod)
  have hacc : Primrec (fun p : RawWordEFA × ℕ ↦
      (wordEFAProdDFADigraph p.1
        (finDFACompl (finENFAToDFA (wordEFABoundedENFA symm p.1 p.2)))).2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hprod))
  have hedges : Primrec (fun p : RawWordEFA × ℕ ↦
      (wordEFAProdDFADigraph p.1
        (finDFACompl (finENFAToDFA (wordEFABoundedENFA symm p.1 p.2)))).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hprod))
  have hsub := primrec_subdivWordEdges.comp (hQ.pair hedges)
  have hN := Primrec.nat_add.comp hQ
    (Primrec.nat_mul.comp (Primrec.list_length.comp hedges) (primrec_maxEdgeWordLen.comp hedges))
  have hcfg := (primrec_dyckGraphCFG symm).comp (((hN.pair hst0).pair hacc).pair hsub)
  have hne := primrec_finCFGNonempty.comp hcfg
  exact (Primrec.ite (Primrec.eq.comp hne (Primrec.const true))
    (Primrec.const false) (Primrec.const true)).of_eq fun p ↦ by
    unfold decWordEFAGmcLe; dsimp only []
    cases finCFGNonempty _ <;> rfl

end Papers.arxiv_2309_02749
