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

public import Papers.arxiv_2309_02749.EFADyckPrimrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.List

/-!
# Section 4 (Part 5c): Decidability of `gmc_A(n) ≤ c` over Free Groups and Polycyclic Monoids

Formalization of the decidability theorem (`main.tex:414-416`) from Section 4 of Victor Mitrana
and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`): for every EFA `A` over a free group `FreeGroup (Fin k)` or a polycyclic
monoid `PolycyclicMonoid k` and every `c : ℕ`, it is algorithmically decidable whether
`∀ n, A.gmc n ≤ c`.

## Main definitions

* `Papers.arxiv_2309_02749.FinFreeGroupEFA`: effective finite EFA over `FreeGroup (Fin rank)`.
* `Papers.arxiv_2309_02749.FinPolycyclicEFA`: effective finite EFA over `PolycyclicMonoid rank`.

## Main results

* `decFreeGroupGmcLe_eq_true_iff`, `decPolycyclicGmcLe_eq_true_iff`: semantic correctness of the
  primitive-recursive decision procedure `decWordEFAGmcLe`.
* `FinFreeGroupEFA.primrecPred_gmc_le`, `FinFreeGroupEFA.computablePred_gmc_le` (Theorem,
  `main.tex:414-416`): `∀ n, A.toEFA.gmc n ≤ c` is primitive recursive and hence decidable over
  free groups.
* `FinPolycyclicEFA.primrecPred_gmc_le`, `FinPolycyclicEFA.computablePred_gmc_le` (Theorem,
  `main.tex:414-416`): `∀ n, A.toEFA.gmc n ≤ c` is primitive recursive and hence decidable over
  polycyclic monoids.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Effective finite EFA structures for `FreeGroup (Fin rank)` and `PolycyclicMonoid rank` -/

/-- Effective finite EFA over the free group `FreeGroup (Fin rank)` (`main.tex:414-416`). -/
@[ext]
structure FinFreeGroupEFA where
  /-- Number of states minus `1` (states are `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Size of the input alphabet (`Fin numAlpha`). -/
  numAlpha : ℕ
  /-- Rank `k` of the free group `FreeGroup (Fin k)`. -/
  rank : ℕ
  /-- Initial state (interpreted modulo `numStates + 1`). -/
  start : ℕ
  /-- Accepting state indices. -/
  accept : List ℕ
  /-- Transition list `(q, a, q', w)` with `w : List (ℕ × Bool)` encoding a free-group element. -/
  trans : List (ℕ × ℕ × ℕ × List (ℕ × Bool))

/-- Tuple equivalence establishing `Primcodable FinFreeGroupEFA`. -/
@[expose] def FinFreeGroupEFA.equivTuple :
    FinFreeGroupEFA ≃
      ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List (ℕ × Bool)) where
  toFun A := (A.numStates, A.numAlpha, A.rank, A.start, A.accept, A.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinFreeGroupEFA : Primcodable FinFreeGroupEFA :=
  Primcodable.ofEquiv _ FinFreeGroupEFA.equivTuple

/-- Extract valid transitions of a `FinFreeGroupEFA` into a `RawWordEFA`. -/
def FinFreeGroupEFA.toRawWordEFA (A : FinFreeGroupEFA) : RawWordEFA :=
  let validTrans := A.trans.filter fun e ↦
    decide (e.1 < A.numStates + 1) && decide (e.2.1 < A.numAlpha) &&
    decide (e.2.2.1 < A.numStates + 1) && e.2.2.2.all fun p ↦ decide (p.1 < A.rank)
  (A.numStates, A.numAlpha, A.start, A.accept, validTrans)

/-- Semantic `EFA` over `FreeGroup (Fin A.rank)` denoted by `A : FinFreeGroupEFA`. -/
noncomputable def FinFreeGroupEFA.toEFA (A : FinFreeGroupEFA) :
    EFA (Fin (A.numStates + 1)) (Fin A.numAlpha) (FreeGroup (Fin A.rank)) where
  start := ⟨A.start % (A.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept := { q | q.val ∈ A.accept }
  trans q a := by
    classical
    exact ((A.toRawWordEFA.2.2.2.2.filter fun e ↦
      decide (e.1 = q.val) && decide (e.2.1 = a.val)).filterMap fun e ↦
        if h : e.2.2.1 < A.numStates + 1 then
          some (⟨e.2.2.1, h⟩, fgLiftWord (k := A.rank) e.2.2.2)
        else none).toFinset

/-- Effective finite EFA over the polycyclic monoid `PolycyclicMonoid rank` (`main.tex:414-416`). -/
@[ext]
structure FinPolycyclicEFA where
  /-- Number of states minus `1` (states are `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Size of the input alphabet (`Fin numAlpha`). -/
  numAlpha : ℕ
  /-- Rank `k` of the polycyclic monoid `PolycyclicMonoid k`. -/
  rank : ℕ
  /-- Initial state (interpreted modulo `numStates + 1`). -/
  start : ℕ
  /-- Accepting state indices. -/
  accept : List ℕ
  /-- Transition list `(q, a, q', o)` where `none ↦ 0` and `some (u, v) ↦ elem u v`. -/
  trans : List (ℕ × ℕ × ℕ × Option (List ℕ × List ℕ))

/-- Tuple equivalence establishing `Primcodable FinPolycyclicEFA`. -/
@[expose] def FinPolycyclicEFA.equivTuple :
    FinPolycyclicEFA ≃
      ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × Option (List ℕ × List ℕ)) where
  toFun A := (A.numStates, A.numAlpha, A.rank, A.start, A.accept, A.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinPolycyclicEFA : Primcodable FinPolycyclicEFA :=
  Primcodable.ofEquiv _ FinPolycyclicEFA.equivTuple

/-- Convert nonzero valid transitions of a `FinPolycyclicEFA` into a `RawWordEFA` using
`elem u v = (u.map qGen).prod * (v.reverse.map pGen).prod`. -/
def FinPolycyclicEFA.toRawWordEFA (A : FinPolycyclicEFA) : RawWordEFA :=
  let validTrans := A.trans.flatMap fun e ↦
    match e.2.2.2 with
    | none => []
    | some uv =>
      if decide (e.1 < A.numStates + 1) && decide (e.2.1 < A.numAlpha) &&
          decide (e.2.2.1 < A.numStates + 1) &&
          uv.1.all (fun x ↦ decide (x < A.rank)) &&
          uv.2.all (fun x ↦ decide (x < A.rank)) then
        [(e.1, e.2.1, e.2.2.1, uv.1.map (·, false) ++ uv.2.reverse.map (·, true))]
      else []
  (A.numStates, A.numAlpha, A.start, A.accept, validTrans)

/-- Semantic `EFA` over `PolycyclicMonoid A.rank` denoted by `A : FinPolycyclicEFA`. -/
noncomputable def FinPolycyclicEFA.toEFA (A : FinPolycyclicEFA) :
    EFA (Fin (A.numStates + 1)) (Fin A.numAlpha) (PolycyclicMonoid A.rank) where
  start := ⟨A.start % (A.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept := { q | q.val ∈ A.accept }
  trans q a := by
    classical
    exact ((A.trans.filter fun e ↦
      decide (e.1 = q.val) && decide (e.2.1 = a.val) &&
      decide (e.2.2.1 < A.numStates + 1)).filterMap fun e ↦
        if h : e.2.2.1 < A.numStates + 1 then
          match e.2.2.2 with
          | none => some (⟨e.2.2.1, h⟩, PolycyclicMonoid.zero)
          | some uv =>
            if uv.1.all (fun x ↦ decide (x < A.rank)) &&
                uv.2.all (fun x ↦ decide (x < A.rank)) then
              some (⟨e.2.2.1, h⟩,
                PolycyclicMonoid.elem
                  (uv.1.filterMap fun x ↦ if hx : x < A.rank then some ⟨x, hx⟩ else none)
                  (uv.2.filterMap fun x ↦ if hx : x < A.rank then some ⟨x, hx⟩ else none))
            else none
        else none).toFinset

/-! ### Semantic correctness of `decWordEFAGmcLe` for `FreeGroup` and `PolycyclicMonoid` -/

private lemma efa_run_monoid_iff_wordEFA {M : Type*} [Monoid M]
    (symm : Bool) (evalW : List (ℕ × Bool) → M)
    (heval_nil : evalW [] = 1)
    (heval_app : ∀ w₁ w₂, evalW (w₁ ++ w₂) = evalW w₁ * evalW w₂)
    (A : RawWordEFA)
    (hvalid : ∀ e ∈ A.2.2.2.2, e.1 < A.1 + 1 ∧ e.2.1 < A.2.1 ∧ e.2.2.1 < A.1 + 1)
    (h1_iff : ∀ w, (∀ s ∈ w, ∃ e ∈ A.2.2.2.2, s ∈ e.2.2.2) →
      (dyckStackRun symm (some []) w = some [] ↔ evalW w = 1))
    (B : EFA (Fin (A.1 + 1)) (Fin A.2.1) M)
    (hstart : B.start.val = A.2.2.1 % (A.1 + 1))
    (hacc : ∀ q : Fin (A.1 + 1), q ∈ B.accept ↔ q.val ∈ A.2.2.2.1)
    (htrans : ∀ (q q' : Fin (A.1 + 1)) (a : Fin A.2.1) (m : M),
      (q', m) ∈ B.trans q a ↔
        ∃ e ∈ A.2.2.2.2, e.1 = q.val ∧ e.2.1 = a.val ∧ e.2.2.1 = q'.val ∧ evalW e.2.2.2 = m)
    (c : ℕ) :
    decWordEFAGmcLe symm A c = true ↔ ∀ n, B.gmc n ≤ c := by
  let Q := A.1 + 1
  let edges := A.2.2.2.2
  let L := edges.length
  let E := wordEFABoundedENFA symm A c
  have h1_sub : ∀ l : List ℕ, (∀ idx ∈ l, idx < L) →
      (dyckStackRun symm (some []) (l.flatMap fun idx ↦
        match edges[idx]? with | none => [] | some e => e.2.2.2) = some [] ↔
      evalW (l.flatMap fun idx ↦
        match edges[idx]? with | none => [] | some e => e.2.2.2) = 1) := by
    intro l hl
    refine h1_iff _ (fun s hs ↦ ?_)
    rcases List.mem_flatMap.mp hs with ⟨idx, hidx_mem, hs_e⟩
    have hidx := hl idx hidx_mem
    simp only [List.getElem?_eq_getElem hidx] at hs_e
    exact ⟨edges[idx]'hidx, List.getElem_mem hidx, hs_e⟩
  have h1_edge : ∀ {e}, e ∈ edges →
      (dyckStackRun symm (some []) e.2.2.2 = some [] ↔ evalW e.2.2.2 = 1) :=
    fun he ↦ h1_iff _ (fun s hs ↦ ⟨_, he, hs⟩)
  let seqWord (seq : List ℕ) : List (ℕ × Bool) :=
    seq.reverse.flatMap fun idx ↦
      match edges[idx]? with | none => [] | some e => e.2.2.2
  have hseqWord_cons : ∀ idx (hidx : idx < L) seq,
      evalW (seqWord (idx :: seq)) = evalW (seqWord seq) * evalW (edges[idx]'hidx).2.2.2 := by
    intro idx hidx seq
    simp only [seqWord, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.getElem?_eq_getElem hidx]
    exact heval_app _ _
  have hE_acc : E.toENFA.accepts = B.langBounded c := by
    have hsound : ∀ (xs : List (Option (Fin A.2.1))) (s₁ s₂ : Fin E.numStates),
        E.toENFA.IsPath s₁ s₂ xs →
        ∀ (q₁ q₂ : Fin Q) (seq₁ seq₂ : List ℕ),
          seq₁.length ≤ c → seq₂.length ≤ c →
          (∀ x ∈ seq₁, x < L) → (∀ x ∈ seq₂, x < L) →
          s₁.val = efaBState Q L q₁.val seq₁ → s₂.val = efaBState Q L q₂.val seq₂ →
          seq₁.length ≤ seq₂.length ∧
          B.Run (q₁, xs.reduceOption, evalW (seqWord seq₁))
            (q₂, [], evalW (seqWord seq₂)) (seq₂.length - seq₁.length) := by
      intro xs s₁ s₂ hp
      induction hp with
      | nil s =>
        intro q₁ q₂ seq₁ seq₂ _ _ h1 h2 hs₁ hs₂
        rcases efaBState_inj q₁.isLt q₂.isLt h1 h2 (hs₁.symm.trans hs₂) with ⟨hq, rfl⟩
        have hq' : q₁ = q₂ := Fin.ext hq
        subst hq'
        exact ⟨le_rfl, by simpa using EFA.Run.refl _⟩
      | cons s' s₁ s₂ oa rest hstep hrest ih =>
        intro q₁ q₂ seq₁ seq₂ hl₁ hl₂ h1 h2 hs₁ hs₂
        cases oa with
        | none =>
          change (s₁.val, s'.val) ∈ E.epsEdges at hstep
          simp only [E, wordEFABoundedENFA_epsEdges, List.not_mem_nil] at hstep
        | some a =>
          change (s₁.val, a.val, s'.val) ∈ E.charEdges at hstep
          simp only [E, wordEFABoundedENFA_charEdges, List.mem_flatMap, List.mem_range] at hstep
          rcases hstep with ⟨idx, hidx, hbody⟩
          simp only [List.getElem?_eq_getElem hidx] at hbody
          have he_mem : edges[idx]'hidx ∈ edges := List.getElem_mem hidx
          have he_val := hvalid _ he_mem
          dsimp only [edges] at he_val
          simp only [he_val.1, he_val.2.1, he_val.2.2, decide_true, Bool.and_self,
            ↓reduceIte] at hbody
          let q' : Fin Q := ⟨(edges[idx]'hidx).2.2.1, he_val.2.2⟩
          split_ifs at hbody with his1
          · simp only [List.mem_map, Prod.mk.injEq] at hbody
            rcases hbody with ⟨seq, hseq, hsrc, ha_eq, hdst⟩
            rcases (mem_allIdxSeqs_iff L c seq).mp hseq with ⟨_, hseq_lt⟩
            rcases efaBState_inj q₁.isLt he_val.1 h1 hseq_lt (hs₁.symm.trans hsrc.symm) with
              ⟨hq1, rfl⟩
            have hm1 : evalW (edges[idx]'hidx).2.2.2 = 1 :=
              (h1_edge he_mem).mp (beq_iff_eq.mp his1)
            have htr : (q', (1 : M)) ∈ B.trans q₁ a :=
              (htrans q₁ q' a 1).mpr ⟨edges[idx]'hidx, he_mem, hq1.symm, ha_eq, rfl, hm1⟩
            rcases ih q' q₂ seq₁ seq₂ hl₁ hl₂ h1 h2 hdst.symm hs₂ with ⟨hle, hrun⟩
            exact ⟨hle, by rw [List.reduceOption_cons_of_some]; exact EFA.Run.reg htr hrun⟩
          · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at hbody
            rcases hbody with ⟨seq, ⟨hseq, hseq_ltc⟩, hsrc, ha_eq, hdst⟩
            rcases (mem_allIdxSeqs_iff L c seq).mp hseq with ⟨_, hseq_lt⟩
            rcases efaBState_inj q₁.isLt he_val.1 h1 hseq_lt (hs₁.symm.trans hsrc.symm) with
              ⟨hq1, rfl⟩
            have hne1 : evalW (edges[idx]'hidx).2.2.2 ≠ 1 := fun h ↦
              his1 (beq_iff_eq.mpr ((h1_edge he_mem).mpr h))
            have htr : (q', evalW (edges[idx]'hidx).2.2.2) ∈ B.trans q₁ a :=
              (htrans q₁ q' a _).mpr ⟨edges[idx]'hidx, he_mem, hq1.symm, ha_eq, rfl, rfl⟩
            have hidx_all : ∀ x ∈ idx :: seq₁, x < L := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hidx
              · exact h1 x hx'
            rcases ih q' q₂ (idx :: seq₁) seq₂ (by simp; omega) hl₂ hidx_all h2 hdst.symm hs₂ with
              ⟨hle, hrun⟩
            rw [hseqWord_cons idx hidx seq₁] at hrun
            have hsub : seq₂.length - seq₁.length = (seq₂.length - (idx :: seq₁).length) + 1 := by
              simp only [List.length_cons] at hle ⊢; omega
            refine ⟨by simp only [List.length_cons] at hle; omega, ?_⟩
            rw [List.reduceOption_cons_of_some, hsub]
            exact EFA.Run.nonreg hne1 htr hrun
    have hcomp_gen : ∀ (w : List (Fin A.2.1)) (q₁ q₂ : Fin Q) (k : ℕ) (seq₁ : List ℕ) (m₂ : M)
        (hk : seq₁.length + k ≤ c) (h1 : ∀ x ∈ seq₁, x < L),
        B.Run (q₁, w, evalW (seqWord seq₁)) (q₂, [], m₂) k →
        ∃ (seq₂ : List ℕ) (hl₂ : seq₂.length ≤ c) (ha₂ : ∀ x ∈ seq₂, x < L),
          seq₂.length = seq₁.length + k ∧ evalW (seqWord seq₂) = m₂ ∧
          E.toENFA.IsPath
            ⟨efaBState Q L q₁.val seq₁, efaBState_lt q₁.isLt (by omega) h1⟩
            ⟨efaBState Q L q₂.val seq₂, efaBState_lt q₂.isLt hl₂ ha₂⟩
            (w.map some) := by
      intro w
      induction w with
      | nil =>
        intro q₁ q₂ k seq₁ m₂ hk h1 hrun
        rcases hrun.inv_nil with ⟨rfl, rfl, rfl⟩
        exact ⟨seq₁, by omega, h1, by simp, rfl, .nil _⟩
      | cons a ws ih =>
        intro q₁ q₂ k seq₁ m₂ hk h1 hrun
        rcases hrun.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', r, k', rfl, hr1, htr, hrest⟩
        · rcases (htrans q₁ q' a 1).mp htr with ⟨e, he_mem, hq1, ha, hq', heval⟩
          rcases List.getElem_of_mem he_mem with ⟨idx, hidx, he_eq⟩
          rcases ih q' q₂ k seq₁ m₂ hk h1 hrest with ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, hp⟩
          refine ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, .cons _ _ _ _ _ ?_ hp⟩
          change (efaBState Q L q₁.val seq₁, a.val, efaBState Q L q'.val seq₁) ∈ E.charEdges
          simp only [E, wordEFABoundedENFA_charEdges, List.mem_flatMap, List.mem_range]
          refine ⟨idx, hidx, ?_⟩
          simp only [List.getElem?_eq_getElem hidx, he_eq]
          have his1 : (dyckStackRun symm (some []) e.2.2.2 == some []) = true :=
            beq_iff_eq.mpr ((h1_edge he_mem).mpr heval)
          simp only [Q, hq1, ha, hq', q₁.isLt, a.isLt, q'.isLt, decide_true, Bool.and_self,
            his1, ↓reduceIte, List.mem_map]
          exact ⟨seq₁, (mem_allIdxSeqs_iff L c seq₁).mpr ⟨by omega, h1⟩, rfl⟩
        · rcases (htrans q₁ q' a r).mp htr with ⟨e, he_mem, hq1, ha, hq', heval⟩
          rcases List.getElem_of_mem he_mem with ⟨idx, hidx, he_eq⟩
          have h1' : ∀ x ∈ idx :: seq₁, x < L := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hidx
            · exact h1 x hx'
          have hsw : evalW (seqWord (idx :: seq₁)) = evalW (seqWord seq₁) * r := by
            rw [hseqWord_cons idx hidx seq₁, he_eq, heval]
          rw [← hsw] at hrest
          rcases ih q' q₂ k' (idx :: seq₁) m₂ (by simp; omega) h1' hrest with
            ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, hp⟩
          refine ⟨seq₂, hl₂, ha₂, by simp only [List.length_cons] at hlen₂; omega, hm₂,
            .cons _ _ _ _ _ ?_ hp⟩
          change (efaBState Q L q₁.val seq₁, a.val, efaBState Q L q'.val (idx :: seq₁)) ∈
            E.charEdges
          simp only [E, wordEFABoundedENFA_charEdges, List.mem_flatMap, List.mem_range]
          refine ⟨idx, hidx, ?_⟩
          simp only [List.getElem?_eq_getElem hidx, he_eq]
          have his1 : (dyckStackRun symm (some []) e.2.2.2 == some []) = false := by
            rw [Bool.eq_false_iff]; intro h
            exact hr1 (heval.symm.trans ((h1_edge he_mem).mp (beq_iff_eq.mp h)))
          have hseq₁_lt : seq₁.length < c := by omega
          simp only [Q, hq1, ha, hq', q₁.isLt, a.isLt, q'.isLt, decide_true, Bool.and_self,
            his1, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨seq₁, ⟨(mem_allIdxSeqs_iff L c seq₁).mpr ⟨by omega, h1⟩, hseq₁_lt⟩, rfl⟩
    ext w
    change w ∈ E.toENFA.accepts ↔ w ∈ B.langBounded c
    rw [εNFA.mem_accepts_iff_exists_path, show (w ∈ B.langBounded c) ↔
      ∃ f ∈ B.accept, ∃ k ≤ c, B.Run (B.start, w, 1) (f, [], 1) k from B.mem_langBounded_iff c w]
    constructor
    · rintro ⟨s₁, s₂, xs, hs₁, hs₂, rfl, hp⟩
      simp only [E, FinENFA.toENFA_start, FinENFA.toENFA_accept, wordEFABoundedENFA_starts,
        wordEFABoundedENFA_accepts, List.mem_singleton, List.mem_flatMap,
        List.mem_filter, List.mem_map, decide_eq_true_eq] at hs₁ hs₂
      rcases hs₂ with ⟨qf, ⟨hqf_acc, hqf_lt⟩, seq, ⟨hseq_mem, hseq_id⟩, hs₂_eq⟩
      rcases (mem_allIdxSeqs_iff L c seq).mp hseq_mem with ⟨hseq_l, hseq_lt⟩
      have h1 : evalW (seqWord seq) = 1 :=
        (h1_sub seq.reverse (fun x hx ↦ hseq_lt x (List.mem_reverse.mp hx))).mp
          (beq_iff_eq.mp hseq_id)
      have hs₁' : s₁.val = efaBState Q L B.start.val [] := by rw [hs₁, hstart]
      rcases hsound xs s₁ s₂ hp B.start ⟨qf, hqf_lt⟩ [] seq (Nat.zero_le _) hseq_l
        (fun _ h ↦ by cases h) hseq_lt hs₁' hs₂_eq.symm with ⟨_, hrun⟩
      simp only [seqWord, List.reverse_nil, List.flatMap_nil, heval_nil, List.length_nil,
        Nat.sub_zero] at hrun
      rw [h1] at hrun
      exact ⟨⟨qf, hqf_lt⟩, (hacc ⟨qf, hqf_lt⟩).mpr hqf_acc, seq.length, hseq_l, hrun⟩
    · rintro ⟨qf, hqf, k, hk, hrun⟩
      have hrun' : B.Run (B.start, w, evalW (seqWord [])) (qf, [], 1) k := by
        simpa [seqWord, heval_nil] using hrun
      rcases hcomp_gen w B.start qf k [] 1 (by simpa using hk) (fun _ h ↦ by cases h) hrun' with
        ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, hp⟩
      refine ⟨⟨efaBState Q L B.start.val [], efaBState_lt B.start.isLt (Nat.zero_le _)
          (fun _ h ↦ by cases h)⟩,
        ⟨efaBState Q L qf.val seq₂, efaBState_lt qf.isLt hl₂ ha₂⟩, w.map some, ?_, ?_,
        ?_, hp⟩
      · simp only [E, FinENFA.toENFA_start, wordEFABoundedENFA_starts,
          List.mem_singleton, hstart]; rfl
      · simp only [E, FinENFA.toENFA_accept, wordEFABoundedENFA_accepts,
          List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
        refine ⟨qf.val, ⟨(hacc qf).mp hqf, qf.isLt⟩, seq₂,
          ⟨(mem_allIdxSeqs_iff L c seq₂).mpr ⟨hl₂, ha₂⟩, ?_⟩, rfl⟩
        exact beq_iff_eq.mpr
          ((h1_sub seq₂.reverse (fun x hx ↦ ha₂ x (List.mem_reverse.mp hx))).mpr hm₂)
      · clear hrun hrun' hp
        induction w with
        | nil => rfl
        | cons a ws ihw => rw [List.map_cons, List.reduceOption_cons_of_some, ihw]
  let D := finDFACompl (finENFAToDFA E)
  have hD_acc : D.toDFA.accepts = (B.langBounded c)ᶜ := by
    rw [finDFACompl_accepts, finENFAToDFA_accepts, hE_acc]
    rfl
  let prod := wordEFAProdDFADigraph A D
  let QD := D.numStates + 1
  let QP := Q * QD
  have hprod_lt : ∀ e ∈ prod.2.2.2, e.1 < QP ∧ e.2.1 < QP := by
    intro e he
    simp only [prod, wordEFAProdDFADigraph_edges, List.mem_flatMap] at he
    rcases he with ⟨e₀, _, hif⟩
    split_ifs at hif with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [List.mem_map, List.mem_range] at hif
      rcases hif with ⟨d, hd, rfl⟩
      have h1 : (e₀.1 + 1) * QD ≤ Q * QD := Nat.mul_le_mul_right QD hcond.1.1
      have h2 : (e₀.2.2.1 + 1) * QD ≤ Q * QD := Nat.mul_le_mul_right QD hcond.2
      rw [Nat.add_mul, Nat.one_mul] at h1 h2
      have hlk := D.lookupStep_lt d e₀.2.1
      dsimp only [Q, QD, QP] at h1 h2 ⊢
      exact ⟨by omega, by omega⟩
    · cases hif
  have hst0_lt : prod.2.1 < QP := by
    have h1 : (A.2.2.1 % Q + 1) * QD ≤ Q * QD :=
      Nat.mul_le_mul_right QD (Nat.mod_lt _ (Nat.succ_pos _))
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : D.start % (D.numStates + 1) < D.numStates + 1 :=
      Nat.mod_lt D.start (Nat.succ_pos D.numStates)
    rw [wordEFAProdDFADigraph_start]
    dsimp only [Q, QD, QP] at h1 ⊢; omega
  have hst0_eq : prod.2.1 % QP = B.start.val * QD + D.toDFA.start.val := by
    rw [Nat.mod_eq_of_lt hst0_lt, wordEFAProdDFADigraph_start, FinDFA.toDFA_start]
    dsimp only [QD, Q]
    rw [hstart]
  have hprod_walk_iff : (∃ qf ∈ prod.2.2.1, qf < QP ∧
        ∃ w, WordWalk prod.2.2.2 (prod.2.1 % QP) qf w ∧ dyckStackRun symm (some []) w = some []) ↔
      ∃ w : List (Fin A.2.1), w ∈ B.language ∧ w ∉ B.langBounded c := by
    have hfwd : ∀ {p q : ℕ} {w : List (ℕ × Bool)}, WordWalk prod.2.2.2 p q w →
        ∀ (q₁ q₂ : Fin Q) (d₁ d₂ : Fin QD),
          p = q₁.val * QD + d₁.val → q = q₂.val * QD + d₂.val →
          ∃ (u : List (Fin A.2.1)) (k : ℕ),
            D.toDFA.evalFrom d₁ u = d₂ ∧
            B.Run (q₁, u, 1) (q₂, [], evalW w) k ∧
            (∀ s ∈ w, ∃ e ∈ edges, s ∈ e.2.2.2) := by
      intro p q w hww
      induction hww with
      | nil p =>
        intro q₁ q₂ d₁ d₂ hp hq
        have h1 : QD * q₁.val + d₁.val = QD * q₂.val + d₂.val := by
          rw [Nat.mul_comm QD q₁.val, Nat.mul_comm QD q₂.val]; exact hp.symm.trans hq
        have hQD : 0 < QD := Nat.succ_pos _
        have hdiv := congrArg (· / QD) h1
        have hmod := congrArg (· % QD) h1
        rw [Nat.mul_add_div hQD, Nat.mul_add_div hQD, Nat.div_eq_of_lt d₁.isLt,
          Nat.div_eq_of_lt d₂.isLt, add_zero, add_zero] at hdiv
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt d₁.isLt,
          Nat.mod_eq_of_lt d₂.isLt] at hmod
        have hqe : q₁ = q₂ := Fin.ext hdiv
        have hde : d₁ = d₂ := Fin.ext hmod
        subst hqe; subst hde
        exact ⟨[], 0, rfl, by simpa [heval_nil] using EFA.Run.refl _, fun _ h ↦ by cases h⟩
      | @cons p p' q w₁ w₂ he hrest ih =>
        intro q₁ q₂ d₁ d₂ hp hq
        simp only [prod, wordEFAProdDFADigraph_edges, List.mem_flatMap] at he
        rcases he with ⟨e₀, he₀_mem, hif⟩
        split_ifs at hif with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hif
          rcases hif with ⟨d, hd, hp_eq, hp'_eq, hw₁_eq⟩
          subst hw₁_eq
          have h1 : QD * q₁.val + d₁.val = QD * e₀.1 + d := by
            rw [Nat.mul_comm QD q₁.val, Nat.mul_comm QD e₀.1]; exact hp.symm.trans hp_eq.symm
          have hQD : 0 < QD := Nat.succ_pos _
          have hdiv := congrArg (· / QD) h1
          have hmod := congrArg (· % QD) h1
          rw [Nat.mul_add_div hQD, Nat.mul_add_div hQD, Nat.div_eq_of_lt d₁.isLt,
            Nat.div_eq_of_lt hd, add_zero, add_zero] at hdiv
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt d₁.isLt,
            Nat.mod_eq_of_lt hd] at hmod
          subst hmod
          let a : Fin A.2.1 := ⟨e₀.2.1, hcond.1.2⟩
          let q' : Fin Q := ⟨e₀.2.2.1, hcond.2⟩
          let d' : Fin QD := D.toDFA.step d₁ a
          have hp'_eq' : p' = q'.val * QD + d'.val := by rw [← hp'_eq]; rfl
          rcases ih q' q₂ d' d₂ hp'_eq' hq with ⟨u, k, hev, hrun, hsub⟩
          have htr : (q', evalW e₀.2.2.2) ∈ B.trans q₁ a :=
            (htrans q₁ q' a _).mpr ⟨e₀, he₀_mem, hdiv.symm, rfl, rfl, rfl⟩
          have hrun' := hrun.mul_left (evalW e₀.2.2.2)
          rw [mul_one, ← heval_app] at hrun'
          classical
          refine ⟨a :: u, if evalW e₀.2.2.2 = 1 then k else k + 1,
            ?_, ?_, fun s hs ↦ ?_⟩
          · exact (DFA.evalFrom_cons D.toDFA d₁ a u).trans hev
          · by_cases h1e : evalW e₀.2.2.2 = 1
            · simp only [h1e, ↓reduceIte]
              rw [h1e] at hrun'
              exact EFA.Run.reg (h1e ▸ htr) hrun'
            · simp only [h1e, ↓reduceIte]
              rw [← one_mul (evalW e₀.2.2.2)] at hrun'
              exact EFA.Run.nonreg h1e htr hrun'
          · rcases List.mem_append.mp hs with hs1 | hs2
            · exact ⟨e₀, he₀_mem, hs1⟩
            · exact hsub s hs2
        · cases hif
    have hbwd : ∀ (u : List (Fin A.2.1)) (q₁ q₂ : Fin Q) (d₁ : Fin QD) (m₁ m₂ : M) (k : ℕ),
        B.Run (q₁, u, m₁) (q₂, [], m₂) k →
        ∃ w : List (ℕ × Bool),
          m₂ = m₁ * evalW w ∧
          (∀ s ∈ w, ∃ e ∈ edges, s ∈ e.2.2.2) ∧
          WordWalk prod.2.2.2 (q₁.val * QD + d₁.val)
            (q₂.val * QD + (D.toDFA.evalFrom d₁ u).val) w := by
      intro u
      induction u with
      | nil =>
        intro q₁ q₂ d₁ m₁ m₂ k hrun
        rcases hrun.inv_nil with ⟨rfl, rfl, rfl⟩
        exact ⟨[], by simp [heval_nil], (fun _ h ↦ by cases h), WordWalk.nil _⟩
      | cons a us ih =>
        intro q₁ q₂ d₁ m₁ m₂ k hrun
        have hstep : ∃ q' r k', (q', r) ∈ B.trans q₁ a ∧
            B.Run (q', us, m₁ * r) (q₂, [], m₂) k' := by
          rcases hrun.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', r, k', _, _, htr, hrest⟩
          · exact ⟨q', 1, k, htr, by simpa using hrest⟩
          · exact ⟨q', r, k', htr, hrest⟩
        rcases hstep with ⟨q', r, k', htr, hrest⟩
        rcases (htrans q₁ q' a r).mp htr with ⟨e₀, he₀_mem, hq1, ha, hq', heval⟩
        rcases ih q' q₂ (D.toDFA.step d₁ a) (m₁ * r) m₂ k' hrest with ⟨w₂, hm₂, hsub₂, hww⟩
        have he_prod : (q₁.val * QD + d₁.val,
            q'.val * QD + (D.toDFA.step d₁ a).val, e₀.2.2.2) ∈ prod.2.2.2 := by
          simp only [prod, wordEFAProdDFADigraph_edges, List.mem_flatMap]
          refine ⟨e₀, he₀_mem, ?_⟩
          simp only [Q, hq1, ha, hq', q₁.isLt, a.isLt, q'.isLt, decide_true, Bool.and_self,
            ↓reduceIte, List.mem_map, List.mem_range]
          exact ⟨d₁.val, d₁.isLt, by simp [QD]; rfl⟩
        refine ⟨e₀.2.2.2 ++ w₂, ?_, fun s hs ↦ ?_, ?_⟩
        · rw [hm₂, heval_app, heval, mul_assoc]
        · rcases List.mem_append.mp hs with hs1 | hs2
          · exact ⟨e₀, he₀_mem, hs1⟩
          · exact hsub₂ s hs2
        · convert WordWalk.cons he_prod hww using 2
          exact congrArg Fin.val (DFA.evalFrom_cons D.toDFA d₁ a us).symm
    constructor
    · rintro ⟨qf, hqf_acc, _, w, hww, hst⟩
      simp only [prod, wordEFAProdDFADigraph_acc, List.mem_flatMap, List.mem_filter, List.mem_map,
        decide_eq_true_eq] at hqf_acc
      rcases hqf_acc with ⟨qB, ⟨hqB_acc, hqB_lt⟩, dF, ⟨hdF_acc, hdF_lt⟩, rfl⟩
      rcases hfwd hww B.start ⟨qB, hqB_lt⟩ D.toDFA.start ⟨dF, hdF_lt⟩ hst0_eq rfl with
        ⟨u, k, hev, hrun, hsub⟩
      have hw1 : evalW w = 1 := (h1_iff w hsub).mp hst
      rw [hw1] at hrun
      refine ⟨u, (B.mem_language_iff u).mpr ⟨⟨qB, hqB_lt⟩, (hacc _).mpr hqB_acc, k, hrun⟩, ?_⟩
      change u ∈ (B.langBounded c)ᶜ
      rw [← hD_acc]
      change D.toDFA.evalFrom D.toDFA.start u ∈ D.toDFA.accept
      rw [hev]; exact hdF_acc
    · rintro ⟨u, huB, huC⟩
      have huD : u ∈ D.toDFA.accepts := by rw [hD_acc]; exact huC
      have huD' : D.toDFA.evalFrom D.toDFA.start u ∈ D.toDFA.accept :=
        (DFA.mem_accepts (M := D.toDFA) (x := u)).mp huD
      rcases (B.mem_language_iff u).mp huB with ⟨qB, hqB, k, hrun⟩
      rcases hbwd u B.start qB D.toDFA.start 1 1 k hrun with ⟨w, hw1, hsub, hww⟩
      rw [one_mul] at hw1
      have hst : dyckStackRun symm (some []) w = some [] := (h1_iff w hsub).mpr hw1.symm
      let dF := D.toDFA.evalFrom D.toDFA.start u
      have hqf_lt : qB.val * QD + dF.val < QP := by
        have h1 : (qB.val + 1) * QD ≤ Q * QD := Nat.mul_le_mul_right QD qB.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; have := dF.isLt; omega
      refine ⟨qB.val * QD + dF.val, ?_, hqf_lt, w, by rwa [hst0_eq], hst⟩
      simp only [prod, wordEFAProdDFADigraph_acc, List.mem_flatMap, List.mem_filter, List.mem_map,
        decide_eq_true_eq]
      exact ⟨qB.val, ⟨(hacc qB).mp hqB, qB.isLt⟩, dF.val, ⟨huD', dF.isLt⟩, rfl⟩
  have hN_pos : 0 < QP + prod.2.2.2.length * maxEdgeWordLen prod.2.2.2 := by
    have : 0 < QP := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
  have hdec : decWordEFAGmcLe symm A c = true ↔
      ¬ ∃ w : List (Fin A.2.1), w ∈ B.language ∧ w ∉ B.langBounded c := by
    rw [decWordEFAGmcLe_eq]
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, finCFGNonempty_eq_true_iff]
    change ¬ (dyckGraphCFG symm (QP + prod.2.2.2.length * maxEdgeWordLen prod.2.2.2) prod.2.1
        prod.2.2.1 (subdivWordEdges QP prod.2.2.2)).toCFG.language.Nonempty ↔ _
    rw [dyckGraphCFG_nonempty_iff symm _ _ hN_pos _ _ (subdivWordEdges_lt QP prod.2.2.2)]
    apply not_congr
    rw [← hprod_walk_iff]
    have hst_mod : prod.2.1 % (QP + prod.2.2.2.length * maxEdgeWordLen prod.2.2.2) =
        prod.2.1 % QP := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hst0_lt]
    have hacc_lt : ∀ qf ∈ prod.2.2.1, qf < QP := by
      intro qf hqf
      simp only [prod, wordEFAProdDFADigraph_acc, List.mem_flatMap, List.mem_filter, List.mem_map,
        decide_eq_true_eq] at hqf
      rcases hqf with ⟨qB, ⟨_, hqB⟩, dF, ⟨_, hdF⟩, rfl⟩
      have h1 : (qB + 1) * QD ≤ Q * QD := Nat.mul_le_mul_right QD hqB
      rw [Nat.add_mul, Nat.one_mul] at h1
      dsimp only [Q, QD, QP] at h1 ⊢
      omega
    constructor
    · rintro ⟨qf, hqf, _, w, hdw, hst⟩
      have hqfQ := hacc_lt qf hqf
      rw [hst_mod] at hdw
      exact ⟨qf, hqf, hqfQ, w,
        (subdivWordEdges_walk_iff QP prod.2.2.2 hprod_lt
          (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) hqfQ w).mp hdw, hst⟩
    · rintro ⟨qf, hqf, hqfQ, w, hww, hst⟩
      refine ⟨qf, hqf, by omega, w, ?_, hst⟩
      rw [hst_mod]
      exact (subdivWordEdges_walk_iff QP prod.2.2.2 hprod_lt
        (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) hqfQ w).mpr hww
  rw [hdec]
  constructor
  · intro hne n
    rw [B.gmc_le_iff]
    intro w _
    by_cases hw : w ∈ B.language
    · by_contra hgt
      apply hne
      refine ⟨w, hw, fun hb ↦ hgt ?_⟩
      rcases (B.mem_langBounded_iff c w).mp hb with ⟨f, hf, k, hk, hr⟩
      exact le_trans (B.gmcWord_le_of_run hf hr) hk
    · rw [B.gmcWord_eq_zero_of_not_mem hw]; exact Nat.zero_le c
  · rintro hall ⟨w, hwB, hwC⟩
    apply hwC
    rw [B.mem_langBounded_iff]
    rcases B.exists_run_gmcWord hwB with ⟨f, hf, hr⟩
    exact ⟨f, hf, B.gmcWord w, (B.gmc_le_iff w.length c).mp (hall w.length) w rfl, hr⟩

/-- Semantic correctness of `decWordEFAGmcLe true` for `FinFreeGroupEFA`. -/
theorem decFreeGroupGmcLe_eq_true_iff (A : FinFreeGroupEFA) (c : ℕ) :
    decWordEFAGmcLe true A.toRawWordEFA c = true ↔ ∀ n, A.toEFA.gmc n ≤ c := by
  have hvalid : ∀ e ∈ A.toRawWordEFA.2.2.2.2,
      e.1 < A.toRawWordEFA.1 + 1 ∧ e.2.1 < A.toRawWordEFA.2.1 ∧
      e.2.2.1 < A.toRawWordEFA.1 + 1 := by
    intro e he
    simp only [FinFreeGroupEFA.toRawWordEFA, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at he
    exact ⟨he.2.1.1.1, he.2.1.1.2, he.2.1.2⟩
  have hrank : ∀ e ∈ A.toRawWordEFA.2.2.2.2, ∀ p ∈ e.2.2.2, p.1 < A.rank := by
    intro e he p hp
    simp only [FinFreeGroupEFA.toRawWordEFA, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at he
    exact he.2.2 p hp
  have htr_iff : ∀ (q q' : Fin (A.numStates + 1)) (a : Fin A.numAlpha)
      (m : FreeGroup (Fin A.rank)),
      (q', m) ∈ A.toEFA.trans q a ↔
        ∃ e ∈ A.toRawWordEFA.2.2.2.2,
          e.1 = q.val ∧ e.2.1 = a.val ∧ e.2.2.1 = q'.val ∧
          fgLiftWord (k := A.rank) e.2.2.2 = m := by
    intro q q' a m
    dsimp only [FinFreeGroupEFA.toEFA]
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, hq, ha⟩, hsome⟩
      split_ifs at hsome with hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      exact ⟨e, he, hq, ha, congrArg Fin.val hsome.1, hsome.2⟩
    · rintro ⟨e, he, hq, ha, hq', hm⟩
      refine ⟨e, ⟨he, hq, ha⟩, ?_⟩
      have hlt : e.2.2.1 < A.numStates + 1 := hq' ▸ q'.isLt
      simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext hq', hm⟩
  exact efa_run_monoid_iff_wordEFA true (fgLiftWord (k := A.rank)) fgLiftWord_nil
    fgLiftWord_append A.toRawWordEFA hvalid
    (fun w hsub ↦ dyckStackRun_true_iff_freeGroup w fun p hp ↦ by
      rcases hsub p hp with ⟨e, he, hpe⟩; exact hrank e he p hpe)
    A.toEFA rfl (fun _ ↦ Iff.rfl) htr_iff c

/-- Semantic correctness of `decWordEFAGmcLe false` for `FinPolycyclicEFA`. -/
theorem decPolycyclicGmcLe_eq_true_iff (A : FinPolycyclicEFA) (c : ℕ) :
    decWordEFAGmcLe false A.toRawWordEFA c = true ↔ ∀ n, A.toEFA.gmc n ≤ c := by
  classical
  let B0 : EFA (Fin (A.numStates + 1)) (Fin A.numAlpha) (PolycyclicMonoid A.rank) :=
    { start := A.toEFA.start
      accept := A.toEFA.accept
      trans := fun q a ↦ (A.toEFA.trans q a).filter fun p ↦ p.2 ≠ 0 }
  have h1ne0 : (1 : PolycyclicMonoid A.rank) ≠ 0 := by
    rw [PolycyclicMonoid.one_eq_elem_nil, PolycyclicMonoid.zero_eq_zero]; intro h; cases h
  have hrun_eq : ∀ (q₁ q₂ : Fin (A.numStates + 1)) (w : List (Fin A.numAlpha))
      (m₁ m₂ : PolycyclicMonoid A.rank) (k : ℕ), m₂ ≠ 0 →
      (A.toEFA.Run (q₁, w, m₁) (q₂, [], m₂) k ↔ B0.Run (q₁, w, m₁) (q₂, [], m₂) k) := by
    have hmul_zero_stay : ∀ (q₁ q₂ : Fin (A.numStates + 1)) (w : List (Fin A.numAlpha))
        (m₂ : PolycyclicMonoid A.rank) (k : ℕ),
        A.toEFA.Run (q₁, w, 0) (q₂, [], m₂) k → m₂ = 0 := by
      intro q₁ q₂ w
      induction w generalizing q₁ with
      | nil => intro m₂ k hr; exact (hr.inv_nil).2.1.symm
      | cons a ws ih =>
        intro m₂ k hr
        rcases hr.inv_cons with ⟨q', _, hrest⟩ | ⟨q', r, k', _, _, _, hrest⟩
        · exact ih q' m₂ k hrest
        · rw [zero_mul] at hrest; exact ih q' m₂ k' hrest
    intro q₁ q₂ w
    induction w generalizing q₁ with
    | nil =>
      intro m₁ m₂ k _
      constructor
      · intro hr; rcases hr.inv_nil with ⟨rfl, rfl, rfl⟩; exact .refl _
      · intro hr; rcases hr.inv_nil with ⟨rfl, rfl, rfl⟩; exact .refl _
    | cons a ws ih =>
      intro m₁ m₂ k hm₂
      constructor
      · intro hr
        rcases hr.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', r, k', rfl, hr1, htr, hrest⟩
        · have htr0 : (q', (1 : PolycyclicMonoid A.rank)) ∈ B0.trans q₁ a := by
            classical simp only [B0, Finset.mem_filter]; exact ⟨htr, h1ne0⟩
          exact EFA.Run.reg htr0 ((ih q' m₁ m₂ k hm₂).mp hrest)
        · have hr0 : r ≠ 0 := by
            intro h0; subst h0; rw [mul_zero] at hrest
            exact hm₂ (hmul_zero_stay q' q₂ ws m₂ k' hrest)
          have htr0 : (q', r) ∈ B0.trans q₁ a := by
            classical simp only [B0, Finset.mem_filter]; exact ⟨htr, hr0⟩
          exact EFA.Run.nonreg hr1 htr0 ((ih q' (m₁ * r) m₂ k' hm₂).mp hrest)
      · intro hr
        rcases hr.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', r, k', rfl, hr1, htr, hrest⟩
        · have htrA : (q', (1 : PolycyclicMonoid A.rank)) ∈ A.toEFA.trans q₁ a := by
            classical simp only [B0, Finset.mem_filter] at htr; exact htr.1
          exact EFA.Run.reg htrA ((ih q' m₁ m₂ k hm₂).mpr hrest)
        · have htrA : (q', r) ∈ A.toEFA.trans q₁ a := by
            classical simp only [B0, Finset.mem_filter] at htr; exact htr.1
          exact EFA.Run.nonreg hr1 htrA ((ih q' (m₁ * r) m₂ k' hm₂).mpr hrest)
  have hgmc_iff : (∀ n, A.toEFA.gmc n ≤ c) ↔ ∀ n, B0.gmc n ≤ c := by
    have hword_le : ∀ w, A.toEFA.gmcWord w ≤ c ↔ B0.gmcWord w ≤ c := fun w ↦ by
      have hlang : w ∈ A.toEFA.language ↔ w ∈ B0.language := by
        rw [A.toEFA.mem_language_iff, B0.mem_language_iff]
        exact exists_congr fun f ↦ and_congr Iff.rfl
          (exists_congr fun k ↦ hrun_eq A.toEFA.start f w 1 1 k h1ne0)
      by_cases hw : w ∈ A.toEFA.language
      · have hwB : w ∈ B0.language := hlang.mp hw
        constructor
        · intro hle
          rcases A.toEFA.exists_run_gmcWord hw with ⟨f, hf, hr⟩
          exact le_trans (B0.gmcWord_le_of_run hf ((hrun_eq _ f w 1 1 _ h1ne0).mp hr)) hle
        · intro hle
          rcases B0.exists_run_gmcWord hwB with ⟨f, hf, hr⟩
          exact le_trans (A.toEFA.gmcWord_le_of_run hf ((hrun_eq _ f w 1 1 _ h1ne0).mpr hr)) hle
      · have hwB : w ∉ B0.language := fun h ↦ hw (hlang.mpr h)
        rw [A.toEFA.gmcWord_eq_zero_of_not_mem hw, B0.gmcWord_eq_zero_of_not_mem hwB]
    exact forall_congr' fun n ↦ by
      rw [A.toEFA.gmc_le_iff, B0.gmc_le_iff]
      exact forall_congr' fun w ↦ imp_congr_right fun _ ↦ hword_le w
  have hvalid : ∀ e ∈ A.toRawWordEFA.2.2.2.2,
      e.1 < A.toRawWordEFA.1 + 1 ∧ e.2.1 < A.toRawWordEFA.2.1 ∧
      e.2.2.1 < A.toRawWordEFA.1 + 1 := by
    intro e he
    simp only [FinPolycyclicEFA.toRawWordEFA, List.mem_flatMap] at he
    rcases he with ⟨e₀, _, hbody⟩
    cases ho : e₀.2.2.2 with
    | none => rw [ho] at hbody; cases hbody
    | some uv =>
      simp only [ho] at hbody
      split_ifs at hbody with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [List.mem_singleton] at hbody; subst hbody
        exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2⟩
      · cases hbody
  have hrank : ∀ e ∈ A.toRawWordEFA.2.2.2.2, ∀ p ∈ e.2.2.2, p.1 < A.rank := by
    intro e he p hp
    simp only [FinPolycyclicEFA.toRawWordEFA, List.mem_flatMap] at he
    rcases he with ⟨e₀, _, hbody⟩
    cases ho : e₀.2.2.2 with
    | none => rw [ho] at hbody; cases hbody
    | some uv =>
      simp only [ho] at hbody
      split_ifs at hbody with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        simp only [List.mem_singleton] at hbody; subst hbody
        simp only [List.mem_append, List.mem_map, List.mem_reverse] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact hc.1.2 x hx
        · exact hc.2 x hx
      · cases hbody
  have htr_iff : ∀ (q q' : Fin (A.numStates + 1)) (a : Fin A.numAlpha)
      (m : PolycyclicMonoid A.rank),
      (q', m) ∈ B0.trans q a ↔
        ∃ e ∈ A.toRawWordEFA.2.2.2.2,
          e.1 = q.val ∧ e.2.1 = a.val ∧ e.2.2.1 = q'.val ∧
          polyLiftWord (k := A.rank) e.2.2.2 = m := by
    intro q q' a m
    dsimp only [B0, FinPolycyclicEFA.toEFA]
    simp only [Finset.mem_filter, List.mem_toFinset,
      List.mem_filterMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      FinPolycyclicEFA.toRawWordEFA, List.mem_flatMap]
    constructor
    · rintro ⟨⟨e₀, ⟨he₀, ⟨hq, ha⟩, hq'⟩, hsome⟩, hm0⟩
      simp only [hq', ↓reduceDIte] at hsome
      cases ho : e₀.2.2.2 with
      | none =>
        simp only [ho, Option.some.injEq, Prod.mk.injEq] at hsome
        rw [← hsome.2, ← PolycyclicMonoid.zero_eq_zero] at hm0
        exact absurd rfl hm0
      | some uv =>
        simp only [ho] at hsome
        split_ifs at hsome with huv
        simp only [List.all_eq_true, decide_eq_true_eq] at huv
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        refine ⟨(e₀.1, e₀.2.1, e₀.2.2.1, uv.1.map (·, false) ++ uv.2.reverse.map (·, true)),
          ⟨e₀, he₀, ?_⟩, hq, ha, congrArg Fin.val hsome.1, ?_⟩
        · simp only [ho]
          split_ifs with hcond
          · exact List.mem_singleton.mpr rfl
          · exact absurd ⟨⟨⟨⟨hq ▸ q.isLt, ha ▸ a.isLt⟩, hq'⟩,
              List.all_eq_true.mpr (fun x hx ↦ decide_eq_true (huv.1 x hx))⟩,
              List.all_eq_true.mpr (fun x hx ↦ decide_eq_true (huv.2 x hx))⟩ hcond
        · rw [polyLiftWord_encodeElem uv.1 uv.2 huv.1 huv.2, hsome.2]
    · rintro ⟨e, ⟨e₀, he₀, hbody⟩, hq, ha, hq', rfl⟩
      cases ho : e₀.2.2.2 with
      | none => rw [ho] at hbody; cases hbody
      | some uv =>
        simp only [ho] at hbody
        split_ifs at hbody with hc
        · simp only [decide_eq_true_eq, List.all_eq_true] at hc
          simp only [List.mem_singleton] at hbody; subst hbody
          rw [polyLiftWord_encodeElem uv.1 uv.2 hc.1.2 hc.2]
          refine ⟨⟨e₀, ⟨he₀, ⟨hq, ha⟩, hc.1.1.2⟩, ?_⟩, fun h ↦ by
            rw [PolycyclicMonoid.zero_eq_zero] at h; cases h⟩
          simp only [hc.1.1.2, ↓reduceDIte, ho]
          split_ifs with huv
          · simp only [Option.some.injEq, Prod.mk.injEq]
            exact ⟨Fin.ext hq', trivial⟩
          · exact absurd ⟨List.all_eq_true.mpr (fun x hx ↦ decide_eq_true (hc.1.2 x hx)),
              List.all_eq_true.mpr (fun x hx ↦ decide_eq_true (hc.2 x hx))⟩ huv
        · cases hbody
  exact (efa_run_monoid_iff_wordEFA false (polyLiftWord (k := A.rank)) polyLiftWord_nil
    polyLiftWord_append A.toRawWordEFA hvalid
    (fun w hsub ↦ dyckStackRun_false_iff_poly w fun p hp ↦ by
      rcases hsub p hp with ⟨e, he, hpe⟩; exact hrank e he p hpe)
    B0 rfl (fun _ ↦ Iff.rfl) htr_iff c).trans hgmc_iff.symm

/-! ### Primitive recursiveness of converters and Theorem (`main.tex:414-416`) -/

private lemma primrec_fgFilterTrans :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ × List (ℕ × Bool)) ↦
      p.2.filter fun e ↦
        decide (e.1 < p.1.1.1) && decide (e.2.1 < p.1.1.2) &&
        decide (e.2.2.1 < p.1.1.1) && e.2.2.2.all fun x ↦ decide (x.1 < p.1.2)) := by
  have hsym : PrimrecRel (fun (x : ℕ × Bool) (rk : ℕ) ↦ x.1 < rk) :=
    PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hrel : PrimrecRel (fun (e : ℕ × ℕ × ℕ × List (ℕ × Bool)) (q : (ℕ × ℕ) × ℕ) ↦
      ((e.1 < q.1.1 ∧ e.2.1 < q.1.2) ∧ e.2.2.1 < q.1.1) ∧ ∀ x ∈ e.2.2.2, x.1 < q.2) :=
    (((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).and
        (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).and
      (Primrec.nat_lt.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))).and
    ((PrimrecRel.forall_mem_list hsym).comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd))
  exact ((PrimrecRel.listFilter hrel).comp Primrec.snd Primrec.fst).of_eq fun p ↦ by
    congr 1; funext e
    by_cases h1 : ((e.1 < p.1.1.1 ∧ e.2.1 < p.1.1.2) ∧ e.2.2.1 < p.1.1.1) ∧
        ∀ x ∈ e.2.2.2, x.1 < p.1.2
    · rw [decide_eq_true h1, eq_comm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨h1.1.1.1, h1.1.1.2⟩, h1.1.2⟩, fun x hx ↦ decide_eq_true (h1.2 x hx)⟩
    · rw [decide_eq_false h1, eq_comm, Bool.eq_false_iff]
      intro hb; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
      exact h1 hb

private lemma primrec_freeGroupToRawWordEFA : Primrec FinFreeGroupEFA.toRawWordEFA := by
  let T := ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × List (ℕ × Bool))
  have hraw : Primrec (fun t : T ↦
      (FinFreeGroupEFA.equivTuple.symm t).toRawWordEFA) := by
    have hQ : Primrec (fun t : T ↦ t.1 + 1) := Primrec.succ.comp Primrec.fst
    have hA : Primrec (fun t : T ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hR : Primrec (fun t : T ↦ t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hst : Primrec (fun t : T ↦ t.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hacc : Primrec (fun t : T ↦ t.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have htr : Primrec (fun t : T ↦ t.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hfilt : Primrec (fun t : T ↦ (FinFreeGroupEFA.equivTuple.symm t).toRawWordEFA.2.2.2.2) :=
      (primrec_fgFilterTrans.comp (((hQ.pair hA).pair hR).pair htr)).of_eq fun _ ↦ rfl
    exact (Primrec.fst.pair (hA.pair (hst.pair (hacc.pair hfilt)))).of_eq fun _ ↦ rfl
  exact (hraw.comp (Primrec.of_equiv (e := FinFreeGroupEFA.equivTuple))).of_eq fun _ ↦ rfl

private lemma primrec_polycyclicToRawWordEFA : Primrec FinPolycyclicEFA.toRawWordEFA := by
  let T := ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × Option (List ℕ × List ℕ))
  have hraw : Primrec (fun t : T ↦
      (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1,
        t.2.2.2.2.2.flatMap fun e ↦
          match e.2.2.2 with
          | none => []
          | some uv =>
            if decide (e.1 < t.1 + 1) && decide (e.2.1 < t.2.1) &&
                decide (e.2.2.1 < t.1 + 1) &&
                uv.1.all (fun x ↦ decide (x < t.2.2.1)) &&
                uv.2.all (fun x ↦ decide (x < t.2.2.1)) then
              [(e.1, e.2.1, e.2.2.1, uv.1.map (·, false) ++ uv.2.reverse.map (·, true))]
            else [])) := by
    have hQ : Primrec (fun t : T ↦ t.1 + 1) := Primrec.succ.comp Primrec.fst
    have hA : Primrec (fun t : T ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hR : Primrec (fun t : T ↦ t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hst : Primrec (fun t : T ↦ t.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hacc : Primrec (fun t : T ↦ t.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have htr : Primrec (fun t : T ↦ t.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    let U := (T × (ℕ × ℕ × ℕ × Option (List ℕ × List ℕ))) × (List ℕ × List ℕ)
    have hcond : PrimrecPred (fun u : U ↦
        (((u.1.2.1 < u.1.1.1 + 1 ∧ u.1.2.2.1 < u.1.1.2.1) ∧ u.1.2.2.2.1 < u.1.1.1 + 1) ∧
          ∀ x ∈ u.2.1, x < u.1.1.2.2.1) ∧ ∀ x ∈ u.2.2, x < u.1.1.2.2.1) :=
      ((((Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (hQ.comp (Primrec.fst.comp Primrec.fst))).and
          (Primrec.nat_lt.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (hA.comp (Primrec.fst.comp Primrec.fst)))).and
        (Primrec.nat_lt.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          (hQ.comp (Primrec.fst.comp Primrec.fst)))).and
        ((PrimrecRel.forall_mem_list (Primrec.nat_lt : PrimrecRel (· < ·))).comp
          (Primrec.fst.comp Primrec.snd) (hR.comp (Primrec.fst.comp Primrec.fst)))).and
      ((PrimrecRel.forall_mem_list (Primrec.nat_lt : PrimrecRel (· < ·))).comp
        (Primrec.snd.comp Primrec.snd) (hR.comp (Primrec.fst.comp Primrec.fst)))
    have hword : Primrec (fun u : U ↦
        u.2.1.map (·, false) ++ u.2.2.reverse.map (·, true)) :=
      Primrec.list_append.comp
        (Primrec.list_map (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.pair (Primrec.const false)).to₂)
        (Primrec.list_map (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.pair (Primrec.const true)).to₂)
    have hsing : Primrec (fun u : U ↦
        [(u.1.2.1, u.1.2.2.1, u.1.2.2.2.1,
          u.2.1.map (·, false) ++ u.2.2.reverse.map (·, true))]) :=
      Primrec.list_cons.comp
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            ((Primrec.fst.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
              hword)))
        (Primrec.const [])
    have hbody : Primrec₂ (fun (t : T) (e : ℕ × ℕ × ℕ × Option (List ℕ × List ℕ)) ↦
        match e.2.2.2 with
        | none => []
        | some uv =>
          if decide (e.1 < t.1 + 1) && decide (e.2.1 < t.2.1) &&
              decide (e.2.2.1 < t.1 + 1) &&
              uv.1.all (fun x ↦ decide (x < t.2.2.1)) &&
              uv.2.all (fun x ↦ decide (x < t.2.2.1)) then
            [(e.1, e.2.1, e.2.2.1, uv.1.map (·, false) ++ uv.2.reverse.map (·, true))]
          else []) := by
      refine (Primrec.option_casesOn
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const [])
        (Primrec.ite hcond hsing (Primrec.const [])).to₂).to₂.of_eq fun t e ↦ ?_
      cases ho : e.2.2.2 with
      | none => rfl
      | some uv =>
        dsimp only []
        by_cases h1 : (((e.1 < t.1 + 1 ∧ e.2.1 < t.2.1) ∧ e.2.2.1 < t.1 + 1) ∧
            ∀ x ∈ uv.1, x < t.2.2.1) ∧ ∀ x ∈ uv.2, x < t.2.2.1
        · have hb : (decide (e.1 < t.1 + 1) && decide (e.2.1 < t.2.1) &&
              decide (e.2.2.1 < t.1 + 1) &&
              uv.1.all (fun x ↦ decide (x < t.2.2.1)) &&
              uv.2.all (fun x ↦ decide (x < t.2.2.1))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]; exact h1
          rw [hb, ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · have hb : (decide (e.1 < t.1 + 1) && decide (e.2.1 < t.2.1) &&
              decide (e.2.2.1 < t.1 + 1) &&
              uv.1.all (fun x ↦ decide (x < t.2.2.1)) &&
              uv.2.all (fun x ↦ decide (x < t.2.2.1))) = false := by
            rw [Bool.eq_false_iff]; intro hb'
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb'; exact h1 hb'
          rw [hb, ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    exact Primrec.fst.pair (hA.pair (hst.pair (hacc.pair (Primrec.list_flatMap htr hbody))))
  exact (hraw.comp (Primrec.of_equiv (e := FinPolycyclicEFA.equivTuple))).of_eq fun _ ↦ rfl

/-- **Theorem (`main.tex:414-416`, free-group case)**: For every EFA `A` over a free group
`FreeGroup (Fin k)` and every `c : ℕ`, the predicate `∀ n, A.toEFA.gmc n ≤ c` is primitive
recursive. -/
theorem FinFreeGroupEFA.primrecPred_gmc_le :
    PrimrecPred (fun p : FinFreeGroupEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) :=
  (Primrec.eq.comp
    ((primrec_decWordEFAGmcLe true).comp
      ((primrec_freeGroupToRawWordEFA.comp Primrec.fst).pair Primrec.snd))
    (Primrec.const true)).of_eq fun p ↦ decFreeGroupGmcLe_eq_true_iff p.1 p.2

/-- **Theorem (`main.tex:414-416`, free-group case)**: For every EFA `A` over a free group
`FreeGroup (Fin k)` and every `c : ℕ`, whether `∀ n, A.toEFA.gmc n ≤ c` is algorithmically
decidable. -/
theorem FinFreeGroupEFA.computablePred_gmc_le :
    ComputablePred (fun p : FinFreeGroupEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) := by
  rcases FinFreeGroupEFA.primrecPred_gmc_le with ⟨hdec, hpr⟩
  exact ⟨hdec, hpr.to_comp⟩

/-- **Theorem (`main.tex:414-416`, polycyclic-monoid case)**: For every EFA `A` over a polycyclic
monoid `PolycyclicMonoid k` and every `c : ℕ`, the predicate `∀ n, A.toEFA.gmc n ≤ c` is primitive
recursive. -/
theorem FinPolycyclicEFA.primrecPred_gmc_le :
    PrimrecPred (fun p : FinPolycyclicEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) :=
  (Primrec.eq.comp
    ((primrec_decWordEFAGmcLe false).comp
      ((primrec_polycyclicToRawWordEFA.comp Primrec.fst).pair Primrec.snd))
    (Primrec.const true)).of_eq fun p ↦ decPolycyclicGmcLe_eq_true_iff p.1 p.2

/-- **Theorem (`main.tex:414-416`, polycyclic-monoid case)**: For every EFA `A` over a polycyclic
monoid `PolycyclicMonoid k` and every `c : ℕ`, whether `∀ n, A.toEFA.gmc n ≤ c` is algorithmically
decidable. -/
theorem FinPolycyclicEFA.computablePred_gmc_le :
    ComputablePred (fun p : FinPolycyclicEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) := by
  rcases FinPolycyclicEFA.primrecPred_gmc_le with ⟨hdec, hpr⟩
  exact ⟨hdec, hpr.to_comp⟩

end Papers.arxiv_2309_02749
