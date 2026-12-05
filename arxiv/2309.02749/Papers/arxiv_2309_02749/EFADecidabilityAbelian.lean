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

public import Papers.arxiv_2309_02749.EFAAbelian
public import Papers.arxiv_2309_02749.EFADecidabilityAbelianEngine
public import Papers.arxiv_2309_02749.EFADyckPrimrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Section 4 (Part 6c): Decidability of `gmc_A(n) ≤ c` over Finitely Generated Abelian Groups

Formalization of the decidability theorem (`main.tex:437-439`) from Section 4 of Victor Mitrana
and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`): for every EFA `A` over a finitely generated abelian group and every `c : ℕ`,
it is algorithmically decidable whether `∀ n, A.gmc n ≤ c`.

## Main definitions

* `Papers.arxiv_2309_02749.AbelianGroupOf`: canonical finitely generated abelian group
  `(Fin r → Multiplicative ℤ) × Π j : Fin mods.length, Multiplicative (ZMod (mods[j] + 1))`.
* `Papers.arxiv_2309_02749.FinAbelianEFA`: effective finite EFA over `AbelianGroupOf`.
* `Papers.arxiv_2309_02749.decAbelianGmcLe`: primitive-recursive decider for
  `∀ n, A.toEFA.gmc n ≤ c`.

## Main results

* `decAbelianGmcLe_eq_true_iff`: semantic correctness of `decAbelianGmcLe`.
* `FinAbelianEFA.primrecPred_gmc_le`, `FinAbelianEFA.computablePred_gmc_le` (Theorem,
  `main.tex:437-439`): `∀ n, A.toEFA.gmc n ≤ c` is primitive recursive and hence decidable for
  every effective EFA over a finitely generated abelian group.
* `exists_finAbelianEFA_gmc_eq`: every finite-state EFA over an arbitrary finitely generated
  abelian group `[CommGroup G] [Group.FG G]` has the same `gmc` function as some
  `A : FinAbelianEFA`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Canonical finitely generated abelian group and `FinAbelianEFA` -/

/-- Transition edge `(q, a, q', zVec, tVec)` of an effective abelian EFA. -/
abbrev AbelianEdge := ℕ × ℕ × ℕ × List (Bool × ℕ) × List ℕ

/-- Flat tuple encoding of an effective finite EFA over a finitely generated abelian group. -/
abbrev RawAbelianEFA := ((ℕ × ℕ) × (ℕ × List ℕ)) × ((ℕ × List ℕ) × List AbelianEdge)

/-- Canonical finitely generated abelian group `ℤ^r × ∏ j, ZMod (mods[j] + 1)` written
multiplicatively. -/
abbrev AbelianGroupOf (r : ℕ) (mods : List ℕ) :=
  (Fin r → Multiplicative ℤ) × ((j : Fin mods.length) → Multiplicative (ZMod (mods[j.val] + 1)))

/-- Evaluate a `(zVec, tVec)` edge label as an element of `AbelianGroupOf r mods`. -/
@[expose] def evalAbelianElem (r : ℕ) (mods : List ℕ)
    (zv : List (Bool × ℕ)) (tv : List ℕ) : AbelianGroupOf r mods :=
  (fun k ↦ Multiplicative.ofAdd (zCoord zv k.val),
   fun j ↦ Multiplicative.ofAdd ((tv[j.val]?.getD 0 : ℕ) : ZMod (mods[j.val] + 1)))

/-- Effective finite EFA over a finitely generated abelian group (`main.tex:437-439`). -/
@[ext]
structure FinAbelianEFA where
  /-- Number of states minus `1` (states are `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Size of the input alphabet (`Fin numAlpha`). -/
  numAlpha : ℕ
  /-- Free rank `r` of the `ℤ^r` factor. -/
  freeRank : ℕ
  /-- Finite torsion moduli minus `1` (factor `j` has order `torsionMods[j] + 1`). -/
  torsionMods : List ℕ
  /-- Initial state (interpreted modulo `numStates + 1`). -/
  start : ℕ
  /-- Accepting state indices. -/
  accept : List ℕ
  /-- Transition list `(q, a, q', zVec, tVec)`. -/
  trans : List AbelianEdge

/-- Equivalence establishing `Primcodable FinAbelianEFA`. -/
@[expose] def FinAbelianEFA.equivTuple : FinAbelianEFA ≃ RawAbelianEFA where
  toFun A := (((A.numStates, A.numAlpha), (A.freeRank, A.torsionMods)),
    ((A.start, A.accept), A.trans))
  invFun t := ⟨t.1.1.1, t.1.1.2, t.1.2.1, t.1.2.2, t.2.1.1, t.2.1.2, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinAbelianEFA : Primcodable FinAbelianEFA :=
  Primcodable.ofEquiv _ FinAbelianEFA.equivTuple

/-- Extract valid transitions (with state and alphabet bounds checked) into a `RawAbelianEFA`. -/
@[expose] def FinAbelianEFA.toRawAbelianEFA (A : FinAbelianEFA) : RawAbelianEFA :=
  let validTrans := A.trans.filter fun e ↦
    decide (e.1 < A.numStates + 1) && decide (e.2.1 < A.numAlpha) &&
    decide (e.2.2.1 < A.numStates + 1)
  (((A.numStates, A.numAlpha), (A.freeRank, A.torsionMods)), ((A.start, A.accept), validTrans))

/-- Semantic `EFA` over `AbelianGroupOf A.freeRank A.torsionMods` denoted by `A`. -/
noncomputable def FinAbelianEFA.toEFA (A : FinAbelianEFA) :
    EFA (Fin (A.numStates + 1)) (Fin A.numAlpha) (AbelianGroupOf A.freeRank A.torsionMods) where
  start := ⟨A.start % (A.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept := { q | q.val ∈ A.accept }
  trans q a := by
    classical
    exact ((A.toRawAbelianEFA.2.2.filter fun e ↦
      decide (e.1 = q.val) && decide (e.2.1 = a.val)).filterMap fun e ↦
        if h : e.2.2.1 < A.numStates + 1 then
          some (⟨e.2.2.1, h⟩, evalAbelianElem A.freeRank A.torsionMods e.2.2.2.1 e.2.2.2.2)
        else none).toFinset

/-! ### Bounded-nonregular `FinENFA` and torsion-folded product digraph -/

/-- Test whether the product of edge weights along index sequence `seq` is the identity `1` in
`AbelianGroupOf r mods`. -/
@[expose] def abelianSeqIsOne (r : ℕ) (mods : List ℕ) (edges : List AbelianEdge)
    (seq : List ℕ) : Bool :=
  let freeOk := (List.range r).all fun k ↦
    let posS := (seq.map fun idx ↦
      match edges[idx]? with | some e => zCoordPos e.2.2.2.1 k | none => 0).sum
    let negS := (seq.map fun idx ↦
      match edges[idx]? with | some e => zCoordNeg e.2.2.2.1 k | none => 0).sum
    posS == negS
  let torOk := (List.range mods.length).all fun j ↦
    let sumT := (seq.map fun idx ↦
      match edges[idx]? with | some e => e.2.2.2.2[j]?.getD 0 | none => 0).sum
    sumT % (mods[j]?.getD 0 + 1) == 0
  freeOk && torOk

/-- Construct the `FinENFA` accepting `langBounded c` for a `RawAbelianEFA`. -/
@[expose] def abelianBoundedENFA (A : RawAbelianEFA) (c : ℕ) : FinENFA :=
  let Q := A.1.1.1 + 1
  let r := A.1.2.1
  let mods := A.1.2.2
  let edges := A.2.2
  let L := edges.length
  let seqs := allIdxSeqs L c
  let numSt := Q * ((L + 1) ^ (c + 1))
  let st0 := efaBState Q L (A.2.1.1 % Q) []
  let accs := (A.2.1.2.filter (· < Q)).flatMap fun qf ↦
    (seqs.filter fun seq ↦ abelianSeqIsOne r mods edges seq).map fun seq ↦
      efaBState Q L qf seq
  let cEdges := (List.range L).flatMap fun idx ↦
    match edges[idx]? with
    | none => []
    | some e =>
      if decide (e.1 < Q) && decide (e.2.1 < A.1.1.2) && decide (e.2.2.1 < Q) then
        if abelianSeqIsOne r mods edges [idx] then
          seqs.map fun seq ↦ (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 seq)
        else
          (seqs.filter fun seq ↦ seq.length < c).map fun seq ↦
            (efaBState Q L e.1 seq, e.2.1, efaBState Q L e.2.2.1 (idx :: seq))
      else []
  { numStates := numSt
    numAlpha := A.1.1.2
    starts := [st0]
    accepts := accs
    epsEdges := []
    charEdges := cEdges }

/-- Raw tuple version of the product digraph `(A × D)` with finite torsion folded into vertices. -/
@[expose] def abelianProdDigraphRaw (A : RawAbelianEFA)
    (D : ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) :
    ((ℕ × ℕ) × ℕ) × (List ℕ × List ZEdge) :=
  let Q := A.1.1.1 + 1
  let r := A.1.2.1
  let mods := A.1.2.2
  let QD := D.1 + 1
  let T := torsionProd mods
  let V := Q * QD * T
  let st0 := ((A.2.1.1 % Q) * QD + D.2.2.1 % QD) * T
  let acc := (A.2.1.2.filter (· < Q)).flatMap fun qB ↦
    (D.2.2.2.1.filter (· < QD)).map fun dF ↦ (qB * QD + dF) * T
  let zEdges := A.2.2.flatMap fun e ↦
    if decide (e.1 < Q) && decide (e.2.1 < A.1.1.2) && decide (e.2.2.1 < Q) then
      (List.range QD).flatMap fun d ↦
        (List.range T).map fun t ↦
          ((e.1 * QD + d) * T + t,
           (e.2.2.1 * QD + dfaLookupRaw D.1 D.2.2.2.2 d e.2.1) * T +
             torsionAdd mods t e.2.2.2.2,
           e.2.2.2.1)
    else []
  (((V, r), st0), (acc, zEdges))

/-- Primitive-recursive decider for `∀ n, A.toEFA.gmc n ≤ c` over `RawAbelianEFA`. -/
@[expose] def decAbelianGmcLe (A : RawAbelianEFA) (c : ℕ) : Bool :=
  let E := abelianBoundedENFA A c
  let D := finDFACompl (finENFAToDFA E)
  let G := abelianProdDigraphRaw A (FinDFA.equivTuple D)
  !hasZeroWeightWalk G.1.1.1 G.1.1.2 G.1.2 G.2.1 G.2.2

/-! ### Semantic correctness of `decAbelianGmcLe` -/

private lemma abelianSeqIsOne_iff (r : ℕ) (mods : List ℕ) (edges : List AbelianEdge)
    (seq : List ℕ) (_hseq : ∀ idx ∈ seq, idx < edges.length) :
    abelianSeqIsOne r mods edges seq = true ↔
      (seq.map fun idx ↦
        match edges[idx]? with
        | some (e : AbelianEdge) => evalAbelianElem r mods e.2.2.2.1 e.2.2.2.2
        | none => (1 : AbelianGroupOf r mods)).prod = 1 := by
  have hfst : ∀ (l : List ℕ) (k : Fin r),
      ((l.map fun idx ↦
        match edges[idx]? with
        | some (e : AbelianEdge) => evalAbelianElem r mods e.2.2.2.1 e.2.2.2.2
        | none => (1 : AbelianGroupOf r mods)).prod).1 k =
      Multiplicative.ofAdd
        ((((l.map fun idx ↦
            match edges[idx]? with
            | some e => zCoordPos e.2.2.2.1 k.val | none => 0).sum : ℕ) : ℤ) -
         (((l.map fun idx ↦
            match edges[idx]? with
            | some e => zCoordNeg e.2.2.2.1 k.val | none => 0).sum : ℕ) : ℤ)) := by
    intro l k
    induction l with
    | nil => simp
    | cons idx rest ih =>
      simp only [List.map_cons, List.prod_cons, Prod.fst_mul, Pi.mul_apply, List.sum_cons,
        Nat.cast_add, ih]
      cases h : edges[idx]? with
      | none => simp
      | some e =>
        simp only [evalAbelianElem, ← ofAdd_add, zCoord_eq_sub]
        congr 1; ring
  have hsnd : ∀ (l : List ℕ) (j : Fin mods.length),
      ((l.map fun idx ↦
        match edges[idx]? with
        | some (e : AbelianEdge) => evalAbelianElem r mods e.2.2.2.1 e.2.2.2.2
        | none => (1 : AbelianGroupOf r mods)).prod).2 j =
      Multiplicative.ofAdd
        (((l.map fun idx ↦
            match edges[idx]? with
            | some e => e.2.2.2.2[j.val]?.getD 0
            | none => 0).sum : ℕ) : ZMod (mods[j.val] + 1)) := by
    intro l j
    induction l with
    | nil => simp
    | cons idx rest ih =>
      simp only [List.map_cons, List.prod_cons, Prod.snd_mul, Pi.mul_apply, List.sum_cons,
        Nat.cast_add, ih]
      cases h : edges[idx]? with
      | none => simp
      | some e =>
        simp only [evalAbelianElem, ← ofAdd_add]
  unfold abelianSeqIsOne
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  rw [Prod.ext_iff, funext_iff, funext_iff]
  constructor
  · rintro ⟨hfree, htor⟩
    constructor
    · intro k
      rw [hfst seq k, hfree k.val k.isLt, sub_self]; rfl
    · intro j
      rw [hsnd seq j]
      have hmod := htor j.val j.isLt
      rw [List.getElem?_eq_getElem j.isLt, Option.getD_some] at hmod
      have hdvd : (mods[j.val] + 1) ∣ (seq.map fun idx ↦
          match edges[idx]? with | some e => e.2.2.2.2[j.val]?.getD 0 | none => 0).sum :=
        Nat.dvd_of_mod_eq_zero hmod
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd]; rfl
  · rintro ⟨hfree, htor⟩
    constructor
    · intro k hk
      have h1 := hfree ⟨k, hk⟩
      rw [hfst seq ⟨k, hk⟩] at h1
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ℤ) at h1
      have h2 := Multiplicative.ofAdd.injective h1
      exact_mod_cast sub_eq_zero.mp h2
    · intro j hj
      have h1 := htor ⟨j, hj⟩
      rw [hsnd seq ⟨j, hj⟩] at h1
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod _) at h1
      have h2 := Multiplicative.ofAdd.injective h1
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h2
      rw [List.getElem?_eq_getElem hj, Option.getD_some]
      exact Nat.mod_eq_zero_of_dvd hdvd

/-- Semantic correctness of `decAbelianGmcLe` for `FinAbelianEFA`. -/
theorem decAbelianGmcLe_eq_true_iff (A : FinAbelianEFA) (c : ℕ) :
    decAbelianGmcLe A.toRawAbelianEFA c = true ↔ ∀ n, A.toEFA.gmc n ≤ c := by
  let R := A.toRawAbelianEFA
  let B := A.toEFA
  let Q := A.numStates + 1
  let r := A.freeRank
  let mods := A.torsionMods
  let edges := R.2.2
  let L := edges.length
  let E := abelianBoundedENFA R c
  have hvalid : ∀ e ∈ edges, e.1 < Q ∧ e.2.1 < A.numAlpha ∧ e.2.2.1 < Q := by
    intro e he
    simp only [edges, R, FinAbelianEFA.toRawAbelianEFA, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq] at he
    exact ⟨he.2.1.1, he.2.1.2, he.2.2⟩
  have hR1 : R.1.1.1 + 1 = Q := rfl
  have hR2 : R.1.1.2 = A.numAlpha := rfl
  have hR3 : R.1.2.1 = r := rfl
  have hR4 : R.1.2.2 = mods := rfl
  have hR5 : R.2.2 = edges := rfl
  have htr_iff : ∀ (q q' : Fin Q) (a : Fin A.numAlpha) (m : AbelianGroupOf r mods),
      (q', m) ∈ B.trans q a ↔
        ∃ e ∈ edges, e.1 = q.val ∧ e.2.1 = a.val ∧ e.2.2.1 = q'.val ∧
          evalAbelianElem r mods e.2.2.2.1 e.2.2.2.2 = m := by
    intro q q' a m
    dsimp only [B, FinAbelianEFA.toEFA]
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
  -- Step 1: `E.toENFA.accepts = B.langBounded c`
  let seqElem : List ℕ → AbelianGroupOf r mods := fun seq ↦
    (seq.map fun idx ↦
      match edges[idx]? with
      | some (e : AbelianEdge) => evalAbelianElem r mods e.2.2.2.1 e.2.2.2.2
      | none => (1 : AbelianGroupOf r mods)).prod
  have hseqElem_cons : ∀ (idx : ℕ) (hidx : idx < L) (seq : List ℕ),
      seqElem (idx :: seq) =
        seqElem seq * evalAbelianElem r mods (edges[idx]'hidx).2.2.2.1
          (edges[idx]'hidx).2.2.2.2 := by
    intro idx hidx seq
    simp only [seqElem, List.map_cons, List.prod_cons, List.getElem?_eq_getElem hidx]
    exact mul_comm _ _
  have hE_acc : E.toENFA.accepts = B.langBounded c := by
    have hsound : ∀ (xs : List (Option (Fin A.numAlpha))) (s₁ s₂ : Fin E.numStates),
        E.toENFA.IsPath s₁ s₂ xs →
        ∀ (q₁ q₂ : Fin Q) (seq₁ seq₂ : List ℕ),
          seq₁.length ≤ c → seq₂.length ≤ c →
          (∀ x ∈ seq₁, x < L) → (∀ x ∈ seq₂, x < L) →
          s₁.val = efaBState Q L q₁.val seq₁ → s₂.val = efaBState Q L q₂.val seq₂ →
          seq₁.length ≤ seq₂.length ∧
          B.Run (q₁, xs.reduceOption, seqElem seq₁) (q₂, [], seqElem seq₂)
            (seq₂.length - seq₁.length) := by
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
          simp only [E, abelianBoundedENFA, List.not_mem_nil] at hstep
        | some a =>
          change (s₁.val, a.val, s'.val) ∈ E.charEdges at hstep
          simp only [E, abelianBoundedENFA, List.mem_flatMap, List.mem_range] at hstep
          rcases hstep with ⟨idx, hidx, hbody⟩
          simp only [hR5] at hidx
          simp only [hR1, hR2, hR3, hR4, hR5] at hbody
          simp only [List.getElem?_eq_getElem hidx] at hbody
          have he_mem : edges[idx]'hidx ∈ edges := List.getElem_mem hidx
          have he_val := hvalid _ he_mem
          simp only [he_val.1, he_val.2.1, he_val.2.2, decide_true, Bool.and_self,
            ↓reduceIte] at hbody
          let q' : Fin Q := ⟨(edges[idx]'hidx).2.2.1, he_val.2.2⟩
          split_ifs at hbody with his1
          · simp only [List.mem_map, Prod.mk.injEq] at hbody
            rcases hbody with ⟨seq, hseq, hsrc, ha_eq, hdst⟩
            rcases (mem_allIdxSeqs_iff L c seq).mp hseq with ⟨_, hseq_lt⟩
            rcases efaBState_inj q₁.isLt he_val.1 h1 hseq_lt (hs₁.symm.trans hsrc.symm) with
              ⟨hq1, rfl⟩
            have hm1 : evalAbelianElem r mods (edges[idx]'hidx).2.2.2.1
                (edges[idx]'hidx).2.2.2.2 = 1 := by
              have h1' := (abelianSeqIsOne_iff r mods edges [idx]
                (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hidx)).mp his1
              simpa [List.getElem?_eq_getElem hidx] using h1'
            have htr : (q', (1 : AbelianGroupOf r mods)) ∈ B.trans q₁ a :=
              (htr_iff q₁ q' a 1).mpr ⟨edges[idx]'hidx, he_mem, hq1.symm, ha_eq, rfl, hm1⟩
            rcases ih q' q₂ seq₁ seq₂ hl₁ hl₂ h1 h2 hdst.symm hs₂ with ⟨hle, hrun⟩
            exact ⟨hle, by rw [List.reduceOption_cons_of_some]; exact EFA.Run.reg htr hrun⟩
          · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at hbody
            rcases hbody with ⟨seq, ⟨hseq, hseq_ltc⟩, hsrc, ha_eq, hdst⟩
            rcases (mem_allIdxSeqs_iff L c seq).mp hseq with ⟨_, hseq_lt⟩
            rcases efaBState_inj q₁.isLt he_val.1 h1 hseq_lt (hs₁.symm.trans hsrc.symm) with
              ⟨hq1, rfl⟩
            have hne1 : evalAbelianElem r mods (edges[idx]'hidx).2.2.2.1
                (edges[idx]'hidx).2.2.2.2 ≠ 1 := by
              intro h1eq
              apply his1
              rw [abelianSeqIsOne_iff r mods edges [idx]
                (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hidx)]
              simpa [List.getElem?_eq_getElem hidx] using h1eq
            have htr : (q', evalAbelianElem r mods (edges[idx]'hidx).2.2.2.1
                (edges[idx]'hidx).2.2.2.2) ∈ B.trans q₁ a :=
              (htr_iff q₁ q' a _).mpr ⟨edges[idx]'hidx, he_mem, hq1.symm, ha_eq, rfl, rfl⟩
            have hidx_all : ∀ x ∈ idx :: seq₁, x < L := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hidx
              · exact h1 x hx'
            rcases ih q' q₂ (idx :: seq₁) seq₂ (by simp; omega) hl₂ hidx_all h2 hdst.symm hs₂ with
              ⟨hle, hrun⟩
            rw [hseqElem_cons idx hidx seq₁] at hrun
            have hsub : seq₂.length - seq₁.length = (seq₂.length - (idx :: seq₁).length) + 1 := by
              simp only [List.length_cons] at hle ⊢; omega
            refine ⟨by simp only [List.length_cons] at hle; omega, ?_⟩
            rw [List.reduceOption_cons_of_some, hsub]
            exact EFA.Run.nonreg hne1 htr hrun
    have hcomp_gen : ∀ (w : List (Fin A.numAlpha)) (q₁ q₂ : Fin Q) (k : ℕ) (seq₁ : List ℕ)
        (m₂ : AbelianGroupOf r mods) (hk : seq₁.length + k ≤ c) (h1 : ∀ x ∈ seq₁, x < L),
        B.Run (q₁, w, seqElem seq₁) (q₂, [], m₂) k →
        ∃ (seq₂ : List ℕ) (hl₂ : seq₂.length ≤ c) (ha₂ : ∀ x ∈ seq₂, x < L),
          seq₂.length = seq₁.length + k ∧ seqElem seq₂ = m₂ ∧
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
        rcases hrun.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', mv, k', rfl, hr1, htr, hrest⟩
        · rcases (htr_iff q₁ q' a 1).mp htr with ⟨e, he_mem, hq1, ha, hq', heval⟩
          rcases List.getElem_of_mem he_mem with ⟨idx, hidx, he_eq⟩
          rcases ih q' q₂ k seq₁ m₂ hk h1 hrest with ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, hp⟩
          refine ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, .cons _ _ _ _ _ ?_ hp⟩
          change (efaBState Q L q₁.val seq₁, a.val, efaBState Q L q'.val seq₁) ∈ E.charEdges
          simp only [E, abelianBoundedENFA, List.mem_flatMap, List.mem_range]
          refine ⟨idx, hidx, ?_⟩
          have his1 : abelianSeqIsOne r mods edges [idx] = true := by
            rw [abelianSeqIsOne_iff r mods edges [idx]
              (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hidx)]
            simpa [List.getElem?_eq_getElem hidx, he_eq] using heval
          have hq'lt : q'.val < Q := q'.isLt
          simp only [hR1, hR2, hR3, hR4, hR5, List.getElem?_eq_getElem hidx, he_eq,
            hq1, ha, hq', q₁.isLt, a.isLt, hq'lt, decide_true, Bool.and_self, ↓reduceIte,
            his1, List.mem_map]
          exact ⟨seq₁, (mem_allIdxSeqs_iff L c seq₁).mpr ⟨by omega, h1⟩, rfl⟩
        · rcases (htr_iff q₁ q' a mv).mp htr with ⟨e, he_mem, hq1, ha, hq', heval⟩
          rcases List.getElem_of_mem he_mem with ⟨idx, hidx, he_eq⟩
          have h1' : ∀ x ∈ idx :: seq₁, x < L := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hidx
            · exact h1 x hx'
          have hsw : seqElem (idx :: seq₁) = seqElem seq₁ * mv := by
            rw [hseqElem_cons idx hidx seq₁, he_eq, heval]
          rw [← hsw] at hrest
          rcases ih q' q₂ k' (idx :: seq₁) m₂ (by simp; omega) h1' hrest with
            ⟨seq₂, hl₂, ha₂, hlen₂, hm₂, hp⟩
          refine ⟨seq₂, hl₂, ha₂, by simp only [List.length_cons] at hlen₂; omega, hm₂,
            .cons _ _ _ _ _ ?_ hp⟩
          change (efaBState Q L q₁.val seq₁, a.val, efaBState Q L q'.val (idx :: seq₁)) ∈
            E.charEdges
          simp only [E, abelianBoundedENFA, List.mem_flatMap, List.mem_range]
          refine ⟨idx, hidx, ?_⟩
          have his1 : abelianSeqIsOne r mods edges [idx] = false := by
            rw [Bool.eq_false_iff]; intro h
            have h1' := (abelianSeqIsOne_iff r mods edges [idx]
              (fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hidx)).mp h
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              List.getElem?_eq_getElem hidx, he_eq, heval] at h1'
            exact hr1 h1'
          have hseq₁_lt : seq₁.length < c := by omega
          have hq'lt : q'.val < Q := q'.isLt
          simp only [hR1, hR2, hR3, hR4, hR5, List.getElem?_eq_getElem hidx, he_eq,
            hq1, ha, hq', q₁.isLt, a.isLt, hq'lt, decide_true, Bool.and_self, ↓reduceIte,
            his1, Bool.false_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨seq₁, ⟨(mem_allIdxSeqs_iff L c seq₁).mpr ⟨by omega, h1⟩, hseq₁_lt⟩, rfl⟩
    ext w
    change w ∈ E.toENFA.accepts ↔ w ∈ B.langBounded c
    rw [εNFA.mem_accepts_iff_exists_path, show (w ∈ B.langBounded c) ↔
      ∃ f ∈ B.accept, ∃ k ≤ c, B.Run (B.start, w, 1) (f, [], 1) k from B.mem_langBounded_iff c w]
    constructor
    · rintro ⟨s₁, s₂, xs, hs₁, hs₂, rfl, hp⟩
      simp only [E, FinENFA.toENFA_start, FinENFA.toENFA_accept, abelianBoundedENFA,
        List.mem_singleton, List.mem_flatMap, List.mem_filter, List.mem_map,
        decide_eq_true_eq] at hs₁ hs₂
      rcases hs₂ with ⟨qf, ⟨hqf_acc, hqf_lt⟩, seq, ⟨hseq_mem, hseq_id⟩, hs₂_eq⟩
      rcases (mem_allIdxSeqs_iff L c seq).mp hseq_mem with ⟨hseq_l, hseq_lt⟩
      have h1 : seqElem seq = 1 := (abelianSeqIsOne_iff r mods edges seq hseq_lt).mp hseq_id
      have hs₁' : s₁.val = efaBState Q L B.start.val [] := hs₁
      rcases hsound xs s₁ s₂ hp B.start ⟨qf, hqf_lt⟩ [] seq (Nat.zero_le _) hseq_l
        (fun _ h ↦ by cases h) hseq_lt hs₁' hs₂_eq.symm with ⟨_, hrun⟩
      rw [h1] at hrun
      simp only [seqElem, List.map_nil, List.prod_nil, List.length_nil, Nat.sub_zero] at hrun
      exact ⟨⟨qf, hqf_lt⟩, hqf_acc, seq.length, hseq_l, hrun⟩
    · rintro ⟨qf, hqf, k, hk, hrun⟩
      have hrun' : B.Run (B.start, w, seqElem []) (qf, [], 1) k := by
        simpa [seqElem] using hrun
      rcases hcomp_gen w B.start qf k [] 1 (by simpa using hk) (fun _ h ↦ by cases h) hrun' with
        ⟨seq₂, hl₂, ha₂, _, hm₂, hp⟩
      refine ⟨⟨efaBState Q L B.start.val [], efaBState_lt B.start.isLt (Nat.zero_le _)
          (fun _ h ↦ by cases h)⟩,
        ⟨efaBState Q L qf.val seq₂, efaBState_lt qf.isLt hl₂ ha₂⟩, w.map some, ?_, ?_, ?_, hp⟩
      · simp only [E, FinENFA.toENFA_start, abelianBoundedENFA, List.mem_singleton]; rfl
      · simp only [E, FinENFA.toENFA_accept, abelianBoundedENFA, List.mem_flatMap,
          List.mem_filter, List.mem_map, decide_eq_true_eq]
        exact ⟨qf.val, ⟨hqf, qf.isLt⟩, seq₂,
          ⟨(mem_allIdxSeqs_iff L c seq₂).mpr ⟨hl₂, ha₂⟩,
           (abelianSeqIsOne_iff r mods edges seq₂ ha₂).mpr hm₂⟩, rfl⟩
      · clear hrun hrun' hp
        induction w with
        | nil => rfl
        | cons a ws ihw => rw [List.map_cons, List.reduceOption_cons_of_some, ihw]
  -- Step 2: Complement `D` and torsion-folded product digraph `G`
  let D := finDFACompl (finENFAToDFA E)
  have hD_acc : D.toDFA.accepts = (B.langBounded c)ᶜ := by
    rw [finDFACompl_accepts, finENFAToDFA_accepts, hE_acc]; rfl
  let QD := D.numStates + 1
  let T := torsionProd mods
  let V := Q * QD * T
  let G := abelianProdDigraphRaw R (FinDFA.equivTuple D)
  have hR0 : R.2.1.1 = A.start := rfl
  have hR0b : R.2.1.2 = A.accept := rfl
  have hD1 : (FinDFA.equivTuple D).1 = D.numStates := rfl
  have hD2 : (FinDFA.equivTuple D).2.2.1 = D.start := rfl
  have hD3 : (FinDFA.equivTuple D).2.2.2.1 = D.accepts := rfl
  have hD4 : (FinDFA.equivTuple D).2.2.2.2 = D.trans := rfl
  have hT_pos : 0 < T := torsionProd_pos mods
  have hv_lt : ∀ (q d t : ℕ), q < Q → d < QD → t < T → (q * QD + d) * T + t < V := by
    intro q d t hq hd ht
    have h1 : q * QD + d < Q * QD := by
      have := Nat.mul_le_mul_right QD (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at this
      exact lt_of_lt_of_le (Nat.add_lt_add_left hd _) this
    have h2 : (q * QD + d + 1) * T ≤ (Q * QD) * T := Nat.mul_le_mul_right T h1
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hv_inj : ∀ {q₁ q₂ d₁ d₂ t₁ t₂ : ℕ},
      d₁ < QD → d₂ < QD → t₁ < T → t₂ < T →
      (q₁ * QD + d₁) * T + t₁ = (q₂ * QD + d₂) * T + t₂ →
      q₁ = q₂ ∧ d₁ = d₂ ∧ t₁ = t₂ := by
    intro q₁ q₂ d₁ d₂ t₁ t₂ hd₁ hd₂ ht₁ ht₂ heq
    have hmod := congrArg (· % T) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmod
    have hdiv := congrArg (· / T) heq
    rw [mul_comm (q₁ * QD + d₁) T, mul_comm (q₂ * QD + d₂) T,
      Nat.mul_add_div hT_pos, Nat.mul_add_div hT_pos,
      Nat.div_eq_of_lt ht₁, Nat.div_eq_of_lt ht₂, add_zero, add_zero] at hdiv
    have hmod2 := congrArg (· % QD) hdiv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hmod2
    have hdiv2 := congrArg (· / QD) hdiv
    rw [mul_comm q₁ QD, mul_comm q₂ QD,
      Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
      Nat.div_eq_of_lt hd₁, Nat.div_eq_of_lt hd₂, add_zero, add_zero] at hdiv2
    exact ⟨hdiv2, hmod2, hmod⟩
  have hG_edges_lt : ∀ ze ∈ G.2.2, ze.1 < V ∧ ze.2.1 < V := by
    intro ze hze
    simp only [G, abelianProdDigraphRaw, hR1, hR2, hR4, hR5, hD1, hD4, List.mem_flatMap] at hze
    rcases hze with ⟨e, _, hbody⟩
    split_ifs at hbody with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hbody
      rcases hbody with ⟨d, hd, t, ht, rfl⟩
      refine ⟨hv_lt e.1 d t hc.1.1 hd ht, hv_lt e.2.2.1 _ _ hc.2 ?_ (torsionAdd_lt mods t _)⟩
      exact D.lookupStep_lt d e.2.1
    · cases hbody
  have hG_st0_lt : G.1.2 < V := hv_lt _ _ 0 (Nat.mod_lt _ (Nat.succ_pos _))
    (Nat.mod_lt _ (Nat.succ_pos _)) hT_pos
  have hG_acc_lt : ∀ qf ∈ G.2.1, qf < V := by
    intro qf hqf
    simp only [G, abelianProdDigraphRaw, hR0b, hR1, hR4, hD1, hD3, List.mem_flatMap,
      List.mem_filter, List.mem_map, decide_eq_true_eq] at hqf
    rcases hqf with ⟨qB, ⟨_, hqB⟩, dF, ⟨_, hdF⟩, rfl⟩
    simpa only [add_zero] using hv_lt qB dF 0 hqB hdF hT_pos
  -- Step 3: Equivalence between `0`-weight walks in `G` and `∃ u ∈ B.language, u ∉ B.langBounded c`
  have hwalk_iff :
      (∃ qf ∈ G.2.1, ∃ is : List (Fin G.2.2.length),
        EdgeWalk G.2.2 G.1.2 qf is ∧
        ∀ k : Fin r, (is.map fun i ↦ zCoord (G.2.2[i.val]'i.isLt).2.2 k.val).sum = 0) ↔
      ∃ u : List (Fin A.numAlpha), u ∈ B.language ∧ u ∉ B.langBounded c := by
    have hfwd : ∀ {p q : ℕ} {is : List (Fin G.2.2.length)},
        EdgeWalk G.2.2 p q is →
        ∀ (q₁ q₂ : Fin Q) (d₁ d₂ : Fin QD) (t₁ t₂ : ℕ), t₁ < T → t₂ < T →
          p = (q₁.val * QD + d₁.val) * T + t₁ →
          q = (q₂.val * QD + d₂.val) * T + t₂ →
          ∃ (u : List (Fin A.numAlpha)) (k : ℕ),
            D.toDFA.evalFrom d₁ u = d₂ ∧
            B.Run (q₁, u,
              (fun _ ↦ 1, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₁ j)))
              (q₂, [],
              (fun j ↦ Multiplicative.ofAdd
                (is.map fun i ↦ zCoord (G.2.2[i.val]'i.isLt).2.2 j.val).sum,
               fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₂ j))) k := by
      intro p q is hw
      induction hw with
      | nil p =>
        intro q₁ q₂ d₁ d₂ t₁ t₂ ht₁ ht₂ hp hq
        rcases hv_inj d₁.isLt d₂.isLt ht₁ ht₂ (hp.symm.trans hq) with ⟨hqe, hde, rfl⟩
        have hq' : q₁ = q₂ := Fin.ext hqe
        have hd' : d₁ = d₂ := Fin.ext hde
        subst hq'; subst hd'
        exact ⟨[], 0, rfl, by simpa using EFA.Run.refl _⟩
      | @cons p q i rest hsrc hrest ih =>
        intro q₁ q₂ d₁ d₂ t₁ t₂ ht₁ ht₂ hp hq
        have hmem : G.2.2[i.val]'i.isLt ∈ G.2.2 := List.getElem_mem i.isLt
        have hmem' := hmem
        simp only [G, abelianProdDigraphRaw, hR1, hR2, hR4, hR5, hD1, hD4,
          List.mem_flatMap] at hmem'
        rcases hmem' with ⟨e, he_mem, hbody⟩
        split_ifs at hbody with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hbody
          rcases hbody with ⟨d, hd, t, ht, heq⟩
          have heq' : ((e.1 * QD + d) * T + t,
              (e.2.2.1 * QD + dfaLookupRaw D.numStates D.trans d e.2.1) * T +
                torsionAdd mods t e.2.2.2.2, e.2.2.2.1) = G.2.2[i.val]'i.isLt := heq
          rw [← heq'] at hsrc
          rcases hv_inj d₁.isLt hd ht₁ ht (hp.symm.trans hsrc.symm) with ⟨hq1, hd1, ht1⟩
          subst ht1
          let q' : Fin Q := ⟨e.2.2.1, hc.2⟩
          let a : Fin A.numAlpha := ⟨e.2.1, hc.1.2⟩
          let d' : Fin QD := ⟨dfaLookupRaw D.numStates D.trans d e.2.1, D.lookupStep_lt d e.2.1⟩
          let t' := torsionAdd mods t₁ e.2.2.2.2
          have ht'_lt : t' < T := torsionAdd_lt mods t₁ e.2.2.2.2
          have hdst : (G.2.2[i.val]'i.isLt).2.1 = (q'.val * QD + d'.val) * T + t' := by
            rw [← heq']
          rcases ih q' q₂ d' d₂ t' t₂ ht'_lt ht₂ hdst hq with ⟨us, k, hev, hrun⟩
          have hstepD : D.toDFA.step d₁ a = d' := Fin.ext (by
            change dfaLookupRaw D.numStates D.trans d₁.val e.2.1 =
              dfaLookupRaw D.numStates D.trans d e.2.1
            rw [hd1])
          let mE : AbelianGroupOf r mods := evalAbelianElem r mods e.2.2.2.1 e.2.2.2.2
          have htr : (q', mE) ∈ B.trans q₁ a :=
            (htr_iff q₁ q' a mE).mpr ⟨e, he_mem, hq1.symm, rfl, rfl, rfl⟩
          -- Shift `hrun` by `(fun j ↦ Multiplicative.ofAdd (zCoord e.2.2.2.1 j.val), 1)`
          let zShift : AbelianGroupOf r mods :=
            (fun j ↦ Multiplicative.ofAdd (zCoord e.2.2.2.1 j.val), fun _ ↦ 1)
          have hrun_shifted : B.Run (q', us,
              zShift * (fun _ ↦ 1, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t' j)))
              (q₂, [],
              zShift * (fun j ↦ Multiplicative.ofAdd
                (rest.map fun idx ↦ zCoord (G.2.2[idx.val]'idx.isLt).2.2 j.val).sum,
                fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₂ j))) k :=
            hrun.mul_left zShift
          have hstart_eq :
              (fun _ ↦ 1, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₁ j)) * mE =
              zShift * (fun _ ↦ 1,
                fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t' j)) := by
            apply Prod.ext <;> funext j
            · simp [zShift, mE, evalAbelianElem]
            · simp only [Prod.snd_mul, Pi.mul_apply, zShift, mE, evalAbelianElem, one_mul,
                t', ← ofAdd_add, decTorsionCoord_torsionAdd]
          have hend_eq : zShift * (fun j ↦ Multiplicative.ofAdd
                (rest.map fun idx ↦ zCoord (G.2.2[idx.val]'idx.isLt).2.2 j.val).sum,
                fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₂ j)) =
              (fun j ↦ Multiplicative.ofAdd
                ((i :: rest).map fun idx ↦ zCoord (G.2.2[idx.val]'idx.isLt).2.2 j.val).sum,
               fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₂ j)) := by
            apply Prod.ext <;> funext j
            · simp only [Prod.fst_mul, Pi.mul_apply, zShift, List.map_cons, List.sum_cons,
                ← ofAdd_add, ← heq']
            · simp [zShift]
          rw [← hstart_eq, hend_eq] at hrun_shifted
          by_cases hm1 : mE = 1
          · refine ⟨a :: us, k, ?_, ?_⟩
            · change D.toDFA.evalFrom (D.toDFA.step d₁ a) us = d₂
              rw [hstepD, hev]
            · rw [hm1, mul_one] at hrun_shifted
              rw [hm1] at htr
              exact EFA.Run.reg htr hrun_shifted
          · refine ⟨a :: us, k + 1, ?_, ?_⟩
            · change D.toDFA.evalFrom (D.toDFA.step d₁ a) us = d₂
              rw [hstepD, hev]
            · exact EFA.Run.nonreg hm1 htr hrun_shifted
        · cases hbody
    have hbwd : ∀ (u : List (Fin A.numAlpha)) (q₁ q₂ : Fin Q) (d₁ : Fin QD)
        (t₁ : ℕ) (ht₁ : t₁ < T) (z₁ : Fin r → Multiplicative ℤ) (m₂ : AbelianGroupOf r mods)
        (k : ℕ),
        B.Run (q₁, u, (z₁, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₁ j)))
          (q₂, [], m₂) k →
        ∃ (t₂ : ℕ) (_ : t₂ < T) (is : List (Fin G.2.2.length)),
          EdgeWalk G.2.2 ((q₁.val * QD + d₁.val) * T + t₁)
            ((q₂.val * QD + (D.toDFA.evalFrom d₁ u).val) * T + t₂) is ∧
          m₂ = (fun j ↦ z₁ j * Multiplicative.ofAdd
              (is.map fun i ↦ zCoord (G.2.2[i.val]'i.isLt).2.2 j.val).sum,
            fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₂ j)) := by
      intro u
      induction u with
      | nil =>
        intro q₁ q₂ d₁ t₁ ht₁ z₁ m₂ k hrun
        rcases hrun.inv_nil with ⟨rfl, rfl, rfl⟩
        exact ⟨t₁, ht₁, [], .nil _, by apply Prod.ext <;> funext j <;> simp⟩
      | cons a us ih =>
        intro q₁ q₂ d₁ t₁ ht₁ z₁ m₂ k hrun
        have hstep_case : ∀ (q' : Fin Q) (mE : AbelianGroupOf r mods) (k' : ℕ),
            (q', mE) ∈ B.trans q₁ a →
            B.Run (q', us, (z₁, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₁ j)) * mE)
              (q₂, [], m₂) k' →
            ∃ (t₂ : ℕ) (_ : t₂ < T) (is : List (Fin G.2.2.length)),
              EdgeWalk G.2.2 ((q₁.val * QD + d₁.val) * T + t₁)
                ((q₂.val * QD + (D.toDFA.evalFrom d₁ (a :: us)).val) * T + t₂) is ∧
              m₂ = (fun j ↦ z₁ j * Multiplicative.ofAdd
                  (is.map fun i ↦ zCoord (G.2.2[i.val]'i.isLt).2.2 j.val).sum,
                fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₂ j)) := by
          intro q' mE k' htr hrest
          rcases (htr_iff q₁ q' a mE).mp htr with ⟨e, he_mem, hq1, ha, hq', heval⟩
          let t' := torsionAdd mods t₁ e.2.2.2.2
          have ht'_lt : t' < T := torsionAdd_lt mods t₁ e.2.2.2.2
          let z' : Fin r → Multiplicative ℤ :=
            fun j ↦ z₁ j * Multiplicative.ofAdd (zCoord e.2.2.2.1 j.val)
          have hm_eq : (z₁, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t₁ j)) * mE =
              (z', fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods t' j)) := by
            apply Prod.ext <;> funext j
            · simp [z', ← heval, evalAbelianElem]
            · simp only [Prod.snd_mul, Pi.mul_apply, ← heval, evalAbelianElem, t',
                decTorsionCoord_torsionAdd, ofAdd_add]
          rw [hm_eq] at hrest
          rcases ih q' q₂ (D.toDFA.step d₁ a) t' ht'_lt z' m₂ k' hrest with
            ⟨t₂, ht₂, rest, hwalk, hm2⟩
          have hstep_val :
              (D.toDFA.step d₁ a).val = dfaLookupRaw D.numStates D.trans d₁.val a.val := rfl
          have hze_mem : ((q₁.val * QD + d₁.val) * T + t₁,
              (q'.val * QD + (D.toDFA.step d₁ a).val) * T + t', e.2.2.2.1) ∈ G.2.2 := by
            simp only [G, abelianProdDigraphRaw, hR1, hR2, hR4, hR5, hD1, hD4, List.mem_flatMap]
            refine ⟨e, he_mem, ?_⟩
            have hcond : (decide (e.1 < Q) && decide (e.2.1 < A.numAlpha) &&
                decide (e.2.2.1 < Q)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hq1 ▸ q₁.isLt, ha ▸ a.isLt⟩, hq' ▸ q'.isLt⟩
            simp only [hcond, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range]
            refine ⟨d₁.val, d₁.isLt, t₁, ht₁, ?_⟩
            rw [hq1, ha, hq', hstep_val]
          rcases List.getElem_of_mem hze_mem with ⟨idx, hidx, hze_eq⟩
          let i₀ : Fin G.2.2.length := ⟨idx, hidx⟩
          refine ⟨t₂, ht₂, i₀ :: rest, ?_, ?_⟩
          · change EdgeWalk G.2.2 ((q₁.val * QD + d₁.val) * T + t₁)
              ((q₂.val * QD + (D.toDFA.evalFrom (D.toDFA.step d₁ a) us).val) * T + t₂) (i₀ :: rest)
            refine EdgeWalk.cons i₀ (by rw [show G.2.2[i₀.val]'i₀.isLt = _ from hze_eq]) ?_
            rw [show (G.2.2[i₀.val]'i₀.isLt).2.1 = _ from congrArg (fun x ↦ x.2.1) hze_eq]
            exact hwalk
          · rw [hm2]
            apply Prod.ext <;> funext j
            · simp only [z', List.map_cons, List.sum_cons, ofAdd_add, mul_assoc]
              rw [show (G.2.2[i₀.val]'i₀.isLt).2.2 = e.2.2.2.1 from
                congrArg (fun x ↦ x.2.2) hze_eq]
            · rfl
        rcases hrun.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', mE, k', rfl, _, htr, hrest⟩
        · exact hstep_case q' 1 k htr (by simpa using hrest)
        · exact hstep_case q' mE k' htr hrest
    constructor
    · rintro ⟨qf, hqf_acc, is, hw, hzero⟩
      simp only [G, abelianProdDigraphRaw, hR0b, hR1, hR4, hD1, hD3, List.mem_flatMap,
        List.mem_filter, List.mem_map, decide_eq_true_eq] at hqf_acc
      rcases hqf_acc with ⟨qB, ⟨hqB_acc, hqB_lt⟩, dF, ⟨hdF_acc, hdF_lt⟩, rfl⟩
      rcases hfwd hw B.start ⟨qB, hqB_lt⟩ D.toDFA.start ⟨dF, hdF_lt⟩ 0 0 hT_pos hT_pos
        (by
          simp only [G, abelianProdDigraphRaw, hR0, hR1, hR4, hD1, hD2, add_zero]
          rfl)
        (by simp only [add_zero]; rfl) with ⟨u, k, hev, hrun⟩
      have hstart1 : (fun _ : Fin r ↦ (1 : Multiplicative ℤ),
          fun j : Fin mods.length ↦ Multiplicative.ofAdd (decTorsionCoord mods 0 j)) = 1 := by
        apply Prod.ext <;> funext j
        · rfl
        · simp only [decTorsionCoord_zero]; rfl
      have hend1 : (fun j : Fin r ↦ Multiplicative.ofAdd
            (is.map fun i ↦ zCoord (G.2.2[i.val]'i.isLt).2.2 j.val).sum,
          fun j : Fin mods.length ↦ Multiplicative.ofAdd (decTorsionCoord mods 0 j)) = 1 := by
        apply Prod.ext <;> funext j
        · simp only [hzero j]; rfl
        · simp only [decTorsionCoord_zero]; rfl
      rw [hstart1, hend1] at hrun
      refine ⟨u, (B.mem_language_iff u).mpr ⟨⟨qB, hqB_lt⟩, hqB_acc, k, hrun⟩, ?_⟩
      change u ∈ (B.langBounded c)ᶜ
      rw [← hD_acc]
      change D.toDFA.evalFrom D.toDFA.start u ∈ D.toDFA.accept
      rw [hev]; exact hdF_acc
    · rintro ⟨u, huB, huC⟩
      have huD : u ∈ D.toDFA.accepts := by rw [hD_acc]; exact huC
      have huD' : D.toDFA.evalFrom D.toDFA.start u ∈ D.toDFA.accept :=
        (DFA.mem_accepts (M := D.toDFA) (x := u)).mp huD
      rcases (B.mem_language_iff u).mp huB with ⟨qB, hqB, k, hrun⟩
      have hstart1 : (1 : AbelianGroupOf r mods) =
          (fun _ ↦ 1, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods 0 j)) := by
        apply Prod.ext <;> funext j
        · rfl
        · simp only [decTorsionCoord_zero]; rfl
      rw [hstart1] at hrun
      rcases hbwd u B.start qB D.toDFA.start 0 hT_pos (fun _ ↦ 1)
        (fun _ ↦ 1, fun j ↦ Multiplicative.ofAdd (decTorsionCoord mods 0 j)) k hrun with
        ⟨t₂, ht₂, is, hw, hm2⟩
      have ht₂_zero : t₂ = 0 := decTorsionCoord_inj mods ht₂ hT_pos fun j ↦ by
        have hj := congrFun (congrArg Prod.snd hm2) j
        exact (Multiplicative.ofAdd.injective hj).symm
      subst ht₂_zero
      let dF := D.toDFA.evalFrom D.toDFA.start u
      refine ⟨(qB.val * QD + dF.val) * T, ?_, is, ?_, fun k ↦ ?_⟩
      · simp only [G, abelianProdDigraphRaw, hR0b, hR1, hR4, hD1, hD3, List.mem_flatMap,
          List.mem_filter, List.mem_map, decide_eq_true_eq]
        exact ⟨qB.val, ⟨hqB, qB.isLt⟩, dF.val, ⟨huD', dF.isLt⟩, rfl⟩
      · have hst_eq : ((B.start.val * QD + D.toDFA.start.val) * T + 0) = G.1.2 := by
          simp only [G, abelianProdDigraphRaw, hR0, hR1, hR4, hD1, hD2, add_zero]; rfl
        have hend_eq : ((qB.val * QD + dF.val) * T + 0) = (qB.val * QD + dF.val) * T := add_zero _
        rwa [hst_eq, hend_eq] at hw
      · have hk := congrFun (congrArg Prod.fst hm2) k
        simp only [one_mul] at hk
        exact (Multiplicative.ofAdd.injective hk).symm
  -- Step 4: Conclude via `hasZeroWeightWalk_eq_true_iff`
  have hdec : decAbelianGmcLe R c = true ↔
      ¬ ∃ u : List (Fin A.numAlpha), u ∈ B.language ∧ u ∉ B.langBounded c := by
    unfold decAbelianGmcLe
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact not_congr
      ((hasZeroWeightWalk_eq_true_iff V r G.1.2 G.2.1 G.2.2 hG_edges_lt hG_st0_lt
        hG_acc_lt).trans hwalk_iff)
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

/-! ### Primitive recursiveness of `decAbelianGmcLe` and Main Theorem (`main.tex:437-439`) -/

private lemma primrec_option_getD0' : Primrec (fun o : Option ℕ ↦ o.getD 0) :=
  (Primrec.option_casesOn Primrec.id (.const 0) Primrec.snd.to₂).of_eq fun o ↦ by cases o <;> rfl

private lemma primrec_abelianSeqIsOne :
    Primrec fun p : ((ℕ × List ℕ) × List AbelianEdge) × List ℕ ↦
      abelianSeqIsOne p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hpos : Primrec fun q : (List AbelianEdge × List ℕ) × ℕ ↦
      (q.1.2.map fun idx ↦
        match q.1.1[idx]? with | some e => zCoordPos e.2.2.2.1 q.2 | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List AbelianEdge × List ℕ) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (primrec_zCoordPos.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
    exact ((Primrec.list_sum_of_add Primrec.nat_add).comp
      (Primrec.list_map (Primrec.snd.comp Primrec.fst) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro idx _; cases q.1.1[idx]? <;> rfl
  have hneg : Primrec fun q : (List AbelianEdge × List ℕ) × ℕ ↦
      (q.1.2.map fun idx ↦
        match q.1.1[idx]? with | some e => zCoordNeg e.2.2.2.1 q.2 | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List AbelianEdge × List ℕ) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (primrec_zCoordNeg.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
    exact ((Primrec.list_sum_of_add Primrec.nat_add).comp
      (Primrec.list_map (Primrec.snd.comp Primrec.fst) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro idx _; cases q.1.1[idx]? <;> rfl
  have htorSum : Primrec fun q : (List AbelianEdge × List ℕ) × ℕ ↦
      (q.1.2.map fun idx ↦
        match q.1.1[idx]? with | some e => e.2.2.2.2[q.2]?.getD 0 | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List AbelianEdge × List ℕ) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (primrec_option_getD0'.comp (Primrec.list_getElem?.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂
    exact ((Primrec.list_sum_of_add Primrec.nat_add).comp
      (Primrec.list_map (Primrec.snd.comp Primrec.fst) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro idx _; cases q.1.1[idx]? <;> rfl
  have harg : Primrec fun q : (((ℕ × List ℕ) × List AbelianEdge) × List ℕ) × ℕ ↦
      ((q.1.1.2, q.1.2), q.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hfree : Primrec fun p : ((ℕ × List ℕ) × List AbelianEdge) × List ℕ ↦
      (List.range p.1.1.1).all fun k ↦
        (p.2.map fun idx ↦
          match p.1.2[idx]? with | some e => zCoordPos e.2.2.2.1 k | none => 0).sum ==
        (p.2.map fun idx ↦
          match p.1.2[idx]? with | some e => zCoordNeg e.2.2.2.1 k | none => 0).sum :=
    primrec_list_all_bool
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.beq.comp (hpos.comp harg) (hneg.comp harg)).to₂
  have htor : Primrec fun p : ((ℕ × List ℕ) × List AbelianEdge) × List ℕ ↦
      (List.range p.1.1.2.length).all fun j ↦
        (p.2.map fun idx ↦
          match p.1.2[idx]? with | some e => e.2.2.2.2[j]?.getD 0 | none => 0).sum %
          (p.1.1.2[j]?.getD 0 + 1) == 0 :=
    primrec_list_all_bool
      (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.beq.comp
        (Primrec.nat_mod.comp (htorSum.comp harg)
          (Primrec.succ.comp (primrec_option_getD0'.comp
            (Primrec.list_getElem?.comp
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd))))
        (.const 0)).to₂
  exact Primrec.and.comp hfree htor

private lemma primrec_efaBState' :
    Primrec (fun t : ((ℕ × ℕ) × ℕ) × List ℕ ↦ efaBState t.1.1.1 t.1.1.2 t.1.2 t.2) :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (primrec_encIdxSeq.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))

private lemma primrec_abelianBoundedENFA_accs :
    Primrec fun p : RawAbelianEFA × ℕ ↦ (abelianBoundedENFA p.1 p.2).accepts := by
  have hQ : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hL : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hseqs : Primrec fun p : RawAbelianEFA × ℕ ↦ allIdxSeqs p.1.2.2.length p.2 :=
    primrec_allIdxSeqs.comp (Primrec.pair hL Primrec.snd)
  have haccF : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.2.1.2.filter (· < p.1.1.1.1 + 1) :=
    (primrec_list_filter_bool
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_lt.comp Primrec.snd (hQ.comp Primrec.fst)).decide.to₂).of_eq fun p ↦ by
        congr 1
  have hseqOk : Primrec fun p : RawAbelianEFA × ℕ ↦
      (allIdxSeqs p.1.2.2.length p.2).filter fun seq ↦
        abelianSeqIsOne p.1.1.2.1 p.1.1.2.2 p.1.2.2 seq :=
    primrec_list_filter_bool hseqs
      (primrec_abelianSeqIsOne.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd)).to₂
  have hmap : Primrec₂ fun (p : RawAbelianEFA × ℕ) (qf : ℕ) ↦
      ((allIdxSeqs p.1.2.2.length p.2).filter fun seq ↦
          abelianSeqIsOne p.1.1.2.1 p.1.1.2.2 p.1.2.2 seq).map fun seq ↦
        efaBState (p.1.1.1.1 + 1) p.1.2.2.length qf seq :=
    (Primrec.list_map (hseqOk.comp Primrec.fst)
      (primrec_efaBState'.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.pair (hQ.comp (Primrec.fst.comp Primrec.fst))
              (hL.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)).to₂).to₂
  exact Primrec.list_flatMap haccF hmap

private lemma primrec_abelianBoundedENFA_edges :
    Primrec fun p : RawAbelianEFA × ℕ ↦ (abelianBoundedENFA p.1 p.2).charEdges := by
  have hQ : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hL : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hseqs : Primrec fun p : RawAbelianEFA × ℕ ↦ allIdxSeqs p.1.2.2.length p.2 :=
    primrec_allIdxSeqs.comp (Primrec.pair hL Primrec.snd)
  have hseqsLt : Primrec fun p : RawAbelianEFA × ℕ ↦
      (allIdxSeqs p.1.2.2.length p.2).filter fun seq ↦ seq.length < p.2 :=
    (primrec_list_filter_bool hseqs
      (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)).decide.to₂).of_eq fun p ↦ by congr 1
  have hsame : Primrec fun q : ((ℕ × ℕ) × List (List ℕ)) × AbelianEdge ↦
      q.1.2.map fun seq ↦
        (efaBState q.1.1.1 q.1.1.2 q.2.1 seq, q.2.2.1,
         efaBState q.1.1.1 q.1.1.2 q.2.2.2.1 seq) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.pair
        (primrec_efaBState'.comp
          (Primrec.pair
            (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            Primrec.snd))
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (primrec_efaBState'.comp
            (Primrec.pair
              (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.fst.comp
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
              Primrec.snd)))).to₂
  have hcons : Primrec fun q : ((ℕ × ℕ) × (List (List ℕ) × ℕ)) × AbelianEdge ↦
      q.1.2.1.map fun seq ↦
        (efaBState q.1.1.1 q.1.1.2 q.2.1 seq, q.2.2.1,
         efaBState q.1.1.1 q.1.1.2 q.2.2.2.1 (q.1.2.2 :: seq)) :=
    Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair
        (primrec_efaBState'.comp
          (Primrec.pair
            (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            Primrec.snd))
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (primrec_efaBState'.comp
            (Primrec.pair
              (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.fst.comp
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
              (Primrec.list_cons.comp
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                Primrec.snd))))).to₂
  have hbody : Primrec₂ fun (p : RawAbelianEFA × ℕ) (idx : ℕ) ↦
      match p.1.2.2[idx]? with
      | none => []
      | some e =>
        if decide (e.1 < p.1.1.1.1 + 1) && decide (e.2.1 < p.1.1.1.2) &&
            decide (e.2.2.1 < p.1.1.1.1 + 1) then
          if abelianSeqIsOne p.1.1.2.1 p.1.1.2.2 p.1.2.2 [idx] then
            (allIdxSeqs p.1.2.2.length p.2).map fun seq ↦
              (efaBState (p.1.1.1.1 + 1) p.1.2.2.length e.1 seq, e.2.1,
               efaBState (p.1.1.1.1 + 1) p.1.2.2.length e.2.2.1 seq)
          else
            ((allIdxSeqs p.1.2.2.length p.2).filter fun (seq : List ℕ) ↦
              decide (seq.length < p.2)).map fun seq ↦
              (efaBState (p.1.1.1.1 + 1) p.1.2.2.length e.1 seq, e.2.1,
               efaBState (p.1.1.1.1 + 1) p.1.2.2.length e.2.2.1 (idx :: seq))
        else [] := by
    have hval : Primrec fun q : ((RawAbelianEFA × ℕ) × ℕ) × AbelianEdge ↦
        decide (q.2.1 < q.1.1.1.1.1.1 + 1) && decide (q.2.2.1 < q.1.1.1.1.1.2) &&
          decide (q.2.2.2.1 < q.1.1.1.1.1.1 + 1) :=
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
            (hQ.comp (Primrec.fst.comp Primrec.fst))).decide
          (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
              (Primrec.fst.comp Primrec.fst)))))).decide)
        (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (hQ.comp (Primrec.fst.comp Primrec.fst))).decide
    have h1 : Primrec fun q : ((RawAbelianEFA × ℕ) × ℕ) × AbelianEdge ↦
        abelianSeqIsOne q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2 [q.1.2] :=
      (primrec_abelianSeqIsOne.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (.const ([] : List ℕ))))).of_eq
        fun _ ↦ rfl
    have hsame' : Primrec fun q : ((RawAbelianEFA × ℕ) × ℕ) × AbelianEdge ↦
        (allIdxSeqs q.1.1.1.2.2.length q.1.1.2).map fun seq ↦
          (efaBState (q.1.1.1.1.1.1 + 1) q.1.1.1.2.2.length q.2.1 seq, q.2.2.1,
           efaBState (q.1.1.1.1.1.1 + 1) q.1.1.1.2.2.length q.2.2.2.1 seq) :=
      (hsame.comp (Primrec.pair
        (Primrec.pair (Primrec.pair (hQ.comp (Primrec.fst.comp Primrec.fst))
          (hL.comp (Primrec.fst.comp Primrec.fst)))
          (hseqs.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)).of_eq fun _ ↦ rfl
    have hcons' : Primrec fun q : ((RawAbelianEFA × ℕ) × ℕ) × AbelianEdge ↦
        ((allIdxSeqs q.1.1.1.2.2.length q.1.1.2).filter fun (seq : List ℕ) ↦
          decide (seq.length < q.1.1.2)).map fun seq ↦
            (efaBState (q.1.1.1.1.1.1 + 1) q.1.1.1.2.2.length q.2.1 seq, q.2.2.1,
             efaBState (q.1.1.1.1.1.1 + 1) q.1.1.1.2.2.length q.2.2.2.1 (q.1.2 :: seq)) :=
      (hcons.comp (Primrec.pair
        (Primrec.pair (Primrec.pair (hQ.comp (Primrec.fst.comp Primrec.fst))
          (hL.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (hseqsLt.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)).of_eq fun _ ↦ rfl
    exact (Primrec.option_casesOn
      (Primrec.list_getElem?.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
      (.const [])
      (Primrec.cond hval (Primrec.cond h1 hsame' hcons') (.const [])).to₂).to₂.of_eq fun p idx ↦ by
      cases p.1.2.2[idx]? with
      | none => rfl
      | some e =>
        dsimp only
        cases (decide (e.1 < p.1.1.1.1 + 1) && decide (e.2.1 < p.1.1.1.2) &&
            decide (e.2.2.1 < p.1.1.1.1 + 1)) <;>
        cases abelianSeqIsOne p.1.1.2.1 p.1.1.2.2 p.1.2.2 [idx] <;> rfl
  exact Primrec.list_flatMap (Primrec.list_range.comp hL) hbody

private lemma primrec_abelianBoundedENFA : Primrec₂ abelianBoundedENFA := by
  have hQ : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hL : Primrec fun p : RawAbelianEFA × ℕ ↦ p.1.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hnumSt : Primrec fun p : RawAbelianEFA × ℕ ↦ (abelianBoundedENFA p.1 p.2).numStates :=
    Primrec.nat_mul.comp hQ (Primrec.nat_pow.comp (Primrec.succ.comp hL)
      (Primrec.succ.comp Primrec.snd))
  have hnumA : Primrec fun p : RawAbelianEFA × ℕ ↦ (abelianBoundedENFA p.1 p.2).numAlpha :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hst : Primrec fun p : RawAbelianEFA × ℕ ↦ (abelianBoundedENFA p.1 p.2).starts :=
    Primrec.list_cons.comp
      (primrec_efaBState'.comp
        (Primrec.pair
          (Primrec.pair (Primrec.pair hQ hL)
            (Primrec.nat_mod.comp
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) hQ))
          (.const [])))
      (.const [])
  exact ((Primrec.of_equiv_symm (e := FinENFA.equivTuple)).comp
    (Primrec.pair hnumSt
      (Primrec.pair hnumA
        (Primrec.pair hst
          (Primrec.pair primrec_abelianBoundedENFA_accs
            (Primrec.pair (.const []) primrec_abelianBoundedENFA_edges)))))).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_abelianProdDigraphRaw : Primrec₂ abelianProdDigraphRaw := by
  let DT := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)
  have hQ : Primrec fun p : RawAbelianEFA × DT ↦ p.1.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hr : Primrec fun p : RawAbelianEFA × DT ↦ p.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hmods : Primrec fun p : RawAbelianEFA × DT ↦ p.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hQD : Primrec fun p : RawAbelianEFA × DT ↦ p.2.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hT : Primrec fun p : RawAbelianEFA × DT ↦ torsionProd p.1.1.2.2 :=
    primrec_torsionProd.comp hmods
  have hV : Primrec fun p : RawAbelianEFA × DT ↦
      (p.1.1.1.1 + 1) * (p.2.1 + 1) * torsionProd p.1.1.2.2 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp hQ hQD) hT
  have hst0 : Primrec fun p : RawAbelianEFA × DT ↦
      ((p.1.2.1.1 % (p.1.1.1.1 + 1)) * (p.2.1 + 1) + p.2.2.2.1 % (p.2.1 + 1)) *
        torsionProd p.1.1.2.2 :=
    Primrec.nat_mul.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mod.comp
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) hQ) hQD)
        (Primrec.nat_mod.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hQD))
      hT
  have hacc : Primrec fun p : RawAbelianEFA × DT ↦ (abelianProdDigraphRaw p.1 p.2).2.1 := by
    have hqF : Primrec fun p : RawAbelianEFA × DT ↦ p.1.2.1.2.filter (· < p.1.1.1.1 + 1) :=
      (primrec_list_filter_bool
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_lt.comp Primrec.snd (hQ.comp Primrec.fst)).decide.to₂).of_eq fun p ↦ by
          congr 1
    have hdF : Primrec fun p : RawAbelianEFA × DT ↦ p.2.2.2.2.1.filter (· < p.2.1 + 1) :=
      (primrec_list_filter_bool
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.nat_lt.comp Primrec.snd (hQD.comp Primrec.fst)).decide.to₂).of_eq fun p ↦ by
          congr 1
    exact Primrec.list_flatMap hqF
      (Primrec.list_map (hdF.comp Primrec.fst)
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
              (hQD.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd)
          (hT.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
  have hedges : Primrec fun p : RawAbelianEFA × DT ↦ (abelianProdDigraphRaw p.1 p.2).2.2 := by
    -- Inner map over `t ∈ range T` given `((QD, mods, T), (e, d, d'))`
    have hinnerT : Primrec fun q : ((ℕ × List ℕ) × ℕ) × (AbelianEdge × (ℕ × ℕ)) ↦
        (List.range q.1.2).map fun t ↦
          ((q.2.1.1 * q.1.1.1 + q.2.2.1) * q.1.2 + t,
           (q.2.1.2.2.1 * q.1.1.1 + q.2.2.2) * q.1.2 + torsionAdd q.1.1.2 t q.2.1.2.2.2.2,
           q.2.1.2.2.2.1) :=
      Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp
              (Primrec.nat_add.comp
                (Primrec.nat_mul.comp
                  (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
                  (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
              (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd)
          (Primrec.pair
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp
                (Primrec.nat_add.comp
                  (Primrec.nat_mul.comp
                    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
                      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
                    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
                (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (primrec_torsionAdd.comp
                (Primrec.pair
                  (Primrec.pair
                    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
                    Primrec.snd)
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
                    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))))))
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))))).to₂
    have hinnerD : Primrec₂ fun (p : RawAbelianEFA × DT) (e : AbelianEdge) ↦
        if decide (e.1 < p.1.1.1.1 + 1) && decide (e.2.1 < p.1.1.1.2) &&
            decide (e.2.2.1 < p.1.1.1.1 + 1) then
          (List.range (p.2.1 + 1)).flatMap fun d ↦
            (List.range (torsionProd p.1.1.2.2)).map fun t ↦
              ((e.1 * (p.2.1 + 1) + d) * torsionProd p.1.1.2.2 + t,
               (e.2.2.1 * (p.2.1 + 1) + dfaLookupRaw p.2.1 p.2.2.2.2.2 d e.2.1) *
                 torsionProd p.1.1.2.2 + torsionAdd p.1.1.2.2 t e.2.2.2.2,
               e.2.2.2.1)
        else [] := by
      have hval : Primrec fun q : (RawAbelianEFA × DT) × AbelianEdge ↦
          decide (q.2.1 < q.1.1.1.1.1 + 1) && decide (q.2.2.1 < q.1.1.1.1.2) &&
            decide (q.2.2.2.1 < q.1.1.1.1.1 + 1) :=
        Primrec.and.comp
          (Primrec.and.comp
            (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hQ.comp Primrec.fst)).decide
            (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
                (Primrec.fst.comp Primrec.fst))))).decide)
          (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
            (hQ.comp Primrec.fst)).decide
      have hflatD : Primrec fun q : (RawAbelianEFA × DT) × AbelianEdge ↦
          (List.range (q.1.2.1 + 1)).flatMap fun d ↦
            (List.range (torsionProd q.1.1.1.2.2)).map fun t ↦
              ((q.2.1 * (q.1.2.1 + 1) + d) * torsionProd q.1.1.1.2.2 + t,
               (q.2.2.2.1 * (q.1.2.1 + 1) + dfaLookupRaw q.1.2.1 q.1.2.2.2.2.2 d q.2.2.1) *
                 torsionProd q.1.1.1.2.2 + torsionAdd q.1.1.1.2.2 t q.2.2.2.2.2,
               q.2.2.2.2.1) :=
        Primrec.list_flatMap (Primrec.list_range.comp (hQD.comp Primrec.fst))
          (hinnerT.comp
            (Primrec.pair
              (Primrec.pair
                (Primrec.pair (hQD.comp (Primrec.fst.comp Primrec.fst))
                  (hmods.comp (Primrec.fst.comp Primrec.fst)))
                (hT.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.pair (Primrec.snd.comp Primrec.fst)
                (Primrec.pair Primrec.snd
                  (primrec_dfaLookupRaw.comp
                    (Primrec.pair
                      (Primrec.pair
                        (Primrec.fst.comp
                          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
                          (Primrec.snd.comp
                            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
                      (Primrec.pair Primrec.snd
                        (Primrec.fst.comp
                          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))))).to₂
      exact (Primrec.cond hval hflatD (.const [])).to₂.of_eq fun p e ↦ by
        cases (decide (e.1 < p.1.1.1.1 + 1) && decide (e.2.1 < p.1.1.1.2) &&
            decide (e.2.2.1 < p.1.1.1.1 + 1)) <;> rfl
    exact Primrec.list_flatMap (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hinnerD
  exact (Primrec.pair (Primrec.pair (Primrec.pair hV hr) hst0) (Primrec.pair hacc hedges)).to₂

/-- `decAbelianGmcLe` is primitive recursive. -/
theorem primrec_decAbelianGmcLe : Primrec₂ decAbelianGmcLe := by
  have hD : Primrec fun p : RawAbelianEFA × ℕ ↦
      FinDFA.equivTuple (finDFACompl (finENFAToDFA (abelianBoundedENFA p.1 p.2))) :=
    (Primrec.of_equiv (e := FinDFA.equivTuple)).comp
      (primrec_finDFACompl.comp (primrec_finENFAToDFA.comp primrec_abelianBoundedENFA))
  have hG : Primrec fun p : RawAbelianEFA × ℕ ↦
      abelianProdDigraphRaw p.1
        (FinDFA.equivTuple (finDFACompl (finENFAToDFA (abelianBoundedENFA p.1 p.2)))) :=
    primrec_abelianProdDigraphRaw.comp Primrec.fst hD
  exact (Primrec.not.comp (primrec_hasZeroWeightWalk.comp hG)).to₂

private lemma primrec_toRawAbelianEFA : Primrec FinAbelianEFA.toRawAbelianEFA := by
  have hfilt : Primrec fun p : (ℕ × ℕ) × List AbelianEdge ↦
      p.2.filter fun e ↦
        decide (e.1 < p.1.1 + 1) && decide (e.2.1 < p.1.2) && decide (e.2.2.1 < p.1.1 + 1) := by
    have hpred : Primrec₂ fun (p : (ℕ × ℕ) × List AbelianEdge) (e : AbelianEdge) ↦
        decide (e.1 < p.1.1 + 1) && decide (e.2.1 < p.1.2) && decide (e.2.2.1 < p.1.1 + 1) :=
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide
          (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).decide)
        (Primrec.nat_lt.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide).to₂
    exact primrec_list_filter_bool Primrec.snd hpred
  have hraw : Primrec fun t : RawAbelianEFA ↦
      (t.1, (t.2.1, t.2.2.filter fun e ↦
        decide (e.1 < t.1.1.1 + 1) && decide (e.2.1 < t.1.1.2) &&
          decide (e.2.2.1 < t.1.1.1 + 1))) :=
    Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (hfilt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
  exact (hraw.comp (Primrec.of_equiv (e := FinAbelianEFA.equivTuple))).of_eq fun _ ↦ rfl

/-- **Theorem (`main.tex:437-439`)**: for every effective EFA `A` over a finitely generated abelian
group and every `c : ℕ`, the predicate `∀ n, A.toEFA.gmc n ≤ c` is primitive recursive. -/
theorem FinAbelianEFA.primrecPred_gmc_le :
    PrimrecPred (fun p : FinAbelianEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) := by
  have hpr : Primrec (fun p : FinAbelianEFA × ℕ ↦ decAbelianGmcLe p.1.toRawAbelianEFA p.2) :=
    primrec_decAbelianGmcLe.comp (primrec_toRawAbelianEFA.comp Primrec.fst) Primrec.snd
  let hdec : DecidablePred (fun p : FinAbelianEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) :=
    fun p ↦ decidable_of_iff (decAbelianGmcLe p.1.toRawAbelianEFA p.2 = true)
      (decAbelianGmcLe_eq_true_iff p.1 p.2)
  refine ⟨hdec, hpr.of_eq fun ⟨A, c⟩ ↦ ?_⟩
  exact Bool.eq_iff_iff.mpr (by
    rw [@decide_eq_true_eq _ (hdec (A, c)), decAbelianGmcLe_eq_true_iff])

/-- **Theorem (`main.tex:437-439`)**: for every effective EFA `A` over a finitely generated abelian
group and every `c : ℕ`, it is algorithmically decidable whether `∀ n, A.toEFA.gmc n ≤ c`. -/
theorem FinAbelianEFA.computablePred_gmc_le :
    ComputablePred (fun p : FinAbelianEFA × ℕ ↦ ∀ n, p.1.toEFA.gmc n ≤ p.2) := by
  rcases FinAbelianEFA.primrecPred_gmc_le with ⟨hdec, hpr⟩
  exact ⟨hdec, hpr.to_comp⟩

/-! ### Representation theorem for arbitrary finitely generated abelian groups -/

private def mulZModCast {a b : ℕ} (h : a = b) :
    Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
  h ▸ MulEquiv.refl _

/-- Every finite-state EFA over an arbitrary finitely generated commutative group `G` has the exact
same group memory complexity function `gmc` as `A.toEFA` for some `A : FinAbelianEFA`. -/
theorem exists_finAbelianEFA_gmc_eq {Q α G : Type*} [Finite Q] [Nonempty Q] [Finite α]
    [CommGroup G] [Group.FG G] (M : EFA Q α G) :
    ∃ A : FinAbelianEFA, ∀ n, A.toEFA.gmc n = M.gmc n := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  rcases fg_commGroup_equiv_free_prod_zmod G with ⟨r, m, d, hd_pos, ⟨eG⟩⟩
  let mods : List ℕ := List.ofFn fun i : Fin m ↦ d i - 1
  have hmods_len : mods.length = m := List.length_ofFn
  have hmods_get : ∀ j : Fin mods.length, mods[j.val] + 1 = d ⟨j.val, hmods_len ▸ j.isLt⟩ := by
    intro j
    have hj : j.val < m := hmods_len ▸ j.isLt
    have h1 : mods[j.val] = d ⟨j.val, hj⟩ - 1 := by simp [mods]
    have hpos := hd_pos ⟨j.val, hj⟩
    omega
  let eZ : ((i : Fin m) → Multiplicative (ZMod (d i))) ≃*
      ((j : Fin mods.length) → Multiplicative (ZMod (mods[j.val] + 1))) :=
    { toFun := fun f j ↦ mulZModCast (hmods_get j).symm (f ⟨j.val, hmods_len ▸ j.isLt⟩)
      invFun := fun g i ↦ (mulZModCast (hmods_get ⟨i.val, hmods_len.symm ▸ i.isLt⟩).symm).symm
        (g ⟨i.val, hmods_len.symm ▸ i.isLt⟩)
      left_inv := fun f ↦ by
        funext i
        exact (mulZModCast (hmods_get ⟨i.val, hmods_len.symm ▸ i.isLt⟩).symm).symm_apply_apply _
      right_inv := fun g ↦ by
        funext j
        exact (mulZModCast (hmods_get j).symm).apply_symm_apply _
      map_mul' := fun f₁ f₂ ↦ by
        funext j
        exact map_mul (mulZModCast (hmods_get j).symm) _ _ }
  let eGrp : G ≃* AbelianGroupOf r mods := eG.trans (MulEquiv.prodCongr (MulEquiv.refl _) eZ)
  let eQ0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have hQ_pos : 0 < Fintype.card Q := Fintype.card_pos
  let nQ := Fintype.card Q - 1
  have hnQ : nQ + 1 = Fintype.card Q := Nat.sub_add_cancel hQ_pos
  let eQ : Q ≃ Fin (nQ + 1) := eQ0.trans (finCongr hnQ.symm)
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let encElem : AbelianGroupOf r mods → List (Bool × ℕ) × List ℕ := fun g ↦
    (List.ofFn fun k : Fin r ↦ encodeSigned (Multiplicative.toAdd (g.1 k)),
     List.ofFn fun j : Fin mods.length ↦ (Multiplicative.toAdd (g.2 j)).val)
  have heval_enc : ∀ g : AbelianGroupOf r mods,
      evalAbelianElem r mods (encElem g).1 (encElem g).2 = g := by
    intro g
    apply Prod.ext <;> funext k
    · have hk : k.val < (List.ofFn fun k : Fin r ↦
          encodeSigned (Multiplicative.toAdd (g.1 k))).length := by simp
      simp only [evalAbelianElem, encElem, zCoord_eq, List.getElem?_eq_getElem hk,
        List.getElem_ofFn, decodeSigned_encodeSigned, ofAdd_toAdd]
    · have hk : k.val < (List.ofFn fun j : Fin mods.length ↦
          (Multiplicative.toAdd (g.2 j)).val).length := by simp
      simp only [evalAbelianElem, encElem, List.getElem?_eq_getElem hk,
        Option.getD_some, List.getElem_ofFn, ZMod.natCast_zmod_val, ofAdd_toAdd]
  let accList : List ℕ :=
    (Finset.univ.filter fun q : Q ↦ q ∈ M.accept).toList.map fun q ↦ (eQ q).val
  let transList : List AbelianEdge :=
    (Finset.univ : Finset (Q × α)).toList.flatMap fun qa ↦
      (M.trans qa.1 qa.2).toList.map fun qm ↦
        let enc := encElem (eGrp qm.2)
        ((eQ qa.1).val, (eα qa.2).val, (eQ qm.1).val, enc.1, enc.2)
  let A : FinAbelianEFA :=
    { numStates := nQ
      numAlpha := Fintype.card α
      freeRank := r
      torsionMods := mods
      start := (eQ M.start).val
      accept := accList
      trans := transList }
  refine ⟨A, fun n ↦ ?_⟩
  have hstart : A.toEFA.start = eQ M.start := Fin.ext (Nat.mod_eq_of_lt (eQ M.start).isLt)
  have hacc : ∀ q : Q, eQ q ∈ A.toEFA.accept ↔ q ∈ M.accept := by
    intro q
    simp only [FinAbelianEFA.toEFA, A, accList, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q', hq', heq⟩
      have : q' = q := eQ.injective (Fin.ext heq)
      rwa [← this]
    · intro hq; exact ⟨q, hq, rfl⟩
  have htrans : ∀ (q q' : Q) (a : α) (m : G),
      (eQ q', eGrp m) ∈ A.toEFA.trans (eQ q) (eα a) ↔ (q', m) ∈ M.trans q a := by
    intro q q' a m
    dsimp only [FinAbelianEFA.toEFA, A, FinAbelianEFA.toRawAbelianEFA]
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, transList, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, List.mem_map]
    constructor
    · rintro ⟨e, ⟨⟨⟨⟨q₁, a₁⟩, ⟨q₂, m₂⟩, htr₂, rfl⟩, _⟩, hq1, ha1⟩, hsome⟩
      have hq1' : q₁ = q := eQ.injective (Fin.ext hq1)
      have ha1' : a₁ = a := eα.injective (Fin.ext ha1)
      subst hq1'; subst ha1'
      simp only [(eQ q₂).isLt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hsome
      have hq2' : q₂ = q' := eQ.injective hsome.1
      have hm2' : m₂ = m := eGrp.injective (by rw [← heval_enc (eGrp m₂), hsome.2])
      subst hq2'; subst hm2'
      exact htr₂
    · intro htr
      refine ⟨((eQ q).val, (eα a).val, (eQ q').val, (encElem (eGrp m)).1, (encElem (eGrp m)).2),
        ⟨⟨⟨⟨q, a⟩, ⟨q', m⟩, htr, rfl⟩, ⟨⟨(eQ q).isLt, (eα a).isLt⟩, (eQ q').isLt⟩⟩, rfl, rfl⟩, ?_⟩
      simp only [(eQ q').isLt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, heval_enc (eGrp m)⟩
  have hrun_iff : ∀ (w : List α) (q₁ q₂ : Q) (m₁ m₂ : G) (k : ℕ),
      A.toEFA.Run (eQ q₁, w.map eα, eGrp m₁) (eQ q₂, [], eGrp m₂) k ↔
        M.Run (q₁, w, m₁) (q₂, [], m₂) k := by
    intro w
    induction w with
    | nil =>
      intro q₁ q₂ m₁ m₂ k
      constructor
      · intro hr; rcases hr.inv_nil with ⟨hq, hm, hk⟩
        rw [eQ.injective hq, eGrp.injective hm, hk]; exact .refl _
      · intro hr; rcases hr.inv_nil with ⟨rfl, rfl, rfl⟩; exact .refl _
    | cons a ws ih =>
      intro q₁ q₂ m₁ m₂ k
      constructor
      · intro hr
        rcases hr.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', mg, k', rfl, hm1, htr, hrest⟩
        · let q'₀ := eQ.symm q'
          have hq' : eQ q'₀ = q' := eQ.apply_symm_apply q'
          rw [← hq', ← map_one eGrp] at htr
          rw [← hq'] at hrest
          exact EFA.Run.reg ((htrans q₁ q'₀ a 1).mp htr) ((ih q'₀ q₂ m₁ m₂ k).mp hrest)
        · let q'₀ := eQ.symm q'
          let m₀ := eGrp.symm mg
          have hq' : eQ q'₀ = q' := eQ.apply_symm_apply q'
          have hm₀ : eGrp m₀ = mg := eGrp.apply_symm_apply mg
          rw [← hq', ← hm₀] at htr
          rw [← hq', ← hm₀, ← map_mul eGrp] at hrest
          have hm₀_ne : m₀ ≠ 1 := fun h ↦ hm1 (by rw [← hm₀, h, map_one])
          exact EFA.Run.nonreg hm₀_ne ((htrans q₁ q'₀ a m₀).mp htr)
            ((ih q'₀ q₂ (m₁ * m₀) m₂ k').mp hrest)
      · intro hr
        rcases hr.inv_cons with ⟨q', htr, hrest⟩ | ⟨q', m₀, k', rfl, hm₀, htr, hrest⟩
        · have htr' := (htrans q₁ q' a 1).mpr htr
          rw [map_one] at htr'
          exact EFA.Run.reg htr' ((ih q' q₂ m₁ m₂ k).mpr hrest)
        · have htr' := (htrans q₁ q' a m₀).mpr htr
          have hne' : eGrp m₀ ≠ 1 := fun h ↦ hm₀ (eGrp.injective (h.trans (map_one eGrp).symm))
          have hrest' := (ih q' q₂ (m₁ * m₀) m₂ k').mpr hrest
          rw [map_mul] at hrest'
          exact EFA.Run.nonreg hne' htr' hrest'
  have hgmcWord_eq : ∀ w : List α, A.toEFA.gmcWord (w.map eα) = M.gmcWord w := by
    intro w
    have hlang : w.map eα ∈ A.toEFA.language ↔ w ∈ M.language := by
      rw [A.toEFA.mem_language_iff, M.mem_language_iff]
      constructor
      · rintro ⟨f, hf, k, hr⟩
        refine ⟨eQ.symm f, (hacc _).mp (by simpa using hf), k, ?_⟩
        rw [hstart, ← eQ.apply_symm_apply f, ← map_one eGrp] at hr
        exact (hrun_iff w M.start (eQ.symm f) 1 1 k).mp hr
      · rintro ⟨f, hf, k, hr⟩
        refine ⟨eQ f, (hacc f).mpr hf, k, ?_⟩
        rw [hstart, ← map_one eGrp]
        exact (hrun_iff w M.start f 1 1 k).mpr hr
    by_cases hw : w ∈ M.language
    · have hwA : w.map eα ∈ A.toEFA.language := hlang.mpr hw
      apply le_antisymm
      · rcases M.exists_run_gmcWord hw with ⟨f, hf, hr⟩
        have hrA : A.toEFA.Run (A.toEFA.start, w.map eα, 1) (eQ f, [], 1) (M.gmcWord w) := by
          rw [hstart, ← map_one eGrp]; exact (hrun_iff w M.start f 1 1 _).mpr hr
        exact A.toEFA.gmcWord_le_of_run ((hacc f).mpr hf) hrA
      · rcases A.toEFA.exists_run_gmcWord hwA with ⟨f, hf, hr⟩
        rw [hstart, ← eQ.apply_symm_apply f, ← map_one eGrp] at hr
        exact M.gmcWord_le_of_run ((hacc _).mp (by simpa using hf))
          ((hrun_iff w M.start (eQ.symm f) 1 1 _).mp hr)
    · have hwA : w.map eα ∉ A.toEFA.language := fun h ↦ hw (hlang.mp h)
      rw [A.toEFA.gmcWord_eq_zero_of_not_mem hwA, M.gmcWord_eq_zero_of_not_mem hw]
  apply le_antisymm
  · rw [A.toEFA.gmc_le_iff]
    intro w hw
    have hw' : w = (w.map eα.symm).map eα := by simp [List.map_map]
    rw [hw', hgmcWord_eq]
    have hlen : (w.map eα.symm).length = n := by rw [List.length_map, hw]
    exact hlen ▸ M.gmcWord_le_gmc (w.map eα.symm)
  · rw [M.gmc_le_iff]
    intro w hw
    rw [← hgmcWord_eq w]
    have hlen : (w.map eα).length = n := by rw [List.length_map, hw]
    exact hlen ▸ A.toEFA.gmcWord_le_gmc (w.map eα)

end Papers.arxiv_2309_02749
