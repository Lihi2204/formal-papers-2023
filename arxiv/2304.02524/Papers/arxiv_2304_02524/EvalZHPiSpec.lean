module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.EvalZHEncoding

import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared

/-!
# Section 3.1b: Lemma 6 and Theorem 4 (`Eval-ZH_π → #3SAT` and `Eval-ZH_π ∈ FP^#P`)

This module formalizes **Lemma 6** and **Theorem 4** (`§3.1`, `arXiv:2304.02524`):

- **Lemma 6**: Tseytin decomposition of a `3`-legged X-spider
  into four `3`-legged `0`-labeled H-boxes (`completeness_tseytin_xor`).
- **Theorem 4**: polynomial-time functional Turing reduction
  from `Eval-ZH_π` to `#3SAT` (`evalZHPi_funcTuringReducible_sharpThreeSAT`) and membership in
  `FP^#P` (`evalZHPi_mem_FPWithSharpPOracle`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

private lemma clause_eval_eq_any (σ : ℕ → Bool) (c : Clause ℕ) :
    c.eval σ = c.any fun l ↦ σ l.1 == l.2 :=
  rfl

private lemma map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-! ### Lemma 6 and Theorem 4 (`Eval-ZH_π → #3SAT`) -/

/-- **Lemma 6 (, `qpl_paper.tex:438–445`)**: Tseytin decomposition
of a `3`-legged phase-free X-spider into four `3`-legged `0`-labeled H-boxes. -/
theorem completeness_tseytin_xor (x₁ x₂ x₃ : Bool) :
    xSpiderTensor 3 0
        (fun i ↦ match i with | ⟨0, _⟩ => x₁ | ⟨1, _⟩ => x₂ | ⟨2, _⟩ => x₃) =
      hBoxTensor 3 0 ![x₁, !x₂, !x₃] * hBoxTensor 3 0 ![!x₁, x₂, !x₃] *
        hBoxTensor 3 0 ![!x₁, !x₂, x₃] * hBoxTensor 3 0 ![x₁, x₂, x₃] :=
  xspider_three_tseytin x₁ x₂ x₃

private def nodeLegLen {k W : ℕ} : ZHFragNode k W → ℕ
  | .zSpider legs _ => legs.length
  | .xSpider legs _ => legs.length
  | .hBox legs _ => legs.length

/-- Two-clause CNF enforcing Boolean equality `u = v`. -/
@[expose] def eqTwoClauses (u v : ℕ) : CNF ℕ :=
  [[(u, false), (v, true)], [(u, true), (v, false)]]

theorem eqTwoClauses_eq_list (u v : ℕ) :
    eqTwoClauses u v = [[(u, false), (v, true)], [(u, true), (v, false)]] := rfl

/-- Four-clause `3-CNF` enforcing `out = (a ^^ b)` (Tseytin XOR gate). -/
@[expose] def xorThreeClauses (out a b : ℕ) : CNF ℕ :=
  [[(out, false), (a, false), (b, false)],
   [(out, false), (a, true), (b, true)],
   [(out, true), (a, false), (b, true)],
   [(out, true), (a, true), (b, false)]]

theorem xorThreeClauses_eq_list (out a b : ℕ) :
    xorThreeClauses out a b =
      [[(out, false), (a, false), (b, false)],
       [(out, false), (a, true), (b, true)],
       [(out, true), (a, false), (b, true)],
       [(out, true), (a, true), (b, false)]] := rfl

private lemma eval_eqTwoClauses (σ : ℕ → Bool) (u v : ℕ) :
    (eqTwoClauses u v).eval σ = true ↔ σ u = σ v := by
  unfold eqTwoClauses
  cases h1 : σ u <;> cases h2 : σ v <;> simp [CNF.eval, Clause.eval, Literal.eval, h1, h2]

private lemma eval_xorThreeClauses (σ : ℕ → Bool) (out a b : ℕ) :
    (xorThreeClauses out a b).eval σ = true ↔ σ out = (σ a != σ b) := by
  unfold xorThreeClauses
  cases ho : σ out <;> cases ha : σ a <;> cases hb : σ b <;>
    simp [CNF.eval, Clause.eval, Literal.eval, ho, ha, hb]

/-- Unit clauses pinning `count` consecutive variables starting at `start` to `false`. -/
@[expose] def pinFalseClauses (start count : ℕ) : CNF ℕ :=
  (List.range count).map fun t ↦ [(start + t, false)]

theorem pinFalseClauses_eq_map (start count : ℕ) :
    pinFalseClauses start count = (List.range count).map fun t ↦ [(start + t, false)] := rfl

private lemma eval_pinFalseClauses (σ : ℕ → Bool) (start count : ℕ) :
    (pinFalseClauses start count).eval σ = true ↔
      ∀ t < count, σ (start + t) = false := by
  simp [pinFalseClauses, CNF.eval_eq_true_iff, Clause.eval, Literal.eval]

/-- Tseytin XOR chain computing the parity of `ws` and constraining it to `isPi`. -/
@[expose] def parityChainClauses (pBase : ℕ) (ws : List ℕ) (isPi : Bool) : CNF ℕ :=
  [(pBase, false)] ::
    ((List.range ws.length).flatMap fun t ↦
      xorThreeClauses (pBase + t + 1) (pBase + t) (ws.getD t 0)) ++
    [[(pBase + ws.length, isPi)]]

theorem parityChainClauses_eq_cons (pBase : ℕ) (ws : List ℕ) (isPi : Bool) :
    parityChainClauses pBase ws isPi =
      [(pBase, false)] ::
        ((List.range ws.length).flatMap fun t ↦
          xorThreeClauses (pBase + t + 1) (pBase + t) (ws.getD t 0)) ++
        [[(pBase + ws.length, isPi)]] := rfl

private lemma eval_parityChainClauses (σ : ℕ → Bool) (pBase : ℕ) (ws : List ℕ) (isPi : Bool) :
    (parityChainClauses pBase ws isPi).eval σ = true ↔
      (∀ t ≤ ws.length, σ (pBase + t) = (ws.take t).foldl (fun b w ↦ b != σ w) false) ∧
      ws.foldl (fun b w ↦ b != σ w) false = isPi := by
  unfold parityChainClauses
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, Bool.and_eq_true]
  have hhead : Clause.eval σ [(pBase, false)] = true ↔ σ pBase = false := by
    cases h : σ pBase <;> simp [Clause.eval, Literal.eval, h]
  have htail : CNF.eval σ [[(pBase + ws.length, isPi)]] = true ↔
      σ (pBase + ws.length) = isPi := by
    cases h : σ (pBase + ws.length) <;> cases isPi <;>
      simp [CNF.eval, Clause.eval, Literal.eval, h]
  have hsteps : CNF.eval σ ((List.range ws.length).flatMap fun t ↦
      xorThreeClauses (pBase + t + 1) (pBase + t) (ws.getD t 0)) = true ↔
      ∀ t < ws.length, σ (pBase + t + 1) = (σ (pBase + t) != σ (ws.getD t 0)) := by
    clear hhead htail
    induction ws using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
        CNF.eval_append, Bool.and_eq_true]
      have hcongr : ((List.range xs.length).flatMap fun t ↦
          xorThreeClauses (pBase + t + 1) (pBase + t) ((xs ++ [a]).getD t 0)) =
          (List.range xs.length).flatMap fun t ↦
            xorThreeClauses (pBase + t + 1) (pBase + t) (xs.getD t 0) := by
        refine congrArg List.flatten (List.map_congr_left fun t ht ↦ ?_)
        have hlt := List.mem_range.mp ht
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hcongr, ih, List.flatMap_singleton, eval_xorThreeClauses]
      constructor
      · rintro ⟨h1, h2⟩ t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using h1 t hlt
        · exact h2
      · intro hall
        refine ⟨fun t hlt ↦ ?_, hall xs.length (Nat.lt_succ_self _)⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using
          hall t (Nat.lt_succ_of_lt hlt)
  rw [hhead, hsteps, htail]
  constructor
  · rintro ⟨⟨hp0, hrec⟩, hlast⟩
    have hind : ∀ t ≤ ws.length,
        σ (pBase + t) = (ws.take t).foldl (fun b w ↦ b != σ w) false := by
      intro t ht
      induction t with
      | zero => simpa using hp0
      | succ s ih =>
        have hs : s < ws.length := Nat.lt_of_succ_le ht
        rw [List.take_succ_eq_append_getElem hs, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ← ih (Nat.le_of_lt hs), ← Nat.add_assoc]
        simpa [List.getD_eq_getElem?_getD, hs] using hrec s hs
    refine ⟨hind, ?_⟩
    have hfull := hind ws.length le_rfl
    rw [List.take_length] at hfull
    exact hfull.symm.trans hlast
  · rintro ⟨hind, hpar⟩
    refine ⟨⟨by simpa using hind 0 (Nat.zero_le _), fun t ht ↦ ?_⟩, ?_⟩
    · have h1 := hind (t + 1) ht
      have h2 := hind t (Nat.le_of_lt ht)
      rw [List.take_succ_eq_append_getElem ht, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← h2, ← Nat.add_assoc] at h1
      simpa [List.getD_eq_getElem?_getD, ht] using h1
    · have hfull := hind ws.length le_rfl
      rw [List.take_length, hpar] at hfull
      exact hfull

/-- Integer scalar factor of a zero-arity `ZH_π` generator (`1` for non-empty leg lists). -/
@[expose] def scalarFactorOfRaw (rn : RawZHNode) : ℤ :=
  if rn.1.1 then
    if rn.1.2 then
      if rn.2.1.isEmpty then (if rn.2.2.2 then -1 else 0) else 1
    else 1
  else
    if rn.2.1.isEmpty then (if rn.2.2.1.emod 2 == 0 then 2 else 0) else 1

theorem scalarFactorOfRaw_eq_ite (rn : RawZHNode) :
    scalarFactorOfRaw rn =
      if rn.1.1 then
        if rn.1.2 then if rn.2.1.isEmpty then (if rn.2.2.2 then -1 else 0) else 1 else 1
      else
        if rn.2.1.isEmpty then (if rn.2.2.1.emod 2 == 0 then 2 else 0) else 1 := rfl

private def scalarFactorOfNode {W : ℕ} (nd : ZHFragNode 0 W) : ℤ :=
  scalarFactorOfRaw (rawOfZHFragNode nd)

/-- `3-CNF` step clauses encoding one `ZH_π` generator and updating the sign accumulator bit. -/
@[expose] def stepClausesRaw (W S idx : ℕ) (rn : RawZHNode) : CNF ℕ :=
  let base := W + 1 + S * idx
  let uIn := if idx = 0 then W else W + 1 + S * (idx - 1)
  let uOut := base
  let vs := rn.2.1
  if rn.1.1 then
    if rn.1.2 then
      match vs with
      | [] => eqTwoClauses uIn uOut ++ pinFalseClauses (base + 1) (S - 1)
      | w₀ :: rest =>
        if rn.2.2.2 then
          let b := base + 1
          let fwd := (w₀ :: rest).map fun w ↦ [(b, false), (w, true)]
          let bwd := [(b, true) :: ((w₀ :: rest).map fun w ↦ (w, false))]
          fwd ++ bwd ++ xorThreeClauses uOut uIn b ++ pinFalseClauses (base + 2) (S - 2)
        else
          [((w₀ :: rest).map fun w ↦ (w, false))] ++ eqTwoClauses uIn uOut ++
            pinFalseClauses (base + 1) (S - 1)
    else
      eqTwoClauses uIn uOut ++ parityChainClauses (base + 1) vs rn.2.2.2 ++
        pinFalseClauses (base + 2 + vs.length) (S - (vs.length + 2))
  else
    match vs with
    | [] => eqTwoClauses uIn uOut ++ pinFalseClauses (base + 1) (S - 1)
    | w₀ :: rest =>
      let eqs := rest.flatMap fun w ↦ eqTwoClauses w₀ w
      let sgn := if rn.2.2.1.emod 2 == 0 then eqTwoClauses uIn uOut
        else xorThreeClauses uOut uIn w₀
      eqs ++ sgn ++ pinFalseClauses (base + 1) (S - 1)

theorem stepClausesRaw_eq_ite (W S idx : ℕ) (rn : RawZHNode) :
    stepClausesRaw W S idx rn =
      let base := W + 1 + S * idx
      let uIn := if idx = 0 then W else W + 1 + S * (idx - 1)
      let uOut := base
      let vs := rn.2.1
      if rn.1.1 then
        if rn.1.2 then
          match vs with
          | [] => eqTwoClauses uIn uOut ++ pinFalseClauses (base + 1) (S - 1)
          | w₀ :: rest =>
            if rn.2.2.2 then
              let b := base + 1
              ((w₀ :: rest).map fun w ↦ [(b, false), (w, true)]) ++
                [(b, true) :: ((w₀ :: rest).map fun w ↦ (w, false))] ++
                xorThreeClauses uOut uIn b ++ pinFalseClauses (base + 2) (S - 2)
            else
              [((w₀ :: rest).map fun w ↦ (w, false))] ++ eqTwoClauses uIn uOut ++
                pinFalseClauses (base + 1) (S - 1)
        else
          eqTwoClauses uIn uOut ++ parityChainClauses (base + 1) vs rn.2.2.2 ++
            pinFalseClauses (base + 2 + vs.length) (S - (vs.length + 2))
      else
        match vs with
        | [] => eqTwoClauses uIn uOut ++ pinFalseClauses (base + 1) (S - 1)
        | w₀ :: rest =>
          (rest.flatMap fun w ↦ eqTwoClauses w₀ w) ++
            (if rn.2.2.1.emod 2 == 0 then eqTwoClauses uIn uOut
              else xorThreeClauses uOut uIn w₀) ++
            pinFalseClauses (base + 1) (S - 1) := rfl

private def stepClausesZHPi {W : ℕ} (S idx : ℕ) (nd : ZHFragNode 0 W) : CNF ℕ :=
  stepClausesRaw W S idx (rawOfZHFragNode nd)

/-- Tautological clauses `[(v, true), (v, false)]` forcing all `N` variables into `CNF.vars`. -/
@[expose] def tautClauses (N : ℕ) : CNF ℕ :=
  (List.range N).map fun v ↦ [(v, true), (v, false)]

theorem tautClauses_eq_map (N : ℕ) :
    tautClauses N = (List.range N).map fun v ↦ [(v, true), (v, false)] := rfl

/-- Raw polynomial-time compiler translating a `ZH_π` diagram into `(c, f₁, f₂)` for `#3SAT`. -/
@[expose] def zhPiToSharpThreeSATRaw (raw : ℕ × List RawZHNode) : ℤ × CNF ℕ × CNF ℕ :=
  let W := raw.1
  let M := raw.2.length
  let S := (raw.2.flatMap fun rn ↦ rn.2.1).length + 2
  let totalVars := W + 1 + S * M
  let uFinal := if M = 0 then W else W + 1 + S * (M - 1)
  let c := (raw.2.map scalarFactorOfRaw).prod
  let dummyRN : RawZHNode := ((false, false), ([], (0, false)))
  let core : CNF ℕ :=
    [(W, false)] ::
      ((List.range M).flatMap fun idx ↦ stepClausesRaw W S idx (raw.2.getD idx dummyRN)) ++
      tautClauses totalVars
  let g₁ := core ++ [[(uFinal, false)]]
  let g₂ := core ++ [[(uFinal, true)]]
  (c, toSharpThreeSAT g₁, toSharpThreeSAT g₂)

theorem zhPiToSharpThreeSATRaw_eq_tuple (raw : ℕ × List RawZHNode) :
    zhPiToSharpThreeSATRaw raw =
      let W := raw.1
      let M := raw.2.length
      let S := (raw.2.flatMap fun rn ↦ rn.2.1).length + 2
      let totalVars := W + 1 + S * M
      let uFinal := if M = 0 then W else W + 1 + S * (M - 1)
      let c := (raw.2.map scalarFactorOfRaw).prod
      let dummyRN : RawZHNode := ((false, false), ([], (0, false)))
      let core : CNF ℕ :=
        [(W, false)] ::
          ((List.range M).flatMap fun idx ↦ stepClausesRaw W S idx (raw.2.getD idx dummyRN)) ++
          tautClauses totalVars
      (c, toSharpThreeSAT (core ++ [[(uFinal, false)]]),
        toSharpThreeSAT (core ++ [[(uFinal, true)]])) := rfl

/-- Compiler mapping any `D : ZHFragDiagram 0` (`ZH_π`) into `(c, f₁, f₂)` where `c : ℤ` is the
product of `0`-legged scalar nodes and `f₁, f₂ : CNF ℕ` are `3-CNF` formulas whose model-count
difference `c * (#(f₁) - #(f₂))` equals `D.toZHDiagram.eval` (**Theorem 4**). -/
@[expose] def zhPiToSharpThreeSAT (D : ZHFragDiagram 0) : ℤ × CNF ℕ × CNF ℕ :=
  zhPiToSharpThreeSATRaw (rawOfZHFragDiagram 0 D)

private lemma flatMap_legs_length_eq_sum (D : ZHFragDiagram 0) :
    ((rawOfZHFragDiagram 0 D).2.flatMap fun rn ↦ rn.2.1).length =
      (D.nodes.map nodeLegLen).sum := by
  simp only [rawOfZHFragDiagram_eq, List.flatMap_map]
  induction D.nodes with
  | nil => rfl
  | cons nd rest ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    cases nd <;> simp [nodeLegLen]

private lemma vars_subset_stepClausesZHPi {W S idx M : ℕ} (hidx : idx < M)
    (nd : ZHFragNode 0 W) (hleg : nodeLegLen nd + 2 ≤ S) :
    ∀ v ∈ (stepClausesZHPi S idx nd).vars, v < W + 1 + S * M := by
  have hbase : W + 1 + S * idx + S ≤ W + 1 + S * M := by
    have : S * (idx + 1) ≤ S * M := Nat.mul_le_mul_left S hidx
    linarith
  have huIn : (if idx = 0 then W else W + 1 + S * (idx - 1)) < W + 1 + S * M := by
    split_ifs with h0
    · omega
    · have : S * (idx - 1) < S * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  have huOut : W + 1 + S * idx < W + 1 + S * M := by omega
  have hmem_eq : ∀ {a b v : ℕ}, v ∈ (eqTwoClauses a b).vars → v = a ∨ v = b := by
    intro a b v hv; simp [eqTwoClauses, cnf_vars_eq_flatMap] at hv; tauto
  have hmem_xor : ∀ {o a b v : ℕ}, v ∈ (xorThreeClauses o a b).vars → v = o ∨ v = a ∨ v = b := by
    intro o a b v hv; simp [xorThreeClauses, cnf_vars_eq_flatMap] at hv; tauto
  have hmem_pin : ∀ {st cnt v : ℕ}, v ∈ (pinFalseClauses st cnt).vars → v < st + cnt := by
    intro st cnt v hv
    simp only [pinFalseClauses, cnf_vars_eq_flatMap, List.mem_flatMap, List.mem_map,
      List.mem_range] at hv
    rcases hv with ⟨_, ⟨t, ht, rfl⟩, hv⟩
    simp at hv; omega
  intro v hv
  unfold stepClausesZHPi at hv
  cases nd with
  | zSpider legs m =>
    cases legs with
    | nil =>
      simp only [rawOfZHFragNode_zSpider, stepClausesRaw, List.map_nil, Bool.false_eq_true,
        ↓reduceIte, cnf_vars_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rcases hmem_eq h1 with rfl | rfl <;> assumption
      · exact (hmem_pin h2).trans_le (by omega)
    | cons w₀ rest =>
      simp only [rawOfZHFragNode_zSpider, stepClausesRaw, List.map_cons, Bool.false_eq_true,
        ↓reduceIte, cnf_vars_append, List.mem_append] at hv
      rcases hv with (h1 | h2) | h3
      · simp only [cnf_vars_eq_flatMap, List.mem_flatMap, List.mem_map] at h1
        rcases h1 with ⟨cl, ⟨_, ⟨w, _, rfl⟩, hcl'⟩, hvcl⟩
        rcases hmem_eq (mem_cnf_vars_flatMap.mpr ⟨cl, hcl', hvcl⟩) with rfl | rfl
        · exact w₀.2.trans (by omega)
        · exact w.2.trans (by omega)
      · by_cases hm : (m.emod 2 == 0) = true
        · rw [ite_eq_left hm] at h2
          rcases hmem_eq h2 with rfl | rfl <;> assumption
        · rw [ite_eq_right hm] at h2
          rcases hmem_xor h2 with rfl | rfl | rfl
          · exact huOut
          · exact huIn
          · exact w₀.2.trans (by omega)
      · exact (hmem_pin h3).trans_le (by omega)
  | xSpider legs isPi =>
    dsimp only [nodeLegLen] at hleg
    simp only [rawOfZHFragNode_xSpider, stepClausesRaw, ↓reduceIte, Bool.false_eq_true,
      cnf_vars_append, List.mem_append] at hv
    rcases hv with (h1 | h2) | h3
    · rcases hmem_eq h1 with rfl | rfl <;> assumption
    · unfold parityChainClauses at h2
      simp only [cnf_vars_cons, cnf_vars_append, List.mem_append, clauseVars_cons,
        clauseVars_nil, List.singleton_append, List.mem_cons] at h2
      rcases h2 with (rfl | hmid) | hlast
      · omega
      · simp only [cnf_vars_eq_flatMap, List.mem_flatMap] at hmid
        rcases hmid with ⟨cl, ⟨t, ht, hcl'⟩, hvcl⟩
        simp only [List.mem_range] at ht
        rcases hmem_xor (mem_cnf_vars_flatMap.mpr ⟨cl, hcl', hvcl⟩) with rfl | rfl | rfl
        · simp only [List.length_map] at ht; omega
        · simp only [List.length_map] at ht; omega
        · simp only [List.length_map] at ht
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]
          exact legs[t].2.trans (by omega)
      · have hv_eq : v = W + 1 + S * idx + 1 + (legs.map Fin.val).length := by
          simpa [cnf_vars_cons, CNF.vars] using hlast
        rw [hv_eq, List.length_map]; omega
    · have hp := hmem_pin h3
      simp only [List.length_map] at hp; omega
  | hBox legs isNegOne =>
    cases legs with
    | nil =>
      simp only [rawOfZHFragNode_hBox, stepClausesRaw, List.map_nil, ↓reduceIte,
        cnf_vars_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rcases hmem_eq h1 with rfl | rfl <;> assumption
      · exact (hmem_pin h2).trans_le (by omega)
    | cons w₀ rest =>
      cases isNegOne
      · simp only [rawOfZHFragNode_hBox, stepClausesRaw, List.map_cons, ↓reduceIte,
          Bool.false_eq_true, cnf_vars_append, List.mem_append] at hv
        rcases hv with (h1 | h2) | h3
        · rw [cnf_vars_cons] at h1
          simp only [CNF.vars, List.flatten_nil, List.map_nil, List.append_nil, clauseVars_eq_map,
            List.map_cons, List.map_map, Function.comp_def, List.mem_cons, List.mem_map] at h1
          rcases h1 with rfl | ⟨w, _, rfl⟩
          · exact w₀.2.trans (by omega)
          · exact w.2.trans (by omega)
        · rcases hmem_eq h2 with rfl | rfl <;> assumption
        · exact (hmem_pin h3).trans_le (by omega)
      · dsimp only [nodeLegLen, List.length_cons] at hleg
        simp only [rawOfZHFragNode_hBox, stepClausesRaw, List.map_cons, ↓reduceIte,
          cnf_vars_append, List.mem_append] at hv
        rcases hv with (((h1 | h2) | h3) | h4)
        · rw [cnf_vars_eq_flatMap, List.mem_flatMap] at h1
          rcases h1 with ⟨cl, hcl, hv1⟩
          simp only [List.mem_cons, List.mem_map] at hcl
          rcases hcl with rfl | ⟨_, ⟨w, _, rfl⟩, rfl⟩
          · simp only [clauseVars_cons, clauseVars_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hv1
            rcases hv1 with rfl | rfl
            · omega
            · exact w₀.2.trans (by omega)
          · simp only [clauseVars_cons, clauseVars_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hv1
            rcases hv1 with rfl | rfl
            · omega
            · exact w.2.trans (by omega)
        · rw [cnf_vars_cons] at h2
          simp only [CNF.vars, List.flatten_nil, List.map_nil, List.append_nil, clauseVars_eq_map,
            List.map_cons, List.map_map, Function.comp_def, List.mem_cons, List.mem_map] at h2
          rcases h2 with rfl | rfl | ⟨w, _, rfl⟩
          · omega
          · exact w₀.2.trans (by omega)
          · exact w.2.trans (by omega)
        · rcases hmem_xor h3 with rfl | rfl | rfl
          · exact huOut
          · exact huIn
          · omega
        · exact (hmem_pin h4).trans_le (by omega)

private def isZeroLegScalar {W : ℕ} : ZHFragNode 0 W → Bool
  | .zSpider [] _ => true
  | .hBox [] _ => true
  | _ => false

private lemma zeroLegScalar_eval {W : ℕ} (nd : ZHFragNode 0 W) (σ : Fin W → Bool)
    (h0 : isZeroLegScalar nd = true) :
    nd.toZHNode.eval σ = (scalarFactorOfNode nd : ℂ) := by
  cases nd with
  | zSpider legs m =>
    rcases legs with _ | ⟨w, rest⟩
    · simp only [ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk, List.length_nil,
        ZHGenKind.eval_zSpider, zSpiderTensor_zero, scalarFactorOfNode, rawOfZHFragNode_zSpider,
        scalarFactorOfRaw, pow_zero, div_one, List.map_nil, List.isEmpty_nil, Bool.false_eq_true,
        ↓reduceIte]
      rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
      · have hm0' : m.emod 2 = 0 := hm0
        have hexp : Complex.exp (Complex.I * ((m : ℂ) * Real.pi)) = 1 := by
          have : Complex.I * ((m : ℂ) * Real.pi) = (m.ediv 2 : ℂ) * (2 * Real.pi * Complex.I) := by
            have hmZ : m = 2 * m.ediv 2 := by
              have h1 := Int.mul_ediv_add_emod m 2
              change m = 2 * (m / 2); change m % 2 = 0 at hm0; omega
            have hmC : (m : ℂ) = 2 * (m.ediv 2 : ℂ) := by exact_mod_cast hmZ
            rw [hmC]; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        push_cast; rw [hexp]; simp [hm0']; norm_num
      · have hm1' : m.emod 2 = 1 := hm1
        have hexp : Complex.exp (Complex.I * ((m : ℂ) * Real.pi)) = -1 := by
          have : Complex.I * ((m : ℂ) * Real.pi) =
              (m.ediv 2 : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
            have hmZ : m = 2 * m.ediv 2 + 1 := by
              have h1 := Int.mul_ediv_add_emod m 2
              change m = 2 * (m / 2) + 1; change m % 2 = 1 at hm1; omega
            have hmC : (m : ℂ) = 2 * (m.ediv 2 : ℂ) + 1 := by exact_mod_cast hmZ
            rw [hmC]; ring
          rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
            Complex.exp_pi_mul_I]
        push_cast; rw [hexp]; simp [hm1']
    · simp [isZeroLegScalar] at h0
  | xSpider legs isPi => simp [isZeroLegScalar] at h0
  | hBox legs isNegOne =>
    rcases legs with _ | ⟨w, rest⟩
    · cases isNegOne <;>
        simp [scalarFactorOfNode, scalarFactorOfRaw]
    · simp [isZeroLegScalar] at h0

private def nonScalarNodeSign {W : ℕ} (nd : ZHFragNode 0 W) (σ : Fin W → Bool) : Option Bool :=
  match nd with
  | .zSpider [] _ => some false
  | .zSpider (w₀ :: rest) m =>
    if rest.all (fun w ↦ σ w == σ w₀) then
      some (decide (m.emod 2 ≠ 0) && σ w₀)
    else none
  | .xSpider legs isPi =>
    if legs.foldl (fun b w ↦ b != σ w) false == isPi then some false else none
  | .hBox [] _ => some false
  | .hBox (w₀ :: rest) false =>
    if (w₀ :: rest).any (fun w ↦ !(σ w)) then some false else none
  | .hBox (w₀ :: rest) true =>
    some ((w₀ :: rest).all fun w ↦ σ w)

private lemma nonScalarNodeSign_spec {W : ℕ} (nd : ZHFragNode 0 W) (σ : Fin W → Bool) :
    (if isZeroLegScalar nd then (1 : ℂ) else nd.toZHNode.eval σ) =
      match nonScalarNodeSign nd σ with
      | none => 0
      | some false => 1
      | some true => -1 := by
  cases nd with
  | zSpider legs m =>
    rcases legs with _ | ⟨w₀, rest⟩
    · simp [isZeroLegScalar, nonScalarNodeSign]
    · rw [ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk, ZHGenKind.eval_zSpider, zSpiderTensor_eq_ite]
      dsimp only [isZeroLegScalar, nonScalarNodeSign]
      simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, div_one]
      by_cases hall_eq : ∀ w ∈ rest, σ w = σ w₀
      · have hb : (rest.all fun w ↦ σ w == σ w₀) = true := by
          rw [List.all_eq_true]; intro w hw; simp [hall_eq w hw]
        rw [ite_eq_left hb]
        cases hw0 : σ w₀
        · have hf : ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = false := by
            rintro ⟨_ | k, hk⟩
            · exact hw0
            · exact (hall_eq _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hk))).trans hw0
          have hnt : ¬ ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = true := fun h ↦ by
            have := h ⟨0, Nat.zero_lt_succ _⟩; simp [hw0] at this
          rw [ite_eq_left hf, ite_eq_right hnt]; simp
        · have ht : ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = true := by
            rintro ⟨_ | k, hk⟩
            · exact hw0
            · exact (hall_eq _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hk))).trans hw0
          have hnf : ¬ ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = false := fun h ↦ by
            have := h ⟨0, Nat.zero_lt_succ _⟩; simp [hw0] at this
          rw [ite_eq_right hnf, ite_eq_left ht, zero_add]
          rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
          · have hm0' : m.emod 2 = 0 := hm0
            have hexp : Complex.exp (Complex.I * ((m : ℂ) * Real.pi)) = 1 := by
              have : Complex.I * ((m : ℂ) * Real.pi) =
                  (m.ediv 2 : ℂ) * (2 * Real.pi * Complex.I) := by
                have hmZ : m = 2 * m.ediv 2 := by
                  have h1 := Int.mul_ediv_add_emod m 2
                  change m = 2 * (m / 2); change m % 2 = 0 at hm0; omega
                have hmC : (m : ℂ) = 2 * (m.ediv 2 : ℂ) := by exact_mod_cast hmZ
                rw [hmC]; ring
              rw [this, Complex.exp_int_mul_two_pi_mul_I]
            push_cast; rw [hexp]; simp [hm0']
          · have hm1' : m.emod 2 = 1 := hm1
            have hexp : Complex.exp (Complex.I * ((m : ℂ) * Real.pi)) = -1 := by
              have : Complex.I * ((m : ℂ) * Real.pi) =
                  (m.ediv 2 : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
                have hmZ : m = 2 * m.ediv 2 + 1 := by
                  have h1 := Int.mul_ediv_add_emod m 2
                  change m = 2 * (m / 2) + 1; change m % 2 = 1 at hm1; omega
                have hmC : (m : ℂ) = 2 * (m.ediv 2 : ℂ) + 1 := by exact_mod_cast hmZ
                rw [hmC]; ring
              rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
                Complex.exp_pi_mul_I]
            push_cast; rw [hexp]; simp [hm1']
      · obtain ⟨w, hw, hne⟩ := not_forall.mp hall_eq |> fun h ↦ by push Not at h; exact h
        have hb : (rest.all fun w ↦ σ w == σ w₀) = false :=
          List.all_eq_false.mpr ⟨w, hw, by simp [hne]⟩
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        have hnf : ¬ ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = false := fun h ↦
          hne ((h ⟨k + 1, Nat.succ_lt_succ hk⟩).trans (h ⟨0, Nat.zero_lt_succ _⟩).symm)
        have hnt : ¬ ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = true := fun h ↦
          hne ((h ⟨k + 1, Nat.succ_lt_succ hk⟩).trans (h ⟨0, Nat.zero_lt_succ _⟩).symm)
        rw [ite_eq_right hnf, ite_eq_right hnt]; norm_num
  | xSpider legs isPi =>
    simp only [isZeroLegScalar, Bool.false_eq_true, ↓reduceIte, nonScalarNodeSign,
      ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk, ZHGenKind.eval_xSpider]
    rw [xSpiderTensor_eq_parity isPi (fun i : Fin legs.length ↦ σ legs[i]),
      foldl_bne_map legs σ false]
    by_cases h : (legs.foldl (fun b w ↦ b != σ w) false == isPi) = true <;> simp [h]
  | hBox legs isNegOne =>
    rcases legs with _ | ⟨w₀, rest⟩
    · simp [isZeroLegScalar, nonScalarNodeSign]
    · cases isNegOne
      · rw [ZHFragNode.toZHNode_hBox, ZHNode.eval_mk, ZHGenKind.eval_hBox, hBoxTensor_eq_ite]
        dsimp only [isZeroLegScalar, nonScalarNodeSign]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases ht : ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = true
        · have hany : ((w₀ :: rest).any fun w ↦ !(σ w)) = false := by
            rw [List.any_eq_false]
            intro w hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hti : σ (w₀ :: rest)[i] = true := ht ⟨i, hi⟩
            simp [hti]
          rw [ite_eq_left ht]; simp [hany]
        · obtain ⟨i, hi⟩ := not_forall.mp ht
          have hany : ((w₀ :: rest).any fun w ↦ !(σ w)) = true :=
            List.any_eq_true.mpr ⟨(w₀ :: rest)[i], List.getElem_mem i.2, by simpa using hi⟩
          rw [ite_eq_right ht]; simp [hany]
      · rw [ZHFragNode.toZHNode_hBox, ZHNode.eval_mk, ZHGenKind.eval_hBox, hBoxTensor_eq_ite]
        dsimp only [isZeroLegScalar, nonScalarNodeSign]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases ht : ∀ j : Fin (w₀ :: rest).length, σ (w₀ :: rest)[j] = true
        · have hall : ((w₀ :: rest).all fun w ↦ σ w) = true := by
            rw [List.all_eq_true]
            intro w hw; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            exact ht ⟨i, hi⟩
          rw [ite_eq_left ht]; simp [hall]
        · obtain ⟨i, hi⟩ := not_forall.mp ht
          have hall : ((w₀ :: rest).all fun w ↦ σ w) = false :=
            List.all_eq_false.mpr ⟨(w₀ :: rest)[i], List.getElem_mem i.2, by exact hi⟩
          rw [ite_eq_right ht]; simp [hall]

private def stepSliceAssignment {W : ℕ} (S : ℕ) (nd : ZHFragNode 0 W)
    (σW : Fin W → Bool) (sIn : Bool) (k : Fin S) : Bool :=
  match nd with
  | .zSpider [] _ => if k.1 = 0 then sIn else false
  | .zSpider (w₀ :: _) m =>
    if k.1 = 0 then sIn != (decide (m.emod 2 ≠ 0) && σW w₀) else false
  | .xSpider legs _ =>
    if k.1 = 0 then sIn
    else if k.1 ≤ legs.length + 1 then
      (legs.take (k.1 - 1)).foldl (fun b w ↦ b != σW w) false
    else false
  | .hBox [] _ => if k.1 = 0 then sIn else false
  | .hBox (_ :: _) false => if k.1 = 0 then sIn else false
  | .hBox (w₀ :: rest) true =>
    let allT := (w₀ :: rest).all fun w ↦ σW w
    if k.1 = 0 then sIn != allT
    else if k.1 = 1 then allT
    else false

private lemma stepSliceAssignment_zero {W S : ℕ} (hS : 0 < S) (nd : ZHFragNode 0 W)
    (σW : Fin W → Bool) (sIn sgn : Bool) (hsgn : nonScalarNodeSign nd σW = some sgn) :
    stepSliceAssignment S nd σW sIn ⟨0, hS⟩ = (sIn != sgn) := by
  cases nd with
  | zSpider legs m =>
    rcases legs with _ | ⟨w₀, rest⟩
    · rcases Option.some.inj hsgn with rfl; simp [stepSliceAssignment]
    · simp only [nonScalarNodeSign] at hsgn; split_ifs at hsgn with h
      rcases Option.some.inj hsgn with rfl; simp [stepSliceAssignment]
  | xSpider legs isPi =>
    simp only [nonScalarNodeSign] at hsgn; split_ifs at hsgn with h
    rcases Option.some.inj hsgn with rfl; simp [stepSliceAssignment]
  | hBox legs isNegOne =>
    rcases legs with _ | ⟨w₀, rest⟩
    · rcases Option.some.inj hsgn with rfl; simp [stepSliceAssignment]
    · cases isNegOne
      · simp only [nonScalarNodeSign] at hsgn; split_ifs at hsgn with h
        rcases Option.some.inj hsgn with rfl; simp [stepSliceAssignment]
      · rcases Option.some.inj hsgn with rfl; simp [stepSliceAssignment]

private lemma stepClausesZHPi_iff {W S idx : ℕ} (nd : ZHFragNode 0 W)
    (hleg : nodeLegLen nd + 2 ≤ S) (σ : ℕ → Bool) :
    (stepClausesZHPi S idx nd).eval σ = true ↔
      ∃ sgn : Bool,
        nonScalarNodeSign nd (fun i ↦ σ i.1) = some sgn ∧
        (∀ k : Fin S,
          σ (W + 1 + S * idx + k.1) =
            stepSliceAssignment S nd (fun i ↦ σ i.1)
              (σ (if idx = 0 then W else W + 1 + S * (idx - 1))) k) ∧
        σ (W + 1 + S * idx) =
          (σ (if idx = 0 then W else W + 1 + S * (idx - 1)) != sgn) := by
  set uIn := if idx = 0 then W else W + 1 + S * (idx - 1)
  set σW : Fin W → Bool := fun i ↦ σ i.1
  unfold stepClausesZHPi
  cases nd with
  | zSpider legs m =>
    rcases legs with _ | ⟨w₀, rest⟩
    · dsimp only [nodeLegLen, List.length_nil] at hleg
      simp only [rawOfZHFragNode_zSpider, stepClausesRaw, List.map_nil, Bool.false_eq_true,
        ↓reduceIte, CNF.eval_append, Bool.and_eq_true, eval_eqTwoClauses, eval_pinFalseClauses,
        nonScalarNodeSign, Option.some.injEq, exists_eq_left', Bool.bne_false, stepSliceAssignment]
      constructor
      · rintro ⟨hu, hpin⟩
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, hu.symm⟩
        dsimp only
        by_cases hk0 : k = 0
        · subst hk0; simpa using hu.symm
        · rw [ite_eq_right hk0]
          exact (congrArg σ (by omega)).trans (hpin (k - 1) (by omega))
      · rintro ⟨hall, hu⟩
        refine ⟨hu.symm, fun t ht ↦ ?_⟩
        have hk := hall ⟨t + 1, by omega⟩
        dsimp only at hk; rw [ite_eq_right (by omega)] at hk
        exact (congrArg σ (by omega)).trans hk
    · dsimp only [nodeLegLen, List.length_cons] at hleg
      simp only [rawOfZHFragNode_zSpider, stepClausesRaw, List.map_cons, Bool.false_eq_true,
        ↓reduceIte, CNF.eval_append, Bool.and_eq_true, eval_pinFalseClauses, nonScalarNodeSign,
        stepSliceAssignment]
      have heqs : CNF.eval σ ((rest.map Fin.val).flatMap fun w ↦ eqTwoClauses w₀.1 w) = true ↔
          (rest.all fun w ↦ σW w == σW w₀) = true := by
        rw [List.flatMap_map, CNF.eval_eq_true_iff, List.all_eq_true]
        constructor
        · intro h w hw
          have hsub : (eqTwoClauses w₀.1 w.1).eval σ = true :=
            (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦
              h c (List.mem_flatMap.mpr ⟨w, hw, hc⟩)
          have heq := (eval_eqTwoClauses σ w₀.1 w.1).mp hsub
          simp [σW, heq]
        · intro hall c hc
          obtain ⟨w, hw, hcw⟩ := List.mem_flatMap.mp hc
          have heq : σ w₀.1 = σ w.1 := (beq_iff_eq.mp (hall w hw)).symm
          exact (CNF.eval_eq_true_iff _ _).mp ((eval_eqTwoClauses σ w₀.1 w.1).mpr heq) c hcw
      have hsgn : CNF.eval σ (if m.emod 2 == 0 then eqTwoClauses uIn (W + 1 + S * idx)
          else xorThreeClauses (W + 1 + S * idx) uIn w₀.1) = true ↔
          σ (W + 1 + S * idx) = (σ uIn != (decide (m.emod 2 ≠ 0) && σW w₀)) := by
        by_cases hm : m.emod 2 = 0
        · simp only [hm, beq_self_eq_true, ↓reduceIte, eval_eqTwoClauses, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.bne_false]
          exact eq_comm
        · have hb : (m.emod 2 == 0) = false := beq_eq_false_iff_ne.mpr hm
          simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_xorThreeClauses, hm, ne_eq,
            not_false_eq_true, decide_true, Bool.true_and, σW]
      rw [heqs, hsgn]
      by_cases hall : (rest.all fun w ↦ σW w == σW w₀) = true
      · simp only [hall, true_and, ↓reduceIte, Option.some.injEq, exists_eq_left']
        constructor
        · rintro ⟨hu, hpin⟩
          refine ⟨fun ⟨k, hk⟩ ↦ ?_, hu⟩
          dsimp only
          by_cases hk0 : k = 0
          · subst hk0; simpa using hu
          · rw [ite_eq_right hk0]
            exact (congrArg σ (by omega)).trans (hpin (k - 1) (by omega))
        · rintro ⟨hslice, hu⟩
          refine ⟨hu, fun t ht ↦ ?_⟩
          have hk := hslice ⟨t + 1, by omega⟩
          dsimp only at hk; rw [ite_eq_right (by omega)] at hk
          exact (congrArg σ (by omega)).trans hk
      · simp [hall]
  | xSpider legs isPi =>
    dsimp only [nodeLegLen] at hleg
    simp only [rawOfZHFragNode_xSpider, stepClausesRaw, ↓reduceIte, Bool.false_eq_true,
      CNF.eval_append, Bool.and_eq_true, eval_eqTwoClauses, eval_parityChainClauses,
      eval_pinFalseClauses, nonScalarNodeSign, stepSliceAssignment]
    have hmap_fold : ∀ t, ((legs.map Fin.val).take t).foldl (fun b w ↦ b != σ w) false =
        (legs.take t).foldl (fun b w ↦ b != σW w) false := by
      intro t; rw [← List.map_take, List.foldl_map]
    have hfull_fold : (legs.map Fin.val).foldl (fun b w ↦ b != σ w) false =
        legs.foldl (fun b w ↦ b != σW w) false := by
      rw [List.foldl_map]
    simp only [List.length_map, hmap_fold, hfull_fold]
    by_cases hpar : legs.foldl (fun b w ↦ b != σW w) false = isPi
    · simp only [hpar, beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left',
        Bool.bne_false, and_true]
      constructor
      · rintro ⟨⟨hu, hchain⟩, hpin⟩
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, hu.symm⟩
        dsimp only
        by_cases hk0 : k = 0
        · subst hk0; simpa using hu.symm
        · rw [ite_eq_right hk0]
          by_cases hkle : k ≤ legs.length + 1
          · rw [ite_eq_left hkle]
            exact (congrArg σ (by omega)).trans (hchain (k - 1) (by omega))
          · rw [ite_eq_right hkle]
            exact (congrArg σ (by omega)).trans (hpin (k - (legs.length + 2)) (by omega))
      · rintro ⟨hslice, hu⟩
        refine ⟨⟨hu.symm, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
        · have hk := hslice ⟨t + 1, by omega⟩
          dsimp only at hk
          rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hk
          exact (congrArg σ (by omega)).trans hk
        · have hk := hslice ⟨legs.length + 2 + t, by omega⟩
          dsimp only at hk
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hk
          exact (congrArg σ (by omega)).trans hk
    · simp [hpar, beq_eq_false_iff_ne.mpr hpar]
  | hBox legs isNegOne =>
    rcases legs with _ | ⟨w₀, rest⟩
    · dsimp only [nodeLegLen, List.length_nil] at hleg
      simp only [rawOfZHFragNode_hBox, stepClausesRaw, List.map_nil, ↓reduceIte, CNF.eval_append,
        Bool.and_eq_true, eval_eqTwoClauses, eval_pinFalseClauses, nonScalarNodeSign,
        Option.some.injEq, exists_eq_left', Bool.bne_false, stepSliceAssignment]
      constructor
      · rintro ⟨hu, hpin⟩
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, hu.symm⟩
        dsimp only
        by_cases hk0 : k = 0
        · subst hk0; simpa using hu.symm
        · rw [ite_eq_right hk0]
          exact (congrArg σ (by omega)).trans (hpin (k - 1) (by omega))
      · rintro ⟨hall, hu⟩
        refine ⟨hu.symm, fun t ht ↦ ?_⟩
        have hk := hall ⟨t + 1, by omega⟩
        dsimp only at hk; rw [ite_eq_right (by omega)] at hk
        exact (congrArg σ (by omega)).trans hk
    · dsimp only [nodeLegLen, List.length_cons] at hleg
      cases isNegOne
      · simp only [rawOfZHFragNode_hBox, stepClausesRaw, List.map_cons, ↓reduceIte,
          Bool.false_eq_true, CNF.eval_append, Bool.and_eq_true, eval_eqTwoClauses,
          eval_pinFalseClauses, nonScalarNodeSign, stepSliceAssignment]
        have hcl :
            CNF.eval σ [(w₀.1, false) :: List.map (fun w ↦ (w, false)) (List.map Fin.val rest)] =
              true ↔ ((w₀ :: rest).any fun w ↦ !(σW w)) = true := by
          have h1 : ((w₀.1, false) :: List.map (fun w ↦ (w, false)) (List.map Fin.val rest)) =
              (w₀ :: rest).map (fun w ↦ (w.1, false)) := by simp [List.map_map]
          rw [h1]
          simp [CNF.eval, clause_eval_eq_any, List.any_map, Function.comp_def, σW]
        rw [hcl]
        by_cases hany : ((w₀ :: rest).any fun w ↦ !(σW w)) = true
        · simp only [hany, true_and, ↓reduceIte, Option.some.injEq, exists_eq_left',
            Bool.bne_false]
          constructor
          · rintro ⟨hu, hpin⟩
            refine ⟨fun ⟨k, hk⟩ ↦ ?_, hu.symm⟩
            dsimp only
            by_cases hk0 : k = 0
            · subst hk0; simpa using hu.symm
            · rw [ite_eq_right hk0]
              exact (congrArg σ (by omega)).trans (hpin (k - 1) (by omega))
          · rintro ⟨hslice, hu⟩
            refine ⟨hu.symm, fun t ht ↦ ?_⟩
            have hk := hslice ⟨t + 1, by omega⟩
            dsimp only at hk; rw [ite_eq_right (by omega)] at hk
            exact (congrArg σ (by omega)).trans hk
        · simp [hany]
      · simp only [rawOfZHFragNode_hBox, stepClausesRaw, List.map_cons, ↓reduceIte,
          CNF.eval_append, Bool.and_eq_true, eval_xorThreeClauses, eval_pinFalseClauses,
          nonScalarNodeSign, Option.some.injEq, exists_eq_left', stepSliceAssignment]
        set allT := (w₀ :: rest).all fun w ↦ σW w
        have hmap_eq1 :
            ([(W + 1 + S * idx + 1, false), (w₀.1, true)] ::
              List.map (fun w ↦ [(W + 1 + S * idx + 1, false), (w, true)])
                (List.map Fin.val rest)) =
            ((w₀ :: rest).map fun w ↦ [(W + 1 + S * idx + 1, false), (w.1, true)]) := by
          simp [List.map_map]
        have hmap_eq2 :
            ((w₀.1, false) :: List.map (fun w ↦ (w, false)) (List.map Fin.val rest)) =
            ((w₀ :: rest).map fun w ↦ (w.1, false)) := by
          simp [List.map_map]
        rw [hmap_eq1, hmap_eq2]
        have hconj :
            (CNF.eval σ ((w₀ :: rest).map fun w ↦ [(W + 1 + S * idx + 1, false), (w.1, true)]) =
                true ∧
              CNF.eval σ [(W + 1 + S * idx + 1, true) ::
                ((w₀ :: rest).map fun w ↦ (w.1, false))] = true) ↔
            σ (W + 1 + S * idx + 1) = allT := by
          rw [CNF.eval_eq_true_iff]
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Clause.eval_cons, Literal.eval,
            beq_true]
          have hcl_rest : Clause.eval σ ((w₀ :: rest).map fun w ↦ (w.1, false)) = !allT := by
            rw [clause_eval_eq_any, List.any_map]
            dsimp [allT, Function.comp_def]
            have hany_not : ∀ l : List (Fin W),
                (l.any fun x ↦ !(σW x)) = !(l.all fun w ↦ σW w) := by
              intro l; induction l with
              | nil => rfl
              | cons a as ih => simp [ih]
            exact hany_not (w₀ :: rest)
          rw [hcl_rest]
          constructor
          · rintro ⟨hfwd, hbwd⟩
            cases hb : σ (W + 1 + S * idx + 1)
            · simp [hb] at hbwd; simp [hbwd]
            · have hall' : allT = true :=
                List.all_eq_true.mpr fun w hw ↦ by
                  simpa [Clause.eval, Literal.eval, hb] using hfwd w hw
              simp [hall']
          · intro heq; rw [heq]
            refine ⟨fun w hw ↦ ?_, by cases allT <;> simp⟩
            by_cases ha : allT = true
            · have hw' : σ w.1 = true := List.all_eq_true.mp ha w hw
              simp [Clause.eval, ha, hw']
            · simp [Clause.eval, ha]
        rw [hconj]
        constructor
        · rintro ⟨⟨hb, hu⟩, hpin⟩
          rw [hb] at hu
          refine ⟨fun ⟨k, hk⟩ ↦ ?_, hu⟩
          dsimp only
          by_cases hk0 : k = 0
          · subst hk0; simpa using hu
          · rw [ite_eq_right hk0]
            by_cases hk1 : k = 1
            · subst hk1; simpa using hb
            · rw [ite_eq_right hk1]
              exact (congrArg σ (by omega)).trans (hpin (k - 2) (by omega))
        · rintro ⟨hslice, hu⟩
          have hb : σ (W + 1 + S * idx + 1) = allT := by simpa using hslice ⟨1, by omega⟩
          refine ⟨⟨hb, by rwa [hb]⟩, fun t ht ↦ ?_⟩
          have hk := hslice ⟨t + 2, by omega⟩
          dsimp only at hk
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hk
          exact (congrArg σ (by omega)).trans hk

/-- Exact correctness of `zhPiToSharpThreeSAT`: `D.toZHDiagram.eval = c * (#(f₁) - #(f₂))`. -/
theorem zhPiToSharpThreeSAT_spec (D : ZHFragDiagram 0) :
    let (c, f₁, f₂) := zhPiToSharpThreeSAT D
    D.toZHDiagram.eval = (c : ℂ) * ((SharpThreeSAT f₁ : ℂ) - (SharpThreeSAT f₂ : ℂ)) := by
  unfold zhPiToSharpThreeSAT zhPiToSharpThreeSATRaw
  rw [flatMap_legs_length_eq_sum, rawOfZHFragDiagram_eq]
  dsimp only
  simp only [List.length_map, List.map_map, Function.comp_def]
  set W := D.numWires
  set M := D.nodes.length
  set S := (D.nodes.map nodeLegLen).sum + 2
  set N := W + 1 + S * M
  set uFinal := if M = 0 then W else W + 1 + S * (M - 1)
  set c := (D.nodes.map scalarFactorOfNode).prod
  have hsteps_eq :
      ((List.range M).flatMap fun idx ↦
        stepClausesRaw W S idx
          ((D.nodes.map rawOfZHFragNode).getD idx ((false, false), ([], (0, false))))) =
      (List.finRange M).flatMap fun idx ↦ stepClausesZHPi S idx.1 D.nodes[idx.1] := by
    rw [← map_val_finRange M, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun idx _ ↦ ?_)
    have hget : (D.nodes.map rawOfZHFragNode).getD idx.1 ((false, false), ([], (0, false))) =
        rawOfZHFragNode D.nodes[idx.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem idx.2]
      rfl
    rw [hget]; rfl
  rw [hsteps_eq]
  change D.toZHDiagram.eval = (c : ℂ) * (_ - _)
  set stepsCNF : CNF ℕ :=
    (List.finRange M).flatMap fun idx ↦ stepClausesZHPi S idx.1 D.nodes[idx.1]
  set core : CNF ℕ := [(W, false)] :: stepsCNF ++ tautClauses N
  rw [sharpThreeSAT_toSharpThreeSAT, sharpThreeSAT_toSharpThreeSAT]
  unfold SharpSAT
  have hS_pos : 0 < S := Nat.succ_pos _
  have hslice_lt_N : ∀ {m k : ℕ}, m < M → k < S → W + 1 + S * m + k < N := by
    intro m k hm hk
    have hmul : S * m + S ≤ S * M := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left S hm
    dsimp [N]; omega
  have hleg_bound : ∀ idx : Fin M, nodeLegLen D.nodes[idx.1] + 2 ≤ S := fun idx ↦ by
    have hle : nodeLegLen D.nodes[idx.1] ≤ (D.nodes.map nodeLegLen).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem idx.2))
    dsimp [S]; omega
  have huFinal_lt : uFinal < N := by
    dsimp [uFinal, N]; split_ifs
    · omega
    · have : S * (M - 1) < S * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  have hcore_vars : ∀ v ∈ core.vars, v < N := by
    intro v hv
    simp only [core, cnf_vars_cons, cnf_vars_append, List.mem_append, clauseVars_cons,
      clauseVars_nil, List.singleton_append, List.mem_cons] at hv
    rcases hv with (rfl | hstep) | htaut
    · dsimp [N]; omega
    · simp only [stepsCNF, cnf_vars_eq_flatMap, List.mem_flatMap] at hstep
      rcases hstep with ⟨cl, hcl, hvcl⟩
      simp only [List.mem_finRange, true_and] at hcl
      rcases hcl with ⟨idx, hcl'⟩
      exact vars_subset_stepClausesZHPi idx.2 D.nodes[idx.1] (hleg_bound idx) v
        (mem_cnf_vars_flatMap.mpr ⟨cl, hcl', hvcl⟩)
    · simp only [tautClauses, cnf_vars_eq_flatMap, List.mem_flatMap, List.mem_map,
        List.mem_range] at htaut
      rcases htaut with ⟨_, ⟨u, hu, rfl⟩, hvu⟩
      have hvu' : v = u := by simpa using hvu
      subst hvu'; exact hu
  have hg_vars_eq : ∀ b : Bool, (core ++ [[(uFinal, b)]]).vars.toFinset = Finset.range N := by
    intro b; ext v; simp only [List.mem_toFinset, Finset.mem_range]
    constructor
    · intro hv
      rw [cnf_vars_append, List.mem_append] at hv
      rcases hv with hc | hu
      · exact hcore_vars v hc
      · have hvu : v = uFinal := by simpa [cnf_vars_cons, CNF.vars] using hu
        rw [hvu]; exact huFinal_lt
    · intro hv
      rw [cnf_vars_append, List.mem_append]; left
      simp only [core, cnf_vars_cons, cnf_vars_append, List.mem_append]; right
      simp only [tautClauses, cnf_vars_eq_flatMap, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨[(v, true), (v, false)], ⟨v, hv, rfl⟩, by simp⟩
  have hg_count : ∀ b : Bool,
       (core ++ [[(uFinal, b)]]).modelCount =
         (Finset.univ.filter fun τ : Fin N → Bool ↦
           (core ++ [[(uFinal, b)]]).eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) =
             true).card := by
    intro b
    rw [← CNF.modelCountOn_vars, hg_vars_eq b]
    exact modelCount_eq_card_satisfying ⟨N, core ++ [[(uFinal, b)]]⟩
  rw [hg_count false, hg_count true]
  have heval_factor : D.toZHDiagram.eval =
      (c : ℂ) * ∑ σ : Fin W → Bool,
        (D.nodes.map fun nd ↦ if isZeroLegScalar nd then (1 : ℂ) else nd.toZHNode.eval σ).prod := by
    rw [ZHFragDiagram.toZHDiagram_eq, ZHDiagram.eval_eq_sum]
    dsimp only
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [List.map_map]; dsimp only [c]
    clear hg_count hg_vars_eq hcore_vars huFinal_lt hleg_bound hsteps_eq
    induction D.nodes with
    | nil => simp
    | cons nd rest ih =>
      simp only [List.map_cons, List.prod_cons, Int.cast_mul, Function.comp_apply]
      by_cases h0 : isZeroLegScalar nd = true
      · rw [ite_eq_left h0, zeroLegScalar_eval nd σ h0, ih]; ring
      · have h1 : scalarFactorOfNode nd = 1 := by
          cases nd with
          | zSpider l _ => rcases l with _ | _ <;> [simp [isZeroLegScalar] at h0; rfl]
          | xSpider _ _ => rfl
          | hBox l _ => rcases l with _ | _ <;> [simp [isZeroLegScalar] at h0; rfl]
        rw [ite_eq_right h0, h1, Int.cast_one, ih]; ring
  rw [heval_factor]; congr 1
  let stepFn (σ : Fin W → Bool) (acc : Option Bool) (nd : ZHFragNode 0 W) : Option Bool :=
    match acc, nonScalarNodeSign nd σ with
    | some b₁, some b₂ => some (b₁ != b₂)
    | _, _ => none
  let combineSign (ns : List (ZHFragNode 0 W)) (σ : Fin W → Bool) : Option Bool :=
    ns.foldl (stepFn σ) (some false)
  have hprod_sign : ∀ (ns : List (ZHFragNode 0 W)) (σ : Fin W → Bool),
      (ns.map fun nd ↦ if isZeroLegScalar nd then (1 : ℂ) else nd.toZHNode.eval σ).prod =
        match combineSign ns σ with
        | none => 0
        | some false => 1
        | some true => -1 := by
    intro ns σ
    have hgen : ∀ (init : Option Bool) (ns : List (ZHFragNode 0 W)),
        (match init with | none => (0 : ℂ) | some false => 1 | some true => -1) *
          (ns.map fun nd ↦ if isZeroLegScalar nd then (1 : ℂ) else nd.toZHNode.eval σ).prod =
        match ns.foldl (stepFn σ) init with
        | none => 0 | some false => 1 | some true => -1 := by
      intro init ns; induction ns generalizing init with
      | nil => simp
      | cons nd rest ih =>
        simp only [List.map_cons, List.prod_cons, List.foldl_cons, ← mul_assoc]
        rw [nonScalarNodeSign_spec nd σ]
        have hstep :
            (match init with | none => (0 : ℂ) | some false => 1 | some true => -1) *
              (match nonScalarNodeSign nd σ with
                | none => (0 : ℂ) | some false => 1 | some true => -1) =
            match stepFn σ init nd with
            | none => (0 : ℂ) | some false => 1 | some true => -1 := by
          dsimp only [stepFn]
          rcases init with _ | b₁; · simp
          rcases nonScalarNodeSign nd σ with _ | b₂; · simp
          cases b₁ <;> cases b₂ <;> simp
        rw [hstep, ih]
    simpa [combineSign] using hgen (some false) ns
  simp_rw [hprod_sign D.nodes]
  let projW (τ : Fin N → Bool) : Fin W → Bool := fun i ↦ τ ⟨i.1, by dsimp [N]; omega⟩
  have hcard_fiber : ∀ b : Bool,
      ((Finset.univ.filter fun τ : Fin N → Bool ↦
        (core ++ [[(uFinal, b)]]).eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) =
          true).card : ℂ) =
      ∑ σ : Fin W → Bool,
        ((Finset.univ.filter fun τ : Fin N → Bool ↦
          projW τ = σ ∧
          (core ++ [[(uFinal, b)]]).eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) =
            true).card : ℂ) := by
    intro b; norm_cast; rw [← Finset.card_biUnion]
    · congr 1; ext τ; simp
    · intro σ₁ _ σ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hcard_fiber false, hcard_fiber true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have htaut_true : ∀ f : ℕ → Bool, (tautClauses N).eval f = true := by
    intro f; rw [CNF.eval_eq_true_iff]; intro c hc
    simp only [tautClauses, List.mem_map, List.mem_range] at hc
    obtain ⟨v, _, rfl⟩ := hc; cases f v <;> simp [Clause.eval, Literal.eval]
  have hcore_eval : ∀ τ : Fin N → Bool, projW τ = σ →
      (core.eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) = true ↔
        τ ⟨W, by dsimp [N]; omega⟩ = false ∧
        ∀ idx : Fin M,
          (stepClausesZHPi S idx.1 D.nodes[idx.1]).eval
            (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) = true) := by
    intro τ _
    dsimp only [core]
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, Bool.and_eq_true]
    simp only [htaut_true, and_true]
    have hW0 : Clause.eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) [(W, false)] = true ↔
        τ ⟨W, by dsimp [N]; omega⟩ = false := by
      have hlt : W < N := by dsimp [N]; omega
      simp only [clause_eval_eq_any, List.any_cons, List.any_nil, Bool.or_false, dite_eq_left hlt]
      cases τ ⟨W, hlt⟩ <;> simp
    rw [hW0]
    refine and_congr_right fun _ ↦ ?_
    simp only [stepsCNF, CNF.eval_eq_true_iff, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨fun h idx c hc ↦ h c ⟨idx, hc⟩, fun h c ⟨idx, hc⟩ ↦ h idx c hc⟩
  rcases hcomb : combineSign D.nodes σ with _ | sgnTotal
  · have hex_none : ∃ idx : Fin M, nonScalarNodeSign D.nodes[idx.1] σ = none := by
      by_contra hall_some; push Not at hall_some
      have hfold_some : ∀ m ≤ M, (combineSign (D.nodes.take m) σ).isSome = true := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ih =>
          have hm_lt : m < M := Nat.lt_of_succ_le hm
          rw [List.take_succ_eq_append_getElem hm_lt]
          simp only [combineSign, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 := ih (Nat.le_of_lt hm_lt)
          have h2 := hall_some ⟨m, hm_lt⟩
          rcases hacc : (D.nodes.take m).foldl (stepFn σ) (some false) with _ | b₁
          · simp [combineSign, hacc] at h1
          · dsimp only [stepFn]
            rcases hns : nonScalarNodeSign D.nodes[m] σ with _ | b₂
            · exact (h2 hns).elim
            · rfl
      have hM_some := hfold_some M le_rfl
      rw [List.take_of_length_le le_rfl, hcomb] at hM_some
      simp at hM_some
    obtain ⟨idx₀, hidx₀⟩ := hex_none
    have hempty : ∀ b : Bool,
        (Finset.univ.filter fun τ : Fin N → Bool ↦
          projW τ = σ ∧
          (core ++ [[(uFinal, b)]]).eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) =
            true) = ∅ := by
      intro b; rw [Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨hproj, hev⟩ := (Finset.mem_filter.mp hτ).2
      rw [CNF.eval_append, Bool.and_eq_true, hcore_eval τ hproj] at hev
      have hstep := hev.1.2 idx₀
      have hextW : (fun i : Fin W ↦
          (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) i.1) = σ := by
        ext i; dsimp only; rw [dite_eq_left (by dsimp [N]; omega)]; exact congrFun hproj i
      obtain ⟨sgn, hsgn, _⟩ := (stepClausesZHPi_iff D.nodes[idx₀.1] (hleg_bound idx₀) _).mp hstep
      rw [hextW, hidx₀] at hsgn
      simp at hsgn
    rw [hempty false, hempty true]; simp
  · have hall_some : ∀ idx : Fin M, ∃ s : Bool, nonScalarNodeSign D.nodes[idx.1] σ = some s := by
      intro idx
      rcases hns : nonScalarNodeSign D.nodes[idx.1] σ with _ | s
      · exfalso
        have hnone_tail : ∀ ns : List (ZHFragNode 0 W), ns.foldl (stepFn σ) none = none := by
          intro ns; induction ns with
          | nil => rfl
          | cons _ _ ih => exact ih
        have hsplit :
            D.nodes = D.nodes.take idx.1 ++ D.nodes[idx.1] :: D.nodes.drop (idx.1 + 1) := by
          conv_lhs => rw [← List.take_append_drop idx.1 D.nodes]
          rw [List.drop_eq_getElem_cons idx.2]
        have hc : D.nodes.foldl (stepFn σ) (some false) = some sgnTotal := hcomb
        rw [hsplit, List.foldl_append, List.foldl_cons] at hc
        have hstep_none :
            stepFn σ ((D.nodes.take idx.1).foldl (stepFn σ) (some false)) D.nodes[idx.1] =
              none := by
          dsimp only [stepFn]; rw [hns]
          cases (D.nodes.take idx.1).foldl (stepFn σ) (some false) <;> rfl
        rw [hstep_none, hnone_tail] at hc
        simp at hc
      · exact ⟨s, rfl⟩
    let nodeSgn (idx : ℕ) : Bool :=
      if h : idx < M then (nonScalarNodeSign D.nodes[idx] σ).getD false else false
    have hnodeSgn_spec : ∀ idx : Fin M,
        nonScalarNodeSign D.nodes[idx.1] σ = some (nodeSgn idx.1) := by
      intro idx
      obtain ⟨s, hs⟩ := hall_some idx
      simp [nodeSgn, idx.2, hs]
    let cumSign (m : ℕ) : Bool := (List.range m).foldl (fun acc j ↦ acc != nodeSgn j) false
    have hcum_succ : ∀ m, cumSign (m + 1) = (cumSign m != nodeSgn m) := fun m ↦ by
      simp [cumSign, List.range_succ, List.foldl_append]
    have hcum_total : cumSign M = sgnTotal := by
      have hind : ∀ m ≤ M, combineSign (D.nodes.take m) σ = some (cumSign m) := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ih =>
          have hm_lt : m < M := Nat.lt_of_succ_le hm
          rw [List.take_succ_eq_append_getElem hm_lt]
          simp only [combineSign, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hprev := ih (Nat.le_of_lt hm_lt)
          dsimp only [combineSign] at hprev
          rw [hprev]
          dsimp only [stepFn]
          rw [hnodeSgn_spec ⟨m, hm_lt⟩, hcum_succ]
      have hM := hind M le_rfl
      rw [List.take_of_length_le le_rfl, hcomb] at hM
      exact Option.some.inj hM.symm
    let canonicalTau : Fin N → Bool := fun v ↦
      if hvW : v.1 < W then σ ⟨v.1, hvW⟩
      else if v.1 = W then false
      else
        let off := v.1 - (W + 1)
        let idx := off / S
        let k := off % S
        if hidx : idx < M then
          stepSliceAssignment S D.nodes[idx] σ (cumSign idx) ⟨k, Nat.mod_lt _ hS_pos⟩
        else false
    have hcanon_W : ∀ i : Fin W, canonicalTau ⟨i.1, by dsimp [N]; omega⟩ = σ i := fun i ↦ by
      simp [canonicalTau, i.2]
    have hcanon_atW : canonicalTau ⟨W, by dsimp [N]; omega⟩ = false := by simp [canonicalTau]
    have hcanon_slice : ∀ (idx : Fin M) (k : Fin S),
        canonicalTau ⟨W + 1 + S * idx.1 + k.1, hslice_lt_N idx.2 k.2⟩ =
        stepSliceAssignment S D.nodes[idx.1] σ (cumSign idx.1) k := by
      intro idx k
      have hnot_lt : ¬ (W + 1 + S * idx.1 + k.1 < W) := by omega
      have hnot_eq : W + 1 + S * idx.1 + k.1 ≠ W := by omega
      have hoff : (W + 1 + S * idx.1 + k.1) - (W + 1) = k.1 + S * idx.1 := by omega
      have hdiv : (k.1 + S * idx.1) / S = idx.1 := by
        rw [Nat.add_mul_div_left _ _ hS_pos, Nat.div_eq_of_lt k.2, zero_add]
      have hmod : (k.1 + S * idx.1) % S = k.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
      dsimp only [canonicalTau]
      rw [dite_eq_right hnot_lt, ite_eq_right hnot_eq]
      simp only [hoff, hdiv, hmod, idx.2, ↓reduceDIte]
    have hcanon_uIn : ∀ (m : ℕ) (hm : m ≤ M),
        canonicalTau ⟨if m = 0 then W else W + 1 + S * (m - 1), by
          dsimp [N]; split_ifs
          · omega
          · have : S * (m - 1) < S * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            omega⟩ = cumSign m := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; exact hcanon_atW
      · have hprev_lt : m - 1 < M := by omega
        have h1 := hcanon_slice ⟨m - 1, hprev_lt⟩ ⟨0, hS_pos⟩
        have h2 := stepSliceAssignment_zero hS_pos D.nodes[m - 1] σ (cumSign (m - 1))
          (nodeSgn (m - 1)) (hnodeSgn_spec ⟨m - 1, hprev_lt⟩)
        have h3 : cumSign m = (cumSign (m - 1) != nodeSgn (m - 1)) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, hcum_succ]
        have h12 := (h1.trans h2).trans h3.symm
        simpa [hm0] using h12
    have hcanon_core :
        core.eval (fun v ↦ if h : v < N then canonicalTau ⟨v, h⟩ else false) = true := by
      have hproj_c : projW canonicalTau = σ := funext hcanon_W
      rw [hcore_eval canonicalTau hproj_c]
      refine ⟨hcanon_atW, fun idx ↦ ?_⟩
      set extC : ℕ → Bool := fun v ↦ if h : v < N then canonicalTau ⟨v, h⟩ else false
      have hextCW : (fun i : Fin W ↦ extC i.1) = σ := by
        ext i; dsimp [extC]; rw [dite_eq_left (by dsimp [N]; omega)]; exact hcanon_W i
      rw [stepClausesZHPi_iff D.nodes[idx.1] (hleg_bound idx) extC, hextCW]
      have huIn_lt : (if idx.1 = 0 then W else W + 1 + S * (idx.1 - 1)) < N := by
        dsimp [N]; split_ifs
        · omega
        · have : S * (idx.1 - 1) < S * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
      have huIn_val : extC (if idx.1 = 0 then W else W + 1 + S * (idx.1 - 1)) = cumSign idx.1 := by
        dsimp [extC]; rw [dite_eq_left huIn_lt]; exact hcanon_uIn idx.1 (Nat.le_of_lt idx.2)
      refine ⟨nodeSgn idx.1, hnodeSgn_spec idx, fun k ↦ ?_, ?_⟩
      · rw [huIn_val]
        have hlt := hslice_lt_N idx.2 k.2
        dsimp [extC]; rw [dite_eq_left hlt]; exact hcanon_slice idx k
      · rw [huIn_val]
        have hlt : W + 1 + S * idx.1 < N := by simpa using hslice_lt_N idx.2 hS_pos
        dsimp [extC]; rw [dite_eq_left hlt]
        have hc0 : canonicalTau ⟨W + 1 + S * idx.1, hlt⟩ =
            stepSliceAssignment S D.nodes[idx.1] σ (cumSign idx.1) ⟨0, hS_pos⟩ := by
          simpa using hcanon_slice idx ⟨0, hS_pos⟩
        exact hc0.trans (stepSliceAssignment_zero hS_pos D.nodes[idx.1] σ (cumSign idx.1)
          (nodeSgn idx.1) (hnodeSgn_spec idx))
    have hcanon_unique : ∀ τ : Fin N → Bool,
        projW τ = σ →
        core.eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) = true →
        τ = canonicalTau := by
      intro τ hproj hcore_τ
      rw [hcore_eval τ hproj] at hcore_τ
      obtain ⟨hτW, hτ_steps⟩ := hcore_τ
      have hslice_eq : ∀ (m : ℕ) (hm : m < M),
          ∀ k : Fin S,
            τ ⟨W + 1 + S * m + k.1, hslice_lt_N hm k.2⟩ =
            canonicalTau ⟨W + 1 + S * m + k.1, hslice_lt_N hm k.2⟩ := by
        intro m
        refine Nat.strong_induction_on m fun m ih hm k ↦ ?_
        set extτ : ℕ → Bool := fun v ↦ if h : v < N then τ ⟨v, h⟩ else false
        have hextW : (fun i : Fin W ↦ extτ i.1) = σ := by
          ext i; dsimp [extτ]; rw [dite_eq_left (by dsimp [N]; omega)]; exact congrFun hproj i
        have hst := hτ_steps ⟨m, hm⟩
        rw [stepClausesZHPi_iff D.nodes[m] (hleg_bound ⟨m, hm⟩) extτ, hextW] at hst
        obtain ⟨sgn, _, hsl, _⟩ := hst
        have huIn_eq : extτ (if m = 0 then W else W + 1 + S * (m - 1)) = cumSign m := by
          by_cases hm0 : m = 0
          · subst hm0; dsimp [extτ]; rw [dite_eq_left (by dsimp [N]; omega)]; exact hτW
          · have hm1_lt : m - 1 < m := by omega
            have hm1_M : m - 1 < M := by omega
            have hlt : W + 1 + S * (m - 1) < N := by simpa using hslice_lt_N hm1_M hS_pos
            dsimp [extτ]; rw [dite_eq_left (by simpa [hm0] using hlt)]
            have prev0' : τ ⟨W + 1 + S * (m - 1), hlt⟩ =
                canonicalTau ⟨W + 1 + S * (m - 1), hlt⟩ := by
              simpa using ih (m - 1) hm1_lt hm1_M ⟨0, hS_pos⟩
            have hc_uIn' : canonicalTau ⟨W + 1 + S * (m - 1), hlt⟩ = cumSign m := by
              simpa [hm0] using hcanon_uIn m (Nat.le_of_lt hm)
            simp only [hm0, ↓reduceIte]
            exact prev0'.trans hc_uIn'
        rw [huIn_eq] at hsl
        have hlt := hslice_lt_N hm k.2
        have hk_τ := hsl k
        dsimp [extτ] at hk_τ
        rw [dite_eq_left hlt] at hk_τ
        exact hk_τ.trans (hcanon_slice ⟨m, hm⟩ k).symm
      ext ⟨v, hv⟩
      by_cases hvW : v < W
      · exact (congrFun hproj ⟨v, hvW⟩).trans (hcanon_W ⟨v, hvW⟩).symm
      · by_cases hvEq : v = W
        · subst hvEq; exact hτW.trans hcanon_atW.symm
        · have hv_gt : W + 1 ≤ v := by omega
          let off := v - (W + 1)
          let m := off / S
          let k := off % S
          have hm_lt : m < M := by
            have hoff_lt : off < S * M := by dsimp [off, N] at hv ⊢; omega
            exact (Nat.div_lt_iff_lt_mul hS_pos).mpr (by simpa [Nat.mul_comm] using hoff_lt)
          have hv_decomp : v = W + 1 + S * m + k := by
            have h1 := Nat.div_add_mod off S
            dsimp [m, k]
            omega
          have hk_lt : k < S := Nat.mod_lt _ hS_pos
          simpa [hv_decomp] using hslice_eq m hm_lt ⟨k, hk_lt⟩
    have hcanon_uFinal : canonicalTau ⟨uFinal, huFinal_lt⟩ = sgnTotal := by
      rw [← hcum_total]; exact hcanon_uIn M le_rfl
    have hfilter_eq : ∀ b : Bool,
        (Finset.univ.filter fun τ : Fin N → Bool ↦
          projW τ = σ ∧
          (core ++ [[(uFinal, b)]]).eval (fun v ↦ if h : v < N then τ ⟨v, h⟩ else false) =
            true) =
        if sgnTotal = b then {canonicalTau} else ∅ := by
      intro b; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, CNF.eval_append, Bool.and_eq_true]
      have hu_eval : ∀ τ' : Fin N → Bool,
          CNF.eval (fun v ↦ if h : v < N then τ' ⟨v, h⟩ else false) [[(uFinal, b)]] = true ↔
            τ' ⟨uFinal, huFinal_lt⟩ = b := by
        intro τ'
        simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true, clause_eval_eq_any,
          List.any_cons, List.any_nil, Bool.or_false, dite_eq_left huFinal_lt]
        cases τ' ⟨uFinal, huFinal_lt⟩ <;> cases b <;> simp
      rw [hu_eval]
      constructor
      · rintro ⟨hproj, ⟨hc_τ, hu_τ⟩⟩
        have hτ_eq := hcanon_unique τ hproj hc_τ
        subst hτ_eq
        rw [hcanon_uFinal] at hu_τ
        simp [hu_τ]
      · intro hmem
        split_ifs at hmem with hsb
        · rw [Finset.mem_singleton.mp hmem]
          exact ⟨funext hcanon_W, hcanon_core, hcanon_uFinal.trans hsb⟩
        · simp at hmem
    rw [hfilter_eq false, hfilter_eq true]
    cases sgnTotal <;> simp

end Papers.arxiv_2304_02524

end
