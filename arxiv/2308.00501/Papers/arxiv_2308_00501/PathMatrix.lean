module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.PathMatrixDefs

import Mathlib.Data.Finset.Card
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith

/-!
# Section 6: Path Characteristic Matrix DP, Disproof of Lemma 19, and Sharp Repair (`PathMatrix`)

Formalizes the exact kernel-verified dynamic program for Definition 18 (`def:charm`), a public
counterexample to the literal statement of Lemma 19 (`lemma:shorter_path_base`,
`main.tex:884–887`, $P_7 \to P_6$ fails for every $r \ge 2$), and the sharp repaired shorter-path
theorems (`P_5..P_9` for $r \ge 2$; uniform `P_5..P_10` for all $r \ge 0$, matching
`main.tex:977`).

## Main definitions

* `Papers.«arxiv-2308.00501».shortenPathCaps`: computable DP lookup mapping inner capacities of
  length $\ge 3$ to an equivalent short representative in `P_5..P_10` and cost delta $\Delta$.

## Main results

* `Papers.«arxiv-2308.00501».lemma_shorter_path_base_counterexample`: counterexample to the
  literal statement of `lemma:shorter_path_base` ($P_7 \to P_6$ fails for all $r \ge 2$).
* `Papers.«arxiv-2308.00501».shorter_path_repaired_ge2`: sharp repair for $r \ge 2$ (`P_5..P_9`).
* `Papers.«arxiv-2308.00501».shorter_path_uniform`: uniform repair for all $r \ge 0$ (`P_5..P_10`).
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

private lemma natCast_wt_inj {a b : ℕ} (h : (a : WithTop ℕ) = (b : WithTop ℕ)) : a = b :=
  Nat.cast_inj.mp h

private lemma natCast_wt_le {a b : ℕ} : (a : WithTop ℕ) ≤ (b : WithTop ℕ) ↔ a ≤ b :=
  Nat.cast_le

private lemma natCast_wt_lt {a b : ℕ} : (a : WithTop ℕ) < (b : WithTop ℕ) ↔ a < b :=
  Nat.cast_lt

/-! ### Kernel-reducible exact DP for weighted paths -/

private def optEq : Option ℕ → Option ℕ → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | _, _ => false

private lemma optEq_eq_true (a b : Option ℕ) : optEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [optEq]

private structure Row4 where
  ff : Option ℕ
  ft : Option ℕ
  tf : Option ℕ
  tt : Option ℕ

private def Row4.beq (x y : Row4) : Bool :=
  optEq x.ff y.ff && optEq x.ft y.ft && optEq x.tf y.tf && optEq x.tt y.tt

private lemma Row4.beq_eq_true (x y : Row4) : Row4.beq x y = true ↔ x = y := by
  cases x; cases y; simp [Row4.beq, optEq_eq_true, and_assoc]

private def Row4.get (r : Row4) : Bool → Bool → Option ℕ
  | false, false => r.ff | false, true => r.ft | true, false => r.tf | true, true => r.tt

private structure DPState where
  r0 : Row4
  r1 : Row4
  r2 : Row4

private def DPState.beq (x y : DPState) : Bool :=
  Row4.beq x.r0 y.r0 && Row4.beq x.r1 y.r1 && Row4.beq x.r2 y.r2

private lemma DPState.beq_eq_true (x y : DPState) : DPState.beq x y = true ↔ x = y := by
  cases x; cases y; simp [DPState.beq, Row4.beq_eq_true, and_assoc]

private def DPState.get (s : DPState) (x : Fin 3) (a b : Bool) : Option ℕ :=
  match x.1 with | 0 => s.r0.get a b | 1 => s.r1.get a b | _ => s.r2.get a b

private structure Mat3 where
  m00 : Option ℕ
  m01 : Option ℕ
  m02 : Option ℕ
  m10 : Option ℕ
  m11 : Option ℕ
  m12 : Option ℕ
  m20 : Option ℕ
  m21 : Option ℕ
  m22 : Option ℕ

private def Mat3.beq (x y : Mat3) : Bool :=
  optEq x.m00 y.m00 && optEq x.m01 y.m01 && optEq x.m02 y.m02 &&
  optEq x.m10 y.m10 && optEq x.m11 y.m11 && optEq x.m12 y.m12 &&
  optEq x.m20 y.m20 && optEq x.m21 y.m21 && optEq x.m22 y.m22

private lemma Mat3.beq_eq_true (x y : Mat3) : Mat3.beq x y = true ↔ x = y := by
  cases x; cases y; simp [Mat3.beq, optEq_eq_true, and_assoc]

private def Mat3.get (M : Mat3) (x y : Fin 3) : Option ℕ :=
  match x.1, y.1 with
  | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02
  | 1, 0 => M.m10 | 1, 1 => M.m11 | 1, 2 => M.m12
  | _, 0 => M.m20 | _, 1 => M.m21 | _, _ => M.m22

private def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (if Nat.ble a b then a else b)

private def optAdd : Option ℕ → ℕ → Option ℕ
  | none, _ => none
  | some a, k => some (a + k)

private def optSub : Option ℕ → ℕ → Option ℕ
  | none, _ => none
  | some a, k => some (a - k)

private def optToWT : Option ℕ → WithTop ℕ
  | none => ⊤
  | some n => (n : WithTop ℕ)

private lemma optToWT_optMin (a b : Option ℕ) :
    optToWT (optMin a b) = min (optToWT a) (optToWT b) := by
  cases a with
  | none => cases b <;> simp [optMin, optToWT]
  | some x =>
    cases b with
    | none => simp [optMin, optToWT]
    | some y =>
      simp only [optMin, optToWT]
      by_cases h : x ≤ y
      · simp only [Nat.ble_eq.mpr h, ↓reduceIte]
        exact (min_eq_left (natCast_wt_le.mpr h)).symm
      · have hgt : y ≤ x := by omega
        have hf : Nat.ble x y = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact (min_eq_right (natCast_wt_le.mpr hgt)).symm

private lemma optToWT_optAdd (a : Option ℕ) (k : ℕ) :
    optToWT (optAdd a k) = optToWT a + (k : WithTop ℕ) := by
  cases a <;> simp [optAdd, optToWT]

private lemma optToWT_optSub_add {a : Option ℕ} {k : ℕ} (hle : (k : WithTop ℕ) ≤ optToWT a) :
    optToWT (optSub a k) + (k : WithTop ℕ) = optToWT a := by
  cases a with
  | none => simp [optSub, optToWT]
  | some n =>
    have hkn : k ≤ n := natCast_wt_le.mp hle
    simp only [optSub, optToWT, ← Nat.cast_add]
    exact congrArg Nat.cast (Nat.sub_add_cancel hkn)

private def rowMin (r : Row4) : Option ℕ :=
  optMin (optMin r.ff r.ft) (optMin r.tf r.tt)

private def dpMin (s : DPState) : ℕ :=
  (optMin (optMin (rowMin s.r0) (rowMin s.r1)) (rowMin s.r2)).getD 0

private def rowSub (r : Row4) (m : ℕ) : Row4 :=
  ⟨optSub r.ff m, optSub r.ft m, optSub r.tf m, optSub r.tt m⟩

private def dpSub (s : DPState) (m : ℕ) : DPState :=
  ⟨rowSub s.r0 m, rowSub s.r1 m, rowSub s.r2 m⟩

private def matMin (M : Mat3) : ℕ :=
  (optMin
    (optMin (optMin M.m00 M.m01) M.m02)
    (optMin (optMin (optMin M.m10 M.m11) M.m12)
      (optMin (optMin M.m20 M.m21) M.m22))).getD 0

private def matSub (M : Mat3) (m : ℕ) : Mat3 :=
  ⟨optSub M.m00 m, optSub M.m01 m, optSub M.m02 m,
   optSub M.m10 m, optSub M.m11 m, optSub M.m12 m,
   optSub M.m20 m, optSub M.m21 m, optSub M.m22 m⟩

private def dpInitRaw (capEnd : Bool) : DPState :=
  ⟨⟨none, none, some 1, some 2⟩,
   ⟨none, some 1, none, none⟩,
   ⟨if capEnd then some 0 else none, none, none, none⟩⟩

private def dpInit (capEnd : Bool) : DPState × ℕ :=
  let raw := dpInitRaw capEnd
  let m := dpMin raw
  (dpSub raw m, m)

private def rowStep (r : Row4) (c : ℕ) : Row4 :=
  let calcEntry (b d : Bool) : Option ℕ :=
    let cost := if d then 1 else 0
    let fromF :=
      if b || Nat.ble (1 + (if d then 0 else 1)) c then optAdd (r.get false b) cost else none
    let fromT :=
      if b || Nat.ble (if d then 0 else 1) c then optAdd (r.get true b) cost else none
    optMin fromF fromT
  ⟨calcEntry false false, calcEntry false true, calcEntry true false, calcEntry true true⟩

private def dpStep (s : DPState) (c : ℕ) : DPState × ℕ :=
  let raw : DPState := ⟨rowStep s.r0 c, rowStep s.r1 c, rowStep s.r2 c⟩
  let m := dpMin raw
  (dpSub raw m, m)

private def dpEval (capEnd : Bool) (cs : List ℕ) : DPState × ℕ :=
  cs.foldl (fun acc c =>
    let (ns, dm) := dpStep acc.1 c
    (ns, acc.2 + dm)) (dpInit capEnd)

private def dpFinishRaw (capEnd : Bool) (s : DPState) : Mat3 :=
  let rowFin (r : Row4) : Option ℕ × Option ℕ × Option ℕ :=
    (optMin r.ft r.tt, r.tf, if capEnd then r.ff else none)
  let f0 := rowFin s.r0
  let f1 := rowFin s.r1
  let f2 := rowFin s.r2
  ⟨f0.1, f0.2.1, f0.2.2, f1.1, f1.2.1, f1.2.2, f2.1, f2.2.1, f2.2.2⟩

private def dpFinish (capEnd : Bool) (s : DPState) : Mat3 × ℕ :=
  let raw := dpFinishRaw capEnd s
  let m := matMin raw
  (matSub raw m, m)

private lemma dpMin_le (s : DPState) (x : Fin 3) (a b : Bool) :
    (dpMin s : WithTop ℕ) ≤ optToWT (s.get x a b) := by
  have h1 : ∀ r : Row4, ∀ a b, optToWT (rowMin r) ≤ optToWT (r.get a b) := by
    intro r a b; cases a <;> cases b <;>
      simp [rowMin, Row4.get, optToWT_optMin]
  have h2 : optToWT (optMin (optMin (rowMin s.r0) (rowMin s.r1)) (rowMin s.r2)) ≤
      optToWT (s.get x a b) := by
    fin_cases x <;> simp only [DPState.get, optToWT_optMin]
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (h1 s.r0 a b))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (h1 s.r1 a b))
    · exact (min_le_right _ _).trans (h1 s.r2 a b)
  unfold dpMin
  cases h : optMin (optMin (rowMin s.r0) (rowMin s.r1)) (rowMin s.r2) with
  | none =>
    rw [h] at h2
    have htop : optToWT (s.get x a b) = ⊤ := top_le_iff.mp h2
    rw [htop]; exact le_top
  | some m =>
    rw [h] at h2
    simpa [optToWT] using h2

private lemma matMin_le (M : Mat3) (x y : Fin 3) :
    (matMin M : WithTop ℕ) ≤ optToWT (M.get x y) := by
  let tot := optMin
    (optMin (optMin M.m00 M.m01) M.m02)
    (optMin (optMin (optMin M.m10 M.m11) M.m12)
      (optMin (optMin M.m20 M.m21) M.m22))
  have h2 : optToWT tot ≤ optToWT (M.get x y) := by
    dsimp only [tot]
    fin_cases x <;> fin_cases y <;> simp [Mat3.get, optToWT_optMin]
  change (tot.getD 0 : WithTop ℕ) ≤ _
  cases h : tot with
  | none =>
    rw [h] at h2
    have htop : optToWT (M.get x y) = ⊤ := top_le_iff.mp h2
    rw [htop]; exact le_top
  | some m =>
    rw [h] at h2
    simpa [optToWT] using h2

private lemma exists_eq_matMin (M : Mat3) (hne : ∃ x y : Fin 3, M.get x y ≠ none) :
    ∃ x y : Fin 3, M.get x y = some (matMin M) := by
  have haux : ∀ (o₁ o₂ : Option ℕ) (k : ℕ), optMin o₁ o₂ = some k → o₁ = some k ∨ o₂ = some k := by
    intro o₁ o₂ k h
    cases o₁ with
    | none => right; simpa [optMin] using h
    | some a =>
      cases o₂ with
      | none => left; simpa [optMin] using h
      | some b =>
        simp only [optMin, Option.some.injEq] at h
        by_cases hab : Nat.ble a b = true
        · left; simp only [hab, ↓reduceIte] at h; exact congrArg Option.some h
        · right
          simp only [Bool.eq_false_iff.mpr hab, Bool.false_eq_true, ↓reduceIte] at h
          exact congrArg Option.some h
  let tot := optMin
    (optMin (optMin M.m00 M.m01) M.m02)
    (optMin (optMin (optMin M.m10 M.m11) M.m12)
      (optMin (optMin M.m20 M.m21) M.m22))
  have htot_ne : tot ≠ none := by
    intro hnone
    obtain ⟨x, y, hxy⟩ := hne
    have h2 : optToWT tot ≤ optToWT (M.get x y) := by
      dsimp only [tot]; fin_cases x <;> fin_cases y <;> simp [Mat3.get, optToWT_optMin]
    rw [hnone] at h2
    cases hget : M.get x y with
    | none => exact hxy hget
    | some v => rw [hget] at h2; simp [optToWT] at h2
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp htot_ne
  rw [show matMin M = k by change tot.getD 0 = k; rw [hk]; rfl]
  dsimp only [tot] at hk
  rcases haux _ _ k hk with h0 | h12
  · rcases haux _ _ k h0 with h001 | h02
    · rcases haux _ _ k h001 with h00 | h01 <;> [exact ⟨0, 0, h00⟩; exact ⟨0, 1, h01⟩]
    · exact ⟨0, 2, h02⟩
  · rcases haux _ _ k h12 with h1 | h2
    · rcases haux _ _ k h1 with h101 | h12'
      · rcases haux _ _ k h101 with h10 | h11 <;> [exact ⟨1, 0, h10⟩; exact ⟨1, 1, h11⟩]
      · exact ⟨1, 2, h12'⟩
    · rcases haux _ _ k h2 with h201 | h22
      · rcases haux _ _ k h201 with h20 | h21 <;> [exact ⟨2, 0, h20⟩; exact ⟨2, 1, h21⟩]
      · exact ⟨2, 2, h22⟩

private lemma dpSub_get (s : DPState) (m : ℕ) (x : Fin 3) (a b : Bool) :
    (dpSub s m).get x a b = optSub (s.get x a b) m := by
  fin_cases x <;> cases a <;> cases b <;> rfl

private lemma matSub_get (M : Mat3) (m : ℕ) (x y : Fin 3) :
    (matSub M m).get x y = optSub (M.get x y) m := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma dpEval_append (capEnd : Bool) (cs : List ℕ) (c : ℕ) :
    dpEval capEnd (cs ++ [c]) =
      let p := dpEval capEnd cs
      let q := dpStep p.1 c
      (q.1, p.2 + q.2) := by
  simp [dpEval, List.foldl_append]

/-! ### Exact equivalence between `dpEval`/`dpFinish` and `pathOpt`/`charMatrix` -/

/-- Partial validity on the first `cs.length + 1` vertices of a path on `cs.length + 2` vertices:
vertex `0` has capacity `if capEnd then 1 else 0`, and each inner vertex `k + 1` (`k < cs.length`)
has capacity `cs[k]`. -/
private def IsPartialValid (capEnd : Bool) (cs : List ℕ)
    (S : Finset (Fin (cs.length + 2))) : Prop :=
  (⟨0, by omega⟩ ∉ S → ⟨1, by omega⟩ ∉ S → capEnd = true) ∧
  ∀ (k : ℕ) (hk : k < cs.length), ⟨k + 1, by omega⟩ ∉ S →
    (if ⟨k, by omega⟩ ∈ S then 0 else 1) + (if ⟨k + 2, by omega⟩ ∈ S then 0 else 1) ≤ cs[k]'hk

/-- Exact minimum cardinality (in `WithTop ℕ`) of a partial-valid deletion set with left mode `x`
and last two bits `(a, b)`. -/
private noncomputable def partialMin (capEnd : Bool) (cs : List ℕ) (x : Fin 3) (a b : Bool) :
    WithTop ℕ :=
  sInf { m : WithTop ℕ | ∃ S : Finset (Fin (cs.length + 2)),
    IsPartialValid capEnd cs S ∧
    MatchesLeftBoundary (cs.length + 2) (by omega) S x ∧
    (decide (⟨cs.length, by omega⟩ ∈ S) = a) ∧
    (decide (⟨cs.length + 1, by omega⟩ ∈ S) = b) ∧
    m = (S.card : WithTop ℕ) }

private lemma le_sInf_add_coe {A : Set (WithTop ℕ)} {z : WithTop ℕ} {k : ℕ}
    (h : ∀ y ∈ A, z ≤ y + (k : WithTop ℕ)) : z ≤ sInf A + (k : WithTop ℕ) := by
  cases hs : sInf A with
  | top => simp
  | coe n =>
    have hex : ∃ y ∈ A, y ≤ (n : WithTop ℕ) := by
      by_contra hno
      push Not at hno
      have hle : ((n + 1 : ℕ) : WithTop ℕ) ≤ sInf A := by
        refine le_sInf fun y hy => ?_
        have hgt := hno y hy
        cases y with
        | top => exact le_top
        | coe m =>
          have hnm : n < m := natCast_wt_lt.mp hgt
          exact natCast_wt_le.mpr (by omega)
      rw [hs] at hle
      have hcontra : n + 1 ≤ n := natCast_wt_le.mp hle
      omega
    obtain ⟨y, hyA, hyn⟩ := hex
    exact (h y hyA).trans (add_le_add hyn le_rfl)

/-- Fundamental DP correctness theorem: for every capacity list `cs`,
`optToWT ((dpEval capEnd cs).1.get x a b) + (dpEval capEnd cs).2 = partialMin capEnd cs x a b`. -/
private theorem dpEval_spec (capEnd : Bool) (cs : List ℕ) :
    ∀ (x : Fin 3) (a b : Bool),
      optToWT ((dpEval capEnd cs).1.get x a b) + ((dpEval capEnd cs).2 : WithTop ℕ) =
        partialMin capEnd cs x a b := by
  induction cs using List.reverseRecOn with
  | nil =>
    intro x a b
    have hinit : dpEval capEnd [] = dpInit capEnd := rfl
    rw [hinit]
    dsimp only [dpInit]
    rw [dpSub_get, optToWT_optSub_add (dpMin_le (dpInitRaw capEnd) x a b)]
    let S0 : Finset (Fin 2) :=
      (if a then {⟨0, by omega⟩} else ∅) ∪ (if b then {⟨1, by omega⟩} else ∅)
    have hS0_0 : decide (⟨0, by omega⟩ ∈ S0) = a := by cases a <;> cases b <;> decide
    have hS0_1 : decide (⟨1, by omega⟩ ∈ S0) = b := by cases a <;> cases b <;> decide
    have hS0_uniq : ∀ S : Finset (Fin 2),
        decide (⟨0, by omega⟩ ∈ S) = a → decide (⟨1, by omega⟩ ∈ S) = b → S = S0 := by
      intro S h0 h1
      ext v; fin_cases v
      · exact (by simpa using congrArg (· = true) h0 : _ ↔ a = true).trans
          (by simpa using congrArg (· = true) hS0_0 : _ ↔ a = true).symm
      · exact (by simpa using congrArg (· = true) h1 : _ ↔ b = true).trans
          (by simpa using congrArg (· = true) hS0_1 : _ ↔ b = true).symm
    have hS0_card : S0.card = (if a then 1 else 0) + (if b then 1 else 0) := by
      cases a <;> cases b <;> decide
    unfold partialMin
    fin_cases x <;> cases a <;> cases b <;> cases capEnd
    all_goals
      simp only [dpInitRaw, DPState.get, Row4.get, optToWT, List.length_nil]
      apply le_antisymm
      · refine le_sInf ?_
        rintro m ⟨S, hval, hleft, h0, h1, rfl⟩
        have hSeq := hS0_uniq S h0 h1; subst hSeq
        simp [matchesLeftBoundary_iff, IsPartialValid, S0] at hval hleft ⊢
      · first
        | exact le_top
        | (refine sInf_le ⟨S0, ⟨fun h0 h1 => ?_, fun k hk => absurd hk (by simp)⟩,
              ?_, hS0_0, hS0_1, ?_⟩
           · simp [S0] at h0 h1 ⊢
           · simp [matchesLeftBoundary_iff, S0]
           · simp [hS0_card])
  | append_singleton cs c ih =>
    intro x b d
    rw [dpEval_append]
    dsimp only [dpStep]
    rw [dpSub_get]
    set st := (dpEval capEnd cs).1
    set tot := (dpEval capEnd cs).2
    let raw : DPState := ⟨rowStep st.r0 c, rowStep st.r1 c, rowStep st.r2 c⟩
    have hadd_eq :
        optToWT (optSub (raw.get x b d) (dpMin raw)) + ((tot + dpMin raw : ℕ) : WithTop ℕ) =
          optToWT (raw.get x b d) + (tot : WithTop ℕ) := by
      rw [Nat.cast_add, add_comm (tot : WithTop ℕ), ← add_assoc,
        optToWT_optSub_add (dpMin_le raw x b d)]
    rw [hadd_eq]
    let cost := if d then 1 else 0
    have hraw_eq : optToWT (raw.get x b d) + (tot : WithTop ℕ) =
        min
          (if b || Nat.ble (1 + (if d then 0 else 1)) c then
            partialMin capEnd cs x false b + (cost : WithTop ℕ) else ⊤)
          (if b || Nat.ble (if d then 0 else 1) c then
            partialMin capEnd cs x true b + (cost : WithTop ℕ) else ⊤) := by
      have hget : raw.get x b d =
          optMin
            (if b || Nat.ble (1 + (if d then 0 else 1)) c then
              optAdd (st.get x false b) cost else none)
            (if b || Nat.ble (if d then 0 else 1) c then
              optAdd (st.get x true b) cost else none) := by
        fin_cases x <;> cases b <;> cases d <;> rfl
      rw [hget, optToWT_optMin, min_add]
      congr 1
      · cases hc : (b || Nat.ble (1 + (if d then 0 else 1)) c)
        · simp [optToWT]
        · simp only [↓reduceIte]; rw [optToWT_optAdd, add_right_comm, ih x false b]
      · cases hc : (b || Nat.ble (if d then 0 else 1) c)
        · simp [optToWT]
        · simp only [↓reduceIte]; rw [optToWT_optAdd, add_right_comm, ih x true b]
    rw [hraw_eq]
    have hlen : (cs ++ [c]).length = cs.length + 1 := by simp
    let emb : Fin (cs.length + 2) → Fin ((cs ++ [c]).length + 2) := fun i => ⟨i.1, by omega⟩
    let restrictS : Finset (Fin ((cs ++ [c]).length + 2)) → Finset (Fin (cs.length + 2)) :=
      fun S => Finset.univ.filter fun i => emb i ∈ S
    let extendS : Finset (Fin (cs.length + 2)) → Finset (Fin ((cs ++ [c]).length + 2)) :=
      fun S' => (S'.image emb) ∪ if d then {⟨(cs ++ [c]).length + 1, by omega⟩} else ∅
    have hemb_inj : Function.Injective emb := fun _ _ h =>
      Fin.ext (congrArg (Fin.val : Fin ((cs ++ [c]).length + 2) → ℕ) h)
    have hext_mem : ∀ S' (i : Fin ((cs ++ [c]).length + 2)),
        i ∈ extendS S' ↔
          (∃ hi : i.1 < cs.length + 2, ⟨i.1, hi⟩ ∈ S') ∨ (d = true ∧ i.1 = cs.length + 2) := by
      intro S' i; simp only [extendS, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨j, hj, hij⟩ | hd)
        · left; have hval : j.1 = i.1 := congrArg Fin.val hij
          refine ⟨hval ▸ j.2, ?_⟩
          have hjeq : (⟨i.1, hval ▸ j.2⟩ : Fin (cs.length + 2)) = j := Fin.ext hval.symm; rwa [hjeq]
        · split_ifs at hd with hd'
          · right; have hval := congrArg Fin.val (Finset.mem_singleton.mp hd)
            exact ⟨hd', by dsimp only at hval; omega⟩
          · exact (Finset.notMem_empty _ hd).elim
      · rintro (⟨hi, hmem⟩ | ⟨hd', hi⟩)
        · left; exact ⟨⟨i.1, hi⟩, hmem, Fin.ext rfl⟩
        · right; simp [hd', Fin.ext_iff, hlen, hi]
    have hext_card : ∀ S', (extendS S').card = S'.card + cost := by
      intro S'
      have hdisj : Disjoint (S'.image emb)
          (if d then {⟨(cs ++ [c]).length + 1, by omega⟩} else ∅) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu1
        split_ifs at hu2 with hd' <;> try cases hu2
        have hval := congrArg Fin.val (Finset.mem_singleton.mp hu2); dsimp only [emb] at hval; omega
      rw [show extendS S' = _ from rfl, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hemb_inj]
      cases d <;> simp [cost]
    have hrest_card : ∀ S : Finset (Fin ((cs ++ [c]).length + 2)),
        decide (⟨(cs ++ [c]).length + 1, by omega⟩ ∈ S) = d →
        S.card = (restrictS S).card + cost := by
      intro S hlast
      have hEq : S = extendS (restrictS S) := by
        ext i; rw [hext_mem]
        by_cases hi : i.1 < cs.length + 2
        · simp only [restrictS, Finset.mem_filter, Finset.mem_univ, true_and, emb]
          exact ⟨fun h => Or.inl ⟨hi, h⟩, fun h => h.elim (fun ⟨_, h⟩ => h) (fun ⟨_,
            h2⟩ => by omega)⟩
        · have hi_eq : i = ⟨(cs ++ [c]).length + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hd_iff : (⟨(cs ++ [c]).length + 1, by omega⟩ ∈ S) ↔ d = true := by
            simpa using congrArg (· = true) hlast
          rw [hi_eq, hd_iff]
          exact ⟨fun hd' => Or.inr ⟨hd', by dsimp only; omega⟩,
            fun h => h.elim (fun ⟨h1, _⟩ => by dsimp only at h1; omega) (fun ⟨hd', _⟩ => hd')⟩
      conv_lhs => rw [hEq]
      exact hext_card (restrictS S)
    have hrest_mem : ∀ S (j : Fin (cs.length + 2)),
        j ∈ restrictS S ↔ (⟨j.1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ S := fun _ _ => by
      simp [restrictS, emb]
    have hext_lt : ∀ S' (j : Fin (cs.length + 2)),
        (⟨j.1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ extendS S' ↔ j ∈ S' := by
      intro S' j; rw [hext_mem]
      exact ⟨fun h => h.elim (fun ⟨_, h⟩ => h) (fun ⟨_, h2⟩ => by dsimp only at h2; omega),
        fun h => Or.inl ⟨j.2, h⟩⟩
    have hext_last : ∀ S',
        decide ((⟨(cs ++ [c]).length + 1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈
          extendS S') = d := by
      intro S'
      have hiff : (⟨(cs ++ [c]).length + 1, by omega⟩ ∈ extendS S') ↔ d = true := by
        rw [hext_mem]
        exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => by dsimp only at h1; omega) (fun ⟨hd', _⟩ => hd'),
          fun hd' => Or.inr ⟨hd', by dsimp only; omega⟩⟩
      cases d
      · exact decide_eq_false (by rw [hiff]; simp)
      · exact decide_eq_true (hiff.mpr rfl)
    apply le_antisymm
    · unfold partialMin; refine le_sInf ?_; rintro m ⟨S, hval, hleft, hcs, hlast, rfl⟩
      have hval' : IsPartialValid capEnd cs (restrictS S) := by
        refine ⟨fun h0 h1 => hval.1 (by simpa [hrest_mem] using h0) (by simpa [hrest_mem] using h1),
          fun k hk hnot => ?_⟩
        have hstep := hval.2 k (by omega) (by simpa [hrest_mem] using hnot)
        rw [List.getElem_append_left hk] at hstep; simpa [hrest_mem] using hstep
      have hleft' : MatchesLeftBoundary (cs.length + 2) (by omega) (restrictS S) x := by
        fin_cases x <;> simpa [matchesLeftBoundary_iff, hrest_mem] using hleft
      have hb' : decide (⟨cs.length + 1, by omega⟩ ∈ restrictS S) = b := by
        have hEq : (⟨(cs ++ [c]).length, by omega⟩ : Fin ((cs ++ [c]).length + 2)) =
            ⟨cs.length + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa [hrest_mem, hEq] using hcs
      have hcard := hrest_card S hlast
      have hlast_iff : (⟨(cs ++ [c]).length + 1, by omega⟩ ∈ S) ↔ d = true := by
        simpa using congrArg (· = true) hlast
      have hcs_iff : (⟨(cs ++ [c]).length, by omega⟩ ∈ S) ↔ b = true := by
        simpa using congrArg (· = true) hcs
      have hstep_c : b = false →
          (if ⟨cs.length, by omega⟩ ∈ restrictS S then 0 else 1) + (if d then 0 else 1) ≤ c := by
        intro hbf
        have hnot : (⟨cs.length + 1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∉ S := by
          have hEq : (⟨cs.length + 1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) =
              ⟨(cs ++ [c]).length, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq, hcs_iff, hbf]; simp
        have hstep := hval.2 cs.length (by omega) hnot
        have hget : (cs ++ [c])[cs.length]'(by omega) = c := by simp
        rw [hget] at hstep
        have h1 := hrest_mem S ⟨cs.length, by omega⟩
        have h2 : (⟨cs.length + 2, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ S ↔ d = true := by
          have hEq : (⟨cs.length + 2, by omega⟩ : Fin ((cs ++ [c]).length + 2)) =
              ⟨(cs ++ [c]).length + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq, hlast_iff]
        simp only [h1]
        by_cases hA : (⟨cs.length, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ S <;>
          cases d <;> simp [hA, h2] at hstep ⊢ <;> omega
      by_cases ha : (⟨cs.length, by omega⟩ ∈ restrictS S)
      · refine (min_le_right _ _).trans ?_
        have hcond : (b || Nat.ble (if d then 0 else 1) c) = true := by
          cases b
          · simp only [Bool.false_or, Nat.ble_eq]
            have h := hstep_c rfl; simp only [ha, ↓reduceIte, Nat.zero_add] at h; exact h
          · simp
        simp only [hcond, ↓reduceIte, hcard, Nat.cast_add]
        exact add_le_add (sInf_le ⟨restrictS S, hval', hleft', by simp [ha], hb', rfl⟩) le_rfl
      · refine (min_le_left _ _).trans ?_
        have hcond : (b || Nat.ble (1 + (if d then 0 else 1)) c) = true := by
          cases b
          · simp only [Bool.false_or, Nat.ble_eq]
            have h := hstep_c rfl; simp only [ha, ↓reduceIte] at h; exact h
          · simp
        simp only [hcond, ↓reduceIte, hcard, Nat.cast_add]
        exact add_le_add (sInf_le ⟨restrictS S, hval', hleft', by simp [ha], hb', rfl⟩) le_rfl
    · have hbranch : ∀ a : Bool,
          (b || Nat.ble ((if a then 0 else 1) + (if d then 0 else 1)) c) = true →
          partialMin capEnd (cs ++ [c]) x b d ≤
            partialMin capEnd cs x a b + (cost : WithTop ℕ) := by
        intro a hcond
        unfold partialMin
        refine le_sInf_add_coe ?_
        rintro m ⟨S', hval', hleft', ha', hb', rfl⟩
        have ha_iff : (⟨cs.length, by omega⟩ ∈ S') ↔ a = true := by
          simpa using congrArg (· = true) ha'
        have hb_iff : (⟨cs.length + 1, by omega⟩ ∈ S') ↔ b = true := by
          simpa using congrArg (· = true) hb'
        have hval_ext : IsPartialValid capEnd (cs ++ [c]) (extendS S') := by
          refine ⟨fun h0 h1 => hval'.1
            (fun hm => h0 ((hext_lt S' ⟨0, by omega⟩).mpr hm))
            (fun hm => h1 ((hext_lt S' ⟨1, by omega⟩).mpr hm)), fun k hk hnot => ?_⟩
          by_cases hlt : k < cs.length
          · rw [List.getElem_append_left hlt]
            have hstep := hval'.2 k hlt
              (fun hm => hnot ((hext_lt S' ⟨k + 1, by omega⟩).mpr hm))
            simpa [hext_lt S' ⟨k, by omega⟩, hext_lt S' ⟨k + 2, by omega⟩] using hstep
          · have hk_eq : k = cs.length := by omega
            subst hk_eq
            have hget : (cs ++ [c])[cs.length]'hk = c := by simp
            rw [hget]
            have hbf : b = false := by
              cases hb : b with
              | false => rfl
              | true =>
                exact (hnot ((hext_lt S' ⟨cs.length + 1, by omega⟩).mpr (hb_iff.mpr hb))).elim
            rw [hbf] at hcond
            simp only [Bool.false_or, Nat.ble_eq] at hcond
            have h1 : (⟨cs.length, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ extendS S' ↔
                a = true := (hext_lt S' ⟨cs.length, by omega⟩).trans ha_iff
            have h2 : (⟨cs.length + 2, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ extendS S' ↔
                d = true := by
              have hEq : (⟨cs.length + 2, by omega⟩ : Fin ((cs ++ [c]).length + 2)) =
                  ⟨(cs ++ [c]).length + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq]
              simpa using congrArg (· = true) (hext_last S')
            simp only [h1, h2]
            cases a <;> cases d <;> simp at hcond ⊢ <;> omega
        have hleft_ext : MatchesLeftBoundary ((cs ++ [c]).length +
          2) (by omega) (extendS S') x := by
          have h0 : (⟨0, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ extendS S' ↔
              (⟨0, by omega⟩ : Fin (cs.length + 2)) ∈ S' := hext_lt S' ⟨0, by omega⟩
          have h1 : (⟨1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ extendS S' ↔
              (⟨1, by omega⟩ : Fin (cs.length + 2)) ∈ S' := hext_lt S' ⟨1, by omega⟩
          fin_cases x
          · exact matchesLeftBoundary_zero_iff.mpr
              (h0.mpr (matchesLeftBoundary_zero_iff.mp hleft'))
          · exact matchesLeftBoundary_one_iff.mpr
              (by simpa only [h0, h1] using matchesLeftBoundary_one_iff.mp hleft')
          · exact matchesLeftBoundary_two_iff.mpr
              (by simpa only [h0, h1] using matchesLeftBoundary_two_iff.mp hleft')
        have hcs_ext : decide (⟨(cs ++ [c]).length, by omega⟩ ∈ extendS S') = b := by
          have hEq : (⟨(cs ++ [c]).length, by omega⟩ : Fin ((cs ++ [c]).length + 2)) =
              ⟨cs.length + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hEq]
          have hiff : (⟨cs.length + 1, by omega⟩ : Fin ((cs ++ [c]).length + 2)) ∈ extendS S' ↔
              b = true := (hext_lt S' ⟨cs.length + 1, by omega⟩).trans hb_iff
          cases b
          · exact decide_eq_false (by rw [hiff]; simp)
          · exact decide_eq_true (hiff.mpr rfl)
        refine sInf_le ⟨extendS S', hval_ext, hleft_ext, hcs_ext, hext_last S', ?_⟩
        rw [hext_card S', Nat.cast_add]
      refine le_min ?_ ?_
      · cases hc : (b || Nat.ble (1 + (if d then 0 else 1)) c)
        · simp
        · simp only [↓reduceIte]; exact hbranch false (by simpa using hc)
      · cases hc : (b || Nat.ble (if d then 0 else 1) c)
        · simp
        · simp only [↓reduceIte]; exact hbranch true (by simpa using hc)

/-! ### Linking `dpFinish` to `pathBoundaryMin`, `pathOpt`, and `charMatrix` -/

private lemma isPathWBDDValid_capsToWeight_iff {r : ℕ} {cs : List ℕ}
    (hcap : ∀ c ∈ cs, c ≤ r) (S : Finset (Fin (cs.length + 2))) :
    IsPathWBDDValid r (cs.length + 2) (capsToWeight r cs) S ↔
      IsPartialValid (decide (1 ≤ r)) cs S ∧
      (⟨cs.length + 1, by omega⟩ ∉ S → ⟨cs.length, by omega⟩ ∉ S → decide (1 ≤ r) = true) := by
  rw [isPathWBDDValid_iff]
  constructor
  · intro h
    refine ⟨⟨fun h0 h1 => ?_, fun k hk hnot => ?_⟩, fun hl hlm => ?_⟩
    · have hv := h ⟨0, by omega⟩ h0; rw [pathGraph_deg_eq (by omega), capsToWeight_zero] at hv
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.zero_add,
        show (0 : ℕ) + 1 < cs.length + 2 by omega, h1, ↓reduceIte] at hv
      simp only [decide_eq_true_eq]; omega
    · have hv := h ⟨k + 1, by omega⟩ hnot
      rw [pathGraph_deg_eq (by omega), capsToWeight_inner r cs k hk] at hv
      have hle : cs[k]'hk ≤ r := hcap _ (List.getElem_mem _)
      simp only [show 0 < k + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel,
        show k + 1 + 1 < cs.length + 2 by omega] at hv
      have hEq2 : (⟨k + 1 + 1, by omega⟩ : Fin (cs.length + 2)) = ⟨k + 2, by omega⟩ := Fin.ext rfl
      rw [hEq2] at hv; omega
    · have hv := h ⟨cs.length + 1, by omega⟩ hl
      rw [pathGraph_deg_eq (by omega), capsToWeight_last] at hv
      simp only [show 0 < cs.length + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel, hlm, ↓reduceIte,
        show ¬ (cs.length + 1 + 1 < cs.length + 2) by omega, Nat.add_zero] at hv
      simp only [decide_eq_true_eq]; omega
  · rintro ⟨⟨h0v, hinner⟩, hlv⟩ v hv
    rw [pathGraph_deg_eq (by omega)]
    by_cases h0 : v.1 = 0
    · have hveq : v = ⟨0, by omega⟩ := Fin.ext h0; rw [hveq] at hv ⊢
      rw [capsToWeight_zero]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.zero_add,
        show (0 : ℕ) + 1 < cs.length + 2 by omega]
      by_cases h1 : (⟨1, by omega⟩ : Fin (cs.length + 2)) ∈ S
      · simp only [h1, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte]; have hr1 := h0v hv h1
        simp only [decide_eq_true_eq] at hr1; omega
    · by_cases h1 : v.1 = cs.length + 1
      · have hveq : v = ⟨cs.length + 1, by omega⟩ := Fin.ext h1; rw [hveq] at hv ⊢
        rw [capsToWeight_last]
        simp only [show 0 < cs.length + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel,
          show ¬ (cs.length + 1 + 1 < cs.length + 2) by omega, Nat.add_zero]
        by_cases hlm : (⟨cs.length, by omega⟩ : Fin (cs.length + 2)) ∈ S
        · simp only [hlm, ↓reduceIte]; omega
        · simp only [hlm, ↓reduceIte]; have hr1 := hlv hv hlm
          simp only [decide_eq_true_eq] at hr1; omega
      · have hk : v.1 - 1 < cs.length := by omega
        have hveq : v = ⟨(v.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hstep := hinner (v.1 - 1) hk (by rwa [← hveq])
        have hle : cs[v.1 - 1]'hk ≤ r := hcap _ (List.getElem_mem _)
        have hcw : capsToWeight r cs v = r - cs[v.1 - 1]'hk := by
          simpa [← hveq] using capsToWeight_inner r cs (v.1 - 1) hk
        rw [hcw]
        simp only [show 0 < v.1 by omega, ↓reduceDIte, show v.1 + 1 < cs.length + 2 by omega]
        have hEq2 : (⟨v.1 - 1 + 2, by omega⟩ : Fin (cs.length + 2)) = ⟨v.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hEq2] at hstep; omega

private lemma dpFinishRaw_get_add (capEnd : Bool) (cs : List ℕ) (x y : Fin 3) :
    optToWT ((dpFinishRaw capEnd (dpEval capEnd cs).1).get x y) +
      ((dpEval capEnd cs).2 : WithTop ℕ) =
      match y.1 with
      | 0 => min (partialMin capEnd cs x false true) (partialMin capEnd cs x true true)
      | 1 => partialMin capEnd cs x true false
      | _ => if capEnd then partialMin capEnd cs x false false else ⊤ := by
  have h1 := dpEval_spec capEnd cs x false true
  have h2 := dpEval_spec capEnd cs x true true
  have h3 := dpEval_spec capEnd cs x true false
  have h4 := dpEval_spec capEnd cs x false false
  fin_cases x <;> fin_cases y <;>
    simp only [dpFinishRaw, Mat3.get, DPState.get, Row4.get, optToWT_optMin,
      min_add] at h1 h2 h3 h4 ⊢
  all_goals first
    | (rw [h1, h2])
    | exact h3
    | (cases capEnd
       · simp only [Bool.false_eq_true, ↓reduceIte, optToWT, WithTop.top_add]
       · simp only [↓reduceIte]; exact h4)

/-- Exact correspondence between `dpFinishRaw` and `pathBoundaryMin`. -/
private theorem dpFinishRaw_spec {r : ℕ} {cs : List ℕ} (hcap : ∀ c ∈ cs, c ≤ r) (x y : Fin 3) :
    optToWT ((dpFinishRaw (decide (1 ≤ r)) (dpEval (decide (1 ≤ r)) cs).1).get x y) +
        ((dpEval (decide (1 ≤ r)) cs).2 : WithTop ℕ) =
      pathBoundaryMin r (cs.length + 2) (by omega) (capsToWeight r cs) x y := by
  rw [dpFinishRaw_get_add, pathBoundaryMin_eq]
  have hlast_eq : (⟨cs.length + 2 - 1, by omega⟩ : Fin (cs.length + 2)) =
      ⟨cs.length + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hpen_eq : (⟨cs.length + 2 - 2, by omega⟩ : Fin (cs.length + 2)) =
      ⟨cs.length, by omega⟩ := Fin.ext (by dsimp only; omega)
  apply le_antisymm
  · refine le_sInf ?_; rintro m ⟨S, hval, hleft, hright, rfl⟩
    rw [isPathWBDDValid_capsToWeight_iff hcap] at hval
    fin_cases y
    · have hr0 : ⟨cs.length + 1, by omega⟩ ∈ S := by
        simpa only [hlast_eq] using matchesRightBoundary_zero_iff.mp hright
      by_cases ha : (⟨cs.length, by omega⟩ ∈ S)
      · exact (min_le_right _ _).trans
          (sInf_le ⟨S, hval.1, hleft, by simp [ha], by simp [hr0], rfl⟩)
      · exact (min_le_left _ _).trans
          (sInf_le ⟨S, hval.1, hleft, by simp [ha], by simp [hr0], rfl⟩)
    · have hr1 := matchesRightBoundary_one_iff.mp hright
      simp only [hlast_eq, hpen_eq] at hr1
      exact sInf_le ⟨S, hval.1, hleft, by simp [hr1.2], by simp [hr1.1], rfl⟩
    · have hr2 := matchesRightBoundary_two_iff.mp hright
      simp only [hlast_eq, hpen_eq] at hr2
      have hc : decide (1 ≤ r) = true := hval.2 hr2.1 hr2.2
      change (if decide (1 ≤ r) = true then _ else _) ≤ _
      simp only [hc, ↓reduceIte] at hval ⊢
      exact sInf_le ⟨S, hval.1, hleft, by simp [hr2.2], by simp [hr2.1], rfl⟩
  · fin_cases y
    · refine le_min ?_ ?_
      all_goals
        refine le_sInf ?_; rintro m ⟨S, hval, hleft, _, hlast, rfl⟩
        have hlast' : ⟨cs.length + 1, by omega⟩ ∈ S := by simpa using hlast
        refine sInf_le ⟨S, (isPathWBDDValid_capsToWeight_iff hcap S).mpr
          ⟨hval, fun hl _ => (hl hlast').elim⟩, hleft, ?_, rfl⟩
        exact matchesRightBoundary_zero_iff.mpr (by simpa only [hlast_eq] using hlast')
    · refine le_sInf ?_; rintro m ⟨S, hval, hleft, hpen, hlast, rfl⟩
      have hpen' : ⟨cs.length, by omega⟩ ∈ S := by simpa using hpen
      have hlast' : ⟨cs.length + 1, by omega⟩ ∉ S := by simpa using hlast
      refine sInf_le ⟨S, (isPathWBDDValid_capsToWeight_iff hcap S).mpr
        ⟨hval, fun _ hlm => (hlm hpen').elim⟩, hleft, ?_, rfl⟩
      exact matchesRightBoundary_one_iff.mpr
        ⟨by simpa only [hlast_eq] using hlast', by simpa only [hpen_eq] using hpen'⟩
    · change _ ≤ if decide (1 ≤ r) = true then _ else _
      by_cases hc : decide (1 ≤ r) = true
      · simp only [hc, ↓reduceIte]
        refine le_sInf ?_; rintro m ⟨S, hval, hleft, hpen, hlast, rfl⟩
        have hpen' : ⟨cs.length, by omega⟩ ∉ S := by simpa using hpen
        have hlast' : ⟨cs.length + 1, by omega⟩ ∉ S := by simpa using hlast
        refine sInf_le ⟨S, (isPathWBDDValid_capsToWeight_iff hcap S).mpr
          ⟨by rwa [hc], fun _ _ => hc⟩, hleft, ?_, rfl⟩
        exact matchesRightBoundary_two_iff.mpr
          ⟨by simpa only [hlast_eq] using hlast', by simpa only [hpen_eq] using hpen'⟩
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact le_top

/-- Exact correspondence between `dpFinish` and both `pathOpt` and `charMatrix`. -/
private theorem dpFinish_spec {r : ℕ} {cs : List ℕ} (hcap : ∀ c ∈ cs, c ≤ r) :
    let p := dpEval (decide (1 ≤ r)) cs
    let q := dpFinish (decide (1 ≤ r)) p.1
    p.2 + q.2 = pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
    ∀ x y : Fin 3,
      optToWT (q.1.get x y) = charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y := by
  set capEnd := decide (1 ≤ r); set p := dpEval capEnd cs; set raw := dpFinishRaw capEnd p.1
  have hne_raw : ∃ x y : Fin 3, raw.get x y ≠ none := by
    refine ⟨0, 0, fun hnone => ?_⟩
    have hspec := dpFinishRaw_spec hcap 0 0
    change optToWT (raw.get 0 0) + (p.2 : WithTop ℕ) = _ at hspec
    rw [hnone] at hspec; simp only [optToWT, WithTop.top_add] at hspec
    have hle := pathBoundaryMin_le_card (r := r) (hℓ := by omega) (w := capsToWeight r cs)
      (x := 0) (y := 0) (S := Finset.univ)
      (isPathWBDDValid_iff.mpr fun v hv => (hv (Finset.mem_univ v)).elim)
      (matchesLeftBoundary_zero_iff.mpr (Finset.mem_univ _))
      (matchesRightBoundary_zero_iff.mpr (Finset.mem_univ _))
    rw [← hspec] at hle; exact WithTop.top_ne_coe (le_antisymm hle le_top)
  have hopt_eq : p.2 + matMin raw = pathOpt r (cs.length + 2) (capsToWeight r cs) := by
    apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := pathOpt_attained r (cs.length + 2) (capsToWeight r cs)
      have hexL : ∃ x : Fin 3, MatchesLeftBoundary (cs.length + 2) (by omega) S x := by
        by_cases h0 : (⟨0, by omega⟩ : Fin (cs.length + 2)) ∈ S
        · exact ⟨0, matchesLeftBoundary_zero_iff.mpr h0⟩
        · by_cases h1 : (⟨1, by omega⟩ : Fin (cs.length + 2)) ∈ S
          · exact ⟨1, matchesLeftBoundary_one_iff.mpr ⟨h0, h1⟩⟩
          · exact ⟨2, matchesLeftBoundary_two_iff.mpr ⟨h0, h1⟩⟩
      have hexR : ∃ y : Fin 3, MatchesRightBoundary (cs.length + 2) (by omega) S y := by
        by_cases hl : (⟨cs.length + 2 - 1, by omega⟩ : Fin (cs.length + 2)) ∈ S
        · exact ⟨0, matchesRightBoundary_zero_iff.mpr hl⟩
        · by_cases hlm : (⟨cs.length + 2 - 2, by omega⟩ : Fin (cs.length + 2)) ∈ S
          · exact ⟨1, matchesRightBoundary_one_iff.mpr ⟨hl, hlm⟩⟩
          · exact ⟨2, matchesRightBoundary_two_iff.mpr ⟨hl, hlm⟩⟩
      obtain ⟨x, hx⟩ := hexL; obtain ⟨y, hy⟩ := hexR
      have hle1 : ((p.2 + matMin raw : ℕ) : WithTop ℕ) ≤
          optToWT (raw.get x y) + (p.2 : WithTop ℕ) := by
        rw [Nat.cast_add, add_comm]; exact add_le_add (matMin_le raw x y) le_rfl
      have hle2 : optToWT (raw.get x y) + (p.2 : WithTop ℕ) ≤ (S.card : WithTop ℕ) := by
        rw [dpFinishRaw_spec hcap x y]; exact pathBoundaryMin_le_card hS hx hy
      have hle3 := hle1.trans hle2; rw [hcard] at hle3; exact natCast_wt_le.mp hle3
    · obtain ⟨x0, y0, h0⟩ := exists_eq_matMin raw hne_raw
      have hspec := dpFinishRaw_spec hcap x0 y0
      change optToWT (raw.get x0 y0) + (p.2 : WithTop ℕ) = _ at hspec
      rw [h0] at hspec; simp only [optToWT, ← Nat.cast_add] at hspec
      obtain ⟨S, hS, _, _, hcard⟩ := pathBoundaryMin_attained hspec.symm
      have hopt := pathOpt_le_card hS; omega
  refine ⟨hopt_eq, fun x y => ?_⟩
  change optToWT ((matSub raw (matMin raw)).get x y) = _
  rw [matSub_get, charMatrix_eq, ← dpFinishRaw_spec hcap x y, ← hopt_eq]
  change optToWT (optSub (raw.get x y) (matMin raw)) =
    (optToWT (raw.get x y) + (p.2 : WithTop ℕ)).map (· - (p.2 + matMin raw))
  cases h : raw.get x y with
  | none => simp [optSub, optToWT]
  | some s =>
    simp only [optSub, optToWT, ← Nat.cast_add]
    change ((s - matMin raw : ℕ) : WithTop ℕ) = (((s + p.2) - (p.2 + matMin raw) : ℕ) : WithTop ℕ)
    exact congrArg Nat.cast (by omega)

private lemma pathOpt_and_charMatrix_cast {r ℓ : ℕ} {cs : List ℕ} {w : Fin ℓ → ℕ}
    (hlen : cs.length + 2 = ℓ)
    (hwt : ∀ v : Fin (cs.length + 2), capsToWeight r cs v = w (Fin.cast hlen v)) :
    pathOpt r (cs.length + 2) (capsToWeight r cs) = pathOpt r ℓ w ∧
    ∀ (hℓ : 2 ≤ ℓ) (x y : Fin 3),
      charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y =
        charMatrix r ℓ hℓ w x y := by
  cases hlen; have hweq : capsToWeight r cs = w := funext hwt
  rw [hweq]; exact ⟨rfl, fun _ _ _ => rfl⟩

private lemma pathOpt_and_charMatrix_weightToCaps {r ℓ : ℕ} {w : Fin ℓ → ℕ}
    (hw : IsValidPathWeight r ℓ w) :
    let cs := weightToCaps r ℓ w
    pathOpt r (cs.length + 2) (capsToWeight r cs) = pathOpt r ℓ w ∧
    ∀ (hℓ : 2 ≤ ℓ) (x y : Fin 3),
      charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y =
        charMatrix r ℓ hℓ w x y :=
  pathOpt_and_charMatrix_cast
    (by have ⟨hℓ, _⟩ := isValidPathWeight_iff.mp hw; rw [weightToCaps_length]; omega)
    (fun v => capsToWeight_weightToCaps hw v)

/-! ### Counterexample to Lemma 19 (`lemma:shorter_path_base`, `main.tex:884–887`) -/

private def targetMatP7 : Mat3 :=
  (dpFinish true (dpEval true [0, 0, 0, 0, 0]).1).1

private def noP6MatchesTarget : Bool :=
  let sInit := (dpInit true).1
  [0, 1, 2].all fun c0 =>
    let s0 := (dpStep sInit c0).1
    [0, 1, 2].all fun c1 =>
      let s1 := (dpStep s0 c1).1
      [0, 1, 2].all fun c2 =>
        let s2 := (dpStep s1 c2).1
        [0, 1, 2].all fun c3 =>
          !(Mat3.beq (dpFinish true (dpStep s2 c3).1).1 targetMatP7)

private theorem noP6MatchesTarget_true : noP6MatchesTarget = true := by rfl

/-- **Counterexample to the literal statement of Lemma 19 (`lemma:shorter_path_base`,
`main.tex:884–887`)**:
For every $r \ge 2$, the 7-vertex weighted path `(P_7, w)` with endpoint weights $r - 1$ and all
five inner weights equal to $r$ belongs to $\mathcal{P}_7$, yet **no** weighted path
`(P_6, w')` in $\mathcal{P}_6$ has the same characteristic matrix $M(P_6, w') = M(P_7, w)$. -/
theorem lemma_shorter_path_base_counterexample (r : ℕ) (hr : 2 ≤ r) :
    ∃ w : Fin 7 → ℕ, IsValidPathWeight r 7 w ∧
      ∀ w' : Fin 6 → ℕ, IsValidPathWeight r 6 w' →
        charMatrix r 6 (by omega) w' ≠ charMatrix r 7 (by omega) w := by
  refine ⟨capsToWeight r [0, 0, 0, 0, 0],
    capsToWeight_isValid (cs := [0, 0, 0, 0, 0]) (by simp) (by simp), fun w' hw' heq => ?_⟩
  have hcs_len : (weightToCaps r 6 w').length = 4 := weightToCaps_length r 6 w'
  have hcs_le := weightToCaps_le hw'
  have h1 : decide (1 ≤ r) = true := by simp; omega
  have hcap6 : ∀ c ∈ weightToCaps r 6 w', c ≤ r :=
    fun c hc => (hcs_le c hc).trans (min_le_right _ _)
  have hcap7 : ∀ c ∈ ([0, 0, 0, 0, 0] : List ℕ), c ≤ r := by simp
  have hM6 := (dpFinish_spec hcap6).2
  have hM7 := (dpFinish_spec hcap7).2
  have hre6 := (pathOpt_and_charMatrix_weightToCaps hw').2 (by omega)
  have hMat_eq : (dpFinish true (dpEval true (weightToCaps r 6 w')).1).1 = targetMatP7 := by
    have hget : ∀ x y : Fin 3,
        (dpFinish true (dpEval true (weightToCaps r 6 w')).1).1.get x y = targetMatP7.get x y := by
      intro x y
      have hL := hM6 x y; have hR := hM7 x y
      simp only [h1] at hL hR
      rw [hre6 x y, heq] at hL
      have hWT := hL.trans hR.symm
      change optToWT ((dpFinish true (dpEval true (weightToCaps r 6 w')).1).1.get x y) =
        optToWT (targetMatP7.get x y) at hWT
      cases ha : (dpFinish true (dpEval true (weightToCaps r 6 w')).1).1.get x y <;>
        cases hb : targetMatP7.get x y <;>
        simp only [ha, hb, optToWT] at hWT
      · rfl
      · exact (WithTop.top_ne_coe hWT).elim
      · exact (WithTop.coe_ne_top hWT).elim
      · exact congrArg Option.some (natCast_wt_inj hWT)
    cases hA : (dpFinish true (dpEval true (weightToCaps r 6 w')).1).1
    cases hB : targetMatP7
    have h00 := hget 0 0; have h01 := hget 0 1; have h02 := hget 0 2
    have h10 := hget 1 0; have h11 := hget 1 1; have h12 := hget 1 2
    have h20 := hget 2 0; have h21 := hget 2 1; have h22 := hget 2 2
    rw [hA, hB] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    simp only [Mat3.get] at h00 h01 h02 h10 h11 h12 h20 h21 h22; congr
  match hlist : weightToCaps r 6 w' with
  | [c0, c1, c2, c3] =>
    have hc0 : c0 ∈ [0, 1, 2] := by have := hcs_le c0 (by rw [hlist]; simp); simp; omega
    have hc1 : c1 ∈ [0, 1, 2] := by have := hcs_le c1 (by rw [hlist]; simp); simp; omega
    have hc2 : c2 ∈ [0, 1, 2] := by have := hcs_le c2 (by rw [hlist]; simp); simp; omega
    have hc3 : c3 ∈ [0, 1, 2] := by have := hcs_le c3 (by rw [hlist]; simp); simp; omega
    have hall := noP6MatchesTarget_true
    simp only [noP6MatchesTarget, List.all_eq_true, Bool.not_eq_true'] at hall
    have hne := hall c0 hc0 c1 hc1 c2 hc2 c3 hc3
    rw [hlist] at hMat_eq
    have heval : (dpEval true [c0, c1, c2, c3]).1 =
        (dpStep (dpStep (dpStep (dpStep (dpInit true).1 c0).1 c1).1 c2).1 c3).1 := rfl
    rw [heval] at hMat_eq
    have hbeq := (Mat3.beq_eq_true _ _).mpr hMat_eq
    rw [hbeq] at hne; cases hne
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hlist] at hcs_len; simp at hcs_len

/-! ### Kernel-verified finite DP-state closure and sharp repaired shorter-path theorems -/

private def findRepEvaled (evaled : List (List ℕ × DPState × ℕ)) (st : DPState) :
    Option (List ℕ × DPState × ℕ) :=
  evaled.find? fun e => DPState.beq e.2.1 st

private def tableValid (capEnd : Bool) (capMax maxLen : ℕ) (reps : List (List ℕ)) : Bool :=
  let caps := List.range (capMax + 1)
  let evaled := reps.map fun cs => (cs, dpEval capEnd cs)
  let okEntries := reps.all fun cs =>
    Nat.ble 3 cs.length && Nat.ble cs.length maxLen && cs.all (fun c => Nat.ble c capMax)
  let okBase := caps.all fun c0 =>
    let p0 := dpStep (dpInit capEnd).1 c0
    caps.all fun c1 =>
      let p1 := dpStep p0.1 c1
      caps.all fun c2 =>
        let p2 := dpStep p1.1 c2
        match findRepEvaled evaled p2.1 with
        | none => false
        | some e => Nat.ble e.2.2 ((dpInit capEnd).2 + p0.2 + p1.2 + p2.2)
  let okStep := evaled.all fun e => caps.all fun c =>
    let q := dpStep e.2.1 c
    match findRepEvaled evaled q.1 with
    | none => false
    | some e' => Nat.ble e'.2.2 (e.2.2 + q.2)
  okEntries && okBase && okStep

private theorem exists_rep_of_tableValid {capEnd : Bool} {capMax maxLen : ℕ} {reps : List (List ℕ)}
    (hvalid : tableValid capEnd capMax maxLen reps = true)
    (cs : List ℕ) (hlen : 3 ≤ cs.length) (hcap : ∀ c ∈ cs, c ≤ capMax) :
    let evaled := reps.map fun r => (r, dpEval capEnd r)
    ∃ e ∈ evaled,
      findRepEvaled evaled (dpEval capEnd cs).1 = some e ∧
      3 ≤ e.1.length ∧ e.1.length ≤ maxLen ∧ (∀ c ∈ e.1, c ≤ capMax) ∧
      e.2 = dpEval capEnd e.1 ∧
      e.2.1 = (dpEval capEnd cs).1 ∧
      e.2.2 ≤ (dpEval capEnd cs).2 := by
  let evaled := reps.map fun r => (r, dpEval capEnd r)
  simp only [tableValid, Bool.and_eq_true] at hvalid
  obtain ⟨⟨hokEntries, hokBase⟩, hokStep⟩ := hvalid
  have hentry : ∀ e ∈ evaled,
      3 ≤ e.1.length ∧ e.1.length ≤ maxLen ∧ (∀ c ∈ e.1, c ≤ capMax) ∧ e.2 = dpEval capEnd e.1 := by
    intro e he; simp only [evaled, List.mem_map] at he; obtain ⟨rep, hrep, rfl⟩ := he
    simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at hokEntries
    exact ⟨(hokEntries rep hrep).1.1, (hokEntries rep hrep).1.2, (hokEntries rep hrep).2, rfl⟩
  have hfind_mem : ∀ st e, findRepEvaled evaled st = some e → e ∈ evaled ∧ e.2.1 = st := by
    intro st e hf; unfold findRepEvaled at hf
    have h2 : DPState.beq e.2.1 st = true :=
      List.find?_some (p := fun e : List ℕ × DPState × ℕ => DPState.beq e.2.1 st) hf
    exact ⟨List.mem_of_find?_eq_some hf, (DPState.beq_eq_true _ _).mp h2⟩
  match cs with
  | [] | [_] | [_, _] => simp at hlen
  | c0 :: c1 :: c2 :: tail =>
    have hc0 : c0 ∈ List.range (capMax + 1) := by
      rw [List.mem_range]; have := hcap c0 (by simp); omega
    have hc1 : c1 ∈ List.range (capMax + 1) := by
      rw [List.mem_range]; have := hcap c1 (by simp); omega
    have hc2 : c2 ∈ List.range (capMax + 1) := by
      rw [List.mem_range]; have := hcap c2 (by simp); omega
    have htail_cap : ∀ c ∈ tail, c ≤ capMax := fun c hc => hcap c (by simp [hc])
    clear hlen hcap
    suffices h : ∃ e ∈ evaled,
        findRepEvaled evaled (dpEval capEnd (c0 :: c1 :: c2 :: tail)).1 = some e ∧
        e.2.1 = (dpEval capEnd (c0 :: c1 :: c2 :: tail)).1 ∧
        e.2.2 ≤ (dpEval capEnd (c0 :: c1 :: c2 :: tail)).2 by
      obtain ⟨e, hmem, hf, hst, htot⟩ := h; obtain ⟨h1, h2, h3, h4⟩ := hentry e hmem
      exact ⟨e, hmem, hf, h1, h2, h3, h4, hst, htot⟩
    induction tail using List.reverseRecOn with
    | nil =>
      simp only [List.all_eq_true] at hokBase; have hb := hokBase c0 hc0 c1 hc1 c2 hc2
      have heval3 : dpEval capEnd [c0, c1, c2] =
          let p0 := dpStep (dpInit capEnd).1 c0; let p1 := dpStep p0.1 c1; let p2 := dpStep p1.1 c2
          (p2.1, (dpInit capEnd).2 + p0.2 + p1.2 + p2.2) := rfl
      rw [heval3]
      cases hf :
          findRepEvaled evaled (dpStep (dpStep (dpStep (dpInit capEnd).1 c0).1 c1).1 c2).1 with
      | none => simp [evaled, hf] at hb
      | some e =>
        change (match findRepEvaled evaled _ with | none => false | some e => Nat.ble e.2.2 _) =
          true at hb
        rw [hf] at hb; simp only [Nat.ble_eq] at hb
        obtain ⟨hmem, hst⟩ := hfind_mem _ _ hf
        exact ⟨e, hmem, rfl, hst, hb⟩
    | append_singleton t c ih =>
      have ht_cap : ∀ x ∈ t, x ≤ capMax := fun x hx => htail_cap x (by simp [hx])
      have hc_mem : c ∈ List.range (capMax + 1) := by
        rw [List.mem_range]; have := htail_cap c (by simp); omega
      obtain ⟨e0, hmem0, _, hst0, htot0⟩ := ih ht_cap
      simp only [List.all_eq_true] at hokStep; have hs := hokStep e0 hmem0 c hc_mem
      cases hf : findRepEvaled evaled (dpStep e0.2.1 c).1 with
      | none => simp [evaled, hf] at hs
      | some e1 =>
        change (match findRepEvaled evaled _ with | none => false | some e' => Nat.ble e'.2.2 _) =
          true at hs
        rw [hf] at hs; simp only [Nat.ble_eq] at hs
        obtain ⟨hmem1, hst1⟩ := hfind_mem _ _ hf
        have hcons : c0 :: c1 :: c2 :: (t ++ [c]) = (c0 :: c1 :: c2 :: t) ++ [c] := rfl
        rw [hcons, dpEval_append]
        refine ⟨e1, hmem1, ?_, ?_, ?_⟩
        · dsimp only; rw [← hst0]; exact hf
        · dsimp only; rw [← hst0]; exact hst1
        · dsimp only; rw [← hst0]; omega

/-- 60 canonical representatives covering all reachable DP states for $r \ge 2$ (`P_5..P_9`). -/
private def repTableGe2 : List (List ℕ) :=
  [[0, 0, 0], [0, 0, 1], [0, 1, 1], [0, 1, 2], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1],
   [1, 1, 2], [1, 2, 1], [1, 2, 2], [2, 1, 0], [2, 1, 1], [2, 1, 2], [2, 2, 1], [2, 2, 2],
   [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 1], [0, 0, 1, 2], [0, 1, 1, 0], [0, 1, 1, 1],
   [0, 1, 2, 1], [1, 0, 0, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0],
   [1, 1, 1, 1], [1, 1, 2, 1], [1, 1, 2, 2], [1, 2, 1, 0], [1, 2, 1, 1], [1, 2, 1, 2],
   [1, 2, 2, 1], [2, 1, 0, 0], [2, 1, 2, 1], [2, 2, 1, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1],
   [0, 0, 1, 2, 1], [0, 1, 1, 0, 0], [0, 1, 2, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1, 1, 1],
   [1, 1, 2, 1, 0], [1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [1, 1, 2, 2, 1], [1, 2, 1, 0, 0],
   [1, 2, 1, 2, 1], [1, 2, 2, 1, 1], [2, 1, 2, 1, 1], [0, 0, 1, 1, 0, 0], [0, 0, 1, 2, 1, 1],
   [1, 1, 2, 1, 0, 0], [1, 1, 2, 1, 2, 1], [1, 1, 2, 2, 1, 1], [1, 2, 1, 2, 1, 1],
   [1, 1, 2, 1, 2, 1, 1]]

/-- 60 canonical representatives covering all reachable DP states for $r = 1$ (`P_5..P_10`). -/
private def repTableEq1 : List (List ℕ) :=
  [[0, 0, 0], [0, 0, 1], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [0, 0, 0, 0],
   [0, 0, 0, 1], [0, 0, 1, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1],
   [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1], [0, 0, 1, 1, 0],
   [0, 0, 1, 1, 1], [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 0, 1, 1, 0],
   [1, 0, 1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1, 0, 1],
   [1, 1, 1, 1, 1], [0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1],
   [0, 1, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0], [1, 0, 0, 1, 1, 1], [1, 0, 1, 1, 0, 0],
   [1, 0, 1, 1, 0, 1], [1, 1, 0, 0, 1, 1], [1, 1, 0, 1, 1, 0], [1, 1, 0, 1, 1, 1],
   [1, 1, 1, 0, 0, 1], [1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 0, 1, 1],
   [1, 0, 0, 1, 1, 0, 0], [1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1, 1],
   [1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 0], [1, 1, 0, 1, 1, 0, 1], [1, 1, 1, 0, 0, 1, 1],
   [1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1, 1],
   [1, 1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 1, 1, 0, 1, 1], [1, 1, 1, 0, 0, 1, 1, 1]]

private def repTableEq0 : List (List ℕ) := [[0, 0, 0], [0, 0, 0, 0]]

private theorem repTableGe2_valid : tableValid true 2 7 repTableGe2 = true := by rfl
private theorem repTableEq1_valid : tableValid true 1 8 repTableEq1 = true := by rfl
private theorem repTableEq0_valid : tableValid false 0 4 repTableEq0 = true := by rfl

private def shortenWithTable (capEnd : Bool) (reps : List (List ℕ)) (cs : List ℕ) : List ℕ × ℕ :=
  let evaled := reps.map fun r => (r, dpEval capEnd r)
  let p := dpEval capEnd cs
  match findRepEvaled evaled p.1 with
  | some e => (e.1, p.2 - e.2.2)
  | none => (cs, 0)

/-- Computable path-shortening lookup used by Reduction Rule 6 (`rr:wbdd_path`): given `r` and an
inner capacity list `cs` of length `≥ 3` with entries `≤ min 2 r`, returns a representative inner
capacity list `rep` (length `3..8`, i.e., `P_5..P_10`, and `3..7` when `r ≥ 2`) together with the
non-negative optimal-cost difference `Δ = opt(cs) - opt(rep)`. -/
def shortenPathCaps (r : ℕ) (cs : List ℕ) : List ℕ × ℕ :=
  if 2 ≤ r then shortenWithTable true repTableGe2 cs
  else if r = 1 then shortenWithTable true repTableEq1 cs
  else shortenWithTable false repTableEq0 cs

private theorem shortenWithTable_spec {r maxLen : ℕ} {reps : List (List ℕ)} {cs : List ℕ}
    (hlen : 3 ≤ cs.length) (hcap : ∀ c ∈ cs, c ≤ min 2 r)
    (htv : tableValid (decide (1 ≤ r)) (min 2 r) maxLen reps = true) :
    let res := shortenWithTable (decide (1 ≤ r)) reps cs
    3 ≤ res.1.length ∧ res.1.length ≤ maxLen ∧ (∀ c ∈ res.1, c ≤ min 2 r) ∧
    pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
      pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
    ∀ x y : Fin 3,
      charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
        charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y := by
  obtain ⟨e, _, hf, h1, h2, h3, h4, hst, htot⟩ := exists_rep_of_tableValid htv cs hlen hcap
  have hres : shortenWithTable (decide (1 ≤ r)) reps cs =
      (e.1, (dpEval (decide (1 ≤ r)) cs).2 - e.2.2) := by
    unfold shortenWithTable; simp only [hf]
  suffices ∀ res : List ℕ × ℕ, res = (e.1, (dpEval (decide (1 ≤ r)) cs).2 - e.2.2) →
      3 ≤ res.1.length ∧ res.1.length ≤ maxLen ∧ (∀ c ∈ res.1, c ≤ min 2 r) ∧
      pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
        pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
      ∀ x y : Fin 3,
        charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
          charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y from this _ hres
  rintro _ rfl
  have hcap_cs : ∀ c ∈ cs, c ≤ r := fun c hc => (hcap c hc).trans (min_le_right _ _)
  have hcap_rep : ∀ c ∈ e.1, c ≤ r := fun c hc => (h3 c hc).trans (min_le_right _ _)
  have hfin_cs := dpFinish_spec hcap_cs; have hfin_rep := dpFinish_spec hcap_rep
  refine ⟨h1, h2, h3, ?_, fun x y => ?_⟩
  · dsimp only
    have hopt1 := hfin_rep.1; have hopt2 := hfin_cs.1
    rw [← h4, hst] at hopt1
    have h42 : (dpEval (decide (1 ≤ r)) e.1).2 = e.2.2 := congrArg Prod.snd h4.symm
    omega
  · have hm1 := hfin_rep.2 x y; have hm2 := hfin_cs.2 x y
    rw [← hm1, ← hm2, ← h4, hst]

private lemma shortenPathCaps_eq_helper {r maxLen : ℕ} {reps : List (List ℕ)} {cs : List ℕ}
    {res : List ℕ × ℕ} (hlen : 3 ≤ cs.length) (hcap : ∀ c ∈ cs, c ≤ min 2 r)
    (htv : tableValid (decide (1 ≤ r)) (min 2 r) maxLen reps = true)
    (heq : res = shortenWithTable (decide (1 ≤ r)) reps cs) :
    3 ≤ res.1.length ∧ res.1.length ≤ maxLen ∧ (∀ c ∈ res.1, c ≤ min 2 r) ∧
    pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
      pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
    ∀ x y : Fin 3,
      charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
        charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y := by
  subst heq; exact shortenWithTable_spec hlen hcap htv

theorem shortenPathCaps_spec {r : ℕ} {cs : List ℕ}
    (hlen : 3 ≤ cs.length) (hcap : ∀ c ∈ cs, c ≤ min 2 r) :
    let res := shortenPathCaps r cs
    3 ≤ res.1.length ∧
    res.1.length ≤ (if 2 ≤ r then 7 else if r = 1 then 8 else 4) ∧
    (∀ c ∈ res.1, c ≤ min 2 r) ∧
    pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
      pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
    ∀ x y : Fin 3,
      charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
        charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y := by
  by_cases hr2 : 2 ≤ r
  · have h1 : decide (1 ≤ r) = true := by simp; omega
    have hmin : min 2 r = 2 := by omega
    have htv : tableValid (decide (1 ≤ r)) (min 2 r) 7 repTableGe2 = true := by
      rw [h1, hmin]; exact repTableGe2_valid
    have heq : shortenPathCaps r cs = shortenWithTable (decide (1 ≤ r)) repTableGe2 cs := by
      unfold shortenPathCaps; simp only [hr2, ↓reduceIte, h1]
    simpa only [hr2, ↓reduceIte] using shortenPathCaps_eq_helper hlen hcap htv heq
  · by_cases hr1 : r = 1
    · subst hr1
      have htv : tableValid (decide (1 ≤ 1)) (min 2 1) 8 repTableEq1 = true := repTableEq1_valid
      have heq : shortenPathCaps 1 cs = shortenWithTable (decide (1 ≤ 1)) repTableEq1 cs := rfl
      simpa using shortenPathCaps_eq_helper hlen hcap htv heq
    · have hr0 : r = 0 := by omega
      subst hr0
      have htv : tableValid (decide (1 ≤ 0)) (min 2 0) 4 repTableEq0 = true := repTableEq0_valid
      have heq : shortenPathCaps 0 cs = shortenWithTable (decide (1 ≤ 0)) repTableEq0 cs := rfl
      simpa using shortenPathCaps_eq_helper hlen hcap htv heq

/-- **Sharp Repaired Shorter-Path Theorem for $r \ge 2$**: for every $r \ge 2$, $\ell \ge 5$, and
weighted path $(P_\ell, w) \in \mathcal{P}_\ell$, there exists $\ell' \in \{5, 6, 7, 8, 9\}$ and
$(P_{\ell'}, w') \in \mathcal{P}_{\ell'}$ with identical characteristic matrix
$M(P_{\ell'}, w') = M(P_\ell, w)$ and $\mathrm{opt}(P_{\ell'}, w') \le \mathrm{opt}(P_\ell, w)$. -/
theorem shorter_path_repaired_ge2 {r ℓ : ℕ} (hr : 2 ≤ r) {w : Fin ℓ → ℕ}
    (hw : IsValidPathWeight r ℓ w) :
    ∃ (ℓ' : ℕ) (hℓ' : 5 ≤ ℓ') (_ : ℓ' ≤ 9) (w' : Fin ℓ' → ℕ),
      IsValidPathWeight r ℓ' w' ∧
      pathOpt r ℓ' w' ≤ pathOpt r ℓ w ∧
      charMatrix r ℓ' (by omega) w' =
        charMatrix r ℓ (by have ⟨hℓ, _⟩ := isValidPathWeight_iff.mp hw; omega) w := by
  have ⟨hℓ, _⟩ := isValidPathWeight_iff.mp hw
  have hlen : 3 ≤ (weightToCaps r ℓ w).length := by rw [weightToCaps_length]; omega
  have hcap : ∀ c ∈ weightToCaps r ℓ w, c ≤ min 2 r := weightToCaps_le hw
  have hsp := shortenPathCaps_spec hlen hcap
  simp only [hr, ↓reduceIte] at hsp
  obtain ⟨h3, h7, hrcap, hopt, hmat⟩ := hsp
  obtain ⟨hopt_re, hmat_re⟩ := pathOpt_and_charMatrix_weightToCaps hw
  refine ⟨(shortenPathCaps r (weightToCaps r ℓ w)).1.length + 2, by omega, by omega,
    capsToWeight r (shortenPathCaps r (weightToCaps r ℓ w)).1,
    capsToWeight_isValid h3 hrcap, by omega, ?_⟩
  funext x y; exact (hmat x y).trans (hmat_re (by omega) x y)

/-- **Uniform Repaired Shorter-Path Theorem (all $r \ge 0$, matching `main.tex:977`)**: for every
$r \ge 0$, $\ell \ge 5$, and weighted path $(P_\ell, w) \in \mathcal{P}_\ell$, there exists
$\ell' \in \{5, \dots, 10\}$ and $(P_{\ell'}, w') \in \mathcal{P}_{\ell'}$ with identical
characteristic matrix $M(P_{\ell'}, w') = M(P_\ell, w)$ and
$\mathrm{opt}(P_{\ell'}, w') \le \mathrm{opt}(P_\ell, w)$. -/
theorem shorter_path_uniform {r ℓ : ℕ} {w : Fin ℓ → ℕ} (hw : IsValidPathWeight r ℓ w) :
    ∃ (ℓ' : ℕ) (hℓ' : 5 ≤ ℓ') (_ : ℓ' ≤ 10) (w' : Fin ℓ' → ℕ),
      IsValidPathWeight r ℓ' w' ∧
      pathOpt r ℓ' w' ≤ pathOpt r ℓ w ∧
      charMatrix r ℓ' (by omega) w' =
        charMatrix r ℓ (by have ⟨hℓ, _⟩ := isValidPathWeight_iff.mp hw; omega) w := by
  have ⟨hℓ, _⟩ := isValidPathWeight_iff.mp hw
  have hlen : 3 ≤ (weightToCaps r ℓ w).length := by rw [weightToCaps_length]; omega
  have hcap : ∀ c ∈ weightToCaps r ℓ w, c ≤ min 2 r := weightToCaps_le hw
  obtain ⟨h3, hmax, hrcap, hopt, hmat⟩ := shortenPathCaps_spec hlen hcap
  obtain ⟨hopt_re, hmat_re⟩ := pathOpt_and_charMatrix_weightToCaps hw
  have h10 : (shortenPathCaps r (weightToCaps r ℓ w)).1.length + 2 ≤ 10 := by
    split_ifs at hmax <;> omega
  refine ⟨(shortenPathCaps r (weightToCaps r ℓ w)).1.length + 2, by omega, h10,
    capsToWeight r (shortenPathCaps r (weightToCaps r ℓ w)).1,
    capsToWeight_isValid h3 hrcap, by omega, ?_⟩
  funext x y; exact (hmat x y).trans (hmat_re (by omega) x y)

end Papers.arxiv_2308_00501
