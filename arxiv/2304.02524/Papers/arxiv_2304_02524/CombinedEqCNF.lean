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

public import Papers.arxiv_2304_02524.BiTwoSATPlanar

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi

/-!
# Appendix B.2 (Theorem 7, Part 1): Degree-Bounded `EqCNF` Carrier and Planarization Stage

Introduces the intermediate carrier `EqCNF` (CNF clauses paired with explicit binary equality
constraints `(u, v)` whose variable participation degree `varDeg` stays `≤ 3` at every stage),
iterated straight-line planar edge subdivision (`subdivideEdgeIterGraph`), and **Stage 1**
(`eqFromPlanar`) of **Theorem 7** (, `qpl_paper.tex:690–710`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. `EqCNF` Carrier, Polynomial-Time Encoding, and Bipartite Incidence Graph -/

/-- Intermediate CNF formula with explicit binary variable-equality wires `(u, v)` (`x_u = x_v`),
allowing each ZH reduction stage of Theorem 7 (`#SAT → #PL-SAT → #PL-2SAT → #MON-PL-2SAT →
#MON-BI-PL-2SAT → #MON-BI-PL-3DEG-2SAT`) to keep variable degree `≤ 3` combinatorially before
realizing all equality wires simultaneously as Fibonacci positive `2-SAT` chains. -/
@[ext]
structure EqCNF where
  /-- Number of declared Boolean variables `0, …, numVars - 1`. -/
  numVars : ℕ
  /-- Ordinary CNF clauses over `0, …, numVars - 1`. -/
  clauses : CNF ℕ
  /-- Binary equality wires `(u, v)` enforcing `x_u = x_v`. -/
  eqs : List (ℕ × ℕ)
  deriving DecidableEq

/-- Canonical binary encoding of `EqCNF` (`numVars` in unary, `clauses` in `encCNF`, `eqs` as binary
index pairs). -/
@[expose]
def encEqCNF : EqCNF ↪ List Bool where
  toFun E :=
    encPair encUnary (encPair encCNF (encList (encPair encNat encNat)))
      (E.numVars, (E.clauses, E.eqs))
  inj' E₁ E₂ h := by
    have hp := (encPair encUnary (encPair encCNF (encList (encPair encNat encNat)))).injective h
    rcases Prod.mk.inj hp with ⟨h1, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
    exact EqCNF.ext h1 h2 h3

theorem computableInPolyTime_eqCNF_numVars :
    ComputableInPolyTime EqCNF.numVars encEqCNF encUnary := by
  have htup : ComputableInPolyTime
      (fun E : EqCNF ↦ (E.numVars, (E.clauses, E.eqs))) encEqCNF
      (encPair encUnary (encPair encCNF (encList (encPair encNat encNat)))) :=
    (ComputableInPolyTime.id' (encIn := encEqCNF)).of_enc_eq fun _ ↦ rfl
  exact ((ComputableInPolyTime.fst encUnary
    (encPair encCNF (encList (encPair encNat encNat)))).comp htup).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_eqCNF_clauses :
    ComputableInPolyTime EqCNF.clauses encEqCNF encCNF := by
  have htup : ComputableInPolyTime
      (fun E : EqCNF ↦ (E.numVars, (E.clauses, E.eqs))) encEqCNF
      (encPair encUnary (encPair encCNF (encList (encPair encNat encNat)))) :=
    (ComputableInPolyTime.id' (encIn := encEqCNF)).of_enc_eq fun _ ↦ rfl
  have hsnd := (ComputableInPolyTime.snd encUnary
    (encPair encCNF (encList (encPair encNat encNat)))).comp htup
  exact ((ComputableInPolyTime.fst encCNF (encList (encPair encNat encNat))).comp hsnd).of_enc_eq
    fun _ ↦ rfl

theorem computableInPolyTime_eqCNF_eqs :
    ComputableInPolyTime EqCNF.eqs encEqCNF (encList (encPair encNat encNat)) := by
  have htup : ComputableInPolyTime
      (fun E : EqCNF ↦ (E.numVars, (E.clauses, E.eqs))) encEqCNF
      (encPair encUnary (encPair encCNF (encList (encPair encNat encNat)))) :=
    (ComputableInPolyTime.id' (encIn := encEqCNF)).of_enc_eq fun _ ↦ rfl
  have hsnd := (ComputableInPolyTime.snd encUnary
    (encPair encCNF (encList (encPair encNat encNat)))).comp htup
  exact ((ComputableInPolyTime.snd encCNF (encList (encPair encNat encNat))).comp hsnd).of_enc_eq
    fun _ ↦ rfl

theorem computableInPolyTime_eqCNF_mk {α : Type} {encA : α ↪ List Bool}
    {n : α → ℕ} {cs : α → CNF ℕ} {eqs : α → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encA encUnary)
    (hcs : ComputableInPolyTime cs encA encCNF)
    (heqs : ComputableInPolyTime eqs encA (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a ↦ EqCNF.mk (n a) (cs a) (eqs a)) encA encEqCNF :=
  (hn.prod (hcs.prod heqs)).of_enc_eq fun _ ↦ rfl

/-- Well-formedness of `E : EqCNF`: all clause and equality indices are `< E.numVars`, and no
equality wire is a self-loop (`p.1 ≠ p.2`). -/
@[expose]
def EqCNF.WellFormed (E : EqCNF) : Prop :=
  (∀ v ∈ E.clauses.vars, v < E.numVars) ∧
    (∀ p ∈ E.eqs, p.1 < E.numVars ∧ p.2 < E.numVars ∧ p.1 ≠ p.2)

/-- Boolean evaluation of `E : EqCNF` on `τ : Fin E.numVars → Bool`. -/
@[expose]
def EqCNF.eval (E : EqCNF) (τ : Fin E.numVars → Bool) : Bool :=
  E.clauses.eval (fun v ↦ if h : v < E.numVars then τ ⟨v, h⟩ else false) &&
    E.eqs.all fun p ↦
      (if h1 : p.1 < E.numVars then τ ⟨p.1, h1⟩ else false) ==
        (if h2 : p.2 < E.numVars then τ ⟨p.2, h2⟩ else false)

theorem EqCNF.eval_eq_and (E : EqCNF) (τ : Fin E.numVars → Bool) :
    E.eval τ =
      (E.clauses.eval (fun v ↦ if h : v < E.numVars then τ ⟨v, h⟩ else false) &&
        E.eqs.all fun p ↦
          (if h1 : p.1 < E.numVars then τ ⟨p.1, h1⟩ else false) ==
            (if h2 : p.2 < E.numVars then τ ⟨p.2, h2⟩ else false)) := rfl

/-- Exact satisfying-assignment count `#(E)` of `E : EqCNF`. -/
@[expose]
def EqCNF.modelCount (E : EqCNF) : ℕ :=
  (Finset.univ.filter fun τ : Fin E.numVars → Bool ↦ E.eval τ = true).card

theorem EqCNF.modelCount_eq_card (E : EqCNF) :
    E.modelCount = (Finset.univ.filter fun τ : Fin E.numVars → Bool ↦ E.eval τ = true).card := rfl

theorem EqCNF.modelCount_le_two_pow (E : EqCNF) :
    E.modelCount ≤ 2 ^ E.numVars :=
  (Finset.card_filter_le (Finset.univ : Finset (Fin E.numVars → Bool)) _).trans (by simp)

/-- Total incidence degree of variable `v` in `E` (clause occurrences plus equality endpoints). -/
@[expose]
def EqCNF.varDeg (E : EqCNF) (v : ℕ) : ℕ :=
  E.clauses.vars.count v + (E.eqs.map Prod.fst).count v + (E.eqs.map Prod.snd).count v

theorem EqCNF.varDeg_eq_counts (E : EqCNF) (v : ℕ) :
    E.varDeg v = E.clauses.vars.count v + (E.eqs.map Prod.fst).count v +
      (E.eqs.map Prod.snd).count v := rfl

/-- Every variable has total participation degree at most `3` across clauses and equality wires. -/
@[expose]
def EqCNF.IsThreeDeg (E : EqCNF) : Prop :=
  ∀ v : ℕ, E.varDeg v ≤ 3

/-- Bipartite variable-(clause ⊕ equality) incidence graph of `E : EqCNF`. -/
@[expose]
def EqCNF.bipartiteGraph (E : EqCNF) :
    _root_.SimpleGraph (Fin E.numVars ⊕ (Fin E.clauses.length ⊕ Fin E.eqs.length)) where
  Adj
    | Sum.inl w, Sum.inr (Sum.inl j) => w.1 ∈ clauseVars (E.clauses[j.1])
    | Sum.inr (Sum.inl j), Sum.inl w => w.1 ∈ clauseVars (E.clauses[j.1])
    | Sum.inl w, Sum.inr (Sum.inr l) => w.1 = (E.eqs[l.1]).1 ∨ w.1 = (E.eqs[l.1]).2
    | Sum.inr (Sum.inr l), Sum.inl w => w.1 = (E.eqs[l.1]).1 ∨ w.1 = (E.eqs[l.1]).2
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (w | (j | l)) (w' | (j' | l')) h <;> exact h⟩
  loopless := ⟨by rintro (w | (j | l)) h <;> exact h⟩

@[simp] theorem EqCNF.bipartiteGraph_adj_inl_inl (E : EqCNF) (w₁ w₂ : Fin E.numVars) :
    E.bipartiteGraph.Adj (Sum.inl w₁) (Sum.inl w₂) ↔ False :=
  (Iff.rfl : E.bipartiteGraph.Adj (Sum.inl w₁) (Sum.inl w₂) ↔ False)

@[simp] theorem EqCNF.bipartiteGraph_adj_inr_inr (E : EqCNF)
    (u₁ u₂ : Fin E.clauses.length ⊕ Fin E.eqs.length) :
    E.bipartiteGraph.Adj (Sum.inr u₁) (Sum.inr u₂) ↔ False := by
  rcases u₁ with j₁ | l₁ <;> rcases u₂ with j₂ | l₂
  · exact (Iff.rfl : E.bipartiteGraph.Adj (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inl j₂)) ↔ False)
  · exact (Iff.rfl : E.bipartiteGraph.Adj (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inr l₂)) ↔ False)
  · exact (Iff.rfl : E.bipartiteGraph.Adj (Sum.inr (Sum.inr l₁)) (Sum.inr (Sum.inl j₂)) ↔ False)
  · exact (Iff.rfl : E.bipartiteGraph.Adj (Sum.inr (Sum.inr l₁)) (Sum.inr (Sum.inr l₂)) ↔ False)

/-- Straight-line planarity of `E : EqCNF`. -/
@[expose]
def EqCNF.IsStraightLinePlanar (E : EqCNF) : Prop :=
  E.WellFormed ∧ PaperLib.SimpleGraph.HasStraightLineDrawing E.bipartiteGraph

/-! ### 2. Canonical Unsatisfiable `unsatEqCNF` -/

/-- Canonical `2`-variable unsatisfiable `EqCNF` (`x₀ ∧ ¬x₁ ∧ (x₀ = x₁)`). -/
@[expose]
def unsatEqCNF : EqCNF :=
  ⟨2, [[(0, true)], [(1, false)]], [(0, 1)]⟩

theorem unsatEqCNF_wellFormed : unsatEqCNF.WellFormed := by
  refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · change v ∈ [0, 1] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> decide
  · simp only [unsatEqCNF, List.mem_singleton] at hp
    subst hp; decide

theorem unsatEqCNF_modelCount : unsatEqCNF.modelCount = 0 := by
  rw [EqCNF.modelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hτ
  dsimp only [unsatEqCNF] at τ
  dsimp only [EqCNF.eval, unsatEqCNF] at hτ
  rw [Bool.and_eq_true] at hτ
  rcases hτ with ⟨hcl, heq⟩
  simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval] at hcl
  simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at heq
  have h0 : τ 0 = true := by simpa using hcl.1
  have h1 : τ 1 = false := by simpa using hcl.2
  have h01 : τ 0 = τ 1 := by simpa using heq
  rw [h0, h1] at h01
  cases h01

theorem unsatEqCNF_clauses_len :
    ∀ c ∈ unsatEqCNF.clauses, 1 ≤ c.length ∧ c.length ≤ 3 := by
  intro c hc
  simp only [unsatEqCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

theorem unsatEqCNF_clauses_vars_nodup : unsatEqCNF.clauses.vars.Nodup := by
  decide

theorem unsatEqCNF_isThreeDeg : unsatEqCNF.IsThreeDeg := by
  intro v
  rcases v with _ | _ | v'
  · decide
  · decide
  · have h1 : unsatEqCNF.clauses.vars.count (v' + 2) = 0 :=
      List.count_eq_zero.mpr (by simp [unsatEqCNF, CNF.vars])
    have h2 : (unsatEqCNF.eqs.map Prod.fst).count (v' + 2) = 0 :=
      List.count_eq_zero.mpr (by simp [unsatEqCNF])
    have h3 : (unsatEqCNF.eqs.map Prod.snd).count (v' + 2) = 0 :=
      List.count_eq_zero.mpr (by simp [unsatEqCNF])
    change unsatEqCNF.clauses.vars.count (v' + 2) +
      (unsatEqCNF.eqs.map Prod.fst).count (v' + 2) +
      (unsatEqCNF.eqs.map Prod.snd).count (v' + 2) ≤ 3
    omega

private def unsatPosN : Fin 5 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 4
  | 4 => 2

private lemma unsatPosN_injective : Function.Injective unsatPosN := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [unsatPosN] at h ⊢

private def unsatPathGraph : _root_.SimpleGraph (Fin 5) where
  Adj a b :=
    (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
    (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
    (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨
    (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)
  symm := ⟨by intro a b; omega⟩
  loopless := ⟨by intro a; omega⟩

private lemma unsatPathGraph_adj_step {a b : Fin 5} (h : unsatPathGraph.Adj a b) :
    unsatPosN a + 1 = unsatPosN b ∨ unsatPosN b + 1 = unsatPosN a := by
  fin_cases a <;> fin_cases b <;> simp [unsatPathGraph, unsatPosN] at h ⊢

private lemma unsatPathGraph_openSegment_bounds {a b : Fin 5} (h : unsatPathGraph.Adj a b)
    {z : ℂ} (hz : z ∈ openSegment ℝ ((unsatPosN a : ℕ) : ℂ) ((unsatPosN b : ℕ) : ℂ)) :
    ((min (unsatPosN a) (unsatPosN b) : ℕ) : ℝ) < z.re ∧
      z.re < ((min (unsatPosN a) (unsatPosN b) : ℕ) : ℝ) + 1 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  have hre : (s • ((unsatPosN a : ℕ) : ℂ) + t • ((unsatPosN b : ℕ) : ℂ)).re =
      s * (unsatPosN a : ℝ) + t * (unsatPosN b : ℝ) := by simp
  rw [hre]
  rcases unsatPathGraph_adj_step h with h1 | h2
  · have hm : min (unsatPosN a) (unsatPosN b) = unsatPosN a := min_eq_left (by omega)
    have hcast : (unsatPosN b : ℝ) = (unsatPosN a : ℝ) + 1 := by exact_mod_cast h1.symm
    rw [hm, hcast]; constructor <;> nlinarith
  · have hm : min (unsatPosN a) (unsatPosN b) = unsatPosN b := min_eq_right (by omega)
    have hcast : (unsatPosN a : ℝ) = (unsatPosN b : ℝ) + 1 := by exact_mod_cast h2.symm
    rw [hm, hcast]; constructor <;> nlinarith

private lemma unsatPathGraph_planar :
    PaperLib.SimpleGraph.HasStraightLineDrawing unsatPathGraph := by
  refine isStraightLinePlanar_of_openSegment (fun i : Fin 5 ↦ ((unsatPosN i : ℕ) : ℂ))
    (fun a b h ↦ unsatPosN_injective (Nat.cast_injective h)) ?_ ?_
  · intro a b hab w _ _ hw
    have hb := unsatPathGraph_openSegment_bounds hab hw
    simp only [Complex.natCast_re] at hb
    have h1 : min (unsatPosN a) (unsatPosN b) < unsatPosN w := by exact_mod_cast hb.1
    have h2 : unsatPosN w < min (unsatPosN a) (unsatPosN b) + 1 := by exact_mod_cast hb.2
    omega
  · intro a b c d hab hcd hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := unsatPathGraph_openSegment_bounds hab hz1
    have h2 := unsatPathGraph_openSegment_bounds hcd hz2
    have hm_ne : min (unsatPosN a) (unsatPosN b) ≠ min (unsatPosN c) (unsatPosN d) := by
      intro hm
      apply hne
      rcases unsatPathGraph_adj_step hab with hba | hba <;>
        rcases unsatPathGraph_adj_step hcd with hdc | hdc
      · have ha : unsatPosN a = unsatPosN c := by omega
        have hb : unsatPosN b = unsatPosN d := by omega
        rw [unsatPosN_injective ha, unsatPosN_injective hb]
      · have ha : unsatPosN a = unsatPosN d := by omega
        have hb : unsatPosN b = unsatPosN c := by omega
        rw [unsatPosN_injective ha, unsatPosN_injective hb, Sym2.eq_swap]
      · have ha : unsatPosN a = unsatPosN d := by omega
        have hb : unsatPosN b = unsatPosN c := by omega
        rw [unsatPosN_injective ha, unsatPosN_injective hb, Sym2.eq_swap]
      · have ha : unsatPosN a = unsatPosN c := by omega
        have hb : unsatPosN b = unsatPosN d := by omega
        rw [unsatPosN_injective ha, unsatPosN_injective hb]
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have hle : ((min (unsatPosN a) (unsatPosN b) : ℕ) : ℝ) + 1 ≤
          ((min (unsatPosN c) (unsatPosN d) : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have hle : ((min (unsatPosN c) (unsatPosN d) : ℕ) : ℝ) + 1 ≤
          ((min (unsatPosN a) (unsatPosN b) : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith

theorem unsatEqCNF_isStraightLinePlanar : unsatEqCNF.IsStraightLinePlanar := by
  refine ⟨unsatEqCNF_wellFormed, ?_⟩
  let f : Fin 2 ⊕ (Fin 2 ⊕ Fin 1) → Fin 5
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inl 1) => 3
    | Sum.inr (Sum.inr 0) => 4
  have hf : Function.Injective f := by
    rintro (a | (a | a)) (b | (b | b)) h <;> fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
  refine (isStraightLinePlanar_comap_injective unsatPathGraph_planar hf).mono ?_
  rintro (a | (a | a)) (b | (b | b)) hadj <;> fin_cases a <;> fin_cases b <;>
    simp [unsatEqCNF, EqCNF.bipartiteGraph, f, unsatPathGraph] at hadj ⊢

/-! ### 3. Iterated Straight-Line Planar Edge Subdivision -/

/-- Subdividing an edge `{a, b}` of `G` by inserting `k` internal vertices `Sum.inr 0, …,
Sum.inr (k - 1)` along a path between `Sum.inl a` and `Sum.inl b` (for `k = 0`, `G` is unchanged).
-/
@[expose]
def subdivideEdgeIterGraph {W : Type*} (G : _root_.SimpleGraph W) (a b : W) (k : ℕ) :
    _root_.SimpleGraph (W ⊕ Fin k) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ (k = 0 ∨ s(x, y) ≠ s(a, b))
    | Sum.inl x, Sum.inr i => (i.1 = 0 ∧ x = a) ∨ (i.1 + 1 = k ∧ x = b)
    | Sum.inr i, Sum.inl y => (i.1 = 0 ∧ y = a) ∨ (i.1 + 1 = k ∧ y = b)
    | Sum.inr i, Sum.inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact ⟨h.1.symm, h.2.imp id fun hne heq ↦ hne (Sym2.eq_swap.trans heq)⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h.1
    · omega⟩

@[simp] theorem subdivideEdgeIterGraph_adj_inl_inl {W : Type*} (G : _root_.SimpleGraph W)
    (a b : W) (k : ℕ) (x y : W) :
    (subdivideEdgeIterGraph G a b k).Adj (Sum.inl x) (Sum.inl y) ↔
      G.Adj x y ∧ (k = 0 ∨ s(x, y) ≠ s(a, b)) := Iff.rfl

@[simp] theorem subdivideEdgeIterGraph_adj_inl_inr {W : Type*} (G : _root_.SimpleGraph W)
    (a b : W) (k : ℕ) (x : W) (i : Fin k) :
    (subdivideEdgeIterGraph G a b k).Adj (Sum.inl x) (Sum.inr i) ↔
      (i.1 = 0 ∧ x = a) ∨ (i.1 + 1 = k ∧ x = b) := Iff.rfl

@[simp] theorem subdivideEdgeIterGraph_adj_inr_inl {W : Type*} (G : _root_.SimpleGraph W)
    (a b : W) (k : ℕ) (i : Fin k) (y : W) :
    (subdivideEdgeIterGraph G a b k).Adj (Sum.inr i) (Sum.inl y) ↔
      (i.1 = 0 ∧ y = a) ∨ (i.1 + 1 = k ∧ y = b) := Iff.rfl

@[simp] theorem subdivideEdgeIterGraph_adj_inr_inr {W : Type*} (G : _root_.SimpleGraph W)
    (a b : W) (k : ℕ) (i j : Fin k) :
    (subdivideEdgeIterGraph G a b k).Adj (Sum.inr i) (Sum.inr j) ↔
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

/-- Iteratively subdividing an adjacent edge `a ~ b` of a straight-line planar graph `k`
times preserves straight-line planarity. -/
theorem isStraightLinePlanar_subdivideEdgeIter {W : Type*} {G : _root_.SimpleGraph W}
    (hG : PaperLib.SimpleGraph.HasStraightLineDrawing G) {a b : W} (hab : G.Adj a b) (k : ℕ) :
    PaperLib.SimpleGraph.HasStraightLineDrawing (subdivideEdgeIterGraph G a b k) := by
  induction k with
  | zero =>
    let iso : G ≃g subdivideEdgeIterGraph G a b 0 :=
      { toFun := Sum.inl
        invFun := Sum.elim id Fin.elim0
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
        map_rel_iff' := by
          rintro x y
          change (subdivideEdgeIterGraph G a b 0).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y
          simp [subdivideEdgeIterGraph] }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hG
  | succ k ih =>
    let uLast : W ⊕ Fin k :=
      if hk : k = 0 then Sum.inl a else Sum.inr ⟨k - 1, by omega⟩
    have hadj_last : (subdivideEdgeIterGraph G a b k).Adj uLast (Sum.inl b) := by
      by_cases hk : k = 0
      · subst hk
        dsimp only [uLast]
        simp [subdivideEdgeIterGraph, hab]
      · dsimp only [uLast]
        rw [dite_eq_right hk]
        dsimp only [subdivideEdgeIterGraph]
        exact Or.inr ⟨by omega, rfl⟩
    have hstep := isStraightLinePlanar_subdivideEdge ih hadj_last
    have hab_ne : a ≠ b := hab.ne
    let iso : subdivideEdgeGraph (subdivideEdgeIterGraph G a b k) uLast (Sum.inl b) ≃g
        subdivideEdgeIterGraph G a b (k + 1) :=
      { toFun
          | none => Sum.inr ⟨k, Nat.lt_succ_self k⟩
          | some (Sum.inl x) => Sum.inl x
          | some (Sum.inr i) => Sum.inr i.castSucc
        invFun
          | Sum.inl x => some (Sum.inl x)
          | Sum.inr j =>
            if hj : j.1 < k then some (Sum.inr ⟨j.1, hj⟩) else none
        left_inv := by
          rintro (_ | (x | i))
          · simp
          · rfl
          · simp [i.2]
        right_inv := by
          rintro (x | j)
          · rfl
          · by_cases hj : j.1 < k
            · simp [hj]
            · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; have := j.2; omega)
              subst hjk; simp
        map_rel_iff' := by
          rintro (_ | (x | i)) (_ | (y | j))
          · simp [subdivideEdgeIterGraph]
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_none_some,
              subdivideEdgeIterGraph, uLast]
            by_cases hk : k = 0
            · subst hk
              simp only [↓reduceDIte, Sum.inl.injEq]
              tauto
            · rw [dite_eq_right hk]
              simp only [reduceCtorEq, Sum.inl.injEq, false_or]
              constructor
              · rintro (⟨h0, _⟩ | ⟨_, rfl⟩)
                · omega
                · exact rfl
              · rintro rfl; exact Or.inr ⟨trivial, rfl⟩
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_none_some,
              subdivideEdgeIterGraph, uLast]
            by_cases hk : k = 0
            · subst hk; exact j.elim0
            · rw [dite_eq_right hk]
              simp only [Fin.val_castSucc, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, or_false]
              have hj := j.2
              omega
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_some_none,
              subdivideEdgeIterGraph, uLast]
            by_cases hk : k = 0
            · subst hk
              simp only [↓reduceDIte, Sum.inl.injEq]
              tauto
            · rw [dite_eq_right hk]
              simp only [reduceCtorEq, Sum.inl.injEq, false_or]
              constructor
              · rintro (⟨h0, _⟩ | ⟨_, rfl⟩)
                · omega
                · exact rfl
              · rintro rfl; exact Or.inr ⟨trivial, rfl⟩
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_some_some,
              subdivideEdgeIterGraph, uLast]
            by_cases hk : k = 0
            · subst hk
              simp only [↓reduceDIte, true_or, and_true, Nat.zero_add, Nat.succ_ne_zero, false_or]
              refine and_congr_right fun _ ↦ not_congr ?_
              simp [Sum.inl.injEq]
            · rw [dite_eq_right hk]
              simp only [hk, false_or, Nat.succ_ne_zero]
              have hne_sym : s((Sum.inl x : W ⊕ Fin k), Sum.inl y) ≠
                  s(Sum.inr ⟨k - 1, by omega⟩, Sum.inl b) := by
                intro heq
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
              exact (and_iff_left hne_sym).symm
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_some_some,
              subdivideEdgeIterGraph, uLast]
            have hj := j.2
            by_cases hk : k = 0
            · subst hk; exact j.elim0
            · rw [dite_eq_right hk]
              simp only [Fin.val_castSucc]
              constructor
              · rintro (⟨hj0, rfl⟩ | ⟨hjk, _⟩)
                · refine ⟨Or.inl ⟨hj0, rfl⟩, fun heq ↦ ?_⟩
                  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · cases h1
                  · exact hab_ne (Sum.inl.inj h1)
                · omega
              · rintro ⟨h1, h2⟩
                rcases h1 with ⟨hj0, rfl⟩ | ⟨hjk, rfl⟩
                · exact Or.inl ⟨hj0, rfl⟩
                · exfalso; apply h2
                  rw [Sym2.eq_iff]
                  exact Or.inr ⟨rfl, congrArg Sum.inr (Fin.ext (by dsimp only; omega))⟩
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_some_none,
              subdivideEdgeIterGraph, uLast]
            by_cases hk : k = 0
            · subst hk; exact i.elim0
            · rw [dite_eq_right hk]
              simp only [Fin.val_castSucc, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, or_false]
              have hi := i.2
              omega
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_some_some,
              subdivideEdgeIterGraph, uLast]
            have hi := i.2
            by_cases hk : k = 0
            · subst hk; exact i.elim0
            · rw [dite_eq_right hk]
              simp only [Fin.val_castSucc]
              constructor
              · rintro (⟨hi0, rfl⟩ | ⟨hik, _⟩)
                · refine ⟨Or.inl ⟨hi0, rfl⟩, fun heq ↦ ?_⟩
                  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hab_ne (Sum.inl.inj h2)
                  · cases h1
                · omega
              · rintro ⟨h1, h2⟩
                rcases h1 with ⟨hi0, rfl⟩ | ⟨hik, rfl⟩
                · exact Or.inl ⟨hi0, rfl⟩
                · exfalso; apply h2
                  rw [Sym2.eq_iff]
                  exact Or.inl ⟨congrArg Sum.inr (Fin.ext (by dsimp only; omega)), rfl⟩
          · simp only [Equiv.coe_fn_mk, subdivideEdgeGraph_adj_some_some,
              subdivideEdgeIterGraph, uLast, Fin.val_castSucc]
            refine ⟨fun h ↦ ⟨h, fun heq ↦ ?_⟩, fun h ↦ h.1⟩
            by_cases hk : k = 0
            · subst hk; exact i.elim0
            · rw [dite_eq_right hk] at heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · cases h2
              · cases h1 }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hstep

/-! ### 4. Stage 1 (`eqFromPlanar`): Parsimonious Planarization into Degree-`≤ 3` `EqCNF` -/

private def eqFromRouteSubdivide (U : ℕ) (F : CNF ℕ)
    (routes : List Cslib.Orthogonal.Route) : EqCNF :=
  let dvars := F.distinctVars
  let V₀ := dvars.length
  let occs := occurrences F
  let E₀ := occs.length
  let totalSegs := segOffset routes E₀
  let wIdx (e i : ℕ) : ℕ := V₀ + segOffset routes e + i
  let wEnd (e : ℕ) : ℕ := wIdx e (segCount routes e - 1)
  let mainClauses : CNF ℕ :=
    (List.range F.length).map fun j ↦
      ((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).map
        fun e ↦ (wEnd e, (occs.getD e dummyOcc).lit.2)
  let links : List (ℕ × ℕ) :=
    (List.range E₀).flatMap fun e ↦
      (List.range (segCount routes e)).map fun i ↦
        (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1 else wIdx e (i - 1),
         wIdx e i)
  if mainClauses.any List.isEmpty then unsatEqCNF
  else ⟨V₀ + totalSegs + U, mainClauses, links⟩

/-- **Stage 1 (`eqFromPlanar`)**: parsimonious polynomial-time planarization of `φ : DeclaredCNF`
into a straight-line planar `EqCNF` with non-empty width-`≤ 3` clauses, `clauses.vars.Nodup`, and
total variable degree `varDeg ≤ 3`. -/
def eqFromPlanar (φ : DeclaredCNF) : EqCNF :=
  if φ.wellFormed then
    let ψ₀ := normCNF φ.numVars φ.formula
    let U := φ.numVars - ψ₀.numVars
    let ψ₃ := toSharpThreeSAT ψ₀
    let out := toDrawnPlanarThreeSAT ψ₃
    eqFromRouteSubdivide U out.formula out.drawing.2
  else
    unsatEqCNF

private lemma flatMap_two_len (l : List (ℕ × ℕ)) :
    (l.flatMap fun p ↦ ([[(p.1, false), (p.2, true)], [(p.1, true), (p.2,
      false)]] : CNF ℕ)).length =
      2 * l.length := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

private lemma flatMap_two_getElem_even (l : List (ℕ × ℕ)) (k : ℕ) (hk : k < l.length) :
    (l.flatMap fun p ↦
      ([[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]] : CNF ℕ))[2 * k]'(by
        rw [flatMap_two_len]; omega) =
      [(l[k].1, false), (l[k].2, true)] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons p tl ih =>
    rcases k with _ | k'
    · simp
    · have hk' : k' < tl.length := by simp at hk; omega
      have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        hidx]
      exact ih k' hk'

private theorem computableInPolyTime_eqFromRouteSubdivide_comp {α : Type} {encA : α ↪ List Bool}
    {UOf : α → ℕ} {FOf : α → CNF ℕ} {routesOf : α → List Cslib.Orthogonal.Route}
    (hU : ComputableInPolyTime UOf encA encUnary)
    (hF : ComputableInPolyTime FOf encA encCNF)
    (hroutes : ComputableInPolyTime routesOf encA (encList Cslib.Orthogonal.encRoute)) :
    ComputableInPolyTime (fun a ↦ eqFromRouteSubdivide (UOf a) (FOf a) (routesOf a))
      encA encEqCNF := by
  have hseg : ComputableInPolyTime (fun p : α × ℕ ↦ segCount (routesOf p.1) p.2)
      (encPair encA encUnary) encUnary := by
    have hr1 : ComputableInPolyTime (fun p : α × ℕ ↦ routesOf p.1)
        (encPair encA encUnary) (encList (encList Cslib.Orthogonal.encPoint)) :=
      (hroutes.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
    have hr_get := ComputableInPolyTime.listGetDWithInput hr1 (ComputableInPolyTime.snd _ _) []
    have hlen := (ComputableInPolyTime.length_list Cslib.Orthogonal.encPoint).comp hr_get
    exact (by fun_prop : ComputableInPolyTime (fun n : ℕ ↦ max 1 (n - 1))
      encUnary encUnary).comp hlen
  have hsegOff : ComputableInPolyTime (fun p : α × ℕ ↦ segOffset (routesOf p.1) p.2)
      (encPair encA encUnary) encUnary := by
    have hrep : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦ List.replicate (segCount (routesOf q.1.1) q.2) false)
        (encPair (encPair encA encUnary) encUnary) (encList encBool) := by
      have hsc : ComputableInPolyTime
          (fun q : (α × ℕ) × ℕ ↦ segCount (routesOf q.1.1) q.2)
          (encPair (encPair encA encUnary) encUnary) encUnary :=
        hseg.comp (((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
      fun_prop
    have hrng : ComputableInPolyTime (fun p : α × ℕ ↦ List.range p.2)
        (encPair encA encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.snd _ _)
    have hflat := ComputableInPolyTime.flatMapWithInput
      (f := fun (p : α × ℕ) (k : ℕ) ↦ List.replicate (segCount (routesOf p.1) k) false)
      hrng hrep
    refine ((ComputableInPolyTime.length_list encBool).comp hflat).of_enc_eq fun _ ↦ ?_
    congr 1; simp [segOffset_eq_sum, List.length_flatMap]
  have hdvars := (CNF.computableInPolyTime_distinctVars encNat).comp hF
  have hoccs := (Cslib.Logic.PL.computableInPolyTime_occurrences encNat).comp hF
  have hV₀ := (ComputableInPolyTime.length_list encNat).comp hdvars
  have hE₀ := (ComputableInPolyTime.length_list (encOccurrence encNat)).comp hoccs
  have htot := hsegOff.comp (ComputableInPolyTime.id'.prod hE₀)
  have hN' : ComputableInPolyTime
      (fun a : α ↦
        (FOf a).distinctVars.length + segOffset (routesOf a) (occurrences (FOf a)).length + UOf a)
      encA encUnary :=
    (by fun_prop : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + t.1.2 + t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary).comp ((hV₀.prod htot).prod hU)
  have hocc_get : ComputableInPolyTime
      (fun p : α × ℕ ↦ (occurrences (FOf p.1)).getD p.2 dummyOcc)
      (encPair encA encUnary) (encOccurrence encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (hoccs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) dummyOcc
  have hmain : ComputableInPolyTime
      (fun a : α ↦
        (List.range (FOf a).length).map fun j ↦
          ((List.range (occurrences (FOf a)).length).filter fun e ↦
            decide (((occurrences (FOf a)).getD e dummyOcc).clause = j)).map fun e ↦
            ((FOf a).distinctVars.length + segOffset (routesOf a) e +
              (segCount (routesOf a) e - 1),
             ((occurrences (FOf a)).getD e dummyOcc).lit.2))
      encA encCNF := by
    have hcls : ComputableInPolyTime (Occurrence.clause : Occurrence ℕ → ℕ)
        (encOccurrence encNat) encUnary := by fun_prop
    have hlit_pol : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit.2)
        (encOccurrence encNat) encBool := by fun_prop
    have hq_fst := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
    have ha_from_r := (ComputableInPolyTime.fst encA encUnary).comp hq_fst
    have hj_from_r := (ComputableInPolyTime.snd encA encUnary).comp hq_fst
    have he_from_r := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
    have hocc_r := ComputableInPolyTime.listGetDWithInput (hoccs.comp ha_from_r) he_from_r dummyOcc
    have hseg_r := hseg.comp (ha_from_r.prod he_from_r)
    have hsegOff_r := hsegOff.comp (ha_from_r.prod he_from_r)
    have hwEnd_r : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦
          (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.2 +
            (segCount (routesOf r.1.1) r.2 - 1))
        (encPair (encPair encA encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp <|
        (by fun_prop : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + t.1.2 + (t.2 - 1))
          (encPair (encPair encUnary encUnary) encUnary) encUnary).comp
          (((hV₀.comp ha_from_r).prod hsegOff_r).prod hseg_r)
    have hperJ : ComputableInPolyTime
        (fun q : α × ℕ ↦
          ((List.range (occurrences (FOf q.1)).length).filter fun e ↦
            decide (((occurrences (FOf q.1)).getD e dummyOcc).clause = q.2)).map fun e ↦
            ((FOf q.1).distinctVars.length + segOffset (routesOf q.1) e +
              (segCount (routesOf q.1) e - 1),
             ((occurrences (FOf q.1)).getD e dummyOcc).lit.2))
        (encPair encA encUnary) (encClause encNat) := by
      have hrE := ComputableInPolyTime.range.comp
        (hE₀.comp (ComputableInPolyTime.fst encA encUnary))
      have hfilt : ComputableInPolyTime
          (fun q : α × ℕ ↦
            (List.range (occurrences (FOf q.1)).length).filter fun e ↦
              decide (((occurrences (FOf q.1)).getD e dummyOcc).clause = q.2))
          (encPair encA encUnary) (encList encUnary) :=
        ComputableInPolyTime.filterWithInput
          (test := fun (q : α × ℕ) (e : ℕ) ↦
            decide (((occurrences (FOf q.1)).getD e dummyOcc).clause = q.2)) hrE <|
          (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 = p.2))
            (encPair encUnary encUnary) encBool).comp ((hcls.comp hocc_r).prod hj_from_r)
      exact ComputableInPolyTime.mapWithInput
        (encB := encPair encNat encBool)
        (f := fun (q : α × ℕ) (e : ℕ) ↦
          ((FOf q.1).distinctVars.length + segOffset (routesOf q.1) e +
            (segCount (routesOf q.1) e - 1),
           ((occurrences (FOf q.1)).getD e dummyOcc).lit.2)) hfilt
        (hwEnd_r.prod (hlit_pol.comp hocc_r))
    have hrF := ComputableInPolyTime.range.comp (CNF.computableInPolyTime_length hF)
    exact ComputableInPolyTime.mapWithInput
      (encB := encClause encNat)
      (f := fun (a : α) (j : ℕ) ↦
        ((List.range (occurrences (FOf a)).length).filter fun e ↦
          decide (((occurrences (FOf a)).getD e dummyOcc).clause = j)).map fun e ↦
          ((FOf a).distinctVars.length + segOffset (routesOf a) e +
            (segCount (routesOf a) e - 1),
           ((occurrences (FOf a)).getD e dummyOcc).lit.2)) hrF hperJ
  have hlinks : ComputableInPolyTime
      (fun a : α ↦
        (List.range (occurrences (FOf a)).length).flatMap fun e ↦
          (List.range (segCount (routesOf a) e)).map fun i ↦
            (if decide (i = 0) then
              (FOf a).distinctVars.idxOf ((occurrences (FOf a)).getD e dummyOcc).lit.1
             else (FOf a).distinctVars.length + segOffset (routesOf a) e + (i - 1),
             (FOf a).distinctVars.length + segOffset (routesOf a) e + i))
      encA (encList (encPair encNat encNat)) := by
    have hlit_var : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit.1)
        (encOccurrence encNat) encNat := by fun_prop
    have hperEI : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦
          (if decide (r.2 = 0) then
            (FOf r.1.1).distinctVars.idxOf ((occurrences (FOf r.1.1)).getD r.1.2 dummyOcc).lit.1
           else (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.1.2 + (r.2 - 1),
           (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.1.2 + r.2))
        (encPair (encPair encA encUnary) encUnary) (encPair encNat encNat) := by
      have hphiE := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
      have hphi := (ComputableInPolyTime.fst encA encUnary).comp hphiE
      have hi := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
      have hidx := ComputableInPolyTime.idxOfWithInput (hdvars.comp hphi)
        (hlit_var.comp (hocc_get.comp hphiE))
      have hv0_so := ComputableInPolyTime.unary_add' (hV₀.comp hphi) (hsegOff.comp hphiE)
      have hcond0 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ decide (r.2 = 0))
          (encPair (encPair encA encUnary) encUnary) encBool :=
        (ComputableInPolyTime.unary_beq hi (ComputableInPolyTime.const 0)).of_enc_eq
          fun _ ↦ by simp [beq_eq_decide]
      have hu1 := hcond0.ite hidx
        (ComputableInPolyTime.unary_add' hv0_so
          (ComputableInPolyTime.unary_sub' hi (ComputableInPolyTime.const 1)))
      have hu2 := ComputableInPolyTime.unary_add' hv0_so hi
      exact (ComputableInPolyTime.unary_to_binary.comp hu1).prod
        (ComputableInPolyTime.unary_to_binary.comp hu2)
    have hperE := ComputableInPolyTime.mapWithInput
      (encB := encPair encNat encNat)
      (f := fun (q : α × ℕ) (i : ℕ) ↦
        (if decide (i = 0) then
          (FOf q.1).distinctVars.idxOf ((occurrences (FOf q.1)).getD q.2 dummyOcc).lit.1
         else (FOf q.1).distinctVars.length + segOffset (routesOf q.1) q.2 + (i - 1),
         (FOf q.1).distinctVars.length + segOffset (routesOf q.1) q.2 + i))
      (ComputableInPolyTime.range.comp hseg) hperEI
    exact ComputableInPolyTime.flatMapWithInput
      (encB := encPair encNat encNat)
      (f := fun (a : α) (e : ℕ) ↦
        (List.range (segCount (routesOf a) e)).map fun i ↦
          (if decide (i = 0) then
            (FOf a).distinctVars.idxOf ((occurrences (FOf a)).getD e dummyOcc).lit.1
           else (FOf a).distinctVars.length + segOffset (routesOf a) e + (i - 1),
           (FOf a).distinctVars.length + segOffset (routesOf a) e + i))
      (ComputableInPolyTime.range.comp hE₀) hperE
  have hisEmpCl : ComputableInPolyTime (fun c : Clause ℕ ↦ List.isEmpty c)
      (encClause encNat) encBool := by
    have hlenB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_list (encPair encNat encBool))
    exact (ComputableInPolyTime.binary_lt' hlenB (ComputableInPolyTime.const 1)).of_enc_eq
      fun c ↦ by cases c <;> rfl
  have hanyEmp : ComputableInPolyTime
      (fun a : α ↦ ((List.range (FOf a).length).map fun j ↦
        ((List.range (occurrences (FOf a)).length).filter fun e ↦
          decide (((occurrences (FOf a)).getD e dummyOcc).clause = j)).map fun e ↦
          ((FOf a).distinctVars.length + segOffset (routesOf a) e +
            (segCount (routesOf a) e - 1),
           ((occurrences (FOf a)).getD e dummyOcc).lit.2)).any List.isEmpty)
      encA encBool := by
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (_ : α) (c : Clause ℕ) ↦ List.isEmpty c) hmain
      ((hisEmpCl.comp (ComputableInPolyTime.snd encA (encClause encNat))).of_enc_eq fun _ ↦ rfl)
    have hlenB := ComputableInPolyTime.unary_to_binary.comp (CNF.computableInPolyTime_length hfilt)
    refine (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hlenB).of_enc_eq
      fun a ↦ ?_
    congr 1
    set mc : CNF ℕ := (List.range (FOf a).length).map fun j ↦
      ((List.range (occurrences (FOf a)).length).filter fun e ↦
        decide (((occurrences (FOf a)).getD e dummyOcc).clause = j)).map fun e ↦
        ((FOf a).distinctVars.length + segOffset (routesOf a) e +
          (segCount (routesOf a) e - 1),
         ((occurrences (FOf a)).getD e dummyOcc).lit.2)
    change mc.any List.isEmpty = decide (0 < (mc.filter List.isEmpty).length)
    by_cases h : mc.any List.isEmpty = true
    · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
      have hpos : 0 < (mc.filter List.isEmpty).length :=
        List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, he⟩))
      rw [h, decide_eq_true hpos]
    · have hemp : mc.filter List.isEmpty = [] :=
        List.filter_eq_nil_iff.mpr fun c hc hc_emp ↦ h (List.any_eq_true.mpr ⟨c, hc, hc_emp⟩)
      rw [Bool.eq_false_iff.mpr h, hemp]; rfl
  exact (hanyEmp.ite (ComputableInPolyTime.const (encOut := encEqCNF) unsatEqCNF)
    (computableInPolyTime_eqCNF_mk hN' hmain hlinks)).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_eqFromPlanar :
    ComputableInPolyTime eqFromPlanar encUnaryDeclaredCNF encEqCNF := by
  have hψ₀ := computableInPolyTime_normCNF
  have hU : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.numVars - (normCNF φ.numVars φ.formula).numVars)
      encUnaryDeclaredCNF encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - p.2)
      (encPair encUnary encUnary) encUnary).comp
      (computableInPolyTime_declaredNumVars.prod (SAT.computableInPolyTime_numVars.comp hψ₀))
  have hout := computableInPolyTime_toDrawnPlanarThreeSAT.comp
    (computableInPolyTime_toSharpThreeSAT.comp hψ₀)
  have hF := encDrawnPlanarThreeSATThree_formula_polyTime hout
  have hroutes : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        (toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula))).drawing.2)
      encUnaryDeclaredCNF (encList Cslib.Orthogonal.encRoute) :=
    (ComputableInPolyTime.snd Cslib.Orthogonal.encRoute
      (encList Cslib.Orthogonal.encRoute)).comp
      ((encDrawnPlanarThreeSATThree_drawing_polyTime hout).of_enc_eq fun _ ↦ rfl)
  exact computableInPolyTime_declaredWellFormed.ite
    (computableInPolyTime_eqFromRouteSubdivide_comp hU hF hroutes)
    (ComputableInPolyTime.const (encOut := encEqCNF) unsatEqCNF)

private lemma eqFromRouteSubdivide_wellFormed (U : ℕ) (F : CNF ℕ)
    (routes : List Cslib.Orthogonal.Route) :
    (eqFromRouteSubdivide U F routes).WellFormed := by
  dsimp only [eqFromRouteSubdivide]
  split_ifs with hemp
  · exact unsatEqCNF_wellFormed
  · refine ⟨fun v hv ↦ ?_, fun p hp ↦ ?_⟩
    · exact routeSubdivideCNF_wellFormed U F routes v (by
        obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
        exact CNF.mem_vars.mpr ⟨c, List.mem_append_left _ hc, b, hb⟩)
    · obtain ⟨e, he_r, hp'⟩ := List.mem_flatMap.mp hp
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hp'
      have he : e < (occurrences F).length := List.mem_range.mp he_r
      have hi : i < segCount routes e := List.mem_range.mp hi_r
      have hw_lt : F.distinctVars.length + segOffset routes e + i <
          F.distinctVars.length + segOffset routes (occurrences F).length + U := by
        have := segOffset_add_lt routes he hi; omega
      by_cases hi0 : i = 0
      · subst hi0
        simp only [decide_true, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ he]
        have hmem_v : ((occurrences F)[e]).lit.1 ∈ F.distinctVars :=
          CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (List.getElem_mem he))
        have hidx_lt : F.distinctVars.idxOf ((occurrences F)[e]).lit.1 < F.distinctVars.length :=
          List.idxOf_lt_length_of_mem hmem_v
        exact ⟨by omega, hw_lt, by omega⟩
      · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, hw_lt, by omega⟩

theorem eqFromPlanar_wellFormed (φ : DeclaredCNF) : (eqFromPlanar φ).WellFormed := by
  dsimp only [eqFromPlanar]
  split_ifs
  · exact eqFromRouteSubdivide_wellFormed _ _ _
  · exact unsatEqCNF_wellFormed

theorem eqFromPlanar_clauses_len (φ : DeclaredCNF) :
    ∀ c ∈ (eqFromPlanar φ).clauses, 1 ≤ c.length ∧ c.length ≤ 3 := by
  dsimp only [eqFromPlanar]
  split_ifs with hwf
  · dsimp only [eqFromRouteSubdivide]
    split_ifs with hemp
    · exact unsatEqCNF_clauses_len
    · intro c hc
      have hne_emp : c.isEmpty = false := by
        rw [Bool.eq_false_iff]; intro hce
        exact hemp (List.any_eq_true.mpr ⟨c, hc, hce⟩)
      have hge1 : 1 ≤ c.length := by
        rcases c with _ | ⟨_, _⟩
        · simp at hne_emp
        · simp
      have hksat := routeSubdivideCNF_isKSAT (le_rfl : 3 ≤ 3)
        (φ.numVars - (normCNF φ.numVars φ.formula).numVars)
        (toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula))).formula
        (width_toPlanarThreeSATThree _)
        (toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula))).drawing.2
      exact ⟨hge1, hksat.2 c (List.mem_append_left _ hc)⟩
  · exact unsatEqCNF_clauses_len

theorem eqFromPlanar_clauses_vars_nodup (φ : DeclaredCNF) :
    (eqFromPlanar φ).clauses.vars.Nodup := by
  dsimp only [eqFromPlanar]
  split_ifs with hwf
  · dsimp only [eqFromRouteSubdivide]
    split_ifs with hemp
    · exact unsatEqCNF_clauses_vars_nodup
    · set F := (toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula))).formula
      set routes :=
        (toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula))).drawing.2
      let occs := occurrences F
      let E₀ := occs.length
      let wEnd (e : ℕ) : ℕ := F.distinctVars.length + segOffset routes e + (segCount routes e - 1)
      let eList : List ℕ :=
        (List.range F.length).flatMap fun j ↦
          (List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)
      have hvars_eq : CNF.vars ((List.range F.length).map fun j ↦
          ((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).map
            fun e ↦ (wEnd e, (occs.getD e dummyOcc).lit.2)) = eList.map wEnd := by
        unfold CNF.vars
        rw [← List.flatMap_def, List.map_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun j _ ↦ ?_
        rw [List.map_map]; rfl
      rw [hvars_eq]
      have he_nodup : eList.Nodup := by
        have hgen : ∀ m ≤ F.length,
            ((List.range m).flatMap fun j ↦
              (List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).Nodup := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            intro hm
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
            refine ⟨ih (Nat.le_of_succ_le hm), List.nodup_range.filter _, ?_⟩
            rintro e₁ h1 e₂ h2 rfl
            obtain ⟨j₁, hj₁_r, hj₁_f⟩ := List.mem_flatMap.mp h1
            have hj₁ : j₁ < m := List.mem_range.mp hj₁_r
            have hc1 : (occs.getD e₁ dummyOcc).clause = j₁ :=
              of_decide_eq_true (List.mem_filter.mp hj₁_f).2
            have hc2 : (occs.getD e₁ dummyOcc).clause = m :=
              of_decide_eq_true (List.mem_filter.mp h2).2
            omega
        exact hgen F.length le_rfl
      have he_lt : ∀ e ∈ eList, e < E₀ := by
        intro e he
        obtain ⟨_, _, hf⟩ := List.mem_flatMap.mp he
        exact List.mem_range.mp (List.mem_filter.mp hf).1
      rw [List.nodup_map_iff_inj_on he_nodup]
      intro e₁ h1 e₂ h2 hw_eq
      have hpos1 := segCount_pos routes e₁
      have hpos2 := segCount_pos routes e₂
      have hinj := segOffset_inj routes (e₁ := e₁) (e₂ := e₂)
        (i₁ := segCount routes e₁ - 1) (i₂ := segCount routes e₂ - 1)
        (by omega) (by omega) (by dsimp only [wEnd] at hw_eq; omega)
      exact hinj.1
  · exact unsatEqCNF_clauses_vars_nodup

private lemma nodup_count_le_one {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (x : α) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
    rw [List.count_cons]
    by_cases hax : a = x
    · subst hax; simp [List.count_eq_zero.mpr ha]
    · have := ih htl; simp [beq_eq_false_iff_ne.mpr hax]; omega

private lemma list_count_flatMap {α β : Type*} [BEq β] (l : List α)
    (f : α → List β) (b : β) :
    (l.flatMap f).count b = (l.map fun a ↦ (f a).count b).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.count_append, ih]

private lemma list_flatMap_singleton {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x ↦ [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

private lemma map_lit_fst_occurrences (F : CNF ℕ) :
    (occurrences F).map (fun o ↦ o.lit.1) = F.vars := by
  unfold occurrences CNF.vars
  rw [List.map_flatMap]
  have hzip : F.zipIdx = (List.range F.length).map fun j ↦ (F.getD j [], j) :=
    List.ext_getElem (by simp) fun j hj1 _ ↦ by
      simp only [List.length_zipIdx] at hj1
      rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj1,
        zero_add]
  have hF_eq : F = (List.range F.length).map fun j ↦ F.getD j [] :=
    List.ext_getElem (by simp) fun j hj1 _ ↦ by
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj1]
  conv_rhs => rw [hF_eq, ← List.flatMap_def, List.map_flatMap]
  rw [hzip, List.flatMap_map]
  refine List.flatMap_congr fun j _ ↦ ?_
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp

private lemma count_idxOf_occurrences (F : CNF ℕ) (v : ℕ) (hv : v < F.distinctVars.length) :
    ((occurrences F).map fun o ↦ F.distinctVars.idxOf o.lit.1).count v =
      ((occurrences F).map fun o ↦ o.lit.1).count (F.distinctVars[v]'hv) := by
  rw [List.count_eq_length_filter, List.count_eq_length_filter, List.filter_map,
    List.filter_map, List.length_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun o ho ↦ ?_)
  have ho_dv : o.lit.1 ∈ F.distinctVars :=
    CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho)
  have hidx_lt : F.distinctVars.idxOf o.lit.1 < F.distinctVars.length :=
    List.idxOf_lt_length_of_mem ho_dv
  simp only [Function.comp_apply]
  exact decide_eq_decide.mpr ⟨fun h ↦ by subst h; exact (List.getElem_idxOf hidx_lt).symm,
    fun h ↦ (CNF.nodup_distinctVars F).getElem_inj_iff.mp
      ((List.getElem_idxOf hidx_lt).trans h)⟩

theorem eqFromPlanar_isThreeDeg (φ : DeclaredCNF) : (eqFromPlanar φ).IsThreeDeg := by
  dsimp only [eqFromPlanar]
  split_ifs with hwf
  · set ψ₀ := normCNF φ.numVars φ.formula
    set U := φ.numVars - ψ₀.numVars
    set ψ₃ := toSharpThreeSAT ψ₀
    set out := toDrawnPlanarThreeSAT ψ₃
    have hF_deg : ∀ x : ℕ, out.formula.vars.count x ≤ 3 :=
      count_vars_toPlanarThreeSATThree (toThreeSATThree ψ₃)
    have hnd_main : (eqFromRouteSubdivide U out.formula out.drawing.2).clauses.vars.Nodup := by
      have hnd := eqFromPlanar_clauses_vars_nodup φ
      simpa [eqFromPlanar, hwf, ψ₀, U, ψ₃, out] using hnd
    dsimp only [eqFromRouteSubdivide] at hnd_main ⊢
    split_ifs with hemp
    · exact unsatEqCNF_isThreeDeg
    · rw [ite_eq_right hemp] at hnd_main
      let F := out.formula
      let routes := out.drawing.2
      let dvars := F.distinctVars
      let V₀ := dvars.length
      let occs := occurrences F
      let E₀ := occs.length
      let totalSegs := segOffset routes E₀
      let wIdx (e i : ℕ) : ℕ := V₀ + segOffset routes e + i
      let wEnd (e : ℕ) : ℕ := wIdx e (segCount routes e - 1)
      let mainClauses : CNF ℕ :=
        (List.range F.length).map fun j ↦
          ((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).map
            fun e ↦ (wEnd e, (occs.getD e dummyOcc).lit.2)
      let links : List (ℕ × ℕ) :=
        (List.range E₀).flatMap fun e ↦
          (List.range (segCount routes e)).map fun i ↦
            (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1 else wIdx e (i - 1),
             wIdx e i)
      intro v
      change mainClauses.vars.count v + (links.map Prod.fst).count v +
        (links.map Prod.snd).count v ≤ 3
      by_cases hv0 : v < V₀
      · have hmc0 : mainClauses.vars.count v = 0 := by
          refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
          obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv_mem
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
          obtain ⟨e, _, heq⟩ := List.mem_map.mp hb
          rcases Prod.mk.inj heq with ⟨hw_eq, _⟩
          dsimp only [wEnd, wIdx] at hw_eq
          omega
        have hsnd0 : (links.map Prod.snd).count v = 0 := by
          refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv_mem
          obtain ⟨e, _, hp'⟩ := List.mem_flatMap.mp hp
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
          dsimp only [wIdx] at hv0 ⊢
          omega
        have hfst_le : (links.map Prod.fst).count v ≤ 3 := by
          dsimp only [links]
          rw [List.map_flatMap, list_count_flatMap]
          have hper_e : ((List.range E₀).map fun e ↦
              (((List.range (segCount routes e)).map fun i ↦
                (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                 else wIdx e (i - 1), wIdx e i)).map Prod.fst).count v) =
              (List.range E₀).map fun e ↦
                [dvars.idxOf (occs.getD e dummyOcc).lit.1].count v := by
            refine List.ext_getElem (by simp) fun e he1 _ ↦ ?_
            simp only [List.getElem_map, List.getElem_range]
            have hpos := segCount_pos routes e
            have hr_eq : List.range (segCount routes e) =
                0 :: (List.range (segCount routes e - 1)).map Nat.succ := by
              conv_lhs => rw [show segCount routes e = (segCount routes e - 1) + 1 by omega]
              exact List.range_succ_eq_map
            rw [List.map_map, hr_eq, List.map_cons, List.count_cons]
            have htail0 : (((List.range (segCount routes e - 1)).map Nat.succ).map
                (Prod.fst ∘ fun i ↦
                  (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                   else wIdx e (i - 1), wIdx e i))).count v = 0 := by
              refine List.count_eq_zero.mpr fun hmem ↦ ?_
              obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp (by rwa [List.map_map] at hmem)
              simp only [Function.comp_apply, Nat.succ_ne_zero, decide_false, Bool.false_eq_true,
                ↓reduceIte, wIdx] at hk_eq
              omega
            rw [htail0, zero_add]
            simp only [Function.comp_apply, decide_true, ↓reduceIte, List.count_singleton]
          rw [hper_e]
          have hsum_eq : ((List.range E₀).map fun e ↦
              [dvars.idxOf (occs.getD e dummyOcc).lit.1].count v).sum =
              (occs.map fun o ↦ dvars.idxOf o.lit.1).count v := by
            rw [← list_count_flatMap (List.range E₀)
              (fun e ↦ [dvars.idxOf (occs.getD e dummyOcc).lit.1]) v, list_flatMap_singleton]
            congr 1
            refine List.ext_getElem (by simp [E₀]) fun e he1 _ ↦ ?_
            have he_lt : e < occs.length := by simpa [E₀] using he1
            rw [List.getElem_map, List.getElem_range, List.getElem_map,
              List.getD_eq_getElem _ _ he_lt]
          rw [hsum_eq, count_idxOf_occurrences F v hv0, map_lit_fst_occurrences]
          exact hF_deg _
        omega
      · by_cases hvs : v < V₀ + totalSegs
        · have hs : v - V₀ < totalSegs := by omega
          obtain ⟨e₀, he₀, i₀, hi₀, hs_eq⟩ := exists_segOffset_decomp routes E₀ (v - V₀) hs
          have hv_eq : v = wIdx e₀ i₀ := by dsimp only [wIdx]; omega
          have hsnd_nd : (links.map Prod.snd).Nodup := by
            have hsnd_eq : links.map Prod.snd =
                (List.range E₀).flatMap fun e ↦
                  (List.range (segCount routes e)).map fun i ↦ wIdx e i := by
              dsimp only [links]
              rw [List.map_flatMap]
              refine List.flatMap_congr fun e _ ↦ ?_
              rw [List.map_map]; rfl
            rw [hsnd_eq]
            have hgen : ∀ m ≤ E₀,
                ((List.range m).flatMap fun e ↦
                  (List.range (segCount routes e)).map fun i ↦ wIdx e i).Nodup := by
              intro m; induction m with
              | zero => simp
              | succ m ih =>
                intro hm
                rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
                refine ⟨ih (Nat.le_of_succ_le hm), ?_, ?_⟩
                · exact List.nodup_range.map fun i₁ i₂ h ↦ by dsimp only [wIdx] at h; omega
                · rintro x hx y hy rfl
                  obtain ⟨e₁, he₁_r, hx'⟩ := List.mem_flatMap.mp hx
                  obtain ⟨i₁, hi₁_r, rfl⟩ := List.mem_map.mp hx'
                  obtain ⟨i₂, hi₂_r, hw_eq⟩ := List.mem_map.mp hy
                  have hinj := segOffset_inj routes (List.mem_range.mp hi₁_r)
                    (List.mem_range.mp hi₂_r) (by dsimp only [wIdx] at hw_eq; omega)
                  have := List.mem_range.mp he₁_r
                  omega
            exact hgen E₀ le_rfl
          have hsnd_le : (links.map Prod.snd).count v ≤ 1 := nodup_count_le_one hsnd_nd v
          have hmc_le : mainClauses.vars.count v ≤ 1 := nodup_count_le_one hnd_main v
          by_cases hlast : i₀ + 1 < segCount routes e₀
          · have hmc0 : mainClauses.vars.count v = 0 := by
              refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
              obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv_mem
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
              obtain ⟨e, he_f, heq⟩ := List.mem_map.mp hb
              have he_lt : e < E₀ := List.mem_range.mp (List.mem_filter.mp he_f).1
              rcases Prod.mk.inj heq with ⟨hw_eq, _⟩
              rw [hv_eq] at hw_eq
              have hpos_e := segCount_pos routes e
              have hinj := segOffset_inj routes (e₁ := e) (e₂ := e₀)
                (i₁ := segCount routes e - 1) (i₂ := i₀)
                (by omega) hi₀ (by dsimp only [wEnd, wIdx] at hw_eq; omega)
              rcases hinj with ⟨rfl, hi_eq⟩
              omega
            have hfst_le1 : (links.map Prod.fst).count v ≤ 1 := by
              dsimp only [links]
              rw [List.map_flatMap, list_count_flatMap]
              have hper : ∀ e < E₀,
                  (((List.range (segCount routes e)).map fun i ↦
                    (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                     else wIdx e (i - 1), wIdx e i)).map Prod.fst).count v =
                  if e = e₀ then 1 else 0 := by
                intro e he_lt
                rw [List.map_map]
                by_cases hee : e = e₀
                · subst hee
                  rw [ite_eq_left rfl]
                  have hnd_e : ((List.range (segCount routes e)).map
                      (Prod.fst ∘ fun i ↦
                        (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                         else wIdx e (i - 1), wIdx e i))).Nodup := by
                    rw [List.nodup_map_iff_inj_on List.nodup_range]
                    intro i₁ hi₁ i₂ hi₂ heq
                    simp only [Function.comp_apply] at heq
                    have hidx_lt : dvars.idxOf (occs.getD e dummyOcc).lit.1 < V₀ := by
                      rw [List.getD_eq_getElem _ _ he_lt]
                      exact List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
                        (variable_mem_of_mem_occurrences (List.getElem_mem he_lt)))
                    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
                    · omega
                    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                        wIdx] at heq
                      omega
                    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                        wIdx] at heq
                      omega
                    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
                        wIdx] at heq
                      omega
                  have hmem_v : v ∈ (List.range (segCount routes e)).map
                      (Prod.fst ∘ fun i ↦
                        (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                         else wIdx e (i - 1), wIdx e i)) :=
                    List.mem_map.mpr ⟨i₀ + 1, List.mem_range.mpr hlast, by simp [hv_eq]⟩
                  exact le_antisymm (nodup_count_le_one hnd_e v)
                    (List.count_pos_iff.mpr hmem_v)
                · rw [ite_eq_right hee]
                  refine List.count_eq_zero.mpr fun hmem ↦ ?_
                  obtain ⟨i, hi_r, hi_eq⟩ := List.mem_map.mp hmem
                  have hi_lt : i < segCount routes e := List.mem_range.mp hi_r
                  simp only [Function.comp_apply] at hi_eq
                  by_cases hi0 : i = 0
                  · simp only [hi0, decide_true, ↓reduceIte] at hi_eq
                    rw [List.getD_eq_getElem _ _ he_lt] at hi_eq
                    have hlt_v0 := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
                      (variable_mem_of_mem_occurrences (List.getElem_mem he_lt)))
                    dsimp only [V₀, dvars] at hv0 hi_eq hlt_v0
                    omega
                  · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hi_eq
                    rw [hv_eq] at hi_eq
                    have hinj := segOffset_inj routes (e₁ := e) (e₂ := e₀) (i₁ := i - 1) (i₂ := i₀)
                      (by omega) hi₀ (by dsimp only [wIdx] at hi_eq; omega)
                    exact hee hinj.1
              have hsum_le : ((List.range E₀).map fun e ↦
                  (((List.range (segCount routes e)).map fun i ↦
                    (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                     else wIdx e (i - 1), wIdx e i)).map Prod.fst).count v).sum = 1 := by
                have hmap_eq : ((List.range E₀).map fun e ↦
                    (((List.range (segCount routes e)).map fun i ↦
                      (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
                       else wIdx e (i - 1), wIdx e i)).map Prod.fst).count v) =
                    (List.range E₀).map fun e ↦ if e = e₀ then 1 else 0 :=
                  List.ext_getElem (by simp) fun e he1 _ ↦ by
                    simp only [List.getElem_map, List.getElem_range]
                    exact hper e (by simpa using he1)
                rw [hmap_eq]
                have hsum_ite : ∀ m : ℕ, e₀ < m →
                    ((List.range m).map fun e ↦ if e = e₀ then 1 else 0).sum = 1 := by
                  intro m; induction m with
                  | zero => omega
                  | succ m ih =>
                    intro hm
                    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                      List.sum_singleton]
                    by_cases hme : m = e₀
                    · subst hme
                      have h0 : ((List.range m).map fun e ↦ if e = m then 1 else 0).sum = 0 := by
                        rw [List.sum_eq_zero_iff]
                        intro x hx
                        obtain ⟨e, he_r, rfl⟩ := List.mem_map.mp hx
                        exact ite_eq_right (Nat.ne_of_lt (List.mem_range.mp he_r))
                      simp [h0]
                    · rw [ite_eq_right hme, add_zero]
                      exact ih (by omega)
                exact hsum_ite E₀ he₀
              omega
            omega
          · have hfst0 : (links.map Prod.fst).count v = 0 := by
              refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv_mem
              obtain ⟨e, he_r, hp'⟩ := List.mem_flatMap.mp hp
              obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hp'
              have he_lt : e < E₀ := List.mem_range.mp he_r
              have hi_lt : i < segCount routes e := List.mem_range.mp hi_r
              dsimp only at hv_eq ⊢
              by_cases hi0 : i = 0
              · simp only [hi0, decide_true, ↓reduceIte] at hv_eq
                rw [List.getD_eq_getElem _ _ he_lt] at hv_eq
                have hlt_v0 := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
                  (variable_mem_of_mem_occurrences (List.getElem_mem he_lt)))
                dsimp only [wIdx, V₀, dvars] at hv_eq hlt_v0
                omega
              · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hv_eq
                have hinj := segOffset_inj routes (e₁ := e) (e₂ := e₀) (i₁ := i - 1) (i₂ := i₀)
                  (by omega) hi₀ (by dsimp only [wIdx] at hv_eq; omega)
                rcases hinj with ⟨rfl, hi_eq⟩
                omega
            omega
        · have hmc0 : mainClauses.vars.count v = 0 := by
            refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
            obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv_mem
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
            obtain ⟨e, he_f, heq⟩ := List.mem_map.mp hb
            have he_lt : e < E₀ := List.mem_range.mp (List.mem_filter.mp he_f).1
            rcases Prod.mk.inj heq with ⟨hw_eq, _⟩
            have hpos_e := segCount_pos routes e
            have hlt := segOffset_add_lt routes he_lt (i := segCount routes e - 1) (by omega)
            dsimp only [wEnd, wIdx, totalSegs] at hw_eq hvs
            omega
          have hfst0 : (links.map Prod.fst).count v = 0 := by
            refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv_mem
            obtain ⟨e, he_r, hp'⟩ := List.mem_flatMap.mp hp
            obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hp'
            have he_lt : e < E₀ := List.mem_range.mp he_r
            have hi_lt : i < segCount routes e := List.mem_range.mp hi_r
            by_cases hi0 : i = 0
            · simp only [hi0, decide_true, ↓reduceIte] at hvs
              rw [List.getD_eq_getElem _ _ he_lt] at hvs
              have hlt_v0 := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
                (variable_mem_of_mem_occurrences (List.getElem_mem he_lt)))
              dsimp only [V₀, dvars] at hvs hlt_v0
              omega
            · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hvs
              have hlt := segOffset_add_lt routes he_lt (i := i - 1) (by omega)
              dsimp only [wIdx, totalSegs] at hvs
              omega
          have hsnd0 : (links.map Prod.snd).count v = 0 := by
            refine List.count_eq_zero.mpr fun hv_mem ↦ ?_
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv_mem
            obtain ⟨e, he_r, hp'⟩ := List.mem_flatMap.mp hp
            obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hp'
            have he_lt : e < E₀ := List.mem_range.mp he_r
            have hi_lt : i < segCount routes e := List.mem_range.mp hi_r
            have hlt := segOffset_add_lt routes he_lt hi_lt
            dsimp only [wIdx, totalSegs] at hvs
            omega
          omega
  · exact unsatEqCNF_isThreeDeg

theorem eqFromPlanar_isStraightLinePlanar (φ : DeclaredCNF) :
    (eqFromPlanar φ).IsStraightLinePlanar := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    dsimp only [eqFromPlanar]
    rw [ite_eq_left hwft]
    set ψ₀ := normCNF φ.numVars φ.formula
    set U := φ.numVars - ψ₀.numVars
    set ψ₃ := toSharpThreeSAT ψ₀
    set out := toDrawnPlanarThreeSAT ψ₃
    have hsl_sub : IsStraightLinePlanarCNF (routeSubdivideCNF U out.formula out.drawing.2) :=
      routeSubdivideCNF_isStraightLinePlanar U out.formula out.drawing
        (isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT _)
        (toDrawnPlanarThreeSAT_fits _)
    dsimp only [eqFromRouteSubdivide]
    split_ifs with hemp
    · exact unsatEqCNF_isStraightLinePlanar
    · refine ⟨by
        have hwf_e := eqFromRouteSubdivide_wellFormed U out.formula out.drawing.2
        dsimp only [eqFromRouteSubdivide] at hwf_e
        rw [ite_eq_right hemp] at hwf_e
        exact hwf_e, ?_⟩
      set φ_sub := routeSubdivideCNF U out.formula out.drawing.2
      let mc := (List.range out.formula.length).map fun j ↦
        ((List.range (occurrences out.formula).length).filter fun e ↦
          decide (((occurrences out.formula).getD e dummyOcc).clause = j)).map
          fun e ↦ (out.formula.distinctVars.length + segOffset out.drawing.2 e +
            (segCount out.drawing.2 e - 1),
            ((occurrences out.formula).getD e dummyOcc).lit.2)
      let lk := (List.range (occurrences out.formula).length).flatMap fun e ↦
        (List.range (segCount out.drawing.2 e)).map fun i ↦
          (if decide (i = 0) then
            out.formula.distinctVars.idxOf ((occurrences out.formula).getD e dummyOcc).lit.1
           else out.formula.distinctVars.length + segOffset out.drawing.2 e + (i - 1),
           out.formula.distinctVars.length + segOffset out.drawing.2 e + i)
      let lc : CNF ℕ :=
        lk.flatMap fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]
      have hform : φ_sub.formula = mc ++ lc := rfl
      have hlc_len : lc.length = 2 * lk.length := flatMap_two_len lk
      have hlen_sub : φ_sub.formula.length = mc.length + 2 * lk.length := by
        rw [hform, List.length_append, hlc_len]
      let emb : Fin φ_sub.numVars ⊕ (Fin mc.length ⊕ Fin lk.length) →
          Fin φ_sub.numVars ⊕ Fin φ_sub.formula.length
        | Sum.inl w => Sum.inl w
        | Sum.inr (Sum.inl j) => Sum.inr ⟨j.1, by rw [hlen_sub]; omega⟩
        | Sum.inr (Sum.inr l) => Sum.inr ⟨mc.length + 2 * l.1, by rw [hlen_sub]; omega⟩
      have hemb_inj : Function.Injective emb := by
        rintro (w₁ | (j₁ | l₁)) (w₂ | (j₂ | l₂)) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · cases h
        · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (Fin.mk.inj (Sum.inr.inj h)))
        · have h1 := Fin.mk.inj (Sum.inr.inj h); have := j₁.2; omega
        · cases h
        · have h1 := Fin.mk.inj (Sum.inr.inj h); have := j₂.2; omega
        · have h1 := Fin.mk.inj (Sum.inr.inj h)
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
      refine (isStraightLinePlanar_comap_injective hsl_sub.2 hemb_inj).mono ?_
      have hcheck : ∀ (w : Fin φ_sub.numVars) (r : Fin mc.length ⊕ Fin lk.length),
          (EqCNF.mk φ_sub.numVars mc lk).bipartiteGraph.Adj (Sum.inl w) (Sum.inr r) →
            (incidenceSimpleGraph φ_sub).Adj (emb (Sum.inl w)) (emb (Sum.inr r)) := by
        intro w r hadj
        rcases r with j | l
        · change w.1 ∈ clauseVars (φ_sub.formula[j.1]'(by rw [hlen_sub]; omega))
          have hcl : φ_sub.formula[j.1]'(by rw [hlen_sub]; omega) = mc[j.1] := by
            have h1 : φ_sub.formula[j.1]? = some mc[j.1] := by
              rw [hform, List.getElem?_append_left j.2, List.getElem?_eq_getElem j.2]
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
          rw [hcl]; exact hadj
        · change w.1 ∈ clauseVars (φ_sub.formula[mc.length + 2 * l.1]'(by rw [hlen_sub]; omega))
          have hcl : φ_sub.formula[mc.length + 2 * l.1]'(by rw [hlen_sub]; omega) =
              [(lk[l.1].1, false), (lk[l.1].2, true)] := by
            have h1 : φ_sub.formula[mc.length + 2 * l.1]? =
                some [(lk[l.1].1, false), (lk[l.1].2, true)] := by
              rw [hform, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem?_eq_getElem (by rw [hlc_len]; omega)]
              exact congrArg some (flatMap_two_getElem_even lk l.1 l.2)
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
          rw [hcl]
          change w.1 = lk[l.1].1 ∨ w.1 = lk[l.1].2 at hadj
          simpa using hadj
      rintro (w₁ | r₁) (w₂ | r₂) hadj
      · exact False.elim hadj
      · exact hcheck w₁ r₂ hadj
      · exact (hcheck w₂ r₁ hadj.symm).symm
      · rcases r₁ with j₁ | l₁ <;> rcases r₂ with j₂ | l₂ <;> exact False.elim hadj
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp only [eqFromPlanar, hwff, Bool.false_eq_true, ↓reduceIte]
    exact unsatEqCNF_isStraightLinePlanar

private lemma eval_eqPair_iff (σ : ℕ → Bool) (p : ℕ × ℕ) :
    CNF.eval σ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]] = true ↔
      (σ p.1 == σ p.2) = true := by
  simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval]
  cases σ p.1 <;> cases σ p.2 <;> decide

private lemma eqFromRouteSubdivide_modelCount_eq (U : ℕ) (F : CNF ℕ)
    (routes : List Cslib.Orthogonal.Route) :
    (eqFromRouteSubdivide U F routes).modelCount =
      (routeSubdivideCNF U F routes).modelCount := by
  have hwf_eq := eqFromRouteSubdivide_wellFormed U F routes
  rw [modelCount_eq_card_satisfying]
  dsimp only [eqFromRouteSubdivide] at hwf_eq ⊢
  split_ifs with hemp
  · rw [unsatEqCNF_modelCount, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hτ
    obtain ⟨c, hc, hc_emp⟩ := List.any_eq_true.mp hemp
    have hnil : c = [] := List.isEmpty_iff.mp hc_emp
    have hc_sub : ([] : Clause ℕ) ∈ (routeSubdivideCNF U F routes).formula :=
      hnil ▸ List.mem_append_left _ hc
    have hev := (CNF.eval_eq_true_iff _ _).mp hτ [] hc_sub
    simp at hev
  · rw [ite_eq_right hemp] at hwf_eq
    dsimp only [EqCNF.modelCount]
    let mc : CNF ℕ := (List.range F.length).map fun j ↦
      ((List.range (occurrences F).length).filter fun e ↦
        decide (((occurrences F).getD e dummyOcc).clause = j)).map fun e ↦
        (F.distinctVars.length + segOffset routes e + (segCount routes e - 1),
         ((occurrences F).getD e dummyOcc).lit.2)
    let lk : List (ℕ × ℕ) := (List.range (occurrences F).length).flatMap fun e ↦
      (List.range (segCount routes e)).map fun i ↦
        (if decide (i = 0) then F.distinctVars.idxOf ((occurrences F).getD e dummyOcc).lit.1
         else F.distinctVars.length + segOffset routes e + (i - 1),
         F.distinctVars.length + segOffset routes e + i)
    have hform : (routeSubdivideCNF U F routes).formula =
        mc ++ lk.flatMap fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]] := rfl
    have hev_iff : ∀ τ : Fin (routeSubdivideCNF U F routes).numVars → Bool,
        (EqCNF.mk (routeSubdivideCNF U F routes).numVars mc lk).eval τ = true ↔
        evalDeclaredCNF (routeSubdivideCNF U F routes) τ = true := by
      intro τ
      unfold EqCNF.eval
      rw [evalDeclaredCNF_eq_eval]
      dsimp only
      rw [hform, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true]
      refine and_congr_right fun _ ↦ ?_
      rw [CNF.eval_flatMap_eq_true_iff, List.all_eq_true]
      refine forall₂_congr fun p _ ↦ (eval_eqPair_iff
        (fun v ↦ if h : v < (routeSubdivideCNF U F routes).numVars then τ ⟨v, h⟩ else false)
        p).symm
    refine Finset.card_bij (fun τ _ ↦ τ) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro τ hτ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hev_iff τ).mp (Finset.mem_filter.mp hτ).2⟩
    · intro τ hτ
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hev_iff τ).mpr (Finset.mem_filter.mp hτ).2⟩, rfl⟩

theorem eqFromPlanar_modelCount (φ : DeclaredCNF) :
    (eqFromPlanar φ).modelCount = SharpDeclaredSAT φ := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    dsimp only [eqFromPlanar]
    rw [ite_eq_left hwft]
    set ψ₀ := normCNF φ.numVars φ.formula
    set U := φ.numVars - ψ₀.numVars
    set ψ₃ := toSharpThreeSAT ψ₀
    set out := toDrawnPlanarThreeSAT ψ₃
    have hmc_F : out.formula.modelCount = ψ₀.modelCount :=
      (modelCount_toPlanarThreeSAT ψ₃ fun _ hc ↦ length_le_three_of_mem_toSharpThreeSAT hc).trans
        (modelCount_toSharpThreeSAT ψ₀)
    rw [SharpDeclaredSAT_of_wellFormed hwf, modelCount_eq_normCNF hwf, ← hmc_F,
      ← routeSubdivideCNF_modelCount U out.formula out.drawing.2]
    exact eqFromRouteSubdivide_modelCount_eq U out.formula out.drawing.2
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp [eqFromPlanar, hwff, SharpDeclaredSAT_of_wellFormed_false hwff, unsatEqCNF_modelCount]

end Papers.arxiv_2304_02524

end
