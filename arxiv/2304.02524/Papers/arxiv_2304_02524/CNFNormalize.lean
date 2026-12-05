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

public import CslibFrontier.Computability.Complexity.Problems.PlanarThreeSATThree
public import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths
public import Papers.arxiv_2304_02524.Preliminaries

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Analysis.Convex.Segment

/-!
# Clause Normalization and Route-Subdivision Model Counting

This module provides CNF normalization (`normCNF`, `cleanDeclaredCNF`) and the combinatorial and
model-counting specification of `routeSubdivideCNF` for Laakkonen, Meichanetzidis, and van de
Wetering (`arXiv:2304.02524`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Topological and Straight-Line Planarity Pullback Helpers -/

/-- Pulling back a topologically planar graph along an injective map preserves topological
planarity. -/
theorem isTopologicallyPlanar_comap_injective {U W : Type*} {G : _root_.SimpleGraph W}
    (hG : G.IsTopologicallyPlanar) {f : U → W} (hf : Function.Injective f) :
    (G.comap f).IsTopologicallyPlanar :=
  (_root_.SimpleGraph.Copy.mk ⟨f, fun h ↦ h⟩ hf).isTopologicallyPlanar hG

/-- Construct `HasStraightLineDrawing G` from an injective placement `ν : W → ℂ` whose open straight
line segments avoid non-endpoint vertices and pairwise miss on distinct edges. -/
theorem isStraightLinePlanar_of_openSegment {W : Type*} {G : _root_.SimpleGraph W}
    (ν : W → ℂ) (hinj : Function.Injective ν)
    (havoid : ∀ ⦃a b : W⦄, G.Adj a b → ∀ w : W, w ≠ a → w ≠ b →
      ν w ∉ openSegment ℝ (ν a) (ν b))
    (hdisj : ∀ ⦃a b c d : W⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (ν a) (ν b)) (openSegment ℝ (ν c) (ν d))) :
    HasStraightLineDrawing G := by
  have himg : ∀ x y : ℂ,
      _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ x y := by
    intro x y; ext z; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
      have hr2_lt : r2 < 1 := by linarith
      refine ⟨⟨r2, hr2.le, hr2_lt.le⟩, ⟨hr2, hr2_lt⟩, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module,
        show 1 - r2 = r1 by linarith]
  refine ⟨ν, _root_.SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro a b _; rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm]
  · intro a b hab w
    rw [himg]
    by_cases hwa : w = a
    · subst w
      rintro ⟨r1, r2, _, hr2, hr12, hcomb⟩
      have h1 : r2 • (ν b - ν a) = 0 := by
        have : r1 • ν a + r2 • ν b - ν a = r2 • (ν b - ν a) := by
          rw [show r1 = 1 - r2 by linarith, sub_smul, one_smul, smul_sub]; abel
        rw [← this, hcomb, sub_self]
      rcases smul_eq_zero.mp h1 with h2 | hba
      · linarith
      · exact hinj.ne hab.ne (sub_eq_zero.mp hba).symm
    · by_cases hwb : w = b
      · subst w
        rw [openSegment_symm]
        rintro ⟨r1, r2, _, hr2, hr12, hcomb⟩
        have h1 : r2 • (ν a - ν b) = 0 := by
          have : r1 • ν b + r2 • ν a - ν b = r2 • (ν a - ν b) := by
            rw [show r1 = 1 - r2 by linarith, sub_smul, one_smul, smul_sub]; abel
          rw [← this, hcomb, sub_self]
        rcases smul_eq_zero.mp h1 with h2 | hba
        · linarith
        · exact hinj.ne hab.ne (sub_eq_zero.mp hba)
      · exact havoid hab w hwa hwb
  · intro a b c d hab hcd hne
    rw [himg, himg]
    exact hdisj hab hcd hne

/-- Pulling back a straight-line planar graph along an injective map preserves straight-line
planarity. -/
theorem isStraightLinePlanar_comap_injective {U W : Type*} {G : _root_.SimpleGraph W}
    (hG : HasStraightLineDrawing G) {f : U → W} (hf : Function.Injective f) :
    HasStraightLineDrawing (G.comap f) := by
  obtain ⟨ν, hD⟩ := hG
  obtain ⟨hinj, hseg, hsymm, havoid, hdisj⟩ := _root_.SimpleGraph.isPlanarDrawing_iff.mp hD
  refine ⟨ν ∘ f, _root_.SimpleGraph.isPlanarDrawing_iff.mpr
    ⟨hinj.comp hf, fun _ _ hab ↦ hseg hab, fun _ _ hab ↦ hsymm hab,
     fun _ _ hab w ↦ havoid hab (f w), fun a b c d hab hcd hne ↦ hdisj hab hcd fun heq ↦ hne ?_⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hf h1, hf h2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hf h1, hf h2⟩)

/-! ### 2. Clause Normalization (`normCNF` and `cleanDeclaredCNF`) -/

/-- Decides whether literal `(v, b)` occurs in clause `c`. -/
def hasLit (c : Clause ℕ) (v : ℕ) (b : Bool) : Bool :=
  c.any fun l ↦ (l.1 == v) && (l.2 == b)

theorem hasLit_eq_true_iff (c : Clause ℕ) (v : ℕ) (b : Bool) :
    hasLit c v b = true ↔ (v, b) ∈ c := by
  simp only [hasLit, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨v', b'⟩, hm, hv, hb⟩
    subst hv hb; exact hm
  · intro hm
    exact ⟨(v, b), hm, rfl, rfl⟩

/-- Decides whether clause `c` contains both `(v, true)` and `(v, false)` for some `v < n`. -/
@[expose]
def isTautClause (n : ℕ) (c : Clause ℕ) : Bool :=
  (List.range n).any fun v ↦ hasLit c v true && hasLit c v false

theorem isTautClause_eq_true_iff (n : ℕ) (c : Clause ℕ) :
    isTautClause n c = true ↔ ∃ v < n, (v, true) ∈ c ∧ (v, false) ∈ c := by
  simp [isTautClause, hasLit_eq_true_iff]

/-- Deduplicates and sorts the literals of a non-tautological clause over `Fin n`. -/
def normClause (n : ℕ) (c : Clause ℕ) : Clause ℕ :=
  ((List.range n).filter fun v ↦ hasLit c v true || hasLit c v false).map
    fun v ↦ (v, hasLit c v true)

/-- Filters tautological clauses from `f` and normalizes each remaining clause over `Fin n`. -/
def normCNF (n : ℕ) (f : CNF ℕ) : CNF ℕ :=
  (f.filter fun c ↦ !isTautClause n c).map (normClause n)

theorem mem_normCNF_iff {n : ℕ} {f : CNF ℕ} {c : Clause ℕ} :
    c ∈ normCNF n f ↔ ∃ c₀ ∈ f, isTautClause n c₀ = false ∧ normClause n c₀ = c := by
  simp [normCNF, and_assoc]

/-- Normalizes a well-formed `DeclaredCNF` (sending ill-formed inputs to an unsatisfiable CNF). -/
@[expose]
def cleanDeclaredCNF (φ : DeclaredCNF) : DeclaredCNF :=
  if φ.wellFormed then ⟨φ.numVars, normCNF φ.numVars φ.formula⟩ else ⟨0, [[]]⟩

theorem cleanDeclaredCNF_of_wellFormed {φ : DeclaredCNF} (hφ : φ.wellFormed = true) :
    cleanDeclaredCNF φ = ⟨φ.numVars, normCNF φ.numVars φ.formula⟩ := by
  simp [cleanDeclaredCNF, hφ]

theorem cleanDeclaredCNF_of_wellFormed_false {φ : DeclaredCNF} (hφ : φ.wellFormed = false) :
    cleanDeclaredCNF φ = ⟨0, [[]]⟩ := by
  simp [cleanDeclaredCNF, hφ]

theorem length_normClause_le_n (n : ℕ) (c : Clause ℕ) :
    (normClause n c).length ≤ n := by
  simp only [normClause, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem nodup_clauseVars_normClause (n : ℕ) (c : Clause ℕ) :
    (clauseVars (normClause n c)).Nodup := by
  have heq : clauseVars (normClause n c) =
      (List.range n).filter fun v ↦ hasLit c v true || hasLit c v false := by
    simp [clauseVars_eq_map, normClause, List.map_map, Function.comp_def]
  rw [heq]
  exact List.nodup_range.filter _

theorem mem_normClause_iff {n : ℕ} {c : Clause ℕ} (hvars : ∀ l ∈ c, l.1 < n)
    (htaut : isTautClause n c = false) (l : Literal ℕ) :
    l ∈ normClause n c ↔ l ∈ c := by
  rcases l with ⟨v, b⟩
  simp only [normClause, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨_, hw_or⟩, rfl, rfl⟩
    cases ht : hasLit c w true
    · simp only [ht, Bool.false_or] at hw_or
      exact (hasLit_eq_true_iff c w false).mp hw_or
    · exact (hasLit_eq_true_iff c w true).mp ht
  · intro hmem
    have hlt : v < n := hvars (v, b) hmem
    have hb : hasLit c v b = true := (hasLit_eq_true_iff c v b).mpr hmem
    refine ⟨v, ⟨hlt, ?_⟩, rfl, ?_⟩
    · cases b <;> simp [hb]
    · cases b
      · rw [Bool.eq_false_iff]
        intro htrue
        have hboth : isTautClause n c = true := by
          simp only [isTautClause, List.any_eq_true, List.mem_range, Bool.and_eq_true]
          exact ⟨v, hlt, htrue, hb⟩
        rw [htaut] at hboth
        cases hboth
      · exact hb

theorem length_normClause_le {n : ℕ} {c : Clause ℕ} (hvars : ∀ l ∈ c, l.1 < n)
    (htaut : isTautClause n c = false) :
    (normClause n c).length ≤ c.length := by
  have hnodup : (normClause n c).Nodup :=
    List.Nodup.of_map Prod.fst (nodup_clauseVars_normClause n c)
  have hsub : (normClause n c).toFinset ⊆ c.toFinset := fun l hl ↦
    List.mem_toFinset.mpr ((mem_normClause_iff hvars htaut l).mp (List.mem_toFinset.mp hl))
  calc
    (normClause n c).length = (normClause n c).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ c.toFinset.card := Finset.card_le_card hsub
    _ ≤ c.length := List.toFinset_card_le c

private lemma eval_tautClause {n : ℕ} {c : Clause ℕ} (ht : isTautClause n c = true)
    (σ : ℕ → Bool) : c.eval σ = true := by
  simp only [isTautClause, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    hasLit_eq_true_iff] at ht
  obtain ⟨v, _, htrue, hfalse⟩ := ht
  change (c.any fun l ↦ σ l.1 == l.2) = true
  rw [List.any_eq_true]
  cases hsv : σ v
  · exact ⟨(v, false), hfalse, by simp [hsv]⟩
  · exact ⟨(v, true), htrue, by simp [hsv]⟩

theorem eval_normCNF_eq {n : ℕ} {f : CNF ℕ} (hvars : ∀ v ∈ f.vars, v < n)
    (σ : ℕ → Bool) : (normCNF n f).eval σ = f.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [normCNF, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h c hc
    by_cases ht : isTautClause n c = true
    · exact eval_tautClause ht σ
    · have ht' : isTautClause n c = false := Bool.eq_false_iff.mpr ht
      have hcv : ∀ l ∈ c, l.1 < n := fun l hl ↦ hvars l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
      have hnc : (normClause n c).eval σ = true := h (normClause n c) ⟨c, ⟨hc, ht'⟩, rfl⟩
      change (c.any fun l ↦ σ l.1 == l.2) = true
      change ((normClause n c).any fun l ↦ σ l.1 == l.2) = true at hnc
      rw [List.any_eq_true] at hnc ⊢
      obtain ⟨l, hl, hev⟩ := hnc
      exact ⟨l, (mem_normClause_iff hcv ht' l).mp hl, hev⟩
  · rintro h _ ⟨c, ⟨hc, ht⟩, rfl⟩
    have hcv : ∀ l ∈ c, l.1 < n := fun l hl ↦ hvars l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
    have hc_ev : c.eval σ = true := h c hc
    change ((normClause n c).any fun l ↦ σ l.1 == l.2) = true
    change (c.any fun l ↦ σ l.1 == l.2) = true at hc_ev
    rw [List.any_eq_true] at hc_ev ⊢
    obtain ⟨l, hl, hev⟩ := hc_ev
    exact ⟨l, (mem_normClause_iff hcv ht l).mpr hl, hev⟩

theorem length_normCNF_le (n : ℕ) (f : CNF ℕ) :
    (normCNF n f).length ≤ f.length := by
  simp only [normCNF, List.length_map]
  exact List.length_filter_le _ _

theorem length_vars_normCNF_le (n : ℕ) (f : CNF ℕ) :
    (normCNF n f).vars.length ≤ f.length * n := by
  rw [CNF.length_vars]
  have hsum : ((normCNF n f).map List.length).sum ≤ ((normCNF n f).map fun _ ↦ n).sum :=
    List.sum_le_sum fun c hc ↦ by
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      exact length_normClause_le_n n c₀
  rw [List.map_const', List.sum_replicate, smul_eq_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right n (length_normCNF_le n f))

theorem vars_normCNF_subset (n : ℕ) (f : CNF ℕ) :
    (normCNF n f).vars.toFinset ⊆ Finset.range n := by
  intro v hv
  obtain ⟨d, hd, b, hb⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
  simp only [normClause, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hb
  obtain ⟨w, ⟨hlt, _⟩, rfl, _⟩ := hb
  exact Finset.mem_range.mpr hlt

theorem modelCount_eq_normCNF {φ : DeclaredCNF} (hwf : φ.WellFormed) :
    φ.modelCount =
      2 ^ (φ.numVars - (normCNF φ.numVars φ.formula).numVars) *
        (normCNF φ.numVars φ.formula).modelCount := by
  have heq : φ.modelCount =
      (normCNF φ.numVars φ.formula).modelCountOn (Finset.range φ.numVars) := by
    unfold DeclaredCNF.modelCount CNF.modelCountOn
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eval_normCNF_eq hwf]
  rw [heq, CNF.modelCountOn_eq_mul_modelCount _ _ (vars_normCNF_subset _ _), Finset.card_range]

@[fun_prop]
theorem computableInPolyTime_normCNF :
    ComputableInPolyTime (fun φ : DeclaredCNF ↦ normCNF φ.numVars φ.formula)
      encUnaryDeclaredCNF encCNF := by
  unfold normCNF normClause isTautClause hasLit
  simp only [beq_eq_decide]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_cleanDeclaredCNF :
    ComputableInPolyTime cleanDeclaredCNF encUnaryDeclaredCNF encUnaryDeclaredCNF := by
  have hbr : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ DeclaredCNF.mk φ.numVars (normCNF φ.numVars φ.formula))
      encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    computableInPolyTime_declaredCNFMk computableInPolyTime_declaredNumVars
      computableInPolyTime_normCNF
  exact computableInPolyTime_declaredWellFormed.ite hbr
    (ComputableInPolyTime.const (DeclaredCNF.mk 0 [[]]))

theorem cleanDeclaredCNF_wellFormed (φ : DeclaredCNF) :
    (cleanDeclaredCNF φ).WellFormed := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    dsimp only [cleanDeclaredCNF]
    rw [ite_eq_left hwft]
    intro v hv
    exact Finset.mem_range.mp (vars_normCNF_subset φ.numVars φ.formula (List.mem_toFinset.mpr hv))
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp only [cleanDeclaredCNF, hwff, Bool.false_eq_true, ↓reduceIte]
    intro v hv
    simp [CNF.vars] at hv

@[simp]
theorem SharpDeclaredSAT_cleanDeclaredCNF (φ : DeclaredCNF) :
    SharpDeclaredSAT (cleanDeclaredCNF φ) = SharpDeclaredSAT φ := by
  rw [SharpDeclaredSAT_of_wellFormed (cleanDeclaredCNF_wellFormed φ)]
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed hwf]
    dsimp only [cleanDeclaredCNF]
    rw [ite_eq_left hwft]
    change DeclaredCNF.modelCount ⟨φ.numVars, normCNF φ.numVars φ.formula⟩ = φ.modelCount
    rw [modelCount_eq_card_satisfying, modelCount_eq_card_satisfying, ← Fintype.card_subtype,
      ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (Fin φ.numVars → Bool)) fun x ↦ ?_)
    simp only [Equiv.refl_apply, evalDeclaredCNF_eq_eval]
    rw [eval_normCNF_eq hwf]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    rw [SharpDeclaredSAT_of_wellFormed_false hwff, cleanDeclaredCNF_of_wellFormed_false hwff]
    exact CNF.modelCountOn_eq_zero_of_nil_mem (List.mem_singleton_self _) _

theorem cleanDeclaredCNF_isKSAT {k : ℕ} {φ : DeclaredCNF} (h : IsKSAT k φ) :
    IsKSAT k (cleanDeclaredCNF φ) := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr h.1
  refine ⟨cleanDeclaredCNF_wellFormed φ, fun c hc ↦ ?_⟩
  simp only [cleanDeclaredCNF, hwft, ↓reduceIte, normCNF, List.mem_map, List.mem_filter,
    Bool.not_eq_true'] at hc
  obtain ⟨c₀, ⟨hc₀, ht⟩, rfl⟩ := hc
  have hcv : ∀ l ∈ c₀, l.1 < φ.numVars :=
    fun l hl ↦ h.1 l.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l.2, hl⟩)
  exact (length_normClause_le hcv ht).trans (h.2 c₀ hc₀)

theorem cleanDeclaredCNF_isPositive {φ : DeclaredCNF} (h : IsPositiveCNF φ) :
    IsPositiveCNF (cleanDeclaredCNF φ) := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr h.1
  refine ⟨cleanDeclaredCNF_wellFormed φ, fun c hc l hl ↦ ?_⟩
  simp only [cleanDeclaredCNF, hwft, ↓reduceIte, normCNF, List.mem_map, List.mem_filter,
    Bool.not_eq_true'] at hc
  obtain ⟨c₀, ⟨hc₀, ht⟩, rfl⟩ := hc
  have hcv : ∀ l' ∈ c₀, l'.1 < φ.numVars :=
    fun l' hl' ↦ h.1 l'.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l'.2, hl'⟩)
  exact h.2 c₀ hc₀ l ((mem_normClause_iff hcv ht l).mp hl)

theorem filter_range_getD_map {α β : Type*} (l : List α) (d : α) (p : α → Bool)
    (g : α → β) :
    (((List.range l.length).filter fun e ↦ p (l.getD e d)).map fun e ↦ g (l.getD e d)) =
      (l.filter p).map g := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have h0 : (a :: tl).getD 0 d = a := rfl
    have htl : (((List.range tl.length).map Nat.succ).filter fun e ↦ p ((a :: tl).getD e d)) =
        ((List.range tl.length).filter fun e ↦ p (tl.getD e d)).map Nat.succ := by
      rw [List.filter_map]; rfl
    have hmap_succ : ∀ m : List ℕ,
        ((m.map Nat.succ).map fun e ↦ g ((a :: tl).getD e d)) =
          m.map (fun e ↦ g (tl.getD e d)) := fun m ↦ by
      rw [List.map_map]; rfl
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, h0, List.filter_cons]
    cases pa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, htl, hmap_succ, ih]
    · simp only [↓reduceIte, List.map_cons, h0, htl, hmap_succ, ih]

theorem cleanDeclaredCNF_isStraightLinePlanar {φ : DeclaredCNF}
    (h : IsStraightLinePlanarCNF φ) :
    IsStraightLinePlanarCNF (cleanDeclaredCNF φ) := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr h.1
  refine ⟨cleanDeclaredCNF_wellFormed φ, ?_⟩
  dsimp only [cleanDeclaredCNF]
  rw [ite_eq_left hwft]
  let keepIdx : List ℕ :=
    (List.range φ.formula.length).filter fun j ↦ !isTautClause φ.numVars (φ.formula.getD j [])
  have hkeep_nodup : keepIdx.Nodup := List.nodup_range.filter _
  have hnorm_eq : normCNF φ.numVars φ.formula =
      keepIdx.map fun j ↦ normClause φ.numVars (φ.formula.getD j []) :=
    (filter_range_getD_map φ.formula [] (fun c ↦ !isTautClause φ.numVars c)
      (normClause φ.numVars)).symm
  have hlen_eq : (normCNF φ.numVars φ.formula).length = keepIdx.length := by
    rw [hnorm_eq, List.length_map]
  have hkeep_lt : ∀ j ∈ keepIdx, j < φ.formula.length :=
    fun _ hj ↦ List.mem_range.mp (List.mem_filter.mp hj).1
  let idxMap (j' : Fin (normCNF φ.numVars φ.formula).length) : Fin φ.formula.length :=
    ⟨keepIdx[j'.1]'(hlen_eq ▸ j'.2), hkeep_lt _ (List.getElem_mem (hlen_eq ▸ j'.2))⟩
  have hidx_inj : Function.Injective idxMap := fun j₁ j₂ heq ↦
    Fin.ext (hkeep_nodup.getElem_inj_iff.mp (Fin.mk.inj heq))
  let emb : Fin φ.numVars ⊕ Fin (normCNF φ.numVars φ.formula).length →
      Fin φ.numVars ⊕ Fin φ.formula.length :=
    Sum.map id idxMap
  have hemb_inj : Function.Injective emb := Sum.map_injective.mpr ⟨Function.injective_id, hidx_inj⟩
  refine (isStraightLinePlanar_comap_injective h.2 hemb_inj).mono fun a b hab ↦ ?_
  have hclause_iff : ∀ (i : Fin φ.numVars) (j' : Fin (normCNF φ.numVars φ.formula).length),
      i.1 ∈ clauseVars ((normCNF φ.numVars φ.formula)[j'.1]) →
        i.1 ∈ clauseVars (φ.formula[(idxMap j').1]) := by
    intro i j' hmem
    have hj_lt := (idxMap j').2
    have hcl : (normCNF φ.numVars φ.formula)[j'.1] =
        normClause φ.numVars φ.formula[(idxMap j').1] := by
      have hget := congrArg (fun l : CNF ℕ ↦ l[j'.1]?) hnorm_eq
      rw [List.getElem?_eq_getElem j'.2, List.getElem?_map,
        List.getElem?_eq_getElem (hlen_eq ▸ j'.2)] at hget
      have h1 := Option.some.inj hget
      dsimp only at h1
      rwa [List.getD_eq_getElem _ _ hj_lt] at h1
    rw [hcl] at hmem
    obtain ⟨l, hl, hl_fst⟩ := List.mem_map.mp hmem
    have hj_mem : (idxMap j').1 ∈ keepIdx := List.getElem_mem (hlen_eq ▸ j'.2)
    have ht : isTautClause φ.numVars φ.formula[(idxMap j').1] = false := by
      have h1 := (List.mem_filter.mp hj_mem).2
      rw [List.getD_eq_getElem _ _ hj_lt] at h1
      simpa using h1
    have hcv : ∀ l' ∈ φ.formula[(idxMap j').1], l'.1 < φ.numVars := fun l' hl' ↦
      h.1 l'.1 (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj_lt, l'.2, hl'⟩)
    exact List.mem_map.mpr ⟨l, (mem_normClause_iff hcv ht l).mp hl, hl_fst⟩
  rcases a with i | j' <;> rcases b with i' | k'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · rw [incidenceSimpleGraph_adj_inl_inr] at hab
    simpa [emb, SimpleGraph.comap_adj] using hclause_iff i k' hab
  · rw [incidenceSimpleGraph_adj_inr_inl] at hab
    simpa [emb, SimpleGraph.comap_adj] using hclause_iff i' j' hab
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

theorem cleanDeclaredCNF_isPlanar {φ : DeclaredCNF} (h : IsPlanarCNF φ) :
    IsPlanarCNF (cleanDeclaredCNF φ) := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr h.1
  refine ⟨cleanDeclaredCNF_wellFormed φ, ?_⟩
  dsimp only [cleanDeclaredCNF]
  rw [ite_eq_left hwft]
  let keepIdx : List ℕ :=
    (List.range φ.formula.length).filter fun j ↦ !isTautClause φ.numVars (φ.formula.getD j [])
  have hkeep_nodup : keepIdx.Nodup := List.nodup_range.filter _
  have hnorm_eq : normCNF φ.numVars φ.formula =
      keepIdx.map fun j ↦ normClause φ.numVars (φ.formula.getD j []) :=
    (filter_range_getD_map φ.formula [] (fun c ↦ !isTautClause φ.numVars c)
      (normClause φ.numVars)).symm
  have hlen_eq : (normCNF φ.numVars φ.formula).length = keepIdx.length := by
    rw [hnorm_eq, List.length_map]
  have hkeep_lt : ∀ j ∈ keepIdx, j < φ.formula.length :=
    fun _ hj ↦ List.mem_range.mp (List.mem_filter.mp hj).1
  let idxMap (j' : Fin (normCNF φ.numVars φ.formula).length) : Fin φ.formula.length :=
    ⟨keepIdx[j'.1]'(hlen_eq ▸ j'.2), hkeep_lt _ (List.getElem_mem (hlen_eq ▸ j'.2))⟩
  have hidx_inj : Function.Injective idxMap := fun j₁ j₂ heq ↦
    Fin.ext (hkeep_nodup.getElem_inj_iff.mp (Fin.mk.inj heq))
  let emb : Fin φ.numVars ⊕ Fin (normCNF φ.numVars φ.formula).length →
      Fin φ.numVars ⊕ Fin φ.formula.length :=
    Sum.map id idxMap
  have hemb_inj : Function.Injective emb := Sum.map_injective.mpr ⟨Function.injective_id, hidx_inj⟩
  refine (isTopologicallyPlanar_comap_injective h.2 hemb_inj).mono fun a b hab ↦ ?_
  have hclause_iff : ∀ (i : Fin φ.numVars) (j' : Fin (normCNF φ.numVars φ.formula).length),
      i.1 ∈ clauseVars ((normCNF φ.numVars φ.formula)[j'.1]) →
        i.1 ∈ clauseVars (φ.formula[(idxMap j').1]) := by
    intro i j' hmem
    have hj_lt := (idxMap j').2
    have hcl : (normCNF φ.numVars φ.formula)[j'.1] =
        normClause φ.numVars φ.formula[(idxMap j').1] := by
      have hget := congrArg (fun l : CNF ℕ ↦ l[j'.1]?) hnorm_eq
      rw [List.getElem?_eq_getElem j'.2, List.getElem?_map,
        List.getElem?_eq_getElem (hlen_eq ▸ j'.2)] at hget
      have h1 := Option.some.inj hget
      dsimp only at h1
      rwa [List.getD_eq_getElem _ _ hj_lt] at h1
    rw [hcl] at hmem
    obtain ⟨l, hl, hl_fst⟩ := List.mem_map.mp hmem
    have hj_mem : (idxMap j').1 ∈ keepIdx := List.getElem_mem (hlen_eq ▸ j'.2)
    have ht : isTautClause φ.numVars φ.formula[(idxMap j').1] = false := by
      have h1 := (List.mem_filter.mp hj_mem).2
      rw [List.getD_eq_getElem _ _ hj_lt] at h1
      simpa using h1
    have hcv : ∀ l' ∈ φ.formula[(idxMap j').1], l'.1 < φ.numVars := fun l' hl' ↦
      h.1 l'.1 (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj_lt, l'.2, hl'⟩)
    exact List.mem_map.mpr ⟨l, (mem_normClause_iff hcv ht l).mp hl, hl_fst⟩
  rcases a with i | j' <;> rcases b with i' | k'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · rw [incidenceSimpleGraph_adj_inl_inr] at hab
    simpa [emb, SimpleGraph.comap_adj] using hclause_iff i k' hab
  · rw [incidenceSimpleGraph_adj_inr_inl] at hab
    simpa [emb, SimpleGraph.comap_adj] using hclause_iff i' j' hab
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

/-! ### 3. Route Subdivision (`routeSubdivideCNF`) and Model Count -/

/-- Default placeholder `Occurrence` used for totalized list lookups (`List.getD`). -/
@[expose]
def dummyOcc : Occurrence ℕ := ⟨0, 0, (0, false)⟩

/-- Number of wire segments (`≥ 1`) allocated to the `e`-th orthogonal route. -/
@[expose]
def segCount (routes : List Cslib.Orthogonal.Route) (e : ℕ) : ℕ :=
  max 1 ((routes.getD e []).length - 1)

theorem segCount_eq_max (routes : List Cslib.Orthogonal.Route) (e : ℕ) :
    segCount routes e = max 1 ((routes.getD e []).length - 1) := rfl

theorem segCount_pos (routes : List Cslib.Orthogonal.Route) (e : ℕ) :
    1 ≤ segCount routes e :=
  le_max_left 1 _

/-- Cumulative segment-variable offset before the `e`-th orthogonal route. -/
@[expose]
def segOffset (routes : List Cslib.Orthogonal.Route) (e : ℕ) : ℕ :=
  ((List.range e).map (segCount routes)).sum

theorem segOffset_eq_sum (routes : List Cslib.Orthogonal.Route) (e : ℕ) :
    segOffset routes e = ((List.range e).map (segCount routes)).sum := rfl

theorem segOffset_zero (routes : List Cslib.Orthogonal.Route) :
    segOffset routes 0 = 0 := by
  simp [segOffset]

theorem segOffset_succ (routes : List Cslib.Orthogonal.Route) (e : ℕ) :
    segOffset routes (e + 1) = segOffset routes e + segCount routes e := by
  simp [segOffset, List.range_succ]

theorem segOffset_mono (routes : List Cslib.Orthogonal.Route) {a b : ℕ} (hab : a ≤ b) :
    segOffset routes a ≤ segOffset routes b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, segOffset_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem segOffset_add_lt (routes : List Cslib.Orthogonal.Route) {e₁ e₂ i : ℕ}
    (hlt : e₁ < e₂) (hi : i < segCount routes e₁) :
    segOffset routes e₁ + i < segOffset routes e₂ := by
  have h1 : segOffset routes e₁ + i < segOffset routes (e₁ + 1) := by
    rw [segOffset_succ]; omega
  exact lt_of_lt_of_le h1 (segOffset_mono routes hlt)

theorem segOffset_inj (routes : List Cslib.Orthogonal.Route) {e₁ i₁ e₂ i₂ : ℕ}
    (hi₁ : i₁ < segCount routes e₁) (hi₂ : i₂ < segCount routes e₂)
    (heq : segOffset routes e₁ + i₁ = segOffset routes e₂ + i₂) :
    e₁ = e₂ ∧ i₁ = i₂ := by
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · have := segOffset_add_lt routes hlt hi₁; omega
  · exact ⟨rfl, by omega⟩
  · have := segOffset_add_lt routes hgt hi₂; omega

theorem exists_segOffset_decomp (routes : List Cslib.Orthogonal.Route) (E₀ : ℕ) :
    ∀ s < segOffset routes E₀, ∃ e < E₀, ∃ i < segCount routes e,
      s = segOffset routes e + i := by
  intro s hs
  have hgen : ∀ m ≤ E₀, s < segOffset routes m →
      ∃ e < m, ∃ i < segCount routes e, s = segOffset routes e + i := by
    intro m
    induction m with
    | zero => intro _ h; simp [segOffset_zero] at h
    | succ m ih =>
      intro hm hlt
      rw [segOffset_succ] at hlt
      by_cases hsm : s < segOffset routes m
      · obtain ⟨e, he, i, hi, rfl⟩ := ih (Nat.le_of_succ_le hm) hsm
        exact ⟨e, Nat.lt_succ_of_lt he, i, hi, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, s - segOffset routes m, by omega, by omega⟩
  exact hgen E₀ le_rfl hs

/-- Subdivides each variable-clause incidence along its orthogonal route via equality chains. -/
@[expose]
def routeSubdivideCNF (U : ℕ) (F : CNF ℕ) (routes : List Cslib.Orthogonal.Route) :
    DeclaredCNF :=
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
  let linkClauses : CNF ℕ :=
    links.flatMap fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]
  ⟨V₀ + totalSegs + U, mainClauses ++ linkClauses⟩

theorem routeSubdivideCNF_numVars (U : ℕ) (F : CNF ℕ) (routes : List Cslib.Orthogonal.Route) :
    (routeSubdivideCNF U F routes).numVars =
      F.distinctVars.length + segOffset routes (occurrences F).length + U := rfl

theorem routeSubdivideCNF_formula (U : ℕ) (F : CNF ℕ) (routes : List Cslib.Orthogonal.Route) :
    (routeSubdivideCNF U F routes).formula =
      let dvars := F.distinctVars
      let V₀ := dvars.length
      let occs := occurrences F
      let E₀ := occs.length
      let wIdx (e i : ℕ) : ℕ := V₀ + segOffset routes e + i
      let wEnd (e : ℕ) : ℕ := wIdx e (segCount routes e - 1)
      ((List.range F.length).map fun j ↦
          ((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).map
            fun e ↦ (wEnd e, (occs.getD e dummyOcc).lit.2)) ++
        (((List.range E₀).flatMap fun e ↦
          (List.range (segCount routes e)).map fun i ↦
            (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1 else wIdx e (i - 1),
             wIdx e i)).flatMap fun p ↦
          [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]) := rfl

private lemma length_filter_range_getD {α : Type*} (l : List α) (d : α) (p : α → Bool) :
    ((List.range l.length).filter fun e ↦ p (l.getD e d)).length = (l.filter p).length := by
  have h := congrArg List.length (filter_range_getD_map l d p id)
  simpa using h

private lemma range_flatMap_ite_eq {α : Type*} (n j : ℕ) (hj : j < n) (L : ℕ → List α) :
    ((List.range n).flatMap fun idx ↦ if idx = j then L idx else []) = L j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hjn : n = j
    · subst hjn
      have h0 : ((List.range n).flatMap fun idx ↦ if idx = n then L idx else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun idx hidx ↦
          ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hidx))
      simp [h0]
    · rw [ite_eq_right hjn, List.append_nil]
      exact ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (Ne.symm hjn))

private lemma filter_occurrences_clause (F : CNF ℕ) (j : ℕ) (hj : j < F.length) :
    (occurrences F).filter (fun o ↦ decide (o.clause = j)) =
      (F[j].zipIdx.map fun l ↦ ⟨j, l.2, l.1⟩) := by
  unfold occurrences
  rw [List.filter_flatMap]
  have hcongr : (F.zipIdx.flatMap fun c ↦
      (c.1.zipIdx.map fun l ↦ (⟨c.2, l.2, l.1⟩ : Occurrence ℕ)).filter
        fun o ↦ decide (o.clause = j)) =
      (F.zipIdx.flatMap fun c ↦
        if c.2 = j then c.1.zipIdx.map fun l ↦ (⟨j, l.2, l.1⟩ : Occurrence ℕ) else []) := by
    refine List.flatMap_congr fun ⟨c, idx⟩ _ ↦ ?_
    rw [List.filter_map]
    by_cases h : idx = j
    · subst h; simp [Function.comp_def]
    · simp [Function.comp_def, h]
  rw [hcongr]
  have hzip_eq : F.zipIdx = (List.range F.length).map fun idx ↦ (F.getD idx [], idx) := by
    refine List.ext_getElem (by simp) fun idx h1 _ ↦ ?_
    simp only [List.length_zipIdx] at h1
    simp only [List.getElem_zipIdx, zero_add, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h1]
  rw [hzip_eq, List.flatMap_map]
  change ((List.range F.length).flatMap fun idx ↦
      if idx = j then (F.getD idx []).zipIdx.map fun l ↦ (⟨j, l.2, l.1⟩ : Occurrence ℕ) else []) = _
  rw [range_flatMap_ite_eq F.length j hj, List.getD_eq_getElem _ _ hj]

theorem routeSubdivideCNF_wellFormed (U : ℕ) (F : CNF ℕ)
    (routes : List Cslib.Orthogonal.Route) :
    (routeSubdivideCNF U F routes).WellFormed := by
  intro v hv
  dsimp only [routeSubdivideCNF] at hv ⊢
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hc with hmain | hlink
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmain
    obtain ⟨e, he_f, heq⟩ := List.mem_map.mp hb
    have he_lt : e < (occurrences F).length := List.mem_range.mp (List.mem_filter.mp he_f).1
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    have hpos : 1 ≤ segCount routes e := segCount_pos routes e
    have hlt := segOffset_add_lt routes he_lt (i := segCount routes e - 1) (by omega)
    omega
  · obtain ⟨p, hp, hc2⟩ := List.mem_flatMap.mp hlink
    obtain ⟨e, he_r, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hp'
    have he_lt : e < (occurrences F).length := List.mem_range.mp he_r
    have hi_lt : i < segCount routes e := List.mem_range.mp hi_r
    have hw_lt : F.distinctVars.length + segOffset routes e + i <
        F.distinctVars.length + segOffset routes (occurrences F).length + U := by
      have := segOffset_add_lt routes he_lt hi_lt; omega
    have hu_lt : (if decide (i = 0) then
        F.distinctVars.idxOf ((occurrences F).getD e dummyOcc).lit.1
      else F.distinctVars.length + segOffset routes e + (i - 1)) <
        F.distinctVars.length + segOffset routes (occurrences F).length + U := by
      by_cases hi0 : i = 0
      · simp only [hi0, decide_true, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ he_lt]
        have hmem_v : ((occurrences F)[e]).lit.1 ∈ F.distinctVars :=
          CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (List.getElem_mem he_lt))
        have := List.idxOf_lt_length_of_mem hmem_v
        omega
      · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have := segOffset_add_lt routes he_lt (show i - 1 < segCount routes e by omega)
        omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb;
       rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption)

theorem routeSubdivideCNF_isKSAT {k : ℕ} (hk : 3 ≤ k) (U : ℕ) (F : CNF ℕ)
    (hF : ∀ c ∈ F, c.length ≤ 3) (routes : List Cslib.Orthogonal.Route) :
    IsKSAT k (routeSubdivideCNF U F routes) := by
  refine ⟨routeSubdivideCNF_wellFormed U F routes, fun c hc ↦ ?_⟩
  dsimp only [routeSubdivideCNF] at hc
  rcases List.mem_append.mp hc with hmain | hlink
  · obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hmain
    have hj : j < F.length := List.mem_range.mp hj_r
    rw [List.length_map,
      length_filter_range_getD (occurrences F) dummyOcc (fun o ↦ decide (o.clause = j)),
      filter_occurrences_clause F j hj, List.length_map, List.length_zipIdx]
    exact (hF F[j] (List.getElem_mem hj)).trans hk
  · obtain ⟨p, _, hc2⟩ := List.mem_flatMap.mp hlink
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl | rfl <;> (simp; omega)

theorem routeSubdivideCNF_modelCount (U : ℕ) (F : CNF ℕ)
    (routes : List Cslib.Orthogonal.Route) :
    (routeSubdivideCNF U F routes).modelCount = 2 ^ U * F.modelCount := by
  classical
  let dvars := F.distinctVars
  let V₀ := dvars.length
  let occs := occurrences F
  let E₀ := occs.length
  let totalSegs := segOffset routes E₀
  let N' := V₀ + totalSegs + U
  let φ' : DeclaredCNF := ⟨N', (routeSubdivideCNF U F routes).formula⟩
  change φ'.modelCount = _
  rw [modelCount_eq_card_satisfying φ']
  let GoodBase := {ρ : F.vars.toFinset → Bool // F.eval (F.extendAssignment ρ) = true}
  have hF_card : Fintype.card GoodBase = F.modelCount := by
    simp [GoodBase, CNF.modelCount, Fintype.card_subtype]
  have htarget : 2 ^ U * F.modelCount = Fintype.card ((Fin U → Bool) × GoodBase) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF_card]
  rw [htarget, ← Fintype.card_subtype]
  let valVar (ρ : F.vars.toFinset → Bool) (x : ℕ) : Bool :=
    if hx : x < V₀ then
      ρ ⟨dvars[x], List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (List.getElem_mem hx))⟩
    else false
  have hvalVar_occ (ρ : F.vars.toFinset → Bool) (e : Fin E₀) :
      valVar ρ (dvars.idxOf occs[e.1].lit.1) = F.extendAssignment ρ occs[e.1].lit.1 := by
    have hv_vars : occs[e.1].lit.1 ∈ F.vars :=
      variable_mem_of_mem_occurrences (List.getElem_mem e.2)
    have hv_dv : occs[e.1].lit.1 ∈ dvars := CNF.mem_distinctVars.mpr hv_vars
    have hidx_lt : dvars.idxOf occs[e.1].lit.1 < V₀ := List.idxOf_lt_length_of_mem hv_dv
    dsimp only [valVar]
    rw [dite_eq_left hidx_lt, CNF.extendAssignment_of_mem _ hv_vars]
    congr 1; ext; exact List.getElem_idxOf hidx_lt
  have hexists_ei := exists_segOffset_decomp routes E₀
  let buildAssign (uAss : Fin U → Bool) (ρ : F.vars.toFinset → Bool) (w : Fin N') : Bool :=
    if hw0 : w.1 < V₀ then valVar ρ w.1
    else if hws : w.1 < V₀ + totalSegs then
      let s := w.1 - V₀
      have hs : s < totalSegs := by omega
      let e := (hexists_ei s hs).choose
      have he : e < E₀ := (hexists_ei s hs).choose_spec.1
      F.extendAssignment ρ occs[e].lit.1
    else uAss ⟨w.1 - (V₀ + totalSegs), by have := w.2; dsimp only [N'] at this; omega⟩
  have hbuild_wIdx (uAss : Fin U → Bool) (ρ : F.vars.toFinset → Bool)
      (e : ℕ) (he : e < E₀) (i : ℕ) (hi : i < segCount routes e)
      (hw : V₀ + segOffset routes e + i < N') :
      buildAssign uAss ρ ⟨V₀ + segOffset routes e + i, hw⟩ =
        F.extendAssignment ρ occs[e].lit.1 := by
    have hnot0 : ¬ (V₀ + segOffset routes e + i < V₀) := by omega
    have hltS : V₀ + segOffset routes e + i < V₀ + totalSegs := by
      have := segOffset_add_lt routes he hi; dsimp only [totalSegs]; omega
    dsimp only [buildAssign]
    rw [dite_eq_right hnot0, dite_eq_left hltS]
    set s := V₀ + segOffset routes e + i - V₀
    have hs_eq : s = segOffset routes e + i := by omega
    have hs : s < totalSegs := by omega
    obtain ⟨he', i', hi', hs'⟩ := (hexists_ei s hs).choose_spec
    have he_eq : (hexists_ei s hs).choose = e :=
      (segOffset_inj routes hi' hi (hs'.symm.trans hs_eq)).1
    have hocc_eq : occs[(hexists_ei s hs).choose] = occs[e] := by simp [he_eq]
    rw [hocc_eq]
  have heval_iff : ∀ τ : Fin N' → Bool,
      evalDeclaredCNF φ' τ = true ↔
        (∀ e : ℕ, ∀ he : e < E₀, ∀ i : ℕ, ∀ hi : i < segCount routes e,
          have hw : V₀ + segOffset routes e + i < N' := by
            have := segOffset_add_lt routes he hi; dsimp only [N', totalSegs]; omega
          have hx : dvars.idxOf occs[e].lit.1 < N' := by
            have hmem : occs[e].lit.1 ∈ dvars := CNF.mem_distinctVars.mpr
              (variable_mem_of_mem_occurrences (List.getElem_mem he))
            have := List.idxOf_lt_length_of_mem hmem
            dsimp only [N', V₀]; omega
          τ ⟨V₀ + segOffset routes e + i, hw⟩ = τ ⟨dvars.idxOf occs[e].lit.1, hx⟩) ∧
        F.eval (fun v ↦ if hv : v ∈ F.vars then
          have hx : dvars.idxOf v < N' := by
            have hmem : v ∈ dvars := CNF.mem_distinctVars.mpr hv
            have := List.idxOf_lt_length_of_mem hmem
            dsimp only [N', V₀]; omega
          τ ⟨dvars.idxOf v, hx⟩ else false) = true := by
    intro τ
    let στ : ℕ → Bool := fun v ↦ if h : v < N' then τ ⟨v, h⟩ else false
    change (φ'.formula.eval στ = true) ↔ _
    dsimp only [φ', routeSubdivideCNF]
    rw [CNF.eval_append, Bool.and_eq_true, and_comm]
    let linkCNF : CNF ℕ :=
      ((List.range E₀).flatMap fun e ↦
        (List.range (segCount routes e)).map fun i ↦
          (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
           else V₀ + segOffset routes e + (i - 1),
           V₀ + segOffset routes e + i)).flatMap
      fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]
    have hlinks_iff : linkCNF.eval στ = true ↔
        ∀ e : ℕ, ∀ he : e < E₀, ∀ i : ℕ, ∀ hi : i < segCount routes e,
          στ (V₀ + segOffset routes e + i) = στ (dvars.idxOf occs[e].lit.1) := by
      dsimp only [linkCNF]
      rw [CNF.eval_flatMap_eq_true_iff]
      have hpair_eq : ∀ p : ℕ × ℕ,
          CNF.eval στ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]] = true ↔
            στ p.1 = στ p.2 := by
        intro ⟨u, v⟩
        change (((στ u == false) || ((στ v == true) || false)) &&
          (((στ u == true) || ((στ v == false) || false)) && true)) = true ↔ στ u = στ v
        cases στ u <;> cases στ v <;> decide
      simp_rw [hpair_eq]
      constructor
      · intro h e he i
        induction i with
        | zero =>
          intro hi
          have hp := h (dvars.idxOf (occs.getD e dummyOcc).lit.1, V₀ + segOffset routes e + 0)
            (List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he,
              List.mem_map.mpr ⟨0, List.mem_range.mpr hi, by simp⟩⟩)
          rw [List.getD_eq_getElem _ _ he] at hp
          exact hp.symm
        | succ i ih =>
          intro hi
          have hp := h (V₀ + segOffset routes e + i, V₀ + segOffset routes e + (i + 1))
            (List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he,
              List.mem_map.mpr ⟨i + 1, List.mem_range.mpr hi, by simp⟩⟩)
          exact hp.symm.trans (ih (by omega))
      · rintro h ⟨u, v⟩ hp
        obtain ⟨e, he_r, hp'⟩ := List.mem_flatMap.mp hp
        obtain ⟨i, hi_r, heq⟩ := List.mem_map.mp hp'
        have he : e < E₀ := List.mem_range.mp he_r
        have hi : i < segCount routes e := List.mem_range.mp hi_r
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0
          simp only [decide_true, ↓reduceIte, List.getD_eq_getElem _ _ he]
          exact (h e he 0 hi).symm
        · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact (h e he (i - 1) (by omega)).trans (h e he i hi).symm
    have hstep_bounds :
        (∀ e : ℕ, ∀ he : e < E₀, ∀ i : ℕ, ∀ hi : i < segCount routes e,
          στ (V₀ + segOffset routes e + i) = στ (dvars.idxOf occs[e].lit.1)) ↔
        (∀ e : ℕ, ∀ he : e < E₀, ∀ i : ℕ, ∀ hi : i < segCount routes e,
          have hw : V₀ + segOffset routes e + i < N' := by
            have := segOffset_add_lt routes he hi; dsimp only [N', totalSegs]; omega
          have hx : dvars.idxOf occs[e].lit.1 < N' := by
            have hmem : occs[e].lit.1 ∈ dvars := CNF.mem_distinctVars.mpr
              (variable_mem_of_mem_occurrences (List.getElem_mem he))
            have := List.idxOf_lt_length_of_mem hmem; dsimp only [N', V₀]; omega
          τ ⟨V₀ + segOffset routes e + i, hw⟩ = τ ⟨dvars.idxOf occs[e].lit.1, hx⟩) := by
      refine forall₂_congr fun e he ↦ forall₂_congr fun i hi ↦ ?_
      have hw : V₀ + segOffset routes e + i < N' := by
        have := segOffset_add_lt routes he hi; dsimp only [N', totalSegs]; omega
      have hx : dvars.idxOf occs[e].lit.1 < N' := by
        have hmem : occs[e].lit.1 ∈ dvars := CNF.mem_distinctVars.mpr
          (variable_mem_of_mem_occurrences (List.getElem_mem he))
        have := List.idxOf_lt_length_of_mem hmem; dsimp only [N', V₀]; omega
      simp [στ, hw, hx]
    change (linkCNF.eval στ = true ∧ _) ↔ _
    rw [hlinks_iff]
    refine ⟨fun ⟨hl, hm⟩ ↦ ⟨hstep_bounds.mp hl, ?_⟩, fun ⟨hl, hm⟩ ↦ ⟨hstep_bounds.mpr hl, ?_⟩⟩
    · rw [CNF.eval_eq_true_iff] at hm ⊢
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hmj := hm _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      change ((((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).map
          fun e ↦ (V₀ + segOffset routes e + (segCount routes e - 1),
            (occs.getD e dummyOcc).lit.2)).any
          fun l ↦ στ l.1 == l.2) = true at hmj
      rw [List.any_eq_true] at hmj
      obtain ⟨_, hmem_m, hev⟩ := hmj
      obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hmem_m
      have he_lt : e < E₀ := List.mem_range.mp (List.mem_filter.mp he_f).1
      have hcl_j : occs[e].clause = j := by
        have h1 := of_decide_eq_true (List.mem_filter.mp he_f).2
        rwa [List.getD_eq_getElem _ _ he_lt] at h1
      have hend := hl e he_lt (segCount routes e - 1) (by have := segCount_pos routes e; omega)
      rw [List.getD_eq_getElem _ _ he_lt] at hev
      dsimp only at hev
      rw [hend] at hev
      obtain ⟨_, _, hlit_eq⟩ := mem_occurrences.mp (List.getElem_mem he_lt)
      have hv_vars : occs[e].lit.1 ∈ F.vars :=
        variable_mem_of_mem_occurrences (List.getElem_mem he_lt)
      have hx : dvars.idxOf occs[e].lit.1 < N' := by
        have hmem : occs[e].lit.1 ∈ dvars := CNF.mem_distinctVars.mpr hv_vars
        have := List.idxOf_lt_length_of_mem hmem
        dsimp only [N', V₀]; omega
      change (F[j].any fun l ↦ (if hv : l.1 ∈ F.vars then _ else false) == l.2) = true
      rw [List.any_eq_true]
      refine ⟨occs[e].lit, ?_, ?_⟩
      · rw [hlit_eq]; simp [hcl_j]
      · rw [dite_eq_left hv_vars]
        simpa [στ, hx] using hev
    · have hl' := hstep_bounds.mpr hl
      rw [CNF.eval_eq_true_iff] at hm ⊢
      intro c' hc'
      obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hc'
      have hj : j < F.length := List.mem_range.mp hj_r
      have hmj := hm F[j] (List.getElem_mem hj)
      change (F[j].any fun l ↦ (if hv : l.1 ∈ F.vars then _ else false) == l.2) = true at hmj
      rw [List.any_eq_true] at hmj
      obtain ⟨l, hl_mem, hev⟩ := hmj
      obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hl_mem
      have ho_mem : (⟨j, pos, F[j][pos]⟩ : Occurrence ℕ) ∈ occs :=
        mem_occurrences.mpr ⟨hj, hpos, rfl⟩
      obtain ⟨e, he_lt, he_eq⟩ := List.getElem_of_mem ho_mem
      have hv_vars : (F[j][pos]).1 ∈ F.vars :=
        CNF.mem_vars.mpr ⟨F[j], List.getElem_mem hj, _, hl_mem⟩
      rw [dite_eq_left hv_vars] at hev
      change ((((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = j)).map
          fun e ↦ (V₀ + segOffset routes e + (segCount routes e - 1),
            (occs.getD e dummyOcc).lit.2)).any
          fun l ↦ στ l.1 == l.2) = true
      rw [List.any_eq_true]
      refine ⟨(V₀ + segOffset routes e + (segCount routes e - 1), (occs.getD e dummyOcc).lit.2),
        List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he_lt, ?_⟩, rfl⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ he_lt, he_eq]; simp
      · have hend := hl' e he_lt (segCount routes e - 1) (by have := segCount_pos routes e; omega)
        rw [List.getD_eq_getElem _ _ he_lt, hend, he_eq]
        have hx : dvars.idxOf (F[j][pos]).1 < N' := by
          have hmem : (F[j][pos]).1 ∈ dvars := CNF.mem_distinctVars.mpr hv_vars
          have := List.idxOf_lt_length_of_mem hmem
          dsimp only [N', V₀]; omega
        simpa [στ, hx] using hev
  let toPair (x : {τ : Fin N' → Bool // evalDeclaredCNF φ' τ = true}) :
      (Fin U → Bool) × GoodBase :=
    let τ : Fin N' → Bool := x.1
    have hτ := (heval_iff τ).mp x.2
    let ρ : F.vars.toFinset → Bool := fun v ↦
      have hx : dvars.idxOf v.1 < N' := by
        have hmem : v.1 ∈ dvars := CNF.mem_distinctVars.mpr (List.mem_toFinset.mp v.2)
        have := List.idxOf_lt_length_of_mem hmem
        dsimp only [N', V₀]; omega
      τ ⟨dvars.idxOf v.1, hx⟩
    (fun u ↦ τ ⟨V₀ + totalSegs + u.1, by have := u.2; dsimp only [N']; omega⟩,
     ⟨ρ, by
       rw [← hτ.2]
       refine CNF.eval_congr fun v hv ↦ ?_
       dsimp only [ρ]
       rw [CNF.extendAssignment_of_mem _ hv, dite_eq_left hv]⟩)
  let fromPair (q : (Fin U → Bool) × GoodBase) :
      {τ : Fin N' → Bool // evalDeclaredCNF φ' τ = true} :=
    ⟨buildAssign q.1 q.2.1, by
      apply (heval_iff _).mpr
      refine ⟨fun e he i hi ↦ ?_, ?_⟩
      · dsimp only
        rw [hbuild_wIdx q.1 q.2.1 e he i hi]
        have hv_vars : occs[e].lit.1 ∈ F.vars :=
          variable_mem_of_mem_occurrences (List.getElem_mem he)
        have hidx_lt : dvars.idxOf occs[e].lit.1 < V₀ :=
          List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hv_vars)
        dsimp only [buildAssign]
        rw [dite_eq_left hidx_lt, hvalVar_occ q.2.1 ⟨e, he⟩]
      · have hev_eq : F.eval (fun v ↦ if hv : v ∈ F.vars then
            have hx : dvars.idxOf v < N' := by
              have hmem : v ∈ dvars := CNF.mem_distinctVars.mpr hv
              have := List.idxOf_lt_length_of_mem hmem
              dsimp only [N', V₀]; omega
            buildAssign q.1 q.2.1 ⟨dvars.idxOf v, hx⟩ else false) =
            F.eval (F.extendAssignment q.2.1) := by
          refine CNF.eval_congr fun v hv ↦ ?_
          have hidx_lt : dvars.idxOf v < V₀ :=
            List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hv)
          rw [dite_eq_left hv, CNF.extendAssignment_of_mem _ hv]
          dsimp only [buildAssign, valVar]
          rw [dite_eq_left hidx_lt, dite_eq_left hidx_lt]
          exact congrArg q.2.1 (Subtype.ext (List.getElem_idxOf hidx_lt))
        exact hev_eq.trans q.2.2⟩
  refine Fintype.card_congr
    { toFun := toPair
      invFun := fromPair
      left_inv := fun ⟨τ, hτ⟩ ↦ by
        ext ⟨w, hw⟩
        dsimp only [fromPair, toPair, buildAssign]
        have hτ' := (heval_iff τ).mp hτ
        by_cases hw0 : w < V₀
        · dsimp only [valVar]
          rw [dite_eq_left hw0, dite_eq_left hw0]
          congr 1; ext; dsimp only
          have hidx_lt : dvars.idxOf dvars[w] < V₀ :=
            List.idxOf_lt_length_of_mem (List.getElem_mem hw0)
          exact (CNF.nodup_distinctVars F).getElem_inj_iff.mp (List.getElem_idxOf hidx_lt)
        · rw [dite_eq_right hw0]
          by_cases hws : w < V₀ + totalSegs
          · rw [dite_eq_left hws]
            set s := w - V₀
            have hs : s < totalSegs := by omega
            obtain ⟨he, i, hi, hs_eq⟩ := (hexists_ei s hs).choose_spec
            set e := (hexists_ei s hs).choose
            have hw_eq : w = V₀ + segOffset routes e + i := by omega
            have hw' : V₀ + segOffset routes e + i < N' := by rw [← hw_eq]; exact hw
            have hτ_eq : τ ⟨w, hw⟩ = τ ⟨V₀ + segOffset routes e + i, hw'⟩ :=
              congrArg τ (Fin.ext hw_eq)
            rw [hτ_eq]
            have hv_vars : occs[e].lit.1 ∈ F.vars :=
              variable_mem_of_mem_occurrences (List.getElem_mem he)
            rw [CNF.extendAssignment_of_mem _ hv_vars]
            exact (hτ'.1 e he i hi).symm
          · rw [dite_eq_right hws]
            congr 1; ext; dsimp only; omega
      right_inv := fun ⟨uAss, ⟨ρ, hρ⟩⟩ ↦ by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · ext u
          dsimp only [toPair, fromPair, buildAssign]
          have hnot0 : ¬ (V₀ + totalSegs + u.1 < V₀) := by omega
          have hnotS : ¬ (V₀ + totalSegs + u.1 < V₀ + totalSegs) := by omega
          rw [dite_eq_right hnot0, dite_eq_right hnotS]
          congr 1; ext; dsimp only; omega
        · ext ⟨v, hv⟩
          dsimp only [toPair, fromPair, buildAssign, valVar]
          have hv_vars : v ∈ F.vars := List.mem_toFinset.mp hv
          have hidx_lt : dvars.idxOf v < V₀ :=
            List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hv_vars)
          rw [dite_eq_left hidx_lt, dite_eq_left hidx_lt]
          congr 1; ext; exact List.getElem_idxOf hidx_lt }

end Papers.arxiv_2304_02524

end
