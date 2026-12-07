module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2310_18923.LabeledGraph

import Mathlib.GroupTheory.Coprod.Basic

/-!
# Stallings Graphs of Subgroups of `PSL(2, ℤ)`

Schreier and Stallings graphs of subgroups of `PSL(2, ℤ)` and the bijection between finitely
generated subgroups of `PSL(2, ℤ)` and finite `PSL(2, ℤ)`-reduced graphs (Section 2.1 of
Bassino, Nicaud, and Weil, `arXiv:2310.18923`).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups

private lemma genB_mul_mul : genB * genB * genB = 1 := by rw [← sq, ← pow_succ, genB_cube]

/-! ### 1. Right-Coset Schreier Graph -/

/-- Right cosets $H g$ of a subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$. -/
abbrev RightCoset (H : Subgroup PSL(2, ℤ)) : Type := Quotient (QuotientGroup.rightRel H)
/-- The base coset $H \cdot 1$ in `RightCoset H`. -/
def baseCoset (H : Subgroup PSL(2, ℤ)) : RightCoset H := Quotient.mk'' (1 : PSL(2, ℤ))
theorem baseCoset_def (H : Subgroup PSL(2, ℤ)) :
    baseCoset H = Quotient.mk'' (1 : PSL(2, ℤ)) := by rfl
/-- Right multiplication $(H g) \cdot x = H (g x)$ on right cosets. -/
def rightCosetMul (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) (x : PSL(2, ℤ)) : RightCoset H :=
  Quotient.liftOn' q (fun g ↦ Quotient.mk'' (g * x)) (fun _ _ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_inv_rev, mul_assoc] using h)
@[simp] theorem rightCosetMul_mk (H : Subgroup PSL(2, ℤ)) (g x : PSL(2, ℤ)) :
    rightCosetMul H (Quotient.mk'' g) x = Quotient.mk'' (g * x) := by rfl
@[simp] theorem rightCosetMul_one (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) :
    rightCosetMul H q 1 = q := by induction q using Quotient.inductionOn' with | h g => simp
@[simp] theorem rightCosetMul_mul (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) (x y : PSL(2, ℤ)) :
    rightCosetMul H (rightCosetMul H q x) y = rightCosetMul H q (x * y) := by
  induction q using Quotient.inductionOn' with | h g => simp [mul_assoc]
theorem mk_eq_baseCoset_iff (H : Subgroup PSL(2, ℤ)) (g : PSL(2, ℤ)) :
    (Quotient.mk'' g : RightCoset H) = baseCoset H ↔ g ∈ H := by
  rw [baseCoset_def, Quotient.eq'', QuotientGroup.rightRel_apply]; simp
theorem rightCosetMul_baseCoset_eq_iff (H : Subgroup PSL(2, ℤ)) (g : PSL(2, ℤ)) :
    rightCosetMul H (baseCoset H) g = baseCoset H ↔ g ∈ H := by
  rw [baseCoset_def, rightCosetMul_mk, one_mul, ← baseCoset_def, mk_eq_baseCoset_iff]
private lemma rightCosetMul_baseCoset (H : Subgroup PSL(2, ℤ)) (g : PSL(2, ℤ)) :
    rightCosetMul H (baseCoset H) g = Quotient.mk'' g := by
  rw [baseCoset_def, rightCosetMul_mk, one_mul]
private lemma rightCosetMul_eq_inv {H : Subgroup PSL(2, ℤ)} {q r : RightCoset H} {x : PSL(2, ℤ)}
    (h : rightCosetMul H q x = r) : rightCosetMul H r x⁻¹ = q := by
  rw [← h, rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one]

/-- The right-coset Schreier graph of a subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$. -/
def schreierGraph (H : Subgroup PSL(2, ℤ)) : PSLGraph (RightCoset H) where
  aEdge q := some (rightCosetMul H q genA)
  bEdge q := some (rightCosetMul H q genB)
  aEdge_symm := fun h ↦ by cases Option.some.inj h; simp [rightCosetMul_mul]
  bEdge_inj := fun h₁ h₂ ↦ by
    have h := rightCosetMul_eq_inv ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    rw [rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one] at h; exact h.symm
  bEdge_tri := fun h₁ h₂ ↦ by
    cases Option.some.inj h₁; cases Option.some.inj h₂; simp [rightCosetMul_mul, genB_mul_mul]

theorem schreierGraph_aEdge (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) :
    (schreierGraph H).aEdge q = some (rightCosetMul H q genA) := by rfl
theorem schreierGraph_bEdge (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) :
    (schreierGraph H).bEdge q = some (rightCosetMul H q genB) := by rfl
@[simp] theorem schreierGraph_step (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) (l : Letter) :
    (schreierGraph H).step q l = some (rightCosetMul H q (evalLetter l)) := by
  cases l with
  | a => rw [PSLGraph.step_a, schreierGraph_aEdge, evalLetter_a]
  | b => rw [PSLGraph.step_b, schreierGraph_bEdge, evalLetter_b]
  | bInv =>
    rw [PSLGraph.step_bInv_eq_some_iff, schreierGraph_bEdge, evalLetter_bInv,
      rightCosetMul_mul, inv_mul_cancel, rightCosetMul_one]
@[simp] theorem schreierGraph_walk (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) (w : List Letter) :
    (schreierGraph H).walk q w = some (rightCosetMul H q (evalWord w)) := by
  induction w generalizing q with
  | nil => simp
  | cons l t ih =>
    rw [PSLGraph.walk_cons, schreierGraph_step, Option.bind_some, ih, evalWord_cons,
      rightCosetMul_mul]
/-- A word $w$ labels a cycle at `baseCoset H` in `schreierGraph H` iff `evalWord w ∈ H`. -/
theorem schreierGraph_walk_baseCoset_iff (H : Subgroup PSL(2, ℤ)) (w : List Letter) :
    (schreierGraph H).walk (baseCoset H) w = some (baseCoset H) ↔ evalWord w ∈ H := by
  rw [schreierGraph_walk, Option.some.injEq, rightCosetMul_baseCoset_eq_iff]

/-! ### 2. Stallings Graph of a Subgroup -/

private lemma isGeodesic_append_iff {w₁ w₂ : List Letter} :
    IsGeodesic (w₁ ++ w₂) ↔ IsGeodesic w₁ ∧ IsGeodesic w₂ ∧
      ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, x.isA ≠ y.isA := by
  rw [isGeodesic_def, isGeodesic_def, isGeodesic_def]; exact List.isChain_append
private lemma isGeodesic_cons_iff {l : Letter} {t : List Letter} :
    IsGeodesic (l :: t) ↔ IsGeodesic t ∧ ∀ y ∈ t.head?, l.isA ≠ y.isA := by
  rw [show l :: t = [l] ++ t from rfl, isGeodesic_append_iff]; simp [isGeodesic_singleton]
private lemma isGeodesic_snoc_iff {w : List Letter} {l : Letter} :
    IsGeodesic (w ++ [l]) ↔ IsGeodesic w ∧ ∀ x ∈ w.getLast?, x.isA ≠ l.isA := by
  rw [isGeodesic_append_iff]; simp [isGeodesic_singleton]
private lemma walk_snoc {V : Type*} (Γ : PSLGraph V) {u x v : V} {w : List Letter} {l : Letter}
    (hw : Γ.walk u w = some x) (hs : Γ.step x l = some v) : Γ.walk u (w ++ [l]) = some v := by
  rw [PSLGraph.walk_append, hw, Option.bind_some, PSLGraph.walk_cons, hs, Option.bind_some,
    PSLGraph.walk_nil]
private lemma list_eq_snoc_of_reverse {α : Type*} {w r : List α} {l : α}
    (h : w.reverse = l :: r) : w = r.reverse ++ [l] := by simpa using congr_arg List.reverse h
private lemma mem_getLast?_snoc {α : Type*} {w : List α} {x y : α}
    (h : x ∈ (w ++ [y]).getLast?) : x = y := by
  simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y []), List.getLast?_singleton,
    Option.mem_def, Option.some.injEq] using h.symm
private lemma mem_head?_cons {α : Type*} {w : List α} {x y : α}
    (h : x ∈ (y :: w).head?) : x = y := by
  simpa only [List.head?_cons, Option.mem_def, Option.some.injEq] using h.symm
private lemma mem_getLast?_invWord {w : List Letter} {x : Letter}
    (h : x ∈ (invWord w).getLast?) : x.inv ∈ w.head? := by
  cases w with
  | nil => simp at h
  | cons l t => rw [invWord_cons] at h; rw [mem_getLast?_snoc h, Letter.inv_inv]; simp
private lemma mem_head?_invWord {w : List Letter} {y : Letter}
    (h : y ∈ (invWord w).head?) : y.inv ∈ w.getLast? := by
  cases hrev : w.reverse with
  | nil => rw [List.reverse_eq_nil_iff.mp hrev] at h; simp at h
  | cons l r =>
    have hw := list_eq_snoc_of_reverse hrev
    rw [hw, invWord_append, invWord_cons, invWord_nil, List.nil_append, List.singleton_append] at h
    rw [hw, mem_head?_cons h, Letter.inv_inv]; simp
private lemma isA_ne_of_rev_cons_cons {w r : List Letter} {l l' : Letter}
    (hg : IsGeodesic w) (hrev : w.reverse = l :: l' :: r) : l'.isA ≠ l.isA := by
  have hw : w = r.reverse ++ [l', l] := by
    simpa [List.append_assoc] using list_eq_snoc_of_reverse hrev
  exact (isGeodesic_cons_cons.mp (isGeodesic_append_iff.mp (hw ▸ hg)).2.1).1
private lemma walk_adj {V : Type*} (Γ : PSLGraph V) {u v : V} {w : List Letter}
    (h : Γ.walk u w = some v) : Relation.ReflTransGen Γ.Adj u v := by
  induction w generalizing u v with
  | nil => simp only [PSLGraph.walk_nil, Option.some.injEq] at h; subst h; exact .refl
  | cons l t ih =>
    rw [PSLGraph.walk_cons] at h; rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
    refine Relation.ReflTransGen.head ?_ (ih ht); rw [PSLGraph.adj_def]
    cases l with
    | a => exact Or.inl (by rwa [← PSLGraph.step_a])
    | b => exact Or.inr (Or.inl (by rwa [← PSLGraph.step_b]))
    | bInv => exact Or.inr (Or.inr ((Γ.step_bInv_eq_some_iff u x).mp hs))

private noncomputable def cosetSubgraph (H : Subgroup PSL(2, ℤ)) (U P Q : RightCoset H → Prop)
    (hP : ∀ {q}, P q → U (rightCosetMul H q genA) ∧ P (rightCosetMul H q genA))
    (hQ : ∀ {q}, Q q → U (rightCosetMul H q genB))
    (hQt : ∀ {q}, Q q → Q (rightCosetMul H q genB) →
      Q (rightCosetMul H (rightCosetMul H q genB) genB)) : PSLGraph { q // U q } := by
  classical exact
    { aEdge := fun v ↦ if h : P v.1 then some ⟨rightCosetMul H v.1 genA, (hP h).1⟩ else none
      bEdge := fun v ↦ if h : Q v.1 then some ⟨rightCosetMul H v.1 genB, hQ h⟩ else none
      aEdge_symm := fun h ↦ by
        split_ifs at h with hu; cases Option.some.inj h; simp only [(hP hu).2, ↓reduceDIte]
        exact congr_arg some (Subtype.ext (by simp [rightCosetMul_mul]))
      bEdge_inj := fun h₁ h₂ ↦ by
        split_ifs at h₁ with hb₁; split_ifs at h₂ with hb₂
        have h := rightCosetMul_eq_inv
          (congr_arg Subtype.val ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
        rw [rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one] at h; exact Subtype.ext h.symm
      bEdge_tri := fun h₁ h₂ ↦ by
        split_ifs at h₁ with hb₁; cases Option.some.inj h₁
        split_ifs at h₂ with hb₂; cases Option.some.inj h₂
        simp only [hQt hb₁ hb₂, ↓reduceDIte]
        exact congr_arg some (Subtype.ext (by
          change rightCosetMul H (rightCosetMul H (rightCosetMul H _ genB) genB) genB = _
          rw [rightCosetMul_mul, rightCosetMul_mul, ← mul_assoc, genB_mul_mul,
            rightCosetMul_one])) }
private lemma cosetSubgraph_aEdge_iff {H : Subgroup PSL(2, ℤ)} {U P Q : RightCoset H → Prop}
    {hP hQ hQt} (u v : { q // U q }) :
    (cosetSubgraph H U P Q hP hQ hQt).aEdge u = some v ↔
      P u.1 ∧ v.1 = rightCosetMul H u.1 genA := by
  classical dsimp [cosetSubgraph]; split_ifs with h
  · exact ⟨fun hv ↦ ⟨h, congr_arg Subtype.val (Option.some.inj hv).symm⟩,
      fun ⟨_, hv⟩ ↦ congr_arg some (Subtype.ext hv.symm)⟩
  · exact ⟨fun hv ↦ by simp at hv, fun ⟨hu, _⟩ ↦ absurd hu h⟩
private lemma cosetSubgraph_bEdge_iff {H : Subgroup PSL(2, ℤ)} {U P Q : RightCoset H → Prop}
    {hP hQ hQt} (u v : { q // U q }) :
    (cosetSubgraph H U P Q hP hQ hQt).bEdge u = some v ↔
      Q u.1 ∧ v.1 = rightCosetMul H u.1 genB := by
  classical dsimp [cosetSubgraph]; split_ifs with h
  · exact ⟨fun hv ↦ ⟨h, congr_arg Subtype.val (Option.some.inj hv).symm⟩,
      fun ⟨_, hv⟩ ↦ congr_arg some (Subtype.ext hv.symm)⟩
  · exact ⟨fun hv ↦ by simp at hv, fun ⟨hu, _⟩ ↦ absurd hu h⟩
private lemma cosetSubgraph_walk_val {H : Subgroup PSL(2, ℤ)} {U P Q : RightCoset H → Prop}
    {hP hQ hQt} {u v : { q // U q }} {w : List Letter}
    (h : (cosetSubgraph H U P Q hP hQ hQt).walk u w = some v) :
    v.1 = rightCosetMul H u.1 (evalWord w) := by
  induction w generalizing u v with
  | nil => simp only [PSLGraph.walk_nil, Option.some.injEq] at h; subst h; simp
  | cons l t ih =>
    rw [PSLGraph.walk_cons] at h; rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
    have hx : x.1 = rightCosetMul H u.1 (evalLetter l) := by
      cases l with
      | a =>
        rw [PSLGraph.step_a] at hs; rw [evalLetter_a]; exact ((cosetSubgraph_aEdge_iff u x).mp hs).2
      | b =>
        rw [PSLGraph.step_b] at hs; rw [evalLetter_b]; exact ((cosetSubgraph_bEdge_iff u x).mp hs).2
      | bInv =>
        rw [evalLetter_bInv]; exact (rightCosetMul_eq_inv ((cosetSubgraph_bEdge_iff x u).mp
          ((PSLGraph.step_bInv_eq_some_iff _ u x).mp hs)).2.symm).symm
    rw [ih ht, hx, evalWord_cons, rightCosetMul_mul]

private def IsGeodCycle (H : Subgroup PSL(2, ℤ)) (w : List Letter) : Prop :=
  IsGeodesic w ∧ evalWord w ∈ H
/-- Whether a right coset `q` lies on some geodesic cycle at `baseCoset H`. -/
def OnGeodCycleVert (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) : Prop :=
  ∃ w₁ w₂ : List Letter, IsGeodesic (w₁ ++ w₂) ∧ evalWord (w₁ ++ w₂) ∈ H ∧
    rightCosetMul H (baseCoset H) (evalWord w₁) = q
private def OnGeodCycleA (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) : Prop :=
  ∃ w₁ w₂ : List Letter, IsGeodCycle H (w₁ ++ .a :: w₂) ∧
    rightCosetMul H (baseCoset H) (evalWord w₁) = q
private def OnGeodCycleB (H : Subgroup PSL(2, ℤ)) (q : RightCoset H) : Prop :=
  ∃ w₁ w₂ : List Letter,
    (IsGeodCycle H (w₁ ++ .b :: w₂) ∧ rightCosetMul H (baseCoset H) (evalWord w₁) = q) ∨
    (IsGeodCycle H (w₁ ++ .bInv :: w₂) ∧
      rightCosetMul H (baseCoset H) (evalWord w₁) = rightCosetMul H q genB)

private lemma onGeodCycleA_symm (H : Subgroup PSL(2, ℤ)) {q : RightCoset H}
    (h : OnGeodCycleA H q) : OnGeodCycleA H (rightCosetMul H q genA) := by
  rcases h with ⟨w₁, w₂, ⟨hg, hm⟩, hq⟩
  refine ⟨invWord w₂, invWord w₁,
    ⟨by simpa [invWord_append, invWord_cons, List.append_assoc] using hg.invWord, by
      have : evalWord (invWord (w₁ ++ .a :: w₂)) ∈ H := by rw [evalWord_invWord]; exact H.inv_mem hm
      simpa [invWord_append, invWord_cons, List.append_assoc] using this⟩, ?_⟩
  have hcy := (rightCosetMul_baseCoset_eq_iff H _).mpr hm
  rw [evalWord_append, evalWord_cons, evalLetter_a, ← rightCosetMul_mul, ← rightCosetMul_mul, hq]
    at hcy
  rw [evalWord_invWord, rightCosetMul_eq_inv hcy]

private lemma onGeodCycleB_tri (H : Subgroup PSL(2, ℤ)) {q : RightCoset H}
    (h1 : OnGeodCycleB H q) (h2 : OnGeodCycleB H (rightCosetMul H q genB)) :
    OnGeodCycleB H (rightCosetMul H (rightCosetMul H q genB) genB) := by
  have hL : ∃ p, IsGeodesic p ∧ rightCosetMul H (baseCoset H) (evalWord p) = q ∧
      ∀ x ∈ p.getLast?, x.isA = true := by
    rcases h1 with ⟨w₁, w₂, ⟨⟨hg, hm⟩, hq⟩ | ⟨⟨hg, hm⟩, hq⟩⟩
    · exact ⟨w₁, (isGeodesic_append_iff.mp hg).1, hq, fun x hx ↦ by
        have := (isGeodesic_append_iff.mp hg).2.2 x hx .b (by simp); cases x <;> simp_all⟩
    · have hcy := (rightCosetMul_baseCoset_eq_iff H _).mpr hm
      rw [evalWord_append, evalWord_cons, evalLetter_bInv, ← rightCosetMul_mul, hq,
        ← rightCosetMul_mul, rightCosetMul_mul _ q, mul_inv_cancel, rightCosetMul_one] at hcy
      exact ⟨invWord w₂, (isGeodesic_cons_iff.mp (isGeodesic_append_iff.mp hg).2.1).1.invWord,
        by rw [evalWord_invWord, rightCosetMul_eq_inv hcy], fun x hx ↦ by
          have := (isGeodesic_cons_iff.mp (isGeodesic_append_iff.mp hg).2.1).2 x.inv
            (mem_getLast?_invWord hx); cases x <;> simp_all⟩
  have hR : ∃ s, IsGeodesic s ∧
      rightCosetMul H (rightCosetMul H (rightCosetMul H q genB) genB) (evalWord s) = baseCoset H ∧
      ∀ y ∈ s.head?, y.isA = true := by
    rcases h2 with ⟨w₁, w₂, ⟨⟨hg, hm⟩, hq⟩ | ⟨⟨hg, hm⟩, hq⟩⟩
    · have hcy := (rightCosetMul_baseCoset_eq_iff H _).mpr hm
      rw [evalWord_append, evalWord_cons, evalLetter_b, ← rightCosetMul_mul,
        ← rightCosetMul_mul, hq] at hcy
      exact ⟨w₂, (isGeodesic_cons_iff.mp (isGeodesic_append_iff.mp hg).2.1).1, hcy, fun y hy ↦ by
        have := (isGeodesic_cons_iff.mp (isGeodesic_append_iff.mp hg).2.1).2 y hy
        cases y <;> simp_all⟩
    · exact ⟨invWord w₁, (isGeodesic_append_iff.mp hg).1.invWord,
        by rw [← hq, rightCosetMul_mul, evalWord_invWord, mul_inv_cancel, rightCosetMul_one],
        fun y hy ↦ by
          have := (isGeodesic_append_iff.mp hg).2.2 y.inv (mem_head?_invWord hy) .bInv (by simp)
          cases y <;> simp_all⟩
  rcases hL with ⟨p, hgp, hqp, hpl⟩; rcases hR with ⟨s, hgs, hqs, hsh⟩
  refine ⟨p, s, Or.inr ⟨⟨isGeodesic_append_iff.mpr ⟨hgp, isGeodesic_cons_iff.mpr
    ⟨hgs, fun y hy ↦ by rw [hsh y hy]; simp⟩,
    fun x hx y hy ↦ by rw [mem_head?_cons hy, hpl x hx]; simp⟩, ?_⟩, ?_⟩⟩
  · rw [← rightCosetMul_baseCoset_eq_iff, evalWord_append, evalWord_cons, evalLetter_bInv,
      ← rightCosetMul_mul, ← rightCosetMul_mul, hqp, genB_inv, sq, ← rightCosetMul_mul]; exact hqs
  · rw [hqp, rightCosetMul_mul, rightCosetMul_mul, ← mul_assoc, genB_mul_mul, rightCosetMul_one]

/-- Vertex set of the Stallings graph of a subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$. -/
abbrev StallingsVert (H : Subgroup PSL(2, ℤ)) : Type := { q : RightCoset H // OnGeodCycleVert H q }
/-- Base vertex (root) of the Stallings graph of $H$. -/
def stallingsRoot (H : Subgroup PSL(2, ℤ)) : StallingsVert H :=
  ⟨baseCoset H, ⟨[], [], isGeodesic_nil, by simp, by simp⟩⟩
theorem stallingsRoot_val (H : Subgroup PSL(2, ℤ)) : (stallingsRoot H).1 = baseCoset H := by rfl

/-- The Stallings graph $\Gamma(H)$ of a subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$ (Section 2.1):
the subgraph of `schreierGraph H` spanned by the geodesic cycles at `baseCoset H`. -/
noncomputable def stallingsGraph (H : Subgroup PSL(2, ℤ)) : PSLGraph (StallingsVert H) :=
  cosetSubgraph H (OnGeodCycleVert H) (OnGeodCycleA H) (OnGeodCycleB H)
    (fun h ↦ ⟨by rcases onGeodCycleA_symm H h with ⟨w₁, w₂, ⟨hg, hm⟩, hq⟩
                 exact ⟨w₁, .a :: w₂, hg, hm, hq⟩, onGeodCycleA_symm H h⟩)
    (fun ⟨w₁, w₂, h⟩ ↦ by
      rcases h with ⟨⟨hg, hm⟩, hq⟩ | ⟨⟨hg, hm⟩, hq⟩
      · exact ⟨w₁ ++ [.b], w₂, by simpa [List.append_assoc] using hg,
          by simpa [List.append_assoc] using hm,
          by rw [evalWord_append, ← rightCosetMul_mul, hq]; simp⟩
      · exact ⟨w₁, .bInv :: w₂, hg, hm, hq⟩)
    (onGeodCycleB_tri H)

private lemma stallingsGraph_step_of_geodCycle (H : Subgroup PSL(2, ℤ))
    {p r : List Letter} {l : Letter} (hc : IsGeodCycle H (p ++ l :: r)) :
    (stallingsGraph H).step ⟨rightCosetMul H (baseCoset H) (evalWord p),
      ⟨p, l :: r, hc.1, hc.2, rfl⟩⟩ l =
      some ⟨rightCosetMul H (baseCoset H) (evalWord (p ++ [l])),
        ⟨p ++ [l], r, by simpa [List.append_assoc] using hc.1,
          by simpa [List.append_assoc] using hc.2, rfl⟩⟩ := by
  cases l with
  | a => rw [PSLGraph.step_a, stallingsGraph, cosetSubgraph_aEdge_iff]
         exact ⟨⟨p, r, hc, rfl⟩, by simp [evalWord_append, rightCosetMul_mul]⟩
  | b => rw [PSLGraph.step_b, stallingsGraph, cosetSubgraph_bEdge_iff]
         exact ⟨⟨p, r, Or.inl ⟨hc, rfl⟩⟩, by simp [evalWord_append, rightCosetMul_mul]⟩
  | bInv =>
    rw [PSLGraph.step_bInv_eq_some_iff, stallingsGraph, cosetSubgraph_bEdge_iff]
    have hm : rightCosetMul H (rightCosetMul H (baseCoset H) (evalWord (p ++ [.bInv]))) genB =
        rightCosetMul H (baseCoset H) (evalWord p) := by
      rw [evalWord_append, evalWord_cons, evalWord_nil, mul_one, evalLetter_bInv,
        rightCosetMul_mul, mul_assoc, inv_mul_cancel, mul_one]
    exact ⟨⟨p, r, Or.inr ⟨hc, hm.symm⟩⟩, hm.symm⟩
private lemma stallingsGraph_walk_of_geodCycle (H : Subgroup PSL(2, ℤ))
    {w₁ w₂ : List Letter} (hc : IsGeodCycle H (w₁ ++ w₂)) :
    (stallingsGraph H).walk (stallingsRoot H) w₁ =
      some ⟨rightCosetMul H (baseCoset H) (evalWord w₁), ⟨w₁, w₂, hc.1, hc.2, rfl⟩⟩ := by
  suffices h : ∀ (q p r : List Letter) (hc' : IsGeodCycle H (p ++ q ++ r)),
      (stallingsGraph H).walk ⟨rightCosetMul H (baseCoset H) (evalWord p),
        ⟨p, q ++ r, by simpa [List.append_assoc] using hc'.1,
          by simpa [List.append_assoc] using hc'.2, rfl⟩⟩ q =
      some ⟨rightCosetMul H (baseCoset H) (evalWord (p ++ q)), ⟨p ++ q, r, hc'.1, hc'.2, rfl⟩⟩ by
    simpa [stallingsRoot] using h w₁ [] w₂ (by simpa using hc)
  intro q; induction q with
  | nil => intro _ _ _; rw [PSLGraph.walk_nil]; exact congr_arg some (Subtype.ext (by simp))
  | cons l t ih =>
    intro p r hcr; rw [PSLGraph.walk_cons, stallingsGraph_step_of_geodCycle H (p := p) (r := t ++ r)
      (by simpa [List.append_assoc] using hcr), Option.bind_some]
    simpa [List.append_assoc] using ih (p ++ [l]) r (by simpa [List.append_assoc] using hcr)

/-- Membership in $H$ is equivalent to the geodesic representative labeling a cycle at
`stallingsRoot H` in `stallingsGraph H`. -/
theorem mem_iff_walk_stallingsGraph (H : Subgroup PSL(2, ℤ)) (g : PSL(2, ℤ)) :
    g ∈ H ↔
      (stallingsGraph H).walk (stallingsRoot H) (geodesicEquiv g).1 = some (stallingsRoot H) := by
  refine ⟨fun hg ↦ ?_, fun hw ↦ ?_⟩
  · have hc : IsGeodCycle H ((geodesicEquiv g).1 ++ []) := by
      rw [List.append_nil]; exact ⟨(geodesicEquiv g).2, by simpa using hg⟩
    rw [stallingsGraph_walk_of_geodCycle H hc]; refine congr_arg some (Subtype.ext ?_)
    change rightCosetMul H (baseCoset H) (evalWord (geodesicEquiv g).1) = baseCoset H
    rw [evalWord_geodesicEquiv, rightCosetMul_baseCoset_eq_iff]; exact hg
  · have hv := cosetSubgraph_walk_val hw; rw [stallingsRoot_val, evalWord_geodesicEquiv] at hv
    exact (rightCosetMul_baseCoset_eq_iff H g).mp hv.symm

/-- The Stallings graph of any subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$ is
`PSL(2, ℤ)`-reduced with respect to `stallingsRoot H`. -/
theorem stallingsGraph_isReduced (H : Subgroup PSL(2, ℤ)) :
    (stallingsGraph H).IsReduced (stallingsRoot H) := by
  rw [PSLGraph.isReduced_iff, PSLGraph.isConnected_iff]
  have hreach : ∀ v : StallingsVert H,
      Relation.ReflTransGen (stallingsGraph H).Adj (stallingsRoot H) v := by
    rintro ⟨_, w₁, w₂, hg, hm, rfl⟩; exact walk_adj _ (stallingsGraph_walk_of_geodCycle H ⟨hg, hm⟩)
  refine ⟨⟨⟨stallingsRoot H⟩, fun u v ↦ Relation.ReflTransGen.trans (by
    induction hreach u with
    | refl => exact .refl | @tail _ _ _ hbc ih => exact .head hbc.symm ih) (hreach v)⟩,
    fun ⟨q, w₁, w₂, hg, hm, hq⟩ hne ↦ ?_⟩
  have hc : IsGeodCycle H (w₁ ++ w₂) := ⟨hg, hm⟩
  let v0 : StallingsVert H := ⟨q, w₁, w₂, hg, hm, hq⟩
  have hv0 : v0 = ⟨rightCosetMul H (baseCoset H) (evalWord w₁), ⟨w₁, w₂, hg, hm, rfl⟩⟩ :=
    Subtype.ext hq.symm
  have hw₁_ne : w₁ ≠ [] := fun h0 ↦ hne <| Subtype.ext <| by
    change q = (stallingsRoot H).1
    rw [← hq, h0, evalWord_nil, rightCosetMul_one, stallingsRoot_val]
  have hw₂_ne : w₂ ≠ [] := fun h0 ↦ hne <| Subtype.ext <| by
    change q = (stallingsRoot H).1; rw [h0, List.append_nil] at hm
    rw [← hq, stallingsRoot_val, rightCosetMul_baseCoset_eq_iff]; exact hm
  obtain ⟨l₂, t₂, rfl⟩ := List.exists_cons_of_ne_nil hw₂_ne
  obtain ⟨r₁, l₁, rfl⟩ : ∃ r₁ l₁, w₁ = r₁ ++ [l₁] := by
    cases hrev : w₁.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw₁_ne
    | cons l r => exact ⟨r.reverse, l, list_eq_snoc_of_reverse hrev⟩
  have hprev : ((stallingsGraph H).step v0 l₁.inv).isSome := by
    have hs := stallingsGraph_step_of_geodCycle H (p := r₁) (r := l₂ :: t₂) (l := l₁)
      (by simpa [List.append_assoc] using hc)
    rw [(stallingsGraph H).step_eq_some_inv (hv0 ▸ hs)]; rfl
  have hnext : ((stallingsGraph H).step v0 l₂).isSome := by
    rw [hv0, stallingsGraph_step_of_geodCycle H hc]; rfl
  have hinc : ∀ {l : Letter}, ((stallingsGraph H).step v0 l).isSome →
      (l.isA = true → (stallingsGraph H).HasA v0) ∧
      (l.isA = false → (stallingsGraph H).HasB v0) := fun {l} hs ↦ by
    cases l with
    | a => exact ⟨fun _ ↦ by rw [PSLGraph.hasA_iff, ← PSLGraph.step_a]; exact hs, by simp⟩
    | b =>
      exact ⟨by simp, fun _ ↦ by rw [PSLGraph.hasB_iff]; left; rw [← PSLGraph.step_b]; exact hs⟩
    | bInv =>
      refine ⟨by simp, fun _ ↦ ?_⟩; rcases Option.isSome_iff_exists.mp hs with ⟨u, hsp⟩
      exact (PSLGraph.hasB_iff _ _).mpr
        (Or.inr ⟨u, ((stallingsGraph H).step_bInv_eq_some_iff v0 u).mp hsp⟩)
  have hdiff : l₁.isA ≠ l₂.isA := (isGeodesic_append_iff.mp hg).2.2 l₁ (by simp) l₂ (by simp)
  cases hl1 : l₁.isA <;> cases hl2 : l₂.isA
  · exact absurd (hl1.trans hl2.symm) hdiff
  · exact ⟨(hinc hnext).1 hl2, (hinc hprev).2 (by rw [Letter.isA_inv, hl1])⟩
  · exact ⟨(hinc hprev).1 (by rw [Letter.isA_inv, hl1]), (hinc hnext).2 hl2⟩
  · exact absurd (hl1.trans hl2.symm) hdiff

/-! ### 3. Free-Tree Completion and Accepted Subgroup of a `PSL`-Reduced Graph -/

private def IsCanonTreeTail {V : Type*} (Γ : PSLGraph V) (v : V) (w : List Letter) : Prop :=
  IsGeodesic w ∧ (∀ l t, w = l :: t → Γ.step v l = none) ∧
    (∀ t, w = .bInv :: t → Γ.step v .b = none)
private abbrev CanonTreeVert {V : Type*} (Γ : PSLGraph V) : Type _ :=
  { p : V × List Letter // IsCanonTreeTail Γ p.1 p.2 }
private lemma isCanonTreeTail_nil {V : Type*} (Γ : PSLGraph V) (v : V) : IsCanonTreeTail Γ v [] :=
  ⟨isGeodesic_nil, fun _ _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
private lemma isCanonTreeTail_pop {V : Type*} (Γ : PSLGraph V) {v : V} {w : List Letter}
    {l : Letter} (h : IsCanonTreeTail Γ v (w ++ [l])) : IsCanonTreeTail Γ v w :=
  ⟨(isGeodesic_snoc_iff.mp h.1).1,
    fun l' t' hw ↦ h.2.1 l' (t' ++ [l]) (by rw [hw, List.cons_append]),
    fun t' hw ↦ h.2.2 (t' ++ [l]) (by rw [hw, List.cons_append])⟩
private lemma isCanonTreeTail_snoc {V : Type*} (Γ : PSLGraph V) {v : V} {w : List Letter}
    {l : Letter} (hw : IsCanonTreeTail Γ v w) (hgeod : IsGeodesic (w ++ [l]))
    (hnone : w = [] → Γ.step v l = none) (hcanon : w = [] → l = .bInv → Γ.step v .b = none) :
    IsCanonTreeTail Γ v (w ++ [l]) :=
  ⟨hgeod, fun l' t' heq ↦ by
      cases w with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; rw [← heq.1]; exact hnone rfl
      | cons _ t =>
        simp only [List.cons_append, List.cons.injEq] at heq; exact hw.2.1 l' t (by rw [heq.1]),
    fun t' heq ↦ by
      cases w with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact hcanon rfl heq.1
      | cons _ t =>
        simp only [List.cons_append, List.cons.injEq] at heq; exact hw.2.2 t (by rw [heq.1])⟩

private noncomputable def canonActAVal {V : Type*} (Γ : PSLGraph V) (p : V × List Letter) :
    V × List Letter :=
  match p.2.reverse with
  | [] => match Γ.step p.1 .a with | some u => (u, []) | none => (p.1, [.a])
  | .a :: r => (p.1, r.reverse)
  | .b :: _ | .bInv :: _ => (p.1, p.2 ++ [.a])
private noncomputable def canonActBVal {V : Type*} (Γ : PSLGraph V) (p : V × List Letter) :
    V × List Letter :=
  match p.2.reverse with
  | [] => match Γ.step p.1 .b with | some u => (u, []) | none => (p.1, [.b])
  | .a :: _ => (p.1, p.2 ++ [.b])
  | .bInv :: r => (p.1, r.reverse)
  | .b :: [] => match Γ.step p.1 .bInv with | some u => (u, []) | none => (p.1, [.bInv])
  | .b :: l' :: r' => (p.1, (l' :: r').reverse ++ [.bInv])

private lemma canonActAVal_isTail {V : Type*} (Γ : PSLGraph V) {v : V} {w : List Letter}
    (hx : IsCanonTreeTail Γ v w) :
    IsCanonTreeTail Γ (canonActAVal Γ (v, w)).1 (canonActAVal Γ (v, w)).2 := by
  unfold canonActAVal; dsimp only; cases hrev : w.reverse with
  | nil =>
    cases ha : Γ.step v .a with
    | some u => exact isCanonTreeTail_nil Γ u
    | none => exact ⟨isGeodesic_singleton _, fun _ _ h ↦ by
        simp only [List.cons.injEq] at h; rw [← h.1]; exact ha, fun _ h ↦ by simp at h⟩
  | cons l r =>
    have hw := list_eq_snoc_of_reverse hrev; cases l with
    | a => exact isCanonTreeTail_pop Γ (hw ▸ hx)
    | b | bInv =>
      exact isCanonTreeTail_snoc Γ hx (isGeodesic_snoc_iff.mpr
        ⟨hx.1, fun c hc ↦ by rw [hw] at hc; rw [mem_getLast?_snoc hc]; simp⟩)
        (fun h0 ↦ by simp [h0] at hrev) (fun _ h ↦ by simp at h)

private lemma canonActBVal_isTail {V : Type*} (Γ : PSLGraph V) {v : V} {w : List Letter}
    (hx : IsCanonTreeTail Γ v w) :
    IsCanonTreeTail Γ (canonActBVal Γ (v, w)).1 (canonActBVal Γ (v, w)).2 := by
  unfold canonActBVal; dsimp only; cases hrev : w.reverse with
  | nil =>
    cases hb : Γ.step v .b with
    | some u => exact isCanonTreeTail_nil Γ u
    | none => exact ⟨isGeodesic_singleton _, fun _ _ h ↦ by
        simp only [List.cons.injEq] at h; rw [← h.1]; exact hb, fun _ h ↦ by simp at h⟩
  | cons l r =>
    have hw := list_eq_snoc_of_reverse hrev; cases l with
    | a =>
      exact isCanonTreeTail_snoc Γ hx (isGeodesic_snoc_iff.mpr
        ⟨hx.1, fun c hc ↦ by rw [hw] at hc; rw [mem_getLast?_snoc hc]; simp⟩)
        (fun h0 ↦ by simp [h0] at hrev) (fun _ h ↦ by simp at h)
    | bInv => exact isCanonTreeTail_pop Γ (hw ▸ hx)
    | b =>
      cases r with
      | nil =>
        have hw' : w = [.b] := by simpa using hw
        cases hbi : Γ.step v .bInv with
        | some u => exact isCanonTreeTail_nil Γ u
        | none => exact ⟨isGeodesic_singleton _, fun _ _ h ↦ by
            simp only [List.cons.injEq] at h; rw [← h.1]; exact hbi, fun _ _ ↦ hx.2.1 .b [] hw'⟩
      | cons l' r' =>
        have hx' : IsCanonTreeTail Γ v ((l' :: r').reverse ++ [.b]) := hw ▸ hx
        have h1 := isGeodesic_snoc_iff.mp hx'.1
        exact isCanonTreeTail_snoc Γ (isCanonTreeTail_pop Γ hx')
          (isGeodesic_snoc_iff.mpr ⟨h1.1, fun c hc ↦ by simpa using h1.2 c hc⟩) (by simp) (by simp)

private noncomputable def canonActA {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    CanonTreeVert Γ := ⟨canonActAVal Γ x.1, canonActAVal_isTail Γ x.2⟩
private noncomputable def canonActB {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    CanonTreeVert Γ := ⟨canonActBVal Γ x.1, canonActBVal_isTail Γ x.2⟩

private lemma canonActA_involutive {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    canonActA Γ (canonActA Γ x) = x := by
  rcases x with ⟨⟨v, w⟩, hx⟩; apply Subtype.ext
  change canonActAVal Γ (canonActAVal Γ (v, w)) = (v, w); unfold canonActAVal
  cases hrev : w.reverse with
  | nil =>
    have hw := List.reverse_eq_nil_iff.mp hrev; subst hw
    cases ha : Γ.step v .a with
    | some u => have h2 := Γ.step_eq_some_inv ha; rw [Letter.inv_a] at h2; simp [h2]
    | none => simp
  | cons l r =>
    have hw := list_eq_snoc_of_reverse hrev; cases l with
    | a =>
      dsimp only; cases r with
      | nil =>
        have hw' : w = [.a] := by simpa using hw
        simp [hx.2.1 .a [] hw', hw']
      | cons l' r' =>
        have := isA_ne_of_rev_cons_cons hx.1 hrev
        rcases (by cases l' <;> simp_all : l' = .b ∨ l' = .bInv) with rfl | rfl <;>
          simp [List.reverse_reverse, hw]
    | b | bInv => simp [List.reverse_append]

private lemma canonActB_cube {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    canonActB Γ (canonActB Γ (canonActB Γ x)) = x := by
  rcases x with ⟨⟨v, w⟩, hx⟩; apply Subtype.ext
  change canonActBVal Γ (canonActBVal Γ (canonActBVal Γ (v, w))) = (v, w); unfold canonActBVal
  cases hrev : w.reverse with
  | nil =>
    have hw := List.reverse_eq_nil_iff.mp hrev; subst hw
    cases hb1 : Γ.step v .b with
    | some u =>
      cases hb2 : Γ.step u .b with
      | some z =>
        have htri : Γ.step z .b = some v := by
          rw [PSLGraph.step_b] at hb1 hb2 ⊢; exact Γ.bEdge_tri hb1 hb2
        simp [htri]
      | none => have hbi := Γ.step_eq_some_inv hb1; rw [Letter.inv_b] at hbi; simp [hbi]
    | none =>
      cases hbi : Γ.step v .bInv with
      | some u => have huv := Γ.step_eq_some_inv hbi; rw [Letter.inv_bInv] at huv; simp [huv]
      | none => simp
  | cons l r =>
    have hw := list_eq_snoc_of_reverse hrev; cases l with
    | a => simp [hw]
    | b =>
      cases r with
      | nil =>
        have hw' : w = [.b] := by simpa using hw
        have hb := hx.2.1 .b [] hw'
        cases hbi : Γ.step v .bInv with
        | some u =>
          have huv := Γ.step_eq_some_inv hbi; rw [Letter.inv_bInv] at huv; simp [huv, hb, hw']
        | none => simp [hb, hw']
      | cons l' r' =>
        have := isA_ne_of_rev_cons_cons hx.1 hrev
        have hl' : l' = .a := by cases l' <;> simp_all
        subst hl'; simp [List.reverse_reverse, hw]
    | bInv =>
      cases r with
      | nil =>
        have hw' : w = [.bInv] := by simpa using hw
        simp [hx.2.2 [] hw', hx.2.1 .bInv [] hw', hw']
      | cons l' r' =>
        have := isA_ne_of_rev_cons_cons hx.1 hrev
        have hl' : l' = .a := by cases l' <;> simp_all
        subst hl'; simp [List.reverse_reverse, hw]

private noncomputable def treeActionHom {V : Type*} (Γ : PSLGraph V) :
    PSL(2, ℤ) →* (Equiv.Perm (CanonTreeVert Γ))ᵐᵒᵖ :=
  let pA : Equiv.Perm (CanonTreeVert Γ) :=
    ⟨canonActA Γ, canonActA Γ, canonActA_involutive Γ, canonActA_involutive Γ⟩
  let pB : Equiv.Perm (CanonTreeVert Γ) :=
    ⟨canonActB Γ, fun x ↦ canonActB Γ (canonActB Γ x), canonActB_cube Γ, canonActB_cube Γ⟩
  let fA := ModularGroup.cyclicZModHom 2 (MulOpposite.op pA) (by
    rw [← MulOpposite.op_pow]; change MulOpposite.op (pA ^ 2) = 1
    rw [show pA ^ 2 = 1 from Equiv.ext (canonActA_involutive Γ)]; rfl)
  let fB := ModularGroup.cyclicZModHom 3 (MulOpposite.op pB) (by
    rw [← MulOpposite.op_pow]; change MulOpposite.op (pB ^ 3) = 1
    rw [show pB ^ 3 = 1 from Equiv.ext (canonActB_cube Γ)]; rfl)
  (Monoid.Coprod.lift fA fB).comp ModularGroup.psl2zCoprodEquiv.symm.toMonoidHom
private noncomputable def treeAct {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ)
    (g : PSL(2, ℤ)) : CanonTreeVert Γ := (MulOpposite.unop (treeActionHom Γ g)) x
private lemma treeAct_one {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    treeAct Γ x 1 = x := by simp [treeAct]
private lemma treeAct_mul {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) (g h : PSL(2, ℤ)) :
    treeAct Γ x (g * h) = treeAct Γ (treeAct Γ x g) h := by simp [treeAct, map_mul]
private lemma treeAct_genA {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    treeAct Γ x genA = canonActA Γ x := by
  dsimp only [treeAct, treeActionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [genA_def, ModularGroup.psl2zCoprodEquiv_symm_coe_S, Monoid.Coprod.lift_apply_inl,
    ModularGroup.cyclicZModHom_apply]; simp [show ZMod.val (1 : ZMod 2) = 1 by decide]
private lemma treeAct_genB {V : Type*} (Γ : PSLGraph V) (x : CanonTreeVert Γ) :
    treeAct Γ x genB = canonActB Γ x := by
  dsimp only [treeAct, treeActionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [genB_def, ModularGroup.psl2zCoprodEquiv_symm_coe_T_mul_coe_S, Monoid.Coprod.lift_apply_inr,
    ModularGroup.cyclicZModHom_apply]; simp [show ZMod.val (1 : ZMod 3) = 1 by decide]

private lemma treeAct_core_of_step {V : Type*} (Γ : PSLGraph V) {v u : V} {l : Letter}
    (hs : Γ.step v l = some u) :
    treeAct Γ ⟨(v, []), isCanonTreeTail_nil Γ v⟩ (evalLetter l) =
      ⟨(u, []), isCanonTreeTail_nil Γ u⟩ := by
  apply Subtype.ext; cases l with
  | a => rw [evalLetter_a, treeAct_genA]; simp [canonActA, canonActAVal, hs]
  | b => rw [evalLetter_b, treeAct_genB]; simp [canonActB, canonActBVal, hs]
  | bInv =>
    rw [evalLetter_bInv, genB_inv, sq, treeAct_mul, treeAct_genB, treeAct_genB]
    have huv := Γ.step_eq_some_inv hs; rw [Letter.inv_bInv] at huv
    cases hbv : Γ.step v .b with
    | some z =>
      have hzu : Γ.step z .b = some u := by
        rw [PSLGraph.step_b]
        exact Γ.bEdge_tri (PSLGraph.step_b Γ u ▸ huv) (PSLGraph.step_b Γ v ▸ hbv)
      simp [canonActB, canonActBVal, hbv, hzu]
    | none => simp [canonActB, canonActBVal, hbv, hs]
private lemma treeAct_core_walk {V : Type*} (Γ : PSLGraph V) {v u : V} {w : List Letter}
    (hw : Γ.walk v w = some u) :
    treeAct Γ ⟨(v, []), isCanonTreeTail_nil Γ v⟩ (evalWord w) =
      ⟨(u, []), isCanonTreeTail_nil Γ u⟩ := by
  induction w generalizing v u with
  | nil => simp only [PSLGraph.walk_nil, Option.some.injEq] at hw; subst hw; simp [treeAct_one]
  | cons l t ih =>
    rw [PSLGraph.walk_cons] at hw; rcases Option.bind_eq_some_iff.mp hw with ⟨x, hs, ht⟩
    rw [evalWord_cons, treeAct_mul, treeAct_core_of_step Γ hs, ih ht]

private lemma treeAct_core_iff_walk {V : Type*} (Γ : PSLGraph V) {v u : V} {w : List Letter}
    (hg : IsGeodesic w) :
    treeAct Γ ⟨(v, []), isCanonTreeTail_nil Γ v⟩ (evalWord w) =
      ⟨(u, []), isCanonTreeTail_nil Γ u⟩ ↔ Γ.walk v w = some u := by
  refine ⟨fun hact ↦ ?_, treeAct_core_walk Γ⟩
  have hBinv : ∀ x, treeAct Γ x genB⁻¹ = canonActB Γ (canonActB Γ x) := fun x ↦ by
    rw [genB_inv, sq, treeAct_mul, treeAct_genB, treeAct_genB]
  have hoff_step : ∀ {x : CanonTreeVert Γ} {l : Letter},
      (x.1.2 = [] → Γ.step x.1.1 l = none) → (∀ c ∈ x.1.2.getLast?, c.isA ≠ l.isA) →
      0 < (treeAct Γ x (evalLetter l)).1.2.length ∧
        ∀ c ∈ (treeAct Γ x (evalLetter l)).1.2.getLast?, c.isA = l.isA := by
    rintro ⟨⟨v', w'⟩, _⟩ l hnil hlast; dsimp only at hnil hlast ⊢
    cases hrev : w'.reverse with
    | nil =>
      have hw := List.reverse_eq_nil_iff.mp hrev; subst hw; have hs := hnil rfl
      cases l with
      | a => rw [evalLetter_a, treeAct_genA]; simp [canonActA, canonActAVal, hs]
      | b => rw [evalLetter_b, treeAct_genB]; simp [canonActB, canonActBVal, hs]
      | bInv =>
        rw [evalLetter_bInv, hBinv]; cases hbv : Γ.step v' .b with
        | none => simp [canonActB, canonActBVal, hbv, hs]
        | some z =>
          have hzb : Γ.step z .b = none := by
            cases h : Γ.step z .b with
            | none => rfl
            | some q =>
              have hq := (Γ.step_bInv_eq_some_iff v' q).mpr
                (Γ.bEdge_tri (PSLGraph.step_b Γ v' ▸ hbv) (PSLGraph.step_b Γ z ▸ h))
              rw [hs] at hq; simp at hq
          simp [canonActB, canonActBVal, hbv, hzb]
    | cons c r =>
      have hc_ne : c.isA ≠ l.isA := hlast c (by rw [list_eq_snoc_of_reverse hrev]; simp)
      cases l with
      | a =>
        rw [evalLetter_a, treeAct_genA]
        rcases (by cases c <;> simp_all : c = .b ∨ c = .bInv) with rfl | rfl <;>
          simp [canonActA, canonActAVal, hrev]
      | b =>
        have hc : c = .a := by cases c <;> simp_all
        subst hc; rw [evalLetter_b, treeAct_genB]; simp [canonActB, canonActBVal, hrev]
      | bInv =>
        have hc : c = .a := by cases c <;> simp_all
        subst hc; rw [evalLetter_bInv, hBinv]
        simp [canonActB, canonActBVal, hrev,
          show (w' ++ [Letter.b]).reverse = .b :: .a :: r by simp [hrev]]
  have htail_pos : ∀ {x : CanonTreeVert Γ} {w' : List Letter}, IsGeodesic w' → 0 < x.1.2.length →
      (∀ c ∈ x.1.2.getLast?, ∀ y ∈ w'.head?, c.isA ≠ y.isA) →
      0 < (treeAct Γ x (evalWord w')).1.2.length := by
    intro x w'; induction w' generalizing x with
    | nil => intro _ hlen _; simpa [treeAct_one] using hlen
    | cons l t ih =>
      intro hg' hlen halt; rw [evalWord_cons, treeAct_mul]
      have hs := hoff_step (fun h0 ↦ by simp [h0] at hlen) (fun c hc ↦ halt c hc l (by simp))
      exact ih (isGeodesic_cons_iff.mp hg').1 hs.1 fun c hc y hy ↦ by
        rw [hs.2 c hc]; exact (isGeodesic_cons_iff.mp hg').2 y hy
  induction w generalizing v with
  | nil =>
    simp only [evalWord_nil, treeAct_one, Subtype.mk.injEq, Prod.mk.injEq] at hact; simp [hact.1]
  | cons l t ih =>
    rw [PSLGraph.walk_cons]; cases hs : Γ.step v l with
    | some x =>
      rw [Option.bind_some]; rw [evalWord_cons, treeAct_mul, treeAct_core_of_step Γ hs] at hact
      exact ih (isGeodesic_cons_iff.mp hg).1 hact
    | none =>
      exfalso; rw [evalWord_cons, treeAct_mul] at hact
      have hoff := hoff_step (x := ⟨(v, []), isCanonTreeTail_nil Γ v⟩) (fun _ ↦ hs) (by simp)
      have hpos := htail_pos (isGeodesic_cons_iff.mp hg).1 hoff.1
        (fun c hc y hy ↦ by rw [hoff.2 c hc]; exact (isGeodesic_cons_iff.mp hg).2 y hy)
      rw [hact] at hpos; simp at hpos

private noncomputable def treeStabilizer {V : Type*} (Γ : PSLGraph V) (root : V) :
    Subgroup PSL(2, ℤ) where
  carrier := { g | treeAct Γ ⟨(root, []), isCanonTreeTail_nil Γ root⟩ g =
    ⟨(root, []), isCanonTreeTail_nil Γ root⟩ }
  mul_mem' := fun h₁ h₂ ↦ by change treeAct Γ _ (_ * _) = _; rw [treeAct_mul, h₁, h₂]
  one_mem' := treeAct_one Γ _
  inv_mem' := fun {g} hg ↦ by
    change treeAct Γ _ g⁻¹ = _
    simpa [← treeAct_mul, treeAct_one] using (congr_arg (fun x ↦ treeAct Γ x g⁻¹) hg).symm

/-- The subgroup of `PSL(2, ℤ)` accepted by a `PSL`-reduced graph `(Γ, root)`: the stabilizer of
`(root, [])` in the free-tree completion of `(Γ, root)`. -/
noncomputable def acceptedSubgroup {V : Type*} (Γ : PSLGraph V) (root : V)
    (_hΓ : Γ.IsReduced root) : Subgroup PSL(2, ℤ) := treeStabilizer Γ root
/-- An element `g : PSL(2, ℤ)` belongs to `acceptedSubgroup Γ root hΓ` iff its geodesic
representative labels a cycle at `root` in `Γ`. -/
theorem mem_acceptedSubgroup_iff {V : Type*} (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    (g : PSL(2, ℤ)) :
    g ∈ acceptedSubgroup Γ root hΓ ↔ Γ.walk root (geodesicEquiv g).1 = some root := by
  change treeAct Γ ⟨(root, []), isCanonTreeTail_nil Γ root⟩ g =
    ⟨(root, []), isCanonTreeTail_nil Γ root⟩ ↔ _
  conv_lhs => rw [← evalWord_geodesicEquiv g]
  exact treeAct_core_iff_walk Γ (geodesicEquiv g).2
theorem evalWord_mem_acceptedSubgroup_of_walk {V : Type*} (Γ : PSLGraph V) (root : V)
    (hΓ : Γ.IsReduced root) {w : List Letter} (hw : Γ.walk root w = some root) :
    evalWord w ∈ acceptedSubgroup Γ root hΓ := treeAct_core_walk Γ hw

private lemma exists_walk_of_connected {V : Type*} (Γ : PSLGraph V)
    (hconn : Γ.IsConnected) (u v : V) : ∃ w : List Letter, Γ.walk u w = some v := by
  induction ((PSLGraph.isConnected_iff Γ).mp hconn).2 u v with
  | refl => exact ⟨[], PSLGraph.walk_nil Γ u⟩
  | @tail x y _ hxy ih =>
    rcases ih with ⟨w, hw⟩; rw [PSLGraph.adj_def] at hxy
    rcases hxy with h | h | h
    · exact ⟨w ++ [.a], walk_snoc Γ hw (by rwa [PSLGraph.step_a])⟩
    · exact ⟨w ++ [.b], walk_snoc Γ hw (by rwa [PSLGraph.step_b])⟩
    · exact ⟨w ++ [.bInv], walk_snoc Γ hw ((Γ.step_bInv_eq_some_iff x y).mpr h)⟩

/-- For any finite `PSL`-reduced graph `(Γ, root)`, `acceptedSubgroup Γ root hΓ` is finitely
generated by the finite family of fundamental edge loops. -/
theorem acceptedSubgroup_fg {V : Type*} [Finite V] (Γ : PSLGraph V) (root : V)
    (hΓ : Γ.IsReduced root) : Group.FG (acceptedSubgroup Γ root hΓ) := by
  classical
  have hwalk := exists_walk_of_connected Γ ((PSLGraph.isReduced_iff Γ root).mp hΓ).1 root
  let path (v : V) : List Letter := if v = root then [] else (hwalk v).choose
  have hpath : ∀ v : V, Γ.walk root (path v) = some v := fun v ↦ by
    dsimp only [path]; split_ifs with hv
    · exact hv ▸ PSLGraph.walk_nil Γ root
    · exact (hwalk v).choose_spec
  let gen (p : V × Letter) : PSL(2, ℤ) := match Γ.step p.1 p.2 with
    | some v => evalWord (path p.1 ++ p.2 :: invWord (path v)) | none => 1
  have : Finite Letter := Finite.of_injective (fun | .a => (0 : Fin 3) | .b => 1 | .bInv => 2)
    (fun x y h ↦ by cases x <;> cases y <;> simp_all)
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨Set.range gen, le_antisymm ?_ ?_, Set.finite_range gen⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨⟨u, l⟩, rfl⟩; dsimp only [gen]
    cases hs : Γ.step u l with
    | none => exact (acceptedSubgroup Γ root hΓ).one_mem
    | some v =>
      exact evalWord_mem_acceptedSubgroup_of_walk Γ root hΓ <| by
        rw [PSLGraph.walk_append, hpath u, Option.bind_some, PSLGraph.walk_cons, hs,
          Option.bind_some, Γ.walk_invWord (hpath v)]
  · intro g hg
    have hpref : ∀ (w : List Letter) (u v : V), Γ.walk u w = some v →
        evalWord (path u ++ w ++ invWord (path v)) ∈ Subgroup.closure (Set.range gen) := by
      intro w; induction w with
      | nil => intro _ _ h; simp only [PSLGraph.walk_nil, Option.some.injEq] at h; subst h; simp
      | cons l t ih =>
        intro u v h; rw [PSLGraph.walk_cons] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
        have h1 : evalWord (path u ++ l :: invWord (path x)) ∈
            Subgroup.closure (Set.range gen) := by
          simpa [gen, hs] using (Subgroup.subset_closure ⟨(u, l), rfl⟩ :
            gen (u, l) ∈ Subgroup.closure (Set.range gen))
        have hmul : evalWord (path u ++ l :: invWord (path x)) *
            evalWord (path x ++ t ++ invWord (path v)) =
            evalWord (path u ++ (l :: t) ++ invWord (path v)) := by
          simp [evalWord_append, evalWord_cons, evalWord_invWord, mul_assoc]
        rw [← hmul]; exact Subgroup.mul_mem _ h1 (ih x v ht)
    simpa [show path root = [] by simp [path], evalWord_geodesicEquiv] using
      hpref (geodesicEquiv g).1 root root ((mem_acceptedSubgroup_iff Γ root hΓ g).mp hg)

private lemma exists_geodesic_walk_from_parity_finite {V : Type*} [Finite V] (Γ : PSLGraph V)
    (root : V) (hΓ : Γ.IsReduced root) :
    ∀ (v : V) (b : Bool), ∃ w : List Letter, IsGeodesic w ∧ Γ.walk v w = some root ∧
      ∀ y ∈ w.head?, y.isA = b := by
  classical
  have hred_pair : ∀ {u x y : V} {l₁ l₂ : Letter}, l₁.isA = l₂.isA → l₂ ≠ l₁.inv →
      Γ.step u l₁ = some x → Γ.step x l₂ = some y →
      ∃ l₃ : Letter, l₃.isA = l₁.isA ∧ Γ.step u l₃ = some y := fun {u x y l₁ l₂} hA hinv h1 h2 ↦ by
    rcases (by cases l₁ <;> cases l₂ <;> simp_all : l₂ = l₁ ∧ (l₁ = .b ∨ l₁ = .bInv)) with
      ⟨rfl, rfl | rfl⟩
    · rw [PSLGraph.step_b] at h1 h2
      exact ⟨.bInv, by simp, (Γ.step_bInv_eq_some_iff u y).mpr (Γ.bEdge_tri h1 h2)⟩
    · exact ⟨.b, by simp, by
        rw [PSLGraph.step_b]
        exact Γ.bEdge_tri ((Γ.step_bInv_eq_some_iff x y).mp h2)
          ((Γ.step_bInv_eq_some_iff u x).mp h1)⟩
  have hex_len : ∀ v : V, ∃ n, ∃ w : List Letter, w.length = n ∧ IsGeodesic w ∧
      Γ.walk v w = some root := fun v ↦ by
    let P (n : ℕ) : Prop := ∃ w : List Letter, w.length = n ∧ Γ.walk v w = some root
    have hP : ∃ n, P n := by
      rcases exists_walk_of_connected Γ ((PSLGraph.isReduced_iff Γ root).mp hΓ).1 v root with
        ⟨w, hw⟩
      exact ⟨w.length, w, rfl, hw⟩
    obtain ⟨w, hwlen, hww⟩ := Nat.find_spec hP; refine ⟨w.length, w, rfl, ?_, hww⟩
    rw [isGeodesic_def, List.isChain_iff_getElem]; intro i hi; by_contra hsame
    let w₁ := w.take i; let l₁ := w[i]; let l₂ := w[i + 1]; let w₂ := w.drop (i + 2)
    have hw_eq : w = w₁ ++ l₁ :: l₂ :: w₂ := by
      rw [← List.take_append_drop i w, List.drop_eq_getElem_cons (by omega : i < w.length),
        List.drop_eq_getElem_cons hi]
    rw [hw_eq, PSLGraph.walk_append] at hww
    rcases Option.bind_eq_some_iff.mp hww with ⟨u, hwu, hww⟩
    rw [PSLGraph.walk_cons] at hww; rcases Option.bind_eq_some_iff.mp hww with ⟨x, hs₁, hww⟩
    rw [PSLGraph.walk_cons] at hww; rcases Option.bind_eq_some_iff.mp hww with ⟨y, hs₂, hww⟩
    by_cases hinv : l₂ = l₁.inv
    · have hyu : y = u := Option.some.inj ((hinv ▸ hs₂).symm.trans (Γ.step_eq_some_inv hs₁))
      exact Nat.find_min hP (hwlen ▸ by rw [hw_eq]; simp : (w₁ ++ w₂).length < Nat.find hP)
        ⟨w₁ ++ w₂, rfl, by rw [PSLGraph.walk_append, hwu, Option.bind_some, ← hyu, hww]⟩
    · rcases hred_pair hsame hinv hs₁ hs₂ with ⟨l₃, _, huy⟩
      exact Nat.find_min hP (hwlen ▸ by rw [hw_eq]; simp : (w₁ ++ l₃ :: w₂).length < Nat.find hP)
        ⟨w₁ ++ l₃ :: w₂, rfl, by
          rw [PSLGraph.walk_append, hwu, Option.bind_some, PSLGraph.walk_cons, huy,
            Option.bind_some, hww]⟩
  let dist (v : V) : ℕ := Nat.find (hex_len v)
  let Good (v : V) (b : Bool) : Prop :=
    ∃ w : List Letter, IsGeodesic w ∧ Γ.walk v w = some root ∧ ∀ y ∈ w.head?, y.isA = b
  have hstep_bad : ∀ {u : V} {b : Bool}, ¬ Good u b → ∃ x : V, ¬ Good x (!b) ∧ dist u < dist x := by
    intro u b hbad
    have hne : u ≠ root := fun hEq ↦
      hbad ⟨[], isGeodesic_nil, hEq ▸ PSLGraph.walk_nil Γ root, fun _ hy ↦ by simp at hy⟩
    have hinc := ((PSLGraph.isReduced_iff Γ root).mp hΓ).2 u hne
    have hstep : ∃ (l : Letter) (x : V), l.isA = b ∧ Γ.step u l = some x := by
      cases b with
      | true =>
        rcases Option.isSome_iff_exists.mp ((PSLGraph.hasA_iff Γ u).mp hinc.1) with ⟨x, hsa⟩
        exact ⟨.a, x, Letter.isA_a, by rwa [PSLGraph.step_a]⟩
      | false =>
        rcases (PSLGraph.hasB_iff Γ u).mp hinc.2 with hb | ⟨x, hbx⟩
        · rcases Option.isSome_iff_exists.mp hb with ⟨x, hsb⟩
          exact ⟨.b, x, Letter.isA_b, by rwa [PSLGraph.step_b]⟩
        · exact ⟨.bInv, x, Letter.isA_bInv, (Γ.step_bInv_eq_some_iff u x).mpr hbx⟩
    rcases hstep with ⟨l, x, hlb, hsux⟩
    have hxbad : ¬ Good x (!b) := fun ⟨w, hgw, hww, hhead⟩ ↦
      hbad ⟨l :: w, isGeodesic_cons_iff.mpr ⟨hgw, fun y hy ↦ by
        rw [hlb, hhead y hy]; cases b <;> simp⟩,
        by rw [PSLGraph.walk_cons, hsux, Option.bind_some, hww],
        fun y hy ↦ by rw [mem_head?_cons hy]; exact hlb⟩
    refine ⟨x, hxbad, ?_⟩; rcases Nat.find_spec (hex_len x) with ⟨wx, hwxlen, hgwx, hwwx⟩
    cases wx with
    | nil =>
      simp only [PSLGraph.walk_nil, Option.some.injEq] at hwwx
      exact absurd ⟨[], isGeodesic_nil, hwwx ▸ PSLGraph.walk_nil Γ root,
        fun _ hy ↦ by simp at hy⟩ hxbad
    | cons l' t =>
      have hl'b : l'.isA = b := by
        by_contra hne'
        exact hxbad ⟨l' :: t, hgwx, hwwx, fun y hy ↦ by
          rw [mem_head?_cons hy]; cases h1 : l'.isA <;> cases b <;> simp_all⟩
      rw [PSLGraph.walk_cons] at hwwx; rcases Option.bind_eq_some_iff.mp hwwx with ⟨y, hsxy, ht⟩
      by_cases hinv : l' = l.inv
      · subst hinv
        have hyu : y = u := Option.some.inj (hsxy.symm.trans (Γ.step_eq_some_inv hsux))
        have hle : dist u ≤ t.length :=
          Nat.find_min' (hex_len u) ⟨t, rfl, (isGeodesic_cons_iff.mp hgwx).1, hyu ▸ ht⟩
        have hxlen : dist x = t.length + 1 := hwxlen.symm.trans List.length_cons
        omega
      · rcases hred_pair (hlb.trans hl'b.symm) hinv hsux hsxy with ⟨l₃, h3A, huy⟩
        exact absurd ⟨l₃ :: t, isGeodesic_cons_iff.mpr ⟨(isGeodesic_cons_iff.mp hgwx).1,
          fun z hz ↦ by rw [h3A, hlb, ← hl'b]; exact (isGeodesic_cons_iff.mp hgwx).2 z hz⟩,
          by rw [PSLGraph.walk_cons, huy, Option.bind_some, ht],
          fun z hz ↦ by rw [mem_head?_cons hz]; exact h3A.trans hlb⟩ hbad
  intro v b; by_contra hbad; let _instF : Fintype V := Fintype.ofFinite V
  let M := (Finset.univ.image dist).max' (Finset.univ_nonempty_iff.mpr ⟨v⟩ |>.image dist)
  suffices hseq : ∀ k : ℕ, ∃ (u : V) (b' : Bool), ¬ Good u b' ∧ dist v + k ≤ dist u by
    rcases hseq (M + 1) with ⟨u, _, _, hge⟩
    have := Finset.le_max' _ _ (Finset.mem_image_of_mem dist (Finset.mem_univ u)); omega
  intro k; induction k with
  | zero => exact ⟨v, b, hbad, by omega⟩
  | succ k ih =>
    rcases ih with ⟨u, b', hubad, hge⟩; rcases hstep_bad hubad with ⟨x, hxbad, hlt⟩
    exact ⟨x, !b', hxbad, by omega⟩

/-- For any finite `PSL`-reduced graph `(Γ, root)`, the Stallings graph of
`acceptedSubgroup Γ root hΓ` is rooted-isomorphic to `(Γ, root)` (Section 2.1). -/
noncomputable def stallingsGraph_acceptedSubgroup {V : Type*} [Finite V] (Γ : PSLGraph V)
    (root : V) (hΓ : Γ.IsReduced root) :
    (stallingsGraph (acceptedSubgroup Γ root hΓ)).RootedIso
      (stallingsRoot (acceptedSubgroup Γ root hΓ)) Γ root := by
  classical
  let H := acceptedSubgroup Γ root hΓ
  have hstep_geod : ∀ {u v : V} {l : Letter}, Γ.step u l = some v →
      ∃ w₁ w₂ : List Letter, IsGeodCycle H (w₁ ++ l :: w₂) ∧ Γ.walk root w₁ = some u := by
    intro u v l hsl
    rcases exists_geodesic_walk_from_parity_finite Γ root hΓ u (!l.isA) with ⟨p, hgp, hwp, hph⟩
    rcases exists_geodesic_walk_from_parity_finite Γ root hΓ v (!l.isA) with ⟨q, hgq, hwq, hqh⟩
    refine ⟨invWord p, q, ⟨?_, evalWord_mem_acceptedSubgroup_of_walk Γ root hΓ <| by
      rw [PSLGraph.walk_append, Γ.walk_invWord hwp, Option.bind_some, PSLGraph.walk_cons, hsl,
        Option.bind_some, hwq]⟩, Γ.walk_invWord hwp⟩
    rw [isGeodesic_append_iff, isGeodesic_cons_iff]
    exact ⟨hgp.invWord, ⟨hgq, fun z hz ↦ by rw [hqh z hz]; cases l.isA <;> simp⟩,
      fun x hx y hy ↦ by
        rw [mem_head?_cons hy, ← Letter.isA_inv x, hph x.inv (mem_getLast?_invWord hx)]
        cases l.isA <;> simp⟩
  have hwalk_any := exists_walk_of_connected Γ ((PSLGraph.isReduced_iff Γ root).mp hΓ).1 root
  have hcoset_iff : ∀ {u v : V} {w₁ w₂ : List Letter},
      Γ.walk root w₁ = some u → Γ.walk root w₂ = some v →
      (rightCosetMul H (baseCoset H) (evalWord w₁) =
        rightCosetMul H (baseCoset H) (evalWord w₂) ↔ u = v) := fun {u v w₁ w₂} hw₁ hw₂ ↦ by
    have hmul : rightCosetMul H (baseCoset H) (evalWord w₁) =
        rightCosetMul H (baseCoset H) (evalWord w₂) ↔ evalWord w₁ * (evalWord w₂)⁻¹ ∈ H :=
      ⟨fun h ↦ (rightCosetMul_baseCoset_eq_iff H _).mp (by
        have h' := rightCosetMul_eq_inv h.symm; rwa [rightCosetMul_mul] at h'),
       fun h ↦ by
        have h' := congr_arg (fun r ↦ rightCosetMul H r (evalWord w₂))
          ((rightCosetMul_baseCoset_eq_iff H _).mpr h)
        simpa [rightCosetMul_mul, mul_assoc] using h'⟩
    rw [hmul]; change treeAct Γ ⟨(root, []), _⟩ _ = ⟨(root, []), _⟩ ↔ u = v
    rw [treeAct_mul, treeAct_core_walk Γ hw₁]
    exact ⟨fun h ↦ by
      have h' := congr_arg (fun x ↦ treeAct Γ x (evalWord w₂)) h
      rw [← treeAct_mul, inv_mul_cancel, treeAct_one, treeAct_core_walk Γ hw₂] at h'
      exact congr_arg (fun x : CanonTreeVert Γ ↦ x.1.1) h',
      fun h ↦ by subst h; simpa [← treeAct_mul, treeAct_one] using
        (congr_arg (fun x ↦ treeAct Γ x (evalWord w₂)⁻¹) (treeAct_core_walk Γ hw₂)).symm⟩
  let toStall : V → StallingsVert H := fun v ↦
    ⟨rightCosetMul H (baseCoset H) (evalWord (hwalk_any v).choose), by
      by_cases hvr : v = root
      · rw [hvr, (hcoset_iff (hwalk_any root).choose_spec (PSLGraph.walk_nil Γ root)).mpr rfl]
        exact ⟨[], [], isGeodesic_nil, by simp, by simp⟩
      · rcases Option.isSome_iff_exists.mp
          ((PSLGraph.hasA_iff Γ v).mp (((PSLGraph.isReduced_iff Γ root).mp hΓ).2 v hvr).1) with
          ⟨u, hsa⟩
        rcases hstep_geod (by rwa [PSLGraph.step_a] : Γ.step v .a = some u) with ⟨w₁, w₂, hc, hw₁⟩
        rw [(hcoset_iff (hwalk_any v).choose_spec hw₁).mpr rfl]
        exact ⟨w₁, .a :: w₂, hc.1, hc.2, rfl⟩⟩
  have htoStall_eq : ∀ {v : V} {w : List Letter}, Γ.walk root w = some v →
      (toStall v).1 = rightCosetMul H (baseCoset H) (evalWord w) := fun hw ↦
    (hcoset_iff (hwalk_any _).choose_spec hw).mpr rfl
  have htoStall_surj : Function.Surjective toStall := by
    rintro ⟨_, w₁, w₂, hg, hm, rfl⟩
    have hcy := (mem_acceptedSubgroup_iff Γ root hΓ (evalWord (w₁ ++ w₂))).mp hm
    rw [geodesicEquiv_evalWord _ hg, PSLGraph.walk_append] at hcy
    rcases Option.bind_eq_some_iff.mp hcy with ⟨u, hw₁, _⟩; exact ⟨u, Subtype.ext (htoStall_eq hw₁)⟩
  let e : StallingsVert H ≃ V := (Equiv.ofBijective toStall ⟨fun u v h ↦
    (hcoset_iff (hwalk_any u).choose_spec (hwalk_any v).choose_spec).mp (congr_arg Subtype.val h),
    htoStall_surj⟩).symm
  have he_toStall : ∀ v : V, e (toStall v) = v := e.apply_symm_apply
  have hstep_map : ∀ {u v : V} {l : Letter}, Γ.step u l = some v →
      (stallingsGraph H).step (toStall u) l = some (toStall v) := fun {u v l} hsl ↦ by
    rcases hstep_geod hsl with ⟨w₁, w₂, hc, hw₁⟩
    have hw_next := stallingsGraph_walk_of_geodCycle H (w₁ := w₁ ++ [l]) (w₂ := w₂)
      (by simpa [List.append_assoc] using hc)
    rw [PSLGraph.walk_append, stallingsGraph_walk_of_geodCycle H (w₁ := w₁) (w₂ := l :: w₂) hc,
      Option.bind_some, PSLGraph.walk_cons] at hw_next
    rcases Option.bind_eq_some_iff.mp hw_next with ⟨x, hs, hnil⟩
    rw [PSLGraph.walk_nil, Option.some.injEq] at hnil
    have hu : (⟨rightCosetMul H (baseCoset H) (evalWord w₁), ⟨w₁, l :: w₂, hc.1, hc.2, rfl⟩⟩ :
        StallingsVert H) = toStall u := Subtype.ext (htoStall_eq hw₁).symm
    have hv : x = toStall v := Subtype.ext (hnil ▸ (htoStall_eq (walk_snoc Γ hw₁ hsl)).symm)
    rwa [hu, hv] at hs
  have hcy_step : ∀ {u : V} {w₁ w₂ : List Letter} {l : Letter}, IsGeodCycle H (w₁ ++ l :: w₂) →
      rightCosetMul H (baseCoset H) (evalWord w₁) = (toStall u).1 → (Γ.step u l).isSome := by
    intro u w₁ w₂ l ⟨hg, hm⟩ hq
    have hcy := (mem_acceptedSubgroup_iff Γ root hΓ (evalWord (w₁ ++ l :: w₂))).mp hm
    rw [geodesicEquiv_evalWord _ hg, PSLGraph.walk_append] at hcy
    rcases Option.bind_eq_some_iff.mp hcy with ⟨u', hw₁, hcy⟩
    rw [PSLGraph.walk_cons, (hcoset_iff hw₁ (hwalk_any u).choose_spec).mp hq] at hcy
    rcases Option.bind_eq_some_iff.mp hcy with ⟨_, hs, _⟩; rw [hs]; rfl
  refine ⟨⟨e, fun x ↦ ?_, fun x ↦ ?_⟩, by
    rw [← show toStall root = stallingsRoot H from Subtype.ext <| by
      rw [stallingsRoot_val, htoStall_eq (PSLGraph.walk_nil Γ root)]; simp]
    exact he_toStall root⟩
  · obtain ⟨u, rfl⟩ := htoStall_surj x; rw [he_toStall u]
    cases ha : Γ.aEdge u with
    | some v =>
      have hsa := hstep_map (by rwa [PSLGraph.step_a] : Γ.step u .a = some v)
      rw [PSLGraph.step_a] at hsa; rw [hsa, Option.map_some, he_toStall v]
    | none =>
      cases hsa : (stallingsGraph H).aEdge (toStall u) with
      | none => rfl
      | some y =>
        rcases (cosetSubgraph_aEdge_iff (toStall u) y).mp hsa with ⟨⟨_, _, hc, hq⟩, _⟩
        have h := hcy_step hc hq; rw [PSLGraph.step_a, ha] at h; simp at h
  · obtain ⟨u, rfl⟩ := htoStall_surj x; rw [he_toStall u]
    cases hb : Γ.bEdge u with
    | some v =>
      have hsb := hstep_map (by rwa [PSLGraph.step_b] : Γ.step u .b = some v)
      rw [PSLGraph.step_b] at hsb; rw [hsb, Option.map_some, he_toStall v]
    | none =>
      cases hsb : (stallingsGraph H).bEdge (toStall u) with
      | none => rfl
      | some y =>
        exfalso
        rcases (cosetSubgraph_bEdge_iff (toStall u) y).mp hsb with
          ⟨⟨w₁, w₂, ⟨hc, hq⟩ | ⟨⟨hg, hm⟩, hq⟩⟩, _⟩
        · have h := hcy_step hc hq; rw [PSLGraph.step_b, hb] at h; simp at h
        · have hcy := (mem_acceptedSubgroup_iff Γ root hΓ (evalWord (w₁ ++ .bInv :: w₂))).mp hm
          rw [geodesicEquiv_evalWord _ hg, PSLGraph.walk_append] at hcy
          rcases Option.bind_eq_some_iff.mp hcy with ⟨v', hw₁, hcy⟩
          rw [PSLGraph.walk_cons] at hcy
          rcases Option.bind_eq_some_iff.mp hcy with ⟨u', hbi, _⟩
          have hbu' : Γ.bEdge u' = some v' := (Γ.step_bInv_eq_some_iff v' u').mp hbi
          have hq' : rightCosetMul H (baseCoset H) (evalWord (w₁ ++ [.bInv])) = (toStall u).1 := by
            rw [evalWord_append, evalWord_cons, evalWord_nil, mul_one, evalLetter_bInv,
              ← rightCosetMul_mul, hq, rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one]
          rw [(hcoset_iff (walk_snoc Γ hw₁ hbi) (hwalk_any u).choose_spec).mp hq', hb] at hbu'
          simp at hbu'

/-- Recovering a subgroup from its Stallings graph returns the original subgroup. -/
theorem acceptedSubgroup_stallingsGraph (H : Subgroup PSL(2, ℤ)) :
    acceptedSubgroup (stallingsGraph H) (stallingsRoot H) (stallingsGraph_isReduced H) = H := by
  ext g; rw [mem_acceptedSubgroup_iff, ← mem_iff_walk_stallingsGraph]

/-- A rooted isomorphism preserves root-to-root walks. -/
theorem walk_root_iff_of_rootedIso {V₁ V₂ : Type*} {Γ₁ : PSLGraph V₁} {r₁ : V₁}
    {Γ₂ : PSLGraph V₂} {r₂ : V₂} (φ : Γ₁.RootedIso r₁ Γ₂ r₂) (w : List Letter) :
    Γ₁.walk r₁ w = some r₁ ↔ Γ₂.walk r₂ w = some r₂ := by
  have hiso_step : ∀ (v : V₁) (l : Letter),
      Γ₂.step (φ.toEquiv v) l = (Γ₁.step v l).map φ.toEquiv := fun v l ↦ by
    cases l with
    | a => rw [PSLGraph.step_a, PSLGraph.step_a, φ.map_aEdge]
    | b => rw [PSLGraph.step_b, PSLGraph.step_b, φ.map_bEdge]
    | bInv =>
      cases h1 : Γ₁.step v .bInv with
      | some u =>
        rw [Option.map_some, PSLGraph.step_bInv_eq_some_iff, φ.map_bEdge,
          (Γ₁.step_bInv_eq_some_iff v u).mp h1, Option.map_some]
      | none =>
        rw [Option.map_none]; cases h2 : Γ₂.step (φ.toEquiv v) .bInv with
        | none => rfl
        | some w =>
          exfalso; have hbw := (Γ₂.step_bInv_eq_some_iff (φ.toEquiv v) w).mp h2
          rw [← φ.toEquiv.apply_symm_apply w, φ.map_bEdge] at hbw
          rcases Option.map_eq_some_iff.mp hbw with ⟨z, hb1, hz⟩
          rw [φ.toEquiv.injective hz] at hb1
          have := (Γ₁.step_bInv_eq_some_iff v (φ.toEquiv.symm w)).mpr hb1
          rw [h1] at this; simp at this
  have hiso_walk : ∀ (v : V₁) (u : List Letter),
      Γ₂.walk (φ.toEquiv v) u = (Γ₁.walk v u).map φ.toEquiv := fun v u ↦ by
    induction u generalizing v with
    | nil => simp
    | cons l t ih =>
      rw [PSLGraph.walk_cons, PSLGraph.walk_cons, hiso_step v l]
      cases Γ₁.step v l with | none => rfl | some z => simp [ih z]
  have hw := hiso_walk r₁ w; rw [φ.map_root] at hw; rw [hw]
  refine ⟨fun h ↦ by rw [h, Option.map_some, φ.map_root], fun h ↦ ?_⟩
  rcases Option.map_eq_some_iff.mp h with ⟨v, h1, hv⟩
  rw [h1, φ.toEquiv.injective (hv.trans φ.map_root.symm)]

/-- Two subgroups of `PSL(2, ℤ)` are equal iff their Stallings graphs are rooted-isomorphic. -/
theorem eq_iff_stallingsGraph_rootedIso (H₁ H₂ : Subgroup PSL(2, ℤ)) :
    H₁ = H₂ ↔ Nonempty ((stallingsGraph H₁).RootedIso (stallingsRoot H₁)
      (stallingsGraph H₂) (stallingsRoot H₂)) := by
  refine ⟨fun h ↦ h ▸ ⟨⟨⟨Equiv.refl _, fun _ ↦ by simp, fun _ ↦ by simp⟩, rfl⟩⟩, fun ⟨φ⟩ ↦ ?_⟩
  ext g; rw [mem_iff_walk_stallingsGraph, mem_iff_walk_stallingsGraph]
  exact walk_root_iff_of_rootedIso φ _

/-- A subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$ has a finite Stallings graph iff $H$ is
finitely generated (Section 2.1). -/
theorem stallingsGraph_finite_iff_fg (H : Subgroup PSL(2, ℤ)) :
    Finite (StallingsVert H) ↔ Group.FG H := by
  refine ⟨fun _ ↦ by
      have hfg := acceptedSubgroup_fg (stallingsGraph H) (stallingsRoot H)
        (stallingsGraph_isReduced H)
      rwa [acceptedSubgroup_stallingsGraph H] at hfg, fun hfg ↦ ?_⟩
  classical
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff] at hfg; rcases hfg with ⟨S, hcl, hSfin⟩
  let U : Set (RightCoset H) :=
    (Set.range fun k : Fin 3 ↦ rightCosetMul H (baseCoset H) (genB ^ k.1)) ∪
    ⋃ s ∈ S, ⋃ (i : Fin ((geodesicEquiv s).1.length + 1)),
      Set.range fun k : Fin 3 ↦ rightCosetMul H (baseCoset H)
        (evalWord ((geodesicEquiv s).1.take i.1) * genB ^ k.1)
  have hUfin : U.Finite := (Set.finite_range _).union
    (hSfin.biUnion fun _ _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_range _)
  have hUb : ∀ {q : RightCoset H}, q ∈ U → rightCosetMul H q genB ∈ U := by
    have hpow : ∀ k : Fin 3, ∃ k' : Fin 3, genB ^ k.1 * genB = genB ^ k'.1 := fun k ↦ by
      fin_cases k
      · exact ⟨⟨1, by omega⟩, by simp⟩
      · exact ⟨⟨2, by omega⟩, by simp [pow_succ]⟩
      · exact ⟨⟨0, by omega⟩, by rw [← pow_succ, genB_cube, pow_zero]⟩
    rintro q (⟨k, rfl⟩ | hmem)
    · rcases hpow k with ⟨k', hk'⟩; exact Or.inl ⟨k', by rw [rightCosetMul_mul, hk']⟩
    · rcases Set.mem_iUnion₂.mp hmem with ⟨s, hs, hmem'⟩
      rcases Set.mem_iUnion.mp hmem' with ⟨i, k, rfl⟩; rcases hpow k with ⟨k', hk'⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs, Set.mem_iUnion.mpr ⟨i, k', by
        rw [rightCosetMul_mul, mul_assoc, hk']⟩⟩)
  let Γ₀ : PSLGraph { q // q ∈ U } :=
    cosetSubgraph H (· ∈ U) (fun q ↦ q ∈ U ∧ rightCosetMul H q genA ∈ U) (· ∈ U)
      (fun ⟨_, ha⟩ ↦ ⟨ha, ha, by rwa [rightCosetMul_mul, genA_mul_self, rightCosetMul_one]⟩)
      hUb (fun hq _ ↦ hUb (hUb hq))
  let base₀ : { q // q ∈ U } := ⟨baseCoset H, Or.inl ⟨⟨0, by omega⟩, by simp⟩⟩
  have hHK : H ≤ treeStabilizer Γ₀ base₀ := by
    have hcl_le : Subgroup.closure S ≤ treeStabilizer Γ₀ base₀ := by
      rw [Subgroup.closure_le]; intro s hs; let ws := (geodesicEquiv s).1
      have hwalk_take : ∀ i (hi : i ≤ ws.length), ∃ v : { q // q ∈ U },
          v.1 = rightCosetMul H (baseCoset H) (evalWord (ws.take i)) ∧
          Γ₀.walk base₀ (ws.take i) = some v := by
        intro i; induction i with
        | zero => intro _; exact ⟨base₀, by simp [base₀], by simp⟩
        | succ k ih =>
          intro hi; rcases ih (by omega) with ⟨v, hv_eq, hprev⟩
          let c : Letter := ws[k]'(by omega)
          have htake : ws.take (k + 1) = ws.take k ++ [c] :=
            List.take_succ_eq_append_getElem (by omega)
          have heval : evalWord (ws.take k) * evalLetter c = evalWord (ws.take (k + 1)) := by
            rw [htake, evalWord_append, evalWord_cons, evalWord_nil, mul_one]
          have hmem : rightCosetMul H v.1 (evalLetter c) ∈ U := by
            rw [hv_eq, rightCosetMul_mul, heval]
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs,
              Set.mem_iUnion.mpr ⟨⟨k + 1, Nat.lt_succ_of_le hi⟩, ⟨0, by omega⟩, by simp [ws]⟩⟩)
          refine ⟨⟨_, hmem⟩, by dsimp only; rw [hv_eq, rightCosetMul_mul, heval],
            htake ▸ walk_snoc Γ₀ hprev ?_⟩
          have hstep : ∀ (l : Letter) (hl : rightCosetMul H v.1 (evalLetter l) ∈ U),
              Γ₀.step v l = some ⟨rightCosetMul H v.1 (evalLetter l), hl⟩ := fun l hl ↦ by
            cases l with
            | a =>
              rw [PSLGraph.step_a, cosetSubgraph_aEdge_iff]
              exact ⟨⟨v.2, by simpa [evalLetter_a] using hl⟩, by simp [evalLetter_a]⟩
            | b =>
              rw [PSLGraph.step_b, cosetSubgraph_bEdge_iff]
              exact ⟨v.2, by simp [evalLetter_b]⟩
            | bInv =>
              rw [PSLGraph.step_bInv_eq_some_iff, cosetSubgraph_bEdge_iff]
              exact ⟨hl, by
                dsimp only; rw [evalLetter_bInv, rightCosetMul_mul, inv_mul_cancel,
                  rightCosetMul_one]⟩
          exact hstep c hmem
      rcases hwalk_take ws.length le_rfl with ⟨v, hv_eq, hfull⟩
      rw [List.take_length] at hv_eq hfull
      have hv_base : v = base₀ := Subtype.ext <| by
        rw [hv_eq, evalWord_geodesicEquiv]
        exact (rightCosetMul_baseCoset_eq_iff H s).mpr (hcl ▸ Subgroup.subset_closure hs)
      change treeAct Γ₀ _ s = _; rw [← evalWord_geodesicEquiv s]
      exact treeAct_core_walk Γ₀ (hv_base ▸ hfull)
    exact fun g hg ↦ hcl_le (hcl.symm ▸ hg)
  have hsub : ∀ v : StallingsVert H, v.1 ∈ U := by
    rintro ⟨q, w₁, w₂, hg, hm, hq⟩
    have hwalk_full := (treeAct_core_iff_walk Γ₀ hg).mp (hHK hm)
    rw [PSLGraph.walk_append] at hwalk_full
    rcases Option.bind_eq_some_iff.mp hwalk_full with ⟨u, hw₁, _⟩
    change q ∈ U; rw [← hq, ← cosetSubgraph_walk_val hw₁]; exact u.2
  have : Finite { q // q ∈ U } := hUfin.to_subtype
  exact Finite.of_injective (fun v : StallingsVert H ↦ (⟨v.1, hsub v⟩ : { q // q ∈ U }))
    (fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : { q // q ∈ U } → RightCoset H) h))

end

end Papers.arxiv_2310_18923
