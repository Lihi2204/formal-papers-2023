module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Example 1 and Counterexamples for Source Discrepancies

This module formalizes:
1. `example1_links_and_chains`: concrete witness for Example 1 (`ex:ChainsAndLinks`,
   `main.tex:440-502`), exhibiting five links, two chains, and two links overlapping in opposite
   directions.
2. `rPartial_literal_rule2_unsound`: 2-variable 4-consistent counterexample showing that the
   literal Rule 2 sign in `def:R_partial` (`main.tex:655`) selects the unsatisfiable orientation.
3. `rPartial_literal_rule3_inert`: proof that for any symmetric multi-relational network `f`,
   every link `L` overlaps in opposite directions with `L.map Prod.swap`, making the standalone
   literal Rule 3 condition (`main.tex:657`) vacuously inert.
4. `rPartial_rule3_equality_unsound`: 23-variable 4-consistent counterexample showing that
   orienting a pair from a unique non-overlapping chain (`main.tex:657, 797-800`) is unsound when
   equality (`=`) is allowed on auxiliary constraints.

The Stirling `0.2601` counterexample (`stirling_02601_counterexample`) is formalized in
`Algorithm.lean` alongside the repaired `0.2602` Stirling upper bound.
-/

public section

namespace Papers.arxiv_2305_15917

/-! ### Helper: TOP Induced by a Class-Index Function and Bitmask Partial Orders -/

/-- Build a TOP on `Fin n` from a rank/layer assignment `cls : Fin n → ℕ`. -/
@[expose, instance_reducible]
public def poOfLayer {n : ℕ} (cls : Fin n → ℕ) : PartialOrder (Fin n) where
  le a b := a = b ∨ cls a < cls b
  lt a b := cls a < cls b
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · exact lt_irrefl _ h
      · exact lt_irrefl _ (lt_trans h h2)
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h

/-- Every `poOfLayer cls` satisfies `inducedRel (poOfLayer cls) a b` characterized by `cls`. -/
public theorem inducedRel_poOfLayer {n : ℕ} (cls : Fin n → ℕ) (a b : Fin n) :
    inducedRel (poOfLayer cls) a b =
      if a = b then .eq
      else if cls a < cls b then .lt
      else if cls b < cls a then .gt
      else .par := by
  by_cases h1 : a = b
  · subst h1
    simp only [↓reduceIte, inducedRel_self]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cls a < cls b
    · simp only [h2, ↓reduceIte]
      exact (inducedRel_eq_lt_iff (poOfLayer cls) a b).mpr h2
    · simp only [h2, ↓reduceIte]
      by_cases h3 : cls b < cls a
      · simp only [h3, ↓reduceIte]
        exact (inducedRel_eq_gt_iff (poOfLayer cls) a b).mpr h3
      · simp only [h3, ↓reduceIte]
        rw [inducedRel_eq_par_iff]
        refine ⟨?_, ?_⟩
        · rintro (rfl | hlt)
          · exact h1 rfl
          · exact h2 hlt
        · rintro (rfl | hlt)
          · exact h1 rfl
          · exact h3 hlt

/-- A `poOfLayer cls` is a total order of pairs (`IsTOP`) whenever every layer has size `≤ 2`. -/
public theorem isTOP_poOfLayer {n : ℕ} (cls : Fin n → ℕ)
    (h : ∀ a b c : Fin n, b ≠ a → c ≠ a → cls a = cls b → cls a = cls c → b = c) :
    IsTOP (poOfLayer cls) := by
  intro a b c hba hca hab hac
  rw [inducedRel_poOfLayer] at hab hac
  have hab' : cls a = cls b := by
    by_cases h1 : a = b
    · exact absurd h1.symm hba
    · simp only [h1, ↓reduceIte] at hab
      by_cases h2 : cls a < cls b
      · simp [h2] at hab
      · simp only [h2, ↓reduceIte] at hab
        by_cases h3 : cls b < cls a
        · simp [h3] at hab
        · omega
  have hac' : cls a = cls c := by
    by_cases h1 : a = c
    · exact absurd h1.symm hca
    · simp only [h1, ↓reduceIte] at hac
      by_cases h2 : cls a < cls c
      · simp [h2] at hac
      · simp only [h2, ↓reduceIte] at hac
        by_cases h3 : cls c < cls a
        · simp [h3] at hac
        · omega
  exact h a b c hba hca hab' hac'

/-- Partial order on `ℕ` given by bitwise subset (`a &&& b = a`), used for compact poset
witnesses. -/
@[instance_reducible]
private def natBitPO : PartialOrder ℕ where
  le a b := a &&& b = a
  lt a b := a &&& b = a ∧ a ≠ b
  le_refl a := Nat.and_self a
  le_trans a b c hab hbc := by
    have h : a &&& (b &&& c) = a &&& c := by rw [← Nat.and_assoc, hab]
    rw [hbc] at h
    exact h.symm.trans hab
  le_antisymm a b hab hba := by
    rw [← hab, Nat.and_comm, hba]
  lt_iff_le_not_ge a b := by
    constructor
    · rintro ⟨hab, hne⟩
      refine ⟨hab, fun hba => hne ?_⟩
      rw [← hab, Nat.and_comm, hba]
    · rintro ⟨hab, hnot⟩
      refine ⟨hab, fun heq => hnot ?_⟩
      subst heq
      exact Nat.and_self a

/-- Relation induced on `Fin n` by a bitmask map `m : Fin n → ℕ`. -/
private def relOfMask {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) : PotRel :=
  if m i = m j then .eq
  else if m i &&& m j = m i then .lt
  else if m i &&& m j = m j then .gt
  else .par

private theorem relOfMask_eq_inducedRel {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) :
    inducedRel natBitPO (m i) (m j) = relOfMask m i j := by
  unfold relOfMask
  by_cases h1 : m i = m j
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : m i &&& m j = m i
    · simp only [h2, ↓reduceIte]
      exact (inducedRel_eq_lt_iff natBitPO (m i) (m j)).mpr ⟨h2, h1⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m i &&& m j = m j
      · simp only [h3, ↓reduceIte]
        have h3' : m j &&& m i = m j := by rw [Nat.and_comm]; exact h3
        exact (inducedRel_eq_gt_iff natBitPO (m i) (m j)).mpr ⟨h3', Ne.symm h1⟩
      · simp only [h3, ↓reduceIte]
        rw [inducedRel_eq_par_iff]
        refine ⟨h2, fun hji => h3 ?_⟩
        rw [Nat.and_comm]
        exact hji

private theorem isConsistentRelNet_relOfMask {n : ℕ} (m : Fin n → ℕ) :
    IsConsistentRelNet (relOfMask m) :=
  ⟨ℕ, natBitPO, m, fun i j => relOfMask_eq_inducedRel m i j⟩

/-- Monotonicity of `fourConsistentClosure` for any 4-consistent subnetwork `f₀ ≤ f`. -/
private theorem le_fourConsistentClosure_of_isFourConsistent {V : Type*} [Fintype V]
    {f₀ f : MultiRelNet V} (h4 : IsFourConsistent f₀) (hle : leMrn f₀ f) :
    leMrn f₀ (fourConsistentClosure f) := by
  have hstep : ∀ h : MultiRelNet V, leMrn f₀ h → leMrn f₀ (fourConsistentStep h) := by
    intro h hh x y r hr
    rw [mem_fourConsistentStep_iff]
    refine ⟨hh x y hr, fun a b c d hx hy => ?_⟩
    obtain ⟨g, hg, hgm, hxy⟩ := (h4 a b c d x hx y hy r).mp hr
    exact ⟨g, hg, fun u v => hh u.1 v.1 (hgm u v), hxy⟩
  have hiter : ∀ k, leMrn f₀ (fourConsistentStep^[k] f) := by
    intro k
    induction k with
    | zero => exact hle
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  rw [fourConsistentClosure_eq_iterate]
  exact hiter _

/-! ### 1. Example 1 (`ex:ChainsAndLinks`, `main.tex:440-502`) -/

/-- The 10-variable TOP of Example 1 (`main.tex:492`), indexing `(a_1,b_1,...,a_5,b_5)` as
`0,1,...,8,9`. -/
@[instance_reducible]
public def ex1P : PartialOrder (Fin 10) := poOfLayer fun i => i.val / 2

/-- The multi-relational network of Example 1 (`main.tex:493-496`), already closed under `ex1P`. -/
public def ex1F : MultiRelNet (Fin 10) := fun i j =>
  if i = j then {.eq}
  else if i.val / 2 = j.val / 2 then {.lt, .gt}
  else if (i.val = 1 ∧ j.val = 5) ∨ (i.val = 2 ∧ j.val = 4) ∨ (i.val = 3 ∧ j.val = 5) ∨
      (i.val = 4 ∧ j.val = 7) ∨ (i.val = 5 ∧ j.val = 9) then {.lt}
  else if (j.val = 1 ∧ i.val = 5) ∨ (j.val = 2 ∧ i.val = 4) ∨ (j.val = 3 ∧ i.val = 5) ∨
      (j.val = 4 ∧ i.val = 7) ∨ (j.val = 5 ∧ i.val = 9) then {.gt}
  else if (i.val = 0 ∧ j.val = 6) ∨ (j.val = 0 ∧ i.val = 6) ∨
      (i.val = 2 ∧ j.val = 8) ∨ (j.val = 2 ∧ i.val = 8) then {.par}
  else if i.val / 2 < j.val / 2 then {.lt, .par}
  else {.gt, .par}

private theorem composePO_ex1P_ex1F : composePO ex1P ex1F = ex1F := by
  funext i j; ext r
  rw [mem_composePO_iff, and_iff_left_iff_imp]
  intro hr
  rw [ex1P, inducedRel_poOfLayer]
  fin_cases i <;> fin_cases j <;> cases r <;> simp [ex1F] at hr ⊢

/-- **Example 1 (`ex:ChainsAndLinks`, `main.tex:440-502`)**:
With `a_i = 2*(i-1)` and `b_i = 2*(i-1)+1`, the network `ex1F` on `ex1P` has the five links
`[(b1,a1)]`, `[(b2,a2),(b3,a3)]`, `[(a3,b3)]`, `[(a4,b4)]`, `[(a5,b5)]`, the two chains
`[[(b1,a1)], [(a3,b3)], [(a4,b4)]]` (head `a1`, tail `a4`) and
`[[(b2,a2),(b3,a3)], [(a5,b5)]]` (head `a2`, tail `a5`), and the two links `[(b2,a2),(b3,a3)]`
and `[(a3,b3)]` overlap in opposite directions. -/
public theorem example1_links_and_chains :
    IsTOP ex1P ∧
    IsLink ex1P ex1F [(1, 0)] ∧
    IsLink ex1P ex1F [(3, 2), (5, 4)] ∧
    IsLink ex1P ex1F [(4, 5)] ∧
    IsLink ex1P ex1F [(6, 7)] ∧
    IsLink ex1P ex1F [(8, 9)] ∧
    IsChain ex1P ex1F 0 6 [[(1, 0)], [(4, 5)], [(6, 7)]] ∧
    IsChain ex1P ex1F 2 8 [[(3, 2), (5, 4)], [(8, 9)]] ∧
    LinksOverlapOpposite ([(3, 2), (5, 4)] : List (Fin 10 × Fin 10)) [(4, 5)] := by
  have htop : IsTOP ex1P := isTOP_poOfLayer _ fun a b c hba hca hab hac => by
    have : b.val ≠ a.val := fun h => hba (Fin.ext h)
    have : c.val ≠ a.val := fun h => hca (Fin.ext h)
    apply Fin.ext; omega
  have mkSing : ∀ p : Fin 10 × Fin 10, inducedRel ex1P p.1 p.2 = .par →
      (ex1F p.1 p.2).erase .eq = {.lt, .gt} → IsLink ex1P ex1F [p] := by
    intro p hpar hrel
    refine ⟨by simp, ?_, fun i hi j hj hij => by simp at hi hj; omega, ?_,
      fun i hi j hj hij => by simp at hi hj; omega,
      fun i hi j hj hij => by simp at hi hj; omega⟩
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hpar
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq
      rw [composePO_ex1P_ex1F]; exact hrel
  have hL1 : IsLink ex1P ex1F [(1, 0)] :=
    mkSing (1, 0) (by rw [ex1P, inducedRel_poOfLayer]; decide) (by decide)
  have hL2 : IsLink ex1P ex1F [(3, 2), (5, 4)] := by
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (rw [ex1P, inducedRel_poOfLayer]; decide)
    · intro i hi j hj hij
      have h0 : i = 0 ∧ j = 1 := by simp at hi hj; omega
      rcases h0 with ⟨rfl, rfl⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [composePO_ex1P_ex1F]
      rcases hp with rfl | rfl <;> decide
    · intro i hi j hj hij
      have h0 : i = 0 ∧ j = 1 := by simp at hi hj; omega
      rcases h0 with ⟨rfl, rfl⟩
      rw [composePO_ex1P_ex1F]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · intro i hi j hj hij
      have h0 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by simp at hi hj; omega
      rw [composePO_ex1P_ex1F]
      rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  have hL3 : IsLink ex1P ex1F [(4, 5)] :=
    mkSing (4, 5) (by rw [ex1P, inducedRel_poOfLayer]; decide) (by decide)
  have hL4 : IsLink ex1P ex1F [(6, 7)] :=
    mkSing (6, 7) (by rw [ex1P, inducedRel_poOfLayer]; decide) (by decide)
  have hL5 : IsLink ex1P ex1F [(8, 9)] :=
    mkSing (8, 9) (by rw [ex1P, inducedRel_poOfLayer]; decide) (by decide)
  refine ⟨htop, hL1, hL2, hL3, hL4, hL5, ?_, ?_, ⟨(5, 4), by simp, by simp⟩⟩
  · -- Chain 1: [[(1, 0)], [(4, 5)], [(6, 7)]] from 0 to 6
    refine ⟨by decide, by rw [composePO_ex1P_ex1F]; decide, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl
      · exact hL1
      · exact hL3
      · exact hL4
    · intro i hi p hp q hq
      have h : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases h with rfl | rfl <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hp hq;
         subst hp; subst hq; decide)
    · intro L₁ hL₁ first hfirst
      simp only [List.head?_cons, Option.some.injEq] at hL₁; subst hL₁
      simp only [List.head?_cons, Option.some.injEq] at hfirst; subst hfirst
      exact Or.inl rfl
    · intro L_last hLl last hlast
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hLl
      subst hLl
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact Or.inl rfl
    · intro i hi p hp q hq
      have h : i = 0 ∨ i = 1 := by simp at hi; omega
      rw [composePO_ex1P_ex1F]
      rcases h with rfl | rfl <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getLast?_singleton,
          List.head?_cons, Option.some.injEq] at hp hq;
         subst hp; subst hq; decide)
    · intro i hi j hj hij p hp q hq
      have h : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
        simp at hi hj; omega
      rw [composePO_ex1P_ex1F]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hp hq;
         subst hp; subst hq; decide)
  · -- Chain 2: [[(3, 2), (5, 4)], [(8, 9)]] from 2 to 8
    refine ⟨by decide, by rw [composePO_ex1P_ex1F]; decide, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact hL2
      · exact hL5
    · intro i hi p hp q hq
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons,
        List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> (subst hq; decide)
    · intro L₁ hL₁ first hfirst
      simp only [List.head?_cons, Option.some.injEq] at hL₁; subst hL₁
      simp only [List.head?_cons, Option.some.injEq] at hfirst; subst hfirst
      exact Or.inl rfl
    · intro L_last hLl last hlast
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hLl
      subst hLl
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact Or.inl rfl
    · intro i hi p hp q hq
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rw [composePO_ex1P_ex1F]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getLast?_cons_cons,
        List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hp hq
      subst hp; subst hq; decide
    · intro i hi j hj hij p hp q hq
      have h : i = 0 ∧ j = 1 := by simp at hi hj; omega
      rcases h with ⟨rfl, rfl⟩; rw [composePO_ex1P_ex1F]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons,
        List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> (subst hq; decide)

/-! ### 2. Counterexample to Literal Rule 2 Sign (`def:R_partial`, `main.tex:655`) -/

/-- **Counterexample to literal `def:R_partial` Rule 2 (`main.tex:655`)**:
On a 2-variable TOP `P` (`0 ∥_P 1`) with 4-consistent consistent network `f(0, 1) = {>}`,
`f(1, 0) = {<}`, the literal condition `< ∉ (P ∘ f)(0, 1)` holds, yet orienting `0 <_P 1` yields
an inconsistent network. -/
public theorem rPartial_literal_rule2_unsound :
    let P : PartialOrder (Fin 2) := poOfLayer (fun _ => 0)
    let f : MultiRelNet (Fin 2) := fun i j =>
      if i = j then {.eq} else if i = 0 then {.gt} else {.lt}
    ∃ (hTOP : IsTOP P) (hpar : inducedRel P 0 1 = .par),
      composePO P f = f ∧
      IsFourConsistent f ∧
      IsConsistentMultiRelNet f ∧
      PotRel.lt ∉ composePO P f 0 1 ∧
      ¬ IsConsistentMultiRelNet (composePO (orientPair P hTOP hpar) f) := by
  intro P f
  have hTOP : IsTOP P := isTOP_poOfLayer _ (by decide)
  have hpar : inducedRel P 0 1 = .par := by rw [inducedRel_poOfLayer]; decide
  have hPf : composePO P f = f := by
    funext i j; ext r
    rw [mem_composePO_iff, and_iff_left_iff_imp]
    intro hr
    fin_cases i <;> fin_cases j <;> cases r <;> simp [P, f, inducedRel_poOfLayer] at hr ⊢
  have hcons : IsConsistentMultiRelNet f := by
    let g : RelNet (Fin 2) := relOfMask (fun i => if i = 0 then 3 else 1)
    refine ⟨g, isConsistentRelNet_relOfMask _, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> decide
  have h4 : IsFourConsistent f := by
    intro a b c d x hx y hy r
    constructor
    · intro hr
      rcases hcons with ⟨g, ⟨S, PS, φ, hφ⟩, hgm⟩
      have heq : g x y = r := by
        have h1 := hgm x y
        fin_cases x <;> fin_cases y <;> simp [f] at hr h1 <;> simpa [hr] using h1
      exact ⟨fun u v => g u.1 v.1, ⟨S, PS, fun u => φ u.1, fun u v => hφ u.1 v.1⟩,
        fun u v => hgm u.1 v.1, heq⟩
    · rintro ⟨g, _, hgm, rfl⟩
      exact hgm ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨hTOP, hpar, hPf, h4, hcons, ?_, ?_⟩
  · rw [hPf]; decide
  · rintro ⟨g, ⟨S, PS, φ, hφ⟩, hgm⟩
    have h01 := hgm 0 1
    have hor : inducedRel (orientPair P hTOP hpar) 0 1 = .lt := by
      rw [inducedRel_eq_lt_iff]
      exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => by
        rcases h with hle | ⟨h1, _⟩
        · exact ((inducedRel_eq_par_iff P 0 1).mp hpar).2 hle
        · exact absurd h1 (by decide)⟩
    rw [mem_composePO_iff, hor] at h01
    have hgt : g 0 1 = .gt := by simpa [f] using h01.1
    exact h01.2.1 rfl hgt

/-! ### 3. Vacuity of Standalone Literal Rule 3 (`def:R_partial`, `main.tex:657`) -/

/-- **Vacuity of standalone literal `def:R_partial` Rule 3 (`main.tex:657`)**:
In any partial order `P` and symmetric multi-relational network `f`, reversing any link `L`
produces a valid link `L.map Prod.swap` that overlaps `L` in the opposite direction. Hence the
literal condition "every link overlapping `L` overlaps in the same direction" never holds. -/
public theorem rPartial_literal_rule3_inert {V : Type*} (P : PartialOrder V)
    (f : MultiRelNet V) (hsym : ∀ x y r, r ∈ f x y ↔ r.inv ∈ f y x)
    (L : List (V × V)) (hL : IsLink P f L) :
    IsLink P f (L.map Prod.swap) ∧ LinksOverlapOpposite L (L.map Prod.swap) := by
  have hsym_Pf : ∀ x y r, r ∈ composePO P f x y ↔ r.inv ∈ composePO P f y x := by
    intro x y r
    rw [mem_composePO_iff, mem_composePO_iff, inducedRel_swap, hsym x y r]
    cases r <;> cases h : inducedRel P y x <;> simp
  have hswap_erase : ∀ x y,
      (composePO P f x y).erase .eq = {.lt, .gt} ↔
      (composePO P f y x).erase .eq = {.lt, .gt} := by
    have hdir : ∀ x y, (composePO P f x y).erase .eq = {.lt, .gt} →
        (composePO P f y x).erase .eq = {.lt, .gt} := by
      intro x y h; ext r
      have hr : r ∈ (composePO P f y x).erase .eq ↔ r.inv ∈ (composePO P f x y).erase .eq := by
        rw [Finset.mem_erase, Finset.mem_erase, ← hsym_Pf]
        cases r <;> simp
      rw [hr, h]; cases r <;> decide
    intro x y
    exact ⟨hdir x y, hdir y x⟩
  rcases hL with ⟨hne, hpar, hlt, hpair, hsame, hcross⟩
  refine ⟨⟨by simpa using hne, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨⟨q1, q2⟩, hq, rfl⟩
    dsimp only [Prod.swap]
    rw [inducedRel_swap, hpar (q1, q2) hq]; rfl
  · intro i hi j hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, Prod.swap]
    exact (hlt i hi j hj hij).symm
  · intro p hp
    rcases List.mem_map.mp hp with ⟨⟨q1, q2⟩, hq, rfl⟩
    dsimp only [Prod.swap]
    exact (hswap_erase q1 q2).mp (hpair (q1, q2) hq)
  · intro i hi j hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, Prod.swap]
    exact (hsame i hi j hj hij).symm
  · intro i hi j hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, Prod.swap]
    exact (hsym_Pf L[j].1 L[i].2 .par).mp (hcross j hj i hi hij.symm)
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨p, hp, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

/-! ### 4. Counterexample to Rule 3 under Equality (`main.tex:657, 797-800`) -/

/-- The 23-variable TOP `P23` of the Rule-3 equality counterexample. -/
private def p23Layer (i : Fin 23) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 | 2 => 1
  | 19 => 10
  | 20 | 21 => 11
  | 22 => 12
  | k => 2 + (k - 3) / 2

/-- The 23-variable TOP `p23` of the Rule-3 equality counterexample. -/
@[instance_reducible]
public def p23 : PartialOrder (Fin 23) := poOfLayer p23Layer

/-- Base multi-relational network `f23Raw` on `Fin 23` before taking 4-consistent closure. -/
private def f23RawEdge (i j : Fin 23) : Finset PotRel :=
  let a := i.val
  let b := j.val
  if a = b then {.eq}
  else if (a = 1 ∧ b = 2) ∨ (a = 20 ∧ b = 21) then {.lt, .gt}
  else if (a = 1 ∧ b = 4) ∨ (a = 3 ∧ b = 12) ∨ (a = 11 ∧ b = 19) ∨
      (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 10) ∨
      (a = 12 ∧ b = 16) ∨ (a = 12 ∧ b = 17) ∨ (a = 13 ∧ b = 15) ∨ (a = 14 ∧ b = 18) then
    {.lt, .eq}
  else if (a = 1 ∧ b = 19) ∨
      (a = 3 ∧ b = 7) ∨ (a = 3 ∧ b = 10) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 8) ∨
      (a = 11 ∧ b = 15) ∨ (a = 11 ∧ b = 18) ∨ (a = 13 ∧ b = 17) ∨ (a = 14 ∧ b = 16) then
    {.par, .eq}
  else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 21) ∨ (a = 20 ∧ b = 22) then {.lt}
  else if a = 0 ∧ b = 22 then {.par}
  else if (a = 3 ∧ b = 4) ∨ (a = 5 ∧ b = 6) ∨ (a = 7 ∧ b = 8) ∨ (a = 9 ∧ b = 10) ∨
      (a = 11 ∧ b = 12) ∨ (a = 13 ∧ b = 14) ∨ (a = 15 ∧ b = 16) ∨ (a = 17 ∧ b = 18) then
    {.lt, .gt, .eq}
  else if p23Layer i < p23Layer j then {.lt, .par, .eq}
  else {.lt, .gt, .par, .eq}

private def f23Raw : MultiRelNet (Fin 23) := fun i j =>
  if i.val ≤ j.val then f23RawEdge i j else PotRel.invSet (f23RawEdge j i)

/-- The 4-consistent multi-relational network `f23` of the Rule-3 equality counterexample. -/
public noncomputable def f23 : MultiRelNet (Fin 23) := fourConsistentClosure f23Raw

/-- The 29 partial-poset witness family `(dropGroup, masks)` on `Fin 23` certifying 4-consistency
of a subnetwork `f23Sub ≤ f23Raw`. Drop group `0` is empty (`∅`); groups `1..10` are the 10
pairwise-disjoint drop sets `{5,6}, {7,8}, {9,10}, {13,14}, {15,16}, {17,18}, {3}, {4}, {11}, {12}`.
-/
private def f23GroupOf (t : Fin 29) : Fin 11 :=
  match t.val with
  | 0 => 0
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
  | 7 => 7 | 8 => 8 | 9 => 8 | 10 => 7 | 11 => 8 | 12 => 7 | 13 => 7 | 14 => 8
  | 15 => 7 | 16 => 7 | 17 => 7 | 18 => 10 | 19 => 8 | 20 => 9 | 21 => 9 | 22 => 9
  | 23 => 10 | 24 => 7 | 25 => 7 | 26 => 7 | 27 => 8 | _ => 9

private def f23DropMem (g : Fin 11) (i : Fin 23) : Bool :=
  match g.val with
  | 1 => i.val == 5 || i.val == 6
  | 2 => i.val == 7 || i.val == 8
  | 3 => i.val == 9 || i.val == 10
  | 4 => i.val == 13 || i.val == 14
  | 5 => i.val == 15 || i.val == 16
  | 6 => i.val == 17 || i.val == 18
  | 7 => i.val == 3
  | 8 => i.val == 4
  | 9 => i.val == 11
  | 10 => i.val == 12
  | _ => false

private def f23V1Mask (k : Fin 25) : List ℕ :=
  match k.val with
  | 0 => [1, 2, 7, 0, 0, 8, 31, 103, 64, 33154, 258, 512, 1536, 2560, 6914, 8450, 26370, 33154]
  | 1 => [1, 2, 7, 536, 16, 0, 0, 119, 80, 33154, 258, 536, 1560, 2584, 6938, 8450, 26394, 33154]
  | 2 => [1, 2, 7, 8, 24, 40, 111, 0, 0, 33154, 258, 512, 1536, 2560, 6914, 8450, 26370, 33154]
  | 3 => [1, 7, 5, 8, 24, 40, 109, 133, 413, 512, 1543, 0, 0, 2048, 7687, 26119, 16384, 33280]
  | 4 => [1, 7, 5, 8, 24, 40, 109, 133, 413, 512, 1543, 6144, 4096, 0, 0, 30215, 20480, 33280]
  | 5 => [1, 7, 5, 8, 24, 40, 109, 133, 413, 512, 1543, 2048, 6144, 10240, 28167, 0, 0, 33280]
  | 6 => [1, 0, 35, 12, 8, 63, 35, 235, 136, 130816, 130816, 130816, 130816, 130816, 130816,
    130816, 130816, 130816]
  | 7 => [1, 2, 0, 4, 12, 20, 55, 65, 205, 66306, 514, 1024, 3072, 5120, 13826, 16898, 52738,
    66306]
  | 8 => [1, 2, 0, 12, 8, 61, 33, 203, 136, 66306, 514, 1024, 3072, 5120, 13826, 16898, 52738,
    66306]
  | 9 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 66304, 512, 3084, 2048, 15884, 8704, 51712, 34816,
    66304]
  | 10 => [1, 514, 0, 4, 12, 20, 53, 65, 205, 66306, 514, 1036, 3084, 5132, 13838, 16898, 52750,
    66306]
  | 11 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 66304, 512, 1024, 3084, 5120, 13824, 16896, 52748,
    66304]
  | 12 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 66304, 512, 1024, 3072, 5120, 13836, 16896, 52736,
    66304]
  | 13 => [1, 514, 0, 4, 12, 20, 53, 65, 205, 66306, 514, 3072, 2048, 15874, 8706, 51714, 34816,
    66306]
  | 14 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 768, 512, 1024, 3072, 5120, 14080, 16896, 52736,
    66304]
  | 15 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 768, 512, 3072, 2048, 15872, 8704, 51968, 34816,
    66304]
  | 16 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 66304, 512, 1024, 3072, 5120, 13824, 16896, 52739,
    66304]
  | 17 => [1, 7, 5, 24, 16, 125, 69, 405, 272, 66048, 0, 1024, 3072, 5120, 13319, 16391, 52231,
    66048]
  | 18 => [1, 130818, 0, 12, 8, 61, 33, 233, 136, 130818, 130818, 130818, 130818, 130818, 130818,
    130818, 130818, 130818]
  | 19 => [1, 519, 5, 24, 16, 125, 69, 469, 272, 0, 519, 1024, 3072, 5120, 13831, 16903, 52743,
    65536]
  | 20 => [1, 8711, 5, 8, 24, 40, 109, 133, 413, 0, 8711, 3072, 2048, 15879, 8711, 59911, 34816,
    65536]
  | 21 => [1, 519, 5, 8, 24, 40, 109, 133, 413, 0, 519, 1032, 3080, 5128, 13839, 16903, 52751,
    65536]
  | 22 => [1, 8199, 5, 8, 24, 40, 109, 133, 413, 66048, 0, 3072, 2048, 15367, 8199, 59399, 34816,
    66048]
  | 23 => [1, 0, 3, 4, 12, 20, 55, 67, 207, 66304, 512, 3072, 2048, 15875, 8704, 51712, 34816,
    66304]
  | _ => [1, 0, 3, 4, 12, 20, 55, 67, 207, 66304, 512, 3072, 2048, 15872, 8704, 59904, 34816,
    66304]

private def f23Lift (k : Fin 25) (mode2 : Bool) (i : Fin 23) : ℕ :=
  match i.val with
  | 0 => 262144
  | 2 => 786433
  | 20 => if mode2 then 3145729 else 1048576
  | 21 => if mode2 then 2097153 else 3145729
  | 22 => if mode2 then 7340033 else 5242880
  | 1 => (f23V1Mask k).getD 0 0
  | v => (f23V1Mask k).getD (v - 2) 0

private def f23Mask (t : Fin 29) (i : Fin 23) : ℕ :=
  if t.val = 0 then
    match i.val with
    | 0 => 1 | 2 => 5 | 20 => 8 | 21 => 31 | 22 => 40 | _ => 7
  else if h : t.val < 26 then f23Lift ⟨t.val - 1, by omega⟩ false i
  else if t.val = 26 then f23Lift ⟨6, by omega⟩ true i
  else if t.val = 27 then f23Lift ⟨7, by omega⟩ true i
  else f23Lift ⟨19, by omega⟩ true i

/-- Fast 4-bit encoding of `f23Raw i j` for `i < j` (`bit 0 = .lt, 1 = .gt, 2 = .par, 3 = .eq`). -/
private def f23RelBit : PotRel → ℕ
  | .lt => 1
  | .gt => 2
  | .par => 4
  | .eq => 8

private def f23RawBits (i j : Fin 23) : ℕ :=
  let a := i.val; let b := j.val
  if a = b then 8
  else if (a = 1 ∧ b = 2) ∨ (a = 20 ∧ b = 21) then 3
  else if (a = 1 ∧ b = 4) ∨ (a = 3 ∧ b = 12) ∨ (a = 11 ∧ b = 19) ∨
      (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 10) ∨
      (a = 12 ∧ b = 16) ∨ (a = 12 ∧ b = 17) ∨ (a = 13 ∧ b = 15) ∨ (a = 14 ∧ b = 18) then 9
  else if (a = 1 ∧ b = 19) ∨
      (a = 3 ∧ b = 7) ∨ (a = 3 ∧ b = 10) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 8) ∨
      (a = 11 ∧ b = 15) ∨ (a = 11 ∧ b = 18) ∨ (a = 13 ∧ b = 17) ∨ (a = 14 ∧ b = 16) then 12
  else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 21) ∨ (a = 20 ∧ b = 22) then 1
  else if a = 0 ∧ b = 22 then 4
  else if (a = 3 ∧ b = 4) ∨ (a = 5 ∧ b = 6) ∨ (a = 7 ∧ b = 8) ∨ (a = 9 ∧ b = 10) ∨
      (a = 11 ∧ b = 12) ∨ (a = 13 ∧ b = 14) ∨ (a = 15 ∧ b = 16) ∨ (a = 17 ∧ b = 18) then 11
  else if p23Layer i < p23Layer j then 13
  else 15

private theorem f23RawBits_spec (i j : Fin 23) (hij : i.val ≤ j.val) (r : PotRel) :
    (f23RawBits i j &&& f23RelBit r ≠ 0) ↔ r ∈ f23Raw i j := by
  have h : ∀ i j : Fin 23, i.val ≤ j.val → ∀ r : PotRel,
      (f23RawBits i j &&& f23RelBit r ≠ 0) ↔ r ∈ f23Raw i j := by decide
  exact h i j hij r

private def f23ValidAll : Bool :=
  (List.finRange 29).all fun t =>
    let g := f23GroupOf t
    (List.finRange 23).all fun i =>
      f23DropMem g i ||
      (List.finRange 23).all fun j =>
        decide (j.val ≤ i.val) || f23DropMem g j ||
        decide (f23RawBits i j &&& f23RelBit (relOfMask (f23Mask t) i j) ≠ 0)

private theorem f23ValidAll_eq_true : f23ValidAll = true := by decide

/-- One-step update of the 4-relation group bitmask accumulator for `(i, j)`. -/
private def f23MaskStep (i j : Fin 23) (acc : ℕ × ℕ × ℕ × ℕ) (t : Fin 29) :
    ℕ × ℕ × ℕ × ℕ :=
  let g := f23GroupOf t
  if f23DropMem g i || f23DropMem g j then acc
  else
    let bit := 1 <<< g.val
    match relOfMask (f23Mask t) i j with
    | .lt => (acc.1 ||| bit, acc.2.1, acc.2.2.1, acc.2.2.2)
    | .gt => (acc.1, acc.2.1 ||| bit, acc.2.2.1, acc.2.2.2)
    | .par => (acc.1, acc.2.1, acc.2.2.1 ||| bit, acc.2.2.2)
    | .eq => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 ||| bit)

/-- Bitmask `gmask` of groups in `0..10` realizing `(i, j, r)` (for `i < j`), computed in a single
pass over `t : Fin 29`. -/
private def f23GroupMask4 (i j : Fin 23) : ℕ × ℕ × ℕ × ℕ :=
  (List.finRange 29).foldl (f23MaskStep i j) (0, 0, 0, 0)

private def f23Pop11 (m : ℕ) : ℕ :=
  (List.range 11).foldl (fun c k => if (m >>> k) &&& 1 == 1 then c + 1 else c) 0

private def f23MaskOk (m : ℕ) : Bool :=
  m == 0 || (m &&& 1 == 1) || decide (f23Pop11 m ≥ 3)

private def f23CoverAll : Bool :=
  (List.finRange 23).all fun i =>
    (List.finRange 23).all fun j =>
      if decide (j.val ≤ i.val) then true
      else
        let ms := f23GroupMask4 i j
        f23MaskOk ms.1 && f23MaskOk ms.2.1 && f23MaskOk ms.2.2.1 && f23MaskOk ms.2.2.2

private theorem f23CoverAll_eq_true : f23CoverAll = true := by decide

private def f23Sub : MultiRelNet (Fin 23) := fun i j =>
  Finset.univ.filter fun r =>
    ∃ t : Fin 29, f23DropMem (f23GroupOf t) i = false ∧
      f23DropMem (f23GroupOf t) j = false ∧ relOfMask (f23Mask t) i j = r

private theorem relOfMask_swap {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) :
    relOfMask m j i = (relOfMask m i j).inv := by
  rw [← relOfMask_eq_inducedRel, ← relOfMask_eq_inducedRel, inducedRel_swap]

private theorem f23Raw_symm (i j : Fin 23) (r : PotRel) :
    r ∈ f23Raw j i ↔ r.inv ∈ f23Raw i j := by
  unfold f23Raw
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · simp only [show ¬ (j.val ≤ i.val) by omega, show i.val ≤ j.val by omega, ↓reduceIte,
      PotRel.mem_invSet]
  · have : i = j := Fin.ext heq; subst this
    simp only [le_rfl, ↓reduceIte]
    have hself : f23RawEdge i i = {.eq} := by simp [f23RawEdge]
    rw [hself]; cases r <;> decide
  · simp only [show j.val ≤ i.val by omega, show ¬ (i.val ≤ j.val) by omega, ↓reduceIte,
      PotRel.mem_invSet]
    have : r.inv.inv = r := by cases r <;> rfl
    rw [this]

private theorem f23Sub_le_f23Raw : leMrn f23Sub f23Raw := by
  intro i j r hr
  rcases Finset.mem_filter.mp hr with ⟨_, t, hdi, hdj, hrel⟩
  have hv := f23ValidAll_eq_true
  simp only [f23ValidAll, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    decide_eq_true_eq] at hv
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · have h := hv t i; rw [hdi] at h
    have h' := (h.resolve_left (by simp)) j
    rw [hdj] at h'
    have hbit : f23RawBits i j &&& f23RelBit (relOfMask (f23Mask t) i j) ≠ 0 := by
      rcases h' with (h1 | h1) | h1
      · omega
      · simp at h1
      · exact h1
    rw [hrel] at hbit
    exact (f23RawBits_spec i j (le_of_lt hij) r).mp hbit
  · have : i = j := Fin.ext heq; subst this
    have hreq : r = .eq := by rw [← hrel]; simp [relOfMask]
    subst hreq; exact (f23RawBits_spec i i le_rfl .eq).mp (by simp [f23RawBits, f23RelBit])
  · have h := hv t j; rw [hdj] at h
    have h' := (h.resolve_left (by simp)) i
    rw [hdi] at h'
    have hbit : f23RawBits j i &&& f23RelBit (relOfMask (f23Mask t) j i) ≠ 0 := by
      rcases h' with (h1 | h1) | h1
      · omega
      · simp at h1
      · exact h1
    rw [relOfMask_swap, hrel] at hbit
    exact (f23Raw_symm j i r).mpr ((f23RawBits_spec j i (le_of_lt hji) r.inv).mp hbit)

private theorem f23Drop_disjoint {g₁ g₂ : Fin 11} (hg1 : g₁ ≠ 0) (hg2 : g₂ ≠ 0) (hne : g₁ ≠ g₂)
    (x : Fin 23) (h1 : f23DropMem g₁ x = true) (h2 : f23DropMem g₂ x = true) : False := by
  have h : ∀ g₁ g₂ : Fin 11, g₁ ≠ 0 → g₂ ≠ 0 → g₁ ≠ g₂ → ∀ x : Fin 23,
      ¬ (f23DropMem g₁ x = true ∧ f23DropMem g₂ x = true) := by decide
  exact h g₁ g₂ hg1 hg2 hne x ⟨h1, h2⟩

private def f23PickRel (r : PotRel) (ms : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  match r with | .lt => ms.1 | .gt => ms.2.1 | .par => ms.2.2.1 | .eq => ms.2.2.2

private theorem f23GroupMask4_testBit (i j : Fin 23) (r : PotRel) (g : Fin 11) :
    ((f23PickRel r (f23GroupMask4 i j) >>> g.val) &&& 1 == 1) = true ↔
      ∃ t : Fin 29, f23GroupOf t = g ∧ f23DropMem g i = false ∧ f23DropMem g j = false ∧
        relOfMask (f23Mask t) i j = r := by
  unfold f23GroupMask4
  have hstep_bit : ∀ (a : ℕ) (g' : Fin 11),
      (((a ||| (1 <<< g'.val)) >>> g.val) &&& 1 == 1) = true ↔
        (((a >>> g.val) &&& 1 == 1) = true ∨ g' = g) := by
    intro a g'
    simp only [beq_iff_eq, Nat.and_one_is_mod, Nat.shiftRight_or_distrib]
    have hbit : (((1 <<< g'.val) >>> g.val) % 2 = 1) ↔ g' = g := by
      fin_cases g <;> fin_cases g' <;> decide
    rw [Nat.or_mod_two_eq_one, hbit]
  have hgen : ∀ (ts : List (Fin 29)) (init : ℕ × ℕ × ℕ × ℕ),
      ((f23PickRel r (ts.foldl (f23MaskStep i j) init) >>> g.val) &&& 1 == 1) = true ↔
        (((f23PickRel r init >>> g.val) &&& 1 == 1) = true ∨
          ∃ t ∈ ts, f23GroupOf t = g ∧ f23DropMem g i = false ∧ f23DropMem g j = false ∧
            relOfMask (f23Mask t) i j = r) := by
    intro ts
    induction ts with
    | nil => intro init; simp
    | cons t rest ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp]
      unfold f23MaskStep
      dsimp only
      split_ifs with hd
      · simp only [Bool.or_eq_true] at hd
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨rfl, hdi, hdj, _⟩ | h)
          · exact Or.inl h
          · rcases hd with h1 | h2 <;> simp_all
          · exact Or.inr h
      · simp only [Bool.or_eq_true] at hd
        have ⟨hdi, hdj⟩ := not_or.mp hd
        have hdi' : f23DropMem (f23GroupOf t) i = false := by
          cases h : f23DropMem (f23GroupOf t) i <;> simp_all
        have hdj' : f23DropMem (f23GroupOf t) j = false := by
          cases h : f23DropMem (f23GroupOf t) j <;> simp_all
        have hone : ∀ (r' : PotRel),
            ((f23PickRel r (match r' with
              | .lt => (init.1 ||| 1 <<< (f23GroupOf t).val, init.2.1, init.2.2.1, init.2.2.2)
              | .gt => (init.1, init.2.1 ||| 1 <<< (f23GroupOf t).val, init.2.2.1, init.2.2.2)
              | .par => (init.1, init.2.1, init.2.2.1 ||| 1 <<< (f23GroupOf t).val, init.2.2.2)
              | .eq => (init.1, init.2.1, init.2.2.1, init.2.2.2 ||| 1 <<< (f23GroupOf t).val))
              >>> g.val) &&& 1 == 1) = true ↔
            (((f23PickRel r init >>> g.val) &&& 1 == 1) = true ∨
              (f23GroupOf t = g ∧ r' = r)) := by
          intro r'
          cases r' <;> cases r <;>
            simp only [f23PickRel, and_true, and_false, or_false, reduceCtorEq] <;>
            exact hstep_bit _ _
        rw [hone (relOfMask (f23Mask t) i j)]
        constructor
        · rintro ((h | ⟨rfl, rfl⟩) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, hdi', hdj', rfl⟩)
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨rfl, _, _, hr⟩ | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨rfl, hr⟩)
          · exact Or.inr h
  have h := hgen (List.finRange 29) (0, 0, 0, 0)
  have h0 : (((f23PickRel r (0, 0, 0, 0) >>> g.val) &&& 1 == 1) = true) ↔ False := by
    cases r <;> simp [f23PickRel]
  rw [h0, false_or] at h
  simpa [List.mem_finRange] using h

private theorem f23Pop11_eq_card (m : ℕ) :
    f23Pop11 m = ((List.finRange 11).filter fun g => (m >>> g.val) &&& 1 == 1).length := by
  unfold f23Pop11
  have hgen : ∀ (l : List ℕ) (c : ℕ),
      l.foldl (fun c k => if (m >>> k) &&& 1 == 1 then c + 1 else c) c =
        c + (l.filter fun k => (m >>> k) &&& 1 == 1).length := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons k rest ih =>
      intro c
      simp only [List.foldl_cons, List.filter_cons, ih]
      split_ifs
      · simp; omega
      · simp
  rw [hgen, zero_add]
  have hr : List.range 11 = (List.finRange 11).map Fin.val := by decide
  rw [hr, List.filter_map, List.length_map]
  rfl

private theorem f23Sub_isFourConsistent : IsFourConsistent f23Sub := by
  intro a b c d x hx y hy r
  constructor
  · intro hr
    rcases Finset.mem_filter.mp hr with ⟨_, t₀, hdi₀, hdj₀, hrel₀⟩
    -- Handle `x = y` immediately via global witness `t = 0`.
    by_cases hxy_eq : x = y
    · subst hxy_eq
      have hreq : r = .eq := by rw [← hrel₀]; simp [relOfMask]
      subst hreq
      refine ⟨fun u v => relOfMask (f23Mask 0) u.1 v.1,
        ⟨ℕ, natBitPO, fun u => f23Mask 0 u.1, fun u v => relOfMask_eq_inducedRel _ u.1 v.1⟩,
        fun u v => Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl, rfl, rfl⟩,
        by simp [relOfMask]⟩
    -- WLOG `x.val < y.val` (if `y.val < x.val`, swap and use `relOfMask_swap`).
    suffices hlt_case : ∀ (x' y' : Fin 23) (r' : PotRel),
        x' ∈ ({a, b, c, d} : Set (Fin 23)) → y' ∈ ({a, b, c, d} : Set (Fin 23)) →
        x'.val < y'.val →
        (∃ t : Fin 29, f23DropMem (f23GroupOf t) x' = false ∧
          f23DropMem (f23GroupOf t) y' = false ∧ relOfMask (f23Mask t) x' y' = r') →
        ∃ t : Fin 29, (∀ u ∈ ({a, b, c, d} : Set (Fin 23)), f23DropMem (f23GroupOf t) u = false) ∧
          relOfMask (f23Mask t) x' y' = r' by
      rcases lt_or_gt_of_ne (fun h => hxy_eq (Fin.ext h)) with hlt | hgt
      · obtain ⟨t, hdrop, hrel⟩ := hlt_case x y r hx hy hlt ⟨t₀, hdi₀, hdj₀, hrel₀⟩
        exact ⟨fun u v => relOfMask (f23Mask t) u.1 v.1,
          ⟨ℕ, natBitPO, fun u => f23Mask t u.1, fun u v => relOfMask_eq_inducedRel _ u.1 v.1⟩,
          fun u v => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hdrop u.1 u.2, hdrop v.1 v.2,
            rfl⟩,
          hrel⟩
      · obtain ⟨t, hdrop, hrel⟩ := hlt_case y x r.inv hy hx hgt
          ⟨t₀, hdj₀, hdi₀, by rw [relOfMask_swap, hrel₀]⟩
        refine ⟨fun u v => relOfMask (f23Mask t) u.1 v.1,
          ⟨ℕ, natBitPO, fun u => f23Mask t u.1, fun u v => relOfMask_eq_inducedRel _ u.1 v.1⟩,
          fun u v => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hdrop u.1 u.2, hdrop v.1 v.2,
            rfl⟩,
          ?_⟩
        dsimp only; rw [relOfMask_swap, hrel]; cases r <;> rfl
    intro x' y' r' hx' hy' hxy_lt ⟨t₁, hdx₁, hdy₁, hrel₁⟩
    have hcov := f23CoverAll_eq_true
    simp only [f23CoverAll, List.all_eq_true, List.mem_finRange, true_implies] at hcov
    have hc := hcov x' y'
    have hnle : decide (y'.val ≤ x'.val) = false := decide_eq_false (by omega)
    simp only [hnle, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
    set m := f23PickRel r' (f23GroupMask4 x' y')
    have hm_ok : f23MaskOk m = true := by
      cases r' with
      | lt => exact hc.1.1.1
      | gt => exact hc.1.1.2
      | par => exact hc.1.2
      | eq => exact hc.2
    set hits := (List.finRange 11).filter fun g => (m >>> g.val) &&& 1 == 1
    have hmem_hits : ∀ g : Fin 11, g ∈ hits ↔
        ∃ t : Fin 29, f23GroupOf t = g ∧ f23DropMem g x' = false ∧ f23DropMem g y' = false ∧
          relOfMask (f23Mask t) x' y' = r' := by
      intro g
      simp only [hits, List.mem_filter, List.mem_finRange, true_and]
      exact f23GroupMask4_testBit x' y' r' g
    have hg1_in : f23GroupOf t₁ ∈ hits := (hmem_hits _).mpr ⟨t₁, rfl, hdx₁, hdy₁, hrel₁⟩
    have hm_ne0 : (m == 0) = false := by
      have hbit : ((m >>> (f23GroupOf t₁).val) &&& 1 == 1) = true :=
        (List.mem_filter.mp hg1_in).2
      cases h : (m == 0)
      · rfl
      · have hm0 : m = 0 := beq_iff_eq.mp h; rw [hm0] at hbit; simp at hbit
    simp only [f23MaskOk, hm_ne0, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hm_ok
    have hex_g : ∃ g ∈ hits, ∀ u ∈ ({a, b, c, d} : Set (Fin 23)), f23DropMem g u = false := by
      rcases hm_ok with h0 | h3
      · exact ⟨0, List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h0⟩, fun _ _ => rfl⟩
      · rw [f23Pop11_eq_card] at h3
        by_contra hno
        have hnot : ∀ g ∈ hits, ∃ u ∈ ({a, b, c, d} : Set (Fin 23)), f23DropMem g u = true := by
          intro g hg; by_contra hnone
          refine hno ⟨g, hg, fun u hu => ?_⟩
          cases hdu : f23DropMem g u with
          | false => rfl
          | true => exact absurd ⟨u, hu, hdu⟩ hnone
        have h3' : hits.length ≥ 3 := h3
        have hnd : hits.Nodup := (List.nodup_finRange 11).filter _
        obtain ⟨g₁, g₂, g₃, h12, h13, h23, hg1, hg2, hg3⟩ :
            ∃ g₁ g₂ g₃, g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧ g₁ ∈ hits ∧ g₂ ∈ hits ∧ g₃ ∈ hits := by
          match hits, hnd, h3' with
          | [], _, h => simp at h
          | [_], _, h => simp at h
          | [_, _], _, h => simp at h
          | g₁ :: g₂ :: g₃ :: _, hnd', _ =>
            rw [List.nodup_cons, List.nodup_cons] at hnd'
            refine ⟨g₁, g₂, g₃, ?_, ?_, ?_, by simp, by simp, by simp⟩
            · intro h; subst h; exact hnd'.1 (by simp)
            · intro h; subst h; exact hnd'.1 (by simp)
            · intro h; subst h; exact hnd'.2.1 (by simp)
        have hgz : ∀ g ∈ hits, g ≠ 0 := by
          intro g hg h0; subst h0
          obtain ⟨u, _, hdu⟩ := hnot 0 hg; simp [f23DropMem] at hdu
        obtain ⟨u₁, hu₁, hdu₁⟩ := hnot g₁ hg1
        obtain ⟨u₂, hu₂, hdu₂⟩ := hnot g₂ hg2
        obtain ⟨u₃, hu₃, hdu₃⟩ := hnot g₃ hg3
        have hux : ∀ g u, g ∈ hits → f23DropMem g u = true → u ≠ x' ∧ u ≠ y' := by
          intro g u hg hdu
          obtain ⟨_, _, hdx, hdy, _⟩ := (hmem_hits g).mp hg
          exact ⟨fun h => by subst h; rw [hdx] at hdu; simp at hdu,
                 fun h => by subst h; rw [hdy] at hdu; simp at hdu⟩
        have hu12 : u₁ ≠ u₂ := fun h => by
          subst h; exact f23Drop_disjoint (hgz g₁ hg1) (hgz g₂ hg2) h12 u₁ hdu₁ hdu₂
        have hu13 : u₁ ≠ u₃ := fun h => by
          subst h; exact f23Drop_disjoint (hgz g₁ hg1) (hgz g₃ hg3) h13 u₁ hdu₁ hdu₃
        have hu23 : u₂ ≠ u₃ := fun h => by
          subst h; exact f23Drop_disjoint (hgz g₂ hg2) (hgz g₃ hg3) h23 u₂ hdu₂ hdu₃
        have h3_le : ({u₁, u₂, u₃} : Finset (Fin 23)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hu23
          · simp [hu12, hu13]
        have h5_sub : ({x', y', u₁, u₂, u₃} : Finset (Fin 23)) ⊆ {a, b, c, d} := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · simpa using hx'
          · simpa using hy'
          · simpa using hu₁
          · simpa using hu₂
          · simpa using hu₃
        have hcard5 : ({x', y', u₁, u₂, u₃} : Finset (Fin 23)).card = 5 := by
          have hx_ne := hux g₁ u₁ hg1 hdu₁
          have hx_ne2 := hux g₂ u₂ hg2 hdu₂
          have hx_ne3 := hux g₃ u₃ hg3 hdu₃
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, h3_le]
          · simp [Ne.symm hx_ne.2, Ne.symm hx_ne2.2, Ne.symm hx_ne3.2]
          · simp [show x' ≠ y' from fun h => by subst h; omega,
              Ne.symm hx_ne.1, Ne.symm hx_ne2.1, Ne.symm hx_ne3.1]
        have hcard4 : ({a, b, c, d} : Finset (Fin 23)).card ≤ 4 := by
          calc ({a, b, c, d} : Finset (Fin 23)).card
              ≤ ({b, c, d} : Finset (Fin 23)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c, d} : Finset (Fin 23)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) _
            _ ≤ ({d} : Finset (Fin 23)).card + 1 + 1 + 1 :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
            _ = 4 := by simp
        have := Finset.card_le_card h5_sub
        omega
    rcases hex_g with ⟨g, hg, hdrop⟩
    obtain ⟨t, rfl, _, _, hrel⟩ := (hmem_hits g).mp hg
    exact ⟨t, hdrop, hrel⟩
  · rintro ⟨g, _, hgm, rfl⟩
    exact hgm ⟨x, hx⟩ ⟨y, hy⟩

private theorem f23Sub_le_f23 : leMrn f23Sub f23 :=
  le_fourConsistentClosure_of_isFourConsistent f23Sub_isFourConsistent f23Sub_le_f23Raw

private theorem f23_le_f23Raw : leMrn f23 f23Raw := fourConsistentClosure_le f23Raw

private theorem mem_f23_of_sub {i j : Fin 23} {r : PotRel} (t : Fin 29)
    (hi : f23DropMem (f23GroupOf t) i = false) (hj : f23DropMem (f23GroupOf t) j = false)
    (hrel : relOfMask (f23Mask t) i j = r) : r ∈ f23 i j :=
  f23Sub_le_f23 i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hi, hj, hrel⟩)

private theorem composePO_p23_f23_eq : composePO p23 f23 = f23 := by
  have hraw : composePO p23 f23Raw = f23Raw := by
    have hmono : ∀ a b : Fin 23, a.val ≤ b.val → p23Layer a ≤ p23Layer b := by decide
    have hnogt : ∀ a b : Fin 23, a.val < b.val → p23Layer a < p23Layer b →
        f23RawBits a b &&& f23RelBit .gt = 0 := by decide
    funext i j; ext r
    rw [mem_composePO_iff, and_iff_left_iff_imp]
    intro hr
    rw [p23, inducedRel_poOfLayer]
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      by_cases h1 : i = j
      · simp [h1] at hlt
      · simp only [h1, ↓reduceIte] at hlt
        by_cases h2 : p23Layer i < p23Layer j
        · rintro rfl
          have hij : i.val < j.val := by
            by_contra hge; have := hmono j i (by omega); omega
          have hbit := (f23RawBits_spec i j (le_of_lt hij) .gt).mpr hr
          exact hbit (hnogt i j hij h2)
        · simp only [h2, ↓reduceIte] at hlt
          by_cases h3 : p23Layer j < p23Layer i <;> simp [h3] at hlt
    · intro hgt
      by_cases h1 : i = j
      · simp [h1] at hgt
      · simp only [h1, ↓reduceIte] at hgt
        by_cases h2 : p23Layer i < p23Layer j
        · simp [h2] at hgt
        · simp only [h2, ↓reduceIte] at hgt
          by_cases h3 : p23Layer j < p23Layer i
          · rintro rfl
            have hji : j.val < i.val := by
              by_contra hge; have := hmono i j (by omega); omega
            have hr' : PotRel.gt ∈ f23Raw j i := (f23Raw_symm j i .lt).mp hr
            have hbit := (f23RawBits_spec j i (le_of_lt hji) .gt).mpr hr'
            exact hbit (hnogt j i hji h3)
          · simp [h3] at hgt
    · intro heq
      have hij : i = j := by
        by_cases h1 : i = j
        · exact h1
        · simp only [h1, ↓reduceIte] at heq
          split_ifs at heq
      subst hij
      have hbit := (f23RawBits_spec i i le_rfl r).mpr hr
      cases r <;> simp [f23RawBits, f23RelBit] at hbit ⊢
  exact composePO_eq_self_of_le f23_le_f23Raw hraw

/-- Algebraic proof that orienting `1 < 2` in `p23 ∘ f23` is unsatisfiable. -/
private theorem not_consistent_f23_orient12
    (hTOP : IsTOP p23) (h12 : inducedRel p23 1 2 = .par) :
    ¬ IsConsistentMultiRelNet (composePO (orientPair p23 hTOP h12) f23) := by
  rintro ⟨g, ⟨S, PS, φ, hφ⟩, hgm⟩
  let _ : PartialOrder S := PS
  have hmem : ∀ i j : Fin 23, g i j ∈ f23Raw i j :=
    fun i j => f23_le_f23Raw i j (composePO_le _ _ i j (hgm i j))
  have hle_of : ∀ i j : Fin 23, g i j ∈ ({.lt, .eq} : Finset PotRel) → PS.le (φ i) (φ j) := by
    intro i j hij
    rw [← hφ] at hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with hlt | heq
    · exact le_of_lt ((inducedRel_eq_lt_iff PS _ _).mp hlt)
    · exact ((inducedRel_eq_eq_iff PS _ _).mp heq).le
  have hlt_of : ∀ i j : Fin 23, g i j = .lt → PS.lt (φ i) (φ j) := by
    intro i j hij; rw [← hφ] at hij; exact (inducedRel_eq_lt_iff PS _ _).mp hij
  have hnot_lt_of : ∀ i j : Fin 23, g i j ∈ ({.par, .eq} : Finset PotRel) →
      ¬ PS.lt (φ i) (φ j) := by
    intro i j hij hlt
    rw [← hφ] at hij
    have h := (inducedRel_eq_lt_iff PS _ _).mpr hlt
    rw [h] at hij
    exact absurd hij (by decide)
  have hnot_gt_of : ∀ i j : Fin 23, g i j ∈ ({.lt, .par, .eq} : Finset PotRel) →
      ¬ PS.lt (φ j) (φ i) := by
    intro i j hij hlt
    rw [← hφ] at hij
    have h := (inducedRel_eq_gt_iff PS _ _).mpr hlt
    rw [h] at hij
    exact absurd hij (by decide)
  -- Step 1: `φ 1 < φ 2` (from `orientPair p23 hTOP h12` and `f23Raw 1 2 = {.lt, .gt}`).
  have h1_lt_2 : PS.lt (φ 1) (φ 2) := by
    have h0 := hgm 1 2
    have hor : inducedRel (orientPair p23 hTOP h12) 1 2 = .lt := by
      rw [inducedRel_eq_lt_iff]
      exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => by
        rcases h with hle | ⟨h1, _⟩
        · exact ((inducedRel_eq_par_iff p23 1 2).mp h12).2 hle
        · exact absurd h1 (by decide)⟩
    have hraw12 : f23Raw 1 2 = {.lt, .gt} := by decide
    have hf12 : f23 1 2 ⊆ {.lt, .gt} := fun r hr => hraw12 ▸ f23_le_f23Raw 1 2 hr
    rw [mem_composePO_iff, hor] at h0
    have h1 := hf12 h0.1
    have h2 := h0.2.1 rfl
    have hlt_g : g 1 2 = .lt := by
      cases hg : g 1 2 <;> simp [hg] at h1 h2
      rfl
    exact hlt_of 1 2 hlt_g
  -- Step 2: `φ 1 < φ 4` (since `g 1 4 ∈ {.lt, .eq}` and `φ 1 = φ 4` contradicts `g 2 4`).
  have h1_lt_4 : PS.lt (φ 1) (φ 4) := by
    have h14 : g 1 4 ∈ ({.lt, .eq} : Finset PotRel) := by
      simpa [show f23Raw 1 4 = {.lt, .eq} by decide] using hmem 1 4
    have hle14 := hle_of 1 4 h14
    refine lt_of_le_of_ne hle14 fun heq => ?_
    have h24 : g 2 4 ∈ ({.lt, .par, .eq} : Finset PotRel) := by
      simpa [show f23Raw 2 4 = {.lt, .par, .eq} by decide] using hmem 2 4
    exact hnot_gt_of 2 4 h24 (heq ▸ h1_lt_2)
  -- Helper: a 4-pair gadget starting at `base` forbids `φ base < φ (base + 1)`.
  have hgadget : ∀ (base : ℕ) (h10 : base + 7 < 23),
      let u : Fin 23 := ⟨base, by omega⟩
      let v : Fin 23 := ⟨base + 1, by omega⟩
      let p1a : Fin 23 := ⟨base + 2, by omega⟩
      let p1b : Fin 23 := ⟨base + 3, by omega⟩
      let p2a : Fin 23 := ⟨base + 4, by omega⟩
      let p2b : Fin 23 := ⟨base + 5, by omega⟩
      let p3a : Fin 23 := ⟨base + 6, by omega⟩
      let p3b : Fin 23 := ⟨base + 7, by omega⟩
      g u p2a ∈ ({.par, .eq} : Finset PotRel) →
      g u p3b ∈ ({.par, .eq} : Finset PotRel) →
      g v p2b ∈ ({.lt, .eq} : Finset PotRel) →
      g v p3a ∈ ({.lt, .eq} : Finset PotRel) →
      g p1a p2a ∈ ({.lt, .eq} : Finset PotRel) →
      g p1a p3a ∈ ({.par, .eq} : Finset PotRel) →
      g p1b p2b ∈ ({.par, .eq} : Finset PotRel) →
      g p1b p3b ∈ ({.lt, .eq} : Finset PotRel) →
      g p1a p1b ∈ ({.lt, .gt, .eq} : Finset PotRel) →
      g p2a p2b ∈ ({.lt, .gt, .eq} : Finset PotRel) →
      g p3a p3b ∈ ({.lt, .gt, .eq} : Finset PotRel) →
      ¬ PS.lt (φ u) (φ v) := by
    intro base h10 u v p1a p1b p2a p2b p3a p3b
      hu2a hu3b hv2b hv3a h1a2a h1a3a h1b2b h1b3b h1ab h2ab h3ab huv
    have hlt_u2b : PS.lt (φ u) (φ p2b) := lt_of_lt_of_le huv (hle_of _ _ hv2b)
    have hlt_u3a : PS.lt (φ u) (φ p3a) := lt_of_lt_of_le huv (hle_of _ _ hv3a)
    -- `φ p2a < φ p2b` (if `φ p2b ≤ φ p2a`, then `φ u < φ p2a`)
    have h2_lt : PS.lt (φ p2a) (φ p2b) := by
      rw [← hφ] at h2ab
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2ab
      rcases h2ab with h | h | h
      · exact (inducedRel_eq_lt_iff PS _ _).mp h
      · exact absurd (lt_trans hlt_u2b ((inducedRel_eq_gt_iff PS _ _).mp h)) (hnot_lt_of _ _ hu2a)
      · have heq := (inducedRel_eq_eq_iff PS _ _).mp h
        exact absurd (heq ▸ hlt_u2b) (hnot_lt_of _ _ hu2a)
    -- `φ p3b < φ p3a`
    have h3_gt : PS.lt (φ p3b) (φ p3a) := by
      rw [← hφ] at h3ab
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3ab
      rcases h3ab with h | h | h
      · exact absurd (lt_trans hlt_u3a ((inducedRel_eq_lt_iff PS _ _).mp h)) (hnot_lt_of _ _ hu3b)
      · exact (inducedRel_eq_gt_iff PS _ _).mp h
      · have heq := (inducedRel_eq_eq_iff PS _ _).mp h
        exact absurd (heq.symm ▸ hlt_u3a) (hnot_lt_of _ _ hu3b)
    -- Now split on `g p1a p1b ∈ {.lt, .gt, .eq}`:
    rw [← hφ] at h1ab
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1ab
    rcases h1ab with h | h | h
    · -- `φ p1a < φ p1b` gives `φ p1a < φ p3a`, contradicting `g p1a p3a ∈ {.par, .eq}`.
      have hlt1 := (inducedRel_eq_lt_iff PS _ _).mp h
      exact hnot_lt_of _ _ h1a3a (lt_trans (lt_of_lt_of_le hlt1 (hle_of _ _ h1b3b)) h3_gt)
    · -- `φ p1b < φ p1a` gives `φ p1b < φ p2b`, contradicting `g p1b p2b ∈ {.par, .eq}`.
      have hgt1 := (inducedRel_eq_gt_iff PS _ _).mp h
      exact hnot_lt_of _ _ h1b2b (lt_trans (lt_of_lt_of_le hgt1 (hle_of _ _ h1a2a)) h2_lt)
    · -- `φ p1a = φ p1b` gives `φ p1b < φ p2b`, contradicting `g p1b p2b ∈ {.par, .eq}`.
      have heq1 := (inducedRel_eq_eq_iff PS _ _).mp h
      exact hnot_lt_of _ _ h1b2b (lt_of_le_of_lt (heq1 ▸ hle_of _ _ h1a2a) h2_lt)
  -- Step 3: Gadget 1 (`base = 3`) forbids `φ 3 < φ 4`, so `φ 4 ≤ φ 3`, hence `φ 1 < φ 12`.
  have hnot_34 : ¬ PS.lt (φ 3) (φ 4) :=
    hgadget 3 (by omega)
      (by simpa [show f23Raw 3 7 = {.par, .eq} by decide] using hmem 3 7)
      (by simpa [show f23Raw 3 10 = {.par, .eq} by decide] using hmem 3 10)
      (by simpa [show f23Raw 4 8 = {.lt, .eq} by decide] using hmem 4 8)
      (by simpa [show f23Raw 4 9 = {.lt, .eq} by decide] using hmem 4 9)
      (by simpa [show f23Raw 5 7 = {.lt, .eq} by decide] using hmem 5 7)
      (by simpa [show f23Raw 5 9 = {.par, .eq} by decide] using hmem 5 9)
      (by simpa [show f23Raw 6 8 = {.par, .eq} by decide] using hmem 6 8)
      (by simpa [show f23Raw 6 10 = {.lt, .eq} by decide] using hmem 6 10)
      (by simpa [show f23Raw 5 6 = {.lt, .gt, .eq} by decide] using hmem 5 6)
      (by simpa [show f23Raw 7 8 = {.lt, .gt, .eq} by decide] using hmem 7 8)
      (by simpa [show f23Raw 9 10 = {.lt, .gt, .eq} by decide] using hmem 9 10)
  have h4_le_3 : PS.le (φ 4) (φ 3) := by
    have h34 := hmem 3 4
    rw [show f23Raw 3 4 = {.lt, .gt, .eq} by decide, ← hφ] at h34
    simp only [Finset.mem_insert, Finset.mem_singleton] at h34
    rcases h34 with h | h | h
    · exact absurd ((inducedRel_eq_lt_iff PS _ _).mp h) hnot_34
    · exact le_of_lt ((inducedRel_eq_gt_iff PS _ _).mp h)
    · exact ((inducedRel_eq_eq_iff PS _ _).mp h).symm.le
  have h1_lt_12 : PS.lt (φ 1) (φ 12) :=
    lt_of_lt_of_le (lt_of_lt_of_le h1_lt_4 h4_le_3)
      (hle_of 3 12 (by simpa [show f23Raw 3 12 = {.lt, .eq} by decide] using hmem 3 12))
  -- Step 4: Gadget 2 (`base = 11`) forbids `φ 11 < φ 12`, so `φ 12 ≤ φ 11`, hence `φ 1 < φ 19`!
  have hnot_1112 : ¬ PS.lt (φ 11) (φ 12) :=
    hgadget 11 (by omega)
      (by simpa [show f23Raw 11 15 = {.par, .eq} by decide] using hmem 11 15)
      (by simpa [show f23Raw 11 18 = {.par, .eq} by decide] using hmem 11 18)
      (by simpa [show f23Raw 12 16 = {.lt, .eq} by decide] using hmem 12 16)
      (by simpa [show f23Raw 12 17 = {.lt, .eq} by decide] using hmem 12 17)
      (by simpa [show f23Raw 13 15 = {.lt, .eq} by decide] using hmem 13 15)
      (by simpa [show f23Raw 13 17 = {.par, .eq} by decide] using hmem 13 17)
      (by simpa [show f23Raw 14 16 = {.par, .eq} by decide] using hmem 14 16)
      (by simpa [show f23Raw 14 18 = {.lt, .eq} by decide] using hmem 14 18)
      (by simpa [show f23Raw 13 14 = {.lt, .gt, .eq} by decide] using hmem 13 14)
      (by simpa [show f23Raw 15 16 = {.lt, .gt, .eq} by decide] using hmem 15 16)
      (by simpa [show f23Raw 17 18 = {.lt, .gt, .eq} by decide] using hmem 17 18)
  have h12_le_11 : PS.le (φ 12) (φ 11) := by
    have h1112 := hmem 11 12
    rw [show f23Raw 11 12 = {.lt, .gt, .eq} by decide, ← hφ] at h1112
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1112
    rcases h1112 with h | h | h
    · exact absurd ((inducedRel_eq_lt_iff PS _ _).mp h) hnot_1112
    · exact le_of_lt ((inducedRel_eq_gt_iff PS _ _).mp h)
    · exact ((inducedRel_eq_eq_iff PS _ _).mp h).symm.le
  have h1_lt_19 : PS.lt (φ 1) (φ 19) :=
    lt_of_lt_of_le (lt_of_lt_of_le h1_lt_12 h12_le_11)
      (hle_of 11 19 (by simpa [show f23Raw 11 19 = {.lt, .eq} by decide] using hmem 11 19))
  exact hnot_lt_of 1 19
    (by simpa [show f23Raw 1 19 = {.par, .eq} by decide] using hmem 1 19) h1_lt_19

/-- **Counterexample to Rule 3 under equality (`main.tex:657, 797-800`)**:
There exists a 23-variable TOP `P = p23` and a 4-consistent, globally consistent network `f = f23`
with `P ∘ f = f` such that `(1, 2)` participates in a unique non-overlapping chain
`[[(1, 2)], [(20, 21)]]` from `0` to `22`, `(2, 1)` participates in no path-chain (hence no
chain), yet orienting `1 <_P 2` produces an unsatisfiable network. -/
public theorem rPartial_rule3_equality_unsound :
    ∃ (hTOP : IsTOP p23) (h12 : inducedRel p23 1 2 = .par),
      composePO p23 f23 = f23 ∧
      IsFourConsistent f23 ∧
      IsConsistentMultiRelNet f23 ∧
      IsChain p23 f23 0 22 [[(1, 2)], [(20, 21)]] ∧
      ¬ IsPathChainPair p23 f23 2 1 ∧
      ¬ IsConsistentMultiRelNet (composePO (orientPair p23 hTOP h12) f23) := by
  have hTOP : IsTOP p23 := isTOP_poOfLayer p23Layer fun a b c hba hca hab hac => by
    have hstep : ∀ x y : Fin 23, p23Layer x = p23Layer y → x.val ≤ y.val + 1 := by decide
    have h1 := hstep a b hab; have h2 := hstep b a hab.symm
    have h3 := hstep a c hac; have h4 := hstep c a hac.symm
    have h5 := hstep b c (hab.symm.trans hac); have h6 := hstep c b (hac.symm.trans hab)
    have : b.val ≠ a.val := fun h => hba (Fin.ext h)
    have : c.val ≠ a.val := fun h => hca (Fin.ext h)
    apply Fin.ext; omega
  have h12 : inducedRel p23 1 2 = .par := by rw [p23, inducedRel_poOfLayer]; decide
  have hPf : composePO p23 f23 = f23 := composePO_p23_f23_eq
  have h4 : IsFourConsistent f23 := fourConsistentClosure_isFourConsistent f23Raw
  have hcons : IsConsistentMultiRelNet f23 :=
    ⟨relOfMask (f23Mask 0), isConsistentRelNet_relOfMask _,
      fun i j => mem_f23_of_sub 0 rfl rfl rfl⟩
  -- Exact membership helpers for the chain edges via `f23Sub ≤ f23 ≤ f23Raw`.
  have h_erase_eq : ∀ (i j : Fin 23) (s : Finset PotRel),
      (∀ r ∈ s, r ∈ f23 i j) → f23Raw i j ⊆ insert .eq s → .eq ∉ s →
      (f23 i j).erase .eq = s := by
    intro i j s hsub hup hneq
    ext r
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hrne, hr⟩
      have h1 := hup (f23_le_f23Raw i j hr)
      simp only [Finset.mem_insert] at h1
      exact h1.resolve_left hrne
    · intro hr
      exact ⟨fun heq => hneq (heq ▸ hr), hsub r hr⟩
  have hf_0_22 : (f23 0 22).erase .eq = {.par} :=
    h_erase_eq 0 22 {.par}
      (fun r hr => by
        simp only [Finset.mem_singleton] at hr; subst hr
        exact mem_f23_of_sub 0 (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hf_1_2 : (f23 1 2).erase .eq = {.lt, .gt} :=
    h_erase_eq 1 2 {.lt, .gt}
      (fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_f23_of_sub 1 (by decide) (by decide) (by decide)
        · exact mem_f23_of_sub 0 (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hf_20_21 : (f23 20 21).erase .eq = {.lt, .gt} :=
    h_erase_eq 20 21 {.lt, .gt}
      (fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_f23_of_sub 0 (by decide) (by decide) (by decide)
        · exact mem_f23_of_sub 26 (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hf_0_2 : f23 0 2 ⊆ {.lt, .eq} := fun r hr => by
    have := f23_le_f23Raw 0 2 hr
    have hraw : f23Raw 0 2 = {.lt} := by decide
    rw [hraw] at this; simp only [Finset.mem_singleton] at this; subst this; decide
  have hf_20_22 : f23 20 22 ⊆ {.lt, .eq} := fun r hr => by
    have := f23_le_f23Raw 20 22 hr
    have hraw : f23Raw 20 22 = {.lt} := by decide
    rw [hraw] at this; simp only [Finset.mem_singleton] at this; subst this; decide
  have hf_1_21 : (f23 1 21).erase .eq = {.lt} :=
    h_erase_eq 1 21 {.lt}
      (fun r hr => by
        simp only [Finset.mem_singleton] at hr; subst hr
        exact mem_f23_of_sub 0 (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hf_1_20 : (f23 1 20).erase .eq = {.lt, .par} :=
    h_erase_eq 1 20 {.lt, .par}
      (fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_f23_of_sub 26 (by decide) (by decide) (by decide)
        · exact mem_f23_of_sub 0 (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hf_2_21 : (f23 2 21).erase .eq = {.lt, .par} :=
    h_erase_eq 2 21 {.lt, .par}
      (fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact mem_f23_of_sub 0 (by decide) (by decide) (by decide)
        · exact mem_f23_of_sub 1 (by decide) (by decide) (by decide))
      (by decide) (by decide)
  have hchain : IsChain p23 f23 0 22 [[(1, 2)], [(20, 21)]] := by
    refine ⟨by decide, by rw [hPf]; exact hf_0_22, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine ⟨by simp, ?_, fun i hi j hj hij => by simp at hi hj; omega, ?_,
          fun i hi j hj hij => by simp at hi hj; omega,
          fun i hi j hj hij => by simp at hi hj; omega⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; rw [hPf]; exact hf_1_2
      · refine ⟨by simp, ?_, fun i hi j hj hij => by simp at hi hj; omega, ?_,
          fun i hi j hj hij => by simp at hi hj; omega,
          fun i hi j hj hij => by simp at hi hj; omega⟩
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp
          rw [p23, inducedRel_poOfLayer]; decide
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; rw [hPf]; exact hf_20_21
    · intro i hi p hp q hq
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hp hq
      subst hp; subst hq; decide
    · intro L₁ hL₁ first hfirst
      simp only [List.head?_cons, Option.some.injEq] at hL₁; subst hL₁
      simp only [List.head?_cons, Option.some.injEq] at hfirst; subst hfirst
      exact Or.inr (by rw [hPf]; exact hf_0_2)
    · intro L_last hLl last hlast
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hLl
      subst hLl
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact Or.inr (by rw [hPf]; exact hf_20_22)
    · intro i hi p hp q hq
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getLast?_singleton,
        List.head?_cons, Option.some.injEq] at hp hq
      subst hp; subst hq; rw [hPf]; exact hf_1_21
    · intro i hi j hj hij p hp q hq
      have h : i = 0 ∧ j = 1 := by simp at hi hj; omega
      rcases h with ⟨rfl, rfl⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.mem_singleton] at hp hq
      subst hp; subst hq; rw [hPf]; exact ⟨hf_1_20, hf_2_21⟩
  -- Proof of `¬ IsPathChainPair p23 f23 2 1`: any step out of `2` to `k >_P 2` requires
  -- `f23 2 k ⊆ {.lt, .eq}`, impossible because `.par ∈ f23Sub 2 k ≤ f23 2 k` for all `k ≥ 3`.
  have h2k_par : ∀ k : Fin 23, 3 ≤ k.val → PotRel.par ∈ f23 2 k := by
    intro k hk
    -- Every `k ≥ 3` is avoided by at least one of the 3 disjoint drop sets `{3}, {4}, {11}`
    -- (groups 7, 8, 9 → `t = 7, 8, 20`)!
    by_cases h3 : k.val = 3
    · have hk3 : k = 3 := Fin.ext h3
      subst hk3; exact mem_f23_of_sub 8 (by decide) (by decide) (by decide)
    · exact mem_f23_of_sub 7 (by decide)
        (by simp [f23GroupOf, f23DropMem, h3])
        (by
          have hfin : ∀ m : Fin 23, 3 ≤ m.val → m.val ≠ 3 →
              relOfMask (f23Mask 7) 2 m = .par := by decide
          exact hfin k hk h3)
  have hno_pc : ¬ IsPathChainPair p23 f23 2 1 := by
    rintro ⟨u, v, pairs, huv, hpar_uv, hmem21, hpairs, hstep, _, hlast⟩
    rw [hPf] at hpar_uv hstep hlast
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem21
    by_cases hlast_idx : idx + 1 < pairs.length
    · have hst := hstep idx hlast_idx
      rw [hget] at hst
      have hpar_next : inducedRel p23 pairs[idx + 1].1 pairs[idx + 1].2 = .par :=
        (hpairs _ (List.getElem_mem hlast_idx)).1
      rw [p23, inducedRel_poOfLayer] at hpar_next
      have hlayer_eq : p23Layer pairs[idx + 1].1 = p23Layer pairs[idx + 1].2 := by
        by_cases h1 : pairs[idx + 1].1 = pairs[idx + 1].2
        · exact congrArg p23Layer h1
        · simp only [h1, ↓reduceIte] at hpar_next
          by_cases h2 : p23Layer pairs[idx + 1].1 < p23Layer pairs[idx + 1].2
          · simp [h2] at hpar_next
          · simp only [h2, ↓reduceIte] at hpar_next
            by_cases h3 : p23Layer pairs[idx + 1].2 < p23Layer pairs[idx + 1].1
            · simp [h3] at hpar_next
            · omega
      have hlt_2 : p23Layer 2 < p23Layer pairs[idx + 1].2 := hlayer_eq ▸ hst.1
      have hk_ge : 3 ≤ pairs[idx + 1].2.val := by
        generalize pairs[idx + 1].2 = k at hlt_2 ⊢
        fin_cases k <;> simp [p23Layer] at hlt_2 ⊢
      exact absurd (hst.2 (h2k_par _ hk_ge)) (by decide)
    · have hget_last : pairs.getLast? = some (2, 1) := by
        have heq : idx = pairs.length - 1 := by omega
        rw [List.getLast?_eq_getElem?, ← heq, List.getElem?_eq_getElem hidx, hget]
      rcases hlast (2, 1) hget_last with rfl | ⟨hlt_2v, hsub_2v⟩
      · have hu0 : u = 0 := by
          change p23Layer u < p23Layer 2 at huv
          fin_cases u <;> simp [p23Layer] at huv ⊢
        subst hu0
        have hpar_02 : PotRel.par ∈ f23 0 2 := by
          have : PotRel.par ∈ (f23 0 2).erase .eq := by rw [hpar_uv]; simp
          exact (Finset.mem_erase.mp this).2
        exact absurd (hf_0_2 hpar_02) (by decide)
      · have hv_ge : 3 ≤ v.val := by
          have : p23Layer 2 < p23Layer v := hlt_2v
          fin_cases v <;> simp [p23Layer] at this ⊢
        exact absurd (hsub_2v (h2k_par v hv_ge)) (by decide)
  exact ⟨hTOP, h12, hPf, h4, hcons, hchain, hno_pc, not_consistent_f23_orient12 hTOP h12⟩

end Papers.arxiv_2305_15917
