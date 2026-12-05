module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.WalkDAG

/-!
# Approach 1: Connected-Component Tracking Layered DAG (CoS-1)

Formalizes Section II.B and `Fig_graphs.pdf` panel d: extending
Mahajan-Vinay states `[h, e]` with connected components `R` of visited vertices eliminates
disconnected diagrams (`cos1Graph_eval_eq_connected_sum`), and multiplying penultimate-level
closing edges (`l = 2 * n - 1`) by loop-topology spin multiplicities `M` (`main.tex:78`) yields
the `SU(N)` multiplicity-weighted sum (`cos1MultGraph_eval_eq_sum`).

## Main declarations

- `Papers.arxiv_2309_13774.mergeComp`, `CoS1State`, `cos1Step`, `cos1Graph`,
  `cos1Graph_eval_eq_connected_sum`: Component-merging CoS-1 layered DAG and connected-sum identity.
- `Papers.arxiv_2309_13774.cos1Graph_n2_splitting_example`, `fig1dDisconnectedStep_rejected`:
  Order-2 node-splitting witness and step-by-step rejection of `[0,0] → [1,1] → [2,2] → [3,3]`
  (`main.tex:76`, `Fig_graphs.pdf` panel d).
- `Papers.arxiv_2309_13774.spinColoringsPerm`, `permSpinMultiplicity`, `pairingMinVerts`,
  `permCycleIdx`, `permLoopEdges`, `permSpinMultiplicity_eq_spinMultiplicity`: Permutation-level
  spin multiplicity and equivalence with `spinMultiplicity` on the fermionic loop multigraph.
- `Papers.arxiv_2309_13774.CoS1MultState`, `cos1MultStep`, `stateSpinColorings`,
  `stateSpinMultiplicity`, `cos1MultGraph`, `cos1MultGraph_eval_eq_sum`: Penultimate-level
  multiplicity-weighted CoS-1 layered DAG and evaluation (`main.tex:78`).
- `Papers.arxiv_2309_13774.spinMultiplicity_su2_twoLoop`, `spinMultiplicity_su2_twoLoop_ne_one`:
  2-loop `SU(2)` multiplicity witness `1/2 ≠ 1` (`main.tex:80`).

## Source correspondence

- `main.tex` (`\label{subsec:approach1}`, lines 43, 72-80)
- `Fig_graphs.pdf` (panel d)

## Formalization Notes

- In `arXiv:2309.13774v1` (`main.tex:80`), the text states that every diagram of the `SU(2)`
  Hubbard model has spin multiplicity `M = 1`. Under the formula
  `M = \sum_{\sigma_1,\dots,\sigma_m} \prod_e (1 - \delta_{\sigma_i,\sigma_j}) / 2` from
  `main.tex:78` at `N = 2`, connected diagrams with `n ≥ 2` interactions generally have `M ≠ 1`
  (e.g. `1 / 2` in `spinMultiplicity_su2_twoLoop_ne_one`, alongside `0` on `K_3` and `1 / 4` on
  the 3-loop double-edge path in `Determinant.lean`).
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### CoS-1: Partition-tracking DAG (`subsec:approach1`) -/

/-- Merges the connected components of `u` and `v` in `comp` by assigning every vertex in the
larger-labeled component to the smaller-labeled representative. -/
def mergeComp {n : ℕ} (comp : Fin (2 * n) → Fin (2 * n)) (u v : Fin (2 * n)) :
    Fin (2 * n) → Fin (2 * n) :=
  fun x ↦ if comp x = max (comp u) (comp v) then min (comp u) (comp v) else comp x

private theorem mergeComp_eq_iff {n : ℕ} (comp : Fin (2 * n) → Fin (2 * n))
    (u v x y : Fin (2 * n)) :
    mergeComp comp u v x = mergeComp comp u v y ↔
      comp x = comp y ∨ (comp x = comp u ∧ comp y = comp v) ∨
        (comp x = comp v ∧ comp y = comp u) := by
  dsimp only [mergeComp]
  by_cases huv : comp u ≤ comp v
  · rw [min_eq_left huv, max_eq_right huv]
    by_cases h1 : comp x = comp v <;> by_cases h2 : comp y = comp v <;> simp_all; tauto
  · have hvu : comp v ≤ comp u := le_of_not_ge huv
    rw [min_eq_right hvu, max_eq_left hvu]
    by_cases h1 : comp x = comp u <;> by_cases h2 : comp y = comp u <;> simp_all; tauto

/-- Extended state `[h, e] ⊗ R` of CoS-1 tracking current cycle head `head`, current vertex
`curr`, visited vertex set `visited`, and canonical connected-component map `comp`. -/
@[ext]
structure CoS1State (n : ℕ) where
  /-- Head (smallest vertex) of the current cycle. -/
  head : Fin (2 * n)
  /-- Current vertex within the current cycle. -/
  curr : Fin (2 * n)
  /-- Set of vertices visited up to the current step. -/
  visited : Finset (Fin (2 * n))
  /-- Canonical component representative of each vertex under cycles and interaction lines. -/
  comp : Fin (2 * n) → Fin (2 * n)
deriving DecidableEq

instance instFintypeCoS1State (n : ℕ) : Fintype (CoS1State n) :=
  Fintype.ofEquiv
    (Fin (2 * n) × Fin (2 * n) × Finset (Fin (2 * n)) × (Fin (2 * n) → Fin (2 * n)))
    { toFun := fun ⟨h, c, v, comp⟩ ↦ ⟨h, c, v, comp⟩
      invFun := fun s ↦ ⟨s.head, s.curr, s.visited, s.comp⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Node type of the CoS-1 layered DAG (`none` denotes the terminal `result` node). -/
abbrev CoS1Node (n : ℕ) := Option (CoS1State n)

/-- Single transition step of CoS-1: `isClose = false` continues the current cycle to `v > head`,
while `isClose = true` closes the current cycle and opens a new cycle at `v > head`. -/
def cos1Step {n : ℕ} (P : Pairing n) (s : CoS1State n) (isClose : Bool) (v : Fin (2 * n)) :
    Option (CoS1State n) :=
  if s.head < v ∧ v ∉ s.visited then
    let V' := insert v s.visited
    if isClose then
      some ⟨v, v, V', if P.bar v ∈ s.visited then mergeComp s.comp v (P.bar v) else s.comp⟩
    else
      let c₁ := mergeComp s.comp s.curr v
      some ⟨s.head, v, V', if P.bar v ∈ s.visited then mergeComp c₁ v (P.bar v) else c₁⟩
  else none

private theorem cos1Step_curr {n : ℕ} {P : Pairing n} {s : CoS1State n} {b : Bool}
    {v' : Fin (2 * n)} {s' : CoS1State n} (h : cos1Step P s b v' = some s') : s'.curr = v' := by
  dsimp only [cos1Step] at h; cases b <;> split_ifs at h <;> cases h <;> rfl

private theorem cos1Step_head {n : ℕ} {P : Pairing n} {s : CoS1State n} {b : Bool}
    {v' : Fin (2 * n)} {s' : CoS1State n} (h : cos1Step P s b v' = some s') :
    s'.head = if b then v' else s.head := by
  dsimp only [cos1Step] at h; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    split_ifs at h <;> cases h <;> rfl

private theorem cos1Step_disj {n : ℕ} {P : Pairing n} {s : CoS1State n} {v' : Fin (2 * n)}
    {s' : CoS1State n} :
    ¬ (cos1Step P s false v' = some s' ∧ cos1Step P s true v' = some s') := by
  rintro ⟨hf, ht⟩; simp only [cos1Step, Bool.false_eq_true, ↓reduceIte] at hf ht
  split_ifs at hf ht with h1 <;> injection hf with hf' <;> injection ht with ht'
  all_goals exact absurd (congrArg CoS1State.head (hf'.trans ht'.symm)) (ne_of_lt h1.1)

/-- Partition-tracking layered DAG for CoS-1 eliminating disconnected cycle covers. -/
def cos1Graph (n : ℕ) (P : Pairing n) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS1Node n) R where
  init x :=
    if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩
      if x = some ⟨v₀, v₀, {v₀}, id⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b :=
    if l.val + 1 < 2 * n then
      match a, b with
      | some s, some s' =>
        (if cos1Step P s false s'.curr = some s' then g s.curr s'.curr else 0) +
          (if cos1Step P s true s'.curr = some s' then -g s.curr s.head else 0)
      | _, _ => 0
    else
      match a, b with
      | some s, none =>
        if s.visited = Finset.univ ∧ ∀ x y : Fin (2 * n), s.comp x = s.comp y then
          -g s.curr s.head
        else 0
      | _, _ => 0

private theorem eqvGen_imp {α : Type*} {r₁ r₂ : α → α → Prop}
    (h : ∀ a b, r₁ a b → Relation.EqvGen r₂ a b) {x y : α}
    (hx : Relation.EqvGen r₁ x y) : Relation.EqvGen r₂ x y := by
  induction hx with
  | rel _ _ hr => exact h _ _ hr | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem eqvGen_eqvGen_or {α : Type*} {r p : α → α → Prop} {x y : α} :
    Relation.EqvGen (fun a b ↦ Relation.EqvGen r a b ∨ p a b) x y ↔
      Relation.EqvGen (fun a b ↦ r a b ∨ p a b) x y :=
  ⟨eqvGen_imp fun _ _ hab ↦ hab.elim
    (eqvGen_imp fun _ _ h ↦ Relation.EqvGen.rel _ _ (Or.inl h))
    (fun h ↦ Relation.EqvGen.rel _ _ (Or.inr h)),
   eqvGen_imp fun _ _ hab ↦ hab.elim
    (fun h ↦ Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ h)))
    (fun h ↦ Relation.EqvGen.rel _ _ (Or.inr h))⟩

private theorem eqvGen_add_edge_iff {α : Type*} {R : α → α → Prop} (hR : Equivalence R)
    (u v x y : α) :
    Relation.EqvGen (fun a b ↦ R a b ∨ (a = u ∧ b = v)) x y ↔
      R x y ∨ (R x u ∧ R y v) ∨ (R x v ∧ R y u) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | rel _ _ hab =>
      rcases hab with h | ⟨rfl, rfl⟩
      exacts [Or.inl h, Or.inr (Or.inl ⟨hR.refl _, hR.refl _⟩)]
    | refl x => exact Or.inl (hR.refl x)
    | symm _ _ _ ih =>
      exact ih.elim (fun h ↦ Or.inl (hR.symm h)) fun h ↦
        Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1u, h1v⟩ | ⟨h1v, h1u⟩ <;> rcases ih2 with h2 | ⟨h2u, h2v⟩ | ⟨h2v, h2u⟩
      exacts [Or.inl (hR.trans h1 h2), Or.inr (Or.inl ⟨hR.trans h1 h2u, h2v⟩),
        Or.inr (Or.inr ⟨hR.trans h1 h2v, h2u⟩), Or.inr (Or.inl ⟨h1u, hR.trans (hR.symm h2) h1v⟩),
        Or.inr (Or.inl ⟨h1u, h2v⟩), Or.inl (hR.trans h1u (hR.symm h2u)),
        Or.inr (Or.inr ⟨h1v, hR.trans (hR.symm h2) h1u⟩), Or.inl (hR.trans h1v (hR.symm h2v)),
        Or.inr (Or.inr ⟨h1v, h2u⟩)]
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [Relation.EqvGen.rel _ _ (Or.inl h),
      Relation.EqvGen.trans _ u _ (Relation.EqvGen.rel _ _ (Or.inl h1))
        (Relation.EqvGen.trans _ v _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
          (Relation.EqvGen.rel _ _ (Or.inl (hR.symm h2)))),
      Relation.EqvGen.trans _ v _ (Relation.EqvGen.rel _ _ (Or.inl h1))
        (Relation.EqvGen.trans _ u _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)))
          (Relation.EqvGen.rel _ _ (Or.inl (hR.symm h2))))]

private theorem mergeComp_if_eq_iff {n : ℕ} {comp : Fin (2 * n) → Fin (2 * n)}
    {R : Fin (2 * n) → Fin (2 * n) → Prop} (hcomp : ∀ a d, comp a = comp d ↔ R a d)
    (p : Bool) (u v x y : Fin (2 * n)) :
    (if p then mergeComp comp u v else comp) x =
      (if p then mergeComp comp u v else comp) y ↔
      Relation.EqvGen (fun a d ↦ R a d ∨ (p = true ∧ a = u ∧ d = v)) x y := by
  have hR : Equivalence R :=
    ⟨fun a ↦ (hcomp a a).mp rfl, fun h ↦ (hcomp _ _).mp ((hcomp _ _).mpr h).symm,
      fun h1 h2 ↦ (hcomp _ _).mp (((hcomp _ _).mpr h1).trans ((hcomp _ _).mpr h2))⟩
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, hcomp, false_and, or_false]
    refine ⟨fun h ↦ Relation.EqvGen.rel _ _ h, fun h ↦ ?_⟩
    induction h with
    | rel _ _ h => exact h | refl _ => exact hR.refl _
    | symm _ _ _ ih => exact hR.symm ih | trans _ _ _ _ _ ih1 ih2 => exact hR.trans ih1 ih2
  · simp only [↓reduceIte, mergeComp_eq_iff, hcomp, true_and]
    exact (eqvGen_add_edge_iff hR u v x y).symm

private def walkCompStep {n : ℕ} (P : Pairing n) (cs : List (List (Fin (2 * n))))
    (u v : Fin (2 * n)) : Prop :=
  (u ∈ cs.flatten ∧ v ∈ cs.flatten ∧ v = P.bar u) ∨ ∃ cyc ∈ cs, u ∈ cyc ∧ v ∈ cyc

private def walkCompRel {n : ℕ} (P : Pairing n) (cs : List (List (Fin (2 * n)))) :
    Fin (2 * n) → Fin (2 * n) → Prop :=
  Relation.EqvGen (walkCompStep P cs)

private theorem evalStepSeq_cos1Step_spec {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      ((∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
        (cos1Step P) w = some s) ↔ w.1 = ⟨0, by omega⟩ ∧ IsCanonicalCycleList (walkCycles w)) ∧
      (∀ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
        (cos1Step P) w = some s →
        s.visited = (walkCycles w).flatten.toFinset ∧ s.head = lastCycleHead hn (walkCycles w) ∧
        s.curr = lastCycleCurr hn (walkCycles w) ∧
        ∀ x y, s.comp x = s.comp y ↔ walkCompRel P (walkCycles w) x y)
  | 0, (v₀, steps) => by
    rw [evalStepSeq_zero, walkCycles_zero]
    split_ifs with hv₀
    · rw [hv₀]
      refine ⟨⟨fun _ ↦ ⟨rfl, (isCanonicalCycleList_def _).mpr ⟨by simp, by simp,
        fun cyc hc x hx _ ↦ by
          simp only [List.mem_singleton] at hc; subst hc
          rw [List.mem_singleton] at hx; subst hx; exact le_rfl,
        List.pairwise_singleton _ _⟩⟩, fun _ ↦ ⟨_, rfl⟩⟩, fun s hs ↦ ?_⟩
      injection hs with hs; subst hs
      refine ⟨by simp, by rw [lastCycleHead_singleton]; rfl,
        by rw [lastCycleCurr_singleton]; rfl, fun x y ↦
          ⟨fun h ↦ by subst h; exact Relation.EqvGen.refl _, fun h ↦ ?_⟩⟩
      induction h with
      | rel _ _ huv =>
        rcases huv with ⟨hu, hv, hbar⟩ | ⟨cyc, hc, hu, hv⟩
        · simp only [List.flatten_singleton, List.mem_singleton] at hu hv; subst hu hv
          exact (P.no_fixed _ hbar.symm).elim
        · simp only [List.mem_singleton] at hc; subst hc
          simp only [List.mem_singleton] at hu hv; subst hu hv; rfl
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · refine ⟨⟨fun ⟨s, hs⟩ ↦ by simp at hs, fun h ↦ (hv₀ h.1).elim⟩, fun s hs ↦ by simp at hs⟩
  | k + 1, (v₀, steps) => by
    obtain ⟨ih_iff, ih_st⟩ := evalStepSeq_cos1Step_spec hn P (v₀, Fin.init steps)
    obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [evalStepSeq_succ, walkCycles_succ]; set cs := walkCycles (v₀, Fin.init steps)
    generalize steps (Fin.last k) = st; rcases st with ⟨b, v'⟩; dsimp only
    have hstep_can := isCanonicalCycleList_step_iff hn b cs hne hmem v'
    have hflat : (if b then cs ++ [[v']] else appendToLastCycle cs v').flatten =
        cs.flatten ++ [v'] := by cases b <;> simp [flatten_appendToLastCycle, List.flatten_append]
    have hcomp_step : ∀ (s : CoS1State n), s.visited = cs.flatten.toFinset →
        s.curr = lastCycleCurr hn cs →
        (∀ x y, s.comp x = s.comp y ↔ walkCompRel P cs x y) → ∀ x y,
          (let c₁ := if b then s.comp else mergeComp s.comp s.curr v'
           if P.bar v' ∈ s.visited then mergeComp c₁ v' (P.bar v') else c₁) x =
          (let c₁ := if b then s.comp else mergeComp s.comp s.curr v'
           if P.bar v' ∈ s.visited then mergeComp c₁ v' (P.bar v') else c₁) y ↔
          walkCompRel P (if b then cs ++ [[v']] else appendToLastCycle cs v') x y := by
      intro s hvis hcurr hcomp x y
      let c₁ := if !b then mergeComp s.comp s.curr v' else s.comp
      have hc₁ : (if b then s.comp else mergeComp s.comp s.curr v') = c₁ := by cases b <;> rfl
      have hc₂ : (if P.bar v' ∈ s.visited then mergeComp c₁ v' (P.bar v') else c₁) =
          if decide (P.bar v' ∈ s.visited) then mergeComp c₁ v' (P.bar v') else c₁ := by
        by_cases h : P.bar v' ∈ s.visited <;> simp [h]
      dsimp only; rw [hc₁, hc₂]; generalize hp : decide (P.bar v' ∈ s.visited) = p
      have hbar_in : p = true ↔ P.bar v' ∈ cs.flatten := by
        rw [← hp, decide_eq_true_iff, hvis, List.mem_toFinset]
      rw [mergeComp_if_eq_iff (mergeComp_if_eq_iff hcomp (!b) s.curr v')]
      simp only [walkCompRel, walkCompStep, eqvGen_eqvGen_or]
      have hcs_sub : ∀ z ∈ cs.flatten,
          z ∈ (if b then cs ++ [[v']] else appendToLastCycle cs v').flatten :=
        fun z hz ↦ by rw [hflat]; exact List.mem_append_left _ hz
      refine ⟨eqvGen_imp fun a d had ↦ ?_, eqvGen_imp fun a d had ↦ ?_⟩
      · rcases had with ((⟨hu, hd, hbar_eq⟩ | ⟨cyc, hc, hu, hd⟩) | ⟨hnb, ha, hd⟩) | ⟨hbar, ha, hd⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl ⟨hcs_sub _ hu, hcs_sub _ hd, hbar_eq⟩)
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            exacts [Relation.EqvGen.rel _ _
                (Or.inr ⟨cyc, (mem_appendToLastCycle_iff cs hne v' cyc).mpr (Or.inl hc), hu, hd⟩),
              Relation.EqvGen.rel _ _ (Or.inr ⟨_, (mem_appendToLastCycle_iff cs hne v' _).mpr
                (Or.inr rfl), List.mem_append_left _ hu, List.mem_append_left _ hd⟩)]
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨cyc, List.mem_append_left _ hc, hu, hd⟩)
        · cases b
          · rw [ha, hd]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨_, (mem_appendToLastCycle_iff cs hne v' _).mpr
              (Or.inr rfl), hcurr ▸ List.mem_append_left _ (lastCycleCurr_mem_getLast hn cs hne
              hmem), List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
          · simp at hnb
        · rw [ha, hd]; exact Relation.EqvGen.rel _ _
            (Or.inl ⟨by rw [hflat]; simp, hcs_sub _ (hbar_in.mp hbar), rfl⟩)
      · rcases had with ⟨hu, hd, hbar_eq⟩ | ⟨cyc, hc, hu, hd⟩
        · rw [hflat, List.mem_append, List.mem_singleton] at hu hd
          rcases hu with hu | ha <;> rcases hd with hd | hd_v
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inl ⟨hu, hd, hbar_eq⟩)))
          · have ha_eq : a = P.bar v' := by rw [← P.bar_bar a, ← hbar_eq, hd_v]
            rw [ha_eq, hd_v]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
              (Or.inr ⟨hbar_in.mpr (ha_eq ▸ hu), rfl, rfl⟩))
          · rw [ha] at hbar_eq ⊢; rw [hbar_eq] at hd ⊢
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨hbar_in.mpr hd, rfl, rfl⟩)
          · exact (P.no_fixed a (hbar_eq.symm.trans (hd_v.trans ha.symm))).elim
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mem_appendToLastCycle_iff cs hne v'] at hc
            rcases hc with hc | rfl
            · exact Relation.EqvGen.rel _ _
                (Or.inl (Or.inl (Or.inr ⟨cyc, List.dropLast_subset _ hc, hu, hd⟩)))
            · have hto : ∀ z ∈ cs.getLast hne ++ [v'], Relation.EqvGen (fun a d ↦
                  (((a ∈ cs.flatten ∧ d ∈ cs.flatten ∧ d = P.bar a) ∨
                      ∃ cyc ∈ cs, a ∈ cyc ∧ d ∈ cyc) ∨
                    !(false : Bool) = true ∧ a = s.curr ∧ d = v') ∨
                    p = true ∧ a = v' ∧ d = P.bar v') z s.curr := by
                intro z hz; rcases List.mem_append.mp hz with hz | hz
                · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inr ⟨_, List.getLast_mem hne,
                    hz, hcurr ▸ lastCycleCurr_mem_getLast hn cs hne hmem⟩)))
                · simp only [List.mem_singleton] at hz; subst hz; exact Relation.EqvGen.symm _ _
                    (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)))
              exact Relation.EqvGen.trans _ s.curr _ (hto a hu)
                (Relation.EqvGen.symm _ _ (hto d hd))
          · simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Or.inr ⟨cyc, hc, hu, hd⟩)))
            · simp only [List.mem_singleton] at hu hd; subst hu hd; exact Relation.EqvGen.refl _
    constructor
    · refine ⟨?_, ?_⟩
      · rintro ⟨s', hev⟩
        rcases hprev : evalStepSeq _ (cos1Step P) (v₀, Fin.init steps) with _ | s
        · rw [hprev] at hev; simp at hev
        · rw [hprev] at hev; obtain ⟨hv₀, hcan⟩ := ih_iff.mp ⟨s, hprev⟩
          obtain ⟨hvis, hhead, _, _⟩ := ih_st s hprev; dsimp only [cos1Step] at hev
          by_cases hcond : s.head < v' ∧ v' ∉ s.visited
          · exact ⟨hv₀, hstep_can.mpr ⟨hcan, by rw [← List.mem_toFinset, ← hvis]; exact hcond.2,
              hhead ▸ hcond.1⟩⟩
          · simp [hcond] at hev
      · rintro ⟨hv₀, hcan'⟩; obtain ⟨hcan, hv', hlt⟩ := hstep_can.mp hcan'
        obtain ⟨s, hprev⟩ := ih_iff.mpr ⟨hv₀, hcan⟩; obtain ⟨hvis, hhead, _, _⟩ := ih_st s hprev
        rw [hprev]; dsimp only [cos1Step]
        have hcond : s.head < v' ∧ v' ∉ s.visited :=
          ⟨hhead.symm ▸ hlt, by rw [hvis, List.mem_toFinset]; exact hv'⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]; cases b <;> exact ⟨_, rfl⟩
    · intro s' hev
      rcases hprev : evalStepSeq _ (cos1Step P) (v₀, Fin.init steps) with _ | s
      · rw [hprev] at hev; simp at hev
      · rw [hprev] at hev; obtain ⟨hvis, hhead, hcurr, hcomp⟩ := ih_st s hprev
        dsimp only [cos1Step] at hev
        by_cases hcond : s.head < v' ∧ v' ∉ s.visited
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim] at hev
          have hcs_comp := hcomp_step s hvis hcurr hcomp
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hev hcs_comp ⊢ <;>
            (injection hev with hs'; subst hs')
          · exact ⟨by rw [flatten_appendToLastCycle]; simp [hvis, Finset.union_comm],
              by rw [(lastCycle_appendToLastCycle hn _ cs hne hmem).2, hhead],
              (lastCycle_appendToLastCycle hn _ cs hne hmem).1.symm, hcs_comp⟩
          · exact ⟨by rw [List.flatten_append]; simp [hvis, Finset.union_comm],
              (lastCycle_append_singleton hn _ cs hne).2.symm,
              (lastCycle_append_singleton hn _ cs hne).1.symm, hcs_comp⟩
        · simp [hcond] at hev

private theorem walkCompRel_iff_permPairRel {n : ℕ} (P : Pairing n)
    {cs : List (List (Fin (2 * n)))} (hcan : IsCanonicalCycleList cs)
    (huniv : ∀ x : Fin (2 * n), x ∈ cs.flatten) (x y : Fin (2 * n)) :
    walkCompRel P cs x y ↔ permPairRel P (cycleListPerm cs) x y := by
  rw [isCanonicalCycleList_def] at hcan; obtain ⟨_, hnd, _, _⟩ := hcan; rw [permPairRel_def]
  refine ⟨eqvGen_imp fun u v huv ↦ ?_, eqvGen_imp fun u v huv ↦ ?_⟩
  · rcases huv with ⟨_, _, rfl⟩ | ⟨cyc, hc, hu, hv⟩
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · have hstep_c (i : ℕ) (hi : i < cyc.length) (m : ℕ) :
          Relation.EqvGen (fun x y ↦ y = (cycleListPerm cs) x ∨ y = P.bar x)
            (GetElem.getElem cyc i hi)
            (GetElem.getElem cyc ((i + m) % cyc.length) (Nat.mod_lt _ (by omega))) := by
        induction m with
        | zero => simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]; exact Relation.EqvGen.refl _
        | succ m ih =>
          have hm := Nat.mod_lt (i + m) (show 0 < cyc.length by omega)
          have h1 : Relation.EqvGen (fun x y ↦ y = (cycleListPerm cs) x ∨ y = P.bar x)
              (GetElem.getElem cyc ((i + m) % cyc.length) hm)
              ((cycleListPerm cs) (GetElem.getElem cyc ((i + m) % cyc.length) hm)) :=
            Relation.EqvGen.rel _ _ (Or.inl rfl)
          rw [cycleListPerm_next cs hnd hc ((i + m) % cyc.length) hm] at h1
          have hmod : ((i + m) % cyc.length + 1) % cyc.length = (i + (m + 1)) % cyc.length := by
            conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            simp only [Nat.add_assoc]
          exact Relation.EqvGen.trans _ _ _ ih ((show GetElem.getElem cyc (((i + m) % cyc.length +
            1) % cyc.length) (Nat.mod_lt _ (by omega)) = GetElem.getElem cyc ((i + (m + 1)) %
            cyc.length) (Nat.mod_lt _ (by omega)) by congr 1) ▸ h1)
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
      have hdiff : (iu + (cyc.length - iu + iv)) % cyc.length = iv := by
        rw [show iu + (cyc.length - iu + iv) = iv + cyc.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hiv]
      exact (show GetElem.getElem cyc ((iu + (cyc.length - iu + iv)) % cyc.length)
        (Nat.mod_lt _ (by omega)) = GetElem.getElem cyc iv hiv by congr 1) ▸
        hstep_c iu hiu (cyc.length - iu + iv)
  · rcases huv with rfl | rfl
    · obtain ⟨cyc, hc, hu⟩ := List.mem_flatten.mp (huniv u)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [cycleListPerm_next cs hnd hc i hi]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨cyc, hc, List.getElem_mem hi, List.getElem_mem _⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inl ⟨huniv u, huniv _, rfl⟩)

private theorem cos1Walk_sum_eq {n : ℕ} (hn : 0 < n) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (f : WalkStepSeq n (2 * n - 1) → R)
    (h : Equiv.Perm (Fin (2 * n)) → R)
    (hf : ∀ w s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
      (cos1Step P) w = some s → s.visited = Finset.univ → f w = h (cycleListPerm (walkCycles w))) :
    (∑ w ∈ Finset.univ.filter (fun w : WalkStepSeq n (2 * n - 1) ↦
        ∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
          (cos1Step P) w = some s ∧ s.visited = Finset.univ ∧ ∀ x y, s.comp x = s.comp y),
      f w * ((-1 : R) ^ (walkCycles w).length * cycleListWeight g (walkCycles w))) =
    ∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
      h σ * ((Equiv.Perm.sign σ : R) * permWeight g σ) := by
  let v₀ : Fin (2 * n) := ⟨0, by omega⟩
  refine Finset.sum_nbij' (fun w : WalkStepSeq n (2 * n - 1) ↦ cycleListPerm (walkCycles w))
    (fun σ : Equiv.Perm (Fin (2 * n)) ↦
      (cyclesToWalkSeq (2 * n - 1) (permCycles σ)
        ((isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)).1
        (by rw [((isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)).2.2]; omega)).1)
    ?_ ?_ ?_ (fun σ _ ↦ by rw [(cyclesToWalkSeq _ _ _ _).2, cycleListPerm_permCycles]) ?_
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨s, hev, hvis, hcomp⟩ := hw
    obtain ⟨_, hcan⟩ := (evalStepSeq_cos1Step_spec hn P w).1.mp ⟨s, hev⟩
    obtain ⟨hvis_eq, _, _, hcomp_eq⟩ := (evalStepSeq_cos1Step_spec hn P w).2 s hev
    exact (isConnectedPerm_def P _).mpr fun x y ↦ (walkCompRel_iff_permPairRel P hcan
      (fun z ↦ List.mem_toFinset.mp (hvis_eq ▸ hvis ▸ Finset.mem_univ z)) x y).mp
      ((hcomp_eq x y).mp (hcomp x y))
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    set cw := cyclesToWalkSeq (2 * n - 1) (permCycles σ)
      ((isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)).1
      (by rw [((isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)).2.2]; omega)
    have hcan : IsCanonicalCycleList (walkCycles cw.1) :=
      cw.2.symm ▸ permCycles_isCanonicalCycleList σ
    have huniv : ∀ x : Fin (2 * n), x ∈ (walkCycles cw.1).flatten := by
      rw [cw.2]; exact permCycles_mem_flatten σ
    obtain ⟨hne_w, hmem_w⟩ := walkCycles_nonempty cw.1
    have hcan' := (isCanonicalCycleList_def _).mp hcan
    have hv₀ : cw.1.1 = v₀ := by
      obtain ⟨cs_tl, _, hhead_eq⟩ := walkCycles_head_eq cw.1
      obtain ⟨cyc, hc, hv₀_c⟩ := List.mem_flatten.mp (huniv v₀)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hle_c := hcan'.2.2.1 _ (List.getElem_mem hi) v₀ hv₀_c (hmem_w _ (List.getElem_mem hi))
      have hlen_pos : 0 < (walkCycles cw.1).length := List.length_pos_of_ne_nil hne_w
      have h0_hd : cw.1.1 = (walkCycles cw.1)[0].head (hmem_w _ (List.getElem_mem hlen_pos)) := by
        simp only [show (walkCycles cw.1)[0] = cw.1.1 :: cs_tl by simp [hhead_eq], List.head_cons]
      have hle_0 : cw.1.1 ≤ (walkCycles cw.1)[i].head (hmem_w _ (List.getElem_mem hi)) := by
        rw [h0_hd]; rcases Nat.eq_zero_or_pos i with rfl | hipos
        exacts [le_rfl,
          le_of_lt (List.pairwise_iff_getElem.mp hcan'.2.2.2 0 i hlen_pos hi hipos _ _)]
      exact Fin.ext (Nat.le_zero.mp (le_trans hle_0 hle_c))
    obtain ⟨s, hev⟩ := (evalStepSeq_cos1Step_spec hn P cw.1).1.mpr ⟨hv₀, hcan⟩
    obtain ⟨hvis_eq, _, _, hcomp_eq⟩ := (evalStepSeq_cos1Step_spec hn P cw.1).2 s hev
    refine ⟨s, hev, ?_, fun x y ↦ (hcomp_eq x y).mpr ?_⟩
    · rw [hvis_eq]; exact Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x)
    · rw [walkCompRel_iff_permPairRel P hcan huniv, cw.2, cycleListPerm_permCycles]
      exact (isConnectedPerm_def P σ).mp hσ x y
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨s, hev, hvis, _⟩ := hw
    obtain ⟨_, hcan⟩ := (evalStepSeq_cos1Step_spec hn P w).1.mp ⟨s, hev⟩
    obtain ⟨hvis_eq, _, _, _⟩ := (evalStepSeq_cos1Step_spec hn P w).2 s hev
    exact walkCycles_inj (by rw [(cyclesToWalkSeq _ _ _ _).2, permCycles_cycleListPerm hcan
      fun x ↦ List.mem_toFinset.mp (hvis_eq ▸ hvis ▸ Finset.mem_univ x)])
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨s, hev, hvis, _⟩ := hw
    obtain ⟨_, hcan⟩ := (evalStepSeq_cos1Step_spec hn P w).1.mp ⟨s, hev⟩
    obtain ⟨hvis_eq, _, _, _⟩ := (evalStepSeq_cos1Step_spec hn P w).2 s hev
    have hcan' := (isCanonicalCycleList_def _).mp hcan
    have hpart : IsCyclePartition n (walkCycles w) := (isCyclePartition_def _ _).mpr ⟨hcan'.1,
      hcan'.2.1, by rw [← List.toFinset_card_of_nodup hcan'.2.1, ← hvis_eq, hvis, Finset.card_univ,
        Fintype.card_fin]⟩
    have hsign := sign_cycleListPerm hpart
    rw [show (-1 : ℤ) ^ (2 * n + (walkCycles w).length) = (-1 : ℤ) ^ (walkCycles w).length by
      rw [pow_add, pow_mul]; norm_num] at hsign
    have hsignR : (((-1 : ℤ) ^ (walkCycles w).length : ℤ) : R) =
        (Equiv.Perm.sign (cycleListPerm (walkCycles w)) : R) := congrArg Int.cast hsign.symm
    push_cast at hsignR; rw [hf w s hev hvis, hsignR, permWeight_cycleListPerm g hpart]

/-- Dynamic-programming evaluation of the CoS-1 layered DAG (`subsec:approach1`) equals the sum
of signed propagator weights over all connected permutations under the interaction pairing `P`. -/
theorem cos1Graph_eval_eq_connected_sum {n : ℕ} (hn : 0 < n) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos1Graph n P g).totalVal =
      ∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * permWeight g σ := by
  let s₀ : CoS1State n := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
  rw [optionDAG_totalVal_eq_sum_walks hn (1 : R) g s₀ CoS1State.curr CoS1State.head rfl rfl
    (cos1Step P) (fun _ _ _ _ h ↦ cos1Step_curr h) (fun _ _ _ _ h ↦ cos1Step_head h)
    (fun _ _ _ h ↦ cos1Step_disj h)
    (fun s : CoS1State n ↦ s.visited = Finset.univ ∧ ∀ x y, s.comp x = s.comp y)
    (cos1Graph n P g) (fun x ↦ by simp [cos1Graph, hn, s₀])
    (fun l hl s s' ↦ by simp [cos1Graph, hl])
    (fun l hl a b ↦ by
      have hnot : ¬ l.val + 1 < 2 * n := by omega
      simp only [cos1Graph, hnot, ↓reduceIte]; cases a <;> cases b <;> simp)
    (fun l b ↦ by simp only [cos1Graph]; split_ifs <;> rfl)
    (fun l hl a ↦ by simp only [cos1Graph, hl, ↓reduceIte])]
  have hw := cos1Walk_sum_eq hn P g (fun _ ↦ (1 : R)) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl)
  simp only [one_mul] at hw; dsimp only [s₀]; convert hw

/-- Order-2 node-splitting witness (`Fig_graphs.pdf` panel d, `main.tex:76`): for `n = 2`,
canonical pairing `0 ↔ 2, 1 ↔ 3`, and a block-diagonal propagator `g` vanishing between `{0, 1}`
and `{2, 3}`, CoS-1 evaluates to the exact 3 connected diagrams, eliminating the disconnected
diagram `+(g 0 0 * g 1 1 * g 2 2 * g 3 3)`. -/
theorem cos1Graph_n2_splitting_example {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R)
    (hblock : ∀ i j : Fin 4, (i.val < 2) ≠ (j.val < 2) → g i j = 0) :
    (cos1Graph 2 (canonicalPairing 2) g).totalVal =
      g 0 1 * g 1 0 * g 2 3 * g 3 2 -
      g 0 0 * g 1 1 * g 2 3 * g 3 2 -
      g 0 1 * g 1 0 * g 2 2 * g 3 3 := by
  classical
  rw [cos1Graph_eval_eq_connected_sum (by omega) (canonicalPairing 2) g]
  let P := canonicalPairing 2
  have hb0 : P.bar 0 = 2 := Fin.ext (canonicalPairing_bar_lt (n := 2) (0 : Fin 4) (by decide))
  have hb1 : P.bar 1 = 3 := Fin.ext (canonicalPairing_bar_lt (n := 2) (1 : Fin 4) (by decide))
  have hb2 : P.bar 2 = 0 := Fin.ext (canonicalPairing_bar_ge (n := 2) (2 : Fin 4) (by decide))
  have hb3 : P.bar 3 = 1 := Fin.ext (canonicalPairing_bar_ge (n := 2) (3 : Fin 4) (by decide))
  have hnot1 : ¬ IsConnectedPerm P (1 : Equiv.Perm (Fin 4)) := fun hc ↦ by
    have hpar : ∀ x y : Fin 4, permPairRel P 1 x y → x.val % 2 = y.val % 2 := fun x y h ↦ by
      rw [permPairRel_def] at h; induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        exacts [rfl, by fin_cases u <;> simp [hb0, hb1, hb2, hb3]]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have h01 := hpar 0 1 ((isConnectedPerm_def P _).mp hc 0 1); norm_num at h01
  have hconn_of : ∀ (σ : Equiv.Perm (Fin 4)), permPairRel P σ 0 1 → IsConnectedPerm P σ := by
    intro σ h01; rw [permPairRel_def] at h01
    have h0 : ∀ x : Fin 4, Relation.EqvGen (fun a b ↦ b = σ a ∨ b = P.bar a) 0 x := fun x ↦ by
      fin_cases x; exacts [Relation.EqvGen.refl 0, h01, Relation.EqvGen.rel 0 2 (Or.inr hb0.symm),
        Relation.EqvGen.trans _ 1 _ h01 (Relation.EqvGen.rel 1 3 (Or.inr hb1.symm))]
    exact (isConnectedPerm_def P σ).mpr fun x y ↦ by
      rw [permPairRel_def]
      exact Relation.EqvGen.trans _ 0 _ (Relation.EqvGen.symm _ _ (h0 x)) (h0 y)
  have hc01 : IsConnectedPerm P (Equiv.swap 0 1) :=
    hconn_of _ (by rw [permPairRel_def]; exact Relation.EqvGen.rel 0 1 (Or.inl rfl))
  have hc23 : IsConnectedPerm P (Equiv.swap 2 3) := hconn_of _ (by
    rw [permPairRel_def]
    exact Relation.EqvGen.trans _ 2 _ (Relation.EqvGen.rel 0 2 (Or.inr hb0.symm))
      (Relation.EqvGen.trans _ 3 _ (Relation.EqvGen.rel 2 3 (Or.inl rfl))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel 1 3 (Or.inr hb1.symm)))))
  have hc0123 : IsConnectedPerm P (Equiv.swap 0 1 * Equiv.swap 2 3) :=
    hconn_of _ (by rw [permPairRel_def]; exact Relation.EqvGen.rel 0 1 (Or.inl rfl))
  have hsub : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
      IsConnectedPerm P σ ∧ ((σ 0).val < 2 ∧ (σ 1).val < 2 ∧ 2 ≤ (σ 2).val ∧ 2 ≤ (σ 3).val))) =
      {Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 2 3, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hc, h0, h1, h2, h3⟩ ↦ ?_, ?_⟩
    · have hlt2 : ∀ x : Fin 4, x.val < 2 → x = 0 ∨ x = 1 := fun x hx ↦ by fin_cases x <;> simp_all
      have hge2 : ∀ x : Fin 4, 2 ≤ x.val → x = 2 ∨ x = 3 := fun x hx ↦ by fin_cases x <;> simp_all
      have h_eq : ∀ τ : Equiv.Perm (Fin 4),
          σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ 3 = τ 3 → σ = τ :=
        fun τ a0 a1 a2 a3 ↦ Equiv.ext fun x ↦ by fin_cases x <;> assumption
      have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have hne23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
      rcases hlt2 _ h0 with h0' | h0' <;> rcases hlt2 _ h1 with h1' | h1' <;>
        rcases hge2 _ h2 with h2' | h2' <;> rcases hge2 _ h3 with h3' | h3' <;>
        simp only [h0', h1', h2', h3', ne_eq, not_true_eq_false] at hne01 hne23 ⊢
      · exact (hnot1 (h_eq 1 h0' h1' h2' h3' ▸ hc)).elim
      · exact Or.inr (Or.inl (h_eq (Equiv.swap 2 3) (h0'.trans (by decide)) (h1'.trans (by decide))
          (h2'.trans (by decide)) (h3'.trans (by decide))))
      · exact Or.inr (Or.inr (h_eq (Equiv.swap 0 1) (h0'.trans (by decide)) (h1'.trans (by decide))
          (h2'.trans (by decide)) (h3'.trans (by decide))))
      · exact Or.inl (h_eq (Equiv.swap 0 1 * Equiv.swap 2 3) (h0'.trans (by decide))
          (h1'.trans (by decide)) (h2'.trans (by decide)) (h3'.trans (by decide)))
    · rintro (rfl | rfl | rfl)
      exacts [⟨hc0123, by decide⟩, ⟨hc23, by decide⟩, ⟨hc01, by decide⟩]
  have hsum_eq :
      (∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * permWeight (n := 2) g σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        IsConnectedPerm P σ ∧ ((σ 0).val < 2 ∧ (σ 1).val < 2 ∧ 2 ≤ (σ 2).val ∧ 2 ≤ (σ 3).val)),
        (Equiv.Perm.sign σ : R) * permWeight (n := 2) g σ := by
    symm; refine Finset.sum_subset (fun σ hσ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact hσ.1)
      fun σ hσ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hσ hnot
    rw [permWeight_def, Fin.prod_univ_four]
    by_cases b0 : (σ 0).val < 2
    · by_cases b1 : (σ 1).val < 2
      · by_cases b2 : 2 ≤ (σ 2).val
        · have b3 : ¬ 2 ≤ (σ 3).val := fun h ↦ hnot hσ b0 b1 b2 h
          simp [hblock 3 (σ 3) (by simp; omega)]
        · simp [hblock 2 (σ 2) (by simp; omega)]
      · simp [hblock 1 (σ 1) (by simp; omega)]
    · simp [hblock 0 (σ 0) (by simp; omega)]
  rw [hsum_eq, hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hs1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 1 := by decide
  have hs2 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 := by decide
  have hs3 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 := by decide
  simp only [hs1, hs2, hs3, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
    neg_mul, permWeight_def, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]; norm_num; ring

/-- Step-by-step trace of the highlighted disconnected path `[0,0] → [1,1] → [2,2] → [3,3]` in
`Fig_graphs.pdf` panel d (`main.tex:76`, 0-indexed as `0..3` under `canonicalPairing 2`):
vertices `0, 2` and `1, 3` stay in distinct components (`s₃.comp 0 ≠ s₃.comp 1`), so the terminal
closing edge of `cos1Graph 2 (canonicalPairing 2) g` at level `3` vanishes. -/
theorem fig1dDisconnectedStep_rejected {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) :
    let P := canonicalPairing 2; let s₀ : CoS1State 2 := ⟨0, 0, {0}, id⟩
    ∃ s₁ s₂ s₃ : CoS1State 2,
      cos1Step P s₀ true 1 = some s₁ ∧ cos1Step P s₁ true 2 = some s₂ ∧
      cos1Step P s₂ true 3 = some s₃ ∧ s₃.visited = Finset.univ ∧
      s₃.comp 0 ≠ s₃.comp 1 ∧ (cos1Graph 2 P g).weight 3 (some s₃) none = 0 := by
  intro P s₀
  have hb1 : P.bar 1 = 3 := Fin.ext (canonicalPairing_bar_lt (n := 2) (1 : Fin 4) (by decide))
  have hb2 : P.bar 2 = 0 := Fin.ext (canonicalPairing_bar_ge (n := 2) (2 : Fin 4) (by decide))
  have hb3 : P.bar 3 = 1 := Fin.ext (canonicalPairing_bar_ge (n := 2) (3 : Fin 4) (by decide))
  let s₁ : CoS1State 2 := ⟨1, 1, insert 1 {0}, id⟩
  let s₂ : CoS1State 2 := ⟨2, 2, insert 2 (insert 1 {0}), mergeComp id 2 0⟩
  let s₃ : CoS1State 2 :=
    ⟨3, 3, insert 3 (insert 2 (insert 1 {0})), mergeComp (mergeComp id 2 0) 3 1⟩
  refine ⟨s₁, s₂, s₃, ?_, ?_, ?_, by decide, by dsimp [s₃, mergeComp]; decide, ?_⟩
  · dsimp only [cos1Step, s₀, s₁]; rw [hb1]
    simp [show (3 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide]
  · dsimp only [cos1Step, s₁, s₂]; rw [hb2]
    simp [show (1 : Fin 4) < 2 ∧ (2 : Fin 4) ∉ insert 1 ({0} : Finset (Fin 4)) by decide,
      show (0 : Fin 4) ∈ insert (1 : Fin 4) ({0} : Finset (Fin 4)) by decide]
  · dsimp only [cos1Step, s₂, s₃]; rw [hb3]
    simp [show (2 : Fin 4) < 3 ∧ (3 : Fin 4) ∉ insert 2 (insert 1 ({0} : Finset (Fin 4))) by decide,
      show (1 : Fin 4) ∈ insert (2 : Fin 4) (insert 1 ({0} : Finset (Fin 4))) by decide]
  · have hnot : ¬ ∀ x y : Fin 4, s₃.comp x = s₃.comp y := fun h ↦
      (by dsimp [s₃, mergeComp]; decide : s₃.comp 0 ≠ s₃.comp 1) (h 0 1)
    simp [cos1Graph, hnot]

/-! ### Spin multiplicities and penultimate-level CoS-1 graph (`main.tex:78,80`) -/

/-- Number of vertex spin colorings `φ : Fin (2 * n) → Fin N` constant on every `σ`-cycle and
satisfying `φ x ≠ φ (P.bar x)` across every interaction line of `P`. -/
def spinColoringsPerm (N : ℕ) {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter (fun φ : Fin (2 * n) → Fin N ↦
    (∀ x, φ (σ x) = φ x) ∧ ∀ x, φ x ≠ φ (P.bar x))).card

theorem spinColoringsPerm_def (N : ℕ) {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) :
    spinColoringsPerm N P σ = (Finset.univ.filter (fun φ : Fin (2 * n) → Fin N ↦
      (∀ x, φ (σ x) = φ x) ∧ ∀ x, φ x ≠ φ (P.bar x))).card := by rfl

/-- Spin- and topology-dependent multiplicity `M` (`main.tex:78`) evaluated directly on a
permutation `σ` and interaction pairing `P`. -/
def permSpinMultiplicity (N : ℕ) {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) : ℚ :=
  (spinColoringsPerm N P σ : ℚ) / (2 : ℚ) ^ n

theorem permSpinMultiplicity_def (N : ℕ) {n : ℕ} (P : Pairing n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    permSpinMultiplicity N P σ = (spinColoringsPerm N P σ : ℚ) / (2 : ℚ) ^ n := by rfl

/-- Canonical list of the `n` smaller endpoints `{x : Fin (2 * n) | x < P.bar x}`, picking one
representative per interaction line `{x, P.bar x}` of `P`. -/
def pairingMinVerts {n : ℕ} (P : Pairing n) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (fun x : Fin (2 * n) ↦ decide (x < P.bar x))

private theorem pairingMinVerts_length {n : ℕ} (P : Pairing n) :
    (pairingMinVerts P).length = n := by
  let s₁ := Finset.univ.filter (fun x : Fin (2 * n) ↦ x < P.bar x)
  let s₂ := Finset.univ.filter (fun x : Fin (2 * n) ↦ P.bar x < x)
  have hfs : (pairingMinVerts P).toFinset = s₁ := by ext x; simp [pairingMinVerts, s₁]
  have hcard_eq : s₁.card = s₂.card := Finset.card_bij (fun x _ ↦ P.bar x)
    (fun x hx ↦ by
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, P.bar_bar] at hx ⊢
      exact hx)
    (fun _ _ _ _ h ↦ P.bar_injective h)
    (fun y hy ↦ by
      simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨P.bar y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, P.bar_bar y⟩)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext x; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact lt_or_gt_of_ne (P.no_fixed x).symm
  have hsum : s₁.card + s₂.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hnd : (pairingMinVerts P).Nodup := (List.nodup_finRange (2 * n)).filter _
  rw [← List.toFinset_card_of_nodup hnd, hfs]; omega

/-- Index of the canonical cycle in `permCycles σ` containing `x`. -/
def permCycleIdx {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (x : Fin (2 * n)) :
    Fin (permNumCycles σ) :=
  ⟨(permCycles σ).findIdx (fun cyc ↦ decide (x ∈ cyc)), by
    rw [permNumCycles_def, List.findIdx_lt_length]
    obtain ⟨cyc, hc, hxc⟩ := List.mem_flatten.mp (permCycles_mem_flatten σ x)
    exact ⟨cyc, hc, decide_eq_true hxc⟩⟩

private theorem nodup_flatten_mem_unique {α : Type*} :
    ∀ (cs : List (List α)) (_ : cs.flatten.Nodup) (i j : ℕ)
      (hi : i < cs.length) (hj : j < cs.length) (x : α), x ∈ cs[i] → x ∈ cs[j] → i = j
  | [], _, _, _, hi, _, _, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _, _, _ => rfl
  | _ :: cs, hnd, 0, j + 1, _, hj, x, hxi, hxj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hj' : j < cs.length := by simp at hj; omega
    exact (hnd.2.2 x hxi x
      (List.mem_flatten.mpr ⟨cs[j], List.getElem_mem hj', hxj⟩) rfl).elim
  | _ :: cs, hnd, i + 1, 0, hi, _, x, hxi, hxj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hi' : i < cs.length := by simp at hi; omega
    exact (hnd.2.2 x hxj x
      (List.mem_flatten.mpr ⟨cs[i], List.getElem_mem hi', hxi⟩) rfl).elim
  | _ :: cs, hnd, i + 1, j + 1, hi, hj, x, hxi, hxj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    exact congrArg Nat.succ (nodup_flatten_mem_unique cs hnd.2.1 i j
      (by simp at hi; omega) (by simp at hj; omega) x hxi hxj)

private theorem mem_permCycles_permCycleIdx {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (x : Fin (2 * n)) :
    x ∈ (permCycles σ)[(permCycleIdx σ x).val]'(permNumCycles_def σ ▸ (permCycleIdx σ x).isLt) :=
  decide_eq_true_eq.mp (List.findIdx_getElem (xs := permCycles σ)
    (p := fun cyc ↦ decide (x ∈ cyc)) (w := permNumCycles_def σ ▸ (permCycleIdx σ x).isLt))

private theorem permCycleIdx_eq_of_mem {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    {x : Fin (2 * n)} {i : Fin (permNumCycles σ)}
    (hx : x ∈ (permCycles σ)[i.val]'(permNumCycles_def σ ▸ i.isLt)) :
    permCycleIdx σ x = i :=
  Fin.ext (nodup_flatten_mem_unique (permCycles σ)
    ((isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)).2.1 _ _
    (permNumCycles_def σ ▸ (permCycleIdx σ x).isLt) (permNumCycles_def σ ▸ i.isLt) x
    (mem_permCycles_permCycleIdx σ x) hx)

private theorem perm_invariant_eq_cycle_head {n N : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    {φ : Fin (2 * n) → Fin N} (hφ : ∀ y, φ (σ y) = φ y)
    {cyc : List (Fin (2 * n))} (hc : cyc ∈ permCycles σ) (hcne : cyc ≠ []) :
    ∀ (i : ℕ) (hi : i < cyc.length), φ (GetElem.getElem cyc i hi) = φ (cyc.head hcne) := by
  have hpart := (isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)
  intro i; induction i with
  | zero => intro _; rw [List.head_eq_getElem]
  | succ i ih =>
    intro hi; have hnext := cycleListPerm_next (permCycles σ) hpart.2.1 hc i (by omega)
    rw [cycleListPerm_permCycles] at hnext
    have hget : GetElem.getElem cyc ((i + 1) % cyc.length) (Nat.mod_lt _ (by omega)) =
        GetElem.getElem cyc (i + 1) hi := by congr 1; exact Nat.mod_eq_of_lt hi
    rw [← hget, ← hnext, hφ, ih (by omega)]

/-- Loop-interaction multigraph edge list of `σ` under `P`, containing one edge
`(cycle(x), cycle(P.bar x))` per interaction line `{x, P.bar x}`. -/
def permLoopEdges {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) :
    List (Fin (permNumCycles σ) × Fin (permNumCycles σ)) :=
  (pairingMinVerts P).map fun x ↦ (permCycleIdx σ x, permCycleIdx σ (P.bar x))

/-- Permutation-level spin multiplicity `permSpinMultiplicity N P σ` agrees with
`spinMultiplicity N (permNumCycles σ) (permLoopEdges P σ)` on the fermionic loop multigraph. -/
theorem permSpinMultiplicity_eq_spinMultiplicity {n : ℕ} (N : ℕ) (P : Pairing n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    permSpinMultiplicity N P σ =
      spinMultiplicity N (permNumCycles σ) (permLoopEdges P σ) := by
  rw [permSpinMultiplicity_def, spinMultiplicity_def, spinColoringsPerm_def, spinColorings_def,
    show (permLoopEdges P σ).length = n by simp [permLoopEdges, pairingMinVerts_length]]
  congr 1
  have hpart := (isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)
  have hne : ∀ i : Fin (permNumCycles σ),
      (permCycles σ)[i.val]'(permNumCycles_def σ ▸ i.isLt) ≠ [] := fun i ↦
    hpart.1 _ (List.getElem_mem (permNumCycles_def σ ▸ i.isLt))
  let toLoop : (Fin (2 * n) → Fin N) → Fin (permNumCycles σ) → Fin N :=
    fun φ i ↦ φ (((permCycles σ)[i.val]'(permNumCycles_def σ ▸ i.isLt)).head (hne i))
  have hval : ∀ {φ : Fin (2 * n) → Fin N}, (∀ y, φ (σ y) = φ y) →
      ∀ x, φ x = toLoop φ (permCycleIdx σ x) := fun hφ x ↦ by
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (mem_permCycles_permCycleIdx σ x)
    have hinv := perm_invariant_eq_cycle_head σ hφ (List.getElem_mem _) (hne _) k hk
    rwa [hkx] at hinv
  refine congrArg Nat.cast (Finset.card_bij (fun φ _ ↦ toLoop φ) ?_ ?_ ?_)
  · intro φ hφ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    rintro _ he; simp only [permLoopEdges, List.mem_map] at he; rcases he with ⟨x, _, rfl⟩
    rw [← hval hφ.1 x, ← hval hφ.1 (P.bar x)]; exact hφ.2 x
  · intro φ₁ hφ₁ φ₂ hφ₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ₁ hφ₂
    ext x; rw [hval hφ₁.1 x, hval hφ₂.1 x, heq]
  · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨fun x ↦ τ (permCycleIdx σ x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro x
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (mem_permCycles_permCycleIdx σ x)
      have hnext := cycleListPerm_next (permCycles σ) hpart.2.1 (List.getElem_mem _) k hk
      rw [cycleListPerm_permCycles, hkx] at hnext; dsimp only
      rw [permCycleIdx_eq_of_mem σ (hnext ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))]
    · intro x; rcases lt_or_gt_of_ne (P.no_fixed x).symm with hlt | hgt
      · exact hτ _ (List.mem_map.mpr ⟨x, by simp [pairingMinVerts, hlt], rfl⟩)
      · exact (hτ _ (List.mem_map.mpr
          ⟨P.bar x, by simp [pairingMinVerts, show P.bar x < x from hgt], rfl⟩)).symm.imp
          fun h ↦ by simpa using h
    · ext i; dsimp only [toLoop]; rw [permCycleIdx_eq_of_mem σ (List.head_mem (hne i))]

/-- Extended CoS-1 state `[h, e] ⊗ (R, L)` tracking `state` and `loopId` (assigning each visited
vertex to the head of its fermionic cycle, determining the loop-interaction connections for `M` in
`main.tex:78`). -/
@[ext]
structure CoS1MultState (n : ℕ) where
  /-- Underlying CoS-1 component-tracking state `[h, e] ⊗ (visited, comp)`. -/
  state : CoS1State n
  /-- Head (smallest vertex) of the fermionic cycle containing each visited vertex. -/
  loopId : Fin (2 * n) → Fin (2 * n)
deriving DecidableEq

instance instFintypeCoS1MultState (n : ℕ) : Fintype (CoS1MultState n) :=
  Fintype.ofEquiv (CoS1State n × (Fin (2 * n) → Fin (2 * n)))
    { toFun := fun ⟨s, l⟩ ↦ ⟨s, l⟩, invFun := fun ms ↦ ⟨ms.state, ms.loopId⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Node type of the multiplicity-weighted CoS-1 layered DAG (`none` is the `result` node). -/
abbrev CoS1MultNode (n : ℕ) := Option (CoS1MultState n)

/-- Single transition step of the multiplicity-weighted CoS-1 DAG, advancing `state` via
`cos1Step` and recording the cycle head of `v` in `loopId`. -/
def cos1MultStep {n : ℕ} (P : Pairing n) (ms : CoS1MultState n) (isClose : Bool)
    (v : Fin (2 * n)) : Option (CoS1MultState n) :=
  (cos1Step P ms.state isClose v).map fun st' ↦
    ⟨st', Function.update ms.loopId v (if isClose then v else ms.state.head)⟩

/-- Number of `N`-spin colorings of `Fin (2 * n)` constant on the cycles of `ms.loopId` and
excluding same-spin interactions under `P`. -/
def stateSpinColorings (N : ℕ) {n : ℕ} (P : Pairing n) (ms : CoS1MultState n) : ℕ :=
  (Finset.univ.filter (fun φ : Fin (2 * n) → Fin N ↦
    (∀ x, φ x = φ (ms.loopId x)) ∧ ∀ x, φ x ≠ φ (P.bar x))).card

theorem stateSpinColorings_def (N : ℕ) {n : ℕ} (P : Pairing n) (ms : CoS1MultState n) :
    stateSpinColorings N P ms = (Finset.univ.filter (fun φ : Fin (2 * n) → Fin N ↦
      (∀ x, φ x = φ (ms.loopId x)) ∧ ∀ x, φ x ≠ φ (P.bar x))).card := by rfl

/-- Penultimate-level spin multiplicity `M` computed from the cycle-membership map `ms.loopId`. -/
def stateSpinMultiplicity (N : ℕ) {n : ℕ} (P : Pairing n) (ms : CoS1MultState n) : ℚ :=
  (stateSpinColorings N P ms : ℚ) / (2 : ℚ) ^ n

theorem stateSpinMultiplicity_def (N : ℕ) {n : ℕ} (P : Pairing n) (ms : CoS1MultState n) :
    stateSpinMultiplicity N P ms = (stateSpinColorings N P ms : ℚ) / (2 : ℚ) ^ n := by rfl

/-- Multiplicity-weighted CoS-1 layered DAG (`main.tex:78`), multiplying closing edges at the
penultimate level `l = 2 * n - 1` by `stateSpinMultiplicity N P ms`. -/
def cos1MultGraph (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    LayeredDAG (2 * n) (CoS1MultNode n) R where
  init x :=
    if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩
      if x = some ⟨⟨v₀, v₀, {v₀}, id⟩, id⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b :=
    if l.val + 1 < 2 * n then
      match a, b with
      | some ms, some ms' =>
        (if cos1MultStep P ms false ms'.state.curr = some ms' then
          g ms.state.curr ms'.state.curr else 0) +
        (if cos1MultStep P ms true ms'.state.curr = some ms' then
          -g ms.state.curr ms.state.head else 0)
      | _, _ => 0
    else
      match a, b with
      | some ms, none =>
        if ms.state.visited = Finset.univ ∧ ∀ x y : Fin (2 * n), ms.state.comp x = ms.state.comp y
        then algebraMap ℚ R (stateSpinMultiplicity N P ms) * (-g ms.state.curr ms.state.head)
        else 0
      | _, _ => 0

private theorem evalStepSeq_cos1MultStep_spec {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      (evalStepSeq ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩, id⟩
          (cos1MultStep P) w).map CoS1MultState.state =
        evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩ (cos1Step P) w ∧
      (∀ ms : CoS1MultState n,
        evalStepSeq ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩, id⟩
          (cos1MultStep P) w = some ms →
        ∀ cyc ∈ walkCycles w, ∀ x ∈ cyc, ∀ h : cyc ≠ [], ms.loopId x = cyc.head h)
  | 0, (v₀, steps) => by
    rw [evalStepSeq_zero, evalStepSeq_zero, walkCycles_zero]
    split_ifs with hv₀
    · refine ⟨by simp, fun ms hms cyc hc x hx _ ↦ ?_⟩
      injection hms with hms; subst hms
      simp only [List.mem_singleton] at hc; subst hc
      rw [List.mem_singleton] at hx; rw [hx]; rfl
    · simp
  | k + 1, (v₀, steps) => by
    obtain ⟨ih_map, ih_loop⟩ := evalStepSeq_cos1MultStep_spec hn P (v₀, Fin.init steps)
    obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [evalStepSeq_succ, evalStepSeq_succ, walkCycles_succ]
    set cs := walkCycles (v₀, Fin.init steps); set v' := (steps (Fin.last k)).2
    rcases hprev : evalStepSeq _ (cos1MultStep P) (v₀, Fin.init steps) with _ | ms
    · rw [hprev] at ih_map; simp only [Option.map_none] at ih_map; rw [← ih_map]; simp
    · rw [hprev] at ih_map; simp only [Option.map_some] at ih_map; rw [← ih_map]
      refine ⟨by dsimp only [cos1MultStep]; cases cos1Step P ms.state _ v' <;> simp,
        fun ms' hms' ↦ ?_⟩
      dsimp only [cos1MultStep] at hms'
      rcases hst : cos1Step P ms.state (steps (Fin.last k)).1 v' with _ | st'
      · rw [hst] at hms'; simp at hms'
      · rw [hst] at hms'; simp only [Option.map_some, Option.some.injEq] at hms'; subst hms'
        have hev_prev : evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
            (cos1Step P) (v₀, Fin.init steps) = some ms.state := ih_map.symm
        have hev_curr : evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
            (cos1Step P) (v₀, steps) = some st' := by rw [evalStepSeq_succ, hev_prev]; exact hst
        have hcan' := ((evalStepSeq_cos1Step_spec hn P (v₀, steps)).1.mp ⟨st', hev_curr⟩).2
        rw [walkCycles_succ] at hcan'
        have hv'_not : v' ∉ cs.flatten :=
          ((isCanonicalCycleList_step_iff hn _ cs hne hmem _).mp hcan').2.1
        have hhead_ms : ms.state.head = lastCycleHead hn cs :=
          ((evalStepSeq_cos1Step_spec hn P (v₀, Fin.init steps)).2 ms.state hev_prev).2.1
        intro cyc hc x hx hcne
        cases hb : (steps (Fin.last k)).1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        · rcases (mem_appendToLastCycle_iff cs hne v' cyc).mp hc with hdrop | hlast
          · have hx_ne : x ≠ v' :=
              fun h ↦ hv'_not (h ▸ List.mem_flatten.mpr ⟨cyc, List.dropLast_subset _ hdrop, hx⟩)
            rw [Function.update_of_ne hx_ne]
            exact ih_loop ms hprev cyc (List.dropLast_subset _ hdrop) x hx hcne
          · have hc_hd :
                cyc.head hcne = (cs.getLast hne).head (hmem _ (List.getLast_mem hne)) := by
              obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hmem _ (List.getLast_mem hne))
              simp [hlast, hal]
            have hc_head_eq : cyc.head hcne = ms.state.head := by
              rw [hc_hd, ← lastCycleHead_eq_getLast hn cs hne hmem, ← hhead_ms]
            rw [hlast, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx_last | rfl
            · have hx_ne : x ≠ v' := fun h ↦
                hv'_not (h ▸ List.mem_flatten.mpr ⟨cs.getLast hne, List.getLast_mem hne, hx_last⟩)
              rw [Function.update_of_ne hx_ne,
                ih_loop ms hprev _ (List.getLast_mem hne) x hx_last, hc_hd]
            · rw [Function.update_self, hc_head_eq]
        · rw [List.mem_append, List.mem_singleton] at hc
          rcases hc with hccs | rfl
          · have hx_ne : x ≠ v' := fun h ↦ hv'_not (h ▸ List.mem_flatten.mpr ⟨cyc, hccs, hx⟩)
            rw [Function.update_of_ne hx_ne]; exact ih_loop ms hprev cyc hccs x hx hcne
          · simp only [List.mem_singleton] at hx; subst hx; rw [Function.update_self]; rfl

private theorem stateSpinMultiplicity_eq_permSpinMultiplicity {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (N : ℕ) {w : WalkStepSeq n (2 * n - 1)} {ms : CoS1MultState n}
    (hev : evalStepSeq ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩, id⟩
      (cos1MultStep P) w = some ms) (hvis : ms.state.visited = Finset.univ) :
    stateSpinMultiplicity N P ms = permSpinMultiplicity N P (cycleListPerm (walkCycles w)) := by
  have hev_base : evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
      (cos1Step P) w = some ms.state := by
    have hm := (evalStepSeq_cos1MultStep_spec hn P w).1
    rw [hev, Option.map_some] at hm; exact hm.symm
  obtain ⟨_, hcan⟩ := (evalStepSeq_cos1Step_spec hn P w).1.mp ⟨ms.state, hev_base⟩
  obtain ⟨hvis_eq, _, _, _⟩ := (evalStepSeq_cos1Step_spec hn P w).2 ms.state hev_base
  have huniv : ∀ x : Fin (2 * n), x ∈ (walkCycles w).flatten := fun x ↦
    List.mem_toFinset.mp (hvis_eq ▸ hvis ▸ Finset.mem_univ x)
  have hloop := (evalStepSeq_cos1MultStep_spec hn P w).2 ms hev
  set σ := cycleListPerm (walkCycles w)
  have hcyc : permCycles σ = walkCycles w := permCycles_cycleListPerm hcan huniv
  have hpart := (isCyclePartition_def _ _).mp (permCycles_isCyclePartition σ)
  rw [stateSpinMultiplicity_def, permSpinMultiplicity_def, stateSpinColorings_def,
    spinColoringsPerm_def]
  congr 2; congr 1; ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ ?_, h2⟩⟩
  · obtain ⟨cyc, hc, hx⟩ := List.mem_flatten.mp (huniv x)
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have hcne : cyc ≠ [] := hpart.1 cyc (hcyc ▸ hc)
    have hnext :=
      cycleListPerm_next (walkCycles w) ((isCanonicalCycleList_def _).mp hcan).2.1 hc k hk
    rw [hkx] at hnext
    rw [h1 (σ x), hloop cyc hc (σ x) (hnext ▸ List.getElem_mem (Nat.mod_lt _ (by omega))) hcne,
      ← hloop cyc hc x hx hcne, ← h1 x]
  · obtain ⟨cyc, hc, hx⟩ := List.mem_flatten.mp (huniv x)
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have hinv := perm_invariant_eq_cycle_head σ h1 (hcyc ▸ hc) (hpart.1 cyc (hcyc ▸ hc)) k hk
    rwa [hkx, ← hloop cyc hc x hx (hpart.1 cyc (hcyc ▸ hc))] at hinv

/-- Penultimate-level evaluation of the multiplicity-weighted CoS-1 layered DAG (`main.tex:78`)
equals the sum over connected permutations weighted by `permSpinMultiplicity N P σ`, sign,
and propagator product. -/
theorem cos1MultGraph_eval_eq_sum {n : ℕ} (hn : 0 < n) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] (N : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos1MultGraph n P N g).totalVal =
      ∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        algebraMap ℚ R (permSpinMultiplicity N P σ) *
          (Equiv.Perm.sign σ : R) * permWeight g σ := by
  let s₀ : CoS1State n := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}, id⟩
  let ms₀ : CoS1MultState n := ⟨s₀, id⟩
  rw [optionDAG_totalVal_eq_sum_walks_weighted hn g ms₀
    (fun ms ↦ ms.state.curr) (fun ms ↦ ms.state.head) rfl rfl (cos1MultStep P)
    (fun _ _ _ _ h ↦ by
      rcases Option.map_eq_some_iff.mp h with ⟨_, hst, rfl⟩; exact cos1Step_curr hst)
    (fun _ _ _ _ h ↦ by
      rcases Option.map_eq_some_iff.mp h with ⟨_, hst, rfl⟩; exact cos1Step_head hst)
    (fun _ _ _ ⟨hf, ht⟩ ↦ by
      rcases Option.map_eq_some_iff.mp hf with ⟨_, hsf, rfl⟩
      rcases Option.map_eq_some_iff.mp ht with ⟨_, hst, heq⟩
      injection heq with hst_eq; subst hst_eq; exact cos1Step_disj ⟨hsf, hst⟩)
    (fun ms : CoS1MultState n ↦
      ms.state.visited = Finset.univ ∧ ∀ x y, ms.state.comp x = ms.state.comp y)
    (fun ms ↦ algebraMap ℚ R (stateSpinMultiplicity N P ms)) (cos1MultGraph n P N g)
    (fun x ↦ by simp [cos1MultGraph, hn, ms₀, s₀]) (fun l hl ms ms' ↦ by simp [cos1MultGraph, hl])
    (fun l hl a b ↦ by
      have hnot : ¬ l.val + 1 < 2 * n := by omega
      simp only [cos1MultGraph, hnot, ↓reduceIte]; cases a <;> cases b <;> simp)
    (fun l b ↦ by simp only [cos1MultGraph]; split_ifs <;> rfl)
    (fun l hl a ↦ by simp only [cos1MultGraph, hl, ↓reduceIte])]
  have hwalk := cos1Walk_sum_eq hn P g
    (fun w ↦ match evalStepSeq ms₀ (cos1MultStep P) w with
      | some ms => algebraMap ℚ R (stateSpinMultiplicity N P ms) | none => 0)
    (fun σ ↦ algebraMap ℚ R (permSpinMultiplicity N P σ))
    (fun w s hev_s hvis ↦ by
      have hm := (evalStepSeq_cos1MultStep_spec hn P w).1; rw [hev_s] at hm
      cases hev_m : evalStepSeq ms₀ (cos1MultStep P) w with
      | none => rw [hev_m, Option.map_none] at hm; cases hm
      | some ms =>
        rw [hev_m, Option.map_some, Option.some.injEq] at hm; subst hm
        dsimp only; rw [stateSpinMultiplicity_eq_permSpinMultiplicity hn P N hev_m hvis])
  refine Eq.trans ?_ (hwalk.trans (Finset.sum_congr rfl fun σ _ ↦ by ring))
  refine Finset.sum_congr (Finset.ext fun w ↦ ?_) fun w _ ↦ by
    cases evalStepSeq ms₀ (cos1MultStep P) w <;> rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hm := (evalStepSeq_cos1MultStep_spec hn P w).1
  constructor
  · rintro ⟨ms, hev, h⟩; rw [hev, Option.map_some] at hm; exact ⟨ms.state, hm.symm, h⟩
  · rintro ⟨s, hev, h⟩; rw [hev] at hm
    cases hev_m : evalStepSeq ms₀ (cos1MultStep P) w with
    | none => rw [hev_m, Option.map_none] at hm; cases hm
    | some ms => rw [hev_m, Option.map_some, Option.some.injEq] at hm; exact ⟨ms, rfl, hm ▸ h⟩

/-- For `SU(2)` (`N = 2`), a 2-loop diagram with 2 interaction lines connecting the two loops has
spin multiplicity `1 / 2` under the formula of `main.tex:78`. -/
theorem spinMultiplicity_su2_twoLoop : spinMultiplicity 2 2 [(0, 1), (0, 1)] = 1 / 2 := by
  rw [spinMultiplicity_def, spinColorings_def]
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun σ ↦ (σ 0, σ 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2,
      left_inv := fun σ ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard :
      (Finset.univ.filter (fun σ : Fin 2 → Fin 2 ↦ ∀ x ∈ [(0, 1), (0, 1)], σ x.1 ≠ σ x.2)).card =
        (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)).card :=
    Finset.card_bij (fun σ _ ↦ e σ)
      (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact fun h ↦ hσ _ (List.mem_cons_self ..) h)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨e.symm p, by simp [e, hp], e.apply_symm_apply p⟩)
  rw [hcard, show (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)).card = 2 by decide]
  norm_num

/-- Counterexample to the `M = 1` assertion for `SU(2)` (`main.tex:80`): the 2-loop
2-interaction multiplicity evaluates to `1 / 2 ≠ 1` under the `main.tex:78` formula. -/
theorem spinMultiplicity_su2_twoLoop_ne_one : spinMultiplicity 2 2 [(0, 1), (0, 1)] ≠ 1 := by
  rw [spinMultiplicity_su2_twoLoop]; norm_num

end

end Papers.arxiv_2309_13774
