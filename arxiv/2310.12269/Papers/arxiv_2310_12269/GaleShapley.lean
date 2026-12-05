module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Edge-Duplication Construction, Gale–Shapley, and Claim 3

Formalization of the six-copy edge-duplication construction, constructive Gale–Shapley deferred
acceptance on finite bipartite multigraphs, and Claim 3 (`claim:key`, `main.tex:343-374`) of
Gergely Csáji and Frederik Glitzner, "Weakly-Popular and Super-Popular Matchings with Ties and
Their Connection to Stable Matchings" (`arXiv:2310.12269`).

## Main definitions

* `Papers.arxiv_2310_12269.StrictPrefInstance`: finite bipartite multigraph with strict linear
  preferences and constructive `galeShapley`.
* `Papers.arxiv_2310_12269.EdgeCopy`, `DupEdge`, `dupGraph`, `dupStrictPref`, `projectMatching`.

## Main results

* `Papers.arxiv_2310_12269.StrictPrefInstance.isStrictStable_galeShapley`: Gale–Shapley always
  outputs a stable matching in any finite strict bipartite multigraph.
* `Papers.arxiv_2310_12269.claim_key_1` through `claim_key_6`: all six points of Claim 3
  (`main.tex:343-356`), together with compiling counterexamples to the literal equalities in
  points 2 and 6 (`claim_key_point2_literal_counterexample`,
  `claim_key_point6_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2310_12269

open Finset

/-! ### Strict bipartite multigraphs and constructive Gale–Shapley -/

/-- A bipartite multigraph with strict preferences on incident edges, given by injective key maps
into linearly ordered types (larger key means strictly more preferred). -/
structure StrictPrefInstance (U W E α β : Type*) [LinearOrder α] [LinearOrder β] where
  /-- The underlying bipartite multigraph. -/
  graph : BipartiteGraph U W E
  /-- Strict preference key for $U$-endpoints (larger is better). -/
  uKey : E → α
  /-- Strict preference key for $W$-endpoints (larger is better). -/
  wKey : E → β
  /-- Distinct edges incident to the same $u \in U$ have distinct $U$-keys. -/
  uKey_inj : ∀ e₁ e₂ : E, graph.uEnd e₁ = graph.uEnd e₂ → uKey e₁ = uKey e₂ → e₁ = e₂
  /-- Distinct edges incident to the same $w \in W$ have distinct $W$-keys. -/
  wKey_inj : ∀ e₁ e₂ : E, graph.wEnd e₁ = graph.wEnd e₂ → wKey e₁ = wKey e₂ → e₁ = e₂

namespace StrictPrefInstance

variable {U W E α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Agent $u \in U$ strictly prefers edge $e$ over optional partner `opt` (every acceptable edge
strictly beats being unmatched `none`). -/
@[expose] def uPrefersOpt (S : StrictPrefInstance U W E α β) (e : E) : Option E → Prop
  | none => True
  | some f => S.uKey f < S.uKey e

/-- Agent $w \in W$ strictly prefers edge $e$ over optional partner `opt`. -/
@[expose] def wPrefersOpt (S : StrictPrefInstance U W E α β) (e : E) : Option E → Prop
  | none => True
  | some f => S.wKey f < S.wKey e

/-- Edge $e \notin M$ blocks $M$ in `S` if both endpoints strictly prefer $e$ over their partners
in $M$. -/
structure IsStrictBlocking (S : StrictPrefInstance U W E α β) (M : Finset E) (e : E) : Prop where
  /-- The edge is not in $M$. -/
  notMem : e ∉ M
  /-- The $U$-endpoint strictly prefers $e$. -/
  u_prefers : S.uPrefersOpt e (S.graph.partnerU M (S.graph.uEnd e))
  /-- The $W$-endpoint strictly prefers $e$. -/
  w_prefers : S.wPrefersOpt e (S.graph.partnerW M (S.graph.wEnd e))

/-- A matching $M$ is stable in the strict multigraph `S` if no edge blocks it. -/
structure IsStrictStable (S : StrictPrefInstance U W E α β) (M : Finset E) : Prop where
  /-- $M$ is a matching. -/
  isMatching : S.graph.IsMatching M
  /-- No edge strictly blocks $M$. -/
  no_blocking : ∀ e : E, ¬ S.IsStrictBlocking M e

private noncomputable def bestU [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) (u : U) : Option E := by
  classical
  let avail := univ.filter (fun e => e ∉ R ∧ S.graph.uEnd e = u)
  exact if h : avail.Nonempty then
    some (avail.exists_max_image S.uKey h).choose
  else none

private theorem bestU_spec [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) (u : U) {e : E} (h : S.bestU R u = some e) :
    e ∉ R ∧ S.graph.uEnd e = u ∧
      ∀ f : E, f ∉ R → S.graph.uEnd f = u → S.uKey f ≤ S.uKey e := by
  classical
  unfold bestU at h
  dsimp only at h
  split_ifs at h with hne
  have heq := Option.some.inj h
  subst heq
  have hsp := (Finset.exists_max_image _ S.uKey hne).choose_spec
  have hmem := mem_filter.mp hsp.1
  exact ⟨hmem.2.1, hmem.2.2, fun f hfR hfu =>
    hsp.2 f (mem_filter.mpr ⟨mem_univ f, hfR, hfu⟩)⟩

private theorem bestU_ne_none_of_avail [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) {e : E} (heR : e ∉ R) :
    ∃ f : E, S.bestU R (S.graph.uEnd e) = some f ∧ S.uKey e ≤ S.uKey f := by
  classical
  have hne : (univ.filter (fun g => g ∉ R ∧ S.graph.uEnd g = S.graph.uEnd e)).Nonempty :=
    ⟨e, mem_filter.mpr ⟨mem_univ e, heR, rfl⟩⟩
  unfold bestU
  dsimp only
  rw [dite_eq_left hne]
  exact ⟨_, rfl, (Finset.exists_max_image _ S.uKey hne).choose_spec.2 e
    (mem_filter.mpr ⟨mem_univ e, heR, rfl⟩)⟩

private noncomputable def proposed [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) : Finset E := by
  classical
  exact univ.filter (fun e => S.bestU R (S.graph.uEnd e) = some e)

private noncomputable def bestW [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) (w : W) : Option E := by
  classical
  let avail := (S.proposed R).filter (fun e => S.graph.wEnd e = w)
  exact if h : avail.Nonempty then
    some (avail.exists_max_image S.wKey h).choose
  else none

private theorem bestW_spec [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) (w : W) {e : E} (h : S.bestW R w = some e) :
    e ∈ S.proposed R ∧ S.graph.wEnd e = w ∧
      ∀ f ∈ S.proposed R, S.graph.wEnd f = w → S.wKey f ≤ S.wKey e := by
  classical
  unfold bestW at h
  dsimp only at h
  split_ifs at h with hne
  have heq := Option.some.inj h
  subst heq
  have hsp := (Finset.exists_max_image _ S.wKey hne).choose_spec
  have hmem := mem_filter.mp hsp.1
  exact ⟨hmem.1, hmem.2, fun f hfP hfw => hsp.2 f (mem_filter.mpr ⟨hfP, hfw⟩)⟩

private theorem bestW_ne_none_of_proposed [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) {e : E} (heP : e ∈ S.proposed R) :
    ∃ f : E, S.bestW R (S.graph.wEnd e) = some f ∧ S.wKey e ≤ S.wKey f := by
  classical
  have hne : ((S.proposed R).filter (fun g => S.graph.wEnd g = S.graph.wEnd e)).Nonempty :=
    ⟨e, mem_filter.mpr ⟨heP, rfl⟩⟩
  unfold bestW
  dsimp only
  rw [dite_eq_left hne]
  exact ⟨_, rfl, (Finset.exists_max_image _ S.wKey hne).choose_spec.2 e
    (mem_filter.mpr ⟨heP, rfl⟩)⟩

private noncomputable def newlyRejected [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) : Finset E := by
  classical
  exact (S.proposed R).filter (fun e => S.bestW R (S.graph.wEnd e) ≠ some e)

private noncomputable def daStep [Fintype E] (S : StrictPrefInstance U W E α β)
    (R : Finset E) : Finset E := by
  classical
  exact R ∪ S.newlyRejected R

private noncomputable def daIter [Fintype E] (S : StrictPrefInstance U W E α β) : ℕ → Finset E
  | 0 => ∅
  | k + 1 => S.daStep (S.daIter k)

private def DAInv [Fintype E] (S : StrictPrefInstance U W E α β) (R : Finset E) : Prop :=
  ∀ e ∈ R, ∃ f : E, S.bestW R (S.graph.wEnd e) = some f ∧ S.wKey e < S.wKey f

private theorem daInv_step [Fintype E] (S : StrictPrefInstance U W E α β) {R : Finset E}
    (hInv : S.DAInv R) : S.DAInv (S.daStep R) := by
  classical
  have hHeld : ∀ w e, S.bestW R w = some e → e ∈ S.proposed (S.daStep R) := by
    intro w e hbw
    have ⟨heP, hew, _⟩ := S.bestW_spec R w hbw
    have heBestU : S.bestU R (S.graph.uEnd e) = some e := (mem_filter.mp heP).2
    have ⟨heR, _, hmaxU⟩ := S.bestU_spec R (S.graph.uEnd e) heBestU
    have heNotNew : e ∉ S.newlyRejected R := by
      intro hmem
      have hne := (mem_filter.mp hmem).2
      rw [hew] at hne
      exact hne hbw
    have heNotR' : e ∉ S.daStep R := by
      unfold daStep; simp [heR, heNotNew]
    obtain ⟨f, hfBest, hle⟩ := S.bestU_ne_none_of_avail (S.daStep R) heNotR'
    have ⟨hfNotR', hfu, _⟩ := S.bestU_spec (S.daStep R) (S.graph.uEnd e) hfBest
    have hfNotR : f ∉ R := fun hfR => hfNotR' (mem_union_left _ hfR)
    have hle' : S.uKey f ≤ S.uKey e := hmaxU f hfNotR hfu
    have hfe : f = e := S.uKey_inj f e hfu (le_antisymm hle' hle)
    rw [hfe] at hfBest
    exact mem_filter.mpr ⟨mem_univ e, hfBest⟩
  have hMonoW : ∀ w e, S.bestW R w = some e →
      ∃ f : E, S.bestW (S.daStep R) w = some f ∧ S.wKey e ≤ S.wKey f := by
    intro w e hbw
    have heP' := hHeld w e hbw
    have hew := (S.bestW_spec R w hbw).2.1
    rw [← hew]
    exact S.bestW_ne_none_of_proposed (S.daStep R) heP'
  intro e heStep
  unfold daStep at heStep
  rcases mem_union.mp heStep with heR | heNew
  · obtain ⟨g, hgw, hlt⟩ := hInv e heR
    obtain ⟨f, hfw, hle⟩ := hMonoW (S.graph.wEnd e) g hgw
    exact ⟨f, hfw, lt_of_lt_of_le hlt hle⟩
  · have hmem := mem_filter.mp heNew
    obtain ⟨g, hgw, hle1⟩ := S.bestW_ne_none_of_proposed R hmem.1
    have hne : g ≠ e := fun hge => hmem.2 (hge ▸ hgw)
    have hgwEnd := (S.bestW_spec R (S.graph.wEnd e) hgw).2.1
    have hlt : S.wKey e < S.wKey g :=
      lt_of_le_of_ne hle1 (fun heq => hne (S.wKey_inj g e hgwEnd heq.symm))
    obtain ⟨f, hfw, hle2⟩ := hMonoW (S.graph.wEnd e) g hgw
    exact ⟨f, hfw, lt_of_lt_of_le hlt hle2⟩

private theorem daInv_iter [Fintype E] (S : StrictPrefInstance U W E α β) (k : ℕ) :
    S.DAInv (S.daIter k) := by
  induction k with
  | zero => intro e he; exact absurd he (notMem_empty e)
  | succ k ih => exact S.daInv_step ih

private theorem daIter_subset_succ [Fintype E] (S : StrictPrefInstance U W E α β) (k : ℕ) :
    S.daIter k ⊆ S.daIter (k + 1) := by
  classical
  exact subset_union_left

private theorem card_daIter_strict_of_nonempty [Fintype E] (S : StrictPrefInstance U W E α β)
    (k : ℕ) (hne : (S.newlyRejected (S.daIter k)).Nonempty) :
    (S.daIter k).card < (S.daIter (k + 1)).card := by
  classical
  obtain ⟨e, heNew⟩ := hne
  have heP : e ∈ S.proposed (S.daIter k) := (mem_filter.mp heNew).1
  have heNotR : e ∉ S.daIter k := (S.bestU_spec (S.daIter k) (S.graph.uEnd e)
    (mem_filter.mp heP).2).1
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨S.daIter_subset_succ k, fun heq => heNotR ?_⟩
  rw [heq]
  exact mem_union_right _ heNew

private theorem newlyRejected_final [Fintype E] (S : StrictPrefInstance U W E α β) :
    S.newlyRejected (S.daIter (Fintype.card E)) = ∅ := by
  classical
  by_contra hne
  have hstep : ∀ j ≤ Fintype.card E, j ≤ (S.daIter j).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hne_j : (S.newlyRejected (S.daIter j)).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hfix : ∀ m, S.daIter (j + m) = S.daIter j := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            change S.daStep (S.daIter (j + m)) = S.daIter j
            rw [ihm]; unfold daStep; simp [hempty]
        have hEq : S.daIter (Fintype.card E) = S.daIter j := by
          have := hfix (Fintype.card E - j)
          rwa [Nat.add_sub_cancel' (le_trans (Nat.le_succ j) hj)] at this
        rw [hEq] at hne
        exact hne hempty
      have hlt := S.card_daIter_strict_of_nonempty j hne_j
      have hih := ih (le_trans (Nat.le_succ j) hj)
      omega
  have hfull : Fintype.card E ≤ (S.daIter (Fintype.card E)).card := hstep _ le_rfl
  have hlt := S.card_daIter_strict_of_nonempty (Fintype.card E) (nonempty_iff_ne_empty.2 hne)
  have hle : (S.daIter (Fintype.card E + 1)).card ≤ Fintype.card E := card_le_univ _
  omega

/-- Constructive $U$-proposing Gale–Shapley deferred acceptance algorithm on any finite strict
bipartite multigraph `S`. -/
noncomputable def galeShapley [Fintype E] (S : StrictPrefInstance U W E α β) : Finset E :=
  S.proposed (S.daIter (Fintype.card E))

/-- The output of `galeShapley` is a stable matching in `S`. -/
theorem isStrictStable_galeShapley [Fintype E] (S : StrictPrefInstance U W E α β) :
    S.IsStrictStable S.galeShapley := by
  classical
  unfold galeShapley
  let R := S.daIter (Fintype.card E)
  have hNR : S.newlyRejected R = ∅ := S.newlyRejected_final
  have hInv : S.DAInv R := S.daInv_iter (Fintype.card E)
  have hW_mem : ∀ e ∈ S.proposed R, S.bestW R (S.graph.wEnd e) = some e := by
    intro e heP
    by_contra hne
    have hmem : e ∈ S.newlyRejected R := mem_filter.mpr ⟨heP, hne⟩
    rw [hNR] at hmem
    exact notMem_empty e hmem
  have hMatch : S.graph.IsMatching (S.proposed R) := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      have hb₁ := (mem_filter.mp h₁).2
      have hb₂ := (mem_filter.mp h₂).2
      rw [hu] at hb₁
      exact Option.some.inj (hb₁.symm.trans hb₂)
    · intro e₁ h₁ e₂ h₂ hw
      have hb₁ := hW_mem e₁ h₁
      have hb₂ := hW_mem e₂ h₂
      rw [hw] at hb₁
      exact Option.some.inj (hb₁.symm.trans hb₂)
  refine ⟨hMatch, fun e hblk => ?_⟩
  rcases hblk with ⟨_, huPref, hwPref⟩
  by_cases heR : e ∈ R
  · obtain ⟨f, hfw, hlt⟩ := hInv e heR
    have ⟨hfP, hfwEnd, _⟩ := S.bestW_spec R (S.graph.wEnd e) hfw
    have hpW : S.graph.partnerW (S.proposed R) (S.graph.wEnd e) = some f :=
      (S.graph.partnerW_eq_some_iff hMatch).2 ⟨hfP, hfwEnd⟩
    rw [hpW] at hwPref
    exact lt_asymm hlt hwPref
  · obtain ⟨f, hfu, hle⟩ := S.bestU_ne_none_of_avail R heR
    have ⟨_, hfuEnd, _⟩ := S.bestU_spec R (S.graph.uEnd e) hfu
    have hfP : f ∈ S.proposed R := by
      refine mem_filter.mpr ⟨mem_univ f, ?_⟩
      rwa [hfuEnd]
    have hpU : S.graph.partnerU (S.proposed R) (S.graph.uEnd e) = some f :=
      (S.graph.partnerU_eq_some_iff hMatch).2 ⟨hfP, hfuEnd⟩
    rw [hpU] at huPref
    exact not_lt_of_ge hle huPref

end StrictPrefInstance

/-! ### The six-copy edge-duplication construction (`main.tex:311-325`) -/

/-- The six parallel edge copy labels $a, b, c, x, y, z$ (`main.tex:311`). -/
inductive EdgeCopy
  | a | b | c | x | y | z
  deriving DecidableEq, Repr

instance : Fintype EdgeCopy :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i with
        | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c
        | ⟨3, _⟩ => .x | ⟨4, _⟩ => .y | ⟨5, _⟩ => .z
      invFun := fun t => match t with
        | .a => 0 | .b => 1 | .c => 2 | .x => 3 | .y => 4 | .z => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun t => by cases t <;> rfl }

/-- A copy `⟨copy, edge⟩` of an edge `edge : E` in the duplicated instance $I'$. -/
@[ext]
structure DupEdge (E : Type*) where
  /-- Which of the six parallel copies $a, b, c, x, y, z$. -/
  copy : EdgeCopy
  /-- The underlying original edge $e \in E$. -/
  edge : E
  deriving DecidableEq

instance {E : Type*} [Fintype E] : Fintype (DupEdge E) :=
  Fintype.ofEquiv (EdgeCopy × E)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun d => (d.copy, d.edge)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Whether a copy belongs to the lower group $\{a, b, c\}$ (`t(f) = 0`, `main.tex:384`). -/
@[expose] def EdgeCopy.isABC : EdgeCopy → Bool
  | .a | .b | .c => true
  | .x | .y | .z => false

/-- Whether a copy belongs to the upper group $\{x, y, z\}$ (`t(f) = 1`, `main.tex:384`). -/
@[expose] def EdgeCopy.isXYZ : EdgeCopy → Bool
  | .a | .b | .c => false
  | .x | .y | .z => true

/-- Whether a copy is in $\{a, b\}$. -/
@[expose] def EdgeCopy.isAB : EdgeCopy → Bool
  | .a | .b => true
  | _ => false

/-- Whether a copy is in $\{y, z\}$. -/
@[expose] def EdgeCopy.isYZ : EdgeCopy → Bool
  | .y | .z => true
  | _ => false

@[simp] theorem EdgeCopy.isABC_a : EdgeCopy.a.isABC = true := rfl
@[simp] theorem EdgeCopy.isABC_b : EdgeCopy.b.isABC = true := rfl
@[simp] theorem EdgeCopy.isABC_c : EdgeCopy.c.isABC = true := rfl
@[simp] theorem EdgeCopy.isABC_x : EdgeCopy.x.isABC = false := rfl
@[simp] theorem EdgeCopy.isABC_y : EdgeCopy.y.isABC = false := rfl
@[simp] theorem EdgeCopy.isABC_z : EdgeCopy.z.isABC = false := rfl

@[simp] theorem EdgeCopy.isXYZ_a : EdgeCopy.a.isXYZ = false := rfl
@[simp] theorem EdgeCopy.isXYZ_b : EdgeCopy.b.isXYZ = false := rfl
@[simp] theorem EdgeCopy.isXYZ_c : EdgeCopy.c.isXYZ = false := rfl
@[simp] theorem EdgeCopy.isXYZ_x : EdgeCopy.x.isXYZ = true := rfl
@[simp] theorem EdgeCopy.isXYZ_y : EdgeCopy.y.isXYZ = true := rfl
@[simp] theorem EdgeCopy.isXYZ_z : EdgeCopy.z.isXYZ = true := rfl

@[simp] theorem EdgeCopy.isAB_a : EdgeCopy.a.isAB = true := rfl
@[simp] theorem EdgeCopy.isAB_b : EdgeCopy.b.isAB = true := rfl
@[simp] theorem EdgeCopy.isAB_c : EdgeCopy.c.isAB = false := rfl
@[simp] theorem EdgeCopy.isAB_x : EdgeCopy.x.isAB = false := rfl
@[simp] theorem EdgeCopy.isAB_y : EdgeCopy.y.isAB = false := rfl
@[simp] theorem EdgeCopy.isAB_z : EdgeCopy.z.isAB = false := rfl

@[simp] theorem EdgeCopy.isYZ_a : EdgeCopy.a.isYZ = false := rfl
@[simp] theorem EdgeCopy.isYZ_b : EdgeCopy.b.isYZ = false := rfl
@[simp] theorem EdgeCopy.isYZ_c : EdgeCopy.c.isYZ = false := rfl
@[simp] theorem EdgeCopy.isYZ_x : EdgeCopy.x.isYZ = false := rfl
@[simp] theorem EdgeCopy.isYZ_y : EdgeCopy.y.isYZ = true := rfl
@[simp] theorem EdgeCopy.isYZ_z : EdgeCopy.z.isYZ = true := rfl

/-- The duplicated bipartite multigraph $G'$ with six parallel copies of each edge. -/
@[expose] def dupGraph {U W E : Type*} (G : BipartiteGraph U W E) :
    BipartiteGraph U W (DupEdge E) where
  uEnd d := G.uEnd d.edge
  wEnd d := G.wEnd d.edge

/-- The $U$-endpoint of a duplicated edge equals the $U$-endpoint of its underlying edge. -/
@[simp] theorem dupGraph_uEnd {U W E : Type*} (G : BipartiteGraph U W E) (d : DupEdge E) :
    (dupGraph G).uEnd d = G.uEnd d.edge := rfl

/-- The $W$-endpoint of a duplicated edge equals the $W$-endpoint of its underlying edge. -/
@[simp] theorem dupGraph_wEnd {U W E : Type*} (G : BipartiteGraph U W E) (d : DupEdge E) :
    (dupGraph G).wEnd d = G.wEnd d.edge := rfl

/-- Lexicographic key type for the strict preferences in $I'$. -/
abbrev DupKey := ℕ ×ₗ (ℝ ×ₗ (ℕ ×ₗ ℕ))

/-- Tier of a copy on side $U$: $a, b$ (3) $\succ$ $c$ (2) $\succ$ $x, y$ (1) $\succ$ $z$ (0). -/
@[expose] def uTier : EdgeCopy → ℕ
  | .a | .b => 3
  | .c => 2
  | .x | .y => 1
  | .z => 0

@[simp] theorem uTier_a : uTier .a = 3 := rfl
@[simp] theorem uTier_b : uTier .b = 3 := rfl
@[simp] theorem uTier_c : uTier .c = 2 := rfl
@[simp] theorem uTier_x : uTier .x = 1 := rfl
@[simp] theorem uTier_y : uTier .y = 1 := rfl
@[simp] theorem uTier_z : uTier .z = 0 := rfl

/-- Tie-breaking copy bonus on side $U$ ($b, y$ get `1`). -/
@[expose] def uBonus : EdgeCopy → ℕ
  | .b | .y => 1
  | .a | .c | .x | .z => 0

@[simp] theorem uBonus_a : uBonus .a = 0 := rfl
@[simp] theorem uBonus_b : uBonus .b = 1 := rfl
@[simp] theorem uBonus_c : uBonus .c = 0 := rfl
@[simp] theorem uBonus_x : uBonus .x = 0 := rfl
@[simp] theorem uBonus_y : uBonus .y = 1 := rfl
@[simp] theorem uBonus_z : uBonus .z = 0 := rfl

/-- Tier of a copy on side $W$: $z, y$ (3) $\succ$ $x$ (2) $\succ$ $c, b$ (1) $\succ$ $a$ (0). -/
@[expose] def wTier : EdgeCopy → ℕ
  | .z | .y => 3
  | .x => 2
  | .c | .b => 1
  | .a => 0

@[simp] theorem wTier_a : wTier .a = 0 := rfl
@[simp] theorem wTier_b : wTier .b = 1 := rfl
@[simp] theorem wTier_c : wTier .c = 1 := rfl
@[simp] theorem wTier_x : wTier .x = 2 := rfl
@[simp] theorem wTier_y : wTier .y = 3 := rfl
@[simp] theorem wTier_z : wTier .z = 3 := rfl

/-- Tie-breaking copy bonus on side $W$ ($y, b$ get `1`). -/
@[expose] def wBonus : EdgeCopy → ℕ
  | .y | .b => 1
  | .z | .x | .c | .a => 0

@[simp] theorem wBonus_a : wBonus .a = 0 := rfl
@[simp] theorem wBonus_b : wBonus .b = 1 := rfl
@[simp] theorem wBonus_c : wBonus .c = 0 := rfl
@[simp] theorem wBonus_x : wBonus .x = 0 := rfl
@[simp] theorem wBonus_y : wBonus .y = 1 := rfl
@[simp] theorem wBonus_z : wBonus .z = 0 := rfl

/-- Score of a copy on side $U$: $p_u(e)$ for $a, c, x, z$ and $p_u(e) - \gamma_e^u$ for $b, y$. -/
@[expose] def uScore {U W E : Type*} (I : GammaInstance U W E) (d : DupEdge E) : ℝ :=
  match d.copy with
  | .b | .y => I.valU d.edge - I.gammaU d.edge
  | .a | .c | .x | .z => I.valU d.edge

@[simp] theorem uScore_a {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    uScore I ⟨.a, e⟩ = I.valU e := rfl
@[simp] theorem uScore_b {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    uScore I ⟨.b, e⟩ = I.valU e - I.gammaU e := rfl
@[simp] theorem uScore_c {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    uScore I ⟨.c, e⟩ = I.valU e := rfl
@[simp] theorem uScore_x {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    uScore I ⟨.x, e⟩ = I.valU e := rfl
@[simp] theorem uScore_y {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    uScore I ⟨.y, e⟩ = I.valU e - I.gammaU e := rfl
@[simp] theorem uScore_z {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    uScore I ⟨.z, e⟩ = I.valU e := rfl

/-- Score of a copy on side $W$: $p_w(e)$ for $z, x, c, a$ and $p_w(e) - \gamma_e^w$ for $y, b$. -/
@[expose] def wScore {U W E : Type*} (I : GammaInstance U W E) (d : DupEdge E) : ℝ :=
  match d.copy with
  | .y | .b => I.valW d.edge - I.gammaW d.edge
  | .z | .x | .c | .a => I.valW d.edge

@[simp] theorem wScore_a {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    wScore I ⟨.a, e⟩ = I.valW e := rfl
@[simp] theorem wScore_b {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    wScore I ⟨.b, e⟩ = I.valW e - I.gammaW e := rfl
@[simp] theorem wScore_c {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    wScore I ⟨.c, e⟩ = I.valW e := rfl
@[simp] theorem wScore_x {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    wScore I ⟨.x, e⟩ = I.valW e := rfl
@[simp] theorem wScore_y {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    wScore I ⟨.y, e⟩ = I.valW e - I.gammaW e := rfl
@[simp] theorem wScore_z {U W E : Type*} (I : GammaInstance U W E) (e : E) :
    wScore I ⟨.z, e⟩ = I.valW e := rfl

/-- Strict preference key for side $U$ in $I'$. -/
@[expose] def dupUKey {U W E : Type*} (I : GammaInstance U W E) (tieU : E → ℕ)
    (d : DupEdge E) : DupKey :=
  toLex (uTier d.copy, toLex (uScore I d, toLex (uBonus d.copy, tieU d.edge)))

/-- Strict preference key for side $W$ in $I'$. -/
@[expose] def dupWKey {U W E : Type*} (I : GammaInstance U W E) (tieW : E → ℕ)
    (d : DupEdge E) : DupKey :=
  toLex (wTier d.copy, toLex (wScore I d, toLex (wBonus d.copy, tieW d.edge)))

/-- The strict-preference duplicated instance $I'$ (`main.tex:311-325`) for any injective
tie-breaking functions `tieU`, `tieW`. -/
@[expose] def dupStrictPref {U W E : Type*} (I : GammaInstance U W E)
    (tieU tieW : E → ℕ) (htieU : Function.Injective tieU) (htieW : Function.Injective tieW) :
    StrictPrefInstance U W (DupEdge E) DupKey DupKey where
  graph := dupGraph I.graph
  uKey := dupUKey I tieU
  wKey := dupWKey I tieW
  uKey_inj d₁ d₂ _ heq := by
    unfold dupUKey at heq
    have h1 : uTier d₁.copy = uTier d₂.copy := congrArg (fun x => (ofLex x).1) heq
    have h2 : uBonus d₁.copy = uBonus d₂.copy :=
      congrArg (fun x => (ofLex (ofLex (ofLex x).2).2).1) heq
    have h3 : tieU d₁.edge = tieU d₂.edge :=
      congrArg (fun x => (ofLex (ofLex (ofLex x).2).2).2) heq
    have hedge : d₁.edge = d₂.edge := htieU h3
    have hcopy : d₁.copy = d₂.copy := by
      cases c₁ : d₁.copy <;> cases c₂ : d₂.copy <;> simp_all [uTier, uBonus]
    exact DupEdge.ext hcopy hedge
  wKey_inj d₁ d₂ _ heq := by
    unfold dupWKey at heq
    have h1 : wTier d₁.copy = wTier d₂.copy := congrArg (fun x => (ofLex x).1) heq
    have h2 : wBonus d₁.copy = wBonus d₂.copy :=
      congrArg (fun x => (ofLex (ofLex (ofLex x).2).2).1) heq
    have h3 : tieW d₁.edge = tieW d₂.edge :=
      congrArg (fun x => (ofLex (ofLex (ofLex x).2).2).2) heq
    have hedge : d₁.edge = d₂.edge := htieW h3
    have hcopy : d₁.copy = d₂.copy := by
      cases c₁ : d₁.copy <;> cases c₂ : d₂.copy <;> simp_all [wTier, wBonus]
    exact DupEdge.ext hcopy hedge

/-! ### Key comparison lemmas for `dupUKey` and `dupWKey` -/

/-- Strict tier comparison implies `dupUKey` comparison. -/
theorem dupUKey_lt_of_tier_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieU : E → ℕ) {d₁ d₂ : DupEdge E} (h : uTier d₁.copy < uTier d₂.copy) :
    dupUKey I tieU d₁ < dupUKey I tieU d₂ :=
  Prod.Lex.left _ _ h

/-- Strict tier comparison implies `dupWKey` comparison. -/
theorem dupWKey_lt_of_tier_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieW : E → ℕ) {d₁ d₂ : DupEdge E} (h : wTier d₁.copy < wTier d₂.copy) :
    dupWKey I tieW d₁ < dupWKey I tieW d₂ :=
  Prod.Lex.left _ _ h

/-- Equal tier and strict score comparison implies `dupUKey` comparison. -/
theorem dupUKey_lt_of_tier_eq_score_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieU : E → ℕ) {d₁ d₂ : DupEdge E} (ht : uTier d₁.copy = uTier d₂.copy)
    (hs : uScore I d₁ < uScore I d₂) :
    dupUKey I tieU d₁ < dupUKey I tieU d₂ := by
  unfold dupUKey
  rw [ht]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ hs)

/-- Equal tier and strict score comparison implies `dupWKey` comparison. -/
theorem dupWKey_lt_of_tier_eq_score_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieW : E → ℕ) {d₁ d₂ : DupEdge E} (ht : wTier d₁.copy = wTier d₂.copy)
    (hs : wScore I d₁ < wScore I d₂) :
    dupWKey I tieW d₁ < dupWKey I tieW d₂ := by
  unfold dupWKey
  rw [ht]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ hs)

/-- Equal tier and score and strict bonus comparison implies `dupUKey` comparison. -/
theorem dupUKey_lt_of_tier_eq_score_eq_bonus_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieU : E → ℕ) {d₁ d₂ : DupEdge E} (ht : uTier d₁.copy = uTier d₂.copy)
    (hs : uScore I d₁ = uScore I d₂) (hb : uBonus d₁.copy < uBonus d₂.copy) :
    dupUKey I tieU d₁ < dupUKey I tieU d₂ := by
  unfold dupUKey
  rw [ht, hs]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hb))

/-- Equal tier and score and strict bonus comparison implies `dupWKey` comparison. -/
theorem dupWKey_lt_of_tier_eq_score_eq_bonus_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieW : E → ℕ) {d₁ d₂ : DupEdge E} (ht : wTier d₁.copy = wTier d₂.copy)
    (hs : wScore I d₁ = wScore I d₂) (hb : wBonus d₁.copy < wBonus d₂.copy) :
    dupWKey I tieW d₁ < dupWKey I tieW d₂ := by
  unfold dupWKey
  rw [ht, hs]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hb))

/-- `dupUKey` comparison implies weak tier inequality. -/
theorem uTier_le_of_dupUKey_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieU : E → ℕ) {d₁ d₂ : DupEdge E} (h : dupUKey I tieU d₁ < dupUKey I tieU d₂) :
    uTier d₁.copy ≤ uTier d₂.copy := by
  rcases Prod.lex_def.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- `dupWKey` comparison implies weak tier inequality. -/
theorem wTier_le_of_dupWKey_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieW : E → ℕ) {d₁ d₂ : DupEdge E} (h : dupWKey I tieW d₁ < dupWKey I tieW d₂) :
    wTier d₁.copy ≤ wTier d₂.copy := by
  rcases Prod.lex_def.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- `dupUKey` comparison within the same tier implies weak score inequality. -/
theorem uScore_le_of_dupUKey_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieU : E → ℕ) {d₁ d₂ : DupEdge E} (ht : uTier d₁.copy = uTier d₂.copy)
    (h : dupUKey I tieU d₁ < dupUKey I tieU d₂) :
    uScore I d₁ ≤ uScore I d₂ := by
  rcases Prod.lex_def.mp h with hlt | ⟨_, h2⟩
  · exact absurd ht (ne_of_lt hlt)
  · rcases Prod.lex_def.mp h2 with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- `dupWKey` comparison within the same tier implies weak score inequality. -/
theorem wScore_le_of_dupWKey_lt {U W E : Type*} (I : GammaInstance U W E)
    (tieW : E → ℕ) {d₁ d₂ : DupEdge E} (ht : wTier d₁.copy = wTier d₂.copy)
    (h : dupWKey I tieW d₁ < dupWKey I tieW d₂) :
    wScore I d₁ ≤ wScore I d₂ := by
  rcases Prod.lex_def.mp h with hlt | ⟨_, h2⟩
  · exact absurd ht (ne_of_lt hlt)
  · rcases Prod.lex_def.mp h2 with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- Lexicographic non-strictness criterion for `dupUKey`: if `d₁` dominates `d₂` lexicographically,
then `¬ dupUKey I tieU d₁ < dupUKey I tieU d₂`. -/
theorem dupUKey_le_of_lex {U W E : Type*} {I : GammaInstance U W E} {tieU : E → ℕ}
    {d₁ d₂ : DupEdge E}
    (h : uTier d₂.copy < uTier d₁.copy ∨
      (uTier d₂.copy = uTier d₁.copy ∧ (uScore I d₂ < uScore I d₁ ∨
        (uScore I d₂ = uScore I d₁ ∧ (uBonus d₂.copy < uBonus d₁.copy ∨
          (uBonus d₂.copy = uBonus d₁.copy ∧ tieU d₂.edge ≤ tieU d₁.edge)))))) :
    ¬ dupUKey I tieU d₁ < dupUKey I tieU d₂ := by
  intro hlt
  unfold dupUKey at hlt
  have h1 := Prod.Lex.lt_iff.1 hlt
  simp only [ofLex_toLex] at h1
  rcases h with htier | ⟨htier, hsc | ⟨hsc, hbon | ⟨hbon, htie⟩⟩⟩
  · rcases h1 with h1 | ⟨h1, _⟩ <;> omega
  · rcases h1 with h1 | ⟨_, h2⟩
    · omega
    · have h2' := Prod.Lex.lt_iff.1 h2; simp only [ofLex_toLex] at h2'
      rcases h2' with h2' | ⟨h2', _⟩ <;> linarith
  · rcases h1 with h1 | ⟨_, h2⟩
    · omega
    · have h2' := Prod.Lex.lt_iff.1 h2; simp only [ofLex_toLex] at h2'
      rcases h2' with h2' | ⟨_, h3⟩
      · linarith
      · have h3' := Prod.Lex.lt_iff.1 h3; simp only [ofLex_toLex] at h3'
        rcases h3' with h3' | ⟨h3', _⟩ <;> omega
  · rcases h1 with h1 | ⟨_, h2⟩
    · omega
    · have h2' := Prod.Lex.lt_iff.1 h2; simp only [ofLex_toLex] at h2'
      rcases h2' with h2' | ⟨_, h3⟩
      · linarith
      · have h3' := Prod.Lex.lt_iff.1 h3; simp only [ofLex_toLex] at h3'
        rcases h3' with h3' | ⟨_, h4⟩ <;> omega

/-- Lexicographic non-strictness criterion for `dupWKey`: if `d₁` dominates `d₂` lexicographically,
then `¬ dupWKey I tieW d₁ < dupWKey I tieW d₂`. -/
theorem dupWKey_le_of_lex {U W E : Type*} {I : GammaInstance U W E} {tieW : E → ℕ}
    {d₁ d₂ : DupEdge E}
    (h : wTier d₂.copy < wTier d₁.copy ∨
      (wTier d₂.copy = wTier d₁.copy ∧ (wScore I d₂ < wScore I d₁ ∨
        (wScore I d₂ = wScore I d₁ ∧ (wBonus d₂.copy < wBonus d₁.copy ∨
          (wBonus d₂.copy = wBonus d₁.copy ∧ tieW d₂.edge ≤ tieW d₁.edge)))))) :
    ¬ dupWKey I tieW d₁ < dupWKey I tieW d₂ := by
  intro hlt
  unfold dupWKey at hlt
  have h1 := Prod.Lex.lt_iff.1 hlt
  simp only [ofLex_toLex] at h1
  rcases h with htier | ⟨htier, hsc | ⟨hsc, hbon | ⟨hbon, htie⟩⟩⟩
  · rcases h1 with h1 | ⟨h1, _⟩ <;> omega
  · rcases h1 with h1 | ⟨_, h2⟩
    · omega
    · have h2' := Prod.Lex.lt_iff.1 h2; simp only [ofLex_toLex] at h2'
      rcases h2' with h2' | ⟨h2', _⟩ <;> linarith
  · rcases h1 with h1 | ⟨_, h2⟩
    · omega
    · have h2' := Prod.Lex.lt_iff.1 h2; simp only [ofLex_toLex] at h2'
      rcases h2' with h2' | ⟨_, h3⟩
      · linarith
      · have h3' := Prod.Lex.lt_iff.1 h3; simp only [ofLex_toLex] at h3'
        rcases h3' with h3' | ⟨h3', _⟩ <;> omega
  · rcases h1 with h1 | ⟨_, h2⟩
    · omega
    · have h2' := Prod.Lex.lt_iff.1 h2; simp only [ofLex_toLex] at h2'
      rcases h2' with h2' | ⟨_, h3⟩
      · linarith
      · have h3' := Prod.Lex.lt_iff.1 h3; simp only [ofLex_toLex] at h3'
        rcases h3' with h3' | ⟨_, h4⟩ <;> omega

/-- Characterization of $b(f) \succ_u a(e)$ (`main.tex:319`):
`dupUKey I tieU ⟨.a, e⟩ < dupUKey I tieU ⟨.b, f⟩ ↔ I.valU e + I.gammaU f ≤ I.valU f`. -/
theorem dupUKey_a_lt_b_iff {U W E : Type*} (I : GammaInstance U W E) (tieU : E → ℕ) (e f : E) :
    dupUKey I tieU ⟨.a, e⟩ < dupUKey I tieU ⟨.b, f⟩ ↔ I.valU e + I.gammaU f ≤ I.valU f := by
  constructor
  · intro h
    have hs : uScore I ⟨.a, e⟩ ≤ uScore I ⟨.b, f⟩ := uScore_le_of_dupUKey_lt I tieU rfl h
    simp only [uScore] at hs
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact dupUKey_lt_of_tier_eq_score_lt I tieU rfl (by simp only [uScore]; linarith)
    · exact dupUKey_lt_of_tier_eq_score_eq_bonus_lt I tieU rfl
        (by simp only [uScore]; linarith) (by simp [uBonus])

/-- Characterization of $y(f) \succ_u x(e)$ (`main.tex:319`). -/
theorem dupUKey_x_lt_y_iff {U W E : Type*} (I : GammaInstance U W E) (tieU : E → ℕ) (e f : E) :
    dupUKey I tieU ⟨.x, e⟩ < dupUKey I tieU ⟨.y, f⟩ ↔ I.valU e + I.gammaU f ≤ I.valU f := by
  constructor
  · intro h
    have hs : uScore I ⟨.x, e⟩ ≤ uScore I ⟨.y, f⟩ := uScore_le_of_dupUKey_lt I tieU rfl h
    simp only [uScore] at hs
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact dupUKey_lt_of_tier_eq_score_lt I tieU rfl (by simp only [uScore]; linarith)
    · exact dupUKey_lt_of_tier_eq_score_eq_bonus_lt I tieU rfl
        (by simp only [uScore]; linarith) (by simp [uBonus])

/-- Characterization of $y(f) \succ_w z(e)$ (`main.tex:319`). -/
theorem dupWKey_z_lt_y_iff {U W E : Type*} (I : GammaInstance U W E) (tieW : E → ℕ) (e f : E) :
    dupWKey I tieW ⟨.z, e⟩ < dupWKey I tieW ⟨.y, f⟩ ↔ I.valW e + I.gammaW f ≤ I.valW f := by
  constructor
  · intro h
    have hs : wScore I ⟨.z, e⟩ ≤ wScore I ⟨.y, f⟩ := wScore_le_of_dupWKey_lt I tieW rfl h
    simp only [wScore] at hs
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact dupWKey_lt_of_tier_eq_score_lt I tieW rfl (by simp only [wScore]; linarith)
    · exact dupWKey_lt_of_tier_eq_score_eq_bonus_lt I tieW rfl
        (by simp only [wScore]; linarith) (by simp [wBonus])

/-- Characterization of $b(f) \succ_w c(e)$ (`main.tex:319`). -/
theorem dupWKey_c_lt_b_iff {U W E : Type*} (I : GammaInstance U W E) (tieW : E → ℕ) (e f : E) :
    dupWKey I tieW ⟨.c, e⟩ < dupWKey I tieW ⟨.b, f⟩ ↔ I.valW e + I.gammaW f ≤ I.valW f := by
  constructor
  · intro h
    have hs : wScore I ⟨.c, e⟩ ≤ wScore I ⟨.b, f⟩ := wScore_le_of_dupWKey_lt I tieW rfl h
    simp only [wScore] at hs
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact dupWKey_lt_of_tier_eq_score_lt I tieW rfl (by simp only [wScore]; linarith)
    · exact dupWKey_lt_of_tier_eq_score_eq_bonus_lt I tieW rfl
        (by simp only [wScore]; linarith) (by simp [wBonus])

/-! ### Projection of matchings from $I'$ to $I$ -/

/-- Project a matching $M'$ in $I'$ to a matching $M$ in $I$ by taking $e \in M$ whenever some
copy of $e$ lies in $M'$ (`main.tex:306`). -/
noncomputable def projectMatching {E : Type*} (M' : Finset (DupEdge E)) : Finset E := by
  classical
  exact M'.image DupEdge.edge

/-- Membership characterization for `projectMatching`. -/
theorem mem_projectMatching_iff {E : Type*} {M' : Finset (DupEdge E)} {e : E} :
    e ∈ projectMatching M' ↔ ∃ cp : EdgeCopy, (⟨cp, e⟩ : DupEdge E) ∈ M' := by
  classical
  unfold projectMatching
  constructor
  · intro he
    obtain ⟨⟨cp, e'⟩, hdM', heq⟩ := mem_image.mp he
    dsimp only at heq; subst heq; exact ⟨cp, hdM'⟩
  · rintro ⟨cp, hcp⟩
    exact mem_image.mpr ⟨⟨cp, e⟩, hcp, rfl⟩

/-- `DupEdge.edge` is injective on any matching `M'` in `dupGraph G`. -/
theorem dupEdge_injOn_matching {U W E : Type*} {G : BipartiteGraph U W E}
    {M' : Finset (DupEdge E)} (hM' : (dupGraph G).IsMatching M') :
    Set.InjOn DupEdge.edge (M' : Set (DupEdge E)) := by
  intro d₁ h₁ d₂ h₂ heq
  apply hM'.uEnd_inj d₁ h₁ d₂ h₂
  change G.uEnd d₁.edge = G.uEnd d₂.edge
  rw [heq]

/-- Projecting a matching $M'$ in `dupGraph G` yields a matching $M$ in $G$. -/
theorem isMatching_projectMatching {U W E : Type*} {G : BipartiteGraph U W E}
    {M' : Finset (DupEdge E)} (hM' : (dupGraph G).IsMatching M') :
    G.IsMatching (projectMatching M') := by
  classical
  constructor
  · intro e₁ h₁ e₂ h₂ hu
    obtain ⟨cp₁, hd₁⟩ := mem_projectMatching_iff.1 h₁
    obtain ⟨cp₂, hd₂⟩ := mem_projectMatching_iff.1 h₂
    have hd : (⟨cp₁, e₁⟩ : DupEdge E) = ⟨cp₂, e₂⟩ := hM'.uEnd_inj _ hd₁ _ hd₂ hu
    exact congrArg DupEdge.edge hd
  · intro e₁ h₁ e₂ h₂ hw
    obtain ⟨cp₁, hd₁⟩ := mem_projectMatching_iff.1 h₁
    obtain ⟨cp₂, hd₂⟩ := mem_projectMatching_iff.1 h₂
    have hd : (⟨cp₁, e₁⟩ : DupEdge E) = ⟨cp₂, e₂⟩ := hM'.wEnd_inj _ hd₁ _ hd₂ hw
    exact congrArg DupEdge.edge hd

/-- Projecting preserves cardinality: $|M| = |M'|$. -/
theorem card_projectMatching {U W E : Type*} {G : BipartiteGraph U W E}
    {M' : Finset (DupEdge E)} (hM' : (dupGraph G).IsMatching M') :
    (projectMatching M').card = M'.card := by
  classical
  unfold projectMatching
  exact Finset.card_image_of_injOn (dupEdge_injOn_matching hM')

/-- Partner relation on side $U$ under projection. -/
theorem partnerU_projectMatching {U W E : Type*} {G : BipartiteGraph U W E}
    {M' : Finset (DupEdge E)} (hM' : (dupGraph G).IsMatching M') (u : U) :
    G.partnerU (projectMatching M') u = ((dupGraph G).partnerU M' u).map DupEdge.edge := by
  have hM := isMatching_projectMatching hM'
  cases h : (dupGraph G).partnerU M' u with
  | none =>
    simp only [Option.map_none]
    rw [G.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
    rintro ⟨e, heM, heu⟩
    obtain ⟨cp, hdM'⟩ := mem_projectMatching_iff.1 heM
    exact ((dupGraph G).partnerU_eq_none_iff.1 h)
      (BipartiteGraph.matchedU_iff.2 ⟨⟨cp, e⟩, hdM', heu⟩)
  | some d =>
    simp only [Option.map_some]
    have ⟨hdM', hdu⟩ := ((dupGraph G).partnerU_eq_some_iff hM').1 h
    exact (G.partnerU_eq_some_iff hM).2 ⟨mem_projectMatching_iff.2 ⟨d.copy, hdM'⟩, hdu⟩

/-- Partner relation on side $W$ under projection. -/
theorem partnerW_projectMatching {U W E : Type*} {G : BipartiteGraph U W E}
    {M' : Finset (DupEdge E)} (hM' : (dupGraph G).IsMatching M') (w : W) :
    G.partnerW (projectMatching M') w = ((dupGraph G).partnerW M' w).map DupEdge.edge := by
  have hM := isMatching_projectMatching hM'
  cases h : (dupGraph G).partnerW M' w with
  | none =>
    simp only [Option.map_none]
    rw [G.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
    rintro ⟨e, heM, hew⟩
    obtain ⟨cp, hdM'⟩ := mem_projectMatching_iff.1 heM
    exact ((dupGraph G).partnerW_eq_none_iff.1 h)
      (BipartiteGraph.matchedW_iff.2 ⟨⟨cp, e⟩, hdM', hew⟩)
  | some d =>
    simp only [Option.map_some]
    have ⟨hdM', hdw⟩ := ((dupGraph G).partnerW_eq_some_iff hM').1 h
    exact (G.partnerW_eq_some_iff hM).2 ⟨mem_projectMatching_iff.2 ⟨d.copy, hdM'⟩, hdw⟩

/-- Non-blocking helper for a copy `⟨cp, e⟩` against a stable matching `M'`. -/
theorem not_strictBlocking_copy {U W E : Type*} {I : GammaInstance U W E}
    {tieU tieW : E → ℕ} {htieU : Function.Injective tieU} {htieW : Function.Injective tieW}
    {M' : Finset (DupEdge E)}
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    (cp : EdgeCopy) (e : E)
    (hNotMem : (⟨cp, e⟩ : DupEdge E) ∉ M')
    (hu : (dupStrictPref I tieU tieW htieU htieW).uPrefersOpt ⟨cp, e⟩
      ((dupGraph I.graph).partnerU M' (I.graph.uEnd e)))
    (hw : (dupStrictPref I tieU tieW htieU htieW).wPrefersOpt ⟨cp, e⟩
      ((dupGraph I.graph).partnerW M' (I.graph.wEnd e))) : False :=
  hStab.no_blocking ⟨cp, e⟩ ⟨hNotMem, hu, hw⟩

/-- If `e ∉ projectMatching M'`, then no copy `⟨cp, e⟩` belongs to `M'`. -/
theorem copy_notMem_of_notMem_project {E : Type*} {M' : Finset (DupEdge E)}
    {e : E} (he : e ∉ projectMatching M') (cp : EdgeCopy) :
    (⟨cp, e⟩ : DupEdge E) ∉ M' :=
  fun hmem => he (mem_projectMatching_iff.2 ⟨cp, hmem⟩)

/-! ### Claim 3 (`claim:key`, `main.tex:343-356`) -/

section ClaimKey

variable {U W E : Type*}
variable {I : GammaInstance U W E}
variable {tieU tieW : E → ℕ} {htieU : Function.Injective tieU} {htieW : Function.Injective tieW}
variable {M' : Finset (DupEdge E)}

/-- **Claim 3, point 1** (`main.tex:348`): For any edge $e = (u, w)$, at least one of $u, w$
is matched in $M'$. -/
theorem claim_key_1
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M') (e : E) :
    (dupGraph I.graph).partnerU M' (I.graph.uEnd e) ≠ none ∨
    (dupGraph I.graph).partnerW M' (I.graph.wEnd e) ≠ none := by
  by_contra h
  push Not at h
  obtain ⟨hu, hw⟩ := h
  have hnot : (⟨.a, e⟩ : DupEdge E) ∉ M' := by
    intro hmem
    have h1 := (dupGraph I.graph).partnerU_of_mem hStab.isMatching hmem
    change (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some ⟨.a, e⟩ at h1
    rw [hu] at h1; cases h1
  exact not_strictBlocking_copy hStab .a e hnot (by rw [hu]; trivial) (by rw [hw]; trivial)

/-- **Claim 3, point 2 (side $u$ unmatched)** (`main.tex:349`): If $u$ is unmatched in $M'$ and
$e = (u, w) \in N$, then $M'(w)$ is of type $y$ or $z$, $\mathrm{vote}^\gamma_w(M, N) = +1$, and
$\mathrm{vote}^\gamma_u(M, N) + \mathrm{vote}^\gamma_w(M, N) \ge 0$. -/
theorem claim_key_2_u_unmatched
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) {e : E} (heN : e ∈ N)
    (hu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = none) :
    (∃ d, (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some d ∧ d.copy.isYZ = true) ∧
    I.voteGammaW (projectMatching M') N (I.graph.wEnd e) = 1 ∧
    0 ≤ I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e) := by
  have hM := isMatching_projectMatching hStab.isMatching
  have heNotM : e ∉ projectMatching M' := by
    intro heM
    have h1 := I.graph.partnerU_of_mem hM heM
    rw [partnerU_projectMatching hStab.isMatching, hu] at h1
    cases h1
  have hwNeNone : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) ≠ none :=
    (claim_key_1 hStab e).resolve_left (not_not.2 hu)
  cases hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) with
  | none => exact absurd hdw hwNeNone
  | some d =>
    have hnotZ : (⟨.z, e⟩ : DupEdge E) ∉ M' := copy_notMem_of_notMem_project heNotM .z
    have hleZ : dupWKey I tieW ⟨.z, e⟩ ≤ dupWKey I tieW d := by
      by_contra hlt
      push Not at hlt
      exact not_strictBlocking_copy hStab .z e hnotZ (by rw [hu]; trivial) (by rw [hdw]; exact hlt)
    have hneZ : dupWKey I tieW ⟨.z, e⟩ ≠ dupWKey I tieW d := by
      intro heq
      have hdeq := (dupStrictPref I tieU tieW htieU htieW).wKey_inj ⟨.z, e⟩ d
        (((dupGraph I.graph).partnerW_eq_some_iff hStab.isMatching).1 hdw).2.symm heq
      exact hnotZ (hdeq ▸ ((dupGraph I.graph).partnerW_eq_some_iff hStab.isMatching).1 hdw).1
    have hltZ : dupWKey I tieW ⟨.z, e⟩ < dupWKey I tieW d := lt_of_le_of_ne hleZ hneZ
    have htier : 3 ≤ wTier d.copy := wTier_le_of_dupWKey_lt I tieW hltZ
    have hisYZ : d.copy.isYZ = true := by
      cases hc : d.copy <;> simp [wTier, hc] at htier <;> simp [EdgeCopy.isYZ]
    have hscore : I.valW e ≤ wScore I d := by
      have htEq : wTier .z = wTier d.copy := by
        cases hc : d.copy <;> simp [EdgeCopy.isYZ, hc] at hisYZ <;> simp [wTier]
      exact wScore_le_of_dupWKey_lt I tieW htEq hltZ
    have hvalW_lt : I.valW e < I.valW d.edge + I.gammaW e := by
      have hpos := I.gammaW_pos e
      have hposd := I.gammaW_pos d.edge
      cases hc : d.copy <;> simp [EdgeCopy.isYZ, hc] at hisYZ <;>
        simp [wScore, hc] at hscore <;> linarith
    have hpWM : I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some d.edge := by
      rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
    have hvoteW : I.voteGammaW (projectMatching M') N (I.graph.wEnd e) = 1 := by
      apply I.voteGammaW_eq_one (I.graph.partnerW_ne_some_of_notMem hM heNotM)
        (I.graph.partnerW_of_mem hN heN)
      rw [hpWM, PrefInstance.valOptW_some]
      exact hvalW_lt
    have hloU := I.neg_one_le_voteGammaU (projectMatching M') N (I.graph.uEnd e)
    exact ⟨⟨d, rfl, hisYZ⟩, hvoteW, by omega⟩

/-- **Claim 3, point 2 (side $w$ unmatched)** (`main.tex:349`): symmetric case when $w$ is
unmatched in $M'$. -/
theorem claim_key_2_w_unmatched
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) {e : E} (heN : e ∈ N)
    (hw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = none) :
    (∃ d, (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some d ∧ d.copy.isAB = true) ∧
    I.voteGammaU (projectMatching M') N (I.graph.uEnd e) = 1 ∧
    0 ≤ I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e) := by
  have hM := isMatching_projectMatching hStab.isMatching
  have heNotM : e ∉ projectMatching M' := by
    intro heM
    have h1 := I.graph.partnerW_of_mem hM heM
    rw [partnerW_projectMatching hStab.isMatching, hw] at h1
    cases h1
  have huNeNone : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) ≠ none :=
    (claim_key_1 hStab e).resolve_right (not_not.2 hw)
  cases hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) with
  | none => exact absurd hdu huNeNone
  | some d =>
    have hnotA : (⟨.a, e⟩ : DupEdge E) ∉ M' := copy_notMem_of_notMem_project heNotM .a
    have hleA : dupUKey I tieU ⟨.a, e⟩ ≤ dupUKey I tieU d := by
      by_contra hlt
      push Not at hlt
      exact not_strictBlocking_copy hStab .a e hnotA (by rw [hdu]; exact hlt) (by rw [hw]; trivial)
    have hneA : dupUKey I tieU ⟨.a, e⟩ ≠ dupUKey I tieU d := by
      intro heq
      have hdeq := (dupStrictPref I tieU tieW htieU htieW).uKey_inj ⟨.a, e⟩ d
        (((dupGraph I.graph).partnerU_eq_some_iff hStab.isMatching).1 hdu).2.symm heq
      exact hnotA (hdeq ▸ ((dupGraph I.graph).partnerU_eq_some_iff hStab.isMatching).1 hdu).1
    have hltA : dupUKey I tieU ⟨.a, e⟩ < dupUKey I tieU d := lt_of_le_of_ne hleA hneA
    have htier : 3 ≤ uTier d.copy := uTier_le_of_dupUKey_lt I tieU hltA
    have hisAB : d.copy.isAB = true := by
      cases hc : d.copy <;> simp [uTier, hc] at htier <;> simp [EdgeCopy.isAB]
    have hscore : I.valU e ≤ uScore I d := by
      have htEq : uTier .a = uTier d.copy := by
        cases hc : d.copy <;> simp [EdgeCopy.isAB, hc] at hisAB <;> simp [uTier]
      exact uScore_le_of_dupUKey_lt I tieU htEq hltA
    have hvalU_lt : I.valU e < I.valU d.edge + I.gammaU e := by
      have hpos := I.gammaU_pos e
      have hposd := I.gammaU_pos d.edge
      cases hc : d.copy <;> simp [EdgeCopy.isAB, hc] at hisAB <;>
        simp [uScore, hc] at hscore <;> linarith
    have hpUM : I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some d.edge := by
      rw [partnerU_projectMatching hStab.isMatching, hdu]; rfl
    have hvoteU : I.voteGammaU (projectMatching M') N (I.graph.uEnd e) = 1 := by
      apply I.voteGammaU_eq_one (I.graph.partnerU_ne_some_of_notMem hM heNotM)
        (I.graph.partnerU_of_mem hN heN)
      rw [hpUM, PrefInstance.valOptU_some]
      exact hvalU_lt
    have hloW := I.neg_one_le_voteGammaW (projectMatching M') N (I.graph.wEnd e)
    exact ⟨⟨d, rfl, hisAB⟩, hvoteU, by omega⟩

private theorem dupUKey_lt_b_of_isABC {du : DupEdge E} {e : E}
    (hABC : du.copy.isABC = true)
    (himp : I.valU du.edge + I.gammaU e ≤ I.valU e) :
    dupUKey I tieU du < dupUKey I tieU ⟨.b, e⟩ := by
  rcases du with ⟨cp, f⟩
  cases cp <;> simp [EdgeCopy.isABC] at hABC
  · exact (dupUKey_a_lt_b_iff I tieU f e).2 himp
  · exact dupUKey_lt_of_tier_eq_score_lt I tieU rfl
      (by simp only [uScore]; linarith [I.gammaU_pos f])
  · exact dupUKey_lt_of_tier_lt I tieU (by simp [uTier])

private theorem dupWKey_lt_b_of_isABC {dw : DupEdge E} {e : E}
    (hABC : dw.copy.isABC = true)
    (himp : I.valW dw.edge + I.gammaW e ≤ I.valW e) :
    dupWKey I tieW dw < dupWKey I tieW ⟨.b, e⟩ := by
  rcases dw with ⟨cp, g⟩
  cases cp <;> simp [EdgeCopy.isABC] at hABC
  · exact dupWKey_lt_of_tier_lt I tieW (by simp [wTier])
  · exact dupWKey_lt_of_tier_eq_score_lt I tieW rfl
      (by simp only [wScore]; linarith [I.gammaW_pos g])
  · exact (dupWKey_c_lt_b_iff I tieW g e).2 himp

private theorem dupUKey_lt_y_of_isXYZ {du : DupEdge E} {e : E}
    (hXYZ : du.copy.isXYZ = true)
    (himp : I.valU du.edge + I.gammaU e ≤ I.valU e) :
    dupUKey I tieU du < dupUKey I tieU ⟨.y, e⟩ := by
  rcases du with ⟨cp, f⟩
  cases cp <;> simp [EdgeCopy.isXYZ] at hXYZ
  · exact (dupUKey_x_lt_y_iff I tieU f e).2 himp
  · exact dupUKey_lt_of_tier_eq_score_lt I tieU rfl
      (by simp only [uScore]; linarith [I.gammaU_pos f])
  · exact dupUKey_lt_of_tier_lt I tieU (by simp [uTier])

private theorem dupWKey_lt_y_of_isXYZ {dw : DupEdge E} {e : E}
    (hXYZ : dw.copy.isXYZ = true)
    (himp : I.valW dw.edge + I.gammaW e ≤ I.valW e) :
    dupWKey I tieW dw < dupWKey I tieW ⟨.y, e⟩ := by
  rcases dw with ⟨cp, g⟩
  cases cp <;> simp [EdgeCopy.isXYZ] at hXYZ
  · exact dupWKey_lt_of_tier_lt I tieW (by simp [wTier])
  · exact dupWKey_lt_of_tier_eq_score_lt I tieW rfl
      (by simp only [wScore]; linarith [I.gammaW_pos g])
  · exact (dupWKey_z_lt_y_iff I tieW g e).2 himp

/-- **Claim 3, point 3** (`main.tex:350`): If $M'(u), M'(w)$ are both of type $a/b/c$, then
$\mathrm{vote}^\gamma_u(M, N) + \mathrm{vote}^\gamma_w(M, N) \ge 0$. -/
theorem claim_key_3
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) {e : E} (heN : e ∈ N)
    {du dw : DupEdge E}
    (hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some du)
    (hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some dw)
    (huABC : du.copy.isABC = true) (hwABC : dw.copy.isABC = true) :
    0 ≤ I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e) := by
  have hM := isMatching_projectMatching hStab.isMatching
  by_cases heM : e ∈ projectMatching M'
  · rw [I.voteGammaU_of_mem_inter hM hN heM heN, I.voteGammaW_of_mem_inter hM hN heM heN]; omega
  · have hpU : I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some du.edge := by
      rw [partnerU_projectMatching hStab.isMatching, hdu]; rfl
    have hpW : I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some dw.edge := by
      rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
    have hneU := I.graph.partnerU_ne_some_of_notMem hM heM
    have hneW := I.graph.partnerW_ne_some_of_notMem hM heM
    have hnu := I.graph.partnerU_of_mem hN heN
    have hnw := I.graph.partnerW_of_mem hN heN
    by_cases himpU : I.valU du.edge + I.gammaU e ≤ I.valU e
    · have himpW : ¬ (I.valW dw.edge + I.gammaW e ≤ I.valW e) := by
        intro hw
        exact not_strictBlocking_copy hStab .b e (copy_notMem_of_notMem_project heM .b)
          (by rw [hdu]; exact dupUKey_lt_b_of_isABC huABC himpU)
          (by rw [hdw]; exact dupWKey_lt_b_of_isABC hwABC hw)
      rw [I.voteGammaU_eq_neg_one hneU hnu (by rw [hpU, PrefInstance.valOptU_some]; exact himpU),
          I.voteGammaW_eq_one hneW hnw
            (by rw [hpW, PrefInstance.valOptW_some]; exact lt_of_not_ge himpW)]
      omega
    · rw [I.voteGammaU_eq_one hneU hnu
            (by rw [hpU, PrefInstance.valOptU_some]; exact lt_of_not_ge himpU)]
      linarith [I.neg_one_le_voteGammaW (projectMatching M') N (I.graph.wEnd e)]

/-- **Claim 3, point 4** (`main.tex:351`): Always
$\mathrm{vote}^\gamma_u(M, N) + \mathrm{vote}^\gamma_w(M, N) \ge -2$. -/
theorem claim_key_4 (M N : Finset E) (e : E) :
    -2 ≤ I.voteGammaU M N (I.graph.uEnd e) + I.voteGammaW M N (I.graph.wEnd e) := by
  linarith [I.neg_one_le_voteGammaU M N (I.graph.uEnd e),
    I.neg_one_le_voteGammaW M N (I.graph.wEnd e)]

/-- **Claim 3, point 5** (`main.tex:352`): If $M'(u)$ is of type $x/y/z$ and $M'(w)$ is of type
$a/b/c$, then $\mathrm{vote}^\gamma_u(M, N) + \mathrm{vote}^\gamma_w(M, N) = +2$. -/
theorem claim_key_5
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) {e : E} (heN : e ∈ N)
    {du dw : DupEdge E}
    (hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some du)
    (hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some dw)
    (huXYZ : du.copy.isXYZ = true) (hwABC : dw.copy.isABC = true) :
    I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
      I.voteGammaW (projectMatching M') N (I.graph.wEnd e) = 2 := by
  have hM := isMatching_projectMatching hStab.isMatching
  have heNotM : e ∉ projectMatching M' := by
    intro heM
    obtain ⟨cp, hcpM'⟩ := mem_projectMatching_iff.1 heM
    have h1 := (dupGraph I.graph).partnerU_of_mem hStab.isMatching hcpM'
    have h2 := (dupGraph I.graph).partnerW_of_mem hStab.isMatching hcpM'
    have hEq1 : du = ⟨cp, e⟩ := Option.some.inj (hdu.symm.trans h1)
    have hEq2 : dw = ⟨cp, e⟩ := Option.some.inj (hdw.symm.trans h2)
    rw [hEq1] at huXYZ; rw [hEq2] at hwABC
    cases cp <;> simp [EdgeCopy.isXYZ, EdgeCopy.isABC] at huXYZ hwABC
  have hpU : I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some du.edge := by
    rw [partnerU_projectMatching hStab.isMatching, hdu]; rfl
  have hpW : I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some dw.edge := by
    rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
  have hneU := I.graph.partnerU_ne_some_of_notMem hM heNotM
  have hneW := I.graph.partnerW_ne_some_of_notMem hM heNotM
  have hnu := I.graph.partnerU_of_mem hN heN
  have hnw := I.graph.partnerW_of_mem hN heN
  have hnotU : ¬ (I.valU du.edge + I.gammaU e ≤ I.valU e) := by
    intro hu
    have hwLT : dupWKey I tieW dw < dupWKey I tieW ⟨.y, e⟩ := by
      apply dupWKey_lt_of_tier_lt
      cases hc : dw.copy <;> simp [EdgeCopy.isABC, hc] at hwABC <;> simp [wTier]
    exact not_strictBlocking_copy hStab .y e (copy_notMem_of_notMem_project heNotM .y)
      (by rw [hdu]; exact dupUKey_lt_y_of_isXYZ huXYZ hu) (by rw [hdw]; exact hwLT)
  have hnotW : ¬ (I.valW dw.edge + I.gammaW e ≤ I.valW e) := by
    intro hw
    have huLT : dupUKey I tieU du < dupUKey I tieU ⟨.b, e⟩ := by
      apply dupUKey_lt_of_tier_lt
      cases hc : du.copy <;> simp [EdgeCopy.isXYZ, hc] at huXYZ <;> simp [uTier]
    exact not_strictBlocking_copy hStab .b e (copy_notMem_of_notMem_project heNotM .b)
      (by rw [hdu]; exact huLT) (by rw [hdw]; exact dupWKey_lt_b_of_isABC hwABC hw)
  rw [I.voteGammaU_eq_one hneU hnu
        (by rw [hpU, PrefInstance.valOptU_some]; exact lt_of_not_ge hnotU),
      I.voteGammaW_eq_one hneW hnw
        (by rw [hpW, PrefInstance.valOptW_some]; exact lt_of_not_ge hnotW)]
  norm_num

/-- **Claim 3, point 6 (sharp repair)** (`main.tex:353`): If $M'(u), M'(w)$ are both of type
$x/y/z$, then $\mathrm{vote}^\gamma_u(M, N) + \mathrm{vote}^\gamma_w(M, N) \ge 0$ (the paper
prints `= 0`, which can be `+2`; see `claim_key_point6_literal_counterexample`). -/
theorem claim_key_6
    (hStab : (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M')
    {N : Finset E} (hN : I.graph.IsMatching N) {e : E} (heN : e ∈ N)
    {du dw : DupEdge E}
    (hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some du)
    (hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some dw)
    (huXYZ : du.copy.isXYZ = true) (hwXYZ : dw.copy.isXYZ = true) :
    0 ≤ I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e) := by
  have hM := isMatching_projectMatching hStab.isMatching
  by_cases heM : e ∈ projectMatching M'
  · rw [I.voteGammaU_of_mem_inter hM hN heM heN, I.voteGammaW_of_mem_inter hM hN heM heN]; omega
  · have hpU : I.graph.partnerU (projectMatching M') (I.graph.uEnd e) = some du.edge := by
      rw [partnerU_projectMatching hStab.isMatching, hdu]; rfl
    have hpW : I.graph.partnerW (projectMatching M') (I.graph.wEnd e) = some dw.edge := by
      rw [partnerW_projectMatching hStab.isMatching, hdw]; rfl
    have hneU := I.graph.partnerU_ne_some_of_notMem hM heM
    have hneW := I.graph.partnerW_ne_some_of_notMem hM heM
    have hnu := I.graph.partnerU_of_mem hN heN
    have hnw := I.graph.partnerW_of_mem hN heN
    by_cases himpU : I.valU du.edge + I.gammaU e ≤ I.valU e
    · have himpW : ¬ (I.valW dw.edge + I.gammaW e ≤ I.valW e) := by
        intro hw
        exact not_strictBlocking_copy hStab .y e (copy_notMem_of_notMem_project heM .y)
          (by rw [hdu]; exact dupUKey_lt_y_of_isXYZ huXYZ himpU)
          (by rw [hdw]; exact dupWKey_lt_y_of_isXYZ hwXYZ hw)
      rw [I.voteGammaU_eq_neg_one hneU hnu (by rw [hpU, PrefInstance.valOptU_some]; exact himpU),
          I.voteGammaW_eq_one hneW hnw
            (by rw [hpW, PrefInstance.valOptW_some]; exact lt_of_not_ge himpW)]
      omega
    · rw [I.voteGammaU_eq_one hneU hnu
            (by rw [hpU, PrefInstance.valOptU_some]; exact lt_of_not_ge himpU)]
      linarith [I.neg_one_le_voteGammaW (projectMatching M') N (I.graph.wEnd e)]

end ClaimKey

/-! ### Formalization notes: counterexamples to literal equalities in Claim 3 pts 2 & 6 -/

/-- Counterexample to the literal equality `= 0` in Claim 3, point 6 (`main.tex:353`): on a
2-edge-plus-chord instance with $M' = \{z(f_1), z(f_2)\}$ stable in $I'$ and $N = \{e\}$,
both $M'(u_0)$ and $M'(w_1)$ have type $z$ yet
$\mathrm{vote}^\gamma_{u_0}(M, N) + \mathrm{vote}^\gamma_{w_1}(M, N) = 2 \ne 0$. -/
theorem claim_key_point6_literal_counterexample :
    ∃ (I : GammaInstance (Fin 2) (Fin 2) (Fin 3))
      (tieU tieW : Fin 3 → ℕ) (htieU : Function.Injective tieU) (htieW : Function.Injective tieW)
      (M' : Finset (DupEdge (Fin 3))) (N : Finset (Fin 3)) (e : Fin 3)
      (du dw : DupEdge (Fin 3)),
      (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M' ∧
      I.graph.IsMatching N ∧ e ∈ N ∧
      (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = some du ∧
      (dupGraph I.graph).partnerW M' (I.graph.wEnd e) = some dw ∧
      du.copy.isXYZ = true ∧ dw.copy.isXYZ = true ∧
      I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e) = 2 := by
  let G : BipartiteGraph (Fin 2) (Fin 2) (Fin 3) :=
    { uEnd := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
      wEnd := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 }
  let I : GammaInstance (Fin 2) (Fin 2) (Fin 3) :=
    { graph := G
      valU := fun i => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 0
      valW := fun i => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 0
      emptyU := fun _ => -1
      emptyW := fun _ => -1
      valU_nonneg := fun i => by fin_cases i <;> norm_num
      valW_nonneg := fun i => by fin_cases i <;> norm_num
      emptyU_nonpos := fun _ => by norm_num
      emptyW_nonpos := fun _ => by norm_num
      gammaU := fun _ => 1
      gammaW := fun _ => 1
      gammaU_pos := fun _ => by norm_num
      gammaW_pos := fun _ => by norm_num }
  let tie : Fin 3 → ℕ := fun i => i.val
  have htie : Function.Injective tie := fun _ _ h => Fin.ext h
  let M' : Finset (DupEdge (Fin 3)) := {⟨.z, 0⟩, ⟨.z, 1⟩}
  let N : Finset (Fin 3) := {2}
  have hM' : (dupGraph I.graph).IsMatching M' := by
    constructor
    · intro d₁ h₁ d₂ h₂ h
      simp only [M', mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · simp only [dupGraph, I, G] at h; exact absurd h (by decide)
      · simp only [dupGraph, I, G] at h; exact absurd h (by decide)
      · rfl
    · intro d₁ h₁ d₂ h₂ h
      simp only [M', mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · simp only [dupGraph, I, G] at h; exact absurd h (by decide)
      · simp only [dupGraph, I, G] at h; exact absurd h (by decide)
      · rfl
  have hStab : (dupStrictPref I tie tie htie htie).IsStrictStable M' := by
    refine ⟨hM', fun ⟨cp, e⟩ ⟨hnotM', _, hw⟩ => ?_⟩
    have hdw0 : (dupGraph I.graph).partnerW M' 0 = some ⟨.z, 0⟩ :=
      ((dupGraph I.graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
    have hdw1 : (dupGraph I.graph).partnerW M' 1 = some ⟨.z, 1⟩ :=
      ((dupGraph I.graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
    fin_cases e
    · change (dupStrictPref I tie tie htie htie).wPrefersOpt ⟨cp, 0⟩
        ((dupGraph I.graph).partnerW M' 0) at hw
      rw [hdw0] at hw
      change dupWKey I tie ⟨.z, 0⟩ < dupWKey I tie ⟨cp, 0⟩ at hw
      have htier := wTier_le_of_dupWKey_lt I tie hw
      cases cp <;> simp [wTier] at htier
      · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 0⟩) (d₂ := ⟨.y, 0⟩) rfl hw
        simp [wScore, I] at hs; norm_num at hs
      · exact hnotM' (by simp [M'])
    · change (dupStrictPref I tie tie htie htie).wPrefersOpt ⟨cp, 1⟩
        ((dupGraph I.graph).partnerW M' 1) at hw
      rw [hdw1] at hw
      change dupWKey I tie ⟨.z, 1⟩ < dupWKey I tie ⟨cp, 1⟩ at hw
      have htier := wTier_le_of_dupWKey_lt I tie hw
      cases cp <;> simp [wTier] at htier
      · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 1⟩) (d₂ := ⟨.y, 1⟩) rfl hw
        simp [wScore, I] at hs; norm_num at hs
      · exact hnotM' (by simp [M'])
    · change (dupStrictPref I tie tie htie htie).wPrefersOpt ⟨cp, 2⟩
        ((dupGraph I.graph).partnerW M' 1) at hw
      rw [hdw1] at hw
      change dupWKey I tie ⟨.z, 1⟩ < dupWKey I tie ⟨cp, 2⟩ at hw
      have htier := wTier_le_of_dupWKey_lt I tie hw
      cases cp <;> simp [wTier] at htier
      · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 1⟩) (d₂ := ⟨.y, 2⟩) rfl hw
        simp [wScore, I] at hs; norm_num at hs
      · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 1⟩) (d₂ := ⟨.z, 2⟩) rfl hw
        simp [wScore, I] at hs; norm_num at hs
  have hN : I.graph.IsMatching N := by
    constructor <;> (intro e₁ h₁ e₂ h₂ _; simp only [N, mem_singleton] at h₁ h₂; rw [h₁, h₂])
  have hdu : (dupGraph I.graph).partnerU M' (I.graph.uEnd 2) = some ⟨.z, 0⟩ :=
    ((dupGraph I.graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hdw : (dupGraph I.graph).partnerW M' (I.graph.wEnd 2) = some ⟨.z, 1⟩ :=
    ((dupGraph I.graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  refine ⟨I, tie, tie, htie, htie, M', N, 2, ⟨.z, 0⟩, ⟨.z, 1⟩, hStab, hN,
    by simp [N], hdu, hdw, rfl, rfl, ?_⟩
  have hpUM : I.graph.partnerU (projectMatching M') (I.graph.uEnd 2) = some 0 := by
    rw [partnerU_projectMatching hM', hdu]; rfl
  have hpWM : I.graph.partnerW (projectMatching M') (I.graph.wEnd 2) = some 1 := by
    rw [partnerW_projectMatching hM', hdw]; rfl
  have hpUN : I.graph.partnerU N (I.graph.uEnd 2) = some 2 :=
    I.graph.partnerU_of_mem hN (by simp [N])
  have hpWN : I.graph.partnerW N (I.graph.wEnd 2) = some 2 :=
    I.graph.partnerW_of_mem hN (by simp [N])
  rw [I.voteGammaU_eq_one (by rw [hpUM]; decide) hpUN (by rw [hpUM]; simp [I]; norm_num),
      I.voteGammaW_eq_one (by rw [hpWM]; decide) hpWN (by rw [hpWM]; simp [I]; norm_num)]
  norm_num

/-- Counterexample to the literal equality `= 0` in Claim 3, point 2 (`main.tex:349`) when
$p_u(\emptyset) = 0$ and $p_u(e) < p_u(\emptyset) + \gamma_e^u$: $u_1$ is unmatched in $M'$,
yet $\mathrm{vote}^\gamma_{u_1}(M, N) + \mathrm{vote}^\gamma_{w_0}(M, N) = 2 \ne 0$. -/
theorem claim_key_point2_literal_counterexample :
    ∃ (I : GammaInstance (Fin 2) (Fin 1) (Fin 2))
      (tieU tieW : Fin 2 → ℕ) (htieU : Function.Injective tieU) (htieW : Function.Injective tieW)
      (M' : Finset (DupEdge (Fin 2))) (N : Finset (Fin 2)) (e : Fin 2),
      (dupStrictPref I tieU tieW htieU htieW).IsStrictStable M' ∧
      I.graph.IsMatching N ∧ e ∈ N ∧
      (dupGraph I.graph).partnerU M' (I.graph.uEnd e) = none ∧
      I.voteGammaU (projectMatching M') N (I.graph.uEnd e) +
        I.voteGammaW (projectMatching M') N (I.graph.wEnd e) = 2 := by
  let G : BipartiteGraph (Fin 2) (Fin 1) (Fin 2) :=
    { uEnd := fun i => i
      wEnd := fun _ => 0 }
  let I : GammaInstance (Fin 2) (Fin 1) (Fin 2) :=
    { graph := G
      valU := fun i => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 0
      valW := fun i => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 0
      emptyU := fun _ => 0
      emptyW := fun _ => 0
      valU_nonneg := fun i => by fin_cases i <;> norm_num
      valW_nonneg := fun i => by fin_cases i <;> norm_num
      emptyU_nonpos := fun _ => le_rfl
      emptyW_nonpos := fun _ => le_rfl
      gammaU := fun _ => 1
      gammaW := fun _ => 1
      gammaU_pos := fun _ => by norm_num
      gammaW_pos := fun _ => by norm_num }
  let tie : Fin 2 → ℕ := fun i => i.val
  have htie : Function.Injective tie := fun _ _ h => Fin.ext h
  let M' : Finset (DupEdge (Fin 2)) := {⟨.z, 0⟩}
  let N : Finset (Fin 2) := {1}
  have hM' : (dupGraph I.graph).IsMatching M' := by
    constructor <;> (intro d₁ h₁ d₂ h₂ _; simp only [M', mem_singleton] at h₁ h₂; rw [h₁, h₂])
  have hStab : (dupStrictPref I tie tie htie htie).IsStrictStable M' := by
    refine ⟨hM', fun ⟨cp, e⟩ ⟨hnotM', _, hw⟩ => ?_⟩
    have hdw0 : (dupGraph I.graph).partnerW M' 0 = some ⟨.z, 0⟩ :=
      ((dupGraph I.graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
    change (dupStrictPref I tie tie htie htie).wPrefersOpt ⟨cp, e⟩
      ((dupGraph I.graph).partnerW M' 0) at hw
    rw [hdw0] at hw
    change dupWKey I tie ⟨.z, 0⟩ < dupWKey I tie ⟨cp, e⟩ at hw
    have htier := wTier_le_of_dupWKey_lt I tie hw
    fin_cases e <;> cases cp <;> simp [wTier] at htier
    · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 0⟩) (d₂ := ⟨.y, 0⟩) rfl hw
      simp [wScore, I] at hs; norm_num at hs
    · exact hnotM' (by simp [M'])
    · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 0⟩) (d₂ := ⟨.y, 1⟩) rfl hw
      simp [wScore, I] at hs; norm_num at hs
    · have hs := wScore_le_of_dupWKey_lt I tie (d₁ := ⟨.z, 0⟩) (d₂ := ⟨.z, 1⟩) rfl hw
      simp [wScore, I] at hs; norm_num at hs
  have hN : I.graph.IsMatching N := by
    constructor <;> (intro e₁ h₁ e₂ h₂ _; simp only [N, mem_singleton] at h₁ h₂; rw [h₁, h₂])
  have hduNone : (dupGraph I.graph).partnerU M' (I.graph.uEnd 1) = none := by
    rw [(dupGraph I.graph).partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
    rintro ⟨d, hdM', hdu⟩
    simp only [M', mem_singleton] at hdM'
    subst hdM'
    exact absurd hdu (by decide)
  have hdw0 : (dupGraph I.graph).partnerW M' (I.graph.wEnd 1) = some ⟨.z, 0⟩ :=
    ((dupGraph I.graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  refine ⟨I, tie, tie, htie, htie, M', N, 1, hStab, hN, by simp [N], hduNone, ?_⟩
  have hpUM : I.graph.partnerU (projectMatching M') (I.graph.uEnd 1) = none := by
    rw [partnerU_projectMatching hM', hduNone]; rfl
  have hpWM : I.graph.partnerW (projectMatching M') (I.graph.wEnd 1) = some 0 := by
    rw [partnerW_projectMatching hM', hdw0]; rfl
  have hpUN : I.graph.partnerU N (I.graph.uEnd 1) = some 1 :=
    I.graph.partnerU_of_mem hN (by simp [N])
  have hpWN : I.graph.partnerW N (I.graph.wEnd 1) = some 1 :=
    I.graph.partnerW_of_mem hN (by simp [N])
  rw [I.voteGammaU_eq_one (by rw [hpUM]; simp) hpUN (by rw [hpUM]; simp [I]),
      I.voteGammaW_eq_one (by rw [hpWM]; decide) hpWN (by rw [hpWM]; simp [I]; norm_num)]
  norm_num

end Papers.arxiv_2310_12269
