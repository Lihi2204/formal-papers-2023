module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.KSubmodular

/-!
# The Family $(k+1)^V$ of $k$-Sets on Canonical `Optimization.KSubpartition`

This module adapts the canonical `PaperLib` carrier `Optimization.KSubpartition` to the
conventions and auxiliary operations of Section I (lines 134–142), Section III (`\label{sec:pre}`,
lines 245–267), and Section IV (lines 338–352, 428–436) of Dung T. K. Ha, Canh V. Pham, Tan D.
Tran, and Huan X. Hoang, *Robust Approximation Algorithms for Non-monotone $k$-Submodular
Maximization under a Knapsack Constraint* (`arXiv:2309.12025v1`):

* **$k$-sets $(k+1)^V$**: `KSet k V` is a transparent abbreviation for
  `Optimization.KSubpartition k V`, with component sets `x.parts i` ($\mathrm{supp}_i(\mathbf{x})$),
  overall support `x.supp` ($\mathrm{supp}(\mathbf{x})$), empty $k$-set `⊥` ($\mathbf{0}$),
  coordinatewise order `≤` ($\sqsubseteq$), meet `⊓` ($\sqcap$), conflict-free join `x.sqcup y`
  ($\sqcup$), coordinate assignment `x.assign i e`, and indexed graph `x.indexedGraph`.
* **Paper-specific operations**: position maps `kPos` and `kPosNat`, singleton $k$-sets
  `kSingleton` ($(e, i)$), subset restriction `kRestrict` ($\mathbf{x}|_S$), and disjoint-support
  identities.

## Source correspondence

* `KSE.tex`, Section I (lines 134–142) and Section III
  `\label{sec:pre}` (lines 245–267): `KSet`, `kPos`, `kPosNat`, `kSingleton`, `kRestrict`.
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function Optimization

section KSetOps

variable {k : ℕ} {V : Type*}

/-- Transparent alias for the canonical $k$-set family $(k+1)^V$ (`Optimization.KSubpartition`). -/
abbrev KSet (k : ℕ) (V : Type*) : Type _ := Optimization.KSubpartition k V

/-- The position $\mathbf{x}(e) \in \mathrm{Option}\ (\mathrm{Fin}\ k)$ of an element $e \in V$
in a $k$-set $\mathbf{x}$: `some i` if $e \in X_i$, and `none` if
$e \notin \mathrm{supp}(\mathbf{x})$. -/
def kPos [DecidableEq V] (x : KSet k V) (e : V) : Option (Fin k) :=
  (List.finRange k).find? fun i : Fin k ↦ decide (e ∈ x.parts i)

theorem kPos_def [DecidableEq V] (x : KSet k V) (e : V) :
    kPos x e = (List.finRange k).find? fun i : Fin k ↦ decide (e ∈ x.parts i) := by rfl

@[simp, grind =]
theorem kPos_eq_some_iff [DecidableEq V] {x : KSet k V} {e : V} {i : Fin k} :
    kPos x e = some i ↔ e ∈ x.parts i := by
  rw [kPos_def, List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro hi
    rcases List.append_of_mem (List.mem_finRange i) with ⟨xs, ys, hxs⟩
    refine ⟨hi, xs, ys, hxs, fun j hj ↦ ?_⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hji
    have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
    rw [hxs, List.nodup_append] at hnodup
    have hne : j ≠ i := fun h ↦ hnodup.2.2 j hj i (List.Mem.head _) h
    exact x.notMem_parts_of_mem_of_ne hne.symm hi hji

@[simp, grind =]
theorem kPos_eq_none_iff [DecidableEq V] {x : KSet k V} {e : V} :
    kPos x e = none ↔ e ∉ x.supp := by
  rw [kPos_def, List.find?_eq_none, KSubpartition.mem_supp_iff]
  simp [List.mem_finRange]

/-- The $1$-indexed integer position $\mathbf{x}(e) \in \{0, 1, \dots, k\}$ of $e \in V$ in
$\mathbf{x}$: $i + 1$ when $e \in X_i$, and $0$ when $e \notin \mathrm{supp}(\mathbf{x})$. -/
def kPosNat [DecidableEq V] (x : KSet k V) (e : V) : ℕ :=
  match kPos x e with
  | some i => i.val + 1
  | none => 0

theorem kPosNat_def [DecidableEq V] (x : KSet k V) (e : V) :
    kPosNat x e = match kPos x e with | some i => i.val + 1 | none => 0 := by rfl

/-- The singleton $k$-set $(e, i) \in (k+1)^V$ whose $i$-th component is $\{e\}$ and whose other
components are empty. -/
def kSingleton (e : V) (i : Fin k) : KSet k V where
  parts j := if j = i then {e} else ∅
  pairwise_disjoint a b hab := by
    change Disjoint _ _
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact False.elim (hab (ha.trans hb.symm))
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]

@[simp, grind =]
theorem kSingleton_parts (e : V) (i j : Fin k) :
    (kSingleton e i).parts j = if j = i then {e} else ∅ := by rfl

@[grind =]
theorem mem_kSingleton_parts {e x : V} {i j : Fin k} :
    x ∈ (kSingleton e i).parts j ↔ j = i ∧ x = e := by
  by_cases hji : j = i <;> simp [hji]

@[simp, grind =]
theorem supp_kSingleton [DecidableEq V] (e : V) (i : Fin k) :
    (kSingleton e i).supp = {e} := by
  ext x
  simp only [KSubpartition.mem_supp_iff, mem_kSingleton_parts, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨i, rfl, hx⟩⟩

@[simp, grind =]
theorem indexedGraph_kSingleton [DecidableEq V] (e : V) (i : Fin k) :
    (kSingleton e i).indexedGraph = {(e, i)} := by
  ext ⟨a, j⟩
  simp only [KSubpartition.mem_indexedGraph_iff, mem_kSingleton_parts, Finset.mem_singleton,
    Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

@[simp, grind =]
theorem bot_assign [DecidableEq V] (i : Fin k) (e : V) :
    (⊥ : KSet k V).assign i e = kSingleton e i := by
  ext j a
  rw [KSubpartition.assign_parts, kSingleton_parts]
  by_cases hji : j = i <;> simp [hji]

/-- When $\mathrm{supp}(\mathbf{x})$ and $\mathrm{supp}(\mathbf{y})$ are disjoint,
$(\mathbf{x} \sqcup \mathbf{y})_i = X_i \cup Y_i$ for every $i \in [k]$. -/
theorem sqcup_parts_of_disjoint_supp [DecidableEq V] {x y : KSet k V}
    (hdisj : Disjoint x.supp y.supp) (i : Fin k) :
    (x.sqcup y).parts i = x.parts i ∪ y.parts i :=
  KSubpartition.sqcup_parts_of_disjoint
    (fun j l _ ↦ hdisj.mono (x.subset_supp j) (y.subset_supp l)) i

/-- When $\mathrm{supp}(\mathbf{x})$ and $\mathrm{supp}(\mathbf{y})$ are disjoint,
$\mathbf{x} \sqcap \mathbf{y} = \mathbf{0}$. -/
theorem inf_eq_bot_of_disjoint_supp [DecidableEq V] {x y : KSet k V}
    (hdisj : Disjoint x.supp y.supp) : x ⊓ y = ⊥ := by
  ext i e
  simp only [KSubpartition.inf_parts, Finset.mem_inter, KSubpartition.bot_parts,
    Finset.notMem_empty, iff_false, not_and]
  intro hxi hyi
  exact Finset.disjoint_left.mp hdisj (x.subset_supp i hxi) (y.subset_supp i hyi)

/-- When $\mathrm{supp}(\mathbf{x})$ and $\mathrm{supp}(\mathbf{y})$ are disjoint,
$\mathrm{supp}(\mathbf{x} \sqcup \mathbf{y}) = \mathrm{supp}(\mathbf{x}) \cup
\mathrm{supp}(\mathbf{y})$. -/
theorem supp_sqcup_of_disjoint_supp [DecidableEq V] {x y : KSet k V}
    (hdisj : Disjoint x.supp y.supp) :
    (x.sqcup y).supp = x.supp ∪ y.supp := by
  ext e
  simp [KSubpartition.mem_supp_iff, sqcup_parts_of_disjoint_supp hdisj, exists_or]

/-- If $e \notin \mathrm{supp}(\mathbf{x})$, then $\mathbf{x} \sqcup (e, i)$ inserts $e$ into
$X_i$ and leaves $X_j$ ($j \neq i$) unchanged. -/
theorem sqcup_kSingleton_parts_of_notMem_supp [DecidableEq V] {x : KSet k V} {e : V}
    (he : e ∉ x.supp) (i j : Fin k) :
    (x.sqcup (kSingleton e i)).parts j = if j = i then insert e (x.parts i) else x.parts j := by
  have hdisj : Disjoint x.supp (kSingleton e i).supp := by
    rw [supp_kSingleton, Finset.disjoint_singleton_right]; exact he
  rw [sqcup_parts_of_disjoint_supp hdisj, kSingleton_parts]
  by_cases hji : j = i
  · subst hji; simp [Finset.union_comm]
  · simp [hji]

@[simp, grind =]
theorem supp_sqcup_kSingleton_of_notMem_supp [DecidableEq V] {x : KSet k V} {e : V}
    (he : e ∉ x.supp) (i : Fin k) :
    (x.sqcup (kSingleton e i)).supp = insert e x.supp := by
  have hdisj : Disjoint x.supp (kSingleton e i).supp := by
    rw [supp_kSingleton, Finset.disjoint_singleton_right]; exact he
  rw [supp_sqcup_of_disjoint_supp hdisj, supp_kSingleton, Finset.union_comm,
    Finset.singleton_union]

/-- When $e \notin \mathrm{supp}(\mathbf{x})$, `x.assign i e` coincides with
$\mathbf{x} \sqcup (e, i)$. -/
theorem assign_eq_sqcup_kSingleton_of_notMem_supp [DecidableEq V] {x : KSet k V} {e : V}
    (he : e ∉ x.supp) (i : Fin k) :
    x.assign i e = x.sqcup (kSingleton e i) := by
  ext j a
  rw [KSubpartition.assign_parts_of_notMem_supp i he j,
    sqcup_kSingleton_parts_of_notMem_supp he i j]
  by_cases hji : j = i <;> simp [hji]

/-- Restricting a $k$-set $\mathbf{x}$ to a subset $S \subseteq V$:
$\{(e, \mathbf{x}(e)) : e \in S\}$. -/
def kRestrict [DecidableEq V] (x : KSet k V) (S : Finset V) : KSet k V where
  parts i := x.parts i ∩ S
  pairwise_disjoint _ _ hij :=
    (x.disjoint_parts_of_ne hij).mono Finset.inter_subset_left Finset.inter_subset_left

@[simp, grind =]
theorem kRestrict_parts [DecidableEq V] (x : KSet k V) (S : Finset V) (i : Fin k) :
    (kRestrict x S).parts i = x.parts i ∩ S := by rfl

@[simp, grind =]
theorem supp_kRestrict [DecidableEq V] (x : KSet k V) (S : Finset V) :
    (kRestrict x S).supp = x.supp ∩ S := by
  ext e
  simp only [KSubpartition.mem_supp_iff, kRestrict_parts, Finset.mem_inter, ← exists_and_right]

theorem kRestrict_le [DecidableEq V] (x : KSet k V) (S : Finset V) :
    kRestrict x S ≤ x := by
  intro i; rw [kRestrict_parts]; exact Finset.inter_subset_left

@[simp, grind =]
theorem kRestrict_empty [DecidableEq V] (x : KSet k V) : kRestrict x ∅ = ⊥ := by
  ext i e; simp

/-- Decomposing a $k$-set $\mathbf{x}$ along a disjoint partition $S_1, S_2$ covering
$\mathrm{supp}(\mathbf{x})$ yields $\mathbf{x} = (\mathbf{x}|_{S_1}) \sqcup (\mathbf{x}|_{S_2})$
with disjoint supports. -/
theorem sqcup_kRestrict_of_disjoint [DecidableEq V] (x : KSet k V) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hcov : x.supp ⊆ S₁ ∪ S₂) :
    (kRestrict x S₁).sqcup (kRestrict x S₂) = x := by
  have hsupp_disj : Disjoint (kRestrict x S₁).supp (kRestrict x S₂).supp := by
    rw [supp_kRestrict, supp_kRestrict]
    exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  ext i e
  rw [sqcup_parts_of_disjoint_supp hsupp_disj, Finset.mem_union, kRestrict_parts, kRestrict_parts,
    Finset.mem_inter, Finset.mem_inter]
  refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
  rcases Finset.mem_union.mp (hcov (x.subset_supp i he)) with h₁ | h₂
  · exact Or.inl ⟨he, h₁⟩
  · exact Or.inr ⟨he, h₂⟩

end KSetOps

end Papers.arxiv_2309_12025
